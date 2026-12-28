import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2438600 : Store4 := (node (node (node (node (node (lf 286739) (lf 828762948696850582) (lf 122060556427418) (lf 123155503644696)) (node (lf 819742003801809042) (lf 69823216705583) (lf 123709890896033) (lf 139654889193596)) (node (lf 15100813469) (lf 15503843527) (lf 15906726093) (lf 15100813469)) (node (lf 15906250925) (lf 15101206735) (lf 139104060407996) (lf 15906250925))) (node (node (lf 647199) (lf 16711622809) (lf 105180088500219139439820828) (lf 102266661453876)) (node (lf 120407194837147) (lf 140200551866527) (lf 15504007363) (lf 120407194837147)) (node (lf 3557072931) (lf 12175328513094859710530) (lf 16040943823) (lf 3557072931)) (node (lf 12819226791) (lf 50583239802900) (lf 3195139) (lf 12819226791))) (node (node (lf 12013756563) (lf 855787295844221098) (lf 8265136760400524181660) (lf 139650191573046)) (node (lf 10537361557) (lf 6644342851) (lf 128108608643239) (lf 10537361557)) (node (lf 100067236438178) (lf 7315628109) (lf 15906709713) (lf 100067236438178)) (node (lf 3959840803) (lf 122060287819926) (lf 3227927) (lf 3959840803))) (node (node (lf 117110136348821) (lf 16980091067) (lf 140202833862815) (lf 126458065109076)) (node (lf 10805829787) (lf 117111478853827) (lf 130307900137643) (lf 10805829787)) (node (lf 129205167022243) (lf 7449731147) (lf 136904835801273) (lf 129205167022243)) (node (lf 270246767524986900) (lf 119311307448473) (lf 3342673) (lf 270246767524986900)))) (node (node (node (lf 1597587) (lf 31339772813337) (lf 1810525) (lf 1490998)) (node (lf 119307280507029) (lf 11732412989545260630046) (lf 1013431976446263456) (lf 119307280507029)) (node (lf 6644129827) (lf 128106595147973) (lf 16980484301) (lf 6644129827)) (node (lf 8707709976289488486564) (lf 1008921229322191048) (lf 8523726942) (lf 8707709976289488486564))) (node (node (lf 1695919) (lf 279256166205636634) (lf 123709890977949) (lf 123157382692916)) (node (lf 120407194820755) (lf 12819308721) (lf 1053968771877191842) (lf 120407194820755)) (node (lf 12080947362) (lf 129206375243971) (lf 16040911023) (lf 12080947362)) (node (lf 11879702701) (lf 121510330671253) (lf 3195149) (lf 11879702701))) (node (node (lf 46730922074131) (lf 855786745484361882) (lf 69825498701915) (lf 126456320278586)) (node (lf 12684894365) (lf 15235326147) (lf 1071984270166769830) (lf 12684894365)) (node (lf 1400875) (lf 15906480331) (lf 130857723298000) (lf 1400875)) (node (lf 12148170915) (lf 16711885013) (lf 3227943) (lf 12148170915))) (node (node (lf 1237015) (lf 139100906021037) (lf 140202699612367) (lf 123159932829786)) (node (lf 10671579287) (lf 116561655931074) (lf 1071986469458690218) (lf 10671579287)) (node (lf 3020251173) (lf 14027448519) (lf 136904768684216) (lf 3020251173)) (node (lf 846777897163571364) (lf 136904298930329) (lf 3277151) (lf 846777897163571364)))) (node (node (node (lf 1638537) (lf 12416639157) (lf 68725718605901) (lf 1785946)) (node (lf 7969822190145161576596) (lf 17114325179) (lf 876643) (lf 7969822190145161576596)) (node (lf 15235063971) (lf 128107668971721) (lf 69826438324327) (lf 15235063971)) (node (lf 7449468967) (lf 6107586627) (lf 17114710238) (lf 7449468967))) (node (node (lf 3422724115) (lf 105016045559963) (lf 139103053766861) (lf 139650057355316)) (node (lf 981871590655615122) (lf 12416589985) (lf 7248560196) (lf 981871590655615122)) (node (lf 56628540137507) (lf 129207314800843) (lf 140203773485263) (lf 56628540137507)) (node (lf 1466419) (lf 118761551593620) (lf 3326221) (lf 1466419))) (node (node (lf 46732801187861) (lf 68723570860077) (lf 69825364451359) (lf 116561655005256)) (node (lf 14832607389) (lf 1017924579749298371) (lf 16712016073) (lf 14832607389)) (node (lf 102816082665643) (lf 14832738501) (lf 129757943038128) (lf 102816082665643)) (node (lf 12282388627) (lf 15101272217) (lf 3277117) (lf 12282388627))) (node (node (lf 1252030385236402194) (lf 16980091061) (lf 1843297) (lf 128657893703776)) (node (lf 14966579351) (lf 1468216364308684866) (lf 1941613) (lf 14966579351)) (node (lf 7315234853) (lf 16040714443) (lf 8389492796) (lf 7315234853)) (node (lf 846777897163456660) (lf 423388948615282762) (lf 3252619) (lf 846777897163456660)))) (node (node (node (lf 1679517) (lf 16711622839) (lf 68725987057741) (lf 2031736)) (node (lf 50031738740763) (lf 17114325167) (lf 6913024067) (lf 50031738740763)) (node (lf 12013887651) (lf 8560262142083443753096) (lf 69826438291503) (lf 12013887651)) (node (lf 12819243183) (lf 51132995625029) (lf 140203706269886) (lf 12819243183))) (node (node (lf 10134659219) (lf 105015911276715) (lf 139103322218701) (lf 123157516910646)) (node (lf 4093878293) (lf 104465954111648) (lf 1892455) (lf 4093878293)) (node (lf 100617059360931) (lf 5436448837) (lf 16040960233) (lf 100617059360931)) (node (lf 3557187603) (lf 14966907031) (lf 3260687) (lf 3557187603))) (node (node (lf 99516339626131) (lf 11658617006051033448476) (lf 123710025195679) (lf 128656283091016)) (node (lf 2080595991) (lf 5167980613) (lf 61030076801067) (lf 2080595991)) (node (lf 129205167038635) (lf 1695823) (lf 6577340466) (lf 129205167038635)) (node (lf 33538661834789) (lf 123709622493385) (lf 3227975) (lf 33538661834789))) (node (node (lf 12282175639) (lf 139100905971869) (lf 53332622835744) (lf 138553901154406)) (node (lf 53328528777241) (lf 127007486189767) (lf 68726792478765) (lf 53328528777241)) (node (lf 12684992683) (lf 8781650092566125297862) (lf 16980476124) (lf 12684992683)) (node (lf 279253966913945622) (lf 122610379350171) (lf 98966247473176) (lf 279253966913945622))))) (node (node (node (node (lf 548899) (lf 855785096552431766) (lf 999920078253801626) (lf 128653061865496)) (node (lf 1253401) (lf 69823216705567) (lf 1013431976714764496) (lf 1253401)) (node (lf 15100813465) (lf 1035941177416278210) (lf 15906726061) (lf 15100813465)) (node (lf 12684992677) (lf 14027432137) (lf 139104060407996) (lf 12684992677))) (node (node (lf 148439304618014) (lf 1531963) (lf 123709890978005) (lf 109963242962996)) (node (lf 102814874558611) (lf 140200551833775) (lf 15504007331) (lf 102814874558611)) (node (lf 3557138469) (lf 120410416455883) (lf 16040943791) (lf 3557138469)) (node (lf 16040452263) (lf 46734747664404) (lf 3219847) (lf 16040452263))) (node (node (lf 801725406134829203) (lf 855787295844221082) (lf 9298154428528259072156) (lf 109963645616186)) (node (lf 12684861595) (lf 5570617411) (lf 1071984270166999238) (lf 12684861595)) (node (lf 126455515504802) (lf 14027432139) (lf 15906709681) (lf 126455515504802)) (node (lf 3959840787) (lf 14899789974) (lf 3277079) (lf 3959840787))) (node (node (lf 810733705035423890) (lf 103916399665325) (lf 14967070927) (lf 128657088397396)) (node (lf 10805829783) (lf 117111747289283) (lf 131407411765419) (lf 10805829783)) (node (lf 837765199746654370) (lf 6375989319) (lf 16712007896) (lf 837765199746654370)) (node (lf 252230719546621972) (lf 136903762026649) (lf 3162451) (lf 252230719546621972)))) (node (node (node (lf 1597603) (lf 66524279136309) (lf 53332555817045) (lf 1523770)) (node (lf 101715631349911) (lf 12819325111) (lf 1013430876934635680) (lf 101715631349911)) (node (lf 3615787041520735256611) (lf 128107668906183) (lf 16980484269) (lf 3615787041520735256611)) (node (lf 4228243499) (lf 6107603027) (lf 8523726910) (lf 4228243499))) (node (node (lf 13825851550) (lf 270248416591036442) (lf 121510733455565) (lf 126455917625396)) (node (lf 120409073901723) (lf 12819243169) (lf 7315677253) (lf 120409073901723)) (node (lf 98967590576290) (lf 129207314784459) (lf 17114718415) (lf 98967590576290)) (node (lf 11879702701) (lf 120960776315076) (lf 3244301) (lf 11879702701))) (node (node (lf 46732801122323) (lf 1548349) (lf 69825498701903) (lf 128655343566906)) (node (lf 14832378013) (lf 13624729795) (lf 1071983720075411622) (lf 14832378013)) (node (lf 58827831861283) (lf 14027432133) (lf 130857723297968) (lf 58827831861283)) (node (lf 12148170899) (lf 14564368537) (lf 3162411) (lf 12148170899))) (node (node (lf 30238247673875) (lf 139100906021021) (lf 140202699612319) (lf 126458467762266)) (node (lf 12819095707) (lf 116561924366530) (lf 1071986469458493610) (lf 12819095707)) (node (lf 4094009387) (lf 14966989007) (lf 136904768684216) (lf 4094009387)) (node (lf 846777897163571348) (lf 9150593986187708924056) (lf 3318163) (lf 846777897163571348)))) (node (node (node (lf 630813) (lf 101717107974297) (lf 68725718605853) (lf 1835104)) (node (lf 7969822190145161576584) (lf 12819292335) (lf 811075) (lf 7969822190145161576584)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 69826438324303) (lf 11476983971)) (node (lf 7449600047) (lf 6107586579) (lf 17114710206) (lf 7449600047))) (node (node (lf 5570207763) (lf 103916399648939) (lf 139103053766813) (lf 102266795671606)) (node (lf 1286173) (lf 104466222612656) (lf 7248560164) (lf 1286173)) (node (lf 56628540203047) (lf 129207314768067) (lf 140203773452495) (lf 56628540203047)) (node (lf 3691421747) (lf 120960574849172) (lf 3162383) (lf 3691421747))) (node (node (lf 10182836931263069331474) (lf 68723570860061) (lf 12913153249393756454942) (lf 119860189937736)) (node (lf 1302559) (lf 1613893) (lf 136355080093896) (lf 1302559)) (node (lf 129204361732267) (lf 15906480325) (lf 811091) (lf 129204361732267)) (node (lf 12550824099) (lf 16711885001) (lf 3277119) (lf 12550824099))) (node (node (lf 10268893331) (lf 16980091053) (lf 53332690051105) (lf 138553498501216)) (node (lf 14966841503) (lf 13490512067) (lf 8389501035) (lf 14966841503)) (node (lf 7315365933) (lf 14966972615) (lf 8389361724) (lf 7315365933)) (node (lf 1499191) (lf 423388948615282714) (lf 3187075) (lf 1499191)))) (node (node (node (lf 1679533) (lf 12416622745) (lf 68725987057693) (lf 2064508)) (node (lf 50031738707987) (lf 17114325151) (lf 7181459523) (lf 50031738707987)) (node (lf 15235113123) (lf 1663051) (lf 13503516619794991923246) (lf 15235113123)) (node (lf 11745452199) (lf 51132995624981) (lf 140203706269886) (lf 11745452199))) (node (node (lf 10403094675) (lf 105015911276699) (lf 139103322218653) (lf 126456051843126)) (node (lf 6241361941) (lf 103366442483872) (lf 60480052543558) (lf 6241361941)) (node (lf 127005338427555) (lf 7315529805) (lf 16040960209) (lf 127005338427555)) (node (lf 3959873587) (lf 14899937478) (lf 3293455) (lf 3959873587))) (node (node (lf 117110136283283) (lf 12685107381) (lf 15101321423) (lf 139651399532616)) (node (lf 4228112411) (lf 5704851525) (lf 495455339820105802) (lf 4228112411)) (node (lf 102816082649251) (lf 5436465227) (lf 1859763) (lf 102816082649251)) (node (lf 33538661834773) (lf 136904298930389) (lf 3195211) (lf 33538661834773))) (node (node (lf 10671546515) (lf 9298010295745849426076) (lf 53332488618016) (lf 139653412798566)) (node (lf 1297054836638056472) (lf 15503794375) (lf 8389501005) (lf 1297054836638056472)) (node (lf 15906218155) (lf 1513254010252525640) (lf 16980476092) (lf 15906218155)) (node (lf 105015642742935) (lf 121510733373595) (lf 109961363914776) (lf 105015642742935))))) (node (node (node (node (lf 141841429446674) (lf 855784546461073558) (lf 120960977551514) (lf 139648178307096)) (node (lf 252219172996694036) (lf 69823216672815) (lf 1013431976714764448) (lf 252219172996694036)) (node (lf 1008894837821505688) (lf 1646665) (lf 139104127639757) (lf 1008894837821505688)) (node (lf 15906218149) (lf 15101206733) (lf 2089087) (lf 15906218149))) (node (node (lf 1433759) (lf 34638576115739) (lf 123709890977997) (lf 116560312827956)) (node (lf 120409073885339) (lf 9371806279240076607646) (lf 15772442819) (lf 120409073885339)) (node (lf 99517413499043) (lf 129206509478091) (lf 17114718439) (lf 99517413499043)) (node (lf 16040583343) (lf 50583239688212) (lf 3227907) (lf 16040583343))) (node (node (lf 1220629) (lf 855787295844155546) (lf 9298167940976408625308) (lf 116560715481146)) (node (lf 14832345243) (lf 13356277955) (lf 1071984270166999206) (lf 14832345243)) (node (lf 126456052375714) (lf 13758980293) (lf 15906513073) (lf 126456052375714)) (node (lf 12282405043) (lf 15101272277) (lf 3277083) (lf 12282405043))) (node (node (lf 954848893111279762) (lf 103916399665309) (lf 17114587355) (lf 138552693194836)) (node (lf 12819112095) (lf 117111747322053) (lf 129207851638955) (lf 12819112095)) (node (lf 1053937981860438178) (lf 7449862223) (lf 16712007864) (lf 1053937981860438178)) (node (lf 270245118056103956) (lf 136904298930377) (lf 3277139) (lf 270245118056103956)))) (node (node (node (lf 13020446866) (lf 66524279136281) (lf 68725987057755) (lf 1638472)) (node (lf 119309428007061) (lf 12819325103) (lf 1859683) (lf 119309428007061)) (node (lf 11208532131) (lf 128107132035269) (lf 1135037413930401964) (lf 11208532131)) (node (lf 7449468971) (lf 5704933443) (lf 8523595838) (lf 7449468971))) (node (node (lf 1204243) (lf 279255615845777434) (lf 139103053766869) (lf 128654940913716)) (node (lf 120409073868947) (lf 12685090993) (lf 7315677221) (lf 120409073868947)) (node (lf 12081004709) (lf 120410416439491) (lf 17114718383) (lf 12081004709)) (node (lf 1450159) (lf 990910679573102740) (lf 3260685) (lf 1450159))) (node (node (lf 46731190542357) (lf 33539064504349) (lf 69825498701855) (lf 138550948364346)) (node (lf 12684861589) (lf 15235342531) (lf 16712016103) (lf 12684861589)) (node (lf 10994520702001000833058) (lf 14832771277) (lf 130857723101360) (lf 10994520702001000833058)) (node (lf 12550856883) (lf 15101272265) (lf 3309867) (lf 12550856883))) (node (node (lf 30238650343447) (lf 12685058221) (lf 17114587343) (lf 138553095848026)) (node (lf 14966579355) (lf 116561924391109) (lf 1062978719843958954) (lf 14966579355)) (node (lf 7315234859) (lf 13893198023) (lf 2072701) (lf 7315234859)) (node (lf 828761849185206420) (lf 1794139) (lf 3285391) (lf 828761849185206420)))) (node (node (node (lf 147339658756124) (lf 136901614297269) (lf 53332555767885) (lf 1884262)) (node (lf 1269787) (lf 12819292319) (lf 811043) (lf 1269787)) (node (lf 12013854883) (lf 8560226109437932765320) (lf 69826438324271) (lf 12013854883)) (node (lf 11879702699) (lf 12470404363979179180050) (lf 17114579134) (lf 11879702699))) (node (node (lf 1812127763) (lf 103916399648923) (lf 123709890928845) (lf 109963377180726)) (node (lf 4093878299) (lf 104466222612640) (lf 6577225764) (lf 4093878299)) (node (lf 1324087980348203042) (lf 981897982156300482) (lf 140203773452463) (lf 1324087980348203042)) (node (lf 3959857203) (lf 14967054535) (lf 3211535) (lf 3959857203))) (node (node (lf 10182981046451145187346) (lf 68723570810925) (lf 15101321435) (lf 123158724870216)) (node (lf 4228128799) (lf 4899512387) (lf 1925227) (lf 4228128799)) (node (lf 102815948431523) (lf 15906611405) (lf 811059) (lf 102815948431523)) (node (lf 12550824083) (lf 14564270233) (lf 3309887) (lf 12550824083))) (node (node (lf 100615985504407) (lf 16980091037) (lf 53332622934096) (lf 139653010145376)) (node (lf 8191210140627843104918) (lf 127007083520195) (lf 7315742765) (lf 8191210140627843104918)) (node (lf 11879686315) (lf 16040714439) (lf 68726725247036) (lf 11879686315)) (node (lf 34638307680295) (lf 423388948615217178) (lf 3219847) (lf 34638307680295)))) (node (node (node (lf 13691617436) (lf 16711622837) (lf 68725718556749) (lf 2080894)) (node (lf 10404368998033204142098) (lf 140200551866551) (lf 7181459491) (lf 10404368998033204142098)) (node (lf 8338730055520019054755) (lf 58829979607107) (lf 16040943847) (lf 8338730055520019054755)) (node (lf 12819226795) (lf 46734814781461) (lf 3162371) (lf 12819226795))) (node (node (lf 10403111059) (lf 105015911211163) (lf 139103053717709) (lf 128655075131446)) (node (lf 6241624093) (lf 5033730115) (lf 60480052543526) (lf 6241624093)) (node (lf 127005875298467) (lf 6241755205) (lf 16040960177) (lf 127005875298467)) (node (lf 3691405347) (lf 14899937430) (lf 3227925) (lf 3691405347))) (node (node (lf 99516339658901) (lf 12685107373) (lf 17114603743) (lf 119860995244116)) (node (lf 6375596055) (lf 5704884293) (lf 495455339820105770) (lf 6375596055)) (node (lf 129204361715875) (lf 6376005711) (lf 1851570) (lf 129204361715875)) (node (lf 29140480991253) (lf 123709622493337) (lf 3342667) (lf 29140480991253))) (node (node (lf 12282159251) (lf 1564735) (lf 123710025113761) (lf 138554169589866)) (node (lf 10805829785) (lf 13893165251) (lf 8389500973) (lf 10805829785)) (node (lf 11879686309) (lf 114912858317001) (lf 16980345020) (lf 11879686309)) (node (lf 855785096552530086) (lf 122610245001371) (lf 116558433779736) (lf 855785096552530086))))) (node (node (node (node (lf 1335443) (lf 1515577) (lf 122060489179290) (lf 1474612)) (node (lf 101715094462613) (lf 69823216672799) (lf 1013431976714698912) (lf 101715094462613)) (node (lf 2885984291) (lf 44535120453701) (lf 139104127639725) (lf 2885984291)) (node (lf 15906349229) (lf 15101206729) (lf 69826438225983) (lf 15906349229))) (node (node (lf 1695903) (lf 279256166205636650) (lf 139103322218715) (lf 119858847760436)) (node (lf 102815008776339) (lf 12819341489) (lf 15772442787) (lf 102815008776339)) (node (lf 11544076450) (lf 120410282221763) (lf 16040911055) (lf 11544076450)) (node (lf 8781505959783715651750) (lf 121510599237829) (lf 3178765) (lf 8781505959783715651750))) (node (node (lf 29138736029715) (lf 846779546229620890) (lf 1826911) (lf 123157785346106)) (node (lf 10805813397) (lf 13624713411) (lf 1044962122311188646) (lf 10805813397)) (node (lf 126456052433063) (lf 14832738507) (lf 15638077617) (lf 126456052433063)) (node (lf 12550840499) (lf 14564368585) (lf 3277089) (lf 12550840499))) (node (node (lf 954862087519273109) (lf 139100906021045) (lf 14967070879) (lf 139652204838996)) (node (lf 14966595743) (lf 112163609419970) (lf 1071986469458690250) (lf 14966595743)) (node (lf 1417261) (lf 14027448523) (lf 16711876792) (lf 1417261)) (node (lf 103915996881045) (lf 123709622395033) (lf 3277149) (lf 103915996881045)))) (node (node (node (lf 1245321) (lf 66524279119897) (lf 68725718605909) (lf 1736788)) (node (lf 6789122479188201341064) (lf 12819325087) (lf 843875) (lf 6789122479188201341064)) (node (lf 11476967587) (lf 128107668906181) (lf 1957999) (lf 11476967587)) (node (lf 4228243495) (lf 5704933395) (lf 69826371108926) (lf 4228243495))) (node (node (lf 1812111379) (lf 105016045559987) (lf 121510733455517) (lf 138550545711156)) (node (lf 837756402579759250) (lf 12685025441) (lf 6644342821) (lf 837756402579759250)) (node (lf 1368103) (lf 129206509461699) (lf 131407411994799) (lf 1368103)) (node (lf 1450157) (lf 120960776315028) (lf 3293453) (lf 1450157))) (node (node (lf 46732801155093) (lf 68723570860085) (lf 69825364451407) (lf 139650460008506)) (node (lf 14832345237) (lf 15235375299) (lf 15638257865) (lf 14832345237)) (node (lf 10994736874783114616866) (lf 15906513101) (lf 130857454665904) (lf 10994736874783114616866)) (node (lf 12282388643) (lf 16711950553) (lf 3178813) (lf 12282388643))) (node (node (lf 1252017190694215698) (lf 12685058205) (lf 17114587295) (lf 126458870415456)) (node (lf 12819095703) (lf 1630279) (lf 1071985919098699946) (lf 12819095703)) (node (lf 4094009381) (lf 14966972619) (lf 8389492828) (lf 4094009381)) (node (lf 846776247694688404) (lf 51133398278171) (lf 3309935) (lf 846776247694688404)))) (node (node (node (lf 1417373) (lf 12416639129) (lf 68725987057749) (lf 1917034)) (node (lf 50031738724379) (lf 17114325175) (lf 7181492323) (lf 50031738724379)) (node (lf 15235080355) (lf 8560262142083443769480) (lf 69826438291535) (lf 15235080355)) (node (lf 11879702695) (lf 1744981) (lf 140203706269886) (lf 11879702695))) (node (node (lf 5570224147) (lf 103916399583387) (lf 123709890928797) (lf 116560447045686)) (node (lf 4093911069) (lf 104466222547104) (lf 7248314404) (lf 4093911069)) (node (lf 1324114369164197927) (lf 1053955576194228418) (lf 9372022478413690945710) (lf 1324114369164197927)) (node (lf 3557187619) (lf 14967054487) (lf 3244303) (lf 3557187619))) (node (node (lf 99516071190675) (lf 68723570810909) (lf 123710025195727) (lf 126457259802696)) (node (lf 6375612447) (lf 5704818755) (lf 59930565173291) (lf 6375612447)) (node (lf 129204227498147) (lf 8707854109071898132676) (lf 679987) (lf 129204227498147)) (node (lf 1482805) (lf 16711884953) (lf 3350935) (lf 1482805))) (node (node (lf 10671562903) (lf 139100905971885) (lf 53332622934048) (lf 128658296356966)) (node (lf 1318945) (lf 13893181639) (lf 68726792478797) (lf 1318945)) (node (lf 11611234469) (lf 16040845519) (lf 139104127525053) (lf 11611234469)) (node (lf 279253966913945638) (lf 122610379350219) (lf 1245208) (lf 279253966913945638)))) (node (node (node (lf 385055) (lf 136901614280857) (lf 68725718556701) (lf 100067638165556)) (node (lf 102815008792731) (lf 140200551866543) (lf 15772475619) (lf 102815008792731)) (node (lf 1351717) (lf 12175256455500821782594) (lf 17114718443) (lf 1351717)) (node (lf 16040452267) (lf 50583239802948) (lf 3187075) (lf 16040452267))) (node (node (lf 12013723795) (lf 102816351084699) (lf 139103053717661) (lf 138550679928886)) (node (lf 10805813403) (lf 5570601027) (lf 56631426072614) (lf 10805813403)) (node (lf 127005875364007) (lf 7315497029) (lf 16040927409) (lf 127005875364007)) (node (lf 3691405331) (lf 14497136790) (lf 3277077) (lf 3691405331))) (node (node (lf 117110136316053) (lf 12685107357) (lf 15101321375) (lf 123159530176596)) (node (lf 6375858207) (lf 112713432342723) (lf 486447590205374506) (lf 6375858207)) (node (lf 129205167055019) (lf 7449747535) (lf 2039929) (lf 129205167055019)) (node (lf 270246767524986916) (lf 136903762026697) (lf 3178833) (lf 270246767524986916))) (node (node (lf 12282224791) (lf 69823216705591) (lf 123709890961617) (lf 139653681234026)) (node (lf 15100813471) (lf 15503777987) (lf 16980484331) (lf 15100813471)) (node (lf 12685025453) (lf 14027448521) (lf 139104060407996) (lf 12685025453)) (node (lf 855785096552530070) (lf 122060556427466) (lf 119856968712216) (lf 855785096552530070))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x139a341c05f0761 0x8a342c2c9058e 0x17d42da46878b6a 0x168600280230b42) (w 0x1952098c1310266 0xbec1dd413385b6 0x1a2e13f858a8d13 0x1a360e3825b0485)) (q (w 0x141628385050039 0x169a283c4bf0cdd 0x1400a859d0be6 0x129419984ec8d1f) (w 0x16762ce80048d23 0x168e00a85a30b51 0xf541df46938b6a 0x61c1a4801c8d2b))) (q (q (w 0x721a4c4e909de 0x127c2ae46978862 0x4ce099865e8d33 0x78a34dc0ad0801) (w 0x14ac2c8469d808a 0x1a860d2802a8d3f 0x136e24884f309b5 0x13ba351c51d09dd)) (q (w 0xdd435046a582c2 0x1a9e1e483bc8d43 0x12ca354c38b0ab1 0xb6c25a46ab891e) (w 0x6d412781de8d5b 0x1ac6138857a8d5f 0xefa359c4cd0ac5 0x17c42ec46b5878e)))) (q (q (q (w 0x1ade10e85648bb3 0x159a35cc2fb0d69 0x8642b246bb8432 0x17262f885c88d7b) (w 0x15ca35fc48f0969 0x11941e146c1881a 0x1b16139801c8d87 0x1b1e1e2845d0779)) (q (w 0x1b260e2821103fd 0x1a32365c4490b19 0xf4c2b146cd8522 0x1b461e485668d9f) (w 0x15e2369c3cf0ac5 0x14942c946d5887a 0xb8e17183aa8daf 0x1b662318331080d))) (q (q (w 0x1b6e0e2821503fd 0x90a36ec1cd03fd 0x64c14446df84c2 0x73436f46e18b12) (w 0x16341b2858a8dbf 0x1b9626885628dc7 0xef2373c50b0039 0x8742b346e988aa)) (q (w 0xd7e1af85888dd7 0x162a376c1a10055 0xbec26146ef8a32 0x1b7614586dc8de3) (w 0x1b9a25fc48f097d 0x145c2c446f38a12 0x1bde138857c8deb 0xc0a37cc0ad0491))))) (q (q (q (q (w 0x156c27446fb858a 0x1bfe12782288dfb 0xaa380c1c70d31 0xd741af47038536) (w 0x16e42f685d286bf 0x16422e9c0230512 0x87c2b347058a3e 0x1c1e09e8200843f)) (q (w 0x130a384c50f0b11 0xbdc1e0470b8a4e 0x143c2c5470d88b6 0x32c1aa86e68e1f) (w 0x1c4617d83be8dcf 0xefa389c45b0905 0x9c40f547158796 0x1c6614b85948e2f))) (q (q (w 0x166614c852d0b31 0xada34bc4330d2d 0x1a5a071c0e301de 0x1c6e2bc857b04e6) (w 0x7438ec2750af9 0x1c6c28585090d2e 0x1c7e294854e8e37 0x502390c35105d5)) (q (w 0xbfc26184c70a52 0x1fc01547238016 0x7421d850c8e4b 0xc04385472786aa) (w 0x14a409d84c48e17 0x1b1613a86c48e53 0x1bca01fc03f0101 0x1cae2be857b087e)))) (q (q (q (w 0x1cac36285090da9 0xb1c1a282ea8dab 0x16ec2f585ee8e57 0x12c2396c0230a36) (w 0x13cc2b7472f85b6 0x9f412582b68e63 0x16762cf859c8e67 0xe822cfc4170add)) (q (w 0x169c00a4735809e 0x1cde14b85928b4f 0x15c2349c6930045 0xb64258473989e6) (w 0x1cee10882ba85b3 0x12ca39ec5110979 0xcdc203473f8922 0x1d0e213857c8e83))) (q (q (w 0x16323a2c13d0995 0x4442ae474784fa 0x1d2e16d839e8e93 0x1d3600380090951) (w 0x24a3a7c1b30ab1 0x127c273475180f2 0x1d5627884b08ea7 0x1a9210fc3d7043d)) (q (w 0x125c25d46a5894e 0x1d6612785728eaf 0x1d6e273855b0485 0x1d023aec4090ae5) (w 0x16523a0c009015a 0x9fc2c6475f8522 0x1d8e28885888ec3 0x3ea3b2c1c50ab9)))))) (q (q (q (q (q (w 0x8c2dc85ed0b8e 0x16de2db80228ecf 0x15723b4c38b0e95 0x123c2ac476b8396) (w 0x1dbe02080ae8edb 0x11da272c4e50491 0xf1c3444771816e 0x1dd61e486ba8ee7)) (q (w 0x15723abc5110ead 0x6d40ef4777839a 0x1de6163833683bf 0x19da2d9c5f30b65) (w 0x158a3bdc48f0922 0x9842be477d8792 0x1e061a6854c8eff 0xeba3c1c2990055))) (q (q (w 0x6cc31947858792 0x11bc3c14633836a 0x1e1e2c8859308da 0x14ac29687030b29) (w 0x1e24237802a8f13 0x1e1e3c3852d0a56 0xaa3c4c3d30dc9 0x1cba237c46f08da)) (q (w 0xd3c1c4478b891e 0xa5403a81fe8f1b 0x7a406680648f1f 0x10ec00e479183da) (w 0x10f400e47938872 0x1dc42b94795887e 0x9fc11447718836 0x30c1a447978376)))) (q (q (q (w 0x12f21a4c2490482 0xe1c2a744bd891e 0x1e6e17e83ba8f33 0x1e7607f80ab01e9) (w 0x1e7e07080bf0209 0xeea3d0c2f30775 0x58412047a3888e 0x1e9e22485888f4b)) (q (w 0x9023d4c4490ec5 0x10342b747ab82ee 0x45408982408f5b 0x4ae087812a8f5f) (w 0x9023d8c2610af5 0x40415b46fd8dfa 0x1ed61eb85668f67 0x16ba3dbc40d0cb9))) (q (q (w 0x7822d7c0150bd6 0x11342c647b98176 0x7da3dec2870f77 0x520c8c1930322) (w 0x15bc12b82550832 0x95c2b947bf8ae2 0x8a3e1c41b0f83 0x56412045b38b66)) (q (w 0x1f1e282857a8f8b 0x1f2628085030039 0x1b9e2bd86e70af9 0x52042c0470109) (w 0x16a43df84f909ee 0x144c01185b50bea 0x2fc15a44f78f86 0xddc1b5854e8b53))))) (q (q (q (q (w 0x1efe27f857a8b6b 0x13b23a1c2610e85 0xd143bc47cb8662 0x4ae0bb812a8ef3) (w 0x1ca2351c49f0d45 0x85c3c747298946 0x1f3624886a88f1f 0x52002c5a50009)) (q (w 0x16ac00a45a58b5a 0x562d880148b57 0x8a2d6c5b90045 0x178c1ca40238b76) (w 0xe562f283948b63 0x16c22dcc5f30b95 0x17d42ed45b18be6 0x16f62f885bc8b77))) (q (q (w 0x122e0c5f10b81 0x17b42d240058be2 0x16b62f685ac8b4b 0x52011c5eb0045) (w 0xa2c36f40158bae 0x175e25087228b97 0x176e273817b09dd 0x49a168c33305a1)) (q (w 0x60e0f681eb0306 0x7fa2f1c17509d1 0x33c1d545e580fa 0x2bc20245eb8762) (w 0x7c40e481268bdb 0x128426145f183d6 0x17d6252855c8be7 0x1b7e25381c90ab9)))) (q (q (q (w 0x12c2391c4910961 0x1f463bd87cf89e6 0x2ba3e9c7230cfd 0x13cc33f47d581da) (w 0x1cf23e9c7d30faf 0x176c0b14497892e 0x1cf6014836f09de 0x13a23ecc7c909cd)) (q (w 0x132a3edc1610f92 0x39c08247dd8276 0x1f7e279863c81cf 0x836304820d0bed) (w 0x1f86030826f03d5 0xefa1a4c1610691 0x13aa3f1c00d059a 0x6ec0fb415382a6))) (q (q (w 0x181c105860883ef 0xbc1ad85a08fcb 0xfc4249849508ea 0x102c2ac83a107e6) (w 0x1634141828106b7 0x1fa624786608fcf 0x10543f5c2dd073d 0x3ec2d285c68fdb)) (q (w 0x171e0e7814281f7 0x14122e0c5c10b6d 0x9d62bc857d04ea 0x15ea2b3c2210acd) (w 0x10fc21e85050d8a 0xf8c2b3443d84ea 0x26e04d868e87c7 0x156221fc4cd0ac9))))))) (q (q (q (q (q (q (w 0xa0434945058922 0x9fc0fc457d8506 0x15ae110856a8fdf 0x7fa3f8c40b0741) (w 0xe442ac47f380f2 0xef224dc49b0feb 0x1fe61e587f780f2 0x16323fdc1af0a99)) (q (w 0x145428985b70506 0x18223fec4490f4e 0x52c08547ff8ec2 0x126c1c980050242) (w 0x4dc24881b50ab2 0x1e9c3fe85150b92 0x11243d487ff03e6 0x185a085c61d0c22))) (q (q (w 0x42e085861b087a 0x1209bc3c90d65 0x1b5431740058726 0x17da085c6130216) (w 0xe2c3f3414b809e 0x6d430786110892 0xe2c205874a8727 0x126e1eb8566887b)) (q (w 0xe361c6838f0b39 0x18be205838b0e69 0x12d23d4c2190f69 0xe760f18553073a) (w 0x184c30e810b0725 0x1ed63a586228727 0x264140822506b5 0xe2c22483f30b1a)))) (q (q (q (w 0x189431486270816 0x26608583930c62 0x186a085c36f0ef1 0x132a04cc0990e36) (w 0x55c274422585fe 0xb6c25b435b894e 0xc1e18384788727 0x1ba318c35f08e9)) (q (w 0x1be0fc81910b82 0x1a4a160c2c10ab1 0xb6c1d1418d831a 0x1f9e180802a8b83) (w 0x1c4603c83d50e21 0x1c23fec11302c5 0x14443384071806a 0x200617d83c28fff))) (q (q (w 0x1a1a378c4cf0de1 0x112c31845bb8b76 0x184c20b87588c63 0x201626885689007) (w 0x53a401c8030131 0xc1ca44d989b2 0x1c404240038002 0x168c0b6822b013a)) (q (w 0x16b434385c50b86 0xa0c0da844b08e6 0x1e12038c28104fe 0x135c0a74085808a) (w 0x106407d8478872b 0x3ee225863106be 0x321afc4470ff1 0x73c0e883ab058a))))) (q (q (q (q (w 0x11ce03c81ff0e2a 0x3ee2d180fb0d0d 0x15c40ef841902e2 0x135e12787590f86) (w 0x2741158121029d 0x16242e285b909ee 0x11c03885a50b4e 0x77c0f0841902e2)) (q (w 0x135c3ac87c30ae2 0xa0414181b5049e 0x10241e5847280e3 0x183c30485f70eb2) (w 0x81c107827f04fa 0x1862038c3ed00e2 0x183c30480710eea 0x1c6401809904fe))) (q (q (w 0x51e08e8025028d 0x89c2c581710319 0x15c420c81b503be 0x11343e1824f0eb2) (w 0x17da0c6c58d0896 0xd7e3f2820f06be 0x81c1af86d10c31 0x1c4307818d0b1a)) (q (w 0x179a038c8030132 0x184a0c6c4210b4a 0xd404e407180e2 0x1c430e40d981b2) (w 0x1844206875880e3 0x105c3db435f8c26 0x1c41af80988843 0x2661a1838880e3)))) (q (q (q (w 0x9441a1c4fd0ae1 0x94419d869286bf 0x15cc2b784750c62 0xa062c682810506) (w 0x1fba038c0710c0d 0x9343dc43898376 0x16b42f48452849b 0x9360da824c88a7)) (q (w 0x1012239c13903f9 0x129c2ae44d781da 0xffa2e1c1cf0b73 0xc2417344d789ae) (w 0x1f5420245e7858a 0x42608483948bd3 0xeaa1cac42d075d 0xd141734715878e))) (q (q (w 0x1fda3dcc2c70f6f 0x9442b847ef87aa 0x11ce0e784728fef 0x106e20d82530ae5) (w 0x1d42344c3cd0d11 0x1d46081821707a2 0x1f1c3fcc2730f25 0x9d613a843b04ea)) (q (w 0xeba2e0c04f0b81 0x40c24247c78846 0x201e1e786ba9007 0x20260838169029d) (w 0xfca405c03900c5 0xe14245480d8716 0x20461ed86ba901f 0x204e1df83730df5)))))) (q (q (q (q (q (w 0x1312389c3810e25 0x113c37a48158a3a 0x205e0748080889f 0x156240cc21503f9) (w 0xd0a0dbc495036e 0x5e4124434384aa 0x134418c41798486 0x6400b850c8633)) (q (w 0x206e02f81ea8a1b 0xeba091c1230e7d 0xdbc202473f878a 0xb7416b868e903b) (w 0x20861eb856a903f 0x208e24984950b39 0x11ea412c3cf0dd5 0xe7a07cc37b01f2))) (q (q (w 0x1bc2255c5590956 0x12bc1d148278a3a 0x12ae255856e9053 0x162a415c15f09d1) (w 0x10020c8c2850322 0x93c2b8481d903a 0x1eee14187ba905b 0x902417c25b0481)) (q (w 0x11842ca483184c2 0x174412c44618536 0x25412145d18b4a 0x11242c683f304fa) (w 0xa1c03681f89067 0x20de19e856e906b 0xa1c0fc80dd0b19 0x7e628985b281bb)))) (q (q (q (w 0x15a2143c24b0eb9 0x1b8c2294569879e 0x57c277475d8b1a 0x20ee0cd84e89073) (w 0xe8241ec3630975 0x15ca41fc38b081e 0xd741bd4841881e 0xe3c2ac435d88f6)) (q (w 0x6840a141bf837e 0x85c03c86dc871f 0x35406b858c9087 0xffc1bb84e681ab) (w 0xcc429084e681af 0x211e1c08548908b 0x20ea424c5110b15 0x1e7c15a483b8346))) (q (q (w 0x20ee41d81429097 0x15ca228c4510b19 0x127c413484d8826 0x127c297882a909f) (w 0x214609381e88a5f 0x15ea429c0cb0209 0x30c05748558a16 0x21661a982e690af)) (q (w 0x216e06880c50489 0xb6242ec3870915 0xf6424142d989f6 0x9a42bd485f870e) (w 0x7060e0855890c3 0x218e293845b06f1 0x72002c3910009 0xeaa432c35501a2))))) (q (q (q (q (w 0x12b42ac48678792 0x98c132801c90d3 0x21b60b084ec90d7 0x21be100838f03fd) (w 0x49a3dbc6850f6d 0x7c40fe82410226 0x21c600b828b0422 0xa2c43880c10d19)) (q (w 0x21c602f83ae8d1b 0x2162439c1c70ab9 0xb2417348598592 0x21de056840490eb) (w 0x15ba43cc2c905d5 0x13cc259487b881e 0x19e046806690fb 0x14a046c4fb0add))) (q (q (w 0x2b412345bd8b7a 0x2206166830290ff 0x1e42441c38b0fe1 0xffa442c1ed0072) (w 0x9f438748878666 0x7fc2e382029113 0x107e20f85728407 0xc0a2e3c007015d)) (q (w 0x47c0f4488b8596 0x124439c84b30496 0x71440c488d89e6 0x1aec24d80809033) (w 0x224624784b0911f 0x14642c5818f0979 0x14661308580831f 0x1e42449c00b05d5)))) (q (q (q (w 0x164a44ac007021a 0x58427448978522 0x226e08781269133 0x1bd208ac1150281) (w 0x1c437489d8896 0x22160e28791110a 0x80e03c82170405 0x71403c82130401)) (q (w 0x7de13f81f6913f 0x222a40bc03d102d 0x66c3fe488b86da 0x4260b681088ffb) (w 0x1f720b6c4a710d9 0xddc39e47dd8946 0x16162c280708e7b 0x1792436c0c10039))) (q (q (w 0x13d409145e583a2 0x13d626a87d08247 0xef22c2c1d70b09 0x68c01547d180fe) (w 0x228e07786a09143 0x1642452c1030911 0x2282236c46d0a62 0xd44222453181e2)) (q (w 0x1cac20383ff018a 0x197c2078668914f 0x228c2c844218842 0xf405748a98b2a) (w 0x22b600b84449157 0x187a19bc347066d 0x1c8230fc6210376 0x3c18c8317058a)))))))) (q (q (q (q (q (q (q (w 0xf9440284830442 0x1f3a18cc4d1070e 0xd8439643e58922 0x16342c483f10326) (w 0x1f3e20b873086c3 0x1312402c31b09b5 0xf3c1dd48af827e 0x22ce1e9888a9163)) (q (w 0x153245ac4f10f15 0x11f623e81010f92 0x262310c0710c41 0x3bc021436786ce) (w 0x1ee03d800c916f 0x1e4c45cc6c50afd 0x152c2a481af070a 0x22f60d782ba9177))) (q (q (w 0x18b2282c1bb0a09 0x29412348bf8a22 0xc041c088629183 0x22ae07488aa90c7) (w 0x754461c1d30019 0x2c1978164918b 0x129c0ce8162865f 0x58a463c4e709d6)) (q (w 0x232627684e7033e 0x72465c42b0809 0xb9a466c435086e 0x233e1d783b307b2) (w 0x22aa468c0390101 0x1b0c1ff88d3818a 0x131246ac371080e 0x228e10084c71146)))) (q (q (q (w 0x17602e821b0be1 0x21f246bc4f30f15 0xf2c1d8487d8922 0x10bc215801c91b3) (w 0x23760b985d091b7 0x90246fc5210055 0x1b8c39648e182aa 0x9a400e48e38b16)) (q (w 0x97400e426984d6 0x574015426b84be 0x239621b87c882bb 0xeea1efc3df0dc9) (w 0xcac00e46e58792 0x239e20083ff014a 0x9b6137826d0039 0x1fcc3c7870d0dd9))) (q (q (w 0xf9c0e2889f00f2 0x23a610b86dc8e1b 0x58a0fcc51503f1 0x23ae27584e70236) (w 0x6540e984ff02c9 0x74062885b0486 0x2c20c0c3550302 0x1e7c07081d5084e)) (q (w 0x740bd82450482 0xadc15980cb0442 0x7c20bdc3550302 0x440494181824e) (w 0x19400b812691db 0x128400648ef8f22 0x1f9c1e148f18946 0xccc46448f3827e))))) (q (q (q (q (w 0x149c294802a91eb 0xa54149802a91ef 0x23ee0cc854c91f3 0x1f9a47ec28b0485) (w 0x81247fc2950526 0x18a480c07f052a 0x164a481c3b10bd6 0x149439b49058a5a)) (q (w 0x25e04b809a8a4b 0x21c204dc05f11b1 0x156c0f647378796 0x241e0e1855891b3) (w 0xaa484c35104d9 0x1012485c5210a46 0x2152486c81d0ef2 0xa4c15c427784ee))) (q (q (w 0x1f2443588c090ab 0x23060e384e90a02 0x12d242fc42310bd 0x118c1ff490f8922) (w 0x244e251855c9223 0xb9c48ac30f0775 0x24663e98680922f 0x74c0d787490311)) (q (w 0x8f41ff8323003a 0x1d2640e8231014a 0x1d1a40dc21b1035 0xa4448dc919088e) (w 0x1d241b7816d05a6 0x1d2640e82310b02 0x246248ec4f50c2d 0xc241dd491f8b1a)))) (q (q (q (w 0x8440f44921861e 0x1982492c26d1247 0x6d437f4497892e 0x64057881c8dff) (w 0x1d24005800705ce 0x3040574749804e 0x20762c2860a8183 0xc3c18484630775)) (q (w 0x3ac20147498e92 0x47c25a492781e6 0x1c2f649298ef6 0xbac39589270032) (w 0x67427445ed8016 0xa34015492b834a 0x24be20180ab125b 0x24b2487c90f0cfd))) (q (q (w 0x1d24395892f01e6 0x56c08e45ed8bda 0x24be253892a823b 0xb9c00c80af1219) (w 0x24c6012800b000e 0x1c1d780c11219 0x243e2c6890e9267 0x94498830f1265)) (q (w 0x10022f6c92f0bda 0xaa497c0f301d6 0x17b63a4892f0bda 0x24b2498c1250311) (w 0x17b62f68749125e 0x1d2618482c505d1 0xbb2499c34b0a99 0x1e2a49ac30d0696)))))) (q (q (q (q (q (w 0x196c340867b0fae 0x24d42a6478b8cce 0x3023ebc199034a 0x111c48f49378076) (w 0x24ee10881829273 0x1cac49389110055 0x24f60e287169223 0x247a3ebc7d71221)) (q (w 0x24fe223891185a6 0x245a4a0c1290311 0x1de41a282c706da 0xc3c1d7491787fe) (w 0x1e0e23487829287 0x245e48680eb122e 0x251633e85110cf1 0x24324a3c0710c15))) (q (q (w 0xbf40064949926e 0xef41dd802b00fa 0xc3c3dc83fe9297 0x25264978949075e) (w 0x25224a6c4630055 0x1f5c13e82d31272 0x47c4874917922e 0x18ae45f862a921f)) (q (w 0x245a0f6c1c503d9 0xb1c00648bf8af2 0x244613e8910922f 0x245c1ff828d1299) (w 0x24bc45f890d015a 0xf5c40b48bf8bda 0x21da49cc3c30776 0xffa1b7c02b06de)))) (q (q (q (w 0x231a48bc69b122e 0x231a0a9c1a502a6 0x1cf41bb88790036 0x249c0a9802b07fe) (w 0xe435a473d8e56 0x341878309075e 0x6940a986850f6e 0x1ad62f688bf0e7a)) (q (w 0x10043dc89371285 0x24bc4a647b787fe 0x1cf449787b70d6a 0x101235ac5ed117e) (w 0xaa39ec4eb047a 0x1cf639e88c786ee 0x17b4443869b0019 0x1ad2493c6b5117e))) (q (q (w 0x1ee439e4949851a 0xb84006473d925e 0xdbc45f85ed0e7a 0x24bc35a89271292) (w 0x21ac0f7436f8fae 0x31407580ae8bdb 0x101c0798782815f 0x101a35ac009015e)) (q (w 0x1c84004873d815e 0x1ad448d836f0e56 0xdbc390872b05a6 0x1b1448781888d6b) (w 0x111c0cc819d04fa 0xddc3fd41998d2e 0x1a5c0cc802b0f07 0x1ad4203846501e6))))) (q (q (q (q (w 0x24d43908009015e 0xdbc1a882d30e56 0x3ac3bc8406815f 0x1fea0ccc02b004e) (w 0xc3414c81990a56 0xdbc46d835105ce 0xb1c39e4199815e 0x11941b781990012)) (q (w 0xf0445584068333 0xa9601482a48d6b 0xd442f383a70775 0x7aa39ec36f015e) (w 0x69447d47d78422 0x2bc2168910917f 0x1cf4223819906de 0x10bc1d386b4815f))) (q (q (w 0x24541a882ed0f72 0x6661b783510bce 0xfdc23181530055 0x2bc1b7819901e6) (w 0x54e021800c815f 0x1f2a0ccc1c51275 0x1cf60ab802b094e 0x24923e5c21303d9)) (q (w 0x9c15248fb838a 0x33c06881ee854b 0x24460e5800c921f 0x10a400e49158392) (w 0x157436f8910924b 0x8e411781889223 0x8e6390836e845f 0xeea2f6c1c70bd9)))) (q (q (q (w 0x129c0a9492788ca 0x74c09441538ab6 0x56439e8940925f 0x12d239ec61b123a) (w 0x17b408f855d091a 0x9740d7873d038e 0xb9c267828d051e 0xea4057835105a6)) (q (w 0xdbc11c842d11b6 0x11a429583788473 0xa7e14f82a10056 0x246c49588df0d09) (w 0xa7c16482d301e6 0x8e416382c5126a 0xde4015429f815e 0x24a40c488bf0a7e))) (q (q (w 0x8f4118801d0d22 0x229c20384290156 0xb1449a82d3053e 0x133c0578239058e) (w 0x1c6c1b7835105da 0x8f60ac84ec8463 0x24fc203823b0ab9 0xb1c057827d0522)) (q (w 0x8c41b7842d0592 0x8c446d823d0472 0xb2416380af06de 0x134417340af8472) (w 0x8e60e3892e8463 0x8ba11ec4d105d9 0x1b5c269422f8472 0x9c3bc429f815e))))))) (q (q (q (q (q (q (w 0x1c82150c3ff0f6e 0x11ac015436f8846 0x6b42a6437988d2 0x16541bc852d08d7) (w 0xa7e14f830d015e 0xffa1bcc42d0e41 0x12363dc82e706a2 0x14ae31e87df0e45)) (q (w 0x1a2a1f2c3e50c95 0x19e433e863f0a22 0x248424646858c9a 0x14ac13f83e48daf) (w 0x193413f863e87cb 0x1ede48f83e50e7b 0xf942c647df9232 0x251a1f2c9190d0a))) (q (q (w 0x134c10284c10ed6 0x1f5445580410fbe 0xb9c17480191196 0x10622382d30f72) (w 0xefa260c211128d 0x101400c86859156 0x1c84455c2eb0e56 0x246e169891891bf)) (q (w 0x18ae2c482110c55 0x179401584730019 0x18aa48fc46308ce 0x111c48d891f103a) (w 0xb4c02084cf07ca 0x1b5c223829f015e 0xa7e294846a8083 0x10636b84550081)))) (q (q (q (w 0xa861ff82a10e55 0xf9602086d505d1 0xe54076c0ed126d 0xc243424395921a) (w 0xbac39584050032 0xa841f2830f072a 0x18da020c04106f2 0x4e401542a184fe)) (q (w 0x187a09cc1fd001a 0xd6c00643798c66 0x147c0578592872b 0x14743a943e58082) (w 0x101230fc7b909a6 0x72076c3ff01da 0x2840548395872a 0x129c0ae84e88143))) (q (q (w 0x57601c800c8153 0xcc4054862b877e 0xc3c45583af01da 0x242c020861f0612) (w 0x93c115461f8082 0x18402d83948c67 0x10041d78459128e 0xcac39583e50142)) (q (w 0x187c26b87b9061e 0x24c400643958082 0x18402d826d003a 0x1b5e07f885c8d0b) (w 0x1b5c4a38685075d 0xc3c1ca853f09c6 0x135c195872b0f72 0xe561f280410c3e))))) (q (q (q (q (w 0xadc159821b10a5 0x236c0d7836f015e 0x138e1a8826d0e42 0x38c07081531221) (w 0x251c13684e3056e 0xea446d836f035e 0xf941ca83510e42 0x1de2020c041015e)) (q (w 0x724489415386e2 0xdbe22a83ba8393 0x54e2cd815307fd 0xe5632487610c75) (w 0xf96273819f09d9 0x16a2271c4170cdd 0x147c2cb459b8186 0x8a40c5814e8b2f))) (q (q (w 0x11a43bc418b8456 0x1dba114c401080a 0x6a40c440c38186 0x35e19880d68353) (w 0x8ae07880e90805 0x193432384170c89 0xf601e800c8b53 0x81230fc3730605)) (q (w 0x19e2043c1fd010e 0x4440c1420589c6 0x71410a81ed0aba 0xc3c3a488de8223) (w 0x4fc0fe41ed85d2 0x3b607683ae89c7 0x8c43dc83510792 0x10602081ed09a2)))) (q (q (q (w 0x4e208ec11d0055 0x7b636d82150456 0x20ba115c18f0d25 0x135c231802b02b6) (w 0x21dc0e3800d07fe 0x1a1602080af0e56 0x1a1236dc4170cc5 0x55400646858e42)) (q (w 0x71c435801d0482 0x1c8417284d28e43 0x2bc1d7806100b6 0x32390c0410d0a) (w 0x1c843a4c8730946 0x10434283af00b6 0x71c12d881a8e43 0x21dc3a484d28ea7))) (q (q (w 0x104390830f0f72 0x5540ac84a88e43 0x21ac00e82410aba 0x1d2603081c705ca) (w 0xc0c0f68817077d 0xb9c24688cb08c6 0x71c05787490f72 0x16c43880410e42)) (q (w 0x1c842668685075e 0x7b634287210792 0x236c43587ab0bd9 0x1a140f683510752) (w 0x7b602080af038e 0x2382342c1610491 0x4ec015472184ba 0x118c0e984a3023a)))))) (q (q (q (q (q (w 0xdcc1bb84ca8277 0x128c0e9855c8e93 0x6c096813a8edf 0x7b443b800d05ce) (w 0x133c24687b909ae 0x7542ae412d8082 0xd14052801c8277 0x32246c3ff0802)) (q (w 0x245c085877990ee 0x2bc0a947ab8082 0x11a4482802a82a7 0x8a405580af02a6) (w 0x1c8424641538082 0x1236231811c8453 0x1eac0e980af0451 0x1c240d342298082))) (q (q (w 0x45c231802b035a 0x135c0e984470aba 0x42c20282370c3a 0x4ac08d848c8e13) (w 0x2bc38482410f5e 0x42c26b87ab03a6 0x54c0f680410452 0x8e429f818882a7)) (q (w 0x2bc12e82410dfa 0x54c02088e702b2 0x8e60e986848453 0x1236202823709d9) (w 0xeba342c1d50019 0x1043bc872b0c56 0x4b42698309061e 0xc260e987a4825b)))) (q (q (q (w 0x54c02080af025a 0x56412f801c825b 0x12341fe86850492 0x139212fc48d068a) (w 0x97c3bc855b07fa 0x5b41fe823884bf 0x54c114825f07fb 0x4b609680af0082)) (q (w 0x10426887b90ef1 0x2bc02083fd025a 0xffc1a2823082a7 0x54e09681530453) (w 0x1e12118c7630c2d 0x134417483e300c6 0x42c20280a510ee 0x54c02081ed025a))) (q (q (w 0xaa031c12d0452 0x35e26b80d707ca 0x5440cf89330039 0x4b613581888217) (w 0x54e1b583770a99 0x1e0c01581510351 0x74135800b0252 0x294269830d05be)) (q (w 0x18c163840509ae 0x5d40a9802a8353 0x74435824102a2 0x6a40e384d305be) (w 0x101426b80a5015e 0x1d220d4c063058e 0x5d412081cd022a 0x62208ac02b02a6))))) (q (q (q (q (w 0xb2408a81ab0216 0xac0a0874882a7 0x65c26541758016 0x1ddc0ba85290a9a) (w 0xb140a9801d0696 0x9ac00581290592 0x135c20280a5015e 0x54e0d48063058e)) (q (w 0x14a40a9834b08d5 0xb1c26b84630056 0x5920a9c1a900c6 0x42a08ac00b022a) (w 0xb241208115032a 0x6a40a981c704b6 0x101405284d7015e 0x18c16382c901ae))) (q (q (w 0x4560d6802a8217 0x5d622b8153856e 0xad448c84c10f6d 0x215c169844702ea) (w 0x243ea80bf09ae 0xb1c16480d7080a 0x119405780630216 0x135c42b8580817f)) (q (w 0x2408580bf080a 0xb1c1ff8063058e 0x223c1df40bf80c6 0xb1c26b82c50012) (w 0x212a085c0bf00c6 0x157411a856107ae 0xb1c05784050216 0x115405f80630592)))) (q (q (q (w 0x10142cd87d48217 0x17a2076c0ed0ac2 0x134407682ed0032 0x2416380bf0216) (w 0xada05fc0af00c6 0x65415940ed835a 0x1c8c30b410b8482 0x62636d867082eb)) (q (w 0x65631c84170c6d 0x6a623184670055 0x18c16380bf07fd 0x74c0aa824880c7) (w 0x2fc3428178817f 0xd4417583f911b6 0x10603180af0082 0x18c1fb83e50351))) (q (q (w 0x91205fc0410592 0x6a40a8815584d6 0x18c1fc88db06a2 0x1d943ef4151815e) (w 0x111c1698927128e 0x10405f82c9058a 0x18c211842d074e 0x247430d415182a2)) (q (w 0x2fc16982ed099e 0x2fe031835102a2 0xacc073808b077d 0xbb418786c5056e) (w 0x10cc0a882c506a2 0x1040d481ab084e 0x2bc03180bf0d2e 0x4a40d7812c8083))))))))) (q (q (q (q (q (q (q (q (w 0x22e13581590612 0x1041a885e70775 0xada057c063074e 0x229440b40bf8902) (w 0x179c3bb83c1080e 0x229c176830f126a 0x2bc43c872b0082 0x179c35a806306a2)) (q (w 0x10a439582ed061e 0xd440578041114e 0x218434b412980c6 0x179c35a80630252) (w 0x4a421982ed061e 0x1cac03183510082 0x2ac2034041815e 0x6c45640638056))) (q (q (w 0x3b614680ec815f 0x2292094c88b0785 0x1094492412d87a2 0x7b6291882a82a3) (w 0x54424383110909 0x3441a384448453 0x90c20388db02a2 0x916056869b02f2)) (q (w 0xffc05283270039 0x236c1d9425f8802 0xb260ea887e858f 0xac11d832d080d) (w 0xba6234869e8477 0xbae32884170ca9 0x23f2176c8db0801 0xb24461430d839a)))) (q (q (q (w 0x10142708333048e 0x9ac186430f84d6 0x93c0da82268623 0xb1e03082c6864f) (w 0xc2e1e1830b0779 0xeca196c3e10d05 0x23e40ff434580b6 0x102440283fe86d7)) (q (w 0x162422383a78e62 0x186c30b86150a22 0xf3424143c18e36 0x8440fe43f7870e) (w 0xb0c17843f9838a 0x13ec25843fd86c6 0x5dc44d42dd85ba 0xb4c3aa8040884f))) (q (q (w 0xdec06a8478885b 0x542d185e10d0e 0x23620c808c88d3 0x114a20fc257083d) (w 0x161c06f84bb06c6 0x224206fc48f031e 0xd5a1b1c4fb106e 0x11e6280832b084a)) (q (w 0x8a2246c1590039 0x1fea114c01d0202 0x8a61c382290a06 0x37e06f858b0a1e) (w 0xb42260c3410961 0x179409c42d1894a 0x71417b82f311f2 0xdec23d41398422))))) (q (q (q (q (w 0x3ec2b985df016e 0x112c22684170b66 0x10b423c80de81f7 0x11c4247844707da) (w 0x177c07c40df870e 0x1a1c2d980fb0b46 0xd8c2cf818f09fa 0x184c225844d082e)) (q (w 0xc14307861b01be 0x11e206fc3c109a6 0x121a07cc5010082 0x9f407f82b7050e) (w 0x1484291858b0056 0x3e4114850f0a7e 0x37c30a40fb870e 0x29424640df8e36))) (q (q (w 0x21ac0e382430482 0xa3423e82b6850f 0x15f223cc523035a 0x1154114447b8836) (w 0xe1c07c85890a1e 0x1bd427e846881f3 0x1dc41b1859f031e 0x183c30d80f90c26)) (q (w 0x37c1e084d3060a 0x8a6038864681f3 0x3e21fdc3fb048d 0x143c23540f98e36) (w 0x116422b85890056 0x1cca235c38701f6 0x14e42c6857108fa 0x3ec23584f10a86)))) (q (q (q (w 0x13f40c9846881f7 0x16242c6863109f6 0x19bc10287710b3e 0x19e4330830501f6) (w 0x134c06f80f90e36 0xfec27540df8782 0x1c5407cc8db02b2 0x30207dc86b038e)) (q (w 0x221c1a283b30142 0x6bc11740a18802 0x9ac46d80f90116 0x5641ad89408117) (w 0x3ec04588e7035e 0x1562060c26b088e 0x12ec14483fd03ea 0x30428784bd0b16))) (q (q (w 0x30624783050446 0x168c2f581670039 0x1764060860b0836 0x1a1c01185b70baa) (w 0x11342258363031e 0x217c30d8613078e 0x134c1e080df088e 0x10b41d940c18082)) (q (w 0x236c176886d091e 0x37c22380c10a06 0x10ac1ab40c18782 0x1404195838305ca) (w 0x3e4060861481f3 0x30626983c101be 0x3ee269845510bd 0x1c520fac69d0765)))))) (q (q (q (q (q (w 0x72045c0f90116 0x1bd42348167058e 0xc143b88363031e 0x1624287808a82cf) (w 0x59c038860b0117 0x10407d861b0c26 0xf0406f80f90182 0x39c050416789a6)) (q (w 0x9b420482b50fc2 0xe5414081c50422 0x163413e82870c92 0xcb42c4850f0ee2) (w 0x28633c866f0082 0x284038808b0c91 0x3e402080fb02ce 0x30426983c101be))) (q (q (w 0xf64080848a8083 0xb1c03089428117 0x29418740a191b6 0x28403888db0c16) (w 0x1f2446d808b09a6 0x3e402085030a82 0x1b5426983c101be 0xdec23a404181be)) (q (w 0x2860ea82448117 0x30625381d30691 0x924233815f0055 0x2b40ea82450db2) (w 0x3e60a888e681bf 0x18a07dc0cf03e1 0x1294199884503da 0x91445b802a82cf)))) (q (q (q (w 0xcac0b641ed83aa 0x81608182ba82db 0x23d2117c5230151 0xaa122c00b094a) (w 0x129c422822f845e 0xa261a185a6850f 0x11ea163c2db09e9 0x7741d142e586be)) (q (w 0x12cc0b7857083bb 0x1d8c32c42ed89fa 0x4ee3a6813a861f 0xada196c39d0ab1) (w 0x200a1a2c26b051a 0x148c23e434987ba 0x6741214357835a 0x106020861c86b7))) (q (q (w 0x12220b6c50102d9 0x241c2ce437b879a 0xf844384383871a 0x153404c84ea873b) (w 0xf063d089148133 0x26c1ce89091035 0xe741708914873b 0x1cc006439d8136)) (q (w 0xf76232859080e7 0x35e252833301ad 0x4a21f0c101090d 0x3bc07584070616) (w 0xa8c2c9430b88ca 0xc2c01542a38a5a 0xf7417485950a5a 0x62433e430b88ca))))) (q (q (q (q (w 0x106185804087bb 0x24a1fdc347080d 0x23521fec0e501de 0xcf4260442d86ea) (w 0xa6614c870288d3 0x11ae1ff88d3080d 0x11ee33185110ccd 0x11f632c85110cb5)) (q (w 0xeec246c88b08d5 0x191225dc3cf0dd2 0x134425d42a18542 0x2404044c18082) (w 0x198c23d83a689af 0xe9c1638616874f 0x1f3c32a42c78616 0x13441d382c70cb2))) (q (q (w 0x186c020830b0982 0x13cc16d8722858f 0x19dc33086570cf2 0xb1e02084d1058e) (w 0xc2e353848d0dc9 0xb1e163804109a2 0x157443784a502b9 0x44636f81c50222)) (q (w 0x2bc22280d10be1 0x11ac200815d0656 0x229c1e1893905a2 0xec46c43a78dbe) (w 0x49c12288c9001a 0xffc06280af0f92 0x4441d3888b080e 0x13444a3821d0dbe)))) (q (q (q (w 0x130402082c70e0a 0xee02084d10616 0x44633382db0cb5 0x10041ff888b1271) (w 0xb1e03e886e848b 0x154201dc71b0075 0xec2b2430b869a 0xc2e1aa830a874f)) (q (w 0xe9e1d3821d128d 0x101a235c74b0cb5 0xac07580ef0252 0xba4296856307a6) (w 0xe9c01d85910b2a 0xec18c84ba8077 0x4a61f4856a8077 0x12a2174c1a50a6d))) (q (q (w 0x22cc1e14319859e 0xbc0c543a7877a 0x61e0c38864891b 0xcba061c2350185) (w 0x84449e42358052 0x12a625387da865f 0x1a3209fc13f0fcd 0x128c3a244bb838a)) (q (w 0x13860da86328983 0x1c32272c50b0ff5 0x74c08e44f58426 0x17600b805c823b) (w 0x42a0bdc57702f5 0x744163410b851a 0x7b605681ec858f 0x144613b87930ded))))))) (q (q (q (q (q (q (w 0x172132c2650975 0x5ec3d8405d84de 0x9be238858482f7 0x13da163c007058d) (w 0x1e342a544bb8a2a 0x143c06044f78a9e 0x3062c6858904fa 0x10cc13486f30af5)) (q (w 0x18a134c77f0862 0x7340fe452d8666 0x5e60bc81648a6f 0x14e6291815f1181) (w 0x2ac123816d10d5 0x14e446085210056 0x5b60e384a702c2 0x8dc20283190ab9))) (q (q (w 0xacc0648104846f 0x205c20340c98572 0xeec1de82cb020b 0x101c19b84008633) (w 0x41229cc817066f 0x4161dd83bd1116 0xef418c82f70a71 0x74c2dc43198776)) (q (w 0x14fe49c84068a73 0x15cc2b884f307b9 0xb3c166853e8a83 0x6a42918838859b) (w 0x91a167c4a50666 0x5ec3bf435b86b6 0x9243cf82b882f7 0x45c0a181970336)))) (q (q (q (w 0x8643f985370eee 0x3229fc28b039a 0x154605284070666 0x1b64015456b888a) (w 0x37c056828f051a 0x5941a381548aef 0x9c01280ab00c6 0xd1e2b5824480c7)) (q (w 0xd1c28081670019 0x37a0b3c5770a72 0xd1e2338463125a 0xb3c1a385390019) (w 0x59e38d853f02ce 0x57406f828d03d9 0xbdc1798539001a 0x37e1e983bb077a))) (q (q (w 0x54a0b3c78902cd 0xf0c20382fd0186 0x18c4298081074e 0xa3411d40c3801a) (w 0xb342ae80c3051e 0x1502061c49b001a 0x54e30d82410496 0x18543c587570c2d)) (q (w 0xa3c04083c305de 0x74c2ae811b02a6 0x59c24d813b0186 0x1c6c29f8245015e) (w 0xd6c06680668187 0x754056802b0086 0x143c2c4878a8087 0x56c08b81a700cf))))) (q (q (q (q (w 0xac2ae828d035a 0x1584085415383a6 0x4ec2ae82370fc6 0x158444583be8217) (w 0x8cc11f82b3080a 0x1e02085c28d0216 0x42c429834506aa 0x6b403381a709ee)) (q (w 0x54c0a281a9051a 0x119c09d808108c6 0x59c06184470936 0x1982033c53f0e36) (w 0x1e2403340c388f6 0x6b414980c880cf 0x118c10c849b0056 0x326033803b08ce))) (q (q (w 0x39c04c819d0571 0x6b400680590f92 0x1662fa81830a46 0xb441f283530479) (w 0x156c0e5800d0666 0x1bac1da802b00b2 0x251c10e86df0d6e 0xec23384630936)) (q (w 0x185a02cc78900ce 0x183c1ca830f11ae 0x1c6c064861b0f16 0x164033803b088e) (w 0x1d7c01d40598f12 0x14b202cc05908ca 0x32033c025004e 0x19c05580a10472)))) (q (q (q (w 0x26606382ba80cf 0x1be2063c15104bd 0x37c18c40c983aa 0x1d0c24d86bb020a) (w 0x16422a83cf0076 0x16623e86568077 0x37e26388a10985 0x19e033852f0055)) (q (w 0x1f22073c3930cb1 0x19e05080670aa2 0x2ac06f82cb0019 0x13da082c3ff0802) (w 0xac17a81ad0a52 0x414057806301be 0xec2668067001a 0x1c2c3b782690142))) (q (q (w 0x133413480a111e2 0x1a8426240638076 0x1d02033c0df0dda 0xdb426040a187f6) (w 0x344164410b86e2 0x19a0a2c44502ca 0x18c01d84cd051e 0x18e01d84cd0e16)) (q (w 0x28605680a10d35 0x2bc01483230289 0x2b434d80a1080e 0x18c251849f11e2) (w 0x39a031c03b04d2 0x140c27440e790fa 0x3e628e80f902b2 0x6ac38f847f0ac5)))))) (q (q (q (q (q (w 0x38c3ce4145899a 0x6bc0a2802b051e 0x414063842504d6 0x3e426680a1001a) (w 0xcda063c03b00c6 0x2c394802b0156 0xec26680f9018e 0xc0445840c780c6)) (q (w 0x18c01d80c701c7 0x38e071803a818f 0x127c07180a111e1 0x18e031803b018e) (w 0x1312050c4cd0da5 0x922063c19b033e 0x1f9c06f40e382f2 0xdcc1bb84c281f3))) (q (q (w 0x3406380c8820b 0x37c17f806701f2 0xec2668063020a 0x19c394802a80cf) (w 0xec03184cd020a 0x340ea80e280cf 0x119c0334025804a 0xedc021406780c6)) (q (w 0x15942b188f108c6 0x133403380630d6e 0x3cc01240438076 0x128c24f80430156) (w 0xec03180670942 0x10e4778182804b 0x13ac3dc885909dd 0x5dc12340638f72)))) (q (q (q (w 0x19e0e385ed04c6 0x31e19e833908e9 0x3261b682cb066d 0x1d7a020c4cf0081) (w 0x32420340e388ca 0x3e623285988193 0x60a082c17702c9 0x44c0a041458946)) (q (w 0x3ac06486c282a3 0x3e4015859501de 0xa6c2cb40c988ca 0x32423280f90056) (w 0x38c21685908193 0x1652064c4650192 0x178c2a540e3853a 0x140c640eb8a06))) (q (q (w 0x76412b85590b56 0x1244398873908d2 0x3be43e81210246 0x3e617c837d0629) (w 0x1992091c49d0ab1 0x108433686730816 0x1a9c30f83be82a7 0xec448180390012)) (q (w 0x3c437d86e482b7 0x204c3534167804e 0x59c46841778792 0x194067857e82cf) (w 0x5e626686b680cb 0x67632f8133073d 0x10a0cfc1950c7d 0x67201cc1830072))))) (q (q (q (q (w 0xc425540438716 0x76c41185588063 0x16942df803100a6 0x5cc05c833f0b4e) (w 0xe2c420856f073e 0x14e02683a08063 0x37e1dc80f101bd 0x60e33384170d01)) (q (w 0x6761d883510f09 0x21020d3c3870625 0x1d9c23b41a98496 0x142ac41ab8c62) (w 0x31e063839e8397 0xeaa0e9c2db0bf5 0x64c2c641d586a6 0x6ec35441938b12))) (q (q (w 0x18400e41db8922 0x8ce10987f283db 0xad211bc49f1029 0xa3c15b42398d8a) (w 0xbec1f5423b84d6 0xaa11ec3c3077a 0xa3c120423f851e 0x6160c281268483)) (q (w 0x9160308437075d 0x90a124c4990fe9 0x71c123425f84d6 0x150c04c85f0848f) (w 0x26613886f30a16 0x160a032c1e700c9 0x74c2fe41e784e2 0x40c1f3848a83a7)))) (q (q (q (w 0x9a60d6885484c7 0x8e421c85090af1 0x22f211cc103052a 0xf44245427384e6) (w 0x8e4015829b8702 0xa6a14ec10304d2 0x2174476429b8206 0x23a413d42c98206)) (q (w 0x4404780cd04f7 0xae40bf82c907ce 0xac14a8075056a 0x40c134829d0536) (w 0x3360bf827a811f 0x8e415a82b901a2 0x23c081829500ea 0x33415c40758bee))) (q (q (w 0x33606885f70206 0x18740bfc70f0a99 0x33413e8297054e 0xac1c0808f030e) (w 0x17dc081826900ea 0xa2c3ac860a80eb 0x181c30d8075056a 0x17dc081808f0812)) (q (w 0x336139879280eb 0x23c066807900e9 0x1fca03ac5f70206 0x1d2047c5f7039a) (w 0x181c10387e5041e 0x8e6279861680eb 0x81c303820f011d 0x80a047c7e50516)))))))) (q (q (q (q (q (q (q (w 0x1c414b82a30a4a 0x17dc3f2808f0c16 0x1d603a8607041e 0x152a047c05d0de5) (w 0xc2a0cbc1a3032e 0x15ec3628565055a 0x128c0a042038af2 0xa4180870b0992)) (q (w 0x1f34301427389ee 0x189a13dc7350bfe 0x9ee13d862d0f9a 0xa5e13d838b0c21) (w 0xa5c32e84490b1d 0x1f3432f42978c3a 0xde414b86710cd2 0x9cc28788f7051e))) (q (q (w 0xadc13e83d30f0e 0x1c9c0c384091042 0x142c3ca869709fe 0x158c10186f30196) (w 0x183a139c6bd0d6e 0x1a842a7427b84f6 0x4ec04083c306d2 0xd1411d802b0b6a)) (q (w 0xba427b4081856e 0x4ec04082a48277 0x1af43678221056e 0x32c39381870a12) (w 0x9cc2b2850b0de6 0x592040c20309fe 0x31442d82430232 0x2063c380808197)))) (q (q (q (w 0x183c308838b04f5 0x864154817b06f2 0x15942b186b707ae 0x1e5434b84ff0812) (w 0x20610180810a16 0x46630581b50c0d 0x80c37980810e39 0x4ee15086668103)) (q (w 0x71404c80650f21 0xe2c3074065865e 0x1c6c36a82038c22 0x9c404c857a84e7) (w 0x1c6c3084099843a 0x1b1437382ba843b 0x188a13dc5090a86 0xb6c0e986530c5e))) (q (q (w 0x10241cf8133072e 0x19438d827b0af2 0xe5c10c84cd058e 0x20426882730f52) (w 0x9ec2bd85790ff2 0x202032c2190102 0x1db430a40998132 0x4ce04084cd04e6)) (q (w 0x6cc3d888b50c45 0x1854304813306f2 0x19404084d1099a 0x17042fb40658132) (w 0x196032860e8103 0x19204cc28b02f5 0x11742c840658daa 0x5ee17f85f28267))))) (q (q (q (q (w 0x214a0e9c3e90acd 0x39615d82b301ca 0x9ce33787ff0ce9 0x146a13dc2910569) (w 0x1f2a010c01f0042 0xe64258429780be 0x19d214dc5530ade 0x17d4006429d8306)) (q (w 0x103c30742a18ed6 0x1e00380b0854b 0x32004c0090161 0x744006402d805a) (w 0x2b6056800c8163 0x3202bc0570019 0x29c006407d80fa 0x28e051800c814f))) (q (q (w 0x2c2006c05b0019 0x714119405b839e 0x1284251815c8163 0x154c2ab832c83a3) (w 0xc6018883e8467 0xa9e22680d508ed 0x6da115c3630455 0x190a119c1210466)) (q (w 0xbec1b742a98e96 0xb2648a855c858f 0x1ff2165c3db0d65 0x372075c23701d6) (w 0x7f2166c20b0366 0x145c41e42cf9146 0xd4417342d18dea 0xf1418083ba85d3)))) (q (q (q (w 0xf4074800885e7 0xf40748006807b 0x4040d7801c807b 0xbd613682b50566) (w 0x2c217bc2390c35 0x7141b542fd91f2 0xc3e1f3885c8617 0x152a091c1bd0245)) (q (w 0x211c47b802b035a 0x6bc46641bd91ee 0xc620780308627 0xaa18cc26f0c15) (w 0x132a196c45b08be 0x130403e81fb0942 0xcbe2dd832083f7 0x1f0219bc7fb1199))) (q (q (w 0x1bac0ad43398826 0xd161e486ea867b 0x1f421a3c8a90775 0xa2c29b436988be) (w 0xdb60d987cc86d7 0x2334241834b0755 0xb9c1d8434b803a 0x182a1b7c8d109ae)) (q (w 0x12321b8c071004a 0x321bcc0550002 0xec21bec4a10946 0x340a242e985d2) (w 0xe4e2ad84a30942 0xe661d582d30e45 0xdba1d3c0ff0475 0xf2437283bf01e2)))))) (q (q (q (q (q (w 0xf24359833c86df 0xed624a81c0867b 0x18721dbc1c51245 0xe3c3f943b98192) (w 0x22fa1c7c1c5113e 0x40c10282b9030e 0xafc1604187835a 0x123c1018558857f)) (q (w 0x210433542c1836a 0xb0612782c10cc2 0x54e2b681530eb1 0xb02094c4cd0251) (w 0x52c30743cf887e 0x52e12781b503c2 0xb0409483cf040e 0x8840a5412982a6))) (q (q (w 0x13342b4414b840e 0x52e094803b0296 0x147426680eb09d1 0x20b42788541093e) (w 0xec127856d0446 0x272075c14b0252 0x53c1934129803e 0xb404e801f0506)) (q (w 0x111c3b086090b86 0x17140c580950802 0x4842d785a50b9a 0xd043e186c1036a) (w 0x102406b834309aa 0x20b4278824f0ae6 0x7c04281e4803f 0x15cc20480eb036a)))) (q (q (q (w 0x18444168239049e 0x7e309824f0d82 0x21630482090bed 0x25c20884fb0ae9) (w 0x9241938169020e 0x1854308879704fe 0x6d404286af0c12 0x78402287c7049e)) (q (w 0x6d440883e3010a 0x3ac16583db049e 0x219a00fc61d003e 0x9f4193814900c6) (w 0x10241ef851f0b26 0x8e4075824f0ae6 0xa6200fc01f105a 0x8e428f859308da))) (q (q (w 0x41c2704063905a 0x1b1a002c3ef000a 0x21622e83c5068e 0x21a204bc4610055) (w 0x15cc41681b5000a 0x4a40844005849e 0x27406d83270dfe 0x6d41cd804b0ab2)) (q (w 0x107c1278573105a 0x17341bc818b081e 0x16942d785c50b7e 0xd040da8343036e) (w 0x93c2b980bb105a 0x8e426a824f03ca 0xa2204ec1b5105a 0x156404e80471046))))) (q (q (q (q (w 0x15cc05d882d0682 0x11e0da824f03ca 0xd042df83430b49 0x2761278573105a) (w 0x27402a820f0c31 0x7c023839b0066 0x7942b980bb03be 0x16aa019c1b5049e)) (q (w 0x15cc1a08413000a 0xcc4168171049e 0x11c40f0839b031a 0xd04256855902e2) (w 0xcc1278573105a 0x75c03a4005836a 0xcc12680048067 0x7c30c824f0ae6))) (q (q (w 0x16031861d0b0a 0x81200fc3cd058d 0x242c2a640338436 0x15607f8481008f) (w 0x1f5a031c35d08ed 0xb841d8409d838a 0x35e0e286988177 0x15ba01ec59b0079)) (q (w 0xb841d541078472 0x9c4047857a8213 0x4a61aa817e811f 0x11e27880470471) (w 0x203a051c0a30039 0x9843df4149886a 0x53e20e87ea8297 0x29c04f83290039)))) (q (q (q (w 0x11ba0a9c16102b2 0x22120b4c7190546 0x5c610f82150da2 0xc3a0bfc45b05e5) (w 0x105c309818b8206 0x183c2b981b58812 0xe74138861b0496 0x184410187f0836f)) (q (w 0x1a4417b41df8c1e 0xcc30981df0e36 0x79a019c48f0966 0x20fc1d0861b0812) (w 0x78610186110c1e 0x18540f080410bad 0x49c0c2817d0066 0x157c0f4811f084e))) (q (q (w 0x1140db839d0436 0x6dc10d81eb00ae 0x183c01886108067 0x182c129822a8083) (w 0x8e4143816d01a6 0x15cc2b7817309e2 0xb440da80c90c3a 0x123c02080c90c3a)) (q (w 0x5b630780830c2a 0x183c20b801f0c25 0x8e200fc0830082 0x128c00f856f104e) (w 0x7e019839d02da 0xd3c1aa82630c25 0x7438d81e103be 0x7a402e8045024a))))))) (q (q (q (q (q (q (w 0xcc00f861b0e2e 0x7e1ce821b036e 0xe1c45281870659 0x1d8422383c08067) (w 0x2ea022c1c70c16 0x217205dc91500be 0xce1f381030066 0x32404780410c35)) (q (w 0x20c05d80450c3a 0x7e1ea801f0c12 0x89c11680b501b1 0x64c3b881aa8083) (w 0x23e12d827a808b 0x2400380570301 0x166c15980fd035e 0x96c3668291011e))) (q (q (w 0x1362004c0c90436 0x15643cb822d02d6 0x8c01b80350b9a 0x64406e836500de) (w 0x1a2c3b0827f0712 0x403740358376 0xde44981268003 0x1be07e80770121)) (q (w 0x1cfa047c3950cf5 0x7b44674091919a 0x96c12040b5919a 0x36605e818c8177) (w 0xaa01fc0f1007d 0x3c638588f7115e 0x15fc3ca81af01c9 0x341d740e58de6)))) (q (q (q (w 0xd442f3836e824f 0x16c03e886e82d7 0x59e0b3817680b7 0x1ae4267852701bd) (w 0x7aa06fc6f10ee6 0x20ba067c0cf04f2 0x59c3c2416d838e 0xf4186416790ce)) (q (w 0xf610c86dd0516 0xe041c283a70055 0x443a841778a9a 0x24a019c03302fb) (w 0x16aa070c0e101d2 0xdfc18b40e98396 0x144347418585f2 0x4340a1404b8096))) (q (q (w 0x4360cd815080a3 0xf2419e816b0ac5 0x1dd409b815182ce 0x90a0b5c78907c6) (w 0x19430d40a7814e 0x206040860c830f 0x19520cdc2530af9 0x6ae207838b0e96)) (q (w 0x184401280eb0c15 0x14c2075c3970356 0x38c1b586dd06ee 0x10a071c8970432) (w 0x5e401d86110842 0x1e240758629072e 0x5e41cb83708087 0x13aa075c3970076))))) (q (q (q (q (w 0x65c1b381410226 0x13c428e82370a92 0x5e6266856f020e 0x5e20cbc7690c69) (w 0x5e60218789082e 0x1d6a02cc76900b1 0xc6c04a84f10496 0xfc41f9856f0ae6)) (q (w 0x9f41c5841700b2 0x182c2c4850f0b1a 0x187402184490ec2 0x3ac3088179032e) (w 0x1663c48043082e 0x9430881a90079 0x174a012c3970c16 0x64c44e83f301b6))) (q (q (w 0x5c201ec4490b1a 0x25602c86bd099a 0x25402887471031 0x105c23b80f704d2) (w 0xec30884490432 0xe5c02c86bd099a 0x92021c0430c3a 0x9602c804300e2)) (q (w 0x92021c1fb0785 0x28401d40258f0e 0x1ed201dc397004a 0xe2c3c4860b0eb2) (w 0x185202cc611081e 0x25601280a1091e 0x1742050c74f0c11 0x2842fc84fb00a6)))) (q (q (q (w 0x21ec4208173012a 0x88c308840f0716 0x940e9803b00b2 0xec40380248077) (w 0xe0422d812c8077 0x209401240538056 0x15c0a240258076 0x185201dc4a30942)) (q (w 0x13943c940578462 0xe0447c82f480b3 0x184204ac211070a 0xcec46e40a18772) (w 0x11d42b785730502 0xdf42ae40eb8ee2 0x4b6012818681ef 0x25a0a2c9150541))) (q (q (w 0x25e09985330a6a 0x174a022c2a70089 0x1742099c2a70c62 0xb4411541718172) (w 0xb8c0934179891e 0x6a6146823e832f 0xac19282350145 0x28e0af815902a6)) (q (w 0x1642bf83e10de5 0x22e42a380be80b3 0x1eca05fc3851176 0x16405f86f30a8a) (w 0x121c157854c80b3 0x1b1421c83850a12 0x6cc0c8405980b2 0x20d40358130817f)))))) (q (q (q (q (q (w 0x3cc463406b8712 0x40415b8487034a 0x142437986c50876 0x49a079c53b0a7a) (w 0x64447141098212 0x54e13887be8263 0x18a0d2c4f90fed 0x2e405b83a505b6)) (q (w 0x173c2ef82590026 0xa14377401382e6 0x2de25d858880c7 0x8622680210b11) (w 0xd205cc5531051 0x637181bb0002 0x16aa01ac4a71131 0x225443741ab8b7a))) (q (q (w 0x16a0d9c1c50402 0x125a0dac539094a 0x8641b5812f087e 0x186c30e80250cc6) (w 0x6d204cc0e30132 0x73410c87770d32 0x26610c86d10132 0x752071c3c90339)) (q (w 0x94307419d86aa 0xdba012c0650c36 0x38c1d882e7058a 0x1df401240658792) (w 0x126c0a840e3899a 0x943c480e30132 0x38e08781048133 0xefa01dc55b0075)))) (q (q (q (w 0x184201fc3bb007e 0x4b432840c98192 0x1892082c16b0f12 0x2643058187000a) (w 0x192087c12d0133 0xc140ad81670752 0xf8c35d83c9020a 0x4dc09680990792)) (q (w 0xd140124065821e 0x13440f402580ca 0x139a026c39f0742 0x29a032c4e90146) (w 0x1cc1e14099918a 0x3417481268147 0x41603f8706814f 0xfaa087c02509a5))) (q (q (w 0x9430c4127804a 0x96012823c825b 0x4de0fe821100e1 0x1842039c0730d29) (w 0x100c3084151880e 0x59e1ff861082b7 0xc2a0b5c0750259 0x71c05d41878422)) (q (w 0x6d625082248177 0x4120c2c4cf0309 0x6c0334105839e 0x6de109838e80cf) (w 0x66a065c0d10195 0x23417240d184a2 0x72e2b685408337 0x4a205fc20b017d))))) (q (q (q (q (w 0xcac3084129869a 0x74e1998610839f 0x18420eac3230c21 0xcc430841df88c6) (w 0x796211861083c3 0x18420f3c4250c21 0x115430841e98852 0x7b622b861083d7)) (q (w 0x18420fdc4590c21 0x10c430841fd88ce 0x2ae05586108407 0x1842052c0a50c21) (w 0x10bc30842058866 0x82e21586108413 0x1842056c0ad0c21 0x1014308420f8802))) (q (q (w 0x8561f683348427 0x1102003c3ed000d 0xfb4221421987da 0x19601a8064843f) (w 0x59a065c0170195 0x684058422183ca 0x4f416740b1913e 0x77c01541a18946)) (q (w 0x7e42c5422583fa 0x91c1ad80e2844f 0x80e101801c81c7 0x80a116c44901d5) (w 0x7ec1074203840a 0x7b424341fb8156 0x68c2a642058702 0x7a400e41a3835a)))) (q (q (q (w 0x5c10f423183ce 0x7041c140178036 0x138c39281fe8383 0x3840fe80f483ff) (w 0x38603b80fd07fa 0x11207ec1cf02cd 0x59a0fec449081a 0x26211ac1e103da)) (q (w 0x73c0d4802b04d6 0xd427381e103a6 0x139a04cc52f093e 0x2b211bc1d3094a) (w 0x8f605282370952 0x137c26e8513063d 0x140c02a82ba847f 0x79c118826d035e))) (q (q (w 0x8c6253885083cf 0x852120c7e90965 0x2c25486a50032 0x91e0f08166842b) (w 0x1f7418b8073001d 0x14a4267838702f6 0x13b2039c2fb079a 0x84a0bdc7b910ea)) (q (w 0x242a124c3b30f72 0x84c11ec23d0156 0x7042d34213839e 0x93e0f583ba849b) (w 0x12d212cc4910cc5 0x6e60dc881f03ba 0x80a0eec2670af5 0x92101c6f704ee)))))))))) (q (q (q (q (q (w 0xe2400080690106 0x102c21e808a804b 0x197c06187a680d3 0x30e20a80c68117) (w 0x64c22782bd065d 0xd84061839f07e2 0x102c224838b054e 0x243c06280e28187)) (q (w 0x99c0e381dd0de6 0x2e40f140c78dee 0x9fc3ae404b8096 0xe2c282864e8173) (w 0xfe17f803e81c7 0x1a2c13f84470049 0x10f432140258ec2 0xaa0eec6470c8a))) (q (q (w 0x894123820f0156 0xe2c20588328157 0x98e145883083c7 0x1460588051113d) (w 0x552133c8f903fd 0xa5415c4155814a 0x1d84325426981fe 0x30c32242778c7a)) (q (w 0x187426a822904de 0x1b540b4821d0c42 0xc64114414b8296 0x18840b4861d02d2) (w 0x78c045422982d2 0x150c38586130c3a 0x47400380cb0a32 0x59408d87af1202)))) (q (q (q (w 0x4ac07682b7035e 0x210c10e86d50f3e 0xa2c2e581cd04c6 0x5a40a5822904c2) (w 0x206c3f080e4800f 0xd5410c408b84e2 0x80c37b86b1019e 0x1c0e282110116)) (q (w 0x18742248056800f 0x1354061860e8117 0x18743c386130116 0xc742d0408b8f0e) (w 0xfc41538123005e 0xe2c4418133101a 0x144c0c986cb0816 0x183c017c4490b12))) (q (q (w 0x32c06186628197 0x213c3d881dc8197 0x1e1c03880cb09fe 0x1e1c30e808b0c26) (w 0x112c28985888117 0x1b54045821c8197 0x7e42ef80688117 0x1e9c3f682a70a26)) (q (w 0x18dc224840b0716 0x31a034c6390c7a 0x76c32340c782a6 0x4ea067c65f0ce2) (w 0x1b2c3b08277005e 0xbe03480cf0892 0x190433380e30cfd 0x31c0a9821d005e))))) (q (q (q (w 0x1b543c380070116 0x150c1b98314800f 0xb4c07682b70056 0xe8c02c8101013e) (w 0x102428c80f30de6 0xe1c02782610e6a 0x172c2fb800f0102 0xe2c2ac81190516)) (q (w 0x1824303860f0922 0x5f2017c0070c2e 0x182410b80cd0316 0xbe003802f0206) (w 0x185c303836d0c1d 0x1c13a821d005e 0x1444003402f8daa 0xbe30d8007805e))) (q (q (w 0x1562027c0bf0c11 0xb742d3838d0372 0xcb202cc343083e 0xe1c1fb848b06ae) (w 0x8cc02c4069879a 0x2943e4823c80b3 0xd0c20f81b88103 0x12a045c2330ab2)) (w 0x25c493029e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,314470319957642904091991719960),(1,1801489334609272867),(2,8389091381),(3,253),(4,140200283381913),(6,959373385405841557),(9,960674417293122320165440536628),(10,224855228514332),(11,1135028616360730715),(15,905323592807555193),(16,13503588677389030006815),(17,222656339492894),(18,571996005817735583082056441886),(22,13020446739),(23,124),(24,68725584338968),(25,123707407655065),(26,1071986469458370723),(27,954875284410433701),(28,64079857656643871336235159),(29,1040456320841851033),(30,314467903397424398024279801910),(31,8523368646787923861656),(32,85232590976020240381853719),(33,8781690632658748956855),(34,4686035998008270356504),(35,936845490120532077),(37,2535546338276936493357514313007138),(38,27808430166948362624114706),(39,819724959290400815),(40,1035928531757211801),(41,123706736361625),(42,8707921672413231055009),(43,128658296528990),(44,563003835195785269),(45,1035934579272638626),(46,12147990681),(49,69825901027375),(50,8781713157805590405275),(51,842272647731691668),(52,129207717560521),(53,21103583714413311185912600431264325657),(55,972878685253345428),(56,139653010587707),(57,127008694149295),(58,12080586809),(61,106663500832919),(62,106664910143639),(64,129205166891098),(66,17114603733),(67,7010587004609114611861),(69,4612127417925617778741),(70,8389402701),(71,9371981919625543467102),(72,123709353722004),(74,123709085376693),(75,17114652897),(76,8781713157805925949530),(77,117111143178393),(78,103366375415956),(80,1032282),(81,999907981947846809),(83,7969952816527339593890),(84,8781713157804248031390),(85,1058466871261904986),(86,873801142919979098),(87,1135030266232471725),(88,100617462079641),(90,8301994212053134778540),(91,38388006940721396436082718),(92,38386936952983034278559774),(93,102816485294239),(96,1058448727709048926),(97,572015433302630485),(100,2089050),(101,69826169806927),(104,38388006810105460289937467),(106,8523096095),(107,129208119910581),(108,29017651170518961222033452),(110,571987942693027871),(111,127008761356489),(112,7969822189595405647962),(115,8633977015148269445156),(116,29622040230280892342616092),(117,4686035998008270356532),(118,103366643802272),(119,563008783736537141),(120,1044962122311065758),(123,1040448624059105429),(124,70126220865768382243831944),(125,8154307658476785270941),(126,1058467972988379226),(130,1040432681274597535),(131,15704498268),(132,8117540287063193460898),(133,1040445327000658083),(134,12215214247),(135,15638249672),(136,1144030867007455301),(138,13825876126),(147,1008925627771322520),(148,995408229402927166),(150,120),(152,314468810276121422501169741854),(153,38386973855480580177051694),(155,76775054542658520934039611),(156,905332938790838430),(159,1040440927611838622),(162,1058470170266607778),(163,569520729095499730035412328607),(164,1013428677710028960),(168,122059347935322),(170,7527127368818444443738),(173,999920077112557658),(174,106663500767381),(179,122060556288090),(181,1474617),(182,104466155479210),(184,2804179850670448672789),(186,15704358980),(187,8781713152305414930606),(188,4686036001303449288732),(189,8707921660866949849258),(190,123708481396889),(191,127008694247631),(192,6936804533563573944468),(193,9372081013107238641757),(194,1040450275071565960),(195,113261980065942),(196,8634085149369223168093),(197,123709823721625),(198,29017651170518961221894172),(199,8523669551),(200,571987942693027887),(201,8523595823),(202,8265096208206829166646),(203,8117540287063461896354),(204,100617461973140),(205,4686035998007196377147),(206,130306625151181),(207,9298167936026592124982),(208,8560329682882506670243),(209,129756332155047),(210,68726657867821),(211,8302007721203018006664),(212,13825990843),(213,22971509232235398490660882),(217,69521056876091379293552790),(218,130857387450534),(219,1035928531757187225),(222,1062977070912250014),(223,53881774465043),(224,14352008288844261113915),(228,15503630499),(229,1053965472335110204),(231,129206375243866),(232,127008827957397),(233,129206240960602),(234,113813212455002),(239,14966972506),(240,129206509461594),(242,123709890928730),(243,8670983146068032004186),(244,123709890469978),(245,15101321306),(246,123710025097306),(250,66498779274516321725202468),(251,571989592027619366),(252,1751970081485447198),(253,1013430874988077146),(254,572025878663094296),(255,8523323608043005337778),(258,1013430876330262618),(260,121510330343514),(261,121510330736730),(262,100065759666233),(263,122060555894874),(265,8707921669663378333786),(266,8781708638260426989659),(271,9298154425229186924635),(272,1013431976244887642),(274,14966702170),(275,1751970081216643102),(277,38388006922696549210505244),(278,4686035998008136130612),(279,1062978718501462174),(280,71032767570946825313992876),(282,1058469622255837274),(283,1071986469458436186),(284,15704498285),(285,918837140133249183),(287,6693509638619974900721425469423658),(288,1035944469776203812),(290,1013428677709832349),(291,1058467972988395610),(292,8117526769114331381850),(294,242661940399209682698080976924),(295,123709555261530),(300,128657088340052),(303,918838790139035802),(306,102816619602077),(307,1040444775969775794),(308,1013411083510481055),(309,13691756731),(310,13691756725),(313,9371999958216127406176),(331,959367338091905177),(333,68726725189715),(334,9372081019710080008285),(335,129757875929263),(338,116556621914203),(339,69825498677279),(340,7379535349597751361594),(351,4631060530),(356,15168192693),(358,572023676820955167),(360,69825901379663),(364,68726054035529),(366,68726054101069),(373,8265096218102433816648),(374,8389410861),(378,1013422079096586421),(379,16913350765),(382,113261980065945),(387,3579091728801565548576),(388,1058450378654703779),(390,103366643867802),(392,112162736890010),(393,123709890928817),(406,15101321390),(411,8781713152307696935120),(412,68725584076829),(417,8389042221),(420,1013431976714739865),(421,8302034751048125874332),(429,846779546229661850),(431,8389091373),(433,8389451853),(436,123709555138719),(445,1013431975909335200),(452,571989592027619350),(457,1040456322788032693),(460,990910679572381803),(474,5503410211),(475,103366375415972),(480,999917878022414515),(494,9298212978621948969053),(507,123709958095049),(508,104465887043750),(525,68725986779165),(531,1400997),(552,69825095778335),(553,3542202753600092225566),(564,6577430605),(565,9371846778645333581906),(569,855785096552505507),(572,8670983147167812116655),(596,1071985916481134748),(606,7382818854),(607,6912786470),(608,1071983718196240547),(621,68726859587658),(634,1013420429359358105),(643,8486511134105437519910),(646,138554371817629),(661,1053942376751988790),(663,1062978720179380399),(702,38386272807148185243189276),(719,68726725288021),(721,216059135492124),(722,220457182003228),(723,213310356422684),(724,9298167936026860560442),(725,217708402933788),(726,220457316237342),(727,222656205258780),(728,14351972259497553444882),(729,213860246470686),(737,15772082339),(739,837759151493054619),(740,3252519),(744,2804179850670448672796),(748,3252551),(749,1071985919098699949),(762,15772180658),(792,69825498677327),(835,215509513912350),(836,127008694321353),(837,69826370822199),(841,2878034374362090684444),(849,129208120066218),(853,7248601124),(854,53881774612516),(860,127007888842902),(863,6912770084),(868,104465887043734),(869,69825498669118),(875,1013430876934578335),(879,15772065955),(880,96114288555730745097109534),(881,8523472958),(896,129208119943349),(903,16040058942),(904,127007083389081),(905,123709823844559),(914,113261980008599),(918,4095654622004349616158),(919,59380205264969),(923,120960574726297),(925,846777347407741088),(926,9297996782744386895935),(927,123709823819924),(933,50583239802953),(937,117110539198617),(944,69825297080375),(945,69826169856094),(946,15168102581),(957,15705358435),(963,255),(967,100617260621977),(972,1071984269764141232),(973,122060287893699),(977,14497136735),(982,68726725288027),(988,13624737989),(989,69825498406943),(990,69825498374175),(993,68725986730013),(994,8670825501939333480621),(996,15906726044),(999,68726658179157),(1001,1144042956669296708),(1004,1071985919098699932),(1015,122059281064089),(1017,855785096552530073),(1021,130857723101357),(1024,127008492822678),(1028,1342130966160039973),(1029,810733705035440277),(1031,1013430876934611104),(1053,8707921675162345595042),(1055,68725584338964),(1056,68725584339004),(1060,69826169856062),(1062,68725584134173),(1063,15772475593),(1073,127008694198474),(1080,990910679572979865),(1082,124808261599429),(1085,68726725238869),(1086,8389484580),(1088,1035952722691031239),(1090,69521056876091379293651096),(1092,16040583295),(1093,126457461932231),(1094,828761849184886891),(1096,7248601156),(1102,69825901371471),(1103,100617462005913),(1126,123709890928812),(1137,4685950432361981526046),(1138,1067482319404376277),(1141,71939794188730202393526444),(1145,8523395661787611512982),(1147,16040911006),(1148,13825990839),(1149,112162468438180),(1151,127006949236919),(1157,16040943774),(1166,128658296512580),(1179,102265185853589),(1186,9298212981914779746415),(1189,8191327246863545155742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438600,get4 s2438600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x12a04cc51d0131 0x22a025c553092a 0x162045c5550aae 0xbc1a1808b0096) (w 0x4b430780750c0e 0x61408a87988097 0x62c36b800f11ee 0x63202cc4cf07b2)) (q (w 0x2f4259846902de 0x9fc06e813080eb 0x1b2c0c981328117 0xc9415681fe813f) (w 0x139c186831102ee 0x73414580650a5e 0x29628e849f0c16 0x112436580210dc1))) (q (q (w 0x17542f780a50c26 0x13f427d80050b5e 0xbc19c823909e6 0x7cc27886070972) (w 0x3fc03d80f48043 0x18c203dc1b5065a 0xac03d8613081a 0x1a1c0a0827d06b2)) (q (w 0x14bc01a806511c6 0x1824305851d059a 0xce4027849f0b46 0x13cc27e84fb000a) (w 0x12e4010802f0472 0xcb2010c4f10c0e 0xb9c1d6403588f2 0x120c17f815d070a)))) (q (q (q (w 0x85401a83bb077a 0x147402c83c502fe 0x92c309860b0c2e 0x1034002857101de) (w 0xbc1cb856f0812 0x1874303804b0042 0x74420483ae8043 0x37c1e386b9020e)) (q (w 0x1eb433a4035909e 0xb9c40583ac809f 0x121417f83850202 0xeec1de84830692) (w 0x79402c81eb078a 0x184a02cc04b0042 0x2643054065811a 0x136a03dc4f10472))) (q (q (w 0x8fc18f814d0a2a 0x185c25782d50196 0x57c0aa40a582ea 0x2ac28087c9051a) (w 0x48430580a50132 0xb4c2aa81f48133 0x183404c84b70966 0x540c685cd0bba)) (q (w 0x9541cb80650b5e 0x15bc204857104ae 0xbc025803500f6 0x16403880210c0e) (w 0x1a2010c7870c3a 0x239402cc387066e 0x8ec485406580d2 0x140c0d7805900aa))))) (q (q (q (q (w 0x15603488cd086a 0xe5c30380ef0c2d 0x1c601784710096 0x15242a583810229) (w 0xce40f2407b9216 0x3fc22f822b090a 0x2661e2834301a6 0x63409081d901d1)) (q (w 0x15bc35585710166 0x43c03d84f10f92 0xd8c04c890b00ca 0xe5c30a848f05a2) (w 0x84025834308e2 0x19601780710c0e 0x1872038c10f00f5 0x15f4228406580ca))) (q (q (w 0x123c16883630456 0x94c426409986be 0x21402540a58132 0x57c112406580ca) (w 0xb40e984ef02a2 0xb62c480c10a1e 0x542042c0210c29 0xd6c0d4822503c2)) (q (w 0xf2055c0810486 0x1404109403d881a 0x20412f80bf8416 0x163413e860b00ae) (w 0x156401e81b10096 0x1f0c0bc844d0f7a 0x123c17680050c26 0x16c2010c0650042)))) (q (q (q (w 0x90c161855b005a 0x2fc09a826b097e 0x9f41cb80030102 0xc841fa402d8b1a) (w 0xbc201ec391081a 0x12fc44882c3060e 0xc01681350472 0x36c010860b007a)) (q (w 0x17642ee858d0ec6 0x113406a87bd0b92 0x16ac00a85a50b4e 0x63c30987c302f2) (w 0x12c1cb836305a2 0x1424782ed00ca 0xbc04286070c3a 0x1c32640038f0e))) (q (q (w 0x560038680800b 0x19e2010c0070ce5 0x1c332402d800e 0x12e003863e807b) (w 0x1cf202bc0070a19 0x1c2d44065800e 0x21600389448103 0xf72057c007015d)) (q (w 0x1c0cf40bf800e 0x31e00381828183 0xbda066c0070539 0x1c10f40cf800e) (w 0x1e003801681ab 0x72001c0030259 0x27a00bc2090416 0x3aa04fc449081a)))))) (q (q (q (q (q (w 0xa9c318872d016e 0x103422485890326 0x1fc117807c816f 0x59c44581d30786) (w 0xdea06dc1eb046a 0x37e07f838708be 0x52424283130475 0x38e22f80ff078a)) (q (w 0x5e2072c40d0cbd 0xa074c41b0f76 0x27c323400382d6 0x15bc207865e813f) (w 0x9743e240eb8f5a 0x3ce0eb800281df 0x19fc33882ed01d1 0x1dec001888d0cee))) (q (q (w 0x27e04f864e81eb 0x170c2fa800d0331 0x3d4006c003038a 0x3d600181c50422) (w 0x1460018051052d 0x8b208ac0f50c15 0x9f409b4119881a 0x71425e858b025e)) (q (w 0x34042411b8006 0x1400a802d0236 0x202425a400d822a 0x17342e282bf0082) (w 0x8c2d6800100d6 0x21243dd81f70712 0x18c365858b0dc6 0x12c032848f0376)))) (q (q (q (w 0xb400280150042 0xd7c07486128003 0x64422586928043 0x23420d87bb0376) (w 0x84337863b011e 0x8e305861d06be 0x83a006c00d0002 0xebc0f58369126e)) (q (w 0x43a020c3c503ca 0x1f24485807b00b2 0x294446867700b3 0x71412282110c16) (w 0x3402083c506d2 0x16433f40418006 0x7141228211111a 0x10400183c506d2))) (q (q (w 0x129c0a34041801a 0xf0449b812502ae 0x74c10780b50212 0x247411080fd0f72) (w 0x7ac1d783ab05a6 0x16600183c503ca 0x16430580a50c29 0x3630e8041001a)) (q (w 0x6741a581a30659 0x9141fc82f50036 0xc04a8211078a 0x10d409288fa8037) (w 0x116c389894b0696 0xda400d88f90526 0x6e00183c5048a 0x16ca006c00d005d))))) (q (q (q (q (w 0x22742b98013054e 0x191c040818f0b3e 0x4e07986490c8a 0x78408988f9026d) (w 0x16c25384e709d2 0xc10881c5046e 0x2cc16b824c8083 0x13c43e488910536)) (q (w 0x143c139865f0082 0x123c08d80e9014a 0x10202cc35f06c6 0x13c411c857d0e1e) (w 0x18c404687cf0186 0x19842cf84170836 0x4c1af80590cde 0x4e017861d001a))) (q (q (w 0x13c411c81e701b5 0x70202cc0030422 0x36416b85a70536 0x15bc2b8889104a6) (w 0x69a031c48f05da 0x190c16983cd0272 0x1fc08f86ad0d7e 0xcc0d98885001e)) (q (w 0xc24782110c8a 0x1640f3806880cb 0x16600182390422 0xf341b48139049d) (w 0x164031406b8006 0x341b18065014a 0x18a032c01308e2 0x123c16e856f081e)))) (q (q (q (w 0x844134804680ff 0x132042c003012a 0x18141da85590386 0x164019838b081e) (w 0x194333864f00fe 0x11c4006848f05da 0x4e00182110026 0x20fc1da80490099)) (q (w 0x1852024c38b081e 0x114a009c02f0026 0x4c011404d81ba 0x11c15881e68047) (w 0xe1c06f80690912 0xc0f58239079a 0x21040b8883e808f 0x2e4304406581e6))) (q (q (w 0x11c087807b01a6 0x18c11c84f1031e 0x182c2388363014a 0x132023c0230026) (w 0x23c026c1910dc6 0x192431d827f0376 0x126024803080c7 0x1924330806306be)) (q (w 0x11c4009800d008e 0x1d82011c61d0046 0x11e13f81bb009a 0x11c40dd85590716) (w 0x401e804b091e 0x340168005002a 0x462000c0230026 0x13d40be400581e6))))))) (q (q (q (q (q (q (w 0x81447c400d8006 0x6408081e905ea 0x18f2009c0030422 0x162c345857d034a) (w 0x7b42e3815a802b 0xbb42e84019804e 0x2013c0f30047 0xb601a80018f0e)) (q (w 0xf6300859f0bf9 0xe440081df030d 0x1c44427823901d6 0x133c0e282110342) (w 0x1b4012404b8006 0x2040ca8389007a 0x40838239019a 0x4025801f109e))) (q (q (w 0x963c38003005a 0xb634480730659 0x74015835301f1 0x1e6402b81ad035e) (w 0xae26788f7037a 0x96000802d0049 0x3aa016c1df0fdd 0xa01ec239012e)) (q (w 0x434351404d81ae 0x1b7c0a281b503a6 0xc28e849f009a 0x15e0dd808a809b) (w 0x6d2026c04d0001 0x35c2748145021a 0x18e001849f0392 0x191a034c40d0c25)))) (q (q (q (w 0x425c863900ae 0x1b600084b9016e 0x18e000851d00c5 0x274048806d009d) (w 0x1f24281826d00c2 0x135403184f10a02 0x13e0018787009a 0x197a031c40f01c9)) (q (w 0x5cc0248667016e 0x3ac04f80630ae6 0x2a2024c0010972 0x13a40b181050216) (w 0x1fec14f849f09ce 0x7cc1088049012a 0x13c3c3851d009a 0x18da031c0030002))) (q (q (w 0x12e4333864500ae 0x1d2c31a406d8002 0x103c1c584b900ae 0xe2c20782a908d6) (w 0x9403184d500da 0x1340008787009e 0xa542a180f080c7 0x12408082f50e76)) (q (w 0x13424f81f30422 0x1f2402780010f0e 0xc031850104da 0x15bc207806c8093) (w 0x13c03184f10092 0x1263c3804d09aa 0x192c2488469004d 0x8e40838571017a))))) (q (q (q (q (w 0x47c43e8616804f 0x18f2026c003076e 0x7e400a404f80ae 0x11a43dd80cb0b4e) (w 0x94405e849100ea 0x8e400084b9009e 0x13405080158092 0x41c2b8824b004e)) (q (w 0x13e1cb80490472 0x1cfc053803f01ed 0x72439b8069078a 0xc20480250002) (w 0x15bc2b8824b009a 0xfe02780490472 0x1eec2d380d1044d 0x1cbc03a84690196))) (q (q (w 0x33417580bf0922 0x8e42b8825104a6 0x10e47f8042809b 0x7fc17a81d510c5) (w 0x121c07f88f70086 0x7ac0e28211012a 0xb6c29540438006 0x9402380150c6a)) (q (w 0x5602482390ae2 0x52023c1110fa5 0x102402684710086 0xfc0138047020e) (w 0xa9400080250092 0x56024803f020e 0x4fa012c7650005 0x80436483c3052a)))) (q (q (q (w 0x9e0018211038a 0x324024803d0001 0x92000c03f002a 0x15f411340158726) (w 0x401740258b4e 0x9443dd80248003 0x15c406381890832 0x9611c841b020e)) (q (w 0xfe0018725030d 0x13bc3bd80250a0d 0xf0c177888b06ea 0x4bc08b811306b2) (w 0xbf40db802d044a 0x144058889f00f2 0xe2016c0030c16 0x61c47c803f08e6))) (q (q (w 0x54406287c88087 0x14840f08041048e 0x10c1ac81df004a 0x10600181c501ea) (w 0x184a021c1df0f35 0x4103802d0082 0x1430e402d8c16 0xb601680418c26)) (q (w 0x23aa023c44b0335 0x91c05780c50f92 0xa40ef81e102a2 0x1143b080c08053) (w 0x129444080a2808b 0x59c06287d88093 0x222c051404d82a2 0xb740d5404f83a6)))))) (q (q (q (q (q (w 0x123c17681bf074a 0x33432081110cce 0x176a028c0f30cf6 0x21d400e81071216) (w 0x384204820b0f72 0xf2c438809b00ba 0x13202bc0030022 0x902024c04f0092)) (q (w 0x7c4278811f0b3e 0x1dc044826d0152 0x1341dd83c3039e 0x12400584a70606) (w 0x162a005c0030052 0x143c0054029808e 0x111c22580250052 0x182c20d8051008a))) (q (q (w 0x7c10380570106 0xc0168001041a 0x19bc01086748017 0x184c0fe860b0016) (w 0xb410680830c3a 0x264330400b8002 0x15bc43d84130c8a 0x153c44482b28043)) (q (w 0x75400c81428053 0xaac01f801d07f2 0x121c01481ad035e 0x15bc2b884090496) (w 0x4c04a8001040e 0x164035810f03d6 0xb7c02d40138006 0xcb447c847305ea)))) (q (q (q (w 0x3c0d383f70e26 0xf3406f8139001a 0xdc07d40198006 0x1c1a8826d01aa) (w 0x37c09c81a70032 0x34007801b079a 0x148401f40078006 0x33c0428549035a)) (q (w 0x1c087802109e2 0x25400d861d0026 0xc0058001040e 0x9f4094880e800f) (w 0x6b415d82b904da 0x36049807700a6 0x7c1e881030022 0x81c003820d0c3a))) (q (q (w 0xbc001800b0002 0xc1038014800f 0x163422388f28017 0x1e3c44f807904fa) (w 0x4e00181c50fe6 0x4003800b0095 0x10c09e807c802b 0x7140ff83f90d92)) (q (w 0x1e8c2c640198006 0x1400c827d11fe 0x4c3098015024e 0x1c000800b040e) (w 0xc0e282668017 0x1874005802e8027 0xc4002865e8017 0x130401c8026802b))))) (q (q (q (q (w 0x4c293830108b6 0xc0e280330036 0x1c00082070016 0x23dc3ec81068017) (w 0x17403784090f72 0x17c1e587370136 0xbc103820d0076 0xb22009c0030002)) (q (w 0x9428e804d03a6 0x11400284470896 0x20c30e860b0026 0x7c00382070076) (w 0x2c309802f041a 0x32002c0030002 0x44002810307a2 0x81c106861d003e))) (q (q (w 0x1e1c001800b0002 0x96c0e380aa8003 0x1e00080058006 0x15c423480bd0045) (w 0x88c11c81070ef6 0x21a005c0f30002 0x1f2411881811076 0x1c4400580ef0612)) (q (w 0x71c00f828b04ca 0xc000821b04b6 0xbb416c85d0801b 0xbac05e81890922) (w 0x4607981070396 0x1c01880150ccd 0x1e00082230022 0x3b415a828f00a5)))) (q (q (q (w 0x20c00680070206 0x243a9821b04b6 0x1e01780030002 0x8a004c25900e9) (w 0x2f4000822308d2 0x62407984910ade 0x96c001400d8ade 0x4e0e380028023)) (q (w 0xa00ac1ef0005 0x3cc2e8401980c2 0x7e03380028037 0xa010c0bb0005) (w 0x724001402382da 0x9e0848002804b 0xa014c1970005 0x3dc001402d8e02))) (q (q (w 0xc6009855c8007 0x5e00f80170491 0xe7c0b9833f00c9 0x103c00082230ae6) (w 0x7e207856f0716 0x9c00e815902f5 0x84485401d8052 0x1f2400e84a902c2)) (q (w 0x41d583af0032 0x38c02a80708033 0x641e28612803b 0x40028409081a) (w 0x13c400e80408033 0x400280190ade 0x7600f860e8033 0x2c00080050032)))))))) (q (q (q (w 0x4016800b8f0e 0x128405680168033 0x4c0188003004a 0x2c00080350082) (w 0x10241cc8616802f 0x5c11c83c50ade 0x7400240178032 0x15c2002c0170002)) (q (w 0x5c0028239001a 0x5bc01580e6801b 0x7ec004841d0036 0x4111800d08e2) (w 0x15c408380bd0812 0x14007800b0472 0x5c00e8007002e 0x109c0018014800b))) (q (w 0x4c00882910046 0x600080050016 0x32400080190079 0x4b4017800b000a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h32 h44 h50 h52 h58 h59 h61 h64 h84 h96 h105 h107 h114 h120 h122 h123 h125 h128 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438600 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1372 u123 123),(R (R Z2325 u105 105) u125 125),Z4024⟩,⟨(R Z521 u67 67),Z1549,Z2476,Z4167⟩,⟨(R u96 Z781 96),(R u107 Z1789 107),(R u120 Z2782 120),(R u96 Z781 96)⟩,⟨(R u70 Z1099 70),(R u120 Z2045 120),(R (R Z3209 u122 122) u125 125),(R u70 Z1099 70)⟩⟩,⟨⟨(R u7 Z296 7),(R u96 Z1420 96),Z2351,Z4049⟩,⟨Z610,Z1576,(R u121 Z2528 121),Z610⟩,⟨(R u50 Z854 50),(R Z1875 u5 5),(R u120 Z2835 120),(R u50 Z854 50)⟩,⟨(R u71 Z1153 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3319,(R u71 Z1153 71)⟩⟩,⟨⟨(R u65 Z411 65),(R Z1476 u125 125),Z2377,Z4076⟩,⟨(R u70 Z664 70),(R u1 Z1650 1),Z2624,(R u70 Z664 70)⟩,⟨(R (R Z945 u67 67) u84 84),(R u6 Z1925 6),(R u120 Z2897 120),(R (R Z945 u67 67) u84 84)⟩,⟨(R u57 Z1234 57),(R (R u107 Z2221 107) u123 123),Z3425,(R u57 Z1234 57)⟩⟩,⟨⟨Z466,(R u96 Z1511 96),Z2418,Z4117⟩,⟨(R u71 Z714 71),Z1721,Z2736,(R u71 Z714 71)⟩,⟨Z1048,(R u7 Z1974 7),Z3098,Z1048⟩,⟨(R (R Z1292 u58 58) u154 154),Z2264,Z3696,(R (R Z1292 u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1378,Z2329,(R (R Z4033 u20 20) u84 84)⟩,⟨Z557,(R Z1555 u32 32),(R Z2486 u128 128),Z557⟩,⟨(R u1 Z811 1),Z1828,(R u120 Z2793 120),(R u1 Z811 1)⟩,⟨Z1105,(R Z2059 u72 72),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z1105⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1451 u61 61) u157 157),Z2359,Z4055⟩,⟨Z619,(R u96 Z1618 96),(R Z2537 u114 114),Z619⟩,⟨(R (R (R Z895 u66 66) u84 84) u114 114),Z1884,(R u120 Z2839 120),(R (R (R Z895 u66 66) u84 84) u114 114)⟩,⟨(R u96 Z1191 96),Z2161,Z3373,(R u96 Z1191 96)⟩⟩,⟨⟨Z425,(R Z1480 u125 125),Z2385,Z4084⟩,⟨(R u70 Z673 70),(R u65 Z1676 65),(R Z2645 u123 123),(R u70 Z673 70)⟩,⟨Z1004,(R u70 Z1941 70),(R (R u120 Z2906 120) u128 128),Z1004⟩,⟨(R u121 Z1251 121),(R u107 Z2252 107),Z3501,(R u121 Z1251 121)⟩⟩,⟨⟨Z474,Z1516,Z2422,Z4132⟩,⟨(R u71 Z723 71),(R (R Z1743 u66 66) u114 114),(R Z2748 u125 125),(R u71 Z723 71)⟩,⟨(R u6 Z1063 6),(R u71 Z1991 71),(R (R Z3103 u123 123) u128 128),(R u6 Z1063 6)⟩,⟨(R Z1317 u122 122),Z2268,Z3754,(R Z1317 u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u96 Z1402 96),Z2337,(R (R Z4039 u20 20) u84 84)⟩,⟨Z576,(R u96 Z1564 96),(R u57 (R u50 Z2493 50) 57),Z576⟩,⟨(R u65 Z828 65),Z1842,Z2817,(R u65 Z828 65)⟩,⟨(R u7 Z1129 7),(R u57 Z2081 57),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u7 Z1129 7)⟩⟩,⟨⟨(R u1 Z376 1),Z1457,Z2363,Z4062⟩,⟨(R Z628 u69 69),(R u96 Z1630 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R Z628 u69 69)⟩,⟨Z913,Z1892,Z2846,Z913⟩,⟨Z1216,(R (R Z2167 u105 105) u122 122),Z3380,Z1216⟩⟩,⟨⟨Z440,Z1490,Z2398,Z4102⟩,⟨(R u70 Z679 70),(R Z1687 u105 105),(R u120 Z2690 120),(R u70 Z679 70)⟩,⟨Z1032,(R u70 Z1949 70),(R (R u120 Z2911 120) u128 128),Z1032⟩,⟨(R u121 Z1258 121),(R u107 Z2256 107),Z3602,(R u121 Z1258 121)⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),(R u96 Z1520 96),Z2435,Z4142⟩,⟨(R u71 Z730 71),(R (R Z1768 u3 3) u43 43),Z2753,(R u71 Z730 71)⟩,⟨(R u6 Z1076 6),(R u71 Z2000 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u6 Z1076 6)⟩,⟨(R Z1321 u122 122),(R (R Z2297 u61 61) u173 173),Z3854,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u96 Z1408 96),Z2343,(R (R Z4045 u20 20) u84 84)⟩,⟨Z596,(R u96 Z1569 96),(R u57 Z2502 57),Z596⟩,⟨(R u65 Z835 65),Z1851,Z2824,(R u65 Z835 65)⟩,⟨(R u71 Z1144 71),Z2122,(R (R Z3262 u123 123) u128 128),(R u71 Z1144 71)⟩⟩,⟨⟨(R u65 Z396 65),Z1465,Z2369,Z4069⟩,⟨(R u6 Z650 6),(R (R u96 Z1638 96) u128 128),Z2594,(R u6 Z650 6)⟩,⟨Z935,(R u6 Z1918 6),(R u120 Z2886 120),Z935⟩,⟨(R u57 Z1226 57),(R u107 Z2214 107),Z3386,(R u57 Z1226 57)⟩⟩,⟨⟨Z453,(R Z1502 u32 32),Z2412,Z4108⟩,⟨(R u7 Z697 7),(R u50 Z1705 50),Z2713,(R u7 Z697 7)⟩,⟨Z1039,Z1958,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z1039⟩,⟨Z1274,Z2260,Z3645,Z1274⟩⟩,⟨⟨(R u107 Z510 107),Z1526,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4156⟩,⟨Z752,Z1778,Z2762,Z752⟩,⟨(R u70 Z1091 70),Z2005,(R (R (R Z3205 u122 122) u125 125) u128 128),(R u70 Z1091 70)⟩,⟨(R (R Z1345 u59 59) u155 155),Z2306,Z4016,(R (R Z1345 u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1373 u123 123),(R Z2326 u125 125),Z4027⟩,⟨Z527,Z1550,(R Z2482 u128 128),Z527⟩,⟨(R u96 Z784 96),(R Z1795 u67 67),(R u120 Z2783 120),(R u96 Z784 96)⟩,⟨(R u70 Z1100 70),(R u120 Z2049 120),(R (R Z3210 u122 122) u128 128),(R u70 Z1100 70)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1428,Z2356,Z4051⟩,⟨Z612,Z1578,(R u121 Z2529 121),Z612⟩,⟨(R u50 Z863 50),Z1880,(R u120 Z2836 120),(R u50 Z863 50)⟩,⟨(R u71 Z1155 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3320,(R u71 Z1155 71)⟩⟩,⟨⟨(R Z417 u105 105),(R Z1477 u125 125),Z2380,Z4078⟩,⟨(R u70 Z667 70),(R u1 Z1655 1),(R Z2641 u123 123),(R u70 Z667 70)⟩,⟨(R (R Z947 u67 67) u84 84),(R u70 Z1935 70),(R u120 Z2898 120),(R (R Z947 u67 67) u84 84)⟩,⟨(R u57 Z1235 57),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3427,(R u57 Z1235 57)⟩⟩,⟨⟨(R Z468 u66 66),Z1512,(R u107 Z2419 107),Z4118⟩,⟨(R u71 Z717 71),Z1724,Z2742,(R u71 Z717 71)⟩,⟨(R Z1051 u69 69),(R u7 Z1976 7),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z1051 u69 69)⟩,⟨(R (R Z1293 u58 58) u154 154),Z2265,Z3697,(R (R Z1293 u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1379,Z2330,(R (R Z4034 u20 20) u84 84)⟩,⟨Z559,(R u96 Z1561 96),(R Z2487 u128 128),Z559⟩,⟨(R Z814 u145 145),Z1833,(R u120 Z2794 120),(R Z814 u145 145)⟩,⟨(R u7 Z1124 7),(R u57 Z2070 57),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z1124 7)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1453 u61 61) u157 157),Z2360,Z4057⟩,⟨Z622,(R u96 Z1621 96),(R u50 Z2547 50),Z622⟩,⟨(R (R Z896 u66 66) u114 114),Z1886,(R u120 Z2840 120),(R (R Z896 u66 66) u114 114)⟩,⟨(R u120 Z1193 120),(R (R Z2164 u105 105) u122 122),Z3375,(R u120 Z1193 120)⟩⟩,⟨⟨Z431,Z1481,Z2390,Z4085⟩,⟨(R u70 Z674 70),(R u65 Z1679 65),(R Z2646 u123 123),(R u70 Z674 70)⟩,⟨Z1022,(R u70 Z1944 70),(R (R u120 Z2907 120) u128 128),Z1022⟩,⟨(R u121 Z1252 121),(R u107 Z2253 107),Z3517,(R u121 Z1252 121)⟩⟩,⟨⟨Z477,Z1517,Z2424,Z4134⟩,⟨(R u71 Z726 71),(R (R Z1744 u66 66) u114 114),(R Z2750 u125 125),(R u71 Z726 71)⟩,⟨(R u6 Z1065 6),(R u71 Z1993 71),(R (R Z3104 u122 122) u128 128),(R u6 Z1065 6)⟩,⟨(R Z1318 u122 122),Z2275,Z3756,(R Z1318 u122 122)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1404,Z2339,(R (R Z4040 u20 20) u84 84)⟩,⟨Z578,(R u96 Z1565 96),(R u57 (R u50 Z2496 50) 57),Z578⟩,⟨(R u65 Z830 65),Z1847,Z2820,(R u65 Z830 65)⟩,⟨(R u7 Z1130 7),(R u57 Z2083 57),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u7 Z1130 7)⟩⟩,⟨⟨(R u1 Z377 1),Z1459,Z2365,Z4063⟩,⟨Z633,(R (R u96 Z1635 96) u128 128),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z633⟩,⟨Z916,Z1895,Z2849,Z916⟩,⟨(R u57 Z1220 57),(R (R Z2168 u105 105) u122 122),Z3382,(R u57 Z1220 57)⟩⟩,⟨⟨(R Z442 u2 2),Z1491,(R Z2404 u43 43),Z4104⟩,⟨Z686,Z1693,(R (R Z2697 u84 84) u114 114),Z686⟩,⟨Z1034,(R u70 Z1950 70),(R u57 Z2926 57),Z1034⟩,⟨(R u121 Z1260 121),(R u107 Z2257 107),Z3610,(R u121 Z1260 121)⟩⟩,⟨⟨(R u107 Z504 107),(R u96 Z1522 96),Z2439,Z4145⟩,⟨(R u71 Z732 71),(R u107 Z1774 107),(R u50 Z2758 50),(R u71 Z732 71)⟩,⟨(R u6 Z1077 6),(R u71 Z2002 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 Z1077 6)⟩,⟨Z1322,(R (R Z2299 u61 61) u173 173),Z3866,Z1322⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u96 Z1413 96),Z2345,(R (R Z4046 u20 20) u84 84)⟩,⟨Z599,(R u96 Z1570 96),(R u57 Z2505 57),Z599⟩,⟨(R u65 Z837 65),Z1852,(R Z2829 u56 56),(R u65 Z837 65)⟩,⟨(R u71 Z1148 71),Z2124,(R (R Z3263 u123 123) u125 125),(R u71 Z1148 71)⟩⟩,⟨⟨(R u65 Z399 65),Z1466,Z2371,Z4071⟩,⟨(R u6 Z651 6),(R (R u96 Z1639 96) u128 128),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u6 Z651 6)⟩,⟨Z937,(R u6 Z1921 6),(R u120 Z2888 120),Z937⟩,⟨(R u57 Z1229 57),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3388,(R u57 Z1229 57)⟩⟩,⟨⟨Z457,(R u96 Z1508 96),(R u107 Z2413 107),Z4112⟩,⟨(R u7 Z700 7),(R u50 Z1707 50),(R (R Z2721 u61 61) u181 181),(R u7 Z700 7)⟩,⟨Z1041,(R u7 Z1962 7),(R u121 Z2943 121),Z1041⟩,⟨Z1275,Z2261,Z3663,Z1275⟩⟩,⟨⟨(R u107 Z513 107),Z1532,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4157⟩,⟨(R (R Z760 u8 8) u32 32),(R u107 Z1780 107),(R u50 Z2770 50),(R (R Z760 u8 8) u32 32)⟩,⟨(R u70 Z1093 70),(R (R Z2034 u8 8) u56 56),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u70 Z1093 70)⟩,⟨Z1365,Z2311,Z4020,Z1365⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1374 u123 123),(R (R Z2327 u105 105) u125 125),Z4031⟩,⟨(R (R Z550 u44 44) u140 140),Z1552,(R Z2484 u128 128),(R (R Z550 u44 44) u140 140)⟩,⟨(R Z787 u72 72),Z1799,Z2787,(R Z787 u72 72)⟩,⟨(R u70 Z1102 70),(R u120 Z2051 120),Z3211,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1440,Z2357,Z4052⟩,⟨Z616,Z1586,(R u121 Z2531 121),Z616⟩,⟨Z876,Z1881,(R u120 Z2837 120),Z876⟩,⟨(R u71 Z1156 71),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3321,(R u71 Z1156 71)⟩⟩,⟨⟨Z421,(R Z1478 u125 125),Z2381,Z4079⟩,⟨(R u70 Z668 70),(R u65 Z1670 65),(R Z2642 u123 123),(R u70 Z668 70)⟩,⟨(R (R Z948 u67 67) u84 84),(R u70 Z1938 70),(R u120 Z2901 120),(R (R Z948 u67 67) u84 84)⟩,⟨(R u121 Z1246 121),(R u107 Z2250 107),Z3446,(R u121 Z1246 121)⟩⟩,⟨⟨(R Z469 u66 66),Z1513,(R u107 Z2420 107),Z4121⟩,⟨(R u71 Z720 71),Z1730,Z2745,(R u71 Z720 71)⟩,⟨(R Z1053 u69 69),(R u7 Z1978 7),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z1053 u69 69)⟩,⟨(R (R Z1294 u58 58) u154 154),Z2266,Z3703,(R (R Z1294 u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1385,Z2332,(R (R Z4036 u20 20) u84 84)⟩,⟨Z569,(R u96 Z1562 96),Z2488,Z569⟩,⟨(R u65 Z821 65),Z1837,(R Z2804 u114 114),(R u65 Z821 65)⟩,⟨(R u7 Z1126 7),(R u57 Z2072 57),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z1126 7)⟩⟩,⟨⟨Z368,(R (R Z1454 u61 61) u157 157),Z2361,Z4058⟩,⟨Z625,(R u96 Z1624 96),(R u50 Z2548 50),Z625⟩,⟨(R (R (R Z897 u66 66) u84 84) u114 114),Z1889,(R u120 Z2841 120),(R (R (R Z897 u66 66) u84 84) u114 114)⟩,⟨(R u120 (R u96 Z1198 96) 120),(R Z2165 u105 105),Z3376,(R u120 (R u96 Z1198 96) 120)⟩⟩,⟨⟨Z434,Z1487,Z2392,Z4088⟩,⟨(R u70 Z676 70),(R u65 Z1682 65),(R u120 Z2678 120),(R u70 Z676 70)⟩,⟨(R Z1025 u5 5),(R u70 Z1946 70),(R (R u120 Z2909 120) u128 128),(R Z1025 u5 5)⟩,⟨(R u121 Z1255 121),(R u107 Z2254 107),Z3524,(R u121 Z1255 121)⟩⟩,⟨⟨Z480,(R u96 Z1518 96),(R u107 Z2425 107),Z4138⟩,⟨(R u71 Z727 71),(R (R Z1745 u66 66) u114 114),(R Z2751 u125 125),(R u71 Z727 71)⟩,⟨(R u6 Z1067 6),(R u71 Z1997 71),Z3158,(R u6 Z1067 6)⟩,⟨(R Z1319 u122 122),Z2276,Z3823,(R Z1319 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1405,Z2340,(R (R Z4042 u20 20) u84 84)⟩,⟨Z580,(R u96 Z1566 96),(R u57 (R u50 Z2497 50) 57),Z580⟩,⟨(R u65 Z832 65),Z1848,Z2821,(R u65 Z832 65)⟩,⟨(R u71 Z1139 71),(R Z2086 u43 43),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u71 Z1139 71)⟩⟩,⟨⟨(R u1 Z379 1),Z1460,Z2366,Z4065⟩,⟨(R u6 Z641 6),(R (R u96 Z1636 96) u128 128),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R u6 Z641 6)⟩,⟨(R (R Z919 u3 3) u20 20),(R Z1900 u69 69),Z2850,(R (R Z919 u3 3) u20 20)⟩,⟨(R u57 Z1223 57),(R u107 Z2201 107),Z3384,(R u57 Z1223 57)⟩⟩,⟨⟨(R Z443 u2 2),Z1499,(R u107 Z2409 107),Z4105⟩,⟨(R u7 Z694 7),(R u50 Z1696 50),Z2700,(R u7 Z694 7)⟩,⟨Z1035,(R u70 Z1951 70),(R u57 Z2927 57),Z1035⟩,⟨(R u121 Z1261 121),(R u107 Z2258 107),Z3611,(R u121 Z1261 121)⟩⟩,⟨⟨Z506,(R u96 Z1523 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4146⟩,⟨Z735,Z1775,(R u50 Z2760 50),Z735⟩,⟨(R u70 Z1086 70),(R u71 Z2003 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u70 Z1086 70)⟩,⟨Z1333,(R (R Z2300 u61 61) u173 173),Z3868,Z1333⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u96 Z1414 96),Z2346,(R (R Z4047 u20 20) u84 84)⟩,⟨(R Z602 u5 5),Z1573,(R u57 Z2506 57),(R Z602 u5 5)⟩,⟨Z840,Z1869,(R u120 Z2833 120),Z840⟩,⟨(R u71 Z1150 71),Z2126,Z3317,(R u71 Z1150 71)⟩⟩,⟨⟨(R u65 Z405 65),Z1468,Z2372,Z4072⟩,⟨(R u6 Z653 6),(R u1 Z1647 1),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u6 Z653 6)⟩,⟨Z939,(R u6 Z1923 6),(R u120 Z2889 120),Z939⟩,⟨(R u57 Z1231 57),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3415,(R u57 Z1231 57)⟩⟩,⟨⟨Z459,(R u96 Z1509 96),(R u107 Z2414 107),Z4114⟩,⟨(R u7 Z704 7),(R u50 Z1710 50),(R (R Z2722 u61 61) u181 181),(R u7 Z704 7)⟩,⟨Z1043,(R u7 Z1967 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z1043⟩,⟨Z1277,Z2262,Z3670,Z1277⟩⟩,⟨⟨(R u107 Z516 107),Z1534,Z2470,Z4160⟩,⟨(R u96 Z771 96),(R u107 Z1783 107),(R u50 Z2771 50),(R u96 Z771 96)⟩,⟨(R u70 Z1095 70),Z2038,(R (R (R Z3207 u122 122) u125 125) u128 128),(R u70 Z1095 70)⟩,⟨(R Z1370 u123 123),Z2317,Z4021,(R Z1370 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1375,(R (R Z2328 u105 105) u125 125),(R (R Z4032 u20 20) u84 84)⟩,⟨Z556,Z1553,(R Z2485 u128 128),Z556⟩,⟨(R u1 Z798 1),Z1800,Z2788,(R u1 Z798 1)⟩,⟨(R u70 Z1103 70),(R u120 Z2054 120),Z3231,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1450 u61 61) u157 157),Z2358,Z4054⟩,⟨Z618,(R u96 Z1615 96),(R u121 Z2532 121),Z618⟩,⟨(R (R (R Z894 u66 66) u84 84) u114 114),Z1883,(R u120 Z2838 120),(R (R (R Z894 u66 66) u84 84) u114 114)⟩,⟨Z1158,Z2154,Z3372,Z1158⟩⟩,⟨⟨Z424,(R Z1479 u125 125),Z2382,Z4082⟩,⟨(R u70 Z670 70),(R u65 Z1673 65),(R Z2644 u123 123),(R u70 Z670 70)⟩,⟨(R (R Z949 u67 67) u84 84),(R u70 Z1940 70),(R u120 Z2904 120),(R (R Z949 u67 67) u84 84)⟩,⟨(R u121 Z1249 121),(R u107 Z2251 107),Z3472,(R u121 Z1249 121)⟩⟩,⟨⟨(R Z473 u66 66),Z1514,(R u107 Z2421 107),Z4122⟩,⟨(R u71 Z721 71),(R (R Z1742 u66 66) u114 114),(R Z2747 u125 125),(R u71 Z721 71)⟩,⟨Z1057,(R u71 Z1988 71),(R (R (R Z3101 u122 122) u123 123) u128 128),Z1057⟩,⟨Z1312,Z2267,Z3746,Z1312⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z1391,Z2335,(R (R Z4037 u20 20) u84 84)⟩,⟨Z574,(R u96 Z1563 96),(R u57 (R u50 Z2490 50) 57),Z574⟩,⟨(R u65 Z824 65),Z1839,Z2806,(R u65 Z824 65)⟩,⟨(R u7 Z1127 7),(R u57 Z2074 57),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u7 Z1127 7)⟩⟩,⟨⟨(R u1 Z373 1),Z1455,Z2362,Z4061⟩,⟨(R Z627 u69 69),(R u96 Z1627 96),(R u50 Z2551 50),(R Z627 u69 69)⟩,⟨Z898,Z1890,Z2845,Z898⟩,⟨(R u120 (R u96 Z1204 96) 120),(R (R Z2166 u105 105) u122 122),Z3378,(R u120 (R u96 Z1204 96) 120)⟩⟩,⟨⟨Z437,Z1488,Z2396,Z4089⟩,⟨(R u70 Z677 70),(R u65 Z1685 65),(R u120 Z2679 120),(R u70 Z677 70)⟩,⟨(R Z1027 u5 5),(R u70 Z1947 70),(R (R u120 Z2910 120) u128 128),(R Z1027 u5 5)⟩,⟨(R u121 Z1257 121),(R u107 Z2255 107),Z3598,(R u121 Z1257 121)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R u96 Z1519 96),(R u107 Z2427 107),Z4141⟩,⟨(R u71 Z729 71),Z1746,(R Z2752 u125 125),(R u71 Z729 71)⟩,⟨(R u6 Z1074 6),(R u71 Z1999 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u6 Z1074 6)⟩,⟨(R Z1320 u122 122),Z2283,Z3824,(R Z1320 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z1407 96),Z2341,(R (R Z4043 u20 20) u84 84)⟩,⟨Z590,(R u96 Z1567 96),(R u57 Z2499 57),Z590⟩,⟨(R u65 Z834 65),Z1850,Z2823,(R u65 Z834 65)⟩,⟨(R u71 Z1142 71),Z2117,(R (R Z3261 u125 125) u128 128),(R u71 Z1142 71)⟩⟩,⟨⟨(R u1 Z383 1),Z1462,Z2368,Z4066⟩,⟨(R u6 Z647 6),(R (R u96 Z1637 96) u128 128),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R u6 Z647 6)⟩,⟨(R (R Z923 u3 3) u20 20),(R Z1901 u69 69),Z2858,(R (R Z923 u3 3) u20 20)⟩,⟨(R u57 Z1225 57),(R u107 Z2203 107),Z3385,(R u57 Z1225 57)⟩⟩,⟨⟨Z450,Z1500,Z2410,Z4107⟩,⟨(R u7 Z695 7),(R u50 Z1701 50),Z2707,(R u7 Z695 7)⟩,⟨Z1037,Z1952,(R u57 Z2928 57),Z1037⟩,⟨Z1269,(R u107 Z2259 107),Z3613,Z1269⟩⟩,⟨⟨(R u107 Z507 107),Z1525,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4153⟩,⟨Z739,(R u107 Z1777 107),Z2761,Z739⟩,⟨(R u70 Z1089 70),(R u71 Z2004 71),Z3204,(R u70 Z1089 70)⟩,⟨(R (R Z1344 u59 59) u155 155),Z2304,(R (R Z4015 u20 20) u84 84),(R (R Z1344 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),Z1417,Z2348,Z4048⟩,⟨Z609,Z1575,(R u121 Z2525 121),Z609⟩,⟨Z845,(R Z1874 u5 5),(R u120 Z2834 120),Z845⟩,⟨(R u71 Z1152 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3318,(R u71 Z1152 71)⟩⟩,⟨⟨(R u65 Z408 65),Z1471,Z2374,Z4075⟩,⟨(R u70 Z661 70),(R u1 Z1649 1),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u70 Z661 70)⟩,⟨Z942,(R u6 Z1924 6),(R u120 Z2892 120),Z942⟩,⟨(R u57 Z1232 57),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3417,(R u57 Z1232 57)⟩⟩,⟨⟨Z463,(R u96 Z1510 96),(R u107 Z2415 107),Z4115⟩,⟨(R u7 Z706 7),Z1720,(R (R Z2725 u61 61) u181 181),(R u7 Z706 7)⟩,⟨Z1045,(R u7 Z1968 7),Z3052,Z1045⟩,⟨(R (R Z1291 u58 58) u154 154),Z2263,Z3689,(R (R Z1291 u58 58) u154 154)⟩⟩,⟨⟨(R u107 Z519 107),Z1547,Z2472,Z4161⟩,⟨(R u96 Z775 96),(R u107 Z1786 107),(R u120 Z2781 120),(R u96 Z775 96)⟩,⟨(R u70 Z1097 70),(R u120 Z2043 120),(R (R Z3208 u125 125) u128 128),(R u70 Z1097 70)⟩,⟨(R Z1371 u123 123),(R (R Z2323 u105 105) u125 125),Z4023,(R Z1371 u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
