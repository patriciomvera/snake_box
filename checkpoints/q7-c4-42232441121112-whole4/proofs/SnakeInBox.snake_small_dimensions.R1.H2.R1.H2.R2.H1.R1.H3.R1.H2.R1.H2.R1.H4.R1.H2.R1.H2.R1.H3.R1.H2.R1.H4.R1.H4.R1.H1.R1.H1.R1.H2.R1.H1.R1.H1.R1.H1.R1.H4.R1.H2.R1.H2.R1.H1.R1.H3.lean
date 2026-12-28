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
private def s2174054 : Store4 := (node (node (node (node (node (lf 548871) (lf 1450159) (lf 14967054487) (lf 3342673)) (node (lf 401425) (lf 12416639157) (lf 15101321375) (lf 17046757502)) (node (lf 50031738740763) (lf 12819341473) (lf 61030211084331) (lf 123158724870216)) (node (lf 434213) (lf 1053962173263995074) (lf 136904768684216) (lf 434213))) (node (node (lf 565253) (lf 12550856883) (lf 14564270233) (lf 1187973)) (node (lf 12013723795) (lf 270248416591036442) (lf 123709890961569) (lf 15435874321)) (node (lf 14832345243) (lf 13356277955) (lf 15906726061) (lf 126458870415456)) (node (lf 127005338427555) (lf 7449747535) (lf 17114579134) (lf 127005338427555))) (node (node (lf 900799099506311300) (lf 101716973625493) (lf 121510733373595) (lf 15436128358)) (node (lf 117110136316053) (lf 12685107373) (lf 15772475619) (lf 128653061865496)) (node (lf 10671579287) (lf 1630279) (lf 17114718415) (lf 10671579287)) (node (lf 837765199746654370) (lf 53331750412361) (lf 3326221) (lf 837765199746654370))) (node (node (lf 647185) (lf 855785096552530086) (lf 15101305037) (lf 12483354682)) (node (lf 10671546515) (lf 12819325111) (lf 60480052543526) (lf 119858981978166)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 130857723297968) (lf 2617548835)) (node (lf 3288719399) (lf 46734814781461) (lf 3309867) (lf 3288719399)))) (node (node (node (lf 1597573) (lf 3959857203) (lf 14899937430) (lf 3318163)) (node (lf 1450129) (lf 16711622839) (lf 17114587355) (lf 12080783412)) (node (lf 120409073885339) (lf 12685025441) (lf 131407546245291) (lf 139651399532616)) (node (lf 98967120789636) (lf 6241755205) (lf 1802428) (lf 98967120789636))) (node (node (lf 1613957) (lf 12550824083) (lf 136903762026697) (lf 12214255621)) (node (lf 29138736029715) (lf 102816351084699) (lf 1013431976714698912) (lf 16643981329)) (node (lf 12684861589) (lf 1017924579749298371) (lf 69826438324327) (lf 128658296356966)) (node (lf 1035923583015338118) (lf 14027448523) (lf 3162371) (lf 1035923583015338118))) (node (node (lf 630829) (lf 828761849185206420) (lf 1810525) (lf 16644087928)) (node (lf 7822230220957683957892) (lf 1548461) (lf 15772442787) (lf 102266661453876)) (node (lf 8191210140627843104918) (lf 15503777987) (lf 131407411994799) (lf 8191210140627843104918)) (node (lf 3288703019) (lf 123709085573321) (lf 3260687) (lf 3288703019))) (node (node (lf 1433745) (lf 855784546461073558) (lf 8265136760400524181660) (lf 14228185172)) (node (lf 1253401) (lf 12819292335) (lf 1071984270166999238) (lf 136351656640566)) (node (lf 11476983971) (lf 1663051) (lf 129757943038128) (lf 11476983971)) (node (lf 7449468967) (lf 46734747664404) (lf 3178813) (lf 7449468967)))) (node (node (node (lf 1335443) (lf 3691405347) (lf 15101272277) (lf 3342703)) (node (lf 1812111379) (lf 136901614280857) (lf 1843297) (lf 13422362641)) (node (lf 981871590655615122) (lf 104466222547104) (lf 1071986469458690218) (lf 128657088397396)) (node (lf 3691307043) (lf 14832738507) (lf 2089087) (lf 3691307043))) (node (node (lf 581639) (lf 270246767524986916) (lf 136903761928345) (lf 13422862408)) (node (lf 46731190542357) (lf 846779546229620890) (lf 843875) (lf 98966247473176)) (node (lf 6375612447) (lf 5704818755) (lf 69826438291503) (lf 139653681234026)) (node (lf 30789547114504) (lf 13893198023) (lf 3227907) (lf 30789547114504))) (node (node (lf 1679505) (lf 279253966913945638) (lf 53332555767885) (lf 1187975)) (node (lf 30238650343447) (lf 1564735) (lf 7315431461) (lf 123157382692916)) (node (lf 10625473221738958618640) (lf 40136939708425) (lf 9372022478413690945710) (lf 10625473221738958618640)) (node (lf 7315365933) (lf 8265082710607389065360) (lf 3227925) (lf 7315365933))) (node (node (lf 1695879) (lf 66524279136309) (lf 53332690034719) (lf 15033491552)) (node (lf 252219172996677640) (lf 17114325151) (lf 1071983720075411622) (lf 119859250413626)) (node (lf 15235113123) (lf 129206509478091) (lf 6577340466) (lf 15235113123)) (node (lf 12819243183) (lf 119311307415701) (lf 3350935) (lf 12819243183)))) (node (node (node (lf 1089541) (lf 12282405043) (lf 15101272265) (lf 1089543)) (node (lf 3025491222364862709779) (lf 34638710399003) (lf 53332488618016) (lf 14630469649)) (node (lf 2214830101) (lf 5033730115) (lf 7315742765) (lf 126458467762266)) (node (lf 6912663591) (lf 1695823) (lf 69826371108926) (lf 6912663591))) (node (node (lf 1630343) (lf 270246767524872212) (lf 423388948615282714) (lf 14630821978)) (node (lf 99516071190675) (lf 1423171021246398492) (lf 7181492323) (lf 116558433779736)) (node (lf 10805829787) (lf 5704884293) (lf 16040943823) (lf 10805829787)) (node (lf 129205167038635) (lf 16040714439) (lf 3195149) (lf 129205167038635))) (node (node (lf 1679533) (lf 279253416822489110) (lf 14832853205) (lf 12080701492)) (node (lf 100615985504407) (lf 69823216672815) (lf 59380205125668) (lf 139650057355316)) (node (lf 15100813469) (lf 43985364631560) (lf 15906709681) (lf 15100813469)) (node (lf 12684992677) (lf 6107586627) (lf 3178785) (lf 12684992677))) (node (node (lf 927837191354318982) (lf 3825639449) (lf 69825364451359) (lf 15704580202)) (node (lf 7969822186296669536392) (lf 140200551833775) (lf 16712016073) (lf 136351925076026)) (node (lf 303139) (lf 129207314768067) (lf 16712007896) (lf 303139)) (node (lf 16040452263) (lf 118761551593620) (lf 3195211) (lf 16040452263))))) (node (node (node (node (lf 9518817198302440767492) (lf 1450157) (lf 14564253847) (lf 3162451)) (node (lf 663569) (lf 101717107974297) (lf 140202833862863) (lf 10200743953)) (node (lf 10404224882845128286226) (lf 12819308721) (lf 61030076801099) (lf 126457259802696)) (node (lf 3557138469) (lf 5167996997) (lf 15906611389) (lf 3557138469))) (node (node (lf 1122437) (lf 12282388643) (lf 16711884953) (lf 10201636888)) (node (lf 12013756563) (lf 279255615845777434) (lf 123709890896033) (lf 15436226662)) (node (lf 10805813397) (lf 15235326147) (lf 1941709) (lf 128657893703776)) (node (lf 127005875298467) (lf 7449731147) (lf 140203706269886) (lf 127005875298467))) (node (node (lf 237585) (lf 103915996881045) (lf 122060556427466) (lf 15704342533)) (node (lf 117110136348821) (lf 12685107357) (lf 15504007363) (lf 136349643374616)) (node (lf 12819095707) (lf 12027628456416746422278) (lf 17114718383) (lf 12819095707)) (node (lf 1053937981860438178) (lf 53331750395977) (lf 3162383) (lf 1053937981860438178))) (node (node (lf 647175) (lf 855785096552530070) (lf 15101304989) (lf 13422362631)) (node (lf 12282159251) (lf 12819325103) (lf 56631426072614) (lf 123157516910646)) (node (lf 3615787041520735256611) (lf 8560226109437932765320) (lf 1071986469257216176) (lf 3615787041520735256611)) (node (lf 4228243499) (lf 51132995510293) (lf 3211569) (lf 4228243499)))) (node (node (node (lf 1204359) (lf 3557187619) (lf 14497136790) (lf 3342701)) (node (lf 1712273) (lf 136901614297241) (lf 17114587343) (lf 12214255633)) (node (lf 102815008776339) (lf 855787295642878112) (lf 131407411962059) (lf 119860995244116)) (node (lf 810742502000967812) (lf 7315497029) (lf 15839494332) (lf 810742502000967812))) (node (node (lf 73735) (lf 6863008549520194945170) (lf 136904298930377) (lf 12214902838)) (node (lf 46730922074131) (lf 855787295844221098) (lf 1013431976446263456) (lf 16644186232)) (node (lf 14832345237) (lf 1613893) (lf 69826438324303) (lf 136354877866086)) (node (lf 30789547114532) (lf 14027448519) (lf 3187075) (lf 30789547114532))) (node (node (lf 9887797121271134814212) (lf 846776247694688404) (lf 53332555817045) (lf 17046683653)) (node (lf 7822230220957885309060) (lf 1548445) (lf 1053968771877191842) (lf 109963242962996)) (node (lf 1318945) (lf 15503843527) (lf 140203773485263) (lf 1318945)) (node (lf 4094009387) (lf 15101206735) (lf 3293455) (lf 4094009387))) (node (node (lf 1695889) (lf 1515577) (lf 1826911) (lf 14630469639)) (node (lf 252219172996694036) (lf 12819292319) (lf 1071984270166999206) (lf 139650191573046)) (node (lf 12013854883) (lf 58829979623499) (lf 811091) (lf 12013854883)) (node (lf 7449600047) (lf 50583239688212) (lf 3277117) (lf 7449600047)))) (node (node (node (lf 1597587) (lf 3691405331) (lf 14564368585) (lf 3252619)) (node (lf 5570207763) (lf 16711622809) (lf 53332622934096) (lf 13422960712)) (node (lf 1286173) (lf 104465954111648) (lf 1062978719843958954) (lf 136353669906516)) (node (lf 6912532515) (lf 14832771277) (lf 8523726942) (lf 6912532515))) (node (node (lf 1122439) (lf 270246767524986900) (lf 9150593986187708924056) (lf 14227767301)) (node (lf 46732801155093) (lf 1548349) (lf 876643) (lf 100065759117336)) (node (lf 2080595991) (lf 46734412161093) (lf 13503516619794991923246) (lf 139654620758136)) (node (lf 30789547098120) (lf 14966972619) (lf 3350935) (lf 30789547098120))) (node (node (lf 1286277) (lf 279253966913945622) (lf 53332555767837) (lf 10200743943)) (node (lf 10256524826167014998022) (lf 69823216705591) (lf 7248560196) (lf 126455917625396)) (node (lf 10625756950164884652048) (lf 44535120437257) (lf 16040960233) (lf 10625756950164884652048)) (node (lf 11611234469) (lf 6107603027) (lf 3211543) (lf 11611234469))) (node (node (lf 1433759) (lf 3825655833) (lf 69825498701903) (lf 15435874311)) (node (lf 119309428007063) (lf 140200551866551) (lf 16712016103) (lf 123157785346106)) (node (lf 8338730055520019054755) (lf 129206375243971) (lf 1859763) (lf 8338730055520019054755)) (node (lf 16040468655) (lf 120960776315076) (lf 3178821) (lf 16040468655)))) (node (node (node (lf 73733) (lf 12550840499) (lf 16711950553) (lf 1106053)) (node (lf 10134659219) (lf 34638576115739) (lf 123710025212121) (lf 14630920282)) (node (lf 6241394717) (lf 5570601027) (lf 1639370194860736556) (lf 128657491050586)) (node (lf 56628540137507) (lf 5436465227) (lf 140203773386943) (lf 56628540137507))) (node (node (lf 4899151881) (lf 103916265447603) (lf 423388948615217178) (lf 15033171973)) (node (lf 117108257235091) (lf 12685107381) (lf 6913024035) (lf 119856968712216)) (node (lf 10805829783) (lf 97926090784102505085681668) (lf 17114718439) (lf 10805829783)) (node (lf 102816082649251) (lf 16040845519) (lf 3244301) (lf 102816082649251))) (node (node (lf 918828892453732484) (lf 105015777091751) (lf 14832853197) (lf 12214255623)) (node (lf 10671562903) (lf 69823216672799) (lf 7248314404) (lf 102266795671606)) (node (lf 15100813465) (lf 43985364615176) (lf 15906513073) (lf 15100813465)) (node (lf 15906218149) (lf 6107586579) (lf 3211553) (lf 15906218149))) (node (node (lf 1187857) (lf 8120639541) (lf 15101321435) (lf 16643981319)) (node (lf 7969822190145161576584) (lf 140200551833759) (lf 136355080093896) (lf 139650460008506)) (node (lf 3557072931) (lf 981897982156300482) (lf 16712007864) (lf 3557072931)) (node (lf 16040583343) (lf 120960574849172) (lf 3260747) (lf 16040583343))))) (node (node (node (node (lf 1204357) (lf 1466419) (lf 14966907031) (lf 3277139)) (node (lf 1187977) (lf 136901614297269) (lf 140202833862815) (lf 10201735192)) (node (lf 102815008792731) (lf 12819243169) (lf 61030076801067) (lf 128656283091016)) (node (lf 99517413499043) (lf 6241755211) (lf 1933532) (lf 99517413499043))) (node (node (lf 1220741) (lf 12282388627) (lf 136904298930389) (lf 12080021509)) (node (lf 801725406134829203) (lf 103916399648923) (lf 1013431976714764496) (lf 15704342545)) (node (lf 12684894365) (lf 13624729795) (lf 1941677) (lf 136354475212896)) (node (lf 127005875364007) (lf 6375989319) (lf 140203706269886) (lf 127005875364007))) (node (node (lf 368657) (lf 846777897163571364) (lf 122060556427418) (lf 15704563818)) (node (lf 6641530511650192507012) (lf 12685058205) (lf 15504007331) (lf 139648178307096)) (node (lf 12819095703) (lf 13893181639) (lf 140203773485287) (lf 12819095703)) (node (lf 1053944579064422562) (lf 12396576851988690042896) (lf 3211535) (lf 1053944579064422562))) (node (node (lf 9961593105864873607174) (lf 828762948696850582) (lf 14832804045) (lf 13422878792)) (node (lf 12282224791) (lf 12819325087) (lf 128108608643271) (lf 126456051843126)) (node (lf 11208532131) (lf 8560262142083443769480) (lf 130857723101360) (lf 11208532131)) (node (lf 7449468971) (lf 50583239802948) (lf 3244337) (lf 7449468971)))) (node (node (node (lf 1335431) (lf 3557187603) (lf 122060287819926) (lf 3285391)) (node (lf 1204243) (lf 12416622745) (lf 17114587295) (lf 12215001142)) (node (lf 120409073868947) (lf 104466222612656) (lf 131407411765419) (lf 123159530176596)) (node (lf 1368103) (lf 7315628109) (lf 15839494332) (lf 1368103))) (node (node (lf 188423) (lf 1482805) (lf 123709622395033) (lf 12482723845)) (node (lf 46732801122323) (lf 855787295844221082) (lf 1013430876934635680) (lf 17046683665)) (node (lf 14832607389) (lf 4899512387) (lf 69826438324271) (lf 139653412798566)) (node (lf 26390829498376) (lf 14966989007) (lf 3195139) (lf 26390829498376))) (node (node (lf 1286289) (lf 846777897163456660) (lf 51133398294605) (lf 17046741118)) (node (lf 1237015) (lf 12685058221) (lf 7315677253) (lf 116560312827956)) (node (lf 53328528793625) (lf 8486430125394151096454) (lf 140203773452495) (lf 53328528793625)) (node (lf 4094042157) (lf 15101206733) (lf 3326223) (lf 4094042157))) (node (node (lf 1302663) (lf 3825655861) (lf 53332690034767) (lf 14630838362)) (node (lf 252215324504653832) (lf 17114325175) (lf 1044962122311188646) (lf 109963645616186)) (node (lf 15235080355) (lf 58829979607107) (lf 811059) (lf 15235080355)) (node (lf 11879702699) (lf 121510599237829) (lf 3277119) (lf 11879702699)))) (node (node (node (lf 1597603) (lf 3959840803) (lf 16711885013) (lf 3187075)) (node (lf 1812127763) (lf 1531963) (lf 53332622934048) (lf 14227767313)) (node (lf 2214830107) (lf 103366442483872) (lf 1941613) (lf 139652204838996)) (node (lf 3691372583) (lf 15906513101) (lf 8523726910) (lf 3691372583))) (node (node (lf 1237127) (lf 252230719546621972) (lf 1794139) (lf 14228168788)) (node (lf 46732801187861) (lf 33539064504365) (lf 811075) (lf 102264782405656)) (node (lf 4228112411) (lf 5167980613) (lf 16040943847) (lf 4228112411)) (node (lf 58827831861283) (lf 16040714443) (lf 3178761) (lf 58827831861283))) (node (node (lf 1679493) (lf 252231819058266134) (lf 12839352759550854397980) (lf 10201653272)) (node (lf 10256632915856606773254) (lf 69823216705583) (lf 7248560164) (lf 128654940913716)) (node (lf 10805829785) (lf 43985364631620) (lf 16040960209) (lf 10805829785)) (node (lf 15906218155) (lf 5704933443) (lf 3227927) (lf 15906218155))) (node (node (lf 1695903) (lf 8120639543) (lf 69825498701855) (lf 15436144742)) (node (lf 6789122479188201341064) (lf 140200551866543) (lf 15638257865) (lf 126456320278586)) (node (lf 1351717) (lf 129207314784459) (lf 1851570) (lf 1351717)) (node (lf 12819226795) (lf 990910679573102740) (lf 3227973) (lf 12819226795)))) (node (node (node (lf 172037) (lf 12148170915) (lf 15101272217) (lf 1187845)) (node (lf 10403094675) (lf 279256166205636650) (lf 123710025212065) (lf 15033171985)) (node (lf 4093878293) (lf 6644342851) (lf 1941739) (lf 136354072559706)) (node (lf 56628540203047) (lf 5436465223) (lf 17114710238) (lf 56628540203047))) (node (node (lf 79791760533807327459983364) (lf 103915996995733) (lf 423388398255423514) (lf 15033475168)) (node (lf 117110136283283) (lf 1548475) (lf 7181459523) (lf 123155503644696)) (node (lf 12819112095) (lf 918844288368394372) (lf 16040911055) (lf 12819112095)) (node (lf 129205167055019) (lf 8781650092566125297862) (lf 3260685) (lf 129205167055019))) (node (node (lf 253969) (lf 100617327796375) (lf 14832853149) (lf 12214919222)) (node (lf 12282175639) (lf 11732412989545260630046) (lf 1892455) (lf 109963377180726)) (node (lf 8264866511433774596240) (lf 128106595147973) (lf 15638077617) (lf 8264866511433774596240)) (node (lf 15906349229) (lf 12470404363979179180050) (lf 3277089) (lf 15906349229))) (node (node (lf 139273) (lf 66524279119897) (lf 15101321423) (lf 16644104312)) (node (lf 7969822190145161560200) (lf 9371806279240076607646) (lf 1925227) (lf 116561655005256)) (node (lf 3557138469) (lf 1053955576194228418) (lf 16711876792) (lf 3557138469)) (node (lf 1450033) (lf 990910679573102740) (lf 3178833) (lf 1450033))))) (node (node (node (node (lf 1335429) (lf 3691421747) (lf 14899937478) (lf 3178845)) (node (lf 1319057) (lf 12416639129) (lf 14967070927) (lf 12080021521)) (node (lf 102814874558611) (lf 12685090993) (lf 486447590205374506) (lf 136352864600136)) (node (lf 94569074278532) (lf 5436448837) (lf 1933500) (lf 94569074278532))) (node (node (lf 1351813) (lf 12550824099) (lf 123709622493337) (lf 12080685108)) (node (lf 1220629) (lf 105015911276699) (lf 1013431976714764448) (lf 15704662122)) (node (lf 14832378013) (lf 15235342531) (lf 1957999) (lf 139653010145376)) (node (lf 819750800901554310) (lf 7449862223) (lf 140203706269886) (lf 819750800901554310))) (node (node (lf 630801) (lf 846777897163571348) (lf 122060489179290) (lf 16643981317)) (node (lf 7822122132367603810436) (lf 1548469) (lf 15772442819) (lf 100067638165556)) (node (lf 14966841503) (lf 15503794375) (lf 131407411994831) (lf 14966841503)) (node (lf 1417261) (lf 12396644407632502292496) (lf 3244303) (lf 1417261))) (node (node (lf 1302673) (lf 855785096552431766) (lf 14832803997) (lf 14227767303)) (node (lf 6715326495144419672198) (lf 17114325179) (lf 131407143526599) (lf 128655075131446)) (node (lf 11476967587) (lf 8560262142083443753096) (lf 130857454665904) (lf 11476967587)) (node (lf 4228243495) (lf 50583239802900) (lf 3309873) (lf 4228243495)))) (node (node (node (lf 1597575) (lf 3959873587) (lf 14899789974) (lf 3309935)) (node (lf 1543675923) (lf 16711622837) (lf 9371954918371161129118) (lf 12483436602)) (node (lf 837756402579759250) (lf 104466222612640) (lf 1071986469458690250) (lf 126458065109076)) (node (lf 3154436131) (lf 14027432139) (lf 15839494332) (lf 3154436131))) (node (node (lf 319495) (lf 33538661720085) (lf 136904298930329) (lf 12483338298)) (node (lf 29139004497941) (lf 855787295844155546) (lf 1859683) (lf 17046839422)) (node (lf 4228128799) (lf 46734412128323) (lf 69826438291535) (lf 136355146301546)) (node (lf 30788876009480) (lf 16040730831) (lf 3219847) (lf 30788876009480))) (node (node (lf 1417361) (lf 1499191) (lf 51133398294557) (lf 1187847)) (node (lf 30238247673875) (lf 12685058205) (lf 7315677221) (lf 119858847760436)) (node (lf 53328528777241) (lf 1646665) (lf 140203773452463) (lf 53328528777241)) (node (lf 7315234853) (lf 15101206729) (lf 3195157) (lf 7315234853))) (node (node (lf 1433735) (lf 31339772813337) (lf 69825498701915) (lf 15033171975)) (node (lf 252219172996694024) (lf 17114325167) (lf 1071984270166769830) (lf 116560715481146)) (node (lf 12013887651) (lf 12175328513094859710530) (lf 679987) (lf 12013887651)) (node (lf 11879702695) (lf 121510599237781) (lf 3309887) (lf 11879702695)))) (node (node (node (lf 873787397950718084) (lf 3959840787) (lf 14564368537) (lf 3219847)) (node (lf 5570224147) (lf 34638710399019) (lf 53332622835744) (lf 14228267092)) (node (lf 4093878299) (lf 4765294659) (lf 7315742797) (lf 123159932829786)) (node (lf 6912598055) (lf 15906611405) (lf 8523595838) (lf 6912598055))) (node (node (lf 1368199) (lf 270245118056103956) (lf 423388948615282762) (lf 14630469637)) (node (lf 83418980732527781374738436) (lf 33539064504349) (lf 811043) (lf 109961363914776)) (node (lf 6375596055) (lf 5704851525) (lf 17114718443) (lf 6375596055)) (node (lf 10994736874783114616866) (lf 14966972615) (lf 3178765) (lf 10994736874783114616866))) (node (node (lf 1417373) (lf 279253966913847318) (lf 15101305051) (lf 12080021511)) (node (lf 10268893331) (lf 69823216705567) (lf 6577225764) (lf 136351522422836)) (node (lf 15100813471) (lf 40136872591368) (lf 16040960177) (lf 15100813471)) (node (lf 15906250925) (lf 5704933395) (lf 3162395) (lf 15906250925))) (node (node (lf 1695919) (lf 66524279136281) (lf 69825364451407) (lf 15704342535)) (node (lf 7969714099905612644488) (lf 140200551866527) (lf 136904835915977) (lf 128655343566906)) (node (lf 3557072931) (lf 129206509461699) (lf 2039929) (lf 3557072931)) (node (lf 12819226791) (lf 120960776315028) (lf 3227975) (lf 12819226791)))) (node (node (node (lf 303109) (lf 12148170899) (lf 16711885001) (lf 1089553)) (node (lf 10403111059) (lf 279256166205636634) (lf 123710025113761) (lf 15033573472)) (node (lf 10805813403) (lf 5570617411) (lf 15906726093) (lf 139652607492186)) (node (lf 88859811120685952352403462) (lf 6376005711) (lf 17114710206) (lf 88859811120685952352403462))) (node (node (lf 684626317392527492) (lf 103916265447573) (lf 122610379350219) (lf 15435874309)) (node (lf 99516339658901) (lf 12685107381) (lf 7181459491) (lf 126454038577176)) (node (lf 14966595743) (lf 954875284410613892) (lf 16040911023) (lf 14966595743)) (node (lf 129205167022243) (lf 1712209) (lf 3293453) (lf 129205167022243))) (node (node (lf 385041) (lf 105015642742935) (lf 15101305045) (lf 12482723847)) (node (lf 100615985488019) (lf 11732696719070832476190) (lf 60480052543558) (lf 116560447045686)) (node (lf 1335331) (lf 128107668906181) (lf 130857723298000) (lf 1335331)) (node (lf 8707709976289488486564) (lf 1744981) (lf 3211559) (lf 8707709976289488486564))) (node (node (lf 270353) (lf 8120639513) (lf 17114603743) (lf 17046683655)) (node (lf 1269787) (lf 12819341489) (lf 61030211084363) (lf 119860189937736)) (node (lf 368677) (lf 1053962173398221003) (lf 136904768684216) (lf 368677)) (node (lf 1369121227842879504) (lf 14967054535) (lf 3211601) (lf 1369121227842879504))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19239ac0dd0815 0x185c2e247378b8a 0x1ce600180650b5a 0x1c0239dc19b033a) (w 0xb4c2ca473d866e 0x148428f805a8e7f 0x170c30a85fc8a3f 0x16a430a85b68e83)) (q (w 0x1d1600187438096 0x1d1e26384c9002d 0x1d2626383790a25 0x2b43a5c5a90005) (w 0x16bc2dc474d8b56 0x17162e285b98096 0x1d3e1138229002d 0x1d0a3a8c45b00b5))) (q (q (w 0xa3a1c0030306 0x13042ba47538b5a 0x1cf639e870c8eab 0x16723abc19904a1) (w 0xcac26b47598a82 0xbdc17a80788eb7 0xa96152844485eb 0x1e217bc4c5002d)) (q (w 0xa3aec3b903f6 0x1d7e2d785ad096a 0x13523b0c3d30ae1 0xcdc26b47638962) (w 0x81c13682348ecb 0x1da616385868ecf 0x9923b5c4f30af1 0xc523b6c219050a)))) (q (q (q (w 0x14ec2b3476f858e 0x1dce25c85708ee3 0x15ea3bac6130bed 0xa242be4777851e) (w 0x7c00e82348ef3 0x13d429d84ee8ef7 0x1dfe144857a8efb 0x1e061128223002d)) (q (w 0x7c3c1c4b109ad 0x103a3c2c63f0042 0xb2402d47878912 0x12342a180788f13) (w 0x86414082628f17 0x1e3e23785968f1b 0x7c00e82070469 0x1e4e20f85788f23))) (q (q (w 0x15f23cac46b0b2d 0x11942c24797882a 0x1e6e11082628f33 0x1e7611082bd0559) (w 0x16523cfc21b0559 0x175a3d0c597074e 0x13e42bc45d78c2a 0x1e96292805a8f47)) (q (w 0x15f23d3c47b0811 0xe842c947a9851e 0x1eae23984970743 0x16823d6c1f700f1) (w 0x13a23c5c59f0f16 0x15342ce47af868e 0xb843cd47b18916 0x1ece25884e28f37))))) (q (q (q (q (w 0x1e323dac4b109bd 0x148c3d247b785da 0x1eee29785928f73 0xd323dec2c70b11) (w 0x15cc28843218642 0x1942d985cc8f7f 0x86c15d82448b67 0x1f0617880788b9b)) (q (w 0x17b21cfc39f0741 0x19416e85c90c1a 0xe8629b859c85bb 0x164a2f6c2910af9) (w 0x14f427447c38a4e 0x1e4613887908f8b 0x1e9609383970f49 0x102a3e3c4f509d5))) (q (q (w 0x105c20547c9868e 0x1f362b587648f97 0x16823e7c2c7048d 0x150c2d247d185da) (w 0x11743a845a585de 0x27c22e810e8ea3 0x1f4e2238443081e 0x16142c382c90ea1)) (q (w 0x1f5e16585888fab 0x1494291875100b6 0xe420747d98faa 0x14fc0d347db806a) (w 0x541a484e909da 0x14f407280788fbb 0x1f74274840f0a7e 0x118c02d47dd8692)))) (q (q (q (w 0x1f123f0c3970fbf 0x118c25347c58696 0xb2c3c447e382b2 0x28605080e68f13) (w 0x16242c384670f71 0x1e2429187988fcb 0x182430747998fca 0x183e03285330b96)) (q (w 0x16542cb83a708ea 0x1fa619b84d28fcf 0xc4a3f5c0b30465 0x1d2a3f6c68d05da) (w 0xcac1b1474b8b56 0x1fbe221869a86c7 0x1a4a3f8c0b307cd 0x11bc3f747f38fd2))) (q (q (w 0x137c35147ef88d6 0x1fde2db804a8feb 0x1dc604580890ee1 0x167a3fcc0cd081d) (w 0x1dbc34447fb85da 0x2bc11947fd84e2 0x21c13887ec8fff 0x105434b47ed8112)) (q (w 0x200620f8693066e 0x192401c46b0929 0xcc43a945c58b8a 0x185c2d645af8b5e) (w 0x2ac05887448b5b 0x2ae327861d00f6 0xfac1f2851707aa 0x31a3a9c4b309a6)))))) (q (q (q (q (q (w 0x1884122824d043e 0xce42694805809a 0x5a403c4b30a2e 0x2012404c21d043e) (w 0x6043448175058e 0xfbc2c4480581d2 0x5d440282c7049a 0x932402c1810d12)) (q (w 0xf5c3a2480b858e 0xfa4229880d87aa 0x201c40580a707d6 0x1a4c34b869f066e) (w 0x1a142108417083a 0x193c30e807b100a 0x5e40bf81750d4e 0x1a32402c1810d12))) (q (q (w 0x9ac0768281019e 0x202c0a787449017 0x1ec1fd80a701e2 0x202e135864f0c3a) (w 0xd24351819909c5 0x5c34683290682 0x15cc10e821f0432 0x92a407c6510c42)) (q (w 0x204e4078811858e 0xfec407845906fd 0x163240ac06b00a2 0x206626988178a2a) (w 0x12cc40a832b07da 0x202a1f6c24b0d4e 0xfbc40c8335065a 0x12cc16383ed07e2)))) (q (q (q (w 0x104c349803b0d4e 0x1a1434484110d3e 0x864050840e87db 0xdf419282c70496) (w 0x1342348813087e 0x1ac033865100a2 0x124435381750966 0x1a243de81810d12)) (q (w 0x5fc0bc880507da 0x1ef21f7c1750302 0xcdc1f8c7530892 0x1a1435384190d26) (w 0xfbc19583f0887f 0x1a14344843f0d3e 0x5e440283ed0d2e 0x1a9c0ba818102fe))) (q (q (w 0x1454224858c87df 0x12cc26983f18ea6 0x1a6c4018446887f 0x114c0a783e707a6) (w 0x16a42d585b70096 0x1ec21f83310006 0x10fe403864f0c3a 0x1a4c3f4833707e1)) (q (w 0xdf421f869f0832 0x31c009808d013a 0x18841f780a7047e 0x12cc0358051009a) (w 0x1a5c34286890d4e 0x5fc0bc880507da 0x201414681750302 0xc52046c1810d12))))) (q (q (q (q (w 0x14a427043ed8502 0xc4415e868e87df 0x94a1f8c2d105a6 0x107c349443f841e) (w 0x13cc26585748b53 0x22c04485150ad2 0x8f4008801309b2 0x105440080cb018e)) (q (w 0x1a9c259804d0c42 0x1352065c0e9011a 0x1d4e353823d8966 0x200e344827d0471) (w 0x200a3a9c08d0ea5 0x1aac15980a7011a 0x161a065c2c70196 0x32e06588038a2a))) (q (q (w 0x1d4a402c37d088d 0x115c2c440cb8196 0x202e0d184f08ea7 0x12cc21087650d25) (w 0x32c34284170d2e 0x1a32065c6a7011a 0xb442cb48138512 0x20661598230902b)) (q (w 0x159240dc33707c9 0x22c04485370a3a 0x207e0c08234903b 0x1e0a410c28f0d11) (w 0x160c18848238302 0x188426182f6904b 0x4c26542f78ca2 0x37407d48278022)))) (q (q (q (w 0x1dba415c6851053 0x20b6044808704d6 0x165c16882c70621 0x1abc2358089010e) (w 0x149c28786a6905f 0x164c1b484af0a06 0x20aa418c4370ae2 0x21c042826b04fa)) (q (w 0xf4c23588309057 0x37414380fa9063 0x20d604380851067 0x112441a87f10d09) (w 0x160c40a8310906b 0x112404480871062 0x11ec34d869708d6 0x1a2441a868d040e))) (q (q (w 0x1a5c1e9849b105e 0x126e357847b0d36 0x8c2417c18109b5 0x66427048318302) (w 0x20de0598234906b 0x159441cc51509a5 0x13cc2b3483b866e 0x20fe0458089107b)) (q (w 0x210604580890acd 0xfac0e781190095 0x201c19b87650fd2 0x210427a86930966) (w 0x1942e185ab0b6e 0x14a43518495025e 0x165c29381eb0a56 0x193c30e807b0b26))))))) (q (q (q (q (q (q (w 0x46635386af0892 0x15920e7c4230bd9 0x147404580890f86 0x1abc24d869f0232) (w 0x11a224dc69708d6 0x13424d847f0912 0x824418449b80a2 0xb1c34786890b57)) (q (w 0xc4413582b3057a 0x224043859b0626 0x83c13587568b37 0x139440785748b6f) (w 0x604195840b0d12 0x135426980cd011a 0x83c2db86a304a6 0x1a34347826b0966))) (q (q (w 0xb4417682e7062a 0x15942cf85150b06 0x224043859b1082 0x20741bf86a70116) (w 0xdfe03580510912 0xfe22cdc1810ec5 0x3743e545b78656 0x16de05385b68bdb)) (q (w 0x123a3e1c4b909bd 0x1ac033845908be 0xa2c07d449b8936 0x1f2e043808501ba) (w 0x3f2407c2e10d1d 0x1a2434284170182 0x214135827104ee 0xdfc24d4843810e)))) (q (q (q (w 0x13d425886a286ff 0x1a8c25c86a68937 0x1a3a422c53b0a6e 0xa24189443f887e) (w 0x211e044808705da 0x2016009810d1009 0xdfc424c2e70b41 0x210c3e8868c9097)) (q (w 0x83c1688252909b 0x3343e8868d0b42 0x1a3c20a86ab109a 0x165a425c37f1096) (w 0x14a42c9484d85a6 0xb444128564909f 0x21c2c985970a4e 0x1abc412c08b0112))) (q (q (w 0x212c428c6af08de 0x1a7c23788249097 0x14ec42287f4904b 0x103c2ce83410a4e) (w 0x212c41286af06fe 0x13402884690d3e 0x20b434447f58d36 0x1923f6c26b0fda)) (q (w 0xa3c3b748258b8e 0x206a3b7c089010e 0x1a5c349882d87a6 0x11243fa84110832) (w 0x1d3c0e047f58d36 0x210c415868c9097 0x210e01d81ae9057 0x214e04580870955))))) (q (q (q (q (w 0xfc242ac4b10ae1 0x1a9a1f8c089010e 0x20fc28e86a30a52 0x22c04485270aca) (w 0xfc4409831290af 0xfc6044808705a2 0x14a42b2851d0d4d 0x204e04580890a4e)) (q (w 0x101a42cc46f0b26 0x1fd41bf84df0682 0x8ac2ba485b8962 0xd340098015064e) (w 0x1674293885a90bb 0x1a6c1bf88590d5e 0x2166351845f0d3e 0x214442dc53b0b39))) (q (q (w 0x1a7c34d837f10b2 0x12ac234485188be 0x13402887f510a2 0x1fd61bf808b010e) (w 0x1fb416882e7087d 0x27c156443f8b42 0x19c32880e70142 0x214616885948fdb)) (q (w 0x167242cc33707d5 0xde400b485f8a8a 0x38c11082230fa6 0x21862ba87d3881e) (w 0x1341108225021d 0x19443c0486380ce 0x21962ba87818c42 0x19c02680a3021d)))) (q (q (q (w 0x219e1bf85a08147 0xaf418580f30fd9 0x22404382d30d1e 0x219a079c2d10d1a) (w 0x1d1c0e147ed85a2 0xab4155810d02e2 0x1abc169868f057a 0x188432882d10fda)) (q (w 0x15cc3fa8069009e 0x10fc1a087f8821b 0x1684176868d09be 0x1a8c422859d0a4e) (w 0x10fe1bf885b0b3a 0x19443f6c74710c1 0xdfc07180670c42 0x17dc1a148458fea))) (q (q (w 0x171c26b8613062e 0x16540f38065011a 0x211408c847508e6 0x193c03d84df09c2) (w 0xdfc2038433069e 0x1a7c06e86a30aee 0x1abc22c869708ae 0xf9208cc7f5087e)) (q (w 0x2142b5849b06c6 0x1fb435343178116 0x19c31086510a52 0x1fd421f86af06fe) (w 0x112418b811886c7 0xdfc20384330d2e 0x15dc3fa845708b2 0x38c351836301ba)))))) (q (q (q (q (q (w 0x13b412e85748233 0x10cc08c82f709ea 0x115c2bb837f080e 0x37407187f508b2) (w 0xbdc1a488648233 0xd8e40987b4862f 0xc5c24dc6a30d5e 0x10fc07181190682)) (q (w 0xd0421f849a8233 0x13942738840862f 0xd243c085750937 0xdfc08c840f062e) (w 0x14440b781c08233 0x111c1be851d0a6a 0x126c2ba874f0146 0x194403580510692))) (q (q (w 0xdfc034804f0c42 0x5bc42543178fea 0x15d4287851106f2 0x1a8c1a0836286f3) (w 0xd8e21f83170d5e 0x1a8c35788130b29 0xd8c203840f01e6 0x126e21f86af06fe)) (q (w 0x1a3c27e880505ed 0x63410787e709e2 0x95c129852703d2 0x1ec03580510b2a) (w 0x1ff212bc4dd0c9e 0x3cc24d825704d6 0xd8c203840f019a 0x22404381190d1a)))) (q (q (q (w 0x1a7c21f86af06fe 0x1d9a079c7f508ae 0x1a1408cc0b30302 0x1dbc2be86890526) (w 0xc9422342578d1a 0x116412b869685ef 0x95e3fa80f30d56 0xbde43182f70f01)) (q (w 0x3cc355877904ad 0x151439f86ae84af 0xd34028837d0a4e 0x107c328806b064a) (w 0x217c17e831086c7 0x1a3c1b183790b06 0xc941be834d0e9e 0x1884328806b00a2))) (q (q (w 0x21c0348067009e 0x1a3412b841f0112 0x3cc355857505ee 0x1f0a027c37f0fea) (w 0x1a9c35782f78a52 0xd8c28e874886c7 0x1d3c43383490d46 0x111c05182a70552)) (q (w 0x18843288575009e 0x13e1a087f506fe 0x13c19383170699 0x95c20f865100d6) (w 0x135a027c0f30d56 0x12bc051c801011a 0x81c1378252854f 0x1d940ba88110d12))))) (q (q (q (q (w 0x38c04d868d021a 0x1a5c31086510e8e 0x1a4c211868508b2 0x12bc0668257083e) (w 0x1aac027840f0ae6 0xa9c1bf87f501e6 0x43607986ab04ae 0x1f4c35384b90145)) (q (w 0x103c03380a10c42 0x15d4328837f009e 0x1aac12b8423021a 0x13b2051c7f501e6) (w 0x97405186a309e6 0x103c08685750142 0x1aac12b8423009e 0xdfc033865101e6))) (q (q (w 0x2861108574809f 0x28e31086511011 0x9a2079c59d0d5d 0x824118410d85e6) (w 0x9401483fa84af 0x9409487b884bb 0xaa630a85c2854f 0xbce25884b30e51)) (q (w 0x107c18bc85d081d 0x15e416182fb028a 0x12342a987b90b42 0x19a431a80790b0a) (w 0x8b42a185410e26 0x514207434d8a76 0xc841bcc5a106c7 0xfec0368413091a)))) (q (q (q (w 0xc8633e807907ee 0xc8421fc4150af1 0xd342c28553054e 0xa9e2a185410a76) (w 0x1fa415987eb0d6d 0x145429d853705e6 0x16142a9857b04d6 0xd3624685a08643)) (q (w 0x198436d807905f6 0x1e417a834c8937 0xdc086865c869b 0xd3624d834d006a) (w 0x136224dc2bd0b11 0x154c2bc8801011a 0x136628a86a70966 0x1a8c3b7859b0d11))) (q (q (w 0x161428a84d9107e 0x159226cc04f103a 0x1ee402d85850726 0xb2c17f80790c36) (w 0xfda17fc2ef0592 0x81c36d44e7882a 0x123417f45c38412 0x13642ce859f0916)) (q (w 0x15dc19082a685ff 0x824103834c854f 0x108c1534321840a 0xc842c285530af2) (w 0x136417f85410a86 0x19741368830854f 0x16843e882f100f2 0x15042a183210566)))))))) (q (q (q (q (q (q (q (w 0x20b4334434d89b2 0x199433687990b8f 0xd3424680790c36 0xbfc2a1854109b2) (w 0xdf21a6c2a70892 0x111c20785f7864a 0x1f6c03c8143028a 0xd34244845b0b42)) (q (w 0x150429b84d9054e 0x1e8a153c2ff0a86 0xa41fc42ff883e 0x1b6e3f2834d804a) (w 0x1e433285c70cd9 0x122c24686db05de 0x154c2ce859f0912 0x162422484d90af2))) (q (q (w 0x154e17f82a70b0e 0x171e33687610cd1 0xbcc19086db80f2 0x167a3a3c48d0916) (w 0x1d3e2a1874985de 0x1d6419082f10db5 0xbcc3a787470b42 0x7dc12d81a68643)) (q (w 0x13a427784c5006e 0x13cc2cf83ff0af6 0x1364190853b10b6 0xbfc15385870a3a) (w 0x171a12dc553082a 0x122c3ac42a785e6 0x154e01b87ac8643 0x167c24683ff09de)))) (q (q (q (w 0x14ec42d876b09e6 0xc5a2e3c32109b2 0x150c03c82fb028a 0x16842ce87db05ea) (w 0x1364116825b0912 0x96e2e3832105fe 0x111c207845b0bed 0x1e40a18145088a)) (q (w 0x16741d087db0a86 0xc8426c84890b42 0xc8426c87c085eb 0xc8426c878b05de) (w 0x92c10282a685f7 0x4ac30d800d030e 0x1f9428e85250f72 0x196416385890b0e))) (q (q (w 0x96c17a82fb0c36 0x1fa212dc4d90b8e 0xe541e842a78962 0xbac06c826285eb) (w 0x91409480c685f7 0x11843ef41298492 0x119c232805a862f 0x13660d182688743)) (q (w 0x171e10782d3053d 0x47e09c811f02b9 0x164a2fbc1bf0555 0x1d0403246db88de) (w 0x5a41554741878a 0x59c0c5416982d6 0x1d1e15e85868317 0xaaa2fac6130be9))))) (q (q (q (q (w 0x16b400147678f7e 0x1e060ac83108b5b 0xc4a3c5c4230af9 0x15ac26947a3827e) (w 0x12c30485be8f5b 0x1ed623a85968b7f 0x7a412847bf85b6 0x11fc2d041e983d6)) (q (w 0x1f0e0ea81c28f83 0xef2154c2a900c9 0x147c2c343bd8696 0x161c3d285888fa7) (w 0x1f6e1e684a88f4b 0x15a23efc18d04a1 0x159a1d7c561075e 0x161a1d6c3bb075a))) (q (q (w 0xd2c27847e78a3a 0x47e043811e8fdb 0x61a0c4c0270311 0xa419e4187804e) (w 0xcfe014833e867b 0x69a0d4c0370351 0xd407341a7806e 0x1d7601c875c81cf)) (q (w 0xfa0aec08702b9 0x94064403f8066 0x31e01280c68193 0xf42062c0250189) (w 0xcc02043d18116 0x1f2e21187ca8083 0x173217ac08b05e9 0x74c0c547fd851e)))) (q (q (q (w 0xf1604183c48317 0xf21e3c083078d 0x8419d401b8036 0xcee0188342807b) (w 0x3520cfc02f033d 0x7405b40d5805a 0x54e03f8152816f 0x7fa0a8c07f02a1)) (q (w 0xb406941ff8102 0xbee14382fa81a7 0x1e921a1c22309b1 0xbc39d44d9810e) (w 0x1e9600787dc8e77 0xa3eec4b30ec1 0x16f402540038b62 0x16ee2dd804a8b63))) (q (q (w 0x192025c5c10095 0x172c03245bd8b92 0x170630183dc80cb 0x17021eec60507b9) (w 0x185c2e745c18c2a 0x172e30b85f88b93 0x17522e7c6130ba1 0x184c00145d18c26)) (q (w 0x175630685fa8007 0x16f22d8c60d0b61 0x182403245bd8c1a 0x12e2f8804a80cb) (w 0x5a01ac035002d 0xcc00b407180e2 0xde01b80168067 0x5a01cc039002d)))))) (q (q (q (q (q (w 0x1bc00b406d80da 0x17c6328801680df 0x5a2fcc66d002d 0x19d400b45fb8cc2) (w 0x181632a80168c07 0x5a304c659002d 0x19e400b460d8cca 0x185634080168c27)) (q (w 0x5a30bc67d002d 0x197400b46518ce2 0x5e33480168cab 0x1e2005c00b00f1) (w 0x3c03c400d801a 0x1e630d8078801f 0x6e03e802b0035 0x10201fc023007d))) (q (q (w 0x9c0c540418046 0xce01180328317 0x1e22f8c6210be1 0xb843ce40798c42) (w 0x17e631c85f88c37 0x180a2fdc62f0bf5 0x188c30246038c82 0x182631386088c0b)) (q (w 0x184a306c6310c19 0x193430a46138c8a 0x185e32486168c2b 0x1952310c63d0ca1) (w 0x18d400b46518c56 0x195626187a4802f 0x10a42bfc4f70afd 0x91c0ec81868853)))) (q (q (q (w 0xdc27841d98492 0x9412646598072 0x38c131465d804e 0x14003822a8cc3) (w 0x10604280408ccb 0x91c126821d030d 0x19a6039848e849b 0x184c336c4b309a5)) (q (w 0xfbe25c83ee8ce3 0x19d635a884d0d65 0x19e601c80350815 0x6ca0d0c1a109e1) (w 0x1b1233ec27f0076 0xb1412346758cea 0x942061c0c30d03 0x9ec36346b5841e))) (q (q (w 0xe6c39c479d84ea 0x12d425b84930122 0x15c41f38439086e 0xacc12b439b8896) (w 0x1e9624a814b061e 0x17740a881150871 0x124c24a839f0b7a 0x1aec08ac3d30896)) (q (w 0x200632986830d7a 0x1c3a402c0b3103d 0xce41f248098962 0x1fdc41fc4511027) (w 0x2d405682b50e96 0x8d412b84b5096e 0x1772420c2090ae2 0x17560a8836f0baa))))) (q (q (q (q (w 0x147a2eec5d11049 0x21162c285890596 0x15c2425c2930af9 0x9ec420485d8412) (w 0x1a6438e88618302 0x17e2431c6370cd6 0x1a6c007800b001a 0xa2c218857c90cb)) (q (w 0x147c3c4858690cf 0x2114233846510d3 0x20c03f849690d7 0x21be27b857890db) (w 0x1934357886b0e61 0x1a14311886a90e3 0x178c0ff48738d82 0x12cc2b8487583c2))) (q (q (w 0x1aac435872e90ef 0xb542e248798c92 0x146415b887b85ae 0x165c2c9852b0a2e) (w 0x1cdc28b85b890fb 0x21ac394487f89aa 0x21aa440c6410d46 0x220e38286310d26)) (q (w 0x1602442c2d304a5 0x112c1f345818526 0x22260cc83ee910f 0x5f615a817d0461) (w 0x1ce2445c0dd04c5 0x15c20cbc1970326 0x102225ec4bd07b2 0x63c154488d81ba)))) (q (q (q (w 0xf40b183c1029a 0x6d42498495016e 0xc22485cf0bea 0xf6c2c785bb0fee) (w 0x15c426b85150a2e 0xad425984bd09aa 0x8c443882b3056e 0x192c1ef827b046a)) (q (w 0x8240c086ad0cfe 0x135c2db8234831f 0x8240c084b30b6f 0x10542be826b0b9f) (w 0x1b640c7873310e2 0xaa40f081ae831f 0x1c243fb803b0cfa 0x145c28c82b70d8a))) (q (q (w 0x135411884170826 0x19fc325827b0b6e 0x12cc10481810d5a 0x15f413585b6911f) (w 0x223c3998891882a 0x21c410481810966 0x1b640c7846d08e2 0x112421d418f8e3e)) (q (w 0xacc14c858f08db 0x1354118851509fe 0x9ec10484b30302 0x24c19683dc88e3) (w 0x16f42b884d7046a 0x1a6437f84b30302 0xb5429584710cd6 0xf7c2cb859305ae))))))) (q (q (q (q (q (q (w 0x173a1eec27b0412 0xf761ee841304f6 0xc6c15b85c10fed 0x8d404985170a32) (w 0x15c426a84d70462 0x18dc34c84b30302 0xf7c13d83dd08de 0x57418843dd8412)) (q (w 0x1ba40e2807305d2 0x58c0c4819103be 0xc101815f036a 0x163c2dd84670742) (w 0x1924355867b0d52 0x105420b82b3056e 0x82414a85b704ae 0x146428b851509fa))) (q (q (w 0x12cc26b802109aa 0x1aac3cc415f8302 0x71613587970c92 0x71411a809302bd) (w 0x8242b884d70636 0x24e1ee81810966 0x17120afc2030ac9 0x95a0e2c6a10ce6)) (q (w 0x12cc13d84d510fa 0x24c0c741df8302 0x6d60da81628127 0x12f41ed800302f6) (w 0xf7625982090ae2 0x12c40c082091121 0x10543b5447190f2 0x11c623888791102)))) (q (q (q (w 0x18e434d886b0e35 0x12c30545bd88de 0x200c26d451b8a36 0x8d405383f90656) (w 0x20942e880d48b83 0xc440a587ab01de 0x2a40d781fd005e 0x220c439803b0cfa)) (q (w 0x170420b841310da 0x9ec11882b3046a 0xe2c2dc45c18302 0x166c3dd84d70e6e) (w 0x11b22e8c1810962 0xb542e0436986d2 0x165c42682d105ae 0x24c23885bd0412))) (q (q (w 0xf6c0014093831e 0x1a243138798831f 0x10542e740938126 0x21ac391446d84d6) (w 0x18f420a857d08da 0x784154446d8d3e 0x16ec3fb867d07ba 0x104c28b86bd0e02)) (q (w 0x135423b8479082e 0x1c8c25981df0b6e 0x95c15b82b510d6 0x824236872504f6) (w 0x1a7c38b86d10302 0x19bc31d869d0c7a 0x1c3a049c0930e4e 0x112c40d43dd89e6))))) (q (q (q (q (w 0x108c425446d87a6 0x1d2a23cc6bb08e3 0xf722dec3d507ae 0x6043d243dd8a52) (w 0x2114224859705a2 0x1ae413c83dd0e22 0x1dfc144857d0846 0x213434b86350dbe)) (q (w 0xa4c33a43dd8b26 0x17062be87f10ef2 0x170421187f11001 0x173e1e987f08b83) (w 0x112c2e0460b8896 0xb5c14a83dd07a6 0x4521eec59705aa 0x1c4c33d86a90c16))) (q (q (w 0x165c16a82d707ba 0x170613c880487bb 0xa242be84230d76 0xf74385871d0dc2) (w 0x11e21eec209109a 0x1c7423782090b82 0xf761ee846f0e16 0x135223cc2890f15)) (q (w 0x112428a84390ad6 0xa6438888450b0e 0x60412b81df0566 0x18cc31a869704f6) (w 0x162a0efc6670d2a 0x165a1b4c50f06d2 0x17520efc70b03be 0x18c2818383016a)))) (q (q (q (w 0xf941f384950002 0x182c08a8571086e 0x164c10483d30896 0x165c16a82d710da) (w 0x15ac1f084d68003 0x218c08ac23500c7 0x9ec2bb82090302 0x60ef80010707)) (q (w 0x9ec0bec20902f9 0x114c22885b883bf 0x11bc1c1870a8a07 0x604983dd0002) (w 0x1fc41c1c4710d89 0xf7638a844b07a6 0xf4c1ee88610e65 0x19fc35687150e3e))) (q (q (w 0x604980010c96 0x9e42be84230d79 0x11c435e43dd84d6 0xf7410482350166) (w 0x24c000870d0302 0x15de29a84e887bb 0x1fdc226c44d1025 0x12dc05a80ad0e96)) (q (w 0x15c40ef8235096a 0x18ec33782090302 0x1c9413d83d30d3a 0x4386871707ba) (w 0xa6c1cd40018126 0x10e42cb810105aa 0x1b3c22583d308de 0x1b4431286570d0e)))))) (q (q (q (q (q (w 0x24c00086d90d9a 0x29c13582328003 0xacc20a84e70afa 0x24e10484590b12) (w 0x211422d845d10d1 0x18d434b87d88537 0xf7611e87108737 0x24e00080930735)) (q (w 0x175628a832b09b5 0x162431dc2b30b55 0x1f6234dc4590ceb 0x97434d827b0d56) (w 0x14b443f469b88b2 0x1a6c1cd46a18966 0xf0c01d835a8737 0x3c00580368d37))) (q (q (w 0x4049839a8d7b 0xadc05a82328127 0x2cc42c439b8412 0x4ce09982528e03) (w 0x2cc3c5c4710c45 0xb2402782330ea2 0x8ce2c385850566 0x1aca3cbc45d0fad)) (q (w 0x188a3d2c2930512 0x75c3a8862b08f2 0x2cc2c487a5061a 0x82412b82350566) (w 0xb441f882090466 0x8ce0c085950e7e 0x188a1f8c41f10dd 0x8243ec8471106e)))) (q (q (q (w 0x8ce119818110ae 0xb24027878b0ea1 0x18c2400c5870b0a 0x204e315862310ce) (w 0xbcc38284f70efd 0x12cc409851f0dce 0x1e5c26d84d5066e 0x1f2c34244f78a2a)) (q (w 0x60427b47978d1a 0x9e413688010f2e 0xe7c24942338466 0x7a42ee80d2873f) (w 0xcbc1f244f784a6 0x2b41f3432f87aa 0x45442045dd87ae 0xa3cbc2090302))) (q (q (w 0x1fdc281832f0bba 0xcbe15488250e6e 0xfac2de83390fed 0xc742b847cb87ce) (w 0xcdc3e683e4863b 0x2006259872e8f9b 0x204e03e80810365 0x1e5c015802f035d)) (q (w 0x604104877b1026 0x1aac32487d89083 0x68c1a586bc9097 0x1f2621087c890af) (w 0x68c20784870d79 0x9ec425448790ae 0x1f22119c8410466 0x9ec3cb47c981ba))))) (q (q (q (q (w 0x1ab6356867f0c96 0x82423888050d89 0xe0a3cbc6ad0e66 0x1ab4399879704f2) (w 0x24e04980010466 0x8ce1ea83d70b59 0xa6c28a823d0e45 0x1a7c31e81810faa)) (q (w 0xe0e29487228537 0x24e00080930535 0x1d7a14dc2871115 0x8542d746ad896e) (w 0x16be356857109ae 0x1f623afc4f50f5d 0xd5a3cbc6890c4e 0x24c3cb47d5866e))) (q (q (w 0x11cc1cf40018002 0x8de05a82368127 0x16aa0dbc505036d 0x37407c439f84f6) (w 0x1e5e294872a8a0b 0x185a314c7910c51 0x343044791801a 0x2106344800b001e)) (q (w 0x22121e8c38f07a1 0xb5439b484b841e 0x29c40f485785ae 0x2186104881e90b3) (w 0xadc3ff48638166 0x5dc11a47ff8412 0xd041ac869090cf 0x794281873690d3)))) (q (q (q (w 0x796151829f0396 0xfda14fc1810d41 0x66435a450390b2 0xbc0c081ae8d43) (w 0x14ac14f48598056 0x21b601d8356853f 0xe1621c83850879 0x9e43ff817d0b71)) (q (w 0x8ce119857090df 0x1faa218c4310afd 0x17d401e457f84f2 0x12ec0c984e08beb) (w 0x2540f283e690e3 0x94c27b83d7011e 0x7f418541e5841e 0xa1c20e88288617))) (q (q (w 0x1d343fb482982b6 0x8240be839b046a 0x82415b823682fb 0x115c23d84a6846f) (w 0x6bc0f081fe8737 0x117c2c4474d8366 0x43c04f87a690e7 0xb2418b487982ae)) (q (w 0x111243ec8450fa6 0x1f8c22b839b10f2 0xfde22f83f68737 0x21c045837f0959) (w 0x18d422f83fc86ff 0x214a1fec0250052 0xa1c187437f86fe 0x604409485382b6))))))))) (q (q (q (q (q (q (q (q (w 0x120423e86bc90f3 0x2114231887c90ff 0x162422b8638908b 0x1d4c38d4639908a) (w 0x15fc36146398c72 0x1b7a43ec41d0ea7 0x1de437048818ef2 0xfd63ad83f49107)) (q (w 0x176c06a815301d5 0xdfc31c40d58ba6 0x18e62b583f482a7 0x67e0cf81ff0355) (w 0x1ab425b85df0bc6 0x18e622f86390ae2 0xe6e385847b0735 0x18e223dc27b10c1))) (q (q (w 0x29c054822f0ba2 0x82414a839b08f6 0x9ec16a82d305ae 0xda21cdc2b5056e) (w 0x1c3c388851d0982 0x11ec053822f07ea 0x10f421d856b0892 0xacc297852b0746)) (q (w 0x8be2c985270532 0xdac283838d0875 0x5dc0b181970a66 0x15ac1ed83d90b5a) (w 0x21ec2d98611070a 0x8241cd822f10ae 0xad415b82d505ae 0x5de2c982970532)))) (q (q (q (w 0x164c159852b02a5 0x164c2e8853282a7 0x164c14f85b30c22 0xad416a82d7056e) (w 0x1ae442986de832f 0x54e0a98196845f 0x60411a80a707e9 0x10f421d856b0892)) (q (w 0x16b20cbc27b0746 0xf6c1ec80b710ce 0x215c43d85c9070a 0x9ec1048153032e) (w 0x164c14c82b5056e 0xb4c1598177045e 0x21cc33340b785a2 0x2dc13d877a82a7))) (q (q (w 0x16ac10482b302a6 0x1a5205bc27b0002 0x2dc30f807b0f32 0x13541c584d6816f) (w 0x11dc42b887b0d5a 0x16ac159887282a7 0x54c385417784f6 0x8d4054858b08ae)) (q (w 0xadc15a822f0302 0xb4c16882090566 0x18cc333869504f6 0x18d43f187b90b56) (w 0x2dc23581770d2e 0x1c4a05bc00104f6 0x2dc32486ab0f32 0x54e1e98438816f))))) (q (q (q (q (w 0x178c25b84b1033d 0x18c2d785710bbe 0x1dec11a8859015a 0x5de13d82090302) (w 0x16ac16a82d3056a 0xf34256419784f6 0x8be13d863a833f 0x1ba442985c10d85)) (q (w 0x12b40ad8752852f 0xacc3c48461079a 0x65c32486ab052e 0xb441048001016e) (w 0x80c18b40b785a6 0x115c3fa86350622 0xb442c4845f0942 0x145428e83dc832f))) (q (q (w 0x77c0bb81968533 0x1c4a0bbc2d505a6 0x8240bb8411052e 0x1c4a0bbc2d305a2) (w 0x824117841110fa 0x405b81770566 0x1b9c1e98772816f 0x1b943ec88451106)) (q (w 0xb4c10487790c56 0x5de20d876b06fe 0xff4440837f0f31 0x5de0bb841b05a6) (w 0x2da0cbc4250ef1 0x15fa05bc00102ee 0x11dc3dd41778412 0xa5e0ad80fc845f)))) (q (q (q (w 0xa7e006800f0069 0x79e12981e704a9 0xad626184c50c25 0x98215bc28d0b99) (w 0x82c2b84285850a 0x13042bb4369896e 0xe160bd874286d7 0x1a7c006800b0c41)) (q (w 0xf762b682308737 0x1e7c15881f50f85 0x10ee09082b087eb 0x16a23bc3cf06c9) (w 0x91a167c2cd059e 0x60c11e447b8182 0x14be20a834c8a0f 0x1416382bd0455))) (q (q (w 0x36407a422b800e 0x366012802302aa 0x14ce19c83310e89 0x167a2bbc74f00f1) (w 0x1474287457f8a8a 0x16ce21782968b5f 0xfa22c0c4230b01 0x81440f45c98ad6)) (q (w 0x174613c86048b9b 0x141601280230a09 0x180a2efc2051061 0x1c00284f31046) (w 0x2cc2e645e38012 0x173629786350f16 0xe161eb83d50709 0x1732308c8390b09)))))) (q (q (q (q (q (w 0x189a2e6c78b04f2 0x1972310c5cd051e 0x189c3108633858e 0x9cc35045cd8b9a) (w 0x150424680788c43 0x18e62cf85a10a86 0x150c2a082f100f1 0x15da31dc5a10b3a)) (q (w 0x15de31d848b091a 0x117c2fc846f0c79 0x1c00283fb08b2 0x18ee01480250012) (w 0x135232ec7eb0c09 0x14f427546a18302 0x9440cc86410e87 0xb8c3158079034e))) (q (q (w 0x55400085fb0442 0xc3418a82d102b6 0x164431982050ae6 0x5560048007000a) (w 0x190427585570b0d 0x17ec110862b0332 0x142c885730002 0x1d160c68009000e)) (q (w 0x1d140ad841d01f9 0x188c0aa81fd0356 0x8c411a82b30166 0x81401280230302) (w 0x1400486330c12 0xacc2c340fd800e 0x15640c0823102ab 0x14f43f64745840a)))) (q (q (q (w 0x1e412881990c82 0x884171862b034e 0x15cc0ad80010bf6 0x4f41688591040a) (w 0x3f43a2830d062a 0x1400486330c12 0x201430240fd800e 0x182410280fd0e8b)) (q (w 0x1c00280090c66 0x3f4159883081fb 0x243198609040a 0x182413d8007000a) (w 0x142e686170c66 0x8f207ec009000e 0x9ec2ef423d8302 0x18cc30485cd0c2e))) (q (q (w 0x55400380050012 0xb9c17686648b9b 0x155c3d180788bbf 0x167c2d085430a82) (w 0x3f432685cd0bbe 0x177c31c40fd8c66 0x431745cd8c66 0x18e618782bd0bbf)) (q (w 0x165c24a82d10296 0x112431d845f0c7a 0x1934014802507f6 0x18cc07e80170b9a) (w 0x3f60038009000a 0x161c3a3823b0bbd 0x5e426a45cd8b22 0x125409787370b5a))))) (q (q (q (q (w 0x14ac2b884bd07b6 0x145428e86450966 0x164c31e81eb0b9a 0x18ec22f85f90b2e) (w 0x187c30c801908b2 0x1c00280fd040a 0x12621edc4490012 0x17fc30283c5029e)) (q (w 0x189c3e585ad051a 0x14350817902fe 0x186400480070032 0x135440383e10c3e) (w 0xf541eb87e90ce2 0x81432284b30ae2 0x2400380050126 0xf4c2fc84570c7a))) (q (q (w 0x147432284b30ae2 0x1c00282050a2a 0x19720bcc4490012 0x8ec1158609050e) (w 0x8140bc85870566 0x3f413583db0c6a 0x3f60048007000a 0x5e62b884cd07c9)) (q (w 0x1912115c5350ebd 0x182428a851d047a 0x1c00287bd0b0a 0x193207ec0fd0012) (w 0xfea07ec0fd0aee 0x7a42ca423b88b2 0x153c03c42d985b2 0x56c21680f687b7)))) (q (q (q (w 0xf9a1f0c0250046 0x112422b85f907a6 0x11660048007000a 0x204216bc2d70f69) (w 0x133607e8025004e 0x16822e6c2bd0555 0x15d22ffc2f1090a 0x8ec2fc463b895e)) (q (w 0x188c2d986488cbb 0x8c135826f04e2 0x8c14b45b3804a 0x10941fe4297804a) (w 0x240038005002e 0x19961498296884b 0x2426686090e8a 0x16cc2128007000a))) (q (q (w 0x1400484cd0c12 0x18bc107841b000e 0x133431585770bbe 0x14be2978016884b) (w 0x14426846f0cb9 0xa40128009000e 0x1ab411945b38c9a 0x4dc0f480cf0e6e)) (q (w 0x1e84129825102c2 0x6411a884d0b2a 0xb4c107861f0c32 0x182432680b304ee) (w 0x2400380050c2e 0x10441fe41e9899a 0x7a400b85b30c7a 0x7a60048007000a))))))) (q (q (q (q (q (q (w 0x1c00b842707f9 0x4119c0050012 0x1e840f24277899a 0x186400c82d70b2a) (w 0x136a0f2c2d30c3e 0x5f419b87cd071a 0x15c41f084b50c62 0x94403180cd0322)) (q (w 0x640c0823504a6 0xb4c107861f0c32 0x9c413b81e50c7a 0x193430b84cd0c12) (w 0x1c00481e90c46 0x15dc3178425000a 0x16c42f5417d8c56 0x3fc15641e58572))) (q (q (w 0x11bc2cb843905a2 0xa4012823a81ff 0xf4c22487f083d3 0x1400480070bf2) (w 0x1074311423b8c6a 0x33c054809884ef 0x15c41b484b50e96 0x26610386190032)) (q (w 0xb6c12981370b2d 0x9440f18736826f 0x58c31e80930b72 0x117c0e8838b0322) (w 0x1a8426b874b0892 0x17e42b583d904ba 0x5c08181e90132 0x6400280b30152)))) (q (q (q (w 0x187c30c8009000e 0x8c408e81370bae 0x9c41038181046a 0x164c1d1843c8133) (w 0x18f415485f908de 0x5c11981e703d2 0x1d2c04880ad011e 0x1a842b584b7096a)) (q (w 0x4dc04c86231006 0x187c30c8019046a 0x240c08271040e 0x13c2047c005000e) (w 0x143c22b837b0762 0x15428e85350b16 0x2cc01e40558012 0x6e2f985b50036))) (q (q (w 0x126424b846f08a9 0x19f419b835302a2 0x4dc02a863d0036 0x12bc25a86410c26) (w 0x20bc2cd8507031a 0x7440d981ab0d42 0x47415c8049039a 0x9c410382350462)) (q (w 0x1400380090302 0x23c30385e90bb2 0xaa200dc295057a 0x6c326403d8a56) (w 0x6e0be862b0aee 0x189c024c2bb0495 0x3f401280270036 0x10bc332401b82fa))))) (q (q (q (q (w 0x18d4380863080ab 0x18243c58415083e 0x1400480270ffa 0xaf42c48449000e) (w 0x81c4028634811f 0x11c430283f904de 0x18ac0148025011e 0x192401387fd0c12)) (q (w 0x1400380090036 0x52c253401b82fa 0x15341ed408f81d6 0x2a63d385f88133) (w 0x40e19b85c90fd1 0x6a20a5c39d078d 0x7dc0d4416383f2 0xa1c06e879a82fb))) (q (q (w 0x4bc09885968353 0x4c62168296825f 0x18220d9c2490c4d 0x1c00284cd04f6) (w 0x37431141e38012 0x6c07e826304f2 0x2413586330c12 0x20fbc007000a)) (q (w 0x182413c862300aa 0x14004826b0c66 0xb843178591000e 0x7dc0f186490036) (w 0x78e1dd807880ab 0x167c003809902c5 0xbb413080d90133 0x174400d826b01fa)))) (q (q (q (w 0x18cc30480550c9a 0x1c002800904d6 0x58e17085de80ab 0xf2c2af41f78036) (w 0x3f431d84d48467 0x7f42b142498302 0x6341aa81ab077e 0x14d41b584eb0682)) (q (w 0x12bc25986410c26 0x20bc26b87830a2a 0x6040048007000a 0x188c20b850484bb) (w 0x13ac0c681af0076 0x18c400d85350982 0x429c823284df 0xbac176862f00f2))) (q (q (w 0xa5600d82e105d2 0xa5e3d98351035d 0x180c14a8261031a 0x5c00d80fd04de) (w 0x240038631066e 0x14a42ca4295800a 0xb44176864d0553 0x3f414b818d04c2)) (q (w 0x8cc00042978036 0xbb431780790a7a 0x6c17082e905d6 0x4ec03c4233845a) (w 0x6ac0fe83af0626 0x98c130818d034a 0x191414b86410466 0x6c07e8515052a)))))) (q (q (q (q (q (w 0x4ee0c0822d0c62 0x1904259826f0c25 0x5c09d876309aa 0x140c0825d066e) (w 0x18c402a8009000e 0x3f401280270366 0x207c2b687648277 0xcdc2f142338302)) (q (w 0x1400486330c12 0x1c002852f000e 0x4ee09d86310012 0x7a4088861b0bbd) (w 0x98c07284010b42 0x18cc00d80fd00a6 0x9761a68411000a 0x165c23781e90bf1))) (q (q (w 0x97416882ed0c9a 0x6c1a684110c7a 0x7a60048007000a 0xfa431e80b304ed) (w 0x7da12ec3d308de 0x9742fc844508ae 0x165c23584cd0c12 0xbac176810f0c9a)) (q (w 0x6c02982d105c2 0xcdc0048007000a 0x16e212ec6310c6a 0x46c3b280d50306) (w 0xe342b583d7025e 0x40c1f583e901d6 0x93c30f80190166 0x35619b80550036)))) (q (q (q (w 0x3f401280270366 0x3ac3e0864c81d7 0x37430284330922 0x3f412e8263019a) (w 0x1c002813b0036 0x18c40f486350012 0x46e17687c081d7 0x98c13080e50131)) (q (w 0x26600d80fd05da 0x114c2b583850ec9 0x40c1f583e9071a 0x1426686090166) (w 0x186400480070032 0x2a200cc3370c3e 0x3541f480cd07a6 0x2400380050166))) (q (q (w 0x640d9863d066e 0x141430280990c9a 0x3f4012802701d6 0x2400380050036) (w 0x6631881e90c6a 0x6c07e81f71115 0x7e40f14027899a 0xbb43e882610b3e)) (q (w 0x9a054c01b01fa 0x6c06c80a90262 0x7bc18940278032 0x11f41b08079093e) (w 0x8c1318261080a 0x205400d80fd0052 0x115c11d402388d6 0x1e41e484a508be))))) (q (q (q (q (w 0x1334304801b05d2 0xa600380050012 0x18d40598459011d 0xa413180cd07ee) (w 0x6c07e80250046 0x1334304801900aa 0x2400280070c0a 0x18ba00cc0190832)) (q (w 0xc3c15982bd0b56 0x6c00c82eb02ae 0x1400484cd0c12 0x6602a8027000e) (w 0x3f417580e504c5 0x133431c40238036 0x58c029815d0132 0x6c01380190046))) (q (q (w 0x6604c864d099a 0x8e124851502a9 0x1d1a012c4c10455 0x17ec26a80278a2a) (w 0x8c11882570ada 0x2400380550302 0xa043134005800a 0x1600d8019000a)) (q (w 0x8d2003c0b30465 0x17ea004c17b0416 0x81c1048651021a 0x1401b8035040a) (w 0x6e00288448033 0x92a011c21b05f9 0x15142784029830e 0x48408840378982)))) (q (q (q (w 0x156093815c80a7 0x12cc12582050ae1 0x1ee4309812b030e 0x5c1e985870a3a) (w 0x1f642fc82c70742 0xb1c2c480050be2 0x23e292858680f3 0x162203cc2c700f2)) (q (w 0x161204cc2c7024e 0x17c43cc40a988be 0x105433c40d5800a 0xe420740d9800a) (w 0xaba075c005006a 0x147a07ec12d0242 0x1402d410d800a 0x4c6002875080b7))) (q (q (w 0x1e2209dc0050fb1 0x143cc4155800a 0x6ce00287b882c7 0x1f920f1c0050fc1) (w 0x1409441e9800a 0x7be00283168253 0x13620fbc0050741 0x1432c422b800a)) (q (w 0xe600280388467 0xd2038c00500e1 0x140364035800a 0x1be002806e80db) (w 0x1af211dc005090d 0x144354249800a 0x9be00287d284bb 0x21fa13bc005053d)))))))) (q (q (q (q (q (q (q (w 0x141674295800a 0xaf42d5868e800b 0x2c30242978566 0xa7e342800d001e) (w 0x12b215cc4cf07b9 0x3c32842cf879e 0xb6e346800d0016 0x1682187c54f0e91)) (q (w 0xb0c0d9431785e2 0x161a1a6c5890b0a 0x118c0f781b30582 0x7ac3a0434d869a) (w 0x165c0498493026a 0xf9419c833702a6 0x15c21a8c46f0db6 0xf640c74215842a))) (q (q (w 0xe5c096805a831f 0xd5620a83f286a7 0xdae11382290ca1 0x5f6132817d04c5) (w 0xdee26b856d0469 0x21c042828301f5 0x824407868c870b 0xc8c19e438b840e)) (q (w 0x135c0c08820871b 0xe341f98697066e 0x12bc02884f90d26 0xe362bc857d009e) (w 0x164a191c323067d 0x1abc20d869f0fde 0x13c29385370a16 0x22c044883b071a)))) (q (q (q (w 0x2343b2433f895e 0x16a41c684af067e 0xe3420a838d0d2e 0x9f414b8588867f) (w 0x1a403380bd1082 0x1a1419f86ab00d6 0x132426385f10176 0x13c1fd83f30196)) (q (w 0xa5e28a85848177 0xcfe02784af0c21 0x1d8a05dc0bb0656 0x161428a851d011a) (w 0xe760278584871b 0x149c353852901e5 0xd0426f839d0a3a 0x132a079c4af080e))) (q (q (w 0xe8626e839d8a3a 0x2ac1d7c3d3110d 0x1abc244817f10ca 0xe8426486a70a52) (w 0xce4034806700d6 0x58425784d30662 0x2ec34b85150ec6 0x32411f858882c3)) (q (w 0x2ec027804d0022 0x1a1407d80f7073a 0xc9c26e808702c2 0x138c26f80f3080a) (w 0x22c04283610682 0x12bc05d80510646 0x1fa2079c04f0b0a 0x12bc0798693052e))))) (q (q (q (q (w 0x3ce05d8697009e 0x3ce079837f0d3d 0x3ce079804f0719 0x12bc26a804f052d) (w 0x3cc35184c1011a 0xd9c272836082c3 0x2ec191808b010a 0x58407986a300a2)) (q (w 0x1a4c19b833e81e7 0x2ee05d869701e6 0x1614079c4570fe9 0x8fe3de868882c3) (w 0x1a5c34981030166 0x107420884190d0a 0x58428a80f306fe 0x12dc05583e881e7))) (q (q (w 0x20f2055c56b096a 0x40e04580890a76 0x3de05380cd01ed 0xa120b0c165030d) (w 0x13e43f941658432 0x149c2b285670a2a 0xa16258808b0112 0x22404388510625)) (q (w 0x1a1410388048647 0xa4c42083278d1a 0xc8c135828f0512 0xa14034806700d6) (w 0xa241498326850b 0x2104279857b04d6 0x1a4033806b0ede 0xf92142c2850d46)))) (q (q (q (w 0x4c06243238f5a 0xd5423887a9067a 0x13402884e7082a 0xbfc1428697009e) (w 0x13602788168027 0x8a062c0cb07f5 0x15d403480670432 0x22418885910176)) (q (w 0x140a011c087058e 0x20cc415868d040e 0x1aac0438085009e 0x19c01188410026) (w 0x21e20b806b00d2 0xe2c103829b0d19 0x434740cb840a 0x164414380dd0f36))) (q (q (w 0x1cda142c02301e6 0x34c0a881e70f56 0x15c435685d30bb6 0x8d405a80ad00c6) (w 0x1a3413887bf0302 0x193c03d861d050a 0x4c35580f30d3e 0x21c065869701d2)) (q (w 0x1a403380231082 0xaf42c6406380d6 0x15b402686a0810f 0x1644000868f057a) (w 0x19c011884101e6 0xfea026c06b00d2 0x29c34b858d0baa 0xaf40268235106e)))))) (q (q (q (q (q (w 0x604031868504fa 0x3cc2c880010d1e 0x1a403380231082 0x13c00986ab00d6) (w 0x63429d87c68027 0x8e05d80130d5e 0x19d434780bb0141 0xa04420827f009e)) (q (w 0x4c35782ed04c2 0x1ac0348067031a 0x210433a868e809b 0x9fc02682190442) (w 0x13c034806700d6 0x13442386aa809b 0x1aba026c0130d5e 0xb7a031c0130a76))) (q (q (w 0x7340e480910542 0x84c33e80ed04a6 0x16b42f7817f019e 0x53c39b80650b72) (w 0x193c03d861d029a 0x3cc34f803b0026 0x344067873880cf 0x1ae327807b0c3a)) (q (w 0xcb4035806701dd 0xd641ab83c10786 0x1aac0c881950076 0x13c4275834109e6) (w 0x1a4c0c680bb00c6 0x9cc079869f0046 0x232011c04d0d1a 0xfcc051804d8eaa)))) (q (q (q (w 0xcdc34486970692 0x6bc1ab81810656 0xec13f8023009e 0x1341f940638682) (w 0xbb42bf404d809e 0x4c35784b30d4e 0x1a2410c804c80cf 0x1fa40c0832b0d2e)) (q (w 0x145403384d509a6 0x4c357853b0aca 0x2aa033c0890116 0x1a5c3f483370d36) (w 0xcf40d7817f009a 0x19c0d3801502d6 0x9fc01d806309e2 0x1a402885650a2a))) (q (q (w 0x8c05d808b0112 0x14ec079869f069e 0x4c35781030d56 0x13606283f28047) (w 0x1eba028c20704a9 0x4c357853b0176 0x1a4c27a80230d26 0x166c11f40238046)) (q (w 0x13c01186a3052e 0xcac02686968047 0x1454026c4d30fd2 0x1a9c259804f0b0a) (w 0x18e00986af103a 0x1a2434680dd0709 0xd04271859b0332 0x1354195808d06c2))))) (q (q (q (q (w 0x1a4c2c2851509a6 0x1a14045808500c6 0x1a9c259804f0046 0x8e00986af103a) (w 0x1a9c259804f0099 0x14ec2b28515103a 0x13d434980890116 0x1a8c00986af0ee2)) (q (w 0x4406440138046 0x13615f858c8047 0x1eea027c2ed04c1 0xa0c132406388e6) (w 0x1ad2033c21901ba 0xa04027406985a6 0x1ae0068248809f 0x8ca03dc0130aa5))) (q (q (w 0x4c005800f001a 0x2c0078602810b 0xad2044c013001a 0x13140d0408b8982) (w 0x28631f81c4811b 0x1982051c5910001 0x146428340ab844a 0x28e11680a28177)) (q (w 0x1aa05bc22d016d 0x3160fc806b8026 0x32e245854b0b39 0x33e009800b04ed) (w 0xdf204fc09f021d 0x83c36340d18722 0xe8c30740d38d92 0x165c2c9843703d6)))) (q (q (q (w 0x3ce28a82a681df 0x962081c0010d91 0xf42087c2d3041e 0x384036414d8752) (w 0x7bc0aa858a829f 0x15842af8203079a 0x80c18a41518026 0x65624e831082d7)) (q (w 0x83c43b41a18b42 0x72629486d4838b 0xd4204fc141013d 0x18220e6c44b07a6) (w 0x70a0f3c229044e 0x17ea00ac01506ee 0x4c006800b001e 0x110c090809e83f3))) (q (q (w 0x27e1da84470f0e 0x84e05f828d0499 0x8fe009800f0f21 0x142c381db0495) (w 0x74411841db8026 0x1cea0c1c1830ec6 0x14a124c3d507ae 0x14e15882ab0286)) (q (w 0x16a086c0130219 0x4c3ae405b8026 0xfe009803e84a7 0x4ea098c0130261) (w 0x4c0aa413b8026 0x58e009816282ab 0x78a0d9c0130365 0x4c0f441e38026))))))) (q (q (q (q (q (w 0x966009865483d3 0x7da0f7c01303dd 0x4c00741f78026 0x2e009800a801f) (w 0x8ea006c0130019 0x4c12e423b8026 0x9be009826e84bb 0x1213bc0130529)) (q (w 0x4c00d40058026 0x9f6009834c8037 0x16a009c01306a5 0x12142c2c30582) (w 0x119400242958a46 0x7a414a85870b0a 0x4241ba805a852b 0x6ca084c4450886))) (q (q (w 0x91e2c18247017e 0x70a01ec52d0079 0xab40f682270a3a 0x75c02d812101fa) (w 0x115c08841d7872e 0xaac08f81390452 0xa4c02d81d5055e 0x75c188830d024e)) (q (w 0x9fc42141d7872e 0x31c02b818683db 0x130c01a42978252 0x52c1ad429b898a) (w 0x2c01c414b86ae 0x992150c3490696 0x86414082e9019e 0x1852153c2eb00f6)))) (q (q (q (w 0x162a15ac00b001e 0xbac13442c183ee 0xd2401c40e581ca 0xb7e29d87fa8587) (w 0x23a024c21b0091 0x3415a408f859a 0xb361038756856b 0x1cba17fc4b309ad)) (q (w 0xa3423d43278f2e 0xd7c1ae84068657 0xce614082448663 0xcf638884b90e1d) (w 0x32219fc4b909c1 0x32607c80fb0246 0x1f3a07cc1bb02e5 0x72436940fb8432))) (q (q (w 0x6ee0c086c882e7 0x72625784f105e5 0x1d603a807705f9 0xbf6095812d0495) (w 0xbfa1a6c1b90a25 0xb4c36f43518302 0x34e2e180d286a7 0xc44186828d00a9)) (q (w 0xd5e04d803486ab 0x216042808d0465 0x168a046c20f0dd1 0xa4406342338a6e) (w 0x32148c24b048a 0xd4430940f981f2 0x8a42ba43518c12 0xd7611385f686b7))))) (q (q (q (q (w 0xc421afc1810d99 0xd420643618402 0x12e427143678072 0xdde0cc86de86eb) (w 0x70a1bec4a30621 0xdfe3cf82b103ea 0xdaa1b0c2e306c1 0x9a4328436b8442)) (q (w 0x8fe005823e870b 0x1ac21c5c5410ac9 0x1bda1c6c27b04fe 0x98a1c8c6f50a52) (w 0xa041304263854e 0xc7c19d42618432 0x4c4084431f874a 0xcee13d88788213))) (q (q (w 0x124a1cec0010de5 0x142c443a1878a 0xe8e0ad8314800b 0xfac1f280b51019) (w 0xd6e413835a874b 0x15c21d4c011018d 0xb8c1884115822a 0x3c1cd43b5850a)) (q (w 0x1494164858a8737 0x7d60fa82ac877f 0x12a21e0c56f07cd 0xbe42cf43c382b2) (w 0xbb42d342f98a86 0x27e1dc809e878b 0xee617782f1047d 0x1c521e3c26d0dad)))) (q (q (w 0x1c221e4c7110a52 0x1b621e8c7050a52 0xd4c37743d582e6 0xf5e169862086a7) (w 0x1c221ecc3370cd9 0x7621edc715066e 0x1704362435786ae 0x38c0be43dd8db2)) (q (w 0xe5c1c9856882fb 0x1e13c80068727 0x15c21f0c1fb0aa1 0x77400943eb85e6) (w 0x77610d81e68027 0xac0770029 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139653010587707),(1,14647012050793696116740),(2,14765621429),(3,46734143561753),(4,30789882634260),(5,113261375897747),(6,113261375938718),(7,113262785314974),(9,15906611389),(10,932356736383549611),(11,954869784503271508),(12,9408713264989821378611),(13,1925345),(17,954862087989067925),(18,15772475593),(19,1532013),(20,6936791021115424391316),(25,106663500726409),(26,106663500767378),(27,1148547113099509926),(28,109414427410578),(30,117572721930475793989894150),(31,1245321),(32,1638537),(36,102816485245076),(37,15089778950057228369924),(38,129757137559733),(39,1148518522441580710),(40,252231819259592726),(41,66801195160903945496641682),(42,1008927823371681944),(45,13691617436),(49,69825901371471),(50,14942214005766452543494),(51,100617462005913),(52,571989592027619366),(53,113261375971486),(54,106663500832914),(55,106664373272722),(56,113812473921682),(58,1144028117624897718),(60,106664775925906),(61,113262516822174),(66,589329282504779927391449628818),(67,15839494331),(68,1035941175671111782),(69,127008827916394),(70,1116992771199557683),(71,1482925),(73,69825498677327),(76,12148023453),(79,9408915959963302092986),(80,569483248557709473859642834972),(81,123153825620021),(84,15839535317),(85,104465954168979),(91,1143984128568811573),(93,7181082669),(97,959367887847833757),(98,131405465313438),(99,954848893111279762),(100,534854176828936405283429826696),(101,17114685647),(103,113261375897751),(104,1053963822665654466),(105,102266796671027),(106,117111008805010),(108,1121513418224058514),(114,100617260679327),(115,819742003801809042),(117,122058811130002),(119,21103644621071707725002177566252072966),(121,130299040800841),(123,7969714099904672096277),(124,559611164336586053228418064542),(125,101167352160404),(126,995399983804268701),(127,465521978620982868001753358418),(129,1144037463138140212),(132,1058467972921122988),(134,15906726044),(135,571989591960371222),(138,3615944675205281366052),(140,46732935602201),(141,17114603703),(143,123156108107928),(148,64079857656643871470452882),(151,8523096095),(152,14832853164),(153,2287648496959042609179),(155,571987942693027871),(157,219),(165,12396644404883387613192),(166,123159329726664),(167,106663500832919),(168,130857723298017),(169,423388948615307290),(170,1671357),(174,1008894837821505688),(175,130857723101357),(176,11544092837),(177,213),(178,1121500773102297254),(180,855787295844130979),(181,103366442459296),(185,8634112153374935605300),(187,382838957635182617),(188,490942942623186994),(190,8486331036855090561171),(193,463901551501918253),(195,11544076450),(196,12080947362),(197,12080996517),(199,14647124667723489001476),(202,8302039257394988941488),(203,136904298897591),(207,1013430876934611104),(208,9408852909016816779440),(211,100067236438178),(212,12550856857),(217,1941660),(218,32342381502269645851492387),(219,90069069184355891866329122),(221,102266661453861),(226,58829375496247),(228,1071985367463542883),(230,4685909893919564496902),(231,16711590041),(235,9187546023327830606011),(236,828761849185190036),(237,918833841732690068),(238,106665178718260),(239,66524413337645),(241,130307229196460),(242,22971841336687916407193604),(244,1745084),(246,544975689636675609),(247,15101305004),(250,6936818042713390014618),(251,14832804012),(252,927843789497942074),(255,167129056133164),(265,846776247291977881),(266,53881573171235),(277,1540257),(279,69825901322319),(281,140203504943294),(283,382838407476576285),(285,69823546580903520151781526),(286,7248633909),(287,1117005968963780728),(291,8744752087623194263705),(292,2089298664070889265111775794298884),(294,846777897163522196),(297,131404995747998),(299,270248416993779748),(300,127558852788419),(301,2089209),(302,1925333),(304,104465887043750),(305,7600887321317233541270),(311,15772123292),(315,1013432523383169186),(318,1843387),(322,13691756731),(328,616558219569349973360910762130),(330,1745077),(331,524942193923226593986438406290),(332,130306355658788),(333,127008827957394),(335,927837191354384408),(336,1040440927007817886),(338,8191345281054270775475),(339,113262516953269),(340,69826169856062),(346,1144027566728003710),(347,102816485245081),(348,490946789235949621),(352,129756667805868),(353,127006948999314),(358,463904850238169141),(359,1013430876934578336),(363,69825498406943),(364,571987942693027887),(365,927841590474686518),(366,193137688850243785514731831302),(367,17114652855),(377,15705358435),(378,1067476271016558792),(379,69826169856070),(380,17114259631),(381,100617260621977),(382,995395035397914781),(383,7181205540),(389,855787295642746929),(391,17114652847),(395,17114579103),(398,45084607799346),(399,1468225710895726663),(400,2089167),(401,59379802611780),(403,9150639029325103300719),(405,959370086871089305),(407,1081701851094536381957766235719026983231864836),(408,128108004450501),(412,846777347407757476),(413,8120606737),(414,1053968770869780564),(415,60480321019942),(417,1040435979809480854),(422,8707921672961711890605),(424,8633950023790699364420),(425,7822257256847622438975),(426,67708000215087108846911646),(427,7158165462448491217047),(429,128658297020563),(430,1058450378654703779),(431,116560312827941),(432,103366643802272),(433,122059079803039),(435,999917877552496786),(436,5503361059),(437,106665178718262),(442,58830784872486),(443,954863183473573927),(444,140202632331423),(445,306275564543836180),(446,8302030243598664433840),(447,579412764798977389192006615194),(449,8634085102639039438944),(450,480378165786947818395911995446),(453,1148547661311893680),(454,98966248038457),(456,8634112156673470488634),(457,127558181560496),(461,1008919577906888800),(462,1144037463138140256),(463,66524480495669),(464,101553347939368098071150664),(465,1013413282600845465),(466,15287846144530282596244116079808397316),(468,954852741670437013),(470,127558315794608),(471,53332421550100),(474,918837140133372064),(476,1148554258247311480),(478,8781690632659420176586),(479,1802413),(480,50583239548948),(481,1013431976714698909),(482,140203706269879),(483,1116991671687913527),(484,9371999948312939389012),(488,9371999941715869622344),(490,9371999958213174616116),(491,572013781484757017),(492,59380809244745),(493,1144030867007455301),(494,9371756720948719034418),(496,9372022478413690945727),(501,128658296160306),(502,846777347407741088),(503,69826169856038),(504,16711999689),(506,586854307718535750471763902618),(532,1121523315104096440),(536,1121523314298650777),(541,8154307660125851435165),(543,16712007893),(550,50033483989069),(566,53332421550153),(568,2039961),(571,8560302678878136615048),(572,16711606425),(589,1802427),(606,58829979541554),(635,151098332143503642042877495923767377002502),(653,32947139636540034250833924),(665,1724175665335251888982071854546948),(704,16712007833),(717,7248601141),(722,17114579119),(725,32989308715061),(727,130857656139978),(731,65289853013548929068187684),(732,14499483139698522718212),(733,14610163604140780027908),(734,14351949740946371952644),(735,14942204997467551956996),(736,46732801359897),(738,1582216129875072045039775274549252),(739,571990141984759834),(741,3219787),(742,104466155454634),(743,414381199201837081),(750,50583239565331),(758,117111277412505),(762,14647093138680357363778),(765,873800593164091450),(767,17114603679),(773,436899197338689561),(774,900826588974825544),(777,1053948976305422442),(781,12550856858),(788,100063678734341),(808,873798394140835894),(820,9371954918371161129135),(830,544975690307764249),(832,828761849185149076),(848,7248560181),(858,279255616248537126),(877,69826371133531),(922,118760544854169),(923,14462598659850004201478),(926,1008922878186094661),(927,69826370822199),(929,1044962122311262374),(931,1933499),(933,14351864145614343290884),(934,1369125075999293448),(935,2089135),(938,15772475570),(939,463904850238169138),(940,17114579151),(944,53882177364018),(946,53881774612516),(947,71939794188723605458084010),(948,1933493),(950,1121496924677259414),(954,3252551),(955,16712007861),(957,30789882757125),(958,1148544912062988454),(959,16712007863),(960,1013414382380908701),(962,1884165),(963,140202431004822),(966,104465887043734),(967,69825498669118),(969,16712007881),(970,14966317118),(973,102816686727318),(974,100067638714425),(978,136901613240344),(980,16711876789),(984,17114652879),(985,6912786470),(987,140200014946454),(990,1802421),(992,17114603710),(994,127558852821199),(996,127007083389081),(998,50583239729188),(999,101167217918100),(1000,17114579127),(1002,46734143701000),(1003,1802397),(1005,1013431976714674336),(1006,58829979689010),(1007,752135226389880882),(1011,1925308),(1012,59380205264969),(1014,1071983720075485350),(1016,414377900465627161),(1019,14315015698961427202052),(1020,14899789847),(1023,265743167897444377),(1024,136355146301539),(1027,7181344845),(1028,126458065084500),(1029,8781690634857772146851),(1032,99517749035156),(1033,3758391313),(1034,12818833502),(1036,851211119455780900),(1037,50583239802953),(1039,30789882757140),(1042,14610172612439680614406),(1044,123707340300424),(1046,50583642480713),(1047,7248314421),(1050,60480052543543),(1055,53332018872397),(1056,927840490963058740),(1057,328793561674055705),(1060,17114579131),(1061,571989592027619350),(1062,69825297080375),(1063,69826169856094),(1066,6912884786),(1068,3758530567),(1069,17114652894),(1070,53881573171253),(1071,140203505017054),(1073,382838407678042137),(1074,981897980142665818),(1076,900829332249911304),(1078,40136872591385),(1079,118779765947978037017575428),(1080,7382818851),(1082,215507567738919),(1083,7181320242),(1084,3758530577),(1092,69826169856055),(1093,855785096552530073),(1094,122060287697049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2174054,get4 s2174054 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2174054 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2207dc28101f5 0x1314405400984f6 0x57e292815e83cf 0x3e211dc1a50475) (w 0x86c1fa40f9844e 0x84e02b821287e7 0x75a0edc05903b5 0x86c1bf41d78b06)) (q (w 0x5f6112817c86ff 0x1ef205bc591016d 0x84a1fac08f03de 0x75c3a34213858a) (w 0xb1624880a283af 0xf9a0bec01102f9 0x114c1f343f7816a 0x3430643f9816a))) (q (q (w 0x15821fdc00b001e 0xaba17ac56705ea 0x4940ae43fd8882 0xd32092c313061a) (w 0x1ec132431387fa 0x111c0688444869b 0x7d60fa82b081a3 0x222a1fec00103f1)) (q (w 0xd3606e828b069a 0x17120ebc1d70935 0x100632186770d4a 0x4921e4c3c90e1d) (w 0x222092c20105d2 0xb6c15a829f07ae 0x60408a41f983f2 0x48e091831485b7)))) (q (q (q (w 0x13a21e8c3d10e05 0x1632062c4ed018a 0x15d408482a50a42 0x4340dc83128213) (w 0x116c142813108ba 0x3c00680ea821b 0xedc1dd84e881d7 0xa5e14b81d8854b)) (q (w 0xc4e1c483870925 0x3461d8832501a1 0x111a1c3c4891091 0x12242d240d181a2) (w 0x74e0e981c28713 0x3aa084c10d0211 0x3443c340eb8016 0x3ac2d081450286))) (q (q (w 0x8ca068c4890712 0x12241c480eb05e2 0x27c2ce40d181a2 0x27e24480d1070e) (w 0x1672068c2fd0521 0x34309410d8a9e 0x11a20a2c00f0016 0x15cc1944233872e)) (q (w 0xca625f85708523 0x162a1c3c2070ec1 0x1dda063c0c70256 0x26c14b438989e6) (w 0x5943c681a303b2 0x11da04dc219051e 0xff20b2c42b09f2 0xbb43cd876d032e))))) (q (q (q (q (w 0x33c035828904ce 0x65c3b28016832f 0xfec04481810962 0x21043bf84f909e6) (w 0x34035800b0eda 0x3620cbc0cf001e 0xec6007800d0016 0x594247841f06cd)) (q (w 0x3c00580390066 0x3220b2c13b001a 0x1c14f82930846 0x5c1168033019e) (w 0x34007800b0762 0xa5a019c16507f6 0x73c06c81f903ba 0xcc420828f0712))) (q (q (w 0x3c006800b032e 0x64420403384b6 0xbb413340c98ae2 0xe4260808481b3) (w 0x216007800d0016 0x19420b2c36b04d1 0x366135827501b2 0x3c006800b00f1)) (q (w 0x3400584b10192 0x2c06c40c9801e 0x33c007800d00d6 0x5a06cc033047e) (w 0x3241e980d581aa 0x34005809f10ca 0xb840b240c9801e 0x33c03581658ca2)))) (q (q (q (w 0x65e007800d0016 0x97400b84b105b5 0x32415482b483bb 0x8240ee8145016e) (w 0x210413d80c9056a 0x2c007800d00f2 0x65a0fcc033047e 0x32415a81451112)) (q (w 0x2c00681f90bf6 0x1b6c43240c9801e 0x8141038384832f 0x1ac16881dd045b) (w 0x1e4420827b019e 0x8fc005800f001a 0x592064c0c90066 0x33c03580c9059a))) (q (q (w 0x8fc03c884104f6 0x2c0fc85fb0066 0xf92064c00d001e 0x21404441658626) (w 0x352042c5270192 0x13d41fd8351066e 0x1ac29384ef010a 0x1e406480890072)) (q (w 0x216005800f001a 0x58c00b822d0229 0x33c03584b30302 0x3403c884104f6) (w 0xcc11f800b001e 0xce042859505a2 0x8c408e81d103c9 0x65c1cd40cf846a)))))) (q (q (q (q (q (w 0xb44235801b0212 0x51404285950b26 0x32404480330116 0x2dc2ca40338016) (w 0x210404280330bf6 0x3c006800b00f2 0x5c15981e88067 0x643b081810462)) (q (w 0x112441680168033 0x6442087bd052a 0x1df429d83fb0392 0x224035803701b2) (w 0x3c00580390192 0xad404f8865001a 0x59c014400b8066 0x7dc02d80d10256))) (q (q (w 0xe5c10d805303aa 0x3615f85870b12 0x3e02b812b0051 0x16c1f9809d03b5) (w 0x86c008800f04de 0xafc2c38589072e 0x3c09d800c801f 0x754234804c801b)) (q (w 0xac41bf805700b2 0x1ada007c21b057e 0x7ac2cb4017866e 0x14432d40198b26) (w 0x322014c02d005e 0x1d82019c48d0916 0x222a01bc4b3041e 0x9dc20740398506)))) (q (q (q (w 0x14fc29e800a809b 0x1ae1ed83e480a7 0x1e614282e50621 0x1b4038806f0015) (w 0x1be0a3836280db 0x103c20483470865 0x13c4037807a80e3 0xb94005406f8586)) (q (w 0x2162a4800a80f7 0x322044c2a50189 0x1652045c2f105de 0x215204ec53105aa) (w 0x123400540b7840e 0xa14232849a818b 0x3462a387ec8193 0x1b206ac21b0561))) (q (q (w 0x121400540d98452 0x87c03641098906 0x48c126411d843a 0xb1c0d985250ab2) (w 0x31e12180c68247 0x5162c482330b0d 0x1ae20cbc2c70b1d 0x10b42564017802e)) (q (w 0x7bc0cb41c982b6 0xc5410982030366 0x65e0ad828d058e 0x5ae0f782c902d5) (w 0x8ea092c0730249 0x86403380dd05f6 0x15ec183839283ab 0x76e2c2858702aa))))) (q (q (q (q (w 0x1f1427784c5034d 0x77617a80770696 0x1b1c3d285c10dbd 0x7ae1ee871483cb) (w 0x1fc435d87dd0d81 0x1b543ee86ce83f3 0x46435d41f983f2 0x8760fc83d30d9e)) (q (w 0x874385846f0b31 0x1f74386421d83d6 0x79410e87230e2e 0x149c02982e501a6) (w 0xb4420f825b03ba 0x4c22485810622 0x7dc098851d03c6 0x76c0d981270a4a))) (q (q (w 0x7763bb857b0af2 0x1b6201ac0df0069 0x77206fc6fb0412 0x7e41af41dd8efe) (w 0x94c2b341f989aa 0xd6c073840f0756 0xed403c800b075a 0xf8417a40798622)) (q (w 0x39c03c807481cf 0x1dfc3c982930622 0x49c0f180130a46 0x7742bd85250366) (w 0x70a03ac1db0a3a 0x48407e82ad02de 0x39e2cd870e80f3 0x13a203ac25b00e9)))) (q (q (q (w 0x52420180e10536 0x9641c083bd0016 0x1c6c444871881c3 0x3f41e981f881fb) (w 0x39c36640fd85e6 0x69a073c0d301fa 0xffc27784e902da 0x7940f580e701c2)) (q (w 0x80418181d701a6 0x15e43bb84230512 0x112429185150af6 0x14940fb81310a3a) (w 0x155c0d981270242 0x3860ed80750ab6 0x3842cf83030af5 0x1d60ed80750aae))) (q (q (w 0x1f5a052c0a500d9 0x1d60ed81b300ea 0x38636783d30d99 0x1b3c35d81190e15) (w 0x1b841eb871881cf 0x3f638f86bb0de2 0x1b82064c0c903d1 0x1c36e40e781ce)) (q (w 0x52636386df0d66 0x4a20b6c3530e29 0x3ec10c8123018e 0x15c23483be818f) (w 0xf4c35d412980b2 0xf4c37e416f8d72 0xf4c38741a78dfe 0x15bc2e041db8e32))))))) (q (q (q (q (q (q (w 0x63c0c981b483bb 0x15bc2b5851b0b76 0x74405787470dde 0x8c411a83350532) (w 0x15bc2b5859b09ae 0x13cc0ed84f9034e 0x1a5403a818104f2 0x4ec0b1870b0cce)) (q (w 0x38413c877b03ba 0x15bc144817d018e 0x11e40b7807509e6 0x210a057c13b02c6) (w 0x69c238816f04e6 0x2bc1bb86df09f2 0x1d4279813b03b6 0x48c2c340e182c6))) (q (q (w 0xd7c091c28f058e 0x38603a816301c2 0x13cc073800d01f9 0x1d409d816304b6) (w 0x11c407083d3015e 0x1b4c00386be815f 0x554115831481c3 0x1b2a073c5230ab2)) (q (w 0xcdc00b86ff0c16 0x11241f2873d07be 0x31c09d80e70b0a 0xf7c14484f302fa) (w 0x1d427c80af08f2 0x31e2308154802f 0x39c2c38585002e 0x5aa00bc28900ea)))) (q (q (q (w 0x38438140e78942 0x3f6091807481c3 0x2bc07e885501c1 0x48e03a84f309f2) (w 0x81c3a380f30d95 0x3840a4812301a6 0xf7c03a84f909e6 0x5e23880fd002e)) (q (w 0x38606980af10a9 0x13cc07081630e1d 0x1b32070c01700ea 0x32438786df016e) (w 0x2bc03a84f301c2 0x96c0b640b7802e 0x1bbc1bb82730d6a 0x3400b86df0d72))) (q (q (w 0x3605b8295016e 0x2dc00682950e1d 0x11c400b807509e6 0x3417081d6801b) (w 0x2de258885c801b 0x1b34279870f015e 0x3437780fd00ea 0x2172006c163002e)) (q (w 0x46436040178972 0x2be23f859c80eb 0xc54186813d00a9 0x1c841c1872680ab) (w 0xb0c20283428193 0x88c112806e81c3 0x22340a3834d04a6 0x1be21187350696))))) (q (q (q (q (w 0xd32055c0ab01c1 0x2ac0a3806f0ae6 0x108c44687350696 0x35c14d406f8516) (w 0x2fe05f80fa8157 0x44206bc22701b1 0x2e403640118022 0x366071806c8173)) (q (w 0x1b2070c10b00d9 0x2f403640e3820e 0xe610c803880db 0x45205ec11d06ad) (w 0x8d2079c56b0ade 0xae207ec20d015a 0x135c17f851b03a2 0x1a82083c27b105e))) (q (q (w 0x8e4299856d03a2 0x2613d8009046a 0x42e23a812f0929 0x4460bd80f306d1) (w 0xe208ac2870745 0x8641314119854e 0xba4175800a8247 0x52621682ce825f)) (q (w 0x101c06d80ab0111 0x84419440898816 0x11f4240800a8157 0x97c26184f082df) (w 0x167206cc1e701b2 0xf2c1c5417b8212 0x31624580c482fb 0x63e35d80b30e15)))) (q (q (q (w 0x5720c9c30f0189 0xc3418a813d0132 0x26e097809a8133 0x14ca0aec4b70429) (w 0x69e2ee83e507f2 0x2a0dac31b0639 0x21a427841d18bfe 0x1f4041853509ea)) (q (w 0x1f40d8818d0982 0x8643aa41d78102 0x9d413d868b0d0e 0x75e0eb84f30d52) (w 0x9e4345806f0d05 0xcec35441dd84da 0xe3c0aa87e683c7 0x14d428e850f0abe))) (q (q (w 0x204a0ebc1d70982 0x3c434141e584f6 0x9ac163824483cf 0xb1c146824483d3) (w 0x1f403f80f10d06 0x7a60f48811014e 0x1a0c34a80b301e1 0x7742798581087e)) (q (w 0x7a4343807d00fe 0x3c60f4868703c6 0x9cc343809b0d15 0x10a4218868304f2) (w 0x1d0c1a083590d22 0x9ac03e808309da 0x1a0c139868a8107 0x76405e80b90eda)))))) (q (q (q (q (q (w 0x20c26284c30312 0x20403e81ad031a 0x13cc13580f102ea 0x20e07881751026) (w 0x1a6434e83af0d29 0x4ec0cb80a70182 0x9fc345868301f6 0x3c40ba881304ea)) (q (w 0x1a1a04dc0830d52 0x3c40ba809b03ca 0x1a2a041c0830d52 0x9ec13a86870432) (w 0x26c0ee86a88137 0xe2435440bd8106 0x20c05e86870136 0x4c43ee8698817b))) (q (q (w 0xa5404787bd0d2a 0x17c021805d0802 0x8140228061008e 0x21e2041c1d70106) (w 0x20e0418687017a 0x161a027c219009d 0x1a0c3de82c7048e 0x26c13d827f0d0e)) (q (w 0xb1c19c409b84d6 0x29c0f340bd8432 0x1fc122824b0506 0x1a2c10c881302ea) (w 0x20403e81b10332 0x10c02380830142 0x17402f804500c2 0x26c43c8687058e)))) (q (q (q (w 0x16a021c00d0d52 0xaf43f3404581c6 0x176006871c808f 0x1da436b80b70e55) (w 0x97438983d30a3a 0xaf437c813b00ba 0x17628e8587001a 0x1b0c01180db01e9)) (q (w 0xc2400381c10016 0xe3c2b28201060e 0x55416482cb06e2 0x1b5c12e8713057a) (w 0x3428887070ed2 0x1474260850f0082 0x14742c380250a6a 0xdcc02d400780ba))) (q (q (w 0x6fc0dc80e1020a 0xbc01887b28047 0x194c01c865a80bb 0x29c076865280bf) (w 0x9fc13a805e80c3 0x32c045859e80bf 0xbe4062407d8a6e 0x9b412a407f8fa2)) (q (w 0x73c32d8657040e 0x19cc017802d00de 0x9e442c406f80ba 0x1bc32987a90cae) (w 0x10543ea866680df 0x198c015803100de 0xc602e867307e2 0x2c1ca813d0951))))) (q (q (q (q (w 0x161408687b1000a 0x112c337847f0f82 0x19ac02e86730892 0x10840444005813e) (w 0xb7c014406f868e 0x19ec02e867304f6 0xbb402f40298062 0x204202fc0310cf6)) (q (w 0xf4c1f380a70432 0x5d4002809f0cd6 0x195c02f8667035e 0x17e017802b0052) (w 0x29c10780490cbd 0x6bc0ba83e704aa 0xf4c017802b005a 0x195c002809f0cd6))) (q (q (w 0x17c32d82750052 0x1633380310cf6 0xb412582b700c1 0x5d432f82bb0056) (w 0x14412a8657040a 0x1433f802d021e 0xa6015802f035e 0xbc0d781750179)) (q (w 0xa6014865b0056 0xa601488590cad 0xb44026878f0cdd 0x19ac03b834b0346) (w 0x75408c80670072 0x196c329865701ba 0xa413a827f04f6 0xc433d805d0ce6)))) (q (q (q (w 0xd92002c0050cfe 0x12014c3470832 0x1694005400582c6 0xb60ad81488057) (w 0x171c15181cb036d 0x25c04a85e10ae2 0x4dc1d384f700ca 0x2134169884b05b2)) (q (w 0x10c002820f0e7e 0xae190802a805f 0x1be2018c0d10109 0x10ec0a24049811a) (w 0x10c3fb404d857e 0x17e02185b880bb 0x12a030c0430b75 0x10c2df404b8086))) (q (q (w 0x14021882480cb 0x1402187368103 0x216002874a8107 0xcba001c0050005) (w 0x21ba044c0050086 0x142de408d8086 0x10c00281cc812b 0x1402180ee812f)) (q (w 0x27e02182488137 0xf600280430079 0x28602180050749 0x33a053c0430a35) (w 0x10c29940b78086 0x10c16e40c1800a 0x1400440cb800a 0x10c08340098086)))))))) (q (q (q (q (q (q (q (w 0x1402181a6819f 0x10e042805c800b 0x1ba2042c0030101 0x2da071c79d078e) (w 0x14a432140ed8a2e 0x20a077c64b0c7e 0x80c02a40f18b96 0x1560d9858b03ee)) (q (w 0x202078c0f106dd 0x5542c740818eea 0x416095868081eb 0x20a2083c29101ad) (w 0x9ec40f410d8082 0x46623381b2821f 0x16842ce85410115 0x2b405a80428263))) (q (q (w 0x12e02586008087 0x1b02056c1810f99 0x1c6a059c6d50166 0x204bc711012e) (w 0x164442686e5017e 0xd8440a8078816b 0x149405a8391017f 0x1c6423781270026)) (q (w 0x117408c80970a52 0x16440d984630192 0x2fe09380be816b 0x1b9407d87f102e5) (w 0x112405f8391109a 0x76c09580130a4a 0x14a438c846f0e1e 0x32422e8119012e)))) (q (q (q (w 0x4e2c881b308c6 0x14a400980b50d7d 0x117423180c9012e 0x4e2c881b30232) (w 0xbe0348191005d 0x10c25f84bb0e51 0xf941f381b50666 0x1b9a034c56b067a)) (q (w 0x1d8205ac5290eae 0x2d4387871900d2 0x7ba034c59101de 0xf3c16780b582be) (w 0x1b9c16882cc817f 0xa34143831102e6 0x7bc0b581550406 0x4660ad852908c2))) (q (q (w 0x3d428a82f30fd1 0x2fc1e88119033e 0x149c2c8815b083a 0x1a8410986d48233) (w 0x16c2c5851505e6 0xe42093c3bf02aa 0xb1c15e81730146 0x49e09385230b16)) (q (w 0x3240ad841d033d 0xaf40b98391058a 0x1644291858b058e 0x1a8410986d2826f) (w 0x16c2c5851505e6 0x4de1df813702aa 0xf240b9827b0231 0x16440938163032e))))) (q (q (q (q (w 0x4dc294800d064e 0xe4416280c8824f 0x55415e817308c2 0x1209bc591058e) (w 0x25c05d811101e6 0x3bc0b9827b0302 0xc9c2c880c90792 0x11243b48163001a)) (q (w 0x1609380130276 0x1b94168820700d1 0xf44188811902e6 0x80c135828d050e) (w 0x5ac1e480bf038e 0x56c0b1841d03de 0x112409d8137000a 0x162938591024e))) (q (q (w 0x114c06783e30011 0xf6438d40098302 0x3a009c5150a3a 0x13417e812102ce) (w 0x3e15f821b028a 0x2bc2a6854f03a1 0x42c04980ca809b 0x12ac07384a880d3)) (q (w 0x1c7a049c3050606 0x24c23581090b2e 0x542049c1f105a2 0x24e049855d0ab6) (w 0x1ea04bc2ef02f5 0x1124056407b85c6 0xf3c37f80130b16 0x58c38583f50d9e)))) (q (q (q (w 0x4c1e681548027 0x6cc3ca83c28027 0xb440098565016a 0x4e04b871f0126) (w 0x2c1b880150089 0x560de81b90046 0x2d42c583c30365 0x3d42ae837c8047)) (q (w 0x1e02022c3cd02a2 0x8c02281b30ab6 0x12a418485648047 0x55423083cd0a46) (w 0xe7c37840238046 0xfd436782b3057a 0x1c6a049c00d0e3a 0x162c28a851d047a))) (q (q (w 0x24c1fa86cf016a 0x127c2ad8310812f 0x8c0498097008a 0xc9427840138026) (w 0x143c00a82ad01ae 0x6040d584c1031a 0x157c2b281fd09f6 0x563b3835d001a)) (q (w 0x282022c7db01e9 0x71c19b8111100e 0x112422f81ef0e16 0x16ac37840938c6e) (w 0x24c2c582b3057a 0x14d438d83f50d9e 0x3438e827b0026 0x1c72049c3f50d9e)))))) (q (q (q (q (q (w 0x25e367800d04f6 0x95c37840a187ea 0x2842c582b3057a 0x2861fa86cf0302) (w 0x28422f87650e15 0x24c38c84b10302 0x1b82049c3f50d9e 0x1fc441a86bb022a)) (q (w 0x9ec009852701e6 0x1b3c0c0800d0e3a 0x13d438c84b107ea 0x1c2c16482030ad2) (w 0xf3c224845f03de 0x1c2a050c0930dfe 0x1aec0b186f102ee 0x162c0e482b3057a))) (q (q (w 0x24c37f83cf0142 0x2a049c3f50d9e 0x12a40fd81470776 0x55423181590622) (w 0x15542ab85230366 0x1f9a005c0130126 0xd2c06c4013858e 0x4c38d82a90e32)) (q (w 0x86413285950a4e 0x1c7c130812f05a2 0x13e3708281009e 0x1edc16882a90e3d) (w 0x31201cc0dd0072 0x1c7c29383c5024a 0x2c01c83ef067e 0x1b84027818d0502)))) (q (q (q (w 0x7f404c40398e32 0x1c74074827f0356 0xb1c140800b001a 0x61a049c0bd02ea) (w 0x24c35d85ed0252 0x13c0d1818d017a 0xe601c800b0dc2 0x69415080350245)) (q (w 0xa041a583490346 0xd41ba8718806b 0x13c0c680390682 0xd543de40358dc2) (w 0xc2a027c2c70073 0x1aec33e8147027e 0x1b405c817500e2 0x3438e87cf048a))) (q (q (w 0xb1c0a7811d0016 0x50c09c831080e3 0x90433e80a503fa 0x1c2a049c11d02ea) (w 0x24c408806d066e 0x1c414686bb10da 0x1c740a7811d058e 0x1bfc1a08349001a)) (q (w 0x1c2c28a82c080db 0x5d40c2876509aa 0x1c625982c7048a 0xcdc049c1630e15) (w 0xa3435d809990da 0xd2408e834100e2 0x1bfc1a5886500da 0x1c7c019813080db))))) (q (q (q (q (w 0x1b438c834105ee 0xcc04585a280db 0xbdc26f871f0a4e 0xd141a387190972) (w 0xdd2019c34100da 0xd418787190332 0x167a036c0330682 0xe2027c04f03e6)) (q (w 0x80400582c700e6 0x26401740398066 0x1c641a386ff04ea 0xd4006871d0552) (w 0xb44036871f0682 0xcc01c82e30de2 0x1c7c177804e805f 0x3a019c0730016))) (q (q (w 0x312007c49b02c6 0x11ac426871f0066 0x1d641bc80ea8073 0x212a019c71f0066) (w 0x9d401c80330ff2 0x13f400786f1005e 0x3438e80350016 0xae18b802a801f)) (q (w 0xae015874f0189 0x1c6a017c03d0e7d 0xc7a007c00f0026 0x27416b80630102) (w 0x12e42b884df109e 0xac38f40338a52 0x1b3c37882090066 0xce0058717001e)))) (q (q (q (w 0x1bc4007807d0001 0xce00580330e36 0x1b3c25881810ec9 0xce0498033001e) (w 0x1f9c115836100f1 0x4a415e81450936 0xd60b180330016 0x27c1fc81830111)) (q (w 0x66c0ce881508ea 0xe64103827104a2 0xb8403d871f0dc2 0x1c2c01a82d105ce) (w 0x1c5c31b803302c6 0x1c7400786cf0016 0x1f7c0684033801a 0xd626082d100f6))) (q (q (w 0xaac07081bd10c9 0xe61ae80d7055a 0x41c0fb83310865 0x6e4284850d010e) (w 0x50406d82ad055e 0x63427884ed0062 0x101c20780cd00a2 0xe2018c2710982)) (q (w 0xd4018834b0692 0x1b3c005820704e2 0x1c64006871d001e 0x1d52018c2bd0066) (w 0x11ac01886e10442 0x1bc201ac0330e32 0x217c38f80350146 0x1c6400786cf0016))))))) (q (q (q (q (q (q (w 0x30201ac46b0066 0x3f408880bb07f2 0x12cc0c080f309ae 0x1b3c00587170c6e) (w 0x1c6c01cc70b001e 0x25a01ac163006a 0xd601a804f801e 0x8341e0883f0011)) (q (w 0x1c2c0c7810f0ade 0x437881a902c6 0x216c00587170c6e 0x3c36780330e32) (w 0xe2004c00d0e3a 0x1bc4018871b02c6 0x13c00486e1109a 0x1c6442d871f006a))) (q (q (w 0xaf400a40098066 0x219413d86f105ca 0x16bc0a683b30002 0x130429a851d004a) (w 0x1c7400786cf0016 0x1c640048193001a 0x9c37840158066 0x1b3c00580010d42)) (q (w 0x1c640048193001e 0x5438d84b30066 0x3c03b8668801f 0x1c6400580090326) (w 0x83400140098066 0x2e00687328007 0x74a007c00d0df1 0xac005401582ce)))) (q (q (q (w 0xf9c05880c08063 0x3427d403387ca 0xe6006872a806b 0x1b5a027c00d0d85) (w 0x343894051801a 0x1b6006870680c7 0x1cba038c00d0dd1 0x343234073801a)) (q (w 0x1ee006872480ef 0x200203ec00d0771 0x340244081801a 0x22600680e28093) (w 0x1da006c00d064d 0x84060408b8c52 0x10e00e80428127 0x2203cc12d00f1))) (q (q (w 0x116c004409788ae 0x2622e80088133 0x11a2008c4350021 0x15c03c409d886a) (w 0x1e60b1806280af 0x27e104876900a1 0x25402e8181046d 0x1dc28c851710e2)) (q (w 0xe43b4805110ba 0x2c03c8515001a 0x3603984b30056 0xa8a04ac5150ed1) (w 0x8dc02f80830266 0x14ac29680890302 0x1c416980770b32 0x14042cc405f80a2))))) (q (q (q (q (w 0x1c4169809500be 0x17e00585190a2e 0x1b640d87c900d9 0x161c2c2809902a9) (w 0x1b4305804e8107 0x20c036c3d30896 0x25602f807b0a2a 0x61c0b080670751)) (q (w 0x162c095809d00b2 0xb1c05e80fb0106 0x3402f809500a2 0xac03c809f07be) (w 0x20a006c51500e6 0x3403d800b08de 0x1ba006c02b0a2a 0x1d1c007405989ea))) (q (q (w 0x52006c00d0a2a 0x16a00ac0d503ea 0x1cfa004c0090132 0x682018c0310a02) (w 0x7bc101817d00fa 0xbc005405b8b16 0x404159805d00b6 0xc4151829d022e)) (q (w 0x146428b80770a2a 0xb4c3e0800a805f 0x1454041802f05a2 0x124007807100e6) (w 0x1612005c027001a 0x162a013c15508c2 0xba41008027032a 0x34005851502de)))) (q (q (q (w 0xf2c29e80b4804f 0x14c01a402f801a 0x129401185690832 0xf340ab83010612) (w 0x3428a8155008a 0x8e00680c7004e 0x3c01780170071 0xfb4170812f00a2)) (q (w 0x2c01180730622 0x7bc101809707a6 0xfd4028400b801a 0x2c0ad804f0b9e) (w 0x162c0068449012e 0x2a2005c0230a2a 0x3400580630a2a 0x3613e800e8017))) (q (q (w 0xa007c11b0e61 0xf4c22640038416 0x8e25a8042802f 0x12a013c4b30e21) (w 0x113c1fb402f8162 0x135c049803187a6 0x21dc105820d0176 0xd60c083d30966)) (q (w 0x6cc26981130125 0xafc2c340438a2a 0x1260458624808b 0x7400f837b0c49) (w 0x23c004401d8042 0x5fc26a401f8f7a 0x112c23683a08043 0x12cc28c80208097)))))) (q (q (q (q (q (w 0x1c341e486da8043 0x14e2288164809f 0x64117831901e1 0x26c02983e5086e) (w 0x112c23783d30216 0xbf4090801480a7 0xafc10d80450366 0x20642c540158f7a)) (q (w 0x1bea022c51509a2 0x1bb202dc3d3038a 0x17637986ef08da 0x17e1e9844b01fd) (w 0x1f5a033c2e10b99 0x20c29281b30012 0x1b9c42686f68013 0xe62cd803880df))) (q (q (w 0xe40b1806d00c5 0x1ec00480070016 0x14c377400b80a2 0xe627e839d058a) (w 0xc42ee81df0125 0xf4c1b481790646 0x1bec06f87150896 0x40c01cc0390e4e)) (q (w 0x58c03f800b0012 0x4d421e4047808e 0x1e3c05b80cb0ade 0x14b429584ff0a2e) (w 0x6ec25985930d42 0xb14237862d0dee 0x179c3a6406d84f6 0xe72032c0650076)))) (q (q (q (w 0x11c03f824f00da 0x7b2036c00b0012 0x1b14046867d10ea 0x104c20b85170e12) (w 0x1c542db84d50042 0x37c25980350302 0x1b432587310df6 0x11c03f800b04f6)) (q (w 0x2e03f81030012 0x13a036c59b0e41 0x166c396405f80be 0x1b42036c06d00be) (w 0x1f1403686d900be 0x15c04385150ab2 0x5a407280f90022 0xc4410181c302e2))) (q (q (w 0x58c08f818b06c2 0x88403381a90012 0x2c15e82e10c36 0x152005c07f008e) (w 0x46163832b0186 0x1da408283970139 0x46008801f0f7a 0x7e36d83af0791)) (q (w 0x2c10c82810021 0x14743a380388017 0x1b4438680350e46 0xd405940118056) (w 0x7c02783d5000a 0xd438a40058db6 0x1400fc7310db2 0x81c18980b6800b))))) (q (q (q (q (w 0x20241af84d509ae 0x14c00086cd0dbe 0x4400284fd08de 0x2c04487850056) (w 0x166c0c180a68073 0x1cb41038031002e 0xe437586d90e2a 0x4400284fd0f0a)) (q (w 0x1600580890056 0x2ac048836d0109 0x1a40a984370216 0x1e3c22583d3075e) (w 0x11bc2c9852b0032 0xd7c07686a08033 0x1b3436f8027040e 0x9e04480490032))) (q (q (w 0x9e01380530e21 0x1474012874700b9 0xac0058001004e 0x1aa000c0050022) (w 0x7c22583d3004a 0x4401580010e2a 0x60b18009000a 0x1c4031838700a1)) (q (w 0x400580810012 0x60b18001000e 0x14ac01e85fd0095 0xf4c36d883f0216) (w 0x1b9c36f846f0896 0x4c00a40058dc6 0x1c8c01b86f2800f 0x18b400c40118e1a)))) (q (q (q (w 0x1e3c426806f02da 0x16002801108de 0x1bac38a805b0e61 0x1c0098009000a) (w 0x58c015800b0002 0x2dc00185e48003 0xcd419681e103fe 0x1bf426a81ed0cfa)) (q (w 0x12cc01a818109ae 0xd435840038042 0xcd403240058d72 0xc26b86fd0ffe) (w 0x842598181006a 0x52c01783e88007 0xf4c40383370076 0x7400186cd0d96))) (q (q (w 0x182001c38d0042 0x8243ff84bd0bea 0x135c26a86ef0a2e 0x842598181006a) (w 0xcc2248584800f 0x21dc0ae82170086 0x1c36686c907a6 0xd3c2598021003a)) (q (w 0xe3400084910006 0x16002800104fa 0x1b5437b88630d81 0x413e80050e22) (w 0xb40864005871a 0x2e143800782d6 0x112008c15b0d8e 0x1bbc143820902d6))))))))) (q (q (q (q (w 0xd426b84d50dbe 0x12cc0ad80110302 0x1c04440118002 0x140ad801104d6) (w 0x2c37340078002 0x4002815b000e 0x1b22002c00104fa 0xa2003c6cd006e)) (q (w 0xc38783cf09ea 0x1c01a86b91112 0xe01f80010922 0x2e38880750da9) (w 0x4005827d0005 0x212c02080f68007 0x60420e8059046a 0xd437788890e1e))) (q (q (w 0xc0ad8089000e 0xe12780d30002 0x5c0ef80230469 0x6041e9811110ba) (w 0xc38886d50dee 0x14127808901a6 0x1b62001c00104fa 0x1e01a80058056)) (q (w 0x2e38a811b0dbd 0x2c003800f0dcd 0xac38a40078002 0x1341f5400b806a) (w 0x2c388873107a6 0x140008007040e 0x32001c0090006 0x1441e9800110ba)))) (q (w 0xc040800900c6 0xe0b180010036 0x183f50001 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h32 h44 h50 h52 h58 h59 h61 h64 h84 h96 h105 h107 h114 h120 h122 h123 h125 h126 h128 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2174054 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u120 (R u96 Z1198 96) 120),(R u107 Z2203 107),Z3696⟩,⟨(R u7 (R u6 Z318 6) 7),(R u96 Z1402 96),(R u107 Z2415 107),Z3978⟩,⟨Z596,(R u96 Z1616 96),Z2704,Z4105⟩,⟨(R u50 (R u20 Z860 20) 50),(R Z1903 u69 69),(R (R Z3104 u122 122) u128 128),(R u50 (R u20 Z860 20) 50)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z1255 121),(R u107 Z2258 107),Z3902⟩,⟨(R u65 Z408 65),(R (R Z1453 u61 61) u157 157),Z2474,Z4003⟩,⟨(R u70 Z668 70),(R u65 Z1670 65),(R u126 Z2788 126),Z4141⟩,⟨Z937,(R u7 Z1968 7),(R (R (R Z3260 u123 123) u125 125) u128 128),Z937⟩⟩,⟨⟨(R Z190 u84 84),Z1309,Z2311,Z3928⟩,⟨Z463,(R u126 Z1516 126),(R u121 Z2525 121),Z4027⟩,⟨(R u71 Z723 71),Z1746,(R u120 Z2840 120),(R u71 Z723 71)⟩,⟨(R Z1051 u69 69),Z2016,Z3380,(R Z1051 u69 69)⟩⟩,⟨⟨(R u7 Z287 7),(R Z1370 u123 123),(R u126 Z2369 126),Z3952⟩,⟨(R u107 Z513 107),(R u96 Z1561 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4068⟩,⟨(R u1 Z795 1),Z1847,(R (R u120 Z2907 120) u128 128),(R u1 Z795 1)⟩,⟨(R u7 Z1116 7),Z2126,Z3524,(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1223 57),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3756⟩,⟨(R u71 (R u70 Z344 70) 71),(R u96 Z1408 96),(R u107 Z2420 107),Z3984⟩,⟨Z616,(R u96 Z1627 96),Z2730,Z4112⟩,⟨(R (R Z895 u84 84) u114 114),(R u6 Z1923 6),(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),(R (R Z895 u84 84) u114 114)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z1261 121),Z2263,Z3909⟩,⟨Z424,Z1471,(R Z2485 u128 128),Z4009⟩,⟨(R u70 Z676 70),(R Z1687 u105 105),Z2817,Z4153⟩,⟨(R Z947 u84 84),(R u71 Z1988 71),Z3317,(R Z947 u84 84)⟩⟩,⟨⟨(R u6 Z263 6),(R Z1319 u122 122),Z2329,Z3934⟩,⟨Z472,(R u126 (R u96 Z1522 96) 126),(R u121 Z2532 121),Z4049⟩,⟨Z735,(R u107 Z1786 107),Z2845,Z735⟩,⟨(R u6 Z1060 6),Z2042,Z3386,(R u6 Z1060 6)⟩⟩,⟨⟨(R u71 Z302 71),(R Z1374 u123 123),Z2377,Z3958⟩,⟨Z527,(R u96 Z1565 96),(R Z2641 u123 123),Z4074⟩,⟨(R u65 Z830 65),Z1852,(R (R u120 Z2911 120) u128 128),(R u65 Z830 65)⟩,⟨(R u7 Z1129 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3598,(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1231 57),(R u107 Z2250 107),Z3825⟩,⟨(R u1 Z373 1),Z1417,Z2435,Z3991⟩,⟨(R Z628 u69 69),(R (R u96 Z1637 96) u128 128),(R Z2748 u125 125),Z4118⟩,⟨(R u20 Z900 20),(R u70 Z1940 70),Z3211,(R u20 Z900 20)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1291 u58 58) u154 154),Z2269,Z3916⟩,⟨Z434,(R Z1479 u125 125),(R u57 (R u50 Z2490 50) 57),Z4016⟩,⟨(R u7 Z695 7),(R u50 Z1701 50),Z2824,Z4161⟩,⟨(R (R (R u20 Z976 20) u52 52) u148 148),(R u71 Z1997 71),Z3321,(R (R (R u20 Z976 20) u52 52) u148 148)⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1344 u59 59) u155 155),Z2340,Z3942⟩,⟨Z480,Z1534,(R u50 Z2560 50),Z4055⟩,⟨(R Z760 u32 32),Z1803,Z2858,(R Z760 u32 32)⟩,⟨(R u6 Z1077 6),Z2059,Z3415,(R u6 Z1077 6)⟩⟩,⟨⟨(R u71 Z310 71),Z1379,Z2386,Z3964⟩,⟨(R (R Z553 u44 44) u140 140),(R u96 Z1570 96),(R Z2646 u123 123),Z4081⟩,⟨(R u65 Z837 65),Z1881,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z837 65)⟩,⟨(R u71 Z1144 71),Z2158,Z3613,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1246 121),(R u107 Z2254 107),Z3897⟩,⟨(R Z391 u137 137),Z1431,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3997⟩,⟨(R u6 Z644 6),(R u1 Z1647 1),(R u50 Z2760 50),Z4134⟩,⟨(R u20 Z907 20),Z1958,(R (R (R Z3237 u59 59) u61 61) u191 191),(R u20 Z907 20)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1295 u58 58) u154 154),(R (R Z2299 u61 61) u173 173),Z3922⟩,⟨Z450,(R (R Z1505 u32 32) u62 62),(R u57 Z2499 57),Z4021⟩,⟨(R u71 Z714 71),(R u50 Z1710 50),(R u120 Z2835 120),(R u71 Z714 71)⟩,⟨Z1039,(R u71 Z2003 71),Z3373,Z1039⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1348 u59 59) u155 155),(R u126 Z2361 126),Z3948⟩,⟨Z506,Z1552,(R (R (R u50 Z2566 50) u58 58) u178 178),Z4062⟩,⟨(R u96 Z781 96),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u120 Z2898 120),(R u96 Z781 96)⟩,⟨(R u70 Z1100 70),(R u57 Z2081 57),Z3469,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u20 Z1389 20),Z2398,Z3970⟩,⟨Z577,Z1578,(R u120 Z2690 120),Z4087⟩,⟨(R u50 (R u20 Z849 20) 50),Z1895,(R (R (R Z3099 u122 122) u123 123) u128 128),(R u50 (R u20 Z849 20) 50)⟩,⟨(R u71 Z1155 71),(R (R Z2167 u105 105) u122 122),Z3663,(R u71 Z1155 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 (R u96 Z1204 96) 120),(R u107 Z2205 107),Z3697⟩,⟨(R u7 (R u6 Z319 6) 7),Z1404,Z2416,Z3979⟩,⟨(R Z601 u5 5),(R u96 Z1618 96),Z2712,Z4107⟩,⟨(R u50 Z863 50),(R u6 Z1912 6),(R u126 Z3204 126),(R u50 Z863 50)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z1257 121),(R u107 Z2259 107),Z3904⟩,⟨(R u65 Z411 65),(R (R Z1454 u61 61) u157 157),Z2476,Z4004⟩,⟨(R u70 Z670 70),(R u65 Z1676 65),(R u126 (R u120 Z2793 120) 126),Z4142⟩,⟨Z939,(R u7 Z1974 7),(R (R Z3261 u125 125) u128 128),Z939⟩⟩,⟨⟨(R u6 Z255 6),Z1312,(R (R Z2323 u105 105) u125 125),Z3929⟩,⟨Z466,(R u126 Z1517 126),(R u121 Z2528 121),Z4029⟩,⟨(R u71 Z726 71),(R Z1768 u43 43),(R u120 Z2841 120),(R u71 Z726 71)⟩,⟨(R Z1053 u69 69),Z2022,Z3382,(R Z1053 u69 69)⟩⟩,⟨⟨(R u7 Z294 7),(R Z1371 u123 123),(R u126 Z2371 126),Z3955⟩,⟨(R u107 Z516 107),(R u96 Z1562 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4069⟩,⟨(R Z814 u145 145),Z1848,(R u120 Z2908 120),(R Z814 u145 145)⟩,⟨(R u7 Z1124 7),Z2135,Z3546,(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1225 57),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3817⟩,⟨(R u71 (R u70 Z345 70) 71),Z1411,(R u107 Z2425 107),Z3985⟩,⟨Z618,(R u96 Z1634 96),Z2738,Z4114⟩,⟨(R Z896 u114 114),(R u6 Z1924 6),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z896 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1263,Z2266,Z3910⟩,⟨Z425,(R Z1476 u125 125),(R Z2486 u128 128),Z4010⟩,⟨(R u70 Z677 70),Z1693,Z2820,Z4155⟩,⟨(R (R (R u20 Z973 20) u52 52) u148 148),(R u71 Z1991 71),Z3318,(R (R (R u20 Z973 20) u52 52) u148 148)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1320 u122 122),Z2330,Z3937⟩,⟨Z473,(R u126 (R u96 Z1523 96) 126),(R Z2537 u114 114),Z4051⟩,⟨Z739,(R u107 Z1789 107),Z2846,Z739⟩,⟨(R u6 Z1065 6),(R u120 Z2045 120),Z3388,(R u6 Z1065 6)⟩⟩,⟨⟨(R u71 Z303 71),Z1375,Z2382,Z3961⟩,⟨(R (R Z550 u44 44) u140 140),(R u96 Z1566 96),(R Z2642 u123 123),Z4076⟩,⟨(R u65 Z832 65),Z1860,(R u57 Z2926 57),(R u65 Z832 65)⟩,⟨(R u7 Z1130 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3602,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1232 57),(R u107 Z2251 107),Z3854⟩,⟨(R u1 Z377 1),(R u96 Z1420 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3992⟩,⟨Z633,(R (R u96 Z1638 96) u128 128),(R Z2751 u125 125),Z4120⟩,⟨(R u20 Z902 20),(R u70 Z1946 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u20 Z902 20)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1292 u58 58) u154 154),Z2275,Z3917⟩,⟨Z437,Z1481,(R u57 (R u50 Z2493 50) 57),Z4017⟩,⟨(R u7 Z697 7),Z1704,(R Z2829 u56 56),Z4166⟩,⟨(R (R (R u20 Z977 20) u52 52) u148 148),(R u71 Z1999 71),Z3328,(R (R (R u20 Z977 20) u52 52) u148 148)⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1345 u59 59) u155 155),Z2342,Z3943⟩,⟨(R Z496 u43 43),Z1547,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z4057⟩,⟨(R Z763 u32 32),Z1812,(R u120 Z2886 120),(R Z763 u32 32)⟩,⟨(R u70 Z1089 70),(R u57 Z2070 57),Z3424,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 Z311 71),(R u20 Z1383 20),Z2390,Z3967⟩,⟨Z563,Z1573,(R u120 Z2678 120),Z4082⟩,⟨Z840,Z1884,(R u121 Z2943 121),Z840⟩,⟨(R u71 Z1146 71),(R (R Z2164 u105 105) u122 122),Z3632,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z1249 121),(R u107 Z2255 107),Z3898⟩,⟨(R u65 Z396 65),Z1440,Z2462,Z3998⟩,⟨(R u6 Z648 6),(R u1 Z1649 1),(R (R Z2777 u56 56) u62 62),Z4135⟩,⟨Z913,(R u7 Z1962 7),Z3257,Z913⟩⟩,⟨⟨(R u20 Z161 20),Z1296,(R (R Z2300 u61 61) u173 173),Z3923⟩,⟨Z451,(R u96 Z1508 96),(R u57 Z2503 57),Z4023⟩,⟨(R u71 Z717 71),Z1715,(R u120 Z2837 120),(R u71 Z717 71)⟩,⟨Z1041,(R u71 Z2004 71),Z3375,Z1041⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1353,(R u126 Z2363 126),Z3949⟩,⟨(R u107 Z507 107),Z1553,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4063⟩,⟨(R u96 Z784 96),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u120 Z2901 120),(R u96 Z784 96)⟩,⟨(R u70 Z1102 70),(R u57 Z2083 57),Z3470,(R u70 Z1102 70)⟩⟩,⟨⟨Z315,(R u20 Z1390 20),(R u107 Z2409 107),Z3973⟩,⟨Z578,Z1579,(R (R Z2697 u84 84) u114 114),Z4089⟩,⟨(R u50 Z854 50),(R Z1900 u69 69),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u50 Z854 50)⟩,⟨(R u71 Z1156 71),(R (R Z2168 u105 105) u122 122),Z3666,(R u71 Z1156 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1216,(R u107 Z2214 107),Z3703⟩,⟨(R u71 (R u70 Z342 70) 71),Z1405,Z2418,Z3980⟩,⟨Z609,(R u96 Z1621 96),Z2713,Z4108⟩,⟨Z876,(R u6 Z1914 6),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),Z876⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z1258 121),Z2261,Z3907⟩,⟨(R Z417 u105 105),Z1460,(R Z2482 u128 128),Z4005⟩,⟨(R u70 Z673 70),(R u65 Z1679 65),(R u126 (R u120 Z2794 120) 126),Z4144⟩,⟨Z942,(R u7 Z1976 7),(R (R Z3262 u123 123) u128 128),Z942⟩⟩,⟨⟨(R u6 Z256 6),(R Z1317 u122 122),(R (R Z2325 u105 105) u125 125),Z3930⟩,⟨Z468,(R u96 Z1519 96),(R u121 Z2529 121),Z4031⟩,⟨(R u71 Z729 71),(R u107 Z1777 107),Z2843,(R u71 Z729 71)⟩,⟨(R Z1056 u69 69),(R Z2034 u56 56),Z3384,(R Z1056 u69 69)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1372 u123 123),(R u126 Z2372 126),Z3956⟩,⟨(R u107 Z519 107),(R u96 Z1563 96),Z2623,Z4071⟩,⟨(R u65 Z821 65),Z1850,(R (R u120 Z2909 120) u128 128),(R u65 Z821 65)⟩,⟨(R u7 Z1126 7),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3547,(R u7 Z1126 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1226 57),(R (R u107 Z2221 107) u123 123),Z3823⟩,⟨Z368,(R u96 Z1413 96),(R u107 Z2427 107),Z3986⟩,⟨Z625,(R (R u96 Z1635 96) u128 128),Z2742,Z4115⟩,⟨Z898,(R u6 Z1925 6),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z898⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1269,Z2267,Z3911⟩,⟨Z431,(R Z1477 u125 125),(R Z2487 u128 128),Z4013⟩,⟨(R u70 Z679 70),(R u50 Z1696 50),Z2821,Z4157⟩,⟨(R (R (R u20 Z974 20) u52 52) u148 148),(R u71 Z1993 71),Z3319,(R (R (R u20 Z974 20) u52 52) u148 148)⟩⟩,⟨⟨(R u70 Z271 70),(R Z1321 u122 122),Z2334,Z3938⟩,⟨Z474,(R u126 Z1525 126),(R u50 Z2547 50),Z4052⟩,⟨Z746,Z1795,Z2849,Z746⟩,⟨(R u6 Z1071 6),(R u120 Z2051 120),Z3390,(R u6 Z1071 6)⟩⟩,⟨⟨(R u71 Z308 71),(R u20 Z1377 20),Z2384,Z3962⟩,⟨(R (R Z551 u44 44) u140 140),(R u96 Z1567 96),(R Z2644 u123 123),Z4078⟩,⟨(R u65 Z834 65),Z1869,(R u57 Z2927 57),(R u65 Z834 65)⟩,⟨(R u71 Z1139 71),Z2154,Z3610,(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1234 57),(R u107 Z2252 107),Z3866⟩,⟨(R u1 Z379 1),Z1428,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3993⟩,⟨(R u6 Z635 6),(R (R u96 Z1639 96) u128 128),Z2753,Z4122⟩,⟨(R u20 Z903 20),(R u70 Z1947 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u20 Z903 20)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1293 u58 58) u154 154),Z2276,Z3918⟩,⟨Z440,Z1486,(R u57 (R u50 Z2496 50) 57),Z4018⟩,⟨(R u7 Z700 7),(R u50 Z1705 50),(R u120 Z2833 120),(R u7 Z700 7)⟩,⟨Z1022,(R u71 Z2000 71),Z3351,Z1022⟩⟩,⟨⟨(R u70 Z276 70),(R (R Z1346 u59 59) u155 155),(R Z2354 u62 62),Z3944⟩,⟨(R Z500 u43 43),Z1549,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z4058⟩,⟨(R u96 Z771 96),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u120 Z2888 120),(R u96 Z771 96)⟩,⟨(R u70 Z1093 70),(R u57 Z2072 57),Z3425,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z312 71),(R u20 Z1384 20),Z2392,Z3968⟩,⟨Z574,Z1575,(R u120 Z2679 120),Z4084⟩,⟨Z845,Z1886,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z845⟩,⟨(R u71 Z1150 71),(R Z2165 u105 105),Z3635,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z1251 121),(R u107 Z2256 107),Z3900⟩,⟨(R u65 Z399 65),(R (R Z1450 u61 61) u157 157),Z2465,Z3999⟩,⟨(R u6 Z650 6),(R u1 Z1650 1),(R u126 (R u120 Z2781 120) 126),Z4137⟩,⟨Z916,(R u7 Z1965 7),(R (R (R Z3258 u123 123) u125 125) u128 128),Z916⟩⟩,⟨⟨Z163,Z1301,(R (R Z2302 u61 61) u173 173),Z3924⟩,⟨Z457,(R u126 (R u96 Z1511 96) 126),(R u57 Z2505 57),Z4024⟩,⟨(R u71 Z720 71),(R Z1742 u114 114),(R u120 Z2838 120),(R u71 Z720 71)⟩,⟨Z1045,Z2005,Z3376,Z1045⟩⟩,⟨⟨(R u7 Z285 7),Z1362,(R u126 Z2365 126),Z3950⟩,⟨(R u107 Z510 107),(R Z1555 u32 32),Z2594,Z4065⟩,⟨Z787,Z1828,(R u120 Z2904 120),Z787⟩,⟨(R u70 Z1103 70),(R Z2086 u43 43),Z3472,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1391,(R u107 Z2413 107),Z3974⟩,⟨Z579,Z1586,Z2700,Z4102⟩,⟨(R u20 Z856 20),(R Z1901 u69 69),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u20 Z856 20)⟩,⟨Z1163,(R Z2169 u122 122),Z3689,Z1163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1220 57),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3742⟩,⟨(R u71 (R u70 Z343 70) 71),(R u96 Z1407 96),(R u107 Z2419 107),Z3983⟩,⟨Z612,(R u96 Z1624 96),(R (R Z2725 u61 61) u181 181),Z4110⟩,⟨(R (R Z894 u84 84) u114 114),(R u6 Z1918 6),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),(R (R Z894 u84 84) u114 114)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z1260 121),Z2262,Z3908⟩,⟨Z421,Z1466,(R Z2484 u128 128),Z4006⟩,⟨(R u70 Z674 70),(R u65 Z1682 65),Z2806,Z4146⟩,⟨(R Z945 u84 84),(R u7 Z1978 7),(R (R Z3263 u123 123) u125 125),(R Z945 u84 84)⟩⟩,⟨⟨(R u6 Z257 6),(R Z1318 u122 122),(R (R Z2328 u105 105) u125 125),Z3933⟩,⟨Z469,(R u126 (R u96 Z1520 96) 126),(R u121 Z2531 121),Z4048⟩,⟨(R u71 Z732 71),(R u107 Z1780 107),Z2844,(R u71 Z732 71)⟩,⟨Z1057,(R Z2035 u56 56),Z3385,Z1057⟩⟩,⟨⟨(R u71 Z301 71),(R Z1373 u123 123),(R u126 Z2374 126),Z3957⟩,⟨Z521,(R u96 Z1564 96),Z2632,Z4072⟩,⟨(R u65 Z824 65),Z1851,(R (R u120 Z2910 120) u128 128),(R u65 Z824 65)⟩,⟨(R u7 Z1127 7),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3550,(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1229 57),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3824⟩,⟨(R u1 Z370 1),(R u96 Z1414 96),Z2432,Z3988⟩,⟨(R Z627 u69 69),(R (R u96 Z1636 96) u128 128),(R Z2747 u125 125),Z4117⟩,⟨(R u20 Z899 20),(R u70 Z1935 70),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R u20 Z899 20)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1286,Z2268,Z3912⟩,⟨Z433,(R Z1478 u125 125),Z2488,Z4014⟩,⟨(R u7 Z694 7),Z1698,Z2823,Z4159⟩,⟨(R (R (R u20 Z975 20) u52 52) u148 148),(R u71 Z1994 71),Z3320,(R (R (R u20 Z975 20) u52 52) u148 148)⟩⟩,⟨⟨(R u70 Z272 70),Z1322,Z2336,Z3940⟩,⟨Z477,(R u126 Z1526 126),(R u50 Z2548 50),Z4054⟩,⟨Z752,Z1799,Z2850,Z752⟩,⟨(R u6 Z1076 6),(R u120 Z2054 120),Z3413,(R u6 Z1076 6)⟩⟩,⟨⟨(R u71 Z309 71),Z1378,Z2385,Z3963⟩,⟨(R (R Z552 u44 44) u140 140),(R u96 Z1569 96),(R Z2645 u123 123),Z4079⟩,⟨(R u65 Z835 65),(R Z1875 u5 5),(R u57 Z2928 57),(R u65 Z835 65)⟩,⟨(R u71 Z1142 71),Z2156,Z3611,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1235 57),(R u107 Z2253 107),Z3868⟩,⟨(R u1 Z383 1),Z1430,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3994⟩,⟨(R u6 Z641 6),(R u1 Z1644 1),(R u50 Z2759 50),Z4132⟩,⟨(R u20 Z905 20),(R u70 Z1951 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u20 Z905 20)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1294 u58 58) u154 154),(R (R Z2297 u61 61) u173 173),Z3921⟩,⟨Z443,Z1487,(R u57 (R u50 Z2497 50) 57),Z4020⟩,⟨(R u7 Z704 7),(R u50 Z1707 50),(R u120 Z2834 120),(R u7 Z704 7)⟩,⟨(R Z1027 u5 5),(R u71 Z2002 71),Z3372,(R Z1027 u5 5)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1347 u59 59) u155 155),(R u126 Z2358 126),Z3947⟩,⟨(R u107 Z504 107),Z1550,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z4060⟩,⟨(R u96 Z775 96),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u120 Z2889 120),(R u96 Z775 96)⟩,⟨(R u70 Z1099 70),(R u57 Z2074 57),Z3441,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1385,Z2396,Z3969⟩,⟨Z575,Z1576,Z2681,Z4085⟩,⟨(R u20 Z847 20),Z1890,Z3052,(R u20 Z847 20)⟩,⟨(R u71 Z1153 71),(R (R Z2166 u105 105) u122 122),Z3645,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z1252 121),(R u107 Z2257 107),Z3901⟩,⟨(R u65 Z405 65),(R (R Z1451 u61 61) u157 157),Z2470,Z4000⟩,⟨(R u70 Z661 70),(R u1 Z1655 1),(R u126 Z2787 126),Z4139⟩,⟨Z924,(R u7 Z1967 7),(R (R (R Z3259 u123 123) u125 125) u128 128),Z924⟩⟩,⟨⟨(R Z188 u84 84),Z1307,Z2304,Z3927⟩,⟨Z459,(R u126 Z1514 126),(R u57 Z2506 57),Z4026⟩,⟨(R u71 Z721 71),(R Z1744 u114 114),(R u120 Z2839 120),(R u71 Z721 71)⟩,⟨Z1048,Z2011,Z3378,Z1048⟩⟩,⟨⟨(R u7 Z286 7),Z1365,(R u126 Z2367 126),Z3951⟩,⟨Z512,(R Z1558 u32 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4066⟩,⟨Z792,Z1839,(R (R u120 Z2906 120) u128 128),Z792⟩,⟨Z1105,Z2117,Z3500,Z1105⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u20 Z1395 20),(R u107 Z2414 107),Z3977⟩,⟨Z580,(R u96 Z1615 96),Z2703,Z4104⟩,⟨(R u50 (R u20 Z858 20) 50),(R Z1902 u69 69),(R (R Z3102 u122 122) u123 123),(R u50 (R u20 Z858 20) 50)⟩,⟨(R (R Z1187 u32 32) u56 56),(R u107 Z2201 107),Z3690,(R (R Z1187 u32 32) u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
