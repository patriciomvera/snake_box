import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2476098 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126458467762266) (lf 286739) (lf 286739)) (lf 12819243183) (lf 972894631594852500) (lf 3277079)) (node (lf 1187977) (lf 105016045559979) (lf 69825364451359) (lf 3506533)) (node (lf 50031738740763) (lf 14161633475) (lf 132507057873069) (lf 16107044869)) (node (lf 1368103) (lf 1053955576194228418) (lf 141303956185305) (lf 119856968712216))) (node (node (node (lf 565253) (lf 139654083887216) (lf 565253) (lf 565253)) (lf 3691421747) (lf 119311441764505) (lf 3277107)) (node (lf 14161240211) (lf 8389107757) (lf 6913024067) (lf 3482023)) (node (lf 10537361557) (lf 1630279) (lf 69826572574799) (lf 14227767303)) (node (lf 15637733513) (lf 7449747535) (lf 210015244632126) (lf 136351522422836))) (node (node (lf 7379382255801213173892) (lf 3557072917) (lf 1794139) (lf 3408201)) (node (lf 1237015) (lf 8523341879) (lf 1612349146650951718) (lf 3375485)) (node (lf 10671579287) (lf 127008023109831) (lf 132507192058031) (lf 10200743953)) (node (lf 129204227498147) (lf 14027448521) (lf 17249050865) (lf 117660227125306))) (node (node (lf 918828892453732484) (lf 450613) (lf 16980336853) (lf 3490133)) (node (lf 6715326495144419672198) (lf 1144019321196232862) (lf 16712016073) (lf 12080021509)) (node (lf 11208532131) (lf 8560262138234951729288) (lf 202317723713584) (lf 15436226662)) (node (lf 12685025453) (lf 14430150867) (lf 3383707) (lf 139651399532616)))) (node (node (node (node (lf 1335429) (lf 139652607492186) (lf 1335429) (lf 1335429)) (lf 16040452267) (lf 1540278906820018198) (lf 3178789)) (node (lf 1204243) (lf 104466222637210) (lf 12913288357382309134366) (lf 3457383)) (node (lf 102814874558611) (lf 4899512387) (lf 139104396091565) (lf 16912449541)) (node (lf 10847144907794593103878) (lf 13758980293) (lf 16712007896) (lf 136349643374616))) (node (node (lf 1613957) (lf 3959873587) (lf 136903762043081) (lf 3391803)) (node (lf 46731190509587) (lf 103916399665309) (lf 15772442819) (lf 3424627)) (node (lf 12684861589) (lf 56630687883331) (lf 61030076833839) (lf 14630469639)) (node (lf 127555161342116) (lf 7449731143) (lf 141304358887615) (lf 109963377180726))) (node (node (lf 368645) (lf 103366241058964) (lf 1558297154224275482) (lf 3195211)) (node (lf 47830836371475) (lf 69823216705583) (lf 1071984270166999206) (lf 3473789)) (node (lf 1318945) (lf 8486466157489704943750) (lf 131407411994831) (lf 12214255633)) (node (lf 129205167022243) (lf 16174948553) (lf 3195139) (lf 131953878499386))) (node (node (lf 9961593105864873607174) (lf 8120623129) (lf 1745101) (lf 3473751)) (node (lf 13745439023113) (lf 1441185969645944864) (lf 1630363545429098570) (lf 12482723845)) (node (lf 15235080355) (lf 58829979623499) (lf 9445818464107210014928) (lf 16643981329)) (node (lf 8707709976289488486564) (lf 14698602707) (lf 3244301) (lf 128657088397396)))) (node (node (node (node (lf 1597575) (lf 138553901154406) (lf 1597575) (lf 1597575)) (lf 8781505959783715651750) (lf 118761685926086) (lf 3326245)) (node (lf 5570224147) (lf 1548349) (lf 2105505) (lf 3441003)) (node (lf 120409073901723) (lf 5704851525) (lf 1957999) (lf 1187975)) (node (lf 12282355879) (lf 1712333) (lf 25502392380) (lf 102266661453876))) (node (node (lf 581639) (lf 3959840787) (lf 14564368537) (lf 3522881)) (node (lf 99516071190675) (lf 139100905971885) (lf 23891558468) (lf 3252619)) (node (lf 6375596059) (lf 118210990497987) (lf 69826438291503) (lf 16107044871)) (node (lf 1400875) (lf 13893198023) (lf 17114710206) (lf 126456051843126))) (node (node (lf 9887797121271134814212) (lf 4228309031) (lf 14698569883) (lf 3178833)) (node (lf 87421443301523) (lf 105015911309487) (lf 136905372803303) (lf 3383707)) (node (lf 725166411895472272) (lf 1477224663142154248) (lf 140203773452495) (lf 13422960712)) (node (lf 3288703019) (lf 6107603027) (lf 3293443) (lf 116561655005256))) (node (node (lf 1695879) (lf 1405189058061565976) (lf 2072733) (lf 3277151)) (node (lf 972861642219094152) (lf 5570601027) (lf 129207851638955) (lf 14228168788)) (node (lf 3557072931) (lf 12175328513094859710530) (lf 811091) (lf 17046683665)) (node (lf 4228259887) (lf 14698569875) (lf 3211535) (lf 139652204838996)))) (node (node (node (node (lf 873787397950718084) (lf 138554169589866) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030849709) (lf 118211594469526) (lf 3326247)) (node (lf 10134659219) (lf 68723570860085) (lf 876643) (lf 3375473)) (node (lf 1946378261) (lf 117111747322053) (lf 62129856929839) (lf 12080701492)) (node (lf 127005338427555) (lf 1695823) (lf 140754468831420) (lf 119858847760436))) (node (node (lf 1630343) (lf 3557187621) (lf 16711885001) (lf 3211591)) (node (lf 117110136316053) (lf 1564735) (lf 1892455) (lf 3449251)) (node (lf 86441664369572614550798358) (lf 127008023060679) (lf 132507192090831) (lf 16912449543)) (node (lf 10994520702001000833058) (lf 1712209) (lf 141304358969585) (lf 138550679928886))) (node (node (lf 1417349) (lf 12752183446) (lf 1794253) (lf 3375445)) (node (lf 118208171548823) (lf 140200551866527) (lf 16712016103) (lf 3506559)) (node (lf 6644080675) (lf 128107668906183) (lf 8855513644349823500462) (lf 14362484822)) (node (lf 11611234469) (lf 5839151171) (lf 3449251) (lf 128656283091016))) (node (node (lf 927837191354318982) (lf 11584834534455804051482) (lf 52232909938767) (lf 3375461)) (node (lf 32437673631771) (lf 13624713411) (lf 1062978719843958954) (lf 14630821978)) (node (lf 12148056227) (lf 120410416439491) (lf 1859795) (lf 102264782405656)) (node (lf 7449468967) (lf 1531270608053633044) (lf 3326223) (lf 131955757547606))))) (node (node (node (node (node (lf 548883) (lf 131956025983066) (lf 548883) (lf 548883)) (lf 16040468655) (lf 1761367) (lf 3195163)) (node (lf 1319057) (lf 105016045559963) (lf 69825364418639) (lf 3359079)) (node (lf 50031738707987) (lf 15235375299) (lf 139104127639757) (lf 16107217008)) (node (lf 56628540137507) (lf 1679437) (lf 140754200363224) (lf 126454038577176))) (node (node (node (lf 1122437) (lf 138555109113976) (lf 1122437) (lf 1122437)) (lf 3959857203) (lf 14564384969) (lf 3424567)) (node (lf 945840594210685075) (lf 68723570810925) (lf 15772475619) (lf 3506545)) (node (lf 12684861595) (lf 56629748359235) (lf 69826572574767) (lf 14228185172)) (node (lf 15637815461) (lf 5302214727) (lf 210015244501054) (lf 138550545711156))) (node (node (lf 237585) (lf 12617949348) (lf 52232909905947) (lf 3457353)) (node (lf 47830836387863) (lf 8523341871) (lf 128108608643271) (lf 3391869)) (node (lf 12819095707) (lf 7896134315035445444742) (lf 140203907735759) (lf 10201735192)) (node (lf 129205167038635) (lf 132505178595529) (lf 17249018097) (lf 119859250413626))) (node (node (lf 253969) (lf 3691421721) (lf 14698586269) (lf 3359063)) (node (lf 7895918115861830975622) (lf 1144019320927797406) (lf 1117024664621465800) (lf 12080685108)) (node (lf 11476967587) (lf 8560262142083443769480) (lf 1657386792661942320) (lf 15704662122)) (node (lf 12684992677) (lf 14698586323) (lf 3178761) (lf 117661971955796)))) (node (node (node (node (lf 1597573) (lf 128658296356966) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 1540282755446259734) (lf 3195173)) (node (lf 1543675923) (lf 855787295844155546) (lf 1777873) (lf 3506535)) (node (lf 120409073885339) (lf 5704818755) (lf 1080994218401956012) (lf 16912523388)) (node (lf 11745419427) (lf 1679563) (lf 2072701) (lf 138548666662936))) (node (node (lf 73735) (lf 3691405347) (lf 119311441666201) (lf 3440955)) (node (lf 46732801122323) (lf 139100906021045) (lf 15772442787) (lf 3473779)) (node (lf 1286293) (lf 56630687948871) (lf 69826438324303) (lf 14630838362)) (node (lf 127554490237064) (lf 7449862223) (lf 17181958382) (lf 116560447045686))) (node (node (lf 368669) (lf 103366241058964) (lf 1558295504352788506) (lf 3244363)) (node (lf 47832446984211) (lf 69823216705567) (lf 1044962122311188646) (lf 3506557)) (node (lf 2214846489) (lf 1646665) (lf 131407411994799) (lf 12215001142)) (node (lf 837765199746654370) (lf 8855378520966094717072) (lf 3219847) (lf 136351925076026))) (node (node (lf 1302673) (lf 434201) (lf 2072789) (lf 3490135)) (node (lf 119307280507017) (lf 1597507) (lf 1630363545429098538) (lf 13422362629)) (node (lf 15235113123) (lf 58829979639883) (lf 9445818464107210014896) (lf 16644186232)) (node (lf 1433647) (lf 14430134467) (lf 3293453) (lf 131955623329876)))) (node (node (node (node (lf 1335443) (lf 139653412798566) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 118761685926038) (lf 3211559)) (node (lf 3422773267) (lf 4094124085) (lf 140751985574048) (lf 3457387)) (node (lf 120409073868947) (lf 5704884293) (lf 62129856929895) (lf 10200743943)) (node (lf 15503581351) (lf 1679557) (lf 25502392380) (lf 109963242962996))) (node (node (lf 1122439) (lf 92484965266054652776169490) (lf 136903762026697) (lf 3547567)) (node (lf 117108257235091) (lf 139100905971869) (lf 23891558436) (lf 3375481)) (node (lf 4228112407) (lf 127007083520195) (lf 110620845065368920025317422) (lf 16107233392)) (node (lf 58827831877675) (lf 16040714443) (lf 141304359002361) (lf 128655075131446))) (node (node (lf 1286289) (lf 11437260579116744491030) (lf 120410684874907) (lf 3211601)) (node (lf 100615582834835) (lf 105015911309471) (lf 132506789404873) (lf 3408255)) (node (lf 2617548835) (lf 1477224663142137864) (lf 140203773452463) (lf 14227767313)) (node (lf 3020251173) (lf 5704933443) (lf 3326211) (lf 117661166649416))) (node (node (lf 1433759) (lf 1531963) (lf 16980287693) (lf 3318163)) (node (lf 972865490711134344) (lf 5033746499) (lf 1071986469458690250) (lf 14362001413)) (node (lf 3557138469) (lf 12175328519692063703115) (lf 811059) (lf 17046839422)) (node (lf 3154468903) (lf 1744981) (lf 3244303) (lf 119861129461846)))) (node (node (node (node (lf 73733) (lf 139653681234026) (lf 73733) (lf 73733)) (lf 16174686383) (lf 14564384981) (lf 3195179)) (node (lf 10403094675) (lf 68723570860077) (lf 811075) (lf 3408241)) (node (lf 4093878299) (lf 918844288368394372) (lf 69826572574823) (lf 12214919222)) (node (lf 127005875298467) (lf 5436465227) (lf 2089087) (lf 126455917625396))) (node (node (lf 1122313) (lf 3557187605) (lf 14564270233) (lf 3227975)) (node (lf 7822122132367603810436) (lf 4228341815) (lf 1612349146651181126) (lf 3473785)) (node (lf 10805829787) (lf 118211393151171) (lf 132507192090799) (lf 16912539772)) (node (lf 10994736874783114616866) (lf 12396576851988690042896) (lf 17249067257) (lf 139650191573046))) (node (node (lf 1417373) (lf 12282282134) (lf 2072795) (lf 3391829)) (node (lf 118209782161559) (lf 140200551833775) (lf 15638257865) (lf 3539327)) (node (lf 2886000675) (lf 128106595147913) (lf 9372026984762097385646) (lf 14630469649)) (node (lf 12684992683) (lf 5839151123) (lf 3482023) (lf 131954818023496))) (node (node (lf 139273) (lf 11584834534455803985946) (lf 69825364451415) (lf 3391845)) (node (lf 50029859676187) (lf 15235326147) (lf 1071985919098699946) (lf 15435874309)) (node (lf 99517413499043) (lf 129207314800843) (lf 1851602) (lf 109961363914776)) (node (lf 7449600047) (lf 1531270608053633044) (lf 3424531) (lf 136353804124246))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136354072559706) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745452199) (lf 1540282755446358086) (lf 3277083)) (node (lf 1450129) (lf 105015911211163) (lf 69825364418591) (lf 3408231)) (node (lf 10404224882845128286226) (lf 8338874188302428700867) (lf 139104127639725) (lf 16643981317)) (node (lf 56628540203047) (lf 5167996997) (lf 17181909224) (lf 128653061865496))) (node (node (node (lf 1220741) (lf 139654620758136) (lf 1220741) (lf 1220741)) (lf 3557187619) (lf 16711885015) (lf 3178809)) (node (lf 1220629) (lf 68723570810909) (lf 15504007363) (lf 3359091)) (node (lf 1286299) (lf 56630151028807) (lf 69826438324327) (lf 14362001415)) (node (lf 15637717129) (lf 6375989323) (lf 1720444884026638398) (lf 139650057355316))) (node (node (lf 368657) (lf 12617949332) (lf 50033349713947) (lf 3490121)) (node (lf 47832447000599) (lf 8523341855) (lf 131407143297191) (lf 3416479)) (node (lf 12819095703) (lf 8486430125394151096454) (lf 140203907735727) (lf 12080021521)) (node (lf 129204361715875) (lf 16174948559) (lf 3162371) (lf 126456320278586))) (node (node (lf 385041) (lf 450585) (lf 16980336845) (lf 3408215)) (node (lf 7896026205551422750854) (lf 4228358193) (lf 1925227) (lf 12214255621)) (node (lf 15235063971) (lf 8560262142083443753096) (lf 202317723467824) (lf 16107044881)) (node (lf 15906218149) (lf 14295916739) (lf 3178765) (lf 119860995244116)))) (node (node (node (node (lf 1204359) (lf 131956831289446) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 12617996332616565440534) (lf 3227941)) (node (lf 1812111379) (lf 103366643761306) (lf 2105561) (lf 3359083)) (node (lf 102815008776339) (lf 46734412161093) (lf 1135037413930401964) (lf 17046683653)) (node (lf 12282290339) (lf 15906480331) (lf 3113085) (lf 139648178307096))) (node (node (lf 188423) (lf 3691405331) (lf 136903762043033) (lf 3522875)) (node (lf 46732801155093) (lf 139100906021037) (lf 1053968771877191842) (lf 3506547)) (node (lf 1548445) (lf 98530627489893313900199942) (lf 69826438324271) (lf 15435874311)) (node (lf 127555161342088) (lf 14027448519) (lf 140754603065534) (lf 117659958689846))) (node (node (lf 630813) (lf 1499191) (lf 12765570287405265141786) (lf 3293515)) (node (lf 47832447049751) (lf 69823216672815) (lf 1071984270166769830) (lf 3539325)) (node (lf 10805829785) (lf 44535120453701) (lf 140203773485263) (lf 12483436602)) (node (lf 1053937981860438178) (lf 1728595) (lf 3227907) (lf 138550948364346))) (node (node (lf 1302663) (lf 991285) (lf 1745053) (lf 3359067)) (node (lf 7969714099905612644488) (lf 4765294659) (lf 131407411962059) (lf 13422862408)) (node (lf 1017906985415508131) (lf 58829979607107) (lf 8892402629997261095088) (lf 16912449553)) (node (lf 3288719403) (lf 14430134419) (lf 3326221) (lf 136353669906516)))) (node (node (node (node (lf 1597587) (lf 131957099724906) (lf 1597587) (lf 1597587)) (lf 7583703087) (lf 972895731106496662) (lf 3227943)) (node (lf 5570256915) (lf 4094124061) (lf 1859683) (lf 3285391)) (node (lf 837756402579759250) (lf 117111478853827) (lf 69826572574827) (lf 10201653272)) (node (lf 15503646887) (lf 15906480325) (lf 17249050861) (lf 116560312827956))) (node (node (lf 1237127) (lf 1482805) (lf 119311307448473) (lf 3391811)) (node (lf 117110136283283) (lf 1135011022429847708) (lf 195719646969892) (lf 3408249)) (node (lf 6375596055) (lf 118211393167559) (lf 132507192090855) (lf 16643981319)) (node (lf 58827831894059) (lf 16040714439) (lf 141304359002353) (lf 131953610063926))) (node (node (lf 1417361) (lf 105015642742935) (lf 120410617757850) (lf 3244369)) (node (lf 118207768879251) (lf 140200551866551) (lf 16175145191) (lf 3441023)) (node (lf 2885984291) (lf 128106595147973) (lf 9372026984762366017742) (lf 14228267092)) (node (lf 3288703013) (lf 5704933395) (lf 3350935) (lf 119860189937736))) (node (node (lf 1695903) (lf 34638576115739) (lf 16980287645) (lf 3342687)) (node (lf 972865490711117960) (lf 97322144410151951708749891) (lf 1071986469458690218) (lf 14362386518)) (node (lf 10773132750418740527108) (lf 120410416455883) (lf 679987) (lf 98966247473176)) (node (lf 4228243499) (lf 186922681647172) (lf 3260687) (lf 126458199326806)))) (node (node (node (node (lf 172037) (lf 136355548954736) (lf 172037) (lf 172037)) (lf 16174686381) (lf 119311441764553) (lf 3244331)) (node (lf 14161191059) (lf 68723570860061) (lf 811043) (lf 3441009)) (node (lf 4093878293) (lf 954875284410613892) (lf 62129856897103) (lf 13422362631)) (node (lf 127005875364007) (lf 5436465223) (lf 69826438225983) (lf 128654940913716))) (node (node (lf 9739988966106397196292) (lf 33538661834789) (lf 16711884953) (lf 3342663)) (node (lf 7822230220957683957892) (lf 4228341791) (lf 1612349146651181094) (lf 3187075)) (node (lf 10805829783) (lf 127007486173379) (lf 140203907735783) (lf 17046683655)) (node (lf 102816082665643) (lf 12396716465226540220432) (lf 17249067249) (lf 109963645616186))) (node (node (lf 1679517) (lf 104465886920854) (lf 1794205) (lf 3424597)) (node (lf 118209782145171) (lf 140200551833759) (lf 16712081641) (lf 1187973)) (node (lf 3422871587) (lf 8560262142083443769540) (lf 1974385) (lf 14630920282)) (node (lf 15906218155) (lf 6107586627) (lf 3514795) (lf 136352864600136))) (node (node (lf 401425) (lf 11584825526706189451290) (lf 52232909938719) (lf 3424613)) (node (lf 32437539397651) (lf 13624729795) (lf 139104396091627) (lf 15436128358)) (node (lf 12148121765) (lf 129207314768067) (lf 2039929) (lf 116558433779736)) (node (lf 11879702699) (lf 186922681532436) (lf 3522835) (lf 138552827412566))))) (node (node (node (node (node (lf 1204357) (lf 138553095848026) (lf 1204357) (lf 1204357)) (lf 12819226795) (lf 1540282755446358038) (lf 3522847)) (node (lf 1712273) (lf 104466222637226) (lf 12913148743045081579550) (lf 3424615)) (node (lf 10404368998033204142098) (lf 1613893) (lf 139104396091597) (lf 16644087928)) (node (lf 10846928735012479320070) (lf 5436448837) (lf 17181909208) (lf 131951596797976))) (node (node (node (lf 1351813) (lf 139654889193596) (lf 1351813) (lf 1351813)) (lf 3557187603) (lf 14564384921) (lf 3359035)) (node (lf 46730922074131) (lf 103916399665325) (lf 15504007331) (lf 3391859)) (node (lf 1319069) (lf 56630687899719) (lf 61030076833871) (lf 14362402902)) (node (lf 96768164659336) (lf 6375989319) (lf 1720444884026638398) (lf 102266795671606))) (node (node (lf 630801) (lf 12148048020) (lf 1558297154224275530) (lf 3162443)) (node (lf 30238650327059) (lf 69823216705591) (lf 1071984270166999238) (lf 3441021)) (node (lf 855771900802187414) (lf 8486466157489772093574) (lf 140203773485287) (lf 12080783412)) (node (lf 129205167055019) (lf 14027432137) (lf 3187075) (lf 128655343566906))) (node (node (lf 647185) (lf 991287) (lf 16980336797) (lf 3424599)) (node (lf 1253401) (lf 516145) (lf 61030076801099) (lf 12214902838)) (node (lf 11476983971) (lf 1663051) (lf 141303419363561) (lf 16107315312)) (node (lf 15906349229) (lf 14295916691) (lf 3195149) (lf 126458065109076)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 119311441748167) (lf 3309861)) (node (lf 3422740499) (lf 104466155389082) (lf 2105553) (lf 3391851)) (node (lf 120407194820755) (lf 5167980613) (lf 1135039063399170220) (lf 17046741118)) (node (lf 15503515811) (lf 14027432133) (lf 25502392380) (lf 100067638165556))) (node (node (lf 319495) (lf 3959840803) (lf 16711885013) (lf 3350935)) (node (lf 46732801187861) (lf 139100906021021) (lf 6644342821) (lf 3539315)) (node (lf 1302559) (lf 98531217785703672605851654) (lf 69826438291535) (lf 15436144742)) (node (lf 127555161325704) (lf 16040730831) (lf 17181958334) (lf 119858981978166))) (node (node (lf 630829) (lf 3691405351) (lf 14698569931) (lf 3342667)) (node (lf 84022336846697872777953286) (lf 69823216672799) (lf 1071983720075411622) (lf 3359103)) (node (lf 10805813401) (lf 1477220814650114056) (lf 140203773485231) (lf 13422362641)) (node (lf 1417261) (lf 5839167571) (lf 3260675) (lf 139650460008506))) (node (node (lf 1433735) (lf 991257) (lf 2072781) (lf 3391835)) (node (lf 972865490711134356) (lf 5033730115) (lf 131407411962027) (lf 14227767301)) (node (lf 1351717) (lf 12175256455500821782594) (lf 9445818463007429755056) (lf 16912621692)) (node (lf 3288719399) (lf 14698569923) (lf 3162383) (lf 138552693194836)))) (node (node (node (node (lf 1597603) (lf 136355146301546) (lf 1597603) (lf 1597603)) (lf 7583703085) (lf 118761685827734) (lf 3309863)) (node (lf 82814444134824463330082835) (lf 8389107771) (lf 843875) (lf 3342703)) (node (lf 981871590655615122) (lf 117111747289283) (lf 62129856929871) (lf 12080021511)) (node (lf 100617059360931) (lf 1941709) (lf 17249050813) (lf 117659824472116))) (node (node (lf 1368199) (lf 4094074931) (lf 136903762026649) (lf 3457347)) (node (lf 99516339658901) (lf 1135011022027194524) (lf 23891312676) (lf 3424633)) (node (lf 6375858207) (lf 127007486189767) (lf 140203907735787) (lf 16644104312)) (node (lf 58827831861283) (lf 1071971074416656582) (lf 17249067261) (lf 136351656640566))) (node (node (lf 1679505) (lf 12752183462) (lf 1794261) (lf 3342673)) (node (lf 100615985504407) (lf 140200551866543) (lf 136904835915977) (lf 3473791)) (node (lf 3422855203) (lf 114912455614601) (lf 9372026984762366017710) (lf 14362001425)) (node (lf 11879686315) (lf 6107619411) (lf 3416479) (lf 126457259802696))) (node (node (lf 1695919) (lf 11584834534455804051498) (lf 1135026967093543068) (lf 3514795)) (node (lf 1269787) (lf 13356277955) (lf 1071986469458493610) (lf 14630469637)) (node (lf 11611185315) (lf 129207314784459) (lf 203416228479026) (lf 100065759117336)) (node (lf 4228243495) (lf 186922681647124) (lf 3293455) (lf 128657222615126)))) (node (node (node (node (lf 303109) (lf 138554572243056) (lf 303109) (lf 303109)) (lf 1080961229026328720) (lf 136903762043093) (lf 3309867)) (node (lf 10403111059) (lf 8389107765) (lf 7181492323) (lf 3457393)) (node (lf 10805813403) (lf 954875284611965060) (lf 62129856897071) (lf 13422878792)) (node (lf 15637733541) (lf 6376005711) (lf 210015244632158) (lf 131953475846196))) (node (node (lf 13490135177) (lf 4094074917) (lf 136903761928345) (lf 3375433)) (node (lf 7822230220957885309060) (lf 8523341883) (lf 1612345298024710182) (lf 3219847)) (node (lf 12819112095) (lf 127008023044291) (lf 132507192058063) (lf 17046757502)) (node (lf 102815948431523) (lf 114912858317001) (lf 17249050873) (lf 116560715481146))) (node (node (lf 1679533) (lf 104465886920854) (lf 14698586317) (lf 3473749)) (node (lf 118209782210711) (lf 860289795624386718) (lf 16175145161) (lf 10201636888)) (node (lf 3422904355) (lf 7969930299079227113608) (lf 202317723713616) (lf 15435874321)) (node (lf 11879686309) (lf 6107586579) (lf 3547567) (lf 138551887888456))) (node (node (lf 663569) (lf 11584834533905444192282) (lf 69825364451407) (lf 3457381)) (node (lf 50031738724379) (lf 15235342531) (lf 132507057873101) (lf 15704342533)) (node (lf 810742502000967812) (lf 981897982156300482) (lf 3080313) (lf 117657945423896)) (node (lf 11879702695) (lf 117112149942421) (lf 3227927) (lf 139652339056726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x90c133826d0f1d 0x20ae05c82469053 0x1002416c179048d 0x36c20a482f816a) (w 0x20c60c784ca882b 0x1634419c5d90d8d 0x20de2f88068906b 0x1a42e486bf0be1)) (q (w 0x60c0c28839800a 0x20f619c84109077 0x168241fc29f0b1d 0x140c0304841858e) (w 0x1acc2bf45038a0a 0x5bc25948438bc2 0x171435e85e4908b 0x2126002884780a2))) (q (q (w 0x2136055884b815e 0x213e25484ab0031 0x2146254837d09f1 0x12f22e2c5c50009) (w 0x172c2f348538a26 0x17c62f885e780a2 0x13ec0f3838d00c1 0xabc281485589ea)) (q (w 0x2166232806090af 0x211e0028173108d 0x1242dc5e10cb1 0x128c2bd485d8b92) (w 0x218642d866290bf 0x12c4431c5db0cfd 0x219e19083b690cb 0x20ea434c6a10d11)))) (q (q (q (w 0x1ad241dc0cd0196 0x16aa435c67b0d8a 0x62436c5430b6a 0x16e42d5486f894e) (w 0x21ce107807890e3 0x1b04346c6d10d19 0x21de24c84e890eb 0x21e60c784d90995)) (q (w 0x13ea43dc49909d5 0xed4439487d8392 0x21fe0f681b890e7 0x172c2e4849b0009) (w 0x220e1e885769103 0x16ec442c43d0b0d 0x222624b84b2910f 0x1a0a445c3110969))) (q (q (w 0x170c2c1488d8da2 0x2246193834e911f 0x1b5231dc6b10c75 0x225633388938d72) (w 0xcac20283ab0975 0x19162ee8644912f 0x1852313c5e10c4d 0xc9425d46158d62)) (q (w 0x1adc35c869c9133 0x227644686b29137 0x1b44367489f8976 0x196a451c6b31143) (w 0x1a8432f48a58d8a 0x22a61fc88a78cfe 0x16fc2c348ab896a 0x17762ee8660915b))))) (q (q (q (q (w 0x106c209466187f2 0x175c34248af87c2 0x22ce21285889163 0x161a45ac4290b05) (w 0x1b1436148b7883e 0x164245dc6b51173 0xf3c1fc48bd852e 0x158200ec021003a)) (q (w 0x22fe36785e10d32 0x167a460c2ab0511 0xea42cf48c38a42 0x1afc30148c5880a) (w 0x168c1d585a08c07 0x23262708588918f 0x105a2ecc5d90d6d 0x142403048cb8672))) (q (q (w 0x233e362867a919b 0x161a1d0c3a10b3d 0x82c03c48d1884a 0x23560ca825a91a7) (w 0x168446bc8430d9d 0x236e19c84c691b3 0x132246ec5510b55 0x146c25e48df832a)) (q (w 0x125c25f48e1892e 0x239624b84ba91c7 0x20cc32e48e78a36 0x233628388cc91d3) (w 0x19e2475c8a91115 0x14bc2cf48ed9142 0x23c61b3844a91df 0x17e2479c3e90825)))) (q (q (q (w 0x19d42eac0690baa 0xe861cf83a08bf3 0x127c33ac3270975 0x16842ed86d691eb) (w 0x223433c48f78cfe 0x23ee21e858891f3 0x199a47ec6d10cc5 0x225420248ff8d72)) (q (w 0x240e16085a29203 0x21c2482c6c7107d 0x228436048718a6e 0x96a484c58d120f) (w 0x74379490b8302 0x243625184c68de7 0x1ad2487c2c10b41 0x66c12d4911914a))) (q (q (w 0x245619a84169227 0x190c2ed86bb0afd 0x190e35086428bb7 0x168a2ecc5d90afd) (w 0x1ad42bf491791ae 0x246e32d89198bae 0x246c00e491d87f2 0x247e0c6825a9237)) (q (w 0x1bba0c5c18b0355 0x21ac2bf491b9236 0x248626a856e90d7 0x131a491c5110b3d) (w 0x119c42c4925866e 0x1d64212849290b3 0xc72493c083010e 0x10943e949298726)))))) (q (q (q (q (q (w 0x664264492b8872 0x6540d641998a82 0xbe41c4831c925b 0xe2635e864685f3) (w 0x40c1b683691091 0x6dc224844701fe 0x229c1fa46478366 0x24c648c86c2925f)) (q (w 0x20d433e49338b1a 0xfda49bc4b1126b 0x1012365c6cb0bba 0x171c2e24939864e) (w 0x171e45484b08b8b 0xc4449dc86b0961 0x24fe18884b0927b 0x25061e780ad07ed))) (q (q (w 0x6ba2f2c5e500a1 0x250e042808109be 0x21404084dd035d 0x1d1c4158742928b) (w 0x1a0a4a3c26d04de 0x252625e88439086 0x1d544a289470ed5 0x12c44a187510622)) (q (w 0x19ec0b787630932 0x25160c089489287 0x6ba4a3c76b034e 0x2526042808109c2) (w 0x1d44188842f0ea9 0x20425889471292 0x144c33d816f010a 0x1d8c24c89430ece)))) (q (q (q (w 0x251e06284089287 0x5bc0428081035d 0x10c413487429293 0x136c3a8893f0eaa) (w 0x1d8433d84991292 0x10c62f8806884d3 0x172e2e5830b10b9 0x184c2e4c6bf0b91)) (q (w 0x6540d345f1800a 0x21404082690e96 0x250c3b0816f0ec6 0x217624c84b084d3) (w 0x9a43b584d9035d 0x21404089430ec2 0x8a42bb426982de 0x252605282469287))) (q (q (w 0x12644a5c3130961 0x253e18784b0929b 0x12fa4a8c5250979 0x24641344953864e) (w 0x20ce419867c9233 0x13643b388530ec1 0x69c0d7818109ba 0x1a924aac0850102)) (q (w 0xf4444183f910b6 0x255e419858e90b7 0x1daa4acc4250eb1 0x175c342891912aa) (w 0x1d8c24c816f04d2 0x246629284ba84d3 0x15ea2efc5df0c61 0xc444544631895a))))) (q (q (q (q (w 0x126425948a9927e 0x256e0cd84ce92ab 0x12644aec86b0965 0x25861e783f692bf) (w 0x16aa435c86b1115 0x14542cf49638a22 0x259e1e783f492cb 0x222a4b4c5110ad9)) (q (w 0x1d541e78311125e 0x126421c842f0ea2 0xfd24b5c2690ec6 0x218c49f496d8622) (w 0x1aca4b7c4990d76 0x3d4071497191fa 0x20c040806b0e22 0x9bc079874280d7))) (q (q (w 0x21ba4b9c0830102 0x21be38886dd094a 0xc44202886107e9 0x12b2430c3cf064e) (w 0x15da4bac013002a 0x9e24bbc5e10d4a 0x60c25e42938526 0x37405d4183892e)) (q (w 0x25e602986dd01b6 0x240a4bdc0db01e5 0x13ca4bec5e10d9e 0x25fe3b087630946) (w 0x139c28884f30ec5 0x15dc2cf8367092a 0x19b435286cf088e 0x260635c868689cf)))) (q (q (q (w 0x1ae431149838daa 0x22c645886a68c47 0x196e2eb865b12d9 0x167a3a6c2890e99) (w 0x13bc147498591ae 0x261e4ba857a89df 0x1d0c06d842101e5 0x204133826f0e96)) (q (w 0x12ac43e49898106 0x144c24f84ba90fb 0x20c040897a9317 0x261628d898492f7) (w 0x16424c6c9070b3d 0x1b042c6498f920e 0x1b4434c45e18bc2 0x1b024c8c6cf0d33))) (q (q (w 0x1b0c2c64993911a 0x178434145d78bae 0x160e21785828bc3 0x1d0c06980b900d5) (w 0x99c13789730e96 0x1b0e14c859080d7 0x1dba4cac42f0b0d 0x21d427549979266)) (q (w 0x26661f0883c90eb 0x1a2635086890975 0x266e19384050cd2 0x15fa4cec26f0e85) (w 0x11ac4cb489f913e 0x17ce2f98068933f 0x196e2bf865b0d69 0x9bc3a1843b0ea2))))))) (q (q (q (q (q (q (w 0x1d741eb899f0eaa 0xc9c480859e933f 0x9a44aa49a18a36 0x2392134c5470ec6) (w 0x9a43b089a3864e 0x131a134c5ab0a22 0x248c4b584a309b2 0x101443083210ec2)) (q (w 0x19fc134877308f6 0x1a8433186830d9e 0xfd432c865f0da2 0x10e43aa87510622) (w 0xf5c4cf876b085e 0x1682134c48d0eba 0x26743b54663857e 0x9a43ac8927084e))) (q (q (w 0xf842084269891a 0x249e2db84929247 0xfd2035c06b0e8d 0x124a488c57f1222) (w 0x1a8434f496b8b7e 0xae413a874c8d3f 0x139c22485a301ee 0x1ae4368866f0daa)) (q (w 0x1ad435b86b30d8a 0x9d62bf847b07ae 0xd9c288851b12fd 0x1b3c223859f12ca) (w 0x163436086d10cda 0x1d9c287877308f6 0x15402b85c30b76 0x1aa02ac3d70ede)))) (q (q (q (w 0x170c3b5826d1312 0x239c26c876080d7 0xf8420885890642 0x16ec02a87730eb2) (w 0x1ae434389970ed6 0x1ac3b3858d0d8e 0x21c041876f0926 0x1aa202ac2690eba)) (q (w 0x146c2bb859f1126 0x21a4334406b892e 0x156235805489cf 0x25cc07a89790e95) (w 0x1d64137874304ce 0x16543b9876b04ea 0x124c493896b0b2e 0x1d74134805508ee))) (q (q (w 0x20c040805300ae 0x15622d8053810e 0xff2134c2b90b41 0x1544cb42758622) (w 0x1a1e24b893e8cd3 0x16aa33dc6c50cf6 0x128c3b146b78a8e 0x1b3e28d85150ec2)) (q (w 0x26623a6c0b50489 0x17844734763883a 0xbfc0b284ac9127 0x91c2bd886f109e) (w 0x1b74388826b0e8e 0x25ec06e89790e86 0x115c21284130822 0x19a43b5805307d2))))) (q (q (q (q (w 0x1b3c2bd41658eb2 0x1682256c76707d2 0xb0425686cf9212 0x124c2e185bb0ee6) (w 0x1d2c3b780870106 0x19a43b5805302ca 0x13c422a41658eb2 0x19a44ac876a895b)) (q (w 0x1a2436b416582ca 0x14c22d81648cd3 0x19dc36c859e82cb 0x1ae433e46898cd6) (w 0x1c4645384b08db3 0x157c3a3c5d70d35 0xfd441a865c8eb3 0x213e1e788358622))) (q (q (w 0x1543b784570eaa 0x59426b875110df 0x1ae432e44d780a6 0x59443780528cbb) (w 0xd94199831c90df 0x21bc3a8843906c6 0x20436e805708ae 0x15e26b8053010e)) (q (w 0x1d9c0b283271125 0x135e02b87610ee6 0x1ae4183867d0961 0x163419086c706be) (w 0x135c3a884971126 0x16ec2e187730ece 0x1d840438081091a 0x19fc343408180ae)))) (q (q (q (w 0xc441fa865f0d42 0x124c21c875109af 0x20c3aa83cf0102 0x59402b8761010e) (w 0x125c25840578ede 0x14c22b80568103 0xb5412f405380aa 0x596060840880af)) (q (w 0x33c2fa86950c01 0x24cc3b5460180d2 0x14e02a876f00a6 0x15625d88f90961) (w 0x17ba33ec8650d55 0x22c425d45ef8d7a 0x202a33fc3270aee 0x220a35ec4970932))) (q (q (w 0x16ba33ec3110cfa 0xb5c2d646dd85ba 0xdc46947518a8a 0x1b4435289428eab) (w 0x1a9e35385768d4b 0x1f1a3b0c4dd0b09 0x4a405d4767852e 0x1823b5c2470486)) (q (w 0x1823b7c46f08e2 0x168a3b9c47508e6 0x25c42054865890a 0x97a437c3270afe) (w 0xb1c13c48838336 0x65412b48938452 0xa1c0918854914f 0x22e434d48b1851e)))))) (q (q (q (q (q (w 0x12f2469c5610b1e 0xf5c3f24927892e 0x256628889269287 0xd7a341c6990d05) (w 0xee618383210772 0xa1a34cc3e90af5 0x138445a496b8392 0x25ce2a385b0916b)) (q (w 0xd924bcc1d9050d 0x3143be497b807e 0x26260b3828692ff 0x2f24cbc16302fd) (w 0x101a05ec09b0242 0xa1a333c6b90cce 0xce44864999838e 0x26761908418921b))) (q (q (w 0x1a722e4c5c90009 0x12c24cfc5610bb2 0xf5c20249a58ae2 0x19cc2f549a788f6) (w 0x128c26745eb80a2 0x26ae0ee81cc9353 0xa1a2f7c5ef00d1 0x140403049ad8386)) (q (w 0xf5c3f149af89fe 0x1a3e362868e9363 0x3d24d9c47b0fc9 0x108c20849b5807e) (w 0x1a4e3508692936f 0xeda4dcc3e90821 0xfc1b149bb86f6 0x128c2a484f2937b)))) (q (q (q (w 0xd0426749bf86f6 0x270e02f82b69383 0xbe20ebc1d7043d 0x9405e42f98052) (w 0x5fe013817e817b 0xc6a18fc029063d 0xa418e431b8052 0x87e042821e863b)) (q (w 0x39205fc025017d 0xd407140e5806a 0x38601a80e081c7 0x21fa439c03910e5) (w 0xcc02041d183a2 0x20e04181508083 0xf2a05dc0250175 0xe41a24087810e))) (q (q (w 0xd1601c834682a3 0xd221a1c0390685 0xa449443478072 0x21604281d68693) (w 0xef20ebc1d9132d 0x6c01e43bd80fe 0xf625388788037 0xcba1ddc07f0775)) (q (w 0xc4196432f8062 0x61e0178186865b 0x33a0c4c02f0311 0x7c0ba40cf805a) (w 0x666253819882eb 0x20ea1e5c51311e9 0x125c02a483b805a 0x19f624c867c80ab))))) (q (q (q (q (w 0x122e6c5cd0009 0x174400245cf8b9e 0x162e980048ba3 0x1422e9c5e900a1) (w 0x17d403440518bda 0x1a62fb80688bd3 0x25a2f6c5fd012d 0x181c09c40978bf6)) (q (w 0x8ce31082328273 0xbd22fac63505e9 0x1aac2bb42f58c6e 0x17ee35485768bef) (w 0x15da2fec6ad0aed 0x1a8417a45778d5e 0x181e33b866a85eb 0x17b2310c6330c59))) (q (q (w 0x18cc09c45ed8c66 0x18b6368866c8273 0x19ba314c6c50c51 0x1b142fa46338d8a) (w 0x18d636286a68beb 0x17ea04bc6b9012d 0x1afc30545fb8d72 0x186e35f861a8c17)) (q (w 0x17fa31bc6bf0c91 0x1ac430645ff8d62 0x173635885cc8c1b 0x17a22e7c6950b9d) (w 0x19cc32645e98d2a 0x174633985d08c93 0x1862034c67300d1 0x18bc30846198c5e)))) (q (q (q (w 0x1631780048c23 0x62028c62f00a1 0x1c400c4035806a 0xce019801880e3) (w 0x6201bc0370031 0x1b400c40398072 0x1be037801880db 0x62317c72b0031)) (q (w 0x1c5400c464d8e5e 0x19b638c80188cd7 0x62337c71f0031 0x1cdc00c46738e7e) (w 0x1a5639d80188cef 0x62350c71b0031 0x1c9c00c46a78e46 0x6639980188d53))) (q (q (w 0x1e2006c00d00f1 0x4403c400f801e 0x1ec015801a8023 0x10601180408037) (w 0x75a03cc1fd0109 0x8c0194085804e 0x75e37c862e8067 0x19aa0fec6fd0c99)) (q (w 0x1b8c336462f8dbe 0x19ae376866e8c9b 0x19da336c70f0ce5 0x1c2c34a466f8e0e) (w 0x19de37386a08ce7 0x1aa234ac6f10d4d 0x1c0c00c46a18dea 0x13cc0ee84fa8033)))))))) (q (q (q (q (q (q (q (w 0x1aa61be83048d4f 0x1aae27986a70a1d 0x1ab601c8037099d 0x15ea357c0dd04b1) (w 0x12ac00c46b187ce 0x12a42bd46b98952 0x12ac2bd46bf87ca 0x9c01282468d8b)) (q (w 0x1bc616385a28da3 0x12c237cc9030f4d 0x217440d46fd8d7a 0x1c5628984e88e17) (w 0x1be438cc2bf0b45 0x1c6e24f89508df3 0x1c7e0e489af09e9 0x1c8e104820d02d9))) (q (q (w 0x18d2393c1c91161 0x192a395c6b5092e 0xc4c1fa472f8b9a 0xcbc002863c8e67) (w 0x1b4a31ec0310746 0x1b4c38c47378c6a 0x1a3432384ea8e77 0x88c31a473f8c5a)) (q (w 0x3400781d690f3 0x21220ebc75d0022 0x10dc2c3475d8206 0x22c6268858490ff) (w 0xf7c1ee81011071 0xf7e06d825887bb 0x1084494c0db0825 0x1cb4218495187c2)))) (q (q (q (w 0xf542e249978ebe 0x188436d49c587a6 0x272624d8370938f 0xda4e5c5030b31) (w 0x17ea4e6c011001a 0xf3c20349cf879e 0x274e18884b693a3 0x27324eac499102d)) (q (w 0x1ffa4ebc19b0682 0x59c0e549d9879e 0xf4c1ea85c893b7 0x220624e888093bb) (w 0x236a4efc4971115 0xc441a748db89a6 0x1e7428a879e93c3 0x120c48088ee93c7))) (q (q (w 0xea61d4840493cb 0xfda462c4831189 0x41a4f3c3d50156 0x149440741078c0a) (w 0x22c1ed84068c0b 0x101404880ce8117 0x3c33740918816 0xf6e48385a2819f)) (q (w 0xb2e16582c9106d 0xc6a205c19d099d 0x9fa1aac2f706aa 0x125c2fd49e9811a) (w 0x27b61e7840493d7 0x10124f7c8ff0819 0x19a447743d987b2 0xfd2192c52f064a))))) (q (q (q (q (w 0x8c413c466987a2 0x12ec2b8840491df 0x20f6211883c93e3 0x10224f9c5150b41) (w 0x21724fac031005a 0x148c2d049f78622 0x1fc03e856293f3 0x27f634f855e93f7)) (q (w 0x17ea4ffc8630bed 0x23b44b24a018932 0x19441dd4a0390ba 0xbf41d88342940b) (w 0x121e2fc8486940f 0x1b322fcc5dd0bf9 0x18b422346218c42 0x74c0dd4a098d82))) (q (q (w 0xf442244a0b82aa 0x1ec1a9874e8893 0x14d4264435380fe 0x3c0088034941b) (w 0x214e24f8852941f 0x20da508c1950355 0x382509c3a7026e 0x15442d84a158282)) (q (w 0x23843418560942f 0x1a0e28d81f703e2 0x125c2af834d126d 0xeea50cc7470a36) (w 0x194449b83a7070e 0x125c4fd855f0bde 0xc42d08683026e 0x24242cf83a71432)))) (q (q (q (w 0x1582341c7470a36 0x22e434e858f05ca 0x1a0c25d86851302 0x125c28d89090b42) (w 0xa8e151858e85cb 0x17ea341c171108d 0x12c23a3c49d044a 0x81c4d5484793fe)) (q (w 0x6e24d5c289051a 0xa3a0f9c1f302b6 0x17ea4ffc28903b6 0x1b642584a1987ae) (w 0xd1a50ec6c71437 0xacc030434785ee 0xcac41c4a1f8562 0x139c25f4a218652))) (q (q (w 0x2e412244e78812 0x28960b989549447 0x1b02513c14305bd 0x11ec4814a2992ee) (w 0x28b62b883f89457 0x1b9a517c26b0c5d 0x7fc10f46e784c2 0x8c01381ab035e)) (q (w 0x18240ba41ff80b2 0x10944564a31938a 0x28d6136864c9467 0x258251bc9310b1d) (w 0xe1c4b3411d823a 0x28ee2db85aa9473 0x28f629084830b49 0x1aca51fc3d107ed)))))) (q (q (q (q (q (w 0xa4451b4a4192ee 0x2916177836e9487 0x21ea4b8c9710811 0x231c2434a478a2a) (w 0xc2c2e64a498b46 0x293626c85889497 0x20fa527c5bd0b55 0xa3a1edc47b07b6)) (q (w 0xb8a528c1c705ae 0x18540c44a53841e 0x29560c984cc8313 0x1b9e37386d10dc5) (w 0x92252bc30b07e9 0xf5431a4a598556 0xb542d84a5b845a 0x36c21388f294bb))) (q (q (w 0x16c42b385ae94bf 0x2986100821e8acf 0x1b8a531c54d0b61 0x94013826d048e) (w 0x29961e784088dc7 0x9c508c4d91421 0x1bb2533c6e70046 0x125c46784e1127e)) (q (w 0x1c0048a6703fa 0x170c2c246ed8016 0x16bc2dc81fe94d3 0x19ac21c83608b73) (w 0x1c2048321064e 0xa4011800b0012 0x29a40ff4029879e 0x7fe37187070dda)))) (q (q (q (w 0x1bb612a843d01e1 0x1bd41e7832709cd 0x95c06080db0302 0x29ae24b86e704b2) (w 0x69c0d584dd14c1 0x1bb402c8023004e 0x9e37380250046 0x16e453584e10cd5)) (q (w 0x1b7c53381fd004e 0x1c1c368864d04d6 0x24003800b0dc6 0x238426e870280b3) (w 0x1bd453381fd0052 0x95c06080db0302 0x1c00586e704b2 0x1b8c38380270012))) (q (q (w 0x1c3c0ff86850cca 0x1b443268a2f00b2 0x9e0058009000e 0x21fc21b849101e9) (w 0x193451780250046 0x2c00480070da2 0x19bc3688a348047 0x1c01386950046)) (q (w 0x16ba003c00b0012 0x11ec2d140098b6a 0x8e2dd85868017 0x178c00d4025885e) (w 0x9e23d84068037 0x1682014c0c11215 0xf5c01340598a4a 0x7fe1728018804f))))) (q (q (q (q (w 0x27422dcc0df04bd 0xaf409c45e388fa 0x30c2f141398202 0x19360a884188bc7) (w 0x38a368c47b12c9 0x37c12c46df8282 0xc4c18586828dc7 0x121416285a48d07)) (q (w 0x128c2a384ce8dcf 0x1bd609281168ddb 0x15fa0ecc1d90395 0x1c1e24c87039482) (w 0x1aea387c47b0b3d 0x494145490b93fa 0x1c42b428b825a 0x140e003850290af))) (q (q (w 0x18242ac00710a9 0x1c42c4061800e 0x233600388cc90b3 0x26ba3b5c0070ed5) (w 0x1c3b749af800e 0x1dce00387728edf 0xe2356c0070d59 0x1c01b4039800e)) (q (w 0x1c60038070806f 0x1b201ac0070069 0x1c037406d800e 0x1c9e003872680df) (w 0x273238fc0070e3d 0x1c4eb49cd800e 0x272e00389ca93a3 0x287a4ebc007141d)))) (q (q (q (w 0xbb41ec4007800e 0x27f610b843087b3 0x276123809d0ed5 0x38a507c5130f39) (w 0x287e12b825b028a 0x3c008800d0c5d 0x8ac2e6462f8e86 0x4433b474394b6)) (q (w 0x1d2e3a5800f001a 0x1662517c1930991 0x11c43b788cd055a 0x47e08f8116919b) (w 0x28d61cb812d00c1 0x27c644688fd13e1 0x1820f8c1f113f1 0xaa403049f983ce))) (q (q (w 0x296e1218a41854e 0x91c121812913f1 0x299e0e484f893f3 0xa1a535c0150175) (w 0x185c0c34a6d8556 0xd8c1a3836494df 0x3cc04c80e4868f 0x173c1194a7181ea)) (q (w 0x173e06082588467 0x29ce1eb87370015 0xc7253ac2fb0635 0xf3c4cd42fb85f6) (w 0x29e64c084ba94ef 0xa3253dc16f12b9 0xbfc0a84a7d8226 0x91c04c876a94ff))))))) (q (q (q (q (q (q (w 0x2a0626c85848ed7 0x157a541c0ad1151 0x9221cfc39f0756 0x2312542c3ed0176) (w 0xea2462c8fd1142 0x121420343a98756 0xb342d04a878186 0xfbc2bd4a898a46)) (q (w 0x2a360b3828e9517 0x196a547c2d504b1 0xf3c4884a91879e 0x2a5610b85609527) (w 0x27f254bc2150ac1 0xc341fa49fd842a 0xa861508a369533 0x2a6e2d18133080d))) (q (q (w 0x2a761eb847b1271 0x90a54fc2fd02a1 0x12cc1488aa182de 0x2a9624c8aa38b1e) (w 0x2442553c2c50b45 0x26941fa4aa98626 0x125c46784b0934b 0x29ea556c6b51557)) (q (w 0x17c40c34aaf8932 0x12740a984b28be3 0x2ace0c682569563 0x269645288cf1349) (w 0x92255ac3e90831 0x2941254ab78172 0x2aee06d825a9573 0x259a55ec2d504ad)))) (q (q (q (w 0x9a412b4abf914a 0x273600789cc84d3 0x203a3aac0530ea9 0x3c3564ac1832a) (w 0x2b0e029800d0022 0x2b0a36fc09f0dbd 0x20d43d44925924a 0x3400881fc958b)) (q (w 0xd920fec053001e 0x2852563c361075a 0x58c0ec4a15813e 0x2a7e1d88a9e83b3) (w 0x299a4edc20513b5 0xc45094a678956 0x246624f89189427 0x265a31ec2f30c79))) (q (q (w 0xc451049978df6 0x7e00f86829443 0x155a341c5730e85 0x1bf22aac55500ee) (w 0xf84542455789ca 0x1d0e02989cc8dfb 0x1d0a4e6c0df0825 0x5144394a85841a)) (q (w 0x2b2e10081ac9593 0xd841b1838f0639 0x440068672863b 0x15621c7c053001e) (w 0x153c2d64acd841e 0x2b462a685aa959f 0xada567c2db159d 0x64412b4ad38252))))) (q (q (q (q (w 0xf4c0b8884a95ab 0x125c188893695af 0x1e7c507879a95b3 0x14c00689d6941f) (w 0x1e6c343879295b7 0x20fc3cf4add8f2a 0x16bc56485aa95bf 0x27c08a4ae180a6)) (q (w 0x1154092811495c7 0x2b9e0a282de95cb 0xe02574ca290b19 0xf3c26b4aeb8716) (w 0x2bbe193805495db 0x1c643c84af18622 0x2bd645c88bc95e7 0x2bde45e89070e31))) (q (q (w 0x163257cc15f0375 0xc4402a498d931a 0x2bee212841080ab 0x19a257ec18f0355) (w 0x241c45e4aff8cba 0x1b02581c6631603 0xb943cf497d92fa 0x25f64be858c960b)) (q (w 0x94a583c0d100d9 0x172a129c2c70452 0x51405145cb8462 0x2c2e32e89669613) (w 0x137c2b74b0d8d8e 0x2c3e2a185aa8adf 0x183e0ba85d10c1d 0x1e72395c72b0afd)))) (q (q (q (w 0xcd42084b118a4a 0x2b8e0a08ae29627 0x38a58ac5530b61 0x2c661a18b17802a) (w 0x97a58dc07300ee 0x3f42f64b1d81ba 0x3f62f385c90152 0x119423380071395)) (q (w 0x260c493446580a6 0x1822d2c5a50bcf 0x17b6029846908da 0xb5c14382090b61) (w 0x2c7e04c80e08413 0x104c1f083ed0175 0x4945714b1f963e 0xfa422a8ab51643))) (q (q (w 0x1322592c3b31647 0x14c12d84cb1592 0x14c28184f49593 0x2ca60f2824a964f) (w 0x4b415a4b2b83ce 0x288c1238b2d83c6 0x29060298a40965f 0x21e2498391010d)) (q (w 0x33a1c8c2c11041 0x1662067c0530022 0x2ca602980071652 0xd2597c0b9165d) (w 0xf941f3824702f2 0x108621084009663 0x117c0304b3387c2 0x1332231c05308c6)))))) (q (q (q (q (q (w 0x34008800f0072 0x133259ac0530e86 0x134c29f8b37866e 0xa1c0a186f49673) (w 0x14c42b46f5851a 0x140e029850290af 0x18242ac05310a9 0x14c439406180a6)) (q (w 0x106029804090e7 0x26ba42cc05310b1 0x14c3b749af80a6 0x1dce02987728edf) (w 0x32008c0530021 0x14c007400d80a6 0x1c9e0298726801f 0x274238fc0530e3d))) (q (q (w 0x14c4e549d180a6 0x275e02989d69397 0x2332003c053000d 0x14c52d48cd80a6) (w 0x27e602989f894b7 0x20f2029c0531469 0x228c3314a358af2 0x2cf628a88f69677)) (q (w 0x2cc259fc47b1335 0x63412d8a1f0172 0xf841f383e50d42 0x2d0613687969663) (w 0x1eb2598c3e11662 0x2cc61f08b3104ce 0x126443ac8750b1d 0x23362e088cc9687)))) (q (q (q (w 0x215c0f3838d0a1d 0x2d162bc887d09ea 0x182218c3690861 0x3a157c2af055a) (w 0xa5c51b41c5838a 0x2d1e0bc8242946f 0x2d263fc851b0fe9 0x8c414e829b1091)) (q (w 0xa7613f827b045e 0x53416e80d7028d 0x212616d8b14828f 0x287e50f818d006d) (w 0x1dda5a5c26f0f09 0x16225a6c26f04ce 0x16ba219c4e10866 0xab44d64b4f8b6e))) (q (q (w 0x107e20f8922935b 0x15fa5a8c0b70489 0x15b24b8c3cf12e2 0xfac20c4b538436) (w 0x15442a98ada96ab 0x22ee45d88bc96af 0xd25acc3ad0685 0x87a5adc4a7094a)) (q (w 0x87e0d681ab03be 0x10625aec2eb06e1 0x1a824e8c19d13a2 0x1a86008800d001e) (w 0x129c00785511381 0x3401c4b5f8336 0x1b25b0c33f0682 0x13145aa841907da))))) (q (q (q (q (w 0x2d5606f82dd1106 0x2b6a5b1c60d0ba5 0x2b6a5b2c53f0a82 0x10625b3c54b0a92) (w 0x19b25b4c0dd07da 0x2d6a336c00d0022 0xcfc2674b6b81ba 0x16e616e85b896db)) (q (w 0x13ca5b7c33f0071 0x35c12e4b7186fa 0x2cde2a88b3684bb 0x10745894b7389b6) (w 0x16ac16e88729627 0x36c21384170b5e 0x1886310827896eb 0x16c25bbc2990d86))) (q (q (w 0x2e42104b7985ba 0xc1c18887ab1662 0x1d7607f875c8843 0x9b45a684210f1d) (w 0x2cc605c8b328843 0x25da125c17d0495 0x8c42e64b338462 0x2bf60bc8afc96f7)) (q (w 0x259c1fa83d10fe5 0xac4284859896fb 0xff456b83f496ff 0x19b21fec88b13ce) (w 0x82c171466d801e 0x5140a0828e8417 0x2b5e1cb84f293cf 0x2e063d082670f1d)))) (q (q (q (w 0x20625c1c85d0fed 0x129c2bd4b8592be 0x203419387da970f 0x181630288169713) (w 0x203c02c88ed0aad 0xf3c3df48ed902e 0x127c3f34b8b8f82 0xf3c3fc4b8d8fd2)) (q (w 0x127c25e4b8f8fd6 0x1e741e587929723 0x20625c9c79b0f2e 0x254c3f04b9590ba) (w 0x4524a9c7ff1026 0xb943e44b978242 0x1d403b82e09733 0xb7416d800e9737))) (q (q (w 0x83c10384f4973b 0x2e861328788973f 0x207a5a6cb4d0f6e 0x99c3dc4ba39406) (w 0x17402f82b4974b 0x2ea6172881c974f 0x1f7a5d5c8331179 0x2ebe3f78bad927e)) (q (w 0x2e5a5d8c6c91179 0xfc40384b978136 0x22341e54bb387de 0x1ffc40987e10cf2) (w 0x2ed640d88210e16 0x9b45dbc2610f6d 0xd401b825a9773 0x206429288109777))))))))) (q (q (q (q (q (q (q (q (w 0x37419d8038977b 0x2efe209892315b6 0x1e82588cb110f35 0x2f063e588230d86) (w 0xb7a5e1c41b177d 0x88c1494bc580ee 0x2f1e3b5825a8527 0x2f263fc8b890819)) (q (w 0x2f2e3e2851b0f91 0x28524f1c9e30f49 0x2f3620c8411085a 0x203a4c1c98300b1) (w 0x2ea641288231752 0x1e7a5dbcbb70f41 0x29041244bcf84c2 0x4940a1811497a3))) (q (q (w 0x1fb44b387fa822b 0x218c2ee86bb0afe 0x24dc41141258d02 0x45608a845497a7) (w 0x2b8c22a497592ea 0x203c24b8bd297ab 0x2f5e10785aa97a7 0x1ff440883cb103d)) (q (w 0x1e7a5ecc8190fbe 0x1643f34b939726 0x1ff25edc7e90fe2 0x1825eec7ef079e) (w 0xdf408a4bdf88ba 0x2b6a08ac3ef002a 0x15344dd4be1828a 0x26e443985aa9377)))) (q (q (q (w 0x2a4c42e881697c7 0x1fa25c1c1251706 0x4960928b8310ba 0x2e0e40685251029) (w 0x2e0c28d85151015 0x2f9615f87c69707 0x97a5f3c3930635 0x275e00689d70e86)) (q (w 0x1ff440889390fbd 0x12ac0e084f897d3 0x12ac0e284f497d7 0x9f614c827c97db) (w 0x2e025f7c3cf108d 0xb943da4b819772 0x2fce0be824297e3 0x19b25facad513ad))) (q (q (w 0xe3c0fe800f03fe 0x26401a41ff801a 0x2fde11486348133 0x5d25fcc2290f6d) (w 0x65c12f4b6396c6 0x2fee13687a4832f 0x5b24ecc9d90fe1 0xafc3e24bfd83b6)) (q (w 0x1a8e32286a297ff 0x1ef204fc09f0069 0xa7c3c84c01857e 0x20fc3c84c03852e) (w 0x198a602c591052e 0x16ec2d74c078a36 0x1c403681fe9813 0x2a3412b4c0b80de))))) (q (q (q (q (w 0x303616087b6951b 0x2f42607c9570aad 0xa3a4bcca4112f2 0x1a3c2754bd18392) (w 0x304e16087b09823 0x209a1c8c3910f69 0x22fa60ac81f0a2a 0x208a45fc9650a2a)) (q (w 0x167a607c817181e 0x42c15b4c179706 0x30661e78938856f 0xe4260dc4991031) (w 0xa646074c1d85ca 0x307e3d088230f96 0x308601c8035082d 0x308e2d7848d1371))) (q (q (w 0x21e03a813d010d 0x115209ec29f0f41 0x30961f780110222 0x309e4078919102d) (w 0x6f401c833b1849 0xfa422a8113037e 0x30a62e6861c837b 0x19321bcc3790021)) (q (w 0x1062326c01115b6 0x11645ef4c2b953e 0x26665cf899897bf 0x2f7a067c00d019d) (w 0x30b60898b9f93fe 0x3a617c6490c3d 0x84614782110222 0x30c63ef83270ff9)))) (q (q (q (w 0x1682606cc0d1049 0x146c6094c339706 0x30d62d1859f0722 0xef2165c6370595) (w 0xef61a78351070e 0xa6614c822304ed 0xef62ea86570779 0x30de20c83590825)) (q (w 0xe9c34e89811231 0x128425d469d873e 0x30e606980348943 0x1efa61dc6930dad) (w 0x2c0c3e44c3d8cc6 0x4dc2434c3f903e 0x22e45524c41874e 0x175c35a4aa5919e))) (q (q (w 0x31161d28a449887 0x12c208ec11d0b21 0xa942c84c47860e 0xc401784be9893) (w 0x31360e180609897 0x1aa2627c94b0fdd 0x42c62646a98952 0x31465208289050e)) (q (w 0x28821cec39d0975 0xb440674c538462 0xcac25d4c5585a6 0x89c4254c578a5e) (w 0x1c9e25587269097 0x1c9c33784a916e1 0x3166292898c96e3 0x7a262dc80f102e)))))) (q (q (q (q (q (w 0x2f7c62ec1c302fa 0x87462e4c5f9482 0x68c52d4c5d854e 0x19aa0d1c45918be) (w 0x29f40b7817710d6 0x1e520bbca4303d2 0x290e0bb81e984da 0x2144521826d0f45)) (q (w 0x2f7c24b821d0386 0x5da0d1c4df0346 0x1ad445283f50ae2 0x8740e188510afe) (w 0x1f9c3eb88110622 0x5de26f81a317be 0x68e6168b090019 0x1fba0bbc45702ed))) (q (q (w 0x214640887df0d0e 0x1ad446788b90b1a 0x14042318a438afe 0x121a0bbc4df02ee) (w 0xeac298827f0262 0x54c0aa89270b3a 0x15d431488691462 0x2a4c48886b50d76)) (q (w 0x125c188886b0afe 0x20443ef87ef0f9a 0x163438487390eda 0x137c0bb81cf046a) (w 0xdf4353486b8882 0x24c44354b098952 0x15fc4d286b490d7 0x317e3ef87ef0622)))) (q (q (q (w 0x21ac62f89311809 0x21ae22b817709be 0x1ef43df86870f89 0x137c45d86b5119e) (w 0x41a0bbc57f02ee 0x9fc13b85e90236 0x554493859d0a62 0x15d41ea8a3102a6)) (q (w 0x1ad44678850820f 0x137c23181770afe 0x14045ef411b90d6 0xe06038838082ef) (w 0x3102428c2a717e5 0x137c521486b83ee 0x290e136879c9177 0xb1c0f981d30965))) (q (q (w 0x1854275815b030e 0x284c09b85f30c36 0x246402c81f7074e 0x1a3c43488a10e36) (w 0x1ad435d86b3119e 0x204440c8bbd0afe 0x1af449987390eda 0x140462e411b8236)) (q (w 0xff2509cbdf03a7 0x1b1c36c865d129e 0x1cd438281cf107e 0xc4440784970ed2) (w 0xff63d084df0fba 0x2f7a602c1f70b41 0x1fb44118a1307fa 0x22f43e543fd8236))))) (q (q (q (q (w 0xa7409881069427 0x554493859d0756 0xfd451883d302a6 0x2604313894f1116) (w 0x1b1c36086d90cba 0x1cd438284411426 0xc4440784970ed2 0x1f2c26f87dd0fda)) (q (w 0xff441181cf046a 0x1f2a083cbdf0236 0x2bc13a429d8d86 0xf4c0b885cd0ba6) (w 0x17ec4a7888b07aa 0xa7436386d90cba 0x1da43e58223092e 0xa8a13ac7050e6a))) (q (q (w 0x41c3d08275143a 0x1f743f6831107fa 0x208c407849709be 0x1c6a083c4570236) (w 0x19e4243888d03ee 0x155c57783a7026e 0x1cd4188805511da 0x203c40b85250ed2)) (q (w 0xa76428846284eb 0xa741d5cb030f95 0xa7640785251046 0x1a442f286d9129d) (w 0x7cc5a184eb054a 0x289441982a2854b 0x17bc30f82a487a7 0xe9c0fb813700d2)))) (q (q (q (w 0x1b4c613871b0b42 0x1c1413985d70d0a 0x125c3ee87690e6a 0x205c1e9880f0a4a) (w 0xe9c165836e854b 0x228461384e90b42 0x1b2436089810d26 0x1b0c18783090d8e)) (q (w 0x1e8415287cb183e 0x149413a87ed053a 0x208c24b8107102e 0x1cd43b4880f0fba) (w 0x41e26f84410236 0x46e4a785711531 0x9d626f867b0fb9 0x314427f8c2d16e1))) (q (q (w 0x167c2d185110572 0x1fb214ec2750da6 0xa743e5873b04ea 0xc8c2fa42758fda) (w 0xdcc31a82270b9a 0x17942e98389138a 0x252c1518c4902e2 0x125c46788b91116)) (q (w 0x5dc5b8429d8622 0x1f2a0bbc2b9185a 0x168c28881770e32 0x1e8414e86d30b3e) (w 0x1fb424b832504ea 0x1da440787dd1046 0x110445d87050e6a 0x5de272810709be))))))) (q (q (q (q (q (q (w 0x1ec3ab832706a1 0x115c0bb407b80fe 0x1f6449e87e882ef 0x235c35e859f0a4a) (w 0x1f5c49e87e684eb 0x137c22b86bd04ea 0x208a13ac177020e 0x41c0bb827518b6)) (q (w 0x7cc275410788b6 0x1d4c188835282ef 0xa7600980ba84eb 0x25da151c3cf0f55) (w 0x81c14442a58446 0x137c49e87e08597 0x115c24b87f1104a 0x1712083c1071026))) (q (q (w 0x1ff2187c9c51666 0x1fba191c7f905ca 0x2f7a1a8c7eb05ca 0x116452d436f82fa) (w 0x5f455c436f86de 0x1de445e878a8713 0x207c60387cc874f 0xb9445e87c887a7)) (q (w 0x1acc45c88a107a6 0x41c5d4857f0d6a 0x24cc40843d386de 0xf4e0838ba907a6) (w 0x167a1eac2e515bd 0x239c47085a110d6 0xf5440f876d0a36 0x22e443488a11896)))) (q (q (q (w 0x110435a86bb0d66 0x1dd21fec403092e 0xff42bf446384da 0x89442543fd9752) (w 0xf5431a876d0f46 0x258462588b9092e 0xc4c18588a510d2 0x2a4c35a86bb0042)) (q (w 0xff419183cf0afe 0x125c5d48bdf039e 0x9b43cf43d5820e 0x41c1ea835087fb) (w 0x9b43cd43d587a6 0x2ea41e983d509ff 0x5b21e9c457020e 0x7240b643d58956))) (q (q (w 0xfbc1f88a1e8aaf 0x17d64c288108ba7 0xf4c35a85d7104d 0x41e0838ba90afe) (w 0x26d21e9c2670f65 0x53e21d80b7029e 0x142a083c45b020d 0x243c3d3450b97e6)) (q (w 0x125c4ae46c38cc6 0x78c0f081a68e77 0x212e08980709067 0x125c444801f0961) (w 0x17662ec869090d7 0x22ee40d8aaf0485 0x2ac00f48ed8556 0x249c0f78560803f))))) (q (q (q (q (w 0x2ae434869f0a3e 0x30da49ec537149d 0x253e2158c2101aa 0x41a354c3ef0d51) (w 0x12b453e495d8b7a 0x1ba256c5790226 0x30aa4c2c2d70e4e 0x5140a18455186e)) (q (w 0x271616e838e936b 0x16b62a282db0b59 0x2c3c2a284230c99 0x16bc2d589b517c6) (w 0x258c4d1454587d2 0x20443ef87fd0c9b 0x15fc35d88691266 0x137c083895d0a8a))) (q (q (w 0x1f8c4d187d092c7 0x116c4b14a138fce 0x1d7c03d874e92c7 0x1d7e16d80ce80f7) (w 0xb7416d8b0f019d 0x17ec363858e943f 0x287c3db82291463 0x1fb41e78567052e)) (q (w 0x16f42a287fb08ae 0x1f2c4078497020e 0x2eda2a2c9631046 0x16d450f885916fe) (w 0x159c4b18545020e 0x25745874545820e 0x151416b82d9019e 0x1b1a2a2c963020e)))) (q (q (q (w 0x15142b3495d94f2 0x30b40364545820e 0x25043d1456785b2 0xe9c2c687ef0ffa) (w 0x15fc35a88a51172 0x9241ad80ed074f 0xedc2468491186e 0x16c2478ae3172e)) (q (w 0x7640e581db08aa 0x13cc27b85790956 0x153403b807509c6 0x151422b837b020e) (w 0x3b412483a68397 0x2b8c5cb81e703ca 0x11545ef845d0922 0xcd403a837b0af2))) (q (q (w 0xf044dd835906b6 0xe5c355845709c6 0xdec2a685450396 0xf3c35241cb820e) (w 0x1f343f787fd0f72 0xfa419a89b683b3 0x262c1b3886686b3 0x1aec347886910ee)) (q (w 0x20642bf85130d6a 0x72c499881f1022 0xd6e2a284e30782 0x61c1d3c6190c9d) (w 0x21dc1268a4502b6 0x214c43d80ab189e 0x204440c81d9172a 0x1a3c4348933103e)))))) (q (q (q (q (q (w 0x1ad435d86b3119e 0xd641ad85110afe 0xe640e586bd08ae 0x72e2a284e30882) (w 0x2b5a1adc1430b61 0x2fdc3da461986ee 0x51407946a5971e 0xb6c56d4867827e)) (q (w 0x258e43380f314e2 0x275c4dbc0d704b1 0x275e133874a9377 0x2e945bc82db071d) (w 0x95c3dc4a1f8b62 0x16a425e818104ce 0x204424b8a1f0a22 0x41c0e586bb10d2))) (q (q (w 0x2b6a0e5c57f1266 0x26d461b8873164a 0x1aaa50fc20f07d2 0x83c4e24a5b86f6) (w 0xe9c52249c58b5e 0x2ac4274824d030e 0x2e5459181d90156 0xe642a683b31032)) (q (w 0xc84493881f0882 0x125c43485110976 0x287e50f85ae874f 0x76253cc1d90d65) (w 0x1a3c62783a7138a 0x1ad435d86b3119e 0x125c2d58a1f0afe 0x72c22b89331022)))) (q (q (q (w 0x72e2a2810709c6 0x1c520ecc37b0d4d 0xcd44dc43a7893e 0x26e61da8b248e2b) (w 0x2f7a50fc48d11e5 0x3820ecc54d03b2 0x1cc2ac4a93884e 0xc140384a9980ea)) (q (w 0x2fca182c3b50766 0x1e6a2cbc8590b2e 0x2f5412c4aaf892e 0x2acc01a44ed89da) (w 0x26ec2e94ab984b2 0x116c0e549bb87d2 0x26d64da85b08397 0x2f1256bc2db0b61))) (q (q (w 0x18745054adf80ea 0xae404482990b9a 0x12ac25485b10cde 0xa6627287350e0a) (w 0x147e10a851f11a5 0x15ea4e7c9cf0ff5 0x26d406781eb0532 0x1fb418589cf06b2)) (q (w 0x1e84111817108ae 0x189c24b84e3020e 0x1b1c36c88890d82 0x208c40785450b1a) (w 0x30dc4a7876a8533 0x273c117860e86b3 0x1fb40e7830b06b2 0x19bc22b808917be))))) (q (q (q (q (w 0x1cd438284ab0952 0x5bc3e5849709c6 0x8d440786d91112 0xbc404a8c2886b3) (w 0x9dc2fd81551416 0x1edc11482bb04f2 0x15ea04ac7350e0a 0x2f4c363829906b2)) (q (w 0x151441187cb0b1a 0x1d7c2d842798396 0xaec310429996f2 0xbc61148297117a) (w 0x15e422786190d55 0xa645fc85fa86b3 0x22f40ec86c70c1f 0x15e41e687cb1046))) (q (q (w 0x203c24b810704f2 0x28ec08341d98396 0x89c5bb41d983b2 0x140ba82bd01f2) (w 0x193c30880510baa 0xe1c177839b148a 0x6dc444855f074e 0x85c36c869f0d26)) (q (w 0x1b2460788750a3e 0x22f414b88d30d8e 0x1da439a87051046 0x205c4078513092e) (w 0x20740ec8a3b00a3 0x15140e587cb0882 0x2bc00f40f9820e 0x766276857a803f)))) (q (q (q (w 0x33c16e8bdf00b6 0x26ec083854f0a9a 0x2224258809505ba 0x1b0428f86d90c4e) (w 0x208c45e82970d8e 0x125c2a287cb103a 0x153406784e5101e 0x72c07c81070a9e)) (q (w 0x33c16e81d8812b 0x2ee4233854f0a9a 0x72c07c81070f42 0x165c23240f9812a) (w 0x2faa07cc09501f2 0x19bc42c844f0a0a 0x25407c83ef07e2 0x116c02840958396))) (q (q (w 0x1f2c40e8441012a 0x1152028c5450396 0x3e650f80959642 0x16ac2d789b91599) (w 0x20ec07e88368397 0x12f40c1832b030a 0x21a4189830b0976 0xf3c2fb8577108e)) (q (w 0x1420ecc229092e 0x2c443d2427989ba 0x104454f809485df 0x1094227c3e911e6) (w 0x60415c825688cb 0x58401b446780b2 0x2940b788ea82c3 0x13b618882450486)))))))) (q (q (q (q (q (q (q (w 0x1a1a2a2c16f1291 0x172c25845779756 0x1b1c41b86d90bf6 0x22f4298852f090a) (w 0x1d943f58c3f15ee 0x1fe441087010e62 0x2e643e74597892e 0x211c11785968b97)) (q (w 0x1fac5c787db0622 0x172c02884e1092e 0x15dc3f0459784f2 0x172c2cb82e50fe2) (w 0x165e02884e104f2 0xb745428adb04b5 0x251c35286648c43 0x2e3c5c487870f6a))) (q (q (w 0x22f2352c7c90ff2 0x1d7e3df8a131326 0xa5c41dc21711a5 0x1d3c3e987a903b2) (w 0x15de2bb86eb0e3a 0x15dc3e08af10f79 0xb7c09786a50ebe 0x14442a7854d0c42)) (q (w 0x30242dd88870b56 0x9e424b84e10b2e 0xc445da457780a2 0x15ea352c7f10fc2) (w 0x221c56f85d312ea 0x16ec2d58acd0766 0x161a2e9c0511812 0x174c2cb475f8872)))) (q (q (q (w 0x1f7a2bbc2790aee 0x209c28d8af109c2 0x9e613c881f00a2 0x1444578875f0fbd) (w 0x1ff413c85bb0b56 0x9e602885770fde 0x15de3f883110fc1 0x9e402884e108c9)) (q (w 0xae44c1885284f3 0x165e12d82590302 0x16ac567854d0c41 0x206a42cc5af0ba7) (w 0x209a43acb830a26 0x2bc4469c81f0a36 0x1f6a475c7df0ffa 0x252625887eb0622))) (q (q (w 0x1fac3ed8b8300a9 0x1543f0494f9042 0xb9443a87f112eb 0x16ec570494f929e) (w 0x9e622b82789327 0x1f5c232884f0fe9 0x9e4408805109c2 0x1ec2028c2790fce)) (q (w 0x115c028427984c2 0x11962df875e80a3 0x1424dac1e50485 0x17e41fa405188b6) (w 0x1e5c57687928bf3 0x16224ddc79b0f2a 0x48405d4a13885a 0x21e436940bb8136))))) (q (q (q (q (w 0x1ed2566c7190243 0x1622571c78704ca 0x1442c24b118872 0x2c9624685889643) (w 0x1fc2590c0511642 0x264c57d435186a2 0x264e1f484250826 0x28a2599cadf0b61)) (q (w 0x9943ba4b71893e 0x1f8a5c4c26116ef 0x9943dd497f92fe 0x2e6635e8634972f) (w 0xafc33189c70525 0x14a40c28b90938f 0x1cae1e7872a9723 0x47a029c1e700a5))) (q (q (w 0xe14522411f8276 0x79e1c28c448277 0x2c4a1c2c4ab0e3d 0x129c4ad471f87c2) (w 0x9f6111827c92b7 0x261243ac4b910e9 0x17c4bc49858a9e 0x1886107862092f3)) (q (w 0x2d12522c05f1651 0x440ff4b138392 0x2ca61f08bc283ff 0x27925a2c3e1177d) (w 0x10843d6432b8656 0x68e08981a28843 0x1dba07ec9dd01f9 0x21d24eec5c116fe)))) (q (q (q (w 0xf4422548758aba 0x27960b988888897 0xa4a057c0af07ed 0xf244de4293857a) (w 0x144c3f442bd8876 0x26f6007869487ef 0x19aa5bfc26b0eed 0x19ae0068011001e)) (q (w 0x26f600680111379 0x1f32483c9070de1 0x16fc3b04bab8b96 0x2ede44a8c18976b) (w 0x1d825dfc2db15a9 0x10e446447618b86 0x2f165f887b89787 0x1c9a545c4a91515))) (q (q (w 0x168c2cf82b90a22 0x12a41be84fa97a7 0x71e2a781c7130a 0x23224c2c37d1849) (w 0x26142b3443f887e 0x159e0888bd100e6 0x71e0e3811314a1 0x6e22b3c2d90acd)) (q (w 0xb642d74a519852 0x128619484a097ab 0x1d2a5f5c9ff0399 0x15e3a18adb00ae) (w 0x29025f8cb0f071d 0xd443f34c0786ee 0x2c406880a286a3 0x12b4603845481a3)))))) (q (q (q (q (q (w 0x1732603c1130af2 0x8ac5254c0f845a 0x19742fd83f5045a 0x250632e89409497) (w 0x13b22d2c2b90b49 0x36c48f4c1f892e 0x80e10181ac923f 0x7fe16882d303fd)) (q (w 0x2462610ca1508a9 0xb4456a49839306 0x2bae5758454984b 0x9623a1c743043d) (w 0x284a613c25b0eaa 0x2f3422a44e189c2 0x2f3618182ff07d2 0x284a165c2cb0519))) (q (q (w 0x277c4084c2989ba 0x86c0c881ac93bf 0x10a621488c89857 0x30de01c80350831) (w 0x30fe02e805b0a1d 0x1e6c3d28b050f45 0x4441698b9e960b 0x1cc03a8984973f)) (q (w 0x30b45e8806c930b 0x20425e8c9850222 0x2f143d848eb91d6 0x98456e4c418f76) (w 0xa442c886c70db2 0x29f40d180b1188b 0x2f7c36281c31816 0x1d4039855b06b2)))) (q (q (q (w 0xd444758b9f1882 0x2fa627c45b130a 0x302c53e81a31482 0x11745ef86c50386) (w 0x2614627835908b2 0x1d4039855b08b6 0x68e5c1890e817f 0x1a942c686c11142)) (q (w 0x310447580bf06b3 0x2fe22d8b9f06a2 0x22e45ec883f1725 0x168436a86d31302) (w 0xdec0ff455b9706 0x302c0898c2d08aa 0x302a487ca8b0d8a 0x2b724c2c3f11566))) (q (q (w 0x1b4c36c88b9107e 0x1f8253ec5a10daa 0x2b7640987ff15e2 0x22e42c78291168d) (w 0x168453e8b9f8da6 0xdec27d851115ba 0x7244c282b903fe 0x243c2bc83f11816)) (q (w 0x116c1a888eb1516 0x1b7c247888483ff 0x11545fa8259076e 0x95a181c2ff0606) (w 0x2fc1818c0b02d2 0x7fc4c3845b0aaa 0xae436743038af6 0xd444758303076f))))) (q (q (q (q (w 0x7fc22d86a51706 0x11462288a8c8607 0xae42ad8b9f0b41 0xfbc1f88c0b08a2) (w 0x7fc3528b830606 0x7fe22d835111d6 0x1aac35483050689 0x12a41be8459063e)) (q (w 0x301c62243039816 0x1b14181857b095a 0x304a181c35111d6 0x22842d08305983a) (w 0xa4456e858f0d82 0xc7e393896b0a22 0x13ec58984530595 0x72418f8a5305c6))) (q (q (w 0x15e41f783f11816 0x31041a888eb0606 0x23ac0ff8c4106b2 0x2fe05f845b06a2) (w 0x7fe3c182e50f0d 0x1eb2181c3230fe9 0x98c3bd42a38546 0x2eac3e242638f52)) (q (w 0x1d8405f8b20863f 0xc8e26e888e817f 0x168a1a2c1e502fd 0x2ef453b4359931e) (w 0x114e110867e88a3 0x1c4205fcbc3017d 0x242461944ad892e 0x1a9624f84ea8ab7)))) (q (q (q (w 0x2042354c1ff0f15 0x29f202ac7df00aa 0x25d440946df860a 0x13ec28880550dbe) (w 0x1b144878c0b179a 0x6f422d83510642 0x2a7c22a811317be 0x2fc59083e915f6)) (q (w 0x2acc17f8bba837b 0x2ef402a46998d32 0xc142ad4055904e 0x1b7e4a78812860b) (w 0xc161a88055060a 0x2a7c22a81130d31 0x2bec19081bd060a 0x2fc590845b07d2))) (q (q (w 0x1542ad86de860b 0xc840de83050572 0x116c1a883e915f6 0x9846204055817e) (w 0xc161f4890f037b 0xa1c14781e1056d 0x138407041e18422 0x279c56d81e105a2)) (q (w 0xe42bd816b02d2 0xcc41828555130e 0x2bec5828055066a 0x116c1f484250826) (w 0xc8a02ac0bf1642 0x5ec01c4169884a 0x115452081130486 0x2bec54f845917be))))))) (q (q (q (q (q (q (w 0xbfc4648b2107d2 0x2bec0b480550af6 0x15605f83e9084a 0x2dfa05fcadb184d) (w 0xb544dd81699712 0x30244c9888506de 0x1d7c02a8b210b76 0x132a02ac0550b76)) (q (w 0x131a0b5c4c9076a 0x131a0f0c3b30762 0x1fa2108c4cb150a 0x3c61b42b78a2a) (w 0xe426543058022 0x30ec2d04037806e 0x145424c836f89d2 0x1d5443984c88997))) (q (q (w 0xfc401b42118422 0x6fc146403787de 0xecc1d8895a89c3 0x1a6602e89c28aab) (w 0x1e543ce89f70f25 0x13462688a688dbf 0x5aa15bc2b70fd5 0x2c942c2416b831e)) (q (w 0x1f82388c05509b2 0x1fc440d888f93ee 0x243e5f5828e91d7 0x3a4a7c2c10f71) (w 0x1cc48741998332 0x154419e84c692eb 0x261e16b8b14930b 0x1f624c9c54b09f5)))) (q (q (q (w 0x270e28a87f7109e 0x229a4f3c2650ef1 0x296a534c1951592 0x152c5174a778a92) (w 0x29f60f08454945f 0x2b2a545c0b30801 0x2a3656f82df0eaa 0x80e3a18a850405)) (q (w 0xde61bc85550701 0x2b921c0c195043d 0x12941a1437986f2 0x2a162a88b328aab) (w 0x293a4c2c4a51309 0x242c2bf4acb8a7a 0x13242aa84cc9217 0x20620c9c5530326))) (q (q (w 0x21dc3b3455590ee 0x22e434785550b1e 0xb7c54281928aab 0x2cd41d884cc8327) (w 0x16c40c982db032a 0x2a145b483788327 0x15b21bcc0770682 0x2a1610e81af03ca)) (q (w 0x6ba556caad0afd 0x1e2a56ec21d02fa 0x2a641ad4b1384de 0x2c86137877a86b7) (w 0x6a2592c567019d 0x163c3d14b3589b6 0xec417e8aea96d3 0x2bae47288108763))))) (q (q (q (q (w 0x203c24b895d0b19 0x2dfe01f8c2a92bb 0x11520cbc2db032d 0x65459b43b18762) (w 0x2e7e0c6825e966f 0x1dc4b984a30421 0xf2c3f3421180e6 0x2eae3f187eb0fa2)) (q (w 0x15fa52ac4db14a9 0xb43004a7994f2 0x206424f8a788c03 0x2f364fb87bc94f3) (w 0x24725f5c3110fb9 0x129c0b54bf58622 0x2dce0ca8b7282d7 0xc40168a650e49))) (q (q (w 0x157c51c89fc94cb 0x27f64fd801d0ac2 0x184c27581b5030d 0x25dc118822f0b92) (w 0x44416c82888c27 0x15e40c98094980f 0xb7446f8b7311aa 0x26dc3c141938b62)) (q (w 0x30760fe826f05ba 0x1c0a616c2dd136d 0x30de3e682291836 0x15a53cca791021) (w 0x93416a8a6317a2 0x128c16e8ac280af 0xc12531c9730a8e 0xec455a4305801a)))) (q (q (q (w 0x2b0e1f481450286 0x2c8a599c9b91665 0xfa41a0837906ea 0x2d542dc437580ea) (w 0x16e6303840886f3 0x29da17ec2fd0685 0x128c53189bf072e 0x29de51b87a6937f)) (q (w 0x28a2591c2670f72 0x8a45aac8bd0932 0x1edc3e58823079e 0x2c8c3f688170ff6) (w 0x16dc4c3855315ae 0x175c3dc4c3b88ae 0x16dc2bf86b504ce 0x29de1338a76988b))) (q (q (w 0x8843d084591481 0x163410486c7139e 0x127c3db84570fda 0x203c40b85b71046) (w 0x22f2104cc3b188a 0x1f2c1148a299452 0xf3c24f8209189f 0x1fec3db880f1046)) (q (w 0x16dc62287ed102e 0x2af2104cc3b08ae 0x82261dcad7041a 0x2a4c2084209977e) (w 0x262a549c3e9156a 0x25bc2bf4c518bc2 0x316e41e87df12df 0x2c4a61dcc3b1889)))))) (q (q (q (q (q (w 0x155435a4a5f94be 0x30ec57283670afe 0x2b5c288820d163a 0x16dc0398c4505b6) (w 0x10422aac20907d2 0x30ee1f483b1091a 0x1444611832112b9 0x208c16b89870b62)) (q (w 0x257610485b70aaa 0x2c741d3836715c9 0x2b5c58a820d101e 0x1b243db869305b6) (w 0x25743e588bd05e2 0x208c40e8c3b01ee 0x8241f48555102e 0x82603985bd0b6e))) (q (q (w 0x16ba106c5530b55 0x826104855597ae 0x2e924aec4db1759 0x51c58949878b6e) (w 0x29742a8838f0222 0x51e10489870b6e 0x261e1e78c370f71 0x1ad4467895d0325)) (q (w 0x2de41c78c1b0afe 0x115c3f787fd130e 0x64c2d488a68327 0x115c3f787fd130e) (w 0xfa462d41938b6e 0x1fbc10481470326 0x51e2db881908ae 0x18d4341861d02ed)))) (q (q (q (w 0x12f419483cf0d1e 0x2af43dc4177893e 0x1ce4384827302ee 0x1ad43fe87ef113e) (w 0x12f40c0869f152a 0x115c2bf86bb10d2 0x20644088513093e 0x99c3094177903e)) (q (w 0x21a425e81770f9a 0x1aec35983290d1e 0x15fc1e7889f0d6a 0x1c2422b87ef0ffa) (w 0x2044289849f0e72 0x308a0bbc81f1032 0x64e16a8a5d076a 0x297c59945a9974a))) (q (q (w 0x30ec1ad838f0b52 0x16f42db814702ee 0xb644c341478412 0x16ac2d7838f138a) (w 0x115c3fe87ef11ba 0x2fc22d4c177071f 0x51c22d85a917aa 0x2fc40bb45a98412)) (q (w 0xe3c2d48a790dba 0x8240a3845b08ae 0x109c16a8a1482ef 0x2f8c4dc8ab508aa) (w 0x2b0c18288730766 0x5dc1f485af0b56 0x301a0a3c209028e 0x51a0bbc58f0522))))) (q (q (q (q (w 0xeec2af41479266 0x285c16a8a92871f 0x9bc3bc45a98682 0x1a0e38a844e8c27) (w 0x308238ac2d50b5d 0x2fa439cab5084e 0x27dc3ee495d8dba 0x21ec0d8828e930f)) (q (w 0xb6408885b10a22 0x205c0bb86c90d26 0x16dc4118209019e 0x8a45004177828e) (w 0x1fb43fd83cf0f6e 0x205c22b88bd0d8e 0x26e60a385b71046 0x33c4dc82dd114d))) (q (q (w 0x51c0bb87cb0412 0x156424f860e9373 0x22f436389b9101e 0x1fec1e781770f96) (w 0x16f422b87ed0412 0x51c40b85b71046 0xbc444187b682ef 0x44455a87cb16de)) (q (w 0x3dc1ad8141021e 0x208c0bb8c3b1586 0x51c06785bd0b6e 0x2d5440b410f8412) (w 0x1edc114845b1046 0x43c36e8bd50f96 0x1fec1e78209019e 0x44622b81470fda)))) (q (q (q (w 0x43c0888ac30b5d 0x43e0a38209019e 0x208c26d884f0fb9 0x115c3f687fb0b6e) (w 0x261a0bbc1470223 0xbec363835d0db2 0x123c1d88a7d0b1a 0x2f7c089805f091a)) (q (w 0x205c3f68bb30cde 0x51c2db882308ae 0x26142a885b115be 0x43c0bb816b021e) (w 0x1b645b9898680bf 0xb543e588bd0d8e 0x1fb42a885b100be 0x16dc4118457021e))) (q (q (w 0x2ba202fc147102e 0x208a0b5c49f079e 0x51c2db81778b1a 0x1284397813a8413) (w 0x2a5452842fb8102 0x1b1c4c084a11722 0x1b2434986a50d3e 0xbec1d3435b8a26)) (q (w 0x1b2436c89810d26 0x30bc0dc435d8d8e 0x2040558a950276 0xe6422082730d3e) (w 0x57c36383a70db2 0x82436486930d4a 0x17c407816b0a26 0x20742db88230ff6)))))))))) (q (q (q (q (q (w 0x1fb440b810f0b7a 0xbea1d8c14708ae 0x57c1d887cb0462 0x260434983a70d4a) (w 0x82436386c90db2 0x144c1cc87350882 0x1fec02f880f02d6 0x16f440e85b71046)) (q (w 0x115c3f68817021e 0x203a02fc1470e0a 0x2a4c2d4832118a2 0x43c03a8b330226) (w 0x16dc41185bd103a 0x17c61d8147102e 0xdd4246868282bf 0x43c02f815f0326))) (q (q (w 0x116c0a3817680bf 0x8b4139873506b6 0x1fec407816b0456 0x17c22d882311ba) (w 0x115c3f68817021e 0x127c62781470e0a 0x205c22d8823101e 0xf3c087805f11ba)) (q (w 0x115c0a387ed0ff6 0xd720afc1470f6e 0x5ac45e8231045e 0x1fec0af87150f96) (w 0x1fb439a87050882 0x237440785130732 0x17c22d882308ae 0x57e0a38817021e)))) (q (q (q (w 0xecc1da871510e5 0x16bc2d581cb17c6 0x1d42ae815f07d2 0x57e087805f11ba) (w 0x51c0af8b0f1039 0x275a02fc05f021e 0x2c8c087c1c70ace 0x298a0a3c05f0b6e)) (q (w 0x2b5a0afc97305b6 0x57c60e416b8a9e 0x26dc3be417782d6 0x115c4de82dd04de) (w 0x30b43bf419382d6 0x5ac137872b0d42 0x251412b41938326 0x2fc5bc82dd0a22))) (q (q (w 0x5ac0bb81930ae6 0xc120bbc05f028e 0x5ac1f48a1f01be 0x17c0a381770327) (w 0x1154584884a828f 0x153443e8bb317be 0x1234077417786f6 0x2b9404a80b10922)) (q (w 0x1e8c3c58a5b0af2 0xdec2de826d04de 0x5dc03a854d08b2 0x17c0a389330b6e) (w 0x51e1e0897a812b 0x43a07cc3e901f1 0x2a7a02bc1c700ae 0x23cc55a84550846))))) (q (q (q (q (w 0x2c8c567895c821f 0x43a02bc45b00ae 0x155418281450286 0x15a087c3e90b5e) (w 0x254568805f012a 0x71c592405780be 0x174204ac05700be 0x282c1fd861f011a)) (q (w 0x9dc0ac85710936 0x197431384b70962 0x163c36386c10db2 0x84426d8beb05e2) (w 0x1fb439a870509ca 0x8a415d81eb052e 0x1f2c411805f08ae 0x56602b85b7012a))) (q (q (w 0xfc5f588910fb9 0x9943c48a8d0076 0x203c3db87ed0ff6 0xfc075844e8077) (w 0x287c1328a8d0f12 0x19040ac80510076 0x1cc2a785b115ea 0x1edc411845700be)) (q (w 0x15c2db80950f96 0x14602b81108077 0xdc35680d10f41 0x144264818f04c2) (w 0x128c06782650f12 0xec4b98a27022a 0x2543db805f0a8e 0x25cc5738a1f00ae)))) (q (q (q (w 0xde01d809500be 0x1da439a870503b1 0x2074288883b101e 0x2582028c12f052e) (w 0x3bc36380a50cba 0x16dc411848d117a 0x4fc13287890ff6 0x1fec02885b115ce)) (q (w 0x1f2c3db84570fda 0x208c01b803b019e 0x16f402b85b7012a 0x287c06c8ba0806f) (w 0x1edc01d80cf006e 0x55c629403780ae 0x1b1c44484bb139e 0x2ec42c7886310d2))) (q (q (w 0x1da438284970a3e 0x1fec4078297103a 0x64c28880cf025e 0xdc14c815f02d6) (w 0x115c2de87ed00be 0x16dc04a87cb1046 0x144411403780ae 0xb7422d87cb0f6e)) (w 0x153c29b80cf05b2 0x115c3f685ab0b5e 0x17c35b810f0ff6 0x1bc057006e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,139101912670389),(4,140204713058494),(5,1720444882751512638),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,26038435849),(14,186922815889413),(15,25692219556204164505796614),(17,17114800344),(18,17114800341),(19,1540300897656692758),(20,12281241623),(25,106663500726409),(26,106663500767378),(27,140204377333966),(28,109414427410578),(30,136904701427875),(32,13423018121),(41,1941693),(42,136904634491092),(43,140204377333881),(44,1720444883825385534),(47,140204377456859),(48,13691617436),(52,14942214005766452543494),(53,4685981958111276711986),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,16107577515),(61,1477307135977652241),(64,23891599428),(65,88521290514584),(66,12080996517),(67,9445813948410538221719),(69,1540282755445858323),(72,846835010684043062270151082008),(75,127242468005662085500534803),(76,106663500767381),(78,954879131627323544),(79,106663500800151),(85,233653805047855),(87,1531270608053510173),(93,116558635663509),(94,116560313409685),(95,113261980008606),(103,1117005968963780728),(112,819742003801809042),(113,963857191877664914),(114,963870386419851410),(124,1157545515187519674),(126,39556270272407705249198692711207071965139292962820),(131,1144050660432199899),(141,1603468390025502793),(142,14021056788617881100317),(143,119857573224594),(144,1724932538856071221),(146,1117021364811366468),(156,130869688371029469389119510),(157,1486237360290619461),(158,1116991672023973949),(163,8560262141533687939225),(167,110513066582169),(168,1035941177416278210),(176,106663836426386),(178,1540314091527749702),(180,100067638968373),(186,1315079681447600162),(187,1148547112294277307),(191,98967590576290),(193,1612349146650828835),(195,1324087980348203042),(196,1787985130246430754),(197,1044931331824574600),(203,1148518522038804630),(204,8892375605648972603550),(209,14094393464882962882615),(222,9372081028507381448757),(226,1058459173606678686),(232,1342104578082299938),(233,1085496715363393709),(235,981897980142665818),(240,1044962122311262411),(243,1486240109874995269),(244,116560313131092),(248,1720444884227596335),(249,1342104577746755623),(254,1035941175671111782),(255,8855473066866287550488),(257,8855513643248700866696),(261,1144019320927740062),(262,140754603008175),(271,1080991465596043400),(281,1338782651207984607975840436764676),(293,103366241132692),(297,11437553315291882373142),(302,855784545655709849),(305,900819991233364021),(308,1720475674110582894),(314,1477297239432437777),(316,126456051843125),(318,11585118260682169860122),(325,104466155389085),(329,1414162722144378906),(334,954852741670437013),(336,8389599277),(337,963886880704323638),(338,1860040527677186101),(343,139101912670395),(347,8855491114250145751124),(350,1085495067035615385),(357,103366643802266),(370,69827377897575),(375,9371999958213174616116),(376,68723436609562),(378,128451984265228652957433923),(380,14228742341),(382,963883583579685063),(385,9298240003518382465110),(391,8377598313280522735265044985069572),(397,112163609419970),(398,70125667485961969869537416),(399,9372081028507381481530),(401,16712081624),(402,4685936919366223913033),(405,572013783364026447),(406,12027664488512367419458),(407,12027736546106405347394),(417,963883583378350274),(418,130304208838818),(419,574473699433001613256558190728),(420,14228693186),(424,9372081028507381694548),(425,180333329285137),(426,128106796474565),(428,572025878461530172),(439,4685968449511686225982),(444,9408915964910835785887),(448,8855482117500010086536),(450,8892402629444485013660),(452,103366241132565),(455,111233572125530653159161928),(456,1144046258962169919),(462,13208364209366475874383),(463,202317723590735),(464,210015244394575),(467,1630365194696581194),(468,1540292101295194191),(469,9150422799918006468718),(475,105011884302446),(476,7969898738139854856261),(477,1513254010252525640),(478,54500619650197871383622213826284421126),(485,13208377722364716834889),(489,128655075254378),(490,1058439382061842595),(492,1540282755446251587),(493,4686035994709265465397),(494,15121652085187000624538223610226065412),(495,118210252169369),(507,8634031051746929598548),(510,131953475919984),(517,8781690634857772146863),(522,7969961829224420925593),(527,136903627808966),(528,6715159825669088124982),(532,16711868617),(536,145655974592827369775372087065332959723524),(537,16711852233),(543,16711753881),(548,1558297154224300058),(549,1558295504554115098),(552,343043510440451363050727603482562682069065),(553,272377942098592433878585499701),(561,98966248038424),(562,16980582601),(563,14094136700872076091431),(579,235235811468354868127023104006),(592,1612349146651091011),(598,22884966468),(613,572019282264277054),(616,16712081639),(619,56630553755721),(624,846779545894019226),(627,31133455808773400576704534),(630,6936790977129120153673),(631,8818602137952919707802),(639,126455917781094),(641,139104127639708),(645,8855504637148823781557),(655,563012082740985903),(674,12147007509),(683,8670987630974753603747),(685,8855491124145750515774),(695,9445818463005819084976),(699,1144030867007455301),(705,140754200363221),(715,6752183940748374007911),(722,7047228253789777281062),(726,1153061708514123951),(732,1932092074401251350),(738,14351864145614343290884),(739,441399498229973012),(740,14499438098204019703812),(741,9372026955617991974970),(742,14647012050793696116740),(743,12752183319),(744,14942159955973048942596),(745,1153061708111536311),(746,15089787958356128956422),(747,3416189),(748,2973817),(749,2695289),(750,3514709),(751,3547457),(752,2941053),(753,12617982821817884336153),(754,14315015698961427202052),(755,210563859537958),(756,14794640053176776130566),(757,14942204997467551956996),(758,1745068),(759,14351918195407746891782),(760,163424407381511107640194809860),(761,14610172612439680614406),(762,76170812710020874918305886),(763,233103042428978),(764,441399498229973042),(765,231453774987314),(766,235302065684530),(767,3252503),(768,193134968324319696343904960528),(769,3219739),(770,9150639029325103300719),(771,3514711),(773,3219749),(774,3252517),(776,3350821),(777,102264782921786),(778,3252519),(780,1071985919098839245),(781,3219755),(784,1148549310444986551),(785,3449143),(787,3383611),(788,3416379),(790,3383643),(791,927837191354384408),(792,1053968770736341154),(793,3416411),(794,229254751731762),(795,3219787),(797,3252551),(798,30830375736082308503060484),(801,3481929),(802,3514697),(803,57491281268285435705404506314727538692),(804,3318091),(806,13209021818475291271241),(813,66526158405705),(814,3449173),(816,1932090974889607188),(817,210015244632123),(819,1896067126008627222),(820,186923084324932),(821,927851486079336520),(822,1144027566728003710),(825,1135013769598091388),(826,13208364209366475923529),(827,873798394140835894),(829,229255087300681),(830,481935193612558386),(831,33249260510082084213694514),(835,195719982653513),(836,188574767890526),(838,3383659),(839,3416427),(841,3481963),(842,954869784503271508),(844,138552223965364),(846,4685981960310904053839),(847,3481969),(848,963883581633183830),(849,3023177),(850,1630363545429139498),(851,1071985919098699949),(852,9298240003514221715480),(853,76171182144862937689981130),(855,118210252169363),(856,15168348307),(860,1080993118420090992),(862,15705358435),(863,15772328131),(865,1720477324451766382),(866,15772303523),(869,209462670016532),(871,69827377872958),(872,14093884491596361850967),(876,3449189),(879,13135135739355661238324),(881,118210252169375),(883,1720444884026581023),(886,1148547113099509926),(888,1720444882952609847),(889,186931338715141),(890,981888085410529426),(892,1720477324451766366),(894,64987548177061670326337688),(897,66527030820914),(899,66527634800690),(901,1603421121025130564),(903,1720444884026613847),(904,16711901396),(906,140754602647735),(908,210015244501051),(909,1612358492768493606),(911,118211795869897),(913,1076484567500882083),(915,1071985916682657955),(921,186922681647181),(923,210563054059570),(925,8121016356),(927,562164749208792876486290386413402911195140),(929,8855482103755510628488),(931,231452701007907),(933,927841590474686518),(934,117110606307475),(936,1153061708514156719),(938,113262516822174),(940,68727060938832),(942,15121510078609214046209153087049875460),(943,17181909193),(944,2040049),(945,127008023158985),(947,1053944575775555645),(949,954862637811957911),(951,2072748),(953,16980287660),(1044,103366308167801),(1045,117110136406169),(1046,12148039828),(1047,7969952822025031950483),(1048,1044962122311188643),(1049,103915460018312),(1050,68725181661257),(1051,14462598659850004201478),(1052,1582191371073917402547305542893572),(1054,127008023134409),(1055,25502392373),(1056,1720444884026351671),(1057,2941049),(1058,23892107362),(1059,53881573244978),(1060,140203236188335),(1062,14124589081768713752801872549542674436),(1063,68725315903561),(1064,12550840493),(1065,1612350796187099174),(1066,8781708649255677542556),(1067,1139541013624758459),(1068,140754603040951),(1069,3615971712746970824724),(1070,23891632196),(1071,15772475602),(1072,463922444504834121),(1073,3481957),(1074,1720444882482872351),(1075,972882533544042632),(1076,3481959),(1077,881444440947231031134670422022),(1078,140204713058511),(1079,4464575988282216226838),(1080,140204444623083),(1082,1144042955796766823),(1083,199018987479114),(1084,1878054926186668085),(1085,199018987479082),(1087,140754200207513),(1088,1769969080590188548),(1090,17181909145),(1091,17114800281),(1092,23891599396),(1093,1603335349118509092),(1094,3383655),(1095,13135225804746172227669),(1097,11585127268431583174682),(1098,3137879),(1099,108211478892380371997573199),(1100,13208364209366475857993),(1101,3088753),(1102,3088743),(1103,544996034964373574),(1104,3383679),(1105,3137913),(1106,3416405),(1107,15503704247),(1108,441399498230013972),(1109,3615944689499939045396),(1110,16980582616),(1111,14430150806),(1112,140754200436967),(1113,16712007895),(1114,140754200223945),(1115,140754200223957),(1116,3416445),(1117,9371999935123497664633),(1118,25502392379),(1119,572019282264440880),(1120,1139515171880214682),(1121,1720444884227965007),(1122,1860056470931521615),(1123,210015244378174),(1124,16711876809),(1125,1040450275608436886),(1126,16980517051),(1127,3416421),(1128,17181909207),(1129,9372081028500267327591),(1130,15503646870),(1131,3137657),(1132,69827109437502),(1133,8892402627248079429833),(1134,140754603008207),(1135,1071984270166999223),(1136,1612358493171146790),(1137,196819494158374),(1138,196819964190790),(1139,1612358493171146822),(1140,3121493),(1141,13135225823443642024062),(1142,76776124651975378916589689),(1143,11584834534455803854867),(1144,1558357077607989274),(1146,13208364211565834723401),(1147,196271349284926),(1148,2941285),(1149,16712007833),(1150,3383639),(1151,3449175),(1152,1724930340168548422),(1153,210015244501047),(1154,28186746933),(1155,1715941283325239351),(1156,3137661),(1157,66528037683280),(1158,8781708652557031366857),(1159,8633932013241286017178),(1160,66526158405700),(1161,127005875265686),(1162,972895730905194646),(1163,69827109306430),(1164,1612358492768493638),(1165,116556353429509),(1166,544982289659494420),(1167,118209782243481),(1168,9445818463007362646192),(1169,118761685950662),(1170,71939646596776409353797790),(1171,196819964190758),(1172,972895731106373785),(1173,136903760986184),(1174,1044962119425327240),(1175,196268530483268),(1176,3121273),(1177,1024121),(1178,2924669),(1179,8389410884),(1180,12618036868861838114889),(1181,8120975428),(1182,17114734827),(1183,195719647109193),(1184,1896063277583474713),(1185,981901272838471763),(1187,12617964804669589348377),(1188,13135162760953424904290),(1189,195719647109197),(1190,195720251088973),(1191,1135007170179334207),(1192,118211795673241),(1193,886441843404343959966637113382),(1194,23891632164),(1195,23958888508),(1196,196828621234214),(1197,1071983718196240547),(1199,8121049124),(1200,186922815889428),(1201,631414709925937440259013025928),(1202,1720444884228071518),(1203,186922815889476),(1204,8892393620597372223599),(1205,1058450378654703779),(1206,186922681647177),(1207,66527634825289),(1208,544983389372465174),(1209,140203505017022),(1210,8633932013240480686234),(1211,227055728476210),(1212,855786745685713044),(1214,69827377741879),(1215,7896161310237211942935),(1216,3449191),(1217,572015983460925502),(1220,855787295844130979),(1221,1612350796187099206),(1222,69827377872990),(1223,25703718972),(1224,3137905),(1225,8671010170415783207082),(1226,17181909205),(1227,569483248557709473859642834972),(1228,8707921672960772366511),(1229,33249260510085932840009801),(1230,118211594076231),(1231,66528037683248),(1232,38387564200847579160395849),(1233,1612349146651091017),(1234,27985092676),(1235,1540300897656692806),(1236,1071985919434211494),(1237,8744810636617775857818),(1238,1139539911093215405),(1239,132507057873052),(1240,963886874597425235),(1241,8043735249083731468372),(1242,130304745840813),(1243,104465886863513),(1245,8486466160788306821172),(1247,631425591217675290137868034222),(1248,8781690634858913194150),(1249,579420623296177006677194563669),(1251,572017629775437850),(1252,12175328524639866028107),(1253,1153060608599883932),(1254,972895731106373791),(1255,127248593063336578107744306),(1256,69823399128553068216696982),(1257,195718774595620),(1258,136355146301539),(1260,1144031967324389459),(1261,102266125508775),(1262,16980517045),(1263,107603696140611235883851812),(1264,1477227411921223688),(1265,9372026982009962094644),(1266,195719982391341),(1267,102264782405687),(1268,94902964501753398823133203),(1269,231454110531634),(1270,1540282755446382662),(1271,15532581896262674595862),(1272,15237506057474258165830),(1273,1720444884228071486),(1274,188022327492615),(1275,195720251088969),(1276,130305819582628),(1277,202317723713553),(1278,61151384105179069270170928944595042310),(1279,104466155413658),(1281,572019282264440900),(1282,1747441190875791432),(1283,117661368910023),(1284,1715923141182242890),(1285,1342130966160039973),(1286,8892389116999288766630),(1287,8855491124149307170868),(1288,1121523313090527368),(1289,136904768675993),(1292,1896069325300359218),(1293,28253634628),(1294,25569280068),(1296,2089303612203088261587729672962052),(1297,117110606307481),(1298,195720250826797),(1300,563003834994483250),(1301,1720444882751512631),(1302,1531278304836354068),(1303,1058473471284887727),(1304,563003834994491442),(1305,16980582615),(1306,127008828481737),(1307,8389599291),(1308,1531271707766693965),(1309,17114833134),(1310,14093884491595019575358),(1311,186923084324884),(1312,112162871140533),(1313,128654941036650),(1314,1153060604975882388),(1315,1630372891680661546),(1316,7748194932568920649095976520384518),(1317,1042465502581831632909718568964),(1318,16711999704),(1319,17114734830),(1321,1144045709810909342),(1322,1071983718397690031),(1323,186922681647171),(1324,1139513522209980564),(1325,623994324130717185557332091084),(1326,140203705983159),(1328,131954214576300),(1330,188030850342919),(1331,1062978718233223331),(1332,127558852821175),(1333,954870333856481429),(1334,1139515171880214698),(1335,1819483939358957602),(1336,65289890285396626838331528),(1337,4685914397519326462002),(1338,124808261599429),(1339,102266796220537),(1341,11073953890),(1343,1035952722691031239),(1344,17181909223),(1345,3615944689500274728985),(1346,8892402627796626940040),(1347,12618144951404268347417),(1348,1720444884227645487),(1349,7969952822025031721107),(1351,140200283398294),(1352,66526292648009),(1354,202317723713581),(1355,202317723713583),(1356,1080995317913796767),(1357,115465033918152339079446559),(1358,12618144960200965808201),(1359,126457461932231),(1360,12617949221),(1361,1711563583618261090),(1362,229260322119787),(1363,210015244501023),(1364,66526158405709),(1365,27985240132),(1366,8121016388),(1367,126455917600820),(1368,23891075107),(1369,12752183459),(1371,959370086870974617),(1372,106665380077714),(1373,118209782268057),(1374,140200283398310),(1375,229254013558852),(1376,1116993324109987942),(1378,7379517353341183737910),(1379,8560262141533687939208),(1380,8560329705972787765414),(1381,17114734823),(1382,4685914399168258334773),(1384,140754603040975),(1385,1135011022027194517),(1386,12752183471),(1388,68726389645385),(1389,113261375897751),(1390,1085495065693233288),(1392,140754602746007),(1393,131953610391664),(1396,68726054076466),(1397,13209003790334295916614),(1398,56630687998025),(1399,495452589698654276),(1400,495452589698752585),(1401,14094150240809358442548),(1402,27985420347),(1403,69827377741883),(1404,10994736877532027912235),(1405,136903627784390),(1406,1044962119291003016),(1407,231453305249860),(1408,25703718971),(1409,69827377872955),(1410,9372081028507381432372),(1411,873787398823288983),(1413,231453036814404),(1414,209462804258884),(1415,140754603090127),(1416,16712007881),(1419,963877533245440151),(1420,64685132308770366667554967),(1421,7896107292886314451095),(1423,65289927178883674611581077),(1424,109961364316232),(1427,9335124487216131555484),(1428,7933059319032729321630),(1429,130304276013204),(1430,138551150198949),(1431,1135024216569454745),(1432,968391031027835033),(1434,1040442026653696164),(1435,9408884439712907468983),(1436,1085494517682479270),(1437,207266465562683),(1438,1607854893543809086),(1439,314470019238996674107950121033),(1440,117659824758870),(1441,563010433741979690),(1442,65289927318509008163455134),(1443,12617949347),(1444,8855473100951147896918),(1445,128653061988458),(1446,16644489368),(1447,17114833086),(1448,103366241001625),(1449,8892402629997261095087),(1451,1148549312122437783),(1452,963885232645791938),(1453,127008827957394),(1454,12175729348854992699467),(1455,77077544364569200577241246),(1456,8523364145386782736542),(1457,188182603630512922330168164356),(1458,1085498917339250839),(1459,1076489519061254295),(1460,1711506408945975348),(1461,1040456322922242199),(1462,8781690634858913095846),(1464,1715930288813129778),(1466,1153061706769293465),(1467,98966247497780),(1469,119988322832710093093519364),(1470,1531343734435389508),(1471,8892375589154754781337),(1472,16644489396),(1473,1080992568865448047),(1474,1135035757280305188),(1475,15503868067),(1476,12080840759),(1477,963886880972759098),(1478,1053968770869780564),(1479,1080981572541087827),(1480,1612347497383387183),(1481,886437612311621326649788104756),(1482,1603420021513486404),(1483,139650191573017),(1484,1878129702909657138),(1485,139651869827258),(1486,1148531167496429731),(1487,104465886896278),(1489,76171181644902348169658436),(1491,138552223965370),(1492,9372081032906099441784),(1493,886437612163975315366561538132),(1495,13135216804148953448546),(1498,16980582641),(1499,14130669882906021371977),(1500,16644489269),(1501,106664910143634),(1502,9298212981914779746415),(1503,17114259631),(1504,14020660539477282160760),(1505,2040009),(1506,9298239977124264730678),(1507,7822243745501602414744),(1508,6937178365188859002608141187301398),(1509,8855473085557985108026),(1510,13134982602668437577786),(1511,131953475846199),(1512,1058466321707524255),(1513,14094370921041806483550),(1516,886441239310459122617369034876),(1517,115461787773155301506318398),(1518,1135024768069632083),(1519,1794220),(1520,113262516879511),(1522,1053944575909773375),(1523,13423386818),(1524,846827157684301983855143534674),(1525,1117002666804420677),(1526,8781713157804248031390),(1527,441400597942927410),(1529,12617949357),(1530,544982289659535380),(1531,1878054926186668087),(1532,1116992771199557683),(1533,139650057355385),(1534,8338779596765187571875),(1535,1035930177400258623),(1536,900822188578897983),(1537,102266662002749),(1538,1720444884026253351),(1540,17114800318),(1541,76776087785532469634416786),(1542,1144050657008746559),(1543,119988322814695694584037380),(1544,1878061524934475818),(1545,1035927978377003071),(1546,9372081028500267327595),(1547,14094393464882962882654),(1548,12618036868861838139465),(1549,138554169589859),(1551,6936790979877899223113),(1554,12550856879),(1555,113261979877526),(1556,136905372655769),(1557,1085495065827467400),(1558,140200014766233),(1560,9298122893429356421191),(1561,14094393464882962882622),(1562,115461787800176897257627742),(1564,873798943896707223),(1566,14094267337698205089876),(1567,138554573168797),(1568,9372081028507381448758),(1569,3088509),(1571,23892369506),(1572,208915598319645),(1573,196819494387719),(1574,1058458075168858268),(1578,9150512907099087233144),(1579,13208440770560141221967),(1580,572025879334281310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476098,get4 s2476098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d416f85bd137d 0x28ec03b85ab0b62 0x17c01b81770a9a 0x9ec30f8af88077) (w 0x2f7c07b85d1039e 0x55c22a830b0462 0x22242bc84b10bf6 0x203c52d84970a3e)) (q (w 0x1b0436c86270076 0xa5c45e83cf0d8e 0x16f407c881d0ff6 0x116441185ab0572) (w 0x5dc51d85b10f96 0x1fb401b854d06f6 0x139402b87050e6a 0x15201bc45700be))) (q (q (w 0x115c01b85bb1502 0xee5f587ec806f 0xeec0ba86110cad 0x15e1cd84e880a3) (w 0x15202fc51510ed 0x11bc0034095949a 0x3be2df80d18b32 0x6aa07cc3d11011)) (q (w 0x394087c179031a 0xc0c3ff40e5806a 0x39419a831c8223 0x5c0bc818b001e) (w 0xf441e787f281cb 0x41e01b8106822b 0x20744078853102d 0x15fc44e88e282b3)))) (q (q (q (w 0x5ae2a283f882bf 0x128c0bbc4d914d1 0x1664156876e8317 0xfac0b082428327) (w 0x2ac40ea8b62838f 0xcb20e5c8890ac2 0x14143b741d985da 0x8262df888483d7)) (q (w 0x126c0b9884d07f1 0x12c425b8571093a 0x1dc439e870d0236 0x15dc3f8865d0db2) (w 0x2864404411b8696 0x10dc1f38a8a82e7 0x9ee5f980608423 0xa664ff8ad30511))) (q (q (w 0xb7e41388d30b3d 0x1f7a176c1151285 0x4543f142fb8622 0x50c52942ed85da) (w 0xbb2182c28d050e 0x2b6a18ec9d9006e 0x2afc332435b9672 0x1b0445086f886bb)) (q (w 0xa3c154811686eb 0xdee0b382e31312 0x112c22483a506e1 0x20a001c003011a) (w 0x29a2041c493024e 0xec626c88d516d6 0xd2227c8e9107d 0xd606c80d50332))))) (q (q (q (q (w 0x115617d8669100d 0x36406a80e50071 0x69a072c42b007e 0x232a042c08500f2) (w 0x70c593448d8846 0x170c2c1448f80b6 0xe456d84168923 0x10940078011001a)) (q (w 0x132623d89a08073 0x640fe805503ae 0xf3c21c866b0ec2 0x44006842f0d2a) (w 0x141601c86a1001e 0x1a22264c3d70991 0x199229bc02708f6 0xc9c18889471556))) (q (q (w 0x309c3a58a8103fa 0x16ec01c86a115b6 0x1a8401b81d707ae 0x3421786950072) (w 0x10f4317800f0022 0xe601184390cd6 0xcc3a184d91815 0x1d84008800f001a)) (q (w 0x161a019c58b0072 0x16fc01c866d0a0a 0x3c00680330ce6 0x19cc2df8a810022) (w 0x3c00680110066 0xf2426f83628067 0xcc13380ce8073 0x10141798370819f)))) (q (q (q (w 0x75e1eb847b088e 0x19da0c9c1eb0325 0x3c00680cf017e 0x16dc068400d8022) (w 0x461588598801f 0x2fe3bd82650f51 0x912067c86705c5 0x77403080d18256)) (q (w 0xaac2cc83970dea 0x26ac04d8a448257 0x4c06889cb00c2 0x3461558599072e) (w 0x4ac0eec4610e21 0xfac20940d181a2 0x3462df80d08257 0xb8a0f5c3110ef5))) (q (q (w 0xfdc3f541fd80ee 0x141623889ca87ef 0x2cfa2a2c2dd0019 0x2b44006455587a2) (w 0x159e1eb867e8ab3 0x7ee2cf81fb0b45 0xb6c16e8b370019 0x39619880e48ae3)) (q (w 0xad22c1c9eb0da9 0x240400545a9816e 0x2254013460f88f6 0xf4457446118016) (w 0x10ec01f80388c5f 0x3ae07580408caf 0x19ae3d882650f05 0x201a336c4a31419)))))) (q (q (q (q (q (w 0x14fc006466f88f6 0x135433645418a82 0x1634413466d832a 0x163423d89068ce7) (w 0x1c4037800c8cef 0xf5c307406d80da 0x1c628a881c80df 0x1b2307c2b9122d)) (q (w 0x321f7c3f107de 0x1b21f8c5490a96 0x20922a5c31b105e 0x80a1d5c8230756) (w 0x2c3a101c21f00e6 0xb242d0467f8b7a 0x72414642c98a62 0x2f605e82988d07))) (q (q (w 0xae45dd80d304b1 0xa6635f85a317a6 0x3d434c811f0511 0xb7c40840bd817a) (w 0x163c33386c681eb 0x2f4121829101ea 0x6840cf83030d56 0x1b4254857b0602)) (q (w 0xf7c06080d305da 0xae4288825704b2 0x1542d1859f17a6 0x23ec21e85c30532) (w 0x2a7205ec5c3182e 0x50c17140f5912a 0x1f5a08fc28d050e 0x6863ed87df05ca)))) (q (q (q (w 0xae416083df1789 0x286c36a42998b42 0x204428d84970532 0x16fc41381110f16) (w 0x2934188855d0b76 0xb7e237850a8533 0xb7a171c2650ef5 0x16bc310854d00a6)) (q (w 0x1dba16fc0ef1476 0x26d4008430182fa 0x142e2c0876f0562 0x7420e5c9e50395) (w 0xdc445f887b0c8e 0xe8c2e6861d0c96 0x112422389fb0126 0x1b5c319868f0d3e))) (q (q (w 0x312c2cf815d0da6 0x238428d88e70bf6 0xc4c010898107a2 0x1b2010c4970616) (w 0xdfa049c3ed07d6 0xe3627a84fb071a 0x16062bc83eb07d2 0x270205dc0bb0489)) (q (w 0xecc27c46218a92 0x192e2bc864789ea 0x7f2333c47b12f9 0x263c2d041fd80ea) (w 0x1a5606286108d13 0xe7628e839d0abd 0x1632350c4db1621 0x14ec00646ad9412))))) (q (q (q (q (w 0xd142b6453b8a72 0x86c6158b3506ae 0x13542668b39001a 0x5fc0d5421b832a) (w 0x86c5ac8041150a 0x129c26680dd01a6 0x5145648b6516b6 0x65426a88a711aa)) (q (w 0x86e2dc85fc81a7 0x1f8a1a2c4d91425 0x16ec46845b98992 0x141402980ee8d6f) (w 0x165e060859681df 0x1f6c3ec8c0113e5 0x1fe423d87188dbb 0x1bd641087c91006))) (q (q (w 0xfe20f5c1eb0ef9 0x19e432c888b0482 0x12040f346f992ee 0x6e430f864900d2) (w 0x27dc3ca4649874a 0x9943c7472b8f26 0x11ec400472f8eea 0x3e43f847438fea)) (q (w 0x1f3c11187a481f3 0x1ef426b87be8e97 0x28c036482f8f8a 0x242d685448147) (w 0xf5c404400990da 0xf443e845ad8ffe 0x88c2fe483b8faa 0x102c17e89928bfb)))) (q (q (q (w 0x10c2103c4a3040e 0xd044ad440b86d6 0x153c0064431973a 0x7142c0454d8a9a) (w 0x5a43c741c58126 0x1d404141699712 0x1e321d6c151075a 0x2c14135854f8d52)) (q (w 0x23442e185bf0d53 0x15e40bb484b8d6e 0x2932425c84b02ef 0x6f4582484d884a) (w 0x21c07041bd8d6e 0x6f42df83ad082e 0x10941f683eb09ba 0x21e459884d1096))) (q (q (w 0x24c01e840f1499 0x3860fe8580807b 0xd143cd891f04f1 0x16820dec0870126) (w 0x88428d82c10b06 0x1f8408d8904868b 0x16ec5828345104e 0x10b42ae84b90b0e)) (q (w 0x6f41e683e1010e 0x46c10480868237 0x16fc2dd8c408237 0x10b40498587123e) (w 0x12e4043855d0236 0x247c049411b837a 0x30a43da41bd810e 0xd1608d81bd010e))))))) (q (q (q (q (q (q (w 0x46c5e78c29010d 0xb640064087868a 0x16bc46e820d0237 0x1294253806c841b) (w 0xeb621c8040868b 0x103e3c582650f71 0x5fa2c0c26b0ef9 0x5fe508892d03be)) (q (w 0x5fa2c1c43d1499 0x1d341a2417f89b2 0x12de4ab84b6868b 0x162235bc42f1499) (w 0x115c388474d885e 0x214e21689289097 0x36c42989130125 0x21ce13087b490db))) (q (q (w 0x1dca23ac4751395 0x24a2156c475055a 0x27bc36a447587c2 0xae412d800b0182) (w 0xf9400c8ab3031a 0xc9c23d83d70af6 0x200c35c84750ff2 0x1f6c40684570422)) (q (w 0x22142dd8821086e 0x1a0a3b9c43f0b06 0x35c2e58815022e 0xae412d8acd1306) (w 0x1a64559818d0f3e 0x20b4193847b00ba 0x1fe4401831b0032 0xf9c1f183e507fe)))) (q (q (q (w 0x10fc3ed83cd07c2 0x207c2c1880d092e 0xe4c53a431b9042 0x221c21f831b0af6) (w 0x2f437a431b8412 0xffe10488210b06 0x260448c87731029 0x200c23d83ff0daa)) (q (w 0x100c18d887f08ae 0x1f6c2c1880d064e 0xc6e4438821087e 0x10dc18d84750ff1) (w 0x8441c9854a8637 0x10dc009801507ce 0xc5c09680608423 0x288c416817d00da))) (q (q (w 0x10fc10880b91056 0xf944168018825b 0x2e4108812d0802 0x21ca00cc437087e) (w 0x6600c879f0636 0xf6c3fc81bd1251 0x9843da8235087e 0x642c180551006)) (q (w 0x2f22096c81f1042 0xf7c06087f908f6 0x1ed409682b904b2 0x20fc36388ff04c2) (w 0x1fac40f83d1087e 0x160c00c80551006 0x225405e412d9042 0x1fe4193847b081a))))) (q (q (q (q (w 0x1f242c380c101b6 0xae415f839104b2 0xf4421f87db101a 0x1fac2c180551006) (w 0x2a05ec8210032 0x2052108c47b176e 0xed40b3898309f6 0x24c1908a9f02a2)) (q (w 0x24a409584170af2 0x8443fc80db1576 0x1544018821017a 0x10fc3ed80190fd6) (w 0x2e0a095c583101a 0xa4434489f90c96 0x59c1bd81c7174e 0x24c1f5805502c2))) (q (q (w 0x58603b807507da 0x5b62bc817902d9 0x72412385a90485 0x58e0b681c102c6) (w 0x58a0b6c55b1041 0x1c8a0b0c09302c2 0x36400681c502f2 0x24c0b08151082e)) (q (w 0x15ea06cc57907d6 0x36420980d50d72 0x8443fc812d0f3e 0x4ac0b6880d1042) (w 0x154401881f017a 0x10fc3ed80190fd6 0x10f445688870b06 0x2f621189148033)))) (q (q (q (w 0x35600685491249 0x2ae2095c3cf1189 0x28bc06a412d8d5e 0x209c46988d881ab) (w 0x1ac435f806c82a3 0xb6416b855882c3 0x209a0b1c5bb1812 0x643c3416d929e)) (q (w 0x167c38c8bca8383 0x1f7c26487fc838b 0x207c4138811100e 0xf441868910838f) (w 0x234c0b685a08423 0x10ac20b430d904e 0x4c0714317866a 0x4e009811681c7))) (q (q (w 0x1b200ac015022d 0x26c03640898112 0x45e1f3806c8137 0x1b2050c0a100d9) (w 0x2c403641138226 0x2ce059806c8163 0x1b206ec0dd00d9 0x424036410d821a)) (q (w 0x1b605a806c8213 0x25d205ac3e5022d 0x24c20c4117821a 0xdee24b839c8637) (w 0x15ea0e5c04f0395 0x109c4944391816a 0xed62618a7e873b 0x26625284a70131)))))) (q (q (q (q (q (w 0x16821f2c5b710b1 0x21921f3c5230586 0x24c1ce43eb858a 0xffe0ca825e87db) (w 0x105e34085dd12cd 0x10de3de8bcd0622 0x20ba21fc47b10c1 0x135a23ac7bf07a2)) (q (w 0x11d43e144c387a2 0x10e4011447580aa 0x11943e6447588ea 0x152e21c83230b96) (w 0xc8c2e588ad0f99 0x1ef421f87c1084a 0x1f143e187bf0a96 0x10fe02a84750f9e))) (q (q (w 0x1f142e587cd08d6 0x137626e874c88eb 0x10fc217832308e9 0x3022012c43f004a) (w 0x120c461443f8ba6 0xba614882e888eb 0x217a2a5c6c500d9 0x2934012455987c2)) (q (w 0x514071455b885e 0x279a071c25704b6 0x16a601284d911f6 0x9421b818b0f8d) (w 0x1efc3e085a90f4e 0x1a84012884d0ab6 0x8f42c74025804a 0x233c45c86351112)))) (q (q (q (w 0x1204553423d892e 0x15fc451800a886f 0x8742b7455b8572 0x27c0a080148adf) (w 0x27c0a08012813f 0x5062428a9a813f 0xd619f83410069 0x16a62bc88310125)) (q (w 0xf4432d45cb8822 0x29541ab856c8ba7 0x342a082011856 0x134c45388d5028a) (w 0x13321abc1951672 0x23522eec5410eaa 0x1332325c4a51872 0x1a0626a84cd832a))) (q (q (w 0x37412a84a5099d 0x28d446d468992b6 0x2ce05980f08d33 0x12ea357cae10821) (w 0x3c20fcc4bf03f2 0xd9417b80b11872 0x43c1e4843b057a 0x30c20342bd807e)) (q (w 0x16ba358c3d708fa 0x2644387411b8236 0x1bd626c88de8d73 0x832391c63d0819) (w 0x9ac3c1420d8b76 0xc4458685928eab 0x1dce13287b28b27 0x1fd2050c0a10c61))))) (q (q (q (q (w 0x10f405f47b389ae 0x2fe21c8c0905aa 0x1e12417c3cb0cd5 0xb5405f882f0ee6) (w 0x8346048163087a 0x1dce5d587e8817f 0x1dcc05f87b30fa5 0x58c2cd842f063a)) (q (w 0x342dd85ab0a86 0x109460482d905ae 0x1f6a05fc439041a 0x2fc3fc880d1346) (w 0x14441068439084a 0x342dd85ab0a86 0x178460482d905ae 0x1e5c110867c817f))) (q (q (w 0x1fdc3d687fd01a2 0x10bc3e987f30fc6 0x2bba2f0c4250872 0x1fbc40887df05f6) (w 0x171c05687828cfb 0x98c3d9c31115e2 0x1f4422987aa84c7 0x3444dd82630fce)) (q (w 0x10f401b85e10cfa 0x1094217831d0872 0x16ac28882d50b36 0x1af405f8c090b76) (w 0x2fda05fc163041a 0x166c212842f063a 0x58e33280bf004a 0x58c3d5893f0f51)))) (q (q (q (w 0x10bc21c8665119e 0x3a44544163892e 0x102433d8641069e 0x1ea43bb8311064e) (w 0xb8a074c4970f56 0x58c07486850c9a 0x10f421c859b063a 0x18d42dd8425085e)) (q (w 0x125c0b180e90452 0x166c18e80bf004a 0x109421e8439085e 0x1ea2074c43d0cd6) (w 0x2bb41fb416397ee 0x6dc5bd420d9346 0x2d0c57485f30652 0x147c23e898b0a26))) (q (q (w 0x1bac3a787d50fb2 0xdc4fa820d0fb6 0xa5c35e859b063a 0x1f5c2c987e6841b) (w 0x1a145ec8297041a 0x2bd45d7420d8cca 0x98e35e8025119e 0x1f5c3ec85130e7d)) (q (w 0x12c4188871d0faa 0x1b6432e801d00f6 0x1dcc45e86c70d82 0x203449c87da803b) (w 0x1a141068bd9003a 0x2c3c13186410cca 0x166c18e80370d7a 0x10bc21c8399004a)))))))) (q (q (q (q (q (q (q (w 0x16ec21f80bf084a 0x3a416d82dd001a 0x88c2b3401d9812 0x1f443f28b8d0f2a) (w 0x9ac3c9407b8fce 0x1af43d9420d8ef6 0xb7c03d820d1376 0x745da85ab0a22)) (q (w 0x16ec01b80e9087e 0x10bc18e8439087a 0x2fc012859b084a 0x166c18e84d6803b) (w 0x10bc3f184390fa6 0x76212801d0fea 0x125c18886610bf9 0x16ec540407b815a))) (q (q (w 0x2f8200ec023003a 0xe746204023841e 0x1364582808704c2 0x1094456801d1166) (w 0x10942018298810f 0x3a648f83ec817f 0x204c2bb8497126d 0x3642bd420d904e)) (q (w 0x1b3c49b8b83092a 0x68405f82c10622 0xd440748c41041a 0x16fc00c80e7003a) (w 0x2fe04384250b0e 0x24c0e480e10e4d 0x136405f40d98af6 0xd5420f40bf9426)))) (q (q (q (w 0x284c05f8b3108d2 0x11a41aa4087810e 0xed41f0857a817f 0x10942368b1f00ea) (w 0x6440c68b2881c3 0x27345f9883304c7 0x2fc20085ed01c2 0x10941f080870082)) (q (w 0xf8457d84250b12 0x207c5238818817f 0x162426c86a881c3 0x23442df8425003a) (w 0x237a14cc087017e 0x11f42f942df89b6 0x136c49642e388f2 0x294148824486ab))) (q (q (w 0xed62df81928733 0x204a1f6c8d31021 0x7441043f7803a 0x7443a441f9706) (w 0x10fc5c183f6887f 0x107e26c83f7883e 0x12d2061c0c30271 0x4e646788a502d6)) (q (w 0x10fe06082b90c21 0x114e2df841f0b09 0x11a625284a700d9 0x2a1a23cc41f0e99) (w 0x270a25ac3eb112a 0xadc5268439084a 0x114c40c8b8308f2 0x9ac0e042b78a2a))))) (q (q (q (q (w 0x144425286f48383 0x1dc1c044539706 0x162421c80410686 0x645c18453083e) (w 0x2e0c28884cd056e 0x107c2c48425083e 0xd0c00c8ae28687 0x16fc2c24019856e)) (q (w 0xd0e5f38400856f 0x1f8a200c06d0489 0x114e3e987fd106a 0x209a1aec35d13d9) (w 0x229a266c03703ba 0xadc41344d78ae2 0x107e00c801d083e 0x1b645268439111d))) (q (q (w 0x1fc41fb881b0d8e 0x19cc00e801908f2 0x6400e841f0b16 0x107e2c5867287ef) (w 0x11e64fb8311125d 0x206c23c84650fc1 0x107c266882701f2 0x26543f840f987e6)) (q (w 0x1e9220fc5bf01f2 0x11e620f8827107e 0x204c3ff86850ce9 0x29343f080bf154a) (w 0x1fc421783f70866 0x209c40d849901f2 0x1f8205fc479083e 0x1ffc40983cb1786)))) (q (q (q (w 0x27dc21787f081f3 0x3e452686a10fc2 0x208436389810db2 0x1fc207cc81b017e) (w 0x10a43f089f70532 0x1b1c36c881b01f2 0xb4400640bf817e 0x15207cc28705a6)) (q (w 0x1ae42b143cb88c2 0x13e41d9837e883f 0x2154341442989ea 0x4a0b0c1610392) (w 0xe6451f44798286 0xa420443998b22 0xc9c44688fd12a6 0xa63f087ff1026))) (q (q (w 0x1b52266c9b30fc5 0x201a010ca030042 0x4443a1847b05ca 0x15c649a894a8acf) (w 0x10a21bac3750b19 0x25da00bc0170956 0x164e24e8585845e 0x16ae2bf889b0ac9)) (q (w 0x20fa2ddc01d0ee1 0x1c1441c45e19172 0x1abc45745fd8e6a 0xc242f846418836) (w 0x1d1c2588221044e 0x147c47186d902e6 0x20fc14f86850d8e 0x1cf42df8827047a)))))) (q (q (q (q (q (w 0x5ce24b83270e1a 0x8f633c86c11545 0x1b0413280290f75 0x16b426c8813092e) (w 0xa626e829908ae 0xa445a386bf0801 0x100626e80bf0b1e 0x2e42f8c16f048d)) (q (w 0xa436c878d1112 0x5cc3d284010d8e 0xa6440987ff0b5a 0x137441087e109b2) (w 0x26542df882708ae 0x832014c42f0b12 0x1fc205cc0290b7e 0x204c3f0802915da))) (q (q (w 0x109405c85868053 0x160c014c0290ffe 0x2fc0c58b968173 0x2e43c680290aba) (w 0xa43b088208053 0x2d9c12d40299786 0x2d9a05cc4a3099e 0x76c3b740bf81be)) (q (w 0x1d3c217827482e7 0xc442ed835283b7 0x1fc20f420d8e9e 0x17b213ac51b00fa) (w 0x1006415835382fa 0x1d92106c20d0ea5 0x1fc15e841f8b56 0x137c20f45ad80fa)))) (q (q (q (w 0x83403e807f0b5a 0x5e405a420d8802 0x9b43a2441f9056 0x9bc3a0420d841a) (w 0x99c3a4420d841a 0x5e4049420d841a 0x16b619a876b0822 0x293c3a885430235)) (q (w 0xada2a1c5bd0237 0x1a8c2b245db89b2 0x1f403f843903b6 0x13443b284d90b12) (w 0x1d9203ec20d0ed2 0xb943b6407f85ca 0x23443b441db8eca 0x76c3b84565841a))) (q (q (w 0x265c00e85bf0b86 0x19c021804700fa 0x1da40318065008a 0x1d3a0edc565041a) (w 0x16fc3b884c90ebe 0x10c0238997003a 0x18c032804500ce 0x76c5da87650eae)) (q (w 0x1da403e80550eb6 0x9d44cb4565841a 0x19c021804700fa 0x1d5c0318065008a) (w 0x1da45da876503b6 0x8343b485bb041a 0x1d6c230856483b7 0x743b441db83b6))))) (q (q (q (q (w 0x1d8403f4275841a 0x8343b482750ee2 0x10c023807d132e 0x18c032804500ce) (w 0x682021c1db0eda 0x80a022c0290866 0x2b143dc4047898a 0x296c17e86aa80c7)) (q (w 0x1ff2032c4a3098e 0x3e408f40678cde 0xdba03ec07300ea 0x1fe292898305e6) (w 0x235456480990489 0x81a0edc195114e 0x80e5cd82e1041e 0x139a103c22b181d))) (q (q (w 0xbc0168031092e 0x41c106c72907ae 0x2992107c4b90afa 0x7401442758806) (w 0xb41eb840d08f6 0xbc471868b0c0e 0xb610787350062 0x1c8401684570e51)) (q (w 0x238c345860704ea 0x1ce2016c02f0062 0x124402a420f85ca 0x1cc41e5820e86df) (w 0x1cf401684b906de 0xc40af402d806e 0xb4017c735005e 0x16fc39c402d841a)))) (q (q (q (w 0x1cf42e1873105ca 0x15fc39a415f803a 0x57e0af802e841b 0x1c7445b89e10e41) (w 0x57c0158031116a 0x19140168725005e 0xb624b8c4b0d16 0x10940168a4d0e59)) (q (w 0x18fc47e8274805f 0xac0188311069e 0xbe01787250e42 0xbc01686b70e59) (w 0xbc350871c805f 0x172a017c02d0e5a 0x57e26d83390856 0xce426d85a91079))) (q (q (w 0x24c06f8b5e841f 0x9d641e848d1092 0xae015803113c1 0x1c72018c02f0419) (w 0x23f4532815f0056 0x1cb435d86b30c86 0xae0188721005a 0x1cd4015826f0e25)) (q (w 0x9bc39a402b805e 0x100438b402d805e 0x1cd4016871304da 0x352015c02b005e) (w 0x1f2a016c4db0946 0xe2c00b402f97f2 0xac119401794ce 0x35602185e48063))))))) (q (q (q (q (q (q (w 0x1a2106c0430bd5 0x17a2034c02b0086 0x1752119c02b0086 0x17ba1a7c02b0086) (w 0x17ca1b7c0430056 0x20da215c02b0086 0x1712230c02b0086 0xac2e644918056)) (q (w 0xac02183dc898b 0x149601585c887bb 0x1742002c02b0009 0xac44045658056) (w 0x16ee0218a208b53 0x171601580430e7d 0x3f6015804301f9 0x172601580430eb9))) (q (q (w 0xef6021802b0779 0x121e021802b090d 0x1736021802b10d5 0x7e021802b003d) (w 0x292a187c02b061d 0x10c30045d18056 0x179601589fc8bab 0x19220e5c0430395)) (q (w 0x102a2f4c02b0086 0x2922205c0430056 0xb8a2f5c02b0086 0x17f2171c02b0086) (w 0xac10340438086 0x11ec2b388028057 0x25fc30842078222 0x17ce24880d48bdf)))) (q (q (q (w 0x17f63cb83d70f31 0x1a6a300c4c50855 0xbc4bb46079822 0xf560e483d48c7f) (w 0x96c12c81810b49 0xfdc03888168b4b 0x15840f7871a80e3 0x7be28d869f10d2)) (q (w 0x7c40fa86070ac1 0x146c0f786d713e6 0x146c46c41ef893e 0x9440ad81868c0f) (w 0x163436389810e36 0x10ac30a851b0d4a 0x17640f78607026e 0xe9a0f7c8d712ca))) (q (q (w 0x260434784bb0746 0x1a742cf86d50da6 0x7bc128c49f0a36 0x326064849083df) (w 0x28121d3caf30f49 0xb6c2a244bb86de 0x151631b846085b7 0x102e0da81b30815)) (q (w 0x3b60a68b0701d9 0x17662158615030d 0x181e5268ad91001 0x181c212884f0fe5) (w 0x179e2f385a08c0f 0x181e3038bc30fa9 0x16fc15b850b0b0d 0x1e643038807056f))))) (q (q (q (q (w 0x2934400450b84d6 0x10f4172c80705ca 0x1d84401801d0052 0x10f4456850b0f02) (w 0x1f92285c50b0f02 0xa2303c50b132a 0x7421785bf05ca 0x181c28587e51006)) (q (w 0xb9628587e509ba 0x142e0bb8b8702fd 0x22f2303c52108c1 0x137c15e4645961a) (w 0xc641df8364857b 0x6ac0ef81ac8633 0x63461c80b28357 0x18456383150356))) (q (q (w 0xd8a059c03f0632 0x10aa0efc3370786 0x30e412d43158bfe 0x60406084e68633) (w 0x1b1c22185fa866f 0x27a1b1c8bd05e2 0x186c23043bf8246 0x19263428aea8bff)) (q (w 0x71a326c37f09ed 0x71e22b801d0532 0x740e3834b0089 0x11626e842f149a) (w 0x15424b885b05c9 0x71e02287ef1022 0xc3436a865d08a9 0x1fbc00e80551022)))) (q (q (q (w 0x10f45268323008a 0x114388430d881e 0x1156074830c881f 0x27414e8a6b0c61) (w 0x27612382430252 0x24c472832115f5 0x27409c81790d0a 0xec44088bbd08aa)) (q (w 0xb941e882fb104e 0x103c60d80450fde 0x71a04ec30d003a 0xbec3c583b1015a) (w 0xec618680450fde 0x2ef45cc83210c91 0xec4436842d082a 0x2743d181bd0446))) (q (q (w 0xb941e8830d104e 0x1143f7801d081e 0xec62288810813b 0x19c1d884d11745) (w 0x74413809d0ffa 0x1143f782fb0fbe 0x19e60d8819081e 0x13642c18041043d)) (q (w 0x27618684d1032a 0x1a143698467124d 0x2744088bbd0272 0xb941e882fb104e) (w 0x1143f7801d081e 0x1f346128c1b1032 0x1e2a033c30d00ce 0x103c17283d11506)))))) (q (q (q (q (q (w 0x1e8c60d80450fde 0x6f442987df00ce 0x20445de85550ffa 0x1f7c02287ef104e) (w 0x306c00e840f05ca 0x5fa04ec067061a 0x5dc46a8b8701d6 0xc34033809d149a)) (q (w 0x67c1f6826880cf 0x1b4c21285890646 0x4e43328a9d0ffa 0xc3417d83d1092e) (w 0x1f7c02287ef1022 0x7420782e5104e 0x238c190831a813b 0x1dac094829d0302))) (q (q (w 0x1ff404e8247178e 0x4e43328685153a 0x209c4088497183e 0x103c17283d105f6) (w 0x1f7c02287ef003a 0x19c186818b061a 0x3ae0c683d4813b 0x62c0e3823913bd)) (q (w 0x2b41fc865f10c6 0x1f7c3c5809d0f46 0xb941e8830d05f6 0x19c02287ef081e) (w 0x155404387fc813b 0x204424b876107da 0x1143f788270316 0x7420782e50fbe)))) (q (q (q (w 0x116186809d00ce 0x19e21b81fb08c1 0x1194022cbc30089 0x2a0c54086bc813b) (w 0x161c212877e8253 0x217433c88a10da2 0xc4409487850f0e 0xf441da8029176a)) (q (w 0x742df845b05ca 0x1692094c0450412 0x24ac23d85370182 0xfdc54085870fae) (w 0x10942dc4177976a 0x1fac54085870fce 0xb945da846b0052 0x5fe00e85bf08b6))) (q (q (w 0x2a042c384251725 0x1e743958679111a 0x2ed40bb817f0252 0xed4068809d0052) (w 0x16fc22d82e508d6 0x3440b4801d008a 0x702094c0450412 0x16020bbc045176a)) (q (w 0x8240b4417f8412 0x125c3aa419f846a 0x1ec3fa41bd94e6 0x4540de87d30efe) (w 0xafc10483cb05ca 0x62c111801d0052 0x94519817f033e 0x111402f87e880f7))))) (q (q (q (q (w 0x1b4c2fd868f07a2 0x88c33189c70daa 0xb942ed86bd02ff 0x2ed403d83f703ba) (w 0x11ac012801d0052 0x4a4022809d02ee 0xc4424c813880f7 0x1fe423d85a70da6)) (q (w 0x20541fb8029057e 0x2ed40ee82e507a2 0x3bc23587eb11a2 0x16fc5da879f0fb6) (w 0x4a4012809d008a 0x1e7209cc07b003a 0x1324501879b0316 0x774172872f08f6))) (q (q (w 0x1e541888a330f2e 0x740148209056e 0x24ac2cb861082ef 0x16436981630b0e) (w 0x20ec2ed87d7093e 0x3bc0ee87d905ca 0xafc2df81770f26 0x11ac00e8029004a)) (q (w 0x274094807b0272 0x1744215407b808a 0x23408c8104813b 0x24c3448418811b) (w 0xb6c218834101df 0x154c1bc800c820b 0x4142d841198aa2 0x25043d641058232)))) (q (q (q (w 0x46641f82610d8e 0x1dfc3bb82c107b5 0xc8a08cc72f0232 0x1e3c5bb8129887a) (w 0x21c42787968273 0x5a409c8bc30f26 0x29341038c348273 0x1c4441f86c11142)) (q (w 0xa40b4843d010e 0x2f0c2c583f3003a 0x4a609481398272 0x46417288b100a9) (w 0x170c0948587084a 0xfcc00e80290272 0x68442783028233 0x22142e18087149a))) (q (q (w 0x162c00e8029087a 0x113c51f40879786 0xb940ff8b05015a 0xfcc2c587110a16) (w 0x10408c801d0052 0x21e3b08bc3010e 0x3ce0a680d701e5 0x21c45288b90731)) (q (w 0x136430c80648233 0x4a61f9871080cb 0x31432e81eb16f9 0xb042d186110daa) (w 0xbb4229806308f6 0xfcc014812905ca 0x18e00e8bc30b16 0xb2c14481a5019d))))))))) (q (q (q (q (q (q (q (q (w 0x112414880f70486 0x31645c86330b22 0x2c42782c10f51 0x11ec1ba80c50da6) (w 0x162400e8bc30052 0x316172843d010e 0x162c0628a4d0221 0x25421e801d0ec2)) (q (w 0x18e1f98063087a 0xb9204ac9090015 0xfcc04a80c58e22 0x1992067c01d0052) (w 0x7401480270232 0x46409482e48233 0x33c15c82590182 0x5ac4e9406380c6))) (q (q (w 0x163436386d90cba 0x1f4c094831105da 0x21c5e183f300c6 0x15ec5a3809280c7) (w 0x21c03185910522 0x162c4b681a0819f 0xa41e88a4d0233 0x4a65e18761003a)) (q (w 0x109406786c70cba 0x18e1f980c500c6 0x316363865d0231 0x12542c8829109d9) (w 0x2f0c2c581a100c6 0xf4400e80290ec2 0xfcc02a82e5010e 0x15417283d1018a)))) (q (q (q (w 0xa43b08bc307e6 0x24ac0944087803a 0x1b04450870f0622 0x19741fa87610032) (w 0x21c251858d0d8e 0xf4400e802900c6 0x6442582e48033 0x18e0f082fc8033)) (q (w 0x162c043c76106a1 0xa62062c01d0032 0x46608880cf8866 0xa460b80cf040d) (w 0x2284191884b003a 0x10bc2c5883f0d82 0x3d417240cf818a 0x95c24b833681eb))) (q (q (w 0x3d400582b904b2 0x310422b82e507ae 0xa64181832704c2 0x74014858b0342) (w 0x2324062842f0646 0x149207ac0c5085e 0x111c033840d05e6 0x96404485210182)) (q (w 0x18b415c8bd30b3e 0xf5c47f87471142 0xc0c36386c106b2 0x203414c883f0ace) (w 0x10bc2c586bf0646 0x1bec14f801d0052 0x33c22b82e501ea 0xc8c14c4067818a))))) (q (q (q (q (w 0x1784369800b0fea 0x115c172806717fe 0x7401480c5085e 0x31421788c901ea) (w 0x111a033c0f504f2 0x2dfc006408986d2 0x19c03d40c58166 0x3d600c807a819f)) (q (w 0x162c62041298f56 0x1ec00e842f0646 0x1adc3d541298252 0x4a6094807b0032) (w 0x125c47181f90bb1 0x53612a8ac88273 0x58e40980371001 0x6040b189590b61))) (q (q (w 0x166c16a8257114e 0xb94150880482c7 0xfac095836e82d3 0x21a40b1880907ce) (w 0x15fc35988a10d76 0x5a406a82e5100a 0x47408a87330dee 0x22e445e87c3114a)) (q (w 0x20143f9857f0d6a 0xac4bb40d585ca 0x2208ac30b095e 0x9b440240098b6a) (w 0x16dc38a411d85ca 0x58e1df82868257 0x5a617282671009 0x5ae259823f0b1d)))) (q (q (q (w 0x31621a84df0189 0xb94402826d0f31 0x62e137878082ef 0x1f520cfc2670f5d) (w 0x35440182bd1522 0xb9440280e90fe6 0xb94402819f02ee 0x67e17288050316)) (q (w 0x201413784010f01 0x67c3f281a185ca 0x256c077417782ee 0x67e15c89f281df) (w 0x69615583010485 0x1e620dec46b05d9 0xefc14741c193ba 0x1e620eec0f9038f))) (q (q (w 0x5a43d741a18342 0x7ae15581da83c3 0xef20e0c11d0381 0x68200dc36f0036) (w 0x1f94172880504da 0x201c0e088028343 0x3540f0417782ee 0xe2206ac1a102ee)) (q (w 0x1e643b789610562 0x229406a8807023a 0x6843f9857f0d6a 0x1dba06ac2e5100a) (w 0x3a40c5411d8386 0xb9440281690f5e 0x188407c40d581aa 0x217c049819b0392)))))) (q (q (q (q (q (w 0x8cc33841698946 0x62e11384c482ef 0xf7c16d80db062d 0x1c5a8827a8343) (w 0x3744e8825e800f 0x217c25384a5022e 0x56c27541178af6 0x146454b415b830e)) (q (w 0x47c1d980f88383 0x47e4cc84f909ea 0x7861b683690be5 0x1f2a0fdc0291049) (w 0x23ec1d641ff804a 0xd4452684d90702 0x11400c8c25003a 0x162c03d42078ec2))) (q (q (w 0x3aa103c2070413 0x228411e40eb82f2 0x2c1442885ec8467 0x10bc5268323019e) (w 0x33e03d858b040e 0x59e0b381c71311 0x2c12067c01d019d 0x71e21780670646)) (q (w 0x13c4146838b1481 0x8f62a68a52840f 0xa3427b83971481 0x8fc1408244847f) (w 0x28c0a28207047a 0x33c362857b0a96 0x163c02240a38d7e 0xa42d086d31172)))) (q (q (q (w 0x584288823d05b2 0x2d434182910552 0xae406780a30af2 0x71c02240a381a2) (w 0x15ec25180a3008b 0x16cc15640a3816a 0x11ac00e80a281a3 0xb6416b80328147)) (q (w 0x72402980168067 0x115c0518683002f 0x21c40688c3e8147 0x33c11e838d03fa) (w 0x11e402e84290286 0x1b141f186bf0956 0xdfa0b0c0a3050a 0x92402241c78716))) (q (q (w 0x13dc1cb806103ca 0x128c1418033038e 0x4240a1823d0722 0x1afc0b081130136) (w 0xce06780a3050a 0x33c019801d03f9 0x11cc0fe864c8067 0x8f401980d10a06)) (q (w 0x1afc0b081130212 0x33c05182850286 0x26b400e80448067 0xcc03089790946) (w 0xcc39380b50af6 0x13da051c0330516 0x28e05183970716 0x28c35f809b051d))))) (q (q (q (q (w 0x17b2051c0330e4e 0x15ea051c0a30386 0x346051803309de 0x11ac2f689790089) (w 0x26c08684a30a9a 0x1b1406886bf0af6 0x25aa022c0a30066 0x11405a83e3002e)) (q (w 0x17bc3f140178066 0x293401e8033887a 0xb0438880d510be 0x33c094801d0052) (w 0x21c03d8019002e 0x641da801d002e 0x1094019401780f6 0xa4160807b0032))) (q (q (w 0x3545268033803a 0x1adc06781290e22 0x1161918350807b 0xa40d182331609) (w 0x7403d846b00ce 0x137435e80cf0252 0x6e200bc017007a 0xcc19140678bfe)) (q (w 0x1c4406a80cf0252 0x741a84033802e 0x82400b803d0066 0x2c04005401781ea) (w 0xa406a8033857e 0x5c012807b003a 0x293408c403d88ae 0x10bc03d858b003a)))) (q (q (q (w 0xc9c037403d807a 0x10bc191803c80df 0x162c00e8044807b 0x1f42022c07b0032) (w 0x109421c87e300de 0x1543f380d5008a 0x1ec00c801d0052 0x13342518064808b)) (q (w 0x2c0c1ac851100e2 0x134452684250872 0xf415f8297008a 0xa400b80250afa) (w 0x1ec00c858b003a 0x6624b8a28802f 0x76275840b09d1 0x782012c03701a9))) (q (q (w 0x1f2c40b810301fe 0x11da014c0170e0a 0xd940938393018a 0xf2421d80f30926) (w 0xf601f84df006e 0x27a022c34f0d2d 0x58c48781cd00b6 0x2d0c40b4055921e)) (q (w 0x2af202dc0171046 0xb54547805502ce 0x81455e4055806e 0xdc03b82d503ba) (w 0x48c00a406580aa 0x674143828f0142 0x19412f8197040a 0xb5401b805500e6))))))) (q (q (q (q (q (q (w 0x15600b8b4c802b 0x137c01f843b068d 0x1be1eb8ae880cb 0xd0a031c063098d) (w 0x138a039c0b500da 0x5c4074077802e 0x21e00b878880f7 0x1fb204dc0170f41)) (q (w 0x5c3fd409f802e 0x28e00b87dc8143 0x2072062c0171045 0x5c3db40cf802e) (w 0x3d600b881681a3 0x2b0207fc0170e09 0x5c5e0410d802e 0x46600b8ba88227))) (q (q (w 0x2ee2091c0170249 0x5c09e4125802e 0x4a600b8c0c824f 0x273a083c017020d) (w 0x5c62a413d802e 0x58600b8bea8287 0x56201dc0170075 0x5c1d54159802e)) (q (w 0x59e00b89d482c7 0xba021c0170085 0x5c31f402f802e 0x67600b8b80832f) (w 0x31200bc0170c09 0x3120d1c81f0bea 0x34a0e1c7a304da 0x135434088df05fe)))) (q (q (q (w 0x21a44ce891881a7 0x247c049857f0d76 0xc1c55641c781b6 0xfc1e4843b06ca) (w 0x210c47a4107820e 0x71c3cb81070f26 0x67401b8bfb05de 0x1e74137877509fe)) (q (w 0x71e0f7879e820f 0x10ec48c83210072 0x266c4c08793007e 0x127c387847b0daa) (w 0x24c45b440398f3a 0xf62de803c839b 0x1e9400a8c030399 0x67406a85fd0072))) (q (q (w 0x70c137877509fe 0x71c5fd40398f2e 0x70c27f8037020e 0x11f42ec41078f3a) (w 0x21a447e84bf1272 0x1c0c35d86b3045e 0xf43c9857f064e 0x14a429380150f22)) (q (w 0x93401c82ef141e 0x127c1378775033a 0x1e5c06a84ff0f3a 0x67407481070bfa) (w 0x2c1201cc26f0eea 0x1e4406a8bd10a76 0x1684331870f0572 0xe4074879717f6))))) (q (q (q (q (w 0x14440ce826f0eea 0x674616854c820f 0x71e01c826f0eea 0x41e0e388d7020d) (w 0x70c52e8a370f21 0x229a083c107033a 0x6541aa81ab14c2 0x14bc2988314838f)) (q (w 0x1acc47e89f10122 0xd6a048c57f064e 0x136c46a81c71856 0xfc26d81c6839b) (w 0x77606d88d4838f 0x7360ca803f0399 0x7320f0c54101a5 0x3ce01f843b01e6))) (q (q (w 0x3d20e6c56514dd 0x2fec0fd41e59696 0x7f61e980f483df 0x3fa102c4ff00f5) (w 0x128c31042079236 0x8ce2528b6c8413 0x77a11ec4db09ad 0x15fc06241df89a6)) (q (w 0x51e21d8146847f 0x6f2044c3d10111 0x10840684037806e 0x9265c280c4837b) (w 0x2ca061c47d0185 0x54406240b3886a 0x12602481ca82a3 0x3520e5c3e301a9)))) (q (q (q (w 0xfbc06a425587d2 0x9a61bb80d484bf 0x35213cc37d01a9 0x116406a427b88ae) (w 0xa0e22d80d48503 0x352142c45d01a9 0x117c06a410b8216 0x4e220801281ab)) (q (w 0x122061c14b0185 0xabc07c40498096 0xd7c1e383c1010a 0x1752025c43b007e) (w 0x12fc0fc85d90002 0x14c460284c08003 0x16b4006401b8036 0xacc0ed40858846))) (q (q (w 0xd5c59580610a1a 0x141c5d340f98cda 0x914168835701f2 0x5340a28099001a) (w 0x134c12d82571672 0x52e1e88a3081f3 0x374208833b0019 0x3a40ce41f981be)) (q (w 0x95e04d826f0eea 0x26a083c1070135 0x2dd45c9428b8072 0x9bc2db80090eea) (w 0xd2c04d828b033a 0xe4235872a8517 0xd2c1458685119e 0x242a145c79d0136)))))) (q (q (q (q (q (w 0x1e5444f89110772 0x2dd401f803708d6 0x1dd43cf8a0f0876 0xe413785b70012) (w 0x26c3cd8aaf033a 0x67201bc28b0f26 0xde083803707ca 0xb8c20383d90191)) (q (w 0xf5c304860d06de 0x28ec45e87a28073 0x2af40a2879116ae 0x6740ca88a704b6) (w 0xdc2bf86b51172 0x2b2c01b40c98136 0xa2e253864a820f 0x18d4224822f0b91))) (q (q (w 0xc2c1ae428f8c66 0xdb422342998652 0x492147c633051e 0x372069c09b01a6) (w 0x37c01181990466 0x235426a81951736 0x2ec4604199914e 0x5406840bb8556)) (q (w 0x19a14fc22103fe 0xa14030406783ea 0x87449042a18502 0x2ff2154c9cd0916) (w 0x24c2cc819b03c6 0x13542b541e38af2 0xaa400685410432 0x78e3b785c103c6)))) (q (q (q (w 0x306210cc585061d 0x3dc14642a988f6 0x18cc147844903fe 0xa3a146c3d101fe) (w 0x169c36986330112 0x16ba147c3d1057e 0xab62de867f05b6 0x2d3a157c4230145)) (q (w 0x28fc14142b185b6 0xa3e23d828e856f 0xa82165c51b133d 0x5aa031c0630d4e) (w 0x17a20b5c8cf1172 0x13ac02f81f102e2 0x259442084b3144a 0x1b4c33c86930ac2))) (q (q (w 0x25dc2fb88470d36 0x10a0b8c2210c6a 0x104a065c0cd0196 0x28201ac5cb006a) (w 0x16a42fd406f80de 0x11842f581030886 0x9a403040cd8262 0x148c303406189e6)) (q (w 0x14c40c285e683e3 0x12a42794185859a 0x137c020422184f2 0x10a0d4c1a70352) (w 0xdac014829511de 0x6d427480ff003a 0xa60ff80f509d6 0x27c01d841713ed))))) (q (q (q (q (w 0x27a0dac0f50146 0x28c141846b0986 0x46008809a852b 0x170414a83c90add) (w 0x4214ac76f0a12 0x1dbc28485c1024a 0x6d40f180a08023 0x142423583c9078a)) (q (w 0xa3c05042cd8ede 0x144429f81e301fe 0x27c14185c10ad2 0x1dbc28481cf08d6) (w 0x23340ff829500f6 0xb3427281670022 0x1394008829500f6 0xec49789f68023))) (q (q (w 0x1ec00884d30146 0x11ac04f83d1052a 0x147444c40118506 0x1d2c38341e3892e) (w 0x51410082e0851f 0x634559825b034e 0x38e0c680e284b7 0x2d61f080b5083e)) (q (w 0x257c0f2418d8af6 0x136c0a6429582de 0xb3645388d508d2 0x204a12dc17904b5) (w 0xcfc49142d7955a 0x138403e801285b3 0x2c3fc4013837e 0x2c3c6407d9042)))) (q (q (q (w 0xafc3e441bf8efe 0x99404342e59042 0x19e033887a85db 0x21a177c3e10c81) (w 0xbf604d82f384d6 0xbf417fc26f08c5 0x1e5c23d83a685fb 0x3745b084188603)) (q (w 0x45c25282d105a6 0x45e2bd84a70af6 0xc0e0ce810d1579 0xa4a0bbc1770911) (w 0x8940c542938202 0x1fac36887e28317 0x29412243078fd2 0x48c2bb8307056e))) (q (q (w 0x1acc45288a10506 0xaac235857f0d6a 0x48e01d8122856f 0x14541cf813700cd) (w 0x1b7a033c96513e6 0x15fc35a88cf04da 0x11ac09182b70246 0xade074877c8247)) (q (w 0x99c3d5830784de 0x2ea18ac46b061b 0x3a4590431787be 0x25bc13387a90637) (w 0x4a091c123062a 0x274a009c76f08e2 0x2fd40528a5902de 0x1ad4467828307a2)))))))) (q (q (q (q (q (q (q (w 0x48c3f487d90afe 0x48e0918a4308d6 0x6c4450819f14d9 0x217433c868d10f6) (w 0x1c4235809f02c2 0x48c07a80cf03f6 0x211c1128066833f 0x1a6c33c868d1142)) (q (w 0xa0c1e8885d119e 0x1a6c54a819f0136 0x5840b3885d119e 0x27c06780f504e6) (w 0x48c0fd807108d6 0x1ad446789488247 0x11ac067857f0932 0x14544fb8c3c833f))) (q (q (w 0x228435a88cf0dba 0x1ad446788eb0d66 0x2cf442e42258afe 0x7fc04f8161057e) (w 0x11ac0cf822503f6 0x27a42d4419f8246 0x274c49f8a0b0ae6 0x247403484610c3e)) (q (w 0x231c1f383cf07d6 0x7740f242258622 0x1bfc11281fd0fee 0x228435a8629119e) (w 0x30cc07a857f0d66 0x2f942bf86b31142 0x1f6440a87c70fd2 0x48c0cf80f51036)))) (q (q (q (w 0x114299412388d6 0x67e2378006808b 0x9bc13687870f3e 0xc8e2d481f0862b) (w 0x1a9c50381951351 0x140c03043298946 0x1df4003879480c3 0x18402e826f04da)) (q (w 0x1acc450800b0652 0x128c28887e30afe 0x1eac183851b0fce 0x16a449f400784ce) (w 0x9140528bf480bb 0x67415180618556 0x2c14142a384ce 0x228415187d3060f))) (q (q (w 0xa0a151c57f0d66 0x99c3d44329886e 0x1e9c3728224866f 0x233c19b82670f5a) (w 0x1acc45086b50c52 0x11ac27282a30afe 0x1f4c03087968547 0x9b414183d10016)) (q (w 0x1862bf86b31142 0x229c46a81450405 0x269219bc7d70407 0x146c03083370622) (w 0x186151857f0d6a 0xa8e35988a10651 0xc542358061000d 0xf4448840618246))))) (q (q (q (q (w 0x1ea40de85eb0653 0x6f6291840304ce 0xc6a19bc3d10e65 0x100c0de85eb0ba6) (w 0x1acc45082a30a46 0x11ac00380610afe 0x1e46c83150246 0x1eac14185cf004d)) (q (w 0x22c02e40618fc6 0x2d74226405d97ea 0x215c14480f70212 0x2fd2045c4e50a06) (w 0x13cc1b3844d011a 0xf4439382110116 0x3de19b81d68117 0x1394141808b0fa6))) (q (q (w 0x24fc3eb408b8572 0x172084c4950946 0x1f0437487bd1716 0x18dc03081090116) (w 0x14842ce81f10c06 0x233c15c85110a36 0x23f435a8633114a 0xa0a02ec57f0d66)) (q (w 0x11ac3f180618e1e 0xc4419482828117 0x42403087d28213 0x17404586b31142) (w 0x11ac2bf86b31142 0x17616082bf058a 0x1c9c25180930af5 0x24fa045c7bf0fce)))) (q (q (q (w 0x2fd4046844d1392 0xa0c1e88337011b 0x180c16282bf09ca 0x18cc45288cf0c6e) (w 0x1f5a084c57f0d6a 0x1c9c049810910be 0x14840f8808b0b3a 0xafc02e85110a36)) (q (w 0xc5400382b9058a 0x217a084c46b0246 0x84404641bd84aa 0x233c31981bd07a2) (w 0x1ef43e2857f0d6a 0x180c31b808b0212 0x146c290859d03e2 0xae4272846b0a22))) (q (q (w 0x1c02e82bf058a 0x1dba045c123062a 0x121c2cf408d935a 0x42618881e30652) (w 0x1f120ebc2b90119 0x22840848329037a 0xc4435d86b310d2 0x75c3df87bd0afe)) (q (w 0x11ac02e84030116 0xafc16283150246 0x5a2003c0070586 0x3a43c6405d8556) (w 0x1fc418e865a8117 0x24a084c46b0fc2 0x2945fd885f105a 0x4240de83d117ea)))))) (q (q (q (q (q (w 0x11ac3f887e10246 0x11ac2bb82d7000e 0x2c2c36a4007800e 0xa0c050809f0016) (w 0x1c04f816103f6 0x2340ff40a588d6 0x294046c2b9057e 0x29600381fb0246)) (q (w 0x36404981c90609 0x128c155805d0af6 0x15241a080ee80bb 0x1740ce88a70286) (w 0x17609180a5000e 0x10c353810311e1 0x231c1f384370a22 0x126c450862d0b42))) (q (q (w 0xfd42fc8659093a 0x27c01783d10ede 0x7fc0fd84a308d6 0x5ec37e40d98506) (w 0x3be049876f08e2 0x3bc159829d1059 0x217c049819b1576 0x584067812301b2)) (q (w 0x294003846b013e 0x3a4179405d80ba 0x3be04d819d01b3 0x176052800700ba) (w 0x27c0b088f70101 0x33c0fd851b08d6 0x234003805d00f6 0x1e00381fb0246)))) (q (q (q (w 0x176155811d023d 0x136c0be81eb1051 0x235c38740818556 0x21ec0d8828c811b) (w 0x1b4c319868f0112 0x59c05086d108f6 0x7ec067809f00e2 0x1dbc0e7808101ea)) (q (w 0xaac003846b0506 0x226550873a8103 0x42615580a5901a 0x90c36a86d91089) (w 0x1af41558bdb023b 0x28e410a84ba823f 0x157c2b086e7147a 0x1acc452869f1142))) (q (q (w 0x47c2bf86b50d76 0xb9c2b0411f9706 0x47c2bf86bb0d3e 0x2243fa411f9706) (w 0xaac1a58109023e 0x22ec040800708d6 0x2343fc40898556 0x4261558242811b)) (q (w 0xa0c23d80210e1d 0x27c03880a100f6 0x22407a81fb019e 0x278a010c46b0102) (w 0x55c033408184da 0x85c521895f0e0e 0x1a3c34f88a10ac2 0x15fc35a86bb0d66))))) (q (q (q (q (w 0xff404081e9079e 0x86a033c1ef1682 0x18ec0c580c1065e 0x11d415c842b07fe) (w 0x12e41a589f307ce 0x158430e81d08103 0x1a3c34f818b10f6 0x1b4c36b85fb0e8e)) (q (w 0x171c18580810daa 0x71c04384b5015a 0x33c07f817101a2 0x26c050809f079e) (w 0x3d40fd807102ce 0x62a040c27300ce 0x233c31a885d0616 0x56c3a386908113))) (q (q (w 0x22434281590bb2 0xf9c034842b0c2e 0x1ec12880ff0dce 0xf3c067807102e2) (w 0x19541c740ad81ea 0x1b64044869f129a 0x2b436a86d30dae 0x1ec04d8251079e)) (q (w 0x33c04f80710142 0x19c07f80f503f6 0x9cc1a580810d7a 0x86010846b000e) (w 0x205424c8a7b019d 0x24c41e40818212 0xaac14180130113 0x22240b788288027)))) (q (q (q (w 0x304c35286910db2 0xae453683170362 0x27ca056c2ab08d6 0x2b615580ad023a) (w 0x7641dd863b0ca9 0x157c473837b0626 0x233c34f88690962 0x202c2bf86b50d76)) (q (w 0xd2c23580ad0fd2 0x4a2056c6bd0806 0x42623582b9062e 0x13ac54a861b03e5) (w 0x1a3c34f863902b2 0x1b4c36b832d1302 0x27cc4c1807f0daa 0x3d403d82510212))) (q (q (w 0x100c139834b015a 0x4c5c186bd0102 0x95a009c0070042 0x2b6077808184da) (w 0x1eea009c0210026 0x9bc133878d01d2 0x4c47681fa8043 0x1802009c01303de)) (q (w 0x12c4331830b0a5a 0x8bc11888cf1142 0x1ad435984850906 0x12642bf89170e06) (w 0x2e3c3e482e501df 0x1c0440a87eb0ff2 0x1de2084c01308d6 0x235c3618663038e))))))) (q (q (q (w 0x79208ec51504de 0x42408e81fd038e 0x1802084c013000e 0x18f40b2411d8616) (w 0xbc117823111aa 0x132c36a88ff0bf6 0x7fc1e782bf0cc6 0x27c03881670142)) (q (w 0x42407f80f5019e 0x1c1a5846b0972 0x2cec2bf41098026 0x2ffa091c7c9023f) (w 0x235c61982e70596 0x7320adcb830246 0x564114822f0462 0x1b5c4c0813d0156))) (q (q (w 0xafc331807f0daa 0x33c04f807b03fe 0x2e0c0ad80ff01ea 0x4c23581090d7a) (w 0x16ac10b817480ff 0xeec28b80568213 0xc3c30486510212 0x1a3c385894d0616)) (q (w 0x1ad4359822f119e 0x12642bf895f0e0e 0x1fc4410831d0f9e 0x1fc0fd870d1036) (w 0x1c1a5846b046a 0x578026 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7261357683376951388025321393684503),(1,856754247476720975063967506451),(2,1842008533760098308),(3,139654957236424),(4,140204713058487),(5,1720444882751512638),(6,13825851550),(7,140204713017525),(8,1139543205399691371),(9,1144053409681064123),(10,140203437547703),(11,1053968765165699183),(12,563006583773552690),(13,520010946260950167778798560975921038475288),(14,7342504655672929123519163965603844),(15,382843905034723349),(16,139652406165625),(17,131405465510039),(18,2089050),(19,1540300897656692758),(20,33069976080143050255253520412621774968399576973342),(21,1787965339641208836),(22,129208120058014),(23,102266796179507),(24,163425616602537183590800834564),(25,572025878260408379),(26,72846340961481884616507545),(27,140203169054772),(28,6937309544818164998851397186502660),(29,116561655300165),(30,9408974517202610217113),(32,13423018121),(33,36270652577777240387076114),(34,33854018603831621241389086),(35,72544367765507104617062536),(36,111234309995293603218694183),(37,42041703642714585734244390917127848089),(40,200569863221943476769842831394),(41,1941693),(42,1491096),(43,9372085532107277516981),(44,1720444883825385534),(45,9298212921440498843690),(46,76776124661008969470795957),(47,1630372891680661578),(48,1720514154400170071),(49,589330491652073076290328526938),(50,72846267097939997462438041),(51,628946084140190170775878049850),(52,222656339492894),(53,4685981958111276711986),(54,959373385405841557),(55,7895769479478384484402),(56,1080992561953177711),(57,7969952816527339593890),(59,131957033582792),(60,16107577515),(61,15436021862),(62,115461787800168096466690110),(64,14429880441),(65,1153040265822584984),(66,532378297377559458384792715415),(67,10201530392),(68,127008023060642),(69,1144032515134046232),(70,72543444955364978817089627),(72,2576165632286577440683688525545496),(73,14430134434),(74,572025878260408382),(75,127242468005662085500534803),(76,127008827957397),(77,12080578612),(78,8539137105077752467165641940647940),(79,14228062292),(80,14362280022),(81,13422755912),(82,8855473086661120696432),(85,233653805047855),(86,1761460),(87,1531270608053510173),(88,873797844385079445),(89,70125556782979528468431001),(90,117112149827765),(92,8671010155021345276062),(93,9335007368884191142040),(94,118211393167510),(95,8818602140153620652183),(97,15975290243231277899801),(98,16912449656),(100,17114234932),(101,297131906443057227474093228055),(102,4694826836850772840212590222060745470091943940),(103,16107110512),(104,12214796342),(105,1085498367583617144),(106,14295867482),(108,118209781891125),(110,968380584794800279),(112,109417084915129651878133802),(113,117660026429592),(114,574469165813545554062840373399),(116,14429905049),(117,1058448729051668643),(118,65289152325561135817457800),(119,2576165633495244996879034851221508),(121,127007083389081),(122,15704457322),(123,57496048243681028154501865471728066638),(124,8892371085555127460006),(126,589434359556551355856637548077211856322564),(127,983045),(130,140203236450487),(131,140203907252276),(132,88256049452884509312983074),(133,102814874558554),(134,100616522104934),(135,1044935731011936392),(136,9372081028507381710934),(137,1711506409349611640),(138,1022658461473636684649176801284),(139,1040449725516964023),(140,1144052859925217400),(141,140754603090107),(142,210473383277854998450246139908),(143,69827109437499),(144,1724932538856071221),(145,8855274894738385141870),(146,1490997),(147,98964436090941),(148,139650191523903),(149,140204712616119),(150,118210520662199),(156,108202661236107752769863710),(157,1486237360290619461),(158,15533122346360974778418),(160,14094852773211485650975),(161,927846539149631608),(163,1044948926493917337),(165,4612127421224354021426),(166,8560329705972787765399),(167,110513066582169),(168,9372081028500267262014),(175,127008023060633),(177,1144052856300437614),(179,15704457315),(181,229256563802165),(182,1144052856032034879),(185,16980091051),(186,1315079681447600162),(187,4649007395823642066974),(191,4746608772218712112815189873090613),(193,1612349146650828835),(194,69825901027375),(195,1324087980348203042),(196,1787985130246430754),(198,124259109626037),(201,140754468823227),(203,15237848374478392541266),(204,9372031483962671448247),(206,1491124),(207,16980025497),(208,1148536115969843353),(209,9298240003512543969374),(210,16980074677),(212,1085464278360948888),(213,127554960015496),(218,1053958874459996247),(223,115461787683040419885072408),(224,202317723689007),(225,16912908412),(226,14094393462680986837086),(227,1080990917652308121),(229,14295916634),(232,1342104578082299938),(233,1085496715363393709),(235,139103993028671),(237,1044962119760928949),(238,127008022913177),(239,8892371093803075444872),(240,1085494516071694494),(243,1486240109874995269),(244,116560313131092),(247,17047126142),(248,1765480880501809182),(252,65289927304998209281343639),(253,17046683768),(255,12483231802),(257,76775460555692771173154999),(258,15436513382),(259,14227791877),(260,1058472920455176358),(261,1144019320927740062),(262,1823999633479925764),(263,15503909065),(268,1022656044101626319253721800708),(269,3615953696699328118806),(271,1080991465596043400),(272,1071986469458436186),(274,34897321551336402424615332918909596716364139552772),(281,1071983719337189542),(286,140203236335799),(287,25234997372),(292,138554169589796),(293,103366241132692),(297,11437553315291882373142),(298,14430134362),(301,9371783759592605114504),(302,855784545655709849),(303,14161297498),(305,968391030155305118),(308,129206375243866),(314,1148544913002537143),(316,129206240960602),(317,1744986),(318,11585118260682169860122),(320,1679450),(321,2072666),(322,1286234),(325,127008828219545),(327,76773652545041582827331666),(329,1414180314733256735),(330,128653934657657),(332,463922444504834115),(335,9408893385879266435123),(336,1409114),(338,1860040527677186101),(340,103367843513966311900880969),(342,17114734775),(343,119311441002568),(344,140204712771767),(347,968390480398811160),(350,1085478023397286041),(356,1720444883556589615),(358,8523355139287643758741),(364,1040450275608535235),(365,140201558532279),(367,1071983720075436215),(369,1783477685348655150),(370,1144046259230605375),(372,1441255788768526368),(374,10201530423),(375,140754602877141),(376,68723436609562),(377,10201530421),(378,128451984265228652957433923),(380,14228742341),(381,1135017065582338117),(382,1474712),(383,12080840825),(384,945862964699620291018473824308),(385,1148520721397252198),(387,1720514154399981630),(390,118211728056404),(395,76472491145444577565401269),(396,873798944165216409),(398,117661972283475),(399,9372081028507381481530),(401,38387564236879121132699652),(402,4685936919366223913033),(405,572013783364026447),(411,186923084324941),(418,1040456322788065461),(420,14228693186),(423,224855362748446),(424,9372081028507381694548),(425,14295670949),(428,572025878461530172),(433,37782547852687605120819250),(439,213860246470686),(445,1657521483037859919),(450,8892402629444485013660),(462,118211594346649),(463,202317723590735),(464,210015244394575),(468,1540292101295194191),(475,105011884302446),(477,1513254010252525640),(494,225330175238654026754770034692),(495,118210252169369),(498,140204713009335),(499,210015244656687),(501,210015244443679),(502,9372081028507380973679),(504,131407411994782),(510,131953475919984),(512,14295670937),(533,217708537167902),(539,210015244476447),(543,860270550479233111),(548,1558297154224300058),(549,1558295504554115098),(560,215509513912350),(570,1720444884227907663),(579,3505286745255513014302),(582,127008023060630),(583,9335124487216131694765),(584,1751936541212688388),(592,1612349146651091011),(598,22884966468),(602,572004986935042073),(603,68724040630308),(613,572019282264277054),(627,31133455808773400576704534),(641,139104127639708),(642,140754468823228),(655,563012082740985903),(658,1769950939722170372),(669,132507192090782),(672,132507192058014),(673,17114734779),(674,181974409265182),(678,140203773485214),(679,9372081028507381202968),(683,8670987630974753603747),(684,129208120172757),(685,860257355937046615),(690,1823994135250616324),(696,68726054101069),(713,227054654545955),(724,216060678782980),(733,255041944849009797557095907332),(738,8376907545459164328668868339261444),(740,225328059175747842285173432324),(742,13134545697975621091346),(745,66526561083465),(747,3416189),(748,2877935295169953021982),(750,72846340961476385917362334),(751,3547457),(752,27985420341),(753,12617982821817884336153),(754,7464768567526741854268912224682012),(758,1745068),(760,12147916837),(763,233103042428978),(765,231453774987314),(773,3219749),(775,105011884269662),(777,102264782921786),(778,3252519),(781,3219755),(785,3449143),(787,3383611),(788,3416379),(790,3383643),(791,563003835598676018),(793,3416411),(794,229254751731762),(795,3219787),(801,3481929),(802,562997787881930811),(803,1062978719843999914),(811,132504641650841),(813,66526158405705),(814,3449173),(817,210015244632123),(819,572025878260408375),(820,186923084324932),(822,132506923622583),(827,4686035994709265440823),(835,195719982653513),(839,3416427),(841,3481963),(842,4685882870121233834009),(844,1085498367583903945),(847,3481969),(850,1630363545429139498),(853,76171182144862937689981130),(854,563001636575395914),(856,1540281106178498585),(865,1720477324451766382),(869,209462670016532),(871,69827377872958),(876,3449189),(881,118210252169375),(886,1148547113099509926),(888,1720444882952609847),(889,186931338715141),(892,29621818896386251586707506),(897,66527030820914),(908,210015244501051),(909,1612358492768493606),(911,118211795869897),(913,465523227511552004791115300514372415275012),(923,210563054059570),(925,8121016356),(931,231452701007907),(940,68727060938832),(945,127008023158985),(947,1053944575775555645),(951,2072748),(1045,117110136406169),(1050,68725181661257),(1055,25502392373),(1056,1720444884026351671),(1063,68725315903561),(1064,12550840493),(1066,8781708649255677542556),(1070,23891632196),(1071,15772475602),(1072,463922444504834121),(1075,972882533544042632),(1076,3481959),(1079,4464575988282216226838),(1083,199018987479114),(1084,1878054926186668085),(1085,199018987479082),(1092,23891599396),(1097,11585127268431583174682),(1099,108211478892380371997573199),(1104,3383679),(1106,3416405),(1107,15503704247),(1108,441399498230013972),(1109,3615944689499939045396),(1116,3416445),(1118,25502392379),(1122,1860056470931521615),(1123,210015244378174),(1126,16980517051),(1127,3416421),(1130,15503646870),(1131,3137657),(1136,1612358493171146790),(1137,196819494158374),(1138,196819964190790),(1139,1612358493171146822),(1148,2941285),(1150,3383639),(1151,3449175),(1153,210015244501047),(1156,3137661),(1158,8781708652557031366857),(1163,69827109306430),(1164,1612358492768493638),(1171,196819964190758),(1172,972895731106373785),(1177,1024121),(1179,8389410884),(1181,8120975428),(1182,17114734827),(1183,195719647109193),(1190,195720251088973),(1192,118211795673241),(1194,23891632164),(1195,23958888508),(1197,1071983718196240547),(1200,186922815889428),(1201,631414709925937440259013025928),(1202,1720444884228071518),(1203,186922815889476),(1204,8892393620597372223599),(1208,544983389372465174),(1209,140203505017022),(1211,227055728476210),(1214,69827377741879),(1216,3449191),(1217,572015983460925502),(1222,69827377872990),(1235,1540300897656692806),(1236,1071985919434211494),(1238,1139539911093215405),(1239,132507057873052),(1240,963886874597425235),(1243,104465886863513),(1254,972895731106373791),(1257,195718774595620),(1261,102266125508775),(1262,16980517045),(1273,1720444884228071486),(1275,195720251088969),(1283,117661368910023),(1294,25569280068),(1301,1720444882751512631),(1302,1531278304836354068),(1309,17114833134),(1311,186923084324884),(1312,112162871140533),(1313,128654941036650),(1323,186922681647171),(1331,1062978718233223331),(1332,127558852821175),(1336,65289890285396626838331528),(1339,102266796220537),(1345,3615944689500274728985),(1348,1720444884227645487),(1354,202317723713581),(1355,202317723713583),(1356,1080995317913796767),(1364,66526158405709),(1366,8121016388),(1368,23891075107),(1369,12752183459),(1371,959370086870974617),(1380,8560329705972787765414),(1386,12752183471),(1390,1085495065693233288),(1396,68726054076466),(1400,495452589698752585),(1403,69827377741883),(1406,1044962119291003016),(1407,231453305249860),(1409,69827377872955),(1410,9372081028507381432372),(1419,963877533245440151),(1420,64685132308770366667554967),(1421,7896107292886314451095),(1427,9335124487216131555484),(1430,138551150198949),(1431,1135024216569454745),(1434,1040442026653696164),(1440,117659824758870),(1442,65289927318509008163455134),(1444,8855473100951147896918),(1447,17114833086),(1449,8892402629997261095087),(1451,1148549312122437783),(1464,1715930288813129778),(1466,1153061706769293465),(1475,15503868067),(1479,1080981572541087827),(1480,1612347497383387183),(1482,1603420021513486404),(1485,139651869827258),(1487,104465886896278),(1499,14130669882906021371977),(1503,17114259631),(1510,13134982602668437577786),(1518,1135024768069632083),(1522,1053944575909773375),(1524,846827157684301983855143534674),(1526,8781713157804248031390),(1527,441400597942927410),(1529,12617949357),(1546,9372081028500267327595),(1549,138554169589859),(1554,12550856879),(1560,9298122893429356421191),(1561,14094393464882962882622),(1566,14094267337698205089876),(1569,3088509),(1571,23892369506),(1572,208915598319645),(1574,1058458075168858268),(1579,13208440770560141221967),(1580,572025879334281310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1b8415f83cf01dd 0x9b403387950f2e 0xf3c09040679486 0x28404d81ff0cc6) (w 0x19c04f807102ce 0x206c18e828e80cf 0x11ac02b806703f6 0x3a43c340578026)) (q (w 0x19e13387b504de 0x27cc15c83df0c25 0x1fe28a86630d86 0x2a541cd815500a1) (w 0x17c028c87b0abe 0x1a3c34f894d12aa 0x1b5436986d70db2 0x1fe11a851500fe))) (q (q (w 0x1acc450820f1865 0x19c03f8be50afe 0x84040834b061a 0x253402884b28043) (w 0x1b5c36c868f0d3e 0x198c26586d50da6 0x3d41a58235057e 0x59c038809f019e)) (q (w 0x15c01081fb03fe 0x14623580070026 0x14404d817f0505 0x33c038816703fe) (w 0x4c02b802103f6 0x1f2009c00708d6 0x12e414180450586 0xaac1f580a509ca)))) (q (q (q (w 0x1acc47e83a91142 0x2e3c00987f90afe 0x234141402188d6 0x2ea010c3fd0042) (w 0x91405b81bf0572 0x140c46b82ab04de 0x156c3fa404588d6 0x1743b784a3135a)) (q (w 0x146c0098283008a 0x11ac0f440458042 0x18cc47e80f680a3 0x15fc35a86b3114a) (w 0x7c431b8b4100af 0x14842728283086e 0x1442bf86b31142 0x860108013008a))) (q (q (w 0x235c022c1d70b41 0x61a010c0210026 0x123c3b7405182ba 0x33c28d807b0946) (w 0x1f600980210a22 0x17203fc2df0249 0x1760c984a30b2a 0x93c018808f004d)) (q (w 0x2384250806b02ba 0x23fc4c0805d00f6 0xa0c022847b0daa 0x3fc1398013046a) (w 0x27c05083cf019e 0x9e03e846b0042 0x9ac09281c7010d 0x9c04d80070063))))) (q (q (q (q (w 0x311c02540458042 0x34404d826b010e 0x2384190818104c2 0x11403d849711ca) (w 0x18436a86d91302 0x28403e80270136 0x860038021019e 0x14840f8863700ad)) (q (w 0x2c38c82e50f7e 0x1394235828308f6 0x9e46b83eb0026 0x9c13382df0f59) (w 0x8400980070946 0x11ec14140278a22 0x15fc35988a1038a 0x9e01080271692))) (q (q (w 0x1341dd82e70ac5 0x1aec452869f0bca 0xdbc2bf86510d6a 0x16843e484830586) (w 0x30f433183eb0b3e 0x1eb2022c8d70696 0x9bc133877f01e6 0x14431a4045808a)) (q (w 0x125c30b8869097a 0xb0403486b50d76 0x11d41e7857f0f8a 0x198c1f585a107ce) (w 0x12e23588d7187a 0x48c025811f0f81 0x1c013846b008a 0x53c02a40278042)))) (q (q (q (w 0x7fc15f8306808b 0x6b40c082528097 0x127424d80790196 0x17ec01f84db164e) (w 0xbc0688055008a 0x11ac04f83cf03fe 0x128c03f809b0c46 0x128c02586d505be)) (q (w 0x146c290852300f6 0x8400980070a22 0x12e01380a1019e 0x6b40d7817d13b5) (w 0x191c023404d80f2 0x13d427c82f906c2 0x140c03d84db009a 0x10ec01f8495092e))) (q (q (w 0x67402a85fb008a 0x29a2022c46b005e 0x2222023c4a309b6 0x8c4248860902ea) (w 0x12431a8879045e 0x1ec24b88e10942 0x1b6436980ff008e 0x1b5c34f86d51302)) (q (w 0x1b5402280cf0cc6 0x7fc1e7804b0cc6 0x84013809f0142 0x86009800708d6) (w 0x7bc137819f0f19 0x86010802783f6 0x256c044404580ce 0x36c04240498672)))))) (q (q (q (q (q (w 0xb4c168800d017a 0x2fc246404b862e 0x95420840498092 0x8bc54b85d8809b) (w 0x11fc1d1844680a3 0x1204080844880af 0x239c470805700a2 0x26042fd86330d3e)) (q (w 0x14636a86d30dae 0xf440d286c30f4e 0x1ec4141851b092e 0x67402a87ab02be) (w 0x114003846b0f76 0x1e0a02bc2670042 0x3a417f405d81d2 0x19e074877880c3))) (q (q (w 0x19c028c0510cc5 0x17424b851b0096 0x22c15b83d10092 0x99c02b80610506) (w 0x84009846b04de 0x1b0a022c045000e 0x125c1e8802f0e6e 0x1ec14181a50a36)) (q (w 0x1c0ce805502be 0x27c06781fb0042 0x7fa02bc04508d6 0xa0c02583d100a2) (w 0x146c24b80d90136 0x15c126804900f6 0x1140fd80cf013e 0x1c23580130042)))) (q (q (q (w 0x1a009c9dd000f 0x4c0ce4021919a 0x17040b985048027 0x13f429a84a309ea) (w 0xf2426f8568808b 0xaa42d380a30a22 0x35c0f0404988f6 0x2ba025c2ff11aa)) (q (w 0x184180405187a2 0x1acc450828304da 0x4c46689dd0afe 0xbca013c027000e) (w 0x440034057873a 0x4601381fb01ea 0x21e433280490505 0x28409e83cf0daa))) (q (q (w 0x1ec24b84fd0b82 0x26c0ff8223057e 0x11401080d913ba 0x27c00889dd0136) (w 0x1c009802703f6 0xeec084400788d6 0x154416d40118ca2 0x2fca009ca3b169e)) (q (w 0x1c007876f00a6 0x8613680c8801f 0x672013c007001e 0x14400e4045801e) (w 0x18ac34886590526 0xf4407f813d12ee 0xabc041401d8446 0xac404383af1506))))) (q (q (q (q (w 0x16dc00780c916ea 0x94235809f07a2 0x4c0048a3b1532 0x59c00e800707ca) (w 0xf940ff851101ea 0x27c022812b1476 0x324012846b004e 0xcda003c007001e)) (q (w 0x26c2004c313095a 0xf3c3cb400f87a2 0x16a425840138f2a 0x10ac5588188803b) (w 0x11626d890c804f 0x12604f803b17dd 0x1e8a028c23b1151 0x14e2bf80071886))) (q (q (w 0x14a02ec2550825 0x19b40ce405384da 0x28c028804880c3 0xbf40b3819d01e6) (w 0x27c05083cf0136 0x672028c06100a6 0x14617e805103ba 0x21ba030c0070385)) (q (w 0x19e24289170266 0x1c6c02c81f70b75 0x1b2c624406b9232 0x1c2ba823b018a) (w 0x1e44ab85cc80f3 0x8dc113809f018a 0x163a03cc07b000e 0x125c4bb86c1024e)))) (q (q (q (w 0xbca03ec007018a 0xf3c05084231252 0x67403c807d079a 0x14c03d809f0136) (w 0x88c14f407980a2 0x8e411d88aa80fb 0x1fe24b809f0aea 0xf341e780570141)) (q (w 0xec03f819d0df2 0x27c04d80790146 0x14c028807b092e 0x1e4c009865a80a3) (w 0x67417f80f303ba 0x9b4582401384da 0x4c0108057800e 0x157a009c1e900a2))) (q (q (w 0x8623081f10742 0x1e60b3807d12ed 0x414051884f0141 0x1fe00380c505be) (w 0x19741208a2d0961 0xec36384b70db2 0x26c0938031107e 0x4c0628051013e)) (q (w 0x28fc04f4081800e 0x1974444801f004a 0x24dc2c686c70db2 0x27c03d84970136) (w 0x20408c8007018a 0x4e00380510026 0x18a00fc27909f5 0x4dc2a240518946))))))) (q (q (q (q (q (q (w 0x27cc0fa83a503ce 0x2e54070805f12ca 0x17e003855d1032 0x193c292837305e9) (w 0x16ec1a78461134e 0x18e2ba82310282 0x143a040c0070f99 0x1c2864083800e)) (q (w 0x22e00382b48113 0x1f7a046c0070ff9 0x1c413408f800e 0x2be0038810814b) (w 0x1fba05bc007103d 0x1c3c540bb800e 0x31600380c4817f 0x2062064c0070f71))) (q (q (w 0x1c38440d9800e 0x38600386aa81b7 0x2fa2077c0070225 0x1c08c40f3800e) (w 0x416003823e81ef 0xd42084c007165d 0x1c1244113800e 0x47e0038c1a8233)) (q (w 0x2f72088c0070221 0x1c17d4121800e 0x49600381628247 0x542095c00702d9) (w 0x1c2a74133800e 0x4f600383ec826f 0x2cb20a8c0071829 0x1c6184159800e)))) (q (q (q (w 0x16e003805a82b7 0x68a0aec007063d 0x1c01e415f800e 0xf60988446800f) (w 0x2e20b0c2d3136d 0xbba0b1c00d067a 0xf2403241658b7a 0xb4c5cf809280cb)) (q (w 0x242049c9cd01be 0x11b4059409180ce 0x6a059c06509be 0x120c32188691142) (w 0x19c04886bb0d66 0x2cc3c9857f064e 0x674126855d0026 0x1e9405687970f36))) (q (q (w 0x6e17f80e704da 0xb143a385d911c5 0xd6436386850586 0x11ec192883f02d6) (w 0x7ec126827b07ae 0xc9c24b80c5024e 0x26c00980b30146 0x1ec05680a1033a)) (q (w 0x6c04d82f30036 0xa94360883e8037 0x21c5ba80a107ae 0x3d40ff826b093e) (w 0x16f4030826d040a 0x9449e8107002a 0x12c00dc19d0036 0x2c0c0ff404b833a))))) (q (q (q (q (w 0x21c0fd825d05a6 0x144429e8541021a 0x12c04d80d304d6 0x67400d84b900c2) (w 0x12e0e785ec8037 0x18605086b1010d 0x24620d89cd1689 0x6c07b801b00ad)) (q (w 0x15c136803680af 0x9ac4a88086815b 0x4c0568057006e 0xdc11180188167) (w 0x9405083d703fe 0x31403d80b300ae 0x2dc407740d3815a 0xdc07a807d002a))) (q (q (w 0x2cc05083d700f6 0x1f602b8025015a 0x9642d880d70a99 0x21c06980b385aa) (w 0xdc056807d04d6 0x60c0dc403780ae 0x15e28986a51722 0x9ea01bc0370339)) (q (w 0x7ec15f80130016 0x9ac04381dd0142 0x1784369819d006e 0x2e029809b018a) (w 0xe0c0d885c904f9 0x1bb450380e109f6 0x1e424a849b0a8e 0x43407f85fb0e8e)))) (q (q (q (w 0x189c05083d70972 0x20fc363804b0d82 0x77406280130446 0x940ce826b010e) (w 0x14c04d80310016 0x14c0ff801b006e 0xd6423d827a8017 0x229c0fd82b90026)) (q (w 0x774050800b0606 0x49c0ce826b010e 0x12e402980c50136 0x4e11a800b806e) (w 0x37200dc3530015 0x14ec19a833117da 0x108c4e6804d00ba 0xa144d7403184aa))) (q (q (w 0x47403140318062 0x50455482c900d6 0x125c4348c570462 0x1bcc37740378b26) (w 0x1365e687be8097 0xbdc56e85ed0691 0x10ec32b803f06ca 0x14e00583c909be)) (q (w 0x176005819501f1 0x18e2a08b530019 0xccc03180b101d9 0xfc32b8afd03be) (w 0x2c1e484d30876 0xd941ca808880c7 0xf2421d803f15ba 0x5640ed406b8016)))))) (q (q (q (q (q (w 0x2c26d82cd048e 0x14d426a805080f3 0x1ef42e987be80a3 0x2260c6800a80fb) (w 0x1ca03ec8bd00f9 0xf845c3841b05b2 0xa5c02640738016 0x233c45c858f0ece)) (q (w 0x10412d80dc809b 0x65446a81dd0466 0x17c408c409b8016 0xc8426789a90132) (w 0xb740608b570812 0xf5c0ca88a711aa 0x15b204cc00b004a 0x2f2056c3c30a72))) (q (q (w 0x1c0a042c00b010a 0x98c0d44037806e 0x6c121808b043a 0x100420d89cd08da) (w 0x2045c00b016a 0x125c35d800190d2 0x15fc195806712e2 0x484047808d02b6)) (q (w 0x100415e80e90176 0x2bc052826f017e 0x19e005824d1266 0x2a05ec2670191) (w 0x29dc05e40c98802 0x2c200805481a7 0x19e03380d281af 0xa2c58c40dd8332)))) (q (q (q (w 0x2e6c56481450bba 0x1740ca88a711aa 0x19e03380dd09aa 0x53c03189af00d5) (w 0x2f2031c00b09aa 0x19e033806b9266 0x175c0578497006d 0x228435d86b5079e)) (q (w 0xde2bf86b311fa 0x81c01b89330149 0x57408980e90222 0x2a01bc0c900ce) (w 0x80c02640dd8212 0x892026c57f0d6a 0x29405b85a102a2 0x20405d808f011a))) (q (q (w 0x18a4450804b009a 0x1ad435988cf114a 0x229c15c80dd0afe 0x19c01b81dd038e) (w 0x9bc09b403781a6 0x91c0ac82448097 0x26c0718b1700da 0x1e45cd8023028a)) (q (w 0x19c02588a711aa 0x1e6005803700aa 0x65402382951669 0x23540a282e10402) (w 0x154033804b114e 0x2e408c40d3806e 0x69c0268b1b02de 0x80406980410136))))) (q (q (q (q (w 0x2e6c011814505c2 0x12c0ca88a711aa 0x1e401b805500ce 0xe410c80108047) (w 0x2ab444480ab0616 0x21a447e8593112e 0x1ad435d86b3119e 0x23405784970012)) (q (w 0x20405d8105016e 0x8f4003893301b6 0x94074800f0696 0x2c00984010046) (w 0x8c03e8024800f 0x262bf86b51172 0x2343438099015d 0x23f400480bb011e))) (q (q (w 0x15fc35a86b3119e 0x8c20080e9000e 0x962003c06b0016 0xb6c5598ad503f2) (w 0x2600580b50e3e 0x1c007c26f017d 0x3ac00540079266 0x2c0e982a08023)) (q (w 0x2354145814c8047 0xd201bc4d5114e 0xd626a8255084e 0x4ac05783211305) (w 0x29415e80630cae 0x48c49d40398016 0x2ec06c811f0072 0x1c49984010046)))) (q (q (q (w 0xaf405e40398016 0x3ca025c00b1266 0x3a401b808d08f6 0x2c20080bb07a2) (w 0x15fc35988fd017a 0xe449980a50096 0xe612a8116806f 0xde01b8543000d)) (q (w 0x2a025c1790015 0xa9c005404d82fa 0x19e122800a80c7 0x5d2035c01304e1) (w 0x290400540138026 0x1f657e800a80f3 0x2a040c2470015 0x2144005408f97e6))) (q (q (w 0x2ee0e9800a8133 0x2a05fc14f0015 0xd1400540d381ca 0x2c6058800a81b3) (w 0x2a06dc82b0015 0xaf4005406d80da 0x386087800a81bf 0x2a072c24b0015)) (q (w 0x2d400540eb956e 0x2d653380b08017 0x229a059c0b30029 0xae409940ed8c1e) (w 0x1c01c83df015e 0xe60128933006e 0x23423d80ed02bd 0xdc05980a501d2)))))))) (q (q (q (q (q (q (q (w 0x61a076c933000e 0x2bc493873b02a6 0x9344998037027a 0x30940b18318815f) (w 0x44057819502c2 0xfac2158615000e 0x21a4450805f07ce 0x1acc46288cf0d1e)) (q (w 0x48408286b50d76 0x29401c808d04f6 0x24cc01b80b7004a 0x1e49980bd01da) (w 0x4624082cf0b45 0x13a201bc0bb0bd9 0x35403c40398276 0x155a02fc57b01b2))) (q (q (w 0x12e251804b031e 0x1e0038933001d 0xa24143810b1899 0x214006400f80f2) (w 0x1e600380c4801b 0x2632042c00701fd 0x1c03c81fb002e 0x7ec00b8b02811b)) (q (w 0x152052c00700f2 0x282045c0c90116 0x7ec13d808b0066 0xce03c800703fe) (w 0x7fa045c2f70691 0x2be003807915ee 0x121c31381311125 0x49445e852f0d82)))) (q (q (q (w 0xbc0a58185015e 0x7ec20180e901a2 0x7fc14b807b092e 0x1c03c8033013e) (w 0x2de5db8718815f 0x125c49f88f90271 0x17dc000821a8177 0x8bc05d4001892e)) (q (w 0xcac05b84850002 0x93406f80a3064e 0x600383cf01ce 0x65c05bc6c11179) (w 0x2bc05083cf0002 0x7ec0ff807b092e 0x1c03c8033013e 0x197452b80428003))) (q (q (w 0x1b1c29785310902 0x8c4117812515ee 0x125c0a583d10b22 0x27c0fd81ff052e) (w 0x7ea057c079000e 0x1c03c81ff15ee 0x4b409782e08177 0x69c11084870322)) (q (w 0x874288852f0a62 0xa840928501009a 0x100c01880410176 0x2bc0ff80a503f6) (w 0x1c000803300f6 0x140410e89688063 0xf2426f82a1024a 0xec322404d800e))))) (q (q (q (q (w 0x29401880a1009a 0xcc057809f03fe 0x154003807900f6 0x287445e40018002) (w 0x242402c403180f2 0x3c202cc0f5009b 0xcc44d782f9016a 0xfc05f836501a6)) (q (w 0x109c1e484df0cae 0xec49b40a58192 0x1c03c8497015f 0x2d40528058816b) (w 0x7ec06480e90252 0x1e4003800100f6 0x24c612800c80b3 0x24e05a80550846))) (q (q (w 0x1ec04980990bd9 0x16600380590002 0x19432b808b028d 0x5c57880a309be) (w 0x164050809f03f6 0x1ec000827b0046 0xb0c026408b800e 0xe44b3404d80f2)) (q (w 0x1b1c364865d0d26 0x3d424b86370b1a 0x1e404f83cf0656 0x1342304039800e) (w 0x21c25a832b0072 0x28404f83cf0116 0x401180f5002e 0x1ec0fd805904f6)))) (q (q (q (w 0x316407a4017800e 0x11ec000807b006e 0x16405081fb002e 0xba2011c00700f2) (w 0x52410980670bbe 0x29c405680b10db6 0xbdc4d783851206 0x3440948075028e)) (q (w 0x195c01f80bf0876 0x23400080df00ca 0x27c43080a309be 0x5c23d807b0046) (w 0x1c02c80a103f6 0x15c41b886ac8003 0x12d414c834f0c9e 0x14bc2988001010e))) (q (q (w 0xf5c03d84970a22 0x8c04f808d09ca 0x2840fd801708f6 0x2634003807900b2) (w 0x2840fd801708f6 0x603c800700b2 0x2004c41d0011 0xab40cb401782ca)) (q (w 0x27c2c783d10d82 0x3d424f8025002e 0x7fc14b807b127a 0x1c00085bd0236) (w 0x2dc0ff401780f2 0xab42a18023832e 0x1ec49e80f5093e 0x9400b80a107ae)))))) (q (q (q (q (q (w 0x600380790002 0xcc00081cb00bd 0xce02e8000802f 0xde01980730001) (w 0x28446a843f114d 0x40fd8017006e 0x35c15680d7000e 0xd601a8000802f)) (q (w 0x1e4011c1670045 0x121404e4037800e 0x25f4363852d0a56 0x27c1e7858d0d9e) (w 0x1e4042816701ea 0x19b40004039800e 0x28400b8053036a 0x2026c007006a))) (q (q (w 0xe40fd405180a2 0x144003812901a2 0xd40508053009a 0xd60038025002e) (w 0x65402081ab0541 0xd400084d500ba 0x19a201ac03500aa 0x2bfc36340398076)) (q (w 0xcc01d809f0b1a 0x1e40038017006a 0x1a6432e80388067 0x163436786c70a22) (w 0x5c04f80350002 0x1c019812903f6 0x199c050400180f2 0x34401a81fb0002)))) (q (q (q (w 0x600380790066 0x449e85430045 0x27c01a83d10066 0x603c8007002e) (w 0x5e0008007019d 0x2400682dd0dc5 0x1aa004cbbf0342 0x1b0418582190c4a)) (q (w 0x7fc2c6809f0062 0x93407380b30192 0x2841eb807b092e 0x21407b80250012) (w 0x360008079000e 0x260434f837b0085 0x8bc28f80c305d6 0x1b1c36486cd0462))) (q (q (w 0x2ba414881ff00da 0x23c04c80810b1a 0x1ec24b85ed0036 0x21c01280a107ae) (w 0x3dc004800d01c6 0x403c8007002e 0x55c05380428037 0x22244b085e3112e)) (q (w 0x197447f89810156 0x1b1c364830b0db2 0x27c317858d126e 0xf5c00680870036) (w 0x1ec24b80090142 0x5c00380f7004a 0x7fa004c00100f2 0x96445c82d5117a))))) (q (q (q (q (w 0x139c47180c10d0a 0x24405083d7064e 0x104070821f0302 0x1ec24b80c90016) (w 0x2403b80a3004a 0x1e400380f7177e 0x2bc03c400b8002 0x2cc06e400d800e)) (q (w 0x24005800c8037 0x26003807b092e 0xdec13b815507b9 0x260434f86271112) (w 0x1b24360851f0db2 0xaec17880190d8e 0x7fc01788bd052e 0x9400480d100f6))) (q (q (w 0x1e400b808501ee 0x35a005c001000e 0xf422540198012 0x2a5402b402387a2) (w 0x10c01183710a26 0x18b430f864f06f6 0x260434f86930156 0x1b243608565000a)) (q (w 0x8ac18583130d8e 0x18bc49b858d045a 0x2c1398019013e 0x1ec07b8497004a) (w 0x1e400b800901a2 0x160008085000e 0x1b1c2c640098972 0x394041400b80f2)))) (q (q (q (w 0x13d403e82690162 0x2fc27d801f10aa 0x9dc04381b1007e 0x1b04288862704ca) (w 0xbc45e82971606 0x34426d84a303fe 0x1c0028001008e 0x219c105401980f2)) (q (w 0xa04150800f0356 0x11c26d803f0876 0x4a400c8055000a 0x14003804703f6) (w 0xfc404d8202801f 0x3c46a88a7028a 0x12140134019800a 0x23fc065840704a6))) (q (q (w 0x126c24e86d90c46 0x27c1e780490016 0x1c00485210a46 0xb1c367400b802e) (w 0x4c4243401f80f2 0x14840058af705e2 0xbc13d801f0a46 0x7ec0ff801901a2)) (q (w 0x5c0038079001e 0x12c12f885e8017 0x229a005c0050016 0x3e00280070286) (w 0xb8404d80dd1635 0x6540a280b907e2 0x1402388d5114e 0x40c19183628033))))))) (q (q (q (q (q (q (w 0x2c0c1788af70202 0xbc03c8017010a 0x2c0fd801901a2 0x28a00cc00703fe) (w 0x27c023801f906a 0x9e03c8007000a 0x224c13f829b0375 0x231c0f880cd0c36)) (q (w 0x210437885930022 0xbc16386771512 0x2284313802701a2 0xf442c686c70d82) (w 0x13940ff8019013e 0x21403c800b03f6 0x28200cc007002e 0x3c15c8209012a))) (q (q (w 0x1e400388a7032a 0x4a434a400f800a 0x156405080c9010e 0x2c00c800f01a2) (w 0x9e002800703f6 0x344515820f0141 0x1b044508019001e 0x140fd800b0b1a)) (q (w 0xa019c079000e 0x18dc00e8013009e 0x841fd849d0c16 0x28c01d89d3001a) (w 0x18b454480110066 0x1b6432e869f1142 0x163436386c90d82 0x344013809f07a2)))) (q (q (q (w 0x13940058019001e 0x5c042807903f6 0x3241764003800e 0x14251808901a2) (w 0x10ec4b1400b800e 0x99409f8087007e 0x114016807512e6 0x151c251807f01a2)) (q (w 0x7c00280070006 0x94005809f07a2 0xe03c80070006 0x2e001800701e9) (w 0x7ec03883b7114d 0xc002800700f2 0x4a4367400f8002 0x1e400781fb00e2))) (q (q (w 0x600380030002 0x94000400f8b36 0x4e3b180048023 0xda00cc58d00f1) (w 0x7605083d7047a 0x1400380110026 0x17b200fc0030002 0x5402a80eb00c6)) (q (w 0x5bc00f80010006 0x6436386d912aa 0x1cc002401f8016 0x36c03080428043) (w 0x146428b81ff0462 0x5c00580070022 0x32c1718406804b 0x9400a80d10056))))) (q (q (q (q (w 0x21740b781570612 0x1b6447f85fb12aa 0x2841eb80190d8e 0x59c00f80a30042) (w 0x1c00885190a2e 0x2c0018001010a 0x83c0514019802e 0x163436386d913ee)) (q (w 0x140038019013e 0xba010c0790016 0x40028007047a 0xb8c3918022804b) (w 0x45411680cb0856 0x284012801501a2 0x145c31781570042 0x18b447f83d10a32))) (q (q (w 0x25544fb80a30d82 0xc2c2c686c70db2 0x6404f8167126e 0x1c00880850012) (w 0x5c03c80030002 0xbc07e40098016 0x5dc329813504ea 0x17141cf81b70776)) (q (w 0xf441a5840303fe 0x1d641c386cd0d82 0x7b40b389370616 0x15840ea869310f6) (w 0x255400486c90d3e 0x27c2c686c70db2 0x1404280070026 0x5c005800f0002)))) (q (q (q (w 0x3e00180790022 0x31c07d80a9012d 0xac034820d0aca 0x6e4068861f0c3a) (w 0x5541b58273002a 0x21dc0f681d5001e 0x1a4c4aa856110f6 0xe1c18586d90d3e)) (q (w 0x1d6449b86c70d92 0x4c04f83d10b1a 0x214008800902ce 0x2c0018001000e) (w 0x32007c079002e 0x140b3800f00e6 0x74007c0070006 0x1c00080050006))) (q (q (w 0x45430e40138022 0x9cc00a81d101a2 0x158443d81550026 0x1b6434f869312aa) (w 0x24dc36386c90d82 0x59c00f809f0b1a 0x3c05083d70012 0xc0008007010a)) (q (w 0x4403c800b002e 0x30c15c80288027 0x6cc0db86930c4e 0x1b043668309114e) (w 0xc4043805b0d92 0x2400d8297117a 0x3400780a30142 0xc0ff801302ce)))))) (q (q (w 0x1400580070022 0xf5c01b800100f2 0x1c008800f0142 0x70417140058006) (w 0x23fc34f84050056 0x1b1c364834d0612 0x16343ac893700de 0x28c002801501a2)) (q (w 0x3c05083d70026 0x5c00881670012 0x1c03c80850016 0x10006) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h54 h58 h59 h61 h64 h84 h89 h110 h111 h112 h114 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476098 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4134,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1144 71),(R Z2167 u122 122),Z3427⟩,⟨(R u71 (R u70 Z342 70) 71),Z1456,Z2398,Z3782⟩,⟨Z596,(R u65 Z1684 65),Z2783,Z3931⟩,⟨Z898,(R Z1901 u69 69),Z3095,Z4023⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4164,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u57 Z1220 57),Z2253,Z3559⟩,⟨(R u65 Z412 65),(R u32 Z1496 32),(R u57 Z2502 57),Z3830⟩,⟨(R u70 Z664 70),Z1746,Z2814,Z3957⟩,⟨(R u84 Z987 84),(R u7 Z1968 7),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4060⟩⟩,⟨⟨Z189,(R u28 Z1283 28),Z2276,Z3653⟩,⟨Z474,(R u32 Z1541 32),(R (R Z2619 u52 52) u59 59),Z3873⟩,⟨(R u71 Z723 71),Z1789,Z2839,Z3979⟩,⟨Z1037,(R u112 Z2042 112),(R u112 Z3304 112),Z4080⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 (R u28 Z1376 28) 32),(R u110 Z2361 110),Z3713⟩,⟨Z521,(R Z1584 u96 96),(R u84 Z2693 84),Z3907⟩,⟨(R u65 Z821 65),Z1849,(R (R (R Z2881 u52 52) u54 54) u64 64),Z4004⟩,⟨(R u70 Z1097 70),(R u121 Z2093 121),Z3341,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4139,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1152 71),(R (R Z2194 u44 44) u59 59),Z3488⟩,⟨Z368,(R (R Z1477 u89 89) u125 125),(R Z2407 u48 48),Z3789⟩,⟨Z612,(R u50 Z1696 50),Z2794,Z3935⟩,⟨(R Z921 u20 20),(R u70 Z1938 70),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4029⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z1229 57),Z2257,Z3591⟩,⟨Z428,Z1513,(R u121 Z2531 121),Z3837⟩,⟨(R u70 Z676 70),Z1760,Z2819,Z3961⟩,⟨(R (R u84 Z999 84) u92 92),(R u7 Z1977 7),Z3246,Z4065⟩⟩,⟨⟨(R u6 Z259 6),(R (R Z1320 u89 89) u122 122),(R (R Z2299 u46 46) u61 61),Z3663⟩,⟨Z487,Z1549,(R Z2642 u123 123),Z3877⟩,⟨Z739,Z1798,Z2844,Z3985⟩,⟨Z1048,(R u112 Z2054 112),Z3319,Z4086⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u28 Z1385 28),(R u112 (R u110 Z2366 110) 112),Z3721⟩,⟨Z529,(R (R u32 Z1611 32) u64 64),(R (R Z2721 u54 54) u61 61),Z3911⟩,⟨(R u65 Z834 65),Z1860,Z2906,Z4009⟩,⟨Z1105,(R u121 Z2102 121),Z3375,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4156,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1158,(R (R Z2217 u111 111) u123 123),Z3496⟩,⟨(R u1 Z383 1),Z1481,(R u112 (R u110 Z2477 110) 112),Z3805⟩,⟨Z622,(R u50 Z1707 50),Z2806,Z3942⟩,⟨(R u84 Z929 84),(R u110 (R u70 Z1946 70) 110),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z4049⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1235 57),(R u112 Z2262 112),Z3619⟩,⟨Z450,Z1525,(R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58),Z3854⟩,⟨(R u7 Z701 7),Z1774,Z2824,Z3971⟩,⟨Z1004,(R u71 Z1997 71),(R (R (R Z3263 u111 111) u123 123) u125 125),Z4071⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u28 Z1327 28),(R u110 Z2309 110),Z3689⟩,⟨Z501,Z1571,Z2678,Z3881⟩,⟨(R Z786 u96 96),(R (R Z1824 u44 44) u52 52),Z2849,Z3992⟩,⟨(R u6 Z1060 6),(R u57 Z2070 57),Z3325,Z4102⟩⟩,⟨⟨(R u71 Z310 71),(R u28 (R Z1399 u20 20) 28),(R u112 (R u110 Z2371 110) 112),Z3754⟩,⟨(R Z577 u92 92),(R u1 Z1649 1),Z2745,Z3918⟩,⟨(R u50 Z854 50),(R Z1875 u5 5),(R u57 Z2926 57),Z4013⟩,⟨(R u7 Z1118 7),(R u121 Z2109 121),Z3384,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4160,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1193,(R (R Z2222 u111 111) u123 123),Z3506⟩,⟨(R u65 Z396 65),Z1488,(R u57 (R u50 Z2493 50) 57),Z3826⟩,⟨(R u6 Z638 6),Z1730,Z2810,Z3948⟩,⟨Z937,Z1958,(R (R Z3206 u122 122) u125 125),Z4054⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u28 Z1271 28),(R u112 Z2266 112),Z3644⟩,⟨Z463,Z1534,Z2594,Z3861⟩,⟨Z709,Z1780,Z2835,Z3975⟩,⟨(R Z1025 u5 5),Z2011,Z3295,Z4075⟩⟩,⟨⟨(R u70 Z275 70),(R (R (R Z1371 u89 89) u92 92) u123 123),(R u112 (R u110 Z2357 110) 112),Z3707⟩,⟨Z507,Z1576,(R u84 Z2682 84),Z3885⟩,⟨(R u1 Z802 1),Z1833,Z2855,Z3996⟩,⟨(R u70 Z1089 70),(R u57 Z2078 57),Z3333,Z4108⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1451 u61 61),Z2393,Z3775⟩,⟨Z583,(R u65 Z1673 65),(R Z2751 u125 125),Z3922⟩,⟨(R u84 Z873 84),Z1889,(R u121 Z2942 121),Z4018⟩,⟨(R u7 Z1129 7),(R (R Z2141 u44 44) u58 58),Z3390,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4136,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1146 71),Z2170,Z3443⟩,⟨(R u71 (R u70 Z343 70) 71),Z1457,Z2399,Z3784⟩,⟨Z599,(R u65 Z1685 65),Z2787,Z3932⟩,⟨Z913,Z1905,(R (R Z3099 u122 122) u123 123),Z4026⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4165,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u57 Z1223 57),(R u112 Z2254 112),Z3575⟩,⟨(R Z417 u89 89),Z1499,(R u121 Z2525 121),Z3831⟩,⟨(R u70 Z667 70),Z1749,Z2815,Z3958⟩,⟨(R u84 Z990 84),(R u7 Z1971 7),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4061⟩⟩,⟨⟨(R u6 Z255 6),(R (R (R Z1317 u89 89) u92 92) u122 122),Z2289,Z3656⟩,⟨Z481,(R u32 Z1543 32),Z2623,Z3874⟩,⟨(R u71 Z726 71),Z1794,Z2840,Z3980⟩,⟨Z1039,Z2043,(R u112 Z3307 112),Z4081⟩⟩,⟨⟨(R u7 Z285 7),(R u28 Z1378 28),(R u110 Z2362 110),Z3716⟩,⟨Z522,(R Z1585 u96 96),(R Z2694 u114 114),Z3908⟩,⟨(R u65 Z824 65),Z1850,(R (R Z2884 u52 52) u64 64),Z4006⟩,⟨(R u70 Z1100 70),(R u121 Z2096 121),Z3351,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4153,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1153 71),(R (R Z2195 u44 44) u59 59),Z3489⟩,⟨(R u1 Z370 1),(R Z1478 u125 125),(R u112 (R u110 Z2472 110) 112),Z3791⟩,⟨Z616,(R u50 Z1701 50),(R Z2802 u114 114),Z3936⟩,⟨(R u84 Z925 84),(R u110 (R u70 Z1940 70) 110),Z3158,Z4030⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1231 57),Z2258,Z3593⟩,⟨Z431,Z1514,(R u121 Z2532 121),Z3839⟩,⟨(R u110 (R u70 Z677 70) 110),Z1763,Z2820,Z3962⟩,⟨(R (R u84 Z1001 84) u92 92),(R u7 Z1978 7),(R (R (R Z3258 u111 111) u123 123) u125 125),Z4066⟩⟩,⟨⟨(R u6 Z261 6),(R (R Z1321 u92 92) u122 122),(R (R Z2301 u46 46) u61 61),Z3665⟩,⟨Z490,Z1550,(R Z2644 u123 123),Z3878⟩,⟨(R u32 Z745 32),Z1799,Z2845,Z3986⟩,⟨(R Z1051 u69 69),Z2060,Z3320,Z4087⟩⟩,⟨⟨(R u71 Z301 71),(R u32 (R u28 Z1387 28) 32),(R u112 (R u110 Z2367 110) 112),Z3722⟩,⟨Z562,Z1640,(R (R Z2722 u54 54) u61 61),Z3915⟩,⟨(R u65 Z837 65),Z1866,Z2907,Z4010⟩,⟨Z1110,(R u121 Z2104 121),Z3378,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4157,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1163,(R (R Z2219 u111 111) u123 123),Z3500⟩,⟨(R u1 Z385 1),(R u32 Z1482 32),(R u112 (R Z2486 u111 111) 112),Z3806⟩,⟨Z625,(R u50 Z1710 50),Z2807,Z3943⟩,⟨(R u84 Z931 84),(R u110 (R u70 Z1949 70) 110),(R (R (R (R Z3183 u46 46) u54 54) u58 58) u61 61),Z4051⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1237,Z2263,Z3620⟩,⟨Z451,Z1526,(R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58),Z3858⟩,⟨(R u7 Z703 7),Z1775,Z2829,Z3972⟩,⟨Z1013,(R u71 Z2000 71),Z3291,Z4072⟩⟩,⟨⟨(R u70 Z271 70),(R Z1348 u59 59),Z2320,Z3690⟩,⟨Z503,Z1572,Z2679,Z3882⟩,⟨(R u1 Z795 1),(R (R Z1825 u44 44) u52 52),Z2850,Z3993⟩,⟨(R u6 Z1063 6),(R u57 Z2072 57),Z3327,Z4103⟩⟩,⟨⟨(R u71 Z311 71),Z1428,(R u110 Z2372 110),Z3756⟩,⟨(R Z578 u92 92),(R u1 Z1653 1),(R Z2747 u125 125),Z3919⟩,⟨(R u50 Z863 50),(R Z1876 u5 5),(R u57 Z2927 57),Z4014⟩,⟨(R u7 Z1122 7),Z2117,Z3385,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4161,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u84 Z1196 84),(R u112 Z2250 112),Z3519⟩,⟨(R u65 Z399 65),Z1490,(R u57 (R u50 Z2496 50) 57),Z3827⟩,⟨(R u6 Z641 6),(R Z1742 u114 114),Z2811,Z3950⟩,⟨Z939,(R u7 Z1962 7),Z3211,Z4057⟩⟩,⟨⟨Z141,(R u28 Z1272 28),(R u112 Z2267 112),Z3645⟩,⟨Z469,(R u32 Z1535 32),(R (R Z2615 u52 52) u59 59),Z3862⟩,⟨(R u71 Z714 71),Z1783,Z2836,Z3976⟩,⟨(R Z1027 u5 5),(R Z2033 u48 48),(R u112 Z3296 112),Z4076⟩⟩,⟨⟨(R u70 Z277 70),(R (R (R Z1372 u89 89) u92 92) u123 123),(R u112 (R u110 Z2358 110) 112),Z3708⟩,⟨Z510,Z1578,(R u84 Z2683 84),Z3886⟩,⟨(R u1 Z804 1),Z1835,Z2857,Z3997⟩,⟨(R u70 Z1091 70),(R u57 Z2080 57),Z3335,Z4109⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1452 u61 61),Z2394,Z3776⟩,⟨Z584,(R u65 Z1676 65),(R Z2752 u125 125),Z3927⟩,⟨Z876,Z1892,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z4020⟩,⟨(R u7 Z1130 7),(R (R Z2142 u46 46) u58 58),Z3405,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4137,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1148 71),(R (R Z2191 u44 44) u59 59),Z3446⟩,⟨(R u71 (R u70 Z344 70) 71),Z1468,Z2401,Z3786⟩,⟨(R Z601 u5 5),Z1687,Z2788,Z3933⟩,⟨Z916,(R u6 Z1912 6),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4027⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4166,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u57 Z1225 57),(R u112 Z2255 112),Z3581⟩,⟨Z421,Z1500,(R u121 Z2528 121),Z3833⟩,⟨(R u110 (R u70 Z668 70) 110),Z1752,Z2817,Z3959⟩,⟨(R u84 Z993 84),(R u7 Z1973 7),(R (R Z3236 u59 59) u64 64),Z4062⟩⟩,⟨⟨(R u6 Z256 6),(R (R (R Z1318 u89 89) u92 92) u122 122),Z2294,Z3658⟩,⟨Z484,(R u32 Z1544 32),Z2639,Z3875⟩,⟨(R u71 Z729 71),Z1795,Z2841,Z3983⟩,⟨Z1043,(R u112 Z2045 112),Z3317,Z4084⟩⟩,⟨⟨(R u7 Z286 7),(R u32 (R u28 Z1381 28) 32),(R u110 Z2363 110),Z3718⟩,⟨Z526,(R u32 Z1589 32),Z2700,Z3909⟩,⟨(R u65 Z828 65),Z1851,(R (R (R Z2885 u52 52) u54 54) u64 64),Z4007⟩,⟨(R u70 Z1102 70),(R u121 Z2098 121),Z3372,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4154,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1155 71),(R Z2196 u59 59),Z3491⟩,⟨(R u1 Z373 1),(R (R Z1479 u89 89) u125 125),(R u112 (R u110 Z2473 110) 112),Z3801⟩,⟨Z618,Z1704,(R Z2804 u114 114),Z3937⟩,⟨(R u84 Z926 84),(R u70 Z1941 70),(R (R (R (R (R Z3179 u46 46) u54 54) u58 58) u61 61) u64 64),Z4031⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1232 57),Z2259,Z3596⟩,⟨Z437,Z1516,(R Z2537 u114 114),Z3840⟩,⟨(R u110 (R u70 Z679 70) 110),Z1768,Z2821,Z3967⟩,⟨(R (R u84 Z1002 84) u92 92),(R u71 Z1991 71),(R (R Z3259 u123 123) u125 125),Z4067⟩⟩,⟨⟨(R u6 Z262 6),Z1322,(R Z2302 u61 61),Z3668⟩,⟨Z493,Z1552,(R Z2645 u123 123),Z3879⟩,⟨(R u112 Z772 112),Z1800,Z2846,Z3988⟩,⟨(R Z1053 u69 69),Z2064,Z3321,Z4088⟩⟩,⟨⟨(R u71 Z308 71),(R u32 (R u28 Z1388 28) 32),(R u112 (R u110 Z2368 110) 112),Z3733⟩,⟨Z575,(R u1 Z1644 1),Z2738,Z3916⟩,⟨(R Z840 u89 89),Z1869,Z2908,Z4011⟩,⟨(R u7 Z1113 7),(R u121 Z2106 121),Z3380,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4158,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1172 32),(R Z2220 u123 123),Z3501⟩,⟨(R u1 Z386 1),(R u32 Z1484 32),Z2488,Z3823⟩,⟨(R Z627 u69 69),Z1721,Z2808,Z3944⟩,⟨(R u84 Z933 84),(R u70 Z1950 70),(R u110 Z3198 110),Z4052⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1269,Z2264,Z3623⟩,⟨Z457,(R Z1531 u96 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3859⟩,⟨(R u7 Z704 7),Z1777,Z2833,Z3973⟩,⟨Z1019,(R u71 Z2003 71),Z3292,Z4073⟩⟩,⟨⟨(R u70 Z272 70),Z1365,(R (R Z2328 u111 111) u125 125),Z3691⟩,⟨Z504,Z1573,(R u84 Z2680 84),Z3883⟩,⟨(R u1 Z798 1),Z1828,Z2853,Z3994⟩,⟨(R u6 Z1069 6),(R u57 Z2074 57),Z3328,Z4104⟩⟩,⟨⟨(R u71 Z312 71),Z1440,(R u110 Z2374 110),Z3757⟩,⟨(R Z579 u92 92),Z1661,(R Z2748 u125 125),Z3920⟩,⟨(R Z866 u20 20),Z1880,(R u57 Z2928 57),Z4016⟩,⟨(R u7 Z1124 7),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3386,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4162,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u84 Z1202 84),Z2251,Z3521⟩,⟨(R u65 Z403 65),Z1491,(R u57 (R u50 Z2497 50) 57),Z3828⟩,⟨(R u6 Z650 6),(R Z1744 u114 114),Z2812,Z3955⟩,⟨Z942,(R u7 Z1965 7),Z3231,Z4058⟩⟩,⟨⟨(R Z162 u20 20),Z1274,(R u112 Z2268 112),Z3651⟩,⟨Z472,(R u32 Z1537 32),(R (R Z2616 u52 52) u59 59),Z3866⟩,⟨(R u71 Z717 71),Z1784,Z2837,Z3977⟩,⟨Z1032,(R Z2035 u48 48),(R u112 Z3298 112),Z4078⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1373 u92 92) u123 123),(R u112 (R u110 Z2359 110) 112),Z3710⟩,⟨Z516,Z1579,(R u84 Z2691 84),Z3902⟩,⟨(R u1 Z806 1),Z1846,Z2859,Z3998⟩,⟨(R u70 Z1093 70),(R u57 Z2081 57),Z3337,Z4110⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1453 u61 61),Z2395,Z3778⟩,⟨Z586,(R u65 Z1679 65),Z2781,Z3928⟩,⟨(R u84 Z882 84),Z1895,Z3052,Z4021⟩,⟨(R u71 Z1139 71),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3410,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4138,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1150 71),(R (R Z2193 u44 44) u59 59),Z3467⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R Z1476 u89 89) u125 125),(R Z2404 u48 48),Z3787⟩,⟨(R Z602 u5 5),Z1693,Z2793,Z3934⟩,⟨(R Z919 u20 20),(R u6 Z1918 6),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4028⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4167,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 Z1226 57),(R u112 Z2256 112),Z3589⟩,⟨Z425,Z1512,(R u121 Z2529 121),Z3835⟩,⟨(R u110 (R u70 Z674 70) 110),Z1754,Z2818,Z3960⟩,⟨(R (R u84 Z998 84) u92 92),(R u7 Z1976 7),(R (R Z3237 u59 59) u61 61),Z4063⟩⟩,⟨⟨(R u6 Z257 6),(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R Z2297 u46 46) u61 61),Z3661⟩,⟨Z486,Z1547,(R Z2641 u123 123),Z3876⟩,⟨(R Z735 u111 111),Z1797,Z2843,Z3984⟩,⟨Z1045,(R u112 Z2048 112),Z3318,Z4085⟩⟩,⟨⟨(R u7 Z287 7),(R u32 (R u28 Z1382 28) 32),(R u110 Z2365 110),Z3719⟩,⟨Z527,(R u32 (R u28 Z1592 28) 32),Z2712,Z3910⟩,⟨(R u65 Z830 65),Z1852,Z2890,Z4008⟩,⟨(R u70 Z1103 70),(R u121 Z2100 121),Z3373,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4155,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1156 71),Z2198,Z3495⟩,⟨(R u1 Z382 1),(R (R Z1480 u89 89) u125 125),(R u112 (R u110 Z2475 110) 112),Z3803⟩,⟨Z619,(R u50 Z1705 50),(R Z2805 u114 114),Z3938⟩,⟨(R u84 Z928 84),(R u70 Z1944 70),(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64),Z4048⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1234 57),(R u112 Z2261 112),Z3613⟩,⟨Z440,Z1517,(R u50 Z2551 50),Z3841⟩,⟨Z686,Z1769,Z2823,Z3968⟩,⟨(R (R u84 Z1003 84) u92 92),(R u71 Z1994 71),(R (R (R Z3260 u111 111) u123 123) u125 125),Z4068⟩⟩,⟨⟨(R u6 Z263 6),(R u28 Z1324 28),(R u110 Z2307 110),Z3670⟩,⟨Z495,Z1553,(R Z2646 u123 123),Z3880⟩,⟨(R u112 Z778 112),(R (R Z1823 u44 44) u52 52),Z2847,Z3991⟩,⟨Z1057,(R u57 Z2067 57),Z3323,Z4089⟩⟩,⟨⟨(R u71 Z309 71),(R u32 (R u28 Z1394 28) 32),(R u112 (R u110 Z2369 110) 112),Z3735⟩,⟨(R Z576 u92 92),(R u1 Z1647 1),Z2739,Z3917⟩,⟨Z845,(R Z1874 u5 5),Z2911,Z4012⟩,⟨(R u7 Z1116 7),(R u121 Z2107 121),Z3382,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4159,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u32 Z1178 32),(R (R Z2221 u111 111) u123 123),Z3505⟩,⟨Z391,(R u32 Z1485 32),(R u57 (R u50 Z2490 50) 57),Z3825⟩,⟨(R Z628 u69 69),Z1724,Z2809,Z3947⟩,⟨Z935,(R u110 (R u70 Z1951 70) 110),(R u110 Z3200 110),Z4053⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u28 Z1270 28),Z2265,Z3627⟩,⟨Z459,(R Z1533 u96 96),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3860⟩,⟨(R u7 Z706 7),Z1778,Z2834,Z3974⟩,⟨Z1022,(R Z2005 u111 111),(R u112 Z3293 112),Z4074⟩⟩,⟨⟨(R u70 Z273 70),(R (R (R Z1370 u89 89) u92 92) u123 123),(R u112 (R u110 Z2356 110) 112),Z3696⟩,⟨Z506,Z1575,Z2681,Z3884⟩,⟨(R u1 Z800 1),Z1832,Z2854,Z3995⟩,⟨(R u70 Z1086 70),(R u57 Z2076 57),Z3331,Z4107⟩⟩,⟨⟨(R u71 Z313 71),(R Z1450 u61 61),(R u110 Z2380 110),Z3763⟩,⟨Z580,(R u65 Z1670 65),(R Z2750 u125 125),Z3921⟩,⟨(R u84 Z872 84),Z1886,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4017⟩,⟨(R u7 Z1127 7),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3388,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4163,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1213 u96 96),Z2252,Z3524⟩,⟨(R u65 Z405 65),(R u32 Z1494 32),(R u57 Z2499 57),Z3829⟩,⟨(R u70 Z661 70),(R Z1745 u114 114),Z2813,Z3956⟩,⟨(R u84 Z981 84),(R u7 Z1967 7),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4059⟩⟩,⟨⟨(R u84 Z187 84),(R u28 Z1280 28),Z2269,Z3652⟩,⟨Z473,(R u32 Z1538 32),(R (R Z2618 u52 52) u59 59),Z3868⟩,⟨(R u71 Z720 71),Z1786,Z2838,Z3978⟩,⟨Z1035,Z2038,(R u112 Z3302 112),Z4079⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1374 u89 89) u123 123),(R u110 Z2360 110),Z3712⟩,⟨Z519,(R Z1581 u96 96),(R u84 Z2692 84),Z3904⟩,⟨(R u1 Z809 1),Z1847,(R (R (R Z2880 u52 52) u54 54) u64 64),Z4003⟩,⟨(R u70 Z1095 70),(R u57 Z2083 57),Z3339,Z4111⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1454 u61 61),Z2396,Z3780⟩,⟨Z590,(R u65 Z1682 65),Z2782,Z3929⟩,⟨(R Z896 u114 114),(R Z1900 u69 69),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4022⟩,⟨(R u71 Z1142 71),Z2152,Z3425,Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
