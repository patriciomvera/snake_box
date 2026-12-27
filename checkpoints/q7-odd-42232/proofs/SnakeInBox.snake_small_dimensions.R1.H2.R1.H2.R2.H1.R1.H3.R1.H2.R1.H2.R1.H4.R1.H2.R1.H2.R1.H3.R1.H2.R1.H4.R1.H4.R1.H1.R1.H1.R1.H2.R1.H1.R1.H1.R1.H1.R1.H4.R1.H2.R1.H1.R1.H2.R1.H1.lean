import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (lf 286739) (lf 7315365933) (lf 120410416455883) (lf 1071986469458493610)) (node (lf 87421443301523) (lf 270245118056103956) (lf 46734814781461) (lf 8523726910)) (node (lf 4228128799) (lf 105015911211163) (lf 122060489179290) (lf 3277119)) (node (lf 56628003266595) (lf 15235342531) (lf 8302034753247350751392) (lf 128657893703776))) (node (node (lf 630813) (lf 7449468971) (lf 13758980293) (lf 7449960495)) (node (lf 88520954929301) (lf 105015642742935) (lf 14966907031) (lf 3162371)) (node (lf 8191210140627843104918) (lf 12685058205) (lf 123709890928797) (lf 3342685)) (node (lf 819750800968704162) (lf 117111747322053) (lf 15504007331) (lf 819750800968704162))) (node (node (lf 10134659219) (lf 3288719401) (lf 14027448523) (lf 140203773485231)) (node (lf 120407194837147) (lf 66524279021593) (lf 16711884953) (lf 3326221)) (node (lf 2886000675) (lf 12819292319) (lf 123710025195727) (lf 123156577386536)) (node (lf 97318121808009) (lf 13893165251) (lf 131407277777123) (lf 97318121808009))) (node (node (lf 99516071190675) (lf 3959840803) (lf 6510223437) (lf 6577340466)) (node (lf 4093878293) (lf 12416524441) (lf 51133398278171) (lf 3178785)) (node (lf 29140078370853) (lf 17248526521) (lf 1843297) (lf 139650191573046)) (node (lf 129204227498147) (lf 128107132035269) (lf 136355080093896) (lf 129204227498147)))) (node (node (node (lf 1597587) (lf 15906218155) (lf 120410416439491) (lf 893035)) (node (lf 10671562903) (lf 846777897163571348) (lf 46734747664404) (lf 141304358887615)) (node (lf 6375596055) (lf 846779546229620890) (lf 53332555816989) (lf 3342661)) (node (lf 10847144907794660253730) (lf 4899512387) (lf 9445746396616225063072) (lf 1884262))) (node (node (lf 1679517) (lf 11879702699) (lf 14832771277) (lf 8523735119)) (node (lf 119309428007063) (lf 855785096552431766) (lf 14497136790) (lf 3227907)) (node (lf 1297054836638056472) (lf 34638576148511) (lf 995415378645057692) (lf 3252619)) (node (lf 26940786663461) (lf 116561924391109) (lf 7315677253) (lf 26940786663461))) (node (node (lf 12013723795) (lf 11879702701) (lf 14966972619) (lf 1144045712696983726)) (node (lf 120409073901723) (lf 136901614297269) (lf 136903762026697) (lf 3260687)) (node (lf 11476967587) (lf 105015911309487) (lf 17114603743) (lf 100067638165556)) (node (lf 6789194545579406164104) (lf 1035941177416278210) (lf 128108608413863) (lf 6789194545579406164104))) (node (node (lf 99516339658901) (lf 12148170899) (lf 123709085573321) (lf 141303956185305)) (node (lf 10537361557) (lf 1531963) (lf 423388948615282714) (lf 3227943)) (node (lf 10773132750418941878306) (lf 1153025970829394080) (lf 436900847076114464) (lf 123158724870216)) (node (lf 129205167055019) (lf 128107668906121) (lf 1925227) (lf 129205167055019)))) (node (node (node (lf 145138219417609) (lf 15906218149) (lf 1053955576194228418) (lf 892973)) (node (lf 12282159251) (lf 1499191) (lf 121510330671253) (lf 140754602934462)) (node (lf 12819112095) (lf 33539064504349) (lf 53332555767837) (lf 3342663)) (node (lf 127004935774371) (lf 46734412161093) (lf 811075) (lf 139653681234026))) (node (node (lf 1433759) (lf 11745452199) (lf 8707854109071898132676) (lf 69826438324303)) (node (lf 7969822190145161576584) (lf 31339772813337) (lf 14564368585) (lf 3178761)) (node (lf 15100813471) (lf 69823216672815) (lf 69825498701915) (lf 100065759117336)) (node (lf 252224121671548936) (lf 1468216364308684866) (lf 7248560196) (lf 252224121671548936))) (node (node (lf 29138736029715) (lf 1466419) (lf 16040845519) (lf 7449976913)) (node (lf 981886983952629915) (lf 101717107875993) (lf 123709622395033) (lf 3227925)) (node (lf 12013854883) (lf 140200551866527) (lf 14967070927) (lf 123157382692916)) (node (lf 1400875) (lf 43985364615176) (lf 1071984270166999206) (lf 1400875))) (node (node (lf 810733705035423890) (lf 12550824099) (lf 123159329751240) (lf 140754200363224)) (node (lf 12684894365) (lf 34638576115739) (lf 122610379350219) (lf 3244331)) (node (lf 99517413531813) (lf 5033730115) (lf 141302345490653) (lf 123159530176596)) (node (lf 1053944579064422562) (lf 8560262138234951729288) (lf 495455339819909162) (lf 1053944579064422562)))) (node (node (node (lf 11275534473) (lf 3288719399) (lf 6241755205) (lf 1957999)) (node (lf 18143619751945) (lf 279253966913945622) (lf 118761551593620) (lf 17249067257)) (node (lf 14966579355) (lf 12685107357) (lf 123709890977949) (lf 3293515)) (node (lf 100617059360931) (lf 11953868503918762827842) (lf 6913024035) (lf 100617059360931))) (node (node (lf 1543675923) (lf 16040452263) (lf 7449747535) (lf 140203773485287)) (node (lf 50031738740763) (lf 66524279136281) (lf 16711950553) (lf 3195149)) (node (lf 1008894837821505688) (lf 12819325103) (lf 69825364451407) (lf 139648178307096)) (node (lf 92919941079177) (lf 127007083520195) (lf 1892455) (lf 92919941079177))) (node (node (lf 46731190542357) (lf 3557187603) (lf 5436465225) (lf 7248412720)) (node (lf 4093878299) (lf 12416622745) (lf 1794139) (lf 3162395)) (node (lf 8338730055520019054755) (lf 12819341497) (lf 140202699612319) (lf 102266795671606)) (node (lf 10994736881380318609451) (lf 114912455614601) (lf 136904835915977) (lf 10994736881380318609451))) (node (node (lf 30238247673875) (lf 29140480991253) (lf 6107586627) (lf 1153058409375531192)) (node (lf 14832607389) (lf 279255615845777434) (lf 122060556427466) (lf 3309873)) (node (lf 98967590600869) (lf 13356277955) (lf 141302345474265) (lf 123159932829786)) (node (lf 4094009387) (lf 58829979639883) (lf 131407411962059) (lf 4094009387))))) (node (node (node (node (lf 548899) (lf 11879686315) (lf 120410282221763) (lf 1062978719843958954)) (node (lf 100615582834835) (lf 270246767524872212) (lf 51132995510293) (lf 8523595838)) (node (lf 6375612447) (lf 855787295844221098) (lf 1810525) (lf 3350935)) (node (lf 56628540137507) (lf 15235375299) (lf 9445746397716005191840) (lf 136354475212896))) (node (node (lf 630829) (lf 4228243495) (lf 14832738507) (lf 8523735143)) (node (lf 84122774184073) (lf 855785096552530086) (lf 14899937478) (lf 3187075)) (node (lf 1318945) (lf 851282596235411612) (lf 1008927827197329612) (lf 3277151)) (node (lf 1035923583082487970) (lf 112163609419970) (lf 15772442819) (lf 1035923583082487970))) (node (node (lf 10403094675) (lf 3288703017) (lf 14966989007) (lf 140203773452495)) (node (lf 120409073885339) (lf 12416639157) (lf 123709622493385) (lf 3162383)) (node (lf 6644097059) (lf 17114325175) (lf 140202833862875) (lf 128654135607336)) (node (lf 128105521160357) (lf 127007486173379) (lf 128108608643271) (lf 128105521160357))) (node (node (lf 117108257235091) (lf 12282405043) (lf 6510223433) (lf 1859763)) (node (lf 6241361941) (lf 16711622825) (lf 52232909905995) (lf 3211553)) (node (lf 3020234789) (lf 855787295642878112) (lf 53332555735073) (lf 126456320278586)) (node (lf 129205167038635) (lf 128107668906181) (lf 136355080093864) (lf 129205167038635)))) (node (node (node (lf 1597603) (lf 11879686309) (lf 129206509461699) (lf 7315742797)) (node (lf 12282175639) (lf 828761849185206420) (lf 50583239688212) (lf 141304358756543)) (node (lf 6375858207) (lf 855786745484361882) (lf 51133398294605) (lf 3162439)) (node (lf 10847144912193109418018) (lf 46734412128323) (lf 1859683) (lf 139653412798566))) (node (node (lf 1679533) (lf 11879702695) (lf 14832738501) (lf 8523735087)) (node (lf 88520954912905) (lf 855784546461073558) (lf 122060287819926) (lf 3260675)) (node (lf 1297089471455674396) (lf 69823216705591) (lf 1008927826794610844) (lf 3187075)) (node (lf 26940786647049) (lf 1630279) (lf 7315677221) (lf 26940786647049))) (node (node (lf 12013756563) (lf 11879702697) (lf 16040714443) (lf 1076488969238724782)) (node (lf 120409073868947) (lf 12416639145) (lf 119311307448473) (lf 3293455)) (node (lf 12013838499) (lf 105015911309471) (lf 15101321375) (lf 102266661453876)) (node (lf 8560118005452542083208) (lf 1646665) (lf 131407143526567) (lf 8560118005452542083208))) (node (node (lf 117108525703317) (lf 12550856883) (lf 123709085556937) (lf 141303956185273)) (node (lf 12684861595) (lf 34638710399019) (lf 423388948615217178) (lf 3309863)) (node (lf 95119098552483) (lf 1153025970560958624) (lf 53332622835744) (lf 126457259802696)) (node (lf 129205167022243) (lf 8560262142083443769540) (lf 61030076801067) (lf 129205167022243)))) (node (node (node (lf 145140366901257) (lf 15906349229) (lf 1053962173398221003) (lf 15906717900)) (node (lf 12282224791) (lf 34638307680295) (lf 120960776315076) (lf 1153061708313116862)) (node (lf 14966595743) (lf 1423171021246398492) (lf 12839366271999406604316) (lf 3162443)) (node (lf 100617059377319) (lf 5167980613) (lf 811043) (lf 2031736))) (node (node (lf 1695903) (lf 12819226795) (lf 1695823) (lf 69826438324271)) (node (lf 7969822190145161560200) (lf 66524279136309) (lf 16711885013) (lf 3211529)) (node (lf 10805813401) (lf 69823216672799) (lf 53332690034719) (lf 102264782405656)) (node (lf 252227970163589128) (lf 1468229558850871362) (lf 7248560164) (lf 252227970163589128))) (node (node (lf 46730922074131) (lf 3691421747) (lf 8781650092566125297862) (lf 7382859856)) (node (lf 1286173) (lf 136901614297257) (lf 136904298930329) (lf 3211543)) (node (lf 15235080355) (lf 140200551833775) (lf 17114587355) (lf 128654940913716)) (node (lf 58827831877675) (lf 128106595147973) (lf 1044962122311188646) (lf 58827831877675))) (node (node (lf 954848893111279762) (lf 12550824083) (lf 6107603027) (lf 140754200363192)) (node (lf 14832378013) (lf 279256166205636650) (lf 122610379350171) (lf 3309867)) (node (lf 94569275629730) (lf 5570601027) (lf 141302345490649) (lf 126458065109076)) (node (lf 1417261) (lf 8560262142083443769480) (lf 486447590205374506) (lf 1417261)))) (node (node (node (lf 13423018121) (lf 4228259887) (lf 7315497029) (lf 7449960551)) (node (lf 252215324504653832) (lf 252231819058266134) (lf 120960574849172) (lf 17249067233)) (node (lf 12819095703) (lf 103916399665325) (lf 121510733455565) (lf 3342667)) (node (lf 127005338427555) (lf 112713432342723) (lf 7181459523) (lf 127005338427555))) (node (node (lf 1812111379) (lf 16040583343) (lf 6375989323) (lf 131407411994831)) (node (lf 50031738707987) (lf 31339638497305) (lf 15101272217) (lf 3244301)) (node (lf 2617548835) (lf 12819325087) (lf 69825364451359) (lf 102265856147496)) (node (lf 128104447402149) (lf 13893181639) (lf 60480052543558) (lf 128104447402149))) (node (node (lf 46732801155093) (lf 3959873587) (lf 6510223439) (lf 811091)) (node (lf 2214830101) (lf 16711622837) (lf 52233044189267) (lf 3195163)) (node (lf 1351717) (lf 17248542909) (lf 17114587343) (lf 126456051843126)) (node (lf 102816082665643) (lf 128107668906183) (lf 136904835915945) (lf 102816082665643))) (node (node (lf 30238650343447) (lf 270246767524986916) (lf 6107586579) (lf 2089087)) (node (lf 8117414157133615939732) (lf 103916399648923) (lf 122060556427418) (lf 3178813)) (node (lf 1368103) (lf 13624713411) (lf 141302345474257) (lf 136354072559706)) (node (lf 3288703013) (lf 58829979607107) (lf 129207851638955) (lf 3288703013))))) (node (node (node (node (lf 141841429446674) (lf 11611234469) (lf 129206375243971) (lf 1071985919098699946)) (node (lf 10268893331) (lf 99517816152213) (lf 50583239802948) (lf 69826371108926)) (node (lf 2080595991) (lf 855787295844221082) (lf 53332555817045) (lf 3178821)) (node (lf 56628540203047) (lf 1017924579749298371) (lf 9445746397716005126304) (lf 1835104))) (node (node (lf 147339658756124) (lf 7449468967) (lf 15906480331) (lf 7449927759)) (node (lf 101715094462613) (lf 855785096552530070) (lf 122060287819926) (lf 3195139)) (node (lf 53328528793625) (lf 1564735) (lf 1008927827197329564) (lf 3318163)) (node (lf 1035927981531652258) (lf 116561655931074) (lf 15772442787) (lf 1035927981531652258))) (node (node (lf 12013707411) (lf 1369121227842879528) (lf 16040730831) (lf 140203773452463)) (node (lf 102815008776339) (lf 101717107974313) (lf 136904298930389) (lf 3211535)) (node (lf 3615787041520735256611) (lf 17114325167) (lf 123710025195679) (lf 1376296)) (node (lf 128104447385737) (lf 15503777987) (lf 131407277777095) (lf 128104447385737))) (node (node (lf 117108525670547) (lf 12550840499) (lf 12396644407632502292552) (lf 1851570)) (node (lf 6241624093) (lf 16711622809) (lf 52232909905947) (lf 3277089)) (node (lf 3557105701) (lf 1153025970829459632) (lf 53332622934096) (lf 128655343566906)) (node (lf 102816082649251) (lf 128106595131529) (lf 128108541313192) (lf 102816082649251)))) (node (node (node (lf 13020446866) (lf 12685025453) (lf 129207314800843) (lf 7315742765)) (node (lf 100615985488019) (lf 846776247694688404) (lf 121510599237829) (lf 140754603065566)) (node (lf 10805829787) (lf 1548349) (lf 51133398294557) (lf 3211591)) (node (lf 96218610196643) (lf 5167947843) (lf 843875) (lf 136355146301546))) (node (node (lf 13691617436) (lf 12819243183) (lf 15906480325) (lf 69826438324327)) (node (lf 7969822190145161576596) (lf 1515577) (lf 14899789974) (lf 3293443)) (node (lf 10805829785) (lf 69823216705583) (lf 1826911) (lf 3219847)) (node (lf 2066251531580122365960) (lf 56630151028807) (lf 6644342821) (lf 2066251531580122365960))) (node (node (lf 801725406134829203) (lf 11879686313) (lf 14966972615) (lf 1144045712696787118)) (node (lf 837756402579759250) (lf 12416639129) (lf 136903762026649) (lf 3326223)) (node (lf 15235063971) (lf 140200551866551) (lf 140202833862863) (lf 116560312827956)) (node (lf 8560118009301034123400) (lf 43985364631620) (lf 131407143297191) (lf 8560118009301034123400))) (node (node (lf 117110136316053) (lf 12282388643) (lf 114912791199944) (lf 141303956054201)) (node (lf 14832345243) (lf 34638710399003) (lf 414381199000682522) (lf 3162411)) (node (lf 99517145063587) (lf 1153024871049330848) (lf 53332488618016) (lf 1638472)) (node (lf 837765199746654370) (lf 7969930299079227113608) (lf 495455339820105802) (lf 837765199746654370)))) (node (node (node (lf 145140367032329) (lf 8707709976289488486564) (lf 5167996997) (lf 15906717868)) (node (lf 819742003801809042) (lf 34638307581975) (lf 990910679573102740) (lf 140203706269886)) (node (lf 10671579287) (lf 12685107381) (lf 123709890978005) (lf 3195211)) (node (lf 127005338443943) (lf 5704851525) (lf 7181492323) (lf 139654620758136))) (node (node (lf 1695919) (lf 16040452267) (lf 5436465227) (lf 69826438291535)) (node (lf 1269787) (lf 31339772715033) (lf 14564368537) (lf 3227913)) (node (lf 15100813469) (lf 11732412989545260630046) (lf 69825498701903) (lf 123155503644696)) (node (lf 252227970163572744) (lf 113812943986883) (lf 6577225764) (lf 252227970163572744))) (node (node (lf 46732801122323) (lf 3959857203) (lf 1712209) (lf 7382859824)) (node (lf 2214830107) (lf 136901614297241) (lf 136903761928345) (lf 3227927)) (node (lf 12013887651) (lf 140200551833759) (lf 14967070879) (lf 1474612)) (node (lf 10994520702001000833058) (lf 110514274869385) (lf 1071984270166769830) (lf 10994520702001000833058))) (node (node (lf 954862087519248530) (lf 6863008549520194945170) (lf 5704933443) (lf 140754200232120)) (node (lf 12684861589) (lf 279256166205636634) (lf 121510733373595) (lf 3178801)) (node (lf 98967322140834) (lf 6644342851) (lf 141302345490641) (lf 1736788)) (node (lf 3288703019) (lf 8560262142083443753096) (lf 495454789460115498) (lf 3288703019)))) (node (node (node (lf 13423149193) (lf 7449485359) (lf 7315628109) (lf 8523735147)) (node (lf 252219172996694024) (lf 279253416822489110) (lf 14967054535) (lf 17249018081)) (node (lf 14966579351) (lf 103916399665309) (lf 121510733455517) (lf 3244369)) (node (lf 127005875298467) (lf 117111478853827) (lf 15772475619) (lf 127005875298467))) (node (node (lf 1812127763) (lf 8781505959783715651750) (lf 6375989319) (lf 131407411994799)) (node (lf 10404224882845128286226) (lf 66524279119913) (lf 16711885001) (lf 3260685)) (node (lf 2885984291) (lf 17114325179) (lf 12913153249393756454942) (lf 116559507521576)) (node (lf 128104984289447) (lf 127007486189767) (lf 60480052543526) (lf 128104984289447))) (node (node (lf 46732801187861) (lf 3691405347) (lf 53331750395977) (lf 811059)) (node (lf 4093911069) (lf 101716973658265) (lf 52233044189211) (lf 3244315)) (node (lf 2751766563) (lf 17248542905) (lf 17114587295) (lf 128655075131446)) (node (lf 129204361732267) (lf 119310502125705) (lf 128108608430249) (lf 129204361732267))) (node (node (lf 1252017190694215698) (lf 270246767524986900) (lf 12470404363979179180050) (lf 69826438225983)) (node (lf 1302559) (lf 103916399583387) (lf 999920078253801626) (lf 3277117)) (node (lf 30239321546787) (lf 15235326147) (lf 141302345474209) (lf 1785946)) (node (lf 4094042157) (lf 12175256455500821782594) (lf 1071986469458690250) (lf 4094042157))))) (node (node (node (node (lf 1335443) (lf 12684992683) (lf 129207314784459) (lf 1941613)) (node (lf 100615985504407) (lf 846777897163571364) (lf 50583239802900) (lf 141304358887647)) (node (lf 6375596059) (lf 855787295844155546) (lf 53332555817037) (lf 3227973)) (node (lf 10846928735012546469922) (lf 1613893) (lf 9445746397715736690848) (lf 128658296356966))) (node (node (lf 1417373) (lf 7449600047) (lf 14027432133) (lf 7449927727)) (node (lf 88520954929289) (lf 828762948696850582) (lf 14899937430) (lf 3219847)) (node (lf 53328528777241) (lf 34638576148527) (lf 1008927827197264028) (lf 3285391)) (node (lf 1384489) (lf 116561924366530) (lf 1053968771877191842) (lf 1384489))) (node (node (lf 10403111059) (lf 97318524526761) (lf 13893198023) (lf 1144045712696983758)) (node (lf 120407194820755) (lf 101717107974297) (lf 123709622493337) (lf 3244303)) (node (lf 11208532131) (lf 17114325151) (lf 15101321423) (lf 139649252048936)) (node (lf 128105521225897) (lf 15503843527) (lf 131407277777063) (lf 128105521225897))) (node (node (lf 117110136283283) (lf 12148170915) (lf 114912858317001) (lf 2039929)) (node (lf 10805813403) (lf 136901614182553) (lf 423388948615282762) (lf 3227941)) (node (lf 3557138469) (lf 1153025970829459616) (lf 53332622934048) (lf 1523770)) (node (lf 129204361715875) (lf 128107668971721) (lf 136355079848104) (lf 129204361715875)))) (node (node (node (lf 40134926082057) (lf 12684992677) (lf 129207314768067) (lf 893005)) (node (lf 10671546515) (lf 846777897163456660) (lf 121510599237781) (lf 140754603065534)) (node (lf 10805829783) (lf 33539064504365) (lf 53332555767885) (lf 3227975)) (node (lf 100616656707747) (lf 5704818755) (lf 876643) (lf 1917034))) (node (node (lf 148439304618014) (lf 16040468655) (lf 15906611405) (lf 61030076833871)) (node (lf 7969822186296669536392) (lf 31339772813353) (lf 15101272277) (lf 3350935)) (node (lf 123705863954585) (lf 69823216705567) (lf 53332690034767) (lf 98966247473176)) (node (lf 252227970163589156) (lf 56630151012419) (lf 7315431461) (lf 252227970163589156))) (node (node (lf 1220629) (lf 97318457409704) (lf 16040714439) (lf 1144045712428351662)) (node (lf 981871590655615122) (lf 16711622839) (lf 136904298930377) (lf 3195157)) (node (lf 11476983971) (lf 140200551866543) (lf 140202833862815) (lf 119858847760436)) (node (lf 8560118009301034107016) (lf 43985364631560) (lf 1071984270166999238) (lf 8560118009301034107016))) (node (node (lf 117110136348821) (lf 12282388627) (lf 123159329751244) (lf 136904835801273)) (node (lf 10805813397) (lf 34638576115755) (lf 423388398255423514) (lf 3195179)) (node (lf 99517413499043) (lf 4765294659) (lf 123710025212113) (lf 119860995244116)) (node (lf 1053937981860438178) (lf 8560226109437932765320) (lf 495455339820105770) (lf 1053937981860438178)))) (node (node (node (lf 110512261243017) (lf 3288719403) (lf 7315497035) (lf 15906472108)) (node (lf 1253401) (lf 279253966913945638) (lf 120960776315028) (lf 141304358969569)) (node (lf 12819095707) (lf 12685107373) (lf 123709890977997) (lf 3244363)) (node (lf 127005875314855) (lf 5704884293) (lf 6913024067) (lf 2080894))) (node (node (lf 13825851550) (lf 12819226791) (lf 6376005711) (lf 69826438291503)) (node (lf 50031738724379) (lf 66524279136297) (lf 15101272265) (lf 3178765)) (node (lf 15100813465) (lf 12819325111) (lf 69825498701855) (lf 1245208)) (node (lf 97318121824421) (lf 13490512067) (lf 7248314404) (lf 97318121824421))) (node (node (lf 29139004497941) (lf 3557187619) (lf 53331750412365) (lf 7382630448)) (node (lf 1946378261) (lf 12416622761) (lf 9150593986187708924056) (lf 3277079)) (node (lf 15235113123) (lf 9371806279240076607646) (lf 140202699612367) (lf 139650057355316)) (node (lf 10994736874783114616866) (lf 128107132035271) (lf 1071983720075411622) (lf 10994736874783114616866))) (node (node (lf 1237015) (lf 1482805) (lf 5704933395) (lf 136904768684216)) (node (lf 14832345237) (lf 270248416591036442) (lf 122610245001371) (lf 3211569)) (node (lf 98967590576290) (lf 5570617411) (lf 141302345490593) (lf 139652204838996)) (node (lf 3020251173) (lf 1663051) (lf 131407546245323) (lf 3020251173)))) (node (node (node (lf 368669) (lf 4228243499) (lf 14027432139) (lf 7449960527)) (node (lf 252219172996677640) (lf 101717107859607) (lf 14967054487) (lf 141304291852512)) (node (lf 14966841503) (lf 12685058221) (lf 123709890928845) (lf 3277139)) (node (lf 127005875364007) (lf 117111747289283) (lf 15504007363) (lf 127005875364007))) (node (node (lf 5570224147) (lf 1450033) (lf 7449862223) (lf 140203773485263)) (node (lf 10404368998033204142098) (lf 66524279119897) (lf 14564270233) (lf 3293453)) (node (lf 3422855203) (lf 12819292335) (lf 15101321435) (lf 119858042454056)) (node (lf 128104447402121) (lf 15503794375) (lf 56631426072614) (lf 128104447402121))) (node (node (lf 10182981046451145187346) (lf 3691405331) (lf 5436448841) (lf 679987)) (node (lf 6241394717) (lf 136901614280857) (lf 51133398278219) (lf 3277083)) (node (lf 3557072931) (lf 17248542897) (lf 9371954918371161129118) (lf 1490998)) (node (lf 102815948431523) (lf 128106595147913) (lf 136904835670185) (lf 102815948431523))) (node (node (lf 1252030385236402194) (lf 252230719546621972) (lf 1744981) (lf 8523726942)) (node (lf 2214846487) (lf 105015911276699) (lf 120960977551514) (lf 3309885)) (node (lf 56628540153895) (lf 13624729795) (lf 9445746397716005191888) (lf 139652607492186)) (node (lf 7315267629) (lf 12175328513094859710530) (lf 1071986469458690218) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa2a3ccc06d0931 0x65c2e9479b82da 0x1e7e04584a88f3b 0x1e861be837b0bf9) (w 0x1b123d1c6c5005d 0x1401786a50e5a 0x1e9e0c181850f4b 0xed43d4c4090709)) (q (w 0x1eae1df84a2876b 0x1e723d6c32b0d01 0xc54182479d8cc6 0x155c27c47af84ca) (w 0x1ada3d9c40d0f63 0x1ed601286a10e56 0x1ee602e87b7800a 0x180a3ddc5a50019))) (q (q (w 0x123dec5a3081e 0x186c2de46a18d42 0x1ae635386b88f7f 0x1b1636287c1804a) (w 0x1f0e320863f006d 0x181410984250059 0x9cc00647c58bfe 0x1ed23e4c2710f8f)) (q (w 0x19923dac00502ce 0xcec18247cb8b3a 0x1f3e06584fa8f9b 0x1f461a8834f006d) (w 0xda3e9c42509fd 0x18242f747d58476 0x7ac30247d78b1e 0x191422780368fb3)))) (q (q (q (w 0x1f5622787d48fb7 0x1c4e389872b0e09 0x129a10bc21703a9 0x164400247dd8966) (w 0x1982353c6a70d4a 0x16342d947df88e6 0x1f8e1ca85b48fc3 0x1f9612982af04fd)) (q (w 0x1f9e13182c9054d 0x1a6c25b85490b0d 0x1fae25884a88fd3 0x1c3a3f6c5950cc1) (w 0xefc2e9470f8e52 0x1fc61df87ea8fdf 0x1ba23f9c2cf0ce9 0x16342da46e98e52))) (q (q (w 0x1fde1d685ba8feb 0x13ea3fcc5530959 0x155425647fb8a2a 0x1ffe2a484a68ffb) (w 0xb0c1524801895e 0x14b4253480384c6 0x201e2988682900b 0x19ca404c33d0f5d)) (q (w 0x94c13f480b8d32 0x203e2968682901b 0x12cc408c2e30ced 0x205612a827e9027) (w 0x19da40bc4b30ce9 0x1a7433848198966 0x19ca40ec4b91037 0x1a6440fc5db05c6))))) (q (q (q (q (w 0x208e1cf84929043 0x1544412c40d0a01 0x20a613582a4904f 0xc1236dc72d0db5) (w 0x10fc340482b84ca 0x1cac36c482d8d06 0x20be1d084928db3 0x129a418c3bf0955)) (q (w 0xb6c33a48338a7e 0x10e621c867e906b 0xda41bc5350ad6 0x18dc3404839846e) (w 0x20f61df85ce9077 0x20a241fc6430d19 0x188c2de4829866e 0x16342df48418b1a))) (q (q (w 0x21162c685ba9087 0xd0c40148478c46 0x212e31a867e9093 0xc2a426c6230cfd) (w 0xb2433b484f8196 0x214e1bc83c890a3 0x140242ac65f0911 0x118c2b548578196)) (q (w 0xbc35786cc90b3 0x99418a82868d5f 0x216e12583628d9b 0x1c0221cc4370871) (w 0xbc19a86c90e4e 0x1c062608676866b 0x19d242ec59d0b9d 0x5ec2e8485f85be)))) (q (q (q (w 0x5ec2eb48618b16 0x21961dd84aa90c7 0x6340e548678a8e 0x21ae12681ce90d3) (w 0x1f8a436c3bf0951 0xd0c348486f8cb6 0xaec007809e90e3 0x21d621583a690e7)) (q (w 0x73243bc2cb0545 0x12404a4879832e 0x51c14f828a90f7 0xdec21083a6853f) (w 0x21fe1ca85b090fb 0x1a82440c05b04f9 0xc9418146a18d46 0x88611081d48d47))) (q (q (w 0x92441c05b090d 0x17742e746b78d6e 0x221e03b84ac910b 0x9f2444c3430d1d) (w 0x105c1fe488b80ae 0x17ca20bc5f50bde 0x8861b885ed0442 0xba2f9c1fb0cb1)) (q (w 0x1cb435245f58d8a 0x1b1630485b08d4b 0xe5c2d8488d8b1e 0x1eda447c58f0c16) (w 0x16fa448c47508ee 0xe4c2d845bf82fe 0x225631685bc9127 0x199244bc4630ca5)))))) (q (q (q (q (q (w 0x163c2d948998b4e 0x227620885009137 0x174a44fc61d0cfd 0x6742eb48a1833a) (w 0x229619286829147 0x9fa453c3950909 0xeac1f648a982ca 0x1fd60b287f49157)) (q (w 0x22b600380090b4d 0x22be2c681830b79 0x17f2458c08b0161 0xb3405848b38b3a) (w 0x5942db48b58116 0x22e62318564916f 0x163445dc17f0b79 0x22fe02d827e917b))) (q (q (w 0x16c2460c4bd0ced 0x130442f48c38c0e 0x23160b287e090bf 0x1262463c8ad0cc9) (w 0xc0a464c04f070e 0x94c13d48cb84d6 0x1f662d287d8919b 0x233e30d85950b75)) (q (w 0x19da468c3bf0bc5 0x1b405948d3859e 0x235e32785fc91ab 0x19922dfc58d0b7d) (w 0x32c44e48d982aa 0xcac34148db8012 0x237e316867e91bb 0x4a2470c5031171)))) (q (q (q (w 0xbc36487270dca 0x1b1e363802e91c7 0x229a472c6091135 0x9a433248e788e6) (w 0x23ae00781b091d3 0x1792476c58d0cc1 0x1f2433248ef85c6 0x23ce192868091e3)) (q (w 0x118c47ac3950799 0x23e6170836291ef 0x12b247dc6390d19 0x23f600483c5012a) (w 0xc2a47fc04b0199 0x11c44e45fb8bf6 0x19c144489d8012 0x240e25887aa9203))) (q (q (w 0x1a42482c69d0b0d 0x5943f249078d32 0x9ac33247e580b6 0x242e30885b29213) (w 0x1a52486c25504f5 0xdec208490f867a 0x1b0e39586c29223 0x244e2c6858f0f0d)) (q (w 0x19c248ac11b0959 0x157434849178966 0x246e25984969233 0x1d6612a82530eb1) (w 0x121248ec3450d1d 0x163443f491f88e6 0xd0404382a49243 0xd841ad82a2810f))))) (q (q (q (q (w 0x22862d088a09247 0xbd2492c19d0555 0xa8a493c25b0656 0x1cac3854929832e) (w 0x184c01586148e17 0xc0c07587c48c27 0x16342de46158616 0x24b620583849257)) (q (w 0x19e2497c3c10945 0x177c46049318bbe 0x43407381389267 0x24de1d58846926b) (w 0x24e633f852d0946 0x128a49dc5530d29 0x14b4251493d876e 0x177c33b493f896e))) (q (q (w 0x250e13283029283 0x19fa4a2c1eb0605 0x14c446f49478a62 0x15de2bb836291bf) (w 0x1a524a4c17b0535 0x18e434a494b8c32 0x253e0a48176929b 0x254610d8219052d)) (q (w 0x1c1a42ec3bf10b9 0x1ae437b47078e52 0x12aa35cc245004a 0x9124a9c0770756) (w 0x2556329865703fe 0xa6a352c6a50009 0x8fc32b4887910e 0x2566260867492af)))) (q (q (q (w 0x1afa4adc65b0b61 0x175a35fc0250e4a 0x14dc341495d8b3a 0xa5a4b0c33312bf) (w 0x1a42113c227044a 0x150c34849638a92 0x1b0e361802e92cb 0x259e0fe81fb04f5)) (q (w 0x12b24b4c0e706cd 0xeac2e9496b889e 0x5c059496d82f6 0x25c60dc83ee92df) (w 0x10342ce863b0bf9 0x25d61e385d692e7 0x2c24bbc46707d9 0x9ac4944979802e))) (q (q (w 0x5b40b881ee92f7 0x2446210891092fb 0x253a0fac1f5042d 0xb340434217840a) (w 0x24961368924810f 0x231a14fc26d053d 0x163c3ef48c78096 0x1aa635480048fbf)) (q (w 0x12355c6ab0009 0x1af401240058d5a 0x1aee35d80248d5b 0xba012c6c10049) (w 0x1b2c01746bd8d92 0x11f638f847c805f 0x1b3a360c72b0dd9 0x1cb437746c98e5a))))))) (q (q (q (q (q (q (w 0x1b3e39687148d97 0x1b4235ac7290d69 0x1ca436a46d18e52 0x1b9e39486e68dab) (w 0x1aaa354c7290d51 0x1c9c35646ab8e4e 0x1af639386bc8d5b 0x12376c7250e31)) (q (w 0x1c9401740058e4a 0x963818024805f 0x1bbe2fe82090c09 0x19da381c40f0709) (w 0x1c6626487158bb2 0x101c27883a30925 0x83c0b9471f881e 0x19c392c28b0512))) (q (q (w 0x17f437786168e4f 0x1cae01480cc8e53 0x179a396c4ff0e52 0x253e2e885d707b6) (w 0x1c9e00382690e4d 0x25fe1bd839f0e51 0x124a4c0c0910549 0x13fa4c1c49901ee)) (q (w 0x5341434985819a 0x173a4c3c2670cca 0xe741f649898b3e 0x26362d186649317) (w 0x16944c7c2670cc9 0x1e2c2df87609323 0x3c1e747618e8e 0x163c2d8499388c6)))) (q (q (q (w 0x265e08c80cc932b 0x1d724ccc61b0bd9 0x22523aec8dd113e 0x1bbc0f648958b2a) (w 0xd4224899b8c0a 0x267e0cd85d6933b 0x6d2089c1130271 0xa224d0c2c1001e)) (q (w 0x17d24d1c06f0642 0x18524d2c46108b6 0x11341f9461583d6 0x157401b49a78886) (w 0x18024d5c55b1353 0x96c14b49ad83ba 0x20dc28785f4935f 0x10d43d249b18ace))) (q (q (w 0x16442c985650076 0x198424384e909ce 0xcbc19687a58a0a 0x35427449b38d06) (w 0x10e435e86e50252 0x11cc28285650ace 0x26d602d88a881ab 0x143c4dbc3970909)) (q (w 0xc3c35086b71373 0x16442c9805d00aa 0x954330827f121a 0x4a435686e49377) (w 0x26fe36a86c6937b 0x19824e0c2e50ce9 0xaf44dd49c384aa 0x1cfc3bd89bb82ca))))) (q (q (q (q (w 0x27162ec86708ef7 0x243401c82bb00bd 0x141c35b830f0502 0x1aea01cc2550a12) (w 0x13344e042818da2 0x271e05d87b68da3 0x272626682d50ce9 0x17d24e5c58f0cc1)) (q (w 0xc442fac32f065a 0x19fc318860b0c1a 0x182c3e046318d06 0x195a305c5b30f46) (w 0xcac14c42418482 0x273e46e875e939b 0x62a4e8c505090d 0x62e0da81b30276))) (q (q (w 0x1f0404e81610071 0xe636485090ac6 0x6ce187816104f5 0x157a2b1c08b0549) (w 0x1fc441e8451023a 0x11742b246c99206 0x11e433049d38a0e 0x129a2cdc59b13ab)) (q (w 0x276625a89d78116 0x23262da88c904fd 0x276e231861d0ca5 0xaf42d986311219) (w 0x273a318c1650b1e 0x12cc4e7c675059e 0xeca4efc79313bb 0x14c43be49e186de)))) (q (q (q (w 0x13a24efc9df13c7 0x125c46485030cb6 0xe24f2c27f009e 0x159c3d186c308ba) (w 0xda409188370ad6 0x1db400789a1047e 0x11fc25a84b10e6e 0xaf412a827b061a)) (q (w 0x1e8c20d87c08073 0xe44f2445d8b6a 0xcbc19682ed0efa 0x95413d8683064a) (w 0x277c4f18165057a 0x1aa201cc7970e8a 0xe43aa42ed88f6 0x11cc4d940398f0a))) (q (q (w 0x95439e873f0a62 0x1cfe28288a68e7b 0x1a8241bc4c11381 0x220a4d0c47508ee) (w 0x68a4d9c50508e6 0xf141e0855f0062 0x3524e0c4a9094e 0x188c3d640d59366)) (q (w 0x1cdc167895893bf 0x14c446e89b30ebe 0x25663ba877d0f26 0x1a0c196832f01a9) (w 0x196c24085b481ab 0x5943bd848184fe 0x1dee15e866704aa 0x26ce39e877501aa)))))) (q (q (q (q (q (w 0xaf40d9c2550365 0x144428787c093cb 0x14c43bd876e8a1f 0xe439e89591366) (w 0x220c41b87388e7b 0x1ce63bb850508e6 0x11cc39c89bb0f29 0x1cf43a387770efe)) (q (w 0x130439a47398072 0x1cf615682bb0cea 0x9fc02d88370e69 0x1d040b2873d04aa) (w 0x1cf630e87ac8e6b 0xe439c87350ee1 0x1dbe28589b68e6b 0x17402a86a10d6e))) (q (q (w 0x279413f85910b26 0x11cc12a81650cc2 0x1de439a8783057a 0xe439c87710e82) (w 0xcb417887a48e6b 0x14c427486830172 0x1d443a7850508e6 0xe439a87570e9a)) (q (w 0x2e64ee87748073 0xaec3af89c90e6d 0x27343af42f1855e 0x19d41788255059e) (w 0x14b425987dd00ee 0x1dd43a287970172 0xbc60b2890c8173 0x18cc3054735861a)))) (q (q (q (w 0x18dc22e460b8b1e 0x11760b2858d118a 0x18ce30784610ca5 0x67c39cc3c50bad) (w 0x103c377860503da 0x1994136826f001a 0x1e3c31187890b3a 0x19fc30c82e90c62)) (q (w 0x18c63c988dd0ebe 0x1d123a0c00f07a1 0x18cc3e046318c62 0x1d36340832d0f46) (w 0x3c1e288630361 0x9b41378737001a 0x1d3e481876d13b2 0x1dc0bd894f094d))) (q (q (w 0x1d3c3af8299052e 0x1e3c3c4859d0cca 0x186433e860b08ba 0x59417883110e9a) (w 0x1e4c15e89e504aa 0x14d429b852d0e8a 0x2e43cb86310eea 0x17413e40398072)) (q (w 0x17fa05cc2550622 0x27120f0c5a503c2 0xe542db42f1897a 0x182e2ce85fe88bb) (w 0x1b0c28784390ac9 0x1f2318c6e10dc6 0x1b8e14c8227137e 0xe2e23a838b0909))))) (q (q (q (q (w 0x1d3623b8055090d 0x1adc287838b0d52 0x1d3e36186c70f46 0x6ba1bac3750cc1) (w 0x12120d7c21d044a 0x15b23a8c39510de 0x1adc287812908c2 0x1b8636187a30dc2)) (q (w 0x1a0c29b8535035e 0x16c0d980b90d02 0x26c20d7c25504fe 0x1222094c6310252) (w 0x18743c64631872a 0x1dde1e380368eaf 0x21123bcc4bf10d9 0x154401b477b8756))) (q (q (w 0x1e0e3bb84ad0eff 0x5123bcc08b0ef1 0x22c3a782a902f6 0x4a43af8535059a) (w 0xcbc195832d05d6 0x25c12a81af064a 0xbae32d81b30172 0x6b424283910025)) (q (w 0x19841b28143047e 0xc9412a830d05d6 0x1d3c195875f059a 0x143c36186b70d62) (w 0x2e409485350f46 0x5940d7832d065e 0x59448681b3012e 0x50e03b88048253)))) (q (q (q (w 0x1d120d6c8370f25 0xaf40d641298252 0x7b2094c7450252 0x16c40a41ad829e) (w 0x1a920d7c1650576 0x1cda175c47508ee 0x1d143cb8129035e 0x1a9a01cc7850072)) (q (w 0xe2c35241298b26 0xe2e02c80530d6e 0x143c1c582eb090d 0x1f8a1c5c6c30f46) (w 0x187434046a78b1a 0xe601c87548f1b 0x75a3cac4c113ad 0xc23e45eb8bd6))) (q (q (w 0xa0402f447d8002 0x41401e80be80bf 0x9bc4e0800c817f 0x22c15482a504da) (w 0xa062968794820b 0x1e8a3d2c25b1399 0x902402c32f065a 0x2fc49342418c56)) (q (w 0x1e0c1e287fc902b 0x2494137819f001a 0x1e0e04582a50552 0x21b612a83111115) (w 0x143a437c1d705f1 0x1c8c29e48838366 0x27841e8453d8d7a 0x2552391c00f079e)))))))) (q (q (q (q (q (q (q (w 0x10c038488b88c6 0x66415148c581d2 0x253e0cf85d6921b 0x13fa082c4b50209) (w 0x1a7c01c49558232 0x256605b84e88073 0x21cc04e805100fd 0x1694332407f801e)) (q (w 0x25624d9c26d1363 0x9bc33249598a12 0x26ee22d83fe936f 0x1d7a082c3250209) (w 0x255427c49bf859e 0x34207872d12ab 0x1674332826f04da 0x227c311878f0f12))) (q (q (w 0x1cb633f86190ebe 0x9bc136840f0019 0x1e242ce86650dde 0xb444f86230f1e) (w 0x1cb428d851d0ebe 0x13ea396c67f0c32 0xe8a4e0c91b118a 0x12644e6c37907a6)) (q (w 0x270428d851d00e2 0x1f7425186770122 0x25c4df875f0966 0xcac174872d0a5a) (w 0x1d7c3ca87369383 0xba44e0872d0a5a 0x1db2396c0390656 0x188c3c489031326)))) (q (q (q (w 0x14b425186810756 0xbe23cac4b30d06 0x164c09481d70076 0x1b2c0b288c904fe) (w 0x6cc315861d0f46 0x1cdc4ec875f055e 0x14b429b84b30f2a 0x9543418681105a)) (q (w 0x1e5638583b08d97 0x1b2e01c872d0d95 0xaec43681b30f81 0x1c643b689d30e5b) (w 0x18a431188050f12 0x2374341867f137e 0x4143af47198a62 0xb9429888dd0d06))) (q (q (w 0x1b2c3be87190e6e 0x220c45c41058072 0xaec33f8629100a 0x1c5626a87148d97) (w 0xdc137808d0549 0xef40ce819f001a 0x17642e785d10772 0x1b2c3c18736811b)) (q (w 0x1e242ce808d0eda 0x26fc30c86230f1e 0x19fc44f83250ebe 0x1b82046c68311ba) (w 0x1eb431581b30172 0x1cdc140875f055e 0x23429b8535035e 0x6be1728714811b))))) (q (q (q (q (w 0x2343be853101a9 0x1d1401c81050eea 0x1cb43d140398f0a 0x3562588492811b) (w 0x416230841b0ca5 0xe8a01cc0390f2d 0x1b2e1bd82818842 0xe43aa46e18926)) (q (w 0x1c663bd84a28073 0x2432121c2430cb1 0x18ac340477b84da 0x16cc02881288f07) (w 0x220e0b2860f04fe 0x1cb615e82550e5a 0x62c11f873506c5 0x1cdc0098137059a))) (q (q (w 0x1b1c35a86e90e5a 0xaf43118629100a 0xc941e587930ebe 0x19fc196832b065e) (w 0x12dc3d5418b8d06 0x17d239ac52d0e5b 0x211a3d5c8051106 0x1cd43c487ab087a)) (q (w 0x279415e825510da 0x1cdc26889d68e6b 0x14b4195875f0e6a 0x240c4da87748e6b) (w 0x1eae15e852d04aa 0x5ec04589af0ebd 0x13441df85d70956 0x1e242ce87ab0e6e)))) (q (q (q (w 0x186430e86230f1e 0x1e4c15e87350d02 0x62e01c818b0a5a 0xaf4436812b00fd) (w 0xb3425d88b080ff 0x1fc39b8735826e 0x18a435e86d70dca 0x19fc197832d0ebe)) (q (w 0x742b0868311ba 0x1d0203fc76d0f26 0x17d422f86530836 0x10f41e7441b8cfa) (w 0x40c04644398872 0x1dc1e7809d08be 0x12bc25184a70756 0x4aa046c00f0a5a))) (q (q (w 0x21cc08186bd0dca 0x18ac046877500b6 0x21b421c841b0d02 0xaf40d98561001e) (w 0x1bcc01e886e811b 0x89430e802f0dc6 0x1eb40be882d0212 0x1d7c1958299135e)) (q (w 0x1cdc09b84bb116a 0xaf40d9807f011a 0x7412a87930eda 0xe44285848480ff) (w 0xe40c5807e811b 0xe5c30788b680ff 0x2dc28587b68257 0x2ee27784e70176)))))) (q (q (q (q (q (w 0x1e0a0bec3951119 0x1fc3a2418b865a 0x227c311878680ff 0x59447241b38cfe) (w 0x12e434e89ce844b 0x125a1c8c07f0072 0x147c4e6441b8a2a 0x128c21cc91b0932)) (q (w 0x9fc027805b0eea 0x20dc33a8737055a 0x1a742968255103a 0xe41c884b902ca) (w 0x93a03fc74500fe 0x1a743f9420d841a 0x142e34e88368723 0xe422fac69d0da1))) (q (q (w 0x7dc0eb46d78972 0x4dc1b346e5827a 0x1e1e02080708e83 0x19fa3d5c47309d1) (w 0x11cc3f648058a72 0x207626287f28fdb 0x21be254844d10a5 0x266a439c1370165)) (q (w 0x16543df48838cc6 0x65c16981ca8f7f 0xa64111829a9163 0x243608587a2916b) (w 0x266e2cf85a10019 0x1a524dac1150129 0x124a4dfc55b0c86 0x1bdc12249c1895e)))) (q (q (q (w 0x273e1b783b08def 0x274e2c982570cc1 0xe623dac15f0f69 0xd3418149dd882a) (w 0x279632e827a93c3 0x4342c049e78b66 0xc14103830a93d3 0x27ae0368288840f)) (q (w 0x13fa4f6c1671135 0x18ec44149ef8892 0xe5c1c787b693e3 0x241e19e890693e7) (w 0x1602439c4d310e5 0x12224fac5850cd2 0x164c35049f78cb6 0x1a7441a49f98b22))) (q (q (w 0x16ca4fec4b913f7 0x12ec05949ff82ca 0x280e0b2889a9403 0x122a093c1270ad9) (w 0x9fa502c27f0b5e 0xd1c48c44838906 0x281e0f485fe9233 0x282619882270d01)) (q (w 0x282e0c9833f0551 0x25924f7c9ef09f5 0x19fa506c33d0d36 0x129a507c6290a6a) (w 0x254432b4a11897e 0x257e197895e9427 0xc0a50ac22f049d 0x153c3484a17862a))))) (q (q (q (q (w 0x199250cc3470d36 0xdc41fe4a1b8b16 0xa2c1ac828c87fb 0xc4c35686fc86b3) (w 0xc9405a83048d5b 0x13a6298868309d2 0xa6237ec4b10929 0x2876199807b80f6)) (q (w 0x1a0a50fc03b0179 0x288619982990212 0x1f5a511c1a10bad 0x20b429e4a258c3a) (w 0x176c33b4a278d06 0x7a41a7830a9453 0x28b637481889457 0xc2a517c43d0b75))) (q (q (w 0x6542ea4a3183d2 0x28d61a783029467 0x121251bc4630cad 0x27dc43f4a39871e) (w 0x11dc33049f7872a 0x68a51ec25f1477 0xd3434a4a3f846e 0xb3404588289483)) (q (w 0x40408186829487 0x18fc2ab86948207 0x13e422885fc948b 0x22c62ed88b0948f) (w 0xe261c485910b69 0x1f8a524c62d0d01 0x292e0b288a90cba 0xaaa526c69f06cd)))) (q (q (q (w 0x14ec3414a4f8126 0x294e2aa84a694a3 0x281e2ce863d140d 0x292a40ec69d1039) (w 0x133c4e24a5580b6 0x295e16582a8938b 0x29660af825704fd 0x25ee165833712f5)) (q (w 0x1ede0b1815d0f6d 0x1ed61cb838f0f69 0x175a52dc1410311 0x243252ec59d0c72) (w 0xacc4664437886e 0x24360798138919b 0x22e252fc0eb0199 0x132c0384a618a5a))) (q (q (w 0x299621683a294c7 0x299e07c80ed060d 0x1eb414b861910c5 0x16ac4f248638656) (w 0x220c212861694d3 0x2472441c26704ca 0xd1c3484a6b8c8a 0x29be0ca85d094db)) (q (w 0x332130c2610cc1 0x11e41764a7181ce 0x10bc07c802c85db 0x29d6259849294e7) (w 0x29de13c85ab0cc1 0xb210dc21b0f05 0x180a3c1c31b063a 0x28fc1524a7983d6))))))) (q (q (q (q (q (q (w 0x1e841404a3f854e 0x29ee30485ec8503 0x39c0b981b706c5 0xa8c1818305029e) (w 0x9c19b82c3051e 0x6dc07487ae836f 0x1b424b41b7866e 0x29fe132866494fb)) (q (w 0xe8a540c37d14c9 0x32c27f4a8386fa 0x2a1e1be83a6950b 0x512544c0910959) (w 0x29dc2da41d983b2 0x32c1844a778b62 0x2a361c083c89517 0x2742547c3610391))) (q (q (w 0x16c42a49d188e6 0x13e242ac2bf1102 0xb2c4944881881e 0x18ac19886809523) (w 0x2a5616a86769527 0x1ada54bc37f0791 0x256c2424a998c22 0x2a6e2c685b092b7)) (q (w 0x24aa54ec15b0b65 0x2a7e31b86810446 0x21da550c6990ce1 0x18243294aa38686) (w 0x164c09d85b2954b 0x2aa637a8244954f 0xfd2555c2530535 0x2c1d34aad874e)))) (q (q (q (w 0x2ac60c782a2955f 0xa3a559c1eb0bfd 0x2ad60ad848b009e 0x5ca1d7c3af0b75) (w 0xd0c15141498292 0x11740d583d0956f 0x2ae616b82868357 0xa9a55dc00700e1)) (q (w 0x2af6131808b058e 0xa8a55fc32b135d 0xb0c55b48f391e6 0x2b0612d829a956f) (w 0x2a5a4dac0471369 0x8c40d64a97888e 0x278613589e0835b 0x282a1b8c37113b9))) (q (q (w 0x169453c49dd8596 0x267e2d0899e9417 0x29ea4cec4511339 0xdf44bf4a798b1e) (w 0x29ee13b807e92ff 0x2ea03fc67b00fd 0xa429240bb88e6 0xd432445238a46)) (q (w 0x3a401645258c8e 0x192613789808c8f 0x29ea4c0c60d13d9 0x69c03f467b8cf6) (w 0x218e12d886280ff 0xda4f6c093094d 0x5c0e74a7b8472 0x2b1608d87d49587))))) (q (q (q (q (w 0xfc41f98427074d 0x2b2609b8586958f 0xda565c23b0c95 0x8ec31f8acd868e) (w 0x1a3a567c6910d1a 0x18fc3464ad18c82 0x247256ac55b15a7 0xd4c568491d8c82)) (q (w 0x2b5e0c982a295a3 0x13e4076842b0a55 0x11ba56cc87d0a02 0x14aa56dc441083e) (w 0x140427c80ed0852 0x57c3dc4add95b6 0xf642184adf88ea 0x23dc3b543d587aa))) (q (q (w 0x1a44562868c87b3 0x23de02380cc8ed7 0x14aa570c6990ed5 0x3b40664ae3804e) (w 0x1042572c50109f2 0x96c3a44ae78846 0xd1401b474b8e96 0x2bae25c84a295d3)) (q (w 0x21da576c1910395 0x11c53848778326 0x96c14e4a71822a 0x46c026429d8656) (w 0x2bc6047800c95df 0x2972574c34715d1 0x41c50f4af38756 0xf32083c4ed09ce)))) (q (q (q (w 0x1d221c9c45f0726 0xeec25144e78572 0x23de08a88f68e93 0xaaa50fc6450d29) (w 0x17743f74af58122 0x2bde2ed85d08fdf 0x7b257cc0f70511 0x17f430085a50466)) (q (w 0x17f411a81ec95f7 0x146c27f4afd8c06 0x147c290802c95ff 0x1ffe25c87fe8a43) (w 0x252580c2390341 0x3b447b4b038082 0x14043fc84f9160b 0x1742584c44b160f))) (q (q (w 0x2b1615385d3158a 0x128c25684bf0129 0x84c108828e9617 0x161c214846c961b) (w 0x3cc24b45878b06 0x12d424c4b0f80da 0x147428d802c9623 0x2c561de85d49627)) (q (w 0x59c3f0820104f5 0x11d423b87a6962f 0x2c6619e830288ef 0xc6618c83170059) (w 0x20120f3c1e7006d 0x5b414348058c52 0x2c7625984a29637 0x13e406184070059)))))) (q (q (q (q (q (w 0x10b40164b1f89f6 0x2c8648d8a7501ea 0x2c8e190831f0059 0x158c04388671071) (w 0x13441318abd0116 0x219e0cb82a6810f 0xb2592c0690511 0xd941b3824d01e6)) (q (w 0x8ac12740f385c6 0x1a40b9828e964f 0x2cae4d584ac9653 0x190c596c645006d) (w 0x131c2908496965f 0x2cce105824e9663 0x1602475c2c111d5 0x2cd601480ef08da))) (q (q (w 0x12b259bc63f0d29 0x2cee0cf8b398eee 0x168401b864312e9 0xb144944b3d833a) (w 0x103c57e492984c6 0x1b9e37386ba967f 0x2d0631e863b006d 0xda5a1c99b0bad)) (q (w 0x2d1e1a08b45867e 0x240c25884431315 0x2d265628a909317 0x2d2e3f880911335) (w 0x219a5a6c3370609 0xcfc3bb4b4f8596 0x29ec2e94b518682 0x293e1aa8a4e96a7)))) (q (q (q (w 0x266c5aac7390019 0x2d5e5278af5165e 0x325acc093165d 0x190c58a4b5b878a) (w 0xdc1e08b2a962b 0x2d7612581c89657 0x124a5afc5dd1629 0xee43ce45718ae2)) (q (w 0x15cc2b84b618bba 0x26ac0c982a88ae3 0x15ce04589d905a2 0x1c624c898300e1) (w 0x325b1c4b10e91 0xa842eb4b6584da 0x1ddc006859f1656 0xd4c1aa8689167a))) (q (q (w 0x24945ad84ac9657 0x2cae595869516b2 0x9bc34a85cd15e9 0xd543bb4b3d9512) (w 0x2cf65448b3d06a6 0x2cae59e8b2b10e1 0x2cac2ad855d1659 0x67c57a48899112)) (q (w 0x267a596c26f006e 0x67c1558b570942 0x198c1368b54967b 0x156c596819f167a) (w 0x1a2c34389a90aba 0x1a2e595855b1112 0x222639b89930f09 0x26ac48149938e8a))))) (q (q (q (q (w 0x2cae11b81a09353 0x2c4205bc0b7138d 0x1acc00849c780da 0x2cb60b8828e8d67) (w 0x2d6a59ec4b514f9 0x20f25aac26904ce 0x12b25acc59d0c72 0x10ac5914b67811e)) (q (w 0x2bb60b68aec96d3 0x2c960168b231649 0x2dae4f7891109fd 0x1d342458adf0909) (w 0xcfc1b54adf8fc6 0x151c01b4b6d8496 0x2725b8c54b16df 0x27609285670212))) (q (q (w 0x42619383290f45 0xca6014802b0645 0x2dce08d81150615 0x16d25bac88d0f1d) (w 0x23943c74b778b1e 0x2dee2d0866496f3 0x2df61c38a0b16e9 0xe8c5bfc3e30945)) (q (w 0x111c27b800b0802 0x1e225bec9ef16fa 0x2e063cb878f112a 0x1e243a287f50ea9) (w 0x2e0e16c89ea8feb 0x128a5c2c6830f2d 0xa1a5c3c3e307a6 0x2e2e5918b898586)))) (q (q (q (w 0x186c5c6c5951175 0x2e462ca85bc971f 0x2bc05880ef00e9 0x175c0a8866480eb) (w 0xa406689ee9727 0x2df400580070746 0xe43b34b7d8066 0x2e5e07480cc972b)) (q (w 0xf8c1e985510945 0x45c27e4b7d96fa 0x1c4c24b99823e 0xe9c43e8b990052) (w 0x8cc2ff4b9b8016 0xce401b4b9d8476 0x13f627e80c9173f 0x2e7a5d0c6090f1d))) (q (q (w 0x2df443e84fd023e 0xd4401b44fd9736 0x5660f281589737 0x2daa5d1c5a51739) (w 0x1c1d18029019a 0x2daa5d2c0310016 0xf8c0038497172e 0x2e8c27e8031174a)) (q (w 0x47c08b84fa89fb 0x2e8c27e80369747 0x2e8c5cf44fd96fa 0xe9227ec4fd16fa) (w 0xea25bec3d306f2 0x1caa5d2c3e1084e 0x1cae1d283a90012 0x2d0a362c6c50f1d))))))))) (q (q (q (q (q (q (q (q (w 0x2e5a5d3c4a9008e 0xe1c5ba4b978086 0x2eae16187249753 0x288a5d6c88d0ec9) (w 0xf8c24b4a238bb6 0x1e3c3168788975f 0xa2e131828a8c5b 0x1db25d8c37b0019)) (q (w 0x1fc3aa49939326 0x1d9c3cb8bb38e8a 0x2ece5d98766976b 0x12b425184c11369) (w 0xdc2248a84976f 0x1f3c5d884f88893 0x8ec4d68afa9773 0x2a1c0158afa9777))) (q (q (w 0xdc27c899d08a2 0x2ef643e8b991776 0xf4c24b80410fd5 0x1e84140800d07c6) (w 0x2ea45de823b1776 0x2e5c5d7428189fa 0x2efe27c84fb0d96 0x2efc1408ba30efd)) (q (w 0x13f45d48bbd1746 0x8ec3d0800c8503 0x180418084fe977b 0x2f0e2ec864e9783) (w 0x2f045e2c451006d 0x2a1427c8bbd1783 0x2ea427e887d1732 0x1f3c0064b998502)))) (q (q (q (w 0x2ea427e8bbd9102 0xce41404bc78502 0x2e8c3658bc09793 0x2f041ce800c9783) (w 0x2f242248ba909fa 0x2e645d18281178e 0x13f63c1828c8503 0x1e0e07681170199)) (q (w 0x2e665d089130b61 0x24442804bc18bb2 0x14025e3c033022e 0xd5a5e4c4ab11ee) (w 0x12342514bcb806a 0x2f3e5918288979b 0x1b2c28e848d1791 0x27345bf842b0752))) (q (q (w 0xda5e8c2810856 0x47c27885511776 0x2eee5d4828117a2 0x2eaa5e8c9910019) (w 0x9a41ac4bab84c6 0x2f4e163828a86b3 0x2e2a564c69b1591 0x8ec3464b8b84c6)) (q (w 0x2f5e162828a97ab 0x325e5c0331795 0x2f6e1338bd984d2 0x20e401b823b0bad) (w 0xb25eec11f0aa2 0x26445ec4bdf8a32 0x1a6441a4bd98cca 0x17f4228864e97c3))))) (q (q (q (q (w 0x10343274be389e2 0x2e740f185ff0c06 0x2f9e43a828097cb 0x128a27ec26509f9) (w 0xcf45dd4be98aa6 0x2fa43ea868c97d7 0x9c40ba4bed8aa6 0x2fc6138800c97df)) (q (w 0x240a5e3c11f178d 0x10ac1d185e30efe 0xa045f3833b0672 0x2a2c0064bf39776) (w 0x78c5f285a50cc6 0x177458983171732 0x2fcc5dd83870746 0xa045f38beb0856))) (q (q (w 0x2fae0f1860297cf 0x114a5eecbdd0945 0x149419c80370aa2 0x2eec5e38bdd17d2) (w 0x2f9c1be837906f6 0x10ac1d483e3174a 0x47c5e24bf38502 0x1e841808501178b)) (q (w 0xdf41bd8603173a 0xe745ee85e0973b 0xde41408bf3091a 0x2eec5f38b9d06fa) (w 0x8cc116821497bb 0x2fbe1328bee97cf 0x2f741c38bc10745 0x2c725f9c2810856)))) (q (q (q (w 0x215c006477f8efe 0x180411d8bc308a2 0x215c2788b1c90af 0x78c19e8be50b4a) (w 0xe9c1d18b130bb2 0x10ac5ee8bbb139a 0xea242bcbf30502 0xa0421583871782)) (q (w 0x2eec42b8b9d17ba 0xa0419c877e8503 0x2e745e3837917ba 0x2442140cbbb10ae) (w 0x215e27c8bbf0066 0x1d525cec51510e9 0x10ac27c4bbb82ca 0x20ca5e0c6cb0746))) (q (q (w 0xcac3af4bc3895e 0x1e5c5c28bc78ece 0xa447b84a8970b 0x21d41d3887d09fe) (w 0x2f9608c8b9697bb 0x323a5c7590e95 0x2f9427f41e183c2 0x2443dd475989f2)) (q (w 0xb23ddc4a90cca 0x78606080c703c2 0x2fce2d281e70bfd 0x12a45fac0410019) (w 0x125c2ac8b9697ef 0x2fa25fcc85716d6 0x24425fdc3d307c6 0x2f9424b4bfd8896)))))) (q (q (q (q (q (w 0x128a42bc85716d6 0x5c41434be58a7e 0x1a545fe84f897ff 0x19140ca85d69803) (w 0x25540f38afc9807 0xe9c43e802b0c06 0x79e2ce897310ea 0x17fc2eb81dd0359)) (q (w 0x128c2aa80371682 0xf8c1e9859d12e6 0x21d65d485e70bc6 0x2bfc31e8119006d) (w 0x1b2c1d18bc10bfa 0x17744b9859d03ce 0x79c5fd85e083cf 0x2d92602cba910ea))) (q (q (w 0x2a3c10a4b6584de 0x9340aa816b02a2 0x2a3e063800c82d7 0x345f9822f06d1) (w 0xc432781e0980f 0x79c5c385e083c3 0x32604cba910ea 0xd40f64bf397e6)) (q (w 0x301c01b4c0b8c02 0x30362d28bf6980f 0x3d403280ef180d 0x19fc3cb4065805a) (w 0x7742ff80ef8c32 0xdc0328c0d0a5a 0x3bc4d640658aa2 0x19424b8b1309e2)))) (q (q (q (w 0x2f741d0852d0502 0x154401b83e307a6 0x3be099896e80cb 0x188c3b188dd0eb5) (w 0x301434f806483bb 0x21d40f385e11812 0x19660485551752 0x79e15982bf0e61)) (q (w 0x2e7427c8bbf10f9 0x8d4301473180ca 0x14fc398475b8bfa 0xf844f4473180ca) (w 0x15145e084fb07c6 0x1960328b9d0e62 0x1cc601b899f0019 0x21d624480e30909))) (q (q (w 0x18440b4c6e702d1 0x24d2373c5b50b62 0x26b61b2836905c2 0x75a4b4c0eb12d1) (w 0xbde17b82f5043e 0x7fe32b81ff0ca5 0x13ec27f85571221 0x7842aa84fa93d3)) (q (w 0x92410a41e18066 0x291e2068a46980b 0x71e52681c706d1 0x12b20eec1dd0cfd) (w 0x11c0064c07822a 0x4d447b84fa9813 0xf8c29f85810956 0x1d9209ac3e107a6))))) (q (q (q (q (w 0x2ae23aec75d113e 0x11341e447659646 0x303629f84f89573 0x23fa4b2c69712c9) (w 0x4e2607c4ff12aa 0x28541b2836905ca 0x1a4434783290ab2 0xf8c2ef8699106a)) (q (w 0xe9c1d280290056 0xca6140806512ca 0xa2c332814d0e49 0x1a3a0a6c2630592) (w 0x231c320828b8cd2 0x1d644cb8037092e 0x10ac57f85590aae 0x1b2c1d18bc10052))) (q (q (w 0xa04032832917f6 0x125c2e0828a8653 0x10ac60787590cca 0x1b2c1d183a50052) (w 0x19414083290bb2 0x1d6c52388d68517 0x24440198b968653 0x1d7a2e0c75916d6)) (q (w 0x20d63b3878913be 0xe941f18b7d17b9 0x20d641a879691af 0x19446b828b103a) (w 0x2f76365875896fb 0x2f725fdc19f0545 0x131420d8b7d0bb2 0x2df603288d7173a)))) (q (q (q (w 0x125c1e9899117ed 0x125c2e088d707c6 0x321e9c3e311ae 0x1244589828f02de) (w 0xb6c591872707a6 0x235c1d080650bbe 0xa2c03285df172a 0x1d6424b428b96fa)) (q (w 0x1b2c1d1842b0966 0x19603288d70516 0xa2e2fe875b0c9d 0x15fa0acc159006d) (w 0x21f460643d38d36 0x99418a8b828eb3 0x2df626289fa91af 0x1e5a5eec1eb0615))) (q (q (w 0x280c3c74bf78c3a 0x1d12501c7450eaa 0x6ec11e4bbb9776 0x5640cd80369823) (w 0x175a0acc2710b42 0x1992609c44d08a2 0x199260ac5a104e2 0x30660068c1784e6)) (q (w 0xc2a542ca850019 0xc0a60dc0370192 0x2c7c0f1831717e2 0x2ea403282810f9e) (w 0x307e08e804c983b 0x180a5eec27117b9 0x112217ec4ff05fa 0xb407a800d183e))))))) (q (q (q (q (q (q (w 0x1f1c18581e303d2 0x112617e84f717ba 0x17ea4a2c2711289 0x2f722fdc66309ee) (w 0xc12505ca0b09ee 0x307450584f70f8e 0x2a145d4828100ca 0x1945d48c1d1416)) (q (w 0x17ec5424c1f8502 0xbf42108448950b 0x30745058c1f150a 0xbf65d480650502) (w 0x1e5a0abc1570cc9 0x1d6c01b44218366 0x304a224c955148e 0x304410a4a0b8342))) (q (q (w 0x76c6024a4783b6 0x26b2602c317150b 0x15dc1b249ad8d3e 0x150401b8a850386) (w 0xc0a0e1c24d135a 0x70c0ed8a8517de 0x92c29f89ac8387 0x70c016839b0bce)) (q (w 0x30c2a880370502 0x70c17d86648387 0xdec27f895506fa 0x175a0e1c55305fa) (w 0xbee0f78231046a 0x92c1b182cb1709 0x15de2968541006e 0x71e2bb869f038d)))) (q (q (q (w 0xda450a8b270bad 0x178c2f381350d3e 0x297c1be8379038e 0x244cb80e7004e) (w 0x13fc0e189550502 0x4d62a982fd06f6 0x13e20e1c58f0f1d 0x4d617e837b026a)) (q (w 0xb20e3c72b09fd 0xd922bbc319150a 0x1d0a395c3030452 0x10823a1c995116e) (w 0x26543a949ad8bb6 0xb6c39547438e86 0x1e123a9c265062a 0x26563c7876d13b6))) (q (q (w 0xe1c33282650e85 0x4d44d68ba106fa 0xdec296837d0892 0xe6c2bb474385fa) (w 0x15de00581750bca 0x25a23a1c5530e85 0x25a64cb86690cde 0x193242bc4ff10ae)) (q (w 0x5c43b249ad88a2 0xdec00488568ecb 0x15442aa803690af 0x71e01881c693b7) (w 0x10824cacba11329 0x276c42b81c70bb2 0xdf422481350502 0x1d0c29682fd06f6))))) (q (q (q (q (w 0xea44b48bf8838f 0x10864f489970052 0x1a641b48a150d1d 0x9c07384210bbe) (w 0x27a42ac899714be 0x241408743038e 0xdec1be8449026a 0xbf41bd84f905fa)) (q (w 0x9c40ef830a81cf 0x4d43e38206826b 0x10ac1d384f31626 0x196073828100ca) (w 0x39c278875b13b5 0xc1a032c06506fa 0x1945d441c78632 0xbf62ec83a880cb))) (q (q (w 0x19421589cd0945 0x2fa21bdc0e7091a 0x291a210c9630af2 0x114c01b82470632) (w 0x273414085e30a4a 0x2fac28080c9174a 0x19456c8519005a 0x10ac1bd8a8710fa)) (q (w 0xf8c4e68bc901ce 0x2b6428c887d0752 0x39c215837b00ca 0x19456c89cd0842) (w 0xa04073842b06f6 0x1a743a98576848f 0x2fac2928453006e 0x140428c80c9005a)))) (q (q (q (w 0x2734032828115b2 0xe9c5d28a8710fa 0x10ac1d482470bbe 0x2412210c37b01ce) (w 0x140428c80cd021a 0x2e9443e806515b2 0x91c1d3800907c6 0xdec073842b0752)) (q (w 0x259456c43e38842 0x194140824707c6 0x12ec47e424786f6 0x2dfc1d442818946) (w 0x39c21589cd00ca 0x10ac4e68065179a 0x324280406581ce 0xac57140e7806e))) (q (q (w 0xf8e204803686f7 0x2c4a210c4090019 0x14542494449840e 0x149654b84ac88a7) (w 0x2c922bbc51717bd 0xf9c2c1468f85b2 0xed400643e78b0a 0x3e4211852a876b)) (q (w 0xc142808b130aee 0x1d0e06587cf040e 0xb23a9c8cf0f1d 0x13ec27c80c30806) (w 0x1f1e1db83848807 0xa2a42bcb130935 0x103c1c285fd089e 0x21f61398a8a8517)))))) (q (q (q (q (q (w 0xbfe17f84090a01 0x13ea210c4210f61 0x9ac5a648cf9626 0xc5c104830291fb) (w 0x241618c88fc8413 0x129a42bc06f10ad 0x321edc4ad07b6 0x132c3cc40838106)) (q (w 0x14fc25b84a492cb 0x25a6033849a894b 0x324cbcb470549 0xb0c15149e9876e) (w 0xddc1d84a4784c6 0x10ec1fe4377887a 0x526102814894bf 0x91e1c388c3048d))) (q (q (w 0x10c2229c4c308a5 0x78c01648c3880e 0x2a1e20e85b0950b 0x2a12381c5a30e05) (w 0x2a1618283030186 0x2eba149c2930cc1 0x2a2e589885700de 0x1f1e2d1840f0f8d)) (q (w 0x291a571cb13163d 0x9cc3a14a4782f6 0x16941388614964b 0x15540f480368c2b) (w 0x9cc3a188270616 0x81c4674b4d8196 0x15dc58f4b7f8192 0x1d0c5778036970b)))) (q (q (q (w 0x24843ba474384e6 0xb8409b836c9243 0x2c2d18b3e95df 0x2ebe201800c967f) (w 0xa1a4e0c5151381 0x2f3618d817104ca 0x122c242805d1121 0x22461ca8ade8917)) (q (w 0x9ac19b83191509 0x270636589c095bf 0x2ac25efc515181a 0x19240064ab184da) (w 0x2fae1658ab19562 0x2fbe16b81710391 0xc0a240c4810cc1 0x8cc1824bf983b6))) (q (q (w 0x30361d588428467 0x304603384b10931 0x2f6a60ec4cb14f9 0x29c427d493d927a) (w 0xf9c2bf83d7094a 0x1c8428943d7896e 0xeac49f43e7804a 0x2d72289c5e1108e)) (q (w 0x295c3af418d831a 0xc940bd8077052a 0x1e24289884c852b 0x128c1db8bea8a27) (w 0x30745b48b828aff 0x2b744554721938e 0x12fc2968247108e 0x24f439087890b1a))))) (q (q (q (q (w 0x22ae29684bf002e 0x1c3c373838f0761 0x6141c586c7003e 0x23ca1c5c58d115e) (w 0x2c4c24946e784c6 0x1d9c3ba84b1179a 0x1b9c3af87ad0716 0x18cc423884102f6)) (q (w 0x1cdc29a8537048e 0x69c2c686230f0a 0x1e2416b82770796 0xe745ed438b9156) (w 0x1e22373c9c70e42 0xe2e1c58721909a 0x1c3c42383770cc1 0x94c49581850d8e))) (q (q (w 0x163431185350a6e 0x1e243c287550ebe 0x12fc1e5852d13ae 0x1784289838b0e42) (w 0xdbc53b484d8bc6 0x541d883770136 0xa5436386b50e1e 0x211c0d386810446)) (q (w 0x14d429b82bf1256 0x188c3c287370eaa 0x1c841e587890b1a 0x17842f1884d0716) (w 0x2c4a04dc5130f26 0x1bbc5714223961a 0x26e04d8796852b 0x158c2a885551071)))) (q (q (q (w 0xe2e13189d7157a 0x21f2289c0cb0019 0x1ed42d8484d83c6 0x1be2455c58d0fc2) (w 0x96451d48af8dda 0x183c24548f39156 0x1ed602a87b48917 0x9fc4d085af0911)) (q (w 0x24fe30786b714b2 0x189c49582190ca9 0x23ce2c688f29477 0x1a32538c0850019) (w 0x7141474a778aa6 0x215a0e2c2dd0166 0x23642ff4857804e 0x185400648d98b4a))) (q (q (w 0x14925b4c34f16bb 0x46c08b850107b6 0x13cc2244b838aa6 0xa5620682948893) (w 0x2f3627d8b970935 0x13ec24d8117172d 0x3076211850097d7 0x307e1a88b250019)) (q (w 0x126410b83e90391 0x126210bc0650c02 0x8440e483e907ca 0xd6c0d28289042e) (w 0x93434a834306ba 0x23fc5cb80cd000e 0x1ecc280851d1626 0xd401985e10bc6)))))))) (q (q (q (q (q (q (q (w 0x85e206809b0c7e 0xf963d9869b06f5 0x17f430085a503da 0x103404d863f006a) (w 0x10bc27c41ed842e 0x30841f286169843 0x26c206821703da 0x130c5cb849483db)) (q (w 0x2de210bc5150ff6 0x6940e483e582b6 0xd0c1ae8b0b000e 0x112c1f4869506be) (w 0x26c1dd8b070946 0xd401985e10bc6 0x2e0c01b41ed83da 0x5ac33243e9868a))) (q (q (w 0x140446785a50bee 0xdc0478115001a 0xf7c1f4893b0c82 0xf6c5c38be90f8e) (w 0x2efc5e643e98962 0x2efe1268362970f 0xa8a5f4cae90d29 0x308e1658c2196ca)) (q (w 0x17842f183e90135 0x45c34a43e983da 0xdc438983fc984b 0x17b43298633086a) (w 0x11fc1e584d90d8a 0x186c3c2878f1742 0x244c2f087890f1e 0x192c34a46c587d2)))) (q (q (q (w 0x1fec10b8031022e 0xfa430980650d8a 0x85e0f685e10136 0x26a1f4c2d7179d) (w 0xa3a362c1ed17d2 0xf6a389c2d702da 0x28125e7c4fb022a 0x1c4c3aa88f300b6)) (q (w 0x34c07b80f90572 0x1d7c295873704b6 0x308c2038089001a 0x1f1c58384ad16ce) (w 0xeac28187750ece 0x16ec1238bcf02f6 0x1e2401b858d1256 0x1b1430c86410d12))) (q (q (w 0x7b42f085e30136 0x22bc12241ed842e 0x195421a83fd03a6 0x223c2f685ef0ca6) (w 0x1dd430d8a3b16ea 0x2e843c487670f1e 0x69c26c81ed1226 0x2c20e9c2170bc6)) (q (w 0x74a0f6c1110236 0xda0e9c09b0d36 0x8ec5c187d51612 0x26c10bca770d22) (w 0xd0c34a41d383a6 0xff620686ee848f 0x13ea21ac5951331 0x227428086898846))))) (q (q (q (q (w 0x113c5844047808e 0xcc018864a8d8b 0x106620c8a86913b 0x1402457c08f006d) (w 0xcc0048409019a 0x2666225841091e7 0x1ed20e9c1d30f25 0x2a3c27d47b580ba)) (q (w 0x13e45828500940b 0x1a443628aca950f 0x2a5c5434a8f8d1a 0x20cc584c4a3160b) (w 0x2404a4b838972 0x1f745828b1c979f 0x28fc2d18bf4960b 0x2644131814d0cca))) (q (q (w 0x2c242534be98592 0x2b3e34c8ace9613 0x2f5a611c4cf13f5 0x140401981bb172e) (w 0x24454b83c90fce 0x19942d1800d1512 0x74c4c885df04c6 0x309e5fa872497af)) (q (w 0x12f41ed8ae10945 0x85a1edc1d30bca 0xf6c2ef8b090cd2 0x1c621edc1d3042f) (w 0x188c0e985e5097a 0x30a61ed87198f2e 0x2f5c615c7ad0ebd 0xf6c3cb86230ece)))) (q (q (q (w 0xeac575899497af 0x30a42ef8bd7108a 0x74c1ed87970c46 0x1f9c0bd87be87b7) (w 0x145426284928f7f 0x18b430d87908fcf 0x30a6217861697af 0x1034543896b15f5)) (q (w 0x2ac41a0833f006e 0xb4c1bd8c29167e 0x1c642ef8b8303a6 0x8bc327496b83a6) (w 0x544301844b0392 0x5560aa814b11b2 0x3457e80490a49 0x30a459f866502aa))) (q (q (w 0x12658484c10036 0x2a341918bcb06cd 0x140425680ed126a 0x55658484c1150e) (w 0xdc07c824b06d9 0x108c5b3802d121a 0x13040aa840d152e 0x2cfc2d2800d1612)) (q (w 0x113c60541559852 0x169454384ad151a 0x19a40aa80488a4b 0xf6c1bd8b090cde) (w 0x1e5a024c1d30bbe 0x177c5c141558c46 0x25ac02481d30c07 0x26543cb464f8e32)))))) (q (q (q (q (q (w 0x19a42ef8b948cd3 0x2a1a337c3db03a6 0x20cc1dd83b70822 0x74c2f284cf15d6) (w 0x193c33785170c06 0x1a741eb460383a6 0xf6c0e985e5172a 0x1694544800c87af)) (q (w 0x220427c8665152e 0x74c2ef8b650c9f 0x2a5c5db466f9102 0x74c38cc4fb09f2) (w 0xf5e30183d691b3 0x177c33486030cdd 0x177c5c181d307ae 0x2362301c1d307ae))) (q (q (w 0xf5c2ef86690092 0x177c5c1860303a6 0x74c10b81d307ae 0x1fec0868b868093) (w 0x145422983e113ea 0x74c5828048821b 0x177c0868b94842f 0x74c02483db042e)) (q (w 0x1243ee8b1d15c2 0x28fa024c78903a6 0x2664280410d8122 0x85e46381d38012) (w 0x13041ebc2e70ced 0x10c074807287b7 0x14ac5918af880e7 0x9a433285250846)))) (q (q (q (w 0xdec6148b3f001a 0x26440248677097a 0x1c64131864e81d3 0x19dc25e866901d2) (w 0xeec5a240e98092 0x129c251857f0126 0x140c44843e1897a 0x10340f08b4488a7)) (q (w 0x220427c88c31562 0x181c308860f08a6 0x1db444b8ad915ba 0x1dd43cb83e1132a) (w 0x5543aa858d1856 0x3a45ca87670f2e 0xb8c5ca40e98f12 0x3a43c241e185b6))) (q (q (w 0x2b3c54740e983c2 0x3a607483e18d32 0x2e72229c2bb14a9 0x15ec1fa83f306f2) (w 0x2bac34b876a8a4b 0x20d22bdc4b9094e 0x15ec34e8679059e 0x3a607480490972)) (q (w 0x2a522bdc6190cad 0x6042de44d389a6 0xebc35041818c4e 0x183c3a786b70c4a) (w 0xebe58b88ab02be 0x1a822bfc2e11585 0x1f0435b87a30302 0x193e1098a728c07))))) (q (q (q (q (w 0x1dda337c41514bd 0x98c0db474f833e 0x22461658b6c836f 0x2c82451c5a11145) (w 0x12bc5f248ab8426 0x231e0138a8a9187 0x2fba46cc5b917ad 0x19045b4490d849a)) (q (w 0xe2e163838a92d7 0x21a4fac553160d 0xeec4c54087858e 0x170624885c09317) (w 0x1fa0c0c5990301 0x3dc59a407f84ee 0x28fe2d08b928b33 0xa02395c3390e55))) (q (q (w 0x9bc0864281878a 0x14962bc8524821b 0x24fa2bcc0cb0e85 0xc740db47438c22) (w 0xc761378af4836f 0x432455c64f1155 0x59c3f0410d800e 0x174243493f8c22)) (q (w 0x174288848694ab 0x134409785828a23 0x297e222868c825f 0xd9a498c2e31261) (w 0x1852539c36d045a 0x1a0c33f83250c32 0x2a261bd8c288c2b 0xdec61483010c01)))) (q (q (q (w 0x103431f87b10a02 0x1812180c557148a 0x7a44b585a3081e 0x103c07347b18c82) (w 0x13542ef83d692d7 0x15644b58c1e87af 0x13560648bdd0062 0x1ec413980cb1455)) (q (w 0x13561a884d48f63 0x1adc00981610369 0x9ac15140138d62 0x6d610381ee82c3) (w 0x2b62515c559183d 0xca4145875b17c6 0x30a43e94329881e 0x135401b47d38c2e))) (q (q (w 0x1aa2546c7b11517 0x1f3c5d74a8f84be 0x1a161928684952b 0xa9a4bec97d0291) (w 0x10b41d44ac39072 0x1f4e10987d2959f 0x14020bcc20f02f1 0x129c1bf820f936a)) (q (w 0xd2456b4ae18946 0xdf45634ad784d6 0x2b9c27d4af587e2 0x2be64da8ae78a02) (w 0x22c16a810d00e9 0xf7c25440758716 0x22c16a870100ea 0x5f43c04075897a))))))) (q (q (q (q (q (q (w 0x109c237438b8ed2 0x83a380c3f307e2 0x83e25184a7152e 0x129c57083bb15f1) (w 0x9c44d847698946 0x26c65db85008f03 0x1db2570c093006d 0x1cdc3aa874508a6)) (q (w 0xe044d844538eea 0x8cc18443838706 0x1a9e35387888467 0x22c16a8ac30ac5) (w 0x344c68b809363 0x5ec324890902a6 0xcdc13582cf02c2 0xa2e1c1828a9587))) (q (q (w 0xcec19c8827006d 0xa2c0068b4d0196 0x2b6456187191512 0xb8c499828b8f02) (w 0x7bc21181c68707 0xcc01880c901ce 0x24cc1c186688e33 0x225c3b6438385c6)) (q (w 0x1814303861915f3 0x342d1840f0f7a 0xdc19c81e9169a 0x24cc3dec7810f0a) (w 0x2bf62aa855105c6 0x1d7c39b82b1117d 0x1d543af82530eaa 0xe0c57e86688563)))) (q (q (q (w 0x1ef21c1c2e31266 0xa2e14585510aaa 0x15542a88b9f1699 0x2d3419c85788f7b) (w 0xedc3c0800d17ea 0x12f425184a70776 0x9941c387f48af3 0x1e04006898d0f8e)) (q (w 0xe0c14585790f7a 0x1ef61b082328517 0x1d143af817f1701 0xe0c561817f8f12) (w 0x9c30b428b8516 0x2a2460783838052 0x26342d1840f0652 0xcfc324877b001a))) (q (q (w 0x15542a882cf006e 0x1e5a194c28b01d2 0xa2c074852d03ba 0xca633481dd8652) (w 0x11bc21480291309 0x341db83ed15b6 0x43419f80190ef6 0x19dc032817f00ea)) (q (w 0xdc30981e11266 0x15440ee8329097a 0x1d614580e90aaa 0x1d42a9890701d1) (w 0xc4019896a80eb 0x2c945ee800c821b 0x2eba0eec10d0192 0x7863e781e503b6))))) (q (q (q (q (w 0x213a145c5770805 0x15140ee432984e6 0x8cc43e8bf08807 0x17be2ca85ee909f) (w 0x1da24b5c2290605 0x20dc1c8820f0af2 0x14fc25c80e90d3a 0x145c58f407580ea)) (q (w 0x111c2e740e98056 0x29ec2e7420f8896 0x53c60d43918ba6 0x288a2bcc5d10336) (w 0x2d4c39847698c9a 0x173c11c864c906f 0x2d6c5db42398ba6 0x2616332890904e2))) (q (q (w 0x288e0ee8a07006d 0x108c29582fb14cd 0xdec0068b5b070a 0x299e4cd807485f7) (w 0x2d723d4c3c30f51 0x2a2427c88810bee 0x288e59280751446 0x2b6417d898509f5)) (q (w 0x1d45928a671446 0x25217dc075182a 0x128c25684c11212 0x299c17d8033078e) (w 0x3217dc075164a 0x13ec064839106fe 0x8ec326498589f2 0x20e43ea85d08c9b)))) (q (q (q (w 0xcec5cf4a238722 0x236a561c2fb14cf 0xbfc00648db983a 0xbec5618c170cca) (w 0xbfe31d87d885f7 0x2bf61388b7b00e9 0x103417f42fb85f6 0x7bc07c887c85ff)) (q (w 0x1404211837b0a56 0x167400680cb0f9e 0xd417d859f0b42 0x1f3a17dc0751586) (w 0x1ca2211c0cb11b6 0x3420780370c7a 0x100a43eca23164a 0x1d4074887d0676))) (q (q (w 0x43460c440385f6 0x342078728821b 0xdc3278a0690fb 0x2baa426c7cf109a) (w 0x434426887d0b8a 0x100c17d80e9170a 0x3a603a8c1500ea 0x301418c80f302e9)) (q (w 0xc451186130d3a 0xdfc28b857701ce 0x29fc211800d130a 0x3a417d80750472) (w 0x76c5f3830681e7 0x13ec1bf85770ed2 0x29fc0ba86130a02 0x2414211800d0bb6)))))) (q (q (q (q (q (w 0x301418b80370192 0x5d4006828b0056 0x184c2ed8a7f0846 0xbec074807501e6) (w 0x32457340e995fa 0x4361e38aea81e7 0x3a617d807501d2 0x266a086c10d00e9)) (q (w 0x3a42ce810d0846 0x1742074c2fb00ea 0x1742086c231046a 0xc2a0bac22f0456) (w 0x2d6c1c841b5836a 0x103c3e9884e83b7 0x18f40f4860509ee 0x10b417e422f940e))) (q (q (w 0x113422885ce8473 0x43419481da8517 0x3a41458a23006e 0x11c421841db80ea) (w 0x7341ea83a50a7e 0xc64309817905c6 0xc2c18184f309ee 0x2c13881590336)) (q (w 0x5d41c88a7f03b6 0xa2c5118037021a 0x3a2086c07501d2 0x176433481598a7e) (w 0xda086c075021a 0x6820bac28b045e 0x8bc2ed8c131212 0x4340ba822f006e)))) (q (q (q (w 0xda0bac07501d2 0x1d4117817505fe 0x3a42aa810d01d2 0x3413981b4821b) (w 0xca400641758062 0xca20bcc9ad046a 0xdc2ea800d0462 0x19342ea417982f2)) (q (w 0x19da0bcc1791072 0x1ddc06586710f7a 0x15440bc800d093a 0x16842cf866301d2) (w 0x5e603a810d0b3a 0x16740bc85d90cd1 0x5660ac8075021a 0x564064811f02e9))) (q (q (w 0x4342cf85a10b3a 0x173a074c07501d2 0x287a086c6430786 0x19142bc4159869e) (w 0x168413880370fa2 0x66e16f871482f3 0x3a60748553120d 0x140427c80ed11e5)) (q (w 0x1d411c806483b7 0x83c1bf8390845f 0x65c1698b488473 0xbee31e8a6e84e7) (w 0xbf634c855914d9 0xbfe1a285530d21 0xc1e17e8699006e 0x34204890715c9))))) (q (q (q (q (w 0xca617e83070aae 0x247401b85571049 0xf0e3098064874b 0xe94004855315cd) (w 0xbf419486650096 0x146c0e943d58d32 0xf542ab89ef0d1a 0x1a64194804b074a)) (q (w 0xbfa025c66505fa 0x112c57243298d32 0xdc2ab83a58d1a 0x12c00382710652) (w 0x12e17e86990cca 0xc1c2ab89070749 0x22b2183c2fd0d32 0xbf434c8037123a))) (q (q (w 0xf82025c3070096 0x12e0258557120e 0x12c53582fd006d 0x155c41f43078d32) (w 0x12e34c804b060e 0x19da183ca8100c9 0x133416f879900ca 0x29f403682df0446)) (q (w 0x168c2894223899a 0x18fc20682950a02 0x181c54d42958aae 0xe961368b7a8653) (w 0x2b9c280837f1311 0xc221eac695022e 0x99427e831b040a 0x167c08680e687c3)))) (q (q (q (w 0x2b9c01488f681cf 0x23e2201ca870822 0x16842104431825a 0x2dfc01b4421841e) (w 0x29041a6826b0c86 0x167c086447182b2 0x2f0436580e6821b 0x1ea401b40e782b2)) (q (w 0x19c1f0449d8b3e 0x13ce1a28a1e87c3 0x1e1227bca790f1d 0xf9410a455795f2) (w 0x1c2bbc1f10ab3 0x15da2bcc61315ca 0x184c2bc820f0b42 0xd1c1ad835f006e))) (q (q (w 0x83e34a868d09e6 0xda1eac03307a9 0x13ec2798579822e 0x2b322eac94d0f66) (w 0x167458983fd09e6 0x17541fec639129a 0xdc321890e8bab 0x154c27d81590192)) (q (w 0x12d44da84ac8c9b 0x2e5c01b8495078e 0x13ec49d81170686 0x301c5c346718aa6) (w 0x193427986710b8a 0x154c27c84fb0d96 0x155e30c85568c9b 0x19c62a98ba1121e)))))))))) (q (q (q (q (q (w 0xdc1e38a3f0aed 0x29dc1a3835b06be 0x13cc3098b131276 0x2e8433885570aa6) (w 0x1f4449d45778c9a 0xf1c1e287db0806 0x2f0c3fd88c3022a 0x154c487464d8aa6)) (q (w 0x261406481788ce3 0x1f6c41b417989f6 0x1d7a24ec643093a 0x5ec1b182ad0536) (w 0x12b42e98077021e 0x71c1288b5b0406 0x32410381350632 0x2c4c28d849d06a2))) (q (q (w 0x190c211899b02f2 0x56423880e70ce2 0x39e32685770aa6 0x154c1ea84f3006d) (w 0x2fac1078b12826b 0x24ec09a810d1782 0x39c32685770aa6 0x39e3268ba10aae)) (q (w 0x1d12086c0c715cd 0x175209ac75513fe 0xc0a073c0e70aa6 0x9c401b81e50fa2) (w 0x83e036828e82f3 0x9c6135892313c1 0x1e3c231861b0ca5 0x2e843c487850eda)))) (q (q (q (w 0x3092211c0e707ab 0x270427c4471913a 0x108e2a984230a2a 0x190424ec3450d29) (w 0x15de2a984230aaf 0x7744a28295006d 0x108c571833d062e 0x264a2eac5770aa6)) (q (w 0x1c1d581a5039a 0x209c206878313ea 0xd7c1ae80370f66 0x91c49d868d068e) (w 0x6c02485770846 0x17542a98b09096a 0xeb4361464d81ce 0x18cc2dd82190d6e))) (q (q (w 0x7fc51b858d1256 0x1cdc15f886d08c6 0x1d543c2876d0ece 0x4543fc421981fa) (w 0xeb644084fb0792 0x18fc01b82190f11 0x2c2425a864d0c32 0x154c21180e70baa)) (q (w 0x1f6414a42198aee 0x2a1214ac63f081a 0xc6c0158265067a 0x864211855315c6) (w 0x17e406385008bab 0x26cc4c68bd9001a 0x154c211824704c6 0xd741f487268bf3))))) (q (q (q (w 0x147428d848f11fe 0x10340ed8a45001a 0x76e56a87b3104e 0xda31fc0e70f11) (w 0x39c4c88b0903b6 0x22f20edc4230aa6 0x243449d87450c32 0x2c4c3af81a515d2)) (q (w 0x76c01983ad0bf2 0x264458484b50036 0x39e211855301ce 0x18fa0edc3471275) (w 0x15dc10c85d501ce 0x155c01b40e797be 0x39c02587928433 0xd14320869281cf))) (q (q (w 0x124c531849a8847 0x1e2430d8aa48aef 0x178c00c83ee8bab 0x17e61dc838487df) (w 0x269231fcba11405 0x28fc5cc464d824a 0x2ee44888bfd088e 0x1f3c0738577070e)) (q (w 0x154c27d80c309f2 0x1c5610183628aef 0x71c1fb81d10be1 0xdc1a880c90a02) (w 0x5645d0851b0f1e 0x15dc48786430c32 0x5778aa6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222655534088210),(9,7869763114865550529410070061744152),(18,224855228514332),(23,222656339492894),(28,1144037462735388731),(35,8634076146023695310995),(36,1049465171914481850),(37,140204444442837),(47,25390246315180194898550802),(50,129758010237125),(56,7969952814327376576658),(57,116558635663509),(58,136904634491092),(61,2287648496959042609177),(63,69822948220969),(65,873798943896707223),(67,1013420429359358105),(70,409874300838453321),(77,1144050660432199899),(78,3579082712253777256456),(91,27505866598602031528951835),(92,382838407678042141),(93,232760233584327519685652611106),(95,1270064574820999191),(106,120960574890180),(115,140202431127752),(116,136903896236219),(119,65289410679062857379946644),(121,70730351788226114873680031),(129,8523096095),(130,60479649718341),(131,698225990808482368784529850389),(132,1765453939111059511),(134,70730351788226114873450643),(137,1008928922883293336),(147,436899746758762521),(148,26374594578),(149,46734411997225),(151,77379554490089513524912281),(154,98967321673826),(161,14496292887),(164,11476992165),(166,1121496924677275796),(170,17046560871),(171,11946778787),(172,1148544913472184495),(176,855786745887121574),(180,22971509232241996432949276),(181,77682191579682167781089416),(186,70729318639943150436868250),(188,9408767322481753350302),(190,7181344841),(191,1144042963649085608),(192,6912598051),(197,8523309103),(198,6789190041979644567688),(205,1121523314298626201),(213,32644133436415625268699177),(214,102266125508775),(215,136904701452441),(217,128658296528990),(218,70729171052474814881349786),(219,102816619602077),(225,1917027),(226,576945347238037414245242708116),(227,918838790138970266),(233,72241951798120116749811859),(236,49515893021059882311932294552961187875),(237,140203706245279),(238,8670969634170040967327),(240,8191345281054136459435),(243,819738703185780789),(246,7969853728537095381128),(250,1342104578082299938),(255,7382630445),(259,855786745484386458),(260,1067457577842262189),(262,103915728519336),(263,7859159753297432445081),(267,72241951834150564043260051),(268,1148547112495595678),(269,8523227183),(272,6044425489279064975790648410341410),(273,1121516718034165913),(274,7181082665),(275,499930348655099951),(279,1121524415018467525),(281,846779546229661850),(284,8560329705973593170078),(288,69824357457961),(289,59378996977705),(291,140203706269879),(304,53881573171235),(312,9482774974608308519078),(313,75264192600716638376313001),(320,8523409194028849610910),(325,1044962122311393487),(329,441397847687356455),(330,9408897943915122516155),(334,571989591960371222),(335,6752323574330410852500),(344,819754098429173796),(373,216059739791394),(374,218259165700130),(376,140754200355017),(379,737844302162181460226912567322),(381,8671014676765800259753),(382,140204444442783),(383,140754602909871),(384,77077691979073980659785915),(387,1049463522445557957),(396,13691756731),(398,104465886920851),(404,15905644612),(410,2877975834164675854366),(428,860287045637144723),(440,1459212463790161989),(442,45084607799346),(443,1468225710895726663),(445,123160135106733),(449,1941661),(452,4899495972),(453,1053965471529566293),(456,8560329705973794521246),(457,5167980614),(466,15503646883),(470,5172596350271066059957984623657119),(471,1148621784530773692040486996786277915014955026),(474,68312389414486470093455506),(481,128658498609349),(489,9408852909568586088656),(490,128658297323720),(491,136902687924377),(492,8486403049913471115334),(493,136904768299161),(496,64382827008333724781854867),(497,986399931912011934),(498,1917093),(499,3542193746400703250460),(500,918833841732657300),(503,614087780394927324580592025752),(510,77077692010600827922899157),(513,70730351788226114873671831),(523,817073675336435017756311044138),(524,6577430605),(525,1013430327178862740),(528,631419546256468263072937107602),(529,1153061708111790255),(536,7010609521507941212313),(538,59380809392202),(539,1765463286167887918),(540,75264229467177692486492308),(548,67405768890801585246396594),(553,954873084246294680),(558,59379332751396),(568,9408893446363412684955),(571,31132976175410885589000222),(574,1801489334609272867),(576,3615944675205281366052),(577,28110661563311823107014692),(581,32946623168251562847207458),(590,140203706269871),(594,1013430326172106902),(617,1121523865665069209),(618,9408897943914652590239),(627,6715425557287482589209),(628,465521978620982868001753358418),(633,140203236507823),(635,15704375370),(638,918837140468826260),(645,16711950489),(647,1769967986112372780),(648,436895898602479645),(649,986394983572717723),(656,123709890928812),(657,123160135155924),(658,77682044212921552598540424),(670,3542202753600092225566),(683,140203504943279),(684,8707917148469618647210),(689,855785096552530073),(696,1157548814259364036),(697,9408798848778388185241),(699,77077655117111030699221172),(700,113262516879515),(701,16039673904),(703,8560194570494699405465),(707,77379554490087314837536928),(716,68010268680582400750887061),(717,58829979541554),(735,56629546901545),(736,8634062631925674623125),(746,15435915344),(757,90069069184355891866329122),(759,495455339820146730),(761,59378996977701),(762,136904298897561),(764,8523413686633763471555),(765,71032767728592055201939643),(769,2089330849000679673046686545182738),(773,1071986469458731178),(777,1941738),(778,1058448727709048926),(790,128658296529007),(792,46734747705364),(793,7382769741),(799,15704948904),(803,112161730027669),(804,104465954168979),(806,29319439705384472763662361),(807,15906611389),(820,139653682036936),(823,1486240109874995269),(824,140203706245307),(829,92367500042293),(834,105011884179550),(836,999919527558471834),(837,17114652855),(839,918833841732681881),(848,213859441066002),(849,846779546229620799),(850,216058464321554),(851,126449542045732),(852,218257487577106),(853,220456510832658),(854,342307110677479452),(855,224855362748446),(857,215506963595273),(858,3252489),(859,213310356422684),(860,2804125800877313556508),(861,217708402933788),(862,220457316237342),(863,222656205258780),(864,3186987),(865,213860246470686),(866,9408915959963302092986),(867,217708537167902),(868,628943666177924526870420431049),(869,13624737989),(870,102816686710948),(871,3219787),(872,140754200207513),(874,3252503),(875,16711950519),(876,3186971),(877,3219739),(880,990910679573160136),(881,2251540603391880423469506143387666),(882,1342130966160039973),(883,117111478722713),(884,3252519),(886,3318091),(887,1071985919098699949),(891,1765437995051483176),(894,990909029500354708),(896,70125962651884296712274056),(897,1058466322244468931),(899,3252549),(901,3187015),(903,3252551),(905,846776247090700436),(906,7010609525906256257184),(908,4746633559433165651445003779850399),(911,71032620136623418419798216),(912,15436079198),(913,98531217794714170529488921),(914,6789217068525479542932),(916,1071985919098716362),(917,9445579745285922767023),(918,127008694321353),(920,71939609590682877617750162),(922,123707340300424),(924,1071983720075387046),(926,69826169495607),(927,436899197338927177),(928,9445746380121671401625),(929,32946364783221895181074452),(932,122060287893705),(933,102266796671027),(934,50583239565331),(935,1040440927611838622),(936,50583239729188),(937,15704318022),(939,1117021358972141679),(940,1013430877135995077),(941,1062978719843958959),(942,1053944579600932958),(944,9371981917425580884038),(946,918833841732690089),(949,1153061707239186583),(951,50033483989069),(955,127006949097630),(956,127007083389081),(957,855785096552505507),(959,9187464954137028182174),(960,15772115107),(961,995400533492850834),(963,810733705035440277),(966,8523702334),(970,1751943140833026114),(973,6789217068525546659988),(974,8560329690579088072873),(975,118760544854169),(976,1071986469458452675),(977,215509513912350),(978,571989592027619350),(979,31132717844420014532444178),(981,423388948615307290),(982,69826370822199),(983,104466155479194),(984,1148547112294113455),(985,1148547112361484495),(986,382843905034723349),(987,2804202359321729925138),(988,210472778704296257388619669522),(989,8670942601027673055410),(991,9187302806955035025511),(992,216059135492124),(993,140203773485214),(994,8781708649255677542556),(995,1058466322445795523),(996,13020651699),(997,15772475570),(998,846779546229530778),(1002,131404995747998),(1003,7382851626),(1006,136904097570966),(1007,58829979689010),(1008,7248601124),(1009,53881774612516),(1010,382836208453361689),(1011,1121520016971964612),(1012,1148541613997891744),(1013,117111478861974),(1014,481941791085076530),(1015,1040455772226789542),(1016,127007888842902),(1017,140754200232119),(1018,126455918166084),(1019,495452590436900937),(1020,140202431004822),(1021,1013431976647631002),(1022,120409812099222),(1023,140204444491926),(1024,140202833780886),(1025,104465887043734),(1026,8523571279),(1027,69825498669118),(1028,140200283381914),(1029,140204444549304),(1030,252231819259576340),(1031,14966317118),(1032,136904768684201),(1033,136904768659625),(1034,698236568872411421204048740375),(1035,140754200207544),(1036,136904768659640),(1037,136904768757976),(1038,136904298897591),(1039,140754200354985),(1040,140204444541097),(1041,990910679573176515),(1044,102816686727318),(1045,855787295844245658),(1046,8523472958),(1047,990910679573176521),(1048,1040453574210429078),(1049,123709756735638),(1050,139653413290166),(1052,113262516822174),(1053,69825901084719),(1054,1071984270166999241),(1055,1153061707843354831),(1056,8523669542),(1057,6912786470),(1058,7382818886),(1059,8523669574),(1060,140200014946454),(1061,69825901346895),(1064,1121523865061089461),(1065,1035941177416278213),(1066,4464494909193460293657),(1067,986405429537317021),(1068,53332622778400),(1069,7010609525906390458528),(1070,1071985919501590729),(1071,140754199945369),(1072,1071984270165958695),(1073,69823804902848700724215863),(1074,999917878425231510),(1075,8523224525002509721750),(1076,70124486727690471777525896),(1077,8560118007651766665352),(1078,265743167897444377),(1079,8486506695383976550550),(1080,140754602934455),(1081,9187491959788853690504),(1082,46734747664413),(1083,855784546461147305),(1084,70126220762173494508462216),(1085,819753549076562071),(1087,59380205264969),(1088,1058467972988494019),(1089,71939831082206804470775980),(1090,8781690634857973596329),(1091,8191246112243277250598),(1092,1008889884314222633),(1093,11216115846105631408168),(1094,876612),(1095,7181344845),(1096,1153022121666224288),(1097,59380205199433),(1098,69826169856038),(1099,60480388079689),(1100,1053968769662468258),(1101,7248633892),(1102,131407344877727),(1103,8523702366),(1104,1044962120432017571),(1105,1071983718196240547),(1106,12818833502),(1107,50583239802953),(1108,252230719546662932),(1109,136905104203965),(1111,113261375840403),(1112,9187518980837935972488),(1113,1071986469458731210),(1114,252231819058339862),(1115,59378191736873),(1116,53332622934089),(1117,495452590436704297),(1118,60480052191273),(1119,3136198723250170396697),(1120,136904768561336),(1122,98966449619093),(1123,8597169143778523914397),(1124,65289853013548929068187684),(1125,855787295844262058),(1126,544968543952085028),(1127,999919528095088794),(1128,1117020814183030952),(1129,136904768684215),(1130,65289853400927223680278664),(1131,117110539198617),(1132,139653681111143),(1134,69825297080375),(1135,572015983461146715),(1136,121502545199177),(1137,2877899259225504448536),(1138,876580),(1139,50583642480713),(1140,15168086163),(1141,4464440851153048338457),(1142,6912884786),(1143,1121524415756566713),(1144,15168192699),(1145,8191340770857976283292),(1146,46734613487686),(1147,102265051635863),(1149,1153061708111864030),(1150,103366643867802),(1151,837767947586076827),(1152,7859159753297432559763),(1153,127008492921033),(1156,15168135351),(1157,6577037348),(1158,815246651652620424),(1159,140203706269883),(1160,128656686538949),(1161,15705358435),(1162,122059079803039),(1163,140754200363221),(1164,17181958303),(1165,136903963353236),(1166,140754603040943),(1167,50583642480708),(1168,116555481145417),(1169,1157529020365422758),(1170,1040435979809480854),(1171,571990141984759834),(1172,1040435979809628329),(1173,7382818854),(1174,8670987641972017627331),(1175,122060287893699),(1176,1153058408301666473),(1177,136902688047273),(1178,123156108107928),(1179,13355704423),(1180,118755779526759),(1181,140203706245310),(1182,999917878022414515),(1183,6912647213),(1184,1121515067961442473),(1185,855787295844245674),(1186,1058450378654703779),(1187,69826371133531),(1188,752131927787847702),(1189,140202632265839),(1190,1148547113099706558),(1191,8781690634857772146863),(1192,252231819058356271),(1193,122060286779415),(1194,120960977551519),(1195,11879170128),(1196,3579091738697908314141),(1197,59379802611780),(1198,1071985919434211494),(1199,69825498406943),(1200,69825498374175),(1201,140754602959038),(1202,959377234703327385),(1203,252230719546728493),(1204,990909029164687507),(1205,7010609527555859292335),(1206,1044962122310148135),(1207,65289410679062857581273236),(1208,574467049787519346391219757221),(1209,1062978720179642575),(1210,1071983720075485350),(1211,65289632134584929007206536),(1212,65289410679062857581273238),(1213,127006143865001),(1214,1053941830285353125),(1215,1071985918226243779),(1216,7181082669),(1217,118761551593629),(1219,103366442524835),(1220,1071984270166769859),(1221,8523355142587386716296),(1222,15772180658),(1223,15168086179),(1224,15772065955),(1226,128657894473855),(1227,927842690590458006),(1228,1076488967493869762),(1229,15504007314),(1230,8670987650768714547362),(1231,1071983718196175011),(1232,213860716535842),(1233,959367887847833757),(1234,3579033167161190498332),(1235,8560293671679284551816),(1236,1148544912868319406),(1237,17114587310),(1238,1144045712696926382),(1239,279255616248537126),(1240,9187406390847855640729),(1241,15772082339),(1242,100065961246871),(1243,15168102547),(1244,53332018872397),(1245,99740291264844232514953282),(1246,2804103275731411501080),(1247,140203236384958),(1249,53881573171253),(1250,1153058409308496073),(1251,117111143178393),(1252,1153058408100192409),(1253,7181320242),(1254,128106796474565),(1255,1468216364308684869),(1256,53332421550100),(1257,5503361059),(1258,53882177216562),(1259,122060287697049),(1260,122060086370457),(1261,14967070894),(1262,100617059377302),(1263,69825901060151),(1264,1148521271623344298),(1265,119855291048031),(1266,445889352217042980),(1267,486421748863377444),(1268,110514274582674),(1269,7859159753297432559769),(1270,122060287697055),(1271,120960977592474),(1272,581901641568073349944506171554),(1273,3136257265096450080786),(1274,1148538315060330682),(1275,59379332751380),(1276,26106159122),(1277,136904298922165),(1278,16711950517),(1279,59380205002793),(1280,8301863583471933489288),(1282,8191345281054606114975),(1283,1062978720179380399),(1284,571987942693027887),(1285,571996610686834115616328450210),(1286,140202833830075),(1287,8523620431),(1288,122059280818326),(1289,4058644014976307970095),(1290,131403519197352),(1291,855786745685754026),(1292,17114603679),(1293,1458275),(1294,4685725226541284319257),(1295,1148544913472209071),(1296,571987942693027871),(1297,8560329705973794463902),(1298,8523702314),(1299,4685905389768638054430),(1300,1121523315305283753),(1301,9408825872575444041887),(1302,14647174186978827886626),(1303,495452590437032015),(1304,8670825501388973662362),(1305,8781695141206178521257),(1306,9408686257138100986026),(1308,50583239802947),(1309,7248601135),(1310,53881774465043),(1311,130857387475107),(1312,1148548761762881719),(1313,12550856857),(1314,1148547112294277310),(1315,104465887043623),(1316,69826169856062),(1317,3136275286093304504340),(1318,76775940139500295285047456),(1319,1148518522240155807),(1320,69825095778335),(1321,120411020058774),(1322,414377900465627165),(1323,855784545857093782),(1324,30789882634260),(1325,10847144907794861588519),(1326,1148547113099509926),(1327,1153061707239268559),(1328,122602056810569),(1330,130305551278274),(1331,13825990843),(1332,490946789235949621),(1336,106663500783767),(1337,1153024871049322656),(1338,136903963353284),(1340,7382851658),(1341,131405465313438),(1342,990910679572979865),(1345,124808261599429),(1348,130307162087636),(1349,9408897943914652590254),(1350,1148547112294269115),(1351,1787965339641208866),(1352,1040435979809603753),(1353,8523276335),(1354,8191345281054136434850),(1355,126457461932231),(1356,213312571277340),(1357,7248601156),(1358,11073847394),(1359,8523669551),(1360,140204444549336),(1361,1148518522240180390),(1362,7382851664),(1363,7248076835),(1364,1747423596542001192),(1365,252231819259592726),(1366,574469468045031985667647225992),(1367,116561924366499),(1368,873802793664045225),(1369,8781713157805590405283),(1370,56826302738908812119932965),(1371,1148518522441580710),(1372,1035950523265114306),(1373,810737553594581141),(1374,100617462005913),(1375,571989592027619366),(1376,265743168031735830),(1378,574474002033287802400930152614),(1379,70125667485961969869537416),(1380,9408852909568317587609),(1381,1076488969238724799),(1383,130306356609221),(1384,1153061708111470767),(1385,1153061708111790287),(1386,140754603040975),(1387,842274297670394025),(1388,1008928377020252357),(1389,15034097867),(1390,1008928377020252369),(1391,1058466322647048375),(1392,113261980008599),(1394,8191340768108593004690),(1395,8634076146023695663258),(1396,17114448063),(1397,136904298971334),(1398,70126220762172394527023240),(1399,9445746379021354344601),(1400,106663500832919),(1401,1148547113099247687),(1402,70126073332352037504467080),(1403,9187550532427431878822),(1404,109958545637473),(1405,71939794188730202729169068),(1407,986405430141468826),(1408,1076460377775333538),(1409,819742003801809045),(1412,8486502193434690388154),(1413,8191259701116008644754),(1414,1067454278904684692),(1415,7969952806079764340889),(1416,117111142949012),(1417,121510733455532),(1418,9408884439712907468966),(1420,1148521271623303338),(1421,6936804533563976655011),(1422,136904097571014),(1425,13691756725),(1426,999919526551707795),(1427,97318323159207),(1428,465521072037501322492722258073),(1429,860287595661549730),(1430,6936804533563641110676),(1431,140203773452446),(1432,1013427025690697876),(1433,97318457376933),(1435,1148547112495603902),(1436,1040453571391504534),(1437,8523395661787611512982),(1438,120960574726297),(1439,8707921669112951423148),(1440,131407411994782),(1441,1071983718196101266),(1443,13825990839),(1444,574474002033256276653447127206),(1445,1040456322788171959),(1447,1040432131183288470),(1448,127006949236919),(1450,127006949154995),(1451,77077544251979210161438882),(1452,1148547113166889161),(1453,127006948999314),(1455,9408879922918737649830),(1456,8523301092793580413097),(1457,122060086567113),(1458,13020618931),(1459,122059079540883),(1461,1053963273782206618),(1463,123710024827038),(1464,15101321390),(1465,842270998262964375),(1466,1916996),(1467,7181205540),(1468,1916964),(1470,136904298897589),(1476,846777347407757476),(1477,112162468438180),(1478,495454789795504169),(1479,58830784749609),(1480,60480321019942),(1482,1144037463138140328),(1483,102265185853589),(1484,15705358404),(1485,1148531167496462510),(1488,1917037),(1489,120960977461407),(1490,128107333427397),(1491,8781690629360213868699),(1492,1917125),(1493,824258248886730900),(1494,128655343255610),(1496,111613651992722),(1497,102266662355071),(1498,139650460450984),(1501,12080971813),(1502,8670969634721742938274),(1503,7010609525906256240800),(1506,131406606360750),(1507,102266796236863),(1508,67103463635404787455312028),(1509,1144028117624897718),(1510,67103500542409780936261790),(1511,878301993499820183),(1512,129205636866194),(1513,824258248618221716),(1514,1153061707239121071),(1516,129207784456373),(1517,13020602547),(1518,1058450378587398298),(1520,140204444418229),(1522,123709756735686),(1523,8707723493685574607012),(1524,9187537021075908370600),(1526,9445881504055290224798),(1529,71939794188732401953521810),(1530,106663500767381),(1531,17046560875),(1532,7010609527555859275949),(1533,8523251547150365376687),(1534,131407344656581),(1535,6936804533563976687785),(1536,77077655076579184211435710),(1537,9408879933363896836265),(1540,106663500800151),(1542,13355507750),(1544,959377234703327379),(1545,1040455773703495846),(1552,873802793664045222),(1553,136904298799285),(1555,58639691468378040452792471),(1556,15906611372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdbc1cc87950e09 0x223422d84610ea6 0x1e143c4861b0ca6 0xf2c23f8ba10f1e) (w 0x15de2bb836f81ce 0xd461a880c9040d 0x243c5158643006d 0x56433285a10b3e)) (q (w 0xc540bc45f184ca 0x126c3238401152a 0x5e627d80c909f2 0x243a0f0c1e11469) (w 0x7841f184019332 0x3240bc802b0636 0x15dc13284f909f6 0xd3c5fc41798aa6))) (q (q (w 0x11143b283ee83c3 0xed40068381121e 0x17c40738965006e 0xd4428d804b0aa6) (w 0x5e4589831b03c2 0x2c62025c57704ca 0x77e132831b03be 0x77c02580cb07c1)) (q (w 0x15dc0bc8b130a36 0xe7420084f88097 0x13f2065c0e70742 0x2e840658491153a) (w 0x154c073804b0742 0x12e2bb82651436 0x240a065c2e112f1 0x1bf20bcc0e70aa6)))) (q (q (q (w 0x12c0bc8471172e 0x77e073855309f6 0x174c2bf83dd00e1 0x18fc2ee824d02d6) (w 0x2d9413a814b02a2 0x1e0c33285f90d22 0x12c3098b131336 0x77c27a80e70aa6)) (q (w 0xd7c1ad85588297 0x7c4321883f0d2a 0x52c00380c7006e 0x13cc02586131626) (w 0x13da0a5c1df0aa6 0x199413a82470c32 0xfdc025800d0b3e 0x5462a9814b0a02))) (q (q (w 0x10444cc8447147d 0x25c410a416b8016 0xd7c1ad8b5f0bba 0x1a3434a84470c7e) (w 0x54400481d30822 0x146c589816b03e2 0x77c279804b0c26 0x52c2808adb01ce)) (q (w 0x2b9a0a5c36f0aa6 0x52a0a8c44706fe 0x10d43c4414b9752 0x11c45e641d38f1e) (w 0x77e025855309f6 0x23cc00685a711d1 0xd141a38987006e 0x1a3434a835d06b6))))) (q (q (q (q (w 0x8561fb84f683e3 0x227410b827595ca 0x215c2a981f10c32 0x77c28d804b0296) (w 0x15e4155417982f2 0x167c2e58ae70806 0x77e12384f30c86 0xd740f8c2690511)) (q (w 0x244434684211646 0x85e27c8c0117fa 0x1c58a83e90341 0x39c572803711fe) (w 0x263c00642478a02 0x140412380c71336 0xd640dc81a0848f 0x1a5458a8bb107e6))) (q (q (w 0x2ff4488816b02a2 0x12341238adb09ea 0x17041ce82170a3a 0xe84279861300ca) (w 0x77c332416b81ce 0x2e620b5c16b04c6 0x12c0a5816b070e 0x2834025c1790aa6)) (q (w 0x52c50c8b968297 0x39c3fd84c3092a 0x52e02585430a2a 0x52c488846907a5) (w 0x14542a184c309f2 0x1cba025c0e70096 0x2fca0a5c1e709ce 0x9c3948617081e)))) (q (q (q (w 0x64c551416b8052 0x2a3447b84a682f3 0x1ecc265849500d6 0x1ae07384fb0096) (w 0x13ec03588c50df9 0x332035c0e70aa6 0x2f42066c0310f62 0x12c440806b12d2)) (q (w 0x28c253406b8aa6 0x132c24c83f50327 0x12a0dcc04901ce 0xa5454541df8aae) (w 0x21143c441e78096 0xcc2068ae4842f 0x91c23781b8848f 0x12c1fe851b03ce))) (q (q (w 0x1ae2a9806b03be 0x1ac03884b101cd 0x12c445784a680d7 0x77c073806b16c6) (w 0x1f1c5e8406b8aa6 0x3044035804b01ce 0x1cc2035c0e700d6 0x1ecc5d18a23139a)) (q (w 0xff44a6859d0c72 0x39c1d0839d0096 0x154c10c804a8373 0x79e30c821683bf) (w 0x12c425181db0756 0x1ac2a981b903be 0xa54123406b81ce 0x1ae025855300d6)))))) (q (q (q (q (q (w 0x12c4253808f0431 0x1ac02580e716c6 0x16940b5406b8aa6 0xc432080cd001a) (w 0x33650c8036811f 0x14543d98881011e 0x12c03585430ff6 0x23c0638218811f)) (q (w 0x150c28a87fb0f66 0xaaa025c04b00d6 0x1ae1a9819904da 0x1402047c2310605) (w 0xa643af40c782a2 0xe2c3b840e78e96 0x5ae2ee8a3282a3 0x2c8c10980f10645))) (q (q (w 0x3c61b2836b0632 0xbea0ccc58d075d 0x2c2a0dcc59d0bb6 0x5643c441db876e) (w 0x2c2c57c41df8aa6 0x244c5d085bb0756 0x186459281590433 0x1ec40ef893b0062)) (q (w 0x9c43c28553069e 0x24ec3488a7b046a 0xd3c01880350aa6 0x11c1d587f882b3) (w 0x1e1448982190b76 0x13cc01a80310f12 0x11e2a9849d0c32 0x29ec023831d04e9)))) (q (q (q (w 0x13cc24e86191596 0x154c01a81590062 0x76a023c5530aae 0x187c55241598012) (w 0x6160c2892a83b7 0x1e220efc5a10e49 0x1e3a10cc9130b7a 0x77401b42359722)) (q (w 0x6820eec34d148a 0x96c476414f829e 0x61631381848343 0x13ec005837b0e31) (w 0x12c01b80c915ce 0x91e2a980471736 0x46c08b80c70ff1 0x2e8457c815084e3))) (q (q (w 0xefc10a89f482a3 0x12c49d861902a2 0x154c023803704e2 0x9c449d864b048e) (w 0x8562a98047006e 0x85401b83471299 0x2842123c553008e 0x30a459f42758112)) (q (w 0xeb41e4829586f6 0x12c04482750ff2 0x135c584431b89aa 0x1d340cc431d8096) (w 0xac43aa82b3116a 0x1c4c3a587850ebe 0x14ac06980f901ee 0x1dc08a84fb0a06))))) (q (q (q (q (w 0x1ff41f7800d080e 0x85c1d58b6713ea 0x2b7407e87890eea 0xc743e3893b0c32) (w 0x135412383470636 0x154c56c8047006e 0x24ea069c2150096 0x1fe41d5835503ce)) (q (w 0xdc12380d30126 0x113c33840d3808e 0x2c2c0a840f781a6 0xcf449d8b250c32) (w 0xcc2a9804b01ee 0x34c025830101a6 0x8640bd8aa281ef 0x290430c826b07de))) (q (q (w 0x22c29584d70856 0x14043fc84a30186 0x112c227844509f2 0x7741a68a41137e) (w 0x34c023855301ee 0xf1c1ea40f78096 0x179a07ec0d30776 0x2d0c00685cf0322)) (q (w 0x12c26b80851336 0x39a0a8c4a30ff2 0x2c0c43d82890296 0xc940198151097e) (w 0x1dc49d835b06ba 0x27d420484a30ff2 0x154c362868d01fa 0xfdc0e980d301ee)))) (q (q (q (w 0x3dc5d080fd13ea 0xdec6148afa81cf 0x12c073840d0f66 0x34c07b86c51276) (w 0x1b1449d83430aa6 0x1e4c07b855301a6 0x154c41f803681a7 0x34c0258075008e)) (q (w 0xa8a023c0d30d32 0x12e0ce88a10cd6 0x11e06982fd008d 0x39e17f80d38d36) (w 0xa5a07bcbd512c5 0x26d207ec66110c2 0x1fe428084bb069a 0x1f542258bed0d8a))) (q (q (w 0x258c3468271006e 0x39c023854301a6 0x140425b8a9681cf 0x46c08b88330ff2) (w 0x150c4b180f7006e 0x11c2a188fb008e 0x34c56980e701a6 0x11e07380470a86)) (q (w 0xa62069c75d0f21 0x29e2073c10101fe 0x2e3439d40f78c3a 0x3fe31687ad0ec6) (w 0x1e2c2ca88d91175 0x2baa07fc0ff0e8e 0xda08bc7ff0ed6 0x2ca0a5c4a70112))))))) (q (q (q (q (q (q (w 0x1bc16f84cd161e 0x964028827e82a3 0x63c0e54199857e 0x2cb4016418f82da) (w 0x4cc21381d39646 0x5c4b783f307e2 0x20e41b141dd85c2 0xd4018824b039a)) (q (w 0xd8c15081a483cf 0x7320f3c1e7039a 0xb20e6c1950496 0x109c10acb23177e) (w 0xee403483f307e2 0x46c096800d12de 0x5c57684bf0102 0x20f2040c5dd05c2))) (q (q (w 0xfcc036844515ea 0x20401b83bd03ba 0xb8400b85dd039a 0x9340f34081897e) (w 0x2fd41cd8b23005a 0xdc1dd8ac68237 0x736005816d10d2 0x2fd408d83b707e1)) (q (w 0x1b403480a1039a 0x20425f82e1002e 0x5b404289e88237 0x12fc0ee824b0afe) (w 0x79e1dd8036839b 0x12fc08d81dd039a 0x11c04d411b8112 0x1224239877c8137)))) (q (q (q (w 0x25bc02781cd8eea 0x20404d84bf05c2 0x1b9c08d83870bbe 0x2f6c3cd800c83bb) (w 0x694486802c8433 0xd410c800b0736 0x340b6818c8433 0x86401b81d30736)) (q (w 0x5c0ee80a10266 0x22c042808105c2 0x2c8c14341dd8112 0xdc1dd83ed08ce) (w 0x2f6c006816d031a 0x1a405082148433 0x4cc0e9421585c2 0x12fc170821512de))) (q (q (w 0x168c2ea878e842b 0x115410a841f070a 0x77410c83b707da 0x21425f82e1002e) (w 0x1a3a0eec0810112 0xd14486855f08d6 0xfb422180371072 0x5c331837d02b2)) (q (w 0x46c2ef809b097e 0xedc044808b0102 0x107c2208412842b 0x3ba123cba5070a) (w 0x692077c2e100d2 0xb40b8890d17ce 0x91c1f6839b1646 0x5c00583b7042a))))) (q (q (q (q (w 0x20408d85df0136 0x12fc077808b0dce 0x91e2ad84a2834b 0x184c0d28ba90431) (w 0x22404282e1002e 0x91a0d2c1dd097e 0x8661a280370776 0xb4006839b12ed)) (q (w 0x99418481e303d6 0xdc1ab83bb062a 0xedc10a8384848f 0xb4006839b080a) (w 0x8dc0e4890d02da 0x5c10c82470496 0x3bc067808b05c2 0x46c2ef809b097e))) (q (q (w 0x69404480850102 0x63401b408183ba 0x20425440ef82da 0x2bc03080ef13d2) (w 0x32c096801705c2 0xe1c0e6411b8102 0x17742ef809b07da 0x46c4d3844d0886)) (q (w 0xb84057806d009e 0x219208dc081002e 0x12aa0c6c11b0102 0x46c0c680ef13d2) (w 0x2bc0658061025a 0x5e04082e1002e 0x5a040c6630709 0x176c1394017897e)))) (q (q (q (w 0x14143ba40af8b3a 0x5a2077c77d0f0a 0x195455381fb0352 0x65c3f7411b8fc2) (w 0x6363078a9882d3 0x243ee8ab90951 0x10624c80710082 0xcc08e88531639)) (q (w 0x12cc43787dc834b 0x7365ff802c8353 0x19fa0eec1a51605 0x2c0a10ac79702aa) (w 0x8660d488530066 0x122411bc3950ed9 0x9c64f18796848f 0x149a14cc4c50835))) (q (q (w 0x88c4e38a7d0856 0x24c20a8c4cd02a2 0x17b2158c69d099e 0x174a17ec3f90c5e) (w 0x16424342ff9602 0xe4408e84a880b3 0x4741c843018516 0x247c3be431b8942)) (q (w 0x12dc418431d846e 0x124c2788384869f 0x32e25f80ca86a3 0x1ab21abc8030071) (w 0x9fc13d80e10402 0x2b5448c803686b3 0xd7634c835b923a 0x240c1afc9a70e01)))))) (q (q (q (q (q (w 0xdbe25983bf0bb2 0xda1bec42d0925 0x176c33d435586aa 0xe060d6860486ff) (w 0x296413d80e100bd 0x1e9202fc15f0002 0x1ec3d141438286 0x195422c89510212)) (q (w 0x158a03dc25b0ca6 0x80c127438b858e 0xefc0b58036875b 0x30a20b5c55b0aba) (w 0x18ec2ce89730dde 0xebe206855109f2 0xed61df8c031351 0xda21dec0e50e85))) (q (q (w 0x13fa1e4c3190676 0x10b424d40c18182 0xb5c5868c290c2e 0x173400d81ca87a7) (w 0x109444183850bf2 0x72e2ce82fb0056 0xe74016801b10d5 0x17dc2e743d5885a)) (q (w 0x73c00d83b90bf2 0xf540e5802d049a 0x19c2ce82d7001a 0xa14133806f00da) (w 0x47c25141cb87a6 0x123c293813106c6 0xdb408880f08263 0x124c257869e81e3)))) (q (q (q (w 0x286408983628223 0x3c40888347129a 0x20420580370262 0x6542e4800d0e06) (w 0xb400d824d121a 0xb5c1e9806f00da 0x176c2ee826904ce 0x220a037c6131646)) (q (w 0x17242e281c90496 0x32078c61305ae 0xa1400d80f10102 0x1094217849b00da) (w 0x9a4133806f0056 0x6c486406f8bba 0x25fc1e985c700da 0x10b41d186130c2e))) (q (q (w 0x184a037c06f0bba 0x732037c06f0396 0x3c616b89a31646 0x184a088cb471251) (w 0x27c2037c06f0f96 0x4c62ce80370472 0x19920e4c11f1229 0x72441c41cb850a)) (q (w 0xda0e4cb5b0bae 0x7360ca81bd0862 0xa240068b5b0101 0x175a11cc2d70e26) (w 0x8e20ddc5cf0376 0x5c56782d703e2 0xe0c0e9842500de 0x16740e541f185ae))))) (q (q (q (q (w 0xa1c0408bd88397 0x17dc2ce82d70396 0x7c40378017159e 0xdb425d869e8397) (w 0xdc0f6812d068e 0x6540de81bf039a 0x72c2e785d70bb6 0xa1a0cac59d05ae)) (q (w 0x3420581bd8102 0x18ec0dd85d70322 0x2b3c2ce82d7032a 0x7c4030806f002e) (w 0x99c58d406f878a 0x7c4030806f001a 0xf141c2406f85ae 0x18e41c08a5c832b))) (q (q (w 0xa2c1c841bb8b3a 0x72e5058036837f 0x736254831b0945 0x167c1e284a30a8e) (w 0x7c62cb89d483db 0x8e631b832d0d01 0xb210ac2150f11 0x3b6182820901da)) (q (w 0x46e49f86110235 0x28c2104c79d10cd 0xb2c414424b8692 0xcb631d89748637) (w 0xd1e352838d0f81 0xe062c685930311 0x66414180e513e5 0x16c15f8a590b5e)))) (q (q (q (w 0x215432f83bc81cb 0xafc30880e50912 0x153c01b40e580b6 0xdb4116824e8333) (w 0x15340cc428386ce 0xe161af84a28333 0xe362b3864d0ac9 0x162217fc2ff0b9d)) (q (w 0x21c21c8c13709a2 0x25ac12743b98332 0x80c181424f84d6 0x93e1358363049e) (w 0x3b21dec4bf0f3d 0x19ba076c42f0c9e 0x1bcc376802f0a76 0x320eac43b03aa))) (q (q (w 0x2d6c17f404d809a 0x1a32134c26304d2 0xf144c442ff8a92 0x9a6133826887a7) (w 0x24cc33443d58cc6 0x24019810c87bb 0xf8640f8074821b 0x11c1f0869d07b9)) (q (w 0x82c0bb43dd85c6 0x294a0bbc8b110f2 0x28a21f0c4c10112 0xf8e26682e785ce) (w 0x4342808bb100e1 0x4361718a2880e3 0x5de2ed82d302ed 0xf74169c4b30219)))))))) (q (q (q (q (q (q (q (w 0x198c480899a87d3 0x14b449b8b1c87df 0x6cc3c480470f2e 0xfa41ee80470f2e) (w 0x2dac1d0864687d3 0xfce5898493092e 0x7d4299847b12b1 0x1b0436186a1004a)) (q (w 0x288a012c7050e12 0x128449241f5823e 0xa8459d43f996b6 0x2d441a085d3037e) (w 0x9b413781c887fb 0x275c08f89b10faa 0x726260879f078e 0x26c2137c64907f1))) (q (q (w 0x9bc08f81c90cc6 0x13044eb879f078e 0x15f446a41c985aa 0xb7c2608a7d02a2) (w 0x216042899a82a3 0x9be439804f1495 0x1b2c4bf8a650bf9 0xb94266867687f3)) (q (w 0x100e0368bd28803 0x54600e815110bd 0x2cca202c0771555 0x1bbc0dd422d845a) (w 0x13442c041bb8b3a 0x26cc006440b826e 0x5543404411936e 0x8b41b344138f2e)))) (q (q (q (w 0x2634006422d86da 0x26ac251441b91d2 0x85613882148843 0x2321dccad10771) (w 0x12fc255408d88e6 0x23ac3b644278776 0x1c04a442d8e8a 0x1e00380ce812b)) (q (w 0x32004c009019d 0x11400640438086 0x186030800c808b 0x32031c0630019) (w 0x31400640918122 0x36033800c818b 0x22ca033cb6116c9 0x98c1c540cf8c72))) (q (q (w 0x92e135824a8717 0xbf20bac0c502e9 0x18e40dd42fd8b2a 0x10c65ed8c268377) (w 0x11c2025c26d0095 0x2d943dd41198232 0x4c60058130888f 0x1e1208dc0230235)) (q (w 0x12ec4eb444b88c6 0x113e08e8b40889b 0x2fd222cc61b0bdd 0xd1a233c59f0b42) (w 0x4a42d985b102be 0x6263758188868f 0x1202234c1990d21 0x9fa238c65b0cbe))))) (q (q (q (q (w 0xd3a246c25900aa 0x1172247c54b0112 0xdaa248c61102c6 0x274a166c137059a) (w 0x6a224dc15f08e2 0xefc5f2449d8122 0x13465ed8664899f 0x3226ac067015d)) (q (w 0x167c00644e79322 0xe9613183a50cca 0x206a0a8c19b02a1 0x1674208419b898a) (w 0xe1408680188823 0x12f417883bf0d3a 0x98c00d8176821b 0x9cc26a84d304da))) (q (q (w 0x1a744e241778bb6 0x9ce2d6848284db 0xbc615982531441 0x28ba1c2cac50545) (w 0x16da241c84b0c6a 0x131635b818d02ce 0x128a269c091094d 0x2226ac4af078e)) (q (w 0x1a278cc09022a 0x1ebc08ac4f1022a 0x6dc16183371052 0x13c60cc8692836f) (w 0xe2a279c3430715 0x98c4cb44f5968e 0x22404281be89ef 0x246a042c4a90946)))) (q (q (q (w 0x167c2eb44fd8a3e 0x14ae45180910542 0x128a2a1c0c90f5d 0x152c4f6454d8ed6) (w 0x58619b81608a9f 0x45a2a9c59f0121 0x23c208bc6970a92 0x15660f685578b3a)) (q (w 0x2c0c5e783a30931 0x2bac254854b0747 0xf1426845778972 0x11433245798b86) (w 0x170c1e280459576 0x2df428580411306 0x1e3a2bec4b9122e 0x170c022457f944a))) (q (q (w 0xde44e682190052 0x245c5be850b0afa 0x86625c8438808b 0x245c10c86d70089) (w 0x15dc58184fc808b 0x2bac254854b0dae 0x1a7428584b9008a 0xe40748766808b)) (q (w 0x141c22b85648433 0x27745b744398a5e 0x131c045854f13b2 0xf14117808088af) (w 0x19945ed8269081e 0x167426840818b3a 0xdc5d185fa845f 0x144c12584ff13de)))))) (q (q (q (q (q (w 0x92e48489b3177a 0x92a134c1550f11 0x2b7a125c26b131a 0x532125c24b0a36) (w 0x186c3c7414d874a 0x131e2ec83a58f12 0x12cc5f082250ea9 0x21fc3ba84d18e8a)) (q (w 0x131c0e1876d17ee 0x1e3c1d28ba10bb6 0x13f616d88c0898f 0x3227fc61d0f1d) (w 0x1e5a2bbc59f0b42 0x15f626384ff1016 0x43417182db08a5 0xe942be82e5098e))) (q (q (w 0x245c34c879688a7 0x114e27f84c708a6 0xda263c00d0511 0x13fe181834b0692) (w 0xe8a2bec69d0071 0x12cc58e84a9023a 0x8ae11583628747 0x1e122c4c5e511a5)) (q (w 0x176403a8595842a 0x126227ecc2309fa 0x38404f406380c6 0x151427d409f81ba) (w 0x1322cbc5150192 0x3e407a80c1081e 0x7f44fc80128183 0x59415e86ad1216)))) (q (q (q (w 0x1bcc11086a881eb 0x8862c786bf0d76 0x76a245c48b12b5 0x164c13041db88b6) (w 0x164e1318b8884c3 0x2d2217bc31105ed 0x19e2ee819700ce 0x116e22d852f0ac9)) (q (w 0x322d7c0c90f99 0x13244a045b7931a 0x121428889f28b83 0x9c29445c38e9a) (w 0xdcc1ba45298056 0x5de2ce817686e7 0x20020fac28b03e9 0xa2e2a484af0a9a))) (q (q (w 0x3e607c84450b09 0xdd634d8ad50199 0x153634d863905fd 0x152434d842306e9) (w 0x108e3a785d086eb 0x2042267c4b7099d 0x148441745858bbe 0xb5c36645cb805a)) (q (w 0x174e10d82448b9b 0x17562ce8b410bad 0x175c251844f0951 0x1262227c59d078a) (w 0x24c5a045ed873a 0x17de13187ca8be3 0x2ada2fdc39d0925 0xb843a0460584c6))))) (q (q (q (q (w 0x185e25d8ac885c3 0x4ba313c25d151d 0x6bc086412f8a96 0x12fc042410d8bb2) (w 0x154a042c5dd077e 0xb2c0b482091142 0x13520d7c3bf0bba 0x119c0ef42098a8e)) (q (w 0x154e00b874489ab 0x18be143898702e5 0x11ac01b8b2314e5 0x160c09783910a8e) (w 0xa0a097c13705b2 0x1b42f643918a52 0x1d7a265cbdb0996 0x154e2a982b7856e))) (q (q (w 0x16022c1c8a506cd 0xd8a2f6c46b0a2e 0x18d6192867d12ae 0xbcc17c80d9017d) (w 0xbce0e18660817f 0x34a114c2290759 0x5ec4ce8c1301fe 0x1dc044829b0abe)) (q (w 0x24f41db852d0952 0x944132826717b6 0x1caa069c4bf0cc6 0x23743b340ff862a) (w 0x1caa133c0470f2e 0xb64133831504ca 0x11c333869f0ebe 0x20d2133c9db0a5a)))) (q (q (q (w 0x128a1d6c047077e 0x3fc01b4637897e 0x24f431b83bb075a 0xb64333869f04ce) (w 0x3fe0968047097e 0x8cc4a181e50a25 0xedc1dd80370672 0xa221d6c265062a)) (q (w 0x12fc49e84ab0142 0x190605384a88c7f 0x249c17c81f90bd5 0xfc01e86f30cc2) (w 0x288421f86e3005e 0x237419587a51412 0x1cea01ec25b0f5a 0x1b8a01fc7630b7e))) (q (q (w 0x288421f80018002 0x1eb446e832b007a 0xfe3b0803f04b6 0x12ac5e488f70d11) (w 0xefc01f40298052 0xa0c18a80290756 0x25c015869f04ce 0x1d7c2a9801705b2)) (q (w 0x3fc3338047097e 0xfc2d783ac8053 0xeac1df83b717b6 0x1d7c2a98017012e) (w 0x2ca401640ff808e 0x3fc13384a28507 0xa625f80291646 0x199c3cb869f0b05))))))) (q (q (q (q (q (q (w 0x3ec5d385e284cf 0x924593802d00d2 0xd141b383630d0e 0x199c29682671356) (w 0x5c251852305b2 0x3ee01486e7097e 0xd8c1b683450d3d 0x1a401b802d0492)) (q (w 0xf7c05880b30112 0xb6433380fb0776 0x28425440b1897e 0x234431f40fb851e) (w 0x3ec105836484cf 0x157c34183bb064a 0x1e5c34f82670a5a 0x12fc00b82d90cce))) (q (q (w 0x2eb21b6c12d0052 0xe1c3d0829b04b6 0x29c41f687af02f6 0x1dc0538115047a) (w 0x12a4102821102de 0xb6409984bf01f6 0x1a1c23788d10492 0x26ac124834506ca)) (q (w 0x5c16c86670ab6 0xdb41338133005a 0x199c0588133005a 0x1d7c2a9801705b2) (w 0x285434a40b18052 0xfd405383630492 0xdc1a283a708de 0x9d40ac84a70776)))) (q (q (q (w 0x1b9c00b82d90946 0x2abc0b940fb897e 0xa3c25083eb02b3 0x11bc0168069015a) (w 0x5c16c83630492 0xd142ad84bf0dce 0x29c1af42119356 0x132053c4bf0952)) (q (w 0x1365ed828f02de 0x34402680ab1559 0xedc2508bdb03c2 0x4cc016846f014e) (w 0x156c4d5855d0422 0x12fc37382d901f6 0x4b408f8a4c809b 0x2932053c2d90abe))) (q (q (w 0x129c04480370672 0x199c16c8097007e 0x29c40b7828e8157 0x4cc01684a70142) (w 0xedc1dd80a70156 0xb6433383ab077e 0x12fc3af8553002e 0x28601480b1009a)) (q (w 0xc245e540a78c6e 0x81408a836301a6 0x154c00b80270416 0xb6414780290ebe) (w 0x28c1f5828f02b2 0x2242af89a70886 0x1b9c25f801705b2 0x28401480b1009a))))) (q (q (q (q (w 0x28425f84a9014e 0x157c32089a68157 0x28405380ab025a 0xa425f80b1009a) (w 0x28616c8986809b 0x29e09680890159 0xac00b80a102e5 0x107c0de40a1809a)) (q (w 0xa1a055c39b07da 0x28c05580ad97b6 0xa3c02684bf0952 0x2b2026c2d90142) (w 0xb64050804d076e 0x1dd423988ec809b 0x1f12050c7890efa 0x1e5c52e8639035a))) (q (q (w 0xbcc130858b007a 0x1df43ba84730cc2 0x96c05083bf04b6 0xc8418f80970ece) (w 0x154c014804d062a 0x1e5a014c6e70ebe 0x1fa43b3878913be 0x4dc3af846b009b)) (q (w 0x4dc02640a18052 0x4ba026c75f0052 0x2ae25f856f0aea 0x5c16c8391025d) (w 0x2b609b84bf0dce 0x1d9c01f89530f49 0x2ac056869b0f2e 0x25c0508b23009a)))) (q (q (q (w 0x12fc3af8553002e 0x7a4351403f8052 0x151c0d98683006e 0xc0a026c52d0a96) (w 0x185419282830e2a 0xc5416c81b30d06 0x9a434040a184ca 0x115405086350157)) (q (w 0x5c3cb804d0816 0x2b434d8265026e 0xa416c803f062a 0x160402687968143) (w 0x4dc25f80a108d6 0xc54056869b04ca 0x18ba026c029007e 0xc54132804d0a52))) (q (q (w 0xb643738017007e 0xfc42928758807f 0xa2414380a3045a 0x24f459180ff094a) (w 0xfc29f809b0bda 0x12fc37380170cce 0xfe16c8029026e 0x8aa026c3bf0c6d)) (q (w 0x18642eb899f1656 0x4dc14484670cfe 0x12a416c80170052 0x26e01f84bf077e) (w 0x19fc30c89490bad 0x1dc04d866304a2 0x151c01b87970952 0x1d7c2a9804d0a5a)))))) (q (q (q (q (q (w 0x12fc01f83bf091e 0x218c3b3404d8052 0x26c33184d48137 0xc541df87970952) (w 0x1d7c2a98017009a 0x13625f803f05b2 0x152434d8b2f0d19 0xa401f848f009a)) (q (w 0xfe31188bc8053 0x19cc33a84bd0bc9 0x28635586de8137 0x13ac17685090d75) (w 0x1a1415240a389de 0x2f74060802c815b 0x3241828207080e 0xcc2aa80f28163))) (q (q (w 0x112405889548183 0x3043e4811f023a 0x233c19d82068163 0x2c606487c90162) (w 0x2bfc58981e3038d 0x2c4064840f12aa 0x29424c40c18676 0x19b434f40a58152)) (q (w 0xf241b180a500e2 0x2c400585970242 0xcc2808911062e 0x233c10180c1008e) (w 0x155427d851b038e 0x2e19d85430192 0x31c005810f0959 0x2e06480c10aaa)))) (q (q (q (w 0x1c64ed80c71639 0x250c151823112f9 0xcdc18a82c30b26 0x5b42e640a584ca) (w 0xb2c5a3885a8153 0x114c3ab40b1806a 0x1e12060c6190c16 0x47443d40c7895e)) (q (w 0x34e0bd860481a3 0x1e1a079c35306a9 0x1e8a07dc4a70b32 0x167c2fc40ff8d9e) (w 0x47e0068496821f 0x6a2090c2dd1659 0x1c3c363412f834a 0x7740d441598e46))) (q (q (w 0x1b1c374818682db 0x6961328a1682df 0x5b653a816d1235 0x4600886b50d8d) (w 0x1cd20d4c6290f45 0x941b841b3803a 0x10d42f786330caa 0x182422c40258c36)) (q (w 0x18e2d28062837b 0xa9a0e3c2ed0cc1 0x22a2041c2d10106 0x15540df41dd857a) (w 0x24b20f0c903077e 0xb6410742038782 0xdec0d680c0840b 0x140c440c19512))))) (q (q (q (q (w 0x62602a87b8800b 0x22020d6c0eb0229 0x83e0748207852a 0x11c077831d0ee9) (w 0xaec0d84117822e 0x6c63a287551776 0x8463c4882109a1 0x45a106c20d06cd)) (q (w 0x45e1ae878f0422 0x248440b88ef122d 0x16e434c835d1742 0x10c208bc76d022e) (w 0x68a04ac095179e 0xb3c04d4147828e 0x45c2ec85df0d32 0x1d7c5c7878e8137))) (q (q (w 0x1e242ef87450136 0x26e08b835d0bb2 0x2a820a7c231029d 0x26e08b84bd0136) (w 0x22e208bc4cf00e9 0x1e14108c0ef04e2 0x26c03a82108457 0x171c22742118f0a)) (q (w 0x9fc027849912fe 0x23242c581c311e2 0x1334368857d0ece 0xabc5dd84010136) (w 0x5443aa82530e8a 0xfc3c441518ebe 0x26c3cb875f02a2 0xa7c056403f8e8a)))) (q (q (q (w 0x27ac13887251246 0x2e54111826300da 0x26c3cb82691486 0x20743c289c905aa) (w 0xfe01f81c9007e 0x225a056c5210929 0x1dfc38f875b0c0e 0xf8442283ab0946)) (q (w 0x198c13484cd07d2 0x17d404d87890f0a 0xfc1eb876d07c6 0x26c2fa8785042a) (w 0x8520a8c03f07c6 0xc1c03141c98136 0x7241f4898d0cca 0xf8c0a885f50f0a))) (q (q (w 0x133401f83d707b6 0x146c49b83a2807f 0x1e2401f879702da 0x3c2031c09b0796) (w 0x29d4020851b04c6 0x2c43bf40418966 0x273445583830272 0x1274032812f073e)) (q (w 0xfa440989b30082 0x158425980630b12 0x1e12020c3cb007e 0x1061e58041008a) (w 0xe1c14c84e70fe9 0x1db415887e7073a 0x1940cd40638082 0x18e3f380630c26))))))))) (q (q (q (q (q (q (q (q (w 0x1c4105833f06c5 0x146c089831f1716 0x124c02488f71626 0x1efc03288c7014a) (w 0x184c26482c910a2 0x1e2401f878f02fe 0x18c04d80410eda 0x18e45d875e8093)) (q (w 0x1634134804917d2 0x1263a2809b0f12 0xc5c0a9808f0345 0xfcc1678161066e) (w 0x1d7c135824b1212 0x1d140248bb5117a 0x1db4264878904d2 0x13242c2809b0082))) (q (q (w 0x1652020c0410eda 0x10417185c1008a 0x1042ca40498136 0x22f43af40418136) (w 0x1e241348041103a 0x10604d80490e8a 0x9c402788e11235 0x1db4022878504fe)) (q (w 0x9b41b740498136 0x1cdc15a804880cb 0x94c5dd8745007e 0xeac44440498eaa) (w 0x146c581891a80e3 0x2c03883a30952 0x1db42598bb30092 0x1d7c04d8797008a)))) (q (q (q (w 0x252005c745007e 0x15e425184a9023a 0x12cc00582db1032 0x10401f801900ca) (w 0x2d1c31d89ac8017 0x6c2024c33f0a56 0x1d140078c1302f6 0x113c1e140718b3e)) (q (w 0xdc2af819f06a2 0x12c048859f00e2 0x128c254811d0092 0x64032876d008a) (w 0x206425987f30e6e 0x104005814d059e 0x308201fc09b007e 0xfc1e28b510b92))) (q (q (w 0x10400582cf1032 0xf42005c04105a6 0x1f943aa89fb0896 0x1dd411b8745001e) (w 0x84201fc76d0016 0x2c51486750d3a 0x1db401f804185c6 0x19da01fc75f0e6e)) (q (w 0x69c3fa82df0bca 0x2c3ba803f046e 0x1140208744808b 0x27ec3aa40418eda) (w 0x2c3b684d90456 0x142c4ca40458136 0x1d54022877d0102 0xfc005809b0f2e))))) (q (q (q (q (w 0x19e2022c1a70082 0x1d9c13b857d06fe 0xfc04d879705ca 0x12602281a70082) (w 0x1db4005826f0ee9 0x8ac17281a7003a 0xabc04d876d0016 0x3a43af803f008a)) (q (w 0x1d12022c00b0092 0xfc020804505ce 0x12e40058210807f 0xfa020c03f0eda) (w 0x30450240458972 0x1eb430c8af70322 0x1d9c3af8667041e 0x167404d879701d2))) (q (q (w 0xdc4ed800b07ba 0x1041ee83af0372 0x114115800b008a 0x1063b6800b0136) (w 0x1df4022c0ef11cd 0x1263b6800b0eea 0x12403a80811329 0x1f943aa809b0f2e)) (q (w 0x1d7c02087450e6e 0xfc25c800b0eea 0x20201fc03f0982 0x26c3cb8995015e) (w 0xfc131800b00ea 0x7d452b404193fa 0x6e41038131023a 0x176c057859d02ee)))) (q (q (q (w 0x1d41ee8411032e 0x10410c404981d2 0x2c04d803f0092 0x10436b803e8083) (w 0x11602287748083 0x10401f86d70455 0xfe3b6800b0136 0xfa020c0c50609)) (q (w 0x23b43c4404984da 0x1b5c3af82530092 0x1df423984fd0eaa 0x1dd404d803f022e) (w 0x1d410a40498016 0x26c0248785021a 0x2f2005c03f0016 0x41a01dc03b01ae))) (q (q (w 0x1840ef403f87fe 0x1be2024c5a10b3e 0x14cc122804b805e 0x141c32c8565043a) (w 0x10e4319860f08c2 0x94c45a40658046 0xc5419b824e80e3 0x9203ac137058e)) (q (w 0x9621a82fd07f6 0x332040c5770cc9 0xbfa047c6430c8a 0x1982047c08f0d36) (w 0x2561c785ad0c4e 0xc0a04dc13b02dd 0x41435c40a5835a 0x97414b40af8caa)))))) (q (q (q (q (q (w 0x28b436340b1954e 0x306411811e817b 0x1b4598831f0241 0x3a61298a08819b) (w 0x1e9450e80790f4d 0x43611d8bc4820b 0xc2a025c04b0ba5 0x44e13584ff035a)) (q (w 0x12b208bc5fb023d 0x5ec527411f8126 0x4c65aa84a2825f 0x26aa09dc0eb000d) (w 0x5364f08a4103d2 0x1aca0a8c3311075 0x122c1e880e50a1e 0x2a6c0b2816702be))) (q (q (w 0xe542c684630fc6 0x59613587ca81cb 0x2d940498b410e71 0xcb45a38a9114ae) (w 0x2fa0b6c59d032e 0x26f42b5417794b6 0xcf44a6417f934a 0x22c2ad84268323)) (q (w 0xf2079c38b01e6 0x6416825b0002 0x5d40488b3b0555 0x24243e585a10b3e) (w 0xc20b403d84d6 0x2aca001c1870282 0x1e0404841758b4a 0xdf20c3c26b131a)))) (q (q (q (w 0x11142c0419b885e 0x198c02441ad88a2 0x128c06884a88093 0x28c28384ea8363) (w 0x6e614285b68147 0x24f41db80d10fd5 0x11c3be40d197b6 0x77e05b80a28393)) (q (w 0x1020fac20d06d5 0x4ec18540418f92 0x3bc3d5413b8606 0x3be023877d0eea) (w 0x45209dcb730275 0x4560da81ef004e 0x10c5d08bab0269 0x54c0da81a30b3e))) (q (q (w 0xd341558a1b0cca 0x292021c31b04d6 0x4ea052c1b5022a 0xd3402180a502ae) (w 0x4d2021c26b008e 0x6dc1358aa31742 0x8c40f28b571226 0xd3413580470226)) (q (w 0x22052c043006a 0xc0c185889901d6 0xaac0358231033e 0x11c0218031014a) (w 0x2232018c34d04d6 0x10e3c78775046e 0x11e3c481a10ebd 0x13b2035c7a71085))))) (q (q (q (q (w 0xcfc1ab40a587fe 0x2c2f340eb93ba 0x45600585e08227 0x1e4a09dc00b09ad) (w 0x2c34f41538016 0xb0c16580388017 0x14043be41578546 0x1ce408684ac8343)) (q (w 0xaa43318b65078a 0x1df2086c19710ce 0x22c08641a389f2 0x167417d410d85a2) (w 0x6de16b81d2836b 0x13da0c7c2c5031d 0x168c10141d38586 0x7be19f887683cb))) (q (q (w 0x172a041cb650105 0x10b40a942038986 0x7860f086c8840f 0x342022c4d90089) (w 0x136411540d18996 0x3a615980e88417 0x1df2106c4070ef9 0x15443be420f881e)) (q (w 0x856206877c8423 0x1df210cc5150ef9 0x14643be421d8a2e 0x8ae29f877c8447) (w 0x1df2116c5410ef9 0x15543be42318a8a 0x326064877c8477 0x1df2061c0c30ef9)))) (q (q (q (w 0x146c3be423d8a3a 0x926204877c848b 0x1df2125c5130ef9 0x1364004424f89f6) (w 0x1e26c80068013 0x149a128c4d90abd 0x12c4068425d89b2 0x91e239824681a3)) (q (w 0x17a133c65d04e5 0x7c08d405f84ae 0x95e5b8844c8237 0x12dc5b88749006d) (w 0x16840ce838484db 0x9be15f8736833b 0x118c42c84db0ad9 0x1a940c086ae84e3))) (q (q (w 0x9ce1d8870d0e22 0x23c2103c2070e6d 0x84401b42758b42 0x1c03042778476) (w 0x3240d040078012 0x324118824e80c3 0x874111802c8343 0x6562cf81948447)) (q (w 0xa0e5fd8ae10549 0xa163af80310ecd 0x240a143c2bd0e89 0x110c23742898a5a) (w 0x240c00c83ed0852 0x12c406a89c7077e 0xa5610681a281ab 0x86c025429984ee))))))) (q (q (q (q (q (q (w 0x14d433e865703fe 0x18ac0bf404b8a6e 0x196432b86110c1e 0x37c0808363047e) (w 0x12c45c88590246 0x1802025c32508c6 0x16042368441035a 0x40611681a281bf)) (q (w 0x30c1274123842a 0x8542fe40c3805a 0x9341098aee82ff 0x22604480ca835b) (w 0x54c3af82b30ea9 0x52e5b8814a8197 0x5fe2ce863b02fd 0x2a4c4b081a90cfd))) (q (q (w 0xdc18c80408353 0x854107820d14ce 0x281c2ce81750bfa 0x19fc21b86808083) (w 0x12ec0a541759526 0x12ec503814a83ff 0x22609680888297 0x1b1c14e86d500f9)) (q (w 0x324415420d8f4e 0x5fc5038a67006e 0x168c2634213862a 0x1e1210dc6630b4a) (w 0xc04251423f93a2 0xa7610a81a28537 0x5aa087c39d021d 0x5ae48189a90c8a)))) (q (q (q (w 0x1fda14fc5330f45 0xa32151c58d0c4a 0x402152c98d09ce 0x1b840d141018492) (w 0x24459c41a38456 0xf42cf83490696 0xd4128403d9212 0xf1413a8a70806b)) (q (w 0xf2124c4a3094e 0x9ea01ec9090b42 0x83c087427581c2 0x24400c898a821f) (w 0x24c451888504a2 0x240c1df87791696 0x183c44940198fe2 0x1ae139806a84a3))) (q (q (w 0x92093c509024d 0xbdc35d402582be 0x95417680b70de2 0x166286805884e7) (w 0x3f41c081a70225 0x1dba07ec2970cc2 0x8c401b429788e6 0x117c20e86588463)) (q (w 0xaae5b8872c8553 0x1f040c683971535 0x19a157c7a30d86 0x253c15540678b3a) (w 0xd3a155c59d077e 0x2572158c2ab0be2 0x18f45b842b3877e 0x2952155c2ab0562))))) (q (q (q (q (w 0x1ada158c4730a1a 0x12b215ac88f1302 0x2af4045817b181a 0xa4e23b82928577) (w 0x1eaa15ec1630b65 0xaf2163c4870076 0x2dda15ec58f0c1a 0x9644f9848904f2)) (q (w 0x163c24d89a10cc2 0xb1a12cc2b51302 0x28e4313427988e6 0x28413c42b58cbe) (w 0x11cc242838f13a6 0xec05240a18e9a 0x96c15a86dd0e2e 0xe3c24382970cc2))) (q (q (w 0xa7a01dc473090a 0x17c05140a58a5e 0x136c27084df0832 0xad61588258853f) (w 0x10120c1c18303b1 0x1f403841d982f6 0x159a038c6d30f46 0x1c403ec53301ce)) (q (w 0x240c07d40718d4a 0x289a07dc209095e 0xb1e0c58a210656 0x4a426280950919) (w 0x19843d186c30d8e 0x7dc17781d48593 0x1f5c4e5813d043e 0x223407b878d113e)))) (q (q (q (w 0x27e2167c61d11ca 0x15624484c500aa 0x782168c1290b61 0x6c20f0c5dd0b3a) (w 0x16742ab8665078a 0xb4e2ee885c8363 0xa7412780c9006d 0xcac0bb40c984ee)) (q (w 0x277c55f87a504b6 0x11cc28284e882ef 0x6a436d8278853b 0xb220d4c50512c2) (w 0x14e414b82b108e6 0x9e617882531526 0x9620d4c5310351 0x57417542c98172))) (q (q (w 0x83216ac751114e 0x8e43308a3d08ea 0x1dca106c25b0b1a 0x12fc1d5884707b2) (w 0xb6e04589d7095a 0xef404489dd03cd 0x276416d40898116 0x22c4ee894704ee)) (q (w 0xb6e1928a4683cf 0x5ba16ecb470505 0x259c35c416f88fa 0x94c44b8659044e) (w 0x118c1cc42df88c6 0x1a8435d8705024e 0x1944e5847b05da 0xa7c03840658b36)))))) (q (q (q (q (q (w 0x94c2cd89cb08f6 0x226c0af89810b1e 0x2ca038c1db0c12 0x2ce16c813300d2) (w 0x1f04028816704fd 0x144402a40518252 0x16c202ac6611372 0x2be2c6811b015e)) (q (w 0xf208dc51104b1 0xb243b382470456 0x1e3c39b82bf00b6 0x16e115872c807b) (w 0x6220b3c20f0329 0xe244f2841d0402 0x292c45b87e30ea2 0x7220cac7451776))) (q (q (w 0x270c3994201856a 0x22c4ee825684b3 0x1e1408d878e84af 0x25ec3af411b8cbe) (w 0x7f40c4427f8ece 0x16444dc89f90026 0x22fc238848d00ba 0x126c0ee827b0902)) (q (w 0x4e3c287451776 0x16c15582b50f1d 0x198413384c48313 0x94c46e80a10d86) (w 0x9e440280e905e2 0xa5c23987970ebe 0x16c0c480a18562 0x17407a40e98eaa)))) (q (q (q (w 0x279409581dd091a 0x19843a28bbb0cf6 0x1d7c39b8253010a 0x9ba02ec3cb0f2e) (w 0x65c2d0859f0106 0x3a4065828702d2 0x5b40ca40838eaa 0x126c021876d046e)) (q (w 0x83c030828081d3 0x8ac33287670f92 0x167412980a1058e 0x158402187970ebe) (w 0x186041875501d2 0xa1c0b6810d0079 0x20c3aa80610196 0xa4c05c8334807b))) (q (q (w 0x2a7c085843d055e 0x85c33f858d127e 0x1e5c3c4892b0d02 0x22439b406184d2) (w 0x20e0658287057e 0xa1c15f82570e6d 0xf43aa80610196 0x226100878e807b)) (q (w 0x222050c08f0079 0x22601e875506ea 0x13c419180f90c95 0x22441b3824d0332) (w 0x244c12c8137059a 0xafc1dc80310686 0x22415680cb050e 0x11cc34d87550142))))) (q (q (q (q (w 0xf63ba803d0392 0x4c5d981650235 0x1e5c07483cb035e 0x172009c03d0eaa) (w 0x154330823700a2 0x1e8c17589b90a22 0x1d7c12989611526 0x1e143cb8a0f0026)) (q (w 0x4e01e87550936 0xc3c36e8717007d 0xe3c48589e50d52 0x1d3424285c30f6a) (w 0xac415a829708b6 0x126c239850513a2 0xfc0e48012807f 0x4e01e87850eaa))) (q (q (w 0xa1c15f810d0e6d 0x1dd43aa80130196 0xfc0e480608027 0x3943b680830f0a) (w 0x1d5400987850f12 0x4e0a98775007a 0x1afc37f807f0625 0x2c405e403d81c2)) (q (w 0xfe1958abf105a 0xd6412982ab0ebd 0x1b6408340518c1e 0xc4c01e86fb082a) (w 0x1254281852103e6 0xe1c0ee804f01c2 0x22dc4f3865b0cba 0x4c2618051026a)))) (q (q (q (w 0x8943c78bbb0cf6 0x227a01ec7550e8a 0x16ac0e340558512 0x21b402b805114b2) (w 0x15643b34051831a 0x1b1c3618051007e 0x1d7c1298a9305e2 0x16e4042873702d2)) (q (w 0x17740d384c30eaa 0x1e3c2ce8805007a 0x108a01ec01300aa 0xfe2ce854f1682) (w 0x251406281e90eed 0x233418683050606 0x299c3e4803f0ebe 0x31c10481ed039a))) (q (q (w 0x8943c7859d0ac2 0x44c3a28bbb1766 0xfe01e87550026 0x3dc44f84e3059d) (w 0x50c34140518f1e 0x7ac5b940578656 0x2dc401b84a715e2 0x1760f681b50f92)) (q (w 0x2dc407d81e30159 0x1674503814b0bfe 0x6b401640618412 0x6c40cd82490ae2) (w 0x16741fc80610706 0x128a030c16d0026 0x18431e85c516e2 0x1d7c02b876700ba)))))))) (q (q (q (q (q (q (q (w 0x4c063820902da 0xf4028803f0ac2 0x47401a81ca807b 0xd648187f10032) (w 0x1424081815911c5 0x1db445c844b10b2 0x1d145d98615006a 0x16743c285310b72)) (q (w 0x5b416f875e806b 0x141c08186c3031a 0x1db445c88590a12 0x1e3c01a81a705a6) (w 0x14c430c8bf70c56 0x4c3c28947100a 0x1db201ac03d0eaa 0x3fa01ec03500b6))) (q (q (w 0x87c21d866f0216 0x15fc07b889f0f1a 0x68a01fc78f16ea 0xf2c10c8561018e) (w 0xf601a8013007a 0xfc009810f0aad 0x222202bcbb3006a 0x1db43a2820712da)) (q (w 0x1f041ac824280bb 0x233440687a301c2 0x290c3af82531442 0xa6c1d583930482) (w 0x44c225805d096a 0x2eec5d980570eda 0x4c3aa80390e8a 0x283c01a803f0b3a)))) (q (q (q (w 0x15ea01cc03d0f0a 0x181c30880410ba6 0x7c01182de8083 0x1d9c02086590ba6) (w 0x1bac37c86df02ee 0x2a4c510802f0d7a 0x283c0b6875f04a6 0x7843b6844b034e)) (q (w 0xfc01e87850072 0x1e5c00980350eaa 0x270c12982848047 0x26ac0c840358cc2) (w 0x15244814039940e 0x8942a6878e807b 0x2e82020c7550e8a 0x287c0ff40578a9a))) (q (q (w 0x21b417a8737064a 0x15240e480b70622 0x2aac45a800480c3 0x1843b380310ebe) (w 0x1dc3b682510d76 0xbb41048801007a 0xd432f847b08f2 0x1e3c2d9898102be)) (q (w 0x69c0e485b90386 0x4c02080570a9a 0x44a002c0230eaa 0x1a2c0a785d10566) (w 0x18e42ce86070bfe 0x1d543a282250f1e 0x1fc40ec82b28083 0x44c588805c80af))))) (q (q (q (q (w 0x13c345875f00ae 0x22dc32e838703ba 0x167431c8041026a 0x1d145dd82250f1e) (w 0x1401187550026 0x434038875e8083 0x57c32f80650e6e 0x2dd42d980351302)) (q (w 0x7245d081c30f1e 0x42417c4035834e 0x77c05b843d0f82 0x20341ac83cd01c2) (w 0x16442d58a690b52 0x15e12989d30cc2 0x2640bd8af3079d 0x57c52c805f028a))) (q (q (w 0x9cc01c876680bb 0x196c23c827100ba 0x1d7c225825300ae 0x7441da868b0eda) (w 0x184406785ff07ee 0x72423f86070c1e 0x18e42ce85e90f0a 0x5ec4d588868073)) (q (w 0x15e2ce8a5d1806 0xb7c4a6850914c1 0xeac1e3839315d2 0x1db43af825300ae) (w 0x167401c83b50d16 0x1e1402081a7006a 0x724009847f000a 0x2032002c0230eaa)))) (q (q (q (w 0x24e2011c25304ea 0x1e243cb84af04d2 0xe60028013006b 0x4c020c69b0515) (w 0xca43d040398072 0x186431681e5070e 0x5ec049892b006e 0x2ac456b81611052)) (q (w 0x94c3af82cb066e 0x16344e186610ece 0xc44a405d8f12 0x1c6c3c7862d11be) (w 0x120c36386e90d5e 0xcac0b740038f12 0x2e543b381a700ba 0x1af44a385bd0d02))) (q (q (w 0x1d540aa867f0a6e 0x2a7c3c2801308fe 0x143cb858d0906 0x222c1bb405d8072) (w 0xcd412988bb0cc2 0x1bd4388805d05d2 0x85c29b86c30d5e 0x1e140aa867f0d02)) (q (w 0x2a7c2c684830eaa 0x1e2401c8797000a 0x4bc495405d800a 0x9ac0a686190f86) (w 0xd840c3882880c3 0x60a030c35b00c2 0x1afc17686f302be 0x196129858d0d76)))))) (q (q (q (q (q (w 0x27fc1a386f70cb1 0x194230860f00e3 0x94c0c2866108f6 0x7242f480610ebe) (w 0x1963b3893f0b1a 0x28ec4ff80af0b79 0x1fe2c68ba1074a 0xa8c13881250f45)) (q (w 0x60402f85b50732 0x1f04139870702be 0x1634330893f0d76 0x1c2041c25503e2) (w 0x20c230860f1476 0x19412a866108f6 0x72423f807f0bd2 0x28a032c93f0b1a))) (q (q (w 0x35c038c5691376 0x1fe284802101b6 0x9f406c80dd00e1 0x1a9438b80a500fe) (w 0x7c40af847b05da 0x94c0c280230cc2 0x16342f480610ebe 0x7242848021127e)) (q (w 0x16cc44b80248047 0xe945ba878f1476 0x9649f858d1742 0x19840f8805f04e5) (w 0x8c3b3825510da 0x24fc2c680650042 0x11fc0e480250bd2 0x1402e87550026)))) (q (q (q (w 0x143c480390f0a 0xc6c0f78ae08043 0xcdc465402384d6 0x32c22b8286804b) (w 0x1e1413481e68073 0x15cc009405d8f2e 0x195a02ec05d0686 0x17e3e086b902ea)) (q (w 0x17602e80cb0041 0x1743aa82870041 0x8c4d58b3680bb 0xb2c56b80310686) (w 0x1cdc15f80208047 0x17602e875500c3 0x1960d08123006d 0x1743aa80390041))) (q (q (w 0x4e3aa80610026 0x2ed2010c0cb0009 0x1a2c009810d1486 0xafc00240398026) (w 0x1d5400980390e6e 0xe61138a12800b 0x1600980050041 0x30a009c32f14a1)) (q (w 0x861158223052a 0x54a02ec3431521 0x345d54005800a 0x1413189b3131a) (w 0x1861228298801b 0x7bc0308269128d 0x143cb826301e2 0x257c14881a70006))))) (q (q (q (q (w 0x55a001c7970ece 0x24ac340817b064a 0x18b2038c00504c6 0x1e5c3c48071001a) (w 0x1e142c68a9f0006 0xe3c487670f2e 0x2cf411e8245036d 0x16d2006c00500da)) (q (w 0x1b7c1b980bf0dca 0x1af400081050de6 0x257c55f87a5005e 0x201c340882d1492) (w 0x2f1c2c6825b02a2 0x1d9c3cb87850ebe 0xe00180018f12 0xa030c061007d))) (q (q (w 0xb6c3404003806a 0x1e243cb82691256 0x288429e4035800a 0x96c46e8a09105a) (w 0x96c33084730656 0x1dd43af858d0ac2 0x1e243b387970002 0x6ca000c0350006)) (q (w 0xe002808704ae 0x1201ac7ed0ee9 0x1dec0a3407181e6 0xd0c3028bab0806) (w 0x1b416c80170052 0x1f0c394407f800a 0x1b2c2158b751506 0x12d44e380a7070e)))) (q (q (q (w 0xb64000807f167a 0x11a03fc00500da 0x724239823700e2 0x1dd42398505090a) (w 0x1d9c00081c900fe 0x9c12e40718f0a 0xb5c24c81730742 0x264410d81170372)) (q (w 0x12c406882a50cca 0x111a013c0050392 0x252c1d5898d093e 0x5ec4958843074a) (w 0x98c1a186051092 0x9a03fc0050f12 0xe1c1d08b751646 0x1f40354027800a))) (q (q (w 0x9c249850308b6 0x1e140e483cb0962 0x17cc485406b8ebe 0x49c09286030c22) (w 0x112c151825104e2 0x11ec23c806b0eda 0x1fc3af804704b6 0x1e243c281c90b1a)) (q (w 0x1c341d8884280d7 0xe3c30286a502f6 0x1e24023804504c2 0x140e4877508e6) (w 0x8fc242845b00a6 0x1ac3ba84730a0a 0x1d9c39b87850392 0x161a022c00100e2))))))) (q (q (w 0x152425d861714be 0x8d2023c1370d36 0xd412d875f01a6 0xdd41d2878f0082) (w 0x400287890392 0x62000c767008a 0x1fc415580931682 0x98c0bf82dc8033)) (q (w 0x1201ac0050586 0xb1403340418bee 0x8bc0024045800a 0x24431d83d280cf) (w 0x6741fe88030506 0x1ae002859d0586 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,126456320434232),(1,15100993689),(2,180),(3,54709723211336026663592027),(4,878288799226093659),(5,17249059040),(6,117109331009626),(8,2877899263073795112969),(9,69825095753759),(11,110513066680473),(12,76775460555692221484425307),(16,1058469620040958042),(17,140200283398313),(18,103366643867818),(19,9408848401019881169078),(20,905323592807555193),(23,222656339492894),(24,140203437547703),(26,1062978720179347546),(28,360318760206614575),(29,262472910405691960556521971742),(30,1148544913673724105),(31,15704514650),(32,15772475575),(33,15705211080),(34,1058472919515455657),(35,140202833674393),(36,8523418180336443785369),(37,465521070044915140326590840856),(38,9371851313037259776121),(40,15704514651),(42,1040448625400864875),(43,631420452950733867355090640946),(44,409874300838060057),(45,127008694149210),(46,1148544910854865065),(47,314470018242678814601759752220),(48,959379432249745498),(49,819715612233973801),(50,8670983145518477459546),(51,15772475586),(53,1058473471284535474),(55,71637525822316302254284953),(57,116558635663509),(58,8301877106917078532249),(61,970578240244603052956630573081),(64,1040448624059105429),(70,50033483948105),(71,17114652897),(74,14647097645578318176293),(77,23576045938032805247492126),(78,3579082712253777256456),(79,274750365541539848),(82,1765464386619269166),(83,972878685253345428),(84,102816485286051),(85,139653412806718),(89,972877035851686024),(91,27505866598602031528951835),(93,232760233584327519685652611106),(95,85232590976020240381853719),(96,8117540287063461896354),(99,14564368480),(100,1058466871261904986),(102,1013427026294808729),(106,69823731183467091421733032),(111,39216992799051997572161953621448409248),(115,252231819058225183),(117,9371954896378042433595),(118,1067474620473893042),(119,1148541064509636634),(120,959378882964111529),(123,8523702346),(126,48853956630570074893147509428519845934),(128,1013430876330549338),(132,1765453939111059511),(136,1040444775902650537),(137,15638003880),(138,15638249672),(140,1148546563276267675),(143,122059079737503),(144,6936791018366443921556),(148,26374594578),(152,1040453574210265267),(157,1008925627771322520),(164,11476992165),(167,100067035119783),(169,120),(179,1058472919180009562),(181,1148544912868319401),(182,129208119910569),(188,1148518522240229545),(190,7181344841),(197,8523309103),(198,26039132188),(199,8560113508450185797768),(200,1148547113099706555),(201,999917874800926857),(208,1013430874988077146),(210,104466155479210),(212,4685909893919564841015),(213,32644133436415625268699177),(215,127007083389097),(216,8671010164917218492568),(219,918833841128571028),(221,9408897950511454011578),(222,7181492266),(223,8560329705974935371934),(225,1917027),(226,576945347238037414245242708116),(228,2089050),(233,113261980065942),(234,2576101250941131395784070798860322),(237,7181443151),(247,100617260753065),(250,9445588750835238895776),(257,1013427027637010588),(258,959370086870974617),(260,127008694247631),(261,1144037464882241609),(262,314467902954639472266469163032),(264,14966972506),(265,8707921675709484277850),(266,129206509461594),(267,15435939910),(268,123709890928730),(269,8670992148869508694197),(270,123709890863194),(272,2190765179334923961758227714244626),(273,123709890592858),(276,11879669928),(277,15101321306),(278,123710025097306),(280,1013432525530710106),(281,846779546229661850),(283,13422469189),(284,69825901060143),(285,14966579290),(287,123151409913876),(291,109957270380564),(293,873801142919979098),(295,122060555894874),(296,6577299529),(304,5503410211),(308,17047535727),(310,123708548432030),(312,436899197204635680),(315,14966702170),(319,127004934881334),(329,255045269911666702983866146846),(330,1058467972988379226),(331,6107603021),(334,56826413405881697754112085),(338,8670929084730360348836),(340,51132458672176),(341,1058472921126215863),(345,1071985919434236070),(347,100063678767145),(349,999899734738149479),(350,7181017129),(360,216061283172370),(362,1769965236796334121),(368,9445746380121671278745),(374,218259165700130),(410,2877975834164675854366),(449,1941661),(452,4899495972),(454,29319919527897072320872473),(466,15705358447),(490,1044962119291134120),(498,1917093),(499,3542193746400703250460),(503,8523418196279832281269),(521,17046495294),(525,1058470169394167970),(528,140202229678254),(531,999912930219860118),(549,15033049161),(558,59379332751396),(564,1153061707440439470),(584,46734143496233),(617,999917877552668834),(633,140200014946457),(634,113261980065945),(661,8781690619464139595927),(678,140203505017057),(689,855785096552530073),(703,15704514602),(713,103366375415972),(742,102816485286052),(746,1058472919313989790),(770,140200014946470),(792,46734747705364),(837,17114652855),(848,213859441066002),(850,216058464321554),(851,126449542045732),(855,224855362748446),(859,213310356422684),(862,220457316237342),(865,213860246470686),(867,217708537167902),(887,1071985919098699949),(901,3187015),(912,15436079198),(917,9445579745285922767023),(918,127008694321353),(926,69826169495607),(927,436899197338927177),(935,1040440927611838622),(936,50583239729188),(956,127007083389081),(966,8523702334),(977,215509513912350),(978,571989592027619350),(982,69826370822199),(983,104466155479194),(987,2804202359321729925138),(997,15772475570),(1007,58829979689010),(1013,117111478861974),(1025,104465887043734),(1026,8523571279),(1027,69825498669118),(1028,140200283381914),(1031,14966317118),(1034,698236568872411421204048740375),(1046,8523472958),(1050,139653413290166),(1056,8523669542),(1082,46734747664413),(1103,8523702366),(1107,50583239802953),(1117,495452590436704297),(1131,117110539198617),(1134,69825297080375),(1146,46734613487686),(1150,103366643867802),(1157,6577037348),(1171,571990141984759834),(1172,1040435979809628329),(1173,7382818854),(1175,122060287893699),(1178,123156108107928),(1187,69826371133531),(1196,3579091738697908314141),(1199,69825498406943),(1200,69825498374175),(1213,127006143865001),(1233,959367887847833757),(1237,17114587310),(1239,279255616248537126),(1251,117111143178393),(1253,7181320242),(1255,1468216364308684869),(1275,59379332751380),(1280,8301863583471933489288),(1287,8523620431),(1293,1458275),(1296,571987942693027871),(1331,13825990843),(1342,990910679572979865),(1348,130307162087636),(1353,8523276335),(1359,8523669551),(1364,1747423596542001192),(1370,56826302738908812119932965),(1375,571989592027619366),(1376,265743168031735830),(1392,113261980008599),(1425,13691756725),(1435,1148547112495603902),(1438,120960574726297),(1447,1040432131183288470),(1448,127006949236919),(1450,127006949154995),(1452,1148547113166889161),(1464,15101321390),(1466,1916996),(1468,1916964),(1488,1917037),(1507,102266796236863),(1517,13020602547),(1531,17046560875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438096 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x200c25683410e9d 0x141618263054e 0x47a038c0eb04ee 0x7d203ec3bf0476) (w 0x2c1508139033e 0x1c43bc807d0baa 0xb0c02283bf00b6 0xfc01a8383000a)) (q (w 0xd63b380010f2e 0x16e30c817b0565 0xd43af87ad157e 0x1e5c3b38001007e) (w 0x15400c878e806b 0x6600080350f2e 0xe3409481631215 0x14c4282895900a6))) (q (q (w 0x1de43c2823f0e6e 0x198202ac4730556 0x70c2bf878d05de 0x1543d140718f1e) (w 0x1dd40c588050026 0x11cc03880450e8a 0x1d9c00080190eea 0x1e3a00cc0350f2e)) (q (w 0x1cf43d68abf00b6 0x1d9c00080190ebe 0x10401f40198f2e 0x44a01ac0010f2e) (w 0x14131806b02da 0xd402880010083 0x205201ac7970032 0x5040eb81f9003e)))) (q (q (q (w 0xbe200fc25b017e 0x3f427282ed0282 0x1b7c37586f3003e 0x186435e802f0d8e) (w 0x2afc3d28a21105a 0x96c39e88dd0f5a 0x62c01a875f178e 0x643cb87670002)) (q (w 0x1dd43ef878e8033 0x7242ee816b16b2 0x2940f980ba803f 0x1fac094802d0eea) (w 0x1e41938383084a 0x2b044d785ff00ee 0x1e140bd814f07ee 0x153431c82b30376))) (q (q (w 0x9842c581c30b22 0x1d7c12d81c90cc2 0x352016c3bf0ece 0x11cc3ba803d004e) (w 0x40148737005a 0x96c00f80050392 0x400c868b0ebe 0x2d5402b401f8ece)) (q (w 0x142c581c30cca 0x15c5aa87ca804f 0x7ec5544029800a 0x2de40ed86590d86) (w 0x39c014878f1742 0x1e1422582710072 0x7240138661011e 0x1a2c3af825b034e))))) (q (q (q (q (w 0x6400f876d0ece 0x286c33040278002 0x187c08482f48053 0x1cdc007807b013e) (w 0xe1c35280b7138e 0x2dd415e815d0f6e 0x1f2c3c78ba116f2 0x11ec23c82510eea)) (q (w 0xf54014865b08e6 0x72401387450226 0x64345875f04b6 0x7c3b687670002) (w 0x2b840e94001800a 0x10ac4e3400f800a 0x1425a80f114fa 0x7e108892e8033))) (q (q (w 0x1cda013c22d0461 0x1cda014c7450582 0x1d12016c75f0572 0xc94055402f856e) (w 0x1e5c00082ad0ac6 0x1e2201ac00504c6 0x14dc0068775041a 0xcac34188070a6a)) (q (w 0x1e5c3b387850ebe 0x1c82006c035012e 0x26c2da40358a62 0x85c2c68841139e) (w 0x8e4357871104d2 0x7bc00784330f12 0xf2c1318291034e 0x1e5c3c2876712be)))) (q (q (q (w 0x104c3c44039800a 0x1e5c03080f0807b 0x116002826303de 0x11409d801f09a5) (w 0x98c0f7800f04ee 0x63c3cb8785006a 0xe4002801b022a 0x4006802d001a)) (q (w 0x18645a8852a801b 0x24a45a783250d02 0x14006879704c6 0x4026802c803f) (w 0x71201ac005003e 0x6dc1e281bf0266 0x198c5ed81311646 0x271c00c80a70856))) (q (q (w 0x1403684b5167a 0xea40b380668073 0x62c00883d0808b 0x8dc225895f105a) (w 0x1e145e387750eda 0xab404b80390ece 0x343cb81a70002 0x40168035003e)) (q (w 0x12bc060400d803e 0x80c08a801b031e 0x268c078802b0a3e 0x340018263055a) (w 0x26a001c0050002 0x104c11c892b0216 0x1db413487210d4e 0x10cc13687890f2e)))))) (q (q (q (q (q (w 0x69c0f7800f0066 0x143ba82630522 0xe00687670006 0x4601680cd0009) (w 0x32001c0031069 0x1400181110412 0x8dc0208b748037 0xc00d81af0eea)) (q (w 0x6c008800c8037 0x87414a40118002 0x8ac0028017008a 0xbe40fc8926803f) (w 0x21d436184dd0d6e 0x11cc009808d114e 0x2dd4549882d003e 0x8dc3b6825b0d06))) (q (q (w 0x1e5c3af8bc70eea 0x6c008800d0ece 0xb400280170006 0x109a001c0010036) (w 0x22c27a8325101e 0xab402682630ac6 0x3600287970002 0x4600282bb0f11)) (q (w 0x440248b510b9d 0x1a0c340852d0c32 0xab41318563064a 0xc08987970002) (w 0x40178005001a 0xc00080290006 0x18ec10a86ee8007 0x46013824e801b)))) (q (q (q (w 0x2cdc3c483a51255 0xd0c0bc89ab001e 0x98c02e860502f6 0xd8a009c0050006) (w 0x2cc21081c1068a 0x6dc1bc82050266 0x642158bdb1646 0xab425a8b3d138e)) (q (w 0x1403680030002 0x4e009802c8033 0x1e1200cc0190002 0x11c00dc4730e7e) (w 0xc0e487750eda 0x4c00280170032 0x13cc01740138002 0x1400980030002))) (q (q (w 0x600980010052 0x1418a806f0425 0x4840c981ce8007 0x8ac0108171049a) (w 0x1416c83150976 0xb82009c003022a 0xc01e40198d36 0x25c3c2820b0096)) (q (w 0x1db40d382d9062a 0x1e5c00088d7002e 0x5c0094003800a 0xecc47a4013800a) (w 0x17c38586290ca2 0x9fc308818d1526 0x1a9c22e83890b72 0x21d4027828f02b6))))) (q (q (q (q (w 0x4c239808d048e 0xba43cb8b750006 0x8dc0d382d9062a 0x235c3ba80170eda) (w 0x6a001c0050002 0xc0e4833d0032 0xc5400b87750eda 0xe002800111ae)) (q (w 0xcdc1b282290049 0x4e00282d9062a 0xd8c034812d000d 0x6940a48229051e) (w 0xc540e48809067a 0xb52003c00505b2 0x2a4c06487a30a06 0xfc507876d12c2))) (q (q (w 0x4c395804d0ebe 0xc5413287850016 0x235c3ba874505b2 0x400180070f2e) (w 0x6ac1544017800a 0x37a00cc60f08be 0x12ec115829503d2 0x38c4fb860700ca)) (q (w 0x4281801907ce 0x1db43ba84910ac2 0x6455a87508033 0x134021876d046e) (w 0xc5400b813700ea 0x1c3ba874505b2 0x1400088d70006 0x6a4009875e802f)))) (q (q (q (w 0x1dd417487850016 0xc003879711ae 0x4e00280170002 0x1db4318804f1401) (w 0x4dc03a804d003a 0x1dd400b84730026 0x235c16c8003000e 0x12001c0050002)) (q (w 0xc54002400785ae 0x5e13280048027 0x1200cc28f0009 0x1ebc002401b851a) (w 0x7e1618004803b 0x12010c9a30009 0xfbc002402781e2 0xbe40480048057))) (q (q (w 0x12019c5930009 0x69400240358b9a 0xf605480048073 0x12020c0c10009) (w 0x86c00240438836 0x11e1528004808b 0x12024c2130009 0xccc34140058102)) (q (w 0x464004404b8a76 0x8401780450b4e 0x7240098007007a 0xe2004c0170cca) (w 0xca010c33903d2 0xce00980250292 0x167400b803d0085 0x11601980008087))))))) (q (q (q (q (q (w 0x7c03981490031 0xc00088fd004a 0x5c11980108033 0x1c01586648023) (w 0x6a00fc013002e 0xe400f8149000a 0x251c3c24005867a 0xd9c00382288037)) (q (w 0xe400e893506d2 0xc0058413064a 0x1e0e480010026 0x4045bc8021006d) (w 0xf401a824b02b6 0x4c10c80110342 0x1d1401980628017 0x1634003800b0023))) (q (q (w 0x724000878904d2 0x5c3e5803e800f 0x1c0e487970002 0x9c28f8040800f) (w 0x31c0088017007a 0x1e5c134801b0ac2 0x1e242c680070002 0x2600480008017)) (q (w 0x1d7c45d80470749 0x243a280330292 0x1e242c68013002e 0x4005833d0072) (w 0x2fdc3e5878e8013 0x1c00080170036 0xd2005c7970012 0x46000804307ca)))) (q (q (q (w 0x11406381b100a1 0x1e5c00585610022 0x2400380030002 0x5c0098009000a) (w 0xa4c19a40058002 0x42c21e8841153e 0x1c8413484130b76 0x143ba800105d2)) (q (w 0x1e3c4858d0f2e 0xa740248a890191 0x4c3cb80170f0a 0x1dd40008021000e) (w 0x345334009800a 0x12403280ed0446 0x2e2ce8021002e 0x4009897b0031))) (q (q (w 0x14c0c682d0801b 0x1cdc11b824710ea 0x143ba84730006 0x1b0c3d18b710e5a) (w 0x1d7c0258a93100a 0x84004800b001a 0x1c0008797000a 0x7dc09e81d4800f)) (q (w 0x3dc44f878d043e 0x1e3c5bc8b750afe 0x1e5c00082e9000e 0xec007875e800f) (w 0x14b42978533166e 0x1dd43c280ef0a0a 0x11a2004c78f0392 0x1e3c01080090d36))))) (q (q (q (w 0x401780b5067a 0xcf418181d1037a 0x163400080170026 0x2e23980588013) (w 0x1400380090f11 0x2d429680ee8013 0x4017808f0322 0x2600280070012)) (q (w 0x119436385050139 0x195432c861f0c42 0x1c740fd86b1002a 0x97c11086a10f6e) (w 0x1d7c09f838f012a 0x2de45ba817d1396 0x243c780311742 0x11cc00082e90016))) (q (w 0x1dd40018737052e 0x1600381c9000a 0x1401480230059 0x54c00380030002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h50 h52 h56 h58 h59 h61 h62 h64 h96 h105 h107 h114 h120 h122 h123 h125 h126 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u6 Z1077 6),Z1880,(R Z2750 u125 125)⟩,⟨Z501,(R (R Z1294 u58 58) u154 154),Z2126,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z694 7),Z1468,(R (R Z2328 u105 105) u125 125),Z3610⟩,⟨Z911,(R u65 Z1682 65),Z2483,Z4142⟩⟩,⟨⟨(R u6 Z262 6),(R u7 Z1126 7),(R u70 Z1938 70),(R u56 Z2810 56)⟩,⟨Z554,Z1365,(R u107 Z2214 107),Z3317⟩,⟨Z735,(R u96 Z1519 96),Z2368,Z3749⟩,⟨(R Z945 u67 67),Z1730,(R u121 Z2529 121),(R Z945 u67 67)⟩⟩,⟨⟨(R u65 Z396 65),(R u56 Z1170 56),(R u71 Z1988 71),Z2847⟩,⟨Z610,Z1395,(R u107 Z2259 107),Z3380⟩,⟨(R u1 Z804 1),(R u96 Z1566 96),Z2410,Z4040⟩,⟨Z989,(R u107 Z1783 107),Z2621,Z989⟩⟩,⟨⟨Z450,(R u57 Z1234 57),(R u56 Z2025 56),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u6 Z650 6),(R u96 Z1418 96),Z2283,Z3469⟩,⟨Z856,(R u96 Z1626 96),Z2435,Z4076⟩,⟨Z1037,Z1837,(R (R Z2694 u114 114) u120 120),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u70 Z1093 70),Z1889,(R u56 (R u50 Z2754 50) 56)⟩,⟨(R u107 Z507 107),(R Z1318 u122 122),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3246⟩,⟨(R u7 Z704 7),(R Z1479 u125 125),Z2333,Z3641⟩,⟨(R Z921 u3 3),(R u50 Z1696 50),Z2487,(R (R Z4156 u62 62) u126 126)⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1139 71),(R u70 Z1946 70),(R u56 Z2814 56)⟩,⟨Z563,(R Z1373 u123 123),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3321⟩,⟨(R (R Z760 u8 8) u32 32),Z1546,(R Z2380 u126 126),Z3854⟩,⟨Z952,(R (R Z1745 u66 66) u114 114),(R u50 Z2547 50),Z952⟩⟩,⟨⟨(R u65 Z408 65),(R u96 Z1191 96),(R u71 Z1999 71),(R Z2854 u120 120)⟩,⟨Z622,Z1405,Z2263,Z3386⟩,⟨(R u65 Z824 65),Z1571,(R u107 Z2414 107),Z4048⟩,⟨Z998,(R Z1795 u67 67),Z2630,Z998⟩⟩,⟨⟨Z459,(R u121 Z1252 121),Z2042,Z3095⟩,⟨(R u70 Z664 70),Z1428,(R (R Z2299 u61 61) u173 173),Z3501⟩,⟨(R Z866 u2 2),(R u96 Z1637 96),(R (R Z2459 u64 64) u176 176),Z4105⟩,⟨Z1045,Z1845,Z2700,Z1045⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u70 Z1102 70),(R Z1901 u69 69),(R u56 (R u50 Z2766 50) 56)⟩,⟨(R u107 Z516 107),Z1322,Z2161,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z720 71),Z1487,Z2342,Z3651⟩,⟨Z928,Z1704,(R u57 (R u50 Z2496 50) 57),Z4161⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1148 71),Z1952,Z2820⟩,⟨Z578,Z1378,(R u107 Z2251 107),Z3351⟩,⟨(R u96 Z775 96),Z1552,Z2385,Z4017⟩,⟨(R (R Z975 u52 52) u148 148),(R (R Z1768 u3 3) u43 43),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨Z424,Z1216,(R u71 Z2004 71),(R u56 Z2862 56)⟩,⟨(R Z630 u69 69),Z1409,Z2267,Z3415⟩,⟨(R u65 Z832 65),Z1576,(R u107 Z2419 107),Z4055⟩,⟨Z1004,(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2642 u123 123),Z1004⟩⟩,⟨⟨(R Z468 u66 66),(R u121 Z1260 121),(R (R Z2062 u72 72) u120 120),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u70 Z673 70),Z1440,Z2304,Z3521⟩,⟨Z882,(R u1 Z1647 1),Z2464,Z4115⟩,⟨(R Z1056 u69 69),Z1849,(R (R Z2724 u61 61) u181 181),(R Z1056 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u7 Z1116 7),(R u6 Z1923 6),Z2806⟩,⟨Z538,(R (R Z1345 u59 59) u155 155),(R (R Z2167 u105 105) u122 122),(R u96 Z3297 96)⟩,⟨(R u71 Z727 71),(R u96 Z1510 96),Z2359,Z3668⟩,⟨Z935,(R Z1715 u2 2),(R u57 Z2503 57),Z935⟩⟩,⟨⟨(R u1 Z370 1),(R u71 Z1155 71),(R u7 Z1968 7),Z2843⟩,⟨Z596,Z1385,(R u107 Z2255 107),Z3373⟩,⟨(R Z787 u72 72),(R u96 Z1562 96),Z2396,Z4031⟩,⟨Z980,Z1775,Z2594,Z980⟩⟩,⟨⟨Z434,(R u57 Z1226 57),(R u56 Z2017 56),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨(R u6 Z641 6),(R u96 Z1413 96),Z2276,Z3441⟩,⟨Z840,(R u96 Z1614 96),Z2424,Z4063⟩,⟨(R Z1028 u5 5),Z1832,Z2681,(R Z1028 u5 5)⟩⟩,⟨⟨Z477,Z1277,(R u57 Z2081 57),(R Z3103 u123 123)⟩,⟨(R u70 Z679 70),(R (R Z1454 u61 61) u157 157),(R (R Z2323 u105 105) u125 125),Z3550⟩,⟨(R (R Z897 u66 66) u114 114),(R u65 Z1670 65),Z2473,Z4132⟩,⟨(R u6 Z1065 6),Z1866,Z2738,(R u6 Z1065 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u70 Z1086 70),Z1883,(R Z2751 u125 125)⟩,⟨Z503,(R (R Z1295 u58 58) u154 154),Z2135,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z695 7),(R Z1476 u125 125),Z2329,Z3613⟩,⟨Z913,(R u65 Z1685 65),Z2484,Z4144⟩⟩,⟨⟨(R u6 Z263 6),(R u7 Z1127 7),(R u70 Z1940 70),(R u56 Z2811 56)⟩,⟨Z555,(R Z1370 u123 123),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3318⟩,⟨Z739,(R Z1532 u126 126),(R Z2376 u126 126),Z3754⟩,⟨(R Z947 u67 67),(R (R Z1742 u66 66) u114 114),(R u121 Z2531 121),(R Z947 u67 67)⟩⟩,⟨⟨(R u65 Z399 65),(R u56 Z1176 56),(R u71 Z1993 71),Z2849⟩,⟨Z616,(R u96 Z1402 96),Z2260,Z3382⟩,⟨(R u1 Z808 1),(R u96 Z1567 96),Z2411,Z4043⟩,⟨Z992,Z1784,Z2623,Z992⟩⟩,⟨⟨Z451,(R u121 Z1246 121),(R u56 Z2028 56),(R u121 Z2943 121)⟩,⟨(R u6 Z651 6),(R u96 Z1419 96),Z2287,Z3470⟩,⟨(R u50 Z858 50),(R u96 Z1634 96),Z2450,Z4084⟩,⟨Z1039,Z1839,(R (R Z2695 u114 114) u120 120),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1095 70),Z1890,(R u50 Z2759 50)⟩,⟨(R u107 Z510 107),(R Z1319 u122 122),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3247⟩,⟨(R u7 Z706 7),(R Z1480 u125 125),Z2334,Z3642⟩,⟨(R Z924 u3 3),Z1698,Z2488,Z4157⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1142 71),(R u70 Z1949 70),(R u56 Z2815 56)⟩,⟨Z564,(R Z1374 u123 123),(R (R u107 Z2221 107) u123 123),Z3323⟩,⟨(R (R Z763 u8 8) u32 32),Z1547,(R Z2381 u126 126),Z3866⟩,⟨Z963,Z1746,(R u50 Z2548 50),Z963⟩⟩,⟨⟨(R u65 Z411 65),(R u96 Z1194 96),(R u71 Z2000 71),(R Z2855 u120 120)⟩,⟨Z625,(R u96 Z1406 96),Z2264,Z3388⟩,⟨(R u65 Z826 65),Z1572,(R u107 Z2415 107),Z4049⟩,⟨Z1001,Z1799,Z2633,Z1001⟩⟩,⟨⟨Z460,(R u121 Z1255 121),Z2048,Z3096⟩,⟨(R u70 Z667 70),Z1430,(R (R Z2300 u61 61) u173 173),Z3505⟩,⟨Z872,(R u96 Z1638 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4107⟩,⟨Z1048,Z1846,Z2713,Z1048⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u70 Z1103 70),(R Z1902 u69 69),(R (R (R Z2800 u114 114) u120 120) u126 126)⟩,⟨(R u107 Z519 107),Z1333,(R (R Z2164 u105 105) u122 122),(R Z3261 u125 125)⟩,⟨(R u71 Z721 71),(R (R Z1505 u32 32) u62 62),(R Z2353 u62 62),Z3661⟩,⟨Z929,(R u50 Z1705 50),(R u57 (R u50 Z2497 50) 57),(R (R Z4165 u62 62) u126 126)⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1150 71),Z1958,Z2821⟩,⟨Z579,Z1379,(R u107 Z2252 107),Z3352⟩,⟨(R u96 Z777 96),Z1553,Z2386,Z4018⟩,⟨(R (R Z976 u52 52) u148 148),(R (R Z1772 u3 3) u43 43),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R (R Z976 u52 52) u148 148)⟩⟩,⟨⟨Z425,(R u57 Z1220 57),Z2005,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨Z633,Z1410,Z2268,Z3424⟩,⟨(R u65 Z834 65),Z1578,(R u107 Z2420 107),Z4058⟩,⟨Z1013,Z1828,(R Z2644 u123 123),Z1013⟩⟩,⟨⟨(R Z469 u66 66),(R u121 Z1261 121),(R u57 Z2070 57),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u70 Z674 70),(R (R Z1450 u61 61) u157 157),Z2306,Z3524⟩,⟨(R (R Z894 u66 66) u114 114),(R u1 Z1649 1),Z2467,Z4117⟩,⟨Z1057,Z1850,(R (R Z2725 u61 61) u181 181),Z1057⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u7 Z1118 7),(R u6 Z1924 6),(R u56 Z2807 56)⟩,⟨(R (R Z551 u44 44) u140 140),(R (R Z1346 u59 59) u155 155),(R (R Z2168 u105 105) u122 122),(R u96 Z3300 96)⟩,⟨(R u71 Z729 71),Z1512,Z2360,Z3670⟩,⟨Z937,Z1720,(R u57 Z2505 57),Z937⟩⟩,⟨⟨(R u1 Z373 1),(R u71 Z1156 71),(R u7 Z1973 7),Z2844⟩,⟨Z599,Z1389,(R u107 Z2256 107),Z3375⟩,⟨(R u1 Z795 1),(R u96 Z1563 96),Z2398,Z4034⟩,⟨Z981,(R u107 Z1777 107),(R (R (R Z2615 u52 52) u59 59) u179 179),Z981⟩⟩,⟨⟨Z437,(R u57 Z1229 57),(R u56 Z2019 56),(R u57 Z2926 57)⟩,⟨(R u6 Z644 6),(R u96 Z1414 96),Z2277,Z3443⟩,⟨Z845,(R u96 Z1617 96),(R u107 Z2425 107),Z4071⟩,⟨Z1032,Z1833,Z2682,Z1032⟩⟩,⟨⟨Z480,(R (R Z1291 u58 58) u154 154),(R u57 Z2083 57),Z3211⟩,⟨Z682,Z1460,(R (R Z2325 u105 105) u125 125),Z3598⟩,⟨Z898,(R u65 Z1673 65),Z2475,Z4137⟩,⟨(R u6 Z1069 6),Z1869,Z2745,(R u6 Z1069 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u70 Z1089 70),Z1884,(R Z2752 u125 125)⟩,⟨(R u107 Z504 107),Z1303,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z697 7),(R Z1477 u125 125),Z2330,Z3632⟩,⟨Z916,(R Z1687 u105 105),Z2485,(R (R Z4145 u62 62) u126 126)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u7 Z1129 7),(R u70 Z1941 70),(R u56 Z2812 56)⟩,⟨Z556,(R Z1371 u123 123),(R u107 (R Z2218 u105 105) 107),Z3319⟩,⟨Z746,Z1534,(R Z2378 u126 126),Z3756⟩,⟨(R Z950 u67 67),(R (R Z1743 u66 66) u114 114),(R u121 Z2532 121),(R Z950 u67 67)⟩⟩,⟨⟨(R u65 Z402 65),(R (R Z1184 u8 8) u32 32),(R u71 Z1994 71),Z2850⟩,⟨Z618,Z1403,Z2261,Z3384⟩,⟨(R Z814 u145 145),(R u96 Z1569 96),Z2412,(R (R Z4046 u62 62) u126 126)⟩,⟨Z993,(R u107 Z1786 107),Z2626,Z993⟩⟩,⟨⟨Z454,(R u121 Z1249 121),(R Z2033 u8 8),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u6 Z653 6),(R u96 Z1420 96),Z2289,Z3472⟩,⟨(R u50 Z860 50),(R u96 Z1635 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4085⟩,⟨Z1041,Z1841,(R (R Z2696 u114 114) u120 120),Z1041⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u70 Z1097 70),Z1892,(R u50 Z2760 50)⟩,⟨Z512,(R Z1320 u122 122),Z2154,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z714 71),Z1481,Z2336,Z3644⟩,⟨Z925,(R u50 Z1699 50),(R u57 (R u50 Z2490 50) 57),Z4159⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u71 Z1144 71),(R u70 Z1950 70),Z2817⟩,⟨Z576,Z1375,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3325⟩,⟨(R u96 Z771 96),Z1549,Z2382,Z3868⟩,⟨(R Z972 u148 148),Z1752,(R u50 Z2551 50),(R Z972 u148 148)⟩⟩,⟨⟨(R Z417 u105 105),(R u96 Z1200 96),(R u71 Z2002 71),(R Z2856 u120 120)⟩,⟨(R Z627 u69 69),(R u96 Z1407 96),Z2265,Z3390⟩,⟨(R u65 Z828 65),Z1573,Z2416,Z4052⟩,⟨Z1002,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2639,Z1002⟩⟩,⟨⟨Z463,(R u121 Z1257 121),(R (R Z2060 u72 72) u120 120),Z3097⟩,⟨(R u70 Z668 70),Z1431,(R (R Z2301 u61 61) u173 173),Z3517⟩,⟨Z873,(R u96 Z1639 96),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4111 u62 62) u126 126)⟩,⟨(R Z1051 u69 69),Z1847,(R (R Z2721 u61 61) u181 181),(R Z1051 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1105,(R u6 Z1912 6),(R (R (R Z2801 u114 114) u120 120) u126 126)⟩,⟨(R Z521 u67 67),Z1339,(R Z2165 u105 105),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z723 71),(R u96 Z1508 96),Z2356,Z3663⟩,⟨Z931,(R u50 Z1707 50),(R u57 Z2499 57),Z4166⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1152 71),(R u7 Z1962 7),Z2823⟩,⟨Z580,Z1383,(R u107 Z2253 107),Z3353⟩,⟨(R u96 Z781 96),(R Z1555 u32 32),Z2390,Z4024⟩,⟨(R (R Z977 u52 52) u148 148),Z1773,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R (R Z977 u52 52) u148 148)⟩⟩,⟨⟨Z431,(R u57 Z1223 57),Z2011,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨(R u6 Z635 6),Z1411,Z2269,Z3425⟩,⟨(R u65 Z835 65),Z1579,(R u107 Z2421 107),(R (R Z4061 u62 62) u126 126)⟩,⟨(R Z1025 u5 5),Z1829,(R Z2645 u123 123),(R Z1025 u5 5)⟩⟩,⟨⟨(R Z472 u66 66),Z1263,(R u57 Z2072 57),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u70 Z676 70),(R (R Z1451 u61 61) u157 157),Z2311,Z3545⟩,⟨(R (R Z895 u66 66) u114 114),(R u1 Z1650 1),Z2469,(R (R Z4121 u62 62) u126 126)⟩,⟨(R u6 Z1060 6),Z1851,(R (R Z2726 u61 61) u181 181),(R u6 Z1060 6)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u7 Z1120 7),(R u6 Z1925 6),(R u56 Z2808 56)⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1348 u59 59) u155 155),(R u107 Z2201 107),(R u96 Z3309 96)⟩,⟨(R u71 Z730 71),Z1513,Z2362,Z3691⟩,⟨Z939,Z1721,(R u121 Z2525 121),Z939⟩⟩,⟨⟨(R u1 Z379 1),Z1158,(R u7 Z1976 7),Z2845⟩,⟨(R Z601 u5 5),Z1390,(R u107 Z2257 107),Z3376⟩,⟨(R u1 Z798 1),(R u96 Z1564 96),(R Z2404 u43 43),Z4037⟩,⟨Z984,Z1778,(R (R (R Z2616 u52 52) u59 59) u179 179),Z984⟩⟩,⟨⟨Z440,(R u57 Z1231 57),Z2022,(R u57 Z2927 57)⟩,⟨(R u6 Z647 6),Z1415,Z2280,Z3445⟩,⟨(R u50 Z849 50),(R u96 Z1620 96),(R u107 Z2427 107),Z4072⟩,⟨Z1034,Z1834,Z2683,Z1034⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R (R Z1292 u58 58) u154 154),(R Z2086 u43 43),Z3231⟩,⟨Z686,Z1462,(R Z2326 u125 125),Z3602⟩,⟨Z900,(R u65 Z1676 65),Z2477,(R (R Z4138 u62 62) u126 126)⟩,⟨(R u6 Z1071 6),(R Z1874 u5 5),(R Z2747 u125 125),(R u6 Z1071 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u70 Z1091 70),Z1886,Z2753⟩,⟨Z506,(R Z1317 u122 122),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3245⟩,⟨(R u7 Z701 7),(R Z1478 u125 125),Z2331,Z3635⟩,⟨(R Z919 u3 3),Z1693,Z2486,Z4153⟩⟩,⟨⟨(R u70 Z277 70),(R u7 Z1130 7),(R u70 Z1944 70),(R u56 Z2813 56)⟩,⟨Z558,(R Z1372 u123 123),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3320⟩,⟨Z752,Z1545,(R Z2379 u126 126),Z3823⟩,⟨Z951,(R (R Z1744 u66 66) u114 114),(R Z2537 u114 114),Z951⟩⟩,⟨⟨(R u65 Z405 65),Z1190,(R u71 Z1997 71),(R Z2853 u120 120)⟩,⟨Z619,Z1404,Z2262,Z3385⟩,⟨(R u65 Z821 65),(R u96 Z1570 96),(R u107 Z2413 107),Z4047⟩,⟨Z995,(R u107 Z1789 107),Z2627,Z995⟩⟩,⟨⟨Z457,(R u121 Z1251 121),Z2038,Z3052⟩,⟨(R u70 Z661 70),Z1421,(R (R Z2297 u61 61) u173 173),Z3491⟩,⟨(R u50 Z863 50),(R u96 Z1636 96),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4088 u62 62) u126 126)⟩,⟨Z1043,Z1842,(R (R Z2699 u114 114) u120 120),Z1043⟩⟩⟩,⟨⟨⟨Z161,(R u70 Z1100 70),Z1895,(R u56 (R u50 Z2765 50) 56)⟩,⟨(R u107 Z513 107),(R Z1321 u122 122),Z2156,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z717 71),Z1486,Z2340,Z3645⟩,⟨Z926,(R u50 Z1701 50),(R u57 (R u50 Z2493 50) 57),(R (R Z4160 u62 62) u126 126)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u71 Z1146 71),(R u70 Z1951 70),Z2818⟩,⟨Z577,Z1377,(R u107 Z2250 107),Z3328⟩,⟨Z772,Z1550,Z2384,Z4016⟩,⟨(R (R Z973 u52 52) u148 148),Z1758,(R u50 Z2560 50),(R (R Z973 u52 52) u148 148)⟩⟩,⟨⟨Z421,(R (R Z1212 u72 72) u120 120),(R u71 Z2003 71),(R Z2857 u120 120)⟩,⟨(R Z628 u69 69),(R u96 Z1408 96),Z2266,Z3413⟩,⟨(R u65 Z830 65),Z1575,Z2418,Z4054⟩,⟨Z1003,(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2641 u123 123),Z1003⟩⟩,⟨⟨Z466,(R u121 Z1258 121),(R (R Z2061 u72 72) u120 120),Z3098⟩,⟨(R u70 Z670 70),Z1439,(R (R Z2302 u61 61) u173 173),Z3519⟩,⟨Z876,(R u1 Z1644 1),Z2463,Z4114⟩,⟨(R Z1053 u69 69),Z1848,(R (R Z2722 u61 61) u181 181),(R Z1053 u69 69)⟩⟩⟩,⟨⟨⟨Z187,(R u7 Z1113 7),(R u6 Z1915 6),(R (R (R Z2805 u114 114) u120 120) u126 126)⟩,⟨Z527,(R (R Z1344 u59 59) u155 155),(R (R Z2166 u105 105) u122 122),Z3296⟩,⟨(R u71 Z726 71),(R u96 Z1509 96),Z2357,Z3665⟩,⟨Z933,(R u50 Z1710 50),(R u57 Z2502 57),(R (R Z4167 u62 62) u126 126)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z1153 71),(R u7 Z1967 7),Z2824⟩,⟨Z590,Z1384,(R u107 Z2254 107),Z3372⟩,⟨(R u96 Z784 96),(R u96 Z1561 96),Z2392,(R (R Z4030 u62 62) u126 126)⟩,⟨Z978,(R u107 Z1774 107),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z978⟩⟩,⟨⟨Z433,(R u57 Z1225 57),Z2013,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u6 Z638 6),(R u96 Z1412 96),Z2275,Z3427⟩,⟨(R u65 Z837 65),Z1586,Z2422,Z4062⟩,⟨(R Z1027 u5 5),Z1831,(R Z2646 u123 123),(R Z1027 u5 5)⟩⟩,⟨⟨Z474,Z1269,(R u57 Z2074 57),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u70 Z677 70),(R (R Z1453 u61 61) u157 157),Z2317,Z3546⟩,⟨(R (R Z896 u66 66) u114 114),(R u1 Z1655 1),Z2471,Z4122⟩,⟨(R u6 Z1063 6),Z1852,Z2729,(R u6 Z1063 6)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u7 Z1124 7),(R u70 Z1935 70),(R u56 Z2809 56)⟩,⟨(R (R Z553 u44 44) u140 140),Z1356,(R u107 Z2203 107),(R (R Z3311 u120 120) u126 126)⟩,⟨(R u71 Z732 71),(R u96 Z1518 96),Z2366,Z3703⟩,⟨Z942,Z1724,(R u121 Z2528 121),Z942⟩⟩,⟨⟨(R u1 Z383 1),Z1163,(R u7 Z1978 7),Z2846⟩,⟨(R Z602 u5 5),Z1391,(R u107 Z2258 107),Z3378⟩,⟨(R u1 Z800 1),(R u96 Z1565 96),(R u107 Z2409 107),Z4039⟩,⟨Z987,(R u107 Z1780 107),(R (R (R Z2618 u52 52) u59 59) u179 179),Z987⟩⟩,⟨⟨(R Z443 u2 2),(R u57 Z1232 57),(R u56 Z2023 56),(R u57 Z2928 57)⟩,⟨(R u6 Z648 6),Z1417,Z2281,Z3446⟩,⟨(R u50 Z854 50),(R u96 Z1622 96),Z2432,(R (R Z4075 u62 62) u126 126)⟩,⟨Z1035,Z1835,Z2693,Z1035⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),(R (R Z1293 u58 58) u154 154),Z2117,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z691 7),Z1466,(R (R Z2327 u105 105) u125 125),Z3603⟩,⟨Z907,(R u65 Z1679 65),Z2482,Z4139⟩,⟨(R u6 Z1073 6),(R Z1875 u5 5),(R Z2748 u125 125),(R u6 Z1073 6)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
