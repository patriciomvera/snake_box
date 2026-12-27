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
private def s2456874 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (lf 3557138469) (lf 1597507) (lf 15101321435)) (node (node (lf 385055) (lf 10200743943) (lf 385055) (lf 385055)) (lf 11879686309) (lf 128107132035269) (lf 60480052543526)) (node (node (lf 7822230220957885309060) (lf 100067638165556) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 270246767524872212) (lf 14966972615) (lf 13503584176538449985582)) (node (node (lf 12684861595) (lf 139654620758136) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 123709622493337) (lf 3195139))) (node (node (node (lf 1597603) (lf 3244397) (lf 1597603) (lf 1597603)) (lf 56628540203047) (lf 1613893) (lf 1843297)) (node (node (lf 401425) (lf 15435874311) (lf 401425) (lf 401425)) (lf 7449600047) (lf 129206509478091) (lf 136355080093896)) (node (node (lf 1253401) (lf 126456051843126) (lf 1253401) (lf 1253401)) (lf 101717107859607) (lf 15101206729) (lf 140203773452463)) (node (lf 6375596055) (lf 11658900734477227884572) (lf 423388398255423514) (lf 3162383))) (node (node (node (lf 1122439) (lf 1089553) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 954873085387358340) (lf 123709622460577)) (node (node (lf 10403094675) (lf 12482723857) (lf 10403094675) (lf 10403094675)) (lf 1450159) (lf 6241787981) (lf 130307900334251)) (node (node (lf 7969822186296669536392) (lf 123158724870216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8120639541) (lf 414377900465750036) (lf 811059)) (node (lf 10625473221738958618640) (lf 69823216672799) (lf 68725718605909) (lf 3178785))) (node (node (node (lf 9887797121271134814212) (lf 15033171973) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053937981860438178) (lf 127007486173379) (lf 15772475619)) (node (node (lf 83418980732527781374738436) (lf 1015825) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550856883) (lf 1695823) (lf 68726792478765)) (node (node (lf 120409073868947) (lf 136354072559706) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399003) (lf 14899937430) (lf 8389361724)) (node (lf 6644129827) (lf 140200551866527) (lf 123709890977949) (lf 3162431)))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (lf 99517413499043) (lf 6644342851) (lf 17114603743)) (node (node (lf 1433745) (lf 12214255623) (lf 1433745) (lf 1433745)) (lf 15906218149) (lf 8560262142083443769540) (lf 128108608643239)) (node (node (lf 30238650327059) (lf 119858847760436) (lf 30238650327059) (lf 30238650327059)) (lf 846777897163571348) (lf 1712209) (lf 16040943791)) (node (lf 14832378013) (lf 855787295844155546) (lf 136904298930377) (lf 3260675))) (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (lf 127005875298467) (lf 5704818755) (lf 53332622934096)) (node (node (lf 1450129) (lf 16643981319) (lf 1450129) (lf 1450129)) (lf 16040468655) (lf 120410416439491) (lf 59930565173323)) (node (node (lf 252219172996677640) (lf 139650191573046) (lf 252219172996677640) (lf 252219172996677640)) (lf 855785096552530070) (lf 5704933395) (lf 16040927409)) (node (lf 12819112095) (lf 103916399665325) (lf 122610245001371) (lf 3293455))) (node (node (node (lf 1122313) (lf 12080021509) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 56629748359235) (lf 1013431976714698912)) (node (node (lf 12013756563) (lf 14227767313) (lf 12013756563) (lf 12013756563)) (lf 3959857203) (lf 7315628109) (lf 131407411765419)) (node (node (lf 50031738724379) (lf 13422788680) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974297) (lf 119311307415701) (lf 1851570)) (node (lf 123705863954585) (lf 12819325103) (lf 53332555767885) (lf 3227943))) (node (node (node (lf 1286277) (lf 15704342533) (lf 1286277) (lf 1286277)) (lf 4094009387) (lf 1646665) (lf 15772442787)) (node (node (lf 99516071190675) (lf 98966247473176) (lf 99516071190675) (lf 99516071190675)) (lf 12550824083) (lf 7449747535) (lf 15906726093)) (node (node (lf 2214830107) (lf 128657893703776) (lf 2214830107) (lf 2214830107)) (lf 279256166205636650) (lf 15101272277) (lf 8523726942)) (node (lf 15235063971) (lf 12819341497) (lf 123709890928797) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (lf 98967590576260) (lf 6644392003) (lf 14967070927)) (node (node (lf 1695879) (lf 13422362631) (lf 1695879) (lf 1695879)) (lf 3288719399) (lf 8560262142083443769480) (lf 1071984270166999206)) (node (node (lf 10268893331) (lf 136351522422836) (lf 10268893331) (lf 10268893331)) (lf 1499191) (lf 12396644407632502292496) (lf 17114718415)) (node (lf 8117414157133615939732) (lf 33539064504365) (lf 9150593986187708924056) (lf 3211529))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (lf 1035927981061849222) (lf 5704884293) (lf 53332488618016)) (node (node (lf 1812111379) (lf 17046683655) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 981897982156300482) (lf 495455339820105802)) (node (node (lf 119307280507029) (lf 123157785346106) (lf 119307280507029) (lf 119307280507029)) (lf 1515577) (lf 1744981) (lf 15638077617)) (node (lf 14966579355) (lf 851282596235411612) (lf 120960977551514) (lf 3277077))) (node (node (node (lf 900799099506311300) (lf 12482723845) (lf 900799099506311300) (lf 900799099506311300)) (lf 102815948431523) (lf 12027736546106338197510) (lf 843875)) (node (node (lf 46730922074131) (lf 15033171985) (lf 46730922074131) (lf 46730922074131)) (lf 3691405347) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 10404369013426501156891) (lf 126458065109076) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614297241) (lf 120960776315028) (lf 16712007864)) (node (lf 15100813469) (lf 12819292319) (lf 68725987057693) (lf 3309867))) (node (node (node (lf 1679517) (lf 1015813) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 360328107062231048) (lf 6644342821)) (node (node (lf 117110136283283) (lf 116558433779736) (lf 117110136283283) (lf 117110136283283)) (lf 33538661834789) (lf 7449731143) (lf 69826438324327)) (node (node (lf 2214830101) (lf 128658296356966) (lf 2214830101) (lf 2214830101)) (lf 279255615845777434) (lf 15101272265) (lf 17114710238)) (node (lf 12013887651) (lf 12685025441) (lf 1826911) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (lf 3691372583) (lf 13624729795) (lf 140202699612319)) (node (node (lf 927837191354318982) (lf 14630469639) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243499) (lf 58829979607107) (lf 16712016103)) (node (node (lf 100615985488019) (lf 109963377180726) (lf 100615985488019) (lf 100615985488019)) (lf 279253966913945622) (lf 15101206735) (lf 131407411994799)) (node (lf 2080595991) (lf 68723570860061) (lf 423388948615282762) (lf 3244301))) (node (node (node (lf 73735) (lf 1089543) (lf 73735) (lf 73735)) (lf 26390829498376) (lf 117111747289283) (lf 123710025113761)) (node (node (lf 3422740499) (lf 12080021521) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 5167996997) (lf 131407546245347)) (node (node (lf 119309428007061) (lf 12483264570) (lf 119309428007061) (lf 119309428007061)) (lf 3825655833) (lf 51132995510293) (lf 130857723101360)) (node (lf 8191210140627843104918) (lf 69823216705591) (lf 53332555817037) (lf 3162395))) (node (node (node (lf 237573) (lf 14227767301) (lf 237573) (lf 237573)) (lf 129204361715875) (lf 13893181639) (lf 7181492323)) (node (node (lf 46731190542357) (lf 15704342545) (lf 46731190542357) (lf 46731190542357)) (lf 12282405043) (lf 14832738501) (lf 8389501035)) (node (node (lf 120409073885339) (lf 139652204838996) (lf 120409073885339) (lf 120409073885339)) (lf 16711622809) (lf 14967054487) (lf 136904768684216)) (node (lf 2617548835) (lf 105015911309487) (lf 105181121531399715726917660) (lf 3309873))) (node (node (node (lf 385041) (lf 139271) (lf 385041) (lf 385041)) (lf 11879686315) (lf 128106595147973) (lf 6577225764)) (node (node (lf 117110136348821) (lf 128653061865496) (lf 117110136348821) (lf 117110136348821)) (lf 270246767524986916) (lf 16040730831) (lf 69826438324271)) (node (node (lf 6241361941) (lf 136355146301546) (lf 6241361941) (lf 6241361941)) (lf 103916399648923) (lf 14564270233) (lf 140203706269886)) (node (lf 3020202019) (lf 104466222612640) (lf 69825498701855) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (lf 368677) (lf 4765294659) (lf 123710025195727)) (node (node (lf 647199) (lf 10201653272) (lf 647199) (lf 647199)) (lf 12685025453) (lf 128107668906181) (lf 56631426072614)) (node (node (lf 1237015) (lf 102266661453876) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 16040714439) (lf 16040943847)) (node (node (lf 14832345243) (lf 17046683772) (lf 14832345243) (lf 14832345243)) (lf 102816351084699) (lf 136903762026697) (lf 3219847))) (node (node (node (lf 873787397950718084) (lf 3342701) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811120685952352403462) (lf 46734143692867) (lf 53332690051105)) (node (node (lf 663569) (lf 15436144742) (lf 663569) (lf 663569)) (lf 11879702699) (lf 120410282221763) (lf 1925227)) (node (node (lf 252219172996694036) (lf 128655075131446) (lf 252219172996694036) (lf 252219172996694036)) (lf 100617327796375) (lf 8265082710607389065360) (lf 9372022478413690945710)) (node (lf 6375858207) (lf 12685107381) (lf 122610379350219) (lf 3211535))) (node (node (node (lf 1237127) (lf 1187973) (lf 1237127) (lf 1237127)) (lf 58827831877675) (lf 954875284410613892) (lf 1013431976714764496)) (node (node (lf 12013707411) (lf 12483436602) (lf 12013707411) (lf 12013707411)) (lf 1450157) (lf 7315529805) (lf 130307900137643)) (node (node (lf 7969822190145161576584) (lf 126457259802696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119897) (lf 50583239688212) (lf 679987)) (node (lf 10625756950164884652048) (lf 11732412989545260630046) (lf 51133398294557) (lf 3211553))) (node (node (node (lf 1286289) (lf 15033475168) (lf 1286289) (lf 1286289)) (lf 1417261) (lf 15503777987) (lf 15504007363)) (node (node (lf 83418980840616371454885892) (lf 1187964) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282388643) (lf 5436465227) (lf 8389501005)) (node (node (lf 837756402579759250) (lf 14630748250) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487979) (lf 14497136790) (lf 68726725247036)) (node (lf 3615787041520735256611) (lf 140200551833775) (lf 121510733455565) (lf 3244351)))) (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (lf 94569074278532) (lf 5033746499) (lf 15101321375)) (node (node (lf 1695889) (lf 12214919222) (lf 1695889) (lf 1695889)) (lf 15906349229) (lf 7969930299079227113608) (lf 128108608413863)) (node (node (lf 10256524826167014998022) (lf 123157382692916) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 828761849185206420) (lf 53331750412361) (lf 17114718439)) (node (lf 12684861589) (lf 846779546229620890) (lf 123709622395033) (lf 3326211))) (node (node (node (lf 303109) (lf 3309935) (lf 303109) (lf 303109)) (lf 127005875364007) (lf 46734412161093) (lf 53332622934048)) (node (node (lf 1712273) (lf 16644104312) (lf 1712273) (lf 1712273)) (lf 11745452199) (lf 129206509461699) (lf 59930565173291)) (node (node (lf 88520954929301) (lf 109963645616186) (lf 88520954929301) (lf 88520954929301)) (lf 828762948696850582) (lf 6107586627) (lf 16040730801)) (node (lf 14966595743) (lf 103916399665309) (lf 122060556427466) (lf 3326223))) (node (node (node (lf 4899151881) (lf 12080685108) (lf 4899151881) (lf 4899151881)) (lf 10994736881380318609451) (lf 56630151028807) (lf 1013431976446263456)) (node (node (lf 801725406134829203) (lf 14228267092) (lf 801725406134829203) (lf 801725406134829203)) (lf 3557187619) (lf 14027432139) (lf 129207851638955)) (node (node (lf 50031738740763) (lf 139651399532616) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297269) (lf 121510330671253) (lf 2039929)) (node (lf 15100813471) (lf 12819325087) (lf 68725987057749) (lf 3309863))) (node (node (node (lf 1417349) (lf 15704563818) (lf 1417349) (lf 1417349)) (lf 7315234859) (lf 40136939708425) (lf 1053968771877191842)) (node (node (lf 117108257235091) (lf 100065759117336) (lf 117108257235091) (lf 117108257235091)) (lf 6863008549520194945170) (lf 6375989323) (lf 15906726061)) (node (node (lf 1946378261) (lf 136354475212896) (lf 1946378261) (lf 1946378261)) (lf 279256166205636634) (lf 14564368585) (lf 8523726910)) (node (lf 11476983971) (lf 12819341489) (lf 1008927827197264028) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 13356277955) (lf 17114587355)) (node (node (lf 1433759) (lf 13422878792) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 8560262142083443753096) (lf 1044962122311188646)) (node (node (lf 100615985504407) (lf 12080611380) (lf 100615985504407) (lf 100615985504407)) (lf 30239992635415) (lf 114912858317001) (lf 17114718383)) (node (lf 1302559) (lf 33539064504349) (lf 1794139) (lf 3227913))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (lf 1035927981531652230) (lf 97926090784102505085681668) (lf 123710025212065)) (node (node (lf 3422724115) (lf 17046757502) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 1053955576194228418) (lf 495455339820105770)) (node (node (lf 88520954929289) (lf 126456320278586) (lf 88520954929289) (lf 88520954929289)) (lf 3825655861) (lf 51132995625029) (lf 130857723298000)) (node (lf 12819095703) (lf 1564735) (lf 122060489179290) (lf 3162391))) (node (node (node (lf 237585) (lf 12483338298) (lf 237585) (lf 237585)) (lf 129204227498147) (lf 113812943986883) (lf 876643)) (node (node (lf 46731190509587) (lf 15033573472) (lf 46731190509587) (lf 46731190509587)) (lf 3691405331) (lf 14027432133) (lf 1062978719843958954)) (node (node (lf 102815008792731) (lf 128657088397396) (lf 102815008792731) (lf 102815008792731)) (lf 12416622745) (lf 118761551593620) (lf 16711876792)) (node (lf 15100813465) (lf 17114325175) (lf 68725718556749) (lf 3178801))) (node (node (node (lf 1679533) (lf 1089660) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 40136872591368) (lf 7315431461)) (node (node (lf 99516339658901) (lf 119856968712216) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834773) (lf 7449862223) (lf 61030076833871)) (node (node (lf 4093911069) (lf 136354877866086) (lf 4093911069) (lf 4093911069)) (lf 105016045559987) (lf 16711950553) (lf 17114710206)) (node (lf 15235113123) (lf 12416589985) (lf 69825498701915) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (lf 6912598055) (lf 15235342531) (lf 17114587343)) (node (node (lf 1187857) (lf 14630838362) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 12175256455500821782594) (lf 15638257865)) (node (node (lf 12282159251) (lf 116560447045686) (lf 12282159251) (lf 12282159251)) (lf 252231819058266134) (lf 123709085556937) (lf 140203773485263)) (node (lf 4228112411) (lf 68723570810925) (lf 423388948615282714) (lf 3260685))) (node (node (node (lf 188423) (lf 1106053) (lf 188423) (lf 188423)) (lf 30788876009480) (lf 117111747322053) (lf 123709890961617)) (node (node (lf 5570224147) (lf 12080783412) (lf 5570224147) (lf 5570224147)) (lf 1369121227842879504) (lf 6241755211) (lf 131407546245323)) (node (node (lf 6789122479188201341064) (lf 139650460008506) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639543) (lf 50583239802948) (lf 130857454665904)) (node (lf 1318945) (lf 69823216705583) (lf 68725987057755) (lf 3195163))) (node (node (node (lf 368669) (lf 14228168788) (lf 368669) (lf 368669)) (lf 129205167055019) (lf 127007486189767) (lf 6913024067)) (node (node (lf 46732801155093) (lf 15704662122) (lf 46732801155093) (lf 46732801155093)) (lf 12550840499) (lf 15906480325) (lf 7315742797)) (node (node (lf 102815008776339) (lf 123159932829786) (lf 102815008776339) (lf 102815008776339)) (lf 1116994424628740248) (lf 14966907031) (lf 68726792364093)) (node (lf 2885984291) (lf 105015911309471) (lf 105181121531399715324264476) (lf 3178813))) (node (node (node (lf 647185) (lf 1187847) (lf 647185) (lf 647185)) (lf 11611234469) (lf 119311039013063) (lf 7248314404)) (node (node (lf 6641530511650192507012) (lf 136349643374616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 270246767524986900) (lf 13893198023) (lf 69826438291535)) (node (node (lf 6241624093) (lf 15704490090) (lf 6241624093) (lf 6241624093)) (lf 103916399583387) (lf 16711884953) (lf 140203706269886)) (node (lf 3557072931) (lf 104466222547104) (lf 69825364451407) (lf 3195211))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (lf 434213) (lf 5033730115) (lf 123710025195679)) (node (node (lf 9961593105864873607174) (lf 12080021511) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906250925) (lf 128107668971721) (lf 60480052314150)) (node (node (lf 30238247673875) (lf 109963242962996) (lf 30238247673875) (lf 30238247673875)) (lf 6936804533563976614036) (lf 16040845519) (lf 17114718443)) (node (lf 10805813397) (lf 855787295844221098) (lf 119311307448473) (lf 3227907))) (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 100617059360931) (lf 4899512387) (lf 53332689952801)) (node (node (lf 1187977) (lf 15704342535) (lf 1187977) (lf 1187977)) (lf 11879702695) (lf 129206375243971) (lf 61030211084363)) (node (node (lf 252215324504653832) (lf 136351656640566) (lf 252215324504653832) (lf 252215324504653832)) (lf 105015642742935) (lf 6107603027) (lf 16040960233)) (node (lf 10805829787) (lf 12685107373) (lf 122610379350171) (lf 3244303))) (node (node (node (lf 1368199) (lf 10200743941) (lf 1368199) (lf 1368199)) (lf 58827831861283) (lf 954875284611965060) (lf 8302034753247350751392)) (node (node (lf 10403111059) (lf 13422362641) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 6241755205) (lf 131407411962059)) (node (node (lf 7969822190145161560200) (lf 128656283091016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639513) (lf 121510599237829) (lf 6577340466)) (node (lf 10805829789) (lf 11732696719070832476190) (lf 68725718605901) (lf 3277089))) (node (node (node (lf 1417361) (lf 15435874309) (lf 1417361) (lf 1417361)) (lf 3288703019) (lf 15503843527) (lf 15504007331)) (node (node (lf 83418980840616371656237060) (lf 17046683665) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 12282388627) (lf 5436465223) (lf 8389500973)) (node (node (lf 981871590655615122) (lf 139652607492186) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576115755) (lf 122060287819926) (lf 2089087)) (node (lf 11208532131) (lf 140200551833759) (lf 121510733455517) (lf 3277119)))) (node (node (node (node (lf 548899) (lf 3277139) (lf 548899) (lf 548899)) (lf 98967120789636) (lf 5570617411) (lf 140202833862863)) (node (node (lf 1302663) (lf 12482723847) (lf 1302663) (lf 1302663)) (lf 8707709976289488486564) (lf 8560226109437932765320) (lf 131407143297191)) (node (node (lf 10256632915856606773254) (lf 126455917625396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 846776247694688404) (lf 53331750395977) (lf 16040911055)) (node (lf 14832345237) (lf 855786745484361882) (lf 136904298930329) (lf 3350935))) (node (node (node (lf 565253) (lf 3342703) (lf 565253) (lf 565253)) (lf 819750800901554310) (lf 5167980613) (lf 436900847076114464)) (node (node (lf 1204243) (lf 1015815) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 129207314800843) (lf 61030076801099)) (node (node (lf 84122774184073) (lf 116560715481146) (lf 84122774184073) (lf 84122774184073)) (lf 855785096552431766) (lf 6107586579) (lf 15906709713)) (node (lf 10671579287) (lf 12685058221) (lf 122060556427418) (lf 3195157))) (node (node (node (lf 79791760533807327459983364) (lf 12214255621) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082665643) (lf 56630151012419) (lf 1013430876934635680)) (node (node (lf 1220629) (lf 14630469649) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 13758980293) (lf 1071986469458690250)) (node (node (lf 10404224882845128286226) (lf 119860995244116) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416639129) (lf 120960776315076) (lf 136904835801273)) (node (lf 10805813401) (lf 17114325179) (lf 53332555767837) (lf 3162411))) (node (node (node (lf 1679493) (lf 16643981317) (lf 1679493) (lf 1679493)) (lf 3288703013) (lf 44535120453641) (lf 7315677253)) (node (node (lf 99516339626131) (lf 102264782405656) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 7449731147) (lf 130307833036972)) (node (node (lf 4093878299) (lf 15033401440) (lf 4093878299) (lf 4093878299)) (lf 279256166205571098) (lf 16711885013) (lf 8523595838)) (node (lf 12013854883) (lf 12819243169) (lf 995415378645057692) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3162463) (lf 1597573) (lf 1597573)) (lf 3691307043) (lf 13624713411) (lf 14967070879)) (node (node (lf 1695903) (lf 14227767303) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 10671562903) (lf 139650057355316) (lf 10671562903) (lf 10671562903)) (lf 34638307581975) (lf 14027448525) (lf 140203773485287)) (node (lf 4228128799) (lf 68723570860085) (lf 52233044189211) (lf 3178765))) (node (node (node (lf 1613957) (lf 57349) (lf 1613957) (lf 1613957)) (lf 252227969962246152) (lf 112713432342723) (lf 123710025179345)) (node (node (lf 5570207763) (lf 10200743953) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 1053962173263995074) (lf 486447590205374506)) (node (node (lf 119309428007063) (lf 128655343566906) (lf 119309428007063) (lf 119309428007063)) (lf 31339772813337) (lf 51132995624981) (lf 130857723297968)) (node (lf 14966579351) (lf 34638576148527) (lf 1810525) (lf 3211543))) (node (node (node (lf 368657) (lf 13422362629) (lf 368657) (lf 368657)) (lf 129205167038635) (lf 13490512067) (lf 811075)) (node (node (lf 46732801122323) (lf 15435874321) (lf 46732801122323) (lf 46732801122323)) (lf 3959840803) (lf 14832771277) (lf 1071985919098699946)) (node (node (lf 120407194837147) (lf 136353669906516) (lf 120407194837147) (lf 120407194837147)) (lf 16711622837) (lf 120960574849172) (lf 136904768684216)) (node (lf 8264866511433774596240) (lf 17114325167) (lf 68725718556701) (lf 3211569))) (node (node (node (lf 918828892453732484) (lf 17046683653) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315234853) (lf 43985364631560) (lf 7248560196)) (node (node (lf 117108525703317) (lf 123155503644696) (lf 117108525703317) (lf 117108525703317)) (lf 29140480991253) (lf 14027448523) (lf 61030076833839)) (node (node (lf 6241394717) (lf 15436054630) (lf 6241394717) (lf 6241394717)) (lf 105016045559963) (lf 15101272217) (lf 17114579134)) (node (lf 8338730055520019054755) (lf 855787295642878112) (lf 53332690034719) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (lf 6912663591) (lf 15235375299) (lf 17114587295)) (node (node (lf 139273) (lf 15033171975) (lf 139273) (lf 139273)) (lf 4228243495) (lf 12175328513094859710530) (lf 136904835915977)) (node (node (lf 12282224791) (lf 119858981978166) (lf 12282224791) (lf 12282224791)) (lf 279253966913847318) (lf 14027432137) (lf 140203773485231)) (node (lf 6375596059) (lf 68723570810909) (lf 423388948615217178) (lf 3293453))) (node (node (node (lf 319495) (lf 139269) (lf 319495) (lf 319495)) (lf 30789547114504) (lf 7822338331541218279556) (lf 123709890961569)) (node (node (lf 3025491222364862709779) (lf 12214255633) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879702701) (lf 7315497035) (lf 131407546245291)) (node (node (lf 7969714099905612644488) (lf 116561655005256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136281) (lf 50583239802900) (lf 129757943038128)) (node (lf 53328528793625) (lf 69823216705567) (lf 53332555816989) (lf 3244315))) (node (node (node (lf 630813) (lf 14630469637) (lf 630813) (lf 630813)) (lf 129205167022243) (lf 15503794375) (lf 6913024035)) (node (node (lf 46732801187861) (lf 16643981329) (lf 46732801187861) (lf 46732801187861)) (lf 12148170915) (lf 15906611405) (lf 7315742765)) (node (node (lf 120407194820755) (lf 126458467762266) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 14899937478) (lf 8389492828)) (node (lf 2886000675) (lf 140200551866551) (lf 123709890978005) (lf 3277117))) (node (node (node (lf 253959) (lf 1105937) (lf 253959) (lf 253959)) (lf 12684992683) (lf 128107668906183) (lf 1892455)) (node (node (lf 7822122132367603810436) (lf 10201563160) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 252230719546621972) (lf 14966972619) (lf 69826438291503)) (node (node (lf 10805813403) (lf 139653681234026) (lf 10805813403) (lf 10805813403)) (lf 105015911276715) (lf 123709622493385) (lf 3162371)) (node (lf 303139) (lf 104465954111648) (lf 69825364451359) (lf 3244363))))) (node (node (node (node (node (lf 548871) (lf 3211601) (lf 548871) (lf 548871)) (lf 3557138469) (lf 5570601027) (lf 15101321423)) (node (node (lf 1302673) (lf 12080701492) (lf 1302673) (lf 1302673)) (lf 12684992677) (lf 128107132035209) (lf 128108608643271)) (node (node (lf 30238650343447) (lf 116560312827956) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163571364) (lf 8781650092566125297862) (lf 16040943823)) (node (lf 12684894365) (lf 855787295844221082) (lf 136903762026649) (lf 3252619))) (node (node (node (lf 73733) (lf 3244399) (lf 73733) (lf 73733)) (lf 127005338427555) (lf 46734412128323) (lf 53332555735073)) (node (node (lf 1319057) (lf 15704580202) (lf 1319057) (lf 1319057)) (lf 12819243183) (lf 129207314784459) (lf 61030211084331)) (node (node (lf 252219172996694024) (lf 12214829110) (lf 252219172996694024) (lf 252219172996694024)) (lf 855785096552530086) (lf 5704933443) (lf 16040960209)) (node (lf 10805829783) (lf 12685107357) (lf 121510733373595) (lf 3260687))) (node (node (node (lf 1630343) (lf 10201636888) (lf 1630343) (lf 1630343)) (lf 10994520702001000833058) (lf 1630279) (lf 1013431976714764448)) (node (node (lf 12013723795) (lf 13422960712) (lf 12013723795) (lf 12013723795)) (lf 3691421747) (lf 7315497029) (lf 131407411962027)) (node (node (lf 1269787) (lf 136352864600136) (lf 1269787) (lf 1269787)) (lf 12416639157) (lf 121510599237781) (lf 1859763)) (node (lf 10805829785) (lf 12819325111) (lf 68725718605853) (lf 3211559))) (node (node (node (lf 1679505) (lf 15436128358) (lf 1679505) (lf 1679505)) (lf 3020251173) (lf 8486430125394151096454) (lf 15772442819)) (node (node (lf 86321931657363) (lf 17046839422) (lf 86321931657363) (lf 86321931657363)) (lf 12550824099) (lf 6376005711) (lf 13429788191944845393964)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 34638576115739) (lf 14899789974) (lf 69826438225983)) (node (lf 11476967587) (lf 9371806279240076607646) (lf 123709890928845) (lf 3309887)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 810742502000967812) (lf 5570650179) (lf 140202833862815)) (node (node (lf 1433735) (lf 12483354682) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 8560262138234951729288) (lf 1071984270166999238)) (node (node (lf 100615582834835) (lf 128654940913716) (lf 100615582834835) (lf 100615582834835)) (lf 846777897163456660) (lf 12396576851988690042896) (lf 16040911023)) (node (lf 14832607389) (lf 1548349) (lf 136903761928345) (lf 3178761))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (lf 1035923583015338118) (lf 5704851525) (lf 53332622835744)) (node (node (lf 1543675923) (lf 1106044) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 129207314768067) (lf 61030076801067)) (node (node (lf 101715094462613) (lf 119859250413626) (lf 101715094462613) (lf 101715094462613)) (lf 855784546461073558) (lf 12470404363979179180050) (lf 15906709681)) (node (lf 12819095707) (lf 12685058205) (lf 999920078253801626) (lf 3227925))) (node (node (node (lf 684626317392527492) (lf 12214902838) (lf 684626317392527492) (lf 684626317392527492)) (lf 129204361732267) (lf 12027628456416746422278) (lf 1859683)) (node (node (lf 29138736029715) (lf 14630920282) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 14832738507) (lf 1071986469458690218)) (node (node (lf 10404368998033204142098) (lf 123159530176596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622839) (lf 990910679573102740) (lf 16712007896)) (node (lf 123705863938201) (lf 12819292335) (lf 68725987057741) (lf 3244331))) (node (node (node (lf 1417373) (lf 16644087928) (lf 1417373) (lf 1417373)) (lf 4094042157) (lf 43985364631620) (lf 7315677221)) (node (node (lf 117108525670547) (lf 109961363914776) (lf 117108525670547) (lf 117108525670547)) (lf 31339638579237) (lf 6375989319) (lf 1957999)) (node (node (lf 6241361947) (lf 139653010145376) (lf 6241361947) (lf 6241361947)) (lf 270248416591036442) (lf 14564368537) (lf 140203773386943)) (node (lf 15235080355) (lf 12685090993) (lf 1008927826794610844) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (lf 6912532515) (lf 15235326147) (lf 140202699612367)) (node (node (lf 1695919) (lf 14228185172) (lf 1695919) (lf 1695919)) (lf 3154468903) (lf 58829979623499) (lf 1071983720075411622)) (node (node (lf 12282175639) (lf 102266795671606) (lf 12282175639) (lf 12282175639)) (lf 279253966913945638) (lf 14027448521) (lf 131407411994831)) (node (lf 6375612447) (lf 68723570860077) (lf 51133398278171) (lf 3195149))) (node (node (node (lf 1105927) (lf 1105925) (lf 1105927) (lf 1105927)) (lf 30789547114532) (lf 117111478853827) (lf 123710025179297)) (node (node (lf 1812127763) (lf 10201735192) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 1679437) (lf 495454789460115498)) (node (node (lf 88520954912905) (lf 136351925076026) (lf 88520954912905) (lf 88520954912905)) (lf 66524279136309) (lf 46734814781461) (lf 1071986469257216176)) (node (lf 14966841503) (lf 34638576148511) (lf 53332555817045) (lf 3227927))) (node (node (node (lf 630801) (lf 13422862408) (lf 630801) (lf 630801)) (lf 102816082649251) (lf 127007083520195) (lf 811043)) (node (node (lf 29139004497941) (lf 15436226662) (lf 29139004497941) (lf 29139004497941)) (lf 3959840787) (lf 15906513101) (lf 1941613)) (node (node (lf 102814874558611) (lf 14228095060) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280857) (lf 14967054535) (lf 136904768684216)) (node (lf 1335331) (lf 17114325151) (lf 105180088500219139439820828) (lf 3244337))) (node (node (node (lf 253969) (lf 17046741118) (lf 253969) (lf 253969)) (lf 7315365933) (lf 43985364615176) (lf 7248560164)) (node (node (lf 117110136316053) (lf 126454038577176) (lf 117110136316053) (lf 117110136316053)) (lf 33538661720085) (lf 14966989007) (lf 69826438324303)) (node (node (lf 4093878293) (lf 139653412798566) (lf 4093878293) (lf 4093878293)) (lf 103916399648939) (lf 16711885001) (lf 140203706269886)) (node (lf 1351717) (lf 104466222612656) (lf 69825498701903) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3195245) (lf 1597587) (lf 1597587)) (lf 56628540137507) (lf 1017924579749298371) (lf 9371954918371161129118)) (node (node (lf 270353) (lf 15033491552) (lf 270353) (lf 270353)) (lf 7449468967) (lf 120410416455883) (lf 16712016073)) (node (node (lf 6715326495144419672198) (lf 123157516910646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 279253416822489110) (lf 15101206733) (lf 140203773452495)) (node (lf 4228112407) (lf 11658617006051033448476) (lf 414381199000682522) (lf 3326221))) (node (node (node (lf 581639) (lf 1187845) (lf 581639) (lf 581639)) (lf 30789547098120) (lf 918844288368394372) (lf 123709890896033)) (node (node (lf 10134659219) (lf 12215001142) (lf 10134659219) (lf 10134659219)) (lf 11879702701) (lf 5436448837) (lf 130307900334283)) (node (node (lf 7969822190145161576596) (lf 119860189937736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825639449) (lf 46734747664404) (lf 811091)) (node (lf 53328528777241) (lf 69823216672815) (lf 51133398294605) (lf 3277083))) (node (node (node (lf 630829) (lf 14630821978) (lf 630829) (lf 630829)) (lf 837765199746654370) (lf 13893165251) (lf 7181459523)) (node (node (lf 83417800140907063963435012) (lf 16644186232) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12148170899) (lf 8707854109071898132676) (lf 68726792478797)) (node (node (lf 120409073901723) (lf 128657491050586) (lf 120409073901723) (lf 120409073901723)) (lf 34638710399019) (lf 122060287819926) (lf 8389492796)) (node (lf 6644097059) (lf 140200551866543) (lf 123709890977997) (lf 3309885))) (node (node (node (lf 647175) (lf 1187975) (lf 647175) (lf 647175)) (lf 15906218155) (lf 128106595147913) (lf 60480052543558)) (node (node (lf 7822230220957683957892) (lf 139648178307096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 270245118056103956) (lf 16040714443) (lf 13503516619794991923246)) (node (node (lf 10537361557) (lf 16644014200) (lf 10537361557) (lf 10537361557)) (lf 105015911276699) (lf 136904298930389) (lf 3187075)) (node (lf 3557072931) (lf 103366442483872) (lf 12913153249393756454942) (lf 3260747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158a4c2c0f70aa5 0x10543664987822e 0x1e8c0424989882e 0x1e0441987a29317) (w 0x8844c6c00f010a 0x12a420f498f843e 0x264e21789409323 0x1daa4cac45d0ab9)) (q (w 0xe8c1c349978772 0x185c2d5499985b6 0x267634189669337 0x267e3d088311009) (w 0x1843be88310f29 0x3744d1c00f1343 0x199c25786d2934b 0x26a63be800e934f))) (q (q (w 0x26ae03087830f2d 0x15e42b149ad8f46 0xa2c2688074935f 0x26824d8c6cf0daa) (w 0x3a4d0c00f040e 0x19843a449b38f02 0x264e4c9894e936b 0xe1a4dbc21d062d)) (q (w 0x5842d649b98796 0x26f606682fc9377 0x1dc24dfc0cd0a79 0x108420f49c18e22) (w 0x271621086789387 0x26235bc6530d6d 0x1b6435849c7856a 0x1c0c36a49c98ca6)))) (q (q (q (w 0x273612e86d49397 0x15824e3c503138d 0x195400749cf8ada 0x1d24e8c7830f02) (w 0x194433b49d3875a 0x275e217867893ab 0x2766163833305f9 0x276e164839505f1)) (q (w 0x277622e85770ac5 0x277e23984e508ed 0xcaa4f0c6990e9d 0x277a4f1c2d90696) (w 0x11ca4efc02d004e 0x1e943c387f508a2 0x15ac2b14787810a 0x279e292853e93cb))) (q (q (w 0x8fa3fac82f0fe9 0x1d424f4c02b004e 0x1cfc33c49eb86aa 0x1441a878693db) (w 0x1641e802d004e 0x1e1e1aa82fd1091 0x1d4a4f7c45d13c9 0xa417e49f1869e)) (q (w 0x27d616489f38056 0x27de34d870b0d29 0x1f224fcc34f0ea1 0xb8c01147c9905e) (w 0x27ee41b802505ca 0xac4fec6510cf1 0x112c33f49ff805a 0x280e4ff88649403))))) (q (q (q (q (w 0x159a502c5bb0ec1 0x12bc2d94a078c26 0x282e30a85669413 0x283601580270475) (w 0x1582507c9f31091 0x284e2b48a118c12 0x285616c83470651 0x1db250bc5f10ac1)) (q (w 0xf344cc4a198be6 0x287616382fc9437 0x1db250fc02b0052 0xa44f34a218be2) (w 0xb2417e49e7805a 0x28962b687529447 0x1d3a513c9e710b1 0x1c2c3b94a298ae6))) (q (q (w 0x28b62e585429457 0x16ca517c4390a99 0xca2518c611095a 0xca2519c2d90696) (w 0x20cc3dd4a3585c2 0x2140a787a30f77 0x28e616d8386946f 0x28ee3b684f30ed5)) (q (w 0x15823dcc8310f71 0x10ec2a64a3d9442 0x290634f874e947f 0xac01487870ea5) (w 0x290e30085608f0f 0x1da2522c9e710ba 0xd543a94a478be2 0x13a627487689493)))) (q (q (q (w 0x1d4a525c5f70c5e 0xac404c4a4d8696 0x294637e876a949f 0x2152529c45d0d1d) (w 0x1c7c3b84a5588e2 0x28d61e38a3494af 0x19fa52cc6510d05 0xf4c50a4a5b8ca2)) (q (w 0x297e37d876894bb 0x119a530c1610719 0xb1c3c34a638826 0x292442489f1109a) (w 0x150c2e588708f0f 0x15b442c802d0052 0x1e1c532c57310c2 0x299419887528f0f))) (q (q (w 0x5842d947878f0e 0x299e3a386ce94cb 0x2162534c39506d5 0x1eaa522ca13148a) (w 0x29523c6c0850f1a 0x15842b3856b088e 0x1894311854310b2 0xb401480270be2)) (q (w 0xb6c1d183068c4b 0xb40148a2c8f57 0x295616d89b4945b 0x1924223850908e1) (w 0x150c42a85b50ace 0xae411a44718ae2 0xee442883a307f6 0xac01383b3062a)))))) (q (q (q (q (q (w 0x21642b48a3c94d7 0x1dfc40a85ff13ce 0x189443081c30f82 0x29ac3b5876d09e6) (w 0x4a40dd8059107a 0x21b419e8103020e 0x212401380290f0e 0x283410c8004902b)) (q (w 0x21944f7885513be 0xcf4516885913fe 0x9c2388a44800b 0x2164304802d0052) (w 0x6ec00288611426 0xcf401480270252 0x41c40a887510e2 0x16081878710da))) (q (q (w 0x1f02238c4e709d1 0x4340e187b31062 0x1db409481a10c4a 0xa40138001106a) (w 0x21d41d98059107a 0x40c4248a1507a6 0x21b41a28005109a 0xd0c50f40018f0e)) (q (w 0x2832002c78710da 0xb141e3832f0426 0xa44fa82fd10a2 0x1442683430056) (w 0x40c3c3886d0002 0x1e9c41487e48003 0x1dc2002c0850786 0x84c19540598e0a)))) (q (q (q (w 0xd5e1ab875289d3 0xcaa312c6d910d1 0x84c34b47878452 0x1f9637787688f67) (w 0x159240ac70d0d1d 0x1daa42ac60708b2 0x11642b14a0d8dde 0x1cf41548732945b)) (q (w 0x287e19b8a1e8553 0x158a51ec69b0d21 0x181c3214a4588ba 0x29b62b7856294d7) (w 0x192a537c73f13ad 0xf4c3ba4a718b16 0xf54389877894e7 0x69c0d983fa8ef3))) (q (q (w 0x158423d856694eb 0x29de025812888f7 0x1c3c39d4a79867e 0x29f626c844294f7) (w 0x1a3c349870f0459 0x10f253fc02108c6 0x119440a443d89b2 0x1c3c1138690902b)) (q (w 0x31e063811e9503 0x2a0e0f283210615 0x2a1620a84cd0885 0x20aa3fcc8310ff1) (w 0x21437f87a91032 0x2a262178674950f 0xff2545c0db05f5 0x1d72546c8bf07a6))))) (q (q (q (q (w 0xe3c1fd4a8f8db2 0x1dfc4d44a918766 0x2a4e2d588ce9353 0x234c54ac5cb0eb9) (w 0x2a6606d853c952f 0xfea54dca89118d 0x17cc5494a9d879a 0x1e540304a938be2)) (q (w 0x2a861e98772953f 0x2a32551c0d705f5 0x2a9605480a7066e 0x231c217856d1195) (w 0x26b40424aa78aee 0x1e0c21489b2935b 0x1e0641987808f07 0x268a4d9c5d10eb9))) (q (q (w 0x20fc04d80d101b2 0x1b643af4aa990f6 0x2ab636c88e29557 0x236c3298aa70cea) (w 0xc3c16f80fc954f 0x2abe0318843060e 0x194c36d84310ce9 0xb7416f80229563)) (q (w 0x149c29489a29567 0x231c54488ca956b 0x234a55bc5790ade 0x231c3b185710b96) (w 0x232c5578a89071e 0x4140074aaf956e 0xb643be8125117e 0x1554183877f019a)))) (q (q (q (w 0x1842da838f0f2a 0x10944d9875d0ebe 0x231c469804b085a 0xd14557856b0ad2) (w 0x19d42108ab7116e 0x20fc04d88e30db2 0x7dc46d865310f6 0x81445d81fd0406)) (q (w 0x22fa4d9caa711be 0x1df40078347020a 0x3343ca81250efe 0x16d42e8855500c2) (w 0x21ec41f809b0eba 0x874341477d8662 0x16d421085548eff 0x238c36c875d0cea))) (q (q (w 0x1df23cac8db0ca6 0x1d7433a84c5084a 0x152447186530db2 0x231c02588db0f2a) (w 0x22ec2b488d30ad6 0x15c454b477d916e 0x238c36c8a89118e 0x236c329877d1196)) (q (w 0x26cc0fe8203040a 0x81445d89b306a6 0x1e5621686748efb 0x1a024d9c34707fd) (w 0xb641834aa78de2 0x15dc4634aaf8696 0x2ae63298676956f 0x1a4a55dc4b30b65))))))) (q (q (q (q (q (q (w 0x8a434b4abd8452 0x2b060de862e957f 0x19fa561c3b30ed9 0x7a43a44ac58dde) (w 0x2b26217853a958f 0x22ea565c20505f9 0x8144fe4acd86aa 0x2b461028300959f)) (q (w 0x2a32569c38f0ec1 0x2a40538331067a 0x106c20b848c951b 0x7400f866a95ab) (w 0x2b66163874495af 0x2b6e328821f0d01 0x22dc56ec1170285 0x2b8633086cc95bf))) (q (q (w 0x294198834315bd 0xd340a14adf814e 0x81433d4ae3822e 0x2b9e10282f895cb) (w 0x1944574c21d0d01 0x2bb606d82fc95d7 0x1ce4577c6d70ce9 0x1a6439d4af1885e)) (q (w 0x2bd62bd835695e7 0x2b9a363c6c70719 0x18242f54af78592 0x2be6033861300c6) (w 0x154a57dc20513a9 0x14b43a24afd8842 0x2c0608b8a6c95ff 0x2b1257ec0cd15f9)))) (q (q (q (w 0xb841c24ac5888e 0x2c1616382f89607 0x19fa4e6c6691399 0xf1c4614b078cb2) (w 0x2c2e1ca87609613 0x15bc586c0f70289 0xcdc19e88bb116e 0x2c3e05380a50662)) (q (w 0x1db41d98ad307f5 0x1dfa588c0a9014e 0x1b5c39c477f8ca2 0x17c42da8b109627) (w 0x2be657c88e311ce 0x1ce2588c6d70eb9 0x236a58ac8db0e0a 0x2c663828b17951e))) (q (q (w 0x2c6e3668747070d 0xf4c58ec34f07f9 0x1d8258fc0a9014e 0xe0c2d94b218b6a) (w 0xc62591c4af134e 0x7c43a44b258206 0x7c0b08aba964f 0x2ca61e687749577)) (q (w 0x1db2595c3b30631 0x1bc43b44b2d8772 0x2cc616c8748965f 0x1e9c41487c50381) (w 0x1e940424b33810a 0x2cd62928ac88f4b 0x22fa59bc2df0e91 0x8ea56fcb0f15be))))) (q (q (q (q (w 0x1c0c46d4b0f8096 0x2a436b86d90e6e 0x29c3254b398156 0x19443a24b3b8156) (w 0x2c965928560967b 0x1daa59fc70b0ee1 0x10bc2374b418766 0x2d1621785429687)) (q (w 0x1dc25a3c6ef0d9d 0x47c2b34b498e2a 0x58a5a5c01f08c6 0xecc1fd4b4d8192) (w 0x2d46365838c969f 0x16d458c8af90ee1 0x5cc3154b5391c6 0x1bbc5a7876a96ab))) (q (q (w 0x1d8436b838f0e72 0x2ac05480a70eba 0x239c47185b5169f 0x15ac4ca4b5396a6) (w 0x2d662b689f096af 0x276606d820513b1 0x1d22583c6f1160d 0x21fc5594b5b85c2)) (q (w 0xf741974ab39086 0x2d7e16482f896bb 0x15525b0c69b1671 0x12ca5b1c031006a) (w 0x20c43d04b65882a 0x194432989708f43 0x2da60d9856696cf 0x1dd25b5c56d0e9d)))) (q (q (q (w 0x135439c4b6d8c3a 0x2dc62b6855096df 0x2dce16482c7122d 0x154a5bac5771481) (w 0x1dca5bbc031006a 0x2dee3898b7987aa 0x1dca5bec61b1381 0x14ea5bfc71307be)) (q (w 0x1145274b818a4a 0x2e0e3288a88949f 0xca25c2c4d70a45 0x3f25c3c3d10226) (w 0x2e2618583070316 0x1d8255ec6651579 0xcba5aac5d116aa 0xee41b54b8b8452))) (q (q (w 0x19542194b8d859e 0x1fc25c7c6770cf6 0x6044d847f19062 0x1a024d8c38d070a) (w 0x148439d4b918ca2 0x2e56255841e9727 0x1d7a5cbc45f0ab9 0x57c0dc4b99871e)) (q (w 0x5f40ea4b9b8396 0x11542ae4b9d834a 0x2e862f8855c973f 0xe125d1c2db0709) (w 0x17cc3b44ba584ba 0x143c4cf8084974f 0x2ea63778a46933f 0xe1c1c482e704c1)))))) (q (q (q (q (q (w 0x2eb638a877a9757 0x18aa5d7c27b0709 0x16ec3ae4bb18b6a 0x2ed613083849767) (w 0x2ede0f681eb0709 0x3fa107c1e7041d 0xc5a5dcc0c102fe 0x1fb25ddc2930522)) (q (w 0x299c1c247ed905e 0x1d14206844e94cf 0x15925dec6510cfe 0x3a5dfc103088e) (w 0x15ec3a947818f02 0x1cd426b873a9783 0x2f0e2dd894c89af 0x1e7603088190f39))) (q (q (w 0x1d845e2c17905f5 0xe7417d4bc7873a 0x198434b4bc981ae 0x2f362fc876c9797) (w 0xa7c18b4bcf8782 0x173c0304bd18542 0x1d7c3ae839d0736 0x2f561ce876097a7)) (q (w 0x18243ba4bd78ba2 0x1e863d0808497b3 0xe125edc1790ec1 0x1bac03a4bdd84aa) (w 0x6c41c34bdf8dd2 0x1b8436f806097c3 0x1e8c419879717a6 0x1e5e5eb86f7010a)))) (q (q (q (w 0x16c23d1c17d07f1 0x12b42834bd38d86 0x1cd427c873c97c7 0x2f96232869689f3) (w 0x2a125f3c4ad0da5 0x13345b24a85806a 0x2ee60188bb896cb 0x8325cec0a71739)) (q (w 0xcc105420d8066 0x111601a84448417 0x110a21fc035087d 0x1141174443806a) (w 0x8c60228230845f 0x402108c0330421 0x11411641018062 0x8ce0228232845b))) (q (q (w 0x271a08fc043023d 0x29c0ea49c7808e 0x13e020804e83ab 0x3f207fc03101fd) (w 0xc407d40fd8062 0x148e055852281f7 0x1102028c04100a1 0x11c2334441806a)) (q (w 0x31e02180c688cf 0x10f253ec03514f9 0x11c531443d806a 0x2e160558b8494c7) (w 0x83a5f4c3550f55 0xa406f420f84f6 0x143e051850e81bf 0x392288c0a30a21))))) (q (q (q (q (w 0x9c02640e58052 0x10ce0168432809b 0x113a228c03f08a1 0xf4111444f807e) (w 0x43601d810c8447 0x382071c02901c5 0x27c0e140e18052 0x70604f81c08387)) (q (w 0xaea4e5c6611395 0xec08542bb8142 0x2a961988aa48217 0x2e1a540c6651501) (w 0xb8c5c54b87869a 0x2a0e1718a829717 0x263a5a5c01b1695 0x6c53f498f807a))) (q (q (w 0x1e163c2800e94ff 0x3a3c4c789001d 0x1e6c030400f8f16 0x1e663cc80608f17) (w 0x212030c79f00c1 0x1ea4042479b8f4e 0x14be406852e810b 0x1f823cfc8310f99)) (q (w 0x20cc3d647a79062 0x1eb641987fa8f53 0x1e4a3e6c833103d 0x20bc3d74793905e) (w 0x1ede41787b68f5f 0x1ffa3c2c82f0f09 0x20a43c447e19052 0x1e2e414878a8f13)))) (q (q (q (w 0x20023cdc8290f35 0x206404247fb9032 0x3e3f4800e810b 0x8a030c7e900c1) (w 0x24401140438086 0x1fa641b80228123 0x8a01bc0370045 0x11401140418082)) (q (w 0x11e0238022808b 0x8a046c08d0045 0x21f4011408f811e 0x200643f80228fff) (w 0x8a406c89b0045 0x228c0114819911e 0x20a64418022903f 0x8a417c8870045))) (q (q (w 0x229c01148319126 0x20de45980229067 0x8a43ec8ab0045 0x22bc011487f913e) (w 0x221e44580229107 0x262011c8970045 0x6404c4017802e 0x6e00d80988033)) (q (w 0x13204cc83b0131 0x13a026c09d0072 0xbc028404f805e 0x83e019820e80a3) (w 0xda3f4c0250fd1 0xbc02040379072 0x1ffe42087fe8083 0x262400c8431001)))))))) (q (q (q (q (q (q (q (w 0x217c40640999086 0x20664298818901b 0x20a240fc867103d 0x212c4174829908e) (w 0x20c642b8830905f 0x20da419c86b1065 0x21bc43e483790ee 0x210e431887e9077)) (q (w 0x221a42fc8731105 0x216c0114873909e 0x21f63318a7e8047 0x1b5243fc20313a9) (w 0x107a13fc6cd04fe 0xa1c1054883895e 0x3c4143c30b0612 0x179413f8074910f))) (q (q (w 0x154c2a884d90b46 0x223e10289da9117 0x224e02380450d2d 0x225e0198031061d) (w 0x221a44dc07102c5 0x210a443c01d05be 0x1b3a44fc80d0b76 0x46c19448a384f2)) (q (w 0x154c0c6854c914f 0x22ac2f5854c9157 0x7c425886d4915f 0x4c17548b38042) (w 0x58c2d842eb8022 0x29fe052805093b7 0xc2418782dd0415 0x1d240f4830697d7)))) (q (q (q (w 0x198c3474bed85ba 0x2fc621d848a97df 0x1d225f9c6670e91 0x2fde3348bf585ba) (w 0x2fe601980310615 0x2fee4bb877f1251 0x20cc5fec6530ce9 0x300636c867497ff)) (q (w 0x2ff44be4c0396ce 0x301e0d88162980b 0x3014604c6d912f9 0x25a42dd895e980b) (w 0x2a9e32c8aa69817 0x303602380430ac5 0x1b403485eb16c5 0x140427e841e981f))) (q (q (w 0x304e34d868e9823 0x13f436a827f04bd 0x2f7c3664c15812e 0x9745ef86ce982f) (w 0x306e11386969833 0x187a60ec1ab03a9 0x8fa60fc08b010e 0x248a610c3450096)) (q (w 0x10542d84c238db2 0xcec1a288ea984b 0x3e41d78308984f 0x26c612e89b09853) (w 0x30ae606841b0ac5 0x30b627b85010921 0x30be30d861d0035 0x30c64b585bb12c1))))) (q (q (q (q (w 0xc5a127c24f0da1 0xd044804c33859e 0x17244d64c358676 0x263261bc62b1496) (w 0x195c31480b109c6 0x14f42cd85990caa 0x262a271c5b70e8a 0x5a42cd4c398f76)) (q (w 0x11c43cd87c50382 0x14942db86290c56 0x30ee06d8aca82d3 0x14ea61ec65112a1) (w 0x31062e48c3f8862 0x3541c889a9153e 0x2d7c32a865701ba 0x310e164874505fa))) (q (q (w 0x70424e87e10f89 0x7043c587c48fc3 0x311e171822e988b 0x532624c7b70f49) (w 0xd643a94c399872 0x8141a08c429897 0x226446689611887 0x644064c4d90ba)) (q (w 0x233e467801b002e 0x18ba2c7c58f0ea5 0x1d3a627c0a3013e 0xcfc0704c518d3a) (w 0xbfc5af80af18a7 0x16f42dc8a9f0722 0x1ebc3cc45b98592 0x315e2c38c4a98ab)))) (q (q (q (w 0x31662c383510ea5 0x1ec262dc6990ea1 0x194c3a247898f12 0xef41dd89ac98bb) (w 0x1b6c36e839318bf 0x31863b687690dee 0x19dc4c586db1355 0x31961dc831898c7)) (q (w 0x249a3acc3590eb1 0x27e44804c67965a 0x1fe454f4c69965a 0x8745534c6b893a) (w 0x49c10085b898db 0x1ea42de86271356 0xe4410082f88b73 0x1ea608b83288c4f))) (q (q (w 0x294c28281b50c3d 0x18a2637cb5713de 0x85c4c64c718a1a 0x7043184c738436) (w 0x31de295874498eb 0x45c2b04c798cbe 0xbf263ec56f18f7 0x1ce257ec67915fa)) (q (w 0x22844d64c7f8586 0x31845af4c8191aa 0x81432983410cee 0x1d4c1a78c6698c3) (w 0x320e4bf8c678ada 0x258a642c56d13c1 0x320e6418c878be6 0x208e37380611045)))))) (q (q (q (q (q (w 0x2bec33c84c7189e 0x166a644c2050ca2 0x154457e85b50e7e 0x16e2645c2fd019a) (w 0x18ac4c587a10a1a 0xfec0dd8a4b0c5e 0x25240258c210572 0x14c42b7856b11fa)) (q (w 0xb2417c838f13ea 0x16e647088ad0682 0x19e44c584c71355 0x194457d8a5f13eb) (w 0x16e46454c8d840a 0xef41dd836112c6 0xb2417c876d0766 0x320c64382050682))) (q (q (w 0x14b43c245b99306 0x25b42dc89129907 0x322e08b813e8b73 0x323e29285b71591) (w 0x26a2648c57b1895 0x2a62649c5270a52 0x30ea64ac5b70a4a 0xd3c5e04c97867e)) (q (w 0x325449388fd1783 0x258c4bf85f3165a 0x3743f04c9992ae 0x1c03f86ad0972) (w 0x166429d853d0c56 0x16dc64a81690e8a 0x313c3b482c90a4a 0x1e3b683bb077a)))) (q (q (q (w 0x5a639f85370cf1 0x81462686ad85fa 0x1f861a0874b0592 0x189a003c957000e) (w 0x31361a086278592 0x32562e685c91355 0x1c2f987e11299 0x23fa003c5b91932)) (q (w 0x16dc2928a991922 0x310c4c047e192b2 0x25644b285250fc2 0x1c43a88b111ca) (w 0x15ec47a40078b72 0x1f86198833f0ea6 0xbf406d8c9111e9 0x253c10287e10592))) (q (q (w 0x1a3a621c5b9000e 0x16fc61f4c998e06 0x3544d48a9f1937 0xbf432a865701ba) (w 0xb241028745189a 0x14944688861113a 0x256c621896b0682 0x1e2dc8007129e)) (q (w 0x166a621cac91209 0xd9c2714c9d86ce 0x166c3b6814b0776 0x24242db85250be6) (w 0x242c42488851172 0x16e40038915120e 0x33419882fa800f 0xd9e2b68b710ea6))))) (q (q (q (q (w 0x23c2271c4fd16c9 0xcc419f87530af6 0x28de14d8a368b73 0x23f2633cc6712ad) (w 0xccc19f892718b2 0xd3c6328926993f 0x40c3a98c9f0592 0x319c2f8856d139e)) (q (w 0x318a633c9571306 0x27d2631c6530df2 0x8143288afb0dfa 0x327e231869693eb) (w 0x9fc36a825f0456 0xb8c172885f095e 0x32244ba86610e92 0x2bdc630839312f6))) (q (q (w 0x21c447088ad06ba 0x249c3b486ef189a 0x31864bf8341165a 0x1434644c04b08ed) (w 0x328e10982369943 0x25245de8b5712e9 0x31f415d88fd1842 0x1e843c687d30fee)) (q (w 0x1dac4cb83bb124e 0x8ea3fbc8e1115a 0x217c02584630f66 0x31f417182e511fa) (w 0x2a1a3d9cb571292 0x1d243d9892717a2 0x27d44bd89750cc2 0xe4c3fb86ef18c6)))) (q (q (q (w 0x22b4164820515ee 0xd04626887111c2 0x17dc2fc85f112fe 0x1fde025823c8f67) (w 0x1ece63087b312ad 0x2ef600d80170089 0x260a630c1ab07f5 0x1ece0038c670f66)) (q (w 0xb241c980dd05f5 0x19a412986ce98cf 0x329e06d8b44994b 0x3142654cc91108d) (w 0x10bc33d4cab8aee 0x32be64888f8995b 0x3254658c4710c51 0x32ce3e087c30f42))) (q (q (w 0xc645e88c490215 0x149c213853a9893 0x14a406a853c884f 0x32542138785196b) (w 0x1e843d2898b153e 0x324c2188a9e996f 0x1d1265cc53d0a86 0xa7c11b44098812)) (q (w 0x29bc29d4cbb852a 0x28411f4a6f885e 0xaec11a4cbd813a 0xdc428681dd009a) (w 0x32540e0814f0c62 0x1f043e98a9f0f76 0x32dc3d0898b0f1e 0x1db42fc85f71976))))))) (q (q (q (q (q (q (w 0x189c63389f30ed6 0xb2417e80db01aa 0x32cc0e08c36997f 0x32ce217853e986f) (w 0x330611484651779 0x296a522c5791489 0x18445de4cc3888e 0x331666082290ace)) (q (w 0x78a663c1171489 0x45c65b832d0426 0x30dc49385f7069a 0xef41dc83bb06be) (w 0x22b41648cbf0766 0x319c090887111c2 0x132664c73f0c4e 0xae411a853b0856))) (q (q (w 0x33243a283f703be 0xd341d982c9071e 0x1e3c65b83b9124e 0x262c64a87a1153e) (w 0xef46338c370bee 0x4841028cbf0776 0x21c44708627115a 0x285a0efc20516be)) (q (w 0x32444bf42358206 0x77e2c981de942f 0x77e0ef8341142d 0x288a50bc1eb04bd) (w 0x288e102833f01b6 0x30de29385290f01 0x260c0ef8a2311f9 0x25a2003c0070f66)))) (q (q (q (w 0x1c4b641df8de2 0x1ece1a687a8800f 0x1e0a4e8c65713a1 0x27443a2867905aa) (w 0x288e22e85668f07 0x262a65bc69b14a5 0x109c3c04cbf8f5a 0x19444eb4427953e)) (q (w 0x332e21784729993 0x10a454f80d30f01 0x30dc29e853b0862 0x34e3d0898b192a) (w 0x244a64ac653121d 0x109c4c54007800e 0x17dc65844278f42 0x33362e58b0a9963))) (q (q (w 0x197c0a7824906dd 0x1e143a287b90f3e 0x35429a8a9f0f32 0x319c17d84c903f6) (w 0x2c2c3af8c4d16be 0x25ac1a082c9072a 0x333444e886111a2 0x197e1dd83bd0b26)) (q (w 0x333e37286e31345 0x23d2668c69f0ead 0xb241ca8c911516 0x1c32f8ccd0fc2) (w 0x1abe35782488cbf 0x25ac669c34115ed 0x189c54f4cd5872a 0x1e8458585d30baa))))) (q (q (q (q (w 0x218444e87e11476 0xda23f0ccd511a2 0x1dac16483950536 0xdaa3f0c7e119ab) (w 0x1db41648395033a 0x1c32f8ccd0fc2 0x197c666896e8cbf 0x15bc47d465f800e)) (q (w 0x45c0a047e192aa 0x3366253852299af 0xa401380010249 0x1aae35582488003) (w 0x11c42e78c450c5d 0x31f2622c5f71962 0x104c0224cdb8be2 0xcb417182e50a9a))) (q (q (w 0x337608b832914da 0xcfc47d886f0662 0xd043f0834112aa 0xecc58585b5067e) (w 0x223c1a083b9124a 0x25ca3f0c0070cbe 0xb0c39e4cdf8de2 0x26ac622898a99c3)) (q (w 0x338e2dc888e988b 0xcfc5ac8c5711d5 0x223c3f08ce30772 0x33723f0c65f000e) (w 0x173c6384cdd8ade 0xe54669895498e3 0x315662a80e099c7 0x189c4d58cd51315)))) (q (q (q (w 0x17dc2fc8b0b0b9e 0x232442c876d17ae 0x16e667185b9112a 0x49a313ca1f1099) (w 0x336c47d4a1f8206 0x20ea66aca25124a 0x24c1194cdb8032 0x33543b6423383ea)) (q (w 0xcc41998341067e 0x1c3f085b9111e 0x1e2c40845b98cbe 0x315c47a45d78bae) (w 0x223c1a0833f12d6 0x197c00385b9129e 0x67c0ca81268b73 0x335644780068fc3))) (q (q (w 0x6660cc80b7029d 0x24a44c08c5911fd 0x33541998341067e 0x16e632f85b912b2) (w 0x200c0308879001d 0x16ec585465f893a 0x3336666894d19c7 0x16561b585950ed9)) (q (w 0x2f0a672cc311615 0x16e46724bc38b96 0x339666a8341000e 0x338c48e8c5911e5) (w 0x16e40038ccd19ca 0x16e666a833f0666 0x247c4b58bc111e9 0xcfc1a083330b72)))))) (q (q (q (q (q (w 0x1b8c4d545b999aa 0x33361dd8c599316 0x22e44428849077a 0x7f455a853a99c7) (w 0x3396537842f0dc6 0x31143e084c318e9 0x32da3e0ccb10f42 0x262c37e890d0cc2)) (q (w 0x33944d5890f120a 0x221442486e30db2 0x336263ac6ef1172 0x1b34399881514a6) (w 0x1db42fc8c7499b3 0xe5c1cc8ce30ed6 0x172c3b0875d1962 0x1a6466c4c759216))) (q (q (w 0x1be4486890f0cc2 0x212462c86ef0dfa 0x17e436b88b9110a 0x20ba66cc90b0bee) (w 0x22ec00b801b0032 0x3396265852299c7 0x1d741cb839919b1 0x2f443e04cd98ec2)) (q (w 0x240461a82cf132e 0x21242f885f918fa 0x339e47488b9110a 0x1db41de83bb0f81) (w 0x1d741cb839919ce 0x2214424890b0ec2 0x244463a89071172 0xb3c1dc8b2499cf)))) (q (q (q (w 0x15bc63e8901186a 0x1b943af4b258be2 0x26ac675c39719d3 0xecc1a68cdc99db) (w 0x2c94596876d1202 0x241c4258ce70b6a 0x2c96474891118ea 0x22e444288491999)) (q (w 0x2412666c5f70bf2 0x243411e8b570096 0x337614a86fd053e 0xe64666876b18b2) (w 0x21243b0875d072e 0x17c41a288b9110a 0x262a62cc5f70bf2 0x21241dd8ccd99da))) (q (q (w 0x3372673c8b9110a 0xb5c0a74cdd868a 0x1d7c135836906da 0x262c3dd89ab072e) (w 0x1744673876b19ba 0x17e42fb8c590b9e 0x22e444288490be2 0x130c4d6436d8b26)) (q (w 0x1d743148cb1072e 0x1db41dd83bd0ec2 0x12bc0ae808c98b3 0x4742d585ad1716) (w 0xfec1608ce30c2a 0x155c4454cdd9096 0x1854671822b0d2e 0x16b433088bb1096))))) (q (q (q (q (w 0x9f41d8818b0302 0xe3c3af86d70d9e 0x2434487866119ba 0x292c52f86f70376) (w 0x1db41d9890b09c2 0x333448a87690dde 0xeec62c85b50b9e 0x1db45aa8901077a)) (q (w 0x242c592836d165a 0x241c45c88851092 0x1c1ae891518ea 0x24021b6c5b91222) (w 0x265c445c56d13e2 0x297c4864b2599b2 0x1b8c4d5898b0d32 0x1db463483bd0776))) (q (q (w 0x1d741cb8399164a 0x22e444288490ec2 0x3192592cc75120e 0x1b9443f4c65859e) (w 0x4bc09188e898d3 0x1d4c08180cd0662 0x188c2b689cf16e2 0x11d2666c5b50be2)) (q (w 0x222a66cc47109e2 0x242c5928ccd165a 0x245463a890706da 0x262a1b6c5b9000e) (w 0xda2445c3bd0776 0x2c961cb875f04d6 0x21243b0839918b1 0x17cc2dd88b9110a)))) (q (q (q (w 0x24541b6890b1212 0x18c2003c0070b72 0x2b2a1b6c0a3013e 0xb2456545b9819a) (w 0xb241c98aa298eb 0x111c23a88c49547 0x2f161c98bc4999b 0x205e3cd88170bfd)) (q (w 0xda406a819d146d 0x28de16482fb06d6 0x15425e2c2c91789 0x87461945b98b72) (w 0x17dc2fc89f499bb 0x5fc06080fa99cf 0x33be112832699db 0xf4678c2050475))) (q (q (w 0x8ac34b4cf38072 0x33660258cd899eb 0x33de31784c10c55 0x11ca67cc1b10b61) (w 0x12ec2d04cfb8096 0x27d43b544bb8b36 0x33fe334874899fb 0x33e42d54d0185c6)) (q (w 0x104c23c843e99f3 0x341660385b09a07 0x1aaa683c33f111d 0x15ac2a641e183c2) (w 0x34261ca8cd28d57 0x10fa316c1bb0c59 0x343620a8d0b899a 0x85c3404d0f8a9a))))))))) (q (q (q (q (q (q (q (q (w 0x15e463d4d118cba 0x8ec13682ba9a27 0xe5c3af4d15847a 0xa5414f823c9a2f) (w 0x2d546388a9e9a33 0x33be1718cee9a37 0x174468ec3990ec1 0x1d5634c87549a3f)) (q (w 0x2b724cac5711329 0x2b760e9834d0aea 0x13bc23a4d2191fa 0x1f140e14d2388e2) (w 0x10ac2df853a8f8b 0x3496030880a8b7f 0x349e11d82910575 0x2be43264d29847e))) (q (q (w 0x2be659d80a70156 0x2cee0e9834d07f1 0x1922695c2051979 0x34b605380ab16a6) (w 0x34be30586071779 0x340a698c5dd0aa1 0x34ce5b885530bce 0x191a69ac04b1995)) (q (w 0xd346454d3783a6 0x1a9c3b54c8b83a6 0x15cc4f84d3986d2 0x76c13382489a77) (w 0x99e2ee896283b7 0x48a4e2c9c50a9d 0x1ed43e1810d0386 0x34f639f89c4821b)))) (q (q (q (w 0x88c69fc2bb046d 0x195c3e387d51a83 0x99c69e874513a2 0x31d61a08c7484cf) (w 0x33c17b8c8d04cd 0xb244ab8c75019a 0xd041dd83b9077a 0x255a133c3910726)) (q (w 0x31d406682f7138a 0x16842ce873f0b6a 0xbde3b4836109da 0x125c35a84c90b39) (w 0x7ec0f18c730dfe 0x1cfc296852b0f02 0x317c3c6882d0976 0xb2413382f71116))) (q (q (w 0xe441c983bb077a 0x99e3b4835f06c2 0x3344938c8b11f9 0xee4164820505fa) (w 0x27ca133c2670682 0x22b413382f78682 0x2cec47e42678592 0x99c57b4361924e)) (q (w 0x99e4708341000e 0x17ec44589d115f9 0xbf40668d3112c6 0x32f41b080cf0592) (w 0x22b417b820505fa 0xee41d982c9071e 0x255c1a08af70682 0x3ea133c00704ce))))) (q (q (q (q (w 0x99c4bf42f7817e 0x125e292859a84cf 0x1f5432b86511a81 0x5a43c187450f8e) (w 0x27cc17e8cf301aa 0x12ee1a082c9040a 0x2bdc1dd83b90722 0xd340a247838682)) (q (w 0x147c32649c583a6 0x514290805093e7 0xec40c7818b0c9a 0x74c1a683fd0506) (w 0x99c3c1897e80a3 0x15a425d895684cf 0xeec1dc897f189a 0x27423b88c48977))) (q (q (w 0x12ec13347838146 0x10842a64267800e 0x2bf62bf89f08977 0x1d5c34f8a791291) (w 0x6ec2b980db069e 0xd3c1d9836107f2 0xee44938afd12ae 0x2b9c19f8d2086c3)) (q (w 0xd3c3ab869f14fe 0x249c1b0838f0ae6 0xee4164800704ce 0x158c2808a6284cf) (w 0x29ae28c8a6a86c3 0xd041fc81d311f5 0x341c1334b3b8662 0x31d459d8af698eb)))) (q (q (q (w 0x1c13383950766 0x2cee381869095ef 0x297a645ccd311f5 0x74c0a24c8d8bf6) (w 0x31d40288c8a9a63 0xecc57c8cd3124a 0x99c57b83950772 0x10a028c00706ba)) (q (w 0x322a57bc0190036 0x1c0288d070aea 0x1aaa028c267072a 0x30a44e942678876) (w 0x33c16682fa93a7 0xc6414e831a98eb 0x13bc0d1898a9917 0x198c33288329a0f))) (q (q (w 0x350e0d6811e9a7b 0x351630d871f0ef5 0xbea6a3c3530f55 0x26ac6834d49872a) (w 0x352e201844e9a0f 0xc9a683c03f1a0d 0xb2c3a24d4d8696 0xe6c6744d4f8cae)) (q (w 0x32663308c9899d3 0x31aa4d0c1ff1341 0x104435485fb097a 0x10463a2859b0b3e) (w 0x234c00c80171085 0x354625c843298d7 0x19dc6a9c74105f1 0x193c25d86749aab)))))) (q (q (q (q (q (w 0xe1c13e838c9aaf 0x35660c1838a84fb 0x124a6adc5210921 0x1bc3764d5d8d3e) (w 0x3dc1844d5f80e2 0x358e1038ab89ac3 0x2dda6b2c5690aa1 0x44c09d4d678ada)) (q (w 0x35a6018802f038e 0x1d826b5c4fd0b61 0x10a44d14d6d8b96 0x2dec04c4d6f8862) (w 0x35ce38a87729ae3 0x1d626bac58d1a61 0x1cfc29f4d778af6 0x35ee1628aca9af3))) (q (q (w 0x335a6bec33f1051 0x2b9a66bc031005e 0x2b3c40f4d7f858a 0x5400980110d32) (w 0x32a406d8d7a9b03 0x32a419f8d6710b6 0x195432b89a89953 0x1a4c387822c9af7)) (q (w 0xd544254d838d1e 0x15cc5244d859952 0x361c6b688629b0f 0x54009801110be) (w 0x225c1c78d6710b6 0x32a6654884b1b0a 0x2626c2c33919b9 0x1dd438987110c3a)))) (q (q (q (w 0xf5c04c4d898ee6 0x1dd43b887130e22 0x186c30e8d709b17 0x17c45964d719b16) (w 0xb6c42982d9109e 0x216c2e0880c9b17 0x16d40a38b630b5a 0x4c0088761171a)) (q (w 0xb6c429885f002a 0xb644278897071e 0x362c00a80130022 0x4ea44bcd7110ee) (w 0x81433b413b8366 0x1342e98a6e9b17 0x27444d48791153e 0x33a43a28d4f0caa))) (q (q (w 0x35406e816910be 0x81417e823f01b6 0x210441c80250572 0x540098011058a) (w 0x219c3868be48f23 0x8b404c8317043a 0x206417083c9109e 0xb143a381d319aa)) (q (w 0xffc0d483b30eca 0x225c417879107ee 0x1e460098011002a 0xb143c88c3b1051) (w 0x4400a8897105e 0xe3c57347918026 0x225c41782c50f22 0xd040098011002a))))) (q (q (q (q (w 0x32a441d8897105e 0x1e4600a80130022 0x26255cc2051571 0x1dd41fc87110356) (w 0x20641e68b7f0ee6 0x20bc1c7885f072a 0x4c0088015112e 0x35fa3c8c79110ee)) (q (w 0x20bc654883b0682 0x4c0088015112e 0xf4c17547918f22 0xbae44b8d89079a) (w 0x2f3c11b82191315 0x18f443182051962 0x20e41fb83f90572 0x1daa6bfc5b51082))) (q (q (w 0x35fc1d9837d168e 0x1b8c19b88331356 0x2064170884f0db2 0x1b5c13b838f073a) (w 0x217c3ae87611616 0x15542da82eb10ee 0x20bc3c8802316ee 0xd40188025112e)) (q (w 0x32a441d87471082 0xbae00a80130022 0x308416d8205105d 0x1ce415c82c104be) (w 0x15bc42b85231052 0x1b460784ad0ad6 0x44654883b00d6 0x1b345bb80150026)))) (q (q (q (w 0x15a4035c7470d9e 0x148e5bb876b0dde 0x32c45aa81951359 0xa842b488630c56) (w 0x210441c80250ece 0x48a3c8cb770b6a 0x341c081817302ee 0x20a433f829d0ace)) (q (w 0x15bc328868108ce 0x1c0c383881f0ad6 0xcc4420802500d6 0x54009801105d6) (w 0x1da42b485f116ee 0x1b8c41985230f22 0x1d8436b82770db2 0x5400980110eba))) (q (q (w 0x4442f8b770b6a 0x14ea035c0150026 0x32da291c7450cda 0x72c06347918e06) (w 0x192c2b082d906a6 0xbf429085711096 0xb144eb81691062 0x4c39f82eb0662)) (q (w 0x324a44bc011002a 0x5dc5a3ca9f03fa 0x225c3398543181f 0x9dc37185230c02) (w 0x17b42f7875d0ec2 0x1b4035885b10be 0x210441c8069004a 0x540098011058a))))))) (q (q (q (q (q (q (w 0x14e417e406b8b6a 0x225e572820500db 0x2f44412821d0dfd 0x265c4d584f31866) (w 0x213c1cb8b2d0772 0x212c16d82d910a6 0xb144208025112e 0x14fa654c17b0ba6)) (q (w 0x14cc3a24d7f8ce2 0x194c3ae8bff1b13 0x4c008886b0db2 0x1b945a34d8d802a) (w 0x175429986750cf2 0x210441c80250ba6 0x303c33c4b478e7e 0x210441c80250a86))) (q (q (w 0x8546194c0f8e7e 0x213c1cc83b91972 0x212c16d82d910a6 0x303c339853705fa) (w 0x1d743b086e50dc6 0x210441c8025168e 0x148c3ae4537858a 0x3441a98846968f)) (q (w 0xbe429f89a91096 0x1b94337866d153e 0x210441c80250eb6 0x195c32a8331058a) (w 0x1d7a607c5d50ba6 0x1d145a38c0f1952 0xb146c686a30a6e 0x2d8c42d885f0662)))) (q (q (q (w 0x54009801100d6 0xf5c5b6406b85d6 0x1ac6b8887685d7 0x172c5b1802280d7) (w 0x5400980110b6a 0x2d8e12d86ce8a6f 0x1daa5b6c4ad0131 0xe22607c3bf17a2)) (q (w 0x15ac5bb4ca98d86 0x35ae6b585ac9973 0x1d7a6c6c02f15b9 0x1c8404c4d8f872a) (w 0x14de29b8b0a9b23 0x2a2a6c9c5790ac1 0xef45e64a8b8686 0x36561d18384979b))) (q (q (w 0xc401983550615 0x183c3ba4d9780d6 0x15ac2334d9987ae 0x1f741cf4d9b8ace) (w 0x14dc4314d9d8f16 0x3686202849a9b3f 0x368e18583e90619 0x173c54f82970f41)) (q (w 0xda45e78a3b062e 0xe3c3b08d1f164a 0xcc185830d0662 0x210441c8031004a) (w 0x213c1dc82cf00d6 0xa5e6b8887710a6 0x218c14b8537105d 0x214c00a80130022))))) (q (q (q (q (w 0x211c6ba886e852f 0xbc1988335066e 0xbc69845378062 0x28dc2eb4d318062) (w 0x28ec2ca8bc50992 0x2c2c592876b165a 0x210441c80250ebe 0x14dc1ca83b9059e)) (q (w 0x92229bc62110ee 0x1d7c1b482151a72 0xc4019830d071e 0xb3c1dc8b2500d6) (w 0x2f440d080850fa2 0x2cb451d8319062e 0xb3c42088390ed6 0x15d469843178772))) (q (q (w 0xc5c198833d108e 0x35c429b884b10ee 0x365c4374317909e 0xa5c29b884b062e) (w 0xa5e4298d71109e 0x217a18bc3591a61 0x4c0088015052e 0x14de6b38022852f)) (q (w 0x44009801510bd 0xe843c587dc978b 0x14fc0bd84c51a63 0x36c42080251532) (w 0xecc0a383869b2f 0x36962f9876d0b36 0x124a6d3c5b50aa9 0xd401785210ae2)))) (q (q (q (w 0x36ae2b5854e9b53 0x36b61e081070631 0x26a408280cf0179 0x943a28d4f0caa) (w 0x4f26d7c2c71072 0x74c2c08099035a 0xe1c43184e104b6 0xecc622898b070a)) (q (w 0x26ac05783191916 0x8c26288331352 0x2b9432986570caa 0x443ad8d8b112e) (w 0xbc00a8013004a 0x1ac42088390062 0xe741c782fd19d2 0xcdc10282c705f2))) (q (q (w 0x17742a7402f908e 0x160405a8411101a 0x94008802301c2 0xd401880150026) (w 0x148a208c8471082 0x1046208889782d2 0x3840578c8b0f81 0x20e42088863112e)) (q (w 0x1b8c3cc87af05fa 0xbe41ce88410eba 0xcdc6748025058e 0x1f06058814c8823) (w 0xd743dc802f0822 0xb1c17c839d05fa 0x1d72017c337040a 0x1b8c5728411898a)))))) (q (q (q (q (q (w 0xc640d0876c912f 0x2eec15d4db18782 0x19e420384331842 0x33c0a68daf0e7e) (w 0x1fb46d8802f01b6 0x2a7c3cc87d50f72 0xbe41ce88971356 0x21040128ce905fa)) (q (w 0x81419b82c706ba 0x1da427685a0805f 0x44017885e9777 0x1e82017c0150026) (w 0xe3c5904daf8dee 0x35c401788769643 0x2ffa017c297109e 0x444358d718db2))) (q (q (w 0xc326d9c0150026 0xcc017884b0746 0xbe14b806b0062 0x20ba6dac5730ead) (w 0x21bc5f48db793b2 0x540198297005e 0x36e642780130022 0x333a2c7c3590b1d)) (q (w 0x195c32a80dd01aa 0x8144eb8acb15ca 0x210441c80250666 0xc5a667c42f058e) (w 0x333c42b43178b1a 0x213c6dc88470b1e 0xbc4378be9105e 0x4400a8033052e)))) (q (q (q (w 0xbc43785370026 0x217c0098011002a 0xbe0088013002a 0xa5e3b68a3b102d) (w 0xd401885690a9d 0x213e32a87848b1f 0x1b3a667c25b0da9 0x1c7c6c84db98556)) (q (w 0x36ee277867e9b23 0x14f26dec25b0719 0x20326dfc5250b82 0x17043b04dc19486) (w 0x37162d486d09b87 0x2a226e3c4290a75 0x268a6bcc42f1af2 0x139c28744238846))) (q (q (w 0x139428844e78c62 0xb4c29487449b93 0x37362da875c9b97 0x1d126e7c22f065d) (w 0x84c1974dd1859a 0x3756159822e9ba7 0x290a6ebc2b1045d 0x28d26ecc1170aea)) (q (w 0x37761a68ddb822e 0x377e0ca81970ed9 0x37862d585050d99 0x212a6c6cd8d005d) (w 0x20a41a18de38616 0x4c00880331b1a 0xcc40358031002a 0x37961c78d6c9b1b))))) (q (q (q (q (w 0x4c0088d6d10bd 0x20ba6b6c38f002a 0x1ac01883050682 0x4c00880150066) (w 0x36344318d6d0662 0x2fe60358bf89adb 0x363619f8117108d 0x379e25687070d99)) (q (w 0xbc0358d8d0651 0x541988bf9105e 0x1a6c6c0130022 0x20bc19f8847062e) (w 0x4400a833117f2 0xf1c42987650026 0x36346b6886f005e 0x4c6c88dd4862f))) (q (q (w 0xc9c6b4886f8ee6 0xbc198806b07a6 0x20bc18b88771afa 0x4400a833117f2) (w 0x335c01743178026 0x2fe44178343108e 0x8c6b3883b0662 0x4400a8013062e)) (q (w 0x20bc1a188470ade 0x359c41d833117f2 0x4c00883170046 0x11242394317802a) (w 0x35a628c87329acf 0x26a2274c10309d1 0x20e401282cd0596 0x109432a86789adb)))) (q (q (q (w 0x142415c87369afb 0x84c23782371b1b 0x1c0c64c8691088e 0x193c32988671066) (w 0x2b9433c89fd0dae 0x81400a80130022 0x37562b78cd69b23 0x84c11d804b108e)) (q (w 0xbc38186610d22 0x1c1c6b44de990ae 0xf4c4298099000e 0xbc1e383cf07a2) (w 0x2964235823a9bd7 0x37ac19382131bdb 0xbc0358de9103e 0x4c42b842f0046))) (q (q (w 0x1daa6f5c011002a 0xf4c43b8def8de2 0x37b410983270766 0x33526f6c02f00d6) (w 0x214c04c870d1ad2 0xf1c1e783d107a6 0x26266ac2ed005e 0xae427c83fd034e)) (q (w 0xc9c109822b046e 0x37b44338cd50652 0x1ac36b8deb10d6 0x8141768857005e) (w 0x194c6f4883290d7 0x21ac4ea867710ce 0x8146c8842f0046 0xc5c00a80130022)))))))) (q (q (q (q (q (q (q (w 0xc40198de310ae 0x1d044eb486b80d6 0x360266ac2051596 0x545fc882f085e) (w 0x4429b80130022 0x21ac42b80150026 0xe3c6d387608a6f 0x5442f80350062)) (q (w 0xba01ac0110026 0xd41fc486b9baa 0x1a4194811d03aa 0x15a4435802f00d6) (w 0x367c42f403596ee 0x15a401a83c710a6 0xbc5fc882f16ee 0xd600a80130022))) (q (q (w 0x214e29285c10a75 0x446d98a31101a 0x26442f80150026 0xf1c1e783d102c6) (w 0x4c008802f00d2 0x215c42d842f002a 0x43410389aa90d7 0x14a46ef817513ae)) (q (w 0x14fc09184c90e7e 0x9406d8d790a86 0xc5c01783111082 0xacc6dc410d885e) (w 0xcc0868de296ef 0x21da6c0c06b0062 0x16443108d8117b2 0xca408181171052)))) (q (q (q (w 0x14dc017806b10d6 0x216c00a80130022 0x2f6229bc857006a 0x36c417486b87a6) (w 0x172c6f28b45060a 0x5400980110066 0x21ba5ecc06b0062 0xf4c1948327023a)) (q (w 0x3606017806b10df 0x4c0088bd910bd 0x14946e04bd9802a 0x36c086853f0206) (w 0x10bc00a80130022 0x21dc5ec8de310c6 0x14dc66b88291b02 0xbc03580310066))) (q (q (w 0x216c00a80130022 0xfe201ac857006a 0x36a4431410d973a 0x223c5fc884a8a6f) (w 0x1daa42bcbc5062e 0x1f6415d82950526 0x33a45eb82370f3a 0x21040128205112e)) (q (w 0xcc1d1830490b7 0x14da018c06b0062 0x84c018882f10b6 0x215c40c83c7064e) (w 0x1ac00a80130022 0x2f1401a8317005e 0xce5bb822e8063 0xa9443185210e71))))) (q (q (q (q (w 0x84c117885b0566 0x206436b83c7064e 0x2fe4417888f1b16 0xc434d881f0ca2) (w 0xd418b802f00d6 0x540098011178a 0xc443788768063 0x33f2018c02f00d6)) (q (w 0x940288aa3189a 0x20ec41788411072 0x1d9400a80130022 0xe7406b8300806b) (w 0x944fa86e7060b 0x1bc410289fd098e 0x20e437e898b0f9a 0x33a442f45379082))) (q (q (w 0x215e00a80130022 0x1a043b5821b0009 0x20e401a88570a6e 0x362c01783111082) (w 0x4c0088651105e 0x1c143b94537802a 0x217c36c883310b7 0xf4c00a80130022)) (q (w 0x32e44184863805e 0x49c06d804b0046 0x40c29b8ddf0246 0x8bc04c832f09c2) (w 0xd34414867d00d6 0x19446c5886310ee 0xc5c4478819078e 0xc41a3882f069e)))) (q (q (q (w 0xbc00880150026 0xc8423d86a08a6f 0xb0415b87350e72 0xf1c1a7825b0e12) (w 0x474197447b805e 0x1ac117853710df 0x223c40c83c70cfa 0xc41a3882f062e)) (q (w 0xbc00880150026 0x11ec6e2838c8a6f 0xf1c29b825b0e12 0x223c36c88191066) (w 0x362c36b867d00d6 0xbc1a3882f0ca2 0x5400983170062 0x1db223dcbc50022))) (q (q (w 0x14401a85378bfa 0x540098011105e 0x373a01ac877191a 0x1ac0098093023a) (w 0x163c0114877805e 0x1d842da889f0b82 0x5941c3885f071e 0xd440c83c710ee)) (q (w 0x362c431847b101a 0xd1c1a6882f1052 0x540098011069e 0xc5c017806b00d2) (w 0xd6328867d0062 0x359a034c5c70ec1 0x119c2b3447b8096 0x9dc3ad8d968b1f)))))) (q (q (q (q (q (w 0x1d0c16486770a7a 0x81417e83010e82 0x262431c31701b6 0x304c406845b02be) (w 0x35f420288310b3e 0x19840a3825b1ada 0xe1c1c28a9f0e06 0x1d6c36c839d1066)) (q (w 0x206426383c7178a 0x1d0c16486770cf2 0x1ac42080250e82 0xbc102803510ce) (w 0xe3c00a80130022 0x20340af8b6c8133 0x96c36684950b3e 0xe143818661028e))) (q (q (w 0x1d6c36c8833070e 0x20641c7806b0dae 0x4400a8013111e 0x195444b89a280d7) (w 0xf1c03586770cae 0x20e4012888f1032 0x81401a88671082 0x540098011005e)) (q (w 0x3082035cbc5062e 0x1fb4219804b1a4e 0x20e64d587990faa 0x19dc33c84c7080e) (w 0x35c067806b0e7e 0x2104012809905fa 0xd3c41d820510c6 0x4c0088031005e)))) (q (q (q (w 0x1e42035c317002a 0x2aac41980998cc2 0x35b46be8831178a 0x19dc33c84c7153e) (w 0xc0417c80d70e82 0x2104012820500d6 0x4c01a8867062e 0x4642b8011002a)) (q (w 0x12c6448dc908e5 0x212a00ac8070027 0xbc0188011068e 0x198438c8b628023) (w 0x441a68846804b 0x3352008c02f0062 0x1624628402f81b6 0x7fc16582fc8063))) (q (q (w 0x21cc5ae8818806b 0x10c16282c70592 0x268a035c011008a 0x1e46101831783fa) (w 0x210610d8cbb0d01 0x262c11b82711355 0x21fc18b484798e6 0x2104423431793aa)) (q (w 0xc5e3288791062e 0x211e21884291341 0x212e16c83470655 0x1a5a42bc20b0619) (w 0x2c12431c6610e2a 0x82c1834867866e 0x26860c481d490ef 0x265a551c18507f5))))) (q (q (q (q (w 0x6040b14b058dde 0x442b68c0c96db 0x10c023856696ef 0x136c21f4bc58022) (w 0x63c0c1838897b3 0x1d6008807497f3 0x2f7a5c4c0111711 0x446154bdf8022)) (q (w 0x224e00888929857 0x3032023c011008d 0x440224c0d8022 0x2460088090808b) (w 0x232021c0110085 0x4460b408d8022 0x23e008808e982f 0x30624d8c0111361))) (q (q (w 0x446624c198022 0x2ef60088bbc98a3 0x2bda65cc0111981 0x446974af78022) (w 0x4600889d29983 0x20a221ec4830879 0x22dc00c801b002e 0x3c407c816493a7)) (q (w 0x335e3378d52998b 0x33f66e582d10f09 0x349e016802b0cf5 0x3592697c5210c99) (w 0x6c4394d678bba 0x35b645f8019002e 0x1dd26c0c72116f1 0x5cc4d64d9187ae)))) (q (q (q (w 0x31c4314862b0a16 0xf0c3d38a9e9b2f 0xfda3d3c3950736 0x71403a4d9f8586) (w 0x1e520e2cd9f07f2 0x15f432147958dc6 0x354c33c4da98a42 0x66c0b78c389b67)) (q (w 0x267a0b7c5a10b32 0x32c4314819b0542 0x10c421784970eda 0x16862f98ba70a76) (w 0x141a16ac2d50e89 0x320a61cc70d0c0e 0x63c03a4c838a56 0x15b42a64db989ba))) (q (q (w 0xb9c17488729b83 0xea41d580749b8b 0x375612e86d29b9f 0x378e1958dd70651) (w 0x245c49d8c6d1269 0x342e4c48d0a9bd3 0xc9c1c281eb0415 0x1bc1e38347061e)) (q (w 0x37ac0bf89989bd7 0x1d0417e4deb878e 0x3dc2a84ded8cf2 0x37ce287862e9be3) (w 0x233a6fac2db0e91 0x2edc1164df78b5a 0xb2458488be9bf3 0x18246964b09858e))))))) (q (q (q (q (q (q (w 0x2f6620b8bd89a5b 0x2a7605480a71539 0x2c526fdc417087d 0x2ac05486d70db2) (w 0x19e41028acc962b 0x37ec2a688cb085e 0x193c033869f118e 0x2b363a7875316a6)) (q (w 0x110a6fec1610b61 0x2a4c3b44dff882e 0x1b14473857311a6 0x2b345a986ef0e0a) (w 0x193c05580a915e2 0x2a4c3be89d69527 0x232c55b8acd0c9e 0x2a4e566856d159a))) (q (q (w 0x37ea55bc5c10eb9 0x16ec4694acd80ce 0x22c3098609119e 0x143a700c089010e) (w 0x2c6439c4d259a4a 0x2c6670080ab0152 0x2c6436b8e010eb9 0x31a40ca84269633)) (q (w 0x1db431586fd042e 0x2d5433f868314be 0x37fc2e5848b088e 0x26c41f80671196) (w 0x193c43d80ab014a 0x199c3348801015a 0x1cda213c66111ae 0x279435f86c508f2)))) (q (q (q (w 0x154406080bf0b62 0x234c60f84270a9a 0x20042f880ab0152 0x2c6447386670cd2) (w 0x1da2213c0a71a5e 0x232a60fc5990d4a 0x236c36c8d57152a 0x109e57c88d3084e)) (q (w 0x2b342a68af11195 0x2ac05487690dde 0x2c6447385f10c9e 0x230a213c427118e) (w 0x9cc262838518be 0x19d433b838f02f6 0x1b5c360875d0ebe 0x193c43d809b107e))) (q (q (w 0x236c39c83b30e8e 0x1db452f86ef0de2 0x2ac05488d70ed2 0x2b3658c88e70be2) (w 0x1df4578c6d90ced 0x2b343308b1991b6 0x2c62213c64f084e 0x2bec46b4acd8c9e)) (q (w 0x46c2b34b198cc2 0x380612581e29aaf 0x2a7c3c2879f0596 0x21ec04d883f0f32) (w 0xe745ed83009c07 0x380c10b878497b7 0x20fc04d879910f6 0x22fc05f832a9c07))))) (q (q (q (q (w 0x1a0c465821d0aaa 0x2f6c70184030852 0x81433c88410842 0x1b941178341111e) (w 0x22c6718b190dc6 0x1d1c3278089010e 0x19a440080ad0d46 0x237c33088d70cce)) (q (w 0x36fc6fb4a939526 0xa1c46580cd0182 0x224043808b110e 0x233a58cc4270e8e) (w 0x3c42d688cb1b7e 0x21c04580cd0182 0x2a4a6fbc4270112 0x199c33488011632))) (q (q (w 0x1afc36287389527 0xe3c6e188cf0b56 0x22c465820b061a 0x2a4044808700ca) (w 0x37dc21387470156 0x1afe33386691002 0x1afc2aa856b1bf5 0x19a440080671bee)) (q (w 0x19e2362cacd0cce 0x193c2108b19840a 0x199c3308d9a9bef 0x20042138555017e) (w 0x2b343348df70cce 0x22404386c519c6 0x4e40804d9b8116 0x4e6371875c8203)))) (q (q (q (w 0x37de2bc81110b1d 0x230c6a4c2c91a91 0x36c6df88cf1376 0x366c4658df7116e) (w 0x2a4c19886c519c6 0x198433486671002 0x224043808b159a 0x1ebc06f46c5884e)) (q (w 0x2b363348b169527 0x4442ae841b1002 0x232c2e580a5027a 0x1b1432288d30aa2) (w 0x2c5e21380a70156 0x1b6445d86bf11b5 0x233c292875d1532 0x2b3440080c50b5a))) (q (q (w 0x172c04480870116 0x191446985511196 0x2c5c45b80a70156 0x1b142ae841b0ac2) (w 0x1afc5dc4acd884e 0x233c36c85ad11b6 0x21c04585250eba 0x234c2e585310112)) (q (w 0x29c05586c50c8a 0x33429e8acd084e 0x191446985cb159a 0x109c05380ab0d8a) (w 0x200405f85608c8b 0x19d436c88db0cd2 0x105c2108acd0c9e 0x1914465854d084e)))))) (q (q (q (q (w 0x5841c544278d8a 0x238c5a984268c8b 0x1afe0bd82fa884f 0x119a362c3310635) (w 0x6f43154acd8836 0xc2c05f8b88962f 0x366e25785aa9773 0x2aa26fbcab30e91)) (q (w 0x195432b85d304e6 0x35e43af875d0cf6 0x14fa702c42f1512 0x1cfc32a86571552) (w 0x29c2b88d2e9553 0x2ea439c4e0796a6 0x231c70286d70c92 0x2ac05480a71c0e))) (q (q (w 0x34b44738b5311c6 0xefc3b54ba9916e 0x38161d98a0c9a5b 0x2ac054870b15e5) (w 0xca4623832c95e7 0x174c215853a988f 0x381e2ea87608857 0x2ea65d4857515f1)) (q (w 0x2ea4465856915f1 0x2ea600e816295f3 0x97a704c41908cd 0x224032880102c2) (w 0x7412e816280cb 0x196043806300ca 0x2a3a400c1e50415 0x7dc1834e0b8b76)))) (q (q (q (w 0x194c5558677071e 0x1a6459c4e0d8db2 0x353616c8d4c9673 0x1cec36b869f1535) (w 0x2ac05486ef0e72 0x2d041fe4a9b8ca2 0x30ea707c0a9014e 0x338c45f88b7058e)) (q (w 0xcc41aa834f06b2 0x224043808b1c1e 0x2ce454a4a9b9536 0x234c54d88d711c6) (w 0x324408f4a9b95f2 0x7c07d4b3993e2 0x3244524843f1c1f 0x19c5b8856d1b82))) (q (w 0x2a6c4658b5300c6 0x194433a4a9b96ea 0x234c2e58b4e9c23 0x235a709caf911c6) (w 0x2bae377870315d6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3758301189),(2,193137688850243785514731831302),(3,139653010587707),(7,15089733908562725355524),(8,64382827017342573841105040),(9,12396644404883387613209),(10,14462679741138857394201),(11,927837191354343568),(12,927837191689978000),(13,927848737300267152),(17,954869784503271508),(18,1062978720179380399),(23,382846104259436569),(24,136904701649097),(25,8707921675162345595042),(26,30789882634260),(27,106663500726279),(32,106663500726409),(33,106663500767378),(34,106663836401810),(35,109414427410578),(38,145140366901257),(39,10201727113),(40,76775939941307268674838581),(44,17114685662),(48,15089778950057228369924),(50,8670956109625988178065),(52,68725584134173),(53,9408713264989821378611),(54,28110661563311823107014692),(58,112161730035856),(66,14942214005766452543494),(70,106663500832914),(71,106664373272722),(72,113812473921682),(76,15772475593),(99,819753549076562071),(105,16118613646840965749856204609550336004),(111,10182836931263069331474),(112,10182981046451145187346),(113,10182981059645553156114),(114,10182981059645553180693),(125,810733705035423890),(126,954848893111279762),(127,954862087519248530),(128,8006841792827854389397),(133,1252017190694215698),(134,8264997132317521830040),(143,819742003801809042),(156,8389361741),(157,57732997009081030029770888),(180,46734814511125),(183,127961291594075644193300841144209903845382),(204,1270064574820999191),(224,1297054836638056472),(225,1297089471455674396),(226,7527127369369139798160),(234,1008894837821505688),(237,1342130966160039973),(239,8634085102639039438944),(240,10994750414719189090347),(261,11544076450),(262,12080947362),(263,12080996517),(264,12081004709),(273,10847144912193109418018),(278,100067236438178),(279,126455515504802),(280,126456052375714),(281,569520729095499730035412328607),(282,14496292887),(295,8781713157803979694253),(307,120960574922953),(318,855786745484386458),(319,1071985919098699949),(323,828761849185190036),(331,314465787518850522659967598598),(340,129757943038127),(349,167129056133164),(362,53881573171235),(373,2089119),(379,810733705035440277),(386,4611938249145994944537),(395,140209296686012104765452178156921282412548),(427,136903694655641),(432,8486506695383976550550),(435,9187469457727393538098),(438,6510313489),(516,45084607799346),(520,68726725124165),(529,115708633899865784369771796588578694283268),(531,1859729),(533,562996688169050185),(537,11953868503918762827842),(542,8597178153177540239554),(543,112163609419970),(544,116561655931074),(545,116561924366530),(546,116561924391109),(551,1468216364308684866),(552,1468229558850871362),(563,1035941177416278210),(568,8523489359),(573,463910898357526553),(587,423388948615307290),(605,120960776314949),(619,130857454641328),(625,128657827389637),(627,101553347943871697564270624),(628,828762948695810071),(636,129757943029936),(647,1513254010252525640),(648,1513262256791076940),(657,490942942623186994),(663,14757800629119163580434),(667,69825095778335),(711,8486502186286791016598),(714,38386826277023841251713074),(720,314466089824223028445259628550),(732,8117540287053461626930),(735,409874300838453321),(747,1947341606001797778061369811271684),(786,128651249950725),(787,100063678734341),(790,725132872629583952),(802,8080520683831013228691),(815,17613853160288775911932482322849480708),(853,120960574890180),(854,3136320322089578283044),(855,90069069184355891866329122),(859,60480320782378),(863,3431346628429523165204),(866,833196170989060118),(867,72241988714110318246510746),(938,136904701575352),(940,136904768684185),(956,17114579119),(958,128657424261157),(959,6912786487),(960,14499438098204019703812),(961,13422329873),(962,14647012050793696116740),(963,8523224525002509672598),(964,10219793473103403728900),(965,14794631044877875544068),(966,15089787958356128956422),(968,188186834612586615306801168388),(969,3252489),(970,68726054035529),(971,172884213834883293242057598706275743481860),(972,14610163604140780027908),(973,14794640053176776130566),(974,14942204997467551956996),(975,3186987),(976,14351918195407746891782),(977,855787295642722459),(978,14610172612439680614406),(979,170153812404372038469782069836555776819204),(980,855785096552530073),(981,102816686710948),(982,3219787),(983,3252501),(985,104465887019161),(987,3252503),(988,3186971),(989,3219739),(992,10404224882845128286229),(994,1801492629721169948),(996,3252519),(998,3219821),(1008,283757564930498568),(1010,16040058974),(1012,106663500726277),(1014,3252549),(1016,3187015),(1018,3252551),(1019,328793562345160729),(1020,3187019),(1021,3318091),(1023,106663500726289),(1024,11544092837),(1030,981891382267494490),(1034,127558852821199),(1035,237713202851774099552966148102),(1036,873800593164091450),(1039,1035934577795940454),(1041,307042076882410848209233641476),(1044,873787398353469464),(1047,873797294629208116),(1048,900826588974825544),(1049,1053948976305422442),(1051,1144020968852832382),(1052,1349309432015453745030999177829166941229678596),(1053,1116999371088609400),(1056,463924641447403556),(1057,1008912980031717472),(1059,1724175668055445663579429754945540),(1061,100617462005910),(1063,14647160669581399343108),(1065,68725584339012),(1066,1013428677307342998),(1067,6936791021115424391316),(1069,17114685630),(1071,106663500726396),(1073,1148547113099509926),(1075,544968543952085028),(1077,17114603703),(1079,855784546461073567),(1081,873798394140835894),(1083,6936804533563976679586),(1086,127558852567222),(1087,7248601133),(1089,8670987648569087393987),(1091,117110337872019),(1093,118479416146543790858043398),(1095,68723436617781),(1097,8781690634857503539346),(1099,8389238837),(1101,923340188796805266),(1103,67707889552622769098694749),(1105,8781713157805590323373),(1107,855785096552530067),(1109,118761551593629),(1111,8265123248502197551300),(1113,589330491430653589614870552739),(1127,981897980142665818),(1218,972894630655205529),(1219,118760544854169),(1220,1071986469458452675),(1221,14462598659850004201478),(1222,1582191371073917402547305542893572),(1223,2089281327771555914135819929124868),(1224,8338914723447854104771),(1225,1008922878186094661),(1226,127008694321353),(1227,69826370822199),(1228,104466155479194),(1229,1148538865957069002),(1230,8486511134105437519910),(1231,200569863221943473470368251910),(1232,1008927823371681944),(1233,1541626551262151142884897198227460),(1234,115708633757849303062952939926953771712516),(1235,1062978719374139562),(1236,14351864145614343290884),(1237,14499483139698522718212),(1238,1582216129875072045039775274549252),(1239,110514207400086),(1240,589330491430527478378198753424),(1241,846777347407741088),(1242,15772475570),(1243,463904850238169138),(1244,846779546229530778),(1245,999920078253678739),(1246,671067134360961060),(1247,81919790981202),(1248,17114579151),(1249,1017924579749290053),(1250,8302007711304393064584),(1251,1076469725167599760),(1252,68726859587658),(1253,129208120066218),(1254,1071985917487964323),(1255,136904097570966),(1256,1769969080590188548),(1257,927837191354384408),(1258,7248601124),(1259,53881774612516),(1260,46732935602201),(1261,66499000662538279307149458),(1262,136904701452438),(1263,5302198277),(1264,16711999704),(1265,1121496924677259414),(1266,117111478861974),(1267,6107602949),(1268,3758489605),(1269,16712007861),(1270,5570592804),(1271,127007888842902),(1272,16711876791),(1273,1013430876934611104),(1274,172881887523559578989271972383456850132996),(1275,1148544912062988454),(1276,16712007863),(1277,106664910282757),(1278,6912770084),(1279,843781),(1280,495452590436900937),(1281,1884165),(1282,68725987041340),(1283,140202431004822),(1284,1058467972921188506),(1285,120409812099222),(1286,16040058942),(1287,98959805005829),(1288,140202833805462),(1289,140202833780886),(1290,104465887043734),(1291,837765199746654375),(1292,69825498669118),(1293,140200283381914),(1294,252231819259576340),(1295,680074332206211080),(1296,14966317118),(1297,127008492822678),(1298,16711852216),(1299,14227824645),(1300,16712007905),(1301,17114652862),(1302,118761148981398),(1303,990910679573176515),(1304,129207314800794),(1305,1121500773102297238),(1306,102816686727318),(1307,10140227016895845920811819837317568344313110331398),(1308,855787295844245658),(1309,8523472958),(1310,1071983720075436198),(1311,990910679573176521),(1312,16711876809),(1313,123709756735638),(1314,127007083143318),(1315,14966317166),(1316,16711876789),(1317,69825498570784),(1318,136903694672053),(1319,927846537807249552),(1320,69825901084719),(1321,1071984270166999241),(1322,129208119943349),(1323,140203236507855),(1324,6912786470),(1325,7382818886),(1326,140200014946454),(1327,69825901346895),(1328,8080529691030267969683),(1329,1035941177416278213),(1330,999919527357014163),(1331,71939794188723605458084010),(1332,4611965274043435073562),(1333,123709823844559),(1334,117111277166742),(1335,50583239729188),(1336,8302034746649273958553),(1337,17114579127),(1338,103365905473687),(1339,328793561271312404),(1340,328791912003870740),(1341,1044962121103048879),(1342,121510263562434),(1343,1638537),(1344,127558852403363),(1345,6752323574330410852500),(1346,14228742341),(1347,274854729019061305799199555590),(1348,59380205264969),(1349,4464494904794943995929),(1350,1148497627693129753),(1351,8389484636),(1352,96767761178685),(1353,14646948997100780822546),(1354,68726725288021),(1355,1008886039513497685),(1356,414377900465627161),(1357,16711295103),(1358,140200350539921),(1359,14315015698961427202052),(1360,17114710199),(1361,855787295105851541),(1362,1148497627693129781),(1363,69826169856038),(1364,43827213799204656406429721),(1365,8389484604),(1366,9731678315),(1367,1121499673590669476),(1368,7181344845),(1369,106664776065169),(1370,1724210337328127398455371941068804),(1371,68726725238869),(1372,7248633909),(1373,70730351788226115544768659),(1374,1044962120432017571),(1375,8781690634857772146851),(1376,436900846270406681),(1377,12818833502),(1378,131404995027042),(1379,11946729635),(1380,50583239802953),(1381,30789882757140),(1382,1035952722691031239),(1383,6912770101),(1384,32989107363860),(1385,12684599388),(1386,8560311681679344820360),(1387,128658297348243),(1388,53881573138485),(1389,60480052191267),(1390,123707340300424),(1391,7969952786285869867061),(1392,1071986469458731210),(1393,972878135564640392),(1394,7248314421),(1395,32989107363890),(1396,60480052543543),(1397,131407411290167),(1398,3136198723250170396697),(1399,15905603652),(1400,68726658187300),(1401,140204444541073),(1402,16711590041),(1403,7600842271575050961040),(1404,1843345),(1405,7248601141),(1406,136904298897591),(1407,53882177077267),(1408,117111277412505),(1409,855787295844262058),(1410,131400162828343),(1411,69826169856070),(1412,105013091672115),(1413,68725651234869),(1414,65289853400927223680278664),(1415,328793561674055705),(1416,15905824860),(1417,130855843790957),(1418,140197464350829),(1419,436900847075713049),(1420,6577225781),(1421,589330793994077820207731531930),(1422,1121500773102256288),(1423,140204444147857),(1424,14832607357),(1425,71335294326897291684176051),(1426,562984042241605677),(1427,15168004259),(1428,17114579131),(1429,860218318844739606),(1430,69825297080375),(1431,69826169856094),(1432,15168102581),(1433,193132549993065123368197554182),(1434,50583642480713),(1435,15168086163),(1436,1121515065075490962),(1437,1058473471284887718),(1438,6912884786),(1439,17114652894),(1440,12818833518),(1441,46734613487686),(1442,50583239729172),(1443,563000536661114930),(1444,140203505017054),(1445,8523395668385687912600),(1446,837767947586076827),(1447,79723116863580),(1448,71032767638504118662086810),(1449,1810577),(1450,68725987065885),(1451,127008492921033),(1452,16711852215),(1453,15168135351),(1454,9408681751339450286230),(1455,270248416993779748),(1456,1040442024572985453),(1457,8781713157805590405295),(1458,128656686538949),(1459,15705358435),(1460,122059079803039),(1461,16712007893),(1462,851282594758877330),(1463,1071986468518994096),(1464,136903963353236),(1465,102266795630643),(1466,2040009),(1467,1121513418224058514),(1468,17114710191),(1469,2089135),(1470,2089167),(1471,17114292399),(1472,50583642480708),(1473,59380540809289),(1474,1067476271016558792),(1475,100617260621977),(1476,64079857656643871470452882),(1477,1040435979809480854),(1478,571990141984759834),(1479,97926976263849039387459588),(1480,7382818854),(1481,1071984269764141232),(1482,8670987641972017627331),(1483,122060287893699),(1484,12684599404),(1485,68010268694084402667577494),(1486,123156108107928),(1487,122060287844547),(1488,14497136735),(1489,855787295844245674),(1490,8670825501939333480611),(1491,69826371133531),(1492,837759151493054619),(1493,70729171056983362311127194),(1494,1148547113099706558),(1495,7010609527555859259557),(1496,121502545199136),(1497,68726725288027),(1498,579413369298807706251911594146),(1499,855787295844130979),(1500,64079857656643871470452887),(1501,4685896383120481574938),(1502,7600842276523591581840),(1503,122060286779415),(1504,16711606425),(1505,981901275388715101),(1506,122058811130002),(1507,562980743304069149),(1508,4611938249146934468633),(1509,1071985919434211494),(1510,69825498406943),(1511,69825498374175),(1512,499930348655099951),(1513,8744815157811736830106),(1514,68725651185693),(1515,68725986730013),(1516,130307363242181),(1517,562980743303954461),(1518,8670825501939333480621),(1519,130307899752592),(1520,8228103644170304241823),(1521,71939757236704607144108230),(1522,1071983720075485350),(1523,8707921672962852905130),(1524,136901748498596),(1525,846777897163522196),(1526,103366442524835),(1527,1071984270166769859),(1528,65289853509026811628535944),(1529,15772180658),(1530,15168086179),(1531,15772065955),(1532,995399983804268701),(1533,1144040761404145734),(1534,7248633924),(1535,8633950013894020661316),(1536,68726658187332),(1537,1053968765031374916),(1538,1144042956669296708),(1539,1004404981955256466),(1540,1144042956669296749),(1541,8634085152667758051421),(1542,118760276246674),(1543,571987942693027887),(1544,1017936125225369795),(1545,1071983720075436230),(1546,71939757254721204609564834),(1547,8781708649256549843088),(1548,71939757254701410447229072),(1549,8781690634857772081315),(1550,1008928922883293336),(1551,38387416644909388329082962),(1552,544975690307764249),(1553,1053942376752324662),(1554,990912327766794394),(1555,100065759666233),(1556,959367887847833757),(1557,1022435873541767314),(1558,8560293671679284551816),(1559,1148540513613627536),(1560,9150593986731625611357),(1561,279255616248537126),(1562,100067638714425),(1563,14499523693536048365572),(1564,8523409186333073686726),(1565,382836758209249305),(1566,126458065084500),(1567,50583239802957),(1568,53332018872397),(1569,7379508327999987138612),(1570,1416267477408586064645015188729272055726391300),(1571,8486358059002946240662),(1572,151098332143503642042877495923767377002502),(1573,16711876761),(1574,66524413337645),(1575,6510329873),(1576,571994493590761637083394261136),(1577,83418980863148113956872210),(1578,1703910586891928834940339568640004),(1579,16711852185),(1580,21104029974474776713742284939205853188),(1581,16711999672),(1582,7181320242),(1583,21103076649220553042591711637287256068),(1584,1004407183126167711),(1585,172881887604689214683500412041150859362308),(1586,571989592027619350),(1587,382838407678042141),(1588,8389451821),(1589,8265069193209423577184),(1590,69826169856055),(1591,628943666177924526870420431049),(1592,563003286044123209),(1593,2089281327770965577786467373072388),(1594,270246767524782099),(1595,53882177216562),(1596,58829979541554),(1597,122060287697049),(1598,122060086370457),(1599,130857723101357),(1600,4665206772184756009858194104090628),(1601,14647124667723489001476),(1602,16711999701),(1603,981854546077425759),(1604,43985364615193),(1605,252231819058339862),(1606,69825901322319),(1607,53332421550153),(1608,2039961),(1609,14351949740946371952644),(1610,128654940856372),(1611,46732801359897),(1612,129208187412678),(1613,50033483989069),(1614,28413151371725998458888243),(1615,1071983720075387046),(1616,436891499952111641),(1617,91812979408932),(1618,1071986469458256035),(1619,414377899861647385),(1620,71637525696216612669448346),(1621,16711999689),(1622,59379332751396),(1623,136904902000664),(1624,69825498677327),(1625,46734747705364),(1626,50583239565331),(1627,130857387704521),(1628,69822808711140571769716880),(1629,61026653823012),(1630,3758391313),(1631,12212095882857438904326),(1632,8302039231554921971856),(1633,13355565159),(1634,8043739782374401204373),(1635,127007083389081),(1636,56630553681956),(1637,46734143701000),(1638,900829332249911304),(1639,8781708649256550097071),(1640,136903694819512),(1641,66524480495669),(1642,382846104259436564),(1643,490946789235949621),(1644,572018180873592857),(1645,614080526323379183558149144696),(1646,463904850439503927),(1647,9150620958301275152491),(1648,129757943038125),(1649,927840490963058740),(1650,1008921229322182856),(1651,172881887523606633404818027231230906384388),(1652,8389042221),(1653,8389091373),(1654,98966449619093),(1655,855785096552505507),(1656,30789882658824),(1657,3758530567),(1658,8781690634857772146863),(1659,53332622811168),(1660,120960977551519),(1661,40136872591385),(1662,982954013011416257030707527684),(1663,15772041379),(1664,15772082339),(1665,128106796474565),(1666,67405731997307390244651154),(1667,1927017100693637863179502787624964),(1668,68727597391925),(1669,8781713157804047007941),(1670,13624737989),(1671,990910679573160136),(1672,7382818851),(1673,122059281064089),(1674,1369125076133527560),(1675,68726724976685),(1676,61026653822984),(1677,960679252996409779283183140868),(1678,68725651234845),(1679,68725986779165),(1680,1013410530600124440),(1681,572009384780570632),(1682,200569863221943472370722406404),(1683,884741),(1684,1369125075999293448),(1685,3758530577),(1686,69826370789423),(1687,1013430876934578336),(1688,307032101584110996091390001156),(1689,75264229467177692486492308),(1690,46734143701017),(1691,1013431976714764441),(1692,38387416644891793995292722),(1693,16711950519),(1694,1053969321632612458),(1695,11215872623686260670500),(1696,6166580459082882291210576099311650),(1697,819740354534367378),(1698,140203236384958),(1699,102816485245081),(1700,562982392772861972),(1701,1468216364308684869),(1702,1121500773102297254),(1703,5503361059),(1704,11953868503369007013954),(1705,445889352217042980),(1706,486421748863377444),(1707,122059079737491),(1708,8154307660125851435165),(1709,8560302678878136615048),(1710,9187451440589568508040),(1711,15906717853),(1712,7859159753297432559769),(1713,59380808982573),(1714,123709823819924),(1715,123709756711060),(1716,1071986469257355471),(1717,120960977592474),(1718,927841590474686518),(1719,1724175665335251888982071854546948),(1720,70729318513819818398670916),(1721,140203505017022),(1722,9187491959788853690504),(1723,16712007833),(1724,59379332751380),(1725,1751954682080706564),(1726,4899495972),(1727,445903097857089556),(1728,17114652847),(1729,8560329705973257519266),(1730,463904850439495705),(1731,16711950517),(1732,441403896477818930),(1733,7248560181),(1734,1071986469256175665),(1735,68726724976693),(1736,17114579103),(1737,122059280818326),(1738,855786745685754026),(1739,1393928620086824383383787193400215114419847172),(1740,17114603679),(1741,1058467972988494019),(1742,188185324230183448801647394820),(1743,104466222612653),(1744,12175256455500821782597),(1745,860287046576799892),(1746,465521978620982868001753358418),(1747,117111142907997),(1748,1013431976714739913),(1749,990909029500354708),(1750,4685725226541284319257),(1751,963155738054457713162245505030),(1752,571987942693027871),(1753,306277763768557604),(1754,136904768757944),(1755,58639543808839460099383321),(1756,1067474620406661264),(1757,495452590437032015),(1758,8670825501388973662362),(1759,68725584338964),(1760,136903963353284),(1761,68725584339004),(1762,873801144262352950),(1763,50583239802947),(1764,1513262256791060551),(1765,53881774465043),(1766,14832083052),(1767,918838240383246480),(1768,53881573122067),(1769,855784546460942375),(1770,8707921672961711890595),(1771,126456656355490),(1772,123709756465305),(1773,102816686727321),(1774,12550856857),(1775,8523096095),(1776,71335294344912241560248522),(1777,8486331036855090561174),(1778,103912238227541),(1779,1062978719844098255),(1780,9371999934024052957242),(1781,6936818045462571794589),(1782,306275564543836180),(1783,69826169856062),(1784,990910679572979865),(1785,101553347939360401355505696),(1786,15168135349),(1787,124257834541201),(1788,7010609527556127703207),(1789,124808261599429),(1790,990912328102273171),(1791,124808798503109),(1792,49515893021059882311932294552961187875),(1793,13246040668019449575248962850005744017157201821714),(1794,16040583295),(1795,68725181480989),(1796,1035941177617612999),(1797,68726658179163),(1798,828761849184886891),(1799,878300893853974677),(1800,7248601156),(1801,9731825749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456874,get4 s2456874 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456874 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37da5a7cb4f11c5 0x16ec4678427095e 0x21c044808b169e 0x37de57c88d311c6) (w 0x19400f8df502c5 0x18c6fb86d50b62 0x16ec46785b5084e 0x22404588e3169e)) (q (w 0x2bac57c88d3010e 0x19d43be84ba80c7 0x232c5a785b50cee 0x236c36c86531c26) (w 0x22fa031c06311c6 0x18e21380631662 0x2b7c45f82c70b71 0x29c0528b5315c6))) (q (q (w 0x18c6718a9b11be 0x15bc0458089010e 0xb1c3d988be80cb 0x230a052c2c51612) (w 0xd3408b8a35000e 0x16e60318af90eca 0x7046458a4b1315 0x27443da87c30216)) (q (w 0x37406a81690e8a 0xcdc5e7820505fa 0x26c41f85b9117e 0x237c57c88d310f6) (w 0x29446581211536 0x21c0318ce300ca 0x2e42032c08b0112 0x29637e876b053a)))) (q (q (q (w 0x35c0678aad1c05 0x101c17c82fd04ee 0x2be43b280070e86 0x22dc1a186511082) (w 0x237c4fe84c700ca 0x338c57d82051536 0x22c044808700c6 0x6f42fc862e8383)) (q (w 0x19fc37d89f50a1e 0x26a440584031afa 0x1d1454f8061059a 0x20fc5eb8ce91a9e) (w 0x2be4469887b0136 0x131c3288065116e 0x338c57d820513fa 0x22c044808700c6))) (q (q (w 0x213a0e0c8e30382 0x21ec17e8745019e 0x225c3cc8d4f040a 0xd0c4718ce917ae) (w 0x2be44698065116e 0x224043806319c6 0x26c54d88df0116 0x2d8446345b9907e)) (q (w 0xb346c587851afa 0x353c3cc85b90e82 0x238c5eb8ce9112e 0x234c43d809b107e) (w 0x18c671820515f2 0x235c0458089010e 0x35c41c41c18382 0x2bb413b84c7080e))))) (q (q (q (q (w 0x362c33c82f905fa 0x8140e0873f0e86 0x20fc03288b70686 0x338c54d88df0136) (w 0x22c044808700c6 0x84c3858a3c80c7 0x196213806311ce 0x2d6a0e0c88f11c5)) (q (w 0xd140e088c3084e 0xf4c193834719c6 0x21c109806311ce 0x230a2dcc08b0112) (w 0xb641708ce30382 0x21c04583450b72 0x2c7c46f41c18112 0x70603188e70382))) (q (q (w 0x16e6031870b11cd 0x994058836f0789 0x3084092831904de 0x1f9c101810505a6) (w 0x262c04289ab0f02 0x26c41f81bd037e 0x234c025806310f6 0x4144c641bd95f2)) (q (w 0x21ec04d883f020e 0x26c0de81268137 0x11cc285850d084a 0x85410c804b08ea) (w 0x1a44223869911be 0x84c21385b90d2e 0x2be44698065118e 0x1960e088bf0672)))) (q (q (q (w 0x2acc04dc9b50ef9 0x22ec46584630a9a 0x11cc1028421085e 0xd140328b530476) (w 0x15320dec4470096 0x35ca04dcb530136 0x239c32988db07a6 0xb6404d41c180c6)) (q (w 0x81421088cb1176 0x70433b86751512 0x239c38587390dae 0x70605480ab00c6) (w 0x2a242178ca11551 0x8ec101809b1196 0x8b401081ed087e 0x12c0de86970382))) (q (q (w 0x19c39c86d7068a 0x109c05580a90112 0x2be4469846900ca 0x239c57988df0e16) (w 0x2e641ff406580c6 0x26e163831a80cf 0x110a055c42714a5 0x1c2c05541bd8042)) (q (w 0x194463806311ce 0x7060f28b888157 0x194463869b0155 0x2ae00e81c080cb) (w 0x706461838f1539 0x239c58a8af9152d 0x99647188cb00c6 0x363c0e0c1c10ebd)))))) (q (q (q (q (q (w 0x109e1e68772878b 0xe8c54e450d8e0a 0xecc66e88be8b73 0xe3c1ff83fb068e) (w 0x2c5405480a70ebe 0x16e4461806511ae 0x16e6471806311ce 0x16e23becb531b81)) (q (w 0x9943be88df151a 0x239c58a86750842 0x235c32888e300c6 0xf14671406580ca) (w 0x21c0458b1500ca 0x238c03188e70112 0x18c58a88e680cb 0x239c44781c0878b))) (q (q (w 0x2a9447183c500c6 0x22c044808719c6 0x19a031c06311ce 0x238c1e2806306a6) (w 0x19445b80a9014e 0x974367406391be 0x21e066830e80cf 0xc9a044c1e70415)) (q (w 0x315c132408b87a6 0x18e0318065116e 0x8da032c1ed0459 0x297a053c27304de) (w 0xcd417d40a98bee 0x746f141c181b6 0x79e16c8b891772 0xcaa132c01d01f5)))) (q (q (q (w 0xcd616c81170692 0x17cc1e2c5bb0c51 0x1df61dc8c328b73 0x2ef2045c3470115) (w 0x18c52748398032 0x6c00c8892907f 0x207a427c063002e 0x18c00c80170036)) (q (w 0x22de3308d3c90f7 0x382245dc0c51a85 0xaac50b48bf89f6 0x78613581e09187) (w 0x3752135c4051aa1 0x199460d48c78cd2 0x234e2828c149197 0x22ca46bc8651901))) (q (q (w 0x27c59948b38e8e 0x237e01e8c7291b7 0x211a471c765000d 0xac3c848478056) (w 0x1e9e1ce87a68f23 0x1d2473c74119f9 0x229a4e8c06302fe 0x1b746b148a785ca)) (q (w 0x28f63518c02942f 0x142471c2ed11c5 0x10c197405185da 0x6400b8d6d008a) (w 0x293e031861d185e 0x158241cc0631071 0xacc41c4a8d823a 0x2a6e0d989c6952f))))) (q (q (q (q (w 0x123c24884d30885 0x6c00b885e953b 0x192a552c0630032 0x1c6c3b84aa983a6) (w 0x1c745bc471b8c36 0x2ab60da8a968e3b 0x16ac0c184d90bdd 0x2692559ca850b66)) (q (w 0x256a4d2c52703fe 0x2b7e5e1894f0b82 0x2b8e031801715ed 0x18c3ba8a9b0ee1) (w 0x2bce062816295d7 0x12ca57bc06f0bdd 0xb3c4804af9899e 0x104c53e4b099206))) (q (q (w 0xd640278d5d0922 0x14842c48cd10c86 0x300258ac0630d3e 0x13b45434b1f8ca6) (w 0x1db43b485990542 0x2d3e2e58a8e9667 0x1a425a9c4951391 0x15cc2ae4b618456)) (q (w 0x2e662bb88be96f3 0x18e40e88bdf0e71 0x1c4814bbd80c6 0xee4167831e9787) (w 0x300627a8ce4863f 0x1f02601c1b30195 0x6762cf8599033a 0x243a3e0c2cf18b9)))) (q (q (q (w 0x45c5164c158de2 0x306e22c855c945b 0x30e623285191871 0x1682579c1ad15e5) (w 0x20ba2d0c5b70a4a 0xcba639c2e905ce 0x12ac1304c818236 0x10642584ca18042)) (q (w 0xab412f4cd189f6 0x1b34368866919bb 0x5c00d881899fb 0x97a69ec0630032) (w 0x350e36986cd055e 0x1d26a8c5e30b61 0x357603185e70bd2 0x15442aa857d087d))) (q (q (w 0x28462b98a109ac7 0x47a5f0c1b717c1 0x37562b08d73817e 0x16ac6fbc18315e5) (w 0x380e27f85b3140e 0xcac3498a9b0d21 0xd4c5f54a9b80c6 0xa241874e0981e6)) (q (w 0x18c6e74e138516 0x385636c8b829b9f 0x336e031801b19b5 0x154a578c65315e1) (w 0x178c03a4e178ade 0x1a5270cc0630bca 0x386e34d870d08b6 0x81c4ea827705f1))))))) (q (q (q (q (q (q (w 0x387e13b8d9c9c3b 0x271a03ac06300e9 0x18c02749c780c6 0x2f7e0318bde809f) (w 0x6a617c063185d 0x18c00b401b80c6 0x660318018802f 0x26c260bc063182d)) (q (w 0x18c60c49b180c6 0x31460318c509833 0x330265cc0631971 0x18c0084cc180c6) (w 0x36e60318db88023 0x3372031c0630389 0x9441c241c58702 0x1dac51d8a8699bb))) (q (q (w 0x3316662830c9c43 0x388e1d383a500e9 0x2c2a12cc2590031 0x16561ca82c90b2a) (w 0x2902712c5e917bd 0x15b42ae4a418b06 0x38a613f88c29c4f 0x16ac0ac84a700e9)) (q (w 0x136c03a4e2b8b5a 0x38b65b88dc10316 0x38be1d783ad00e9 0x1ea45c38855107d) (w 0x162c16c8335022e 0x38ce07983089c63 0x2dfc3b9871115c5 0x38de1eb87729c6b)))) (q (q (q (w 0x36ba71cc34d1469 0x7cc12f4daf8df2 0xc3a71dc6d10d9a 0x38fe0798e3d8416) (w 0x390638f872115c5 0x390e2c08d5d0aa1 0x492587c345161d 0x82a722c3450096)) (q (w 0x2e265c480fd00de 0x391e33286630085 0x11de2398dc908ed 0x37261158cb90acd) (w 0x118c2328017008d 0x392e2578d429c93 0x2b8a726c70b0eed 0x2b8a727c70d0e1e))) (q (q (w 0x392238cc7190e2e 0x2b8c1954e518032 0x20fc16c8347079e 0x6c41b4e5387a2) (w 0xa9c39c4e55802e 0x27bc08d8e469caf 0x396e1e383869cb3 0x11941e883cf1ca1)) (q (w 0x4741e8832e9ca3 0x1c3438780189cbb 0x1a4a72fc6650d2e 0xf944374e61952e) (w 0x391c64f804287cb 0xf941978c811c82 0x21be231804687cb 0x39062a988ab01f5))))) (q (q (q (q (w 0x1dca731c56b1835 0xd341964e658e26 0x39a63858aa09ccf 0xb9400b822b1901) (w 0xf942ad88ca9903 0x1a5a1f2c22b065e 0xf943a382e310de 0x187430d8c810456)) (q (w 0x3206158822c87cb 0x2b8a735c0f71c2d 0x15bc6f84e6d822a 0x198438a8a529cdf) (w 0x39c63a3830a94a7 0x29c2739c2d70e89 0x13647174a718a42 0x1d47178e329ceb))) (q (q (w 0x1234265841e9c67 0x1c245714e77886a 0x2d942d84e798e0e 0x269429d4e7b9ad6) (w 0x26964eb8cb50a86 0x395273ec3cf07f9 0x182c3038e558032 0x86c37a86809cff)) (q (w 0xed41db898a8deb 0x1c403983b09d03 0x6cc0d6838c8763 0x1d42538c169d07) (w 0x3a1e2ee8da89d0b 0x26da260c4c10bad 0x194c33c4e89858e 0x3a3630885aa9d17)))) (q (q (q (w 0x1572747c6650e91 0x3a4e21f8e918906 0x25d274ac5cb0a75 0x3a5e4c1897b154e) (w 0x3a664ba8acf1225 0x260c6048d8b1229 0x3a7658c89149d37 0x260a66fccdf12f1)) (q (w 0x2b1c1464e9f980a 0x3a8603a82e70586 0x3a82751c6d91b15 0x5641c085ab093e) (w 0x3582750cd6b06ea 0x17c45614ea586a6 0x10841e68ea79d3e 0x3a8675084fd118e))) (q (q (w 0x19e451e8205121d 0x3a7a755cb671d53 0x11e42ae4ead8eda 0xd1c1834eaf8906) (w 0x2542759ce2f1d63 0x19643404eb5954e 0x50c0c280fe9d6f 0x7b43a440ff8282)) (q (w 0xb2453441418d2e 0x1c40b18d6a83db 0x3a84010801d087e 0x1c49c4a69812a) (w 0x3ae627f87389d43 0x1d275dc17f02c5 0xb8c75980f90412 0x24e475189349d7b)))))) (q (q (q (q (q (w 0x18442ae4ebf91c6 0x29a6534848308f2 0x3b060db81af0b5d 0x3b0e5b381f70cf1) (w 0x25644be8b4f12dd 0x744ed4ec59306 0x110c5428ec100e2 0xab436749db8042)) (q (w 0x2a2c4764ec7856a 0x62764c937125a 0x16bc0af8ecb8792 0x3b340db8eca9d9b) (w 0x276e4ed8a69150a 0x3b1a766c25703e9 0x58c73d4ecf8cd2 0x8400e843f00e2))) (q (q (w 0x3aec73d4ed18126 0x3b44241801d0aa2 0x276e76789db0126 0x3b3e0db81af0b59) (w 0x29a476789db0031 0x3b46104828c93b7 0x276c5348ecf1d95 0x11e4209844093b7)) (q (w 0x3b2e269873894d3 0x3b4e24084d30889 0x260c4bb8c091705 0x1ce276ac9591296) (w 0x3b5e15382b51da6 0x3ab276cc0c11d75 0x1c4964edb8be2 0x3b7e1a382869dbb)))) (q (q (q (w 0x6c00b889b0885 0x3b8654285b09137 0x3b047708e8d1135 0x3a361e48ed7150a) (w 0x2a946b8cd711065 0x10844cd801b002e 0x16aa4cdca851d82 0x2a141d984211db6)) (q (w 0x266e4ed8e8d1336 0x17c4746c4211d59 0x3b86106828c9daf 0x133420a84fb1d25) (w 0x1542749c5ab16ca 0x1c421f8ee38906 0xf5400d801702c6 0x6bc76c8e930c2e))) (q (q (w 0x25d2749c99b1cf6 0x2ae2772c97b0de2 0x24e44818ab98db2 0x39ea773c007126a) (w 0x117c0234ee99db2 0x15842ae8ae30236 0x120c68685aa9dd7 0x3ba67678ee90aa2)) (q (w 0x184400d80171819 0x108476d8ee89ddb 0x266e749899b0766 0x3a4e49483371229) (w 0x3baa60acc151219 0x8144814edb8ad2 0xc2e16c830a9dd3 0x3bbe5b284150121))))) (q (q (q (q (w 0x3952746c3b31d19 0xf342f886110eda 0x58477785ab0792 0xecc767899b1cf6) (w 0x4422499b93b6 0x3bc657985ae9cf7 0x22ea6f4cde91265 0x3bce2b3855d0af6)) (q (w 0x25ec4938c6d12e9 0xd1c00883069deb 0x13f46fe401185b2 0x3bbc2d54ef7802e) (w 0x288441b4eef9376 0xad41278cfc9443 0x2a1444d85b0849f 0x33f60398cfc9137))) (q (q (w 0x16ac46985051bfe 0x2a14760824f1136 0x154405f89e491a7 0x342c047848308f2) (w 0x234c15a824f1312 0x3b8a77cc9db1336 0x16ac2d68d0d1db2 0x342c67e843e9df7)) (q (w 0x3e463f807499fb 0x342e33c820519c6 0x1c40378dfb1a85 0x3bf668685b102c6) (w 0x3b3c77e84831dd9 0x3bb677c89db1336 0x141476c8ee319f9 0x3bb400f80171ad6)))) (q (q (q (w 0x266c4698ecf1df6 0x2882469cef913b6 0x26240474cfd802e 0xe042d84eed856a) (w 0x6c5104ef98da2 0x3bb477c876f0a0a 0x2a147608dfd0b56 0x234c4cd89db0766)) (q (w 0x3b061e688d28edf 0x1542776ce05106d 0x3bb4367864f1a16 0x343424184811d82) (w 0x23c048807304aa 0x366c4dd8e2b0b56 0x234c4cd89db0842 0x234a685c76f1d9e))) (q (q (w 0x6c67e4eed8792 0xecc6868ef90a0a 0x10dc5104cfd9d9e 0x266c4ed83b319fa) (w 0x234c6858eed1dee 0x1dbe760876f1d9e 0x58a469cdcf0619 0x6a0b1c183035e)) (q (w 0x16cc0db861707aa 0x19d24cdc01f02c6 0x58c2d949db96ce 0x2a1453e801f02c7) (w 0x10844cd8ea70ede 0x266e3b78a7d150a 0x16ca510c50518fd 0x33f604a81af16ca)))))))) (q (q (q (q (q (q (q (w 0x33f45b2801702c5 0x33f43888c7e99fb 0x136421f848107aa 0x33f64cd876f1c32) (w 0x33f400f841502c5 0x1a5c5b341638ede 0x5c6b84cfd8c9e 0x2a94685c01b0032)) (q (w 0x58e30981629ae3 0x3b062b28af30b65 0x136468185450ab9 0xc224cdc76f1336) (w 0xad472b4ecf868e 0x393c6fd86969caf 0x3bb668185630d36 0x266c2f881631d19))) (q (q (w 0x266e717830882c7 0x34342f285451d81 0x340c74884d9088a 0x10fa746c76f09b2) (w 0x6c571844313ca 0x6dc2d18611049e 0x1dbc26c8d031d1a 0x32c046416382c6)) (q (w 0x3a3616c8ede849f 0x94c00c866917cd 0x3a461a4830a97cf 0x3032759c2d91d65) (w 0x1d277bc2dd05be 0x1c49d4efd8bc2 0x2fdc16f808c9dff 0xcec4db4f018e92)))) (q (q (q (w 0x24dc58589109e07 0x10f62a2843c9e0b 0xdce1be83730519 0x1dba783c1b315c5) (w 0xb6c4694f0994fa 0x3c2e309855c91a7 0x93e3a38669049d 0x3b82786c2e70419)) (q (w 0x3a64755825517ce 0x1d24327867897cf 0x2f9c16d88d303ee 0xf241e583a50586) (w 0x1364210843f0d36 0x3c2470c854b02c6 0xb9c6064be78ede 0x141a784c74905d2))) (q (q (w 0xf8400d86170e22 0x1c1c00d43df87be 0x6dc7538ec71312 0x3b4c1ef84170842) (w 0x58c5f384150826 0x1ca4283801a87bf 0x269c761828d1cae 0x57c1c0837500ea)) (q (w 0xf7c55985b30bc2 0x10542098ed30842 0x111434d816317ce 0x1b4a1bac76f09b2) (w 0xdfc3a4438184aa 0xecc1e68ed70b66 0x2f9c20b841502c6 0x1dbc1ba8e190702))))) (q (q (q (q (w 0x2f9c20b841502c6 0xdd634f843e82c7 0x141a1efc2db1e19 0x1a7c222476f8c06) (w 0xdce1ef837297cf 0x3a2a753c3550611 0x28ac3504ec3840a 0x177453e4a2b82c6)) (q (w 0x185c30c8d709d8f 0x35c616087388c33 0x1dd430c8ed78e26 0x28ac24081630842) (w 0x3c3610289129457 0x343421f84d90b55 0x248c6118bfc9e1f 0x3c4e58f89349e23))) (q (q (w 0x25ec49386f1132d 0x3c3a78ac93912ea 0xee47894f179d5e 0xee44934f139e22) (w 0x3ab47898f199272 0x1db278dce9f1d5b 0x3c4e74f8f151e26 0xcbc3448b371dcd)) (q (w 0x2bcc0648f1b0d42 0x11040388d51180e 0x17c42108d0d087e 0x1a261a38ee68193) (w 0x16c40388af30ac5 0x29f4773c443150a 0x3c762108e9e9e2b 0x3c7e3b483471829)))) (q (q (q (w 0x229c5718cef1819 0x3c8630886150ac6 0x3c845b38ebf1e3d 0x1a6c78985f11e3a) (w 0x1084064848308f2 0x3c5c2f88a2b02c6 0x28ae59689248193 0x322789c70f1ae1)) (q (w 0x3b62064cf170c02 0xee448d41b18362 0x10c1128ae29e2f 0x2c22112c329064e) (w 0x32940464b0996e6 0x1c140b1877296e7 0x1c0c5704f1d8192 0x16c2570cd0d0d42))) (q (q (w 0x1d20d8c5ab0362 0x5540ae8b7396e6 0x19a412986d282bb 0x19a412c86ce9e3f) (w 0x3c861dc89b684b3 0x3c8e2b180bf1819 0x15440d884ad04b2 0x2b8423c84831dce)) (q (w 0x291c77d4ee78192 0x1c243838e551136 0x3c740648ee70dde 0x3b9e1ca836e9137) (w 0x3bee77489fd1265 0x3c45b94f25800e 0x15443028f2501f2 0x3c74210815d0b5a)))))) (q (q (q (q (q (w 0x1a6c24184a7150a 0x32444d8cf91a1a 0x1d4768808c96e7 0x3c9e07c80f11c5e) (w 0x1542794c1cb1a5d 0x1b247948f251e4e 0x120c34d8b730e52 0x33e42538a851a1a)) (q (w 0x3c7406484211136 0xfdc1a989a09137 0xb0c763816307f6 0x13647178a7d1c32) (w 0x6941278f0096e7 0x38bc5b983fb14ea 0x10fc161869b1e4a 0x29f42a58e191d8e))) (q (q (w 0x108478e889b09b2 0x2d92064c0c902c6 0xb74747424f89fe 0x1dec12785aa9137) (w 0x2dce19b82fa849f 0x3b1e4998b2d1241 0x3c0636682af0da5 0x10a78ec5cb12cd)) (q (w 0x232c4494f27817e 0xb3c4924f2b909e 0x14fc0bc853a9e5b 0x3b2676489029e5f) (w 0x14fa798cc4f11a1 0x62c5514f3381b6 0x2a9474a80229547 0x1e8a74ac01918d6)))) (q (q (q (w 0x1c143bb47a38302 0xdac14c82489e6b 0x185c5b2429986de 0x2d321b7c5ad0b62) (w 0xcec79041818302 0xaf41464b4d859e 0x37862568de096cb 0x16ba790c63907f5)) (q (w 0x24b279bc1b5035a 0x3ce649c89310b96 0xc32062c0c50085 0x14042334f3b819a) (w 0x20e4571832c9e7b 0x3d062c08df09e7f 0x3d0e193812f065d 0x2b8a7a2c6010b55))) (q (q (w 0x3c744ba4f478226 0x1d240f482869e3b 0x3d2616c834b0616 0x15827a5c58d1491) (w 0x2ba44804ef19de2 0x120c5348f149e9b 0x8ac1934a698882 0x3d3e0d885509e2b)) (q (w 0x4ac1fa4f518ada 0x343426c8f509ea7 0x324534869f06ea 0x29a676680188193) (w 0x28cc1a58f370449 0x3cde066853e9d9b 0x217a7a8c0a51359 0x3d127aac833147a))))) (q (q (q (q (w 0x5dc3b04f45950a 0x149c29487910a86 0x19442e58e950cf2 0x217c048808d1086) (w 0x207c04780370ffe 0x95c6ca4e958046 0x16ac67c86110032 0xb6c2108f451d2a)) (q (w 0x3240b18a851bfa 0x3a3a74ac443096e 0x1a6c74a4e8f85b6 0x172c4a94e958882) (w 0x3a5653e8e949e8b 0xe1412882551ea9 0x3d5616d8dcf00ea 0x3c47aa843b0d41))) (q (q (w 0x10840b1855101f2 0x342a7aac0c91d2a 0x57c685c85f0122 0x28e41288255049a) (w 0x10ec6e78075070a 0x342a7abc2db0842 0x2b846fa8665011e 0x3d547ab8d0d19f2)) (q (w 0x10842a880f901e2 0x342e0648e9502c6 0x3d563778769106d 0x3d5e16d83a31d49) (w 0x3a3c04782611b29 0x37f403986a1136a 0x342c2418d0d087e 0x342e06482db02c6)))) (q (q (q (w 0x19aa747c57f1491 0xe143a4825104aa 0xb6c21d8dcf00ea 0x22ec2b14f5981f2) (w 0x354430884671d9a 0x3d64686843f1e1e 0x32468582db02c6 0x3a542a880f11be2)) (q (w 0x342c2b68d0b0d32 0x2ebc4694d0b9d2a 0x13642a58e191b9e 0x58c16d8e951a16) (w 0x9741c64baf8192 0x33761d28cdc9a17 0x3a564178ec31065 0x199453482270031))) (q (q (w 0x1a5a113c61105ce 0x1d22761c5010a0a 0x3a52766c66505ce 0x8144334e958842) (w 0x3d664bc890f1246 0x10fc0398211044d 0x33e45d78dfd1d2a 0x32434d8f0f1a1a)) (q (w 0x3a561748748844f 0x89e113869b15c1 0xcc419b832d10e5 0x1d2570c043008a) (w 0x16ac2d684cd02b2 0x23c21086189e1f 0x32477784e31bfa 0x186459788368c33))))))) (q (q (q (q (q (q (w 0x138c6fe881f1066 0x89c0648eef0be2 0x93e0b1824e8c33 0x93c30b8e650031) (w 0xdbc0af861902c6 0x3374787424f8192 0x29a63088a6886df 0x1864173816306dd)) (q (w 0x1f9415b436f8192 0x7bc30880190582 0x33e417385f10e92 0x16c41bd8b671d36) (w 0x7cc5344cdd89c6 0x33741c28bb7041e 0x89c30c82e702c6 0x3241b784e319f2))) (q (q (w 0xa32107c24f175e 0xe1453383df0e52 0x38ac12a8163074a 0x342a127c20f0192) (w 0xdec369436f85ce 0x1f9436746198b62 0x29a61748377106e 0x33766fe8f550d99)) (q (w 0x33745428f230aa1 0x3240b1885b0be2 0x11e4241824f041e 0x20ba113c2270d42) (w 0x1d1c1c381611632 0x58c21082270c9e 0x2e92113c0c9175e 0x58c113847985ce)))) (q (q (q (w 0x1d2113c20f0192 0xe3442dc255074e 0x18642d485f114d2 0x1c1442d86ce94d3) (w 0x186630c84cd14d2 0x216e3a385a916a1 0xcbc102886710e5 0x20ec41780450086)) (q (w 0x18643a3885b1bfa 0x16a41b74619871e 0x2ebc30c45a9918e 0x324107824f0b52) (w 0x20ba107c22702c6 0x207c2108baf159e 0x1a7c6868dfd0d32 0x1b4a113c20f0192))) (q (q (w 0x16a4113424f8706 0xdd2113c1630192 0x89c1bac5ab099a 0x31b44394227841e) (w 0x315c07d8b708c33 0x5646fe869f0882 0x2ebc10784e30b62 0x83c1ba82270192)) (q (w 0x3784780801a81f7 0x3b2c03a420f99f2 0xa32113c24d055e 0x141439c43759c46) (w 0x9345b2444189ee 0x841068a210036 0x120421a80751c46 0x16c467c81590d42))))) (q (q (q (q (w 0x6a240c0fb082a 0xe1412682790882 0x1a8421a80751b9e 0x5640b1848105b6) (w 0x3ec20a85b119f2 0xb840328ec28903 0x6c2208279070a 0xafc113828c80cb)) (q (w 0x3b0a146c41700ca 0x8400d84e3845a 0x1ce4152869690b7 0x134c5ad885b0e1e) (w 0x105c209828d00ea 0x58c7118021041a 0x105467c85b102b2 0x35c2146c48101f6))) (q (q (w 0x6c387828d09a6 0x3ec20a8cf90c22 0x194130428d8902 0xa8c11340658042) (w 0xe8c20b838500ca 0x58c240828d05b6 0x83c2d8815919f2 0x19607d8415082e)) (q (w 0x6a113c205120d 0x180c146c3fb0582 0x3a7c3448eac8903 0x12062f8848107f2) (w 0x5f467c8b6d0842 0x83c2d8801f180e 0x3ec0328415082e 0x24d2032c61302c6)))) (q (q (q (w 0x194c4bd420f8db2 0x105403285aa8d13 0x2ce42b1406581f6 0x105467c8413003e) (w 0x43242dc06501f6 0x1d241bc874d0af6 0x10540b185b110b6 0x180403280fb082e)) (q (w 0x16c43d18c06821b 0x341242dcf4f0e9a 0x1a7c42d844500e2 0x7c20a8065021a) (w 0xfea032c16301f6 0xa8c1fb410d8582 0x2ff4487485b870a 0x3d144b44a2195ca))) (q (q (w 0x247c2e5891a94d3 0x1a7634e8a7e9633 0x2ce64ab8c9711f9 0x2d4630186050035) (w 0x2d9630886150035 0x16aa59ccb391225 0x19607d841500ca 0xe3207dc2e91819)) (q (w 0x9f2128c2e704a2 0x10f470c825101f6 0x32426c84430b4a 0x2d92064c06502c6) (w 0x105c03285a31e02 0x388c1c440fb8192 0x3245b2824d04a3 0x1942d28e1909b2)))))) (q (q (q (q (q (w 0x3bb4792443d82c6 0x3c6c2b187490646 0x3c6a191c5f10842 0x3c2c30a83231662) (w 0x104c2f884d90842 0x151406480fb082e 0xc8e21e80650bba 0x120451c8eab1d31)) (q (w 0x184c30a84450d36 0x3242d281630842 0x17bc0c7818901f6 0x19426c83230c02) (w 0x3ee16183748193 0x388c12a8479041a 0x11c021856482c7 0x1364681855c841b))) (q (q (w 0xc8e03285450192 0x22ea1bac21d1235 0x2d6c2b285b31552 0x11142418ed31a06) (w 0x37fc54280c91566 0x3b0403284d90646 0x2a1422284831a06 0xc8c0648ab30bc2)) (q (w 0x2d2a032c06509b2 0x16ca064c55d0aea 0x3a22191c01b02be 0x21cc40f883b0676) (w 0x15d469b4417905e 0xccc1638aec887b 0xe2c15682608903 0x1cc57b44839472)))) (q (q (q (w 0x168e254801a8a8b 0x2bde165821703c5 0x1f4c15d41fb83f6 0x9f470c4b6d8f42) (w 0x2ebe1cd8760974b 0x432603c5dd0a99 0xf1c733410d8792 0x6c571858e99bb)) (q (w 0x341645f85668b1f 0x3bf2685c5751551 0x1c245b14de18bbe 0x37f61708dc496c7) (w 0x20ea66dc01719b5 0xd4c7194dff85d2 0x192424286469c67 0x133c2f74e659bc2))) (q (q (w 0x16cc70c8de1031e 0x5844dd827d070e 0x56425180749ccf 0x107a251c5ad0b56) (w 0x38642aa4e8988aa 0x191617486449d57 0x1ce2756c5150e71 0x12a42d94ec18e22)) (q (w 0x2702765c01b06fe 0xb0415b46178c2e 0x24f42e589409383 0x3bb670c85ac9da7) (w 0x105a72dc2e11cb5 0xe2c32283b305ce 0x16c436184af04a2 0x2f4c1c544179c46))))) (q (q (q (q (w 0x2f4e7118e5a8d87 0x49a777c33b122d 0xd144744197832e 0xb241b44efd8682) (w 0x6840cb4f0b872a 0x3aae07c8eaa832f 0x23404783471e7d 0x3c9602588fe9e37)) (q (w 0x11f62b3847d0ac1 0x10a79fc0f3061d 0x16144c2410f821e 0x18042b8855e930b) (w 0x1ac624a86b08abf 0x3cfe1988f3f184d 0xca27a2c0f10aa9 0x394c1fb4f4f9ca6))) (q (q (w 0x3d6e22a80469eab 0x2d4c2d54f5d8236 0x15725a9ca8f0b6a 0x17c45a94f5f8ad6) (w 0x24327b0c6f10ed2 0x24327b0cf611572 0x1bec4fa4f639d46 0x3d96069881693eb)) (q (w 0x34443b584ef0346 0x190a7b3c7690cfe 0x15c43008c7f1bc2 0x92c57b4f698a42) (w 0x1e743cc87d10f0a 0x2bde2e58bd7196a 0x164c7b486ef1ecd 0x10a457b89691ed7)))) (q (q (q (w 0x1b8c754888f1082 0x362c10286d70dca 0x25c448789530682 0x3d8446c88a510d2) (w 0x1440024f6196ce 0x3db66f784ef0346 0x111c7b7c5f11ebd 0x18403d8da09ee3)) (q (w 0x9ac3f587ef0ff2 0x2724262827302f6 0x2bc44ff8a8f1556 0x11a42c986f11d52) (w 0x2d9c7b1853116ce 0x1da47b8867e8fd7 0x17e44058df28ff3 0x2f5c4fa80611bbe))) (q (q (w 0x1bbc37d8f6912d2 0x229446c84690ff2 0x1b8c37286d710d2 0x1fbc21949f59b16) (w 0x25c44fa890e9be7 0x2d9c3508f610fd6 0x8747b68b068fd7 0x244c3b48b910436)) (q (w 0x23844ba897b1dca 0x190a3f5c7eb115a 0xc5a4fac5210ae2 0x1b9c02d8e1d059a) (w 0x20761a087a1103a 0x1ada538c1d314e1 0xb5c1b288df0816 0xb641a3832686cb))))))))) (q (q (q (q (q (q (q (q (w 0x13bc206844e8d6f 0x237c1b2874491bf 0x1e943f387f50786 0x87410d803d010a) (w 0x38321b2c1a309de 0x22f447082d9068e 0x2e4410e876906ca 0x37bc58389ff0de2)) (q (w 0x1fac3508b6708d2 0x237e2758da086cb 0x36bc2fc89f512cd 0x2a7c40188df1392) (w 0x16d4262817b00c2 0x28f45478aab04e6 0x219445088d515e2 0x3aa62c989750be2))) (q (q (w 0x1db437b8c5f073d 0x5ec3c587dd0ed2 0x2a3c5558203098a 0x23541768af1147a) (w 0x3aa44ba88651142 0xd963f586a106ca 0x229446c87671ecd 0x3d923eec95310d2)) (q (w 0x19d2754c31d0342 0x1a0a218c4310dc6 0x3d860068217089e 0x3aa23eecc690fb9) (w 0x3aa64db821d05a2 0x190a069c5f901a5 0x3dac2b886d71b9a 0x34fa7b1c52118d2)))) (q (q (q (w 0x2140fe82170fb2 0x3d8c4b485f901a6 0x23642c987dd1476 0x31a42f88869114a) (w 0x23e23eec953014a 0xcec1a289231a26 0x1fe23eec5f10fba 0x2efc18e47f98ece)) (q (w 0x3af25dfc21d0d06 0x154c08d80430bc6 0x3abc2b084550a9a 0x15ac5df89231ebe) (w 0x23e25dfc5f10ff2 0xcec1a2892318fa 0x25ec2f887dd177e 0x25c43f58b670d42))) (q (q (w 0x18047b147dd86ca 0x316470f8760977f 0x34fe54a85cb16aa 0x21a43b486fd177d) (w 0x34fc4b488d9114a 0x229446c82ed0862 0x2efe4a9897b10d2 0x2efa044c27b0111)) (q (w 0x1925dfc97116ce 0x301a577c42115de 0x377c3174c078afa 0x26ac405898b0a1e) (w 0x173c09c4f5f80c2 0x25a45aa8f5f0273 0x11a46348aef180e 0x297c43488a511b2))))) (q (q (q (q (w 0x25ec4b887690dfa 0x1fac1b287dd177e 0x37821b2c6a116ce 0x15c47b486430dd6) (w 0x1fd47b047dd8a42 0x2efe1ce8e068fd7 0x34aa603c58b1551 0x3d8e45c8e078682)) (q (w 0x19fc01e84ef102d 0x2943b381a31722 0x37443c24f658ca2 0x10a43f98f611926) (w 0x19e44d58a9f0f32 0x31a44ff8205177e 0x1f723f9c6510862 0x3d943b586ef0be2))) (q (q (w 0x1a0a3eec5930c42 0x1f726e8c03f007a 0x104470847dd9ec6 0x177c26f44118dc6) (w 0x3dae37484a71ecf 0x39927b6c25500e9 0x31fa732c07503a2 0x3dc62908e650dd6)) (q (w 0x3d943b58f738dde 0x3dd631085f10b26 0x3dc439487071ea9 0x87445e83471c5e) (w 0x3d56050809d047a 0x3d541a28c071169 0x3dac7ba4c078a42 0x132433a4f558a42)))) (q (q (q (w 0x3dac6038f549eeb 0x17c41b28aef0fba 0x1f7635085210ca2 0x301e46885cb0c61) (w 0x3d56051809f1192 0x17e406987eb0f49 0x19446e889ff0bee 0x199c44140d3814a)) (q (w 0x355c72982250fd7 0x220e1a382d917c6 0x115472988a70449 0x355e1a382d908b2) (w 0x355c2ae84851105 0x247c3f981931216 0x28ec75486ef102e 0x164c0698f650ed6))) (q (q (w 0x37444ff85f108d2 0x121663480a50ca2 0x143c3b081730c61 0x1e844d588050ba2) (w 0x253c2fb85f91316 0x37444ff8469090a 0x31a420880a50ca2 0x40c09144859eaa)) (q (w 0xd1c29e832b0c46 0x249c48980d105b2 0x87461b881d062e 0x3d84214804d0426) (w 0x1fd433c823f046e 0x21fc10182710f1e 0x1e843d2805b00be 0x17dc2fc80d31316)))))) (q (q (q (q (q (w 0x1214470895712da 0x37444ff86a308d2 0x23d202dc0a50ca2 0x18c202fc91f1a26) (w 0x20140b980d38a1e 0x1e846228761062f 0x17c2fb85f90b96 0x37444ff85f108d2)) (q (w 0x23c202fc4110ca2 0x12162f8891b1a26 0x17c051809f180d 0x23f202fc0a518d2) (w 0x121402f89271a26 0x2bbc02d833b068a 0x19442f883650d42 0x1947b5405b8fba))) (q (q (w 0x2c84324405f8dd2 0xecc0e583fb090b 0x1c1c384876b10f6 0x17c7b886ef0e52) (w 0x220e2f887dd8a42 0x23543d0831711ad 0x5dc55a43179142 0x7f433985430a76)) (q (w 0xa4c14e8236956b 0x23da603ccbb0ed6 0xcec1a289211a26 0x1b9418b8ab5180e) (w 0x17dc2fc87610dc6 0x220c4b38f1d152a 0x2284432895112ea 0x1a84234805b11aa)))) (q (q (q (w 0x48a02dc5f106ca 0x98c37341238172 0xe140ac8f6c862f 0x373c16d8883870e) (w 0x16c7b987689977 0xd94350852100be 0xf245de83fa9d53 0x3aa27aac7090582)) (q (w 0x175468e4ea98c02 0x32ec4988c5f1ec3 0x31a43f98d3f1216 0x19446e889ff0822) (w 0x16b27b2c76d0766 0x28540d38b9d1342 0xd1c16c83f90f52 0xecc7178cbb1e32))) (q (q (w 0x38ac0ca8bb09ed7 0x131c2148163103a 0x3c3457d89fd0dae 0x25b47b589131d42) (w 0xecc1b286a31eca 0x1da437e86fb0eda 0x3aa432889ff1ba2 0x656350846900b6)) (q (w 0x242c42180c10619 0x1fcc3b08d3f071e 0x27fc6e887690df6 0x3b7c78c481d8ca2) (w 0x217c73380c11d42 0x16d42d9820b103a 0x137c3a386690cce 0x1ba4253851d1d0a))))) (q (q (q (q (w 0x6540388073096e 0x2bbc3b486ef06ca 0x3aa43b683b30ca2 0x656350846900b6) (w 0x32ec78c834707ed 0x2a9416083b31c5e 0x299a40ec6150c22 0x2bec711825b0dae)) (q (w 0x2a9440e89131d42 0x11a47b286110c2a 0x317a40ec76d0766 0xe3c1c389310732) (w 0x31a43f987611a7e 0xecc3288dd113fe 0x377c4cf47f38eda 0x1fcc4b6862b0c52))) (q (q (w 0x137c3a385b50b4a 0x1ba4253851d1d0a 0x20740388073096e 0x1bf45778dd1032a) (w 0x11a43b486ef0df6 0x194402d83650d42 0x347c62f41959d52 0x29452f8f5e8fe7)) (q (w 0x253c2088b5518d2 0x65444a895710b2 0x3aa402d86a108d2 0x65602d8ea91e62) (w 0x35c240ec5a70715 0x180c3b4887b0dde 0x267e29087dd0c0a 0x1db43af8bbd1521)))) (q (q (q (w 0x267c36b872f0e4a 0xa847af47dd8fba 0x1db465886e30dca 0x3c745aa8a950ed2) (w 0x235423487dd12ce 0x25d44a888651142 0xd94350805b032a 0x95440e86d080b7)) (q (w 0xb6c35581959c32 0x57475d47dd9b9e 0x16b46cd8f450aaa 0x58c161837282bb) (w 0x58e7118e19032a 0xb0c12a8ca51dc1 0x17c43ee81631c56 0x2c8c6e241959c46))) (q (q (w 0x2ba41d9888305c2 0x388c0ca86ef0ed6 0x3c47ad43738be2 0x32942b585531ede) (w 0x1bbc2f8815d1c32 0x2f5c67347dd8ed6 0x3d8c481893118d2 0x1dac3ee80071d42)) (q (w 0x1fe43288dd113fe 0x16c2f88e8706e6 0x19432886a106ca 0x1944577855486e7) (w 0x1bac70c8eed13a2 0xd9402d85f106e6 0x10ec2f184de86e7 0x1f7637484a70a3a))))))) (q (q (q (q (q (q (w 0x1c2443d8a750ac1 0x65471187290e0e 0x1942f8856b0fba 0x446198920832b) (w 0x301c3b581f7053e 0x1d7437188d718be 0x1d42da834504c6 0x2614455854d11ee)) (q (w 0x65449980071a3e 0x219445088d500ca 0x259c2fc85f712ea 0xdcc2f88e870ad6) (w 0x1a841b2805b0fba 0x2744757854e832b 0x6543758e191dda 0x16c3ee85f10ad6))) (q (q (w 0x3a1a0cac6a106ca 0x210a14fc6a10c02 0x221c13d8209134e 0x59c1a3801100ea) (w 0x24c45968c5f123e 0xdce1d98cbb11a2 0x104452f8b551ebd 0xdcc79887f998d2)) (q (w 0x1db452f841118d2 0x275467b831686e7 0x30a40fb81bb00ea 0xd1c00887cd07f2) (w 0x24e478c888b05b2 0x32ec1b988e112da 0x29452f876d0766 0x194435189ff1ba2)))) (q (q (q (w 0x1552008c4691c5e 0x58c1628317937a 0x8141a08e231106 0x1aaa1b9c90b1262) (w 0x1fe20b1c7dd02c6 0x2943288dd113fe 0xecc1b981631d42 0x3d8c3b4876d0dde)) (q (w 0x4400387dd08d2 0x1f740ca8065053e 0x46350836500b6 0x58e3b486ef02c5) (w 0xfe46148c1d02b9 0xb641a38e2f0b6a 0x32ec4998ec718b2 0x1bbc5aa876d0766))) (q (q (w 0x235403289850ed2 0x25d44b388651142 0x1c0b1893286e7 0x19414f801106e6) (w 0x1a841b2805b0fba 0x7443264011832a 0x3e477141958afa 0x105a14fce191d56)) (q (w 0xdce0ac83a71cb6 0x19441b98d8b1205 0xa7c0038e190dae 0xdcc49944178d42) (w 0x65414f8007082e 0x1bac3968bdf1c32 0xd9402d87dd0022 0x12bc74440118d42))))) (q (q (q (q (w 0x94c768405b8cce 0xd9670c8e2a832b 0x105e46381611075 0x72c4d98ae91249) (w 0x1bbc383870919b6 0x38bc7328f710586 0x35c2396c52100be 0x18143018cdb0e12)) (q (w 0x2f8a396c5210e5a 0x1f36383851708b2 0x1fe61e483cb19b5 0x1b442a281c51461) (w 0x12b438388c71df2 0x379c00d41c58ff2 0x105c0af825b0cce 0x32ec4cc8385094e))) (q (q (w 0x105e16d83a3038a 0x2944c58d1f1355 0x21b42fb85f9103b 0x24dc21888dd1152) (w 0x1cb44b58c69082e 0x25fc4aa86a10ca2 0x1db2443c01112e6 0x2374454886d0fe6)) (q (w 0x31a4328896b0862 0x105c49b888714be 0x194435089550e5a 0x105e008897f12e6) (w 0x3c416181951075 0x16c35585531c32 0x1cb63ee8e2f0ad6 0x202c4c5850f1581)))) (q (q (q (w 0x105a443c0611356 0x4403286a10e5a 0x1cb61748e66882f 0x231c23c84a71c45) (w 0x1c240e58cda9117 0x15c47b487cd0c96 0x37fa46ac5210c02 0x16a444182c116a2)) (q (w 0x1bbc1d987391ee2 0x17c71187690eda 0x14449b405f8a42 0x235202fc76d00be) (w 0x26c22d4c6a10022 0x5a441c66905ce 0x28c41c6861504b6 0x23560b082e91cce))) (q (q (w 0x222c02dc05b1076 0x16a40038937038a 0x4420b80650d42 0x1fe423c805a838b) (w 0x1c49b87cd1c46 0x1f7403285f11d0e 0x16c032816280b7 0x1a840088417038a)) (q (w 0x24dc02f800682c7 0x24440e2805b02c6 0x16e00886a1082e 0x25cc4bc86f116a5) (w 0x2bec488405f8be2 0x17e02f897e82c7 0x7164b98b2f12f1 0x71220bce87000d)))))) (q (q (q (q (q (w 0x4402d805f80be 0x7166f08e2a80b7 0x1b0a2d4ca9512d5 0x37841b982db1b9e) (w 0x1b5c4aa85a902b2 0xa7c1b945a992fe 0x2f7c37485a91c32 0x4402d86a10dd6)) (q (w 0x3dc21b9c01100be 0x31a440e45a98be2 0x25ac2fb85f90862 0x22a443689550b52) (w 0x24dc4bf865111ba 0x16a414f84168b53 0x28aa20bc9370be2 0x58c49b83af1366))) (q (q (w 0x25520b1c97303a2 0x25ac0038a95053e 0x2f7c374841702c6 0x1b5c4b986a10dd6) (w 0x25fc02d87250e5e 0x17c0088373126e 0x63418740118022 0x379c5b1832280b7)) (q (w 0x5a02fc667095e 0x58e1748e671806 0x63601185cb1085 0x9fa14fc4a7118d) (w 0xffa1b9c667095e 0x2b1460b441783a6 0x16a633384af083e 0x392a361c70904b1)))) (q (q (q (w 0x21a392c0210cce 0x1b0c00c408783ee 0x1f363348de70d87 0x16b23fccce9153d) (w 0x20766f0864902fa 0x28f241dc42f1349 0x33ac3f94843885e 0x222e17a853e8fe7)) (q (w 0x10aa4c2cc930e8a 0x16c24cfc7950e7e 0x12bc2d481590bca 0x19dc139875e934b) (w 0x2cbc4a249b18dca 0x28ae56b8e94937b 0xfea356c6ad0e89 0x31aa51ece230792))) (q (q (w 0x2bbc2454a918036 0xfec31b81d3009e 0x2b062c08d368c6f 0x2b1616087091779) (w 0x318256bc2ad070d 0x191441b4b23836e 0x2d8e12a805f194a 0x57c5d8c2e70715)) (q (w 0x1c243228e55106e 0x2d8c12a805f0e0e 0x2d8e2f08de117be 0x395441b825b0c89) (w 0x30243ae4bbd8f9a 0x5645ef87cc97c7 0xb9c23c838b035e 0x26ec6cd883704ba))))) (q (q (q (q (w 0x274476888369807 0x1ca436485551e8a 0x16b46cd806502ba 0x20da0aec5ab094e) (w 0x3c7c41b46c994ca 0x2f8a2d3c5a702c2 0x29962da898316c6 0x1d4267829f0d91)) (q (w 0x59c5ef805f02ce 0xd7443a88e51b3a 0x194421882ed0ec2 0x31a42da8a8f12fa) (w 0x29942a2801112ee 0x444ac83a31306 0x9cc2ea8d9c8d93 0x10c433b8a8f1556))) (q (q (w 0x1b246018c0912fa 0x194443a88e512b2 0xd74008898312ee 0xe2a364c3a305da) (w 0x26945ef82550b4e 0x38645778a8f12fa 0x25dc32885b50bca 0x13142e88d9c96c7)) (q (w 0x19dc1398e9f151e 0x1a84743896f0ebe 0x2d8c6018c0912fa 0xbb416d83a30d92) (w 0x25dc328887511ca 0x1b261ae80111306 0x814214884115ed 0x21d44728ce91d3a)))) (q (q (q (w 0x194421889151162 0x16a45704af7951e 0x396c23c818302c2 0x25f457b8e93078e) (w 0x29944b78aef151e 0x260c4bb86511302 0x44364891506ba 0x444c18ad30b6a)) (q (w 0xf7c1c54a658b6a 0x95402f80fb0b4e 0x178c5f183a50dd6 0x16d453289591c32) (w 0xa7a07dc0111306 0x366c71188370dd2 0x3ec74d89bb1806 0x444bb86510d92))) (q (q (w 0xa7e2238a5881f7 0x2fea1efc5710c95 0x2bbc24584471aae 0x74c0e5863d009e) (w 0x1944350852107be 0x26a22d3c01112ee 0x113a31ecc931ce6 0x85c6888a5909e2)) (q (w 0x19e4214863d0d93 0x22c43508469156a 0xe5c54f87f10eba 0x1944218887511ca) (w 0x25bc4ac8d1f12ee 0x260c2d38a658ec2 0x16d400880fb1276 0x169c58589148b4f)))))))) (q (q (q (q (q (q (q (w 0x3ec49d89830b6a 0x27d435045a78022 0x172c53245a78b4e 0x25642d3896f14cb) (w 0x4407d893b1306 0x169c74386a08b4f 0x3c42b58552956b 0x2b840ca883695c3)) (q (w 0x1d744be86d70b52 0xb0c1d68aef151e 0x19442da85e51c32 0x1c350898312ee) (w 0x16146f841958022 0x5765ef815c95c3 0x1ad420383630e89 0x1e643f6826b0866))) (q (q (w 0x3a7c3af875d0b9e 0x21d44728c0912fa 0x9ae4b789831a3e 0x9ac3ee8e2f02b9) (w 0x2bbc634855501f2 0x1a840038469032a 0x24ec4c189770ca2 0x2ad42d3853101f6)) (q (w 0x111c5fd40fb8022 0xe8c42d8637068e 0xf244bb865105b6 0x57630186051caa) (w 0x1b5c60487090e71 0x2bec48a426b8582 0xb04135897702ba 0x180c30285211caa)))) (q (q (q (w 0x44350898301f6 0xf243088e5482bb 0xb6c1d18be11472 0x16a43e6883684d7) (w 0x9ac0ac816117be 0x9ae16d83a317c2 0x9ac48a834115ed 0x172c5778a8f12fa)) (q (w 0x25dc328898112b2 0x9ae1ae80fb0022 0x2d8c1b1caef0d55 0x25dc32882db0746) (w 0x184430a8bbc8b4f 0x1b5c7118065134a 0x245474d8d8b0fba 0x5744b7826b0b4e))) (q (q (w 0x260c07d89770ca2 0x25620aec6a10022 0x9ae4b7893b14ca 0x1804135819506c5) (w 0x1944350815d1276 0x444c180fb12ee 0x1ce467286d08023 0x57605a80e081f7)) (q (w 0x6562ef851b0c85 0xc22135cb9f1ded 0x7d20c2c185030e 0x204c2ec41f584ba) (w 0x39d4752436380c2 0x3bda2d3ce6b15c2 0x15e473585a7086e 0x1db451d8a368b4f))))) (q (q (q (q (w 0x275442386748b53 0x44402145d98ca2 0x1f7630987708c6f 0x3412409c1d10c91) (w 0x6cc0d785b308fa 0xf8c3b949a58c26 0x26942c74a378e26 0x1f7430b87750e26)) (q (w 0x1c4c78349a58c26 0x1f7423e86170eea 0x1f76534897a88fb 0xc4e34183130e89) (w 0x2692532c5a51749 0x4423ec61308fa 0x26965ef8de68023 0x2ad667183951a79))) (q (q (w 0x50a577c4cf0b65 0x16b20d4c1a90366 0x140c7014af78a8a 0x2e7e328890c96c7) (w 0x16ca5d2c4c51ee9 0x24425dec5ab1bee 0x1bc44ac4be38666 0x1bc44a54c0392a6)) (q (w 0x305448a46f1928a 0x31ae45f8bbc98c3 0x290e2b98a430aba 0x290a652cf171259) (w 0x47a65dc0110d3e 0x300c5a94ce5803e 0x11f46024ce792a6 0x34fe1dc8d849a6f)))) (q (q (q (w 0x35c60f381f713ad 0x15ec6578d3f1246 0x24d40038a4906aa 0x2d9c2178d371086) (w 0x4423e8cbb19ce 0x25145a789409087 0x32ec34f8ce71086 0x1a421c01108fa)) (q (w 0x255c648834f1ae2 0x324447e4caf9292 0x260c65789271a7e 0x2d9c34f88431272) (w 0x11f665d847d0022 0x1b64421c42f17f9 0x25c44a8894312ea 0x11f6008869f08fa))) (q (q (w 0x31ae4e78c6b1c4d 0x11f623e80110d3e 0x1d246f186671e4d 0x32be5fb82d91e92) (w 0x15142f7818f17d5 0x2ef42d68f27094e 0x2acc2b38ef30fd6 0x3047384ab397ee)) (q (w 0x82c3928d43008e 0x16ac0c1854517be 0x32bc55988bf0b66 0x20ea392c35517ee) (w 0x20ee63486510862 0x223479c89031256 0x1c42888c1125a 0x11f402c869f0e4a)))))) (q (q (q (q (q (w 0xd2c6574ab38022 0xb647298224977b 0x31ac65d8ab2844b 0x1c92559c0110d3e) (w 0x1c96008847d0d3e 0x24e423e8059000e 0x4434f8a431566 0x2ace008869f18d6)) (q (w 0x4434f8a430e49 0x1c9452180068e4b 0x11f402c89330d3e 0x1a7c6358ab30022) (w 0x33418540598022 0x10bc4a5447d83ee 0x22fc779472592b2 0x23b2559c5ad0b56))) (q (q (w 0x2f0c496892b194e 0x325c47f4beb800e 0x46c6f14c6b922a 0x32be02c8750994f) (w 0xd541ac8b7517d5 0x252a657c5b5195e 0x34fc47e4cbb9592 0x5fc07e4ce7924e)) (q (w 0x1644f540fd8182 0x13d437687329a6f 0xf3c57184ad09fe 0x2bcc038806f0f46) (w 0x2acc45f8567023a 0x1d5c2bb85ad0b56 0x2faa27accaf00b2 0x3b742bb8b390b96)))) (q (q (q (w 0x158445d85ac8ddb 0x242a376cb090dda 0x1bb44b68931111e 0x13d4198834f06b2) (w 0x16ca27accaf1a6e 0x163c0d781b31a0a 0x185c389874f0aee 0x13d402c87710eea)) (q (w 0xbe19f802e80b3 0x24aa27acb151485 0x16230bc8ed005e 0x16343ac405989ea) (w 0x1bb60fb830e89eb 0x159a335c41d0cd5 0xa623acc5611732 0xa2c6dc4a438162))) (q (q (w 0x2e6616d8c729673 0x36820c0c3790301 0x25c65043798972 0x32863048e7e98e7) (w 0x306225cc4b911bd 0x8ac65c48df8cd2 0x32be16c8dea9833 0x38b255fc665157d)) (q (w 0xb247734cb98516 0x7ee32e81fa9a0b 0x38c2628c22b18a1 0x196437a4d378692) (w 0x350e0488f1a8deb 0x38226b8cf3f1869 0x186c5274d8580de 0x5063328140949f))))) (q (q (q (q (w 0x120a1f2c72107c9 0xf2442d448385b6 0x32623180c890b7 0x8925b6c0a116d9) (w 0xb946534225868e 0x1463b28050994f 0x58a5c7cd27171d 0x1bdc631416382c2)) (q (w 0x365e6278d9698c7 0x3162443cc4f110d 0xeac6574c4f989e 0x32be59c8cb898b3) (w 0x238a1d7c3af1b09 0xf8c1f24cb98c42 0xf9600e8ca687c7 0x14f23cbc6f90f2d))) (q (q (w 0x173429e4ca781ba 0x640114d8581ba 0x6c00c88309b43 0x6c6d04db9802e) (w 0x2e1439a4da1802e 0x14841544b858e76 0x1bbc44142a98d3e 0x37163b687690766)) (q (w 0x18aa6f3c4af0645 0x80411f4deb837e 0x8fe3c78a9f009a 0x9823c7c2e1064d) (w 0x37f45ae4df784fa 0x20e400d8ae31ada 0x1d40ac848296bb 0xb4c3c24dff9b9e)))) (q (q (q (w 0x16c433587489c07 0xdd4553437b86f6 0xfdc0c381d48cd7 0x20fc1954e0987fa) (w 0x111626d84449c5b 0x1064718c8bb0b65 0x254a725c55d0ac2 0x39964a88959160e)) (q (w 0x16b250fca1f0acd 0x22ec57cc5b315f2 0x278c41f8a329ccf 0x158445f8e309ce3) (w 0x11647334e318aba 0x392e2ae85611c96 0x399e4778e1511f1 0x2e0a67fc2e719fd))) (q (q (w 0x16ca739c9191846 0x1b643ee4e759de6 0x2b8a73fc7610ebe 0x1b644874e85823a) (w 0x25242178e989d0f 0xbc4a44e8992ae 0x107420d8e749d27 0x2d943848cce8837)) (q (w 0xe2a20ec667095e 0x1d1c1974ad795ae 0x3a560038d3c999f 0x1ea2664ccc912e9) (w 0x38b608b83511c5a 0xaac1c68b9d07f9 0x2d6c0f7822f054a 0xb841a787a90f1e))))))) (q (q (q (q (q (w 0x12bc0214b9d878e 0x17bc0ac85b30eb2 0xf24518858e9d37 0x3a7646a81610796) (w 0xc8c13084cf04a1 0x254049815f011a 0x3a6e74d8ab29d3f 0x1ba473a805f008d)) (q (w 0x3a7467f8e9b094e 0x21cc6db882880bf 0xf2400b48298046 0x36de30a861111aa) (w 0x2fa473ac1f713f9 0x20c440f8829085e 0x20c667f8c910046 0x20a6606857b1051))) (q (q (w 0x17c20e8db71061 0xf240b1405f973a 0x33fc1068f2711aa 0x15742b0845908aa) (w 0x2dd402f41638aee 0x117c0c0828c80bf 0x47c3ac85670b66 0x6065e28e9f1342)) (q (w 0x6041e583c91d95 0x32445e2841b0e92 0xe141c78e7e8303 0x20ec4a2428d9d12) (w 0x21a445288d9121e 0x23da20dced5160e 0x106c490890d13b2 0x47c2b384471cca)))) (q (q (q (w 0x2fa4744828d0796 0xb9c3a481e903e6 0x17c6488a2b0302 0x2e7455985450b6a) (w 0x229446c89ac8303 0x19ac4a941e990d2 0x186440f41f392a2 0x402146c8371066)) (q (w 0x5c0658ad70316 0x3b52080c2e902c2 0xadc20dc6ef0ed2 0xf24160825703de) (w 0x107617380190e92 0xdec615874d10b5 0x158a1bdca2b0e92 0xfdc2d8874d117e))) (q (q (w 0xf241bd83770706 0x28f426e8b6e86f7 0xadc5c2837b1342 0x2d941e482c10836) (w 0x184420e8231051a 0x324430a8a2b023e 0x2e7402f81810be2 0x47e601895080bf)) (q (w 0x338a02fcb7500bd 0x6066d089d3192e 0x8c616083cf1c11 0x34f467182c90301) (w 0xd3c6488bbd0462 0x17c02c86150c22 0x1c79c8bea8303 0x260c6738938851b))))) (q (q (w 0x34fc43d42b792ea 0x34f46b68e5513a6 0x3ec15683fc86f7 0x23c0768bdf183a) (w 0x2fcc14387090582 0x3c0426d8be681db 0xb7c04784af0fd6 0x155c1bd80ed0e8e)) (w 0xd545fb89eb1492 0x18440c08c91051a 0x2dd402f80590c2a 0x1db))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3758301189),(2,193137688850243785514731831302),(3,139653010587707),(7,15089733908562725355524),(8,136355080093915),(9,12396644404883387613209),(10,14462679741138857394201),(11,113261375897747),(12,113261375938718),(13,113262785314974),(17,954869784503271508),(18,1062978720179380399),(23,46734143561753),(24,136904701649097),(25,8707921675162345595042),(26,30789882634260),(27,106663500726279),(32,106663500726409),(33,106663500767378),(34,106663836401810),(35,109414427410578),(38,145140366901257),(39,1245321),(40,1116962530804588597),(44,9187514498682141180090),(45,8154307658476785270941),(47,76775977060028734246650043),(48,15089778950057228369924),(49,918838790206193823),(50,129758010237125),(51,8781713157805590405283),(52,68725584134173),(53,9408713264989821378611),(54,28110661563311823107014692),(58,13691617436),(66,14942214005766452543494),(67,846777897162416149),(68,1400997),(69,1148518522441580710),(70,106663500832914),(71,106664373272722),(72,113812473921682),(76,15772475593),(77,252231819259592726),(82,8523669551),(83,33538863112230),(84,69825901371471),(85,64079857656643871671869592),(98,106663500800151),(99,819753549076562071),(100,8523409194028849610910),(105,101553347930353202100764704),(111,10182836931263069331474),(112,10182981046451145187346),(113,10182981059645553156114),(114,10182981059645553180693),(118,76775977082550031253987540),(126,116558635663509),(127,534854176828936405283429826696),(128,36392018192444907669850653253516312723),(133,1252017190694215698),(134,103366643802272),(135,873798943896707223),(143,9371999958215322099796),(145,2066265037430329606163),(156,8389402701),(157,57732997009081030029770888),(160,130857387475107),(174,10182981076687983411221),(177,9187537016680277942459),(180,46734814511125),(183,127961291594075644193300841144209903845382),(194,828761849185181853),(198,67707668191693884584075357),(202,8302034752697594912969),(203,427872753006354440),(204,1270064574820999191),(206,698225990808482368784529850389),(212,7969853728537095381128),(216,990912328102264981),(222,116561924366499),(224,3136216738748392947737),(225,1297089471455674396),(226,8670983146620136677548),(234,1008894837821505688),(237,1342130966160039973),(239,8634085102639039438944),(240,1342132618984276011),(243,69521056876091379293651096),(244,579387977797812130688010534940),(246,562984042241630234),(249,8634112170970812768340),(250,71032730672951778725888163),(253,56628405944355),(261,11544076450),(262,999917877552496786),(263,1053944575775580218),(264,12081004709),(273,10847144912193109418018),(274,7600932357313507082386),(275,116560312827941),(278,100067236438178),(279,126455515504802),(280,8264970107970374582424),(281,569520729095499730035412328607),(282,14496292887),(287,64469099436978589936927286798714011652),(295,71335294344902343807885467),(296,918838790138970266),(300,8781713157804248031390),(306,810737553594581141),(307,120960574922953),(309,999917878022414515),(318,855786745484386458),(319,1071985919098699949),(323,828761849185190036),(331,314465787518850522659967598598),(332,737844302162181460226912567322),(335,13355507750),(340,1121526064688472239),(347,9371981919625543876732),(349,167129056133164),(362,53881573171235),(373,2089119),(379,810733705035440277),(386,4611938249145994944537),(389,828762948898160788),(393,3800470677032324751383),(395,66498779274516321725202468),(399,571989591960371222),(401,67103463590368790980288686),(410,100617462005913),(427,136903694655641),(432,8486506695383976550550),(433,2515256503451195987853398637674500),(434,8670969634171584471212),(435,9187469457727393538098),(438,6510313489),(439,1058450378587398298),(441,1071985918628880557),(442,954863183473573927),(444,1486237360290619461),(445,628943060792497348792563253400),(448,8707921672961711890605),(471,12147990681),(472,112712626946228),(482,563003286044237904),(495,1013431975909335200),(497,1148544913539260591),(498,126456186724499),(516,45084607799346),(520,8389451853),(523,1013413282600845465),(529,115708633899865784369771796588578694283268),(531,17114710203),(533,562996688169050185),(536,68726054101069),(537,11953868503918762827842),(542,123709958095001),(543,112163609419970),(544,129757339050160),(545,116561924366530),(546,130306356609221),(551,1468216364308684866),(552,1468229558850871362),(563,1035941177416278210),(568,8523489359),(571,12396644404883387613192),(572,1058450378654703779),(573,463910898357526553),(574,828762948897120277),(576,382836208453320729),(577,70729097265500169176367258),(578,8302034746648468652157),(587,423388948615307290),(593,8191345281054673428652),(604,1486240109874995269),(605,120960776314949),(608,1947341606001797800579367948124164),(619,130857454641328),(625,69823805015482680128946338),(627,101553347943871697564270624),(628,828762948695810071),(634,136904768757913),(636,129757943029936),(646,17114685627),(647,1513254010252525640),(648,1513262256791076940),(657,490942942623186994),(663,14757800629119163580434),(667,69825095778335),(674,123160135106733),(687,1013430326172106902),(711,8486502186286790852766),(714,4686035994707587719221),(720,4685909893919564496902),(721,986399931912011934),(723,117111478722713),(724,1416248420433146577084610746442140546137980934),(732,572025878663094352),(735,409874300838453321),(747,1947341606001797778061369811271684),(748,267426181461682414784704806918),(779,7379535382583099998261),(786,128651249950725),(787,100063678734341),(790,725132872629583952),(795,106663500783767),(798,963146972382850174830203944964),(802,986391685037899923),(815,17613853160288775911932482322849480708),(836,15704490083),(846,136904835915913),(853,120960574890180),(854,3615944675205281366052),(855,90069069184355891866329122),(856,914291204744372322),(859,104465887043750),(863,3431346628429523165204),(865,1062978718501462174),(866,833196170989060118),(867,72241988714110318246510746),(868,1468230108203991075),(886,846777897163325477),(888,9371999941715869622344),(890,7181492271),(908,1076489519061254295),(909,17114685647),(910,17114685615),(914,1144030867007455301),(918,999919526551707795),(938,136904701575352),(951,71939388288306286689861830),(956,17114579119),(958,571989592027619366),(959,6912786487),(960,14499438098204019703812),(961,13422329873),(962,14647012050793696116740),(963,8523224525002509672598),(964,10219793473103403728900),(965,14794631044877875544068),(966,15089787958356128956422),(967,855786745887121574),(968,22972025709544264563818502),(969,3252489),(970,68726054035529),(971,21104030009141027007087100420042047492),(972,14610163604140780027908),(973,14794640053176776130566),(974,14942204997467551956996),(975,3186987),(976,14351918195407746891782),(977,104465953955995),(978,14610172612439680614406),(979,20770729053268071102268319071845089284),(980,855785096552530073),(981,102816686710948),(982,3219787),(983,3252501),(985,104465887019161),(987,3252503),(988,3186971),(989,3219739),(992,58829375496247),(994,1801492629721169948),(996,3252519),(998,1062978719373877406),(1006,1053965472334954589),(1008,283757564930498568),(1010,16040058974),(1012,106663500726277),(1014,3252549),(1016,3187015),(1017,21104029974469940420186047504741089284),(1018,3252551),(1019,328793562345160729),(1020,117270416530940167951876100),(1021,3318091),(1023,106663500726289),(1024,11544092837),(1030,981891382267494490),(1033,1013431976714698909),(1034,127558852821199),(1035,237713202851774099552966148102),(1036,873800593164091450),(1038,8302034752697057771677),(1041,307042076882410848209233641476),(1044,75263454564296314324271250),(1047,873797294629208116),(1049,1053948976305422442),(1052,113261375971486),(1053,2535556243912981717750948202332164),(1055,113262516822174),(1056,463924641447403556),(1057,59380809244745),(1059,210470662604424519479910858758),(1061,100617462005910),(1063,8781690634858308944030),(1065,68725584339012),(1066,1013428677307342998),(1067,6936791021115424391316),(1069,846779546632339631),(1071,106663500726396),(1073,1148547113099509926),(1075,544968543952085028),(1077,17114603703),(1079,127006948999314),(1081,873798394140835894),(1083,6936804533563976679586),(1085,1035941175671111782),(1086,127558852567222),(1087,7248601133),(1089,1071985916682657955),(1091,132045178376490734318459689978039495606276),(1093,3136315825087020687397),(1095,68723436617781),(1097,8781690634857503539346),(1099,8389238837),(1101,15503630499),(1103,67707889552622769098694749),(1105,8781713157805590323373),(1107,104465954168979),(1109,118761551593629),(1111,8265123248502197551300),(1113,71939757218683061540380835),(1115,127008827916394),(1117,100065961246871),(1119,126457461932231),(1121,102266125508775),(1123,1062978718233223331),(1125,1071983718196175011),(1127,981897980142665818),(1129,918837140468826260),(1131,569483248557709473859642834972),(1133,23575750731575332442406918),(1135,1071985916481134748),(1137,123153825620021),(1139,119989023840512291612180484),(1218,7890099997760382392165378937634820),(1219,118760544854169),(1220,1071986469458452675),(1221,14462598659850004201478),(1222,1582191371073917402547305542893572),(1223,2089281327771555914135819929124868),(1224,8338914723447854104771),(1225,1008922878186094661),(1226,127008694321353),(1227,69826370822199),(1228,104466155479194),(1229,918835491201499284),(1230,8486511134105437519910),(1231,68725181620297),(1233,1541626551262151142884897198227460),(1234,1058470171944542364),(1235,1062978719374139562),(1236,14351864145614343290884),(1237,14499483139698522718212),(1238,1582216129875072045039775274549252),(1239,110514207400086),(1240,8389410861),(1241,846777347407741088),(1242,15772475570),(1243,463904850238169138),(1244,846779546229530778),(1245,999920078253678739),(1246,8633977016247445602376),(1247,81919790981202),(1248,1071961176664260774),(1249,1017924579749290053),(1250,8302007711304393064584),(1251,131404995747998),(1252,68726859587658),(1253,129208120066218),(1254,1071985917487964323),(1255,136904097570966),(1256,112161730027669),(1257,927837191354384408),(1258,7248601124),(1259,53881774612516),(1260,46732935602201),(1261,128658296373316),(1262,136904701452438),(1263,5302198277),(1264,16711999704),(1265,1121496924677259414),(1266,117111478861974),(1267,6107602949),(1268,3758489605),(1269,16712007861),(1270,5570592804),(1271,127007888842902),(1272,16711876791),(1273,1013430876934611104),(1274,123709958095049),(1275,1148544912062988454),(1276,16712007863),(1277,106664910282757),(1278,6912770084),(1279,843781),(1280,495452590436900937),(1281,1884165),(1282,68725987041340),(1283,140202431004822),(1284,1058467972921188506),(1285,120409812099222),(1286,16040058942),(1287,98959805005829),(1288,140204444491926),(1289,140202833780886),(1290,104465887043734),(1291,7181082669),(1292,69825498669118),(1293,140200283381914),(1294,252231819259576340),(1295,8191246112241733541896),(1296,128654940930116),(1297,127008492822678),(1298,16711852216),(1299,14227824645),(1300,16712007905),(1302,972891332455882905),(1303,990910679573176515),(1304,129207314800794),(1305,1121500773102297238),(1306,102816686727318),(1307,17114259631),(1308,855787295844245658),(1309,8523472958),(1310,918837140133372064),(1311,990910679573176521),(1312,16711852233),(1313,6044420523312590522178867751460883),(1314,127007083143318),(1315,14966317166),(1316,16711876789),(1317,69825498570784),(1318,136903694672053),(1319,9408843884774326386742),(1320,69825901084719),(1321,1148547113166889161),(1322,129208119943349),(1323,140203236507855),(1324,6912786470),(1325,7382818886),(1326,140200014946454),(1327,69825901346895),(1328,8080529691030267969683),(1329,1035941177416278213),(1330,67405768890801585246396594),(1331,71939794188723605458084010),(1332,8634085149369223168093),(1333,123709823844559),(1334,117111277166742),(1335,50583239729188),(1336,123709957939353),(1337,17114579127),(1338,103365905473687),(1339,328793561271312404),(1340,328791912003870740),(1341,1044962121103048879),(1342,121510263562434),(1343,1638537),(1344,127558852403363),(1345,6752323574330410852500),(1346,14228742341),(1347,274854729019061305799199555590),(1348,59380205264969),(1349,4464494904794943995929),(1350,122060287697055),(1351,8389484636),(1352,1008919577906888800),(1353,14646948997100780822546),(1354,68726725288021),(1355,131405465313438),(1356,414377900465627161),(1357,574474002033287802400930152614),(1358,70125667485961969869537416),(1359,14315015698961427202052),(1360,17114710199),(1361,104465417085077),(1362,113261375897724),(1363,69826169856038),(1364,1013431976446263449),(1365,8389484604),(1366,1076482920313839767),(1367,1121499673590669476),(1368,7181344845),(1370,62266542709692423493099581),(1371,68726725238869),(1372,8389484597),(1373,70730351788226115544768659),(1374,1044962120432017571),(1375,1071983718196240547),(1376,1013431976714739865),(1377,12818833502),(1378,1058469622456901793),(1379,11946729635),(1380,50583239802953),(1381,30789882757140),(1382,1035952722691031239),(1383,6912770101),(1384,32989107363860),(1385,12684599388),(1386,8560311681679344820360),(1387,846779546229661850),(1388,53881573138485),(1389,60480052191267),(1390,123707340300424),(1391,1008926177526521949),(1392,990909029500231833),(1393,113261375897751),(1394,7248314421),(1395,32989107363890),(1396,60480052543543),(1397,140202632339607),(1398,3136198723250170396697),(1399,999920628009640090),(1400,8389484580),(1401,102265051635863),(1402,16711590041),(1403,8265141264549907112090),(1404,8634076146023695663258),(1405,7248601141),(1406,136904298897591),(1407,53882177077267),(1408,117111277412505),(1409,855787295844262058),(1410,131400162828343),(1412,102266796671027),(1413,68725651234869),(1414,65289853400927223680278664),(1415,544975689636675609),(1416,15905824860),(1417,130855843790957),(1418,1121520017173283017),(1419,436900847075713049),(1420,8265096208206829166646),(1421,589330793994077820207731531930),(1422,1121500773102256288),(1423,8389484612),(1424,14832607357),(1425,122608164405407),(1426,562984042241605677),(1427,15168004259),(1428,17114579131),(1429,860218318844739606),(1430,69825297080375),(1431,69826169856094),(1432,15168102581),(1433,21103644621071707725002177566252072966),(1434,50583642480713),(1435,15168086163),(1436,15906611389),(1437,1058473471284887718),(1438,6912884786),(1439,17114652894),(1440,12818833518),(1441,46734613487686),(1442,50583239729172),(1443,563000536661114930),(1444,140203505017054),(1445,8523395668385687912600),(1446,572023680042229815),(1447,68726658179157),(1448,1013432526403297454),(1449,999919522189000811),(1450,68725987065885),(1451,127008492921033),(1452,16711852215),(1453,15168135351),(1454,9408767321931125080118),(1455,270248416993779748),(1456,8781695141208057634991),(1457,9408915959963302092986),(1458,122610244935854),(1459,15705358435),(1460,122059079803039),(1461,16712007893),(1462,2877912777172151681030),(1464,136903963353236),(1465,4464382312055480664084),(1466,2040009),(1467,1121513418224058514),(1468,136904298971334),(1469,2089135),(1470,2089167),(1471,17114292399),(1472,50583642480708),(1473,59380540809289),(1474,8781695137358424899760),(1475,100617260621977),(1476,524942193923226593986438406290),(1477,1040435979809480854),(1478,571990141984759834),(1479,11953976594708134690852),(1480,7382818854),(1481,1071984269764141232),(1482,8670987641972017627331),(1483,122060287893699),(1484,106665178718260),(1485,68010268694084402667577494),(1487,126455917600820),(1488,14497136735),(1489,855787295844245674),(1490,6577430605),(1491,69826371133531),(1492,837759151493054619),(1493,70729171056983362311127194),(1494,1148547113099706558),(1495,68725651185709),(1496,846779545692692634),(1497,68726725288027),(1498,579413369298807706251911594146),(1499,855787295844130979),(1500,64079857656643871470452887),(1501,4685896383120481574938),(1503,68725181423645),(1504,16711606425),(1505,1144037463138140212),(1506,122058811130002),(1507,562980743304069149),(1508,4611938249146934468633),(1509,1071985919434211494),(1510,69825498406943),(1511,69825498374175),(1512,499930348655099951),(1513,112162736890010),(1514,68725651185693),(1515,68725986730013),(1516,130307363242181),(1517,562980743303954461),(1518,8670825501939333480621),(1519,15906726044),(1520,1004406083547447455),(1521,1116991671687913527),(1522,1071983720075485350),(1524,136901748498596),(1526,103366442524835),(1527,1071984270166769859),(1528,65289853509026811628535944),(1529,15772180658),(1530,15168086179),(1531,15772065955),(1532,995399983804268701),(1533,1144040761404145734),(1534,7248633924),(1535,8633950013894020661316),(1536,123159329726664),(1538,1144042956669296708),(1539,69822746845220),(1540,1144042956669296749),(1541,8634085152667758051421),(1542,118760276246674),(1543,571987942693027887),(1544,1017936125225369795),(1545,1071983720075436230),(1546,8634112153374935605300),(1547,1071985919098699932),(1548,1040440927611838622),(1549,122060287893705),(1551,38387416644909388329082962),(1552,544975690307764249),(1553,1053942376752324662),(1554,990912327766794394),(1555,100065759666233),(1556,959367887847833757),(1558,8560293671679284551816),(1559,140202699415726),(1560,9150593986731625611357),(1561,279255616248537126),(1562,100067638714425),(1563,14499523693536048365572),(1564,127008694198474),(1565,382836758209249305),(1566,126458065084500),(1567,50583239802957),(1568,53332018872397),(1569,7379508327999987138612),(1570,1416267477408586064645015188729272055726391300),(1571,8486358059002946240662),(1572,151098332143503642042877495923767377002502),(1573,16711876761),(1574,66524413337645),(1575,2576175533993503016814243766910980),(1576,8523382150988729401494),(1577,83418980863148113956872210),(1578,1703910586891928834940339568640004),(1579,16711852185),(1580,102816619602077),(1581,16711999672),(1582,7181320242),(1583,21103076649220553042591711637287256068),(1584,9371999958213174616116),(1585,21103746045484012737152831666322980868),(1586,571989592027619350),(1587,382838407678042141),(1588,8389451821),(1589,9371756720948719034418),(1590,69826169856055),(1591,628943666177924526870420431049),(1592,563003286044123209),(1593,932356736383549611),(1594,270246767524782099),(1595,53882177216562),(1596,58829979541554),(1597,122060287697049),(1598,122060086370457),(1599,130857723101357),(1600,105015575634082),(1601,14647124667723489001476),(1602,16711999701),(1603,981854546077425759),(1604,43985364615193),(1605,252231819058339862),(1606,69825901322319),(1607,53332421550153),(1608,2039961),(1609,14351949740946371952644),(1610,128654940856372),(1612,129208187412678),(1613,50033483989069),(1614,28413151371725998458888243),(1615,1071983720075387046),(1616,123710024827006),(1617,91812979408932),(1618,7822257256847622438975),(1619,414377900465627165),(1620,71637525696216612669448346),(1621,16711999689),(1622,59379332751396),(1623,136905104203965),(1624,69825498677327),(1625,46734747705364),(1626,50583239565331),(1627,130857387704521),(1628,69825498406965),(1629,9371846778645333581906),(1630,3758391313),(1631,12212095882857438904326),(1632,1013432523383169186),(1633,13355565159),(1634,539806239365111299974458753179),(1635,127007083389081),(1636,1035896089720987684),(1637,46734143701000),(1638,900829332249911304),(1639,1022421581300023446),(1640,119860459299015),(1641,66524480495669),(1642,382846104259436564),(1643,490946789235949621),(1644,572018180873592857),(1645,1117005968963780728),(1646,842273746773549206),(1647,9150639029325103300719),(1648,129757943038125),(1649,927840490963058740),(1650,878301993499820183),(1652,8389042221),(1653,8389091373),(1654,98966449619093),(1655,855785096552505507),(1656,30789882658824),(1657,3758530567),(1658,8781690634857772146863),(1659,53332622811168),(1660,120960977551519),(1661,40136872591385),(1662,1071985367463542883),(1663,15772115107),(1664,15772082339),(1665,128106796474565),(1666,562982392571445274),(1667,1927017100693637863179502787624964),(1668,68727597391925),(1669,123709957996697),(1670,13624737989),(1671,990910679573160136),(1672,7382818851),(1673,122059281064089),(1674,1369125076133527560),(1675,68726724976685),(1676,61026653822984),(1677,960679252996409779283183140868),(1678,68725651234845),(1679,68725986779165),(1680,1013410530600124440),(1681,572009384780570632),(1682,200569863221943472370722406404),(1683,884741),(1684,1369125075999293448),(1685,3758530577),(1686,69826370789423),(1687,1013430876934578336),(1688,307032101584110996091390001156),(1689,75264229467177692486492308),(1690,46734143701017),(1691,1013420429359358105),(1692,38387416644891793995292722),(1693,16711950519),(1694,927843789497942074),(1695,572013781484757017),(1696,6166580459082882291210576099311650),(1697,7158192485145968394386),(1698,140203236384958),(1699,102816485245081),(1700,562982392772861972),(1701,1468216364308684869),(1702,1121500773102297254),(1703,5503361059),(1704,986405430141468826),(1705,445889352217042980),(1706,486421748863377444),(1707,905332938790838430),(1708,8154307660125851435165),(1709,8560302678878136615048),(1710,123709890928812),(1711,15906717853),(1712,7859159753297432559769),(1713,8302025742198999892116),(1714,123709823819924),(1715,123709756711060),(1716,1071986469257355471),(1717,120960977592474),(1718,927841590474686518),(1719,1724175665335251888982071854546948),(1720,6936795517017463398457),(1721,819742003801809045),(1722,9187491959788853690504),(1723,16712007833),(1724,59379332751380),(1725,1751954682080706564),(1726,4899495972),(1727,445903097857089556),(1728,17114652847),(1729,8560329705973257519266),(1730,436895898602479645),(1731,16711950517),(1732,441403896477818930),(1733,7248560181),(1734,1071986469256175665),(1735,68726724976693),(1736,17114579103),(1737,122059280818326),(1738,855786745685754026),(1739,170157302256692429612278710131862196502532),(1740,17114603679),(1741,1058467972988494019),(1742,188185324230183448801647394820),(1743,104466222612653),(1744,954876382378442836),(1745,860287046576799892),(1746,465521978620982868001753358418),(1747,117111142907997),(1748,1013431976714739913),(1749,990909029500354708),(1750,4685725226541284319257),(1751,117572721930475793989894150),(1752,571987942693027871),(1753,306277763768557604),(1754,136904768757944),(1756,927851486079336520),(1757,495452590437032015),(1758,8670825501388973662362),(1759,68725584338964),(1760,136903963353284),(1761,68725584339004),(1762,1058448727709048926),(1763,50583239802947),(1764,8523395661787611512982),(1765,53881774465043),(1766,14832083052),(1767,112162871140533),(1768,6913015815),(1769,855784546460942375),(1770,8191327246312715518101),(1771,126456656355490),(1772,123709756465305),(1773,102816686727321),(1774,12550856857),(1775,8523096095),(1776,123709890977964),(1777,8486331036855090561174),(1778,103912238227541),(1779,71032583243129772234465454),(1780,9371999958213577850938),(1781,436900847075696665),(1782,306275564543836180),(1783,69826169856062),(1784,990910679572979865),(1785,15052921508301967499330),(1786,15168135349),(1787,579413369261873683508621492378),(1788,7010609527556127703207),(1789,124808261599429),(1790,106665178718262),(1791,70730241040197231972810914),(1792,49515893021059882311932294552961187875),(1793,119988322814695694584037380),(1794,16040583295),(1795,8120606737),(1797,68726658179163),(1798,828761849184886891),(1799,878300893853974677),(1800,7248601156),(1801,1067454278904684692),(1802,563008784206307401),(1803,117111142949012),(1804,121510733455532),(1805,127007486189734),(1806,463901551501918253),(1807,269893900405549592242462785540),(1808,314468810276121417001933602822),(1809,13691756731),(1810,1067482319404376277),(1811,136904097571014),(1812,71939757254709658328064167),(1813,8670969634721742938284),(1814,9187406390847855640729),(1815,13691756725),(1816,69521425968616983659724952),(1817,918833841732681881),(1818,1148522371134767255),(1819,17114710175),(1820,102816619372694),(1821,71939794188730202393526444),(1822,6936804533563573944468),(1823,56826302738952797753155737),(1824,7969952814327376576658),(1825,1013427025690697876),(1826,544975688764145684),(1827,127008827957394),(1828,1040440927007817886),(1829,70730351788231612901539992),(1830,140203236507838),(1831,131407142961303),(1832,127006949236919),(1833,113262516953269),(1834,1144027566728003710),(1835,129756332286127),(1836,1040456322788171959),(1837,103366643867802),(1838,100617260679327),(1839,1040440376715141278),(1840,72241878051680066983215262),(1841,122060086567113),(1843,70729539829701160290918424),(1844,17114652855),(1845,117111143178393),(1846,113261375856791),(1847,120960574726297),(1848,9187406390848056967318),(1849,70729539964809149112033334),(1850,11073806404),(1851,70126036389318246668984456),(1852,131407411396759),(1853,10201006085),(1854,828762948562706592),(1855,1053965472335110204),(1856,118477608298068373619736582),(1857,842270998262964375),(1858,113261980008599),(1859,1053941277240696884),(1861,7181205540),(1862,100617461973140),(1863,136904298897589),(1864,824258248618221716),(1865,900788100899708953),(1866,76775054614717764373692574),(1867,1144042963648610342),(1868,126455917805636),(1871,38884422118876493016637470964534468754),(1872,1144037463138140284),(1873,68726658187317),(1874,959370086871089305),(1875,1121499673456427156),(1878,1071986467579470000),(1880,846777347407757476),(1881,112162468438180),(1882,8486457106853565988902),(1883,60480321019942),(1884,1062963875161923760),(1886,7859231810341714550933),(1887,8634085135075706159157),(1888,1148547661311893680),(1889,1040455773703495846),(1890,1144042963246678142),(1891,8486340043501166444638),(1892,614082339416987718616015650866),(1894,15503679651),(1895,846777347407757460),(1897,8265096218102433816648),(1898,9371999958215322828926),(1899,140203571937455),(1900,102265185853589),(1901,68010268667058955740266654),(1904,71333560143779537660231842),(1906,1053968765165731951),(1908,102266661453861),(1909,8191327246863545155742),(1910,999919528095088794),(1911,837769594369687609),(1912,67103500542411430606356636),(1914,1053968768856744060),(1917,1035930180956749882),(1918,98966248038457),(1919,1144037463138140286),(1920,1062978719843958959),(1921,544992183921860658),(1922,9150422829055064604764),(1924,124259311042747),(1925,562984042241630250),(1926,12080611365),(1927,8191345281054807646380),(1928,1053942376751988790),(1929,129757875929263),(1930,8523251547150365376687),(1932,837769594772881471),(1936,8302039250797919174832),(1937,972886384183623829),(1938,1143997876692131849),(1939,106663500767381),(1940,1013430876934578335),(1941,589329282504779927391449628818),(1942,1116992771199557683),(1943,46734747664413),(1944,15033155601),(1945,382851052867067929),(1946,140203504943294),(1947,81919321194564),(1948,1008922877246545978),(1949,846776247694688277),(1950,1035950523265114306),(1952,1013430876733087897),(1953,7010587004609114611861),(1955,927842140230459543),(1957,136904298635417),(1958,6715425551243256021044),(1959,7600887321317233541270),(1960,21103583714416332946942206356913963012),(1961,57430913236225699318259861),(1962,8670983147167812116655),(1963,117110539198617),(1964,9150639002940380889148),(1966,905332938790682775),(1968,68725181472797),(1971,71334925378498971968291012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456874 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20bc01b818d1075 0x39c419589fb0ffe 0x645528da110f6 0x156441c8b651b72) (w 0xd3c4f883e50462 0x17c02c86150c22 0x34fc49a40fb9922 0x39cc73389bd1c2a)) (q (w 0xadc76a81f31d8e 0x1642f88c9101f6 0x1ab202fc0ed00be 0x2dd402f40ed840a) (w 0x184c594805880bf 0x2546f3405f80be 0xdbc04640fb8126 0x3ee07d815f0e5a))) (q (q (w 0x28f20c0c2c70381 0x378425141c1857a 0x8c61748a6083e7 0x1b42146c0fd0715) (w 0x392a156ce7917be 0x32444f88e3102c6 0x17c300857300b2 0x58e378894280b3)) (q (w 0xade3498a970d1d 0x640238e611e55 0x1cb407d80250036 0x2542d185aa81f7) (w 0x32b44a243e5812e 0x198c3328bc48837 0x6c00c8bc4883b 0x168e23089908947)))) (q (q (q (w 0x2f7c44981591411 0x3ee39680fb0e06 0x57c15b8419008d 0x1a4a30cc5ab0b5a) (w 0x2e12022c045008e 0x6c22b82c10e1e 0x18642a28e9f056e 0x16434c80fb008a)) (q (w 0x107440a8ecd0e5a 0x3ee02c86990e5a 0xadc41f89c70d21 0x19ae5778aba88af) (w 0x1bc627f84fb157d 0x17bc130818f0c89 0x1a641e584568c8b 0x1a6440a80fb00b2))) (q (q (w 0x19ac4dd40fb80b2 0x127c322466b82c2 0x19ac2d98545012e 0x198420e81611376) (w 0x3ee02c80fb0cca 0x1b3a20dcaf10835 0x714322c2550dd6 0x18ec3a741c58e06)) (q (w 0xafe34c82bf14f6 0x6c1e58a751735 0x177c71182c3057e 0x19ac022861903e6) (w 0x16407d81c50d32 0x7ce0af8af8808b 0x1140108a810032 0x3ec02c8699038a))))) (q (q (q (q (w 0x7162328b78808b 0x11607d8059008a 0x10720e2c1c500b1 0x11433081c50cd6) (w 0x28a2022c0fb00b2 0xabc34840fb8d32 0x37dc1c641c58556 0xafe72482b6855f)) (q (w 0x107628085050d1d 0x9820e2c1c50461 0x714414423184f2 0x118c22b89eb057e) (w 0xadc2ab8757069e 0x16434c8045083a 0xafe5408018838b 0x11434c841d038a))) (q (q (w 0xba415741c580b2 0x71222bc093011a 0x20a20e2c0450c2a 0x4022abc6650cc6) (w 0x1d3c2ab86110ab2 0x71402289eb0ea2 0x1a644fc80590d32 0x6dc22b410180b2)) (q (w 0x1994330810102be 0x16402281c50cc6 0x4065c48286808b 0x1b446868bd90da9) (w 0x9ec1c541c59a1a 0x9ee16d88d30752 0x155e4bc86d912fd 0x156633185a30035)))) (q (q (q (w 0x287a2d1cd8b1225 0x18a230cc44708da 0x2be225fc4c5097e 0x25d231dc4fb0832) (w 0x34ac45c466b94b6 0x1d6634d80108e5b 0x16ca3f5c6131651 0xb0c39a463b8c76)) (q (w 0x20a62e58b46903f 0x1de2413c785104d 0x10bc4a3482f8c26 0x20de12386b49063) (w 0x8f241dc665050d 0x7ac1164893843a 0x128e00b84a291a7 0x6cc0d7863b140d))) (q (q (w 0x184c41784a30eea 0x235608a8d928367 0x20bc25183d71e69 0x150a0d9c1b30c26) (w 0x2d8c3b8482f8842 0x6ce30981b30fd6 0x20ca309c7210ee1 0x1fae00d80170032)) (q (w 0x1cd2419c3dd0ee9 0x2552451c6eb1146 0xde441b48319062 0x24dc6a4891086f3) (w 0x24bc6c78908906f 0x28445758b789323 0x1b3c26886d49343 0x22ce0f887471166)))))) (q (q (q (q (q (w 0x26ee2b081150945 0x268a4dec52512c9 0x175a4d1c0b302ee 0xe743a287991906) (w 0x2a3c5558ba505e2 0x2bc40ff8a170ca6 0xb3406782fc93f7 0x144c2464a078686)) (q (w 0x1d1c20f451388b6 0x28461e889c69413 0x255a23ec47d0a7d 0x2b7c4b1896d0b6e) (w 0x16f62de8dea943f 0x2636224844b1319 0x7c4e78f3d0ac5 0x28ae2a98e41017e))) (q (q (w 0x2540da8a631c4d 0x15b41b089ce94c3 0x29865308d7286c3 0x1d8425e816d1c3d) (w 0x2546b94a758eba 0x252253dc36114c6 0x36fc29f8a81885e 0x258c36c895e952f)) (q (w 0x2aee60489829567 0x27aa577cc23124d 0x264c29d4af98d32 0x202c23b4b07929e) (w 0x2d9658c892696c7 0x2fe14380bf0201 0x2c1a5b7cc871305 0x1bc2f54b078a4a)))) (q (q (q (w 0x2ce0598b46970b 0x37c1798d7b0e89 0x2a7c3c587b10166 0x14ec13b8177098e) (w 0x2ce2928dc30eba 0x24744af87051541 0x45472742f38366 0x14f2522ca45196e)) (q (w 0x6d415b4b8981b2 0x172c4c14b9b8ab6 0x13645b84b9d92b2 0x11647184bbd8aa6) (w 0x33643d04bd98a02 0x31c45aa8d1b188a 0x1db42f88bc497cf 0x6c00c801717d7))) (q (q (w 0x3026290848a9807 0x4f228dc51b17e1 0x356a0e7c0f5039e 0x36e260ec5890d3e) (w 0x36c57189dd19aa 0x6400d80170046 0x3a524eecce313a6 0xf4c51a89e315fa)) (q (w 0x2b8c41c834f065a 0x30ac4eb80229857 0x36e443d82050ca2 0x338c4fc869f0d32) (w 0x6441c801713c6 0x21ea4f1cae30036 0xee419982c7136e 0x30ae4f18d6d1caa))))) (q (q (q (q (w 0x1a643a8835913b9 0x35b419982ed1856 0x6c00b881913c6 0x6c00b8b770032) (w 0x5c5bb47518032 0x8324eec01b0032 0x10460e861f0aee 0x6400d8017008e)) (q (w 0x8363a889dd008a 0x274c1ac857b01fd 0xbb40208ae3005e 0x6c00b89dd0046) (w 0x3fe1068db90032 0x2ddc1bd8b990201 0x338c1aa8af915ea 0x6400b89e301fe))) (q (q (w 0x170456440ff8036 0x2a9401181018a4a 0x36e40d988cf16ee 0x6c00c80170d3e) (w 0x15dc54e420d81fe 0x2b246dc437b96d6 0x2a9429285c106f6 0x233c1068b6b0046)) (q (w 0x11c02080ff0366 0x10600c801b002e 0x128a07fca5d10e5 0xe3c6e1420d948e) (w 0x338c50d881886f7 0x6400b806b059e 0x16ec5d744a38036 0x32c446d862a8ea3)))) (q (q (q (w 0x11c3308f2a93bb 0x278e00d8019002e 0x2ed254ecdfd065d 0xabc0b2806f0756) (w 0x6400b8ce31732 0x320c3a242af8036 0xe5c6cb43ab83fe 0x227c6dc85f1140a)) (q (w 0x284c4f2858f1522 0x87461983b7076a 0x1fa401b8ae30676 0x6cc467867d008e) (w 0x6440c804119b6 0x2ad21dac01b002e 0x2b8c5488a0514ba 0x21cc50981b3119e))) (q (q (w 0x6400b8ae3076a 0x268c3b143b58036 0x10c429d84290ce6 0xed22c7c5c11b7e) (w 0xe8c662476396ba 0x338c16281b30946 0x64167881900d6 0x8c3b1801b002e)) (q (w 0xdc0fb81fd0b1e 0x1d1463487ff0fd2 0x19440d988cf154a 0x128e00d8019002e) (w 0x13c420188270e01 0xb4c168884114b2 0x194419d821d15d2 0x128c57889fd01fe))))))) (q (q (q (q (q (q (w 0x1d943f4803715c6 0x2a943a2806b19c6 0x5c0208cdb0ca2 0x1faa035c01b0032) (w 0x2a9470583b50a1a 0x14940118a131522 0x5c0d988cf00d6 0x1ae571801b0032)) (q (w 0x1bf43f08c6917cd 0x12c1a287690eda 0x36e44e985f11522 0x27945368bc50ad2) (w 0x1fa401b8ae3181a 0x6c00b80470ffe 0x336c0358e550032 0x285400340ff8082))) (q (q (w 0x2ba43b38f02876b 0x2a72251c7430e7e 0x13bc342458f878e 0x3952277ca5f0df6) (w 0x1e92342c06b1806 0x8741df83c109de 0xdc1d98d431ada 0x6c00c80170ffe)) (q (w 0x5c5f5806b1caa 0x1ac72a80190036 0x16542d4876a8ec7 0xdc40c8ab500a2) (w 0x6c00c80170ffe 0x336c6718bbf0682 0x163c43945958082 0x1bf43d283c10b53)))) (q (q (q (w 0xdc57188390df6 0x1d8c2ca86850ffe 0x6c00b80ff0046 0x209e0358e550032) (w 0x1e941e1821d09dd 0x174c54c47e38fc6 0x337410089d30f32 0x1a0443982370e7e)) (q (w 0x1f8c10d83bf0526 0x1a1441387690346 0xd045df859506ba 0x2b8c41c876319c6) (w 0x39543ff87e9006e 0x8c0208cdb00d6 0x6400d801701fe 0x1ac0528e548403))) (q (q (w 0x2b8c41c85a88527 0x1a1600d8019002e 0x14f42ffc5cb0bfd 0x1e1440d80af1b7e) (w 0x1d0432d878d0636 0x8742518ae909de 0x344414986850676 0x1fa401b87670346)) (q (w 0x336c0358e550ffe 0x5c07f80230082 0xa4e10080190036 0x16d40c686011c55) (w 0x2bc6df853d101a 0x196c322831b0f0a 0x193c39f87410cba 0x197601187e9006e))))) (q (q (q (q (w 0x5bc0c6855f1019 0x100c2058db90a76 0x2b8c3a288e70892 0x11c3ff87e9006e) (w 0x1a0c3b486fd14be 0x5c0118dcb043a 0x1ac72a80190036 0x8f40fc8b6c831b)) (q (w 0x113c085804b161e 0x1d0c61b85270636 0x19743418dcb031a 0x1edc07f80230fd2) (w 0x1bbc1ae82010fea 0x87419d8b2f0fd6 0x1ffc01b83c11316 0x1bf400d8019002e))) (q (q (w 0x39541498a5f0ed2 0x16a40208cdb00d6 0x6c00b8ae31072 0x17042ff418d8032) (w 0x100c3c6853b1036 0x1d0447383130342 0x874781831d0946 0x28ec37e86850676)) (q (w 0xdc0c6876b0eda 0x1ac72a87ff0fd2 0x3fc011804119b6 0x80400c801b002e) (w 0x2d341128872831b 0x8c0c688190b2a 0x6c00c801701fe 0x1ac72a804119b6)))) (q (q (q (w 0x6400d801710be 0x3fe25f853a80d7 0x1bbc03589e310f5 0x5dc13b8d30831b) (w 0x21ca0fcc2fd05f2 0x1441dc8ce31a86 0x5c40c8c030766 0x806020801b0032)) (q (w 0x98c0bd8ba51b39 0xe141308aab151e 0x213c32788b70cc2 0x1ac43d87ff0fd2) (w 0xe8c5cc835d154a 0x6400d83b30402 0xaba112c01719c6 0x1c0c37787eb16a6))) (q (q (w 0x8041d987690be2 0x894377806b10f6 0x832100cc03154a 0x1b7c3ae418d831a) (w 0x1d7a112c5d3041b 0x2ae43f542618736 0x6365528201031a 0x1d144e980b91c89)) (q (w 0x26a46418f41019a 0x1e640118425061a 0x7f45ff838f153e 0x5ec2e081f70406) (w 0x2aac5488ce30b6a 0x2a3c57886d90f2a 0x1fa401b8e0b1572 0x6cc46787eb0ffe)))))) (q (q (q (q (q (w 0x213c3a3886319fa 0x21ec4fb8db90e16 0x6c00b804700d6 0x20e40c68e550032) (w 0x5c42f804119b6 0x10200bc0190036 0x1c7438d801985d6 0x154426d89d08037)) (q (w 0x22414640238a9a 0xd2c18440378612 0x11e26d854c8083 0x1db205cc3550ead) (w 0x16620c6c7690542 0x16ec39f875d0d52 0xbe40bb8c548403 0xa360ff8009006a))) (q (q (w 0x5ba11ac23518c9 0xb4416987850932 0xabe30487768527 0x1ea2175c0f900e9) (w 0x198459d43138692 0x128e75f8efe8933 0x272a25fc45b1825 0x143427e8ec31c52)) (q (w 0x157e330870d1692 0x16ac0c186611349 0x165651884ad0c22 0x159a2d4c77f1201) (w 0x1c3400b45ff9982 0xf2c1fd465d8e1e 0x147c39946859c46 0x5542d846a98dd2)))) (q (q (q (w 0x244047801682ab 0x6dc5b4408d811a 0x158422e8590811f 0x23c41f40918ace) (w 0x5a36fc86f0d2e 0xf2c1c247638796 0x1ede50483068ecf 0x107a3f1c5f3129d)) (q (w 0x56c51c441f88c6 0x119400b83a30796 0x107415b47e990de 0x1076144820a856f) (w 0x1542271c4e3002d 0x15723f5c0f90bd2 0x157430385631736 0x1aa3ffc66308c6))) (q (q (w 0x31da035c3d707aa 0x2cb4498465b8cb6 0xeec3b5480d923e 0x9745d843bb8dfa) (w 0x36406884228dfb 0x14946df853b0856 0x6160c281d48847 0x2320eace23070d)) (q (w 0x187400b40ef81de 0x20666a787848857 0x36f240dc17311b5 0x6dc00b482787b2) (w 0x20e63b8877316fe 0x213e515842113f9 0x15b42b1859517b1 0x5fc07e88bb02ca))))) (q (q (q (q (w 0xf1c1e480170182 0xc241c287670716 0x2fa41d183550112 0x13ec36a459585b6) (w 0x1b5426884b090bf 0x1c5c5f244d18d9e 0x21ce16d838a90c7 0x1c263838709002d)) (q (w 0x49c09480af01c5 0x227e2bf874e90f7 0x5a174c2e90119 0x166a306c60d0c1e) (w 0xb7c04648b78b6a 0x20bc24648db85ba 0x5260a4836a891b 0x1ce2417c2c11cf9))) (q (q (w 0xf541fe48e7941a 0x2e1c62849a38582 0x269616c8335022e 0x1fec04285fd0971) (w 0x91e27582470fa2 0x12e615982a50e69 0x8b2275c9bd12b1 0x119440a86950cca)) (q (w 0x26f663589588ff7 0xfea021c1190085 0x31b44ae411987ae 0x32c04649d192be) (w 0x23cc4ec894c8197 0x34fc4ae49d39212 0x2594479892f123a 0x27964e9891c93c7)))) (q (q (q (w 0x246c475802f1231 0x32944ac49f79202 0x1f8e3f1894c9463 0x29b6486802f11ed) (w 0x311a548c1b51c69 0x2a7600b811307a2 0x360a536ca6d1285 0xb7e16c82df10de)) (q (w 0x253448484811239 0x18243b8448191e6 0x2ad665d8958954b 0x184c1f0c3e1002d) (w 0x2fba309c77514ae 0x16346254a5788c6 0x1d1c16e82de95c7 0x259c0ef896e85bb))) (q (q (w 0x21bc2ad8b8a83bf 0xadc1928dc885bf 0x1a4e72883d10d26 0x271c17182e50dbd) (w 0x119463d81b71c5a 0xb7a36fc57b130e 0x1d1c71642df914e 0x119416f81b70dbe)) (q (w 0xd442bd8c7b130e 0x4460888e4685bf 0x1bfa1a8c3cd07f1 0x33c236fc0810106) (w 0x3a42437c21d0666 0x17942a848a781ee 0x7bc6f1498781ea 0x19d24e3c7470656)))))))) (q (q (q (q (q (q (q (w 0x2cee39f875d0a66 0xba25a4c57110a9 0x2e744b742e985ce 0x2cdc5f9808c96a7) (w 0x2d76617855c966f 0x5f60c3817d0df9 0x15920c3c5250b7d 0x25222dfc4590af2)) (q (w 0x5925b4c8fd1c8a 0x7c0b2401d803a 0x2b6056808c803f 0x2320b2c2e50119) (w 0x30c04640c18182 0x5860b0808c8187 0x232074c0e90119 0x39c04640eb81d6))) (q (q (w 0x46e08d808c81cf 0x2320adc15b0119 0x3c4046415782ae 0x3c61718164811b) (w 0x209a0b2c2d90625 0x56c22b42e585c2 0x115e188858e8627 0x31ea028c74b00a1)) (q (w 0x18cc0e0458f8aea 0x3c9a0e0c5e71aba 0x1ab2319c6630cca 0xbf2413c73f0e86) (w 0x335a5bbc2cd01aa 0x19e4745882304ee 0x36fa5ccc34115ca 0x17e458b40b38166)))) (q (q (q (w 0x17e46ef862a962f 0x2ec606a853e975f 0x2e225dac4111ea1 0x15a43234bc58baa) (w 0x2f965d28c3e97b3 0xff25f5c06b0ee9 0x353a5f7c1d3069a 0x24aa5ffc1ff104e)) (q (w 0x24b449c85c1166a 0x300e5ba8059125e 0x1b12606cac91255 0x15b452487531612) (w 0x24cc6018917043a 0x40c14f85628d8b 0x874601856d0d8a 0x15b44f88933122e))) (q (q (w 0x74457946c59806 0x1a6451489308ea7 0x236c3a44a298d8a 0x28a43108f389807) (w 0x27843624a298a62 0x24b460ec56d1827 0x2fdc0464a299452 0x30be2bf89e09857)) (q (w 0x30744968a291689 0x1a644f5890301b6 0x24ac60e892d0d8a 0x304c2bb857b11da) (w 0x1b162c689f08aef 0x1b23abc34f0ead 0x16042a7406d8ce2 0x126445188c29453))))) (q (q (q (q (w 0xb1c19b8bc69827 0x312e37d8a00983b 0x314619b82c71b61 0x150a62ac1ff0cf1) (w 0x37419b82c70d7e 0x245c5848b728d7f 0x2dce4818577126e 0x2612635cddf0385)) (q (w 0x2a7c446867903fe 0x35ea4c2c8c110a2 0x2a7c4c2873f1762 0x261642888c1111a) (w 0x81c33d86e51731 0x24dc42888c1130a 0x376476449858aee 0x17340bd892f1262))) (q (q (w 0x150c48b87430a4a 0xbb406e86bf1e5e 0x1afe2988577126e 0x24e254dca9b064d) (w 0x24e25ccc73f0862 0x26145cc853b0ba6 0x1b8c49c46bf8d7e 0x1bec6dd498595ca)) (q (w 0xd046d946fb94be 0xbb42bb89371dd2 0x2e6626c843e94bf 0x291470b8d6508c6) (w 0x311410989310d2e 0x22346288c0f0636 0x15dc49b88511182 0x301c6a04bb191da)))) (q (q (q (w 0x33406780af1762 0x37b43a086571af6 0x1c0c77483410cf2 0xbb4446867d0cc2) (w 0x1f2454f86bf125a 0xe743ce87d90f32 0x33a44c288c114be 0x214449c8577126e)) (q (w 0x19e2057c2ed1df6 0x38dc69e46bf8756 0x19444998d810abe 0x2c2460e87990d7e) (w 0x1c144978aa1122e 0x33a4057893b0366 0x2144460888d1272 0x26142bb893705da))) (q (q (w 0x2ff436c8938815f 0x1832057c0af126a 0x261655486bf9dae 0x157208cc1cb0231) (w 0x7a52fc56908ca 0x725d8c0c5035a 0x26645d8cbb1035a 0x31641a383c7146a)) (q (w 0x31de1dc888898e3 0x1cca63dc70b084d 0x2cfa643c69b0a2e 0x2cfe385873309ee) (w 0x1d264bc60d0eed 0xfdc0e88ca58586 0x23e2660ce2f07f2 0x336e19c8cc58db2)))))) (q (q (q (q (q (w 0x336e66d833911f9 0xb64400856d1771 0x28cc6a68a4d0662 0xd142ab833f1226) (w 0x28ce66d8aef11fa 0xcc451983ad1b3d 0x28ce47e833f1226 0x6146f18afd017d)) (q (w 0xb0c75989b30412 0x2be416c8073075a 0xb64563820a95fb 0x152475c84de958f) (w 0x79c1f585150a8e 0x2b1c5578da31d66 0x394c1e8851595fa 0xb6457c8a4d1466))) (q (q (w 0xcfc1a289130aae 0x2bbc19886d711fa 0xb6428a4a3399b6 0xf4400b8c5b13e2) (w 0x18c57e4515879e 0x79a031c073075a 0x353403188010ada 0x1b5c4f88c5b0a2a)) (q (w 0x3a1c1a285570662 0x2bbc5198cc5067e 0x37bc55d406399b6 0x25d40b283b307a6) (w 0x307a28ac06312f6 0x2dbc55d89570a4a 0x25b45808ab3143e 0x2b7472889a507a6)))) (q (q (q (w 0x29fc28a897b02ca 0xf4c0b2451580c6 0x18a526c0631467 0x321c74b4aaf822e) (w 0xcd42df82130a0a 0x145403186d7155e 0x394c0b24515949a 0x2abe16c8f4e949b)) (q (w 0x2b1e1e783d1002d 0x145603185151499 0x2bbc19d8af50aad 0x155a28ac0630a2a) (w 0x244c57ec3411922 0x251228ac0630a2a 0x1b644a94b6f8db2 0x18c57e8e869773))) (q (q (w 0x32440314afd8a2a 0x23645da8970983f 0x34ba66dc6d90dca 0x1b644b44cdd8b16) (w 0x11042df86a099c7 0xfac18345bf89f2 0x293408b82d90b7e 0xcd40b28dd703ca)) (q (w 0x2bbc03183310dae 0x2bf460f85570676 0x38bc1f58eac8b7f 0x14ec50c899299cf) (w 0x2b745598adf0a4a 0x339c6b08bb9134a 0x394c55d8c8714fe 0xcc436b83b307a6))))) (q (q (q (q (w 0x2bf416c8b870cba 0x307c2ab833b15de 0x5942df80630a2a 0x307c2ab833b15de) (w 0x1d2031c06315fa 0x3d9c63f8515903a 0x31fc24f85148b7f 0x145628c876f0c06)) (q (w 0x1dbe36c86e503d1 0x157408a8111056d 0xafc08d41118ac6 0x20762318465023a) (w 0x197400b82c10e69 0x197452b811a9327 0x307e1eb8e4c95fb 0x339e32e8d691325))) (q (q (w 0x38bc079813b07f1 0xb0c6ae413b86a6 0x33f62e080b299e3 0x25c2688c5e716e1) (w 0x6cc0034d1b8db2 0x2aca698c2ed0c42 0x34c61ca8d31140a 0x13e639a84f90e45)) (q (w 0x1c8e30a8611002d 0x34f62b481011771 0x236443487f31269 0x34fe36c86e3114a) (w 0x197434a8c87107d 0x23e34d845d011e 0x3a1c28480db0919 0x338c2e58a150c52)))) (q (q (q (w 0x158c5dc85f10ae2 0x13c66289ef0ace 0x23c34d845d198e 0x47457e408f8dae) (w 0x1a6c22e8abd011e 0x2e9c559408f96de 0x3974346848d9416 0x4743858abb0dde)) (q (w 0x118c24646958cba 0x1bbc34a811d01e2 0x12363858abb0cba 0x1bbc3468b41065d) (w 0x1c2c55d865d023a 0x182c2b3846301e2 0x197408e848d19c6 0x18d47898016891b))) (q (q (w 0x33d231ac60b0c0e 0x2ba346c22b199e 0xb8460884211972 0x2c3a057c74701e2) (w 0x155c6628695840a 0xcbc1a7834d0426 0x186c55d80af0652 0x338c50a8e87011e)) (q (w 0x1b5c2b385630c6a 0xd3c34a8556815f 0x39741948cc50426 0x2854743808f170e) (w 0x128c10089348d2b 0x2aec34a82e11972 0x2acc05780170c3a 0x2854743868d0e46))))))) (q (q (q (q (q (q (w 0x158c31a8ce30be2 0x2be36b848d0ace 0x184455d8a191565 0x2bc1d98ac707a6) (w 0x159c2b1863519c6 0x6343b740af8dae 0xae40dd83fc8403 0xc94025823d024e)) (q (w 0x1a5c03182130642 0x45c08d8cc50cc6 0x2afc04780af0206 0x182c00b40af891a) (w 0x198c34b43218c0e 0xc9655f811b064a 0x1a52251ce51015d 0x118c07884a3023a))) (q (q (w 0x5c43b74635815e 0x49c26181970d1b 0x391423a8a3b0eda 0x1a6466285570096) (w 0x40c40e81170662 0x5c1978327051e 0x111c04786351832 0x2bc23180f108ca)) (q (w 0x11c434646358946 0x11d409387e10986 0x33142ab804b1c8a 0x207408b83310d32) (w 0xcbc193828f0206 0x111c0478c19002e 0x2bc23180f108ca 0x11d231ac6350946)))) (q (q (q (w 0x1a36025823d1b1a 0x1b5c3468b871989 0xcbc10983290662 0x123404780f1023a) (w 0x474197868b088e 0x118c07884a30c6a 0xf8c527408f815e 0x23c55d877b0622)) (q (w 0x2bc23180f10946 0x29dc662408f891a 0xf8e1028c06815f 0x35c3b0817514f1) (w 0x74c51e4175873a 0x336437b8cc5126a 0x12361608b2d0ed2 0x83c51e863f0b55))) (q (q (w 0x17ec0648ab30966 0x28ec24683b90be2 0x1a6c5b7808f15de 0x147c1608093012e) (w 0x2ee2246c6d71e26 0x12c2a8812901b2 0x190431f8cc51baa 0xfec1a981bb0c72)) (q (w 0x1d474383ad1982 0x12343b78167183a 0x1b8c36b8f130a3e 0x1a6c5b7808f15de) (w 0x18c160828f0126 0x1da43728be6891b 0x1ec03f85f713be 0x18d64528e208947))))) (q (q (q (q (w 0x1d2412b866302c1 0x1a2e16d8a39070a 0x1d84559838f041e 0x174468f8e870be6) (w 0x128c3b78c1d16aa 0x2bbc371848d19c6 0xa3c34d8b6f011e 0x18fc0e88ef0891b)) (q (w 0x12cc1fd868b0c82 0x147c0648ab31c5e 0x3a1c78985f10bfa 0xf046288ce30eda) (w 0x2bbc36b848d179e 0xb040498097011e 0xabc1e28ce2891b 0x3b5c55985f10a12))) (q (q (w 0x1c3c36b81b31c9a 0xabc2468aba855f 0x14c36c8634855f 0x1db437185f90ede) (w 0x34e431a43c59476 0x36c43b780530732 0x2aec51d820f059e 0xabc1d983c907aa)) (q (w 0x2bbc33e86e3051e 0x197a157c063011e 0x6842ce859b081e 0x1d6c1cc81dd0212) (w 0xdac1b88c330632 0x2acc0a58083059e 0x1b8c0c983e70366 0x21a410783b315de)))) (q (q (q (w 0xe640a441098dca 0x2acc00b84e103d2 0xecc37181b307ae 0x388455d41498dca) (w 0x42461982190292 0xb3c36c88a511b2 0x23c577867d041e 0x4261d98063055e)) (q (w 0x3d5c1878f371771 0x12c1d18cc506a6 0x8f40fb86731d0e 0x301c14a8743058e) (w 0x5265b78c0f0432 0x2acc67184650a29 0x2bbc36b85fd179e 0x52431a414b811e))) (q (q (w 0x23c577867d11b2 0xecc3b6814b0ed6 0x2aec1e5865d002e 0x1a6c157810918f6) (w 0x13ec2df410980c6 0x4220eec5190a2a 0x34f432141098db2 0x32461c84b5099e)) (q (w 0x254559808f0be2 0x125461c40c98a32 0x171c3b0816d0b3a 0x6343b683c10ede) (w 0x1b8c64b8abb0192 0x2dbc157808f15de 0x138455981090d36 0x2f3c10040c98e1a)))))) (q (q (q (q (q (w 0x351455d42018dc6 0x23c5778b550402 0x32467184e10212 0x17cc7268aba852b) (w 0x32467182950be2 0x83a064cab30212 0xefc167876b0292 0xd4c0574149981e)) (q (w 0xe3c0b9817707f2 0x30742e38e870ec2 0x338c0e581490ede 0x393455d85f30bf6) (w 0x23c57786e30be2 0x424031869b16de 0x32400b81931566 0x229465f40af855e))) (q (q (w 0x103c27686a5093a 0x1d840b6859d0b36 0x2cca14ac0530b8e 0xb1c146875b1906) (w 0x2ee47ab8e871eb2 0x21a43728b430f32 0x13c466c86f7198a 0x1dbc03d807f08e2)) (q (w 0x1da4596820f052a 0x2bbc33e86e3031a 0x1a6c5b7874b011e 0x5c0c98ab300c6) (w 0x1fe05782af0192 0x1fc55d861d1c99 0x42415780c9002e 0x10645a8832280ff)))) (q (q (q (w 0x1d1c174869719c6 0x1dbc1c38df90946 0x3a1c7ac839d071e 0x1b8c04a815f1332) (w 0x1bbc0a481090e96 0x83c3b683c10ed2 0x1a6c5b782af165a 0x2aec0478aef00c6)) (q (w 0x2a1a057c07f0366 0x2364057801709c2 0x1da40a4867d114a 0x1a6c157876d0782) (w 0x1fc0d98abb00c6 0x2be36c808f15de 0x3266fc8e5f02c1 0x2ee218cc15f1331))) (q (q (w 0x2d0c0668ce31ace 0x341c17e85f708e2 0xb1c1ce82050ede 0x83c18c8e871eb2) (w 0x1b8c0c986350772 0x524084874b0cfa 0x2dbc03f81b31576 0x23c577869b00c6)) (q (w 0x1b9443488d9015e 0x3244cc43238db2 0x34fc74384650746 0x1dbc31a8ce3183a) (w 0x1564270814b03ba 0x2364191865d002e 0x52405785f10db2 0x1fc0d980651576))))) (q (q (q (q (w 0x1a6c03182af0212 0x2bbc33e86e30dae 0x205415f4065811e 0x197452b81610cca) (w 0x300426a85b080ff 0xe1c71187330a3a 0x197452b807f05d2 0x1fe36b806519ce)) (q (w 0xf2400b865d0ff5 0x1fe032808f00fe 0x18c057cc0f0789 0xb3c1dc8ce30cfa) (w 0x3260478aef041e 0xee4671867d015d 0x23c577820f059e 0x2aec03f80c8815f))) (q (q (w 0x1b5c0328ce70366 0x4262f98b2c80ff 0x16e20a5cb3f1325 0x2acc16087370a12) (w 0x338c0a58abb00fe 0x197436b806519ce 0x19404787fa80ff 0x1fe03f80170cba)) (q (w 0x16ec5aa8cb10401 0x23c577814b8be6 0xe1c52b82e883bb 0x2bc1c783cb02be) (w 0x1fc03280630ec2 0x2be0ee8ab30c42 0x24c0af87230b59 0x2acc05785b50192)))) (q (q (q (w 0x2be310807f03ba 0x17c42dd85090c51 0x6cc60f8ab30e66 0x19436b80af1576) (w 0x183c60f40af80fe 0x388c0a98baa8193 0x38841d983b9041e 0x23640648abb0292)) (q (w 0xb0c36c8075114a 0x1cd403185210a3e 0x1b5c0578ce30e66 0x1940478aef0cfa) (w 0x2be03f81930126 0x72c395851f0d09 0x17ec0bb876e8293 0x37845dc8ab31b7e))) (q (q (w 0x16d416187611aba 0xefc0a486490e7a 0x1da43b5820f0be2 0x64c37186d7132e) (w 0x23c57781cb0dde 0x1c2c55d807f00ca 0x2f5c7434065815e 0xecc1df83190ede)) (q (w 0x1da43b5820f0bee 0x1b8c0a58ab3132e 0x1fc0478aef0326 0x2bc3858abb0dde) (w 0x1dc2032c06519c6 0x2be5bf807f8c1a 0x52603280fb0aad 0x1a6469889eb1d0d))))))))) (q (q (q (q (q (q (q (q (w 0x20e20a5c0650aae 0x15da0eec61309ee 0x52467181dd0296 0x155c34c86d70e66) (w 0x52467141dd80ca 0x2dac022414b8296 0x1a642dc8ab30403 0x2aec67180650aae)) (q (w 0x14240a585770292 0x155c34c86d70e66 0x2ee20a4c1dd00ca 0xefc3b78b6b177e) (w 0x3a1c3b4876b0bf6 0x1a643718ab313d6 0x64c37780650aae 0x5243858abb0cba))) (q (q (w 0x15da0a5c08f15de 0x155c34c89970402 0x1c2c55d86ef00ca 0x52c0478aef0292) (w 0x2dec5be801880cb 0x23e28c8ec08033 0x1c4c29086a10e69 0x357456041499dae)) (q (w 0x4060808ab28297 0x15d432341dd96de 0x2bba100c1dd1bc2 0xad41078bef132e) (w 0x13e439a8a3d0dde 0x4410080730586 0x29c40ee81b31576 0x74c3a580650dae)))) (q (q (q (w 0xb043f287348403 0x18143018abb002e 0x19436b81b30022 0x1dba157c5f10e96) (w 0x16640cd84ed052a 0x1da43b6818d092e 0xa5629285c10dc6 0x14842c589851576)) (q (w 0x1b5c1578ab303ba 0x73a100c2010be2 0xb0403a8017036a 0x1a8453f87350586) (w 0x160428f85210a32 0xabe63f8d5c839f 0x1da437781cf0c9a 0x2ee42c0874b1576))) (q (q (w 0x1940e985f10402 0xb040a441cf8dae 0x19436b81cf0c1a 0x2b4c08c41498e96) (w 0x52c1618779002e 0x160455485190b6a 0x8045dc81491582 0xe3c15a83fa839f)) (q (w 0x1a843b0873509f2 0x73c032874b0dae 0x52c56082c30b6a 0x8045dc814914e2) (w 0x19468d414983a6 0x73e2e38bd48297 0x5d474383471981 0x2ba40d18aef0ede))))) (q (q (q (q (w 0xa3c15a87690ed6 0x1cd427c851f0dde 0x1bec37186d70e7a 0x1945b38abb0296) (w 0x32220bac149198a 0x2bfa100c5090ce6 0x263440b800505ae 0x19fc0d1876f00a6)) (q (w 0x1ccc37787690ed6 0x76410e821b0402 0x5d415c8c21047a 0x1b5c234804b0d42) (w 0x18843a586250dc6 0x1bec6e88149198a 0x18c5b38abb0296 0x35746d4417580ca))) (q (q (w 0x2acc2b881948403 0x59c03a80d91b7e 0x336a0cac2011772 0x2d9c0a58dd10c4a) (w 0x44399428f80ca 0xc6655986ef057f 0x1b5c0d185fd0ed6 0xa5418c43238e96)) (q (w 0x65414783230ed2 0x1d2c36b82011772 0x52c37d8149198a 0x14840328b671576) (w 0x1218cc17516de 0xa3c02985c71a3a 0x2ba455983230436 0x443b4876b0d02)))) (q (q (q (w 0xb0c63f873d0dde 0x5d45b785210632 0x1b5c55d8dd10df6 0x1d2c0a5806516ce) (w 0x72c2428118851f 0xc663bc808f002e 0xb3c11e809d1c3d 0x1d144358aef043a)) (q (w 0x170429281951532 0xb0c1008bb91b86 0x148403183190572 0x2d9c31286e30dae) (w 0x524662814b00ca 0x65614781b31566 0x8f410e886b15dd 0xa3c15c80630096))) (q (q (w 0x6540a48cc516de 0x2f645dc41958296 0xe3c3b08dc30b6a 0x23c00b81cb0232) (w 0x6cc3bc8ab3032a 0x5d2047c6d7051e 0x4660478b6f0c12 0x5c03a850117e1)) (q (w 0x15f43268f2903a2 0x2acc14a8bb91aba 0x1ccc63f82c10022 0x2aec3b486ef0e72) (w 0x13c04785f10e96 0x19408c85210292 0x46429086bf0dae 0x10aa047c6d7011e)))))) (q (q (q (q (q (w 0x1b5c76b81198c36 0xe3c31683fa8293 0x1ac08c82c10ec2 0x17c40a4850909ee) (w 0x6cc55985bb0296 0x52a0bac08f19c6 0x5d45be819597d6 0x2d54692862e82eb)) (q (w 0x174440280d28403 0x8042fc8bb50f42 0x1d82069c0a50152 0x377c5da85d102e6) (w 0x1b6437288d901a6 0x2a423486250dc6 0x338c0ba8abb0296 0x1945b38dd1011e))) (q (q (w 0x302c31441758296 0x2aec33f81b309e6 0x2d9c625844b0a16 0x806671814b00ca) (w 0x65438886a10e65 0x1b5c31485090292 0x6cc0ba8c0b0e96 0x526032808f19c6)) (q (w 0x2bbc19e82211865 0x1c443bb83b307a6 0x83c68f819503d2 0x5242f885f51652) (w 0x1b9437181b31566 0x52c67186d90402 0x656047817516de 0x1d840bb806314ed)))) (q (q (q (w 0x17e466d85d1037e 0x1945b38dd10c4a 0x65455d86d90402 0x5d40478ce316de) (w 0x142415f428f8296 0x377c58b862f1816 0x1da45aa86ef19b6 0x8040ca8abb051e)) (q (w 0x1d2c31286d70db2 0x23c6718b6f1ba2 0x1945b3814b02ea 0x2bbc17087b2832b) (w 0x1db45e783b31a7e 0x654662808f19c6 0x2d9c6e8862519b6 0x338c5aa8abb00ca))) (q (q (w 0x2aec625814b011e 0x5d45b7806516ce 0x1b640a442018296 0x15bc2ae41498402) (w 0x33140d981dd1772 0x347c10e800483bb 0x1dac36c876f11b2 0x77455d80a50bf2)) (q (w 0x1a0433f84470896 0x338c5b78dd10dc6 0x2d9c0a58175011e 0x5242f8819500ca) (w 0x3d5c5a28bb883bb 0x1d84743820f02ee 0x1dbc2e88bd71a3e 0x1b8c55d80a50bf2))))) (q (q (q (q (w 0x5d40478ce316de 0x13cc0ca8cc50296 0x1aa047c14903ba 0x1bbc047877716fa) (w 0x52c0a485f103ba 0x5265248a2a811f 0x2ee403280590201 0x155a080c08f0aae)) (q (w 0x2dba0bac08f16ea 0x2922080c1750202 0x155c08081958ada 0x40c18d41dd811e) (w 0xb1c6488a2b06c2 0x27c40318aef043a 0x155c080814b00ca 0x5d40ee8e87011e))) (q (q (w 0x23c2ab81010ada 0x52e1a48d608203 0x37ea0bacaeb0ab9 0x182c54641dd89b2) (w 0x83e2e887608403 0x1dd2147cced0aa5 0xf1c3c7429587c2 0xc662e08422857f)) (q (w 0x1532191c6091341 0x1d46ae864309a6 0xf5e0c58388878b 0x35cc672843f0aa5) (w 0x2de42b1860b07c3 0x118c60143e78ae6 0x30c3a4440f8d0e 0x1a1c23180c384ca)))) (q (q (q (w 0x3a3c6488a2b1156 0x30a132c57316d6 0x340c53d80710d0e 0x3a3c64882650826) (w 0x15cc69940c396d6 0x99469d80c284cb 0x35cc68840c396d6 0x158c3058d3b07ce)) (q (w 0x32442b980c316f2 0x1c02285768187 0xf9e306829484cb 0x108e18e821310c5) (w 0x10ae72284e9161d 0x290a020c2d90081 0x102070c0e10012 0x2be41324041871e))) (q (q (w 0x15b456f805f80be 0x11f433c44718ae6 0x121608d856288fb 0x123633186650119) (w 0x154a24bcb990aa5 0x7762b68b7103ba 0x1994331808d1075 0x10845fe44a38e8e)) (q (w 0x13fc25844b38a9a 0x29fa25ac6cf0da6 0x62c3268d75090e 0xec41418075031e) (w 0xd640e983fd07f2 0x328458a428389ea 0x1b5c154869f113e 0x162405c891515f6))))))) (q (q (q (q (q (q (w 0xc634f803112ee 0x1a1205cc1af0039 0x3ac2a841af8396 0x10602087608553) (w 0x25dc0188725159d 0x15cc4f08d87122a 0xc44278c570763 0x81461789770afe)) (q (w 0xec40ca89150762 0x15b44f08bfa8063 0x6d41f043b1888e 0xf862b68e270ac6) (w 0x27840a444878762 0x35cc5de41498ada 0xec47138563036a 0xec65ac856d090e))) (q (q (w 0x33406d80411229 0x2be402c40418a86 0x256402088fe890f 0xec40188b531306) (w 0x2ad2020c3b10e4a 0x121c275803116a6 0x26f2018c3b1122a 0x24a401882ed058e)) (q (w 0x2dd464883b10082 0x10626a848a8063 0x12d21d8c2e90e91 0x4a225ac0210cd2) (w 0xca2269c17302ee 0x32a274cf151e8e 0x63c0c58155095e 0xb2c6b7853a8197)))) (q (q (q (w 0x195c16a41558e86 0x1d422a80408317 0x154c455804f011a 0x1062b58e6b0d56) (w 0x420c7c2d91d61 0x15e4245849308ba 0x209c0aa85228023 0x32d41028ce90eba)) (q (w 0x57c4dc41558682 0xf962a283e489d7 0xc2276c33b1251 0x375c3d444f98366) (w 0x2ca27fc2d9066a 0x170447288751162 0x395a059c9591306 0x74c20b83fd1672))) (q (q (w 0x101c204450b8582 0x20f432a88188813 0x1456164874510f2 0x1f3c0a781e11a09) (w 0x1dc02985150f7a 0xb243a28d8f00f2 0x35433782fe8a2b 0x17046c787450a2a)) (q (w 0x22f228ac2c9072a 0x14d417d8dd9066e 0xb2454588b50a2a 0x23342e588d1072a) (w 0x81417f42fb8b82 0x1d5a28ac3950592 0xccc45e8d750d3a 0x22d42c6888f0662))))) (q (q (q (q (w 0x16428a80cd01b6 0x234446682fb11ba 0x2c2c29885cb0b82 0x1c2438e807e85f7) (w 0xcfc45a45159b32 0x342446e888f18ae 0x40217dc2fb1192 0xcfc47845238d46)) (q (w 0xecc113828316be 0x287c2cb847106d6 0xe5416482ed06ba 0xbfa141cb0b0a4a) (w 0xa0c4a6820502d2 0xe5416486510e8a 0x370c4ae42838eca 0xa0e1ca828312a2))) (q (q (w 0xa0a1b5ca1f1615 0xcc4447428398b6 0x36d2141c2830ab3 0xa0c02c85590d32) (w 0x1a6460986ce8ab3 0x1b5c73f86610e06 0x1641ca835d1b1e 0x53a141c5590506)) (q (w 0xb241b340818102 0xe543b085b50506 0xdaa1b3c4f90507 0x2562191c3670646) (w 0xe5419189651b86 0xc2191c3670506 0x7146e042838506 0x1dcc1d98f0b0482)))) (q (q (q (w 0x1d842da8a410e0a 0x363c0808323072a 0x335c1d542838506 0x2a8448f833710ce) (w 0x1c143cc8861113a 0x132461885c710c2 0x1d846748a050202 0xbec1ca82c91b1e)) (q (w 0x1aa1b3c1b30506 0x1b3c330895d0e36 0x1dcc1d98f0b0482 0x363c08087050dae) (w 0x1ae28a81b306ce 0xa0c0358d0912f1 0x15a40ba8a1280d7 0x268c30641758c12))) (q (q (w 0x363c291806a8483 0xd9e6cc801680d7 0x7821b5c7151549 0x66c78581ed0102) (w 0x14d406a8745029e 0xe543b08d8f0592 0x38414c85c1177e 0x1e743df87b10fa2)) (q (w 0xb246748d4f0f16 0x363c264802905f6 0xbfc1ca876102f2 0x363c08086a3072a) (w 0x35ec3fc40818592 0x2041a180cf1152 0x2d7c14182fb0e8a 0x5e46c784c90052)))))) (q (q (q (q (q (w 0xb241ca82ff0ec2 0x1ec4674878a8103 0x1d846c784c905f6 0x14d405a8c53072a) (w 0x5e40148b5f0102 0xb241ca82ff0ec2 0x38606285668103 0x2aa2040c2050101)) (q (w 0x15f4697414f8a32 0x7b612a838a83c3 0x1ce2141c353082d 0x72c31f82998e12) (w 0xbfe273862a85f7 0x19aa1d5c2d91d9d 0xcaa273c9831dca 0x13e633086970e32))) (q (q (w 0x22d228ac0f71191 0x154a291c12906a6 0x333434b4559886e 0x27405187030d36) (w 0x27411e82130cc2 0xb644da457f8142 0xd0445e88b90b13 0x15fc34c88dd0676)) (q (w 0x22f416f88b48aff 0x23722c6c333067e 0x15fc24c45979c0e 0x28404e82388b3b) (w 0x22e42ce8213040a 0x16763d18bb08473 0x11c6468847106d9 0x16ec4668d9b1805)))) (q (q (q (w 0x3cc41b685f10b6a 0x2b1c1fc436d91a2 0xcc46b888c5097e 0x8f423a880103a2) (w 0x111c4518e2f00ea 0x126464c86a90426 0x28404e80a30e06 0x15fc4f588dd06da)) (q (w 0x28e11c866111c2 0x1d7a11cc1010eb9 0x28c186838f0202 0xcc429144bf91c2) (w 0xc1c066809d013e 0x12fc0f48aab071e 0x1ec02980a311c2 0x15402b807700f2))) (q (q (w 0x27c1a28128897f 0x36c0944523813a 0x35dc5b588b51192 0x27404f858d0d32) (w 0x22e42cb84bf1172 0x2bc40f444bf897e 0x14c25f81f70146 0x15c03b807900f6)) (q (w 0x22f225fc8e100aa 0xd0419d88b905b2 0x15fc2c688dc8aff 0x2be446e458d897e) (w 0x12fc2c688b90afe 0x2a243c480e28aff 0x1d1429180b50db2 0xb7434d88c50ca6))))) (q (q (q (q (w 0x20f465e823d03b2 0x7a443c80a1013a 0x15c03c805300ee 0x15fc162805500f6) (w 0x236c20080a305da 0x22d447088dd097e 0x10dc2a640b595f2 0x14cc28a830e81c7)) (q (w 0x19d45558745071e 0x7dc36c82390ca6 0x14c03b81e9197a 0x15403d805700f2) (w 0x28c25f857f058a 0x2d41a988e1016a 0x22e42bf8d2a8147 0x361c23840a38146))) (q (q (w 0x6c0808a88816b 0x65452488c9016a 0x28c46b8651118a 0x15403d805300ae) (w 0x2d65ba807700f2 0x28404e83331125 0x14c02b80a311ae 0x1dc03c805500f6)) (q (w 0x232406d8a7883d3 0x10846488149116a 0x22e45ba88c50f06 0x2d6470809f016a) (w 0xb841978a911651 0x230445e821307ba 0xd0468481e9047a 0x2d446e80a1013a)))) (q (q (q (w 0xb6404541e991ca 0x84c10e88bd0117 0x235c050809d047a 0x1ec02980570146) (w 0x239403b807900aa 0x22d216ec1e91172 0xcec1a288bd1466 0x23740f488b905ba)) (q (w 0x7a647088e5016a 0x376c45c8d091181 0x22f4109834d066a 0x2374470823d043a) (w 0x235c050809d016a 0x1ec02980570146 0xb7603b807900aa 0x49c081884b0e59))) (q (q (w 0x87445e8213013e 0x235c050809d047a 0x1ec02980570146 0x22d403b807900aa) (w 0x15d40a7409d85ba 0x1db446c85f106da 0x271c1d988e1154e 0x45c0b28a4d0426)) (q (w 0x15c05188d7066a 0x1e402a807b00a6 0x22e419881e900ee 0x22d419d88bd0682) (w 0x2d446e809d068a 0x1562f88a7080a7 0x40202bc4dd11cd 0x1d203bc6d70532)))))))) (q (q (q (q (q (q (w 0x1c441f3407982ae 0x27ca03dc0af16fe 0xe44d6409d8bce 0x30fa013c053004e) (w 0x129403a409f8ba6 0x97412a815b02a6 0x24e46e1892e8143 0xb4470140a3925a)) (q (w 0xf401f8a58815f 0x3340928880816b 0x7a62848474829f 0xa665398a370231) (w 0x2bd41a58a2503cd 0xb1c199831a85bb 0xb7c57a8889110a 0x2d4450803d0076))) (q (q (w 0x221419f8cf285bf 0xb7e16f88811492 0xb7c2b68ccb1129 0x32ac4488039007e) (w 0x22b216fc0b51142 0xdb60d988990b82 0x44622e85790221 0x22621eec6091329)) (q (w 0x22541b681b3166a 0x229470588ac86db 0x22740d9889914a6 0x1a6c05a88a107ba) (w 0x2d4450836d1122 0xc346a3814e86db 0x22341d180390076 0xc6c44282c503ee)))) (q (q (q (w 0x22c401d831f0136 0xe401e823b06da 0xe3c4df830e8137 0x225429285c11b86) (w 0x172c3c587c4829f 0xe3c7178761096e 0x49c06c80cd061e 0x22644d28881024a)) (q (w 0x20d41a388ad029e 0x2d4450807d0076 0x7dc11e826d112a 0x222401c803d0476) (w 0x221203ec0530136 0x227203ec07d19e6 0x8a41d985ff1432 0x59444c809708ca))) (q (q (w 0x45c4d28a4d066a 0xd044448881110a 0x228403e833b068a 0x22c416f88a9016a) (w 0xd0411d407d86da 0xb7c454803d0072 0x33472288808137 0xec2a685550ade)) (q (w 0xee03e82df1152 0x26c4408e6b1109 0x16d43ae8673161e 0x11cc210803d0076) (w 0x1f44568039007e 0x2eca01dc2df1152 0x1de400b403f8202 0xee01d88908137))))) (q (q (q (q (w 0x192a0a7c60714bd 0x31c186426d9646 0x182c7178eb31ae6 0x11744f78b570a36) (w 0x2d44508121009e 0x33cc442803b0afa 0xf411d81f700fa 0x3734570430d8072)) (q (w 0x22b403e830d1102 0xc3667988850076 0x23c34d87031725 0xb7c45480b51142) (w 0xae4186803b115a 0xc3601e8039047a 0x7dc6ce818f18ed 0x33cc11d80a7110a))) (q (q (w 0x1db45aa85cf071e 0x6cc458875d0ebe 0xe441a8bb31132 0x22b4186889d007a) (w 0x228401d8b570be2 0xe6029807d016a 0x2d44508099011d 0xec45682df1152)) (q (w 0xd0444240398072 0xf601c82df1152 0xf403e85a70075 0xec1a288808077) (w 0xe601c82df1152 0x337201dc6331075 0x142c190403d83a6 0x156203ec5211552)))) (q (q (q (w 0x2d646d808f81ee 0x162c0e9807d1a5d 0xb7e19d892680fb 0x23e46d8585011d) (w 0x142c5a88cfd1239 0x162c2908a711a5e 0x21341a9812103a6 0xcec047891b11b6)) (q (w 0xc36029803905be 0x6cc2f88c4f1251 0x15e41358d1f063f 0x2c644148525123a) (w 0x213416f830d123e 0x246c16d8eef058a 0xc3601c833b011e 0xd4c0e9824114e1))) (q (q (w 0x2c8456183f88483 0x74c53885f11a5e 0x249c120892906a6 0xdb619d82418b16) (w 0xdb41c78b650ec1 0xf762d3833b124e 0x21340908cfd124d 0x14c01c833b1236)) (q (w 0x206a1f3c30d1d4a 0x248405280d31bbe 0x21342348c230132 0x34e029803904ee) (w 0xc240668543098e 0x2d9454a87611962 0x24a448d8121124e 0x247419d891f0366)))))) (q (q (q (q (w 0xd4c1ee8ea507ce 0xc3619d836d061a 0x1d8465886e301a5 0x24740d98929152a) (w 0x246c426812119fa 0x2d940298039123e 0x9aa069c9271d4a 0x149448e8579063e)) (q (w 0x245c48d83991052 0x34c16282db011e 0x249c4268761071e 0x2d92047c039123e) (w 0x23e04785b515c2 0x23a05ac0b51d49 0xa8c1fa408f8482 0x662069c3c91746))) (q (q (w 0x5b61b4837102da 0x277205ac5850169 0x66601c818d16aa 0x38f2120c3a306a1) (w 0xb0c00f801d01d2 0x9043d183f7038e 0xd4c1d18a1b079a 0x15e42ae401d8366)) (q (w 0x2e8c12b81608483 0x116400b83c915ae 0xa8e16d83a308aa 0x147409b8ad51ced) (w 0x95c6ff8e3d02c2 0x2b5c5d1824d04b6 0xb6c1d183530792 0x9343918240849b)))) (q (q (w 0xc22126c1c70546 0x15e413585650256 0x123c54281b0863f 0x123a1a8c579026e) (w 0x4cc5798637184a 0xd4418782090ac6 0xd4c71785ef00ea 0xd460e685790b4e)) (w 0x147424881330ac5 0x1d64126857906a2 0x6a3 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3758301189),(2,193137688850243785514731831302),(3,139653010587707),(7,15089733908562725355524),(8,74961481426870530181636232),(9,12396644404883387613209),(10,14462679741138857394201),(11,13825851550),(12,2089209),(13,17114800363),(14,140200283381913),(15,981891931754954907),(17,8744747601617900372123),(18,1062978720179380399),(19,23576857594774246886965257),(23,46734143561753),(24,17047691390),(25,8707921675162345595042),(26,30789882634260),(27,524943403070434169544997380248),(28,7),(29,8523418180336443867287),(30,123709823721625),(31,128651249852507),(32,7859218306689658093730),(33,873798943896756375),(34,136903896236219),(35,1067474072463122637),(38,145140366901257),(39,1245321),(40,572023677357875253),(41,17),(42,123708548259935),(43,8154397742013868924990),(44,136904634491092),(45,8154307658476785270941),(47,1144051209583943892),(48,15089778950057228369924),(49,15704367161),(50,128658363621485),(51,8781713157805590405283),(52,68725584134173),(53,140196121632821),(54,29924345512703687286759474),(58,13691617436),(59,936845490120532077),(60,7527145383217088184475),(61,17114603707),(62,123708548513945),(63,140203706294446),(64,8389091381),(66,14942214005766452543494),(67,846777897162416149),(68,1400997),(69,140200014946470),(70,959373385405841557),(71,905323592807555126),(72,74961924220797439194628246),(76,15772475593),(77,140202632396958),(78,1013428677710028960),(79,68725181661261),(80,8670884048183659585691),(81,981901279482052666),(82,8523669551),(83,33538863112230),(84,69825901371471),(85,64079857656643871671869592),(86,13020446739),(87,14647012062340782800900),(89,1144030862041112600),(90,959377234166456473),(92,981889733067243675),(95,64079857656643871336235159),(96,106663500800149),(97,136904298897608),(98,106663500800151),(99,819753549076562071),(100,140203236532383),(101,4766908531723662293540040319647894),(105,6936818046012327583904),(111,10182836931263069331474),(112,999907981947846811),(113,990910679573143747),(114,10182981059645553180693),(115,873787398689071253),(116,873797844385079445),(117,959373384130699413),(118,441399496485019698),(119,959373384130732181),(120,13020618931),(125,16711999713),(126,116558635663509),(127,3579091739247865643085),(128,15704498285),(132,572010485097390135),(133,1252017190694215698),(134,103366643802272),(135,873798943896707223),(136,127558852616345),(140,17114587310),(141,106664910143639),(143,9371999958215322099796),(145,2066265037430329606163),(156,8389402701),(157,61661895242364132858732680),(160,130857387475107),(164,1121513418626990232),(165,7859159752747676745881),(167,127008694247631),(170,2535600809754395901355108128047108),(171,873801142919995547),(173,873801142920011931),(174,10182981076687983411221),(176,986394983572717723),(177,9371999958214516793416),(178,104465887043737),(180,46734814511125),(182,85232590976020240381853719),(183,127961291594075644193300841144209903845382),(186,17114603733),(190,1058448727709327517),(192,382838957366747161),(194,67706635115487758793293976),(195,50033483948105),(197,5503410211),(198,8523595823),(199,103366375415972),(202,16711852213),(203,427872753006354440),(204,38388006895683750760529944),(206,698225990808482368784529850389),(212,7969853728537095381128),(215,1013422078895194271),(216,990912328102264981),(217,2089179),(222,116561924366499),(224,8302039257396532437167),(225,1297089471455674396),(226,1071985917353828522),(231,68725584076829),(234,918838790139035802),(237,1342130966160039973),(238,1121521116080832660),(239,9371999958216127406176),(240,1013430876733251744),(243,69521056876091379293651096),(244,114903864623112),(246,8670816494189718904986),(249,70730351788226114873680031),(250,71032730672951778725888163),(252,20605244905497411524121488118362800132),(253,56628405944355),(256,123709555138719),(261,11544076450),(262,68726658138189),(263,68725986787357),(264,12081004709),(273,10847144912193109418018),(274,68726658080845),(275,116560312827941),(278,100067236438178),(279,126455515504802),(280,1053939631262097570),(281,569520729095499730035412328607),(282,7969565449225964552247),(284,15704498268),(287,64469099436978589936927286798714011652),(288,122059281186969),(291,172879228499638258845803380607088704225286),(294,70125778116879118503256217),(295,71335294344902343807885467),(296,918838790138970266),(300,8781713157804248031390),(304,68726724927533),(306,9372067508911668363444),(307,120960574922953),(309,999917878022414515),(310,68010047283614822002065567),(317,7527113854721228750996),(318,855786745484386458),(319,1071985919098699949),(321,1013413282399518873),(323,828761849185190036),(326,13958435557536798704387263746931818500),(327,7969952814327376601240),(329,297080443650887201917686930974889700292589568558940164),(330,1148539964596117678),(331,314465787518850522659967598598),(332,2089143),(335,13355507750),(337,8080579237223842881694),(340,8117540287062723543193),(342,8670879535237310939287),(343,8781713152307696935120),(347,8560329705974935371934),(349,167129056133164),(351,102816686727334),(362,53881573171235),(366,1121522763334852772),(367,100063880618041),(370,1058448729051619482),(372,13020651699),(373,959378882964062357),(377,140194846818358),(379,810733705035440277),(381,8707921672413231055009),(383,12396648917279309365280),(386,4611938249145994944537),(389,828762948898160788),(390,7416410872279492141113),(393,8633950029289935356063),(395,66498779274516321725202468),(396,20771033343885114014319792850777194500),(399,549706133270901908257386012825),(400,15101321390),(401,1121512863836889141),(402,8781690619464139595927),(410,100617462005913),(424,614085967412026272257433411737),(427,136903694655641),(432,9187514493733063663766),(433,2515256503451195987853398637674500),(434,8670969634171584471212),(435,140202833723566),(437,140203505017057),(439,1058450378587398298),(441,1071985918628880557),(442,954863183473573927),(444,3680028592285670980589248279334514784429506594),(445,103912238178389),(448,8707921672961711890605),(469,103366375415956),(471,12147990681),(472,15168192699),(474,9371954900226870001723),(477,69825901060143),(482,8302034751048125874332),(491,7010605014608973611157),(495,1013431975909335200),(496,75263491502830354829852824),(497,69822746894383),(498,67708037239192841344278701),(516,4631060530),(519,128108608413877),(520,8389451853),(523,1013413282600845465),(525,8633977015148269445156),(526,15906152610),(527,1040455772294119619),(529,581901642269072074565629698070),(531,17114710203),(533,455617249380853176377723265044),(536,68726054101069),(537,11953868503918762827842),(542,123709958095001),(543,112163609419970),(544,129757339050160),(545,116561924366530),(546,130306356609221),(551,1468216364308684866),(552,1468229558850871362),(555,873801144329355414),(563,1035941177416278210),(571,12396644404883387613192),(572,1058450378654703779),(573,463910898357526553),(574,55617340025809334061121604),(576,65894279408238641300586532),(577,70729097265500169176367258),(578,972886384183795874),(579,136903896236213),(582,1040456322788008085),(587,8154433775210545561748),(588,129208187412646),(593,1040456322788032693),(601,990910679572381803),(602,8707921668563799457955),(604,129757942767783),(605,120960776314949),(608,1947341606001797800579367948124164),(616,71939757254718455763452074),(617,274750365541539848),(619,130857454641328),(625,69823805015468935696629918),(627,1144042963648610374),(628,69823066997088299727077529),(629,986391685037965471),(630,1144014369366941753),(631,69825901223974),(634,136904768757913),(636,581901641235950890175106957470),(639,8486331036855291887769),(646,17114685627),(647,1513254010252525640),(648,1513262256791076940),(649,70126220865768382243831944),(663,14757800629119163580434),(667,69825095778335),(674,123160135106733),(683,136355146301549),(687,140203505017039),(699,16711630906),(708,129208119910581),(711,123709957791897),(714,1121525512382357656),(718,981889184720707735),(720,4685909893919564496902),(721,98964368883810),(723,117111478722713),(724,819754095140716596),(734,436900847008587801),(747,1947341606001797778061369811271684),(748,267426181461682414784704806918),(767,8301926641564237709462),(774,140202833862830),(779,7379535382583099998261),(780,67098371689953669362745369),(787,100063678734341),(793,127008827957397),(795,106663500783767),(797,1053964373293850778),(798,963146972382850174830203944964),(802,1071985919098577069),(813,56630956286002),(814,16040911006),(834,918837140133249183),(836,15704490083),(841,1044962122311131319),(852,1071985919501541581),(853,120960574890180),(854,3615944675205281366052),(855,90069069184355891866329122),(856,914291204744372322),(859,104465887043750),(865,1062978718501462174),(866,136904298651801),(867,72241988714110318246510746),(868,1468230108203991075),(879,1648378493627318303),(886,846777897163325477),(888,1040445327000658083),(890,7181492271),(893,69825901379663),(894,1058449279075770522),(900,16040943774),(908,1076489519061254295),(909,17114685647),(910,17114685615),(913,14967070894),(914,1144030867007455301),(936,563003285842599981),(937,1013412181545541783),(938,136904701575352),(940,136355080003785),(945,113262516986030),(947,846779546229620895),(956,17114579119),(958,571989592027619366),(959,6912786487),(960,14499438098204019703812),(962,14647012050793696116740),(963,8523224525002509672598),(965,14794631044877875544068),(966,15089787958356128956422),(968,22972025709544264563818502),(969,3252489),(970,68726054035529),(971,21104030009141027007087100420042047492),(972,14610163604140780027908),(973,14794640053176776130566),(974,14942204997467551956996),(975,3186987),(976,14351918195407746891782),(978,14610172612439680614406),(979,20770729053268071102268319071845089284),(980,855785096552530073),(981,102816686710948),(982,3219787),(983,3252501),(985,104465887019161),(987,500187624931366537391318147236),(988,3186971),(989,3219739),(992,58829375496247),(996,3252519),(998,1062978719373877406),(1006,1053965472334954589),(1009,8265123246297402040404),(1010,16040058974),(1012,8523292081196144902306),(1013,1013428677709832349),(1014,3252549),(1016,3187015),(1017,21104029974469940420186047504741089284),(1018,3252551),(1019,328793562345160729),(1023,1044962122244227267),(1024,11544092837),(1030,8264979114616651776094),(1033,1013431976714698909),(1034,127558852821199),(1035,237713202851774099552966148102),(1039,130857723297965),(1041,307042076882410848209233641476),(1043,382851601817575460),(1047,101167352111264),(1048,1117009269243183173),(1049,140202632241335),(1051,74960263815619089241931796),(1053,8523418180336443867284),(1056,463924641447403556),(1057,59380809244745),(1059,210470662604424519479910858758),(1065,68725584339012),(1066,1013428677307342998),(1067,6936791021115424391316),(1069,846779546632339631),(1071,8781708649256885739690),(1073,1058472921193373862),(1075,544968543952085028),(1077,17114603703),(1079,56628540252168),(1081,846779546430947482),(1083,6936804533563976679586),(1085,683368291194011359987143745544),(1086,127558852567222),(1087,7248601133),(1089,1071985916682657955),(1091,132045178376490734318459689978039495606276),(1093,3136315825087020687397),(1099,8389238837),(1101,15503630499),(1107,959367338091905177),(1109,118761551593629),(1111,8265123248502197551300),(1113,8781708644858771955875),(1115,995347200802963482),(1117,100065961246871),(1119,126457461932231),(1121,102266125508775),(1123,1062978718233223331),(1125,1071983718196175011),(1127,981897980142665818),(1129,100067236470951),(1130,122059280867481),(1131,569483248557709473859642834972),(1133,13020602547),(1135,1071985916481134748),(1137,123153825620021),(1218,9408902450813486104729),(1219,986407079945412761),(1220,1071986469458452675),(1221,14462598659850004201478),(1223,2089281327771555914135819929124868),(1224,8043618184632491409498),(1226,127008694321353),(1227,69826370822199),(1228,104466155479194),(1229,918835491201499284),(1230,8486511134105437519910),(1231,68725181620297),(1235,1062978719374139562),(1236,14351864145614343290884),(1237,14499483139698522718212),(1239,110514207400086),(1240,8389410861),(1241,846777347407741088),(1242,15772475570),(1243,463904850238169138),(1245,999917878357901465),(1248,1071961176664260774),(1249,1017924579749290053),(1250,8302007711304393064584),(1252,68726859587658),(1253,129208120066218),(1254,1071985917487964323),(1255,136904097570966),(1256,8634112174265656361015),(1257,8043735278224614834231),(1258,7248601124),(1259,53881774612516),(1260,46732935602201),(1261,128658296373316),(1265,76775276029689844550795354),(1266,8043735279326006018138),(1267,6107602949),(1268,3758489605),(1270,5570592804),(1271,127007888842902),(1272,16711876791),(1273,1013430876934611104),(1274,123709958095049),(1275,7822320307245962952758),(1276,16712007863),(1277,309517352129172953714269405188),(1278,6912770084),(1279,843781),(1280,495452590436900937),(1281,1884165),(1283,544964694386090003),(1284,909835989534924979),(1286,16040058942),(1287,98959805005829),(1288,131404995748023),(1290,104465887043734),(1291,7181082669),(1292,69825498669118),(1294,252231819259576340),(1295,123159933780061),(1296,128654940930116),(1297,127008492822678),(1298,16711852216),(1299,14227824645),(1300,8302025742198462685332),(1301,616563660768700034604783272088),(1302,972891332455882905),(1303,990910679573176515),(1304,9371900854832250650687),(1306,102816686727318),(1308,855787295844245658),(1309,8523472958),(1311,990910679573176521),(1314,127008761258137),(1315,14966317166),(1316,16711876789),(1317,69825498570784),(1318,113261980065945),(1320,69825901084719),(1322,129208119943349),(1323,130857454854339),(1324,6912786470),(1325,7382818886),(1326,140200014946454),(1328,5050889508110016689906998893011093),(1329,1035941177416278213),(1330,67405768890801585246396594),(1331,71939794188723605458084010),(1332,8634085149369223168093),(1333,123709823844559),(1334,8486403092798115725397),(1335,50583239729188),(1336,123709957939353),(1338,309512817882469053619733921796),(1339,328793561271312404),(1342,121510263562434),(1343,1638537),(1344,109959484973125),(1345,6752323574330410852500),(1348,59380205264969),(1351,8389484636),(1353,14646948997100780822546),(1354,68726725288021),(1355,900769958958088212),(1356,414377900465627161),(1357,70126220951325229083672742),(1358,8486430116596984168601),(1359,14315015698961427202052),(1361,104465417085077),(1362,17114710241),(1363,69826169856038),(1365,8389484604),(1366,1076482920313839767),(1367,927842690590482582),(1368,7181344845),(1371,68726725238869),(1372,8389484597),(1373,139653681234029),(1374,1044962120432017571),(1375,1071983718196240547),(1376,1013431976714739865),(1377,12818833502),(1378,1058469622456901793),(1379,13825990839),(1380,50583239802953),(1381,30789882757140),(1382,1035952722691031239),(1384,32989107363860),(1385,12684599388),(1387,846779546229661850),(1388,53881573138485),(1389,60480052191267),(1390,123707340300424),(1391,1008926177526521949),(1393,16711950489),(1394,7248314421),(1395,32989107363890),(1396,60480052543543),(1398,3136198723250170396697),(1400,8389484580),(1401,102265051635863),(1403,8265141264549907112090),(1404,16711999669),(1405,7248601141),(1408,117111277412505),(1409,855787295844262058),(1410,131400162828343),(1411,67707668218679194840424533),(1412,102266796671027),(1413,68725651234869),(1414,65289853400927223680278664),(1415,544975689636675609),(1416,15905824860),(1417,130855843790957),(1420,8265096208206829166646),(1421,589330793994077820207731531930),(1422,1121500773102256288),(1423,8389484612),(1424,14832607357),(1426,562984042241605677),(1427,15168004259),(1429,860218318844739606),(1430,69825297080375),(1431,69826169856094),(1432,15168102581),(1433,21103644621071707725002177566252072966),(1434,50583642480713),(1435,1058470169394167970),(1436,15906611389),(1437,68726725189715),(1438,6912884786),(1441,46734613487686),(1442,50583239729172),(1443,563000536661114930),(1444,123708951306390),(1445,8523395668385687912600),(1446,572023680042229815),(1447,68726658179157),(1449,1144037464882528349),(1450,68725987065885),(1451,127008492921033),(1452,16711852215),(1453,15168135351),(1454,1148536665524428974),(1455,270248416993779748),(1456,8781695141208057634991),(1457,15052975551497563045896),(1458,1008922876978110518),(1459,15705358435),(1460,7379382244805022236692),(1461,16712007893),(1462,2877912777172151681030),(1464,136903963353236),(1465,6863008549512208138260),(1466,2040009),(1467,382836758209134611),(1469,2089135),(1470,2089167),(1471,17114292399),(1472,50583642480708),(1473,59380540809289),(1474,1008927827197264045),(1475,100617260621977),(1476,414377900465430553),(1477,1040435979809480854),(1478,571990141984759834),(1479,11953976594708134690852),(1480,7382818854),(1481,1071984269764141232),(1482,8670987641972017627331),(1483,122060287893699),(1485,8560329705974935437463),(1486,1144030862041161821),(1487,126455917600820),(1488,14497136735),(1490,6577430605),(1491,69826371133531),(1492,837759151493054619),(1494,1148547113099706558),(1495,69825498677279),(1496,119857237680279),(1497,68726725288027),(1498,21104029989325219710870354255985819652),(1499,855787295844130979),(1501,4685896383120481574938),(1502,1121515068766920852),(1503,68725181423645),(1504,16711606425),(1505,1144037463138140212),(1506,562996688168656921),(1507,562980743304069149),(1508,4611938249146934468633),(1509,1071985919434211494),(1510,69825498406943),(1511,69825498374175),(1512,499930348655099951),(1513,112162736890010),(1515,68725986730013),(1517,562980743303954461),(1518,8670825501939333480621),(1519,15906726044),(1520,1004406083547447455),(1521,1116991671687913527),(1522,53881774686285),(1524,136901748498596),(1526,103366442524835),(1529,15772180658),(1530,15168086179),(1531,15772065955),(1532,995399983804268701),(1533,1144040761404145734),(1534,7248633924),(1535,46733002711075),(1536,123159329726664),(1537,15168192693),(1538,1144042956669296708),(1539,69822746845220),(1540,8302007721203018006664),(1542,7379535349597751361594),(1543,571987942693027887),(1546,8634112153374935605300),(1547,1071985919098699932),(1548,1040440927611838622),(1549,122060287893705),(1552,544975690307764249),(1555,100065759666233),(1556,959367887847833757),(1557,1058463023441027221),(1558,8560293671679284551816),(1559,136904701649109),(1561,279255616248537126),(1562,100067638714425),(1563,14499523693536048365572),(1564,127008694198474),(1565,382836758209249305),(1566,126458065084500),(1568,53332018872397),(1569,7379508327999987138612),(1570,1416267477408586064645015188729272055726391300),(1571,8486358059002946240662),(1572,151098332143503642042877495923767377002502),(1573,572013784102199369),(1574,66524413337645),(1575,2576175533993503016814243766910980),(1576,572023676820955167),(1578,53880633597987),(1579,16711852185),(1580,102816619602077),(1581,16711999672),(1582,7181320242),(1583,21103076649220553042591711637287256068),(1584,9371999958213174616116),(1585,21103746045484012737152831666322980868),(1586,571989592027619350),(1587,382838407678042141),(1588,8389451821),(1589,1297106518113787932),(1590,69826169856055),(1591,628943666177924526870420431049),(1592,119859318284469),(1593,932356736383549611),(1594,270246767524782099),(1596,58829979541554),(1597,17114652859),(1598,122060086370457),(1599,130857723101357),(1600,105015575634082),(1601,14647124667723489001476),(1602,16711999701),(1603,1071986469190099145),(1604,43985364615193),(1605,252231819058339862),(1606,69825901322319),(1607,53332421550153),(1608,2039961),(1609,14351949740946371952644),(1610,128654940856372),(1611,1148548761964232878),(1613,50033483989069),(1614,28413151371725998458888243),(1615,1071983720075387046),(1617,91812979408932),(1618,13691658396),(1619,414377900465627165),(1620,71637525696216612669448346),(1622,59379332751396),(1623,136905104203965),(1624,69825498677327),(1625,46734747705364),(1627,130857387704521),(1629,9371846778645333581906),(1632,1013422079096586421),(1633,13355565159),(1635,127007083389081),(1636,1035896089720987684),(1640,119860459299015),(1641,66524480495669),(1642,382846104259436564),(1643,490946789235949621),(1644,572018180873592857),(1647,9150639029325103300719),(1648,129757943038125),(1650,878301993499820183),(1651,1062977070912250014),(1652,8389042221),(1653,8389091373),(1654,98966449619093),(1655,855785096552505507),(1656,123709890928817),(1658,8781690634857772146863),(1659,53332622811168),(1660,120960977551519),(1661,40136872591385),(1662,37782289553197740387778564),(1663,15772115107),(1664,15772082339),(1665,128106796474565),(1667,1927017100693637863179502787624964),(1668,68727597391925),(1669,123709957996697),(1670,13624737989),(1671,990910679573160136),(1673,122059281064089),(1674,1369125076133527560),(1675,68726724976685),(1676,61026653822984),(1679,68725986779165),(1680,1013410530600124440),(1681,572009384780570632),(1683,884741),(1684,1369125075999293448),(1686,69826370789423),(1690,46734143701017),(1691,1013420429359358105),(1693,16711950519),(1701,1468216364308684869),(1702,1121500773102297254),(1704,986405430141468826),(1705,445889352217042980),(1706,486421748863377444),(1707,905332938790838430),(1708,8154307660125851435165),(1710,123709890928812),(1711,15906717853),(1712,7859159753297432559769),(1713,8302025742198999892116),(1714,123709823819924),(1717,120960977592474),(1719,1724175665335251888982071854546948),(1723,16712007833),(1724,59379332751380),(1725,1751954682080706564),(1726,4899495972),(1727,445903097857089556),(1728,17114652847),(1730,436895898602479645),(1731,16711950517),(1732,441403896477818930),(1733,7248560181),(1735,68726724976693),(1736,17114579103),(1738,855786745685754026),(1742,188185324230183448801647394820),(1746,465521978620982868001753358418),(1747,117111142907997),(1748,1013431976714739913),(1749,990909029500354708),(1750,4685725226541284319257),(1751,117572721930475793989894150),(1752,571987942693027871),(1754,136904768757944),(1759,68725584338964),(1760,136903963353284),(1761,68725584339004),(1762,1058448727709048926),(1763,50583239802947),(1764,8523395661787611512982),(1765,53881774465043),(1767,112162871140533),(1769,855784546460942375),(1773,102816686727321),(1774,12550856857),(1775,8523096095),(1777,8486331036855090561174),(1778,103912238227541),(1780,9371999958213577850938),(1782,306275564543836180),(1783,69826169856062),(1784,990910679572979865),(1785,15052921508301967499330),(1786,15168135349),(1789,124808261599429),(1792,49515893021059882311932294552961187875),(1794,16040583295),(1797,68726658179163),(1798,828761849184886891),(1799,878300893853974677),(1800,7248601156),(1801,1067454278904684692),(1804,121510733455532),(1805,127007486189734),(1806,463901551501918253),(1807,269893900405549592242462785540),(1808,314468810276121417001933602822),(1809,13691756731),(1810,1067482319404376277),(1815,13691756725),(1817,918833841732681881),(1819,17114710175),(1820,102816619372694),(1821,71939794188730202393526444),(1822,6936804533563573944468),(1823,56826302738952797753155737),(1825,1013427025690697876),(1826,544975688764145684),(1828,1040440927007817886),(1832,127006949236919),(1836,1040456322788171959),(1837,103366643867802),(1838,100617260679327),(1841,122060086567113),(1844,17114652855),(1845,117111143178393),(1846,113261375856791),(1847,120960574726297),(1850,11073806404),(1853,10201006085),(1855,1053965472335110204),(1856,118477608298068373619736582),(1857,842270998262964375),(1858,113261980008599),(1861,7181205540),(1862,100617461973140),(1863,136904298897589),(1865,900788100899708953),(1868,126455917805636),(1872,1144037463138140284),(1873,68726658187317),(1874,959370086871089305),(1875,1121499673456427156),(1881,112162468438180),(1882,8486457106853565988902),(1883,60480321019942),(1886,7859231810341714550933),(1890,1144042963246678142),(1891,8486340043501166444638),(1897,8265096218102433816648),(1900,102265185853589),(1901,68010268667058955740266654),(1904,71333560143779537660231842),(1906,1053968765165731951),(1908,102266661453861),(1909,8191327246863545155742),(1910,999919528095088794),(1911,837769594369687609),(1912,67103500542411430606356636),(1914,1053968768856744060),(1918,98966248038457),(1919,1144037463138140286),(1920,1062978719843958959),(1921,544992183921860658),(1922,9150422829055064604764),(1924,124259311042747),(1926,12080611365),(1927,8191345281054807646380),(1928,1053942376751988790),(1929,129757875929263),(1930,8523251547150365376687),(1932,837769594772881471),(1936,8302039250797919174832),(1937,972886384183623829),(1938,1143997876692131849),(1939,106663500767381),(1940,1013430876934578335),(1942,1116992771199557683),(1943,46734747664413),(1945,382851052867067929),(1946,140203504943294),(1948,1008922877246545978),(1949,846776247694688277),(1953,7010587004609114611861),(1957,136904298635417),(1958,6715425551243256021044),(1961,57430913236225699318259861),(1962,8670983147167812116655),(1963,117110539198617),(1966,905332938790682775),(1968,68725181472797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456874 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bbc3b4875f1305 0xe3c39e84d70dae 0x3bc21b4c3090366 0x4cc00884cd09b2) (w 0x14741b485f10ac2 0x9340e6857906a6 0x115446d874b0eb2 0x71c22c80170582)) (q (w 0x115446d83531336 0x1d410483068267 0x2c146f443699c5e 0x4426d87cd0e6e) (w 0x3a45fd83690a3a 0x5c1608133026e 0x117422a845911b6 0x1d641268351088e))) (q (q (w 0x23c1a981cd038e 0x1aba008c74b0366 0x1d145c6837104d2 0x21405d80b70fa2) (w 0x303c6d884f31892 0x265c59683b918ca 0x2de0298039059e 0x3122099c77f1265)) (q (w 0x2dc6d884f30012 0xb3c4cb8b2d0772 0x14c01c8bfb0266 0x133426c81b08267) (w 0x48409984470912 0x1d2c3ac81b30af2 0x13642d841378a3a 0x6c60388af3099a)))) (q (q (q (w 0x1224126c4470265 0x48409b813f0362 0x15e4047830d06a6 0x14743a587590366) (w 0x158c3328636826f 0x15e4522845d10fa 0x1d2c3ac81370363 0x122426c8f0e826f)) (q (w 0x13ac06982a30e46 0x147409b83a305b6 0x15e41a9874b0eb2 0x18dc09f413780e6) (w 0x4409b426981d2 0x4cc27582a2826f 0x111c22e845511b6 0x6cc047830d0242))) (q (q (w 0x5c16083fe8547 0x45430a856486a3 0x122428b835086d3 0x169c1a980210886) (w 0x4dc71782a306d2 0x38ca1a8c5790022 0x169c308826b07ca 0x3b6457b436d8af2)) (q (w 0x38bc1a983091c66 0x1db4762430986d2 0x1d21b9c1b306e6 0xecc15a83731c7e) (w 0xc242f882c107ea 0xdb400b80d30b4e 0xa8c1b4835104d2 0x4409b8e2f0af2))))) (q (q (q (q (w 0x2cac1fa40d386a6 0xb142b181030582 0x9a41b6801701a6 0x23c186835306a2) (w 0x4dc71782a306d2 0x1d2c3ac85790022 0x1db405989648023 0xfe2059c3f90766)) (q (w 0x17c4059811907aa 0x15e42ae83530242 0xffa059c0110b4e 0x3cc00b8075057a) (w 0x11fc0a18145022a 0x15e41a980b308b2 0x34e5d885628167 0x4de187812b0ac5))) (q (q (w 0xc7c09b82890881 0x93209bc57908b2 0x187c00b831f0792 0x1a6c16183f7026e) (w 0x23c18683530242 0xfda09bc1c70022 0xd4c08c82bd07aa 0x26a126c1cd00ea)) (q (w 0x9342ae826988b2 0x7340e38075026e 0x9a2059c5790166 0x4de2bc855d11aa) (w 0xfe20dec1bd0415 0x4641ea824d86a6 0x1d415e83f684d3 0x4641ea8269039a)))) (q (q (q (w 0x329209bc353026e 0x6dc09f83f501e6 0xd4c30f855b038e 0xf2416083f484d3) (w 0x4cc2b08115002e 0xc3a099c3530242 0x158409586370412 0x9a409981cd00ea)) (q (w 0x111c22e845508b2 0x15e4047830d06a6 0x904095c011026e 0xa0470987368267) (w 0xc3c0de8353061e 0x13dc282812d0912 0xd4c08a861f185a 0x2cc09b85a70af2))) (q (q (w 0x158c099812b0022 0x26a059c12b0af2 0xd4c5f6409b96fa 0x4ce1e483888257) (w 0x4de0e38115027d 0x2cc039812b0415 0x122c26587b68257 0x236c183413f886a)) (q (w 0x158c096813f0483 0x4ac18780b30af2 0x115412040b386a6 0x2ce1a9812b0166) (w 0x25d416785251679 0x1d84051896312ae 0x1a6c0d840a3943e 0x2cc1d1838f0146)))))) (q (q (q (q (q (w 0x1f42d3808f0022 0x1d1c01d401186a6 0x1b5427e84d08077 0x28e7638976811f) (w 0x3592059cf2d126d 0xbac6b1412b9aba 0x2a0433c412d9aba 0x1d7209fc9570d12)) (q (w 0x6c609f806580ca 0x1d9a09fcaf1027d 0x14c4c742418746 0x14c01c879684d3) (w 0xad60298a9e8547 0x1e6215ec0531355 0x14c03042eb80a6 0xc26029879c80c3))) (q (q (w 0x212186c0530f15 0x1e6a042c03900a6 0x1e3218fc03900a6 0x1e821a8c03900a6) (w 0x1e921b4c0530072 0x262a1b6c03900a6 0x26a21b9c03900a6 0xe43c243dd8072)) (q (w 0xf9e01c878087cb 0x3122007c039001d 0x313a220c03900a6 0x14c62244438072) (w 0x14c2eb44718072 0x14c01c8c5e88e7 0x14c01c8c6288ff 0x123e01c8c928913)))) (q (q (q (w 0x341a25fc039186d 0x14c42344cb80a6 0x14c3c844cd8072 0x14c3d344d18072) (w 0x13ae01c8c8289af 0x5be01c805302dd 0x13ce02980390b41 0x142e01c80531665)) (q (w 0x36ba28ac0531c3d 0x35ea28dc03900a6 0xe4740451d8072 0xe4710452380a6) (w 0xe440b453380a6 0xe4443455980a6 0x15fe01c8b6c8ab7 0x17622c2c0531b39))) (q (q (w 0xd8a2c6c0530072 0xe43f9436380a6 0xe431e459780a6 0x8fe029823e8b43) (w 0x7e22dcc0531045 0xe44fd41f980a6 0x14c53a45bf80a6 0xe40298d6e8baf)) (q (w 0xe402983188bb3 0xa36029828c8633 0xa4e02980390525 0x91e01c8053048d) (w 0x17be02980391769 0x1601c80530009 0xa5e01c8053052d 0x17d601c805319f9))))) (q (q (q (q (w 0x552260c0530981 0x2ba029c03900a6 0xda415a40398072 0x5561ee82b4815f) (w 0x166c2cc8b2d0bad 0x30d45f189248baf 0x184e0b085b08c1f 0x129c1b780cb00e9)) (q (w 0x32e0af838704fa 0x7ce04a861503e5 0x6d453280cb19f1 0x32e0f982e9036e) (w 0x9f20f9cb9112ed 0xba40658eed0796 0x95412840cb82be 0x12bc67c8d511c32))) (q (q (w 0x32e1e580cb02be 0x4d609a812f0aa5 0x94477682790d09 0x57c30a85ad0bc6) (w 0x69c2b342798796 0x32c30a863b04f2 0x5ec23940cb82be 0x2b5a1b7c27304f3)) (q (w 0x15a44b6461b9b9e 0xb6c16c8f188c4b 0x6d60da80c68c5b 0x205432e8b61002d) (w 0x18ee3d782ea8c6b 0x154231ec7ad06e5 0xb640a5463f811a 0x197e0398b848297)))) (q (q (q (w 0xf8231ec63d0939 0x378a335c4d91a06 0xd82337c0f10236 0x1c345cd436194c2) (w 0x32dc5ab89ef0d36 0x1a0619c89b68ce7 0xba2343c2db1b29 0xd845b8468b9412)) (q (w 0x39d40f343619b82 0x2574217802f1212 0xd3c5ba8c5b127e 0x1a362988bc111e6) (w 0x1a5634c8d7713c9 0x278c5c185950201 0x32444e98af912ba 0x14c448e8b75127e))) (q (q (w 0x34a22cac68d12c6 0x2f5c09c82bd0faa 0x12c4b1885d19d2 0xcfc1028b75127e) (w 0x16544a68c5711e6 0x1a340ca89088d1b 0x258a2cac595129a 0x2422346c95f1572)) (q (w 0x256c346869d9b0e 0x3a3c01b468d8b2a 0xd541d18be91e96 0x16544ad803785b6) (w 0xf1c2ce8e5a86ab 0x3b822cec34f146a 0x1cc1618255096a 0x147c0d78016896b))))))) (q (q (q (q (q (q (w 0x8da0d7c7390a32 0x24741998205043a 0x1a7e1aa89090b3a 0x1a7c4ae8c2f0d29) (w 0x16544ad81af0572 0x1a7a34ac3550b3a 0x72c4ae83fb0572 0x1a3438487030796)) (q (w 0x299a34fc59512b6 0x1a7c34a83c904b6 0x12644ae46958d1a 0x30bc27a89d28d3f) (w 0x1b5c57d895d0d32 0x256c2ce891d0d2a 0x13d61aa89090b2a 0xf241f58709035d))) (q (q (w 0xfae71186e90796 0xd643a6809d0901 0x1c240e58b1d07fa 0x242410287390e7a) (w 0x36d2240c6e90a3e 0xccc17c46958e52 0x2472199c205058e 0xccc160822f057e)) (q (w 0x1a5435488df0d32 0x1a341f5848107de 0x256c1c783551212 0x13d41d38e230b2a) (w 0xcfc36288f286ab 0x256c199891d15ce 0x258c1ca82c90b2a 0x256c34e83550aee)))) (q (q (q (w 0xfae00c83558b2a 0x1f41f7ca7f15b9 0x14a426889d68903 0x14fc2ea873f0a4e) (w 0x15d40a280cd0a86 0x24fc53f842f133e 0x25844a684810022 0x74c1a9896307d6)) (q (w 0x6940d6814289eb 0x16562758744834b 0x145c248468d85d6 0xc243ec445b88b6) (w 0xd0456545178576 0x19e40078df28d2b 0x3e3a082cb059a 0x2d5c22e8615056d))) (q (q (w 0x117e22f8b94856f 0x35606a80dd02a9 0x234a34ec1e5045d 0x10cc33c42ab8556) (w 0x1afe28e86788d5f 0x15b40a4866b0e9d 0x2d64642814986c2 0x244a335cb7518ae)) (q (w 0x19ac4ab8a4913b2 0x3a62362c92711fa 0x255c3628a8106ae 0xd643aa43578cd6) (w 0x2cd21abc3570d8a 0x641aa86c5943e 0x121c4a4866b12ae 0x249c47e89d91226))))) (q (q (q (q (w 0xd5c2b9866b12ae 0x17a1abc3570af6 0xd5a02fc66b0032 0x255a02fc05f1a76) (w 0x194423e44878d8a 0xd542928a8112ea 0x19ac4ab801900be 0xd2e57c83570696)) (q (w 0x23f41a58f331225 0x17c1aa85251502 0x2f0433589570032 0x56c1c3405f86ae) (w 0x17e5ba805e8697 0x25021aac39908fd 0xd5e2e085251592 0x15da23ec06116c5))) (q (q (w 0xd5c1f580450646 0x141455643238a62 0xd3c41982bf146a 0x16844024357884e) (w 0xfac56f8b068ae7 0x242c2988af900b2 0xdca191cb750646 0x14c413246c58f76)) (q (w 0x996298805915f2 0x300411681eb0da1 0x1c0c24c87330972 0x1a643ae82390dae) (w 0x12e659a89188933 0xc8c5ba85cb0931 0x58e59a81628933 0x51c36b838f1635)))) (q (q (q (w 0x166c3ae8761092a 0x14942e581630b32 0x1da4377876d0766 0xc8c2f98b2d0aee) (w 0xfac24c84b90062 0x2dd419185cb04ca 0x2c40b5814c828f 0xfac1bd859c829b)) (q (w 0x58e2988577008a 0x2a42cd819b0009 0x5ae2f9876d031a 0x51c4fc869905b9) (w 0x1a745618d4c84cb 0x18ac0dd882f04ca 0xfac2f9834f0b96 0x51c4fc869900b2))) (q (q (w 0x99619180310a62 0x51c132800702c5 0x58e1928566828f 0xa5200cc019028d) (w 0x51e5bf8b7d0232 0x99601680290a81 0x14c400c80fb00b1 0x15dc5858c42852b)) (q (w 0xfac2e0852516ea 0x3ec3288a6c85bb 0x27da07dc01916ea 0x1612191c53115b2) (w 0x212447486e31712 0x370c13b80fb0646 0xfac2e08525156e 0x2dd414a82dd06ba)))))) (q (q (q (q (q (w 0x6207dc01915c6 0x342a07dc0fb1a76 0xa5600b85190c0e 0x44e0e481130285) (w 0x6607d8d870031 0x199433180e91075 0x243c06d88f881f7 0x8362e7820c8393)) (q (w 0xb763be8215016d 0x147c28c8ac71981 0xb1c6454323868e 0x88c3e482ea86f7) (w 0xb3c6d682968933 0x23cc497833d0772 0x2af43ff8484867b 0x1fda242c45d0d36))) (q (q (w 0x15c424244b9868a 0x110c2618514890b 0x2d54314875d0ec2 0x246c00c89268887) (w 0x64642891a8a83 0x12343a4459b924e 0x167600c805e891b 0x166c64884690291)) (q (w 0x2dd448c45418a82 0x1c6c00b45418a82 0x166e3828e370e3a 0x249a315c8db166d) (w 0x6cc48e859b007e 0x1c841b3403f923e 0xfa1b3caa50e3e 0x2ebc0cc403f8ad2)))) (q (q (q (w 0x2ebc65880048333 0x10ec07780748b37 0x7d2388c54d0aa2 0x36ac49f41f585ce) (w 0xf7433c8d7d0842 0xb2c2da84c9056a 0xbe43b0875f019a 0x33a442e8d530602)) (q (w 0x5dc2c242e7929a 0x1ee03d89648e37 0x376c38ec081125d 0x23cc19b891d0662) (w 0x24241f589610686 0x194437d85ee8e3f 0x33437681688e43 0xcd20b4c53b0a86))) (q (q (w 0x3dc4538e8d03ca 0x26427f46ed91e6 0x347c15a85a103ae 0x1b94479885d125e) (w 0x19b421486e30202 0x5a4217893f0eba 0xcc450f895b1bca 0xcec48e86ed129a)) (q (w 0x1c7c1f58961068a 0xcec479891d1bb6 0xcc41f58961068a 0x1c7c27a88f282d3) (w 0x25841a2853102d2 0x2d453f44f587d6 0x160404e8b0d1c5e 0x28bc31f40b583a6))))) (q (q (q (q (w 0x2d41a288f28cdb 0x253419883eb12c2 0x5a638f816909ea 0x2c342a7843b14fd) (w 0x38bc0e980f70b02 0x27227ac3ad1aba 0x5a402581290376 0x153421d893f0ad2)) (q (w 0x23cc09580cd0ad2 0xeb47178d5d09ea 0x28fc49f44f5868e 0xb641f589610856) (w 0x179c0fb88f3068e 0x12ac369471f8ad2 0x494081832d158e 0x2c3c3338213024b))) (q (q (w 0x2bc449f895f0096 0x25841a381690afa 0x199c092432d87d6 0x2c3c578821312be) (w 0x25841a381690096 0x2844660412587d6 0x10dc19187391812 0xa041968125127e)) (q (w 0x1d4046841d0112 0x3340fb871f1d7a 0xeac18388f3009e 0xb6461484f51ac2) (w 0x69c557432d868e 0xb6456383f5030a 0x114c5ca4185868e 0xa044af8667030a)))) (q (q (q (w 0xcb4090820b15e2 0xc0c046843703ee 0x1db42f88e62830b 0x259419383b3158e) (w 0xb640c281e50116 0x16d43554185868e 0x38bc0d3c7610876 0x6160c283ab071e)) (q (w 0xc1c759838f034d 0x6161a382d9030a 0x1db43b48cd90b2d 0x40c3118a5d12ca) (w 0x12dc3b08e450252 0x3acc1c7892f019a 0x217418387ab0616 0x25840b4834705b2))) (q (q (w 0x83a094c04b07d6 0x9c428b41a789a6 0x2754137849883cb 0x82c0eb81e50ebe) (w 0x1cc14881f710ba 0x69c6108311096e 0x12c09481f70476 0xcb44ad8185127e)) (q (w 0x69e1f5896102d2 0x82406681250119 0x1d41d580890512 0x4a40fb81a71c5e) (w 0xb646148185127e 0x1bb4196895b068e 0x29342bc8a2c824b 0x49456e8a1e8253)))))))) (q (q (q (q (q (q (q (w 0x2534564812914fe 0x4a6094893f024a 0x3724223868312b9 0x25943b685f10ace) (w 0x84c5c38a5d0766 0x1cfc19a811702ca 0x12e2094c2d90252 0x15fc1f28c2103b2)) (q (w 0x24bc68c8b2506da 0xecc1e38a3b0ed6 0x149c3a1816910ba 0x12c1f589610a52) (w 0x14d4569830e830b 0x2c3c72281f7019a 0xc9c50a82130206 0x1db20d3c34705b2))) (q (q (w 0x12c0b48185032e 0xf4c4b241858766 0xfac4b081a7030a 0x256c50f8442830b) (w 0xb3c607419790ba 0x24bc1f58961067a 0x12841528016834f 0x1c2437482ad0e72)) (q (w 0x2a9c4af41d780e2 0x47403988c303ae 0x28546388cc10426 0x25741a382d9064e) (w 0x306a0ebc323090a 0x15c41e78ac70642 0x41c21141d783ae 0x7445ef41d98cc2)))) (q (q (q (w 0x76410e895c83cb 0x23cc0d08169063a 0x1db42f885191a16 0xdba0ecc9630782) (w 0x2e94555820f9512 0x24fc080823915e2 0x257c6f7895d132a 0x1db42f8862110ba)) (q (w 0xf2412d89c08477 0x84c11d81d9002e 0x319418e8741125e 0x1bbc0c981691b62) (w 0xf043b681a10ed6 0x116428341a192c6 0x1d400b895f0942 0x25740e881cb18da))) (q (q (w 0xc842b889950c96 0x76616082c30a42 0x1f0c3ae86e30579 0x19240e182030b6a) (w 0x49c72281bb02e2 0x12e410c8297062a 0x342c4798c210096 0x5a40d0862110ba)) (q (w 0xae41f5896112c6 0xb0419081d9127e 0x54c1e58a3882e3 0x1d40e5813b034e) (w 0x146428f80171c5e 0xb0c4b181690c42 0x5c40ec8a7f0582 0x1d7c28f8b128277))))) (q (q (q (q (w 0x30820b8c38f1c5e 0x161449f81c384de 0x19ec4ae84c50d36 0xfac4b0885d13aa) (w 0x3cec05e41d982f6 0x1ee41ee8151020a 0x1cfc3a086570caa 0x16141cf8ba50fb6)) (q (w 0x21740ec81f704e6 0x1d743af817b05da 0x23cc39d87390dae 0xa0c0d382db06ba) (w 0x258c0b4862102e2 0x54613981c2817b 0x1d7c262817b0b0a 0x40c2b241c38eba))) (q (q (w 0x6ec3208639024e 0x70c36b81af021a 0x12c6448475088e 0x2f42848521127e) (w 0xa0c47981a706ba 0x188442e813b02e2 0x5a41f5896105da 0x156205ec1a112c6)) (q (w 0x274209dc04b1a46 0xf7a0b8c7090cba 0x24fc29081710396 0x17c40d086210276) (w 0x1bbc3b583bf0ed2 0x934479413b817a 0xecc0b8813b0396 0x265c49783a30ed6)))) (q (q (q (w 0x19e205ec0bd0dde 0x147415e8a8904ea 0x4c0688805100e 0x267c29f8f2f0277) (w 0x23cc42e842f030a 0x5c6092894d0252 0x18840b881d7127d 0x2f64b180bd123a)) (q (w 0x8e4555820f15e1 0x1e5442e895f0202 0xf541608f2082e3 0x147c00b8e2f0ef2) (w 0x194c0b841858a32 0x1cec34d893f02e3 0x257c38589630c42 0x2594064818506d6))) (q (q (w 0x16d403241a1817a 0x183464b83ed0c92 0x3240c281a10582 0x25944b1836b0e16) (w 0x30cc49740c9817a 0x257a0c2c3b3079a 0x1ddc79a86ef1d6e 0x257410e81850c12)) (q (w 0x2594435891d0192 0x2f64b18169017a 0x258c4a68bbf00a5 0x217432485b51aba) (w 0xfac4b080bd1212 0x2592029c2c307da 0x14c2f8860d0eda 0x24ba029c2a70766)))))) (q (q (q (q (q (w 0x5c1e589631a12 0x258405e89090a32 0x14e02982a707d6 0x1d8a03fc3d500fd) (w 0x2f4414b40c98792 0xf1c48e82c71b62 0x1ce436b89910ed6 0xecc05e89090c42)) (q (w 0x1fc4b2896300a6 0x1fe6d8829680a7 0x14c28c80c90e39 0xd0405e890912c6) (w 0xfac4b080bd1212 0x31cc03c8bd280a7 0x314400b891d0942 0x9541f589610326))) (q (q (w 0x31cc03c418584b6 0x95405080170942 0x14e4239407984b6 0x335c1808bdb0cf2) (w 0x1d7c25b820519d2 0x1d84684892f1c46 0x2f4484862110ba 0x258c0b483eb12c2)) (q (w 0x3d5464b40a1871e 0x79439c41a18eee 0xc9a0d3c2c1021a 0x314460b891d0e8e) (w 0x1d411783730942 0x321c27082bd07e6 0x5c182873918fe 0x7440e588f317be)))) (q (q (q (w 0x2f4484885d03a6 0x258c290816900a6 0xcba0e1c3eb12c2 0x1e43668667018a) (w 0x87448e82e11cb6 0x1ccc533869b12ba 0x9e20ebc21308f2 0x2b943ae874100da)) (q (w 0x75c36b8d550cee 0x70c1fd82b9046e 0x301c44b8ce9034e 0x257c23c81a112ca) (w 0x8140408ab9125e 0x2424310885d0a42 0x258c0b48053017a 0x32b413c41a18142))) (q (q (w 0x1d7c3ae8205112e 0x33a4310885d0dae 0x24244b181a1127e 0x106434b41a7817a) (w 0x1b3403c838705d2 0x81411b86610426 0x1ccc39c82b90d42 0x70e533847907d6)) (q (w 0x2474155821d0d3d 0x54c72d8205046e 0x5c03a82b90e62 0x95428c851f035e) (w 0x69c53381c304b6 0x20449780a102d2 0x24244b180530342 0x5c44af4053817a))))) (q (q (q (q (w 0x68449f80530143 0x12029c9630c42 0x31b46f78b2f0346 0x5c637a86590df6) (w 0x1dac0d1829d0ab1 0x19fc225807b0ed2 0x1884040892f1d6e 0x14c37780bd1212)) (q (w 0xb1c60741a18cb2 0x36b40828268834f 0x6844af41c398ca 0x14c385870512ba) (w 0x29437d85588343 0x75e3b581a30ca2 0x75c4ae87030141 0x18840d089650ed2))) (q (q (w 0x2864b180530dde 0x15c403d8a470c85 0x24fc29080530dde 0x2424040892f0142) (w 0x30ea03dc963017a 0xd044798a990e86 0x6864a683eb12c2 0x17c40ebc76912c9)) (q (w 0x1bbc538858b130a 0x28449f852100a6 0x1d7425a81008143 0x2840d08d5d074a) (w 0x2f44848081125e 0x1ee03d85b512c6 0x1f9402940a19622 0x2594389860c8343)))) (q (q (q (w 0x68602985f10342 0x384413c82f11b11 0x19dc4ae8411142e 0x19744af8b670ebe) (w 0x192440981cb17be 0x258c05085b50342 0x217403d86d70e4e 0x14c05e89090c42)) (q (w 0xd3417084e880a7 0x286071863e80f7 0x159a05ec0e30e21 0x3a0c38c40e3823a) (w 0x76660785328343 0x14c4ad8b2d0bf2 0x79616783b902d2 0x83e04083471211))) (q (q (w 0x24bc441825d0341 0x8a41938963041e 0x220a0d0c2e31716 0x1a8c0f2892f0e06) (w 0x68448e89630cfa 0x394455f41a192ca 0xec449781e5123a 0xecc4b1876b0dde)) (q (w 0x1a8c01089650342 0x22ca0d0c67d0cd2 0x26d40a081f110be 0x5060d087150cd2) (w 0x19a40108b27011d 0x17c438281d6811f 0x17ba047c08f0dde 0x17e46e241a199d6))))))) (q (q (q (q (q (q (w 0x2045eb892f0bde 0x256c054885d19d2 0x2fdc48441d780a6 0x25744b1896503ae) (w 0x23c79a81418282 0x2f3468f85ee811f 0x6820ebc92f19d6 0x17e42fb81a19a3e)) (q (w 0x14c4ad885d0eda 0x5041e6808e83e3 0x1ac5fa8908811f 0x504334808f125e) (w 0x119427c406b92c6 0x25740f88962811f 0x2b1c16c8e5d011e 0xecc1a382bf125e))) (q (q (w 0x247404589650d6e 0x25742328324811f 0x1bbc047895f1bde 0xecc16c832b0ed6) (w 0x22c4b286b7158e 0x8e2045c91d068e 0x14c4b1812515be 0x2aba047c6a3123a)) (q (w 0x8a41158e490086 0x5061a3846508c6 0x46204dcd910135 0x265a04dc09b16f6) (w 0x9cc15a85850a36 0x8e45558af10ba2 0x2f3c10686a310ba 0x26c4b2805312b6)))) (q (q (q (w 0x23e4b1808f05da 0x75a08cc6e11a2d 0x256c054885d18e2 0x75e4b1895d00a6) (w 0x23c0eb82f312c9 0x5042ae41d78622 0x17c404c808b0b22 0xfac0928129032e)) (q (w 0x23c4af82ed00a6 0x39a44b2831112c6 0x37d4497408b83ae 0x24744b281e5024b) (w 0x198433e89630116 0x233a094c08f12be 0x4a46c0855f1c6e 0x4a6047895f0e06))) (q (q (w 0x5062a1842f05fd 0xda40bb8173100a 0x193c21880a50bde 0x2a5413b885d1bea) (w 0x6820cbc05312b6 0x258c029895b10ba 0x305a0d0c12912ba 0x233c0ad81530cce)) (q (w 0x1a1c4cc825b00f2 0x23c4af80c908f2 0x38443941538746 0x199c36584fd09f6) (w 0x55c5ef40e18cd2 0x215a0ebc8730da2 0x1d820f2c3a305b6 0x2344a68a1f032e))))) (q (q (q (q (w 0x3840eb825503ca 0x257c09286670cd2 0x24bc0a983a3011e 0x4a44ae80a90342) (w 0x2474029895b179e 0x26c4b289630116 0x49636b8a9481c3 0x26640d68cc30acd)) (q (w 0x1c1c38480c917c2 0xb6c1d180e10dde 0x2f3c05481a1125e 0x14c4ad809b12ca) (w 0x22c48e808f12be 0x502045c12912ba 0xe7c02e817702e6 0x23e13b87db100a))) (q (q (w 0x49a070c3bf14a1 0x143c6ee88f30096 0x1db448e819f0c5e 0x17e45e78ddf100e) (w 0x4e467485ef057a 0x26c4b28bd70152 0x22c484895b10ba 0x242438e805302d2)) (q (w 0x275a094c9630116 0x65e3288153840a 0xe140ad825b119d 0x56e23c82e9070e) (w 0x24ba0cfc2e11369 0x204094895d18f6 0x6864b1808b1212 0xc244158ab90dfd)))) (q (q (q (w 0xa84674813917ae 0x256c42e876d0ed2 0x14c4b1808b1212 0x259430f84e10252) (w 0x6862f880530342 0x327c0ad41ad8c3a 0x8dc4338213071e 0x1f643f382bb0786)) (q (w 0x2f5c3b483090dde 0x4e43b68c0719d2 0x257c33081ad12ca 0x2044978ab9040a) (w 0x24244ad896110ba 0x5a4094895d0116 0x17c41f5805312c6 0x6840db8193012a))) (q (q (w 0x686151876882b7 0x256a0d6c3cd1759 0x75e4b180530272 0x1e472d81a71239) (w 0x1b3c15e825d06e6 0x1b5c13b838f0d9a 0x2ebc3ae87611962 0x2f5c4b2866110ba)) (q (w 0x24bc0d6870312b6 0x258c02981690102 0x25740ad808b1212 0x25920f2c1d70252) (w 0x20449781ad07c6 0x5a4094895d02b6 0x7c6045890912c6 0x11c463a820505cd)))))) (q (q (q (q (q (w 0x75c5eb885d03e2 0x6143ad895b0b96 0x1b340f2806b0d9e 0x259433087030dae) (w 0x56c040892f035a 0x14c0b4812912ba 0x33a4045890912c6 0x1ae045890912c6)) (q (w 0x5a62fc86df0ed1 0xc440dd835b07f1 0x135c52581210766 0x7c41b984710a66) (w 0xc2415e882b02d2 0x1ac3af838f0736 0x6b44b28bd703ae 0x24bc4ad885d0d46))) (q (q (w 0x4a44ae815b0102 0x24244b183eb00a6 0x2ae44af40538116 0x258c045890900a6) (w 0x1ae16683e480a7 0x1102045c73f1afd 0x28ec16780b70012 0x46c6e4832e8013)) (q (w 0x26d433286630626 0x19a094c2e116b6 0x2a4c17540678cd2 0xcac0558de282b7) (w 0xc44c040ab85b2 0x6b62bb8936830b 0x33fc0ebc6670cdd 0x84c62d8eb483cb)))) (q (q (q (w 0x644a9834f057e 0x7c61ab805f0062 0xd3c5ad89b503c9 0x7d20f2c1f105c2) (w 0x161c15441f18cd2 0xd3c51281e483eb 0x137c2a48f2283cb 0x8342a38f22841b)) (q (w 0x1d44e784f70a02 0x2ef2077c0ef1e4e 0x2dd40ee420d8ada 0x95436086cb01de) (w 0x32417483b10716 0xdf438386d481df 0x3245f986670956 0x3bc1f48a24841f))) (q (q (w 0x17aa077ccff041e 0x2dc40ee820d10aa 0x31406080c90ada 0x1d245f9816102ae) (w 0x316077837f19fe 0x15442aa85830389 0x388c5ef8a6681df 0x71606280ef17f2)) (q (w 0x77626e84cf0da1 0x299a077c0ef038a 0x315c67641c59c46 0xa2c1c2838905b6) (w 0x2fe40ee8075038a 0xf5a0e2c0ef018a 0x15342c38e0f19da 0xb6c17486d5082a))))) (q (q (q (q (w 0x71407780c50e8e 0x2fcc060838c838b 0x31444180ef038a 0x184c1c18bf281df) (w 0x386400b84fd1ad6 0x96c12a80cb06ca 0x30410680748197 0x220c5f9825502ae)) (q (w 0xe1a0e2c0ef018a 0x31402f81c51642 0x15b405e8360838b 0x1d2433081c503ea) (w 0x3bc12a81e517e6 0x1d3a05ec0c51106 0x262403a8aa30e5e 0x133c36641c58872))) (q (q (w 0x7762a688af09ba 0x6243a7872f07f5 0x26240e280750aa2 0x1d20c4c1dd0872) (w 0x1b344c484a51156 0x11e26e8046838b 0x104c2ae83210311 0x71402380751156)) (q (w 0x1d1c17483770ada 0x95412d80cb017a 0x2f6062888301de 0x8e0378bf90045) (w 0x33b42b1812f1ea5 0x15b42a68b710826 0x15742d2865e8197 0x15b421b84130186)))) (q (q (q (w 0x273c09a8f5281df 0x33b4061865f0b4a 0x3bc345855308aa 0x8c03a82850196) (w 0x1d246fa83b10712 0x11c35e86bb195e 0x15b405e80c50d72 0x269c20c80d28047)) (q (w 0xe243a382e90702 0x8c1d28255070a 0x93a061c0c50ada 0x3045f98667094a) (w 0x29fc1ac81428183 0x5c08a89cf0356 0x117c7808e0f08aa 0x10e425282db0d16))) (q (q (w 0x8342b68bf30cce 0x32e01180c300ea 0x34e17486c70761 0x1d410680c10196) (w 0x33fc05e80c50186 0x141430f40c18046 0x3d47218b5d022a 0x3c042b1855d130e)) (q (w 0x10dc20a841307c2 0x22ac03780710cce 0x55c06940c38ada 0x33fc01180c10186) (w 0x8e05e80c503ca 0x15742b3857b018d 0xe22060c61f017b 0x3a2061c2ab1902))))))))) (q (q (q (q (q (q (q (q (w 0x3f40bf801f0172 0x22443983850482 0xb6c1d18be91d4e 0x138a00fc023008a) (w 0x118c06080bd012e 0x79400d87490762 0x6e3308023008a 0x19841d88703193d)) (q (w 0x79400d8093045a 0x8c02f801912a2 0x2e638a84268037 0xc43f18dc50035) (w 0x17c00c89510172 0x1b5200dc023008a 0x92a05cc2ab19a2 0x1e7c1ee81e3031a))) (q (q (w 0x1d1409c852d056a 0xccc1ce839b0cb6 0xb1c28680310fc6 0x7c3288907044e) (w 0x21644a7801b06ea 0x15041ae805f0032 0x11402986a303ca 0x12c437401b8046)) (q (w 0x241c571893d11e2 0x7942a0803716ea 0x6c02f80190046 0x1a3c05c8690803f) (w 0x198438186990d52 0x794022801f12a2 0x6c02f80190046 0x6c55c89528037)))) (q (q (q (w 0x167457c890700be 0x10fc20983e0803f 0x8e2b6820d0aa6 0x7e34c8b6b003d) (w 0x7c0f28c910291 0x2ba44a8403796ea 0x51c5b38541023e 0x17c00c801f03ca)) (q (w 0x13aa00cc0370036 0x3ea00dcaf103fa 0x6d42b1401f8e8e 0x6cc02940378aba) (w 0x2dd42ce893c808b 0x20448340b98cd6 0x6600c857700be 0x152c01140bd8b3a))) (q (q (w 0x2e42348a2b06c2 0x15b462b89f10ada 0x2f4642859d0032 0x110a011cd870033) (w 0x2b7c04d80310fc6 0x253c57c805f00b2 0x8c00c82ed10b2 0x6600c81950b3a)) (q (w 0x14ec29e80d90bb1 0xc61a8882c8047 0x16636780790d99 0x243a02fc2e90695) (w 0x1e65b386b31b16 0x1c0205cc6370acd 0x87c56d8a5909e2 0x23424b863e817b))))) (q (q (q (q (w 0x31624e859e8183 0x31e48985bb1215 0xed2065c11d0f0d 0x6435040d3879e) (w 0x3be00c897281d3 0x244207dc01911f5 0x644aa411f8032 0x4d600c8590825f)) (q (w 0x25fa0a3c019128d 0x6449241498032 0x5fe00c897882af 0x25aa0c4c01910d9) (w 0x6478241958032 0x6ce00c85568357 0x20da0dac0191061 0x6404841c58032))) (q (q (w 0x2ce00c80b28123 0x337a0eec0190c1d 0xd1c00340198032 0x18dc4d741e3864e) (w 0x7d6160873683cb 0x14a106c5b300a5 0x16ac029420f8b5e 0x8ae77781ac8433)) (q (w 0x218a11dc6270311 0xd1c557424d8cc2 0x90616d8240849f 0x116a134c663193d) (w 0x199c22f42818d36 0x2d61a980b48507 0x32a03dcac700f5 0xc8476d40cb85c6)))) (q (q (q (w 0x9ee039827a8513 0x13fa148c02d0bb1 0xa406a429d8692 0xa861a28a7681ab) (w 0x2a72151cb690291 0xadc63742a5869a 0xaa61cb8354854f 0x165a156c593090d)) (q (w 0xcdc0d342b78272 0xe001828c834f 0x8fa146c00d0d91 0x1d0c149423f93d2) (w 0x15e26a80568527 0x14a15cc4a700a5 0x127c02942e3895e 0xbce308805285cf))) (q (q (w 0x14a181c4ad00a5 0x177c02943058bba 0xc2e2f08052860f 0x14a189c60100a5) (w 0x181402943158c06 0xc9630a8052863b 0x14a0afc15f00a5 0x1794029415982b2)) (q (w 0xcb62f18052864f 0x14a199c4a900a5 0x16b4029416182c2 0x14e2d88052866f) (w 0x17b219ec5930961 0x164c30f43498b26 0xd3e2c985ea8697 0x1621aac7471075)))))) (q (q (q (q (q (w 0x149454b405980ce 0x1b63a0806c86af 0x4fa001c2cb0005 0xb3c149413f8d46) (w 0xd6618282188527 0xac619a82b102c9 0xd6e33282291535 0x2802141c9890505)) (q (w 0xa421b0c6590de6 0x1994784436581a2 0xdbe059874486d7 0x3ea1bac5cd1711) (w 0xbcc00b4377867e 0x1a6c088437d864a 0xdfe28d876a8223 0x8c21c0cc6d02ad))) (q (q (w 0xafc42d83f7176e 0x110a118c3c7070a 0x14240fa43838be6 0xc941be86290cba) (w 0xc7419b41f58be2 0xc54324431d82be 0xce411e43898a32 0xacc39c423d8096)) (q (w 0xc2c03a42b38582 0x198c20f438b860e 0x1cc0378348871b 0xb5616a85a080df) (w 0xe7e00b865d19e9 0xca21dac161066d 0x2022194cf151d0a 0x17c45ab43bf87ca)))) (q (q (q (w 0xf360ac80528787 0x6a40d283250371 0x8620d2c115038e 0x16ec0cc41a98572) (w 0xc5410c41b98be6 0xf4e1c581c78606 0x14a1eac3030d99 0x1bf40c880e705c6)) (q (w 0x2040d640e782b2 0xf5e19089ba8323 0xf521f0c399011d 0x17a1eac6610e2e) (w 0xae406480171c46 0x19c366830305c6 0xf5a1f4c0250cc2 0x47a1ebc575004a))) (q (q (w 0x2ba0c8c1490322 0x2a43a88bcf031a 0x6240e785f30272 0x199c36643eb8292) (w 0x237c0b043f585c6 0x126a1fdc15907ea 0x104e35a86b30dee 0xb0c37582fb07fd)) (q (w 0x1056183838b1c5e 0x19da20cc66910ed 0x2a540ca441d987a 0x1c419e441f8202) (w 0xcf601088df139a 0xe9c27e8d590c91 0x237c4e6825d02fa 0x5f628c802105d2))))) (q (q (q (q (w 0x2042211c3030431 0x2b240974427861a 0x210c0a34437828e 0x12440f2804e8873) (w 0x1a6c2908a571196 0x79622e85710e1e 0x27221dc7431939 0x862220c1d30b02)) (q (w 0x1b4a225c3131a1e 0x14a229cd0d1bf6 0x1c2222dc5551a1a 0x14c1fdc3fb02be) (w 0x39242b3445f8572 0x198c1ec83db0236 0x18da094cb5b0252 0x15742b0846306d6))) (q (q (w 0x2d6c332812886d7 0x2c205816e8253 0x1ae165806a8017 0x326a018c0310dfd) (w 0x81465143d98a4a 0x102e03582f887b7 0x11d63a2888b13ad 0x1572243c2d50569)) (q (w 0x194c4a944918626 0x126619089f4892f 0x126e29285c3194d 0x19e224eca170569) (w 0x127e16682911116 0x212211dc23b1091 0xb4014802b1bda 0x40c09080908053)))) (q (q (q (w 0x1272015cc650012 0xa7c2b340919562 0xa7e19a81170426 0x194c36e82030ced) (w 0x123c4eb828c893b 0x149c15a84d10fe2 0xbd474544a78a52 0x1d1416682910a7e)) (q (w 0xac41be42f5891e 0x2ffc17a429f853e 0x2460488a170ca6 0xe207fc5c901fd) (w 0x275a01cc7431b8e 0xdca17ac28d03fa 0x2a45ff8745097e 0x101431e44a98ca2))) (q (q (w 0x14ec2cc818d191a 0x14945d7850b01fe 0x12ae2db80ff8be6 0x3121bac37506c9) (w 0xe43de87fd029a 0x279c1ec8745059e 0x149429d84290a7a 0x3c9c13d84828073)) (q (w 0x22c17e40c59176 0x279c048414d81aa 0x87c70044838936 0xdcc085837a8937) (w 0xee414b410b8f6a 0xd8e0bd8362852f 0xdee6328105016d 0x12b64748d351209))))))) (q (q (q (q (q (q (w 0x1d2401bc463006d 0xee42f8802a895f 0x35e2015cb2d132e 0x5a0e4c9450392) (w 0xdf4211833702be 0x12d62da83368963 0x12de1dc8009132d 0xcd226acc670121)) (q (w 0x55226bc2b10d3a 0x2b1c1944155842a 0x124e2be849289bb 0x137e0e583d107f9) (w 0x138e2fb86f70ed1 0x8da274cd850121 0xd3403e44f583fa 0xe4c31d815c80fb))) (q (q (w 0x19e45af82fd085a 0xbf61028653093a 0xa4227bc09b12b1 0x1d145e282cb059a) (w 0x260c55c897c89f3 0x24604881c889f7 0x57c18e827d0715 0x14fc03684f882bf)) (q (w 0x1b606d8035091e 0x254c24b8ea312ad 0x40464a8a8884fb 0x100408d44f99226) (w 0x2afc3f885ff08a2 0x13944028bcb19ea 0x12b46448013088e 0x267c27c86610e06)))) (q (q (q (w 0x241c4748905085e 0x121433e86211226 0x4a6189812889fb 0x36c26a893906ae) (w 0x21c44bd88fd0686 0x1b603682b489ab 0x72411282391cf6 0xd0c3af839b073a)) (q (w 0x210c47741c98202 0x135408081c911f2 0x3a4c47e41c9890a 0x8940408616844b) (w 0x72624281c9033e 0x2044a9819f1259 0x72442c89570b7e 0x26520e4c62109fa))) (q (q (w 0x2adc48282258626 0x1356489810109f2 0x149c1018f2f0579 0x1fc41098451161e) (w 0x139440288070d2e 0x12b46448013088e 0x10bc47488490cfa 0x264482899f120a)) (q (w 0x241c26a86610e06 0x602101c6211226 0x2ac450b8b4506c6 0x149418989951292) (w 0x23f416380db0e8a 0x21c4493897b0d12 0x265404841818c42 0x1d7c1ce8ab70626))))) (q (q (q (q (w 0x7740c081010476 0x23f2048c2030392 0x150a0c0c92713b2 0x123c26682b50ba6) (w 0x2bb404587450a52 0x2efc01a8749058a 0x36c0ee823b19d2 0xb8c1c6408b8cc2)) (q (w 0xd8e1f483b1088a 0x211404085f511da 0x80c0e481810116 0x24404c87030cc2) (w 0x2c3c6be81548117 0x2f241138897140e 0x9f404c893d19d2 0x23c44ab891b058e))) (q (q (w 0x774101808b10b2 0x4a40e2408b8392 0x47c06d814906ae 0x4bc08f833f090a) (w 0x47a048c08b01f6 0x4bc048815713b2 0x1582045c08b01f6 0x8ec2fa40918626)) (q (w 0x240463289028253 0x163c1b5810303ba 0x17d42ba83130122 0x2454424808b0242) (w 0x9dc06a41559226 0x29bc6be8d530992 0x3c3466a8ae513ae 0x6064a48a8117fe)))) (q (q (q (w 0x342a0e2c11107dd 0x111c4958b430a12 0x4a4189849106d6 0x71408885750242) (w 0x22c08881810102 0x1afa094c1550682 0x225c5bb82b50522 0x8145ff8ce9177e)) (q (w 0x4f40868e6c82ab 0x3341c781d309c2 0x314450e886706d2 0x4440cf8a7f1236) (w 0x2f6c60382b50aea 0x33a44968227112e 0x2164045827d0102 0x255c4ac89070682))) (q (q (w 0x2b92094c09b0252 0x27c06a413d8dca 0x33543a286570caa 0xdac0d6413d827a) (w 0x14945738313072a 0x15d408f8149027a 0x55c1638111028e 0x4440da83ef03ba)) (q (w 0x4a4097811f0116 0x19d46a5867e8117 0x243437d8101182a 0x46a088cb9f1226) (w 0xfd404881299a02 0x384429d86d70b82 0xd940918290838b 0xbd40888709038a)))))) (q (q (q (q (q (w 0x17bc3f881931bbe 0x3bf45e28c69056a 0x10442b884691092 0x244c3a2890d0df6) (w 0x132a088c8e9173e 0x1da433f85d504e6 0x8e44ea875f0ed6 0x2e7c4248101182a)) (q (w 0x243448980a50822 0x44608889148247 0x124404884550251 0x48c08881298a4a) (w 0x44603e8571122a 0x26241608a7d0931 0x108470886d70e72 0x3d3422386ef0916))) (q (q (w 0x24345cf804f0b52 0x48c04585710a42 0xc4c53841c58116 0x244c02a85d68393) (w 0x7242e085251092 0x244c0888901038a 0x186202ac9150116 0x201418983691bbe)) (q (w 0x7f464480130632 0x10bc4248621095a 0x9d44748913120a 0x2942178e110dc6) (w 0x275c77e8913120a 0x24344828b9f1896 0x19c1fa86368223 0x111c37789030aca)))) (q (q (q (w 0x4842d48f4d05ba 0xc4c2c7890103ba 0x44409085750bea 0x10bc0918e110dae) (w 0x2e7c4868055120a 0x22c4898849122a 0x123c24f874480ab 0x33a45df8431056a)) (q (w 0x2d1c03688f68223 0x1cfc3a08651013e 0x33a45df8bff0222 0x111c241849080db) (w 0x1b9a091c4e712f6 0x20846c58ad104ee 0x2f9429f842900d6 0x194406d88710e8a))) (q (q (w 0x1a8c09481c58686 0x25d41a185710246 0x193456283208247 0x4a62b8852113ea) (w 0x1b2091c12311f9 0x48c77e806d9406 0x194416380ec8247 0x7740368975124e)) (q (w 0x1b602a808b0246 0x249a076cbff0221 0xb2416389391bba 0x249c628810a8247) (w 0x14a425f83131a26 0x1bec09187450a4a 0x21c41a0812117fe 0x42e4c189750ca2))))) (q (q (q (q (w 0xd040458a0302a9 0x22c02a806d0216 0x25240cb897480db 0x267c67480d48217) (w 0x1cfc32b86551966 0x2ffa091c94302a6 0x194450181110682 0x154036810b0246)) (q (w 0x2f7c1fd40558116 0x152085c15900db 0x10cc62a40558136 0x18415a87ef07ba) (w 0x48e1a089068223 0x1db4094819b116d 0x33a40e785ef0bfa 0x188442c85bf12a6))) (q (q (w 0x33fc7ae415392ae 0x15c40a984910122 0x24b43a282c71236 0x21642df89530102) (w 0x54e4ab86fb0c42 0x46c088852b0121 0x2d6c67f8667015a 0x17bc628891b0ae2)) (q (w 0x1bec0a98743178e 0x1044674892d12a6 0x216431080810b7e 0x48c27b895708d2) (w 0x22c4a88c3d120e 0x1124237415380aa 0x202c1ee8511084a 0x12d20cbc061056a)))) (q (q (q (w 0x2f7c189876107f6 0x66e0b381cf073a 0x199c05681fb032d 0x246c1258b5b19fe) (w 0x17bc1848c510fa2 0x1bec67484110336 0x24b42df8953014a 0x255c4a8893d0102)) (q (w 0x13dc3108859120e 0x22c02a8c3d02a6 0x33a45df849e80ab 0xa42056cbff0e8a) (w 0x3ec06d853f177e 0xb2c3a1814900fa 0x47c1638157059a 0x1f608f814919d2))) (q (q (w 0x10c41758bff07c9 0x62459e85290a4e 0x47c5df86510292 0x47c0a48ce90292) (w 0x14a4148854281b7 0x3bc03e80da82a7 0x1f602a808b025e 0x163206dcbbf0291)) (q (w 0x19e406d82910dca 0xb2c328812f0292 0x36e07782ef059a 0x46c00b83cf19dd) (w 0x1244048845508b2 0x2cf429285710402 0x1f419881dd01b6 0x154077812f023e)))))))) (q (q (q (q (q (q (w 0x1d0c23a407d8116 0x11d2048c651025e 0x2ffc06a40db8ca2 0x2e0c0cbc6e50dc6) (w 0x66e0a480db0a4e 0xbaa0e4c5d50a85 0x72410381530ba6 0x66c4eb81ff07ca)) (q (w 0x62406d85290a4e 0x36e07786510292 0x1494189858f06ed 0x24406d81dd0e8a) (w 0x47c03e8147036a 0x22c0778651025e 0xda41f0405580aa 0x26448680a50bde))) (q (q (w 0x1b940808baf1092 0x26c48a8cb10ec2 0x242c54a89130b96 0x13a44bd407d9226) (w 0x1d0401480ad12da 0x1f404c808b8e86 0x9bc06a409180aa 0x1954620851d047e)) (q (w 0x2bb44138b7701ba 0x2ffc34a82f90d5a 0x356507896d1e1a 0x27e32a809f0299) (w 0x1f4234815501a9 0xfa206ac055141e 0x195c04f40db8e06 0x24406a409f8e7e)))) (q (q (q (w 0x37740e288fc8123 0x22c49c89270d46 0x22e3a182c9058e 0x123c67b85cd0569) (w 0x38742fc8ddf175e 0x29404584a90e8a 0x25d44b6865117fe 0x2b2045c8711306)) (q (w 0x3b2056c7410e86 0x33a40568a0f013e 0x24404d808b013f 0x156a045c05500fa) (w 0x88c05485ef0bf2 0x4440068409058e 0x8dc503851d0cf2 0x301c69482bb009a))) (q (q (w 0x1f243c982b5044e 0x33a415e87d505d6 0x241c5eb813910b2 0x11a404d895912ae) (w 0x1360458055129e 0x154026834100f9 0x1342026c04d0246 0x149c4eb854302ee)) (q (w 0x1b8c3b0873f0a52 0x172c54a842f1592 0x1f6489890b120a 0x27c02a804d0302) (w 0x22e02a804d00fa 0x24647a8ddd1261 0x22c026834100f9 0x1d6c57d407d80aa))))) (q (q (q (q (w 0x1ac0b48baf05f2 0x301c6be804b08e2 0x1f5417582271a52 0x216409c82bd104a) (w 0x255c4838ce917ae 0x9f4351809b12b2 0x1544a7804d127a 0x241c1a0807d120e)) (q (w 0x26411c404d80fa 0x52403ec1950b96 0x27e20f81488117 0xb345df82910a75) (w 0x81435687430596 0x2b632885cb18d2 0xe6c5df803502a5 0x5240ca85cb0ec2))) (q (q (w 0x654056811e806b 0x22e04580ef0292 0x2b66ee88e30359 0x13409780550115) (w 0x6b46ee80fa8117 0x47c0c288e3005e 0x1c0c1b1402f828e 0x6b404f85250cc2)) (q (w 0x51c0da88e3027a 0x4bc0a482c7030a 0x22c08f802f02ae 0xbe02a804d025e) (w 0x2b2429381970069 0x47c01780ef1706 0x22c0a381490b96 0x1540268195025e)))) (q (q (q (w 0xddc08f402f8136 0x77408f80ad006b 0x13402a8185005e 0xbe01781dd0532) (w 0x136290869b0e65 0x1f0c3d78c6b10f5 0x3c4a02ac2bd05d6 0x5c223804b03d2)) (q (w 0x2b74100839f11d2 0x29fc4828569029e 0x4043308703009a 0x22e489802f0dae) (w 0x2e4c04fc2c1002d 0x3ca4027865d0502 0xf634d857d007a 0x23a4025815100a9))) (q (q (w 0x212448985c515ba 0x2b6482817b0c42 0x19dc5d2827308e5 0x130464440d582f6) (w 0x3760bd82730ce2 0x20bc1c48113002d 0x3b61a681d30b02 0x3084216826f08e5)) (q (w 0x3b447480dd0cf6 0x241453f80ad01aa 0x1d7c2da817b007a 0x14c4310808b0eba) (w 0x22e4248913005e 0x1640638ad31cb5 0x404330870307d2 0x243a056c9130dae)))))) (q (q (q (q (w 0xe1c24e815900da 0x2ecc2e8838f0b0a 0xf1c056875d0ebe 0x242c5e1813905c2) (w 0x2124489808b000e 0x12c02a406d922a 0xb741eb8b7280ab 0x53c02a88e901ca)) (q (w 0xf417589050f5e 0x1d6c06385bb0b8e 0x212448985310b6a 0xb72045c6d71202) (w 0x37628a80ad80aa 0x240c15083d711d1 0x3741cc817302ee 0x18840268905029e))) (q (q (w 0x1b5c42489130a62 0x17cc5aa40dd8e06 0x1c485851501cb 0x1b8c045876101ba) (w 0x244c01781010dca 0x1b448089151092 0x2b605685848117 0x9a447480eb0a9d)) (q (w 0x30840f884210e06 0x19ec481890f0426 0x1274053826f0422 0x2b4131827319d6) (w 0x171c01e89050ad2 0x2ecc2da80c70b8a 0x14c4045875d0ebe 0x24544248913005e)))) (q (q (q (w 0x762045c06d1202 0x2c24053c3b91b62 0x1b6438183e91206 0x244c33e86d70202) (w 0x74408640ad9202 0xc745ef83d3002e 0xee448183e90c8a 0x36c460787030a66)) (q (w 0x193c3a08c950ca6 0xbc298862101aa 0x1d742da88490cfa 0x376489875f071e) (w 0x2f7c0ac8ca90799 0x14cc38183b307d2 0x9cc24e8c07121e 0x240c2e78bcf0b0a))) (q (q (w 0x5ec06e80071216 0x1d743af85b5071e 0x2124489867d015a 0x22c0368901122a) (w 0x22e21385da80db 0x2b60bc817b0601 0x22c40782770815 0xf44a48d7d0bb6)) (w 0x13242da85310c42 0x1a940b7408b815a 0x6ec5f309c6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3758301189),(1,25390246369237135664635928),(2,2877975834164675854366),(3,139653010587707),(4,314470319957642904091991719960),(5,1906771832616264273028881444192302),(7,207996898847144977467435155460),(8,905323592807555193),(9,12396644404883387613209),(10,14462679741138857394201),(11,13825851550),(12,1053968765165699183),(13,14647277803308784967684),(14,140200283381913),(15,1040456320841851033),(17,227806659927640986616747671556),(18,1062978720179380399),(19,23576857594774246886965257),(20,12080054277),(21,571996005817735583082056441886),(23,1736884),(24,4095654622004349616158),(25,8707921675162345595042),(26,98966248030265),(27,8523368646787923861656),(28,262472910405691960556521971742),(29,1040456320841851031),(30,1040455223746404553),(31,1148537216286769206),(32,7859218306689658093730),(33,873798943896756375),(34,2089050),(35,130306625151181),(38,1071986469190246601),(39,1245321),(40,572023677357875253),(41,120959836307546),(42,172879394835696754087543317188025056960516),(43,995408229402927166),(44,8781713157805590405275),(45,8154307658476785270941),(47,7158192487895150117023),(48,1842014031989407748),(49,15704367161),(50,128658363621468),(51,1071986469458370723),(52,68725584134173),(53,1787965339506991108),(54,9371986419922541936692),(55,121510263365723),(58,13691617436),(59,936845490120532077),(60,8634112153373794730026),(61,1040444776171102361),(62,8523404678879652020309),(63,314465787518850528159203737646),(64,8389091381),(66,222656339492894),(67,846777897162416149),(68,1400997),(69,38386022447850204913731941232487464964),(70,959373385405841557),(71,960674417293122320165440536628),(72,1008906928287858712),(76,15772475593),(77,255),(78,1013428677710028960),(79,13825876126),(80,8117540287063193460898),(81,9371981919625543467102),(82,8523669551),(83,38387305941907704065220658),(84,69825901371471),(85,69521056876091379293552790),(86,418865555228098589),(87,23576857594774246886965252),(89,102266796179507),(90,123709353795737),(91,4685738737890257813528),(92,999907981947846809),(94,110621361551683333334089763),(95,64079857656643871336235159),(96,7969952816527339593890),(97,6936818044911876325530),(98,4746564224816147030676105101246615),(99,1008905278819360820),(100,13825990843),(101,1040432681274597535),(105,9371954896378042433595),(106,267424670710416444194231394308),(109,1062978720179380314),(110,172881887645325850433378790893359022325778),(111,10182836931263069331474),(112,69825901027375),(113,122059079737503),(114,572025878663094301),(115,581898316321025566623774482522),(116,15638249672),(119,15436021862),(120,13020618931),(125,10201530392),(126,116558635663509),(127,4685950429615216091221),(128,15704498285),(132,572010485097390135),(133,129205166891098),(134,103366643802272),(135,873798943896707223),(137,68010047175525681025196168),(140,68726657867821),(141,106664910143639),(143,12080578612),(146,130300517294165),(148,129207717560521),(149,123709353722004),(150,8301994212053134778540),(151,14228062292),(153,846779546028294298),(154,1008925627771322520),(155,972878685253345428),(156,8389402701),(157,1947321794729522978918554390405124),(159,116561655193636),(160,101553347930357050391134228),(163,13422755912),(164,1015928),(165,959370087005331609),(167,127008694247631),(168,544975691180253209),(171,12214796342),(173,188182603630472384435493945348),(174,10182981076687983411221),(175,8301890619914782498906),(176,873801142919979098),(177,8781690632658748956855),(178,104465887043737),(180,13503588677389030006815),(181,314467903397424398024279801910),(182,85232590976020240381853719),(183,1906771832616264286537480967405586),(184,69826169856058),(186,17114603733),(190,8781708648707129827491),(191,15704457322),(194,17046683768),(195,50033483948105),(196,983045),(197,5503410211),(198,8523595823),(199,103366375415972),(200,12483723384),(202,15033368672),(204,4686035998008270356504),(206,698225990808482368784529850389),(207,129208119943351),(208,314474552858389679604389625860),(210,7969822189595405647962),(211,572023676820955183),(212,1058467972988379226),(213,837768495127003228),(214,12483231802),(215,8781713152305414930606),(216,8634116674571647811620),(217,15704457325),(218,116561655300165),(220,572025878663094296),(222,954875284410433701),(224,8302039257396532437167),(225,172880557788473845234996022732917355782148),(227,1058469622255837274),(231,68725584076829),(234,918838790139035802),(235,8671005667364703756450),(237,1342130966160039973),(238,12215287865),(239,9371999958216127406176),(240,1013430876733251744),(241,76775054542658520934039611),(242,127008694149295),(243,69521056876091379293651096),(246,8670816494189718904986),(249,1144040757645918246),(250,71335183686967438519009370),(252,2515288684753101992690611342573572),(253,56628405944355),(256,123709555138719),(261,11544076450),(262,122059347935322),(263,999920077112557658),(268,122060556288090),(273,10847144912193109418018),(274,127008694149210),(277,102266795671609),(278,100067236438178),(279,126455515504802),(280,8633923006042702536882),(281,569520729095499730035412328607),(282,7969565449225964552247),(284,15704498268),(286,328793012589346841),(288,102816485294239),(291,2576101250941131395784070798860322),(294,129208120107174),(295,113261980065942),(296,918838790138970266),(300,8781713157804248031390),(304,68726724927533),(306,50583239802885),(307,120960574922953),(308,130857387450534),(309,999917878022414515),(310,68010047283614822002065567),(316,237712598388891330330898038788),(317,842272647731691668),(319,1071985919098699949),(321,1071986469458534595),(323,828761849185190036),(324,8301994200506920353950),(326,179227308130339),(327,7969952814327376601240),(328,3136257265096450080786),(329,65965109741414274247610344732266708996),(330,123706736361625),(331,38386936952983034278559774),(332,2089143),(334,1035928531757187225),(335,824258247879614554),(336,544975689233932308),(337,900803496679489556),(338,1035941176275222681),(339,76775349875234927596445897),(340,314474551788383930695167729668),(341,12215214247),(342,1008922873085780041),(343,8781713152307696935120),(344,100617462079641),(345,129756332155047),(346,1747438439814627332),(347,38388006895674952721588228),(348,129206375243866),(349,167129056133164),(350,1769956437951479812),(351,102816686727334),(362,117571651902212187045191684),(366,571989592027619352),(367,100063880618041),(369,129206240960602),(370,1058448729051619482),(371,113813212455002),(372,13020651699),(373,1783467236833591300),(377,14966972506),(378,1468230109948977187),(379,810733705035440277),(381,8707921672413231055009),(382,17780128371550068134953155033324257284),(383,12396648917279309365280),(385,129206509461594),(386,123709890928730),(387,123709890863194),(388,1823999633479925764),(389,123709890469978),(390,1805985234970443780),(393,15101321306),(394,123710025097306),(395,66498779274516321725202468),(398,1013430874988077146),(399,220457316237342),(400,15101321390),(401,123709085376693),(402,14966579290),(403,121510330343514),(404,8523323608043005337778),(406,121510330736730),(409,113813078171738),(410,100617462005913),(411,122060555894874),(414,8781708638260426989659),(420,995412079572910171),(421,9371954918370355429467),(423,1008927826257346651),(424,224855362748446),(426,1040456320841851028),(427,109957270380564),(428,1013431976244887642),(429,8560329682882506670243),(432,58830784946249),(435,17114652897),(436,213860246470686),(438,217708537167902),(439,837769594302906450),(441,215509513912350),(442,240186060320607384854585352213),(443,83570937241653),(444,3680028592285670980589248279334514784429506594),(445,4685738737890257813523),(446,14966702170),(447,1751970081216643102),(448,819724959223734375),(449,38388006895682651181973508),(452,1013430876330262618),(453,123709890592858),(463,8523413688832585293982),(469,103366375415956),(471,12147990681),(474,8191345267310241005658),(477,69825901060143),(479,1517749360589422596),(481,127007888842847),(482,8302034751048125874332),(490,1062978720179544154),(491,71335294367432987603591321),(492,6107603021),(493,91812979449904),(494,1751936541212688388),(495,1013431975909335200),(497,69822746894383),(498,1787965338231652356),(499,1769950939722170372),(501,38387822455266260629774389),(503,123708481396889),(506,1071986469458436186),(516,4631060530),(519,128108608413877),(520,8389451853),(521,6693509638619974900721425469423658),(522,8670983146068032004186),(523,1013413282600845465),(524,71032767570946825313992876),(525,8633977015148269445156),(526,1035944469776203812),(529,1058467972988395610),(533,455617249380853176377723265044),(536,68726054101069),(537,11953868503918762827842),(539,954873080219140178),(540,900785903420399701),(541,3468402267055121195059),(542,123709958095001),(543,112163609419970),(544,123709353992345),(545,38388006895683750760710148),(549,8302025743848871362650),(551,1468216364308684866),(553,8707921660866949849258),(555,873801144329355414),(557,8117526769114331381850),(559,8707921669663378333786),(563,1035941177416278210),(568,21104029974469334850386011432547450884),(569,237712598388891330329757057028),(571,12396644404883387613192),(572,1058450378654703779),(573,463910898357526553),(574,237707459826896594462341922820),(575,314460346836157933512206548996),(576,123707407655065),(579,1987886615750325720662679362961412),(580,314470321617782305734646792196),(582,1040448624059105429),(583,1751946989861617668),(584,123709555261530),(585,70125999531862744760877192),(587,128657088340052),(589,405634195730033641538934247168167706394659),(590,876589),(593,1040456322788032693),(595,255045269911689228128090292228),(597,572015433302630485),(599,8523413694329942098072),(600,1058466871261904986),(601,990910679572381803),(603,4685738737890257780760),(604,544975690307780633),(605,120960776314949),(607,1769961388371099652),(616,342309858047131666),(617,274750365541539848),(619,1035928531757211801),(622,1040444775969775794),(623,1013411083510481055),(625,69826169806927),(627,1144042963648610374),(629,1787979085415464964),(630,1144014369366941753),(631,69825901223974),(633,69825498669141),(634,30789547114531),(637,139653681233973),(645,314468810276265557482871078942),(648,1513262256791076940),(649,70126220865768382243831944),(650,32946032764349315459284996),(653,1751970081485447198),(654,213861655527428),(657,1765453939111059511),(663,14757800629119163580434),(665,4685950432361981526046),(667,69825095778335),(674,123160135106733),(684,3542202753600092225566),(685,16118796188536466591608848874272399364),(697,101855616247213211211022340),(703,351307712057147422),(706,22971841336692315527544836),(708,129208119910581),(714,14647156197320001077252),(717,38386973855480580177051694),(721,98964368883810),(723,117111478722713),(724,819754095140716596),(732,37480722275684917994291204),(734,436900847008587801),(735,4612167956369712259076),(759,314474552710730131132458958852),(762,562999986904825860),(781,7527113854721564467354),(786,119311306817632),(789,1058470170266607778),(790,815249947368587327),(793,127008827957397),(794,1044962122311065758),(802,1071985919098577069),(814,16040911006),(822,8117540287063461896354),(823,1035934579272638626),(825,127008761356489),(832,463904850171019289),(834,918837140133249183),(835,104466155479210),(836,15704490083),(838,242663753566461070070711025668),(841,1044962122311131319),(842,66524010659860),(852,1071985919501541581),(855,97926607328967565196673060),(856,914291204744372322),(859,104465887043750),(865,1062978718501462174),(866,155586130198558),(888,1040445327000658083),(893,69825901379663),(900,16040943774),(909,22971841336692315527487492),(912,38388006922677856573292548),(914,1144030867007455301),(937,1013412181545541783),(958,571989592027619366),(970,68726054035529),(980,855785096552530073),(983,3252501),(985,104465887019161),(992,58829375496247),(1006,1053965472334954589),(1012,8523292081196144902306),(1013,1013428677709832349),(1014,3252549),(1018,3252551),(1024,11544092837),(1030,8264979114616651776094),(1034,127558852821199),(1039,130857723297965),(1047,101167352111264),(1056,463924641447403556),(1057,59380809244745),(1065,68725584339012),(1075,544968543952085028),(1087,7248601133),(1089,1071985916682657955),(1099,8389238837),(1101,15503630499),(1107,959367338091905177),(1117,100065961246871),(1119,126457461932231),(1123,1062978718233223331),(1131,569483248557709473859642834972),(1133,13020602547),(1135,1071985916481134748),(1226,127008694321353),(1227,69826370822199),(1230,8486511134105437519910),(1231,68725181620297),(1240,8389410861),(1241,846777347407741088),(1242,15772475570),(1243,463904850238169138),(1249,1017924579749290053),(1250,8302007711304393064584),(1252,68726859587658),(1253,129208120066218),(1258,7248601124),(1259,53881774612516),(1261,128658296373316),(1270,5570592804),(1271,127007888842902),(1273,1013430876934611104),(1274,123709958095049),(1278,6912770084),(1279,843781),(1281,1884165),(1283,544964694386090003),(1286,16040058942),(1290,104465887043734),(1292,69825498669118),(1294,252231819259576340),(1296,128654940930116),(1297,127008492822678),(1299,14227824645),(1300,8302025742198462685332),(1304,9371900854832250650687),(1309,8523472958),(1318,113261980065945),(1322,129208119943349),(1324,6912786470),(1325,7382818886),(1329,1035941177416278213),(1332,8634085149369223168093),(1333,123709823844559),(1336,123709957939353),(1343,1638537),(1344,109959484973125),(1345,6752323574330410852500),(1348,59380205264969),(1351,8389484636),(1354,68726725288021),(1368,7181344845),(1371,68726725238869),(1372,8389484597),(1373,139653681234029),(1375,1071983718196240547),(1376,1013431976714739865),(1378,1058469622456901793),(1379,13825990839),(1380,50583239802953),(1382,1035952722691031239),(1385,12684599388),(1387,846779546229661850),(1390,123707340300424),(1394,7248314421),(1396,60480052543543),(1400,8389484580),(1405,7248601141),(1408,117111277412505),(1409,855787295844262058),(1412,102266796671027),(1420,8265096208206829166646),(1423,8389484612),(1430,69825297080375),(1431,69826169856094),(1432,15168102581),(1436,15906611389),(1437,68726725189715),(1444,123708951306390),(1445,8523395668385687912600),(1446,572023680042229815),(1447,68726658179157),(1449,1144037464882528349),(1451,127008492921033),(1458,1008922876978110518),(1459,15705358435),(1472,50583642480708),(1475,100617260621977),(1479,11953976594708134690852),(1480,7382818854),(1481,1071984269764141232),(1483,122060287893699),(1486,1144030862041161821),(1487,126455917600820),(1488,14497136735),(1490,6577430605),(1491,69826371133531),(1492,837759151493054619),(1495,69825498677279),(1497,68726725288027),(1501,4685896383120481574938),(1507,562980743304069149),(1510,69825498406943),(1511,69825498374175),(1512,499930348655099951),(1513,112162736890010),(1515,68725986730013),(1517,562980743303954461),(1518,8670825501939333480621),(1519,15906726044),(1529,15772180658),(1531,15772065955),(1533,1144040761404145734),(1534,7248633924),(1537,15168192693),(1538,1144042956669296708),(1539,69822746845220),(1540,8302007721203018006664),(1542,7379535349597751361594),(1543,571987942693027887),(1546,8634112153374935605300),(1547,1071985919098699932),(1548,1040440927611838622),(1552,544975690307764249),(1555,100065759666233),(1557,1058463023441027221),(1564,127008694198474),(1568,53332018872397),(1571,8486358059002946240662),(1574,66524413337645),(1576,572023676820955167),(1580,102816619602077),(1582,7181320242),(1584,9371999958213174616116),(1586,571989592027619350),(1588,8389451821),(1590,69826169856055),(1596,58829979541554),(1597,17114652859),(1598,122060086370457),(1599,130857723101357),(1604,43985364615193),(1606,69825901322319),(1607,53332421550153),(1624,69825498677327),(1625,46734747705364),(1629,9371846778645333581906),(1632,1013422079096586421),(1635,127007083389081),(1636,1035896089720987684),(1641,66524480495669),(1648,129757943038125),(1650,878301993499820183),(1651,1062977070912250014),(1652,8389042221),(1653,8389091373),(1655,855785096552505507),(1656,123709890928817),(1661,40136872591385),(1664,15772082339),(1668,68727597391925),(1670,13624737989),(1673,122059281064089),(1674,1369125076133527560),(1679,68725986779165),(1680,1013410530600124440),(1683,884741),(1684,1369125075999293448),(1686,69826370789423),(1691,1013420429359358105),(1706,486421748863377444),(1707,905332938790838430),(1710,123709890928812),(1711,15906717853),(1713,8302025742198999892116),(1714,123709823819924),(1726,4899495972),(1733,7248560181),(1735,68726724976693),(1746,465521978620982868001753358418),(1747,117111142907997),(1748,1013431976714739913),(1752,571987942693027871),(1759,68725584338964),(1761,68725584339004),(1764,8523395661787611512982),(1765,53881774465043),(1769,855784546460942375),(1774,12550856857),(1780,9371999958213577850938),(1782,306275564543836180),(1783,69826169856062),(1784,990910679572979865),(1789,124808261599429),(1794,16040583295),(1797,68726658179163),(1798,828761849184886891),(1800,7248601156),(1805,127007486189734),(1809,13691756731),(1810,1067482319404376277),(1815,13691756725),(1820,102816619372694),(1821,71939794188730202393526444),(1822,6936804533563573944468),(1826,544975688764145684),(1828,1040440927007817886),(1832,127006949236919),(1836,1040456322788171959),(1837,103366643867802),(1838,100617260679327),(1845,117111143178393),(1847,120960574726297),(1853,10201006085),(1855,1053965472335110204),(1858,113261980008599),(1862,100617461973140),(1872,1144037463138140284),(1874,959370086871089305),(1881,112162468438180),(1897,8265096218102433816648),(1900,102265185853589),(1906,1053968765165731951),(1908,102266661453861),(1909,8191327246863545155742),(1914,1053968768856744060),(1918,98966248038457),(1919,1144037463138140286),(1921,544992183921860658),(1926,12080611365),(1928,1053942376751988790),(1929,129757875929263),(1932,837769594772881471),(1938,1143997876692131849),(1943,46734747664413),(1948,1008922877246545978),(1953,7010587004609114611861),(1958,6715425551243256021044),(1962,8670983147167812116655),(1963,117110539198617),(1968,68725181472797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456874 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84c00b804308ad 0x2f4c11b84a1094a 0x16401282710d9a 0x25ec2dc866100ce) (w 0xb340c686ef01ba 0x17cc5d38a190e86 0x1c4b6893903f2 0x1b5c26480ad0116)) (q (w 0x124a021cf0d0052 0x1d12045c69b0a42 0x12c03581f905fa 0x12404589491afa) (w 0x1f6433c8d290842 0x16e418482eb0ca6 0x322469040498a62 0x1c0c026894914fe))) (q (q (w 0x1b6c26384c312f6 0x33846ae408b8dae 0x2b634d803d0a42 0x35c47e85811389) (w 0xa8469040d7819a 0x35e06b830102e6 0x1241388c211a41 0x2b44a48a7f01ae)) (q (w 0x166a045c6d70116 0x17cc06bca19031a 0x10c045800712da 0x10e01483111e1a) (w 0xc32b8c210d5d 0xaec11b8223001a 0x1fb4006c205180e 0xc2417587cb0fb2)))) (q (q (q (w 0x10c0e786e50dc6 0x19f401785310052 0xf5a021c31100da 0x322478c88fd029e) (w 0x131c261897b0a66 0x2b402489490db6 0x31440d386d70cfa 0x2874433817704ee)) (q (w 0x27b42854049924e 0x17cc36d84c70992 0x124003896d03f2 0x3c3449382c718a2) (w 0x142a024c0290cfa 0x1d6c1b984eb0bf6 0x8dc4338c51042a 0xaf436c8205001a))) (q (q (w 0xaec17587ed0f96 0x73c37183090fb2 0x1241f1808b8dca 0xbc29880430052) (w 0xf92014c06d0cfa 0x6742cf87bd0162 0x37b439f86570caa 0x131c26484bd0cf2)) (q (w 0xa6c124404380ba 0x2c402883710ed6 0x1f443ef83dd0742 0x5dc4388309056a) (w 0x3574312854e8093 0x369c285405d8c42 0x17cc0cf892718a2 0xe4449c805d12da))))) (q (q (q (q (w 0x17633e802f04c6 0x37621680991291 0x374066805d0091 0x195421086951aaa) (w 0x1d0434486530cae 0x3c342d1867b0e7e 0x2eea024c02900da 0x28741b980b10bf6)) (q (w 0x301c39f851d18a2 0xaf41028d8b001a 0xc243ec87cb056a 0x171467482eb0fda) (w 0x1763ae85c71a4e 0x172058cf550641 0xa4024867d0a62 0x672014c06d005e))) (q (q (w 0x1a5417c84eb0eb6 0x35f4025806b0006 0x1efc1758d09040a 0x225c67481cf061a) (w 0xc04c894a8007 0x1f6410285311a52 0x33a443a81cf0612 0x1b5c3668495112e)) (q (w 0x2ae44be86610e06 0x33451440039306 0x25bc025869511fe 0x34a43a085b50842) (w 0x1d7433d8bb3171e 0x1f643f680031b16 0x33a444b830905d6 0x260c43a8205039e)))) (q (q (q (w 0x1b401785310052 0xa62da85508007 0x15ac4f782390c66 0xdca024c0990ce6) (w 0x25ba06ecc511962 0x12c26940eb9766 0x10fc17b854e81db 0x191c231851f03a2)) (q (w 0x15742b086431582 0xc1401e83130ad2 0x7d2088c02f0006 0x2d5c4f786330052) (w 0xa634d856b054e 0x12c61082711a51 0x249c3eb8ddd11fa 0x48e43882c700d6))) (q (q (w 0x7e401489491afa 0x1b5c06d897b0db6 0xa649c896d10e2 0x3345ef83270aa9) (w 0x1a24210869501b6 0xa42d18ae50e82 0xc0368f0d1272 0x372014c007005e)) (q (w 0xf8c48b82bd0eb6 0xb140788bdb05f2 0x24c477488510e92 0x198438180db07ea) (w 0x1b5c08086e50dc6 0x10843a0831681bb 0x16d4102867b0cee 0xa401780dd0eba)))))) (q (q (q (q (q (w 0x444003800300da 0x1b5c06d81008053 0xc9c0e680e681bb 0x36c3748bdf1c46) (w 0x1fb406e8b8e81b7 0x33a45eb889705d6 0xbc2988eff040a 0x21d44c1800300da)) (q (w 0x11a4014811112de 0x34a406d8f2481cf 0x81444b83090fb2 0x260c674887509f6) (w 0x252c0408bd71276 0x260c088896f01ce 0x1b401780030052 0xee411a876c8007))) (q (q (w 0x1b61c98cd28053 0x9b2001c09b0005 0xa1439d865d0396 0xf40568d5d0516) (w 0xf62be869b0a42 0x21c4091804303f1 0x14400240439272 0x1da43b58ae90346)) (q (w 0x260c37d80a51dca 0x16e2002c9750ca2 0x146438806d189a 0x19c144828f05c9) (w 0x15a46ee82010e12 0x21c40fc82c7124e 0x14449c84210dae 0x3c344fe84c70d46)))) (q (q (q (w 0x168c002891312ea 0x25d43288913005e 0x48c00740058006 0x27f443884e70806) (w 0x25ec4ba8afb0db6 0x1484157812880a3 0x2b60948e2500db 0x1b417d86850e11)) (q (w 0x35742f386eb0586 0xd7c12340e78252 0x21fc3af89c90ed6 0x1e410d82171c22) (w 0x243c60a8b910ed2 0x4040018915121a 0x4045b38d8a80f3 0x1e6002800300f2))) (q (q (w 0x59c5ef881f00e9 0x1aa456e88e900aa 0x2b40748a7f120a 0x212431080030a62) (w 0xbc2b482010e12 0x1e45a6890101e3 0xc4868c690822 0x5a088c005122a)) (q (w 0x36a40f08315158a 0x1572091c305063a 0x1bbc3548e230162 0x3a42d48f4d088e) (w 0x24345cf80e701e2 0x3c601785690006 0x240a09ec3050895 0x1044634811101e2))))) (q (q (q (q (w 0x140018915121a 0x22c02e40f180f2 0x8140738c07027a 0x280c04085311266) (w 0x146404f405d8ad2 0x22e38487330e6a 0x17bc32381cf0609 0x33a40c981cb0c16)) (q (w 0xbc4346409f8ad2 0x1d7c0b3847303fe 0x1b5c5ef875d13aa 0x1c2405680e90116) (w 0x194437d8411013e 0x280c310853100ba 0x3c4001802f19d2 0x22a02ec00500f2))) (q (q (w 0x48c18e809f81d2 0x8045fd40ad860a 0x3a44a5808b08d6 0x1f542b480e71a52) (w 0x280c05681cf057a 0x225c040893b19d2 0x81457d86d713fa 0xc017805d12ee)) (q (w 0x160788079000a 0x191a02ec5690921 0x17a40e883a70162 0x14da03cc56917be) (w 0x1bec20885ef08fe 0x1a2056cceb0ca2 0xba034c0ad0732 0x3a002c00502ea)))) (q (q (q (w 0x28640b784050086 0x7e416687430be6 0x117a007c871098e 0x3c0858bd3065a) (w 0x7e4163892700a2 0x3a844fe86d7098e 0x14c478685a3000e 0x25b44898871005e)) (q (w 0x1405286510df6 0x3e4c1800312ea 0x1d1428e80cf08e1 0x301c50e8169058e) (w 0xad41028ab9001a 0xaf441287d50f8e 0x33a45eb82eb0fda 0x24344b388650272))) (q (q (w 0xbc2988003000a 0x9c3ad8cb08087 0x362c4338c0702d2 0x81455c800d1a52) (w 0x20943ea87c70e7e 0x2f5c17587ed057a 0x259c432813919d2 0x14c40018005121a)) (q (w 0xc4bb8043005e 0x42c172400d801e 0x24042da80c70962 0x1c842c28bcf0ec2) (w 0x240c63084111216 0x1c842fc8bcd0ed2 0x242c48a86511362 0x10e181820c804f))))))) (q (q (q (q (q (q (w 0xe1c56b80c906fa 0xe3c6d280518216 0x174448182390ec2 0x1d1416280271a3e) (w 0xc5018651001e 0x144858915001a 0x103405d852e818f 0x1d0c2d4821d0636)) (q (w 0x24046d8831f1202 0xe3c072810b1cb6 0x174448182390ec2 0x31c3a180271a3e) (w 0x245448586fb014a 0xc501802f0a62 0x3c0068651000a 0x46c1ed832e804f))) (q (q (w 0x1c2420082bb1106 0xc240c9806b0fb2 0x294208872105d6 0x20449883c7058a) (w 0x12c2063c2c7123e 0x1d8408585b505ca 0x247c063839d039e 0x24c432889b1058e)) (q (w 0x101c1ee40c78102 0x8140fd89fd140e 0x247c1258091019f 0xc2415a8c510fa2) (w 0x31c5e387450e42 0x26c429885bf12d2 0x29420880810ca2 0x35f42ad88ec8123)))) (q (q (q (w 0xb1458482050f66 0x5aa063c2eb00d6 0x4046c540f18b76 0xcb4374845e8223) (w 0x44408581d50247 0x1db41d98a03018e 0x1d1407882c5005e 0x2f5c39085f9179e)) (q (w 0x104437d80a50122 0x280c32889b10102 0x31e01780050006 0x1d0c34a80cf02b9) (w 0x2cbc12580c7019f 0xad42fc87af0fa2 0x2f5c39082eb0612 0x14c420880a50122))) (q (q (w 0xc5018005005e 0x24604086511362 0x220c0f9811b1ba5 0x64c04187090e02) (w 0x220c08d40838d46 0x296c10986ef065e 0x20c1b9844d14b2 0x13ec10288410802)) (q (w 0xc2415e806b1056 0xb14501865105d6 0x1ae1638929078e 0x14c4351824b019d) (w 0x20e32887450f5e 0x10cc0ff836106f1 0x301433b8bb3080e 0x14c40418abb12fa))))) (q (q (q (q (w 0xbac3f682b50102 0x18440183090fa2 0x1d144d88bd70272 0x81442040838ca2) (w 0x8840f940c78ca2 0x31c04140cf97a2 0x19444d88a0300d6 0x4e45eb80811276)) (q (w 0x34013809112de 0x14001802f001e 0x7fc24d40038136 0xbac18484eb0fa2) (w 0x14a002c2c70ca2 0xba403a82e3064e 0x388c128838704aa 0x27a006c1230216))) (q (q (w 0x39c03c85690402 0x3241798042801f 0x5a006c00d0216 0x397408d87090506) (w 0xe1412d822f065e 0x55c1e382e108f2 0x19f43b0838f07d6 0x1b5c0ca85bb030a)) (q (w 0x6440068bb30292 0x9e0ca811f0292 0x2cbc2f886b10431 0x2ecc3288a8f0b6a) (w 0x9c0d9817f0032 0x6140ca81490cfa 0x9e00181908033 0x9a472480c900bd)))) (q (q (q (w 0x396c0618697049a 0x16456980438cc2 0x198436b8067004a 0x6540a485bb0e06) (w 0x524013800d1766 0xbc00c80ef032a 0x2ae40a440198006 0x640bf8003023e)) (q (w 0x34b41b440198006 0x26c00c40278a36 0xcdc3a985608033 0xc14189800d0c8e) (w 0x143a2405f8ad2 0x55c16380e1000b 0x171c04081ad001e 0x1b8c37286a30312))) (q (q (w 0x1ae07786510292 0x12041c1ab0291 0x1607082c70ca2 0x1a8c0a48189039e) (w 0x3c0ab835d01de 0x1b9408f806b0106 0xc0a4805f0dc6 0x191a035c02f0032)) (q (w 0x6bc0218d5d07e2 0xcf402c86450642 0x2040d68025804a 0x1ac0a786610e06) (w 0x47c0a486d700be 0xbc00c85690006 0x2066c7814880d7 0x6242e285c70009)))))) (q (q (q (q (q (w 0x55c3ae86a30292 0x52413080ef001e 0x92002c081035a 0x140a786610e06) (w 0x17c04081ad00f2 0x642b48003023e 0xc0c2806b005e 0x142df817e800b)) (q (w 0x5240c4802f0a62 0xc00c8621023e 0x161e38b028007 0x1d2001c09b0005) (w 0x35a007c327065a 0x110a00cc5f30b76 0x32c400080310342 0x6e43b4818d175e))) (q (q (w 0x46a000c5bb0be6 0xb8c2b3811d0d86 0xc4c0e38219117e 0x148430583de804b) (w 0x434190405f8396 0x1a12035ca7103a6 0x15a404e864719e2 0x253a040c60b0396)) (q (w 0xd0448140838b76 0x140415281dd01a6 0x45c63e8ddd1602 0x1c82048c00303ba) (w 0x3bf204ecd1f179a 0x246001802f0122 0x45c6ee80d30359 0x311a061cc7d06fa)))) (q (q (q (w 0x30c1a58093036e 0x45c63e8b010a02 0x77401783770662 0x246048811f0006) (w 0x77419884811df9 0xd2049c0030122 0xc0ee83310902 0x772048c0910126)) (q (w 0x24604880030532 0xccc06e89c31441 0x118401781b901b6 0x38e4114810f0cc6) (w 0x240c48a807b057e 0xd1477e8331000e 0x7741a0890b1226 0x1ee04d80030122))) (q (q (w 0x3ec0038ddd0359 0xc0ee811f067e 0x105a003c09b00f6 0xb0c63f864d1672) (w 0x197400b80750a32 0x29fc0a2811301ea 0x20bc01e85810882 0x1c19881d3005e)) (q (w 0x1e00181dd0122 0xc0038efd0069 0x1e00c89308007 0x6618e81c7002d) (w 0x2ecc3ae85c1129d 0xd61de8536805f 0x10e021825b0265 0xa03dc3a517b9))))) (q (q (q (q (w 0x2b44b7409185da 0x16ec2e3896710c2 0x26c404e40938ec2 0x38344b8897d12d2) (w 0x24ea061cb670006 0x2347464007800e 0x24d4046cd0117e6 0xb64499893b02e2)) (q (w 0xb6404640c78006 0xd1c061808d8006 0x30e0018a0305b2 0x35e00184d7114d) (w 0xe0a063c0c3018d 0xecc0f140db8b76 0xb645c8876b0426 0x23477240dd8006))) (q (q (w 0x24e44c1897501ba 0x303c46b40c7818e 0x3d6196826681e3 0x1a44b385f30145) (w 0x13ac41580bc821f 0x33c3a282eb0612 0x194416781391c16 0x43c4bb892912de)) (q (w 0x280c04983970732 0x5b40ed86788127 0x70c3e887bf0812 0x3194042831f0012) (w 0x28ec6f78bcd0efa 0xb3c0708a190ed6 0x25b44938f190ca2 0x21c44ba89391306)))) (q (q (q (w 0x23b415082fe8013 0x5cc0bb88db1d4a 0x2f7c3b083f5071e 0x1bbc0b385d1100a) (w 0x2a45c885ef06d2 0x8746348139179e 0x24ec4988de901c2 0xc5018933122e)) (q (w 0x2745a6891e8223 0x17dc057411399d6 0x347c5e682cf181e 0x259c49080a30272) (w 0x2be5018ceb0226 0x26dc15e84f10a45 0x4e468f8c6915d2 0x25bc5fd8651059e))) (q (q (w 0x44405789771252 0x3942f740af9406 0x24c46468c69179e 0x24c49989171276) (w 0x31c0048a03015e 0x80476c83368127 0x4044ed40af8626 0xc140578550818f)) (q (w 0x1b407440af8ad2 0x1b65ef87090116 0x1fac4998171126a 0x1a2072c0030ad2) (w 0x1b44b841119406 0xd1c07281111c1a 0x15a410082d90fd6 0x2be0018093015e)))))))) (q (q (q (q (q (q (q (w 0xd1c706806d12f9 0x15a410082d90fd6 0x1b604980af0006 0x82412986690465) (w 0x4b4050826b1db2 0x6a468682e3066e 0x153421080c706b2 0x15a418283130aa2)) (q (w 0x8f449540af8006 0x64c02f88ed0afe 0x294646821d18d2 0x24cc0728917016a) (w 0xf9a063c003015e 0x854082837318f2 0x31942fd8c0f0062 0xb7416789970efa))) (q (q (w 0xd403489210146 0x280c04980af018e 0x13d41f2403180da 0x103405d857f06da) (w 0x2ba43a283b709e2 0x31a44db80cf0636 0x2fec1678651043a 0xc44bb89291276)) (q (w 0xc82018ca0300da 0x1cc02383c50566 0x15a43f586b71982 0x11e0018323068e) (w 0xf142f382091d65 0xf3c3038a6b1dd6 0x1fac1008047158e 0x3c0a023c0030ad2)))) (q (q (q (w 0x11c4938f19059e 0xc44ba89391306 0x2ebc1b440318126 0x2a540548761011e) (w 0x24b44988f39014a 0x78a036c0911266 0x1b3c18181eb158e 0xfd433786690d9a)) (q (w 0x23e001834705b2 0x2cec0b38429090d 0x23c36b8bdf1c22 0x1a437781df129e) (w 0x104432880dd013a 0x2834047409399d6 0x12ac36b810108fe 0x347c6588139169e))) (q (q (w 0x259c4a88a950b96 0xc40368ceb0126 0xdd406f40939406 0x1d1429e853b05ae) (w 0xc3425387b10316 0x31a432884311a3e 0x25644b7893b16a6 0x280c018809312ee)) (q (w 0x310415e40938122 0x2f7c25f887f02ce 0x3b9404782f50dae 0x194443880dd0dde) (w 0xdb43fa837309e6 0x255c1dd80a9179a 0x24e44ba898312da 0x92049c0310126))))) (q (q (q (q (w 0x1b5c0808025882a 0xb52057c003068e 0x9e421482b51676 0x1d743af8e110732) (w 0x3022063c6511362 0x24ac21085711aae 0x4740fb89d713fa 0x120405581e7009e)) (q (w 0xc3288347125a 0x2bc20a81288157 0x2be0018101068e 0x15c41008d570921) (w 0x2bc06340dd8006 0xc420880ab00d2 0x2ae50180930c42 0x10c43ae85c1018d))) (q (q (w 0x137c03b40df8ca2 0x3960018323068e 0x62c3a282d70045 0x120429285c111fe) (w 0x256449d80df015e 0x194450189b10156 0xd1c04986210062 0x34401140ab8006)) (q (w 0x14942e08dbf0316 0x267c2ea847c81a3 0x250c3ae804b085e 0x23dc06880dd015e) (w 0x21941a386210902 0x24cc4a88ceb0006 0x2ae01880930156 0x7f426185730a21)))) (q (q (q (w 0x33245448c8908f6 0x21c431089491502 0x23f44ba86510df6 0x3cbc13a82bc820b) (w 0x302421086791c22 0xd41ec8373009e 0x17c06e8d570a4a 0x21c424081050ae2)) (q (w 0x25d432886fb0776 0x24c4c18003068e 0x2ac01889571272 0x3741a380248127) (w 0x36c42ac40258006 0x247c40682cf0157 0x1bec036810f013a 0x19444ff80a51362))) (q (q (w 0x3c2036c0930062 0x2f3c09c8cb1059e 0x254467585cb1a3e 0x1b449989671242) (w 0x123a036c0930062 0x33c3a2882d017a 0xb3c4d88061056a 0x19445a78d1f0272)) (q (w 0x25bc43a893b1252 0xc4036897712b2 0xfcc20a40618126 0x17c094864b00ee) (w 0xc4c08085710a42 0x1054323406d8006 0xc4c0e983530aea 0xefc009409d8006)))))) (q (q (q (q (q (w 0x23b405ec1fd08f6 0x24ac21789d7013a 0x404328862100da 0x370c38d8dbe819f) (w 0x17542c240f18122 0x3c4067875d0ebe 0xc449689171b96 0x26c450180610126)) (q (w 0x1fa067c0910ca2 0x1fe48d8a31059e 0x23ac05b821f0ef9 0x11ec2b98012816f) (w 0x246421789d703fa 0x22c0c982970ca2 0x1b404e80b701d2 0x31c08086d7014a))) (q (q (w 0x1884501841100d2 0x294067806900fe 0x24c01884111406 0x2aa009c0610c42) (w 0x28c034cc0f1476 0x24cc49083b9059e 0x28e06885f480ff 0x24cc4a8807f19d6)) (q (w 0x24c018801310ca 0x275a009c0610c42 0x252c39288ff017a 0x1d14292806d013a) (w 0xb3c08086e31b96 0x24ec494865101be 0x4c4bb895910ea 0x18431080930062)))) (q (q (q (w 0xb3c0348b2c8027 0x1d1429280618772 0x249c3288621059e 0x24e44c1800912ae) (w 0x4c049803112ea 0xae46158d628013 0xc182835905c6 0xc604880da8027)) (q (w 0x12dc42685f51235 0xfba01ac0350242 0x2b1a034c0031a6e 0x7441858cc10712) (w 0x1b6001834700e2 0x265c23f81191245 0x2ea410740718ed6 0x161203fc095062a))) (q (q (w 0x25604880939362 0x3c42004c09b0011 0x23c201fc03f0976 0x2a0c74640a58bea) (w 0x19ca055c00301ee 0x12400440b79cb2 0x23d454a88f0817b 0x288c179824e818f)) (q (w 0x264080802f017e 0xb641a3835b198e 0xaa067c0030d36 0x2c6463280c7020e) (w 0x8e40808b531e72 0x33c00880990012 0x26c00180bd0012 0x26540f28320817b))))) (q (q (q (q (w 0x5c26d8512818f 0x357c16082c300ea 0x1a6c32e8ce71726 0x2406380bc81a3) (w 0x36e1798d12817b 0xd1c16c83d509b9 0xd9c01740df8006 0x162400141058202)) (q (w 0xb8c15589ca820f 0x41c5fb862b04d2 0x41e00187030cc2 0x22053c2cf014d) (w 0xaac134410f820e 0x226c2c486cf0c56 0x152088c0030cc2 0x25bc4a0811999d6))) (q (q (w 0x16ec2e385c511ea 0x24c208fc0911cf6 0x2433e891f014e 0x48e004867d0002) (w 0x44600487030221 0xeac095812301d5 0x2f7c3758e2f01f2 0x1a8c08886d70dd2)) (q (w 0x3ae001809b021e 0x253a041c5c10105 0x28a000c9590002 0x9dc000852504ca) (w 0xbc00380830ec2 0x24b2000c0090cfa 0x171449e89590232 0x24405e85c10b8e)))) (q (q (q (w 0x32c3788258800f 0x198436686cf04be 0x41918c7f1e26 0x1c0c0878311068e) (w 0xc00480eb0136 0x24b4053891a8147 0x32e004867d12b2 0x19f40538ac91231)) (q (w 0x303465d85c10a4a 0x1a8c06585250b82 0x26c07580bd0146 0x18d2051c10f0012) (w 0x33044d983d10e5e 0xc441a3800103a2 0x2404d810f0cc2 0x1ba47178bdf01d6))) (q (q (w 0x32a000c0030146 0x1b5c000875d0b82 0x43c35180eb0146 0x2e9404a40018136) (w 0x1d7c0bd89350ca6 0x2560808d270472 0xb644a2842b11f1 0x7dc0668af10006)) (q (w 0xc1a3818f0756 0x32e05389228147 0x138c15a851b00e1 0x194c06a8ba5179a) (w 0x19f4065839702f6 0x40808d270012 0x33405d8e4480e3 0x10943a2855509a2))))))) (q (q (q (q (q (q (w 0x194c1678421098a 0x23fc4948c0515e2 0x28c038894b12fa 0xe3c0bd8e6f012a) (w 0x2f411c875f0b6a 0xc29880010202 0xc0a580a28177 0x32e05e811e8147)) (q (w 0x359406080370919 0x226c73780cb0ad2 0x16d429880bd0012 0x1d7c1c780a30006) (w 0x4080875d012a 0xdfa01bc0bd0176 0x138c5e682b50552 0x194c54480d5174a))) (q (q (w 0x349c5a98ed30fba 0x4043af83970732 0x2ec189843c8177 0xd44ac40cb8b6a) (w 0x32c01785c115ba 0xd60328a7f0202 0x30e2065ce5102c5 0x32c1948cc105ce)) (q (w 0xc8c32481cb0cba 0xc18982d9068e 0x24642178f108197 0x1d7c05e806100e2) (w 0x3012038c0010202 0x32c03840eb8e4a 0x1942da80bb0c42 0x401b809501d6)))) (q (q (q (w 0x292038c009017a 0xd403885bb000e 0x349c004803700ca 0x405e80950202) (w 0xd65988002800f 0x28542b383d11831 0xc1a382d90656 0x25a400d87c0806f)) (q (w 0x349c0228175007e 0xe3c17580a30202 0x349c04a875f072e 0x16d42e385bb0b8a) (w 0x11400081010eba 0x2200dc0bd000e 0x1c0228001020a 0x1a4c19440018036))) (q (q (w 0xc1a382d9102a 0x6e2518034800f 0xfe0018035868e 0xfc49383c31659) (w 0x449c80091306 0x34c1be8036807f 0xad423f837e80cb 0xc01a800880e3)) (q (w 0x1a9c362816c806b 0x29c6328a3b181e 0x249c78c82cf132e 0x19f44b68bcd006a) (w 0x44c189390012 0x1860308926806b 0x24e401a8621008e 0xa8a01ac0011306))))) (q (q (q (q (w 0x40c0558287019a 0xd1c35b8a150452 0xc1d98f190c5a 0x11c01489268147) (w 0x2ae50c896d0c4a 0xf9c25c837b0445 0x104c12182450afe 0x39ac3e5880311fa)) (q (w 0x1094042835106e6 0x2ff437c8421085a 0x2f34083897b0d12 0x1dac438867d12da) (w 0x21600189831476 0x2ff421086250a99 0x1884182801312f6 0x17c40558035010a))) (q (q (w 0xfc4a480a30eda 0x44c189390012 0x1c01d80648027 0x1e001869b068e) (w 0x1c015c02b124d 0x8944c1896d179a 0x194c21d8744800f 0x17cc2db80ff1432)) (q (w 0x1c063852512da 0x255c4c189390012 0x1572003c0010026 0x111c1aa839f05e6) (w 0x4d41518cfb019a 0x40c08b811d11fa 0xc1a3894900ca 0x260c4b68bcd0056)))) (q (q (q (w 0x21a015c9571502 0xc1c0d885431c5e 0xd1c06584150b6a 0xac31080610006) (w 0xae4ab8a811306 0x2524438813b11f9 0x323c0c380691502 0x2a042928f2f06ae)) (q (w 0x317405340359292 0x149401a8927059e 0x1c4a4802b055a 0x2433e801312ae) (w 0x600089831272 0x1e22e832501c5 0x75a000c09b0001 0xcc404a874917ee))) (q (q (w 0x8ac00182d90002 0x347c05640098002 0x211447b88ff11ea 0x2f3442c80708027) (w 0x172c53485cf072e 0x347c11c875f173a 0x3a14127402b8202 0xac4ce40358006)) (q (w 0x22fc28186d516ce 0x7ac2708567088e 0x36c1be821303de 0xcd408b8a4d053a) (w 0xc00480d70562 0xd467780be8077 0x23d201fc24f158e 0x60c5ef4061868a)))))) (q (q (q (q (q (w 0xc0c0478423041a 0x1384179802b0e0e 0xc16c80c3007e 0x2161798b96807f) (w 0xcc401d803f00c1 0x4a01dc0090002 0x28644a74013868a 0x5942fa83b312b2)) (q (w 0x280c009812101ae 0x24000803b0006 0xee2fb82b68027 0x15140c18bdf1c75) (w 0xbcc181820d0846 0x2cb45b2403f812e 0x2b3405c40878332 0x60c60b408f8cce))) (q (q (w 0x2e204ac20d0432 0x56a04bc2e3117e 0x26c46e585430862 0x24a439289590ca2) (w 0x244501897716a6 0x8e4384827e8147 0xcb46868dfb00ea 0x39ac1d781a50b6a)) (q (w 0xc53f856f1be2 0x25c0478094814f 0x7dc54a841c811f 0x38bc12c830f0dae) (w 0x159c15c81150262 0x19a423380950aba 0xc01f808f0042 0xee01d876a8043)))) (q (q (q (w 0xac01d86ef0041 0x28c04385f10bee 0x29c09080091a3e 0x309c0088a030662) (w 0x8600180130002 0x844b3811312dd 0x2600980091406 0x22010c33b123d)) (q (w 0x48427680210372 0x260008013184e 0x2542009c3450371 0x2adc2e3892d015a) (w 0x153201dca030eba 0x1744fa8a6b14c6 0x1761898569060a 0x23e39d8e0507ed))) (q (q (w 0x1adc173807f045d 0xb0c1f6803500ea 0xe3c324808f0582 0xcc43ae875f0b6a) (w 0xc4c03683230002 0xc05780dd01d2 0x23e1a288fe80ff 0x33bc66084350cdd)) (q (w 0x27d45358321158e 0x355c034804f1812 0x25e001857100be 0x38bc1a481bd00b5) (w 0x302404b806f09b2 0x11c2b8805f1aae 0x16e0018069009e 0x1ccc16087070069))))) (q (q (q (q (w 0xec36b806301ca 0x23c03f805b01d2 0xcc4191804700d2 0xee00180090002) (w 0x38bc1d9805713e5 0xa5416083ff07fa 0x29fc02bc143022a 0x13b4008857503a6)) (q (w 0x4198803b184e 0xa7a004c0030012 0x260c0b283b31432 0x24001896d12ea) (w 0x2400082df00d2 0x18e1a288fc8077 0x2600080090076 0x6e00183310035))) (q (q (w 0xecc3b685f11b91 0x1ea45c38335022e 0x33a01dc00305b2 0x1a600080090036) (w 0x285404282290235 0xc16c83290d6e 0x39445d0876c80ff 0x4d4009807f0766)) (q (w 0xcc401d806100d2 0x18600480010036 0x1a600182d909b9 0xcc401d806100c5) (w 0x19201dc0090002 0x25641a281170bea 0x260c43a893b011e 0x24000801b0076)))) (q (q (q (w 0xee018894e8037 0x2fc01b40618bea 0x1c342328607157e 0xb64240804700d2) (w 0xcc400d80378006 0x8e200dc0090002 0x16d4686865d182e 0x39bc73583af026e)) (q (w 0x309c00f80f70ade 0xc00082df0662 0x2541718c0280cb 0x17c42fb802b0e06) (w 0x8ac03280870026 0xcc400f812109da 0xb7c61380110012 0xc000801b0042))) (q (q (w 0x74c2ba80568013 0x13b40088a7f0012 0x6c0008331184e 0x169c00140018006) (w 0x4e1a288f08013 0x142000c09b0001 0x6e00183a305b6 0x5ec04940218002)) (q (w 0x8e45b3875f174a 0x280c000835d0202 0xcc7a1402b8122 0x11e45ef84191c7a) (w 0x3164663802b00f6 0xe8c16d8011078e 0xce001800106a6 0x194c4d887950b09))))))))) (q (q (q (q (q (q (q (w 0x349c769817b14d2 0x24408082391cfe 0x17d4030895880a3 0xd740288021144e) (w 0xf2c14a40518002 0x15e0e9810d07f2 0xe8c090803300a2 0x400e8f5706a6)) (q (w 0x3774008401d8006 0x1342008c0030002 0x150c29385290b9a 0x7dc18780cd1966) (w 0x844bd813f1562 0x41d1896d055a 0x15c001894912ae 0x744ab80111502))) (q (q (w 0x47ab83530746 0xae430d40118006 0x35200cc0530032 0x24a00ecd27092e) (w 0x41ae8d27174a 0x244329875d02f6 0x62019c75d14d2 0xe2c00182db0216)) (q (w 0x1461a980028033 0xa029c3ad0005 0xea400140578746 0x19616d800280c3) (w 0xa03dc30f0005 0x3cc001407f85b2 0x21e07c8002810b 0x1452047c3470005)))) (q (q (q (w 0xcd400140938122 0x28e7178002812f 0xa055cf570005 0x2442c240ad9c1a) (w 0x2e613d8002815f 0xa05dc0bf0005 0x236c00140bd8fd2 0x30e4538002817f)) (q (w 0xa065c24f0005 0x293400140cf8296 0x356120800281a7 0xa06bc18f0005) (w 0x103c00140418082 0x38e343800281b7 0xa072c89b0005 0x28400140b5816a))) (q (q (w 0x3ae33680028143 0xa079ca550005 0x7c00140c18182 0x3de2468002803f) (w 0xa02ac09100a9 0x1943a44003818a 0x25c114820a8123 0x3c22d40978186)) (q (w 0xf043b6400f8172 0x131c07840b98bfa 0x1d8429d8277005a 0x14942e0800106ba) (w 0xf2412d80e2805b 0x1704016875c8187 0x1d412a8452805b 0x1c22050c0eb0142))))) (q (q (q (q (w 0x28446f825d01aa 0x15342a8808717be 0x22406b40878002 0x102050c057000a) (w 0x1cc26784d9118e 0x39c04f4041869e 0x31a402a40738102 0x25bc47a8967013f)) (q (w 0x21c2b585691282 0x16d42dd85c50b8e 0x440508c270a62 0x2502062c0010036) (w 0x134a06ac8f501da 0x2fec47f894b08da 0x5cc06a80310c62 0xd743ae86e30126))) (q (q (w 0x3560088c270002 0x3542b58041010d 0x1cc371809302ce 0x3143ae87610dae) (w 0x284501835d0036 0x1e403940418002 0x4a404f893c80e7 0x23c4009895912a2)) (q (w 0x16ec2e285c710b2 0x442da85c10106 0x256203cc0010036 0xee01688590076) (w 0x323402584d30bdd 0x25644a8893d0326 0xb4052808b0026 0x10401d801101d2)))) (q (q (q (w 0x2d241f980ba8107 0x5c03b864b02fa 0x17c29085710e12 0x1d8436b82770106) (w 0x30c00880650eba 0x6c01d80b100f2 0x280c00080570082 0x3cc015c09b0056)) (q (w 0x58400740418002 0x24407b80e50cc6 0x1274057400f80ca 0x2ecc2e2896900ef) (w 0x8e4024817b001e 0x41ae875f1a4e 0x12601580410202 0x33447c82a11289))) (q (q (w 0x16d40dd8d650966 0x53c00b875d021a 0x15c00885690102 0xac01e81010002) (w 0xda024c0410092 0x19c0214079811e 0x10e330805700b2 0x59c2e2815100a9)) (q (w 0x1b5c5ef875f0eba 0x256442c88f10086 0xb449e86210026 0x400d80990076) (w 0xac38180110092 0x404019875e8027 0x38a019c0490026 0x32400b803b84ae)))))) (q (q (q (q (q (w 0x22ec1da856708ca 0x1e418983371696 0x106a021c0010022 0x174c057827301a2) (w 0xcc310831d003a 0x16d4693800106ba 0x4043af823902f6 0x124009804f0056)) (q (w 0x1dc4a9401d8022 0x5ec00e802d0b8a 0x40411c875f1a4e 0x41ae80490026) (w 0x7600680008027 0x3d43318e230005 0x39404880b713de 0xb60008011001e))) (q (q (w 0x1ea019c0a10001 0x1404780fd0112 0x1600880011cb6 0x57a02ac17d0679) (w 0x10408240598796 0xac00980450092 0x113c275800a8027 0x12c2f98a19051a)) (q (w 0x1f4c0398d1512da 0x2e41b683690fea 0xd740708a5909de 0x26c4c188fd10e2) (w 0x8740088063003a 0x25d400080a1124e 0x403289b50026 0x2e4410e89268017)))) (q (q (q (w 0x3b9400089750142 0x4c00580451306 0x4c5d3896c803b 0xac0238ef48057) (w 0x4c00589831dca 0xb200ec09b003a 0x1652016c01d0016 0xdb4244829303fa)) (q (w 0x16f424e86f90782 0xac2f98a1909c6 0x4447e887112da 0x3592015c0131306) (w 0x40c06685610382 0x4340dd81270542 0x15a4040814f002e 0x2524025800100ae))) (q (q (w 0xcc493802b007a 0x23f40008c7b00c6 0x2c344897b0022 0x2e016801d0026) (w 0x255c4b684ab0041 0x1a8c00989830016 0x42c0f68018803b 0x15c002402180ca)) (q (w 0x11ec4a440058002 0xf9c2da84290252 0x38405c83730072 0x372c3518871191a) (w 0x1d14168801111fa 0x15c01085250ca2 0x4002892712ae 0x260c00e80130016))))) (q (q (q (q (w 0x3bd44c1402b8026 0x1400989750056 0x2f434b402b8016 0x840028055045a) (w 0x15c0058703003a 0xac33080010186 0x6fc06c8140803b 0x201424e82b50b9a)) (q (w 0x249c5e784e3004e 0x4447e8871000a 0x25ec558896d1306 0x4c0058957003a) (w 0x14ec2478804804f 0x16d4025847703fa 0x10c4a48a81027e 0x19402c8ab1044a))) (q (q (w 0x2c4ab88710002 0x4c4bd801111fa 0x544a440018c42 0x170c0638291057a) (w 0x21c416882d30046 0x1494310801111fa 0x46009800b12ae 0x12740088005124d)) (q (w 0x42928c5d1562 0xac0058957004e 0x6009801d12f6 0x1600c80610041) (w 0x524000c09b0001 0x4600081888017 0x1fc04680ad02fd 0x4e000800b011e)))) (q (q (q (w 0x2ea00ac707007d 0xd456380cb19de 0x23c03f801501a6 0x4c09785cb0472) (w 0x56000800b032a 0x29a00cc3b90d01 0x2600580510012 0x614077801901f6)) (q (w 0x540598157035a 0x33ac15a401d8002 0xda400580111ec2 0x10c40708bcd0152) (w 0x74097800b0ca2 0x6140d6801502ae 0x56000819501de 0x3400ecc6d02fd))) (q (q (w 0x61407780a102ae 0x2a006c001002a 0x4bc2e5801b0472 0x2c0ca8015001a) (w 0x5602e800d8002 0x860368bdf0049 0x409780dd0871 0x34010817f0366)) (q (w 0x3ea00ac001002a 0x41dc809d0d02 0x2cc00080ef003a 0x6140d6801502ae) (w 0x8c200ac001001a 0x1402b8065011e 0x54002817f0702 0x40778185001a))))))) (q (q (q (q (q (w 0x6140188194800b 0x400280110016 0x55c0598018801b 0x6b40778185008e) (w 0x400680b501f6 0x660008436802b 0x14942e0808f00b6 0xdbc000800b025e)) (q (w 0x149400680ef0ca2 0x40028015025e 0x11c1c0817e802b 0x61400080ef00e6) (w 0x76000800d002a 0x74403a84d91811 0x5c325806f08b2 0x15c06180b10252))) (q (q (w 0x862b8805f0a42 0x5fc1c0808f00b5 0x15c035804f0042 0x62010c00101de) (w 0x2c09785250b82 0x540c280210002 0x4002801d001a 0x14c04b40058136)) (q (w 0x22006c005019e 0x2d40ca81850212 0x340ab80ab035a 0x1c2004c09b0002) (w 0x441dc8a3b179e 0x4e40058ceb1a3e 0x6b4002810702fe 0x424000800b02ae)))) (q (q (q (w 0x6b40c2801302ae 0x12006c001032a 0x12ba008c00d00f2 0x15a407280c10cc6) (w 0x34002803d0012 0x46050800d8022 0x3944f786630005 0x2ecc079800f0122)) (q (w 0x2400280f30366 0x3402b8011032a 0x158a001c00b0002 0x302007c46319ca) (w 0x32400b800f0076 0x1e40a785690102 0x1401e800d0012 0x3722001c09b0006))) (q (q (w 0x1c70d82f30176 0xd6c663800300d2 0x23c03f80050d36 0x5fc09280de800f) (w 0x65400381b5163e 0x2c001812f000a 0x1404780370002 0xc03e812e800f)) (q (w 0x260058001000a 0x28c042880100f5 0x1b3c15c8bdf0dd6 0x7c00382ab0daa) (w 0x36002870300a2 0x3434b80db0d21 0x7c58f817f0e06 0xc00481b5000a))))) (q (q (q (w 0x36005800100a2 0x5fc00d80290359 0x55c0c28339163e 0x3ec0da8045000e) (w 0x24001800d026a 0x1d22003c0010016 0x1c0c04a82e3017e 0x2600283130cc2)) (q (w 0x240bf81b31085 0x31c0a38003025e 0x1e0008007000a 0x6546478099028d) (w 0xc0978007000a 0x1a004c0010366 0xc0da812f10a6 0x1c0c36b8009009a))) (q (w 0x400580050366 0x1c001802e8013 0x2e02004c00b0012 0x1400480c7036a) (w 0xc09780070b82 0xb0002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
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
  have good : Claims4 f s2456874 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u20 Z856 20),Z1640,(R u107 Z2409 107)⟩,⟨⟨(R u7 Z295 7),Z3943,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),Z1837,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z473,Z4048,Z473,Z473⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2002 71),(R Z2830 u56 56)⟩,⟨⟨(R u70 Z667 70),Z4166,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,Z2262,Z3319⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3813,(R u65 Z33 65),(R u65 Z33 65)⟩,Z916,Z1693,Z2435⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3967,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1130 7),Z1881,(R (R Z2697 u84 84) u114 114)⟩,⟨⟨Z527,Z4071,Z527,Z527⟩,Z1356,(R u120 Z2054 120),Z2850⟩,⟨(R u7 Z704 7),(R Z1505 u32 32),(R (R Z2302 u61 61) u173 173),Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3901,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1004,(R Z1743 u114 114),Z2479⟩,⟨⟨(R u65 Z399 65),Z3987,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u120 (R u96 Z1198 96) 120),(R u6 Z1920 6),Z2733⟩,⟨⟨Z577,Z4105,Z577,Z577⟩,(R u20 Z1390 20),(R (R Z2142 u58 58) u170 170),(R u57 Z2927 57)⟩,⟨(R Z760 u32 32),Z1553,Z2335,Z3469⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3923,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1053 u69 69),Z1784,(R u121 Z2525 121)⟩,⟨⟨Z443,(R Z4011 u126 126),Z443,Z443⟩,(R u121 Z1255 121),Z1958,Z2762⟩,⟨⟨Z625,Z4137,Z625,Z625⟩,Z1431,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z811 1),Z1576,Z2359,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,Z876,(R u1 Z1650 1),(R u107 Z2414 107)⟩,⟨⟨(R u71 Z302 71),Z3949,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1102 70),Z1846,Z2624⟩,⟨⟨Z486,Z4054,Z486,Z486⟩,(R Z1318 u122 122),Z2011,(R u120 Z2836 120)⟩,⟨(R u70 Z674 70),(R Z1478 u125 125),Z2266,Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3823,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z939,(R u50 Z1701 50),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3973,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1146 71),Z1889,Z2706⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4076,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1371 u123 123),(R u57 Z2074 57),(R u120 Z2892 120)⟩,⟨(R u71 Z720 71),Z1512,Z2317,Z3388⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,(R Z1027 u5 5),Z1749,(R Z2485 u128 128)⟩,⟨⟨(R u65 Z411 65),Z3993,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1223 57),(R u6 Z1925 6),Z2742⟩,⟨⟨Z590,(R Z4111 u126 126),Z590,Z590⟩,Z1404,Z2158,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z772,(R u96 Z1562 96),Z2340,Z3501⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3929,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1065 6),Z1799,(R u121 Z2532 121)⟩,⟨⟨Z450,Z4016,Z450,Z450⟩,(R u121 Z1261 121),(R u7 Z1968 7),(R u120 Z2782 120)⟩,⟨⟨(R u6 Z635 6),Z4142,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1450 u61 61) u157 157),(R u107 Z2250 107),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u65 Z828 65),(R u96 Z1614 96),Z2368,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z897 u84 84) u114 114),(R u1 Z1659 1),(R u107 Z2419 107)⟩,⟨⟨(R u71 Z310 71),Z3955,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1116 7),Z1850,(R Z2642 u123 123)⟩,⟨⟨(R u107 Z504 107),Z4060,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1322,(R Z2035 u56 56),(R u120 Z2840 120)⟩,⟨Z682,Z1486,Z2275,Z3352⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3866,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z948 u84 84),(R u50 Z1710 50),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z373 1),Z3977,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),(R Z1900 u69 69),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z557,Z4082,Z557,Z557⟩,Z1375,Z2117,(R u120 Z2904 120)⟩,⟨(R u71 Z727 71),(R Z1532 u126 126),(R (R Z2327 u105 105) u125 125),Z3417⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3911,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1035,(R Z1772 u43 43),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z425,Z3999,Z425,Z425⟩,(R u57 Z1231 57),(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨(R Z604 u5 5),Z4117,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1411,(R (R Z2166 u105 105) u122 122),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨(R u96 Z781 96),(R u96 Z1566 96),Z2345,Z3524⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3935 u126 126),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),(R (R Z1821 u44 44) u164 164),(R u50 Z2551 50)⟩,⟨⟨Z457,Z4021,Z457,Z457⟩,Z1274,(R u7 Z1977 7),Z2817⟩,⟨⟨(R u6 Z644 6),Z4153,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1454 u61 61) u157 157),(R u107 Z2254 107),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u65 Z835 65),(R u96 Z1627 96),Z2382,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u20 Z903 20),(R u65 Z1679 65),Z2424⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3961,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1124 7),Z1869,(R u120 Z2678 120)⟩,⟨⟨Z512,Z4065,Z512,Z512⟩,(R (R Z1345 u59 59) u155 155),(R u120 Z2045 120),Z2845⟩,⟨(R u7 Z697 7),Z1491,(R (R Z2297 u61 61) u173 173),Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3897,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R u20 Z974 20) u52 52) u148 148),Z1724,Z2470⟩,⟨⟨(R u1 Z382 1),Z3983,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1163,(R u6 Z1912 6),Z2727⟩,⟨⟨Z569,(R Z4088 u126 126),Z569,Z569⟩,(R u20 Z1383 20),Z2135,(R (R u120 Z2909 120) u128 128)⟩,⟨Z735,Z1547,Z2331,Z3441⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3917,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1043,(R u107 Z1777 107),(R u57 Z2499 57)⟩,⟨⟨Z434,Z4005,Z434,Z434⟩,(R u121 Z1246 121),(R u70 Z1949 70),(R u50 Z2758 50)⟩,⟨⟨Z616,Z4122,Z616,Z616⟩,(R u96 Z1420 96),(R u107 Z2203 107),(R (R Z3104 u122 122) u128 128)⟩,⟨(R u1 Z795 1),Z1571,Z2353,Z3550⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3939,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1086 70),Z1828,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z466,Z4027,Z466,Z466⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1994 71),Z2821⟩,⟨⟨(R u6 Z651 6),Z4159,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1460,(R u107 Z2258 107),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u20 Z846 20),(R (R u96 Z1636 96) u128 128),Z2392,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u50 (R u20 Z858 20) 50),(R u1 Z1644 1),Z2410⟩,⟨⟨(R u7 Z296 7),Z3944,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1097 70),Z1839,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z474,Z4049,Z474,Z474⟩,Z1312,(R u71 Z2003 71),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z668 70),(R Z4167 u126 126),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1471,Z2263,Z3320⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3817,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z924,Z1695,Z2439⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3968,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1139 71),Z1883,Z2700⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4072,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1362,Z2059,Z2858⟩,⟨(R u7 Z706 7),(R u96 Z1508 96),Z2304,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3902,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1013,(R Z1744 u114 114),(R Z2482 u128 128)⟩,⟨⟨(R u65 Z402 65),Z3988,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u120 (R u96 Z1204 96) 120),(R u6 Z1921 6),Z2736⟩,⟨⟨Z578,Z4107,Z578,Z578⟩,Z1391,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨(R Z763 u32 32),(R Z1555 u32 32),Z2336,Z3470⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3924,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1057,(R u107 Z1786 107),(R u121 Z2528 121)⟩,⟨⟨Z446,(R Z4012 u126 126),Z446,Z446⟩,(R u121 Z1257 121),(R u7 Z1962 7),(R u50 Z2770 50)⟩,⟨⟨(R Z627 u69 69),(R Z4138 u126 126),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1433,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R Z814 u145 145),Z1578,Z2360,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z894 u84 84) u114 114),(R u1 Z1653 1),(R u107 Z2415 107)⟩,⟨⟨(R u71 Z303 71),Z3950,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1103 70),Z1847,Z2630⟩,⟨⟨(R Z496 u43 43),Z4055,(R Z496 u43 43),(R Z496 u43 43)⟩,(R Z1319 u122 122),Z2016,(R u120 Z2837 120)⟩,⟨(R u70 Z676 70),(R Z1479 u125 125),Z2267,Z3327⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3824,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z942,Z1704,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3974,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1148 71),Z1890,Z2707⟩,⟨⟨Z554,Z4078,Z554,Z554⟩,(R Z1372 u123 123),(R u57 Z2081 57),(R u120 Z2895 120)⟩,⟨(R u71 Z721 71),Z1513,(R (R Z2323 u105 105) u125 125),Z3390⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3908,(R u20 Z161 20),(R u20 Z161 20)⟩,(R Z1028 u5 5),Z1752,(R Z2486 u128 128)⟩,⟨⟨(R Z417 u105 105),Z3994,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u57 Z1225 57),(R u70 Z1935 70),Z2745⟩,⟨⟨Z596,Z4112,Z596,Z596⟩,Z1405,Z2161,Z3052⟩,⟨(R u96 Z775 96),(R u96 Z1563 96),Z2341,Z3505⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3930,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1067 6),Z1803,(R Z2537 u114 114)⟩,⟨⟨Z451,Z4017,Z451,Z451⟩,Z1263,(R u7 Z1973 7),(R u120 Z2783 120)⟩,⟨⟨(R u6 Z638 6),Z4144,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1451 u61 61) u157 157),(R u107 Z2251 107),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u65 Z830 65),(R u96 Z1615 96),(R Z2379 u126 126),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,(R u65 Z22 65),(R u65 Z22 65)⟩,Z898,(R u65 Z1670 65),(R u107 Z2420 107)⟩,⟨⟨(R u71 Z311 71),Z3956,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),Z1851,(R Z2644 u123 123)⟩,⟨⟨Z506,(R Z4061 u126 126),Z506,Z506⟩,Z1336,Z2038,(R u120 Z2841 120)⟩,⟨Z686,Z1487,Z2276,Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3868,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z949 u84 84),Z1715,Z2465⟩,⟨⟨(R u1 Z376 1),Z3978,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1155 71),(R Z1901 u69 69),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z558,Z4084,Z558,Z558⟩,(R u20 Z1377 20),Z2122,(R (R u120 Z2906 120) u128 128)⟩,⟨(R u71 Z729 71),Z1534,(R (R Z2328 u105 105) u125 125),Z3422⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3912,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1037,Z1773,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z428,Z4000,Z428,Z428⟩,(R u57 Z1232 57),(R u70 Z1944 70),(R Z2751 u125 125)⟩,⟨⟨Z609,Z4118,Z609,Z609⟩,(R u96 Z1413 96),(R (R Z2167 u105 105) u122 122),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R u96 Z784 96),(R u96 Z1567 96),Z2346,Z3545⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3936 u126 126),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u50 Z2560 50)⟩,⟨⟨Z459,Z4023,Z459,Z459⟩,Z1275,(R u7 Z1978 7),Z2818⟩,⟨⟨(R u6 Z647 6),Z4155,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1455,(R u107 Z2255 107),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u65 Z837 65),(R u96 Z1630 96),Z2385,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u20 Z905 20),(R u65 Z1682 65),(R u107 Z2425 107)⟩,⟨⟨Z315,Z3962,Z315,Z315⟩,(R u7 Z1126 7),(R Z1874 u5 5),(R u120 Z2679 120)⟩,⟨⟨(R u107 Z516 107),Z4066,(R u107 Z516 107),(R u107 Z516 107)⟩,(R (R Z1346 u59 59) u155 155),Z2048,Z2846⟩,⟨(R u7 Z700 7),Z1499,(R (R Z2299 u61 61) u173 173),Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3898,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R u20 Z975 20) u52 52) u148 148),Z1730,Z2472⟩,⟨⟨(R u1 Z383 1),Z3984,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1187 u32 32) u56 56),(R u6 Z1914 6),Z2729⟩,⟨⟨Z574,Z4089,Z574,Z574⟩,(R u20 Z1384 20),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R u120 Z2910 120) u128 128)⟩,⟨Z739,Z1549,Z2332,Z3443⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3918,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1045,Z1778,(R u57 Z2502 57)⟩,⟨⟨Z437,Z4006,Z437,Z437⟩,(R u121 Z1249 121),(R u70 Z1950 70),(R u50 Z2759 50)⟩,⟨⟨Z618,Z4132,Z618,Z618⟩,(R Z1425 u84 84),(R u107 Z2214 107),Z3178⟩,⟨(R u1 Z798 1),Z1572,Z2355,Z3598⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3940,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1089 70),Z1830,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z468,Z4029,Z468,Z468⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1997 71),Z2823⟩,⟨⟨(R u6 Z653 6),(R Z4160 u126 126),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1462,(R u107 Z2259 107),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u20 Z847 20),(R (R u96 Z1637 96) u128 128),Z2396,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u50 (R u20 Z860 20) 50),(R u1 Z1647 1),Z2412⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3947,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1099 70),Z1842,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z477,Z4051,Z477,Z477⟩,Z1316,(R u71 Z2004 71),(R u120 Z2834 120)⟩,⟨(R u70 Z670 70),(R Z1476 u125 125),Z2264,Z3321⟩⟩,⟨⟨⟨Z35,Z3820,Z35,Z35⟩,Z935,(R u50 Z1696 50),Z2444⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3969,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1142 71),Z1884,Z2703⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4074,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1365,(R u57 Z2070 57),(R u120 Z2886 120)⟩,⟨(R u71 Z714 71),(R u96 Z1509 96),Z2306,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3903,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1022,(R Z1745 u114 114),Z2483⟩,⟨⟨(R u65 Z405 65),Z3991,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1216,(R u6 Z1923 6),Z2738⟩,⟨⟨Z579,Z4108,Z579,Z579⟩,(R u20 Z1395 20),Z2154,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u96 Z768 96),(R Z1558 u32 32),Z2337,Z3472⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3927,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1060 6),(R u107 Z1789 107),(R u121 Z2529 121)⟩,⟨⟨Z447,Z4013,Z447,Z447⟩,(R u121 Z1258 121),(R u7 Z1965 7),(R u50 Z2771 50)⟩,⟨⟨(R Z628 u69 69),Z4139,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1439,(R (R u107 Z2221 107) u123 123),Z3211⟩,⟨(R u65 Z821 65),Z1579,Z2362,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3703,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z895 u84 84) u114 114),(R u1 Z1655 1),Z2416⟩,⟨⟨(R u71 Z308 71),Z3951,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1105,Z1848,Z2639⟩,⟨⟨(R Z500 u43 43),Z4057,(R Z500 u43 43),(R Z500 u43 43)⟩,(R Z1320 u122 122),Z2022,(R u120 Z2838 120)⟩,⟨(R u70 Z677 70),(R Z1480 u125 125),Z2268,Z3328⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3825,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z945 u84 84),(R u50 Z1705 50),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z368,(R Z3975 u126 126),Z368,Z368⟩,(R u71 Z1150 71),Z1892,Z2712⟩,⟨⟨Z555,Z4079,Z555,Z555⟩,(R Z1373 u123 123),(R u57 Z2083 57),(R u120 Z2897 120)⟩,⟨(R u71 Z723 71),(R u96 Z1518 96),(R (R Z2325 u105 105) u125 125),Z3413⟩⟩,⟨⟨⟨Z163,Z3909,Z163,Z163⟩,Z1032,Z1758,(R Z2487 u128 128)⟩,⟨⟨Z421,Z3997,Z421,Z421⟩,(R u57 Z1226 57),(R u70 Z1938 70),(R Z2747 u125 125)⟩,⟨⟨(R Z601 u5 5),Z4114,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1407 96),(R (R Z2164 u105 105) u122 122),Z3098⟩,⟨(R u96 Z777 96),(R u96 Z1564 96),Z2342,Z3517⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3933,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1069 6),Z1806,(R u50 Z2547 50)⟩,⟨⟨Z453,Z4018,Z453,Z453⟩,Z1269,(R u7 Z1974 7),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u6 Z641 6),(R Z4145 u126 126),(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1452 u61 61) u157 157),(R u107 Z2252 107),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u65 Z832 65),(R u96 Z1621 96),(R Z2380 u126 126),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3750,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u20 Z900 20),(R u65 Z1673 65),(R u107 Z2421 107)⟩,⟨⟨(R u71 Z312 71),Z3957,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1120 7),Z1852,(R Z2645 u123 123)⟩,⟨⟨(R u107 Z507 107),Z4062,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1339,(R u120 Z2040 120),Z2843⟩,⟨(R u7 Z694 7),Z1488,Z2280,Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3895,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R u20 Z972 20) u148 148),Z1720,Z2466⟩,⟨⟨(R u1 Z377 1),Z3979,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1156 71),(R Z1903 u69 69),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z563,Z4085,Z563,Z563⟩,Z1378,Z2124,(R (R u120 Z2907 120) u128 128)⟩,⟨(R u71 Z730 71),Z1545,Z2329,Z3424⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3915,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1039,(R u107 Z1774 107),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z431,Z4003,Z431,Z431⟩,(R u57 Z1234 57),(R u70 Z1946 70),(R Z2752 u125 125)⟩,⟨⟨Z610,Z4120,Z610,Z610⟩,(R u96 Z1414 96),(R (R Z2168 u105 105) u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨Z787,(R u96 Z1569 96),Z2348,Z3546⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3937,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1076 6),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z460,Z4024,Z460,Z460⟩,Z1277,(R u71 Z1988 71),Z2819⟩,⟨⟨(R u6 Z648 6),(R Z4156 u126 126),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1457,(R u107 Z2256 107),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z840,(R u96 Z1634 96),Z2386,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z907 20),(R u65 Z1685 65),(R u107 Z2427 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3963,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1127 7),(R Z1875 u5 5),Z2681⟩,⟨⟨(R u107 Z519 107),Z4068,(R u107 Z519 107),(R u107 Z519 107)⟩,(R (R Z1347 u59 59) u155 155),(R u120 Z2049 120),Z2847⟩,⟨(R u7 Z701 7),Z1500,(R (R Z2300 u61 61) u173 173),Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3899,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R u20 Z976 20) u52 52) u148 148),Z1741,Z2474⟩,⟨⟨(R Z391 u137 137),Z3985,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u96 Z1191 96),(R u6 Z1915 6),Z2730⟩,⟨⟨Z575,Z4102,Z575,Z575⟩,Z1385,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R u120 Z2911 120) u128 128)⟩,⟨Z746,Z1550,Z2333,Z3445⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3921,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1048,(R u107 Z1780 107),(R u57 Z2503 57)⟩,⟨⟨Z440,Z4009,Z440,Z440⟩,(R u121 Z1251 121),(R u70 Z1951 70),(R u50 Z2760 50)⟩,⟨⟨Z619,Z4134,Z619,Z619⟩,Z1428,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z804 1),Z1573,Z2356,Z3602⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3941,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1091 70),Z1833,Z2594⟩,⟨⟨Z469,(R Z4030 u126 126),Z469,Z469⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1999 71),Z2824⟩,⟨⟨(R u70 Z661 70),Z4161,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1465,Z2260,Z3317⟩,⟨(R u50 (R u20 Z849 20) 50),(R (R u96 Z1638 96) u128 128),Z2398,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u50 Z863 50),(R u1 Z1649 1),(R u107 Z2413 107)⟩,⟨⟨(R u71 Z301 71),Z3948,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1100 70),Z1844,Z2623⟩,⟨⟨Z480,Z4052,Z480,Z480⟩,(R Z1317 u122 122),Z2005,(R u120 Z2835 120)⟩,⟨(R u70 Z673 70),(R Z1477 u125 125),Z2265,Z3322⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3821,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z937,Z1698,Z2450⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3970,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1144 71),Z1886,Z2704⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R Z4075 u126 126),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R Z1370 u123 123),(R u57 Z2072 57),(R u120 Z2888 120)⟩,⟨(R u71 Z717 71),(R u96 Z1510 96),Z2311,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3904,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1025 u5 5),Z1746,(R Z2484 u128 128)⟩,⟨⟨(R u65 Z408 65),Z3992,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1220 57),(R u6 Z1924 6),Z2739⟩,⟨⟨Z580,Z4110,Z580,Z580⟩,(R u96 Z1402 96),Z2156,(R u121 Z2943 121)⟩,⟨(R u96 Z771 96),(R u96 Z1561 96),Z2339,Z3500⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3928,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1063 6),Z1795,(R u121 Z2531 121)⟩,⟨⟨Z448,Z4014,Z448,Z448⟩,(R u121 Z1260 121),(R u7 Z1967 7),(R Z2777 u56 56)⟩,⟨⟨Z633,Z4141,Z633,Z633⟩,Z1440,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3231⟩,⟨(R u65 Z824 65),Z1586,Z2366,Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3745,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z896 u114 114),(R u1 Z1658 1),Z2418⟩,⟨⟨(R u71 Z309 71),Z3952,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1110,Z1849,(R Z2641 u123 123)⟩,⟨⟨Z503,Z4058,Z503,Z503⟩,(R Z1321 u122 122),(R Z2034 u56 56),(R u120 Z2839 120)⟩,⟨(R u70 Z679 70),Z1481,Z2269,Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3854,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z947 u84 84),(R u50 Z1707 50),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z370 1),(R Z3976 u126 126),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),Z1895,Z2713⟩,⟨⟨Z556,Z4081,Z556,Z556⟩,(R Z1374 u123 123),(R Z2086 u43 43),(R u120 Z2898 120)⟩,⟨(R u71 Z726 71),(R u96 Z1519 96),(R Z2326 u125 125),Z3415⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3910,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1034,(R Z1768 u43 43),Z2488⟩,⟨⟨Z424,Z3998,Z424,Z424⟩,(R u57 Z1229 57),(R u70 Z1940 70),(R Z2748 u125 125)⟩,⟨⟨(R Z602 u5 5),Z4115,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1408 96),(R Z2165 u105 105),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨Z778,(R u96 Z1565 96),Z2343,Z3521⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3934,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1071 6),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u50 Z2548 50)⟩,⟨⟨Z454,Z4020,Z454,Z454⟩,Z1271,(R u7 Z1976 7),Z2806⟩,⟨⟨(R u6 Z642 6),Z4146,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1453 u61 61) u157 157),(R u107 Z2253 107),Z3257⟩,⟨(R u65 Z834 65),(R u96 Z1624 96),(R Z2381 u126 126),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z902 20),(R u65 Z1676 65),Z2422⟩,⟨⟨(R u71 Z313 71),Z3958,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1122 7),Z1860,(R Z2646 u123 123)⟩,⟨⟨(R u107 Z510 107),Z4063,(R u107 Z510 107),(R u107 Z510 107)⟩,(R (R Z1344 u59 59) u155 155),(R u120 Z2043 120),Z2844⟩,⟨(R u7 Z695 7),Z1490,Z2283,Z3373⟩⟩,⟨⟨⟨Z88,Z3896,Z88,Z88⟩,(R (R (R u20 Z973 20) u52 52) u148 148),Z1721,Z2468⟩,⟨⟨(R u1 Z379 1),Z3980,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1158,Z1905,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z564,Z4087,Z564,Z564⟩,Z1379,Z2126,(R u120 Z2908 120)⟩,⟨(R u71 Z732 71),Z1546,Z2330,Z3425⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3916,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1041,Z1775,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z433,Z4004,Z433,Z433⟩,(R u57 Z1235 57),(R u70 Z1947 70),Z2753⟩,⟨⟨Z612,(R Z4121 u126 126),Z612,Z612⟩,Z1417,(R u107 Z2201 107),(R (R Z3103 u123 123) u128 128)⟩,⟨Z792,(R u96 Z1570 96),Z2351,Z3547⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3938,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1077 6),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z463,Z4026,Z463,Z463⟩,Z1286,(R u71 Z1993 71),Z2820⟩,⟨⟨(R u6 Z650 6),Z4157,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1459,(R u107 Z2257 107),(R (R Z3261 u125 125) u128 128)⟩,⟨Z845,(R (R u96 Z1635 96) u128 128),Z2390,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3811,(R u65 Z32 65),(R u65 Z32 65)⟩,Z913,(R Z1687 u105 105),Z2432⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3964,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1129 7),Z1880,(R u120 Z2690 120)⟩,⟨⟨Z521,Z4069,Z521,Z521⟩,(R (R Z1348 u59 59) u155 155),(R u120 Z2051 120),Z2849⟩,⟨(R u7 Z703 7),(R Z1502 u32 32),(R (R Z2301 u61 61) u173 173),Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3900,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R u20 Z977 20) u52 52) u148 148),(R Z1742 u114 114),Z2476⟩,⟨⟨(R u65 Z396 65),Z3986,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u120 Z1193 120),(R u6 Z1918 6),Z2732⟩,⟨⟨Z576,Z4104,Z576,Z576⟩,(R u20 Z1389 20),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨Z752,Z1552,Z2334,Z3446⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3922,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1051 u69 69),(R u107 Z1783 107),(R u57 Z2505 57)⟩,⟨⟨Z442,Z4010,Z442,Z442⟩,(R u121 Z1252 121),Z1952,Z2761⟩,⟨⟨Z622,Z4135,Z622,Z622⟩,Z1430,(R u107 (R Z2218 u105 105) 107),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z808 1),Z1575,Z2357,Z3603⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3942,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1093 70),Z1835,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z472,Z4031,Z472,Z472⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2000 71),(R Z2829 u56 56)⟩,⟨⟨(R u70 Z664 70),(R Z4165 u126 126),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1466,Z2261,Z3318⟩,⟨(R u50 Z854 50),(R (R u96 Z1639 96) u128 128),(R Z2404 u43 43),Z3666⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
