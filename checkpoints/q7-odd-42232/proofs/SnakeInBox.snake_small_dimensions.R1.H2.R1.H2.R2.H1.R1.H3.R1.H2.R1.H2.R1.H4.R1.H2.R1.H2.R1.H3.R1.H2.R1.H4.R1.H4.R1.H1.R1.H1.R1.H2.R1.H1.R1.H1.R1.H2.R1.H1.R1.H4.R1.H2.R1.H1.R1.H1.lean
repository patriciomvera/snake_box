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
private def s2476098 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (lf 129204227498147) (lf 120410416455883) (lf 69826438324271)) (node (node (lf 139273) (lf 12080783412) (lf 139273) (lf 139273)) (lf 4094074931) (lf 6107586627) (lf 141304224653501)) (node (node (lf 1253401) (lf 126456320278586) (lf 1253401) (lf 1253401)) (lf 103916399665325) (lf 136903761928345) (lf 3277077)) (node (lf 1318945) (lf 5704884293) (lf 1612345298024710182) (lf 3424599))) (node (node (node (lf 303109) (lf 14228168788) (lf 303109) (lf 303109)) (lf 11611234469) (lf 6241755205) (lf 131407411994799)) (node (node (lf 10134659219) (lf 16107044881) (lf 10134659219) (lf 10134659219)) (lf 4228309031) (lf 1531274456545771588) (lf 17181958334)) (node (node (lf 50031738724379) (lf 119860995244116) (lf 50031738724379) (lf 50031738724379)) (lf 8523341879) (lf 120410617757850) (lf 3211559)) (node (lf 11476967587) (lf 56630687883331) (lf 136905372803273) (lf 3457381))) (node (node (node (lf 13490135177) (lf 17046741118) (lf 13490135177) (lf 13490135177)) (lf 7449468971) (lf 6375989319) (lf 202317723467824)) (node (node (lf 99516071190675) (lf 128653061865496) (lf 99516071190675) (lf 99516071190675)) (lf 991285) (lf 52232641372183) (lf 3219847)) (node (node (lf 981886983952629915) (lf 131956025983066) (lf 981886983952629915) (lf 981886983952629915)) (lf 1144019321196298414) (lf 69825364418591) (lf 3440955)) (node (lf 10846928735012479320070) (lf 8486466154191170060422) (lf 129207851638955) (lf 3375473))) (node (node (node (lf 918828892453732484) (lf 14630469639) (lf 918828892453732484) (lf 918828892453732484)) (lf 7583703087) (lf 14027448525) (lf 203416228479026)) (node (node (lf 47830836371475) (lf 139650057355316) (lf 47830836371475) (lf 47830836371475)) (lf 104466222637226) (lf 119311441764505) (lf 3195149)) (node (node (lf 12684861589) (lf 138555109113976) (lf 12684861589) (lf 12684861589)) (lf 13356277955) (lf 7181459491) (lf 3162443)) (node (lf 96768164659336) (lf 128106595131529) (lf 1135037413930401964) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 1089553) (lf 1204357) (lf 1204357)) (lf 129205167055019) (lf 129207314784459) (lf 110621361574202983892762670)) (node (node (lf 1187977) (lf 12483436602) (lf 1187977) (lf 1187977)) (lf 29140480991253) (lf 14295916739) (lf 140754468831420)) (node (node (lf 119307280507017) (lf 138550948364346) (lf 119307280507017) (lf 119307280507017)) (lf 139100906021021) (lf 51133398278219) (lf 3162395)) (node (lf 10805829785) (lf 117111747289283) (lf 131407143297191) (lf 3391835))) (node (node (node (lf 1351813) (lf 14630821978) (lf 1351813) (lf 1351813)) (lf 12685025453) (lf 14027432133) (lf 140203773452463)) (node (node (lf 14161207443) (lf 16912449553) (lf 14161207443) (lf 14161207443)) (lf 104465886920854) (lf 1531274456545656852) (lf 17249067261)) (node (node (lf 10404368998033204142098) (lf 136353669906516) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705583) (lf 68725718605901) (lf 3162411)) (node (lf 1017906985415508131) (lf 98531217821735768159698950) (lf 1117024664621465800) (lf 3408231))) (node (node (node (lf 630801) (lf 10200743943) (lf 630801) (lf 630801)) (lf 11879702699) (lf 14027448519) (lf 141303419363561)) (node (node (lf 99516339658901) (lf 139648178307096) (lf 99516339658901) (lf 99516339658901)) (lf 1531963) (lf 1540282755446259734) (lf 3326211)) (node (node (lf 1946378261) (lf 128658296356966) (lf 1946378261) (lf 1946378261)) (lf 4228358193) (lf 17248755921) (lf 3547567)) (node (lf 15503515811) (lf 1477224663142154308) (lf 1062978719843958954) (lf 3482023))) (node (node (node (lf 9961593105864873607174) (lf 15704580202) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1080961229026328720) (lf 14027432137) (lf 3080313)) (node (node (lf 87421443301523) (lf 117659958689846) (lf 87421443301523) (lf 87421443301523)) (lf 1548349) (lf 136903762043081) (lf 3326221)) (node (lf 6375596059) (lf 13624729795) (lf 15772442819) (lf 3342667)) (node (lf 127555161342088) (lf 7969930299079227113608) (lf 69826572574827) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 12080685108) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 981897982156300482) (lf 132507192090799)) (node (node (lf 1204243) (lf 14228267092) (lf 1204243) (lf 1204243)) (lf 103915996881045) (lf 14430134419) (lf 210015244632158)) (node (node (lf 7969714099905612644488) (lf 119860189937736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1135011022429913260) (lf 12765570287955625000986) (lf 3178785)) (node (lf 2617548835) (lf 954875284410613892) (lf 1071984270166769830) (lf 3162463))) (node (node (node (lf 319495) (lf 15704563818) (lf 319495) (lf 319495)) (lf 15906349229) (lf 1695823) (lf 9372026984762365821102)) (node (node (lf 46730922074131) (lf 98966247473176) (lf 46730922074131) (lf 46730922074131)) (lf 104465886920854) (lf 118761551708356) (lf 141304224751857)) (node (node (lf 120407060603027) (lf 126458199326806) (lf 120407060603027) (lf 120407060603027)) (lf 105015911309487) (lf 12839352759550854397980) (lf 3277107)) (node (lf 10773132750418740527108) (lf 127007486189767) (lf 1630361895557480490) (lf 3359083))) (node (node (node (lf 630829) (lf 12214919222) (lf 630829) (lf 630829)) (lf 11745452199) (lf 16040714439) (lf 132507057660081)) (node (node (lf 6641530511650192507012) (lf 116560312827956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11584834534455804051482) (lf 972895731106496662) (lf 3482023)) (node (node (lf 4093878293) (lf 139653412798566) (lf 4093878293) (lf 4093878293)) (lf 1597507) (lf 17181573280) (lf 3195205)) (node (lf 100617059360931) (lf 128106595147973) (lf 132507057873069) (lf 3424627))) (node (node (node (lf 1302663) (lf 16644104312) (lf 1302663) (lf 1302663)) (lf 3557187603) (lf 1728595) (lf 17181909208)) (node (node (lf 118208171548823) (lf 131953610063926) (lf 118208171548823) (lf 118208171548823)) (lf 68723570860085) (lf 16711885013) (lf 3260687)) (node (lf 86441664369572614550798358) (lf 15235375299) (lf 23891558468) (lf 3342673)) (node (lf 58827831877675) (lf 8560262142083443753096) (lf 62129856897103) (lf 3441021)))) (node (node (node (node (lf 1597603) (lf 12483338298) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 5167996997) (lf 140203907735759)) (node (node (lf 3422740499) (lf 14630920282) (lf 3422740499) (lf 3422740499)) (lf 103366241058964) (lf 1744981) (lf 1720444884026638398)) (node (node (lf 1269787) (lf 136352864600136) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 14698561738) (lf 3227941)) (node (lf 3422871587) (lf 56629748359235) (lf 16175145191) (lf 3514795))) (node (node (node (lf 1368199) (lf 16644087928) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 7449747535) (lf 202317723713616)) (node (node (lf 46732801155093) (lf 116558433779736) (lf 46732801155093) (lf 46732801155093)) (lf 450585) (lf 117112082825364) (lf 1157564759124410608)) (node (node (lf 120409073901723) (lf 138552827412566) (lf 120409073901723) (lf 120409073901723)) (lf 140200551866527) (lf 52232909938719) (lf 3178809)) (node (lf 810742502000967812) (lf 127008023044291) (lf 130307900334251) (lf 3162479))) (node (node (node (lf 1417349) (lf 14227767303) (lf 1417349) (lf 1417349)) (lf 16040452263) (lf 62127843418185) (lf 9445818463007429755056)) (node (node (lf 47830433718291) (lf 128654940913716) (lf 47830433718291) (lf 47830433718291)) (lf 105016045559979) (lf 118211594469526) (lf 3178761)) (node (node (lf 10537361557) (lf 139653681234026) (lf 10537361557) (lf 10537361557)) (lf 5033746499) (lf 811075) (lf 3375433)) (node (lf 15637733541) (lf 128107668906183) (lf 139104396091565) (lf 3252619))) (node (node (node (lf 1695903) (lf 17046757502) (lf 1695903) (lf 1695903)) (lf 3959840803) (lf 5704933395) (lf 25502392412)) (node (node (lf 118209782210711) (lf 109963645616186) (lf 118209782210711) (lf 118209782210711)) (lf 8389107757) (lf 136903762026649) (lf 3522835)) (node (lf 10671579287) (lf 5704818755) (lf 23891312676) (lf 3473749)) (node (lf 10994736874783114616866) (lf 58829979607107) (lf 69826438324327) (lf 3359103))))) (node (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (lf 129205167038635) (lf 129206509478091) (lf 69826438291535)) (node (node (lf 270353) (lf 12214255633) (lf 270353) (lf 270353)) (lf 3557187621) (lf 6107586579) (lf 17181941996)) (node (node (lf 13745439023113) (lf 128655343566906) (lf 13745439023113) (lf 13745439023113)) (lf 103916399665309) (lf 9150562459341049888920) (lf 3162391)) (node (lf 2214846489) (lf 97926090784102505085681668) (lf 1612349146650951718) (lf 3473751))) (node (node (node (lf 565253) (lf 14362001413) (lf 565253) (lf 565253)) (lf 12684992683) (lf 14027432139) (lf 140203773485263)) (node (node (lf 10403094675) (lf 16107315312) (lf 10403094675) (lf 10403094675)) (lf 34638307680295) (lf 1531274456545771540) (lf 17114710206)) (node (node (lf 50031738740763) (lf 126458065109076) (lf 50031738740763) (lf 50031738740763)) (lf 8523341871) (lf 51133398294605) (lf 3227943)) (node (lf 15235063971) (lf 56630687948871) (lf 16712081641) (lf 3506533))) (node (node (node (lf 7379382255801213173892) (lf 1187847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243495) (lf 7449731143) (lf 132507192107241)) (node (node (lf 117108257235091) (lf 131951596797976) (lf 117108257235091) (lf 117108257235091)) (lf 8120606745) (lf 1540282755446358086) (lf 3227907)) (node (node (lf 981886983818403986) (lf 136354072559706) (lf 981886983818403986) (lf 981886983818403986)) (lf 1144019321196298398) (lf 12913148743045081579550) (lf 3522875)) (node (lf 10847144907794593103878) (lf 8486466157489704943750) (lf 1071986469458690250) (lf 3408241))) (node (node (node (lf 253969) (lf 14630838362) (lf 253969) (lf 253969)) (lf 7583703085) (lf 14027448521) (lf 1859795)) (node (node (lf 47832446984211) (lf 102266795671606) (lf 47832446984211) (lf 47832446984211)) (lf 104466222637210) (lf 14564384969) (lf 3244301)) (node (node (lf 1302559) (lf 139654620758136) (lf 1302559) (lf 1302559)) (lf 13624713411) (lf 15772475619) (lf 3195211)) (node (lf 127555161342116) (lf 128107668971721) (lf 1135039063399170220) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 1187973) (lf 1335429) (lf 1335429)) (lf 129205167022243) (lf 120410416439491) (lf 132507192090855)) (node (node (lf 1319057) (lf 13422362641) (lf 1319057) (lf 1319057)) (lf 4094074917) (lf 14295916691) (lf 16980476092)) (node (node (lf 88520954912905) (lf 139650460008506) (lf 88520954912905) (lf 88520954912905)) (lf 139100905971885) (lf 52232909905947) (lf 3195163)) (node (lf 10805813401) (lf 117111747322053) (lf 1071984270166999238) (lf 3178845))) (node (node (node (lf 1613957) (lf 15435874309) (lf 1613957) (lf 1613957)) (lf 15906250925) (lf 15906513101) (lf 9372026984762366017742)) (node (node (lf 14161240211) (lf 16912621692) (lf 14161240211) (lf 14161240211)) (lf 12752183462) (lf 119311307530437) (lf 141304358969585)) (node (node (lf 102815008792731) (lf 138552693194836) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705567) (lf 68725718605853) (lf 3195179)) (node (lf 1351717) (lf 118210990497987) (lf 1925227) (lf 3424615))) (node (node (node (lf 368645) (lf 10201653272) (lf 368645) (lf 368645)) (lf 11879702695) (lf 16040730831) (lf 132507192074449)) (node (node (lf 117108525703317) (lf 100067638165556) (lf 117108525703317) (lf 117108525703317)) (lf 34638710399019) (lf 12617996332616565440534) (lf 3350935)) (node (node (lf 4093878299) (lf 131956831289446) (lf 4093878299) (lf 4093878299)) (lf 516145) (lf 17181638864) (lf 3359043)) (node (lf 12282355879) (lf 1477220814650114056) (lf 1071985919098699946) (lf 3506545))) (node (node (node (lf 1302673) (lf 16107044871) (lf 1302673) (lf 1302673)) (lf 3691421747) (lf 16174948557) (lf 141303956185305)) (node (node (lf 100615582834835) (lf 119858981978166) (lf 100615582834835) (lf 100615582834835)) (lf 4094124085) (lf 119311441666201) (lf 3162383)) (node (lf 4228112407) (lf 14161600707) (lf 15772442787) (lf 3178833)) (node (lf 127555161325704) (lf 8560226109437932765320) (lf 62129856929871) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 12214255621) (lf 1597575) (lf 1597575)) (lf 3288703019) (lf 1053955576194228418) (lf 140203907735783)) (node (node (lf 1543675923) (lf 14362001425) (lf 1543675923) (lf 1543675923)) (lf 12617949348) (lf 14698569923) (lf 210015244632126)) (node (node (lf 972861642219094152) (lf 126457259802696) (lf 972861642219094152) (lf 972861642219094152)) (lf 1135011022429913244) (lf 12765561280206010400794) (lf 3277089)) (node (lf 2885984291) (lf 954875284611965060) (lf 1071983720075411622) (lf 3277151))) (node (node (node (lf 581639) (lf 16107044869) (lf 581639) (lf 581639)) (lf 8707709976289488486564) (lf 5436465227) (lf 9372026984762097385646)) (node (node (lf 46731190509587) (lf 100065759117336) (lf 46731190509587) (lf 46731190509587)) (lf 104465886920854) (lf 972894631594852500) (lf 17249050873)) (node (node (lf 120409073885339) (lf 128657222615126) (lf 120409073885339) (lf 120409073885339)) (lf 105015911309471) (lf 12839492372788972978204) (lf 3424565)) (node (lf 11611185315) (lf 127008023060679) (lf 131407546245347) (lf 3391851))) (node (node (node (lf 9887797121271134814212) (lf 12483354682) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226795) (lf 1071971074416656582) (lf 141303419314385)) (node (node (lf 7822122132367603810436) (lf 117659824472116) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11584834534455803985946) (lf 118761685926038) (lf 3514795)) (node (node (lf 6241361941) (lf 131957099724906) (lf 6241361941) (lf 6241361941)) (lf 4765294659) (lf 1859683) (lf 3211591)) (node (lf 127005338427555) (lf 110514274869385) (lf 139104127639757) (lf 3473779))) (node (node (node (lf 1433735) (lf 16912449543) (lf 1433735) (lf 1433735)) (lf 3959873587) (lf 5839167571) (lf 16712007896)) (node (node (lf 118209782161559) (lf 136351656640566) (lf 118209782161559) (lf 118209782161559)) (lf 68723570860077) (lf 14564368537) (lf 3293455)) (node (lf 10805829787) (lf 8338874188302428700867) (lf 23891558436) (lf 3375445)) (node (lf 58827831894059) (lf 1663051) (lf 62129856897071) (lf 3473789)))) (node (node (node (node (lf 873787397950718084) (lf 13422362629) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 6241755211) (lf 140203907735727)) (node (node (lf 5570224147) (lf 15435874321) (lf 5570224147) (lf 5570224147)) (lf 103366241058964) (lf 51132995625029) (lf 141304358887615)) (node (node (lf 32437673631771) (lf 138551887888456) (lf 32437673631771) (lf 32437673631771)) (lf 4228341815) (lf 14698561690) (lf 3309861)) (node (lf 3422904355) (lf 47834058006599) (lf 136904835915977) (lf 3375461))) (node (node (node (lf 1630343) (lf 16912449541) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 5302214727) (lf 202317723713584)) (node (node (lf 46732801187861) (lf 117657945423896) (lf 46732801187861) (lf 46732801187861)) (lf 991287) (lf 118761551593620) (lf 3162371)) (node (node (lf 120409073868947) (lf 139652339056726) (lf 120409073868947) (lf 120409073868947)) (lf 140200551833775) (lf 69825364451407) (lf 3227961)) (node (lf 1368103) (lf 127008023109831) (lf 130307900137643) (lf 3211631))) (node (node (node (lf 1417373) (lf 14228185172) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 12396576851988690042896) (lf 811091)) (node (node (lf 47830836387863) (lf 131953475846196) (lf 47830836387863) (lf 47830836387863)) (lf 105016045559963) (lf 14564384981) (lf 3211529)) (node (node (lf 12684861595) (lf 136355548954736) (lf 12684861595) (lf 12684861595)) (lf 5570617411) (lf 811043) (lf 3408201)) (node (lf 15637733513) (lf 119310502125705) (lf 1135039063399416012) (lf 3375481))) (node (node (node (lf 1695919) (lf 10200743953) (lf 1695919) (lf 1695919)) (lf 3959840787) (lf 6107619411) (lf 25502392380)) (node (node (lf 6715326495144419672198) (lf 116560715481146) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8389107741) (lf 16711885001) (lf 3178773)) (node (lf 12819095707) (lf 46734412161093) (lf 1892455) (lf 3490133)) (node (lf 102816082665643) (lf 12175256455500821782594) (lf 61030076833871) (lf 3383707))))) (node (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (lf 102816082649251) (lf 120410282221763) (lf 69826438291503)) (node (node (lf 401425) (lf 12215001142) (lf 401425) (lf 401425)) (lf 3557187605) (lf 14430150867) (lf 140754468831420)) (node (node (lf 2214797333) (lf 131953878499386) (lf 2214797333) (lf 2214797333)) (lf 139100906021045) (lf 1794139) (lf 3227927)) (node (lf 10625473221738958618640) (lf 112713432342723) (lf 131407277777123) (lf 3490135))) (node (node (node (lf 1122437) (lf 14362386518) (lf 1122437) (lf 1122437)) (lf 15906218155) (lf 13758980293) (lf 140203773485231)) (node (node (lf 14161191059) (lf 16643981329) (lf 14161191059) (lf 14161191059)) (lf 11437260579116744491030) (lf 1531270608053633044) (lf 141304359002361)) (node (node (lf 50031738707987) (lf 128657088397396) (lf 50031738707987) (lf 50031738707987)) (lf 8523341855) (lf 68725718605909) (lf 3309863)) (node (lf 11476983971) (lf 98530627489893313900199942) (lf 16175145161) (lf 3539301))) (node (node (node (lf 237585) (lf 1105937) (lf 237585) (lf 237585)) (lf 7449468967) (lf 7449862223) (lf 141303419363565)) (node (node (lf 117108525670547) (lf 136349643374616) (lf 117108525670547) (lf 117108525670547)) (lf 991257) (lf 1540282755446358038) (lf 3260675)) (node (node (lf 1286173) (lf 138553095848026) (lf 1286173) (lf 1286173)) (lf 1144019321196232862) (lf 12913288357382577569822) (lf 3350935)) (node (lf 11745419427) (lf 1646665) (lf 1071986469458690218) (lf 3441009))) (node (node (node (lf 385041) (lf 15435874311) (lf 385041) (lf 385041)) (lf 16174686383) (lf 132505178595529) (lf 1851602)) (node (node (lf 47832447049751) (lf 109963377180726) (lf 47832447049751) (lf 47832447049751)) (lf 103366643761306) (lf 16711885015) (lf 3260685)) (node (node (lf 2214846491) (lf 139654889193596) (lf 2214846491) (lf 2214846491)) (lf 14161584323) (lf 15504007363) (lf 3244363)) (node (lf 1044931881714614408) (lf 128107132035209) (lf 1957999) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 10201636888) (lf 1597573) (lf 1597573)) (lf 837765199746654370) (lf 129207314800843) (lf 140203907735787)) (node (node (lf 1450129) (lf 13422960712) (lf 1450129) (lf 1450129)) (lf 3557072917) (lf 14698602707) (lf 2089087)) (node (node (lf 119307817394325) (lf 116561655005256) (lf 119307817394325) (lf 119307817394325)) (lf 139100905971869) (lf 50033349713947) (lf 3277083)) (node (lf 725166411895472272) (lf 918844288368394372) (lf 1071984270166999206) (lf 3195229))) (node (node (node (lf 73735) (lf 15436128358) (lf 73735) (lf 73735)) (lf 12684992677) (lf 15906480325) (lf 9372026984762366017710)) (node (node (lf 945840594210685075) (lf 17046683665) (lf 945840594210685075) (lf 945840594210685075)) (lf 12752183446) (lf 117112149942421) (lf 17249067257)) (node (node (lf 120407194837147) (lf 139652204838996) (lf 120407194837147) (lf 120407194837147)) (lf 69823216672815) (lf 68725718556749) (lf 3244331)) (node (lf 3557072931) (lf 127007083520195) (lf 1630363545429098570) (lf 3457383))) (node (node (node (lf 368669) (lf 12080021511) (lf 368669) (lf 368669)) (lf 12819243183) (lf 13893198023) (lf 141303419347177)) (node (node (lf 117110136316053) (lf 102266661453876) (lf 117110136316053) (lf 117110136316053)) (lf 33539064487979) (lf 119311441748167) (lf 3416479)) (node (node (lf 6241361947) (lf 136354877866086) (lf 6241361947) (lf 6241361947)) (lf 499761) (lf 14497218720) (lf 3391811)) (node (lf 15503581351) (lf 1477224663142154248) (lf 139104396091627) (lf 3359091))) (node (node (node (lf 1433745) (lf 16107233392) (lf 1433745) (lf 1433745)) (lf 3959857203) (lf 16174948553) (lf 140754200363224)) (node (node (lf 118207768879251) (lf 126456051843126) (lf 118207768879251) (lf 118207768879251)) (lf 4094124061) (lf 136903762043033) (lf 3211535)) (node (lf 6375596055) (lf 15235342531) (lf 1053968771877191842) (lf 3211601)) (node (lf 1400875) (lf 8560262138234951729288) (lf 62129856929839) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 12214902838) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 1053962173398212802) (lf 132507192058063)) (node (node (lf 1812111379) (lf 14362484822) (lf 1812111379) (lf 1812111379)) (lf 12617949332) (lf 14698569875) (lf 210015244501054)) (node (node (lf 972865490711134344) (lf 128656283091016) (lf 972865490711134344) (lf 972865490711134344)) (lf 1135011022429847708) (lf 12765570287405265141786) (lf 3178789)) (node (lf 3422855203) (lf 1630279) (lf 136905372803303) (lf 3318163))) (node (node (node (lf 1122439) (lf 16107217008) (lf 1122439) (lf 1122439)) (lf 1433647) (lf 5436465223) (lf 1974385)) (node (node (lf 46732801122323) (lf 102264782405656) (lf 46732801122323) (lf 46732801122323)) (lf 450613) (lf 118761551708308) (lf 17249050865)) (node (node (lf 102815008776339) (lf 131955757547606) (lf 102815008776339) (lf 102815008776339)) (lf 140200551866551) (lf 52232909938767) (lf 3522869)) (node (lf 12148056227) (lf 118211393151171) (lf 131407546245323) (lf 3441003))) (node (node (node (lf 1417361) (lf 13422362631) (lf 1417361) (lf 1417361)) (lf 16040452267) (lf 1712209) (lf 8892402629997261095088)) (node (node (lf 7822230220957683957892) (lf 119858847760436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11584825526706189451290) (lf 972895731106496662) (lf 3547567)) (node (node (lf 6241624093) (lf 136355146301546) (lf 6241624093) (lf 6241624093)) (lf 5033730115) (lf 843875) (lf 3227975)) (node (lf 127005875298467) (lf 128107132035271) (lf 139104127639725) (lf 3506547))) (node (node (node (lf 1695879) (lf 16912539772) (lf 1695879) (lf 1695879)) (lf 3691405347) (lf 6107603027) (lf 140754200363224)) (node (node (lf 100615985488019) (lf 138550679928886) (lf 100615985488019) (lf 100615985488019)) (lf 68723570860061) (lf 136903762026697) (lf 3326223)) (node (lf 10805829783) (lf 1613893) (lf 195719646969892) (lf 3391829)) (node (lf 58827831861283) (lf 58829979623499) (lf 69826572574799) (lf 3506557)))) (node (node (node (node (lf 73733) (lf 13422862408) (lf 73733) (lf 73733)) (lf 4094009381) (lf 5436448837) (lf 140203773485287)) (node (node (lf 5570256915) (lf 15436226662) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 51132995624981) (lf 17181958382)) (node (node (lf 50029859676187) (lf 139651399532616) (lf 50029859676187) (lf 50029859676187)) (lf 4228341791) (lf 14698496154) (lf 3326245)) (node (lf 6644129827) (lf 56630151028807) (lf 16712016103) (lf 3391845))) (node (node (node (lf 1122313) (lf 16912523388) (lf 1122313) (lf 1122313)) (lf 3154468903) (lf 6375989323) (lf 1657386792661942320)) (node (node (lf 83417800140907063963435012) (lf 119856968712216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120623129) (lf 1761367) (lf 3187075)) (node (node (lf 837756402579759250) (lf 126458467762266) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200551833759) (lf 69825364451359) (lf 3359035)) (node (lf 56628540137507) (lf 7896134315035445444742) (lf 131407411962059) (lf 3285391))) (node (node (node (lf 1679517) (lf 14362001415) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 12396716465226540220432) (lf 811059)) (node (node (lf 47832447000599) (lf 136351522422836) (lf 47832447000599) (lf 47832447000599)) (lf 103916399583387) (lf 119311441764553) (lf 3227913)) (node (node (lf 10805813397) (lf 138554572243056) (lf 10805813397) (lf 10805813397)) (lf 5570650179) (lf 7181492323) (lf 3457353)) (node (lf 15637815461) (lf 128107132035269) (lf 1135039063399415980) (lf 3408249))) (node (node (node (lf 927837191354318982) (lf 10201735192) (lf 927837191354318982) (lf 927837191354318982)) (lf 92484965266054652776169490) (lf 5839151171) (lf 208915598639164)) (node (node (lf 7895918115861830975622) (lf 117660227125306) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570810925) (lf 14564270233) (lf 3195157)) (node (lf 12819095703) (lf 5167980613) (lf 1612349146651181126) (lf 3359063)) (node (lf 129204361732267) (lf 12175328513094859710530) (lf 61030076833839) (lf 3408255))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1187845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204361715875) (lf 129206375243971) (lf 110620845065368920025317422)) (node (node (lf 663569) (lf 12482723857) (lf 663569) (lf 663569)) (lf 33538661834789) (lf 14698586323) (lf 17181941948)) (node (node (lf 119307280507029) (lf 136351925076026) (lf 119307280507029) (lf 119307280507029)) (lf 139100906021037) (lf 52233044189259) (lf 3277079)) (node (lf 10805829789) (lf 117111478853827) (lf 128108608643271) (lf 3359067))) (node (node (node (lf 1220741) (lf 14630469637) (lf 1220741) (lf 1220741)) (lf 11879686309) (lf 15906480331) (lf 140203773452495)) (node (node (lf 10403111059) (lf 16644186232) (lf 10403111059) (lf 10403111059)) (lf 105015642742935) (lf 12544200348022960848916) (lf 141304359002353)) (node (node (lf 10404224882845128286226) (lf 131955623329876) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823216705591) (lf 51133398294557) (lf 3326247)) (node (lf 15235080355) (lf 98531217785703672605851654) (lf 16712016073) (lf 3359079))) (node (node (node (lf 368657) (lf 1187975) (lf 368657) (lf 368657)) (lf 7449600047) (lf 14027448523) (lf 132507192107217)) (node (node (lf 117110136283283) (lf 138548666662936) (lf 117110136283283) (lf 117110136283283)) (lf 1405189058061565976) (lf 1540278906820018198) (lf 3293443)) (node (node (lf 2214830107) (lf 139652607492186) (lf 2214830107) (lf 2214830107)) (lf 1144019320927797406) (lf 12913288357382309134366) (lf 3522881)) (node (lf 12282290339) (lf 44535120453701) (lf 1071986469458493610) (lf 3457393))) (node (node (node (lf 647185) (lf 15436144742) (lf 647185) (lf 647185)) (lf 16174686381) (lf 16174948559) (lf 2039929)) (node (node (lf 84022336846697872777953286) (lf 116560447045686) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104466155389082) (lf 14564384921) (lf 3293453)) (node (lf 4228112411) (lf 15235326147) (lf 15504007331) (lf 3293515)) (node (lf 127554490237064) (lf 8560262142083443769540) (lf 62129856929895) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 12080021509) (lf 1204359) (lf 1204359)) (lf 1053937981860438178) (lf 129207314768067) (lf 132507192090831)) (node (node (lf 1712273) (lf 14227767313) (lf 1712273) (lf 1712273)) (lf 11363464594523139899412) (lf 14430134467) (lf 69826438225983)) (node (node (lf 720660063086346376) (lf 117661166649416) (lf 720660063086346376) (lf 720660063086346376)) (lf 851282596235411612) (lf 12765570287955625001034) (lf 3522847)) (node (lf 1335331) (lf 954873085387358340) (lf 1044962122311188646) (lf 3277149))) (node (node (node (lf 188423) (lf 15704342533) (lf 188423) (lf 188423)) (lf 15906218149) (lf 1062963875027697860) (lf 8855513644349823500462)) (node (node (lf 1220629) (lf 17046839422) (lf 1220629) (lf 1220629)) (lf 12282282134) (lf 119311307415701) (lf 17249067249)) (node (node (lf 102814874558611) (lf 119861129461846) (lf 102814874558611) (lf 102814874558611)) (lf 69823216672799) (lf 68725718556701) (lf 3309867)) (node (lf 3557138469) (lf 118211393167559) (lf 1630363545429098538) (lf 3506535))) (node (node (node (lf 630813) (lf 12080701492) (lf 630813) (lf 630813)) (lf 16040468655) (lf 16040714443) (lf 132507057856721)) (node (node (lf 117110136348821) (lf 109963242962996) (lf 117110136348821) (lf 117110136348821)) (lf 11584834534455804051498) (lf 118761685926086) (lf 3449251)) (node (node (lf 2214830101) (lf 138553901154406) (lf 2214830101) (lf 2214830101)) (lf 1441185969645944864) (lf 17181638816) (lf 3457347)) (node (lf 15503646887) (lf 1477224663142137864) (lf 132507057873101) (lf 3391859))) (node (node (node (lf 1695889) (lf 16643981319) (lf 1695889) (lf 1695889)) (lf 3557187619) (lf 8855378520966094717072) (lf 17181909224)) (node (node (lf 100615985504407) (lf 128655075131446) (lf 100615985504407) (lf 100615985504407)) (lf 8389107771) (lf 14564368585) (lf 3244303)) (node (lf 6375858207) (lf 14161633475) (lf 6644342821) (lf 3244369)) (node (lf 32438747504683) (lf 8560262142083443769480) (lf 69826572574823) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 12482723845) (lf 1597587) (lf 1597587)) (lf 4094009387) (lf 1679437) (lf 132507192058031)) (node (node (lf 3422724115) (lf 14630469649) (lf 3422724115) (lf 3422724115)) (lf 12148048020) (lf 8043744303020015894674) (lf 1720444884026638398)) (node (node (lf 972865490711117960) (lf 131954818023496) (lf 972865490711117960) (lf 972865490711117960)) (lf 1135011022027194524) (lf 120410684874907) (lf 3195173)) (node (lf 2886000675) (lf 47833655337027) (lf 132506789404873) (lf 3342687))) (node (node (node (lf 1237127) (lf 16643981317) (lf 1237127) (lf 1237127)) (lf 3288719403) (lf 6376005711) (lf 62129856716849)) (node (node (lf 46731190542357) (lf 109961363914776) (lf 46731190542357) (lf 46731190542357)) (lf 3691421721) (lf 972894631594852500) (lf 17249018097)) (node (node (lf 120407194820755) (lf 136353804124246) (lf 120407194820755) (lf 120407194820755)) (lf 140200551866543) (lf 69825364451415) (lf 3424567)) (node (lf 12148121765) (lf 127007486173379) (lf 131407546245291) (lf 3457387))) (node (node (node (lf 1679505) (lf 13422878792) (lf 1679505) (lf 1679505)) (lf 12819226791) (lf 62127843434569) (lf 9445818464106941382832)) (node (node (lf 1237015) (lf 126455917625396) (lf 1237015) (lf 1237015)) (lf 11584834533905444192282) (lf 118761685827734) (lf 3383707)) (node (node (lf 10805813403) (lf 138554169589866) (lf 10805813403) (lf 10805813403)) (lf 5570601027) (lf 876643) (lf 3342663)) (node (lf 127005875364007) (lf 114912455614601) (lf 139104396091597) (lf 3539315))) (node (node (node (lf 1433759) (lf 17046683655) (lf 1433759) (lf 1433759)) (lf 3691405331) (lf 5704933443) (lf 2072701)) (node (node (lf 118209782145171) (lf 139650191573046) (lf 118209782145171) (lf 118209782145171)) (lf 8389107765) (lf 119311307448473) (lf 3424531)) (node (lf 12819112095) (lf 4899512387) (lf 195719646969892) (lf 3424597)) (node (lf 10994520702001000833058) (lf 58829979639883) (lf 69826572574767) (lf 3539325)))) (node (node (node (node (lf 172037) (lf 14227767301) (lf 172037) (lf 172037)) (lf 11879686315) (lf 6241787981) (lf 131407411994831)) (node (node (lf 82814444134824463330082835) (lf 15704662122) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691405351) (lf 51132995510293) (lf 140754603065534)) (node (node (lf 32437539397651) (lf 117661971955796) (lf 32437539397651) (lf 32437539397651)) (lf 8523341883) (lf 120410617757850) (lf 3162407)) (node (lf 11208532131) (lf 56630687899719) (lf 15638257865) (lf 3424613))) (node (node (node (lf 9739988966106397196292) (lf 17046683653) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228243499) (lf 7449731147) (lf 1657386792661942320)) (node (node (lf 83418980732527781374738436) (lf 126454038577176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 434201) (lf 52232641470535) (lf 3195139)) (node (node (lf 981871590655615122) (lf 128657491050586) (lf 981871590655615122) (lf 981871590655615122)) (lf 860289795624386718) (lf 69825364418639) (lf 3391803)) (node (lf 56628540203047) (lf 8486430125394151096454) (lf 131407411962027) (lf 3342703))) (node (node (node (lf 1679533) (lf 14362402902) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 114912858317001) (lf 679987)) (node (node (lf 30238650327059) (lf 138550545711156) (lf 30238650327059) (lf 30238650327059)) (lf 105015911211163) (lf 136903762043093) (lf 3178765)) (node (node (lf 12684894365) (lf 139654083887216) (lf 12684894365) (lf 12684894365)) (lf 97322144410151951708749891) (lf 6913024067) (lf 3490121)) (node (lf 15637717129) (lf 128107668906181) (lf 1080994218401956012) (lf 3424633))) (node (node (node (lf 1187857) (lf 12080021521) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 5839151123) (lf 208915598639164)) (node (node (lf 7896026205551422750854) (lf 119859250413626) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723570810909) (lf 16711884953) (lf 3227925)) (node (lf 855771900802187414) (lf 5704851525) (lf 1612349146651181094) (lf 3408215)) (node (lf 102815948431523) (lf 12175328519692063703115) (lf 69826438324303) (lf 3441023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x259e15d82c11195 0xae444249698526 0x25b6066829692d7 0x13524b7c1b5052d) (w 0x7242c744d581e6 0x25ce36787f092e3 0x1bb403449758cf2 0x1afc3f486ec92ef)) (q (w 0x6fc4bcc00700d2 0x102c1b9497b837a 0x25fe1d984ce92fb 0x1a4a4c0c2f70cf5) (w 0x103428c4983864e 0x17542e98060930b 0x26263ed8668930f 0x6ac2b9498b8dae))) (q (q (w 0x1aec3f386de931b 0x2646003898f80a6 0x17224c9c0b50176 0x1a4cac569081e) (w 0x179c2bf46bb8d76 0x14c36086e0932f 0x182376c6ed0dc3 0x17142e58231084e)) (q (w 0x266e18489869333 0x263e00381af131d 0x1a4cec6d70ee5 0x158c332499f8d7e) (w 0x268e4ce877c9343 0x15c44d2c6d10f41 0x26a61ca8452934f 0x1a8a4d5c13b0a35)))) (q (q (q (w 0x2bc25149ad8672 0x26c63e487ac935f 0x25ee07280e312f5 0x26ce3ce87ef0fb9) (w 0x26d630c86a70d39 0x6a24dbc4270d05 0x89403049b98376 0x1aac34e49bb884e)) (q (w 0x26fe12d807c937b 0x1fac3d8c7fb0f61 0x270e2ab85ac9383 0x27160e4859d0b1d) (w 0x172a4e3c5570b5d 0x114403e49c98416 0x11444df49cb8c52 0x273611b81f6937f))) (q (q (w 0x273e24284df09a5 0x1b0435f8559000d 0x274e23a866093a3 0x1ab44eac4ff0ce1) (w 0x27662aa857293af 0x1e9a4edc37f0ae9 0x1adc33649dd8ff6 0x12924f0c59513bf)) (q (w 0xe8c26149e388ea 0xf2a4f2c47b0a6a 0x1f643aa49e7873e 0x27a61d9858e8eab) (w 0x1e044f5c7e10ffd 0x15f24f7c69913db 0x27c61d184c3088a 0x1cf23afc6d30ebd))))) (q (q (q (q (w 0x1f64391473d8dae 0x27ce2aa85748e47 0x1f124fac39d0af9 0x1f6a4fbc7df0fc2) (w 0x27ee2be89f993ba 0x1f6c4fec7fb0ff1 0x1dd2500c69313ff 0x1f243bc4a038fde)) (q (w 0x281e2528a058f42 0x1acc3384a098aea 0x1b4e369877a9417 0x1b5439a477b894a) (w 0x2836243851a8e6b 0x283e24284db09a5 0x19ca508c6cd0f51 0x13a43364a1389ca))) (q (q (w 0x8c00f89e2942b 0x137e26f867093c7 0x12c250bc7ef0fd9 0xbbc33e4a198712) (w 0x7c23984a49437 0x1f0431d4a1d8046 0xb8a50fc7f90dae 0x17d43484a21860a)) (q (w 0x130c22186909447 0x1c2e3f4870a944b 0x289e34a84450d25 0x1c22514c5a70ce5) (w 0x1b3c3ef47098fce 0x28ae1c584b08fbf 0x182516c3b309ad 0x1fbc3ce45d98bb2)))) (q (q (q (w 0x28c621c8690945f 0x19c2519c3950af9 0x95c03e4a3589ca 0x28de0e782ae84af) (w 0x1a4c51cc98b0ff1 0x28f61d9858a9477 0x195a51fc6270d39 0x73c2c64a4188a2)) (q (w 0x15542f7857e9487 0x291e2aa8580948b 0x17bc524c5550af9 0x1dda526c39f1497) (w 0x175c2ec4a4f92e6 0x8c01089f28bb3 0x294650389da93e7 0x1a42529c9fd0f35))) (q (q (w 0x27cc4154a558c06 0x296624684d294af 0x1bd252dc2f105a1 0x1e5c365c0690d96) (w 0x1e463f387908deb 0x19ea518c4371461 0xe7c2be4a5d85de 0x2002530c55d14bf)) (q (w 0x298e3d086930da2 0x19ca532c9dd0f35 0x1fec3be4a6789fe 0x29a63f087808efb) (w 0x1a52535c9ed0985 0x1fc44c04a6d8642 0x26f630689bc94df 0x19e4538c9fd0fd5)))))) (q (q (q (q (q (w 0x29d60dd82ae94e7 0x162a53bca1d1045 0xc843494a798ac6 0x29f650187dc94f7) (w 0x135a53fc1d5055d 0x1f8c3344a81875e 0x1d72368c75d0da2 0x1f7c334475d8f92)) (q (w 0x2a1651c86949507 0x1b34543c7dd0cd1 0x1294545c7751513 0x2a2e5458a1c951b) (w 0x79a547c1c7055d 0x2a2c40f4a91838a 0x2a4e4d986689517 0x243a54ac3b10b15))) (q (q (w 0x163254bc4fb09ca 0x7a254cc61703a6 0x16c1884a9b839e 0x10941c843118626) (w 0x1f9c3b0431386c6 0xfe41fa89908ec3 0x14442878121024a 0x1fb254ec1f103ea)) (q (w 0x2a8633c8a9f9512 0x15c4551c9750f3d 0x2a9e17b867c954b 0x1fd63fa86d30945) (w 0x1aea554c39f0985 0x281c2b846bb8d7a 0x15c2555c0b90d7b 0x2abe1bf8aad9526)))) (q (q (q (w 0x128a558c37f0ae1 0x229a559c4730172 0x1b7c0294ab58cd2 0xdfc2cf888c8dbf) (w 0x2ae60d589d8956f 0x23404485a503d5 0x2242d181ea9577 0x25b443e4abd811a)) (q (w 0x2afe16082c51102 0x1e9a560c2bb1109 0x2b0e2bf898b9316 0x224455e8abf114d) (w 0x15c455d888d06fe 0x1e740d5889f0aae 0x2af60dd8ac29577 0x29ea55fc8a703c2))) (q (q (w 0x169c0f54ac38bf2 0x2242562c08d0112 0x22341bf8ac789e2 0x6ec0f04ac5958a) (w 0x15c45628abe9593 0x1e740d5808d0112 0x155c55d88a30bce 0x3742634abb913e)) (q (w 0x23404481ea957f 0xaf443e4ac58356 0x2234558889109e6 0x1e742ab8ac50b3e) (w 0x1bb403442bd913a 0x1b041bc899e8ddb 0x1afe3f486be8d83 0x7824cfc0070e42))))) (q (q (q (q (w 0x22415e8885039e 0x22740d5889f011a 0x155c2b842bd9576 0x229c2ce81ea958b) (w 0x22455d889d057a 0x198215ec1ab011a 0x2bc14b4abb84e6 0x2b361c085709597)) (q (w 0xba433d4acf8aae 0x2b4e35a868295a3 0x15fa56ac37d0ae1 0xe7c2c04ad78bf2) (w 0x2a2654482bc95b3 0x22724b9c9730f3d 0x168c2ce88a3132e 0x2240f081eb0376))) (q (q (w 0x26743e64adb811a 0x267623a89d3094a 0x229a56ec9730cf5 0x1b343d48a8915b6) (w 0x227c2ab81ab057a 0x11cc1bf8a08857b 0x13c4446889115b7 0x17e42be4adf89f6)) (q (w 0x2b8e3cd857295c3 0x1d1a572c7f90dae 0x15b433246d58daa 0x2ac41bf8a068e8f) (w 0x2b9e3538682940f 0x2252574c5570ae5 0x164a56fc4e515be 0x2a4c2b94aeb83aa)))) (q (q (q (w 0x227c577c55715db 0x155c15e8ade95e3 0x11cc2514adf913e 0x2bc456f88a695e7) (w 0x2b6a56fc0af057a 0x179434e4adb8aae 0x2bd61b3866495e3 0x227c15e8adb158d)) (q (w 0x125409e4ac7911a 0x2bde2f4869095b7 0x2be604680891535 0x1282563c4fb158d) (w 0x2b444554afb88e6 0x1fc42a886b3052a 0x276c440879f0d9e 0x21f444688910172))) (q (q (w 0x22c27f84fb09e2 0xaf444f8557011e 0x1282563cac715be 0x2a407e4afd86fe) (w 0x1312054c06b108e 0x26945584aff81ba 0x2c0e2ab87e31603 0x2232582c77d0fb5)) (q (w 0x268c2504b0786fe 0x11cc1cf837f0986 0x1dfc3f787ce9347 0x5400b856c9613) (w 0x1b5c3e686609617 0x2c3e17582d0961b 0x6f62aa81bd0afd 0x1b5e36b87f914d9))))))) (q (q (q (q (q (q (w 0x1ffc588c7e10f55 0x1cde3f087369627 0x2bf2508ca110f9d 0x1a423bac6cd0eea) (w 0x1b3e3d586cf0ffe 0xb9a3d5ca390d21 0xdd41f445bf8b7e 0x2c5e5858664962b)) (q (w 0x15f24e4c56b1391 0x1eaa58cc5e70aba 0x29c434847ab8bde 0x2c76538867c9637) (w 0x1f0258fc0cd022d 0x1fe63fc8b218ff6 0x27743f54b238c72 0x1b343f68678964b))) (q (q (w 0x1fb6278866c8d9b 0x19c2593c2f10cf9 0x13e458f4b2989e2 0x16ba58fc08b0112) (w 0xfa44464b2b9382 0x2cbe242897e965b 0x2cc61ba81ab0ae9 0x1eb63e487ad0af9)) (q (w 0xe7c599c4c30f06 0x2c1e27e8b06966b 0x13cc59bc2c510f9 0x27ee4fd86689673) (w 0x1a259dc39f098d 0x2a2457446ef8dde 0x1dd43ee4a89913e 0x6424b47758cd2)))) (q (q (q (w 0x29ac3484497802a 0x2cfe2f7839f167b 0x187444f82bd15d1 0x2d0e1cf8a489683) (w 0x133a5a2c31f0d25 0x29f42504b47890a 0x1f243e34a7d8cd2 0x2d262f286928f8f)) (q (w 0x1f425a5c1c90b19 0x17bc330869113d6 0x26c43c149eb8aaa 0x2d3618c86928f07) (w 0x12a25a7c37f0791 0x17942e244a986fe 0x2d4e2aa8ab096a3 0x1f743cec7ef0f3a))) (q (q (w 0x187434e4b558cd2 0xee407d84d896af 0x13745974b59802e 0x2d6e5398692965f) (w 0x1a423d6c7ad1001 0x200e3c287991006 0x15c23cfc7e10f3d 0x1b343e14a05940a)) (q (w 0x25d43bb4b5d8c72 0x11cc4bac37f0942 0x195e35b865696bf 0x2d4a3bbc7e10eed) (w 0x12843bc87c90f42 0x15542b847a186fe 0xe541cf8b2c96c3 0xaca596c08f0112))))) (q (q (q (q (w 0x35c2634b63866a 0x1bc43de870696cb 0x1ee2383c06901ce 0xac25c47b98fce) (w 0x2c242614b67804e 0x5842ec4b098cc2 0x29942b84b69804e 0xd8c2094b6b8afa)) (q (w 0x269e4d387d296db 0x15f2375c7e70dd5 0x28461cf86611422 0x2dbe2aa85571291) (w 0x146c28e836f0825 0xdfc4d389d296e3 0x9b413588e2934f 0x2dce246851a93a7))) (q (q (w 0x1a825bac4e50cd9 0xcdc34f4b77867a 0xe412b4b798c36 0x1fec3e68aba84af) (w 0x1f3e3e786608f9b 0x240a55dc5a30cdd 0x5840694b7b85de 0xc3a5bec2970526)) (q (w 0x1a4a5bfc05d00be 0x260a5c0c65d0f5a 0x150434a4b839646 0x13225c3c32f170b) (w 0x2e261cf8669160a 0xd061a180770681 0x8c40ad89b700c1 0x1a1c50683438a32)))) (q (q (q (w 0x16c2ef4b8b890e 0x7541594b8d80ba 0x9cc19382d0971f 0x2e4e0e782aa9723) (w 0x176e2ed805f0bb9 0xb9c170815b1331 0x19ec50b87c28bbb 0x15542bf4b958c76)) (q (w 0x2e6623d8920972f 0x1e9a5cdc5e5172d 0x123433247a79642 0x6ac12f8ac89643) (w 0x2b262b9863b0afe 0x1a425cec20b05c1 0x169c50a4b9f8bf2 0x2e8630e86a2942b))) (q (q (w 0xfc25d1ca710cf5 0x37445c4ba58082 0x2ea60d282e0974f 0x3525d5c1a10371) (w 0x131206ac0a302b2 0x1d423c0c7e10f02 0xecc53c47518fd2 0x2eb61ca84d894f3)) (q (w 0x1f1235fc6bf000d 0x15c25d7c63b1506 0x11ec2614bb18cb6 0x1e543734bb38a6e) (w 0x158c2c946e780a6 0x2ede112820e976b 0xb82375c6eb00d1 0x17440304bb98406)))))) (q (q (q (q (q (w 0x11ec48f4bbb8b9e 0x1ece3f787b2977b 0x1cca5dfc5371241 0x10408b47338fc2) (w 0x2f0e27184ce9783 0x2f161d984e307cd 0x133a3dbc7c90f6d 0x10342294bc7891a)) (q (w 0x2f2e02083ee9793 0x164a5e6c3c70c71 0x17c18b4bcf8776 0x87e10f826897a3) (w 0x2db2189c02b0625 0x9c06a4b6d884a 0x6e601481b881ab 0xe321c9c02b0725))) (q (q (w 0xac1c8438d8056 0x9a604682688723 0x3f207fc03701fd 0xdc07d40fd806e) (w 0x26fe01d89be81f7 0x10a109c2131399 0x22c0c64043806a 0x34e01380d2831b)) (q (w 0x11ba068c02701a1 0xac1c7446f811e 0xefe01d83be871f 0xef21e0c03b0781) (w 0xec1e143bd8076 0x27362ce8af88787 0x2eaa10fc08d043d 0x7c05e4bab8442)))) (q (q (q (w 0x1176043845c817b 0x271200ec01d007d 0x21c22d403f8ace 0xe0e011838288b7) (w 0xea21d3c033074d 0xcc1d243a98066 0x70601881c0874b 0x39a0e1c0310385)) (q (w 0x840d840e7805e 0x2fe00f80be8363 0x272a041c0830309 0x159c54c41858076) (w 0x272e2f38a60938b 0x25ea54cc01316b1 0x15545b5497b805e 0x2dae2ab89a696b3))) (q (q (w 0x1a361c6c3000d 0x1b1c00346c58d8a 0x1e36480068d8f 0x14a364c6e500a5) (w 0x1ba402946e38dc6 0x1b96378806880a7 0x27a034c6f300d1 0x1bdc04f46e98df2)) (q (w 0x5c63878170813f 0xd7a13ec73104f9 0x1d341af46f18e96 0xd7e3a7835e8de7) (w 0x198237bc7d30cc1 0x1f5433046f98fa2 0x19863eb86608e1f 0x1e121afc7c906bd))))) (q (q (q (q (w 0x1d243a147318f32 0x1ba63a486e88e87 0x1e1a0b8c74902e1 0x1fec37847498ff6) (w 0x1cfe3f7873e8de3 0x1bca3a5c7ef0f11 0x1fbc3e746f38fde 0x27e3f0809e8e9b)) (q (w 0x1c0a37cc7e10df1 0x1f9c38f47038fce 0x1ca63f387288e3f 0x1c5a37ec7e90df9) (w 0x1fa439547178fd2 0x1d3e3f487628e57 0x1b723b1c7e90f19 0x1f6437f46dd8fb2))) (q (q (w 0x1c163ec87048dff 0x1cea38cc7d90e31 0x1f64361473b8fb2 0x1b163de86c48d87) (w 0x1b92364c7bd0d91 0x1e543b346e58f7a 0x1b1e3ca86c68ecf 0x1c9a034c79500d1)) (q (w 0x1d1438e47278e8a 0x1e3a280068e3b 0x6a029c74500a5 0x1d400d4037806e) (w 0xd601a801a80eb 0x6a01cc0390035 0x1c400d403b8076 0x1ce039801a80e3)))) (q (q (q (w 0x6a3a2c8450035 0x218c00d4785908e 0x1e26429801a8f0f 0x6a3c6c8670035) (w 0x213c00d47959096 0x1ef642b801a8f33 0x6a3e4c8690035 0x21c400d47cf90f2)) (q (w 0x1f4e43a801a8fa3 0x6a3eac8510035 0x217c00d47d790b6 0x6e436801a8fb3) (w 0x1f2007c00f00f9 0x4c03e40118022 0x204016801c8027 0x10e0128042803b))) (q (q (w 0x2eaa03ec249043d 0x9401a421f8052 0x9264048744806b 0x1e1a3a2c80b0f09) (w 0x20643c447859052 0x1e26416878c8f0f 0x1e623c6c80d0f29 0x20743de47959022)) (q (w 0x1ef641887c88f33 0x1f423e4c8410f9d 0x20f43e947cf9072 0x1f4e40a87d48fa3) (w 0x1f623eac8210fad 0x20d400d47d7904a 0x1f662478a988037 0x1f862e182250b95)))))))) (q (q (q (q (q (q (q (w 0x164a3f3c5c30bc6 0x4f23f4c03b0072 0x3dc15647ef80ba 0x202624586648ff7) (w 0x202e2b4856b0035 0x206645e80dd11d5 0x208633281a30525 0x1992414c5650b15)) (q (w 0x1992416c4890ad2 0x9c14b48318ad6 0xc9c34a483d8052 0x211e56287bc908b) (w 0x15c2425ca6d11c5 0x2b144ac484f96de 0x214e2f385ac90a3 0x215e4ac895f12a2))) (q (q (w 0x212c42dc31f0d29 0x217e2ae8ad69097 0x218e1058bbb0b89 0x6a20e9c1d30b25) (w 0x1772433c25504b2 0x7f42e345dd8416 0x21b6385897690d3 0x21c63ee85550e99)) (q (w 0x248a3b2c6c30ec9 0xe0425048758aaa 0xe9c003875690f3 0x1ff254cc0330876) (w 0x1ff442d4ad78e9a 0x21b643681269757 0x1d243d88a9d0b5d 0x2f4e136874c953b)))) (q (q (q (w 0x155c491861d1249 0x443c24bd58aaa 0x1e1644c8013001e 0x264244cc31b11ed) (w 0x13e43384bd7824a 0x2f6e2ca866e97b3 0x2f7619583290dd9 0x1b7a5efc4510779)) (q (w 0x48c4bc4be18ec2 0xab25f1c4830902 0x3cc2694be581e6 0x2fa624284e117cf) (w 0x2fae44d88650dd9 0x1b0a5f6c32b0d29 0x11e435d44838906 0x1d0c4024bef88ee))) (q (q (w 0x2fce2f4898297e3 0xff25fac52310f1 0x2d9c5c54bf78ab2 0x146a5b3c683090e) (w 0xd0e34386830686 0x2e2e009800f0071 0x13125fcc4730df1 0x8042e24bfb88e6)) (q (w 0xdfc2bc4bfd8ad6 0x300605a84a497ff 0x2552601c1190a35 0xdfc2524c058aae) (w 0x7541dd8b8a980f 0x2b8e5868ae29813 0x832605c4731275 0x11e435f4c0d834a))))) (q (q (q (q (w 0x156c4e84c0f88ee 0x30462aa89da93a3 0xf2a51ec5971479 0x17a446d4c1386fe) (w 0x17bc46b4c1591b2 0x155c46c4c1791b6 0x14fc5358a549833 0x307622184c29837)) (q (w 0x4a2512c53f1449 0x17e44a6470d8e1a 0x24c23f84c4983f 0x130c04d80e688ff) (w 0x443e7409b8992 0x14c4364878e9843 0x248c2f789269847 0x309e5388694984b))) (q (q (w 0x3c00980110f29 0xbcc33d4c299102 0xcac19489769857 0x30b600283a88657) (w 0x30be0ac80a301a1 0x1c4a618c1d70b25 0x106c28a4c338dca 0x116431c4c358a22)) (q (w 0xd841e8838c986f 0x30ee04a82d69873 0x130a61ec5550df1 0x1df43ac4c3f88e6) (w 0x310e53484ca9883 0x295223ec47d0985 0x1eb6301839d0f5a 0x2542619cc330105)))) (q (q (q (w 0xe5c23e4c458aaa 0x312623a84a0988f 0xe321e4cc410791 0x12c4620c363084a) (w 0x313613d82d09897 0x130a627c2f50cf9 0x25fa628c57d0cb6 0x14c3b8497f89c6)) (q (w 0x15743a64c5388b6 0x315e2f4869298ab 0x3166019802f098d 0x2b1262dc4850969) (w 0x17dc3494c5d86fe 0x1542630c32918bf 0x18fa631c08b011e 0x18e2632c087010a))) (q (q (w 0x269437b4c678f8e 0x31ae2ab86f898d3 0x31b65628a5315ed 0x2522637c76b08b5) (w 0x31c63488af70bde 0x31ce1b4844d0779 0x12d22a1c6f50a85 0x8c418746f5890e)) (q (w 0x31de359854e98eb 0x2fe0928121017d 0x143a63cc7430fed 0x2cf263dc7eb0e92) (w 0x7e259ec5f50736 0x1a1a63ec193042a 0x2840684c7f8d6a 0x320e23a85109903)))))) (q (q (q (q (q (w 0x222a642c53b0d21 0x321e0438081079e 0x3226013802b0975 0xda645c60b0b19) (w 0x265a646c0110026 0x73c0f349978aba 0x11040b78976991f 0x324e0bc80fa9923)) (q (w 0x18ea64ac6270d45 0x90c11d8a450f4e 0x86c37047a78bde 0x19ec3d38c9102aa) (w 0x27f43f986930cf2 0xf1c2b8879b134a 0x155431c863b08b2 0x12c210dc0330bde))) (q (q (w 0x223c2428c9789b6 0x1e7c2b88b5306ea 0x155463288930f8a 0x326e3708c909933) (w 0x8741be81550f4e 0x27cc33c867b0d26 0x285c4fe89d90ae2 0x1f143e187c10f3e)) (q (w 0x1f0601985ef0aaa 0x1fcc34983490cf5 0x27cc3cd89a513fa 0x17bc3e0863b0436) (w 0x86e1cf85ef1932 0x1e7c3e38bcd0ae1 0x86c34887ff1002 0x6c210dc5ef0aaa)))) (q (q (q (w 0x554373871b1302 0x319410e81910842 0x27cc52286790cf6 0x285c3e389d90ae2) (w 0x1ff4400879f1622 0x1c6e2f785550ffe 0x1f06220841d08b5 0x1fcc33c841f08b5)) (q (w 0x1dac3e08571134a 0x155463286390dd6 0xcc34987a702de 0x1c6c34884410436) (w 0xcc64d47c18bde 0xa8c1558882979b 0xe0c23c82a38df2 0x64418c87510d7e))) (q (q (w 0xa8a1c1c4210376 0xe0c3a983a5097e 0x10840aa821d179a 0x19e433d83530376) (w 0x27642b889f3148a 0x1f0c3cf8b11142e 0x86c22087c10f8a 0xc6434885550066)) (q (w 0x17bc38d86930f4e 0x19ec1a4863a8437 0x1ea45888a170f8a 0x1c6c349821b0afa) (w 0x1d3210dc5550bde 0x19ea151c55b04de 0x6b44c742fd85fa 0x156c13786f88707))))) (q (q (q (q (w 0x1c6e6348570897f 0x152a3a8c15f18ed 0x1d4403087a78856 0x1d4634186870462) (w 0xbec17c841f18a5 0x2eda3e0c67b0cf2 0x263e17182e504a6 0x31a611e819703ed)) (q (w 0xb9a63bc1730a99 0xb9264cc2e30446 0x11ec37c4c9b844a 0x327e3cf8570993b) (w 0xd841e14ca18fe2 0x3296099851e9947 0xc24030842d0d05 0xc340304ca7860e))) (q (q (w 0xe8c4bc4ca98616 0x1e0c2c04cab8742 0x33414a4cad898e 0x32c60d78ae8995f) (w 0x1a8262dc4db18b5 0xcfa659c18d02ee 0x15745994cb582f6 0x32e658687ea996f)) (q (w 0x32ee1c083791321 0x2afa65ec53714d9 0x153265fc70f0e62 0x2642660c5510cd6) (w 0x1292661c5590ab6 0xafc3c64cc58cb6 0x205615a8814998f 0x79c0f5824b04d1)))) (q (q (q (w 0x92e02c80250052 0x33262ac855b0d75 0x332e5f787150361 0x1e52666c4e51415) (w 0x126c3a64ccf8582 0x334e10485c499a3 0x2cf266aca9f0cf5 0x5445794b3d8a7e)) (q (w 0x107c57d415182aa 0x1aa434e441f883a 0x17d429f869699af 0x336e58687da99b3) (w 0xfea66ec39f157d 0x10fe21f8cdf86aa 0x12e2670c52d0cf1 0x2c142634ce3890e))) (q (q (w 0x33962108678960b 0x1baa673c44d0b25 0x17a44e34ce98bfe 0x1a54513854299d7) (w 0x33be1bc86c299db 0x130a678c59d0ce5 0x1a72679c53f0736 0x83c1724cf58d5e)) (q (w 0x14dc6138aa699ef 0xcdc1734c278a4a 0x96c1a34cf98412 0x70e39181c299f7) (w 0xb9a67ec4410af9 0x7342c84cff8412 0x340e19b82e09a03 0x341623a85250945))))))) (q (q (q (q (q (q (w 0x2042683c5250cf9 0x128240ac815107a 0xc1414c4d0986f2 0xdfc6628ab09a17) (w 0xf2c21a845c9a1b 0x11e43a64d0f879e 0xc741684d1184ee 0xcd43514d1384f6)) (q (w 0x3cc2738a589a2b 0x1a8c32486a09a2f 0x346e12682689a33 0x204268ec6230d45) (w 0x9c01482c1052e 0x2e4c68d81e09023 0x11cc2634d1f839e 0x323e2ce8c8e9a43))) (q (q (w 0x348e40a80250052 0x28bc2d38ab11039 0x2c69187890aaa 0x19ba40ec00d0012) (w 0x1aac1254d258d6e 0x13ec1f646ab8d42 0x131c1ca839f0f32 0x94006800b0012)) (q (w 0x170a015c4730056 0x92a693c40d0c1e 0x204441c881d1a4a 0xa9c27f81128497) (w 0x34a61cf8cac903b 0x3cc0dd882508e6 0x205415682ab01ae 0x168c68d4d2b8aaa)))) (q (q (q (w 0x9401481e103ce 0x9c012881d00b2 0x169c3cc4025902a 0x1e2401286ab1a56) (w 0x1e5415f880d1a46 0x344088839107a 0x20d2013c00b0012 0x1e240158a450b46)) (q (w 0x3cc0dd88251a46 0x205415682ab01ae 0x940058009001a 0x1ea43bf88111072) (w 0x331c01388410496 0x2c004883d0f2a 0x13e46444025801a 0x2441e8795198e))) (q (q (w 0x333a013c00d0016 0x1f5401387cf107a 0x340058009004a 0x2e35386a08013) (w 0x1bb2006c5370d29 0x1ab43384025864a 0x72014c4f1004f 0x14dc262402b8db2)) (q (w 0x92e06b8a7480b3 0x162355c5f90d25 0x86c00d405988f6 0x204629f8a54901b) (w 0x19f240ac0f90565 0x14e45fd481d8a56 0x48c18e8170904b 0x209606d882482e3))))) (q (q (q (q (w 0x136241ac27b059d 0x16645214839877e 0x21063238550907b 0x3f253ac53715ed) (w 0xbe433d4c8982f2 0x348e07c82ac998f 0x9b43e98b630f0d 0x2401c803704d6)) (q (w 0xe041bc83829a57 0x34b635486828707 0x34be2a083250d2d 0x261c18686b30d0d) (w 0x1a1a698c0090e8a 0x3243c64d338d52 0x34c43e782c5052a 0x243a28987061a))) (q (q (w 0x158c30e85929a63 0x34de2b18b209a6b 0x9a269cc15b0279 0x336c3344d3b8452) (w 0x1a4269ec55719b7 0x319c3f14d3f8a6e 0x3506216838c98cf 0x266a6a1c98b1395)) (q (w 0x244c3499b8012 0x26660048998930f 0x26ea030c00900c1 0x242ec49bb8012) (w 0x2df60048b7c8bb3 0x1fa25ddc0091775 0x2401d47e98012 0xe600480388077)))) (q (q (q (w 0xda03ac00900e9 0x2403840378012 0x1ce004807280e3 0x218a2eec0090bb9) (w 0x245c548638012 0x30260048c089717 0x1d421a1c0090685 0x2464647518012)) (q (w 0x32a60048ca8991b 0x11f2004c009194d 0x98c376447d86a6 0xa5c0528b7c994f) (w 0x351e2f388d89a8b 0xaac157817d01f9 0x4c007878c9a93 0x1b0a3c6c87d0022))) (q (q (w 0x15e26a5cd1104ea 0x1f4a6a6c0230042 0x2214008800f0026 0x35460e6858c9a9f) (w 0x354e23684ef0a95 0x35564c3830d0d0d 0x1a1c34183090bb1 0x59c0a6886c9aaf)) (q (w 0x4f20b3c5150a1e 0x55c09f486d82ae 0x120624084829ab3 0x120e4ee877d18a1) (w 0xd3c0a781050105 0x53e11d8c5e820b 0x8ee19b86250d45 0x182628c6cb0f7d)))))) (q (q (q (q (q (w 0xc0c0304c5f8462 0x35761498d5b8602 0xa5c149816118bd 0x357e10585c898bf) (w 0xb826b0c01701a5 0xbbc4714d63860a 0x359e39281c09acb 0x35a6047808b0a99)) (q (w 0x328e1f78ca307e1 0x12d2154c1bb0551 0x28407f4d6b819a 0x9f26b6c117022a) (w 0x35c156427d8d8a 0x35be4fe8a228d8b 0x20b4332848b0e89 0x11ec56b800c9ae3))) (q (q (w 0x35061b38d409ae7 0x147a6bac3670719 0xd9c1c84d778276 0x22ac10d88ae9af3) (w 0x35a26bdc6b30d5a 0x158c5634d7d89ca 0x35fe6be88951ad2 0x35fc44e8d7b18c5)) (q (w 0x23c04686569af7 0x16cc35b86588caf 0x35f444a8ac70cae 0x228c6b4808f011a) (w 0x11cc59a45b39af6 0x228c2d185b28caf 0x149433c45b39af6 0x2b1e53688848cb3)))) (q (q (q (w 0x229c2a982bd15d9 0x28c28d42bd8b66 0x22443c284b91af7 0x1aec36f852f0a56) (w 0x7840dd858106a6 0x6bc0d683750842 0x1bc33c8aed0ae2 0x1fc036806b100e)) (q (w 0x154c421808d0112 0x15ac3a280910cc6 0x1f7450b8a2f0ad2 0x227433487e31362) (w 0x6e42d988a70ac6 0x1ac02a806f1852 0x1e1202ac56b00da 0x31c28d88911a0a))) (q (q (w 0x1ac03780af0146 0x2bb2046c66300da 0x23414b8d7d8356 0x15ac3a2855300aa) (w 0x19a43ee8a030ad2 0x35d202ac5b3114e 0x14a433c408d89de 0x153402a82bc9aff)) (q (w 0x1d1202ac08b011e 0x2b7c2b585691af6 0x35ee33184b90962 0x22126c0c5cd15a5) (w 0x160455f81bb055e 0x223444a839f08f6 0x2842a984ef09b6 0x15a43a280c310fa))))) (q (q (q (q (w 0x1df43f189b10ad6 0x158c44e86690fb6 0x198c25884b915be 0x35ec3c285b3114e) (w 0x2b7e035806d00de 0x15d2046c057011a 0x2b124d9c6691366 0xdd433487dd145e)) (q (w 0x227c2d988a715be 0x21f41618c289af7 0x15ac3a280c3018e 0xd9c04684b51af6) (w 0x1b4035806f15be 0x2362d988a70cc6 0x229a087c0c1021d 0x220256fc5b31582))) (q (q (w 0xb14160887d021e 0x69c54485690e8a 0x22c0448adf055e 0x229c33487dd145e) (w 0xdb41e1410f8b66 0x22bc35485509103 0x22ac047808b00b2 0x29c28d405580aa)) (q (w 0x15a43a2878515bf 0x35c544856b00aa 0x1b403583e9021e 0x35e4331808f0112) (w 0x1df43ee8a2f00ae 0x23444a86690fb6 0x15ec44085b3114e 0x2ac4446405580de)))) (q (q (q (w 0x19a43ee8a2f00aa 0x229c04688910aa6 0x138c6b440558b66 0xdb41df405780aa) (w 0x43e2738b36811b 0x1bc02b808d099e 0x16cc453857b0cc6 0x2845be405580aa)) (q (w 0x158c15e4057852e 0x1566b48055113a 0x1b7c191832519d1 0x35a2046c6950d22) (w 0x2bdc3ff879f1512 0x274455842bd8b56 0x12942fa80b112ee 0x1fc40384750d22))) (q (q (w 0x1f745018a2f1086 0xdfc33487db13fa 0x16cc59087848b67 0x1ac0378323064a) (w 0x224434a805500da 0x138c26d887d111a 0x19a43ed89fd09ce 0x1b145fd45b39ad2)) (q (w 0x1f6c3be84ef1122 0x2e3a3a2c3190cd2 0x1543328d710152 0x2a4526889c8153) (w 0x199c3a2888d0a06 0x1f8c4d882bd113e 0x2a618c88950cd2 0x1294382847f01cd))))))))) (q (q (q (q (q (q (q (q (w 0x11cc5fd837f0dde 0x13cc44688911ade 0xc94054810109fa 0x16cc44a86950646) (w 0x280c421807f053a 0x1f6c3be89fd0fba 0x2b1c4518d690cd2 0x22bc33487db13fa)) (q (w 0x41431b83ce8153 0x129436c8711003a 0x15041bf84730dd6 0x13cc44a888d1122) (w 0x2cdc08084e709fa 0x280c421807f05d2 0x1b543f1875d0fba 0x23c2a686690fca))) (q (q (w 0x17dc34784450116 0x167433741058d16 0x16ce05c8a06857b 0xa6c31bc2c11851) (w 0x2bc036806b00de 0x1f7451785790356 0x103c28c46d98cd2 0xdfc36c8d0c8e23)) (q (w 0x1f745178a03111a 0x2cda36cc8a70cd2 0x153434086d909fa 0x22c04786b3114e) (w 0xc1431b46d998c6 0x1a2c0828b451112 0x19a43ed89fd0db2 0x1b403788af1146)))) (q (q (q (w 0x1aa435a80a900d6 0x41663186b3114e 0x224436cc4870cc9 0x1bc29b8785020a) (w 0x22bc02a806d00d6 0x229c35486b50152 0x2252054cc630d66 0x23c2a680a9021e)) (q (w 0x318c35988a70116 0x4162f48b448153 0x43e21b84450c71 0x1d1619186050d25) (w 0x210c03f881112ee 0xc8c19289769103 0x26aa44fc84300fe 0x27f451249ab892a))) (q (q (w 0x111460e4a258efa 0x36c2a084c4949b 0x1b2c3cb85449513 0x17dc19686928f2f) (w 0x273410d889c865b 0x22ac35688af139b 0x1adc4518ac78152 0x21f44b58b37114e)) (q (w 0x30761578346966f 0x318a6b8c1a505cd 0xc645a44b37966e 0x35e619a82ac9693) (w 0x131c05780d70221 0x22c0448b2d15e6 0x1f6c3be87dd1406 0x11cc53e40898cd2))))) (q (q (q (q (w 0x318c35688a7165b 0x22542738d689af7 0x360c5838d7a9b07 0x2adc57c4b07966e) (w 0x227255bc2bb110a 0xdd45838ab70112 0x11cc35688a71af6 0x2266318b371b06)) (q (w 0x153427e8b551119 0x1ab4453808b011e 0x18ea55bcc63166e 0x741e64b0784c6) (w 0x5b4260854508ae 0x1516130863a8983 0x35ee421807f0dd6 0x73c5a0cb410b25))) (q (q (w 0xe6c6bd80e5110a 0x1b7426084c3072a 0x2c1c36f86e30f22 0x40402a807f100e) (w 0x14b429784730d1a 0x1f1c3ee8a2f0a4a 0x1f6c3be87e30eba 0x153427e888d0cd2)) (q (w 0x228c0458089011e 0x360c35688a70d5e 0x318c05488ab166e 0x22221cdcab7113a) (w 0x394442833514ba 0x1e461308ca68983 0x329e421807f100e 0xaec44483351109)))) (q (q (q (w 0x1c4c041834f05de 0x13046538cc70d92 0x179452686a30632 0x40403f88070736) (w 0x285c296852f08e6 0x1b543ed877d0fba 0x228c04486690fca 0x360c35688a70d5e)) (q (w 0x318c05488ab166e 0x2d040e78ac08113 0x227404484c7072a 0x1f6c517877d156e) (w 0x11cc2a686690fba 0x318c35688a71b06 0x2cdc02a808f0116 0x2cdc2a08d8280ab))) (q (q (w 0x1532044c055115e 0x22c59b84ff011e 0x229c0448a848117 0x15445783250116) (w 0x14b41bd84a08113 0xe6e50b867a811f 0xbe466a44c18fba 0x1fc40386df1113)) (q (w 0x22c45380a91156 0x130617c84c0956f 0x2be255ac08b1569 0x228c15d88850b32) (w 0x2204349889d0bee 0x130437086eb113e 0x210c03f8807156e 0x1f6c51289fd0112)))))) (q (q (q (q (q (w 0x2a4455808b114e 0x22542398055115e 0x2ad459b8d6909ce 0x1fe297867c80ab) (w 0x23c02a408985f6 0x1f7450b80891406 0x22544468473156a 0x2cdc6b484e709fa)) (q (w 0x1dfa02ac0a91156 0x5ac262408b8d9a 0x2aa2403c6950983 0x35a2421c47b0a6e) (w 0x220602a88911672 0x2212446c9cd12d5 0x2c7c61482b5158e 0x1adc451888d10fa))) (q (q (w 0x1ac0378881114e 0x224405488ab00da 0x229a02acc6300aa 0x15445786ad1102) (w 0x1734341405598c6 0x1b61b483be80d7 0xba4037c1ab0525 0x173633d85730153)) (q (w 0xc9434a487d8aae 0x22161c08a7c9103 0x1a5a446cbb10941 0x28bc2b848919626) (w 0x22763ee88958aaa 0x2e5a44fc5571af9 0x228e30286930486 0x702453c74d0efd)))) (q (q (q (w 0x314430448ab933e 0x156c0c88572915f 0x267e0e382aa92d7 0x22365018a2f1119) (w 0x33524e6c48d09b1 0x28cc1f44ab585d2 0x2ade182868a9467 0x342560c2f10cf5)) (q (w 0x3cc15740d1802a 0x2be619a82aa958f 0xaaa58fca0315f5 0x445c54b37969a) (w 0x95e02a82569673 0x1fa25a0c1cf1299 0x15400780130022 0x2e2e0538c88969b))) (q (q (w 0x239254aca951699 0x4c3c44bb192ea 0x314602a8011001e 0x318e1f6844907e1) (w 0x1b2644c0a71925 0x944606406d889a 0x324e2b58d5e981b 0x32420e9c56703a5)) (q (w 0x15745704c918066 0x2a661ac8a9895c3 0x32aa5f5c82b17d5 0x841c14ca78066) (w 0x32ae32e8d4a8707 0x18ae315807b0c59 0x18b602a815900c1 0x2ce2427c5ab109d))))) (q (q (q (q (w 0x3e42694b3980aa 0x357e12c8b389a97 0x7a26b4c17d137d 0x10a41c84d7b849a) (w 0x1f426c1c3ed07de 0x1540088013001e 0x361e12d862e9b0b 0x1a726c4c6250d3d)) (q (w 0xcec6c44d8b8c46 0x36360b083169b13 0x2a926c7c1cb0555 0x364e2aa8d9186fe) (w 0xf4e1e983d7085d 0x351e46d8d4711ad 0x365602a800f1919 0x234446b8b53119d))) (q (q (w 0x1a846b4869c9b2f 0x29c09e4d9980aa 0x36760be833e9b37 0x232a6cfccb90cf1) (w 0x1e826d0c8cd04e6 0xe7c5ac4da388e6 0x23326d3c37f1b4b 0x285c52e4da990b6)) (q (w 0x36b6538885a9b57 0xfcc4e14daf94ba 0x2c6e58d86789b63 0x36ce3a687fd0d31) (w 0x133a6dac37f16b1 0x7240f34db789ca 0x36ee3bb8c489b73 0x2d146deca7114b9)))) (q (q (q (w 0x1faa6e0c8cd1b7f 0x86c46d46d78dae 0x1b5e36b86789b87 0x21b60bc80a710d9) (w 0xa926e2c0e900e1 0x1b02152c32704e6 0x1ddc57d46c184f6 0x6ec5cb4dc78fe2)) (q (w 0x372e30c869c9b93 0x373619e833b1851 0x146a438c8710cd1 0x17e446c4dcf82f6) (w 0x374e1d784ce9ba3 0x23326eac13305c9 0x14f42984dd785de 0x1b24370878f12ee))) (q (q (w 0x15cc56a8155043a 0x155c33d86790c02 0x1e3e05889d08a63 0x366a6ecc15d0319) (w 0x18a43514d9b82f2 0x377600b80fc9bb7 0x1dc03d8ddf877a 0x27a62cf89e89bc3)) (q (w 0x1afc059811f0dd1 0x16742c6411f8dc2 0x184096851a8dd3 0x13226f1c0550812) (w 0x1e0e1cf89cb0f06 0x379602a8d550d05 0x171c2b582530419 0x4c3c34de78b86))))))) (q (q (q (q (q (q (w 0x1e1e02a8011001e 0x17242e182550419 0x17bc4488a449bd3 0x1a5c5898b969123) (w 0x12e4277838c8d2f 0xf242634deb896a 0xb8412a86a28793 0x123428c4ded866e)) (q (w 0x16326f8c44f1bdf 0x154157858f1ad2 0x191632288409ad3 0x124c03084050a31) (w 0x261c2e2484180aa 0x8bc14d4df380aa 0x356a6fbc2311beb 0xc844af4d5b80aa))) (q (q (w 0x198c21684b89bf3 0x37f66af82b29bf7 0x308602a80131841 0x37fe2b385650f9d) (w 0x122c14b81b5006d 0x138425b4e018912 0x1642702c4851c07 0x3c00980110076)) (q (w 0x1642703c0551672 0x165c30a8e098762 0x266e02a899a9c17 0x26624c3c055130d) (w 0x154030499980aa 0x26fe02a89be80c3 0x26ea021c0550085 0x1540c249bb80aa)))) (q (q (q (w 0x176602a85d8830b 0x2eea5b4c05516d1 0x1540094bbb80aa 0x3e02a800e8027) (w 0x1772008c0550021 0x15443145dd80aa 0x302602a8c0890c7 0xd0a5b3c05516cd)) (q (w 0x1543a8434380aa 0x323602a8c8c8ea3 0x22654c0551951 0x1546ab400980aa) (w 0x355602a8d549aaf 0x317a6aec0551ab9 0x198c4bf405580aa 0x183c308800e98bf))) (q (q (w 0x27fe4ff8b449c1b 0x2cd2707c5e914c5 0x3347004e118a6e 0x1f5c0e382af1a92) (w 0x384e242848b0912 0x384c70ac2c111a5 0xaec4744e13890a 0x384e2428e131c2f)) (q (w 0x155c595cb2b0cf5 0x355e35a8d569c33 0x178a70dc3750975 0x17144cd8231084e) (w 0x1bb270ec6631392 0xc1c0304e1f87ea 0xa62711c3091c43 0x194c2a74e25819e))))) (q (q (q (q (w 0x389e314869e8ca7 0x3352714c2070021 0xb342d74e2b85de 0x1ffc3fe87b30df2) (w 0x16345ef858e9c5b 0x1a0c2eb8ca897bf 0x6d41494e2f8d0e 0x24d42f789309c63)) (q (w 0x17e4367885e9c67 0xbd417989908d9f 0xb5c169827904f6 0xcf4077817e9323) (w 0xcec6ed4e358312 0x35240e380389c6f 0x38ee16288c09c73 0x38f616282bb1165))) (q (q (w 0x38fe2d384f50ce5 0x2ee2720c6a90d41 0x12543c44bb9860e 0x1f846064e438926) (w 0x182722c6630b96 0x391e28c81330812 0x146a724c487141a 0x14942894e479c8e)) (q (w 0x392e06482948a27 0x2c162398b050cd1 0x1952674c60119d1 0x123c26c4e4d84ca) (w 0x189c3148d949c9f 0x394e19d82aa9ca3 0xef272ac4f30969 0x159401b4e578892)))) (q (q (q (w 0x11bc2a64e598ace 0x9a20aec05d02ba 0x396e0f481e7044e 0x13621a8c35107f9) (w 0x1362604c1d71812 0x381c5a685870cc6 0x3c00887d68b0f 0x57c0c64e5d8026)) (q (w 0x443138bce9cbf 0xea730c1d50ace 0x398e1dc83bb001e 0x1c2732c40f1bd1) (w 0x162472784d90922 0x393e07c833d171e 0x3652733c7190dc5 0x3652734c6150c2e))) (q (q (w 0x1362735c6210c3e 0x1f22736c0f70922 0x3962737c00f0026 0xee42c94e7181ee) (w 0x205619e88149ce7 0x170a73ac3b90075 0x3bc1584e77881e 0x38263138e089cf3)) (q (w 0x41c2584e7b8b3e 0x72c15841078972 0x374e26e8dd29cfb 0x1a8434e833d137d) (w 0x39fe07984e709ae 0x2b0463ccc7905a1 0xcf43514e8185e2 0x3a163538e2e9d07)))))) (q (q (q (q (q (w 0x239c70980cd1c05 0x2f5a701c37506fe 0x380c4654bd78242 0x3812701c2c11c7a) (w 0x6dc14d4e05819a 0x3a262708d6a9d0f 0x1b0a745c27b1619 0x6d46dc4e8d84f6)) (q (w 0x128423a892e9b73 0x447374e8f95f6 0x3a463d987a89cdf 0x24f2388c4930e21) (w 0x1c6a749c94f0a4a 0x356c6ea4e958aae 0x18ac2068c929bab 0x152c0bb869b0022))) (q (q (w 0xe4274bc25b0a9a 0x169c35c4e99890e 0x3a6428d82db0d16 0x2e5274cc4010032) (w 0x256c4b082f70bce 0x3a6e46e894d12aa 0x3a6a74ec2bb1195 0x68c119825f12ce)) (q (w 0x376431680cd0ace 0x1bd416f86650a9a 0xe34506848709de 0x100420684470626) (w 0x3a6e19a80790032 0xe3c21483d108a5 0x3a7e28c84870722 0x3a6e00c869b1d36)))) (q (q (q (w 0x152a74ece9d11b9 0x16a4750c3dd07be 0xc4a74dce9b147e 0x3a6c16d851d141a) (w 0x147416d868a9d37 0x3a96711868a9d47 0x3a5a751cea30802 0x10a474f83df0b36)) (q (w 0x3a6c1c88313071e 0x35d274bc0191d46 0x146433284010b4e 0x3a8c74d8e97090e) (w 0x3a6e56289329d2f 0x152a753caef12ad 0xf7c2148ea30d72 0x3a5c00c838f0722))) (q (q (w 0x3aa62b386649d47 0x3a8c755c4870a31 0xf7c74c854a9d47 0x3a8c2008447071a) (w 0x114a74cce970032 0xf442cd8c930c56 0xe44189838f0852 0x3a5e74c8e970032)) (q (w 0x3a8e4a5839f122d 0x254c75185f9196d 0x32de49a895f1296 0x146420085a70719) (w 0x3a6474b84870032 0x3a7c324854a9d2f 0xe44214838f07be 0x3a6600c8e970626))))) (q (q (q (q (w 0x152a74fc6691299 0x307c4aa4ead8d5e 0x1aac529884e983f 0xe32529c955129a) (w 0x14642008eaf8b4a 0x3a5c74c84870032 0x3a6609e851c9d2f 0x541c8831300ba)) (q (w 0x3ac674b80790032 0x3ace47e847311f5 0x3ad649384731269 0x233a75bc55d0afd) (w 0x235c46988d91396 0x3aee00c838c9d73 0x296a75ecac512ad 0xf7c25a4ebf84da))) (q (q (w 0x4f40ac8ebb1d83 0x5428c8a0d0802 0x3ac42438e9700f2 0x254456c891c9d2f) (w 0x56409e4ad99276 0x3aee10d89049d63 0x3b0e03c807b0689 0x3b1619e833b0021)) (q (w 0x3a62763c17b0a39 0x294c4b14e99802a 0x3a62764cb6f1366 0xe441898ec700ba) (w 0x94c2e24e998032 0xb0c45a4ecb84b6 0x169c7644ecd920e 0xcdc0d481d30356)))) (q (q (q (w 0x198c008825704b6 0x147428c813905be 0x23da764cc930632 0xae44624ecf8576) (w 0x3b4e71e88f31da3 0xc4c1c783d11d91 0x3a6474b801906ea 0xcdc19c80109d33)) (q (w 0x3b5610281a89d93 0x3b2a76bcec10719 0x31b44ae4ed98ad6 0x3b760bd8a0c9db7) (w 0x253c49c8d4312b9 0x1e0a76fc91b12ae 0xaec47a478381ba 0x121c5b685189dc3))) (q (q (w 0x4476c8e971d32 0x3a5e74b8e991dba 0x3a661e88361071d 0x3b6602e805f0629) (w 0x3b8e1ee84290725 0xe3c1c980170fdd 0x3b9610d895a8727 0x246a773c97314b9)) (q (w 0x3bae4958ee99562 0x3bb6249849500e5 0x3ac2777c7f314b9 0x3bb428c4ef18146) (w 0x366a779c3131d2e 0x2a4c4284ef582b6 0x1fbc1c84ef792c6 0x1d23f7c013001e)))))))) (q (q (q (q (q (q (q (w 0x146477cc493092a 0x1e6c4ee89ca9df7 0x214449d8951123a 0x23ca77ec95912be) (w 0x308277fc2c1056a 0x26943f186690b4e 0x4c007838f108e 0xc4c76383751df6)) (q (w 0x3c062d2838e908f 0x3c0e01b8039055d 0x211a57ac49315e9 0x3b5a423ce971de6) (w 0x121c28c842506c6 0x3b5e506817b1de2 0x17e44a74ef3908e 0xd841de4f0592ae))) (q (q (w 0x3dc1da803a9e0f 0x3c262698b471b2a 0x23726e8cdd111ad 0x3c2e48389611582) (w 0x1462786c4db1e11 0xd8c03a4f0f9882 0x4ec1b1c51916da 0x121c7798e97141a)) (q (w 0x1ec19f4847908e 0x157456b86aa9de7 0x2c3e1368b0e9e23 0x248c45c8783124d) (w 0x249448f88e7121a 0x3c4e5898ae08f07 0x24dc4a686ab073e 0x3c564b189551232)))) (q (q (q (w 0x2cca78bc057055d 0xe7c239855d0bce 0x24744af893b12a2 0x3a8c2654f1992b2) (w 0x9b41684f1b926a 0x241278ec90711ba 0x238278fc9010bde 0x12546bb4c15982a)) (q (w 0xd8e4d583629aef 0x3c863e78a850f91 0x379a791cb130d55 0x37a2434c25b10d2) (w 0x147c1c8866300be 0x3bec18987ef0026 0x1fbe1898ec710d2 0x258c4b08ee51299))) (q (q (w 0x379e157834090d3 0x146c6208ef11d81 0x1fba6f4c4870a32 0x1fbe74b88471dae) (w 0x5ec03884950a35 0x198c16f85c89d83 0x18ca76bc5190a3a 0x3b5a2cdc5a10b36)) (q (w 0x3b5e3f788470626 0x1a7415d86ad0f9d 0xcd46a786d90b7a 0x1d476e84870a32) (w 0x1fbc4d5871100e6 0x308236cce97108e 0xc642f2859b1476 0x166e3e4807300ea))))) (q (q (q (q (w 0x314410d85a50035 0x1f242cd85c50ac6 0x31043458d850db2 0x1cc03a820305b6) (w 0x26ac7248a0d0a32 0x1fbc4238e970e22 0x166e76b8edd090e 0x24da36cc2b511b5)) (q (w 0x1f8c334892915f6 0x1fbe3d189a50da6 0x1c2423cd9b0a41 0x2b40384e979062) (w 0x1ca76bc17d02f6 0x96c34e4edd8352 0x253c4e5895c9dcb 0x3c964ab891b1272))) (q (q (w 0x248a75cceb911b5 0x3c9e492892d0d56 0x3ca649584731271 0x2c9e4838b2711b9) (w 0x1482795c17d1b29 0x10343194f2d85be 0x2f263118bc89e5f 0x237c47a82b7118d)) (q (w 0x2f1c4df869c856f 0x2cb456289549e63 0x249274dc7ef1d36 0x1fbe3f78e9b158a) (w 0x254a67bc33119ed 0x252274dc94b0bf2 0x3a6e74d85ef0bd2 0x14646f4807916d9)))) (q (q (q (w 0x3cd6007813c9e67 0x2d1279bc31f1205 0x136c52c4f398bf2 0x146479983129e77) (w 0xaec77f88ca9e67 0x323459c82b29e7b 0x31dc09e4f3f801e 0x7446ca4c778a3a)) (q (w 0x3d0615682ab006e 0x3682780c4871e01 0x2aa448d4da193a6 0x1c27a1c939129e) (w 0x15ac01b4f4597fa 0x2d127a3c66501ee 0x3d140304f499626 0x3c3a7a2c12d026e))) (q (q (w 0x8042e44f4b8b4a 0x38a42e24f4d8ad6 0xbc416a4f4f8ad6 0x3d4e19088e29ea3) (w 0x3a727aac4730e35 0x86c4784e9d9dfe 0x15440b9818c9eaf 0x6dc1494f598d72)) (q (w 0x18a40e685929eb7 0x3d7e6c78f3e9ebb 0xc4c02e83df18ed 0x12541c8838f1dc6) (w 0x4dc0384c77890e 0x3d8e03b86329ec3 0x31427b2c1b30351 0x3d3c0394f6796c2)))))) (q (q (q (q (q (w 0x3dae0e281a89ed3 0x1ca549ca931ecd 0x39ba7b3c1fd1ed6 0x36146288011101a) (w 0x31166228570901b 0x37a2406c00f1019 0xf74189854d02e6 0x3c3c28c851b07be)) (q (w 0x170c12a85c89ed7 0x31de63b8f6a84ab 0xda7b5c59f071d 0x9cc3a64f6d8142) (w 0x3dc613988f29edf 0x3dce546815314f9 0x3bb2733ce670361 0x7441594f7590ce))) (q (q (w 0x239455488ec83a3 0xb4411f81f89eef 0x11fc05e42d585aa 0x23c47518abe9ef3) (w 0x2bfc45f4f7b9186 0x3b743194f7d9262 0x135a76ec5c51abe 0x3bd6246851b1dea)) (q (w 0x12d27bfc2c111c1 0x5cc2a84f818196 0x192432585509f07 0x28347a281731f0b) (w 0x3e0e7c1851c9f0f 0x2592605cc0b1259 0x24027c4c90b14ba 0xc7c78a4f8b863e)))) (q (q (q (w 0x22644854f8d920e 0x1f2e3af87ca9133 0x235a7c7c0a7006d 0x35aa7c8c9011582) (w 0xc7c47c4f9389e6 0x17e44fc8a5e9f2b 0x1e2e3c585329f2f 0x3e6617782f71199)) (q (w 0x2d127cdc5ef1689 0x286a7ceca1b14e2 0x1ab43504dad9b5a 0x3e8624a85189f3f) (w 0x24b27d1c0791de1 0x169c1c74f199e32 0x3e9e0eb82aa9f4b 0x20327d4c79f1589))) (q (q (w 0x3eae039807500e2 0x1d42e182550c65 0xc8478a4fad9926 0x3b540084f1591e6) (w 0xf261cf83c89dab 0x1f5408980af1519 0x9546498c8d1842 0x2e5c74f4c8d9792)) (q (w 0x1e6c4d289dd0fc6 0x9a40f081bb0ae2 0x2dbc2f286631eea 0x3bb477d862e84d3) (w 0x6346468269036a 0x198c23881390d46 0x35dc28c851d0a9a 0x3b540e2880c84d3))))) (q (q (q (q (w 0x3a7e09c851c991b 0x114c64686630a31 0x3eac64981b50c56 0x3b8c6bb837504d2) (w 0x17c02e8ab71d32 0x3a7c1c783e10722 0x9a663b859b0626 0x23ca1c8cd710555)) (q (w 0x228c3764c8d8642 0xe3c2d282689ae3 0x2a4e0388a9284d3 0x3bb63e7807300ea) (w 0x9a27d7cadd109d 0xe3c2d3838f0b3e 0x440e28ed484d3 0x19a42ae8f969dab))) (q (q (w 0x253c49c89571236 0xe3a7cbc96112ca 0xd8a134c26907be 0x184170820303fe) (w 0x7821c7c38b1ab6 0x6d400881c504ca 0x12d4067838e9f63 0x9a42438f0f090e)) (q (w 0x3c3a1c7c59b18ee 0x9a4243838f07be 0xe3e10582e684d3 0x16ba1efc6631da9) (w 0xb7428e4ed58f66 0x3ece19088ec85bb 0x25926fccdf911e1 0x3daa7dac95d0bd2)))) (q (q (q (w 0xbdc7d74f6b890e 0x2ab44b088dd12aa 0x1f3a7dbc37516de 0x324c12a8bc91526) (w 0x125433183751f6e 0x97212ac4870626 0xf7c10281c503ba 0x18ac74f8453101a)) (q (w 0x166c12a8fab1f5a 0x1254331826918ee 0x121c74c83131dc6 0x1f3a12acf011ed6) (w 0x34b412a4a93999e 0x7740ec825c9793 0x114c1ef8011043e 0x2a4c5e4862b1d3e))) (q (q (w 0x3b8c24a82690b36 0x31dc2438e990626 0xb742e443df9ed6 0x121c189866307be) (w 0x355c63b82550d16 0x121c7d28c7704aa 0xb760ff81a884ab 0xf7e57b85e9143d)) (q (w 0x95463b8ea906c5 0x158c12a8664943f 0xc1c3454a1f943e 0x2a4e12a8c771c8e) (w 0x146c212813300c1 0xd8c63b4bc98a32 0x3ebc4b0436384aa 0x69c0f04e9992aa))))))) (q (q (q (q (q (q (w 0x6cc2d483e10cca 0x2f240ff82e10452 0xf8674d86908453 0x166c50f822906c5) (w 0x3d2a114cc7704aa 0x972114c22904aa 0x18dc6104363838a 0x3eaa11dc1390476)) (q (w 0x8b411d8edd0ad6 0xb8410181391356 0x109420682031d5e 0x146428d8e471526) (w 0x95463b82690b36 0x3c3a114c229143e 0x2bd411482550b4e 0x8ee2398aa88453))) (q (q (w 0x95634583891c41 0x255a134c6530a99 0x86c6fc459b8aae 0x241c1788e988ca7) (w 0x135a50fc8dd12c2 0x238a549c03b006e 0x240c48589011586 0x2bd618f88989587)) (q (w 0x237263bc1750a9d 0x139c3ec4e2185ee 0x4e42904eaf899e 0x255276ec4930026) (w 0x1cb2771c94d15c2 0x102c0094f018d86 0x3dae20580749e97 0x20e2599c5f91665)))) (q (q (q (w 0x136241cc0131b2a 0x18446694fa580da 0xc642f28a0099a7 0x2cee2398b3a9403) (w 0x153a610c00f1841 0x14621f1c55107c6 0x10140304fad87e6 0x3ede28d85190266)) (q (w 0x3eb42d64fb98926 0xdce1d583729f77 0x1f3a7dec7670e5d 0xcc40084fbf892a) (w 0xe7c49c4fc18666 0x3dac77d4fc39236 0x323664689629ed7 0x1ae42a584fd1eb1))) (q (q (w 0x3f1674d86929eb3 0x3eca7accf590a39 0x1a543488df90bde 0x14742dd82e49f8f) (w 0x82c18c8f209f93 0x147c24982e505c6 0x16ee17285bb1aee 0x3e4a195c74f0655)) (q (w 0x107422e4d77890e 0x2d4222ec3cb079a 0x1ffc167869303da 0x1dc422e4b518e82) (w 0x4c428d445d8d96 0x121c06784b89e43 0x13641ec84d29f97 0x1f145888ae09f9b))))) (q (q (q (q (w 0x15f27e7c10f0882 0x3ac01b455f8abe 0x123427184d09fa3 0x14bc29686de89a3) (w 0x3f563db88009fa7 0x2b0a7ebc07916e1 0x2d144664ac3968a 0x3f6e5a288fa9fb3)) (q (w 0x24127eec0c719c5 0x254a7efc95d1b7e 0xe6a7f0c94b10be 0x14621cdc7fd1c5a) (w 0x38b63d98db19b62 0x3f8e23684e30a95 0x5cc7f2c1570319 0x3fa621682289fcf))) (q (q (w 0x21f65178a1710f9 0x87421081551799 0x19ec57088a30d56 0x27f4574884f0cf2) (w 0x1f6c5178a171362 0x337a5e6c7dd0fc6 0x8740aa843b17c2 0x213c33d89c30842)) (q (w 0x1ffc3cf8b1b15d2 0x1a443fe87b3142e 0x3fae21e8cde97c3 0x19f27f6c6b51c5d) (w 0x1b847f7c52f02a2 0x927f8c54112ee 0xdd42b840258112 0x121c27784b09fe7)))) (q (q (q (w 0x1fe17f807e9feb 0x16027fbc409085d 0x2d827fcc0330062 0x339650b8a2f19ca) (w 0x1827fdc5cf1fed 0x2b344954ffd8406 0x285c67280249fff 0xb840998ffca003)) (q (w 0x400e6ad8ffd85c6 0x1a2a627c52f189d 0x10d42be50059952 0x338c7a28eb0a00f) (w 0x3ac650687111fba 0x1827a2c27b194d 0x103c1b94fdd9f96 0xcc461043738ad2))) (q (q (w 0xe8c2be50098666 0xc8c012500b8c06 0x17762b585dc804b 0x10343078f2d0b8d) (w 0x3cb619983311842 0x17743e785691ced 0x403609c8a0c9cef 0x39dc30786111842)) (q (w 0x3cb62438f2d1356 0x3b8a807c3951dc5 0x20dc5f086911626 0x25344aa85f9114a) (w 0x16ee6ad85baa023 0x404e10181b70465 0x3b0401b80391839 0x26ac172820b04a6)))))) (q (q (q (q (q (w 0x404c03081330e22 0x404a60ed0031ab6 0x3572809c30104ce 0x3fea0eecc1d03ba) (w 0x8a40ee8c1d88d6 0x3fee16088d083bb 0x40562b58cd30021 0x6cc0d481c71e79)) (q (w 0x26544d58ccf0ad6 0x28042e24f3d8406 0x3fc2500c20b071e 0xbf467288a3144a) (w 0x9243e887d50fae 0x27cc7fc8a010f2a 0x280c50b89b113fa 0x1f743f187db145e))) (q (q (w 0x198c238848d0cd2 0x1c444d58e470266 0x15540ee8f3d00c2 0x1a4a0eec229183a) (w 0x3d942f281c71f66 0x26ac3c4856b17fa 0x1f6c4fe8203132a 0x198c50042498cd2)) (q (w 0x26ac72381330f12 0x19a412480610e22 0x7761148c1d03ba 0x182124c5e51b91) (w 0x334c76e47899baa 0x26562b4840f1a4e 0x4e48099015199d 0x28344c289ab1c8e)))) (q (q (q (w 0x7760ee8487132a 0x24aa500c15f0aa1 0x334e4a7891b16a6 0x334c33d82e91f91) (w 0x19a43ee8a2f142e 0x17445dd8e490266 0x134a0eec5a503ba 0x1f826e4ca9301da)) (q (w 0x7826eac569081e 0xa5a79ec0350072 0x6dc24a851b0146 0x1a4c5cb8f8aa02b) (w 0x2ff47b285e50376 0x405479e856b0402 0x26c40db871104ce 0x19a43ed89fd0fc6))) (q (q (w 0x6cc10082329e7b 0x1c441338311199e 0x7646f3825c999f 0x38340fe83110466) (w 0x26146cd81371e6a 0x16c66784950a36 0x7f60ee8f3d04ce 0x1c447c38ef11bd5)) (q (w 0x8ce243805f141a 0x23e447d8b531201 0x3d3a12ec7dd145e 0x36ac3ee43118c22) (w 0x140c0648296999f 0x38360c585029bcf 0x972790c4951e41 0x399212ec5a5199e))))) (q (q (q (q (w 0x42667c0190ad2 0x15ac69383118622 0x19a40ee825c9a4f 0x10243168ce283bb) (w 0x9762438a0d0a32 0xb3c372814b0e19 0x2e5c347860505ae 0x11e466581910326)) (q (w 0x28bc669414b8cbe 0x334e33487dd0e1b 0x8a42d2825d03ba 0x12346f341dd83fa) (w 0x61c09682690a36 0x61e2d281b51a4e 0x62c0ab8b730a05 0x338a0fec54b0aa2))) (q (q (w 0x283428c81591882 0x19342d281fd090e 0x7760ee8bbb0c9e 0x3d6a12ec0750825) (w 0x7468742698602 0x245236dc6db0eda 0x2ac44458913179a 0x343e3ee8a2f1a9a)) (q (w 0x2494447881f1799 0x1f743868d0f1246 0x7745b785a50cd2 0x343e16088d88e1b) (w 0x226c43285311225 0x38b46a685f90bfe 0x285c51784870932 0x14c41348d0e8a63)))) (q (q (q (w 0x10c0f04de78fba 0x343c0da8ce3019a 0x10040088265038a 0x4cc09c87bd00c2) (w 0x28344d585191f6e 0x1f7424385311bce 0x338c0668e3a838b 0x379e3ee85a50a62)) (q (w 0x1aac2d782cb110d 0x27f43d985f9179a 0x353450b867b0fb6 0x343c7c887dd145e) (w 0x285c2d281c51bce 0x2dbc3ee8a2f1fe6 0x71638681dd0cd2 0xc9c63482150ae5))) (q (q (w 0x1c8c2d781970382 0x32440b786ef0e56 0x2b8435582430882 0x1ecc4d889fd10be) (w 0x1f743f187db145e 0x255c78286690597 0x71443988a9129e 0xffa0e2c1dd16de)) (q (w 0x1aec1cc86f1087a 0x2fbc3b08b0d04e2 0x155403f81ad0dbe 0x3c843e741dd86fe) (w 0x61e60e8061030e 0x3262378c5d12025 0x192c09c855102ee 0x1f3c5fe8d270c92)))))))))) (q (q (q (q (q (q (w 0x1712324c9951356 0x82c69381771f0a 0x4cc33187cf071e 0x30740308e471356) (w 0x1a4a386c9950452 0x192438649958486 0x193c0fe8bba8c93 0x169432481fd8c9a)) (q (w 0x29744834649838a 0x26440b4814a8e1b 0x64c5cb868f088a 0x52e66584770322) (w 0x1be429782791ccd 0x2b544ed814b0942 0x1e7c3bb8b110e7a 0x141438687f10fd6))) (q (q (w 0x1554452886f106e 0x2464494837f129a 0x84413f89070b4a 0x52e0e2864912c2) (w 0x52c6678229030d 0x16940fe81c50c92 0x5a460081288297 0x2fbc37c874105aa)) (q (w 0x14140ee81ad0ee6 0xdfc2d5855510de 0x1ca4384826d05e2 0x229403f88370dbe) (w 0x1cd424e828e8253 0x15d43cd87a5161a 0x155433e852d0252 0x241c13682f106fe)))) (q (q (q (w 0x14bc05d84a88253 0x11dc0d686c30dc6 0x1be456a89db08f2 0x4a43f8879f0eee) (w 0x2294483826d0aaa 0xbf2094c83710de 0x52c46e81291942 0x2464494837f0c92)) (q (w 0x25844a685550b4a 0x1bc47244129838a 0x61e2e882328297 0x3f720a5c1290296) (w 0x52c28c8f0f0812 0x52e09484870b4a 0x39242e88f2d1dfd 0xc6474041dd91ba))) (q (q (w 0x1844132820706c6 0x4b40988c210f9e 0x464204840d00c2 0x61c50687110a32) (w 0x23740ee890704da 0x258409484870296 0x90c42f4129838a 0x5bc3cd854313ba)) (q (w 0x294c4278da50882 0x2294437837f1b6a 0x52e4a689550bf2 0x18b402184011f61) (w 0x338c09c87cf1c0a 0x28347db8bc90a32 0x298449b89ab04d2 0x258448c85310f52))))) (q (q (q (q (w 0x61e243894d0bf2 0x25840c38dbf120d 0x2b520c3c94d0bf2 0xbfc3da86df0f3e) (w 0x7766348e190b5e 0x81e658897305f9 0x1a4375872f03b9 0x1a4c220824302de)) (q (w 0x1ea43fe8ee310be 0x21bc41b82c90a62 0x17e42aa8919114a 0x7764aa8207129a) (w 0x1a4c220832b07f5 0x1edc4fe8ee30b5a 0x1fc43f987eb1622 0x287c560837d06ee))) (q (q (w 0x61c46e81dd120e 0x25542fc814b1252 0x24644b085550252 0x71443788a5129a) (w 0x3072094c5a50a0a 0x400c0a5c5cf0452 0x1f6c4fe86950632 0x216a0c3c1290cd2)) (q (w 0x169447c81c59472 0x23ea0eec1870252 0x4a451c8b5510b6 0x1a520eec1dd030e) (w 0x19a43ed89fd1f16 0x61e0c3812903ba 0x206c50b82fd2001 0x2434467888b10aa)))) (q (q (q (w 0x81e14484a483bb 0x1a540ee879d1ff5 0x26c44fe88a314aa 0x19a43ee87e30fb6) (w 0x7762d28cd30b4a 0x84656a865b011d 0x8ce2218439169d 0x84436f87b90c0e)) (q (w 0x1fc3488695048e 0x285c3ae89fd05fa 0x1f8c3ed8a2f1406 0x253c46b86690fba) (w 0x226c41589131246 0x169431a818703ba 0x24620c3c5ab0252 0x39da0eec5a50f3a))) (q (q (w 0xc6480185cf1356 0x1ff434886950bca 0x774494428983ba 0x24a414489071756) (w 0x1b0c1cc86f283bb 0x2fbc1ff874d04e2 0x6b436f86e30ec2 0x276c56682fd00fe)) (q (w 0xdfc2aa8a2f142e 0x26ac0fe8e768513 0x216c48341fd8632 0x1a4434a85e503fa) (w 0x77446e82890ffa 0x258449485550f5a 0x21bc452894d1232 0x16942828187106e)))))) (q (q (q (q (w 0x8a20c3c5ab0252 0x18416f8fcb0b76 0x12c20eed0030f12 0xb0446741fd890e) (w 0x77637881dc8513 0x8a46208ca51775 0x52c5688ffc85e3 0xe7c1e642fd8632)) (q (w 0x20604380811126 0xbf650b82fd0d29 0xcae46b82c3117d 0xbf633482fd0fb9) (w 0x7f427982c3118d 0x121c64b436391be 0xbc417e836286fb 0x77451c85a5090e))) (q (q (w 0xbf60c381290296 0xd8e6f78c4106f9 0x338c0678bbb1d61 0xdf41608da886fb) (w 0x1a442f285551fe6 0x3e2c3ee8a2f0296 0x4a434a81870cd2 0x231217eca3905fa)) (q (w 0x7f427983cd857e 0x4a417881dd11ba 0xbf40c384870296 0xc6415841dd8b4a) (w 0x308c479814d14b6 0x2c9c32f80d712f6 0x2aa462384c911ba 0x6ec2f28c2b06fa)))) (q (w 0x3fcc56a8a4714be 0x29a45888a170e7e 0x216c3ff87fd0f3e 0x24dc1cf81dd120e) (w 0x1264282814b06c6 0x1eb44528837030e 0x4a44b0894d0aaa 0x52e2d282fd1232)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,1153060606049755323),(5,140204713058494),(6,1720444882751512638),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,17716936713),(18,517250301749771223843806740208948506312708),(19,17114800344),(20,17114800341),(21,26038435849),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,136904701427875),(33,13423018121),(41,15089778950057228369924),(42,130305819582628),(43,954862637811957911),(44,1540300897656692758),(48,13691617436),(52,14942214005766452543494),(53,140754468872427),(54,126457461932231),(55,12617949221),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,16107577515),(63,1711436583582212125),(64,1477298332434505745),(65,1297054836638056472),(68,208915598581789),(69,23019364444),(70,63473212929696977661236224025010683908),(71,12544348966810664149065),(77,846835010684043062270151082008),(79,127242468005662085500534803),(84,12147204133),(94,10182836931263069331474),(95,83419239239165634297397269),(104,810737553594581141),(105,954848893111279762),(106,116560313409685),(115,10256632915856673923090),(125,819742003801809042),(126,963857191877664914),(127,963870386419851410),(130,1720444884228071483),(131,959382182505422999),(135,202317723590735),(143,324044966071572089839918787096436322206920767369691140),(148,5152356036069617315556859533320287),(165,5152356036069617324565708794454143),(167,1720444884227596335),(168,1531271707766530077),(174,8855410046163217522837),(179,3858156880637391879129872562009310750438457350),(184,130869688371029469389119510),(194,1148549312122773662),(198,88521290514584),(216,1315079681447600162),(220,98967590576290),(222,1612349146650828835),(224,1324087980348203042),(225,1787985130246430754),(226,69827109306427),(232,855784546259722390),(233,1071983718196175011),(259,102761830983068566870712357),(264,13135613073079688339529),(265,1342104578082299938),(269,69827377897575),(271,12080996517),(276,129758010237125),(281,1477241706377764937),(285,12618036868861838139465),(292,196828621758567),(293,12281241623),(298,76473265913203121821540508),(299,113262516822174),(302,8633995072433504403602),(308,12550840493),(318,1338782651207984607975840436764676),(324,109963243364424),(337,229253677752355),(338,11437553315291882373142),(340,104465886789671),(347,1135007173736333436),(350,17181909223),(357,7646782890596066342976658325241862),(362,6369414459848786694579663816376346),(366,8338770589565932830883),(392,8892393622246505341086),(393,14228742341),(405,1035926880543252582),(406,1720444884227645487),(416,139650796044470),(417,140754468692178),(424,12175729348854992699467),(431,128451984265228652957433923),(433,120410953392328),(441,71032472544653130893656259),(449,210470662604424519479910858758),(454,112163609419970),(455,1058450378587398298),(456,855786745819848858),(457,7822320315492702863515),(461,115759259409573960326201403),(466,12027664488512367419458),(467,12027736546106405347394),(468,12027736550504854511682),(478,963883583378350274),(479,1035941177416278210),(480,1035945575462789314),(481,1035945575865442498),(484,31133049957884681519661078),(486,136349643374645),(489,8707786551778684231817),(495,572019282264440880),(496,14094393464882962882654),(497,140753126367392),(527,1531271707766693965),(543,12175351037690066329669),(557,1513254010252525640),(558,54500619650197871383622213826284421126),(567,1080978823360118984),(574,1540282755446251587),(575,1540282755445858323),(576,14647124667723489001476),(577,15237506057474258165830),(587,981902380739748003),(607,231452701007907),(608,12617996332616565383199),(616,986406529384628374),(618,7969961829224420925593),(623,140754200223957),(649,104576695492558151838416922),(673,235235811468354868127023104006),(674,202317723713583),(687,1612349146650951747),(707,71939609631219670968418454),(717,138554169589859),(729,3615944689500274728985),(735,8818602137952919707802),(742,1711563583618261090),(748,139104396091548),(749,138554573168874),(750,1071985916682657955),(789,1144046262788374758),(790,112161730027669),(795,927840490963058809),(802,132507192107168),(809,76775644802409292737863743),(811,33249260510085932840034377),(812,208915598630997),(816,237501088940082),(843,4685968447312394436646),(853,1720444883825385534),(861,14351864145614343290884),(862,441399498229973012),(863,14499438098204019703812),(864,973046563097892129530435387396),(865,14647012050793696116740),(866,12752183319),(867,14942159955973048942596),(868,14794631044877875544068),(869,15089787958356128956422),(870,27985420380),(871,572015983461122086),(872,2695289),(873,3514709),(874,3547457),(875,572025878461775927),(876,131953475846199),(877,118486831890790957193920536),(878,3252489),(879,14315015698961427202052),(880,14499483139698522718212),(881,14610163604140780027908),(882,14794640053176776130566),(883,14942204997467551956996),(884,1121527164602957990),(885,14351918195407746891782),(886,1582216129875072045039775274549252),(887,14610172612439680614406),(888,1085496715363393709),(890,120411020501140),(891,233103042428978),(892,231453774987314),(894,3219733),(895,3252501),(897,3186967),(898,3252503),(899,1582161660512826952449269436645382),(901,3219739),(903,235302065684530),(904,15772377283),(907,3219749),(908,3252517),(909,53881573244978),(910,3350821),(911,3186983),(913,3252519),(915,3350823),(916,3186987),(917,3219755),(920,3514711),(921,3449141),(923,3449143),(925,3252537),(926,3383611),(927,3416379),(929,3547451),(930,210015244574767),(931,1053968770736341154),(932,3383643),(933,3416411),(934,229254751731762),(935,3219787),(936,140754468937944),(938,3252551),(942,3481929),(943,3514697),(944,3187019),(945,3219805),(946,12212041833064035303428),(947,3318091),(954,544986138151632969),(955,3449173),(957,1932090974889607188),(958,3383639),(960,1896067126008627222),(961,39881586526911834102938031823738617940),(962,981897980142665818),(963,927843789497942074),(965,14315231898685737107484),(966,927837191354384408),(967,118780614615283624537276420),(968,2292105426830165765949484571869188),(970,873797294629208116),(971,311989605208896916046913601542),(972,900826588974825544),(974,229255087300681),(975,3449189),(976,463921344858964041),(979,140753394925773),(981,572023680713678942),(982,4685936919366223913033),(984,3383659),(985,3416427),(987,3481963),(988,3187055),(990,1053948976305422442),(992,114852564914242654587453444),(995,3481969),(996,1144020968852832382),(997,3023177),(998,1860040527677186103),(999,1116999371088609400),(1000,1135013769598091388),(1001,873798394140835894),(1002,954869784503271508),(1003,963876983758012502),(1004,8523364143188296319128),(1007,3449209),(1008,1071985919098699949),(1011,76171182144862937689981130),(1012,8781690634857503539346),(1014,140754200363221),(1015,9150639020534714302532),(1018,1715922041267961876),(1020,3137905),(1021,118210252169363),(1025,188574767890526),(1027,115465033918152339079446559),(1028,15168348307),(1029,1080993118420090992),(1030,628949711139081997844359790750),(1032,1720444883556819023),(1034,1148536114761744543),(1036,8043600154838470156311),(1038,1711436583984922653),(1040,115461338865827),(1042,12617982821817884336153),(1044,1071984270166769859),(1046,15772328131),(1048,15772303523),(1050,11584834534455803985939),(1052,69521167673662057521463454),(1054,1085498367583994039),(1056,120409610879132),(1057,12618144960200965808201),(1058,1720444882952609847),(1059,8080619771269689344151),(1061,1720477324451766366),(1063,195728505659460),(1064,1603421121025130564),(1065,13355951674954393337930),(1067,896345364087651972125242966090),(1069,210015244501051),(1071,1612358492768493606),(1073,72846562340430663319314588),(1075,1076484567500882083),(1076,9372081032906099441784),(1078,102265387180183),(1080,66527366365234),(1082,126458065084500),(1084,1531274456545771597),(1086,229260322119787),(1088,210015244501023),(1090,544986138151632973),(1092,8389599277),(1094,229254349103172),(1096,4685981958111276548134),(1098,27985240132),(1100,1144016572148334655),(1102,25300885572),(1103,11073953899),(1105,1720571878760570927),(1107,188572821504050),(1109,163424407381511107640194809860),(1111,2555858464789129534723152861593606),(1203,12215287929),(1204,103366308167801),(1205,23891075107),(1206,117110136406169),(1207,12148039828),(1208,1044962122311188643),(1210,563000536661114953),(1211,14462598659850004201478),(1212,1582191371073917402547305542893572),(1213,2089303614319446410256819423412228),(1214,68312389428000567644946627),(1215,127008023134409),(1216,25502392373),(1217,1720444884026351671),(1218,129207314825423),(1219,139104127639708),(1220,3375225),(1221,2941049),(1222,23892107362),(1223,8744810636617775857818),(1225,14124589081768713752801872549542674436),(1226,1720444884026253351),(1227,1612350796187099174),(1228,8781708649255677542556),(1229,1139541013624758459),(1230,3615971712746970824724),(1231,12752183459),(1232,15772475602),(1233,3800452668132514504777),(1234,3481957),(1235,441402796966223922),(1236,1071971074416656455),(1237,14698373267),(1238,140203705983135),(1239,1531305793096949842),(1240,3481959),(1241,66527030706212),(1242,140204713058511),(1243,140754468577483),(1244,1017906985281282087),(1245,130305752391836),(1246,140204444623083),(1247,131404995747998),(1248,3121515),(1249,199018987479114),(1250,1085495069048692899),(1251,199018987479082),(1252,1071985917487964323),(1253,13208377722364716834889),(1254,120410953269398),(1255,136903627808918),(1256,1769969080590188548),(1257,102266795630643),(1258,17181909145),(1259,17114800281),(1260,23891599396),(1261,1603335349118509092),(1262,3383655),(1263,136905372795096),(1264,136905372786904),(1265,186923084324869),(1266,1540287703517159503),(1267,12101528030948740333576),(1268,1040455773166575782),(1269,4685981958111276711986),(1270,3137879),(1271,1544804498559189054),(1272,108211478892380371997573199),(1273,23891599365),(1274,13208364209366475857993),(1275,3088753),(1276,3088743),(1277,544996034964373574),(1278,3383679),(1279,207266465562683),(1280,140751448547485),(1281,3416405),(1282,22884925508),(1283,441399498230013972),(1284,3615944689499939045396),(1285,16980582616),(1286,14698586266),(1287,14430150806),(1288,33249260510082084213694514),(1289,16712007895),(1290,140754200223945),(1291,3416445),(1292,972894631594926275),(1293,208915598639163),(1294,186922815889413),(1296,1139515171880214682),(1297,1720444884227965007),(1298,1860056470931521615),(1299,210015244378174),(1300,16711876809),(1301,972894631594926281),(1302,1040450275608436886),(1303,3416421),(1304,210015244394575),(1305,7261637491075828389910521844654178),(1306,17181909207),(1307,15503646870),(1308,3137657),(1309,69827109437502),(1310,8892402627248079429833),(1311,140754603008207),(1312,77380144830929271837483184),(1313,1071984270166999223),(1314,1612358493171146790),(1315,196819494158374),(1316,196819964190790),(1317,1612358493171146822),(1318,1540292101295194191),(1319,3121493),(1320,29621818896386251586568212),(1322,1720444883556876367),(1323,23892639749),(1324,120411020517526),(1326,25502392379),(1327,13208364209366475923529),(1328,13208364211565834723401),(1329,196271349284926),(1330,2941285),(1331,16712007833),(1332,3449175),(1333,1724930340168548422),(1334,210015244501047),(1335,28186746933),(1336,3137917),(1337,25703719004),(1338,14093884491596361850967),(1339,186931338715141),(1340,8781708652557031366857),(1341,210015244632119),(1342,544986138151632964),(1343,127005875265686),(1344,972895730905194646),(1345,3448953),(1346,69827109306430),(1347,3407993),(1348,12618144951404268347417),(1349,116556353429509),(1350,544982289659494420),(1351,12282257558),(1352,1044931331824574600),(1353,972895730032459922),(1354,71939646596776409353797790),(1355,136903760986184),(1356,30830375736082308503060484),(1357,1044962119425327240),(1358,4605253625518431244175993409098500064176816132),(1359,3121273),(1360,8389599324),(1361,23958888540),(1362,68726054158404),(1363,208915598639157),(1364,12618036868861838114889),(1365,3615944689499939184665),(1366,8120975428),(1367,66527030845513),(1368,195719647109193),(1369,12544200349122673680409),(1370,12684599417),(1371,139104060137653),(1372,23892107367),(1373,17181909233),(1374,752167665607172194),(1375,12617964804669589348377),(1376,208915598368821),(1377,945862965437688215652686356590),(1378,23891632196),(1379,118209782268057),(1380,911232080909589723797204557922),(1381,12148047893),(1382,195719647109197),(1383,195720251088973),(1385,16980517100),(1386,195719647043657),(1387,210563054059570),(1388,886441843404343959966637113382),(1389,8080624266071344644251),(1390,23958888508),(1391,120410617340051),(1392,1612358492768493638),(1393,53881573097508),(1394,25703497764),(1395,140204713058540),(1396,23891632164),(1397,8781690634857772146851),(1398,8120975396),(1399,8121049124),(1400,17181958255),(1401,1531274456680013844),(1402,1144016572147818555),(1403,1720444884228071518),(1404,140200283398310),(1405,1531274456680013892),(1406,1531274456545771593),(1407,12617996332616565317657),(1408,233652798267465),(1409,207265123180617),(1410,544983389372465174),(1411,202317723713581),(1412,3615985224646304251954),(1413,128658297348243),(1414,227055728476210),(1415,1414164371814653978),(1416,3449191),(1417,3137895),(1418,7969930299079226622021),(1419,128658297208979),(1420,1612350796187099206),(1421,572025879535534172),(1422,210564866080828),(1423,1878051627987542084),(1424,15168397527),(1425,210564060921936),(1426,3121511),(1428,17181909205),(1429,4612181473216847904810),(1430,544986138285875268),(1431,127008023158985),(1432,195726291542114),(1433,314469112544631964785336533062),(1434,33249260510085932840009801),(1435,1720475674110582894),(1436,113261375971486),(1437,12618036865013413126166),(1438,4685981949314378358857),(1439,38387564200847579160395849),(1440,1116993324109987942),(1441,1612349146651091017),(1442,210015244632123),(1443,118761685950662),(1444,210022761488511),(1445,1071984270166999203),(1446,8781690634858308944030),(1448,8519196412264974680219620221607986),(1449,195719982653513),(1451,140754603040999),(1452,60480052314180),(1453,572025879535517758),(1454,563012083211010128),(1455,563000536795357257),(1456,23891599428),(1457,1148520721598955670),(1458,1540314091527749702),(1459,140754468692181),(1460,1139543212782231701),(1461,481935193612558386),(1462,128656686538949),(1463,15705358435),(1464,1053962723154034842),(1465,14698602650),(1466,140754200363223),(1467,140754602614943),(1468,1153061708514156719),(1469,1053944575775555645),(1470,954862637811957906),(1471,112712626946228),(1472,4685968447310783823923),(1473,4685981961958627696695),(1474,1720444882482872351),(1475,1720444882482815007),(1476,4464575988282216226838),(1477,117658147291287),(1478,131957302050973),(1479,1040435979809480854),(1480,11585127268431583174682),(1481,15503704247),(1482,563012083210747952),(1483,196819964190758),(1484,981901272838471763),(1485,196828621234214),(1486,1058450378654703779),(1487,1720444883825385566),(1488,140203505017022),(1489,25703718972),(1490,8560262142083443753113),(1491,7822104082230603603991),(1492,855787295844130979),(1493,228706942173243),(1494,118211594076231),(1495,66528037683248),(1496,60453006158574825673211958),(1497,1540300897656692806),(1498,1071985919434211494),(1499,1067481766225600674),(1500,1139539911093215405),(1501,132507057873052),(1502,963886874597425235),(1503,8043735249083731468372),(1504,972888031169290388),(1505,118211594494150),(1506,8560329699926614810820),(1507,120411020517574),(1509,8560262142083443769497),(1511,8781690634858913194150),(1512,1135019818724262044),(1513,1878054926186668085),(1514,1148549310846885972),(1515,15121510078609214046209153087049875460),(1516,140754200207513),(1517,140754200436967),(1518,21103076649220553042591711637287256068),(1519,70126220951341722899071142),(1520,38217881054354254337539384932663689220),(1521,15121652085187000624538223610226065412),(1522,118210252169369),(1523,972895731106373785),(1524,118211795673241),(1525,569483248557709473859642834972),(1526,1720444882952609823),(1527,14351949740946371952644),(1528,3137851),(1529,14093884491596361588791),(1530,1531273906789957709),(1531,12175328524639866028107),(1532,1896069325031907378),(1533,1540282755446382614),(1534,1071986469458256035),(1535,195718774595620),(1537,14698561563),(1538,136355146301539),(1539,1531270608053674004),(1540,69823399128553068216696982),(1541,1144031967324389459),(1542,102266125508775),(1543,14499523693536048365572),(1544,1603338097897578532),(1545,1477227411921223688),(1546,9372026982009962094644),(1547,8855473082259450224692),(1548,128654940856372),(1549,4685936913318104653894),(1551,9150639029325103300719),(1552,1117005968963780728),(1553,230284051237417362433687814148),(1554,8855473099851636269140),(1555,38388006868658304236109877),(1556,927840490963058740),(1557,208915598368813),(1558,12027736550504854511635),(1559,98966449619093),(1560,8781690634857772146863),(1561,193132549993065123368197554182),(1562,12765570287405265166362),(1563,1657386792661917769),(1564,128106796474565),(1565,94902964501753398823133203),(1566,231454110531634),(1567,1540282755446382662),(1568,13624737989),(1569,15532581896262674595862),(1570,1603421120756695108),(1571,1540282755446284355),(1572,1531274456948449348),(1573,972894631594909896),(1574,11584834534455803854867),(1575,1711436583582261277),(1576,1035941175671111782),(1577,200569863221943472370722406404),(1578,1878059875398467634),(1579,1720444884228071486),(1580,188022327492615),(1581,14430150804),(1582,195720251088969),(1583,127008828481737),(1584,1720444884227678255),(1585,8560262141533687939208),(1586,202317723713553),(1587,207265526038608),(1588,1342104577746755623),(1589,231454378967090),(1590,572019282264440900),(1591,1747441190875791432),(1592,14094366441079263076446),(1593,117661368910023),(1594,1067457028019355804),(1595,140751985172631),(1596,14056698240332883968026),(1597,14056842373115293614154),(1598,1342130966160039973),(1599,16980517052),(1600,810733705035440277),(1601,12765570287955625025562),(1602,1720444884026613839),(1603,180333329285137),(1604,100065961246871),(1605,8892389116999288766630),(1606,1144050657008746559),(1607,1121523313090527368),(1608,14462675234789779685392),(1609,1062978718233223331),(1610,140203236384958),(1611,118211795894468),(1612,104466155413658),(1613,1067456478330593434),(1614,1896069325300359218),(1615,28253634628),(1616,25569280068),(1617,574473699433001613256558190728),(1619,2089303612203088261587729672962052),(1620,139101912670389),(1621,1032561981787847661557481783300),(1622,31133455808773400576704534),(1623,117110606307481),(1624,195720250826797),(1625,1153061703145193624),(1626,860289795624386715),(1627,5152326321277028183824545457356882),(1628,209463542431794),(1629,1724175665335251888982071854546948),(1630,1720444882751512631),(1631,29621892683360896285032473),(1632,136904835727520),(1633,245135098992517561557031370756),(1634,1531278304836354068),(1635,25502392365),(1636,1751954682080706564),(1638,16980582615),(1640,15385025961370243866674),(1642,8389599292),(1643,17114833134),(1644,14093884491595019575358),(1645,66527030820914),(1646,103366957998188231062380569),(1647,12175256455500821782597),(1648,208915598581837),(1649,120410819035284),(1650,229256563843149),(1651,8781690634858376290470),(1652,117572721930475793989894150),(1653,1630372891680661546),(1654,7748194932568920649095976520384518),(1655,119989023854011543407607812),(1656,16711999704),(1657,12618144951404268740681),(1658,17114734830),(1659,579413671530262612657850040474),(1660,1148547110146531482),(1661,1144045709810909342),(1662,13208364209366475989071),(1663,1058450378587496602),(1664,1071984270166769839),(1665,1148521271623278762),(1666,1531292598890307604),(1667,1711436583985127484),(1668,1531274456545771587),(1669,1139513522209980564),(1670,1603468390025469972),(1671,128654941036650),(1672,1878054926387961875),(1673,11584825526704914251795),(1674,140203705983159),(1675,120410953146521),(1676,140203907686590),(1677,131954214576300),(1678,140203504820414),(1679,8855477587511365369992),(1680,1540278907021344790),(1681,118210252169375),(1682,16712081640),(1684,31133455808773400778031126),(1685,9408713264989821378611),(1686,17114833132),(1687,1720444884026581023),(1688,76473302905768810835624082),(1689,17114833084),(1690,1148547113099509926),(1691,129208120205527),(1692,851282594758877330),(1693,131954080358574),(1694,66527634800690),(1695,1720444884026613847),(1696,130307363242181),(1697,4464621031426389368905),(1698,954879131627323544),(1699,8855491124149307170868),(1700,963870936712544402),(1701,972895731106373791),(1702,2916357),(1703,927841590474686518),(1704,1071984270166999215),(1705,140753663336649),(1706,1153060608734486709),(1707,16980517051),(1708,981873240057274514),(1709,112162871140533),(1710,112162736873636),(1711,131405465313438),(1712,954870333856481429),(1713,1139515171880214698),(1714,837769594638147638),(1715,1819483939358957602),(1716,8560329705972787765414),(1717,972894631594729625),(1718,65289890285396626838331528),(1719,1860056472676450383),(1720,4259929638372363518329334689455885696635027460),(1721,4685914397519326462002),(1722,124808261599429),(1723,120410818912409),(1724,140200283398294),(1725,1044940128655818888),(1726,11073953890),(1727,208915598630989),(1728,16980517099),(1729,70125667485961969869537416),(1730,1135020367473262716),(1731,8855513644349823500479),(1732,1153061708111470767),(1733,140754603040975),(1734,1135011022027194517),(1735,12752183471),(1736,563003835665784905),(1737,563006584444854345),(1738,113261375897751),(1739,13135117724957151756340),(1740,140754602746007),(1741,102265051635863),(1742,860289795624386711),(1743,563003835665760306),(1744,102266796671027),(1745,463921344993206345),(1746,495452589698654276),(1747,495452589698752585),(1749,27985420347),(1750,572025878461775931),(1751,69827377741883),(1752,1630423475725123691),(1753,38387453497865138430525490),(1755,136903627784390),(1756,1044962119291003016),(1757,1896066026765459524),(1758,25703718971),(1759,69827377872955),(1760,6862999513180257763380),(1761,8855247873140889280564),(1762,873787398823288983),(1763,1715922041402204228),(1764,7969961829224152318105),(1765,140754603090127),(1766,9408767324130752495668),(1767,120410617667743),(1768,8634112153374935605300),(1769,968391031967572169),(1770,1071985918628880557),(1771,837768495126519860),(1772,88521290481813),(1773,140203236245679),(1774,963877533245440151),(1775,64685132308770366667554967),(1776,7896107292886314451095),(1777,8670956118424228823199),(1778,140754468823221),(1780,8597169143778255519902),(1781,959382183042629780),(1782,140200350539951),(1783,14698602698),(1784,131406338121935),(1785,9335124487216131555484),(1786,1067456477927940244),(1787,130304276013204),(1788,1144046258962169919),(1789,1067477920552427668),(1790,8818471513222290849942),(1791,1117019716415799416),(1792,959382731254587540),(1793,64986477964111987228581942),(1795,8781695141206715383966),(1796,9408884439712907468966),(1797,1085494517682479270),(1798,74961407666921880690106525),(1799,1607854893543809086),(1800,314470019238996674107950121033),(1801,117112149319766),(1802,117659824758870),(1803,117659958976598),(1804,563010433741979690),(1805,118761551200325),(1806,594283158614169680468738654371),(1807,145655974592827369775372087065332959723524),(1808,1116991672023973949),(1809,139101912670395),(1810,959370086870974621),(1811,1153061707843092655),(1812,1058459173606678686),(1813,8389599291),(1814,1878121455230500971),(1815,140754468872373),(1816,12617949347),(1817,8855473100951147896918),(1818,1148518520964989081),(1819,140203236188335),(1820,963876985167347858),(1821,128653061988458),(1822,12215058553),(1823,16711852233),(1824,17114833086),(1825,1035948324979753062),(1826,8781708641010212880551),(1827,1058466323049701548),(1828,1058466323251028140),(1829,103366241001625),(1830,8892402629997261095087),(1831,77077839584549566758051999),(1832,1148549312122437783),(1833,140200014897318),(1834,117112082473108),(1835,963885232645791938),(1836,127008827957394),(1837,1080991465596043400),(1838,963883581633183830),(1839,103914654646424),(1840,77077544364569200577241246),(1841,8523364145386782736542),(1843,188182603630512922330168164356),(1844,1085498917339250839),(1845,1076489519061254295),(1846,118210789040275),(1847,1144027566728003710),(1848,1040456322922242199),(1849,8781690634858913095846),(1850,1040449724778561682),(1852,855784545655709849),(1853,1148544912465666214),(1854,104465886994582),(1855,1153061706769293465),(1856,4611965274043435073562),(1857,140203705950367),(1858,140204713058485),(1859,103366241132692),(1860,968391031967359129),(1861,1860040527677186067),(1862,119988322832710093093519364),(1863,12544767872495180750916),(1864,2974055),(1865,9298194960917522522197),(1866,58829375569970),(1867,1058461374173405330),(1868,76171477274750962639601724),(1869,1080992568865448047),(1870,16644489396),(1871,120410080764063),(1872,140753126367429),(1873,8855473093253559672903),(1874,139104060276923),(1875,1135035757280305188),(1876,15503868067),(1877,14698586314),(1878,140203907547344),(1879,69823399128561316433150110),(1881,963886880972759098),(1882,1080981572541087827),(1883,1612349146919657510),(1884,886437612311621326649788104756),(1885,8855274894738653503546),(1886,1603420021513486404),(1887,11585118262331840045082),(1888,986394983841153183),(1889,139651869827258),(1890,1148531167496429731),(1891,120410080796831),(1892,1148531167496462499),(1893,1062978719843868847),(1894,1116994972370288693),(1895,139650191573113),(1896,136349643374647),(1897,16644489368),(1898,1878061524934475818),(1899,7748506314299954946196),(1900,138552223965370),(1901,76171181644902348169658436),(1902,8080601756871784095918),(1903,623994323983120708371173310585),(1904,138550679928953),(1906,140754602680495),(1907,23958888507),(1908,13135216797546783195221),(1909,13135216804148953448546),(1910,9150620995137733541956),(1911,28455182395),(1912,102265185853589),(1913,932350138709885086),(1914,8080646800015084724410),(1915,1144050660498456644),(1916,120410684907682),(1917,120410416431266),(1918,628946084140262229470769823812),(1919,16644489269),(1920,11031450212346624000004),(1921,106664910143634),(1922,9298212981914779746415),(1923,963883583378350277),(1924,534855084593347397013571125406),(1925,14020660539477282160760),(1926,64987622063118257149460638),(1927,120410617741509),(1928,4685954936512707018802),(1929,1724948483452756038),(1930,5152346128317656749908948541235320),(1931,7822243745501602414744),(1932,5152326321277028183831148432965726),(1933,6937178365188859002608141187301398),(1934,777501304935034428973220593690),(1935,8855473085557985108026),(1937,1616862092395864126),(1938,886441239310459122617369034876),(1939,115461787773155301506318398),(1940,1135024768069632083),(1941,113262516879511),(1943,628946084324752197003370913966),(1944,77380661281220939132428446),(1945,8634125685619865198778),(1946,7600896323567142273179),(1947,1053944575909773375),(1948,1720444883825385531),(1949,120410953392278),(1951,927845989125308574),(1952,7600932361161931997330),(1953,846827157684301983855143534674),(1954,17115575191171628675101793922918252548),(1955,8670938104025115451543),(1956,197370860912699),(1957,986399931912011934),(1958,1062978718233108643),(1960,94905288791508336031121434),(1961,837769594772381754),(1962,441400597942927410),(1963,8855256880340144021558),(1964,5152356036069580359006221562880156),(1965,12617949357),(1966,1148544913740710063),(1967,113262449844382),(1968,986394981894971547),(1969,9372026984762097385631),(1971,71032730704475327319802002),(1972,589330793994095836804391616658),(1973,120410416103570),(1974,106663500767381),(1975,1878054926186668087),(1976,1116992771199557683),(1977,544982289659494429),(1978,8818561601159636050084),(1979,846820507485345285507434299446),(1980,846834406221133245058214199317),(1981,6937178365188342412731275467743314),(1982,846820508001719015980996902967),(1983,139650057355385),(1984,972894631594533017),(1985,1153041915090387103),(1988,1711507513290473598),(1989,1035930177400258623),(1990,5152346128317656749908948809670776),(1991,106663500800151),(1993,117112082702489),(1994,900822188578897983),(1995,628949711434247930617704022140),(1996,102266662002749),(1997,1720444884228038715),(1998,572025879535517755),(1999,17114800318),(2000,14698496147),(2001,113811936993429),(2002,8486470663288624054422),(2003,127006345191599),(2004,28253708356),(2005,76776087785532469634416786),(2006,14698561611),(2007,1035896640953155644),(2009,1035927978377003071),(2010,9372081028500267327595),(2011,986403780202815660),(2012,120409611002028),(2013,13356429113140213276770),(2014,2711851),(2015,9150571464889828917368),(2016,927846539149631651),(2017,9298122893429356421191),(2018,14094393464882962882622),(2019,115461787800176897257627742),(2020,8744815157259900772506),(2022,1049456924771819670),(2023,4685981960310904053839),(2024,873798943896707223),(2025,117270416607518954876960772),(2026,3137899),(2027,1053962723019448474),(2028,14094150240809358573620),(2029,14094267337698205089876),(2031,9298239979323288060014),(2032,108207716346633456886612006),(2033,140753663353033),(2034,88521290506392),(2035,10805797016),(2036,128107803156677),(2037,12175278980096028401733),(2038,16980517045),(2039,14021056788617881100317),(2040,284380816885161230529223018130002265104325994352787460),(2041,23892369506),(2042,120410819076292),(2043,8707921669113823994052),(2044,196819494387719),(2045,116560313131092),(2047,13135216804143852961869),(2050,139104060276917),(2051,13208364209366475874383),(2052,9150512907099087233144),(2053,13208440770560141221967),(2054,120410818961567),(2055,108208011494538641071399032),(2056,614088990132070371943286292570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476098,get4 s2476098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24540a6caaf1249 0x28e45b786910bf2 0x7765578922830f 0x61e5b781871226) (w 0x2bb40fec21d0cf5 0x16941b1818685e3 0x3c4a0c3c14b0252 0xbf62fc869117c2)) (q (w 0xdf640d888b122a 0x24cc411889305f9 0xc6415888ee85fb 0x1a54623897b0376) (w 0x27cc0408ae1148e 0x1d744d889fd0efa 0x1f743f187db145e 0xe7c5c4866901ae))) (q (q (w 0x2dbc1be87ad05fa 0x19ec0aa808c8563 0x27f456a82f10cf2 0x1f743ed8a2f142e) (w 0x20ac48989490cd2 0x2dbc158889b10ca 0x4a40a581871f2e 0x2582046c5050b4a)) (q (w 0x4a40a5808d2022 0x1ad41a1408d8a0a 0x52e6c0808c8253 0x321a0c3cc690b5d) (w 0xb2c158c88f06fe 0xbc66ab808c8597 0x1f6c4fe8f950d55 0x52c48a82f10cd2)))) (q (q (q (w 0x2dbc0a642fd8b4a 0x4a62438128829b 0xbf40a5808d029a 0x3fe41658b9e829b) (w 0x1f6c3ae89b113fa 0xb2e33485f90fc6 0x27f442f82a91585 0x1f6c6cd8dcf1362)) (q (w 0x19a40ac8ef10fc6 0x121c5068f3319c6 0xbf40a685f90596 0x52c17885a516de) (w 0x244c5b781dc829b 0x2340a5814d0252 0x3ea43ff41298b4a 0xdfc4aa894d1e72))) (q (q (w 0xbc448389191252 0x5362d2814b0252 0x1f3c61081d11e29 0x3edc20084e1020e) (w 0xc1c71182db185e 0x12c428c8ab70272 0x338c051868b090e 0x366c26c41dd941a)) (q (w 0x338c0ac81dd1f1a 0xd0c620806d0c9a 0x4a42d28a0d0a32 0x2340a684870296) (w 0x4a600a80d2811b 0x14720a5c47311cd 0x29820a6c51915b6 0xfcc49b85ad1d22))))) (q (q (q (q (w 0x25342aa851906c6 0x14720eec919090e 0x9b458642a987e6 0xbc612982e28597) (w 0x193c17eca010bb1 0xd8e54189628687 0x2abc48e437d811a 0x155449689630b4a)) (q (w 0x110616288c88873 0x10e404689631aee 0x25944c088e112a2 0x3fb4046837d0fe2) (w 0x23604689631efe 0xdf65f78e8b0d75 0x13dc6b544398dbe 0x11165b486828887))) (q (q (w 0x11de49a821b1271 0x11e6493821b1255 0x3eaa24ec4690a95 0x6d47db84a99356) (w 0x12746ae44c9836e 0x132624684e30992 0x255a270c06f15d9 0x102474d867b0b5a)) (q (w 0xc0c2348f5907e6 0x285c27082e91ab6 0x16a433487dd0f66 0x14c62aa808d10d2) (w 0x3d345fe8f671e5d 0x372402a80150ad6 0x16ee0db848d06e6 0xf54268886d0a35)))) (q (q (q (w 0x138c24683e30a96 0x25747cd890889a3 0x3fc426884768ba3 0x216c6158b450c06) (w 0x339445188a1120a 0x27cc7fc85d10436 0x280c50b89b113fa 0x1f743f187db145e)) (q (w 0x16a423c86690aaa 0x14c404686b910d2 0xd247f886948a63 0x1f0431c86410bee) (w 0x27f45128cc70cf6 0x11cc5018a170f8e 0x24c43ee87e30fb6 0x20ac432889b0cd2))) (q (q (w 0x132426843499246 0x248c550852d0692 0xf14298894b129e 0x23435c88690b52) (w 0x134616088b08693 0x138c2a583d5178d 0xf5604685a90d72 0x86c298c2c111b5)) (q (w 0x1afc1918c908ba3 0x9c434986910742 0x237c2f78a4b0546 0x1d342e8895d1152) (w 0x27cc3ed89fd08e6 0x26c47fc87dd145e 0x11dc2aa86690fc6 0x234434847907aa)))))) (q (q (q (q (q (w 0xb0446b42a38692 0x21a41a482a307ab 0xf742a542a3811a 0xd2627784870962) (w 0x23435c85a90546 0x17462b581a88547 0x38e2324c20b0351 0x253a326c493092a)) (q (w 0x1324485464f8f56 0x259450b86b914ba 0x132604685a90546 0xa1c2108cd11845) (w 0x285c33d867905fe 0x132433ec8e1035e 0x311441f88ad0a0a 0x1f74517896513b2))) (q (q (w 0x132615189510aaa 0x1b8c0ca87190361 0x2243a682f90de7 0x2b34384ca170cf6) (w 0x1ae41a4892d1816 0x155441f88ad0b52 0x2343ee8a2f13b2 0xa8c264896512a2)) (q (w 0x31144ec867d04fe 0x22b428287dd145e 0x25944a88555107e 0x23443486690546) (w 0xd263f08e488547 0x32a42dd862d0529 0x138c28d8def0812 0xaec47844c9891a)))) (q (q (q (w 0x19f615d88ee8b77 0x358c55b81331375 0x20043498ac30632 0xfcc33e89c30f6e) (w 0x37bc68b84c91d36 0x230a264c48d0a36 0x6d4549470d858a 0x261c31681310532)) (q (w 0x102465490050baa 0x138c28d8def06e6 0x68c5be4373891a 0x2f1c585836d0ada) (w 0xc4c26483731642 0x2f1a1b9c4e31bde 0xdcc2718ff507a2 0xdce151808d0b52))) (q (q (w 0xf4614a80c9130d 0x1a2a264c305156e 0x11a47fb43d187a2 0x379465486810e6b) (w 0x3240c58bc08f13 0x1e2434547a589fa 0xf0a3c4c9870452 0x12723d5c401080a)) (q (w 0xfa43d5842f0d02 0x32a4234804109fa 0x2dbc2708ca91fd2 0x3f22436c7a50f12) (w 0x401418688a38266 0xc34149497380ba 0x146c0988d309323 0x6d44ec8e430e22))))) (q (q (q (q (w 0x17480289910356 0x19a43ee8a2f0f12 0x26ee04685a90546 0x3cda270cb6f09c1) (w 0x2b0c349864d1b62 0x26ec74d84e1060a 0x1f743ed87b313fa 0x2342d4886d0cd2)) (q (w 0x1e221b9c2a306e6 0x3d6c2ef44e18f4a 0x26ee6f7886d884e 0x10b44ee900f07d1) (w 0x15cc030879b08d2 0x25342aa81ab036e 0x1a2c5c684fd0526 0x1f1c5644a018082))) (q (q (w 0x1ffc400879f1622 0x28041828907168a 0x17bc2aa82a309c2 0x1041b9894d12b6) (w 0x2642500c08d0b52 0x1ffc3cf85730356 0x1e244b98907168a 0x17bc2aa82a30b52)) (q (w 0xdcc4a6808d12b6 0x14644208fbe8f13 0x6dc0da8061084e 0x234151868b171a) (w 0x3e845be48418526 0x16b47fa81ab07e6 0x1e7c3d98ff30ae6 0x241c5a287ff0ffa)))) (q (q (q (w 0x15542d48841060a 0xa8c4aa894d0bde 0xdcc4ad8a010f12 0x9b45a84373811a) (w 0x1a2a3c4c31f05d6 0x29ec4714841930e 0x3fcc5194973968a 0x18e422a85550bde)) (q (w 0x28bc3e389b11403 0x19a42f787dd0fc6 0x2342d484fd0082 0xdcc046853107aa) (w 0x28ce2aa8aec943f 0x9b416886631805 0x388c4828789063e 0x45a3c4c2e90e6a))) (q (q (w 0xa8a529c18b02c2 0x1f1c5004a5b8d16 0x1ffc400879f1622 0x228c4838b451403) (w 0xa8c27e8a5b130e 0x25342f785a90082 0x228e50f808d12b6 0x11cc1ca8ef5126d)) (q (w 0x1ffc58886f91496 0x24a4483826d168a 0x8a439a8ff51c46 0x261a52dc5ef0aaa) (w 0x10427e8a5b14a6 0x1c9415a81c094a7 0x2740cb823d0d8e 0x292c1ad8f1d059e))))))) (q (q (q (q (q (q (w 0x2c4437c873f148a 0x9b45a287ff0ffa 0x21bc41b8907063e 0x8f62f7855511ba) (w 0x256c46e8a531145 0x2342d48a1f129a 0x7821adc3730546 0x2c4442f48a3838e)) (q (w 0x271c0f087b50376 0x294e0f6807d043e 0x8a421787ab07d1 0x388c234849d0d02) (w 0x323468b8a5305c2 0x2d1435589070632 0xdcc15184fd1402 0x253474d85a90082))) (q (q (w 0x287c4ad835b12aa 0x4ec03a435b811a 0x1eae71687dc893b 0x3b323c4c78911b5) (w 0x1e242f78fd9168a 0x1cfc4fe868b1c46 0x19a43ee87db0fbe 0xdcc1ad82290e6a)) (q (w 0xcac04685a90546 0x26e239ac35b06e6 0x271c522879503da 0x26c43318493092a) (w 0x1f743f187ab0f66 0x236457686690356 0x3a6c160878991b6 0x23439a8b6f0656)))) (q (q (q (w 0x314a39ac35b06e6 0xb144584795886a 0x1f7e16188c28f57 0x292c0d7841d0f29) (w 0x27645b08c650c72 0x28bc3e389b113e6 0x1e562f787dd0fc6 0x1eac1e287df0cd2)) (q (w 0xd6c39a8987028a 0x2342d482a306e6 0x1e262aa87888e6b 0x1dac38f82bb0381) (w 0x6b411c843508b6 0x18ec31c8a4b148a 0x1f1c4d8804f13b2 0x1f743f18795145e))) (q (q (w 0x3a6c3c4870d0cd2 0xdcc1ad83c50e6a 0xdcc195808d0b52 0xd6c1e6432b86b6) (w 0xcae195837311ba 0x15544ec83830ae1 0x258c270844086b7 0xa8c04685a90656)) (q (w 0xdce19589631efe 0x270c21aca830f69 0x11a421783f309c3 0x3dfc4ac85e7200a) (w 0x227c149470d8452 0x1cd6182871f92b2 0x37bc4dd84271951 0x27c43b283fa8f13))))) (q (q (q (q (w 0x1df442b819504f6 0x2bbc3d9874d1362 0xde43ee87e30fb6 0x302c77b86690702) (w 0x258c43b883f1276 0x24b44ac89510aaa 0x141439a890b0f12 0x110c220478992c6)) (q (w 0x3dfc4b18789090e 0xa8c2d483730e1a 0x2544046895f12c6 0x2d41c1408d8656) (w 0x2e5c11c863a8547 0xcae4d887c70be6 0x2341b9c60d19e9 0x1c3607680368707))) (q (q (w 0x3b24009800f0fa9 0x1abc04647898672 0x1eae306869c8f2b 0x1ca3efcef119c5) (w 0x3e9242bc3370bba 0x5ec68c489f9f9a 0x26e65068ce31de2 0x5f40bd889f0a41)) (q (w 0x26ee19e8d84913f 0x1a7e30d833b0d3d 0x354c28c8c411371 0x26e60468795090e) (w 0x372c30d84e31071 0x1a8434e889f1e62 0x3afc3c34a01891a 0x186c18c817b1852)))) (q (q (q (w 0x4646e5869d1a32 0x3b146954a1f8e7e 0x372c68c8da11b9a 0x11c42498495161a) (w 0x1f743ed8a1f0a36 0x3c706813c943f 0x186c0bd8ead0aa2 0x372c34e8d190c96)) (q (w 0x2343ca89b91402 0x140c086829494a7 0x192c76c8ead0aa2 0x124c34e8dcb0826) (w 0x287c529851b0a3a 0x2804334838316de 0x4364dc808d0f2a 0x24e41c1caf11685))) (q (q (w 0x26c4086894f1236 0x1e5450086690fc6 0x2b9a086c5a5011a 0x2432321c69d0c86) (w 0x192e491891f1686 0x4c72e8b430f31 0x186c6288011001e 0x190c08649b98bca)) (q (w 0x16c2086c08d0f2a 0x7b43b085af087e 0x55410e82e10dbe 0x2ba4011842105d2) (w 0x8e33c884f0cf6 0xce46e589b90d39 0x19a43f189b11a32 0x2343ca8a01021a)))))) (q (q (q (q (q (w 0x126c384410d8b4a 0x108410e81551846 0x226c040888a887f 0x213c6a6843e8103) (w 0x285c517867b15d2 0x1c2619d8c208b63 0xcf419d8dcb1841 0x255457881dc8ec3)) (q (w 0x1abc0868d530f56 0x1fc433d41dd811a 0x23cc13987ab8df2 0x11cc68c82ef0ec2) (w 0x280449b81dd1252 0x25342aa808d0d5e 0x7760868961120e 0x77404686a70c85))) (q (q (w 0xd26206834883bb 0xce461087951b95 0x43404681dd066e 0x285c3d98022821b) (w 0x43468c4023945e 0x1f7c506410d811a 0x338c0bd8ef083bb 0x56c18a4643941a)) (q (w 0x5cc0ab8f348f2b 0x213e4d580708fbf 0x5324dcc6631309 0x26e43f34a0180ba) (w 0x43403c8a011373 0x287e046840d0c46 0x13bc529cef10965 0x16a452dc487141a)))) (q (q (q (w 0x287c2ed822900f2 0x11cc3e64a83821a 0x2424495893911ea 0x12341d78bc28f9b) (w 0x179c52e89049527 0x1ecc33d8b7b0b5a 0xbbc4804aaf942e 0x1f7450b8aaf0cf6)) (q (w 0x1464561c3f30cd2 0xfcc4d44ac996de 0x1ecc4d889c31632 0x19a42f387dd0fc6) (w 0x26a64ae894f12ae 0x5341ec81570a99 0x118c03c84530a3a 0x2dbc4d48ac307b3))) (q (q (w 0x4342d48463143e 0x221c4e985b09353 0x1d342d782cd133e 0x19ec77d847116f6) (w 0x2dbc2828ac90cf2 0x285c227869b0bca 0x26a433487dd0f66 0xb360868a1f011a)) (q (w 0x7042d8c7270ed1 0x270c14e8cdf032e 0x265c4e3832b1ffe 0x253c4ab87cd1d7a) (w 0x1ecc4d882cd12ba 0x1f743f187db145e 0x2a4c4d485e50cd2 0x10c450f8b6f1506))))) (q (q (q (q (w 0xb3608685a90a0a 0x1a8a393cde903b9 0x3dbc47849a982f6 0x10fc5b049d39d6a) (w 0x28bc44389d90cf6 0x19e44c08555142e 0x14144f98a5d142e 0x27ce3ee8a17145e)) (q (w 0x287e0bb817d0229 0x4546b6833b1b29 0x88c18a4a83943e 0x3bc1564a939332) (w 0x353a564cf3f1587 0x38ac4804ad18576 0x36124f9c66913e6 0x1a8c7708e830676))) (q (q (w 0xaec15588f495ab 0x179434d857f0376 0x26c44a7855515aa 0x27cc04682cd0fc6) (w 0x37c46ca42cd8cd2 0x123444f8fcd15ab 0x10343f34adb84b6 0x1a8412d89ba95cf)) (q (w 0x7042d88cde9377 0xcac4b585ad053a 0x255c75e8def0f9a 0x14142188623089e) (w 0x26c42f28b9712ba 0x2b6c35045b18aaa 0xf8c0b98a5a95b7 0x53252dca0d1d42)))) (q (q (q (w 0x1f343ed4af182ae 0x16c44dd87cc9617 0x1f6c51787b31ffe 0x2b6c33487dd0fc6) (w 0x27cc4a785550d3a 0x2342d482cd14b6 0x157442942cd821a 0x15323e6c3f30b63)) (q (w 0x378c28c418b8316 0x188c20683d890a7 0x23f46a1890287b3 0x27ce480890511f2) (w 0x18ba52dc4e701f5 0x18ba56dc07900ee 0x10842b84b21889e 0x16f442382ac8843))) (q (q (w 0xab44cf80368b7b 0x2c9e341869b108f 0x56c7af869b0d0d 0x261c2da851d025a) (w 0x1932096c623164e 0x34b2564c48d1592 0x1f7c28e8b278b6a 0xf8c66b86230c4a)) (q (w 0x43404685a90d52 0x56c0304b4f859a 0x2d5619d86a296a3 0x3d6a5e0c0791de5) (w 0x361c3504bc38616 0x14725e3c519089e 0x1aa45e34bc9889e 0x2f246c34bc799ae)))))))) (q (q (q (q (q (q (q (w 0x125434386a11a72 0x1aa466b8adb178e 0x2f262278412978f 0x2341668b4f178d) (w 0x17cc5ca42cd821a 0x2fe449b45f384c2 0xd5c04e8f00969f 0xb3c37c819318fa)) (q (w 0x23cc139831b05a2 0x1a8a04ec86f106e 0x31e21abce830e12 0x9cc1778a5d0636) (w 0x4641ab88f30e13 0x241c04689850a36 0x1be25e6c2cd12c2 0x1fc45f0c3571ee2))) (q (q (w 0x241c4b08a5d07b2 0x16a40468bcd08e2 0xb344a68555021a 0xf6466b808c87b3) (w 0x46c1388e8087b3 0x1b2c00381b1063a 0x337c3b4871d00a6 0x16c420e83550866)) (q (w 0x1edc0fa89d90c72 0x17cc131879f0f8e 0x1fc43f98e991656 0x258452e82ef172a) (w 0x1554452886f106e 0x46e4aa894d0bce 0x14144ad83d919ae 0x23408682cd120e)))) (q (q (q (w 0xa8e05d82a286ab 0x2c3c2d881190551 0x198437b87430f6e 0x16f433242a984da) (w 0x308419e885300b6 0x2b2404686250c46 0x27642b8809d067a 0x1fac2f9879f0e7a)) (q (w 0x258452e82ef0fe2 0x1554086890712b6 0x188c61085ab129a 0xb341aa808d0c4a) (w 0x1c447b0851a813b 0x18943118c211062 0xf661668355011a 0x4b646e812d1dfd))) (q (q (w 0x17241f281a503c1 0x401469d84091fee 0x26444c382930452 0x12543e7812d036a) (w 0x2741ec86630926 0x4342d4808d0c4a 0x46a04ec2cd06aa 0x234282809d178e)) (q (w 0x434166890712b6 0x1a846f88d86813b 0x47c4bb410d8d3a 0x6f41d181bf12f6) (w 0xe041bc857d0afe 0x1bdc330871b1362 0x46e139855508e6 0x2972096c5a30139))))) (q (q (q (q (w 0x10040a642cd9382 0x23820a6c07900ba 0x1b428c43559ba2 0x13941ecc48d099e) (w 0x6ec18c82aa87cb 0x67c01c45bd8d56 0x2bc0d58a50833f 0x19861bf82950526)) (q (w 0x2b2a3a1c273197d 0x3b9c5a947cf8356 0x1be4360857090a7 0x15043f889770f3e) (w 0x36bc52e86050c06 0x21ac45089271fbe 0x155449a895f1066 0x25ee75d890a8d83))) (q (q (w 0xdfc38d82790d81 0x15544938eb5122e 0x4b44bd809d0b4e 0x24b4429891c8d83) (w 0x25ec36089918436 0x1b0604e85a7025a 0xcf46af8d95055d 0x2afc4e9877e9383)) (q (w 0x3ad475188c311e2 0x29724e9c905126a 0x294647d864b164a 0xbbc564c2631729) (w 0x222c48788e50236 0x214e429881b10aa 0x214c47e8da711f1 0xcfc0b189d314a2)))) (q (q (q (w 0x179431286231382 0x3e7c35689d70d3a 0x4b42aa85a70d82 0xdfc77e4acb813a) (w 0x1462592c92d123a 0x113c4eb8bc10c9a 0x3e7c356869d1b0e 0x13ec338464d813a)) (q (w 0x2b2c32686c09657 0x169c48d46c1825a 0x2744b285ef1b4e 0x246a565c12d12ba) (w 0x1a742f28da71656 0x24ac49c8acb0d5a 0xa5a360c09d0d82 0x148403c81d91de2))) (q (q (w 0x3dc03683bf055e 0x19942b48fab1cda 0x123441885a7025a 0xdfc48e4acb813a) (w 0x96c41c4b95925a 0x43434e889f1b16 0x169c1ec866b0d42 0x20e6246809d025a)) (q (w 0x1b0404e85a707c9 0xc6479189968d83 0x227e15782ad0376 0x2f3624384f10961) (w 0x2fe62ed8bef8452 0x1a746c486231381 0x2562600c6a117fb 0x369a60ece9b0bce)))))) (q (q (q (q (q (w 0x1e47b14c458bde 0x25ec4c889d2988f 0x17bc4b24c538aaa 0x24e46d38c7992ba) (w 0x9b438d4c919236 0x245c46d855506fe 0x26444bd89271d6a 0xdfc48b499192f6)) (q (w 0x3662652c571124e 0x3c3c5e64cbf8d5a 0x1b0404e8ccb890e 0x28340b98726999f) (w 0xf767fa83dd1982 0x1b0604e86c1199e 0x15c4252878f058d 0x25dc3cf87770e76))) (q (q (w 0x17dc2a087f10dde 0x36fc6d78a5d167a 0x11cc2d3891306fe 0x199c14e8acb1262) (w 0x226c432882b013a 0x254449189011296 0x9fc09686c1129e 0x1b0c04a84a48e4f)) (q (w 0x5a43f886ef0eee 0x1c246d78a5d0bee 0x2cf42ac855b1b7e 0x219441584730e36) (w 0x252c13989511136 0x23b42d3891306fe 0x4b4480894f0e4e 0x1c9e3608923013a)))) (q (q (q (w 0x169c39383e51261 0x1a4a393c6c1013a 0x554179845717ba 0x3ebc5528c370c72) (w 0x21f41bf87c30ffa 0x20ac5b785a71226 0x3a6c491889b10ca 0x25444a787271292)) (q (w 0x1b04480812d1296 0x2d46614727813a 0x2d7c04784a50a5e 0x24c42b881af08e6) (w 0x244c1f2837f17fe 0x1fc43cf87770b4e 0x2194415809d1582 0x1b044a789011136))) (q (q (w 0x1b04491872711ae 0x300415c88ec811f 0x1ab44eb88bf0c9a 0x23c360812d1072) (w 0xad4476408f813a 0xf746208eaa816b 0x23e047809d179a 0x2caa096c6b11c5d)) (q (w 0x8bc14943dd8d66 0x10ac7c18a008c9b 0x1a1c3418ca9084e 0x23c04e86c18d66) (w 0x10341f1846e8e4f 0x56c0af851d0aa2 0x8c45bf830f0bbe 0x1acc34386830686))))) (q (q (q (q (w 0x23e04e808f0e4e 0x2dc428e84470aa1 0x19ca04ec15b02be 0x564069434389da) (w 0x2c0437b40d38146 0x2df21f1c4730aaa 0x12542498d49033e 0xa540db8794888f)) (q (w 0x1c9e28d80d3052e 0x2f4c3fe4447888e 0x34923c7c85b0e77 0xe7c3a14795811e) (w 0x247449d88c911ee 0x5d40c647439816 0xe5422a83e682eb 0x15c42be863906ea))) (q (q (w 0x1e7c58887c709f6 0x17943f887f314a2 0xbbc356869d0cf6 0x249c23c8555125a) (w 0x1e5404788fb1246 0x230c15c88f087cf 0x280604786729073 0x1ab43364a5189f6)) (q (w 0x2b2e27d86729583 0x96c4298163067d 0x1d0c7cf869d0bca 0x1d0e2aa89d30436) (w 0x23c3a184ff0ce9 0x19d652883e70f2a 0x19d43568a6718a5 0x19d65288795011e)))) (q (q (q (w 0x111a3a1c08f0cdd 0x1ab44c8867309fe 0x1e5404786750e86 0x8545f5444794a2) (w 0x31846d782cf0a82 0x1ab44a88b3d1f16 0x2ffc2b8865d0cde 0x1fac3cf89fd0e7a)) (q (w 0x2974297852d0fe2 0xbbc239837f16be 0x111c4a589311226 0xf9c3ca808f14a2) (w 0x2404560897a888f 0x17946d388f909f6 0x25ec47e86ad0d3a 0x1e5404784471202))) (q (q (w 0x11e449643e787ce 0xf9c2728a00888f 0x134c65f8db687cf 0x19ba23cc48d09ca) (w 0x1d0e04786758d5a 0x1d0c6928acb1921 0xf9c495894f011e 0x31e47a48a4a8e87)) (q (w 0x23c4ef896512ba 0xe54272894f1212 0x1d0c23c848d1b6e 0x2f0435143e787ce) (w 0x1e562ae8cb88e87 0xad4429c2b91161 0x15447f2851c9323 0x28063fe869293a7))))))) (q (q (q (q (q (q (w 0x2dc2528cba7123d 0x57c0ad855108ce 0x1a1c3418b7f0bb2 0x1ac1f3812d0d62) (w 0xc3a035c3e70d62 0x1a0c1188b7f013a 0x2761f386c10d0e 0x23da096c4270bbd)) (q (w 0x3df447646b18572 0x2c061b8856c9583 0x2c3a5becb6f0e99 0x2e9e18f8b4517e2) (w 0x2761f386b30139 0x154427d840d08dd 0x56c0af866d0a3a 0x1a1c3418b7f130e))) (q (q (w 0x1ac04e86b30d82 0x1e1a035c08f07ce 0x6fc75b409d867a 0x11cc43841bf8bfa) (w 0x71c19d8e5a87cf 0x5cc6ac446f933e 0x21c620c8cde8d83 0x3faa5eec6631ee9)) (q (w 0xb2457a44198832 0x218e2b5886295eb 0x2baa5f8c4851ba5 0x136c5a34aeb8ace) (w 0x314e1368f50986f 0x215a60ec57b1839 0x121474448578c4a 0x270612d89c0997f)))) (q (q (q (w 0x161a661c20b1c39 0x4c40645879b2a 0x333e2428f0c901b 0x3aba668c4851e11) (w 0xe8c60d4cd38772 0x1d4627887509837 0x23a266fc53f1add 0x21c3e04ce39c06)) (q (w 0x47e607811e8f83 0x144a607c6351839 0x123c669451388ea 0x1d463598750983b) (w 0x128a669c1af13b1 0x9b43d540bb8176 0xbac494893708e6 0x2c3a3d5c06b120e))) (q (q (w 0x1eac4b0431d863a 0x1d8435047ab80d6 0x13f42368bca8ec3 0x25342aa87aa9797) (w 0x13f446247ab80d6 0x246423682bf0a96 0xf8e13686b507c6 0x2f1c154831f12c5)) (q (w 0x256c483894d0b56 0xbac13f823c8553 0x153a11ec95b120e 0x24641e684fd0312) (w 0x18943118da71842 0x258c66b86a90bca 0xf8c1548955047a 0x24dc4948473129a))))) (q (q (q (q (w 0x15543d5806b120e 0x1bda11ec06b129a 0x179c49242a98f6e 0xf8e00887d4879b) (w 0x1e623d5c2bf1165 0x346600780130022 0xf8e007801307c5 0x2422693ca711089)) (q (w 0xafc4644d2b92f6 0x35263598aba9a63 0x8ea6acc2bf1175 0xcec6c7423b93da) (w 0x2aee35b8aba9adf 0x23d26d0c4fb1451 0x82c0384da99eae 0x17942ee4db1881e))) (q (q (w 0x36d634a86910632 0x172a3c4c3370f11 0x82442b8569081e 0x103c76e48578c4a) (w 0x14062808a289b9b 0xe3c03b8dcd109d 0x4ec67c484f8272 0xce4427485790ae)) (q (w 0x33e678081f6909f 0x157a6e8c3390d41 0x3264107455f8742 0x36545b18d4e9ba7) (w 0x372c6c24b639672 0x111e22389229bc7 0x3a606080e90159 0x267a6f3c2770d85)))) (q (q (q (w 0x9d46774de9866a 0x1ddc37c84a104ee 0x2ace3bb8ab299df 0x198234bc3190d2d) (w 0x3cc5474e038aaa 0xc5e11883169c0b 0x3f1a706c24f03d1 0xccc4064b1d963a)) (q (w 0x3224290480d8662 0x38767918ae09913 0x396a717c3311b1d 0x95c1564e399672) (w 0xbc41724e49855e 0x39962d1834285e3 0x7a2608cc11129d 0x28a273bc2650396))) (q (q (w 0xdc26c44e989d2 0x16c2f14e818076 0x370c46f4e8980ba 0x6326e1c8d711c2) (w 0x15442a58e9f09fe 0xc24711842b136e 0x1acc745c6870d06 0x1c40d282aa9d33)) (q (w 0xb9c64c89ab1f72 0x3732750c1390666 0x1c26e6c07700f2 0x373409c89ab071e) (w 0x3246648894e9d47 0x3aae47b8da911d9 0x3b046d88cc305c9 0x4e44d58ec70a36)))))) (q (q (q (q (q (w 0x1dc3198ea31b9a 0x3a6c53d463380f2 0x36c63f589fd14f7 0x1e7c37c826b1b2d) (w 0xc6414986930ffe 0x1c417182e50342 0x146c7eb840508e2 0x19ec17489ab1d3e)) (q (w 0x2dbc5928e9b1b62 0x111c7558c910c66 0x18ce74c8ea10272 0x303c788839f1701) (w 0x1e6400d87d70f92 0x124c2388e430f7a 0x3c944c08eb88f33 0x1ffc3fe8b11142e))) (q (q (w 0x12a23e4ce9b0d26 0x3eaa254c7111062 0x365a3ebc495133e 0x1ff43cf8a171302) (w 0x24725c0c6930ffe 0x365e4a8893b1b4e 0x285c33d82e91c61 0x1a4c5c08dcd8ffa)) (q (w 0x10342e585e51b2e 0x82c3eb8319101a 0x12a433184951f56 0x3a642238c910e22) (w 0x20361b885188faf 0x20347d581a70555 0x19943eb8b171d32 0x14647a5856c834f)))) (q (q (q (w 0x285c33d82e91042 0xcc43e486930ffa 0x18cc33281a70632 0x2c9474d84471922) (w 0x3f820d3c7d71d32 0x6ec58887c70c72 0x19ec16e87f10fe6 0x7fc17082e9045a)) (q (w 0x114c22a846100c2 0x3a6c28e81331e82 0x124c1e084950cc6 0x1a4a0ffc3910a2e) (w 0x7fc18c87c91b9a 0x69c24984951f56 0x1f5c3158b251d36 0x3a642238c910c66))) (q (q (w 0x7fe3298fb2834f 0x19ec3f589fd0d26 0x2e742f282e91b2e 0x145c17843918bba) (w 0x33ec1a385cb1986 0x12547d5820b0722 0x324425486630926 0x68c5804391888e)) (q (w 0x68e28c82930cca 0x1f240d18e310f31 0x19ec17489ab03fe 0x3aac1c88b251b62) (w 0x3a642238c91034e 0x86c46141a38c66 0x11dc49841a7917e 0xe4674885ac83ff))))) (q (q (q (q (w 0x24020a5c14b11d1 0x68c03543c19a56 0x7ec7dc80728347 0x68a0fdc9ab040a) (w 0x168c4ef41a39576 0x118611781b8840b 0x195a23bcba30d29 0x36840d144a99e0a)) (q (w 0x145e2aa8a048347 0x16ba2b6ca731f89 0x69c463462b8aba 0x194e15a8eaa8c67) (w 0x68c2728a2907c9 0xf966ca8e488347 0x274a3ccc9910f55 0x39723d5c44f0896))) (q (q (w 0x34643c48c511b4e 0x27543d58339066e 0x17947cf833908f2 0x68c03586ad0d3a) (w 0x1ae0d186ad1656 0x68e1de80390b1d 0x11e62c684510b1d 0x1e26227844d0b15)) (q (w 0x16741de803f0345 0x163c6af858a8347 0x1f262f489248f57 0x1f5e2ce81cd0b1d) (w 0x3a02406cbff1229 0x25f24e9c0130022 0xec2c7497d876e 0x3f5434940398072)))) (q (q (q (w 0x17a42ab89df8b5a 0x29ce12d8630940b 0x1eac12b89bf0b19 0x124c24a80389603) (w 0x113c2268aea962f 0x2e0602e8bd0964b 0x16740358b170cc9 0x3aa40354bd180d6)) (q (w 0x68c0354c9197a2 0x123400c80151596 0x1ac2ce8bd11922 0x245c2f489149923) (w 0x236462e88ce9987 0x10c0f44d2b91a2 0x2036574880c9b2f 0x36da2cac5951a49))) (q (q (w 0x1f244934d258776 0x11e60e484788f93 0x16745e8806b1922 0x26ac03a4bd180d6) (w 0x1ac5e885670aca 0x18c42ce8e069923 0x32444d5807300e2 0x2f442b185670aca)) (q (w 0x2f46035859500d6 0x2564648cc5d1239 0x374c1734db1925a 0x374e19088f49b9b) (w 0x37324e2c9c50021 0x19d45e84e4380ee 0x376a33ac06b0b3a 0x18a40e94e81866e))))))))) (q (q (q (q (q (q (q (q (w 0x74e00c8011077a 0x1462748c6210b95 0xe458b858f06d2 0x1eaa74cc59d039e) (w 0x24523d5c78906d2 0x3a7e2f4893316be 0x238c750c2b91169 0x19b6359866c9d5f)) (q (w 0x3ac60e78d691725 0x172a6a8c6211aa1 0x31042e38c411a82 0x3ade06184b69a83) (w 0x2f0419f82571af5 0x38e46af8e0c9af7 0x14842b4849c9c1b 0x121c311840d0692))) (q (q (w 0x3d2c592825c9d77 0x3afe0e78e5a84bb 0x389a12ec25d0a31 0x15941de4e278676) (w 0x3b7631387429d9b 0x1a82771c3691051 0x121c4d04ee78c86 0x146c02e8d9a9de7)) (q (w 0x3daa6cdc5190826 0x308277ac7890ace 0x2d8a270c5e509c2 0xa7468a8627201a) (w 0x26ac77a4ef79d02 0x13843f44ef58a32 0x339a270cf6b0f7a 0x13840e981c90c4e)))) (q (q (q (w 0x38f20e9cf4b07e6 0x74c6ff84b109e6 0x283428c89ab0272 0xa477b8e81090e) (w 0x33d2270c4871e1e 0x3bcc2704ce78c26 0x319e633866889c3 0x7342c68ecd0b21)) (q (w 0x1aa45b341cd8c52 0x190e32186a29bff 0x2dea766c9c312ad 0x1ecc766867b1386) (w 0xb344e14ecd942e 0x19a44aa8961120e 0x190c2f28ecd0fba 0x14641f98c411bfe))) (q (q (w 0xb3601484e1090e 0x13862b2856700e1 0x73619f8edd0399 0x73c703844d0b21) (w 0x73635181cd0676 0x5ec1de82571a69 0x28344c287111742 0x1a8a166c487059a)) (q (w 0x61401d8d9b1d92 0x29c0bc83bb0772 0x121c79d8a0d186e 0x39b412e40a7859a) (w 0x61603d83bb1dba 0x3a041a489ad0b0d 0x294a12ec61d0ac6 0x3cec50684db02fa))))) (q (q (q (q (w 0x2e8412e84871e1e 0x1a1a053c0a7059a 0x2e3463a40098012 0x7ac117865484bb) (w 0x227433442cd84ce 0x99c0db81ea8693 0x113c6af82aa8b0f 0x12ca321cd15066a)) (q (w 0x259a259c4871882 0x283428c81390c86 0x13cc7f34643890e 0x1abc5068ead0aa2) (w 0x104c5bc8f4a913b 0x1abc44e846b08ce 0x283409c84870a32 0x294e16288c6935b))) (q (q (w 0x38f468a83351bf9 0x121c28c80610802 0x28345c581330272 0x2c8263ac6431aee) (w 0xc0471e8d151bda 0x35dc243851918ea 0x190e05389ad0c86 0x3bc44d4cadb1351)) (q (w 0x146450680a70966 0x2abc3ee44b3890e 0xf5456dc55d0cd2 0x12cc2798e3b1dbe) (w 0x121c28c83f3014e 0x1a82259cdff0c86 0x1a7430d8f4b02f6 0x227423584670826)))) (q (q (q (w 0x146450684b30d5e 0xb1445f44b3890e 0x2b6e5298adb1643 0x38ea63ac2c5116d) (w 0x2db47734adb95b6 0x2b6c357889d08ce 0x29c32184b31aee 0x121c28c83f31bfe)) (q (w 0x179c1c889ca8967 0x13cc46243918aba 0x186c3ef854f0572 0x1d8423388f30d3a) (w 0x256c357889d135a 0x25544a689370722 0x29c01484b31232 0x121c28c83f3141a))) (q (q (w 0x121c28c806d186e 0xaec4764391814e 0xefc0bc89cc8967 0x3aea30dc7110a36) (w 0x190e311840d1392 0x7762438f0f03b9 0x215c3b0c2bb16c5 0x121c1c8898503ba)) (q (w 0x77409b8e9683bb 0x121c1c88711141a 0x1f7e4278c2083bb 0xe4401488570c86) (w 0x1c24483464383ba 0x258450681190c86 0x26146ff835711e6 0xa40ee84870722)))))) (q (q (q (q (q (w 0x7746108625113b 0xe4424389850052 0x3bbc4d88b42935b 0x2534483889d0bca) (w 0x24dc6ff89611232 0xa40ee80a70c36 0x121c3218985135a 0x167c0f140a78722)) (q (w 0xe4633d88de83bb 0x186e2b2856700e5 0x190e8028ca91be9 0x340a44ec7b30c55) (w 0x3fd405341fb83f6 0x63408586f4935b 0x11342a683ef02ae 0x2db4114807908c6))) (q (q (w 0x37fc28c85db135a 0x29c24384ef141a 0x178c2078f6882af 0x8a602e805b0fce) (w 0x4f603b88570279 0x328a56dca49129d 0x15ac1144c378082 0x1dc312813d00e6)) (q (w 0xec69a8eec827b 0x55a114cb390022 0x8a403884871062 0x4f401489ad06ea) (w 0x37fc24389850e22 0x1bd209ec157141a 0x2834277813d0146 0xcec0e8413d814e)))) (q (q (q (w 0x7460e78e0882af 0x2c02114c1c70565 0x1dc03d8ba10ac6 0x4f43578d528deb) (w 0x272c49140a7814e 0x4f648f8927121a 0x976343825d0d05 0xb2a4c2c59f1a01)) (q (w 0x2c2c33449ad8aae 0x2c0652e88fa941b 0x2c22585c02f0e0d 0xaec4734b098aae) (w 0x255c2ae8a0c9673 0x34067168a86941b 0x2462681cc5d11f1 0xdfc5464d5386fe))) (q (q (w 0x11e62b384789aef 0x30a423989ad0f79 0x3c00980110f0e 0x73c73d47bd9cba) (w 0xbc690885c935b 0x107c3c84c298066 0x319450e863b0c72 0x886110820e98cb)) (q (w 0x1c842d781f30381 0x2c3413d82790d7e 0x34863e086388e43 0x37d609c833905c5) (w 0x26b433181cd0a31 0x736351833d1486 0xb1419e8ac3117d 0xcf45614dfd98a2))))) (q (q (q (q (w 0x9cc2cd8cda9bff 0x28344a74e099212 0x34747518b62941b 0x2d325b1c29d066a) (w 0x2e8430e8563067a 0x30ac7e98678969b 0x274e00789d29a3b 0x1d0a6e7c48d1b9d)) (q (w 0x10046f747439be2 0x61603c848d030a 0x131a40ace4f1029 0xda41de4e2d8e62) (w 0x393e69e8b7a86d3 0x23d4736ce2b11c5 0x155c65c4e7b8576 0x11cc1398e9794ba))) (q (q (w 0x24dc479890712c2 0x2d5473d892912aa 0x29c3548e810c52 0x3aee19b86a29d5b) (w 0x7ee33d82e903f5 0x23d4441802311dd 0x2dbc33487dd0576 0x1aa47568505066e)) (q (w 0x39b615d8e6c8047 0x29c3548023141a 0x6d45ee40239d5a 0xc047dc851900e6) (w 0x9ac2d688dd07e6 0x1fc43f98b4f0f6e 0x26ac75d81fb1bda 0x157447980a71252)))) (q (q (q (w 0x256c2f386a912c2 0x8c4a689550d5e 0x32e452e43019d5a 0xc04483827317bb) (w 0x25344b084730aba 0x24a44aa893711e6 0x3ab405386a90046 0x2d5412c8af88047)) (q (w 0x8e6b7802284b3 0x12344e68a5b099d 0x296e74084b28603 0x2c643d48a1703f5) (w 0xc041ca8ee114b6 0x1aa403b80231356 0x296e33e86af0b76 0x246c581cb030cd1))) (q (q (w 0x139c71e4ded92fe 0x1ec60e8d9b14b2 0x37ba60ec48d00ee 0x2a1c5578d9b87e6) (w 0x307433e84b30aba 0x1aa43578a5b1dc2 0x96612c84b38046 0x1f7252dcd1714a5)) (q (w 0x14641f986691d9a 0x12cc5aa85e504b2 0x966011848d0d52 0x15743db8d9b0b59) (w 0x1a8c4a687f30bca 0x255419b8e8103f6 0x8c354825912c2 0x12ce7d685b083f7))))))) (q (q (q (q (q (q (w 0x1edc19d8ddb129a 0x297438487f311e6 0x2dcc08c81fb120e 0x9644aa896112b6) (w 0x1abc3548023091a 0x7ee314869c8047 0x1a8212cc7b30965 0xcec35044b39dca)) (q (w 0x8e01184b2950f 0x2abe66b825b0d41 0x3b8260ec59f1dd1 0x38d45294d9b8d52) (w 0x34543138d850272 0x294e0118d9b0d52 0x366e2398e0911e9 0x1f745178c1d0399))) (q (q (w 0x3a0c6c2859b0cd2 0x29c49589391b36 0x73434d8b92839b 0x29c49589391b36) (w 0x12346f641cd8d52 0x24ac0118a53039a 0x7363548957014e 0x1d34655872d030d)) (q (w 0x15fc1d084730f66 0x2be447a41878aba 0x21cc41d82c9030e 0x1f7449c892b13f6) (w 0x15fc0dd87c7160e 0x29c33487e31362 0x255c4a785e70aba 0xaec390418792ba)))) (q (q (q (w 0x26c42bf81871212 0x1f8c3ed83a10f66 0x19a423989fb0fba 0x20ec053892b1272) (w 0x253c2f3855d10e6 0x34520c3c95d12ae 0x1c86770869b9be2 0x36143908a5b0e85)) (q (w 0x7340c38b731352 0x73601186af0d52 0x28fc0118dd10ec1 0x3b1c4db8fd68e43) (w 0x2dc24fdc6a102f6 0x1a1c69c851d136e 0x8c51f8721001e 0xb6c343472193f6))) (q (q (w 0x1a8466b844f0a3a 0x27ec011876105b7 0xf8c3de898894a7 0x294c5e389b51d0a) (w 0x27ec01180a70e42 0x1c8456a89cc8e43 0x335c35089fb137e 0xce46cd47218046)) (q (w 0x1a743508d851376 0x29c49c892b147e 0x378a4c4c1870f7b 0x73439089891ba2) (w 0x378c0c349898046 0x1ef44c48a0d16ee 0x8c0e68721014e 0x373c6f889d2830f))))) (q (q (q (q (w 0x61c24686a10d3a 0x37d20c3c023039a 0x2a7c0e6c67b05d2 0x1c860c380230ec2) (w 0x155c577843f1589 0x260433c867b145e 0xb7c28e443f942e 0x6d42cf81a903a6)) (q (w 0x189c35184790392 0x1e44d58f6b0ace 0x34544b381d38046 0x1f723dec7210c4e) (w 0x1f1c690443f887e 0x19a43ee87e3142e 0x23b440985e71a86 0xba45d48f6a92cf))) (q (q (w 0x2be454f89ab0cf6 0x1ef415d8967066a 0x26260c387210862 0x37a42f28ef91a01) (w 0x262415d88f11a2a 0x19a2390c7210d5e 0x1c844118893087e 0x345221fc1870a0a)) (q (w 0x26c433e8af90492 0x10fc4a486690fc6 0x38ac47d42498f7a 0x1bcc577443f814e) (w 0x205c44382f91c9e 0x297433d808919c2 0xb0421f8473153e 0x18e221fc249030e)))) (q (q (q (w 0x38ac47e46f388b6 0x10fe1248187087e 0x92421f8b7b19a9 0xcd41804249830e) (w 0x37ba21fc3bb192a 0x4ec34d8301089a 0x12345b9813913a6 0x38f2226c2490046)) (q (w 0x27342738e75171e 0x373c0bc813714b2 0x2dcc246818513a6 0x1ef616288b48e43) (w 0x19a43ee8a1714ba 0x26a44e987431a2e 0x2dcc24686af0e42 0x9240c38023089a))) (q (q (w 0x374451f87608493 0xaec4b388e8889b 0x208e19a86a08e43 0x11343b084310e42) (w 0x372c2dd444d9ba2 0x11344118dd10ec2 0x113601181870492 0x113412488230cf9)) (q (w 0x27342738c88889b 0x274c4df8f31089e 0x113424686a10d3a 0x9240118dd11046) (w 0x1c865bb83e4889b 0x113412480231cda 0x2bc42a84187830e 0x112c22780790a3a)))))) (q (q (q (q (q (w 0x9240c387618d3a 0x317448c4187889a 0x271c0f682e68493 0xce409c86a30bca) (w 0x25540e687f30f6e 0x1aa44b080231842 0x9cc63541cd830e 0x24a449b847311e6)) (q (w 0x25540538a5d0fe2 0x11360c386a912c2 0x3084226833d1725 0x61c0e689070046) (w 0x18bc2ae8be0889b 0x29743f8844d129a 0x24dc23981cd120e 0x1abc05389290046))) (q (q (w 0x61c4aa86a912c2 0x1c245c788f2839b 0x4e44e689071cea 0x4644d48179026e) (w 0x25840e68b731b9e 0x61c61086af0d52 0x3a5c4aa41378046 0x23cc13989fb12c2)) (q (w 0x4dc5bb8dd1120e 0x24dc23980231842 0x73605381871252 0x4dc0e68dcf0d41) (w 0x8e0c380231842 0x1c6c13581d311b9 0x25542cf8d530aae 0x29c494893708e6)))) (q (q (q (w 0x8c31386a31782 0x3bd209bc18711e6 0x189c3518bc11df2 0x8c09b84790046) (w 0x7364d68248826f 0x51e0b281471865 0x29743f8879f0399 0x1a8c09b8335120e)) (q (w 0x29c01189290c4e 0x61c4aa86a912c2 0x63c3948212826f 0xbe477c863d0dbe) (w 0x19ec52e8fbb0f82 0x14bc29689cb0c56 0x1ea43e187b50fe2 0x10c462a86f91b3e))) (q (q (w 0x5962f3855d08e6 0x1f1431582130c75 0x2c643d48b110f66 0x1ca435d83a10bce) (w 0x338404482f90dbe 0x9dc43781cd8cf6 0x25340b2827304ea 0x1aa44b08937026e)) (q (w 0x255401186af12b6 0x20dc45280a71252 0x1d9443841d3830e 0x33e2124cb610abe) (w 0x2c442af81bf160e 0x1edc31587c70fe2 0x16c2226c5e70fe6 0x1e7c58887b70492))))) (q (q (q (q (w 0x74c31ec7f10fe6 0x179c218886f0a0a 0x25340b2827504ee 0x1aa44b08937026e) (w 0x255401186af12b6 0x20dc45280a71252 0x37a47b541d3830e 0x8c52e89071356)) (q (w 0x1ca60c386a912c2 0x2c1c4388fbd03ed 0xb243e38b610656 0x16c43cf84310a0a) (w 0x1edc315819b0fe2 0x74c47987290fe6 0x4dc4a681650bce 0x256c3548961126e))) (q (q (w 0x24a44aa80230d5e 0x61c41b88a5014e 0x241c13d82488ecb 0x16c4315819b0eca) (w 0x1fcc3cf8b110f6e 0x21bc28287290fe2 0x25340b285e70862 0x1aa44b08937026e)) (q (w 0x255401186af12b6 0x20dc45280a71252 0x4de0c381d311e6 0x253412c87a91631) (w 0x4ec180843f072a 0x256c01180790e86 0x12340c389550d5e 0x37ba0e9c13716e6)))) (q (q (q (w 0x25343f987b70f9a 0x1a6c483818514ba 0x256c4b0813703a6 0x61c4aa86af0d52) (w 0xb6c5e341378046 0x20dc0e64185947e 0x24dc4a688a510de 0x24a44b08a3f0592)) (q (w 0x18d40c2818712aa 0x11340538023026e 0x9d413b82c910de 0x28fc49b894d02ca) (w 0x4dc31a818512c2 0x29c49489550046 0x1d840c38837114a 0x61c4798023026e))) (q (q (w 0x9ec13c863c839b 0x208c483816514ba 0x20dc2828937039a 0x10c449488a510de) (w 0x29c51f894d0bce 0x4dc31a818512c2 0x4340c389550046 0x8c09b8a3f0c6a)) (q (w 0x4346e5895a821b 0x8e09b8023030e 0x43642b884f15a1 0x4de01186a91cf6) (w 0x27342718711077d 0xcec5a6416594b2 0x18945aa41859742 0x61c0c28dfc830f)))))))) (q (q (q (q (q (q (w 0xb1456188b8839b 0x61c05383e3067a 0x39746ff88ba83a7 0x74c0c382c507ce) (w 0x179455e82aa83a7 0x19741f28e83067a 0x4dc0c381cd03a6 0x3e44e941cd8046)) (q (w 0x61c0c2848d02ca 0x8c09b81cd03a7 0x14846ea849c826f 0x188c4e48ef91c8e) (w 0x1abc4dc41cd881a 0x188c0a68249881a 0x8c09b86a9039a 0x9662318ba4826f))) (q (q (w 0xb6e66b8b271d8d 0x379455786a10c6e 0x215c5b1810c8603 0x1484271806c821b) (w 0x1c821f1ca59139a 0xc040868e7b1b12 0x5f40bd83e2821b 0x123435084b313a6)) (q (w 0x8c09b810c8603 0x43601181371b16 0x43401188570fbd 0x1c242468c02826f) (w 0x1bd47ae859f077a 0x258401187110ac6 0x4343548137120e 0x354c4f3891887c7)))) (q (q (q (w 0x23146bd803d0082 0x23cc49489370572 0x4241ec403d929a 0xae46bd88c50082) (w 0xf8c047803d02ca 0x18943518dab0eb6 0x2584053802300ee 0x1aa409b890711e6)) (q (w 0x724760403d821a 0x1c442cf83bd1a6a 0x2372047c0231742 0xad458b87e901d2) (w 0x2314047858d0392 0x1c442b18c210572 0x187401e8ba1196a 0x43409b88f30046))) (q (q (w 0x8c5d08cb516e6 0x46a047c03d026e 0x2534452886f106e 0xbbc4ad85e51592) (w 0x58454940e982c6 0x198c0da8293052e 0x1c4465a851b1d82 0x8f446e80e90d46)) (q (w 0x29c4948023126e 0xf4610890711e6 0x1aa409b8961011e 0x3b4208dc6af021a) (w 0x23c08d816501e2 0x8c479803d1842 0x6547a2403d821a 0x1fc44ec857d169e))))) (q (q (q (q (w 0x3bbc33d89a51362 0x229441b85550be6 0x24dc4a682ef12b6 0x74c2f28c2102c6) (w 0xf41ab8185030e 0x29c35789290046 0x1aa409b890712c2 0x3a44b0403d821a)) (q (w 0xcf416d890711e6 0x18943068c210672 0x29c494869d0d42 0x8c5ab8301126e) (w 0x1a7201ec10d007a 0x73466b814d0492 0x8e011803d0c46 0x1ab401ec2bd00d5))) (q (q (w 0x24a2011c0a70046 0x1c743b8408f9aa6 0x16b2053c45b0362 0x17a44e140e98866) (w 0x46e678806a821b 0x4de26980f113a5 0x251a0a6c6b30d05 0x2e5435e416588ea)) (q (w 0x308a0c2cc0b125a 0xbfc3a686e30902 0x19e433d8421050e 0x6b46588a170aae) (w 0x79a0c3ca2f15d2 0x3fc0e6c1b5038e 0x7fc49d40ff806e 0x3fc1d78d8283a7)))) (q (q (q (w 0x640da8a910022 0x11d4239892e81ff 0x236011808c847b 0x256c4a6899712a9) (w 0x19a44fc8a468493 0x24b460584a485b7 0x1c1c00283a685ff 0x1d5c2398bfb0986)) (q (w 0x1e2420943018d96 0xf663e784a486af 0x158c1f1c59d1d61 0x10fe2b0874c87cf) (w 0x1136247819f0525 0x18ec4b582191ccd 0xd4c1d2448193b2 0x127635989d486a7))) (q (q (w 0x264c25245219a62 0x196c2ad8559035e 0x259410885710af2 0x22b443b883f0a42) (w 0x2e5449687770f3e 0x251a1b1c363078a 0x122c75b4521993a 0x3d6c030456189f2)) (q (w 0x32646c682e28c1b 0x259463c86908c6f 0x12ac2578ed68c7b 0x1a6e35b8b748957) (w 0x246a37ac23d1731 0x3414252870786fe 0x1c8640c892e8e3b 0x1ca644c8af51ea5)))))) (q (q (q (q (q (w 0x1bd637a823d123d 0xb94170817b19f5 0x1d5e6b288f48e87 0x1d8660580230de9) (w 0x125401c81c917bd 0x381a01cc6630926 0x159c270861b00ea 0x1d967058d9489c3)) (q (w 0x251a3e0cb1f0efd 0x27f442547c58cea 0xc0c09f47cd8fd6 0x6941a38ba905ce) (w 0x320c21e83fc8fbf 0x1600280950a26 0x3ac23f4ce130969 0x20662ce8a371ce2))) (q (q (w 0xda427ca4f154d 0x215e07880ed138a 0x221e3838c491289 0x3c407680ff0075) (w 0x78207fc4eb0082 0x28b210fc21f00fa 0x80c6f9489989c6 0x8c4696496780b6)) (q (w 0x1adc3f649899a66 0xec6ca84d68fdb 0x13940088013001e 0x264e29b8b3e8077) (w 0x6c628806b0f0a 0x11cc27d8d191576 0x4c00784f10faa 0x265e01d8e5d0022)))) (q (q (q (w 0x200a4c9c47b1325 0x1dfa401c0590a6e 0xe7c1bf8abf112a 0x39246a782bd18a2) (w 0x1ab401d8e5d1b2a 0x3974011878508f6 0x3c27887d50076 0x13fc3c680110026)) (q (w 0xee01384fb1a32 0xd471c859d1f55 0x2aec0098011001e 0x19c201ac6770076) (w 0x1acc01d8e6f132e 0x4400780350fa2 0x1f4435982bd0026 0x440078013006a))) (q (q (w 0xee4cd8686806b 0x1e1623685a507dd 0x1e3601a82bb1841 0x59c261835907f9) (w 0x1a0a3e8c47b0a6e 0xf943e9403b8076 0x4c008800f0f1a 0x22dc15c88e4801f)) (q (w 0x2f7c1b5858e8023 0xf9650f83468027 0x18b23c6c3050d0d 0x1f4e25884b5085a) (w 0x1e323eac48f09a5 0xdfc45b48958d66 0x26a603d8346932f 0x249a4d6cbc10d41))))) (q (q (q (q (w 0xcf400743cd879a 0x26ee29b8b329373 0x3a4dfc4751c21 0x11ec50849cd9b16) (w 0x1afc09282d493a7 0x91c34a42d58e56 0x74400749e78d22 0x3fa0e8c33b067a)) (q (w 0x30f43ff40ff8756 0x27ee064831493f3 0x283629b8a6b0019 0x284600689ed00b1) (w 0x1e12516c4751b3d 0x23a2527c4fd0082 0x10a529c8fd04e6 0xae445f41098212))) (q (q (w 0x322a535c8ed14b7 0x14dc4a24a918ac6 0x185c30a800e9527 0x73c2cc8a908c2b) (w 0x2a4621185c28c2f 0x349a557c67912c9 0x3a55ec6790a6e 0x1c6038807500e6)) (q (w 0x24fa039c3db0b21 0x11ec506407595de 0x28362f4895a87b7 0x1c255fc3191509) (w 0x3a564c4950926 0x2302568c61f0c42 0x12d256ac8c90bd2 0xee42674af1819e)))) (q (w 0x258c7ce890695eb 0x1dc7064b1792c2 0x1abc6e54b1f9cb6 0x18141948692964f) (w 0x2cce10582e48653 0xab206ac0d50c6d 0x36d418c8f0301d6 0x31bc82d0d2a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,57495804322383866304505198210952896531),(3,15089733908562725355524),(4,140754468511931),(5,140204713058494),(6,1720444882751512638),(7,13825851550),(8,109963377836104),(9,70126220951341723637317798),(13,1080970574069645424),(14,17716936713),(17,2089179),(18,517250301749771223843806740208948506312708),(19,17114800344),(20,17114800341),(21,26038435849),(26,136903023509662),(27,106663500767378),(28,8560329702126040801480),(29,140754468823227),(30,140754200256724),(31,136904701427875),(33,13423018121),(41,15089778950057228369924),(42,130305819582628),(43,954862637811957911),(44,1540300897656692758),(48,13691617436),(52,14942214005766452543494),(53,136904634491092),(54,126457461932231),(55,12617949221),(56,13020446866),(57,71939646596771461551407241),(58,1053962167693033508),(62,16107577515),(63,1711436583582212125),(64,1477307135977652241),(65,1297054836638056472),(68,208915598581789),(69,23019364444),(70,136355080093915),(71,1117009269243183173),(77,846835010684043062270151082008),(78,77076621919280773914279994),(79,127242468005662085500534803),(83,200569863221943476769842831394),(84,12147204133),(90,126456051843125),(93,12544200348022960726045),(94,10182836931263069331474),(95,83419239239165634297397269),(104,810737553594581141),(105,116558635663509),(106,9298113880736772030613),(115,10256632915856673923090),(116,13355938164155175542863),(125,819742003801809042),(126,963857191877664914),(127,574469165813545554062840373399),(130,1720444884228071483),(131,959382182505422999),(132,119310434623625),(134,1630372891680661578),(135,202317723590735),(141,136903896269012),(143,39556270272407705249198692711207071965139292962820),(148,954852741670437013),(150,1080994218401947820),(155,7969961829224957722777),(158,886437612163975315366561538132),(163,23575750731573682906464262),(165,963886880704323638),(166,16980582636),(167,1720444884227596335),(168,1531271707766530077),(171,1148518522038804630),(174,8855410046163217522837),(178,1144034160575946835),(179,3858156880637391879129872562009310750438457350),(184,130869688371029469389119510),(186,88521156264087),(194,76774685706865580903776276),(195,1032479775643851669708254265348),(197,118761215729817),(198,88521290514584),(207,106663836426386),(209,616563963369094326634698784914),(211,8855473066866287550488),(216,1315079681447600162),(220,98967590576290),(222,1612349146650828835),(223,1612347497383387183),(224,1324087980348203042),(225,1787985130246430754),(226,69827109306427),(230,1044935731011936392),(232,9408884439712504733879),(233,9372081028507381710934),(238,1040442026653696164),(253,140754603008175),(254,208915598254117),(255,9298240003518382465110),(258,16712081624),(259,102761830983068566870712357),(264,13135613073079688339529),(265,1342104578082299938),(269,69827377897575),(271,1080962878092394632),(272,1053937981793280162),(276,104465886896278),(281,1477241706377764937),(285,14130669882906021371977),(286,119861129420883),(292,108208011521562439939194918),(293,12281241623),(298,76473265913203121821540508),(299,113262516822174),(300,8560262141533687939225),(302,9445872508402115494068),(308,12550840493),(318,1338782651207984607975840436764676),(324,109963243364424),(337,25692219556204164505796614),(338,11437553315291882373142),(340,199567937781810),(344,1477297239432437777),(347,1135007173736333436),(350,17181909223),(357,1860040527677186101),(358,8892402627796626940040),(362,4382523843778236952872167506971780680318500868),(365,66527366266918),(366,8338770589565932830883),(376,103366643802266),(382,9445872508952072814781),(383,102768066577119801248350228),(384,31240734963913801979308961562466849871471302541318),(392,8892393622246505341086),(393,14228742341),(395,1135037410910306460),(398,1414162722144378906),(404,1720444883556589615),(405,233653805047855),(406,1720444884227645487),(416,139650796044470),(417,136904768675993),(420,8121016388),(424,12175729348854992699467),(425,12027664488512367419461),(426,9371999958213174616116),(427,70730720777161780380655810),(429,881444440947231031134670422022),(431,128451984265228652957433923),(433,15533302540925483425845),(436,963883583579685063),(441,17114734827),(446,8377598313280522735265044985069572),(449,13209021818475291271241),(454,112163609419970),(455,1058450378587398298),(456,1711506408945975348),(457,7822320315492702863515),(461,115759259409573960326201403),(466,12027664488512367419458),(467,12027736546106405347394),(468,12027736550504854511682),(478,963883583378350274),(479,1035941177416278210),(480,9372081028507381481530),(481,1035945575865442498),(484,31133049957884681519661078),(486,8855491114249071943764),(488,1139539910958948505),(489,8707786551778684231817),(490,126455917781094),(492,12544601168389796823077),(493,572007186294161470),(494,16980582601),(495,572019282264440880),(496,14094393464882962882654),(497,136904701657271),(498,76774759399256391184228488),(499,136904970133687),(524,1486240109874995269),(527,1531271707766693965),(528,195719647174733),(538,2973817),(540,4605237288308995768375330607679298245719277572),(543,1878059873988919331),(544,139648178307193),(545,959382182841196697),(546,1153060609002545301),(547,9372081028507381694548),(550,7933050314582723453074),(557,1513254010252525640),(558,54500619650197871383622213826284421126),(560,130304208838818),(567,9408920469058071322760),(571,572025878461530172),(572,127558852665507),(574,1540282755446251587),(575,1540282755445858323),(576,500954797045618510128357177504790564962308),(577,15237506057474258165830),(587,981902380739748003),(590,16980582553),(596,343043510440451363050727603482562682069065),(597,65592084914384825035800735),(601,17181958319),(607,231452701007907),(608,12617996332616565383199),(612,1139539910891839641),(616,98966248038424),(618,7969961829224420925593),(623,140754200223957),(624,8781695141208124833938),(628,16711868617),(640,16711753881),(649,12765709898993914953754),(651,22884966468),(656,127248814442283159666745394),(664,131953475919984),(673,235235811468354868127023104006),(674,202317723713583),(687,1612349146651091011),(688,1121513418358202515),(694,72544183289001988225466430),(707,1085495065693233288),(714,16712081639),(717,138554169589859),(728,1630365194696581194),(729,3615944689500274728985),(733,131953610137712),(734,14094136700872076091431),(735,8818602137952919707802),(742,1711563583618261090),(744,1058439382061842595),(748,139104396091548),(749,138554573168874),(750,1071985916682657955),(761,563012082740985903),(774,112162803982492),(778,132507192058014),(779,132506923622583),(781,127008828154002),(789,1630363545429139498),(790,112161730027669),(793,9298240003514221715480),(795,945857222265088138633114804318),(798,115461787854225586451701854),(801,1139522868058890388),(802,132507192107168),(804,8670987630974753603747),(805,108207347321670099442450516),(806,130304745840813),(807,76170812710020874918305886),(809,9372081028507381448757),(811,33249260510085932840034377),(812,208915598630997),(816,6936790977129120153673),(822,139104932921560),(826,136903896236219),(830,128655075254378),(843,7047228253789777281062),(845,136905372795095),(847,1153061708514123951),(853,1720444883825385534),(856,139650191573017),(861,14351864145614343290884),(862,441399498229973012),(863,14499438098204019703812),(864,119857573224594),(865,14647012050793696116740),(866,12752183319),(867,14942159955973048942596),(868,14794631044877875544068),(869,15089787958356128956422),(870,27985420380),(871,572015983461122086),(872,2695289),(873,3514709),(874,3547457),(875,572025878461775927),(876,131953475846199),(877,118486831890790957193920536),(878,3252489),(879,14315015698961427202052),(880,14499483139698522718212),(881,14610163604140780027908),(882,14794640053176776130566),(883,14942204997467551956996),(884,1121527164602957990),(885,14351918195407746891782),(886,1582216129875072045039775274549252),(887,14610172612439680614406),(888,1085496715363393709),(889,111233572125530653159161928),(890,119861130461267),(891,233103042428978),(892,231453774987314),(894,3219733),(895,3252501),(897,3186967),(898,3252503),(899,1135017065582338117),(900,68723436609562),(901,3219739),(902,968380583385440407),(903,235302065684530),(904,15772377283),(907,3219749),(908,3252517),(909,53881573244978),(910,102767992727026588422127636),(911,9371999935123497664633),(912,8043744286523381202967),(913,3252519),(915,76170407264504504997290136),(916,139650460467263),(917,3219755),(920,3514711),(921,3449141),(922,76776124651975378916589689),(923,3449143),(925,1724932538856071221),(926,3383611),(927,3416379),(929,9372022453122037629098),(930,210015244574767),(931,1053968770736341154),(932,3383643),(933,3416411),(934,229254751731762),(935,3219787),(936,16980582613),(938,3252551),(939,1135009372893061174),(942,3481929),(943,3514697),(944,117661972283475),(945,3219805),(946,72846303932862655343345815),(947,3318091),(954,544986138151632969),(955,3449173),(957,1932090974889607188),(958,3383639),(960,1896067126008627222),(961,39881586526911834102938031823738617940),(962,1085486270942593160),(963,927843789497942074),(964,1044962122311262411),(965,14315231898685737107484),(966,140754468430005),(967,4685914399168258334773),(968,2292105426830165765949484571869188),(970,1715930288813129778),(971,311989605208896916046913601542),(972,100067638968373),(974,229255087300681),(975,3449189),(976,463921344858964041),(978,110513066582169),(979,140753394925773),(981,8560329705973593170078),(982,4685936919366223913033),(984,3383659),(985,3416427),(987,3481963),(988,3187055),(990,102264782921786),(992,1544785255562125380),(994,9372067502312450408538),(995,3481969),(996,8855491114250145751124),(997,3023177),(998,1715973724824395870),(999,12147007509),(1000,2121229773485980881957366113818202117297943456858970914822),(1001,8744729585569922121883),(1002,118761685803158),(1003,1121523315976487087),(1004,8523364143188296319128),(1007,42207410894509262524878055942583992466),(1008,1071985919098699949),(1011,76171182144862937689981130),(1012,972894627433488470),(1014,136905372795093),(1015,9150639020534714302532),(1018,1715922041267961876),(1020,3137905),(1021,118210252169363),(1025,572017631923200022),(1027,115465033918152339079446559),(1028,15168348307),(1029,1080993118420090992),(1030,1603410123626815524),(1032,1720444883556819023),(1034,9408915964910835785887),(1036,136904701567159),(1038,1711436583984922653),(1040,115461338865827),(1041,140754602647735),(1042,12617982821817884336153),(1044,1071984270166769859),(1046,15772328131),(1048,15772303523),(1050,11584834534455803985939),(1052,131953610391664),(1054,1085498367583994039),(1056,139103993036956),(1057,12618144960200965808201),(1058,1720444882952609847),(1059,106665380077714),(1061,1720477324451766366),(1063,187475121897525),(1064,1603421121025130564),(1065,98966247497780),(1067,596757225156455090229926371479),(1069,210015244501051),(1071,1612358492768493606),(1073,8892402629444485013660),(1075,1076484567500882083),(1076,9372081032906099441784),(1078,8855504637148756672693),(1080,1486237360290619461),(1082,126458065084500),(1084,1531274456545771597),(1086,229260322119787),(1088,210015244501023),(1090,544986138151632973),(1091,102767992808151307715838037),(1092,8389599277),(1094,229254349103172),(1096,4685981958111276548134),(1098,139104932552885),(1100,127008023060630),(1102,1878061524934516778),(1103,6752183940748374007911),(1105,824255499839234184),(1107,188572821504050),(1109,163424407381511107640194809860),(1111,2555858464789129534723152861593606),(1203,9335124487216131694765),(1204,103366308167801),(1205,23891075107),(1206,117110136406169),(1207,12148039828),(1208,1044962122311188643),(1209,1720477324451766382),(1210,563000536661114953),(1211,14462598659850004201478),(1212,1582191371073917402547305542893572),(1213,9372026955617991974970),(1214,69823804997469932564807875),(1215,127008023134409),(1216,25502392373),(1217,1720444884026351671),(1218,1071983718397690031),(1219,139104127639708),(1220,17114833069),(1221,2941049),(1222,23892107362),(1223,8744810636617775857818),(1224,12080840759),(1225,4685981958111075426377),(1226,1720444884026253351),(1227,900803494062628888),(1228,8781708649255677542556),(1229,1139541013624758459),(1230,3615971712746970824724),(1231,12752183459),(1232,15772475602),(1233,3800452668132514504777),(1234,3481957),(1235,441402796966223922),(1236,1144028117624864926),(1237,14698373267),(1238,1153061706232447158),(1239,1531305793096949842),(1240,3481959),(1241,66527030706212),(1242,140204713058511),(1243,140754468577483),(1244,1148531167496429742),(1245,314469112544631963136069091398),(1246,140204444623083),(1247,314470019238996674107950145609),(1248,1148549310444986551),(1249,199018987479114),(1250,8892375605648972603550),(1251,199018987479082),(1252,1071985917487964323),(1253,13208377722364716834889),(1254,1153061708111397022),(1255,136903627808918),(1256,1769969080590188548),(1257,33249260510084283572494386),(1258,17181909145),(1259,17114800281),(1260,23891599396),(1261,1603335349118509092),(1262,3383655),(1263,4685968449511686225982),(1264,136905372786904),(1265,186923084324869),(1266,1540287703517159503),(1267,210015244501039),(1268,1040455773166575782),(1269,4685981958111276711986),(1270,3137879),(1271,1544804498559189054),(1272,108211478892380371997573199),(1273,594281949503896141948596985914),(1274,13208364209366475857993),(1275,3088753),(1276,210563389603890),(1277,76169300342750548254204053),(1278,3383679),(1279,207266465562683),(1280,228706942304318),(1281,3416405),(1282,572019282264277054),(1283,441399498230013972),(1284,3615944689499939045396),(1285,16980582616),(1286,9150665994297548857451),(1287,14430150806),(1288,572007186294095894),(1289,16712007895),(1290,140754200223945),(1291,3416445),(1292,972894631594926275),(1293,208915598639163),(1294,186922815889413),(1295,972882533544042632),(1296,1139515171880214682),(1297,1720444884227965007),(1298,1860056470931521615),(1299,210015244378174),(1300,16711876809),(1301,972894631594926281),(1302,4612127421774512693298),(1303,3416421),(1304,210015244394575),(1305,8121016356),(1306,17181909207),(1307,15503646870),(1308,3137657),(1309,69827109437502),(1310,8892402627248079429833),(1311,140754603008207),(1312,77380144830929271837483184),(1313,1071984270166999223),(1314,1612358493171146790),(1315,196819494158374),(1316,196819964190790),(1317,1612358493171146822),(1318,1540292101295194191),(1319,132504641650841),(1320,7896161310237211942935),(1321,963872587053187123),(1322,1720444883556876367),(1323,23892639749),(1324,120411020517526),(1325,126454038577207),(1326,25502392379),(1327,13208364209366475923529),(1328,13208364211565834723401),(1329,196271349284926),(1330,2941285),(1331,16712007833),(1332,3449175),(1333,126456052252774),(1334,210015244501047),(1335,28186746933),(1336,3137917),(1337,9372026984762365821119),(1338,14093884491596361850967),(1339,186931338715141),(1340,8781708652557031366857),(1341,14094393464882962882615),(1342,544986138151632964),(1343,127005875265686),(1344,972895730905194646),(1345,631414709925937440259013025928),(1346,69827109306430),(1347,140754602614959),(1348,12618144951404268347417),(1349,116556353429509),(1350,544982289659494420),(1351,12282257558),(1352,8781713157805590585549),(1353,9298140867695691423831),(1354,71939646596776409353797790),(1355,136903760986184),(1356,30830375736082308503060484),(1357,1044962119425327240),(1358,4605253625518431244175993409098500064176816132),(1359,3121273),(1360,8389599324),(1361,23958888540),(1362,68726054158404),(1363,208915598639157),(1364,12618036868861838114889),(1365,3615944689499939184665),(1366,8120975428),(1367,1711507513289982044),(1368,195719647109193),(1369,15532572889063621042201),(1370,12684599417),(1371,139104060137653),(1372,23892107367),(1373,2040049),(1374,38388006873164103020929079),(1375,105011884269662),(1376,846820508001854151458145681490),(1377,104465886863513),(1378,23891632196),(1379,118209782268057),(1380,14698569890),(1381,16712007881),(1382,195719647109197),(1383,195720251088973),(1384,131407411994782),(1385,16980517100),(1386,9371999915327724838936),(1387,210563054059570),(1388,886441843404343959966637113382),(1389,13209003790334295916614),(1390,23958888508),(1391,120410617340051),(1392,1612358492768493638),(1393,53881573097508),(1394,25703497764),(1395,623994324130717185557332091084),(1396,23891632164),(1397,1071983718196240547),(1398,8120975396),(1399,8121049124),(1400,972894631594729629),(1401,1531274456680013844),(1402,1040450275608510659),(1403,1720444884228071518),(1404,140200283398310),(1405,1531274456680013892),(1406,1531274456545771593),(1407,12617996332616565317657),(1408,1711484419116605524),(1409,66527634825289),(1410,544983389372465174),(1411,202317723713581),(1412,3948026617973076181042),(1413,193134968324319696343904960528),(1414,227055728476210),(1415,1414164371814653978),(1416,3449191),(1417,3137895),(1418,7969930299079226622021),(1419,76776087821537072431087708),(1420,1612350796187099206),(1421,572025879535534172),(1422,5152326320066331084924439690444860),(1423,8855513643248700932232),(1424,126454038732902),(1425,210564060921936),(1426,1040445327000658083),(1427,17114734799),(1428,17181909205),(1429,17181909193),(1430,544986138285875268),(1431,127008023158985),(1432,195726291542114),(1433,1058449279075770522),(1434,33249260510085932840009801),(1435,1720475674110582894),(1436,116560447348820),(1437,12618036865013413126166),(1438,4685981949314378358857),(1440,1116993324109987942),(1441,1612349146651091017),(1442,210015244632123),(1443,118761685950662),(1444,210022761488511),(1445,1071984270166999203),(1447,127248593063336578107744306),(1448,112162871017627),(1449,195719982653513),(1452,60480052314180),(1453,572025879535517758),(1454,563012083211010128),(1455,563000536795357257),(1456,23891599428),(1458,1540314091527749702),(1459,140754468692181),(1460,1139543212782231701),(1461,481935193612558386),(1462,128656686538949),(1463,15705358435),(1468,1153061708514156719),(1469,1053944575775555645),(1470,1878129702909657138),(1471,112712626946228),(1472,138552223965364),(1473,4685981961958627696695),(1474,1720444882482872351),(1475,1720444882482815007),(1476,4464575988282216226838),(1477,117658147291287),(1478,131957302050973),(1479,1040435979809480854),(1480,11585127268431583174682),(1481,15503704247),(1482,1144030867007455301),(1483,196819964190758),(1485,196828621234214),(1486,1058450378654703779),(1487,1720444883825385566),(1488,140203505017022),(1489,25703718972),(1491,572017629775437850),(1492,855787295844130979),(1493,228706942173243),(1494,118211594076231),(1495,66528037683248),(1496,60453006158574825673211958),(1497,1540300897656692806),(1498,1071985919434211494),(1499,1067481766225600674),(1500,1139539911093215405),(1501,132507057873052),(1502,963886874597425235),(1503,8043735249083731468372),(1505,16980025517),(1506,8560329699926614810820),(1508,1076488967493869762),(1509,1085495067035615385),(1510,136903896244420),(1511,8781690634858913194150),(1512,1144051209248342203),(1513,1878054926186668085),(1514,1148549310846885972),(1515,15121510078609214046209153087049875460),(1516,140754200207513),(1517,140754200436967),(1518,563003834994483250),(1519,70126220951341722899071142),(1521,15121652085187000624538223610226065412),(1522,118210252169369),(1523,972895731106373785),(1524,118211795673241),(1525,569483248557709473859642834972),(1526,1720444882952609823),(1527,1121526065225490645),(1528,118211795869897),(1529,14093884491596361588791),(1530,1531273906789957709),(1531,12175328524639866028107),(1532,76171514195262914430722261),(1533,1540282755446382614),(1534,1153061708111536311),(1535,195718774595620),(1536,140754603040951),(1538,136355146301539),(1539,1531270608053674004),(1540,69823399128553068216696982),(1542,102266125508775),(1543,1144042955796766823),(1544,107603696140611235883851812),(1545,1477227411921223688),(1546,9372026982009962094644),(1547,8855473082259450224692),(1548,128654940856372),(1549,572013783364026447),(1551,9150639029325103300719),(1553,230284051237417362433687814148),(1554,8855473099851636269140),(1555,38388006868658304236109877),(1556,188030850342919),(1557,208915598368813),(1558,12027736550504854511635),(1559,98966449619093),(1560,8781690634857772146863),(1562,12765570287405265166362),(1563,574473699433001613256558190745),(1564,128106796474565),(1565,94902964501753398823133203),(1567,1540282755446382662),(1568,13624737989),(1569,15532581896262674595862),(1570,4685981958110806974537),(1571,1144046262788341919),(1572,1531274456948449348),(1573,972894631594909896),(1574,11584834534455803854867),(1575,1711436583582261277),(1577,11585118260682169860122),(1578,1878059875398467634),(1579,1720444884228071486),(1580,188022327492615),(1581,14430150804),(1582,195720251088969),(1583,127008828481737),(1584,1720444884227678255),(1585,8560262141533687939208),(1586,61151384105179069270170928944595042310),(1587,66528037683280),(1588,1342104577746755623),(1590,572019282264440900),(1591,1747441190875791432),(1592,14094366441079263076446),(1593,117661368910023),(1594,109961364316232),(1595,140751985172631),(1596,9372081028500267327591),(1597,14056842373115293614154),(1598,1342130966160039973),(1599,16980517052),(1600,810733705035440277),(1601,12765570287955625025562),(1602,1720444884026613839),(1603,180333329285137),(1606,1144050657008746559),(1607,1121523313090527368),(1608,13135225804746172227669),(1609,1062978718233223331),(1611,118211795894468),(1613,1067456478330593434),(1615,28253634628),(1616,25569280068),(1617,574473699433001613256558190728),(1618,13135162760953424904290),(1619,2089303612203088261587729672962052),(1620,139101912670389),(1622,31133455808773400576704534),(1623,117110606307481),(1624,195720250826797),(1625,1153061703145193624),(1627,5152326321277028183824545457356882),(1628,209463542431794),(1629,1724175665335251888982071854546948),(1630,1720444882751512631),(1631,118211795656857),(1632,136904835727520),(1633,8855491107653075984456),(1634,1531278304836354068),(1635,25502392365),(1636,1751954682080706564),(1637,136903896244424),(1638,16980582615),(1639,7933059319032729321630),(1640,65289927318509008163455134),(1641,195719982391341),(1642,8389599292),(1643,17114833134),(1644,14093884491595019575358),(1645,66527030820914),(1646,103366957998188231062380569),(1647,1860056472676393039),(1648,208915598581837),(1649,6715159825669088124982),(1650,229256563843149),(1651,17114734823),(1652,117572721930475793989894150),(1653,1630372891680661546),(1654,7748194932568920649095976520384518),(1655,8539877397150623004739092028112900),(1656,16711999704),(1657,12618144951404268740681),(1658,17114734830),(1659,579413671530262612657850040474),(1661,1144045709810909342),(1662,13208364209366475989071),(1663,1058450378587496602),(1665,13134982602668437577786),(1666,1531292598890307604),(1667,1711436583985127484),(1668,1531274456545771587),(1669,1139513522209980564),(1670,1603468390025469972),(1671,128654941036650),(1672,1878054926387961875),(1673,11584825526704914251795),(1674,140203705983159),(1677,131954214576300),(1678,117279824591111735830773764),(1679,8855477587511365369992),(1681,118210252169375),(1682,1121523315238387919),(1684,31133455808773400778031126),(1685,13135135739355661238324),(1686,17114833132),(1687,1720444884026581023),(1689,17114833084),(1690,1148547113099509926),(1691,129208120205527),(1693,131954080358574),(1694,66527634800690),(1695,1720444884026613847),(1696,1071985917353828522),(1698,954879131627323544),(1699,8855491124149307170868),(1700,16980582641),(1701,972895731106373791),(1702,2916357),(1704,1058473471284887727),(1705,1117002666804420677),(1706,1153060608734486709),(1707,16980517051),(1708,117657945423925),(1709,112162871140533),(1710,112162736873636),(1711,131405465313438),(1712,954870333856481429),(1713,1139515171880214698),(1715,1819483939358957602),(1716,8560329705972787765414),(1717,972894631594729625),(1718,65289890285396626838331528),(1719,17114259631),(1720,4259929638372363518329334689455885696635027460),(1721,4685914397519326462002),(1722,124808261599429),(1723,544982289659535380),(1724,140200283398294),(1725,8560149539996856205448),(1726,11073953890),(1727,208915598630989),(1728,16980517099),(1731,8855513644349823500479),(1735,12752183471),(1736,563003835665784905),(1737,563006584444854345),(1739,1044945076525252760),(1740,140754602746007),(1742,860289795624386711),(1743,563003835665760306),(1744,2040009),(1745,463921344993206345),(1746,495452589698654276),(1747,495452589698752585),(1748,9298239977124264730678),(1749,27985420347),(1750,572025878461775931),(1751,69827377741883),(1752,13135225823443642024062),(1753,38387453497865138430525490),(1754,14094370921041806483550),(1755,136903627784390),(1756,1044962119291003016),(1757,1896066026765459524),(1758,25703718971),(1759,69827377872955),(1760,6862999513180257763380),(1761,9372081028507381432372),(1762,873787398823288983),(1763,1715922041402204228),(1764,7969961829224152318105),(1765,140754603090127),(1766,8633932013241286017178),(1769,1135007170179334207),(1771,837768495126519860),(1772,88521290481813),(1774,963877533245440151),(1775,64685132308770366667554967),(1776,7896107292886314451095),(1778,140754468823221),(1779,119988322814695694584037380),(1781,959382183042629780),(1785,9335124487216131555484),(1787,130304276013204),(1788,1144046258962169919),(1789,1067477920552427668),(1791,140200014766233),(1792,959382731254587540),(1793,6936790979877899223113),(1794,118209782243481),(1797,1085494517682479270),(1799,1607854893543809086),(1801,117112149319766),(1802,117659824758870),(1803,117659958976598),(1804,563010433741979690),(1805,118761551200325),(1806,572015983460925502),(1807,145655974592827369775372087065332959723524),(1808,1116991672023973949),(1809,139101912670395),(1810,959370086870974621),(1811,1153061707843035311),(1812,1058459173606678686),(1813,8389599291),(1814,1932092074401251350),(1815,12550856879),(1816,12617949347),(1817,8855473100951147896918),(1819,140203236188335),(1821,128653061988458),(1822,12215058553),(1823,16711852233),(1824,17114833086),(1825,8633932013240480686234),(1826,8781708641010212880551),(1828,113261979877526),(1829,103366241001625),(1830,8892402629997261095087),(1832,1148549312122437783),(1833,140200014897318),(1834,117112082473108),(1835,963885232645791938),(1836,127008827957394),(1837,1080991465596043400),(1839,103914654646424),(1840,77077544364569200577241246),(1841,8523364145386782736542),(1842,136905372655769),(1843,188182603630512922330168164356),(1844,1085498917339250839),(1845,1076489519061254295),(1846,102266796220537),(1849,8781690634858913095846),(1850,1040449724778561682),(1851,1085495065827467400),(1852,855784545655709849),(1854,104465886994582),(1855,1153061706769293465),(1857,140203705950367),(1858,140204713058485),(1859,103366241132692),(1860,138554573168797),(1861,1153060609539662011),(1862,119988322832710093093519364),(1863,12544767872495180750916),(1864,8671010170415783207082),(1865,9298194960917522522197),(1866,58829375569970),(1868,75264155684706644529528978),(1869,1080992568865448047),(1870,16644489396),(1871,4746613746042282038699577865633877),(1872,102264782405687),(1873,1058466321707524255),(1874,139104060276923),(1875,1135035757280305188),(1876,15503868067),(1877,9372081028507381448758),(1879,102266796441658),(1880,127558852821175),(1881,963886880972759098),(1882,1080981572541087827),(1884,886437612311621326649788104756),(1886,1603420021513486404),(1887,8855482117500010086536),(1889,139651869827258),(1890,1148531167496429731),(1893,1062978719843868847),(1895,139650191573113),(1897,16644489368),(1898,1878061524934475818),(1900,138552223965370),(1901,76171181644902348169658436),(1905,1071984270166810819),(1909,13135216804148953448546),(1919,16644489269),(1922,9298212981914779746415),(1923,963883583378350277),(1925,14020660539477282160760),(1931,7822243745501602414744),(1932,5152326321277028183831148432965726),(1933,6937178365188859002608141187301398),(1934,777501304935034428973220593690),(1935,8855473085557985108026),(1938,886441239310459122617369034876),(1939,115461787773155301506318398),(1940,1135024768069632083),(1941,113262516879511),(1947,1053944575909773375),(1953,846827157684301983855143534674),(1955,8670938104025115451543),(1962,441400597942927410),(1965,12617949357),(1968,986394981894971547),(1974,106663500767381),(1975,1878054926186668087),(1976,1116992771199557683),(1977,544982289659494429),(1979,846820507485345285507434299446),(1980,846834406221133245058214199317),(1981,6937178365188342412731275467743314),(1983,139650057355385),(1984,972894631594533017),(1988,1711507513290473598),(1989,1035930177400258623),(1991,106663500800151),(1993,117112082702489),(1994,900822188578897983),(1996,102266662002749),(1999,17114800318),(2001,113811936993429),(2003,127006345191599),(2009,1035927978377003071),(2010,9372081028500267327595),(2016,927846539149631651),(2017,9298122893429356421191),(2018,14094393464882962882622),(2019,115461787800176897257627742),(2023,4685981960310904053839),(2024,873798943896707223),(2028,14094150240809358573620),(2029,14094267337698205089876),(2033,140753663353033),(2035,10805797016),(2038,16980517045),(2039,14021056788617881100317),(2041,23892369506),(2044,196819494387719),(2045,116560313131092),(2050,139104060276917),(2051,13208364209366475874383),(2052,9150512907099087233144),(2053,13208440770560141221967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45c5c086c105c5 0x18f44a740d581aa 0x19ec3c087f0822f 0x35414982e9022e) (w 0x76c0ec81ff0fce 0x1c42b4866506de 0x2f9406b80eb0dea 0xc642f282ab055a)) (q (w 0x1ac34a86911b6a 0x299c27f86b70c6e 0x1c206ac6b707c2 0x25da08bc7111356) (w 0xb3c0b4821505aa 0x31845138c5705a2 0x316062807083b7 0x34fa168cb8d0d09))) (q (q (w 0x27b442142d58bde 0xb840bd834686df 0xc645c9434785ca 0x18f667b82e28c6f) (w 0x245c48d821b1225 0x1b063e784a68d0b 0xc641908be51b51 0x327c3ff47118d26)) (q (w 0x253c2f785550e22 0x1acc4b281d3118e 0x33c41bf86350d5a 0x1e0615c88b68e23) (w 0x112c5c68cb31981 0x335c35089c10c46 0x168c4d5c14d09fe 0x224412588029383)))) (q (q (q (w 0x247429b85ef1f2a 0x245c489891111ca 0x22462ce85a3112a 0x3c642628e9b13dd) (w 0x2e541e449ef897a 0x369c49e43c992a2 0x14dc74d8921167f 0x330422a89ef0792)) (q (w 0x379405082951cbe 0xc6406b817d01fa 0x1bd42d182ab055e 0x28625e859d00d6) (w 0x3a6c4908b3f1221 0x301c44843c98a6e 0x1ffc3bb8b110c96 0x61474d83c90d32))) (q (q (w 0xa5c0578de516de 0xab4157831903b2 0xa7403586f50b46 0x12f4278866b1382) (w 0x28444841858b3a 0x27040c2805703b2 0x1ac27f866b053a 0x274a050c59d09e2)) (q (w 0x25444af8273181e 0x26fc52d41859216 0x6165b781851d36 0x250449e8c0f1b4d) (w 0xf243c14185830a 0x26fa1e4c4bd125a 0x23dc47588ed1d36 0x6165b783c9030a))))) (q (q (q (q (w 0x32a4659842b1981 0x6146968687171a 0x13fc33588950022 0x2846f284f100d6) (w 0x2862ce85a30cd6 0x6160cc82831ccd 0x15d21e4ccd30901 0x149c1e48cbb030a)) (q (w 0x6160cc85550a46 0x1c222ac33119fd 0x1042240c491091e 0x192e2e285cb084e) (w 0x19ae331848f091a 0x2f3a448c0d30529 0x113c2e449c18c3e 0x27be33189d38b8a))) (q (q (w 0x1a4a322c1770c89 0x19140074a5b9b7a 0x1b5a322c6110c1e 0x234459fc5370a4a) (w 0x235447088cb11a6 0x26a603c89a8969b 0x28425aacba30d25 0x401c31c4b5781ba)) (q (w 0x167c5654b638be2 0x2dce63d867896e3 0x18463078611001d 0x2dd600c856717bd) (w 0x7741eb84610ca9 0x382c00782651cee 0x9960e785990b22 0x10c16681b903cd)))) (q (q (q (w 0x3dc07582651cae 0x39a472c85670b22 0x2e4c51b817d1ad2 0x1c3a075c1cf0b32) (w 0x395c52042659c5a 0x16741a142cd877a 0x29064c9891e88c3 0x227a5bbc6ad1469)) (q (w 0xc34168489f81ae 0x24547ca8c5685a3 0x14dc42d4b99922e 0x257c4828941126a) (w 0x265e4cb88b89747 0x1dcc4ed828d0949 0x10625d2cb0d0f36 0x1cbc3b380690a7a))) (q (q (w 0x23423b3c43d03ee 0x232a5e0c8cf18ba 0x24f25e3c8b10572 0x24b25e7c9310a6e) (w 0x3d401b416582ca 0x242c13688e0806f 0x23e43d088fa81eb 0x2b40384bdf9202)) (q (w 0x2f8618f88fe815b 0x26d4005869f1371 0x1a1c22284b48017 0x24ec23d8946888b) (w 0x244423a890c8d3f 0x1c3e136870e936b 0x94c61883691d21 0xfdc70f42538ac6)))))) (q (q (q (q (q (w 0x18c403c87d89807 0x3b141dd8aea8fb3 0x188c312800e980f 0x1204714866a8c47) (w 0x26443cc88ca8c4b 0x302e2aa89a69323 0xefc224c4490a95 0x18ce31988c8983b)) (q (w 0x1acc610cdc3057e 0x30c65bb8a350d6e 0x30c41f1c66307c5 0x153e0bb854e9863) (w 0x370a619c4e519e1 0x3ea329cb770ca6 0x1acc60e84d718ee 0x124424785a30ca6))) (q (q (w 0x284c6198c3109ca 0xfc2668cf081f7 0x26a4335403f8902 0x235c70280b48ca7) (w 0x19ae07d848108c2 0x17bc19089f90d25 0xd8c53749f984d6 0x370c4fc8965123a)) (q (w 0x18d42bd86710d5a 0x11c424280fb09da 0x127407d43638cd6 0x1ab4755436386c6) (w 0x12043388e050d66 0x3ec31a836309da 0x12021b1c66b0af6 0x23c2335c0fb1c0a)))) (q (q (q (w 0xd8c33580fb1cca 0x1b6473280fa93f3 0x24ba07dc9f906c6 0xce4007436389ca) (w 0x1a8451f81fb0db3 0x27e63598b6683f7 0x5841168291061d 0x1dc30d87aa845b)) (q (w 0x186e22786311792 0xd5a3d5c3b91051 0xd5e30d8ee309c2 0x138602e8b8d2009) (w 0x186e2b2856700e1 0xf635989f90079 0x23dc1398b951d29 0x29be4ac890b0ec2))) (q (q (w 0x1c9a5bbc4fb0085 0x8c5e8803d092a 0x8c20283568e4f 0x36e4038851906af) (w 0x13ec27280430072 0x1ac678859d0b2a 0x13ec08d40398e4e 0x1c423c81a30e4f)) (q (w 0x68e035859d0c36 0x16740d189e91b2d 0x1ac03881c90c36 0x7242c68631049e) (w 0x1674011807108f2 0x1f620d1c06b0c36 0x1eac3eb858f039e 0x6430d859d1cea))))) (q (q (q (q (w 0x1ac30d8e98849f 0x2b2c1c9851c8b1b 0x2f44318807912fa 0xd5c249861b0046) (w 0x375a1abc06b0b3a 0x285c15b867b1302 0xeb453789730ffa 0xf42f283570fae)) (q (w 0x16345e880390c36 0x1ac0d1824f0032 0x1e6460a43578046 0x68c01180190b1a) (w 0x296c75743938072 0xeb453783930e52 0x93c2c6859d1052 0x68c00c806b06ae))) (q (q (w 0xf415b802317a2 0x68c00c858d0072 0x139456f8a588347 0x2aaa0d1c1a3092a) (w 0x231c79488df0e0e 0x2382127c59b1256 0x22d215bcc151b82 0x230c4648ad51b7e)) (q (w 0x2f4412782b7057e 0x68c01e80390046 0x93e15c88f48347 0x231a0d1c7270345) (w 0x13ec4f0424f849e 0x22e215bc1a300d6 0x89c0dc4357857e 0x323c54d8b750373)))) (q (q (q (w 0xadc0218991039e 0xe601c806b0b3a 0x6e664781b91535 0xe40d1859d0d35) (w 0x13fc678403980d6 0xe601c806b0347 0x6e215bc32111c1 0x18542c841b98b3a)) (q (w 0x124e56e85788727 0x19ca24ac4f119e1 0x2fbc01c858d89e2 0x186e01c803d0bb6) (w 0x186c2d187ed0071 0x1a6e2768be68c63 0x3cc34d8a7f0901 0x1ca615a88f08e4f))) (q (q (w 0x6a23ccc0d700b1 0x12145f347ab9572 0x35c62187fe8faf 0x71c18c82af001a) (w 0x1994244801b133e 0x24d41cf853708f6 0x15844a0880b0fae 0x13e448b894b179a)) (q (w 0x68c4ea86ad12be 0x4fc59945618a02 0x3874077897b12a6 0x236c18c82af0f1e) (w 0x1745c0899f038e 0x6c4b7839f0a6e 0x12b449a8941071a 0x121424584870912))))))) (q (q (q (q (q (q (w 0x1554280891708e2 0x257c4ae81a31296 0x202c06184b4895b 0x1f6607989ce8f1f) (w 0x13e4256878f0cc9 0x12b474d8da4895b 0xdd448b894b12be 0x68c28087d9126a)) (q (w 0x2e8a256c49d13ae 0x12744af81a301aa 0x2b842b089528f1f 0x14dc3c787ff1622) (w 0x12b45ec8bcd1282 0x68c4a5839f097a 0x275c4af8501122e 0x12b43eb8934895b))) (q (q (w 0x122c6b544ad89f2 0x3e04030456189f2 0x6dc03883650712 0x33427c896d12de) (w 0x25bc00d478f8ac2 0x15843c784b70912 0x26ea00dc4f9019a 0x12de1cf847b0aba)) (q (w 0x6c46d84ad0e51 0x24d43358be68037 0x23c413f8501184e 0x68c0358941056a) (w 0x25744af801b124e 0x24d429b8f1a895b 0xc641568be501ae 0x29a415a88f1095a)))) (q (q (q (w 0x11d42808aa70fe2 0x2504493895d0a4a 0x257c0d1801b00d6 0x132c4f680d4895b) (w 0x3cc49a839f0a6e 0xab4482867101ae 0x252c18c831f1bf2 0x250423a8501122e)) (q (w 0x6c49381a300d6 0x8ec00640d592be 0x172c4a944f98a6e 0xefc22881a51c3a) (w 0x198c240839500da 0x2b1c5f387d509ae 0x35427c893501e6 0x249c035894112be))) (q (q (w 0x252c28089170036 0x27bc74d45618346 0x3b641748b5500aa 0x67c0d287df089a) (w 0x1244240848f00d6 0x6a20cfc07b00f2 0xa4a226c663036a 0x684105829713f6)) (q (w 0x257a226c44d0402 0x67c22644918ada 0x6d4433419f8902 0x135c078800f0c4a) (w 0x123c240819f077e 0x202c332419f8cc6 0x236c0cf84d301da 0x257c27c8935095a))))) (q (q (q (q (w 0x3542b084911296 0x1ac4a0895d0a4a 0x140448b801b124e 0x13fc50589d70346) (w 0x19e424d85708037 0x138c54040d58cb6 0x3c30f8a9481db 0x11362398a24877f)) (q (w 0x211a098c13100e1 0x35441df44918ff6 0x259463c8a3a877f 0x12b674989228937) (w 0x13e6404882d00e1 0x3e7c19c83371399 0x37445b45018d5a 0x2b047bb84c51552))) (q (q (w 0x236c15f88c28ac3 0xadc465456d8036 0x1ca66e98964856f 0x3c7a3c7c01b1185) (w 0x24e23eac69110b6 0x253c4a2891b1326 0x29f23ebc95d12ca 0x1f6623a8523083a)) (q (w 0x11d4291837b14f9 0x31e4394869286f7 0x13ac26b47df92ca 0x5407e44d7875e) (w 0x1fee00a813e81fb 0x4fa00ac0150285 0x2440384017802e 0x28e05180708123)))) (q (q (q (w 0x1c209fc48b00e1 0x2ac03840a5814a 0x4ee09d80708157 0x1c2060c0c100e1) (w 0x3dc03840c38186 0x4d609a807081ef 0x1c2097c12f00e1 0x122409f4071818e)) (q (w 0x4fe2478af4818f 0x136209ac1351c85 0x15545b141438902 0x123e25e85608917) (w 0xf222b0c68d1639 0x31c33243c980a2 0x202e2738be69013 0x20a62b285671ed9))) (q (q (w 0x2332423cd491209 0x1aa46004867857e 0x25f61918692916f 0xc945c249bb8bee) (w 0x1bb64dd86ed139b 0x1a4a4f0cce51ae1 0x338436f802519d2 0x120440540258112)) (q (w 0x27a60e782b28113 0x2bea442c4211109 0x32cc2a849fb8da6 0x32a44eb842b14b7) (w 0x34b45c6825d0d0e 0x1e8a537cd490d52 0x340c1bf89fb93f6 0x2743504a7d91f2)))))) (q (q (q (q (q (w 0x233204ece27147e 0xaec4714a3f8582 0x27cc04ec09d14ff 0x29bc48386a91fda) (w 0x27ce5378907147e 0x1aa44838e7f0f79 0x29bc48389f314fe 0x2c77f88cc93e7)) (q (w 0x238a51fc6a91fda 0x2a0648382bb1b1e 0x241c540833b14fd 0x13f42a54a8194de) (w 0x1aa416288b5152b 0x2a9e53789f3120e 0x241c3178e8314fd 0x241c354809d0f0e))) (q (q (w 0x28fc5408aa708c6 0x242204eca6f13e6 0x195c29285ef108e 0x195e29b85551346) (w 0x23ec23a852517bd 0x2746aa88668f0f 0x1a944eb88b50d06 0x1ac47f87871212)) (q (w 0x1e1c27d80268f0f 0x25ec1ee89088f0f 0x2422423c4fb040a 0x1394102897b1416) (w 0x211c47c865711fa 0x242c48088ff11f6 0x1d4432bc06b0f0e 0x1e1e480897b1212)))) (q (q (q (w 0x1e1a2d1c5a30b19 0xa432b84f1040a 0x2ff47cf40298cae 0x1e1e06b84ca8caf) (w 0x22d2423c53f1445 0x16744668a67057e 0x331c37648678052 0x2682376c7f31002)) (q (w 0x149447f861b1592 0x1acc02189091b72 0x33c42ce82bd09fe 0x2dc401488670b2a) (w 0xba41a748678052 0x219c24a88fa92f7 0x20c403848678052 0x27ce24289a093af))) (q (q (w 0x288e2788cf10051 0xaac157817d01f9 0x16745338ea081fb 0xf9c4814a3f8052) (w 0x238c433802914fa 0x288c47d88fd147e 0xa45b880291866 0x219e2928aa08053)) (q (w 0x19ea511c2f71a0d 0x285c3a689d9050e 0x2202143c555145e 0x180c4fa48818a7a) (w 0x29543018cfc947f 0x1b7c0d7857894ab 0x136c1dd84ce94df 0x3e3c0bc801694fb))))) (q (q (q (q (w 0x29fc0bc87fa94ff 0x201e2a0880682f3 0x215e1dc83bb10ad 0x25c633189710901) (w 0x9d421f4a7f899e 0x1b3629286cc887f 0x2a0629284750ee9 0x39dc4c283d70ca9)) (q (w 0x5f40078615049a 0x382c2cb8b93146e 0x95c2c843d7839e 0x3f4451b42578c2a) (w 0x73c2c849858aca 0x164a553c5991543 0x2bac07b82a70aca 0x28f662f8a3c9557))) (q (q (w 0x133a560c0c30225 0x9142be4acb9b32 0x3f4408942458b02 0x2f2c1f883610182) (w 0x1040e6846d09fa 0x14e406d84c495ab 0x1b643504adf88f6 0x1fe63fc8d3e8db3)) (q (w 0x132a57ac59d1485 0x1ab40fd4b1d9532 0x2d8e29287a083f7 0x22fa5c2c5251b45) (w 0x371c33f4ba3857e 0x3374477467f86fe 0x23ba5e4c9151182 0x2ac3a348ef8572)))) (q (q (q (w 0x24bc530893e8157 0x2f2e33b84ad0a4a 0x24ba5e8c78312ea 0x285c398848f0cb2) (w 0x2f663c187a90f5e 0x2f425efc7a11261 0x14940454bd197b2 0x2f444878911091e)) (q (w 0x13fc008408b8f06 0x4627d8f9f066a 0x2302247c9cb14d5 0xcd4008848f11de) (w 0x7ec7cf850109fe 0x4f609e89248023 0x444878bcb17bd 0x13c43b08023027a))) (q (q (w 0x186428085e50d1a 0xcdc00786ad0d3a 0x7ec2728f9f0672 0x2d0c48b401189f6) (w 0x139400889351296 0x18642f281fb09f6 0xcdc00786ad0d3a 0x24d2008cf9f0672)) (q (w 0x12b433c448f9ef6 0x141c33c47838cee 0x1c861cf84c70e42 0x1c8448686591221) (w 0x1e0c3d98bc90b62 0x247a247ca17091e 0x1cc4247892f0cb2 0x443d487af142e)))))))) (q (q (q (q (q (q (q (w 0x13ec27f80230116 0x1a3427284f10ec2 0x1794280833503f6 0x3c356869d0c32) (w 0x467cf8339066e 0x2254469826b16d5 0x247c49988e91272 0x13ec278890f125e)) (q (w 0x1c1c6d2408b89ca 0x123e495894f1236 0x123c0a68b8d14b5 0x13ec27f80230116) (w 0x1794225833509e2 0x3c356869d0c32 0x447cf8339066e 0x3dba008c50103f6))) (q (q (w 0x1a3427284f10ec2 0x22e3bf80110052 0x22c4738ab111c9 0x13c427d877f145e) (w 0x40c503408b8aaa 0x131c3ce875b0796 0x2394459837f073e 0x1e02081c55511ce)) (q (w 0x22c08187a90706 0x13fc27d868d0ec2 0x1d3435684e509e2 0x1554045810304e6) (w 0x1a343b080110052 0x139427f84fb09e2 0x2392045c4ff14d6 0x149450d41039ede)))) (q (q (q (w 0x9145c28796829b 0x5b45a183cd0102 0x31645b7839f098e 0x7d474641fb8ec2) (w 0x38646cf86ef0742 0x14e42928b190bce 0x243448889150be6 0x7ec48b881b1116)) (q (w 0x1a343b0802318b2 0x19fa0fdc2ef16de 0x7ec4898923095a 0x1dfc3d48f2505de) (w 0x3baa0fdc0230eb6 0x2dbc0148a2f1b56 0x14942f38a9c866f 0x21544888913122a))) (q (q (w 0x2874040857106fe 0x1fc43f5879f0eee 0x245a040c13d14ba 0x3c94040894b1552) (w 0x1d6c3bf87a903f6 0x8c5b78dcb066e 0x10c4014868d0ec2 0x4427284f109f6)) (q (w 0xcf400786ad0cae 0x2067cf808b0676 0x4f66a489ab0cdd 0x206356808b0102) (w 0x24e2045c6ad0279 0x1a343b0808b16c6 0x8c49784fb121e 0x20449884f1123e))))) (q (q (q (q (w 0x302c487408b89ca 0x247c011892f09f6 0x22c529893109e2 0x4627280810022) (w 0x15541bf877b0e1d 0x1ab415e40818172 0x248a008c0270022 0x3caa013c93d029a)) (q (w 0x202c755408b84b6 0x16746e180fb056a 0x139450580111426 0x17bc2568d9081f7) (w 0x4f618f82ef16aa 0x53627284bd0e21 0x76a044ce050111 0x158424989fd0e7a))) (q (q (w 0xdfc2ad85590fd6 0x226c49e8027095a 0x2d542f788651056 0xc7c0a682ef027a) (w 0x1ac00d81010d0a 0x2247558273088e 0x118427286710d66 0x251a013c0290022)) (q (w 0x9c48e89511816 0x111c0448eab04e6 0x44014846100d6 0x9e27286710d66) (w 0x155409ec5251549 0x25944a88b95128e 0x154c0cf866483b7 0x12b45ad8aa51d36)))) (q (q (q (w 0x19d400d821b06fe 0x76c342814d0642 0x4422380891d56 0x19c4359801b0202) (w 0x9c33a80fb09ca 0x82c32985dc804f 0x9a0a6c6650902 0x35aa013c3430b3a)) (q (w 0x139407d8027090a 0x273c0ba8cc0804f 0x10a4272848515e2 0x333a07dc0271872) (w 0x12c20bac1cb038e 0x19cc272848501f6 0x3ee2428db709ca 0x67e4ae8ceb12ad))) (q (q (w 0x44339859d1841 0x3ec51a86b309ca 0x167c52141fb804e 0xb545898a44866f) (w 0x14d429c86ee8687 0x1bac6748c848707 0x167c54d43cd9102 0x2bc17482948853)) (q (w 0x123e359803a88c3 0x45e2438831022d 0x2542256cc79129d 0x444af45018022) (w 0x4460745359d36 0x158474d85008ac3 0x14d62ce85018a6a 0x15d206dc0db02e1)))))) (q (q (q (q (q (w 0x5c65178a0307b2 0xf664a085e9127d 0x158606b83191421 0x15d635985350cdd) (w 0x194e2b2856700e1 0x2a222c6c5350b19 0xf6232bc9cd13da 0x139430d8e9f0a4a)) (q (w 0x16343e48cf109f6 0x17a42ba89571d36 0x15d615f878e87b3 0x3a6c2f2856515e9) (w 0xef403d8ebe8c37 0x14d433984fb0086 0xf6400d8e9b0c36 0x14d474d85e51542))) (q (q (w 0x186e29a867309ca 0xf6430d801b1071 0xf66359866e8037 0x247a30dc0710529) (w 0x19fe487893912ea 0x2592356c7c1187d 0x2e4a387c023007a 0xf644b241d183a2)) (q (w 0x14d600d80110a6a 0x1c467c485250f89 0x1e7c67884fb1921 0x24b428089590fe2) (w 0x1406008801b0b1a 0x1404388c711155d 0x14d433b858d125a 0x1c42280c01b0022)))) (q (q (q (w 0x10e229ac6770932 0x7d420d83f90a4e 0x271c4e184a103e2 0x1e6c3d187b10da6) (w 0x20fc43b8c5d06fe 0x22540148557115a 0x10e41ee891c8873 0x1274464443992b2)) (q (w 0x23842d3891d0b66 0x256428085570872 0x25944a3816507b2 0x10e624c85350e1e) (w 0x1acc21c8b291259 0x25944c088e08a6b 0x1ea452f458d8a6a 0x3ec43e89511276))) (q (q (w 0x140471f8cf1123a 0x155c21c892d09e2 0x163429a896512b2 0x272c6d0891c81f7) (w 0x24b221cc93b12a2 0x2dc448e8c5d09e2 0x2c443cf843919e2 0x256407d895f0fe2)) (q (w 0x31740fd892c8873 0x256421c84e9123a 0x3ee07d87f10f3e 0xb841998331001d) (w 0x13a65b3806a8873 0x104229ac7f90c7d 0x10462e285c9089e 0x13e410589991665))))) (q (q (q (q (w 0x16360bd87fa89f3 0x3412387cb4312a1 0x952230cd0708c2 0x12d425880cb130e) (w 0x92c26344898912 0xe7c4ee877d15b2 0x92e48e893b12a2 0x1962388cbbf123d)) (q (w 0x86c4a2472194e2 0x74c5e785370eb7 0x1e065518acc8ef7 0x10423c1c7cd0cf1) (w 0x2c323c7c0190ad6 0x1e762ad879784f2 0x1f0633489f70c81 0x26023e2c0111159))) (q (q (w 0x20dc4bc47cd942e 0x2b2c50747f990de 0xddc455481b89b6 0x12fc2b8826b04e2) (w 0x17cc523879f0a42 0x260417b87a90fe2 0x21dc3598965050e 0xa1e2aa839f107e)) (q (w 0x14863cd87eb0b99 0x1fac15c824b11ed 0x1a7c2ce89510aaa 0x92e2d181fb1996) (w 0xba4718882d0c35 0x17362d180fb0cf6 0x33441cc1ab052d 0x92c3cf88c913b2)))) (q (q (q (w 0xa1c47085cd0fe2 0x7ec4a8893b0d3e 0x168c4af891d0b3a 0x2ca435989651996) (w 0x76a125c4f10ce6 0x92c035892d0d66 0x238404088c883b7 0x123c6f289d51216)) (q (w 0x3ec0ed8b8512ca 0x24b40358165128e 0x2aec4a8891d0496 0x13940ed867082cb) (w 0x68c0b2c1651276 0x3ec1f386b083b7 0x76c46481650c6a 0x3ec55d895e81f7))) (q (q (w 0x28ac03040fb9b42 0x14ac29486e682cb 0x39ac15741db8cf2 0x39aa125c5630b26) (w 0x13c4158428781f2 0x1b4464342b19116 0x12c22e6c88b06fe 0x21c29a469f870e)) (q (w 0x2c1229ac5ef010a 0x11a41c283e9072a 0x44c03080d71fa2 0x6d427e80410f4a) (w 0x173444746b1836e 0x173435882968b9b 0x1ac644780891126 0x2b54368c7c11141))))))) (q (q (q (q (q (q (w 0x1b42447c085010e 0x21c44786d18b4a 0x223e7c985cd010a 0x226e4b681b5018d) (w 0x3041b2836b07d9 0x13f43688041039a 0x223c44d86b10b9a 0x21fa2e6c085010e)) (q (w 0x21ea2e6c5cd0582 0x220a2e6c5cd058a 0x3e4a2e6c5cd0576 0x6d424046b19136) (w 0xebe1d78057099e 0x1b62368c2250fa5 0x186667a8b790c32 0x198c00946d98d5e))) (q (q (w 0x21ee2ce83d88027 0x13ec15887cb0c81 0x16743398085010e 0x173445285951142) (w 0x21e10d88a0810b 0xac6450821b1151 0x1f2e2e68a351149 0x1acc35b82b11159)) (q (w 0x1240428beb0022 0x1940238067008a 0x1f2c2e688a500c6 0x264c595888a8563) (w 0x2fac00886b3115a 0x11c03380450092 0x2284449806300ca 0x1ac44b82b11a92)))) (q (q (q (w 0x1f2e2e688a5010a 0x124042853517d5 0x1940238067008a 0x2284158889300c6) (w 0x1f142e688a51a92 0x1f2a158c5cd114a 0x2294158889713f2 0x4445242b18b9a)) (q (w 0x2aec04345358b9a 0x17344528535115a 0x114024808517d6 0x18c032804700ce) (w 0x1a12022c2b11152 0x12607d80479c7e 0x2c7a031c52d10f1 0x2ec447a40658b12))) (q (q (w 0x2b9c1b487e680cf 0x24e2042c5630b16 0xae445e40879526 0x250a158c52511d6) (w 0xd1a29ac9411a92 0x162603b80790872 0x17e470e835913bd 0x35a441482948b9b)) (q (w 0x1f160e78b93146e 0x3b0c1a2825b04a5 0x96e13a8de684a7 0xbc01985551959) (w 0x1f2e430847b0062 0x21e62bd8667011a 0x3ea43fc4bd1851 0x11ec26585370022))))) (q (q (q (q (w 0x291c3d78731005e 0x21e443780330062 0x21847f98bcc805f 0x1cc443f8859005e) (w 0x291c3d487af145e 0xcc43c886f0aaa 0x86c439402f8062 0x1fb63f6806a90c3)) (q (w 0x2184274c6b309d1 0xbc2bd87ed10d6 0xb6a017c02310ee 0xc643780310066) (w 0x21ca017c7cb005e 0x1adc435821b0d66 0x21ba16dc01110ee 0xb6c01847cb8cd2))) (q (q (w 0x137c609885885b7 0xb40198a1510aa 0xbc42e803105b6 0x15547fc87af0ebe) (w 0xbc6788864805f 0x1df443f403189ca 0xcc1bf83cb0eb2 0xc442e8859005a)) (q (w 0xbc24a88648063 0x2dc442a40318062 0xc601788650062 0x167c1d984eb14fd) (w 0x167c4b8897e85b7 0x3e473044df8766 0x25fc44c8e370902 0xb40198c1289d7)))) (q (q (q (w 0xce01887ca805b 0x30a416d802d10a9 0x1f8c3ed875d0efa 0xcc42c802f10ca) (w 0xb41628848805b 0x21ba016c03110de 0x2132017c031058a 0xbc42482c10d62)) (q (w 0xb6016803110de 0xbe2cf8563077d 0x9f2018cf71120d 0x11436f4033805a) (w 0xefe02286e084fb 0x14a36fc0450dc5 0x1143734053808a 0x1b2602286c88dc3))) (q (q (w 0x1a6016804500d1 0x1b8e01680450dc9 0x1b2e01680450d95 0x1b96022802d0dd5) (w 0x1b9e01680450ddd 0x1bae016804512ed 0x1b0a35dc02d0d75 0x1145f146c3805a)) (q (w 0xb435f46ef805a 0x1e01680068d7f 0x308a363c02d0d8d 0xb44e84759808a) (w 0x1f2e0228ca68ebf 0x1fb601680451539 0x59e016804502cd 0x47e0168045023d)))))) (q (q (q (q (q (w 0x2126016804519d1 0x2f5a426c02d1991 0x117242ac02d008a 0x150a22ec045005a) (w 0xd6a2a1c045005a 0xa8a1adc045005a 0xdf2151c045005a 0x1143c8437d805a)) (q (w 0xb46774791805a 0x21760228b0a90b3 0x3192430c0451a39 0x1147334865805a) (w 0xb4022814690d7 0x1140168186828f 0xb40228cba830f 0xb4022830090df))) (q (q (w 0x11401687d08603 0x11401688ae8fa3 0xb4022818490e7 0xf2602283c8830b) (w 0x1d9e01680450ecd 0x9601680450049 0x21de022802d13c1 0x21e6022802d1805)) (q (w 0x1bb601680450dd9 0xf3601680450799 0x21fe016804519d9 0xe0a441c04514dd) (w 0x1fe21c1c02d008a 0x1140ed47f9808a 0xb6016825a808b 0x74c29b877b1281)))) (q (q (q (w 0x96e0c28a4483b7 0x9f2445ca511421 0x11ec46a488f8d76 0x1b0c373489391a6) (w 0x228676a87c2912f 0x1742452c0311619 0x6ec34b45d18416 0x255234bc2af055a)) (q (w 0xccc6e648a9941a 0x22b60aa87589157 0x3a457cd5b05e1 0x140445448ab9156) (w 0x18ec11c885e9153 0x8e62f787c71362 0x53c11f88a10c75 0x17bc11c880118ae))) (q (q (w 0x17bc51d42398aba 0xefc00083fa9143 0x55410b841b0a0e 0x702000c67b0cf2) (w 0x2c4442f82a1032e 0x16c431580010fe2 0x1b2c3b486eb0bde 0x22840b786e70e46)) (q (w 0x28e457b84350472 0x15f421d85b08003 0x1ffc3fe8b110f66 0x15742f78fcf0d22) (w 0x1aea000c001042f 0x1b9463740e181c2 0xa86235842e8473 0x2dd219dc33b1371))))) (q (q (q (q (w 0x1d3c37544358392 0x110c70081128b63 0x110e06684f70082 0x228616781ed0b91) (w 0x172a477cf81130d 0x12d24b8c5630c3e 0x7c443c497780e2 0x175c344487983e6)) (q (w 0x6246e281108d13 0x1b9c39181c08223 0x33c46c9893c92f3 0x13945af892e9357) (w 0x2aec4a049ab9356 0x26ac6d089109373 0x19c405083629357 0x251435983d91656))) (q (q (w 0xd8e15f88d51356 0x33c4359875b1279 0x4407d84ff13aa 0x24f23adcabb1282) (w 0x26ae4a2821b19e2 0x250400880fb09fe 0x282c1b188bd1576 0xd8e1b188bd09fe)) (q (w 0x272e1b18b291241 0x13c435989ab01f5 0xd8c49089410022 0xd8c49085a31396) (w 0x1acc4d5894086c7 0x13c407d8b290d6e 0x86c4dc49ab8022 0x26e600880fb128a)))) (q (q (q (w 0x272e4dc85951279 0x2ffc0d58c8f0561 0x10c59e86ed134a 0x13ec49786f51222) (w 0x209c3ad8cf109ca 0x3ec490852f0a5a 0xd8c00889b9127a 0x25144e589411356)) (q (w 0xd8e622892e8563 0x248400884e501f6 0x199c15885351356 0xac22d3c5a71222) (w 0x169e49e85a71416 0x139407d83631221 0x169c008866d09f6 0x14d44d58921127a))) (q (q (w 0xac21b1c6670562 0xac61b1859d07b2 0xd8e1f18ea90371 0x26ba1ecc5f50dd5) (w 0x169456a45359406 0xe2c22f83f08b4f 0x79c11381e888bf 0x71c7e88ac0844f)) (q (w 0x1846318387044e 0xfba22fc04108be 0x1b9a1d8c3b108ca 0xc7c6b943ef8e0a) (w 0x1bb67e882ae8cdb 0x386a382c6630969 0x305c69f475b815e 0x291c0dd87aa9357))))))))) (q (q (q (q (q (q (q (q (w 0x32b23d5c663073e 0x14624dcc1bb01ae 0x1be24e5c4091c8a 0x297438487f10a16) (w 0x274635d8714939f 0x1baa4f0c15b02f1 0x1ea456d49ed8e56 0x3f0c1ba8b5893ef)) (q (w 0x12b41e281fb179a 0x2594023894f0022 0x7ec3eb40478022 0x122023c0470022) (w 0x11e0088047078a 0x12622d80530ee1 0x168c2788cf1008d 0x15544ce82b0808f))) (q (q (w 0x11c495894f00d6 0x1f1c12d88868ee3 0x1ddc58886f91a22 0x1ffc3fe88010f3e) (w 0x20ec4ae84ad0fbe 0x253c2aa896511ea 0x4403582b108ea 0x33c410280471256)) (q (w 0xe2127c24f09fe 0x93c01cc06b07ce 0x224127425b808e 0x4a46b087468faf) (w 0xa5c14981611a8a 0x29241ca8db68e8f 0x5c40da87a90902 0x253c78287d70e8e)))) (q (q (q (w 0x11d438389651032 0x166c023892b0562 0x1d1e127801104b6 0x231c40c80b90ee1) (w 0x93c023892b0e0e 0x2df41ca89f68faf 0x1c9c27684d51e0a 0x237c335826d0fae)) (q (w 0x11d412789650e8e 0x24ac008825b0562 0x12a44a744d5808e 0x12a42ca8eda8953) (w 0x259426a8939010e 0x24ac383891b0022 0x166c4ab825b008e 0x68c0218e5a810f))) (q (q (w 0x93c2ca81cf0b3a 0x1ff42de8b968347 0x253c78281710f52 0x11d438389650346) (w 0x24ac008825b0562 0x38bc2cd8957008e 0x21e12780871212 0xac423a85b3118d)) (q (w 0x166c023892b04b6 0x1a6c48d808711be 0x3c144df89390cd6 0x11c4958965129e) (w 0x4412d82b11236 0x68e043824f0b36 0x28dc75481090371 0x21c0d18cf107c6))))) (q (q (q (q (w 0x12b459b4087849e 0x1394339820503b2 0x1dfc42189390ffa 0x1c1c23a855502e2) (w 0x11c495894f049e 0x96c15889651236 0xe540a141098022 0x58409481bb148e)) (q (w 0x42414b8f1700ae 0x1dfc3d488431272 0x253c2aa8e0302e2 0xac423a870712ca) (w 0x11c495801104b6 0x93c1f3824f1236 0x71c2e84109810e 0x1dc41418c108287))) (q (q (w 0x12943bc89a507ce 0x231c08488df0172 0x11d412787071236 0x11c495825b0562) (w 0x9c49c4109810e 0x155455d84ad137e 0x24ac4b283e7129e 0x96c158891b008e)) (q (w 0x93c08480870022 0x22044f386ea808f 0x128c0a48510810f 0x1d2c3ff87770a4e) (w 0x368402341098ffa 0x223a0d1c3dd008f 0x6e61fc83f503e2 0x2c342d685af04f2)))) (q (q (q (w 0xaf45b741d98f62 0x139445d424f8b66 0x1e6c4fe8a750ce2 0x93c46088c3158a) (w 0x123c07d8d4906fe 0x1acc74582b108ea 0x93e023849d0022 0x14dc40180d70d2d)) (q (w 0xaf43388913152e 0x290212dcd490a02 0xaf4338892309ca 0x35243a880fb124e) (w 0x443598e8b0562 0x19c42728eb887bb 0x2f043cd89dd057a 0x96c1ee824f11b2))) (q (q (w 0x22540d180fb1a92 0x3a2c1588751091e 0x264400880470d66 0x93e023849d112a) (w 0x96e0238d490ae9 0x264215ec49d06ad 0x2e8a1abc27f093a 0x24c21eecd730aaa)) (q (w 0xf7448788bb0102 0x127427482b1047a 0x9b400880fb063e 0x333415e835707ce) (w 0x43449240818052 0x1be43d984750a1a 0x2d145d387ff0ffa 0x21ec5b782bd84da)))))) (q (q (q (q (q (w 0x204280803d0562 0xa400880fb1a92 0x11c0d1825b0ea2 0x155c0b84081849e) (w 0x14dc34c87fd06fe 0x140407d831f126a 0xf4158847512a6 0x1d444938a351a92)) (q (w 0x352446d89171bca 0xa40d180470d66 0x96e0408011049e 0x1acc33780a10ce1) (w 0xd5c62e893286af 0x19c42728de50f3e 0x2d1407d43578d66 0xd5c050891e87bb))) (q (q (w 0x352428083dd0ffe 0x19c4272866f0022 0x28601486b31bca 0x31b446b83e711b1) (w 0xac45e385371326 0xdfc66688d3007a 0x3ec24e80a111a2 0x227c50840a18022)) (q (w 0x1ff40818671152e 0x21ec489855d0d56 0xf448a82b1136a 0x1acc05088cf1bca) (w 0x4407d8029063e 0x93c040825b0ea2 0x1b9a040c0470346 0x52409340a190b2)))) (q (q (q (w 0x2aac26c4095812a 0x301c1dd81038902 0x205400741278676 0x1a8a0a4c6270c52) (w 0x320a093c149024e 0x2acc47441498e92 0x149451182b50fe2 0x22cc1908c268347)) (q (w 0x68e5e381a31176 0x214c127c4ff0409 0x1e441a7425b9196 0x17dc2a081470daa) (w 0x36fc6d787090fee 0x14b40148f9914ba 0x2d7c59e86750a5e 0x9c4698b4d08e6))) (q (q (w 0x3684467880f0202 0x15b407d88cb056e 0x2644008849904b6 0x212c03581da828f) (w 0x3ec3e687fd19e2 0x13fc33b84990022 0x36840a38991004e 0x33c40ed8fc684b7)) (q (w 0x19d44c087eb13fa 0x264427f802704b6 0x19dc24c801101f6 0x93c0a3c1471b42) (w 0xac45ed806a849f 0x93c33884e50346 0x4407d81470d6e 0x14945af41478932))))) (q (q (q (q (w 0x33c4158868503fe 0x275435b80270072 0x126400880fb09fe 0x68e0a38da10cee) (w 0x149405c884f0e39 0xac40d38dc308ea 0x126433b803906c6 0x10c0a3801101f6)) (q (w 0x51e55d8da10346 0x4560c480ef0229 0x51c5018a1708c1 0x446df80fa8347) (w 0x1ba44e58084834f 0x69c2f280858b3a 0x1ac55d8da10cee 0x69e24c86750052))) (q (q (w 0xa40d3801b1b7d 0x2aec24c80fb0cea 0x265c74741a78022 0x28443ff80dd0eee) (w 0x19c29b83210d2a 0xac437a85250cfe 0x19dc24c80fb034e 0xf92033c0111b42)) (q (w 0xa4c17882e303be 0x341c64182e90232 0x77e2928a170e96 0x345af832111c9) (w 0x14dc3c181df0ffa 0x19cc0088da101f6 0xac429284ff028e 0x77c67881d283bf)))) (q (q (q (w 0x13fc0088abb0cee 0x126403384ff0236 0x46e390800c80cf 0x126408d80390561) (w 0xe600880fb00ce 0x3ec02c81a30efd 0x69c15841a38022 0xc6415680d70346)) (q (w 0x2ffa01cc0670072 0x1fc43cf87770d82 0xac437a86590a4a 0xe448781a706fe) (w 0xe60a38da10932 0xba43328e310901 0x19e0a380391a0e 0x68e33b8afd0d09))) (q (q (w 0x3ec23a852519e2 0x69e6d08abb0022 0x139403387f10eee 0x6ac02b40678072) (w 0x368424c879f101a 0x5740944057828e 0xba43ab80f7052a 0x1fc43ff867b1306)) (q (w 0x34dc1dc801b00ae 0x123401484cf1a4a 0xac4035867514b2 0xe4272802700ce) (w 0x19dc24c801101f6 0x9e55d81471b42 0xe63f887770345 0x154c68382e90cc1))))))) (q (q (q (q (q (q (w 0x368433b8685004e 0x11d400880fb1576 0x126403582b1028e 0xac429284750072) (w 0x2aec6d0849900d6 0x69a01cc01101f6 0x27f469f837f152e 0x128455d801b0fd6)) (q (w 0x158c32c87f10eee 0x4407d80270072 0x18c200dc4750a4a 0xe400d82b10ac6) (w 0x1e241b4401b804e 0xe655d8446804f 0x15e008801b0cee 0x74c033ce3f03f5))) (q (q (w 0xf8403381da828f 0x814318801101f6 0x19dc4c087eb13fa 0xac2033c05709e2) (w 0x15544dc415d86de 0x3418c82ad0556 0x332c158847b02ba 0x7fc1cf82b51d56)) (q (w 0x3ec33b868503f6 0x15c27882050022 0x57602b84f11452 0x21c26583590d7d) (w 0x2442fa80d702ce 0xc8c6da8691055a 0x12fc4fe87490632 0x1fac23b847b14d2)))) (q (q (q (w 0x26043bd81ff0fe2 0x20b4102894b03f6 0x3ec27886770592 0x57441582f70022) (w 0x15c0338ccb0562 0x24c410281fa80cf 0x3e2c3e687fd001a 0x13c466582b100ce)) (q (w 0x57400880fb00ae 0x2d402b84f11452 0x2e043c7405782ba 0x143a033c20b173a) (w 0x202043c3f50a46 0xbe413e40b580ae 0x6c040415d8dca 0x3aaa0d1c8e702cf))) (q (q (w 0x4427882050cee 0x239a0d1c1a30102 0x68c040801b092a 0x291c12289788347) (w 0x9ec0ec41a78aaa 0x31c4bb41df8e9a 0xe2c0628060849f 0x31606384b1096a)) (q (w 0x1714623844f1abd 0xa9c6b4425b8b92 0x12947b980bc854f 0x2544011893c856f) (w 0xbdc5cd86a285ef 0xcd41558b930376 0x22244a143578d1a 0x113437243598562))))) (q (q (q (q (w 0xd5c4a389bb139a 0x1f6c4fe87e31362 0x9f415889430cd2 0x8f4031882706b2) (w 0x297447f8a031fde 0x24bc33487dd142e 0x2c321abc2b11286 0xd661bc856f005a)) (q (w 0x250a005c6a70015 0x208a1b1c2b10582 0x278417043698d52 0xac415d894286df) (w 0x15cc145867a87bb 0x250c16088d48517 0x295443b43e38562 0xb1445e43e58aaa))) (q (q (w 0x113e15d88ea87cf 0x1d7466383bf0db5 0x1f743f1852d142e 0xdfc3348b2d1ee6) (w 0xd5c4a085a71222 0x209c044892f0dea 0xf8c24c82b11286 0xac44a1844f0202)) (q (w 0x113e158894307ce 0x118663086e510c1 0x250c16286b11179 0x31c25a449d8562) (w 0x93a148c1b50522 0x2482254c0c71432 0xf8e1f1844f093a 0x2a42081caeb0205)))) (q (q (q (w 0x29542a1444f8856 0x13a618c8c5689ab 0xa4c0d583d100e9 0x251446a88bd060a) (w 0x250c1f182c1058a 0x3fb446a40758562 0x14064f082e689db 0x1224061450d8872)) (q (w 0x127624e88d48a23 0x93a2b6c3dd11d5 0xc3a2bac0c70d3e 0xc143e245bd971a) (w 0x31c34f80c48c53 0x13b61b184ec818b 0x32c25d84890719 0x267a318c05d09e6))) (q (q (w 0x31c6498b251f82 0x1172330c5d31342 0xe7c015c6e50056 0x250c160849c88bb) (w 0x250224ec9210562 0x13b61f1894509da 0x1d45f086a1128d 0x1d45f0466b8632)) (q (w 0xf8c4a286a9128e 0xd5c2b643e38cd6 0x10a21abc49d09da 0x21044cc893d00fa) (w 0x2d1449f85e50bde 0xf8c696894718ae 0x1d447f8357128a 0x13b431a82bb11d6)))))) (q (q (q (q (q (w 0xd8c46a87a50082 0xac44a182c5117a 0x2cb47b9878a8adb 0x31844e6837f0dca) (w 0x15b44a3891119b2 0x8f403a88ff1a5a 0x27f41ab894507c6 0x24bc27686690fb6)) (q (w 0x15b61588943093a 0x1d34373827b0d85 0x336463089cd0f3a 0x34b41bc88ff128e) (w 0x15b42a9817100ea 0x23541f1823d104e 0x1f741ab894506c6 0x13b433487db13fa))) (q (q (w 0xac44a1849d125e 0x13f434087a680eb 0x6ac488829300aa 0x1d451785731562) (w 0x19a43ee82c5117a 0xd5c4a2836311aa 0xf8e1588943093a 0x174c276cca907a1)) (q (w 0x22f41f18557127e 0xac44a18075058a 0xd8c46a8357128a 0x15e40d5829a80eb) (w 0x2a343ee80af145e 0x127411e83810cd2 0x105c65482b11286 0x23541ab894500ea)))) (q (q (q (w 0x2241f3407586c6 0xac44a183dd11d6 0x270421c407580ea 0x268424081d50416) (w 0x35c5c7423d8ac6 0xd5e10589ee8563 0x1e4a1b1c3bb0725 0x9c436143938dc6)) (q (w 0x21bc37f82b687bb 0x15bc54643e38dbe 0x3cc26b43e78cb6 0x183224ecbe50676) (w 0xaca26bcca91c96 0x159409a80f71812 0x4d633289a10ace 0x65e0e081970b5d))) (q (q (w 0x1fa22b6c5ed0a89 0xfd444745118a22 0x3ec4b143f587f2 0x183601489068adf) (w 0x167475f8a6716ed 0x38bc008844719e2 0x167655d80470036 0x167432dc6770101)) (q (w 0x16e409782e48b3b 0x1dc45545b98ad2 0x944286466b80f2 0xd419882ab1c92) (w 0x12146a581fb17e2 0x16742d1859d09e2 0x7ee0da8142806b 0x1482337c82d049e))))) (q (q (q (q (w 0x2dbc638852193fa 0x2d45e78dc30cde 0x19dc31a821b19e2 0xd407d859d09e2) (w 0x11ec3378cb68437 0x2d40ed81ff1b86 0x1d471f8cf1040a 0x86c2ce84f101f6)) (q (w 0x3a01ac677006a 0x36d41f040b588a6 0xd601a808083b7 0x6960d285011751) (w 0x19a01ac0110069 0x332c01a4067862e 0x16845fc41ff8b3a 0x16740ff84f50ce6))) (q (q (w 0xd408b8035007a 0x8146e140358b3a 0x12e201ec4f100ae 0x17041728d5b084a) (w 0x86e3118cfa83ff 0xb942e38dfb1ab5 0x114c16c829488a7 0x2b40be81ff0436)) (q (w 0xd4418866513ae 0x19ec02341ff905a 0x114e278854c85b3 0x1a4c3fe8a1705b1) (w 0x179410d833901f6 0x2ccc174830309f2 0xd40ff8663018e 0x11a0ffc8950632)))) (q (q (q (w 0x19942b181ff007a 0x1a9401d403d818e 0x1d44008803c808f 0x192c3228e88807b) (w 0x6401a80111352 0xc5c08b820b0ad6 0xf4599899b03fe 0x3c0bb845283ff)) (q (w 0x324c76589ef0846 0x15ac10581ff0f1e 0xf608b803d1062 0x26a44de80471d11) (w 0x5ec01a821b0c96 0x15ac2c6805d0822 0xb7c4188487105a 0x13d46a04047807a))) (q (q (w 0x86c38281178972 0x11c06380a31012 0xf416f817b105a 0x45c25a403d806a) (w 0x11e01e85dd018e 0x11c41680a305cd 0x1c12023c03d0bba 0x20b4051c0a309e2)) (q (w 0x45e01e85dd1012 0x7fe23d88a70989 0x3146ba87511701 0xb8c278824f0962) (w 0x31c4168809022e 0xf42ee80470406 0xf42df8664808f 0x28c3324047808e)))))))) (q (q (q (q (q (q (q (w 0x11e4188047105a 0xe3c5ce815b00cd 0x10ac2118c9280cf 0x1d442a680671ab6) (w 0x56c3fd817309e2 0x31c1c78487173a 0x247a01ec03d008e 0xfc023c4ff1116)) (q (w 0x19d403a89a119e2 0x68c00880fb0642 0x20400d803d006a 0x123c008803d0072) (w 0x11a01cc0810036 0xc84040801b09ca 0x33c401ec01101f6 0xd40d1867500ea))) (q (q (w 0x814223403f892a 0x19e01686de808f 0x3ec53d85211b85 0x44040875100ae) (w 0x168c5b780350346 0x7da01cc039007e 0xf4102405793da 0x19d403a80350346)) (q (w 0x4422340358072 0x196c01c803f006a 0x684110403582ce 0xc7c6de800c8073) (w 0x4407d8075007b 0x332c01a80290102 0x33c40a3403f9c7e 0x13c404086770022)))) (q (q (q (w 0xe7c1ed403f807e 0x13c4102803e8147 0x19dc0088046807f 0x2432023c0810036) (w 0x139427d891f0146 0x1ac4918075008e 0x20400d801101f6 0x1c442b18084808f)) (q (w 0x36fc23b85e51152 0x165467884e509f6 0xfc18f82ef008e 0x3ec01a80290cce) (w 0x20400d86770022 0x6e2aa8bdc8023 0x1b0c42a81ef0dcd 0x9cc5c882cf033a))) (q (q (w 0x16bc43c85ac8053 0xfe0118074806b 0xfd2023c7cd1755 0x241c4aa81250242) (w 0x2a52035c011106e 0x1b2c3df408188da 0x83c02d8178810b 0x11a41f540fb9b9a)) (q (w 0x373407d836e822f 0x258470c895481f7 0x69457c41478022 0x8c19a8d7901f6) (w 0x14341288af881f7 0x3ec011807b066a 0x2ac0ad801680f7 0x9440eb82e105ce))))) (q (q (q (q (w 0x1dc03d82b302ae 0x1ee19a802301f6 0x24dc48c8da31251 0x4476940ab8022) (w 0x10427e8ca281f7 0x169461b41578b4a 0x5ce2dc866482cf 0x162a0bcc47b1b3d)) (q (w 0x442d44027804e 0x686008894c833b 0x23720d1c0111189 0x4449441a58022) (w 0x7be008850283af 0x2462102c011126d 0x444b0420f8022 0x886008895a8437))) (q (q (w 0x2552128c01111e5 0x4441b42b38022 0xb7e00886b885b3 0x3c2a173c0111681) (w 0x4478e43038022 0xce60088868862f 0x3bfa1b7c0110fdd 0x44710438f8022)) (q (w 0x10460088c8c87d7 0x2d3a046c0110119 0x4480444238022 0x123e0088d5288a7) (w 0x922047c011011d 0x4458b42498022 0x13960088c04892b 0xc2278c0110ff1)))) (q (q (q (w 0x4445240318022 0x13e60088e9c89eb 0x86a008c011183d 0x86a27dc95d0c9e) (w 0x3aa27fc8df0582 0x16645538a4306da 0x26c45d68ae081d7 0x381424086690fc6)) (q (w 0xdd41a4436d81e6 0x10423684fd07e2 0x262c530408d811a 0xdb4469808d119e) (w 0x13e40118f7f06aa 0x236416288b107aa 0x600088da811b 0x13f457083950f0a))) (q (q (w 0x2cd458888cf0082 0x157469f85370ffe 0x2a7c1c8436d91b2 0x20635780808723) (w 0x238403d8f990721 0x13e403a889306da 0x13fc16288b107aa 0x47bf436d91a6)) (q (w 0x13fc1ea8023011a 0x14e44bc400191b2 0x26c43be85811552 0x336c3f187db04f2) (w 0x2044678669073e 0x17f42fd807b119a 0xa741b683551a8e 0x157416288b109f2)))))) (q (q (q (q (q (w 0x234c03a83d511b2 0x13e404480011126 0x370a000c2c51162 0x233403a8ea30c22) (w 0x1a4c5a28d3f0632 0x404488d31efe 0x179427c82c51162 0x13e46ff8622811b)) (q (w 0xd5600082c51162 0x2361aa8a390119 0x13fc68a8e2b1199 0x2e4a046c08d09f2) (w 0x73c21482271a36 0x180c30283ee844f 0x1f6c3be84830136 0x1a5204dc669073e))) (q (q (w 0x224c0118f7f0c6e 0x35c51b402389f2 0x27f43be8023098a 0x1d92011c4bd09f2) (w 0x167c51b82271cee 0xdb628e807486ab 0x89a1c8c51900e9 0x28da113c0410b3e)) (q (w 0x1041aa43ef81e6 0x18540754429839e 0x13f408a84288907 0x1b1c6b344298082) (w 0x140e71d82b28a03 0xaca286cf7f0add 0xf540d045198cfa 0x148654582d88a3b)))) (q (q (q (w 0x27022c5c5bb0441 0x121453e458d8ac6 0x16762b28e728b2b 0xec20e8c59f03a1) (w 0x19a410d43b18b2e 0x96627e82588b43 0x21a010c02110d5 0x13bc0b2408788ea)) (q (w 0x168e671825082cb 0x11122d4cea70435 0x14e406d44458d6a 0x117e27b845e81b7) (w 0x12084c4750211 0x126c10d40058a4a 0x12e02583c88937 0x1d21e4c48700e9))) (q (q (w 0x2b2403a4487891a 0x10262048074891b 0x1d2207c40f00e9 0x103403a44018802) (w 0x10162028074881b 0x1d209cc13900e9 0x102c03a41338266 0x4c609880748817)) (q (w 0x1d209dc13b00e9 0x146c03a45b99ec2 0x1d628f80748a37 0x10520a0c5050281) (w 0x141424b44158a0a 0x5e2828016892f 0x190a00ac5050029 0x60c06d450580be))))) (q (q (q (q (w 0x12e026804a81b7 0x118c10f8e230871 0x13f402083e908d2 0x292c58982d4809b) (w 0x25e4001885c8307 0x160a001c581048a 0x87e0158605132a 0xb5627983c90889)) (q (w 0xebe27183af001d 0xd8e2cc81cf06c5 0x1842f0830d0f89 0x147e30b83d71bee) (w 0x10dc20f87d90a85 0x10de33487dd1406 0xf5c28f85d71db1 0x20a400782950662))) (q (q (w 0xaac70582a702fa 0x341a155c597055e 0x3a1ebc4751972 0x3e407b84cf076a) (w 0x22c404484f8876b 0x69228fc1a5058a 0x77c3ed408d811a 0xda400045818fba)) (q (w 0x9722c1c1a509f2 0x42c186a90016 0x13e2000c1a509f2 0x60468001116e) (w 0xe0c262847d01c1 0x11ec38a87190dca 0x335c52e88de811b 0x2be40be88cd1ca2)))) (q (q (q (w 0x13e40e78b93055e 0x433487dd142e 0x339c00040e1834a 0x11f62b3898484bb) (w 0x21522c1cd23001d 0x1d2c3a68c8304f2 0xe841bc86ac8b77 0x16ec1fc850e8743)) (q (w 0x3ac1c745bb8e96 0xc1465740eb834a 0x13de27b8a2a8b7f 0x17062b385650185) (w 0x171e5b68fa30a35 0x22c4e2859d01ed 0x16640e78ec301f2 0x28822ebcb93146e))) (q (q (w 0x16222fdc3051122 0xe22fec0770072 0x1dca01cc2e505e2 0xfcc1c841498292) (w 0x183403d825085e3 0x4ec03a463784d6 0x12de25b82048c87 0xe4202bc23f00ad)) (q (w 0x46428d4645891a 0x119e23385508c97 0x12da327cfed0349 0x1e5c1be44b789b6) (w 0x1d2c04385ba8cb7 0x11d418f86990ffa 0x1336266854c810f 0x1abc593833b0d41))))))) (q (q (q (q (w 0x199e09d851a8b77 0x3902337c4e3041d 0x3e9c2c146718676 0x4840a484a08b07) (w 0x17bc5d741218a4e 0x4fe273813e8293 0x1234250c40d0721 0x9c21a86448ce7)) (q (w 0x10d6099851a804f 0xa2e5178a170515 0x4340a781ad0ecd 0x260c2b98cb10b5e) (w 0x1e6c3db863b15ee 0x1bdc38d87c30ffa 0x53e135874d161a 0x115c2fa8b23108d))) (q (q (w 0x39407184f0835b 0x133c0e4848081c7 0x134a135c3bb0b1a 0x81222bca7f10ae) (w 0x874010417982f2 0x19d62b885790ab6 0x494285875f0df1 0x142e0b486eb10fe)) (q (w 0x19f62e1840900c1 0x37221ecc5f707b1 0x4fe2738481027e 0x2d2a33fc9eb0341) (w 0x15a42e146858ace 0x218c09d4697881e 0x28b209dc1330d2e 0x10242e446978a4a)))) (q (q (q (w 0x15ac2b4861a8d37 0x1a7e71880708c37 0x7840f185a50085 0xbb462684f083c7) (w 0xb6401a83f700d6 0xacc2d781f30b5a 0x27ec62e406b8c1a 0xacc10781d7011e)) (q (w 0x1a8662084b883e7 0xe4428d89b716a1 0x8c634186870462 0xf2442081590d41) (w 0x1ff40f8889c8d4b 0x21e18f8699010e 0xb642d681b90b5d 0x12d40b0868a8373))) (q (q (w 0xe422efc5df00c2 0x1a9e1e484b9084a 0x1a9c356cc2f0a35 0x5bc26046b38792) (w 0x15542f889f48983 0x1ade07a8d3c8be3 0x68235cc27f0a19 0x3ea360c0111686)) (w 0x31041c846c38d62 0x1ba61e486db8972 0x2adc03084270721 0x9a606783c904d2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,140203169054772),(1,7261357683376951388025321393684503),(2,7018530801072249300242270936801299),(3,1842008533760098308),(4,140754468511931),(5,140204713058487),(6,1720444882751512638),(7,13825851550),(8,1053968765165699183),(9,8560329699377060315302),(10,837759151358828635),(11,878288799226093659),(13,563006583773552690),(14,17716936713),(16,2804139310576214229020),(17,124830114081686975790374964),(18,63478344428853673424253514696039317508),(19,71939646596776410226425946),(20,234974297003671677466022897500842834367305869676396548),(21,812122518572179546708199587864),(22,1787965339641208836),(23,129208120058014),(24,102266796179507),(25,163425616602537183590800834564),(26,7342504655672929123519163965603844),(27,873798943896756375),(28,1053945679448416410),(29,140754468823227),(30,572025878260408379),(31,2089050),(33,13423018121),(34,14943574136288721600516),(35,572025878461505589),(36,24483625881584896529629188),(37,111234309995293603218694183),(38,42041703642714585734244390917127848089),(41,1842014031989407748),(42,130305819582628),(43,23576378033471526839533598),(44,1540300897656692758),(48,13691617436),(49,1531292598487629901),(50,72544367765507104617062536),(51,22972025790621703985135620),(52,222656339492894),(53,33069976080143050255253520412621774968399576973342),(54,126457461932231),(55,12617949221),(56,959373385405841557),(57,71939646596771461551407241),(58,115462278168666),(61,140203437547703),(62,16107577515),(63,1711436583582212125),(64,140203907424409),(65,1297054836638056472),(66,201765618565150),(67,172881721451251654893619234446873591242756),(68,14429905049),(69,131405465510039),(70,6937309544818164998851397186502660),(71,116561655300165),(72,13020446739),(74,1270046982769172501),(77,2576165632286577440683688525545496),(78,1148557008905388090),(79,127242468005662085500534803),(80,69952611182129015603058513928238907396),(81,4685936915517463404606),(82,116011497177237),(83,200569863221943476769842831394),(84,12147204133),(85,7896161336627907321948),(86,7748506298356499398804),(90,8781587038872203018398),(93,12544200348022960726045),(94,10182836931263069331474),(95,83419239239165634297397269),(96,873797844385079445),(97,959373384130699413),(98,972894630990676130),(99,14295916706),(104,810737553594581141),(105,116558635663509),(106,1711563579859837011),(109,15975290243231277899801),(112,17114234932),(113,297131906443057227474093228055),(115,10256632915856673923090),(116,13355938164155175542863),(117,1085498367583617144),(118,118211393167510),(122,1144016572014116915),(123,968380584794800279),(125,1491096),(126,963870936712634520),(127,574469165813545554062840373399),(129,8781690628810458259639),(130,1720444884228071483),(131,959382182505422999),(132,1724930340437008413),(134,1630372891680661578),(135,202317723590735),(136,65289152325561135817457800),(138,972878135497531528),(139,8560212598639050653832),(141,4686035994709265653822),(143,589434359556551355856637548077211856322564),(144,28413114451216253611106333),(147,140203236450487),(148,954852741670437013),(150,1080994218401947820),(151,873801142919995547),(152,873787398689087578),(153,102814874558554),(154,8523364151435170635959),(155,7969961829224957722777),(156,102815008776282),(157,72846562344939210748944474),(158,563003835598676036),(159,127008022741145),(160,837756402579759195),(161,1058448729051529379),(163,9298212921440498843690),(164,572023680713678896),(165,963886880704323638),(166,76775571254178210016354486),(167,314470926191656338356366139445),(168,1531271707766530077),(171,72846267097939997462438041),(174,309508586679007398065590206468),(178,959382182841122972),(179,596756620140138458204742426777),(184,15385399762888094793796),(185,71637525727740710482100381),(186,968391030155305118),(188,64682143575886925763665970),(193,4685981958111075426374),(194,4103821697397706834976641371905822460295135236),(195,15385147566256697024516),(197,118761215729817),(198,88521290514584),(203,896357448549122629527230857255),(206,131957033582792),(207,109417084915129651878133802),(208,15436021862),(209,10201530392),(210,12080578612),(211,108202661236107752769863710),(214,572019280922140745),(216,1315079681447600162),(220,60150000970799032473778193407108415506),(222,1612349146650828835),(223,1612347497383387183),(224,1324087980348203042),(225,1787985130246430754),(226,69827109306427),(230,1044935731011936392),(232,140203236335799),(233,9372081028507381710934),(235,14228062292),(236,68623626612401474069734359949862125572),(237,115461271246283196341411934),(238,1040442026653696164),(239,69294386187834199039426096137224028164),(241,1085464278360948888),(247,977398781112287384),(249,8634031099576289296471),(253,1058448729051668643),(254,208915598254117),(255,3615985226845662887958),(258,14362280022),(259,102761830983068566870712357),(263,13422755912),(264,13135613073079688339529),(265,1342104578082299938),(267,572019282264514639),(269,16912449656),(271,520010946260950167778798560975921038475288),(272,16107110512),(275,1080990917652308121),(276,104465886896278),(278,103916332425365),(280,140754468618330),(281,1477241706377764937),(284,2988723862498156331038),(285,14130669882906021371977),(286,8671010164367529828535),(290,1612345298024710191),(292,13208949749344904347686),(293,8671010155021345276062),(295,972894630520987810),(296,12214796342),(297,5152313940969350606445128260706462),(298,76473265913203121821540508),(299,72846340961476385917362334),(300,1044948926493917337),(301,628946084214071732561583095975),(302,140203907252276),(306,3615953696699328118806),(308,9335011870834148155482),(309,1058472920522350799),(318,1747438439814627332),(323,8818602140153620652183),(324,109963243364424),(325,229256563802165),(328,972894630185443493),(336,1085497266327339204),(337,382843905034723349),(338,11437553315291882373142),(339,8560329705972787765399),(340,199567937781810),(341,8892371085555127460006),(344,1040435979809480727),(345,15704457322),(347,6896702644716395833221429242036242),(350,4746608772218712112815189873090613),(357,1860040527677186101),(358,633898146454999612642135916720),(360,9445872508402115453085),(362,1139543211171323994),(364,983045),(365,127008023060633),(366,8338770589565932830883),(367,141304291885296),(371,100616522104934),(376,14093598795),(379,126452293746778),(382,9445872508952072814781),(383,102768066577119801248350228),(384,465523227511552005697920345700783280603160),(385,1711506409349611640),(392,8892393622246505341086),(393,14228742341),(395,94907539839257717953232922),(398,1414162722144378906),(404,1720444883556589615),(405,233653805047855),(406,1720444884227645487),(411,1071983720075436215),(412,1144052859925217400),(413,140201558532279),(416,139650796044470),(417,4685981958111075426342),(419,9371792768990950310058),(420,8121016388),(424,12175729348854992699467),(425,12027664488512367419461),(426,8523301086195369623688),(427,8707921664715710226595),(428,1022658461473636684649176801284),(429,13134545697975621091346),(431,128451984265228652957433923),(433,8892371093253319483550),(436,140204712616119),(438,13557252186),(439,1053959974776700996),(441,17114734827),(445,544985588395778121),(446,1022656044101626310457158811652),(449,1783477685348655150),(454,112163609419970),(455,1490997),(456,14094516314),(457,192969525542942),(461,115759259409573960326201403),(464,3800452668132514504771),(466,12027664488512367419458),(467,12027736546106405347394),(468,12027736550504854511682),(471,532378297377559458384792715415),(472,8892371093803075444872),(474,65289927304998209281343639),(478,963883583378350274),(479,1769956437951479812),(480,9372081028507381481530),(481,1035945575865442498),(484,14295916634),(486,14353287334229856444462),(488,1139539910958948505),(489,8707786551778684231817),(490,126455917781094),(491,4612127421224354021426),(492,1765480880501809182),(493,572007186294161470),(494,14647012061241271402500),(495,572019282264440880),(496,14094393464882962882654),(497,3791291394540506469262222596737340354397880324),(498,69293758047160790948467845551450456068),(499,544989986441961492),(501,98964436090941),(503,127008022913177),(506,264946674236677399775751061508),(512,113813212455002),(514,112713566543962),(516,129206375243866),(517,113813078171738),(518,129206509461594),(519,129206240960602),(520,139650191523903),(522,1053955576127045723),(524,1486240109874995269),(527,1531271707766693965),(528,195719647174733),(529,15533122346360974778418),(532,127007083389081),(538,115461271560282),(539,36573511307567041064845342),(540,927844889882189994),(543,1878059873988960291),(544,139648178307193),(545,117111478722713),(546,1139543211373142226),(547,9372081028507381694548),(548,140751985565895),(550,1860056470931546191),(551,1071985919098757325),(553,927846539149631608),(554,1058448729051619482),(555,72846340961481884616507545),(557,1513254010252525640),(558,6652907679699597764102708732870680),(559,70125556782979528468431001),(560,63478344428853673645614443581560569860),(563,140753663287456),(567,9408920469058071322760),(571,572025878461530172),(572,127558852665507),(574,127008828219545),(575,1540282755445858323),(576,14430134434),(577,1085494516071694494),(579,14430134362),(580,76473229033234569377570969),(581,1657521483037859919),(582,14161297498),(583,109959216537669),(584,118210520662199),(585,68724040630308),(586,9372080998813184933980),(587,963886882651136091),(589,9372081028500267262014),(590,1148536115969843353),(592,129206710820954),(596,972894631259185314),(597,65592084914384825035800735),(598,9372081028507380973679),(601,17181958319),(603,537330357035763003818068631625),(607,231452701007907),(608,1540278906819960863),(612,1139539910891839641),(614,968389932321661088),(616,98966248038424),(618,63477898215835743663499956665440387102),(619,139101912604825),(623,15503909065),(624,1139542662825025693),(626,15704457315),(628,1720480069539733611),(629,1148544913002537143),(630,1139539912032690329),(632,36270652577777240387076114),(634,15237848374478392541266),(635,959382183109795993),(636,1491124),(637,9298240003512543969374),(639,16912908412),(640,19949268479188367631859716),(641,15704719466),(642,139100369035412),(645,4694826836850772840212590222060745470091943940),(646,17047126142),(648,5132031526832190160415433895649366),(649,12765709898993914953754),(651,22884966468),(652,15704965226),(653,14094123098),(654,15436513382),(655,14429880372),(656,14227791877),(664,131953475919984),(666,1878082964404478034),(673,3505286745255513014302),(674,202317723713583),(679,140751985434783),(687,1612349146651091011),(688,860270550479233111),(694,202317723689007),(695,17046683768),(698,972894630990749858),(704,7646740799727704179891019064770564),(705,1040449725248553143),(707,1085495065693233288),(708,1144017671995867295),(709,16107618416),(710,1058472920455176358),(714,127008023158991),(717,138554169589859),(718,1071983719337189542),(720,25234997372),(721,819702416080937014),(723,1085478023397286041),(724,138554169589796),(728,181974409265182),(729,3615944689500274728985),(732,873787398823305306),(733,17114734775),(734,72544293987514917947080876),(735,1139527816263934105),(736,1040456322787778709),(739,70729908994305803467006042),(742,4685954936513780801598),(744,1058448727910678691),(747,9372031483962671448247),(748,139104396091548),(749,138554573168874),(750,1071985916682657955),(751,626470204061628417977104302252),(760,1612350795918467145),(761,563012082740985903),(765,9335007368884191142040),(766,9371999935123900637343),(774,12483231802),(776,132507192090782),(778,132507192058014),(779,132506923622583),(780,140754603090107),(781,1058470721297547445),(785,140203773485214),(786,8781708643209840279710),(788,9335097463416726937781),(789,1630363545429139498),(790,112161730027669),(792,76473229019716623132762265),(793,9372081028507381202968),(795,9408893385879266435123),(798,70729097265501268687995034),(801,7748542344747919097946),(802,13557317722),(804,8670987630974753603747),(805,14093598747),(806,130304745840813),(807,139104395132980),(809,1040456322788008085),(811,572004986935042073),(812,208915598630997),(813,1022656044101626319253721800708),(816,76473229100788564459217079),(819,945862586926383194),(821,8633918500242575319194),(822,4685914397519326437426),(823,119311441002568),(824,140204712771767),(825,129206509125722),(826,13134424091440370319388),(830,71939794188743395593388122),(831,69517920641329983772049458),(834,130857454854307),(836,1153060609002676412),(843,563003835598676018),(845,8707921672961913077850),(847,959373385875759253),(848,959382182975570068),(850,626468692129532094651376558170),(851,117111746887770),(853,1720444883825385534),(854,945854887996072026),(856,14295670937),(857,959379432652603482),(859,76773652545041582827331666),(860,17046683701),(861,1751936541212688388),(862,441399498229973012),(863,1769950939722170372),(864,108207494967633548543713353),(865,14295679157),(866,12752183319),(867,1823994135250616324),(868,1805985234970443780),(869,224855362748446),(870,229256563744853),(871,572015983461122086),(872,8744729585569922113691),(873,3514709),(874,3547457),(875,572025878461775927),(876,17114734779),(877,959382182773817434),(878,3252489),(879,1783467236833591300),(880,1823999633479925764),(881,220457316237342),(882,213860246470686),(883,217708537167902),(884,117111411343450),(885,215509513912350),(886,873798944165216409),(887,225330175238654026754770034692),(888,1085496715363393709),(889,111233572125530653159161928),(891,233103042428978),(892,231453774987314),(894,3219733),(895,3252501),(897,3186967),(899,1135017065582338117),(900,68723436609562),(901,3219739),(902,968380583385440407),(903,108208232837395946498875465),(907,3219749),(909,53881573244978),(911,9371999935123497664633),(912,210564866072661),(913,3252519),(916,1144052856032034879),(917,3219755),(920,3514711),(921,3449141),(922,76776124651975378916589689),(923,3449143),(925,1724932538856071221),(926,3383611),(927,3416379),(929,9372022453122037629098),(930,210015244574767),(932,3383643),(933,3416411),(934,229254751731762),(935,3219787),(938,3252551),(940,28110846098317549125206020),(941,118761550553109),(942,3481929),(943,216060678782980),(944,117661972283475),(945,3219805),(954,544986138151632969),(955,3449173),(958,3383639),(960,563003835665784909),(963,12618253041643951898694),(966,140754468430005),(968,34155032438489284604035076),(970,1715930288813129778),(972,1540314094212178007),(974,227054654545955),(975,3449189),(976,463921344858964041),(978,110513066582169),(981,886472670311569679483516149833),(982,4685936919366223913033),(984,3383659),(985,3416427),(987,3481963),(988,3187055),(990,102264782921786),(992,66528037437488),(994,1044962119760928949),(995,3481969),(996,8855491114250145751124),(997,255041944849009797557095907332),(998,27985420341),(999,12147007509),(1000,31608786783903552322944493797692688067226759446546),(1001,8744729585569922121883),(1002,14094393462680986837086),(1008,1071985919098699949),(1011,76171182144862937689981130),(1014,68623626612401474180459877984203399172),(1018,1715922041267961876),(1025,572017631923200022),(1027,14094852773211485650975),(1029,118211594346649),(1030,1603410123626815524),(1032,1720444883556819023),(1037,1153061706769539282),(1038,1711436583984922653),(1040,115461338865827),(1042,12617982821817884336153),(1044,127008827957397),(1046,15772328131),(1048,15772303523),(1050,11584834534455803985939),(1052,12147916837),(1054,1085498367583994039),(1056,139103993036956),(1057,12618144960200965808201),(1058,1720444882952609847),(1059,1720444884227907663),(1060,1751970081485447198),(1062,213861655527428),(1064,1603421121025130564),(1066,225328059175747842285173432324),(1069,210015244501051),(1071,1612358492768493606),(1073,8892402629444485013660),(1074,7464768567526741854268912224682012),(1075,68727597654101),(1078,8855504637148756672693),(1080,1486237360290619461),(1081,38085258972482823352860702),(1082,126458065084500),(1083,567654465922341199449848743887566182514692),(1086,229260322119787),(1087,115457101651563058035015710),(1088,210015244476447),(1089,117278938926710469779750916),(1090,13134626769917887266893),(1094,229254349103172),(1099,23576488659887275137712132),(1100,127008023060630),(1101,117112149811353),(1104,6369260994277897953051183638077490),(1105,824255499839234184),(1108,1080992561953177711),(1110,28110846098317550266187780),(1111,918837140468916378),(1115,140204713009335),(1143,76473302905780907611406489),(1203,9335124487216131694765),(1204,103366308167801),(1205,23891075107),(1206,117110136406169),(1207,12148039828),(1208,1058472919918264490),(1209,1720477324451766382),(1210,563000536661114953),(1212,2877935295169953021982),(1213,1441255788768526368),(1214,210015244632111),(1215,127008023134409),(1216,25502392373),(1217,1720444884026351671),(1219,139104127639708),(1220,17114833069),(1222,23892107362),(1223,8744810636617775857818),(1225,4685981958111075426377),(1228,8781708649255677542556),(1229,1139541013624758459),(1231,12752183459),(1232,15772475602),(1233,3800452668132514504777),(1234,3481957),(1235,441402796966223922),(1237,945858734049520399437829693492),(1238,1153061706232447158),(1239,1531305793096949842),(1240,3481959),(1241,66527030706212),(1245,210015244656687),(1249,199018987479114),(1251,199018987479082),(1252,1071985917487964323),(1254,210015244443679),(1255,37782547852687605120819250),(1256,1319590976985120772),(1257,1062978719843999914),(1259,8670929096825860694165),(1260,23891599396),(1261,1603335349118509092),(1263,4685968449511686225982),(1265,186923084324869),(1266,1540287703517159503),(1267,210015244501039),(1268,127006345191574),(1269,4685981958111276711986),(1272,108211478892380371997573199),(1273,129208120172757),(1278,3383679),(1279,207266465562683),(1280,228706942304318),(1281,3416405),(1282,572019282264277054),(1283,441399498230013972),(1284,3615944689499939045396),(1288,572007186294095894),(1291,3416445),(1295,972882533544042632),(1298,1860056470931521615),(1299,210015244378174),(1303,3416421),(1304,210015244394575),(1305,8121016356),(1307,15503646870),(1308,3137657),(1309,69827109437502),(1310,1085498367583903945),(1311,13208440770560141156425),(1314,1612358493171146790),(1315,196819494158374),(1316,196819964190790),(1317,1612358493171146822),(1318,1540292101295194191),(1319,132504641650841),(1322,14094924830806597451855),(1323,23892639749),(1326,25502392379),(1329,196271349284926),(1330,2941285),(1332,3449175),(1334,210015244501047),(1337,9372026984762365821119),(1338,14093884491596361850967),(1339,186931338715141),(1340,8781708652557031366857),(1344,563016479982395465),(1345,631414709925937440259013025928),(1346,69827109306430),(1347,140754602614959),(1350,544982289659494420),(1351,12282257558),(1356,30830375736082308503060484),(1362,68726054158404),(1363,1085498367583764663),(1364,12618036868861838114889),(1365,71939609631215274062962839),(1366,8120975428),(1368,195719647109193),(1370,12684599417),(1371,139104060137653),(1372,23892107367),(1374,38388006873164103020929079),(1375,105011884269662),(1377,104465886863513),(1378,23891632196),(1379,118209782268057),(1383,195720251088973),(1384,131407411994782),(1385,16980517100),(1387,210563054059570),(1390,23958888508),(1391,1540281106178498585),(1392,1612358492768493638),(1393,53881573097508),(1394,25703497764),(1396,23891632164),(1397,1071983718196240547),(1398,8120975396),(1399,8121049124),(1400,972894631594729629),(1401,1531274456680013844),(1403,1720444884228071518),(1404,140200283398310),(1405,1531274456680013892),(1407,12617996332616565317657),(1408,1711484419116605524),(1409,66527634825289),(1410,544983389372465174),(1411,202317723713581),(1412,3948026617973076181042),(1414,227055728476210),(1415,1414164371814653978),(1416,3449191),(1418,7969930299079226622021),(1421,572025879535534172),(1422,465523227511552004791115300514372415275012),(1424,126454038732902),(1426,1040445327000658083),(1431,127008023158985),(1432,195726291542114),(1433,1058449279075770522),(1436,116560447348820),(1437,12618036865013413126166),(1438,4685981949314378358857),(1439,4686035994709265653815),(1441,1612349146651091017),(1442,210015244632123),(1443,118761685950662),(1444,210022761488511),(1449,195719982653513),(1451,4685882870121233834009),(1452,60480052314180),(1453,572025879535517758),(1454,563012083211010128),(1455,563000536795357257),(1456,23891599428),(1458,1540314091527749702),(1460,1139543212782231701),(1461,481935193612558386),(1463,15705358435),(1465,4612109407376003186762),(1469,1053944575775555645),(1471,112712626946228),(1473,4685981961958627696695),(1475,1720444882482815007),(1476,4464575988282216226838),(1477,117658147291287),(1478,131957302050973),(1480,11585127268431583174682),(1481,15503704247),(1482,1144030867007455301),(1483,196819964190758),(1484,115461271264304743219978312),(1486,1058450378654703779),(1487,1720444883825385566),(1488,140203505017022),(1490,29621818896386251586707506),(1497,1540300897656692806),(1498,1071985919434211494),(1499,1067481766225600674),(1500,1139539911093215405),(1501,132507057873052),(1502,963886874597425235),(1505,16980025517),(1506,8560329699926614810820),(1513,1878054926186668085),(1514,1148549310846885972),(1522,118210252169369),(1523,972895731106373785),(1524,118211795673241),(1525,569483248557709473859642834972),(1526,1720444882952609823),(1528,118211795869897),(1529,14093884491596361588791),(1530,1531273906789957709),(1531,12175328524639866028107),(1533,1540282755446382614),(1535,195718774595620),(1542,102266125508775),(1546,9372026982009962094644),(1548,128654940856372),(1549,572013783364026447),(1554,8855473099851636269140),(1557,208915598368813),(1558,12027736550504854511635),(1559,98966449619093),(1562,12765570287405265166362),(1565,94902964501753398823133203),(1568,13624737989),(1570,4685981958110806974537),(1572,1531274456948449348),(1573,972894631594909896),(1575,1711436583582261277),(1577,11585118260682169860122),(1578,1878059875398467634),(1579,1720444884228071486),(1581,14430150804),(1582,195720251088969),(1587,66528037683280),(1588,1342104577746755623),(1590,572019282264440900),(1593,117661368910023),(1594,109961364316232),(1598,1342130966160039973),(1599,16980517052),(1600,810733705035440277),(1601,12765570287955625025562),(1609,1062978718233223331),(1611,118211795894468),(1613,1067456478330593434),(1616,25569280068),(1618,13135162760953424904290),(1620,139101912670389),(1622,31133455808773400576704534),(1623,117110606307481),(1624,195720250826797),(1625,1153061703145193624),(1630,1720444882751512631),(1631,118211795656857),(1633,8855491107653075984456),(1634,1531278304836354068),(1635,25502392365),(1640,65289927318509008163455134),(1642,8389599292),(1643,17114833134),(1644,14093884491595019575358),(1645,66527030820914),(1647,1860056472676393039),(1648,208915598581837),(1657,12618144951404268740681),(1665,13134982602668437577786),(1666,1531292598890307604),(1667,1711436583985127484),(1668,1531274456545771587),(1669,1139513522209980564),(1670,1603468390025469972),(1671,128654941036650),(1672,1878054926387961875),(1673,11584825526704914251795),(1677,131954214576300),(1679,8855477587511365369992),(1681,118210252169375),(1684,31133455808773400778031126),(1685,13135135739355661238324),(1686,17114833132),(1687,1720444884026581023),(1689,17114833084),(1690,1148547113099509926),(1693,131954080358574),(1694,66527634800690),(1695,1720444884026613847),(1696,1071985917353828522),(1698,954879131627323544),(1701,972895731106373791),(1702,2916357),(1707,16980517051),(1708,117657945423925),(1709,112162871140533),(1710,112162736873636),(1713,1139515171880214698),(1716,8560329705972787765414),(1718,65289890285396626838331528),(1719,17114259631),(1721,4685914397519326462002),(1722,124808261599429),(1723,544982289659535380),(1725,8560149539996856205448),(1726,11073953890),(1727,208915598630989),(1728,16980517099),(1731,8855513644349823500479),(1735,12752183471),(1742,860289795624386711),(1746,495452589698654276),(1747,495452589698752585),(1750,572025878461775931),(1751,69827377741883),(1752,13135225823443642024062),(1753,38387453497865138430525490),(1754,14094370921041806483550),(1756,1044962119291003016),(1757,1896066026765459524),(1759,69827377872955),(1761,9372081028507381432372),(1772,88521290481813),(1774,963877533245440151),(1775,64685132308770366667554967),(1776,7896107292886314451095),(1778,140754468823221),(1781,959382183042629780),(1785,9335124487216131555484),(1799,1607854893543809086),(1801,117112149319766),(1802,117659824758870),(1803,117659958976598),(1806,572015983460925502),(1809,139101912670395),(1810,959370086870974621),(1815,12550856879),(1817,8855473100951147896918),(1822,12215058553),(1824,17114833086),(1828,113261979877526),(1830,8892402629997261095087),(1832,1148549312122437783),(1833,140200014897318),(1834,117112082473108),(1837,1080991465596043400),(1841,8523364145386782736542),(1846,102266796220537),(1852,855784545655709849),(1854,104465886994582),(1855,1153061706769293465),(1858,140204713058485),(1859,103366241132692),(1869,1080992568865448047),(1874,139104060276923),(1876,15503868067),(1877,9372081028507381448758),(1880,127558852821175),(1881,963886880972759098),(1882,1080981572541087827),(1886,1603420021513486404),(1889,139651869827258),(1895,139650191573113),(1898,1878061524934475818),(1900,138552223965370),(1923,963883583378350277),(1939,115461787773155301506318398),(1940,1135024768069632083),(1947,1053944575909773375),(1953,846827157684301983855143534674),(1955,8670938104025115451543),(1962,441400597942927410),(1965,12617949357),(1974,106663500767381),(1977,544982289659494429),(1980,846834406221133245058214199317),(1983,139650057355385),(1989,1035930177400258623),(1993,117112082702489),(1994,900822188578897983),(2009,1035927978377003071),(2010,9372081028500267327595),(2016,927846539149631651),(2017,9298122893429356421191),(2018,14094393464882962882622),(2028,14094150240809358573620),(2029,14094267337698205089876),(2033,140753663353033),(2035,10805797016),(2038,16980517045),(2039,14021056788617881100317),(2041,23892369506),(2045,116560313131092),(2050,139104060276917),(2053,13208440770560141221967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476098 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xacc42084091951 0xe4418f83f3140a 0x3fb411082690c1a 0x15bc1e486e9019e) (w 0x28dc4208010884f 0xb8c14a8b8b02b2 0xc7c30683050b7e 0x12f44018a110632)) (q (w 0x5662b786c3084e 0x3dc25581410159 0x12e41c4896f0922 0xc14654830d096a) (w 0xd12255c485052a 0xabc0f0817d049a 0x12a424881c70dd3 0x267a248c4af0712))) (q (q (w 0x325a374c1c70dd2 0x1214654822d0922 0x12a2248c6c30956 0x6d437ac06109b6) (w 0x33c24882931eb6 0x5a248c6c30956 0x210434f898f0bfa 0xc1455b88210526)) (q (w 0x33c06680430922 0x124624286c30956 0xa5434f8367192d 0x1c21b3c4850cca) (w 0x8b41c886e9080a 0xd9c1828ca90db6 0x12143618cbf0086 0x5641b3c2050922)))) (q (q (q (w 0x3f60e380fc82b3 0x101624280c71136 0x396c0ce858519ad 0x10143328e851ca6) (w 0xb9a248c6c30086 0x11ec24881bb1a52 0x154c01f820f040a 0x124636184050cca)) (q (w 0x674067846f0de9 0x10c24881270956 0x5645e18e85007e 0x32a20acc6b10d86) (w 0x11be14a84b90716 0x101423780cf02c9 0x56636181591786 0x28dc0d080a3084d))) (q (q (w 0x83c361815901ae 0x15bc18f83670ade 0xd9e20286648147 0x152421744918d86) (w 0x1a0c0e3807106e2 0x56406b8491055e 0xdc636184050962 0x1246021819d03d5)) (q (w 0x35c1568d1b02ca 0x28dc5e18b6900ba 0x1b0c202815901ae 0x12a2255c305045a) (w 0x12ac1b884af151e 0xdc6361815901ae 0x12ae3068d330145 0x34cc2b784b704d1))))) (q (q (q (q (w 0x28dc0d0820f0956 0x2104159815901ae 0x6d425481650d86 0x10145e183710526) (w 0x28a134c05d0d86 0xc14216860d1a5a 0x9a414a846f0972 0xa52051c6c3080a)) (q (w 0x28c6548061019e 0xfc21340a39786 0x2b407381630282 0x1ce41c487030122) (w 0x10140da82c70972 0x35c14e827f0886 0x32a42df810102b2 0x1b0c657896d061a))) (q (q (w 0x182051c0a3019a 0xa5414980cf036e 0x2bbc28140e79952 0xa4c42081418356) (w 0x39c02e80a3195e 0x9a64d088be82b3 0x26cc57785550a06 0x6ac11684b906ea)) (q (w 0x1b0c2028159060a 0x72c69d43718146 0x10c0ce849103ce 0x10c0ac8fed1a3e) (w 0x17c361840502ca 0xdc2073c0e700ba 0x1ac405180e7058a 0x39e18f8a108147)))) (q (q (q (w 0x28dc329859f054d 0x6d437441599726 0x79e25480608397 0xe421b8c34912a1) (w 0x2edc2c4440b8816 0x644c7801700ee 0x3cdc53a890480ef 0x109e29b800d10b6)) (q (w 0x24cc49a810511f9 0xee45a34105884e 0xe442e384b0884f 0x2c944b844438792) (w 0xf2422184b488df 0x257c00689348887 0x22ec00688c88923 0x257c18f89048957))) (q (q (w 0x36606c87d0895f 0x94425bc2b90345 0x15e02b89c68b0b 0x146a2dfc6b31c45) (w 0xf2421a45c78792 0xe4461786a0886b 0x194e05184f88bfb 0x111624284db0889)) (q (w 0x1a861e486ad0969 0x2104599805b0189 0xc1c06880c480b7 0x16e617805b02c2) (w 0x388c2ef8c9b0d15 0xc1e64980c2818b 0x1442353c4090d4e 0x14462798e131062)))))) (q (q (q (q (q (w 0x36d406380c31ca9 0x388c35385110a6e 0x18c42448841130e 0x312c1c8451189e6) (w 0x35d42e446a78792 0xc3c11186b39882 0x1b6e420898716fe 0x13de27b88ef1d49)) (q (w 0x102a37ac4851035 0x16246178deb002e 0x18411282e50872 0x30bc068863c802f) (w 0x5c02f842d0972 0x19ac6ec8550802f 0x10ac25c8c2f01a2 0x5c3408e230012))) (q (q (w 0x265c686530146 0x238446c8a7511b5 0xc6415881da81a3 0x1ae4006853700b2) (w 0xf240638e1301a2 0xb0406888d283b7 0x2434585bf01a3 0x1df44fe865303b6)) (q (w 0x2605186690fb6 0x89605185fd0b8d 0x27f4158c1050a19 0x892205c6690fb6) (w 0x28c004840b0792 0x16fc21a88408013 0x23844d588d2844b 0x5ce59981728857)))) (q (q (q (w 0xb866a08b4905c1 0x16dc10485490169 0xd841b882e10fa6 0x12e46f583751882) (w 0x174c0b98c2f0256 0x27f42ea89871336 0x28c01d86690fb6 0x5fa01dc0091342)) (q (w 0xb0c25540b58666 0x5ce5c582ac8257 0x2b406b80591ab1 0x1df4095831902e6) (w 0x19a43ed89fd0856 0x12e412a8c411926 0xec345850d0612 0x194c00482251342))) (q (q (w 0x320415640ad8146 0xc240958319015a 0x2684215803b0d16 0x19a43ed89fd0ca6) (w 0xee0518009044a 0x3448e87ab12a1 0x2e7421c831908de 0x34fc28640ad8416)) (q (w 0x2b418489990bca 0x198c0638e130416 0x28bc32982250076 0x27f43f189b10fba) (w 0x2405186690fb6 0xe44352851a8077 0x12e462080748257 0x12e20b0c16102b6))))) (q (q (q (q (w 0x261c11186b30d5a 0x4ac0b08b7f061e 0x3564469412b8146 0x3e541cf8f8a82c3) (w 0x27f40068bb31342 0x4ac33487db0efa 0x28c01d81610012 0x23f2004c0a30a1a)) (q (w 0x4ae69f8693063e 0x17941ca8aeb0fa9 0x4ae0958bb30a6e 0xf240638e130a1a) (w 0x27f43be803b0012 0x28c32986690fb6 0x1a2c36884388013 0x2427986a68077))) (q (q (w 0x8262e0866482e7 0xc1a068ca3901a1 0x5cc06888ef0912 0x12c46208e550146) (w 0x102a068c00909e6 0x310406883910db6 0x28c72a84b10196 0x1c3a068c00909e6)) (q (w 0x266448e86610bca 0x2b431885111c46 0xf2433181db0416 0xf22056ce13018e) (w 0x3bc12941738562 0x25444cf82af03b7 0x3d466d8555038e 0x1df405681730256)))) (q (q (q (w 0x1f6c51789b113fa 0x384c33487dd0fc6 0x34423883c9018e 0x2632980a30012) (w 0x8943458b8d002d 0x12fc27840178b7e 0x2443ff837704c2 0x159457b8c6d07be)) (q (w 0x195c33282b30ace 0x11ec0d08b3d1342 0x68c00b89930a6e 0x694110856f041e) (w 0x17bc6d24017840a 0x12c410483750342 0x83c00b84f31caa 0x5e10282210ade))) (q (q (w 0x694048c2bf0345 0x2282068c0a3015b 0x154c272873f130e 0xe440068d730ffa) (w 0x395425880cb1882 0x9b410280d109e6 0xc7c05181a505d6 0x15bc32980170c1a)) (q (w 0x22a200bc0a30012 0x34629b8d3f1b6a 0x1ffc5348799146d 0x3d61e480c701a2) (w 0x83c07a89930341 0x3d61e482050442 0x1bec05f412b8ca6 0x35cc147884d057e))))))) (q (q (q (q (q (q (w 0x4940f681a90356 0x1cfc0e38317059e 0x216c3ff87fd0e66 0x183413682eb063e) (w 0xf2406385370256 0x69410280170cc6 0x126400482d90ade 0x312004c6530146)) (q (w 0x12c41c5805b185e 0x153408588a2802f 0xec117822b08c6 0x13dc06180c50bbe) (w 0x12d4711868b002e 0x13bc25883870716 0xee51c87d4802f 0x236202dc0a30d41))) (q (q (w 0x1e7c16080bf958a 0xea062c1050ffe 0x3144d081610a6e 0x12c41ba80a300b6) (w 0x143406284428077 0x194c051801706ea 0x16e00484ef0962 0x804116825b0351)) (q (w 0x268442089870ad6 0x32c061816500b6 0xe1c25a850d0076 0x2400b84ef0962) (w 0x1ba201dc0a30ca6 0x30c02081650366 0x5c01d80ad0196 0x28c25a84b1070e)))) (q (q (q (w 0x5e329800909de 0x5c06380fd0ca5 0xe542318b148077 0xb042be8fc1017e) (w 0x2c4428e899f0082 0x3a6c5b787ff0f3e 0x14dc277822707c2 0x50c55c851c80b7)) (q (w 0x36d43ff879f044e 0xf24329853700b6 0x143470980a3018e 0x5c00480a30076) (w 0x147455c86e880b7 0x1f543ff879f0082 0xec2868537044e 0x243298e1300b6))) (q (q (w 0x28c00b80c70792 0x71c4c681a880b7 0x139445489c703da 0x1ecc3ff879f0566) (w 0x2cc402640bf8ffa 0x15541ca81bb0ba2 0x89c0d081830686 0x3443ff879f017e)) (q (w 0x2fe05182210ca6 0x183413682270cfd 0x81429b803b017e 0x16c2b78221034a) (w 0x198c00486530146 0x5c06383c908e2 0x5e16284d08013 0xee05180ad0146))))) (q (q (q (q (w 0xea02dc0170159 0x26329800917d2 0x1834272826d0cd9 0x2b62b781a5040a) (w 0x234c46685370389 0x355c05180bf8582 0x1434004803b05aa 0xec16a80ad0146)) (q (w 0x28c0048d811aae 0xec22280088077 0x34b445b85bc8013 0x2c69983691312) (w 0x2605186530012 0x2e09d81390c21 0xccc07b8e6309b1 0x199409a85650662))) (q (q (w 0xee4754870c8077 0xea051c4cf09a6 0x2be201dc6650ace 0x151a056c4f905ce) (w 0x48c18e40c58726 0x32e13783dc818f 0x3462f28395154d 0x15ca085c48d0ccd)) (q (w 0x1f74517812b80de 0x146209ac669060a 0x263a09ac1350aae 0x123209dc12901a6) (w 0xa4c3328143836a 0x4ec14a416188fa 0x4ee27083050d16 0x199403b84970149)))) (q (q (q (w 0x4ec23e8161052a 0x2434584e1026a 0x1f0c4324077860a 0x281c2a081530da6) (w 0x31b41b787a3145e 0x317445481ad08e6 0x81411081d7011e 0xacc107856f09ca)) (q (w 0x43c0b78056814b 0x15e57b8c570bd2 0x1f7451782c11a55 0x4aa09ac0a50cd2) (w 0x4d4182807716de 0x29433487dd145e 0x21b41c840778012 0xc1403b8487156e))) (q (q (w 0x4ae04488b8814b 0xaec4738135858a 0x17ea0a9c0090277 0x22463a416197ca) (w 0x2c0c15d88e502e7 0x2ffa0a9c07702a6 0x2bc68581838356 0x28bc05284751aee)) (q (w 0x249448a86690fba 0x54c687800902a6 0x27f42748d62814b 0x1e6c3d889c703da) (w 0x240eb848f158a 0xacc110856f1152 0x121c1c84153814a 0x1c6c1378056835b)))))) (q (q (q (q (q (w 0x1f0c3cd87b113fa 0x6b423a8ac5145e 0x2c1c1f98153034a 0x28bc3d887c3021a) (w 0x123c2728ac50f36 0x88415980770592 0x15bc454800903ae 0x28bc6524077814a)) (q (w 0x88433485570fba 0x31747ed40a58012 0x1f745178b990bd2 0x28bc6d887db13fa) (w 0x2b120a9c6690fba 0x75c247831f1c1e 0x2940a9856f0c1a 0x6b2052c0770012))) (q (q (w 0x30ec3af415387e6 0x2ffc5588c7d0cba 0x2a3403486eb0e5e 0x289c4dd8473139a) (w 0xfbc28141b386fe 0x20bc0d985191266 0x27f43ee873f145e 0x3f1415986690fb6)) (q (w 0x3cdc33487db13fa 0x24544a98903124a 0x1dc05282b312b2 0x21430340778012) (w 0x2964e48644810b 0xb0446184c911b5 0x170a0e2c077058a 0x174c20481710aa6)))) (q (q (q (w 0x22426b8eb50922 0xb1416088c311b6 0x27f45a285e50b16 0x19a43ee87db06fe) (w 0x245c004892700ee 0x7160e284af120a 0x18408581331665 0x294204840f1c46)) (q (w 0x8063af83d8814b 0x2ed2104c9670149 0x158c3f08c73039e 0x8964c3867c8447) (w 0xb0445c84d711a1 0x88c112805d058a 0x19a43ed89fd001a 0x248c2b185e5123e))) (q (q (w 0xaec47381350bde 0x4d63af8ab080bb 0xc1414a80af1aed 0xaec27c814b0447) (w 0x8ae2b182088297 0x52c4878913001a 0x1f6c4fe85ef0bca 0x8ac498414b8cd2)) (q (w 0x2392115c881139a 0x204c0d9422d8576 0x8b415d88e911c6 0x27f43ee873f145e) (w 0x16ac0a586690fb6 0x132428e414b8012 0x8b61048563117e 0x34487822311a5))))) (q (q (q (q (w 0xb14160822d08ea 0x88e33487db13fa 0x2e4c51b817d04a5 0xea212ac913045b) (w 0x1d7c0598533001a 0x2ac4686888d0ab2 0xf3c1e584591a9a 0xb1400e825506fe)) (q (w 0x1d8c36e87550446 0x179433b83d90dce 0x28bc2fb85f50bde 0x1f8c3ae87dd1406) (w 0x52c33487db13fa 0x1f6c4fe822a8447 0x94c5c9422b8cd2 0x58c11589cd1262))) (q (q (w 0x27f42f785e50446 0x1740a586690fb6 0x52e03b81c50012 0x11d41e58c2d056d) (w 0x1f8c43f8a030eba 0x23942d186690fba 0xb1416082bb003a 0xf6437e84bd0bde)) (q (w 0x17dc37387550dba 0x1e44320401d8bea 0x11d45fa422388b6 0x1e4433a834e8457) (w 0x7c51786d50106 0x35dc3ee87e51ee6 0x11d4334837f06f6 0xb14160887f02e6)))) (q (q (q (w 0x1b8c38984bd003a 0x13e200ec5f70bea 0x6b420480fb09da 0x7e3ed89fd1102) (w 0x7c40582c504d1 0x27f400e8881090e 0x52c2f786690fb6 0x71403b800900ba)) (q (w 0x10242da8ea4803b 0x187c007813906da 0x7e2b182090c42 0x16200ec01d1475) (w 0x248c2b182090d8a 0x17648f88fb11ce 0x20e6bb847f0269 0x46409783510a29))) (q (q (w 0x16ac4c3899b05c6 0x145404a8d76825f 0xdec09785c307e6 0x2fea097c4750bba) (w 0x366115830101b2 0x16ac104812f121e 0x2ac4489412f8632 0x20a09ac5530ac6)) (q (w 0x23f440b88f91d66 0x1d3c02e8135025e 0x17d434783d90e16 0x28bc18c85e50bde) (w 0x1df43ee874b1406 0x248a02ec6690fb6 0x3f6c5a18d3f003e 0x20e004890d123e)))))))) (q (q (q (q (q (q (q (w 0x4be66f8f7310c9 0x3dcc29d87910c75 0x11d44f1822b0d22 0x52e1bf80a5026b) (w 0x4ba0b9c455001d 0x24c2097c37f08e6 0x7c09785430be2 0x27f41bf81350d22)) (q (w 0x280c3f187c71362 0x17ea104c7db0fba 0xa24129c30507a2 0x23e2104c0090412) (w 0x20c10488fd025e 0x1f1c4d889fd00ba 0x1f743f187db1406 0xc9418c80090cd2))) (q (q (w 0x1761908323063e 0x17742b184810cc9 0x2ac2041c8fb1246 0x35dc04a851517ee) (w 0x29423a822b025f 0xc7c18c85ab1772 0x28bc3a7870b064a 0x19a43ee874b1406)) (q (w 0x8244d089128413 0x20c34785dd0902 0x17942f785f507b2 0xc64192831f00ba) (w 0x2403b81c5003a 0x95624389a08413 0x95423a837b025d 0x19a43ee8a2f0e96)))) (q (q (q (w 0x20c10488f91202 0x1a3c1ec870b0e9e 0x242f285ef0bea 0xc7c19283190b56) (w 0x1dc0e2801d00ba 0x4be30f85828107 0x82600482531ff5 0x3ecc2a18555147d)) (q (w 0xdfc09a801f0d22 0xc84191832511ca 0x280c0a5425b897a 0x27f43f187c70fba) (w 0x52e5dc86690fb6 0x17c409a85430d21 0x4cc030426986fe 0x121c0d6851b0812))) (q (q (w 0x4bc13483d4855f 0x1f7450184bd0296 0x27f43f189b10f8e 0x2412986690fb6) (w 0x27f412d82530512 0x1f6c50187c71362 0x2433487dd0fc6 0xc94191805d0412)) (q (w 0x954480412f8632 0x26c44fe8269026a 0x1f8c3ed8a030f8e 0x23e4334837f0fba) (w 0x12f4041812f11f6 0x71403b800900ba 0x74191831f064a 0x1bf44418f78803b))))) (q (q (q (q (w 0x1eec3dc8adf0a72 0xa5202ec60910e6 0xbfc057850d060a 0x19a43ee8a03172a) (w 0xc1411e40838012 0x20c1b8850d025f 0x22446440839d9e 0x2e540418076826b)) (q (w 0x1232041c009003a 0xb0447089a112de 0x171434082948297 0x26842828497041a) (w 0x8d416088e11bca 0x8cc0a5822b00ba 0x28bc41f85ab0bca 0x1f6c3be87e30eba))) (q (q (w 0x3dcc49d85630af6 0x280c5ca82ff015e 0x24b43b086690fba 0x98c010405d923a) (w 0x1f1c517863b17fe 0x280c1158f730fc6 0x242c3b0879d0fba 0xb0449686690fb6)) (q (w 0xbfc057805d0296 0x247433487dd1406 0x1760048b9512be 0x3dfc4d0896f0901) (w 0x95423a8d77015e 0x24b448e807700ba 0x17600e80830012 0x20e0d684092009)))) (q (q (q (w 0x245ca805d06e1 0x60c14c401d803a 0x1ddc25280af00bb 0x7c00687ff0f3e) (w 0x220a0a5c473060a 0x8ac23f81838d76 0x1ddc53484bf094a 0x1ffc08483970f3e)) (q (w 0x7c006853707b6 0x11cc16c814b034a 0xa4c0a189a08213 0x1cfc08c82d28287) (w 0x17945a287fd06da 0x102434d822503da 0x1a04654830d0616 0x158c6f2814305d2))) (q (q (w 0x123c10281090c1a 0x50e004820f03ae 0x28dc5c981db0345 0x50c0d282bf071e) (w 0x75c24782050212 0x2403b820f0ade 0x1a0402e4143803a 0x35cc072802880bb)) (q (w 0x183416c803104a2 0x28dc00687fd0e7e 0x379402e868b05d2 0x1e7c1ed839701ae) (w 0x129404980af0456 0x11cc00687ff0eee 0x183410281d701ce 0x69425f81828053)))))) (q (q (q (q (q (w 0x129411580930052 0x4841cb879f0eee 0x39c29b83db0ffe 0x183459e8143001a) (w 0x15bc16c80770212 0x814239848f0442 0x2400e81d7041e 0xa462281a08053)) (q (w 0x83c10282210ade 0xa6004801d03ae 0x280c3a6820713b5 0x15545a187a9145e) (w 0x6945c981a10bde 0x104418f860d04a6 0x81423980290632 0x8842b7820f00ee))) (q (q (w 0x7400481d7091e 0x120410587428053 0xc140978665029a 0xeec081405d8ac6) (w 0x24e5c984530c3e 0xa400e805d09f2 0x4c44c3405d80ee 0x20c754851b081e)) (q (w 0x152057c487035a 0x158c3328481036a 0x15603b80290ba6 0x199431281890999) (w 0x17142278c0d0b26 0x540bf40e78ac6 0x4dc0c480f10902 0x9ac0738621001e)))) (q (q (q (w 0xc3418580fb09ce 0x2bc1a0868b200a 0xc34094896e802b 0x12040ea8ac70d16) (w 0x1dc02a80151342 0x5602e80290012 0x13e402ac0890121 0x7400a805d834a)) (q (w 0x298c5b040158052 0x17bc00481d7091e 0x540d082210ade 0x9c42784015803a) (w 0x269c1ce839904de 0x6842f7855516b2 0xabc12981a50126 0xc7c191860d1772))) (q (q (w 0x5418c8411064a 0x83c03b848f0052 0x740eb82210ade 0xe1408b40158012) (w 0x8bc060862d075a 0x1041498db90072 0x38f400ec59f052a 0xa6182859f0c52)) (q (w 0x5203bc76b0445 0x2a6426340298052 0x66c12880dd1a22 0x744e386290346) (w 0x29a437c87b30b3e 0x315c50287ff0ffa 0xb642bd8305078a 0x8140eb84730566))))) (q (q (q (q (w 0xc645c98410803b 0x88445484e5003a 0x5400480290ade 0xa651c8d3e803b) (w 0x28ca00ec01d156d 0x24e4a5806f80de 0x1e7c4c640af860a 0x3c9c06ec2930ffe)) (q (w 0x8e2073cb6f060a 0x34bc66c841f04c2 0x1f1c4fe86390c76 0x1f743f187db1406) (w 0x39e74d80e70cd2 0x1f8c3e3834b0c75 0x39e74d80e70cd2 0x2bc073806f1261))) (q (q (w 0x540048305078a 0x1be182871f003a 0x1932014c0291269 0xc1414940af860a) (w 0x27f469f864481cf 0x6ac0da89d90f36 0x2adc057812d01ce 0x15bc45482050342)) (q (w 0x305200ec01d00de 0x65402b406f8582 0x98c6878aef1a7a 0x1ecc3e389fd0c76) (w 0x19a43ee87e30fb6 0x14c40378ffb08e6 0x99202bc50d1c2a 0x1d5406580d7074e)))) (q (q (q (w 0x211c18c86e713d2 0x15ec1e28c571376 0x18ec396821280df 0x1ecc3e380cb138e) (w 0x1ff440086f9097e 0x1af41bc806f0ffe 0x89c0d186570172 0x88416c814f04a2)) (q (w 0x69410281d708e6 0xacc2b788a909ca 0x32a037c2c900ae 0x28bc3a68ac506f2) (w 0x65c25f87b4815f 0x2bc3d4824912f2 0x26ec03486e70e4a 0x68410b82d91a5e))) (q (q (w 0x11cc11088a9029e 0x1dbc37940b98566 0x1e7c05787c7159e 0x2e43ff87fd1002) (w 0x6840d2821708e6 0x8840eb88a9040a 0x15c16c82b30ade 0xb241e2806f16de)) (q (w 0x7600e8009002a 0x254c2ab8d7d0441 0x12044bf406f81ce 0x10b42cf8bc4815f) (w 0x2e34117806108d2 0x2e61828293156e 0x1e7c4ec81ab12d1 0x7b47d9862b0f6a))))))) (q (q (q (q (q (q (w 0x2418c8d6302c2 0x37462b40e7860a 0x1dba073c30501ce 0xe041a9845b0eaa) (w 0x15c431c8a4b0916 0x1f8c51787c71362 0x24944a486690fba 0x12f41e2800901ce)) (q (w 0x58420840e796de 0x31a2078c0090632 0x9242d78b070e56 0x2c443d987c70ea6) (w 0x1ffc3fe8801074a 0x3c462b8e1d0b9a 0x39c15981a1042e 0x1bc25e82c9078a))) (q (q (w 0x7405c8e9b16de 0xb0428f406f802a 0x1bc02ec05d0173 0x22447b401d803a) (w 0x1be16282bb1192 0x143400e87350add 0x180444b401d803a 0x27f42b88b4506f2)) (q (w 0x14fc13c827b145e 0x336c3ee87db0a82 0x39e2ab8669150a 0x24d475a8905095e) (w 0x244198953124e 0x89c45a40f1803a 0xb1451c8973168a 0x89c28141038bd2)))) (q (q (q (w 0x5407881030a32 0xde444b40f1803a 0x28dc54c8b648207 0x1be4018827904f6) (w 0x2d1450287ff14d2 0x8143068473063e 0x8840eb88a909ca 0x15ec07882d90566)) (q (w 0x7400a83c50012 0x4264ff866881e3 0x5247c54117920a 0x45c51c8fc50696) (w 0x9ec28041219d36 0xcac124827304f2 0x1ffc4008b110846 0x183418f8b450b9a))) (q (q (w 0xacc11081d70342 0x2dbc74d812105b2 0x3c600e800901e2 0x4863e082630361) (w 0x48422d85eb01d1 0xde41be87150ed6 0x28bc3d98851159e 0x34f43ee87db04f2)) (q (w 0x242c2ab866915de 0x2564496895f0ec2 0x9fc078856f107e 0x7400a83c50012) (w 0xc7c23980e681d3 0x15c46888d3101e 0x1cea02bcd0f0582 0x6943068b4508e6))))) (q (q (q (q (w 0x75c45484e5040a 0x1d8435b405780ae 0x3a402b856f12b2 0x230a02bc01d0012) (w 0xaec47882c50112 0xc645f287bc81cf 0x17a45a2897318ae 0x10cc0c980a681d3)) (q (w 0x29e4e38639160e 0x1f1c5678ae9021a 0x1ff4400879f0f66 0x9fc2f480e90ffe) (w 0x27f426f8fc481d3 0x3a479b86690fb6 0x2e41e2813b01ce 0x29c2b9406f80de))) (q (q (w 0x1e7c3d987c7159e 0x28143ff87fd1002 0x25fa053c31f168a 0x9fc05340e9890e) (w 0x75c11082b3078a 0x15bc30684e51152 0x5400e805700de 0xaf40a940a78012)) (q (w 0x29c0d2831f140a 0x88445484e50c1a 0x15c03782b30ade 0x7600a8009003a) (w 0x7c04283230921 0x273404985ab0af6 0x1df452689fd060a 0x15e49a86690fb6)))) (q (q (q (w 0x1be55b85d50149 0x2475a80570039 0x16dc09982e480af 0xc1455b806f1082) (w 0x7402b802900df 0x10a447340298a62 0x248c16282bb1172 0x17ea02bc0150012)) (q (w 0xa5406484ab0632 0x261c51c8305058a 0x740378ab70012 0x2960048ffa8127) (w 0x280c3a5877d01b1 0x14dc3ee87db0642 0x29e4408669001a 0x22041ec874f1c2a))) (q (q (w 0xb242d583c5003e 0x14742fb85f50bde 0x19a43ed89fd0bde 0x7400a8093014a) (w 0x155406e40938052 0xc1403780571a7e 0x2448f8093003a 0x94a02bc0091ff6)) (q (w 0x28e4052c6930632 0x326049801d0012 0x1bca06cc1990381 0x1b943b58865009e) (w 0x34bc501844d1376 0x102421740dd93fa 0xf1406e40f188d2 0x1f6c3e38e15002a)))))) (q (q (q (q (q (w 0xa433487dd0fc6 0xa606480570126 0x158c00683370821 0x25425340578342) (w 0x1dc1c08523186a 0x17d41ec86e50e16 0xae412840778bee 0x20941e881a28127)) (q (w 0xc14420814500ee 0x11cc16c82c9078a 0x1ddc29b800903ae 0x1ff43a587ff14d2) (w 0x7c02b88010f8e 0x179411085ef0342 0x5400e8029040a 0x1de19b838e80af))) (q (q (w 0x6842b18057034a 0x7400a85e50bde 0x161202bc0290442 0x541e8859f0f8a) (w 0x26402c4095860a 0x27ac0cc829f0066 0x2540d08a450abe 0x14dc3ff8a691622)) (q (w 0x7413f806f014a 0x11cc11082d90592 0x2401481d7040a 0xde42b8403380ae) (w 0x11cc517874d0196 0x1664dd86e70aaa 0x1284322898706ad 0x3c231840d0316)))) (q (q (q (w 0x162037c4fd046a 0xc4c32240599a5e 0x6ec4bc804d031e 0x1ea45248a45072a) (w 0xad4697800900b2 0x13f4020811500de 0x5400e8d3f071e 0x39f4398878680b3)) (q (w 0xe8c229800f0f5e 0x164218853f2016 0x68c27e8041022a 0x6842aa82bf071e) (w 0x7400a8d3f003e 0x75c239822105b2 0x68a00fc1a50012 0x16615f838f044e))) (q (q (w 0xa401981a5002a 0x68c7f9804c80df 0xad412881a5057e 0x292452283950376) (w 0x2c4403781a10aaa 0x69400f87ff0f3e 0x88410280570066 0x23c200fc0150052)) (q (w 0x158c2f282bb066e 0x22e411388e68053 0xce00482c50576 0x1362b8855b0241) (w 0x261c112805f2009 0x10dc026857880af 0x1b943b582230702 0x5c11384f8809b))))) (q (q (q (q (w 0xc04026814500ae 0x1f1c3be82c50576 0x1f743f187db145e 0x17941e280330cd2) (w 0x17d429085630af6 0xa41ec87170bee 0x27340048015003a 0x1d3c05340298582)) (q (w 0x12bc47d85f507b2 0x14dc006885b13ce 0x541e280090052 0x27342bd801d0b56) (w 0xcdc47440299472 0x542b180290576 0xa62f2801f003a 0x9ec35f83790691))) (q (q (w 0x18142aa86eb0e9a 0x11cc482894b0f3a 0x261c1ba80f08067 0x22fc0a28f7309ae) (w 0xb0428e82c5009a 0x17bc2fb83d90e2e 0x1f5429b853f0066 0x11cc29083c5139a)) (q (w 0x1f1c3ee8a2f0fb6 0x2461286690fc6 0x38cc33487db13fa 0x7c00e80150052) (w 0x116c1a5863e8053 0x280c3e38865009e 0x19a43b587dd0fc6 0x241429f83230dca)))) (q (q (q (w 0x2d144e686910d26 0xce51c83c51fb6 0xaec45d842911d1 0x1d32019c033058a) (w 0x1c944d8857f01b2 0x1a43ee87e30aaa 0x11cc33489010642 0x273434989bb108e)) (q (w 0x2451c8fdb168a 0x13408488fc809b 0xa40048033022e 0x3ea014c01f002a) (w 0x15c19b80338f4a 0x540068077034a 0x158c2f2860d063e 0x7411085ef0342))) (q (q (w 0x7a40dd82a4809b 0x156c2ac807d01c6 0x1be4020859f1be6 0xc412880fb0066) (w 0x240eb84730c1a 0x158c03b81a50e6e 0x158c02687ff066e 0x17bc2fa85f70342)) (q (w 0x7c00e80150bca 0x13601482050442 0x7a40f581b71819 0x274c032404f80fa) (w 0x17142e4831307da 0x261c0d0859f009e 0x13f402085530aaa 0x13e407d86f90066))))))))) (q (q (q (q (q (q (q (q (w 0x3ac2027c0090062 0x276202bc5630b3e 0x9ec35d87150362 0x12c3a68bd304f2) (w 0x6842aa8a450abe 0x1e7c3fe82d900ae 0x20043e387ff1622 0x1ffc0278221168a)) (q (w 0x1834239804d168a 0x7c01481d7040a 0x7e00e80150012 0xfa420384030785) (w 0x15540b88375085e 0x135c4a884690ba6 0x23dc27e82270082 0x143416282bb1192))) (q (q (w 0x24b43b086690fba 0x54004801f0ade 0xa6073801f803a 0x12e1d98aeb015d) (w 0x3c07680f3075d 0x1360b083330662 0x12e02582871131 0x6b4269840f1e8d)) (q (w 0x121c267404f890e 0x9e42a2897880bf 0x14ec21d850e80cb 0x14f40918c8280df) (w 0x9ec0c2806f00ca 0x1f1c032ca4b148a 0x1e7c58886f90e96 0x1be3ff87fd1002)))) (q (q (q (w 0x11d455b897311c6 0x23b404185ef0aaa 0x204c01982db130e 0x23dc27c80fb11ce) (w 0x7c01480150012 0x22fa03bc2bb003a 0x22400b40958112 0x29604488b48133)) (q (w 0x1d2c3e38a5700c9 0x20043cf8b110df2 0x2945a287ff0ffa 0x2542aa85ef009a) (w 0x4d409584750096 0xaec03b8099009e 0x138c00e8009058a 0xa60148015003e))) (q (q (w 0x11d40188ad712e5 0x20c55b85ef0aaa 0xcc16d89870342 0x7400a84f901f6) (w 0x75c110856f003e 0x2d12019c0290012 0x13423a860d00de 0x155402a81a5009e)) (q (w 0xa7402581a10bde 0x15bc11081d70066 0x7c271802905b2 0x5600a8009003a) (w 0x5200ec41f0091 0x355c00a401f9fda 0xce00f84f88053 0x1a0a024c1390a35))))) (q (q (q (q (w 0x12e35a868705fa 0x2492026cfe70a35 0x2dfc344404f8aae 0x28dc077848280ab) (w 0x15941664065802e 0x191c328883d0b22 0x1ad4341804b08da 0x8c2025c1cf0b32)) (q (w 0x1ad4025806f890e 0x1dc6ab80be80ef 0x1de00a8033003e 0x1dc00f83ef002d) (w 0x119c20940778066 0x17640ad815f06da 0x12345698c7f0032 0x1ad47f680550462))) (q (q (w 0x2ea02ac029002a 0x9f2041c4750a4e 0x256041822b1962 0x21244be4099879a) (w 0x3f6444080950132 0x1f745018a2f0bf2 0x25633487db13fa 0x25446c826d1205)) (q (w 0x1f745178a570a3a 0x11d45b7866919b6 0x1dc004801f1ff6 0x143200fc02900aa) (w 0x7e00f80151fda 0x7a015c16d0055 0xca00fc0151b02 0x1ad403780150096)))) (q (q (q (w 0x193c00a404b802a 0x3446d94055803e 0x15bc18f85571612 0xcc102853704da) (w 0x75c23a856f002a 0x242037c01f0012 0x12c02a806f07de 0xa430682b30066)) (q (w 0xfcc1b6404b803e 0x1ed458785ad0232 0x157418f84230e82 0x24202ac26d0342) (w 0x154243806f9016 0xacc0088fed034a 0x1ff43d981b880ab 0x1a64293827904f6))) (q (q (w 0xc7c16c80871b66 0x1de23a82b30aba 0x9ec29381d90f35 0x2dac1bf87a10ae2) (w 0x83c043c4750aba 0x1dc29b82051fc6 0x12c0d0801100aa 0xcc35a80290c1a)) (q (w 0x5400481d705b2 0x360400f856f0566 0x21c40864015802a 0x7e3d98a2f158a) (w 0x2ce2014c4110d25 0x1aa43c640338012 0x1dac22d81208097 0x2bbc32d871500ab)))))) (q (q (q (q (q (w 0x2b141bc879d0aae 0x1f6c2f58a2f18ba 0x204c33485810fba 0x162c28c82bb0aae) (w 0x27413f85270a46 0xcc23a8fed0096 0xa5a03bc015007e 0x19a40d587dd0a6a)) (q (w 0x11d403b851915de 0xce00a803f0066 0xbb43728d130d75 0x6c401088550e2a) (w 0x10741fc83f703ea 0x270c2d78b070ada 0x1cfc3d987c7158a 0x19a43ee87e3145e))) (q (q (w 0x249c5ea8aef18ce 0x179401f881f124a 0x128c3e78aec80ef 0x254c2ab81df0a4e) (w 0xfc50189e308ea 0x9ec1bc89d0812b 0x2bbc69e8ac50362 0x2dbc0e889148133)) (q (w 0x26ba052c57317fe 0x6ac01082970a4e 0x9fc1318099014a 0xfc4f1822b08ea) (w 0x1f1c3ce80950c76 0x1f8c3ed8a2f1406 0x1dc23a86690fba 0x1de2f2827f007e)))) (q (q (q (w 0x335c72086270675 0xcc03b8cd6812b 0x3fb4004804b013a 0x13f46594033802a) (w 0xca03bc54b0aa2 0xce00a86a91bca 0x167c0208a1f1af5 0x12c2a7833e8133)) (q (w 0x543548e410966 0x2963548de4813b 0x5402580991c81 0x7c40d8409989fa) (w 0x2d843158573011a 0x27940df85e7037a 0xb6413f80990342 0x1be43da87a90efe))) (q (q (w 0x18343a682b90346 0x1e6c62e820f04a2 0x11d40258031161a 0x3fb411084e5007e) (w 0x75c00a80a50566 0xcc10280330012 0x18bc23180768133 0xb4404a8cd7150e)) (q (w 0x540528fed0d52 0x335c2f28087041e 0x6841b4860d007e 0xb640eb80a50566) (w 0x26404a80330012 0x1ec401a4077802a 0x3174503879b016e 0x2264273820f0346))))) (q (q (q (q (w 0x367404e8d8702c6 0x11d416c89ad067e 0x390401f800903ae 0x1dc34e85e50966) (w 0x12c30684e50566 0x540528fed0d52 0x6342a840338066 0x39fc338833d0896)) (q (w 0x1a7405282d10066 0x543548fed1c82 0xb04070403380ee 0x1de00a80330097) (w 0xd2043c03309f1 0x1ed43b980c70106 0xb642118b0d0e82 0x152a01ac26d08ea))) (q (q (w 0x68c22585b30cde 0xcc0708e7f0ce2 0x240eb84750d52 0xd400a8cd7007e) (w 0x18342f282b309ca 0x21c1b48cd7116e 0xfc004807703ae 0x2600a803301c2)) (q (w 0x561c085170455 0x2ef2019c2a90b5d 0x11cc469403588ea 0x1d7c2b8407791a2) (w 0x1b9c4b581c28107 0x2562cf8a78810f 0x128428d8139001d 0x75c0478f548133)))) (q (q (q (w 0x2961428a06813b 0x233a053cc191561 0x237c053865901d2 0x103c08540a78012) (w 0x331c01240af8722 0x27f43be844d100e 0x203c3ee87db142e 0x1dc00488df11b2)) (q (w 0x28bc50b80a711a6 0xb0447086690fba 0x29e33a867a804b 0x9405bc61709f1) (w 0x1664342813e804b 0x947fd40bb8c16 0x29404e40258096 0x139427c8429041e))) (q (q (w 0x81423981a500b6 0x9605b802503ae 0x16c01283ef09f1 0x21dc0fe8a32804b) (w 0x27f43be8fef100e 0x1f6c5018a171362 0x19a460d87dd0fc6 0x237c40788d300ee)) (q (w 0x9446b80b90012 0x153202dc2c111c2 0x121c271846d009a 0x4cc5dd800a809b) (w 0x29600484fe8017 0x16e7fd804b00b5 0x1504542816b1711 0x1aac12187ca816f))))))) (q (q (q (q (q (q (w 0x1fd205ccae110be 0x1e0203fc07f0a5e 0x1fc10d40bf8a5a 0x1fe004865f050a) (w 0x86c03f8add06b5 0x24140827103ae 0xfac33d407f8342 0x86c2aa8b0d0fd6)) (q (w 0x2f9c04840c78012 0x11c4239820509c6 0x69427c807f018e 0x9402d81a103ae) (w 0x31e136863680ff 0x197c14182851411 0x812064c55503ae 0x2e94238847300de))) (q (q (w 0x83c04780c909f2 0x15540eb81a500fe 0x9602d80250342 0x2410d8add0aed) (w 0x28bc50b80a680b7 0x1dd43ee8f730a5a 0x233c334807706fe 0x13e400b842907de)) (q (w 0x1be160800911be 0x1de00482c11b85 0x3fec012806f0096 0xf6451886388097) (w 0x31c586406f8dd6 0x2d7c102407f89ca 0x149419b8127041e 0x29e004821b007e)))) (q (q (q (w 0x1ddc1468cc50ae1 0x23c3f884930f3e 0x6941f580591302 0x12c10d802503ae) (w 0x34140eb40c98012 0xa8c004821b007e 0x1fc43cf877713b2 0x15540d28aa50cf2)) (q (w 0x75c01f85250342 0x32419c80090436 0x9600480250096 0x201c67982470109) (w 0x27f423d800d1a7e 0x8743ac404b8efa 0x2160aa85730842 0x27f402588491a7d))) (q (q (w 0x30e06184ba8097 0x11ec02584c10019 0x172a025c77d13fa 0x31cc32140c9881e) (w 0x20f455386850aca 0x158c01340cb8b32 0x10640b785b0804f 0x2bdc62b823f087a)) (q (w 0x255c75e819f021a 0x2ed2068c0090c6a 0xffc1af40d998e6 0x1bac5d987690d7e) (w 0x9ec40387cb0d96 0x8742b940dd8cbe 0xf241c840e78cf6 0x1ff46348ed481d3))))) (q (q (q (q (w 0x2422078cb9f0d9e 0x242ed40f38012 0x43600485e28213 0xc5208ac0090bc1) (w 0x2449c41178012 0x486004891a8233 0x253a093c00912c9 0x244ae41298012)) (q (w 0x4be004892a825b 0x237a099c009118d 0x2410d41358012 0x4e600488f4826f) (w 0xb7a09dc00912ad 0x2441d413f8012 0x51600487e68287 0xc0a0a4c0091db1))) (q (q (w 0x247a1414b8012 0x53e0048338829b 0x111a0a9c0090b41 0x24755415b8012) (w 0x58600485a882bf 0x74a0b1c0090b35 0x24794416b8012 0x5c6004870682df)) (q (w 0x1ca20bfc0090929 0x2424d41838012 0x65e0048632830b 0x3ed20ccc0090959) (w 0x247e1419b8012 0x51e0048146833f 0x13ea0dcc0090781 0x5a428740098012)))) (q (q (q (w 0x2c25081728387 0x117a0b9c3c90092 0x11b42d281670316 0x62e1998ac282cf) (w 0x71600783b70495 0x9f20e9c6af0de9 0xc4407b41d59afe 0x1b420784d901f2)) (q (w 0x76624384a10722 0x2d20abc46d02ad 0x1154007818901de 0x1ecc17885ac816b) (w 0xccc11484808313 0x1a420edcd4b01f2 0xccc69141df8e42 0x7ae17a881c83d3))) (q (q (w 0x59a04dc0b70135 0x27f410f416789e6 0x1f6c29f875d1362 0xe7c05b809b0fc6) (w 0x940b388cf0cd2 0x235c27c829d0c6a 0xb04470805d11a6 0x30a04dc0170202)) (q (w 0x69c620840f031e 0x1ea42a0853f01d2 0x9b43e680471ae6 0x11e2aa84f3063e) (w 0xc9425f8979148d 0x11dc3f887a90646 0x14dc3d689810516 0x11c306817308f6)))))) (q (q (q (q (q (w 0x4dc1f5856f053a 0x59c107839f0aaa 0x81427c81a5004a 0x11e04d81a100ba) (w 0xacc36081870f51 0x12640b3820f008e 0xb6409b84f9004a 0x69402e82050ade)) (q (w 0x26c0d280910136 0xb2c3f58980808f 0x68c73f820508f6 0xacc30682bf0aba) (w 0x1abc05282c10a3a 0xfc1b9825d00f6 0x194023c4f9008e 0x36fc306405d89f2))) (q (q (w 0x68c2b78e790666 0x1794309861505ce 0x1740d280eb057e 0x13e4023857b014a) (w 0x1762a08bec808f 0x262032c4871015 0x1d6c2bc40919c5e 0x68a04dc1af051e)) (q (w 0x3342052c20515be 0x1da061c4db1a96 0x1de023814f008e 0x3ae03b82c10001) (w 0x415f8be90345 0x59e01280eb00ee 0x1834000826d0035 0x1dc01f820508f6)))) (q (q (q (w 0x3ac09b81a102ce 0x1ec3ca814a82e7 0x68400082b3018e 0x3ac0b3820508f6) (w 0x188a063c077007e 0xcd415686a301de 0xafc0d1817301df 0x1dc00080eb018e)) (q (w 0x6fc0de81f68003 0x13e203bc5e70c56 0x24446c40018002 0x1da452e801f119a) (w 0x14dc36580250792 0x337c01189bb139a 0x1f743ed8a1713fa 0x5c1f788d30cd2))) (q (q (w 0x38446d88e109f2 0x402382c1026a 0x7e2468098802f 0x179445480d901d1) (w 0xc7c5a28025001a 0xb9c02380590ade 0x68c1f782050af6 0x1ff427c8001057e)) (q (w 0x5c0d281370f9a 0x7b442a8c52801b 0x31cc0a285cb082e 0x154c2ac861d1a6a) (w 0xb6437c84bf00fe 0x81423d857b05ce 0x13cc04d87eb0e7a 0x1fc4399879f07d6))))) (q (q (q (q (w 0x4dc012826d1302 0x13e415f81a307de 0x69402c800d007e 0x18340238001002e) (w 0x1284454400d802e 0x1fac29b89fd0d26 0x9407a898108ee 0x2e4c2b7831908a6)) (q (w 0xfbc102800d015a 0x13e402c82bf0346 0x5c09b81a507d6 0x602380010af6) (w 0x6d40f3400d84fe 0x13200bc001036e 0x22b433d402380ca 0x42778574804b))) (q (q (w 0x2e408180dc808f 0x9ec40388850652 0x1e742aa89b12016 0x10244eb8dea809b) (w 0x41e480e9081e 0x1fe53b881e80b3 0x22e2048cd0311f5 0xd941c6409b90ce)) (q (w 0x32bc7c984bb0292 0x2b600084f3019a 0x2e600081cf0555 0x31e30a8e4d001d) (w 0xeb406380c10221 0x1045278db90762 0x4236859709fa 0x3662928b00818f)))) (q (q (q (w 0x161c1f8842d0229 0x423684fd0082 0x12340da8d4481bb 0x1cc14840e18002) (w 0x3b0c539817d06aa 0x28dc0e780570f8a 0x167c0ac8b93052e 0x166401340738002)) (q (w 0xdfc33a40278c16 0x23e454088fa81d3 0x3d61b3800081d7 0x93a081ca5d01d5) (w 0x121475484db084e 0xbbc04841118002 0x28bc50b867b16f6 0x330c10880e88123))) (q (q (w 0x19e2074c00d0f92 0x72c07b40d981b2 0x28dc1f7859d0086 0x58207bc001039e) (w 0x164c5da88291072 0x35c72884c7072a 0x73c5c98a37067a 0x456000803f08f6)) (q (w 0x4d6232860f0ca9 0x3b20a2cc2b07c9 0x212076c001075e 0x24b20a5ca5710ea) (w 0x210c486415990ce 0x1df44338923123e 0x336a0b3c6690fb6 0x5d40f1404d809a)))))))) (q (q (q (q (q (w 0x5c149811704ce 0x1ac426d8d4b15e2 0x78a08bc001080a 0x71c0da816504ce) (w 0x1ac4277857515e2 0x11720b2c001080a 0x22d445d805d1022 0x1d7431a82c50e8a)) (q (w 0x19a43ed89fd0fc6 0x45c358816518ea 0x1ac42208b210002 0x2d4c09541738002) (w 0x28bc0118c75058a 0x22459086690fba 0x26e162809a8257 0x4ae04481730256))) (q (q (w 0x3fbc0bac9cd07c9 0x1fc486890f030f 0x63e50b8cc71406 0x247a0d2c9cd08b9) (w 0x29540c781a516a6 0x1d743a28a2f0aaa 0x1f6c4fe87e31362 0xaa0c7c6690fba)) (q (w 0x155455489f1048a 0x1d84496839f1676 0x1d740c7893b123a 0x1f6c3be87e31362) (w 0x90441a402b8cd2 0x27345f5879d07c6 0x844239844d1fde 0x3e2c1778b451856)))) (q (q (q (w 0x254448989231262 0x1cfc50b8a2f1202 0x280c03f87db13fa 0xac00686690fba) (w 0x5cc31a81010b4e 0x61a015c0010256 0x22d445d88b91856 0xb14501807f142e)) (q (w 0x1f8c3ed89b113fa 0x2c8422086690fba 0xae0b9812b0056 0x1f8c001c9b10005) (w 0x306c05b8b050aaa 0x48408c819f0cd2 0x169c044812f02de 0x49c16281330d62))) (q (q (w 0x414e802b0252 0x2de15d81388057 0x2da095c6b10001 0x1b0c00041399cda) (w 0xae015813882e7 0x24340258c2b03a9 0x1fc0f586cd123e 0x1f743ed8a03142e)) (q (w 0x15ec31a80eb0cd2 0x175c015404b8056 0x95c23e8dde81d7 0x28dc7618d6902fa) (w 0x166405c81cf1726 0x3ae01580eb030f 0x1e940638bbb01b9 0x1202063c0010b32))))) (q (q (w 0x25cc2f284570d0a 0x2ec09580910ffa 0x31c2cc80b709ce 0x9c04840bb81f6) (w 0x31c02586690fba 0x2ec07d80b70256 0xae075802b1d9e 0x17423081451295)) (q (w 0x295c4fe8a17089a 0x1e74010404b945e 0x27642aa806301ce 0x1f6c7f7804b12a2) (w 0x1f7450b8a03145e 0x11cc33487e31362 0x5d801a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,180),(1,8620279126821613306429787229847575),(2,7018530801072249300242270936801299),(3,1842008533760098308),(4,1080990362929954910),(5,1085496715363180634),(6,53),(7,13825851550),(8,1053968765165699183),(9,8560329699377060315302),(10,56630956433485),(11,118761551339676),(13,563006583773552690),(14,6896234692501065990981065101246468),(15,1058448728447533146),(16,2804139310576214229020),(17,1085485721186656346),(18,940872212220251733946072924164),(19,8892389116448391888986),(20,14094456486683531477102),(21,139654151487609),(22,1787965339641208836),(23,129208120058014),(24,102266796179507),(25,4058765635257803096106),(26,117661971996755),(27,873798943896756375),(28,1053945679448416410),(29,1040449725516964023),(30,572025878260408379),(31,2089050),(33,13423018121),(34,14943574136288721600516),(35,14295834786),(36,115461271576666),(37,567659616681104672182923162374431543091228),(38,318060485554145030769615374056542001301790379821457412),(39,128657088340052),(41,1842014031989407748),(42,64473480558788330663098963477024514082),(43,129208120058039),(44,15772328026),(45,540485835918114852),(46,628946083992215347785345179707),(47,118761685827674),(48,13691617436),(50,118209782161498),(51,22972025790621703985135620),(52,222656339492894),(53,33069976080143050255253520412621774968399576973342),(54,126457461932231),(55,118488825292100462663024670),(56,959373385405841557),(57,76775645023132958579966135),(58,115462278168666),(59,7343118731659176033138053482995756),(61,140203437547703),(62,16107577515),(63,186931339755525),(64,140203907424409),(65,1770110371189899268),(66,107598013926424692627316740),(67,13134541190527233351710),(68,14429905049),(69,131405465510039),(70,6937309544818164998851397186502660),(71,116561655300165),(72,15385638516348226584701),(73,12214796313),(74,1071985919434350793),(76,1058461373703766106),(77,954846692275855451),(78,7822320273155599032370),(79,127242468005662085500534803),(80,69952611182129015603058513928238907396),(81,1040450275608510617),(82,12618536800308528111647),(83,77077802691067466652516437),(84,12147204133),(85,7896161336627907321948),(86,117111411654809),(87,1058461373703667802),(90,8670897558983346962585),(91,12214829177),(92,132506654941367),(94,10182836931263069331474),(95,68726054101069),(96,873797844385079445),(97,7933059333876740374690),(98,4649007395823642066974),(99,132506654941337),(100,8781708649256080195674),(101,4888650043762114648256407531872346),(104,945895610935841346584558051418),(105,116558635663509),(106,1711563579859837011),(108,1711484419116605531),(109,15975290243231277899801),(110,8892398125298122039449),(112,116562393759834),(113,297131906443057227474093228055),(115,1711563579859943469),(116,484618587553594955791678021729602628984860),(118,64987585156129206452863128),(119,1148547110146597017),(120,6044472531907584379484825406881836),(121,12483264570),(122,15168348343),(123,76775571236157763186278583),(125,1491096),(126,117660026429592),(127,574469165813545554062840373399),(129,114855775183699212892053595),(130,115461271264312439801372763),(131,959382182505422999),(132,16108069098),(133,106665178579034),(134,131957301805228),(135,202317723590735),(136,15503909077),(138,12618721491328187727959),(139,1085485721991987383),(140,14362312790),(141,4686035994709265653822),(143,589434359556551355856637548077211856322564),(144,13422788680),(147,17046683772),(148,15436054630),(149,1745049),(150,16107143280),(151,14228095060),(152,873787398689087578),(153,10201563160),(154,72846488553457668358480048),(155,1015928),(156,12483739769),(157,15704490090),(158,563003835598676036),(159,17249059056),(160,128653934657657),(161,1015813),(163,1053908290884829226),(164,13758865594),(165,107602884402790157276315709),(166,103371644043204980573454418),(167,139654084739192),(168,1531271707766530077),(169,3080316),(171,8892366589103869337753),(172,9371900821843076915291),(173,1144046262184214612),(174,309508586679007398065590206468),(175,1144046262183968822),(176,15704490020),(177,15704490083),(178,132505446981815),(179,569517103424944586120145870939),(181,1144046262184230998),(183,117661972267091),(184,109959484973125),(185,1745078),(186,69293758047160790948467869191889977348),(188,64682143575886925763665970),(191,1144016567987454044),(193,139650191556671),(194,1144046255069782078),(195,9372031483962604339383),(196,15385530373875834830938),(197,102816619421849),(198,88521290514584),(203,1144046262183723032),(204,1144046262183493743),(205,1144046255069847659),(206,131957033582792),(208,15436021862),(209,10201530392),(211,108202661236107752769863710),(214,14430060634),(216,1315079681447600162),(217,34897321551336402424615332918909596716364139552772),(220,1144046262184001594),(224,1324087980348203042),(225,104575478007447637203345435),(226,71032915176424062156325022),(229,9371783759592605114504),(230,1044935731011936392),(232,140203236335799),(233,140203907539157),(235,14228062292),(236,596758434229916216391393271898),(237,972895729562869919),(238,1040442026653696164),(239,4686036005155095928917),(244,118210050842783),(247,977398781112287384),(249,8634031099576289296471),(253,1058448729051668643),(255,3615985226845662887958),(256,38387564236879121132699652),(258,14362280022),(263,13422755912),(265,1342104578082299938),(272,16107110512),(275,1080990917652308121),(276,104465886896278),(278,76775460555692771173154999),(285,14130669882906021371977),(293,8671010155021345276062),(296,12214796342),(300,1044948926493917337),(306,3615953696699328118806),(318,1747438439814627332),(336,1085497266327339204),(338,11437553315291882373142),(339,8560329705972787765399),(343,1058464122482819162),(345,15704457322),(364,983045),(366,8338770589565932830883),(379,126452293746778),(393,14228742341),(405,233653805047855),(406,1720444884227645487),(413,140201558532279),(419,9371792768990950310058),(420,8121016388),(428,1022658461473636684649176801284),(433,8892371093253319483550),(438,13557252186),(441,17114734827),(449,1783477685348655150),(456,14094516314),(461,115759259409573960326201403),(464,3800452668132514504771),(474,65289927304998209281343639),(478,963883583378350274),(479,1769956437951479812),(484,14295916634),(489,8707786551778684231817),(491,4612127421224354021426),(492,1765480880501809182),(499,544989986441961492),(503,127008022913177),(506,264946674236677399775751061508),(512,113813212455002),(514,117112149827765),(516,129206375243866),(519,129206240960602),(520,139650191523903),(522,1053955576127045723),(524,1486240109874995269),(532,127007083389081),(543,1878059873988960291),(544,139648178307193),(548,140751985565895),(550,1860056470931546191),(553,927846539149631608),(555,72846340961481884616507545),(557,1513254010252525640),(560,63478344428853673645614443581560569860),(572,127558852665507),(574,127008828219545),(579,14430134362),(581,1657521483037859919),(582,14161297498),(590,1148536115969843353),(592,129206710820954),(596,972894631259185314),(603,10201530423),(618,63477898215835743663499956665440387102),(623,15503909065),(626,15704457315),(629,1148544913002537143),(632,36270652577777240387076114),(634,15237848374478392541266),(641,15704719466),(645,4694826836850772840212590222060745470091943940),(649,12765709898993914953754),(653,14094123098),(656,14227791877),(673,3505286745255513014302),(688,860270550479233111),(694,202317723689007),(695,17046683768),(698,972894630990749858),(707,1085495065693233288),(709,16107618416),(710,1058472920455176358),(714,127008023158991),(723,1085478023397286041),(732,873787398823305306),(733,17114734775),(747,9372031483962671448247),(761,563012082740985903),(774,12483231802),(778,132507192058014),(779,132506923622583),(780,140754603090107),(781,1058470721297547445),(785,140203773485214),(804,8670987630974753603747),(805,14093598747),(811,572004986935042073),(812,208915598630997),(813,1022656044101626319253721800708),(819,945862586926383194),(825,129206509125722),(826,13134424091440370319388),(834,130857454854307),(843,563003835598676018),(845,8707921672961913077850),(847,959373385875759253),(853,1720444883825385534),(856,14295670937),(857,8707921660866949849258),(867,1823994135250616324),(868,1805985234970443780),(869,224855362748446),(870,229256563744853),(874,3547457),(875,572025878461775927),(876,17114734779),(879,1783467236833591300),(880,1823999633479925764),(882,213860246470686),(883,217708537167902),(885,215509513912350),(886,873798944165216409),(887,225330175238654026754770034692),(888,1085496715363393709),(891,233103042428978),(892,231453774987314),(895,3252501),(900,68723436609562),(907,3219749),(909,53881573244978),(913,3252519),(917,3219755),(923,3449143),(926,3383611),(927,3416379),(932,3383643),(935,3219787),(955,3449173),(958,3383639),(974,227054654545955),(975,3449189),(978,110513066582169),(984,3383659),(985,3416427),(987,3481963),(994,1044962119760928949),(995,3481969),(1014,68623626612401474180459877984203399172),(1025,572017631923200022),(1027,14094852773211485650975),(1030,1603410123626815524),(1042,12617982821817884336153),(1046,15772328131),(1057,12618144960200965808201),(1058,1720444882952609847),(1060,1751970081485447198),(1069,210015244501051),(1073,8892402629444485013660),(1075,68727597654101),(1080,1486237360290619461),(1086,229260322119787),(1108,1080992561953177711),(1111,918837140468916378),(1206,117110136406169),(1210,563000536661114953),(1213,1441255788768526368),(1217,1720444884026351671),(1228,8781708649255677542556),(1231,12752183459),(1232,15772475602),(1233,3800452668132514504777),(1234,3481957),(1240,3481959),(1245,210015244656687),(1249,199018987479114),(1251,199018987479082),(1254,210015244443679),(1255,37782547852687605120819250),(1259,8670929096825860694165),(1260,23891599396),(1263,4685968449511686225982),(1272,108211478892380371997573199),(1273,129208120172757),(1278,3383679),(1280,228706942304318),(1281,3416405),(1282,572019282264277054),(1283,441399498230013972),(1291,3416445),(1298,1860056470931521615),(1299,210015244378174),(1303,3416421),(1305,8121016356),(1307,15503646870),(1310,1085498367583903945),(1315,196819494158374),(1319,132504641650841),(1326,25502392379),(1330,2941285),(1332,3449175),(1334,210015244501047),(1345,631414709925937440259013025928),(1362,68726054158404),(1365,71939609631215274062962839),(1366,8120975428),(1368,195719647109193),(1370,12684599417),(1374,38388006873164103020929079),(1375,105011884269662),(1378,23891632196),(1384,131407411994782),(1393,53881573097508),(1394,25703497764),(1396,23891632164),(1398,8120975396),(1400,972894631594729629),(1401,1531274456680013844),(1405,1531274456680013892),(1407,12617996332616565317657),(1411,202317723713581),(1414,227055728476210),(1416,3449191),(1421,572025879535534172),(1422,465523227511552004791115300514372415275012),(1431,127008023158985),(1433,1058449279075770522),(1436,116560447348820),(1439,4686035994709265653815),(1441,1612349146651091017),(1449,195719982653513),(1451,4685882870121233834009),(1453,572025879535517758),(1454,563012083211010128),(1463,15705358435),(1465,4612109407376003186762),(1473,4685981961958627696695),(1475,1720444882482815007),(1477,117658147291287),(1480,11585127268431583174682),(1481,15503704247),(1483,196819964190758),(1487,1720444883825385566),(1488,140203505017022),(1501,132507057873052),(1522,118210252169369),(1528,118211795869897),(1529,14093884491596361588791),(1535,195718774595620),(1549,572013783364026447),(1557,208915598368813),(1572,1531274456948449348),(1575,1711436583582261277),(1578,1878059875398467634),(1579,1720444884228071486),(1581,14430150804),(1582,195720251088969),(1609,1062978718233223331),(1616,25569280068),(1622,31133455808773400576704534),(1630,1720444882751512631),(1635,25502392365),(1642,8389599292),(1645,66527030820914),(1648,208915598581837),(1667,1711436583985127484),(1668,1531274456545771587),(1672,1878054926387961875),(1681,118210252169375),(1695,1720444884026613847),(1702,2916357),(1709,112162871140533),(1710,112162736873636),(1718,65289890285396626838331528),(1719,17114259631),(1735,12752183471),(1747,495452589698752585),(1750,572025878461775931),(1751,69827377741883),(1752,13135225823443642024062),(1754,14094370921041806483550),(1756,1044962119291003016),(1757,1896066026765459524),(1759,69827377872955),(1774,963877533245440151),(1776,7896107292886314451095),(1781,959382183042629780),(1803,117659958976598),(1806,572015983460925502),(1810,959370086870974621),(1815,12550856879),(1828,113261979877526),(1837,1080991465596043400),(1859,103366241132692),(1876,15503868067),(1889,139651869827258),(1895,139650191573113),(1923,963883583378350277),(1974,106663500767381),(1993,117112082702489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2476098 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x12a026c5550099 0x4a2025ca17189e 0x28bc239804b009a 0x27f43f189b10fba) (w 0x12e33487db0efa 0x49a026c40106d9 0x5ac290804b00ba 0xac0dc815b0112)) (q (w 0x8b4048404b8256 0x6ca02ec6690fba 0x49c09686930336 0x3cc09781210232) (w 0x1cfc4fe807f00ba 0x1f743ed8a2f1406 0x3c1c1b581070cd2 0x3b0c0458593077a))) (q (q (w 0x73c5c98a370632 0x12c23e83ef044e 0x65a025c1390056 0x4141c84063858a) (w 0x92c4fe81490826 0x1c41de87db052a 0x3dc07e8ddd0cd2 0x1cc761808b02fa)) (q (w 0x18c0e78b93146e 0x3ec20284410056 0x772039c0010096 0x9340e780570282) (w 0x2e4c51b817d068a 0x12c07d802b00c6 0x6ac125816080ff 0x3dc0f0805d1bc2)))) (q (q (q (w 0xd14126807f0086 0x28dc761808b02fa 0xac03181cf1726 0xae039804b01f6) (w 0x466a80a915d9 0x1f7450b80d88097 0x1ac402ec03f0cd2 0x152039c0010056)) (q (w 0xcac1bc808d0cb6 0x1e744f8834913b2 0x1f6c51789b10efa 0x155400a87dd0fc6) (w 0x54c09681190252 0x1cc0a180f3025e 0xd41e281d10102 0x1ac4015803f0112))) (q (q (w 0xfa00ac001001a 0x1f7450b802b0206 0x45409440358cd2 0x4bc090811916a6) (w 0x1f6c517877d006a 0x22400a86690fba 0x56000802b0d62 0x5600a8073016d)) (q (w 0x267c6c783b50559 0x42028bf10676 0xae02e802a806b 0x5402ac2c50265) (w 0x275c0a48dea80bb 0x140c07a882d0c36 0x101433487dd10fa 0x402e801501f6))))) (q (q (q (q (w 0x1a6a00ac05d0056 0x2ccc2b58d5b0b9e 0x7ec000402b8416 0x4005802a80bb) (w 0x17433980b48057 0x65462a40738016 0x35401089151226 0x2fc57680e71562)) (q (w 0x5545178b6f0296 0x19a43ee8a170cf2 0x32a03fc00d19aa 0xa9a024c0490c2a) (w 0x16645c98a3708fa 0x169c039807f0117 0x1ce00080150d62 0xabc005804d02ad))) (q (q (w 0x161c3d28061018e 0x13600085a50082 0x11b41f883751559 0x2dbc2d2804109fa) (w 0x13600a804d018e 0x1d404c8409115d 0x4005802b091a 0xae235854c8017)) (q (w 0x166424384e708ad 0x3534027808480eb 0x23940338cda809f 0xde424f83e7043a) (w 0x19d406a880d06fe 0x342968cd502aa 0x285c6a68679009e 0x335433487dd145e)))) (q (q (q (w 0x400a800b0d62 0x3872026c073009a 0x293c0c18129072a 0x409385a7018e) (w 0x13c0b88aac809f 0x2c097813b02c6 0x400a804d0d62 0x1f743668b38809b)) (q (w 0x1ac42d3804f8cd2 0x59a033c04d0002 0x435880890116 0x56400086b1009e) (w 0x402686b100ce 0x19c2d380b680cf 0x14dc0a640738002 0x11d4044808b0232))) (q (q (w 0x2dc00086b1025e 0x1cc33487db0efa 0x1360268067024e 0x19e00083c91f25) (w 0x5201dc4870075 0x2026c04d0db2 0x3405e4073836a 0x21614a800080ff)) (q (w 0xb1a045c29b0001 0x340d8408d801a 0x26614980008123 0x2054c0cd0001) (w 0x357400040b5819e 0x2f66dc80008177 0x2065ce250001 0x21f400040cd8de2)))))) (q (q (q (q (q (w 0x3563d28000819f 0x2010c00d0041 0x2bc400040eb81fe 0x306060800081e7) (w 0x207fc96d0001 0x169c000407180e2 0x4160e680008207 0x208ac7c50001)) (q (w 0x15d400041219d0e 0x4ce2548000825f 0x209cc4050001 0x72c000413b8d3e) (w 0x3600686748003 0x316a0a0cc930181 0xaec0af40a98152 0x28c0268065007e))) (q (q (w 0x13a032c4e7090e 0x19604480650152 0xbec4d889fd02e9 0x1f743f187db05f2) (w 0x252c49a866919aa 0x194026895f1066 0x201c4dd815c8147 0x1df44fe8473089a)) (q (w 0x335450181510fb6 0x19a43ee8a1719c2 0xd3400e86408153 0xbdc5a9848b05f2) (w 0x1f1c4d881510152 0x1f743f18a2f1406 0x56c290866919aa 0x4ac032804d02d6)))) (q (q (q (w 0x56a00ec03f0146 0x28e095804d10ce 0x28c077c0ef00f5 0x72051c015003a) (w 0x7609580a3009e 0x1a4a00fc05d003d 0x55400f8db101d2 0x280c50b89fd0cf2)) (q (w 0x1f743ed8cd5145e 0x2e4c18c83310cd2 0x19c01f804d0852 0x162c00fc01d002a) (w 0x19c59c404f809a 0x19470b40a3803e 0x3a429080a881d3 0xfc02780a31d9e))) (q (q (w 0x247a00fc01f00ce 0x7c095806510ce 0x19655f8b92809f 0x7c0278537003a) (w 0x54077812b02b2 0x4ac4338b39003e 0xc640c2401d803e 0x5401d8be50252)) (q (w 0x7e01f801d009a 0x46429b80650011 0x13407781270112 0x702004c01d002a) (w 0x4a45cb8a330322 0xa7400e804d0332 0x38bc0e286ec8077 0x17401d81cf0316))))) (q (q (q (q (w 0x27343738723002a 0x26c44fe80d11376 0x1f6c5128a2f0f66 0x5bc0a987dd0fc6) (w 0x49c00f811900ce 0x74026812d007e 0x2600e80b70012 0x1a5200ec00b0029)) (q (w 0x3ea00fc53d065e 0xba404c403b80f6 0xe2420382a0809b 0x2d409d8bbb00c2) (w 0x33466a82e9010a 0x13e0048063002a 0x12a032c00901f5 0x13e027804b96de))) (q (q (w 0xab435180370c45 0x17407a83350ad2 0xec027801500ca 0xde0278009002a) (w 0xde01b80090135 0x760048063003a 0x12a01dc1930041 0xdc01f401d803a)) (q (w 0x80c359401d803a 0xde099812f00c2 0x3354174811501f5 0x12e00e80090b32) (w 0x199475485650ccd 0x21c42d6404f8792 0x19e09c89a080c7 0x38bc0f48595001d)))) (q (q (q (w 0x3ec00e80150133 0x2ad404240a38012 0x3f41998ddd00e2 0x2400a8a371726) (w 0x7400480a301f6 0x1794349844080e3 0xc6400783bb1556 0x28dc5c98e2f03d2)) (q (w 0x19a43ed89fd002a 0x196032801d0012 0x15c12581ef0891 0x2e4c1998e2f001e) (w 0x28e0e780150012 0x19ec17480390115 0xccc6ee8f6d0146 0x28dc5c980fd1716))) (q (q (w 0x192200ac009002a 0xe62b180730392 0x19409f801501f5 0x1c433487dd142e) (w 0x56004801d0096 0x1c400a809b007d 0x2600480550012 0x2122007c0ed001d)) (q (w 0x2409b4015939a 0x12e00482d8803b 0x742b780111635 0x446df40558012) (w 0x196004801d0ade 0x166004860d00b2 0x1c6095811701f5 0x164038803d0409))))))) (q (q (q (q (q (q (w 0x74004860d0ade 0xfc41898390807b 0x16623685a50082 0x139c0d6806d00bd) (w 0xc41eb848700b2 0x6842aa808909ce 0xf40eb860d05de 0x216a02cc009003a)) (q (w 0x29940d3405f8476 0x992036c5551562 0xe2aa86f70006 0x1504001827900d9) (w 0x83c1cf8c1b00be 0x11cc080829d0206 0x1fac52e40038012 0x11cc001805f89ea))) (q (q (w 0x6842aa8059040a 0xf40eb856f0c1a 0x13c2001c009003a 0x181429e87771a12) (w 0x5fc6d687f10c06 0x11d4683827b04f2 0xbbc2aa83d70a4a 0x240eb856f0c1a)) (q (w 0x4c45dd4059803a 0x6b40ec851b081e 0x8c02180010046 0x164070860d00ca) (w 0x24001803d0342 0x5ec11485b88003 0x146c2078b8b1c92 0x407084a10722)))) (q (q (q (w 0xc02c860d00ca 0x3ec00481a1007a 0x328452e40018006 0x6243fe4003803a) (w 0xacc00880238d56 0x240d084870016 0xc4c0a08112807b 0xfc407583ab1776)) (q (w 0x1694527804101aa 0x16609584e708da 0x1554032c08f0279 0x1b6004801d03ae) (w 0x1b3415987fd0d55 0x104401e806d00b2 0x15bc095808903ae 0x2400081a10aaa))) (q (q (w 0x13545cf4059803a 0xc8c0c487a90ffa 0xf41598011064a 0x15542b784870016) (w 0x2425e80010342 0x10946498036807b 0x3cc2588bbb00c2 0x3a01bc4db090a)) (q (w 0x1c627181db1c5e 0xaa036c06d01f6 0x5c0ed80bb031a 0x5e26d848501e6) (w 0xfd2015c0cd006d 0x285c21f8277198e 0x1ff429585090df2 0x2d6c4ef80378ffe))))) (q (q (q (q (w 0xac15980110d56 0x1b400b82510822 0x40d085550ade 0x74025803d00b2) (w 0x33c3d440178012 0x740b2820f1686 0x331c012402b8012 0x277c3fe841b142e)) (q (w 0xac208802916b6 0x15bc00582b30022 0x81400081a10aaa 0x740258499002e) (w 0x1341a740258012 0x97c36a818100e6 0x19544028d6d0216 0xa403c845106c2))) (q (q (w 0x13f412c80dd0822 0x40c0ab8a4f0082 0x369c10785a508da 0x8140eb856f0022) (w 0x4012800b002e 0x8a015c0090342 0x106402d40238646 0x27f410a85ad173e)) (q (w 0x1fcc3f581470f6e 0xacc2aa8cc705f2 0xefa01ec01d0012 0x74025852d0a5e) (w 0x1edc0318afa809b 0x19e43f887f30eee 0x15543a7803d009a 0x75c2398c1b0566)))) (q (q (q (w 0x22a01ec009003a 0xdb433d80d305d2 0x1ff41f98073142e 0x8c35589df091a) (w 0x306c01e86eb0646 0x155401581a30cae 0x4410281d708e6 0x94000800b0566)) (q (w 0x740d0856f002e 0x195c375400b8012 0x240d1820508f6 0x11c421820e8047) (w 0x1fac53489fd1b6a 0x2410285370fe2 0x14a41df8022804b 0x19e400e804b0a56))) (q (q (w 0x9466386030c0a 0x17407d4023803a 0x2c445a1820f008e 0x4ac0118d3f0ffe) (w 0x8e00482050ade 0x331c022872f01e1 0x445cf87fd142e 0x6842aa80230566)) (q (w 0x2c29b80010592 0x12c00b82050ade 0x25ea008c009003a 0x60412f80850daa) (w 0x35b409a80c1100a 0xd845dd886314da 0x944208807904b2 0x293c02080d509fa)))))) (q (q (q (q (q (w 0x154000810302ae 0x14944d1820f0b4a 0x14dc0d0801103ae 0x5c102856f0016) (w 0x2dca000c01d0012 0x1b2c3b480bf07fa 0x40d186570742 0x15542f286030c0a)) (q (w 0x1542d5847b0342 0x14dc00881d70a4a 0x5c102856f0016 0x75c0ef8009003a) (w 0x8142b7800b0a6e 0x740048011002e 0x2e26e80348003 0x13d2008c1d30001))) (q (q (w 0x19ec23a87eb0b76 0x157401f801103ae 0xbbc0d083730566 0x435786190c1a) (w 0x2008c01d0012 0x8e0b980178b76 0x2ac040801701f5 0x68401181d70a4a)) (q (w 0x24000803f0022 0x175c0c34001803a 0x68c04980118002 0x200bc0090256) (w 0x200bc017009e 0x44400040238172 0x28dc2b08b92804b 0x15bc00b8025040a)))) (q (q (q (w 0x16ec0b980090002 0x1d4000401782e6 0x139402f860c804b 0xd6004801d0057) (w 0x242b780150051 0x17fc2a080a0802b 0x2d6c36b87f10c02 0xacc0eb84730cf2)) (q (w 0x2400e804b09ca 0x1160638000807b 0x1b22026c6170001 0x1fc3f98701198e) (w 0x281c29789a5012e 0x7cc62e871b017e 0x40402682b309ca 0x114107808f08e6))) (q (q (w 0x94102801703ae 0x136004801d0096 0x1292013c0270001 0x1ff43bb8d1100fe) (w 0x9f437f80150ffe 0x9440eb84730dbe 0x1fa02ac0090096 0x129413b80150df6)) (q (w 0x1fac3bb86f913fa 0x14bc02a8cc70fe2 0xacc272803d0a5a 0x9440eb84730ade) (w 0x9c004801d0822 0x814022808f009a 0xfc00b8101004a 0xd8c22940158012))))) (q (q (q (q (w 0x28dc5c985d701f2 0x3ec01f80090002 0x4c0244025802a 0x166405c81cf0022) (w 0x3ec012803f0002 0x23c6244011802a 0x19e46dd87f08027 0x8c04781d70a4a)) (q (w 0x7400480170022 0x28f43bb8012802b 0x19e45ad87f10bca 0x75c00885250002) (w 0x54208856f002e 0x812000c01d0012 0x75c2b78001167e 0x541288011002e))) (q (q (w 0xaa000c009003a 0x5400083730db2 0x5c0eb801108ea 0x882000c01d0012) (w 0x348a008c0010012 0x1274005800f067a 0x1ce4046400b9ade 0xc3f583790cb6)) (q (w 0x4ac30680d903ae 0x155414e810101de 0x2c102847b0342 0x24025814f007e) (w 0x11a007c001003a 0x53c005800f01fa 0x13c2009c0010012 0x20944f881950162)))) (q (q (q (w 0x2c4419589d915e6 0xde43cf877714d2 0x19e455287f10fe6 0x4c0eb85250d2e) (w 0x81423d800f0346 0xfc0d085550016 0x740088009029e 0x2974306400b8002)) (q (w 0x1ea41568a17066a 0xe7c6568a4701ae 0x6ec061820508f6 0x4e402181051cb6) (w 0xfc0d085550256 0x35bc005819d041e 0x400e8009029e 0x7403281d6801f))) (q (q (w 0x3bc05640138012 0x2c0078012802b 0x6840a78555007e 0x1bba005c0010012) (w 0x276424582cf0326 0x1e7c58887c70e7a 0x1fc43f987eb0be6 0xbbc18d87090036)) (q (w 0x684306803114ba 0x53c01f800b04a2 0x2400e80110096 0x2c0b9400f8002) (w 0x11d40e18512802f 0x1da00dc01d0a4a 0x6c1fe85e7160e 0x1cbc3b4848b09e2)))))))) (q (q (q (q (q (q (q (w 0x1f1c3db832b0e92 0x1fac36380071622 0xde41c087f10fe6 0x2a9433c827704ea) (w 0x5c0eb85250d2e 0x155401f800f0592 0x2c12881a1029e 0x12c004801d0022)) (q (w 0x2e2bd80078002 0x1fc43ff8b8708c1 0x3e008801d0096 0x102406081210219) (w 0x3244cc85c5017a 0x7b402080d50b96 0x1cf415c82cf0346 0xbbc6df87eb0bca))) (q (q (w 0x158c306803114ba 0x402b82510b3e 0x5e00e8009000e 0x8e01c848d015d) (w 0x15bc2088017000e 0x5e003800900ae 0x5f456880f70459 0x1c00b8a371726)) (q (w 0xf243258708804b 0x7400482510c1a 0xa942a08086804f 0x1cdc53480e3098a) (w 0x3c2ac855b0f3e 0x17dc0eb8473013a 0x44004800b0bea 0x285c006867a801f)))) (q (q (q (w 0x14bc3ff87fd0f3e 0xc9c5ad89830a5a 0x5a42a1400d803a 0x17d40078daf0e12) (w 0x75c047800d0bee 0x941288031004e 0x7400b856f0c1a 0x1c01180110012)) (q (w 0x242298b92801b 0x41c6f0400f800e 0x3b0c1a280f71e0e 0x5f4125813915a2) (w 0x15c51b8b93039e 0x8044e74017800e 0x1c246d78123024a 0x74008804b1b7e))) (q (q (w 0x15bc00b82510062 0x5e004860d001a 0x15c011c975041d 0x74004800703ae) (w 0xb5c17981f8804b 0xf64285872b1722 0x21143ce801f144e 0xc9c55e832d1306)) (q (w 0x1cf401282510062 0x19643f887eb13fa 0x5c0eb84750a4a 0x342b785ab0c1a) (w 0x24008804b003a 0x163408d8204802f 0x19c007831903ae 0x740048b93039e))))) (q (q (q (q (w 0x10445ab400f800e 0x27cc102812b0346 0x3400b800f04a2 0x9600380090ade) (w 0x94465e84df0409 0x1fac4fe8017001e 0x3401281d70cb2 0x7400480070ade)) (q (w 0x2440288004804f 0x156c38b874f0106 0x2ffc009806f094e 0x7c013820f011e) (w 0x1f1c4fe8749065a 0x1fcc3f5879f0eee 0x11d429286590fe2 0x3c128802503ae))) (q (q (w 0x15bc2d5800d002e 0x24008804b003a 0x94409584b6800b 0x24003856301ea) (w 0x10427e8a82801b 0x2e8415c81770346 0x94404a802f00f2 0x1430e8563014e)) (q (w 0x149401180070012 0xfc00681d708ea 0x1600e8009000a 0x3600280090565) (w 0x18342b788a91b7d 0x740008009000a 0xc640c48a00801f 0x15bc45484871726)))) (q (q (q (w 0x1c006800909ca 0x83a00bc001000a 0x1e7c5c58c5d044e 0x28143ff83f306da) (w 0x28dc5c9831918ae 0x5c2b7804f03ae 0x40038009001e 0x1a00bc011001a)) (q (w 0x200c102401f8132 0x3c2b788a9003e 0x2400b8a3701ae 0x7e0008005000e) (w 0xfbc62e8071041d 0x46c3f882050f3e 0xc6400f81d70cb2 0x3c2b780171726))) (q (q (w 0x74003800d0012 0xfec2198b82801f 0x30ac17a80530ed2 0x285c1ae841b0cf6) (w 0x1ff41cd8b5b140a 0x15bc4548bf3064e 0x4272800f04a2 0x12c0088009001a)) (q (w 0x2b9200bc005003a 0x1cbc11a81f70326 0xbec0f686e1068e 0x331c33d89c705d2) (w 0x1ff420d8a170f66 0x10440148b5b140a 0x22a427280170c1a 0x34008800f0ade)))))) (q (q (q (q (q (w 0x14000801d0096 0xdc50240178012 0x1394208802916b6 0x3c128856f1152) (w 0x74025800d002e 0x400280090022 0x3a00bc68d001f 0x2cbc003401f807e)) (q (w 0x11ec0e880348047 0x167c3424025840a 0x9e00385e5008e 0x7fa014c111000d) (w 0x13945628377005a 0x12c00f8205041e 0xae0028009001a 0x2c3426583970059))) (q (q (w 0x394015879b0efa 0x1b7c12886e50a72 0x14a417c807b04fa 0x19e433d860d0a56) (w 0x17b42f584e514ba 0xa4102847b041e 0x2400f804b004e 0x3400e8005001e)) (q (w 0x294278402b8022 0x17ac306827b01fe 0x34004801f0bda 0xe0c262402f8022) (w 0x1ec128802d01c6 0x6ac0ca8377005e 0x29a437c8ae9158a 0x11ec01587f10f3e)))) (q (q (q (w 0x9c1078029040a 0x7c2f685eb09ca 0x14007804b0012 0x83a013c011001a) (w 0x1fc43cf8c5d09be 0x9c0eb85250cf2 0x7400680070012 0x7440184029803e)) (q (w 0xae00780070012 0x1b9c1c18b1d0035 0x9441ac827701c6 0xa4102802b00f6) (w 0x17b42f58697032a 0x1fac3a48a6908ea 0x1e7c5748c5d041e 0x2a941bc86790fe2))) (q (q (w 0x9c0eb84e50a4a 0x2400f804b0016 0x4400e8005001e 0xc408f400b801a) (w 0x3143b6816d09d6 0x1fb408781f508b6 0x11d41e284bd0c1a 0x2d7420e87f70fd6)) (q (w 0x8dc2728aa506f2 0x18ec10c87b7138e 0x2ba400587f30f8e 0x149433c87f10f3e) (w 0x12c004802303ae 0x3400b800f000e 0x1400e801f0022 0x474059809e802f))))) (q (q (q (q (w 0x1a437086c701be 0x944397872d005a 0xfdc164807b03ee 0x8dc10c80170326) (w 0x2ba431d89c71386 0xde43cf87c70f6e 0x2a943f887f3083a 0x11d4292867916ba)) (q (w 0x2c272802303ae 0x3c004804b003e 0x74008800d000a 0x5c0888012802f) (w 0x7c002800709ca 0x1401280178012 0x7c004800f000e 0xf4c06580608037))) (q (q (w 0x1f40a381e505d2 0x163c16e841503da 0x72403984790352 0x11c00c85670b3e) (w 0x2400d800b0212 0x1c00f8001000a 0x9441ac872c8003 0x6c164807b0426)) (q (w 0x2ba431d89c70326 0x1fac3cf87c70f6e 0x19e455287f10fe6 0x139400081d70a4a) (w 0x5c102847b0016 0x1400780090096 0x7c00e800d0022 0x36c18c806a8003)))) (q (q (q (w 0x7c40fa87b70e7a 0x1fac3fb83771726 0xc0d181470fe6 0x2c00a82ef14ba) (w 0x4c00b820f040a 0x14306800109ca 0x1c0068009003e 0x11ec01a800f003a)) (q (w 0x2400f8017040a 0x141c57f4003800a 0x11ec3d8877d1386 0x2ba2003c00d003e) (w 0x1e6c3f580e70042 0x9d409581a3000e 0x4c00b82050016 0x1ec128800109ca))) (q (q (w 0x74294852b0006 0x1400f8009001a 0x85401d4007801e 0x14a4003803315c6) (w 0x11ec00584e50a56 0x740068017040a 0x1e0028009003e 0x130c016856d0705)) (q (w 0xf1c1bb8a690f8e 0x2a940bc87f10fe6 0x944003867916ba 0x4107800300f6) (w 0x2c00b820508f6 0x34008801f09ca 0x14004801d0096 0x1e))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476098 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1037,Z1880,Z2821⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3984,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u28 Z1270 28),(R u57 Z2081 57),Z3199⟩,⟨⟨Z527,Z4084,Z527,Z527⟩,Z1512,Z2269,Z3417⟩,⟨Z739,(R u50 Z1710 50),(R (R Z2618 u52 52) u59 59),Z3719⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3918,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1089 70),(R u6 Z1923 6),Z2845⟩,⟨⟨(R u65 Z396 65),Z4007,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u28 Z1327 28),(R (R Z2138 u44 44) u58 58),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z590,Z4114,Z590,Z590⟩,(R u32 Z1541 32),(R (R Z2328 u111 111) u125 125),Z3500⟩,⟨(R u65 Z824 65),Z1760,Z2690,Z3780⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3938,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1126 7),(R u7 Z1976 7),(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨Z450,Z4027,Z450,Z450⟩,(R u32 (R u28 Z1388 28) 32),Z2188,Z3320⟩,⟨⟨(R Z630 u69 69),Z4136,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1582 u96 96),Z2401,Z3593⟩,⟨(R Z919 u20 20),Z1796,Z2745,Z3826⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3961,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 Z1172 32),(R u112 Z2039 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z487,Z4062,Z487,Z487⟩,(R (R Z1476 u89 89) u125 125),Z2253,Z3373⟩,⟨⟨(R u70 Z676 70),Z4165,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u65 Z1670 65),(R u57 Z2506 57),Z3661⟩,⟨(R (R u84 Z998 84) u92 92),Z1841,(R Z2804 u114 114),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1045,Z1886,Z2832⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3988,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1277,(R u121 Z2098 121),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨Z562,Z4088,Z562,Z562⟩,Z1517,Z2281,Z3441⟩,⟨(R u112 Z772 112),Z1724,Z2639,Z3735⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3922,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1097 70),(R u70 Z1944 70),Z2850⟩,⟨⟨(R u65 Z409 65),Z4011,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1369 u89 89) u92 92),(R (R Z2143 u44 44) u58 58),(R u112 Z3293 112)⟩,⟨⟨(R Z602 u5 5),Z4120,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1549,Z2337,Z3517⟩,⟨(R Z840 u89 89),Z1772,(R Z2694 u114 114),Z3786⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3943,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),(R u71 Z1991 71),Z2890⟩,⟨⟨Z459,Z4031,Z459,Z459⟩,Z1428,(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨⟨(R u6 Z638 6),Z4153,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1589 32),(R u112 Z2478 112),Z3620⟩,⟨(R u84 Z928 84),(R (R Z1820 u44 44) u52 52),(R Z2751 u125 125),Z3830⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3970,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1213 u96 96),(R u112 Z2048 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z501,Z4067,Z501,Z501⟩,Z1481,Z2257,Z3380⟩,⟨(R u7 Z701 7),(R u65 Z1679 65),(R u121 Z2531 121),Z3670⟩,⟨(R (R u84 Z1002 84) u92 92),Z1847,Z2808,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3908,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,(R Z1900 u69 69),Z2836⟩,⟨⟨Z368,Z3994,Z368,Z368⟩,Z1312,(R u121 Z2106 121),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z575,Z4104,Z575,Z575⟩,(R Z1529 u96 96),(R Z2299 u61 61),Z3469⟩,⟨(R u1 Z795 1),(R Z1744 u114 114),(R Z2645 u123 123),Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3930,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1103 70),Z1958,Z2856⟩,⟨⟨Z425,Z4016,Z425,Z425⟩,(R (R Z1373 u92 92) u123 123),(R (R Z2164 u110 110) u122 122),Z3301⟩,⟨⟨Z613,Z4126,Z613,Z613⟩,Z1571,(R Z2351 u48 48),Z3559⟩,⟨(R Z866 u20 20),Z1778,(R (R Z2725 u54 54) u61 61),Z3801⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3950,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1148 71),(R u71 Z2003 71),Z2901⟩,⟨⟨Z468,Z4052,Z468,Z468⟩,(R Z1451 u61 61),(R Z2218 u111 111),Z3335⟩,⟨⟨(R u6 Z650 6),Z4157,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1640,(R u112 (R (R Z2485 u110 110) u111 111) 112),Z3633⟩,⟨Z935,Z1828,Z2783,Z3837⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3974,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1226 57),Z2064,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z507,Z4073,Z507,Z507⟩,Z1488,(R u112 Z2261 112),Z3386⟩,⟨Z709,(R u65 Z1685 65),(R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58),Z3696⟩,⟨Z1013,Z1851,Z2812,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3912,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),(R u6 Z1912 6),Z2840⟩,⟨⟨(R u1 Z382 1),Z3998,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1320 u89 89) u122 122),Z2117,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z580,Z4110,Z580,Z580⟩,Z1534,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3491⟩,⟨(R u1 Z806 1),Z1749,(R u84 Z2680 84),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3934,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1116 7),(R u7 Z1968 7),(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨Z437,Z4021,Z437,Z437⟩,(R u32 (R u28 Z1381 28) 32),(R (R Z2168 u110 110) u122 122),(R Z3312 u96 96)⟩,⟨⟨Z622,Z4130,Z622,Z622⟩,Z1576,Z2395,Z3581⟩,⟨(R Z896 u114 114),Z1786,Z2733,Z3818⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3957,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1155 71),Z2023,Z2911⟩,⟨⟨Z478,Z4058,Z478,Z478⟩,Z1456,(R (R Z2222 u111 111) u123 123),Z3351⟩,⟨⟨(R u70 Z664 70),Z4161,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u1 Z1653 1),(R u57 (R u50 Z2496 50) 57),Z3652⟩,⟨(R u84 Z981 84),Z1833,Z2794,Z3854⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3978,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1234 57),(R u57 Z2074 57),(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64)⟩,⟨⟨Z519,Z4078,Z519,Z519⟩,(R u32 Z1496 32),Z2265,Z3410⟩,⟨(R u71 Z723 71),(R u50 Z1701 50),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3712⟩,⟨(R Z1027 u5 5),Z1869,Z2817,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1039,Z1881,Z2823⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3985,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u28 Z1271 28),(R u57 Z2083 57),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z529,Z4085,Z529,Z529⟩,Z1513,Z2273,Z3422⟩,⟨(R u32 Z745 32),Z1715,(R (R Z2619 u52 52) u59 59),Z3721⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3919,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1091 70),(R u70 Z1935 70),Z2846⟩,⟨⟨(R u65 Z399 65),Z4008,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1333,(R (R Z2140 u44 44) u58 58),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z596,Z4117,Z596,Z596⟩,(R u32 Z1543 32),Z2334,Z3501⟩,⟨(R u65 Z828 65),Z1763,(R u84 Z2691 84),Z3782⟩⟩,⟨⟨⟨Z189,Z3940,Z189,Z189⟩,(R u7 Z1127 7),(R u7 Z1977 7),Z2886⟩,⟨⟨Z451,Z4028,Z451,Z451⟩,(R u28 Z1391 28),(R (R Z2191 u44 44) u59 59),Z3321⟩,⟨⟨(R Z631 u69 69),Z4137,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1583 u96 96),(R Z2404 u48 48),Z3596⟩,⟨(R Z921 u20 20),Z1798,(R Z2747 u125 125),Z3827⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3962,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 Z1178 32),(R u112 Z2042 112),(R u121 Z2942 121)⟩,⟨⟨Z490,Z4063,Z490,Z490⟩,(R (R Z1477 u89 89) u125 125),(R u112 Z2254 112),Z3375⟩,⟨⟨Z686,Z4166,Z686,Z686⟩,(R u65 Z1673 65),(R u121 Z2525 121),Z3663⟩,⟨(R (R u84 Z999 84) u92 92),Z1842,(R Z2805 u114 114),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3902,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1048,Z1889,Z2833⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3991,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u28 Z1280 28),(R u121 Z2100 121),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z564,Z4089,Z564,Z564⟩,Z1525,Z2289,Z3443⟩,⟨(R u112 Z778 112),Z1730,(R Z2641 u123 123),Z3742⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3927,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1099 70),(R u70 Z1947 70),Z2853⟩,⟨⟨(R u65 Z412 65),Z4012,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2145,Z3295⟩,⟨⟨Z609,Z4121,Z609,Z609⟩,Z1550,Z2339,Z3519⟩,⟨Z845,Z1774,Z2700,Z3787⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3944,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1142 71),(R u71 Z1994 71),Z2891⟩,⟨⟨Z460,Z4048,Z460,Z460⟩,Z1430,(R Z2196 u59 59),Z3328⟩,⟨⟨(R u6 Z641 6),Z4154,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 (R u28 Z1592 28) 32),(R u112 (R (R Z2482 u110 110) u111 111) 112),Z3621⟩,⟨(R u84 Z929 84),(R (R Z1823 u44 44) u52 52),(R Z2752 u125 125),Z3831⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3971,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1220 57),(R u112 Z2051 112),Z3095⟩,⟨⟨Z503,Z4068,Z503,Z503⟩,(R u32 Z1482 32),Z2258,Z3382⟩,⟨(R u7 Z703 7),(R u65 Z1681 65),(R u121 Z2532 121),Z3689⟩,⟨(R (R u84 Z1003 84) u92 92),Z1848,Z2809,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3909,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1060 6),(R Z1901 u69 69),Z2837⟩,⟨⟨(R u1 Z370 1),Z3995,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R u121 Z2107 121),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z577 u92 92),Z4107,(R Z577 u92 92),(R Z577 u92 92)⟩,(R Z1530 u96 96),(R Z2301 u61 61),Z3472⟩,⟨(R u1 Z798 1),(R Z1745 u114 114),(R Z2646 u123 123),Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3931,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1105,(R u7 Z1962 7),Z2857⟩,⟨⟨Z428,Z4017,Z428,Z428⟩,(R (R Z1374 u89 89) u123 123),(R Z2165 u110 110),(R u112 Z3302 112)⟩,⟨⟨Z616,Z4127,Z616,Z616⟩,Z1572,(R Z2353 u48 48),Z3566⟩,⟨(R u84 Z872 84),Z1780,Z2727,Z3803⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3952,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1150 71),(R Z2005 u111 111),Z2902⟩,⟨⟨Z469,Z4053,Z469,Z469⟩,(R Z1452 u61 61),(R (R Z2219 u111 111) u123 123),Z3337⟩,⟨⟨(R u6 Z651 6),Z4158,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u1 Z1644 1),Z2488,Z3644⟩,⟨Z937,Z1829,Z2787,Z3839⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3975,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1229 57),(R u57 Z2067 57),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z510,Z4074,Z510,Z510⟩,Z1490,(R u112 Z2262 112),Z3388⟩,⟨(R u71 Z714 71),Z1687,(R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58),Z3707⟩,⟨Z1019,Z1852,Z2813,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3915,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1071 6),(R u6 Z1914 6),Z2841⟩,⟨⟨(R u1 Z383 1),Z4003,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1321 u92 92) u122 122),Z2122,Z3246⟩,⟨⟨Z583,Z4111,Z583,Z583⟩,(R u32 Z1535 32),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3495⟩,⟨(R u1 Z809 1),Z1751,Z2681,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3935,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1118 7),(R u7 Z1971 7),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨Z440,Z4022,Z440,Z440⟩,(R u32 (R u28 Z1382 28) 32),(R (R Z2169 u110 110) u122 122),Z3317⟩,⟨⟨Z625,Z4131,Z625,Z625⟩,Z1578,Z2396,Z3583⟩,⟨Z898,Z1789,Z2736,Z3820⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3958,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),(R Z2033 u48 48),(R u57 Z2926 57)⟩,⟨⟨Z481,Z4059,Z481,Z481⟩,Z1457,(R u112 Z2250 112),Z3352⟩,⟨⟨(R u70 Z667 70),Z4162,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u1 Z1655 1),(R u57 (R u50 Z2497 50) 57),Z3653⟩,⟨(R u84 Z987 84),Z1834,(R Z2800 u114 114),Z3858⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3979,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1235 57),(R u57 Z2076 57),(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64)⟩,⟨⟨Z521,Z4079,Z521,Z521⟩,(R u32 Z1497 32),(R u112 Z2266 112),Z3412⟩,⟨(R u71 Z726 71),Z1704,Z2594,Z3713⟩,⟨Z1032,(R Z1874 u5 5),Z2818,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1041,Z1883,Z2824⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3986,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u28 Z1272 28),(R u121 Z2093 121),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u28 Z539 28),Z4086,(R u28 Z539 28),(R u28 Z539 28)⟩,Z1514,Z2276,Z3425⟩,⟨(R Z761 u48 48),Z1720,Z2621,Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3920,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1093 70),(R u70 Z1938 70),Z2847⟩,⟨⟨(R u65 Z403 65),Z4009,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1348 u59 59),(R (R Z2141 u44 44) u58 58),Z3291⟩,⟨⟨Z599,Z4118,Z599,Z599⟩,(R u32 Z1544 32),Z2335,Z3505⟩,⟨(R u65 Z830 65),Z1768,(R u84 Z2692 84),Z3783⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3941,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1129 7),(R u7 Z1978 7),Z2887⟩,⟨⟨Z454,Z4029,Z454,Z454⟩,(R u32 (R u28 Z1394 28) 32),(R (R Z2193 u44 44) u59 59),Z3323⟩,⟨⟨Z633,Z4138,Z633,Z633⟩,(R Z1584 u96 96),(R Z2406 u48 48),Z3613⟩,⟨(R u84 Z925 84),Z1799,(R Z2748 u125 125),Z3828⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3967,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u84 Z1196 84),Z2043,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z493,Z4065,Z493,Z493⟩,(R (R Z1479 u89 89) u125 125),(R u112 Z2255 112),Z3376⟩,⟨⟨(R u7 Z688 7),Z4167,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u65 Z1675 65),(R u121 Z2528 121),Z3665⟩,⟨(R u84 Z1000 84),Z1844,Z2806,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3904,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1051 u69 69),Z1892,Z2834⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3992,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u28 Z1283 28),(R u121 Z2102 121),Z3211⟩,⟨⟨Z566,Z4102,Z566,Z566⟩,Z1526,Z2294,Z3446⟩,⟨(R Z786 u96 96),(R Z1742 u114 114),(R Z2642 u123 123),Z3743⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3928,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1100 70),(R u70 Z1950 70),Z2854⟩,⟨⟨(R Z417 u89 89),Z4013,(R Z417 u89 89),(R Z417 u89 89)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2152,(R u112 Z3296 112)⟩,⟨⟨Z610,Z4122,Z610,Z610⟩,Z1552,Z2346,Z3521⟩,⟨(R u50 Z854 50),Z1775,(R (R Z2721 u54 54) u61 61),Z3789⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3947,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1144 71),(R u71 Z1997 71),Z2896⟩,⟨⟨Z463,Z4049,Z463,Z463⟩,Z1433,Z2198,Z3331⟩,⟨⟨(R u6 Z642 6),Z4155,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 (R u28 Z1598 28) 32),(R u112 (R (R Z2483 u110 110) u111 111) 112),Z3623⟩,⟨(R u84 Z931 84),(R (R Z1824 u44 44) u52 52),Z2781,Z3833⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3972,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1223 57),(R u112 Z2054 112),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z504,Z4071,Z504,Z504⟩,(R u32 Z1484 32),Z2259,Z3384⟩,⟨(R u7 Z704 7),(R u65 Z1682 65),(R Z2537 u114 114),Z3690⟩,⟨Z1004,Z1849,Z2810,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3910,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),(R Z1904 u69 69),Z2838⟩,⟨⟨(R u1 Z373 1),Z3996,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R u121 Z2109 121),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z578 u92 92),Z4108,(R Z578 u92 92),(R Z578 u92 92)⟩,(R Z1531 u96 96),(R Z2302 u61 61),Z3488⟩,⟨(R u1 Z800 1),Z1746,Z2678,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3932,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1110,(R u7 Z1965 7),Z2859⟩,⟨⟨Z431,Z4018,Z431,Z431⟩,(R u32 (R u28 Z1376 28) 32),(R (R Z2166 u110 110) u122 122),(R u112 Z3304 112)⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,Z1573,Z2393,Z3570⟩,⟨(R u84 Z873 84),Z1783,Z2729,Z3805⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3955,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1152 71),Z2011,Z2908⟩,⟨⟨Z472,Z4054,Z472,Z472⟩,(R Z1453 u61 61),(R Z2220 u123 123),Z3339⟩,⟨⟨(R u6 Z653 6),Z4159,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u1 Z1647 1),(R u57 (R u50 Z2490 50) 57),Z3645⟩,⟨Z939,Z1831,Z2788,Z3840⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3976,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1231 57),(R u57 Z2070 57),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z512,Z4075,Z512,Z512⟩,Z1491,Z2263,Z3390⟩,⟨(R u71 Z717 71),Z1693,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3708⟩,⟨Z1022,Z1860,Z2814,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3916,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1074 6),(R u6 Z1918 6),Z2843⟩,⟨⟨(R u1 Z386 1),Z4004,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1322,Z2124,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z584,Z4112,Z584,Z584⟩,(R u32 Z1537 32),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3496⟩,⟨(R u1 Z811 1),Z1752,(R u84 Z2682 84),Z3776⟩⟩,⟨⟨⟨Z141,Z3936,Z141,Z141⟩,(R u7 Z1122 7),(R u7 Z1973 7),(R (R Z2883 u54 54) u64 64)⟩,⟨⟨Z442,Z4023,Z442,Z442⟩,(R u28 Z1385 28),Z2170,Z3318⟩,⟨⟨(R Z627 u69 69),Z4134,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1579,Z2398,Z3589⟩,⟨Z913,Z1794,Z2738,Z3823⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3959,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,(R Z2035 u48 48),(R u57 Z2927 57)⟩,⟨⟨Z484,Z4060,Z484,Z484⟩,Z1462,Z2251,Z3353⟩,⟨⟨(R u70 Z670 70),Z4163,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u1 Z1658 1),(R u57 Z2499 57),Z3656⟩,⟨(R u84 Z990 84),Z1837,(R Z2801 u114 114),Z3859⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3980,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1237,(R u57 Z2078 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z522,Z4080,Z522,Z522⟩,Z1499,(R u112 Z2267 112),Z3413⟩,⟨(R u71 Z729 71),(R u50 Z1705 50),(R (R Z2615 u52 52) u59 59),Z3716⟩,⟨Z1034,(R Z1875 u5 5),Z2819,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3900,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1043,Z1884,Z2829⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3987,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1274,(R u121 Z2096 121),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z557,Z4087,Z557,Z557⟩,Z1516,Z2278,Z3427⟩,⟨(R u112 Z769 112),Z1721,Z2623,Z3733⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3921,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1095 70),(R u70 Z1941 70),Z2849⟩,⟨⟨(R u65 Z405 65),Z4010,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1365,(R Z2142 u58 58),Z3292⟩,⟨⟨(R Z601 u5 5),Z4119,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1547,Z2336,Z3506⟩,⟨(R u65 Z834 65),Z1769,(R u84 Z2693 84),Z3784⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3942,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1130 7),(R u71 Z1988 71),Z2888⟩,⟨⟨Z457,Z4030,Z457,Z457⟩,(R u28 (R Z1399 u20 20) 28),(R (R Z2194 u44 44) u59 59),Z3325⟩,⟨⟨(R u6 Z635 6),Z4139,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1585 u96 96),(R Z2407 u48 48),Z3619⟩,⟨(R u84 Z926 84),Z1800,(R Z2750 u125 125),Z3829⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3968,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u84 Z1202 84),(R u112 Z2045 112),Z3052⟩,⟨⟨Z495,Z4066,Z495,Z495⟩,(R (R Z1480 u89 89) u125 125),(R u112 Z2256 112),Z3378⟩,⟨(R u7 Z700 7),(R u65 Z1676 65),(R u121 Z2529 121),Z3668⟩,⟨(R (R u84 Z1001 84) u92 92),Z1846,Z2807,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3907,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1053 u69 69),Z1895,Z2835⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3993,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1294 u58 58),(R u121 Z2104 121),Z3231⟩,⟨⟨(R Z574 u92 92),Z4103,(R Z574 u92 92),(R Z574 u92 92)⟩,(R Z1528 u96 96),(R Z2297 u61 61),Z3467⟩,⟨Z792,(R Z1743 u114 114),(R Z2644 u123 123),Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3929,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1102 70),(R Z1952 u110 110),Z2855⟩,⟨⟨Z421,Z4014,Z421,Z421⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2158,(R u112 Z3298 112)⟩,⟨⟨Z612,Z4123,Z612,Z612⟩,Z1553,Z2348,Z3524⟩,⟨(R u50 Z863 50),Z1777,(R (R Z2722 u54 54) u61 61),Z3791⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3948,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1146 71),(R u71 Z2000 71),Z2897⟩,⟨⟨Z466,Z4051,Z466,Z466⟩,(R Z1450 u61 61),(R (R Z2217 u111 111) u123 123),Z3333⟩,⟨⟨(R u6 Z644 6),Z4156,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u32 Z1611 32) u64 64),(R u112 (R (R Z2484 u110 110) u111 111) 112),Z3627⟩,⟨(R u84 Z933 84),(R (R Z1825 u44 44) u52 52),Z2782,Z3835⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3973,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1225 57),Z2060,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z506,Z4072,Z506,Z506⟩,(R u32 Z1485 32),(R u112 Z2260 112),Z3385⟩,⟨(R u7 Z706 7),(R u65 Z1684 65),(R u50 Z2551 50),Z3691⟩,⟨Z1006,Z1850,Z2811,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1065 6),Z1905,Z2839⟩,⟨⟨(R u1 Z376 1),Z3997,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2112,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z579 u92 92),Z4109,(R Z579 u92 92),(R Z579 u92 92)⟩,(R Z1533 u96 96),Z2320,Z3489⟩,⟨(R u1 Z804 1),Z1748,Z2679,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3933,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1113 7),(R u7 Z1967 7),Z2869⟩,⟨⟨Z434,Z4020,Z434,Z434⟩,(R u28 Z1378 28),(R Z2167 u122 122),(R u112 Z3307 112)⟩,⟨⟨Z619,Z4129,Z619,Z619⟩,Z1575,Z2394,Z3575⟩,⟨(R u84 Z882 84),Z1784,Z2730,Z3806⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3956,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1153 71),Z2017,Z2910⟩,⟨⟨Z474,Z4057,Z474,Z474⟩,(R Z1454 u61 61),(R (R Z2221 u111 111) u123 123),Z3341⟩,⟨⟨(R u70 Z661 70),Z4160,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u1 Z1649 1),(R u57 (R u50 Z2493 50) 57),Z3651⟩,⟨Z942,Z1832,Z2793,Z3841⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3977,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1232 57),(R u57 Z2072 57),Z3158⟩,⟨⟨Z516,Z4076,Z516,Z516⟩,(R u32 Z1494 32),Z2264,Z3405⟩,⟨(R u71 Z720 71),(R u50 Z1696 50),(R (R (R u50 Z2566 50) u54 54) u58 58),Z3710⟩,⟨(R Z1025 u5 5),Z1866,Z2815,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3917,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1086 70),(R u6 Z1920 6),Z2844⟩,⟨⟨Z391,Z4006,Z391,Z391⟩,(R u28 Z1324 28),Z2135,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z586,Z4113,Z586,Z586⟩,(R u32 Z1538 32),(R (R Z2327 u110 110) u125 125),Z3498⟩,⟨(R u65 Z821 65),Z1754,(R u84 Z2683 84),Z3778⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3937,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1124 7),(R u7 Z1974 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z443,Z4026,Z443,Z443⟩,(R u32 (R u28 Z1387 28) 32),Z2181,Z3319⟩,⟨⟨(R Z628 u69 69),Z4135,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1581 u96 96),Z2399,Z3591⟩,⟨Z916,Z1795,Z2739,Z3825⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3960,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,Z2038,(R u57 Z2928 57)⟩,⟨⟨Z486,Z4061,Z486,Z486⟩,Z1468,Z2252,Z3372⟩,⟨⟨(R u70 Z673 70),Z4164,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1661,(R u57 Z2502 57),Z3658⟩,⟨(R u84 Z993 84),Z1839,(R Z2802 u114 114),Z3860⟩⟩,⟨⟨⟨Z315,Z3983,Z315,Z315⟩,Z1269,(R u57 Z2080 57),(R (R (R Z3183 u54 54) u58 58) u61 61)⟩,⟨⟨Z526,Z4081,Z526,Z526⟩,Z1500,(R u112 Z2268 112),Z3415⟩,⟨(R Z735 u111 111),(R u50 Z1707 50),(R (R Z2616 u52 52) u59 59),Z3718⟩,⟨Z1035,(R Z1876 u5 5),Z2820,Z3883⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
