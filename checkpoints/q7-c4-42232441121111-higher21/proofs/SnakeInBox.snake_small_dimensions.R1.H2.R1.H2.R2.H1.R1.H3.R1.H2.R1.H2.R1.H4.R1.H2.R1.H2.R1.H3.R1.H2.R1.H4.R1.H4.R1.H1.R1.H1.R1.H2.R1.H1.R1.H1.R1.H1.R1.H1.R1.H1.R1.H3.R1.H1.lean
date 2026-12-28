import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2451806 : Store4 := (node (node (node (node (node (lf 286739) (lf 3288719403) (lf 46734814781461) (lf 3547567)) (node (lf 47832447000599) (lf 11437260579116744491030) (lf 15101288663) (lf 3350935)) (node (lf 12684861595) (lf 139100906021037) (lf 7584194637) (lf 3424627)) (node (lf 100616656707747) (lf 180325276221448) (lf 24830951474) (lf 139650057355316))) (node (node (lf 1679533) (lf 16040452263) (lf 188022327492630) (lf 3227925)) (node (lf 963870386419851410) (lf 66524279021593) (lf 1144037465285902542) (lf 3473749)) (node (lf 10671579287) (lf 69823216672799) (lf 1135037413930401964) (lf 3416479)) (node (lf 92919941079177) (lf 5436448843) (lf 2072701) (lf 131953878499386))) (node (node (lf 5570256915) (lf 3557187603) (lf 1008925627905638552) (lf 3522851)) (node (lf 7969822190145161576584) (lf 1531963) (lf 1925283) (lf 3408225)) (node (lf 3422855203) (lf 5570601027) (lf 110621361578709332567638062) (lf 116558433779736)) (node (lf 10994520702001000833058) (lf 7449747535) (lf 210015244632126) (lf 128657088397396))) (node (node (lf 117108257235091) (lf 103916265447573) (lf 53332555816989) (lf 3473717)) (node (lf 837756402579759250) (lf 104466222637210) (lf 1630363545496281130) (lf 3359083)) (node (lf 3557105701) (lf 13691822274) (lf 1657386792662171696) (lf 128654135607336)) (node (lf 4094042157) (lf 132506252353741) (lf 1157564759124410592) (lf 138553095848026)))) (node (node (node (lf 1597587) (lf 4228243499) (lf 1531270608053633044) (lf 3195149)) (node (lf 10256632915856673923090) (lf 855785096552431766) (lf 15101255887) (lf 3408201)) (node (lf 846764701413228692) (lf 851282596235411612) (lf 8389500973) (lf 3252619)) (node (lf 100066833784994) (lf 58829979607107) (lf 25233924152) (lf 117659958689846))) (node (node (lf 1433759) (lf 62125695688745) (lf 14564384919) (lf 3277079)) (node (lf 18143619751945) (lf 136901614297269) (lf 1144037465017401502) (lf 3408215)) (node (lf 1302679) (lf 140200551866551) (lf 62129856929871) (lf 3359103)) (node (lf 128105521160359) (lf 7315529805) (lf 1711436585126035516) (lf 1736788))) (node (node (lf 84672462880915) (lf 3959840803) (lf 51133398278171) (lf 3408169)) (node (lf 50031738724379) (lf 33539064487963) (lf 23891312676) (lf 3375461)) (node (lf 11208532131) (lf 13624713411) (lf 140203907735759) (lf 128653061865496)) (node (lf 102815948431523) (lf 1712335) (lf 17114718399) (lf 139652204838996))) (node (node (lf 99516339658901) (lf 103366442524820) (lf 68725718605901) (lf 3408183)) (node (lf 1286173) (lf 33539064504365) (lf 16040943787) (lf 3244397)) (node (lf 99517413531813) (lf 581699) (lf 141303419347177) (lf 139649252048936)) (node (lf 7315365933) (lf 6107603027) (lf 3162371) (lf 138553498501216)))) (node (node (node (lf 145138219417609) (lf 11879702699) (lf 14497259716) (lf 3326221)) (node (lf 118209782161559) (lf 31339772813337) (lf 17114603679) (lf 3195211)) (node (lf 4228128799) (lf 1135011022027194524) (lf 132507057873069) (lf 3449251)) (node (lf 22542605918217) (lf 120410416455883) (lf 141303956185273) (lf 131953610063926))) (node (node (lf 1204243) (lf 132503030849709) (lf 119311441764505) (lf 3195163)) (node (lf 101715094462613) (lf 101716973658265) (lf 193520556703776) (lf 3539287)) (node (lf 53328528777241) (lf 140200551833759) (lf 69826572574799) (lf 3473791)) (node (lf 8560081976655523119240) (lf 14027432139) (lf 17181941948) (lf 1917034))) (node (node (lf 46732801122323) (lf 33538661834773) (lf 1558296054712582170) (lf 3195179)) (node (lf 10404368998033204142098) (lf 11584834534455803985946) (lf 24025546790) (lf 3506533)) (node (lf 1368227) (lf 1613893) (lf 1144046262788374734) (lf 98967321215016)) (node (lf 129205167022243) (lf 1712209) (lf 141304359002337) (lf 131955757547606))) (node (node (lf 810733705035423890) (lf 1499191) (lf 53332555767837) (lf 3522871)) (node (lf 6241361947) (lf 68723570860061) (lf 7584194667) (lf 3285391)) (node (lf 2751782947) (lf 5839052867) (lf 141303419117745) (lf 116560312827956)) (node (lf 15906218155) (lf 5839151171) (lf 3227907) (lf 138554169589866)))) (node (node (node (lf 630813) (lf 11745452199) (lf 118761551593620) (lf 3260687)) (node (lf 118209782210711) (lf 66524279136281) (lf 17114554575) (lf 3277139)) (node (lf 10805829787) (lf 69823216705591) (lf 139104396091565) (lf 3187075)) (node (lf 10920724719606218145828) (lf 129207314768067) (lf 140754200363192) (lf 116560715481146))) (node (node (lf 1812127763) (lf 131953275027628) (lf 123709622493337) (lf 3211553)) (node (lf 119307280490633) (lf 833265998702641304) (lf 17248821457) (lf 3277149)) (node (lf 123156108132504) (lf 1144019321196232862) (lf 7449960495) (lf 98966247473176)) (node (lf 1400875) (lf 15906513101) (lf 2089087) (lf 2080894))) (node (node (lf 46732801187861) (lf 11363446580124630417428) (lf 14698496154) (lf 3211569)) (node (lf 120409073885339) (lf 105016045559963) (lf 16644907176) (lf 3424615)) (node (lf 2751766563) (lf 630853) (lf 1974385) (lf 116559507521576)) (node (lf 3288703019) (lf 62128917192781) (lf 141304224751857) (lf 123159932829786))) (node (node (lf 30238247673875) (lf 11437260579666835947558) (lf 68725718556701) (lf 3522875)) (node (lf 4093878293) (lf 11658900734477227884572) (lf 7315742765) (lf 3457393)) (node (lf 3691307043) (lf 4765294601) (lf 9445818464107209818288) (lf 128654940913716)) (node (lf 15906218149) (lf 102157552558725185994768402) (lf 3416479) (lf 139654083887216))))) (node (node (node (node (lf 548899) (lf 3288719399) (lf 51132995510293) (lf 3383707)) (node (lf 47830836371475) (lf 104465954168998) (lf 15101288655) (lf 3547567)) (node (lf 10805813397) (lf 139100906021021) (lf 7584194605) (lf 3473779)) (node (lf 100617059377319) (lf 58829979623499) (lf 2039929) (lf 102266795671606))) (node (node (lf 13691617436) (lf 16040583343) (lf 1540278906820018198) (lf 3277077)) (node (lf 1253401) (lf 11511308765289750265880) (lf 1008926177661403294) (lf 3490133)) (node (lf 12819095707) (lf 11732412989545260630046) (lf 1957999) (lf 3441021)) (node (lf 128104447402149) (lf 7315497035) (lf 208915598770268) (lf 136351925076026))) (node (node (lf 10134659219) (lf 3959873587) (lf 1117015867454570648) (lf 3178789)) (node (lf 7969822190145161560200) (lf 34638710399027) (lf 15705063586) (lf 3440993)) (node (lf 2886000675) (lf 5033746499) (lf 140203907735787) (lf 117657945423896)) (node (lf 10994736874783114616866) (lf 5302214727) (lf 210015244632126) (lf 131955623329876))) (node (node (lf 99516339626131) (lf 101716973625493) (lf 51133398294605) (lf 3506485)) (node (lf 981871590655615122) (lf 103366643761306) (lf 1630362445917274154) (lf 3391851)) (node (lf 3557138469) (lf 14228693186) (lf 1657386792661942320) (lf 131952670539816)) (node (lf 7315267629) (lf 123159329751244) (lf 1157564759124345056) (lf 128657893703776)))) (node (node (node (lf 1597603) (lf 4228243495) (lf 12544200348022960848916) (lf 3244301)) (node (lf 10256777031044749778962) (lf 104465886920854) (lf 17114603735) (lf 3424585)) (node (lf 1302559) (lf 1135011022429913260) (lf 110016824881924623630434348) (lf 3375481)) (node (lf 100067236438178) (lf 12175256455500821782594) (lf 25233924152) (lf 119858981978166))) (node (node (lf 1695903) (lf 1369121227842879528) (lf 118761685827734) (lf 3424537)) (node (lf 84626873552489231146975240) (lf 101717107875993) (lf 1843297) (lf 3424599)) (node (lf 1564831) (lf 140200551866543) (lf 8523751535) (lf 3383707)) (node (lf 128104447385737) (lf 6241755205) (lf 141304224653501) (lf 1753174))) (node (node (lf 1220629) (lf 3959840787) (lf 50033349713947) (lf 3457321)) (node (lf 50031738740763) (lf 34638576115755) (lf 195720318058532) (lf 3391845)) (node (lf 11476967587) (lf 1614019) (lf 140203907735727) (lf 131951596797976)) (node (lf 129205167038635) (lf 1695947) (lf 140754603065534) (lf 119861129461846))) (node (node (lf 117108525703317) (lf 101167217803412) (lf 68725718605853) (lf 3424567)) (node (lf 2214830107) (lf 33539064504349) (lf 15772246187) (lf 3309933)) (node (lf 94569275629730) (lf 5839118407) (lf 132507057856721) (lf 100067638165556)) (node (lf 11879686315) (lf 5704933443) (lf 3187075) (lf 139653010145376)))) (node (node (node (lf 1245321) (lf 11879702695) (lf 14497259668) (lf 3162383)) (node (lf 100615985488019) (lf 66524279136309) (lf 14698602703) (lf 3244363)) (node (lf 2080595991) (lf 1564735) (lf 139104127639757) (lf 3473785)) (node (lf 31339370061863) (lf 120410282221763) (lf 141303956054201) (lf 138550679928886))) (node (node (lf 1812111379) (lf 132503030849705) (lf 136904298930391) (lf 3244315)) (node (lf 119307280507029) (lf 136901614280873) (lf 1585320401323032608) (lf 3359067)) (node (lf 1297054836638056472) (lf 860289795624386718) (lf 69826572574767) (lf 3506559)) (node (lf 8560118005452542083208) (lf 13758980293) (lf 140754468831420) (lf 1966192))) (node (node (lf 29139004497941) (lf 29140480991253) (lf 12765561280206010400794) (lf 3244331)) (node (lf 120407194837147) (lf 11584825526706189451290) (lf 136905372803241) (lf 3539301)) (node (lf 1400995) (lf 565315) (lf 1144046262788374702) (lf 100066832859176)) (node (lf 837765199746654370) (lf 6510223439) (lf 141304358969585) (lf 136353804124246))) (node (node (lf 954848893111279762) (lf 31339772796951) (lf 68725987057741) (lf 3178809)) (node (lf 2214830101) (lf 68723570810925) (lf 68727060930667) (lf 3375473)) (node (lf 3154452519) (lf 5839118407) (lf 9445818464107210014928) (lf 117659824472116)) (node (lf 11879686309) (lf 5839151123) (lf 3293443) (lf 139653681234026)))) (node (node (node (lf 147339658756124) (lf 12819226795) (lf 1761367) (lf 3293455)) (node (lf 819742003801809042) (lf 31339638497305) (lf 17114554527) (lf 3375445)) (node (lf 10805829783) (lf 69823216705583) (lf 1135039063399416012) (lf 3219847)) (node (lf 10920724715757726105608) (lf 981897982156300482) (lf 140754200232120) (lf 117660227125306))) (node (node (lf 3422740499) (lf 3691421747) (lf 136903762026649) (lf 3277089)) (node (lf 119309428007061) (lf 1116994424628740264) (lf 17248821409) (lf 3342685)) (node (lf 1335331) (lf 1144019320927797406) (lf 69826438324271) (lf 100065759117336)) (node (lf 32438747504683) (lf 15906480325) (lf 25636626542) (lf 117661971955796))) (node (node (lf 10182836931263069331474) (lf 11363464594523139899412) (lf 53332555817045) (lf 3375413)) (node (lf 102815008776339) (lf 103916399583387) (lf 1925227) (lf 3457383)) (node (lf 3557072931) (lf 696389) (lf 62129856946257) (lf 117659019165736)) (node (lf 3020251173) (lf 7584096337) (lf 141304224751841) (lf 128657491050586))) (node (node (lf 47830433718291) (lf 11437260579666835947542) (lf 105180088500219139439820828) (lf 3178813)) (node (lf 6241361941) (lf 103916399665325) (lf 68726792478797) (lf 3482023)) (node (lf 3691372583) (lf 180325276237892) (lf 9445818464106941382832) (lf 131953475846196)) (node (lf 15906349229) (lf 1744981) (lf 3449251) (lf 138555109113976))))) (node (node (node (node (lf 141841429446674) (lf 7449485359) (lf 1531274456545771588) (lf 3178761)) (node (lf 47832446984211) (lf 104465954168982) (lf 17114603739) (lf 3490115)) (node (lf 12684894365) (lf 139100905971885) (lf 68727060930605) (lf 3506547)) (node (lf 100617059360931) (lf 50033081278531) (lf 3080313) (lf 1490998))) (node (node (lf 385055) (lf 8781505959783715651750) (lf 188022327394326) (lf 3162391)) (node (lf 18143619768341) (lf 101717107974313) (lf 1144037465285902494) (lf 3539285)) (node (lf 1302683) (lf 105015911309487) (lf 7584211051) (lf 3473789)) (node (lf 101716705222823) (lf 5436448837) (lf 208915598770236) (lf 138550948364346))) (node (node (lf 10403094675) (lf 3691405347) (lf 1794139) (lf 3227941)) (node (lf 1269787) (lf 34638710399003) (lf 23891640388) (lf 3490145)) (node (lf 3422871587) (lf 11880072519325024026691) (lf 132507192090831) (lf 119856968712216)) (node (lf 10994736881380318609451) (lf 7449731147) (lf 17249067247) (lf 136353669906516))) (node (node (lf 117108525670547) (lf 103915996881045) (lf 68725718605909) (lf 3522869)) (node (lf 981886983952629915) (lf 104466155389082) (lf 1630363545428901930) (lf 3178861)) (node (lf 10773132750418941878306) (lf 1630279) (lf 1657386792527724592) (lf 136350717116456)) (node (lf 4094009381) (lf 131955422773452) (lf 1157564758855909600) (lf 131956428636256)))) (node (node (node (lf 13020446866) (lf 7449468967) (lf 1531274456545656852) (lf 3260685)) (node (lf 100615582834835) (lf 1515577) (lf 15101255839) (lf 3457353)) (node (lf 2214846491) (lf 1135011022429913244) (lf 139104396091627) (lf 3408249)) (node (lf 1384489) (lf 12175328513094859710530) (lf 25233924152) (lf 123157516910646))) (node (node (lf 1695919) (lf 1369155862660497452) (lf 123709622509781) (lf 3490073)) (node (lf 10330428900450345598996) (lf 136901614297257) (lf 193520556802128) (lf 3473751)) (node (lf 1318945) (lf 140200551866527) (lf 7584211023) (lf 3408255)) (node (lf 128105521225897) (lf 7315497029) (lf 17181941996) (lf 1785946))) (node (node (lf 29138736029715) (lf 1482805) (lf 1558296054712647754) (lf 3522857)) (node (lf 50031738707987) (lf 11584834534455804051498) (lf 24025874502) (lf 3424613)) (node (lf 1351843) (lf 1630403) (lf 140203773485263) (lf 138548666662936)) (node (lf 102816082649251) (lf 1695943) (lf 141304359002361) (lf 123159664394326))) (node (node (lf 117110136316053) (lf 103366241058964) (lf 53332555767885) (lf 3473719)) (node (lf 1946378261) (lf 68723570860085) (lf 1071986469458493610) (lf 3342701)) (node (lf 98967590576290) (lf 647239) (lf 141303419314385) (lf 102266661453876)) (node (lf 11611234469) (lf 5704933395) (lf 3195139) (lf 131957099724906)))) (node (node (node (lf 1376393) (lf 12819243183) (lf 118761551593620) (lf 3211535)) (node (lf 118208171532435) (lf 31339772715033) (lf 17114554583) (lf 3342667)) (node (lf 4228112411) (lf 34638576148527) (lf 139104127639725) (lf 3506553)) (node (lf 31339370061861) (lf 129207314784459) (lf 136904835801273) (lf 139650191573046))) (node (node (lf 3422724115) (lf 132503030833321) (lf 136903762043033) (lf 3277083)) (node (lf 119309428007063) (lf 136901614280857) (lf 15101272273) (lf 3391835)) (node (lf 88521290514584) (lf 1144019321196298414) (lf 8523735147) (lf 3539327)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 16980476092) (lf 2031736))) (node (node (lf 46731190542357) (lf 11363464596172608782372) (lf 1558295504352788506) (lf 3309867)) (node (lf 102814874558611) (lf 11584834533905444192282) (lf 16644964585) (lf 3359079)) (node (lf 1351717) (lf 46734412128323) (lf 1080995317913600174) (lf 102265856147496)) (node (lf 1053937981860438178) (lf 62128917192783) (lf 141304358969569) (lf 138552827412566))) (node (node (lf 954862087519273109) (lf 31339772698647) (lf 68725987057693) (lf 3359035)) (node (lf 4093911069) (lf 68723570810909) (lf 8389501035) (lf 3408241)) (node (lf 3691323431) (lf 13826056386) (lf 9445818464107210014896) (lf 119858847760436)) (node (lf 12685025453) (lf 6107586627) (lf 3326211) (lf 136355548954736)))) (node (node (node (lf 1417373) (lf 16040452267) (lf 47834326425623) (lf 3326223)) (node (lf 963857191877664914) (lf 66524279119913) (lf 17114521807) (lf 3391829)) (node (lf 12819112095) (lf 69823216705567) (lf 1135039063399415980) (lf 3375485)) (node (lf 10920724719606218145800) (lf 1053955576194228418) (lf 136904768684216) (lf 123157785346106))) (node (node (lf 5570224147) (lf 3959857203) (lf 136904298930329) (lf 3359011)) (node (lf 6789122479188201341064) (lf 1116994424628641944) (lf 1153045214162190496) (lf 3318163)) (node (lf 2617548835) (lf 1597507) (lf 8523735119) (lf 102264782405656)) (node (lf 58827831877675) (lf 1062963875027697860) (lf 210015244632126) (lf 119860995244116))) (node (node (lf 10182981046451145187346) (lf 11363464596172608667668) (lf 53332555817037) (lf 3391797)) (node (lf 120409073901723) (lf 105015911211163) (lf 59930564976683) (lf 3506535)) (node (lf 29140078370853) (lf 5704884293) (lf 62129856946225) (lf 119858042454056)) (node (lf 7315234859) (lf 12396716473473078771788) (lf 141304224686305) (lf 131956025983066))) (node (node (lf 30238650343447) (lf 11437233557518980268054) (lf 105181121531399715726917660) (lf 3277117)) (node (lf 6241624093) (lf 103916399665309) (lf 68726792478765) (lf 3359091)) (node (lf 10846928735012546469922) (lf 180324605132808) (lf 9445818463007429755056) (lf 136351522422836)) (node (lf 8707709976289488486564) (lf 51132995625029) (lf 3482023) (lf 139654620758136))))) (node (node (node (node (lf 1335443) (lf 3154468903) (lf 1531274456545771540) (lf 3178765)) (node (lf 47832447049751) (lf 101167352037526) (lf 15101288607) (lf 3375433)) (node (lf 12684861589) (lf 139100905971869) (lf 8389501005) (lf 3539315)) (node (lf 95668787273890) (lf 58829979639883) (lf 25233924152) (lf 116560447045686))) (node (node (lf 148439304618014) (lf 1450033) (lf 1540278906820018198) (lf 3227927)) (node (lf 31337759301641) (lf 101717107974297) (lf 1144037465285836958) (lf 3359063)) (node (lf 12819095703) (lf 105015911309471) (lf 69826572574827) (lf 3506557)) (node (lf 128104984289447) (lf 6241787981) (lf 208915598639164) (lf 139650460008506))) (node (node (lf 10403111059) (lf 3691405331) (lf 51133398278219) (lf 3309863)) (node (lf 50029859676187) (lf 33539064487979) (lf 23891640356) (lf 3514795)) (node (lf 10699336765825203077155) (lf 13356277955) (lf 132507192090799) (lf 123155503644696)) (node (lf 129204361732267) (lf 7449731143) (lf 17249067199) (lf 138552693194836))) (node (node (lf 117110136283283) (lf 103366442524836) (lf 51133398294557) (lf 3359031)) (node (lf 981886983952621714) (lf 1548349) (lf 130307900137643) (lf 3195245)) (node (lf 99517145063587) (lf 5839052867) (lf 132507192074449) (lf 138549740404776)) (node (lf 7315234853) (lf 5839167571) (lf 1157563659344281824) (lf 136354475212896)))) (node (node (node (lf 2751668233) (lf 7449600047) (lf 119311307415701) (lf 3293453)) (node (lf 118207768879251) (lf 31339772813353) (lf 17114603727) (lf 3162443)) (node (lf 2214846487) (lf 1135011022429847708) (lf 132507057873101) (lf 3424633)) (node (lf 26940786663461) (lf 12175328519692063703115) (lf 141303956185305) (lf 128655075131446))) (node (node (lf 13825851550) (lf 97318524526761) (lf 136903762043093) (lf 3162395)) (node (lf 10330428900450345598984) (lf 136901614297241) (lf 193520556802080) (lf 3490135)) (node (lf 53328528793625) (lf 140200551833775) (lf 7584210991) (lf 3441023)) (node (lf 6789194545579406164104) (lf 7315628109) (lf 140754468831420) (lf 1835104))) (node (node (lf 46730922074131) (lf 33538661834789) (lf 1558296054712647706) (lf 3162411)) (node (lf 10404224882845128286226) (lf 11584834534455804051482) (lf 24025874470) (lf 3457381)) (node (lf 11476983971) (lf 1663171) (lf 140203773485231) (lf 139648178307096)) (node (lf 129205167055019) (lf 1958095) (lf 141304359002353) (lf 128657222615126))) (node (node (lf 117110136348821) (lf 846777897163456660) (lf 68725987057749) (lf 3506487)) (node (lf 4093878299) (lf 68723570860077) (lf 1941613) (lf 3162479)) (node (lf 1368103) (lf 712775) (lf 141303419314353) (lf 1474612)) (node (lf 12684992683) (lf 6107619411) (lf 3219847) (lf 136355146301546)))) (node (node (node (lf 368669) (lf 16040468655) (lf 14295793812) (lf 3244303)) (node (lf 118209782145171) (lf 66524279136297) (lf 14698602655) (lf 3342673)) (node (lf 4228112407) (lf 34638576148511) (lf 139104396091597) (lf 3539321)) (node (lf 31339370061833) (lf 129207314800843) (lf 140754200363224) (lf 1523770))) (node (node (lf 5570207763) (lf 97318457409704) (lf 136904298930389) (lf 3178785)) (node (lf 101715631349909) (lf 136901614182553) (lf 17248821465) (lf 3440987)) (node (lf 123156108132508) (lf 1144019321196298398) (lf 7449960527) (lf 92369177608216)) (node (lf 8560118009301034107016) (lf 14027432133) (lf 140754468831420) (lf 2064508))) (node (node (lf 46732801155093) (lf 11363464596172608782356) (lf 14698504347) (lf 3178801)) (node (lf 120407060603027) (lf 105016045559979) (lf 16108036264) (lf 3408231)) (node (lf 29139809902627) (lf 5704818755) (lf 1144046262788145326) (lf 1376296)) (node (lf 1417261) (lf 6510223437) (lf 141304358904033) (lf 139652339056726))) (node (node (lf 1237015) (lf 30239992635415) (lf 68725718556749) (lf 3391803)) (node (lf 6241394717) (lf 11658617006051033448476) (lf 7315742797) (lf 3441009)) (node (lf 3154436131) (lf 5436399685) (lf 8892402629997261095088) (lf 123157382692916)) (node (lf 12684992677) (lf 6107586579) (lf 3350935) (lf 138554572243056)))) (node (node (node (lf 1679517) (lf 12819226791) (lf 188022327492678) (lf 3195157)) (node (lf 963870386419859607) (lf 66524279119897) (lf 17114521759) (lf 3424597)) (node (lf 1319071) (lf 69823216672815) (lf 1080994218401956012) (lf 3391869)) (node (lf 10920724719606218129416) (lf 1679437) (lf 1153058409375531192) (lf 128655343566906))) (node (node (lf 3422773267) (lf 3557187619) (lf 1117015867454570708) (lf 3391779)) (node (lf 7969822186296669536392) (lf 1116994424494424216) (lf 1925315) (lf 3375457)) (node (lf 2885984291) (lf 5033730115) (lf 8523735087) (lf 1245208)) (node (lf 58827831861283) (lf 5436465223) (lf 25636626494) (lf 123159530176596))) (node (node (lf 99516071190675) (lf 103916265447589) (lf 68725987057755) (lf 3424565)) (node (lf 120409073868947) (lf 104466222637226) (lf 1630363545496281162) (lf 3539303)) (node (lf 3020234789) (lf 117111747289283) (lf 1657386792662171728) (lf 123156577386536)) (node (lf 3288703013) (lf 132506252353743) (lf 141303956250849) (lf 136354072559706))) (node (node (lf 47830836387863) (lf 11437260579666835849238) (lf 105181121517887267174711324) (lf 3277119)) (node (lf 10537361557) (lf 139100906021045) (lf 8389533805) (lf 3391859)) (node (lf 96218610196643) (lf 180325276237832) (lf 679987) (lf 138550545711156)) (node (lf 1433647) (lf 51132995624981) (lf 3514795) (lf 139654889193596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e14400c2930edd 0x201614682671007 0x1c2a403c0910855 0x16042c386fd0e56) (w 0x202e2fd87229013 0x1854013480d8b46 0x17b438d8614901f 0x5ec408c005004e)) (q (w 0xc642de481382f2 0x14542898022902b 0x206636a84cc902f 0x206e301870b0b09) (w 0x554263481d8d4e 0x20863958666903f 0x6c2f487190c0d 0x164412c0051047))) (q (q (w 0x17a62f48004904f 0x1822414c525099d 0x182600d85ef8bde 0xc0c40b46158c2a) (w 0x140b188229057 0x206630188189047 0xba416c6030d35 0x20c624d882f8932)) (q (w 0x101c416c82d0d4d 0x5d413c48338842 0x20de040827a906b 0x131441cc5fd0d9d) (w 0x20f609582e09077 0x1b6a41fc04b080d 0x210e33688418df6 0x21604380851025)))) (q (q (q (w 0x1b2c422c7210e19 0x21261a884c8908f 0x212e196832b005d 0xba426c3b50b59) (w 0x1cac370484f8446 0x137a428c71d0dc3 0x13c4270485389ea 0x70610081c090ab)) (q (w 0x104a100c3e90b01 0x10f42cd485780ce 0xd6c26448598baa 0x217639586d490b7) (w 0x217e11e82ed04a9 0xa1a430c5df0b2d 0x211432e48638552 0xdcc20f48458b16))) (q (q (w 0x1cba433c3ef10cb 0x21ae35588698e22 0x1632436c6cb0991 0x21c6301886f8e16) (w 0xb3433ac6030ce9 0x1c342fc886c90e7 0x21d61b684cc90db 0x1bda43bc45f0b4d)) (q (w 0x1c2a43cc70f0e22 0x1cac394487b90ba 0x198243fc70b10fb 0xacc2ce48819072) (w 0x2216390869c9107 0x1b1c33148878d12 0x964445c6a31113 0x1b3c37d86a0911b))))) (q (q (q (q (w 0x1a8a448c409111f 0x225620488938bfe 0x162244bc2a5050d 0x152c017487f90fe) (w 0x162244dc49f1133 0x1804332489d8e1a 0x95244fc2590ccb 0x17e436b48a1908a)) (q (w 0x2296217859a9147 0x169a453c42f0b39 0x1c7a454c5f90e3e 0x22b638688ab8e42) (w 0x1042457c58d0b4e 0x1cac37e48b186be 0x192a459c5810cb6 0xaa4142464b8bfa))) (q (q (w 0x180c3798560916b 0xbfc17048b78e52 0x22ee29885ba9173 0x22f620f83c70b75) (w 0x18c245fc4ff098d 0xb9c2d846318e36 0x230e095833a9183 0x1c3a317c7190c5d)) (q (w 0x1b1c31648c58bf6 0x146628c80228c5b 0x16ea463c7210d95 0x1c8432e48c990fe) (w 0x17fc38a85888cbb 0x19ee33d82f88bff 0x166a465c3c10b75 0x87c01748cd8552)))) (q (q (q (w 0x234644d85ca919f 0x234e2dd887d0d7d 0xb8240dc81b0e51 0x14ac26748d58652) (w 0x236629584cc91af 0x197a46dc80b0d3d 0x145c28c48dd9016 0x237e448885a8a33)) (q (w 0x2386095821f0671 0x16ea471c87d0d91 0x180432648e58a7a 0x180c36a84d08c03) (w 0xd1c1ba464d90de 0x239e1f7844e90df 0x23a636a872b0d0d 0xb3a475c3db0961))) (q (q (w 0x17dc30e48ed85da 0x145c01145f7804e 0x189438c86368c3b 0x23c627f85a491df) (w 0x1872479c36f0999 0x19fa30ec307060a 0x9c19186190de2 0x19fe42e86c88647)) (q (w 0x1aaa47ac72b0d4d 0x21ac20f46ab8e22 0x23e61b785bf11ef 0x132247dc87d0e39) (w 0x17f635085fd0d9e 0x166a350c2b50b31 0x221438646cf856a 0x23fe18c85be91fb)))))) (q (q (q (q (q (w 0x1a32480c5231191 0x206c2df468d8df6 0x17e438685849207 0x241e204869d120b) (w 0xc2a484c8470b09 0x1a3a185c30d003a 0xe0c412430d8e32 0x113406480cd0712)) (q (w 0x1a3e0de81bf089e 0x223e262888f0809 0x241438f490b86b6 0x131440686cc920b) (w 0x95a487c35b121b 0x224c203491180ae 0x13d42d149138e2a 0x245e1b7841e922b))) (q (q (w 0x13122f4c5eb0bd1 0xd6c26245eb9212 0x246e02b84069233 0x2034387491d87ce) (w 0x247e14f85888e1f 0x95a303c6070035 0x2064379492180a6 0x248e1b783db0abe)) (q (w 0x108a492c08104f9 0x185401349278102 0x17b638d85ec8c2b 0x1602494c4f10989) (w 0x17642d6492b8486 0x24be27a85a4925b 0x24c627b835d0989 0x11c41f583ed1049)))) (q (q (q (w 0x24d60ba84d09267 0x168a49bc351082d 0x17742d6493988de 0x24f61ac84c49277) (w 0x159249fc535099d 0xf6c2af494187b6 0x251615482669287 0x1582405c80b0d99)) (q (w 0x202c4974947831e 0x101c46d85a89293 0x16ea46dc3e708de 0x14d4266494b8a4e) (w 0x131a4a7c36f129b 0x1ca430189518d92 0x24641ad88908e53 0x2556422825c92a7))) (q (q (w 0x131a4abc5cf0b59 0x162438685f90d96 0x256648484c68d97 0x16624adc3e7080d) (w 0x242442d495d8566 0x2586156828692bf 0x10124b1c3db0959 0x148c2bb496587ce)) (q (w 0x25a61ad840492cf 0x180c03b86a70841 0x10842ff86ae92d7 0x25b604084208bff) (w 0x20ca4b7c8f50e15 0x58412c483387ce 0x180c35f84ae92e3 0x58412e46a78d4e))))) (q (q (q (q (w 0x25d617385a692e7 0xd6c20f882d0809 0x1bfa4bbc3e706de 0x24ac4bcc6a90e42) (w 0x1c00484c292f7 0x180c37e858092fb 0x1abc363866e8c07 0x26060bc84ce92ff)) (q (w 0x1b624c1c9130b15 0x261e39789858e22 0x1cbc335c7110cd5 0x133c45186fe9313) (w 0x133a451c1750b02 0x13bc262498b82ea 0x17e434e8968931b 0x1cbc2dd469d8d82))) (q (q (w 0x17ee36c85fb131f 0x16ea36cc52b0b75 0x10d436749919036 0x265627482e49327) (w 0x10524cbc161098d 0x1b415e499986a2 0x148c2e542bb8576 0x1b5413c84cf0626)) (q (w 0x12c4cc46678cce 0x266e27785ae9333 0x3024cec5250999 0x22ac360499f855e) (w 0x268e38785869343 0x169a4d2c8fb0b75 0x1cac37949a791f6 0x161c27f870e8de7)))) (q (q (q (w 0x17e438f85a28e1f 0x26a647a86be8bf3 0x13824d5c2ed0b4d 0x13cc2d1485190a2) (w 0x1b1636386c4935b 0x90c2df898904f5 0x14d44c849af8632 0x26c629185789323)) (q (w 0x1864378863b0265 0x1b6c26649b3804e 0x107c35686db8df6 0x9a4dbc36f136b) (w 0x23dc2dd46178c2e 0x26ee295836f1373 0x95a4dec4f1098d 0x1012351c6a31112))) (q (q (w 0xdea444c58511fa 0x1be247ec36f07b6 0x1cc42b186f98df6 0x26fe1f789168df7) (w 0x1c024e0c5fb11b1 0x21a62c085bb10d2 0x1ab2438c8710da9 0xd6c20649c39082)) (q (w 0x271e27f8918938b 0x19c24e4c4eb05c9 0x3d425746718d06 0x1a2e388868a9397) (w 0x18aa36dc6db0e61 0x1ccc2dd462b8e22 0x1b324e6c6af0d8e 0x17e437a46cd8e22))))))) (q (q (q (q (q (q (w 0x203434f45f98abe 0x1a7a406c35b080a 0x13fc406469f8e22 0x273e28184c6901b) (w 0xd6c1bd88870809 0x1012443c3db06de 0x8f412a45fd8bfa 0x1864378862893a3)) (q (w 0x1bba314c0270112 0x18743b846ef8e32 0x275630e877293a7 0xc1c209842f0ef9) (w 0x275428c877d820e 0x274e4ab85b113a6 0x27562c08979083d 0x13124ebc1070a31))) (q (q (w 0xe7233fc4cd0cfe 0x220412a49d98692 0x20ee41d87029103 0x25b2309c7190c25) (w 0x11624bcc92b12f2 0x127c01749db8202 0x584440899693bb 0x277e2b585ac9103)) (q (w 0x8061ad883b0401 0x1d6241dc42f0825 0x1e12100c75d0402 0x27861008881051e) (w 0x278e11e823b0f05 0x13bc4eb883b13c2 0xb9c19982150af2 0x2796197802e93c3)))) (q (q (q (w 0x125426989df13c2 0x174c2e5849d093e 0x9344f282b893c3 0x15ec28b83e293cf) (w 0xccc10a89e98aea 0x165c21a89e7055a 0x127424f89e10b32 0x27862e985cb0916)) (q (w 0x226e4f085491135 0x16c24f0c3e912d1 0xba44dc5d31136 0x172a24fc49f093a) (w 0x27744f3c54b0656 0x226e24e85d31136 0x1bf639586fd1255 0x1cac364891913a5))) (q (q (w 0x226c2c1841b0cce 0x27a44ef857909de 0x152c2e9848b093a 0x199e0ba849f042a) (w 0xa542cd84350e7d 0x199e2e98667051a 0x80428c877d0b61 0x1bfc2c0420189de)) (q (w 0x90c33382008dff 0x27a44ef85790b06 0x127c2a582150916 0x174c24e889b092a) (w 0x199e18385b08403 0x8043b6877d8a32 0x122c4f489df0af2 0x212c24f854b042a))))) (q (q (q (q (w 0x8062e9849d1136 0x15e4100877d0ed5 0xcbc24589e913be 0x226c24f854b042a) (w 0x223a100c5d3093a 0x8023bec35b07d2 0x85424589e909a6 0x12742e9849f0a96)) (q (w 0x80624e85d311a2 0xf8a447c4d312b9 0x41c039489b8772 0x157a468c26b04ce) (w 0x24ae1ed852509e6 0xce24aec5d30b2d 0x8418449d38256 0xc842df49df803e))) (q (q (w 0x11d44e585a693d3 0x10924e5c7230d86 0x25be1b7858512de 0xcd619b80290669) (w 0xcde00f801d0a3d 0x147240ac8150f09 0x1bd228dc51b0042 0x14762b085a51156)) (q (w 0x1b524f5c3ef0f79 0x12c236ac55f0de6 0x74416f46f3825a 0x27be29a85ba93db) (w 0x1c7e390871f0b49 0x168a47dc8fb0b49 0x53c16f49f188be 0x27d6025825693e7)))) (q (q (q (w 0x19624fbc1cf05bd 0x17be115801b0bde 0x10922f6c5ed0009 0x204148827d12fe) (w 0xee42bd49f98476 0x117c3de49fb8aea 0x27f61f7841e8f7b 0x183e00d86bd0c1d)) (q (w 0x95a4ffc0fb04ad 0x9e2500c05305ea 0x169a501c20f041a 0x281e23a8a0585ea) (w 0x9a504c1f103a9 0x72c16f46138c26 0x143c28880229417 0x283e09282e0941b))) (q (q (w 0x1b8a38fc71f0e19 0x1c4432f46e38e42 0x139e27384588cbf 0x20da38fc71f0b11) (w 0x1cbc2df4a118522 0x285601083109427 0x75250bc1eb0471 0x276250cc16702d2)) (q (w 0x7640e049d98766 0x286e29288f28383 0x122f8c5f10009 0x17d400245f38be6) (w 0x17d6306801a800b 0x6a305c60b0035 0x1864013401b8c22 0x9e30d80268c1b)))))) (q (q (q (q (q (w 0x51a308c63d028d 0x18fc0a346198c82 0xd163428344828f 0x16021fcc69907f1) (w 0x1c042c0461b8e06 0x18fe38285808c7b 0x1aba2c0c7070b01 0x1b1c1a246418d8e)) (q (w 0x19e63418678868b 0x1aca30cc6830c31 0x1cac30846838e56 0x19de39086768c23) (w 0x51a342c7210d69 0x1c8437f41478e42 0x18f6388863c8d33 0x193a312c7190c49))) (q (q (w 0x1c6c30f464f8e32 0x194638d86508c3f 0x1b9a348c71b0d21 0x1c2431046af8e36) (w 0x189e38486268c43 0x17c2322c7090c89 0x1bc42fa45f18e12 0x1836378860c8beb)) (q (w 0x9a2f9c6bd0be5 0x1a0400240278d7a 0x6e340801a800b 0x131a340c211142d) (w 0xd8420846b382be 0x5aa35ac399072a 0x1af6135826903ee 0x58442f46c780ce)))) (q (q (q (w 0x1b1e00386c68dcf 0x32378c0970509 0x1c0625f86ff8982 0x1f8a381c14d04cd) (w 0x4a404e47058a4a 0x129401584a08e0f 0x129601484a88943 0x1fb22abc3cf0aae)) (q (w 0x1312384c4ff09ea 0x494070471189ea 0x1c6e27a87f28e33 0x23fc3c24721898a) (w 0x217e18c87848e57 0x27a50bc72b0f2d 0x13d43c74a1d8252 0xa6414b8736943f))) (q (q (w 0x1d4c150873a9443 0x2042124a219442 0x28960e384ec9447 0x1dba513c24304f1) (w 0x1082514c757053a 0x18c44074a2b87de 0x101c34f86b68c63 0x4cc07580f3089e)) (q (w 0x12bc465860d0c76 0x28b61f4845b095a 0x1cba31bc6370265 0x28b43a24a2f8c7a) (w 0x15c4b84a318e8e 0x28d634c870c9467 0x11b451bc35d0809 0x28ee11e86989473))))) (q (q (q (q (w 0x132c51ec4ef0b59 0x4cc2fa863a947f 0x4cc47780889483 0x23be08780c9019a) (w 0x16b251fc35b147d 0x28bc47f4a438776 0x189e3138616948b 0x33a523c2af0b31)) (q (w 0x2926087803901d6 0x33c11f85f10c65 0x292e21081130d32 0x96a318c631019d) (w 0x28ec38644038806 0x1d743ef829d0b12 0x1a14525844e949b 0x293e310860a9497))) (q (q (w 0x2092528c5bf0f71 0xabc2cd4a53819a 0x1cfc52bc43b14ab 0x166c157873e94b3) (w 0x297605284ae94b7 0x185252fc29d0b0d 0x1eca530c31d0636 0x14d44344a638a56)) (q (w 0x299618c827a90d3 0xa3c0ba8989144d 0x101a533c8ff0632 0x258a534c05708b6) (w 0x234c4b149a99352 0x298c2dd48d38a56 0x29b6186860694d7 0x2042537c3db0fd9)))) (q (q (q (w 0x29c61fb83f50196 0x576174815d04a9 0x12b2539c0910509 0x29de22e8a7587ae) (w 0x29e60b981711021 0x96253dc3f50d31 0x231c32e84c91332 0x13bc17385b694fb)) (q (w 0x8f40b084c704aa 0x1c3432e88c7053a 0x29f22dbc29d0b0e 0x10bc3da4a7f82c2) (w 0x2a060b0823d14fa 0x2a0414688a50f69 0x1cb44f745b78b6e 0x165a2dbc5b71503))) (q (q (w 0x16dc3db4a83885e 0x16fa2dbc7b90942 0x16dc3ab4a85863a 0x2a1e51485868b6f) (w 0x1ec4544c50d0b59 0xa3453e872d14d6 0x58411e842f0b36 0x1bb253ec7b70f6a)) (q (w 0x952376c50b0036 0x58414e865d1182 0x203c1d686089183 0x23043db4a8b8992) (w 0xa7411e85870e1a 0x12842db875714fa 0xfdc2f845b78f72 0x16de2db876e9183)))))))) (q (q (q (q (q (q (q (w 0x29f634c83e90f51 0x1cbc366899b098d 0x1cbc32f89d105ce 0x116c4b4499b82c2) (w 0x10d43a0896987d2 0x266c146829b0b36 0x29d24cdc72f0d3e 0xfb42f44a8d88da)) (q (w 0x266c3d64a8f87d6 0x1f7c1f4863c9337 0x1cbc11e899b0f8a 0x15c446891a8fbf) (w 0x223452d8a16911b 0x22324cdc59b051a 0x1a74518488d8536 0x5844cd8435111a))) (q (q (w 0x113c16282568d3b 0x1a6c35286830cca 0x8f414d80571236 0x1a72162c45b07d2) (w 0xb043d483e908b6 0x16fc18d831d047a 0x1edc3ef87ad0f6a 0xc741628a2c8d3b)) (q (w 0x1322162c5bf0636 0x1a9612c84018802 0x160c11e8161149a 0x1624386865d118e) (w 0x21f436282c5053a 0x1ea42c4870b0e2a 0x572162c757053a 0x1f7e14e815d847a)))) (q (q (q (w 0x2236238846d0c11 0x12843ab82c50d39 0x1cd2162c7b90b6e 0xb143d745b78cf2) (w 0x118e2318a36858b 0x276a162c2c50edd 0xeec1b080230692 0x1c6233cc1fb082e)) (q (w 0x8c4268459008a 0x16b40fd8679020e 0xf2c4ec46798b62 0x1ea416086788d3b) (w 0x132a162c2c50f6e 0xa743da473582c2 0x265c29f8a8a9337 0xf642af49db82c2))) (q (q (w 0x3c1c04a2d8a02 0x95c07682ce9463 0xbac02c8256949b 0x20439b4a8b847a) (w 0x2a4e1f384209523 0x2a5639f843514b5 0x1eca4e2c0571389 0x205c54bc7b10a4e)) (q (w 0x8f44404a998a32 0x16c4173875709de 0x58451f4a9b8b5a 0x25ac05e4a3f8d9a) (w 0x132c08381050d92 0x16c42d684ef1532 0x1cbc2dd816106b6 0x1eac00a83e7147e))))) (q (q (q (q (w 0x25ae3c2873f152a 0x25aa51fc6c112c5 0x2a6c146828f0536 0x232c256496b8eae) (w 0xfac1aa84049533 0x5843528a3a86ab 0x1c3432e88c7047a 0x25ac3ab87b50b12)) (q (w 0x81410681989537 0x2a7e249802e953b 0x2a8654d896b1335 0x2a6c5508a290ec9) (w 0x10d452a496b92d6 0x2a861f387d69537 0xb16162896b0f71 0x3424b5c72d0b7d))) (q (q (w 0x18ce2f881130c66 0x216a551c14f03a5 0x17b2330c6611072 0x1eda552c3eb07da) (w 0x14d43f142c5858a 0x181c1aa85ec954f 0xb16162876e86ab 0x2a643098355101d)) (q (w 0x95c0ab805106ab 0xbb44e88a8b02ba 0x1a7c18d831d047a 0x1c7443e87230cbe) (w 0x11bc4d587270d8a 0xffc3014aa99336 0x22ac32e89ab04ae 0x8f4176870d0e16)))) (q (q (q (w 0x1f9c14e8587053a 0x24144d54aa99552 0x2aa43af876508de 0x2aa632f86e68ecb) (w 0x100431e4aab8e46 0xbb40b0825b0d9a 0x26ac391865f047a 0x58c1aa440188de)) (q (w 0x95c028887d02b6 0xc7411e89d11516 0x56c55243558636 0x15c48d825b155b) (w 0x184c40786730546 0xd542c1823d1532 0x197c43e86c50802 0x1c8c38e87270d3e))) (q (q (w 0xc74176846f1356 0x2392151c31b0632 0x210430d435591ee 0x1d9415187ae8803) (w 0x14420342a3858a 0x55c552467387da 0x16fa3b2c25b080e 0x26ac38e88f790fa)) (q (w 0x196a558c46f155f 0x21ce0ae81dd10e6 0x1cba559c5090c0d 0x2ade2df8ab59552) (w 0xb141518ab10f5d 0x4cc25842a38f72 0x21143ef48cb9196 0x18e4465880e8fbf)))))) (q (q (q (q (q (w 0xfe2465c72f0d86 0x342001c0010006 0x95c2fa80330c6a 0x232a1fcc23d02ba) (w 0x1c3432e815d0c12 0xe421048cb8b12 0xc74465403987e6 0x239440748cb8636)) (q (w 0xc6c18e8ab98c12 0x11cc50385090e5e 0x2aa417685a51356 0xf4c2584aa99556) (w 0x18e631c880f0266 0x266e162899b1551 0x1692555c16104b5 0x296442f4abb9016))) (q (q (w 0x2aa44cd87a90536 0x2224cdc2a3058a 0x226212841f007a 0x1d5a52cc47314e9) (w 0x293c02e499b9336 0x21ce11e8872949f 0x237650388dd1401 0x1c7432f86751499)) (q (w 0x2ba33aca070e46 0x44c086805d001e 0x182c01983f90c42 0x197c33b8257059e) (w 0x16fc397872d0c56 0x26ac2d2847310e6 0x19d2057c23d05da 0x2be057823d05da)))) (q (q (q (w 0x58412d803300b9 0x11cc0ee860b0c42 0xbb44d58a070b4a 0xb3c16688ab047a) (w 0x1cbc396865f0cee 0xbb455b829b0b7e 0xb144cd8757047a 0x17d435c40338546)) (q (w 0x1eba151c47b03bb 0x2aba019c7b90066 0x3cc31b42c588be 0xfe654c84af0c26) (w 0x1ef223dc45f0f59 0x18f4391462b88de 0x203c28386088c6f 0xf8a33ac31d0636))) (q (q (w 0x14242d243b18762 0x18523dec2ef0d73 0x12b454c82ef0752 0xc6c18e85a70b46) (w 0xcc3b748738b7e 0x266e1218a648067 0x203a526c5090d65 0x1f7a532c31d0636)) (q (w 0x12c4b847df853a 0x1c3432e897094eb 0x8f4175892092e3 0x27fe17589fe9243) (w 0x27fa4b8c97114bd 0x205c2da49ff847a 0x27fc1fc82569553 0xc6c18e823d05d6))))) (q (q (q (q (w 0x1140384aaf8b7e 0x6141414ab781fe 0x2afe1cc800c957b 0xc742dd88e513b5) (w 0x197449088c70fbe 0x16fc48f829d0e1a 0x12c41d384ae8fbf 0x2394306863b0266)) (q (w 0x19743628aaf1196 0x297c3868715118a 0x16fc14e831b063a 0x12bc54c89b28267) (w 0x4ce3ef8132874f 0x1d5a306c12508b1 0x3c1be41338266 0x4ce09987b48c77))) (q (q (w 0x1eba3efc0c9089d 0x206c3da41338266 0x3dc25841338266 0x105a465c3db12c6) (w 0xf6c518835114ea 0xa6c397868b0cbe 0x1f7e23087de923f 0xd82490c5d914c5)) (q (w 0x24842dd4347868e 0x276e17385b49243 0x247a518c12f0c29 0x176449087b3047a) (w 0x4ca48fc0330266 0x30a490c0331242 0xfbc31e46f38de6 0x13c43d84a5f8f56)))) (q (q (q (w 0x5844ed825a94eb 0x157c37984ef0096 0xabc295801507b6 0x1e12379c43b0cbe) (w 0x8f439f86f314ce 0x1ccc36287310df2 0x24842ec872f0f66 0x1edc0998033123e)) (q (w 0x197c51987a88de7 0xa6c3d986d90e5e 0x223431c491f847a 0xc740ae8a8b12c6) (w 0x64c46b49218636 0x2a9434c41938ac6 0xf5440788d702e2 0xc6c490852b0326))) (q (q (w 0x267a0c9c23d063a 0xb3a490c091086a 0x18e42da810d05ce 0x157c446822909de) (w 0xf6c4b184b10ac6 0x8f40ae8a8b0a56 0x1cb433b872f0cbe 0x1ccc36287310df2)) (q (w 0xe04173840282bb 0x65c0ca84ef0b6a 0xf6c4b185630abe 0x8f40c9815d0a56) (w 0x2614345865f0e5a 0x1b1439886f90e5e 0x29ac3d987a90e66 0x107a0aec5d9123e))))))) (q (q (q (q (q (q (w 0x5743db419387ce 0x1d5c09980330de6 0x16942398ab28067 0x57617689ab140e) (w 0x1a1a0cac2ed11e1 0x12c555419791ea 0x117c4d542298826 0x26ac4d084ac8807)) (q (w 0x19d2379c45f0c73 0x8f444085090a7a 0xfc420f467585da 0xa6c46e867491e3) (w 0x2ad42dd4675847a 0x2ba33ac29b0cea 0xb142df872d1156 0x2be1fd829b0cea))) (q (q (w 0x14f41b686db11c9 0x13244cc825a858b 0x57439186cd0cbe 0x10ec0b082c50c26) (w 0x8f418e831b0e7e 0x10ec114415d85da 0x16fc397865f0e7e 0xbb411e80af02ba)) (q (w 0x2442057c0330266 0xfe43b241338536 0x1b140998a9914ca 0x1c9c34f865f10fa) (w 0x11bc4d587230e3a 0x8f418e831b0f52 0x2ac43d4413385da 0x1d5c01980af0266)))) (q (q (q (w 0xd9c47840338f5e 0x4ce01987b8815f 0x1dba0aec19706f5 0xecc1b041338266) (w 0x5c426741978692 0x13fc4a384c68453 0x14142d2434991ae 0x296430343f985de)) (q (w 0x28c233ac6c31396 0x258c52c84b108ea 0xbc42d346db87b6 0x1cd23b2c4750e4f) (w 0x8b239ac35d0a02 0x23760cf819b0406 0x16f2478c35b1251 0x157a299c31b0a66))) (q (q (w 0x20e430d49118df2 0x24a4471894a923f 0x1234244802e928f 0x267e0b089bc9333) (w 0xc224d0c98511e5 0xedc1f249bd83f6 0x176c20c84bd0792 0x224e449863e9463)) (q (w 0x26e22ffc3e70bfd 0x70a298c53106d6 0x16c20edc13f03b6 0xfa422749b98bba) (w 0x299e1a884109467 0x21be21583cd10dd 0x2a2e13d820b04f9 0x101a54cc1210135))))) (q (q (q (q (w 0xbb423282571116 0x80c07e85ee9117 0x16942b081e50756 0x131446b83490b46) (w 0x261445586f9098e 0x1cbc39687310d9a 0xa0a1a4c52b09fe 0xd242dd4aab8552)) (q (w 0x8fc34c43498a56 0x1ae617986b8955f 0x1312411c15b1045 0xca416f491f923e) (w 0x4140838a309563 0x12f408f81349463 0x28c401183b91567 0x28c62d685b103f6))) (q (q (w 0x131237ac8c70de9 0x86c5044ab594ce 0x161a504c2e105c6 0xb92560c55f10f2) (w 0x19a2561c2e103de 0x1b342624ac58d32 0x15c3518408958f 0x36422c46a387ce)) (q (w 0x29a61f48a689593 0xc0418183bb0045 0x19e4565c5b10b5a 0xc141838022959b) (w 0xdc41b98810959f 0x1344474837e95a3 0x1342474c36f001e 0x2b562118ad39386)))) (q (q (q (w 0x2b5e00f801d0a41 0x131a56cc06d04d1 0x10b42094adb82c6 0x2b7e1e5845895bb) (w 0x20b64b6882d1235 0xd74570c3571049 0x134403f8a7895c7 0x1a8e1ad86a295cb)) (q (w 0x10d4573c2b70b35 0x2bae0b0885a95d3 0x19860b0866104b1 0x13bc11383d11361) (w 0x13140ce8381099e 0x231c325868d1082 0x5d451386690cda 0x2a3c3218164833b))) (q (q (w 0xa740b086ca8c87 0x2bb609884b29363 0x1692577c3ef1011 0x3e44ad4af1920a) (w 0x14944514af381fa 0x17d433e82f695eb 0x2bde043842085ef 0x169a57cc67104f9)) (q (w 0xcfc1c54afb920a 0x1c7a57ec3c50717 0xdbc4ea4aff89ea 0xbe42fa867c9603) (w 0x19f61d585a285f3 0x2c0e0ba836f13f1 0x20b2330c0570cc1 0x134c15c482d87d2)))))) (q (q (q (q (q (w 0x46e08d80a0960b 0x2c1e0e7832b05c9 0xb92584c2230675 0xf6c2b14b0b839e) (w 0xfa42328406961b 0x2c4623285a6961f 0x2a4a589c2ff04d9 0xfb434c4b158102)) (q (w 0x5bc1454b17848e 0x2c6e10f81869633 0x259258ec1110b7d 0xca42e54b1f88de) (w 0x2c8e1a984c89643 0x972592c5350b79 0xa2a12ec2f500a6 0x11ac2d34b278132))) (q (q (w 0xd6c4488aea9653 0x2bae090809c9123 0x2242595c5cf0b95 0x2cb61f3889180ae) (w 0x2cbe0ad823f04b1 0x57c0acc1591049 0x5cc54e84ce82bf 0x131c3598158953b)) (q (w 0xdc41c7834482b3 0xd5c411434590ca 0x17442d6438f86ba 0x9b4159816a8d67) (w 0x8ec450482384d2 0x40407042938526 0x2cc60fa82389143 0x1c4a599ca350b09)))) (q (q (q (w 0xeec1b049119222 0x2cde383828a966b 0x26d459cc5250ef1 0x2cee3bd877306de) (w 0x12ba59ec10700e1 0x11b42564b3f88e2 0x8ec4ea43d987b2 0x161c42389289683)) (q (w 0xf4c07a86149687 0xf4e52c84ad095e 0x1462333c667102d 0x2d162d885ad0606) (w 0x113408a80f10c61 0xfd4460463188aa 0x2d1e21784109183 0x14f41f883f315c9))) (q (q (w 0x23d440c841f084a 0xbf40114ae590ba 0x2d2613382fd85f6 0x2c6e1438b1b0509) (w 0xb7a5a5c4f109bd 0xab42cc4b4d85fe 0x191c0be4b4f89a6 0x1b42094027804e)) (q (w 0x30402180a082fb 0x21f445d40a18186 0xfbc51785be8c8f 0x28be1a58b349177) (w 0xd825a8c8c70d51 0x11bc4874b538696 0x2d5e37a84c496ab 0xf6c1ad8b598abe))))) (q (q (q (q (w 0x2d7606f845896b7 0x24325afc3e7136d 0x211c55a490d89fe 0x2d8e27a84c696c3) (w 0x16125b2c0df05c5 0x13c433f486d90da 0x6a41424b678a4a 0x17442d84b698516)) (q (w 0xd361a6837496d7 0x23425b6c12f095d 0x25625b7c26b0086 0x15c4a94b7189e2) (w 0x23d443e88bc96e7 0x2dd603f8420917b 0x22d25bbc14f05c9 0x2b943434b7980ee))) (q (q (w 0xca4142468786de 0x28de23b8a3695cb 0x10825bdc4790b4d 0x3825bec5bf022e) (w 0x8ec12b4b7f800e 0x20dc4bf8a229703 0x2e0e281860692ff 0x99a5c2c14902d5)) (q (w 0x131c5c3c2e702aa 0x12ca5c4c4f5125e 0x1702259c3af0752 0x240384b8b930e) (w 0x284611d8a10971b 0x25625c7c8c70989 0x82c2674b9182aa 0x2432105c53f0b7a)))) (q (q (q (w 0xa0a5c9c35b08de 0x1b41364b958302 0x2e661738af0972f 0x5aa5cdc2ff0b69) (w 0xf9c4064b9d8296 0x1b7e57c86de973f 0x9aa57cc2ed0b49 0x2e8e0368ba18562)) (q (w 0x2e9602b829104ad 0x23445b780071635 0x244153828696df 0x109443585be974f) (w 0x2ea6194828290d7 0x1a625d5c88512c9 0x90c13e4bad8486 0x2bae0238aea975f))) (q (q (w 0x2a8a54cc0471531 0x14944db4aa38432 0xce2dc8032936f 0x292a445c23d1115) (w 0xb42a94a4b87de 0x13e456d45518aa2 0xce126803289f3 0x19822a9c3e91115)) (q (w 0x88401746618536 0x2ec619889e49117 0x245a5d9c2230aa9 0xdbc1ad83db02ba) (w 0x153c2e5415d87ce 0x53c0c34bb5865e 0xc425dbc2ad05ca 0x60c1414bb9820e))))))))) (q (q (q (q (q (q (q (q (w 0xfac0ad88269777 0x1efc23287d8904f 0x2ce43bd462b8c56 0x1dec4e387709673) (w 0x2efe27f87b2977b 0x11c0704bc18b46 0x2f1631b85a29787 0x11bc27f8bc787ce)) (q (w 0x1ebc3d987a90f56 0x1db4121876a9793 0x2f361218bc49797 0x19fa5e7c3e71215) (w 0x2f4e1ad8bd186de 0x109a33fc5350cfd 0x2452213c5bf022e 0x12543ba49a5934a))) (q (q (w 0x2f561f383e90ee6 0x25da5ebc3490ef5 0x2540064bd988de 0x2f6e0328048812b) (w 0x4d25eec0d905c5 0x4845e141358206 0x2f7e004809c9787 0xdbc50d89c30849)) (q (w 0x210439886d89387 0x199e33385ac97c3 0x2f8e260821b03a5 0x2f962a184ed0b96) (w 0x235a5f1cbe309d9 0x133a5c5c52b1716 0x17062e08be7930e 0x19ea5f4c361082d)))) (q (q (q (w 0x45c0f080f90c26 0x66412a8259078e 0x134413c827d153a 0x20843008665099e) (w 0x132436486d310ba 0x786147817502c2 0x26a33dc12b141d 0x11bc48a4a0f8086)) (q (w 0x2fae42e8934953b 0xa2a5f6c3bb082d 0x243a5f7c5cb1116 0x126c0174bf189ea) (w 0x2fd61558a7297e7 0x325fbc1f702d9 0x14342764bf982ce 0x131c0f4825497f7))) (q (q (w 0x3640114bfd82c6 0x2ffe16f82e10396 0xba600c1e905ed 0x2142601c5450a8e) (w 0x2d12428c92f09ea 0xaec1364c058bba 0x173c5a242bb84ce 0x30261808022980f)) (q (w 0x48c0714c0b8606 0x13bc4a14c0d85c6 0x16c430e85ac981f 0x304e0b382669823) (w 0x305629a85fb127d 0x92c17882ef1049 0xb5616a82d10492 0x1cfc14cc2990f09))))) (q (q (q (q (w 0x282e1808a0a982f 0x260a350c4d70d41 0x7f24c1c3e908b6 0xba60cc56f0ad2) (w 0x306e4f385cb0a92 0x3076276815303a5 0x27c260fc3e713a9 0x740b54c219156)) (q (w 0x30964688c2380e6 0x182a613c2a51775 0x4ac42746458c8a 0x8542bc484f879e) (w 0xc94193802e9853 0x2c9e1988b269857 0x15c3cb85530f6d 0x105c05984108aa7))) (q (q (w 0x127c0c182888167 0x30be198802e985b 0x1042618c1830515 0x152c5954c338696) (w 0x18be31780ce986b 0x2fba61bc9e50b95 0x75261cc02f065e 0x494172867b03de)) (q (w 0x30ee04682be83df 0x294a61ec5cf1821 0x10c40be4a538192 0x310602580c2987f) (w 0x1f2a621c24b0c05 0x31164b2840507d2 0x12c422c84504ad 0x276422c4c47882e)))) (q (q (q (w 0x209c2024c4995be 0x209e42d8673081a 0xd6c46388851262 0x312e1db84bc9263) (w 0x31360b98539099d 0x313e18a8317101d 0xb92438c871099d 0x2f72628c1270242)) (q (w 0xc0c0114bdd85fa 0x315623787ae98a7 0x16d262bc5a30f52 0x238c2624c599816) (w 0x286a62dc5bf11c7 0x1ffc3ea87f117c2 0x17060ba85c098bb 0x1dfc0f0c23b03c1))) (q (q (w 0x19fa62fc7670f26 0x1fe43f687d106de 0x1bd4495467f8e12 0x1bd63f587f30e42) (w 0x1b62630c2b304cd 0x1c2433f86f511c6 0x317662e87f698c7 0x3172632c2b31825)) (q (w 0x5d460a4c5d98c6 0x120c2608c5c98c7 0x16d424c83510926 0x1fba62ecadf05b2) (w 0x1b3446285850e22 0x1c82633c5bf0e5e 0x1ff43ff8585108e 0x1fbc38887fa8ffb)))))) (q (q (q (q (q (w 0x16d41a884c10b0a 0x16fc39786cd118a 0xd4424c87fd0626 0x2b7c16c85b50982) (w 0x1c845a8842498d3 0x31ae3ff87d706de 0x1c443bc81610ec1 0x253c3f84c6d8992)) (q (w 0x1b344c28c6d0faa 0x1dc63585bf0e5e 0x15e42c8828704ce 0xac189833b046e) (w 0x31b24a7c4d3005a 0x253a509ca130d9a 0x2b7c16c85b502a2 0x253e24983cf0982))) (q (q (w 0xdbc3888beb0d91 0x1fcc3ff87d70f2a 0x5344a74beb8ed2 0xd8401083b70932) (w 0x3174005835118d2 0xac24c8338929f 0x1e624a7c94f005a 0x1f4262ec79b07ce)) (q (w 0x1fc2634c7c307ce 0x8f44764c6b9252 0x31be38484c491db 0x31ae6378c6b0fed) (w 0xce2637c0ff01c1 0x1e12638c02b005a 0x21f45284c738486 0x31d660b858694a3)))) (q (q (q (w 0x1c243f884f10fed 0x1cbc3668c6a98ef 0x7c1b04c6b8b7e 0x2c0038c4901c2) (w 0x270a070c4c10052 0x2c0c3e849c38102 0x2c0e3b187910e96 0x1fdc3a689c30f25)) (q (w 0xba63cc7f10faa 0x3864a7812b01c2 0x1edc1a88c670f71 0x4ac017832b0626) (w 0x312416c85b5129e 0x16443814c6781c2 0x15e41db836098f7 0x31f463284d698fb))) (q (q (w 0x1ee263dc00b18f6 0x1ee2509cc5f1426 0x238a62dc70918b6 0x1fc43fb85bf09e2) (w 0x284c2698c5b0ffe 0xc4c1a88c6718f6 0xb0419282150446 0xcac62482d90b6a)) (q (w 0x3844a7812b005e 0x8418740e18982 0x1c843ff494f803e 0x1c6c5aa87ea8e43) (w 0x169238dc7c90ffe 0xd2c00647098e12 0x1146374a1392fa 0x3860708a1298b7))))) (q (q (q (q (w 0x286a509c36f183d 0x1c843eb86c910ba 0x1ed2390c7f30ff2 0x29443854c1f9006) (w 0x20a2633c58714a3 0x211c3884c6f82ea 0x37c0064c7b8b0a 0xf8a63fc45918fb)) (q (w 0xac41344c81876e 0x15e42c785e09907 0x14d43f84c819902 0x321e023809c990b) (w 0x322625a84b70af1 0x32645c0970019 0x1bd43fc4c8d80ce 0x15e426a46f58ffe))) (q (q (w 0xb41994c8f8bc2 0x2c9659287b09923 0x324e3d58a1b0f65 0x31743cd896d0e79) (w 0x1d044e187c2992b 0x270e3e087bb0f0e 0x26d231dc36f0c75 0x1f5c1b783e70a4a)) (q (w 0x1d2264bc7f30ff2 0x18ee3b087cf0c76 0x326601783cb16b9 0x28961118a2517c5) (w 0x20bc5f1c0e1032e 0x2f8c09583390256 0x13b416e845897c7 0x3840cb884f1937)))) (q (q (q (w 0xbf413640e197c6 0x3276121891e97c7 0x1c3445585a70f6d 0x88c6144c9f8b0a) (w 0x3286024800c9853 0x3282651c2ed0edd 0x9aa652c1270246 0x286c3fb4ca7854e)) (q (w 0x9aa654c7f10faa 0xa9c0394cab854a 0xba656c26d04ce 0x31f41714caf8256) (w 0x32ce2608ca09963 0x7f2592c87d1649 0x1ec265ac21b042a 0x305c3264cb7922a))) (q (q (w 0x32e63fd87d506de 0x1e8c3cd836f0c99 0x172c2b782248c9b 0x54c01781510a96) (w 0x32dc3db47a38986 0x131265dc70d1156 0x46c05f4a1f943e 0x1ec208dc0c30d8e)) (q (w 0x21f465ec5bb0a6a 0x161c660c70b197f 0xbc55e800c9987 0x32ac0d18288957b) (w 0x1c62662c4d9054a 0xd8422c801f12fa 0x49462d4cc7832e 0x332e62484131993))))))) (q (q (q (q (q (q (w 0x2f2a666c3190f0d 0x17a433a4bcb93c6 0x19345fe80af02f2 0x1e943ce87830eda) (w 0x1eda326cbcb0f36 0x1932667c2d31946 0x2f2c66787831002 0x231c32e867711ea)) (q (w 0x1614386870b118a 0x110c4a78c830f6a 0x316c018828b0826 0x2a8c06287191786) (w 0x8424284950372 0x13b422c849b003e 0x65c1b0836309b2 0x19360708cc70a86))) (q (q (w 0x104a400c0650019 0x2a8c1454bc3991a 0x333e66484589547 0x10ac668c0970dfd) (w 0x335603386fe99a7 0xa2c1418c3b0019 0x8cc6448c809877 0x13b40e98413005a)) (q (w 0x183438c80071806 0xecc1b18459199e 0x13641b0801f0042 0x32326c64d198e) (w 0xbb41694c818086 0x2cae2a18b2a99af 0xb4266cc1330f2d 0x1e5c42f872b0b6e)))) (q (q (q (w 0x331427681b90f72 0x11c17389df1806 0x18342da80c50e32 0x7c1d98459199e) (w 0x331c3268b2b06c2 0x238c2dd40c581c2 0xd243d942d1952e 0x1e42326c7b70b6f)) (q (w 0x5a413348e38692 0x31606284d49657 0xa0c14582ab190d 0x202c57c4c878306) (w 0x321c0174cc5898a 0x1e844d5877a998f 0x336e2a7802e8f43 0x3376276802d03a5))) (q (q (w 0x320264acc950f05 0x2da65b48cdf8982 0x33862098197199d 0x338e48380fb1111) (w 0x1eea0b2c64502c9 0x1f8a322c7cd08de 0x245c3dd4ce59052 0xc5c0df881099cf)) (q (w 0xc5616782d3062a 0x1e22674c36f1269 0x70a675c78d11fa 0x82616982cf0412) (w 0x78e2b181e30abd 0x33b63a5896d0f21 0x33be22c849913b1 0x1f22678c2a504cd))))) (q (q (q (q (w 0x11bc3cc4aa19542 0x32679c7a50f3a 0x10e40be4cf5808e 0x14d443d88f299ef) (w 0xa0c058828a90f7 0x33ee651879699f3 0xad40394cfd8b4e 0x1f9267fc26d04ce)) (q (w 0x1f52680c7f708de 0x11bc3db46458c8a 0x1dea682c7af1a07 0x53435e4b039606) (w 0x3426154826b1a0f 0x253c1598ccf04d1 0x342e0cb836109ae 0x172c24d84991131))) (q (q (w 0x13fc6624d0d8ba6 0xd443cb87b30ede 0x3140708d0d1a16 0x17342d64cc58f6e) (w 0x316a662ccc5018a 0x333c62489d90056 0x316e64b87c893b3 0x2c6a64bc36f0fa1)) (q (w 0x10dc6704d0b9902 0x104a686c0c506c6 0x74c2764d0f999e 0x1c66e897c9a23) (w 0x18342ab87190952 0x84687842f08b2 0x33140cb8361003e 0x155e68680c506c6)))) (q (q (q (w 0x3442252c02d0949 0x1c4be802d0a8a 0x116430687190952 0x7c0108d0f085e) (w 0x33142ab8361032e 0x31668680c506c6 0x22d415481291579 0x155e10586148a8b)) (q (w 0x2af414582a70e0d 0x25264a487108e33 0x161255ec46f0f81 0x1ffc3ea87f110f6) (w 0x724006487b8ff6 0x331617e802305be 0x8cc16f8261035d 0x59c01781cd02fe))) (q (q (w 0x1834241800d19bb 0x13540cb84d90026 0x384209806702fa 0x1ec2686c363018a) (w 0x305c38f8d1189ea 0x323c0d382890f6a 0x21ec26c82e704c2 0x99c0d68c8e834f)) (q (w 0x124c1e78707034e 0x59c66e84c10932 0x136430683b709aa 0x343466283b30026) (w 0x5f4209806f00ce 0x3141b180e11736 0xd8c2098067001a 0x1ed44808224834f)))))) (q (q (q (q (q (w 0x9ac3fe8233051a 0x1304017815102a6 0x1364242800d02ce 0x18345cd835109aa) (w 0x103c0cb8b5d0906 0x3841b180c5034e 0x148c46487b48513 0x110c24a8c8f0ffa)) (q (w 0x9ac5d0828d035a 0x136437f8bf909b2 0xd845ae83b70512 0xd440d3840f032e) (w 0x69e0628b9b06c6 0x89c3908a970a39 0x31dc0a881af0cfe 0x2acc2ef84d718f2))) (q (q (w 0xb7c173826504c2 0x2e6c260802f039a 0x1c1c45a800d0026 0x183424083b70906) (w 0x3141a8819706c2 0x1bc070848519ee 0x69c21b841300ce 0x1c9438441ad86c6)) (q (w 0x31dc1738ab51072 0x54c3d182df18f2 0x15140068b9b0982 0x19c0be84950932) (w 0xb42144c60d0826 0x18ea168c6f518ee 0x18ee3a487610d0e 0x25243b38c630f25)))) (q (q (q (w 0xb7c17387ab0c76 0x1c1c45a8beb02a6 0x130416884d300ce 0x38420981970512) (w 0xd8c5cd81ad02fa 0x6b60d38351018a 0xdd42a28a990855 0x6b400642898926)) (q (w 0x3840cb84590512 0x104c033817d034e 0x53400641ad86c6 0x16540cb826b16ba) (w 0x3140d381ad081e 0x74417241a786c6 0xa260d18224835b 0xb464a58527116d))) (q (q (w 0x1d843c781610525 0x31fa1bac7ef0ef2 0xdd22a2c0c50d3a 0x8940c28c5f1292) (w 0xb7c17383110462 0xd44418854b039a 0xdd667780d90582 0x12641ba8c35005d)) (q (w 0x3742a281a701c2 0xdd626a80c519de 0x7340bf82330449 0xdd424c802f0a96) (w 0x38467780dd09aa 0x16ea0bfc545018a 0x33042c24375952e 0x5fc3dc87b50a8b))))) (q (q (q (q (w 0x115e22b89c882ff 0x38431dc4c118fe 0x5fe0bf867f818a 0x1b4c11d828f113d) (w 0x31fc0a982de8d0f 0x19fc06280e10d3a 0x36450a83608deb 0x69c37a869d08b2)) (q (w 0x279a0d3c67f018a 0x2f8447947098ba6 0x1f3c3f68a970e43 0x13c464b47a38fe6) (w 0x1b344c2894d098a 0x1ff654b85bb0e5e 0x1f5c3fc836f16cd 0x1e8e1a887a30ffa))) (q (q (w 0x1fb454b86fb0b75 0x1bee3f987e314de 0x1bec3d984f105a1 0x14945ab85628ffb) (w 0x1fac3fc83db09e2 0x89411386fb0ffa 0x15443d18493005e 0x17642ed800d02a2)) (q (w 0xb6c0d385ad0b9a 0x1a745ae84590c1a 0x5fc06280e106a2 0x15e2062c6f50cfe) (w 0x1d5a070c3c9079e 0x245a0bfc785052e 0x1f043e781a787ce 0xa5e0c18224844f)))) (q (q (q (w 0x15462da835f1811 0x19fe3c389250e81 0x32f43eb8aa1122d 0x32f237ac87d11ea) (w 0x2cb43a446fb8e5e 0x1d843e787790f82 0x1ff61ba87b88f47 0x1e1a41ccabd0fc5)) (q (w 0x1ec243dc78d08de 0x121c017489f9926 0x10ec0be48b78906 0x3161a580c49203) (w 0x1e1a492c5351349 0x33fa4e4c75902ea 0xf6c3df4a6f85fa 0x2cb642f87b8957b))) (q (q (w 0xc424a6c94d0fdd 0x17c43294b5783ee 0xb8c10d81d496cf 0x5c43084ba185c2) (w 0x26d20abc157047e 0x195c11641718a6a 0x1b422146118c26 0x169a5f0c411082e)) (q (w 0xc7c3094beb85e6 0xbec06f8cac97f3 0x20a2604c01d1586 0x7c416f4c7f9082) (w 0x323e54b85bc83e3 0xf72649c4e705c5 0xdfe1be837f074a 0xf76176823d0599)))))))) (q (q (q (q (q (q (q (w 0xdfe2fb869706fd 0x322fbc06f082d 0x19c20b408d811a 0x325e0b08b628d2f) (w 0x2e2646388ab1711 0x3f41e18a6d0715 0x24bc42983ab03ca 0x1b344d28b630e22)) (q (w 0x1cb437188ab0e5e 0x141c262438b8b76 0x2bcc2d349a586ba 0x203c3048a6d88f2) (w 0x32b660085a695e7 0x24e423789cb10e6 0x2e760f68b9c998b 0x33761a8898d0189))) (q (q (w 0xef25bdc2f516f5 0x17745444cef872a 0x141c33e84c49a1b 0x33ba33ec8ab118e) (w 0x12fc0064d138a1e 0x345e1d784c49a2b 0x34660b9853f099d 0x346e28780c51a25)) (q (w 0x1c9a68ec2fd17fd 0x347e530872788f2 0x1d945304d218f3a 0x349656785b49a47) (w 0x282e5ff8a0b18a5 0x321dfc3bf0999 0xc4c5ff4c5380c2 0x40c2094d2785fa)))) (q (q (q (w 0x202e40589389a53 0x202a49cc507134a 0x1332405ca4d0a12 0xba695c53d06e6) (w 0xb94696c497039e 0x2532697c0df0926 0x14d41c585bb130e 0xbf4649438b8fde)) (q (w 0x72c0b481fc929b 0x344a4c3c2fb046a 0xea41c04c9387c2 0x2f7401143a98022) (w 0x344e18982e497bb 0xea2698c9190f8d 0x1814206850b00ae 0x22145c7868d0dd2))) (q (q (w 0xfb41f585f1151e 0x22240ad870d0e26 0x1dfc1ad895f0b0a 0x338c30743a98f8e) (w 0x1ba623787a887d7 0x261a484c9091a61 0x221441349878a22 0x1eba413c35b118e)) (q (w 0xc4c68e8cc51926 0x21f43628cdd0b7e 0x231446388ab0cfa 0x1614386870b0e2a) (w 0x324c6934b8f849a 0x231c43e8cdd0b7e 0x324e2c2870d0e16 0x2cfa5c7cb8f0f51))))) (q (q (q (q (w 0x1bac309860f163a 0x1fa4546850b0dca 0xb142dd8c930a7e 0x257c0f384db0ab2) (w 0x1b14385887d1212 0x2e3c3e385850e2a 0x2e3e1f08d1a967f 0x1c34455867d1a3d)) (q (w 0x16fc3cb87a90b0a 0x324e40d81d7058a 0x24642848a610f2d 0x161438688c70cfa) (w 0x206c16285bf0f52 0x2e3c649802301d2 0x33146904c93967e 0x22ac46389190a12))) (q (q (w 0x348a662c5bf0cfa 0x33143df87990f7a 0x19f443e86c50b7e 0x1c2c38a88c51156) (w 0xb1464985850e1a 0x2cfe3db8b3f049a 0x2a3c30182530811 0x1dbc5bd815b0c0e)) (q (w 0xd6c4af891903ce 0x231c33e88ab110a 0x1614386870b0f52 0x1bac54783ea9927) (w 0xea41d7850b0dca 0xd6c4af816302b6 0x324c3e389090efe 0x2cfc26d818d0ab2)))) (q (q (q (w 0x60c01743a989b2 0xea61d487b487d7 0xb742fb894d0189 0x261c68e8bdd0046) (w 0x65c5648a0c8dcb 0xdbc51146eb818a 0x1cfc3d587851213 0x2b0c2438cc6929b)) (q (w 0x169c15180e90046 0x11144a68bff05ce 0x120c5c784ab07f6 0x19f43b786b90626) (w 0x1c2c47a88ab0b7e 0x10b421c85850e1a 0x206c3db86eb0822 0xea426c8b8f0dca))) (q (q (w 0x13045ae8d148dd7 0xea426c86e5072a 0x4a45ed83108dcb 0x2b0c17084a51932) (w 0x130400680df1a5e 0xea425f85bf0626 0x1b9640d86eb0dca 0x283401182351911)) (q (w 0x1bae208841700de 0x337420b84bf16d1 0x231c2df8313142e 0xea426c85850e1a) (w 0xea63da881b0dca 0xe2c3fd46e58a8a 0xe2e22283a90dca 0x56c1c080a900b5)))))) (q (q (q (q (q (w 0x2a9400c83d70966 0x2224206850b07da 0x22141ad895f1232 0x231c38a86c50d1a) (w 0x22342c287130e1a 0x231c4af891903ce 0x1dda00cc5850e1a 0x1dca054c79d047a)) (q (w 0x13221c0c79b047a 0xd6c4638699155a 0x1abc00c87770152 0x15643cb8a650c3e) (w 0x16fc472870d0b42 0x662c2870b10fa 0x16b21d4c253120d 0xf5e1ca83bd0ada))) (q (q (w 0x3142df83131416 0x1614385887d0a1a 0x349426d801887db 0x34341eb87a90a1a) (w 0x661f6850d018a 0x16fc50b831316d1 0x12fc67780230602 0x41c2c2870b10fa)) (q (w 0x16d42d684170ada 0x136428680c50032 0x26443d887b50716 0x209c49986988033) (w 0x1ed2180c23d02b6 0x1c03940198032 0x197435286988717 0x312420b43d7918e)))) (q (q (q (w 0x14644eb810107db 0x12ce2d88a890b5a 0x247213fc67104fd 0x8f4301461f8d36) (w 0x1a9610d82e08ce3 0x329a00cc0190f71 0x15a42da46e58096 0x9242f447fb8b62)) (q (w 0xd5c1fe86990496 0x2a3c62185e89037 0x17a43888344920f 0x11e4303830d1036) (w 0x92412588c7134a 0x14dc04243458d32 0x15e41d884ec88f3 0x206e01b805c8763))) (q (q (w 0xc0248ec9d70b59 0x24ce463885b02c6 0x25363e883490fa9 0x257e3e183490f8d) (w 0x40e081810504d1 0x2646385887d14d5 0x11f600d86bb08f9 0x1aee3788b950019)) (q (w 0x233a505c3490fc9 0x2e9c5398493092e 0x3642738bdc955b 0x26464c8858689cf) (w 0x1352564c1cb16c9 0x2adc62440198032 0x2da62098411167f 0x2f6e263838f0989))))) (q (q (q (q (w 0x105a5ffc82b0b61 0xeec1da8c43999e 0x16c42d682ff159e 0x146028838e876b) (w 0x14bc26782030ac1 0x622b0c8410df2 0x17c0064c89890a 0x324e1ca8be480bf)) (q (w 0x172a662c5cf0ccd 0xe546778c9b0ada 0x338e06285430046 0x64671898709b1) (w 0x74464c8abe9a1b 0x2f74583832d1936 0x7c00e80d91a3a 0x74600c85431a1a))) (q (q (w 0xd161f3834519e5 0xac425f805f04d5 0x326e260816900bf 0xc3c1ca8ccf1905) (w 0x331426c8c9b0046 0x191264dc1d10032 0x1c2c47a8c9f034e 0x32d417387a90b0a)) (q (w 0x19fa64fc49b005e 0x191443d83450486 0x32541738cb90b4e 0x309c0fe816f182e) (w 0x126c01781c7044a 0x5a411a8495193e 0x11140eb84d90932 0x1c3445581d10a86)))) (q (q (q (w 0x1c5438588f51042 0x33146448c9b0b0a 0x15b45f241fd8032 0x7f4011839519de) (w 0x7460e880c50032 0x309c0d1805f013d 0x8cc1d885c7044a 0x126c24a84eb005e)) (q (w 0x18c06b84590092 0x130424c84d9001a 0x12fc64480190a86 0x324c011405f83a2) (w 0x2c1c196882e813f 0x1eba0e8c0d91a3a 0x6ac13741fd895e 0x18c55f8cce84df))) (q (q (w 0xac413780be8c8b 0x42406b8d1484df 0x25bc03b826f0272 0x191424a87ab0936) (w 0x34c42d282e70982 0x13bc26c843f03a2 0x22ac463850f141a 0x17c24a85850e1a)) (q (w 0x17e00c8cc51912 0x150c375849517c1 0xe546718c4281af 0x31400c80d70042) (w 0x17c06284d90bee 0x283451785f681af 0x115a02fc05f01ae 0x72c27683971096))))))) (q (q (q (q (q (q (w 0x212c2e540d78a86 0x73c41841d18932 0x171c67180d905ca 0x642a181d101ae) (w 0x9be42d87c681af 0x1ea221fc1a70f8d 0x328c2d28509068a 0x1eac21f8cfd19e6)) (q (w 0x1c5445588f5092a 0x175c2c2870d0e16 0x17c00c84450b9e 0x71c649434581ae) (w 0x8cc2bc83b107c6 0x322424c849b005e 0x150c1a280d709b2 0x8404f43458032))) (q (q (w 0x71c60c409f803e 0x19140e382888c8b 0x19420b42898ade 0xbc00682890046) (w 0x171c26084bf19de 0xc2c26c84990936 0x150c2e7856d01ae 0xd14062805f0032)) (q (w 0xa26119802e80cb 0x150c26c83e30af2 0x126c2428499013e 0x19606b801900ca) (w 0x22ac3cb8ca30b49 0x16143db809f8e1a 0x19428684ef00be 0x17c4f3883080bf)))) (q (q (q (w 0x17e00c80650ad2 0x20e43d48a9d0f5d 0x22ac3db8065996e 0xc2e2c2870d01af) (w 0xd162c28d11013d 0x15a406285d717c2 0x1edc00c849500be 0x175c18580190b9e)) (q (w 0x15a602f80190b9e 0x231c1a28cdd17c1 0x125402f85850e1a 0x172a2b7c7b70032) (w 0x19fe2a58645865e 0x121402f856f0615 0x23cc3dd430b8032 0x1e6c62e89168adf))) (q (q (w 0x1dcc54689328dd7 0x1b1438687bb0f9a 0x1ea2417c5850e2a 0x231c3b784f91262) (w 0x1fea43dc5850e1a 0x18ca30ec9570c3a 0x1a640df804101e2 0xb9c11e82cd059e)) (q (w 0xc4c33b85b30ede 0x11fc27c81dc8b67 0x246407483ab0ee2 0x16cc2778519098a) (w 0x168441780af12de 0x1c2c47a870d118e 0x23d4375887b0b0a 0x18742e585850e16))))) (q (q (q (q (w 0x126424d82271132 0x23d402f8445092a 0xc2c25985850e16 0x6424280190ad2) (w 0x89e65d858683bb 0x180a185c8390fe1 0x134213bc4d104ee 0x2bf4271447f9026)) (q (w 0x181c0dc830d09c2 0xb9c07e81e505be 0x24bc27a8b630756 0x1edc2b4c9150e22) (w 0x231c45586e30f62 0x171c2c285b38e1a 0x17c00c84450b9e 0x22640e8405f83ba))) (q (q (w 0x17c24d849903ba 0xca460d405f8032 0x7762a585ca83a3 0x15a202fc05f0f69) (w 0x15a646388ab0dc6 0x1bf230ec32b1869 0x1f1c3ea879307ce 0x2eb43c846338f4a)) (q (w 0x49c06046eb98d2 0xa42aa46fd823a 0xeac68b47118056 0x20be0158c908ff7) (w 0x1eca41cc3370b69 0x21ee0aa87b116e2 0x2f1a498c01f0739 0x164028493388de)))) (q (q (q (w 0x90c200893480a3 0x11f607d847c8803 0x10224abc723196d 0x33343cc440988fa) (w 0x2b540b7828288fb 0x2a76004809a951b 0x259255fc35b18d9 0x672204c8850812)) (q (w 0x6760078319052a 0x320218cc351168d 0x13046848b1b097e 0x198408889b292cb) (w 0x12bc68c85bf1396 0x1b5c39686cd0afe 0x216c2fe82c50d82 0x202c49c835b104e))) (q (q (w 0x202e15489648bfb 0x10021b6c36d0c29 0x1efc3c6836f07ce 0x237a200c75f0f9a) (w 0x9a4133804b02aa 0x1b2442d461586b6 0x237e21e86ce904f 0x1ac249cc43d14a9)) (q (w 0x249c040829504fe 0xad421d811a84ff 0x34044bb411b80da 0x1ac64a6895f0692) (w 0x1f92493cc731791 0x236e3e887c311b6 0x1fa43ea815d0fed 0x1ecc1a487b882bb)))))) (q (q (q (q (q (w 0x25de1ad8c9c92cb 0x295645a80771519 0x1b5c28185010811 0xf9c1ad88f317a2) (w 0x7cc0fa826c8813 0x2a3664086bc83eb 0x3213fc17504fd 0x10dc20846978d2e)) (q (w 0x2a5c29287f295ab 0x146c062841095fb 0x2f464b287b6978f 0x10243fb852b0ffd) (w 0x1f0a204c7f70faa 0x247a5f2c7d1179e 0x17646084c1986b6 0x298c42f85c09837))) (q (q (w 0x17063dc87850eae 0x4f412186430c79 0x216c67584c503ce 0x133c34586cd06b6) (w 0x205439789850ade 0x1c843cd456f8a56 0x9343dc852b0ade 0x224c202456f831a)) (q (w 0x1da4330874e8e43 0x25c58d48158f02 0x31761ad87209887 0x1cfa200c4010f39) (w 0x77c26349c5938a 0x15fc41f826898d3 0x31b65b187b0907f 0x322621a82b70b39)))) (q (q (q (w 0x3fe02280ff00e5 0x25225f8cbf10f61 0x1d944394c9186b6 0x19ac45586c50e5e) (w 0x5d451386690cde 0x217c23787850eae 0x1fa450587ea8cdf 0x57621a815c9417)) (q (w 0x9fa649c2910e7d 0xaa42cc427f86de 0x257e4af87c8992b 0x476084811d0271) (w 0x167a64dc2b70b31 0x327e21e8c9d856e 0x2d6a651ccbf0e39 0x2a844434cb989e2))) (q (q (w 0x1ec2443c7d70fd6 0x1ea465dc7af1972 0x1ee454b8cbf8f66 0x1f2444387f8998b) (w 0x1bae375872c910f 0x2c5639f8b150f09 0x1cb4366830110b5 0x140428185bd0e5e)) (q (w 0x33f2180c52b16b6 0x5ec26746378c6e 0x203a29cc539199b 0x5dc2674cdd8a5a) (w 0x203c2f481778a5e 0x307a671c6090c0e 0x8f466b4ceb849a 0x2ab61538aac99af))))) (q (q (q (q (w 0x10420f7c02903dd 0xa46434ccb9996 0xd561b98354990f 0x8a518c4371461) (w 0x90c18a44e789ce 0x33ce2ee8c10862b 0x32ca57ec55915f9 0x4ac0f74cb3897e)) (q (w 0x310e0038c4283df 0x2b6a518c5db1461 0x1642034adb8a06 0x2b6c304888d1a03) (w 0x11c4203488d9472 0xdc44ea405980b2 0x19cc5ed4d0d87e2 0x17642698c9a9a2f))) (q (q (w 0x25e64bc87849937 0x1eac11e8a130f51 0x231c51e84c49a37 0x346e68d8796947b) (w 0xd6c0d38a3d0d51 0x32e62928cb8947b 0x1e520eec5d303b9 0x228268ec74f12da)) (q (w 0x15d2450c45912fa 0x327244dc57b1136 0x2f2c31b4c9d89a6 0x1dfc0ee846f1762) (w 0x18de3bb8bd5005e 0x168a5eacc730c79 0x13bc5aa4c5598aa 0xccc10a821b0762)))) (q (q (q (w 0x11bc5f885430b96 0x10062e987b70802 0xbc68fc32f03b9 0x126431b888f0802) (w 0x1dba200c5d30936 0x1cba200c4011836 0xf9c3dc872b17aa 0x29525eac7ab0c6f)) (q (w 0xaa43d583e706de 0x12944e9876f17aa 0x249c3db44018802 0x1a644ba883e924f) (w 0x108435488851156 0xbc19788b500ee 0x20fe15483e708de 0x33924bac4ff18a9))) (q (q (w 0x1c8c4c28c271016 0xcbc555816f12ea 0x1dbc41f802f0fca 0x249c3d5849b0932) (w 0x202c3f8483f8802 0x108435688411052 0x2aac45a816f00ee 0x1fdc1f3832f184e)) (q (w 0x20fc3ea877f005e 0x126c24c8401124e 0x173451e87aa9053 0x1bac53548299052) (w 0x20a43b7856f0ff2 0x15be68d87a90802 0x1ea420088290b81 0x1e122b7c56f1a36)))))))))) (q (q (q (q (q (w 0x1ee22e0c75718de 0x1aac39786eb94d6 0x22d403b83e70842 0x20a425289d30ede) (w 0x1ea42b787ab0802 0x10063da87971a36 0x6dc0d982130315 0x15be1218a448317)) (q (w 0x2dbc0aa86f5104d 0xaa449c8b4f1016 0x1ea424285df0c6e 0x193424287b88c6f) (w 0x228231bc7ab0c6e 0x2b3c4268667090e 0x1dbc31b85db0b62 0x238c3c946378f2e))) (q (q (w 0x209e38488308deb 0xa1414582ad030d 0xa145db828a9053 0x22865ec87ae907f) (w 0x238e3db87ab0f52 0x238c493c5d91689 0x2f6a471c5830802 0x1c8c366869f00b2)) (q (w 0x1ecc12084ff18ae 0xf9c47187af1792 0x25d63db87ab0f52 0x28f638080df160d) (w 0x2f4a4bac9750edd 0x1eac3d987b10a4a 0x2ffc27788e30f52 0x160c20085cd0b5a)))) (q (q (q (w 0x1b5450d497592ea 0x1e1236ac52507b6 0x1dc042816f12c2 0x1aac4c28a9311ae) (w 0x291609884ae810b 0xdc41b98085131d 0x1ee453183e7136a 0x238c3d987a912ea)) (q (w 0x20c2f840858f56 0x3464114860b101e 0x1cd444680591526 0x1a7c355898515b6) (w 0x26d41b883730d9a 0x2143ab898f07ce 0x1ee43d787b314c6 0x1ea447189750f56))) (q (q (w 0x2b0c0ea40598ede 0x21651e88308107 0xbf401180d91741 0x1fdc36a87f08e6b) (w 0x238e1ca82fc911b 0x139e5cd851309cd 0xbfc2738ac90019 0x11bc358888689cf)) (q (w 0xacc2cd844102ba 0x2d920aec95f1416 0x1ac65ce816b03ee 0x21f447a8a6b1a39) (w 0x9ac025895b0d36 0x2874024488787ce 0xcea4bac0df04c2 0x25d417084a50cf6))))) (q (q (q (q (w 0x1edc358846f110e 0x37c0ae880b0d42 0x282c2f1800d12be 0x16425f84c109ce) (w 0x199a0aec5830802 0x2140ae44e78b9a 0x2d720aec5830802 0x345464c812b08ae)) (q (w 0x12942c184010cf7 0x10040ae84c1104e 0x2e74537415d8b06 0x2e841718021003a) (w 0xc4c47b89508d43 0x129450c87b9169a 0x31840aa8b9b09de 0x160c200805905fe))) (q (q (w 0x7e45cd46b182ba 0x1a8406c8cff02d6 0x16417f897d0d62 0x1a860ae85830802) (w 0x1baa358c26505c5 0x168c38e888790fa 0x282c4af87b708de 0x574350895198ee)) (q (w 0xc4c3948c8e8d43 0x33fc0aa814b169a 0x1c5cd84ef066e 0x160c20082ff02ba) (w 0x25443dc86a100b2 0x17342d8414b82ba 0x126466346a185fe 0xca445a82e518a2)))) (w 0x3022394c5830802 0x309c39481d503da 0x7b62c184010652 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14757800630218742456355),(2,224854557343762),(12,139654621634779),(13,224855228514332),(19,23576045938032805247467550),(25,1008898684031033397),(28,188022327042067),(40,382843905034723349),(44,9187487475434773971124),(47,136355616989403),(50,1711496516295360637),(65,70729171052472615656767642),(66,140203504918715),(68,103373414358607431060406296),(70,873798943896707223),(74,968380583385489559),(79,1697959326180679788),(80,534854781291855223646099546248),(84,1008908583192756275),(87,22951944259),(89,117111142949015),(98,129758010237125),(107,1878139598783906004),(112,1153054011597381808),(127,116558635663509),(129,101167217778845),(141,616558824954601489610138919048),(142,67706893401418442776707220),(153,1144037462735388731),(154,88521290481813),(163,15384809760547429187619),(165,628948804444690272422882607191),(171,1860015785981059107),(172,107598382784731776127565842),(174,75264303249652037031985239),(175,2804202359321729925138),(178,22971509232241996432949276),(184,572015982387281990),(187,196820165058595),(190,118761551470745),(191,100066833408057),(197,70124486759215669169111176),(201,188022327517254),(202,1711436585461309493),(203,1663173),(206,633898142580525754092299296793),(211,22951944277),(214,1058450378587398298),(224,1342104578082299938),(232,9445881516147971907742),(237,1342130966160039973),(238,1148554810351927471),(240,4575098806944158621737),(241,1657386792661942317),(246,347129391227364548827861745370199877820578),(247,128655411134623),(248,1067457577909444781),(250,99517682000020),(254,193529079627808),(256,1148557009912471767),(260,6369414459848786694579663816376346),(261,210030746918959),(275,1135035757078741048),(276,196819963682851),(302,93091900048575592447320089),(311,1603420020037091364),(315,15238622938635363082263),(319,3210102798083458146329),(324,1085480771773603998),(329,544968543952085028),(331,71938096854073946102120617),(332,100063678767129),(337,29017651170518961221894172),(349,74961259975859206752632996),(354,1040463),(360,572019282331656240),(362,777464126407284140666438107162),(379,2804179850670448672796),(380,4575134837390646280220),(382,112162871140533),(384,38387564173821031915937845),(389,9298212978621948969053),(390,3187019),(394,6368941558291520307449680810426386),(396,136903627808837),(401,2877975834164675854366),(410,139650796044470),(411,131957302050973),(418,1053944579466698873),(419,13691838661),(420,8523849841),(422,1687751),(426,69824827506767),(438,2804224880069115625500),(442,210022828949631),(447,812122519236284851359880298504),(448,963872586918969395),(453,954852741670437013),(455,3136257270044453732370),(467,7748752016769568865132611423666200),(468,36573142359167619555549221),(472,5192893617573557370565296070721706),(474,1153060607526346933),(479,196819964010575),(489,871547570167853385694256136222),(491,15384967394231975297060),(492,1585329197751640141),(494,11585118262331840045098),(501,927842139895029918),(502,1053962723623387284),(508,1711436585461309485),(512,8265127751002246037624),(513,14020088499305101877301),(516,628949711139009895163767767125),(531,115465033918148490453106719),(543,1540369625253904471),(555,1058466322579964091),(561,1531273906789957709),(572,33551639489387188598398999),(573,119855156830301),(574,7822257256847622438975),(575,108201738862873071317139474),(591,17114521774),(592,139653010899158),(594,139653010866351),(601,1153060609002791125),(627,1148557009912422581),(636,195720250826797),(652,139104396091548),(653,138554573168874),(654,4612194985665668546608),(664,572019280922165327),(665,1720444884227678255),(668,196819762470959),(674,15704514681),(680,76473265913203121821540508),(681,76169189234391357053116441),(683,945894393560710356611623010332),(688,233653805088815),(692,15385440344215693123674),(695,69824491774007),(704,28991701042),(729,13909980067338711949402),(731,16107167869),(736,1612388733431980139),(756,213859441066002),(757,8121057348),(758,216058464321554),(759,2804125800877313556508),(760,218257487577106),(761,222655534088210),(762,220457182003228),(763,117111143178397),(764,4612194985665668808784),(765,24093122670),(766,314474552489432275184259506212),(767,544983389372350486),(768,3547433),(769,27716632626),(771,213310356422684),(772,216059135492124),(773,217708402933788),(774,14698496159),(775,222656205258780),(776,4132421980222996709406),(777,213860246470686),(778,846777897162809426),(779,217708537167902),(780,15975105570906134839331),(781,28454830130),(782,1148557009375158447),(783,15200531495736849113113),(784,3252501),(786,3186967),(787,153387106943006),(788,23576045938027306682605586),(789,1008926177526521949),(790,3514649),(791,14351828114618972332050),(792,7017939052736485233372188291481618),(793,124830888998110492875997308),(795,75263934292249815790600244),(796,4612122918174146912309),(797,1058466321975984315),(798,28253503538),(799,28723265586),(800,3514711),(801,25692736060538478311809058),(802,1153061708312797359),(803,227057674887247),(805,3481897),(806,16913399935),(807,3186987),(808,3219755),(814,3416373),(815,3449141),(816,382835108740407321),(818,3547445),(819,140754468823221),(821,3449143),(823,450660953870338232496284983352),(824,227054654545973),(825,1531274456545533971),(826,1891725157140799532),(827,3416379),(828,1153060607526346938),(829,1058466321506091170),(830,27985420365),(831,1153061708514123951),(832,16107577515),(833,3383643),(834,3416411),(835,13171222995747935125524),(837,3449161),(838,3481929),(839,104576031414278396456689707),(840,3219787),(843,959374485790040226),(844,27985068082),(846,15705137349),(847,3449173),(848,1148557009912029365),(849,26297272793357482698620953),(850,846779546028302490),(851,188572754477088),(853,3449175),(855,3219821),(856,6899897528569488949397),(857,140204713017569),(858,1058466323452567755),(860,208915598319661),(861,7932973754488771240105),(862,828761848514101396),(866,3514721),(867,959367887847751827),(869,66527701696548),(870,3449189),(871,1153058408301502617),(874,508966138702209111),(876,25636626545),(877,871547570758171723396947476505),(879,13245014476742516326422),(880,3383659),(881,3416427),(882,824258248618221589),(883,11363757331797856657449),(884,116556621946973),(885,25637667056),(886,37480832969676653955743772),(887,3187055),(888,968378385838825619),(889,4612122917624391098421),(890,1135039059707551798),(892,3481969),(893,28187639935),(894,7969853728537095381128),(895,15772172434),(896,1925266),(897,103366442524835),(898,1053965465691218016),(899,117657945956498),(900,1148554810351902895),(903,563016481458847800),(904,131957436268703),(908,4340945745117555885713743569731730),(909,9372081025208444158078),(911,563016481123041336),(912,414377900465750066),(915,1711436583582261277),(917,210018935758907),(922,70730241040197231972810914),(946,1711436584387567645),(958,59379802660949),(976,114856808138313647308800092),(977,70730056608781442732982378),(990,208915598368813),(1007,12765583798204147130397),(1021,23891517517),(1022,210023768522986),(1024,959373384130732181),(1025,100067638714425),(1026,846776796510625849),(1027,972895730301067417),(1028,66525956866098),(1029,1121525512113922216),(1030,563012082002993234),(1031,215509513912350),(1032,2877989338365145890834),(1033,2877989343313283760146),(1034,76773431130083796770791474),(1035,139104127639708),(1036,27716862022),(1037,10182981076687983411221),(1038,2809977),(1039,23892107372),(1040,3383607),(1041,9187325324954648723604),(1042,2804202360970796040210),(1043,1148554810352165051),(1044,9187334333253549310102),(1045,1139541013624758459),(1046,27808651550417786673471513),(1047,113812272791734),(1048,17114554542),(1049,414379000178327572),(1050,11437260579666835947561),(1051,93694961032856553415655449),(1052,1139542662825083037),(1053,136903627808916),(1054,103366643671194),(1055,75262642876032423065501846),(1056,3481959),(1057,2941239),(1058,4464382312605236477972),(1059,3088741),(1060,23892369444),(1061,140201558532283),(1062,140754468577483),(1063,1958079),(1064,563010433741979690),(1065,1630371791967707210),(1066,1630365194897940522),(1067,118761551470739),(1068,1148554809278136473),(1069,23891451940),(1070,3383655),(1071,100064081469499),(1072,1121528813937500376),(1073,1121496924677259414),(1074,188022327492687),(1075,188022595969103),(1076,69826169684018),(1077,572004986129989654),(1078,8120729636),(1079,118761685819542),(1080,66527835914278),(1081,7748821409414953153042148835680284),(1082,24025874511),(1083,1711436584387829820),(1084,3088753),(1085,131957100159097),(1086,3383679),(1087,25703686200),(1088,3984766966688788135977),(1089,1121523865061073065),(1090,3416405),(1091,27718041840),(1092,544986138151632964),(1093,131405465313438),(1094,76171182126787508365434967),(1095,1153058409979224233),(1096,382851051860336665),(1097,22884794418),(1098,1932090974889607188),(1099,824258248953872534),(1100,1148550412171329694),(1101,77380144857964064882147504),(1102,27918278712),(1103,196828689416406),(1104,123153691631701),(1105,495441042678890537),(1106,1153058408234655928),(1107,1121523864994226360),(1108,229256563753020),(1109,3416445),(1110,3121529),(1111,563016480049299512),(1112,118761551667395),(1113,20737310770),(1114,1121500773102297238),(1115,15101288622),(1116,1139515171880214682),(1117,572007186294095922),(1118,1860056470931521615),(1119,195721459277860),(1120,218259165700130),(1121,139650796011694),(1122,3449209),(1123,3416421),(1124,69827109437496),(1125,193521630584861),(1126,1153058408301519029),(1127,113262516822174),(1128,7822248249101095469202),(1129,69826572460124),(1130,1148521271623344282),(1131,196821105123366),(1132,196821105123398),(1133,4868332966699354083991942133678100),(1134,752757008528485587979675664392),(1135,1153058408905482393),(1136,139650796044455),(1137,8670956114574998724789),(1138,25636626511),(1139,1558296054712688666),(1140,391857150798118937),(1141,193521630584864),(1142,11585118262331840045082),(1143,27505239355246035083657239),(1144,195720653922389),(1145,24025874519),(1146,3383639),(1147,27717001278),(1148,69824827506750),(1149,210564866211900),(1150,1477242806694764612),(1151,210015244214327),(1152,136903493329049),(1153,8523817022),(1154,3121273),(1155,15238762551872810606626),(1156,188022327271449),(1157,59379802611794),(1158,68727060791364),(1159,68726725247061),(1160,1697919189308506192),(1161,1697907642758479892),(1162,208915598762076),(1163,22951944274),(1164,23891640405),(1165,12544200348022960726041),(1166,1153060609002545301),(1167,59379131383858),(1168,9187446923243293974664),(1169,508967238280945751),(1170,69827377848412),(1171,139104932995259),(1172,195720653922372),(1173,1657393389933256801),(1174,139104932995308),(1175,208915598762044),(1176,1053955576127045789),(1177,4612172460519297032242),(1178,196817279442985),(1179,14295400517),(1180,1153058408905498777),(1181,139104396083425),(1182,23891640397),(1183,196821105074214),(1184,1657386792527863856),(1185,1657386792662171745),(1186,1121499673590669476),(1187,69826572542020),(1188,68726657941564),(1189,210015244656747),(1190,1135039061855035478),(1191,138552223965370),(1193,59379332825108),(1194,4464382312605236363284),(1195,230913146331228),(1196,8121057316),(1197,1531274456680013844),(1198,1148554810352271576),(1199,1144052859925069908),(1200,1121496923871953046),(1201,193521630584924),(1202,17047617661),(1203,8892393620597372223599),(1204,186923487027285),(1205,27918327870),(1206,1540278906819895321),(1207,8120885270),(1208,4464364296557258154004),(1209,11363464596172608708628),(1211,486435494503604279),(1212,819702966440648729),(1213,188571747573815),(1214,1917075),(1215,26296719400042470801031193),(1216,196819963797539),(1217,4464548965035050205204),(1218,3449191),(1219,8892389092256921264297),(1220,3137847),(1221,196819963797545),(1222,23892697156),(1224,131949919150136),(1225,1153058408234393753),(1226,1076489516310028442),(1227,195720317935657),(1228,15101255854),(1229,11437553315291949621270),(1230,196820165550150),(1231,1603343596931948585),(1232,28253732951),(1233,563016481123303480),(1234,195721459048525),(1235,210564866080828),(1236,188573828259932),(1237,1711436584052023349),(1238,1711436585461702748),(1239,571989592027619350),(1240,66527701671977),(1241,2877899259225504448536),(1243,62129588330578),(1244,139104395993276),(1245,69826572378194),(1246,1067457028019355804),(1247,22951977047),(1248,69826572566598),(1249,72544183216991127257415764),(1250,1531307442364391477),(1251,195721459277909),(1252,954863187835650087),(1253,230905831235613),(1254,23019380846),(1255,195720653414436),(1256,11363464597822077575204),(1257,139650796044462),(1258,47834259308594),(1259,1139543212782231701),(1260,1053962722549907605),(1261,16980475965),(1262,140202162634926),(1263,112712626946228),(1264,186923151482965),(1265,102266795630643),(1266,1148531167496429726),(1267,1153061708514156719),(1268,210015244181535),(1269,981901272838471763),(1270,1058450378654703779),(1271,25636626539),(1272,1711436585126076507),(1273,855787295844130979),(1274,11363865418738669363250),(1275,1058450378654703791),(1276,3210048751039504760857),(1277,9445818464106941358256),(1278,188022595969094),(1279,11363613216609780801565),(1280,93091900048575593386844185),(1281,11437481256048577101871),(1282,1711436584051974173),(1283,1711436584387518493),(1284,8744810636617775857818),(1285,1144052859925168224),(1286,132507057873052),(1287,819742003801809045),(1288,11437373172956055117849),(1289,5839167538),(1290,1135019818724262044),(1291,210019204644991),(1293,196820165550167),(1294,117659959230615),(1295,13135135722857952739382),(1296,819747501359702073),(1297,1540278906014588953),(1298,8707921659766834151599),(1299,11437260581316170539046),(1300,98967321780281),(1301,188022595969046),(1302,1657386792662081613),(1303,1941701),(1304,9335174029560744943768),(1305,1558296054712672282),(1306,25300713522),(1307,1531292598487629901),(1308,1531277205324841037),(1309,229253677801525),(1310,1148547112294113455),(1311,228706002673756),(1312,2804103275731411501080),(1313,140754468577477),(1314,1585320401322614809),(1315,1153058409375260825),(1316,1270046982970499095),(1317,69292946092181662247332874662478839826),(1318,195721458720809),(1319,25390246315180194898550802),(1320,25302122558),(1321,27505866598602031528951835),(1323,1153058408100192409),(1324,193522435891277),(1325,1153058408301518872),(1326,12986944727634592063509),(1327,231461559689266),(1328,38386272807148185243189276),(1329,16107167855),(1330,1765480878152605755),(1331,14497259589),(1332,12544222869319833788441),(1333,25637552255),(1334,14021056788617881100317),(1335,616558220159672806966648078482),(1336,27506124907062259125338139),(1337,968378385838825625),(1338,15704399981),(1339,193520556793933),(1340,2877989335616702365714),(1341,229254281846834),(1342,229262402215986),(1343,126038486647562444502089769),(1344,27918327915),(1345,1153058409375523029),(1346,210015244214303),(1347,206720266993785),(1348,140754468872427),(1349,11437233557518980341782),(1350,7158165462447820128407),(1351,213860716535842),(1352,6198790603742216781847),(1353,188022327517206),(1354,1153058408234410008),(1355,131957099847791),(1356,100065961246871),(1357,1153058408234410137),(1358,878301993499820183),(1359,120410953072798),(1360,1144031967324389459),(1361,7010600518157178593430),(1362,216059739791394),(1363,1053965466630742112),(1364,139103993036956),(1365,1121500773102297254),(1366,986406528176529561),(1367,229253677752355),(1368,1148521271623344298),(1369,9445746394416664510616),(1370,195727567003756),(1371,98966449619093),(1372,115457101588490671811182620),(1373,196271215050812),(1374,1008922872347525201),(1375,13135135721761327259733),(1376,4464621033075992297528),(1377,104466155413658),(1378,20871528498),(1379,28253716548),(1381,140754468511931),(1382,1153060607526346949),(1383,139101912670389),(1384,3210053249690054672402),(1385,23018913830),(1386,136904298897604),(1387,138554371817629),(1388,959370087072440473),(1389,195720653479981),(1390,123709488275604),(1391,14698537114),(1392,25692477882682639640657938),(1393,3136257265096450080786),(1394,1148520721666203798),(1395,1153058408301404313),(1396,1153058408234295449),(1397,117658147291287),(1398,12986944727638283100185),(1399,544985588529823794),(1400,68727597793340),(1401,63145226128560052625094479424172425246),(1402,4169446090902155444265),(1403,1540278906819895327),(1404,1711436585125765173),(1405,68727597662268),(1406,139653681127535),(1407,563016481055932472),(1408,5839142962),(1409,72543445203095397673926768),(1410,75264524651094624347521176),(1411,1148547110146531482),(1412,1144045709810909342),(1413,1058450378587496602),(1414,1657386792662081584),(1415,1531292598890307604),(1416,1711436583985127484),(1417,1139513522209980564),(1418,1540331138320097365),(1419,229253879095315),(1420,104465886789671),(1421,828762948025729174),(1422,210015244001311),(1423,12544348973408069525572),(1424,1153061708312830135),(1425,23891304484),(1426,227064855650366),(1427,1148536114761744543),(1428,1711436583984922653),(1429,846777897163530409),(1430,139650191056955),(1431,1387139475112747028),(1432,131954080358574),(1433,8120844338),(1434,15906414786),(1435,7896062248093343744146),(1436,1080992565509873716),(1437,8855491115353213911092),(1438,851279295821291666),(1439,8634062623128440471701),(1440,391858252256043061),(1441,544997684500004920),(1442,140754468872379),(1443,136903627808964),(1444,918837140670292132),(1445,1630365194897940554),(1446,1139515171880214698),(1447,1153058409979240617),(1448,2924887),(1449,1671365),(1450,68726725288021),(1451,1135011022027137180),(1452,508967238280806468),(1453,508967238280945749),(1454,120410080764051),(1455,7382687829),(1456,207272439095404),(1457,195721459228708),(1458,986391685037899923),(1459,164381417816082),(1460,8634062633576015757464),(1461,140204712927420),(1462,1585320401322631193),(1463,64079857665652720261169304),(1464,66528037658660),(1465,486435494503555097),(1466,1540278906819698713),(1467,855786744746107034),(1468,1121500773102297111),(1469,1711436583582212125),(1470,14094852773211485650975),(1471,837759151493054619),(1472,11363464596172743024660),(1473,1747458785142210588),(1474,94569275646117),(1475,101167216959525),(1476,1878102211830980715),(1477,69826572173350),(1478,878300893853974677),(1479,8892389117548641870029),(1480,11073953900),(1481,68727060832341),(1482,855785096552456355),(1483,959370086870974617),(1484,103912238424172),(1485,139104060137653),(1486,11476992165),(1487,563012082003009621),(1488,8633923006041897058458),(1489,959366237774971033),(1490,93090424327065194845323289),(1491,968374537346662553),(1492,1148520721666203814),(1493,1878051627987542084),(1494,229253677801527),(1495,11437247068867953737750),(1496,140201558532279),(1497,1080995317913600191),(1498,1153061708111470767),(1500,1135011022027194517),(1501,855785096552505513),(1502,13135162760952082833460),(1503,16107151469),(1504,208923316428892),(1505,972894630520987810),(1506,563009333223899186),(1507,76171182126847439199207637),(1509,102266796671027),(1510,4612172457770182205495),(1511,59379802628181),(1512,17047716080),(1513,60480387997781),(1515,1080962875139268660),(1517,13134568215973757943826),(1518,8080592741425252499626),(1519,963877533245440151),(1520,9150593984538508558517),(1521,918837140468826260),(1522,8855401042256591683676),(1523,25703596070),(1524,117111680155796),(1525,1711436584051974189),(1526,130306423758996),(1527,77380661222659848177696918),(1528,128651249811541),(1529,140202431070382),(1530,968378385771602073),(1531,103915929772194),(1532,14352138889383889002526),(1533,9335137999664885350570),(1534,13135468919956313620525),(1535,1153060608734486715),(1536,4021732515179359797276),(1537,132507192090782),(1538,139104395993275),(1539,140204713058491),(1541,139101912670395),(1542,65893504672012992762839186),(1543,1657454962584436833),(1544,140754468872373),(1545,846777897163497635),(1546,8523702310),(1547,100065759666233),(1548,59379332825138),(1549,139104932995253),(1550,71939794188730202393526444),(1551,136351657132089),(1552,1878069771338784859),(1553,64079267288767121828520082),(1554,524942193923181557990164701330),(1555,855784546662473897),(1556,9445818463005819003055),(1557,113262516986039),(1558,77076953956169401547169942),(1559,1148531167496429742),(1560,855784546259771542),(1561,14497259715),(1562,1148557009375183023),(1563,9445881514499979534494),(1564,9445881496906249781398),(1565,614076899398386931573699428514),(1566,140204713058485),(1567,118211795656857),(1568,7969822190145161461781),(1569,968375087236710547),(1570,12544767872495180750916),(1571,64382531563124441716531250),(1572,128657558904986),(1573,9445746394416463519904),(1574,196819762405417),(1575,1765453939111059511),(1576,102815747006615),(1577,959373384130699413),(1580,139104060276923),(1581,9372026982012244623486),(1582,50583239802930),(1583,76169042061304768508756026),(1584,1121499673456353444),(1585,69826169462825),(1586,1121499673456353443),(1587,139646097408056),(1588,195720317902893),(1589,9298240005711566766142),(1590,195728774242340),(1591,1612350796186705961),(1592,139651869827258),(1593,12214296627),(1594,206720401080441),(1595,138554573144173),(1596,76171182126836991355191420),(1597,68727597785156),(1598,986394983572717723),(1599,233653805080614),(1600,106663500767381),(1601,846776247090618516),(1602,1135035757481656431),(1603,7896062248093947863195),(1604,1121523864993865881),(1605,968380584794800279),(1606,959373385405841557),(1608,68726658080828),(1609,83566709366837),(1610,1153058409375260853),(1611,1603350194001715241),(1613,1139547611097014425),(1614,9445854494552153727129),(1615,9445854489604955381913),(1616,873787398487720084),(1617,25570394239),(1618,873803341943267476),(1619,824258248618221716),(1620,13209003795839236882556),(1621,824258248953856148),(1622,940872212810556547104778911772),(1623,13825990830),(1624,8080547705979137245346),(1625,129202952257684),(1626,8707723493685574607012),(1627,208922913775708),(1628,62129588412501),(1629,1053965465691209813),(1630,25637503103),(1631,1080992568463491182),(1632,25301958783),(1633,128651384266808),(1634,1144046262452748500),(1636,12483518613),(1637,1053962723825197242),(1638,196819963797551),(1639,120410080755861),(1640,1058464122952671383),(1641,8670942610373790417079),(1642,1058463023441027221),(1643,11585118260682169860122),(1644,1144037463138140328),(1645,1148549312391266462),(1646,1765473183785664542),(1647,129205636620437),(1648,986407079945740474),(1649,7261382436133034192561482596843538),(1651,1540348734532649042),(1652,196818420293673),(1653,136351656124469),(1654,103372012833944877604200530),(1655,8707921669113823994052),(1656,846777347407683748),(1657,139104395993269),(1658,106663500800151),(1659,123709353795737),(1660,855784545655660693),(1661,102266662002749),(1662,1711470125062791260),(1663,75263454537274165730443410),(1664,12544200348022960726045),(1665,138544975421525),(1666,138553498247253),(1667,828761848514125972),(1668,1121496924677275796),(1669,7158165463547331756181),(1670,5839020082),(1671,986407079945781434),(1672,15704498285),(1673,102815746965567),(1674,15771910290),(1675,107606942218111462039527452),(1676,196821104582697),(1677,117661972774965),(1679,1148554810351870127),(1682,139104060276917),(1684,118761551306909),(1685,196821104910415),(1686,8670956121173209342123),(1687,8670956121172135600275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec2394cbf11119 0x3414394488d8a4a 0x5740a586a118ee 0x1ca62c1840100b2) (w 0x9141ab8b670381 0x2434428851d048e 0x1f8c3c687e9178a 0x341439487e50e0a)) (q (w 0x1a8463b82c105ce 0x160c20080590296 0x1854122c3e702ba 0xacc0ae814b03da) (w 0x2e520f6c3e700b2 0x3194122851d8652 0x100415987a903da 0x7b60a580590b06))) (q (q (w 0x20cc3568c7f0615 0x1fda122c3e70842 0x2ac4173824511b6 0x1af40c3804b0432) (w 0x7b40ae86a118ee 0x1dc1548ba902de 0x10040a58329116a 0x2ea40a880590b06)) (q (w 0x100402c814b0552 0x26142e042458b06 0x340c3d889ad0e46 0x52c35087af0f6e) (w 0x5742c1840100b2 0x1ea43d9824503da 0x7b668887b68297 0x256c025881f04d5)))) (q (q (q (w 0x168c39186cd0d3e 0x9160f687b708de 0x306c0ae82b30f5e 0x223a2e0c0590296) (w 0x17043d446158ba6 0x1d3c02a81588b83 0xd5c01a8cbd0ed2 0x21f458f8a3912b6)) (q (w 0x1c8c38e86cd0d3e 0x11bc68889330b46 0xf9c3d78245056a 0x52c60d815d0f6e) (w 0x100441385c100b2 0x1eac3d4814b0b06 0x124c467828680b3 0x343788097064e))) (q (q (w 0x52e15684bf0982 0x566605839516b9 0xb8a0aecbff0b59 0x37c0ac84931a5a) (w 0x124c61541598e02 0x1eda122c2af14e6 0xc420acc05902b2 0x269c535431183f6)) (q (w 0x73c5b282e70f72 0x124c2378497005e 0x16425f84c1001a 0x1ea40ac85a11416) (w 0x1d5c63187b082b3 0xb8408380748b07 0x91404b83250092 0x32e43f9407581be))))) (q (q (q (q (w 0x1e422e0c7eb0ff2 0x1eca350c78f09e2 0x5642e08a971976 0x17062c1878482b3) (w 0x2eea0acc1590f51 0x30543d846f1864a 0xd9425f8cd28e0b 0x16ec3978985099a)) (q (w 0x1643dc87b30a56 0x10a41f582868e53 0x124c156872907d7 0x2052394c059092e) (w 0x1e9c3e48781047a 0x1ca44058cd88f1f 0x22d2394ccc502b2 0x308a3d3c897119e))) (q (q (w 0x2dbc6218d09029a 0x217c180414d8552 0x1e5c3d487b30ede 0x190c42d43018f72) (w 0x2e2c28186cd02f2 0x217c2b78b5b0e5e 0x14ac3cb87850e56 0x1ee43d487b3049a)) (q (w 0x5640c687290602 0x27245c543018f5e 0x63c2f7447d88fa 0x216c0f1820308e2) (w 0x28b41ed8b0d12c6 0x11f43cb885f1716 0x1be436287b30a56 0x1cbc39887330d9a)))) (q (q (q (w 0x1ca43d78159142e 0x2d3a0acc7b90602 0x11bc5f8418f8bb2 0x63c3d483018f6e) (w 0x1ebc02c81590296 0xc0618087ae8297 0x19d2238c16d0315 0x1a7c2df88e517f2)) (q (w 0x27a448789c50a12 0x1dba321c7850ede 0x190c397869f138a 0x249c3d787b708de) (w 0x1ea402c84d31912 0xc0618087a88c87 0x190e0a5864302b1 0x37c02481cf0d61))) (q (q (w 0x125c214800d005e 0x130425f818b0926 0x13d418540498026 0x328c185c5a70b4a) (w 0x1cc13482e70f6e 0x5a40b38735003e 0x3224024897d11a2 0x52c32188830566)) (q (w 0x564269892700b2 0x17640ae40498f72 0x1f1c1ad8c5e80e7 0x1dbc0b085fc8297) (w 0x1ebc3d4846f0eae 0x12416082450296 0x1ce0ac807300b2 0x124c01780750019)))))) (q (q (q (q (q (w 0x16425f84c1092e 0x1dbc11d866080eb 0x1d43c2873f0eae 0x12602480730f52) (w 0x1240ac89270601 0x238c27640498f72 0x300c0e784ef16ca 0x1ebc006802f16aa)) (q (w 0x124c24b87b70f52 0x56449384c1097e 0x8da024c0590092 0x1ce2be8573042e) (w 0x56449380490601 0x1d635282e28093 0x134c15683eb0b39 0x56466c84970926))) (q (q (w 0x2a2210bc0590092 0x33f2122c1590bb2 0x285c39688ab0dd2 0xc063dc87b70f5e) (w 0xe721f5c4d31911 0x14640808459069e 0x9142d885ad13be 0x56410b83010bb2)) (q (w 0x85e02c80490926 0x134c44184290f4d 0x124c24b880b048b 0x9ba180c05902b2) (w 0x1cb436688ab00ca 0x32f438d40658e5e 0x2ab45b7815500ca 0x124c15482450602)))) (q (q (q (w 0x85c60d8059092e 0x55442d406582b2 0x1cbc36684c10316 0x9163d48013142e) (w 0x285c12280d70e59 0x134c1f582b30f72 0x85c60d80590092 0x19ba06bc06502b2)) (q (w 0x1e1439f8757052a 0x1ea43db87970f5e 0x4b4620840c848b 0x1ea423781fd06b6) (w 0x1cbc34f87b70f5e 0xad450b87330d8a 0x543dc8245086a 0x9164c48a1683fb))) (q (q (w 0x306c03280d703f9 0x1240ac8059042e 0x8cc0c181b48093 0x21f450b87b880cb) (w 0x1e045eb877e81af 0x16424a804882b3 0x7f637a879480b3 0x85e3978985113d)) (q (w 0x2e92137c3490e95 0x85c1ba43018476 0x169421f87d4842f 0x1cbc39686ab1156) (w 0x69c3e0434994d6 0x10fe2ed815c881b 0x120c25f8c2b0c75 0x85c62d457d80b2))))) (q (q (q (q (w 0x18f22bec57d0bfb 0xf9c3668bbd0476 0x257c535894d0e5e 0x2d444e3463b83fa) (w 0x1f5c55087f9122e 0x33bc27783488c87 0x6ac6308b4905ce 0x12ec2ce80a109ae)) (q (w 0x12fc1b186cf0972 0x9bc15a843d090e 0x29ac39786ab12da 0x18ec4a683e703fa) (w 0x12ac4af84090c86 0x15f402c843f088a 0xd2626b85968143 0x17f21b1c43d15ce))) (q (q (w 0x1aac20640a18142 0x103668d86368813 0x2d7a050c0590142 0x134c430443f990a) (w 0x6c406c8b568973 0x87444582e505be 0x12d42bd8029005a 0x134c60285df0b2e)) (q (w 0x12d42cb44bb8466 0x4c25d8b090af6 0x120c243802f0466 0x177c5a784d3193e) (w 0x15ea25dc0a100b2 0x167c0da84b50442 0xbc11984bb0566 0x327c0098483090e)))) (q (q (q (w 0x28402c85df09a6 0x1ea45e987aa896b 0x15ee45b80588977 0xc422bec1f914dd) (w 0x1b3455f459f81b2 0xa2c57582e48bfb 0x37c38046379272 0x15e231dc1cf05ca)) (q (w 0x84c16f82e50b3e 0x25f4383828b0432 0x84e60285df1272 0x1ea465e85fd0e5d) (w 0x84c2cfc14b0f72 0x16460282c10c76 0x84e2bd84b50142 0x1d3a2fecc150f45))) (q (q (w 0x17f43eb876911d2 0x25f4383828b02de 0x28402c85df1272 0xf4431d859f096a) (w 0x16460282c10426 0x84e2bd84b50142 0x1eaa2cfc8fb0b7d 0x1cbc35585fd834e)) (q (w 0xc4c3dc87a90b7e 0x34445e942138426 0x18dc0a587a90f56 0x151c10e82230442) (w 0xb042ef82130a46 0x12d40508059180a 0x2e7467f414b8af6 0xb8416f80d901be))))))) (q (q (q (q (q (q (w 0x1f1c21f87fe8427 0x1024397443f8faa 0xd6c3d58cbd1292 0x32443f944098f52) (w 0x102621f84090f92 0x84e10982e70c76 0x2f745b2801d0af9 0x10fe4fd857505fa)) (q (w 0x2e3c25f82fd1961 0x2b1c37d45758982 0x13bc3dc87a906b6 0x85421f85751852) (w 0x12d42ef82130436 0x164602857b0296 0x2c94364457d8142 0x5543dc87a910b6))) (q (q (w 0x15ac17e8bdd196a 0x10fc2ba857d07c2 0x84c18982150436 0x12d40a5857b180a) (w 0x52e02c80a10bbe 0x88c16f82e70811 0x15ec0a58547043a 0x10340508059180a)) (q (w 0x2c543d540a180b2 0x84e17f85b08297 0x282137c26f0e99 0x1bc2050c0590902) (w 0x134c64f4409855a 0x1024017440d8bbe 0x12d61b78b40887f 0x1622b5c2b510b1)))) (q (q (q (w 0x1d3a02cc0a1090a 0x1f243c087691122 0x1ec427887b28143 0x7260e482e28aeb) (w 0x1d3a2bdc01f1429 0x1f5c3c087951422 0x20e04182e48afb 0x20a31bc9a70b75)) (q (w 0x21345ae463b8052 0x40e08181368c87 0x1af20a5c14b0f51 0x1b7c49a466f984a) (w 0xdbc0ba82950102 0x1b0c1fc86da8ceb 0x14b435486ab1156 0xdbc4918a230a5e))) (q (q (w 0x1ebc36a87aa8d4b 0x1ecc3d884f30d63 0x105a36dcc790d9f 0xed42d88acd167a) (w 0x125459b86da876b 0x88c445897d076a 0x2f1c2cb42238052 0x2b3420846df8876)) (q (w 0x88c21d86df0dd3 0x1ecc35887b08447 0xcbc33c86da8d63 0x10ec66546db8656) (w 0x125419586db0dbf 0x312111c2230b96 0xd3c49846db945e 0x25f420b8ccf00e2))))) (q (q (q (q (w 0xe744a787028de3 0x333c2ca834f001a 0x1b6c3788411082e 0x1e121cec4b312fa) (w 0x1cfc3d587570cea 0x8541ce889a8de3 0x88c4f3854b03ba 0x88c4f386df090a)) (q (w 0x126c19941dd890a 0x7745f942238b96 0xe7621d8ae683bb 0x1bc20eec49903b9) (w 0x17dc208843b1796 0x8541d88a0d145e 0x125424c82230436 0x77424285430b96))) (q (q (w 0x172c24d849913ca 0x88e41381dd0a86 0x88c26982891135 0x12642a1849b090a) (w 0x12fc34b422383ba 0x65c51784ec8513 0xccc10d82890763 0x774260849b0b92)) (q (w 0x126424d8cda8513 0xa260ee82890b96 0xae4199c4d70b31 0x1a5c21d83488d2f) (w 0x77404282890446 0xd265da88308513 0x1a92144c1dd0512 0x1eac34bc78509fe)))) (q (q (q (w 0x1ecc3cb873f0f5e 0x1edc24284950446 0x88e144839d0cf2 0x88a144c08503b9) (w 0x7760ee82890692 0x1eda111c19708b1 0x1cfc3d787ab0d2e 0x17342ea87b30f2e)) (q (w 0xa260ee84950ba6 0x71e0e3822f0449 0x8be21d8ce10821 0x34a409b42898512) (w 0x175404286ce8693 0xa2614481dd0ba6 0xa2234bc6cd117d 0x7742e687b7092a))) (q (q (w 0x171c5dd802e8513 0x1b3a352c4990936 0x1b3e0ee85d50ba6 0x10ec35ac6b51a1d) (w 0x10c20b46df810a 0x1bd625f800d1636 0x65c22c8aeb1635 0x13040ee86a50dea)) (q (w 0xa2636786df0512 0x21414485930d69 0x1eda042c6cf03ba 0x21604281dd0b9a) (w 0x2120eecaeb0515 0x250c3d74085892a 0x1dbc4d887568513 0x24442c246b58f6a)))))) (q (q (q (q (q (w 0x173c25946cf89e2 0x1dfc4d887668dbf 0x1f9c36a87f48deb 0x1fd427887d30fde) (w 0x210444f46fb8fde 0x1bec2c287038e26 0x21424a84850df7 0x1ca619b89bc8e37)) (q (w 0xbc0e6884b05bd 0x1f3c67487608e6b 0x1da427a86b48ed3 0x15ec39a84710d6b) (w 0x162438988410042 0x7e42bb44719006 0x226435a8235036e 0x200c2c487131082))) (q (q (w 0x11c4011847107c6 0x2e43db8ae50f0a 0x110c059806b0176 0x126c24c84170822) (w 0x2f8438d805f0dbe 0x2e62428495010a 0x23cc057847909a1 0x1fc43c9836f12de)) (q (w 0xc440f840bb8faa 0x8c444d85770b8e 0x15ec39a800c83e3 0x26342bb431186be) (w 0xf8c01188310462 0x1c3446388990622 0x126c24c88030b12 0x21402f86df090a)))) (q (q (q (w 0x8a118c3510e36 0x171418883e303e2 0x126411881d1005e 0x17c36f84850936) (w 0x7c606c871b010a 0x2ec2b48769143d 0x23d4420870d118e 0x1c642c287130e16)) (q (w 0xcac1db85770466 0xd2c26181510a96 0x7c44188b53145e 0x125424d8499088a) (w 0x1c6c042805f0dbe 0x1a746248b5d06a2 0x17e04287b50172 0x2f8405cc3450f6d))) (q (q (w 0x55465380ba83e3 0x1c2c436884111ea 0x1ec205dc5850e26 0x104c22180bb18f6) (w 0x7c41a889d90172 0x1b7c0428495090a 0x2143da805f0e36 0x2e61e8896680bf)) (q (w 0xf404383c108fd 0x2bc48b837b1032 0x2104346836f12de 0x161438588f50e26) (w 0x21e03086fe807b 0x17e02f84bf082e 0x121402f84430821 0x15da02fc085092a))))) (q (q (q (q (w 0xcbc58c40bb8422 0xf403b878509a2 0x21043d5836f12de 0x126c01785850e26) (w 0x17c1a88499092a 0x17e0b784d0807b 0xd8427683b70175 0xf43da40bb832e)) (q (w 0x80c1b6403d810a 0x2c344388a2d099a 0x1f3a042c3db03c6 0x19c43bf41f189c6) (w 0xe9425642038f4a 0xcbc61842118756 0x95c02584128463 0xa5e11982968623))) (q (q (w 0x61619781850515 0x2ac204fc09f0b0d 0x69c3e6434583aa 0x125437d41a78f7e) (w 0x16c439485ac86db 0xf0655e87c28757 0x1ea21f1c1930f55 0xf402c4471807a)) (q (w 0x2bfc3e3436d86da 0xf8a23cc7c50f82 0x16ca1f1c70b11ea 0x187422285850656) (w 0x1e7223fc7b506da 0x1dba24cc7770ce2 0xf9c38587970ce2 0xdb423f8c3d0f52)))) (q (q (q (w 0x19144018589007a 0xdb42a585cf187a 0x125401e847f0802 0x12642378cfc8937) (w 0x1c3438588ab0406 0x200c35286448407 0x80c5438589051a 0xdb42a587a907ce)) (q (w 0x126c24a847f0802 0xa9c3a64203807a 0xcbc568828500fe 0x7fc3d286330492) (w 0x26ca1b6c03b00ee 0x272c4ad810f014a 0x1ebc1b6846f095e 0x22141f381ff0d32))) (q (q (w 0x23d43628a9306e6 0x1c2c38a88c507c6 0x80c3d485850e1a 0xf423f84010936) (w 0x16424a87ab092a 0x173c54440a5807a 0x1c2c47a85fc83ff 0xf420084710b0a)) (q (w 0x20c40528a3d092a 0x2965d68784807b 0x231c101c8f10f61 0xdce29486ce86db) (w 0xb4a1f1c52f1999 0x108a200c0d1027e 0x90c3cb44718c82 0x1cfa23fc7851666)))))))) (q (q (q (q (q (q (q (w 0xf2150c7570542 0x12163dc803d890a 0x1256088810f04f5 0x25b224cc5271695) (w 0x7e4011449b87de 0x138e1348b4900de 0x9a2293c5db0b59 0x7c5668acf0b26)) (q (w 0x12f2294c5f700de 0xa8a2b4c5ad0772 0xbd434c860b1182 0x245449787fb049e) (w 0x2d8c0ad84f91156 0x13412c44f9918e 0x1f5a2d9c29f0482 0x116c3f045c5929a))) (q (q (w 0xf9c3e545fd8c56 0x17f4203461d87d2 0xf400c45fd8c3a 0x128c01e84a88033) (w 0x40a319c1290947 0x6ac14180c30dfa 0x10ec5d1859d0346 0x30b2061c2af00da)) (q (w 0x116c3e341038b8e 0x68e31587e10fd2 0x2e0a0d5c4611489 0x1764541462b8a02) (w 0x283c209464589a6 0x21bc352c42f0252 0xe7415686b58822 0x21ba367c42f0b36)))) (q (q (q (w 0x7c5a946df885e 0x1a94209809700e2 0x2e5237dc42f0dbe 0x2e6c00684a718e2) (w 0x1bfe1dd835f018a 0x1bfc5678b2b0045 0x2642ed883b00de 0x17342c886df012e)) (q (w 0x1b7c35286fb0d9e 0x13c42af4097968e 0x841a38b468133 0xc6618c84c4868f) (w 0x157c37b85918d9a 0xf6c3f98afd09e2 0x250a352c7f90fd6 0x1be43d987af14ea))) (q (q (w 0x1bde54b8cbd0e62 0x10ac04787010d4a 0x17342ed842f068e 0x2bf42788b58811f) (w 0x1fe43f587f307b6 0xd7c00684c10dee 0xd4403580610046 0x17340478b471076)) (q (w 0x1b3c32280970bb6 0x23e21786b480c3 0x3224217859d055a 0xbb43cb406180c2) (w 0x1edc5e5876f04ae 0x1ee450b872f0cbe 0x88e11187ac812f 0x1eb21a3c45f168e))))) (q (q (q (q (w 0xfd40178497892e 0x6c41e6863d0466 0x1e40b7842b0bd2 0x19ac13d827900ee) (w 0x167414685bf0e5e 0xc7c1e94079885e 0x12bc303812f00f2 0x1e603087b714b2)) (q (w 0x6c62608d2f1a29 0x18f40d888c10f59 0x344428383130c16 0x22ac43e85a30b7e) (w 0x1e436186c10d7e 0x28040aa81e5068e 0x8ec597825904ae 0x1edc39f87850f5e))) (q (q (w 0x178c00987b90ede 0x2a0c0258097156e 0x184217859d051a 0x25e1e985a680f3) (w 0x1e143d789e9068e 0x25ac3c2831f0d72 0x19743dc8ab70ede 0x198c362865b10fa)) (q (w 0x1edc03c865f0e46 0x1e6217841300c2 0x4160828119026d 0x4665618bb905c1) (w 0x165a0d8c4d31105 0x289a119c5df0866 0x11943d44257965a 0x27aa1a3c7b704f7)))) (q (q (q (w 0xd6c62243cd8c3a 0x198e59687968c8b 0xf361e6861d0f75 0xb8c16f81231611) (w 0x2a8401e83cc8c3b 0x1ad64bb87888d4b 0x16fc39786ab0295 0x1eda367c6630f72)) (q (w 0x10c337447b88f6 0x22d40a480438d7a 0x1bde2838c008cdf 0x1bee2d185a710e6) (w 0x1bea37fcbab0d51 0x10dc20946fb9396 0x17ee2fd88f28e03 0x1a6238cc4d71505))) (q (q (w 0x94434c4035806a 0x17d4311803500b6 0x10140f480f9075a 0x22141f48b110b46) (w 0xf43d640359156 0x162c4238b6280b7 0xe1c29b84de84a3 0x1c6e4428a3e870f)) (q (w 0x116c1f4835b080a 0x4a442b809c8e53 0x167426985e28e6b 0x7ec35947698b36) (w 0x8403941fb96d6 0x1e061f789ba8eef 0x10123cac9cd1455 0x7a417c42118422)))))) (q (q (q (q (q (w 0x96612c825501f2 0x1eb217cc4ff13e1 0x1ca602c87a90e52 0x138c40b82a90b81) (w 0x20ec2e0c3bb00de 0x17343dc82ff168e 0x1704208479d9736 0x17343dc82ff0826)) (q (w 0x205c35845c19736 0x13bc3ce85c10a52 0x17643d987291736 0x1ac2294c5db0f5e) (w 0xacc03084e30a26 0x1ca45cd84ef0a52 0x176c3d785d90f66 0x7545a6452985fe))) (q (q (w 0x282407180290246 0x138c033806f0a26 0xacc6328b2b04d2 0x30345a6406785fe) (w 0x9a43638b9d00de 0x160a271c2ff04ce 0x144e2e687b9102e 0x144c2e0c06f0825)) (q (w 0x138c15485930f0a 0x1ca42948b9b00ce 0x17643d985db0f5e 0xb419d40678426) (w 0x42609c810889c7 0x4e641783cf0b95 0x165a289c3010f09 0x123c01745298baa)))) (q (q (q (w 0xf6c22f85f88d8f 0x16ec10785be8bf3 0x95407c8a4e8e53 0x1e760ad8001165e) (w 0x29ca3d3c72907a5 0x90c3c447c5854e 0xf43e547d38f36 0x1f9e2328c448fc3)) (q (w 0x5aa069c0d308b1 0xc6c2de41f983f2 0x13c57047e98a7e 0x2c3c2028a3700aa) (w 0x61c55547ef87d2 0xaa458d8029024e 0x69c2fe8ce68feb 0x69e355869f079a))) (q (q (w 0x345a2fec3e90f59 0x246a3ffc8c7110a 0x8ec62e471b8e36 0xfa44498a689007) (w 0x1eb43c2873f0476 0x2ba40c787af0ede 0x48c19d418f8f52 0x102a19dc2e305be)) (q (w 0x1a7c31e885b04a6 0x1a3c0e042538d9a 0xe3427882d110aa 0xf0c2f886530d26) (w 0x1b8c519844d007e 0x16ec0a2872d0d0a 0x235c29588d90c7a 0xd5c1ae898507d2))))) (q (q (q (q (w 0x7064d489be807f 0x32ba168c3251615 0x22421e1c5cb13ce 0x2b14513440b87d2) (w 0xac271468f8486 0x14b41df855e8057 0x29cc4708ba6877f 0x10dc43044e3855e)) (q (w 0x11c6238863e8d27 0x21aa40ac491005d 0xf3c251482780ee 0x17342e587111063) (w 0x205624788149067 0x9a2031c0630019 0x2772034c069054e 0x134224ec49d176a))) (q (q (w 0x18a20a2c699028a 0x17f43d448478e52 0x24e049800c909b 0x1cf2428c12b0b95) (w 0x1e6611e87991122 0x1d5a42bc7570ede 0x1b3a42cc73f1122 0x25b43b5418f831e)) (q (w 0x1ea439f85130ee6 0x160431f86650c82 0x16e410086a51796 0x160661a88148a27) (w 0x144c367cb53082d 0x16c44eb82e70a2e 0x30445a28b4f125a 0x1b3a289c5d91936)))) (q (q (q (w 0x16c43b5c9d70a2e 0x1ea242fc92d0bb2 0x217c5e588619832 0x2d145a78c1109de) (w 0xf3242fc92d0bb2 0x165c219843700b2 0x63a42fc85f0bb2 0x326c289885f0092)) (q (w 0x17645a28c11169e 0x16c44eb85170d9e 0x27420c7c5d9125a 0x1e5c0b086710cb6) (w 0x1eac1f7876f0eae 0x2d14259842f0f5a 0x63c2d882e71822 0x17642cb8599051a))) (q (q (w 0x1dbc20587a88a27 0x1243d6440b8e7e 0x102e2dc87570816 0x1ea2367c51300b1) (w 0x217e39f876f1122 0x1d643ad86a30ea1 0x1d42351c85f0e6e 0x1a8a3aac755047a)) (q (w 0x10cc36783cd10ae 0x2d143318a470816 0x63c2d882e71822 0x17642cc828d0b2e) (w 0x2042205c5b90a26 0x2dd443280af0a76 0x1b2443e88f50b86 0xd6c124824b098a))))))) (q (q (q (q (q (q (w 0x1e643b8876d0e72 0xf3435183810eaa 0x13bc3d186cf051a 0x24b42868513168a) (w 0x16c41738c11031e 0x102e20585d90b32 0x2f2c43080490799 0x13bc205843d055e)) (q (w 0x144c2dc8597168a 0x17642cc8c11125a 0x1e5c11e86608093 0x1d5c39f876f0f52) (w 0x30445a28049086a 0x144c2ec8597031e 0x102e100878e8093 0x123c2c0867f185d))) (q (q (w 0x1a9422080a10a77 0x2862ec82b90816 0x128c42885230975 0xabc3dc85d90272) (w 0x124050843d086a 0x24b46088b4509de 0x17642cb8599031e 0x247420940498a26)) (q (w 0x12cc02c40a18b62 0x2f2c30d418f8bb2 0xfbc3d6440b9082 0x12d2205c40b0967) (w 0x1d743a884b587de 0x249c205836f126a 0x1e1402484d3031e 0xde4264440b8f56)))) (q (q (q (w 0x24d40b0828f0336 0x231c3ab878502ea 0x19b4420864b0cd2 0x1dbc02484d30337) (w 0x95c493879686f3 0x1d5c3c28175051e 0x102c10083790ede 0x1d6a1bcc04909a6)) (q (w 0x19d43c5440b922e 0x15fc1f7875d0e8a 0x12ec04787aa8977 0x144e02484d3031e) (w 0x16062ec899306f1 0x144c2c0811b06f1 0x144e02484d3002a 0x63c259c4b30f55))) (q (q (w 0x16c44ef8b528b03 0x233420889270cc3 0x144c2c0842f0bb2 0x1d041f487448a27) (w 0x17f428987a88b03 0x95c0f04513831e 0xd6c0ba828f0336 0x16843ab87850ede)) (q (w 0x1d520cdc04909a6 0x13441be885b0322 0x231c1b7835b1602 0x1ab4420868d0d52) (w 0x134c0c8c7ab122e 0x211a0f0c0490a26 0x219451580390226 0x1a0c51988f510fa))))) (q (q (q (q (w 0xe61ad84050d36 0x44e2ec8b4503c1 0x66c0898a9b10bd 0x1d5c28983fb0bb2) (w 0x1f8a089c04909a6 0x1f341b781710cce 0x116c01c87aa82e3 0x9c449c87b902e2)) (q (w 0x44c4c980a30a26 0x90c50940398bb2 0x5c63c287ab0f2e 0x19c2ec89930072) (w 0x33cc22040398226 0x5c41fd85d9119a 0x5c601c811300ce 0x1e143cb819d0e7d))) (q (q (w 0x19c02484d30eae 0xe42ec811306b6 0xe40b8814d0f72 0xfec089804909a6) (w 0x64201cc18f0f5a 0x144c02484d31836 0xe649380390402 0xa0c3838007030d)) (q (w 0x306c1bc4049850a 0x53611e863e8227 0x1eac48b86410ede 0x2d143cb85131836) (w 0x198420841718bb2 0x5c401c87a9085e 0x1ea20c7c9270bb2 0x5c40c788cd085e)))) (q (q (q (w 0xe608980390bb2 0x324c3b741139462 0x63e2a68cda82e3 0x1cfc3b785530f59) (w 0x2c142cd41918f52 0x22443b3419b8b2e 0xa6c3ab419d8efe 0x1f1a0f0c73f0ede)) (q (w 0x9bc3a7419d833a 0x6760ce874c8403 0x8ec3ab8af50f61 0xe43d942578ede) (w 0xc0c02380e284df 0x2fbc10e8ab105ca 0x172c1e787110aaa 0x190c1da40478652))) (q (q (w 0x1ba42d8843b1816 0x4ac041430380b2 0x2b7c25284a906f3 0x167206fc03d01be) (w 0x20e21bec2af0db6 0x37a038c071167a 0x1a1c4cf40df800e 0x12c1be878502c2)) (q (w 0x2d1c41d875716d2 0x19c3b78061085e 0xdf63d880390f66 0xf43dc8351128d) (w 0xed63d880390f66 0x104420b843b00e1 0x176c1be80df076a 0x1c601c80670606)))))) (q (q (q (q (q (w 0xf6c39886f90131 0x1ee43d78a971296 0xe401e87b30f62 0x1c603886790bb6) (w 0x41c0fb82650611 0x7c19b8d248133 0x1c6038805881bf 0x7de3808b3f15a9)) (q (w 0x132a0b8c1710f09 0x10bc3b4437d9576 0x12a62f18a82876b 0x132e02c84370b39) (w 0x144e3f986d50ff1 0x7f60fe89090401 0x10ec2088351158d 0xdd439786ab03fa))) (q (q (w 0x17145058c770a26 0x16620fec03d00e2 0x1c401e84cb0bc6 0x16425481fc8403) (w 0x1c401e8201055a 0x80415b82b303ee 0x2a5c2fd41f780b2 0x17120fecc770a26)) (q (w 0x2b5450581fd168e 0x7dc062803d00e2 0x7de02c80710a36 0x1faa0fec42f0361) (w 0x7dc26b4201954e 0x132e22d877c8953 0x165a0bec43502f9 0x1ac09b45138b9a)))) (q (q (q (w 0xa1406080bf0dfa 0x2fe04882af002a 0x1134076833f1049 0x117c3f240c1889e) (w 0x3b601e85d50fba 0x27a468c88e50c21 0x192436b872d0332 0xa3c53f413782ea)) (q (w 0x10ec2ce451b8476 0x154e0368ca68a9b 0x46e00a817d0235 0x5f625e848f07c9) (w 0x3d607a80fd095d 0x155614381511635 0xff62d183fd0989 0x1cfc3ab827f0f09))) (q (q (w 0x153c40a427f8f56 0x1b1a2cbc5d50b96 0x1e122ccc32d0656 0xa5639f8757052a) (w 0x17665da83310d8d 0x17f601680290945 0x1d62308c3470f59 0x272321c75d08ca)) (q (w 0x1c04d409d800e 0x39e00380e68137 0x38a003c00701c5 0xc400640098012) (w 0x116022800c8063 0x3206dc0db0019 0x36c31d400d81aa 0x66254801881ab))))) (q (q (q (q (w 0x20ca05dc5470175 0xf402340e38072 0x12a62e685ca808f 0x20521f2c48907c9) (w 0xf5a2a3c5d1176a 0xd458743d78afe 0x2c742574035910a 0x192633f88148c77)) (q (w 0x26622abc67d0aad 0x2f2c40446618306 0x56c1eb8aae8cdb 0x19d6480805887af) (w 0x101233cc5d506c5 0x1b64397869f007e 0x1da201fc45b07d2 0x274c0244687855a))) (q (q (w 0x1fc1bf4049894a 0x1a24354842310ce 0x26fa252c36f07de 0x1a8e22f86898d4e) (w 0x1292353cc8b0dbd 0x10ec5c644a5989a 0x1b3e093809c8d8f 0xa0c431812717bd)) (q (w 0x1ca419146d58552 0x1bf608b85be8db3 0x22fc380c24f0b49 0x1c1e46388ab0d32) (w 0x3e617b80f9161d 0x2dea3a2c53d10e9 0x172a3a6c585115a 0x48400445d98bb2)))) (q (q (q (w 0x484003474f99ea 0xd4443641218e9e 0xd623280348e9f 0x1d562eb89e71029) (w 0xc0611d88b30601 0x18ba3aec46b1409 0x43c01d86070592 0x3d42578699089e)) (q (w 0x7a434283ef0842 0x22ac47a86c50b4e 0x117c386870b0e2a 0x58428d81368077) (w 0x43e28d866881eb 0x134c0fe83eb00f1 0x7c1f08ab280f3 0xfae384849e87c3))) (q (q (w 0x1332317c2a715b1 0x2dd2106c4d1041a 0x2fc3d5466987de 0x1ec43dc85350bf6) (w 0x16742e985df09a6 0x2fe21d82af14ae 0x1e123b6c5350bf5 0x1b5c252477d817e)) (q (w 0xc664638318894b 0x325a252c00f0949 0x1194485478f918e 0x1f2c2dc86a509e6) (w 0x1f3c21b87bb007a 0x180a3ccc4330b2e 0x23c455586c90fa6 0x1f5403384a90442))))))))) (q (q (q (q (q (q (q (q (w 0x1eec2dc86a50f32 0x165c21987cf086e 0x1e8e688890a8f33 0xe43ea87c788ca) (w 0x16e435287990fa2 0x10dc3dd803d0f96 0x2dca3ccc5970866 0x1e642d6877309de)) (q (w 0x1a942ea87d5102a 0x1d0c21b87bb0b72 0x20523b9c433087a 0x1f1c3b947098e12) (w 0x1a9401e87cb0f76 0x165c2dc8433086e 0x129444286448ee7 0x1cec3c5878708ca))) (q (q (w 0x2c02252c0390f26 0xf425286458486 0x12963cb85b90d4a 0x2f2c12186150ea5) (w 0x1a942528b010f2e 0xaa40c844a58b72 0x19bc5554191851a 0x1cee3a8866f96de)) (q (w 0x190c39d86710c3d 0xe43b387590e6e 0x134c03288148c3f 0x1a9401e81910c3e) (w 0x4c2dc8433086e 0xe43cb8773087a 0x6743648c9680cb 0x187e0c6824d0ce2)))) (q (q (q (w 0x190e6888465179d 0x19bc0ce87750ee2 0x16e4352803d0c3e 0x1940c680390f2e) (w 0x10dc21e8597094a 0x6443b984ab0866 0x10f401e84ab094a 0xe43b98433086e)) (q (w 0x1f6c32187c080cb 0xf401c80650fe2 0x1963b98597086e 0x646254852316bd) (w 0x1fdc63b846517c9 0x165c3b984330322 0xf43ee84370f86 0x2aac1d5406580ca))) (q (q (w 0xdb435441918ab2 0x8840c889171386 0x10f42ea84a9102a 0x16e421984370d4a) (w 0x1dcc03285590b2e 0x1dfc5bc87928323 0x190411e82430846 0x1b5c36e869906de)) (q (w 0x10dc35281911952 0x1dcc2cb85b90866 0x64603285590f2e 0x1fbc17785050b51) (w 0x1d24232836f028a 0x22ac44287db0f82 0x286c35688410d52 0xf448b86ad1082))))) (q (q (q (q (w 0x10cc21b86a5087a 0x1e5c3b985970b72 0x130a032c19100ca 0xb7c0808009000e) (w 0x1c4440a821d05ca 0x165c03285cb0e12 0x1f42032c5d5007a 0x1664032414599da)) (q (w 0x1e444bd81448323 0x10dc3528bac828b 0x6443cb85b90866 0x156c262419d8d52) (w 0xd6c1b788f306f6 0x1a34420819d0f0e 0x10dc35486ad118e 0x16e43528145122e))) (q (q (w 0x1e5c2198437087a 0x1aa448b41458322 0x245a0c8c5b90d4a 0x10dc2dc86a5033a) (w 0xd6c3f3419d8866 0x6743c3878b0f26 0x51401c8191110a 0x5162198437007a)) (q (w 0x20520c8c4d71929 0x1eac0328145065e 0x22540a640658866 0x2dc2b4414586b6) (w 0x1eaa05bcc0b0832 0x214461b419d8916 0xdb62ea8221891e 0x2f2a1bdc5990b95)))) (q (q (q (w 0x12962ea837b06da 0x180c32d86e70ead 0x135c01c87b70f2e 0x1eb41f7819c8a0b) (w 0xdec282819d807a 0x166c1468529094a 0x1eaa282c5d500ca 0x1cfc31f864112da)) (q (w 0xd8c24584b30f0a 0x129401e850509a6 0x1754032852906da 0x90c378436d8ede) (w 0x23342b5837b0f2e 0x1754032859b0566 0x194466878506da 0xdb6245836d0baa))) (q (q (w 0xdee27785ad18ed 0x129611d88f30f11 0x104409a8c4b02f9 0x5f601e83cd0826) (w 0x247c364885d0949 0x31dc53384a5898a 0x122c1b685230226 0x14a426b82ad0cf2)) (q (w 0x12ce2ea80650b36 0x270c1ad837b0949 0x122c1b685230966 0x14a426b82ad0cf2) (w 0x2cec2ea80650b36 0x153c2a5867902fa 0x122c1b68491102a 0x20520bec5d500ca)))))) (q (q (q (q (q (w 0x14a41b684d70a96 0x1754032859b0566 0x14bc66e406582fa 0xdb60328bd082fb) (w 0xd8e1b685db06c5 0xf921b6c5db06d9 0x2b7409a84bd1896 0x12341b18433168e)) (q (w 0x210c41a413586da 0x172c195849e86db 0xdee22f8bea8657 0x2cca1f2ca5d1455) (w 0x8142f744a587de 0x8162af856503be 0x20f2259cab70231 0xf2c01744bd81ba))) (q (q (w 0x12f625e807508b2 0x10cc215848d1539 0xbc09584568a0b 0x31f4168845915be) (w 0x1eca22bc4bf0982 0x267c3d84529911a 0x16c405b81128a97 0x10dc2ed859b1596)) (q (w 0x156e47a8a2a816f 0x1eaa2afc2af0a99 0x20343dd456987de 0x1bfc0c9456b8faa) (w 0x1fc03d88108327 0x146e28d86d680ff 0x1622cbcc2b05bd 0x48c00345998dd2)))) (q (q (q (w 0x17be62984128bab 0x1b7a30fc4d7114d 0x205c2a8463f8162 0x1ae209841100d6) (w 0x154617c86970e45 0x41c06983991941 0xdce1ea837281a7 0x1592321c2490c05)) (q (w 0x128a337c58510f2 0xbac10446798c1a 0xf561ea84ac85d7 0x22ba34bc4bf1919) (w 0xa344fa46dd88d6 0x26aa2cec59d0826 0x16445585a10c22 0x22ac0ca87b28dd3))) (q (q (w 0xa4614889ae832b 0x9418e81c307b9 0x824260803101a2 0x183c2fa86550c6a) (w 0x21dc33b823d02b6 0x1ae426d83af140e 0x2be417685a7097e 0x74c1d841c39156)) (q (w 0x116430683cf16fe 0x2ec00f80210cf2 0x20ec0628361032e 0x70c12d804b082e) (w 0x197411e82c1097e 0xbb427781950dd2 0x1eb44558af91a22 0x1ebc45582ed10ee))))) (q (q (q (q (w 0x2d3c0b883108177 0x177c21b824d081a 0xa3c52d8784818b 0x3143ab86e70536) (w 0x10dc32e82ed047a 0x65405d86e90bbe 0x1f9420187dc8177 0x2ee05d87b8818b)) (q (w 0x134c3494195807a 0xf2c5a384a28387 0xf740dc84ed0762 0x150c2e583130256) (w 0x3120e9c0650ba6 0x1ba427781d309fe 0x34440ca80650cee 0x2ee05d88ab15f2))) (q (q (w 0x22ac17688770f5d 0x1f6423d85a6818b 0x22ac17685a1018a 0x4fc66b40c5807a) (w 0x3120cac4491182 0x31611e8699033a 0x1a620cec1db07b9 0x169c33b823d032a)) (q (w 0x17d20cac8ab05da 0x2be41d786230d72 0x74e45582ed0b4e 0x74c02e829f0f69) (w 0x2ec51d83ff006e 0x22ac2d380fb13a2 0x197411e82ed04b6 0x1766458ca0806f)))) (q (q (q (w 0xebc23581950c15 0x2be40f382ed0b4e 0x17ca0cac0371156 0x1a6432a83f307e2) (w 0x19dc455892f0412 0x4540ce41d383ce 0x82402080d1004a 0x18d433b823d125e)) (q (w 0xebc30786550bea 0x2be40f382ed0b4e 0x1124020c0371156 0x67605d87b481a3) (w 0xf74476813f01a1 0xbb42d380370cee 0x420040d19156 0x34418e81950082))) (q (q (w 0x8f42fa86350d32 0xebc01b81e70cee 0x22ac57c82ed0b4e 0x29cc0e987aa8003) (w 0x33ac189813f0e7e 0xb3c66b828d053e 0x8f400080f113fe 0x2be401b86770cba)) (q (w 0x22ac17680bb0b4e 0x606287b9033a 0x114201bc8f51211 0xc34309838d018e) (w 0x77c102822b0cae 0x116c1f489128083 0x47c1a440c58b0a 0x2b02063c43b1242))))))) (q (q (q (q (q (q (w 0x1a541c640d18a4a 0x6565cf87b6823f 0xb844f684bf01b5 0x176c2cc419d865a) (w 0x127a0e9c059086e 0x272c1d341df8cfe 0x132c3c641e78e52 0xcc404e42058f16)) (q (w 0x20c2115c8631556 0x96e2e582e5024a 0x176214dc3e106c1 0xa6c20842ed8a86) (w 0xa1c36782828537 0x15e46148236861b 0x133a188c84f046f 0x2f9c2dd431d930a))) (q (q (w 0x634581852b02ea 0x99413081b6865b 0x1cb424d81e68663 0x18f419086a90d82) (w 0x79e1f788bb0d32 0x117c0f343498476 0x79e21d87470476 0xd2622f83490edd)) (q (w 0x1c4c42082770845 0x182a13bc70b11ea 0x115422888c108c2 0x13f427d8606874f) (w 0x6b40698022875f 0x3741708ac3072a 0xb940a980d481a7 0x18320d6c12b01ba)))) (q (q (q (w 0x34e095812901a6 0x2c420a41ad835a 0x34c1bc40b1816a 0xa406e81ad0016) (w 0x2d607e82a28017 0x203a069c2fd00e9 0x77446a40dd8d22 0x59c65541ad8652)) (q (w 0xde6334861283bb 0xe42518bb310a1 0xf3e03280e30b9a 0xe321b6c36d18dd) (w 0xbf441140dd81ba 0x1fd45ef43dd8982 0x322c58d43e1991a 0x10dc2ef88cc87ff))) (q (q (w 0x100e26086968803 0x7440948125107d 0x226a0e8c3291a3e 0xadc2a6440d842a) (w 0x1b7c1a58cde856f 0x4da22acb471076 0x954440865d0a12 0x132e0b0823b051e)) (q (w 0x6d60d981f30369 0x1f442e282f90fc1 0x23414344fd8faa 0x2d0c3f2454d8556) (w 0x176614e89708b33 0x17ce3f98b430ff1 0x11c436b827509a1 0x11c627f87e484eb))))) (q (q (q (q (w 0x21a306c1010241 0x14a2311c83b097e 0x115463b465788aa 0x19e60a4818688ab) (w 0x43e11d810f1069 0xd9640383651381 0x209a28dc51b1315 0x5b44318aab0626)) (q (w 0x106c18681b50366 0x12fc353416d855a 0x1b5454641b58822 0x1d5c121836c8cff) (w 0x198c3d887b30f0a 0x1a4601c836286db 0x21343d480570289 0x1dbc39f87970226))) (q (q (w 0x44e1f48b7280af 0x25e202bc69100ad 0x10dc3d588cd07de 0xe4348873f026a) (w 0x6f441241458bb6 0xe241c181bf037b 0x154370849910aa 0x23c44a986c9009e)) (q (w 0x13c40a2884d0f52 0x1a4439f87b30f72 0xe429480650f5a 0x13e2ed86670f62) (w 0x9241c483830379 0x1b8430184df09c2 0x1e5c0278056828b 0x1ea2027c7b703a6)))) (q (q (q (w 0x1eb439f876f0226 0x149c18180b709de 0x1a442ed804f00ce 0x116c62e404f8f6e) (w 0x1d042c0874700af 0x58434c81368227 0x1e143ab823b051e 0x1a7c4f0413785e6)) (q (w 0x74e237872f037b 0x1eb2124c3fb00b1 0x1e9a0e9c24903a6 0x168c2d3810d03d2) (w 0x1b04391844f095e 0x1a6c442869f0d06 0x1ee423783e913c2 0x1643d6410d83a6))) (q (q (w 0x1ebc1fd810d03a7 0xc0e5b68612821b 0x239422781150645 0x21f434185bf0e52) (w 0x7462e981d08713 0x1eca24ccb930f65 0xb2462e44df8aa2 0x1ecc0e887970b4e)) (q (w 0x1a0c391844f05f2 0x11bc4f0869b0d3e 0xf43d683e90f5e 0x22843d54527821a) (w 0xfac5e58c5c8aa3 0x1ebc2378b930ef6 0x43401e87ad07d2 0x27822c0c5510a4e)))))) (q (q (q (q (q (w 0x1ebc23786030d36 0x43401e87ad07d2 0x1a461f589e28bb7 0x176a349c9e7093d) (w 0x1544293810d0d22 0x200c3c845518b02 0x11bc0de872305f2 0x149c2c0855107d2)) (q (w 0x1ebc086803d0f5a 0x15462938784837b 0x11bc6888bcd0409 0xf43d683e90f5e) (w 0x4341f587970a4e 0xfa40ba868e8b03 0x172c18985510eae 0x1e5c2c08543052a))) (q (q (w 0xf43d683eb1326 0x6f430a85d30a4e 0x7ac11b4175821a 0x172c30a84ed01c2) (w 0xf241e585d30a86 0x18c1ee882e81c3 0x283428784c1097e 0x4ac25180e10a22)) (q (w 0x174c29385430b96 0x18e0ba810d037a 0xfa413582b504fd 0x434293803d0f5a) (w 0x2e82070c16b037a 0x130c2d4800905ce 0x38402581a70e46 0xfec2d0823715ae)))) (q (q (q (w 0x185401e87af08de 0xc4c0de80631a22 0x17241e183c90256 0x3860ba810d0ba6) (w 0x11bc2d081a712ad 0x7e42bc41eb87f6 0x7ac0258be303ea 0xf43d780e10042)) (q (w 0xf240de80630c2a 0x4342e985c90786 0x17540e440e182ea 0x3020e4c01d05f6) (w 0x10142058247149a 0x1aac0d3863d0d06 0x1c8c38e86cd0d3e 0x175417182e70b52))) (q (q (w 0xc442908ad7073e 0x38409d81530392 0x16842e483c30792 0x1eb41f487af08de) (w 0x18c688820507f6 0x6f42938615007a 0x3060ba810d0ba6 0x20c409281530105)) (q (w 0x279c060825b0b96 0x18c0ba810d0ba6 0xfa432286b48183 0x3043cb40e19a22) (w 0x18c688820501c2 0x149c086803d0f5a 0x2144251406382ea 0x1262060c5d30272))))) (q (q (q (q (w 0x2592031c7af00c6 0x43603180e180ca 0x11943d5882d0f09 0x5d60e9876f0e7e) (w 0x169c391835b04a5 0x1eb41f48465026e 0x1ee421e8c9d00b2 0x15643b783fb00ca)) (q (w 0x4de031810d0bbe 0x4dc0cd843302e9 0xfec031810d0bbe 0x24e42ef8362826f) (w 0x21620bac13700c6 0x2d3c0ba87ad07d2 0x43409b80630bbe 0x52a086c76f0492))) (q (q (w 0xd6c622869b11ea 0x1643d6846511be 0x18c08685df07f6 0xfa426087a2826f) (w 0xfec02c87ad08ca 0xaa402185548297 0x223c1fd814b026e 0x18c08685df11be)) (q (w 0xbc28280948087 0x159c1ef8225069a 0x740f983351566 0x97c5ce816b05c6) (w 0x6242cd823300ca 0x233446f8a99111e 0x344a04ac5df0866 0x35c2df8137839e)))) (q (q (q (w 0xb9c588871d10fa 0x283c54e826d0986 0x2a6404a89990052 0x1643d688df0f72) (w 0x10c21988cd07f6 0x43403180650bbe 0x10ac244834c812b 0x254246809a81af)) (q (w 0x10c21988cd01ae 0x18c08685df11be 0x15aa04ac7b30087 0x1eb41e68465032a) (w 0x2542d083fb0492 0x26e5c487b0812b 0x20343d940d78e5a 0x10e23283e90086))) (q (q (w 0x10c086c4810f59 0x1ea4021c063012a 0x24e421b829a80c7 0x193204ac4bf0bbe) (w 0x1943dc85a10972 0x3d20a5c063086e 0x3842ac84cb05e6 0x1e140a58757051e)) (q (w 0x1943dc8063086e 0xe0c0ec860681c3 0x13442984e10bd2 0x2543d680ab0f62) (w 0xc8c24081170222 0x1b9c12e87ab06d2 0x8a42668d19033e 0x180433288f30e8a)))))))) (q (q (q (q (q (q (w 0x1b4c42e86e10c5a 0x1ee44cb86c90da2 0xa340b0827100ca 0x10dc52d800f0b36) (w 0x1362ef8b4f0eae 0x1ec2055c0951a21 0x2ac0268535012a 0x170a026c0650f72)) (q (w 0x31b429a86c910fa 0x58402680950f62 0x18c2ef8b4f0eae 0x193407080650f72) (w 0x1362d080650f72 0x24ac297852d0081 0x17e44a0835906a6 0x1c7437c868307b6))) (q (q (w 0x13fc48681610e4a 0x1eb423d84df05f2 0x1ecc2db87b9007a 0x10602687af0b42) (w 0x1afc19086b9012d 0xdc29f897f0e3a 0x1e43d585fb06de 0x1cfc3dc824d02e2)) (q (w 0x10c3d484d3056e 0x1a1c3c2823b0f5e 0x134c4ae804d0b42 0xbcc55c40798082) (w 0x5ec190859d0e5e 0x27e44bf865b0d56 0x1eac1b780371212 0x1e42398475011e)))) (q (q (q (w 0x1cfc0b887850476 0x257415b87b90d0e 0x1ebc12685a109a6 0x10402187a9009a) (w 0xbcc14780f4806f 0x156402187a90996 0x1e63dc87570082 0x115c3d8878f1501)) (q (w 0x1e5c3ab80790f0a 0xdc02687b90066 0xebc181873e8067 0x1eac17a89f1018e) (w 0x17ec31b88ab0d8a 0x5cc3968733058a 0x1c144f785350f0a 0x10c3d487b10b06))) (q (q (w 0x25602687af0eae 0x1e426081b50f09 0x11ec04a80430f52 0x5401987ad0f5e) (w 0xdc02685a10f72 0x169c68c83d2802b 0x22ac42086c306f6 0x1aa435686ab0222)) (q (w 0xfbc4df86a311f2 0x1eb423d80150f56 0x1ebc2d087b90066 0x5601b8757009a) (w 0x1e1411e81d10f2d 0xfbc1b78b4113aa 0xce01e87ad0f56 0xcc24e810f0f09))))) (q (q (q (q (w 0xa342a185cb0626 0x1e5a03cc5d30b36 0x26fc37387ab07d6 0x1b2436988f50cca) (w 0xa340b0807918da 0xf42e987ad0b36 0x1ea401b8757002a 0x10200ac0410086)) (q (w 0x1ea400a842f0066 0x1cbc36c40338086 0x1aa4355812f0176 0x1a8c1a488f906aa) (w 0x1ebc12683ef137e 0x10bc3d5843b0e7e 0x13402187a9002a 0x275201bc0330f72))) (q (q (w 0x27e4686881307e6 0x115c3c2823b13d2 0x1cbc47289ef0f62 0x1ec2020c73f0d56) (w 0x24243c284570eda 0xdbc21d873f0082 0x1ea400a842f0f56 0xdc3d687b90086)) (q (w 0xc4c14240378066 0x285c2df8077055a 0x2ec354872d084a 0x1ee401b87970266) (w 0x10bc3d5836f0066 0x1ea4026824d002a 0x12cc20940158086 0xde3be80588067)))) (q (q (q (w 0x1b14385887d0c75 0x153c24f40418e2a 0x7bc5bb828a80f3 0x1c8c39786fa812b) (w 0x4e41e740978d86 0x134410680268157 0x1a641258144804f 0x31e2df857c8177)) (q (w 0x20c431981250129 0x11a04ac3290a92 0xb7a070c5d10a8e 0x20542f340f58c1a) (w 0x4464728556821f 0x2f0a0a2c46f15f5 0x9dc2c5414b9162 0x5ce30682e482d7))) (q (q (w 0x1ac62941758b2e 0x314c64682be80d7 0x62619b830882f7 0x155a0cac101000d) (w 0x2a1447288ab0f7a 0x22ac420887d0eca 0x66e38687130e16 0x67e55881cf093d)) (q (w 0x17c20d1c4110345 0x1b464141a78482 0x8342a084cc836b 0x23540908284837b) (w 0x726153832900d2 0x104a0e9c3db01a1 0x29943cb406b80d6 0x7ae2df85bb0a7a)))))) (q (q (q (q (q (w 0xfd41fb85ed0f72 0x1c2c301870b10fa 0x1eca0f7c58902b6 0x26843d541f38512) (w 0x173402341f58e5e 0x1b1c20b40478072 0x1ee2102c34b0822 0x1eb401c87b3007e)) (q (w 0x168402787af0f52 0x8a61e68ce6844b 0x11a119c0630f6d 0x892023c5cd02ba) (w 0x896119804700b2 0x339a11bc45b0f5d 0x1343b74247807e 0x89421b88cd009b))) (q (q (w 0x9242ef85b68493 0xc6454042498f72 0x96e4f887ae84a7 0x117c3d583ef0711) (w 0x1aac51587aa84bf 0x9fe16c8ca084ef 0x924112842f0941 0x1282144c2250822)) (q (w 0x12fc26082890d4e 0x802144c249044a 0x1c7443e85bb04be 0x34443dc827104b6) (w 0x94c3f142018f5a 0x24943dc425f9a22 0x97c3d887ad08be 0x89416082890402)))) (q (q (q (w 0x3342100c2490f72 0x13041ba4249897e 0x1ecc2a5876e84bf 0x1cb446384c10eae) (w 0x19c01c87b904be 0x128212fc2010f6e 0x1edc027825f00c2 0x130a12fc2250402)) (q (w 0xa3e11282899866 0x197c3b789730ead 0xb9c18985bf0e5e 0x32041688aa91052) (w 0x104c0258ab71002 0x157c0f0828f097e 0x19c01c87b909ae 0x8043db825f044a))) (q (q (w 0x1cbc291831c83c3 0xb5c0b785bf0762 0x2aa441489610626 0x104c20888011902) (w 0x1ee411284bf0812 0x78410087b704be 0x786112825f0512 0x10bc100804f0941)) (q (w 0x17ba0f0c22503c2 0x5cc4f942018876 0x20ec04e414f829e 0x2aac15784b30252) (w 0xca4112814f1752 0x1a094c1e1008e 0x27cc41f8101024a 0xca4094828b030a))))) (q (q (q (q (w 0x354418400783c2 0x105c2c9834b0b96 0xabc25980331076 0xca403288b5050a) (w 0xce0f08225008e 0x2ca06ac5fd0105 0x35467a8aeb0696 0x322c1a58b4681ab)) (q (w 0x894003803301aa 0x1e0f0832900ca 0x2d4c0c3857b0359 0x12cc41d84170bfa) (w 0xca403282011016 0x78400384bf008e 0x1e00384c1044a 0x1c8a019c04703c1))) (q (q (w 0xdf2023c5a704ee 0x55402380ed09fe 0x104c1a8858f036e 0x1a0417385cb082e) (w 0xb9446a8013031e 0x33d404680931902 0x89428e84bf0492 0x1c156828500ee)) (q (w 0x1edc0f081d10652 0xd12019c7ad0066 0x484023c01d0202 0x147414280330106) (w 0xca400382ad0812 0xdc575400783c2 0xa1404181f7153e 0x1c0058271172a)))) (q (q (w 0x62019c409055a 0x2bac56f403789a6 0x344440f8cf081ab 0x36463e82d9040a) (w 0x54403887b715be 0x35447b86c912c2 0x1ee4005843f0abe 0x1c01b88a7007a)) (w 0xcc1898225055a 0x67 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229256563482677),(1,14757800630218742456355),(2,224854557343762),(3,136903828922551),(4,981891931754954907),(5,14698373279),(6,873801142919995547),(10,16711131189),(12,131957100716251),(13,224855228514332),(19,108201738862866473240772638),(21,139651869827254),(24,13020446739),(25,1121524962626560169),(26,1878069770197835800),(28,16980582641),(29,113945870675642918908911692),(30,2089179),(31,572019281593327701),(32,1697926885017354271),(33,16711131221),(34,106663500800149),(35,631420149095897933972839309467),(36,628941247698915833128269709464),(38,136904298627197),(39,16711950460),(40,382843905034723349),(43,436899197338927154),(44,16711901396),(45,2089050),(46,7932973750639003910292),(47,24026341446),(48,1139547609352544425),(49,16711843965),(50,17114800353),(51,139104932552885),(52,846777347407585433),(53,76473229033234568840495257),(56,139104932937947),(57,77380144848956864553386152),(58,103366643802266),(60,140203773485271),(63,26297014565956549695709207),(65,8633932013241286017178),(66,7464813135786118551241896222769180),(67,1058463023440797845),(68,103373414358607431060406296),(70,873798943896707223),(71,1121514519010918552),(73,873798943896756375),(74,631422266634773354311964909751),(75,15495837047794686459956),(76,103916332425365),(77,1878129699823460477),(78,963859941059395735),(79,6862999512080477683768),(80,1153060609002766549),(82,229260388876347),(84,1008908583192756275),(85,633902378470289159619710763190),(87,22951944259),(88,959374485185831063),(89,117111142949015),(90,29017651170518961222033452),(91,1139547610023633083),(92,8892393620595224207441),(93,8458787376444641308950487441563676),(95,9187564044874709131417),(96,631424684560217574263662002358),(97,75263897371723026096529561),(98,544988887333380116),(99,945879891136960523616319111230),(104,4464621031976413560888),(105,918837140468916378),(107,1725007312492863613),(109,873801142920011931),(110,32039412254177979615526942),(111,1139542662825025693),(112,9408979020254092419255),(113,77078356174458872030478526),(115,981886984288190619),(122,8043636202882311872663),(124,6896328777757587974243245244186668),(127,116558635663509),(129,77682892718092603582914710),(130,123157987205275),(132,67706782585846011698282644),(134,15101255770),(135,9482775010346799071406),(136,1032557458388221129003198824476),(137,67707889633682061141622808),(140,9298014799895232462997),(141,9187437915495692828825),(142,67706893401418442776707220),(143,15053020588593549762626),(144,119857237680279),(153,1144037462735388731),(154,1121528263711842517),(155,1058448728514576447),(156,1153061706232447158),(162,563016480385048636),(163,15384809760547429187619),(165,972894631259185314),(166,235300991754293),(171,1860015785981059107),(172,1144052859924807732),(174,140754468823227),(175,2804202359321729925138),(178,22971509232241996432949276),(181,4464503924089967542327),(182,41376927340970691351000903599480561734),(184,100067638968377),(186,65894058083342404176658583),(187,196820165058595),(189,74961260002882452911833237),(190,215511863255070),(191,100066833408057),(194,1148518522038804630),(196,72544293987514917947080876),(197,70124486759215669169111176),(199,140203773485214),(200,9445854494000183419048),(201,414379000178720836),(202,981888633555632283),(203,1663173),(205,1697926886896443451),(206,1148547110213738655),(207,9408897941714421375159),(209,9298167939327409553501),(211,1787965339506991138),(213,1585320401255505945),(214,77076917053675704140742808),(216,1121528812863398057),(218,959370086871015577),(222,110629920931010478338588742),(224,508960090381574231),(225,1121528813467639977),(227,71939757092565227463319718),(228,77077064627628293817278617),(233,4464621031976413700152),(237,1342130966160039973),(238,824258248953847956),(239,1153061708514386103),(241,1657386792661942317),(243,338958460238946972091117338251691767013400),(245,215529916153983),(246,16913350765),(247,628929759472107184099063906341),(248,109416420715180136038219818),(249,1657456619300962412),(250,25704448110),(251,1121528264315855017),(252,130303403532450),(253,140204712927405),(254,9187564034429348651177),(255,140204713058539),(256,1121513418224058521),(257,195728774144085),(258,1121513418291314844),(260,6369414459848786694579663816376346),(261,210030746918959),(262,24025546799),(264,106398016348957236963983437),(265,140754468430005),(267,131957100560511),(272,1153061708313141431),(273,13221707866),(274,136903426269367),(275,1135035757078741048),(276,1540350933691170900),(277,631424683563845672661119426712),(279,1121516718034206873),(280,1148518522038853782),(281,16913473748),(283,123151544180821),(290,170986541858943),(291,846815672224540997226290962514),(292,129207046168727),(296,563016481055899684),(297,9187446939733753430123),(299,8633886966795557552183),(300,6247289200000490015721345511735332),(301,1711491012092592219),(302,93091900048575592447320089),(311,16980582512),(314,125731495342723915808432178),(317,116556621914203),(319,58639949758828816805052564),(328,4685738737340367708182),(329,544968543952085028),(330,100066833662009),(331,72846562137745039782396073),(332,100063678767129),(333,77380144799408472895013016),(336,92369178271801),(337,29017651170518961221894172),(349,74961259975859206752632996),(354,1040463),(360,1058448729051619482),(362,777464126407284140666438107162),(373,52178243255080958149180773441946755098),(374,9445881516151193477303),(379,2804179850670448672796),(380,1711436585461620827),(382,112162871140533),(384,3136315820689108410393),(389,114857251076368393546211388),(390,7896035226495579611288),(394,6368941558291520307449680810426386),(396,1878137948241305708),(401,2877975834164675854366),(405,1153061708313059515),(406,594275903103757488947036872745),(408,70124671222156655263391880),(409,1153058409912139944),(411,131957302050973),(413,9371792768990950310058),(419,138552692940891),(434,65289927183384523513405550),(438,628946084140064053492831445048),(441,544997684500242511),(442,210022828949631),(444,117580653940344504654872601),(446,563009331613106212),(447,812122519236284851359880298504),(448,963872586918969395),(451,1630362445917413455),(452,124826276762586383515074614),(453,954852741670437013),(455,3136257270044453732370),(462,1153058408100077721),(467,856683826994258540659382435866),(468,36573142359167619555549221),(469,9445872508402115494068),(472,130857655902378),(474,628949711471096374522444972201),(479,1657521483037900879),(480,1080987070098997329),(486,119861130461267),(487,9408979025202498945230),(490,1585329197751697487),(491,1878047777616207907),(492,1585329197751640141),(496,41376562331878459771899134345670221973),(497,196820165124143),(498,871613154393567495822409670677),(501,1148554810352132283),(502,1053962723623387284),(508,1711436585461309485),(510,14021128846213328314451),(511,7932973751190169125026),(512,9187564039926906806453),(513,129206911934613),(518,633898146676441619514552475823),(531,115465033918148490453106719),(554,9298280541412654751853),(555,129207314636983),(561,1531273906789957709),(568,1080987064260730976),(572,76171477274741064618967096),(573,138553095626845),(574,64079931448118265894543444),(575,102266796187730),(578,1794174),(586,11437233557518980227103),(587,14429708378),(589,1540281106178695193),(590,1153061708111732919),(591,17114521774),(592,139653010899158),(593,123159665295518),(594,66526561099826),(596,1148557009912447166),(601,9298014799895232446613),(602,50033617985589),(604,1121528813467664553),(605,8043600163638723928147),(606,120409141239962),(625,76775976992453846698991769),(627,1148557009912422581),(636,15385147566257502584885),(638,14020660535081114017878),(649,1148557009912398040),(652,139104396091548),(653,7969952767039987163177),(660,16108044399),(664,572019280922165327),(665,1720444884227678255),(668,196819762470959),(669,9445881522748665897143),(674,15704514681),(675,1148557008972816567),(678,7158160952250988773529),(681,959367338091905177),(682,101167352053910),(683,8458710699116307488812897407320092),(685,227055258755094),(687,1121523864859762841),(688,233653805088815),(692,14362042451),(695,69824491774007),(698,16108044397),(701,138552223965364),(712,1896152346750787692),(716,72543813863217157588418616),(719,572025879401054268),(729,11363739314099469885459),(731,16107167869),(736,118761551470749),(738,1144052859925086294),(748,544964695325745172),(756,213859441066002),(757,8121057348),(761,76775645036595923336593464),(762,220457182003228),(763,117111143178397),(764,4612194985665668849755),(766,15034138799),(767,544983389372350486),(769,27716632626),(771,213310356422684),(772,216059135492124),(773,217708402933788),(775,222656205258780),(776,138553096568925),(777,213860246470686),(778,1148554810351853737),(779,217708537167902),(780,15975105570906134839331),(781,28454830130),(782,9372022453122037629098),(783,9187559530829721305256),(784,3252501),(785,1121525514261667993),(786,3186967),(787,153387106943006),(788,23576045938027306682605586),(789,213312839983132),(790,3514649),(791,959370087005331609),(792,7017939052736485233372188291481618),(793,123159665295511),(796,4612122918174146912309),(798,28253503538),(799,75263565330337396174299285),(800,3514711),(801,227054654545955),(803,227057674887247),(804,1153061708514468023),(805,3481897),(806,16913399935),(807,3186987),(808,3219755),(811,1121528263040737391),(814,3416373),(815,3449141),(816,1013428125940654247),(817,139650460467263),(819,140754468823221),(820,1540281106178498585),(821,3449143),(822,6863008549516301975608),(823,544997684567212080),(824,227054654545973),(825,1531274456545533971),(826,136903895982233),(827,3416379),(828,95668787273893),(829,1058466321506091170),(830,27985420365),(831,41376562260077937493347080601215369367),(833,3383643),(834,3416411),(836,436899747497435168),(837,3449161),(838,3481929),(841,1153061708514386107),(843,1058463022568456341),(844,27985068082),(846,15705137349),(847,3449173),(848,1080992565644075062),(850,117661972283475),(853,3449175),(855,3219821),(856,1080992568463507564),(857,140204713017569),(860,208915598319661),(861,7932973754488771240105),(862,828761848514101396),(866,3514721),(869,66527701696548),(877,15638159557),(878,4612231004014105788445),(881,3416427),(882,824258248618221589),(885,25637667056),(886,37480832969676653955743772),(887,3187055),(889,4612122917624391098421),(890,9297969753449839927404),(891,4612176944325768675356),(892,3481969),(894,210015243984919),(896,14020088505349865627685),(897,207274049880278),(899,15385147569556842758197),(903,563016481458847800),(908,9445854494002331164840),(909,34155733486841474304090137),(911,563016481123041336),(912,414377900465750066),(915,1711436583582261277),(916,25636626479),(917,210018935758907),(922,7969957327272919892119),(934,563016479579480093),(935,13221437476),(938,140203907621051),(942,1711436583984865309),(946,1711436584387567645),(948,76776087826061569222443177),(949,1139543212782428349),(955,77380144848956864553656488),(960,69826572410967),(970,572017631923200022),(974,6247190154822971281194417232568344),(976,114856808138313647308800092),(990,208915598368813),(994,968378385771700377),(1007,12765583798204147130397),(1012,210015244214319),(1021,23891517517),(1022,210023768522986),(1023,15385070996816761626652),(1024,959373384130732181),(1026,846776796510625849),(1028,66525956866098),(1029,1121525512113922216),(1031,215509513912350),(1034,17114603694),(1035,139104127639708),(1036,27716862022),(1037,10182981076687983411221),(1038,2809977),(1040,3383607),(1041,9187325324954648723604),(1045,1139541013624758459),(1047,113812272791734),(1050,11437260579666835947561),(1051,93694961032856553415655449),(1053,136903627808916),(1056,3481959),(1058,4464382312605236477972),(1060,23892369444),(1061,140201558532283),(1062,14631469139),(1064,140754603065503),(1066,1630365194897940522),(1073,1121496924677259414),(1076,69826169684018),(1078,8120729636),(1082,24025874511),(1084,3088753),(1085,131957100159097),(1086,3383679),(1087,25703686200),(1090,3416405),(1091,27718041840),(1092,544986138151632964),(1095,1153058409979224233),(1102,27918278712),(1103,196828689416406),(1105,495441042678890537),(1106,1153058408234655928),(1107,1121523864994226360),(1108,229256563753020),(1109,3416445),(1111,563016480049299512),(1114,1121500773102297238),(1116,1139515171880214682),(1118,1860056470931521615),(1119,195721459277860),(1120,218259165700130),(1121,139650796011694),(1122,3449209),(1123,3416421),(1124,69827109437496),(1125,193521630584861),(1126,1153058408301519029),(1129,69826572460124),(1134,752757008528485587979675664392),(1138,25636626511),(1139,1558296054712688666),(1141,193521630584864),(1143,27505239355246035083657239),(1145,24025874519),(1146,3383639),(1147,27717001278),(1150,1477242806694764612),(1151,210015244214327),(1152,136903493329049),(1153,8523817022),(1154,3121273),(1155,15238762551872810606626),(1156,188022327271449),(1157,59379802611794),(1163,22951944274),(1164,23891640405),(1172,195720653922372),(1175,208915598762044),(1179,14295400517),(1181,139104396083425),(1182,23891640397),(1183,196821105074214),(1185,1657386792662171745),(1186,1121499673590669476),(1188,68726657941564),(1191,138552223965370),(1194,4464382312605236363284),(1196,8121057316),(1197,1531274456680013844),(1198,1148554810352271576),(1201,193521630584924),(1202,17047617661),(1204,186923487027285),(1207,8120885270),(1216,196819963797539),(1217,4464548965035050205204),(1218,3449191),(1219,8892389092256921264297),(1224,131949919150136),(1226,1076489516310028442),(1228,15101255854),(1229,11437553315291949621270),(1230,196820165550150),(1233,563016481123303480),(1234,195721459048525),(1240,66527701671977),(1241,2877899259225504448536),(1243,62129588330578),(1244,139104395993276),(1247,22951977047),(1253,230905831235613),(1255,195720653414436),(1259,1139543212782231701),(1261,16980475965),(1263,112712626946228),(1268,210015244181535),(1271,25636626539),(1272,1711436585126076507),(1275,1058450378654703791),(1278,188022595969094),(1281,11437481256048577101871),(1283,1711436584387518493),(1284,8744810636617775857818),(1286,132507057873052),(1291,210019204644991),(1294,117659959230615),(1296,819747501359702073),(1297,1540278906014588953),(1298,8707921659766834151599),(1299,11437260581316170539046),(1300,98967321780281),(1301,188022595969046),(1302,1657386792662081613),(1303,1941701),(1305,1558296054712672282),(1306,25300713522),(1308,1531277205324841037),(1309,229253677801525),(1312,2804103275731411501080),(1313,140754468577477),(1316,1270046982970499095),(1317,69292946092181662247332874662478839826),(1318,195721458720809),(1320,25302122558),(1321,27505866598602031528951835),(1327,231461559689266),(1328,38386272807148185243189276),(1329,16107167855),(1333,25637552255),(1334,14021056788617881100317),(1336,27506124907062259125338139),(1339,193520556793933),(1340,2877989335616702365714),(1341,229254281846834),(1342,229262402215986),(1344,27918327915),(1345,1153058409375523029),(1346,210015244214303),(1349,11437233557518980341782),(1351,213860716535842),(1352,6198790603742216781847),(1354,1153058408234410008),(1355,131957099847791),(1361,7010600518157178593430),(1362,216059739791394),(1364,139103993036956),(1365,1121500773102297254),(1367,229253677752355),(1369,9445746394416664510616),(1370,195727567003756),(1371,98966449619093),(1383,139101912670389),(1384,3210053249690054672402),(1385,23018913830),(1386,136904298897604),(1388,959370087072440473),(1389,195720653479981),(1390,123709488275604),(1391,14698537114),(1393,3136257265096450080786),(1396,1153058408234295449),(1397,117658147291287),(1398,12986944727638283100185),(1399,544985588529823794),(1400,68727597793340),(1401,63145226128560052625094479424172425246),(1402,4169446090902155444265),(1403,1540278906819895327),(1405,68727597662268),(1409,72543445203095397673926768),(1411,1148547110146531482),(1412,1144045709810909342),(1416,1711436583985127484),(1417,1139513522209980564),(1419,229253879095315),(1421,828762948025729174),(1422,210015244001311),(1424,1153061708312830135),(1425,23891304484),(1427,1148536114761744543),(1428,1711436583984922653),(1431,1387139475112747028),(1432,131954080358574),(1433,8120844338),(1434,15906414786),(1436,1080992565509873716),(1443,136903627808964),(1446,1139515171880214698),(1449,1671365),(1456,207272439095404),(1461,140204712927420),(1464,66528037658660),(1470,14094852773211485650975),(1472,11363464596172743024660),(1474,94569275646117),(1475,101167216959525),(1476,1878102211830980715),(1480,11073953900),(1482,855785096552456355),(1483,959370086870974617),(1484,103912238424172),(1485,139104060137653),(1486,11476992165),(1489,959366237774971033),(1491,968374537346662553),(1492,1148520721666203814),(1495,11437247068867953737750),(1496,140201558532279),(1503,16107151469),(1504,208923316428892),(1505,972894630520987810),(1509,102266796671027),(1511,59379802628181),(1512,17047716080),(1517,13134568215973757943826),(1519,963877533245440151),(1520,9150593984538508558517),(1524,117111680155796),(1526,130306423758996),(1527,77380661222659848177696918),(1530,968378385771602073),(1531,103915929772194),(1533,9335137999664885350570),(1534,13135468919956313620525),(1537,132507192090782),(1538,139104395993275),(1539,140204713058491),(1541,139101912670395),(1543,1657454962584436833),(1544,140754468872373),(1545,846777897163497635),(1547,100065759666233),(1550,71939794188730202393526444),(1551,136351657132089),(1552,1878069771338784859),(1555,855784546662473897),(1564,9445881496906249781398),(1565,614076899398386931573699428514),(1566,140204713058485),(1567,118211795656857),(1571,64382531563124441716531250),(1575,1765453939111059511),(1576,102815747006615),(1580,139104060276923),(1582,50583239802930),(1587,139646097408056),(1588,195720317902893),(1589,9298240005711566766142),(1592,139651869827258),(1593,12214296627),(1594,206720401080441),(1595,138554573144173),(1598,986394983572717723),(1600,106663500767381),(1601,846776247090618516),(1603,7896062248093947863195),(1605,968380584794800279),(1606,959373385405841557),(1616,873787398487720084),(1618,873803341943267476),(1619,824258248618221716),(1622,940872212810556547104778911772),(1625,129202952257684),(1627,208922913775708),(1630,25637503103),(1631,1080992568463491182),(1632,25301958783),(1633,128651384266808),(1636,12483518613),(1642,1058463023441027221),(1649,7261382436133034192561482596843538),(1653,136351656124469),(1657,139104395993269),(1659,123709353795737),(1660,855784545655660693),(1661,102266662002749),(1664,12544200348022960726045),(1667,828761848514125972),(1669,7158165463547331756181),(1672,15704498285),(1682,139104060276917),(1685,196821104910415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105c0598ab70979 0x13140aa8351128a 0x167c36482e7098e 0x344411287b911ee) (w 0x1c03887b7007a 0x157c05f8018806f 0xa0c0a884c317be 0x2c2aa80370626)) (q (w 0x660198007044a 0x6445386db168d 0x31aa00cc007044a 0x28bc01083b700e6) (w 0x164c2ca835106c2 0x2adc2098205082e 0xc940178adf01b2 0xf43dc800b0626))) (q (q (w 0x1c41578033044a 0x2e00c82a9000e 0xa2c0a8820518f9 0x12cc41d80d915d6) (w 0x6415782a90016 0xfb40038071044a 0xaa4157800b0966 0x1c11280710032)) (q (w 0x105a003c00708ae 0x13ac17182fd0766 0x660c78b088017 0xb8c2768bed05f9) (w 0x72c16b88228067 0x49c00580190066 0x1c2608cd51942 0x4ac00c400b897e)))) (q (q (q (w 0x543b74033800e 0x2c039c7b7006f 0x1d441584ec8167 0xb5c27640bf8436) (w 0x32cc40088171552 0x2cc05f802f024e 0xce01980070056 0x1cc05fc5cd02b9)) (q (w 0x2e02019c00b0066 0x1cbc025876f0cbe 0x8042df841702e2 0x2fc60587b90766) (w 0x2cc17380070f0a 0xc4c01984eb05c6 0x2e26084bf0016 0x64019c3b1082d))) (q (q (w 0x48c25f84c1008a 0x2e003800b05ba 0xcc25f804505c9 0x19ea00cc00b0982) (w 0x12d43b74033839e 0xcc3d687850f56 0x72c41d82db1046 0x1c25f80450032)) (q (w 0x335408c40b38982 0x12fc1008a1c817f 0x35621784c1000e 0x10dc04081e70e71) (w 0x35405f8ca081db 0x2c26084bf0166 0x1cbc11d8a5e817f 0x12a43dc8a6b0ede))))) (q (q (q (q (w 0x10bc05f803900ce 0x1c01987ad0f0a 0x2fe00584c10032 0xcc05b84a90941) (w 0x12fc1008019011e 0x15ec00584c1000e 0x2fc5e1841116a6 0x130425f80b305c2)) (q (w 0x12fc02240198016 0x64005883b132a 0x3b43ca40338982 0x2c4ca40b38b8a) (w 0x1be40f940b78032 0x1ee405987b6817f 0x1d7c47e875a8167 0x1cbc1968b030d16))) (q (q (w 0x164c2c785bb0316 0x1e145fb80b302ba 0xb7c0038c030a46 0x1eb43dc800b09d2) (w 0x63c21b841706a2 0xcc63e801901b6 0x2dc02284130026 0x2e26084bf0402)) (q (w 0x300c00580670c99 0x12fc06d818f0f72 0x2e00c84c1016e 0x1eba00cc0670edd) (w 0x1ccc36287b312c6 0x5742e687b914d6 0x8dc3d440338072 0x1643d68033008b)))) (q (q (q (w 0x1e419540338016 0x10c00587a880f3 0xce01987b70017 0x2e019800b009d) (w 0xce12d80bf0e49 0x1cfa059c5290f5a 0x1eba05bc7ab0936 0xfa412b40bf88be)) (q (w 0xfa445140d58f52 0x8ec06a87c30ec6 0x14a411980670ede 0x1eb400580070f0a) (w 0x643db40d580b2 0x8ec43440198086 0x1eb41f487b90032 0x66003878500b2))) (q (q (w 0xfa411d83010225 0x16c4173876f0f5a 0x1e1400c85cd15d2 0x13c0338059000e) (w 0x15a00cc0430f6e 0x643bc87e30476 0x10c3db804f00ce 0x2c003878507d2)) (q (w 0x663d480590f5a 0x15e21784b90269 0x184076c0150f6d 0x6c43b741138032) (w 0x44e0898019085e 0x1edc2948d110065 0x44c00581f70f5a 0x6600c806100ae)))))) (q (q (q (q (q (w 0x2594027403381aa 0x1644391405780ca 0x259401e87ad13e2 0x1ebc00580331a22) (w 0x146c3ab40d580ae 0x3543db80670ede 0x14a400c80070f0a 0x66019842f0016)) (q (w 0x64019c0390465 0x1ee412987b081ab 0xe43db8d1107d6 0x6606a800b0032) (w 0x19c3db84f30d61 0x2c3d987b10ede 0x3ac65640678032 0x1a14610844f09f6))) (q (q (w 0x26fc34486a91156 0xb043d6847b07de 0x1eac03380390f6e 0x1ebc00587b10032) (w 0x1cbc355890881ab 0x1ee44808cbd0e7e 0x1dbc3d480d5007a 0x2c00387850f56)) (q (w 0x19c01c87b70086 0x177c14d40078032 0x1ee456a834b0c9a 0x1ea421b85a100ca) (w 0x33dc003804f0086 0x13c021876f0f52 0xfbc4db4007800e 0x19e3d587b10f66)))) (q (q (q (w 0x2c01c80710f5a 0x1e00380ed0032 0x28c005c271011d 0x19401e80b28033) (w 0x46c3b740b39a22 0x63413880150e7e 0x1c6200cc7ab0032 0x3560c680390b9a)) (q (w 0x354071882f079d 0x9c400380190f6e 0xec4208401980ca 0x172c217849f0436) (w 0x1c2e985430182 0x100c15c40c180ca 0x135c45386231076 0x9c400c87ab0182))) (q (q (w 0x17340554019831a 0x134c3ab40ab800e 0x1eda06ac42f12ba 0x38e06a80b38166) (w 0x104c5a3863f011d 0x135c28940eb885e 0x35421780e300c2 0x23a00cc0190f56)) (q (w 0x9c400c87ab0c46 0x2c08d81328033 0x2e003879704e2 0x177c452827101d5) (w 0x19ac397872a811f 0x136026804e81ab 0x20d44cd8a910f55 0x1c3cb87850486))))) (q (q (q (q (w 0x198c04780d501c7 0x13420082b50f0a 0x177c0e1859b051a 0x1943dc843700ae) (w 0x10c3d480070f2e 0xe4076404d809e 0x64005404f8ede 0x106c02682a90f0a)) (q (w 0x2c3c24057809e 0x15c45285d3009a 0x202c68883188017 0x202c3d840658f6e) (w 0x1ee400580651502 0x13c02b88a50ba6 0x1edc02187a90072 0x1734199400b8072))) (q (q (w 0x187c119404f8552 0xfc3d6404f809e 0x1ee430f87a900b2 0xaa4005804f0016) (w 0x1c6a01fc00b0f66 0x2a543d4884d008a 0x543db85cd0e32 0x2c02687b30ede)) (q (w 0x1eba027c03d0f5a 0x1841da4057809a 0x8ac33f4065809a 0xf8458d408f90c6) (w 0x13465f40d58d7a 0xe9c22e845081d7 0x11f41f4856e81db 0x1ecc48080590f5a)))) (q (q (q (w 0x1ee4271800b0f0a 0x15ba089c0070f2e 0x1ee44808059079a 0x1c3c281130f2e) (w 0x1aac12341139016 0x1ee43d98a6b0e5e 0x30c1e6803300ae 0x1eb4026800709c6)) (q (w 0x10ec11440c38cea 0x1edc3b48043086a 0x46e33a82b5009a 0x29c4002811f01d9) (w 0x260416281e3145a 0xfa41e0852b07c6 0x24042b783f507ee 0x1be408d80390f66))) (q (q (w 0x1cc435589850d0a 0x1e1450b872f0e5a 0x44c33a87ad0186 0x1ee402684db00ae) (w 0x8ca002c0070f2e 0x8ca002c00509ce 0x240400240c38b9a 0x44e2018412800b)) (q (w 0x1c8c35589bf0f55 0x44c217811b9782 0xf43d6845f0ba6 0x38a089c7b700ae) (w 0x2c33180e3848a 0x1c14682b30552 0xa54071411f8f72 0x38e3dc80070cc6))))))) (q (q (q (q (q (q (w 0x1092091c0051016 0x2aac03b816f15a6 0x1eac189836f116a 0x4a60038a170b7e) (w 0xdbc3c2805f02d9 0x17e009873f1212 0x1cbc4c286ab09a6 0x178c00281230252)) (q (w 0x1eac08987b9009a 0x4a4032800a8253 0x13408985e3023e 0x2c26b4113800a) (w 0x44c4528a830566 0x48c447864c8253 0x44e09481130f72 0x1eb422f86150235))) (q (q (w 0x46e3db8057007a 0x117c091c1c10f65 0xf43d687ab00ae 0x202c060412b8f6e) (w 0x4a4089811b0256 0x14ac0fa8a6a8183 0x17343dc826f0227 0x30606080390cce)) (q (w 0x30426086971075 0x1cbc34f89688183 0x1eb43dc87a914d6 0x110208dc05700b2) (w 0x30c094c59b093a 0x304002804d0236 0x1606080330552 0x21041ab83e301b9)))) (q (q (q (w 0xe84065861b0e42 0x113c25687b307aa 0x18f435b86c3089a 0x1c3cb87850486) (w 0xe41f4805708b6 0x136c02c82330f5a 0x3043d480c1000a 0x31c409384a6800b)) (q (w 0x133c0b788631556 0x1ee4535872f130a 0x14a4222804d000e 0xe40c84033800a) (w 0x173401c80328183 0x1403887ad0182 0x1401c836c8067 0x1c3cb8033052a))) (q (q (w 0x1d5c57a87b28183 0x106c00c884d0f62 0x1e1412180c10156 0x1e5c01c80710066) (w 0x62019c005000e 0x1eb422f87850246 0x1c63db8057007a 0x15c002803f00cd)) (q (w 0x1eb402187a900e2 0xfe01987b7007a 0x1c07182a90091 0xdb2024c04d007e) (w 0x10bc45288cd051a 0x1ea401f85e30092 0x1402680070f2e 0xfe01987b70086))))) (q (q (q (q (w 0x1ee408f80d71979 0x1401987b7007e 0x113c19f8a528093 0x1ec44a483a5089a) (w 0x1e5c3d584ad07de 0x1bc18781d70276 0x22a4360800704d6 0xb9c2d4871d0d06)) (q (w 0x3540478149128a 0x117c00580630552 0x344402b803d0f5a 0xcc3db803f0092) (w 0x294354400b800a 0x18c00c84bb122e 0x1e5c3c28049007a 0xcc3db800b000e))) (q (q (w 0x1eb430a80668017 0xce0058005007a 0x1401982170f71 0x134c02f87aa807f) (w 0x1cbc3558985007e 0x1401987b9197a 0x7f411940338016 0xfe019800b0072)) (q (w 0x242a024c0650235 0x1143d887b309e2 0x1343d687a9109a 0x2c002803f03ee) (w 0x17c03080b280bf 0xacc019803f0092 0x2e48080050016 0x14005852901d5)))) (q (q (q (w 0x1edc0058062800b 0xdc002c0050072 0x4ca005c0390f6e 0x1c3cb804d000a) (w 0xde52980ec8067 0x1eb42e686f30f6d 0xe60038797007a 0xfe3dc800b0225)) (q (w 0xfbc4df86410299 0xfc01e87ad0f56 0x2c3d980070f2e 0x1eca01fc0050ede) (w 0x13c02b405f8016 0x1e5c099803f000a 0x18e002804d000e 0xab401f80650f51))) (q (q (w 0x40c2cd406580c6 0x19e1568091086a 0x17e2038c1290755 0x1843db84550cae) (w 0xf43d6800b00ae 0x19403187a9007e 0x1c2031c00b0f66 0x13400380490b9a)) (q (w 0xab41fd800b000a 0x18c02187b7007e 0x1ee429583648087 0x10c21a87b300ce) (w 0x1ee2021c03f0016 0x10c02f88d3009e 0x1eb422d803f000a 0x18c02b83fb00b2)))))) (q (q (q (q (q (w 0x1edc0308132807f 0x1c3cb8019002a 0x106c01f8785009a 0x317200ac0050ede) (w 0x1343d4884d008a 0x1eb4002803f1796 0x56003801500b2 0x1eac3ab83ef1145)) (q (w 0x4e425188510a46 0x540268bcb0b9a 0x1c01e87ad000a 0x14039803f0f0a) (w 0x11ec31c40198066 0x1dbc00387970f6e 0x2c3d983db000a 0x13bc5e7403380ae))) (q (q (w 0xe742d687a9008a 0x6402680330b9a 0xf43d680150f56 0xba40dd82cc8033) (w 0x2bdc2988a411366 0x28c5e583e707b2 0x19dc39786ab0cc6 0x1cb41ed84b11196)) (q (w 0x2c3d980050ede 0x1ee447f87330d8a 0x1eac00387970032 0xfc3c28057002a) (w 0x8bc3c087ac8087 0x643dc80430f52 0x1eac00587b3000e 0x303c2d64019802a)))) (q (q (q (w 0x1be425188510a46 0xcc51586ad0272 0x1ee401e87ad0072 0x1dbc00387970522) (w 0x1e140408005009a 0x1eac00c873f007e 0x1ecc02b83db002a 0x15457140058016)) (q (w 0xa5a003c405080e 0x172a005c1cf064a 0xb9200ac005021e 0x6662882df032a) (w 0x20c0ea801d0241 0xce00287b4803b 0x1c3445586110b4d 0x5440c340398b0e))) (q (q (w 0x2201fc3290516 0x20c09284c3008e 0xf4145803f0302 0x7407a403f8652) (w 0x26c43bc401d8106 0x1c3437184e10ec2 0x156c38540438b0e 0x740a98018808f)) (q (w 0x6601e8329007e 0x2c845f7821d02e9 0xa40168329007a 0x2ce41278038803b) (w 0x2c436583ef0d32 0xd2c3d5870d0086 0x30ec15f86f50b0e 0xa340e681b90f5a))))) (q (q (q (q (w 0x1d5463b82191752 0xb419481750bfa 0xe60028019007a 0x11e438f85ff0fa9) (w 0x4641738413007f 0x1dc01c8c8705c2 0x12dc10c8ba9051a 0x17f43aa8c77003a)) (q (w 0xf4016832902ea 0xfa01cc0050032 0xa9c39a81ad05ce 0x2ea414680770072) (w 0x31dc00e84b70432 0xca40ba85fd0eaa 0x1400c803d005a 0x89a00ec0050f6a))) (q (q (w 0x122c1a580330346 0xa3400e8c8b0852 0x5d410c81cd1752 0x640168329007a) (w 0x130c0808008803b 0x61410c82df05ca 0x64014801d0516 0x179a004c329007a)) (q (w 0x33e42594019800a 0xe62eb82ec803b 0xfe0028c170f69 0x5aa021c69904e9) (w 0x76c591404986de 0x10a026c64f0bd2 0x90c1f78aef06de 0xcc3c287970f56)))) (q (q (q (w 0x212c245803d0f5a 0x172a01cc039091e 0xe62a180390bae 0x22a021c4a50f55) (w 0x9450182810532 0x13441e38541189e 0x1bbc2f481791302 0x141c30386090c4a)) (q (w 0x22ac420882113e2 0xbbc38687130e16 0x9c457d858505e2 0x136c1fa83f70486) (w 0x106c3d7847b0f6e 0x2ccc3cb82430086 0xf43d685b90486 0x19dc16a40258f2e))) (q (q (w 0xd5c16382c90586 0x514599870d06ba 0x9a2027c5851112 0x33ec02ac4bf19aa) (w 0x15e1468afb05ce 0x114c1a183850379 0x92c16486ef0bd2 0x1a6442086430c0e)) (q (w 0xbc417785070d0a 0x268c38687130e16 0x1ea402b8587115e 0x1eb42dc84db009e) (w 0x13e3cb87af007a 0x5543ab800f11b9 0x1964134826d054a 0x12fc304873f19aa)))))))) (q (q (q (q (q (q (q (w 0xbbc283864b0c5e 0x1c4c1738cfb05e2 0x15c2c388af1346 0x943c2804f109a) (w 0x1ebc23d87970f6e 0x3e2ac8039007a 0xea012c0390f5d 0x1bdc2d340398a0e)) (q (w 0x23144558c211396 0x1edc23d85850e1a 0x3c01e87ad0582 0x280c2a0404f804a) (w 0x5e44c084d1078e 0x210441086ef1182 0x1c2c303860b0d32 0xbcc283870d0e26))) (q (q (w 0x22bc4d1858705ea 0x16e43c28ceb0476 0x15e002803d0f5a 0xb9c0058a29115d) (w 0x1662a1819f093e 0x2bec127803912b1 0x1643d580430b0a 0x11ec027824d00ae)) (q (w 0x156400780250f6e 0x1ed401e87ad09b6 0x27da007c00503fe 0x1362012c49f0b8e) (w 0x1426a4039800a 0x15e0028442809f 0x179202cc0050bc1 0x1415f405f800a)))) (q (q (q (w 0x18e00282bc80c3 0x2f82032c0050575 0x1460f4067800a 0x16002817a80e3) (w 0xa1a039cc8b0515 0x189a041c0910556 0x2064044853d0a7e 0x16141b7870b11ea)) (q (w 0x22e52885848113 0x28a40388183093e 0x1eb401e86ea811f 0x2962e781de8123) (w 0x8343dc86fd0c51 0x245c3d683f3007a 0x9c41b7896f137e 0x1c4c420829f00e2))) (q (q (w 0x161438588f510fa 0xc4c04740ab8ede 0x28a40388bf50106 0x20e3b7829f0e7e) (w 0x2ac3d6853d0909 0x1c4c42089bf11e6 0x23e2c2870b11ea 0x1eaa055ccbd0f71)) (q (w 0x14ea041c08f0106 0x1744110408f8b9e 0x2ce3aa80e08163 0x28201ec03d0391) (w 0x168418540a18bba 0x30e1ca87ac8183 0x1eb2065c3990f59 0x124c3d640d58722))))) (q (q (q (q (w 0x3861cb87ac81af 0x1eb2071c4830f59 0xe4c3d640eb890e 0x36606c87ac81eb) (w 0x1eb2081cc7d0f59 0x1114250410f88b2 0x39622280e48227 0x39a08dc4450735)) (q (w 0x111425340e7888a 0x48611f879c823f 0x1f12091c4390141 0x1c2a094cba7043e) (w 0x122095c70d0176 0x2940f6404987de 0x122c00c4135801e 0x328209ccc77093a))) (q (q (w 0x7c07285b504c2 0x8645a684ed0236 0x12fc64583ff0516 0xb402d854f0982) (w 0xa61978c270052 0x127c27781390aea 0x19e2016c1350ede 0x329c14380bd0342)) (q (w 0x256c210804b00ee 0x1c34385888511ea 0xd5c0c9411b854e 0xfd401b413586e2) (w 0xde272844d037e 0x43a09cc8c10c15 0x49407241459992 0x13740df80ec8293)))) (q (q (q (w 0x536342867705a6 0x5342258449006d 0x186201bc6850dc6 0x5360df815b02f2) (w 0x35e24b80d7005d 0x9a413682a51739 0xbfc5a688b901fe 0x173c04a8b20829f)) (q (w 0x546081810e812b 0x54e6458231093d 0x241a002c0051a15 0x175c324416b8c86) (w 0x5c6277893a82db 0x5ce3c980090f49 0x250a06cc0d9021d 0x12b20bac58510f2))) (q (q (w 0x40a05cc5bb0172 0x32320bdc4bf0982 0x4c0d741859826 0x62e2cc87e2830f) (w 0x21d20c8c4b70825 0x161401941938a5a 0x68e17f8ad8832b 0x16e40d6c6631205)) (q (w 0xa340d180330363 0x9cc02141b9807e 0x30fc3dc878500b6 0x16a0dcc1b9007e) (w 0x1ee43d58195008e 0xa340d181b90362 0x11e019803f187e 0x6bc09382150671)))))) (q (q (q (q (q (w 0x1aec0c08127850e 0x68e207835f0296 0x49e0c081271729 0x1464208842d00bd) (w 0x16c42da806f0696 0x6161468269030a 0x51409380f51919 0x60c06b40f58132)) (q (w 0x7741af8c8b050e 0xbfc56780f5082e 0xa3461f8013030a 0x60418640f5808e) (w 0x4c02781b68303 0x8c0b482a0835f 0x18bc134826700de 0xcc023828d159e))) (q (q (w 0x99c554887a8363 0x6c400f8033051a 0x60c59841b799e6 0x4c02781af0366) (w 0xa840db8cf3009f 0x6ce14680470066 0x55404c874f082d 0x6dc17f80330366)) (q (w 0xa34683409999ee 0x6ce023855300da 0x15320dbc81d1455 0x328408280bd0342) (w 0x59c20b835f011a 0x154c036862f0366 0x6c404c8047051a 0x2f602b8412811b)))) (q (q (q (w 0x41602b81810295 0x18ca0c0c1b70f55 0x1dc0c0814501aa 0x2f40458313050a) (w 0xcc04680990362 0x17a03bc28d008e 0x2e6c2d880bd8a32 0x26400f80d585fe)) (q (w 0x99402741a18362 0x26402f85ad17da 0xa840d08077030a 0xa340238033011a) (w 0x15c4198404f8362 0x32341a783bd0ada 0x49e13281270346 0x3920d1cc0317f5))) (q (q (w 0x322c35d8ca1194a 0x49c0ee841706be 0x3d402785171822 0xcc150801f030a) (w 0x1dc0098047051a 0x4e04681b10342 0x11c009832f093d 0x8e45c881ae803f)) (q (w 0x934016801f184e 0xa840098c3d0042 0xa340238033011a 0x23415081050362) (w 0x11c01981b10132 0x33541364013851a 0x30c0a2401f897e 0x13e0a58022808f))))) (q (q (q (q (w 0x16d45548b350bed 0x2360a48ca080ef 0x2b72014c029093d 0x10b405e40998806) (w 0x19c20b841100de 0x2f42ee8374817b 0x231c43e84c506a2 0x13bc2c3870d0e16)) (q (w 0x4c3dc85b10b6a 0x21f43fe40bd8066 0xdd2072c58d0e16 0x34207ac5f310fe) (w 0x1f8c3f2899d06ee 0x4166398b3281a3 0x1eca068c0d10315 0x210406887b103a6))) (q (q (w 0x13bc068c58d0e26 0x30f45b580330026 0x1da05ec0bd0b6a 0x5d203bc0bd097e) (w 0x1ec43d985750a4a 0x51434e8410817b 0x52634e810e824f 0x2da0bac5690d31)) (q (w 0x1e142c6870b11ea 0x105c0c88a42816f 0x49e0938412830b 0x1dc17f866318cd) (w 0x6120c5c0130066 0x2b3c17f80c3028a 0x10b4381858c830b 0x1acc33383b91566)))) (q (q (q (w 0xc1c01980130ba2 0x62c61e8077159e 0xcc05e87ae8323 0x6860c8818b187a) (w 0x181c31581d90ac9 0x81c06680c9009a 0x90c16682cf0286 0x1ebc3cb83db144e)) (q (w 0x16c1cf87850f66 0x1c3433b88c709b6 0x1c2c41087130df2 0x18240be404d8b1a) (w 0xe7c33785630a06 0x157463486088193 0xe7c064808502fa 0x210437c870d118e))) (q (q (w 0x2161ed858d0e26 0xc5c042813111d5 0x1cfc3d987850f2e 0x1c54362804d0f5e) (w 0xb9c01980130b1a 0x6440c58c3d05fe 0x13603b8acf0342 0x264208835101e9)) (q (w 0x2160198013085a 0x26603b8185113d 0x27f4321836700fd 0x191c29983ef1456) (w 0x1cfc3d987970f56 0x21f447a80990f72 0x1634389870b1082 0xbfc0198013010a))))))) (q (q (q (q (q (q (w 0x250a042ccf300ee 0x1ecc54b87af0aea 0x163433387130df2 0xcc00987b900be) (w 0x11c2094099810a 0x2bc03f4047824e 0xc6c1f78a2b117a 0x1cfc3cb87ab0b7e)) (q (w 0x1c2c43e88f50f72 0x52c09d80470b12 0xbfc019801300ae 0x11e0428077159e) (w 0x35c0d18a251545 0x130425f8c8b092e 0x21f405585170186 0xcc00985890e16))) (q (q (w 0x1dc567830505fe 0x1fe02680470132 0x12fc66a8c8b0119 0x21618382ff0982) (w 0x1624385887d0156 0xcc009804700fe 0x105a023c04d00ee 0x30e45ef809d1902)) (q (w 0xeec245848f0922 0x1fe56785d10d66 0x23638588f5137d 0xcc00987ab0b12) (w 0x34204cc04700b6 0x1fc04c802d010a 0x134023805b187a 0x1dc0198013049a)))) (q (q (q (w 0x2a1447f8088805b 0x1eac2c6870b10fa 0xbfc00987b90f2e 0xcc0168c3f0146) (w 0x280c0f1404780ee 0x12541b589b31482 0xf6c3ef88eb0486 0x1ebc3c283ef13fa)) (q (w 0xbfc3cb87ab0f66 0x1a1402d80a3073e 0x208438986f90e1a 0x1c54362870b11ea) (w 0x30f461f8cf70b1a 0x1dc567802d008e 0x105a023c0330026 0x11c2a981551092))) (q (q (w 0x1b42c6870d118e 0x4e0098033005a 0x4c3dc80711321 0x2084063402d8066) (w 0x1c42c4870b10fa 0x282023c6630026 0x11c019404d885a 0xb60168c05009a)) (q (w 0x11e009807101c9 0x10e4026c4c100d5 0x21f4023802d142e 0x4c03885870e16) (w 0xb2023c0330f72 0x311a016c0470246 0x147c1dd87850476 0x1dbc35981fb00e2))))) (q (q (q (q (w 0xb45b582e70026 0x41c49b85ea808f 0x13bc5b58047102e 0x11e019802d0d66) (w 0x11c359876b16d5 0x221c385402d805a 0x88c20b40478b0a 0x1612035c1070202)) (q (w 0x11c0194071811a 0x1ee40418990808f 0x24ea03bc0330026 0x11c20b89b913ae) (w 0x11c0b884c480ff 0xd442c4870d118e 0xcc009808300fe 0x1acc2a3818880ff))) (q (q (w 0x23c5b580b303f6 0xb6009802d00fe 0x1fe00980831985 0x43a042c0330f72) (w 0x44c044c0c302f6 0x21428685b51816 0xca046c077005a 0x32c043408f80fe)) (q (w 0x105c208814500ae 0x14342da89df16a6 0x23403b802d0026 0x245c1c04085810a) (w 0x276c12a40878afe 0x197447a808703de 0x1dbc2c4870d0e16 0x21404680130106)))) (q (q (q (w 0xcc03b808f0a1a 0x30c62c40778f72 0x73c02f81a30a1a 0x125c06b808f02ba) (w 0x2163dc802d00ee 0x58c1a886ed0989 0x1e1411d8293188e 0x1b1438688c70356)) (q (w 0x1dbc39f85890e2a 0xf1407640878106 0x181c31a8613019e 0x2cbc4aa81630bea) (w 0x105c58e804b0ede 0x11841e883b70962 0x6a40d280b90aee 0x924145828500c2))) (q (q (w 0x12fc01887af010e 0x16d41738c0b073e 0x16ec26083130a46 0x21f436287290b7e) (w 0x1c2c38a865d0d0a 0x1dc2d085890e1a 0x156426d80850582 0x23c0ae805f0a1a)) (q (w 0xc6009802d0106 0xc4026c4310099 0x1ee4019808f00ee 0x21601981ad0063) (w 0x14342da806b0611 0x60c29181c714d6 0x240c09988c90626 0x21403f80d70f2e)))))) (q (q (q (q (q (w 0xc42c4870b10fa 0x4c016808300ee 0x142c4ac406b8066 0x15640f786af17fa) (w 0x330426d8a6b03d6 0x197443e86c514ee 0x1c343858715118e 0x1dbc3cb8195047a)) (q (w 0xb42d080830f5e 0xcc03580310026 0x1c43d540318f72 0x24f2035c03100b6) (w 0x1ac01940718a02 0x23040298b2e80d7 0x14e1fb861719c6 0x12fc142815300c1))) (q (q (w 0x18619484c10492 0x23aa03bc46115d9 0x1dc304880f025e 0x1cfc030878507c6) (w 0x64c56d804d00e2 0x1ebc3d980bd07b6 0x2104035876f00b6 0x231c38a86c50e26)) (q (w 0xb404185870e1a 0xcc0188c070026 0xfdc5388314809b 0xe1c27b803680c3) (w 0x16c417380610a6e 0x53429c80bd0b9e 0x1c5c3c287af0f62 0x16c53d86e30cee)))) (q (q (q (w 0x1c4c42087970d32 0x1c34463865d17fa 0x1dbc0268bcb0b0e 0x4c01680830062) (w 0x185c09088c0806f 0x1c40c9849500a6 0x3c3d983e311d6 0x20843628bfd006e)) (q (w 0x197453d86991082 0x1c4c3858715118e 0x1ebc3c285870e1a 0x1dbc02d83fb1796) (w 0xb4041804d0062 0xbac30540378026 0x8f44608a530ca6 0x484097805280c3))) (q (q (w 0x1c40c9806102ee 0x2ff405e84db11d6 0x1a6442086c50f66 0x231c32e867714f6) (w 0x1c343898715014a 0x1ebc11e85870086 0x16c1fd80370f2e 0x20c02680310ede)) (q (w 0x4e0198013005a 0x69a016c9bf0f99 0x3fc5044031847e 0x4c3d440378716) (w 0x1361f484628087 0xda029c2d1005d 0xbfc58982670562 0x186071802e806f))))) (q (q (q (q (w 0x3402035c0c30779 0x182a038c3e908ce 0x4343d540778062 0x1c3451d83e907ce) (w 0x1e5c3b780830b1a 0x11c0218cf3180a 0x21606a807f8066 0x392043c2ff0b5d)) (q (w 0xcdc042808d8106 0x214043808c810b 0x2cca042c07f00be 0x6fc043c80f154a) (w 0x2a1429985bd0596 0x1c2c371887d10aa 0x1e5c1b985850e1a 0x1ebc54b87b10f66))) (q (q (w 0x1fc04287b90f52 0x2322042c0330026 0x1ee453186670106 0xcc042807f00be) (w 0xcc2a287b880bf 0x2362368210810b 0x17c0d6850d1735 0xf5c043408f810a)) (q (w 0x1c2c43e870d11ca 0xc7c19080878b12 0x1e143b7823b0b7e 0x1624385887d0f52) (w 0x1ee4009808f0106 0x8c07080d8811f 0xb8c19381cb005e 0x2241688c0b05c2)))) (q (q (q (w 0x1cc2fe409982f6 0x8425f8c1d0982 0x2fea039cd250186 0x2640398c1d0432) (w 0x143469280c30042 0x22c18985bb0a46 0x1fc2c2870b10fa 0x8602f80850f72)) (q (w 0x20c3b7823d010d 0x21f454287e90042 0x1ee43cb85850e16 0x4c04780990f52) (w 0x372010c033010a 0x113439488e5067e 0x21f4362808d080a 0x1c5402088850d0a))) (q (q (w 0x16141f4870d0e16 0x4c3d487af008a 0x8404284db00fe 0x84a010c0330f72) (w 0xfa423f80418ba2 0x17e010805b0086 0x12c3a58155194d 0x92c203800712b2)) (q (w 0x2ec34c801708ce 0x22141f486430fda 0x1c2c463820300b6 0x148c3d485850e1a) (w 0x1043cb805f0162 0x1acc2778cf30026 0x1b9439f40418042 0x92c003840702aa))))))))) (q (q (q (q (q (q (q (q (w 0x190c00b8467098e 0x4ac46388850d32 0x1e1f4870d0e16 0x842e886670081) (w 0x57c01b875e802f 0x119c58b80df1736 0x12c4c184070f1a 0x13417f8b13100a)) (q (w 0xd5c5b88155110a 0x161438688c71252 0x16c3d9804307d2 0x1e5c00b80130042) (w 0xfa408240378f62 0x8402d8043006e 0x53a01bc021187a 0x4c17f8329007a))) (q (q (w 0x1494003403d8042 0x16142ba87b30f2e 0x30f43d8805b0f52 0xdc01e80130042) (w 0x16c0098044800f 0x26ca01bc021002e 0x12bc57b80f307c6 0x1e1405b87ab0146)) (q (w 0x23d4389884107d2 0x1c5436283d50e16 0x9a414680370b0a 0x16c3d980c50096) (w 0x1ebc0108007001e 0x10617f8043002e 0x63c02080250655 0x1c01082ff033a)))) (q (q (q (w 0x1ea41f4847e804b 0x94010805b0026 0x10600b87ae804b 0xf94096811b0e79) (w 0x1c2c47a879b095e 0x221420387150d8a 0x23ba02fc3e90e1a 0x6042578a3307ca)) (q (w 0x9c42fe805f0f56 0x1c2c47a8685007a 0x221420387150d8a 0x9400b85850e1a) (w 0x8402d83e9006e 0x422020c0410086 0x2e140fc8b2701ce 0x9a41368069054a))) (q (q (w 0xa42d58515102e 0x101c0258041093a 0xfa42c2870d110a 0x1c02d80370086) (w 0x9401e80170042 0x2ec461340078066 0x202200bc48f102a 0x2f6a012c7870476)) (q (w 0x180c11d82410d42 0x231c442802500e2 0x20c2c5870d0e16 0x943aa866c804b) (w 0x16c2dc80130d4a 0x1c010876f0106 0x572012c0210916 0x1a9451a40298ba2))))) (q (q (q (q (w 0xa45e5848b0b16 0x20c2dc8013004a 0x1c32012c0070042 0x8f402d801314fa) (w 0x1dbc01280b30f2e 0x20c2c58021000e 0x962012c033000e 0x8ec3ff80510ce2)) (q (w 0x1143c28983080a 0x1974385804d0f5e 0x22143d4807107d2 0x1dbc02d85890e1a) (w 0x8400985a10106 0x292a014c007004a 0x9041c0845b026a 0x25434c823d0152))) (q (q (w 0x1c41f4800f014a 0x1c3b7888500b6 0x1dc12c40378042 0xd5c3d98671139e) (w 0x101401b87ff071e 0x1ebc0228a390ce6 0x23d402183e900e2 0x1c2c46388850cba)) (q (w 0x4c2d085890e1a 0x20c010876f00b6 0xcc0148007004a 0x1dec11d8698800f) (w 0x19a419140138f22 0x9600387b68043 0xa62c280350e19 0x90457183a910d9)))) (q (q (q (w 0x26943038a8f1666 0x22ac35c88c70e9a 0x1c341eb85850e1a 0xa7412e40358b1a) (w 0x108c013862902c2 0x8ec1208ad10aae 0x19745998aaf16fa 0x1c3445586b911ea)) (q (w 0x1c2c43e820b11ca 0x9e2c287131082 0xbd445780fb1089 0x17a41a18426806f) (w 0x16fc30385570c62 0x19f400086850eba 0x2abc10588ab0d72 0x240c08b896e807b))) (q (q (w 0x181414f80108083 0x184c1bf8a79006e 0x13442bf80410aae 0xdbc01383f107e6) (w 0x1c3445586b90d1a 0x1c2c43e820b11ca 0x462c287131082 0xd2013c75d0219)) (q (w 0x1ea43b780250106 0x79415140358066 0xde07e84c70ff6 0x1a64338823b02e5) (w 0x10e003870d0e16 0xf2010c0210b7d 0xf61f786990482 0x156425580110f55)))))) (q (q (q (q (q (w 0xc9400e84148023 0x8b40cc899902de 0x18244f486590f0a 0xd443cb80270222) (w 0x446381610992 0x82c2ac88ab0d72 0x1d5c003842d0cfa 0x210432580350022)) (q (w 0x1c34385887d0e26 0x943b785b70b0e 0x29842df40118f72 0x22ac3de88e50cfa) (w 0x7417886dc803b 0x161c385887d0e1a 0x16940f284c6804f 0x2c4cc40458a12))) (q (q (w 0x42c4f48c030f0a 0x1d743d887ab0aae 0x1dbc3cb84f9007a 0x23d425583fb004e) (w 0x1c3446388ab008a 0x21f4389884111ca 0xba01ec5870e16 0x5ec07185bf026e)) (q (w 0x13e43cb87b101d6 0xfec01e876f0002 0x1c2c43e870d0956 0x4401a87b90b0e) (w 0x4e405a4011804a 0x16943fd815b01fa 0x13fc3878707117e 0x1c3445586b9118e)))) (q (q (q (w 0x16dc3fc402f8b0e 0x940088159005e 0x1c255803507f6 0xfbc021858c8023) (w 0x1c007805b0faa 0xf6008876f0916 0x22ac263870102e9 0x1dbc02d889d118e)) (q (w 0x10c349809e8087 0x3c2eb803d1a22 0x13fc38340118022 0x321c58340138026) (w 0xbc3d9403d8652 0x12ac3b78011004a 0x17a2008c03507f6 0x55c26485b30682))) (q (q (w 0x117c1c4404382c2 0x1764021881a8097 0xe3422840438afe 0x268a026c3f508be) (w 0x172028c50708e6 0xc40bd833d0232 0x1e5c3c286990096 0x35a018c0070002)) (q (w 0x10c02687570016 0x4540e284c10062 0x1e5c3c285230626 0x23242df89ef0f62) (w 0x82c47286850cba 0x4444f486070002 0x1c2c43e87131082 0x183c32a860b0c42))))) (q (q (q (q (w 0x11433e801b0d2a 0x161c38688ab118e 0x281c3d7400b8f5e 0x6e2c3870d1156) (w 0x2e00d83fb0015 0x44400580410f55 0x22ac46380450036 0x21f438988410e1a)) (q (w 0x1c3db85870e16 0x4401a87b90ede 0x1f8a005c00717a2 0x22ac68889f109f2) (w 0x161c38687b70037 0x16c008803507f6 0x1c005800f0ede 0x51c10781c48063))) (q (q (w 0x56c0bc898104f2 0x4c3c8857f1182 0xb9c32a87d1033e 0x169c305860f0076) (w 0x1444f882f90f42 0x2084389884108be 0x231c02280010e16 0x161c38688ab0eba)) (q (w 0x626d876f00b6 0x6c000802f0fc9 0x1dbc02d803507f6 0xc42c3870d0016) (w 0x600387b70022 0x62005c007061d 0x1c02c4011800e 0x66003894e8027)))) (q (q (q (w 0x13f200dc007068d 0x1c00a402f800e 0x1e0038008802b 0x3ac0bd80e300a5) (w 0xc649f87ce8013 0x22ac3b28a850221 0x741788b28806b 0x28ac52484ae803b)) (q (w 0x1f40be403b91ce 0x1060bc898104fa 0x1efa021c0eb00c1 0x12e4f885a308ca) (w 0x601980830001 0x66c2c2404d849a 0x1463cb87b90f5e 0x92029c45f012d))) (q (q (w 0x166086805180a2 0x1e5c02c80270f71 0x17627f8ab480b3 0x40b48167009d) (w 0x16602c8024809f 0xd5c30383fd02d5 0x169426282f1016a 0x22ac022870b1346)) (q (w 0x17e2c3870d118e 0x18602680f91621 0xc5c0bc8ad11445 0xfcc41b8baf1516) (w 0x1c2c34c882111ea 0x90c040858b0e1a 0x190c568841e80d3 0x50c268407191ea))))))) (q (q (q (q (q (q (w 0x15fc20e820905a6 0x1cfc056807b00e2 0x3c407b87af19ee 0x194417888af01f6) (w 0x1eac542880f0222 0x9c01a805f09ea 0x19f433b80590f2e 0x22ac02287150c5a)) (q (w 0x2394105870d118e 0x1c2c43e87131082 0x1ea2013c0010b0e 0x1e5c54281110e4e) (w 0x210443e8045004e 0x1c4c38588c71156 0x943dc85870e1a 0xd60268052804f))) (q (q (w 0x134029c04505ed 0x344405f89a280b3 0x202fc02700b6 0x1a439f407199ee) (w 0x5c00040698f56 0x1e0c024879a802f 0x12403487848093 0x1c402d848b002e)) (q (w 0x5e013800f00be 0x192024cc3f0001 0x131c497815505ce 0x22ac4638d110f3e) (w 0xfbc34c8c730002 0x5c02d80490f56 0x9c007805f02da 0x17a032c5870e1a)))) (q (q (q (w 0x17e013800f02da 0x1c34013800f0135 0x5c032805f00c6 0x268a00bc5870002) (w 0x5c013805b0036 0x94013800f1a22 0x17e13d8bc0802f 0x1962c3870d1156)) (q (w 0x1c3445589bf005d 0x2f02034c70b11ea 0x161c38688ab017e 0x9400b802700b6) (w 0x1de00b87b280e7 0x1eaa02ec42d00b9 0x13fc1df856106f2 0x23d438988410df2))) (q (q (w 0x231c02d805d0e16 0xfe4303870d0e7e 0x1cc03880770f2e 0x22ac5e0846b08d2) (w 0x16c00b85870e1a 0x19402d405d804e 0x9402e8017004e 0x6e00d85a2802f)) (q (w 0x61a013c9190f51 0x99c00582350cc2 0x33dc21685c1009e 0x29c4b7400b8002) (w 0x2a14472836f06fe 0x1e5c3d5873f0fd2 0x1a342558559002e 0x1614385887d0e26))))) (q (q (q (q (w 0x5c146800b19ee 0x743cb400b8002 0x1c3438588ab10fa 0x2c3dc401d8b0a) (w 0x74086400b80a2 0x44200ec0510f72 0x1ea43de8a8514da 0x221445587970f56)) (q (w 0x1c4c385884110fa 0x743dc85850e1a 0x2662005c0250016 0x2bca00ec0010252) (w 0x1ef43f48a850cfa 0x22ac44287970f52 0x1c34385887d11ca 0x1eac03880250b0a))) (q (q (w 0x2c15087b9003a 0x1ee2005c01700a2 0x12a005c00b035a 0xedc033401d920a) (w 0x2c023404b8002 0x14618989028017 0x45788b8712b1 0x23d4034802c80bb)) (q (w 0x72032c5850e16 0x17c02d40699a22 0x161438688ab0016 0x6e482801a80bf) (w 0x344400b828d00b9 0x2fa2005c00b001e 0x12fc02a8cd50032 0x16143868b890f62)))) (q (q (q (w 0x40128017051a 0x2e012800b00be 0x1c7c3fd80fd00a5 0x2c1608d11196e) (w 0x161c38688c71156 0x22ac0304017809a 0x2240604019910a 0x22ac00582e705fa)) (q (w 0x17e00085850e1a 0x2c0bd805105c1 0x1d446182e080a3 0xd7c081406180be) (w 0xbf404484170292 0x4036862f03ba 0x17e02f805080e7 0x161438688c7004d))) (q (q (w 0x1ee402f80279a22 0x1ce005807300ef 0xbf40448d1115e1 0xac40058ad905ce) (w 0x5ec030407b8002 0x1ec01380618016 0x50434c407380e6 0x10c06180d280f7)) (q (w 0x10e000817b021e 0x22ac65b8919006d 0x2bc42c2870d118e 0x2c0218d110956) (w 0x1ea2039c02500e6 0x2fc57d407d8052 0x41588ad905ce 0x206051807c80ff)))))) (q (q (q (q (q (w 0x1ea203fc07300fe 0x28c014800119ee 0xa6012807300fe 0x2c16087fb00a5) (w 0x1ce02685a301fa 0x49425183c90eed 0x65c0878b5317da 0x1b40098c3f00ce)) (q (w 0x1dc01480010072 0x2bc42608d1080cf 0xa9c31786bd05ce 0xb203bc00100da) (w 0xb6000845f187e 0xcec30e802b0819 0xb9c5cb8b9d05be 0x4c005802d115e))) (q (q (w 0x5fc2c2870b11ea 0xa401c806700ee 0x28c033807d0002 0x2c16080528057) (w 0x161438688c71156 0x11dc0268d1115e2 0x344457880fd006e 0x231c255800b0012)) (q (w 0x142004c5850e1a 0x2457d8cb705ce 0x1ee42c2870d1156 0x344403940098056) (w 0x2c0218d110e3e 0x162438688ab118e 0x34441be402d82fe 0xb9c20c83510982)))) (q (q (q (w 0x154c31786bd02aa 0x4153806d0872 0xac01480090102 0x146038802a8013) (w 0x2401580810059 0x2601280510052 0xa60008b990369 0x5544f882510fc5)) (q (w 0xb9c3868b971156 0xa40bf871f0b12 0x3444005800700b6 0x740008009001e) (w 0x24007805b1a22 0x240058755004a 0xae15280008013 0x2016c1670001))) (q (q (w 0x1b4000405184c6 0x19e037800080a7 0x2036c2fd0001 0x320c000406f84ce) (w 0x1f64c3800080e7 0x203fc04d05ed 0x1340b240819746 0x20e3178000809b)) (q (w 0x2042c1dd0001 0x2f0c000408799aa 0x15602a80008117 0x2592000c01f0001) (w 0x259200fc00900b6 0x1e4034408d8012 0x2c024801f011a 0x542008c0090022))))) (q (q (q (q (w 0x105c061804986be 0x15d42388afb08be 0x14c0048029010a 0x2c041806d05ce) (w 0x124035406980ee 0x1b4032804b0186 0x20401684ef0aea 0x24005802900e6)) (q (w 0x242014c0530022 0xe8c2fa402d90fa 0x3bc31a81e9089a 0x239c01d85a707de) (w 0xb0422f802f13e2 0x1ebc017c0090016 0x23d438686851156 0x1c2c01687150d8a))) (q (q (w 0x1a4014817f0b12 0xba014c0090022 0x22ac34288f50d8a 0x1c34385871508e2) (w 0x440048585003a 0x2efa008c029003e 0x6c00f40098012 0x94004801100e2)) (q (w 0x1b403a80d68013 0x472008c08902f6 0x1b401182e100ce 0x10c03e808902f6) (w 0x1ecc00dc00b0012 0x21c13f401d9a22 0x92425f8055050a 0x200fc02b0982)))) (q (q (q (w 0x2b74027806f00a2 0xb9c01a87af085a 0x155c074846b115e 0x1e14472850913d2) (w 0x2104462870d0f72 0x161c385887d0e26 0x740058d11003e 0x239410580208047)) (q (w 0xb043dc873f0f56 0x1eac24d80090016 0x8c014c0090e7e 0x1c2c420887d11ea) (w 0x8e00e85870e26 0x24005801f007d 0x21f447a8028803f 0x1614389870b1082))) (q (q (w 0x3444011801f0053 0x3c3d9401d803a 0x7627f8d11003a 0xd44208842d0f5d) (w 0x231c4d1845f098a 0x7e63a803f0e1a 0x74011c02b00b9 0x17d4001807a805b)) (q (w 0x131c02287fb009a 0x22ac2d280fd118e 0x31d401f870d1346 0xfec0c68009005a) (w 0x161a001c41b003a 0x8c00f402d96c2 0xe00e80090006 0x11c00180290035)))))))) (q (q (q (q (q (w 0x2402b802c8037 0x1f5a00fc009007e 0x12ac01b83ef0062 0x4f40a08603003e) (w 0x1fec02284c7009a 0x22ac42085a501fa 0x1c34389870b118e 0x2401f8c751346)) (q (w 0x63400d802307f6 0x63a00dc003003a 0x12fc14280150126 0xac2608329007a) (w 0x1043e84015801e 0x180c1f787850e86 0x11402686090282 0x11a44108009098e))) (q (q (w 0x22ac02d89a308d6 0xfc38587131082 0x2463a870d118e 0x634005800f002a) (w 0x5600d8003003a 0x180c1f7844703e1 0x1140268141027e 0x1b8c2358469098e)) (q (w 0x1c3438588c71156 0x1c01f8c751346 0x634004800b002a 0x6c02d8003003a) (w 0x7a41d680188007 0x161457d88890e1a 0xfa4232800b0582 0x1c3445584650b46)))) (q (q (q (w 0xb4406b40158b0a 0xc0bd804300c2 0x543d440198016 0x6400ec0030037) (w 0x10c02f87b88033 0x6401480030016 0x6400180268033 0xc00e805a8007)) (q (w 0x15cc1e4811e8007 0x36c5068c030072 0x12fc0028ca1001a 0x2c00884c10492) (w 0xb9c02a40058026 0x2403182a1115e 0xc00280bf0006 0x22a002c00b0022))) (q (q (w 0x1421684c1097e 0xb8c5ce8000800b 0xa4044817b00da 0x60058003000a) (w 0x434002c7b900be 0x12006c0010036 0x82002c00b0086 0x23d4695820b0936)) (q (w 0x1f243dd884110fa 0x54389870b0e82 0x2400582c10b0a 0x11c000800d000a) (w 0x2415080168003 0x162000c0010006 0x34442d2800b0582 0x268c2358469001e))))) (q (q (w 0x1c3445588c700b6 0x2c0038a210b0e 0x3c68880030012 0x1fa002cbbf0002) (w 0x2c1608757149a 0x268c2d2846908d6 0x231c45582a1000a 0xc00485850e1a)) (w 0xcc012800100b6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h89 h96 h100 h105 h110 h111 h114 h115 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have u51 := (R (R (R Z4096 u32 32) u96 96) u115 115)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1113 7),Z2126,Z3339⟩,⟨Z484,(R Z1348 u59 59),(R u111 Z2409 111),Z3613⟩,⟨(R u70 Z667 70),Z1516,(R u50 Z2765 50),Z3837⟩,⟨Z926,(R (R (R u36 Z1825 36) u44 44) u52 52),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4062⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1155 71),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3415⟩,⟨(R Z526 u67 67),Z1395,(R u111 Z2429 111),Z3712⟩,⟨(R u71 Z723 71),Z1553,(R Z2804 u114 114),Z3875⟩,⟨Z980,(R u6 Z1909 6),Z3158,Z4086⟩⟩,⟨⟨(R u1 Z386 1),(R u57 Z1226 57),(R Z2271 u100 100),Z3486⟩,⟨Z578,Z1428,(R u121 (R u113 Z2532 113) 121),Z3759⟩,⟨(R u1 Z800 1),(R u1 Z1649 1),Z2830,Z4021⟩,⟨(R Z1025 u5 5),(R u7 Z1968 7),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4118⟩⟩,⟨⟨Z451,Z1307,Z2333,Z3568⟩,⟨(R Z627 u69 69),(R (R Z1477 u89 89) u125 125),(R (R Z2722 u49 49) u61 61),Z3801⟩,⟨(R u50 Z860 50),(R (R (R Z1742 u66 66) u100 100) u114 114),(R (R Z2881 u52 52) u64 64),Z4043⟩,⟨(R u6 Z1071 6),Z2051,(R Z3313 u96 96),Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1124 7),(R (R Z2141 u44 44) u58 58),Z3373⟩,⟨(R Z495 u3 3),(R Z1373 u123 123),(R u111 Z2413 111),Z3653⟩,⟨(R Z682 u110 110),(R Z1528 u96 96),(R u50 Z2771 50),Z3854⟩,⟨(R (R Z948 u67 67) u115 115),Z1869,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4067⟩⟩,⟨⟨(R u71 Z311 71),Z1170,(R u111 Z2203 111),Z3427⟩,⟨Z538,Z1405,(R u111 Z2433 111),Z3718⟩,⟨(R u111 (R u71 Z730 71) 111),Z1573,Z2809,Z3880⟩,⟨Z986,(R u6 Z1921 6),(R (R Z3183 u58 58) u61 61),(R (R Z4091 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u57 Z1234 57),Z2283,Z3509⟩,⟨Z590,Z1434,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3775⟩,⟨(R u65 Z821 65),(R u65 Z1673 65),Z2840,Z4027⟩,⟨Z1035,(R u111 (R u71 Z1993 71) 111),(R u111 Z3257 111),Z4122⟩⟩,⟨⟨Z459,(R (R Z1318 u89 89) u122 122),Z2337,Z3574⟩,⟨Z633,Z1486,(R u113 Z2739 113),Z3813⟩,⟨Z882,(R u51 (R u36 Z1749 36) 51),Z2896,Z4047⟩,⟨(R u6 Z1077 6),(R u57 Z2070 57),Z3317,Z4145⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u71 Z1139 71),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3380⟩,⟨Z510,Z1378,(R u111 Z2418 111),Z3663⟩,⟨(R u7 Z694 7),(R Z1533 u96 96),Z2783,Z3861⟩,⟨Z954,Z1880,Z3096,Z4073⟩⟩,⟨⟨Z368,Z1193,Z2253,Z3443⟩,⟨Z556,Z1415,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3724⟩,⟨Z752,Z1579,Z2814,Z3884⟩,⟨Z1000,(R u70 Z1935 70),(R (R (R Z3207 u110 110) u122 122) u125 125),(R (R Z4097 u32 32) u96 96)⟩⟩,⟨⟨Z431,Z1275,(R (R Z2300 u47 47) u61 61),Z3519⟩,⟨(R Z602 u5 5),(R Z1452 u61 61),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3782⟩,⟨(R u113 (R u65 Z834 65) 113),Z1693,(R Z2853 u115 115),Z4032⟩,⟨Z1048,Z2011,Z3293,Z4128⟩⟩,⟨⟨(R Z468 u66 66),Z1322,Z2342,Z3579⟩,⟨(R u6 Z642 6),Z1491,(R u50 Z2754 50),Z3823⟩,⟨(R u51 Z902 51),(R u51 Z1760 51),Z2905,Z4052⟩,⟨(R u70 Z1093 70),(R u57 Z2078 57),Z3321,Z4160⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u71 Z1148 71),(R (R Z2169 u110 110) u122 122),Z3386⟩,⟨Z519,Z1385,(R u111 Z2422 111),Z3703⟩,⟨(R u71 Z714 71),Z1547,Z2794,Z3866⟩,⟨(R Z973 u52 52),Z1895,(R (R Z3100 u122 122) u123 123),Z4079⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1213 u72 72) u96 96),Z2262,Z3470⟩,⟨Z568,(R Z1422 u96 96),(R u111 Z2469 111),Z3746⟩,⟨(R (R Z790 u72 72) u96 96),(R Z1584 u96 96),(R u51 Z2819 51),Z4016⟩,⟨Z1004,(R u70 Z1947 70),Z3211,(R (R Z4101 u32 32) u96 96)⟩⟩,⟨⟨Z440,(R Z1293 u58 58),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3546⟩,⟨Z616,Z1457,(R (R (R Z2697 u100 100) u114 114) u115 115),Z3787⟩,⟨(R u50 Z849 50),(R u50 (R u36 Z1705 36) 50),Z2859,Z4037⟩,⟨(R u6 Z1060 6),Z2025,Z3301,Z4132⟩⟩,⟨⟨Z477,(R Z1344 u59 59),Z2348,Z3596⟩,⟨(R u6 Z650 6),(R Z1505 u32 32),(R u50 Z2760 50),Z3829⟩,⟨(R u51 Z913 51),(R u36 Z1803 36),Z2909,Z4058⟩,⟨(R u70 Z1102 70),Z2086,Z3331,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u7 Z1116 7),Z2135,Z3341⟩,⟨Z487,(R (R Z1370 u89 89) u123 123),(R u111 Z2410 111),Z3620⟩,⟨(R u70 Z670 70),Z1517,(R u50 Z2766 50),Z3839⟩,⟨Z929,Z1860,Z3052,Z4063⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u71 Z1156 71),(R (R Z2194 u44 44) u59 59),Z3417⟩,⟨Z527,(R Z1400 u32 32),(R u111 Z2430 111),Z3713⟩,⟨(R u71 Z726 71),(R Z1555 u32 32),Z2806,Z3876⟩,⟨Z981,(R u6 Z1915 6),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4087⟩⟩,⟨⟨(R u65 Z396 65),(R u57 Z1229 57),(R Z2274 u100 100),Z3488⟩,⟨Z579,Z1429,(R (R (R u113 Z2537 113) u114 114) u115 115),Z3760⟩,⟨(R u1 Z804 1),(R u1 Z1653 1),Z2834,Z4022⟩,⟨(R Z1027 u5 5),(R u7 Z1971 7),(R (R (R Z3237 u47 47) u59 59) u61 61),Z4119⟩⟩,⟨⟨Z453,Z1309,Z2334,Z3569⟩,⟨(R Z628 u69 69),(R (R Z1479 u89 89) u125 125),(R (R Z2725 u49 49) u61 61),Z3803⟩,⟨(R u50 Z863 50),(R (R (R Z1743 u66 66) u100 100) u114 114),(R (R Z2884 u52 52) u64 64),Z4044⟩,⟨(R u6 Z1073 6),(R (R Z2059 u72 72) u100 100),(R Z3314 u96 96),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1127 7),(R Z2142 u58 58),Z3375⟩,⟨(R Z496 u3 3),(R (R Z1374 u89 89) u123 123),(R u111 Z2414 111),Z3654⟩,⟨Z686,(R Z1529 u96 96),Z2777,Z3858⟩,⟨(R (R Z950 u67 67) u115 115),(R Z1874 u5 5),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4068⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1184 u8 8) u32 32),(R (R Z2220 u105 105) u123 123),Z3434⟩,⟨Z548,Z1409,Z2435,Z3719⟩,⟨(R u111 (R u71 Z732 71) 111),Z1575,(R u51 Z2811 51),Z3881⟩,⟨Z993,(R u6 Z1923 6),Z3199,(R (R Z4092 u32 32) u96 96)⟩⟩,⟨⟨Z421,(R u57 Z1235 57),Z2294,Z3512⟩,⟨Z596,Z1439,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3776⟩,⟨(R u65 Z824 65),(R u113 (R u65 Z1676 65) 113),Z2841,Z4028⟩,⟨Z1039,(R u111 (R u71 Z1999 71) 111),(R (R Z3259 u123 123) u125 125),Z4123⟩⟩,⟨⟨Z460,(R (R Z1319 u89 89) u122 122),Z2339,Z3575⟩,⟨(R u6 Z635 6),Z1487,(R u113 Z2745 113),Z3816⟩,⟨(R (R Z894 u66 66) u114 114),(R u36 Z1751 36),Z2897,Z4048⟩,⟨(R u70 Z1086 70),(R u57 Z2072 57),Z3318,Z4146⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u71 Z1142 71),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3382⟩,⟨Z512,Z1379,(R u111 Z2419 111),Z3665⟩,⟨(R u7 Z697 7),Z1534,Z2787,Z3862⟩,⟨Z956,Z1883,Z3097,Z4075⟩⟩,⟨⟨(R u1 Z373 1),Z1196,Z2255,Z3445⟩,⟨Z557,Z1416,(R (R Z2461 u44 44) u64 64),Z3733⟩,⟨(R (R Z760 u8 8) u32 32),(R Z1581 u96 96),Z2815,Z3885⟩,⟨Z1001,(R u70 Z1938 70),(R (R Z3208 u110 110) u125 125),(R (R Z4098 u32 32) u96 96)⟩⟩,⟨⟨Z433,Z1277,(R Z2301 u61 61),Z3521⟩,⟨Z610,(R Z1453 u61 61),Z2691,Z3783⟩,⟨(R u113 (R u65 Z837 65) 113),(R u50 (R u36 Z1696 36) 50),(R Z2854 u115 115),Z4033⟩,⟨(R Z1051 u69 69),(R u36 Z2016 36),Z3295,Z4129⟩⟩,⟨⟨(R Z469 u66 66),Z1325,Z2343,Z3581⟩,⟨(R u6 Z644 6),Z1499,Z2755,Z3826⟩,⟨(R u51 Z905 51),(R u51 Z1763 51),Z2906,Z4053⟩,⟨(R u70 Z1095 70),(R u57 Z2080 57),Z3325,Z4161⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u71 Z1150 71),Z2170,Z3388⟩,⟨(R Z521 u67 67),Z1389,(R u111 Z2424 111),Z3707⟩,⟨(R u71 Z717 71),Z1549,(R Z2800 u114 114),Z3868⟩,⟨(R Z975 u52 52),(R Z1900 u69 69),(R (R Z3101 u122 122) u123 123),Z4080⟩⟩,⟨⟨(R u1 Z382 1),(R u57 Z1220 57),Z2265,Z3472⟩,⟨Z569,(R Z1423 u96 96),(R u111 Z2471 111),Z3749⟩,⟨Z792,(R Z1585 u96 96),Z2821,Z4017⟩,⟨Z1006,(R u70 Z1950 70),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4113⟩⟩,⟨⟨(R Z442 u2 2),(R Z1294 u58 58),Z2330,Z3563⟩,⟨Z618,Z1462,Z2700,Z3789⟩,⟨(R u50 Z854 50),(R u50 (R u36 Z1707 36) 50),Z2862,Z4038⟩,⟨(R u6 Z1063 6),(R u36 Z2028 36),Z3302,Z4135⟩⟩,⟨⟨Z478,(R Z1345 u59 59),Z2351,Z3598⟩,⟨(R u6 Z651 6),Z1512,Z2761,Z3830⟩,⟨(R u51 Z916 51),(R (R (R u36 Z1820 36) u44 44) u52 52),Z2910,Z4059⟩,⟨(R u70 Z1103 70),Z2117,Z3333,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u7 Z1120 7),(R (R Z2138 u44 44) u58 58),Z3351⟩,⟨Z490,(R (R Z1371 u89 89) u123 123),(R u111 Z2411 111),Z3629⟩,⟨(R u70 Z673 70),Z1525,Z2768,Z3840⟩,⟨Z935,Z1863,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z4064 u32 32) u96 96)⟩⟩,⟨⟨(R u7 Z295 7),Z1158,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3422⟩,⟨Z528,Z1403,(R u111 Z2431 111),Z3715⟩,⟨(R u111 (R u71 Z727 71) 111),Z1571,(R u51 Z2807 51),Z3877⟩,⟨Z982,(R u6 Z1918 6),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4088⟩⟩,⟨⟨(R u65 Z399 65),(R u57 Z1231 57),Z2276,Z3491⟩,⟨Z580,Z1431,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3762⟩,⟨(R u1 Z806 1),(R Z1661 u49 49),Z2835,Z4023⟩,⟨(R Z1028 u5 5),(R u7 Z1974 7),(R u111 Z3245 111),Z4120⟩⟩,⟨⟨Z454,Z1312,Z2335,Z3570⟩,⟨(R Z630 u69 69),(R (R Z1480 u89 89) u125 125),(R (R Z2726 u49 49) u61 61),Z3810⟩,⟨(R Z866 u2 2),Z1746,(R (R Z2885 u52 52) u64 64),Z4045⟩,⟨(R u6 Z1074 6),(R (R Z2060 u72 72) u100 100),(R Z3315 u96 96),Z4143⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u7 Z1129 7),(R (R Z2143 u44 44) u58 58),Z3376⟩,⟨Z503,Z1375,(R u111 Z2415 111),Z3656⟩,⟨(R u7 Z688 7),(R Z1530 u96 96),Z2781,Z3859⟩,⟨Z951,(R Z1875 u5 5),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4069⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1187 u8 8) u32 32),Z2250,Z3437⟩,⟨(R Z550 u44 44),Z1410,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3721⟩,⟨Z739,Z1576,(R u51 Z2812 51),Z3882⟩,⟨Z995,(R u6 Z1924 6),(R (R (R Z3205 u110 110) u122 122) u125 125),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z424,Z1269,(R (R Z2297 u47 47) u61 61),Z3515⟩,⟨Z599,(R Z1450 u61 61),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3778⟩,⟨(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z1682 65) 113),Z2846,Z4030⟩,⟨Z1041,(R u111 (R u71 Z2002 71) 111),Z3291,Z4124⟩⟩,⟨⟨Z463,(R (R Z1320 u89 89) u122 122),Z2340,Z3577⟩,⟨(R u6 Z638 6),Z1488,(R Z2750 u125 125),Z3817⟩,⟨(R (R Z896 u66 66) u114 114),(R u51 (R u36 Z1752 36) 51),Z2902,Z4049⟩,⟨(R u70 Z1089 70),(R u57 Z2074 57),Z3319,Z4158⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u71 Z1144 71),(R (R Z2167 u105 105) u122 122),Z3384⟩,⟨Z513,Z1383,(R u111 Z2420 111),Z3670⟩,⟨(R u7 Z700 7),Z1545,Z2788,Z3863⟩,⟨Z962,Z1886,Z3098,Z4076⟩⟩,⟨⟨(R u1 Z376 1),Z1202,Z2259,Z3446⟩,⟨Z563,Z1417,(R u111 Z2466 111),Z3735⟩,⟨(R (R Z786 u72 72) u96 96),(R Z1582 u96 96),(R u51 Z2817 51),Z3886⟩,⟨Z1002,(R u70 Z1941 70),(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R Z4099 u32 32) u96 96)⟩⟩,⟨⟨Z434,(R Z1291 u58 58),(R (R Z2302 u47 47) u61 61),Z3524⟩,⟨Z612,(R Z1454 u61 61),(R (R (R Z2694 u100 100) u114 114) u115 115),Z3784⟩,⟨Z845,Z1698,(R Z2855 u115 115),Z4034⟩,⟨(R Z1053 u69 69),Z2019,Z3296,Z4130⟩⟩,⟨⟨(R Z473 u66 66),Z1330,Z2345,Z3589⟩,⟨(R u6 Z647 6),Z1500,(R u50 Z2758 50),Z3827⟩,⟨(R u51 Z907 51),(R (R (R Z1795 u67 67) u100 100) u115 115),Z2907,Z4054⟩,⟨(R u70 Z1097 70),(R u57 Z2081 57),Z3327,Z4162⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u71 Z1152 71),Z2185,Z3390⟩,⟨(R Z522 u67 67),Z1390,(R u111 Z2425 111),Z3708⟩,⟨(R u71 Z720 71),Z1550,(R Z2801 u114 114),Z3873⟩,⟨(R Z976 u52 52),(R Z1901 u69 69),(R (R Z3102 u122 122) u123 123),Z4082⟩⟩,⟨⟨(R u1 Z383 1),(R u57 Z1223 57),Z2268,Z3477⟩,⟨Z574,(R Z1426 u96 96),(R Z2487 u110 110),Z3756⟩,⟨(R u1 Z795 1),Z1640,(R u51 Z2823 51),Z4018⟩,⟨Z1013,(R Z1952 u110 110),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4114⟩⟩,⟨⟨(R Z443 u2 2),(R Z1295 u58 58),Z2331,Z3564⟩,⟨Z622,Z1468,Z2710,Z3791⟩,⟨Z856,(R u50 Z1710 50),Z2863,Z4039⟩,⟨(R u6 Z1067 6),(R Z2035 u8 8),Z3304,Z4136⟩⟩,⟨⟨Z480,(R Z1346 u59 59),Z2353,Z3602⟩,⟨(R u6 Z653 6),Z1513,Z2762,Z3833⟩,⟨(R Z919 u3 3),(R (R (R u36 Z1823 36) u44 44) u52 52),Z2911,Z4060⟩,⟨Z1105,Z2122,Z3335,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u7 Z1122 7),(R (R Z2140 u44 44) u58 58),Z3372⟩,⟨Z493,(R (R Z1372 u89 89) u123 123),(R u111 Z2412 111),Z3652⟩,⟨(R u70 Z676 70),Z1526,(R u50 Z2770 50),Z3841⟩,⟨(R (R Z947 u67 67) u115 115),Z1866,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4066⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1163,(R (R Z2196 u47 47) u59 59),Z3425⟩,⟨Z535,Z1404,(R u111 Z2432 111),Z3716⟩,⟨(R u71 Z729 71),Z1572,Z2808,Z3878⟩,⟨Z984,(R u6 Z1920 6),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4089⟩⟩,⟨⟨(R u65 Z405 65),(R u57 Z1232 57),Z2281,Z3505⟩,⟨Z584,Z1433,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3763⟩,⟨(R Z814 u49 49),(R u65 Z1670 65),Z2836,Z4024⟩,⟨Z1034,(R u7 Z1977 7),(R u111 Z3247 111),Z4121⟩⟩,⟨⟨Z457,(R (R Z1317 u89 89) u122 122),Z2336,Z3572⟩,⟨(R Z632 u69 69),Z1481,Z2736,Z3811⟩,⟨Z873,(R u36 Z1748 36),Z2891,Z4046⟩,⟨(R u6 Z1076 6),(R u57 Z2067 57),(R Z3316 u96 96),Z4144⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u7 Z1130 7),Z2158,Z3378⟩,⟨Z504,Z1377,(R u111 Z2416 111),Z3661⟩,⟨(R u7 Z691 7),(R Z1531 u96 96),Z2782,Z3860⟩,⟨Z952,(R Z1876 u5 5),Z3095,Z4072⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1190,Z2252,Z3441⟩,⟨(R Z552 u44 44),Z1411,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3722⟩,⟨Z746,Z1578,(R u51 Z2813 51),Z3883⟩,⟨Z998,(R u6 Z1925 6),(R (R Z3206 u122 122) u125 125),(R (R Z4094 u32 32) u96 96)⟩⟩,⟨⟨Z425,Z1274,(R (R Z2299 u47 47) u61 61),Z3517⟩,⟨(R Z601 u5 5),(R Z1451 u61 61),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3780⟩,⟨(R u65 Z830 65),(R u113 (R u65 Z1685 65) 113),Z2847,Z4031⟩,⟨Z1045,(R u111 (R u71 Z2004 71) 111),Z3292,Z4127⟩⟩,⟨⟨Z466,(R Z1321 u122 122),Z2341,Z3578⟩,⟨(R u6 Z641 6),Z1490,Z2753,Z3818⟩,⟨Z898,(R u51 (R u36 Z1754 36) 51),Z2903,(R (R Z4050 u32 32) u96 96)⟩,⟨(R u70 Z1091 70),(R u57 Z2076 57),Z3320,Z4159⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u71 Z1146 71),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3385⟩,⟨Z516,Z1384,(R u111 Z2421 111),Z3696⟩,⟨(R u7 Z703 7),Z1546,Z2793,Z3864⟩,⟨Z968,Z1892,(R (R Z3099 u122 122) u123 123),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z377 1),(R (R Z1210 u72 72) u96 96),Z2261,Z3469⟩,⟨Z565,Z1421,(R u111 Z2467 111),Z3737⟩,⟨(R (R Z789 u72 72) u96 96),(R Z1583 u96 96),(R u51 Z2818 51),Z4015⟩,⟨Z1003,(R u70 Z1944 70),(R (R Z3210 u110 110) u122 122),(R (R Z4100 u32 32) u96 96)⟩⟩,⟨⟨Z437,(R Z1292 u58 58),(R u111 Z2317 111),Z3545⟩,⟨Z613,Z1456,(R (R (R Z2696 u100 100) u114 114) u115 115),Z3786⟩,⟨Z847,(R u50 Z1701 50),(R Z2857 u115 115),(R (R Z4035 u32 32) u96 96)⟩,⟨Z1057,(R u36 Z2022 36),Z3298,Z4131⟩⟩,⟨⟨Z474,Z1336,Z2346,Z3591⟩,⟨(R u6 Z648 6),(R Z1502 u32 32),(R u50 Z2759 50),Z3828⟩,⟨(R u51 Z911 51),(R u36 Z1800 36),Z2908,Z4055⟩,⟨(R u70 Z1100 70),(R u57 Z2083 57),Z3328,Z4163⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u71 Z1153 71),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3413⟩,⟨(R Z525 u67 67),Z1391,(R u111 Z2427 111),Z3710⟩,⟨(R u111 (R u71 Z721 71) 111),Z1552,(R Z2802 u114 114),Z3874⟩,⟨(R Z977 u52 52),Z1905,(R Z3103 u123 123),Z4085⟩⟩,⟨⟨(R u1 Z385 1),(R u57 Z1225 57),(R Z2270 u100 100),Z3479⟩,⟨Z577,(R Z1427 u96 96),(R u121 (R u113 Z2531 113) 121),Z3758⟩,⟨(R u1 Z798 1),(R u1 Z1647 1),(R u51 Z2824 51),(R (R Z4019 u32 32) u96 96)⟩,⟨Z1022,(R u7 Z1965 7),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4115⟩⟩,⟨⟨Z450,Z1306,Z2332,Z3566⟩,⟨Z625,(R (R Z1476 u89 89) u125 125),(R (R Z2721 u49 49) u61 61),Z3792⟩,⟨(R u50 Z858 50),Z1724,(R (R Z2880 u52 52) u64 64),Z4040⟩,⟨(R u6 Z1069 6),Z2045,Z3307,Z4137⟩⟩,⟨⟨Z481,(R Z1347 u59 59),Z2354,Z3610⟩,⟨(R u70 Z664 70),Z1514,(R u50 Z2764 50),Z3835⟩,⟨Z925,(R (R (R u36 Z1824 36) u44 44) u52 52),(R u57 Z2928 57),Z4061⟩,⟨Z1110,Z2124,Z3337,Z4167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
