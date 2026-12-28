import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2438119 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (lf 1062946280693907620) (lf 15906480331) (lf 1080992019110232232)) (node (node (lf 117108525703317) (lf 3441021) (lf 117108525703317) (lf 117108525703317)) (lf 33538661720085) (lf 14698569923) (lf 69826572574767)) (node (node (lf 6375612447) (lf 116560715481146) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 53332555816989) (lf 3080313)) (node (lf 56627600613411) (lf 1630279) (lf 123710025179345) (lf 3490073))) (node (node (node (lf 630829) (lf 3375461) (lf 630829) (lf 630829)) (lf 11745452199) (lf 6375989319) (lf 130307900334251)) (node (node (lf 1253401) (lf 1245208) (lf 1253401) (lf 1253401)) (lf 855784546461073558) (lf 990910679573217476) (lf 132507192058031)) (node (node (lf 14966579351) (lf 138551887888456) (lf 14966579351) (lf 14966579351)) (lf 17114325175) (lf 139103322218715) (lf 69826438225983)) (node (lf 127005875364007) (lf 1477224663142154308) (lf 811075) (lf 3522857))) (node (node (node (lf 3422724115) (lf 3506539) (lf 3422724115) (lf 3422724115)) (lf 11879702697) (lf 62127843434569) (lf 7315742765)) (node (node (lf 102815008792731) (lf 123156577386536) (lf 102815008792731) (lf 102815008792731)) (lf 1384601) (lf 1008925627771322520) (lf 1974385)) (node (node (lf 1008894837821505688) (lf 2031736) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 4765294659) (lf 9298167940976408625308) (lf 3219847)) (node (lf 58827831877675) (lf 8560262142083443769480) (lf 7315431461) (lf 3473719))) (node (node (node (lf 46730922074131) (lf 3424627) (lf 46730922074131) (lf 46730922074131)) (lf 3959840803) (lf 132505178579145) (lf 139104396091597)) (node (node (lf 2214830101) (lf 136351522422836) (lf 2214830101) (lf 2214830101)) (lf 105015911211163) (lf 122610379350219) (lf 1085498367919390896)) (node (node (lf 29139809902627) (lf 131956831289446) (lf 29139809902627) (lf 29139809902627)) (lf 4899512387) (lf 140202699612319) (lf 3293453)) (node (lf 1417261) (lf 129207314768067) (lf 1071984270166999206) (lf 3162439)))) (node (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 14832738501) (lf 59930565173323)) (node (node (lf 954848893111279762) (lf 3359103) (lf 954848893111279762) (lf 954848893111279762)) (lf 11363464594523139899412) (lf 51132995625029) (lf 69826438324303)) (node (node (lf 4228112407) (lf 128655343566906) (lf 4228112407) (lf 4228112407)) (lf 69823216705583) (lf 68725718605901) (lf 68726792364093)) (node (lf 56628540203047) (lf 1468229558850871362) (lf 123709890961569) (lf 3440927))) (node (node (node (lf 1679533) (lf 3506533) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 14027448519) (lf 131407411765419)) (node (node (lf 1261025489527685128) (lf 128653061865496) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16711606453) (lf 990909030104334484) (lf 131407411994831)) (node (node (lf 53328528793625) (lf 123159530176596) (lf 53328528793625) (lf 53328528793625)) (lf 105015911309471) (lf 121510733455517) (lf 1720444884026638398)) (node (lf 1333091880732508196) (lf 128106595147973) (lf 6913024035) (lf 3178801))) (node (node (node (lf 5570256915) (lf 3342701) (lf 5570256915) (lf 5570256915)) (lf 132503030833321) (lf 62128917192781) (lf 7584194637)) (node (node (lf 120409073885339) (lf 136350717116456) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 1794139) (lf 1657386792527724592)) (node (node (lf 6644080675) (lf 126458467762266) (lf 6644080675) (lf 6644080675)) (lf 5570617411) (lf 53332690034719) (lf 3416479)) (node (lf 102816082665643) (lf 58829979639883) (lf 195720318058532) (lf 3440955))) (node (node (node (lf 46731190542357) (lf 3252619) (lf 46731190542357) (lf 46731190542357)) (lf 12148170915) (lf 1080978823360118984) (lf 1080994218401956012)) (node (node (lf 6241624093) (lf 109963377180726) (lf 6241624093) (lf 6241624093)) (lf 104466155389082) (lf 122610245066907) (lf 811059)) (node (node (lf 3020234789) (lf 131957099724906) (lf 3020234789) (lf 3020234789)) (lf 5167980613) (lf 1144037465621381278) (lf 3244303)) (node (lf 7315234859) (lf 5167996997) (lf 136905372803303) (lf 3342663)))) (node (node (node (node (lf 40134926082057) (lf 3277149) (lf 40134926082057) (lf 40134926082057)) (lf 7449468971) (lf 1695823) (lf 13355938164705535475786)) (node (node (lf 30238650343447) (lf 3473791) (lf 30238650343447) (lf 30238650343447)) (lf 99517749035156) (lf 1531270608053633044) (lf 110620845065368920025317422)) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (lf 11732412989545260630046) (lf 53332555767837) (lf 1711436585126035516)) (node (lf 96218610196643) (lf 127007486173379) (lf 8302034753247350751392) (lf 3178789))) (node (node (node (lf 148439304618014) (lf 3424615) (lf 148439304618014) (lf 148439304618014)) (lf 62125695688745) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 14563877013) (lf 139648178307096) (lf 14563877013) (lf 14563877013)) (lf 12282306713) (lf 123709622493337) (lf 140203773452495)) (node (node (lf 10805829789) (lf 136353669906516) (lf 10805829789) (lf 10805829789)) (lf 140200551833775) (lf 139103322218709) (lf 17114710206)) (node (lf 11342766245) (lf 128107668906181) (lf 15504007363) (lf 3391797))) (node (node (node (lf 10403111059) (lf 3342703) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 12396716473473078771788) (lf 8389501005)) (node (node (lf 120409073868947) (lf 102266661453876) (lf 120409073868947) (lf 120409073868947)) (lf 34638576115755) (lf 51133398278171) (lf 132507192074449)) (node (node (lf 11476967587) (lf 138553095848026) (lf 11476967587) (lf 11476967587)) (lf 15235326147) (lf 69825364451359) (lf 3547567)) (node (lf 129205167038635) (lf 120410416455883) (lf 1612349146651181094) (lf 3277119))) (node (node (node (lf 10182981046451145187346) (lf 3449251) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12282388627) (lf 6107603027) (lf 62129856929895)) (node (node (lf 10805813397) (lf 123157516910646) (lf 10805813397) (lf 10805813397)) (lf 33539064504349) (lf 999920078253867162) (lf 1859763)) (node (node (lf 95119098552483) (lf 136355548954736) (lf 95119098552483) (lf 95119098552483)) (lf 112713432342723) (lf 53332690051105) (lf 3178773)) (node (lf 4094009381) (lf 6241787981) (lf 136904835915945) (lf 3162443)))) (node (node (node (node (lf 110512261243017) (lf 3440993) (lf 110512261243017) (lf 110512261243017)) (lf 11879702699) (lf 7449747535) (lf 13355938164155175485482)) (node (node (lf 86871620378770) (lf 100065759117336) (lf 86871620378770) (lf 86871620378770)) (lf 1396149973036711958) (lf 121510599237829) (lf 132507192090831)) (node (node (lf 10671579287) (lf 126457259802696) (lf 10671579287) (lf 10671579287)) (lf 12819325087) (lf 68725718556701) (lf 16980476124)) (node (lf 127005875314855) (lf 126457663250626) (lf 1013430876934635680) (lf 3227943))) (node (node (node (lf 13825851550) (lf 3359083) (lf 13825851550) (lf 13825851550)) (lf 1369155862660481064) (lf 16040845519) (lf 7584194667)) (node (node (lf 50031738740763) (lf 109962437656616) (lf 50031738740763) (lf 50031738740763)) (lf 1482905) (lf 136904298930377) (lf 8855513644349823500462)) (node (node (lf 10805813401) (lf 1835104) (lf 10805813401) (lf 10805813401)) (lf 12819243169) (lf 139103053717709) (lf 140203706269886)) (node (lf 15637749927) (lf 8560262142083443769540) (lf 1053968771877191842) (lf 3522869))) (node (node (node (lf 14161240211) (lf 3457393) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 123709085573321) (lf 132507057873101)) (node (node (lf 2214830107) (lf 123157382692916) (lf 2214830107) (lf 2214830107)) (lf 11584825526706189451290) (lf 12765570287955624935450) (lf 132507057660081)) (node (node (lf 12013887651) (lf 136354475212896) (lf 12013887651) (lf 12013887651)) (lf 15235375299) (lf 123710025195679) (lf 3178765)) (node (lf 129205167022243) (lf 129207314784459) (lf 131407277777063) (lf 3178821))) (node (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 6107586579) (lf 69826572574823)) (node (node (lf 1302559) (lf 136351656640566) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 1810525) (lf 3080313)) (node (node (lf 98967322140834) (lf 139654620758136) (lf 98967322140834) (lf 98967322140834)) (lf 112163609419970) (lf 1585320401457250336) (lf 3211543)) (node (lf 11611234469) (lf 7315628109) (lf 132506789159081) (lf 3178833))))) (node (node (node (node (node (lf 548899) (lf 3424597) (lf 548899) (lf 548899)) (lf 1433647) (lf 14027432133) (lf 1117020816129196200)) (node (node (lf 117110136316053) (lf 3473789) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136125476) (lf 14698569875) (lf 69826438324327)) (node (node (lf 2080595991) (lf 1523770) (lf 2080595991) (lf 2080595991)) (lf 34638576148527) (lf 51133398294605) (lf 16712016089)) (node (lf 56628003282983) (lf 56629748359235) (lf 123710025179297) (lf 3522841))) (node (node (node (lf 147339658756124) (lf 3391845) (lf 147339658756124) (lf 147339658756124)) (lf 12819226795) (lf 7449731143) (lf 130307900137643)) (node (node (lf 18143619768341) (lf 119856968712216) (lf 18143619768341) (lf 18143619768341)) (lf 1499317) (lf 8117540287063797563540) (lf 140203907735759)) (node (node (lf 14966841503) (lf 139651399532616) (lf 14966841503) (lf 14966841503)) (lf 17114325167) (lf 123709890977949) (lf 210015244632158)) (node (lf 819750800968704162) (lf 1477224663142154248) (lf 811043) (lf 3162411))) (node (node (node (lf 5570207763) (lf 3178861) (lf 5570207763) (lf 5570207763)) (lf 132503030849705) (lf 62128917192783) (lf 68726792478797)) (node (node (lf 120407194837147) (lf 126455112319016) (lf 120407194837147) (lf 120407194837147)) (lf 2039977) (lf 1117015867454554264) (lf 62129856946257)) (node (node (lf 1335331) (lf 2064508) (lf 1335331) (lf 1335331)) (lf 5033730115) (lf 1826911) (lf 3227907)) (node (lf 58827831894059) (lf 8560262142083443753096) (lf 195720318304324) (lf 3522871))) (node (node (node (lf 46731190509587) (lf 3473779) (lf 46731190509587) (lf 46731190509587)) (lf 3959840787) (lf 132506252353741) (lf 139104396091565)) (node (node (lf 4093911069) (lf 138550545711156) (lf 4093911069) (lf 4093911069)) (lf 102816351084699) (lf 122610379350171) (lf 1085498367650955440)) (node (node (lf 2751766563) (lf 136354877866086) (lf 2751766563) (lf 2751766563)) (lf 46734412128323) (lf 1144037465621479630) (lf 3326221)) (node (lf 3288703019) (lf 981897982156300482) (lf 1044962122311188646) (lf 3211591)))) (node (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (lf 7449485359) (lf 15906480325) (lf 59930565173291)) (node (node (lf 954862087519248530) (lf 3383707) (lf 954862087519248530) (lf 954862087519248530)) (lf 1387141674136010772) (lf 46734814781461) (lf 69826438324271)) (node (node (lf 6375596055) (lf 131953878499386) (lf 6375596055) (lf 6375596055)) (lf 69823216705567) (lf 68725718605853) (lf 208915598770268)) (node (lf 10846928735012546469922) (lf 113812943986883) (lf 123709890896033) (lf 3211553))) (node (node (node (lf 13691617436) (lf 3539301) (lf 13691617436) (lf 13691617436)) (lf 16040583343) (lf 14966989007) (lf 129207851638955)) (node (node (lf 1261025489527668744) (lf 131951596797976) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1499305) (lf 990910679573102740) (lf 131407411994799)) (node (node (lf 53328528777241) (lf 126458065109076) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866551) (lf 139103053766861) (lf 1720444884026638398)) (node (lf 1333088032240467976) (lf 119311039013063) (lf 7181459523) (lf 3211569))) (node (node (node (lf 10134659219) (lf 3162479) (lf 10134659219) (lf 10134659219)) (lf 16174686381) (lf 62128917192777) (lf 7584194605)) (node (node (lf 102815008776339) (lf 138549740404776) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399027) (lf 52233044189259) (lf 132507192107241)) (node (node (lf 2886000675) (lf 128657491050586) (lf 2886000675) (lf 2886000675)) (lf 13356277955) (lf 69825498701903) (lf 3449251)) (node (lf 129204361732267) (lf 58829979607107) (lf 1892455) (lf 3178813))) (node (node (node (lf 46732801155093) (lf 3375481) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 1080987069898670284) (lf 1135037413930401964)) (node (node (lf 10805813403) (lf 116560447045686) (lf 10805813403) (lf 10805813403)) (lf 102816283967642) (lf 122610245001371) (lf 679987)) (node (node (lf 3557105701) (lf 136355146301546) (lf 3557105701) (lf 3557105701)) (lf 5704851525) (lf 1144036915530023070) (lf 3260687)) (node (lf 3288703013) (lf 6241755211) (lf 132506789404873) (lf 3424585)))) (node (node (node (node (lf 145138219417609) (lf 3277151) (lf 145138219417609) (lf 145138219417609)) (lf 4228243495) (lf 5436465227) (lf 13355938164705535475754)) (node (node (lf 1252017190694215698) (lf 3506559) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1499191) (lf 12544200348022960848916) (lf 110621361574202983892762670)) (node (node (lf 10805829783) (lf 116561655005256) (lf 10805829783) (lf 10805829783)) (lf 11732696719070832476190) (lf 68725987057741) (lf 16980476124)) (node (lf 127004935774371) (lf 113263121064130) (lf 1013431976714764448) (lf 3227941))) (node (node (node (lf 1433759) (lf 3457383) (lf 1433759) (lf 1433759)) (lf 62125695672361) (lf 16040714443) (lf 1062978719843958954)) (node (node (lf 7969714099905612644488) (lf 98967321215016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711606441) (lf 136903762026697) (lf 140203773452463)) (node (node (lf 123705863954589) (lf 138552693194836) (lf 123705863954589) (lf 123705863954589)) (lf 9371806279240076607646) (lf 123709890928797) (lf 17114579134)) (node (lf 92919941079177) (lf 119310502109321) (lf 15504007331) (lf 3424565))) (node (node (node (lf 12013723795) (lf 3375473) (lf 12013723795) (lf 12013723795)) (lf 3691421747) (lf 114912858317001) (lf 8389500973)) (node (node (lf 837756402579759250) (lf 109963242962996) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576050203) (lf 52232909905995) (lf 132507192074417)) (node (node (lf 15235063971) (lf 126458870415456) (lf 15235063971) (lf 15235063971)) (lf 13624729795) (lf 12913153249393756454942) (lf 3383707)) (node (lf 102816082649251) (lf 129206509478091) (lf 1612345298024710182) (lf 3309887))) (node (node (node (lf 10182981059645553156114) (lf 3473785) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12550824099) (lf 5704933443) (lf 69826572574827)) (node (node (lf 14832378013) (lf 126456051843126) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 999920078253801626) (lf 1728691)) (node (node (lf 99517413499043) (lf 138554572243056) (lf 99517413499043) (lf 99517413499043)) (lf 117111478853827) (lf 1585320401457348688) (lf 3195157)) (node (lf 7315234853) (lf 7315529805) (lf 128108608430249) (lf 3195211)))) (node (node (node (node (lf 11275534473) (lf 3473761) (lf 11275534473) (lf 11275534473)) (lf 11879702695) (lf 5302214727) (lf 131407546245323)) (node (node (lf 100065759912082) (lf 102264782405656) (lf 100065759912082) (lf 100065759912082)) (lf 1396146124410372118) (lf 121510599237781) (lf 132507192090799)) (node (node (lf 12819095707) (lf 128656283091016) (lf 12819095707) (lf 12819095707)) (lf 17114325179) (lf 105180088500219139439820828) (lf 16980476124)) (node (lf 100617059360931) (lf 1646665) (lf 1859683) (lf 3309863))) (node (node (node (lf 1204243) (lf 3391851) (lf 1204243) (lf 1204243)) (lf 97318524526761) (lf 8781650092566125297862) (lf 68727060930667)) (node (node (lf 50031738707987) (lf 116559507521576) (lf 50031738707987) (lf 50031738707987)) (lf 2039989) (lf 123709622395033) (lf 9372026984762365821102)) (node (node (lf 123705863938201) (lf 1884262) (lf 123705863938201) (lf 123705863938201)) (lf 1450145) (lf 139103053717661) (lf 3162371)) (node (lf 15637749925) (lf 7969930299079227113608) (lf 7315677253) (lf 3359031))) (node (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 132505178595529) (lf 132507057873069)) (node (node (lf 1946378261) (lf 126455917625396) (lf 1946378261) (lf 1946378261)) (lf 11584834533905444192282) (lf 12765561280206010400794) (lf 1085498367919587536)) (node (node (lf 15235113123) (lf 138553498501216) (lf 15235113123) (lf 15235113123)) (lf 8338874188302428700867) (lf 140202833862863) (lf 3195149)) (node (lf 837765199746654370) (lf 120410416439491) (lf 128108608413863) (lf 3195205))) (node (node (node (lf 99516339626131) (lf 3375485) (lf 99516339626131) (lf 99516339626131)) (lf 33538661834789) (lf 14698586323) (lf 62129856897103)) (node (node (lf 2214846491) (lf 138550679928886) (lf 2214846491) (lf 2214846491)) (lf 68723570810909) (lf 53332555817045) (lf 3080313)) (node (node (lf 98967590600869) (lf 139654889193596) (lf 98967590600869) (lf 98967590600869)) (lf 116561655931074) (lf 1585320401323032608) (lf 3227927)) (node (lf 15906218155) (lf 14027432139) (lf 136904835670185) (lf 3211601))))) (node (node (node (node (node (lf 141841429446674) (lf 3473749) (lf 141841429446674) (lf 141841429446674)) (lf 3288719403) (lf 14832771277) (lf 1117024664621220008)) (node (node (lf 117110136348821) (lf 3506557) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136125460) (lf 981901281160872082) (lf 61030076833871)) (node (node (lf 4228112411) (lf 123157785346106) (lf 4228112411) (lf 4228112411)) (lf 34638576148511) (lf 68725718605909) (lf 16712007896)) (node (lf 56628540153895) (lf 56630151028807) (lf 123710025113761) (lf 3195163))) (node (node (node (lf 1417373) (lf 3424613) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 7449862223) (lf 131407411962059)) (node (node (lf 13745439023113) (lf 123155503644696) (lf 13745439023113) (lf 13745439023113)) (lf 12282405033) (lf 990910679573217428) (lf 140203907735727)) (node (node (lf 8191210140627843104918) (lf 1736788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17114325151) (lf 121510733455565) (lf 210015244632126)) (node (lf 1384489) (lf 1477224663142137864) (lf 7181492323) (lf 3195179))) (node (node (node (lf 1812127763) (lf 3244397) (lf 1812127763) (lf 1812127763)) (lf 16174686383) (lf 53331750395977) (lf 68726792478765)) (node (node (lf 102814874558611) (lf 128654135607336) (lf 102814874558611) (lf 102814874558611)) (lf 2039961) (lf 1117012018828214424) (lf 1657386792662171728)) (node (node (lf 2617548835) (lf 2080894) (lf 2617548835) (lf 2617548835)) (lf 5570601027) (lf 53332690034767) (lf 3326211)) (node (lf 10994520702001000833058) (lf 1663051) (lf 195720318304292) (lf 3359035))) (node (node (node (lf 46732801122323) (lf 3506547) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 132506252353737) (lf 1135039063399416012)) (node (node (lf 4093878293) (lf 139650057355316) (lf 4093878293) (lf 4093878293)) (lf 104466155454634) (lf 121510733439131) (lf 1085497268139327664)) (node (node (lf 3557072931) (lf 138553901154406) (lf 3557072931) (lf 3557072931)) (lf 5704818755) (lf 1008928926708908190) (lf 3162383)) (node (lf 3020251173) (lf 1053955576194228418) (lf 1071984270166769830) (lf 3227975)))) (node (node (node (node (lf 13020446866) (lf 3391835) (lf 13020446866) (lf 13020446866)) (lf 3154468903) (lf 15906611405) (lf 61030076801099)) (node (node (lf 954862087519273109) (lf 3408255) (lf 954862087519273109) (lf 954862087519273109)) (lf 12148170901) (lf 1531274456545771588) (lf 69826438291535)) (node (node (lf 6375858207) (lf 136351925076026) (lf 6375858207) (lf 6375858207)) (lf 69823216672815) (lf 53332555767885) (lf 208915598770236)) (node (lf 10847144907794660253730) (lf 127007083520195) (lf 123709622460577) (lf 3277089))) (node (node (node (lf 385055) (lf 3359079) (lf 385055) (lf 385055)) (lf 8781505959783715651750) (lf 16040730831) (lf 1071986469458690250)) (node (node (lf 10268893333) (lf 136349643374616) (lf 10268893333) (lf 10268893333)) (lf 1499289) (lf 123709622493385) (lf 140203773485263)) (node (node (lf 1297054836638056472) (lf 128657088397396) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 140200551866543) (lf 139103053766813) (lf 140203773386943)) (node (lf 1333091880732508168) (lf 128107668906183) (lf 7181459491) (lf 3309873))) (node (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (lf 16174686377) (lf 12396644407632502292552) (lf 68727060930637)) (node (node (lf 120407194820755) (lf 139649252048936) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399019) (lf 52233044189211) (lf 132507192107217)) (node (node (lf 87650737709102135901454371) (lf 131956025983066) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13624713411) (lf 69825498701855) (lf 3482023)) (node (lf 102815948431523) (lf 12175256455500821782594) (lf 61029808365607) (lf 3277117))) (node (node (node (lf 46732801187861) (lf 3408249) (lf 46732801187861) (lf 46732801187861)) (lf 12550856883) (lf 1080987069898653896) (lf 1135039063399170220)) (node (node (lf 10537361557) (lf 1490998) (lf 10537361557) (lf 10537361557)) (lf 855786745484361882) (lf 120410684874907) (lf 203416228479026)) (node (node (lf 3557138469) (lf 138554169589866) (lf 3557138469) (lf 3557138469)) (lf 5704884293) (lf 1843297) (lf 3293455)) (node (lf 4094042157) (lf 7315497035) (lf 132506789404841) (lf 3457353)))) (node (node (node (node (lf 145140366901257) (lf 3318163) (lf 145140366901257) (lf 145140366901257)) (lf 7449468967) (lf 5436465223) (lf 13355938164705535279146)) (node (node (lf 1252030385236402194) (lf 92369177608216) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 34638307680295) (lf 1531274456545656852) (lf 132507192090855)) (node (node (lf 12819112095) (lf 1638472) (lf 12819112095) (lf 12819112095)) (lf 12819325111) (lf 68725987057693) (lf 2072812)) (node (lf 100617059377319) (lf 126457260597442) (lf 1013431976714698912) (lf 3309861))) (node (node (node (lf 1695903) (lf 3506535) (lf 1695903) (lf 1695903)) (lf 1369121227842879528) (lf 14966972615) (lf 1071985919098699946)) (node (node (lf 1269787) (lf 100066832859176) (lf 1269787) (lf 1269787)) (lf 16711606425) (lf 119311307448473) (lf 9372026984762366017742)) (node (node (lf 10805829785) (lf 139652204838996) (lf 10805829785) (lf 10805829785)) (lf 1564849) (lf 139103322218701) (lf 140203706269886)) (node (lf 128104447402149) (lf 128106595131529) (lf 15772442819) (lf 3473717))) (node (node (node (lf 14161207443) (lf 3408241) (lf 14161207443) (lf 14161207443)) (lf 3959857203) (lf 123709085573325) (lf 110016824881924623630434348)) (node (node (lf 981871590655615122) (lf 116560312827956) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051498) (lf 12765570287955625001034) (lf 132507057856721)) (node (node (lf 11476983971) (lf 128657893703776) (lf 11476983971) (lf 11476983971)) (lf 14161600707) (lf 123710025195727) (lf 3178761)) (node (lf 129204361715875) (lf 120410282221763) (lf 131407277777123) (lf 3350935))) (node (node (node (lf 86321931657363) (lf 3506553) (lf 86321931657363) (lf 86321931657363)) (lf 12550824083) (lf 5704933395) (lf 62129856929871)) (node (node (lf 14832345237) (lf 128655075131446) (lf 14832345237) (lf 14832345237)) (lf 68723570860077) (lf 990912328639266970) (lf 15168323762)) (node (node (lf 99517413531813) (lf 139654083887216) (lf 99517413531813) (lf 99517413531813)) (lf 117111747289283) (lf 1585320401457348640) (lf 3227925)) (node (lf 7315365933) (lf 6241755205) (lf 136905372803273) (lf 3293515)))) (node (node (node (node (lf 13423018121) (lf 3490145) (lf 13423018121) (lf 13423018121)) (lf 12819243183) (lf 6375989323) (lf 131407546245291)) (node (node (lf 100066162573463) (lf 109961363914776) (lf 100066162573463) (lf 100066162573463)) (lf 12819292327) (lf 119311307415701) (lf 140203907735783)) (node (node (lf 14966579355) (lf 131954818023496) (lf 14966579355) (lf 14966579355)) (lf 12819292335) (lf 123709890978005) (lf 16980476124)) (node (lf 127005338427555) (lf 44535120453701) (lf 843875) (lf 3408169))) (node (node (node (lf 1543675923) (lf 3441003) (lf 1543675923) (lf 1543675923)) (lf 11879702701) (lf 1712209) (lf 8389501035)) (node (node (lf 10404224882845128286226) (lf 1376296) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711590057) (lf 136904298930329) (lf 9372026984762097385646)) (node (node (lf 15100813469) (lf 1917034) (lf 15100813469) (lf 15100813469)) (lf 12752126112) (lf 8265136760400524181660) (lf 3187075)) (node (lf 8560081976655523119240) (lf 8560226109437932765320) (lf 7315677221) (lf 3408183))) (node (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (lf 3691405347) (lf 132506252353743) (lf 139104127639757)) (node (node (lf 4093878299) (lf 128654940913716) (lf 4093878299) (lf 4093878299)) (lf 105015911276715) (lf 12765570287405265141786) (lf 1085498367919587504)) (node (node (lf 8338730055520019054755) (lf 139653010145376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1613893) (lf 140202833862815) (lf 3244301)) (node (lf 1053937981860438178) (lf 129206509461699) (lf 131407143526567) (lf 3227973))) (node (node (node (lf 117108525670547) (lf 3391869) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834773) (lf 14295916739) (lf 62129856897071)) (node (node (lf 2214846487) (lf 139650191573046) (lf 2214846487) (lf 2214846487)) (lf 11658617006051033448476) (lf 53332555817037) (lf 3080313)) (node (lf 1368103) (lf 116561924366530) (lf 123710025212121) (lf 3277079)) (node (lf 15906250925) (lf 13758980293) (lf 1117024664621465800) (lf 3342673))))) (node (node (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 15906513101) (lf 1925227)) (node (node (lf 810733705035423890) (lf 3539325) (lf 810733705035423890) (lf 810733705035423890)) (lf 1387137825643986964) (lf 1744981) (lf 61030076833839)) (node (node (lf 6375596059) (lf 126456320278586) (lf 6375596059) (lf 6375596059)) (lf 69823216705591) (lf 51133398294557) (lf 2072701)) (node (lf 56628540137507) (lf 1468216364308684866) (lf 123709890961617) (lf 3277083))) (node (node (node (lf 1679517) (lf 3457381) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 14027448523) (lf 131407411962027)) (node (node (lf 1261025489527685140) (lf 126454038577176) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12282405017) (lf 972894631594852500) (lf 140203773485287)) (node (node (lf 1318945) (lf 119860995244116) (lf 1318945) (lf 1318945)) (lf 105015911309487) (lf 139103053766869) (lf 210015244501054)) (node (lf 26940786663461) (lf 119310502125765) (lf 6913024067) (lf 3309867))) (node (node (node (lf 5570224147) (lf 3309933) (lf 5570224147) (lf 5570224147)) (lf 11879686313) (lf 62127843418185) (lf 8389533805)) (node (node (lf 120407060603027) (lf 131952670539816) (lf 120407060603027) (lf 120407060603027)) (lf 1116992775226982552) (lf 1117015867454455960) (lf 1657386792662171696)) (node (node (lf 2885984291) (lf 123159932829786) (lf 2885984291) (lf 2885984291)) (lf 5033746499) (lf 69825498701915) (lf 3350935)) (node (lf 10994736874783114616866) (lf 58829979623499) (lf 195719646969892) (lf 3391803))) (node (node (node (lf 29139004497941) (lf 3539315) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 1008921229322191048) (lf 1135039063399415980)) (node (node (lf 6241361941) (lf 102266795671606) (lf 6241361941) (lf 6241361941)) (lf 104466155454618) (lf 121510733373595) (lf 811091)) (node (node (lf 29140078370853) (lf 139653412798566) (lf 29140078370853) (lf 29140078370853)) (lf 46734412161093) (lf 1144037465621479582) (lf 3211535)) (node (lf 4094009387) (lf 1679437) (lf 1071983720075411622) (lf 3293511)))) (node (node (node (node (lf 1122313) (lf 3440987) (lf 1122313) (lf 1122313)) (lf 4228243499) (lf 8707854109071898132676) (lf 61030076801067)) (node (node (lf 30238247673875) (lf 3441023) (lf 30238247673875) (lf 30238247673875)) (lf 99517816152213) (lf 1531274456545771540) (lf 69826438291503)) (node (node (lf 86441664369572614550798358) (lf 138550948364346) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216672799) (lf 68725987057749) (lf 208915598639164)) (node (lf 10847144912193109418018) (lf 127007486189767) (lf 1013431976714764496) (lf 3359011))) (node (node (node (lf 647199) (lf 3408231) (lf 647199) (lf 647199)) (lf 1450033) (lf 13893198023) (lf 1071986469458690218)) (node (node (lf 14563877015) (lf 138548666662936) (lf 14563877015) (lf 14563877015)) (lf 2039991) (lf 136904298930389) (lf 140203773485231)) (node (node (lf 1297089471455674396) (lf 131955623329876) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 140200551866527) (lf 123709890928845) (lf 17114710238)) (node (lf 1333091880732491784) (lf 128107132035269) (lf 15772475619) (lf 3375413))) (node (node (node (lf 12013707411) (lf 3309935) (lf 12013707411) (lf 12013707411)) (lf 1080961229026328744) (lf 12396716465226540220488) (lf 68727060930605)) (node (node (lf 120409073901723) (lf 100067638165556) (lf 120409073901723) (lf 120409073901723)) (lf 34638710399003) (lf 51133398278219) (lf 132507192107185)) (node (node (lf 11208532131) (lf 136354072559706) (lf 11208532131) (lf 11208532131)) (lf 14161584323) (lf 69825364451407) (lf 3514795)) (node (lf 129204227498147) (lf 12175328513094859710530) (lf 1612349146651181126) (lf 3309885))) (node (node (node (lf 10182836931263069331474) (lf 3424633) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12282388643) (lf 1728595) (lf 1957999)) (node (node (lf 14832345243) (lf 119858981978166) (lf 14832345243) (lf 14832345243)) (lf 33539064504365) (lf 999920078253867210) (lf 1859795)) (node (node (lf 10773132750418941878306) (lf 139653681234026) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 11953868503918762827842) (lf 53332690051153) (lf 3326223)) (node (lf 7315267629) (lf 5436448837) (lf 136904835915977) (lf 3490121)))) (node (node (node (node (lf 145140367032329) (lf 3408225) (lf 145140367032329) (lf 145140367032329)) (lf 7449600047) (lf 6376005711) (lf 13355929156955920744490)) (node (node (lf 87421443301523) (lf 98966247473176) (lf 87421443301523) (lf 87421443301523)) (lf 1396149973036711974) (lf 121510330785941) (lf 140203907735787)) (node (node (lf 14966595743) (lf 123158724870216) (lf 14966595743) (lf 14966595743)) (lf 12819325103) (lf 68725718556749) (lf 2072796)) (node (lf 127005338443943) (lf 126457663258823) (lf 1013431976446263456) (lf 3211559))) (node (node (node (lf 1695919) (lf 3539303) (lf 1695919) (lf 1695919)) (lf 1369155862660497452) (lf 16040714439) (lf 1941613)) (node (node (lf 50031738724379) (lf 102265856147496) (lf 50031738724379) (lf 50031738724379)) (lf 1482921) (lf 136903762026649) (lf 9372026984762366017710)) (node (node (lf 15100813471) (lf 1785946) (lf 15100813471) (lf 15100813471)) (lf 1564833) (lf 139103322218653) (lf 140203706269886)) (node (lf 11342766217) (lf 128107668971721) (lf 15772442787) (lf 3506485))) (node (node (node (lf 12013756563) (lf 3441009) (lf 12013756563) (lf 12013756563)) (lf 3557187619) (lf 132505178595533) (lf 139104396091627)) (node (node (lf 1286173) (lf 1474612) (lf 1286173) (lf 1286173)) (lf 11584834534455804051482) (lf 12765570287955625000986) (lf 132507057856689)) (node (node (lf 12013854883) (lf 131956428636256) (lf 12013854883) (lf 12013854883)) (lf 15235342531) (lf 140202833862875) (lf 3211529)) (node (lf 129205167055019) (lf 129206375243971) (lf 128108608643239) (lf 3547567))) (node (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (lf 6863008549520194945170) (lf 6107586627) (lf 62129856929839)) (node (node (lf 990879889489084564) (lf 131953610063926) (lf 990879889489084564) (lf 990879889489084564)) (lf 68723570860061) (lf 999919527894007962) (lf 2039929)) (node (node (lf 94569275629730) (lf 138555109113976) (lf 94569275629730) (lf 94569275629730)) (lf 117111747322053) (lf 12986944728738600452128) (lf 3277077)) (node (lf 11879686315) (lf 7315497029) (lf 136905372803241) (lf 3342667)))) (node (node (node (node (lf 13423149193) (lf 3514795) (lf 13423149193) (lf 13423149193)) (lf 16040468655) (lf 7449731147) (lf 130307900334283)) (node (node (lf 100066162565266) (lf 116558433779736) (lf 100066162565266) (lf 100066162565266)) (lf 12819292311) (lf 121510330671253) (lf 132507192058063)) (node (node (lf 12819095703) (lf 136352864600136) (lf 12819095703) (lf 12819095703)) (lf 12819292319) (lf 123709890977997) (lf 2089087)) (node (lf 127005875298467) (lf 44535120437257) (lf 876643) (lf 3457321))) (node (node (node (lf 1812111379) (lf 3457387) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 53331750412361) (lf 7315742797)) (node (node (lf 10404368998033204142098) (lf 119858042454056) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711590041) (lf 136903761928345) (lf 9372022478413690945710)) (node (node (lf 15100813465) (lf 1966192) (lf 15100813465) (lf 15100813465)) (lf 1597507) (lf 9298167940976811278492) (lf 3195139)) (node (lf 1400875) (lf 8560262138234951729288) (lf 6644342821) (lf 3424567))) (node (node (node (lf 29138736029715) (lf 3391859) (lf 29138736029715) (lf 29138736029715)) (lf 3691405331) (lf 123709085556937) (lf 139104127639725)) (node (node (lf 6241361947) (lf 131953475846196) (lf 6241361947) (lf 6241361947)) (lf 105015911276699) (lf 122610379350227) (lf 8892402629997261095088)) (node (node (lf 1351717) (lf 128658296356966) (lf 1351717) (lf 1351717)) (lf 46734143692867) (lf 140202699612367) (lf 3260685)) (node (lf 1053944579064430763) (lf 129207314800843) (lf 1071984270166999238) (lf 3342661))) (node (node (node (lf 117110136283283) (lf 3416479) (lf 117110136283283) (lf 117110136283283)) (lf 29140480991253) (lf 14295916691) (lf 69826572574799)) (node (node (lf 4228128799) (lf 109963645616186) (lf 4228128799) (lf 4228128799)) (lf 11658900734477227884572) (lf 68725987057755) (lf 3080313)) (node (lf 30239321546787) (lf 116561924391109) (lf 123710025212065) (lf 3424537)) (node (lf 15906218149) (lf 14832738507) (lf 1117024664621465768) (lf 3375445))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18b24bec083094d 0x21aa4bfc351069a 0x1bb437d885d1116 0x260e3a588809303) (w 0x1d9c01849858e16 0x1cfc43c8766930f 0x6244c4c0050062 0xf6c1ad498b830e)) (q (w 0x1c921c5c38b131b 0x99c173498f860e 0xf7c2af84ee9323 0x197c32e802a9327) (w 0x265e43b87f8932b 0x26663a9886b0df1 0x17124cbc9970ec9 0x222c3dd499b82be))) (q (q (w 0x1cec43b8758933b 0x2686002899f8046 0x18ca4d1c06500da 0x124d2c5b507c2) (w 0x1cf4032873b8e76 0x26a633885d0934f 0x8c4d5c7410eb5 0x324d7c767135b)) (q (w 0x26ce13989b184ea 0x324dac52b0055 0x26e624189b78902 0x267e002816d133d) (w 0x1bd24ddc73f0009 0x187438a49bd8b5e 0x27060c28296937f 0x170c4e1c74d104d)))) (q (q (q (w 0x271e18c82e6938b 0xa1a4e4c0d109e1 0x216c41949cb80ba 0x17444e7c7c1139b) (w 0x1ac46c49d1852e 0x21fc43649d3914a 0x1cba4ebc82313ab 0xd742e349d98d46)) (q (w 0x277620084f493b7 0x277e20081fb0055 0x324f0c59f0c31 0x8ac01c49e383b2) (w 0x279e445883893cb 0x18f430849e990f6 0x1a5431a49eb8b3e 0x27be34f803893db))) (q (q (w 0x27c62cf86390c25 0xe24f9c1d90c69 0x10dc4f249f5886e 0x1fc443b87d893ef) (w 0x81610281c493f3 0x1d0439f85a10009 0x27f623886ec93f7 0x171a4ffc59d0b89)) (q (w 0x222c4164a0186d6 0xa1c2e987af1407 0xa0a502c253030a 0x1c12503c25505e6) (w 0x27543d84a098bd2 0x1f92505c6ff13ab 0x28363b487e590d2 0x1c02507c871111d))))) (q (q (q (q (w 0x1fba508c74d10e6 0x208c2e347ef8e9e 0x2846508879e9427 0xb543e2c7530f89) (w 0x1e664348798942b 0x285e3f6885b10e5 0x208c50cc59d0b8d 0x286e37f886d0e92)) (q (w 0x215a50ec4ff0e1d 0x1bfa50fc86f10e2 0x222c4444a2193ae 0x1c94512c86b1447) (w 0x19e4514c701144f 0x28b64e187b49457 0x1eda517c87f1001 0xa1c518c807103e))) (q (q (w 0x209c42d88049467 0x284a413c491100b 0x1d3c4034a138e92 0x28d651286fc8e9f) (w 0x1ee251bc86d0df9 0x147427847b98ea2 0x28ee1f084f69473 0x28f63a988890e49)) (q (w 0x28e251fca0b0505 0x28440d54a3988f6 0x29062a387269423 0x21b4521c87f10f9) (w 0x291e380870f148b 0x13da524c69d0e61 0x222c42e4a4b87be 0x1e7a526c6ed0f5e)))) (q (q (q (w 0x214c363479f8e9a 0x27fa527c8890ea6 0x9b41734a518c8e 0x1e1643c878494a7) (w 0x295601880bf0ece 0x295e39384250e49 0x29663a5886f0df5 0x1c1252dc74b10dd)) (q (w 0x283c3924a5d8bea 0x1e0640f878094bf 0x208a530c6630055 0x28d43914a6390fe) (w 0x1ec643f87b094cb 0x1c8a533c7cb05fd 0x1d2c40c4a698832 0x29b6113803894d7))) (q (q (w 0x1b8a537c6b10e5d 0x6642f04a71886e 0x167433c85d08333 0x29d62ce85d294e7) (w 0x19e453bc59d0b9d 0x29ee4c1880294f3 0x298253ec9830f65 0x20842e34a618cc2)) (q (w 0x29fe39288890ea6 0x1c8a540ca231041 0x1d443d04a838d1a 0x1e8606882ec8ea3) (w 0x1c2a542c253050d 0x2a264408a878c8e 0x13da545c6eb0921 0x1bc43174a8d81a2)))))) (q (q (q (q (q (w 0x2a465408722951f 0x1dba549c44b0af1 0x29a23a3c0310e8e 0x191c386476f882e) (w 0x115622a840e94d3 0x1f463b5884d0fa1 0x208254ac0310622 0x222c4104a979406)) (q (w 0x2a6e34b872e9533 0x1c2c54eca2310f5 0x1d4c444872a953f 0x21b2444c8210cf2) (w 0x5f42f34aa1945e 0x1fb642d87ec9547 0x28da552ca350e4d 0x12444008aa78e92))) (q (q (w 0x1b9410f86da9003 0x2aae33787229553 0x28024f7c6a113dd 0xe3c2ef4aad8dce) (w 0x2ac61908732955f 0x1cde19186a50e6d 0x217430884d30dd9 0x21ec41cc7531072)) (q (w 0x14b44da4ab38e22 0x44c08f833c936b 0x2ad600880aa8227 0x1c5433189b50e2d) (w 0x2ae635086e2956f 0x24e255dc40906f9 0x19aa55ec9150972 0x2afe206802b0a6e)))) (q (q (q (w 0x1cbc399832513ed 0x4f429b85929583 0x2b160ce85e09587 0x14ec5304ac78d42) (w 0x13c2564c7170e2a 0xff41be4acb88f6 0x21dc3f84acd869a 0x1db440a884e8fe3)) (q (w 0x1232567c0310d22 0x2b461b585c3100a 0x1c2c553caa710f9 0x2b564c2882495a7) (w 0x2b661b58ad78b86 0x123a56dc06b0509 0x1c2a56ec8750e9e 0xc0419e4adf8c7a))) (q (q (w 0x1cee39e873a95c3 0x170a39eca210b85 0x1ac2474ae386d6 0x2b9e4c2886e95cb) (w 0xa423acc7590045 0xc843984ae98936 0x2bb6033828495d7 0x186430983ed0799)) (q (w 0x26be4d780308c33 0x1d063a083651375 0x170a39fc8790e7d 0x2bbe2cf89bb8c72) (w 0x297e14b8a5f0f7d 0x170a578c63d0e19 0x2bce2cf863f06da 0x1c2a57ac1850ba5))))) (q (q (q (q (w 0xda42e14af78a1e 0x2bee34185d095f3 0x209257ec44b0d89 0x2bfe38889839306) (w 0x2bc2580c1a70d8d 0x20942e24b039306 0x173a582c8810e96 0x20842e24b078d06)) (q (w 0x2c2e2dc86f49613 0x2c36571836b104d 0x1712587c3e509ed 0x208c2e24b118b3e) (w 0x208e37e886d0e92 0x179a589c5210e2d 0x4a42bc419f833e 0x2c5e5108a00962b))) (q (q (w 0x150c58cc66f0e5d 0x2c7624180d29637 0x1bd258fc6730e45 0x19bc36f4b2182a6) (w 0x2c961b5848c9647 0xa2a593c16b050d 0x29ac4374b2982d6 0x1c00485b890df)) (q (w 0x1d4c42e86ec94d7 0x2cae435825310bb 0x2cb605880af00b5 0x2cbe2ce81870ba1) (w 0x1bfa598c5af0c59 0x2cce0358add95ba 0x280259ac74f0919 0x2cde0b58283145a)))) (q (q (q (w 0x223c59cc8711061 0x1efe43887be9677 0x15ca59ec297111e 0x6142e84b3f8896) (w 0x2d0e03582869683 0x2d1659f886f0df1 0x170a506ca0d0061 0x223c3914b478c6e)) (q (w 0xbb23a5c8310e96 0x2a643dd48318c4e 0x2a660b589fe8f77 0x129a5a4ca6b0de9) (w 0x1fc1484b4b86ba 0x1d3440d8572969b 0x1745a5474d90b2 0x27ce2db89f29037))) (q (q (w 0x2d2e33885a50b9d 0x29925a7ca43102d 0xbcc5234b518cf2 0x2d5654e872296a7) (w 0x222c4294b578e16 0x2d6e2ce8af496b3 0x2d7637d864715cd 0x1d263a4887d0e15)) (q (w 0x20b43a9887b0e15 0x1be431b8ae68ea7 0x18b437882e695cf 0x2d86179870e96bf) (w 0x13da5b1c6470b85 0x1bcc1f089a505c6 0x2d9e1ae85c296cb 0x2c3e00480d1161d))))))) (q (q (q (q (q (q (w 0x20725b4c63b0e15 0x1a0c532481d903e 0x2db633786e096d7 0x20ce42d88330b9d) (w 0x12123b4c7690061 0x2c42242c0070016 0x2a842464b6f8c72 0x216c42c4aa18df2)) (q (w 0x2dc627c8b5c90b3 0x2dce53c8b3b0e4d 0x1bb43918a0f10c1 0x2dd61618600941f) (w 0x20b25bbc2770de9 0xdac1d049999332 0x2dee337862e96f3 0x2df62ce864715c5))) (q (q (w 0x34a5bfc6a70e5d 0x191c3624b8180ae 0x1f0e3eb87c29707 0x1faa5c2c0e30ae9) (w 0x1d4c53c47eb90e2 0x5ac50247538c8e 0x20ce4198890940b 0x20923bfc8710efd)) (q (w 0x2c14385482590e2 0x2e1e13686f4960b 0x2e26362874910a9 0x261624689851005) (w 0x1c2a401c8711005 0x192c2e24b8b8c6e 0x2e3e4e78296971b 0x212a5c8c2550505)))) (q (q (q (w 0x1a74397484b90ee 0x2e5618d87389727 0x2e5e2e78a970b85 0xa0a5ccc34d07c9) (w 0x27144314b9b945a 0x1d9643b8764938b 0x2e762ce859f12bd 0x2e6e0b58b9b1531)) (q (w 0x27161b589c513f9 0x2e7e12a825311cd 0x1cc25d0c4711649 0x2e963528ba38646) (w 0x90e12186a50dc5 0x1a945d3c32d0e61 0x27f440f88649753 0xdac238848d100e))) (q (q (w 0x207e0c289d0900f 0x2b4242fc85f0dd9 0x101c23349d18b3a 0x19c431d86c4880f) (w 0x14dc01549fd8896 0x14e401545358a6a 0x2e1438745398a76 0x2b4644088190a2a)) (q (w 0x2e1601380250cd1 0x2eae12d830705ad 0x17142e485a106dd 0x1f8643b87e0975b) (w 0x2ebe01887650f51 0x199a02cc0591691 0x2152332c6650052 0x2d2638686679486))))) (q (q (q (q (w 0x1b8a5d8c59d0ba1 0x191c4974bb388ca 0x20b65ac882c976b 0x2d6609b80cf0249) (w 0x2ede08880eb0281 0xb925dcc4ff16b9 0x7641724bbb84ce 0x2efe2a38a64977b)) (q (w 0x265e22789970061 0xc4a5e0c6830e45 0x19ec33e80310fa2 0x1f4635387388627) (w 0x1c325e1c1f905c9 0x1c2a43ec87f10fa 0x5541724bc589fe 0x10643644bc782ae))) (q (q (w 0x2f2e31c892c9793 0xa5a3edc8790fb5 0x8d45e6c209040e 0x8c3ad88790f56) (w 0x1f7643487dc979f 0x2f46011836f0eba 0x1eaa547ca8f05c9 0x26ae11a80231356)) (q (w 0x1b1239fc73f0009 0x13fc4934b499692 0x2f5631d870c97a7 0x1d825ebc6e70b85) (w 0xa123b0c023102a 0xbec1424bd981ce 0x15343934bdb80ce 0xa5a5efc30f17bb)))) (q (q (q (w 0x8a5f0c217042a 0x1c2c17d82f90a26 0xbec3874be38e1a 0x1cca5f3c51517cb) (w 0x7ec0ee4be98aae 0x2fb61e9862c97d7 0x1c3a3b2c7650061 0x7441724bef81ce)) (q (w 0x196432d802a97e3 0x2fd634c803897e7 0x17c0534bf78d36 0x2fee08e82e697f3) (w 0x21b25fec0ef05cd 0x190c011487d90fa 0x21e43ad8be30c8a 0x2f9c34480310ece))) (q (q (w 0x1d9e43f883a8eb7 0x21c43d9483b90da 0x2f8e3f883cc8f67 0x1bf25ffca23163d) (w 0x216c41f487d90fa 0x216e1ef843a907f 0xf7c2d786a90c59 0x300e1ce86c49803)) (q (w 0x301636e842d0dc9 0x301e21c842b0dc5 0x18ca604c6570e29 0xff45cc4c0b87be) (w 0x78e0f182049733 0x2b1a102c5af13d9 0x120c58749ed8b66 0x16602b8058958f)))))) (q (q (q (q (q (w 0x2c12587c59d172d 0x19e41894b058c8e 0x2e5e2cf89c48627 0x123a1c7430009) (w 0x1d7c01140058e8a 0x1d763ae80228e8b 0xc2011c7630045 0x1db4018475f8ed6)) (q (w 0x43e3c4810e8063 0x1bb20a6c78f0299 0x2184376476390c6 0x1db643286ec8ed7) (w 0x1e0a376c8670dd9 0x222c40547838fae 0x536445814c8f13 0x20323c7c87f0f8d))) (q (q (w 0x21fc42f47c790fe 0x1dae438876a8faf 0x1dca3d1c8770f45 0x21e43d2477390f2) (w 0x1fce43c87f28f4b 0x1dea3bac8690ee9 0x21a43c9477b90d2 0x1d0e43487428f27)) (q (w 0x1d7a3a2c84d0e89 0x20543f3475f909a 0x1fd640a87f48fcf 0x12018c8150061) (w 0x1f5401140058faa 0x1f5618a8a528047 0x18d2405c16913fd 0xd6a406c62d03f6)))) (q (q (q (w 0x2034015481587c2 0x281a426c4e10a52 0x2034336485f82d6 0x9c06948618c5a) (w 0x217c53e870c90c7 0x1812432c2f30c8e 0xeb62f085e7075a 0x219e1a6837510c1)) (q (w 0x2132434c1f70c5d 0x11fc37a484d8a4a 0x3d4250487184d6 0x14fc2504877894e) (w 0x16dc006487990ee 0x217c467487f8b6a 0x294e2d885de9117 0xeea04fc121013d))) (q (q (w 0xddc1dd4c0d86e6 0x30460908098981f 0x304e23e85b50de9 0x158e2b380350ac5) (w 0x159e2db82690de9 0x1af460ac0330ad1 0x2d6c47e4c178872 0x1c9a5adc8cd12ce)) (q (w 0x18f44b44c19860e 0x167c2e14c1b8c8e 0x307e31e85c2983b 0x30744b74c21973a) (w 0x309608e80d29847 0x23d2613c6710c21 0x30a660c88f7163e 0x308c615c63d12dd))))) (q (q (q (q (w 0x2bee2d28afa9847 0x272616c4350731 0x17ac2ef4c2f8242 0x18d440681da9863) (w 0x30d601b84311867 0x18ba61bcbf30c59 0x179a61cc1d917e6 0x8a40ae4c3b833a)) (q (w 0x45c0a04c3d844a 0x310600881ae987f 0x26ba621c63d11e9 0x4a4622c4490886) (w 0x10ac21a83c0988f 0x312e0e586309893 0x24da626c25b052d 0x313e4a289390a8e))) (q (q (w 0x314651a8c1911d9 0x203a629c785130d 0x38426b848f1006 0x1d7c3c6812d01b2) (w 0x13ec2b985750ede 0x36645288a308e2 0x249406c806b164d 0x235c12a88bd0f62)) (q (w 0x2074393830b0612 0x21b443588751446 0x313c62882ad0dfa 0x3664a08903128a) (w 0x167c49e86a71275 0x1ccc06c4c518b3a 0x31562ce893a81b3 0x1f5c62bc59d1255)))) (q (q (q (w 0x316e1b6848c98b3 0x1cec3ac8c5d8a1a 0x168c036806505de 0x1f5c1438b910b42) (w 0x317e12a8a2f0f62 0x3064630c2af11d9 0x24e462f888d18c7 0x31960b58471128a)) (q (w 0x1e32633c0050fd1 0x31923c6c12d0e8a 0x1f5c4464c65989e 0x22f2635cc1918d3) (w 0x1da2632c93718ca 0x3194492477b8ef6 0x314c05e4c6591ae 0x1ccc632890298a7))) (q (q (w 0x317c44640d981b2 0x24e4393816b08e2 0x251445e893711ae 0x1f5a632c925189e) (w 0x1bec4a04c6d84aa 0x223c638ca5b18df 0x3196632890298e7 0x17bc47689c11275)) (q (w 0x245425f8705056a 0x1234035836b1142 0x314442e42b5891e 0x317c3de82b50ffe) (w 0x5ac238825509f6 0x24dc46b89390e5e 0x24b215ac301117a 0x16742cf892b0d4e)))))))) (q (q (q (q (q (q (q (w 0xad615a892498a3 0x11c437e8c5f10d9 0x24dc46b893902d6 0xad44928941117a) (w 0x3641808c651206 0xad64ca871481b3 0x1c12632c7170a76 0x31de2598c758bde)) (q (w 0x1d7263cc04509b9 0x2ec4d04c7b8eea 0x1c405185748177 0x1cec3ae877109fa) (w 0x5fc17882ef0e86 0xa5c14c8b91050e 0x11dc15788ed060e 0x1efc3b5881d08f2))) (q (q (w 0x318c44788930f66 0x954632893d0b3e 0x24dc46b893902d6 0x313c4a28943117a) (w 0xc244d740a3890e 0x18fc4d647718616 0x1a24631c5c5130e 0xbbc18583090b3e)) (q (w 0x1c9c391893d05e2 0x1ec45118c650506 0x954436886b14c6 0x22f446b86fb02d6) (w 0x250c6278941128a 0x158c16480d90146 0x36621484668147 0x246a63ec673177d)))) (q (q (q (w 0x10dc1c94c7f98ca 0x320e44687229903 0x283e2d28683141d 0x123a642c3070531) (w 0x1d62643c06b09f6 0x112c48d4c898fe2 0xabc4744c8b92d2 0x323e0c28afa991b)) (q (w 0x324617781670505 0x13f4222c4450ae5 0x60c0c0898889fb 0x325623b87d69927) (w 0x206c14345ab8b56 0x206e53187b10b8e 0x206a64bc4f909b1 0x92c3704c9982d6))) (q (q (w 0x1bec5128c189937 0x32761a08388944b 0x212632a80231091 0x171c4c383f71359) (w 0x167454c8a83193f 0xf1464b4ca182d6 0x328e23c8742992f 0x2c92652c06b1129)) (q (w 0x22aa592c47109f6 0x11d439d4ca7967e 0x28cc5724ca988e6 0x28b41434a3380d6) (w 0x32b633c898e9957 0x325e3168c970e31 0x122e373848b0b8d 0x9546484caf850e))))) (q (q (q (q (w 0x144428689ac9923 0x32ce339898e9963 0x1c5a65ac6950bbd 0x10c45cc4cb78a4e) (w 0x1c5c29682b49973 0x32f60b585c89977 0x282e0b58a0b1721 0x318e2cf868b18c5)) (q (w 0x167454c868f193d 0x67401c4c9f82d6 0x330631f8612997f 0x330e32484490d89) (w 0xe92662ccb71249 0x36c16b4cc78022 0x45c19e4cc9850a 0x28c66289429997))) (q (q (w 0xbc40368284998b 0x32ec4624ccd84aa 0x333e55b88c70ce6 0x33462db81cf0c5d) (w 0x1b1c36282311889 0x311625f8c748463 0x18dc2e286e718bd 0x2234412816b0e2a)) (q (w 0x334e45e8723111e 0x22f266ac52d0e2d 0x8c44b44cd782d6 0x167c31b8ab7132a) (w 0x333444888590b8a 0x1c5c412852d1922 0x223c3d987150c6e 0xb1415788988463)))) (q (q (q (w 0x954143806b19b3 0x11d43be809499b7 0x1ac51980a70ebe 0x7f419e8cd9024e) (w 0x24f2053c4f9136a 0x29c38b4cd98b3e 0x336c3db87810e2a 0x263c180830904aa)) (q (w 0x152c66b82310e4a 0x29e45e8cd30a9a 0x24f2118c36b0b91 0x336e49f8cd38ce6) (w 0x1c5466a8ab7132a 0x1dbc2b940a7814e 0x2f843bd809299bb 0xd8c246477b8532))) (q (q (w 0x19456e436388e6 0x32bc62f4cdf88ea 0x298c12a816b18bf 0x338637e886d0f62) (w 0x32c41b18cdf0e85 0x1d943b489870eb2 0x15342a5830919c7 0x288c51787230e4a)) (q (w 0x21b43d88ccd10d6 0xdb424a4ce58dfa 0x1d944c387591962 0x5946678ce499cf) (w 0x298c3d88c5f02da 0x95446486fd10da 0x21b45178ce298bf 0x8540d44ccf8dfa)))))) (q (q (q (q (q (w 0x2ab42464ce38416 0x33844a04aad86d6 0x1242053c0a718be 0x19cc4b54c5f86d6) (w 0x9bc138800c99c3 0x167c42e8b0899cb 0xa1c2cf8a4c9613 0x28c0538944949b)) (q (w 0x5540ed40a3998a 0x2560228094814f 0x331623984750e7d 0x2552051c0a31285) (w 0x24e2674c9570ce6 0x168c4fd40a38146 0x171c130874093f7 0x261a3a0c9fb10ba))) (q (q (w 0xd8c39f4ceb8fe6 0x18c39f43638eb2 0x12341b683650eb2 0x261c6588cc515ba) (w 0x19cc46f40638eca 0x19e446d4ced91ba 0x167c46e4cef91be 0x28e05188d699e3)) (q (w 0xd8e3b28363130d 0xd8c66ec54b19b9 0x2d4e2878b5286c7 0x2204679c7b310bd) (w 0xd8a67bcb6119eb 0x194511816502da 0x9545c88ccd050a 0x1ecc40e83090616)))) (q (q (q (w 0x220443d88851006 0x24e4179850f16c2 0x19424743638146 0x51c6624cf988ea) (w 0x2fc0368289091e 0x33e43af89870f0e 0x22043d988030992 0x1f1416a821105ae)) (q (w 0x153439282f304aa 0x21ec51187270a96 0x71a67dc50f16c2 0x28543d7460f8c1e) (w 0x1f2250acc9103d2 0xbcc10882d519e6 0x33ec49c421184aa 0xd8e4a280a306c6))) (q (q (w 0x261c3b7812d0af1 0x4b644788190f16 0x2fa67dc6531359 0x1d1401f8cfd8f0e) (w 0x33fe12a8c91050a 0x34061798a0b1281 0x152c0e3875b0e45 0x1d8416c89870f4e)) (q (w 0x324467f8161135a 0xc2c12a82f31722 0x2d842898be70612 0x2b2a681c88f0f92) (w 0x26b40f482d9016a 0x340e4408d029a0b 0x152c4c38d051249 0xc2c12a82f30a86))))) (q (q (q (q (w 0x2f9c67d4d058612 0x2d8428982f30e1a 0xc2c682812d19f7 0x1c345f387c90612) (w 0x2d8428984f905e6 0x2545fc412d9102 0x26b40f482d9017e 0x1d7c4c387870efa)) (q (w 0xc2c12a854b0ae2 0x261a04ac309060e 0x15c6184830b19f6 0x119a3bec2af11d5) (w 0x18b436d84b307b2 0x23cc2d785e91412 0x1df415788f511ee 0x15c42088a830cfe))) (q (q (w 0xc24183830b0eb6 0x19bc179870d0c6e 0x2f9c26480950e46 0x2d8428982f30e1a) (w 0x340c3db8781025a 0x13243e48881111e 0x144c3c68578812b 0x4b62a58cdd0ede)) (q (w 0x2566808cf30129 0x261a2b8c24b0dc9 0x28a096c9ad025a 0x111204ac363012a) (w 0x25445e44458a26 0x1e3663d8070812b 0xb5a3dbc2551429 0x22343d9878f19fe)))) (q (q (q (w 0x261c1088725111e 0x1c3428987b7135a 0x153412a82f316c2 0x1f146644a158a96) (w 0x2f9c440887b0f66 0x2a4008844e97f3 0x1c40e3863b0af2 0xb4017810301f6)) (q (w 0x33fc3fd87750f4e 0x1d743b08161007e 0xa1416b82d5135a 0x1ecc3c7881d1722) (w 0x223c44688930efe 0x144c3db8a150e4e 0x9541798b610e1a 0x9541798bf881f7))) (q (q (w 0x22f42648cf501f6 0x2561b180a3012a 0x204207dc2f31415 0x25623bfc51b0e8a) (w 0xc1c47880fb055e 0xa143d987c8942b 0x1dfc06f80e705ae 0x2d8438683f90f6e)) (q (w 0x29523dbc25505e6 0x36c01f8211020e 0xb5c392872714ae 0x1ecc3e28a23050a) (w 0xbcc3db888110f6 0x2544608a1504aa 0x25141b184c90146 0x40c02280be812b))))))) (q (q (q (q (q (q (w 0x24ac33c892e8207 0x2d8454e87268423 0x24da1b1c4ff0a8e 0x221c5b087b789fe) (w 0x254051885f0f72 0xb5c2668726812b 0x21b4435878f1446 0x22f404a89388147)) (q (w 0x13362878bd2812b 0x1c32443c3fb08cd 0x295617a8a158ca6 0x337417a83f3135d) (w 0xc2c387870b0ae6 0x235a54ec7270612 0x96c6424095812a 0x2fe6329880a97a7))) (q (q (w 0x32161858309130d 0xbd438681e905a9 0x332602e8b2683d3 0x33ce43687b1164d) (w 0x2bb612a82f115d9 0x2f6267ac161050d 0x204c2a94bd985e2 0x33cc37d45538ebe)) (q (w 0x318e0b58c629027 0x325ecc25517b1 0x32741d24cf3818e 0x327a64ec0110746) (w 0x12a267dc54b0a9a 0x1340434cff81da 0x6842f34d0381da 0x341e08e84f49a0b)))) (q (q (q (w 0x32631c68918c5 0xfac26e4d0987c2 0x2dc26b43eb89ae 0x34362db86f49a17) (w 0x14046854d0f84de 0x120c13886f49a17 0x341e68384ee9a23 0x344e1a583a906f1)) (q (w 0xe1a68acc2509e9 0x4a44d74d178fc2 0x2c9e12a8b269a33 0x29a25b9c38116e5) (w 0x2d3c2b94a6985e6 0x20cc5414d1b96c2 0x313a419c68d070a 0x143c4924d1d88f6))) (q (q (w 0x29f653e82849a3f 0x348623d85270949 0x12a2691c59d12cd 0x2eb2692c4f11a06) (w 0x1f6e3ed89ad02d2 0xd34693c3fd06f1 0x1742695c4a11a53 0x31322d4c5a90302)) (q (w 0x7ac11b4d2d830a 0x6b2697c1ad0356 0x1c2a10ac20b042a 0x34c62b98b4f969e) (w 0x29cc3238b0113fd 0x193e327870c9603 0x11143ac4d3385ea 0x1d7269ac81915a2))))) (q (q (q (q (w 0x145468c4d378fba 0x112c59f84450af2 0x34e617b870e9a33 0x19343854d3b8a2a) (w 0x34cc69d87590a26 0x34fe02f89fa9a7b 0x32f26a0c06b0921 0x1d626a1c36d0c92)) (q (w 0x32446668287134e 0x8c3fe49a784aa 0x351e2d287d69a8b 0x6bc0d58207046d) (w 0x352e33987249a93 0x24946a6c5310e2d 0x16842d189a69a9f 0x350c143848b0fae))) (q (q (w 0x298c04a8d4f02d6 0x1bec43687b104aa 0x269e49f89411286 0x1c626a1cb1f1279) (w 0xdac5774d4f8c6e 0x354e34087249aa3 0x270c3b14d558612 0x35665408b1e9aaf)) (q (w 0x14dc15a4d5b95de 0x269c45e4d5d8e2e 0x2c7c33c895e934f 0x28c42484d5f8e46) (w 0x2dbe0b58b6e9ac3 0x20946ae8d63927a 0x35746a18d65911e 0x350e04a893f1286)))) (q (q (q (w 0x252a6b3cb1311dd 0x20826b4cd5d1626 0x167c31c8b6f1072 0x359c6ae88f50ce6) (w 0x19cc6ae893c9073 0x9541578839131e 0x1ac62f48399aca 0xb344f389f098bf)) (q (w 0x20e449f4d659042 0x11ec28e84a49073 0x350c41c89429acf 0x164a41cc9a7012a) (w 0x1d3c3b649a7827e 0x20e641c88bc9a87 0x35ae43d878909a9 0x35b6284850b0ee1))) (q (q (w 0x24926b7c865127d 0xabc4774d718a0a 0x28f651e887a9ae7 0x231a41ccd6f1071) (w 0x7940e34d6f8c8e 0x27541424d75828e 0x35de03589d58dfa 0x25426bcc8391179)) (q (w 0x128a6bdc5310a3a 0x11bc37389db93b6 0x63c11b81a89afb 0x168c3cb87ab1aff) (w 0x35ec6be87d713f6 0x1e7c4368a630d82 0x1ec45934d7b90e6 0x32846bd4d7d90da)))))) (q (q (q (q (q (w 0x35f402e805f0502 0xc1c1858255124a 0x298c17782f10612 0x16bc64b4d7b90da) (w 0x24cc495892d0cae 0x2c9c02e828113b6 0x136423786e709f2 0x1a34344841f09ba)) (q (w 0x1c8c337880f059e 0xfe426c4281911e 0x324c34883c70c2e 0x11dc39f8161029a) (w 0x21441f586e708f2 0xa0464287710e8e 0x21ac53187b11af6 0xc2c360825510da))) (q (q (w 0xb3c17782f10612 0x1c8c41e880f059a 0x250a0a6c6fb111e 0x58639186891ad2) (w 0x1c8c3608ca10d21 0x1d1c428886d14c6 0x298c447872318c6 0xc2418582f110da)) (q (w 0xab4475428185de 0x5841404b27913e 0x1744ed4161911e 0x1b9c27c816b050e) (w 0x107c26e84d908de 0x1c467a873e8503 0x1dcc1f5847908ee 0x5841408c850ee2)))) (q (q (q (w 0x9544368a630f62 0x203c16782ef05e2 0x534593888f0e46 0x282c52c86fb060e) (w 0x171a0a6cd79012a 0x1dc44fd85c507ee 0x250a0b0c54f190a 0x58449342819a9a)) (q (w 0xa1c02f87190a42 0x1bec4368a630f62 0xbc41778b2702d6 0x282c499830704aa) (w 0xa044998ac314c2 0x35e404a814d0a86 0x25dc5648930829b 0x135a0a6cd79029a))) (q (q (w 0x92c19e416188e2 0x168c2ce8d7e859f 0x1d043eb87970f56 0x1e7c14380650916) (w 0x21cc4358a630f62 0x9540b586fb10da 0xc2418386c105de 0x5ac52643099416)) (q (w 0x35744a7896b08e2 0xab4456806b156e 0x534184897711f2 0xc1c6bc8255012a) (w 0xcf41258534829b 0xc0438b83098b12 0x153c39143eb9286 0x2541f5814c8917))))) (q (q (q (q (w 0x35343be414d9af2 0x330416984da87d7 0x33344d68503078e 0x203c41e8c851922) (w 0x21743b5854f0f5e 0x11c42d28683141e 0x2adc6ae8d7311ea 0xc1c12a82af11e6)) (q (w 0x2e5c47a42d39412 0x18dc1578c8d11de 0x1c7226ccd5d156e 0xc0425c84d90612) (w 0xc1c12a83eb05a6 0x35e404a814d1286 0xb4e34a85e0829b 0x532184c54f1505))) (q (q (w 0x1bc4619414d9a02 0x13662d289a887d7 0x140e02f82590509 0x1c7614c82130535) (w 0x1d06210810d130d 0x16c43b9c5b30019 0xa14518848e8efb 0x1b1a3d7c2f30a0a)) (q (w 0x84c1048a73105a 0x26b2416c6790c8e 0x20b43a080e903da 0x220c392870b0e1a) (w 0x170c41089c31446 0x1b143638447073a 0xe7633c859d0c8e 0x20b4223c9ad0e81)))) (q (q (q (w 0x1c940f8836901d2 0x27fc2e1870b0e1a 0x214c4128a431446 0x1674323885710aa) (w 0x170a1cec39d0cf2 0x224441288591806 0x191c1ce8723111e 0x26aa1cec6790b3a)) (q (w 0x7c41fa820701d2 0x2c04385870d0d8e 0x21644ff85c314e6 0x22444128b391486) (w 0x1674323888f111a 0xd041c348538cf2 0x15bc22648ad8842 0x270c441870b07e2))) (q (q (w 0x1fe43f488ad0b86 0x191c36287650e8e 0x1c94416810d0b3a 0x214c3918421073a) (w 0x7c4223439d8cf2 0x1c34456c3f501d2 0x290c4ff85c30e16 0xe7442b8855104a)) (q (w 0x20b4391859d0c8e 0xe7633c88530e4a 0x7c43ac876f0ec9 0x27fc38686c501d2) (w 0xfd45318a4310ae 0x2c3c3a9882f1672 0x434416839d0b9e 0x19e442987250e46))))))))) (q (q (q (q (q (q (q (q (w 0x1f5a1cec6470b3a 0x28523a9c5a304ae 0x16bc65a482d85f2 0x215e0b2899e90a7) (w 0x170a477c3ff0055 0xfa41b749279aae 0x267e19582e4929f 0x26a62e286e90505)) (q (w 0x1f6e22687db0ff5 0x276e2cf8d5716dd 0x2faa505ca6310a9 0x283e4c882eb0446) (w 0x2856106814b0389 0x1bea518c1110b21 0xc4a526c6c5143e 0x174414d82970212))) (q (q (w 0x6144108a03133a 0xc4e129859d1532 0x1742561c0ef05d5 0x20942e14b01905e) (w 0xd2c1cc4b279102 0x30ce06484f49807 0xf0a631c471190d 0x943354c8d8bea)) (q (w 0x5b45884c97804e 0x32d621884f49943 0x33061b683651341 0x1cca5a7cb4f167d) (w 0x17bc1c94cf58636 0x355e35387309a03 0x280414386e71ac1 0x1cea6b0c16b06d6)))) (q (q (q (w 0x2db26b4c5a10b46 0x174431b822f087a 0x27342e181ad074a 0x1f04531879f0fda) (w 0x16740c28c4d0f7a 0x32a43c8816e9ae7 0x48c08e82e88f23 0x35f60b588229af7)) (q (w 0x35fe0b5859f1045 0x113c6c0c12b0af5 0x1f5c2dd848c9b07 0x12243eb45bb945e) (w 0x290c2dd870a9b0b 0x361e0eb862e8b77 0x36261868be10e49 0x1c8a6c5c31b17d1))) (q (q (w 0x123a6c6c67f0a96 0xc2c5ee4d8f88e2 0x364610f824e97bb 0x1eba6c9c31b05c9) (w 0x157439947af80d6 0x166c37a4d95864a 0x1d143e682fc9b2f 0x366e19b85929b33)) (q (w 0x26023d7c4710f5d 0xd0c1e64d9d8b3e 0xbfc3a287cc9b3f 0xc0405a82e68f9b) (w 0x36862a3872709ae 0xa626d1c47b0951 0x369e1878da58122 0x2f2327c2f90c9d))))) (q (q (q (q (w 0xfd43854da9807e 0x36b63288cbd1b57 0xc3c14c810b0e4d 0x36be20f84dc8217) (w 0x1d926d8c76f0899 0x68c2f34db38d12 0x1cfe39f87409b6b 0x36de3938a570aa5)) (q (w 0xbb26dcc3650e85 0x6326ddc1d7065a 0x10842e74dbd8f32 0x36f66de87689b7f) (w 0x123a6e0c32d05c9 0x1c3a6e1c4710a0a 0xd7c4d04dc58a0a 0x15ec20b844e86bf))) (q (q (w 0x97c23a87d69b8f 0x372e12c87d69b93 0x40607f81010e4d 0x18b26e6c55f0e71) (w 0x37462778dcf8872 0x374e1ef86990c59 0x1b226eac45d0db5 0x16842e34dd7873e)) (q (w 0x1a0c3924dd986c2 0x35843748a009bb7 0x15443934d6182d6 0xdac4138d609bbb) (w 0x1b363668594904f 0x361a6b0c1190131 0x209a6efc5af0d56 0x12e463a482780d6)))) (q (q (q (w 0x17d425c87049bc3 0x59412b82869bc7 0x379e0b189a09bcb 0x37a60c18ce30ba1) (w 0x379e4ff880b1bcd 0x215e1b6836510ad 0x5da6f5c14b0319 0x179a6f6c291057a)) (q (w 0x28fa6f7c5af0d4e 0x3bc06a4a3f84a6 0x37ce07981409be3 0x76a6fac0f10679) (w 0x151c5524df783f2 0x37ee25a80869bf3 0x2f426fec40b06f1 0x2f9c1a285130a1e))) (q (q (w 0x2f4652187d70e16 0x240a6ffc0ef05d1 0x2372696c93b1a5a 0x1546084e018ce2) (w 0x11ec65a8aca9823 0x1fc04280d4996b 0xa5c3378aa29c07 0x2bba551c307131e)) (q (w 0x1662702c6fb13ae 0x1acc5d14e0788ca 0x382e19287329c13 0x15d421f80e3135d) (w 0x2be2706c4450ae6 0x12b42c74af98ca2 0x11c44c04e0f88ca 0x41406f8c529c23)))))) (q (q (q (q (q (w 0x1c52629c4dd09aa 0x384e38b853714c2 0x328a70ac0eb01a9 0x6c1de4ca388ee) (w 0x38662de87d69c2f 0x1c3c32682f70eb1 0x8246a94e1b8e16 0x38760ec86329aa7)) (q (w 0x239c4888c8f1211 0x349e4bf8d269c3f 0x1b72710c6390c21 0x300c1e14e23849a) (w 0x20c2524e258782 0x38a613386f49c4f 0x15602a80530de9 0x37f2715cbc70345))) (q (q (w 0xd441bc4e2d86a2 0x38c62878ad89c5f 0xdac3628a0b0b85 0x290c5b44e338896) (w 0x38d64fe850f10aa 0xdf271bc0d109e9 0x2ce42e74e3986a2 0x38f6282870a9c77)) (q (w 0x30824c2c63b1309 0x2b5a56ac63d15aa 0x2fbc1454e3f8c8e 0x2fbe3d88a4305f6) (w 0x1712720c6510e15 0x3441754e438c7a 0x1be44eb85c69c8b 0x39260dc82a09c8f)))) (q (q (q (w 0x2a2a725c3570731 0x208a545cd7700d6 0x288c5554e4d8c72 0x1ac5864aab8dc6) (w 0x39461f084ee9c9f 0x105e20b84250d89 0x1c924e4c4831391 0x1bd2729c681061a)) (q (w 0xd9c2464e558902 0x146438743678a2e 0x142c28489ac9caf 0x396e0688aca9cb3) (w 0x1c9272ec2e30de9 0x192c3ac4e5f9122 0x398e0bd815c9cc3 0x21a5ebcbd70919))) (q (q (w 0xaec0434e658012 0x11f41bc4e67858a 0x170a734c4ab094a 0x39ae436859d14c6) (w 0x2ec2736c15f1045 0x39be34787250426 0x167c7264e718eca 0x39ce00583929c9b)) (q (w 0x39d62d181450b89 0x38fa73bc3530725 0xa6a73cc36b0a1e 0xc6c3984e7b84a6) (w 0xc4a73fc6971cfb 0x1ec44d443138c8e 0x298c5eb49a994c6 0x7643174bd7945e))))) (q (q (q (q (w 0x3a0e25a84a49d03 0x2e42742c15102ed 0x3a1e0b58cbd145a 0x68a718c59d1c61) (w 0xbcc3864e8982ae 0x3a362a58a829d17 0x3132747c00901a5 0x96c6a34e91860e)) (q (w 0x1e0e3c188089d27 0xe2404c0511ac1 0x5446fb4aaf955e 0x29e11080a69ac3) (w 0x253a4cfc26d133d 0x16dc70e494f8686 0x30ee2d98c3a9bef 0x30d2583c5a5160d))) (q (q (w 0x167c7104c358872 0x219e1a888669c3b 0x2523d7c2550f5d 0x9e46bc4e218e3e) (w 0x20e638f88389af3 0x53256cc59d15b1 0xdc35b414d834a 0x3b401546b58d6a)) (q (w 0x32863208ca08d6f 0x3882610c6071841 0x1c7c6bc4e9584f2 0x20e60d288389af3) (w 0x2a8a0a6c2790299 0x13343854aa384b6 0x24f434b893e9d2f 0xe274cc63d0c8e)))) (q (q (q (w 0x8ac35c4e9b8452 0x3a7e19280389d3b 0x1cbc1158ea18d5a 0x1abc3984ea38e66) (w 0x3a9e356872e9d4b 0x3a925d1c6af1745 0x1a8c74f4ea98662 0x10242a04eab8456)) (q (w 0x2b3427b84ef01de 0x109c1fd846a9d5b 0x3bc20285409d5f 0x3ac675784f709de) (w 0x13344948505128d 0x237c70088da899b 0x38062ce85c2928f 0x242a759c05101a5))) (q (q (w 0x942a04eb58c8e 0x13bc07780d29d6f 0x222c45a4eb989ee 0x3aee0b588b69117) (w 0x22dc483831311cd 0xffc1f24ebd9216 0x234412d88ce9d7f 0xf041a58aba9d83)) (q (w 0xb14161801b191a 0x17d423284b90b1e 0xf7c1f08392991b 0x307e2cf8c1e9d87) (w 0x135410b841f159d 0x288c3c487270e46 0x3b1e19180389d8b 0x27aa764c5e90bc1))))))) (q (q (q (q (q (q (w 0x2d5456f4ecb878a 0x1f5c446872a96ab 0x2c3e1b58b0e9d9b 0x3aae3978eab0e65) (w 0x161409e8bf30dc1 0x3b461ce88de9d9f 0x221a769c1370071 0x18dc6984887884e)) (q (w 0x34c637186dd087a 0x260276ac11f00b5 0xc947634ed784b6 0x13540838da89db3) (w 0x61c0b744db89b6 0x1ac401c4da9830a 0x3b7612d8d9c9db7 0xbaa76fc68311b9))) (q (q (w 0x154428d4ee18192 0x26b440889870a9a 0x2be407481f10e8a 0x18f456f868b0b8a) (w 0x2b8a28dc59f15e2 0x46475948118b3a 0x3b8e35987389d67 0x772772c2730019)) (q (w 0x76a773c00b07ba 0x18b431885b70446 0x18b411281da9dd3 0x149427a4eeb8c66) (w 0x3bbe59d8bb09ddb 0x14cc0154ef18e52 0x12b41bc452f8a5e 0x68a299c4a50952)))) (q (q (q (w 0x1d945334ef38452 0x108c08481ed01ca 0x37a40d48283050e 0x2ec42e982970536) (w 0x280c4ce87510f72 0x5ac2e388211056 0xe8a533c1850b3a 0x2fea21fc385087e)) (q (w 0x3bc7594bfb8246 0x3bde4ca862e9deb 0xef41dc84bf0035 0x143c56f4ef98bde) (w 0x31340858dbc9df7 0x3064212830704b6 0x36f64c786791aaa 0x164c2cb840508d1))) (q (q (w 0x157c2b080389dfb 0x3c060ff82909dff 0x167c7214f038e2a 0x14a4292802a9c87) (w 0x3c1e1c785e49e0b 0xaa784c5eb0d3e 0xb9c0e88f0b8192 0x11d44c54f0d85ca)) (q (w 0x46c6f8498b88e6 0x36626f8c2eb05ca 0x1e47414f0f83ea 0x3c4e0e682e49e23) (w 0x2b3e3928a57159d 0x18f468e8e131285 0x27c43098723127e 0x76449e859f037e))))) (q (q (q (q (w 0x1c7c23f847d001a 0x264470182909e2b 0x5ac39388d70602 0x1bcc2438e430a36) (w 0x22f4344847b02a2 0xe4c01a89150bda 0x19cc49f85e10bd6 0x24f4341893b0bce)) (q (w 0x11f4006815503b2 0x380e377866f08fe 0x250c78bc5390e2d 0x290c5318f151c06) (w 0x21ac511886d0ece 0x11f400681cd0df6 0x47401c4e0388fe 0x340e68f169e2b))) (q (q (w 0xe278cc47f08fa 0x1cc4397832f0ab6 0x2f1430989390cde 0x251478c89430c7a) (w 0x76449e859f1c06 0x11ec49b81bf03a6 0x290c23f847d001a 0x380e37d886d0ece)) (q (w 0x3c6670186f31b25 0x24ec086854f1ce1 0x19bc34a87250e46 0x1944285862f0eb2) (w 0x1c3c49e86370ca6 0x1652738caf10e1a 0x11ec4f983e308ba 0x3c6e23f847d001a)))) (q (q (q (w 0x1d9430b81e70eb1 0x2b7c34585090996 0x3c6c49e859f0c7a 0x19bc2a18d1d0aa2) (w 0x295c393802701ae 0xc0406a8e150e4a 0x37c417582e50236 0x1bbc56489431ce2)) (q (w 0x1d9c521847f0de6 0x288c43989cd10da 0x24dc70186fb10d6 0x385678c894508f6) (w 0x24f43178d5d0cd9 0x9433786731a3a 0x3543928727004e 0xbac172811b0602))) (q (q (w 0x251423f86f30dde 0x3c6470a893f08f6 0x1bec4358a231c06 0x380e1e389ae9a3b) (w 0x260270ac6b30e61 0x5cc1484e718b4a 0x5cc78b4f198de6 0x3c5e23f847d001a)) (q (w 0x319431b8b091279 0x9540af846f0e26 0x34744818f1711ae 0x14e40ff87149613) (w 0x17cc1c94b099612 0x3c6e15588ec9e2f 0x21ac511899d1b7a 0x50c37d88391af2)))))) (q (q (q (q (q (w 0x1c526dec8d7127e 0x22f20efc1df03f6 0x77c0ae819313b6 0x24f4738893b1c12) (w 0x1bbc6de894518ca 0x11f400686f308de 0x2c24564893f08fe 0x347448188d704aa)) (q (w 0x36f6632893c83bf 0x77c14884970e2d 0x3b1a0efc6f31612 0x1cbc39881230ab6) (w 0x7560ea80389613 0x191c74582a311ad 0x77c4a18d1d1206 0x1abc70a8b9c9e3b))) (q (q (w 0x1ccc21c855d0072 0x2ee449c4f1f9612 0x23b412d89811e3e 0x3474481846f1e3a) (w 0x77c4a1847b126e 0x11ec5dc89369e3b 0x24f25dcc1df1286 0x1ac4356893b1ce2)) (q (w 0x96c5dc89391612 0xc8419288ed0072 0x240c2378f1d0646 0x365401c4bb99a3a) (w 0x2c2435286a31ce3 0x3a6674c87309e3b 0x135431686091279 0x1f1c3eb85430862)))) (q (q (q (w 0x1bec351886d0e5e 0xc94476803904b6 0x18dc74c83230642 0x3c7449c84ff178a) (w 0x11bc3778bb9127e 0x11ec49b8d1d1206 0x182655381df1286 0x386a5dcc39d1275)) (q (w 0x15443b289871cb2 0x290c699872714ae 0x21ac5118d5510da 0x35b43b28e1a9cb3) (w 0x122a6b6c30b1a66 0x355472c8d6d0cfe 0x21b44358a431446 0x11ec49b86fb0917))) (q (q (w 0x77c4a18d1d1206 0x235a6b6c609128a 0xaac15188bd029a 0x1bdc392898f11da) (w 0x5340514e1b928a 0x235c179825516c2 0x251415582a3117a 0x240c37b886d1486)) (q (w 0x250c23d89371a3a 0x28e37c860903be 0x1f5c2e6859f159d 0xc1c085829717c2) (w 0x386c05188ed04b6 0x251468e890308de 0x288c4368d6d0c12 0x28e37c886b133a))))) (q (q (q (q (w 0x5362f08c810bc5 0x2bea0efc6391279 0x217a304c6830e96 0x28b65b7874b945a) (w 0x29a640c4830019 0x1bbc31a8d1d901a 0x39661ec802a9adb 0x2b2c74cc4ef0192)) (q (w 0x3a642784f1f88f6 0x11c427d8adc9d33 0x3c86351803895bb 0x36ca791c3250e61) (w 0x195c0ee4db38d16 0xb9c10c8273049e 0x7f401580ef1bfe 0x148406a4f25881a))) (q (q (w 0xb945db811104ea 0xb1401581fb05d2 0x1034792833d01e6 0x3c9e134800c9e4b) (w 0x10a41c94f2984d6 0x28460088a109e57 0x1cd2796c3e11dd5 0x1e4c3ae4f2f8d3a)) (q (w 0x1aac35480389e63 0x3cd618e80389e67 0x279621c812313c9 0xcf279bc21d0dc1) (w 0x3cee1258f39987e 0x3c1a79ec7e50eb9 0x21dc0434f078d62 0x59439d4f3f894e)))) (q (q (q (w 0x3d0e1798bd49e83 0x68a7a2c6a50e61 0x2dc05d4f47844e 0x2ee2388936816f) (w 0x11ec65a8b9909e9 0x3d2e33187149e93 0x33c19e82ad0281 0x14b429087d5062a)) (q (w 0x3d3e32388229e9b 0x3d460c186870ba1 0x3d4e3098767105d 0x3d561818305130d) (w 0xbb2728c4811ca1 0x26645d84f5784ea 0x18e42cf89269333 0xac1ec8c36924f))) (q (q (w 0x3d6628e8e0e986f 0x10ea7adc3f10efd 0xdf41bd84030752 0x31ba7aec4ef08f6) (w 0x27f44784f5f90da 0x23a447b88f511e6 0x24f428789849ec3 0x261649c8925127e)) (q (w 0x3d8e49f8aef1279 0x308a7b2cf5f14c6 0x356c4b64f678e4e 0x391a7b4c97312f6) (w 0x25a44b88f6b8b3e 0x270c4398c6e9edb 0x3d927b7c5c318df 0x306c2e44f719bee)))))))) (q (q (q (q (q (q (q (w 0x3dd6726896c9ee7 0x2b347b84f7792ee 0x352c4bc4f7186ba 0x288c43986f912d6) (w 0x3dcc7bcc8211386 0x57c7b68f771eda 0x18142d9819302ba 0x2a042e14f6d8bfa)) (q (w 0x167c7bbc7271ee7 0x1bd27bdc97512d2 0x33843634f7d8b66 0x224452d88590df2) (w 0x3de46118727111e 0x1722670c201045e 0xc04670815f1ef2 0x306c7bd8c1b0a86))) (q (q (w 0xac7b483010a86 0x13bc2a18f6d06ee 0x9cc180835d1bee 0x324170847b0636) (w 0x33867b88cb50e36 0x3d8a7b6c2470401 0x5c47b64f799ef2 0xac1398f7d0bfe)) (q (w 0xb8467083d10192 0x33867b8847b196a 0x3db66fb86b50875 0x250a7b8c50f1541) (w 0x3ddc4a24985930a 0x2e742a18c1b0602 0x3ddc38a89429eef 0x37dc1d485ef1eda)))) (q (q (q (w 0xdf4566837b0806 0x338418d800b06ba 0x3dde19a820099c3 0x23ec471825314cd) (w 0x3dda533c9651196 0xf447bbc02b1642 0x32d406482e109de 0x3dee1398ce108f6)) (q (w 0x259c6118a0b13f9 0x3dfe4ae892312de 0x24fc7bf8f731abd 0x3dce4a18b9d1836) (w 0x37dc7b983771eed 0x3dec2a184310aaa 0x324170831b06ba 0x11ec7be8cb50e36))) (q (q (w 0x222670c27319c2 0x23927b9c2910572 0x25e44668c2b1afa 0x1be4610896a9eef) (w 0x1c9c447882514b6 0x3dee5ce8a671eee 0xc547bd8b211ee5 0xb2400383010e36)) (q (w 0x391c4bc4f8184e6 0x150c2af8f809f07 0x3d727c0cdf709de 0x25ea7c2c55f0d46) (w 0x174449d4f779eee 0x5f47bb8e5f139a 0x1c1808f7302ba 0x3e0a72fcb9d04e6))))) (q (q (q (q (w 0x19bc72f815f14fe 0x1c6c2798f5d05c2 0x1bbc6fb8b9d0602 0xdec2f585f91f02) (w 0x3e141ae837d004e 0x29fe0058ce1159a 0x1c6c7b983151ef5 0x9cc16480070602)) (q (w 0x5441754e5f8a86 0x3e1453f84e91cbe 0x37dc2f585f91f02 0xdf4566837b004e) (w 0x3384139800b06ba 0x24d47b8895c94ff 0xdea72fc97912f6 0x33840058a7f0bea))) (q (q (w 0x284e5098f5e94ff 0x25ec37c89d71845 0x2a0461049d792f2 0x25ac4b189771bb6) (w 0x92c59082009ebb 0x35f2590c02b04e6 0xf445904f718c7a 0x324170847b09de)) (q (w 0x2c866708a7f196a 0x25da7bdc3350dc1 0x3e0637c896b183e 0x296c38d835d1bee) (w 0xc04393888f104a 0xd7418d89d70a86 0x1c6c59084311bee 0x3e0e5528f5c9643)))) (q (q (q (w 0x308446e816b1189 0x20947c3cb9d0b8e 0x3e2444787269f13 0xc5415d8a67128a) (w 0x1c6c16483011f17 0x17a42a18df70bee 0xff47c2847b09de 0xd7459085f506f2)) (q (w 0x29fe53f8ce10016 0x397a590cf8313ad 0x11bc61b8ab71f06 0x150c2aa84390dde) (w 0x17ac7c284f309ea 0xdec566830106ba 0x33861be8029004e 0x26127c1c55f09e5))) (q (q (w 0x10e42378ee90e26 0x338427984f50aaa 0x9c069802906ba 0x2b34003800b06fa) (w 0xccc1578a7f006a 0x2b3401380d31f06 0xd4005800706fa 0x235a670ca7f006e)) (q (w 0x2d4e49c894116a6 0x1bd27c2c5a50ba1 0x3a1a7c6c5e702ae 0x2bbc4b64e8785e6) (w 0x3e465318f869f1f 0x25ca7c9cc1b0b85 0x3e4e7c98f8f9f1e 0x3d7e7af8f9594c6)))))) (q (q (q (q (q (w 0x32d27cbc3b10949 0x1c1bc802701a6 0xd453f8ce10016 0x3e6e04a890e9f33) (w 0x242a7cec0ed01a5 0x24444838f9f873a 0x3e8e7cd8fa1812a 0x243c45b8f711211)) (q (w 0x3e742524f719d2a 0xd423d8007196a 0x29fc6708f990762 0x13d4379815c94ff) (w 0xe453680d30446 0x46c2794ce1800e 0x33866708f998246 0x25e27d2c00b06f5))) (q (q (w 0x21cc3938fa78df6 0x3ea641089c31446 0x391c7aecf5d12f1 0x3eb65ce815f1f57) (w 0x57c1808b9d1f55 0xaec0bd4fab8e26 0x3b1c61d8fab0bf6 0xa401c822b0c5a)) (q (w 0x2b347cc802719c2 0xea4005835d06fa 0x2382670ca7f1f4a 0x88c3174fa59072) (w 0x19e449d4fab8456 0x13ba7d7c725127e 0xdf456680271a2a 0x2c0038ce10dde)))) (q (q (q (w 0x208450184d899c3 0x25d447e8c23030a 0x23344bd896712de 0x3ece18b80389f63) (w 0x25ca7dac4f3019e 0x3ede60d896d0c72 0x3e4e44788251f25 0x2e747d88fb98e4e)) (q (w 0x3ed40918fb29f77 0x33866708a7f159a 0xcb47dac32f0071 0x3efe0e9815c9f7b) (w 0x9c7e0cf9706f1 0x1c7a480d31f3a 0xcc670847b0016 0x3f0c2db8faa9f87))) (q (q (w 0x3f1609e802a9f87 0x3f1e4b78e0512e9 0x2b2a7e4c31d1f61 0xe27e5c1230236) (w 0x29fc6708fcb1f86 0x3f360b982009f87 0x29fc6708fcb1f65 0xd2c1bd4a7f9f86)) (q (w 0x100c1bf4ce18752 0x244314fb3875e 0x25ea431c37b06fe 0xe744b84fc39846) (w 0x30ac718895c9f9f 0x24d4491897b12ce 0x306e60d870c9857 0x26ee4b689bb12e5))))) (q (q (q (q (w 0x2ee64a18bb9127d 0x3ee65ce8fb91855 0x21b27e8c3370b31 0x3e727cac6f91f2a) (w 0x3f442b44fd3809a 0xec401b8fb31fab 0x3eea431c03310c6 0x3f5e2f78fbb8bf6)) (q (w 0x13d4277832310c5 0x218e5668a7f1372 0x25ac4bb8efb12b1 0x296c52186f91262) (w 0x275c393888f111a 0x39e27ecc5430aaa 0x25ec4ba895d0b3e 0x39e649a896f1246))) (q (q (w 0xe42af89b909dd 0x13d27eecacd1fb7 0xabc7ec4fdf9372 0xccc01c89b909de) (w 0x3e64180835d1fba 0x3e647ed4fdd959a 0x1c4c7ee4fdb959a 0x3e02431ca7f10c6)) (q (w 0x3f0c393888f14b6 0xc5c4314f819f52 0x3f760c284d89f53 0x3f864e489b709dd) (w 0x3f6401c4fe3959a 0x3e64180835d1fc2 0x3e2a7f0cfdb159a 0xdec24084ef0a86)))) (q (q (q (w 0xd742fa85f70bd2 0x3f6c1648acd0602 0x29fc4318fa91fc2 0x3f96068800c9f17) (w 0x3f5c1bd4fe789ea 0x36d27ebc54306ba 0x3eec7dc4fe98be2 0xd442aa84391fd2)) (q (w 0x150c18a8fd70072 0x3f6c7f08f8b1fc6 0x338453f830106ba 0x3ea44318acd1f32) (w 0x3e2e6408fe690c7 0x218a7d4c1790401 0xd347e048638e36 0x3f4c23d84ef07fa))) (q (q (w 0x218c7ddcf490236 0xebc20184669f83 0x2434702890a9faf 0x157c7634fdb9212) (w 0x3d2408d8fc11fc3 0x1a0c4b24fc190c6 0x18f46bf4fe392da 0x243c48688b711a2)) (q (w 0x2626bfc0951212 0xd2c1c9405180a2 0xdc5cc84ee9fcf 0x3d227f5c86308f6) (w 0x16043704fed9fa6 0x3fb67f684a48b03 0x3fb27f3c3a91fcd 0x34a42774fed895e))))))) (q (q (q (q (q (q (w 0x3e027f8c3b11fdf 0x2c827f9c5430bd2 0x3eec2a18ff3055e 0x3f04431830106ba) (w 0xdc2b48fea9643 0x218c7e58b210666 0x3f9c2f34fbb9f82 0xc041ae8f809fe7)) (q (w 0xccc7f585431feb 0x218c7e58fc11642 0x3b7e76f88da9fef 0xa1c14282f31d75) (w 0x20ac3dc8edf173e 0x3e24447872b1f0e 0x17415d89451286 0x3fcc7fb85f71cd2))) (q (q (w 0x150c1d784031c5e 0x8747f586e10b02 0xccc01b822b044e 0xc041ae8fbb1642) (w 0x2c867e088631f96 0x25dc4b88f4311c1 0x13ba734c90d12d6 0x2547ed4f4388f6)) (q (w 0x34a42f98fbb8546 0x3f6e23d84ef06ba 0x11ec7ed85ef1fdd 0x275c7c98fae9fb7) (w 0x3f6c1578f93973a 0x163a7edc30106ba 0x3fc47a18b99084e 0x23427a1c47b1fb6)))) (q (q (q (w 0xabc7c04fdb9d76 0x3d0c2a1830106ba 0x25ec7bf89749e87 0x3fbe01b85689eff) (w 0x3fc67e58f430666 0x3fce1ae85431f01 0xccc7f58ff11fda 0xc047e08b211e86)) (q (w 0x1c4c4318fcb08f6 0x3d0e1a6800c9643 0x1bd27e0c6830e55 0xb7c7f5c00d06a2) (w 0x11ec5908f4901a2 0x242a431ca7f10c6 0x2c1a590c9090c76 0x35e446b4b3b9676))) (q (q (w 0x34b445e4fed9206 0x20e44714d2d91da 0x20e6487897b1196 0x2322676cced11c9) (w 0x3e9648689791f4a 0x387e4838e1f116d 0x23ec4b28c8f1195 0x9ac5a64ff192da)) (q (w 0x38de2418e36969b 0x13ba7fbc0390862 0x3ba27fcc9c91e86 0x3ba27fdc22b1896) (w 0x10e471c8ee98052 0xe44dc84ef186a 0x3ff65668f991ff6 0x25e44bb8fcf12c5))))) (q (q (q (q (w 0x2b2c1918fd492f3 0xec41d784a51fa6 0xdc1158ffb1a4e 0x218c7fe8fcb08f6) (w 0x3f4c7cb4fcf94fe 0x11ec27784f11a52 0x349c77483789fab 0x3ba664d802a9a4f)) (q (w 0x9c0128e2f1dd5 0x3ffe69484f501a6 0x3ffc800c3730019 0x218c7fe8fcb08f6) (w 0x3e5c6934fff94fe 0xe465a84391fa6 0x11ec7ea8fff0012 0x29fc4318ffd1f96))) (q (q (w 0xf7c01c4d279f9e 0x30d401c4fcf89de 0x3f3e2418fce9ffb 0x13cc37782e10c65) (w 0x25fc0064fff89de 0xb8427a50038456 0x401631686310dde 0x401e2fa85ef0d79)) (q (w 0x4014804c4390071 0x3e6471b8fff2006 0x349c4318a7f159a 0x400e4e4800c9fff) (w 0x349c4318a7f1ca2 0x403618b8d26a017 0x400469489e52009 0x40347fb886314fe)))) (q (q (q (w 0x3ffc7e58d272016 0x3bc08d80d290c7 0x290c38589ba94ff 0x48c7f04d2794c6) (w 0x29fc24084f71fc3 0x2e7456b4fff8012 0xcde19b859695af 0x13da800cfb715ad)) (q (w 0x2453f90058902 0x218c805cacd1576 0x150c1808f80a01b 0x26ec4448964a01f) (w 0x3f245ce900112e6 0x403c2fa85fb0bde 0x22262a184f90602 0x17bc7e4d0011285))) (q (q (w 0x222401c8fd90bea 0xd747ff900d0246 0x2aec56684f90602 0x2226431840906fe) (w 0x15a401b82af0665 0x222638a88889fb3 0x3ffe4bb8e3f12e1 0xd408d8b9909ed)) (q (w 0x403653f84f6a003 0x326a808d0010071 0x3e346da50138d46 0x349e7db8d269b6b) (w 0x36d280acfff146e 0x166c5ce86b10be6 0x13e41909013202a 0x13dc02c80d29b6b)))))) (q (q (q (q (q (w 0x36d42f7872f0866 0xea41d783232022 0x14a4204835d06f2 0x40044318f050a4e) (w 0x40326dac88908f6 0x218c6da8009069a 0x2e726dac88908f6 0x36d2808c59b0bce)) (q (w 0x326c80a4db59fc2 0x89e113822b2022 0x17ec2f782bb1f45 0xd741bc82270bea) (w 0x36d4782852709f2 0xdc7eb84091a26 0x89e43188890a3a 0x40327f0cad71285))) (q (q (w 0x2e6411390118012 0x218c444847b006e 0x34a48088378844f 0x1024444901188f6) (w 0x4004199501390c6 0x17e46bf82a3202f 0x11ec293851d044e 0x22248098db510c6)) (q (w 0x17cc7dd9016a033 0xd7480990191f26 0x36d4293851d0602 0x89c431888908f6) (w 0x242456a890e844f 0x17ec2f782bb012a 0x13e41ae82272026 0x218c44485270a3a)))) (q (q (q (w 0x8ac79b42279b6a 0x22242938ff495ab 0x89c2a18db510c6 0x36d411381231fb2) (w 0x89e43188890a3a 0x2226204901106fd 0x326dac85b0071 0x159c0064f3780b6)) (q (w 0x16a7ecc8711f77 0x3404e86f109ce 0xe27facfab1ff6 0xc8c6da90118d5a) (w 0xebc2048d13064a 0x404e43182271112 0x46c006827100b5 0x334479a8271823e))) (q (q (w 0x343c1384f3590b6 0x1a6418f803884e3 0xcca79acf350d36 0x2544814ff59fea) (w 0x13dc3128fd9202f 0x3dec34d83330236 0x147423d85f91e6a 0xa7c02d4f359e0a)) (q (w 0x3437884e7053f 0x33446da8fab1ff6 0xe42db8c0a9b6b 0xaac2ff4c0b839e) (w 0x36d411580391802 0x17fa138c271055e 0x16bc7fa8db58582 0xccc1158fab19a2))))) (q (q (q (q (w 0x405a7eccf0508f6 0x334435e85f30ace 0x3ebc5438974a033 0x21ac511886d1486) (w 0x16747ff501b9286 0x406c37c901d92c6 0x406c2f99016a037 0x4064006805b04d6)) (q (w 0xd4019811f0236 0x11ec27c83011fb2 0x3f6628e85271e0a 0x8ac66882c51fe9) (w 0x3fd6782847b0666 0x3402d826b1f45 0x47c08d900719a2 0x17bc7fa80350066))) (q (q (w 0x3cd41388fd90bf6 0x149c78283732026 0x402c23d851d093e 0x344c1ae8889075e) (w 0x47e11388630812 0x2aec71c800b1ff9 0x157c01c42718812 0xa7a79ac1231113)) (q (w 0x3cd4199800d19ca 0x302c24f84e309be 0x3fec09182711e0a 0x89c431811f09c2) (w 0x9c4804897e84e3 0x47c09184e11ff6 0xa4208fc863044e 0x199c4fe422784d6)))) (q (q (q (w 0x247c4b189711cd2 0x9c64b5897712b2 0x22214fc0f50521 0x2372333c291054e) (w 0x33965b088df16d2 0x240449a8d7911a9 0x3394590870a9e6b 0x24ec71a893e9643)) (q (w 0x339648a8939127a 0x244271ac5230055 0xf848064fd9812a 0x9ac0064ff58012) (w 0x3fd27fdc6f50ace 0xa8c80b4ff58902 0x18b421c86bc9ffb 0x3fb44a2500b89c2))) (q (q (w 0x404e16e8200a01b 0x18bc31983df0d79 0x218a80ccfab03a2 0x99c148501b9576) (w 0x3e467c8886ca03f 0x216a810cb9d2029 0x47a42dc55f0d5a 0x16dc79b50238636)) (q (w 0x9cc0bc50258de2 0x3d747c886faa04f 0x7446058fa89f23 0x302e1648a671f22) (w 0x5cc7c8cfe505d5 0x302c133901f03f2 0xc5c18c83150496 0xc041ae83790bd6)))))))))) (q (q (q (q (q (w 0x3c1424f811f0812 0x218c80d85272046 0x400609190009817 0xe27bccf79127d) (w 0xd742ff8f791802 0xc6418b8c0b0602 0xde2605d023023e 0x2d8c4bd4f798bf2)) (q (w 0x6ec1004b6392ea 0x17cc1238f9303a2 0x47c180835d06f2 0x10246058f791e0a) (w 0x218c80d90230a4e 0x157c351843a9817 0x3e4e196832f0072 0x403c7d58bf512fd))) (q (q (w 0x3e4c1a8835d0246 0x302c1a6834b1f66 0x10ec01c4bf5823e 0x2b561008ad50da6) (w 0x2b52807ca97191d 0xb8401589a51f5a 0x3ab427b8523019e 0x1204180835d17ea)) (q (w 0xd341a58fb31f26 0xdfc2f5811f1816 0x2b5655b88630812 0x1bd25fac1d10c65) (w 0xc6c7f984f705be 0xd34240811f0602 0x2b54431852706a2 0x2b547828bf51816)))) (q (q (q (w 0xd441a6811f10c6 0xcb44444ad59816 0x25cc56f89689f27 0x298c44188550d8e) (w 0x3ffa7d6c5c31386 0x3d927ffc96b0b3e 0x2b5656a901b86ba 0xb8427b81232011)) (q (w 0x12043198fab12fe 0x2b547d5c351069a 0x80256ac11f1816 0xde210ec223043a) (w 0x99c8134c0b8bea 0x408e56b8a66a013 0x22347d78ad712f5 0x2e747db83011a4e))) (q (q (w 0x407c0b98b0aa04f 0xcac811502984ce 0x17bc7db9029204e 0x127c2938f050bf6) (w 0xd741be837908f6 0x302c08f82c909f2 0x408e431840915aa 0x32813c2df09ed)) (q (w 0x401c21c8a8d951a 0xe2803c6310456 0xbaa193c329064e 0x16dc803832989ce) (w 0x74418d90190de2 0xde423d8f050bde 0x2b54605811f06fa 0x401e81188630812))))) (q (w 0x2b5c693882f1fe1 0x2b5e7d88fb7173a 0x2b5a80cc5550875 0xc6c27c8b870e2a) (w 0x17d42fd85ef0902 0x218c204835d06fe 0x401c7d5835115aa 0xad7823e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(17,224855228514332),(24,222656339492894),(40,86871821713559),(42,15167840403),(44,128658296758419),(49,6896318876050662429621941791113246),(74,1144037462735388731),(79,122607761547410),(81,14295916665),(83,102266125508775),(91,27505866598602031528951835),(93,14630428755),(108,1008921229187940551),(125,563016477834649641),(128,210015244001311),(129,1270064574820999191),(133,14094708658021262049311),(135,126940679326662691903455254),(137,11812462743),(143,8707912661913830940858),(150,520009945263184042463282894520155323465752),(166,8560329705973391835302),(176,12765570287955625025562),(204,8781695141208057634985),(207,8781690634857772146851),(234,1058459173606678686),(239,15704399981),(241,1342104578082299938),(244,114859537981652103437107245),(258,1085496718316355754),(264,8855473099851636269140),(266,1333126515751460872),(270,1062954527165358244),(275,99516809379987),(280,1603340846676647972),(289,9408924972659376513193),(312,41875712499088505114676239262020960376),(320,15101239420),(335,995395035397914781),(346,16980467868),(359,132503903248544),(361,8892389116999288766630),(388,1720444883556851791),(393,37783101291020471216021545),(403,113262516986039),(404,8154447280510996988074),(411,1013431976446263487),(431,210472778962622732014591377426),(433,38388006895682099480059957),(435,12544348966810664149065),(453,68312389428000567846273219),(462,69827377897575),(470,614090803816416128959495078054),(501,71939757146614470708412578),(515,1067476271016558792),(523,1657386792527847503),(543,12101528036446701166600),(546,12987070831177568460873),(547,28714792440736857998065692),(554,71334925383002021839847620),(578,119860996235427),(581,13909417057456738754619),(614,1008926177526521949),(620,1612350796187099174),(621,7018411948854286449054533474811925),(638,12986944728738533318729),(641,1387141674135920659),(653,63145550652076956963610429326950514761),(663,123709890928812),(665,68010194880097506322563220),(666,139103322218668),(668,139103053717676),(681,3542202753600092225566),(689,139653010940122),(691,129206710608035),(696,1085497268139327661),(704,72846562344933715607232688),(724,1612349146650714147),(725,1878059874593038386),(733,15385147558010427162674),(772,572015983461122086),(775,90069069184355891866329122),(780,7343049350197241128486661276581930),(807,1711436585461260333),(818,138554573168874),(819,64079820763155724051382418),(858,1144046262788374758),(859,112161730027669),(870,72846599242925462586622112),(886,237501088940082),(910,1396146124410445846),(923,140203907596463),(925,213859441066002),(926,66527702040644),(927,28714607950778122765615122),(928,1765463285496799278),(929,218257487577106),(930,220457182003228),(931,224855362748446),(932,229256563884124),(933,1607853790407860265),(934,1661881595122647120),(935,3514709),(936,3547433),(937,229253677752355),(940,213310356422684),(941,7707630123940640769769795096002590),(942,217708402933788),(943,220457316237342),(944,222656205258780),(945,233103042428978),(946,213860246470686),(947,3416427),(948,217708537167902),(949,231453774987314),(950,235302065684530),(951,210015244394575),(952,38386272807148185243189276),(953,127008828309650),(954,3252501),(957,6287821823397080312320553704947730),(958,15504007314),(959,29017651170518961221894172),(960,3514649),(961,2793753),(962,3219739),(964,3383643),(966,25390246315180194898550802),(967,3416379),(968,25692736060538478311809058),(969,3252517),(972,3252519),(975,3481897),(976,8080529691030267969683),(977,3186987),(978,3219755),(983,4612095892726682656793),(984,3416373),(985,3449141),(987,119855156830301),(988,3547445),(989,2924855),(991,3449143),(993,3547447),(994,3383611),(995,3416411),(998,4575134837390646280220),(1000,1148547113099706558),(1002,12550856858),(1003,229254751731762),(1005,59152836550375828698353982977071194140),(1006,3252549),(1008,3187015),(1010,3252551),(1011,3318087),(1013,3449161),(1014,3481929),(1015,3514697),(1016,3187019),(1017,3219787),(1018,3318091),(1024,544982289659494420),(1025,3449173),(1026,2924885),(1027,3615976219646274117682),(1028,10403119255),(1029,1603340847884378153),(1030,1071985919098699949),(1032,1603340847884705865),(1033,544964695325745172),(1034,71032730817084561135534275),(1037,1032507282617525124442947469348),(1038,3514721),(1039,33249260510068338506219561),(1041,66527702040612),(1042,3449189),(1043,3136315827835799674905),(1046,208915598319661),(1048,72241988714110318246510746),(1049,4685936919366223913033),(1052,76776087785508279439130748),(1053,3088747),(1055,3481963),(1060,37480832969676653955743772),(1061,3187055),(1062,71939757254721205549359317),(1065,1085496718383702214),(1067,3136257270044453732370),(1068,3481969),(1069,9408897943914786971846),(1070,227055728476210),(1071,1387177408666705961),(1072,76171182144862937689981130),(1073,8707912662465063198911),(1074,563012079788138537),(1075,76171182144862936817508547),(1076,8781713157805590323373),(1079,3088737),(1080,124259109609619),(1083,972894631594852509),(1084,623989487689483388551901577412),(1086,68727597793340),(1087,15772442770),(1091,123159329726664),(1092,1148540515224240286),(1093,93094003535909577021677622),(1110,235236717609276733838900707365),(1143,121509659377820),(1171,508965587268436018),(1187,8855491124149307170868),(1191,1459212463790161989),(1212,9372081032906099441784),(1214,7969952822025031950489),(1215,1071986469458452675),(1216,66527030820914),(1217,3121509),(1218,76171182126842490926022724),(1219,215509513912350),(1220,2877989338365145890834),(1221,31132976175410885589000222),(1222,68312389428000567644946627),(1223,1720444884026351671),(1224,104466155479194),(1225,9408897944465281007823),(1226,139104127639708),(1227,33852911673072115048103966),(1228,66527836299302),(1229,195724143591522),(1230,3383607),(1231,140200283398314),(1232,2804202360970796040210),(1233,25692477869176789232009237),(1234,1062978719374139562),(1235,1013431976714764441),(1236,1878060422268362788),(1237,2804125800877313556508),(1238,216059135492124),(1239,2878034374362090684444),(1240,106665178718370),(1241,13020651699),(1242,139103053766828),(1243,120410684539026),(1244,14698569890),(1245,107603696185707707914534980),(1246,129208120131762),(1247,139104261857451),(1248,11437445230550093021225),(1249,3481957),(1250,3984938122718229372978),(1251,102816283877530),(1252,999920078253678739),(1253,1387190602403561508),(1254,3481959),(1255,2941239),(1256,3984960641266122113097),(1257,8264952076524132671509),(1258,544968543817842708),(1259,9372081032905695936580),(1260,140203907596495),(1261,4169446090902021226537),(1262,8744747603266966757530),(1263,130305752391836),(1264,1630363545428901930),(1265,1058452577610719378),(1266,16040845503),(1267,3383659),(1268,3121515),(1269,1630371791967707210),(1270,1085495069048692899),(1271,132507192058014),(1272,1630365194897940522),(1273,1071985917487964323),(1274,131404995608734),(1275,131404995747998),(1276,2711877),(1277,26374594578),(1278,111225787599529900138831945),(1279,195720318345252),(1280,1603335349118509092),(1281,3383655),(1282,31133455732197362363605012),(1283,1387177408666705956),(1284,136905372786904),(1285,3023205),(1286,179775386009630),(1287,71637488730665922738798746),(1288,4464440851153048338457),(1289,136346019069988),(1290,1342104577746755623),(1291,3088713),(1292,195719982514212),(1293,66527366250532),(1294,1711436584387829820),(1295,3088753),(1296,2924665),(1297,3383679),(1298,572023679438250039),(1299,207266465562686),(1300,69827109437502),(1301,572023680713678910),(1302,4612194984013112713257),(1303,3416405),(1304,68010268698602297355395227),(1305,27808430166953311500271641),(1306,3137657),(1307,3407993),(1308,1013431976647631002),(1309,8670969634171383210138),(1310,209465488818238),(1311,544968543952085028),(1312,1720444883154198590),(1313,3416445),(1314,3121529),(1315,68727597662268),(1316,140203907670206),(1317,8670969634171383308442),(1318,544997684701659216),(1319,1724940787072729136),(1320,1603350194404778020),(1321,1071984270166769859),(1322,208915598368813),(1323,210015244378174),(1324,3448953),(1325,3449209),(1326,136905372664009),(1327,4685968424769788723238),(1328,139104396091548),(1329,3416421),(1330,69827109437534),(1331,623991299749885082857206480954),(1332,1711436585461309493),(1333,128658297348243),(1334,113262516822174),(1335,140203236507855),(1336,8892375593004656287920),(1337,1612358493171146790),(1338,196819494158374),(1339,196819964190790),(1340,1612358493171146822),(1341,3121493),(1342,1715904446934171668),(1343,995400533492850834),(1344,3137893),(1345,1720444883556876367),(1346,1387138925356941332),(1347,208915598811228),(1348,230905831366748),(1349,102763159162152673310318617),(1350,67103463608383189422661794),(1351,8781713157803174486186),(1352,196271349284958),(1353,12987016787982039982112),(1354,2877975834164675854366),(1355,2941285),(1356,1603340847884443689),(1357,140203907703006),(1358,63478344985927296229721284363619360796),(1359,210564866211932),(1360,544986138151632964),(1361,945879890288464348213743673399),(1362,69827109306430),(1363,3121273),(1364,1085497268139327663),(1365,124830483250803464863735902),(1366,13135613054937746448420),(1367,71939646596776409353797790),(1368,17114579127),(1369,20771418766623103065175181218470658098),(1370,10330505466592283009044),(1371,16980517083),(1372,8892375605649106927791),(1373,121510263562434),(1374,136903761068104),(1375,1067481769648562348),(1376,17114579143),(1377,995398333932847261),(1378,8781695141208057569443),(1379,70730351788226115544768659),(1380,16980517077),(1381,999920078253891738),(1382,14228742341),(1383,945824577541351404649922805790),(1384,1891580569482674205),(1385,68727597793372),(1386,9150648038179800129727),(1387,8707912661914837622975),(1388,4612172463818167459913),(1389,11363577188362316300313),(1390,544988887333380116),(1391,208915598762076),(1392,11812470847),(1393,1603340847549161545),(1394,12544200348022960726041),(1395,130300517490780),(1396,8154438278808897732772),(1397,17114710199),(1398,1387141124380139545),(1399,195720653922372),(1400,208915598762044),(1401,195720251088973),(1402,13208332681418425950249),(1403,1711436585126076501),(1404,1603350193397932105),(1405,1612358492768493606),(1406,13577312605488510935113),(1407,1607853793696514108),(1408,1873557925038669862),(1409,196271215042620),(1410,563012082405703716),(1411,1612358492768493638),(1412,17114710241),(1413,8634112169872106864802),(1414,3984938119419493163028),(1415,4058770141606411051078),(1416,195720318378020),(1417,16980386011),(1418,12986944728737794744345),(1419,544989436686442532),(1420,17114579055),(1421,17113669727),(1422,8080624266071344644251),(1423,1720444884228071518),(1424,114856808354489731648561244),(1425,8892393620597372223599),(1426,1531277205727518793),(1427,209464213651524),(1428,1387141674136051732),(1429,1697910941091815477),(1430,8006832781778564096147),(1431,1612349146650828835),(1432,1071986469458731210),(1433,4464526443738177118233),(1434,1932094823381745732),(1435,29621818855846707108134953),(1436,3449191),(1437,1724948483452756038),(1438,1724912745834758182),(1439,12987016787982040137801),(1440,13208364209366475661353),(1441,11363577184513824161817),(1442,4464621025928227291209),(1443,195728975347780),(1444,4612194985665668710460),(1445,1612350796187099206),(1446,117110136406163),(1447,37783101313559912447180873),(1448,572023680713678942),(1449,9150593965840904396859),(1450,4686036005155968368732),(1451,4686036005156035477596),(1452,68010268694084402667577494),(1453,108208232837426736717086790),(1454,68727597834332),(1455,71939794188730202662068378),(1456,1711436584052023349),(1457,107603770026730496950288452),(1458,71335294326897291684176051),(1459,195726291075170),(1460,1711436585461702748),(1461,572023680311025758),(1462,1085497266528452719),(1463,1603343596931948585),(1464,121504424468593),(1465,7342376160618397548606),(1466,1121528264248836296),(1467,68312057278507104712540306),(1468,1477227412391010374),(1469,1062978719843696751),(1470,13134644792563941941321),(1471,140203505017054),(1472,837767947586076827),(1473,1657393389933281360),(1474,131957302050973),(1475,124258908332215),(1476,4612194985665668808784),(1477,208923115102300),(1478,1603343596327903268),(1479,1616826354777866278),(1480,1387141674538803236),(1481,140203907670238),(1482,140203706269883),(1483,3984978655114875707442),(1484,128656686538949),(1485,3984960623671788322857),(1486,15705358435),(1487,102266795630643),(1488,1531274456948449353),(1489,17114685615),(1490,17114734767),(1491,140203705983151),(1492,140203907309743),(1493,11585127268431583174682),(1494,107606351922296704683540516),(1495,167680758104094),(1496,196819964190758),(1497,8892402627797768020144),(1498,1080980467190964308),(1499,123156108107928),(1500,138554573111423),(1501,104466155479210),(1502,1058450378587521187),(1503,572023680512303195),(1504,1720444883825385566),(1505,855786745484386469),(1506,1711436585126076507),(1507,104466155364515),(1508,13577312606038266601520),(1509,1053958868621434964),(1510,1396146124410462255),(1511,767545795976875503422183637020),(1512,69288544848913867081129281626046873644),(1513,1396185707433091094),(1514,1711436585461702716),(1515,1878060424416108612),(1516,1387159816480661533),(1517,11363757328498918924313),(1518,1720444883153936415),(1519,1720444883153903647),(1520,1396176911071592495),(1521,14351972256198548873282),(1522,1711436584051974173),(1523,1711436584387518493),(1524,140202833830078),(1525,1067481766225600674),(1526,8781713157805590569165),(1527,1878069767647297565),(1528,1058450378587521197),(1529,132507057873052),(1530,8707921672961711890605),(1531,132507192090782),(1532,1603350193733214249),(1533,122608097312927),(1534,995399983804334237),(1535,1860056472676556894),(1536,1062978720179642575),(1537,126457663250629),(1538,1085497268139319472),(1539,1085495068512084144),(1540,16980517099),(1541,9187564044324349452482),(1542,65289853509024612403929224),(1543,65289853509026811628535944),(1544,122609707712663),(1545,129206912049330),(1546,1144037465621381295),(1547,9372026984762097533151),(1548,1720444882952609847),(1549,1711499815500619836),(1550,195720318378052),(1551,195721459228740),(1552,1603407919570575428),(1553,13135225823437870047300),(1554,1004404981955256466),(1555,109411956125732189210689610),(1556,115461271264294843655635003),(1557,628949710917721078856657993854),(1558,126458804101314),(1559,122607761555607),(1560,8892402627248079315142),(1561,8117553796212875288733),(1562,8670987650768714547362),(1563,72846562340430665466871964),(1564,72846562340430663319314588),(1565,1071983718196175011),(1566,8818561578617231671459),(1567,1008928922883293336),(1568,10920801280799883427865),(1569,1053942376752324662),(1570,136904701452441),(1571,279803768318201326599965736985),(1572,8560293671679284551816),(1573,8781713157803979694253),(1574,1396149973305188390),(1575,139653010899039),(1576,1148549310846885972),(1577,57491017589530227767376192838092308498),(1578,1884259),(1579,126458065084500),(1580,15385620501941931622450),(1581,1531274456545771597),(1582,1531277205324841037),(1583,12544168821175697711129),(1584,2039862),(1585,12544222869319833788441),(1586,16980467925),(1587,179774580604946),(1588,210563054059570),(1589,38387010757986372278476850),(1590,1878054926186668085),(1591,2924792),(1592,3449080),(1593,3137784),(1594,136904701575369),(1595,136904701550793),(1596,104575551794423932041486355),(1597,152287461081116),(1598,4686017992406726352987),(1599,1139527817135734856),(1600,120410684801186),(1601,228706942304350),(1602,1765480878152605755),(1603,102762273745468080341295129),(1604,181974275031068),(1605,8855491107651666583633),(1606,9187564039927511023817),(1607,13208440772759499759657),(1608,1387141124380270633),(1609,31132717844412317951049746),(1610,1878054926790713394),(1611,138554371817629),(1612,1032507282617525124442947469353),(1613,1085498367919390893),(1614,812187196989004174504354979865),(1615,59153221953302241545503543683191128092),(1616,195720250826797),(1617,218259165700130),(1618,6198790602642570936341),(1619,871582328814331690534245572632),(1620,213860716535842),(1621,1607814207385141268),(1622,14093884491596093153335),(1623,107605761522903003248869412),(1624,1769967986112372780),(1625,14093884491596361588791),(1626,990912328840634522),(1627,16980336853),(1628,128657827389637),(1629,16980467931),(1630,1603340845535633449),(1631,1040444774828761246),(1632,3136257265096450080786),(1633,1657386792662081613),(1634,216059739791394),(1635,12101424440460393652249),(1636,1387190602403561513),(1637,122608298623135),(1638,1387155418434150429),(1639,20106541040451789477260398259482116124),(1640,1071986469458256035),(1641,128651384201327),(1642,16980336797),(1643,11274723365),(1644,1917027),(1645,131957099847791),(1646,14094897809208430526543),(1647,544986138151395347),(1648,128107333345477),(1649,1333126515751460900),(1650,72544183289055319572848725),(1651,6896259451301740873991538648252436),(1652,8855491120847215517792),(1653,181974409265182),(1654,9372026982009962094644),(1655,8855473082259450224692),(1656,128654940856372),(1657,986394981894955163),(1658,17114579131),(1659,563000534916046889),(1660,1531274456545533971),(1661,59153221953302242246668974616507392028),(1662,14757800599428658323474),(1663,8117526774614708166811),(1664,9187528014427953094850),(1665,98966449619093),(1666,8781690634857772146863),(1667,990912328639266975),(1668,1058466322579734674),(1669,104575662488404121520398365),(1670,129206710583459),(1671,129206710624419),(1672,124259512279187),(1673,128106796474565),(1674,552187756521978178479307587730),(1675,1751943140833026114),(1676,58488567395540523664531307707026997273),(1677,37782510954696409239478325),(1678,71939757254709658328064167),(1679,116556621946973),(1680,1139531116745236628),(1681,139653412798563),(1682,549711876443420933127109247128),(1683,126039814934830801083924548),(1684,13624737989),(1685,8117540287063797620936),(1686,11438017255881013788734),(1687,91889283267631903116935176),(1688,596759038581902315398909116508),(1689,1711436585461309485),(1690,126951526295940548000292908),(1691,178675740147740),(1692,1711436584052023325),(1693,1711436584387567645),(1694,14316384837784073674811),(1695,1769969082939154453),(1696,12544168821175362166809),(1697,187473309876274),(1698,185272809914396),(1699,1878059875398467634),(1700,91889283267630803605291016),(1701,1720444884228071486),(1702,16980386005),(1703,16980344941),(1704,1603343596932210761),(1705,1720444884227596335),(1706,1720444884227678255),(1707,140203505017022),(1708,1607854893543809118),(1709,572019282264440900),(1710,16980467937),(1711,14094366441079263076446),(1712,102266259726501),(1713,1603410117788082217),(1714,107900798860221099312390203),(1715,1013430327178862740),(1716,26106159122),(1717,14056842373115293614154),(1718,8781708641010212880551),(1719,1080956277935153192),(1720,116556621914203),(1721,4888315752193550604924539898241032),(1722,1342130966160039973),(1723,4464494904794943995929),(1724,1080956278068961333),(1725,122608097247391),(1726,544994935116832809),(1727,628949711434247927317289926824),(1728,12986944727638283100185),(1729,58492846981491014014633025383424040985),(1730,15385025961370243866674),(1731,8781713157805590405295),(1732,14094708658021262049327),(1733,140202833830075),(1734,1720444884227989583),(1735,1531274456948449300),(1736,1080995314088116392),(1737,140200283357354),(1738,17114603679),(1739,14094319715),(1740,2804179850670448672796),(1741,1013431976714764479),(1742,66527634800690),(1743,12175256455500821782597),(1744,7748737179625973264982719867871314),(1745,990912328840544404),(1746,11437260579116744433689),(1747,11437553313092523515929),(1748,88255385108873683681992741),(1749,1711436585125912645),(1750,14021128846211247677481),(1751,104576178997238185388007450),(1752,115464812557224553673752648),(1753,1751970081485447198),(1754,1117024664621465753),(1755,115457101678586854822494238),(1756,1787975785941057554),(1757,9408897926320587399322),(1758,16980287594),(1759,13208364209366475989071),(1760,1148520721263485098),(1761,1531292598890307604),(1762,1711436583985127484),(1763,7140240110045289810226628444880928),(1764,1878054926387961875),(1765,1878054926186618899),(1766,1148548761561718974),(1767,8707921672963121340618),(1768,584378731273521082861757259978),(1769,8892393622247847977167),(1770,8892402629997261234383),(1771,111225344855135438992965641),(1772,195717969240100),(1773,1720444883825385534),(1774,1720444882751307807),(1775,1062978720179380399),(1776,136904701649097),(1777,136905372737737),(1778,169328347734036),(1779,881445952768691939758376714258),(1780,108209781791925588034134052),(1781,10847144907794861588519),(1782,9187293798107989688468),(1783,1148547113099509926),(1784,8154442768114672550034),(1785,1008927823371681944),(1786,104465417085077),(1787,1062978718233223331),(1788,572023679639838782),(1789,65592084932391524614971538),(1790,130305551278274),(1791,995399983804268701),(1792,195720318345284),(1793,264946674347497482404600463388),(1794,66528037658692),(1795,8892344074404938457248),(1796,17114652847),(1797,17114579103),(1798,58488567355925535639224927048329166878),(1799,8892344075504718618825),(1800,544989437089194034),(1801,16980517089),(1802,140203236245679),(1803,70125372288515545213763736),(1804,1878060973500547109),(1805,1720514703753330747),(1806,1630365194897940554),(1807,886441843551989962457528729658),(1808,1008905283852820539),(1809,1085498367919587497),(1810,70126184012814281074090120),(1811,8117540287063797440665),(1812,124258908332213),(1813,7010605021207184343207),(1814,130307363242181),(1815,124808261599429),(1816,4612172463818503004233),(1817,34156213174252132622835785),(1818,1013431426891743404),(1819,990912328102273171),(1820,124808798503109),(1821,1896075923175522374),(1822,1711436585126027349),(1823,563012082405703748),(1824,208915598639181),(1825,195721459228708),(1826,986391134678106259),(1827,66527030706212),(1828,8597038522895112151190),(1829,126459072594119),(1830,66528037658660),(1831,32644613074284487991795737),(1832,1058467972988494019),(1833,1720444884227645487),(1834,124259512377522),(1835,1711436583582269469),(1836,1058466322579816604),(1837,8191345281055881388179),(1838,1017928977057407131),(1839,628949711434202884719919120452),(1840,1747458785142210588),(1841,559603305986690145413538037923),(1842,878300893853974677),(1843,136899667861650),(1844,940910601334190783687191593080),(1845,207265190436932),(1846,90717830348898),(1847,1720571878760570927),(1848,140202833723566),(1849,113263121064099),(1850,195720317820963),(1851,113263322398919),(1852,628949711139100022139682095230),(1853,1396146124611698710),(1854,17114710203),(1855,140203907702971),(1856,8781713157805590405283),(1857,8117526774615043678356),(1858,94569476980901),(1859,4612172444574499119145),(1860,819753550150434983),(1861,1711436585125765173),(1862,1720444883556900943),(1863,878304192523108507),(1864,1396185707433091110),(1865,15385066499264246931511),(1866,1008898684031033397),(1867,14020507397294648033377),(1868,71032583247640519694049452),(1869,131405465313438),(1870,8855513644349823500479),(1871,140201558532270),(1872,1148549312391143598),(1873,17114685662),(1874,140203504681135),(1875,140203504943311),(1876,140203504623791),(1877,17114734814),(1878,76170591776986187913904325),(1879,131956429430987),(1880,623994323614149800849548394705),(1881,102265051635863),(1882,1080966173539803194),(1883,9298167940976408625325),(1884,67103463608383188885553298),(1885,837761893560393765),(1886,594280738954618916048625680437),(1887,1053963822665654466),(1888,837769598329061427),(1889,1058466322580046023),(1890,68623971425746554798507030023783464990),(1891,140201558532254),(1892,9187564047074940698790),(1893,1630414673927848043),(1894,38387453497865138430525490),(1895,72846562340430115979526305),(1896,8855247873140889280564),(1897,123708883976353),(1898,63475652987732343903125651),(1899,544989436485001271),(1900,17114448063),(1901,1148549312122568862),(1902,544994384287326263),(1903,8634112153374935605300),(1904,986391134678106269),(1905,1148544913472209071),(1906,106665178718354),(1907,7637866384454172639403),(1908,8892402629995650449564),(1909,71335294344902343740719266),(1910,8080633286467893411994),(1911,210563859537958),(1912,4685968447312394436646),(1913,1076460377775333538),(1914,121508518387863),(1915,9335124487216131555484),(1916,75264155603631956639121576),(1917,1711436585058967637),(1918,72543851211628798138712224),(1919,140202699612334),(1920,1067452629435916436),(1921,1139510223473844372),(1922,121510733455532),(1923,9408884439712907468966),(1924,1085494517682479270),(1925,986400481130938523),(1926,8670956115124821647538),(1927,4021732515179359797276),(1928,8117526774615043678355),(1929,855786745484386467),(1930,122609372348571),(1931,8597223183125627551913),(1932,950359038788657300),(1933,1384502),(1934,17114734817),(1935,71032583247640519895376044),(1936,1148550412171067550),(1937,17114710175),(1938,76473745636648623130763432),(1939,106664776065170),(1940,13020602547),(1941,114912388505794),(1942,584378731273516566066379456674),(1943,1148550411634589886),(1944,161083554103324),(1945,131407411994782),(1946,76775644937549720843518036),(1947,63475763668198435427893396),(1948,8265145752204199821464),(1949,72846045777533611774541976),(1950,179775251775516),(1951,65289853518029061671288978),(1952,1751936542487912466),(1953,111613651992722),(1954,140203907334319),(1955,860287595661549730),(1956,8634067138824910708890),(1957,16980517037),(1958,9335047917223756095664),(1959,563016481458896932),(1960,13208350698567593484329),(1961,13245257700263278166058),(1962,1765453939111059511),(1963,855786744947359891),(1964,8892344075504651509961),(1965,29017651170518961557438492),(1966,628949711434247930611394707518),(1967,9298276037814301507652),(1968,7464521016093318657190533075542070),(1969,195729177788484),(1970,136355549888580),(1971,945893793783976132502522200126),(1972,76776087785534663959494724),(1973,66527634685988),(1974,345766766418765212337898976843259012669603),(1975,136346690404420),(1976,5111746643765315348692578358542389),(1977,7822234736652945948818),(1978,9298212923640260730916),(1979,628949711434247903126825713762),(1980,8892380094404589273257),(1981,1085498367919390911),(1982,127007687327907),(1983,5152356033651507408396470558113860),(1984,76776087821563458964979774),(1985,9408830389920309264538),(1986,1612349146919657510),(1987,107603032057855374236033092),(1988,127248076626593098325008452),(1989,8117553791814291906722),(1990,8781690634858577576099),(1991,13135216819544397938756),(1992,8080547705428777451682),(1993,9408843900718117511326),(1994,9298240005711164358724),(1995,70428046519326764470673556),(1996,990912328102305951),(1997,76776087713450685401202812),(1998,837756402512601234),(1999,8855274894738653503546),(2000,628946083992661239888824565885),(2001,628949711139082007739427618984),(2002,76775940211555689762717816),(2003,206725233705086),(2004,71333264977858310329139362),(2005,71335294313374398174191803),(2006,5111761502065297146961323725717552),(2007,1720507014486941758),(2008,5152356033651507408373378666446916),(2009,128107333427397),(2010,1148531167496462510),(2011,138554573144173),(2012,345768760341898434065071254848346331316286),(2013,1058461374173585554),(2014,140201558532283),(2015,68311208692247067823997091),(2016,14093884488297558556734),(2017,13135225833340722462788),(2018,123708749742241),(2019,9372026982006338297924),(2020,9298240005718479175748),(2021,990912328840503455),(2022,8707678451092096893091),(2023,71032583247640517277892755),(2024,1013430876934635711),(2025,102265185853589),(2026,576947161807529617883995259038),(2027,1049461872507076805),(2028,9371954898027645567102),(2029,837768498012176421),(2030,13208377722364716572713),(2031,990912328102068378),(2032,9298212981913504415812),(2033,9298212981914779746415),(2034,986394983572717723),(2035,128106930692293),(2036,5050909321196418182810300444950690),(2037,945864235589845138),(2038,1080966177231274111),(2039,1144037465621127326),(2040,886441239089080152942978261116),(2041,76776087821563467623079998),(2042,71032583252144118314819770),(2043,67405731997299143102152851),(2044,67103500542408131735937186),(2045,1058470171340456117),(2046,1144037463138164904),(2047,76171477301774759427276868),(2048,8634062630276407222431),(2049,8191345281054606319778),(2050,999919527357079706),(2051,8707912661913830965439),(2052,102816351060133),(2053,42207857228854686786719680753169031342),(2054,1144046259231162536),(2055,13171547284612080656425),(2056,1148549312391004318),(2057,71333670855770826777927844),(2058,76171477301774757950881860),(2059,1144037463138140328),(2060,71939388288306286689861830),(2061,136355549888709),(2062,76171477301772560404021316),(2063,102816485245076),(2064,76171477301774766809251908),(2066,71032767670031512862113940),(2067,67103463608383189221335219)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438119,get4 s2438119 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438119 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3faa811d0092025 0x92c00580092026 0x3c1408f90070902 0x5e27f5c86315ae) (w 0x2c2fb8feb0576 0x409a7f5cad5200e 0x2e1c7f486f50872 0x3edc18b80391fc2)) (q (w 0xd7456b85271fd6 0x2c56a886309f2 0x40041a8834b069a 0x47c8038fab0902) (w 0x25843418968823f 0x19e4339895e90c7 0x1be44b5486390c6 0x2b5e01a8b9895ab))) (q (q (w 0x2aea7d5c4ef1faa 0x9143704fe18a3a 0x401e2938aba9fd7 0x3bfa809c16b11c5) (w 0x47c813c7331e8a 0x23e41838f5ca053 0x10242774f5d921a 0x3072815cd2906f2)) (q (w 0x2422621c8f51886 0x2f844d7502d983e 0x42c0f48a5705ee 0x96c1838bab131e) (w 0x40be621902d03d3 0x25b447d8683131d 0x34b2818c90f12ca 0x387c7f88c43060e)))) (q (q (q (w 0x21ac53189cd133a 0x387e37c886d10e6 0x3fc61d883af0b1d 0x1e3c511899d205d) (w 0x1be4436886b1486 0x40bc60f896aa05f 0x24340f488f8a05f 0x1f1443988830df2)) (q (w 0x20844e18a23133a 0x1f164eb8943205e 0x2b7a817c2a31afd 0x25bc4bd8fc31306) (w 0x387e70f8f5c9f87 0x40bc7d584f91f86 0x3fc2819c35d1d5a 0x17ac2fc90331fc2))) (q (q (w 0x40b2819d0292056 0x23ea816cc43060e 0x40b481ac90f060e 0x1be44368f8114c6) (w 0x23e41838f80a06f 0x3e064eb9037121a 0x3f8c81ccc211279 0x21ac5318a230e46)) (q (w 0x40ee4a086f910da 0x288c818902d0e4d 0x1be4436886b14c6 0x35fa7aec9d71eba) (w 0x180c15085d710e2 0x17b481d45d79f02 0x309475980570bae 0xdec4eb80271dda))))) (q (q (q (q (w 0x150c1ae8d2906f2 0x1c8c1518ede8baf 0x3dc437d886b1446 0xa8c04a4f71973a) (w 0x3d727b8cf71121a 0x175c2f585f9205e 0x150c814811f06ba 0x68415045d7a066)) (q (w 0x3acc5c080390343 0xaac301502d89ea 0x15545cc8559205a 0x30645408c1ca05b) (w 0x25ac4bb88f90c7a 0x150c7c04a81921a 0xd741bc8027205a 0x40cc2eb8fe1023e))) (q (q (w 0xa8c7bb502da052 0x91401c4f77973a 0x1b843378a64a063 0x3ddc2a18039048a) (w 0x2a4281dc5590aaa 0x25dc4b18c210d06 0x3ddc2a1903b12d6 0x40dc4a24a9186ba)) (q (w 0x258c8078c209eef 0x25ac464897711f2 0x17e454889451eee 0x175c81683af0bd6) (w 0x40a41ae90330a86 0x13bc7d58acc8baf 0x175c564837a91f3 0x3dde08e8fd29523)))) (q (q (q (w 0x3d52690cf491a42 0x15c37a500f8846 0x9c61285eb14d6 0x34841be8acd09ea) (w 0x401c47c8a910762 0xc1c47545d78bae 0x35fc1518e1e91f3 0x34c088859113ae)) (q (w 0x150c7b84a9189e6 0x2db68188b6c9a43 0xab40cd80990541 0x15642aa800d0072) (w 0x150c7ae89d71a42 0x304204cc0271522 0x66e37982a1054e 0x17ac2fc8ab70131))) (q (q (w 0xdec7d98acd0762 0x11ec2418abb06fa 0xd7481485d70de6 0x2e7c7604099823e) (w 0x175e7e98290854f 0x134548ccd10019 0x1cc25cfc4f10d6e 0x304604c8697023e)) (q (w 0x34a430186951661 0x13bc7bb84f49a43 0x3b0603e800c9c3f 0x6144cc4f5d8056) (w 0xa840aa800c9ee3 0xaa814c119019a 0x30c0668a919522 0x16dc7f581daa05b)))))) (q (q (q (q (q (w 0x2b34014862d0c62 0x754317503386fa 0x326c7e2503b8b6e 0x387c1ef85691c0e) (w 0x40cc1bb8fd5094a 0x34841d783b11822 0x3f1604c8bf70132 0x76a819c2f305b1)) (q (w 0x160481ec6311fde 0x3094252800717ee 0xdec81584f51c3e 0x934013802907fa) (w 0x2647e28f790bf2 0x286c4834fc59822 0x286e04a890d1fb6 0x286c042807f1521))) (q (q (w 0x40b456584a50ab2 0x3de45668c1106ba 0x34a42f583b107b2 0x2a4604c8fc51a0e) (w 0x1fc0158fcd0019 0x4dc7034fcd810a 0x286c7e684a4a07f 0x2a443698629207e)) (q (w 0x34a47bc83b10bd6 0x3f1468383d9159a 0x2a46608809906ba 0x47c19e82b91be5) (w 0x2aec782824b1fc2 0x4448128ffa9be7 0x286c6f9833d0226 0xde47bc824b0bd6)))) (q (q (q (w 0x2aec24f8f051fc2 0xd746088a910812 0x386a548c099023e 0x250437c886b1446) (w 0x3dc44734c118cde 0x304448688b7120e 0x286e50d866f0546 0x75450d85591fe1)) (q (w 0x18cc77586970d32 0xa42f585f90c5a 0x2aec1be837b159a 0xd7454886ef08f6) (w 0x15847e940998132 0x286e7d58f49094a 0x1292548c4331731 0x30467d58f491eee))) (q (q (w 0x23626f9cb9d1edd 0x26480d4e1b9d16 0x1acc0cb85e69edf 0xa8415880509eef) (w 0x3a2c46e4051832a 0x260c74542b19212 0x3eae02880389ef3 0x13cc2c8811101a5)) (q (w 0x3f365ce8f5e9f8b 0x18cc68381d51dd5 0x2aec1be8acd0052 0x17227f8c5af1802) (w 0x3f6c75a90419442 0x20e641c80951f4a 0x17fc41c85af1ff5 0x47c1ae85ff1aae))))) (q (q (q (q (w 0x3c527d2cf6f0132 0x40ac3168eed0d56 0x16bc7f88d2906f2 0x236a78ac5f31802) (w 0x3fc6483896114d2 0x3fee4858b6111bd 0x5d4148504396ba 0x21b45219042a08b)) (q (w 0x47c39950478df2 0x2e7c01986bca093 0x13bc1ef84a51faa 0x412e0b8815c973f) (w 0x25e4826d0471285 0x413c7949044a09f 0x2e7c27c849f1e0a 0x17f475683770762))) (q (q (w 0x3dbc7d28f152092 0x143c80e4b9f8132 0x24c64bb89591262 0x170c75a870905b1) (w 0x21b43c78a63208e 0xa9c4a1901d8df2 0x6fc7d58931056e 0x1abc77586310b36)) (q (w 0x30945c08039000e 0x9c01484f5016a 0xd7455d837d159a 0x40ec0064fab8ac2) (w 0x1f401c86af208b 0x8b40da8200a093 0xe4357823b0396 0x1294824802b023e)))) (q (q (q (w 0x158408f8fab06ee 0xea41d7885b173e 0x3e9478a85fd0762 0x312a0dac0991ede) (w 0x138401c90498d5e 0x3eac2b081b51e0a 0x2e7c1d483af10b6 0x3e9478a85fd023e)) (q (w 0x23820dac0991ede 0x1abc01c4fab9d16 0x18c401b81daa09f 0x1c60b903ca0a3) (w 0xa427a8d07184a 0x2aec1be8acd004e 0x2d8e6918b62a07b 0x21ac5318a230e46))) (q (q (w 0x30644794d2390da 0x30644855053920e 0x2d8c829867911ee 0x21ac6918a631446) (w 0x13e4823505590da 0x25e44a184a50522 0x411c24f8e1ea08f 0x18b431886f11ac2)) (q (w 0x305c2b4803707be 0xec45cf81b5207a 0x3dbc7d28f150bfa 0x415437c50478132) (w 0x29c0ac82a120af 0xd742db8cd10c5e 0x18ba0acc9790a86 0xac0ed807d204a))))))) (q (q (q (q (q (q (w 0x7dc19e50258066 0x415282dc62f20b3 0x416c37886f91c92 0x1af40ac800d204a) (w 0xcc0908117023a 0x40f41bb9047006a 0x2e7c2a181b512f2 0xd747d28f150bfa)) (q (w 0x4867b78099023e 0x2b342c881111fa9 0x13bc27883b1075e 0x5667f085572056) (w 0x3f842778fd51599 0x8842f341b58242 0xe42d786ab0c5e 0x4840da85551fce))) (q (q (w 0x8943194b9f9ede 0x72c7ae4e498c5a 0x39241ec903b0c5e 0x19bc69186fa9e2b) (w 0xe44bc84a51e2a 0x3f841ae8e49159a 0x14482b4d238072 0x150c1ae8acd09ea)) (q (w 0x8b40ca905680a3 0x1894315802b0476 0xddc2528e1f00fa 0x1bc42db800d00a2) (w 0x25e401c83b11a46 0x15545cf85fd0bfe 0x47c1ae81b50a86 0x3dbc09081591fc2)))) (q (q (q (w 0xebc51840518132 0x156481584f10762 0x1460908fe100a2 0x34c0ea843909e5) (w 0x3a40f88d448243 0x1724386856f1b62 0x40d43238b5d0d8a 0x288c3918725127e)) (q (w 0x21ac5318a4310b2 0x250437c886d10e6 0x40a427941599cbe 0x17cc41c81590336) (w 0x11ec379846f0d4e 0x254a0acc66f0736 0x31442ce81958a1e 0x21b45219043203a))) (q (q (w 0x3504457419b8df2 0xa9c0cd893311c6 0x21b451780b3056e 0xadc045419b8df2) (w 0x44408c90290336 0x24c42b084f3016a 0x11bc0ac85ff0d7a 0x6fc241847b0de6)) (q (w 0x15647e2408b806a 0x3bac0aa81210116 0xed431686331c92 0x9c01483e70762) (w 0xdf41bd8fb3159a 0x1bbc23d84831576 0x47c1ae8f6f00a2 0x401c38940518132))))) (q (q (q (q (w 0x32028c0510117 0x2a8204cc0391876 0x5ba08cc80101ce 0x2a446e641219e62) (w 0xb045db41599732 0x347c49c419b867a 0xed64818b61036b 0x71a312c0c30055)) (q (w 0x71e16c82d7041e 0x13c427a855f1731 0xf7c2aa84ee85af 0x24c65ec877e9073) (w 0x802518c3df1b9d 0x2e7e0e5823d847a 0x233a628c3df1ba1 0x1b442ca4d1f9832))) (q (q (w 0x1564565902d0222 0x350658f890a9a47 0x243c482850f1201 0x242c6bc88de9a8b) (w 0x30a46a089089b63 0x350674588da9853 0x24ea50bca17198d 0x373e49e8dcd8d06)) (q (w 0x37464358a230e46 0x1bcc27a8d071701 0xa4415f80889cbf 0x6560ca89649dd7) (w 0x3c564b9850f12ad 0x24aa798c1b51285 0xb140a04f6f832a 0x1cc42b08d91067a)))) (q (q (q (w 0xa42fa85fb0e66 0x2fa41be837b004e 0x5620a0c11f00a2 0x11ec2528e1f209e) (w 0xe4752805882b3 0x3bb42b0855f184a 0x34a41bc902b004e 0x5643984ea588f6)) (q (w 0x566399855f0ac2 0x2204412904f1f0d 0x33dc46f4eed950e 0x3a1a67bceed118e) (w 0x3af44684e878c8e 0x13e44a18cf71d7b 0x1cc42b0855f02b2 0x17ec15d82af0e66))) (q (q (w 0x5048138ea50762 0x50608f805106ba 0x397c37a85d50e61 0xdec013840908f6) (w 0x5042f78d2906f2 0x506028811f0116 0x3d245cc80351fa5 0x233a0acc47b1c3e)) (q (w 0x263a2eac8b31682 0x19e41838b3d967a 0x236c45988cf030a 0x2cf267bcd7911be) (w 0x23ec81a81850cf2 0x243c4b289731196 0xaec0284b3d854e 0x2cf467b8ebc9cbf)))))) (q (q (q (q (q (w 0xabc4a28b3d854e 0x17bc2fd85f50282 0x33de72f805106f6 0x11ec7f08fbb02b1) (w 0x33dc2578d6700fe 0x3a1c4724ea580a2 0x24444bd8975119a 0x17ec75282af167a)) (q (w 0x2cf6028814106ba 0x2cf4743cd291c3d 0x12bc6b38fe108f6 0x3a1a59ec05119ee) (w 0x3f8423d8b3d0bea 0x14467b84af1ace 0x3a964128c1c967b 0x359c59e85ef1d0d))) (q (q (w 0x33dc23d8fe1095e 0x397c7d14b3d80a2 0x2cf40a080510bf6 0x11ec70f84a49cbf) (w 0x76e0ed86309d0f 0x15a4003905100b1 0x13d46838c17184a 0x3dfa776c47b09de)) (q (w 0x10247764fa59772 0x34a41bc80270052 0x2cf467b81411cbe 0x305601b8c149cbf) (w 0x16401b869903b5 0x341c6128569000e 0xa420484ef09ea 0x17d46058d29004e)))) (q (q (q (w 0x33dc23d81411cbe 0x3a1a0edcb3d00a2 0xde42048b3d8e06 0x33dc0ed85ef1a52) (w 0x1af2028c08b00a2 0x32045c62d1c92 0x99c7b941db9bee 0x302e7df80388d7b)) (q (w 0xb9267bce6f135d 0x397e133817702a2 0xd740068df71f99 0x14438d8acd1c6e) (w 0x9c72f86bc9ddb 0x1af671b837d0052 0x1af2581cb031841 0x47c5668eed0bf2))) (q (q (w 0xe235ec05106f6 0x33647af4e5f9bbe 0x17ac776c00d1bee 0x38dc38d835d0d7a) (w 0x1af61bd8051159a 0x24b27b9ca431835 0x5447754fbf8a1e 0x1af4006826705ca)) (q (w 0x2b3471b837d004e 0x1af655d8051023e 0xb947e2c1cd0019 0x74c1724fe78056) (w 0x3f9e1338fe6a03b 0xddc812c2b70c05 0x1294042807f1fce 0x14435e847b023e))))) (q (q (q (q (w 0x40a61338f7c9fcf 0x1447f3807f001a 0x3f9e35e847b094a 0x298c4a18c1f1279) (w 0x307e4a086f910da 0x4094006847b2051 0x3f9c1d88d291c6e 0x3f9e15d80510d7a)) (q (w 0x127c7828bc3203d 0x47c13386bd1fce 0x76417646bd80a2 0x4096789802a9fcf) (w 0x3bb278acf15125d 0x2b34241805106ba 0x11ec1bd85eb1ddb 0x11ec77650298e36))) (q (q (w 0x404e80988ca9ddb 0x24f446b827b1605 0x404c7c3882110ba 0x11bc1ae8b9d1426) (w 0x11ec35e837b0bf2 0x1440ed90291dda 0x1c6c23d8acd0906 0x3bb62f7837a9427)) (q (w 0x1cc42af8c3d0d71 0x3db46054c3d8e66 0x1bbc1738bc709d2 0x30f40064f6d8de6) (w 0x5ec24186f30dde 0xa477686bd023e 0xdec2fd85f506fa 0x3db261eca1308f6)))) (q (q (q (w 0x47c00682e7019e 0x3ecc24186f300a2 0x5ec2fa8ce1159a 0xa435e837b0bf6) (w 0x284c7768c3d06fa 0x2dbc45a417b88f6 0x2b340ed817a8d7b 0x5ee028847b0906)) (q (w 0x9cc2d98cbf1815 0x10d421c85e683b7 0x16cc13986f49427 0x2c7c3398a4e9817) (w 0x307431e9012949f 0x9d437a4c3d9ed6 0x3482670c00d197f 0xbb2690c5eb0bda))) (q (q (w 0x40a601c8f6d819e 0x13bc27883fd1e15 0x3c2e3528fea87fb 0x25ea7f5c8630e45) (w 0x24f2581c96f1606 0x298c81c503d8c7a 0x250c4a086f910da 0x8b2821c35d2073)) (q (w 0x9cc7f350478322 0x26c64d882e69fcf 0x9cc5de505189d6 0x397672e8632977b) (w 0x1445de90511f15 0x26cc1735051823e 0x2ef48289002a0ab 0x1bd2801c051023e)))))))) (q (q (q (q (q (q (q (w 0x9cc172815b82b6 0x3c4a828ccb91f16 0x3fe41fe8f1384e6 0x5ec028811f20a2) (w 0x306c4dd417ba006 0x223c44688251486 0x2e7458188630e46 0x3144724803887fb)) (q (w 0x1b824ddc4811a0e 0x284a581c42b0872 0x179a628c0390346 0x212c69a50038436) (w 0x25b448d89550d22 0x288c3918217187a 0x21b44358a5b14c6 0x11145f150518df2))) (q (q (w 0x279c40e8d350c2e 0x32f44108829104a 0x23244ac863d0b3e 0x23844bb896b123e) (w 0x15547f989d720a2 0x6fc0e480390822 0x132401581e10402 0x5e42a1833f06ba)) (q (w 0xd7460f433f8016 0x5ec1a683511376 0x8f60e4823c888b 0x25ac4b88d591839) (w 0x307e80482e497c7 0x111269acfd71e15 0x18e45f144458e32 0x22ea5f1c96b12e2)))) (q (q (q (w 0x179a6acc8d502d6 0x38ca785c221044a 0x8b27ebc59f0ce6 0x3e020dcc2410372) (w 0xcf27c0c6030556 0x40da7f9c5552062 0x2382817c9d7205e 0x18f41518c1d0e96)) (q (w 0x25dc4b588c91502 0x17b44eb902f121a 0x90419e474b9f02 0x3e062cf896c9503) (w 0x250a7f9c5591fe5 0x2514391888f1f12 0x91415d86e10cde 0x150c1ae8ff30b0a))) (q (q (w 0xd4472485e90bee 0x11141a6811f17d2 0x5ec2ac85550072 0x399e6fa8e66a05f) (w 0xe2817c713205d 0x2c0a81bc55f1752 0xdd401585690496 0x40dc27a80c9205e)) (q (w 0x5ec240834d1a0e 0x1a0c77d89529607 0x223c3918925127a 0x299a77dcf891102) (w 0xb242a18efb055e 0x17dc1ae82bb1856 0x2c0c2408d07206e 0x5ec1a683511376))))) (q (q (q (q (w 0x40bc22285e90bea 0x9c68a4b038e26 0x2c0c2fa8b3d06fe 0x24240834d088a) (w 0x91419e4b0382f6 0x30ae11e802a967b 0x30744108bff127d 0x3edc2a1835d127a)) (q (w 0x307465e88c497ff 0x2ffe5ff89449a2b 0x4024100821f2005 0x3bee0e486010dea) (w 0x345668a8c1d11b9 0x2c0c5ff4f89904a 0xd444dd811f17d2 0x3e925ffc17b069a))) (q (q (w 0x2e742e150039fd2 0x3fac44788251f6e 0xd747f48fb106ba 0x3ec61a8834b0016) (w 0x3ec27c4cf891101 0x3e92817c351170e 0x10e481785fb0be2 0x150c240835d0072)) (q (w 0x3efe7df8954a05f 0x24844998fd712b5 0x143c4754fd792da 0x3fbc817503791e2) (w 0x2c0c1a889bb088a 0x5ec1a684811a0e 0x2edc5404fef97fe 0x2a061b982c50c02)))) (q (q (q (w 0x5e430083711855 0x33944a143718016 0x2a041b885fb124a 0x157c01c82bb1c2a) (w 0x26ec222811f1fde 0x3246838b0306a2 0x5ec1a6848109ea 0x2e1c8014a8197fe)) (q (w 0xd2c005835d06e6 0x156401c4bff86a2 0x3042672c5551857 0x10e435d4c118e06) (w 0x3f667f68fd89fdf 0x199a608c4811821 0x9c014826502ee 0x3e82333c37f1fb2))) (q (q (w 0x3ec433385ef0552 0x199e4a1800b0012 0x2234166876713e1 0xff4481893d1f72) (w 0x39e44318feb127e 0x304433385fb0be2 0x150c1ae8ce51fde 0x3ac381859887fb)) (q (w 0x247d984f5184a 0x3046608834d0902 0x3e867db8fd712e5 0xdc0198c110ad1) (w 0xd444dd844507fa 0x2a04581817b069a 0xdfc3818a1a87fb 0x286e16b8c25004e)))))) (q (q (q (q (q (w 0x17ec19e8d910e61 0x940758a1b1823 0x2a041fe82d7184a 0x11142408009023e) (w 0x5ec1a683511376 0x12bc2c942d79606 0x3f641548fe887fb 0xb5c27744458c02)) (q (w 0x5ec240834d0e36 0x9cc0e682ec82f7 0x3c1450dc9b105af 0x144204837d09c6) (w 0x1c8a540c17b023e 0x15842a1894518e6 0x28c4724866f0072 0xd440bd84e112fe))) (q (q (w 0x17b419f4b039502 0xba40fb90430b96 0x2a041b98b030812 0x3c1417382670a52) (w 0x149c360811f09c6 0x2cc163433f82f6 0x45c81c85ed003e 0xdcc581835d067e)) (q (w 0x99c293849f0932 0x138c173826d013e 0x2a04004811f02f6 0x157c69a8efe803f) (w 0x5ec28e801f013f 0x2ce0e482e8803f 0x275c7b48ad317c5 0x3ddc77f433f9f6e)))) (q (q (q (w 0x17f43028543067e 0x13e41ae801f067f 0xdcc58183510696 0x7e0bd85271502) (w 0xdcc2a1835d0e95 0x7c540851d013e 0xcfc581817b0a4e 0x13e41ae83730a4e)) (q (w 0x2a041a8834b02f6 0x47c7f9401f9606 0x24fa19fc17b0afe 0xcfc7e1893d1ab6) (w 0x5ec27c835d0aae 0x2b5219fcb030a86 0x31bc2f58c211ba2 0xd744a2894306fe))) (q (q (w 0xcfc5818543013e 0x7e0bd8409003e 0x24f204fc0ff1c19 0x1be44368a4316d2) (w 0x250419fc943127e 0x5ec27c801f0aff 0x406a00fcab71606 0xe200fc01f1606)) (q (w 0x1d2e2af85611c2a 0x3cea4ebcccb0ad1 0x92c1004a81858a 0x2a02581c17915ab) (w 0x14747828529023e 0x7c20485f506fe 0x286c0284a8182f6 0x3fac693888c97c7))))) (q (q (q (q (w 0x39242f78fc3173a 0x14741a88ce506fe 0x102427c835d1fc2 0x7c0bd84e10a86) (w 0x7440284c739502 0x5ec270897f0c62 0x138c08f8be29a4f 0x218c5aa4be382f6)) (q (w 0x349c4a18f7f127a 0x150c27c835d182e 0x3c145f183731502 0x275a693cc7302f6) (w 0x47c4d28a3103ee 0x5ec7828be306a2 0xaa47ec49d798e6 0x275c7f78fe917fe))) (q (q (w 0x2c1a88d270be2 0x7c26f8f0517c6 0x5ec2048d131502 0x199a4ebcc73182a) (w 0x305c80581dd1bfe 0x2c2fd85ef004a 0xdf471c837f0a82 0x47c6398c1513ae)) (q (w 0x7c0bd85430812 0xe2333c7151502 0xacc13b40b38166 0xdcc37a8601057a) (w 0x504004800b06a2 0x47c27184df0166 0x3c1400f85610abe 0x1d2c540866702f6)))) (q (q (q (w 0xdfa059c667023e 0x150401280f31822 0x2a040bd84090166 0x199c08f801f17d2) (w 0x17d41bf401f8e2a 0x5062f7837e8167 0x2c0a15ec4e71435 0x3f1226fc1d1177a)) (q (w 0x26cc17382e501a2 0x5ec782811f00a2 0x1d2e125819a8ccf 0x180a4ebd03d0e15) (w 0xd341b984f70e96 0x11ec00f811f0cce 0x199e0bd851d1e0a 0xb5c17382751e85))) (q (q (w 0xaf45fa42d789ee 0x1d2e7f282e6857b 0x3c1415e86f10b6e 0x6460c8904a857b) (w 0xdcc02882bd2041 0x47c1ae86670bfa 0x199e0bd852709f2 0x2eda50dc1110679)) (q (w 0x28c6125833d058a 0x2a0680f82671785 0x11ec08f8a3109ed 0x17d4694851d1e0a) (w 0x199e333801f02f6 0x3c1415e81d11349 0x344789800c857b 0xaf47d282d706e6))))))) (q (q (q (q (q (q (w 0x3c1423d811f06ba 0x5ec28e86670a4e 0x22c7e442bd803e 0xd4427b80d3006a) (w 0xaf40288009069a 0x14a423d84f906ba 0x7c0bd86670a4e 0x22e00f811f0e66)) (q (w 0x244a15ec45d2031 0xb9a333c9290896 0x3e12518c6f309ca 0x24ec49e88ed030a) (w 0xb3c0154b03917a 0x3e1a167c5230b12 0x24ea2c4c94318de 0x310c4a088bd1ee2))) (q (q (w 0x1624151894318de 0x17e412586e10cde 0x2fd41bf8fb306ba 0x7c75685230056) (w 0x38e4566837d0902 0x3f240bd84090116 0x38e427c835d17ea 0x3ab4291802b159a)) (q (w 0x22c1be8481003e 0x165a2c4c17b0812 0x16245e1c0d30222 0x241bf83b11f66) (w 0x3ab42918acd09ee 0x22c1be8481003e 0xdc22c4c17b0812 0x1ad421d80390576)))) (q (q (q (w 0x148c067802b17ea 0x344c00f8ead09ee 0x12047d98e39159a 0x16242fd80b306fa) (w 0x22c0bd840906fe 0x13dc2918bc286e3 0x3ecc566801f1d5a 0xdf424080090762)) (q (w 0x22c0bd840906fe 0x2fa4756437186e2 0x120400f811f06e2 0x5ec204808b06fa) (w 0xdc64e68b028117 0x23b2045c7150115 0x21ac511899d1546 0x22022c4c9030df6))) (q (q (w 0x24f47db870b1d4a 0x250c291802b17ea 0xdf42f584811d5a 0xd745668e3906fe) (w 0x1024045801f09f2 0x30f44aa437d82f6 0x21d4531881d0af6 0x206235ac6f910da)) (q (w 0x5ac2bd8e43104a 0x25dc4ac896b11c2 0xcf409386b51192 0xe434f843b087a) (w 0x2c0bc824b047a 0x34842f585ed2056 0x127c54084f906ba 0x344c28e811f1e0a))))) (q (q (q (q (w 0x33c045817b0812 0xdf423d801f09ee 0x249c5ae896c8d6b 0x1ba43738fff127e) (w 0x2f0e5fa8aa3a02a 0x1ad45e183510ee5 0x13e41ae84f701a2 0x22c00f817b1e0a)) (q (w 0xb5a35ac37d08f6 0x11ec78286b509ce 0x5ec00f811f06fa 0xdf62f58f6485af) (w 0x1d2235ac35d06fe 0x1f144a1886d0ca2 0x35fc15189410df6 0x1ad428e8aa30bda))) (q (q (w 0x13dc05a84f906ba 0x1ad62048481069a 0x1ad43a4d0591349 0x3bc069802b0222) (w 0x24240834d09ee 0x102408f82d700a2 0xb5e045801f02f6 0x38e41bf8bf506f9)) (q (w 0x22c204835d159a 0x5ec16b8527136a 0x25142c4894086fb 0x1441a583511ffa) (w 0xdfc2f9852106fa 0x5ec16b85270812 0x33c27b40518116 0x15fa16bc4810072)))) (q (q (q (w 0x1ccc028437d89f2 0x3eb2028c01f023e 0x3e24385896d0b3e 0x3fa4100866f045e) (w 0x2a0480482e31f6e 0xd7472e8b871df6 0x17c42f484f9023e 0x149c782849f1a26)) (q (w 0x7c27b83790016 0x17bc71786f51a52 0x5ec204814108f6 0x11122bfc08b00a2) (w 0x17a42f885ef0d76 0x1474782811f0e92 0xd4717800b1a26 0x2406981110066))) (q (q (w 0x7c27b857f06f2 0x504294847b1a52 0x1442f7817b0812 0x7c08f87330116) (w 0x1460148eb6803f 0x8da08fc3db0071 0x131a0a0c7650f52 0x20e25084a90106)) (q (w 0x12820bdc6831279 0xc5c59e43798a3a 0x15d40f0809e888b 0x27e27c8f050e1e) (w 0x361a2bfc51f1c69 0x19bc51345898d36 0xedc2c946b58602 0xe2c00643b78b2a)))))) (q (q (q (q (q (w 0x1d262bf83b68717 0x13ba3b9c0d105cd 0x289e27c87c5878a 0x2a064b68b4b12e5) (w 0x13bc06483d50055 0x12a2551c48109e2 0x2a7c3924acd9e0a 0x2cf613a8e44953f)) (q (w 0x2f0e16f83db09ed 0x27225f1c55f13b1 0x143c48b4bff9fee 0x305e4908c119226) (w 0xb9261ecf051595 0x188c1754c6f83f6 0x31ce74c84f30de6 0x1bcc24089e305d5))) (q (q (w 0x3b924f1ce3709ea 0x349e1758d21967a 0x34d64f1862307c2 0x278e175862313c5) (w 0x356e179825505a9 0xb5439281bf16f5 0x13c23e4c7c9111e 0x2145664b7b818e)) (q (w 0x18dc3e44acd88f6 0x290c52d82f31d16 0x11ec4be47c990da 0x20fc448497d896a) (w 0x361e1e286109aff 0x1b126c8c98f11d9 0x322e4b489551916 0x24644b08afd12a5)))) (q (q (q (w 0x216464586110b4a 0x374643688730ece 0x235a706c07f1b45 0x3b2c2774e2f9d16) (w 0x1d9c5218adf09f2 0x38de0b58e429c6b 0x1f5a64fc68d193d 0x37941888cc504a6)) (q (w 0x261c666806d0fa6 0x43410984470062 0x288c6508af31bb6 0x21b44358a630f62) (w 0x2c1c2108afb0df6 0x324c1a389e09c8b 0xe1a168c26305a2 0x1f5a1a3c4210692))) (q (q (w 0x1f94188834705a2 0x60c01887690fa6 0x4342108767030a 0x2bec5838ddb0d06) (w 0x21cc43589cd1446 0x28dc5ce839b0df2 0x22b46ed42d196d6 0x2b7c5788b071cde)) (q (w 0x27345118e431842 0x21cc4358a631486 0x232c37c834990da 0x32246cf48ad956e) (w 0xfd40f880e90836 0x390c6108af113d6 0x290c447882516aa 0x2786391888d0ece))))) (q (q (q (q (w 0x1a0c16888ad14c9 0x10746cf42d18c06 0xb46168893a915b 0x2dae1b686510b85) (w 0xc0c083870ba5 0x18e2a680629913 0x1c3a168c2d11279 0x143c5688a9d1e1e)) (q (w 0x7e47424c9395ee 0xd745a3808a9cbb 0x11ec2568378968f 0x113c080857886f3) (w 0x8c4d687fd130e 0x39062898e408af3 0x395a3f2c7e51911 0x10842a94e5785f6))) (q (q (w 0x39bc390810d0b9e 0x21ac5118873139a 0x372c3a14e858b3a 0xd943f18c891952) (w 0x171c4d687590eba 0x2734521816b1cae 0x298c5b58bf910e6 0x3802644c59d10da)) (q (w 0x290c53186511b56 0x372e28f840e9b57 0x32752c65907b2 0x3ade0e88cd1134a) (w 0x1d26015813d0e91 0x11943a4865b1935 0x1c94765c66f0e93 0x150c2648efb9d0a)))) (q (q (q (w 0x3a944358a230ada 0xfe42e14f1388ca 0x60c3478bb09e77 0x298c5a38f129ed3) (w 0x180c2ce82d110da 0x1f943b44f138df2 0x28bc2a5854d00c6 0x27347b4859d10da)) (q (w 0x16d440a406390e6 0xe6c03189388fcb 0x18e4368a6317f2 0x113c38780e30af5) (w 0x1d944d687f90a2a 0x24a42a5854d130e 0x2074521839b00c6 0x21cc4e68f6910ea))) (q (q (w 0x21b45318bf91b56 0x15ea031c6c11286 0x15ee3fc80e3089e 0x143c3b2812d0e1e) (w 0x180a40ac54b0a9a 0x18e37c8f1300c6 0x288c5a38ea51df5 0x1324436886b14c6)) (q (w 0x11942b6859d0a86 0x1fe46c14efb8df2 0x261c3b28815135a 0x207457b8e6f0ca6) (w 0x290c6d589cd1446 0x21b4439886b10ea 0x152c2a686f90a1e 0x22ec4658efb1182))))))))) (q (q (q (q (q (q (q (q (w 0x180c1cd86c100c6 0x7c752406385a2 0x4dc19e48158cb2 0x1a6c39280390602) (w 0x1d2433786d30d32 0x21ac5118465102a 0x82410981a88e93 0x24ea104cce30e4a)) (q (w 0x3c32031cab700c6 0x3b2c5324ce384ce 0x180c232881500c6 0x3b3c19e4d8385a2) (w 0x19bc1808039048a 0x21ac5118a650e4e 0x2fcc7744ecb8df6 0x15642aa8eca9df7))) (q (q (w 0x360e16880631b06 0x34e63b885191a71 0x324c46c8ce3120a 0x296c6d58bf91912) (w 0x298c43a881d1486 0x288c393830110da 0xb44765c94310d6 0x360c37d8a650d1a)) (q (w 0x3c4e301839b00c6 0x2364006804d0521 0x290c52d8c891926 0x1a345118875103a) (w 0x1bec435886d14ca 0x3dde15190349ee3 0x3dc400687731f36 0x16dc2da84f702ee)))) (q (q (q (w 0xf6461b86ef0de2 0x3c4c013802907ce 0xc04532866f05a2 0x1bec4358a230e4e) (w 0x180c1cd80631b06 0x3b2e1cd8eca9e27 0x24147b8c2f70ee1 0x1c3c64982e71eff)) (q (w 0x290c52d8bf91912 0x21b45318875103a 0x21ac51187270602 0x15cc08089969913) (w 0x138c644895b0aea 0x30dc20786f109f2 0xf9c32c83d908c2 0x3c4c76580270052))) (q (q (w 0x298c511881d168e 0x21d4337868d0d1e 0x1bec532886d10d6 0xb44301839b0d82) (w 0x265e6c1859d00c6 0x1c9a61bcd3b0ee1 0x15e2644ca830ee2 0x2b445fc8f691506)) (q (w 0x36ac4e68a23103a 0x21ac43a8a5b14c6 0x1be4765c86d10e6 0x1b044cb89331252) (w 0x360c03186030736 0xfcc2e14997917a 0x1d943fc844f06da 0x360e2ba85730202))))) (q (q (q (q (w 0x265a789c4150b9d 0x2db43914997956e 0x1d2451185590aaa 0x2b825b6c46510d6) (w 0x1b5c36587271d9e 0x21ac3a48b6d1446 0x85c2bc47498df2 0x1c9c66e86510ca6)) (q (w 0x20745688af70e46 0x21d452d8a431446 0x254c0ca886d10d6 0xe6c36087490df2) (w 0x265c55b89651256 0x18e168860300c6 0x3c140e883290c61 0x396c75b8f1e832b))) (q (q (w 0xca62a18267032a 0x38346d1902d1f39 0x408a3a4cacb1ca2 0x3c140ca84df0496) (w 0x7446688fa8832b 0xca40ca8f1f0496 0x2d944d943298a86 0x1c941808f0d09bf)) (q (w 0xca62a183290cde 0x261c3b2857b1359 0x36ac38789390a9a 0x250c52b8a430736) (w 0x1d2427c8f0503c2 0x21b443a881d0a86 0x19bc43989cd1ed2 0x2f9c67d457b8e4a)))) (q (q (q (w 0x3e6c468890517f2 0x290c392857b012a 0x154a2bdc86d14c6 0xc43e98311186e) (w 0x2fe46d58421021a 0x1c842e78b411286 0x27347b483290af6 0x21b44398a631486)) (q (w 0x150c7ac86c10992 0x167430182d100c6 0x22f451a86f9003e 0x16745a38da28623) (w 0x3c1461e86b71442 0x18c2a183110cb6 0x1494207431185a2 0x19641ec846106ee))) (q (q (w 0xca4188893a8653 0xc4630182d100c6 0x15ee00f83790c05 0x1f4e78281d1151d) (w 0x241460c82a311e1 0x15e24cbc30119c6 0x21d440e8a5b15a2 0x36ac4358a231506)) (q (w 0x265c4368a6317f2 0x3ddc4358a230e4e 0x3da4393830119c6 0x21cc43589cd1446) (w 0x368a4cbc39b0df2 0x3c340ca82511396 0x65646c890502d6 0x1bc413a8d090c59)))))) (q (q (q (q (q (w 0x2b861948f0d177a 0x6545708ecb1f35 0x1c8c393866f0602 0x21b443587b11446) (w 0x25436083290736 0x7c2bd89970df2 0xb4403183290622 0xaa0cac6c10c06)) (q (w 0x2a0c2bc81e1159a 0x2734511881d1cde 0x21d452d8ad11b56 0x1be4436887310d6) (w 0xc0457049978736 0x28d439187270cde 0x265c04a88b715c3 0x15ec0ca88cb1182))) (q (q (w 0x18c1948311003e 0x656360860305a2 0xc0467182a320a5 0x1bec4358a230e4e) (w 0x2545708906932f 0xca42bd8195132e 0xc4430182d100c6 0x12b409e8598832b)) (q (w 0x2b340428f968623 0x34d2194cf0508f6 0x35f445b457b8192 0x18dc2ce857b11a2) (w 0x180c19480951e0a 0x265c2bd8906932f 0x3c141888329012a 0x65432d86d517e6)))) (q (q (q (w 0x2b2430182d100c6 0x3c1478f406380c6 0xb464c18af6832b 0xc5c188c3190071) (w 0x2fe432982d08af7 0x18e031894085a3 0x2c524c1c44f0ae5 0x26b43fe8987089e)) (q (w 0x9d43b9444f8046 0x278e13389e2932f 0x9240e881750401 0x2bde2318ea495c3) (w 0x80459e81710019 0x4c1f983a4962b 0x9244d28b148027 0x1ad431743a583a2))) (q (q (w 0x1be400681d91fce 0x272474c80c90dde 0xe942bf802b1ca2 0x7c57b854300c6) (w 0x1ad60b88ad4874b 0x92472881d11629 0x3b840154b1580a2 0x32427b4b6584ce)) (q (w 0x374c2c482d696db 0x349a2c4c5b507c2 0x1bbc5464cfb8192 0x15041ec8df70c66) (w 0x33ee2a1858919f6 0x9d43b98ed50071 0x13dc1ef800d0ee7 0x2a32684c0f50192))))) (q (q (q (q (w 0x3204684854107b2 0x162467d81d903ae 0xc0417645418a86 0x18cc33784ed0e4a) (w 0x2a3637986ef0c5e 0x3a6454681d91901 0x21ac51185890a82 0x150c1d286f9162a)) (q (w 0x2f9c67b43a580c6 0x162459e800c8a83 0x1ad42a1819503a2 0xe942a1819503a2) (w 0x15fc63943a580c6 0x204449945898192 0x31ca35ac9651242 0x1ad431b870b09f2))) (q (q (w 0x1be44368a631486 0x196c5f981950192 0x18c2fc83a50c6e 0x41c2a943a58a86) (w 0x1c84212868f05b6 0x1e440a281471762 0x21cc375878f139a 0x2c5c37c8aa110da)) (q (w 0x24cc487859d06d6 0x2032083c9651242 0x1b82546c5b507c2 0x162e09b858b17ee) (w 0x3e449d8e6f0aa5 0xaac52b8b9f0666 0x15b419e83010376 0x288c124858b0492)))) (q (q (q (w 0x1be4439886b139a 0x1ac00941bb8992 0x21143aa84950caa 0x32a45178bd70fda) (w 0x21cc23a84730e86 0x1be4550816510da 0x238c2ce836b162e 0x4e4b289211266)) (q (w 0x6ee1d281bb00c5 0xcce0b881cf0401 0x2d844698b1711a9 0x18bc0af859b1206) (w 0xe45fb81cb173e 0x120c2788839019a 0x39441248333001a 0x1a6c76985948b17))) (q (q (w 0x16dc6688dd30da2 0x21162a18e51001a 0xfdc244893111a9 0x2e7c0af85c70b8a) (w 0x2174481856d03c2 0x18bc2cd82ab054e 0x33401c8bf70396 0x211424184f11072)) (q (w 0x21ac53187b10b16 0x150c2fc84c910da 0xe9403186f9056e 0x32a442141bb8376) (w 0x59432a885d0b17 0x4c47183f904aa 0x21ac53186b5056e 0x167458b86f910da))))))) (q (q (q (q (q (q (w 0x25944908933121e 0x181c2fc81a50d82 0x2a9c0dd483983c2 0x6ee1d280631072) (w 0x80241cc3330019 0x13c40668fcf0396 0x9240ba88390906 0x21160288e5100c6)) (q (w 0x7a2498c2490665 0x2d4c49d88eb1b56 0x13c405a82ab1206 0x2114498800d0906) (w 0x1e3c52180511ca2 0x21ac4ce8a2310da 0x6ec4a180630df2 0x14ca0ddc3a50a86))) (q (q (w 0x28e47288d231fa6 0x7a623d80290a3a 0xf847fa819b09ed 0x7a423d82491072) (w 0x241a0cdc175169a 0x2362299c8d10a82 0x236a2a0c90516c2 0x14cc5b082f719ee)) (q (w 0x19442a0854b0a9a 0x288c299c70f0e16 0x21cc4358a43139a 0x13e40cd86f910da) (w 0x6ec0f481e100c6 0x20e20cdc543074a 0x368a0f4ce510492 0x66c56581e9009a)))) (q (q (q (w 0x150c0dd801f00c6 0x1a6c81d419b9286 0x165409d84c48377 0x120c5bd413b8b1e) (w 0x12540728f0e83d3 0x28bc47f890106d6 0x3cb22a0c65110da 0x18a41cc00b0b6a)) (q (w 0x15043874845856e 0x24146a289071c62 0x21b452188ff1202 0x24c608c87608a83) (w 0x194c0b787910f2a 0xdac0a18ae31402 0x24a4006859d1b56 0x5be5318953122e))) (q (q (w 0x16dc6e981bb0071 0x13bc0638e588377 0x1d9258ac48309e2 0x1d6474280f914ae) (w 0x20b46d58e6f0376 0x13244688907001a 0x21cc4e6886d1486 0x23ca5a9c86b1446)) (q (w 0x1f242ce8307055a 0x131446b825510ba 0x30c2c984f108de 0x342db81bb0266) (w 0x15b4435854316a6 0x15fc01581e901ae 0x20e400f854315ee 0x1c2c0fa85328267))))) (q (q (q (q (w 0x3a143e441e98e1e 0x13244a9816f04aa 0x20b43ac416f90da 0x24ac46a8e6f0eca) (w 0x152c69d850f0a26 0x16dc0dd80f902de 0x27344368a43001a 0x2c544358a2310e6)) (q (w 0x4cc0f484f91a8a 0x290c4e68a23108a 0x694436887310d6 0x20e42a180630bf2) (w 0x4ce37c83a50336 0x30c06381bb0019 0x30f427783d90056 0x5be41c847b1e0a))) (q (q (w 0xac1fc80d71091 0x13242b68af7020e 0x2c5c0f986070d82 0x24cc49089650b3a) (w 0x1d7c06e8cfc820f 0x1c8434782db05aa 0x1e440a281471762 0x21220ddc6eb08ea)) (q (w 0x15340dd8c5d0232 0x1324083895b0a96 0xdac48786070d82 0x21cc4e6878f145e) (w 0x21b453186b503e6 0x25942ce8b170df2 0x1952083c9331242 0x217465483f91086)))) (q (q (q (w 0x9e412a81650026 0x298c35a81f3020e 0x2c5c37c886d10d6 0x2484499890f0b3a) (w 0x1b040b7813312ca 0x150c03185f9034a 0x66c00f83a50c0e 0x4ee2bf813a8267)) (q (w 0x143c2898cf71255 0x24a20b7c54b0a9a 0x305c0b789531022 0x1504386870b05ea) (w 0x21cc4e68a43020e 0x21b4531886b1446 0x3a2c6a241078df2 0x290c08386b50e16))) (q (q (w 0x4ec37c886d14c6 0x35e06b854306fe 0x13bc0768d291b45 0x35c23d8f05187a) (w 0x150c03185f9034a 0x196c36a8637074a 0x35e099865917e6 0x111c3a08cc50231)) (q (w 0x24b2083c213028a 0x246208cc92b0692 0x24f431e8ae30692 0x46608c886d14c6) (w 0xdac5798641020d 0x2bec5838ddb162e 0x25b449089330d6a 0x298c4e68a2312ca)))))) (q (q (q (q (q (w 0x21b4439886b0232 0x2e7403185f90df2 0x288435a410781ae 0x1a2428d89188233) (w 0x121c2a18e350d06 0x24f45218a6308f6 0x18c37c85f910da 0x1712083c10701ae)) (q (w 0xc1c50a864103ca 0x1e6430c814b0316 0x4343b487a50fe6 0x84c21087410706) (w 0x288c57d8b071bb6 0x21ac5318767139a 0x3f8c37c886d10e6 0x41c4b2896d1242))) (q (q (w 0x18c2fc81a50992 0x2b8206bc0d7173a 0x35c4a041078cb6 0x305c6c1891681af) (w 0x4ee23188148267 0x23a20a2ca55186d 0x1d941878f0d04da 0x36ac4168e570eb2)) (q (w 0x244c46983011486 0x5be13f84908297 0x5943ac8ca910ba 0x75c769418b9cae) (w 0x1b84547833d08ba 0x16745718637049a 0x19bc492830114c6 0x2a0c39187270296)))) (q (q (q (w 0x21ac4e68a231cde 0x4ec37c886d10e6 0x4cc489414b8bf2 0x62c64988d88267) (w 0xdac58b8ae303e6 0x290c5178a630b3a 0x4cc4928a231b56 0x288c40e8e6f1506)) (q (w 0x21d452d8a63139a 0x1be4436887310d6 0x16742fc86c10296 0x211c65489308267) (w 0x4c1fc86551086 0xdac58b816d02ca 0x2484499811911c6 0x694360859d0266))) (q (q (w 0xd9a099c6070bf2 0x2de20a5caf90dce 0x212c34884230832 0x1c9c10b814b0eb2) (w 0x288c4168e570e46 0x298c5178a430fda 0x1be4436887310d6 0x2464495896511b6)) (q (w 0x295472b8c888297 0x21ac5218dab1446 0x244c46986f910da 0x34e4468419b91fe) (w 0x2b8c39386530316 0x28bc5218dab1446 0x1be4436886b14c6 0x1674419836b162e))))) (q (q (q (q (w 0xa240b281c68317 0x1dc43d280e701be 0x2d8452a8727190a 0x1ec43c78dab1446) (w 0xbcc436886b1486 0x6ee37c80df84aa 0x20cc0c5890111aa 0x62e2ce86070336)) (q (w 0xfe43eb858b0ca9 0x1be40b2801310da 0x238c58b81f304aa 0x24844998119121e) (w 0x181c0a5859d0316 0x1b04422814b0266 0x35c03185f9034a 0x22a009c9410c0e))) (q (q (w 0xac1708acd13c6 0x4667828ce316ca 0x196409d801f0105 0x17e40838f050232) (w 0x11ec250410788f6 0x163409e8efa8233 0xc0408c824d067a 0x4ce39187270cde)) (q (w 0x298c5118b470a3a 0x4ec37d886d10d6 0x52e2fc89190b3a 0x1a3c37c886f0af1) (w 0x2f9c48b8a830e46 0x290c6d58a23105a 0x245c37c886d10d6 0x1b0408388d30296)))) (q (q (q (w 0x248448c801301ae 0x6ea083c0630bf2 0x23fc48c86071506 0x41c15b8a3511a6) (w 0x35c03185f91242 0x34a46198bf2820f 0x4ec099408b8116 0x17e423d851d0116)) (q (w 0x4c06b8063146a 0x3c1432d87d28267 0x46416084c68297 0xc040a5808b0bf2) (w 0x17e439187270cde 0x4c23d80d700c6 0x265c006408b8266 0x22e51a808a8233))) (q (q (w 0xac3a482490b01 0x12846d1808517e6 0x2342099c51d08f6 0x37c481414b9a3e) (w 0x2d1c09982ab0296 0x19bc303859d1506 0x21b4531813b0e46 0x52e15590528267)) (q (w 0x52c09982ab2069 0x1c9c00980630df2 0x1c3a099c08b01ae 0x290c6d5809f1efe) (w 0x52e78281e109f2 0x27e4b2809f12a5 0x37e48280df11b1 0x85c541814b1285)))))))) (q (q (q (q (q (q (w 0x85c04f87230e4e 0x27e52187230e4e 0x36ac06f81451205 0x2a0c4368a430e4e) (w 0x16745a380831286 0x24ec4368a6308f6 0x21b443a881d013e 0x18c2fc81330df2)) (q (w 0x41c009860701ae 0x4e4a08a350116 0x1a0c39189e11675 0x4c4a1893b127a) (w 0xe2009c4c901ae 0x235a031c5950222 0x4a045c90304aa 0x9fc4004013956e))) (q (q (w 0x35e5358cbe813f 0x1f5a06fc0070111 0x41e53187b1195e 0x361a099c3170679) (w 0x724172414593ce 0x62e365843a8297 0x66e2778b1d09e5 0x6ee122869b1d9d)) (q (w 0x62e1e8818b081d 0xb9a0f4c25510b9 0x41c41742138446 0x16740b58c8f0447) (w 0x15ec173424984a6 0xd260918cca8513 0x1cea1d2c27305d5 0x12243eb826304c2)))) (q (q (q (w 0x4c4a2441986ca 0x29d421183868027 0x389a223c1810b52 0x10c0384489896a) (w 0x24fc1ce89428087 0x24bc1ce89328a37 0x24ec009851a8a67 0x15e61ce89568a83)) (q (w 0x14646cc84190eb1 0x290c386870b03e2 0xfd46c2877e8833 0x1c3438582fb04f6) (w 0x1466472816d1486 0x3a41fa84190efd 0x290c386870b03e2 0x191c2ce84c904f2))) (q (q (w 0x298c5288b630ada 0x259c009897510da 0x294428c854112f6 0x13244368a6316c6) (w 0x25ec32389670b3a 0x15b4009854112ea 0x106600989790df2 0x290c386827b17a1)) (q (w 0x160640681948a33 0x2d8c528816d0a31 0x191c1cd886d14c6 0x17fc2fe82b711ca) (w 0x259c2ce841912ba 0x1504009897512f6 0x106600989790df2 0x17fa28cc7c51c39))))) (q (q (q (q (w 0x3a0a2a0c013056e 0x1bac247458b88f6 0x186625a84a08b53 0x320a32ac0131b69) (w 0x74459e46b598da 0x5c09580aa8dc3 0x32a41b687570eb2 0x2ccc6f28495198a)) (q (w 0x24ac0f0895300d6 0x13e429389b50a42 0x1f8c1a34017914e 0x2ccc6f28cc51abe) (w 0x2734722434780d6 0x25a437e887314ca 0xd94106873e892b 0x2f046ed8cf91cea))) (q (q (w 0x22a431c8aef13e2 0x288c53c8a73068e 0x28bc3d88767139a 0x21b4439886b14c6) (w 0x83649284950df2 0x1d021a3c7150831 0x36346cf8d530fe6 0x1b1c53c8feb1bb6)) (q (w 0x27345118af31c3a 0x298c3b38bd710b2 0x1be4436887310d6 0x237c46c88dd11aa) (w 0x836431820d10c6 0x28bc3d88781002d 0x236c37e886d10ea 0x148432f8b9d041a)))) (q (q (q (w 0x132427c8527136a 0xd1c38b8637034a 0x150432a85ff0736 0x250400985fd0832) (w 0x27fc42b85c28027 0x1fd43d640178b3a 0xe1a1a3cd9f041b 0x4c4a2441998ce)) (q (w 0x32a42e084908027 0x19243ac8de5050e 0x2ec410386c6892b 0x81e4e688590cfa) (w 0x322a0c0810b15 0x12043f2465580ee 0xc942b087348cfb 0x1cfe5f18ec68e6b))) (q (q (w 0x2b32194c3290055 0x1bc41764741804a 0xf844dd47498c5e 0x2ef400647578b6a) (w 0x16523c8c32d0ebf 0x155c29187c5827a 0x1f4e7df896c8f93 0x2e6a3f1cbf31ba5)) (q (w 0x204612d87e585e6 0x409c00983250e7d 0xf7c2c0473f8026 0x205671d88808b03) (w 0x368a41cc2b91e71 0x13da421cacb1fa6 0x4447e9484587fe 0x18e03184f0908f)))))) (q (q (q (w 0x131a08cc32f0231 0x244e43b8da30102 0x66a48bca871ff5 0x25ca498c027081a) (w 0x3f5442149799eea 0x278608d87389377 0x1ce24f1c4f915a5 0x3edc4f14a15864a)) (q (w 0x25847b78a869443 0x3c5428c87d2959b 0x20f4440870b09f2 0x8d228ccfb714b2) (w 0x278c277420d841a 0x11ec35684331f6e 0x1ccc397822b1d3e 0x3a4a4f1c0130e7e))) (q (w 0x35143e9903708de 0x3edc3858ab10a32 0x21b47508a43159a 0x19bc11589e30df2) (w 0x1cfc00987330e5e 0xa33 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224854557343762),(9,1144050660432199899),(11,107598382906339412232339474),(15,129758010237125),(17,224855228514332),(24,222656339492894),(33,10182981076687983411221),(40,1135030266232471725),(42,15167840403),(44,128658296758419),(49,557140121178963531837080191150),(65,614085967448973810198726082741),(69,12483723315),(74,1144037462735388731),(76,71939609590682877617750162),(79,36573142359167619555549221),(81,14295916665),(83,102266125508775),(89,9187564044324886380741),(91,27505866598602031528951835),(93,14630428755),(107,1053968770736283795),(108,1008921229187940551),(111,954852741670437013),(125,563016477834649641),(128,210015244001311),(129,1270064574820999191),(131,15385025956970049716260),(133,14094708658021262049311),(135,126940679326662691903455254),(137,11812462743),(140,9408825872575444041887),(143,986399931912011934),(144,22971509232241996432949276),(150,520009945263184042463282894520155323465752),(153,102816149790880),(157,8892389117548641870029),(160,4132421980222996709406),(162,15237924896088834007138),(165,855786745484402861),(166,8560329705973391835302),(172,70730278001253668527489173),(173,115460667695267),(176,12765570287955625025562),(183,102761830983068566870712357),(189,128651384184935),(197,40047719724170117953834380880804102340),(200,68310876637341842926805155),(202,8670969634171584471212),(204,8781695141208057634985),(205,67103500542403732950991004),(207,8781690634857772146851),(208,8523251546600273993878),(218,123159530414173),(220,8781699622264273977513),(221,8892389113150460780705),(227,6369414459848786694579663816376346),(234,1058459173606678686),(237,8523323606392395554974),(239,15704399981),(241,1342104578082299938),(244,1860040527677186101),(258,1085496718316355754),(259,1914091971288031279),(260,14094645607625941917732),(262,1490718417781882920),(264,8855473099851636269140),(265,842270998598607002),(266,1333126515751460872),(270,1062954527165358244),(273,13245203644419741728804),(275,99516809379987),(280,1603340846676647972),(286,1062952328142102692),(289,9408924972659376513193),(292,38387342839913744695730217),(312,41875712499088505114676239262020960376),(320,15101239420),(324,113262248476826),(335,995395035397914781),(339,102266796671027),(344,114856586777384762794147946),(346,16980467868),(350,72846562295390820097409222),(359,72846082662030505810690238),(360,4612149942521025634345),(361,8892389116999288766630),(363,67103463590368790980288686),(388,1720444883556851791),(392,113262516986030),(393,37783101291020471216021545),(403,113262516986039),(404,70428009625835318516555948),(409,8707921645471974891683),(411,1013431976446263487),(415,1135039063197163612),(419,11252919251815344201797),(420,14966718623),(431,210472778962622732014591377426),(433,38388006895682099480059957),(435,12544348966810664149065),(440,15680786431421975953518),(444,1013430326977437892),(446,1135043461647253725),(453,559615094194180651796669939858),(462,69827377897575),(466,102815747039386),(470,614090803816416128959495078054),(474,14020534418896506036277),(475,8597196170325365694624),(501,71939757146614470708412578),(510,9187491980684071444640),(515,1067476271016558792),(523,1657386792527847503),(524,2878016373708952977426),(543,12101528036446701166600),(546,132503701938336),(547,108210888596555718231138339),(551,479136183784248833237107495046275626401817),(554,71334925383002021839847620),(578,119860996235427),(580,8117526774615043907737),(581,13909417057456738754619),(586,56498437082824244556168027389141680148),(614,1008926177526521949),(620,1612350796187099174),(621,7018411948854286449054533474811925),(623,8707921670763829485747),(638,12986944728738533318729),(641,1387141674135920659),(652,41875712481756135417491375145849167993),(653,138554572267623),(663,123709890928812),(665,9298239993616939147348),(666,139103322218668),(668,139103053717676),(672,8117553797862075375769),(681,3542202753600092225566),(689,139653010940122),(691,129206710608035),(696,1085497268139327661),(700,8855446031524493582432),(701,13825990843),(703,123709890977964),(704,589330491430671611160809824443),(708,586854611315207362461847355549),(709,8117553797862075342996),(724,1531274456545517588),(725,1878059874593038386),(733,15385147558010427162674),(746,886420080894709274208111444020),(747,6863004044820049281179),(772,572015983461122086),(775,90069069184355891866329122),(780,8117526774615044030617),(786,986400480124199067),(807,1711436585461260333),(810,873797844385079445),(818,138554573168874),(819,8265096218101628436561),(830,1058466322244468931),(858,38387453497865138430500917),(859,112161730027669),(862,107601113317211693811941429),(870,72846599242925462586622112),(880,1058466321506082963),(886,237501088940082),(910,1396146124410445846),(922,140203706245279),(923,140203907596463),(925,213859441066002),(926,66527702040644),(927,1117025214377279707),(928,986405429537317021),(929,218257487577106),(930,220457182003228),(931,224855362748446),(932,71939794188723605390835866),(933,8080547707078648938658),(934,1661881595122647120),(935,3514709),(936,3547433),(937,229253677752355),(939,1062978719441445059),(940,213310356422684),(941,7707630123940640769769795096002590),(942,217708402933788),(943,1058452577812177042),(944,222656205258780),(945,233103042428978),(946,213860246470686),(947,3416427),(948,217708537167902),(949,231453774987314),(950,235302065684530),(951,210015244394575),(952,38386272807148185243189276),(953,542281213413427155603989627027),(954,3252501),(957,6287821823397080312320553704947730),(958,15504007314),(959,29017651170518961221894172),(960,3514649),(961,2793753),(962,3219739),(964,3383643),(966,25390246315180194898550802),(967,3416379),(968,9408897930169482076306),(969,3252517),(972,3252519),(975,3481897),(976,8080529691030267969683),(977,3186987),(978,3219755),(983,4612095892726682656793),(984,3416373),(985,3449141),(987,119855156830301),(988,3547445),(989,2924855),(991,3449143),(993,3547447),(994,1013431976714698909),(995,3416411),(996,1148541614736146589),(998,4575134837390646280220),(1000,1148547113099706558),(1001,9298212978621948969053),(1002,12550856858),(1003,229254751731762),(1005,59152836550375828698353982977071194140),(1006,3252549),(1008,3187015),(1009,8892389113699948421276),(1010,37782916823580283742076969),(1011,3318087),(1013,3449161),(1014,3481929),(1015,3514697),(1016,3187019),(1017,3219787),(1018,3318091),(1024,544982289659494420),(1025,3449173),(1026,2924885),(1027,3615976219646274117682),(1028,10403119255),(1029,1603340847884378153),(1030,1071985919098699949),(1032,37782916823580283876319273),(1033,544964695325745172),(1034,1715931938080702534),(1037,1032507282617525124442947469348),(1038,3514721),(1039,33249260510068338506219561),(1041,66527702040612),(1042,3449189),(1043,3136315827835799674905),(1046,208915598319661),(1048,72241988714110318246510746),(1049,4685936919366223913033),(1052,8265145752204535529628),(1053,3088747),(1055,3481963),(1057,67103500542409780936261790),(1058,8191349784655307579546),(1059,102265387180181),(1060,37480832969676653955743772),(1061,3187055),(1062,71939757254721205549359317),(1065,1085496718383702214),(1067,3136257270044453732370),(1068,3481969),(1069,9408897943914786971846),(1070,227055728476210),(1071,1387177408666705961),(1072,76171182144862937689981130),(1073,1080992568865448047),(1074,563012079788138537),(1075,76171182144862936817508547),(1076,8781713157805590323373),(1079,3088737),(1080,124259109609619),(1083,972894631594852509),(1084,623989487689483388551901577412),(1086,68727597793340),(1087,15772442770),(1091,123159329726664),(1092,1148540515224240286),(1093,93094003535909577021677622),(1110,12175278980096028401733),(1143,121509659377820),(1148,7822239212209657339963),(1161,5030592245342214827593145293242525),(1163,14020606462196490149980),(1171,508965587268436018),(1176,71637046152936537535758494),(1187,8855491124149307170868),(1191,1459212463790161989),(1212,9298240005711365873700),(1214,8080633281519486935193),(1215,1071986469458452675),(1216,66527030820914),(1217,7140240110045289805723028951760968),(1218,76171182126842490926022724),(1219,215509513912350),(1220,2877989338365145890834),(1221,31132976175410885589000222),(1222,68312389428000567644946627),(1223,1720444884026351671),(1224,104466155479194),(1225,9408897944465281007823),(1226,139104127639708),(1227,120409275457683),(1228,66527836299302),(1229,195724143591522),(1230,3383607),(1231,140200283398314),(1232,2804202360970796040210),(1233,25692477869176789232009237),(1234,1062978719374139562),(1235,1013431976714764441),(1236,1878060422268362788),(1237,2804125800877313556508),(1238,216059135492124),(1239,2878034374362090684444),(1240,873802793865199770),(1241,13020651699),(1242,139103053766828),(1243,120410684539026),(1244,14698569890),(1245,70428120337833205308014750),(1246,129208120131762),(1247,139104261857451),(1248,11437445230550093021225),(1249,3481957),(1250,3984938122718229372978),(1251,102816283877530),(1252,999920078253678739),(1253,1387190602403561508),(1254,3481959),(1255,2941239),(1256,3984960641266122113097),(1257,8264952076524132671509),(1258,544968543817842708),(1259,208922913775708),(1260,140203907596495),(1261,4169446090902021226537),(1262,8744747603266966757530),(1263,130305752391836),(1264,1148548761762652315),(1266,16040845503),(1267,3383659),(1268,3121515),(1269,1630371791967707210),(1270,1085495069048692899),(1271,132507192058014),(1272,1630365194897940522),(1273,1071985917487964323),(1274,131404995608734),(1275,131404995747998),(1276,2711877),(1277,26374594578),(1278,111225787599529900138831945),(1279,195720318345252),(1280,1603335349118509092),(1281,3383655),(1282,31133455732197362363605012),(1283,1387177408666705956),(1284,136905372786904),(1285,3023205),(1286,179775386009630),(1287,71637488730665922738798746),(1288,4464440851153048338457),(1289,1040455773703495846),(1290,140203706269855),(1291,13909205359683929710617),(1292,195719982514212),(1293,104465417101467),(1294,1711436584387829820),(1295,3088753),(1296,9298240005717875466361),(1297,3383679),(1298,572023679438250039),(1299,999919527893114955),(1300,69827109437502),(1301,572023680713678910),(1302,4612194984013112713257),(1303,3416405),(1304,995415928333648059),(1305,27808430166953311500271641),(1306,3137657),(1307,3407993),(1308,1013431976647631002),(1309,8670969634171383210138),(1310,209465488818238),(1311,544968543952085028),(1312,1720444883154198590),(1313,3416445),(1314,3121529),(1315,68727597662268),(1316,140203907670206),(1317,8670969634171383308442),(1318,544997684701659216),(1319,4685981960860928294960),(1320,1603350194404778020),(1321,1071984270166769859),(1322,208915598368813),(1323,210015244378174),(1325,3449209),(1326,136905372664009),(1327,4685968424769788723238),(1328,139104396091548),(1329,3416421),(1330,69827109437534),(1331,623991299749885082857206480954),(1332,1711436585461309493),(1333,128658297348243),(1334,113262516822174),(1335,140203236507855),(1336,8892375593004656287920),(1337,1612358493171146790),(1338,196819494158374),(1339,196819964190790),(1340,1612358493171146822),(1341,3121493),(1342,1715904446934171668),(1343,995400533492850834),(1344,108208159095515022501929030),(1345,1720444883556876367),(1346,1387138925356941332),(1347,208915598811228),(1348,230905831366748),(1349,102763159162152673310318617),(1350,1071985918628880557),(1351,8781713157803174486186),(1352,131407344656581),(1353,12987016787982039982112),(1354,2877975834164675854366),(1355,2941285),(1356,1603340847884443689),(1357,140203907703006),(1358,63478344985927296229721284363619360796),(1359,4686036005156035461182),(1360,544986138151632964),(1361,8191345281054673428652),(1362,69827109306430),(1363,3121273),(1364,1085497268139327663),(1365,124830483250803464863735902),(1366,13135613054937746448420),(1367,71939646596776409353797790),(1368,17114579127),(1369,20771418766623103065175181218470658098),(1370,10330505466592283009044),(1371,16980517083),(1372,8892375605649106927791),(1373,121510263562434),(1374,136903761068104),(1375,1067481769648562348),(1376,17114579143),(1377,995398333932847261),(1378,8781695141208057569443),(1379,70730351788226115544768659),(1380,16980517077),(1381,999920078253891738),(1383,945824577541351404649922805790),(1384,1891580569482674205),(1385,68727597793372),(1386,1085497264179593380),(1387,128656485163167),(1388,4612172463818167459913),(1389,11363577188362316300313),(1390,544988887333380116),(1391,208915598762076),(1393,1603340847549161545),(1394,12544200348022960726041),(1395,130300517490780),(1396,8154438278808897732772),(1397,17114710199),(1398,1387141124380139545),(1399,195720653922372),(1400,208915598762044),(1401,195720251088973),(1402,13208332681418425950249),(1404,1603350193397932105),(1405,1612358492768493606),(1406,13577312605488510935113),(1407,1607853793696514108),(1408,1873557925038669862),(1409,13208922725544896036974),(1410,563012082405703716),(1412,17114710241),(1413,8634112169872106864802),(1414,3984938119419493163028),(1415,4058770141606411051078),(1416,195720318378020),(1417,16980386011),(1420,17114579055),(1421,17113669727),(1423,1720444884228071518),(1424,114856808354489731648561244),(1425,8892393620597372223599),(1426,1531277205727518793),(1427,209464213651524),(1428,1387141674136051732),(1429,1697910941091815477),(1430,8006832781778564096147),(1431,1612349146650828835),(1432,1071986469458731210),(1433,4464526443738177118233),(1434,1932094823381745732),(1435,29621818855846707108134953),(1436,3449191),(1438,120409073991827),(1439,12987016787982040137801),(1440,13208364209366475661353),(1441,11363577184513824161817),(1442,4464621025928227291209),(1443,13135131245652913725538),(1444,4612194985665668710460),(1445,1612350796187099206),(1446,117110136406163),(1447,37783101313559912447180873),(1448,572023680713678942),(1450,4686036005155968368732),(1451,4686036005156035477596),(1452,68010268694084402667577494),(1453,108208232837426736717086790),(1454,68727597834332),(1455,71939794188730202662068378),(1456,1711436584052023349),(1459,195726291075170),(1460,1711436585461702748),(1461,1603350193397997645),(1462,8191340772507713495197),(1463,1603343596931948585),(1464,121504424468593),(1465,7342376160618397548606),(1466,1121528264248836296),(1467,68312057278507104712540306),(1470,13134644792563941941321),(1471,140203505017054),(1472,837767947586076827),(1473,1657393389933281360),(1474,131957302050973),(1475,124258908332215),(1476,4612194985665668808784),(1477,208923115102300),(1478,1603343596327903268),(1479,1616826354777866278),(1480,1387141674538803236),(1481,140203907670238),(1482,140203706269883),(1483,3984978655114875707442),(1484,128656686538949),(1485,3984960623671788322857),(1486,15705358435),(1488,1531274456948449353),(1489,17114685615),(1490,17114734767),(1491,140203705983151),(1492,140203907309743),(1493,11585127268431583174682),(1494,107606351922296704683540516),(1495,167680758104094),(1496,196819964190758),(1497,8892402627797768020144),(1498,1080980467190964308),(1499,123156108107928),(1500,138554573111423),(1501,104466155479210),(1502,129205368479907),(1503,572023680512303195),(1504,1720444883825385566),(1505,549711573879897606298606723251),(1506,1711436585126076507),(1507,104466155364515),(1508,13577312606038266601520),(1509,1053958868621434964),(1510,1396146124410462255),(1511,767545795976875503422183637020),(1513,1396185707433091094),(1514,1711436585461702716),(1516,1387159816480661533),(1517,11363757328498918924313),(1518,1720444883153936415),(1519,1720444883153903647),(1520,1396176911071592495),(1521,140203907571919),(1522,1711436584051974173),(1523,1711436584387518493),(1524,140202833830078),(1525,1067481766225600674),(1526,8781713157805590569165),(1527,1878069767647297565),(1528,1058450378587521197),(1529,132507057873052),(1530,8707921672961711890605),(1531,132507192090782),(1532,1603350193733214249),(1533,122608097312927),(1534,995399983804334237),(1535,8117553783566612283539),(1536,1062978720179642575),(1537,126457663250629),(1538,1085497268139319472),(1539,1085495068512084144),(1540,16980517099),(1541,127007687401635),(1542,65289853509024612403929224),(1543,65289853509026811628535944),(1544,8265096218102433816648),(1545,129206912049330),(1546,139653010940079),(1548,1720444882952609847),(1549,1711499815500619836),(1550,195720318378052),(1551,855786744947474597),(1552,1603407919570575428),(1553,13135225823437870047300),(1554,1004404981955256466),(1555,109411956125732189210689610),(1556,115461271264297046370148446),(1557,1013432526403387566),(1558,126458804101314),(1559,122607761555607),(1560,8892402627248079315142),(1562,8670987650768714547362),(1564,72846562340430663319314588),(1565,1071983718196175011),(1566,999919528095088794),(1567,1008928922883293336),(1568,10920801280799883427865),(1569,13135135722857952739382),(1570,136904701452441),(1571,279803768318201326599965736985),(1572,8560293671679284551816),(1573,8781713157803979694253),(1574,1396149973305188390),(1575,139653010899039),(1576,571996610686721521227194974366),(1577,57491017589530227767376192838092308498),(1578,1884259),(1579,126458065084500),(1580,15385620501941931622450),(1581,1531274456545771597),(1582,1531277205324841037),(1583,12544168821175697711129),(1584,2039862),(1585,12544222869319833788441),(1586,16980467925),(1588,210563054059570),(1589,38387010757986372278476850),(1591,1067457577842262189),(1592,3449080),(1594,136904701575369),(1595,136904701550793),(1596,104575551794423932041486355),(1597,152287461081116),(1598,4686017992406726352987),(1599,1139527817135734856),(1603,102762273745468080341295129),(1605,911196413097301902847384584298),(1606,9187564039927511023817),(1607,13208440772759499759657),(1608,1387141124380270633),(1610,1878054926790713394),(1611,138554371817629),(1612,1032507282617525124442947469353),(1613,1085498367919390893),(1614,812187196989004174504354979865),(1615,7220852289221464919815161859260444),(1616,195720250826797),(1617,218259165700130),(1618,6198790602642570936341),(1619,871582328814331690534245572632),(1620,213860716535842),(1621,1607814207385141268),(1622,14093884491596093153335),(1624,1769967986112372780),(1625,14093884491596361588791),(1626,990912328840634522),(1627,16980336853),(1628,128657827389637),(1629,16980467931),(1630,1603340845535633449),(1631,124258908332179),(1632,3136257265096450080786),(1633,1657386792662081613),(1634,216059739791394),(1635,12101424440460393652249),(1636,1387190602403561513),(1638,1387155418434150429),(1639,20106541040451789477260398259482116124),(1640,1071986469458256035),(1641,128651384201327),(1642,16980336797),(1643,11274723365),(1644,1917027),(1645,131957099847791),(1646,14094897809208430526543),(1647,544986138151395347),(1648,1017928977527300258),(1650,123710025195694),(1651,6896259451301740873991538648252436),(1652,8855491120847215517792),(1653,181974409265182),(1654,9372026982009962094644),(1655,8855473082259450224692),(1656,128654940856372),(1657,986394981894955163),(1658,17114579131),(1659,7748766872050261587590893558546460),(1663,8117526774614708166811),(1664,9187528014427953094850),(1665,98966449619093),(1666,8781690634857772146863),(1667,990912328639266975),(1669,104575662488404121520398365),(1670,129206710583459),(1671,129206710624419),(1672,124259512279187),(1673,128106796474565),(1674,13135135721761327120452),(1675,1751943140833026114),(1676,58488567395540523664531307707026997273),(1677,37782510954696409239478325),(1678,71939757254709658328064167),(1680,986394983572857002),(1682,549711876443420933127109247128),(1684,13624737989),(1685,8117540287063797620936),(1686,11438017255881013788734),(1687,91889283267631903116935176),(1688,596759038581902315398909116508),(1689,1711436585461309485),(1691,178675740147740),(1693,1711436584387567645),(1694,14316384837784073674811),(1695,1769969082939154453),(1696,114856439176380337642848315),(1697,187473309876274),(1699,1878059875398467634),(1700,91889283267630803605291016),(1701,1720444884228071486),(1702,16980386005),(1703,16980344941),(1704,1603343596932210761),(1705,1720444884227596335),(1706,1720444884227678255),(1707,140203505017022),(1708,954862088324022309),(1709,11585118262331840045098),(1710,16980467937),(1712,102266259726501),(1713,1603410117788082217),(1714,107900798860221099312390203),(1715,1013430327178862740),(1716,26106159122),(1717,14056842373115293614154),(1718,8781708641010212880551),(1719,1080956277935153192),(1720,116556621914203),(1721,4888315752193550604924539898241032),(1722,1342130966160039973),(1723,4464494904794943995929),(1724,1080956278068961333),(1725,122608097247391),(1726,544994935116832809),(1727,3137899),(1728,12986944727638283100185),(1732,14094708658021262049327),(1733,140202833830075),(1734,1720444884227989583),(1735,1531274456948449300),(1736,1720475121737383995),(1737,140200283357354),(1738,17114603679),(1739,14094319715),(1740,2804179850670448672796),(1741,1013431976714764479),(1742,66527634800690),(1743,12175256455500821782597),(1744,7748737179625973264982719867871314),(1745,990912328840544404),(1746,11437260579116744433689),(1747,11437553313092523515929),(1748,88255385108873683681992741),(1749,229256563843149),(1750,14021128846211247677481),(1751,104576178997238185388007450),(1752,8855274923878597517424),(1753,1751970081485447198),(1755,115457101678586854822494238),(1756,1787975785941057554),(1757,9408897926320587399322),(1758,16980287594),(1759,13208364209366475989071),(1760,1148520721263485098),(1761,1531292598890307604),(1762,1711436583985127484),(1763,7140240110045289810226628444880928),(1764,1878054926387961875),(1765,71334925378498971968291012),(1766,126452360929387),(1767,128658296529007),(1768,7647062702526183691006053505138762),(1770,8892402629997261234383),(1771,111225344855135438992965641),(1772,195717969240100),(1774,1720444882751307807),(1775,1062978720179380399),(1776,136904701649097),(1777,136905372737737),(1778,169328347734036),(1779,881445952768691939758376714258),(1780,108209781791925588034134052),(1781,10847144907794861588519),(1782,9187293798107989688468),(1783,1148547113099509926),(1784,8154442768114672550034),(1785,1117021365884256324),(1786,104465417085077),(1788,572023679639838782),(1789,65592084932391524614971538),(1790,130305551278274),(1791,995399983804268701),(1792,195720318345284),(1793,264946674347497482404600463388),(1794,66528037658692),(1795,8892344074404938457248),(1796,17114652847),(1797,17114579103),(1798,8117553797861740028051),(1799,8892344075504718618825),(1800,544989437089194034),(1801,16980517089),(1802,140203236245679),(1803,70125372288515545213763736),(1804,1878060973500547109),(1805,114856217815451453128179771),(1806,1630365194897940554),(1807,8117553796212875280533),(1808,1008905283852820539),(1809,1085498367919587497),(1810,70126184012814281074090120),(1812,124258908332213),(1813,7010605021207184343207),(1814,130307363242181),(1815,1711466822836781115),(1816,4612172463818503004233),(1817,34156213174252132622835785),(1818,126038708035597594008600683),(1819,1603350194001715241),(1820,124808798503109),(1822,1711436585126027349),(1823,563012082405703748),(1824,208915598680141),(1825,195721459228708),(1827,66527030706212),(1828,1062978719843958959),(1829,126459072594119),(1830,66528037658660),(1831,32644613074284487991795737),(1832,1058467972988494019),(1833,1720444884227645487),(1834,124259512377522),(1835,1711436583582212125),(1838,11476992165),(1839,8707921675710759395486),(1840,1747458785142210588),(1841,559603305986690145413538037923),(1842,878300893853974677),(1843,1121500772632273042),(1844,940910601334190783687191593080),(1845,207265190436932),(1846,90717830348898),(1847,1720571878760570927),(1848,140202833723566),(1849,113263121064099),(1850,195720317820963),(1851,113263322398919),(1852,628949711139100022139682095230),(1853,1396146124611698710),(1854,17114710203),(1855,140203907702971),(1856,8781713157805590405283),(1859,8117553799512148492474),(1860,819753550150434983),(1861,1711436585125765173),(1862,1720444883556900943),(1863,878304192523108507),(1864,1396185707433091110),(1866,1008898684031033397),(1867,14020507397294648033377),(1868,71032583247640519694049452),(1869,131405465313438),(1870,8855513644349823500479),(1871,140201558532270),(1873,17114685662),(1875,140203504943311),(1876,140203504623791),(1877,17114734814),(1878,76170591776986187913904325),(1879,131956429430987),(1880,623994323614149800849548394705),(1881,102265051635863),(1882,1080966173539803194),(1884,67103463608383188885553298),(1885,837761893560393765),(1886,594280738954618922648581677114),(1887,1053963822665654466),(1888,959373384130732181),(1889,1058466322580046023),(1890,68623971425746554798507030023783464990),(1892,9187564047074940698790),(1894,38387453497865138430525490),(1895,72846562340430115979526305),(1896,8855247873140889280564),(1899,544989436485001271),(1900,17114448063),(1901,1148549312122568862),(1902,544994384287326263),(1903,8634112153374935605300),(1905,1148544913472209071),(1906,106665178718354),(1907,7637866384454172639403),(1908,8892402629995650449564),(1909,75263454505747319071408274),(1910,9187528014428355731650),(1911,210563859537958),(1912,4685968447312394436646),(1913,1076460377775333538),(1914,121508518387863),(1915,9335124487216131555484),(1916,75264155603631956639121576),(1918,72543851211628798138712224),(1919,140202699612334),(1920,1067452629435916436),(1921,1139510223473844372),(1922,121510733455532),(1923,9408884439712907468966),(1924,1085494517682479270),(1925,1040455772025512107),(1926,8670956115124821647538),(1927,4021732515179359797276),(1928,8117526774615043678355),(1929,13208364209366475874383),(1930,9298240000219713241181),(1931,8597223183125627551913),(1932,950359038788657300),(1933,1384502),(1934,17114734817),(1936,1148550412171067550),(1937,17114710175),(1938,76473745636648623130763432),(1939,106664776065170),(1940,13020602547),(1941,114912388505794),(1943,1148550411634589886),(1944,138553499222109),(1945,131407411994782),(1946,76775644937549720843518036),(1947,63475763668198435427893396),(1949,1603335349655412804),(1950,179775251775516),(1951,65289853518029061671288978),(1952,1751936542487912466),(1953,111613651992722),(1954,140203907334319),(1955,860287595661549730),(1956,8634067138824910708890),(1957,16980517037),(1958,9335047917223756095664),(1959,563016481458896932),(1960,13208350698567593484329),(1961,13245257700263278166058),(1962,1765453939111059511),(1963,855786744947359891),(1965,29017651170518961557438492),(1966,7859231816388424515733),(1967,9298276037814301507652),(1968,7464521016093318657190533075542070),(1969,195729177788484),(1970,136355549888580),(1971,945893793783976132502522200126),(1972,1612358492499599401),(1973,66527634685988),(1974,8080529691030267969695),(1975,9298194964223439454301),(1976,314474551788383930695167729708),(1977,1878133001713328188),(1980,1607853793696243765),(1981,1085498367919390911),(1982,127007687327907),(1984,138554169589859),(1985,9408830389920309264538),(1986,1612349146919657510),(1987,107603032057855374236033092),(1988,14057472925446804701252),(1989,8117553791814291906722),(1990,8781690634858577576099),(1991,13135216819544397938756),(1992,8080547705428777451682),(1993,9408843900718117511326),(1994,9298240005711164358724),(1996,990912328102305951),(1999,8855274894738653503546),(2000,623994323983093685673897484412),(2001,628949711139082007739427618984),(2003,206725233705086),(2004,71333264977858310329139362),(2005,114857103259166991992062011),(2007,1720507014486941758),(2010,1148531167496462510),(2011,138554573144173),(2013,1058461374173585554),(2014,140201558532283),(2015,8634085149369223168093),(2016,14093884488297558556734),(2019,9372026982006338297924),(2021,990912328840503455),(2022,9298276037814302588996),(2023,71032583247640517277892755),(2024,1013430876934635711),(2025,102265185853589),(2029,837768498012176421),(2030,13208377722364716572713),(2031,990912328102068378),(2034,986394983572717723),(2035,1058450378587398298),(2036,5050909321196418182810300444950690),(2037,14094393464882962882654),(2039,9372026984762365960366),(2040,114856808336475333139079270),(2044,67103500542408131735937186),(2045,114856808138313647308800092),(2048,8634062630276407222431),(2050,999919527357079706),(2051,1139532216458059970),(2052,102816351060133),(2054,1144046259231162536),(2055,14462747292383817719863),(2056,1148549312391004318),(2057,1135006073419169829),(2059,1144037463138140328),(2062,855786745484402851),(2063,102816485245076),(2066,7527127368818981363868),(2068,66196289538246061134823594),(2069,8191340772507579359426),(2072,132504977023134),(2073,94905288791508336031121434),(2075,8265096208206829166646),(2077,8781713157804248031390),(2078,15704498285),(2079,8892344074404938457247),(2080,66527701794852),(2082,71939794188732401953521810),(2083,71938096822548198619160739),(2084,9408902456310104449197),(2086,9298239979326844903516),(2087,1148549312391266462),(2089,115460902113240587350884446),(2090,106665380110490)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438119 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250a4f1c72f0025 0x3ac0cd45198a32 0x13e41db8f8314b3 0x1be44368a430e16) (w 0xd435684331f6e 0x1ccc1158e9e876f 0x17f428c89e3076e 0xede4a180130e7e)) (q (w 0x203228cc3210e71 0x169461345fd87be 0x2b361da88d6901b 0x2b8601a80330d71) (w 0x3cea57bc59d11b5 0x2b9444c4b0787ea 0x1cca58ac8eb119e 0x1ab43578b179d3e))) (q (q (w 0x13da4f1c01313c6 0xd400483db01a6 0x2cee5c2871a963b 0x2d4e49d8671127d) (w 0x104c0e183470469 0x184c36386c507d2 0x2e7449e893f0c22 0x21cc42c886d0ece)) (q (w 0x18dc38a43478df2 0x132448183470827 0x26d47b281e10cde 0x10cc0cd4347834a) (w 0x1ccc57083471d3a 0xedc0098cd50e5e 0x4e39f85ff13c6 0xf921a3c02707c9)))) (q (q (q (w 0x4c4a043b78866 0x13bc77a84f68027 0x1cd6570873493c7 0x2d8e5f18ed90e65) (w 0x2d9648d86831245 0x24020bdc17b1289 0x211c25248f991f2 0x147451c84af07fa)) (q (w 0xabc58143fd88f6 0xdac61088211406 0x250c49e892502f6 0x17d41fe893b122a) (w 0x211e5b180130bee 0x35ca5bcc36b1f0d 0x2525bdc011060e 0x211c4818b9f8576))) (q (q (w 0x211e00985f716c6 0x2f462e7868d135d 0x3da45e88385135d 0x2f465ee88bd0b3a) (w 0x2545ebc2bb0025 0xbcc59b4c179206 0x249446b8255184f 0x24542ce85f7117a)) (q (w 0x240c00985f50576 0x2fe469d8bd09867 0x298c52189cd111e 0x34b43de87c10f7e) (w 0x22841838b7b06d2 0xb1449c88bd11da 0x2a6c2fb80950552 0x4c4238c3307fa))))) (q (q (q (q (w 0x4c2fa89151206 0x211c54d89451286 0xff628d82a99276 0xff61fe8ab11289) (w 0x245449286471c61 0x2c0a423c93f1272 0x3e7c4884b7b9672 0x30ce1ce894497a3)) (q (w 0xdac4914c37927e 0x27402d4c67926a 0x147425784a098db 0x1fc0064c7388f6) (w 0x218c338896e9903 0xaa428d89449907 0x3226206866c990b 0x2df2649cdb112e9))) (q (q (w 0x24541798aff95fe 0x66c27c892511ae 0x2c5c219842d0f92 0x1ccc1928323108e) (w 0x3214397893f0c8e 0x250c48182a917ae 0x22f440888ec908f 0x191c2fd8b7d91ae)) (q (w 0x4c2fd8ebd127e 0xff415488471286 0xaa45ba484797ae 0xe5421d4c858026) (w 0x28e408889ba995f 0x14741bc83af0b2a 0xff45be8ebc8223 0x32142fd893f0c8e)))) (q (q (q (w 0xde61548bd70026 0x206c4b6882f1fb9 0x95455888fb1d46 0x232c47190130b3a) (w 0x3e8c1bc890f12e6 0x321425985fb0222 0x211c23d8bd70552 0x273c69641118026)) (q (w 0x44449d42a99606 0x236c43288c28223 0x66e7cc819a86f3 0x24e21d7cd430919) (w 0x24942ce89151c66 0x1c5465d86371906 0x218c71943fd8d82 0x1c5465d8637173a))) (q (q (w 0x254c48c881b8d82 0x24fa423c92b12ce 0x17dc49f884707fa 0x4440098c170bf6) (w 0x66a1fec1111626 0x211e3998713170a 0x2424183b709ed 0x2df655b81109377)) (q (w 0xeec55d84811639 0x211c38182c50036 0x32ec74e8433085a 0x1ccc3978ac119aa) (w 0x18041fe81110026 0x1644dd43bb96fa 0x180631c88dc87fb 0xeea423c36b075d)))))) (q (q (q (q (q (w 0x44465b80130586 0xaec16190168027 0xeee2ce88468223 0x22602680ed0111) (w 0x3fec179806b14f9 0x211e15388df1156 0x256c4a9857912b9 0x2df65b181108af3)) (q (w 0x235449788651175 0x22541798ada97af 0x222c62681851166 0x22043d987bf06f2) (w 0x3af41538847150e 0x236440888c086f3 0x3dbc28790370c8e 0x3af45eb83791e2a))) (q (q (w 0x2df415d82c3058a 0x44439983011562 0x2cdc45e43799286 0x235c61388bc908f) (w 0x24ec481859d122a 0x323415d82c3054e 0x2b6e1bc8925055e 0x2cde19b84590071)) (q (w 0x24941798aff1579 0x66c27c82bb11ae 0x2c5c219842d0f92 0x25145f4872f0646) (w 0x15b449f839d0c8e 0xcdc2168b168337 0x30cc5f4872f0646 0xde456d819b127e)))) (q (q (q (w 0x24d20cdc9031276 0x66c4a143798a66 0x14ce07981248337 0x401a3e4cab70335) (w 0xef41fe8a7f200a 0x24c400d84c10e2e 0xb14560842d0866 0x3a7457087150586)) (q (w 0x1f24399872f1626 0x32ec0cd80130e0a 0x3014233419b8336 0x18e471943fd8dca) (w 0x1f24161900c88cf 0x19a20cdc2bb0336 0x2e743eb46e58802 0x24c601f81c68f93))) (q (q (w 0x29fe34381891f09 0x3b9a55ec3e91b3d 0xfa44564ac1806e 0x2b6e2db8c38915b) (w 0x3c420cfc5b3033d 0x48c7c94aff88fe 0x2f5e12a903296fb 0x3d422a0c5290a81)) (q (w 0x127c0ac4c178b4a 0xe2e4dc838a82b3 0x3e32507c267141d 0x147c1674c278b66) (w 0x16260128588859f 0x12523b9c0d10ee5 0x3c9438a44958c96 0x30e62b68e949867))))) (q (q (q (q (w 0x27fa3adc68b0eb5 0x123a641c64b02da 0x26b46588c8580da 0x123a641cc5d1906) (w 0x2502036c06d0a22 0x2c13b4cb18336 0x19c44964ccb8012 0x15845d2803899c7)) (q (w 0x17dc5554cf98abe 0x25443d843d049a 0x250c79883b51a36 0x150c67c89451272) (w 0xed64818279156e 0xbcc0358a7d16c1 0x9544a18f311142 0x1cc410f833c94fb))) (q (q (w 0x335461f80390646 0xb142b0855f14fa 0x243a53ec903124a 0x105420c4aab97a2) (w 0x29cc53c86c51cea 0x250c38a86371036 0x2ce45218859159a 0x224423a8473104a)) (q (w 0x1c8c35a888f111a 0x249449c893f0cf2 0xed453e8903128a 0x24ec658854304f2) (w 0x1b8c20386dc876b 0x10565d18038880f 0x31541da4419927a 0x17d42328aa8876b)))) (q (q (q (w 0x18dc5cd88bc88e7 0x211a239c4730586 0xe423989150586 0x3892239c2f304aa) (w 0x119416184758036 0x11cc49246b58972 0x15642aa8557186e 0x2c4c65883b51286)) (q (w 0x315449d8903076a 0x2bcc1e643b59282 0xabc15343cd9c3a 0x206e15d88d688e7) (w 0x33e45b143b5876a 0x29ce1da8940908f 0x1f8a53cc25b18d5 0x39523f1c3df16da))) (q (q (w 0xc045de4a7d8b6a 0x1446444aa98e4e 0x2d8e1f08634959b 0x1abc0eb87910b6a) (w 0x2db61f082d68f23 0x2f4601985610232 0x36ea61bc0cf1fce 0x1e463c8827501a2)) (q (w 0xe461bc32f186d 0x4ae0958574987f 0xcbc3994c6b8a22 0x59c0d74cb18ac2) (w 0x563aa8759002a 0x59e3368c8913b9 0x16a1bcc3791255 0x3203bc077012e))))))) (q (q (q (q (q (q (w 0x1d564e480979546 0x123412f825d1b71 0xe24eec8030ed6 0x33565d48be31962) (w 0x1c1467cc2c50981 0x33f61ef8fde99f7 0x342638b82c31865 0x350c5724d1b8636)) (q (w 0x347e16188bc95cb 0x7f47a688ed0492 0x1c5c49e88d7136a 0x146c65d87150576) (w 0x24ec49286f714e6 0x1a340a0451b928a 0x6a45d88f6917be 0x41c3ce882f111a))) (q (q (w 0x22f40b582d1030a 0xabc47682530586 0x1b0449d859d124a 0x251428d8ab71286) (w 0x379466242d19272 0xb4440d4cbb930e 0x2ce47ee8d1e85a3 0xabc5b488ed1102)) (q (w 0x157c79889430832 0x1ccc68d8cb1127e 0x24ec168831b19aa 0x23da168c6f714e6) (w 0x237a59cc8f50c72 0x3afc2784cd58c02 0x100c2354d2389ee 0x2bea1dfc3c1077e)))) (q (q (q (w 0x9cc6864a97952e 0x24841b58a6695f7 0x84c1754a679266 0x30ce61987168427) (w 0xcc06781dd05d1 0x5ac12982229a1b 0x88e46688fd16b6 0x9d406882130071)) (q (w 0x9c012866c9a4f 0x239476888e29a6b 0x33d40cd4d3991b6 0xcc01a8b6c8337) (w 0x265c7f3800c96db 0x3a626a1cb6d019e 0x2ee44a24d458afe 0x2aae55589069773))) (q (q (w 0x27240e981c9012d 0x357e2bf8aa2812f 0x1afe01a8d430d7d 0xaf22c4c58917e5) (w 0x2c01c8d73872a 0x2c3a6c1cbeb13be 0x19f40064b0f8d06 0x20945bc4d85977a)) (q (w 0x3247ab8d849b0f 0x367e32c8bf306fe 0x2cc3a480d11b09 0x2ce0eb813b1b3e) (w 0xe422e85890db5 0x35ca3a4cce51a86 0x15fc3358aa307a2 0x117437186db0496))))) (q (q (q (q (w 0x1d2404d8b590072 0xb141578ce5132e 0xe2335c2d11c26 0x1bcc67287e31a86) (w 0x4ee09d8f0d0de2 0xe5409e818b0055 0x7c2bf8aa30b2a 0x22e20c5c45d1936)) (q (w 0x2464474891b0492 0x24ec587893c8493 0xe0449282230492 0x3408f82bd11ae) (w 0x325c6c182e504e6 0x2d6401c818b0c6e 0xb1467289970136 0x19ac157813b173a))) (q (q (w 0x146c1688e130586 0x15fc19d85948277 0x92446942238496 0x251415ecd870493) (w 0xb3c382466b924a 0x6fc17286f309de 0x24f4335883d0c26 0x19bc1118c050c6e)) (q (w 0x10cc22e82c914ce 0x1afc01c8699173a 0x4ec16182af19ca 0xb3e28d82d11c26) (w 0x184a335cc1f15a9 0x2e7415e883d0c7a 0x6fc4928945057b 0x4f4015893d0cd6)))) (q (q (q (w 0x1b4c00f8dcb067a 0x10cc34c82cf0d96 0x339435f803908ba 0x19bc16182af14ce) (w 0xb4470982c90276 0x1634382413b8a36 0xb3e12286e30266 0x24f449d8a9716f1)) (q (w 0x6fc116458d8492 0x37342c682bd02fa 0xb3c0598945127a 0x24944a18397048a) (w 0xb0c01b8e13055e 0x2ce28d813b05a2 0x2de44108a031605 0x1a6c4a282498492))) (q (q (w 0xabc49280b30cde 0x384c09d82c31286 0x1652059c51b05a2 0x1b8c12583390afe) (w 0x92209dc45d0aaa 0x4ea124c9451b9e 0x92434c85890316 0x299c01c8ce5124a)) (q (w 0xc6418a83170586 0xb4470982c90166 0x1bdc1da82bb0a36 0x4ee13a87a08167) (w 0x84a0c5c25318d1 0x61452f42499a42 0x169430942bd84a6 0xce608a8596859f)))))) (q (q (q (q (q (w 0x12e416182c508e9 0x1ad42aa8c8c876b 0x2cc28d82c50bea 0x147c74c40b385a2) (w 0x2d9448c44758052 0xb442ab819a8a37 0x10dc2f140b38166 0x10bc2ef419b8bc2)) (q (w 0x3a6c2ef42d18866 0x5547b645898bc6 0x40a22c6c5e70132 0x19ae2f0819d02aa) (w 0x3fa235acce912b9 0x27243be46bf8d76 0x1aac01c46cb8166 0x25c17246d38132))) (q (q (w 0x26cc006858d0d76 0x65c2f146f78166 0x8a435d47498be2 0x397a3d0c5e30bbe) (w 0x39443af47e39a86 0x209c458475f9392 0x24d449188e5119a 0x234c67684669247)) (q (w 0x119e46c88df11aa 0xd4240811f09dd 0x8c448d4a5f806e 0x4024332823c8463) (w 0x2a8c1a9874905ca 0x1bd23a4c0970e2e 0xe43a48a679366 0x13bc27880cf0ebe)))) (q (q (q (w 0x2ef44db47498166 0x1bda4dbc7491392 0x1d2424089c90726 0x89417246f7936e) (w 0x17bc3358a978d76 0x12044db800d0dee 0x272405987490de6 0x17c471585e68def)) (q (w 0x10cc168842f033e 0x2f1c0cd4749806e 0x24541b58924936f 0x10a42f34aa39f12) (w 0x734015840f085a 0x26cc1bd8bc705ca 0x26da56ac7170cca 0x13cc0648ad50bde))) (q (q (w 0x1d7c52f800d0e92 0x2cc4e486cb0dee 0x342456687e289e7 0x3562365c4f30166) (w 0xb0c7c48e4306d6 0x2b7c48a8881104a 0xe3473c893d1f42 0x1c2a37bcfb70f42)) (q (w 0x1d2673c8fa11546 0x38a437b85f10bde 0x3edc27c800d0902 0x2cc684899709e6) (w 0x13947be46f78d96 0x19ac35d822505da 0x16323afc2730166 0x1d7c2f78393152e))))) (q (q (q (q (w 0x1b2c37b800b04e6 0x1b2e27980b3132e 0x263237bc77d0165 0x34756875f8722) (w 0x263637b80b31372 0x1bd252fc38f1df1 0x263413982e709ca 0x265c37b84f30d96)) (q (w 0x26e451d44f39a12 0x1f8c5f9800d0192 0xd4c00646cb932e 0x13bc27880cf0b12) (w 0x91435084068def 0x34342c48039071a 0x3424086f700a2 0x265c05985e90d96))) (q (q (w 0x33c17346a1956e 0x9cc4f680390d97 0x1a8605985e90d42 0x177c1c88bc70019) (w 0x1df4350869f0336 0x13cc4cb80b30bd2 0x1a862418cbe89e7 0x1f8e3088d7f0e49)) (q (w 0x263633986390b3e 0x178251dc22b0d75 0x16262c48a6d13ee 0x2b1a4fbc57b09e5) (w 0x2f0c0064845908a 0x1a864dc86a10dea 0x30041ef8acd09dd 0x1a844fb4a978166)))) (q (q (q (w 0x10bc7f446a189e6 0x2b1e0e682ea9547 0x67a566c273136a 0x2b320cfc433085e) (w 0x9cc37a871709ca 0xb847314ad58d42 0x38a427784f700a2 0x1aa44f94b0f84e6)) (q (w 0x1d267db874896cb 0x64c27784f914be 0x3ac4059819b05a2 0x176421d4a5f9d5a) (w 0x2cc2f88b0f0bb6 0x167c33987e28bb3 0xf143a48f150fa6 0x17c42f78e790bb2))) (q (q (w 0x3ac454b8fb714be 0x27dc18080b31c52 0x17662798ad50d42 0x119a2edc3df16c9) (w 0x167c33987250316 0x3e8478a87d3206e 0x26120c5ce790e92 0x2abc2168ef906ba)) (q (w 0x64c15d818b071e 0x11bc01b80350336 0x62a233c0b30bb6 0x119c2f885ef0576) (w 0xc542ec846f0bb6 0xc0405986a115aa 0x22f20c5c9f709e6 0x2fac38a44679ac6)))))))) (q (q (q (q (q (q (q (w 0x16bc01b85d9967a 0x2cc2d985b1001a 0x2cf23f1c9f70316 0x1f8c028898583ba) (w 0x16cc2d7800d1392 0x27dc01b818b0b62 0xc642c4418b8166 0x13cc05985e90fc7)) (q (w 0xcd437149f78316 0x1a7c55785df1e56 0x2c4f689f7006a 0x62c2f484f30d42) (w 0x21144e444f38166 0xdc4c246a181a2 0x1df44e486a100a2 0x13cc37785b30b5e))) (q (q (w 0x62e059818b156e 0xf8401c86ab10c1 0x2db467044f3801a 0x211437084f2908b) (w 0x62c58984751a8a 0x2ef223ac9b90166 0x13ce05984750fc6 0x1b4c23a83191779)) (q (w 0x2c27985ef0726 0x11d60598475000e 0x5e2279c9db1171 0xb5c332823d0586) (w 0x3437b83530afe 0x26e43d08e290d42 0x11d40c58b130166 0x72410e82e88da7)))) (q (q (q (w 0x13c41a9857f0d7e 0x5e4589866509ee 0x1a8400685f11c52 0x8f401c80cf0faa) (w 0x1a840bc800d1abe 0x1b4c33285f11c52 0x62c58984750166 0x390c118421d9372)) (q (w 0x9cc7be80b28463 0x179c51d82e48d7f 0x1b4e139814f02a2 0x1b8638284b90725) (w 0x1aec2c647e38f42 0x2c00380330632 0x1b4c0ed458d84e6 0x1f8c2f783930b1a))) (q (q (w 0x2cc23a821d0016 0x196c317421d8316 0x357c370447583a2 0x17a434a885308ea) (w 0x2ae42c387048da7 0x2d6211fc5e9047e 0x8fc01c83190226 0x3437b8d5f0496)) (q (w 0x1b4c2f489b90d42 0x44e059818b043a 0x178c11fc15505d5 0x33c38284b90726) (w 0x2c13989ed0072 0x2cc10e85e90226 0x15fc27741138316 0xf7c35485fd1372))))) (q (q (q (q (w 0x5ac45c421d8bb6 0xf04161801a8b0f 0xdfc369c2c50972 0xe441ad85df085a) (w 0x13dc28f80d1001a 0x26e405982d109de 0xc542198aa286ff 0x34068899709ee)) (q (w 0xdfc332801f0ebe 0x87401b8b131372 0xdfe059818b0226 0x115401546bf8d7e) (w 0xb9c0e680c909da 0x1152370c27305ca 0x324015845587a2 0xcd410082eb0afe))) (q (q (w 0x12e41bd8665136e 0x66c382814f02aa 0xdee139800b0166 0x2b1a370ca310dc1) (w 0x1396139857f09ca 0x8040af82310efd 0x165409e802b039a 0x10f41f8822f03da)) (q (w 0x306c36286c701d2 0x22444128a4310b2 0x2a7c392888f111a 0x24fc4918cd30ada) (w 0xaec3328fb71286 0xc0416284e508aa 0x17bc77686650dc2 0x1afc23782c306f6)))) (q (q (q (w 0x2c4c264837f0016 0x2cc0c58113043a 0x117411186e2843b 0x44c10e85e90d3e) (w 0x31b2089c18b0166 0x148c15d82c5011a 0x3444cb89c9062a 0x1df2046c035001a)) (q (w 0x1bc4377808d0d42 0x44c2d785b30b62 0x1782046c18b0166 0x922089c21f0436) (w 0x75c31a84eb07c2 0xe4c61d418b8d56 0xbb42c4822b0bde 0x177a10ec03903a6))) (q (q (w 0x1c12111c4350872 0x44c2b4833d0b06 0x23411185890072 0x13ac17442498166) (w 0xdee18b8f0b06b6 0x8bc4a28a4f1279 0x103c2c2833d127e 0xd4c27a80c90056)) (q (w 0x7c7db854306f6 0xe418b82490cca 0x15fc059808d0aaa 0xe4c785813a86f7) (w 0xc5c11e837b001a 0x17bc04685550072 0x17c471481790cca 0x15a20bcc0b30492)))))) (q (q (q (q (q (w 0x1f540d1423d8ebe 0x3442b48c151426 0x2340bc823d001a 0x924332801f0be2) (w 0x5e60598c0b0166 0x3410e823f1425 0x1bcc240848309d2 0x5e604680b302f2)) (q (w 0x2b3421a8fe90445 0xc5c27180391fde 0x5e46848717062a 0xe20bcc08d0166) (w 0x8f605985550316 0x68a11fc2230ad1 0x62c2f88a13170e 0x8f411f818b0072))) (q (q (w 0x8f6059808d02f2 0x62c11e85db0071 0x62e0bc808d0166 0x2cc2aa821d1371) (w 0x87627484810de6 0x87400685db0ad1 0x5e40c584810906 0x24fa0bcc08d0166)) (q (w 0x24f45aa818b8ce6 0xcf40fb81dc843b 0x48c08b80331af6 0x19aa11ec08d02f2) (w 0x2c139858d1a02 0x8f401980350d76 0x2340bc81230166 0x290c5438942847b)))) (q (q (q (w 0x24fc4a28723111a 0x18b433784f90a86 0x342468380511912 0x2340bc85590246) (w 0x2fea028c23d07c2 0x3f9c028800d04ea 0x5e409180cf047a 0x8f47f389b9011a)) (q (w 0x2340bc80cf0246 0x2ae42c2813280a3 0x15a41118c2b048a 0x23402885e90446) (w 0x33e450441798166 0x2c0d185e3071a 0x9cc5fd423d8bd2 0xb0c5c3823d1362))) (q (q (w 0x2342ac80cf0246 0x2cc02881790066 0x1443798bfa80a3 0x32028c08d02f2) (w 0x2cc2d985b11a4e 0x5e6028808d0aaa 0x179411ec2c30345 0x15a460a84350872)) (q (w 0x2cc02885b3011a 0x17643a4423f82f2 0x345ff84f90576 0x16cc2d8808d182a) (w 0x17c40bc80510b5e 0x8fe059823f0bde 0x1bc411f83150e95 0x2cc02885b30b62))))) (q (q (q (q (w 0x13040d18f08847f 0x1c141628569182a 0x16cc04681790586 0x2cc11f85e900a2) (w 0x48c4d84179855e 0x16c42d98179019e 0x146059808d00a2 0x294a046c32d1dc5)) (q (w 0x5e6359800d071a 0xc6c67a8e151111 0x14465880510166 0x13bc0778b1c847f) (w 0x1aac31a424989ee 0xdfe2b08e0a86f7 0xdcc25982bb1e7d 0x282c3624455858a))) (q (q (w 0x236c240c44b16de 0x2a62272c95f12a6 0x2d0446b882f14c6 0x1396272891889d3) (w 0x13a454c8a0b1ec1 0x3edc45e84e511ae 0x13964a1893f173a 0x115415d82771a36)) (q (w 0x345f487310cde 0x211c1bf80390646 0x1054161847b0dea 0x3ae220ac37f055e) (w 0x157c00683db19ea 0x10561bf847b082a 0xe422ac55f1495 0x1c0c25344e99746)))) (q (q (q (w 0x15fc332801e8aff 0x12cc272457f88f6 0x19bc2c1c57f0e0a 0xc8c2ab87310586) (w 0x2442380391a46 0x32dc0278d1110e2 0x105437a805709d2 0x26ea2c2c47b06fe)) (q (w 0x157c65a872f0a4a 0x105402b84e90b0a 0x105623d86f506fe 0x2e8c01c855f1d4d) (w 0x160c6fa808689d3 0x1cc4161866f043e 0x211c162832317d2 0x32dc134826f000e))) (q (q (w 0x1054274847b0dea 0x10cc75c426f86fe 0xe42af84e98e5e 0x1054003827304de) (w 0x9be1bf847b0dea 0x12bc2ab8d9b17d1 0x21fc13744158a3a 0x139615d84e48b07)) (q (w 0x12cc1df8e670afd 0x19bc10f8e4b09ca 0xc8c16187310036 0xdfc16282af0072) (w 0x9bc65b8415108e 0x33d427444158b06 0xdfc23d84150abe 0xe45d18a6a882b))))))) (q (q (q (q (q (q (w 0x9be20a826f06fe 0x19bc35682c30551 0x2ac4399872f0602 0x9be137855f19ea) (w 0x38241bfc37f0071 0x157c537441584de 0x9be137841509cb 0x387c0438359068d)) (q (w 0x18d21a3c47b0952 0x34a43188d291c5a 0x1bc42da8f36882b 0x11ec271884d0936) (w 0x72c11d822c8937 0x12846948e8689d3 0xe406884548aff 0x11563c88119001a))) (q (q (w 0x16022c1c03517a1 0xe42da855f0d5a 0x160c3c8847b08aa 0x13dc2da8fe488ab) (w 0x157c35683df0b02 0x21544fe458188f6 0x18dc70045839c6a 0x1e42da800c8b0b)) (q (w 0x11ec25084a7109a 0x163660183be80f3 0x294a2eccb3f11a5 0x46c69184f706a6) (w 0x7e417545db8e72 0x3aca335c267203e 0x278c1f28d23004e 0x1aee7048efe8d43)))) (q (q (q (w 0x6e2335c07f0cd5 0x18e452641b98646 0x256c5a289208d7f 0x21b4521870b12e6) (w 0x2d3c4bb46e18df2 0x1b8448f895912e2 0x1b8627c85271f6e 0x238237bce1b1209)) (q (w 0x25dc464890d10ca 0x1d2e1918ee28e93 0x1ccc3afc11b0071 0x167c30847e389ca) (w 0x21cc3b388591916 0xbcc5a4484590da 0x25dc48688e10896 0x1be448f895912e2))) (q (q (w 0x25b2422cfb7108a 0x1f8a43fc9731c3a 0x1aec23d84f10e96 0x1f8c293837c8fc7) (w 0xdf635d8b9304de 0x6c612381b10401 0x1d7a2edc0350bb5 0x11ec4c984f10e96)) (q (w 0x1d2c74f47e38fa2 0x1f442d78f050bfa 0x1aec3f188898d4e 0x334691437d86fa) (w 0x724489802a8d77 0xd6c27583d505d2 0x35c77241c988f6 0x157c1cb81c90dea))))) (q (q (q (q (w 0x9bc2ab847b06fa 0x18dc6f940d79dfe 0xd74137837d0e36 0x35c1ae8f5f01ae) (w 0x2df4137837d173a 0x128405884c681af 0x9bc2ab847b1b46 0xd4480e85b88393)) (q (w 0x35c3788eff0392 0x150c370837d16fa 0x250a06bc26f0aae 0x240c4368a431c5e) (w 0x32dc7db82710df2 0xdf42ab847b0106 0x30920e4c0d704de 0x3d247e680591676))) (q (q (w 0xdf413781c906ba 0x150c13786e101ae 0x3ef417240d78aae 0x726139803903a6) (w 0xe43528245080d 0xdf413781d38e7e 0x35c2ab85610abe 0x9c673586f881af)) (q (w 0x1be45ca866f1ba1 0x13bc1e2837d1f6e 0x35c65b873708f6 0x1ce4337884486a3) (w 0xf14137808306a2 0x11ec27780371732 0x35c65b83230e6e 0xe41e8902486a3)))) (q (q (q (w 0x33c08f800d04e6 0x16e618d89c90192 0x251c5218e8b1285 0x3edc37c884510da) (w 0xf1413780831206 0x13c41a88cb70b72 0xdf406b847b09de 0x11ec06b84ef1a52)) (q (w 0x46c790872e8b73 0x11ec06b84f10e66 0xcfa1a8c5b906a2 0x33d22dcc52709f2) (w 0x2b9c1fe46e181ae 0x2c8a39fc24b1286 0x1cfc19f47e3887a 0x35c0098f0509f2))) (q (q (w 0x149429386e106fa 0x19c42c1435186a2 0x32dc4bb884712e2 0x247c4b5895912c6) (w 0xdf4137847b06a2 0x2b844f0435181ae 0x1b86548872e8b07 0xdf439a8cf51086)) (q (w 0x35c23d851d09de 0x12c44d3435186a2 0x1cfe3518b168963 0x3aac1a848458e5e) (w 0xdf449d40d781ae 0x211e3c8803886a3 0x235a464c5610abe 0x21b4521893f14d2)))))) (q (q (q (q (q (w 0x1be465b89431206 0x23fa489c0d71192 0x247e48e88d314d2 0xe1468c82b91141) (w 0x24fc2258d330742 0x21b4521835d1272 0x21cc3f68875103a 0x18c2491c9430df2)) (q (w 0x138438581cb0c6e 0x248c04184f91e0a 0x21b4521847b1206 0x250c35789130df2) (w 0x80c06b8791196e 0x150c2ab826f06a2 0x15842af8039122a 0xdf42b0855f03a6))) (q (q (w 0x9bc4a0826f0aae 0x1abc191873883a7 0x1ce60e980d706a3 0x1152489c70b12c9) (w 0x35c22ac31b177a 0xe54236885a9247 0x264c1ef82490a4a 0x74c06b837d08f6)) (q (w 0x1ce450a803888db 0x216e491846d03a6 0x21cc42c844b1705 0x19bc49c893f0df2) (w 0x21b45218943123e 0x248c65b885b0df2 0x247e23d8d2490b7 0x1ab41ef89f30b01)))) (q (q (q (w 0x99c18d8f0c8b03 0x35c0e981950052 0x40ac041492390b6 0x11ec29389479ca2) (w 0x35c0e9885b1286 0x13e44a3498584de 0x26144b0847b16ba 0xdf406b81d310b6)) (q (w 0x2dc4041437d84de 0x19ec3b2494786ba 0x34f432386c5040e 0x290c48189390896) (w 0x1be4439885910da 0x251c7004997927e 0xdf44cb891d0c8e 0x11ec37c886d14c6))) (q (q (w 0x11b44c2803901f2 0x216c13789230e72 0xdf606b81d31536 0xfac03f8d610521) (w 0xf7c124800d0c62 0x926668847b006e 0x264c82781d30e5d 0xdf423d851d01ae)) (q (w 0xfac019806287d7 0x264c27783d908d2 0xdf423d80d70a3a 0x74c06b8a9b03a6) (w 0x35e1a8803880c7 0x18e13780631281 0x136436381eb1b51 0x37ec6d141d38ce2))))) (q (q (q (q (w 0x2d9c1bec47b0942 0x157c5d3803887d7 0xddc1be446d8ac2 0x34145bb4739804e) (w 0x248e2ff8e1690b7 0x248c37a82ab04ed 0xf941a9800b10b6 0x368c25a8e1f068e)) (q (w 0x11b4137847b0942 0x157c031873908d6 0xd1e5ce8f9484ef 0xe9c5c28c270e36) (w 0x3d2400684a5184a 0x9dc1ae837302b2 0x9de236806308f6 0x1ce64bc8f4111c5))) (q (q (w 0x1d7417a82f911a1 0x2c8460d86f70a2a 0xdbc3ec87dd0e72 0x21b452187d7068a) (w 0xa9c7db86f91f2a 0x166c19181a1090e 0x32dc585839b0dea 0x13c02583e507ce)) (q (w 0x157c23d8da31c3e 0x18c01d8009000e 0x32dc6cb8f948097 0x12c1ae8f4900ae) (w 0x12e236847b04ee 0x259202bc38d06b5 0x16cc2f041a19fe2 0x9de2f9819702f2)))) (q (q (q (w 0xbe61fa83ef0ae5 0xca21a2c3531859 0x340bc820107aa 0x9a4147821b0442) (w 0x9dc3be86f5075a 0x5e6031826f08f6 0xd64100c28d0de9 0x9a40ad428d88f6)) (q (w 0xa34120800d208e 0xd14491832308f6 0x368c70f8eaf02f2 0x12c244846d0942) (w 0x1994137847b00c6 0x365c736415b996e 0x56400682690522 0x18c025815b06e6))) (q (q (w 0x11b465b8fb708f6 0x5e6780871a82b7 0x3d24063802b1f2a 0x1fc6cb835d06ee) (w 0x12c0ad826b1c1a 0x157c01c806308f6 0x1df402b404b8ac2 0x56e3be8ac480af)) (q (w 0x1bd2025c5b90095 0x1df402b828d9e4e 0x290c3858f8e80af 0xba2147cfb714c6) (w 0x12846d184b51a06 0x894031872d08f6 0xac443f43298096 0x1d9c5218fb70c22))))))))) (q (q (q (q (q (q (q (q (w 0xac420d8abc8563 0xd041b787d90fe2 0x290c4e681a10b9e 0x3e54436887307ea) (w 0xac65ce833f0df2 0xe6c24384c90652 0x1acc0318cb70cde 0x72415843298096)) (q (w 0x13241948373001a 0x15842af839b090e 0x1acc0318cb70cde 0x4ec15843298096) (w 0xe6c24384c90652 0x18c65b872d0cde 0x4ee02582250d66 0x132415884e305d1))) (q (q (w 0x4ec65b839b090e 0x894031872d0cde 0x248a09dc04b0d66 0x1cb441c42b1856e) (w 0x4ec0258741043e 0x54c0e485d6843f 0x16400682690dea 0x13e41478a3680b3)) (q (w 0xdcc65c805909ea 0x1acc09d821f06ba 0x32dc2b0855f08f6 0x2af2025c0630096) (w 0xe202cc94f13f2 0x25042b0855f0096 0x2e040bc404b84de 0x4ee38d8b850cd2)))) (q (q (q (w 0x10bc6138cb7068d 0xd747fc8b991522 0x13bc4e4806306fa 0x11ec02584f10192) (w 0x18444f48c1a82a7 0xf140df861482f3 0x21b427b876705d2 0xe437c832f019e)) (q (w 0x2347db847b12da 0x149c5ca86b10cde 0x13e4569804b02a6 0x87e0a985271f6e) (w 0xd041b78d170fb1 0x110c22489cd1502 0x1bf45268e0510e6 0x25cc4ad89650ce2))) (q (q (w 0x121c5698fb712da 0x3edc27c80630736 0x87c0a9828f8a4e 0x25b4702897282a7) (w 0xca619786ca843f 0xf145b489e913d5 0x33c27884f709f2 0x2e5433786b10072)) (q (w 0x25dc4b8847b011a 0x1644f5433f84de 0x2da471f8883107e 0x20941f543598b3e) (w 0xf1406489eb107a 0x13e427784f11392 0x2154362844306b2 0xcfc4b186711c6a))))) (q (q (q (q (w 0x167c31c8cb712ee 0x54c4b5897112b2 0x9bc23d84870992 0x54e02580630736) (w 0x16c45ca81191db5 0x11ec04686f50b66 0x7243aa411984ce 0x13bc6d186b707a2)) (q (w 0x72623d84f1019e 0x2e5204bc0971b81 0x25c08f83d1876e 0x13c406781c90052) (w 0x54c133847b09de 0xcb40a540978096 0x2e5421682b0823f 0xe41c5800d06ae))) (q (q (w 0x12c08c806312fa 0x3c1408f832904de 0x4660a98267012e 0x47e13381cd1b25) (w 0x47c08c80d10cd5 0x25e0a980971e0a 0xdcc23d83d109dd 0x407a068c06306ee)) (q (w 0x3edc068849f1cda 0x365c0258097196e 0x25e23d815304ce 0xf140bc81ed1b31) (w 0xd6427c851509de 0x1b1c3628cc30886 0x258c3388e3510aa 0x132465b8977067e)))) (q (q (q (w 0x12c031839b090e 0x99c6cb82790592 0x18e44ac847b02a6 0x9bc04b896b12e2) (w 0x11ec30c891e812f 0x466031804b01a3 0xf941db842f184d 0x16e408c411f8016)) (q (w 0x10bc1a98d228233 0x9bc08c89408297 0x54e2cd8f948233 0x199400f835d0bbe) (w 0x2e642178cb71522 0x11ec02584ef0232 0x32dc08c835d068e 0x176c0a98aae8393))) (q (q (w 0x199400f835d08f6 0x46465b804b0e96 0x4004399415380c6 0x11ec0a986b10072) (w 0x54e025874b0232 0x3edc10f8b271641 0x72427c8153173a 0x4641ae8097196e)) (q (w 0x32dc5938e6882a7 0x25ac4b8859f0c72 0x9bc08c835d02a6 0x33402b4119812e) (w 0x1ac458b405789ee 0x7263a581538e5e 0x160c421421f8096 0x12c158c47b09e2)))))) (q (q (q (q (q (w 0x87e10f828f012e 0x348c350875f0541 0x1d2c35885b10bba 0x4ea147c51908f6) (w 0x149c27884ef15ae 0x13ba09dc15908f6 0xadc0d143298dc2 0x3ae401c80071e0e)) (q (w 0xa32196c47b00c6 0x13dc19680cd0efa 0x6cc0d1428d88f6 0x3c1c7a183c1044e) (w 0x139c5cc811f0296 0xca424c828d1d5e 0x7c0ac837308f6 0xddc09d874b0cca))) (q (q (w 0xa3c37a411f80c6 0x47e23d811f04ca 0xddc09d835d068d 0x12c04b8119023e) (w 0x8020acc063043e 0x11ec7068da30efa 0x18441e280568367 0x19bc358883f0072)) (q (w 0x13e45b4872f1106 0x3edc3a5859f0366 0x25c423d8cb712ee 0x18c025815912d6) (w 0x2e2202bc11904de 0x18e44bb83590886 0x19c415884f90a4e 0x121c264805712c6)))) (q (q (q (w 0x25c402580630736 0x25c0ac896b12b2 0x514277405784de 0x38fc61084f91042) (w 0x258c31c89770ce2 0xddc08f8b9d0276 0x25ac4b8805706ba 0x12c04b811902b2)) (q (w 0x12e031826f08f6 0x36547e940579b16 0x28e425684a300ae 0x12c2ab851d00c6) (w 0x11642c7405788f6 0x12b427780571732 0x11ec025851d0aae 0x15e632804b80c6))) (q (q (w 0x15842af88470095 0x9dc0ab83ac812f 0x387c02783e1001a 0x11ec2508da3137a) (w 0x1a9c2d7806304de 0x59c81d41198096 0x46208fc00d004a 0x3eea08cceff012e)) (q (w 0x47c1be413b9c1a 0x128425a8da31a06 0x6c4116411f88f6 0x72c30f823b0646) (w 0x1f4027802b0dea 0x15842af8923023e 0x128425a826f00ae 0x3abc1ec83e100c6))))) (q (q (q (q (w 0x11ec6d18e1f068a 0x12c3578119012e 0xf84822407d9dfe 0x9c01288610cda) (w 0x16dc1348190823f 0x248c01c800d0396 0x157c025806304de 0x3abc1a2802b0ac2)) (q (w 0x368c70f83e107b2 0x1f424487411c1a 0x12c031847b0232 0x16dc03c407d812e) (w 0x12d477f86af109a 0x213203cc04b00c6 0x25e357849b0b6e 0x30bc04b81b90771))) (q (q (w 0x16bc72589230556 0x3bfc35781cb109a 0x11ac782804b00c6 0x9bc2af807d0a4a) (w 0x34403cc07d00f2 0x1e44069407d80c6 0x4ec03e40978066 0x1e4025847b1ca2)) (q (w 0x3461a8804a80fb 0x12c069c581187d 0x4ee3a489708233 0x51601a83df1d71) (w 0x25020acc9171285 0x34406984f9209a 0x12c03c807d0a4e 0x1e4408c40d384de)))) (q (q (q (w 0x2ba41dc41198096 0x341cc826902e6 0x25920b3cf05151a 0x191c489417394ee) (w 0x5ce0b98a7712c2 0x9a40e781b702b9 0x248c00681750b6e 0x5ca0aec67d077a)) (q (w 0x21b44398a43139a 0x205438541738df2 0x25dc4b186470b3a 0x5741c0817312e2) (w 0x51423581670cde 0x9bc23d81190026 0x149c2928f0509f2 0x12c03c807d1112))) (q (q (w 0x46603180d312fa 0x11ec3c885810ee5 0x11ac1cc892282bb 0x59c356824882cf) (w 0x1fc0ae8f01056e 0x25f408c800904d6 0x3c14292888901a6 0x18c137807900fa)) (q (w 0xea40ad40798096 0x1a9c04c8eff001a 0x9c203ec5610abe 0x9c40d040d38c8e) (w 0x46637c886d1486 0x25dc4b18f791c01 0x4640adc8e1121a 0x1abc006903b0c6e))))))) (q (q (q (q (q (q (w 0x23242b0855f1dfe 0x18c1b9807d00ae 0x9bc025807906ba 0x1624689809880fb) (w 0x16bc35389931f96 0x12c23d88890fa2 0x266031837706e6 0x46603e80d70095)) (q (w 0x404a0aec58519a1 0x171c4ea8fdb05e6 0x298c153859d0baa 0x1bec43989cd10da) (w 0x404c54388c682cf 0x16742ea85c702d6 0x59c02e858b09f2 0x27340d0815d0cde))) (q (q (w 0x21b44398a631486 0xac00c813b0df6 0xd7425a85410b1a 0x30f200cc01306ee) (w 0x91c0de413b8c4a 0x61445e416782e2 0x12920b8cebd1116 0x13e40b381738766)) (q (w 0x5f44a1815902e2 0x6840ae866f1762 0x298c52187b1139a 0x11ec37c886d10e6) (w 0xddc09d801306ba 0x25dc323815a82b3 0x9bc00c415b92e2 0x32dc61b807d0132)))) (q (q (q (w 0xdcc08c800d1a1e 0x11ec025806300f2 0x6404381588033 0x343c09d802502b6) (w 0x32dc08c8c37001a 0xdcc1ae804b08f6 0x1e403e809906ee 0x51200cc26f00c6)) (q (w 0x1f400c847b0b02 0xec42ef40198096 0x1cf40ad407d874e 0x41242cd85af0c6e) (w 0x2bfc01584e1109a 0x1e441bb835d0a82 0x642b080390d5e 0x1e402b804b0abe))) (q (q (w 0x1292043c26f00c6 0x26f4426804f00fa 0x1abc031847b0b5e 0x13e2af85610072) (w 0x1f648580d3121d 0x5ca04ccd6f1195 0xdcc27481bd1eba 0x113c45540d386ee)) (q (w 0x2f643bf86470846 0x250c2e885d307f2 0x904069817d209a 0x121c46b816b0132) (w 0x20743d882030736 0x2734436807d10ea 0x7cc0af86f910e6 0xd74138859d1c8e))))) (q (q (q (q (w 0x11ec264859d168e 0x21b452181a114c6 0x1384824407d8df2 0x9c403e86371e0a) (w 0x150c35780070646 0x1be44368a430342 0x9bc043804f02b6 0x158401c879100ae)) (q (w 0x18c025855f0032 0x179a027c07906ba 0x3f2c53685891a26 0x1f442d786a71326) (w 0xddc025847b1112 0x13c068405780c6 0x13c427c904c80fb 0x13c3974087819a))) (q (q (w 0x1ab404380388133 0x11540ad847b0132 0xd7465b804b0032 0x9bc03c804f00ae) (w 0x11ec7dd401980fa 0x18c03c83730032 0x3c04625404f8096 0x2d3203ecf0509c2)) (q (w 0xac625808783fe 0x30bc02d84eb018e 0x1abc151807d15fe 0x13c135807f0072) (w 0x12c23d855f0ac2 0x64031807906ee 0x1f6043866c80b7 0x1fe025805b06a1)))) (q (q (q (w 0x3f3c35682491e09 0xadc00d40878072 0x13c403b84990b1a 0x1fc0438035019a) (w 0x319422a801300fa 0x16c02b804f04d6 0x11ec03c83770032 0x47a009c04b00c6)) (q (w 0x1abc04b800d0b6e 0x264c7288e710066 0x28e465b847b0a3a 0x6602580130aae) (w 0x264c00c80cd01ad 0x4c2ab851d1472 0x2e94009c04b08f6 0x13da025ceff0033))) (q (q (w 0x1cfc009404f8296 0x4e02580190e5e 0x230200cc667125d 0x12e4aa88d916de) (w 0x794221820d0799 0xd9436382cf034e 0x3d8c31c8e4d0d7e 0x1d9c42c89cd09b2)) (q (w 0x1be4436887314c6 0x80c264893f16a6 0x24f449c8e091276 0xc8c7a28013124a) (w 0x382405940579282 0x15e5d1801300ae 0x16e2af85610072 0x2bca031c36b1001)))))) (q (q (q (q (q (w 0x3a7a03bcc5d100a 0x16c0a9407994de 0x1f9c3ca407d80ae 0x35441b281d3070e) (w 0x1b047b186391c9a 0x7e40ee407f9696 0x33346e48856810f 0x3d8c481807f1c9a)) (q (w 0x2494476893d1276 0x21644e680390822 0x21b44398a630f62 0x15c36087350df2) (w 0x33d45398b9d1562 0x1f603e801300b6 0x16c03e8845127d 0x16c399407d80ae))) (q (q (w 0x3a9c02b8039064a 0x68a02bc05b00fa 0xa7c775405b82aa 0x1bec7b9886c80fb) (w 0x25e191873280ff 0x15a04cc0570aae 0x2c4c02b40c79b16 0xcac39940cd9286)) (q (w 0x190c322875c81a3 0x26604c837e81a7 0x155c7c18a590b29 0x10b4219803500ae) (w 0x1c1c3978be31442 0x15c2ab8099019a 0x1b7204cc941018e 0x39c2063c65b10d2)))) (q (q (q (w 0x26402b855706a2 0x26402b85571d4e 0x13943a5837e8133 0x15c2ab80130166) (w 0x15e4a280138132 0x26607f80fd0531 0x233a066c6731c39 0x1dfa06bc8e71d16)) (q (w 0xbec3eb875d1946 0x2b7c5788b0704f6 0x5946508a430b3e 0xa1a07eca631c86) (w 0xef202fc25900be 0x14f208cc38f08a6 0x4c2b4411f881a 0x1bcc1ad413b8aca))) (q (q (w 0x16b43eb41458de2 0x54e1298e108297 0x25444ad84fb1265 0x14040954159899a) (w 0x6ac05282868257 0x26743a887b91cf6 0x29612988211056 0x2b1a0adc6491cc1)) (q (w 0x18e4362415d84e6 0x1e0c05541678896 0x5ce0898ab882e3 0x240a0bac36b1241) (w 0x2ec4924191989a 0x6860d185e48177 0x69e4a280130175 0x250c27f8755126d))))) (q (q (q (q (w 0x250a0d8c93909f2 0x3df20d9c9390f6e 0x12bc6b341b784d2 0x10602085ba8373) (w 0x1bc13e8d690fad 0x1d643a287770082 0x12340fa80e507ee 0x28bc2388dc50e16)) (q (w 0x1a1430840419486 0x3bcc2f1406f8792 0x1c545c2811e8397 0x143c4bd41cf8e2e) (w 0x74477b41d3926a 0x14c425241e5804a 0x80622f8c0e83f3 0x3062101c4b314b9))) (q (q (w 0x17e45d9420d8a86 0x265438d421f849a 0x8ee0c28e90844f 0x1f32120c2f90919) (w 0xa1c14180e503ea 0x9963238bc48493 0x9a651187891b41 0x37b2135cc49077d)) (q (w 0xac03e80f502a2 0x99c6f881fb0a72 0x1f638a8717081a 0x9be01280f51bd9) (w 0xac507804d1e05 0x99c003826f056a 0x9be38a8717081a 0x1f4009852700a1)))) (q (q (q (w 0x1ada03ec71704de 0x9be25084a50816 0x3c6213bc36b1139 0x24ba13ec539092e) (w 0x13fc5c4428d99c6 0x85c393428f8896 0x3943c642178e46 0x5940008de50506)) (q (w 0x53e0a781a28533 0x97c3a183cb18a5 0x36944c3425f84ba 0x1b1c2208bcd1eaa) (w 0x23b2158c25b0d8a 0x93a194c90304b6 0x209c492424f83ee 0xcb645088bd122a))) (q (q (w 0xb4a19fc013126d 0x347410242d38b5e 0x2dfc73f84311426 0x13121a2c5af0d3e) (w 0xd1e2ca859308ca 0xcf21a8c0e90929 0x118c36d43538632 0xfec31643578cb2)) (q (w 0x1a542d786590dbe 0xd6e5538bc486b3 0x321bbc4c70955 0x23b21bec47f08fa) (w 0x288c3938903060e 0xb921bfc6f910d6 0x642b9438b8632 0x22c433988a88033)))))))) (q (q (q (q (q (q (w 0x754355822c8733 0x32520eac039033a 0x7641d2422d8b4e 0x1a4030835e874b) (w 0x11c46e1848d06ce 0x38f453d8dc280c3 0xd9e1298b4286bf 0x235a1d4c54716ad)) (q (w 0x2e1438a43ad98c6 0xede2428f7c8767 0x24721dcc9bf1af5 0x6449443bf9742) (w 0x18d420083e28033 0x10cc31943cd8c5e 0x1c947d343d18c5e 0x220443d8a5b1446))) (q (q (w 0x241c31b8d4087ab 0xaec514896287cb 0xc0418c8a3d07ca 0x2140ac43e58cde) (w 0x13e407b8f990d9a 0x2a7c08a81230236 0x56633786370602 0x226c54c81850149)) (q (w 0xb0c1628ebb116e 0x239c4688a29121a 0x1f0c4e0888a87d7 0xfbe41788370f62) (w 0x16741f787e50ba9 0x18dc74588b287df 0xfbe337863707de 0x28a41f782c31f55)))) (q (q (q (w 0xfac51e866f0c6e 0xc0418c8159054e 0xc7c1f2866f0c6e 0x186c34d86990072) (w 0x56634a865717e6 0xc4634d86990621 0x233416183d51d15 0x259c18088e51022)) (q (w 0x23321eac91111fa 0x96c1ea82b7103e 0x23f42ce83111222 0x18dc180815912ce) (w 0x1a6401c831f0cde 0x56634b86950d36 0x2702188c26705d5 0xc7e1298a990f76))) (q (q (w 0x56632b81591285 0xf562ce85a30319 0xf9633d8f130d89 0x33021f5cd6b0e15) (w 0x170402f828b01d2 0xd421f7c06b1bca 0xfbc4008a8b0dd6 0x1ec4517806b0c96)) (q (w 0x163a1a8c6fd10da 0xfbe3688599022e 0x2a4055803d00e5 0xe4c7958a70807b) (w 0x2a62ae803880e7 0x2b841c9c4390275 0x100639983fb8e62 0x32054c55b0151))))) (q (q (q (q (w 0x151c58f407b80f6 0x55e0ab83b68883 0x47e38b811f0e29 0xede2ba8c470ae5) (w 0x227a0e5c1cb0bbd 0x2a4558427784ee 0x1be44378a928893 0xc42a888ac889f)) (q (w 0x10740e287a70fea 0x234c6a888d4883b 0x8a410d86dc88a7 0x25141838fc08437) (w 0x2c54481893b127a 0x1db4447874f058a 0x11565ce82a70ed6 0x5342ef82291d11))) (q (q (w 0x5363788ccb00e6 0x8a637a84850395 0x1bbc2d98b2d0019 0x72a039c0730452) (w 0x2c2d886f506aa 0x3364766407380e6 0x4941808229928a 0x1a744f78c4f0ac6)) (q (w 0x341c884070cde 0x53460582750396 0x1cc37886f304a2 0x1c1462280af0176) (w 0xc64153822880e7 0x19bc34e89ef189e 0x3d1a0a6c0bb0602 0xeac61885e50b66)))) (q (q (q (w 0xcf4260814d0dc6 0x26d432b8abf00e6 0x3cc07786630a72 0xaec382871514c2) (w 0xd3c37a4073855e 0xef41288e391576 0x1b8c33784371d9a 0xd4c180803908b6)) (q (w 0x6c22a833d0266 0x12fc05d8c4f128a 0x26d455f84f90cc2 0x198c29c8a6101e6) (w 0x33ec32b8b9d0e0a 0x198c29c8abf055e 0x1c5432b80730576 0x53660389d880e7))) (q (q (w 0x3cc114c3250679 0x4ec39b427594c2 0x1cc0a682750072 0x1c5432b8663157e) (w 0x336457240738586 0xa9c46b89251142 0xabc19a82c51866 0x1cc27c82bb0176)) (q (w 0x195c33189b50a72 0x1ce039824d0e2a 0x1c5a0a6c0a90e65 0xcb446b407380e6) (w 0xd56651875c84eb 0x23ac44c882711d1 0x24d21d5c8cf116a 0x182449e445591f2)))))) (q (q (q (q (q (w 0x11c4495445f9276 0x2b2405d44639292 0x209c453446b956e 0x11b648c88db1186) (w 0x9d223fc4f90e2d 0x317c44a4485890e 0xaec16284848913 0x11ac03985f50bee)) (q (w 0x1cc564892480e7 0xf261e48e0280e7 0x25244a98c8711b5 0x114c46f446b914e) (w 0x255431c895688a7 0x1256356904e890b 0x3bf224bc59d1389 0xc1c1b14115822a))) (q (q (w 0x126e1298a3286c7 0x10e435c8225133d 0x34619580d10e62 0x442112ccb7047d) (w 0x32dc009805180a2 0x682088c7170a42 0x352c49e41a1806e 0x127e2cf8b048657)) (q (w 0x120c00480350d75 0x13dc7a18f3e8907 0x1792241c47b0906 0x1d6c39144a393de) (w 0x152423c8d0a896b 0x1d9439d802303c6 0x78e3ec87df0f46 0x1a4225fc1230b11)))) (q (q (q (w 0x3262017c02d005e 0x18b2262c2530b3a 0xea226cc8671bfa 0x34a426c43a989fe) (w 0xc345f0872889b3 0x1c5c206871489c3 0x74e0e9895c89c7 0x139645285471145)) (q (w 0x13a64388c130019 0x1ccc39886af0151 0x15602a809a89d7 0x329a235c46b1255) (w 0x139644e88a509ca 0x22c2075c0eb0749 0x1ac1af44e589ca 0xd7e46b89371142))) (q (q (w 0x2482224cea90891 0x352280c8cb1422 0x2404d4007800e 0x2600480d48137) (w 0x3201dc03b0019 0x14c006404d809a 0x1d603a800c80a7 0x32065c0cb0019)) (q (w 0x1a9c598400d818a 0x3564dc8ff8818b 0x1ba28cc0cb1361 0x4742c1406f8b4a) (w 0x15060398400823b 0x5e21f2c59d07c9 0x5c424741798c0e 0x155e1be86f482e3))))) (q (q (q (w 0xd4637483511af9 0x1bac083455b9666 0x19414341078dce 0x1046e1455f84b2) (w 0x4042ba4041945e 0x36ac67b45618a9a 0x2a45378e708acb 0x59408387528ad3)) (q (w 0x160e0528a988b03 0x32022c2c4b71cc9 0x12bc38245678ace 0x162e2578a088b13) (w 0x15a22c6c50516b9 0x9ec38645699c12 0x298c52187d714a2 0x3946e1458f8b3a))) (q (q (w 0x94c08545939b32 0x1be45228e568b73 0x2a0c3468dbe8b83 0x56c0b685c88b9f) (w 0x4dc11445d38eb2 0x175634e8e7c8453 0x381a2ebc01312f5 0x9740a544bb8976)) (q (w 0xe412286dc8297 0xc9479745db93de 0x27bc6ea85da864b 0x10628280408bb7) (w 0x10be21a842f09dd 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,224854557343762),(3,981874339568910491),(4,981891931754954907),(6,873801142919995547),(9,2089179),(10,7870307809692352212156013556760600),(11,107598382906339412232339474),(12,871582331471180809379819257940),(15,129758010237125),(17,224855228514332),(23,13503521126143666995231),(24,222656339492894),(29,13020446739),(30,693329840980653572514457526280),(32,1878069770197835800),(33,10182981076687983411221),(37,107603032030833776471711840),(38,106663500800149),(39,8634076146023964139674),(40,1144051209583943892),(41,106664641708183),(42,124257028997271),(43,1794174),(44,3320792278522405650501),(45,819750801170038951),(47,1387137824704372755),(48,6896328778060040830614779828912153),(49,544982289659535380),(54,12544222866021097578525),(55,13355929156956256428111),(57,16980582641),(58,873787398689071253),(59,481938492147515469),(60,1148544913472217262),(61,873797844385112213),(62,139104932552885),(63,1080992561818968124),(65,614085967448973810198726082741),(67,1053937981793280162),(68,116558635663509),(69,12483723315),(70,1148544913472184495),(74,1144037462735388731),(75,17114579119),(76,1396146124410331167),(77,107214598766743),(79,36573142359167619555549221),(81,14295916665),(82,107898658781167084682641433),(83,102266125508775),(84,140202833862830),(89,136904634491092),(91,27505866598602031528951835),(93,14631469139),(98,1148547663124029642),(99,8892402629447505428653),(101,873801142920011931),(102,1630372891680661578),(104,9408920470160737263799),(105,1783494179231195164),(106,8191345281054807646370),(107,114854815871939288167710774),(108,1008921229187940551),(111,954852741670437013),(117,1058448727709327517),(125,563016477834649641),(126,15385147566257502584885),(128,210015244001311),(129,1270064574820999191),(131,1878047779428147236),(133,14094708658021262049311),(135,126940679326662691903455254),(136,16980582619),(137,1044962122311016623),(138,594279229125663114352330793119),(140,70126220865768382243831944),(142,9408920470160737034395),(143,1139533865658515612),(144,22971509232241996432949276),(149,12986944728738532925465),(150,520009945263184042463282894520155323465752),(153,102816149790880),(157,123160269275294),(160,4132421980222996709406),(162,909835989534924979),(165,1878059873988960291),(166,140202833592494),(167,819750800968704165),(169,4464553468634677567541),(171,1040451374918459555),(172,1085498917742534847),(173,213312839983132),(174,102815948365978),(176,12765570287955625025562),(179,13577312605488443826249),(183,102761830983068566870712357),(184,27808430166941764950327304),(185,8892375605650315149487),(186,1135017065582338117),(188,594249001847615632919595925564),(189,139653681111143),(197,131949919068267),(200,1396218143227437094),(202,8670969634171584471212),(204,8781695141208057634985),(205,1044962122311262374),(207,1040445327000658083),(208,589329584920706775384660967586),(211,14228111443),(216,76170591776968593043112029),(217,138553499271261),(218,123159530414173),(219,127007687352483),(220,1121520016971964564),(221,8892389113150460780705),(227,6369414459848786694579663816376346),(228,17114652894),(229,70126220951332925597876386),(231,9335133493865496658132),(233,9372081019710080008285),(234,71032915225967506482290846),(237,8523323606392395554974),(239,15704399981),(241,3858471302541530364795837063407987886681055266),(242,9335124487216131694765),(244,1860040527677186101),(252,9335065929974743187604),(256,68010047306142167665787016),(257,136905372639433),(258,1085496718316355754),(259,1914091971288031279),(260,14094645607625941917732),(262,1720497661725335607),(264,8855473099851636269140),(265,102816284008602),(266,1333126515751460872),(267,210015244501039),(269,1085497268139057319),(270,8855491067520767213660),(271,1085498367181136041),(273,1044962122311393487),(274,139104932815035),(275,139103993299100),(276,140202833477791),(278,1878057675569782834),(280,107603031922717144818294820),(285,11437553339481406758953),(286,1121496374451691682),(287,136903896236219),(288,871612549930666696256699121741),(289,9408924972659376513193),(292,762608544921934816372033208356),(295,1080961229026320552),(303,4427168890484478487884139451902799893477351470),(306,1711436585461620827),(308,1022594996299403991706359259218),(309,594281344819665946943241633928),(311,71636972352453842398707867),(312,66527702081604),(314,7822320306145646018642),(315,954873082366435352),(318,9335047913926831808675),(320,15101239420),(324,113262248476826),(326,8855491114249071943764),(327,37783101322573159217193033),(332,762596454446149974025375604760),(335,995395035397914781),(339,102266796671027),(340,70730646787499310638284862),(344,65139636487752002157112567365844262937),(346,16980467868),(350,38387453520365542569320489),(359,13355938164705535516714),(360,1044962122311262411),(361,1085496718383702182),(363,67103463590368790980288686),(380,1585320401457225797),(388,1720444883556851791),(392,102816485294234),(393,37783101291020471216021545),(399,3984960624771434192937),(402,1148550411634589855),(403,113262516986039),(404,12483739699),(405,1720503709039730750),(406,7822320299547501936693),(409,8707921645471974891683),(411,1013431976446263487),(412,8302034751047790485663),(415,2089050),(418,1148550411903099087),(419,614091105568215151004823584920),(420,14966718623),(424,299615645092943372618557628441),(425,102816149667999),(426,3357681261968605069340),(427,8892402629447505420493),(428,8892389116999288594608),(429,563016481123344475),(431,8043591147641564397653),(433,38388006895682099278700597),(435,11363577185613537116185),(440,15680786431421975953518),(443,614085967448973804700899147924),(444,9372081028507381694548),(445,8671010170415783207082),(446,14295916706),(447,837769594772856926),(453,102816283967647),(457,131406673731742),(460,9371999915327724838936),(462,69827377897575),(466,129205166956698),(468,4686036005156035502171),(469,524947029663407551148345409590),(470,12544596671387843338265),(471,3615976216347537866802),(473,139104328958109),(474,75264192596212490671079625),(475,7139687984254186013068631975624729),(476,9335128990815557738655),(477,3800443657084633423922),(479,102767550005180364734816341),(484,32342123319908009335046172),(486,71939757254718455763452074),(488,1062978719843999914),(490,1324112719359836199),(498,13578415989046484197455),(501,37782916783066031587999818),(503,72846599224911063942889631),(509,77077876491556762148397246),(510,72846488539942471228522672),(512,9408920470160737566910),(515,72846562326918766200946864),(521,2072685),(522,1071985917353828522),(523,1657386792527847503),(524,140201558261866),(526,2576101250941131395784070798860322),(535,990912328639307975),(543,12101528036446701166600),(544,14093884491596361900123),(546,132503701938336),(547,108210888596555718231138339),(548,140203504967863),(551,4464621025928227135520),(553,107603253337730461379420212),(554,9371900854832250650687),(559,1053968765165486118),(561,1035947775290556499),(563,1603410121479561269),(565,6896588785367528852765977432866898),(566,569512871003840212754898788434),(569,136901681381427),(570,8892402629447102455981),(575,2072669),(576,279807698323514002842111615017),(577,38884422113923827013649935588545216664),(578,1080992568462647392),(580,841850007206675450817648435240),(581,13909417057456738754619),(586,140203773485214),(587,3984960640716366225458),(589,27808430166954411213226009),(591,563012083009683492),(593,8892375605648435757214),(600,1013431976714739865),(602,7748821341412801931678169761751070),(605,8892344074403931488409),(607,8560329705974935437503),(610,1032507282617525127191860781097),(614,1008926177526521949),(620,623994324130717185556929380549),(621,7018411948854286449054533474811925),(623,8707921670763829485747),(624,115463853326531619520397359),(625,2072781),(626,7140037126569159262526533700124696),(628,8670987645269411512482),(629,140203504967870),(633,495226794768022015288283668530),(638,12986944728738533318729),(640,623982232289476911651101114393),(641,1387141674135920659),(652,873802793865199775),(653,9371999958214516793416),(663,123709890928812),(665,67103537305263849730162838),(666,139103322218668),(668,139103053717676),(672,77078356174458872433213630),(681,3542202753600092225566),(683,124259109585058),(685,299615644797781956640322691097),(687,1387155418031357971),(688,14094897809208430526495),(689,139653010940122),(690,69293758047160790948467864244087668764),(691,8670929096825860694165),(692,17114652897),(696,1085497268139327661),(700,9372081028507381792864),(701,13825990843),(703,66499000725603520987332794),(704,229253879078947),(705,267426180354877777510299631641),(706,75263639117312591165358229),(707,900812289283104805),(708,136904768757973),(709,1121528813870391509),(710,563016481458839637),(711,126035128889809657284673589),(713,6896328777757587974243245244186668),(724,1531274456545517588),(725,1878059874593038386),(732,14094708658021262073887),(733,15385147558010427162674),(736,563016479579480093),(743,14094924830806597451855),(745,117278939093348055045808156),(746,140203907670203),(747,138553162973308),(748,871570240589225271613673144372),(749,8892393620598916128926),(766,8781708649257691111597),(768,1053941276435390516),(775,90069069184355891866329122),(807,1711436585461260333),(810,873797844385079445),(818,138554573168874),(858,9372026982012914884704),(862,107601113317211693811941429),(873,9187523507529925075142),(882,1080994218401947820),(886,237501088940082),(891,114856217842503288603115616),(910,1396146124410445846),(925,213859441066002),(929,218257487577106),(930,220457182003228),(931,224855362748446),(934,1661881595122647120),(936,3547433),(937,229253677752355),(939,1062978719441445059),(940,213310356422684),(942,217708402933788),(944,222656205258780),(945,233103042428978),(946,213860246470686),(947,3416427),(948,217708537167902),(949,231453774987314),(951,210015244394575),(952,38386272807148185243189276),(954,3252501),(957,6287821823397080312320553704947730),(959,29017651170518961221894172),(960,3514649),(962,3219739),(964,3383643),(967,3416379),(969,3252517),(972,3252519),(975,3481897),(976,628946084140271246017618886854),(978,3219755),(983,4612095892726682656793),(984,3416373),(985,3449141),(988,3547445),(991,3449143),(993,3547447),(994,1013431976714698909),(995,3416411),(996,1878129702909657138),(998,4575134837390646280220),(1001,9298212978621948969053),(1002,12550856858),(1003,229254751731762),(1005,59152836550375828698353982977071194140),(1006,3252549),(1008,3187015),(1009,8892393620595224207441),(1013,3449161),(1014,3481929),(1015,3514697),(1016,3187019),(1017,3219787),(1024,544982289659494420),(1025,3449173),(1027,3615976219646274117682),(1028,10403119255),(1029,1603340847884378153),(1030,13355951675504417628234),(1032,37782916823580283876319273),(1033,544964695325745172),(1037,2039860),(1038,3514721),(1041,66527702040612),(1042,3449189),(1043,3136315827835799674905),(1046,208915598319661),(1048,72241988714110318246510746),(1049,4685936919366223913033),(1053,3088747),(1060,37480832969676653955743772),(1061,3187055),(1065,1085496718383702214),(1068,3481969),(1070,227055728476210),(1071,1387177408666705961),(1072,76171182144862937689981130),(1073,1080992568865448047),(1074,563012079788138537),(1075,76171182144862936817508547),(1083,972894631594852509),(1084,623989487689483388551901577412),(1086,68727597793340),(1091,123159329726664),(1093,93094003535909577021677622),(1143,121509659377820),(1167,67103500542409780936212632),(1171,508965587268436018),(1176,52178243255081260601996605983754985491),(1191,1459212463790161989),(1215,1071986469458452675),(1216,66527030820914),(1217,7140240110045289805723028951760968),(1219,215509513912350),(1220,2877989338365145890834),(1221,31132976175410885589000222),(1222,572019282264277054),(1223,1720444884026351671),(1224,104466155479194),(1226,139104127639708),(1228,66527836299302),(1229,195724143591522),(1230,3383607),(1232,2804202360970796040210),(1233,25692477869176789232009237),(1234,1062978719374139562),(1236,1878060422268362788),(1237,2804125800877313556508),(1238,216059135492124),(1239,2878034374362090684444),(1241,13020651699),(1244,14698569890),(1248,11437445230550093021225),(1249,3481957),(1251,102816283877530),(1253,1387190602403561508),(1254,3481959),(1255,2941239),(1256,3984960641266122113097),(1257,8264952076524132671509),(1258,544968543817842708),(1259,208922913775708),(1261,4169446090902021226537),(1262,127254089670637592743919671),(1263,130305752391836),(1266,16040845503),(1267,3383659),(1269,1630371791967707210),(1271,132507192058014),(1272,1630365194897940522),(1273,1071985917487964323),(1274,131404995608734),(1277,26374594578),(1279,195720318345252),(1280,1603335349118509092),(1281,3383655),(1282,31133455732197362363605012),(1283,1387177408666705956),(1284,136905372786904),(1286,179775386009630),(1287,8744810636067617390746),(1289,1040455773703495846),(1291,13909205359683929710617),(1292,195719982514212),(1293,104465417101467),(1294,1711436584387829820),(1295,3088753),(1297,3383679),(1298,572023679438250039),(1299,999919527893114955),(1301,572023680713678910),(1302,4612194984013112713257),(1303,3416405),(1306,3137657),(1307,3407993),(1311,544968543952085028),(1312,1720444883154198590),(1313,3416445),(1315,68727597662268),(1316,140203907670206),(1318,544997684701659216),(1320,1603350194404778020),(1322,208915598368813),(1323,210015244378174),(1325,3449209),(1328,139104396091548),(1329,3416421),(1330,69827109437534),(1331,124258908389563),(1338,196819494158374),(1339,196819964190790),(1340,4685914399168258334775),(1342,129207314702514),(1343,1612347497383387183),(1346,1387138925356941332),(1348,230905831366748),(1350,1071985918628880557),(1351,8781713157803174486186),(1354,2877975834164675854366),(1356,1603340847884443689),(1358,63478344985927296229721284363619360796),(1360,544986138151632964),(1362,69827109306430),(1364,14094370921041806483550),(1365,9372081028507381481530),(1366,13135613054937746448420),(1367,71939646596776409353797790),(1368,17114579127),(1369,20771418766623103065175181218470658098),(1370,10330505466592283009044),(1374,1486237360290619461),(1376,932356736383549611),(1377,995398333932847261),(1380,16980517077),(1381,999920078253891738),(1383,945824577541351404649922805790),(1384,1891580569482674205),(1385,68727597793372),(1388,4612172463818167459913),(1389,8892402629444485013660),(1390,544988887333380116),(1393,1603340847549161545),(1394,29622077164319029198209049),(1397,17114710199),(1398,1387141124380139545),(1399,195720653922372),(1400,208915598762044),(1401,195720251088973),(1402,13208332681418425950249),(1403,126455917600820),(1404,1603350193397932105),(1405,129206710657187),(1406,13577312605488510935113),(1408,1873557925038669862),(1409,13208922725544896036974),(1410,563012082405703716),(1411,195719647174733),(1412,17114710241),(1414,3984938119419493163028),(1416,195720318378020),(1418,841863306497923736609925775414),(1420,17114579055),(1421,17113669727),(1423,1720444884228071518),(1426,1531277205727518793),(1428,1387141674136051732),(1429,1697910941091815477),(1431,1612349146650828835),(1433,4464526443738177118233),(1434,1932094823381745732),(1435,68010268680579651367977118),(1436,1080992565644075062),(1439,12987016787982040137801),(1440,13208364209366475661353),(1441,11363577184513824161817),(1442,4464621025928227291209),(1448,572023680713678942),(1449,131956831281259),(1450,4686036005155968368732),(1451,4686036005156035477596),(1453,108208232837426736717086790),(1454,68727597834332),(1455,71939794188730202662068378),(1456,1711436584052023349),(1457,8781708649257691013290),(1460,1711436585461702748),(1461,1603350193397997645),(1463,1603343596931948585),(1465,7342376160618397548606),(1466,1121528264248836296),(1469,15533212478832299540590),(1471,140203505017054),(1473,1657393389933281360),(1474,131957302050973),(1475,124258908332215),(1477,208923115102300),(1478,1603343596327903268),(1479,1616826354777866278),(1480,1387141674538803236),(1481,140203907670238),(1483,3984978655114875707442),(1484,128656686538949),(1485,3984960623671788322857),(1486,15705358435),(1487,1144051209583525947),(1488,1531274456948449353),(1489,17114685615),(1492,140203907309743),(1493,11585127268431583174682),(1494,107606351922296704683540516),(1495,167680758104094),(1497,8892402627797768020144),(1498,1080980467190964308),(1499,123156108107928),(1500,139654890127590),(1501,104466155479210),(1502,129205368479907),(1503,572023680512303195),(1504,1720444883825385566),(1506,1711436585126076507),(1508,13577312606038266601520),(1509,1053958868621434964),(1510,1396146124410462255),(1511,767545795976875503422183637020),(1513,1396185707433091094),(1514,1711436585461702716),(1515,11585118260682169860122),(1516,1387159816480661533),(1517,11363757328498918924313),(1518,1720444883153936415),(1519,1720444883153903647),(1520,1396176911071592495),(1522,1711436584051974173),(1523,1711436584387518493),(1525,1067481766225600674),(1526,8781713157805590569165),(1527,1878069767647297565),(1528,1058450378587521197),(1529,132507057873052),(1530,8707921672961711890605),(1531,132507192090782),(1532,1603350193733214249),(1534,995399983804334237),(1540,16980517099),(1541,127007687401635),(1542,65289853509024612403929224),(1544,8265096218102433816648),(1545,129206912049330),(1547,1612347497383321641),(1548,1720444882952609847),(1549,1711499815500619836),(1550,195720318378052),(1553,13135225823437870047300),(1556,115461271264297046370148446),(1558,126458804101314),(1559,122607761555607),(1561,1139547607674609832),(1562,8670987650768714547362),(1564,756674562896650293),(1566,999919528095088794),(1568,10920801280799883427865),(1569,13135135722857952739382),(1574,1396149973305188390),(1575,139653010899039),(1576,571996610686721521227194974366),(1578,1884259),(1579,126458065084500),(1580,15385620501941931622450),(1581,1531274456545771597),(1582,1531277205324841037),(1584,2039862),(1585,12544222869319833788441),(1586,16980467925),(1587,1144030867007455301),(1589,12986944728738130272281),(1591,1067457577842262189),(1592,3449080),(1593,1121520016971964612),(1594,136904701575369),(1595,136904701550793),(1596,104575551794423932041486355),(1597,152287461081116),(1598,4686017992406726352987),(1599,1139527817135734856),(1600,959373385405841557),(1601,7971868490305941762695229778575413),(1602,12544200348022960726045),(1606,9187564039927511023817),(1607,13208440772759499759657),(1608,1387141124380270633),(1609,9372026955621683495024),(1611,138554371817629),(1614,812187196989004174504354979865),(1615,7220852289221464919815161859260444),(1616,195720250826797),(1617,218259165700130),(1618,6198790602642570936341),(1620,213860716535842),(1621,1607814207385141268),(1622,14093884491596093153335),(1623,589328980125760083292073820354),(1625,14093884491596361588791),(1626,990912328840634522),(1627,16980336853),(1628,128657827389637),(1629,762596756935971886354688884756),(1630,1603340845535633449),(1632,3136257265096450080786),(1633,1657386792662081613),(1634,216059739791394),(1635,12101424440460393652249),(1636,1387190602403561513),(1638,1387155418434150429),(1639,20106541040451789477260398259482116124),(1641,128651384201327),(1642,1080992565509857332),(1643,11274723365),(1644,1917027),(1645,131957099847791),(1646,14094897809208430526543),(1647,544986138151395347),(1651,6896259451301740873991538648252436),(1653,181974409265182),(1654,9372026982009962094644),(1655,8855473082259450224692),(1656,128654940856372),(1657,986394981894955163),(1658,17114579131),(1662,8670960626971926872218),(1663,8117526774614708166811),(1665,98966449619093),(1667,990912328639266975),(1674,13135135721761327120452),(1677,140204713124027),(1679,2039848),(1684,13624737989),(1685,8117540287063797620936),(1686,11438017255881013788734),(1687,91889283267631903116935176),(1688,596759038581902315398909116508),(1689,1711436585461309485),(1690,138554573168797),(1691,178675740147740),(1692,9372081028507381432372),(1693,1711436584387567645),(1695,1769969082939154453),(1699,1878059875398467634),(1700,91889283267630803605291016),(1701,1720444884228071486),(1702,16980386005),(1703,16980344941),(1705,1720444884227596335),(1706,1720444884227678255),(1707,140203505017022),(1708,954862088324022309),(1709,11585118262331840045098),(1710,16980467937),(1714,107900798860221099312390203),(1716,26106159122),(1718,8781708641010212880551),(1720,116556621914203),(1722,1342130966160039973),(1723,4464494904794943995929),(1724,1080956278068961333),(1725,122608097247391),(1726,544994935116832809),(1728,12986944727638283100185),(1732,14094708658021262049327),(1734,1720444884227989583),(1735,1531274456948449300),(1736,1720475121737383995),(1738,17114603679),(1740,2804179850670448672796),(1742,66527634800690),(1747,11437553313092523515929),(1748,88255385108873683681992741),(1749,229256563843149),(1750,14021128846211247677481),(1751,104576178997238185388007450),(1753,1751970081485447198),(1755,115457101678586854822494238),(1758,16980287594),(1762,1711436583985127484),(1763,7140240110045289810226628444880928),(1771,111225344855135438992965641),(1772,195717969240100),(1774,1720444882751307807),(1775,1062978720179380399),(1776,136904701649097),(1777,136905372737737),(1779,881445952768691939758376714258),(1780,108209781791925588034134052),(1781,10847144907794861588519),(1783,1148547113099509926),(1786,104465417085077),(1788,572023679639838782),(1790,130305551278274),(1791,995399983804268701),(1792,195720318345284),(1794,66528037658692),(1795,8892344074404938457248),(1796,17114652847),(1799,8892344075504718618825),(1801,16980517089),(1802,140203236245679),(1804,1878060973500547109),(1808,1008905283852820539),(1809,1085498367919587497),(1813,7010605021207184343207),(1815,1711466822836781115),(1818,126038708035597594008600683),(1819,1603350194001715241),(1822,1711436585126027349),(1823,563012082405703748),(1824,208915598680141),(1825,195721459228708),(1827,66527030706212),(1828,1062978719843958959),(1830,66528037658660),(1831,32644613074284487991795737),(1833,1720444884227645487),(1835,1711436583582212125),(1838,11476992165),(1842,878300893853974677),(1847,1720571878760570927),(1849,113263121064099),(1850,195720317820963),(1851,113263322398919),(1853,1396146124611698710),(1854,17114710203),(1855,140203907702971),(1856,8781713157805590405283),(1860,819753550150434983),(1861,1711436585125765173),(1862,1720444883556900943),(1863,878304192523108507),(1864,1396185707433091110),(1867,14020507397294648033377),(1869,131405465313438),(1870,8855513644349823500479),(1873,17114685662),(1877,17114734814),(1882,1080966173539803194),(1888,959373384130732181),(1889,1058466322580046023),(1890,68623971425746554798507030023783464990),(1892,9187564047074940698790),(1894,38387453497865138430525490),(1895,72846562340430115979526305),(1899,544989436485001271),(1902,544994384287326263),(1903,8634112153374935605300),(1908,8892402629995650449564),(1911,210563859537958),(1912,4685968447312394436646),(1920,1067452629435916436),(1922,121510733455532),(1923,9408884439712907468966),(1924,1085494517682479270),(1927,4021732515179359797276),(1931,8597223183125627551913),(1933,1384502),(1934,17114734817),(1937,17114710175),(1940,13020602547),(1945,131407411994782),(1946,76775644937549720843518036),(1947,63475763668198435427893396),(1950,179775251775516),(1955,860287595661549730),(1957,16980517037),(1959,563016481458896932),(1961,13245257700263278166058),(1962,1765453939111059511),(1965,29017651170518961557438492),(1969,195729177788484),(1970,136355549888580),(1971,945893793783976132502522200126),(1973,66527634685988),(1976,314474551788383930695167729708),(1981,1085498367919390911),(1984,138554169589859),(1986,1612349146919657510),(1989,8117553791814291906722),(1992,8080547705428777451682),(2004,71333264977858310329139362),(2007,1720507014486941758),(2010,1148531167496462510),(2011,138554573144173),(2014,140201558532283),(2015,8634085149369223168093),(2019,9372026982006338297924),(2024,1013430876934635711),(2029,837768498012176421),(2030,13208377722364716572713),(2034,986394983572717723),(2037,14094393464882962882654),(2055,14462747292383817719863),(2056,1148549312391004318),(2057,1135006073419169829),(2059,1144037463138140328),(2072,132504977023134),(2078,15704498285),(2079,8892344074404938457247),(2080,66527701794852),(2089,115460902113240587350884446),(2090,106665380110490)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438119 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3a2eec16b0411 0x33c4c845f799d6 0xc962ae83248c13 0x2ea42aec0a90e5d) (w 0x187e2858be48c33 0x1cca14ac2950fad 0x40f44e846259f6a 0x38540a646438a0a)) (q (w 0x235c31b8e4e829b 0x1ccc2be82bb0e26 0x245438f81a71286 0x228425789250972) (w 0x53449d85a5097a 0x24ec32184eb127a 0x245449b8925029a 0x12bc0d384b90026))) (q (q (w 0x18225ec4eb0e3e 0xc6c25e40618a0a 0x15f619084bc89d7 0xca449d85050775) (w 0x1c5431b84968777 0x1c7c0d383bb1286 0x4c49b84b9122a 0xca449d84af124a)) (q (w 0x1e21ddc4eb0afa 0xeec25e83230152 0x250c81e881080f3 0xa0405d4323917a) (w 0x116474e42818026 0x378c63a8733066e 0xeee58480791d46 0x250c45e8a2d0625)))) (q (q (q (w 0x23b449e893f1276 0xaec35786a511ae 0x2a435982af0586 0x1d8a189cb090776) (w 0x346c140847306e2 0x19bc15783130e0e 0x2a435786b3173a 0xb0c15d8b090776)) (q (w 0xc4e00489b28503 0x2c2405486a516e9 0xdc603c87050502 0x1e4382828116e9) (w 0x1b4419c80388777 0x1ccc11583bb0d46 0x2c2403c870506e2 0xe401a81148457))) (q (q (w 0x1acc358814d0152 0x2c2403c822b0d3a 0x273c4e040798502 0x5360548624822b) (w 0x8ae33f854f14c9 0x1c603880011261 0x1b240f5820b1355 0x1ad44c7420b8d8a)) (q (w 0x2d4a140c8f112ba 0x25a219cc93d0bde 0x19c449e437196a6 0x28321b8c3711276) (w 0x62c4a243bb8a92 0xd041dd838888b3 0x20741d18cc7167e 0x2da444088850fd6))))) (q (q (q (q (w 0x24e4008844b09fe 0x19dc49b80790b96 0x228a1a0c93f0cea 0xaec44b4389858a) (w 0x13fc582816b058a 0xb1445243898712 0xdc41a0893f0712 0xce448a845900f2)) (q (w 0x360410543418b3e 0x20741628369112a 0x22145828e3f10b2 0x99422584ff1106) (w 0x22fc45c88c10b3e 0x116403c8341118e 0xdc47db85f10672 0x2bb41b48f3c8417))) (q (q (w 0x82e10589428673 0x24f21a0ccd312dd 0xd044b4420b8416 0x15c0c5820b0026) (w 0x324419c418b8416 0x1fbc3dc8cc7193a 0x112c5b788291056 0x228468d89031036)) (q (w 0x24f445e8939058a 0x1044105c079122a 0x17c42f780790276 0x19bc791872f0b96) (w 0x62e49f818b128a 0xdc219cc4fb077d 0x32020c5ccdb0316 0x25121a0c5b10b66)))) (q (q (q (w 0x19bc43289031cfa 0xe242eb89508713 0x13fc24f893c8713 0x24fc66d83891286) (w 0x19d4105438982d6 0xdc42e5893f127a 0x336c49c8389128a 0x82e16188bd1036)) (q (w 0xe414e84350bc9 0x1cbc39883310246 0xcc09d808c853b 0x16cc11e408d806e) (w 0x4ec01b82231e0e 0x2514397829d1e46 0x336c0c5866f0416 0x1e44a2418b86e2))) (q (q (w 0x20ba0c5ccdb0316 0x78c4a7420b898a 0x8f619382e483c7 0xf8a14eccb70165) (w 0xc9e31786330866 0x13a2198c4b91411 0x1a1b8c267074a 0xfc4fd411b8236)) (q (w 0xf3a1c4ce3f0926 0x1fcc1c483e906ca 0x85c33f8105130e 0x220440187230e4e) (w 0x191c385887b1446 0x2d5449e438989ae 0x2c2db83268747 0x38c07280aa8777)))))) (q (q (q (q (q (w 0x33c2ac8aca8157 0x35a400a43bf8a3a 0x5ac3e68b8d03da 0x106c21084d487d3) (w 0x287c3644387870e 0x4ec277441b8df2 0x15142b944219a0e 0x32e427a44338886)) (q (w 0xe2221c9b901aa 0x142c52341338266 0x2fdc5d1855c88b3 0x181c81e44739b2a) (w 0x217c6528d588927 0x9541428a0704f2 0x1ec4503449785e6 0x88e11184be893f))) (q (q (w 0x4ec0df84310c61 0x1cc418081231ab6 0x28744a641238e5e 0xbcc745864712ae) (w 0x2dc16c44bd9486 0x18dc3c78122816f 0x290c745903d0d2e 0x2f5a091c013097a)) (q (w 0x12f62688ca3028e 0x1e3c2d5860b016d 0x12fe2398122816f 0x1f242f683250bb5) (w 0x142c0b6875d097a 0x1c4450388c50a12 0x12fc81e894b10be 0x1ec452182f304aa)))) (q (q (q (w 0xc9609180130f1e 0x11940898e730345 0x1b742f085df08ba 0x191405b41138db6) (w 0x12f43eb40b78b5a 0x1e3c1798255016e 0x124c19240b787f2 0xc965218e8b0c6e)) (q (w 0x1c3c28580b701a5 0x281c52182f31d16 0x290c5ea894d0f62 0x2de009832505e6) (w 0x290c1928ba31835 0xc9460d40d385e6 0x24ea249c2f31486 0x1f5c0a487430b4e))) (q (q (w 0x140c3ae8a07097a 0x1d843d38dc500e2 0xfe43a28777050a 0x2f643c782551d16) (w 0x1ec4521864f0e1e 0x1c6009893705e6 0x5265848d952021 0x124c5bf8071127d)) (q (w 0xc9405b80d30152 0x1a9c58440718246 0x2de5d181488153 0x3862069cd751ab5) (w 0x3a2c3c78255097a 0x48e52182f30e1e 0x1d720a4ccb50275 0x1c3c1fc850b0246))))) (q (q (q (q (w 0x290c74581f305e6 0x4140694123893e 0x71c02480bf005a 0x1e1c3c7825515e2) (w 0xfe43b087a70e8a 0x3a2c0f982f30e1e 0x2fa016c49f1486 0x51c16a82d90616)) (q (w 0x1f5c091802d0002 0x9543a287870b7a 0xfe424f81f30f1e 0x290c74582f30e1e) (w 0x290c179870f17b2 0x12b4703402d8f62 0x1c401689448093 0x1c650b8700805b))) (q (q (w 0x3da05fcdc70ae9 0x354c11a40d38262 0x71e81e8ad28247 0xaa0f9c3730941) (w 0x1a8c0a642d9801a 0xe20a6c6191752 0x87c12686a30452 0x8a62fc84650486)) (q (w 0x1b8c09b845d0071 0x145c62d4243867a 0x3041eb802a864b 0xfe60ec81d10196) (w 0x124e49284fb1271 0x12ea24fc3490b2d 0x2c7c1c444bb827e 0x1c2c43d8a230f12)))) (q (q (q (w 0x1414238864707d6 0xb6c06e81028713 0x42c6db410385aa 0x86412742d5860e) (w 0xb6c0f3860e8433 0x1143d387d71756 0x10943bd8031008e 0xc1c5e98d890216)) (q (w 0x1e3c12d898f1832 0x11600981ce8063 0x11e31a84310799 0x171a0f3d05312cd) (w 0x390c4998f8102ea 0x38c034817082eb 0x93e0f5814082e3 0x35ea16dc59d12c1))) (q (q (w 0xfae005803303ba 0x109606789b3138d 0x341c78281d105d1 0x1094067847b07c2) (w 0x18fc12444bd8632 0xba40fb8352897f 0x45c18c80cf1e0a 0x940588e64822f)) (q (w 0x110c25484a107d6 0x2c067847b022e 0x12f418c8609084a 0x2bc05684a68163) (w 0x9b4378812500aa 0x11ec27b8b9905ce 0x33c05884bd006a 0x31c444040ad8632))))))) (q (q (q (q (q (q (w 0x2ee2057c94313ae 0x12cc38183fd0396 0x4d424180af0586 0xba40fd81f7015a) (w 0x13c27c85270a4a 0x2c41368acb187a 0x182425e82e70de2 0x33c23d80130632)) (q (w 0x13e212800b077e 0x110a056c0e90efd 0x25c01c40af9fca 0x3a240cd40978276) (w 0x2bf201bc0370dea 0x18d2058c44b0e9a 0x4d62d781178d52 0xdf20cdcc810949))) (q (q (w 0x4547ee41f784fa 0x2c631d80b0822b 0xba4172811d0625 0x5144d9411d8026) (w 0xc4e31c848084fb 0x355a1a9c3210801 0x1c92111cb7f0446 0x19fc4c343bf9dde)) (q (w 0x7441dd8fa887d7 0x3a8a014c0290496 0x78c36343bb8a86 0x19c440682cf1986) (w 0x1600287de83c7 0xb3e1c7845b0781 0x24fc5dc8265067d 0x1bbc25243c19286)))) (q (q (q (w 0x20742ba893887fb 0x17bc55744019126 0x2a3426f8f90884b 0x2bec5fb865b03a2) (w 0x110e027847b032a 0x2e7a240c7a5130d 0x12f638f84838586 0x220c0668a270e15)) (q (w 0x2dbc41089c313ce 0x8fc23d82bb11ae 0xb0c45e84bd1206 0x1c7c6278543127a) (w 0xb5a262c93f0c8e 0x299c1f0811706f6 0x110c49f42d78b5e 0x74416b893b073a))) (q (q (w 0x150c11f819508f6 0x240a16bc71f189e 0x3884481437b897a 0xb5e16b837a873b) (w 0x25121bdc051189d 0xb5e2a18ea305ae 0x6142d28e351601 0x24f42a1893b0d06)) (q (w 0x23b416b847b128a 0x110e45e8013055e 0x275c27c80d5123d 0xb1471b89c31106) (w 0x25448184431816 0xb5c49e8543117a 0xb0c009847b11ae 0xb0c191893a8887))))) (q (q (q (q (w 0xb5c3838c611726 0x150c6278cf51206 0x2aca191c44311ae 0xc8c58c81790996) (w 0xb5c49e903d0b3e 0x240c12a82f3126e 0x150c2218c4f19ea 0xb5c262417991ae)) (q (w 0x5e615d817885e7 0xc8e4a285431d55 0x5e4191871f06f5 0x69c0f488d68647) (w 0x5e42668b6910f6 0x24f449f80130b3e 0x251467a890305ae 0xaec2a1832305e6))) (q (q (w 0x16e110805a82f3 0x177c1c7838d079a 0x4c2d786a70bc2 0x16741058b408443) (w 0xbce1b785c68417 0x141c24780db09ad 0x22343e3888f1006 0x1ee44e581f88647)) (q (w 0x276c415846f08c6 0x257c129816b16de 0x23cc461896111b6 0xc5c18c8b3683f3) (w 0xa9c7788c330a86 0x62c4a28115030a 0x17ec15d8d5d03f2 0x12e414e80790e0a)))) (q (q (q (w 0xe1a08ac0731bc2 0x134c26583cb0fd2 0x33403785510e8e 0x1d443958a771bd2) (w 0x288c50189e70f12 0x2dbc0b588211056 0x251431c8115119e 0x62c5ce89370736)) (q (w 0x17ec15d8d5d03f2 0x12e414e80790e0a 0x33208ac0731bc2 0xdee4f3885d09a6) (w 0x12e438285fb1179 0xaf446e4115822a 0x251408a88c511ea 0xaec6ae81f90316))) (q (q (w 0xa7403c87050bf6 0x4560398de10972 0x323c0c28253171d 0x25a446388f711be) (w 0x35740fc8945022a 0x1e438285fb0576 0x1cc6f084b9053a 0x2a646b28b9a822b)) (q (w 0x23d459c88cf116a 0x240c153830711ee 0x7e408a83011866 0x1cc15d8d5d0316) (w 0x1e46f0829d128a 0x45625c87050bf6 0x393a0fcc943055e 0x7044d0429d88e2)))))) (q (q (q (q (q (w 0x184c13083cb078e 0x1a44f3885d0c22 0x2e5c586882104c6 0x23746788cd508a6) (w 0x18e45cb41c188e2 0x70412a8827118a 0x35740c58471127e 0xb0c088893700e6)) (q (w 0xe1e16184f2857b 0x2474469891b04aa 0x11c40398d5d057a 0x249a15ec111126e) (w 0x22a4455827704aa 0x1cc23882bd112e 0x44449b8d5d058a 0x2dba13bc903124a))) (q (q (w 0x24fc45e816b1956 0x353413b42bd927a 0x250c0fc82778576 0xb0c41388c4878f) (w 0x110e1628b971152 0x110c48e83871235 0x24dc38a863700e6 0x35346ae8925044a)) (q (w 0x234c5cb88dc870f 0x353403e8925070e 0x24dc38a86371aba 0x8946a680bb044a) (w 0x23ac2cf829c870f 0x23d4467889911d2 0x20a427c8b34853b 0x2354229836b0e2e)))) (q (q (q (w 0x1bac12988d311ba 0xb14039829d070e 0x18dc6ae8d4d00fa 0xabc11289370e2a) (w 0x7e64a181f9078e 0x37f2112c4891171 0xb0c110429d9cca 0x290c132893e8443)) (q (w 0x8721e3c88d070f 0xf3210ec9390a1e 0x1a540d185af02aa 0x18dc81e8ddf05a6) (w 0x110e1c7838d06be 0x110c429903d06bd 0xb1404a8903047e 0x17bc16184870576))) (q (q (w 0x1aa41c58e9a86bf 0x177c2f1827302aa 0x24da0e5c5af0396 0xaec1ce823f078e) (w 0x24e44a282c306be 0x75c0d14273890e 0x2aa433785e1079a 0xe3c1c682730e46)) (q (w 0x16bc1ce823f0396 0x5e41af821d0576 0x17bc1618945090e 0x151c1c4893e8397) (w 0x251424380b3126e 0x9ce0b5849a843b 0x3904787806b0081 0x290c247870b1b8a))))) (q (q (q (q (w 0x223c44683231006 0x1062a384710a1e 0x494173809b00a5 0x116c01580390182) (w 0x18dc5de86db08c2 0x1da2029c70b13ae 0x16745ef832393ba 0x20742358b1519ba)) (q (w 0x11c444088851006 0xd7e2a38217090e 0x9141af833b00a5 0x19bc1808d310496) (w 0x240c02087230e4e 0x143c15d82c5012a 0x17d44a289370a8e 0x158c49c82c3043a))) (q (q (w 0x10624381cb0166 0xe8a028c48700a1 0x99419c40538316 0x223c44688031486) (w 0x200c1c483388397 0x8764a285471102 0x23dc3ff8bdf1d89 0x181c10e82650672)) (q (w 0x11c428781cb00a6 0x72e2e589450a8e 0x221c0d181550c61 0x1a5416986db0436) (w 0x1c2c4eb86370586 0x27cc80b421b8bd2 0x196406c81730346 0x1a5442982d30c5a)))) (q (q (q (w 0x3662f485af0586 0x1daa0b9cba111d1 0x107c306876904be 0xea439382171d8a) (w 0x40f40b98bdf1832 0x1e2426a83c501b2 0x220443d88031446 0xaec0e586c10436)) (q (w 0x11c4020850f0b96 0x251402889370a8e 0x2e8428d40d99272 0x167474683228397) (w 0x85c2388ba11232 0x143c4a28bdf0a8e 0x18dc5af421b9272 0x1c2c10ec3c5016a))) (q (q (w 0x203c44084d509ae 0x11c428781cb0436 0x1c8c33787270602 0x24e42a38c191206) (w 0x8744eb41cb928a 0x220426a84d70e16 0x72c3ff88030f12 0x3064180866f1206)) (q (w 0x11c428787270e46 0x72e49c89450a8e 0x1dac53c825305f9 0x24643b0859d0f9e) (w 0xfb406e81f51742 0x1c2c38784d509ae 0x22344018a430f8e 0x11c428781cb111e)))))))) (q (q (q (q (q (q (q (w 0x37649c89450a8e 0x85c26b8105130d 0x288c3c489ad0e4e 0x2b4441986510ca6) (w 0x167456c87ff1006 0x37447488f302e6 0x24dc238854701b2 0x24e44a2850f00a2)) (q (w 0x36c05e40418082 0x318c2ec4051807e 0x24dc49f84e50a8e 0xabc02040bd928a) (w 0x3660ab8f468083 0x24dc23885ef04e9 0xb1424380410026 0x1c1206dc2bb0586))) (q (q (w 0x36c16284870982 0x200c1d688a081bb 0x24dc49c8e971102 0xaec16284870026) (w 0xabc0208221207a 0x86206dc0dd01b6 0xd246bd893d0d2e 0x23b41298ae50b4a)) (q (w 0x240c73e8cf50726 0x143c49d82c30f5e 0x4c49b84711272 0x228415780db0082) (w 0x10615d82c511ae 0x323436984350769 0x36e2fa84650662 0x23b406ec16b06cd)))) (q (q (q (w 0x2a243d988a1117a 0x55e49b8505127e 0x5ce03c8de11a71 0xb140b982af02ad) (w 0x8fc06d82bb0586 0x72e02084870e0e 0xaec1618d7902e5 0x1043838079128a)) (q (w 0x121c06d81cb1206 0x3b0c10241738082 0xb4c42980c7014e 0x222a053c5af0d2a) (w 0x21ec3d98a23131e 0x40f471741cb9102 0x86e08585528433 0x1a24345888b1832))) (q (q (w 0x72c3d987bf1446 0x24f410c888110f6 0x17a448182a7014e 0x15b426480b3047e) (w 0x10403c89450586 0x11b2053c173090e 0x166c0be85cd1d92 0x1dac337888b1d22)) (q (w 0x22040e587b30f7e 0x5cc0208079128a 0x35220e5c2a71206 0x16ec3d685bd0f3a) (w 0xdac0088761075e 0x22cc17b82f50ca2 0x1c3c71e88d3112e 0x240c15381cb16c2))))) (q (q (q (q (w 0x141423881730d82 0x1a5408941cb926e 0x167423641138bd2 0x5cc161859b0226) (w 0x18dc28289d708e2 0x10405389371c7a 0x11b464f8b408433 0x44e2d78112843b)) (q (w 0x1f0c085821d0449 0x223c41087ff139a 0x1dac42e87630dda 0x121c72b83ab04a6) (w 0x440b88d98843b 0x234c44b88b30ca2 0x7d410c8113043a 0x275c71e8dc50c6e))) (q (q (w 0x14142388079128a 0x29c0e582c9126e 0x44e0b980410586 0x2804030c16900c1) (w 0x97446988971166 0x121c3b583ab04a6 0x5c62388803104a 0x22cc2d180611559)) (q (w 0x18628288d3112e 0x8940b583671141 0x18423884870756 0x209440187b302e2) (w 0x5cc16181131102 0x55a030c0a7126e 0x235c6bc8903047e 0x1042438079128a)))) (q (q (q (w 0xabc16282c300c2 0xb4473b40418576 0x237403588a880c3 0x21ac5118560814f) (w 0x1c72089c875103a 0xfcc787415784a6 0x15cc385870f153a 0x2064440888f15a2)) (q (w 0x1bc1e581e282e3 0x1841024173901a 0x16c42985af0406 0x88a0e5c5e905a6) (w 0x75c01c41e38b5e 0x26cc7f282ed196a 0x2a52102c04f0eae 0x21d440e811319ba))) (q (q (w 0x66e1be819a8433 0x87673a825d052d 0x8862ce85cf0ac9 0xb62097c099025d) (w 0xfe401c83d31582 0x3622111c1d703a2 0x9b411e422584a6 0x179c5098f16847b)) (q (w 0xdf423e81930bc2 0x7cc0cd425d8dde 0xfdc038419b86fa 0x35a47a7407187e6) (w 0x20b40b5875900be 0x1bf443687b11486 0x191417a887c83e7 0xa4415b817684bf)))))) (q (q (q (q (q (w 0x472168c26704eb 0x1c5429c853b03f6 0x2b24632831b0e2e 0x1cc41dc8392823b) (w 0x33d216cc31b19ea 0x1c5217ec31b07f6 0x1cc41c983490d9e 0x40a191c31b0e66)) (q (w 0x288c25a41039bd6 0xcc6436886b1486 0xbe2a6802f0e45 0xcc6198854b130d) (w 0xdba19cc2590e85 0x16fc40042f985f2 0x43bd433b8dce 0x652b825b0062))) (q (q (w 0x56a018c5b71d01 0x35f4409828301ca 0x1614254435f82d6 0x10449243678942) (w 0x151c05e801886df 0xbaa00cc945126e 0x2f62da8621001a 0x47a1c4cbed0055)) (q (w 0x1041bc411f97fa 0x151c02943799286 0x17f21cec94509fe 0x7444f282eb0de2) (w 0x33f41ef8f0509ee 0x11ec57d847b0af6 0xeae25785908747 0x2ee41018457195d)))) (q (q (q (w 0x12747e88562875b 0x14bc2b143af881e 0xac1d6842b075e 0xb1404e43ad9d82) (w 0x18ac31383ad1e6e 0xbac2d781d10c42 0x15ec1be89b314ce 0xc6c1d18c650632)) (q (w 0x12bc19b409d855e 0x10b431b83a90af2 0x45c33789e50d32 0xf7416e86350c66) (w 0xe8c49b8c130b6a 0x251463289430af6 0x34d204ec09d0636 0xe9404e411782b2))) (q (q (w 0x1f1c4468aa8813b 0x109c1d58c4f09ba 0x2d44f98047078a 0x11bc2db8c1305c2) (w 0x15ec07780eb126e 0x251404e811b05be 0x45c57d831b08f6 0x46c013832718ca)) (q (w 0xb8457d85b708f6 0x11e04e82df1826 0x2d663286991771 0xa431888ef0951) (w 0x80c1618bf3082a 0xc6c15d80b51772 0x1341708c650af6 0x304c7f2837d001a))))) (q (q (q (q (w 0xb7c02385570b5e 0x12cc20a4029813a 0x2ef41be84a50952 0x219c25340478052) (w 0x2a3c25789b317e6 0xdf4632853f05ca 0xa40238dff177a 0x10341ff8630813b)) (q (w 0x340a023c047013a 0xb941748267058a 0xbb2023c0470052 0x26ca04ecc131fca) (w 0x11c04e86f116c6 0x29f2023c029177a 0x10c465a8f8b05c6 0x13c0ca8f050072))) (q (q (w 0x158a04ec1d703a2 0x2d61ca843b1cfa 0x12a425784b30806 0xe4315809d07fa) (w 0x3401581d70196 0x304c026804703a2 0x2ef42ab85af06fa 0x12cc05a41178052)) (q (w 0x14bc2048405094e 0x32c0158039022e 0x75c0e8800d009a 0x18ac1be8c13013a) (w 0xa45de85570b5e 0x158c092400d808e 0xa400682e6816b 0x25fc36b8df4801b)))) (q (q (q (w 0x12842528e6510ce 0x12bc2978589058a 0x1b5c382411798ca 0x219c4bf802b1bea) (w 0x18b208dcc6506ea 0x128443c840d07fe 0x1c1436b833c82b3 0x46c01584a501e6)) (q (w 0x5641ba886712fe 0x34c449c411b98ca 0x10ec36c86d50362 0xac07b81310072) (w 0x219c1a6834b12fe 0xb8c0eb83750932 0x158c632894305ae 0x99c08b811b1cfa))) (q (q (w 0x27400686f11366 0x2ef41be804703a2 0x5ac2c141598052 0x24ec45088bd030a) (w 0xe41c882c311ae 0x9f401580f3024a 0x23b431b8623081a 0x39f42b182e303ae)) (q (w 0x45c08d84b700aa 0x74404e89b304ce 0xabc00686f1008e 0x2ef41be81590952) (w 0x14cc01c41958052 0x18b41eb83dd0056 0x75c0ac84a9032a 0x15473e856305c6))))))) (q (q (q (q (q (q (w 0x99c08b811b096e 0x11c0e8809d1366 0x1bc40148bbd06fa 0x28120acc2af001a) (w 0x235c49d88bd18aa 0x9f41c083910586 0x3c4092803907ba 0x56402e849d1cca)) (q (w 0x158c08d84b700aa 0xabc4768e7d022e 0x2740eb81d106fa 0x99c3788029177a) (w 0x11c00682e31366 0x26cc1a68bf4801b 0x20c453340478de2 0xb1404d405d9366))) (q (q (w 0x2dd4382409b855e 0x2ee208bc0c50d2e 0x46e5fb80390d52 0x45c0acc563024a) (w 0x14bc079809b022f 0x21dc25283730a72 0x18cc04e8e49004a 0xa4006805d0b6a)) (q (w 0x4944fa409b95f6 0x3ce24c80f304fa 0x1c6c07b81310235 0x304c724856301e6) (w 0x12bc57d8633013a 0x16d404d84b700aa 0xabc014800d00ba 0x51424c80d281e7)))) (q (q (q (w 0x31424a86ad072e 0x304c04d84b301e6 0x26e014800d00ba 0xd343148dff0951) (w 0xa4006805d0136 0xe435380b48137 0x10dc25784b3072e 0x174609827d10ee)) (q (w 0x164205ac029001a 0x1622069c439085a 0x11a42cc40f387de 0x45c069803901e6) (w 0x18a405a8373093a 0x81438d805503ae 0x3d404080f105d2 0x2bec15780270136))) (q (q (w 0xa4006805d0b6a 0x26e04e89a48103 0x99c04ec2c51cc9 0x1740408c13016b) (w 0x1c8a069c029001a 0x25140ac81270802 0x9f421b83970d4e 0x126429f83d71c92)) (q (w 0x34337802909f2 0xabc2da80551826 0x12cc04d894305ae 0xdd4023802a80ab) (w 0x12bc25b8054808f 0x11c25384a918ca 0x304c57d808101a6 0x11e014800d00ba))))) (q (q (q (q (w 0xa4023861d05d1 0x31943364047801a 0x11c01280c117ee 0x2edc19e4025801a) (w 0x11c01484af096e 0x15404e84a480ab 0xdd4012802b03fa 0x1612012cc1304ce)) (q (w 0x9425484a101da 0x966098267008e 0xb5c29f8b5700ad 0x2d202ac94309f2) (w 0x304c17180251bfe 0x2202bc029008e 0x15c02a81b91436 0x10344ca802b03fa))) (q (q (w 0xa431b80251bfe 0x304c171800d0cde 0x2742534025808e 0x18cc1a68267095e) (w 0x304c17185b5004a 0x319429f4055808e 0x26c133805506ce 0x18cc1a683d715f6)) (q (w 0x304c17185b5004a 0x37fc67f4055808e 0x94319834d00aa 0xa460985b505c6) (w 0x31945dc4025808e 0x32c24a85af17ee 0x940238a67001a 0x2ef41be400d95f6)))) (q (q (q (w 0x1c5a006c029001a 0x1c544ca83a501de 0xa637880bc804b 0xb742bd83dd0c69) (w 0x9401489b31866 0x3ef2023c9950586 0x315476640558d5a 0x313c05d89450cde)) (q (w 0x1aa42bd4057847e 0x154180825100ae 0x1c5c077861d05d2 0x11e0068047132a) (w 0x10f42358b730875 0x207400c8573084a 0x1c9c44788931006 0x24fc01a82c51272))) (q (q (w 0x251462785630602 0x188c73e823f0af6 0x1bd423782eb0c3a 0x8fc023811f0426) (w 0x265401484f901de 0x1c5c039807d004a 0x249200cc715001a 0x644a18041001a)) (q (w 0x961b781f88033 0x2082006c00d0032 0x340e7401986f6 0x250c03981f9047e) (w 0x1e82014c9250082 0x15542d8834b003e 0x302c06a80af0cca 0x3423d851d18e6)))))) (q (q (q (q (q (w 0xa42c58d4d00f2 0x231466484aa806b 0x13e468a80fd06ba 0x20943d98a430e16) (w 0x94c243888f111a 0x24fc00c8b6e808f 0x1c8c66c893d117a 0x235c49b8253008e)) (q (w 0xaec16182af11da 0x25140fc84af0ada 0xa42c5818b00f2 0x24e200cc035001a) (w 0x108201ac93f051e 0x34a400f85b1006e 0x340c0a4401f815e 0xb1400f84a9123e))) (q (q (w 0xabc23d804f1816 0xaec1618029001a 0x24dc1ce8938803f 0x251402984f9003e) (w 0x250c0bc800d0cca 0xd448a401f8032 0x6400f8013126e 0x31dc4a1800d0316)) (q (w 0x2bf449c401f8052 0x216463b8915127e 0x251462787231122 0x4440c580190052) (w 0x7c68d800d003e 0x7c03981b2803f 0x235a01ac4c90032 0x1d1c42886911c6e)))) (q (q (q (w 0x2f7c10b88bd19ba 0xabc47685470752 0x209436082c30b96 0x207443d8a231102) (w 0x250c01a870b110a 0xde15d801f00e6 0x255446c8e371181 0xb0c01b80731286)) (q (w 0x20942ea89450032 0x250c01a870b1102 0x3415d801f00e6 0x3c1421784a2806b) (w 0x92c19a8e2b0072 0x17a416182af048a 0xde014804f08f6 0x1b8c20384290341))) (q (q (w 0xb0c1578203006e 0x27bc23d8c0b0bd2 0xd449b8029009e 0x250a00cc01f0032) (w 0x3400c903d0826 0x7e24081c48033 0xa600c800d05f9 0x2ee201ac151010d)) (q (w 0x223a014c0290032 0x323c45e403796f6 0x2e743b189cd127a 0xabc4768253001a) (w 0x6440d8079128a 0x22f40bd820a808f 0xabc476804708de 0x942578079001a))))) (q (q (q (q (w 0xb0c00c893b1036 0xc0401b872a804b 0x30cc0c58945189e 0x3403981111a36) (w 0xb0c01282af0032 0xa60128029006f 0x93a023c0251271 0x10fc0d681ab179a)) (q (w 0x20dc3f787510f86 0xe4c7c280f9106a 0x251467a8e7d0cde 0x2454450801108be) (w 0x22f410182c5030a 0x11c492893b127a 0x1040bc80290d82 0x9416180371286))) (q (q (w 0x3400c881b04a6 0x34ba006c2af11da 0x1d9445087a90022 0x3f7408482c5070a) (w 0x39ec4e08af514fe 0xb43ce87bd105e 0x614006890304b6 0x58c65140198b4a)) (q (w 0x1e745318d471c86 0x34481825b1a5e 0x19c40584025830a 0x10fc3f788408053) (w 0x1ea4012403780de 0x43a012c7650ed2 0xc1405c829b0f7e 0x11e12d81290122)))) (q (q (q (w 0x70c3438f53182d 0x40f401b8047004a 0xafc45080110052 0x24542d2801911ae) (w 0x6140068903127a 0x24e4009893709fe 0xc04154401980f2 0x250c039818b0a82)) (q (w 0xa4c0068019004b 0xf0200cc1a500f2 0x2cfc40b80299486 0x174201bc939127e) (w 0x7ac62a8141042a 0x1e7c4e681ad0356 0xc042088d2d0f82 0x1a5c79187310832))) (q (q (w 0x4402380370d82 0x228448a81b31272 0x1e41498c65058a 0x344818013126e) (w 0x643038185034a 0x9201bc3bb0033 0x69400c803702f2 0x347c03c8293001a)) (q (w 0x9600690168033 0x24ea01bca7911d9 0x2dbc6de40198032 0x5ac43280a51286) (w 0x228445e893b030a 0xb0c63b88d7127e 0xabc16282bb11da 0x2454101800d1206))))))))) (q (q (q (q (q (q (q (q (w 0x10462b8a78808f 0x1cc06d8943189e 0x2ec4a2800d1206 0xdc481404f8166) (w 0x313c05d8945001a 0xde408a8c550166 0x120a01bc8ed009e 0xdc00689031bc2)) (q (w 0x22f201bc2af008e 0x249427c88a104e6 0x250c161881b0e2e 0x13e38f81a706de) (w 0x14e450806b0579 0x11c01b82c5009d 0x201a01bc91518c2 0x315401b893709f6))) (q (q (w 0x235c006890304aa 0x11e02081f91272 0x23b418382c31a59 0x1ef403c8945055e) (w 0x3448181f9005a 0x252027c93911ae 0x15b400689030566 0x24f202ac71f009e)) (q (w 0x224442c893f02ce 0x62c49b85471fd6 0xdc027807318ca 0x250c1b188d680af) (w 0x240c02a88ed00ae 0x13e0278937001a 0xdc1cd801911d9 0x2494157804f128a)))) (q (q (q (w 0x342bf4019808e 0x2cc23d80370736 0x12bc04a40478032 0xb0c009800d1206) (w 0x252027c0190166 0x240c02780470a3a 0x4c05982c3001a 0x219446b40198032)) (q (w 0x11e00689031286 0x24e446b83131279 0x11c63282770316 0x22f401b839b001a) (w 0x335c5034047927e 0x240c74588810f66 0xabc0e5903d001a 0x11c03989430032))) (q (q (w 0x24b2023c2c311ae 0x5f44e182d302ea 0x356424b81ab0f6a 0x240c016879d0736) (w 0x22ec00888d5001a 0xb1444f80370586 0x250c02080190bd2 0x24b2020c04700e6)) (q (w 0x13e46a88bb13b6 0x3c8c06c8a13012d 0x11c2d786a71aae 0x72415782c30026) (w 0x70444b40198032 0x640c5804f00a6 0x240c05d82c5127e 0x10402380370736))))) (q (q (q (q (w 0xa9c1618013126e 0x92006c00d055e 0xdba006c00d0586 0xaec00681f9008e) (w 0x123c0348cc0801b 0x88c3164019891a 0x344a040258c5e 0x23146be88dc806f)) (q (w 0x1bec43687670c26 0x3c8c09d4041973a 0x11cc34b8b93068a 0x96c62a8980808f) (w 0x11c34b8aeb11da 0x108c7aa8c4c809f 0x1cec0c38b2f14ea 0x19440fa8759135a))) (q (q (w 0x26745e28d3b143a 0x21cc4358a43139a 0x250c49d86f910da 0x13c23c847711da) (w 0x1a5c5758013126e 0x11cc49c8903008e 0x3460489411cfe 0x13e03085de8027)) (q (w 0x760de82c10039 0x17fa029c00d0c05 0x343024055801a 0x17600684c680af) (w 0xb1a030c00d12ed 0x342614069801a 0x1e60068f6480e7 0xd1a03ec00d0105)))) (q (q (q (w 0x341bb4081801a 0xac03d8274801b 0x20e27b893680f7 0x4b2043c4ef126d) (w 0x207432782170202 0x14542898a431446 0x113c436886b10ea 0x2512048c6f9168a)) (q (w 0x76411140978026 0x27625682008137 0xb3a052c2670715 0x53419140af8bd6) (w 0x18628080608163 0x1ea059c2f51ee1 0xc223407b9e52 0x2e623d8936816b))) (q (q (w 0x24da05dc9b9126d 0xf8449b40bd87b2 0x32e1ef89368183 0x24da069c51d126d) (w 0x148449b40d58a3e 0x36e291893681b3 0x24da078c555126d 0x14ac49b40f38ab2)) (q (w 0x406293893681eb 0x24da084c4ed126d 0x32449b40cf819e 0x30e06189368193) (w 0x24da087c4e7126d 0x14a449b41118a5a 0x45e2928936822b 0x24da08dc3db126d)))))) (q (q (q (q (q (w 0x3f9449b411f99e6 0x49e2788936824b 0xf8a094c4f5126d 0x132400441318992) (w 0x1e26480068013 0x15aa09dc4c90a79 0xc401241418992 0x51612b8298804b)) (q (w 0x4c2091c1230471 0x18d4005865d0862 0x52602d81a30c5e 0x24ba030c061115d) (w 0x36cc39241519796 0x59e52b898682b3 0xd618882130069 0x21a0bac0f50055))) (q (q (w 0x151c0b84179878a 0x5d6088817482e3 0x2eea00fc20f003d 0x93400e417b837e) (w 0xb9c3798126803b 0x16520c2c0cf01e6 0x2020c3c45d01e2 0x1320c5c0f3026e)) (q (w 0x4dc4f7404d8012 0x35406d802a832b 0x13e46c780d881ab 0x686064812881b7) (w 0x21640b9c20702e5 0x5940b687c70ece 0x3934138886d10e6 0x2f404341ab8df2)))) (q (q (q (w 0x6c60788086835b 0x32c31641b38196 0x1be450f8afc8373 0x26ac0f6870c837b) (w 0x21b428a85131486 0x1be420d868116ba 0x4a20e0c44b037a 0x3dc05d80750182)) (q (w 0x44403ac0c9074a 0x1a0411a40f78272 0x168c0f881208273 0x15ca090c5c30b92) (w 0xaa0e1c7230fc6 0x6e20e2c62d017a 0x1c8a0dcc5af0d52 0x72e7298bdf07d6))) (q (q (w 0xe20e7c68107d5 0x32c060857b0a32 0x377c2d780310c5a 0x144428687cc83d7) (w 0x806065857a83f3 0x2fd42bd810f05d1 0x494175410f83a2 0x43a101c6f10b6a)) (q (w 0xefa101c20307a2 0x626186868f0312 0x81606085b50c59 0x3241028adb0249) (w 0xe40678990840b 0x81e0dc8ddf0af6 0x4c2012c0251321 0x2c56d89f3004e))))) (q (q (q (q (w 0x10c45618594804f 0x2b6c4f981d901d6 0x3ae22e800b1366 0x12a2098c0cb010d) (w 0x263449e420b9a52 0x1792107c3c5127e 0xe9c1d88faf033a 0x47c13780390952)) (q (w 0x30430d80c301da 0x83c113865f0196 0x1c6c05c8127010e 0x3b410540c38202) (w 0x3b608080b9044e 0x30c076832b127d 0x2e42a18087024e 0xba2061ca410202))) (q (q (w 0x1c9a076c12913be 0x3fc4d740c38186 0x2074061857701c2 0x21d434086c31446) (w 0x1bec1158a6510d6 0x151c4b480370c92 0x2a1454a40e192aa 0x15dc07f80e102d6)) (q (w 0x299406182170d86 0x7843d88a23103a 0x21b443588750a8e 0x13e408085390456) (w 0x30e4462871b0df6 0x255401b89690c6e 0x72c07189ac81ff 0x1b0c511881d0aee)))) (q (q (q (w 0x2754532886b10ea 0x78412986490df6 0x40429c88f50a8e 0x18dc38d82ab09f2) (w 0x3fc4aa803712d2 0x353c27c810101c2 0x38656489690c96 0x18dc07085310e25)) (q (w 0x304c2b3829081c3 0x314353804e823f 0x12941a78dfc818b 0x24e20cec05d001a) (w 0x46c0d8420b9482 0xcc5f5838a8237 0x260058a0f0012 0x7340ae838b000d))) (q (q (w 0xce2a389388017 0x6c651a815d8e46 0x21644618173118d 0x67e0cf813482e7) (w 0x24144788edd12a9 0x7e00f89f0839b 0x21a107cb850539 0x307210ac0b91a56)) (q (w 0x83a111c8dd19aa 0x33c5fb423598ca 0x2f40948205840a 0x8e606482e6817b) (w 0x77e49e81df0355 0xbe423c81650009 0x3d8c3eb8e4d0b56 0x24fc5318cd9127a))))))) (q (q (q (q (q (q (w 0x8fe0d58918800b 0x1a9c0c980570bbd 0x95c19c41939bde 0x37c0448a0e849f) (w 0x105c086801e81bf 0x7e58f8d4b0ce6 0x1462137c83b0df5 0x3241d2427183b2)) (q (w 0x7164ca81c484e7 0x37a13ac0f30071 0x3c0400580090caa 0x26133853501b2) (w 0x21645118ca1003d 0x21ac53187670ea6 0x7a005c86d10e6 0x11c476e40df8b02))) (q (q (w 0x33c079812684ef 0xa3e2cf892c84fb 0x268a14ccd89159d 0x36c24681e106ca) (w 0x321206dc4f90a6a 0x1d6214ec4710a0e 0xa7466042a99942 0x298c5178ca10b8e)) (q (w 0x3674436825704b2 0x5ac238859f0dfe 0x33040b785c684af 0x37c4aa416f84b2) (w 0x21cc42c886d0ece 0x37a157c86b1446 0x21cc42c886d0ece 0x236206fc86b1446)))) (q (q (q (w 0x332159c8dd0882 0x1d9c5318aef157a 0x1c5c08882b48577 0x8461088bbe856b) (w 0x7160f282390389 0x5d20d6c0f50359 0xaa20bac7171e96 0x262c14a41e595e6)) (q (w 0xa5666287d68473 0x260a0b4c1690b89 0x21b451784fb164a 0x582154c875103a) (w 0x1463e3848f00a2 0x5a62cf864102d1 0x3304248827f1ed5 0x160465487d704b2))) (q (q (w 0x7946508a2f0b3e 0x28bc02841e594c6 0x1434120405188e2 0xc241a185f68483) (w 0x90424684d5042e 0x1f1c5118ec5103a 0x21ac43a8113145e 0x9062a3847110da)) (q (w 0x1c026427f89f6 0x3c045dd8311065e 0x99c38b853503f6 0xd2026c715067e) (w 0x1c54530829f01de 0x13201ac71704ce 0x23ca026ce130766 0x94c12c8b39002e))))) (q (q (q (q (w 0x3be14e80178fae 0xaf64d1833b050d 0x24bc49681510355 0x28bc14e81e48357) (w 0x261c0498156853b 0x2642ba40938ef2 0x32cc47640998a92 0x3574004871482af)) (q (w 0x55c49e40098a6e 0x1be44358a2302af 0x3b7215fc93f1206 0xafc4b788fd034e) (w 0x353438b80091206 0x1b92004c2a31aba 0x150c180808718de 0xafe49e8b1f1a96))) (q (q (w 0x94c161ccd91301 0x35544ce82d4858b 0xb1e37e886b1446 0x2494032833b0abd) (w 0x16e44c0898713f6 0x21b43d888d704a6 0x1bf4435899d1446 0xb4e2388924859f)) (q (w 0x21ac5118e53059d 0x24fc169822b0dfa 0x1c5c06c800911da 0x2a167c9451a9a) (w 0x54446a859f03d2 0x2a0f4c86b125a 0x18dc6be400b8c72 0x2c1558719118a)))) (q (q (q (w 0x2e16186e904aa 0x2c7c066854302f1 0x11bc16ac93d02f3 0x2e00586f885af) (w 0x1d9c51188d705ae 0x24fc37c886d10d6 0x357416780d90012 0x1d4c1b680da81b3)) (q (w 0x21b40f48079145e 0xb4c46b800b0df2 0x24167893f01b2 0x264a28d5d1a9a) (w 0x2e49684551a95 0x157c14281f105fd 0x35a203cc70700ca 0xdac03185d300ca))) (q (q (w 0x2d44086823880c7 0x2bdc67785d11456 0x2a032c8db119e 0xa04482400b946a) (w 0x340c732905481b3 0x2e1460e835d001a 0x26b2006c71b0c6e 0x151c4c3812b09fa)) (q (w 0x3427c810119ba 0x30c18083071216 0x255c2dc8ca1044a 0x25a446f88ab123a) (w 0x288c4368a6311ee 0x21d440e886b133a 0x1292006c0090dfa 0x36e38d84a1041e)))))) (q (q (q (q (q (w 0x82c35a8721167d 0x2427c81010362 0x43402e80da821b 0x288c43a881d122a) (w 0x3400486fd10d6 0x3663282b70146 0x574105872106fd 0x43618380c281b7)) (q (w 0x4ae47b89571216 0x16002825311d9 0x82c46b86b50e42 0x21b41cd848702ba) (w 0x21d440e886b1446 0x12a20d8c0090dfa 0xafa0f4c3731cca 0x24fc37e886b1446))) (q (q (w 0x1c6c5c281e91366 0x31940d881010172 0x36a006c2b7001a 0x36e37e886b1446) (w 0x3cda0d8c00d0012 0x43416341e9985e 0x288c09588ed1206 0xadc15386fd10d6)) (q (w 0x360d8800d0012 0x23b4086c10d1205 0x26cc2bd82e48257 0x68406080cb0c46) (w 0x80a0d8c71b044e 0xac0e882470666 0x44608880f5132a 0x6c411382730175)))) (q (q (q (w 0x2412088c1110363 0x80e4ab88f1058e 0x94c5a1833b1301 0x23c445288d913a6) (w 0x1c8c3c281ce841f 0x151c089824100a2 0x1ec4238820f09f6 0x1bf44358a2310da)) (q (w 0x49c0678038844f 0x89c08841318262 0x3400482c9124a 0x11c410741118c0e) (w 0x1bf443687b11252 0x6442c0818c841f 0x235c4768721124a 0x19e43b4879906fe))) (q (q (w 0x35546c88bdd1b1a 0x36c101893f1206 0x21b40d28111054e 0x1bf4435899d1446) (w 0xaba06dc00d0012 0x255424288d91942 0x4464368a6312ae 0x31ac0f881f9076d)) (q (w 0x94c2708d771686 0x2c7c47a88a911ba 0x1a2467342038e0e 0x2d0c635872303e2) (w 0x13840358d771b4e 0x25a446f88ab04a6 0x37a11cc20311ee 0x21b453186391942))))) (q (q (q (q (w 0x1f5c1128cba81bf 0x22ac2cf825300d6 0x1ec447b896911be 0x235c06f893c8483) (w 0x8e42a6854b0482 0x28bc16489250222 0x2674511886d0f62 0x1bf443a881d10d6)) (q (w 0x44606d800d0012 0x240a005c00b125d 0x152c005824102ae 0x44461480d90a9a) (w 0x21ac511899d01b6 0x2400686fd10da 0xc1c081400b856e 0x32b47488bd304b6))) (q (q (w 0x36608081b0801b 0x17c3b289fb06bd 0x35640e5830f04a6 0x23ac46a88bb113e) (w 0x21b43d88227041e 0x21ac51182170e4e 0xb4206dc22b0df2 0x99c4c88bf10112)) (q (w 0x89c06d892e8113 0x2aa439383010112 0x21ac51186070592 0x2c0048c650df2) (w 0xd442d44089856a 0x22401982b481b7 0x34fc1af40338012 0x1d941cc88c51026)))) (q (q (q (w 0x2efc58f81cb04a6 0xc342a382b30456 0x2e416a4089861e 0x1ec406180890202) (w 0x12c4358a230ece 0x1bec4368a630066 0x22a2044c00b0012 0x1ec406f88c501ba)) (q (w 0x58c20e40c390da 0x1844411861302d2 0x88c4598cf11ca6 0x30c6768cd511ba) (w 0x288c436876714c6 0x224492820310d6 0x267451187b10592 0x12c43a881d10d6))) (q (q (w 0x1bec4368a630066 0x233a044c00b0012 0x224061c8f50d7a 0x1bec4368a630066) (w 0x162044c93f0016 0x18e46c68547037a 0x2c7c33980cd1c0a 0x21b43b388c1118a)) (q (w 0x16637d886b1446 0x19cc180817b13e1 0x13ec13440cd9a96 0x33449e40dd88e2) (w 0x21b443587671446 0x24fc04480330df6 0xcc08689388067 0x2437d886b1446)))))))) (q (q (q (q (q (q (w 0x72c3c280508113 0xa52028c4fb17be 0x23c45e89fb02fe 0x2f7400081cf124a) (w 0x3a445e9825b060e 0x22449c89031b22 0x2674511886d0066 0x2c00486fb10d6)) (q (w 0x142000c93f11da 0x21ac511886d0a8e 0xce16080008017 0x1b2465e839f0029) (w 0x7b40ad8021035e 0x28fc07287cb05fe 0x16e40b588130eca 0x21b4531870704a6))) (q (q (w 0x2674439879f10b2 0x1bec4358a231ca6 0x29343248248802b 0x5ac00a867f0ede) (w 0x230415c88d904a6 0xb24050870711e2 0x21ac511886d0f62 0x5446a40218df6)) (q (w 0x2c63280519176 0x1bec16480a10456 0x260403c89fa8113 0x94c2c08cc500da) (w 0xaa03cc7b1145e 0x1c6c0dc80f5021e 0x1e2047c9950b5e 0x1d944c380650f96)))) (q (q (q (w 0x36347298bdf00a2 0x21ac5118873139a 0x3dc04786fb10da 0xb24050808901b2) (w 0x2400080330042 0x8600082b911da 0x27c45888147003d 0x1ad424288d91942)) (q (w 0xaec46e401f92aa 0x261c3e587f700f2 0x394c5ef87650e8e 0x21b44358a231b1a) (w 0x5447a40518df6 0x196159822b16de 0x23d446e8d8d0029 0x19408080b902f2))) (q (q (w 0x1d9c164848700b2 0x21b4531886b1446 0xa7447a40158df6 0x21b4159800b00cb) (w 0x30a044c86b1446 0x54492808900a2 0x1bec4368a630096 0x2401982b90592)) (q (w 0x24fc01080010142 0x21ac511812a802b 0x2400a89390df6 0x306400584548043) (w 0x21ac51185471482 0x234403c89008017 0x1f2c3c28799001a 0x42c3b289870ed2))))) (q (q (q (q (w 0x288c3c78d8d1ca6 0x1bec436886b133a 0x24e4010800b034a 0x2400a86fb054e) (w 0x260403183e88017 0x41c2af8c5d00da 0x3cd445b88d1147e 0x1c1c00580951fb6)) (q (w 0x24e4439879f145e 0x1bec4368a630f62 0x40508015054e 0x2e42005c0210012) (w 0x160466782ef02da 0x33346aa8bdd1b1a 0x2c47388cf11d6 0x288c3d889390042))) (q (q (w 0x5437d886d10d6 0x33340f2400b8012 0x415c800a801b 0x9bc4f84001927e) (w 0x35f2005c9550d6a 0x4941598c7d01fe 0x2e1c2cd85b30b62 0x1bec4358a230faa)) (q (w 0x56004848700b2 0x1044f880e10c01 0x6fc051801510c6 0x418a826d05ca) (w 0xaac37d886d0ece 0xb940df8c650016 0x24000831504da 0x5615580008017)))) (q (q (q (w 0x2e0058009202e 0x5ac40981070ab5 0x236449488c100d6 0x124c0e24021914a) (w 0x1c9c10b866f0432 0x288c2d782930e46 0xce18a826d10d6 0xca028c0c9011d)) (q (w 0x243ea80510a8e 0x2d0c03580da8067 0x3cd445b889b11a2 0x10e40d640519fb6) (w 0x265401585b50c5a 0x32409280bb0072 0x3741084059819e 0xcc0eb809b00b2))) (q (q (w 0x9b45de8bf105ca 0x8402883150faa 0x21ac0008015012a 0x1be443687b1145e) (w 0x7a010c0090016 0x255446c8929001a 0x21b43b387b114c6 0x21ac511887310b2)) (q (w 0x2e340fc400d8df2 0x2ca40b586e90b52 0x37c05388c51026 0x1ec45318a2f0e0e) (w 0x27c446e401f90da 0xb940df801f19da 0x14418a826d124a 0x840068015012a)))))) (q (q (w 0x21b451787b10ece 0x2400580010df2 0x2415680008013 0x2e18a82e48013) (w 0x24fc00082a30011 0x8d42504001928a 0x13e4337819d04ba 0x17448a8b3f037a)) (w 0x7242a187150c6e 0x24e437e8875103a 0x4c0010ad2 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139654957236345),(2,4650184531347846014408232254301364062708629557),(3,734173611150237787),(4,42041703716995521710733181964304457841),(5,102816619577514),(9,17114734827),(11,567650143538295516147989208409871003066396),(12,841827035144225535294028587026),(14,8892375588604059369636),(17,224855228514332),(18,71939794188743396801601717),(19,72846562340419668203036763),(20,1878139599186608225),(22,229256563482677),(23,945896811412502724753870299167),(24,1071986469458370723),(26,1139543212580888757),(27,120),(29,13020446739),(30,693329840980653572514457526280),(32,579425458261770347631008907306),(33,10182981076687983411221),(34,9408979020254696702164),(35,140203907703015),(36,8892344074404737130656),(37,107603032030833776471711840),(38,9408979016955557535925),(39,8781695141208057798856),(41,128108541313192),(42,131957033582760),(43,131957033337000),(45,100067035119783),(46,123159866572952),(47,1387137824704372755),(48,76169706090039430430900260),(50,1032512721639614433491262292021),(52,100067639099544),(54,12544222866021097578525),(55,13355929156956256428111),(56,4464603000533191827481),(57,123159866671256),(58,71032509312012998002548826),(59,481938492147515469),(61,918840988759589026),(62,67707963425193848760467637),(63,1080992561818968124),(64,72846082666534654857969816),(65,999914579554418778),(67,999920077649821786),(69,12483723315),(70,1148544913606402223),(72,2576175541247758933314062388731928),(73,970638685428698071899220148242),(74,1144037462735388731),(75,16175161470),(76,871603482987010578786864742431),(78,8301994212603360493704),(79,36573142359167619555549221),(81,14295916665),(82,102816485294239),(84,140203505017057),(85,1261041432714747912),(86,29017651170518961222033452),(87,8892371093803075444872),(88,140204713058491),(89,38388006810105460289937467),(90,13209336986884242743331),(91,17114685665),(92,14295916634),(93,14161297498),(94,596758434229871177646676074586),(95,871611341558262914637089013792),(96,129206240960602),(98,77077728922108872080769224),(99,8892402629447505428653),(100,102814874558554),(101,129206509461594),(102,115465772058179096544157803),(103,102815008776282),(104,9408920470160737263799),(105,123709890928730),(106,123709890592858),(107,114854815871939288167710774),(117,72846562340430114905874595),(118,586850077289837352608813236314),(119,4650189992481188519971428439843769071732146229),(120,123710025097306),(121,123710024704090),(125,563016477834649641),(126,15385147566257502584885),(132,116012101099610),(133,14094708658021262049311),(137,1697926885017354271),(138,121510330343514),(139,121510330736730),(140,70126220865768382243831944),(141,8302025740549933785178),(142,1148557008637173947),(143,8670929096824988254372),(144,881445951772531728233001189404),(145,14094681636423095124008),(146,873801142919979098),(147,999920077649428570),(148,990907380299677786),(150,520009945263184042463282894520155323465752),(151,93702376777096021894504476),(152,71032583247635570348114010),(153,927844339387990174),(154,1058472919918264490),(156,91883048272674323580682280),(157,8265136757101452034139),(160,1144036914724323419),(162,93090387505633541348417560),(164,42041663162083764579148361153559978075),(165,1878059873988960291),(166,140203907621051),(167,819750800968704165),(168,1080992567657341012),(169,4464553468634677567541),(172,14353287334229856206878),(174,1720498211481567323),(176,12765570287955625025562),(179,14463967798669093486622),(180,195720250761257),(183,59157542074355938311269647907220111388),(184,126941897095534071480279092),(185,21344365212787751549927049763134543256175387353630267773616162),(186,16980516954),(194,8302025729553475035226),(195,8892344074404334141530),(196,69825901027375),(197,72846082657523053999882330),(200,1396218143227437094),(201,631421964255730988364684902563),(202,1085498917339799713),(204,8781695141208057634985),(205,8117540287063193460898),(207,8671010159969147633827),(208,8117513259417175564378),(211,14228111443),(213,39881586482317881141504172936414167093),(217,8670983145520021233754),(218,123159530414173),(219,127007687352483),(221,8892389113150460780705),(222,4464621033075992436809),(224,314474553374970578961829535784),(225,63477776803668652438138525744672522332),(227,128651250049116),(228,17114652894),(229,118488824206725254811992119),(230,70730425426570422969434194),(231,1765480880501809182),(233,9372081019710080008285),(234,71032915225967506482290846),(237,8523323606392395554974),(239,4746383462899952811521838013808693),(241,140203505025255),(243,115461787755116711727906910),(244,4523497335070440032137844368801940),(245,8781713157805925949530),(249,309521583996694874627164569625),(251,1139532216055521461),(256,1058457525681610842),(258,8892393622245230207066),(259,8707921675709484277850),(260,14094645607625941917732),(261,1720498211481411646),(262,1720497661725335607),(265,102816284008602),(266,8191345279406614052954),(267,210015244501039),(268,7748813913771533134155704107974702),(269,63476924660172652652432292556778651694),(270,13135477955743474704419),(271,1085498367181136041),(272,8458710699116307488826641302667292),(274,14094708658021262073903),(276,1148550411231764649),(277,572023680713580623),(278,1878057675569782834),(280,107603031922717144818294820),(285,11437553339481406758953),(286,113262248517802),(287,313093010721609378418803020979437203685429),(289,72846562326919314882822318),(292,762608544921934816372033208356),(295,218257487732787),(299,4464594001031323885609),(303,563016481055924269),(306,1711436585461620827),(309,594281344819665946943241633928),(312,8670843517437354533023),(314,1013432525530710106),(315,4464594001031323934775),(318,8302025740548591312986),(319,113945944476134960834240597),(324,113262248476826),(326,8855491114249071943764),(327,128657088340052),(332,63476924660177488761593155094523035678),(335,995395035397914781),(339,102266796671027),(340,7647300350136581566321160947875916),(344,65139636487752002157112567365844262937),(349,126042692117933022031593550),(350,51177732254419123215292340657860214818),(353,128650981294130),(354,1053908838761553973),(355,314473344153926488061481771058),(360,842272647664648340),(361,14227824723),(364,1148557008972808379),(365,131956831289443),(377,881511234578519723293373120548),(399,3984960624771434192937),(402,1531292598487629901),(404,12483739699),(406,7822320299547501936693),(408,7951638009809082923635990128345118),(415,2089050),(416,1040456322788008085),(420,14966718623),(425,9408920470160737566903),(426,3357681261968605069340),(427,8892402629447505420493),(428,8892389116999288594608),(429,563016481123344475),(440,8670987645269814190234),(446,14295916706),(451,1878132994398232667),(452,71939794188743397942329500),(466,129205166956698),(480,1711506412973899873),(484,32342123319908009335046172),(490,1324112719359836199),(498,13578415989046484197455),(526,2576101250941131395784070798860322),(537,12987016787981905911887),(546,132503701938336),(548,140203504967863),(554,9371900854832250650687),(556,563016479982190621),(563,1603410121479561269),(570,8892402629447102455981),(575,2072669),(581,13909417057456738754619),(591,8302007725049832013983),(593,8892375605648435757214),(600,1013431976714739865),(605,1085491220020011161),(607,762608544922074427960481693732),(620,623994324130717185556929380549),(621,7018411948854286449054533474811925),(625,2072781),(628,8670987645269411512482),(663,123709890928812),(666,139103322218668),(668,139103053717676),(690,69293758047160790948467864244087668764),(691,8670929096825860694165),(692,17114652897),(696,1085497268139327661),(700,9372081028507381792864),(701,13825990843),(704,229253879078947),(707,900812289283104805),(710,563016481458839637),(711,126035128889809657284673589),(713,6896328777757587974243245244186668),(732,14094708658021262073887),(736,563016479579480093),(743,14094924830806597451855),(746,140203907670203),(749,8892393620598916128926),(750,14094645607626344620073),(783,1711436583984865309),(807,1711436585461260333),(891,114856217842503288603115616),(925,213859441066002),(929,218257487577106),(930,220457182003228),(940,213310356422684),(942,217708402933788),(944,222656205258780),(946,213860246470686),(947,3416427),(948,217708537167902),(951,210015244394575),(952,38386272807148185243189276),(954,3252501),(959,29017651170518961221894172),(960,3514649),(969,3252517),(972,3252519),(975,3481897),(984,3416373),(994,1013431976714698909),(995,3416411),(1001,9298212978621948969053),(1002,12550856858),(1003,229254751731762),(1005,59152836550375828698353982977071194140),(1006,3252549),(1008,3187015),(1014,3481929),(1016,3187019),(1017,3219787),(1028,10403119255),(1029,1603340847884378153),(1033,544964695325745172),(1038,3514721),(1041,66527702040612),(1046,208915598319661),(1060,37480832969676653955743772),(1061,3187055),(1068,3481969),(1070,227055728476210),(1072,76171182144862937689981130),(1086,68727597793340),(1191,1459212463790161989),(1216,66527030820914),(1219,215509513912350),(1220,2877989338365145890834),(1223,1720444884026351671),(1224,104466155479194),(1228,66527836299302),(1229,195724143591522),(1230,3383607),(1236,1878060422268362788),(1237,2804125800877313556508),(1238,216059135492124),(1239,2878034374362090684444),(1241,13020651699),(1248,11437445230550093021225),(1254,3481959),(1259,208922913775708),(1267,3383659),(1269,1630371791967707210),(1271,132507192058014),(1277,26374594578),(1279,195720318345252),(1289,1040455773703495846),(1292,195719982514212),(1297,3383679),(1298,572023679438250039),(1303,3416405),(1307,3407993),(1311,544968543952085028),(1312,1720444883154198590),(1313,3416445),(1315,68727597662268),(1316,140203907670206),(1318,544997684701659216),(1320,1603350194404778020),(1322,208915598368813),(1323,210015244378174),(1325,3449209),(1329,3416421),(1330,69827109437534),(1339,196819964190790),(1346,1387138925356941332),(1356,1603340847884443689),(1360,544986138151632964),(1362,69827109306430),(1365,9372081028507381481530),(1368,17114579127),(1370,10330505466592283009044),(1380,16980517077),(1383,945824577541351404649922805790),(1385,68727597793372),(1390,544988887333380116),(1393,1603340847549161545),(1404,1603350193397932105),(1409,13208922725544896036974),(1411,195719647174733),(1416,195720318378020),(1421,17113669727),(1428,1387141674136051732),(1429,1697910941091815477),(1433,4464526443738177118233),(1439,12987016787982040137801),(1440,13208364209366475661353),(1449,131956831281259),(1453,108208232837426736717086790),(1454,68727597834332),(1461,1603350193397997645),(1473,1657393389933281360),(1477,208923115102300),(1480,1387141674538803236),(1485,3984960623671788322857),(1486,15705358435),(1494,107606351922296704683540516),(1495,167680758104094),(1497,8892402627797768020144),(1498,1080980467190964308),(1499,123156108107928),(1500,139654890127590),(1501,104466155479210),(1502,129205368479907),(1503,572023680512303195),(1504,1720444883825385566),(1506,1711436585126076507),(1508,13577312606038266601520),(1511,767545795976875503422183637020),(1517,11363757328498918924313),(1518,1720444883153936415),(1519,1720444883153903647),(1520,1396176911071592495),(1523,1711436584387518493),(1527,1878069767647297565),(1528,1058450378587521197),(1529,132507057873052),(1531,132507192090782),(1532,1603350193733214249),(1540,16980517099),(1542,65289853509024612403929224),(1544,8265096218102433816648),(1545,129206912049330),(1548,1720444882952609847),(1549,1711499815500619836),(1550,195720318378052),(1553,13135225823437870047300),(1558,126458804101314),(1562,8670987650768714547362),(1568,10920801280799883427865),(1569,13135135722857952739382),(1576,571996610686721521227194974366),(1578,1884259),(1580,15385620501941931622450),(1585,12544222869319833788441),(1586,16980467925),(1587,1144030867007455301),(1591,1067457577842262189),(1596,104575551794423932041486355),(1597,152287461081116),(1599,1139527817135734856),(1600,959373385405841557),(1601,7971868490305941762695229778575413),(1609,9372026955621683495024),(1611,138554371817629),(1616,195720250826797),(1617,218259165700130),(1620,213860716535842),(1630,1603340845535633449),(1632,3136257265096450080786),(1644,1917027),(1646,14094897809208430526543),(1647,544986138151395347),(1674,13135135721761327120452),(1689,1711436585461309485),(1690,138554573168797),(1691,178675740147740),(1693,1711436584387567645),(1699,1878059875398467634),(1700,91889283267630803605291016),(1702,16980386005),(1707,140203505017022),(1708,954862088324022309),(1710,16980467937),(1716,26106159122),(1718,8781708641010212880551),(1720,116556621914203),(1724,1080956278068961333),(1726,544994935116832809),(1732,14094708658021262049327),(1734,1720444884227989583),(1740,2804179850670448672796),(1748,88255385108873683681992741),(1749,229256563843149),(1750,14021128846211247677481),(1751,104576178997238185388007450),(1753,1751970081485447198),(1762,1711436583985127484),(1771,111225344855135438992965641),(1772,195717969240100),(1774,1720444882751307807),(1775,1062978720179380399),(1779,881445952768691939758376714258),(1788,572023679639838782),(1792,195720318345284),(1796,17114652847),(1799,8892344075504718618825),(1801,16980517089),(1809,1085498367919587497),(1819,1603350194001715241),(1824,208915598680141),(1825,195721459228708),(1827,66527030706212),(1833,1720444884227645487),(1835,1711436583582212125),(1838,11476992165),(1847,1720571878760570927),(1850,195720317820963),(1862,1720444883556900943),(1863,878304192523108507),(1864,1396185707433091110),(1882,1080966173539803194),(1890,68623971425746554798507030023783464990),(1895,72846562340430115979526305),(1899,544989436485001271),(1902,544994384287326263),(1903,8634112153374935605300),(1908,8892402629995650449564),(1924,1085494517682479270),(1933,1384502),(1934,17114734817),(1937,17114710175),(1945,131407411994782),(1962,1765453939111059511),(1965,29017651170518961557438492),(1969,195729177788484),(1971,945893793783976132502522200126),(1981,1085498367919390911),(2011,138554573144173),(2015,8634085149369223168093),(2019,9372026982006338297924),(2055,14462747292383817719863),(2057,1135006073419169829),(2059,1144037463138140328),(2072,132504977023134),(2078,15704498285),(2079,8892344074404938457247),(2080,66527701794852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2438119 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121c004839b0009 0x207443681c90a86 0x319449c86fd10ea 0x446b8569067e) (w 0x207423f8b3e800b 0x12004c6fd10ea 0x2c6c00440058582 0x8fc63f4009837a)) (q (w 0x18dc46b8009090e 0x36000833f0e2a 0x341cd81df1275 0x121c46b833f1272) (w 0x35340008c65000a 0x10d40c98c34800b 0xb6479185f30072 0x15a435381e30b5e))) (q (q (w 0x23aa006c1c91c12 0x1bf443682c500ca 0xcfc38f81a7001a 0x36002800111ae) (w 0x24a44a9859d02a5 0x446b833f11e2 0x24ec6418092802b 0x10cc66f8c630132)) (q (w 0x28bc53188ed09f6 0x69c16c82a718b2 0x7e46b833f0e3e 0x5440d5828d0379) (w 0x1b400b40219256 0x235c19f802108e2 0x298c00f8b9d145e 0x21ac4ce8875103a)))) (q (q (q (w 0x400a86fb10da 0x69c0778924802b 0x1bfc4368a63145e 0x2e7446b833f0e3e) (w 0x5e0008015016e 0x1649f8005001a 0x3194006c1a71301 0x1200fc0010e3e)) (q (w 0x284c01c40058556 0x1a9c2d78f230292 0x860e48e09067e 0x24fc4368a6308cd) (w 0x235c00280210dfe 0xb6c00f40338002 0x319416c8015054e 0x5ca00fc0330002))) (q (q (w 0x5b40b288c50012 0xcfc4118d151afa 0x1c5431b8487173a 0x1d9c3e38873002a) (w 0x21b4531804b0066 0x7c00088d70dfe 0x19bc30a4009800a 0x208439883c913ce)) (q (w 0xc041818305059a 0xc7c54c82f105de 0x47431b890b1736 0x94c4b0833f0e2a) (w 0x231c4b48257125e 0xcc00f800911ee 0x446b8005067e 0x5625683c28013))))) (q (q (q (q (w 0x15a400b8d4d0011 0x2649f80010012 0x241908d5708cd 0x1437f886d14c6) (w 0x5e49f800111ae 0x24ac45384fb1665 0x9ac196401f92a6 0x6c02a8a770702)) (q (w 0x21cc4e6801f00e6 0x31940d382ad0dfe 0x235c19f871f0892 0x2ac419087310cde) (w 0x1400b80010012 0x5c1a98008800b 0x346a680050002 0x2e74068890304aa))) (q (q (w 0x1c7c0048017000a 0xadc002c00111ae 0x1bc41a082908013 0x7240db834918a2) (w 0x7fc0fe81f71c12 0xa8c38a87170a72 0x24f45a98b02801b 0x3437f8873139a)) (q (w 0x40028c650546 0x31543eb400d8012 0x1ba44cd829e802f 0x21b4531801704a2) (w 0x1c5431b80210dfe 0x4ec38f81a70546 0x1c5c271833f001a 0x11400280090002)))) (q (q (q (w 0x2262004c001001a 0x98c13088eb0032 0x21b451787d704b6 0x7840d382b90dfe) (w 0x14d45ce82a31206 0x15a46ae804d0a62 0x1438b84f90012 0xcf2000c0010e3e)) (q (w 0x401b40098af6 0x3200bcc09001b 0x2894484401982ea 0x2cac46b401f91ea) (w 0xb4c37e88ed19b2 0x3415b80191592 0x8600b82ab006e 0x22c3eb4033a02e))) (q (q (w 0xb4c5ce86ff10da 0xcc1908ac91492 0x6400b8037001a 0x55412581dc8033) (w 0x2edc1508445067a 0x9b400582ad1012 0x5c00c83150faa 0x2622005c2a3001a)) (q (w 0x44c0a5803f0796 0x2b7410c816109aa 0x21b43e384fb08e2 0x1c8c34482171482) (w 0x151c37e886b1446 0x356425f8d7c802f 0x22ec475828f04a6 0x84383801711aa)))))) (q (q (q (q (q (w 0x6637e886d0f62 0x1b0400c827f1259 0xb2460486fd000a 0x24e4002800b0066) (w 0xa9c1614019928a 0xb4c00c80b10026 0x299200cc0050016 0x5d2010c54b0d12)) (q (w 0x1456480050032 0x1fe41544005806e 0x1dc08986891b66 0x13ec23886f9177e) (w 0x23c447a88eb0a8e 0xce60480348033 0x24a44aa82771209 0x7c00b8454806b))) (q (q (w 0xd42a38df91832 0x64380886b1446 0x25bc13b8910802f 0x1b0400b88fd126a) (w 0x40198c0902ea 0x24f200bc00b000a 0x69c47689031dba 0x302401980170e3e)) (q (w 0xdc00580050002 0x145648000800b 0x10a000ce13006e 0xa1c1b482f118f6) (w 0x1ec40b485c71722 0x160b5859f14c6 0x3b5a000c0010019 0x44a1400b88e2)))) (q (q (q (w 0x1f140c38274801b 0x91401580d5027a 0x11945d98357018e 0x5e34a85af0bd6) (w 0x6611285dd1169 0x964660809f1c8d 0x2dac3ac8ca91302 0x290c4168a630b82)) (q (w 0x21b42c086f910da 0x2fcc102401f8e02 0xe0c1d040338192 0x1ff439d845106c2) (w 0x5ba01ac0230eb2 0x16043eb882d1cae 0x10e5318a2f1486 0x1162d083250579))) (q (q (w 0x112025c69503d5 0x10a022c6e70b46 0x1bf443686e90dd6 0x10c022801e8087) (w 0x28bc3d88a43105a 0x235c00686fd10da 0x137200fc037124a 0x204c1e7803f0aa2)) (q (w 0xa6014886c8087 0x2e0a022c0011771 0x1364c381cf0ede 0x146129810b1ca6) (w 0x15623285eb0db5 0x27bc05790311765 0x12b425d903f0036 0x7c43bf40598bd6))))) (q (q (q (q (w 0x18e07485c5160e 0x1b240d7839f0fb5 0x298c0f882330b92 0x21cc3cf885910da) (w 0x9942848d990df6 0x1c34074822b0916 0x191c37d886d1486 0x42c14c406596ba)) (q (w 0x8740c6406b860e 0x96c1838e911b12 0x298c4d68d990f2e 0x21ac4ce8a2310da) (w 0x4f4004406d8df6 0xd64371802b08ba 0x1240ca821e8013 0x1de31182e880e7))) (q (q (w 0xa5c14d872118f1 0x27ec3cc83cf07aa 0x42c02687690fe6 0x1b1c37386e90b42) (w 0x7c40f68e431046 0x21b43e38a630c8e 0x394c4ce887310b2 0x142437d886b1446)) (q (w 0x8ac284806d16ba 0x21b4521870d01d2 0x1365ae86470df6 0x1b607380e90515) (w 0x562f584650029 0x93c124800510b9 0x544908dd90022 0x171c6a4835d001e)))) (q (q (q (w 0x1d843ae859f0f5a 0x1ec453184871092 0x14ba002c00112e6 0x17ac02c84650ae2) (w 0x19c15688ae801f 0x310417940158002 0x63c00181450b46 0x5ac10482370352)) (q (w 0x1eb43ee88bd0007 0x19443b0875d0f36 0x288c006861f0ca6 0x298c52187b10f3e) (w 0x1bec436887310d6 0x235c2e5801f090e 0x153c76240678526 0x5fc38489871946))) (q (q (w 0xc0d48a3f0b72 0x1e7c3d88a6302d6 0x21ac4ce8a2310e6 0x1f743cd89ad0c7a) (w 0x1d843d682370eba 0x21b4521861f0ca2 0x6445e86530df6 0x1e7c511899d001a)) (q (w 0x1bec033887310d6 0x235c2e5801f090e 0x153c6d78a648033 0x16e45428987007e) (w 0xc10486e71ad2 0x1f1c3d8816b1afa 0x267451188730f3e 0x1e6c3ac89ad10d6))))))) (q (q (q (q (q (q (w 0x1d743ee87610f5a 0x298c2848a43105a 0x2b4c28586fb10da 0x342e58487117a) (w 0xe46b801f0032 0xa0c651870909b5 0x4412781451026 0x1ec407d816b1bb2)) (q (w 0x1d143c3875d0f8e 0x290c6d6882d0c3e 0x6637d886d14c6 0x388a001c0031289) (w 0x17b431b903d0d2a 0x1a5423a8008807f 0x93449e89030b5e 0x121c07e893f0bda))) (q (q (w 0x15b4436802d003e 0x13fc31b81c28013 0x288c4368a43178a 0x24e443a881d10d6) (w 0x288c0ae820b0e42 0x9342f6800910d6 0x16e466e898680cf 0x390447b8217135a)) (q (w 0x255c15584ff0a8e 0x288c001800900ce 0x21d440e886b133a 0x21b4521882d0c3e) (w 0xe37d800d11ae 0x15b437d80fd10d9 0x25bc4bd801f090e 0x2600088d7012e)))) (q (q (q (w 0x44bd835b12b9 0x25d404b903d0012 0xe000800312f6 0x22bc59480110155) (w 0x2600082ad002a 0x23ec51f80e51509 0x12004c0010012 0x1662081ef00e2)) (q (w 0x306401c8445121d 0x61c47d854301e6 0x34c09f82ad0962 0x7b43ae40158002) (w 0x32f44d4874306d2 0x310402f80051cea 0x2400a88af00c2 0x232c80989211bb2))) (q (q (w 0x21cc3cf80d300b2 0x21d43c0886b1446 0x1bec4368a630f62 0x1dfc5c540058002) (w 0x36b434a8bef03d6 0x22e448d88ff02d6 0x20b401680fd14c6 0x2637d886d1486)) (q (w 0x40f434a81eb1205 0x1f5403440158c6e 0xac09e80c900ea 0x345445b869508ea) (w 0x166c1f383691b5a 0x2443e8063015a 0x20b40168a630ada 0x1c2c37d886d1486))))) (q (q (q (q (w 0x290c002802d002a 0x121c02c86fb10da 0x4c2002c01f01a6 0x7ac6ef8f3301e6) (w 0x1c2c036877e8013 0x36b44b480090c6e 0x290c3d880fd105a 0x1bec0b5886d14c6)) (q (w 0x121c4b98c93118e 0x34c2b680b911ae 0x14000801f0006 0x2eb2002c00311ae) (w 0x22f40b58dad1a6e 0x1c2c074882d14c6 0x1bf44368a430e1a 0x39046d688c080c3))) (q (q (w 0x1a6008812c80cf 0x38dc6a48209005e 0x212c3d688bd02d6 0x19c05687590ec2) (w 0x1c2c38680e900c2 0x2074006882d002a 0x298c521879f1446 0x21b4439886b10ea)) (q (w 0x172c00f84870dfa 0x1404a800311ae 0x1c62c38bac80db 0x7ac31b80691759) (w 0x1d942a587230cde 0x1eb43ee802f1a92 0x1d643b0875d1096 0x19c5f3820912d2)))) (q (q (q (w 0x288c40e8e37105a 0x21d45318a430f3e 0x5ac436887310d6 0x324c46389570df6) (w 0x121c002806d12e6 0xc46b85cb003e 0x2481e40058002 0xc04121402f8c6e)) (q (w 0x23b449e82970d2a 0x57c00e817d032e 0x2b437483f52082 0x20b438680fd00c6) (w 0x21ac5318a43133a 0x121c37d8ad310da 0x1cc12685ed0ada 0x7c155803f01a6))) (q (q (w 0x30431a401d801a 0x3b40fd8f33024a 0x34d43368185177a 0x2b3c2cd80090602) (w 0x172c07e806312d2 0x1c3405683e714c6 0xb4485802f0e16 0x4521882d0ada)) (q (w 0x23dc1298d890b72 0x21ac511899d0556 0x2e424386fb10da 0x74006801f01a6) (w 0x32403b401d9272 0x24f40258bf30342 0xcc452b83011206 0x23b45ef82250eca)))))) (q (q (q (q (q (w 0x747208759135a 0x1c2c38684f905f6 0x288c4ce882d002a 0x21b44358a43005a) (w 0xaac00f80b90dfa 0xc46b800d127e 0x4e2001c945000a 0x2eb45c186c902d6)) (q (w 0x1eb43fd87dd089a 0x14243b089ad0eba 0x298c115864716ba 0x193c30f887310b2) (w 0x1637d886d1486 0x1ba46b480430ec9 0x35f41048dd90dce 0x21cc3cf87c702d6))) (q (q (w 0x21b4531886b1446 0x22f400ac7f10df6 0x1428480fd0eb2 0x15b4243864716ba) (w 0x290c327861f0456 0x2b4a00ec6fb10da 0x7a017c64d0a12 0x3400188d7003a)) (q (w 0xfe15588f4803b 0x73c021c5b91e35 0x26b43d581230d8e 0x288c43988590c8e) (w 0x193c30f886b133a 0x235c37d886d1486 0x694001800d005e 0x994002401d803a)))) (q (q (q (w 0x1d6400a88c0800b 0x191c132800501fa 0x21b4521861f0c9e 0x1637d822b005e) (w 0x26b4155805111e1 0x2164511899d0c9e 0x21b4439886b1486 0x1bec01784ff0a16)) (q (w 0x74006800516ba 0xc46b801f090e 0x2b41fa8d14800b 0x121c7db8c1b13ae) (w 0x193c53186c1003e 0x437d886d1486 0x32c2bd8c6e802b 0x244d988610cda))) (q (q (w 0x36b452688b70cde 0x1c3405683e707e2 0x1b046bc864716ba 0x21b4521864f14c6) (w 0x42d7856d0df6 0x34d40eb8e8e8013 0x3ccc01c862d0c6a 0x46c043812901e6)) (q (w 0x542d780090182 0x235c243856d01a6 0x1405c80030d82 0x26000800d003e) (w 0x7c243839b00c1 0x73c2a68090802b 0x1c40e081bd03e6 0x1d744d687dd002a))))) (q (q (q (q (w 0x19c38680ad05f6 0x7c243864716ba 0x290c3278a63000a 0xc00686fb10da) (w 0x2eba004c00911ae 0x1a0433f81230216 0xfc45c186c9007e 0x18c05680fd0dd2)) (q (w 0x288c4ce864f1836 0x21ac5318a4310b2 0x2d7437d886d10e6 0x43608fb7034a) (w 0x235c00f8487002b 0x2400680050006 0xc7406b401d8ada 0xec01c81db03aa))) (q (q (w 0x1d946b480f90b72 0x21843d480c10196 0x19fc117812302be 0x1b242e4866f0d02) (w 0x3d6c1f383f51706 0x1c3403182fb015a 0x2164511899d0c9e 0x21cc4358a631486)) (q (w 0x191c5ae86fb10da 0x1b0446b801f090e 0x240d2800d0006 0x1400e85af0ada) (w 0x72c01f401d8002 0x48c15d86c90ade 0x8c4d687ad0fee 0x288c3278d8d0ec2)))) (q (q (q (w 0x21ac28a8a4310b2 0x54289886d10e6 0x3edc0d28b5d0df6 0x5624380010d82) (w 0x19bc0e5819911d9 0x48c36486c70ade 0x39043b089ad0f5a 0x16bc0d285f31272)) (q (w 0x191c38682fb0c9e 0x48c2dc8bae8047 0x1b2447886810cfe 0x6947ad82ab1706) (w 0x72a01dc64f0c8e 0x48c47486c90ade 0x1d844d687ad0556 0x8c01d8e410382))) (q (q (w 0x2674327870d05f6 0x21ac52188591446 0x2d7437d886d10e6 0x540d284870c8e) (w 0x140068009003a 0xe00f88d70006 0x2f844d58bc90d25 0x1b1a002c761109e)) (q (w 0x161298005179e 0x2422001c0031289 0x25a2004c013029a 0xb407e80090152) (w 0x7c24386fb10da 0x15b4006800311ae 0x2f142ea86f68013 0x24fc19f8013207a)))))))) (q (q (q (q (q (q (q (w 0xc37d886d1486 0x68a004c009001a 0x22942f082ad011a 0x35a41cd805f00ae) (w 0x23040b58d7d175a 0xaac00288f0802b 0x1a9c5de8015034a 0x1bdc4aa831b0b5e)) (q (w 0x1d743ac87dd0ad2 0x193c132861f01fa 0x26740068647005e 0x298c52187b110b2) (w 0x1bec436887310d6 0x7c24380090d82 0x235c19f871f0b96 0x4dc24f40038006))) (q (q (w 0x14bc0fe86e313de 0x17ac2328059001e 0xb3420e4005895a 0x202c38689eb0e4a) (w 0x290c3b38a231c02 0x21ac0c1818114c6 0x2664532804110da 0x23744598edf0df6)) (q (w 0x40f400188e511b6 0x21b407e88c48013 0x40f45ce86fb1afa 0x15b400f84870012) (w 0xe2004c00d0006 0x383c02480f10376 0x240c05c80d304fa 0x1b740789030801f)))) (q (q (q (w 0x9f41028bf7024e 0x41465184dc802b 0x1f7439380b5129e 0x1d643ae85510fc2) (w 0xe6c007861f0442 0x20b401687c7090e 0x5ac50c8dab1486 0x646a4400f94c6)) (q (w 0x26b43f887ab079e 0x5ac416861f0eb2 0x6406980148033 0x3c02989151bb2) (w 0x2a6431b80a31206 0x290c303848702d6 0x27342e786c1005a 0x298c49d8dab0b3a))) (q (q (w 0x21cc3cf886b1446 0x3e45e86fb10da 0x1b6c36e845d2061 0x3c00f401597ee) (w 0x2446b8bb90006 0x25140008003001a 0x235c07e893c8013 0x7c24386fb10da)) (q (w 0xd52007c00d0ada 0x663d88d4717b6 0x1fb401a850b0e21 0x64439825904f6) (w 0x32845218af90dfa 0x27fc0b2876700de 0xc49d401994c6 0x3b3c0788132803b))))) (q (q (q (q (w 0x9f40198bf7024e 0x15943b88ddc8047 0x29542ce85cf1b56 0xbdc22c40359486) (w 0x21cc4e6886d006a 0xd637d886b1446 0x194c38681f10b89 0x187c02185648077)) (q (w 0x27342e7899d11ae 0xec4358a2310e6 0x1bec4368a631486 0x8c481403f8b3a) (w 0x2e406988d7005a 0x7c37d886d007e 0x3c004824d001a 0x2b2004c945003a))) (q (q (w 0x2c1c0b280e906aa 0x2d742c78a510e1a 0x290c4168a630c8e 0x3e2ce86fb10da) (w 0x2600180090089 0x21b407e80b712bd 0x15b424389650df6 0x2a6445e40238002)) (q (w 0x40f40118a3714c6 0xb04450403f8026 0x15b449e89150032 0x1b04011859d067e) (w 0xfc1148013207a 0xc46b800d146e 0x24fa00cc009003e 0x8c2b68487001e)))) (q (q (q (w 0x6400f800311ae 0x1f52004c00d0012 0x24f447689030066 0x2f04393821909fe) (w 0x2f200cc86b1446 0x62011c1170cb2 0x2f9c110854d17be 0x27340048e6f1272)) (q (w 0xec4358a2310e6 0xb42ce8a631486 0x2b4a00cc6fb10da 0x2512016c6510a26) (w 0x3400e88d70032 0x290c1e085788033 0x6400086fb10da 0x1bea00cc0090006))) (q (q (w 0x3f44aa401d8052 0x250c521903d178a 0x235c00986fb10da 0x121c0048019067e) (w 0x21b2014c001003e 0xfe19f86fb070e 0x121c01f800f12ad 0xa400c88d7003e)) (q (w 0xc00e400f8012 0xa4007800912b6 0x4c0e3400f8002 0x254c27f8b5d12c2) (w 0x6419f800f12ca 0xe00080030012 0xac06081150251 0xba417381d11366)))))) (q (q (q (q (q (w 0x4a2004c0230066 0x2e401980090402 0x3e00088608013 0x1f4a00cc001192d) (w 0x426c401d8002 0x8e00081d2803f 0x34d2014c0010781 0x4555403f8002)) (q (w 0x6c04e8ee88003 0x12ec616813d17ee 0x383c2328049207e 0x10d45f98c0d095a) (w 0x383c09e801b0282 0x1194024903f0976 0x11d41c44041895a 0x32c4d982888087))) (q (q (w 0x12601980830182 0x12e476898f1205 0x290c69d8bdd0441 0x9f40d9803880a3) (w 0x1c2c282892880b3 0xc2c6ee405f978a 0xe001803680c3 0x13fc0b8406784f2)) (q (w 0x152c6c489ae80d3 0x226c55a80be80db 0x291c07180e50572 0x15943b285150ff2) (w 0x2fe40168bdf1d1a 0x22dc48286c10312 0x448388e71222 0x21ac5118873139a)))) (q (q (q (w 0x298c43a881d0f02 0x600186fb10da 0x144460823b11e1 0x1b2028ca4314aa) (w 0xb469d8bdd04b6 0x1444a988f303ce 0x21cc4e68a4314aa 0x21b4435899d1446)) (q (w 0x26b480740518df6 0x34ec5fc8b411382 0x2d6c2ce825b005a 0x259c47e895d119a) (w 0x2734521800100a2 0x298c435899d10e6 0x3712000c6fb10da 0x86a016c0670b26))) (q (q (w 0x267460c8d8914ae 0x146183825b1446 0x2036c2a30005 0x6001806d056e) (w 0x1be00184ad0335 0x240c028c05111d9 0x15b403686fb10d6 0xd448140018002)) (q (w 0x344a2893b0002 0xd603380688003 0x263c3b8825f11e9 0xec6cc40698e4a) (w 0x27fa039c06700e3 0x1d647681911b52 0x231203bc2b70005 0x11e426786171bce))))) (q (q (q (q (w 0xb2c16687d7045a 0x64203cc76714c6 0x1e403a40839b52 0x1cc17a875d0f26) (w 0x298c521899d0e1a 0x21b443585090a16 0x1b403b86fb15a6 0x4c5ce903d067e)) (q (w 0x1d649d80670002 0x1bfc4368a4300bd 0x1d603a800c80f3 0x24e44368a430051) (w 0x24fa014c0750df6 0x142c039408780ea 0x3ad42ce8b5d0e1a 0x21b45318a43120e))) (q (q (w 0x419f802f0df6 0xca44c0408980ea 0x1d7403781431946 0x1fc4eb82f709f2) (w 0xcfc01780b7173a 0x21b452180891a66 0xa403686fb010e 0xa037c00100ea)) (q (w 0x3d5404140878572 0x26b43ae879311da 0x2d7452883e50a16 0x19c4e688590c8e) (w 0x298c435899d10e6 0x224699833f005e 0x24fc37d886d1486 0x20e000807500da)))) (q (q (q (w 0x4409089ab1bad 0x1dd40978be1007a 0x26b43ae878b0562 0x2d7412d870d0a16) (w 0x229c47989190c8e 0x22469980870106 0x1e04037893f005e 0x298c5218859133a)) (q (w 0x21b4439886b10ea 0x121c2b6833f0df6 0x403a802900da 0xa94001401180ce) (w 0x23dc2ce800a8053 0xcfc4b0890b125e 0x2e03a80110002 0x1634475825b18b1))) (q (q (w 0x2c4368089034e 0xcfc38f806d0dfe 0x600680110002 0xc1c6c489ad02cd) (w 0x29545ee8e411a76 0x251449c88ed0652 0x2674511886d1486 0x2e48186fd10d6)) (q (w 0x2f1449c401180da 0x1bf44368a43005f 0x4c81e833f007b 0xadc00240118022) (w 0x83447540058006 0x141404089351202 0x2fcc385813d09f2 0x1a5400b80550c6e))))))) (q (q (q (q (q (q (w 0x102c08c4017800a 0x914125802b0072 0x27bc2ed8bb30032 0x36cc02540198bd6) (w 0x24b43ac89350057 0x3e40c585050a12 0x6c48182f50032 0x21f427c80e900ee)) (q (w 0x288c00b903d13ae 0x1bf44368a4310d6 0x4403682b9000a 0x42b480030002) (w 0x122c49740118022 0x5e2828903126a 0x15b448180511289 0x1bf4435806d0016))) (q (q (w 0x12e24589028017 0x15637d8945127e 0xba037c00b0022 0x21b4521893f0c8e) (w 0xcfc2b4802f8df6 0x46000801100de 0x1be81e856900f1 0x240c035c25b00d5)) (q (w 0x288c00085cb11da 0x1ac47b4075933a 0x20e12d82c68103 0x2512044c33f0015) (w 0x181c37d886b00ea 0x1b400080470d82 0x25d4040890a808f 0x239a03ac0010b96)))) (q (q (q (w 0x19c00085cb009a 0x1d44a286fb0916 0x267451180890c0e 0x69402386fb10d6) (w 0x2a401740298052 0x402380890052 0x251402586fa8053 0x224303806d00ea)) (q (w 0x1bec435899d1446 0x103403e402f808e 0x13c00f8d6d001e 0x1a9c05480c50bc2) (w 0x15c00085af005e 0xc02380110052 0x31431b805e801f 0x15c007802f0152))) (q (q (w 0x1bec4368a430052 0x42d78011008e 0x2c1c039400f8112 0x1c3407489090b3e) (w 0x23d200fd03d13ae 0x36cc034402980d6 0x2c1c5ee80210eb2 0x298c074859f00c6)) (q (w 0x1bec4358a2310da 0x42e5802905ea 0x1bec435899d1446 0x40f4569800f207a) (w 0x7c0368945001e 0x298c521848710fa 0x3c81e86ff10da 0xa2023c6c1005f))))) (q (q (q (q (w 0x1d644a280610056 0x7c38682f500da 0x298c5218a23133a 0x21b4435850b0a12) (w 0x42e586fb15a6 0x11c360800f207a 0x1d6405981588053 0x18c583802117ba)) (q (w 0x304400e859f15c6 0x298c4358a230046 0x290c38682f505ee 0x7681e86fb10da) (w 0x142010cc671845 0x71c00e856d00da 0x84521801f10d6 0x3c37d886d14c6))) (q (q (w 0x71c6b880290022 0x1f200ec029001e 0x3074031835d0ada 0x13e405c84870b3e) (w 0xd747b140218006 0x40f456984f900fa 0x1bec4368a63001e 0xc05c801d0022)) (q (w 0xbc0418c428023 0x2b41fa8fc700da 0x40f456980110ada 0x298c521801f05ea) (w 0x3c03f86fb10da 0x152008c487003a 0x2a008c011003a 0x2b4c37d8011002e)))) (q (q (q (w 0x2e007903d003a 0x2b4c27f8f1d1271 0x2c19f800f207a 0x58c65181cc8023) (w 0x1b46998b110eba 0x255c48288c112aa 0x13fc2848a631486 0x1bec56980e910da)) (q (w 0xcfc007903d00fe 0x15a403b80110016 0x6006800b0002 0x122005c0351251) (w 0xc0405d8aa50a86 0xcc4c883a5128a 0x1c2007c0030002 0x2e7443e8b0701d2))) (q (q (w 0x4164903d13ae 0x1bec4368a631486 0x290c016401180ce 0xcc1d24017945e) (w 0x2ec1098058803b 0x8e1478062803f 0x41648b0700e1 0x19c2cf870b01d2)) (q (w 0x290c3858fbf0053 0x7a015c86d14c6 0xc1338033003a 0x99c001401f81aa) (w 0xbe1488002805b 0xa023c9910005 0x1f4001404b810a 0x1460338d98809f)))))) (q (q (q (q (q (w 0xa02acc810005 0x294001405786e2 0x1865dd800280bf 0xa031c2d10005) (w 0x13a400140698ace 0x1c603d800280d7 0xa012c0250005 0x81c0014075823e)) (q (w 0xe066800280f7 0x192026c0670099 0x2e437a406580ce 0xc40354067805a) (w 0x1f601685af0d4e 0x5a040c0651175 0x2a8443681f507ee 0x416486f9148e))) (q (q (w 0x18200bc4710a0a 0x1c2a041c31703ae 0x21b45218505002e 0x21619f80178df2) (w 0xd646680351181 0x74024806903d1 0x304c04380b90066 0x9c200ec001005a)) (q (w 0x1c2019c05f0632 0x5407583570cb6 0x13fc49c804100a6 0xe45fb801d09f2) (w 0xb40368c130066 0x3dea00ac0010106 0x39745f88631084e 0xdf402a807500c6)))) (q (q (q (w 0x5456986370062 0x304c0198bf70072 0x1dc0008083005a 0x296c0058934802b) (w 0x2492005c6f9002e 0x54007801d802e 0x1ca00ac011008a 0x40f438680010592)) (q (w 0x142c2848b9d0026 0x290c531833f15a6 0x4c81e86fb10da 0x5dc03a4013802a) (w 0xc6c5de8bf106fa 0x1dc0008015005a 0x2dc5da80788067 0xcc01cc33f010a))) (q (q (w 0x460088013002a 0x15ec031804b0085 0x4e23a80250062 0x9c5e280eb1271) (w 0x12c27c80630012 0x4c31b8bf315a6 0x11d437d886d1486 0x400885af0d2a)) (q (w 0x4e0b480508013 0x2f14284803512aa 0x76c1c68124802b 0x33c2f58f090946) (w 0x86010893c804b 0x18472e805b004a 0x40f4531887d008e 0x1be44368a4313ae))))) (q (q (q (q (w 0x4008807700da 0xef424e802e804b 0x2bc22d838f029e 0x3d9a013c5eb1e12) (w 0x13c10a835d0a86 0x15ec18b802700ba 0x2e403680250602 0x298c00d8001005a)) (q (w 0x275c27c886b1446 0x21c37c886d1486 0x54004801100ee 0x298c52189d701d2) (w 0x1be443e886d14b6 0x1dc81e80010592 0x298c01040158012 0x24f2010c6f910da))) (q (q (w 0x142402881f11c86 0x298c52189d701d2 0x416486f910da 0x275c010903d10fa) (w 0x1be443e886d1486 0x2481e8015000a 0x2c00740058022 0x7400f4009800a)) (q (w 0x16bc34a84750012 0x2600880050002 0x40f443e802b0df1 0x8c2005c0050012) (w 0x145c02881f10032 0x2c2b6818b0046 0x13e453180010592 0x21b452189d701d2)))) (q (q (q (w 0x4481e887d0df2 0x1400480770036 0x4c45d400b810e 0x2c00b8509125a) (w 0x275c43e80e900ee 0x298c5218009207a 0xb2400286f910da 0x16bc03340058002)) (q (w 0x22d2004c0110002 0x172c49f8065009a 0x8f2005c0050022 0x16bc03581d9033e) (w 0x2512007c001005a 0x2403b800f0016 0x24f2004c4870022 0x21b45218a630052))) (q (q (w 0x1403f903d0df6 0x1640da40098012 0x1ec31b870b09f2 0xea005c0010106) (w 0x21b45218a6319b2 0x4d42bd400f8df2 0x7641d28bbd0212 0x21b4521800b0176)) (q (w 0x400880090df2 0x24d4040892e8017 0x14004800b002e 0x3c028400b80ee) (w 0x3a400082c90a2e 0x2c52189d71836 0x3e00286f910da 0x24d44968003125d))))))))) (q (q (w 0x21b43b38005001e 0x2437c886b1446 0x2001c0010016 0x1600180110baa) (w 0x2ef402b832f000d 0x16bc03e806b007e 0xf2003c33f005a 0x1c81e833f0ad2)) (q (w 0x40018011000a 0x401c80028003 0xcfc000806f000a 0xdc00680110006) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h32 h43 h44 h50 h52 h58 h59 h61 h64 h92 h94 h96 h107 h114 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1105 u94 94),(R u70 Z1941 70),(R Z2696 u114 114)⟩,⟨⟨Z460,Z3876,Z460,Z460⟩,Z1286,(R u121 Z2107 121),Z2815⟩,⟨⟨(R u7 Z695 7),Z4079,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1534,Z2333,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨Z902,Z1746,Z2466,Z3437⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3775,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1148 71),(R u7 Z1976 7),Z2733⟩,⟨⟨Z527,(R (R Z4022 u43 43) u107 107),Z527,Z527⟩,(R Z1374 u123 123),(R Z2164 u122 122),Z2839⟩,⟨⟨(R u71 Z730 71),Z4111,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1567 96),Z2358,Z3231⟩,⟨Z942,(R (R Z1820 u44 44) u52 52),(R u57 (R u50 Z2496 50) 57),Z3515⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3808,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u96 Z1194 96),Z2017,(R u50 Z2760 50)⟩,⟨⟨Z609,Z4040,Z609,Z609⟩,(R u96 (R u92 Z1418 92) 96),(R Z2271 u107 107),Z2859⟩,⟨⟨(R Z787 u72 72),(R (R Z4129 u43 43) u107 107),(R Z787 u72 72),(R Z787 u72 72)⟩,(R u1 Z1644 1),Z2381,Z3320⟩,⟨Z1013,Z1850,(R u50 Z2560 50),Z3577⟩⟩,⟨⟨⟨Z425,Z3837,Z425,Z425⟩,(R u57 Z1234 57),Z2049,Z2793⟩,⟨⟨(R u6 Z644 6),Z4060,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1468,Z2304,(R Z2909 u128 128)⟩,⟨⟨Z847,Z4154,Z847,Z847⟩,(R u50 Z1696 50),Z2424,Z3378⟩,⟨Z1057,Z1895,(R Z2642 u123 123),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1118 7),(R u70 Z1949 70),Z2706⟩,⟨⟨(R Z469 u66 66),Z3880,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1294 u58 58),Z2122,Z2820⟩,⟨⟨(R u7 Z703 7),Z4085,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1549,Z2337,Z3178⟩,⟨Z916,(R (R Z1772 u3 3) u43 43),Z2474,Z3463⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3782,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),(R u71 Z1991 71),Z2742⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4027,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u92 Z1405 92),(R Z2168 u122 122),Z2844⟩,⟨⟨Z746,Z4115,Z746,Z746⟩,Z1572,Z2362,(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z973 u28 28) u52 52),Z1828,(R u57 Z2503 57),Z3545⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3817,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1202,Z2025,(R u50 Z2765 50)⟩,⟨⟨Z616,Z4045,Z616,Z616⟩,Z1428,Z2276,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4134,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1655 1),Z2386,Z3331⟩,⟨Z1032,Z1866,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3593⟩⟩,⟨⟨⟨Z434,Z3854,Z434,Z434⟩,(R u121 Z1251 121),(R Z2060 u72 72),(R Z2802 u114 114)⟩,⟨⟨(R u6 Z653 6),Z4065,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1478 u94 94) u125 125),Z2315,(R u57 Z2927 57)⟩,⟨⟨(R u50 Z858 50),Z4158,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u50 Z1705 50),(R Z2433 u107 107),Z3385⟩,⟨(R u6 Z1067 6),(R u6 Z1912 6),Z2678,Z3651⟩⟩⟩,⟨⟨⟨⟨Z161,Z3746,Z161,Z161⟩,(R u7 Z1126 7),Z1958,(R Z2721 u61 61)⟩,⟨⟨Z480,Z3884,Z480,Z480⟩,(R (R Z1320 u94 94) u122 122),(R (R Z2141 u44 44) u58 58),Z2829⟩,⟨⟨(R u71 Z714 71),Z4089,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1555 u32 32),Z2342,(R (R Z3183 u58 58) u61 61)⟩,⟨Z925,Z1784,Z2483,Z3488⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3787,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1170,(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨(R u92 Z569 92),Z4031,(R u92 Z569 92),(R u92 Z569 92)⟩,(R u92 Z1409 92),Z2262,Z2849⟩,⟨⟨(R u96 Z768 96),Z4120,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1578,Z2367,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u92 Z979 92),Z1839,(R u121 Z2528 121),Z3564⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3825,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1216,(R Z2035 u8 8),(R u50 Z2770 50)⟩,⟨⟨Z625,Z4049,Z625,Z625⟩,Z1439,Z2283,Z2891⟩,⟨⟨(R u65 Z824 65),Z4138,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1676 65),Z2398,Z3339⟩,⟨Z1039,Z1880,(R (R Z2616 u52 52) u59 59),Z3610⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3861,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1258 121),(R u57 Z2070 57),Z2807⟩,⟨⟨(R u70 Z670 70),Z4069,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1487,(R Z2325 u125 125),(R u121 Z2943 121)⟩,⟨⟨Z872,Z4162,Z872,Z872⟩,Z1720,Z2439,Z3412⟩,⟨(R u6 Z1074 6),(R u6 Z1920 6),Z2682,Z3661⟩⟩⟩,⟨⟨⟨⟨Z187,Z3760,Z187,Z187⟩,(R u71 Z1139 71),(R u7 Z1968 7),(R Z2726 u61 61)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4017,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R (R Z1345 u28 28) u59 59),Z2154,Z2835⟩,⟨⟨(R u71 Z723 71),Z4107,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1563 96),Z2348,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨Z933,(R (R Z1798 u67 67) u107 107),(R Z2487 u128 128),Z3501⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3801,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1189 u8 8) u32 32),(R u71 Z2004 71),(R u50 Z2754 50)⟩,⟨⟨Z596,Z4036,Z596,Z596⟩,(R u96 (R u92 Z1413 92) 96),Z2266,Z2855⟩,⟨⟨(R u96 Z777 96),(R (R Z4124 u43 43) u107 107),(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1621 96),Z2372,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u92 Z986 92),Z1846,(R Z2537 u114 114),Z3570⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3829,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1226 57),Z2042,Z2782⟩,⟨⟨(R u6 Z635 6),Z4055,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1453 u61 61),(R Z2300 u61 61),Z2901⟩,⟨⟨(R u65 Z835 65),Z4144,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1685 65),Z2412,Z3372⟩,⟨Z1048,Z1886,Z2627,Z3632⟩⟩,⟨⟨⟨Z451,Z3868,Z451,Z451⟩,Z1269,(R u57 Z2083 57),Z2811⟩,⟨⟨Z686,Z4074,Z686,Z686⟩,Z1499,Z2329,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4166,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,(R (R Z1742 u66 66) u114 114),(R (R Z2460 u44 44) u64 64),Z3424⟩,⟨(R u70 Z1089 70),(R u6 Z1925 6),Z2692,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1110,(R u70 Z1944 70),(R Z2697 u114 114)⟩,⟨⟨Z463,Z3877,Z463,Z463⟩,(R (R Z1291 u28 28) u58 58),(R u121 Z2109 121),Z2817⟩,⟨⟨(R u7 Z697 7),(R (R Z4080 u43 43) u107 107),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1545,Z2334,(R u92 Z3098 92)⟩,⟨Z905,Z1749,Z2468,Z3439⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3776,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1150 71),(R u7 Z1977 7),Z2736⟩,⟨⟨Z528,Z4023,Z528,Z528⟩,(R u96 (R u92 Z1402 92) 96),Z2165,Z2840⟩,⟨⟨(R u71 Z732 71),Z4112,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1569 96),Z2359,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z945 u67 67),(R (R Z1824 u44 44) u52 52),(R u57 (R u50 Z2497 50) 57),Z3517⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3810,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1196,Z2019,Z2761⟩,⟨⟨Z610,Z4042,Z610,Z610⟩,(R u96 (R u92 Z1419 92) 96),(R Z2272 u107 107),Z2862⟩,⟨⟨Z792,(R (R Z4130 u43 43) u107 107),Z792,Z792⟩,(R u1 Z1647 1),Z2382,Z3321⟩,⟨Z1019,Z1851,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3579⟩⟩,⟨⟨⟨Z428,Z3839,Z428,Z428⟩,(R u57 Z1235 57),Z2051,Z2794⟩,⟨⟨(R u6 Z647 6),Z4061,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1471,Z2306,(R Z2910 u128 128)⟩,⟨⟨(R u50 Z849 50),Z4155,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1698,(R Z2429 u107 107),Z3380⟩,⟨(R u6 Z1060 6),(R Z1900 u69 69),(R Z2644 u123 123),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1120 7),(R u70 Z1950 70),Z2707⟩,⟨⟨(R Z472 u66 66),Z3881,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1295 u28 28) u58 58),Z2126,Z2821⟩,⟨⟨(R u7 Z704 7),Z4086,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1550,Z2339,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z919 u3 3),Z1773,Z2476,Z3470⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3783,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1156 71),(R u71 Z1993 71),Z2745⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4028,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u96 (R u92 Z1406 92) 96),(R Z2169 u122 122),Z2845⟩,⟨⟨Z752,Z4117,Z752,Z752⟩,Z1573,Z2363,(R (R Z3237 u59 59) u61 61)⟩,⟨(R (R Z975 u28 28) u52 52),Z1830,(R u57 Z2505 57),Z3546⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3818,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u96 Z1204 96),Z2028,(R u50 Z2766 50)⟩,⟨⟨Z618,Z4046,Z618,Z618⟩,Z1429,Z2278,Z2886⟩,⟨⟨(R u1 Z804 1),Z4135,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1670 65),Z2390,Z3333⟩,⟨Z1034,Z1869,Z2594,Z3598⟩⟩,⟨⟨⟨Z437,Z3858,Z437,Z437⟩,(R u121 Z1252 121),(R Z2061 u72 72),(R Z2804 u114 114)⟩,⟨⟨(R u70 Z661 70),Z4066,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1479 u94 94) u125 125),Z2317,(R u57 Z2928 57)⟩,⟨⟨(R u50 Z860 50),Z4159,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u50 Z1707 50),(R Z2434 u107 107),Z3386⟩,⟨(R u6 Z1069 6),(R u6 Z1914 6),Z2679,Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3754,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1127 7),(R u7 Z1962 7),(R Z2722 u61 61)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3885,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1322,(R Z2142 u58 58),Z2832⟩,⟨⟨(R u71 Z717 71),Z4102,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1558 u32 32),Z2343,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z928,(R (R Z1794 u67 67) u107 107),(R Z2484 u128 128),Z3491⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3789,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1176,(R u71 Z2000 71),(R Z2751 u125 125)⟩,⟨⟨Z575,Z4032,Z575,Z575⟩,(R u92 Z1410 92),Z2263,Z2850⟩,⟨⟨Z769,Z4121,Z769,Z769⟩,Z1586,Z2368,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z980,Z1840,(R u121 Z2529 121),Z3566⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3826,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1220 57),Z2038,(R u50 Z2771 50)⟩,⟨⟨(R Z627 u69 69),Z4051,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1442,Z2287,Z2892⟩,⟨⟨(R u65 Z828 65),Z4141,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1679 65),(R Z2404 u43 43),Z3341⟩,⟨Z1041,Z1881,(R (R Z2618 u52 52) u59 59),Z3611⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3862,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u121 Z1260 121),(R u57 Z2072 57),Z2808⟩,⟨⟨(R u70 Z674 70),Z4071,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,(R Z2326 u125 125),(R u121 Z2944 121)⟩,⟨⟨Z876,Z4163,Z876,Z876⟩,Z1721,(R (R Z2456 u44 44) u64 64),Z3413⟩,⟨(R u6 Z1076 6),(R u6 Z1921 6),Z2683,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3761,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1142 71),(R u7 Z1971 7),Z2729⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4018,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R (R Z1346 u28 28) u59 59),Z2156,Z2836⟩,⟨⟨(R u71 Z726 71),Z4108,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1564 96),Z2351,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z935,Z1799,Z2488,Z3505⟩⟩,⟨⟨⟨Z368,Z3803,Z368,Z368⟩,Z1190,Z2005,Z2755⟩,⟨⟨Z599,Z4037,Z599,Z599⟩,(R u96 (R u92 Z1414 92) 96),Z2267,Z2856⟩,⟨⟨Z778,(R (R Z4126 u43 43) u107 107),Z778,Z778⟩,(R u96 (R u92 Z1630 92) 96),Z2374,Z3317⟩,⟨(R u92 Z992 92),Z1847,(R u50 Z2547 50),Z3572⟩⟩,⟨⟨⟨Z417,Z3830,Z417,Z417⟩,(R u57 Z1229 57),Z2043,Z2783⟩,⟨⟨(R u6 Z638 6),Z4057,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1454 u61 61),(R Z2301 u61 61),(R Z2906 u128 128)⟩,⟨⟨(R u65 Z837 65),Z4145,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1687,Z2416,Z3373⟩,⟨(R Z1051 u69 69),Z1889,Z2630,Z3633⟩⟩,⟨⟨⟨Z453,Z3873,Z453,Z453⟩,Z1274,(R u121 Z2096 121),Z2812⟩,⟨⟨(R u7 Z688 7),Z4075,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1500,Z2330,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4167,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,(R (R Z1743 u66 66) u114 114),(R (R Z2461 u44 44) u64 64),Z3425⟩,⟨(R u70 Z1093 70),(R u70 Z1935 70),Z2693,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3712,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1113 7),(R u70 Z1946 70),(R Z2699 u114 114)⟩,⟨⟨Z466,Z3878,Z466,Z466⟩,(R (R Z1292 u28 28) u58 58),(R Z2112 u107 107),Z2818⟩,⟨⟨(R u7 Z700 7),Z4082,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1546,Z2335,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨Z907,Z1752,Z2470,Z3443⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3778,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),(R u7 Z1978 7),Z2738⟩,⟨⟨Z529,Z4024,Z529,Z529⟩,(R u92 Z1403 92),(R Z2166 u122 122),Z2841⟩,⟨⟨Z735,(R (R Z4113 u43 43) u107 107),Z735,Z735⟩,(R u96 Z1570 96),Z2360,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z951,(R (R Z1825 u44 44) u52 52),(R u57 Z2499 57),Z3519⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3813,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u96 Z1198 96),Z2022,Z2762⟩,⟨⟨Z612,Z4043,Z612,Z612⟩,(R u96 (R u92 Z1420 92) 96),(R Z2273 u107 107),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z795 1),(R (R Z4131 u43 43) u107 107),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1649 1),Z2384,Z3327⟩,⟨(R Z1025 u5 5),Z1852,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3589⟩⟩,⟨⟨⟨Z431,Z3840,Z431,Z431⟩,(R u121 Z1246 121),Z2054,(R Z2800 u114 114)⟩,⟨⟨(R u6 Z650 6),Z4062,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1476 u94 94) u125 125),Z2309,(R Z2911 u128 128)⟩,⟨⟨(R u50 Z854 50),Z4156,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u50 Z1701 50),(R Z2430 u107 107),Z3382⟩,⟨(R u6 Z1063 6),(R Z1901 u69 69),(R Z2645 u123 123),Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3735,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1122 7),(R u70 Z1951 70),Z2712⟩,⟨⟨(R Z473 u66 66),Z3882,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u92 Z1298 92),(R (R Z2138 u44 44) u58 58),Z2823⟩,⟨⟨(R u7 Z706 7),Z4087,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1552,Z2340,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z921 u3 3),Z1775,Z2479,Z3472⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3784,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1158,(R u71 Z1994 71),(R Z2747 u125 125)⟩,⟨⟨(R u92 Z556 92),Z4029,(R u92 Z556 92),(R u92 Z556 92)⟩,(R u96 (R u92 Z1407 92) 96),Z2260,Z2846⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4118,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1575,Z2365,Z3257⟩,⟨(R (R Z976 u28 28) u52 52),Z1833,(R u57 Z2506 57),Z3550⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3823,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 Z1207 96),(R Z2033 u8 8),Z2767⟩,⟨⟨Z619,Z4047,Z619,Z619⟩,Z1430,Z2280,Z2888⟩,⟨⟨Z814,Z4136,Z814,Z814⟩,(R u65 Z1673 65),Z2392,Z3335⟩,⟨Z1035,(R Z1874 u5 5),Z2607,Z3602⟩⟩,⟨⟨⟨Z440,Z3859,Z440,Z440⟩,(R u121 Z1255 121),(R Z2063 u72 72),(R Z2805 u114 114)⟩,⟨⟨(R u70 Z664 70),(R (R Z4067 u43 43) u107 107),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1480 u125 125),Z2320,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u50 Z863 50),Z4160,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u50 Z1710 50),Z2435,Z3388⟩,⟨(R u6 Z1071 6),(R u6 Z1915 6),Z2680,Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3756,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1129 7),(R u7 Z1965 7),(R Z2724 u61 61)⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z4015,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,Z1333,(R (R Z2143 u44 44) u58 58),Z2833⟩,⟨⟨(R u71 Z720 71),(R (R Z4103 u43 43) u107 107),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1561 96),Z2345,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨Z929,(R (R Z1796 u67 67) u107 107),(R Z2485 u128 128),Z3495⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3791,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1184 u8 8) u32 32),(R u71 Z2002 71),(R Z2752 u125 125)⟩,⟨⟨Z580,Z4033,Z580,Z580⟩,(R u92 Z1411 92),Z2264,Z2853⟩,⟨⟨(R u96 Z771 96),Z4122,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 (R u92 Z1618 92) 96),Z2369,(R (R Z3261 u125 125) u128 128)⟩,⟨Z981,Z1841,(R u121 Z2531 121),Z3568⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3827,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1223 57),Z2039,Z2777⟩,⟨⟨(R Z628 u69 69),Z4052,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1450 u61 61),(R Z2297 u61 61),Z2897⟩,⟨⟨(R u65 Z830 65),Z4142,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1681 65),Z2410,Z3351⟩,⟨Z1043,Z1883,Z2621,Z3613⟩⟩,⟨⟨⟨Z448,Z3863,Z448,Z448⟩,(R u121 Z1261 121),(R u57 Z2074 57),Z2809⟩,⟨⟨(R u70 Z677 70),Z4072,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1490,(R Z2327 u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z882,Z4164,Z882,Z882⟩,Z1724,(R (R Z2458 u44 44) u64 64),Z3415⟩,⟨(R u6 Z1077 6),(R u6 Z1923 6),Z2690,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3762,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1144 71),(R u7 Z1973 7),Z2730⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4020,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u92 Z1353 92),Z2158,Z2837⟩,⟨⟨(R u71 Z727 71),Z4109,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1565 96),Z2356,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z937,Z1800,(R u57 (R u50 Z2490 50) 57),Z3509⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3805,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u96 Z1191 96),Z2011,(R u50 Z2758 50)⟩,⟨⟨(R Z601 u5 5),(R (R Z4038 u43 43) u107 107),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u92 Z1416 92),Z2268,Z2857⟩,⟨⟨(R u96 Z781 96),(R (R Z4127 u43 43) u107 107),(R u96 Z781 96),(R u96 Z781 96)⟩,(R (R u96 (R Z1637 u94 94) 96) u128 128),Z2377,Z3318⟩,⟨Z1000,Z1848,(R u50 Z2548 50),Z3574⟩⟩,⟨⟨⟨Z421,Z3833,Z421,Z421⟩,(R u57 Z1231 57),Z2045,Z2787⟩,⟨⟨(R u6 Z641 6),Z4058,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1465,(R Z2302 u61 61),(R Z2907 u128 128)⟩,⟨⟨Z840,Z4146,Z840,Z840⟩,Z1693,Z2418,Z3375⟩,⟨(R Z1053 u69 69),Z1890,Z2633,Z3635⟩⟩,⟨⟨⟨Z454,Z3874,Z454,Z454⟩,Z1275,(R u121 Z2098 121),Z2813⟩,⟨⟨(R u7 Z691 7),Z4076,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1502 u32 32),Z2331,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨Z898,(R (R Z1744 u66 66) u114 114),Z2462,Z3427⟩,⟨(R u70 Z1099 70),(R u70 Z1938 70),(R Z2694 u114 114),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1116 7),(R u70 Z1947 70),Z2700⟩,⟨⟨(R Z468 u66 66),Z3879,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1293 u28 28) u58 58),Z2117,Z2819⟩,⟨⟨(R u7 Z701 7),Z4084,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1547,Z2336,Z3158⟩,⟨Z913,(R (R Z1768 u3 3) u43 43),Z2472,Z3446⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3780,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),(R u71 Z1988 71),Z2739⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4026,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u92 Z1404 92),(R Z2167 u122 122),Z2843⟩,⟨⟨Z739,Z4114,Z739,Z739⟩,Z1571,Z2361,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z952,Z1827,(R u57 Z2502 57),Z3524⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3816,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u96 Z1200 96),Z2023,(R u50 Z2764 50)⟩,⟨⟨Z613,Z4044,Z613,Z613⟩,(R u92 Z1425 92),(R Z2274 u107 107),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4132,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1653 1),Z2385,Z3328⟩,⟨(R Z1027 u5 5),Z1860,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3591⟩⟩,⟨⟨⟨Z433,Z3841,Z433,Z433⟩,(R u121 Z1249 121),(R Z2059 u72 72),(R Z2801 u114 114)⟩,⟨⟨(R u6 Z651 6),Z4063,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1477 u94 94) u125 125),Z2311,(R u57 Z2926 57)⟩,⟨⟨Z856,Z4157,Z856,Z856⟩,Z1704,(R Z2431 u107 107),Z3384⟩,⟨(R u6 Z1065 6),Z1905,(R Z2646 u123 123),Z3649⟩⟩⟩,⟨⟨⟨⟨Z141,Z3737,Z141,Z141⟩,(R u7 Z1124 7),Z1952,Z2713⟩,⟨⟨Z477,Z3883,Z477,Z477⟩,Z1303,(R (R Z2140 u44 44) u58 58),Z2824⟩,⟨⟨Z709,Z4088,Z709,Z709⟩,Z1553,Z2341,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z924 u3 3),Z1778,(R Z2482 u128 128),Z3477⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3786,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1163,(R u71 Z1997 71),(R Z2748 u125 125)⟩,⟨⟨(R u92 Z563 92),Z4030,(R u92 Z563 92),(R u92 Z563 92)⟩,(R u96 (R u92 Z1408 92) 96),Z2261,Z2847⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4119,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1576,Z2366,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R (R Z977 u28 28) u52 52),Z1837,(R u121 Z2525 121),Z3563⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3824,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1212 u72 72),(R Z2034 u8 8),Z2768⟩,⟨⟨Z622,Z4048,Z622,Z622⟩,Z1431,Z2281,Z2889⟩,⟨⟨(R u65 Z821 65),Z4137,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1675 65),Z2396,Z3337⟩,⟨Z1037,(R Z1875 u5 5),(R (R Z2615 u52 52) u59 59),Z3603⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3860,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u121 Z1257 121),Z2064,Z2806⟩,⟨⟨(R u70 Z668 70),Z4068,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1486,(R Z2323 u125 125),(R u121 Z2942 121)⟩,⟨⟨(R Z866 u2 2),Z4161,(R Z866 u2 2),(R Z866 u2 2)⟩,(R Z1715 u2 2),Z2437,Z3390⟩,⟨(R u6 Z1073 6),(R u6 Z1918 6),Z2681,Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3759,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1130 7),(R u7 Z1967 7),(R Z2725 u61 61)⟩,⟨⟨Z501,Z4016,Z501,Z501⟩,(R (R Z1344 u28 28) u59 59),Z2150,Z2834⟩,⟨⟨(R u71 Z721 71),Z4105,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1562 96),Z2346,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨Z931,(R (R Z1797 u67 67) u107 107),(R Z2486 u128 128),Z3500⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3792,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1187 u8 8) u32 32),(R u71 Z2003 71),Z2753⟩,⟨⟨Z590,Z4034,Z590,Z590⟩,(R u96 (R u92 Z1412 92) 96),Z2265,Z2854⟩,⟨⟨(R u96 Z775 96),(R (R Z4123 u43 43) u107 107),(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 (R u92 Z1619 92) 96),Z2371,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u92 Z985 92),Z1842,(R u121 Z2532 121),Z3569⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3828,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1225 57),Z2040,Z2781⟩,⟨⟨Z633,(R (R Z4053 u43 43) u107 107),Z633,Z633⟩,(R Z1451 u61 61),(R Z2299 u61 61),Z2898⟩,⟨⟨(R u65 Z832 65),Z4143,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1682 65),Z2411,Z3352⟩,⟨Z1045,Z1884,Z2624,Z3620⟩⟩,⟨⟨⟨Z450,Z3866,Z450,Z450⟩,Z1263,(R u57 Z2081 57),Z2810⟩,⟨⟨(R Z682 u94 94),Z4073,(R Z682 u94 94),(R Z682 u94 94)⟩,Z1491,(R Z2328 u125 125),Z3052⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4165,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1730,(R Z2459 u64 64),Z3417⟩,⟨(R u70 Z1086 70),(R u6 Z1924 6),Z2691,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3763,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1146 71),(R u7 Z1974 7),Z2732⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4021,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u92 Z1354 92),Z2161,Z2838⟩,⟨⟨(R u71 Z729 71),Z4110,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1566 96),Z2357,Z3211⟩,⟨Z939,Z1812,(R u57 (R u50 Z2493 50) 57),Z3512⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3806,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1193,Z2016,(R u50 Z2759 50)⟩,⟨⟨(R Z602 u5 5),Z4039,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u92 Z1417 92),Z2269,Z2858⟩,⟨⟨(R u96 Z784 96),(R (R Z4128 u43 43) u107 107),(R u96 Z784 96),(R u96 Z784 96)⟩,Z1640,Z2379,Z3319⟩,⟨Z1004,Z1849,(R u50 Z2551 50),Z3575⟩⟩,⟨⟨⟨Z424,Z3835,Z424,Z424⟩,(R u57 Z1232 57),Z2048,Z2788⟩,⟨⟨(R u6 Z642 6),Z4059,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1466,Z2303,Z2908⟩,⟨⟨Z845,Z4153,Z845,Z845⟩,Z1695,Z2422,Z3376⟩,⟨(R Z1054 u69 69),Z1892,(R Z2641 u123 123),Z3641⟩⟩,⟨⟨⟨Z457,Z3875,Z457,Z457⟩,Z1277,(R u121 Z2100 121),Z2814⟩,⟨⟨(R u7 Z694 7),Z4078,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1505 u32 32),Z2332,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨Z900,(R (R Z1745 u66 66) u114 114),Z2465,Z3434⟩,⟨(R u70 Z1102 70),(R u70 Z1940 70),(R Z2695 u114 114),Z3707⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
