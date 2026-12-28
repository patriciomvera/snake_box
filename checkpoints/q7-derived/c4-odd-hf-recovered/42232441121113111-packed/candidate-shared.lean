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
private def s2438119 : Store4 := (node (node (node (node (node (lf 286739) (lf 12282380438) (lf 139103322218709) (lf 3506485)) (node (lf 100066162573463) (lf 5704851525) (lf 1612349146651181094) (lf 3441009)) (node (lf 12013854883) (lf 6241755205) (lf 69826572574823) (lf 126455917625396)) (node (lf 4094009381) (lf 121510330671253) (lf 2072701) (lf 128658296356966))) (node (node (lf 1679517) (lf 34638710399027) (lf 69825364451359) (lf 3211591)) (node (lf 102815008792731) (lf 1468229558850871362) (lf 136904835915977) (lf 3219847)) (node (lf 94569275629730) (lf 7449731147) (lf 132507192090831) (lf 139650191573046)) (node (lf 16040452263) (lf 1117015867454554312) (lf 2089198) (lf 16040452263))) (node (node (lf 10403094675) (lf 68723570860077) (lf 1585320401457348688) (lf 3490133)) (node (lf 10537361557) (lf 128106595147973) (lf 1630363545429098538) (lf 100065759117336)) (node (lf 127005875298467) (lf 12396644407632502292552) (lf 9372026984762365821102) (lf 128656283091016)) (node (lf 3691405331) (lf 122610245001371) (lf 3211529) (lf 3691405331))) (node (node (lf 10182981059645553156114) (lf 5570617411) (lf 7181492323) (lf 3539301)) (node (lf 1302685) (lf 113813212455107) (lf 132507057873101) (lf 116559507521576)) (node (lf 58827831877675) (lf 6107586627) (lf 1859795) (lf 1884262)) (node (lf 11363464596172608782372) (lf 68725987057749) (lf 3490073) (lf 11363464596172608782372)))) (node (node (node (lf 1597587) (lf 31339772813337) (lf 139103053717661) (lf 3424567)) (node (lf 1261038683667218440) (lf 117111478853827) (lf 131407277777095) (lf 3391859)) (node (lf 1351717) (lf 14027432133) (lf 69826572574767) (lf 138550545711156)) (node (lf 1417381) (lf 990909030104334484) (lf 208915598639164) (lf 139653412798566))) (node (node (lf 647199) (lf 11584834534455804051498) (lf 123710025195679) (lf 3457353)) (node (lf 102815008776339) (lf 127007486173379) (lf 136905372803241) (lf 3441021)) (node (lf 56627600613411) (lf 14966989007) (lf 132507192058031) (lf 123157785346106)) (node (lf 1974447) (lf 1794139) (lf 3187075) (lf 1974447))) (node (node (lf 12013756563) (lf 11658617006051033448476) (lf 123710025212113) (lf 3277151)) (node (lf 14832345237) (lf 128106595131529) (lf 131407546245323) (lf 1245208)) (node (lf 1035927981531652258) (lf 123709085573325) (lf 24696987758) (lf 139651399532616)) (node (lf 12550840499) (lf 999920078253801626) (lf 3260685) (lf 12550840499))) (node (node (lf 117110136283283) (lf 13624729795) (lf 15504007363) (lf 3457383)) (node (lf 1843357) (lf 129206375243971) (lf 139104396091597) (lf 126455112319016)) (node (lf 102816082665643) (lf 14295916691) (lf 2039929) (lf 2064508)) (node (lf 11363464596172608667668) (lf 68725718556701) (lf 3227941) (lf 11363464596172608667668)))) (node (node (node (lf 145138219417609) (lf 66524279136281) (lf 9298167940976811278492) (lf 3359035)) (node (lf 14563877013) (lf 112163609419970) (lf 1071984270166999238) (lf 3252619)) (node (lf 29140078370853) (lf 15906480325) (lf 69826438324303) (lf 116560447045686)) (node (lf 4228243495) (lf 123709622493337) (lf 16980476124) (lf 139653681234026))) (node (node (lf 1695919) (lf 12550815914) (lf 140202699612319) (lf 3342667)) (node (lf 837756402579759250) (lf 126457663250626) (lf 1117024664621465768) (lf 3359103)) (node (lf 10847144907794660253730) (lf 16040714443) (lf 131407411994799) (lf 136351925076026)) (node (lf 131953073684648) (lf 12765570287955625000986) (lf 3326211) (lf 131953073684648))) (node (node (lf 29138736029715) (lf 69823216705583) (lf 15101305049) (lf 3440993)) (node (lf 6375858207) (lf 8560262142083443769480) (lf 131407411765419) (lf 128653061865496)) (node (lf 10920724715757726105608) (lf 132505178579145) (lf 16175194345) (lf 126458065109076)) (node (lf 12282388643) (lf 53332555817045) (lf 3211535) (lf 12282388643))) (node (node (lf 810733705035423890) (lf 8338874188302428700867) (lf 1053968771877191842) (lf 3441003)) (node (lf 2617548835) (lf 129207314800843) (lf 1080994218401956012) (lf 138549740404776)) (node (lf 129205167038635) (lf 51132995625029) (lf 25233924152) (lf 138553095848026)) (node (lf 99517749035156) (lf 139103322218715) (lf 3408169) (lf 99517749035156)))) (node (node (node (lf 13423149193) (lf 66524279021593) (lf 53332690034719) (lf 3309887)) (node (lf 50031738740763) (lf 1630279) (lf 1071983720075411622) (lf 3449251)) (node (lf 10773132750418941878306) (lf 5436465223) (lf 110620845065368920025317422) (lf 128655075131446)) (node (lf 1433767) (lf 136904298930377) (lf 210015244632126) (lf 138555109113976))) (node (node (lf 1812111379) (lf 102816283967642) (lf 1144037465621381278) (lf 3375445)) (node (lf 4093878293) (lf 1477220814650114056) (lf 1925227) (lf 3473791)) (node (lf 127005338443943) (lf 8781650092566125297862) (lf 140203773452463) (lf 1638472)) (node (lf 3557187619) (lf 122610379350171) (lf 3482023) (lf 3557187619))) (node (node (lf 46731190542357) (lf 11732412989545260630046) (lf 843875) (lf 3375461)) (node (lf 1826975) (lf 58829979639883) (lf 1071986469458493610) (lf 98967321215016)) (node (lf 128104447402149) (lf 1728595) (lf 811091) (lf 138552693194836)) (node (lf 1482805) (lf 51133398294557) (lf 3326223) (lf 1482805))) (node (node (lf 100615582834835) (lf 46734412128323) (lf 195719646969892) (lf 3285391)) (node (lf 11208532131) (lf 1679437) (lf 62129856929895) (lf 109963242962996)) (node (lf 129205167022243) (lf 1531270608053633044) (lf 2040024) (lf 131956428636256)) (node (lf 11437260579666835947558) (lf 121510733455517) (lf 3195179) (lf 11437260579666835947558))))) (node (node (node (node (lf 548899) (lf 100617260679318) (lf 123709890928797) (lf 3522869)) (node (lf 100066162565266) (lf 5704884293) (lf 1612345298024710182) (lf 3457393)) (node (lf 15235080355) (lf 13758980293) (lf 62129856897103) (lf 128654940913716)) (node (lf 1417387) (lf 990910679573217476) (lf 25502392412) (lf 131956831289446))) (node (node (lf 1679533) (lf 34638710399019) (lf 12913153249393756454942) (lf 3227975)) (node (lf 120407194837147) (lf 113812943986883) (lf 136904835915945) (lf 3375485)) (node (lf 98967590576290) (lf 6375989319) (lf 132507192090799) (lf 109963645616186)) (node (lf 11745468585) (lf 1008925627771322520) (lf 2089182) (lf 11745468585))) (node (node (lf 12013707411) (lf 68723570860061) (lf 193520556818524) (lf 3359067)) (node (lf 14832345243) (lf 128107668906183) (lf 1630363545428901930) (lf 102264782405656)) (node (lf 127005875364007) (lf 12396716465226540220488) (lf 9372026984762097385646) (lf 131954818023496)) (node (lf 3959840803) (lf 120410684874907) (lf 3178765) (lf 3959840803))) (node (node (lf 99516071190675) (lf 13356277955) (lf 6913024067) (lf 3359079)) (node (lf 1302681) (lf 120410416455883) (lf 132507057873069) (lf 1376296)) (node (lf 58827831894059) (lf 6107586579) (lf 1859763) (lf 1917034)) (node (lf 11363464596172608782356) (lf 68725987057741) (lf 3195163) (lf 11363464596172608782356)))) (node (node (node (lf 1597603) (lf 66524279136309) (lf 9298167940976811344076) (lf 3473719)) (node (lf 1261038683667202056) (lf 117111747289283) (lf 131407277777063) (lf 3424627)) (node (lf 29139809902627) (lf 14832771277) (lf 69826438324327) (lf 139650057355316)) (node (lf 1941677) (lf 990910679573102740) (lf 16980476124) (lf 131957099724906))) (node (node (lf 148439304618014) (lf 11584834534455804051482) (lf 140202833862863) (lf 3490121)) (node (lf 120407194820755) (lf 113263121064130) (lf 132506789159081) (lf 3473789)) (node (lf 56628003282983) (lf 16040730831) (lf 140203907735727) (lf 126456320278586)) (node (lf 1417385) (lf 51133398278219) (lf 3195139) (lf 1417385))) (node (node (lf 14161240211) (lf 34638576148527) (lf 123710025179345) (lf 3318163)) (node (lf 4228112411) (lf 7969930299079227113608) (lf 131407546245291) (lf 119856968712216)) (node (lf 1384489) (lf 132505178595529) (lf 202317723713616) (lf 1736788)) (node (lf 12148170915) (lf 990912328639266970) (lf 3293453) (lf 12148170915))) (node (node (lf 99516339658901) (lf 14161600707) (lf 15504007331) (lf 3539303)) (node (lf 1843353) (lf 129207314784459) (lf 139104396091565) (lf 128654135607336)) (node (lf 129204361732267) (lf 14698569923) (lf 3080313) (lf 2080894)) (node (lf 99517816152213) (lf 105180088500219139439820828) (lf 3211559) (lf 99517816152213)))) (node (node (node (lf 110512261243017) (lf 31339638497305) (lf 9298167940976408625308) (lf 3391803)) (node (lf 972861642219094152) (lf 116561655931074) (lf 1071984270166999206) (lf 3375481)) (node (lf 3020234789) (lf 15906611405) (lf 69826438324271) (lf 1490998)) (node (lf 7449468967) (lf 136903762026697) (lf 2089087) (lf 136355548954736))) (node (node (lf 13825851550) (lf 12550815898) (lf 1144037465621479630) (lf 3178833)) (node (lf 981871590655615122) (lf 1646665) (lf 1080992019110232232) (lf 3383707)) (node (lf 10847144912193109418018) (lf 14966972615) (lf 140203773485263) (lf 138550948364346)) (node (lf 1466419) (lf 12765570287405265141786) (lf 3350935) (lf 1466419))) (node (node (lf 46730922074131) (lf 69823216705567) (lf 15101305041) (lf 3473761)) (node (lf 10551960982613777399830) (lf 8560262142083443753096) (lf 129207851638955) (lf 131951596797976)) (node (lf 1333096278779019272) (lf 132506252353741) (lf 16175177961) (lf 128657088397396)) (node (lf 12282388627) (lf 68725987057755) (lf 3244303) (lf 12282388627))) (node (node (lf 954848893111279762) (lf 1613893) (lf 6644342821) (lf 3457387)) (node (lf 2885984291) (lf 129207314768067) (lf 1135037413930401964) (lf 139649252048936)) (node (lf 102816082649251) (lf 46734814781461) (lf 25233924152) (lf 139652607492186)) (node (lf 99517749035156) (lf 123709890977949) (lf 3424553) (lf 99517749035156)))) (node (node (node (lf 630829) (lf 11511025036863824265240) (lf 69825498701903) (lf 3350935)) (node (lf 50031738707987) (lf 56629748359235) (lf 136905372803303) (lf 3473785)) (node (lf 99517145063587) (lf 6376005711) (lf 110621361574202983892762670) (lf 131953610063926)) (node (lf 1958063) (lf 123709622395033) (lf 210015244501054) (lf 139654620758136))) (node (node (lf 5570207763) (lf 33539064504365) (lf 1144036915530023070) (lf 3391829)) (node (lf 6241361941) (lf 1477224663142154248) (lf 61030076801099) (lf 3506559)) (node (lf 127005875314855) (lf 1712209) (lf 9372026984762366017742) (lf 119860189937736)) (node (lf 3557187603) (lf 121510733439131) (lf 3514795) (lf 3557187603))) (node (node (lf 46732801155093) (lf 4765294659) (lf 876643) (lf 3391845)) (node (lf 10671579287) (lf 58829979607107) (lf 1062978719843958954) (lf 100066832859176)) (node (lf 15637749927) (lf 6107603027) (lf 811059) (lf 139652204838996)) (node (lf 33538661834789) (lf 68725718605901) (lf 3195157) (lf 33538661834789))) (node (node (lf 100615985504407) (lf 5704818755) (lf 23891312676) (lf 3309935)) (node (lf 11476967587) (lf 5167996997) (lf 69826572574827) (lf 116560312827956)) (node (lf 837765199746654370) (lf 12544200348022960848916) (lf 16712007896) (lf 136354475212896)) (node (lf 11437260579666835947542) (lf 139103053766861) (lf 3391797) (lf 11437260579666835947542))))) (node (node (node (node (lf 141841429446674) (lf 12282282134) (lf 139103322218653) (lf 3359031)) (node (lf 1253401) (lf 11953868503918762827842) (lf 131407277777123) (lf 3482023)) (node (lf 15235113123) (lf 14832738507) (lf 62129856897071) (lf 131953475846196)) (node (lf 11611234469) (lf 990910679573217428) (lf 25502392380) (lf 136354877866086))) (node (node (lf 13691617436) (lf 34638576115755) (lf 123710025195727) (lf 3342663)) (node (lf 102814874558611) (lf 127007083520195) (lf 128108608430249) (lf 3391869)) (node (lf 98967590600869) (lf 7449862223) (lf 140203907735783) (lf 116560715481146)) (node (lf 1433773) (lf 1117012018828214424) (lf 17114710238) (lf 1433773))) (node (node (lf 10403111059) (lf 68723570810925) (lf 193520556818512) (lf 3391835)) (node (lf 1286293) (lf 128107132035269) (lf 1630361895557480490) (lf 109961363914776)) (node (lf 819750800968704162) (lf 12396716473473078771788) (lf 1974385) (lf 136352864600136)) (node (lf 3959840787) (lf 999920078253867210) (lf 3195149) (lf 3959840787))) (node (node (lf 99516339626131) (lf 13624713411) (lf 7181459523) (lf 3408231)) (node (lf 1843359) (lf 129206509478091) (lf 139104127639757) (lf 119858042454056)) (node (lf 58827831861283) (lf 14698586323) (lf 1728691) (lf 1966192)) (node (lf 11363446580124630417428) (lf 68725987057693) (lf 3277083) (lf 11363446580124630417428)))) (node (node (node (lf 13020446866) (lf 31339772715033) (lf 8265136760400524181660) (lf 3178809)) (node (lf 10268893333) (lf 117111747322053) (lf 128108608413863) (lf 3473779)) (node (lf 2751766563) (lf 15906513101) (lf 61030076833871) (lf 102266795671606)) (node (lf 15906218149) (lf 123709622493385) (lf 2072812) (lf 136355146301546))) (node (node (lf 1433759) (lf 11584825526706189451290) (lf 140202833862815) (lf 3162443)) (node (lf 120409073901723) (lf 126457260597442) (lf 136904835670185) (lf 3506557)) (node (lf 56628540153895) (lf 13893198023) (lf 140203773485287) (lf 128655343566906)) (node (lf 1974445) (lf 52232909905995) (lf 3219847) (lf 1974445))) (node (node (lf 7748434236364146507923) (lf 34638576148511) (lf 15101321433) (lf 3375457)) (node (lf 6375596059) (lf 8560226109437932765320) (lf 130307900137643) (lf 123155503644696)) (node (lf 1333096278779019300) (lf 132506252353743) (lf 24696987728) (lf 119860995244116)) (node (lf 12148170899) (lf 999919527894007962) (lf 3326221) (lf 12148170899))) (node (node (lf 117110136316053) (lf 15235342531) (lf 15772442819) (lf 3359083)) (node (lf 123155906789528) (lf 120410416439491) (lf 1135039063399416012) (lf 131952670539816)) (node (lf 102815948431523) (lf 14698569875) (lf 25233924152) (lf 123159932829786)) (node (lf 12148162724) (lf 123709890978005) (lf 3227943) (lf 12148162724)))) (node (node (node (lf 11275534473) (lf 66524279119913) (lf 1826911) (lf 3277117)) (node (lf 1269787) (lf 116561924366530) (lf 1044962122311188646) (lf 3408249)) (node (lf 3557105701) (lf 8707854109071898132676) (lf 69826438291535) (lf 123157516910646)) (node (lf 7449600047) (lf 119311307448473) (lf 69826438225983) (lf 138554572243056))) (node (node (lf 1204243) (lf 12550750362) (lf 1008928926708908190) (lf 3211601)) (node (lf 1286173) (lf 44535120453701) (lf 1117020816129196200) (lf 3408255)) (node (lf 127004935774371) (lf 16040714439) (lf 140203773485231) (lf 139650460008506)) (node (lf 3691421747) (lf 122610379350227) (lf 3416479) (lf 3691421747))) (node (node (lf 29139004465171) (lf 69823216672815) (lf 1013431976714764496) (lf 3490145)) (node (lf 1302683) (lf 1663051) (lf 1071986469458690250) (lf 138548666662936)) (node (lf 1333096278779002888) (lf 132506252353737) (lf 16175177937) (lf 131955623329876)) (node (lf 12550824099) (lf 53332555816989) (lf 3260687) (lf 12550824099))) (node (node (lf 1237015) (lf 46734143692867) (lf 23891558468) (lf 3506539)) (node (lf 3422855203) (lf 981897982156300482) (lf 1135039063399170220) (lf 100067638165556)) (node (lf 129204361715875) (lf 1531274456545771588) (lf 16712007896) (lf 126458870415456)) (node (lf 12148048020) (lf 121510733455565) (lf 3457321) (lf 12148048020)))) (node (node (node (lf 147339658756124) (lf 11511308765289750265880) (lf 69825498701855) (lf 3195205)) (node (lf 10404224882845128286226) (lf 56630151028807) (lf 132506789404873) (lf 3506553)) (node (lf 99517413499043) (lf 7449747535) (lf 132507192090855) (lf 136351656640566)) (node (lf 11745452199) (lf 136904298930329) (lf 1720444884026638398) (lf 139654889193596))) (node (node (lf 1812127763) (lf 33539064504349) (lf 1843297) (lf 3424597)) (node (lf 6241624093) (lf 1477224663142137864) (lf 61030076801067) (lf 92369177608216)) (node (lf 100617059360931) (lf 53331750412361) (lf 9372026984762366017710) (lf 123158724870216)) (node (lf 3959873587) (lf 121510733373595) (lf 3547567) (lf 3959873587))) (node (node (lf 46732801187861) (lf 5033730115) (lf 811075) (lf 3424613)) (node (lf 14966579355) (lf 12175256455500821782594) (lf 1071985919098699946) (lf 102265856147496)) (node (lf 1044928033423917192) (lf 5704933443) (lf 679987) (lf 1785946)) (node (lf 29140480991253) (lf 68725718605853) (lf 3227925) (lf 29140480991253))) (node (node (lf 100615985488019) (lf 46734412161093) (lf 1892455) (lf 3375473)) (node (lf 15235063971) (lf 6241755211) (lf 62129856929871) (lf 1474612)) (node (lf 1053937981860438178) (lf 121510599237829) (lf 16712007896) (lf 138553498501216)) (node (lf 11437233557518980268054) (lf 139103053766813) (lf 3424565) (lf 11437233557518980268054))))) (node (node (node (node (lf 1335443) (lf 31339772813353) (lf 139103053717709) (lf 3408183)) (node (lf 10330428896601853558792) (lf 112713432342723) (lf 128108608643239) (lf 3359091)) (node (lf 8338730055520019054755) (lf 15906480331) (lf 69826572574799) (lf 136351522422836)) (node (lf 15906218155) (lf 972894631594852500) (lf 208915598639164) (lf 138553901154406))) (node (node (lf 385055) (lf 34638576115739) (lf 140202833862875) (lf 3424585)) (node (lf 120409073885339) (lf 127007486189767) (lf 136905372803273) (lf 3416479)) (node (lf 1368103) (lf 14027448519) (lf 132507192058063) (lf 1523770)) (node (lf 1433769) (lf 1117015867454455960) (lf 3162371) (lf 1433769))) (node (node (lf 14161207443) (lf 68723570810909) (lf 193520556802128) (lf 3277149)) (node (lf 1810589) (lf 128107668906181) (lf 13355938164155175485482) (lf 116558433779736)) (node (lf 1035923583082487970) (lf 114912858317001) (lf 202317723713616) (lf 138551887888456)) (node (lf 12282405043) (lf 999920078253867162) (lf 3244301) (lf 12282405043))) (node (node (lf 117108525670547) (lf 15235326147) (lf 15772475619) (lf 3424615)) (node (lf 1286297) (lf 120410282221763) (lf 139104127639725) (lf 123156577386536)) (node (lf 10994736874783114616866) (lf 14295916739) (lf 15168323762) (lf 2031736)) (node (lf 11363464594523139899412) (lf 68725718556749) (lf 3440927) (lf 11363464594523139899412)))) (node (node (node (lf 40134926082057) (lf 66524279136297) (lf 9298167940976811344028) (lf 3309881)) (node (lf 14563877015) (lf 954875284611965122) (lf 131407143297191) (lf 3506547)) (node (lf 3557072931) (lf 14832738501) (lf 61030076833839) (lf 109963377180726)) (node (lf 7449468971) (lf 136904298930389) (lf 2072796) (lf 138554169589866))) (node (node (lf 1695903) (lf 102816351084699) (lf 140202699612367) (lf 3195211)) (node (lf 120409073868947) (lf 126457663258823) (lf 1117024664621465800) (lf 3539325)) (node (lf 56628540137507) (lf 14966972619) (lf 131407411994831) (lf 131953878499386)) (node (lf 1974441) (lf 12765570287955625001034) (lf 3227907) (lf 1974441))) (node (node (lf 1220629) (lf 69823216705591) (lf 15101321425) (lf 3408225)) (node (lf 6375596055) (lf 8560262138234951729288) (lf 131407411962027) (lf 126454038577176)) (node (lf 1333088032240467976) (lf 123709085556937) (lf 132507192107241) (lf 123159530176596)) (node (lf 12550856883) (lf 1810525) (lf 3162383) (lf 12550856883))) (node (node (lf 117110136348821) (lf 14161633475) (lf 15772442787) (lf 3391851)) (node (lf 1335331) (lf 129206509461699) (lf 1135039063399415980) (lf 136350717116456)) (node (lf 129204227498147) (lf 1744981) (lf 25233924152) (lf 136354072559706)) (node (lf 12148162708) (lf 123709890977997) (lf 3309863) (lf 12148162708)))) (node (node (node (lf 13423018121) (lf 66524279119897) (lf 69825498701915) (lf 3277119)) (node (lf 50031738724379) (lf 116561924391109) (lf 1071984270166769830) (lf 3424633)) (node (lf 3557138469) (lf 1695823) (lf 69826438291503) (lf 126456051843126)) (node (lf 1433771) (lf 136903762026649) (lf 210015244632158) (lf 139654083887216))) (node (node (lf 1543675923) (lf 102816283967642) (lf 1144037465621479582) (lf 3342673)) (node (lf 6241361947) (lf 44535120437257) (lf 1117024664621220008) (lf 3441023)) (node (lf 100617059377319) (lf 16040845519) (lf 140203773452495) (lf 116561655005256)) (node (lf 3959857203) (lf 122610379350219) (lf 3449251) (lf 3959857203))) (node (node (lf 46732801122323) (lf 69823216672799) (lf 1859683) (lf 3514795)) (node (lf 1302679) (lf 58829979623499) (lf 1071986469458690218) (lf 139648178307096)) (node (lf 11342766245) (lf 1080987069898670284) (lf 1085498367919587536) (lf 136353669906516)) (node (lf 12550824083) (lf 68725718605909) (lf 3293455) (lf 12550824083))) (node (node (lf 30238650343447) (lf 4899512387) (lf 23891558436) (lf 3162479)) (node (lf 6644129827) (lf 1053955576194228418) (lf 1957999) (lf 102266661453876)) (node (lf 129205167055019) (lf 1531274456545771540) (lf 2040040) (lf 128657893703776)) (node (lf 1499191) (lf 139103053766869) (lf 3522857) (lf 1499191)))) (node (node (node (lf 1417373) (lf 1531963) (lf 69825364451407) (lf 3227973)) (node (lf 10404368998033204142098) (lf 1468216364308684866) (lf 132506789404841) (lf 3187075)) (node (lf 99517413531813) (lf 6375989323) (lf 140203907735787) (lf 138550679928886)) (node (lf 16040452267) (lf 136903761928345) (lf 17114710238) (lf 16040452267))) (node (node (lf 10134659219) (lf 68723570860085) (lf 53332690051153) (lf 3473749)) (node (lf 1286299) (lf 114912455614661) (lf 1630363545429098570) (lf 98966247473176)) (node (lf 127005338427555) (lf 62128917192777) (lf 8855513644349823500462) (lf 126457259802696)) (node (lf 3691405347) (lf 122610245066907) (lf 3383707) (lf 3691405347))) (node (node (lf 10182981046451145187346) (lf 5033746499) (lf 811043) (lf 3457381)) (node (lf 14966579351) (lf 12175328513094859710530) (lf 139104396091627) (lf 109962437656616)) (node (lf 1400875) (lf 5704933395) (lf 203416228479026) (lf 1835104)) (node (lf 33538930286629) (lf 53332555767885) (lf 3277077) (lf 33538930286629))) (node (node (lf 86871620378770) (lf 5167980613) (lf 1612349146651181126) (lf 3408241)) (node (lf 11476983971) (lf 6241787981) (lf 62129856929839) (lf 123157382692916)) (node (lf 1417261) (lf 119311307415701) (lf 16712007896) (lf 139653010145376)) (node (lf 12282380454) (lf 123709890928845) (lf 3473717) (lf 12282380454))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7c23cfc06d070d 0x4ec24a47a18236 0x99c13284d48f47 0x1a1c35986928f4b) (w 0x1aa23d3c55f0ada 0x1eae2c187a98b6e 0x17423d6c5d10055 0x1401585ab0d42)) (q (w 0x1ec617682708f5f 0x16623d9c2810e79 0x158c3d147b5849e 0x1ede0e482328f47) (w 0x139627384e50049 0x1ee62df86930ad5 0x170a302c6b30c09 0x1400e85a70d3e))) (q (q (w 0x1ef602b805d0f77 0x1efe23682f309b5 0x15c2d3c5a70009 0x13e424047c18b52) (w 0x742d685c48f87 0x322e8c5d10b8b 0x1f1e0ea87c583ae 0x321fdc3fb0049)) (q (w 0x1f2e1b687c986d6 0x1d3a3e6c4670acd 0x4b40fc47b38f66 0x1f462dc865e8f9f) (w 0x2bc1e347d388ea 0x1f5e02781e48fab 0x1a523ecc6850cd1 0x162a3edc65b0d4e)))) (q (q (q (w 0x61c01247dd860e 0x116c26347df860e 0x1f860bc800c898f 0x12fa336c6b30cd9) (w 0x149c01947e388b6 0x1f9e22d84c08fcb 0x123f4c17909b9 0x16b62d685ab08ba)) (q (w 0x157a3eec3050fb9 0x116423b47eb86b6 0x1fbe14084788fdb 0x7823f8c6b30cc5) (w 0x15d23f9c1b7047e 0x1a4431147f58936 0x15ca3fbc5d30c47 0x1fee2dc87f98d36))) (q (q (w 0x17d2315c5bb0c55 0x16fc30847fb8ff6 0x17b634885ec8c23 0x16d432d845908f1) (w 0x1a023fec5710d2a 0x15c23ffc6970d32 0x1acc35848018fb6 0x17fa402c6931007)) (q (w 0x1a9c31d48078fa2 0x190432b86009013 0x197c342863e8c03 0x1902405c3790cbf) (w 0x20361bc85bb8b76 0x180a407c8050add 0xfb41e346038b7a 0x204e17983cc9023))))) (q (q (q (q (w 0x542408c3651021 0x71c10041518ff6 0x205620b859a8ff7 0x1a5440bc6a70d49) (w 0x206e2b985871033 0x15da292c5250b41 0xa2c1c1481d8946 0x17d62dc85f4903f)) (q (w 0x8ca410c1cf0401 0x1a842f14823839e 0x166c19285988bc7 0x20962db8696864b) (w 0x1782413c4a70ae9 0x20a634e85e18cae 0x196a415c4eb0049 0x203c2cb482d8d4e))) (q (q (w 0x17ee35385fa901f 0x1114417c31d0b2d 0x1ee435848318836 0x14de29b859e8f73) (w 0x1202419c13b0925 0x120a41ac4590a02 0x116423f483788b2 0x18f241dc5011073)) (q (w 0x1ea42fe483d8f52 0x13a6274882a8f53 0x1962415c80b0fdd 0x1a642f9483f9006) (w 0x210628a85968be7 0x8e22dec5bd0bed 0x6d40f245f7815e 0x211635485829087)))) (q (q (q (w 0x1762423c56309ad 0x7b22d9c02b0b66 0xc6c41745d98392 0xd261a483148637) (w 0x9642ea86790c2d 0x1fc432c46178056 0x212628f859e905f 0x160c425c8030d45)) (q (w 0x80e0938202909b 0x1262427c8090d29 0x1a143144851824e 0x214e3dc859a8c53) (w 0x16d442ac6950ad5 0x21661bc863b10af 0x1f6c2b5485b86b2 0x1f9629487e490bb))) (q (q (w 0x124242fc5590fdd 0xff41fd4861854e 0x1634275858f07f7 0x218e187829489d7) (w 0x124a147c30f051d 0x13a2294c529027e 0x21962c7858d0812 0x7c2433c365078d)) (q (w 0xc0c14a486981f2 0x1a7c316486b84ca 0x175c325867a8c5b 0xdd2436c02b0a32) (w 0x21be23a865f8cbe 0x215c35248718502 0x1972439c58310af 0x21de23a88758f56)))))) (q (q (q (q (q (w 0x16ec1bb48798502 0x16a42d345bb8d3a 0x16a640584748b4f 0x11d243dc85d08e9) (w 0x16c1bb487d8502 0x1a5e3d5869690ff 0xaa440c5c30039 0x1a842d545d18ba2)) (q (w 0x220e22d84748b57 0x116c442c28308e9 0x22260968482910f 0x11d2445c3e10b05) (w 0x142c240488d84fe 0x224619f854c911f 0x7b2449c33f0a8d 0x197423b4895838e))) (q (q (w 0x142c23f48978b6e 0x21f4140880a9133 0x227617b83cc9137 0x11da44fc45b08ed) (w 0x15bc34a85b50cb6 0xfc61f8858e8cb7 0x11da450c1410931 0x18b42e148a390ba)) (q (w 0x165a2e1c01d05ba 0xa041ba48a589f6 0x22a608a81e4914f 0x9b613682670599) (w 0x22ae003800908e1 0x1a1e2df86870abd 0x22b622c812f0901 0x15c2457c46709a9)))) (q (q (q (w 0x201c3f745bb8b76 0x199a403c11503c2 0x1a6430448b18d32 0x22ce19f84408c13) (w 0x79245ac12d0901 0x1fdc01548b780b6 0x16d431d88a68fef 0x16dc35b85968c77)) (q (w 0x1ee42cb45b78cce 0x133e26782388ccf 0x159a45cc1150fd9 0x194c22048bb9156) (w 0x8c22dcc6830b72 0x11bc3f448bd839e 0x22fe40b864e8fd3 0x165a460c6970ad9))) (q (q (w 0x19f2461c5831096 0x151c35888c58d66 0x222622c88888d63 0x16d62da86a50b05) (w 0x198c2df86a30b05 0x231e11f85868b7f 0x2272464c27308e9 0x195244ec009015e)) (q (w 0x142c33346558cae 0x1a14334847e9197 0x174e2e9802a8cd3 0x18ee2b5863b0d29) (w 0x213e2b5884f06e9 0x124a341c6850d05 0xf3c43948cd826a 0x167e296859e919f))))) (q (q (q (q (w 0x8e2468c0490161 0x1a40f748d389a6 0x189e34c862691ab 0x1ae22dfc5bf1075) (w 0x1a6432e46698cd2 0x235e0e785668cbb 0x151c46cc5b50cfd 0x1eae3d5863c91b7)) (q (w 0x18f246ec28106ea 0x71c0f7463d8d32 0x238608487ec91bf 0x19da471c1b703c1) (w 0x20bc23a46778d3e 0x99417b482f88fe 0x1f4e3e9868c85ef 0x1e022e7c69f0b9d))) (q (q (w 0x1faa34fc45908b6 0x15da3e9c2810fa6 0xd6c45348e58952 0x14ae29585a0914f) (w 0x19043f586570d1d 0x1906140835b06ea 0x157a32bc2810e75 0xd6c43746898d12)) (q (w 0x116443847eb8502 0x21c603d820090df 0x239e19f84f90a8d 0x101e20484070049) (w 0x110a358c6b10f69 0x13c2474c65107ca 0x8aa475c021003e 0x7fa476c1bd049e)))) (q (q (q (w 0x117414248ef8276 0x22ea478c47708f6 0x8c277404b8096 0x205c33f44ed89da) (w 0x1202277c5490b0a 0x12b42be48bb88b2 0x198e462866291e7 0x231606a80bf01d9)) (q (w 0x8c247ac3d31181 0x5e411848f78392 0x23ee0c2823091f3 0x1a9635386a50b09) (w 0x8c247ec3d30b05 0x153247fc10101fe 0xe7c2be431d863a 0x1a8430e4901895a))) (q (q (w 0x187e348861e8c3b 0x12423c8470461 0xf8c2c145ab8b56 0x241606380249207) (w 0x163c0c589078626 0xf4c3a649098b1a 0x7432585ca9217 0x243620e859a8b97)) (q (w 0x64c0fc490f84ae 0x91c2c34911832a 0x245621385a29227 0xaa48bc18702f9) (w 0x2ec2c345cf8b9e 0x246e0b882309233 0x247627084e30049 0x148e29185210065))))))) (q (q (q (q (q (q (w 0x19ba48fc6a50d29 0x1a642fe466f8d4e 0x248648f856e8bfb 0xce2339c6850ce5) (w 0x14bc26a468585e2 0x151a491c2f108ce 0x3ac1d242b5856a 0x73c47743a588aa)) (q (w 0xbde18182f6924b 0x21a2294c46b0a51 0xdb444e486983a2 0x12e024804a913b) (w 0x1f4a417c459105d 0x16bc00247d388b6 0x162d880048b5f 0x722d8c5c90039))) (q (q (w 0x173400e45c78b8e 0x17262ea802a803b 0x34a015c5d70055 0x1a342af40d38bce) (w 0x1756345855e8b9b 0x190a2afc68f0abd 0x1a9c30945d78d66 0x184e35386448bcf)) (q (w 0x1752321c6a70d11 0x1a842ed45d58d32 0x17e635085f88bb7 0x1772317c6a10c5d) (w 0x1a442f445dd8d22 0x16be34885ae8bd3 0x17222d8c6790b61 0x192c01545c98cf2)))) (q (q (q (w 0x1630d80048057 0x1fb200ec61b0039 0x61c26e461b8226 0x12842bd464589aa) (w 0x1fca33cc3930c97 0x191427a4689822a 0x1ea42c2468b89aa 0x2352346c23f0d12)) (q (w 0xa2c345468f839a 0x60c26b469184ca 0x7341b485668d33 0xe1c06483828d43) (w 0x1a9c20883828d4f 0x7d40e581208d4f 0xa2416546b383de 0x1fce14682ca8f53))) (q (q (w 0x159a493c0df00fd 0x10ca494c36708da 0x159a219c437005e 0x10e221bc46f0396) (w 0xcdc2a1892b805a 0x1e244448720925b 0x93c2cd48898de6 0x24c634f8474925f)) (q (w 0x2c2499c8830f21 0x229438c493581ba 0x223a49bc92f0e36 0xccc158488f88c2) (w 0x20606f80808563 0x24e6199832f04e1 0x24ee26e864502f5 0x135249ec031065e))))) (q (q (q (q (w 0x247426b493f923a 0x4fc24c494182f2 0x67c0d081069287 0x251e06c80ec928b) (w 0x1dce3bf83d30ee5 0x252610c800f02a9 0x252e108820f0d79 0x252c36d82190d81)) (q (w 0x253603781ee9297 0x253e194833305a1 0x7e24a8c16b09b1 0x105c3ae4953837a) (w 0x1b6a4aac76b0ebe 0x1bd24abc6d90416 0x15b44ab820f042a 0x20c41ef85d092af))) (q (q (w 0x8ec3a5875f0886 0x195408a81e1047a 0x166c12882530d3a 0x17ec0db86931006) (w 0x1eba1efc56f0d2a 0xf7c371495988be 0x85437e43df8dfa 0x1eb21efc3df0dc6)) (q (w 0xf7c393495b8bc6 0x25761e8844287bf 0x25621efc3df0ecd 0x25541ef495988ba) (w 0x1d821efc5a30ed6 0x11643a8495f88b2 0xa0c1ba49618c86 0x2596250857692c7)))) (q (q (q (w 0x116414087610e72 0x6dc404864306ea 0x259c327895c92cf 0x25761ad875f07a2) (w 0x25724b3c0050c49 0x190c35a495d92aa 0x7440a34969925e 0x1d2c4ae875c92d7)) (q (w 0x256c04e495d8dfa 0x168c4ae8726813b 0x6dc32143df87be 0x2576272858c92b7) (w 0xeca204c58f0812 0x17742e3403d807a 0x25be1cb857892db 0x1d844b8c49b0aed))) (q (q (w 0x2294285876512e7 0x45423b49758b2e 0x1adc32e897788b6 0x1bf4204876312ea) (w 0x25543b587690dc6 0x25e622d864292eb 0x17424bdc2150ad9 0x1d8a4bec25304a2)) (q (w 0x20b4204897f913e 0x1bf44bd81150d2a 0x25d43b487670dc6 0xf7e219821f07be) (w 0x165a4bac3350555 0xf441bb49818d6a 0x4b4447498380b6 0x8ec08881e0930b)))))) (q (q (q (q (q (w 0x4ac09487ae8223 0x261e1b086428477 0x262619f84fb0a8d 0x20162b68805125d) (w 0x1b4a4c5c3630b5d 0xd7c2d3498d9166 0xdcc23c498f86ba 0x26460f283738ab2)) (q (w 0x1ed2088c1b70221 0x1474248499389f6 0x265e1fb858e932b 0x25724ccc32f05ed) (w 0x11ea4cdc58f07fa 0x4fc019499d822a 0x268600782bc933f 0x59c1168039013d))) (q (q (w 0x78a0b3c5e30bf2 0x8f60db823d00ba 0x5be237816f09ad 0x163a2f1c39f0c95) (w 0x49c44745f987fa 0x163c0c583fa8c97 0x269622d87629347 0x11ea4d1c9a30b19)) (q (w 0x119c26b49a78502 0x26ae27d87629353 0xc6c22049ad8eca 0xd7413c8374935f) (w 0x64e0c9814c84f3 0x217e140885f06e9 0xde204ac095078d 0x8543b349b18502)))) (q (q (q (w 0x7440e9800c9367 0xf7e4d183de936b 0x16aa4dbc0ff02f5 0x1da24dcc35d06be) (w 0x13ec3bb43df87be 0x117c2d649bb8ef2 0x220413c85aa8b5b 0x26f622d870284f3)) (q (w 0x9e62e782790f59 0x9e44d7c41b135d 0x78c085805704f3 0x8fc471823d0222) (w 0x18f41288253036e 0x1a8c40186a90bfa 0xf8446386ad0caa 0x8fc48f410b9366))) (q (q (w 0x42c3bd82150ada 0xf8442b88c68217 0x42e08586e70dde 0x1eb42d683730ba9) (w 0x79c02b86a90cba 0x94412981b7022a 0x19544d786a90bfa 0x8fc35188030d5a)) (q (w 0x9e248fc3e1118e 0x15c401810f022e 0x6dc471823d03c6 0x26e20f1c25104a6) (w 0x16c43f81e7021e 0x173c3d6860d043a 0x78c2b481b7135e 0x17f44018655123e))))) (q (q (q (q (w 0x1aa435186ad0c7a 0x94c11f83e1118e 0x42c3af8251049e 0x15c1bb410b87be) (w 0x3cc4dc41e386be 0x27c02e81e706ee 0x78c2e487ad0bca 0x1aa42fe863d0752)) (q (w 0x1844114818f0456 0x10742cc823f036e 0x1a8c401859b0836 0x79a02ec3e1118e) (w 0x1743af405780ae 0x1763b583df0216 0xe42ea84bd0459 0x177c0b3805f0076))) (q (q (w 0x161201dc5c90f5a 0xe5c364409f847e 0xf7c4d9868c8217 0x177c000805e82cf) (w 0x1eb201dc5c90076 0x15e20c7c5c51062 0x1d2c109810b8216 0x1741ef868d02ce)) (q (w 0x25b402f405d8dc6 0x78e085876682cf 0x8761f585b10c8d 0x166a116c96f0d99) (w 0x105c13cc8c71096 0xf4c3ae43eb87a6 0x180c35788c7097b 0x1d7c02e83df0d12)))) (q (q (q (w 0xf8448545df8dc6 0x180e4aa84428bcb 0x179446386ad0caa 0x84c1ef805d03c6) (w 0x1b2a0f1c5df042a 0x26c4ac460d92de 0xebc1d885970642 0x1a8c2ea85d71006)) (q (w 0xf5c1ad88c70d52 0x1b344b789550e9e 0x9440f1876d0ef6 0x1740db83df04a6) (w 0x78e2ef8213042a 0x9e2323c84b118d 0x1dbc30689550bca 0xf5c323427987d6))) (q (q (w 0x25bc4aa874f0b36 0x9e43b6877b0d9a 0xf7c10a821303c6 0x78e37185df00ba) (w 0x1ab432a86030efd 0x1740f18773118e 0x25642ea405d87be 0xebc04d82270642)) (q (w 0x1aa435185d70762 0x89e120858483c7 0x1eb202ec05d0df9 0x22a213cc25304a2) (w 0x17ec45443df809e 0x192421143eb8d2a 0xfac4bd44238b92 0x1726060838887d7)))))))) (q (q (q (q (q (q (q (w 0x177e060804100e1 0x32301c0dd0795 0xb7c1d9460d85e6 0x192604b83b08c8f) (w 0x744344c46f0acd 0x1dce3dc87668d5f 0x159a324c3d50c91 0x1b8a0e9c36d03a6)) (q (w 0x180c1e24831842a 0x98c16082908c07 0x19362eb864c90ff 0x22a646388bf0881) (w 0x145414e86691081 0x238e1f0874a8cd3 0x16b2485c6a50d69 0x166a02bc11500ae))) (q (q (w 0xfdc1c2490b9216 0x11643c4491f86ca 0xf1c2ef838892b3 0x171408988f092db) (w 0xc0c148497b8c3a 0x4b44a949b384ca 0x110445f85829373 0x270630f85c6937f)) (q (w 0xf944e1c2430b0d 0x271e141899c938b 0x8f40f287c11101 0x18da088c1b70222) (w 0x1184321423d803a 0x272627d85988f83 0x1d2c200c4010b1d 0x117422f81109397)))) (q (q (q (w 0x271c0f283730c86 0x20b402e89cb022a 0x15b434a85fb036e 0x4463b38769042a) (w 0x16621b9c2811105 0x17324e3c2510a12 0x10144ae49cb8fa2 0x44437149cd8b1e)) (q (w 0x180630083788223 0x273e134832d0555 0x25da4d8c05b1361 0x7943b185ff0fa2) (w 0x454109805b139a 0xe741c786c90e96 0x1743b481b70af2 0x17a088c6e30222))) (q (q (w 0xeba02fc09b012e 0x25f204bc6a30bae 0x53a04dc3db07ba 0x6c142854d056e) (w 0x17b402a81330076 0x1eb42e9861d0b5a 0x17f40db81e70be6 0x11dc22e845f133a)) (q (w 0x191a00dc65d022a 0x18bc0f1805f0602 0x1a0c3d6801b0bb6 0x1a8c2eb86110d56) (w 0x26742fe81b703ce 0x45423b845d0ab2 0x94c11f86a90cba 0x1a341098251049e))))) (q (q (q (q (w 0x165c2838501114a 0x11da00dc6a31006 0x94c3d6811500ae 0x1aa42fe865d04a2) (w 0x165c28381b7047e 0x27c00d86a31006 0x6e11f890b0eca 0x13ba01dc3d70e95)) (q (w 0x1d9400d8595047e 0x15e11f86a480ab 0x117406680390f5d 0x79c114822b01ee) (w 0x19742fe861108ee 0x4542c286a90d46 0x15c35a89c7064a 0x1d9402a823f036e))) (q (q (w 0x1b8c00dc1110036 0x17e228858e80ab 0x1d2a07bc41f0b2d 0x15e2088c579071e) (w 0xe3c2bc405f80be 0x17e02f8768829f 0x1f0a0f1c5631275 0x4ec0ae41e788c2)) (q (w 0xc8c06887ac8453 0x11a4235800c88a3 0x20d4331854889df 0x15222edc5010322) (w 0x171422845f38a02 0x9fc05e85db08a3 0x160c2c285990302 0x205c40187ed08ea)))) (q (q (q (w 0x1a0433f867d0cba 0x17fe2f9850108b2 0x197434182b508e9 0x17fc2cb86b70d72) (w 0x152215ac50108b2 0x17fe28086b90d06 0x1876191825b053d 0x160c17f843f0681)) (q (w 0x187423a87d10d56 0x173c2d986330c4a 0x176c06884590a8e 0x165c19182b50b32) (w 0x114215ac5010bfe 0x114618080bd0302 0x1fb423a85830b0a 0x1a0433f865d102e))) (q (q (w 0x176c2cb8459056a 0xad628085ff0b32 0x604440831b0b9d 0x1fb42c28547017a) (w 0xc0441688170d02 0x20bc2df86651162 0x3442ed82b508fe 0x14042ff85990b2e)) (q (w 0x6e432142b588b2 0x9142c245b388be 0x16fe2338994848b 0x18d22edc9cb08e9) (w 0x25da2ffc34112f6 0x19fa30ec45b1396 0x1ffc2b64625905a 0x199424046478a8e)))))) (q (q (q (q (q (w 0x19f632186068cc7 0x13ca352c35b1305 0x7ba279c021003e 0x45c44f47af80da) (w 0x1f0e19783ca822f 0x1eea485c6870d45 0x168249dc28304f6 0x1564300497b8a5a)) (q (w 0x45414087ef03ca 0x117422f85a68c03 0x181c41684749307 0x265622c812d12a6) (w 0x196a4e5c1150cb5 0x274610a811508b6 0x16624e9c17709ad 0x16124eac2551222))) (q (q (w 0x106c2cb49d790ae 0x94c48649d98a0e 0x276e0cd81b0921b 0x168a4eec6870d25) (w 0x185412449df885a 0xf8443942498b62 0x185622d87a68b63 0x160a12ec25d05b9)) (q (w 0x38c04142dd87ce 0xe224f0c0930107 0xc042c149e386ca 0x166a4f3c99d13cb) (w 0x33e12b81fb019e 0xd020fdc3210765 0x14442e742578636 0x27ae0a2849893d3)))) (q (q (q (w 0x108a4f6c4fb0fcd 0x16ba4f7c59b064a 0x128c2bd49f184f6 0x27d60bb823893e7) (w 0xdda4fbc32308fd 0x1eea4fcc35b07ae 0xc641a2427584ea 0x27ee0dd8642868b)) (q (w 0x27f6299842f0b49 0xf144ffc33709a9 0x8a625182289403 0x280e178852109a9) (w 0x80a502c34d0aad 0xadc2a6407580ea 0x9dc22e84788407 0x281e285859884ef))) (q (q (w 0x454300855b0fdd 0x28261eb884e8c03 0x166a505c1a10b41 0xf742c34a0d8842) (w 0xa044058600941f 0x284606d807e8c03 0x274e233853113a5 0x792300c05b0c01)) (q (w 0x1eea509c10f0372 0x285e0898a15821a 0x28563f6861b1429 0x28661aa849d0599) (w 0x5ea50dc12103d9 0x27742b54a1d830a 0xa4250fc45b13bb 0x30c11a4a218622))))) (q (q (q (q (w 0x1d844dc87269447 0x28962b281fe9373 0x1f0e1b287c310cd 0x1ed40fc84f710a1) (w 0x1f6c4414851849e 0x127c27a4a278ada 0x124424c81451453 0x7240f1830704d2)) (q (w 0x119c0e5800d038e 0x14e42d04a2b839a 0x28be09c8492945b 0x28c61aa838d08a9) (w 0xebc06580b70139 0x13a42c6409d8766 0x1eba05bc58f080a 0xd844c544058392))) (q (q (w 0x13a60bc84da86c3 0xa3c4c5c00900e5 0x2614396428f8192 0x159a519c70d0e6a) (w 0x23fc0a24a358392 0x28861338a20946f 0x21e251cc2670521 0x189423a4a3b87c2)) (q (w 0x28f619f82810a8e 0x236647383e111b1 0xa5251fc0af0795 0xf5c2c14a4184ce) (w 0x291643a89309487 0x7a2523c5630401 0x17ec40b82471232 0x15ac3ed84789233)))) (q (q (q (w 0x292e02d889a9493 0x1f52526c2f30789 0x9542cc47d586da 0xdac2b342558a12) (w 0x8044b58204949f 0xf9c13e837492d7 0x29461f4858684fb 0x1712529c0070161)) (q (w 0x159a52ac3dd07b6 0x4240f64a57845e 0x296e22d847714b3 0x1c252ec1c703fd) (w 0x64445d40718012 0x11da52fc5170b32 0xaaa078c45f01e2 0x147c2d04a6184d2))) (q (q (w 0x29960bc84d694c7 0x482533c04f03e9 0x116451d4a6981f6 0x406080814494d7) (w 0x2102536c06d03e1 0x240584a6f8836 0x105c1e9844094e3 0x29ce02781ee8883)) (q (w 0x284253ac24f12a5 0x21840194a11808a 0x287607d8a1c90c3 0x13a24dbc19d136d) (w 0x11ac4a144e988de 0x226623088989287 0x1a4249ec3371279 0x8544e5469184ce))))))) (q (q (q (q (q (q (w 0x29de2c9805c9397 0x6a02ac1d900a9 0x116443c401b8b26 0x102c010840e90f3) (w 0x14ec018853c8817 0x14ee0608024881f 0x15229ec4b91261 0x52c00d40558b26)) (q (w 0x21460de88508037 0xca53cc5e50b05 0x14d42d04a7b8342 0x8e407f814694fb) (w 0x30c187841294ff 0x2a0643583cd078a 0x17943a783d70ed9 0x2a0e22c88768bcb))) (q (q (w 0x2c2542c45908e9 0x7c2094a87808a 0x2a2e08a86dc9513 0x209a546c90b0b05) (w 0xc844364a8f8732 0x166c2cb83af032a 0x1f8a548c8030bae 0x1ad42ce4a9385aa)) (q (w 0xa044174a958c86 0x2a5e09a815c905f 0x1c1209bc13703fd 0x156446e4705856a) (w 0x4b409781189533 0x287e0de8a1e825f 0x1692543c0db150d 0x2403f45398a72)))) (q (q (q (w 0x16960ea800c80ff 0x5f254dc4a30925 0x5ea54ec00b05de 0x2a7e26d84d5033e) (w 0x92550c3f50795 0x5121ffc3ff0806 0x16f40a644038342 0x116408a84790cc2)) (q (w 0xaea330c207025a 0x2a1a19ec29d067a 0x1ac3594aa38186 0x2a960c681f480d7) (w 0x2a9e18883130711 0x2aa621784310065 0x2aae1fc83f50049 0x127429382a7092d))) (q (q (w 0x2abe0538024955b 0x2ac6118823302e2 0x2ace3bd83d10edd 0x21b255ac16d0461) (w 0x1302436c599064a 0x3740194ab782be 0x5d60ba80329573 0xca55dc8f50ebd)) (q (w 0xad43b049df93be 0x1eb452a8582957b 0x89c2cd83250842 0x200c4e38695102e) (w 0x26c2c14a558d26 0x141c07b409b844e 0x205c4018a550136 0x125204dc6950d26))))) (q (q (q (q (w 0x7b207bc49312ea 0x16dc44749758236 0xe4c2bd45b78a16 0xe7c2594a55895a) (w 0x3255fc5770af2 0xbac0124ac186da 0x219c561c3c5014e 0x2b0c1e34ac586ca)) (q (w 0x144e28989e89587 0x5f24f4c1ab1209 0x65c0ea81b109be 0x940618a230466) (w 0x32061c3130316 0x2b1e0e684df8396 0xe12564c12103e9 0x21821c8c39107fe))) (q (q (w 0x542430c4930286 0x21a0a8c219001e 0x86400785731052 0x1cc00f8120810f) (w 0xd1415e482983da 0x32403942b98572 0xce41848270857b 0x71c47742e185c2)) (q (w 0x2b2e1798a9e868b 0xca566c5e90b8d 0x812567c5310a5e 0xa943d14ad180f6) (w 0x47c0fa47a3894a 0x2b560e2868695a7 0x1d7254bc11b152d 0x2b661ba8ad786b6)))) (q (q (q (w 0xd943e182f70795 0x4ac287848095b7 0x1304337866495bb 0x92c12687ac95bf) (w 0x29361b58a4c8497 0x24fa570c45b0bb5 0x28c2571c02505d6 0xbfc10e4ae587da)) (q (w 0x2ba60e485de95cf 0x2bae34a856b0ecd 0x20b4576c8830ec5 0x2bbe2748aeb95d6) (w 0xce2578c46b0acd 0x213a207c4e9081e 0x1984384484f87c2 0x19863c386f10e3e))) (q (q (w 0x1e24499862511cd 0x239e3bf87490f22 0x1dfa579c56b0f09 0x1e6c3ce875b109e) (w 0x15ac3ed8932909f 0x20fc29e47db8f36 0x20fe3c68785140e 0x14f438181150dd5)) (q (w 0x2bd632e869f08f2 0x1d4257bc6b70b35 0x120257cc7530b6e 0x220c3c7448188c2) (w 0x2bf6163838495f7 0x2c257fc05d0e65 0xad43974b018182 0x2c0e02e87350e56)))))) (q (q (q (q (q (w 0x20fc3cd4b0595fe 0x6e00d8706907f 0x1cc2383c5010ec1 0x79a583c05d12ae) (w 0x24cc09686590fe2 0x1e243c887970e42 0x5cc08341e78de6 0x2c260748024820f)) (q (w 0x2c2e16082630525 0x2c361628309052d 0x1dfa587c2b50f25 0x1d243ce878914d6) (w 0x2af43b24b118eb6 0x1045804abd8ed2 0x1dfc22d8a3a9627 0x1d6c3c887490f3a))) (q (q (w 0x2c5e057800c962b 0x128c4f54b198796 0x2b065608b1893d7 0x1cc436e89d10ded) (w 0xaaa4e8c05d0e5a 0x2c6e1608b1984c6 0x1e5a545ca8b0ded 0xc421c48e791ce)) (q (w 0x2c7e132800c963b 0x2c8639380550df9 0x26e638989b90dc5 0x1cc43cd801b0ddd) (w 0x1cac51986dc8037 0x28ce1b68a3e8ddf 0x28fe3ea8b1f0789 0x1e6c3cc8b0f0f09)))) (q (q (q (w 0x26cc5898afc961f 0x2c8e1b283c5078e 0x32592c1ad0049 0x2ca65268b278faa) (w 0x1da22edc1bd0bb5 0x21dc3cc4a45948a 0x7d408e800c9657 0x136026800c965b)) (q (w 0x1da2597c05d0e4d 0x116459546978d2e 0x10bc01947858f0a 0x1d8446c87649657) (w 0x236639c875f0ec6 0x1cd2598c3f30049 0x7340064b3380ba 0x150a59ac567086e))) (q (q (w 0x2cde1db84d5066e 0x1a1259cc1c903e5 0x8da342c42f0a66 0x12ac1484b3b962e) (w 0x2cfe0b884da967b 0x19fc2a485830f29 0x11d43e8882d0d56 0x2d0e1398aea9683)) (q (w 0xce25a2c4a70521 0x142c3c54b47884a 0x152c3b247838f06 0x152e2cc86b90d06) (w 0x1e0c28084fb0f01 0xbda2a5c54b0f07 0x2d261e28b23005e 0x218a5a5c3ed10c5))))) (q (q (q (q (w 0x4543844b4d87ee 0x2aa62958aa8969f 0x93c41f4b518b46 0xf1238ec7310e3a) (w 0x20fe4d98291061e 0x1cb25a9c8830e31 0x93c4dc4b559106 0x1f6430286ef16a6)) (q (w 0x1a5434d8693105a 0x1152377c94b0ad6 0x1fe222ac2c7058a 0x24cc36b87d10422) (w 0x7ba3cdc79b0e42 0x26d44e88b490702 0x21d449947f99502 0x1bbc38e48758f3a))) (q (q (w 0x278634789e08ddf 0xe0443a89d10dde 0x2a043fc8b49079e 0x20fc16482c704e6) (w 0x1bbc5a584548ddf 0x2d4441f849d0956 0x2d4c1278b548ddf 0x1ccc127871e8ff3)) (q (w 0x1a5441689308e67 0x166a5aac7670ad6 0x1a4c41688030ff2 0x1c742b587f98d2a) (w 0x1fe44a5856c96af 0x1f6a38ec79b0e3a 0x1a3c4e8479b96ae 0x2d5c24f8b5496af)))) (q (q (q (w 0xa4c0108aa1126a 0x2d5613989b30522 0x10e401881470409 0x24d454380dd000e) (w 0xa5443583cb0042 0x24d456d4b5790c6 0x3e40f8838100de 0x1a3c0068927040a)) (q (w 0x2742493c9b513a2 0x2d5c49389b50f5e 0x2a1c0208092924f 0x21ac01083cb126a) (w 0x105438e8863052a 0x1a3c26f4b5784e6 0x1f6c3fc8b070f5e 0x12ac493871d16ae))) (q (q (w 0x2d5416382c9093a 0x1bbc20a8b5104e6 0x137e0d480328593 0xb2438ec429084a) (w 0x2d2443542c98dde 0x219414946ef878a 0x37458947f98592 0x247e56d891f124f)) (q (w 0x127445580490acd 0x21ac1e58021126a 0x1fe4163891f052a 0x1261648b4d0dde) (w 0xf24164c0d50161 0x2be402785a88ddf 0x27440ff812710d2 0x16a620a869f001a))))))))) (q (q (q (q (q (q (q (q (w 0x7fc006813d0065 0x1f6c2d48429084a 0x8437784150f36 0xa4c435849d0956) (w 0xd941b68863052a 0x2d4402483590aca 0x5bc006404984e6 0xf1c29d8041027b)) (q (w 0x1e6e53180488b53 0x26cc25a851d115d 0xf1449383ca8fb7 0x94033800c8ff3) (w 0x4f609e802490d3 0x5ea051c0a30156 0x135426c846f0352 0x2ae14a886b0046))) (q (q (w 0x22ae237817509ad 0x10e4457c1ad1611 0x2c8c1c287f905e2 0xb1c3cd80ab051a) (w 0x12429180490fb6 0x136458e817a8157 0x2ae0d780aa8fb7 0x1bdc39582150ff9)) (q (w 0x17439886dd1516 0x1bc034813c8e63 0x219c1c284290e62 0x21ac3cd82730146) (w 0x127416382eb167a 0x12405586031366 0x6b455540ab8aa2 0x2ae0558863027b)))) (q (q (q (w 0x1152398c1ed0e61 0x3ec0ba87310852 0x136c54f851f0a42 0x8c24e84ab09aa) (w 0x218c14a829310d6 0x2ac2b0856506ca 0x1bfa024c04904e6 0x47c0f640ab813e)) (q (w 0x180c0ba8a9e88ab 0xa54435802309b6 0x147e233892310c6 0x1bdc23d82151001) (w 0x17400d86dd1516 0x6c2338b348037 0x9cc258897b0962 0x2ae200dcb430092))) (q (q (w 0x20fc26a8aa10a62 0x119c28f89b30522 0x150a28fc4a51246 0xe1459185a9005a) (w 0x1da22d4c3c505e2 0xf3c587873190e6 0x2a0414682c70b52 0x6c28f85a3095e)) (q (w 0x1e123cdc0491686 0x1e643bd875707c2 0x1c54f845710f6 0x8401183cb126a) (w 0x9cc431829510d6 0x14d4455800c8f0b 0xca033c0670066 0xe1403380250346))))) (q (q (q (q (w 0x1e6c2188785051a 0xb1c16082c50d0a 0x2d0c00d851f095e 0x14d44a840678092) (w 0x19c55583b70066 0xb1434287850862 0x147c257879b0582 0x19e0248b430036)) (q (w 0x5ea0d1c5350065 0x1f6a160c4d90062 0x180c49a8007125a 0x21ac01080230796) (w 0x11d2162c863052a 0x200c2cb868592b2 0x1e1634a8693105a 0x1f6e395892f0e2d))) (q (q (w 0x140438d892f0e5d 0x20b440186850fb6 0x1a1634a86930f0a 0x2c3c3b488cf0709) (w 0x1e141c087f88f0b 0x19c162843905e2 0x147c25782c70f36 0x6e0248b430036)) (q (w 0x6a033c6850ad5 0x2c8a00dc79b01b2 0xf141e3886b01aa 0x21aa162cb4b084e) (w 0x6c5a583c51646 0x135c0ce84988a3f 0x2c6c01984670a62 0x2d0c00d851f084a)))) (q (q (q (w 0x13540cf84da8d0b 0x135c0b588688f0b 0x66c3c282eb1156 0x1e144358033070a) (w 0x19a0b5c0331696 0x158c20a8273026e 0x2c3c01982c702d6 0x109434284af0962)) (q (w 0x2d0c00d82c50a3e 0x3541e340678092 0x6c5a580670852 0x5d419b83c88037) (w 0x60411e40678162 0x161421f8257017a 0x1ccc439854708f6 0x200c2cb85990eca))) (q (q (w 0x1a4c41688170d06 0x1d9c2b586950d36 0xd642968a25109e 0x4de27b82b306ca) (w 0x150c21880d50791 0x1bba09bc02f026e 0x3fc03381370852 0x135426d8785153e)) (q (w 0x21ac010802305f2 0xdb443182950526 0x2d0c00d856106ca 0x162a00dc04904e6) (w 0xfc0064049969a 0x6e024801a80cf 0x4de01989430019 0x1d7a08ccacd0231)))))) (q (q (q (q (q (w 0x1c9c463816b91c6 0x95e17889fe847b 0x2342162c2f11401 0x229439744af817e) (w 0x116022800c8963 0x12c649b84b10e59 0x234228fc07b0065 0x1a162b283cb0c06)) (q (w 0x1bbe3ca83e10ef1 0x16823cdc16b0ed1 0x8c25384ad13b6 0x1ff600d82950526) (w 0x24d40198a7d0095 0x845508431085e 0xd944d98291107e 0x20fe16385789003))) (q (q (w 0x1ff600d87fd1002 0x1a142b384850b41 0xa4c010830f06ca 0x1ff425089b30522) (w 0xe742bc44858036 0xbdc0178b128d0b 0xbde1b287f915b6 0x1ff600d883f0525)) (q (w 0x7fa400c01b029e 0x24b40b741438286 0x200424285a9001a 0xe14037802500d2) (w 0x1ff414682c706ca 0x1ff41b2838505ee 0x2cb4555416f858e 0x1ff4347816f0702)))) (q (q (q (w 0x121400d84ad160a 0x1fe41c2416f9002 0x5ec26c42f786ca 0x1c160804a8b53) (w 0x180c49689350872 0xb061b283c50796 0xb0241fcabd11cd 0xa440108023061e)) (q (w 0x1ff4242816f1366 0xc4495416f9002 0xc429085a88583 0x24d421c80070096) (w 0xc3c1e283cb0c06 0x2d144d980210046 0xd94242816f094e 0x12e400801b0ffa))) (q (q (w 0xe5c0d8802d01d9 0x84011830f05ee 0x126c25189b30522 0x1ff4400804b0942) (w 0x150a00dc0490036 0x32024c4d50f0a 0x41c019404b89d2 0x5be52f85d0820f)) (q (w 0x32242c9d30065 0xf843a944e995de 0x8c407d81ec8a43 0x21ac519800d0392) (w 0x322a1c8630036 0x3f42ec45a98f42 0x6c2a18365146a 0xd941c28069001a))))) (q (q (q (q (w 0x3f400647a18a86 0x26cc0f885671466 0x7243d082c706fe 0x3f62a183650036) (w 0xe0455588fb1671 0x6c0e4854301fa 0x150e0bc823881fb 0x13a2377c6ef0ea9)) (q (w 0x21ac1b6801b04e6 0x2d3c37844e986ca 0x1ff625082928f43 0x168421789450a7d) (w 0x103c08348018b46 0x158411988ff077e 0x2004006440f8aca 0x4941b685650ac2))) (q (q (w 0xa5401187fd01fa 0xd9414984ad094e 0x2b4207480189d2 0x159400d800d0466) (w 0x2c2c4358b0d06da 0xa4c2568125094e 0x200414a802301fa 0x12c1b284e90ffa)) (q (w 0x6c1b2836d10d6 0x11ac4cf81068097 0xcdc24c40fd83aa 0x7542b341078666) (w 0x75c2b3412588d6 0x2b411c440f801a 0x2aba400c03309d3 0xc0e1e283c70606)))) (q (q (q (w 0x150a427c7830b2d 0x1f14119454383aa 0x23e2431c3c10f8b 0xf04469486983aa) (w 0x295c26d487b8ac6 0x21a44318ac09157 0x1f1c11948638036 0x21a44318b26919f)) (q (w 0x4142b348638036 0x266456081d50462 0x23460ea8ab4820b 0x6c0828a3f0606) (w 0xca025c8630096 0xdac30182c50f0a 0xb160cc8498820b 0x99413381051685))) (q (q (w 0x45437043038096 0x67c24c48638df6 0x13ec51e48d3833a 0x11342bc48e388b6) (w 0x14ac01948f98606 0xa2c592491f885e 0xdac13283cb014e 0x222c3ba49238096)) (q (w 0x165c3a587630a16 0x24ae57a86a90d6e 0x198449bc1cf03fd 0x10e401881471256) (w 0x9cc2ec8b11082a 0x2c14b80230242 0xdac301891f0952 0x99413381051246))))))) (q (q (q (q (q (q (w 0xc0c24d84a70096 0x24d22c5c58b11f2 0x162c330c3cb017e 0x12c004836b04ca) (w 0x247e0d280248b17 0x248e441899d0dd5 0xb16259819b0589 0x248e49188830e05)) (q (w 0x27ac41f492b8cba 0x24c632e8930926b 0x9cc4a1c84f0d6e 0x2c13989eb03ce) (w 0x1aa20f3c26704c6 0x235c0f3492b9256 0x128c41f494584ce 0xcc19b8945095a))) (q (q (w 0x251620a836b04e6 0x1df2290c5210eed 0x1e3c3a3875911c6 0xc0c58e894492a3) (w 0x180c2c58267020a 0x23e4025826506d6 0x23164b788c4928b 0x247e2598287123d)) (q (w 0x12b43a588d90ed1 0xcc51688c5123e 0x4141818945085e 0x29c301858b04ce) (w 0x12c132836b0796 0x235c49a410591f2 0x98c00582730512 0x10a4019430384ce)))) (q (q (q (w 0xcdc2a0458b884a 0x23e65908b32918b 0x9941b580090cc1 0x8c0e38a1a8cc3) (w 0x2c0a48fc29711f2 0x247c250814714ba 0x79e3b4800b03ce 0x12a48fc9510f29)) (q (w 0x16441e281050cc2 0x12e025836b04ca 0x4160ea816d0471 0xee455586618f8a) (w 0x12c00d830f052a 0x1dac3b98596926b 0x13dc0198431082a 0xedc3d282570f0a))) (q (q (w 0x95e49a82670096 0x12c1e787310ecd 0x95e12b8b428e63 0xc3c253813d052d) (w 0x6a3b9c04b04ae 0x250c43a49358cc2 0x162c14b87850942 0x9cc5a583ed04ce)) (q (w 0xedc20a830f079e 0x21d63b982570096 0x1e9426c81710035 0x24d21dbc04b076e) (w 0x230a49ac04b0772 0xedc3b488e70f06 0x10541e78273125a 0x2aac49a82890ee6))))) (q (q (q (q (w 0x1efa1dbc8750096 0x12c55589350306 0xc0c46f88f891cf 0x128c47388c513d6) (w 0x24d40058267076e 0x95c1da83811556 0x12c187887f0ee6 0x79a181c8750582)) (q (w 0x24b459b817d1446 0x2c25684a1003e 0xa5452082970826 0xc3c43a82c10606) (w 0x1dcc12b804b082a 0x15e412b41e78b1a 0x104a12bc04b06fa 0x12c1878257018e))) (q (q (w 0x79e2c681e7122a 0x198212bc4a1052d 0x4f40254303877a 0x8cc0eb8b1e876b) (w 0x2cfa082c3cd020a 0x2c5c11943038606 0x2aac181856308de 0x2ce40e488fa8607)) (q (w 0xc0c0b887be876f 0x234400643039556 0x20fc0828289015e 0x2aac1b282730606) (w 0x12c1f683b507ee 0x124522410583ce 0x99c1e680b1005e 0x41400d800904ca)))) (q (q (q (w 0xfe41b283cf04e6 0x79c02583b507ee 0x2d1a024c1e70b46 0xeec11940b1869a) (w 0x4b424041058aca 0x1b8c3b087630e26 0x9cc59f8a4484cf 0x944358a41079e)) (q (w 0xdac0f38a8107e6 0x12c1878049052a 0x21ac1e680090592 0xdac0f38a8107e6) (w 0x12c1878049052a 0x2cfc57540498b1a 0xc3c139886b1482 0x12c39883f707f6))) (q (q (w 0xb2600482c8852b 0xdac0f38265079a 0x1cc414a801b07fa 0x2b41e6401b8096) (w 0x2d0214ac36b0066 0x24ac2c1878f08b6 0xb141db89eb09ee 0xf3c13988ab11ae)) (q (w 0xe0443f84a30936 0xa4400583f71556 0x28e44d981e7079a 0xc3c12b83650942) (w 0xb16024801b0096 0xf3416282c90521 0xfe41b289b303ce 0x1284025830f04ae)))))) (q (q (q (q (q (w 0x2a2200dc0490036 0xbb401940498046 0xe2403683a68097 0x142c3b141e78706) (w 0xa461f6838284af 0x8ca162c3ef1661 0xb541e242c9815e 0xb9c0124303879e)) (q (w 0xdac1e383c5014e 0xed65558388874f 0x17da1dbc84d0b31 0xf8439e43bd83ae) (w 0x2aac43343f78e6e 0x17de0c3823087fb 0x15941b587e1046d 0x1692330ca330796))) (q (q (w 0x16961798237077a 0xed2266c661099a 0x1e7a1dac36500de 0x1e4006466186ca) (w 0x19861ca86608e63 0x1b423b9c06913c5 0x2a4c1e2479f8432 0x19bc40b8583079e)) (q (w 0x8ec12f84c68fc3 0xa7a11dc1c5044a 0x190a12fc32304c2 0x188c12c825f0476) (w 0x4ac01585d30c32 0x344191866f025a 0x296a11dca070a16 0x8ec44c425f905a)))) (q (q (q (w 0x1a4c3ec8803111e 0x1a7c159856b0d36 0x281a11dc8cb10aa 0x161444c8a5f08a2) (w 0x200c44f853d0b06 0x1a4c41688170fb2 0x1f82130c6950d36 0x15aa228c25f0aca)) (q (w 0x199c27586f104c2 0x1d8425a850b0476 0x4a414f84828477 0x8ec3b141298006) (w 0x9860c28a688477 0xa461b2838d0521 0x7431b83430889 0x131e1238a508907))) (q (q (w 0x4a44c789fb0b5d 0x22042e3827b0c42 0x45426384790b8a 0x186c34d87d9102e) (w 0x116434a882d110a 0x20b44f28a848253 0xfbc18a4621902e 0x32311c4e105d6)) (q (w 0x188c45746378f7e 0x22ea41fc3550ccf 0x20fa095c12b0a2e 0x8ec34a882d1192) (w 0x20fe2b584b508b2 0x173c3198343088d 0x106c20e83e10687 0x1a7432a82b30ebe))))) (q (q (q (q (w 0x1f6409586950c42 0x15143a587690d36 0x111e2b5883f096a 0x1a5441688c90ccd) (w 0x18ce2b5835508b2 0x199e34a88171115 0x1bc431985b10dcd 0x8ec25a84470dc2)) (q (w 0x138400d8622888f 0x16640c8814c8c47 0x111c3b041918326 0x724558419389d6) (w 0xd5431188ae888f 0x20fe11d84b50c67 0x25f4435c3e91385 0x222c37f84470e52))) (q (q (w 0x205c310861b0252 0x200c2cd8695105a 0x21fe3b488758d26 0x15b440785150476) (w 0x12d41598193107e 0x3402081f29133 0x205c094888b0dfe 0x15b434a880f0a2a)) (q (w 0x1040f78afe8253 0x484094800d0592 0x158c237846d079a 0x8c1758ae30ac2) (w 0x13dc11d88990042 0xacc0c9883f101e 0xacc43f4129896a 0x2266121897c90ff)))) (q (q (q (w 0x161c44582330e52 0x1a5441688170c36 0x161e34988030b36 0xee42c384430ef9) (w 0x2b8c18a8563079e 0xbe427082eb06a2 0x4a443f80210046 0x145441686551192)) (q (w 0x203c34a869d09ee 0x64c11d84b50ada 0x21d2094c83f08b2 0x1a4c40188410566) (w 0x20fc11d84b50ed2 0x7b437f43b98326 0x1e43fd45879116 0x1c7c38486d5001a))) (q (q (w 0x11bc23681210b0e 0x840118ae30ac6 0x200c2cb84f70772 0x8ec34a8693102e) (w 0x854107883f0326 0x1e62b581290432 0x120a094c9c512f9 0x1954474861b1082)) (q (w 0x209441686211006 0xee634a86930d3a 0x1e43ac874f0ad6 0x64c25a82b30a8a) (w 0x11fa03cc6e3107e 0x13ac03c41938632 0x15ac333877480f3 0x13ac3c387510c66)))))))) (q (q (q (q (q (q (q (w 0x1e611d84b500f2 0x1dcc4f180a31601 0x2b12051c867149a 0x10542c3c13d035a) (w 0x1d7c20e83428c67 0x1da419282b30c42 0x195420a80a3079e 0x1f6409586950d3a)) (q (w 0xd0e2cc84f70d36 0xd0c02e88b90ded 0x108a1a1c695105a 0xac30c82590252) (w 0x186c310832301a2 0x165423f88b50ed2 0x1f6409586330686 0x1a5434d882d102e))) (q (q (w 0x105457285450752 0x116425a823b00f2 0x1b8c3dc856b0036 0x116446489e28057) (w 0x2aac1fe853b10ba 0x1e420a802b09c6 0xfd418a402b8476 0x13841758351051a)) (q (w 0x344015876081a3 0xae25a823b00f2 0x96600d82910969 0x1a3c0c2811d0c6d) (w 0x1c5405a8895004a 0x111c394892f12fa 0x20b4310861b0772 0x200c2cd88410d2a)))) (q (q (q (w 0x238444a40b58d26 0x111c05a8733023b 0x1a4c41688030b36 0x2d6159856b0d2a) (w 0x4f40d987d713c5 0x1ca408a82151562 0x183426a413d8dfe 0x2ac4434856303ae)) (q (w 0xee457f418581a2 0x165c27b813d030a 0x1a5434985fb1006 0x1742a280d10566) (w 0x6c12c80b50ad6 0x8ec03c80d10056 0x9205ac545096a 0x2104241817f076a))) (q (q (w 0x23a431088030caa 0x1a54349869d104a 0x61209ec2b30ad6 0x2ac20c2c59709ee) (w 0x20944ab828d839e 0x17436e81850d6e 0x2d437886e7027a 0x344015801b04b2)) (q (w 0x151425a823b00f2 0x25344a380a2816b 0x1f6c2c181c7079e 0x1a4c27b8803088e) (w 0x1b3c10c856d101e 0x6c42a8661102e 0x200c0c240a38f0e 0x1cac10a856d0d26))))) (q (q (q (q (w 0x1ba4051805d0e02 0x1e40688259016a 0xae01584b50476 0xd941da806f15f9) (w 0x29c26640a39556 0x1bdc4e586dc816b 0x1745558459016a 0x1caa068c4b50146)) (q (w 0x28c02e80d1016a 0x138c48e8aab01d2 0x12d411d80790056 0x2b12015c07910ca) (w 0xac3b340799556 0x28e0938a5c8057 0x3205ac1d70591 0x29c1e640d18a86))) (q (q (w 0x61605a800c827b 0x8ee005846d1595 0x160a12cc10914cd 0x72c0f64291879e) (w 0xc8e00682c98236 0x170431a80110571 0xd4c31140118b8a 0xae0d7802a8573)) (q (w 0xde2094c2270251 0x156413e434383ba 0x77442c4351911a 0xed6003807283bb) (w 0x20b42fd89910c85 0xc542a783388773 0x6dc343444785c6 0x13361dc86648907)))) (q (q (q (w 0x116408a8207130a 0xac3b5453b836a 0x263c56a85a68057 0x1d9415a87688a9f) (w 0x1d5415a87588b83 0x186606281ee8c1b 0x191a311c2b50ef1 0x6ac1fd4633887e)) (q (w 0x13c60d584f08c6f 0x17ca015c02b0ec9 0xac2b5869b0d06 0x256c4c0402b8ec2) (w 0xae01587668be7 0xa7a323c1710779 0xac3b5429f92ce 0x1a0c28285488057))) (q (q (w 0x1986031800c8a0b 0x1e3a333c8690019 0x2474501468f8a42 0x1cce10787128def) (w 0xc141e647738dc6 0x1ee606a8b128f1f 0x7d23ebc79b0b05 0x168c01547db8236)) (q (w 0x2176178868a907f 0x1bf2322c2f10c89 0xb429f423d847a 0xc0423a4867805e) (w 0x1d8427c876490eb 0xf1455183cc90ff 0x95e12b876a9157 0x20441c787b90709)))))) (q (q (q (q (q (w 0x22aa3dcc36507da 0x49c10281ff0aca 0x1f8c133888f05aa 0x24c432c86710fe2) (w 0x1d2c12b82810a7a 0x1dac3b087390ec6 0x20fc25484a70f72 0x1aa43eb42578b46)) (q (w 0x1d2c39c82811262 0x93c106899485ab 0x223c09381fe8a7b 0x142c0e384510cca) (w 0x19c433282668ce3 0x1c9c285805d08a2 0x20fc25485a304ae 0x114433242578ec6))) (q (q (w 0x168c12b876a8ce3 0x19a12bc7610ed2 0x237c2b3820108da 0x17423ebc437038e) (w 0x174223fc47f0a2a 0x1164095847f053a 0x1d2a14ec90d0dc6 0x129c39c875f14d6)) (q (w 0x3e4006447f907e 0x22541b6836b144a 0x20aa408c7d70ba3 0x7bc0f6804f0212) (w 0x9641bc482b8502 0x1a1c32c86390fde 0x966140882b0366 0x1c4c36482810a79)))) (q (q (q (w 0x3ac39c86e30e96 0x84c40348119022 0x1bf40db823f100f 0x3ac371874b0d92) (w 0x204439c84590952 0x1c9c41f84a70952 0xa7223fc25708fe 0x1f6435b861b138a)) (q (w 0x182c304882d102e 0x83413f89b90c0e 0x1c4c364824f0a7a 0x1f5c4b7875f0dc6) (w 0xd9442484a900ba 0x20fc12b847f0f72 0x20fc25387390e4e 0x1b41cb89e0853b))) (q (q (w 0x1dac14e876888ff 0x17043b082571092 0xa762d1876a84af 0x22c4133425784ae) (w 0xe642bc42678d52 0x176e14085da8a7b 0x181e3b282b50ed5 0x182e3ad82810e91)) (q (w 0xe0a3dcc84b1115 0x20461b283ed071e 0x71c016814703fd 0x2126034800c9057) (w 0x212e3c184f90f21 0x1daa455c3930af1 0xc4c27a48b58b82 0x231635185889177))))) (q (q (q (q (w 0x1b02464c01b0705 0x1d82465c2070426 0x10c039425784ae 0x2afc0c68aa503da) (w 0x16342fc858f07f6 0x20fc12b804389d6 0x17e631b858e87f7 0xfee597825707f6)) (q (w 0x116439c8a3d0ebd 0x15144cd884b0e96 0x1a7c3c18a3c8c6f 0x1cfc3c1c5451336) (w 0x1e263a887890eea 0x1d943c486370ec9 0x20fc1fd84ad0952 0x168c12b83f104ae))) (q (q (w 0x95e2bb8257132e 0x1ce02080c100e5 0x1dfa1fdca991475 0x12a63be87750c46) (w 0x1802311c8070dc5 0xe742bf46018426 0x1836306875a8aff 0x18de3c28a1d09b5)) (q (w 0x12ba3c4c2810e45 0xe0414744af81aa 0x97617d825c851f 0x2502403c0311539) (w 0x11ac450483f88de 0x22862308adc9097 0x1632035c01f00d5 0x95c3b340c38186)))) (q (q (q (w 0xd5e186835691a3 0x172470c4ad0aed 0x239e0ec8aa9035e 0x1c9a474c39f104d) (w 0x66c2d048e791ce 0x23e621784310066 0x151c0788319053d 0x1da43c188351076)) (q (w 0x22c440b8683047a 0x1ae41af835d0cba 0x165c2f986b70d6a 0x1d2c3af87650a02) (w 0x239c47c87270ed6 0x1d84468841503b2 0x1d8c53e8032847b 0x8f64af823c8633))) (q (q (w 0x2a3c39c81af0c45 0x3ac11f81b70d92 0x1da421386070e96 0x8f41f888d1047a) (w 0x8f64af87610e4e 0x22fc459435d8ece 0x1406554825686bf 0x17ce52e8a0b0065)) (q (w 0x23642c188e104cd 0x1da43cd84b909f2 0x17cc3a583190eca 0x10e2fc804284cf) (w 0x10bc218850104cd 0x1bda133c04304ae 0x95a18cc7d70ac2 0x1ee4497450181b2))))))) (q (q (q (q (q (q (w 0x1d7c3b485f38e26 0x1d2c02184150ed6 0x1da22fcc25704ce 0xe8c035831905aa) (w 0x15dc2bc88e5094e 0x95c28084390bf2 0xb5639382670086 0xb54021c0431169)) (q (w 0xd743b086fd04ce 0x5740cc814884cf 0x99e13387668293 0x95a16ac1bd12d1) (w 0x10c3b043198e3a 0x10e12b84270632 0x4f6178813d0ded 0x22ea18cc46d149d))) (q (q (w 0x6d4485435d8092 0x140617984dc884f 0x14d40bb866708da 0x181e17982948bf3) (w 0x150c0168431030a 0x2bc4fa4623815a 0x168a0ebc5f903ae 0x188c01944318862)) (q (w 0x1d420ebc1d713fa 0xe9c00645f98c1a 0x188e12f86b48c1b 0xdd40e081bf13e1) (w 0x30a37bc63d0baa 0x129c2bb471d93d2 0x1d844d185c08ea3 0x1d4439c47838ed6)))) (q (q (q (w 0x1da43b0874b14d6 0x1ee63af878309d6 0x10bc0eb819b0a7d 0x1ee45a885a30b42) (w 0xa5a0ebc56904ce 0xdcc3bb42678622 0x754344442f8e7a 0x30e061858e8a7f)) (q (w 0xb4056817d0469 0x1a2610488b682fb 0x81c08a81b50999 0x133637987211112) (w 0x86010801f09e9 0x1c0438587050e11 0xb401786068e03 0x2b405a80d08c0f))) (q (q (w 0xb1456140d18c0e 0x1b3c15a86d28e0b 0x1cf655e876a8e17 0x1bf23dcc1d707e2) (w 0x1832021c23d0086 0x8f63ea817302d2 0x2c2306c2c5074d 0x1f7c0058033055a)) (q (w 0x142c41747df922e 0x7fc5088a7e905f 0x20d60e786851042 0x162c09e80d10065) (w 0xae455885630aca 0x3a42238024827b 0x6c16283a7055a 0x1b7a15cc34d035a))))) (q (q (q (q (w 0x1cfc38787410a76 0x1d844178762869b 0xa643a584cd069a 0x3402580b10dfa) (w 0x13cc3ef823103aa 0x2d407280330572 0x20d409e869f0b16 0x75c05b81af0aee)) (q (w 0x15442bb40b18f72 0x1ee40d487b90162 0x1edc07580728163 0x75c05881c903de) (w 0x10e0eb85690086 0x1ee2058c4f7076d 0x10e0eb8043151e 0x2de01183ef1585))) (q (q (w 0x10e021891503ad 0x4f624983350929 0xa66198832d0921 0xae624a8a7b0921) (w 0x126409b80ff09d1 0x4fc07f8800826f 0x26ec3bf413f8926 0xede2a089ea869b)) (q (w 0x111e02187d509dd 0x4dc2a0823d0461 0x8f602187c7001a 0x125424881a10a81) (w 0x3460688484899b 0x12163ea8a4d0ccd 0xbc1b5804b0789 0x269c3a0404b8062)))) (q (q (q (w 0xe9e0d283a689d3 0xe9c29dc7c70acd 0xe9e1e380ad0066 0xe9c3ea88690f91) (w 0x1f54155823c8aa3 0x8f62a883a706d6 0x162e2a0819f0461 0x3411e84a1027e)) (q (w 0xe9c2b2836b0aa2 0x126211ec7d50086 0xcb442584a3146e 0xe9e01883310532) (w 0x1d2a2a8c8ff0279 0x199e49587390502 0xc5419583270931 0x23fc118816d004a))) (q (q (w 0x163c27687c70526 0xa4c25085508527 0x341d383c9014e 0x111c11e84850096) (w 0x30a025c0430faa 0xd74068423d903a 0xa4e0258043047a 0x24ac44f828110c5)) (q (w 0x1ce4354865d034e 0x2c543b1891f0b06 0x160a193c4cd054a 0x128458a891f0cce) (w 0xcc51a83270946 0xf3c006817d06d6 0x8f405a804b0092 0x2bc2193c2930086)))))) (q (q (q (q (q (w 0x15040cf82390776 0x4fe0ea8043027e 0x1284155858b026d 0xc9c00581d5027e) (w 0x12c02180b50526 0x67e2778042827f 0x2a04149c2a90f61 0x67c02187cb001a)) (q (w 0x8cc1dd8566864f 0x12c09f832703aa 0x10c11e80b5033e 0x29c3e588128097) (w 0x2d4068891d001a 0xae4134800c81a3 0x4fe1e283c7015a 0x4fc024817d09bd))) (q (q (w 0x126c068800d06d6 0x34627580b50086 0x14a401980ad0465 0x10c24d80d103aa) (w 0x5f6140873881a3 0x124415488ff0019 0x13bc0688527027a 0x12c05a80430936)) (q (w 0x2d63c7889c8097 0x346198832d1095 0x67e178852f0fd1 0x2d605780b50fa9) (w 0xbcc01985310d15 0x181c20742b9801a 0xc9c32382b8864f 0x12c1f880b70e0a)))) (q (q (q (w 0x2de43487cb0086 0xa5215cc61d0dbd 0x4fc13482c5034a 0x1f2c26680b5001a) (w 0x4fe05b804b0086 0xb141db81690469 0x341e683c704d2 0xcc0568823016a)) (q (w 0x2d4006860d034a 0x12c05b8043027e 0x227c274413f8f96 0x754578804282d3) (w 0x75407d8230864f 0x15d41cc82aa81f7 0x4da1d3c4cd065b 0x2c003802d0a82))) (q (q (w 0x3ec07e413783aa 0xe9c25082ab026e 0x10c05b813f0016 0x138c26b40b78096) (w 0x183419640fb82e2 0x126c28e85bf01f6 0x340d6860c826f 0x2dc09b87cb016a)) (q (w 0x8da05ac0430096 0xaac24a813781fe 0xcc05685750732 0x2d400581d50a52) (w 0x12c02180b70936 0x1f2c16283c4816b 0x67c178852f0c8a 0x4fe08a86de816f))))) (q (q (q (q (w 0xe6416888f30029 0x124419582970afe 0x2bc00682a904e2 0xa641e283cd07de) (w 0x61211bc7cb0086 0x8dc276801b0526 0x2d405b83f10f96 0xc9c11bc0430096)) (q (w 0xf0c1a48024864f 0x8c4119816d014e 0x1ff4276810503aa 0x8dc00583270aee) (w 0x12c05a80b707e2 0x12e02189710086 0x2d623584690309 0x124a025c0430096))) (q (q (w 0x169205bc19b0332 0x14c40bb84dd0782 0xcc0b98238820b 0xccc19b849082db) (w 0x5cc05b803282e7 0x8d205bc0430096 0x61646982710782 0x29c012844f0629)) (q (w 0x6c0c282690796 0x109401980b709da 0x61616280430096 0x3415588d30779) (w 0x109401981a5030a 0x10c05b84a10096 0x66e1498438830b 0xb0408388230289)))) (q (q (q (w 0x66c00680af0872 0x6c251804b030a 0x49402180b709da 0x4dc08340af8086) (w 0xdb41df800d02da 0x10c057856506d6 0x2be021823d0096 0x10c21281050065)) (q (w 0x4de0b98438816f 0x128c08388d70289 0x4dc0828033020a 0x10c02580af016e) (w 0x2dc0cf8032816f 0x2bc0258043020a 0x10940b687ca816f 0x10e2082c3bf0aca))) (q (q (w 0xdb4082800d033e 0x10c05780b706d6 0x13ec3b240af8096 0x4163b188c3016f) (w 0x25c402580d9015d 0x2d4021404b8086 0x28b4595404b8096 0x10c402580430b46)) (q (w 0x14c426e404b8096 0x2d641481ee815f 0x151a083c531145d 0x4de19f89770c4a) (w 0xca0b6c4b30aed 0x288426e4173834e 0x6164d984d91366 0x66e1c189b305ed)))))))))) (q (q (q (q (w 0x1be20cfc65d0fd9 0x74457841a59166 0x8de234856683ab 0x224a055c0ab0e51) (w 0xd944b642398d06 0xa4e2628762847b 0x7fa155c2a504e1 0x7ba160c1cf0342)) (q (w 0x67411842c5839a 0xc9e217874e85ef 0xcae13d8a17113d 0x168a196c8cd0f95) (w 0x82c37e434991f2 0x3fc0a2436d8e26 0x12445d823a81ff 0xe9e43987588477))) (q (q (w 0xcae443832b1105 0x1daa1dbc4e30d31 0x13ec3f143bb8692 0x18dc22b8478877b) (w 0xd8410e43bf8212 0x76c12386430b8e 0x116c2c1858510ea 0x227c0878117102e)) (q (w 0x1440f24117905a 0x20a028c2170376 0x20e0f781cd038e 0x1dc21e0cad30049) (w 0x1d9a1e1c5e507a2 0xfc63b485e510e6 0xa9c207c3470599 0x1df42f28872885f)))) (q (w 0xf0c1bb44318ef6 0x111e3a583c395ae 0x1d9c2b586951012 0xd24015444f8862) (w 0x20e04680828057 0x1642046c3130819 0x12ac1a383570616 0xb3e14382cf0596))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(8,54500619694764619603040166026785554456),(13,129758010237125),(14,224855228514332),(16,138554573168797),(21,136355080093915),(29,116556621914203),(30,104575551794423932041486355),(33,136904634491092),(34,106663500800151),(36,1135030266232471725),(37,136903896236219),(38,63475763668198435427893396),(40,11363739314099469885459),(42,1080956278068961333),(43,229256563482677),(46,1144037462735388731),(47,16711950460),(51,106663500767381),(53,99517077889177),(56,878300893853974677),(57,116558635663509),(58,100617259638807),(60,8670969634171584471212),(63,107212988154007),(64,122607761555607),(65,12147957911),(67,4464440851152175808532),(70,8744765618765524795548),(74,999920078253867035),(75,14056842373115293614154),(77,13909417057456738754619),(78,57491017589530227767376192838092308498),(79,208915598368821),(81,12282404903),(85,14020534404602452222048),(87,8671010170415783207082),(88,1076430138319274046),(90,64079746962663132638675090),(91,131949919068267),(97,16980074664),(103,115463853326510728799469599),(104,1040445327000658083),(105,15495688394367937232918),(120,23891075107),(123,8560329705973391835302),(125,8892402629447102455981),(126,8523323606392395554974),(127,819750801170038951),(128,819753550150434983),(130,8855491067520767213660),(131,8671014676765800259753),(133,16711852056),(136,16711950420),(139,15385147566257502584885),(140,22971509232241996432949276),(142,195725352149095),(146,127007687401635),(148,940872817863784683876928446523),(149,1612358492499599401),(151,88255385108873683681992741),(155,34156213169747981628776489),(158,1044962122311262374),(159,900812289283104805),(161,127005875388591),(164,70126183859670450447859848),(167,16711950549),(168,4464440851153048338457),(179,25390246315180194898550802),(180,1603410123626815524),(181,123159530414173),(182,1121528264047263912),(183,7748766872050261587590893558546460),(185,13825810590),(186,1058459173606678686),(190,13422469189),(194,1071985917353828522),(199,7748752016769568793075018325278748),(200,115463336817676664395079716),(201,13208364209366475874383),(205,66499000725603520987332794),(207,28253675556),(209,1148549312391266462),(210,871570240589225271613673144372),(233,124259512279187),(234,127007687368867),(235,1121522766086627540),(238,36573142359167619555549221),(241,71939757146614470708412578),(243,614085967448973810198726082741),(253,104576178997238185388007450),(257,1657386790178824201),(270,29017651170518961221894172),(275,208915598368813),(276,9187518980837935972488),(278,1121519466812538904),(283,127007687467186),(284,1914091971422199881),(285,5111761502371734968487073197613242),(286,67103500542409780936212632),(290,208915598319661),(292,2804179850670448672796),(293,1765453939111059511),(298,1720444884227645487),(299,1121522765952409786),(300,815205414328746057),(302,1486237360290619461),(303,229260322553963),(304,11476992165),(307,130306356609221),(310,8560311681679344820360),(314,210472778962622732014591377426),(315,195717969240100),(316,1765480878152605755),(318,12544348966810664149065),(326,1058466322647048375),(327,995405482033348757),(328,25503178877),(329,1630431714545844266),(330,67103463590368790980288686),(332,1044962122311262411),(334,1818750),(335,2878016373708952977426),(341,69823804956933137469309123),(344,126458804101314),(346,69827377897575),(348,60452489568670470082306098),(350,995412076083191954),(352,131404190376111),(354,12147916947),(356,12148088995),(359,5132004292151030797214395573543048),(362,4685914399168258334775),(366,208915598581837),(368,589327771199949475862355165379),(379,102816284008615),(385,999919527893114955),(396,129207314702514),(397,210015244394575),(398,202317723721807),(401,106664775983250),(402,210015244378174),(403,13135135745953536475232),(405,13134563712373325266962),(406,71939646596776410562060457),(414,12101528036446701166600),(417,102761830983068566870712357),(418,127005875413161),(420,2089179),(422,9372026982012914884704),(424,13135613073079688339529),(430,9298240007367345021140),(431,14056927944257194131529),(432,218259165700130),(438,100067638714425),(441,195720251088969),(456,8301994215350193037460),(466,74961702850860255914098888),(467,1135023662450835540),(474,954852741670437013),(475,1085498367852429485),(476,126034132639500296744484900),(477,1794174),(478,1630372891680661578),(479,107603105867361763047284804),(480,918833841128571028),(481,841875397305817554864799653908),(495,11363865416539444756521),(501,4464364296557258154004),(504,1135043460573380820),(507,8265096218102433816648),(509,563003285909971017),(510,999919528095088794),(511,123709890928812),(512,16980386005),(513,1076460377775333538),(514,117110539198617),(515,139103053717676),(516,16980467925),(517,1135030266232520916),(519,70125335413043445706031240),(529,3542202753600092225566),(531,1715925339601297461),(535,70126220865768382243831944),(536,9298276029017135677536),(537,139653010940122),(539,129206710608035),(544,12987079853770187432016),(547,102767992835182806990331924),(551,9298276029017135677460),(552,126038708035581651089997931),(554,99517749108905),(575,9187437915495692705928),(576,1612349146919657510),(577,1860040527677186101),(596,9372081028507381792864),(599,12483715227),(600,115461271264297046370148446),(606,119855156830301),(611,1711436583582212125),(614,628946084140271246017618886854),(615,8818602137952718307482),(623,16174923934),(626,139104127639708),(629,16980517083),(630,138554573168874),(631,15504007314),(632,1080994218401956009),(633,138554371817629),(640,8781708649257691013290),(642,233653805047855),(649,1751970081485447198),(655,927842140230459543),(656,8634085149369223168093),(657,132507192090782),(658,17114734823),(661,17114734767),(667,140203236507855),(668,140203236507823),(669,124258908389563),(670,16711950537),(671,129206710657187),(673,129205166956698),(677,8855491124145750147134),(679,124835942883499305475727394),(687,235302065684530),(707,8892389111500925214907),(719,140203505017054),(723,213859441066002),(724,7158151949999737569426),(725,216058464321554),(726,26374594578),(727,218257487577106),(728,68727597703253),(729,229253677752355),(730,27985420380),(731,572015983461122086),(732,1661881595122647120),(733,4464526443738177142804),(734,3547433),(735,1085496718383702214),(736,138554572267623),(737,27203708975719462916685852),(738,216059135492124),(739,217708402933788),(740,8117526774614708166811),(741,222656205258780),(742,233103042428978),(743,213860246470686),(744,120410684711093),(745,217708537167902),(746,231453774987314),(747,3383643),(748,12550840484),(749,3615944689500274778167),(750,3252501),(751,98966449619093),(752,3514649),(753,136904701452441),(754,1008926177526521949),(755,3416379),(756,3252517),(758,3252519),(761,55010810828463635719430203),(762,3481897),(763,130304678707373),(764,9372081028507381694548),(765,3416373),(766,3449141),(767,7220775528777968399707712914792476),(768,3136315827835799674905),(769,990912328639266975),(770,3383607),(772,3449143),(773,1144030867007455301),(776,3383611),(777,3416411),(778,544994384287301682),(779,2877975834164675854366),(780,12148162717),(781,195719982325801),(783,3252549),(784,229256563843149),(785,210568624881771),(787,3449161),(788,3481929),(789,3514697),(790,3187019),(791,3219787),(793,36574175502952482594332728),(795,8707921672961711882405),(797,544986138151632969),(798,3449173),(800,3615976219646274117682),(801,229254751731762),(804,104575662488404121520398365),(805,1612380484343259239),(806,2892123),(810,3514721),(811,981894675970039877),(813,66527030607908),(814,3449189),(815,1607835650211070020),(816,873797844385079445),(817,1873557925038669862),(820,4685936919366223913033),(822,3383659),(823,3416427),(824,108509283651169528056758379),(825,3481963),(827,3187055),(828,136904701550793),(830,170980635459634),(833,3481969),(834,16711950489),(835,227055728476210),(836,93090424304546096995401753),(837,76171182144862937689981130),(838,562982392772861993),(839,9298212978621948969053),(840,76171182144862936817508547),(843,25302106204),(847,15705358435),(848,124259109609619),(850,12544222869319833788441),(851,623989487689483388551901577412),(855,129206710624419),(856,4685981961958627696695),(857,99517346414740),(887,9298240000219713241181),(891,127254089670637592743919671),(896,9372081028507381432372),(899,126452360945775),(901,8855473066866287550488),(910,139103053643963),(920,873798943896707223),(921,100063678767145),(926,139654890127590),(936,16712081609),(953,100066833408057),(961,139654084739291),(962,1062978719843958959),(964,900822185760301114),(973,138553499222109),(975,8633760840166997958697),(976,1135006073419169829),(977,8523301092793580413097),(978,1071986469458452675),(979,544989436484976690),(980,65289853509024612403929224),(981,22885146716),(982,215509513912350),(983,117110136520857),(985,1008922878186094661),(986,1720444884026351671),(987,12550840474),(989,2804202360970796040210),(990,25692477869176789232009237),(991,1062978719374139562),(992,1878059875398467634),(993,990912328840634522),(994,106665178579098),(995,13020651699),(997,14698569890),(998,129208120131762),(999,93695551328666912121307177),(1000,3481957),(1001,481935193612558386),(1003,129206710624437),(1004,3481959),(1005,99517145047188),(1006,16980222155),(1008,126038708035597594008600683),(1010,132507192058014),(1011,199018987479082),(1013,441403347124789321),(1014,23891599396),(1015,1603335349118509092),(1016,3383655),(1017,65289853509026811628535944),(1018,136905372786904),(1019,179775386009630),(1020,8117553796212875280533),(1021,12282405014),(1023,3088753),(1025,3383679),(1026,4686017981958144327735),(1027,932356736383549611),(1028,3416405),(1029,1607831801718931476),(1030,1932090974889607188),(1031,572023680512278584),(1032,1121520016971964612),(1033,8670969634171383210138),(1034,1720444883154198590),(1035,3416445),(1036,3121529),(1037,563016480049299512),(1038,16711999657),(1039,8117540287063797637315),(1040,12550856854),(1041,12550856858),(1042,3449209),(1043,136905372664009),(1045,8486326532155280474271),(1046,3416421),(1048,92367097372725),(1049,8781695141208057634985),(1051,196819494158374),(1052,196819964190790),(1054,3121493),(1055,8892402629444485013660),(1056,1720444883556876367),(1057,11363446581224343371796),(1058,28186746972),(1059,1071986469458370730),(1060,959373385405841557),(1062,25703719004),(1063,14094393464882962882654),(1064,7748648061243099940566988172492855),(1065,69827109306430),(1066,3407993),(1067,3121273),(1068,544982289659494420),(1069,950326047533465620),(1070,623994324130717185557332091084),(1071,13135613054937746448420),(1072,71939646596776409353871518),(1074,16980517077),(1075,1080995317913796767),(1076,15772115107),(1077,1711436583582261277),(1078,945824577541351404649922805790),(1079,463921344858964041),(1080,100617260621977),(1081,8389599324),(1082,195719647174733),(1083,68726054158404),(1084,563006584444854345),(1085,8670992154369147363515),(1086,195719647109193),(1087,131956831281259),(1088,213310356422684),(1089,23891632196),(1090,195719647109197),(1093,208915598680149),(1094,195719647043657),(1095,1612358492768493606),(1096,202317723607113),(1097,1657386792662081609),(1098,12282405028),(1099,28253634596),(1100,314474551788383930695167729708),(1101,441399498230013972),(1103,23891632164),(1104,1612347497383321641),(1105,8120975396),(1106,1720444884228071518),(1107,1531274456948449353),(1108,37782510954696409239478325),(1109,16711852233),(1110,1612349146650828835),(1111,16175079628),(1112,3449191),(1113,12987016787982040137801),(1116,195719982391337),(1117,1135039063399309484),(1118,12550856874),(1120,68727597662264),(1121,572025879535534172),(1122,226507784683580),(1123,1711436584052023349),(1124,71335220530913799000727762),(1125,819738698890780713),(1127,13020651674),(1129,1040455772025512107),(1130,117110136520851),(1131,124258908332215),(1133,563012083211010128),(1134,563000536661114953),(1135,12282405012),(1136,16711753897),(1137,4685981960310501318729),(1138,16712081577),(1140,136905372541081),(1141,131957302050973),(1142,11585127268431583174682),(1143,127005875388585),(1144,13135540992945058021412),(1146,563016480385097784),(1147,12550840490),(1150,208915598680155),(1151,12550725795),(1152,136902687924377),(1153,208915598680141),(1154,14832730284),(1155,15906611372),(1156,253),(1158,1720444883153936415),(1159,1720444883153903647),(1160,11437481256048577101871),(1161,1711436584051974173),(1164,15385147538217070002205),(1165,129205167079597),(1166,132507057873052),(1168,68727597400120),(1169,1603410122285318212),(1170,127006143865001),(1171,122608030015637),(1172,129206912049330),(1175,1720444882952609847),(1177,1603421121025130564),(1179,12550856870),(1180,8338932739496235008195),(1181,3136257265096450080786),(1182,8670987650768714547362),(1183,8892402629447102578844),(1187,123160268865688),(1188,10921017467325892558873),(1189,819747501359702073),(1190,117110136520861),(1191,8560293671679284551816),(1193,11437260581316170539046),(1194,139653010899039),(1198,16980467868),(1199,1884259),(1200,15385620501941931622450),(1201,1531274456545771597),(1202,16711999689),(1205,1035928531287474326),(1207,16711852185),(1208,16712081639),(1209,16712081510),(1210,99517749076131),(1211,195720250826793),(1212,229255355711538),(1213,17114685671),(1214,38386272807148185243189276),(1215,23892672548),(1217,26106159122),(1218,13208440772759499759657),(1219,1878054926790713394),(1220,13577375657532494454857),(1221,954870333856481429),(1222,871582328814331690534245572632),(1223,213860716535842),(1225,14093884491596361588791),(1228,128657827389637),(1229,16980467931),(1230,195717633581097),(1232,12101424440460393652249),(1233,2072795),(1234,1917027),(1235,195718774595620),(1236,1071986469458731178),(1237,128651384201327),(1238,131957099847791),(1239,14094897809208430526543),(1240,12544168821175697711129),(1241,13624737989),(1242,13020618931),(1243,102266125508775),(1246,128654940856372),(1247,563003286044246096),(1248,178675740147740),(1250,1711436584387567645),(1251,1720444884227678255),(1252,1720444884228071486),(1253,66527030583337),(1254,16980467937),(1255,13624737991),(1257,1062978720179380399),(1258,115463853326510728799469615),(1259,8389599292),(1260,1720444884227989583),(1262,66527030820914),(1263,140202833723566),(1265,990912328840544404),(1267,14021128846211247677481),(1268,14832730281),(1270,1630372891680661546),(1271,115457101678586854822494238),(1273,136904701575337),(1275,13208364209366475989071),(1276,1531292598890307604),(1282,8892402629997261234383),(1284,4612231004015783723076),(1286,1720444882751307807),(1287,1711436583984922653),(1288,10403119255),(1289,1387139475112747028),(1290,107598198317291039032049682),(1292,72846304040963891955007624),(1295,544994384287326263),(1297,121508585619613),(1299,66527634686008),(1300,76171071441878296795906217),(1301,5111756551216446610158013136617644),(1302,17114652847),(1304,8892344075504718618825),(1306,124258908332213),(1309,563003836001329225),(1311,67103500542408131735937186),(1313,208915598630997),(1315,15235211414),(1316,66527030706212),(1317,3615944689500274728985),(1318,1058467972988494019),(1321,837759151493054619),(1322,136903493492905),(1324,12148162597),(1325,195725217906795),(1326,12282405030),(1328,113263322398919),(1329,17114734827),(1330,8781713157805590405283),(1334,959366238378950809),(1335,1720444883556900943),(1336,878304192523108507),(1337,12148162581),(1338,11437553315291949621286),(1339,1008905283852820539),(1340,1711487719396319329),(1342,17114685615),(1345,68726389702724),(1346,23891599428),(1347,102265051635863),(1350,563003835665760306),(1352,68623971425746554798507030023783464990),(1354,38387453497865138430525490),(1355,8560329681232299581576),(1357,9187550532427431878822),(1359,71335294344902343740719266),(1362,130304276013204),(1363,1067470223769706644),(1365,121510733455532),(1366,1085494517682479270),(1369,9150593986731289845845),(1371,1630397080735146082),(1373,1008875044128645176),(1374,138554573111423),(1375,1121528264047001753),(1376,8117553791814291906722),(1379,13020602547),(1380,815246101829664916),(1383,131407411994782),(1384,100616455315609),(1385,99517413531796),(1387,14630428755),(1388,1531343726248108100),(1391,1616852746546987050),(1392,58829375569970),(1395,29017651170518961557438492),(1396,842271547012087957),(1398,23892672580),(1400,127007687327907),(1401,206724830904422),(1403,230905965428798),(1405,1603420021513486404),(1412,15101165740),(1415,9372081032906099441784),(1417,102265185853589),(1419,986394983572717723),(1420,113263121064133),(1424,1080966177231274111),(1426,16174907548),(1428,8670969634721742938274),(1431,1144037463138140328),(1437,8080547705428777451682),(1439,8707921672961711890605),(1449,1603410122418716726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438119,get4 s2438119 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438119 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3c1abc1ab0049 0x39c164800d01d6 0x4c041809300c6 0xb3c1518172859f) (w 0x18c164800d01c6 0xb3e00980830126 0x103621a83490871 0x1d6221ac0e301d6)) (q (w 0x19541e184430bca 0xf0e34a869d1012 0x1d5c3cc8ab31505 0x10c41e1856b15e6) (w 0x12b401582cb04e6 0x253c1998329094a 0x13c0758415086a 0x20c009809300da))) (q (q (w 0x3ac1f843c3859e 0x20c009809300da 0xd5a218c901059e 0x129415382d1068e) (w 0x17e221ac0e70026 0xc3c1e28b0f10b6 0xd1c17182d304e6 0xac0d781ab004a)) (q (w 0x3ac218834903ae 0x24c036804f01ce 0xf0c16780130106 0x38c0b94083886a) (w 0xd2439e40838106 0xe7c0d7844f059f 0xb4e04183950736 0xa1c01982a3081d)))) (q (q (q (w 0x46c0d382a3801a 0x39c1e0801303ea 0xd1e169804f01c6 0xe6c1a3802b07e1) (w 0xb140418395073e 0x1642015c2d3009e 0xa8a169c30b061a 0x1f6c0e682a381c6)) (q (w 0x5221a3c01303de 0x9ac2b381c703d6 0xb4c143826d059a 0xd1c03182c9001a) (w 0x4c0d581a7004a 0x9c20a4c02b01ce 0x1f74136c5630aca 0x7bc3ed81cd001a))) (q (q (w 0x2441e042c98122 0x52416382c30592 0xae07380830056 0x129454b81a70545) (w 0x6ac012802b0026 0x18c162401381ce 0x37c20640138026 0x1df41e887588057)) (q (w 0x110a041c5e50ee2 0x1154012414987aa 0xb0e14087468547 0x1c9a162c9f906f2) (w 0x2b5c3a542c792a6 0xb363b583490593 0x1c4c39c89a50bb5 0x7bc01f80b485a7))))) (q (q (q (q (w 0x1d7c25e8768807f 0xd1e0e58af0816b 0xde616c850d097d 0xfa1cdc4030929) (w 0x71c52e87fb0282 0xdde02c83768787 0x163c2c688eb0119 0x1d6c1f0879c87ab)) (q (w 0xd3e1a787f287e3 0x251a201c393104d 0x12ca207c5a3018e 0x163c55f840f0732) (w 0x9ac24a440f8af2 0x3240f740f781ee 0x7241188187004a 0x61e2c6858f0626))) (q (q (w 0x1b12218c06f09c9 0x103c2bb44358502 0xcfc1e988da881f 0x165c0ca859a8873) (w 0x78405c8166832b 0x608780011426 0x7042d782db0139 0x6f4389409d837e)) (q (w 0x2ba41e540b98e4e 0x60c0d841678ff2 0x7861a4875c8363 0x113e3ab83d70edd) (w 0x115627083530aad 0x12161b483670019 0xd9c2d444ab8236 0xe243508565097b)))) (q (q (q (w 0x119c45d84f50622 0x1386204849f154a 0xe2413181570929 0x1f6c2b281cd001a) (w 0x119c20381ef03ea 0x28aa0abc4e1154a 0x2a940f784f50a3a 0x15941b484bc89d3)) (q (w 0x55c55384e886d3 0x119c2708369020e 0x123c00b815c82af 0xc1c51582710556) (w 0x119c08385650046 0x5761888356820f 0x340ae810706ad 0x1bc272806d00d2))) (q (q (w 0x41e0ab81eb0396 0x13c40ab806f06ad 0x69c515415d893e 0xd5e24f84ed0912) (w 0x163c1ab826d0019 0x57401183070626 0x28a20aec1cd0396 0x55a0d5c3110356)) (q (w 0xa3c2c741578862 0x55c47583c100da 0x12940ae83110356 0xc4c2c74157893e) (w 0x21940d5c4f102bb 0x13b20e5c157020e 0x72c0ab8107035e 0x55e4a682a2820f)))))) (q (q (q (q (q (w 0x340838367046d 0x7bc0f680690236 0x13ec3c94069820e 0x1c6c10886d2820f) (w 0x1b5c10887208397 0x6340ae8024846f 0x7340f781ed00ca 0x1a415e858e82bb)) (q (w 0xc4c06383c0839b 0x5760ae81cd0b1e 0x11a4235866103dd 0x39c27241cd8ac6) (w 0x5760ae81af0356 0x6ae22788dd0e89 0x56624881590931 0xc42978a2b03dd))) (q (q (w 0x38c0ae8aa502e6 0x14c40718032851f 0x1d6416188588547 0xf5c32b42bd8f32) (w 0x6ac2b588590d2e 0x12620d5c2c9057a 0x119c151849102b6 0xbbc13681ec857b)) (q (w 0x56424c8135001a 0x99c23382bd0a5e 0xa3c03180690026 0x180c0d5874a826b) (w 0x7b40e481e282b3 0x4d4134800b0272 0x69c0ac80328017 0x2c54d868b0626)))) (q (q (q (w 0x574009846700d2 0x9a4135828f009e 0xaa415181350552 0x7ac3e6400b826a) (w 0x4d4147826b0016 0x2e14780630646 0x482031c56503d9 0x118c4c34135831a)) (q (w 0xf4c04b88fc8273 0x145c128859882b3 0x6361b5881282bb 0x9f402c805304e9) (w 0x69e1ad89f906ea 0x27e2076c61901d9 0x1d7a0d5ca43107a 0x1a220f1c63d088e))) (q (q (w 0x105c4614251836a 0x163418989e884cf 0x1d0a134c04b0816 0x29cc162426b914e) (w 0x1cea13ac6510c7a 0xd6c3b687711476 0xc1c17a427d8ab2 0x136a147c4d709ba)) (q (w 0x254a151c4d70662 0x4c215ec1bd0cfa 0x151a17ac45908be 0x160a0c9c5030326) (w 0xdc0304097812e 0xca01bc0890116 0x23843594061885a 0xcdc20640898192))))) (q (q (q (q (w 0x168c2d088670117 0x18621580608193 0x222032c0650019 0x163c2c6895d09ce) (w 0x163c046858c8113 0xc1e1cd8490811b 0x1b1a191c4fb0d61 0x1842d14331886a)) (q (w 0xd9e1e9887286af 0x3b21b4c52b06ad 0x35e0e3820101ae 0x1bea1b5c8970d01) (w 0x321cdc6f906e6 0x182457b407d80fa 0x10ae1b085c68817 0x1c4436086010e1d))) (q (q (w 0x1d8a216c6f50db6 0x1632218c7610b6e 0x1af221ac5770aa6 0x6dc2af44479362) (w 0x68e29981a2889f 0x1c72231c56511dd 0x12262c7858d0626 0x1d7c3b188e30ec9)) (q (w 0x2074021448f8e72 0x8a40c48122893f 0x8a61cb89f28247 0x13ba24bc7e5092d) (w 0xb3a25ec56311aa 0x1faa167c9a3103a 0xf4c2da44e187a2 0x9c014851889cf)))) (q (q (q (w 0xa61e98266804f 0x11fa133c3970af5 0xdc423a447f8032 0xd5a1b8c5590b06) (w 0x320ccc1ff0332 0x2ba0e9c1d30d5e 0xfc43bf435791a6 0x1b3420b86ca89d3)) (q (w 0x1a84494800c89df 0x168429a806089e3 0x13bc4c645038b46 0x150a277c6c50d9a) (w 0x13bc36b450d817e 0x1b2402d81aa89df 0x2ca28bc6fd0eba 0x240594007800e))) (q (q (w 0xd601a800c8013 0x32023c0470019 0x2a400640418082 0x36052800c8153) (w 0x28fa052c7a31369 0x2a43e240b38f96 0xde623083788a33 0x3220b3c56502cd)) (q (w 0x11640c94529886a 0x14ae24285668327 0xee62ac855d0771 0x5ba298c41d0885) (w 0x14dc4ef416f8c42 0xee42d9453580c2 0xe5c03843b9821e 0x10de21b88488a6f))))))) (q (q (q (q (q (q (w 0x71c2a0c14103fd 0x155e1c785748aa3 0x1fd20e9c46703a5 0xe642be455f871e) (w 0x15fe1eb88728afb 0x161229aca2d0a69 0x205c32187ed03b6 0x33a2c5c459105a)) (q (w 0x131a105c20b036a 0x27da2d2c56b1032 0x2c6228ac8410a2a 0xafe2248383057e) (w 0x2602280db0011 0x1e00480db000d 0x1f94004ca0509bd 0x36e4b88042808b))) (q (q (w 0x18ea224c3d70b69 0x28222d4c3d706b6 0xf7448945af8502 0x1994051888e8b67) (w 0x24da051c1c704be 0x1c9c32c87f10c96 0x28c37e805d12ee 0x53c472876b0ec2)) (q (w 0x28e38985770936 0xcde2d083370055 0x126c0d4896b0b46 0x16d405187628b6b) (w 0x1c4c0a7857711ca 0x21ba051c8e50dc6 0x1d742c982cd07ae 0x1ce41c7874b0692)))) (q (q (q (w 0x2e434345b78732 0x6841b98a5d0cb2 0x16dc3b481870b42 0x164c166876108c2) (w 0xe3c3a583990e72 0x68651685030ec6 0x1840d08a4b0df9 0x1ce42c982cd0b46)) (q (w 0x1b241c7874b0732 0x14d43b08461073a 0x69a0d0c5030ec6 0x83437a41a787ae) (w 0x113a1b9c8cb0d7e 0x6842bc4399901a 0xe7656385668343 0x1d6043807502a1))) (q (q (w 0x21e283841f101d 0x54602583650acd 0x1102227c1430065 0x13c46f45b7867e) (w 0x1dfc1a687b48bb7 0x21ec1e5434d8e2a 0x235c3578b29162e 0x17960e7831906ca)) (q (w 0xa362f283f50519 0x17963b184a110fd 0x1d8a303c87f0f15 0x181e303876109f2) (w 0x1daa306c4190fed 0x18341504619816e 0xaec4d088b304b6 0x1aa435686270caa))))) (q (q (q (q (w 0x3c19f83d30b06 0x1d740d0847d0ebe 0x96e3b284fd09fe 0x1b2c51d896f0e99) (w 0x1d2a150c1a10eda 0xa8615084e10216 0x1ecc193827d0cbd 0x1b344b780830e9e)) (q (w 0x181c2f2825b0542 0x179439c86190342 0x1a0c2a6425b88b6 0x1b9c47e833f0d56) (w 0x96c37686e50dbe 0x128c2f286190342 0x1e4212dc7690c0e 0x96c3b1427d9356))) (q (q (w 0xd2413e878a84b7 0x96c1dd80b704b6 0x16340c58406816f 0x13843a5825b8b1e) (w 0x1ce43ae89a50ebe 0x1dac25081a11346 0xf4413540b7816e 0x268c12d83d484d7)) (q (w 0x2dc303427d8342 0x14e205bc577135a 0xb6018802d081a 0x67e47e819f0d51) (w 0xf52150c7cb0acd 0x1284021873d0112 0xe42d640898aee 0xb7a15dc87706f6)))) (q (q (q (w 0x18bc15d82fb04f6 0x65428380cb0f5a 0x1aa431e85970b36 0xec42c186a31006) (w 0x22629e80888197 0xaee0a1851f0401 0x153217dc1c30d0d 0xf12193c56b0ffe)) (q (w 0x23ba1bdc603081a 0x17443e643b1814a 0x26641e543bb838e 0x2122203c7cb0166) (w 0xf7440d44e19252 0x84e109822c89fb 0xdcc36d82090d79 0x14cc015420983b2))) (q (q (w 0xafa116c5a112d6 0x1f0c20642bf8896 0x112e02b8854881b 0xefe1c48273077d) (w 0x1a27fc289070d 0xa241c14007817e 0x9d61ad8274817f 0x1b4536811f0721)) (q (w 0x12ae2558a6c823f 0x34012411f823e 0x3de2b080f68a3f 0x1a2a299c3e712c5) (w 0x119c248885d14c2 0x28417480248a73 0x17460bc81710152 0x21c42f2c7e510c1)))))) (q (q (q (q (q (w 0x183600986e28c0f 0x2b1c2b2806d09fd 0x1836399860c89ff 0x200c2eb88a50195) (w 0xd6c04b85830d46 0x13fc3d7409787ae 0x93c06789ee8197 0x18661eb88c089ff)) (q (w 0x1db2065c3950195 0x1da4221874f0892 0x15bc34a869d0caa 0x232041c9550106) (w 0x2424041406b80d6 0x20e075860d0196 0x25e21cac5bb0e95 0xe5402781ef0366))) (q (q (w 0xe56306856d0d2a 0x264c3938ab711ed 0x16ee2ac876509f6 0x1d7c27d86331149) (w 0x1dac2dd83950eca 0x200c34a866f0e26 0x13ac075856d0d26 0x266c3b1860d0106)) (q (w 0x1a5c2b740838106 0x3ac30680830f36 0x29e43af40838196 0x1a5440b83490ed2) (w 0x65c0d843958ade 0x32c0758394832f 0x1aa0d8c60d0106 0xd2406581b101d6)))) (q (q (q (w 0x22a035c0130106 0xad4376408381ba 0x41c3c641b18dd2 0xff40c18234820f) (w 0x87206cc0ad01b2 0x46c2ec4183817a 0x26a405b8106872b 0x2c5c203410789ee)) (q (w 0x101e2b284aa87fb 0x5a155c4690555 0x4f2255c12314aa 0xc601885670202) (w 0x40619f85b91125 0x119c275c52f09b9 0x16ee42483848b73 0x7ba306c1c70f5d))) (q (q (w 0x20ac03f461d8392 0x7440ff46259092 0x10541e4895483a3 0x192432681488c4f) (w 0x191610687ce8c67 0x14a2136c26d0f8d 0x68411645298342 0x754255422d94fa)) (q (w 0x75409144ab88c6 0x224590412388c6 0x191e28387ac83ab 0x1e41080071045) (w 0x1682324c4150b45 0x6843db85a30106 0xe4c4bd84b28107 0xb42259c5770af2))))) (q (q (q (q (w 0x782168c2a70696 0xd2e3b4873d11fa 0xfaa2b0c5610709 0x289c3c84215842a) (w 0x1954221875e87d7 0x6cc3e6464b8d76 0x26dc08341b38456 0x6ca024c35d0092)) (q (w 0x164c4aa8415012a 0x10c1b287d6812b 0x1524228867e820f 0x1d9420a8763016e) (w 0x2b1c257818c8367 0x8ae11d8a4c831b 0xa8407c808901ed 0x8ac56381ed0ace))) (q (q (w 0xd244b8804b08ce 0x26243af40f783ae 0x22439c84510cfe 0x1d9420a8763016e) (w 0x269a07cc3490ed6 0xd643a582811016 0x159c39c804f0212 0x2b1c25081ef03da)) (q (w 0x3e4233822b01ee 0x1d842c084150096 0xd243b58765056a 0x20740d9805c81ef) (w 0xad43b0859312aa 0x12f451a40f98eca 0xef418185828367 0x19643e8866d0d56)))) (q (q (q (w 0xd940d986fd12ee 0x1b8c07c87270096 0x255420a8763103a 0x1d9415a87610b26) (w 0x13ac057829481f3 0x6ce233853b05e6 0x1d8415a85870ec9 0x1e41b281710366)) (q (w 0x164c4aa84150096 0x8ee472805c8367 0x164c4aa841504ad 0xa5653b872684af) (w 0x25427b83f50a71 0x12ac389824f0f6a 0xa5411484a30cf2 0x27c35a86a30c22))) (q (q (w 0x160437e8057047e 0xd9412b89710e4e 0x8a62c989550366 0xfd412780b10d15) (w 0xbcc5268713079e 0x25c41148ac7038e 0xd9412b84670ace 0x164c4aa8581082a)) (q (w 0x2552058c1b30e4e 0x3de20a85a301ee 0x1ed404a84f70659 0x1ad411f8467049e) (w 0x1dac025872700ae 0x168c4aa81d70946 0x118c0e94095882a 0x13dc02484928367)))))))) (q (q (q (q (q (q (q (w 0x6cc38987b5012a 0x27c25186a30c22 0x15a42c0822b052a 0x15c35a81d708ce) (w 0x12c39380f70dfa 0x10542d1876b12aa 0x168c4aa81d712e2 0x168c3b580b1082a)) (q (w 0x25c407c4049882a 0xbdc0a340958092 0x73c49b8103012a 0xd243b5836511ae) (w 0x11843f08662812b 0x10543b0850b025a 0x1241b2876b0ec6 0x17439380950e26))) (q (q (w 0x8f204ac6e30692 0x1aac2c183cf0166 0x4944b789770fa2 0x1b8c02e8727012a) (w 0x1bf40248763082a 0xb3a04ac34906ca 0x255204ac09511ca 0x25620a80950b46)) (q (w 0x2dc3af84390e71 0xe4c3ae80490eca 0x3e204fc3490af2 0x27c3b580b18092) (w 0x26143388954813f 0xa7420a85930a16 0x25c437187610146 0x105404a809f11ca)))) (q (q (q (w 0x1daa04ac0490ec6 0x36c4aa409f8c92 0x25604a809f0b26 0x105404a80b10539) (w 0x27e0d080c8812b 0x27e04f822d0b45 0xa7a058c19d01fd 0x19fc41c88ad0326)) (q (w 0xa1423c40f78cca 0x12c24f81d481f3 0x1a1c1d683bc81ff 0x5843dd41478cda) (w 0x13040e182db05ae 0x6763368687097e 0x16ac2ce84210f59 0x2a520d9c1c5044a))) (q (q (w 0x74e13c87ad0842 0x74c2e283d906ed 0x5840d986870c72 0xb6c16b816302ca) (w 0x58625f84c105b2 0x19640e280590339 0x26f41cd87d31136 0x1baa0b2c35b0e06)) (q (w 0x5940db86010fa6 0x10d44e680b706b6 0xe620cec9a30eba 0x207434f816500b6) (w 0x273405b8281033a 0x268c3ae835b086a 0x1ad4339816082cb 0x207439f87c10b9a))))) (q (q (q (q (w 0x6dc22d82b906b6 0x1dac0b286f90e82 0xd6c21a89cd016e 0x5860d089a30eba) (w 0x1b4419881b715c1 0x1a141ad81610d7e 0x1d2c4d1875d139a 0x1d2a0b0c4010e4e)) (q (w 0xb2439c89a504b2 0x268c4e68161029e 0x59622386de82c3 0x27ca0cec0c51315) (w 0x76c2c441b38746 0x1a1c3e886a90fda 0x116431c863f0c7a 0x75627386b483a7))) (q (q (w 0x4163af83e10209 0x119c18388ff0929 0x12c0ea875c83af 0x23844b88089052a) (w 0x7561b7875f0ed6 0x124c14781770289 0x7542cb886909ee 0x12c0eb82a7054a)) (q (w 0x4140448467052a 0x1dac1b7809512e2 0x1d92082c4a111c2 0x10c3ae8417012e) (w 0x174a0eac76b06de 0x1d440ea41d78dee 0x17ca082c1050ebe 0x1c9c3af876b012a)))) (q (q (q (w 0x230a0eac36f0096 0x25c13541db816e 0x1dac20b86a90c7a 0x229c387409791fa) (w 0x174c04e85d4844b 0x65454883210976 0x243c49780290b36 0x200c2eb83af044a)) (q (w 0x160c35486a30c7a 0xf8423e80970a8a 0x1d7420b835b020a 0x25e3af876b03aa) (w 0x1cfc22c8a6f03ad 0x105c0ca835b114e 0x1d7c1f0876b121e 0x1eac3af83e1108a))) (q (q (w 0xf84426875f07c2 0x21e438b409d8ebe 0x1d7404b809d0e1e 0x4143af83e103aa) (w 0x105c35281a4812f 0x1dac3ae876509de 0x1be402d86c4813b 0x6962c0873c820b)) (q (w 0x78a0eac7070b2d 0x25c2c086b70bb6 0x1d920ebc36f0086 0x2543b581d703aa) (w 0xfe01f87fa83ab 0xce419d82750881 0x1d7421982ef0552 0x119c0a082a10e62)))))) (q (q (q (q (q (w 0x26b43fd8a5d0576 0x1dac1e1859709ee 0x25c0e380950ebe 0xdbc2c0808903aa) (w 0x20743af83e1109a 0x1ec0b941d583aa 0x158c052813d0366 0x4ec25181ff040a)) (q (w 0x1c9c047882080f7 0x1ec2bd83a300ba 0x23e04b836f03aa 0x23c2f180ff0a2d) (w 0x23e1b7876b03aa 0x18f432a82bb0139 0xc3435486ad0672 0x9bc34584d511fa))) (q (q (w 0x73c25088d7008e 0x208402584330eba 0x1234243848b0282 0x75403d8b21126e) (w 0xdbc3af83e10ed6 0x123c04780970b02 0x6943b5808f0942 0x1ee0258006808f)) (q (w 0x110a047c36f0e4e 0x16041f081c704ea 0x10c3ae8417094e 0x11c04b85770936) (w 0x2763af876b06de 0x239404e805d011d 0x27a023c047012e 0x23e2bb88e1094e)))) (q (q (q (w 0x18f404bc6a911f9 0x1d743af83e1114e 0x27639c80470692 0xe8a04fc579073e) (w 0xdbc2bc809f011e 0x25941d1408f808e 0x23c04fc36f0af2 0x3fe2d18046814b)) (q (w 0x22c2bb848b15a1 0x23c05280ff0b42 0x178c04e408f808e 0x74c3b0409d813e) (w 0x1a941f0835b013a 0xd243ae86c90ebe 0x1ce204fc6fd008e 0x1a1c4748639114e))) (q (q (w 0x1c4c37e895f036a 0xd6c3af83e10eca 0x27402383490eba 0x109a04fc09f011e) (w 0x1c4c37e834b12be 0x1d7c2c0809f0a8a 0x11c1a4875d06b6 0x56204fc09d011e)) (q (w 0x1eb427c841905be 0x16ac0c980f70c62 0x70413d8283000a 0x3d445886830a0a) (w 0x1aac40b8a8d10ee 0x23f41fd819f0d52 0x11a002c35b07c2 0x20c04f40a594c6))))) (q (q (q (q (w 0xd6c169409f808e 0x3dc04f872681ef 0x11c1a4875d014a 0x1204fc751011e) (w 0x1d94389876112be 0x1d74047809d013e 0x16023875f0692 0x1b8c389811504a1)) (q (w 0xf5c42285fd0d92 0x14f400240478eba 0x2760678422811f 0x1d7204fc36f01b5) (w 0x69a052c09f1486 0x1b643f780db8226 0x6d40df86f90d7e 0x19741b785d5085a))) (q (q (w 0x217a07bc35b0c7a 0x1afc36c845f01b6 0x1b2206dc3d70df2 0x10b40b2811504a2) (w 0x3dc06d835b06de 0x1aa432e863d0bfa 0x1d7404781af014a 0x12c02340a5813e)) (q (w 0x1dac37e80550e4e 0x294002836f0342 0x11c40e8abc808f 0x6843b58581014a) (w 0x11e0028685000a 0x1c9a052c6850009 0x18f435488c7000e 0xd6c1eb805b058a)))) (q (q (q (w 0x48c3ae870b0e02 0x1dac1b78581093e 0x5c02380050342 0x237200bc08f014a) (w 0x11e3ae83d706b6 0x1d7402381050355 0x2c82023c08f014a 0xdbc00b80470096)) (q (w 0x27c00281a10ed6 0x285439f4017808e 0xa0402980590dbe 0xdd4198827b0506) (w 0x6ac354865d0c7a 0xf5c1ad836f1486 0x1d7434288e5011e 0xdbc00289710086))) (q (q (w 0x1ed41e18712808f 0x1a140d0876b0d6e 0x5c0028043103a 0x14e1b7804b0e4e) (w 0x7d40f6819d158d 0x14c32e81690212 0x5c0028685011e 0xed4150405386de)) (q (w 0x3a4226818d03de 0x16602585790d0a 0x164029c9ad00a5 0x140d0876b06de) (w 0x2b6200bc047002e 0x290c354863d02fa 0x5c3ae805987ae 0x11c0d24017811e))))))) (q (q (q (q (q (q (w 0x16202dc0050342 0x14a02cc3a9011e 0x119c0d0876b008e 0x5c02d80590eba) (w 0xa645304005800a 0x11e1a988ae802f 0x1a74029c6550a61 0x16e0e387cc80b3)) (q (w 0x24f413183570065 0xbcc2338a4d13c6 0xe8c2bc408f82ce 0x1644d78616813f) (w 0x16ea02cc69d0caa 0x143b440a5890a 0x3c40df81f881b7 0x3de0ef858481e3))) (q (q (w 0x14540b740ff88ee 0x207c052410588b2 0x2b4c1c84123890a 0x47e036811f0aca) (w 0x119417e831f0b85 0x147a09dc4c10986 0x174401982e5100e 0xaea09ec17702e2)) (q (w 0x2fc0524159839e 0xcdc10240a5890a 0x5961208920817f 0x9e20e80270b2d) (w 0x59e2ac847310b1 0xe220b9c46f14c9 0x1d2a0bec3830a6e 0x6763b4818d800a)))) (q (q (q (w 0x67e3b480050bf1 0x1dac1e9841703b5 0x11c44b7807e834b 0x36452389370206) (w 0x73c03d83650ace 0x2c5c411407f800e 0x159c03f846b08d2 0x1c0e7807b06ca)) (q (w 0x1e03d8007051a 0x61203dc0290951 0x12141c283890726 0x1a441c3407f90d2) (w 0x211c1c787c7123a 0x121420484110462 0x40e03f8a2310d2 0x40c189830509b1))) (q (q (w 0x25bc2ef407f80fe 0x1fc11882350392 0x40e4948b3a80ff 0x40c2b185010f8d) (w 0xc6203fc86900fe 0xcbc3e18ac1045e 0x36403c8aab0066 0x10ca03cc17702e2)) (q (w 0x40e15683390b42 0xe241c783930612 0xcc26980790ac2 0x3401281770152) (w 0x24a4020807f02e2 0x21a42958467090a 0xe1c1c98102830b 0x6141ff830f0616))))) (q (q (q (q (w 0x10405480250066 0x1e40bb8171001a 0x119c26984851252 0x8cc03f88690a56) (w 0x1a442a987a4801b 0xe3c1ff85570706 0x154c2ba40418812 0x40e20486910f4a)) (q (w 0x1a9c189830509a9 0x40e20481030706 0x38401985550671 0x99413187a5004a) (w 0x10240bb828b0d22 0x1f1c02085a10866 0x1fc0b88079001a 0x241a0c2c869090a))) (q (q (w 0x6141c4807f02e2 0x24120d3c869090a 0xe240d384d505d2 0x1fc0b887c7030a) (w 0x342b18869090a 0x6140628070830b 0x12140208103072e 0x158c434807902e2)) (q (w 0x1fc00687c70392 0x1f1c1328b3e801b 0x133c29d40418ac6 0x14bc39e407f8f8e) (w 0x164407085230066 0x1fc2368785018e 0x3840d14103801a 0xe22070c00d0206)))) (q (q (q (w 0x38413284d11446 0x386062800d00fe 0x1c203cc0790f7d 0x24a40e4807192de) (w 0x40e006807f01c2 0x14b43b5864b0b2d 0xba41368335055e 0x13dc1e7837d0822)) (q (w 0x1da40248929001a 0x92024c39300f2 0x122020c28b0082 0xe1c1c48409071e) (w 0x14fc07081030082 0x106006807f1252 0x3402084cb0469 0x148c20484f48083))) (q (q (w 0x34020801f0142 0x1260c58024803f 0x14da00fc28b003e 0x7c1c483830182) (w 0x7e49481c90082 0x7c51183130091 0x7e0208929045e 0x7241c78071070d)) (q (w 0x11b400f84db04ca 0x1260208929045e 0x1240be84090821 0xba429f80790392) (w 0x11b400f84db04ca 0x1260208929045e 0x9940248a230b91 0x11b4117801f09b6)))))) (q (q (q (q (q (w 0x1cf200fc0411252 0x68c23385230812 0x10429d800d0152 0x1212006c53f003e) (w 0x1392006c00d10d2 0x7e2c6858f018e 0x1da4002800d0e95 0x63402f400d803e)) (q (w 0x1060a38658803f 0x17c025800d07a9 0x1d2c0028769086a 0x188c4aa85968093) (w 0x5443ae80290eee 0x1dac4b884bd016e 0x1240e4800d0106 0x1240a781870ed2))) (q (q (w 0x98c00d84cc8053 0xff4276842508d2 0xfb440881250166 0x10040d0800d06ca) (w 0xe2a025c0490abe 0x45c13986eb07be 0x205c2c183cf1246 0x1adc35a865d0bfa)) (q (w 0x25da038c1b506de 0x1d8c37187650082 0x6d40388597134a 0x824020c6fd0eba) (w 0x1e64b7804880e3 0x2074003871300e2 0x17c1c7843d0052 0x157c05b81a10ed6)))) (q (q (q (w 0x1c6025800d0092 0x1c436c83730081 0x17c1c7843d0e26 0x157c05b81a10ed6) (w 0xa403c804b001a 0x1060038049103a 0x12e3b284390ebd 0xd941cb88c904cd)) (q (w 0x11a4018837a80e3 0x6e1fe89b30036 0xe2411e85df0819 0x36409280710036) (w 0x124006800706ca 0x1d7a00dc029103a 0xf3c00d875d034a 0x34276876b03b6))) (q (q (w 0x6e0208769012a 0xd243ae804b0e71 0x3405b80410036 0x122402486790ed2) (w 0x1ec3b5401b92e2 0x3405b87690036 0x6c00680c88053 0x10604880ec8063)) (q (w 0x126018801b0e79 0xa601482cf0eb9 0x12e02481870df9 0x98411a80d50081) (w 0x7242ec857903de 0x10602586fd11ca 0x12e02f80050221 0xc401440418082))))) (q (q (q (q (w 0xa6025825b11ca 0x9a43a5858f01b5 0x30c014c04b0052 0x12602580490063) (w 0x54a038c04b0ebd 0x13dc240866b0b7a 0x3c218876b0b42 0x4b410387390d92)) (q (w 0x1d8c371840312de 0x254024874b0ec2 0xa40188769000a 0x3400d80410096) (w 0x54a003c0070e26 0x17c44b786c9001e 0x1c3938057040e 0x4341b0400d825a))) (q (q (w 0x17c441687c1113e 0x1c39381bd02a6 0x18ac33a401b825a 0x174a014c379067a) (w 0x1824069401b8036 0x1dc126809903fa 0x2b7c4504031837a 0xc400d81630a1e)) (q (w 0x1b24106800f0052 0x118400686fd08fe 0x1c9c0fb87630e72 0x1d74096814b000e) (w 0x360d0875f0692 0x343b48435081d 0x205c1a5400d8296 0x1d94459864f0037)))) (q (q (q (w 0x1ce405a8a630ebe 0x341a481a10812 0x10e43b4400d8c92 0x1d7c1a4875d04fa) (w 0x23943b280b70342 0xa600687390dc6 0x2d41a5841506bd 0xd243b284090b46)) (q (w 0xa40d0875f0e72 0x3600686e311ca 0x802014c007165d 0xc60e381ef0c4a) (w 0xbcc1b28603011d 0x1260f584e08083 0x172025c00d0ec1 0x22ac39c407780be))) (q (q (w 0x1ee3a8808880f3 0x129c0cf858100ed 0x259403d80070e4e 0x1dc2be805c80ef) (w 0x238403d80070e4e 0x103c0ce407780f2 0x15dc25684a1094e 0x1de39c807700f2)) (q (w 0x1dc3ae83d10c81 0x1c39381b712be 0x1402f875f0dfa 0x1e63af8111000b) (w 0x1d9419f88a90df9 0x1dc003872700f7 0x1e43ae83d3082e 0x1c39387690476))))))))) (q (q (q (q (q (q (q (q (w 0x1fe2c98079087a 0x1ae434188930ec9 0x2dc3ae8417109e 0x1dc03c84350812) (w 0x12c389407f80fe 0x1fc3b580770566 0x15dc47285b48107 0x1c393808300f6)) (q (w 0x25403b807f0ed6 0x1e43b483d3087a 0x102429440798eba 0x1d2c03f876b00f2) (w 0xd243c14005800a 0x1c0cd4079800a 0x10c1b280770566 0xe3c02e407b800a))) (q (q (w 0x23941a480070e4e 0x1fe002804300f2 0x1fc03d83ed00b9 0x10c47280070e4e) (w 0x16002834900f2 0x1c9c3b4868d0df9 0x4dc3b14043800e 0x58405b875f0dfa)) (q (w 0xacc00380430812 0x224a021c6e300ee 0x122c05f405d86d6 0x1e62bb85a30b42) (w 0xd243ae83d3137d 0x1da414a80950ed6 0x8e4329407b800e 0x255422280b700ee)))) (q (q (q (w 0x25bc371837300f2 0xcfc03d89a30812 0x1e60218077000a 0x1e437f82130dcd) (w 0x10e3b2814f0086 0x207402189710009 0x38c0454043800a 0xacc2bc83a30b42)) (q (w 0x1e62d1804300ee 0x1403c881d0051 0x17c021818c800b 0x14c35d4005800a) (w 0x4a42e2859b0f5a 0xa60038727138a 0x19542cd814912f9 0xa435186ad1006))) (q (q (w 0x22c4446861b0256 0xa633488450cba 0x7c03b82b3013d 0x7c073808c8087) (w 0x7e0ce89a30086 0x16d438989710095 0xacc0a7857711ca 0x20da021c01f00ee)) (q (w 0x220409385a70536 0x22340e181c503a2 0x22c42ea80310c36 0x211431987130cba) (w 0x2d4371895f05aa 0x239400387270ebe 0x1da404a807712de 0x1dac3ae814f086a))))) (q (q (q (q (w 0x7c00289710086 0x1b8a018c9710ec2 0x1d843af80b50052 0x10c3b580310ab2) (w 0x1dc00387270eba 0x1da404a897111ca 0xa600f814f086a 0x7c38981070145)) (q (w 0xc6014800512e2 0x1da404a840b0c89 0xc4127814f086a 0x7c3b580070e4e) (w 0x1b242ae80290692 0x2394371801f12de 0x8344af82bc8087 0x1dac393824f12e2))) (q (q (w 0x10c0148349000e 0xa60188973025a 0x1b8a018c10b003d 0xa647280310052) (w 0x1400f814f01ad 0x53c04a87688063 0x268c4aa4043803e 0x10e00f814f0086)) (q (w 0x1d7c127833f0a95 0x102401887130eca 0x53c03b80070e4e 0x1cf2018c029003e) (w 0x11f43b580310052 0x56c52e4031810a 0x15dc00687130dc6 0x7c03b82b30062)))) (q (q (q (w 0x7c085847d000a 0x340a5816c801b 0xa403b82b308fa 0x10542d18042801b) (w 0x3600687608063 0x17438981091129 0x1c9c27d845b0646 0x141a4876b000e)) (q (w 0x32021c077067e 0x1d8a025c0050776 0xfd434540438086 0x1ac402082f309ee) (w 0x159c1a38713158e 0x1c9c02184670096 0xd94003800d12de 0x1400f83490ed6))) (q (q (w 0x1dc19f89a30052 0x53c3af80290eca 0x96c00f4041803e 0xf4c08087648087) (w 0x1d7401880430ed2 0x1c401480b70082 0x1544295404380ee 0x342338005038e)) (q (w 0x1d92002c01f0086 0x1d7403b875f0b6e 0x1aec32a87690082 0x1c393824f0b36) (w 0x10c204814f0062 0x143898029003e 0x1dac40e84b2800b 0xa40068043000a)))))) (q (q (q (q (q (w 0x4f426a4005803e 0x143b3400789ae 0x37c030808a801b 0x7e41085a10b46) (w 0x7e00f82c10b41 0x1242014c4e70d29 0x1425a4017802e 0x10600284b68063)) (q (w 0x1e62021c0050ead 0x141d0404b800a 0x17600283a480a7 0x7ba002c00503cd) (w 0x1d7202fc02500ca 0xf243ae4061879a 0x1c61e2875c80cb 0x2ba03bc36d0019))) (q (q (w 0xe341a7407988ce 0x1fe24e82d080f7 0x10a025c56b0095 0xca415f4043874e) (w 0x22624e86068107 0x17a045c2411131 0x71c0cc405f958e 0x23e1b2875c811b)) (q (w 0x1d72048c7cb0eb9 0xbcc3ae409585d6 0x27e171875c8133 0x1d72050c2f10eb9) (w 0xfbc3ae40a387da 0x2be1f9875c8153 0x1d72059c4250eb9 0xb9c3ae40b58852)))) (q (q (q (w 0x2b6056875c816f 0x1d72053c0a70eb9 0xfd43ae40bf87f2 0x30e176875c8183) (w 0x1d72063cb170eb9 0xf2c3ae40c9878e 0x3561d4843a81a7 0xb12003c173000d)) (q (w 0x6e400040d786b6 0x3661e8863a8003 0x36e038892701a5 0x1eb2070c5130b31) (w 0x57c47b40e3864a 0x2a4057802481db 0x2be17d854e8153 0x284080c0b300e1))) (q (q (w 0x41e05084d48207 0x3fa085c33f064d 0x1e207fc82d102e 0x11ea03cc03302ea) (w 0x3de416881701ee 0x11ec22f81810231 0x14bc083411188ea 0x191c2cb410788ce)) (q (w 0x191a092c255121e 0x146401941278a12 0x5cc26a80a10132 0x1e2094c9d308ce) (w 0x2a7c069807101ba 0x135203cc107012a 0x31a06ec09908da 0x37605380dd107e))))) (q (q (q (q (w 0x274c01980ad0f6d 0x1c3db412b820e 0x15944ba8484800f 0x18dc06d81f4825b) (w 0x2b1c4ba8848826f 0x51e286883e827b 0xaaa050c0a100e1 0x289c3bb41498512)) (q (w 0x5460a081d0829f 0x54e494843703e5 0x16e2080c0c30201 0x287c3bb415b81a2) (w 0x148a0afc7290e2a 0x52206ec0dd015a 0x182c1f541618132 0x5b60bc851882c7))) (q (q (w 0x3220b8c0b50065 0x1d4a0b9c0ad016a 0x2754436417588b6 0x24ec1a1847882fb) (w 0x9741de41858376 0x61e337882d1106 0x62e22d811308ed 0x59e3de816703c9)) (q (w 0x200c3b189930e25 0x1d94393856b0d26 0x10544e78070831b 0x13fa0ccc80510a2) (w 0x1a4c40189c70c0a 0xd6c3a5419b8ade 0x67e1a68728833b 0x1320b0c08f02c1)))) (q (q (q (w 0x2b4019404d8102 0x182040c0a10192 0xf3c06440a18132 0x13ec07687e68343) (w 0x68e11189c881db 0x4d20d2c27315d9 0x119c13082a302b6 0x1444407415b8576)) (q (w 0x24243b441a78836 0x11541db8b088357 0x6ce28e8467093a 0x23120dbc1af1061) (w 0x29220dcc23f0906 0x27740dd893b03ba 0x16944428881131e 0x1a5440b8245105a))) (q (q (w 0x15cc34a83b90ad6 0x29c48e80dc8377 0x3760dc86c2814f 0x190c12284c70309) (w 0x20b440488170772 0x11742998166830b 0x6120b3c55908be 0x15bc34a855b0aba)) (q (w 0x6140b381ba830b 0x20242fd8817048a 0x1bf40d5856f0d2a 0x59c0db86fc82cf) (w 0x20c20c2c00d0e96 0x1bf40b380770762 0x15c3c480f6836f 0x24942b586950356))))))) (q (q (q (q (q (q (w 0x1bf40b380771062 0x24240c2873d036e 0x7820b3c53501ef 0x6de07b81ab0c32) (w 0x6ac1eb80eb01b9 0x85c281801f0d3e 0x1bf40b381b700ee 0x37607b81e106b6)) (q (w 0xb7c01c84210765 0x3743a540f7842a 0x1c242d886fe81bb 0x112c39341679212) (w 0x6dc03b8831124a 0x1d2c06e81670356 0x6e00d869482cf 0x3740b3877d0096))) (q (q (w 0x1cf2025c909030a 0x15fc0f041b79212 0x59c02581b70373 0xf4c021404b830a) (w 0x1d3c3ac85f903c2 0x61406e81670096 0xc6c2a3404b9212 0x95406ec7ad024e)) (q (w 0x320b3c1b5019e 0x1fc26f404b8096 0xe3407580e5002a 0x21d40c0821c80ff) (w 0x17fa0c2c0bd08ee 0x11ec2a68155056e 0x1a0c34a882d0302 0x9242b6869b0bea)))) (q (q (q (w 0x21c04d88fd07b6 0x1a5440b8585017a 0x5f20aac8c10ada 0x4c20bec24f019e) (w 0x93c53a89d501e2 0x171412485eb037a 0x18144018695105a 0xf2078c56d0d26)) (q (w 0xbd40fc81fd0b2a 0x18bc2d685ed05be 0x117406780dd0ba6 0x196c2a485590ab6) (w 0x184c4168181113e 0x181434d86830d2a 0x15b4349880304aa 0xf6c07888c107b6))) (q (q (w 0x205c2c280bd010e 0xf6460856d0d2a 0x2ee05d80bd03d1 0x16640a819500b1) (w 0x422f894901f1 0x6440a681330006 0x7ec4074001822a 0x210c3d68039083e)) (q (w 0x6442ac89830416 0x17ec08a89cb0002 0x200c34d85f50c26 0x22042e286930c0a) (w 0x171c30f85cb0bde 0x20b41ed8817048a 0x23041ee856d0d2a 0x6ac23e836f0dc6))))) (q (q (q (q (w 0x63b586fd0096 0x1d7a001c1af0ec9 0xc00040398052 0x3ac4a486d48003) (w 0x1fc37887a10e8e 0x24242b6869b0bea 0x246410e8582819f 0x20b436f811513ce)) (q (w 0x15b434a8817048a 0x147407d8b0881bb 0x9fc4f389230dba 0x6140c1845705f2) (w 0x20b421e80dd1242 0x1a5440b824500ae 0x205c06785830ada 0xdbc03f856d0d2a))) (q (q (w 0x2d404040cf8096 0x20609489d3159e 0x279c2c180bb0439 0x20b440b85fb048a) (w 0x1bb42b681150d2a 0x10f437e836f0f2a 0x33c484804b0002 0x23c205dc0010dfa)) (q (w 0x1b8c08a89e71382 0x160c05e8245105a 0x15bc34a88170b0a 0x240c4f386e6819f) (w 0x644013818e81bb 0x19dc371811512ee 0x2f406e81831102 0x6ac12285830b0a)))) (q (q (q (w 0x205c2fa88030caa 0x1a6c349869d105a 0x12c1b7856f0d2a 0x2ec00086fd08fa) (w 0x9e09f88f08003 0x63b580030001 0x171431a83410a99 0x1a0c04388c107b6)) (q (w 0x205c12285b30d36 0x173a001c56d0d2a 0x15642ad898301ee 0x4544e5819104ee) (w 0x200c34d85f50c26 0x15b434a882d0d26 0x220437180bb8c5a 0x230400183db022e))) (q (q (w 0x16cc043843d06de 0x15b434a8817048a 0x3de1ed88c081e3 0x437e80f10095) (w 0x249438c40f18356 0x249438940f98e5a 0x1524093820b0e4e 0x200c34d86830b8a)) (q (w 0x16cc02b86930c0a 0x15b434a8817048a 0x40d580f70dfa 0x23f400140f181e2) (w 0x220405d86e68007 0x91447e8003022e 0x3dc34a88170b66 0x1c52001c56d010e)))))) (q (q (q (q (q (w 0x2ac2e2892502ce 0x1a0c4018605048a 0x1a5434d8693102e 0x15b407b83d307ba) (w 0x3c40d580031182 0x437e804b06de 0x60c18089228007 0x12c1b785850b06)) (q (w 0x1a5440b8245105a 0x17dc27a40878ada 0x279c36e80810f8e 0x23042c2818305f2) (w 0x914416854500aa 0x10f42b68695102e 0x5dc53840559212 0xcc26a84dd0042))) (q (q (w 0x1c406980b5159e 0x119c02a80990202 0xdbc21e80a3010e 0x23c00085450dfa) (w 0x24240d5804b0006 0xdbc15980ce80ab 0x42c01340818096 0x91c2e3861f0102)) (q (w 0x230406e85850306 0x20b4001804b06de 0x15b434a8817048a 0x15437e80010356) (w 0x60c17f854c804f 0x205c34182450b0a 0x23042b686950d36 0x1bf4025836f00ab)))) (q (q (q (w 0x10f40d580030002 0x21e573854c8103 0x153421f812501f1 0x742e28631030e) (w 0x1a0c401824513b2 0x1a4c1f2881700ae 0x1541f186950d36 0x761b788c10ada)) (q (w 0x13dc09288330e25 0x17142a68549087e 0x119c252875f1206 0x1562c28247048a) (w 0x492051c245010d 0x2494387854d087e 0x240c08585c50e46 0x161412380550146))) (q (q (w 0x15c3418803048a 0x1a5434d8693102e 0x741b788c10ada 0xc0d580270102) (w 0x602586fd0002 0x19ec488831d0a35 0xe0da85490b96 0x1d92000c0010ed5)) (q (w 0x51200ec0010a4a 0x1b342498159005a 0x14401a89390082 0x23c44c182730566) (w 0x1b9c08a89cb133a 0x24940018714804f 0x14b44348485004e 0x2ac3bb859f08ce))))) (q (q (q (q (w 0x171c440861f0a6a 0x91447e85b3022e 0x1a0c30281ab01ee 0x1a4c41688170bf6) (w 0x15142b686950d36 0x11f4025836f003a 0x437e81e10b26 0x20b445c87608003)) (q (w 0xe371856d0d2a 0xa004c5230011 0x2832001c6fd0002 0x1454310816f12fa) (w 0x7640b822708b2 0x1a5400e824309f9 0x1a4c401869b0fb2 0x60423b40278ada))) (q (q (w 0x6bc001402d8b0a 0xd648485c08007 0x43c05e842b0305 0x162c3f6858510ea) (w 0x205c122882d1182 0x14622c856d0d2a 0x1560008003036d 0x1a5408b85030f01)) (q (w 0x10f41b787870ada 0xdbc02840819212 0x437e8081087a 0x2060d580550096) (w 0x78200dc01b0ad9 0x12c1b7805111ea 0x6a025c0550dfa 0x12c040877d0002)))) (q (q (q (w 0x1dd2001c9090006 0x784001878711ea 0x2424000808100aa 0xe48486f08003) (w 0x104a00dc90909d9 0x24243a3404b9212 0x156484879c80a3 0x1e1a040c9090ef9)) (q (w 0x242436a40a39212 0x2ee484871e8157 0x2bea067c90909e5 0x242437740d39212) (w 0x3c6484868e81bb 0xfc2021c9090085 0x242416140f99212 0x35e48480d681f7))) (q (q (w 0xd2a080c90909d1 0x2424010410f9212 0x5403d8b248043 0x28c407582b101d2) (w 0x5406a83330f52 0xd5407280eb1462 0xf4c02c407b871a 0x1663498803082e)) (q (w 0x29c0308099119d 0x1c4c3da872681ab 0x27144868104822b 0x90c5074105902e) (w 0x164394401d803a 0x5cc081803280b3 0x116407f88548207 0x6ac3b086fd0002)))))))) (q (q (q (q (q (q (w 0x1eb448185c481ff 0x15c393411793b2 0x1dc41889250d2a 0x1bf42b580ff0002) (w 0x160c1eb874e8003 0x40d5405791fa 0x16140c089488003 0x3fe1298a0c80ef)) (q (w 0x764000c0010019 0x16602c8734824b 0x1abc494884911bd 0x2ba093c001038e) (w 0x60c13d888106e2 0x23042c28a850486 0x116440b802d0d26 0x2be2b68695105a))) (q (q (w 0x24bc4ea83250139 0x93c0de88030c0a 0x1f6408280ae813b 0x116440b802d0d36) (w 0x9c31086931006 0x1c9c2b68695105a 0x36c1df81f0804f 0x404780c1012a)) (q (w 0x71c4a6891d115e 0x9c3b540958002 0xe3405240278ec2 0x27438940a58002) (w 0x9e01381aa813b 0x2be2cc816512f9 0xbc0598a5300c9 0x404c8136805f)))) (q (q (q (w 0x20b452d87768133 0x15b4460869507a6 0x298c0f081c706d2 0xb412441058002) (w 0x1fb2098c1250253 0x4ce38982c7025e 0xeac2628a150dd5 0x88c321813906c6)) (q (w 0x4de337882d0442 0x4ca097c12f058d 0x9042e385e9026e 0x205c30285850262) (w 0x1a4c1ed83dd105a 0x6bc2b688c10d2a 0x298c34f81e1020a 0x4163b08125004e))) (q (q (w 0x15c434a881700ad 0x41608281aa8267 0x1d7c34a8817021d 0x4e6082856d026f) (w 0x1dd209fc60d0001 0x43e000810f023a 0x4c208ec08d0001 0x1164460858507ba)) (q (w 0x1a5441688170e56 0x9c0f080f70ada 0xd8405c87a6828b 0xf3c2e380a501de) (w 0x1a7c49085830486 0x89c0f080f70a06 0x15b434a8817028a 0x3be0138139023a))))) (q (q (q (q (w 0x17a4389824b025d 0x64c1ee85c50b8e 0x1f6434188c10fda 0x1a4c302869b024a) (w 0x89c0f080f7105a 0x15b434a8817028a 0x4e4082811d0eca 0x80c088412f804e)) (q (w 0x171c2ee8037001e 0x1cfc460858507ba 0x89c075812f0d9e 0x3bc3b280f7028a) (w 0x20b440b86830bc2 0x15b434a869b0d3a 0x41409c836f03c2 0x2582007c125004e))) (q (q (w 0x186401bc711037a 0x15c434a8145059a 0x9c0f08593023a 0x3e0d5800f0272) (w 0x40e381cd0111 0x22540c48120804f 0x40e38541068a 0x27542e280e28113)) (q (w 0x243448189c5049e 0x1d7c38980b9044e 0x200c34a88170ed6 0x1c9c2b786930c0a) (w 0x22600780890173 0x38e366888b0d8d 0x1794152807d0ff5 0x71c2a084670b7e)))) (q (q (q (w 0x2077c001093a 0x2aec0f04105868a 0x9c01f40898112 0x1fc00081c70a82) (w 0xfe044800f035e 0x10ba03fc1af00fd 0x6b401280330622 0x127402280cf0352)) (q (w 0x33e2898114808b 0x6bc00a80e50089 0x22401f806b0366 0x201fc001001e) (w 0x3ac0b540898196 0x1d52044c0891182 0x32e393875b0136 0x15b4460811587ae))) (q (q (w 0x49e0478126823b 0x16404d80970ef1 0xb2a02cc8250ed6 0x21241c082a508a6) (w 0xe340a880a511be 0xfc2b6812700b2 0x3c1d8801503ee 0x37c05040598002)) (q (w 0x504019809100fa 0x1fec52e81431422 0x28600081c7020e 0x164050803f0239) (w 0x1e202cc00f0112 0x23c23380230182 0x1e60b0839c8047 0x4048811b00c5)))))) (q (q (q (q (q (w 0x1c9c04e876a80c7 0x164044c0b9087a 0x1c9a02cc56f0d26 0x1dac3b280df8136) (w 0x47601f811b8ada 0x26c3bc405980b2 0x20943b580970e52 0x121425e8566825f)) (q (w 0x4e600081c702a2 0x3c09c818d0ed5 0x27b209cc059007e 0x1c9c06e85210346) (w 0x4ea06ec5830b0a 0x13ec45289c90446 0x200c34a866f0ec6 0x90405e856f0d26))) (q (q (w 0xcac0e286148277 0x1bcc3c882cd0eb6 0x41439387650276 0x20b42c18585017a) (w 0x4e42b78695102e 0x166007803f00b2 0x5162b780890d25 0x290c065405980b2)) (q (w 0x1a5440b8059029b 0x16601f81390ade 0x23c00d846700f1 0x402c803f001e) (w 0x71c0ad81ec80f3 0x19c3fd41398002 0x54409a81f51316 0x3c03c83b10272)))) (q (q (q (w 0x401f80590042 0x16401f801b028a 0x14d455d4021823a 0x86007802103c2) (w 0x201fc5350265 0x41c15d405980b6 0x16e00081c70142 0x1262033c1bd02f9)) (q (w 0x135c02d89cf0162 0x6bc28e846709aa 0x2b2203cc021001e 0x138c48e8151018a) (w 0x19c39340a18002 0x200c007847d0e26 0x151434980c58c0a 0x1e4050876b0ae2))) (q (q (w 0x78425c800f035e 0x404c8ac680f3 0x41e033871a8133 0x22208ec1bd0335) (w 0x15b4349800f00b6 0xa04088413383c2 0x2f4391872505ba 0x51609285830b0a)) (q (w 0x1d6c30582dd0221 0x2e421e8145013a 0x3c0a58069020a 0x161405e882d0d26) (w 0x1a5440b81330b06 0x4940f080210ada 0x132400b40b98002 0x24409a81f501b6))))) (q (q (q (q (w 0x423381c70a82 0xf3c05c80410112 0x205c00781330b06 0x842b686930d2a) (w 0x1b5a00bc1e100f2 0x1063a486f300ea 0x9442482e909b1 0x6a40d688df02f6)) (q (w 0x71c4a6851d02a2 0x22600780798002 0x15b434980c50ed5 0x2e653185450972) (w 0x16bc39c40898112 0x84044819d0e96 0x237c05c4089802e 0x4044891d00de))) (q (q (w 0x205c521874a8113 0x5c04485710d2a 0x1e5c083872e8113 0x1c3205cc00f08fa) (w 0x494007847d007a 0x2e43b5856d0136 0x181440180170972 0x52c044856d0d26)) (q (w 0x3c4bd800f020a 0x92404d8040818b 0x7b4084812102fe 0x3dc460858507ba) (w 0x237c027806d0eca 0x205c00b81c70a82 0x314007856d0d2a 0x409280890042)))) (q (q (q (w 0x1dac06f856c8083 0x5c25c80410172 0x15b434986051006 0x106007897b0112) (w 0x1a5440b814d002d 0x25ec02080890ada 0x16a43924017801e 0x21d409840418e46)) (q (w 0x161405e872d08b6 0x1d437540898b06 0x40e387410da2 0x237c084804f113e) (w 0x1c6203ac001112a 0x144c057406780ce 0x21d448681a71102 0x2f422d80af830a))) (w 0x1a4c4018695105a 0x11f403382410ada 0x1a4c3028803001e 0x5cc0170ada)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,180),(1,11275305000),(2,67707963425193848760467637),(3,8781713157805590405301),(4,8892393622248250679454),(5,72544293992041606983000217),(6,120),(7,126456320434232),(8,54500619694764619603040166026785554456),(9,110513066680473),(11,1058448175403049016),(13,16108069098),(14,8458710705773921901488453418967099),(15,17114292407),(16,905325788072452152),(17,71335294367426390466707546),(19,1085494517279678617),(20,207266331238491),(21,123160269275287),(22,1711563579859943469),(23,557139516236361804215219355738),(24,128108541313192),(26,16107167847),(27,126039003151962180055351355),(28,207272975245403),(29,116556621914203),(30,21104030033901641366162719680990969896),(31,77077544351026512300564536),(32,64080447974943088368640058),(33,14227832916),(34,72846414748463126317088904),(35,16175079633),(36,8670929080880995778709),(37,1008927826794610844),(38,4523497335070440032137844368801940),(40,13422788680),(41,123159866671304),(42,17046683772),(43,1711491017931202651),(44,129208120131767),(45,1062978720179347546),(46,8302034753247082315976),(47,918840988759589026),(48,999914579554418778),(49,14161354842),(50,999920077112557658),(51,63476924925117814145316101217977851960),(52,1067480119575486633),(53,905323592807555193),(56,999920077649821786),(57,116558635663509),(58,107603031922749034682581113),(59,940923894979771485599757049881),(60,72846488553457119005196471),(61,5152328795947996494558479548481627),(62,873798943896756375),(63,1085494518890537161),(64,15033401440),(65,8302039252998284779719),(67,911158024610637742001180999708),(68,14021128906141946847290),(69,38388006810105460289937467),(70,140202833535157),(71,14295916634),(72,14161297498),(74,881486154422805678806072221786),(75,230905831235675),(76,584378731273521077912344092762),(77,13909417057456738754619),(78,124828306062063227839668280),(79,113813212455002),(80,8892398125847810597032),(81,15436054630),(82,1013430876733251746),(83,1085496715363180634),(84,123709890592858),(85,10201563160),(86,102815008776282),(87,2341919588871580961511657158799860412159978875871289507868),(88,100067035119783),(89,123710025097306),(90,123710024704090),(91,112713566543962),(92,2074217050130496429265561938732442438177611832),(93,12214829110),(95,121510330343514),(96,121510330736730),(97,113813078171738),(99,873801142919979098),(100,999920077649428570),(101,933483565266114276991091564628),(103,117582130107764596110352414),(104,1040445327000658083),(105,195728774234180),(106,8892389111500321022042),(107,1531333830576349204),(108,4464548965035050418249),(110,63478345010720253191795233234640429181),(112,14353287334229856206878),(113,14020534418894224334872),(118,13356284982010359717995),(119,1085496718316347575),(120,1053965472334954589),(124,1144030862041161821),(125,109959484973125),(126,8523323606392395554974),(127,1720444882751283231),(128,1144037464882528349),(129,71032693928100012605423706),(130,15503646889),(133,66528037576777),(135,14021128909443435331767),(136,107597202157079513656524828),(138,933483565266114276991091581019),(139,63478344428853673645668469183896338460),(140,22971509232241996432949276),(141,76775644820422591467184184),(142,314473344153926488061481779255),(143,1013427026294808729),(145,8117540287063461896354),(146,53),(147,129206911950938),(148,7708197100478153718958403124363292),(149,8707921675709484277850),(150,117112149811369),(151,113950630525655312522780763),(152,940942028866962123896289443868),(155,207274049847520),(156,1058472918307373209),(157,38882495052250037041351653977250816056),(158,959373385405898901),(159,14295687321),(161,127005875388591),(162,940942032077155020361177710632),(163,1085498367852109987),(164,8523355144236721316035),(167,8634085099339497635896),(168,15503646883),(169,8670929096824988254372),(170,2576175541247758906286965925511209),(171,959378882964111529),(174,1720444883556589615),(175,70730425426570422969434194),(177,76775423576628529286029368),(180,1603410123626815524),(181,123159530414173),(182,1058452577610719391),(184,1013432525530710106),(186,128657088340052),(193,29017651170518961222033452),(194,107598013939937141179711549),(197,195720250761257),(199,7748752016769568793075018325278748),(203,16107528360),(204,34896808521239541607178085601845539101796335026231),(206,14227824723),(207,945862965659067179826700271712),(208,999914576332693594),(210,23892672709),(213,124),(216,8855473075662380572712),(219,17047617766),(220,140196122140757),(229,8855256894083771007033),(230,127008828203161),(240,2089050),(275,208915598368813),(283,9371765728147974070329),(292,2804179850670448672796),(303,229260322553963),(304,11476992165),(316,1765480878152605755),(328,25503178877),(329,1630431714545844266),(349,1040444775902625945),(366,208915598581837),(368,589327771199949475862355165379),(402,210015244378174),(403,8121098320),(408,954873082366435352),(418,127005875413161),(424,13135613073079688339529),(432,218259165700130),(435,68727597703259),(458,102816485286051),(480,918833841128571028),(501,9371999901034610196536),(507,8265096218102433816648),(514,117110539198617),(515,959382731254735001),(539,8670929096825860694165),(548,229256563744853),(551,1040444775902625950),(554,8892402629447505420493),(578,14295916706),(587,8892375605648435757214),(600,115461271264297046370148446),(606,127008828465333),(632,8670987645269411512482),(641,17114685665),(656,8634085149369223168093),(657,132507192090782),(666,17114652897),(673,129205166956698),(703,68727597654101),(738,216059135492124),(739,217708402933788),(741,222656205258780),(748,12550840484),(755,3416379),(762,3481897),(770,3383607),(773,1144030867007455301),(774,117110270763161),(782,12550840468),(787,9371954916720819519583),(788,3481929),(810,3514721),(816,873797844385079445),(823,3416427),(833,3481969),(835,227055728476210),(847,15705358435),(901,8855473066866287550488),(920,873798943896707223),(953,100066833408057),(975,8633760840166997958697),(980,65289853509024612403929224),(987,12550840474),(1004,3481959),(1021,12282405014),(1025,3383679),(1028,3416405),(1035,3416445),(1041,12550856858),(1042,3449209),(1046,3416421),(1060,959373385405841557),(1065,69827109306430),(1067,3121273),(1076,15772115107),(1077,1711436583582261277),(1080,100617260621977),(1081,8389599324),(1082,195719647174733),(1086,195719647109193),(1088,213310356422684),(1089,23891632196),(1093,208915598680149),(1094,195719647043657),(1096,202317723607113),(1098,12282405028),(1103,23891632164),(1105,8120975396),(1111,16175079628),(1118,12550856874),(1120,68727597662264),(1135,12282405012),(1142,11585127268431583174682),(1143,127005875388585),(1147,12550840490),(1150,208915598680155),(1153,208915598680141),(1158,1720444883153936415),(1165,129205167079597),(1166,132507057873052),(1168,68727597400120),(1172,129206912049330),(1175,1720444882952609847),(1177,1603421121025130564),(1183,8892402629447102578844),(1189,819747501359702073),(1190,117110136520861),(1214,38386272807148185243189276),(1215,23892672548),(1234,1917027),(1235,195718774595620),(1239,14094897809208430526543),(1250,1711436584387567645),(1251,1720444884227678255),(1259,8389599292),(1271,115457101678586854822494238),(1288,10403119255),(1292,72846304040963891955007624),(1321,837759151493054619),(1324,12148162597),(1326,12282405030),(1347,102265051635863),(1366,1085494517682479270),(1373,1008875044128645176),(1380,815246101829664916),(1395,29017651170518961557438492),(1417,102265185853589),(1449,1603410122418716726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438119 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x316000860d00e9 0x3143b580b91181 0x205c1b789210112 0x5c2b88695105a) (w 0x15140d780b98042 0x3fc067806681b7 0x90406288810ed6 0x200c30280890b0a)) (q (w 0xf741ed882d102e 0x15b446086950d26 0x151400b800f08fa 0x19e01081af01b6) (w 0x3c422d887d015d 0x1a4c401810107ee 0x16141208243105a 0x2be2b68695102e))) (q (q (w 0x113a067c60b1265 0x11c02e80b50166 0x274023c001038e 0x23041e780af087a) (w 0x205c0448693001e 0x15b434a882d019e 0xec0338021002e 0x1201dc0671182)) (q (w 0x220c0c28273087a 0xf3c047836f08b6 0x42c3bb405d8002 0x12033c78b0e82) (w 0x5c46083cf034a 0x842b68695105a 0x2d4a04ec001011e 0x55c25e81c70332)))) (q (q (q (w 0x1a5441688c1079e 0x15b434986051006 0x2d4a057c001011e 0x2bc06280b9023a) (w 0x60c17c830107d6 0x2304007809d087a 0x20b440b80890482 0x84490856d0d2a)) (q (w 0x46a04ec36f002e 0x1d9204ec09d0076 0x20b404488c10276 0x1a5440b81631242) (w 0x5c04e80210ada 0x15b404e81150076 0x53a01dc03b1182 0xf4c096800504e6))) (q (q (w 0x14d400088c1079e 0xec0f08017001e 0xd840af409d8042 0x89c44f85c7021a) (w 0x1ca43738777018a 0xf4c1ed882d102e 0x15b446080bd0d2a 0xec0f080171242)) (q (w 0x3c29a809d0042 0xfc00740178076 0x3e00b803b03c2 0x1c8c36e80770491) (w 0x3c0d54017824a 0x22044be80e0801f 0xee04780588043 0xf8c120890d0041))))) (q (q (q (q (w 0x160c2c280f90a42 0x864366403f938a 0x84436640598dce 0x83c38a40778e2a) (w 0x89c0c7409d8dce 0x27140ae890d1206 0x195434a88170e4e 0x1a4c40187610d3a)) (q (w 0x1b0c108870c815f 0x15ac057875e816b 0x84436340af8ed6 0x86436b40b98e22) (w 0x15fc3a540c58de6 0x1f64401801c819f 0x1a5434d8693102e 0x5c200ec7270ad6))) (q (q (w 0x1cc56440b38166 0xcc04f8065005e 0x2cc054802501ca 0x3ac07481a9035a) (w 0x6142c240258002 0x10f404a869f0b06 0x20b440b802506de 0x6bc057856b0d2a)) (q (w 0x94075894a804b 0x960d780af001e 0x1d82017c0eb015d 0x3c0628025003a) (w 0x760d5802f035e 0x97c093879f0dd5 0x15ac34a81c70052 0x86405540258002)))) (q (q (q (w 0x9402c40038006 0x6ac082813f004b 0x1612017c01d001e 0xa5c17c87270116) (w 0x205c18b80c304e2 0x25c3a740338552 0x24401940658892 0x29743fd81410e62)) (q (w 0x40e382bb039a 0xb8402586268067 0x198458982a90186 0x182025c001082a) (w 0x24c3988a870186 0x21c415d81cd0096 0x420a80e7038e 0x294c14886268097))) (q (q (w 0x149c438804b01a2 0x14c07381c70576 0x40d780270032 0x34449f87628033) (w 0x214c00c809104be 0x209440b80650066 0x149c073856b0d2a 0x71c01381cd0576)) (q (w 0x66000802f003a 0x26bc508802b0341 0x24413c87fb062e 0x28402d402b8002) (w 0x17140158325007e 0x19544e28903044e 0x1c9c01488171006 0x15ac34a86930d3a)))))) (q (q (q (q (q (w 0x3c00c815100b2 0x6ac017801d035e 0x247403c40198ed6 0x15ac34a882d00ea) (w 0x71c03f80eb129a 0x400e8019035e 0xae07580188053 0x1f414382a51431)) (q (w 0x3bc02287fb115e 0xa44023402f8002 0x15ac34a8817019e 0x54400a8003005e) (w 0x3c00c81af0056 0x15a00cc029003a 0x844055401d90ae 0x84438940298176))) (q (q (w 0xc24002402b8d92 0x1c3a002c0010616 0x1dcc007402f8422 0x6dc00cc1af0032) (w 0xfe00083450067 0x243420d802100cd 0x22425889c5044e 0x8600c876b1206)) (q (w 0x1ac015c02b001d 0x262023c001007e 0x8c0ab83c1017e 0x8e000806908ce) (w 0x8600c8021033d 0x403684070045 0x6ac0b588728047 0xcc09780228097)))) (q (q (q (w 0x205c34988030042 0x642b58695105a 0xfc023804b0356 0x2010c03f0056) (w 0x2d40074023823e 0x90404d80868067 0x21cc4eb86830486 0xcc0e5856b0d36)) (q (w 0xdbc01182370052 0x8421e8019001e 0x21ac0084047807e 0x1d541408351044e) (w 0x2b9c19340118e86 0x89c02189d70486 0x15ac04d8695102e 0xa0408888ec8087))) (q (q (w 0x24bc4f78739019a 0x172c307821b049e 0x26c02182dd10d6 0x20b40088227138e) (w 0x1a6c31485e7102e 0x1a5440486931006 0x5143b581250ad6 0x15ac34a882d102e)) (q (w 0x4c0d58019001e 0x8421e814b010a 0xcc2008c001008e 0x20b40888281005e) (w 0x1a544eb83e907ce 0x2e4014856b10e6 0x141c1a0402f824a 0x17142a483270c6a))))) (q (q (q (q (w 0xfa41f386830482 0x21cc34d82b313ae 0xcc0e5856b005e 0x4411b80290172) (w 0x8421e803f008e 0x4600c800f0296 0x45a010c8df0001 0x24343b289c7044e)) (q (w 0x84393809d138a 0x1a5440b876b00da 0x3c2b586931006 0x6ac00080190022) (w 0x8640d8402181d6 0xa017c0030e16 0x1ea2012c94b004a 0xe3405282a508a6))) (q (q (w 0x26c00b86c28067 0x21cc4eb83dd07b6 0x17d403a803b0eca 0x1a5434d882d102e) (w 0x237c42480330ad6 0x64017802502a2 0x252c0018015018a 0x4008800f0042)) (q (w 0x1dac09c80dc802f 0x200c34a866f102e 0x15ac3b981b70d26 0x3c00b80190022) (w 0x86437040218356 0x1a5440b80e31116 0x8400180590ad6 0x860088017001e)))) (q (q (q (w 0x15fc065402581d6 0x322019c0190ad6 0x1fec0a18a110166 0x5440488873079e) (w 0x252c01781c70066 0x8401280c50006 0x5c0088019001e 0x83c38740118002)) (q (w 0x86436340178dbe 0x205c08740198dc2 0x2342b58695105a 0x40e388ef035e) (w 0xe42b540218022 0x6ac008802303c2 0x452c88a2804b 0x8c09b856a805f))) (q (q (w 0xd9c03b4023835e 0x3c014801103c2 0x84011802a8067 0x9429a80328047) (w 0x8e01080110046 0x96008801d03c1 0x67434a857f006d 0x440f080410ad6)) (q (w 0x400980230042 0xac29a80248057 0x202015c0230022 0x6aa019c35b01b2) (w 0x15fc05c402b8056 0x8401580290046 0x8600881e1001e 0x3c0f083670139))))))) (q (q (q (q (q (q (w 0x3ac0108011027e 0x8e0d580eb004a 0xc0f0836700b1 0x3c01080230022) (w 0x3c011894b011a 0xe00080110042 0x400180a70f6d 0x21d405e8128801f)) (q (w 0x160c34f89210023 0x20b440b8003043e 0x86092856d0d2a 0x116c016888d0491) (w 0x16141fb80bd0a42 0x3a011c1250b06 0xc10f802300ca 0x1a544128817105a))) (q (q (w 0x444eb40238ad6 0x208c05385830d3e 0x2094416881700ca 0x9c075856b0d2a) (w 0xc202821f00d6 0x8a008c001024a 0xc202801101d6 0x4aa008c1ab0002)) (q (w 0x6dc005c0010016 0x5a2011c0110006 0xfa41f382490302 0x205c01185830b0a) (w 0x87c2b58695105a 0x4c00184050e96 0x1d2c2bf8001024a 0x6e40008003080a)))) (q (q (q (w 0x400184050e96 0x2c01a80a28047 0x4244d3400b80aa 0x2c06b804f03ea) (w 0x1a54416880901a6 0x14407d80110ad6 0x10143a580130046 0xca005c0010006)) (q (w 0x14400581e101d6 0x1014009874b0046 0x22f2005c0010006 0x22443aa4013832e) (w 0x1a6c34187370e9e 0xfdc46040238ad6 0x44c3734017802e 0x160c4d380bd0492))) (q (q (w 0x87c1a889d71116 0x8c00b81250006 0x1a544168809102e 0x1014009806b0ad6) (w 0x4008800b0006 0x150a005c1ab01d6 0x5d40c24011814e 0x87c43a81288027)) (q (w 0x116c2c180bd0006 0x160c2908017824a 0x8e34a882d102e 0x2012c1c90001) (w 0x1bc00040278f6e 0xae09282488053 0x2019c1250231 0x12f4000403582ae))))) (q (q (q (q (w 0xe647b8000806f 0x201dc8950001 0xe54000403f8bb2 0x10e30e80008083) (w 0x2023c4370001 0x124000404b8246 0x13e27880008093 0x2028c05f0001)) (q (w 0x1c0004053827a 0x1560a98000800f 0x202bc12d0001 0x49401e400181da) (w 0x1660928154807b 0x16e012808f0acd 0x10a02fc0590dc1 0xc020803f0092))) (q (q (w 0xc012802e807f 0xa4a017c03f0d3e 0x3d407986870756 0xf6c23b802d0066) (w 0x5dc01c403387ba 0x15fc00781b6807f 0x4c2024c02f0e96 0x205c2c183e907ce)) (q (w 0x15ac4eb8695105a 0x12434f8003043e 0x1d2a024c02f0e96 0xbe01780490372) (w 0xee45e82610075 0x132024c0970dcd 0x29c00880d5008e 0x94494800b011e)))) (q (q (q (w 0x5b401c40118006 0x11542718050808f 0x1ec0188009028e 0x441e783d30ebe) (w 0xec49480470a46 0x252c4608003004a 0x2c01780030076 0x3e067800e8013)) (q (w 0x82004c1b70012 0x2c008c03b1296 0x260018009005e 0xbc00580110005) (w 0x121409080548023 0xc01288691236 0x140c00e4021805e 0x44004802103c2))) (q (q (w 0x247401480428013 0x24233851d000e 0x62c01540078006 0xf6c02487770023) (w 0xa94063402191fa 0x1274556849701fa 0x1743b14029815a 0x9840588029005f)) (q (w 0x20b44eb80270072 0x15ac34a88170b06 0xc00481af0076 0x160c05e8021000e) (w 0x1a54412882d102e 0xc10f856b13ae 0xba010c007035e 0x9e2b58695105a)))))) (q (q (q (q (q (w 0xf6c015818112fd 0x20b440b8583017a 0xc10f856b0d2a 0x205c2c1802713ae) (w 0x1fc2b589d70d2a 0x1e00480070042 0x8c2b5400f801e 0x86003800f13ae)) (q (w 0xac0c0804502d1 0x10f4072801307ce 0x20b4001821f0042 0x1a5440b8583017a) (w 0x5400489d70ad6 0x2c003800f035e 0x1d4c00886e08027 0x6bc009857f07b6))) (q (q (w 0x3c2c189d7017a 0x15ac34a882d102e 0x1e001821f000e 0x24001846700b5) (w 0x94020804e801f 0x46001800908ce 0x252c02c803d0db5 0x2423e87650016)) (q (w 0x5e445e4013800e 0xc0128467009e 0x54009876a802b 0xdbc004800f0022) (w 0x1c40418004801f 0x2dc18a82710292 0x304025805306fe 0x10401a8043006e)))) (q (q (q (w 0x6c001808f004a 0x16004800f000e 0x1d8a008c03b0005 0x1a5440b882d002e) (w 0x444a589210ada 0x16007800b000a 0x19bc2c189a50065 0x1a54349882d102e)) (q (w 0x3c0a580050ad6 0x20b440b802c802b 0xf741ed845b0056 0x230449087910d2a) (w 0x444a580130ada 0xdbc0078005002a 0x160058003043e 0x160c1e7810302d5))) (q (q (w 0xb2007c003007e 0x205c4168011934a 0xaa009c56b0d2a 0x160c05e83e70022) (w 0x15fc031800f0b0a 0x205c001821f0e96 0x142b58695105a 0x3c43480908023)) (q (w 0x142b58695102e 0x17c3aa400f8006 0x3c2bf80190eb6 0x44003800b000a) (w 0xf9c009802a801f 0x161405e8003043e 0x1a5400788170b06 0x43aa40118ad6))))) (q (q (w 0x1c008875b0ea6 0x142b586950cde 0x159a000c003001e 0x160128057006e) (w 0x14d4002894b1575 0x2400f81e10016 0x72001c0030002 0x40f080030a6a)) (q (w 0x681ab0012 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def yy_s2438119 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 128655075131446) (lf 286739) (lf 286739)) (lf 11745452199) (lf 5704933395) (lf 9372026984762365821102)) (node (node (lf 954862087519248530) (lf 138555109113976) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772715033) (lf 1810525) (lf 3449251)) (node (lf 14966595743) (lf 5167980613) (lf 1585320401323032608) (lf 3227973)) (node (lf 127005338443943) (lf 1053962173398221003) (lf 1925227) (lf 3424633))) (node (node (node (lf 630829) (lf 119860189937736) (lf 630829) (lf 630829)) (lf 11879686313) (lf 1531274456545656852) (lf 1085498367650955440)) (node (lf 88520954912905) (lf 102816351084699) (lf 68725718556701) (lf 3244303)) (node (lf 10805813401) (lf 1468216364308684866) (lf 843875) (lf 3211601)) (node (lf 10920724719606218129416) (lf 8707854109071898132676) (lf 139104396091627) (lf 3441023))) (node (node (node (lf 1812127763) (lf 139652204838996) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 136903762026649) (lf 16712007896)) (node (lf 102814874558611) (lf 1499295) (lf 139103053717709) (lf 3309861)) (node (lf 12013854883) (lf 119310502125765) (lf 23891558436) (lf 3490145)) (node (lf 102816082665643) (lf 16040714443) (lf 62129856929839) (lf 139648178307096))) (node (node (node (lf 46731190542357) (lf 131956428636256) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608667668) (lf 12765570287955625001034) (lf 2089087)) (node (lf 10537361557) (lf 5570617411) (lf 140202833862875) (lf 3522869)) (node (lf 98967322140834) (lf 58829979639883) (lf 1071983720075411622) (lf 3162479)) (node (lf 4094009381) (lf 123709085573325) (lf 132507192090831) (lf 109963242962996)))) (node (node (node (node (lf 1597587) (lf 109963645616186) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 14295916739) (lf 202317723713584)) (node (lf 1252017190694215698) (lf 66524279119913) (lf 53332555816989) (lf 3383707)) (node (lf 1302679) (lf 112713432342723) (lf 123710025113761) (lf 3293511)) (node (lf 127005875364007) (lf 6241787981) (lf 1630361895557480490) (lf 3187075))) (node (node (node (lf 1679533) (lf 131954818023496) (lf 1679533) (lf 1679533)) (lf 1080961229026328744) (lf 121510330671253) (lf 679987)) (node (lf 720660063086346376) (lf 68723570860085) (lf 139103322218715) (lf 3227925)) (node (lf 1008894837821505688) (lf 127007486189767) (lf 7181492323) (lf 3473749)) (node (lf 97318121808009) (lf 6376005711) (lf 139104127639725) (lf 98966247473176))) (node (node (node (lf 12013707411) (lf 1917034) (lf 12013707411) (lf 12013707411)) (lf 12282388643) (lf 136903761928345) (lf 16712007896)) (node (lf 120409073901723) (lf 12550856879) (lf 9298167940976811344028) (lf 3408169)) (node (lf 2751766563) (lf 128107132035269) (lf 1612349146651181126) (lf 3424613)) (node (lf 129205167038635) (lf 8781650092566125297862) (lf 69826572574799) (lf 109962437656616))) (node (node (node (lf 10182981046451145187346) (lf 128658296356966) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 99517749035156) (lf 122610379350227) (lf 210015244632158)) (node (lf 14832345237) (lf 14161584323) (lf 140202699612367) (lf 3473719)) (node (lf 56627600613411) (lf 113813212455107) (lf 136904835915977) (lf 3408241)) (node (lf 11879686309) (lf 132506252353743) (lf 132507192058031) (lf 126455917625396)))) (node (node (node (node (lf 40134926082057) (lf 126456320278586) (lf 40134926082057) (lf 40134926082057)) (lf 62125695672361) (lf 981901281160872082) (lf 132507192107185)) (node (lf 100066162573463) (lf 1531963) (lf 68725718605901) (lf 3178765)) (node (lf 53328528793625) (lf 954875284611965122) (lf 123709622460577) (lf 3457353)) (node (lf 1384489) (lf 14832738507) (lf 131407411962059) (lf 3416479))) (node (node (node (lf 148439304618014) (lf 1736788) (lf 148439304618014) (lf 148439304618014)) (lf 3557187619) (lf 972894631594852500) (lf 1728691)) (node (lf 972865490711117960) (lf 68723570810909) (lf 121510733455517) (lf 3195163)) (node (lf 3422855203) (lf 126457663250626) (lf 15772475619) (lf 3195229)) (node (lf 1044928033423917192) (lf 6375989319) (lf 1135039063399415980) (lf 116558433779736))) (node (node (node (lf 14161240211) (lf 2080894) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 1117012018828214424) (lf 25502392380)) (node (lf 1286173) (lf 17114292383) (lf 69825498701915) (lf 3309867)) (node (lf 3557105701) (lf 8560262142083443769540) (lf 131407277777063) (lf 3408231)) (node (lf 129205167022243) (lf 62128917192783) (lf 61030076833839) (lf 123156577386536))) (node (node (node (lf 99516339626131) (lf 139653412798566) (lf 99516339626131) (lf 99516339626131)) (lf 1396146674501828646) (lf 121510733373595) (lf 3162371)) (node (lf 2214846487) (lf 15235342531) (lf 1144037465621479582) (lf 3391803)) (node (lf 56628540137507) (lf 129206375243971) (lf 136905372803241) (lf 3359091)) (node (lf 1433647) (lf 132506252353737) (lf 131407411994831) (lf 138550545711156)))) (node (node (node (node (lf 110512261243017) (lf 138550948364346) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849709) (lf 51132995510293) (lf 1085498367919587536)) (node (lf 10330428900450345598984) (lf 1414162721943142426) (lf 53332555767837) (lf 3293453)) (node (lf 10805829789) (lf 116561924391109) (lf 1013431976714698912) (lf 3260747)) (node (lf 31338833158153) (lf 15906513101) (lf 1071986469458690218) (lf 3539325))) (node (node (node (lf 13825851550) (lf 128657088397396) (lf 13825851550) (lf 13825851550)) (lf 3691405331) (lf 136904298930389) (lf 25233924152)) (node (lf 50031738707987) (lf 1532079) (lf 139103322218709) (lf 3211553)) (node (lf 11208532131) (lf 1477220814650114056) (lf 15772442787) (lf 3375457)) (node (lf 58827831894059) (lf 14966989007) (lf 1957999) (lf 126454038577176))) (node (node (node (lf 46730922074131) (lf 138553095848026) (lf 46730922074131) (lf 46730922074131)) (lf 11363464596172608782372) (lf 52233044189259) (lf 2072812)) (node (lf 4093878293) (lf 1597507) (lf 69825364451407) (lf 3391797)) (node (lf 99517145063587) (lf 8560262142083443769480) (lf 1071984270166999238) (lf 3391851)) (node (lf 3288703019) (lf 12396644407632502292552) (lf 69826438291503) (lf 138549740404776))) (node (node (node (lf 117110136316053) (lf 139653681234026) (lf 117110136316053) (lf 117110136316053)) (lf 100617260679318) (lf 999920078253867162) (lf 3227907)) (node (lf 6375596055) (lf 4899512387) (lf 53332690051153) (lf 3277117)) (node (lf 96218610196643) (lf 129207314800843) (lf 1117024664621465768) (lf 3506547)) (node (lf 7449468971) (lf 1080987069898653896) (lf 140203773452495) (lf 116560447045686))))) (node (node (node (node (node (lf 548899) (lf 131953610063926) (lf 548899) (lf 548899)) (lf 1433771) (lf 6107586627) (lf 9372026984762097385646)) (node (node (lf 954862087519273109) (lf 139654620758136) (lf 954862087519273109) (lf 954862087519273109)) (lf 66524279136297) (lf 53332555817045) (lf 3482023)) (node (lf 10671579287) (lf 5704851525) (lf 123710025212113) (lf 3342661)) (node (lf 127005875314855) (lf 1679437) (lf 61030076801067) (lf 3449251))) (node (node (node (lf 147339658756124) (lf 123158724870216) (lf 147339658756124) (lf 147339658756124)) (lf 132503030833321) (lf 121510599237829) (lf 1085497268139327664)) (node (lf 119307817394325) (lf 102816283967642) (lf 105180088500219139439820828) (lf 3260687)) (node (lf 123705863938201) (lf 1468229558850871362) (lf 876643) (lf 3375445)) (node (lf 97318121824421) (lf 1695823) (lf 132507057873101) (lf 3473791))) (node (node (node (lf 5570224147) (lf 1785946) (lf 5570224147) (lf 5570224147)) (lf 12148170915) (lf 136904298930377) (lf 2040040)) (node (lf 120407060603027) (lf 2089143) (lf 139103053717661) (lf 3211559)) (node (lf 15235113123) (lf 128106595147973) (lf 195719646969892) (lf 3514795)) (node (lf 129204361732267) (lf 14966972615) (lf 69826572574823) (lf 98967321215016))) (node (node (node (lf 46732801155093) (lf 136354475212896) (lf 46732801155093) (lf 46732801155093)) (lf 99517816152213) (lf 12765570287955625000986) (lf 210015244632158)) (node (lf 14832345243) (lf 6644392003) (lf 123710025195679) (lf 3359031)) (node (lf 98967590576290) (lf 58829979607107) (lf 136905372803303) (lf 3285391)) (node (lf 11879686315) (lf 132505178595533) (lf 132507192090799) (lf 116560312827956)))) (node (node (node (node (lf 1597603) (lf 116560715481146) (lf 1597603) (lf 1597603)) (lf 1958063) (lf 14295916691) (lf 1657386792661942320)) (node (lf 100615582834835) (lf 66524279119897) (lf 51133398294605) (lf 3178761)) (node (lf 14966579351) (lf 117111478853827) (lf 123709890961617) (lf 3342663)) (node (lf 819750800968704162) (lf 6241755205) (lf 131407546245323) (lf 3219847))) (node (node (node (lf 13691617436) (lf 136352864600136) (lf 13691617436) (lf 13691617436)) (lf 1466419) (lf 990910679573217476) (lf 203416228479026)) (node (lf 972865490711134356) (lf 68723570860077) (lf 123709890977949) (lf 3211543)) (node (lf 1335331) (lf 127007486173379) (lf 6913024035) (lf 3490133)) (node (lf 128104984289445) (lf 7449747535) (lf 139104396091597) (lf 100065759117336))) (node (node (node (lf 10403111059) (lf 1966192) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 1117015867454554312) (lf 16712007896)) (node (lf 120409073868947) (lf 12550856863) (lf 9298154428528259072156) (lf 3457321)) (node (lf 3557072931) (lf 128107668906181) (lf 1612349146651181094) (lf 3457381)) (node (lf 102816082649251) (lf 1712209) (lf 69826572574767) (lf 116559507521576))) (node (node (node (lf 10182981059645553156114) (lf 131956831289446) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 99517749035156) (lf 122610379350219) (lf 210015244632158)) (node (lf 990879889489084564) (lf 15235326147) (lf 140202699612319) (lf 3211577)) (node (lf 56628003282983) (lf 120410416455883) (lf 136904835915945) (lf 3441009)) (node (lf 15906250925) (lf 123709085556937) (lf 140203907735759) (lf 128654940913716)))) (node (node (node (node (lf 145138219417609) (lf 128655343566906) (lf 145138219417609) (lf 145138219417609)) (lf 1369121227842879528) (lf 1744981) (lf 132507192074449)) (node (lf 100066162565266) (lf 1414163272303001642) (lf 68725718605853) (lf 3195149)) (node (lf 53328528777241) (lf 112163609419970) (lf 1013431976714764496) (lf 3490121)) (node (lf 26940786663461) (lf 15906480331) (lf 131407411962027) (lf 3441021))) (node (node (node (lf 1433759) (lf 119860995244116) (lf 1433759) (lf 1433759)) (lf 3557187603) (lf 990909030104334484) (lf 15168323762)) (node (lf 1269787) (lf 11658617006051033448476) (lf 139103053766861) (lf 3277083)) (node (lf 2886000675) (lf 1646665) (lf 15504007363) (lf 3277149)) (node (lf 1044931881915957384) (lf 7449862223) (lf 1080994218401956012) (lf 1245208))) (node (node (node (lf 7748434236364146507923) (lf 123159932829786) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661834789) (lf 1117015867454455960) (lf 208915598639164)) (node (lf 1946378261) (lf 1144016572148727966) (lf 53332690034719) (lf 3178801)) (node (lf 3557138469) (lf 7969930299079227113608) (lf 128108608413863) (lf 3424615)) (node (lf 837765199746654370) (lf 53331750395977) (lf 69826438324303) (lf 126455112319016))) (node (node (node (lf 117108525670547) (lf 131957099724906) (lf 117108525670547) (lf 117108525670547)) (lf 1396146674501828630) (lf 122610245066907) (lf 3187075)) (node (lf 6375612447) (lf 8338874188302428700867) (lf 1144037465621381278) (lf 3440955)) (node (lf 10846928735012546469922) (lf 129207314784459) (lf 132506789159081) (lf 3391859)) (node (lf 3288719403) (lf 1008921229322191048) (lf 131407411994799) (lf 139650057355316)))) (node (node (node (node (lf 11275534473) (lf 139650460008506) (lf 11275534473) (lf 11275534473)) (lf 11879702697) (lf 1531274456545771588) (lf 1085498367919587504)) (node (lf 10330428900450345582600) (lf 12550824107) (lf 68725987057741) (lf 3326221)) (node (lf 10805829785) (lf 1630279) (lf 1013431976446263456) (lf 3293515)) (node (lf 10920724719606218145828) (lf 14832738501) (lf 1071986469458493610) (lf 3359103))) (node (node (node (lf 1204243) (lf 131955623329876) (lf 1204243) (lf 1204243)) (lf 3959840803) (lf 123709622493337) (lf 25233924152)) (node (lf 10404224882845128286226) (lf 1532063) (lf 123709890928797) (lf 3277089)) (node (lf 11476967587) (lf 1477224663142154248) (lf 1053968771877191842) (lf 3408225)) (node (lf 58827831861283) (lf 16040730831) (lf 62129856929895) (lf 128653061865496))) (node (node (node (lf 46731190509587) (lf 139652607492186) (lf 46731190509587) (lf 46731190509587)) (lf 11363464596172608782356) (lf 51133398278219) (lf 2072796)) (node (lf 6241361941) (lf 4765294659) (lf 69825364451359) (lf 3424565)) (node (lf 99517413499043) (lf 8560262142083443753096) (lf 1071984270166999206) (lf 3441003)) (node (lf 4094009387) (lf 12396716465226540220488) (lf 110620845065368920025317422) (lf 139649252048936))) (node (node (node (lf 117110136348821) (lf 136355548954736) (lf 117110136348821) (lf 117110136348821)) (lf 31339772813353) (lf 999920078253801626) (lf 3326211)) (node (lf 10551960966121102983190) (lf 46734412128323) (lf 1585320401457348688) (lf 3350935)) (node (lf 100616656707747) (lf 129207314768067) (lf 1080992019110232232) (lf 3252619)) (node (lf 7449468967) (lf 1728595) (lf 9372026984762366017742) (lf 1490998))))) (node (node (node (node (node (lf 141841429446674) (lf 138550679928886) (lf 141841429446674) (lf 141841429446674)) (lf 16040452267) (lf 6107586579) (lf 1974385)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 66524279136281) (lf 53332555817037) (lf 3514795)) (node (lf 1302683) (lf 5704884293) (lf 123710025179345) (lf 3211591)) (node (lf 127005338427555) (lf 5167996997) (lf 1630363545429098570) (lf 3473785))) (node (node (node (lf 1417373) (lf 126457259802696) (lf 1417373) (lf 1417373)) (lf 16174686381) (lf 121510599237781) (lf 811091)) (node (lf 119307280490633) (lf 33539064504365) (lf 123709890978005) (lf 3293455)) (node (lf 15100813469) (lf 113812943986883) (lf 811075) (lf 3391829)) (node (lf 92919941079177) (lf 5436465227) (lf 132507057873069) (lf 3506559))) (node (node (node (lf 10134659219) (lf 1835104) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 123709622395033) (lf 2040024)) (node (lf 120409073885339) (lf 2089135) (lf 9298167940976811344076) (lf 3227943)) (node (lf 8338730055520019054755) (lf 114912455614601) (lf 23891312676) (lf 3375461)) (node (lf 102815948431523) (lf 16040714439) (lf 62129856897103) (lf 100066832859176))) (node (node (node (lf 46732801187861) (lf 138553498501216) (lf 46732801187861) (lf 46732801187861)) (lf 12148162724) (lf 12765570287955624935450) (lf 25636626542)) (node (lf 10805813397) (lf 13356277955) (lf 140202833862863) (lf 3408183)) (node (lf 98967590600869) (lf 12175256455500821782594) (lf 132506789404873) (lf 3309935)) (node (lf 11611234469) (lf 123709085573321) (lf 140203907735783) (lf 1474612)))) (node (node (node (node (lf 13020446866) (lf 1523770) (lf 13020446866) (lf 13020446866)) (lf 1450033) (lf 14698569923) (lf 202317723467824)) (node (lf 100615985504407) (lf 66524279021593) (lf 68725718605909) (lf 3211529)) (node (lf 1826975) (lf 117111747289283) (lf 123709890961569) (lf 3408201)) (node (lf 1035923583082487970) (lf 14027432139) (lf 130307900334251) (lf 3375485))) (node (node (node (lf 385055) (lf 138551887888456) (lf 385055) (lf 385055)) (lf 3691421747) (lf 8117540287063797563540) (lf 1859795)) (node (lf 972861642219094152) (lf 68723570860061) (lf 121510733455565) (lf 3227927)) (node (lf 2617548835) (lf 113263121064130) (lf 7181459523) (lf 3359067)) (node (lf 792726454291169416) (lf 5302214727) (lf 139104396091565) (lf 102264782405656))) (node (node (node (lf 14161207443) (lf 2031736) (lf 14161207443) (lf 14161207443)) (lf 12550824099) (lf 1008925627771322520) (lf 2072701)) (node (lf 837756402579759250) (lf 17114292407) (lf 9298167940976408625308) (lf 3162411)) (node (lf 29140078370853) (lf 128106595131529) (lf 1612345298024710182) (lf 3506533)) (node (lf 129204361715875) (lf 53331750412361) (lf 69826438324327) (lf 1376296))) (node (node (node (lf 86321931657363) (lf 136354877866086) (lf 86321931657363) (lf 86321931657363)) (lf 12148048020) (lf 122610379350171) (lf 17114718431)) (node (lf 1302559) (lf 13624729795) (lf 1144037465621479630) (lf 3309881)) (node (lf 56628540153895) (lf 129206509478091) (lf 128108608430249) (lf 3457393)) (node (lf 15906218149) (lf 132505178579145) (lf 140203907735727) (lf 131953475846196)))) (node (node (node (node (lf 145140366901257) (lf 131953878499386) (lf 145140366901257) (lf 145140366901257)) (lf 1369155862660497452) (lf 51132995625029) (lf 132507057856721)) (node (lf 1253401) (lf 1414163272303001626) (lf 53332555767885) (lf 3244301)) (node (lf 1297054836638056472) (lf 116561655931074) (lf 8302034753247350751392) (lf 3162443)) (node (lf 31338833174565) (lf 14027432133) (lf 129207851638955) (lf 3473789))) (node (node (node (lf 1695903) (lf 123159530176596) (lf 1695903) (lf 1695903)) (lf 3959873587) (lf 990910679573102740) (lf 2039929)) (node (lf 50031738724379) (lf 11658900734477227884572) (lf 139103053766813) (lf 3440927)) (node (lf 3422871587) (lf 44535120437257) (lf 15504007331) (lf 3277151)) (node (lf 1044931881915941000) (lf 14027448523) (lf 1135037413930401964) (lf 119856968712216))) (node (node (node (lf 1220629) (lf 126458467762266) (lf 1220629) (lf 1220629)) (lf 29140480991253) (lf 1794139) (lf 208915598639164)) (node (lf 4093878299) (lf 1450145) (lf 69825498701903) (lf 3211569)) (node (lf 10773132750418941878306) (lf 8560226109437932765320) (lf 131407143526599) (lf 3457383)) (node (lf 1053937981860438178) (lf 62128917192781) (lf 69826438324271) (lf 128654135607336))) (node (node (node (lf 117110136283283) (lf 136355146301546) (lf 117110136283283) (lf 117110136283283)) (lf 11437233557518980268054) (lf 120410684874907) (lf 3195139)) (node (lf 2080595991) (lf 1613893) (lf 1144036915530023070) (lf 3178813)) (node (lf 10847144907794660253730) (lf 120410416439491) (lf 136904835670185) (lf 3424627)) (node (lf 3288719399) (lf 1080978823360118984) (lf 140203773485263) (lf 102266795671606)))) (node (node (node (node (lf 13423018121) (lf 116561655005256) (lf 13423018121) (lf 13423018121)) (lf 132503030849705) (lf 1531274456545771540) (lf 8892402629997261095088)) (node (lf 88520954929301) (lf 12550824091) (lf 68725987057693) (lf 3162383)) (node (lf 123705863954585) (lf 56629748359235) (lf 1013430876934635680) (lf 3342667)) (node (lf 10920724715757726105608) (lf 15906480325) (lf 1062978719843958954) (lf 3383707))) (node (node (node (lf 1543675923) (lf 136353669906516) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 136903762026697) (lf 25233924152)) (node (lf 10404368998033204142098) (lf 2089147) (lf 139103322218701) (lf 3195173)) (node (lf 15235063971) (lf 1477224663142137864) (lf 6644342821) (lf 3440993)) (node (lf 10994520702001000833058) (lf 13893198023) (lf 69826572574827) (lf 131951596797976))) (node (node (node (lf 46732801122323) (lf 126458870415456) (lf 46732801122323) (lf 46732801122323)) (lf 11363446580124630417428) (lf 51133398278171) (lf 16980476124)) (node (lf 6241624093) (lf 5033730115) (lf 12913153249393756454942) (lf 3473717)) (node (lf 99517413531813) (lf 1663051) (lf 1044962122311188646) (lf 3457387)) (node (lf 3288703013) (lf 12396716473473078771788) (lf 132507192090855) (lf 100067638165556))) (node (node (node (lf 810733705035423890) (lf 138554572243056) (lf 810733705035423890) (lf 810733705035423890)) (lf 31339772813337) (lf 990912328639266970) (lf 3350935)) (node (lf 10805829787) (lf 5704818755) (lf 1585320401457348640) (lf 3178821)) (node (lf 127004935774371) (lf 981897982156300482) (lf 1117020816129196200) (lf 3375481)) (node (lf 11879702695) (lf 6107603027) (lf 9372026984762366017710) (lf 123157516910646))))) (node (node (node (node (node (lf 1335443) (lf 139650191573046) (lf 1335443) (lf 1335443)) (lf 1433767) (lf 14698586323) (lf 202317723713616)) (node (lf 30238650343447) (lf 31339638497305) (lf 68725987057755) (lf 3547567)) (node (lf 14966579355) (lf 11953868503918762827842) (lf 123710025179297) (lf 3227975)) (node (lf 127005875298467) (lf 5436448837) (lf 1630363545429098538) (lf 3506553))) (node (node (node (lf 1679517) (lf 128656283091016) (lf 1679517) (lf 1679517)) (lf 16174686377) (lf 119311307415701) (lf 811059)) (node (lf 119307817394313) (lf 33539064504349) (lf 123709890977997) (lf 3326223)) (node (lf 15100813465) (lf 127007083520195) (lf 811043) (lf 3424597)) (node (lf 128104447402149) (lf 5436465223) (lf 139104127639757) (lf 92369177608216))) (node (node (node (lf 10403094675) (lf 1884262) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 136904298930329) (lf 16712007896)) (node (lf 120407194820755) (lf 2089119) (lf 8265136760400524181660) (lf 3309863)) (node (lf 1351717) (lf 128107668906183) (lf 1892455) (lf 3391845)) (node (lf 129204227498147) (lf 16040845519) (lf 62129856897071) (lf 102265856147496))) (node (node (node (lf 10182836931263069331474) (lf 139653010145376) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12148162708) (lf 12765570287405265141786) (lf 25636626526)) (node (lf 14832378013) (lf 13624713411) (lf 140202833862815) (lf 3424567)) (node (lf 1368103) (lf 12175328513094859710530) (lf 132506789404841) (lf 3375473)) (node (lf 15906218155) (lf 132505178595529) (lf 132507192058063) (lf 123157382692916)))) (node (node (node (node (lf 1122313) (lf 123157785346106) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 14698569875) (lf 132507192107241)) (node (lf 86871620378770) (lf 11511025036863824265240) (lf 51133398294557) (lf 3293449)) (node (lf 1318945) (lf 117111747322053) (lf 123709890896033) (lf 3424585)) (node (lf 1035927981531652258) (lf 13758980293) (lf 130307900137643) (lf 3391869))) (node (node (node (lf 647199) (lf 139651399532616) (lf 647199) (lf 647199)) (lf 3959857203) (lf 990910679573217428) (lf 1859763)) (node (lf 972865490711134344) (lf 68723570810925) (lf 139103053766869) (lf 3490073)) (node (lf 2885984291) (lf 126457260597442) (lf 7181459491) (lf 3391835)) (node (lf 1044931881915957412) (lf 7449731147) (lf 1135039063399416012) (lf 109961363914776))) (node (node (node (lf 12013756563) (lf 2064508) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 1117015867454554264) (lf 25502392412)) (node (lf 981871590655615122) (lf 17114292399) (lf 1826911) (lf 3195179)) (node (lf 3020234789) (lf 128107668971721) (lf 131407277777095) (lf 3359079)) (node (lf 129205167055019) (lf 62127843434569) (lf 61030076833871) (lf 119858042454056))) (node (node (node (lf 99516071190675) (lf 138553901154406) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 121510733439131) (lf 17114710238)) (node (lf 2214846491) (lf 14161600707) (lf 1008928926708908190) (lf 3359035)) (node (lf 56628003266595) (lf 120410282221763) (lf 136905372803273) (lf 3482023)) (node (lf 1062946280693907620) (lf 132506252353741) (lf 140203773485287) (lf 136351522422836)))) (node (node (node (node (lf 145140367032329) (lf 136351925076026) (lf 145140367032329) (lf 145140367032329)) (lf 1369155862660481064) (lf 46734814781461) (lf 132507057856689)) (node (lf 10330428896601853558792) (lf 1414163272302936090) (lf 68725987057749) (lf 3260685)) (node (lf 1297089471455674396) (lf 116561924366530) (lf 1013431976714764448) (lf 3195211)) (node (lf 31339370061861) (lf 14832771277) (lf 1071986469458690250) (lf 3506557))) (node (node (node (lf 1695919) (lf 126458065109076) (lf 1695919) (lf 1695919)) (lf 3691405347) (lf 123709622493385) (lf 3080313)) (node (lf 50031738740763) (lf 1532087) (lf 123709890928845) (lf 3178785)) (node (lf 6644129827) (lf 1477224663142154308) (lf 15772442819) (lf 3318163)) (node (lf 58827831877675) (lf 14027448519) (lf 1135039063399170220) (lf 123155503644696))) (node (node (node (lf 29138736029715) (lf 136354072559706) (lf 29138736029715) (lf 29138736029715)) (lf 33538930286629) (lf 52233044189267) (lf 16980476124)) (node (lf 4093911069) (lf 1441952) (lf 69825498701855) (lf 3309873)) (node (lf 95119098552483) (lf 8560262138234951729288) (lf 131407143297191) (lf 3359083)) (node (lf 1417261) (lf 62128917192777) (lf 69826438291535) (lf 131952670539816))) (node (node (node (lf 99516339658901) (lf 138554169589866) (lf 99516339658901) (lf 99516339658901)) (lf 12282290327) (lf 999920078253867210) (lf 3219847)) (node (lf 6375596059) (lf 46734143692867) (lf 1843297) (lf 3195197)) (node (lf 10847144912193109418018) (lf 129206509461699) (lf 1117024664621465800) (lf 3473779)) (node (lf 7449485359) (lf 1080987069898670284) (lf 140203773485231) (lf 109963377180726)))) (node (node (node (node (lf 13423149193) (lf 1638472) (lf 13423149193) (lf 13423149193)) (lf 16174686383) (lf 1531270608053633044) (lf 1085498367919390896)) (node (lf 119307280507029) (lf 12550758555) (lf 68725718556749) (lf 3211535)) (node (lf 15100813471) (lf 56630151028807) (lf 1859683) (lf 3178833)) (node (lf 10920724719606218145800) (lf 15906611405) (lf 1071985919098699946) (lf 3408255))) (node (node (node (lf 1812111379) (lf 138552693194836) (lf 1812111379) (lf 1812111379)) (lf 12282405043) (lf 119311307448473) (lf 25233924152)) (node (lf 120407194837147) (lf 1499311) (lf 139103322218653) (lf 3227941)) (node (lf 11476983971) (lf 114912455614661) (lf 23891558468) (lf 3473761)) (node (lf 10994736874783114616866) (lf 14966972619) (lf 62129856929871) (lf 138548666662936))) (node (node (node (lf 29139004497941) (lf 128657893703776) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 52232909905995) (lf 16980476124)) (node (lf 10805813403) (lf 5570601027) (lf 123710025195727) (lf 3506485)) (node (lf 94569275629730) (lf 58829979623499) (lf 1071984270166769830) (lf 3506539)) (node (lf 4094042157) (lf 114912858317001) (lf 140203907735787) (lf 102266661453876))) (node (node (node (lf 954848893111279762) (lf 139654083887216) (lf 954848893111279762) (lf 954848893111279762)) (lf 66524279136309) (lf 999919527894007962) (lf 3416479)) (node (lf 1319071) (lf 46734412161093) (lf 1585320401457250336) (lf 3195205)) (node (lf 100617059377319) (lf 1053955576194228418) (lf 1117024664621220008) (lf 3408249)) (node (lf 1450159) (lf 5704933443) (lf 8855513644349823500462) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1572443c15904d1 0xb9c2cb48898306 0x1e743be488b85d6 0x223631586390ee2) (w 0x193c447c6810f25 0x224e34f80309123 0xc433a878b0d3d 0xdd41794895800a)) (q (w 0x22661818822912f 0x11da444c62f1111 0xaa44dc37909d2 0x18da44ec5a90b4e) (w 0x1b8a44fc6890efa 0x1e2434846e38f3a 0x14450c0230ce2 0x229602e80651147))) (q (q (w 0x229e29b837b0b39 0x174338c6710009 0x16ec2a548a98ce6 0x1a4e33b86929157) (w 0x1a7e34f88ad8046 0x22be126824f0019 0x32458c4b30055 0x22d620788b3881a)) (q (w 0x228600281531141 0x20d245bc5310c65 0x5b413848999132 0x22ee341874a9173) (w 0x32c23c48bd8a7e 0x23063b78754917f 0x18c3f348c38dd2 0x1e443bf48c58f6e)))) (q (q (q (w 0x19ba464c747118f 0xe4c32b48cb8bd6 0x233e1058038919b 0x1e34468c79d0ead) (w 0x2356291858491a7 0xe246bc5dd0b3d 0x7442cf48d98bce 0x23761e288ce91b7)) (q (w 0x237e38a87890df9 0x120dec1f30379 0x7ce33b86750a4a 0x18aa33bc3911199) (w 0x1d421748cd87fa 0x238e290854091c3 0x1d3a472c3030a85 0xaa412c48e78f3a))) (q (q (w 0x158c32048e9845e 0x23b611f827891d7 0x18f4463c8c70db1 0x1c1e3bd870691df) (w 0x1e1431f48f18d42 0x1a1438948f38d06 0x23ce47986ca8e27 0x23d6344877d0c7d)) (q (w 0x1b12377c6890ddd 0x1e0c3b546c58ef6 0x239c3be476b8f02 0x1e743cd48f78a92) (w 0x199447dc77d11f3 0x23fe2e1863f11fb 0x1c92480c8bb0db9 0x1d0c36f49038f22))))) (q (q (q (q (w 0x1dbc39446df8e56 0x241620f874b8e96 0x107c342c6850e55 0x242647d863a920f) (w 0x1b82485c77f0c75 0x129423c46878d0e 0x23be47782588dc3 0xb5a370c4070dc1)) (q (w 0x23cc0ce490d844e 0x243e268866691e7 0x1e3a488c67f0ea1 0x24563bf89138f22) (w 0x190a48bc63f0ca6 0xc3421549198ad6 0x1b2e34186ca9237 0x1e6c34487670c11))) (q (q (w 0x1ac63c586b0923b 0x247e33383b30cc9 0x248634087810c71 0x1902491c6810f01) (w 0x1d0c35749258ade 0xaa493c7870d5f 0x1e443a349298b5a 0x198a386c70d1257)) (q (w 0x1e4436c492d9212 0xeae1d586628db3 0xe239ec6810e79 0x60c476492f840e) (w 0x227e44f879a9263 0x17e433749338cca 0x24de0c1855a926b 0x24e629085c30a95)))) (q (q (q (w 0x152249dc5210a99 0x24fe2e1893d8a42 0x1b6a4a0c88f0e4d 0x16ac4944943911e) (w 0x251648288e48b57 0x1e6c34487450a85 0x23e43a249478cca 0x252e2eb86629293)) (q (w 0x9724a6c3d70679 0x1e4c327494f845a 0x1c36386833c92a3 0xa524a9c0cb08fd) (w 0x19f435349558552 0x904132467d8062 0xea61d483aa8d4f 0xe821d5c78b0ded))) (q (q (w 0x239c3a243e187c2 0x255e2ef866e8def 0x193c4acc8f90f19 0x25760b3827892b7) (w 0x170c344879b0cd5 0x240c3bf495f8e8a 0x258e0b3856092c3 0x1c424b2c127015d)) (q (w 0x248c31b47118ede 0x25a644f866692cf 0x19fc4b5c77f0c6d 0x25be20f872512db) (w 0x8840da497187f6 0x25d6464863692e7 0x24a6073839f1251 0x23624bbc5b90cc5)))))) (q (q (q (q (q (w 0x189447248d98bd2 0x25ee194855892f3 0x18aa4bec4450a35 0x1d5c3b8858508be) (w 0x1d5e32a878d0d12 0x196c458c4b51161 0x18824bfc6590b5a 0xe6c18b49818bd2)) (q (w 0x207c22188449307 0xc461cd8310930b 0xe7c01584bf0b69 0x26260c2855a930f) (w 0x60c0d9498b8bd2 0x196426185aa931b 0x101c23c498f8cb6 0xb9c1c783169323))) (q (q (w 0x1c563c487149327 0x176c35287370ec9 0x1d2c20d47658062 0x1e3a4cbc53f132b) (w 0x2666327896d92da 0x14fc4cdc8910e91 0x10724cfc303133b 0x19c24d0c7870d0a)) (q (w 0x25d429f46718ce6 0x268e181853e8ce7 0x18ea4d2c8910f01 0x1a4401149a78516) (w 0x1a7e34f80308d23 0x14fa33ac78b0ce9 0xc1429f49a98a46 0x193a4d6c5231357)))) (q (q (q (w 0xc0429f49af892e 0x26ce2e6854a9363 0x181a4dac3d70c19 0x8fc13249b787ae) (w 0x223e44787489373 0x64c30449bb8caa 0x2536181894c8327 0x1e4c34087490a81)) (q (w 0x26fe2e68548937b 0x1e6c34487450a81 0x270e29d86329383 0x27164d183031209) (w 0x15024e3c37f08fd 0x1d1c2a049c98a46 0x1d1e31d877f0cfe 0x27062de89c10cc5))) (q (q (w 0x15824e5c4a90cb5 0x25d42a049cd830e 0x27462dc866e939f 0x103c06649d3899e) (w 0x275e2de866293ab 0x106a4ecc13d0c65 0x54412e49db8606 0x277e0a8826093bb)) (q (w 0xd5239ec73d0f01 0x14ea3c0c2f105d6 0x18aa29dc0070012 0x152a344c6890ee2) (w 0x165a3b8c52102e2 0x268431e49e18a62 0x106a4f1c0631343 0x240447249e58d0a))))) (q (q (q (q (w 0x1d4a4f3c15104b2 0x27ae3d089e98f06 0x1dca373c7830dcd 0x2446315854b1222) (w 0x9724f6c3d709f5 0x1cf431b49ef80c6 0x23c4018473d93da 0x19fc39289da91e3)) (q (w 0x1a043d086628e4b 0x227c33146818ea6 0x27c617a83528ea7 0x18ca4f9c15111c5) (w 0xbd4218453b8a76 0x27de03a826a93eb 0x1db4341873f09f5 0x1cfe02a89f48d07))) (q (q (w 0x152246dc53911b5 0x1cea4fac5bb0a52 0x170c3a949f99226 0x2486490879293f7) (w 0x18e24fec2a9122d 0x256433149ff934a 0x1e40584a018c9e 0x1e6c3ce87669407)) (q (w 0x1e3c32747678c0e 0xaa4329467f8cfe 0x229c150847e8f37 0x14fa150c63106f6) (w 0x32c4e34a0585ea 0x1d0c3a049c78012 0x1dbc3aa85488e83 0x23de47b86368eab)))) (q (q (q (w 0x1dfa350c6a10061 0x1042392c6370e4a 0x106a208c0070016 0x1db24b0c63712c2) (w 0x16e4332476d8ede 0x28260be855a940f 0x199a505c4811331 0x1d3a506c93f13d6)) (q (w 0x14844d1474f91ea 0x283e2f7866e91eb 0x99a508c04f0199 0x1e0c3874a1380ea) (w 0x1d563aa87a28e1f 0x193a3a4c7830e91 0x91c31949bd937a 0x181c33f8768848f))) (q (q (w 0x22464488726942b 0x28661818a178836 0x99a393c7830e4d 0x51c4714a1b847e) (w 0x287e1178258943b 0x19ba3b0c7890ec1 0x1bdc29f45e58bca 0xb9c1bf46f78a92)) (q (w 0x240648082589443 0x1a7245ec8bd0eed 0x148c434469d8f12 0x24044f94a238a42) (w 0x22f4466490182a2 0x8b43fa48bd8606 0x15c43214a25845e 0x28a61fe89da944f))))))) (q (q (q (q (q (q (w 0x1cac46687430ef1 0x1cae18183fd0836 0x18aa3a1c3031041 0xff44cb47738ee6) (w 0xe641f948cd8606 0xf5c2dd8606932f 0x12f425f802a9457 0x130c260802a897b)) (q (w 0xedc1e2861c8983 0x1d9c3324a2d865a 0x9c01285b28ecf 0x28c611a8294945f) (w 0x15042a28525060d 0xc434e86d29467 0x146028853a946b 0x14ee2d780290b61))) (q (q (w 0x19442d7c9130ed1 0x28de290854a8b63 0x192251cc3f10c41 0x8340d64a3b8aea) (w 0x4a251ec609028e 0x27fa51fc0fd01be 0x13443a94a41890e 0x1e443c786509487)) (q (w 0x2916243864e8f1f 0x202523c0190151 0x1922524c04701c2 0x1bfa525c5750892) (w 0x7d413846ff8f16 0x1c063bd8700949b 0x293e01183070d2a 0x1a4e01186930da9)))) (q (q (q (w 0x19d40024a518426 0x294e24d864e8ceb 0x18822d8c5b10c0d 0x188a52ac61b0732) (w 0x121c41945118a22 0x2966312853e94af 0x1a6601187370d31 0x199a52dc5310ac1)) (q (w 0x7ec1384a5d89ae 0x2986158865294bf 0x79c0ea4a63893a 0x299e1b6859694cb) (w 0x194a34ec69d0061 0x16940154a6981b6 0x24a432d4a6b8b46 0x178401c49298cb2))) (q (q (w 0x1e3c3bf4a6d8bc6 0x1d663c8875894df 0x2c236dc7830db5 0x29bc31d4a718032) (w 0x1d763b7875c94e7 0x165a3b7c3790791 0x29d61bc85310be2 0x11422d0c5a10cb1)) (q (w 0x29de28c8513024e 0xd4a53cc92905ad 0xde42ce4a7b87be 0x29fe00c80ae94fb) (w 0x6f2510c38f1441 0x14c446b41bd83b2 0x235e29a898a83b3 0x278a4c5c40f138d))))) (q (q (q (q (w 0x13c02849c78516 0x14629086f6809f 0x1237bc5231179 0x19ec00246798cf2) (w 0x19ee34b8022800b 0x8a34ac6950045 0x1a8c01840238d36 0xc635280308d2f)) (q (w 0x18aa07dc6b501f5 0x1dd4315469b8eee 0x18ae3bc862a8d47 0x1bc2352c79d0e59) (w 0x1e4439746b58f22 0x1cb63c887728de3 0x1b32351c7830d45 0x1e2c35e46cd8f12))) (q (q (w 0x1b3e3c586ce8d7b 0x1cc238bc78b0e2d 0x1dec354472f8f16 0x1ab63bd86ac8d53) (w 0x19e235fc77b0d7d 0x1d8c38c46798ef6 0x19ee3b1867a8e33 0x1a3a34bc7630d2d)) (q (w 0x1cdc384468f8e6e 0x1c6e39b871a8e13 0x12018c7370061 0x1bec01140058df6) (w 0x1bee0a788e28047 0x1cc62cb81e70b3d 0x191a39bc37b05e5 0x1dce21e87638ad2)))) (q (q (q (w 0x11ac25887310055 0x1dde0a888e88eeb 0x1de62cb87310b6d 0x19423bdc0270199) (w 0x1e0e15487771286 0x1de23c4c2451425 0x16623c5c2e7061a 0x12b43ba479183c6)) (q (w 0x91420586328eeb 0x9b4121815e8f3b 0x4f413248e984ce 0x156209ec2430c66) (w 0xc2c1a949438a66 0x2a06187835293c7 0x2a0e20485370c65 0x13b6278803509d9))) (q (q (w 0x13c629c82430c65 0x14fa542c03309e5 0x26a443c4a879446 0x2a2e08380cc9513) (w 0x26ca546c5bb0b09 0xf0c19849b38a52 0x2a460858090951f 0x2a4e1e183bf05e5)) (q (w 0x2a562cf873103a5 0x165a54bc037077e 0x29ac2cc4a9994d6 0x6142b04a9b83a2) (w 0x219c243885a953b 0xa3400881a0953f 0xa1414187a69543 0x1f1414687aa9547)))))) (q (q (q (q (q (w 0x1ec1334aa39546 0xf541e8869e954b 0xee41e18358954f 0x2aae0e1859a9553) (w 0x210a556c23504e1 0x2abe428884509a2 0x2ac63e1827f0f89 0x2ac414182890fb9)) (q (w 0xa243f24ab18c72 0x21242f788469567 0x211a55ac5210a46 0x148441b4ab78a42) (w 0x106a55dc72d1573 0x2afe24a8abd860a 0x17415286710d22 0x287c292852700ca))) (q (q (w 0x240c36c872d04ba 0x15a43214ac1845e 0xc0c423881f1587 0x240c396841b0a42) (w 0x143854ac5845e 0xd9c38c86ba958f 0x19ec35d4719822a 0xe6c32b46bb822a)) (q (w 0x2b2633b82f3073a 0x199c565c72d0f3d 0x1ab635686a0959b 0xff42418ac50f3d) (w 0x210c3f288450cce 0x2b164188aaf10a2 0x1cb2559cab30c71 0x2acc3e64acf845e)))) (q (q (q (w 0x199c3d08923109a 0x2abc4068ac510a2 0x207c22486449567 0x106c03183030f66) (w 0x2ad43444ac5883a 0x8bc2418ac50e46 0x1f94422866f07fa 0x1dfa55ac8311086)) (q (w 0x5441fe863b1582 0x210c3f288450512 0x2ad4418884d0f9a 0x1962559cab3101a) (w 0x196c2618ab5913a 0x2b1635486948987 0x190a568c4410c89 0x2b564238ad38ac6))) (q (q (w 0x198c4eb85cd1096 0x148c0a8854095af 0x2b5c3d0874915b3 0x1f343f284c31092) (w 0x2b5e5578851109e 0x212256dc2890c71 0x24ac2618add9392 0x1f9456d81510efe)) (q (w 0x2b5c427884d0f9a 0x2ace27682911566 0xcb256bc4c3104d 0x1e7c3314adf878a) (w 0x18c241841c95c3 0x2b9638a869095c7 0x2b9e43983d7104d 0x962574c16d1365))))) (q (q (q (q (w 0x13ea575c2a5029a 0x100c39643d387a6 0x1cfc12e452d8a5a 0x1cfe49586d90a86) (w 0x181a576c2250c3d 0x199a577c3d70b7a 0x2bc631c88fb91f6 0x276a579c4050cf1)) (q (w 0x19c24edc3fd0906 0x199257ac3ff0802 0x105c2a14af78b86 0x2be612e84178c4a) (w 0x22b2575c22f15d5 0x199224ac499092a 0x17742ac4afb8b7a 0x122e2458abc95fb))) (q (q (w 0x288257fc4af0cb5 0x12d455a4b01877e 0x5442a24b038cb6 0x2c1e0c28038960b) (w 0x20c21eac3d50c0d 0x4419e4b0995fe 0x2acc584884e9617 0xa9c032825a9613)) (q (w 0x71c2cc42a7845e 0x83c5534b0d8a72 0x1d8a107c6090c0e 0x189456047638892) (w 0x1e7c3a481510a82 0x2a9e3e686630f42 0x1f32560c4b50cb5 0x83c4394b0f82a2)))) (q (q (q (w 0x1504291897f113a 0x2bac15387a30eda 0x196432d8749096a 0x2122107c7a10db6) (w 0x83c3324b118a46 0x1f3455384d7161e 0x2a9e1818544841f 0x2122587c5310b31)) (q (w 0x2c564258b138b7a 0x2b044bf8b17913a 0x209a107c20f0cb2 0x148c44e8a231586) (w 0x2b042a285410606 0x1d1447c86649633 0x2c6632c81511632 0x2c644bf8b170cb1))) (q (q (w 0x13ea58bc7cd1582 0x1ab40444b198752 0x106a356c27314be 0x268217dc3ff05f6) (w 0x19e458dc40100ba 0x224c348849505f6 0x108217dc69d0d42 0x224c3488495060a)) (q (w 0x240c17d4b1d8d3a 0x66a17dc63b0efe 0x106a58fc1f703f6 0x11e24bcc30312f2) (w 0xc0c20f4b218166 0x2c962de88749647 0x2c5c593c2891099 0x32107c7cd041e)))))))) (q (q (q (q (q (q (q (w 0x214258bc2490496 0x83e5848ab3041e 0x19d2559c13f03a5 0x213a584c3ff0802) (w 0x16f442f420f841e 0x83c4224b2990c2 0x7ce29381f2841f 0x19d2595c3030671)) (q (w 0xc1417e869100b6 0x125458489a10836 0x1fb202dc69d1126 0x1fa2596c7eb0b7a) (w 0x1faa597c7ed0b86 0x83c3f24b318a46 0x2c6626a8b18841f 0x1dda537c2a914dd))) (q (q (w 0x2cce3cd87930db6 0x17420e4b35892e 0x4bc5844b378802 0x2f4032825f083a) (w 0x2cdc34b88930d66 0x1e4c36d872708aa 0x1bbc14981f9052a 0x135c33282a9045e)) (q (w 0x1e3447c866709aa 0x6fa0fcc4970f36 0x7e442245838b06 0x19420fcc851041e) (w 0x1aec27f46b38552 0x135458c83a90936 0x2c6622087b28d77 0x2c9e1078b270f05)))) (q (q (q (w 0x224a59cc2250c45 0x191235dc8ad0d76 0x20c41438b3b9632 0x7e41078783164e) (w 0xf4e24d83d283f3 0x1a20fcc1f90f99 0x19ec3994069958a 0x2b443db4ac58946)) (q (w 0x3d402080bc964f 0x220c56887c0817b 0x20ea07ac289050e 0x199a59ec8370b86) (w 0x2d063cd8b3f92b2 0x210a5a1c48709a2 0x1e643cd8b45890e 0x7e410787770d0e))) (q (q (w 0x295a343c7cd108a 0xe1c38c4777892e 0x1c6620d84fd09f6 0x1e6a3cccad10f69) (w 0x1ddc5a04a5792b2 0x2d0c42b8799155e 0x199c2468a568f33 0x1edc5688aaf106a)) (q (w 0xa1c3cc885310c6 0x1a1c0fc820f0512 0x14bc33846878f9a 0x4541d286b70e32) (w 0x2dc17184fd09f6 0x118423180b50172 0xff414386a3155e 0x216c433822f166a))))) (q (q (q (q (w 0x1e3435287930e4e 0x2a7c3cd87970e82 0x1f6c54f8b328173 0x1f6c05c884101ea) (w 0x2e610781f90d0e 0x22b407ac2ab0ca1 0x2e605c87e4822b 0x27720fcc23504e5)) (q (w 0x1b644ee420f80aa 0x1cd426e42e38efe 0xb8c56d44dd8d2e 0x14be061800c85c7) (w 0x1a1e070804700f9 0x118a34bc10708f9 0x14e431940b5816a 0x2d238cc2490d6f))) (q (q (w 0x125c4fe40b58912 0x1e6614487cc8e6b 0xc4a34bc69708ed 0x11f24eec2e50686) (w 0x44434f49fd9516 0x1ce6352873894af 0x2a2e3cd89f909f5 0x175c18f87551295)) (q (w 0x2cce24b88308eab 0x2cd6333878f0f3d 0x106a5a0c52110e1 0x1a1c2194b4387fa) (w 0x53c5194b4788f2 0xc4a37fc6ff115a 0x2d2e1738b49871e 0x5b45564b4d8856)))) (q (q (q (w 0x6740ee8214969f 0x7ec0cf4b51833e 0x27e432741fb83ee 0x238a5aac4fb16a7) (w 0x1a520c9c9390326 0x127452b4b578e02 0xf5c4f683d309fe 0x2d66156865294af)) (q (w 0x294c3484b5b893a 0x2c125aec0f516b6 0x22a43484b5f860a 0x8bc57582a704ba) (w 0x2bae294872c9153 0x6840ce81f50429 0x2d8e25c865a96c3 0x149c4544b659062))) (q (q (w 0x97420b872d0a4a 0x2e45b2815116be 0x1dfc36c822f1256 0x213442782890c72) (w 0x22a64eb8848882f 0x19925afc3031351 0x22ec34d4b658b96 0x26a44a489d696cf)) (q (w 0x196c25f8ab496d3 0x105e20b87cc96d7 0x198c4eb85c310d1 0x1b7e36f841e96db) (w 0xcb25b7cad91091 0x2c8a5b8c2ed077a 0x22ec56c4b2380c6 0x2dac12e88490dba)))))) (q (q (q (q (q (w 0x20c40a8828700c6 0x191422384390f66 0x105c05c884f045e 0x1b760938516882f) (w 0x1f32342c6850c55 0x1a942304417882e 0xaa459a44618f1a 0x2cd624688308d4b)) (q (w 0x22523c7c2a90f1d 0x4dc29280f7007e 0x150412f8293052a 0x1e343a486db0dde) (w 0x247c0a886510f26 0x8bc3c7879f16ca 0x105c352884b0552 0x269c463825a826f))) (q (q (w 0x4dc3e6425f80c6 0x105e1fe8462826f 0x20c2231c1270161 0x1912352c6450872) (w 0x17742ad48958872 0x2a563178a94918f 0x6c2455c5291155 0x14d40064b738306)) (q (w 0x3745284b758a66 0x18240f0838b03ea 0x24e40c9864f0ca2 0x244c3b688e30a7e) (w 0x1e7c3d1874913d2 0x19942e185210f42 0x8c439641938b86 0xabc3284b778a4e)))) (q (q (q (w 0x2bf62988afc96f3 0xaa450c14b1141 0x2d9c29f4b7b8722 0x2dfe1c2830696fb) (w 0x2e062a0862704b1 0x1bfe1ec86ff0e41 0x2d9e2918b6715b1 0x29925c1c92b0ed1)) (q (w 0x18e25c2c2a30406 0x9c25c3c6070ed6 0x5b45c4c7450dc6 0xa8a5c5c22d13e6) (w 0x1d442a54b8d81c6 0x2e4639686e4971f 0x2e4e3c987490a7d 0x2b8a198c2e50661))) (q (q (w 0x942da4ae387fa 0x1e41334b95804e 0x2e660a989c8972f 0x2a525cdc3bf08f9) (w 0x1a243c64b9d8be2 0xc1417e88a2973f 0x2d4e5a989ec9743 0x1b7a5d1c625083d)) (q (w 0xc0c472825d0c4a 0x149c33846df82a2 0x24ac29f4ba58a4a 0x5b455686e5174f) (w 0x4240544ba98a42 0x2eb60a887469757 0xa240a885230e8d 0x2ec60898500975f))))) (q (q (q (q (w 0x1cb220cc41904b9 0x73c2cc4bb3882a 0x2ede52f8664976b 0x198a5dcc96d0ca1) (w 0x97a5ddc5c909aa 0x1a243be425f8516 0x19ec37c82b2977b 0x2f0624b8998977f)) (q (w 0xd925e1c5231119 0x9fc39a436585ba 0x2f1624f864e8e6b 0x2f1e056811b0125) (w 0x1be615a867b0df1 0x9ca5e4c4070865 0xe2c3274bcb810e 0x199a5e7cb05179b))) (q (q (w 0x119a07cc27301f2 0x174c34e43af875e 0x2f4e0c5856097a3 0x2e3a5eacb091125) (w 0x247c26e4bd782da 0xec42a44bd98cce 0xff4246841c97b7 0xc0c5d189a297bb)) (q (w 0xbde17b88a29747 0x1cb21eec3a707b9 0x6325efc2390802 0x3cc333418d840e) (w 0x2dce2b58b7281e7 0x2f861bc85e10b2d 0x25725f1c3e90c31 0xcd43064085810a)))) (q (q (q (w 0xbe4292854292bb 0x2f962e6866485f3 0x54436f862711c9 0x9e4160808e8dbf) (w 0x2fa6246896097cf 0x2fae158805f04c1 0x194a5f6c4db0ccd 0x241436f4bef8926)) (q (w 0x159c49b46df8606 0x2fce2b8864897e3 0x9725fac0630dbd 0x228a5fbc14b0462) (w 0x2fe647186fb0292 0x228618282fd1141 0x1582099c13302e9 0x23ba5fdc5310bde))) (q (q (w 0x33a477c27f045a 0x39c0944bfd81c6 0x3006073865a97ff 0x74a601c39f0b65) (w 0x13444b44c0583ca 0x2ef65de8636980f 0xe741894c098a46 0x126c24b8a4e9817)) (q (w 0x1cb43278a6305be 0x9ec5c542df9226 0x2e2e1a58310949f 0x2d3e4238b4f1019) (w 0x2f9a606c5bb0fd5 0x2e6c4c84be78c62 0x16e44b14b9b880e 0x26a24b1c66504e2))))))) (q (q (q (q (q (q (w 0x1472607c6391192 0x159c2db451d87e2 0x15642b0818b1823 0x90454a839305da) (w 0x14c4121800d047e 0x89c3114a95848a 0x30560c0855a9827 0x305e1f884370a25)) (q (w 0x196260cc3fd1119 0x306e32d84bf0b56 0x2bca60ec241172d 0x7442ce44038806) (w 0x307e004807e95e7 0x9e2188c0e90622 0x222c5a44c21831a 0x308e113861a9693))) (q (q (w 0xcc61ac833106b5 0x18ca612c079085d 0x1140494c278482 0x302a614c0b1015e) (w 0x9ec4804c2b85d6 0x30b617583129203 0x14fa4cfc497133d 0xf5c18186071706)) (q (w 0x30c6065847c985f 0x193a619c2eb062d 0x266c5434c35891a 0xac453482609337) (w 0xa8a534c6d91226 0x23242a14c378196 0x44427e4c398c6e 0x188447c89769877)))) (q (q (q (w 0x30f603189c492ef 0x22fa61fc37b08ed 0x103431948bf881e 0x127c17f841a9883) (w 0x310e250865285ff 0x22b2622c0070199 0x2642623c4930922 0x10ec5014c498196)) (q (w 0x31363d186649897 0x1504627c14704c9 0x5940a24c518a46 0x314e0a3897882cb) (w 0x1f252cca590835 0x14845d34c558012 0x51c4e74c578efe 0x316e2ec866498b3))) (q (q (w 0x150262ec523139d 0xcb2096c527025a 0x1b645c04c5f85da 0x24ac52c4b819256) (w 0x1541364a599206 0x318e09d815e98c3 0x62a632c521133d 0x1e41344c678282)) (q (w 0x31ae26a894a98d3 0x13ea636c49713fd 0x2baa637c4d1090e 0x25ec01c4c71846a) (w 0x301609d8c0492f7 0x2dfa559c2011565 0x14e457942dd85ba 0x2a7629a8a9c95e7))))) (q (q (q (q (w 0x2a5a4dfc529137d 0xbac3c54a97878e 0x2dfe1448bac8f17 0x4da639c6610171) (w 0x9c264413784a2 0xdc2fe44c5898a 0x38401544c98bf6 0x17f62c08a868bf7)) (q (w 0x258a09bc661026d 0x1ddc3274963846a 0x31de104803898eb 0x6d263cc0190365) (w 0x42446e4c7b8032 0xd641ca831698fb 0x82c2ff4c7f86ae 0x320e16380389903))) (q (q (w 0x321e1058c858bea 0x17ac6414c898cde 0x1332646c20b1917 0x11fc23b80e30736) (w 0xe341fb4c8f9326 0xe5c2664c91876a 0x11fc23b80e31927 0x12344294c959922)) (q (w 0x1fa23bbc777106a 0x2672606c7ed181a 0x148429f4c978a42 0x326e02580cc9933) (w 0x33264ec0250999 0x327e23f847701c6 0x1fd2650c1510f8d 0x328e3e38811149e)))) (q (q (q (w 0xdfa652cb9f0c9d 0x8d43ee4ca78722 0x110c4924ca98fbe 0x32b616280389957) (w 0x2b82657c35d11a9 0xc0c0284cb18e5a 0x32ce0be81b080a3 0x187a646cc8d0cdd)) (q (w 0x14240928cb594d6 0x32e60c987ec996f 0x286265dc11f0071 0x4240294cbd8c4a) (w 0x33061638cac997f 0x552311c5730c45 0x30220b8c16d02e2 0x15cc63c4cc3846a))) (q (q (w 0x331e5b487ea998b 0x128a664c0c50545 0x1ccc44984d709b6 0x3740f0867b115a) (w 0x193c2ea85411362 0x326a33dc5230ca2 0x2404747338206 0x332e126800c9937)) (q (w 0x14e4666c20303a5 0x74a667c5970b36 0x33462ce8597040a 0x92c476804504cd) (w 0x12dc25d802a99a7 0x10cc21b8312896f 0x2e242a144bb885e 0x9ec0b6852102a2)))))) (q (q (q (q (q (w 0xc7c1e6833a9713 0x157463e855a879b 0xdbc23b4c7d84f2 0x3356206802b1162) (w 0x6a66bc89d0b31 0x15a41aa83510892 0x336603b88e886a3 0xfd266dc1ed04d9)) (q (w 0x337628b851b072e 0x337e1ce839f0865 0x338627484eb0071 0x1964671c1ed04d5) (w 0x12c4256802a99cb 0x33a6194855e99cf 0x238a675c5650bce 0x4145fe4ced82a6))) (q (q (w 0x120c42b4bfd8546 0x247c3b24cef90c6 0x15b419647658cca 0x33ce487884499e3) (w 0x33d608684e51959 0x73401c4cf78cde 0x33e600d8352839b 0x1fea67dca411089)) (q (w 0x64c4234cfd8586 0x224c623864e99ff 0x3d4333891f09b6 0x23e45b2877f1226) (w 0x2b7c2ae4c478efa 0x5641324adf8ab6 0x173434089b29a03 0x196c0f68c028d03)))) (q (q (q (w 0xab415588a29807 0xa6414b823b047a 0x1914224857a852f 0x103c0064d038c86) (w 0x341e3988ab29a0b 0xaa684c62d0b3e 0x11dc0628d0b86e6 0x343e20389911a1b)) (q (w 0x9e2686cd0d08f1 0x1dc1334d118306 0x34562f580389a27 0x74a2eac5d517a1) (w 0x50e2cd85970286 0x9145e8c2430019 0x34660af826c9a2f 0x346e21d84b7085d))) (q (q (w 0x8a268ec3b70659 0x6244bd4d1f83d2 0x4447941898ab6 0x249c04b48f3851a) (w 0x25e14680110c7e 0xce619c83dd0679 0xbca1eec0e900fd 0x249e1b483c9072a)) (q (w 0x1a52690c37b19a1 0x17c401c4d238d7e 0xafc01c4d258be6 0x233a694c2c11a4f) (w 0x33a2467c3c7021a 0x86c0d64ce98bf2 0x15b419388889a57 0x34b64c983549113))))) (q (q (q (q (w 0x9b2697c2070315 0x8f43444d3182ba 0x25f61f8897c9a67 0xaa659c1591965) (w 0xe341794d139a26 0x210a1c6c30906aa 0x34de20d8d3587fa 0x101c5cd8a2108f9)) (q (w 0x16b62d686589a73 0x34ee11385670365 0x34f60b585d10a95 0x34fe2c387590ea1) (w 0x28da61fc40d187d 0x148c5be474f8e9e 0x40c02580929a83 0x40e2528c168097))) (q (q (w 0x1a1a6a1c3891589 0xd0c1e44d458482 0x101c18b8315072a 0x18dc4264d4788ee) (w 0x125c50b4d498efe 0x212250bc8451062 0x35244958d4b9352 0x35363338a889a93)) (q (w 0x21f44428b6910ed 0x353e2918c3896d3 0x35226a8c87310f6 0x354e17a899315e6) (w 0x18dc43a8afb1105 0x1d1445d88f90f0a 0x35446abc5451aab 0x14d40be8145028e)))) (q (q (q (w 0x14fa6a8c5770afe 0x356e3338d599292 0x357643f88730a46 0x18226afc5350c65) (w 0x248c3b68637164a 0x2a2433387a10f46 0x2c960f7820d1aaa 0x133c59281471aad)) (q (w 0xc3c01584cf1aba 0xbd457984771aa2 0xa7c20382bd049a 0x2c966a98b9b018a) (w 0x352a6a8c22103dd 0x55c6a84d579aaa 0xac1268d5f0af2 0xa7c592836b018a))) (q (q (w 0x2c966a984071736 0x132657984c90791 0x214250bca17109d 0x132451184cf1ab6) (w 0xe5457983430ad2 0xbd418b8993062a 0x132659282bd0016 0x21fc435868110e5)) (q (w 0x1a9c614807c964b 0xd40f782d5056e 0x1fc41168b8880fb 0x2e2643787d9100a) (w 0x10bc03ec9d900f9 0xc4c015834b069a 0x2c003847706d6 0x101c5cd80c5053e))))))))) (q (q (q (q (q (q (q (q (w 0x28aa6a8c24d0992 0x21e44388a891706 0x2db26a9c867105e 0x288c4258d531ab2) (w 0x10bc03e802a9ac3 0x35841a5834d061e 0x133c1df84df15e6 0xaf400382f51aa2)) (q (w 0x357c5cd80c5053e 0x1f612684c9080e 0x220c3ed8b7f0fe5 0x18dc2fe88748993) (w 0x199c3d087491246 0x358e51184c91aa3 0x9346b189d90d4d 0x359e61c88829acb))) (q (q (w 0x11dc26784e91ac9 0x17ac6a34d6595e6 0x152c42345eb89d2 0x59c2648c4d1182) (w 0x288c12686a7028a 0x35a63a48542989b 0x31340a389471acd 0x11ec6a3829f0b72)) (q (w 0x35943168af31446 0xbd418a85650ae6 0x2c03e89930bd6 0x133c3538d62928f) (w 0x313409d82a2989b 0x35942f5894708e6 0xc5457985650ae6 0x93400582f51326)))) (q (q (q (w 0x18dc436494780fa 0x251c2b78314989b 0x2a224a3c07d0016 0x351e44186371192) (w 0x21b45f289490bf9 0x27640f7494990ea 0xdac015824d044a 0x31414f840708ee)) (q (w 0x358e03e89471736 0x18dc6b2c9a910e9 0x248c17a8af31ad7 0x133c33387a10e92) (w 0x2bcc17a82bd1a8e 0x1f526b1cd63077e 0x150c2fe87eb02a2 0x35be3a48d6d9446))) (q (q (w 0x35bc6b8c7a10ccd 0x15c46b7c6a710a2 0x11dc2b184cf15e6 0x288c6b44d73880e) (w 0x27646b94d759ae2 0x15bc189838f0bd6 0x93400582f51ac6 0x1f64a3840700fa)) (q (w 0x11ea2f5cd511a8d 0x195c50b494789d2 0x11ec23e84df07f6 0xc5c01380cd05ea) (w 0xd44c980070016 0x1cd43f249d980fa 0x1cd6422884d0ff6 0x18ca6a8c5290a95))))) (q (q (q (q (w 0x21da6b1c5610282 0x8bc4aa4d739352 0x35de4958d6c92ab 0x35d26bcc34b085d) (w 0x2e43ef881b1942 0x9c0668b9a9aeb 0x276400580070626 0x20626bdc03500fa)) (q (w 0x3840664d7d8172 0x1ec0ad802a9aff 0x20526c0c24904ca 0x2e440d88110326) (w 0x10ba6becd7d1b07 0x101c0038b9b1afe 0x27646bd834b006a 0x18c40a2407d80fa))) (q (q (w 0x24bc066820308fa 0x11ea4ecc0070072 0x27646bdc10d020a 0x3616005831493b3) (w 0x1e1433386391105 0x361e3a288bb11f2 0x30e44a4c9491105 0x19146c4ca23028e)) (q (w 0x82c2cb8cad153a 0x35ec01389d90072 0x2c17a83171326 0x1f46c283430696) (w 0x82c101859893b3 0x362e2e188469b0b 0x11da6c6c6651096 0xc5c4c9802713fa)))) (q (q (q (w 0x2c00389d90c5a 0x1d1447388aa93b3 0x21fc4038a8902da 0x27f63ed887110f2) (w 0x3246c7c2b90071 0x356c4fe4d9188f6 0x4346c74d939446 0x276403e89931b22)) (q (w 0x5160e5814493b3 0x9c0e5cd790625 0x1c69c80cd1afe 0xcc4ec84070016) (w 0x364429c8d849b23 0xf5c008870c9b23 0x365613f8c0e8e1b 0x27f26cbc879100e))) (q (q (w 0x4144c84d99857e 0x364401c4d9b821a 0x364603e89d91b36 0x1f44ec8d9b1b1d) (w 0xb9418a407d9b22 0xe5418c49d98686 0x243bd4d918692 0x6b23bdc3150632)) (q (w 0x227c6c64d899b12 0x367e0c9887a9b3b 0x22144388c6510cd 0x212a6d0c841105e) (w 0x368267fc84f19fe 0x187a6d0ca231ab6 0x36460ff820b1b22 0x57c1358d5b0991)))))) (q (q (q (q (q (w 0x30cc0068029008e 0xbd428f862f0a66 0x356e0238d7e8993 0x365e4418d970fe5) (w 0x82c4ec84c90ac1 0xcc3bd856d040e 0x13246c485788993 0x133c0ff820705ea)) (q (w 0x1326019877b069a 0x15a46c4c5751b25 0xb1415f84c91b27 0x11dc26782f51b22) (w 0x1f445a847d0ef6 0x218a264c0331326 0x18dc41e8881135e 0x1e843cf89231226))) (q (q (w 0x133c26f8d470cce 0x219c291899e9b23 0x210443c882f110a 0x13a445a84769b47) (w 0x369e4c98da58072 0x264c6d4c8b508f9 0x213c50d8d829b57 0x36442b785690aea)) (q (w 0xe445a847709be 0xb4c6d5877b1ab6 0x264c6bd82f51b4e 0x264c6bd8da48ef7) (w 0x132432b877a9b07 0x18e46b244c980fa 0x2a2433387a11246 0xae4264477b9b0e)))) (q (q (q (w 0x36960b688aa9acb 0x22ce45f88b308ed 0x364401c4da79326 0x264c6bd82f51166) (w 0x133c6b748b39b06 0x1034014847702be 0x15c42b183150632 0x360c4c982f50ade)) (q (w 0x1f42648d651166 0x36ae065800c9adf 0x133c17a8d930629 0x36b62b58bd29b27) (w 0xf1c6d68d891b41 0x364c01c82eb09be 0x35bc6d384cf056e 0x1f417a8d831166))) (q (q (w 0x13244c98d7b13b2 0x5840f744c99aca 0x132632f84c89167 0x11dc1c782e70395) (w 0x34e40828d5b080e 0x32b21c7c4c90397 0x4141c789d989d2 0x1f7a1c7c4c91a72)) (q (w 0x204c40b87c7175e 0xb941964baf8172 0xdc51084769acb 0x34e26b7c4c9080e) (w 0x10e46c1c42f1ab6 0x364e5a584769b13 0x248c6b54da18696 0x351c33387a10e92))))) (q (q (q (q (w 0x369e26785631ad7 0x133c6d386450bd5 0x8944748d748bd7 0x35ac2b885630c3e) (w 0x109c27983c70772 0xbd40e584cf0bd6 0x72e1c784c91b36 0x72c2038c171b25)) (q (w 0x137c01c45eb8992 0x366c15f85eb1aeb 0x1fca2f5c1cb0992 0xb5a6c9c80704fe) (w 0x7fc30f850903fe 0xb4c1058d6f0396 0x13246cd838f0bd6 0x220435987ee8397))) (q (q (w 0x101c23b4509902e 0x15b43c480b88bd7 0x11dc1738b4b001a 0x36326d3c407101a) (w 0x288c6a38d599ab2 0x92c0228c209b5f 0xb9c5a5800d0aea 0x36c620385eb085e)) (q (w 0xd2c4258d591aa5 0x369c5118daf1b62 0xed42894d5385ea 0x354c6d085eb1442) (w 0x1c3454445eb880e 0x20bc3e0887f0fb6 0x32843ef470d90ce 0x360a6a9c0b91943)))) (q (q (q (w 0x9a26accd9b080e 0x51c6a98d83847e 0x199c3d087490a8a 0x15ac6b0470d8e1a) (w 0x109c6b584410e1a 0x133c17a8d590696 0xafc2f58d750bd6 0xdc27945eb9b36)) (q (w 0x1c366cd85eb05a6 0xaa6a9cd551511 0x6b4006815d061a 0x10bc00e807500f6) (w 0x95c6634c25984a 0x1d243bd85450ca2 0x199c3cf89130f42 0x141c16b4cc796d2))) (q (q (w 0x15fc6a98cc7184a 0x309617a84cf1aba 0x344708cc71b2d 0x3574612834b0616) (w 0x1c346c484cf05ea 0xb4c10381ff1ade 0x1f41c781cb0bd6 0x195c2648d9b080e)) (q (w 0xe3e173800c8397 0x18ca2f5c2f51ad5 0x32c14e800d05d6 0x132420381cb1a72) (w 0x27ac4df41cb80fa 0x203409b87e48993 0x1ff46d287d08e1b 0x2386430885d10be))))))) (q (q (q (q (q (q (w 0x26fe3fd8b4f0f99 0x1f624f5cb2d0fe5 0x21dc402886f15d2 0x27de12289f6965b) (w 0xefc5a7c40f1861 0xe3c23b4c258072 0x2aac6674c31917e 0xa46674aab8416)) (q (w 0x2a5c1e38c33198f 0x2aac01c88b508ee 0x150a667c9931af6 0x1e843338d931b0e) (w 0x367c4364d539ad2 0x354c6aac8831102 0x187c2bc81ad028e 0x7fc103820b057e))) (q (q (w 0x101c217865d00ea 0x354c2ba88b29aa7 0x264401584cf058a 0x10bc6ad807500e6) (w 0x341a5834d0692 0x2d2428f853106e6 0x7fc6c28aab1116 0x101c17a820b0406)) (q (w 0x1f40e58ccf1b36 0x2d2c6ad8d789aa7 0x3566203847708f2 0x2d265a48cc70625) (w 0x3342663caed0055 0x3340138025185a 0x32616cb4b08fa 0x101c6168d5d8616)))) (q (q (q (w 0x1f40e58ccf1b36 0x356c6bc8b48985b 0x2401c8b9b078e 0x366c2038d59185a) (w 0x354c03e81cb199e 0x11dc1bc80389693 0x333e54b8038985b 0x1672616c40f1859)) (q (w 0x11dc23d862d053e 0x82c445800c9aa7 0x18b414f847c9ac3 0x180a6b4c5970b36) (w 0xe26b5c56f0ad2 0x35846b48d6f878e 0x264c6bd8b4f1aa6 0x2d3e5a481cb00fa))) (q (q (w 0x1f461f88bf0019 0x2d226a9cb490396 0x233c6b44d618572 0x72c03e8d5d1696) (w 0x2d246a98d61184a 0x33203ecb4f1b36 0x27620e5c0e3020a 0x103423f89d9821a)) (q (w 0x11fa5a4c0090396 0x260c00481cb081a 0x354e03e8b4f9326 0x12043278b3f1a8d) (w 0x65461c4d47899e 0x21bc3ec86810ef6 0x2da429185650ae6 0x351c43b88851102))))) (q (q (q (q (w 0x8d45be4195899e 0x14fc4af886e8ef7 0x3664511899b10fa 0x6542b785750ad2) (w 0x213a0cac4cf0902 0x36442b4895f9336 0x354c08681950072 0x264c24082f51692)) (q (w 0x1f41cd83191306 0x267444041958cb2 0x414510847e9327 0x72c23f4b49806a) (w 0x2df65a4803896d3 0x264a5e9cd6317a5 0x15b45e94d478ce6 0x351c28f8a230bf2))) (q (q (w 0x3325e9c4810586 0x19bc1e0847f009e 0xb145be8bd30ad2 0xe6c17a83130686) (w 0x2d2403e84af0962 0x2da25bec195080e 0x1f45be800905ce 0x288a5bec195080e)) (q (w 0x26a25e9c51f0ac2 0x27645be4d5392ea 0x357601b82d296fb 0x81c1058bd31a8d) (w 0x12bc24082f50c8a 0x6541cd89dd0846 0x245b44d4780fa 0x35862038b4b0626)))) (q (q (q (w 0x35a603e839b032a 0xb4a6bacb1704cd 0x2ebc6ba8d799692 0x12946a384290ae6) (w 0xc2c5be807d080e 0x35e25d7c1951ad2 0x20342b680b91436 0xbd46b48baf1b5e)) (q (w 0x101c5be8429094a 0x2ebe6a3807d032a 0x351e05c899b1031 0x1e24136815b0019) (w 0xc2c2ba85691a8e 0x120417a8baf1ad2 0x339c2578429094a 0x2ebe5be807d032a))) (q (q (w 0x2ebc2678b7d0bd5 0x1f40ca84230c8a 0xe6c6b08318832b 0x2df63b780388bd7) (w 0x325d7c0530019 0x35863ce8d4789e2 0x244317847100a5 0x35a66c28aab001a)) (q (w 0xb145be85f50071 0xd241cd89dd058e 0x35d603e81950bd6 0x414006824b00a5) (w 0x2c34693824b8212 0x1c641254d798ede 0x178416080388497 0xb4a6bccd790bc6)))))) (q (q (q (q (q (w 0x2e44064d699ad2 0x2c3400687891b0f 0x361a6c4c4a519ce 0x41423f85911ac2) (w 0x35e46c485e305a6 0x339c25284070ae6 0x359c6ce89928b23 0x147c2bc81ad028e)) (q (w 0x24bc0ff8d8514b6 0x296e240876f16fa 0x71c01c853914f9 0x2b451f82d694fb) (w 0x15e423f82210e66 0x82c01c8a7506f2 0x1dbc6934a3f94b6 0x11fc399827894b7))) (q (q (w 0x29f41bc8b17031a 0x15a452d820b1ad6 0x6361258a3f0aea 0x6b40a38c391325) (w 0x361428f85310af2 0x1204169820703fe 0x13c46c3424b895e 0x28fe58686030ada)) (q (w 0x264a4d2c9a5109d 0x269431b886d0a42 0x264c2b68d869327 0x28fc0068053048a) (w 0xd40198109020a 0x339c20384810496 0x35a2125c4a5095e 0xb4c1058b0d15a2)))) (q (q (q (w 0x35f24c9cce7080e 0x2c340068053048a 0xcc08481051ad6 0x15d42b48993006a) (w 0x35d42c8818d0496 0x10a42578ce70616 0x2d3c20384a50962 0x17ac1a5834d0692)) (q (w 0x1f41cd89dd05ea 0x2c667418d832a 0x92e1cd89831866 0x30e22c8c66d15d9) (w 0x99c05c88171942 0xb4c54b8b170a3e 0x15bc2b9859109e6 0xe22c8c10d14fa))) (q (q (w 0x6b46be466d89d2 0x30140f1827713ee 0xf1c58b859b00a6 0x13cc169800d14ea) (w 0xd341a4859119c2 0x11a41cd82f50626 0x12bc21484a508da 0x4341258ce714fa)) (q (w 0x1f40c6846b1556 0x35bc445424b832a 0x4342358aab0496 0x63603e8195031a) (w 0x28aa0cac24504d5 0x21b443d85090b5e 0x92e43a88631056 0x9aa13bc0351ab9))))) (q (q (q (q (w 0x4dc3f1446981d2 0xaa235c80b1082 0xdec5b4446d8956 0x91400645918012) (w 0x16422d7c63309e2 0x91403f4591881a 0x2e2a4c9c26504da 0xa6c0f749f78846)) (q (w 0x16741bc8602947f 0x296e6c281c90b32 0x9aa555c98300f9 0x35dc3bf4b4f8482) (w 0x13a42fa876e96d3 0x2df615e818c8edf 0x2ac25c5c24d02c1 0x22ca4a4c94916d2))) (q (q (w 0x25264a481c914fa 0x56c53ecdab0545 0x25241208b4f03ca 0xae415d82b7044a) (w 0xe6c17a83130aca 0x2df46738429031a 0x2d224a4c07d1556 0x355c4254ab1821a)) (q (w 0x2d2453a80389693 0xae44a482f50af2 0x25265be818d0576 0x2ffa5a4c5730625) (w 0xa8c16b804b015a 0x36bc0e48a5b0c5e 0x15b415d82b70442 0x63417a8313069a)))) (q (q (q (w 0x2d24673842913ee 0x12945be839b1292 0x19b2025c07d1556 0xbd46a4434d859e) (w 0x11fc0868d6e8cdb 0x16746c2888b053e 0x222e17582e7081a 0x12e0c6804b0cda)) (q (w 0x80c336c1ff03dd 0x27de2b783129293 0x2e22555c2411715 0x266c4424b499336) (w 0x288c5d3879f1b1a 0x2d3c0ad89c296d3 0xb345a449c38482 0x15d42b489c316d2))) (q (q (w 0x101c21484af19ce 0x120417a83170626 0xe6c02589f7031a 0xa7423f49c380fa) (w 0x254e4a9800c9693 0x166c1058d6b078e 0xb2c1648038969f 0xb2e23882a28593)) (q (w 0x296c3178539169e 0x339c2b481c9057a 0x63418b8313080e 0x1f41cd804b13ee) (w 0x1d4459643179386 0x27f4511899b174e 0xaf424082470cb2 0x15bc2ba8569081a)))))))) (q (q (q (q (q (q (q (w 0x1f41cd82f50632 0xc5c44582eb0096 0x2aac51f499b831a 0x18cc1e38b489387) (w 0xe44af82471b5a 0xbd44cd84af0572 0x2c025807d0902 0x2ac417582e505ce)) (q (w 0x63418b888b081a 0x21ac2e688728097 0x1db4305884a80fb 0x21a20c6c6650f46) (w 0x1f603e85c30b7a 0xd4510418d831a 0xb9e10f861e848f 0x11da18bc1510fe1))) (q (q (w 0x182e5a583130736 0x1a7a445c9a91001 0x3d448f82ad14be 0x8d4518866501f2) (w 0x2c43c48bc692bf 0x1dfc4958a869337 0x27f642689f78c6e 0x28fe5cb878917a1)) (q (w 0xe2173c5e905cd 0x41c6ad45e9843e 0x28965128ca894b7 0x11f2555cb0d0019) (w 0x32596c47714b6 0x2aac015407380e6 0x1662555c0bf018e 0x14725a4c539039a)))) (q (q (q (w 0xf045104b4f823e 0x2df635987e696d3 0x1aca5c4c15d04c9 0x1acc3f4488f911e) (w 0x26644274b8b9022 0x2f1e2fb8038974f 0x29c25a0cb410a7d 0x8142ce4a718242)) (q (w 0x125c42e4c338b2e 0x116022800c9953 0x333e01c8a9d0019 0x25864b780db12c1) (w 0x2112691cd2302a9 0x20343cd8b339666 0xde426f84769aaf 0x35860e1866c9abb))) (q (q (w 0x206440784971015 0x21242e688469acf 0x11f434b8a109ad3 0x32a44374d6b8c62) (w 0x21f424b88609953 0x35d6599884e9adf 0x1f7a654cca9106d 0x111c3224ca39946)) (q (w 0x288401a8d5a9aef 0x34e62038b2d1a72 0x35e62038b2d085d 0xe2542c0371509) (w 0x316c34f4145828a 0x362624b88389b0b 0x20ea443c8870019 0xc5c3ec4d6f9ade))))) (q (q (q (q (w 0xc562b48314862f 0x93429a8b070289 0xf0c1e38560828b 0x14d41268632960f) (w 0x275c2de891c9b23 0x364e1278632923b 0x1f43314d97801a 0x27f617a89fc9b33)) (q (w 0x367e3e985cd0fa9 0x36861dc83c70c3d 0x1f2a0e0c1c10cd9 0x1582336c7e302a2) (w 0x30ba102c201040a 0x1fe26d3c5230b7a 0x2c143ea4daf8506 0x26a43f54db19352))) (q (q (w 0x36ce3a48db19b62 0x1e4a543c749150d 0x362442f4db39b66 0x20fc6d388649b13) (w 0x1fe26dac877105a 0xe26dbc7fd092e 0x21f26dcc4df09c6 0x10e428b4db59b6a)) (q (w 0x12045d3884c9b77 0x36fe11281ee9b7b 0x370641a83d71039 0x21243fd816d1aa1) (w 0x11fa6a8c7cd108e 0x370e20680390192 0x3716151820303a9 0x85264ec0291939)))) (q (q (q (w 0x114a6e3c69d0da6 0x3726215843300f2 0x10aa6e5c5cd1091 0x129c2364dcd894a) (w 0x2ed62f18bb488db 0x145a47ec5b911f9 0x11b41a7c519069e 0x12041ae84769b9f)) (q (w 0x3141b7802a9ba3 0x374e206847908ee 0x30da4adc95b0cc9 0xdd423f4c37849e) (w 0x13a44654dd5853a 0x309661288be9197 0x375e40e84971045 0x339c4c84dd9905a))) (q (q (w 0x18c42c782a29bb7 0x332a2c7cd0d08f6 0x1ea2665c2a3186e 0x11e26eec289051a) (w 0x9fc3fc4ddf8186 0x1dc1364de18fc6 0x3796045800c9bc7 0x16126f3c75d0f45)) (q (w 0x2b9c3034de986ba 0x2f22573c87310be 0xfbc0154deb80ea 0x37be14687ba9bdb) (w 0x11da6f8c6b30fc9 0x193c2408df3995e 0x2f926fac7591226 0x18e46fbc77d11f2)))))) (q (q (q (q (q (w 0x25f6093897c9bf3 0xb861d882e10641 0x18da628c92b18a1 0x18c46fa4dfb9bee) (w 0x2b941b24dfd98a2 0xe2c0f080dd075a 0x27242fe865111aa 0x244c3d087491402)) (q (w 0xeb6331879f0eb2 0x1532572cdfb108d 0x5a600181690642 0x212202dc4d700b5) (w 0x794631454d95ca 0x101c21b8dcc95cb 0x5a6383816898c7 0x3262621c2b11885))) (q (q (w 0x2f36489892b179a 0x168c1b984a70741 0x2c34453800c9b9b 0x4946e74dff8392) (w 0x16945764dcf8056 0x19942dc83f11b9e 0x1df447c84cf1b9f 0x28da700c3f11b9a)) (q (w 0x38020b5c16b0bb2 0x15343bf892b140a 0x176631b857d0a42 0x135c02d81690d41) (w 0x14843bf890309aa 0x16e3c288c102d6 0x21120b4c5370e6d 0x24ac37d833300b6)))) (q (q (q (w 0x35c280405b8efe 0x1c7c24e83db0ca6 0x135c449869d115a 0xccc02d883509aa) (w 0x5ac3c387411226 0x1bec5e687851182 0x1814427877f1256 0x35c1ed850080b7)) (q (w 0x1aec32985018e3e 0x135426b84970d3a 0x23e44898333108a 0x2f343c387410efa) (w 0x1dfc49586fb0efe 0x213c3c288c102d6 0x181402d828d1062 0x16e31b85d90afa))) (q (q (w 0x23e45028dcd1b9d 0x133c3bf877d1256 0x176631b83f10a42 0x1f642ec8bc10fa1) (w 0x15342be805b0f96 0x176658f866480b7 0x25a44bf805b108d 0x1cde2508b5880b7)) (q (w 0x166a58fc3a70a91 0xb2e67381c90596 0xb2c6248dff1a1d 0x35fa5acc4cf0482) (w 0x30fc6f58bc91556 0x8944e14aab9322 0x22ca165cce70596 0x343c11281c9161a))))) (q (q (q (q (w 0xb2e2678b590596 0xb2a150c2a1115d 0x140445642cb940e 0x211426b88930d3a) (w 0x244c1998bcd0ca6 0x339c0eb884f123e 0x1d042678aab0902 0x23040b5877f0f0e)) (q (w 0x140633285b90f0a 0x140405c89f30fbd 0x1814165877f1256 0x153402d84cf0206) (w 0x227c31b804b0afa 0x28145e441038f9a 0x376c2fd89750a42 0x133c08185a519ce))) (q (q (w 0xe82081c54d00b6 0xdcc1f6830f095a 0x40c42342cb8b46 0x15f42a6805b0596) (w 0x16e02d898f12d2 0xe2081cce71a1d 0x140615c82cb8576 0x13ea02dc05b1099)) (q (w 0xfbc6e643db87b6 0x30dc0ab800c8a9b 0x88c453865383de 0x23f42cc489f8392) (w 0x18b431b800d03a2 0x11b461f88bf1a1a 0x227e267805b113e 0x194a453c1571b7d)))) (q (q (q (w 0x32741118c3f0392 0x904664802a8ca7 0x2f845da8dc291fb 0x332a4bac53706f6) (w 0x18b44a949c3818a 0x13341b98af30b3a 0x270e26789751386 0x341278cbf0071)) (q (w 0x3a4062847f06f2 0x13341b98952849f 0x7440e78d05049e 0x73e26789751386) (w 0x93e3168a070b31 0x343412781d11a09 0x1df447c8975039e 0x133c44f86370ca6))) (q (q (w 0x30dc00641cf80b6 0x133c08181c912ea 0x133c08181c9114e 0x163a0e7c05b039e) (w 0x20fa127c0c508da 0x194e437882d11ea 0x194c32784810b1d 0x18dc3bf892b1226)) (q (w 0x16945358103018a 0x133c02d8573039e 0x14dc1bd8730839f 0x227e09382d68b1f) (w 0x47c2878a6d0c3d 0x187c11182d68c3f 0x7ba30fc05b0446 0x14620abc157038e))))))) (q (q (q (q (q (q (w 0x2f8430985e31976 0x30fc0068539161a 0x51c2a04613899e 0x70c2cc851f1ac2) (w 0x3574063803914da 0x24ac309840f08f2 0x187c31b84cf0efe 0x1dfc49586528c27)) (q (w 0x55c006461f8c6e 0x30b40e181ee8ca7 0x194c2078479018e 0x30fc02d822302ba) (w 0x88c0ab41c3993a 0x1fe45e6895e914f 0x203439a88471bc2 0x2cc0638c2d057e))) (q (q (w 0x229c006840f08f2 0x244c64e8c3f0386 0x1b8c47c877f0d6a 0x213c02d86370efa) (w 0x70e0e784cf0c26 0x184e61f82230ca5 0x264430980471791 0x70c025805b1416)) (q (w 0x2d220e1c84f099e 0x48c22846138bc6 0x377a091c5130a32 0x14dc6904653881e) (w 0x51c63047358016 0x254e240864e914f 0x20424afc77f1226 0x2024405880f18ca)))) (q (q (q (w 0x270e47a883492eb 0x27ce495885d1046 0x14e45f086130071 0x56412182648c27) (w 0x1cd4555c00d140b 0x11dc0618d0a95e7 0x2bcc586c40f08f2 0x73c267805b12be)) (q (w 0x247c34e495f8386 0x184c34880ed15e7 0x345bc8bcd18b6 0x1dfc48987df1022) (w 0x1f925a4c77d11f2 0x194c0688b4914de 0x133c2a6846d0056 0x1dfa2a6c7350096))) (q (q (w 0x2de4348465393e6 0x20dc3f18c5b0d3a 0x13545ad84970936 0x3430980ed0ca6) (w 0x1df447c877f1226 0x193c2408d67161a 0x1dfc489895f0a9a 0x1cd4267805b0ae6)) (q (w 0x153631b81cf0386 0x2fc06186130019 0x376c23b83730056 0x30e39a840719ce) (w 0x15cc061854d0c3d 0x70c0e784cf00b6 0x48e23681228187 0x125c24d8d85106d))))) (q (q (q (q (w 0x21720e1c4d509ae 0xaac6ec81c31386 0x187c4ba86510c9e 0x24ac3be88f91226) (w 0x133c09186370efe 0x2d2c5e440d181a2 0x339c6ed847701c2 0x16c2b980d1080e)) (q (w 0x169430a81cf099e 0xce2061c0c314d6 0x22b434687210026 0x20dc6fb883881a3) (w 0x268c6fb88248247 0x48c3bf892b1092 0x288c02d85730c6e 0x19ec41241238186))) (q (q (w 0x133c6fa85cd0ba6 0x244c49584070826 0x18dc2b9877f1092 0x16e09180c300b6) (w 0x16c4378dfb10ed 0x16e4b4884d0186 0xbfa061c255083d 0x2132091c9b10c4a)) (q (w 0xeb4264405b80b6 0x70e42485cd0cc6 0x73e28c80fd0071 0xce6406822f0fc9) (w 0x25ba02dc97f00b5 0x5740d643ad84aa 0x1536003807e8993 0x24ac36c8af90e59)))) (q (q (q (w 0x18564688de88c27 0x11ea307c60f0791 0x32da30fc47713aa 0xe82329c21f0bc6) (w 0x1a22307c36b0c1e 0x184c3a8467b845e 0x14840a8827b15d2 0x934151495f845a)) (q (w 0x8f411d867092eb 0x270e17e84150e5a 0x19c202dc05b10a1 0x16aa4eacaf51a66) (w 0x27ce32e82d70242 0x29be4258193109d 0x2be641d8193107d 0x34aa586c05b14dd))) (q (q (w 0x2c34423417982f2 0x2d260c98860961b 0x12845df89c30d21 0x244c328864f03c2) (w 0xe2c5d98ac49387 0x194432782b104a6 0x2d663f981531226 0x3741c589c31589)) (q (w 0x244c328864f03c2 0x13dc290845504a2 0x1dfc49588e31682 0x2d64586888510e2) (w 0x1dfc4958b4111c6 0x2214438852108aa 0x355431b84f7161a 0xb6418349c380b6)))))) (q (q (q (q (q (w 0x1a5413287011a2e 0x2d6c07a89990936 0x244c3538b411036 0x273c3bf81471256) (w 0x35541998bc10c6e 0x219c44288710a42 0x194412982de85b3 0x1cc408142df9226)) (q (w 0x238c0a982de96b3 0xccc3bf892b1682 0x219c2bb82d90fe6 0x221443885211386) (w 0x355431b8b0d00b6 0x1dc44e42d980b6 0x264a16fc65f04ce 0x12bc45884b502ba))) (q (q (w 0x270e58182d89327 0x90c586c207031d 0x88426489b904ca 0x2ece4588b4182ba) (w 0x16cc1108b0d0991 0x9946b582430726 0x28bc62c86a71372 0x288c00c8bb30cbe)) (q (w 0xd742c28848976b 0x9943bf8d6b0eb2 0x28bc62c86370d4e 0x1f45da89930cbe) (w 0x15dc2bc89c31446 0x270e42682d900b6 0x10aa5dac521139d 0x16c4254be1887e)))) (q (q (q (w 0x170c51e8bb4985b 0x1db4460893902ce 0x15dc00c86370f0a 0x211c616805b0af2) (w 0x2b865678ae0947b 0x6b251eca3d1099 0x59c1068749143a 0x3664340891d0f42)) (q (w 0x28760e48c36923b 0x1a4400b81130135 0x2c2457a83050d1a 0x18c4e38bf70842) (w 0x12a441b81d710ba 0xa2c24084af1162 0x1c1417040178f72 0x271c5fb8b0916da))) (q (q (w 0x37e2210c28b00c6 0x271e3de88730516 0x24fc2108be50f75 0x1df436c88c111f2) (w 0x271c31b877f0f0a 0x196416c44219062 0x10846fd87ea938f 0x1b6435780168843)) (q (w 0x269c3bf87871206 0x16a421087e90f72 0x64424084af1162 0x15e419989c70cb6) (w 0x15dc16c89c3147a 0x14fa00bc84d00b6 0x16e29088e31142 0xb661b2871b0dad))))) (q (q (q (q (w 0x2142210cac70641 0x7d43044017802e 0x23043b685c7146e 0x1c6e037800c83eb) (w 0x32b20b4c40d02d1 0x49428c48cb9196 0x270e27084ab134f 0x35624e3cd8910ed)) (q (w 0xaa448045eb8bd6 0xb1c4654901846a 0x2d6251bc0171197 0x356c5e44a3d86f2) (w 0x4146ad4ac79322 0x1fea4c8c9911792 0x2db63e68b598506 0xe4423f4c2d937e))) (q (q (w 0x316607e8d5a9893 0x187a0e7c1cf08f1 0x193a630c027073e 0x35645634cb79aea) (w 0x32a6654864e997f 0x271a664c15904d9 0x1e4c32784811be6 0x11da665c9670eb6)) (q (w 0x320c20383c11416 0x341600b866f0416 0x271c6db83fb18e1 0x193c1618ccb1ace) (w 0x1dfc64289131952 0x16e41058d050c6e 0x1de2638c0170cde 0x19bc00b4ca986f2)))) (q (q (q (w 0x31c6638884e9997 0x251c682c0df0c3d 0x244c3278481069e 0xd41e086370efe) (w 0xd3c1058c82869f 0x28dc2bb8c711996 0x1cc21a7c84f002e 0x14a4546457786f2)) (q (w 0x31c66ab87e4951b 0x17fe01a80330bfd 0x1fa2685c15d1371 0xe2c29f4d0f8a42) (w 0x5c6438cca9a43 0xdd4066847e990f 0x212a066c0350012 0x84a665c8470b76))) (q (q (w 0xe141d281b905b2 0x16142c386090c0e 0x1d6451188491096 0x18dc3c2876d0efe) (w 0x75c2dc8455101a 0xb660c888b11a92 0xb6464083c10c3d 0x5c560866f0bfe)) (q (w 0x28dc2bc8c87069e 0xd3e1e0837e85b3 0x187a16cc2d91099 0xd401384a706d6) (w 0x15e66e58850874b 0x14418d8caf0791 0x1d6c42388490af2 0x207c4188303150e)))))))))) (q (q (q (q (q (w 0xb642b783e9112a 0x4142f540519196 0x15bc25286e11322 0x239c6948d508bd7) (w 0x15e4181853f0e8a 0x288c423881f1062 0x23b4669808e8af3 0x3dc4aa87e51aee)) (q (w 0x5ac4d984dd02ce 0x1bcc3d088e70cd6 0xc0c2fe8a870e8a 0x207c42788491062) (w 0x214440687cd108e 0xe8c13b80510b72 0x11542f58579006a 0xb642b784f70ae2))) (q (q (w 0x316421740519196 0x129437084391b76 0xc0c6b64579880e 0x1bce1408ba88bd7) (w 0x37f43adc79f17c9 0x14440680b90b9a 0x212416c85711196 0x23b66fe875080a3)) (q (w 0x213c465805110a1 0x14dc0224051908e 0x8fc50d86331842 0x175c34f495589e2) (w 0xc7c34f45498a92 0x1f34290816b0a92 0x3194418454994ba 0x26ce4898cb68d3f)))) (q (q (q (w 0x1a7e40f869f1089 0x32543c2d90ade 0x10345f38ba98272 0x25544dc8d77081e) (w 0x1540a3894497cf 0x2516181826704ca 0x1c8c47288a7083d 0x251411586890e8a)) (q (w 0x42461449458606 0x31660938447015e 0x1fec3d983030de5 0x207c643c7cd1062) (w 0x2f9e00f8be718b2 0x145c04584ab0101 0x49c22380af0162 0x2062b78571003e))) (q (q (w 0xaa44f3c28713cd 0x20c43d987e5045e 0x14842b880810f9a 0x15c400f8c588103) (w 0x204643856f18b3 0x15c45f3881f0ae2 0x2a1c40682d90ade 0x2d6c2a4408180a2)) (q (w 0x244c46087a10df6 0x1b9437486e71256 0x1bcc1408301137e 0x21143e687fb0f66) (w 0x15c405c895515a2 0x2042bc840712ae 0x207c40682d900a2 0x266a040c2d90ade))))) (q (q (q (w 0x213a2a4c0790882 0x1444ab88510102 0x2065378051908e 0x15e604082c310a1) (w 0x1b960408c8910a1 0x1f2c3fc8dfd17ad 0x23b447046f39072 0x27a46a848e190be)) (q (w 0x125c32787931337 0x19bc2dc86f311c2 0x21443728a230586 0x1a7a040c0510102) (w 0x213c16c80810aea 0x1b9622186448103 0x2142379c3030ef5 0x1443bdc84b0326))) (q (q (w 0x33e2543cc8911c3 0x2f5e2bd8d030886 0x187c110850d05ad 0x2f5c32289c30056) (w 0x23741d283bb0782 0xb6433785ff1902 0x2a1c29d804b11c2 0x206427808100a2)) (q (w 0xe964208303105d 0x14a286c04504cd 0x25644d740538122 0x129421c842a91c3) (w 0x1d40064959880e 0x1f42dd8878950f 0x17af 0x0))))))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(2,224854557343762),(11,1144050660432199899),(17,224855228514332),(24,222656339492894),(34,106663500767381),(37,129758010237125),(39,128658296758419),(40,76171219015830337924849850),(41,519989829192404724739403317395),(45,13134545697975621091346),(52,25390246315180194898550802),(57,959373384130732181),(62,1080992568865448047),(64,5111744169699953902657594012901479),(66,100617259638807),(75,4464440851152175808532),(90,104575662488404121520398365),(92,1144037462735388731),(94,1270064574820999191),(97,102761830983068566870712357),(102,67103463608385938268831900),(104,54500619694764619603040166026785554456),(121,210015244001311),(122,208915598368813),(124,115463853326510728799469599),(125,15495688377875262816278),(129,8670969634171584471212),(138,14500852278518685851676),(145,13135613073079688339529),(150,23891075107),(153,10847144907794861588519),(155,1080956278068961333),(158,14094344355),(161,71939794188730202393526444),(162,8523323606392395554974),(171,8707921645471974891683),(178,559603305986690145413538037923),(180,1058466322244468931),(181,1612358492499599401),(184,88255385108873683681992741),(188,788222854529573000),(196,71939646596776409353871518),(198,8855491124145750147120),(201,69827377897575),(202,99516809379987),(222,1342104578082299938),(224,1062952328142102692),(225,70730646521755592179826778),(229,121508518387858),(230,1058459173606678686),(231,557140121178963531837080191150),(236,1085496718316355754),(249,26374594578),(250,233653805047855),(252,1396148323836420118),(253,10920972421984172711944),(258,1040455772025512107),(263,11363865416539444756521),(291,128656485163167),(293,41875712499088505114676239262020960376),(295,586854611315207362461847355549),(303,4464494904794943995929),(315,139651869786294),(331,94905288868076677125980186),(336,8707921670763829485747),(339,11363577187812761837597),(356,13825958071),(357,13825958062),(364,9150634525731852083386),(366,1459212463790161989),(367,9335110968167892402329),(368,1468225710895726663),(369,4464364296557258154004),(371,1085497268072218799),(379,210472778962622732014591377426),(380,195717969240100),(381,164712784203381060304669810682378391371804),(383,12544348966810664149065),(392,8154415753665008828565),(394,9187528014428355731650),(395,1135006073419169829),(408,70126184012814281074090120),(412,12483723315),(422,1148540515224346782),(423,1076488967493869762),(424,75264155603631956639121576),(434,12175256455500821782597),(454,574472490285780533497394913416),(455,111613651992722),(466,1144030867007455301),(468,210015244394575),(469,3219773),(470,36573142359167619555549221),(471,104576178997238185388007450),(486,12101528036446701166600),(489,12987070831177568460873),(490,1657386792662081613),(493,7140240110045289805723028951760968),(494,995412076083191954),(496,71334925383002021839847620),(513,218259165700130),(520,119860996235427),(523,12765570287955625025562),(524,762599174861357561160967536676),(528,2878016373708952977426),(560,14056842373115293614154),(561,1013428673683030152),(564,995395035397914781),(565,76775644937549720843518036),(566,123709890977964),(581,1531273906789957709),(586,1769967986112372780),(603,123709890928812),(605,68010194880097506322563220),(606,139103322218668),(608,139103053717676),(609,16980467925),(610,1135030266232520916),(612,6678514083336373452936),(622,3542202753600092225566),(630,139653010940122),(632,129206710608035),(640,1687739),(644,14020660539477282160760),(646,873797845458894999),(648,72846488539943021856555169),(654,8892344074404938457248),(662,1878059874593038386),(663,986394981894955163),(669,138554573168874),(676,9187437915495692705928),(678,954852741670437013),(699,8781708649257691111597),(700,623992208215326404131262226535),(705,90069069184355891866329122),(711,1071985918628880557),(712,8670969635271498817722),(720,16980517099),(725,139104396091548),(726,16980517037),(727,1058470171340456117),(728,563012083210911804),(746,1751970081485447198),(748,115463336817676664395079716),(754,140203907670238),(756,132504977023134),(757,107603032057855374235705417),(765,112161730027669),(766,195728505659460),(767,1080995317913796767),(773,8191340772507579359426),(775,40047719724170117953834380880804102340),(777,126034132639500296744484900),(778,1860098253917085794),(783,67103500542403732950991004),(785,8892393607402762928297),(789,235302065684530),(809,8892389113150460780705),(822,954862088324022309),(824,213859441066002),(825,8120975428),(826,216058464321554),(827,16980222155),(828,218257487577106),(829,1860040527677186101),(830,224855362748446),(831,27985420380),(832,572015983461122086),(833,1661881595122647120),(834,187473309876274),(835,98966449619093),(836,227055728476210),(839,3318025),(840,213310356422684),(841,167680623869980),(842,217708402933788),(843,990912328639266975),(844,222656205258780),(845,233103042428978),(846,213860246470686),(847,1008922878186332263),(848,217708537167902),(849,231453774987314),(850,16711950420),(851,12550840484),(852,3252501),(854,6287821823396858951391669190328338),(855,3514649),(856,3219739),(857,208915598368821),(858,3416379),(859,129206710583459),(861,520009945263184042463282894520155323465752),(862,3219749),(863,3252517),(866,3252519),(869,3481897),(870,3186987),(871,3219755),(876,3416373),(877,3449141),(878,1013431976714764441),(879,25692699261632521009700884),(880,1013431976647631002),(881,3383607),(882,16711950537),(883,3449143),(887,3383611),(888,3416411),(889,3615944689500274778167),(891,481935193612558386),(892,4575134837390646280220),(893,195719982325801),(895,7220775528777968399707712914792476),(896,3252549),(899,3252551),(900,3318087),(902,1080966177231274111),(903,3449161),(904,3481929),(905,3514697),(906,3187019),(907,3219787),(908,129206710624419),(909,873797844385079445),(914,544986138151632969),(915,3449173),(917,3615976219646274117682),(918,229254751731762),(919,3219805),(920,1071985919098699949),(921,102265051635863),(922,8707921669112951423148),(923,1711436583582261277),(924,2892123),(926,4464621025928227291209),(927,8458299659202765819438275137781796),(928,3514721),(929,981894675970039877),(931,66527030607908),(932,3449189),(933,2924885),(935,544996034964029478),(937,69827109437534),(938,4685936919366223913033),(939,2535573579607483251076209956061234),(940,3416427),(941,228706942279783),(942,3481963),(944,3187055),(945,136904701452441),(946,115457101750653247637798942),(947,69826572566608),(949,3088753),(950,3481969),(951,9408897943914786971846),(952,1612349146650828835),(953,136904701550793),(954,71939757254721205549359317),(955,1008926177526521949),(956,76171182144862937689981130),(957,139654083879015),(960,8560311681679344820360),(961,562982392772861993),(964,14295670931),(965,76171182144862936817508547),(967,229256563482677),(968,8781713157805590323373),(972,92367097372725),(973,1711436584052023349),(974,124259109609619),(1091,7158151949999737569426),(1092,8523301092793580413097),(1093,1603410122418716726),(1094,544989436484976690),(1095,196271214649397),(1096,22885146716),(1097,215509513912350),(1098,16711950549),(1099,68312389428000567644946627),(1100,1008922878186094661),(1101,9408897944465281007823),(1102,139104127639708),(1103,15100936345),(1104,3136257270044453732370),(1105,2804202360970796040210),(1106,25692477869176789232009237),(1107,12147007509),(1108,1720503709039730782),(1109,1612350796187099174),(1110,216059135492124),(1111,13020651699),(1112,139103053766828),(1113,71333264977858310329139362),(1114,14698569890),(1115,129208120131762),(1116,11437445227251558137897),(1117,3481957),(1118,441402796966223922),(1119,999920078253678739),(1120,3481959),(1121,2941239),(1122,8264952076524132671509),(1123,8892389116999288766630),(1124,3088741),(1125,17114734811),(1126,441403347124789321),(1127,1958111),(1128,3383659),(1129,3121515),(1130,199018987479114),(1131,1085495069048692899),(1132,132507192058014),(1133,1071985917487964323),(1134,16040648862),(1135,2711877),(1136,210564866121813),(1137,23891599396),(1138,1603335349118509092),(1139,3383655),(1140,99517346414740),(1141,136905372786904),(1142,108509283651169528056758379),(1143,544968543952085028),(1144,179775386009630),(1145,4464440851153048338457),(1146,195719982653513),(1147,544996034964373574),(1148,3383679),(1149,25301082206),(1150,8080592741425252499626),(1151,572023680713678904),(1152,4612149921628291506217),(1153,3416405),(1154,1607831801718931476),(1155,1932090974889607188),(1156,25703686200),(1157,27918278712),(1158,16174620832),(1159,210015244525659),(1160,4058747620859293614118),(1161,3416445),(1162,3121529),(1163,563016480049299512),(1164,16711999657),(1165,8117540287063797637315),(1166,39881586526898230883233467332702298206),(1167,25636626511),(1168,25569468472),(1169,3449209),(1170,136905372664009),(1171,589327771199949475862355165379),(1172,16980517025),(1173,3416421),(1174,572023680512278584),(1175,13825794206),(1176,1040432131384615062),(1177,8523817070),(1178,140203236507855),(1179,8781695141208057634985),(1180,1612358493171146790),(1181,196819494158374),(1182,196819964190790),(1183,1612358493171146822),(1184,3121493),(1185,1071984270166769859),(1186,815205414328746057),(1187,9408830389920309264538),(1188,129754117546148),(1189,1720444883556876367),(1190,12101573072443377524744),(1191,11363446581224343371796),(1192,28186746972),(1193,25503178877),(1194,8671005658018787795112),(1195,140203907703006),(1196,1121520016971964612),(1197,69827377872988),(1198,13577312585144928174089),(1199,38387342839913744695730217),(1200,544982289659494429),(1201,7748648061243099940566988172492855),(1202,1013428673683046536),(1203,3448953),(1204,8523817054),(1205,3407993),(1206,3121273),(1207,544982289659494420),(1208,950326047533465620),(1209,1044930232648499336),(1210,102815747039386),(1211,124830483250803464863735902),(1212,13135613054937746448420),(1213,71939646596776409353797790),(1214,1085491220154228889),(1215,16980517083),(1216,8892375605649106927791),(1217,121510263562434),(1218,136903761068104),(1219,1067481769648562348),(1220,8781695141208057569443),(1221,70730351788226115544768659),(1222,8560329682332281020552),(1223,16980517077),(1224,8191345281055881461946),(1225,9335047917223353327768),(1226,1607835650211070020),(1227,1067476271016558792),(1228,8389599324),(1229,15533212478832299540590),(1230,68726054158404),(1231,563003836001329225),(1232,4464526443738177142804),(1233,195719647109193),(1234,25302106204),(1235,1013431976714698909),(1236,23891632196),(1237,195719647109197),(1238,195720251088973),(1239,208915598680149),(1240,195719647043657),(1241,1878139598112718973),(1242,1657386791789469744),(1243,1657386792662081609),(1244,12282405028),(1245,196271214919740),(1246,68726054158372),(1247,11438017255881013788728),(1248,4685981960310568501284),(1249,1148541614736146589),(1250,441399498230013972),(1251,9298212978621948969053),(1252,23891632164),(1253,16980386011),(1254,8781690634857772146851),(1255,8120975396),(1256,17114579055),(1257,17113669727),(1258,124835942883499305475727394),(1259,1720444884228071518),(1260,17114587355),(1261,1531277205727518793),(1262,128106796474565),(1263,11363464596172608708628),(1264,1071986469458731210),(1265,65289853509024612403929224),(1266,1932094823381745732),(1267,242661940067096224629841535001),(1268,3449191),(1269,9372026982009962094644),(1270,12987016787982040137801),(1271,93090424309049696622772249),(1272,7969930299079226622021),(1273,1139543211641274521),(1274,1612350796187099206),(1275,128658296479812),(1276,3121505),(1277,572023680713678942),(1278,136355147202757),(1279,68727597662264),(1280,572025879535534172),(1281,7969952806079697199240),(1282,12148088995),(1283,25637544063),(1284,8781695141208057520291),(1285,14832083065),(1286,572019281996005446),(1287,140203505017054),(1288,837767947586076827),(1289,117110136520851),(1290,563012083211010128),(1291,1135030265627426884),(1292,563000536661114953),(1293,12282405012),(1294,1058466321506082963),(1295,11363464597822077575204),(1296,128656686538949),(1297,15705358435),(1298,102266796671027),(1299,16712081577),(1300,1531274456948449353),(1301,13577312603838907949129),(1302,72846488539929276753395888),(1303,131957302050973),(1304,1414163272303042586),(1305,13135540992945058021412),(1306,167680758104094),(1307,1117025214377279707),(1308,8892402627797768020144),(1309,136903694819497),(1310,589330491430671611160809824443),(1311,117111008960665),(1312,563016480385097784),(1313,572023680512303195),(1314,208915598680155),(1315,7416352313939464470676),(1316,116560313409685),(1317,136902687924377),(1318,11437233557518980358191),(1319,56628540252201),(1320,2804125800877313556508),(1321,208915598680141),(1322,1085498367650930864),(1323,58488567395540523664531307707026997273),(1324,229254349103172),(1325,122608030015637),(1326,210015244525599),(1327,11437481256048577101871),(1328,1711436584051974173),(1329,1711436584387518493),(1330,1067481766225600674),(1331,8781713157805590569165),(1332,15385147538217070002205),(1333,132507057873052),(1334,132507192090782),(1335,138554572267623),(1336,7969898756286897660052),(1337,68727597400120),(1338,1062978720179642575),(1339,74961702850860255914098888),(1340,16980517040),(1341,65289632134584929007206536),(1342,8080547705428777451682),(1343,7969898756287098986646),(1344,65289853509026811628535944),(1345,129206912049330),(1346,139653010940079),(1347,959373385405841557),(1348,1603421121025130564),(1349,37782510954696409239478325),(1350,1630365194696581194),(1351,126458804101314),(1352,122607761555607),(1353,8338932739496235008195),(1354,5111756551216446610158013136617644),(1355,8670987650768714547362),(1356,8892402629447102578844),(1357,72846562340430663319314588),(1358,1071983718196175011),(1359,9371954915616207380573),(1360,89464975092337560468619289),(1361,819747501359702073),(1362,117110136520861),(1363,195718774595620),(1364,8560293671679284551816),(1365,106664775983250),(1366,1396148323836420134),(1367,139653010899039),(1368,1053962723422412959),(1369,102266125508775),(1370,16980467868),(1371,1884259),(1372,126458065084500),(1373,15385620501941931622450),(1374,1531274456545771597),(1375,1531277205324841037),(1376,16980336797),(1377,16711999689),(1378,29017651170518961221894172),(1379,67103500542409780936261790),(1380,9335070430275298705603),(1381,210563054059570),(1382,572011035054719026),(1383,1878054926186668085),(1384,16711852185),(1385,16712081639),(1386,16712081510),(1387,1139527817135734856),(1388,195720250826793),(1389,206716306628649),(1390,23892672548),(1391,8560329705973391835302),(1392,38387453497865138430500917),(1393,12544222869319833788441),(1394,11476992165),(1395,111230030895666736187424874),(1396,13208440772759499759657),(1397,1878059875398467634),(1398,1085498367919390893),(1399,13577375657532494454857),(1400,69827109306424),(1401,1752110270291230750),(1402,213860716535842),(1403,210015244656743),(1404,9298239993616939147348),(1405,210015244656747),(1406,1085496718383702214),(1407,16980336853),(1408,128657827389637),(1409,16980467931),(1410,195717633581097),(1411,1040455773703495846),(1412,216059739791394),(1413,12101424440460393652249),(1414,126456052375714),(1415,1071986469458731178),(1416,1917027),(1417,128651384201327),(1418,131957099847791),(1419,13020618931),(1420,136903762026520),(1421,4464526443736432287763),(1422,6896259451301740873991538648252436),(1423,13208364209366475874383),(1424,999920078253867035),(1425,12544168821175697711129),(1426,76775645036653097337471014),(1427,1121519466812538904),(1428,8855491120847215517792),(1429,1477227411921223688),(1430,8117553796212875280533),(1431,8855473082259450224692),(1432,128654940856372),(1433,123159530414173),(1434,116556621914203),(1435,1531274456545533971),(1436,1085497268139327661),(1437,16711852056),(1438,8855473099851636269140),(1439,25569517662),(1440,1035927431708745864),(1441,1531274456948449348),(1442,119855156830301),(1443,549711876443420933127109247128),(1444,8855446031524493582432),(1445,13624737989),(1446,8117540287063797620936),(1447,8892344074404938457247),(1448,752757008528485589079187308552),(1449,4612194978517903704137),(1450,563003286044246096),(1451,178675740147740),(1452,100063678767145),(1453,1711436584387567645),(1454,1747605571018432571),(1455,195720251088969),(1456,752757008528485587979675664392),(1457,16980386005),(1458,210015244656687),(1459,481930243662561321),(1460,131407344656581),(1461,16980467937),(1462,100066833408057),(1463,195728773652521),(1464,13624737991),(1465,9187518980837935972488),(1466,15504007314),(1467,229253677752355),(1468,208915598319661),(1469,121509659377820),(1470,14020534401300226113595),(1471,66527030583337),(1472,1878034033720860708),(1473,3023205),(1474,8744810636067416064154),(1475,544997684701429816),(1476,99517749108905),(1477,14020561426200216445030),(1478,995398333932847261),(1479,1873557925038669862),(1480,170980635459634),(1481,25569280068),(1482,138554371817629),(1483,117110136520857),(1484,195720250826797),(1485,990912328840634522),(1486,581901641568073349944506171554),(1487,209463542431794),(1488,3136257265096450080786),(1489,1603468390025469972),(1490,26106159122),(1491,16912425052),(1492,106663836426386),(1493,720663361822556296),(1494,544989434740121641),(1495,63475763668198435427893396),(1496,12986944727638283100185),(1497,76473044588315128014119048),(1498,8121016356),(1499,115463853326510728799469615),(1500,8389599292),(1501,1720444884227989583),(1502,66527030820914),(1503,2804179850670448672796),(1504,68727597703253),(1505,544994384287301682),(1506,208915598581837),(1507,1148549312391266462),(1508,990912328840544404),(1509,11437233557518980210713),(1510,229256563843149),(1511,14021128846211247677481),(1512,106664776065170),(1513,1071985367463542883),(1514,3136320334183736295454),(1515,76775645036653097404719207),(1516,14093884482249371795486),(1517,13208364209366475989071),(1518,1531292598890307604),(1519,1878054926387961875),(1520,8117526774615044030617),(1521,8892402629997261234383),(1522,210015244607591),(1524,4612231004015783723076),(1525,93091900048575592447320089),(1526,210015244476447),(1527,1711436583984922653),(1528,8892402627248079167657),(1529,136905372663977),(1530,25692699261632521009700889),(1531,1387139475112747028),(1532,107598198317291039032049682),(1533,1148547113099509926),(1534,8154442768114672550034),(1535,1008927823371681944),(1536,16979861661),(1537,1139542663026786469),(1538,102266259726501),(1539,69827109331035),(1540,66527634800690),(1541,130305551278274),(1542,8855491124149307170868),(1543,66527634686008),(1544,76171071441878296795906217),(1545,1085497268139327657),(1546,8781695141208057569449),(1547,8892344075504718618825),(1548,4464553468634677575730),(1549,16980517089),(1550,117110539198617),(1551,954870333856481429),(1552,8486326530506013032598),(1553,1085498367919587497),(1554,8117553783566612283539),(1555,124258908332213),(1556,7969813182946242404488),(1557,130307363242181),(1558,11438017255881013788793),(1559,4169459610499949437001),(1560,67103500542408131735937186),(1561,1062978719843958959),(1562,208915598630997),(1563,120409073991827),(1564,66527030706212),(1565,12986944728738600050713),(1566,3615944689500274728985),(1567,1058467972988494019),(1568,124259512377522),(1569,1711436583582212125),(1570,837759151493054619),(1571,13909417057456738754619),(1572,8191349784655307579546),(1573,8301994199406469128328),(1574,206724830904422),(1575,12148162597),(1576,229260322553963),(1577,13135613095070390722633),(1578,878300893853974677),(1579,25300885572),(1580,75264524651116615788052633),(1581,210015244574767),(1582,8121049124),(1583,113263322398919),(1584,71637046152936537535758494),(1585,1013430326977437892),(1586,563006584780398665),(1587,819753550150434983),(1588,959366238378950809),(1589,1720444883556900943),(1590,563016480385048632),(1591,12987079853770187432016),(1592,14020534418896506486909),(1593,1008905283852820539),(1594,1711487719396319329),(1595,131405465313438),(1596,8560194570494699421849),(1597,8560194570494699405465),(1598,8560329705972250853542),(1599,70125667485961969869537416),(1600,1080995317913796814),(1601,17114448046),(1602,140203773485230),(1604,17114685662),(1605,140203907735726),(1606,17114734814),(1607,76170591776986187913904325),(1608,131956429430987),(1609,9298167940976408666268),(1610,623994323614149800849548394705),(1611,68726389702724),(1612,23891599428),(1613,107212988154007),(1614,1135030266232471725),(1615,67103463608383188885553298),(1616,837768498012176421),(1617,8486340043504723755066),(1618,563003835665760306),(1619,1053963822665654466),(1620,623994324130717185557332091084),(1621,136905372737737),(1622,17114448030),(1624,4685968444563615531058),(1625,8560329681232299581576),(1626,8892402629445894406300),(1628,8855247873140889280564),(1629,123708883976353),(1630,563004385421598793),(1631,70428120337833205308014750),(1632,2089166),(1633,544994384287326263),(1634,8892235963821471350937),(1635,8892402629995650449564),(1636,99517145047188),(1637,131956831281259),(1638,102266125508770),(1639,71939609590682877617750162),(1640,71335294344902343740719266),(1642,9335052420823920246940),(1643,9335124487216131555484),(1644,815246101829623961),(1645,130304276013204),(1646,72543851211628798138712224),(1647,1067470223769706644),(1648,140202699612334),(1649,1067452629435916436),(1650,1139510223473844372),(1651,121510733455532),(1652,9408884439712907468966),(1653,1085494517682479270),(1654,195719982391341),(1655,9150593986731289845845),(1656,8597223183125627551913),(1657,210021754331227),(1658,17114603743),(1659,17114710241),(1661,1008875044128645176),(1662,2089014),(1663,138554573111423),(1664,99517749076131),(1665,1121528264047001753),(1666,549711876443371380334719647899),(1667,71939757254709658328064167),(1668,8781708641010212880551),(1669,100617462063273),(1670,71032583247640519694049452),(1671,126455917600820),(1672,1040432131183288470),(1673,918833841732681881),(1674,1148550412171067550),(1675,13020602547),(1676,815246101829664916),(1677,8301994215350193037460),(1678,114912388505794),(1679,1080961229026295973),(1680,195719647174733),(1681,22971509232241996432949276),(1682,131407411994782),(1683,13825925278),(1684,1687735),(1686,70125519893996081396629640),(1687,100066833784994),(1688,99517413531796),(1690,14630428755),(1691,1531343726248108100),(1692,70730278001253668527489173),(1693,1085494515132055688),(1694,13208350698567593484329),(1695,1616852746546987050),(1696,58829375569970),(1697,29017651170518961557438492),(1698,842271547012087957),(1699,1058461374173585554),(1700,16644915268),(1701,23892672580),(1702,14094915893435122303044),(1703,66527634685988),(1704,13208922725544896036974),(1705,8121049156),(1706,9372081032906099441784),(1707,14020534418896506036277),(1709,102265185853589),(1711,127007687327907),(1713,8781690634858577576099),(1714,113263121064133),(1715,9298167936026860560442),(1716,128658296529007),(1717,8117553791813754970268),(1719,9298240000219713241181),(1720,28186763358),(1721,1603420021513486404),(1722,138553499222109),(1723,16711950489),(1724,8117553799512148492474),(1725,120960977551519),(1726,628949711139082007739427618984),(1728,7859231810341714550933),(1729,100617461989524),(1730,945824577209183896238725251100),(1731,1144037463138140328),(1732,8634085149369223168093),(1733,126452360945775),(1734,210022828916863),(1735,13825958046),(1736,127007687401635),(1737,124258908332179),(1738,544994383347769397),(1739,1017928977527300258),(1740,14094393464882962882654),(1741,120960977641631),(1742,131956831412345),(1743,8634112146777865838632),(1744,1085497267535339696),(1745,76776087758507574543581310),(1746,13208377722364716572713),(1747,4685981960310501318729),(1748,990912328102068378),(1749,986394983572717723),(1750,5050909321196418182810300444950690),(1751,7822239208911122407465),(1752,1603410122285318212),(1753,1716000112969580612),(1754,623994323983093685673897484412),(1755,8265096208206829166646),(1756,123710025195694),(1758,16913465565),(1760,8265096218101628436561),(1761,67103463590368790980288686),(1762,8633918497494467362970),(1763,4132421980222996709406),(1764,614085967448973810198726082741),(1768,999919527893114955),(1769,8191345281054673428652),(1770,67103463608385938268840115),(1771,8265096218102433816648),(1774,810731503931039785),(1777,99516809453721),(1778,873798943896707223),(1779,3137899),(1781,8117553797861740028051),(1782,1085491219281576092),(1783,8633760840166997958697),(1784,208919289897019),(1786,126038708035597594008600683),(1790,126038708035581651089997931)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2438119,get4 yy_s2438119 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2438119 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ec5f3c43d0c89 0x321e04082d900a2 0xc342db842919b5 0x2d2c305804b08ee) (w 0x32be53788508c17 0x101c3054cb780a2 0x1914212826c8c17 0x321c16c8ce702ba)) (q (w 0x15d430589910102 0x20416c8051190e 0x10961cf85b68103 0x207c15489bb11e9) (w 0x187c24088310fca 0x320c1e083bb1386 0x19bc16382c50d3e 0x213c4068081196e))) (q (q (w 0x1f3448087fa8c17 0x328c2ba869f8fca 0x182c42782d90aea 0x1a5a305c0810af2) (w 0x12944ac8cbf1696 0x88416b48f5880e 0xb1c65f8bff19ce 0x1442bd88f515a2)) (q (w 0x23d616c860b196e 0xf224ddc04b0855 0x3f465f49c3865e 0x318c1a485190dc2) (w 0x1a7c65140fd894a 0xb6447a85750af2 0x1d446d243498102 0x9ec644873f10ee)))) (q (q (q (w 0x148411782c3100a 0x21f43ec87f1062e 0x3f46be83491032 0x14447a843d0aea) (w 0xb6430584070102 0x337401a8c2880a3 0x1eaa040c447024e 0x26fa07ec27b050e)) (q (w 0x211a13dcd511186 0x12403f405180a2 0xd260f68cdb04ca 0x2b0432d88b11a06) (w 0x1442bcc97f0cb2 0x35ec30f460b85b2 0x19140528cda8c3f 0x196c4c98bb31162))) (q (q (w 0xb64305869f8cb2 0x1cfe6c3860b80a2 0x2112342c6850835 0x20c4290881f185e) (w 0x20663028b0317ae 0x2c0c511807d185d 0x2174412807d8c0a 0x212a461c83710e2)) (q (w 0x15c442588c31032 0x14416c873f0aea 0x187a39fc0511396 0x11fa30fc657145e) (w 0x195e004840f069e 0x4a240cc97f00a1 0x7ac32282d70892 0x32041e0861f1162))))) (q (q (q (q (w 0x19645608b03058e 0x1cfc02882d90cde 0x195a40cc8190af6 0xc0c342404f809e) (w 0x244441b88250caf 0x29c1fd81ad02ce 0x7b40e582d708fe 0x1204458804f0442)) (q (w 0x11341e0861f18c2 0x28943228a231902 0xb0c32c8b03058e 0x182c028866f0b72) (w 0x20642b8873f0aea 0x2bfc02889cb05b2 0x2924054405180a2 0x1460288642814f))) (q (q (w 0x1fe02380e100fd 0x219a0e5ccbd133d 0xb66432885d1692 0x6cc0da81391619) (w 0x7b4288460b844e 0x6d409c816305ae 0x1f32288c2270366 0xa1c5fa461f93ce)) (q (w 0x192e223864a8d0b 0x167239fcaf91081 0x199240ccc33180a 0xc0c40448c38f3e) (w 0x171c0b7854a91eb 0xc46214831082df 0x2a6a1b2c38506c9 0x14d44e643858a72)))) (q (q (q (w 0xd36086834c8b8f 0x13222c8c591187d 0x14a469e44c98442 0x27362148d389223) (w 0x2e120b7c52b02dd 0x9466c452b8482 0x2a6e29a8d629493 0x93a560c2411b89)) (q (w 0x19420e424f804a 0x33b4456849515f3 0x126420e4b49957e 0x144426406580ca) (w 0x2e161cc83f68933 0x190a59bcb3700b5 0x15c44bb4bb38aea 0x2e43c683cb044e))) (q (q (w 0x213c6ba8d571516 0x133c4ec8851108a 0x24924bbc25112fe 0x25dc4064bd78892) (w 0x4b41d3842092ef 0x1f449c893f0c0e 0x244c3b68c71109e 0x10041ff874913d2)) (q (w 0x2b843d0879f0f46 0x211442585c30cc6 0x276440688511062 0x1264267825112ee) (w 0x25de5258824874f 0x186a1d3c3a7108d 0xe9a4cbc621132e 0x14445f943a7956e)))))) (q (q (q (q (q (w 0x207c00e861f0a23 0x8bc12887b31956 0x279c40f461f8552 0x15c42b787b30f9a) (w 0x187e154822f0c3e 0x15c400f8d271851 0x192c093844717ae 0x13843bd88310c3e)) (q (w 0xe9c42784e309be 0x20341d389cb0932 0x21341d3cab7108e 0x187e4fc89ec8933) (w 0x15e23bdc9d900a1 0x238433345798d3e 0x2144422884f0d3f 0x1dec4188579099e))) (q (q (w 0x15e4657477b80a2 0x12643bd87e491c3 0x6c40fe818e8933 0x126442641fd836a) (w 0x1dee11a8acc8933 0xb5a223c4471851 0xe40e1821f0ca6 0x133c22a8851109e)) (q (w 0x137c2bc84e109c6 0x211a0e1c84700a2 0x14427081c311c2 0x194e29b8c408387) (w 0x2e7a470cc9d0849 0xdec6e149e7845a 0x44e08984fc93f3 0x682566c22d0d45)))) (q (q (q (w 0x1a2c3488015029a 0x53639f8836802b 0x1e7a39fcae5186d 0xde46d44ae198a2) (w 0x2fce2b78642973f 0x292c16b82bb17fd 0xadc3fd895f0f9a 0x1f94458881f03d6)) (q (w 0x15e432d807d1092 0x212c5378b030cb2 0x211c41886350932 0x2c2203ec851108a) (w 0x207a2bcc89317ee 0x211c4188c6517e6 0x211403e897f109e 0x1f631a8499057a))) (q (q (w 0x31fa5fac39d0631 0x11e2175c35705d6 0x217a619c47f194e 0xfda620c82316be) (w 0xfde1ac8357072a 0xa8a35bc24d0d6d 0x5fc0d94c618406 0x9f44f7417f843a)) (q (w 0x9c01285b698c7 0x1fcc65c87f098cb 0xaf40284c718fd2 0xcc01a89f898ff) (w 0x32062368d0c93f3 0x321e3dc81930f79 0x272c651ccff10a1 0x256c4284ca780fa))))) (q (q (q (q (w 0x32de00e81b4995f 0x1f92223c127088d 0x374a0e1c3a70386 0x7b40b143a788da) (w 0x93e1278a6a9973 0x15c4288864b0039 0x494307802a8a23 0x11b46e98519065e)) (q (w 0x183e1f48aed0096 0x1fdc413895f0f91 0x35424afc7e1104a 0x257c2f5874511ce) (w 0xb5423685188bd7 0xfa426f8621044a 0x21446b485ea91cf 0x93c30788e68bd7))) (q (q (w 0x36e441885eb0bc2 0xadc15c85110072 0x93e653807d0576 0x182a2f5cc590c95) (w 0x1fc1518ae50ae2 0x99c15b85eb003a 0x329c12782410d4e 0x1f431a81c300fa)) (q (w 0x93e2dc895a8387 0x161a2b8c22d1595 0x32ac65345eb8a52 0x34320e1c07d0386) (w 0x31e2305c029094e 0x138463f460f8aea 0x15720e1c1c300fa 0x15624afc55b078a)))) (q (q (q (w 0x1562565c3c1077a 0x219a62cc55d18ee 0x16f441c4b299652 0x329e3008dac98f3) (w 0x32ae66785f30071 0x15742ac82090c01 0x1f6c34287c0997b 0x1fce420882f0fe6)) (q (w 0x1f8c3f089eb185d 0x209a4f5c7e70fda 0x22bc3194c2f954e 0x207c1818830997f) (w 0xedc2b04cd39b66 0x193a1dbc3a10776 0x334e6d18db519a6 0xd4244bc32b112d))) (q (q (w 0xbb40064cd98652 0x11dc23c80c918b2 0x33b6181881e99bb 0x199267cc40f1b25) (w 0x16f429185851bce 0x349e10586009a1b 0x316449788dd0ab5 0x262e624898a91bb)) (q (w 0x33e43198dd50019 0x238423b4c49916a 0x29d60e18a7506f2 0x36b2624cc490a01) (w 0x7141514cf9877a 0x34ce12688b11a57 0x171e1e083bd0b8d 0x18cc32d846f1a65))))))) (q (q (q (q (q (q (w 0x592699cc49049a 0x11dc23f8c9d053e 0x236a0b2c24d184e 0x33646694d398be2) (w 0x2b2c0be84770902 0x323c64a81c312be 0x154c2a883c8991f 0x5960e1856b02ca)) (q (w 0x334c6b78d0d138d 0x15a46d1816506ba 0x325453a8c8f0ad6 0x312428081c3184e) (w 0xde469c41659a66 0x19942b889ea94eb 0x271c6db85230b7a 0x368c6698db51ade))) (q (q (w 0xd4417a8a168ae3 0x15c4194897b0776 0x257c0be81390d4e 0x29d41fd8037006a) (w 0x11bc1db43518386 0x4ec15188fd08ea 0x15c4353815b0272 0x15ac2b483150a76)) (q (w 0x5941fd8a7506a2 0x2c1268d33056e 0x59628081c31892 0x19621a8cb6f0f99) (w 0xdc1dbcc3714ca 0x14d4299800d0a62 0x15c628081650386 0x32744f5c1d5186d)))) (q (q (q (w 0x14c400688bf0ae2 0xdc0b285330a6a 0x23720b2c1c30a02 0x70c2b185718576) (w 0x29c2264a1782ca 0x188416a86490546 0x347400f80930d4e 0x5f40c38139027e)) (q (w 0x179c4af897b0ab2 0x93446b8a17006a 0x158c62480070016 0x22fa053c1c302ca) (w 0x27aa4c5c0cb1316 0x22fc4c58c9d006e 0x18b429a853116ea 0x70c0b2897f014e))) (q (q (w 0xe42f98778814f 0x365a0b2c00d06f6 0x28740b249eb93f2 0x272c3058c8113d6) (w 0x59645a81c3014e 0x32aa2b8c5710385 0x15c42b4832d0576 0x70c0b280070016)) (q (w 0x15c65b387c882cb 0x182e41485bd104d 0xbb46e1803311b9 0x22d465e898b001a) (w 0x329a4f5c1650386 0x11e4176846d1292 0x5844e5853b08fe 0x262c006856b184e))))) (q (q (q (q (w 0x70401c80c9056e 0x262c0b0800d074e 0x27ac29d856b184e 0x29c4e581650386) (w 0x27246174161916a 0x9346af81c28383 0x4e4693856093d7 0x1904221832c93f3)) (q (w 0x51250eccbd142f 0x15a419682bb13f2 0x5940b0800b143a 0x16620b0c0a70386) (w 0x285a0b2c1c90b4a 0x177457e8165074e 0x142c32049f98ac6 0xb2c2b182191302))) (q (q (w 0x262c0068cdd074e 0x5844fc8563116a 0xa8a10cc1c3014e 0xcb42ae83a7827e) (w 0xe406486410886 0x864005824d11ae 0x29c0e181610ac6 0x22d4236847682c3)) (q (w 0x29d41bc85f10aee 0x142e0a887c88433 0x28ec00d46418606 0xc64325844306b2) (w 0xcac17985590776 0x11fc25380cb001a 0x22d40e18acb08ee 0xadc1e08cf88633)))) (q (q (q (w 0x225c00680cb08fe 0x22d418c853b0096 0x58410c80371396 0x336218cc1c3014e) (w 0x31e441d489787ca 0x26064f5831891af 0x34aa1f0c36b07c1 0x11b6126846d08de)) (q (w 0x7bc0a381c11589 0x1464092802b038a 0xf2c1c4820d03be 0x1944303860901ba) (w 0x1e8c3a489130eda 0x256c33287a10f3e 0x212c3f98b1309ee 0x23f20e2c53b109e))) (q (q (w 0x714353813b02b6 0xadc223846d07c2 0x15a418a853b003e 0x26041fd89190c86) (w 0x272c22a83190016 0x29c0b08219006a 0x5860e18ad30386 0x7c040808300a5)) (q (w 0x12ac4c186a7112e 0x32c45f873f056e 0x14e0e18035001a 0x2464029898b16e9) (w 0x14d4299862f0c5a 0x29c0e181610a62 0x2062f388e680a7 0x158c040898b0019)))))) (q (q (q (q (q (w 0x14cc29a853100a6 0x70c05381610c5a 0x15a41968a9c80a7 0x20601c88dd0416) (w 0x20e1e183c70ab1 0x29e0e1805311ba 0x32e02984df1b1d 0x2a1458382b70315)) (q (w 0x15ac02980cb09e6 0x70c6c881c3014e 0x2041d38b06814f 0x10342078473001a) (w 0x14c0e180a70c62 0x29e2de884a8103 0x206029810d0101 0xf1c2af89190315))) (q (q (w 0x14c2798a850786 0x32c0e180810a6a 0x1a9c1db8cd282c3 0x34612873f0902) (w 0x14d42998053150a 0x15ac06580810a62 0xadc0e181610ad2 0x14c08681c315a6)) (q (w 0x332040c2bd00a7 0x32e23f847701c6 0x3162066c5f30b3d 0x31f20b0cacb05da) (w 0x17cc60a41c58306 0x2b645c186068433 0x13a463f431587ae 0x13a449a43199982)))) (q (q (q (w 0xc641d3ccc1065b 0x2d2c615859e8633 0xf2e5a5859b076f 0xf862158b4b1af1) (w 0x28f423f85371b55 0x103627485f506f2 0x1032207c74911c5 0x1da4515440d880e)) (q (w 0x9246af44479bea 0x11be299863288db 0x30cc23f82ed1285 0x1cf44164473820a) (w 0x244c327887d10ca 0x220239ec6370efe 0x20ac431887b16a6 0x1cf624084af0e7a))) (q (q (w 0xe239fcb7d101d 0x2b9a196c32d020a 0x1e143ac876d11aa 0xaa42d847f38efe) (w 0x220440b87ef07ae 0x18dc415886310f6 0x235443b45b18fe6 0x11e4162832c8fe7)) (q (w 0x36f2196c9d9080e 0xc641968897895e 0x11ce01a8472865b 0x14c467385771981) (w 0x37c442748bf8bde 0x239e406877f1226 0x372457f824b0c6e 0xc6419684e1080e))))) (q (q (q (q (w 0xcb418c89fd069a 0x138426783190e7a 0x6d40f6861c8497 0x87c4cb473d8446) (w 0x17b651b80390bda 0x13ac274832d0632 0x18da125c24b09c2 0x1e413648fd98ae)) (q (w 0x244c359884e926b 0x18dc2d8877f181a 0xd7418c8dc9101a 0x101c23b8aff057a) (w 0x11dc5a5832d0496 0x19ba2d8c4070496 0x92c23c81051a2a 0x16c62d882c5080e))) (q (q (w 0x12bc4c0c481174d 0x6d22d8c5b11307 0x111a111c22302ba 0x2204465887b0b76) (w 0x21d4431886d15fe 0xc6420385b11056 0x19ba223c24b065a 0xaf456385b196d2)) (q (w 0x101c2528477058e 0x1b72125c4470496 0x322c33744478876 0x232e19688468dbb) (w 0xd3431b8aff11cd 0x30b40958de491cf 0x1e40c881bf0152 0x3bc3d98013052e)))) (q (q (q (w 0x3c346889314ae 0x1b34087831d063e 0x13fc19b833d115a 0x2d6c1eb80f516ba) (w 0x1e2c422884b07a6 0x1ad4489858105ea 0x1d043be86e30efe 0x18dc3c287110f0e)) (q (w 0x254c6e4400f909e 0xcb4203880d001e 0x239c31b877f1226 0xb3c57f884f0bee) (w 0xc6446581f10496 0xe440f84cf09c2 0x13a42f684eb09d2 0xc64270832d09d6))) (q (q (w 0x1dba007c319109a 0x32c256832f07f2 0xcb4203889b06f2 0xaf4660800f0496) (w 0x3be3b689b68197 0x2d1a14bc6370f0a 0x236c206431f880e 0x32a196c5f506f2)) (q (w 0x32e125800f12ae 0x226c5e3800f0cdd 0x32c20384a50496 0xcbc01981ce865f) (w 0x226c23b837307ea 0x32c203824b094a 0x3c1258957001e 0x18240ee8170801f)))))))) (q (q (q (q (q (q (q (w 0x6ba065c5bb1156 0x162442441cf8ada 0xcbe19382f28497 0x13ea19bcb8b10dd) (w 0x197a1c3c38b070e 0x2dd419743d399c6 0xfe65ba898887eb 0xfd4206cbd10c65)) (q (w 0x237c1b243f596ea 0x28441e944fb85ba 0xf4e32f8a2f0b66 0x13fe2c288d30ca1) (w 0x21dc3f88d951009 0x1d7427d88d48b13 0x148c327899d0f2a 0x101c5f0831e89f7))) (q (q (w 0x1fca2f6c00f13b2 0x25ac48987590c9e 0xd3c1de8a9a8d1b 0x17b21a7c00b06fe) (w 0xbb4619437f9306 0xdfc426476f877a 0x147c339437f8632 0x12c17a85590ce7)) (q (w 0xef457f8b690a76 0x276423b837f1442 0xdfc17a89f7080e 0x11cc339897a877b) (w 0x14ec02582f5080e 0xdfc57f89d9058a 0x2ac401c4473801e 0xdfc20384730bf2)))) (q (q (q (w 0x26742c44473858a 0x12042398a230586 0xdfc17a8aff077a 0x2bfc5c98508877b) (w 0xbd41de88750a46 0xdfe15e831906fe 0xef623f80c707e9 0xfd633785f91905)) (q (w 0x27644c84473858a 0xd743464509857a 0x16e42ff804f193e 0xaf44ec84070cde) (w 0x1424256848115fe 0x91c1e9404f874e 0x101c257847908ee 0x9141334247939a))) (q (q (w 0x14262d8847687a7 0x101c23f8a1104cd 0x31c5ba840c8b13 0x1036203847f0b12) (w 0xd640ca81a50315 0xd3c3b78ce9071e 0x103464884711442 0x101c28484b10846)) (q (w 0x14ec02589cd0616 0x3c1878247058a 0xbd44fb41958586 0x276415e837f032a) (w 0xd741de404f809e 0x17e43ae80390b0a 0x193c33787950b72 0xb1429189910902))))) (q (q (q (q (w 0x21d42038aff1102 0x3c4ec804f057a 0x28520d2c37f0632 0x12bc44084fb07a2) (w 0x21b42dd89910902 0xccc2098455034a 0x218c43d89d9001e 0xc6415e804f10ea)) (q (w 0x1d1430a8476834b 0x16ec4ce85fd0902 0x288c123886d1102 0x69417a830f032a) (w 0xdfc027887510f6 0xc6420389d9057a 0xb1c6ad404f801e 0x1b8421b842d057a))) (q (q (w 0x13c27084a5001e 0xf942894195880e 0x10dc23b81951442 0x101c02784a509c2) (w 0x656261804f801e 0x30fc2f68deb1a8d 0x6964ec804f080e 0x91e01a8379193d)) (q (w 0x69618c88970349 0x3384006834307f1 0x13ac27485ef199e 0x244c47e83368687) (w 0x326219bc6370efe 0x205c440886d111e 0xdfe19b834f8fde 0xc2c1a18195069a)))) (q (q (q (w 0x13c0d282f5001e 0x277466743438632 0x17bc44d8d9b11ba 0x13c20388bf0a62) (w 0xd36007830f0616 0xb441a782f5066d 0xd3417a8aff195a 0x91a19bc319034a)) (q (w 0xd0c19b8407065a 0xd2c2ac4247809e 0x1dd4024842f0682 0x3c2038531116e) (w 0x13a427580390bee 0xb3c0ca831906fe 0x13a412384eb0072 0x1260d282f5009e))) (q (q (w 0x24bc46e89dd0ac1 0x14c42f7889b1b36 0xc3c0278407117e 0x260423c4195801e) (w 0x12433740c7818e 0x17d40638038859f 0xaf41a78407059e 0xbd457f804f048e)) (q (w 0xc640d28049032a 0x101c6a34049858a 0x3c0d2830b0092 0x322c0248789009e) (w 0x3e4ec82c50cde 0x20ea024cc411069 0x2b643e8404f9b82 0x34b2063c85f0fce)))))) (q (q (q (q (q (w 0x1af40aa41959922 0x696181896e82ab 0x26b2123ca091169 0x1b02167cabf0e96) (w 0xbf406583210e12 0x27d46a58c5d16be 0x7560f281d48197 0x9fc1538bdf1141)) (q (w 0x352c40680cb18ba 0x20c43fd8849108e 0x1db446080390746 0x1dfc3c2892b0db2) (w 0xb0c16282c70c6e 0x3c15e84991446 0x1b74425400f874e 0x3e16289d9001e))) (q (q (w 0x32e3fd827f0fc9 0x79663d8139031d 0x3e4ec8c89001d 0x1cd209fc13f0315) (w 0x20fa196cc9d084a 0x13c50a43379332 0x3a027c83f1076 0x14621a1c84f1396)) (q (w 0x3c27089471a0a 0x282c1dd83c1006a 0x138466083430cde 0x3e42682bd001e) (w 0xd0e2d287910c35 0x220a007c319001d 0xc6662e85231382 0xd3643c896910e9)))) (q (q (q (w 0x9ca1a7c00f10a1 0x16f446a40f181e2 0x1fd435987dc86ff 0x1ec0f6802a871f) (w 0xe9e12082670d4e 0xeee1dd83c70a35 0x1cb434a84031589 0x194469082530562)) (q (w 0x2e6448985230c9e 0xef649589c90296 0xa2c119805704b9 0xf4608d8a4680af) (w 0x24a1fcc10905a5 0x99c122823f0212 0x108e698802a881b 0xcc10d892f0365))) (q (q (w 0x120c42c442d806e 0x27c20644718eee 0x1ddc4cc884c813f 0xf7c1aa440d909e) (w 0x6ca270c3290933 0x1032274c1810436 0x1ddc4cc44eb8c86 0x107227dc86310ca)) (q (w 0x20c4238cd3508e2 0x18dc3bf89030a13 0x5a2c4c4fb109a 0x2741e945b1801e) (w 0x640848c290126 0x17b650d8093813e 0x29ea2fbc5b10b11 0xac1848d29064a))))) (q (q (q (q (w 0x28144dc804502ba 0x27c04985ed00ee 0x132401540938032 0x17b603b8a70813f) (w 0xaa2fcc39f098d 0x63c1a984c90612 0x197a2fec0370772 0x15cc1ef8b85072e)) (q (w 0x17fe184835706a6 0x27c463d85751a91 0x80401b8cd7170a 0x7bc00c818f0412) (w 0x15b40c782010ae6 0x18bc11089b918f6 0xac0ae84c904ca 0x281400689650bfe))) (q (q (w 0x24c056806f0bda 0x283443641ef8032 0xd3462e888310f6 0x183c0d68ab5028e) (w 0x2594162892f155e 0xe410d83270636 0x3453f811b064a 0x2b403785ed140a)) (q (w 0x7f2307c0930032 0x1f466a801702ba 0x81c6624017801e 0x86c15f80170c1e) (w 0x7bc19383250072 0x3453f811b12ca 0x1bc03c85ed140a 0x7be00c8093015a)))) (q (q (q (w 0x13be277800f09e5 0x17f427744f3864a 0x88463d89b90ada 0x13cc2ff802b02ba) (w 0x2594502800d03de 0x64056806f0bda 0x7be0498a7f0236 0x5e60ac81790071)) (q (w 0x46c00c896509dd 0x20fa279c09314fe 0x1d0423884fd0eee 0x11c63bf87871206) (w 0x20f44408cef192d 0x13ec2388637189a 0x15d42d8835305ea 0x2aa41e183b90ada))) (q (q (w 0x1544b284cf09e6 0x43c00c80ad00f2 0x43e0f7809314fe 0xd6409c83250019) (w 0x89c1f381b318f6 0x259420644718032 0x24c00c80ad00f2 0x31ea279ca4b03de)) (q (w 0xac27dc15d0442 0x15b4194835907be 0xaa2fec5ed0032 0x22d419282eb071a) (w 0x31ec09c800d02ba 0x16c403785ed0366 0x2594056807900fa 0xbae2fe80930032))))))) (q (q (q (q (q (q (w 0x11dc6aa89710299 0xdac1ad82f50736 0xbac110802b07be 0x3c03e85b108e2) (w 0x1542f6896509e6 0x24c056806f00f2 0x17f408781ef0032 0x11dc649833085d7)) (q (w 0x13ac1adc07d0b62 0x3419382ef05da 0x43c175811b02f2 0x25942f6807903de) (w 0x29fc00c80ad00de 0x15d4206438d8126 0xbb41ad838d0737 0x2594006832705de))) (q (q (w 0x5e40f780790bda 0x43c53f811b05d6 0x24c00c80ad00de 0xe54111802a821f) (w 0x5e6198835707ee 0x13a401c435b8736 0x29fc08d80190ada 0x5e21c6c2eb0126)) (q (w 0xe341ad807d0b62 0x1e40f782eb021e 0x6405689650bda 0xc24006410f8126) (w 0x641f6835502f3 0x7be00c82230056 0x10fc22284490b11 0x6421642eb821e)))) (q (q (q (w 0x112417585b10072 0x3c65142eb821e 0x6ca1c6c58906b7 0xe320f2c01903ca) (w 0xb040f2438d844e 0x111422485f7071a 0xce019810f087e 0x24c03b8121148d)) (q (w 0xe3450d81e48737 0x10fc22284490bee 0xcc1758037021e 0x11241c682d68067) (w 0xcc051843f088a 0xb040c74033821e 0xb0c10381e4831f 0xc96192849885d7))) (q (q (w 0x640068309125e 0x291c08d839b0846 0xe36049803300aa 0xc9618483250071) (w 0x6cc10d83df801a 0x641368159071a 0x291c08d839b0846 0xe36049803300aa)) (q (w 0x11141c685b10819 0xf4c087843f0892 0x131a019c03300aa 0x16ac4f98c13072e) (w 0x1114113857312fe 0xe361cd810f087e 0xfde1cb83990cbd 0x2ea4216818f0649))))) (q (q (q (q (w 0x56400c81b300de 0xe6c63d815d0056 0x2c9418c834c831f 0x2a1466b8017155e) (w 0xbac00682090402 0x99c0f2862f048a 0x51c0ac818f1436 0x640d98c7b02ce)) (q (w 0x43c21f84450892 0x5e019838d0736 0x3324122811b07bd 0x24c00c8267148e) (w 0x8fc13181fc831f 0x1e041aa82ef0c66 0x281400683f70612 0x86c015818f00de))) (q (q (w 0xe6c00c80170442 0x6ac16b40178066 0x18bc31882f2831f 0x6cc0c782648367) (w 0x34051803906d2 0x220a0f2c06f140a 0x317443d886d123a 0xdc40a141fd869a)) (q (w 0x51c15d81fd113a 0x2abc01a86030052 0x2b220a1c5b1058e 0x50c132862f0c62) (w 0x1bc502800d03ca 0x7f429b8cd68287 0xb140d68aaf028e 0x86c103820b0406)))) (q (q (q (w 0x1bc502800d0286 0x19dc0d941438b62 0x99c6648245001a 0x2d0401541438286) (w 0x5c1a583470286 0x112400c8033071a 0x5e1cd810f088a 0xce00b856d09f5)) (q (w 0x157413281a305ad 0x11140ca85330366 0x6400b856d087e 0xc941e8810f0146) (w 0x32cc2748093001a 0xac00b80190ada 0x32087c39b0066 0x32cc0bc810f064e))) (q (q (w 0xac00b80190ada 0xf4a087c39b0066 0x1872087c10f00de 0xfb427085e7073a) (w 0x7bc1938ba88287 0xe408d80a900de 0x89c69d8c7b0286 0x32cc019802b021e)) (q (w 0xe6c00b856d09d2 0x214200bc0190126 0x42c277403392d2 0x43e2b581c48127) (w 0x50e13f822d1831 0x21644328483107d 0x122408941798eee 0x6565c4802a8227)))))) (q (q (q (q (q (w 0x20b20d1c24d1a55 0x2f7420f81c58606 0x7be556880c83cb 0x3c0fecd351061) (w 0x2c44379420790a2 0x213a104c7fb103e 0x2212126c845168a 0x90c6af42eb953e)) (q (w 0xd842e785848613 0xc96030841c8633 0x196c32c8a2f0bf1 0x7145a18858869b) (w 0x210424b888486d3 0xe6e1f58a80871b 0x199a1e8c43d1249 0x15cc51c43df899e))) (q (q (w 0x227432f43eb844e 0xfde0a78bbe87db 0x2ffc16b81eb0451 0x15ea206c2c7058a) (w 0x196c681840d0886 0x1572206c6590c8a 0x243a216cadf05de 0x3a4133444991f2)) (q (w 0x2ff40f3802b08e3 0x196432d839f0482 0x14ac0238ce48933 0x1c2388ab50056) (w 0x196432d839f0482 0x3c257805289d3 0x126632d84e90932 0x10ac217839d0bf5)))) (q (q (q (w 0x13ae03d889c89d3 0x190a279c3030f5d 0x121c50a440d881a 0x2acc2cf44fb87ae) (w 0x96406c80688b13 0x1a60a5800117ee 0x2f0a12cc1390315 0x2f2c44945b1846a)) (q (w 0x181c30483cf149a 0x8d43fd43cf846a 0x351423e45cf901a 0x1a1441845ed965a) (w 0x17de3d987cd103e 0x231a2fdc00f1085 0x341c0ec45fd8a62 0x283c15e83bf160e))) (q (q (w 0x11422ffc5310bce 0x114628c851707e2 0x180e41e848d10ad 0x17f60c185670bf9) (w 0x183e2d183ef0c31 0x3230ac4530869 0x564339c40b0812 0x1a3620488868cef)) (q (w 0xe74219879d0c62 0x336c29884250b6e 0x3aa35ec4c30ace 0x17c463b8119020a) (w 0xc2c17283b70aba 0x9140068c050866 0x9b466483a70c62 0x22742d384c104ce))))) (q (q (q (q (w 0x46635e8cdb0a62 0x99c2db85dd1529 0x102c34643a799b6 0x337c1d343b78c62) (w 0x1af41db82190232 0x740d841198a62 0x2a54179832f0aae 0x86431880290726)) (q (w 0x744b943a78a62 0xede1ce830b0056 0xc9c197858b0ab1 0xac11081b5003a) (w 0x14c400683b7074e 0x1ec44e807900ea 0x46413182430c62 0x212c6238842874f))) (q (q (w 0x18dc4278851101a 0xb5a205c241109a 0xb1c205455d81fe 0x5a40d983770072) (w 0x13240c08553001a 0x1e444e802b003a 0x914121811900f6 0x102e2b5856d0ace)) (q (w 0x3c1c08a930cdd 0xe02346c6310c5e 0x6cc346827715fe 0x7426485530aa2) (w 0x16cc006842300f2 0x90c205853b145e 0x159c122823f0482 0x86c54a440b8ada)))) (q (q (q (w 0x14ec2a9854f035a 0x6cc00645538ace 0x98c00e865b0aa6 0xe4c1cf843300f2) (w 0x90c318840b0052 0x1322205c56d048a 0x4642a88079003a 0x159c29d8c110f16)) (q (w 0xc4e2b6839d0626 0x196a08cc4eb0231 0x28bc21180790622 0x102c1ce83130232) (w 0xeda08cc5670ada 0x16cc21181ed00f2 0xe02188c39d145e 0x15645658601001e))) (q (q (w 0x740c08327065e 0x16cc11081b5035e 0xe061cf865a8627 0x108c0f680790625) (w 0xc4451783810b66 0x18bc0068631131e 0x4641d382450486 0xcbc2ae81608623)) (q (w 0xac03c8223003a 0x18bc00686310846 0x89c5ca82450486 0xc4408c83a70a76) (w 0x1e41318cb68627 0xe4c1cf832f0866 0x18c429d82270626 0x914121862f001a))))))))) (q (q (q (q (q (q (q (q (w 0xc4e1888119074e 0x108c03c8263076d 0xc44189839d172a 0x91408c800d074e) (w 0x2a940ca41198486 0x464204846e8487 0x22141758b528623 0x2abc43f882f10ce)) (q (w 0x564188800c85d7 0x464133826500ea 0x159c11381ae80eb 0xc462de887a8233) (w 0x14c401c81611739 0x200c14287bc82c3 0x1f0414288068627 0x7b41c0802a874f))) (q (q (w 0x914133826500e2 0x1d41ee865a8703 0x2abc019884c876f 0x86c0d58161058e) (w 0x39c48682d7145e 0xe7c4c984bd0846 0x3324120865b001a 0xedc66d826d04ce)) (q (w 0x99a019c3811232 0x18bc29985350e36 0xede60182648703 0x46c13b892f0991) (w 0xac11082d70142 0x90432d839f0846 0x2860198a2f076e 0x131c1dbc221113d)))) (q (q (q (w 0x196c1cf8a2f0056 0x63c63e43dd801e 0x24c450d89b9013a 0xf74050823f0306) (w 0x276019838100ea 0x27ca050c66710a1 0x89c2d5890d01ce 0x6a45d5816087bb)) (q (w 0x3416b821b0356 0x9b46648241048a 0x16a409080771a26 0xf7404e85a7113a) (w 0x1c9c1b440338066 0x198c4ad804f0f42 0x2761758179155e 0x58644087531109))) (q (q (w 0x256c3d089670c05 0x21041d28be88353 0x19920d5c88310b6 0x213c0d4c1ab0352) (w 0x153c2f7809d0c96 0x33342cf81fd0b72 0x14c41208d6b0366 0x2324553409d801a)) (q (w 0x2204416883f0c6e 0x333410182ca8437 0x5c04e82668407 0x2864415409d9992) (w 0x69c2b042458c06 0xf4c04e41a78ab2 0x109403a801717ea 0x3194211839319b6))))) (q (q (q (q (w 0x6a410d409d8066 0x86e0a3856b0353 0x13c42788910839 0x86c0d4864b02f2) (w 0x34319865307f6 0x14c40a3815904c6 0x13e0378055002e 0x99431881b30b5d)) (q (w 0x162c2f78531009e 0x5c0198bf50b72 0x25ba027c09d00ea 0x6a6440883f038a) (w 0x25bc4d2848d0e85 0x7f40d482450c6e 0x202c62386368437 0x86c41d883d1066))) (q (q (w 0xb1c0fe81a90356 0x3401c81690576 0x15842b5818102fa 0x2fd4298804f0ab2) (w 0x15403a80170066 0x992027c09d00de 0x5f400683770366 0x13c2f881a70ac2)) (q (w 0x1d400b8bf50a62 0x80a027c09d00de 0x2c298859f0e62 0x5a6027832b05da) (w 0x244c32786370c05 0x198c3d0879f1246 0x5860fe81610356 0x5842678515155d)))) (q (q (q (w 0x16dc21283990d2e 0x46c05282210c8e 0x155c01c81b1035e 0x16e42f785f30a9e) (w 0xcc00b807502d2 0xcac17682ef013a 0x98c45b40a5809e 0x13c04e82ef014a)) (q (w 0x13e04e806f1556 0x14c42f7858917f5 0x276318826480df 0x1dea052c1ed02bd) (w 0x16f43dd416187fa 0x118452241698f82 0x7444ba41a9890e 0x18402c82f68357))) (q (q (w 0xff45ee841b05fe 0x30d44a08bdc8367 0x1c9c28488448437 0xb2e1168c62848b) (w 0x1ee2175c4d11401 0x1d0457189ed12ee 0x199c3d087a50e4e 0x1fa4438886b09a2)) (q (w 0x2b32176c85d10aa 0x1fec29087e507fa 0x1e8405042ef8932 0x89c1768aaf05de) (w 0xadc26380e705ae 0x246432c839f057a 0x20424084c50932 0xbb604088431062)))))) (q (q (q (q (q (w 0x357a177ca2f0cb1 0x240c59b42f78822 0x267c41042ff9256 0x18941fe885310b2) (w 0x167c1c9837c86d3 0xf042ce43938b32 0x184416b43998b32 0x2e4455643d381fe)) (q (w 0xf4c01c43dd846a 0xa8a1e9c5e30bc2 0x149c0ba440b8482 0x2c7c30344618a42) (w 0xf4035446f8b8a 0x2b7a01ec0990136 0x2362035c00b0a6a 0x14cc2ad80998582))) (q (q (w 0x72262c5670306 0x22c69d8d290652 0x31f446c8b750abe 0x60c2b389310212) (w 0x1872264c4c5162e 0x5fc0e783451972 0x157c6758039043a 0x6c20bfc1830ace)) (q (w 0x347400e873d02c6 0x14d42af808b02fe 0x42463e88d916ea 0x22e0c185671a22) (w 0x5fe2628b170992 0x42e1e1810b0071 0x23a20d8c4e70071 0x8a20e7c0e91766)))) (q (q (q (w 0x39410ec2d703fe 0x8a61e384ee81cb 0x320d8c4e50361 0x13444eb407180e2) (w 0x5060a082f6868b 0x196455a85a9039d 0x17e432c41cf8cb6 0x16f43b342f78cb6)) (q (w 0x131627987b0878f 0x1f8a264c4871331 0x35c2272c7e116be 0x17dc3f244e78dce) (w 0x13ce241865689d7 0x1fda284c4030d29 0x1f143fc87ab0d0a 0x1a04424454f8fba))) (q (q (w 0x185c53c4551908e 0x196a2a9c6430cb2 0x2c8c3d345578902 0x1626117862a8abb) (w 0x22f22d7c5f5178d 0x18b408745b38a42 0x2bfc040410f8c62 0x21246d3884a8b6f)) (q (w 0x361a2dec81f108a 0x246416b80a319b6 0x14c32c864503d6 0x22c457f81c3001e) (w 0x2ffa029c65b0952 0x7ac051c2d701fe 0x12a445886590b8b 0x2122029c0530cb6))))) (q (q (q (q (w 0x24640e145e395f6 0x26340f481628be7 0x157a0b1c56b16e6 0x284c5ba41e991b2) (w 0x24641ad45f58c5e 0x101405a435b80a6 0x19c401181bd09a6 0x1bf438186cd0d3a)) (q (w 0x6f624188cc8047 0x19fa2fbc10d11b9 0xbc2ed45f9890e 0x302c2cb402d805a) (w 0x121c175402f8f16 0xbe5a5802e85d7 0x360a2edc4410c8d 0x7c2a4460180f2))) (q (q (w 0x196466d84c08a93 0x347a301c0790cb6 0x1dc50d461183fe 0x196c1cf86588c2f) (w 0x14c4398806e8c57 0x193c20a853e80df 0x111428a44158c4a 0x8140664647824e)) (q (w 0x192e1c68866840b 0x32308c61105ad 0x6aa329c79d1506 0x23cc41640df81be) (w 0x1c04746578fb2 0x1e00380ce811f 0x32004c009019d 0x134006403b8076)))) (q (q (q (w 0x11e023800c809b 0x32036c06d0019 0x222458b400d8182 0x33e2f789e08183) (w 0xc62340c8b51861 0x18c42f643198a52 0x1be2f7806e8bdb 0x18ca237c52108dd)) (q (w 0x2254277468d8ce6 0x14cc29a80448d7b 0x1b363138b7e8d83 0x184e31286290c25) (w 0x1b76119805d04b9 0x13f2370c4d71875 0x3612079c4d701e6 0x1844d046f3979a))) (q (q (w 0x53c55346fd8942 0xfd60d883f48e13 0x1cd60a5861316ed 0x23a39ec4f1150d) (w 0x10e4475408f8212 0x192622186488e87 0xfd23a5c48d1331 0x14f420c43f5858a)) (q (w 0x238c12986508833 0x148449589130e5a 0x1dbe2b38c228ea7 0x1dd613f822d01f1) (w 0x1e0631b89151885 0x2f6a3c4c6251345 0x15122ebc94b0bae 0x35923c5c69102a6))))))) (q (q (q (q (q (q (w 0xcfe281842b067e 0x140e2b283e70c31 0x1e4611a82831785 0x4623cec4450a39) (w 0x87c30d47ef82b2 0x23645f188d90072 0x205e56981c28fe7 0x1c92410c48d0cfd)) (q (w 0x157a415c48d07fa 0xe241fc5670306 0x14cc51641ff83fe 0x159c5f88227107e) (w 0x215e1818be890ab 0x188a42cc49314c1 0x1d6a311c22707e2 0x20323adc23f18a2))) (q (q (w 0x1d6c05c8863856e 0x22545138851108e 0x21243fd86430ac6 0x6ca2b1c7fb0586) (w 0xa043ee41b3891a 0x207a07ec0fd0f52 0x3c42184430b66 0x173c42384391062)) (q (w 0x1622221c2bd0586 0xfd42214589920e 0x332c13d44438c8a 0x214479427b9092) (w 0x13644964085812e 0x101c31940978b92 0x7dc52845b38102 0x7de303860d03ba)))) (q (q (q (w 0x19923adc3d718dd 0x332a436c8671652 0x21ca438c8490ad2 0x16ec42448779996) (w 0x23c243bc877108e 0x29c428487b89a6 0xb6c43d83229107 0x1d0419d8b0b13da)) (q (w 0x193c3c987970e1e 0x211400883d7090e 0x170442184430a8e 0x20ca16dc84b0b7e) (w 0x214c3da899f15a2 0x2cec41843238886 0x2652191c323037a 0x20d444c804906d2))) (q (q (w 0xc8c3db8ad102f2 0x110c43b887105b6 0x148c438881f1106 0x1e9c5d881f68093) (w 0x1db43a08ad10602 0x1e5c3e589bd133a 0x267c1eb84870f2a 0x1f243e88523148a)) (q (w 0x110c02487d70f9e 0x21dc2b588711106 0x2c4c43c4049909e 0x126024884882f3) (w 0x124007817910e5 0x126024834f014e 0x1964053c5c50981 0x7de56881798cb6))))) (q (q (q (q (w 0x2c4442281bd1062 0x110c029881f1086 0x12602488510ad2 0x110c02981f70699) (w 0x2c540248876837b 0x7de10889b48093 0x4a2024c0490c85 0x4a616b80ff1802)) (q (w 0xdf2011c02305b9 0xb6e2cc859d0782 0x1e4a16ec105000d 0x18ca191ca45081e) (w 0x73c1a6433b916a 0x190c2b481c31946 0x14e416d41cf8dca 0x36404d434f8016))) (q (q (w 0x2e9400a409b81ae 0xa2437c854103be 0x8ec34440d782a2 0x18321e0c52706d3) (w 0x11da207c6370ed6 0x31f22dfc69709de 0x3062b681830182 0x22d43408b0108f9)) (q (w 0x201c14187da8b83 0x1be65418a868b8b 0x132e01480250995 0x1c3e42088211109) (w 0x33da3b5c493122d 0x2c9a3cbc2c714da 0x9f43d34287850e 0x9f612880fd0f8a)))) (q (q (q (w 0xcfa041c0830bed 0x321467b433f8a0a 0x17de2f78cf68a0b 0x13ba282c2c50a09) (w 0x10dc28e47a79736 0x1ed65b282128a3b 0x1f3e2988d250ac1 0x10aa218c30b0861)) (q (w 0x57468d48338616 0x31a2429c07918d2 0x24a448646778cee 0x214e33b885290e3) (w 0x2af2216c62d0859 0x317c3bc4877893e 0x21ee29885591952 0x24c463e86c104cd))) (q (q (w 0x622360c23f0306 0x146a0c4c2c111b2 0x5c3e6451b821a 0x1e76093879c9107) (w 0x7fe16381ff05ad 0x345c31880790861 0xb5c0f5821c8863 0x220a443c65905af)) (q (w 0x306c443488396b2 0x223e4e488009113 0x49c67b83bb03fd 0xeee67a897c83ff) (w 0x222600b81271111 0x2142218c431172d 0x225e267888315e2 0xa4c14c80d50179)))))) (q (q (q (q (q (w 0x35607c8bd8817b 0x23e422a880d046a 0x7c431c877d0dc6 0x220c27b88510572) (w 0x2edc5ec41f18ff6 0x23e422a823510a2 0x18e43be880d0dc6 0x213a149c0ed0576)) (q (w 0x18e43bf891312a6 0xa4c01c83e50a2a 0x220c3fd84f71396 0x49c44b844503e2) (w 0xa4e24689fe83e3 0x20c44218c35109d 0x220c31c877f1226 0x2224222843103e2))) (q (q (w 0x10c621f843083e3 0xbda44bcaaf15e1 0x228600b889b9492 0x216c450870f1215) (w 0x7c44418431112e 0x214457d884a8e1f 0x25fc31c877d11f2 0x216e42488830e1e)) (q (w 0x216a44bca4907d9 0x18ea387c70f1606 0x220c3878d75134a 0x145a0f8c43103e2) (w 0xb5c26589490362 0xeec007821d0c22 0x10c400b8127088a 0x213c63a88448363)))) (q (q (q (w 0x18ec3bf8913001e 0x220c0f884310362 0x6c4444889a8363 0x5c0f8800f0862) (w 0xa640ed85828363 0x104368872d1462 0xecc35680310086 0x199c0fc8bb701f2)) (q (w 0xc635a82350cca 0x1062cf83bf0725 0x1f5a021c08f04f1 0xaa047c7d30326) (w 0x122434a41c7838e 0x76e23384650806 0x2b120f8c31110e9 0x564353429981ba))) (q (q (w 0x2c3c02481f085af 0x36ac2e041f18b72 0xe4e29c859c8623 0x1ae339817d00d5) (w 0x197426082250145 0x18c433b40a38b56 0xcbe299832e8767 0xdc3198c6712bd)) (q (w 0xf5c34189b68777 0x13062f8859e8913 0x2a1c21744cb8a62 0x160e11f8b968a2f) (w 0x326a2e0c24104cd 0x10a32eca870582 0x92609c80438492 0x19de267847b155d))))) (q (q (q (q (w 0x2d605a87390225 0x13c2089c2811171 0xf0c03744118822 0x20c507406f877e) (w 0x43c23681628107 0x58e2e48892821f 0x8940e4834f1165 0x133c644434f8052)) (q (w 0xb1c03786bc88db 0x191415e843d0af6 0x2ba037cc890c86 0x2aa404984ef0202) (w 0xf5401186088127 0x8e2dd8a8d0bd6 0xd62080c0050e05 0x17ea1eac32907ce))) (q (q (w 0x13c64278ca3148a 0x15ee31c88c90a89 0xb8a2f5cde504f1 0x303c43c42898512) (w 0x1a0e019865e85c7 0x7242c782a114f9 0x40c35b8a6d0b4a 0x22da150c2bb080e)) (q (w 0x7c2115c2950456 0x7c64708c9d1566 0x2abc2678b210455 0x326c022422b8cc2) (w 0x70c2038954808b 0x163e2c88d16852b 0x10b2196c32d187d 0x18cc19d8139039e)))) (q (q (q (w 0x14c41968d1704ca 0x1f40078ad30102 0x1da457788448273 0x1240e7881f1bfa) (w 0x214442584cf1092 0x2414553442d801e 0x51c1fd88310606 0x994319881f00aa)) (q (w 0x4e468b856904ce 0x2042168531065a 0x64c423864d099e 0x4e600788511096) (w 0x133c05c8dfd1185 0x2abc48c88490092 0x212c0c988470cc2 0x10b62fa8c26865b))) (q (q (w 0x1e541bf8dd10c9d 0x2b643a288bb11a2 0x204203842d0fca 0x24643e6832d101a) (w 0x198455784cf1092 0xcb64258193108e 0xdec26080cd1b85 0x212a216c531197e)) (q (w 0x10b442381930542 0x20408184070392 0x40e3308aaf099e 0x1420c9ca270171) (w 0x1463308aaf099e 0x21ea150cc731019 0x199411585b9095a 0x1bbc150856b0ee6)))))))) (q (q (q (q (q (q (q (w 0xaa4359879f0f1a 0x203432687e50f1e 0x40c203805115a6 0x1de2216c661155e) (w 0x30fc24084ad049e 0x2b4c2168d1706f6 0x101c02885310c66 0x1984557864d099e)) (q (w 0x4e455740518206 0x91a081c4cf1912 0x14c4332822b0b72 0x20343c7879f0552) (w 0x1f42b588510102 0x4e62678c89155e 0x4e42dc81f10ab5 0x15ac3c686ef0cca))) (q (q (w 0x18d432682a10d66 0x1e3c3cf807d0a62 0x20440681030fca 0x133c6448851155e) (w 0x3224557807d15a6 0x32244288051099e 0x37d45c74051899e 0x211c2e6816d0a52)) (q (w 0x101c4288849099e 0x203415b87fb00a2 0x1f63e6800f0172 0x193c2408681063d) (w 0x2b4456c88bb0f2a 0x2e4406807d1b22 0x14442484cf0f9a 0x1f600784070fca)))) (q (q (q (w 0x1f603e8a2706b5 0x274427f84590ead 0x210c02888490a46 0xaf4406822f0552) (w 0x1f94267807d155e 0x211427d881e80fb 0x210c028884b0092 0x40e0078645087a)) (q (w 0x214409cc0510659 0x23b455741038206 0x133c33085cd15d2 0x7c4646885083e3) (w 0x2b4c3e688470ac6 0x133c03e8103144e 0x323203ec0511092 0x2aba081c851099e))) (q (q (w 0x1f40818661102e 0x81c33d87e48207 0x1f43bb864f0f1a 0x144424800f0a46) (w 0x4e442882bd101a 0x229c2a041f18206 0x1d2439381f117ba 0x20c432785230f26)) (q (w 0x214400788430eee 0x2124081807d0272 0x80409f405180a2 0x1dc4237842080fb) (w 0x40e3a88769127a 0x150a09cc3070a85 0x117c1bf413f974a 0x30f20f8c8d10d12))))) (q (q (q (q (w 0x6dc451420187fa 0x161c11d836306be 0x8ae46886890b0a 0x19d433584db1125) (w 0x136c6584247847a 0x123c192424f9126 0x1a24391824f115a 0x6e40dd81b7048e)) (q (w 0x161c1b0836306be 0x18411541b78b0a 0x1bdc4e28745047a 0xff43f58b3109ca) (w 0x1a1437b87d48377 0x1241fe81bb045e 0x14c421855316d6 0x6ec03185888457))) (q (q (w 0xc0c11589191446 0xff42a98b6b0092 0x6da0ddc0531086 0x2bac34d879f0eba) (w 0x15c41fe8919104a 0x1f84413822f0a46 0x2dac02488510376 0x14c42183fd0aa6)) (q (w 0x8bc6a041b78886 0x6dc3d487bb098a 0x210c5b58d7707fa 0x2d8c406883100a6) (w 0x2c444a28830836f 0x6dc44a81fd103e 0x1b940dbc05316d6 0x1a143ea41bb909e)))) (q (q (q (w 0x1bdc51187bb1232 0x1912115cd77117a 0x210c27b822b130a 0x2d8c5b588310b6e) (w 0x1f8437b87ea8457 0x2d8c24c88310456 0x7f42db884316d6 0x802115c5b716c6)) (q (w 0x1eac3fb87f90a46 0x2792100c8010fba 0xc0c32d874d0902 0x1f843f587e309ca) (w 0x8041158629045a 0x2dac5b184991aee 0x6ec15b85b71086 0x1f220ddc84f0dca))) (q (q (w 0x315460542018aba 0x307c01280e48457 0x238c129865481cb 0x1c9c34488bb0f26) (w 0x91e29087230e52 0x211442880510d3d 0x94e0248a00849f 0x2ee01f80d30175)) (q (w 0x34e3f080630f5d 0x2912154c64d1945 0x28a439383258f26 0x3c4218845092e) (w 0x1132196c81f049e 0xd7e20986451586 0x34ba1b0c2c3049d 0x1d8c19641418282)))))) (q (q (q (q (q (w 0x91c423432d86be 0x2b8c24b83fd065a 0x3c42187b3108a 0x207a123c7e5049e) (w 0x1a245eb87231452 0x1fec3f28ab7045a 0xff442284971096 0xcb4127800f1086)) (q (w 0x279a123c24706c2 0x1fec3f284f1156e 0x211432682470c0a 0x93c007884307fa) (w 0x6a2123c32d06c2 0x224c2dd84d306ce 0x19d423781030e3a 0x8e417e8305000a))) (q (q (w 0x4c44f4876d03ea 0x1e544898ca5133a 0x29140e583230f26 0x2a62002c3fd092e) (w 0xaf466641039492 0x166c6d0853903c6 0x255c1df85df0b2e 0x294038826a8353)) (q (w 0x72e31785390a6e 0x170402a824512a1 0x29ac0e58411152e 0x255c0868cad0352) (w 0x211424b84130c9a 0x93c1238a27001e 0x72e15e824e8353 0x20320f1c3fd0411)))) (q (q (q (w 0x210c0d481e30396 0x2fcc1b0824f001e 0x211c55b80048353 0xcb40d4884b0ff6) (w 0x2114007884306c2 0x5441654005849e 0x1b6c3d987cd0ff6 0x6a6421848d12a2)) (q (w 0x13720e5c6e50009 0x104c40b41e381f2 0x82461a88428413 0x6ce0a781b28473) (w 0x1f843d487c311ca 0x1a8c2a7822d046e 0xff439387490826 0x149c0d98978848b))) (q (q (w 0x12343f087a90f86 0x54416587b28367 0xff4209854f0402 0x1c9c36d82450366) (w 0x144411c87930e92 0x82442181cb000a 0x203404081a88367 0x110c42887e5026e)) (q (w 0x6a60d980050826 0x6cc0d4891919fd 0x1422188510c9a 0x120d4c0051aee) (w 0x1e6c43141b39aee 0x18c0f287270f26 0x321c63883fd091a 0x19342f9810f1086))))) (q (q (q (q (w 0x1422188510826 0x72c0d9801d0352 0x12341fe8a18821f 0x34c10d41a99086) (w 0x72c0d988430352 0x34c040870c81a7 0x110c4288413021e 0x34e0698209000a)) (q (w 0x23608e808d015d 0x1843e48bf91049 0xbf4182830300b2 0x1d24393841b098a) (w 0x104c61a821b0f26 0x289c0e5848d07fa 0x2b4c0e188431aee 0x199202cc413000a))) (q (q (w 0x1422188510f42 0x9940728d16815f 0x7040a380e584da 0x1640e580af0e92) (w 0x140e189191aee 0xcea057c41301a6 0x141c2c782670a9a 0x35dc0728611024a)) (q (w 0x70c48c80810c8a 0x2be58a80ae81cb 0x110c428841301ca 0x34e02c80d3000a) (w 0x1e4c3938ced1a6d 0x210c072c48d186a 0xaa2069c1cb01a6 0x43e002844300b2)))) (q (q (q (w 0x39622a81cb01c9 0x110c4288059015d 0x43c07288430a62 0x317a002c00501a6) (w 0x18c3dd40599596 0x89c44f40af8fd6 0x3961f48d2881a7 0x1d043be88f901e5)) (q (w 0x8b413940f38f0e 0xac1b683c8821f 0x29b430c8aed068e 0x24bc04f411d94d6) (w 0xfbc48680ff024a 0x8fc45b409f87d2 0xb9410280388353 0x14c461f8bc9152e))) (q (q (w 0xd8c01141b386f6 0x6ca011ca8d0632 0x113432241b38bda 0x20e29880828397) (w 0x243461180ff11b1 0x806339851681ff 0x19a102c005109d 0x9c2033c41f12c2)) (q (w 0x1942104c12d046e 0x175c379421b84ae 0x10c400f42378a42 0x49c21d8a03121a) (w 0x19cc48d82008473 0x18c46988d1a848b 0x912123c07910a6 0x261a124cd830492))))))) (q (q (q (w 0x2dac32c865b03da 0x45e078811683db 0x33c2127c22d176d 0x5f42ad8561160e) (w 0x95e31686730812 0x80633988330401 0x244c139c0f50de5 0xaa65ad8a5d18d6)) (q (w 0x2f2165c30311f9 0xb433141338266 0xe1c183402d89ae 0x2e843548066860b) (w 0x14f44b740678d2a 0x435643078c4a 0x648f82350062 0xc611f86170329))) (w 0x213c0cac0051061 0xcb6533802a8647 0x53642780050299 0x0)))))
set_option maxRecDepth 65536 in
private def yy_delta1 : List (Nat × Nat) := [(0,69293757928318546660364353312410288152),(2,16711131221),(3,981874339568910491),(4,981891931754954907),(6,873801142919995547),(7,2089179),(10,64473561576999749432685049346540142616),(11,110513066680473),(17,275403362832066760670949679481875799104931236157947938),(22,945896811412502724753870299167),(23,623994324130717185556929380549),(24,918834941445611673),(25,1139541013356257449),(29,13020446739),(30,5679758057313661730065217503830024),(32,71939757254721205347827882),(33,100616455348376),(34,729670011254399125),(35,106663500800149),(36,136905305702511),(37,129758010237125),(38,116011497177239),(39,72544293992041606983000217),(40,136904231067743),(41,16980582619),(43,11363739314099469885459),(44,8560329705973593211079),(45,13134545697975621091346),(50,12544222866021097578525),(51,462804125310120418611111156828288617480210),(52,6247190154822971281194417232568344),(53,8560329698827304501417),(54,873787398689071253),(55,9408961005856254238888),(56,873797844385112213),(57,959373384130732181),(58,1067480119575486633),(62,100067035119783),(63,116558635663509),(64,136903896236219),(65,140203505025255),(66,453139856041862882764267921428),(69,72846303901342406693765289),(70,8302007711304795758728),(71,8855473075662380572712),(73,70125962683414991661637768),(75,4686017992405652463672),(76,132507192058039),(77,10330451431642890444808),(78,14161453220),(79,8892344068355275432072),(80,25637666910),(81,9335137991966827184280),(82,130303403532450),(83,9335119977568855040152),(87,8633886957998994792469),(90,29319919523413264909443097),(92,1144037462735388731),(93,1270046982769172501),(94,94911081208762367813697559),(96,1040455772226904233),(97,102761830983068566870712357),(99,13135135745951388729440),(101,100067638714425),(102,8671010170415783207082),(103,1148547663124029642),(104,54500619694764619603040166026785554456),(105,132506252026009),(106,7748648029806231990699672459427886),(107,32521712109702132570120071226095981641335069409298),(111,1058448727709327517),(114,132506252353719),(119,1914091971422199881),(120,11437233557518980227103),(121,1697926885017354271),(122,208915598368813),(124,115463853326510728799469599),(125,15495688377875262816278),(126,819754098428944425),(127,1085497268139516073),(128,178675068977170),(129,596759038692808002159370371225),(133,122608902586519),(135,1396146674501853206),(137,11437445226701466705945),(138,14500852278518685851676),(139,767609870557975117709327999004),(140,1085494515132055716),(142,4888642613401906513302934726623388),(145,13135613073079688339529),(148,139103254741144),(150,23891075107),(153,427443507701435880969120881308097438867479),(155,1080956278068961333),(156,881511234578519723293373120548),(158,14094344355),(159,1752095972680564754),(160,8523377663333027348647),(161,4464553468634677567541),(162,8523323606392395554974),(166,9372081033455855255764),(170,14499375053308271304738),(171,8707921645471974891683),(176,38387010757991321825665079),(177,14462819373070820950046),(178,8892402629447102455981),(180,9371999915327724838936),(181,1612358492499599401),(183,1612350795918204963),(184,88255385108873683681992741),(188,139103255044248),(191,132506654793897),(196,8892375605650315092151),(198,8855491124145750147120),(199,128104447385760),(201,9372067518257852481595),(202,16711843965),(209,102815948365978),(210,544982289659535380),(211,8781690634857772032165),(212,1058472920119435445),(213,129205166956698),(216,905323592807555193),(217,2620652018292595425482587960381480611450437784),(219,1139547610023526586),(221,16711950460),(222,1148557009912463594),(224,1603410123626815524),(225,136904634491092),(226,1135017065582338117),(227,1058458074095050908),(229,1121519466746282136),(230,1058459173606678686),(231,9372067517707291533493),(234,1053937981793280162),(236,1085496718316355754),(237,7017953911644213741138536682504218),(241,520002966816134370528725340625680806068270),(242,102767992727026588422127636),(244,8892375605648435757214),(246,16980385957),(247,1396218142824783910),(248,1022576860013942971243906687026),(249,26374594578),(250,233653805047855),(251,13577312598339336118313),(252,1396148323836420118),(253,10920972421984172711944),(254,14631469139),(255,140202833805465),(256,8117540287063193460898),(257,113261241786530),(258,16913473621),(259,14228111443),(260,1603451895404748835),(263,11363865416539444756521),(268,8671014676765800259753),(269,1711436581703163941),(270,131952939434144),(273,8892375578158967365768),(276,131406673731742),(277,71636234397104355530702997),(283,8458710699116307488826641302667292),(284,1085491219550085273),(289,959378882964111529),(290,8117540287063461896354),(291,1013427026294808729),(292,544758907139062824872390623380),(293,1630431714545844266),(294,138553499271261),(295,115463853326510728799494191),(297,75264487762078186892673116),(299,8781690633209511567529),(300,819750800968704165),(303,4464494904794943995929),(313,69293758101630152677024596340655767580),(315,139651869786294),(317,72544183289034427644313656),(318,819747501359177781),(323,75263897371675189018271785),(324,544964695325745172),(329,563016479982395448),(330,75264303276673632715579560),(331,544997684701569097),(332,29017651170518961222033452),(336,1008908583193346175),(339,11363577187812761837597),(340,1032557459199877868250379067451),(356,13825958071),(357,66527366389833),(359,481938492147515469),(363,102816485286051),(364,9372081028507381792864),(365,71335294344911141041881258),(366,119857707450523),(367,9335110968167892402329),(368,1468225710895726663),(369,9371999901034610196536),(371,1085497268072218799),(373,572025879535558747),(374,9187487476534151176361),(375,139104328958109),(379,1139533865658515612),(380,195717969240100),(381,164712784203381060304669810682378391371804),(383,15385048478818624774172),(386,871607714227388233341081264194),(387,544989986441961492),(388,127007687352483),(392,70730278001244872233148578),(393,8855256894083771007033),(394,34156213169747981628776489),(395,1135006073419169829),(396,1630361895893164111),(399,67103500542409780936212632),(401,16913473748),(402,230905831235675),(406,71939794188743397942329500),(407,8523341629039725543619),(408,70126184012814281074090120),(411,1135023662450835540),(412,12483723315),(415,68010305560561948915515591),(417,8892402629447505428653),(418,14093884491596361900123),(420,8744711553576743436440),(422,9335133493865496658132),(423,596758434229862157801359777960),(424,195728774594613),(429,136905305579689),(434,1486237360290619461),(436,1860040527677186083),(447,1630372891680661578),(448,127008828203161),(450,8892402629444485013660),(454,9372081013107238641757),(455,14020363265617588887606),(457,1062978718233084067),(460,1062978719843999914),(461,68010047306142167665787016),(466,1144030867007455301),(467,9371765728147974070329),(468,210015244394575),(469,3219773),(470,36573142359167619555549221),(471,104576178997238185388007450),(473,959382731254735001),(475,123706669342873),(477,70126220951339524345479336),(478,15385147566257502584885),(480,227054654545955),(483,69826572542032),(485,1071985917353828522),(486,12101528036446701166600),(487,65139636487752002156954933682103574553),(488,136905372639433),(489,132507192107243),(490,72846340961481884079562888),(493,7140240110045289805723028951760968),(494,3615931166055868063782),(495,25637412991),(496,66499000725603520987332794),(501,1085498367181136041),(502,139103993299100),(506,17114652897),(507,22971841336692315326291996),(508,1144016572148727959),(513,218259165700130),(517,102816485294234),(518,9408979025202901729448),(519,66528037437488),(522,1711563579859837011),(523,12765570287955625025562),(524,762600988545306953025147281458),(529,918833841128571028),(530,1135039063399309484),(536,117111478722713),(545,17114800353),(547,1013431976714739865),(548,227057674756187),(552,614091105568215151004823584920),(560,1324112719359836199),(561,1013428673683030152),(564,995395035397914781),(565,76775644937549720843518036),(566,17114685535),(568,121508183031965),(569,17114652894),(580,4169459609949992353865),(581,1531273906789957709),(586,1769967986112372780),(588,139104932552885),(603,123709890928812),(605,68010194880097506322563220),(606,139103322218668),(608,8671010170416118972586),(609,16980467925),(610,954873082366435352),(612,68727597703259),(613,1058472919918264490),(624,70126220865768382243831944),(627,20871897182),(628,71636972352453842398707867),(629,7822320306145646018642),(630,139653010940122),(631,123160269275294),(632,1711506412973899873),(633,29622261658783015271735346),(637,4612194985664930603081),(640,1687739),(641,8892402629997193978057),(642,17114685665),(644,3357681261968605069340),(645,900812289283104805),(646,873797845458894999),(653,1013428677374115999),(654,8892344074404737130656),(661,8744810636067617390746),(662,1878059874593038386),(663,986394981894955163),(669,138554573168874),(676,75263491484806059574755481),(678,954852741670437013),(680,1053968765165486118),(681,16980582641),(683,2072669),(689,1121528814071619638),(699,8781708649257691111597),(700,6247192632819481706532259590553620),(701,66525017341988),(705,117110270763161),(720,16980517099),(725,139104396091548),(726,16980517037),(727,140203773485214),(728,4464593996081776754743),(729,1121520566727565490),(734,8855491120852114595925),(735,8265132257350518423754),(736,12550840468),(738,9371765736944067092537),(739,1040445327000658083),(743,12483739699),(746,1751970081485447198),(747,14094924830806597451855),(748,115463336817676664395079716),(749,136904768659609),(753,210022425419889),(754,140203907670238),(756,132504977023134),(757,7158160957198791098521),(762,127008828465333),(763,140203505017057),(764,229256563794011),(765,2089050),(766,1085496718316200105),(767,1148550411903099087),(768,959367338091905177),(769,139102516584601),(773,8855491107653075984456),(775,8892402629447505420493),(776,131952670974112),(777,15384967409075583623204),(778,614085967448973804700899147924),(779,100617461932185),(783,14056927944257194131529),(785,1085497267669508265),(789,2072781),(800,7379454280955094016037),(803,8302034753246813823129),(804,136904768757961),(805,9372081019710080008285),(809,8670987645269411512482),(811,623982232289476911651101114393),(814,64382052218050584446689429),(822,954862088324022309),(824,213859441066002),(825,14295916706),(826,216058464321554),(827,9371954916720819519583),(828,218257487577106),(830,224855362748446),(831,27985420380),(832,8191345281054807646370),(833,1139537714083176617),(835,98966449619093),(836,227055728476210),(838,124259109585058),(839,3318025),(840,213310356422684),(841,167680623869980),(842,217708402933788),(843,990912328639266975),(844,222656205258780),(846,213860246470686),(848,217708537167902),(849,231453774987314),(850,16711950420),(851,12550840484),(852,3252501),(855,3514649),(856,3219739),(858,3416379),(859,129206710657187),(861,520009945263184042463282894520155323465752),(863,3252517),(864,1044962119425368233),(866,3252519),(869,3481897),(870,66524010668073),(871,3219755),(876,3416373),(877,3449141),(878,11363577186163292930067),(879,25692699261632521009700884),(880,12987079838376688607257),(881,3383607),(883,3449143),(888,3416411),(889,8458710629300767520012575927681052),(892,8670929080881868193941),(893,195719982325801),(894,37783396357874051482624025),(895,7220775528777968399707712914792476),(896,3252549),(899,3252551),(900,1603328201487392809),(904,3481929),(905,3514697),(906,3187019),(907,3219787),(908,129206710624419),(909,873797844385079445),(914,544986138151632969),(917,3615976219646274117682),(918,229254751731762),(919,3219805),(920,1071985919098699949),(921,102265051635863),(922,1878047777616207907),(923,1711436583582261277),(926,8670929096825860694165),(927,14020534404602452222048),(928,3514721),(929,1121528813870391509),(931,66527030607908),(932,3449189),(933,68727597654101),(935,544996034964029478),(937,1878069771003117621),(938,4685936919366223913033),(940,3416427),(941,106390158162094171938840649),(944,3187055),(946,115457101750653247637798942),(947,69826572566608),(949,4612231004014105788445),(950,3481969),(951,1085498367919579305),(953,136904701550793),(954,115463853326546462927396895),(956,76171182144862937689981130),(957,4685914399168258334775),(960,563016479579480093),(961,562982392772861993),(964,195718774677577),(965,14316276724451961643036),(967,229256563482677),(968,4464593996081776746537),(971,140203907703009),(972,92367097372725),(974,1085491220020011161),(979,67708074137188437083799706),(986,115463631965613179963539496),(999,1058472919313989790),(1015,8892371074559071535267),(1017,8892393620598916128926),(1036,8707921672961711882405),(1040,229256563744853),(1045,563016479982395465),(1055,8892402627246200119465),(1066,72846562344937012598333609),(1067,4612231004015783723081),(1068,1711436583984865309),(1073,1499194),(1078,14094456518576550183008),(1080,16980517033),(1083,1531292598487629901),(1091,139104328417440),(1093,1603410122418716726),(1094,544989436484976690),(1095,1603410122418602020),(1096,22885146716),(1097,215509513912350),(1098,16711950549),(1099,9335110968167892320409),(1100,1008922878186094661),(1102,139104127639708),(1103,15100936345),(1106,25692477869176789232009237),(1108,1720503709039730782),(1110,216059135492124),(1111,13020651699),(1114,14698569890),(1120,3481959),(1121,27918327918),(1122,8264952076524132671509),(1127,1958111),(1131,8855491114250145751124),(1132,132507192058014),(1133,1071985917487964323),(1137,23891599396),(1143,544968543952085028),(1146,900822185760301114),(1147,544996034964373574),(1148,3383679),(1149,25301082206),(1150,8121016388),(1151,572023680713678904),(1152,4612149921628291506217),(1153,3416405),(1156,25703686200),(1158,16174620832),(1159,210015244525659),(1160,1612347497383321641),(1161,3416445),(1164,16711999657),(1167,25636626511),(1168,25569468472),(1169,3449209),(1171,589327771199949475862355165379),(1173,3416421),(1174,572023680512278584),(1175,13825794206),(1176,1040432131384615062),(1177,8523817070),(1178,117110136406169),(1179,8781695141208057634985),(1180,1612358493171146790),(1181,196819494158374),(1183,1612358493171146822),(1185,1071984270166769859),(1190,12101573072443377524744),(1191,11363446581224343371796),(1192,28186746972),(1193,25503178877),(1196,1121520016971964612),(1197,69827377872988),(1198,13577312585144928174089),(1201,7748648061243099940566988172492855),(1204,8523817054),(1206,3121273),(1212,13135613054937746448420),(1222,8560329682332281020552),(1223,16980517077),(1228,8389599324),(1229,15533212478832299540590),(1233,195719647109193),(1235,1013431976714698909),(1236,23891632196),(1237,195719647109197),(1238,195720251088973),(1239,208915598680149),(1240,195719647043657),(1241,1878139598112718973),(1243,1657386792662081609),(1244,12282405028),(1245,71335220530913799000727762),(1247,11438017255881013788728),(1249,589328980125760083292073820354),(1251,9298212978621948969053),(1252,23891632164),(1255,8120975396),(1257,17113669727),(1258,124835942883499305475727394),(1259,1720444884228071518),(1261,1531277205727518793),(1263,11363464596172608708628),(1265,65289853509024612403929224),(1268,3449191),(1270,12987016787982040137801),(1271,93090424309049696622772249),(1277,572023680713678942),(1279,68727597662264),(1283,25637544063),(1288,837767947586076827),(1293,12282405012),(1295,11363464597822077575204),(1297,15705358435),(1298,102266796671027),(1299,16712081577),(1303,131957302050973),(1304,1414163272303042586),(1305,13135540992945058021412),(1306,167680758104094),(1308,8892402627797768020144),(1311,117111008960665),(1312,563016480385097784),(1313,572023680512303195),(1314,208915598680155),(1316,99517077889177),(1319,56628540252201),(1320,2804125800877313556508),(1321,208915598680141),(1322,1085498367650930864),(1324,229254349103172),(1325,122608030015637),(1326,210015244525599),(1327,11437481256048577101871),(1329,1711436584387518493),(1332,15385147538217070002205),(1333,132507057873052),(1334,132507192090782),(1335,138554572267623),(1337,68727597400120),(1339,74961702850860255914098888),(1345,129206912049330),(1347,959373385405841557),(1348,1603421121025130564),(1349,37782510954696409239478325),(1351,126458804101314),(1352,122607761555607),(1355,8670987650768714547362),(1356,8892402629447102578844),(1360,89464975092337560468619289),(1361,819747501359702073),(1362,117110136520861),(1363,195718774595620),(1366,1396148323836420134),(1367,139653010899039),(1369,102266125508775),(1370,16980467868),(1371,1884259),(1372,126458065084500),(1373,15385620501941931622450),(1375,1531277205324841037),(1376,8633918499143734804634),(1377,16711999689),(1378,29017651170518961221894172),(1383,1878054926186668085),(1384,16711852185),(1385,16712081639),(1386,16712081510),(1387,1139527817135734856),(1388,195720250826793),(1389,206716306628649),(1390,23892672548),(1392,210568624881771),(1393,12544222869319833788441),(1394,11476992165),(1397,1878059875398467634),(1398,1085498367919390893),(1400,69827109306424),(1401,1752110270291230750),(1402,213860716535842),(1403,210015244656743),(1404,12544200348022960726045),(1405,210015244656747),(1408,128657827389637),(1410,195717633581097),(1411,1040455773703495846),(1412,216059739791394),(1414,126456052375714),(1416,1917027),(1419,13020618931),(1420,136903762026520),(1421,4464526443736432287763),(1422,6896259451301740873991538648252436),(1429,1477227411921223688),(1431,8855473082259450224692),(1432,128654940856372),(1433,123159530414173),(1434,116556621914203),(1436,1085497268139327661),(1437,16711852056),(1438,8855473099851636269140),(1439,25569517662),(1444,973128477820504492283393622069),(1445,13624737989),(1446,8117540287063797620936),(1447,8892344074404938457247),(1448,752757008528485589079187308552),(1450,563003286044246096),(1451,178675740147740),(1452,100063678767145),(1453,1711436584387567645),(1456,752757008528485587979675664392),(1457,16980386005),(1458,210015244656687),(1459,481930243662561321),(1461,16980467937),(1462,100066833408057),(1464,13624737991),(1467,229253677752355),(1468,208915598319661),(1469,121509659377820),(1471,66527030583337),(1472,1878034033720860708),(1475,544997684701429816),(1476,99517749108905),(1478,995398333932847261),(1482,138554371817629),(1483,117110136520857),(1484,195720250826797),(1487,8670960626971926872218),(1488,3136257265096450080786),(1489,1603468390025469972),(1490,26106159122),(1494,544989434740121641),(1495,63475763668198435427893396),(1497,16711753897),(1498,8121016356),(1499,115463853326510728799469615),(1500,8389599292),(1501,1720444884227989583),(1502,66527030820914),(1503,2804179850670448672796),(1504,68727597703253),(1506,208915598581837),(1510,229256563843149),(1511,14021128846211247677481),(1513,1071985367463542883),(1514,3136320334183736295454),(1516,14093884482249371795486),(1522,210015244607591),(1523,16711852233),(1525,93091900048575592447320089),(1526,210015244476447),(1527,1711436583984922653),(1529,16712081609),(1531,1387139475112747028),(1533,1148547113099509926),(1538,102266259726501),(1539,69827109331035),(1540,66527634800690),(1541,130305551278274),(1543,66527634686008),(1547,8892344075504718618825),(1549,16980517089),(1550,117110539198617),(1552,8486326530506013032598),(1562,208915598630997),(1564,66527030706212),(1569,1711436583582212125),(1570,837759151493054619),(1571,13909417057456738754619),(1573,8301994199406469128328),(1575,12148162597),(1576,229260322553963),(1577,13135613095070390722633),(1581,210015244574767),(1582,8121049124),(1584,102816284008602),(1586,138554573168797),(1589,1720444883556900943),(1590,563016480385048632),(1598,8560329705972250853542),(1603,8855473066866287550488),(1604,17114685662),(1612,23891599428),(1613,107212988154007),(1616,837768498012176421),(1617,139654890127590),(1622,17114448030),(1623,139646366236764),(1626,8892402629445894406300),(1629,123708883976353),(1630,628946084140271246017618886854),(1631,124258908389563),(1633,544994384287326263),(1635,8892402629995650449564),(1636,99517145047188),(1640,71335294344902343740719266),(1649,1067452629435916436),(1651,121510733455532),(1653,1085494517682479270),(1657,210021754331227),(1661,1008875044128645176),(1662,2089014),(1664,99517749076131),(1668,8781708641010212880551),(1669,100617462063273),(1670,69826572542026),(1671,126455917600820),(1672,1040432131183288470),(1673,918833841732681881),(1675,13020602547),(1676,815246101829664916),(1680,195719647174733),(1681,22971509232241996432949276),(1684,1687735),(1693,1085494515132055688),(1695,1616852746546987050),(1697,29017651170518961557438492),(1701,23892672580),(1702,14094915893435122303044),(1703,66527634685988),(1705,8121049156),(1709,102265185853589),(1715,9298167936026860560442),(1719,9298240000219713241181),(1721,1603420021513486404),(1722,138553499222109),(1728,7859231810341714550933),(1731,1144037463138140328),(1732,8634085149369223168093),(1733,126452360945775),(1734,210022828916863),(1735,13825958046),(1736,127007687401635),(1740,14094393464882962882654),(1742,131956831412345),(1743,8634112146777865838632),(1749,986394983572717723),(1751,7822239208911122407465),(1752,1603410122285318212),(1763,4132421980222996709406),(1764,614085967448973810198726082741),(1771,8265096218102433816648),(1774,810731503931039785),(1777,99516809453721),(1778,873798943896707223),(1782,1085491219281576092),(1783,8633760840166997958697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : fits4 (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).1 yy_delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank1 : Store4 := carry4 6 yy_s2438119 yy_delta1
set_option maxRecDepth 65536 in
private def yy_prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214424384d104a5 0xa8c31785768677 0x339c23f81c9119e 0x101c2808b9f06f2) (w 0x14521a3c4070d6e 0xf8c4e1435f8872 0x19121b0cca307a2 0x13b21b1c3a1084e)) (q (w 0xd841dc8363096e 0x242039c0730056 0x164c0398baf15a2 0x14c40e4858d0b2a) (w 0x19cc4578cbf0546 0xd1c26182bb0a02 0xb62039c2b7057a 0x16e42f082eb112a))) (q (q (w 0xddc14d859f0982 0xd1c4218a830a6e 0x2144261884f0a02 0x3192039c073057a) (w 0xbac16c409187a6 0x1ce0d580728537 0x119c378879f0ccd 0xd741da835f155e)) (q (w 0xa7c05988db0082 0x210c1fd85391506 0xa7428080e301be 0x101c428807305ba) (w 0x130c04886b7057a 0x101c16e802705b6 0x2a0c14f86b70a72 0x328a013c073053a)))) (q (q (q (w 0x10ca020c4c30bc2 0xf2c1a7859b16f6 0x328c1e88a2714d6 0x140415e82670082) (w 0x34023829f0986 0x14c45418dab0ce6 0x1cc14e80270d1a 0x2274073821c801b)) (q (w 0x196c17685530b52 0x20c2013c659001a 0x9c4278005001a 0x1060ca81ba804f) (w 0x1d12006c00d004e 0x341a6402783e2 0x213c2a981bb0102 0x198a039c831000a))) (q (q (w 0xbac42f8ae1155e 0x17d402485b31086 0x3415e885115a6 0x126442780730482) (w 0x32f2040c073112a 0x137c29982e50096 0x364434083110a76 0x3420384a512b2)) (q (w 0x1cc3a18b630886 0x1f5410784348123 0x12046d883bd05ea 0x1d2436d89130c9e) (w 0x8b420987a10f3e 0x212c0138ad88167 0x198c58888490f9a 0x1f94421822d0166))))) (q (q (q (q (w 0x1ca059c27d004f 0x1fec05981f195a2 0x13dc0408919056e 0x110c42881bb0872) (w 0x3403987430092 0x3f401340b38122 0x13dc3fd80b30f86 0x110c42881bb0872)) (q (w 0x24400687430092 0x1cc48c808103e2 0x13ec4224027856e 0x26ec2ed40919096) (w 0x16fa059c4070882 0x2d2c02585330776 0x1a1c3d3404b8622 0x2cc0258433063e))) (q (q (w 0xadc20382bb1b22 0x20448c8073001a 0x210c19d88448097 0x214412984810096) (w 0x213c028800d0a76 0x24440f404b804e 0x9c025800f1086 0x1dcc427800d0092)) (q (w 0x26dc422404b80e6 0x1db43b9881f1096 0x214455786630f46 0x14c024802700e6) (w 0x2b4c15e800d0096 0x9c14d8850804f 0x12e0068049109e 0x752039c18f0c21)))) (q (q (q (w 0x266c3d040818276 0x12c1ad88428123 0x6ec00286a48097 0x191422081790167) (w 0x289c15e804a8277 0x812025c0b30276 0x12c17688310cb6 0x244335404b8166)) (q (w 0xaf40248851155e 0x9c006855300a6 0x24602580b3056e 0x21420bcc0b31089) (w 0x1f340b68551057a 0x2444278051108e 0x3401380b30096 0x2032006c2b70ff6))) (q (q (w 0x100a013c00d1202 0x24ac57589c90292 0x203411a8b510d92 0x1222025c16d001a) (w 0x1c4c3af40918b76 0x12a059c319079a 0x12e34e86a10da6 0x2dc13a86e701f5)) (q (w 0x21e11a8111010e 0x6e42e88d3f1221 0x24405980870096 0x15243d982810022) (w 0x207c29480270fca 0x34406826f1092 0x210c243816d0322 0x9e2218845001e)))))) (q (q (q (q (q (w 0x9c42785530819 0x244c27840278322 0x212c4f6873b0097 0x7ec2a54091908a) (w 0x6740ee8ab71b8e 0x1ba436588c1033e 0xb1c65683a3137e 0x4404380910c0a)) (q (w 0x207c12688450502 0x9bc2618ad10f66 0x203400788430886 0x9c0b68191001a) (w 0x9ea043c46d004f 0x1ecc42782810aa6 0x9c0438ad100a2 0x110c137800d0322))) (q (q (w 0x6f427d884e804f 0x110c422800f1086 0x1f34513884b0092 0x187a043c027103e) (w 0x322412684f1099e 0x207c007884b0986 0x289c0438443108a 0x361a013c0270f9a)) (q (w 0x19746104087801a 0x6ca048c23f04ce 0x2ce1bd84070d2e 0x2de0ed848508c9) (w 0x211a07dc2630df1 0x6ec05c4111804e 0x6765f3881e831f 0x63a0cfcbf3039d)))) (q (q (q (w 0x20342b7814d0c9a 0x536561819f001a 0x20340a686490171 0x6745d9819f001a) (w 0x15bc2068322829b 0x67432185750ad2 0x1caa0a6c81f029a 0x2adc0a688430906)) (q (w 0x1f94006880d045e 0x1600281bb108a 0x1f920c7c8450d4a 0x203442583d71516) (w 0x121c268814d001a 0x213c0c9818f1086 0x63c27b800d101a 0x26dc42541938cc2))) (q (q (w 0x13446cc87a30eda 0x154c26180491086 0x63e0c9814d031e 0x53419981110ff5) (w 0x2144161818f10a2 0x160028831031e 0x1400780531945 0xccc00683e0831f)) (q (w 0x140e18407029a 0x203421c80b88327 0x63c513800f001a 0x2e20cec0050386) (w 0x20340ce8193094a 0x63c0e18a27001a 0x1f92002c005001e 0x34406884f0f06))))) (q (q (q (q (w 0x1f9418a8848831f 0x130c0db8049108a 0x534199800d031e 0x121c5aa418f8f9a) (w 0x144428800f1086 0x64e006884f0542 0x12433480ef0f45 0x2abc0a684c310a2)) (q (w 0x2b443e680fd0586 0x5341eb819300a6 0xa1c3e840ef831e 0x22540c780ef0fce) (w 0x2b4c00240ef9096 0x3be002891901de 0x1f8c3e58b671071 0x210c4228bd309e6))) (q (q (w 0x5040fe800d144a 0xf0c46782c3001e 0x3bc0a682c7195a 0x2fec00284731232) (w 0xb1c0a08cad0786 0xb0c48c800f01de 0x21a07ec00508e6 0x1600280fd1232)) (q (w 0x140dd80ef0329 0x1e943a086e0800b 0x2d6c45686671126 0x5ac59f800d101a) (w 0x1d244f489b10df6 0x72a043c75512a2 0x3be020814d0666 0xbdc09080731bc5)))) (q (q (q (w 0x190c02980ef0082 0xc8a020c0050646 0x442020c0410aa6 0xccc16187fb15a6) (w 0x24ea077c041029a 0x1a440b38671063a 0x26c411d823d0086 0x27a435180910df6)) (q (w 0x254405a87fb0e92 0x2c643e68ab70ef6 0x344068845049a 0x1440a68ad1144e) (w 0x191444a8553109e 0x2b4c07788511086 0x2b4c4238041000a 0x2c6404387cc8123))) (q (q (w 0x18944238845049a 0x53407788510122 0x213c0288ad3144e 0x191402088950aa6) (w 0x1fec14a8562810f 0x145698a270082 0x139c0894091810e 0x22542a9884f00a2)) (q (w 0x3c02088510122 0x2b443d98629010e 0x21e51387cd0082 0x2b4c1408ab707b9) (w 0x5b4043800d101a 0x102043c09115aa 0x21c3e640919676 0x213a043ca270122))))))) (q (q (q (q (q (q (w 0x146020889500a2 0x22540288053155d 0xf5c0c640518082 0x4a4106884b108a) (w 0x10444a814d0986 0x21c6514091810e 0x2542a388510122 0x2440138cfc8123)) (q (w 0x151c020814d0666 0x142013c0411676 0x133c013884708e6 0x9e013884680a3) (w 0xf5c00783c710a1 0x1de2048c849029a 0x2cc1bd85b9095a 0x18cc1848d170ece))) (q (q (w 0x9c56880910a62 0x3c4288407001a 0x14c04380050082 0x21c425814d07ae) (w 0x160208895108a 0x212a006c13b0081 0x3442784870912 0x124002884300a2)) (q (w 0x360a68179010e 0x534422875b1095 0x1d0442780051086 0x225402886670f4a) (w 0x21c020800d0986 0x214448c806e800b 0x21c013800d000a 0x1845d040058082)))) (q (q (q (w 0x2132006c41b083a 0x640494027800a 0x144c4d3811c8083 0xb1c277404987d2) (w 0x1463cb85e50bfe 0x213a029c5f90efd 0x211400788430992 0x142d0884d0f2e)) (q (w 0x16602c8558801f 0x15fa030c0050af9 0x1441e406f800a 0x2460028452810f) (w 0x113a049c0051101 0x1422540b3800a 0x3be0028a76816b 0x114207ec0051b91))) (q (q (w 0x1430a4111800a 0xac0388266800b 0xbc4317808a80e3 0x44e2b3883f126e) (w 0x210a08ec47f1085 0x11dc421412988f6 0x44e46c81128277 0x2142065c0cb004d)) (q (w 0x14c40664141801e 0x5362988218819b 0x140a0b5c4370735 0x15941ea416d8bce) (w 0x63658b85ea82f3 0x22a043c337010d 0x195c049408b962e 0x63e1dc833e8127))))) (q (q (q (q (w 0x1c20c4c5650311 0x9fc12740719a2e 0x65620388428327 0x210a0cec8b51085) (w 0xdec421419f86e6 0x6de1b588428367 0x210a0dcc3791085 0x129c42141bb894a)) (q (w 0x70e2548842837b 0x210a0e5c4ab1085 0x138c42141cf89be 0x76e259884283ab) (w 0x210a0eec36f1085 0x11d442141f1895e 0x326064884283f7 0x210a062c0c51085))) (q (q (w 0x12d442140bf817e 0x816258884283fb 0x210a106c4ad1085 0x14bc421420f86ea) (w 0x9366d588428433 0x210a127c4791085 0x11541be425388fa 0x2622a800884eb)) (q (w 0x131a003c455000d 0x115427a427b88aa 0x9fe012834884fb 0x792053c4b9014d) (w 0x189c20c41e587fa 0x3fe2b380fe8503 0x85a034c23100d1 0x61c63e42178f6a)))) (q (q (q (w 0x1e3c3df42878a6a 0x19f214ac28b101a 0x1c14385867502de 0xefc13a416f8642) (w 0x16642cf800b0b4e 0x1efa0c5c07d0316 0x13413c40938126 0x296c129404d8086)) (q (w 0x175433242758276 0xa6e48f889284f3 0x2062058c610101 0x56c14ec1db0055) (w 0x4ea14fc0e3000e 0x7f414e42a186ba 0xfa40e78518853b 0x75408f811085b3))) (q (q (w 0x11e004804685b7 0xb765f5869316c1 0xcc2176c11f11b1 0xaa178c359078a) (w 0x275217bc1bd0396 0xa2c3d9430986d2 0x3141294311804e 0x8e0fa8022862b)) (q (w 0x54c37887590eda 0x23f43bf87850296 0x5ba0fac63718ba 0x10041d884d71182) (w 0x2ef44fd878507fe 0x5be2e1863711ee 0x4ea18cc19f0275 0x67418ec1b9039e)))))) (q (q (q (q (q (w 0x6dc09d431f85ee 0xc8e0dc85968643 0x244c52881df0ca1 0x26643bf849d0936) (w 0xa5c31b840f0b96 0x5542a2433187ae 0x26c418086d50a4e 0x5560ef8a51042e)) (q (w 0x67403681b304a5 0x7f406281ab01d6 0x172c109406d8242 0xe40e680cc8427) (w 0x244c10d8544819b 0x78469141cd9256 0x86e29f85450a4e 0xcde2cb819f0055))) (q (q (w 0xc8e29885f10645 0x2d9452e81630cc5 0x58e2e581628677 0x33219fc1b90a01) (w 0x3344129813b020e 0xa8a066c323033e 0x67e3178537049a 0xa8e0cf83990a01)) (q (w 0xd1e0d985370b2d 0x3141a383850499 0xd3619185008693 0x94c09d81071421) (w 0x18c46808672820f 0x206413a826c869f 0x345c6808a8686b3 0x6bc2b9801c86b7)))) (q (q (q (w 0xb5465a41ad835a 0x22440f241af824a 0x2e3428c42d5891a 0x236c0e880df077e) (w 0xfa400588af070a 0xd7e0dc813a81bf 0x21221b0cb4b0865 0xd761ae884b1a1a)) (q (w 0xd2c6c681850abd 0x13a401c84330682 0x162c05f80e10432 0xfb42d481b90366) (w 0x654127813b06ba 0xd820c2c1f10cbe 0x7c40ca83ed01c2 0x3842f1884a81c3))) (q (q (w 0x133c09d824f030a 0x38648781f1032a 0x199a0c2c30b065d 0x303c42f40e181c2) (w 0xc2e268892c8433 0x10a0c3c1870085 0x19cc1d9804382f6 0x33c2f7805882f7)) (q (w 0x10bc1748c0a819f 0x22002c091000a 0x26005852b0576 0x68e0d182bb000d) (w 0x94e1298b01049d 0x198c174c4d11089 0x1f4c01187d6865f 0x171c26540238eda))))) (q (q (q (q (w 0x1ff4661885e8683 0x28bc115434b901e 0x6545a6813a8457 0x8ae261822a86bb) (w 0xd261a480c914d9 0xd8629b83710b2d 0x21221b1cb4b04e9 0x52c080436983ea)) (q (w 0x31742968305080a 0x2c444248d4b0e5a 0x7d441241019256 0x5f4037855883eb) (w 0x14aa182cbfb0bde 0xb8a1b5c54d00fe 0x3140d5436f874a 0xcde44e833686e7))) (q (q (w 0xe21bac3fd0915 0x1c6c1b5437783aa 0x70c67181a30012 0x2bea004c241097a) (w 0x5ca0d1c77d11f2 0x14c40604135826a 0xdae1fe879082e7 0xde606481d5049d)) (q (w 0x1d921bdc5231071 0x123c57c437d976e 0x2e64348438587fa 0xdd61c28375070f) (w 0x8cc5d080c30a85 0xe6e57d885e8187 0x1f9a1d1c77d11f2 0xdfa1a2c7eb068a)))) (q (q (q (w 0x1d6449589a906ca 0x196c0fe8ab486cb 0xc660ed83188763 0xa7632d85ad0539) (w 0x15021c3c9ad070d 0x276c1ed43b5829e 0x1d043bf89030906 0x2ec20b43b98f0e)) (q (w 0xed205dc6f1083a 0x9546a743b58a46 0x1cb41198ba1083e 0x240c291873515ea) (w 0x95649583871732 0x2ee1fe89030175 0x31ac39a8bd51779 0x18ec3be88f90efe))) (q (q (w 0x7f401543878a42 0x23ea18cc319049e 0x1c02343bb89a2 0x79c671840b05a2) (w 0x17ec120865b097a 0x38c04040078cb2 0x90432c85ab08d2 0xbbc00340478cb6)) (q (w 0x16c3ff40079836 0xe14396822d0466 0x2294183825c80b7 0x348403480b68103) (w 0x2de22b845d08b6 0x38e481838504a9 0x2263558089021d 0x3c626980f109f9)))))))) (q (q (q (q (q (q (q (w 0x1962087c6750112 0x2625f8b6b0012 0x20c41fe8725103d 0x2d8c32d84810386) (w 0x9760f689b883cf 0xb463be88f90bc5 0xe1642582ef8c6e 0x201c10383a70b61)) (q (w 0x24406838510f2 0x2dac5b181b10cb6 0x2ef2004c25d03ce 0x2dc409d41e79622) (w 0x9765788963099e 0x3521dfc22d03cd 0x1df447c8b650dc6 0xc1c36e40d58c76))) (q (q (w 0x224c0f9883100ba 0x1f941168775177a 0x1b8c47c877f0db2 0x20c21e2c63b0efa) (w 0x2d941e243c787fa 0x25c31d877d11f2 0x1fec065884b078e 0x2d8c32d81c30012)) (q (w 0xadc40943c590a2 0x79e0f3822f0346 0x275c1bf84cf0541 0xd7a150c3fb1092) (w 0xafc3e78d290216 0x18da085c1831a22 0x1f9415081e783ce 0x1dfc3be875911f2)))) (q (q (q (w 0x70c004884b0c6e 0x1f920e1cb6b078a 0x212c0e183c703ce 0x2dac5b18009078a) (w 0x2bec41c400990a2 0x96c0f082b48387 0x79e326805d0dba 0x6943c5805d1749)) (q (w 0x23fc3f4405d8606 0x24240e1425b8196 0xa8609388868387 0x3821bfcddd0f99) (w 0xf263be83c591f2 0x1df447c80e110d9 0x130c1e6c6370012 0x40411687fa87a3))) (q (q (w 0x1df447c8cf28203 0x18ea1e9c0cb0c76 0xf5642582d185a2 0x2e8a1edca91175d) (w 0x240c4958823118a 0xc521eec6370efe 0xa8a18ac3ed067e 0xac0e4822102ae)) (q (w 0x55e0fe81db113a 0xc541f683730339 0x1ff20abc1570393 0xcda110c86101aa) (w 0xd1c0fe8d171712 0xce29880330d06 0x19942dc85c3108e 0x209c0578ba283fb))))) (q (q (q (q (w 0xc562de88308547 0x8b44f783071119 0x1ff43db87e7118a 0x1b641fe83bb0196) (w 0x55c065863b0efe 0xc1e1e880091062 0x205440885c31265 0x7bc39a8174866f)) (q (w 0x1b143f287fb1062 0x29745dd85c30d42 0x8844258b650cca 0x6441838a2507a6) (w 0x1df437188f90efe 0xf4400480cb0c76 0x1cb40c985788443 0x1ef4291822d00c6))) (q (q (w 0x32c40188730fda 0x70c41d43078db2 0x70c2f183068387 0x199c43684d709aa) (w 0x1df447c86e30442 0xf44065863b0efe 0x8d409941c38012 0x4ce57b8aad03f2)) (q (w 0x20da110c13502dd 0xba40fe430795ee 0x2431b877d11f2 0xbbc42589690386) (w 0x7c40e441c39096 0x25a417483b08393 0x2a8c16841f18012 0x70e42581f10386)))) (q (q (q (w 0x1df447c80e11089 0x2ea0f8c0090c72 0x120c52e833b0d62 0x7f600488448177) (w 0x23e43bf84d10175 0xf1441840bb8efa 0x55c14881fd0176 0x208a168c6390efa)) (q (w 0xff422484810e4a 0x18dc41882df0efa 0x32c0d884c30482 0x70c004815705a2) (w 0x2c1419a801485a3 0x77c01081a10c1a 0x23bc06c86f5056a 0x1dd40a882890d3a))) (q (q (w 0x1dfc495864d045a 0x1b8c3c286cb0eda 0x18e43be88f916ca 0x12046298834802b) (w 0x225c26186a71046 0xad6481892b0362 0x542e483a9170d 0x1ff43e882b50fce)) (q (w 0x23e43bf8291012a 0x1f8a16fc6390efa 0x130c00ac7cb002a 0xa4404a80970176) (w 0x79c0f940bb8c72 0x1cd45848065177a 0x79e36c8903045a 0x79a0f9c89d0699)))))) (q (q (q (q (q (w 0x1a74449825b0dea 0x2eec5b28a5d002a 0x18e43bf877d11f2 0x2ec0e4806d03e6) (w 0xb4416f8291012a 0xe6200ac0090386 0x140414f890f033e 0x227457282bb0816)) (q (w 0x1b652488970d4e 0xb7c03680150ff5 0x2431c877d11f2 0x1b200ac2d10386) (w 0x1dfc3be82b511f2 0xb4400a80cb0c6e 0x22a200ac1c30012 0x1df447c839b09a2))) (q (q (w 0xd943f5406d8c72 0x224c37a871d03ce 0x2d9452e869d0cfa 0x1dfc3be88f91776) (w 0x1b407088310c72 0x18e43be88f90736 0x2002036c0090522 0x32c31c806d0346)) (q (w 0x18940d2406d802a 0x317449588270a82 0x51c418877f00aa 0x1a9c60e863704ce) (w 0x70c03681b10482 0x38c4004015802a 0x5600a884a80db 0x211406583c90c71)))) (q (q (q (w 0x79c40540bb8012 0x1ac436281330fbe 0x1a7444986a10dea 0x1ad45dd8b6501f2) (w 0x1dfc3be86e311f2 0x2ec1dd81910c72 0x32c31c8a25108a 0x35a070c009002a)) (q (w 0x2afc0328bbd00ba 0x1f7c47786130dba 0x2e4650846b0f8e 0x1b2c481864d01c2) (w 0x24ac36c88450f0a 0x32c51286390efe 0x240e18095002a 0x54c50f405d8176))) (q (q (w 0x2eec39a82fb054a 0x1fe41538b6514ba 0x2ec02e87f50fba 0x1df447c86d9108a) (w 0x5406586390efe 0x2534404405d8012 0x1b1409980131016 0x1a7435086b10d16)) (q (w 0x2eec52e8b651126 0x1e14388877f0d6a 0x18e43be86e311f2 0x1c940a48b0880cb) (w 0x2ee405880912f2 0x120405d80010cc9 0x1944498191112e 0x2541dd8a5d16ca))))) (q (q (q (q (w 0x1b8c3bf89031256 0x1df447c81b11776 0x125452c40018c72 0xcf434580130e12) (w 0xc0c1eb88930d3a 0x1fe43fb8b6514ba 0x23e42618bbb0002 0x1e143be892b0e22)) (q (w 0x5404a86390efe 0x7f40e1805d0362 0xc1c4a688248003 0x5401987cc802b) (w 0x4c57b86650b72 0x29745b2869d0d16 0x404a83bb0506 0x23e45dd87850e22))) (q (q (w 0x6c426186370efa 0x560fe805d0386 0x1c240cc849512f1 0x1a7419e868b0026) (w 0x297418183d71126 0x543fc87f716ca 0x240c38888f91776 0x1dfc3c2877d1256)) (q (w 0x7f400084c30c6e 0x70c02e81b1012a 0x418a83cd0003 0x70c004805d0362) (w 0x362c52140019096 0x7c418887e4802b 0x5cc47f885c8067 0x1f9c41a828b07ba)))) (q (q (q (w 0x18c5d1405d8f6e 0x207c41887b300cb 0x55a05dc1730fca 0x19441240d78892) (w 0x27ec5978b3d0f72 0x1df447c80bb0cc6 0x18dc3bf892b1206 0x2d94145838680cb)) (q (w 0x211c41887b30672 0x2ec03284d70fca 0x24ac481877d11f2 0x19602e86370efe) (w 0x2c72070c8ff106d 0xa9c031825f054a 0x8843a740e3845e 0x4ce59787e91a1e))) (q (q (w 0x8bc1c380e30f71 0x1a8436280e10266 0x25a426b833716ca 0x2ec0c886d904de) (w 0xccc3bf892b1206 0x23e45dd80d700ca 0xcc02e86370efa 0x1f8a070c0090002)) (q (w 0x24e2099c7b10516 0x1fa4687816f026a 0x1ee4290816e826b 0x4cc09a828b045e) (w 0x2d9452e86a10d8a 0x9bc5dd80e1101a 0x2ec0c887851182 0x1dfc495890311f2))))))) (q (q (q (q (q (q (w 0x17406b80650666 0x401986370efa 0x1b344f7405d8012 0x11ac3e387ad0fbe) (w 0x2e415b837f1942 0x1dfc36c800100ba 0x17600480330c6e 0xd92032c3a30c6d)) (q (w 0x2ee41c88d70616 0x35e3f5834506c9 0xa9c07182550f75 0x1dfc36c89030176) (w 0x2eec5b288930e2e 0x18dc3be88f914ba 0x1eec1ba83648177 0x35c05d81330516))) (q (q (w 0x2974449869d0e2e 0xadc5dd880d16ca 0x23e43bf89031256 0x19400086370efa) (w 0xce004803300ba 0x207a02ec8630001 0x1a2c0098831129a 0x2d9452e8bbb0d3a)) (q (w 0x1e143be871111f2 0x64404a81730c6e 0x26dc1708ace80cb 0x20dc55c8663127e) (w 0x23043b6877f167a 0x297435087070f0a 0x1df447c8bbb16ca 0x27ec42340bb8fc6)))) (q (q (q (w 0x8bc165816e81af 0x2ec4238ab70fca 0x17405c80650c6e 0x400481fd0986) (w 0xbd46a540338066 0xce019838480bb 0x11649882c10089 0x1fc18c84cf01ad)) (q (w 0x7f400a819d0986 0x26e46858159008a 0x5600080331436 0x2b941cc83410149) (w 0x3674022cd290a62 0x401989b9002a 0x23e42dc832e802b 0x76c38d877d06c2))) (q (q (w 0x2401881590c6e 0xfb444e89b91436 0x6ca018c0010c2e 0x14dc014859d04f6) (w 0x196572871b02be 0x56c1c983911a25 0xfb40188ae500ca 0x2430b8583113a)) (q (w 0x44dc8a1b047e 0x2122004c033002a 0x26e4004814718ba 0x214442580010066) (w 0x101405b810e8003 0x1b64116852d1812 0x52c5cc85230de2 0x2c2004c92b1392))))) (q (q (q (q (w 0x10aa00ac12100ee 0x16e400282570456 0x207c4f682970902 0x11cc26786590122) (w 0x211431d87870e82 0xc6065800107ea 0x104c01883330201 0x1d043bf8473099e)) (q (w 0x130c422863b0f0e 0x43f283f50bf6 0x155c4f640318196 0x32c31d87870e82) (w 0x2b5c00487f68067 0x1dfc20985fb0066 0x1e1c3a0877d0dc6 0x32c00087e50c76))) (q (q (w 0x15b421f80408013 0x211401880950012 0x41fa8473099e 0xa5c4e980328013) (w 0x104c0fa8ad68063 0x42fd87e50062 0xccc1b488468067 0x1f942fd88450066)) (q (w 0x426180090826 0xc1454b400996c6 0xb1c2b680390786 0xb140418531057a) (w 0x1b43fc403388e6 0xcc31d877f077e 0x1f942fd8661040e 0xce00480cb0002)))) (q (q (q (w 0x20d442e85210285 0x43f285fb0ffa 0x211c5a480888083 0x120c58d8ae301e2) (w 0x2aec481892b0ff6 0x198410382bd144a 0x1d0406587e50bf6 0x1dfc3be86e30f0e)) (q (w 0x402080cb0c72 0x81c02d88308083 0x18f43bf892b1206 0x32c3f285fb0cc2) (w 0x402085051446 0x212c004803300b7 0xe2004c0010586 0x14c4163818b160e))) (q (q (w 0x11cc16285fb0bde 0x1dfc49583508067 0x2401987990c7a 0x102019c0010fca) (w 0x8a032c0330986 0x54c0a587d50062 0x17ec4e78db116fe 0x1e1402084131446)) (q (w 0x31c01987590de2 0x1e6431e877f1256 0x2403280010fca 0x1f5c527886a8047) (w 0x2401980231006 0x16c5b180098fca 0xb0c000800907ea 0x180c05340098002)))))) (q (q (q (q (q (w 0x19ba011c6590cb6 0x33245178a970b5e 0xaf423880e90c5e 0x196416282c70072) (w 0xc600080090cb6 0x9ec01583b704fd 0x196c2fd80230062 0x4004862b0cb2)) (q (w 0x8e01180088063 0x9ec07380250439 0x196c31585fb0046 0x1eaa011c0310002) (w 0x8f411d87f9001a 0x1dfc481872d046a 0x81c1508aa30c7a 0x288c4dc880d03ae))) (q (q (w 0x2dac00384b9097a 0xc401183f503da 0x1984004865b0902 0x1e01380018002) (w 0x2c44446400d90e2 0xb0c0068d868047 0x2a940514025856e 0xe7c13d4031972e)) (q (w 0xa7432d865908e2 0x1c012823f0062 0x32c1dd863a804b 0xc64288845004a) (w 0xaf40078a250045 0x9406583c70062 0x54430940238012 0x8c14e40318f9a)))) (q (q (q (w 0x9c004898f0012 0x175438f83b88013 0x290c16780f30ba6 0x134424183fd0c6e) (w 0x8e3fe88010ff2 0x203a019c5a1008d 0x301c41a885f06d6 0xdac40d40238046)) (q (w 0x8c403884110f2 0x134429181608047 0x1f543e287cb0f8e 0x3401187d10fb6) (w 0xcc2d0829d0c0a 0x8e01280090002 0x1fec40687911091 0xcc0118661040e))) (q (q (w 0x9400480010b42 0x26013800d0f9a 0x9c004898f0001 0x7a2000c0071836) (w 0x3041f582c10aaa 0x2e82003c5650306 0x223437e82310466 0x148c5d687cc8013)) (q (w 0x189c144400d800e 0x343ea80af175a 0x2eb2006c00706fe 0x1f9400687cb06f6) (w 0x2632006c00706fe 0xa8a011c2270ace 0xdfc53982b104aa 0x18dc3bf892b1206))))) (q (q (q (q (w 0x1f2c56c8838804b 0x18dc3bf892b004a 0x74011884f0fca 0x622006c001001a) (w 0xc427540258a62 0xce1bf86370efe 0x2de45e7801105b9 0x1f2c3d8866d103a)) (q (w 0x1b6436587e50066 0x1dfc3c2892b1226 0xdfc012884f0c6e 0x4302800d0bfa) (w 0xce1608112801b 0x213a006c00d004d 0xa0400440418002 0x18c5fb8af5083e))) (q (q (w 0x18ec3bf86d91206 0x127c34887b30013 0xac43bf89130c9e 0x32c539863b055e) (w 0x11e3f288310082 0x4944d382d906ed 0xd0c10f802b05ee 0x15941f88a390c1e)) (q (w 0x11a02dc5dd0a62 0x268a006c027001a 0x2434840479662 0x18e240879c8013) (w 0x244c023864f0fc2 0x43f8877f1256 0x1e62023c00d0c6e 0x193a032c0cb0066)))) (q (q (q (w 0x18ec3bf891300c6 0x19046d84063801a 0x18f43bf892b0382 0x11c006806301a6) (w 0x11e02380650082 0x11c032829300b5 0x2292023c0410fca 0x207c0a886df05f2)) (q (w 0xc439a88770f9a 0x244c5bc89031256 0x34069863b0efe 0x11c02087e500ca) (w 0x1a445d0813e801b 0x2de46218bcf0dba 0x24ac48986d90e6a 0xc60a88adb0efe))) (q (q (w 0x36013800d1061 0x8cc5d083ad1871 0x26ac3488af5177a 0x244c5bc892b0f02) (w 0x1ee2023c6370efe 0x148443b867f0012 0x1e0439a80470c4a 0x1dfc4898b791206)) (q (w 0x3402083110c6e 0x34c3cc40098fca 0x6417883ea80c7 0x11141f887d30ae6) (w 0x6429080468033 0x18e43bf87350062 0x1dfc39a80468033 0x6402040318c7e))))))))) (q (q (q (q (q (q (q (q (w 0x1f940048063001a 0x2ddc3c4881e8013 0x18dc3bf892b008e 0x6602088470a42) (w 0x2600687e50012 0x360628a6b0691 0x30a004c0091061 0x1cd43968b791886)) (q (w 0x11e49589031226 0x202004c009004d 0x26ca031c52510ee 0x149c03140658002) (w 0x19402040638c4a 0x196004863b0efe 0x1dfc3138629008d 0x18c01840478c76))) (q (q (w 0x22a018cb79008e 0x1dfa023c0c10a66 0x211c31b878105fe 0x1e640238845092e) (w 0x19400487e50196 0xc2004c8310082 0x1dfc48186d91226 0xc63f280410c76)) (q (w 0x1f943cc80330031 0x20c401880cb0012 0x5a44614009804e 0x6343e082950f7a) (w 0x60c0b985350a66 0x1e6414582b70182 0x2401880010196 0x23d40e640198fca)))) (q (q (q (w 0x18dc3bf80410f1e 0x1f9401880cb056e 0x40048ca30032 0x10414985fa8013) (w 0xb0c06540198012 0x119a004c0090032 0xa241b3803f09b6 0x2600488308033)) (q (w 0x328a018c04b0efd 0x1d2c2fd40478002 0x58c1d486068097 0x3e45b280639126) (w 0x240134065845a 0xfc42b286188013 0x5e42f48a3880db 0x1e745a7801b11b2))) (q (q (w 0x2b12040c565086e 0x3742a08d2103c2 0xb6404680388107 0x226093843b057e) (w 0x18340d083350dfd 0x24ac0f082110a8a 0x1e14365876d0efe 0x29142488bbf0c72)) (q (w 0x194406e8097188e 0x27fc31c877f1226 0x23607c837c8117 0x6fc15980bd03f1) (w 0xeac39784a30042 0x3e403186b10d9e 0x20c31385230a4e 0x8240ba402181ba))))) (q (q (q (q (w 0x1b0c11a8aad176e 0x1dfc49588ad177e 0x18e43be86e311f2 0x18841f4850080c7) (w 0x1b1423082708147 0x1d1c31380f90d42 0x23e45b286e303c2 0x124403186390efa)) (q (w 0x244c32880dd012e 0x18e4ff86390efe 0x29e06d80dd04c1 0x2041f88b39096d) (w 0x10ec23140af8aca 0x402a805f0f7e 0x149c550813880bf 0x66c0bb800300d2))) (q (q (w 0xe0a885d9042a 0xfc26c83af1259 0x2e943ba894f1126 0x2dfc00185d90c4a) (w 0x1b2c37886d902a2 0x1df437188f90f0a 0x1b5c3638691115a 0x2de434a87010d32)) (q (w 0x1dfc49584911226 0x1f344ff84930c72 0x2402085470826 0x28a001c8510fca) (w 0x89c424880d0bba 0x104c1de884b0ace 0x13dc3bf878f0012 0x1a60298844807f)))) (q (q (q (w 0x1043f28003007e 0x4404d40038c72 0x22402f87bf13be 0x253a01fc0010376) (w 0xfc40288ef01b2 0xf7c223403f8002 0x77c34a405f8376 0x2c145c086790602)) (q (w 0x24c5508057025a 0xbe401f805f0f7e 0x7c3ec8317105a 0x1e1436581bb0102) (w 0x1e1c357877d11f2 0x18e43bf892b0db2 0x2b14327403f8002 0x1f240a88bcf14d2))) (q (q (w 0x1dfc4898b791256 0xb6428040578c72 0x17740b2802b024a 0xc045e78db10f8e) (w 0x20c14c851f0706 0x24ac27b805714e6 0x1dfc4898b790f1e 0x244c01f864f0c72)) (q (w 0x104c04086390efe 0x2b1201fc0090376 0x2de45e7864f014e 0x1dfc49589130db2) (w 0x21f43eb863902a2 0xc27b87e50826 0x1f9401f80010012 0x2d5c519403f8006)))))) (q (q (q (q (q (w 0x24ac3e68151179e 0x194432780dd16f2 0x15e31d877f1226 0x17e5298bcf0fa1) (w 0x176401680110d75 0x1f340a88ad916c2 0x1a4434c87610dae 0x37402b805f0532)) (q (w 0x1045bc864f0ca2 0x244c36588f90e82 0x1e143be87871256 0x24209863b0efe) (w 0xfc00187e50a8e 0xfe2858a32805b 0x4640b382710ff5 0x189c1c5857b028e))) (q (q (w 0x2de432880830532 0x1df449589130dc6 0x104c31c89ff0efe 0x104004803309ee) (w 0x151c1de87648113 0x8b45db877509ee 0x1b8c40a82b71006 0x1dfc3be878f11f2)) (q (w 0x10400484130c72 0x2bca044c8450112 0x1a443fd8a5d0326 0x1944158808914a6) (w 0x244c47c86e316f2 0xcc31d877f0efa 0xc3f280411096 0x84a001c851005a)))) (q (q (q (w 0x28cc303860d02a2 0x1b5c390870107b2 0x124434c88ad0d2a 0x1db4495809713fe) (w 0x244c5bc88590f0a 0x1a72016c6390efe 0x18943138ba50032 0x5445bf85d905f2)) (q (w 0x23e43c286cb0de2 0x18e43bf892b0efa 0xef434887cd0e2a 0x104c4ff802d0922) (w 0x2de442c809709ee 0x6631c877f1226 0x22016c49113fd 0x10400187e50032))) (q (q (w 0x204c15b88008033 0x203415b87fa8067 0x85c30481630eea 0x1e143b688ad0daa) (w 0x1e3c3be86e311f2 0x1dfc4898b7910b2 0x10401687e50c72 0x6600c81910006)) (q (w 0x22b415b80650ff9 0x23e43718b790e7e 0x1e143be89130eda 0xb424384930efe) (w 0x6402089ff0c72 0x36c200cc0030fca 0x194432782990716 0x2de449580090826))))) (q (q (q (q (w 0x19631c877f1226 0x1f1c2dc833f0ef1 0xe0c1c48bcf170e 0x4dc4ff86510532) (w 0x244c5bc892b0c0a 0x14c427b86390efe 0x104c27b80650002 0x2400c80030fca)) (q (w 0xccc02b40658082 0x25a202bc0090826 0xfc14b816309ae 0x1a54456870100ae) (w 0x17c32882990562 0x64004841313fe 0x1dfc4898b791256 0x1f9400180410c72))) (q (q (w 0x3e451a403f80ca 0xcc2e585c9042e 0x189c1c486070c1a 0x19440418299077a) (w 0x1db447c86e316f2 0x1df449589130f1e 0x27fc31c877f0f0a 0x1f9400484130322)) (q (w 0xfc02080190006 0xafc1c7403389ee 0x1dd401d8039028a 0x6e434e8ba501da) (w 0x51c3bc86d30366 0x16e42e585c9042e 0xe2c303860d0a8a 0xac414c8d430706)))) (q (q (q (w 0x1b8c5bc86510106 0x24ac489876d11f2 0x18e43bf87850efa 0x1f94004841313fe) (w 0x64402080030c0a 0xcc29884f7007e 0xcea019c0010032 0x1b5c10b860d09f2)) (q (w 0xee5298699115a 0x172410b87751469 0x181c30687fd0b96 0x64439f8d43056e) (w 0x1944158803b16f2 0x1db447c86e316f2 0x1dfc3c2877d1226 0x64420989ff0c72))) (q (q (w 0x64020803f0066 0x214400487e50006 0xfd415e873e8007 0x1dfc4898041148a) (w 0xe00185fb0c72 0x188446c811f0a35 0x20405784b703d6 0x6621b856507e2)) (q (w 0x186430d83e90bd1 0xef4424403394da 0x104c31c877f0fca 0xee02084f70012) (w 0x363a01fc003108d 0xde4006824f039e 0x17e5f686f280af 0x244c07a85210bae))))))) (q (q (q (q (q (q (w 0x194156876a80cb 0x23e43c288c10efe 0x1502040c6390efa 0x17a044c65103c2) (w 0x23042eb87e510b2 0x2243be88f90f0a 0x18e43bf892b1226 0x15c406405f8a42)) (q (w 0x6540dd87e50f1e 0x2431c877f00be 0x214401f803b0082 0x15e0008a6e8077) (w 0x52c06e85090531 0x1d4c47186511a42 0x244c5bc892b13fe 0x17e29086390efe))) (q (q (w 0xee001803b008d 0x1dfc1de850510d1 0x13dc209886f0c72 0x104c02f40938002) (w 0xc3f2809309ee 0xee020803b0012 0x298c11b84d711f5 0x1e14460803b108a)) (q (w 0x244c044877d11f2 0x18e43bf85211256 0x25e24d89fe8127 0xfc3f2809310a1) (w 0xc431c403f8082 0x29141de885e8063 0x18e43bf884f1226 0xfc2fd87e5001e)))) (q (q (q (w 0x400484130076 0x17c52085fa8127 0xfc3f280090826 0x219400180308013) (w 0x404980090076 0x21bc520885c8013 0xec01f85fb0012 0x1f62001c0010006)) (q (w 0x429d40098002 0xee00085b48063 0x20b201fc0010999 0x4442405f8002) (w 0x26e000886e8127 0x2012051c0010f7d 0x43bc40a78002 0x2c60008b94815f))) (q (q (w 0x35d205bc0011acd 0x46b940b98002 0x2f60008d6e8177 0x1092061c001138d) (w 0x404340c58002 0x31e000838c810f 0x79206bc0010389 0x401740d98002)) (q (w 0x36e000864a805f 0x3192070c00109e1 0x416a40e38002 0x6c0b58cc68003) (w 0x1e74547812514da 0x305c1f8851d169e 0xf0c53589e3086e 0x305c092801b04fa))))) (q (q (q (q (w 0xfc428e8b4f0f3a 0x59419640e7886e 0x3419f811c81d3 0x3ce243883481e3) (w 0x244c5ad8a5d046d 0x4061568bee81f3 0xeec407410f80ca 0xde418e80388227)) (q (w 0x224c52988ac825b 0x1e3c40641339776 0xc06582b70efe 0x20d2001c7e50c6e) (w 0x32e522864f091a 0x2a82001c0030081 0x4d6108865103c2 0x73c09bc3e50c8d))) (q (q (w 0xe00180268273 0x194433413f84a2 0x217c04480f88287 0x24ac628886910f2) (w 0x51651180031226 0x286a089c1131035 0x52e38c8a83150e 0x204440d8be51026)) (q (w 0x52a0a8c003047e 0x5140a5c003047e 0x5160a88003047e 0xbf434884150611) (w 0x194464c82ad0532 0x244c044877d13fe 0x18e43bf892b0a42 0x2edc48f81e282a3)))) (q (q (q (w 0x8d447c86e30cce 0x199c267835e82a7 0x3e40a841579a52 0x244c04487851182) (w 0x2f343be88f90a42 0x18e43bf892b0102 0xc746944081901a 0x214207cc1950376)) (q (w 0x802040c8470102 0x1fea0a8c003086e 0x204020415382a6 0x56e03f824e8103) (w 0x4940e582d91a51 0x73c622812882c3 0x6cc1ac4035806a 0x2245df41638006))) (q (q (w 0x238a0b5c13f02d3 0x1afc3fd81ef02e2 0x19440b582ab0d2a 0x124c49589130dc6) (w 0x27fc3bf877d0922 0x3c51185fb0c72 0x5be09f80810586 0x211a0b8c17103dd)) (q (w 0x244c065416f82de 0x1020b9c63d0efe 0x2914411416f82de 0x1dfc48980e082eb) (w 0x5bc31c80e1908a 0x62e2c1800282ef 0x5aa0c6c74b1075 0x14844ff86510926)))))) (q (q (q (q (q (w 0x1dfc49589131022 0x2042fd802d0c72 0x100c2e7888c8327 0x120434a81510256) (w 0x288c539864f055a 0x3d42fd802d0a0a 0x18e43bf89130326 0x4ae04081770586)) (q (w 0x1fea0ccc43b03fd 0x124c34a86bf02e2 0x1b8c09f89ff11c6 0x17ec016892b0efa) (w 0x1dfc489819301ea 0x5c604082c30c72 0x4410d8a5112b9 0x1aa408b8a5f007a))) (q (q (w 0x22b434a86b9079e 0x27fc11a86510926 0x5c43dc87ff104a 0xb40c980f50332) (w 0x1b8c357812b1096 0x1e1c49589130eda 0x18e43bf87850efa 0xb0c20984f70bf6)) (q (w 0x4fc040816f02ee 0x1fe411a8aba8023 0x64c1038293007b 0x1984161863d0efe) (w 0x10400880810bf6 0xc1c081888023 0xc2fa81888103 0x2edc456829a822f)))) (q (q (q (w 0x3d452e8a5316b6 0x214442287fb0b9e 0x1b8c47c877f1226 0x4ae406863b0efa) (w 0xa08bc011022e 0x5e4694416f8d82 0x2cc2b2816f0036 0x45c09580b38102)) (q (w 0x33ec2fd41178022 0x2940b64117822e 0x8fc14382651a52 0x4400380030aca) (w 0x1d43114007822e 0x210200cc0030032 0x1204246811107be 0x1b4535864f024a))) (q (q (w 0x16e00c85dd00b6 0x1b61f582ed1219 0xac01c839d09c1 0x28e4058821f044a) (w 0x4462b288d90fe6 0x20e434882791081 0x3b416d848d0922 0x6c40682ab0222)) (q (w 0x29cc24080dd00da 0x1df447c805b0c9e 0x6431d877f1226 0x4408b80070362) (w 0x45c00883f50006 0x16e2188002800f 0x27fc24081391665 0xc0d88d2900b6))))) (q (q (q (q (w 0x2104623883a81db 0x27fc2468117901a 0x16c07681258c72 0x6540a540ed800e) (w 0x311c19288608273 0x44e49188510226 0x2a1c214832706ad 0x8fc14381511436)) (q (w 0x1ca0a5c003086e 0x26e419383530a1e 0x54450d8a870852 0x44c21b814b030e) (w 0x6c00386390272 0xc00885310182 0x52e1918d2880e7 0x1cc0a580070249))) (q (q (w 0x332039c01101da 0x6542988029041a 0x6740ac809c819b 0x54c428409d8006) (w 0x3b609584f7101a 0x1ce31d877d00e6 0x212c092cc471019 0x1c0b6c63910a2)) (q (w 0x2142039c07302e3 0x1ce0398007070a 0x193c05e8afb1b11 0x5de2b6816e817b) (w 0x62631d80ed0ef9 0x820c9cc35022d 0x114132402196ca 0x34a2022c003047e)))) (q (q (q (w 0x304022419b8372 0xc40c480110a62 0x1e0b88073000e 0x1c2fd83f519f5) (w 0xfd40b940078022 0x3060d4800280e7 0x1dba046c2350119 0xc2ee817180ea)) (q (w 0x1ec0e38a8682e7 0xd1c5728d1704d6 0xc29880cd0b32 0xf2c00582028313) (w 0x1418e84330976 0x169403d82051492 0x5cc0c485a314d6 0x1600185dd032a))) (q (q (w 0x9720b9c5dd0edd 0x5643fd80b7033a 0x89c0088de3113e 0x18ec3be86e311f2) (w 0x2de0018481000e 0x34ec559805903b1 0x169432780b7003a 0x1dfc489817314d6)) (q (w 0x17f42b381410c76 0x4400285dd0a62 0x1f42b040b7800e 0x165c2cc814b16e2) (w 0x4405b85dd0a62 0x6740ab407d800e 0x193c00a8481030e 0x17ec0b080b510a2)))))))) (q (q (q (q (q (q (w 0x5060018a6b003e 0x151c3fd808d1019 0x56637188f90022 0x214431e86050efa) (w 0x244c47c807d0282 0x2dc31e877f0efa 0x16040038011000a 0x1fc21140058bf6)) (q (w 0xc0b18d1680fb 0x58e0468802816f 0x3b206ac23501a9 0x18e43be80110296) (w 0xb0408541898bf6 0x86a085c003047e 0x202c5e2819f8606 0x193c32880dd1012))) (q (q (w 0x2f1410d41a1827e 0x6840a98841074a 0x274085812b09ee 0x1df4008819100ea) (w 0x120432880dd1256 0x1dfc48981890c9e 0x4fc2fd80070c72 0x162c02c410b8006)) (q (w 0x674052826d04ea 0xc298823f050e 0x1204085806f01da 0x244c00881890c9e) (w 0x1c31c877d0efe 0x1f02002c5fb000a 0x29641787db010a 0x166a076c48d01e5)))) (q (q (q (w 0x74c0158a8706e2 0x61c1738aed1436 0x2a942ee823901ca 0x12079c003047e) (w 0x42e00880f319f6 0x18e43be815910a1 0x4402886050b02 0x207a085c10b00a3)) (q (w 0x42c1e3883110ae 0x142085c005000e 0x42c535807b1436 0x30d441840518006) (w 0x14431e877f1226 0x58c40a4051800a 0x42e008854710fe 0x30140e986010085))) (q (q (w 0x17c4014836d0b36 0x8fc69482bf0486 0x1fd2014c00300ea 0x4fc008854700c6) (w 0x42c4288639188e 0x1b8c47c80050b02 0x64402886390efa 0x33ea014c0110052)) (q (w 0x4400280290bee 0x212c62388508053 0x3b439280868257 0x68409585f702ea) (w 0x140c88029078e 0x18e43bf89131256 0xa600380510022 0x75c5df8c470149))))) (q (q (q (q (w 0x124c132814702be 0x212c01689ff0ca2 0xa1c50d805500f2 0x1dfc4898005047e) (w 0xa403780110c72 0xc09f8051000e 0x21440928638805b 0x142c0802d0216)) (q (w 0x18e43be86e311f2 0xe7c07e402d80a2 0x1640178d09015e 0x17bc2fb80cf0ab6) (w 0x1bc0088531005a 0xc02880070052 0x244c0c980048053 0xa402886390efe))) (q (q (w 0xb42fb80ca805b 0x18e43bf89130052 0x202a002c0050022 0x204a014c8091056) (w 0x2ab4447402d9392 0x24ac3718005005a 0x51c31d877f0efa 0x8c69d81b502ce)) (q (w 0x740088567044e 0x34840b54023800e 0x194406e88130a46 0x2143ea402d8c9e) (w 0xc11f88270f76 0x286c0a380551392 0x2002017c0031372 0x9e43484051811a)))) (q (q (q (w 0x3484046ca5d010b 0x37429180a58106 0x1df447c877f1256 0x151c02882ab0c72) (w 0x1df437188f90022 0x2a22057c0050c72 0xbd4172888b12c6 0x1e45cb84331a2e)) (q (w 0xb40b780230bea 0x24ac48988f90dc6 0x27fc3bf877d0902 0x442b380050c72) (w 0x26442a40cf8006 0x69c05f82288133 0x94c17281070276 0x24d42198d171696))) (q (q (w 0x17d403c8239172e 0x4432784810046 0xc0ca8005000e 0x160c01740239242) (w 0x2bc4ff40bf8006 0x29cc01680bf10a2 0x1dfc49589130826 0x2be00380050c7a)) (q (w 0x33a011c6050046 0x44003856700d6 0x2fb413c8050819f 0xaac05f869110a2) (w 0x23e4371802d0ca2 0x124c248892b1226 0x18e44ff877f0efa 0x181400280110a8e)))))) (q (q (w 0x8e00380cf0046 0x30c29189a30149 0x1df447c80db1bae 0x194415582ad1256) (w 0x14631c877f1226 0x34a2052c3a51511 0x394061c0ef039e 0x3bc03b8dec819f)) (q (w 0xe408481d50152 0x49c10f822505b2 0x54a054c003113e 0x120402884f7019e) (w 0x244c016877d13fe 0x18e43bf892b014a 0x2cd40118007000a 0x11c02313fe))))))
set_option maxRecDepth 65536 in
private def yy_delta2 : List (Nat × Nat) := [(0,900788651058438164),(1,180),(2,1058448175403049016),(3,905325788072452152),(4,11275305000),(6,1085496715363180634),(7,17114734827),(8,126456320434232),(10,972877035851686024),(11,110513066680473),(12,1085494518890537161),(16,2341928589257490584555788529379100184551478231581652869172),(17,9372031459217619492920),(18,1085496718316347575),(19,120),(20,64080447974943088368640058),(22,14021128906141946847290),(23,107603031922749034682581113),(24,16108069098),(25,8892393622248250679454),(26,557139516236361804215219355738),(29,130307833036972),(30,126039003151962180055351355),(31,1008927826794610844),(32,124),(33,100616656674968),(34,129208119910568),(35,17047617766),(36,596758131629490405212138578078),(37,140196122140757),(38,7785399798050401337496),(39,72544293992041606983000217),(41,207266331238491),(43,16107167847),(44,8781695141208057798856),(45,14295834777),(46,23892672709),(47,13422788680),(48,128108541313192),(49,21104030033901641366162719680990969896),(50,8458710699116307488826644457021468),(51,462804125310120418611111156828288617480210),(52,207272975245403),(53,8560329698827304501417),(54,1085494518890438825),(55,131957033337000),(56,918840988759589026),(57,77077544351026512300564536),(58,1067480119575486633),(62,64080595526401871513346200),(63,116558635663509),(64,1085494517279678617),(65,107598013939937141179711549),(66,115457101728118752934084636),(67,14227832916),(68,1711563579859943469),(69,2576175541247758906286965925511209),(70,115457101728130299953774620),(71,8855473075662380572712),(72,123159866572952),(73,17046683772),(75,563016480384983096),(76,8892393620047079596201),(77,15436054630),(78,14161354842),(79,8892344068355275432072),(80,25637666910),(81,10201563160),(82,13135225823443642024062),(83,12214829110),(84,596755109130428880907091902554),(87,5152259458005509140785213278470200),(88,15906717853),(89,8892371098201457500343),(90,123159866671304),(91,584378731273521077912344092762),(92,15034122333),(93,195728774234180),(94,945901046822385040647447896189),(95,107603031981305176693997689),(96,129208120131767),(97,68010194875592806915039322),(98,131957301944492),(99,1144030862041161821),(100,102815008776282),(101,1711491017931202651),(102,71335294367426390466707546),(103,72846082657523056751599706),(104,54500619694764619603040166026785554456),(105,132506252026009),(106,314473344153926488061481779255),(107,109959484973125),(108,1531333830576349204),(111,72846562340430114905874595),(112,207274049847520),(113,16108069021),(114,132506252353719),(115,42207877508786899018050358030393213019),(116,596759038729742035899320328348),(120,8892389111500321022042),(121,596758434229920725489451221175),(122,208915598368813),(124,1058469621785878618),(125,8670929080880995778709),(126,67707963425193848760467637),(127,132506990731433),(128,1711436583984914461),(129,596759038692808002159370371225),(135,8458710705773921901488453418967099),(136,72846414748463126317088904),(137,113950630525655312522780763),(138,14500852278518685851676),(139,933483565266114276991091564628),(140,1085494515132055716),(142,999914579554418778),(145,13135613073079688339529),(148,999920077112557658),(150,71032693928100012605423706),(153,63478344428853673645668469183896338460),(154,7708048547674288190192588278800409),(155,8302034753246746714265),(156,129206911950938),(157,999920077649821786),(158,14094344355),(159,53),(160,4259959602164869732496084389128578357164744794),(161,567654465922655666141553035297287934795804),(162,567654465922655667958594715504463737970813),(165,1062978720179347546),(166,1058473471284469929),(168,1013430876733251746),(170,63477857651007468051259260270970994716),(171,115461086733819108698087514),(173,67103500510882931324133466),(176,1085491217536622682),(178,8892402629447102455981),(180,7708197100478153718958403124363292),(181,940942028866962123896289443868),(182,76775644820422591467184184),(184,8892402627247206736041),(185,1085497268340842665),(187,127007083389097),(188,8892371093803075444872),(189,959382731389051049),(191,132506654793897),(194,8523355144236721316035),(195,127005875265688),(197,14295687321),(198,8855391987229185146971),(199,8302039252998284779719),(202,14295916634),(204,140202833780889),(205,129206240862298),(206,14161297498),(207,881439000449091462113383481372),(208,940942032077155020361177710632),(209,207266465587307),(213,129205166956698),(214,8892123369982295048344),(215,8892402629447035519137),(216,905323592807555193),(219,113813212455002),(220,129206509461594),(221,123709890928730),(222,123709890863194),(224,1603410123626815524),(229,123709890469978),(231,123710025097306),(238,112713566543962),(251,13577312598339336118313),(253,116012101099610),(258,121510330343514),(262,121510330736730),(263,113813078171738),(268,8634085099339497635896),(269,107597202157079513656524828),(273,8892375578158967365768),(284,1085491219550085273),(289,959378882964111529),(290,8117540287063461896354),(291,1013427026294808729),(292,544758907139062824872390623380),(293,1630431714545844266),(294,873801142919979098),(300,819750800968704165),(302,34896808521239541607178085601845539101796335026231),(313,69293758101630152677024596340655767580),(314,8117513259417108389978),(315,139651869786294),(323,1044962119425343651),(332,29017651170518961222033452),(340,1032557459199877868250379067451),(356,13825958071),(363,102816485286051),(365,72846082657523053999882330),(369,9371999901034610196536),(373,572025879535558747),(379,123709890592858),(393,8855256894083771007033),(398,8670983145520021233754),(399,8670983138370645147738),(400,8191345276107676557402),(402,230905831235675),(408,38388007003780587513782312),(416,8671010159969147633827),(421,70730425426570422969434194),(422,1062978720179380314),(423,117112149811369),(429,959373385405898901),(430,8191345279406614052954),(433,66498668612143802473422938),(439,76775423576628529286029368),(443,1013432525530710106),(445,128657088340052),(448,127008828203161),(466,1144030867007455301),(467,9371765728147974070329),(473,959382731254735001),(474,195720250761257),(480,227054654545955),(483,14227824723),(490,1080992561953185848),(493,4523497335070440032137844368801940),(501,1085498367181136041),(506,17114652897),(507,22971841336692315326291996),(508,1144016572148727959),(513,218259165700130),(519,66528037437488),(522,1711563579859837011),(529,918833841128571028),(610,954873082366435352),(612,68727597703259),(613,1058472919918264490),(640,1687739),(646,873797845458894999),(736,12550840468),(738,9371765736944067092537),(739,1040445327000658083),(746,1751970081485447198),(762,127008828465333),(765,2089050),(773,8855491107653075984456),(775,8892402629447505420493),(776,131952670974112),(809,8670987645269411512482),(827,9371954916720819519583),(836,227055728476210),(839,3318025),(840,213310356422684),(842,217708402933788),(844,222656205258780),(851,12550840484),(858,3416379),(861,520009945263184042463282894520155323465752),(869,3481897),(881,3383607),(904,3481929),(909,873797844385079445),(918,229254751731762),(920,1071985919098699949),(921,102265051635863),(923,1711436583582261277),(926,8670929096825860694165),(928,3514721),(933,68727597654101),(940,3416427),(950,3481969),(1015,8892371074559071535267),(1040,229256563744853),(1078,14094456518576550183008),(1093,1603410122418716726),(1100,1008922878186094661),(1103,15100936345),(1110,216059135492124),(1120,3481959),(1131,8855491114250145751124),(1132,132507192058014),(1148,3383679),(1153,3416405),(1158,16174620832),(1161,3416445),(1169,3449209),(1171,589327771199949475862355165379),(1173,3416421),(1175,13825794206),(1177,8523817070),(1185,1071984270166769859),(1192,28186746972),(1193,25503178877),(1197,69827377872988),(1204,8523817054),(1206,3121273),(1228,8389599324),(1236,23891632196),(1239,208915598680149),(1240,195719647043657),(1244,12282405028),(1252,23891632164),(1255,8120975396),(1265,65289853509024612403929224),(1279,68727597662264),(1283,25637544063),(1293,12282405012),(1297,15705358435),(1304,1414163272303042586),(1311,117111008960665),(1314,208915598680155),(1320,2804125800877313556508),(1321,208915598680141),(1322,1085498367650930864),(1326,210015244525599),(1333,132507057873052),(1334,132507192090782),(1337,68727597400120),(1345,129206912049330),(1347,959373385405841557),(1356,8892402629447102578844),(1361,819747501359702073),(1362,117110136520861),(1363,195718774595620),(1372,126458065084500),(1376,8633918499143734804634),(1378,29017651170518961221894172),(1390,23892672548),(1405,210015244656747),(1414,126456052375714),(1416,1917027),(1429,1477227411921223688),(1433,123159530414173),(1452,100063678767145),(1453,1711436584387567645),(1458,210015244656687),(1462,100066833408057),(1489,1603468390025469972),(1498,8121016356),(1500,8389599292),(1503,2804179850670448672796),(1504,68727597703253),(1506,208915598581837),(1516,14093884482249371795486),(1526,210015244476447),(1550,117110539198617),(1562,208915598630997),(1570,837759151493054619),(1571,13909417057456738754619),(1573,8301994199406469128328),(1575,12148162597),(1576,229260322553963),(1581,210015244574767),(1584,102816284008602),(1589,1720444883556900943),(1590,563016480385048632),(1603,8855473066866287550488),(1613,107212988154007),(1623,139646366236764),(1629,123708883976353),(1636,99517145047188),(1653,1085494517682479270),(1657,210021754331227),(1661,1008875044128645176),(1672,1040432131183288470),(1676,815246101829664916),(1680,195719647174733),(1681,22971509232241996432949276),(1684,1687735),(1697,29017651170518961557438492),(1702,14094915893435122303044),(1705,8121049156),(1709,102265185853589),(1728,7859231810341714550933),(1732,8634085149369223168093),(1743,8634112146777865838632),(1751,7822239208911122407465),(1771,8265096218102433816648),(1778,873798943896707223),(1783,8633760840166997958697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready2 : fits4 (runProg 6 (evenMask 217) (yy_bank1,get4 yy_bank1 0) yy_prog2).1 yy_delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank2 : Store4 := carry4 6 yy_s2438119 yy_delta2
set_option maxRecDepth 65536 in
private def yy_prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x20c17a84f701f9 0x65420985231352 0x217a028c0030902 0x36e43988270662) (w 0x27fc240805d01f9 0x18e43bf892b000a 0x1760018195000e 0x17d411f825d1115)) (q (w 0x24ac4ff84810486 0x1df437188f90efe 0x3b600181950c72 0x2fc05780d51115) (w 0xe0c1c582e301da 0x4402e84f70532 0x244c01682ab13fe 0x29cc31c877f1256))) (q (q (w 0x1762098005000e 0x17602e802302d9 0x235c3058123033d 0x2be0c88665027e) (w 0x17400383d506dd 0x862011c023000a 0x121c1a780fd05ea 0xfd400189ff0902)) (q (w 0x8c2fd80050022 0x100c1a5405d800e 0x3d44e486950292 0x203c3e8885f017e) (w 0x121c248892b1226 0x18e44ff80dd0efe 0x8c2fd800514e6 0x441fa805d000e)))) (q (q (q (w 0x1cc00840058046 0x1600280230bf6 0x20243e38135177d 0x140204007827e) (w 0x460ca80c0800b 0x2e8c0a3805504d1 0x8fc481892b154e 0xaac04640238006)) (q (w 0x19440638d890936 0x217202ecb5b0c9e 0xa343db40738286 0x31ac139408d8fa2) (w 0x244c5ad87b9017f 0x2fc3ff40c194ba 0x2d6c52e80c1050a 0xa143db40bf9226))) (q (q (w 0x23e405f80c78ffa 0x18dc1d3877f0efa 0x1f4414187fc817f 0x2d6c529811481ab) (w 0x18dc3bf8913101a 0x1404a828f0dd6 0x3b609f819104de 0x10cc1ad81dd04e9)) (q (w 0x8fc121820d061e 0x922077c00302f6 0x3bc04880fd06c6 0x8fc0bd8243041a) (w 0x12044a840ef8006 0x23e4491810782ae 0x244c02e41098efa 0x42e3be88f90efe))))) (q (q (q (q (w 0x18dc085809d0211 0x214407680ef101a 0x6540a240ed908a 0x41c316810281df) (w 0x66c00182c114da 0x3bc491880d0216 0x1e14460877d11f2 0x211407686370efe)) (q (w 0xa3415487d281df 0x3bc046880d0182 0x1dfc3be891311f2 0x214407680050c6e) (w 0x203c08080728183 0x230447c83251226 0x1dfc3c2877d1246 0x1aea039c0c10c6e))) (q (q (w 0x316c52e8a5301ea 0x244c04a880d16b6 0x211c3c387410efe 0x1fd2060c77d11f2) (w 0x2fc076c7ad050a 0x30442240bf800a 0x1cc05f88510c6e 0x202c032883680e7)) (q (w 0x23e43278c350926 0x1e143be89131182 0x108a032c6370efe 0x584190800302b6) (w 0x1fe414287b0817f 0x3be55c80828183 0x1f02081ca070c41 0x2042083c7db051a)))) (q (q (q (w 0xa6415581e1176a 0x1dfc489864f0ca2 0x104c12186370706 0x426001823f09ee) (w 0x40e3be88f90205 0x27469481cf017d 0x12044ad40bf81a6 0xfac2dc80bf0217)) (q (w 0x193c24080c2817f 0x2fc31b877f1226 0x1cc42880e50212 0x17540d78848817f) (w 0x1a4448686650b72 0x19440808bed0556 0x1dfc3be891311f2 0x90c1c1880d0c6e))) (q (q (w 0x19400180e5047e 0x19603980bf10a2 0x150205fc0d300e5 0x6b40d781471446) (w 0x9dc169892f0416 0x1dfc495890d023e 0x89c00e8637013e 0xc03980bf00ca)) (q (w 0x9dc1058cba8187 0x40c31b4101921a 0xe9c06183f10ae6 0x89c0398005017e) (w 0x1d2c418406580ca 0x43a061c239017f 0x1df448988c111f2 0x203431b877f0f0a)))))) (q (q (q (q (q (w 0x43e0e783768213 0x146417b8225113d 0x39409382bf021e 0x10bc1878d80822b) (w 0x65421b81510856 0x19a08fc0030376 0x1cb41e0828d047a 0x288c4068d9f0112)) (q (w 0x34a4332810f0092 0x3bc20a849f057e 0x193c328848101ba 0x240c27b80050582) (w 0x24ac3be88f91226 0x4fc08f86370efe 0xd403f8d188093 0xb6c01c81b70252))) (q (q (w 0x89408782f70056 0xc08a8161043e 0x454024810680cf 0x126002806500e6) (w 0x288c32780830ca1 0x1fe20984f701f2 0x19c07280610205 0x1dfc495891300fe)) (q (w 0x45408380490c6e 0x1260328073000a 0x8e411282f70151 0x7c44f80678006) (w 0x140248aa30362 0x126001806500e6 0x1ce00180730186 0x41c0248109108d)))) (q (q (q (w 0x1040398065000a 0xc03a80988093 0x4e46f787d480cb 0x1dfc11f805318a2) (w 0x28a039c0030c6e 0x19203fc009051a 0x1960c18d2919d6 0x62c039c0730119)) (q (w 0x124002804100ca 0x2084192883480cb 0x249c01f86768133 0x1c6c6ad832b041e) (w 0x472054c003099e 0x2b46f28733041e 0xb0469483810152 0x2a600184cf002a))) (q (q (w 0x171c62289530ced 0x34a42f382c10152 0x20400f80b5002a 0x2122054c00302fe) (w 0x67462885c71532 0x244c04c89690152 0x5431b877f1246 0x34a405a801f0bce)) (q (w 0x5fc11f80810702 0x5600180650092 0x23e402e81410295 0x1df440680531226) (w 0x23405986370efe 0x1240bf8005002a 0x56428804100ca 0x24ac0178a6b01e5))))) (q (q (q (q (w 0x8e455286370efe 0x540bf823f0032 0x102029c0030092 0x14c00a8115017e) (w 0x94160811080bb 0x2fc4a980ce804b 0x9431b877f1226 0x5fc02e801b00fe)) (q (w 0x14c0248005002a 0x964b680ca802b 0x14e001817d0fdd 0x17643c83a51aa5) (w 0x19605382850145 0x260048283014d 0x2063d982850ff5 0x540d88005002a))) (q (q (w 0xe5407e408d8006 0xfca051c003072e 0xecc05180a784ee 0x120465740a98006) (w 0x1e4211810501d6 0xa056c0030236 0x42c07e40b3947e 0x214400180b3061a)) (q (w 0x236400183b3015a 0x1d4054861d0b72 0x23402082270ace 0x2a600180150092) (w 0x484055814d07f1 0x159c0b98a6b00ee 0x29c30e40778006 0x441840a7844e)))) (q (q (q (w 0x16408681050252 0x464299818105a6 0xfc0ae80550e36 0x29c058803b0846) (w 0x2d403b80530ace 0x5404680410152 0x2952000c0030092 0x402482270ace)) (q (w 0x42dc89328003 0x2a405a807700ba 0x600a8049011a 0x10ba01dc1710005) (w 0x90c0158263040a 0x834122402b8006 0xec2dc82eb0056 0xae001856700d6))) (q (q (w 0x30201dc2850fed 0x88c0da802b1782 0xe9c063801d0122 0x5404680410002) (w 0x1402982270ace 0x1882000c0030092 0x1b400e809f0202 0x159c113800101a6)) (q (w 0x600180150092 0x400a8b6d0009 0x2e200ac0470003 0x7602089990316) (w 0x2664424848102ad 0x212c679819d15f6 0x1df447c81870082 0x4428801d0c6e))))))) (q (q (q (q (q (q (w 0x21406d401d802a 0xb45ad80f514ba 0xae000885114a6 0x6c4016c0810009) (w 0x2da01fc003003a 0x3341218423040a 0x12600180750a62 0xae000802b10d9)) (q (w 0xc03c83b30091 0x10459989988093 0x54089804880b3 0x244c3be88f90056) (w 0x431b877f1256 0x64401f80590082 0x47200ec01d005a 0x6e40e581bd00fa))) (q (q (w 0xa015c003063a 0x3b4002403f848e 0x10c64d850c8093 0x8fc688801d007e) (w 0x10e00180150582 0xc6c40f8b2b1061 0x1c4433285b90ac2 0x18dc3be88f90f0a)) (q (w 0x1bb4347801310a2 0x25400b8381051e 0x60c1378191000a 0xc09f8043002a) (w 0x235c25080ae8027 0x311c015864f0ca2 0x25a433284cf1096 0x64448981a11a52)))) (q (q (q (w 0x326c0c1804d1206 0x23e4160823f1a22 0x18dc3bf892b0efa 0x4021801d02ee) (w 0x21440018013002a 0x2c1ad40138082 0x193c24081511992 0xfc032896d0006)) (q (w 0x2e0028013003a 0x90c0aa80b7104d 0x1446a183830c1a 0x17d41a78c47158a) (w 0x120415682ab16ca 0x2ee4495876d11f2 0x1dfc3c2877d1332 0x124189800b0c6e))) (q (q (w 0x1d401f83a700ca 0x64400080050826 0x4c00a801d09ee 0x342005c003027e) (w 0xc0c09180f50e6e 0x103a015c8291076 0x2ee415681551a86 0x3d44958087103a)) (q (w 0x23e45b2877f1226 0x4fc31b8c470efa 0xc0c10d8a308087 0x199c5ec881f01ee) (w 0x1cdc34c86ed051e 0x2d946238043178a 0x244c495802b01ea 0x23e43c287110d6a))))) (q (q (q (q (w 0x18dc3bf89030efa 0x684428802b827e 0x18dc3bf892b1226 0x5c0208001000a) (w 0x7427b8191012a 0x1312021c0030016 0x24ac10d83030076 0x1dfc5dc84a1093e)) (q (w 0x30403286371332 0x17241ec403b827e 0x22b4304840f0e42 0x23e41558b6514a2) (w 0x2ee4250849f0eda 0x26643c2877d0666 0x12418986370076 0x10c1d380650182))) (q (q (w 0x7427b80130016 0x2e00080050322 0x4ca009ca1b0005 0x29744258b6501ea) (w 0x4c40680d516b6 0x1dfc489885100f2 0x1431b877d11f2 0x10400180010016)) (q (w 0xc0938c4a8027 0x2c02d801f0026 0x321c146808e8027 0x1cc03f401d80fe) (w 0x143c308403b9546 0x5444dc832713c6 0x1eb2021c003086e 0x124c2488c47000e)))) (q (q (q (w 0x4442589991772 0x24ac48986cb005e 0x10c31b877f0f0a 0xec0c38a1b150e) (w 0x6c0838001003a 0x140098aa300fe 0x2f2003c0030016 0x1dfc4898851008a)) (q (w 0x2db4023877d11f2 0x1c000800b0c6e 0x1452008c041000a 0x1cc2009c10f12a6) (w 0x2722017c5f10372 0x20e446b8609032e 0xf94009403b8f96 0x4e01b8127088a))) (q (q (w 0x21c01d84810639 0x1db43bf892b1076 0x207a01dc6370f0a 0xa1c0ce803b0046) (w 0x8fc694801300de 0x1dfc4898015000a 0x44000800b0c6e 0x45a009c003000e)) (q (w 0x18dc00980238e96 0xc7a009c001000e 0xbc07180c5006a 0x102017c14b0372) (w 0x4dc05240138026 0x43c01784811256 0x18dc3a589990efe 0xdc00980931082)))))) (q (q (q (q (q (w 0x4400080071a52 0x4e00180150702 0x240d88b590055 0x254009880d0b8a) (w 0x40058007000a 0x26001801109ee 0x4e00080230c6d 0x563de828d0fad)) (q (w 0x68c694831d1091 0x67400a89990902 0x7431b8013030e 0x24083807f1546) (w 0x2c00080050022 0x36bc3e54001800e 0x1f2414187f6800f 0x1f2c14687b08013))) (q (q (w 0x4616180008017 0xfc2fd80690c6d 0x273a009c0410002 0x2c3200ac003189e) (w 0x51c31881ad027a 0xc11389cf002a 0x40078a230026 0x38431b400f8022)) (q (w 0x31a007c00f007e 0x19400085fb0992 0x3c016401d800a 0xfd400e400f8022) (w 0x44000800f0026 0x401285fa801f 0x1dfc3a5803c8027 0x17ec0148637078e)))) (q (q (q (w 0x5c00780110002 0xfd4009401d8006 0x1040078001003a 0x3c3a580c08027) (w 0x14008801300ca 0x352007c0010bf6 0x62c00285fb0992 0x40cc800f0002)) (q (w 0xb0c02580068023 0x1400780110002 0xb0c55140118082 0x400780050022) (w 0x25a426780f08003 0x340d58851033a 0x226410d40058002 0x193c63684a1093e))) (q (q (w 0x1dfc489892b0ca2 0x20c40c8813f0c76 0x307400b80d30082 0x5a2007c0030002) (w 0x288c5398d2101ba 0x244c00082910c9e 0x4fc31c877f1256 0x415b81b08023)) (q (w 0x26c45df40138006 0x3746c485230112 0x4fc32786511bae 0x7404c8004803b) (w 0x244c49580010522 0x227c05f8066803b 0x18f43bf8923003a 0xaf460e8013003e))))) (q (q (q (q (w 0x1040018001001e 0x1dfc491801c801f 0x307400b801d8c6e 0xc00080d3057a) (w 0x1d2c03340238082 0x7415b889f000e 0x3c60e8013003e 0xc0008023057a)) (q (w 0x13c1a6400f8082 0x402380138006 0x7840e0401d801e 0x1944250849f177e) (w 0x24ac489801d0c9e 0x20c414886370efe 0x4fc00b8001183a 0x3074418874b0006))) (q (q (w 0x20c402580030002 0x760018001183a 0x24c00980570135 0x9b40a38aa68027) (w 0x2ec00980d900aa 0x18dc3bf892b1206 0x7402f80d7001e 0x460e8831002e)) (q (w 0x4e00082bd0006 0x25c24e8bbf1771 0x20d4043883b03ee 0xa443e58007103a) (w 0x18dc3c2876d0002 0x375c4ff4017827e 0x53c3e840098012 0x193c55380dd177e)))) (q (q (q (w 0xa440918bb9135e 0x5c004813f0002 0x1dfc49589031226 0x307415b81b10c6e) (w 0xc00780130002 0x194409f80208013 0x1ad43b688f90dc6 0x1e143be892b1226)) (q (w 0x1fe431c89ff0efe 0x5e42080071076 0x2ee455383f70435 0x48c18180010522) (w 0x128409f89031256 0x18dc3bf881f1332 0x6c460e84f7002e 0x4c0008009056e))) (q (q (w 0x22a004c003001e 0x4fc3e58841000e 0xadc004818d0e96 0x3c0098001183a) (w 0x415e80410006 0x2600681aa800f 0x3e0ce8c610259 0x5a2009c37b0105)) (q (w 0x37400082911a42 0x5e09f85230c9e 0x24ac489864f1b12 0x24007401d8efe) (w 0xbdc0018241001a 0x7e1208002801f 0xa010c26b0005 0x2b04001402380f6)))))))) (q (q (q (q (q (q (w 0xae07e80028053 0x348a016c13f177d 0x90c001402f827e 0xde03a8002806b) (w 0xa01dc5f50005 0xb5c001403d8d4e 0x10e2e08002807f 0xa022c73d0005)) (q (w 0x3ec0014049848a 0x13e3298002809b 0xa02ac0710005 0xd3c001405786b6) (w 0x16609f80628007 0x18ca02dc13f0115 0x1f2a02ec01f032a 0x134021405f80b6))) (q (q (w 0xf6000803f007a 0x288c000801f0029 0x116c1254015807a 0xbc098812f0d12) (w 0x124c24885410112 0x3c426780a0805f 0x1d2c0238001013a 0x20c431b877d11f2)) (q (w 0x127c0b5403d802a 0x24ac489864f0942 0xa4431b8bb90efe 0x20c401e8a230002) (w 0x12c418403d802a 0x1f4200ac015007a 0x1141ed403d864a 0x654006800901e2)))) (q (q (q (w 0x400f8a83000e 0x183c2d280548013 0x39c030803301be 0x242408487108a) (w 0x2a0c15d803914da 0x415c801f056e 0x415b8aa313fe 0x12004c007002a)) (q (w 0x260238009017e 0x1c15b8aa30021 0xaf40008009002a 0x8c07440098002) (w 0x10a006c5010086 0x17740068a6b0046 0x3600080090a62 0xb2008c03701fd))) (q (q (w 0xf442f8015876a 0x2122011ca450922 0x109c010403380a2 0xf9c194825906aa) (w 0x862b28ceb02f2 0xd7417a84cf1a99 0xae401080910056 0x7c0ca82b70a02)) (q (w 0x23e4495801b0002 0x244c32784810efa 0x4400386370efe 0x374011800d0012) (w 0x248c49589130c9e 0xa4431b8bb90efe 0x2400680110002 0x1dfc49580328023))))) (q (q (q (q (w 0x78456e40218c6e 0x193c06e8491005a 0x18dc3bf892b1226 0x845dc80010522) (w 0x2ee43bf89130c9e 0x3400880190c6e 0x94002400d8012 0x2fc0074005801a)) (q (w 0x14c42ee8165000a 0x16004800d0002 0x250c2ad832b125d 0x32412688d90a66) (w 0x127c01681d70052 0x159c41880530e96 0x193c06e80010522 0x2ee431b877f1226))) (q (q (w 0x7431b400f8012 0x4600680051772 0xb40f081110381 0x13dc16d8013093e) (w 0x24ac00082910022 0x244c32780dd0902 0x245dc86370efe 0x34002800f0036)) (q (w 0x543e54011800e 0x443a584911072 0x193c5dc80dd001e 0x1dfc4958913000a) (w 0x4148800d0c6e 0x4298805c800b 0xfc027400d8012 0x40048531003e)))) (q (q (q (w 0x16c02c87c4801f 0x151c42580071546 0xb22008c0050012 0x14c402781d10682) (w 0x2142009c001003e 0x3400780130022 0x28a006c4130012 0xbcc0c2813b031e)) (q (w 0x15c21381dd0742 0x10c01d820d0092 0x65400f803f006a 0x3400280310002) (w 0xadc000400f8012 0x24ac00b88488027 0x29cc31c877f1226 0x1c00780131546))) (q (q (w 0x2c44017400f801a 0x24ac48987590c9e 0x3c31b877f0efa 0x22200ac00d0322) (w 0x148c016892b1226 0x21e43bf84930922 0x4431c89ff14e6 0x3c00a80131546)) (q (w 0x41488413001a 0x4b4599400d800e 0x415c864f0902 0x465888088801f) (w 0x18dc3bf89131256 0x127c008802c8027 0x3c328864f01ba 0xa44418874b013a)))))) (q (q (q (w 0x1dfc49589130002 0x1402008c00d0c6e 0x7440d581fb0996 0x1dfc489800f033a) (w 0x4004800d0c6e 0x210402f883a801f 0x34007874b0016 0x2e0088005000e)) (q (w 0xa4424f80130059 0x193c32880dd0002 0x18dc3bf800b1226 0x20e457d883a801f) (w 0x23e4002800f1082 0x2c00686370efa 0xc01d8632800b 0x2a8c67d4003803e))) (q (w 0x17ec00383f50006 0x40028009059a 0x41fa80248003 0x10400480050bf6) (w 0x4e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready3 : (runProg 6 (evenMask 217) (yy_bank2,get4 yy_bank2 0) yy_prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  intro h32 h43 h44 h50 h52 h54 h58 h59 h61 h64 h92 h94 h96 h107 h114 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h95 : occ 95
  · have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
    have u1 := Z1
    have u65 := Z2
    have u6 := Z247
    have u70 := Z248
    have u7 := Z281
    have u71 := Z282
    have u31 := (R u95 Z1534 95)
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
    have good : Claims4 f yy_s2438119 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4072,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1148 71),(R u57 Z2074 57),Z2856⟩,⟨⟨(R Z472 u66 66),Z4165,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1383,Z2329,Z3333⟩,⟨(R u71 Z721 71),(R u50 Z1705 50),(R (R Z2461 u44 44) u64 64),Z3635⟩,⟨Z931,(R Z1902 u69 69),Z2700,Z3860⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4104,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u96 Z1200 96),(R (R Z2143 u44 44) u58 58),(R Z2910 u128 128)⟩,⟨Z564,Z1471,Z2348,Z3385⟩,⟨(R u96 Z777 96),(R (R Z1768 u3 3) u43 43),(R u57 (R u50 Z2490 50) 57),Z3690⟩,⟨(R Z977 u52 52),Z1952,Z2781,Z3883⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4122,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1249 121),Z2265,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨Z612,(R u96 (R u95 Z1566 95) 96),Z2372,Z3495⟩,⟨(R u65 Z832 65),Z1827,(R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58),Z3762⟩,⟨Z1032,(R u71 Z2000 71),Z2810,Z4031⟩⟩,⟨⟨⟨Z434,Z4143,Z434,Z434⟩,(R Z1295 u58 58),(R Z2297 u61 61),Z3211⟩,⟨(R u70 Z664 70),(R u1 Z1655 1),Z2411,Z3570⟩,⟨(R (R Z895 u66 66) u114 114),Z1866,(R Z2646 u123 123),Z3818⟩,⟨(R u6 Z1074 6),Z2039,Z2835,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4078,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1155 71),(R u121 Z2098 121),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨(R (R Z496 u3 3) u43 43),Z1390,Z2333,Z3341⟩,⟨(R u95 (R u71 Z729 71) 95),Z1720,Z2470,Z3649⟩,⟨Z942,(R u6 Z1920 6),(R (R Z2725 u54 54) u61 61),Z3866⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4109,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1212 u72 72),Z2161,(R u57 Z2928 57)⟩,⟨(R Z574 u92 92),Z1488,Z2358,Z3415⟩,⟨(R Z787 u72 72),Z1778,(R u57 Z2499 57),Z3712⟩,⟨Z989,(R u7 Z1967 7),Z2788,Z4016⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4127 u43 43) u107 107),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1257 121),Z2269,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨Z622,(R u95 Z1571 95),Z2378,Z3509⟩,⟨(R u50 Z849 50),Z1837,(R (R Z2615 u52 52) u59 59),Z3778⟩,⟨Z1039,Z2005,Z2814,Z4036⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4153,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1319 u92 92) u122 122),Z2303,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨(R u70 Z677 70),(R u65 Z1675 65),Z2422,Z3577⟩,⟨Z902,Z1879,Z2681,Z3827⟩,⟨(R u70 Z1095 70),Z2045,Z2839,Z4057⟩⟩⟩,⟨⟨⟨⟨Z161,Z4084,Z161,Z161⟩,Z1176,(R Z2112 u107 107),Z2889⟩,⟨(R (R Z525 u67 67) u107 107),Z1428,Z2337,Z3372⟩,⟨Z746,(R Z1741 u66 66),Z2479,Z3656⟩,⟨Z951,(R u70 Z1940 70),Z2738,Z3875⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4113 u43 43) u107 107),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1225 57),(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨(R Z579 u92 92),Z1500,Z2362,Z3443⟩,⟨(R u1 Z800 1),(R (R Z1798 u67 67) u107 107),(R u121 Z2525 121),Z3743⟩,⟨(R Z1001 u92 92),(R u7 Z1976 7),(R Z2801 u114 114),Z4021⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z4131 u43 43) u107 107),(R u65 Z412 65),(R u65 Z412 65)⟩,Z1269,(R Z2273 u107 107),(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64)⟩,⟨Z633,(R u95 Z1576 95),Z2385,Z3524⟩,⟨(R u50 Z860 50),Z1846,Z2627,Z3786⟩,⟨Z1048,Z2019,Z2819,Z4040⟩⟩,⟨⟨⟨Z453,Z4157,Z453,Z453⟩,(R (R Z1344 u31 31) u59 59),Z2311,Z3317⟩,⟨(R u7 Z691 7),(R u65 Z1682 65),(R Z2431 u107 107),Z3591⟩,⟨Z913,Z1884,Z2691,Z3833⟩,⟨Z1110,Z2054,Z2844,Z4061⟩⟩⟩,⟨⟨⟨⟨Z187,Z4088,Z187,Z187⟩,Z1193,Z2135,(R Z2906 u128 128)⟩,⟨(R Z552 u44 44),(R (R Z1454 u31 31) u61 61),Z2342,Z3378⟩,⟨(R u96 Z768 96),(R (R Z1745 u66 66) u114 114),(R Z2485 u128 128),Z3666⟩,⟨Z965,(R u70 Z1947 70),(R Z2748 u125 125),Z3879⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4118,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1232 57),Z2261,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z599,(R u96 (R u95 Z1562 95) 96),Z2367,Z3470⟩,⟨(R u65 Z821 65),(R (R Z1823 u44 44) u52 52),(R u121 Z2532 121),Z3758⟩,⟨Z1019,(R u71 Z1993 71),Z2806,Z4026⟩⟩,⟨⟨⟨Z425,Z4138,Z425,Z425⟩,(R Z1291 u58 58),Z2278,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R u6 Z650 6),Z1640,Z2396,Z3564⟩,⟨Z873,Z1850,(R Z2641 u123 123),Z3803⟩,⟨(R u6 Z1060 6),(R Z2033 u8 8),Z2824,Z4046⟩⟩,⟨⟨⟨Z463,Z4161,Z463,Z463⟩,(R (R Z1372 u92 92) u123 123),(R Z2325 u125 125),Z3321⟩,⟨(R u7 Z704 7),(R u50 Z1696 50),Z2437,Z3602⟩,⟨Z925,Z1892,(R Z2695 u114 114),Z3840⟩,⟨(R u7 Z1126 7),(R Z2063 u72 72),Z2849,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4073,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u95 (R u71 Z1150 71) 95),(R u57 Z2081 57),Z2857⟩,⟨⟨(R Z473 u66 66),Z4166,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1384,Z2330,Z3335⟩,⟨(R u71 Z723 71),(R u50 Z1707 50),Z2463,Z3641⟩,⟨Z933,Z1905,Z2713,Z3861⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4105,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1202,Z2154,(R Z2911 u128 128)⟩,⟨Z566,(R (R Z1479 u94 94) u125 125),Z2351,Z3386⟩,⟨Z778,(R (R Z1772 u3 3) u43 43),(R u57 (R u50 Z2493 50) 57),Z3707⟩,⟨Z978,Z1958,Z2782,Z3884⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z4123 u43 43) u107 107),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1251 121),Z2266,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨Z613,(R u96 (R u95 Z1567 95) 96),Z2374,Z3500⟩,⟨(R u65 Z837 65),Z1828,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3763⟩,⟨Z1034,(R u71 Z2002 71),Z2811,Z4032⟩⟩,⟨⟨⟨Z437,Z4144,Z437,Z437⟩,Z1303,(R Z2299 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u70 Z668 70),(R u1 Z1659 1),Z2412,Z3572⟩,⟨(R (R Z896 u66 66) u114 114),Z1869,Z2678,Z3823⟩,⟨(R u70 Z1086 70),Z2040,Z2836,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4079,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u95 (R u71 Z1156 71) 95),(R u121 Z2100 121),(R (R Z2884 u52 52) u64 64)⟩,⟨Z503,Z1391,Z2334,Z3351⟩,⟨(R u71 Z730 71),Z1721,Z2472,Z3651⟩,⟨(R Z945 u67 67),(R u6 Z1923 6),Z2729,Z3868⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4110,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1216,(R Z2164 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R Z576 u92 92),Z1490,Z2359,Z3424⟩,⟨Z792,Z1784,(R u57 Z2503 57),Z3713⟩,⟨Z990,(R u7 Z1968 7),Z2793,Z4017⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4128 u43 43) u107 107),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1258 121),(R Z2270 u107 107),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨Z625,(R u95 Z1572 95),Z2380,Z3512⟩,⟨(R u50 Z854 50),Z1839,(R (R Z2616 u52 52) u59 59),Z3780⟩,⟨Z1041,Z2011,Z2815,Z4037⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4154,(R Z446 u2 2),(R Z446 u2 2)⟩,(R (R Z1320 u94 94) u122 122),Z2304,(R (R (R Z3237 u31 31) u59 59) u61 61)⟩,⟨(R Z682 u94 94),(R u65 Z1676 65),Z2424,Z3582⟩,⟨Z905,Z1880,Z2682,Z3828⟩,⟨(R u70 Z1099 70),Z2048,Z2840,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4085,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R (R Z1184 u8 8) u32 32),Z2117,Z2891⟩,⟨(R (R Z526 u67 67) u107 107),(R (R Z1450 u31 31) u61 61),Z2339,Z3373⟩,⟨Z752,(R (R Z1742 u66 66) u114 114),(R Z2482 u128 128),Z3658⟩,⟨Z952,(R u70 Z1941 70),Z2739,Z3876⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4114,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1226 57),(R Z2168 u122 122),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z580,(R Z1502 u32 32),Z2363,Z3446⟩,⟨(R u1 Z804 1),Z1799,(R u121 Z2528 121),Z3746⟩,⟨(R Z1002 u92 92),(R u7 Z1978 7),(R Z2802 u114 114),(R (R Z4022 u43 43) u107 107)⟩⟩,⟨⟨⟨Z417,Z4132,Z417,Z417⟩,Z1274,(R Z2274 u107 107),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u6 Z638 6),(R u95 Z1586 95),Z2386,Z3545⟩,⟨(R u50 Z863 50),Z1847,Z2630,Z3787⟩,⟨(R Z1051 u69 69),Z2022,Z2820,Z4042⟩⟩,⟨⟨⟨Z454,Z4158,Z454,Z454⟩,(R (R Z1345 u31 31) u59 59),Z2315,Z3318⟩,⟨(R u7 Z695 7),Z1687,(R Z2433 u107 107),Z3593⟩,⟨(R Z919 u3 3),Z1886,Z2692,Z3835⟩,⟨(R u7 Z1113 7),(R Z2059 u72 72),Z2845,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4089,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u96 Z1194 96),(R (R Z2138 u44 44) u58 58),(R Z2907 u128 128)⟩,⟨(R Z553 u44 44),(R u95 Z1465 95),Z2343,Z3380⟩,⟨(R u96 Z771 96),Z1746,(R Z2486 u128 128),Z3668⟩,⟨(R Z973 u52 52),(R u70 Z1949 70),(R Z2750 u125 125),Z3880⟩⟩,⟨⟨⟨Z368,Z4119,Z368,Z368⟩,(R u57 Z1234 57),Z2262,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z601 u5 5),(R u96 (R u95 Z1563 95) 96),Z2368,Z3472⟩,⟨(R u65 Z824 65),(R (R Z1824 u44 44) u52 52),(R Z2537 u114 114),Z3759⟩,⟨Z1022,(R u71 Z1994 71),Z2807,Z4027⟩⟩,⟨⟨⟨Z428,Z4139,Z428,Z428⟩,(R Z1292 u58 58),Z2281,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R u6 Z651 6),(R u1 Z1644 1),Z2398,Z3566⟩,⟨Z876,Z1851,(R Z2642 u123 123),Z3805⟩,⟨(R u6 Z1065 6),(R Z2034 u8 8),Z2829,Z4047⟩⟩,⟨⟨⟨Z466,Z4162,Z466,Z466⟩,Z1377,(R Z2326 u125 125),Z3327⟩,⟨(R Z709 u31 31),Z1698,(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨Z926,Z1895,(R Z2696 u114 114),Z3854⟩,⟨(R u7 Z1129 7),Z2064,Z2853,(R (R Z4067 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4075,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1152 71),(R u57 Z2083 57),Z2859⟩,⟨⟨Z474,Z4167,Z474,Z474⟩,Z1385,Z2331,Z3337⟩,⟨(R u95 (R u71 Z726 71) 95),(R u50 Z1710 50),Z2466,Z3644⟩,⟨Z937,(R u6 Z1912 6),(R (R Z2721 u54 54) u61 61),Z3862⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4107,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u96 Z1204 96),Z2156,(R u57 Z2926 57)⟩,⟨Z568,Z1486,Z2356,Z3388⟩,⟨(R u96 Z781 96),Z1773,(R u57 (R u50 Z2496 50) 57),Z3708⟩,⟨Z980,(R u7 Z1962 7),Z2783,Z3885⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4124 u43 43) u107 107),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1252 121),Z2267,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨Z616,(R u96 (R u95 Z1569 95) 96),Z2376,Z3501⟩,⟨Z840,Z1832,(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3775⟩,⟨Z1035,(R u71 Z2003 71),Z2812,Z4033⟩⟩,⟨⟨⟨Z440,Z4145,Z440,Z440⟩,(R (R (R Z1317 u92 92) u94 94) u122 122),(R Z2300 u61 61),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64)⟩,⟨(R u70 Z670 70),(R u65 Z1670 65),Z2416,Z3574⟩,⟨(R (R Z897 u66 66) u114 114),(R Z1874 u5 5),Z2679,Z3824⟩,⟨(R u70 Z1089 70),Z2042,Z2837,(R (R Z4053 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4080 u43 43) u107 107),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1163,(R u121 Z2107 121),(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨Z506,Z1395,Z2335,Z3352⟩,⟨(R u95 (R u71 Z732 71) 95),Z1724,Z2474,Z3653⟩,⟨(R Z947 u67 67),(R u70 Z1935 70),Z2733,Z3873⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4111,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1220 57),Z2165,(R u121 Z2942 121)⟩,⟨(R Z577 u92 92),Z1491,Z2360,Z3425⟩,⟨(R u1 Z795 1),(R (R Z1794 u67 67) u107 107),(R u57 Z2505 57),Z3733⟩,⟨(R Z998 u92 92),(R u7 Z1971 7),Z2794,Z4018⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z4129 u43 43) u107 107),(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1260 121),(R Z2271 u107 107),Z3158⟩,⟨(R Z627 u69 69),(R u95 Z1573 95),Z2381,Z3517⟩,⟨Z856,Z1841,(R (R Z2618 u52 52) u59 59),Z3782⟩,⟨Z1043,Z2016,Z2817,(R (R Z4038 u43 43) u107 107)⟩⟩,⟨⟨⟨Z448,Z4155,Z448,Z448⟩,(R (R (R Z1321 u92 92) u94 94) u122 122),Z2306,(R u95 Z3257 95)⟩,⟨Z686,(R u65 Z1679 65),(R Z2429 u107 107),Z3586⟩,⟨Z907,Z1881,Z2683,Z3829⟩,⟨(R u70 Z1102 70),Z2049,Z2841,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4086,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R (R Z1187 u8 8) u32 32),Z2122,Z2897⟩,⟨Z527,(R (R Z1451 u31 31) u61 61),Z2340,Z3375⟩,⟨(R (R Z760 u8 8) u32 32),(R (R Z1743 u66 66) u114 114),Z2483,Z3661⟩,⟨Z953,(R u70 Z1944 70),Z2745,Z3877⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4115,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1229 57),(R Z2169 u122 122),Z3052⟩,⟨Z590,(R Z1505 u32 32),Z2365,Z3463⟩,⟨(R u1 Z806 1),Z1812,(R u121 Z2529 121),Z3754⟩,⟨(R Z1003 u92 92),(R u71 Z1988 71),(R Z2804 u114 114),Z4023⟩⟩,⟨⟨⟨Z421,Z4134,Z421,Z421⟩,Z1277,Z2276,(R (R (R Z3183 u54 54) u58 58) u61 61)⟩,⟨(R u6 Z641 6),(R u96 (R u95 Z1621 95) 96),Z2390,Z3546⟩,⟨(R Z866 u2 2),Z1848,Z2632,Z3789⟩,⟨(R Z1053 u69 69),Z2025,Z2821,Z4043⟩⟩,⟨⟨⟨Z457,Z4159,Z457,Z457⟩,(R Z1346 u59 59),Z2320,Z3319⟩,⟨(R u7 Z697 7),Z1693,(R Z2434 u107 107),Z3598⟩,⟨(R Z921 u3 3),Z1889,Z2693,Z3837⟩,⟨(R u7 Z1116 7),(R Z2060 u72 72),Z2846,Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4102,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1196,(R (R Z2140 u44 44) u58 58),Z2908⟩,⟨Z554,(R u95 Z1466 95),Z2345,Z3382⟩,⟨Z772,Z1749,(R Z2487 u128 128),Z3670⟩,⟨(R Z975 u52 52),(R u70 Z1950 70),(R Z2751 u125 125),Z3881⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4120,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1235 57),Z2263,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R Z602 u5 5),(R u96 (R u95 Z1564 95) 96),Z2369,Z3489⟩,⟨(R u65 Z828 65),(R (R Z1825 u44 44) u52 52),(R u50 Z2551 50),Z3760⟩,⟨(R Z1025 u5 5),(R u71 Z1997 71),Z2808,Z4028⟩⟩,⟨⟨⟨Z431,Z4141,Z431,Z431⟩,(R Z1293 u58 58),Z2283,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨(R u6 Z653 6),(R u1 Z1647 1),(R Z2404 u43 43),Z3568⟩,⟨Z882,Z1852,(R Z2644 u123 123),Z3806⟩,⟨(R u6 Z1069 6),(R Z2035 u8 8),Z2833,Z4048⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4163,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1378,(R Z2327 u125 125),Z3328⟩,⟨(R u71 Z714 71),(R u50 Z1701 50),(R (R Z2458 u44 44) u64 64),Z3632⟩,⟨Z928,(R Z1900 u69 69),(R Z2697 u114 114),Z3858⟩,⟨(R u71 Z1142 71),(R u57 Z2070 57),Z2854,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4076,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u95 (R u71 Z1153 71) 95),(R u121 Z2096 121),(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨Z480,Z1389,Z2332,Z3339⟩,⟨(R u71 Z727 71),(R Z1715 u2 2),Z2468,Z3645⟩,⟨Z939,(R u6 Z1918 6),(R (R Z2722 u54 54) u61 61),Z3863⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4108,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u96 Z1207 96),Z2158,(R u57 Z2927 57)⟩,⟨Z571,Z1487,Z2357,Z3390⟩,⟨(R u96 Z784 96),Z1775,(R u57 (R u50 Z2497 50) 57),Z3710⟩,⟨Z981,(R u7 Z1965 7),Z2787,Z4015⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4126 u43 43) u107 107),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1255 121),Z2268,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨Z619,(R u96 (R u95 Z1570 95) 96),Z2377,Z3505⟩,⟨Z845,Z1833,Z2594,Z3776⟩,⟨Z1037,(R u71 Z2004 71),Z2813,Z4034⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4146,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R (R Z1318 u92 92) u94 94) u122 122),(R Z2302 u61 61),(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64)⟩,⟨(R u70 Z674 70),(R u65 Z1673 65),Z2418,Z3575⟩,⟨Z898,(R Z1875 u5 5),Z2680,Z3826⟩,⟨(R u70 Z1093 70),Z2043,Z2838,Z4055⟩⟩⟩,⟨⟨⟨⟨Z141,Z4082,Z141,Z141⟩,Z1170,(R u121 Z2109 121),Z2886⟩,⟨(R (R Z522 u67 67) u107 107),(R Z1396 u32 32),Z2336,Z3357⟩,⟨Z739,Z1730,Z2476,Z3654⟩,⟨(R Z950 u67 67),(R u70 Z1938 70),Z2736,Z3874⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4112,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1223 57),(R Z2166 u122 122),(R u121 Z2943 121)⟩,⟨(R Z578 u92 92),Z1499,Z2361,Z3437⟩,⟨(R u1 Z798 1),(R (R Z1796 u67 67) u107 107),(R u57 Z2506 57),Z3735⟩,⟨(R Z999 u92 92),(R u7 Z1974 7),(R Z2800 u114 114),Z4020⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z4130 u43 43) u107 107),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1261 121),(R Z2272 u107 107),(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64)⟩,⟨(R Z628 u69 69),(R u95 Z1575 95),Z2382,Z3519⟩,⟨(R u50 Z858 50),Z1842,Z2626,Z3784⟩,⟨Z1045,Z2017,Z2818,Z4039⟩⟩,⟨⟨⟨Z450,Z4156,Z450,Z450⟩,Z1322,Z2309,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u7 Z688 7),(R u65 Z1681 65),(R Z2430 u107 107),Z3589⟩,⟨Z911,Z1883,Z2690,Z3830⟩,⟨(R Z1105 u94 94),Z2051,Z2843,Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4087,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R (R Z1189 u8 8) u32 32),Z2126,Z2898⟩,⟨(R Z551 u44 44),(R (R Z1452 u31 31) u61 61),Z2341,Z3376⟩,⟨(R (R Z763 u8 8) u32 32),(R (R Z1744 u66 66) u114 114),(R Z2484 u128 128),Z3663⟩,⟨Z962,(R u70 Z1946 70),(R Z2747 u125 125),Z3878⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4117,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1231 57),Z2260,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z596,(R u96 (R u95 Z1561 95) 96),Z2366,Z3469⟩,⟨(R u1 Z811 1),(R (R Z1820 u44 44) u52 52),(R u121 Z2531 121),Z3756⟩,⟨Z1013,(R u71 Z1991 71),(R Z2805 u114 114),Z4024⟩⟩,⟨⟨⟨Z424,Z4137,Z424,Z424⟩,Z1280,Z2277,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u6 Z647 6),(R (R u96 (R (R Z1639 u92 92) u94 94) 96) u128 128),Z2392,Z3550⟩,⟨Z872,Z1849,Z2639,Z3801⟩,⟨Z1057,Z2028,Z2823,Z4044⟩⟩,⟨⟨⟨Z459,Z4160,Z459,Z459⟩,(R u95 Z1365 95),(R Z2323 u125 125),Z3320⟩,⟨(R u7 Z701 7),Z1695,Z2435,Z3599⟩,⟨(R Z924 u3 3),Z1890,(R Z2694 u114 114),Z3839⟩,⟨(R u7 Z1120 7),(R Z2061 u72 72),Z2847,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4103 u43 43) u107 107),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u96 Z1198 96),(R (R Z2141 u44 44) u58 58),(R Z2909 u128 128)⟩,⟨Z557,(R u95 Z1468 95),Z2346,Z3384⟩,⟨(R u96 Z775 96),Z1752,Z2488,Z3689⟩,⟨(R Z976 u52 52),(R u70 Z1951 70),(R Z2752 u125 125),Z3882⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4121,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1246 121),Z2264,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨Z610,(R u96 (R u95 Z1565 95) 96),Z2371,Z3491⟩,⟨(R u65 Z830 65),Z1826,(R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58),Z3761⟩,⟨(R Z1027 u5 5),(R u71 Z1999 71),Z2809,Z4030⟩⟩,⟨⟨⟨Z433,Z4142,Z433,Z433⟩,(R Z1294 u58 58),Z2287,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u70 Z661 70),(R u1 Z1649 1),Z2410,Z3569⟩,⟨(R (R Z894 u66 66) u114 114),Z1860,(R Z2645 u123 123),Z3808⟩,⟨(R u6 Z1071 6),Z2038,Z2834,Z4049⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4164,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1379,(R Z2328 u125 125),Z3331⟩,⟨(R u95 (R u71 Z720 71) 95),Z1704,(R (R Z2460 u44 44) u64 64),Z3633⟩,⟨Z929,(R Z1901 u69 69),(R Z2699 u114 114),Z3859⟩,⟨(R u95 (R u71 Z1144 71) 95),(R u57 Z2072 57),Z2855,Z4071⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    have checked1 : Good4 f yy_bank1 := spliceBase (depth:=6) (n:=217) (p:=yy_prog1) (a:=yy_delta1) baseGood checked0 yy_ready1
    have checked2 : Good4 f yy_bank2 := spliceBase (depth:=6) (n:=217) (p:=yy_prog2) (a:=yy_delta2) baseGood checked1 yy_ready2
    exact refute (finish_target 6 217 checked2 yy_prog3 yy_ready3)
  · have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
    have u1 := Z1
    have u65 := Z2
    have u6 := Z247
    have u70 := Z248
    have u7 := Z281
    have u71 := Z282
    have u88 := (R (R u96 (R (R (R Z1635 u92 92) u94 94) u95 95) 96) u128 128)
    have u80 := (R (R u96 (R (R (R Z1636 u92 92) u94 94) u95 95) 96) u128 128)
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
    have u16 := (R u80 Z739 80)
    have u24 := (R u88 Z1163 88)
    have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z1371 u92 92) u95 95) u123 123),Z2367,Z3569⟩,⟨(R (R Z525 u67 67) u107 107),(R u50 Z1707 50),(R (R Z2616 u52 52) u59 59),Z3828⟩,⟨(R u65 Z832 65),(R u6 Z1923 6),Z2811,Z4057⟩,⟨(R u6 Z1074 6),Z2161,Z3158,Z4153⟩⟩,⟨⟨(R u70 Z278 70),Z1429,Z2398,Z3644⟩,⟨Z609,(R (R Z1772 u3 3) u43 43),Z2681,Z3868⟩,⟨(R (R Z894 u66 66) u114 114),(R u7 Z1974 7),Z2835,Z4076⟩,⟨(R u71 Z1155 71),(R Z2270 u107 107),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),(R u71 Z1155 71)⟩⟩,⟨⟨(R u65 Z399 65),Z1490,(R (R Z2456 u44 44) u64 64),Z3713⟩,⟨(R u70 Z664 70),Z1828,(R (R Z2722 u54 54) u61 61),Z4017⟩,⟨Z939,(R Z2033 u8 8),Z2856,Z4108⟩,⟨(R u57 Z1232 57),Z2317,Z3352,(R u57 Z1232 57)⟩⟩,⟨⟨(R Z446 u2 2),(R u1 Z1655 1),(R u57 Z2499 57),Z3783⟩,⟨(R u96 (R u80 Z768 80) 96),Z1879,Z2782,Z4037⟩,⟨Z1013,(R u57 Z2081 57),(R u121 Z2942 121),(R (R Z4126 u43 43) u107 107)⟩,⟨(R Z1291 u58 58),Z2341,Z3437,(R Z1291 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1378,Z2374,Z3575⟩,⟨(R (R Z552 u16 16) u44 44),Z1721,Z2626,Z3835⟩,⟨Z845,(R u70 Z1944 70),Z2815,Z4061⟩,⟨(R u88 (R u70 Z1095 70) 88),(R Z2168 u122 122),(R (R (R Z3183 u54 54) u58 58) u61 61),Z4157⟩⟩,⟨⟨(R u7 Z296 7),(R Z1450 u61 61),Z2412,Z3656⟩,⟨Z618,Z1784,Z2691,Z3876⟩,⟨Z902,(R u71 Z1993 71),Z2839,Z4082⟩,⟨(R u96 (R u88 Z1198 88) 96),Z2276,Z3318,(R u96 (R u88 Z1198 88) 96)⟩⟩,⟨⟨(R u65 Z411 65),(R Z1502 u32 32),Z2463,Z3754⟩,⟨(R u70 Z677 70),Z1841,Z2729,(R (R Z4022 u43 43) u107 107)⟩,⟨(R Z950 u67 67),Z2039,(R (R (R (R Z2881 u24 24) u52 52) u54 54) u64 64),Z4112⟩,⟨(R u121 Z1249 121),(R Z2326 u125 125),Z3376,(R u121 Z1249 121)⟩⟩,⟨⟨Z457,(R u65 Z1679 65),(R u121 Z2528 121),Z3789⟩,⟨(R u96 (R u80 Z781 80) 96),Z1884,Z2793,Z4042⟩,⟨Z1032,(R u121 Z2100 121),Z3052,(R (R Z4130 u43 43) u107 107)⟩,⟨(R Z1295 u58 58),Z2348,Z3491,(R Z1295 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1385,Z2379,Z3589⟩,⟨(R u80 Z566 80),(R (R Z1742 u66 66) u114 114),(R Z2641 u123 123),Z3854⟩,⟨Z856,(R u70 Z1950 70),Z2820,Z4066⟩,⟨(R u7 Z1127 7),Z2262,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4161⟩⟩,⟨⟨(R u71 Z313 71),(R (R (R Z1476 u94 94) u95 95) u125 125),Z2424,Z3670⟩,⟨(R Z627 u69 69),(R (R Z1798 u67 67) u107 107),(R Z2695 u114 114),Z3880⟩,⟨(R Z921 u3 3),(R u71 Z2000 71),Z2845,Z4087⟩,⟨(R u88 (R Z1212 u72 72) 88),(R Z2299 u61 61),Z3327,(R u88 (R Z1212 u72 72) 88)⟩⟩,⟨⟨Z424,Z1549,(R u80 Z2474 80),Z3760⟩,⟨(R u7 Z706 7),Z1850,Z2742,Z4027⟩,⟨(R Z975 u52 52),Z2049,(R u88 Z2892 88),Z4117⟩,⟨(R u121 Z1257 121),Z2330,Z3384,(R u121 Z1257 121)⟩⟩,⟨⟨(R Z468 u66 66),Z1687,(R Z2537 u114 114),Z3805⟩,⟨(R u1 Z795 1),Z1892,(R Z2802 u114 114),Z4046⟩,⟨Z1039,Z2122,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4138⟩,⟨(R (R Z1319 u92 92) u122 122),Z2358,Z3509,(R (R Z1319 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1395,Z2386,Z3611⟩,⟨Z596,Z1746,(R Z2646 u123 123),Z3861⟩,⟨(R Z866 u2 2),(R u7 Z1965 7),Z2829,Z4072⟩,⟨(R u88 (R u71 Z1142 71) 88),Z2266,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4165⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1480 u95 95) u125 125),(R Z2433 u107 107),Z3707⟩,⟨(R u6 Z650 6),(R (R Z1823 u44 44) u52 52),Z2700,Z3884⟩,⟨Z931,Z2005,Z2850,(R (R Z4103 u43 43) u107 107)⟩,⟨(R u57 Z1225 57),Z2306,Z3335,(R u57 Z1225 57)⟩⟩,⟨⟨Z434,(R Z1555 u32 32),(R u57 (R u50 Z2490 50) 57),Z3775⟩,⟨(R u80 (R u71 Z721 71) 80),Z1866,(R Z2750 u125 125),Z4032⟩,⟨Z981,Z2064,(R u57 Z2926 57),Z4121⟩,⟨Z1269,Z2336,Z3390,Z1269⟩⟩,⟨⟨Z503,Z1698,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3823⟩,⟨(R u65 Z821 65),Z1905,Z2807,Z4051⟩,⟨Z1048,(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4143⟩,⟨(R Z1344 u59 59),Z2362,Z3519,(R Z1344 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1372 u92 92) u123 123),Z2368,Z3570⟩,⟨(R (R Z526 u67 67) u107 107),(R u50 Z1710 50),(R (R Z2618 u52 52) u59 59),Z3829⟩,⟨(R u65 Z834 65),(R u70 Z1938 70),Z2812,Z4058⟩,⟨(R u88 (R u70 Z1086 70) 88),(R Z2164 u122 122),(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64),Z4154⟩⟩,⟨⟨(R u70 Z279 70),Z1430,(R Z2404 u43 43),Z3645⟩,⟨Z610,Z1773,Z2682,Z3873⟩,⟨(R (R Z896 u66 66) u114 114),(R u7 Z1976 7),Z2836,Z4078⟩,⟨(R u88 Z1190 88),(R Z2271 u107 107),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),(R u88 Z1190 88)⟩⟩,⟨⟨(R u65 Z402 65),Z1491,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3733⟩,⟨(R u70 Z668 70),Z1833,(R (R Z2724 u54 54) u61 61),Z4018⟩,⟨Z942,(R Z2034 u8 8),Z2857,Z4109⟩,⟨(R u57 Z1234 57),Z2320,Z3372,(R u57 Z1234 57)⟩⟩,⟨⟨Z450,(R u65 Z1670 65),(R u57 Z2502 57),Z3784⟩,⟨(R u96 (R u80 Z771 80) 96),Z1880,Z2783,(R (R Z4038 u43 43) u107 107)⟩,⟨Z1019,(R u57 Z2083 57),(R u121 Z2943 121),(R (R Z4127 u43 43) u107 107)⟩,⟨(R Z1292 u58 58),Z2343,Z3443,(R Z1292 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1379,Z2376,Z3577⟩,⟨(R (R Z553 u16 16) u44 44),Z1724,Z2627,Z3837⟩,⟨Z847,(R u70 Z1946 70),Z2817,Z4062⟩,⟨(R u88 (R u70 Z1099 70) 88),(R Z2169 u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4158⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1451 u61 61),Z2416,Z3658⟩,⟨Z619,(R (R Z1794 u67 67) u107 107),Z2692,Z3877⟩,⟨Z905,(R u71 Z1994 71),Z2841,Z4084⟩,⟨(R u96 (R u88 Z1200 88) 96),Z2281,Z3319,(R u96 (R u88 Z1200 88) 96)⟩⟩,⟨⟨(R u65 Z412 65),Z1545,Z2466,Z3756⟩,⟨(R u7 Z700 7),Z1847,Z2730,Z4023⟩,⟨Z951,Z2043,(R (R (R Z2884 u24 24) u52 52) u64 64),(R (R Z4113 u43 43) u107 107)⟩,⟨(R u121 Z1251 121),(R Z2327 u125 125),Z3378,(R u121 Z1251 121)⟩⟩,⟨⟨Z459,(R u65 Z1681 65),(R u121 Z2529 121),Z3792⟩,⟨(R u96 (R u80 Z784 80) 96),Z1886,Z2794,Z4043⟩,⟨Z1034,(R u121 Z2107 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z4131 u43 43) u107 107)⟩,⟨Z1303,Z2351,Z3500,Z1303⟩⟩⟩,⟨⟨⟨Z187,Z1389,Z2381,Z3591⟩,⟨(R Z577 u92 92),(R (R Z1743 u66 66) u114 114),(R Z2642 u123 123),Z3858⟩,⟨(R u50 Z858 50),(R u70 Z1951 70),Z2821,(R (R Z4067 u43 43) u107 107)⟩,⟨(R u7 Z1129 7),Z2263,Z3211,Z4162⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R Z1477 u94 94) u95 95) u125 125),(R Z2429 u107 107),Z3689⟩,⟨(R Z628 u69 69),Z1799,(R Z2696 u114 114),Z3881⟩,⟨(R Z924 u3 3),(R u71 Z2002 71),Z2846,Z4088⟩,⟨Z1216,(R Z2302 u61 61),Z3328,Z1216⟩⟩,⟨⟨Z425,Z1550,(R u80 Z2476 80),Z3761⟩,⟨(R Z709 u16 16),Z1851,Z2745,Z4028⟩,⟨(R (R Z976 u24 24) u52 52),Z2051,(R u88 Z2898 88),Z4118⟩,⟨(R u121 Z1258 121),Z2332,Z3385,(R u121 Z1258 121)⟩⟩,⟨⟨(R Z469 u66 66),Z1693,(R u50 Z2551 50),Z3806⟩,⟨(R u1 Z798 1),Z1895,(R Z2804 u114 114),Z4047⟩,⟨Z1041,Z2126,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4139⟩,⟨(R (R Z1320 u94 94) u122 122),Z2359,Z3510,(R (R Z1320 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z1396 u32 32),Z2390,Z3613⟩,⟨Z599,Z1749,Z2678,Z3862⟩,⟨Z873,(R u7 Z1967 7),Z2832,Z4073⟩,⟨(R u88 (R u71 Z1146 71) 88),Z2267,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4166⟩⟩,⟨⟨(R u1 Z377 1),Z1486,(R Z2434 u107 107),Z3708⟩,⟨(R u6 Z651 6),(R (R Z1824 u44 44) u52 52),Z2712,Z3885⟩,⟨Z933,Z2011,Z2853,Z4104⟩,⟨(R u57 Z1226 57),Z2309,Z3337,(R u57 Z1226 57)⟩⟩,⟨⟨Z437,(R u1 Z1644 1),(R u57 (R u50 Z2493 50) 57),Z3776⟩,⟨(R u71 Z723 71),Z1869,(R Z2751 u125 125),Z4033⟩,⟨(R u88 Z984 88),(R u57 Z2070 57),(R u57 Z2927 57),Z4122⟩,⟨Z1274,Z2337,Z3413,Z1274⟩⟩,⟨⟨Z506,(R u50 Z1701 50),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3824⟩,⟨(R u65 Z824 65),(R u6 Z1912 6),Z2808,Z4052⟩,⟨(R Z1051 u69 69),(R Z2142 u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4144⟩,⟨(R Z1345 u59 59),Z2363,Z3564,(R Z1345 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R Z1373 u92 92) u95 95) u123 123),Z2371,Z3572⟩,⟨Z527,(R Z1715 u2 2),Z2621,Z3830⟩,⟨(R u65 Z837 65),(R u70 Z1940 70),Z2813,Z4059⟩,⟨(R u70 Z1089 70),(R Z2166 u122 122),(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64),Z4155⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1439,Z2410,Z3651⟩,⟨Z612,Z1775,Z2683,Z3874⟩,⟨(R (R Z897 u66 66) u114 114),(R u7 Z1978 7),Z2837,Z4079⟩,⟨(R u96 (R u88 Z1191 88) 96),(R Z2273 u107 107),(R (R (R Z3263 u95 95) u123 123) u125 125),(R u96 (R u88 Z1191 88) 96)⟩⟩,⟨⟨(R u65 Z405 65),Z1499,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3735⟩,⟨(R u80 (R u70 Z670 70) 80),Z1837,(R (R Z2725 u54 54) u61 61),Z4020⟩,⟨(R Z945 u67 67),(R Z2035 u8 8),Z2859,Z4110⟩,⟨(R u57 Z1235 57),(R Z2323 u125 125),Z3373,(R u57 Z1235 57)⟩⟩,⟨⟨Z453,(R u65 Z1673 65),(R u57 Z2505 57),Z3786⟩,⟨(R u96 (R u80 Z775 80) 96),Z1881,Z2787,Z4039⟩,⟨Z1022,(R u121 Z2096 121),(R u121 Z2944 121),(R (R Z4128 u43 43) u107 107)⟩,⟨(R Z1293 u58 58),Z2345,Z3446,(R Z1293 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1383,Z2377,Z3581⟩,⟨(R u80 Z554 80),Z1730,Z2630,Z3839⟩,⟨(R u50 Z849 50),(R u70 Z1947 70),Z2818,Z4063⟩,⟨(R u70 Z1102 70),Z2260,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4159⟩⟩,⟨⟨(R u71 Z311 71),(R Z1453 u61 61),Z2418,Z3661⟩,⟨Z622,(R (R Z1796 u67 67) u107 107),Z2693,Z3878⟩,⟨Z907,(R u71 Z1997 71),Z2843,Z4085⟩,⟨(R u96 (R u88 Z1204 88) 96),Z2287,Z3320,(R u96 (R u88 Z1204 88) 96)⟩⟩,⟨⟨Z417,Z1546,(R u80 Z2468 80),Z3758⟩,⟨(R u7 Z701 7),Z1848,Z2736,Z4024⟩,⟨(R (R Z973 u24 24) u52 52),Z2045,(R (R (R (R Z2885 u24 24) u52 52) u54 54) u64 64),Z4114⟩,⟨(R u121 Z1252 121),(R Z2328 u125 125),Z3380,(R u121 Z1252 121)⟩⟩,⟨⟨Z463,(R u65 Z1682 65),(R u121 Z2531 121),Z3801⟩,⟨(R u80 (R Z787 u72 72) 80),Z1889,(R Z2800 u114 114),Z4044⟩,⟨Z1035,(R u121 Z2109 121),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4132⟩,⟨(R (R (R Z1317 u92 92) u94 94) u122 122),Z2356,Z3501,(R (R (R Z1317 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1390,Z2382,Z3602⟩,⟨Z580,(R (R Z1744 u66 66) u114 114),(R Z2644 u123 123),Z3859⟩,⟨(R u50 Z860 50),Z1952,Z2823,Z4069⟩,⟨(R u7 Z1130 7),Z2264,Z3231,Z4163⟩⟩,⟨⟨Z368,(R (R (R Z1478 u94 94) u95 95) u125 125),(R Z2430 u107 107),Z3690⟩,⟨Z633,Z1800,(R Z2697 u114 114),Z3882⟩,⟨Z928,(R u71 Z2003 71),Z2847,Z4089⟩,⟨(R u57 Z1220 57),Z2303,Z3331,(R u57 Z1220 57)⟩⟩,⟨⟨Z427,Z1552,(R Z2482 u128 128),Z3762⟩,⟨(R u80 (R u71 Z714 71) 80),Z1852,(R Z2747 u125 125),Z4030⟩,⟨(R (R Z977 u24 24) u52 52),Z2054,(R u88 Z2901 88),Z4119⟩,⟨(R u121 Z1260 121),Z2333,Z3386,(R u121 Z1260 121)⟩⟩,⟨⟨Z474,Z1695,(R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58),Z3808⟩,⟨(R u1 Z800 1),(R Z1900 u69 69),(R Z2805 u114 114),Z4048⟩,⟨Z1043,(R (R Z2138 u44 44) u58 58),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4141⟩,⟨(R (R (R Z1321 u92 92) u94 94) u122 122),Z2360,Z3512,(R (R (R Z1321 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1400 u32 32),Z2392,Z3633⟩,⟨(R Z601 u5 5),Z1752,Z2679,Z3863⟩,⟨Z876,(R u7 Z1968 7),Z2833,Z4074⟩,⟨(R u71 Z1148 71),Z2268,(R (R Z3237 u59 59) u61 61),Z4167⟩⟩,⟨⟨(R u1 Z379 1),Z1487,Z2435,Z3710⟩,⟨(R u6 Z653 6),(R (R Z1825 u44 44) u52 52),Z2713,Z4015⟩,⟨Z935,Z2016,Z2854,Z4105⟩,⟨(R u57 Z1229 57),Z2311,Z3339,(R u57 Z1229 57)⟩⟩,⟨⟨Z440,(R u1 Z1647 1),(R u57 (R u50 Z2496 50) 57),Z3778⟩,⟨(R u71 Z727 71),(R Z1874 u5 5),(R Z2752 u125 125),Z4034⟩,⟨(R Z1001 u92 92),(R u57 Z2072 57),(R u57 Z2928 57),(R (R Z4123 u43 43) u107 107)⟩,⟨Z1277,Z2339,Z3415,Z1277⟩⟩,⟨⟨Z512,Z1704,Z2594,Z3826⟩,⟨(R u65 Z828 65),(R u6 Z1914 6),Z2809,(R (R Z4053 u43 43) u107 107)⟩,⟨(R Z1053 u69 69),Z2154,(R (R (R Z3103 u92 92) u123 123) u128 128),Z4145⟩,⟨(R Z1346 u59 59),Z2365,Z3566,(R Z1346 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1377,Z2372,Z3574⟩,⟨(R Z551 u44 44),Z1720,Z2624,Z3833⟩,⟨Z840,(R u70 Z1941 70),Z2814,Z4060⟩,⟨(R u70 Z1093 70),(R Z2167 u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4156⟩⟩,⟨⟨(R u7 Z295 7),Z1440,Z2411,Z3654⟩,⟨Z616,Z1778,Z2690,Z3875⟩,⟨Z898,(R u71 Z1991 71),Z2838,(R (R Z4080 u43 43) u107 107)⟩,⟨(R u96 (R u88 Z1194 88) 96),(R Z2274 u107 107),Z3317,(R u96 (R u88 Z1194 88) 96)⟩⟩,⟨⟨(R u65 Z409 65),Z1500,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3746⟩,⟨(R u80 (R u70 Z674 70) 80),Z1839,(R Z2726 u61 61),Z4021⟩,⟨(R Z947 u67 67),Z2038,(R (R (R Z2880 u52 52) u54 54) u64 64),Z4111⟩,⟨(R u121 Z1246 121),(R Z2325 u125 125),Z3375,(R u121 Z1246 121)⟩⟩,⟨⟨Z454,(R u65 Z1676 65),(R u121 Z2525 121),Z3787⟩,⟨(R u96 (R u80 Z777 80) 96),Z1883,Z2788,Z4040⟩,⟨(R Z1027 u5 5),(R u121 Z2098 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R Z4129 u43 43) u107 107)⟩,⟨(R Z1294 u58 58),Z2346,Z3463,(R Z1294 u58 58)⟩⟩⟩,⟨⟨⟨Z161,Z1384,Z2378,Z3586⟩,⟨(R u80 Z560 80),(R Z1741 u66 66),Z2639,Z3840⟩,⟨(R u50 Z854 50),(R u70 Z1949 70),Z2819,Z4065⟩,⟨(R u7 Z1126 7),Z2261,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4160⟩⟩,⟨⟨(R u71 Z312 71),Z1471,Z2422,Z3663⟩,⟨Z625,(R (R Z1797 u67 67) u107 107),(R Z2694 u114 114),Z3879⟩,⟨Z913,(R u71 Z1999 71),Z2844,Z4086⟩,⟨(R u96 (R u88 Z1207 88) 96),(R Z2297 u61 61),Z3321,(R u96 (R u88 Z1207 88) 96)⟩⟩,⟨⟨Z421,Z1547,(R u80 Z2470 80),Z3759⟩,⟨(R u7 Z704 7),Z1849,Z2739,Z4026⟩,⟨(R (R Z974 u24 24) u52 52),Z2048,Z2886,Z4115⟩,⟨(R u121 Z1255 121),Z2329,Z3382,(R u121 Z1255 121)⟩⟩,⟨⟨Z466,(R u65 Z1684 65),(R u121 Z2532 121),Z3803⟩,⟨Z792,Z1890,(R Z2801 u114 114),Z4045⟩,⟨Z1037,Z2117,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4137⟩,⟨(R (R (R Z1318 u92 92) u94 94) u122 122),Z2357,Z3505,(R (R (R Z1318 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1391,Z2385,Z3610⟩,⟨Z590,(R (R Z1745 u66 66) u114 114),(R Z2645 u123 123),Z3860⟩,⟨(R u50 Z863 50),Z1958,Z2824,Z4071⟩,⟨(R u88 (R u71 Z1139 71) 88),Z2265,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4164⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1479 u94 94) u125 125),(R Z2431 u107 107),Z3696⟩,⟨(R u6 Z642 6),Z1812,(R Z2699 u114 114),Z3883⟩,⟨Z929,(R u71 Z2004 71),Z2849,Z4102⟩,⟨(R u57 Z1223 57),Z2304,Z3333,(R u57 Z1223 57)⟩⟩,⟨⟨Z431,Z1553,Z2488,Z3763⟩,⟨(R u80 (R u71 Z717 71) 80),Z1860,(R Z2748 u125 125),Z4031⟩,⟨(R u88 Z978 88),(R Z2061 u72 72),(R Z2906 u128 128),Z4120⟩,⟨(R u121 Z1261 121),Z2335,Z3388,(R u121 Z1261 121)⟩⟩,⟨⟨Z480,(R u50 Z1696 50),(R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58),Z3818⟩,⟨(R u1 Z811 1),(R Z1901 u69 69),Z2806,Z4049⟩,⟨Z1045,(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4142⟩,⟨Z1322,Z2361,Z3515,Z1322⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1428,Z2396,Z3635⟩,⟨(R Z602 u5 5),(R (R Z1768 u3 3) u43 43),Z2680,Z3866⟩,⟨Z882,(R u7 Z1973 7),Z2834,Z4075⟩,⟨(R u71 Z1152 71),Z2269,(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 Z1152 71)⟩⟩,⟨⟨(R u65 Z396 65),Z1488,Z2437,Z3712⟩,⟨(R u80 (R u70 Z661 70) 80),Z1826,(R (R Z2721 u54 54) u61 61),Z4016⟩,⟨Z937,Z2028,Z2855,Z4107⟩,⟨(R u57 Z1231 57),Z2315,Z3341,(R u57 Z1231 57)⟩⟩,⟨⟨(R Z443 u2 2),(R u1 Z1653 1),(R u57 (R u50 Z2497 50) 57),Z3780⟩,⟨(R u71 Z730 71),(R Z1875 u5 5),Z2781,Z4036⟩,⟨Z1004,(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z4124 u43 43) u107 107)⟩,⟨Z1280,Z2340,Z3417,Z1280⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R u50 Z1705 50),(R (R Z2615 u52 52) u59 59),Z3827⟩,⟨(R u65 Z830 65),(R u6 Z1920 6),Z2810,Z4055⟩,⟨Z1057,Z2158,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4146⟩,⟨(R (R (R Z1370 u92 92) u95 95) u123 123),Z2366,Z3568,(R (R (R Z1370 u92 92) u95 95) u123 123)⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
    exact refute (finish_target 6 217 checked1 prog2 ready2)
