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
private def s2451806 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1785946) (lf 286739) (lf 286739)) (lf 15906218149) (lf 1695943) (lf 140754468831420)) (node (lf 47830836387863) (lf 11437260579666835947558) (lf 136904298930329) (lf 3277083)) (node (lf 6241624093) (lf 68723570860077) (lf 15705063586) (lf 3490133)) (node (lf 2751782947) (lf 5839118407) (lf 7449960495) (lf 3383707))) (node (node (node (lf 1679533) (lf 123159664394326) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 5704933395) (lf 141304358904033)) (node (lf 963870386419859607) (lf 66524279136281) (lf 68725987057755) (lf 3195179)) (node (lf 12819112095) (lf 1135011022429847708) (lf 59930564976683) (lf 3440993)) (node (lf 31339370061863) (lf 1044953874766020804) (lf 1974385) (lf 138548666662936))) (node (node (node (lf 3422773267) (lf 131957099724906) (lf 3422773267) (lf 3422773267)) (lf 131953275011240) (lf 14497259716) (lf 3326211)) (node (lf 7969822190145161576596) (lf 833265998702641304) (lf 15101288663) (lf 3522871)) (node (lf 123156108132504) (lf 140200551866527) (lf 8389501035) (lf 3162479)) (node (lf 58827831861283) (lf 129207314784459) (lf 9445818464106941382832) (lf 102266661453876))) (node (node (lf 99516071190675) (lf 11363464596172608782372) (lf 123709622509781) (lf 3211535)) (node (lf 120409073901723) (lf 11584834534455803985946) (lf 1144037465285902542) (lf 3162439)) (node (lf 2751766563) (lf 1614019) (lf 139104396091597) (lf 3408249)) (node (lf 3288703019) (lf 13758980293) (lf 140754200232120) (lf 128655075131446)))) (node (node (node (node (lf 1597587) (lf 2031736) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 62128917192781) (lf 25636626494)) (node (lf 47832447049751) (lf 11437260579116744491030) (lf 51133398278219) (lf 3359011)) (node (lf 12684894365) (lf 11658617006051033448476) (lf 195720318058532) (lf 3424599)) (node (lf 3691307043) (lf 14430101703) (lf 140203907735787) (lf 3506559))) (node (node (node (lf 148439304618014) (lf 138552827412566) (lf 148439304618014) (lf 148439304618014)) (lf 8781505959783715651750) (lf 6107586627) (lf 141303956250849)) (node (lf 10330428900450345598996) (lf 66524279021593) (lf 51133398294557) (lf 3211569)) (node (lf 1302683) (lf 34638576148511) (lf 1630362445917274154) (lf 3391845)) (node (lf 92919941079177) (lf 1044953874766020744) (lf 1657386792662171696) (lf 102265856147496))) (node (node (node (lf 10403094675) (lf 136355548954736) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 14295793812) (lf 3514795)) (node (lf 1269787) (lf 1116994424494424216) (lf 15101255887) (lf 3522875)) (node (lf 3422855203) (lf 1144019321196298414) (lf 7584194637) (lf 3408241)) (node (lf 96218878664867) (lf 1053955576194228418) (lf 2039929) (lf 123157382692916))) (node (node (lf 117110136283283) (lf 11363464596172608667668) (lf 123709622509721) (lf 3391763)) (node (lf 981886983952629915) (lf 105016045559963) (lf 1144037465017401502) (lf 3195211)) (node (lf 3020234789) (lf 1613893) (lf 1080994218401956012) (lf 3506553)) (node (lf 4094042157) (lf 15906480325) (lf 208915598770268) (lf 139650191573046)))) (node (node (node (node (lf 17717067785) (lf 119860995244116) (lf 17717067785) (lf 17717067785)) (lf 4228243495) (lf 16174948559) (lf 17249067199)) (node (lf 118207768879251) (lf 855785096552431766) (lf 1558296054712647706) (lf 3326245)) (node (lf 2214846491) (lf 139100906021045) (lf 24025546790) (lf 3359067)) (node (lf 100616656707747) (lf 15637995657) (lf 140203907735727) (lf 102264782405656))) (node (node (node (lf 13825851550) (lf 131956025983066) (lf 13825851550) (lf 13825851550)) (lf 1369155862660497452) (lf 51132995625029) (lf 1157564758855909600)) (node (lf 101715094462613) (lf 136901614297269) (lf 68725987057749) (lf 3473717)) (node (lf 1318945) (lf 69823216672815) (lf 130307900137643) (lf 3359079)) (node (lf 6789194545579406164104) (lf 50033081278531) (lf 141303419347177) (lf 119858042454056))) (node (node (node (lf 29138736029715) (lf 139654620758136) (lf 29138736029715) (lf 29138736029715)) (lf 3959840803) (lf 188022327492678) (lf 3227913)) (node (lf 10404224882845128286226) (lf 34638710399003) (lf 17114603679) (lf 3277119)) (node (lf 11208532131) (lf 1597507) (lf 8389501005) (lf 3359091)) (node (lf 129205167038635) (lf 7315497035) (lf 25233924152) (lf 138550545711156))) (node (node (lf 117110136348821) (lf 103366442524820) (lf 15101272277) (lf 3162391)) (node (lf 1946378261) (lf 104466222637210) (lf 1585320401323032608) (lf 3211601)) (node (lf 95119098552483) (lf 1459212463857246274) (lf 62129856929871) (lf 3375485)) (node (lf 7315365933) (lf 7449747535) (lf 1711436585126035516) (lf 123157785346106)))) (node (node (node (node (lf 630813) (lf 136353669906516) (lf 630813) (lf 630813)) (lf 12819243183) (lf 1080987069898670284) (lf 141304359002353)) (node (lf 118209782145171) (lf 31339772813337) (lf 14698504347) (lf 3424553)) (node (lf 4228112411) (lf 139100905971869) (lf 16175145129) (lf 3342685)) (node (lf 100066833784994) (lf 15638143173) (lf 1144046262788374702) (lf 123155503644696))) (node (node (node (lf 3422724115) (lf 131956428636256) (lf 3422724115) (lf 3422724115)) (lf 132503030833321) (lf 1531274456545771588) (lf 3195139)) (node (lf 101715094446217) (lf 101716973658265) (lf 68725718556749) (lf 3408183)) (node (lf 123705863954585) (lf 105015911309487) (lf 1071986469458493610) (lf 3359083)) (node (lf 8560118009301034107016) (lf 12175328513094859710530) (lf 9445818464107210014928) (lf 136350717116456))) (node (node (lf 46732801155093) (lf 31339638579221) (lf 1540278906820018198) (lf 3260685)) (node (lf 102814874558611) (lf 34638576115739) (lf 17114554575) (lf 3490115)) (node (lf 1368227) (lf 5033746499) (lf 132507057873101) (lf 3506547)) (node (lf 837765199746654370) (lf 6241755205) (lf 141303956054201) (lf 116560447045686))) (node (node (lf 954862087519273109) (lf 1499191) (lf 14564368537) (lf 3522841)) (node (lf 4093911069) (lf 1548349) (lf 141302345375905) (lf 3375445)) (node (lf 94569275629730) (lf 14295867589) (lf 69826572574799) (lf 3473789)) (node (lf 11879686309) (lf 14027448523) (lf 140754468831420) (lf 138550948364346))))) (node (node (node (node (node (lf 548899) (lf 1835104) (lf 548899) (lf 548899)) (lf 15906349229) (lf 1958095) (lf 2089087)) (node (lf 47832447000599) (lf 11437260579666835947542) (lf 16711884953) (lf 3178785)) (node (lf 10537361557) (lf 68723570860061) (lf 23891640388) (lf 3539285)) (node (lf 3154452519) (lf 1468220762757849154) (lf 8523735119) (lf 3408255))) (node (node (node (lf 13691617436) (lf 128657222615126) (lf 13691617436) (lf 13691617436)) (lf 12819226791) (lf 6107619411) (lf 141304224751857)) (node (lf 963870386419851410) (lf 31339638497305) (lf 53332555816989) (lf 3244331)) (node (lf 1319071) (lf 1135011022027194524) (lf 1630363545496281162) (lf 3490145)) (node (lf 10920724719606218145828) (lf 972891882010476680) (lf 62129856946257) (lf 139648178307096))) (node (node (node (lf 5570256915) (lf 136355146301546) (lf 5570256915) (lf 5570256915)) (lf 3691421747) (lf 118761551593620) (lf 3416479)) (node (lf 7969822186296669536392) (lf 1116994424628740264) (lf 15101288655) (lf 3178809)) (node (lf 1335331) (lf 140200551833775) (lf 7315742797) (lf 3211631)) (node (lf 10994520702001000833058) (lf 129207314800843) (lf 9445818463007429755056) (lf 1474612))) (node (node (lf 117108257235091) (lf 11363464596172608782356) (lf 14564384981) (lf 3244303)) (node (lf 120409073868947) (lf 11584825526706189451290) (lf 1008926177661403294) (lf 3211591)) (node (lf 3020202019) (lf 13624729795) (lf 139104396091565) (lf 3424633)) (node (lf 3020251173) (lf 15906480331) (lf 136904768684216) (lf 131953610063926)))) (node (node (node (node (lf 1597603) (lf 2064508) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 1513262256791076940) (lf 210015244632126)) (node (lf 10256632915856673923090) (lf 104465954168998) (lf 51133398278171) (lf 3391779)) (node (lf 12684861589) (lf 11658900734477227884572) (lf 7449665575) (lf 3473751)) (node (lf 3691372583) (lf 117661570228418) (lf 132507192090831) (lf 92369177608216))) (node (node (node (lf 1433759) (lf 139652339056726) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 6107586579) (lf 1157564759124410608)) (node (lf 10330428896601853558792) (lf 11511308765289750265880) (lf 68725718605901) (lf 3375413)) (node (lf 12819095703) (lf 69823216705591) (lf 1630363545428901930) (lf 3424613)) (node (lf 128105521160359) (lf 1044953874766004360) (lf 13577312605488510795824) (lf 1376296))) (node (node (node (lf 10403111059) (lf 138554572243056) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 118761551593620) (lf 3547567)) (node (lf 50031738724379) (lf 1531963) (lf 17114603735) (lf 3178813)) (node (lf 2886000675) (lf 1144019321196298398) (lf 7584194605) (lf 3441009)) (node (lf 102816082665643) (lf 1679437) (lf 3080313) (lf 128654940913716))) (node (node (lf 99516339658901) (lf 103916265447573) (lf 16711885015) (lf 3195157)) (node (lf 981886983952621714) (lf 103916399583387) (lf 1843297) (lf 3244363)) (node (lf 3557105701) (lf 46734412128323) (lf 1957999) (lf 3539321)) (node (lf 7315267629) (lf 1062963875027697860) (lf 208915598770236) (lf 1523770)))) (node (node (node (node (lf 11342651529) (lf 123159530176596) (lf 11342651529) (lf 11342651529)) (lf 7449468967) (lf 15101206733) (lf 17114718399)) (node (lf 100615985504407) (lf 104465886920854) (lf 1558296054712582170) (lf 3211559)) (node (lf 2214846487) (lf 139100906021037) (lf 196819963920422) (lf 3391835)) (node (lf 100617059377319) (lf 14564335813) (lf 140203773485263) (lf 1245208))) (node (node (node (lf 1204243) (lf 136354072559706) (lf 1204243) (lf 1204243)) (lf 97318524526761) (lf 51132995624981) (lf 1157563659344281824)) (node (lf 119307280507029) (lf 101717107875993) (lf 53332555767837) (lf 3506485)) (node (lf 53328528793625) (lf 69823216672799) (lf 16040943819) (lf 3408231)) (node (lf 8560118009301034123428) (lf 58829979639883) (lf 132507057856721) (lf 123156577386536))) (node (node (node (lf 46732801122323) (lf 139654889193596) (lf 46732801122323) (lf 46732801122323)) (lf 3959840787) (lf 188022327492630) (lf 3178765)) (node (lf 10404368998033204142098) (lf 33539064487979) (lf 14698602703) (lf 3309887)) (node (lf 11476967587) (lf 4765294659) (lf 8389500973) (lf 3391859)) (node (lf 102816082649251) (lf 5436448837) (lf 25233924152) (lf 139650057355316))) (node (node (lf 810733705035423890) (lf 101167217803412) (lf 136904298930389) (lf 3227927)) (node (lf 4093878299) (lf 855787295844155546) (lf 193520556703776) (lf 3244369)) (node (lf 99517145063587) (lf 13758931139) (lf 8523751535) (lf 3391869)) (node (lf 11611234469) (lf 5302214727) (lf 1711436585126035516) (lf 128655343566906)))) (node (node (node (node (lf 147339658756124) (lf 138552693194836) (lf 147339658756124) (lf 147339658756124)) (lf 16040468655) (lf 5839167571) (lf 141304359002337)) (node (lf 118209782210711) (lf 66524279136309) (lf 14698496154) (lf 3457321)) (node (lf 4228112407) (lf 851282596235411612) (lf 16712016041) (lf 3318163)) (node (lf 100067236438178) (lf 14564237449) (lf 1080995317913600174) (lf 128653061865496))) (node (node (node (lf 5570207763) (lf 136354475212896) (lf 5570207763) (lf 5570207763)) (lf 97318457409704) (lf 1531274456545771540) (lf 3219847)) (node (lf 119309428007061) (lf 136901614280873) (lf 68725718556701) (lf 3424567)) (node (lf 123705863938201) (lf 105015911309471) (lf 1941613) (lf 3391851)) (node (lf 1400875) (lf 12175328519692063703115) (lf 9445818464107210014896) (lf 138549740404776))) (node (node (lf 46732801187861) (lf 33538661834789) (lf 14564384919) (lf 3293453)) (node (lf 120407060603027) (lf 94902964506261946789871642) (lf 17114554527) (lf 3178821)) (node (lf 1400995) (lf 11880072519325024026691) (lf 132507057873069) (lf 3539315)) (node (lf 1053937981860438178) (lf 7315497029) (lf 136904835801273) (lf 117659958689846))) (node (node (lf 1237015) (lf 31339772796951) (lf 136903762026649) (lf 3162395)) (node (lf 6241394717) (lf 33539064504365) (lf 1153045214162190496) (lf 3391829)) (node (lf 98967322140834) (lf 116561924366530) (lf 69826572574767) (lf 3506557)) (node (lf 12685025453) (lf 1712335) (lf 17181941948) (lf 139650460008506))))) (node (node (node (node (node (lf 141841429446674) (lf 1917034) (lf 141841429446674) (lf 141841429446674)) (lf 8707709976289488486564) (lf 1712209) (lf 25636626542)) (node (lf 47830836371475) (lf 11437233557518980268054) (lf 9150593986187843240088) (lf 3211553)) (node (lf 12684861595) (lf 68723570810925) (lf 23891640356) (lf 3359063)) (node (lf 3691323431) (lf 13893165251) (lf 8523735087) (lf 3441023))) (node (node (node (lf 385055) (lf 131955757547606) (lf 385055) (lf 385055)) (lf 16040452263) (lf 5839151171) (lf 141304224751841)) (node (lf 1253401) (lf 66524279119913) (lf 51133398294605) (lf 3309867)) (node (lf 10671579287) (lf 1564735) (lf 1630363545496281130) (lf 3514795)) (node (lf 10920724715757726105608) (lf 1044949476048404616) (lf 62129856946225) (lf 98967321215016))) (node (node (node (lf 82814444134824463330082835) (lf 138554169589866) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959857203) (lf 14497259668) (lf 3449251)) (node (lf 7969822190145161576584) (lf 1116994424628740248) (lf 17114603739) (lf 3359035)) (node (lf 2617548835) (lf 140200551833759) (lf 7315742765) (lf 3285391)) (node (lf 10994736874783114616866) (lf 129207314768067) (lf 679987) (lf 116560312827956))) (node (node (lf 99516339626131) (lf 11363446580124630417428) (lf 136903762043093) (lf 3260687)) (node (lf 837756402579759250) (lf 11584834533905444192282) (lf 1144037465285902494) (lf 3342663)) (node (lf 3557072931) (lf 1630403) (lf 1135039063399416012) (lf 3449251)) (node (lf 7315234859) (lf 14027432133) (lf 1153058409375531192) (lf 136351656640566)))) (node (node (node (node (lf 13020446866) (lf 2080894) (lf 13020446866) (lf 13020446866)) (lf 7449485359) (lf 1513271052884099148) (lf 210015244632126)) (node (lf 10256777031044749778962) (lf 104465954168982) (lf 50033349713947) (lf 3522851)) (node (lf 846764701413228692) (lf 103916399665325) (lf 24025874502) (lf 3490135)) (node (lf 10846928735012546469922) (lf 14027382981) (lf 132507192090799) (lf 98966247473176))) (node (node (node (lf 1695903) (lf 123159932829786) (lf 1695903) (lf 1695903)) (lf 62125695688745) (lf 102157552558725185994768402) (lf 1157564759124410592)) (node (lf 10330428900450345598984) (lf 101717107974313) (lf 68725718605853) (lf 3391797)) (node (lf 1302679) (lf 69823216705583) (lf 15906726091) (lf 3457381)) (node (lf 128105521160357) (lf 1663051) (lf 1657386792661942320) (lf 116559507521576))) (node (node (node (lf 84672462880915) (lf 139654083887216) (lf 84672462880915) (lf 84672462880915)) (lf 3691405347) (lf 1761367) (lf 3383707)) (node (lf 50031738740763) (lf 34638710399027) (lf 15101255839) (lf 3277117)) (node (lf 3422871587) (lf 1144019321196232862) (lf 68727060930637) (lf 3457393)) (node (lf 129204361732267) (lf 5436448843) (lf 25233924152) (lf 131953475846196))) (node (node (lf 117108525703317) (lf 101716973625493) (lf 14564384921) (lf 3227925)) (node (lf 1286173) (lf 105015911211163) (lf 193520556802128) (lf 3342667)) (node (lf 3557138469) (lf 5704818755) (lf 7584211051) (lf 3187075)) (node (lf 4094009381) (lf 1695823) (lf 208915598639164) (lf 116560715481146)))) (node (node (node (node (lf 11275534473) (lf 128657088397396) (lf 11275534473) (lf 11275534473)) (lf 7449600047) (lf 16174948557) (lf 140754603065534)) (node (lf 118209782161559) (lf 1515577) (lf 12765561280206010400794) (lf 3309863)) (node (lf 4228128799) (lf 139100906021021) (lf 16712081641) (lf 3440987)) (node (lf 100617059360931) (lf 15638077637) (lf 140203773485231) (lf 116558433779736))) (node (node (node (lf 1543675923) (lf 138553095848026) (lf 1543675923) (lf 1543675923)) (lf 132503030849709) (lf 46734814781461) (lf 3162371)) (node (lf 119309428007063) (lf 136901614297257) (lf 68725987057741) (lf 3522869)) (node (lf 53328528777241) (lf 11732412989545260630046) (lf 16040943787) (lf 3424615)) (node (lf 8560118005452542083208) (lf 58829979607107) (lf 141303419314385) (lf 128654135607336))) (node (node (lf 29139004497941) (lf 1482805) (lf 1540278906820018198) (lf 3195149)) (node (lf 10404369013426501156891) (lf 33539064487963) (lf 17114554583) (lf 3350935)) (node (lf 1351843) (lf 5033730115) (lf 110016824881924623630434348) (lf 3424627)) (node (lf 129205167055019) (lf 6241787981) (lf 141303956185305) (lf 102266795671606))) (node (node (lf 954848893111279762) (lf 103366241058964) (lf 123709622493337) (lf 3277079)) (node (lf 6241361947) (lf 103366643761306) (lf 17248821465) (lf 3342673)) (node (lf 99517413499043) (lf 14295802051) (lf 7584211023) (lf 3416479)) (node (lf 12684992683) (lf 7449731147) (lf 141304224653501) (lf 131953878499386)))) (node (node (node (node (lf 1417373) (lf 139652204838996) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 6107603027) (lf 141304358969585)) (node (lf 819742003801809042) (lf 31339772715033) (lf 53332555817045) (lf 3522857)) (node (lf 10805829787) (lf 1135011022429913260) (lf 136355549880488) (lf 3375457)) (node (lf 1384489) (lf 15637979273) (lf 1144046262788145326) (lf 131951596797976))) (node (node (node (lf 1812127763) (lf 138553498501216) (lf 1812127763) (lf 1812127763)) (lf 131953275027628) (lf 1531270608053633044) (lf 3227907)) (node (lf 6789122479188201341064) (lf 136901614280857) (lf 105180088500219139439820828) (lf 3473719)) (node (lf 88521290514584) (lf 140200551866551) (lf 7584194667) (lf 3178861)) (node (lf 58827831877675) (lf 120410416455883) (lf 8892402629997261095088) (lf 139649252048936))) (node (node (lf 10182836931263069331474) (lf 33538661834773) (lf 14430036119) (lf 3326221)) (node (lf 120409073885339) (lf 11584834534455804051498) (lf 17114521807) (lf 3227973)) (node (lf 1351717) (lf 13356277955) (lf 139104127639757) (lf 3252619)) (node (lf 1053944578930204834) (lf 7315628109) (lf 140754200363224) (lf 119858981978166))) (node (node (lf 47830433718291) (lf 34638307680279) (lf 16711950553) (lf 3195163)) (node (lf 4093878293) (lf 33539064504349) (lf 1925315) (lf 3424597)) (node (lf 98967590576290) (lf 1630279) (lf 8523735147) (lf 3539325)) (node (lf 15906250925) (lf 13893198023) (lf 140754468831420) (lf 1736788))))) (node (node (node (node (node (lf 1335443) (lf 1966192) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 62128917192783) (lf 210015244632126)) (node (lf 47832446984211) (lf 11437260579666835849238) (lf 1794139) (lf 3277089)) (node (lf 10805813397) (lf 68723570810909) (lf 23891312676) (lf 3408215)) (node (lf 3154436131) (lf 14430036163) (lf 110621361578709332567638062) (lf 3473791))) (node (node (node (lf 647199) (lf 136353804124246) (lf 647199) (lf 647199)) (lf 16040583343) (lf 5839151123) (lf 141304224686305)) (node (lf 18143619768341) (lf 66524279119897) (lf 68725718605909) (lf 3178801)) (node (lf 12819095707) (lf 34638576148527) (lf 13355938164705535279146) (lf 3375461)) (node (lf 97318121824421) (lf 1044953874094915720) (lf 1657386792662171728) (lf 100066832859176))) (node (node (node (lf 10134659219) (lf 139653681234026) (lf 10134659219) (lf 10134659219)) (lf 3557187619) (lf 118761551593620) (lf 3482023)) (node (lf 7969822190145161560200) (lf 1116994424628641944) (lf 15101288607) (lf 3391803)) (node (lf 2885984291) (lf 860289795624386718) (lf 8389533805) (lf 3375473)) (node (lf 10994736881380318609451) (lf 981897982156300482) (lf 24830951474) (lf 117659824472116))) (node (node (lf 117108525670547) (lf 11363464594523139899412) (lf 119311441764505) (lf 3293455)) (node (lf 981871590655615122) (lf 105016045559979) (lf 1144037465285836958) (lf 3162443)) (node (lf 29140078370853) (lf 1663171) (lf 1135039063399415980) (lf 3473785)) (node (lf 3288703013) (lf 15906513101) (lf 2072701) (lf 138550679928886)))) (node (node (node (node (lf 17716936713) (lf 117661971955796) (lf 17716936713) (lf 17716936713)) (lf 4228243499) (lf 15101206735) (lf 17249067247)) (node (lf 100615582834835) (lf 101167352037526) (lf 1558296054712647754) (lf 3227941)) (node (lf 1302559) (lf 103916399665309) (lf 24025874470) (lf 3539287)) (node (lf 96218610196643) (lf 15637995717) (lf 140203907735759) (lf 100065759117336))) (node (node (node (lf 1695919) (lf 128657491050586) (lf 1695919) (lf 1695919)) (lf 1369121227842879528) (lf 1744981) (lf 1157564759124345056)) (node (lf 88520954929301) (lf 101717107974297) (lf 53332555767885) (lf 3424565)) (node (lf 1564831) (lf 69823216705567) (lf 15906726059) (lf 3539301)) (node (lf 128105521160329) (lf 58829979623499) (lf 141303419363561) (lf 117659019165736))) (node (node (node (lf 1220629) (lf 138555109113976) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 47834326425623) (lf 3211529)) (node (lf 50031738707987) (lf 34638710399019) (lf 17114603727) (lf 3309885)) (node (lf 10699336765825203077155) (lf 1144019320927797406) (lf 68727060930605) (lf 3482023)) (node (lf 102815948431523) (lf 5167996997) (lf 25233924152) (lf 136351522422836))) (node (node (lf 117110136316053) (lf 103366442524836) (lf 136903762043033) (lf 3277077)) (node (lf 2214830107) (lf 104466222637226) (lf 193520556802080) (lf 3178833)) (node (lf 10773132750418941878306) (lf 5704884293) (lf 69826572574827) (lf 3219847)) (node (lf 7315234853) (lf 5436465223) (lf 1711436585126035516) (lf 117660227125306)))) (node (node (node (node (lf 368669) (lf 131955623329876) (lf 368669) (lf 368669)) (lf 11879702695) (lf 16175079633) (lf 141304359002361)) (node (lf 100615985488019) (lf 31339772813353) (lf 1558295504352788506) (lf 3408169)) (node (lf 2080595991) (lf 139100905971885) (lf 136905372803241) (lf 3277149)) (node (lf 95668787273890) (lf 14027366537) (lf 1144046262788374734) (lf 117657945423896))) (node (node (node (lf 1812111379) (lf 128657893703776) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 51132995510293) (lf 3187075)) (node (lf 101715631349909) (lf 136901614297241) (lf 68725987057693) (lf 3359031)) (node (lf 1297054836638056472) (lf 11732696719070832476190) (lf 15772246187) (lf 3457383)) (node (lf 8560118009301034123400) (lf 12175256455500821782594) (lf 141303419314353) (lf 131952670539816))) (node (node (lf 46731190542357) (lf 31339638579237) (lf 188022327394326) (lf 3244301)) (node (lf 120407194837147) (lf 34638576115755) (lf 14698602655) (lf 3547567)) (node (lf 11476983971) (lf 5570601027) (lf 139104396091627) (lf 3473779)) (node (lf 129205167022243) (lf 7315529805) (lf 141303956185273) (lf 1490998))) (node (node (lf 954862087519248530) (lf 846777897163456660) (lf 16711885013) (lf 3490073)) (node (lf 2214830101) (lf 104466155389082) (lf 17248821409) (lf 3277139)) (node (lf 99517413531813) (lf 117111747289283) (lf 7584210991) (lf 3441021)) (node (lf 15906218155) (lf 7449731143) (lf 17181941996) (lf 136351925076026)))) (node (node (node (node (lf 1679517) (lf 119861129461846) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 5704933443) (lf 141304358969569)) (node (lf 963857191877664914) (lf 66524279136297) (lf 53332555817037) (lf 3162411)) (node (lf 10805829783) (lf 1135011022429913244) (lf 1925227) (lf 3408225)) (node (lf 26940786663461) (lf 15638077577) (lf 1144045712696787118) (lf 136349643374616))) (node (node (node (lf 3422740499) (lf 139653010145376) (lf 3422740499) (lf 3422740499)) (lf 131953275027624) (lf 1531274456545656852) (lf 3293443)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 105181121531399715726917660) (lf 3506487)) (node (lf 123156108132508) (lf 140200551866543) (lf 68727060930667) (lf 3309933)) (node (lf 58827831894059) (lf 120410282221763) (lf 9445818464107209818288) (lf 100067638165556))) (node (node (lf 10182981046451145187346) (lf 29140480991253) (lf 118761685827734) (lf 3162383)) (node (lf 102815008776339) (lf 11584834534455804051482) (lf 17114521759) (lf 3342661)) (node (lf 29139809902627) (lf 13624713411) (lf 139104127639725) (lf 3375481)) (node (lf 1417261) (lf 14027432139) (lf 140754200363192) (lf 123157516910646))) (node (node (lf 30238650343447) (lf 30239992635415) (lf 15101272217) (lf 3244315)) (node (lf 6241361941) (lf 68723570860085) (lf 1925283) (lf 3473749)) (node (lf 1368103) (lf 5839052867) (lf 7449960527) (lf 3359103)) (node (lf 12684992677) (lf 1695947) (lf 16980476092) (lf 1753174))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f0a42ac1030045 0x21663eb88578536 0x111a42dc29504de 0x1e043af485d80de) (w 0x217e2e385cd0ea2 0x17a4430c6450eed 0x2196330802890c7 0xa431c876f0cc1)) (q (w 0x6240c58867800a 0x21ae195860690d3 0x21b62af855d0045 0x1b9c437c76d0ddd) (w 0x19343af85ca90e3 0x197a43ac70510e7 0x574282486f90de 0x21e63c086b690ef))) (q (q (w 0x1db4329487b8ebe 0x1443ec01b0c6a 0x18d631a800490ff 0x1952440c56d0a1d) (w 0x195600d863b8c76 0xc5443646618cc2 0x140b6887c9107 0x221632686f890fb)) (q (w 0x136c443c4d90061 0x221644287049113 0xa02445c4530876 0x20c141488d830a) (w 0x2246323872c911f 0x10ea449c7670a06 0x1d3c39b4895809e 0x21a244cc6bd112f)))) (q (q (q (w 0x1d8244dc089010e 0x227e394889d8eea 0x22861a0833f0061 0x126a451c3e30bed) (w 0x1e0439c48a587c6 0x229e2a085228e73 0x70a454c53d0a49 0x1a422242098412)) (q (w 0x187c24085e09157 0x22be3c08730915b 0x61413285110d56 0x982458c243052e) (w 0xa3a459c24505fe 0x227435648b58562 0x117a45bc5d1113b 0xe0422848b988c6))) (q (q (w 0x1e1245ec4231177 0x230638488bf8eca 0x174a461c7290a0d 0x1b12462c64d0ebe) (w 0x231e16e86c58c9a 0x1d84461c6431185 0x232e25085ec9193 0x1d7c466c7810efd)) (q (w 0x1ac644886b0919f 0x1bea468c2bb0bc5 0x1c9435948d38eea 0x99446ac7010d67) (w 0x1cb43a786fe91af 0x192438048d9887a 0x2376156828e91b7 0xc246fc8cf0b9d))))) (q (q (q (q (w 0x1d842e748e18b22 0x1ad632586b491c7 0x22dc13048e584ca 0x23a6321873291cf) (w 0x1dca475c4650bc1 0x23be3b088ed8eea 0x1102478c5d30bda 0x191c34d48f386ee)) (q (w 0x23d6158828c8d37 0x16a247bc41b0879 0x1d1e3bf864d0e8e 0x181247cc31105e1) (w 0x182247dc45107ee 0x1412467c5cf119e 0x1dbc33e48fd8a8e 0x23fe17c85fa8cfb))) (q (q (w 0x2342480c12f069d 0x1db433d49038a36 0x241632287628cf7 0x144a483c3790881) (w 0x14542ee45138afa 0x19de39286769213 0x1ca22b1c5630045 0x237c302490b8eea)) (q (w 0x1ab63ba86ac921b 0x192632487690b9d 0x1812365c6cb0615 0xac42f043f187e2) (w 0x24461be850c921f 0x1dfa489c2230061 0xcf4178487390e6 0x245e2b9850e922b)))) (q (q (q (w 0x1bf248cc5730a19 0x2184357491b90c2 0x158e2b08562923b 0x247e09782230699) (w 0x1a62490c8cd0e4d 0x160c30246998eca 0x192e325869c9247 0x178a34ec0e305ed)) (q (w 0x151c2f449258562 0x24a62e2843c924f 0xb7a495c4230921 0x1584011492d85fe) (w 0x19c43b686828ac3 0x24c62a385ea925f 0x158618c83170ac1 0x1b4633287450da1))) (q (q (w 0x1c9a499c029066a 0x1e043824935915e 0x1c263b287088e0b 0x1c9a460c8c108a1) (w 0x23343b849378f02 0x191c39685069273 0xaf42f046478dfe 0x24ee46987608e5b)) (q (w 0x182249ec32b0c11 0x1d842e5493f90e6 0x10f437d89418c86 0x170c10d85b88df7) (w 0x251644f85ca9287 0xc724a3c46708bd 0xdea18ec31f003a 0x1b9a18fc35f07c2)))))) (q (q (q (q (q (w 0xebc43f46e78eda 0x123c06580cf076a 0x25260de81c10922 0x1caa4a0c9410ee5) (w 0x98a4a5c50310c6 0x236c21d494d80b2 0x15042f4494f8ed2 0x18d631b863492a3)) (q (w 0x106c02c88d90a05 0x236612486348c6f 0x10ea4a9c9450a05 0x218c3b1495580b2) (w 0x255e15385ce8ec7 0x23da329c6530035 0x15413148f780b2 0x1986330802892b3))) (q (q (w 0x140a31cc76f0c71 0x92c2e3495b8a7a 0x257e2a085ea92bb 0x25862a1836f0a05) (w 0x17fa4b1c1850a21 0xda422449658a76 0x25a625885e892cf 0x143a4b5c6270bed)) (q (w 0xac4137496d8afa 0x2186430872a92df 0x257a0cfc19f0b51 0x246c2f8497190c2) (w 0x246e20d84b10876 0x1ddc322872b0a09 0x25d62b7860492e7 0x19344bbc7270a09)))) (q (q (q (w 0x18642fb477f8efe 0x190c394850492f3 0x217a321c5cf0ec2 0x251428247298836) (w 0x25ee09984f2928b 0x177a4bec41b0875 0xad4147497f8576 0x260e38286aa9303)) (q (w 0x9824c2c41b0871 0x260c131498785f2 0x114c324870c9307 0x262604184528c93) (w 0x992445c41b1115 0xbe42f6498b82d6 0x1c1c3ba8752931b 0x1c0048500931f))) (q (q (w 0x19343a885c69323 0x264e0c4850e8c9b 0x3124cac0f709dd 0x253c2e84997812a) (w 0x266e3b287349333 0x1d9435d499d8f0a 0xa044cfc7850d77 0x143c47487529343)) (q (w 0x143a474c1850b8e 0x16413249a3830a 0x269e29d8502934b 0x19144d4c7850c09) (w 0x15cc30246458e6a 0x26ae43986048e6b 0x1ada29ac53505ed 0x5ac28246b7926e))))) (q (q (q (q (w 0x26b61b48446926f 0x26be161806f058d 0x9d24a3c095128d 0x13c4d649b180d2) (w 0x26ce29d85f8935b 0x9824dac56d0a19 0xadc06249b782d6 0x17b4476871e9373)) (q (w 0x15cc4d549bb89de 0x26fe3b185cc937b 0x17a44e0c9390c09 0x24e649c85ec9387) (w 0x1d8e2e685470ec5 0x115a4e2c2ff0bd9 0x151c28149c780f6 0x111c1b485029393))) (q (q (w 0x273629f85e89397 0xa0a391c7250e45 0xcac1258609133e 0x1d143438136939f) (w 0x14324e8c0290cca 0x1c2c39bc74f0e6e 0x198c01449d388a2 0xa0c44d82808cc7)) (q (w 0x275e29e850493ab 0x1ace38086b304c5 0x1c062e5893b0871 0x18223a6c74f0e99) (w 0x1d523a7c919133a 0x22fe2e38605117e 0x1d9a398c8c50e61 0x14dc17b48c58e6e)))) (q (q (q (w 0x231646285ca9277 0xa0a360c6d70d81 0x3e427749d98d76 0x22c60b588b093b7) (w 0x1caa39bc7370f0d 0x218c37e472b8eca 0x1d9437e48638872 0x2776053897c8dfb)) (q (w 0x10e24efc54b0a09 0x91413046478c8e 0x19943a2867493c3 0x1d0233ac0290116) (w 0x263c22847418eda 0x42c2b149e38b8e 0x143449a850293cb 0xd7e1af83c8926b))) (q (q (w 0x197a4f3c6b104c1 0x263c4c4465f8eda 0x137c018498f92ba 0x5ac4f3893693d3) (w 0x27ae232844493cf 0x27b612282430fa9 0x24224f7c3430061 0x137401849f188d6)) (q (w 0x170226fc4df13e7 0x18524fac2370b22 0x25724fbc591067e 0x171a3a8c7810ea2) (w 0xc642fd47538ea6 0x27e630e89f092bb 0x1d24bfc51712fd 0x9cc13789fb8216))))))) (q (q (q (q (q (q (w 0x27fe30e85dc93fb 0x4fa500c12f0699 0x28160838a038246 0x314503c39108bd) (w 0x281615b8095140a 0x282600f80210635 0x182239bc7370c0d 0x276c2f64a0b8666)) (q (w 0x276e3bb8721096e 0xd261a5802b0691 0xd2e00f801d0ad1 0xb7a506c86b0fad) (w 0x1b82507c24b0656 0x842b346e18eda 0x23b43a445658aca 0x20422b3c5a90bd6))) (q (q (w 0x10141d14a118846 0x5fc0d84a1386d2 0xe1c22f4a158456 0x28660eb82ee942f) (w 0x21be206886f0051 0xcda50dc57d0c09 0x15d42bb80290da2 0x1dd43b985ea866f)) (q (w 0x17a23b9c2f90da3 0x120c0624a1d8942 0x55c1774a1f8026 0x146c24185e49443) (w 0x28960ea82ee9447 0x1aa236ec75d0db9 0x8be117801b0c76 0x204231cc6390009)))) (q (q (q (w 0x108c228463b8942 0x6c38d865a9023 0x289e07f82628cb7 0x28a602a830704c5) (w 0x28ae10a82130501 0x12dc516c3070bd9 0x28c60fb81da945f 0x17b232fc65f0051)) (q (w 0x7441774a3381fe 0x15642ad8022946b 0x28e609482f0946f 0x1cea368c6d10ec1) (w 0x1d94357473b8eea 0x28ee298849a8d5f 0x173a51ec013018d 0xa6444746d18da2))) (q (q (w 0x290600983a8947f 0xc8a521c7850c11 0x5dc0ed4a458042 0xf841af4a4782e6) (w 0x7860f0820886bf 0x288a104c2bf143d 0x15cc19b4a1f857e 0x18f631e8004866f)) (q (w 0x1231fc63f0009 0x196400d40058c82 0x195e32b801a8c83 0xa200dc65d0035) (w 0x199c01446598cca 0x11633480448053 0x53a32ec689029d 0x1a2c0a746658d1a))))) (q (q (q (q (w 0xd6e36c835a829f 0x171a216c6f70859 0x1d542e346678eae 0x1a263ac85c68cd3) (w 0x1c322e3c75b0b8d 0x1c941ad468b8e4a 0x19e636b867886b7 0x1992346c6d70d91)) (q (w 0x1e0438846658dae 0x19763c0865c8d93 0x1c4a363c7750d8d 0x1dd402246d78eea) (w 0x53e3ba814e808b 0x19a236cc7750ea5 0x1db433846698eca 0x1a7e3b6869e8ce3))) (q (q (w 0x1a82335c76f0cd5 0x1dbc37446a18ede 0x19463ae86508dd3 0x19ca336c75d0cd9) (w 0x1d7434746738eba 0x18f63ae863c8d1f 0x1962320c7450c81 0x1c6c31f46598e8a)) (q (w 0xa638d80288c7f 0x12348c6d50d21 0x1b5400d40058daa 0x1b560b485048037) (w 0x9cc13881ff02f1 0x1c360b588b28def 0x1444388c44f0509 0x17aa389c1850db2)))) (q (q (q (w 0x151c386871b923a 0x264146472585fe 0x1d4e27f800c8e8b 0x1c343df475589fa) (w 0x1d660aa826e8eaf 0xe8a3adc56d106d 0x4b404f475d86ea 0x139401684e08ecb)) (q (w 0x139601584e889c3 0x1fa22cec4030b3a 0x21023b6c7bd12c6 0x140a3b7c5470a82) (w 0x4a407247758a82 0x258e2b685228f03 0x288e2818541108d 0x1f5a524c93d0fad))) (q (q (w 0x29243f54a4b8656 0x293e200838a949b 0x1f82050c12d0141 0xa7c3c54a518a82) (w 0xaa43c74a538542 0x115a529ca530f4e 0xe642de4a558106 0x101c3304a578726)) (q (w 0x285c0064a598812 0xfec20083a894b7 0x297e0e6853894bb 0x1e9a530c24b0501) (w 0x1efa531c7a50536 0x1734531829f054a 0x1eac15287c294c7 0x299e211845294cb)))))) (q (q (q (q (q (w 0x1c52534c67d10c9 0x3dc248843b0dfa 0x1964343813701de 0x127427684ef07e2) (w 0x1a0c09b4a6b883a 0x29b633487848d07 0x1d82537c0591315 0xdbc21c4a718db2)) (q (w 0x1b6253ac4af14e7 0x143724a77848a 0x29ee320868694f3 0x33c09b892f0115) (w 0x2782497c1130196 0x29b449e4a7d91fe 0xf407780d094db 0x18f433f403d8226))) (q (q (w 0x1b640688a7f848e 0x342540c453022e 0x29dc3b04a6994d2 0x1ec441982a50b9e) (w 0xadc24185e09507 0x1b5c5408490950b 0x2a1e33686569503 0x21fa544c6091019)) (q (w 0xadc2f040cf819e 0x1e4c546c47b1517 0x178415b8792951f 0x2a4e05384ee9523) (w 0x198254ac2a50b99 0x201a54bc32f065a 0x1e0c3024a998ae6 0x22fe2be88be9537)))) (q (q (q (w 0x19fa54ec32b0505 0x19fe069805f0cda 0x219a54fca990c09 0x2a862158429019a) (w 0x982551c18512d9 0xa32552c2fb02ce 0x6044334aa7812a 0x10a436c4aa98306)) (q (w 0x141c4d682649557 0x18024d6c90b0d5a 0x1414130853b05f2 0x242c152824502d6) (w 0xa942e687610d5a 0x2ab60b589ac8c03 0x9144d684651011 0x23ac4044aaf82d6))) (q (q (w 0x18063008aaf052a 0x1804475c7831435 0x2abe23285dc8c03 0x203427086011015) (w 0x2ac619786088c03 0x1732300c6010f55 0x155c2fb4ab394ca 0x1e0c54f8805156b)) (q (w 0x11942f08295135a 0x202c404816b048a 0x1ab447f8260956f 0x2aee0b582a51573) (w 0x141c43283db0ca9 0x1d8455d880a957b 0x2adc15282450b9a 0x203427086010f56))))) (q (q (q (q (w 0x2ade215863c8c03 0x1ff2300c6010f85 0x141255dc6d9083a 0xbe43c2872b1366) (w 0x26ce3c286af13c2 0x11ac2f04abf82d6 0x2afe55f82951583 0x2b0e20f84210c69)) (q (w 0x2064419841d0cd1 0x20ce3c28245157e 0x235e02c88d712a9 0xa5446b8a911499) (w 0x235e0b5846b0bc2 0x1ad424882d104c5 0x255437c87030d92 0x107412282a300b2))) (q (q (w 0x127446b42d1893a 0x91416587fd083a 0x202c41988011012 0xcbc1688a6a8e07) (w 0x141a168c609065a 0x20ce1328435886a 0x1724122816b1506 0x173c3b086ad1216)) (q (w 0x233439182d1054a 0x1ff42e7875f0ed2 0x2a92168c7ab054a 0x29ae15288d7848a) (w 0x2a0e25984af0ca9 0x13843d582d10e05 0xb46401880d0c02 0x1f0a252c4a514e5)))) (q (q (q (w 0x11dc22242d185a2 0x126c02487808c03 0x180408580231146 0x1c0e2fd85f70406) (w 0x1c0a552c3ff06bd 0xb4440587fd0596 0x2afe0b5850885a3 0xda42e787611216)) (q (w 0x202418d810b0892 0x17ec2fb82030a76 0x2022562c7ab0596 0x1eac5628ac7854a) (w 0x2b2609b84f0958b 0x5ac49b85851579 0x152420485a6957b 0x2b1656287fc9597))) (q (q (w 0x2b3613180f105bd 0xb461688ac51015 0x91417e805b04c5 0x2b3e20d8668958b) (w 0x2962568c41b08a5 0x8b62d485a7045a 0x1eaa569c46b0755 0x1abc53e4ad582d6)) (q (w 0x20142b7880694fb 0x14ec12289e695af 0x17dc2fd82f90f56 0x1e4c2418a9095b3) (w 0x2b6414b82a30fae 0xfc42764ad98f56 0x107c1b5843895b7 0x5ac4198a7686d7)))))))) (q (q (q (q (q (q (q (w 0x1d84356890b048a 0x2b643d588090b9e 0x2a0c1b7843e95bb 0x2b7e32f88650ca6) (w 0x83610682130345 0xc2570c56f1085 0x2b645634ae389a6 0x29943dc4ae595ba)) (q (w 0x2b6656c8add15ca 0x20aa56ec64d12ed 0x3c0d24ae58836 0x18d4328800f8302) (w 0x16c02986530cae 0xb4656c82d0834b 0x76256cc7830c11 0x108431c4ae782ae))) (q (q (w 0xb444054ae9883e 0x2bae2be883685a3 0xdae329836b0c71 0x2192168c2d10f85) (w 0xdae56d865f06d6 0x235c131815f00a6 0x91417f89e1158a 0x1abc37e832d065e)) (q (w 0x1c8c3b888cd0eee 0x2b1c25889c50ef6 0x98c219864c95db 0x1d7c47686ad138a) (w 0xa9412282ff0ec2 0x2bb441d82a50b9a 0x12c44a089c495db 0x2bb657687b30f72)))) (q (q (q (w 0x1ddc577c6af0e19 0x1cac21a866895e3 0x91417f816b04ce 0x12c44e287770d5e) (w 0x5940b6836a886b 0x2b141318053119a 0xcb4197824513c2 0x99c0b28ae886d7)) (q (w 0x1b0c155805912aa 0x91456d865f10ca 0x1c8c21a836b0b92 0x1dec37e86af119a) (w 0x12c44e287770ee2 0xcb4195832f05fe 0xdae46089228557 0x200a21ac8970ccd))) (q (q (w 0xaae1688aed0556 0x1b0e21080530875 0x99c21d815f15d1 0x2bb646686089183) (w 0x12c4579c9c50ee2 0x79446386aa95eb 0x2bbc3c248c791ae 0x200a57cc60915ef)) (q (w 0xaae16882ab15ea 0x203257dc11509dd 0x4dc27942ab8556 0x22dc5354afd87e2) (w 0x1a1457e886495ff 0x10b257ec7850e42 0x34a216c0010006 0x98c32080370d02))))) (q (q (q (q (w 0x2bf2580c24511ae 0x1d8435688d70caa 0x2bf6196832f0b9e 0xcbc32a892310c9) (w 0x28bc2a98785065a 0xbfc2f589c5096a 0x99a577caf115de 0x2b1c577416782ce)) (q (w 0x5ac1334af185a2 0xd421384529607 0x2c1643085ea806b 0x1ff41518a8f1495) (w 0xaac1688aef15e2 0x9144634a8f8f56 0x28bc48e8a28918f 0x1abc3628acc9453))) (q (q (w 0x1b1651787770ee2 0x71429f840d09e5 0x1a9401280270222 0x196c0af8b010de2) (w 0x278416f82dd0caa 0x1e2435786c70e46 0x231c30487850f06 0xbfc4e285eb096a)) (q (w 0xbfc3624027848a 0x17a013c027048a 0x19b40b58267006e 0x17ac25a81e50cae) (w 0x91417f89c5145e 0x1b1c16f82dd11da 0x18243c287830d5e 0x91417f8af90546)))) (q (q (q (w 0xaac1688a8f0f56 0x12f4320871683cb 0x7960f288028557 0xb4608d81150159) (w 0x2bca0f2c1e51019 0x3dc34144bd8942 0x1a0e56d84ef0cbe 0x18ea362c4a11001)) (q (w 0x19a43bb463b8962 0x1952463c9c50e2f 0xcbc19688650aa2 0x2b362a985ea951f) (w 0xf5c3304aef8602 0x17a42768adb0602 0x1824196832f0bda 0x2bce033810c95e3))) (q (q (w 0x2a720f2c1e50f85 0x154c36a4a9d8496 0xcbc196886495f3 0x2bfe1528afe9603) (w 0x2b8a583c04f1315 0x1ab44c54ae389ae 0xbf44ac498b8ec2 0x57c1324959848a)) (q (w 0x289e17e8a269613 0x289a4c5c98b1529 0x2c1c2224a27848a 0x2c2e43685fe960f) (w 0x6142e6887b14c1 0x289c341826290f7 0xcb4197824505fa 0x1240394b0d8c12)))))) (q (q (q (q (q (w 0x6541454b0f8206 0x2c4e1e2800c9623 0xcbc30289231579 0x1ab44ac890b15fe) (w 0x18244ab82a50ec2 0x13cc1ea84ee957b 0x1964343813707ab 0x1c8c5868afd1246)) (q (w 0x1d843b489050d5a 0xa94196832f152a 0x2b6c4e84a958c12 0x2af454a4afd89de) (w 0x296652c8ac8952b 0x1eaa55ec1290935 0x2c3c24d4a95952a 0x2a5654a88089593))) (q (q (w 0x259257fc0cb0921 0x200a4b2cabf05f2 0xcac4474a95952a 0x2a544398808961b) (w 0x4dc2048a7a90e7 0x29ee27784ed0226 0x25f254ac4a315fd 0x2c0257fc4b300b6)) (q (w 0x188c54c4b158c72 0x2c66302880b162f 0x98c58dc04f0c01 0x8b429d85ff05f2) (w 0x235c12289590ae6 0x1e4c23d8b06963b 0x9143118807163a 0x1e14357880b065e)))) (q (q (q (w 0x21cc58c87870e9a 0xbec0b34b1d83ca 0x14ec1164167848a 0x99c17c82fd0bfe) (w 0x13c2b9816702d6 0x1e4c403847b088a 0xa8c19782450c46 0x1abc3a68b1d1016)) (q (w 0x79458c87850f0e 0x2c5c439416790e6 0xa8c583422d83ca 0x99a583c24508ee) (w 0x13c1b4816b12ca 0x1e4c23d84450882 0x1e1439586af160e 0x21cc122822d0c0e))) (q (q (w 0x19a20b3c80b02ce 0x1ff2116c7ff0846 0x1cd43c286af14de 0x259612282a3100e) (w 0x1964541868714b1 0xd4c0d2465990ca 0x2b2c48c82650a0e 0x19642bc81a582d6)) (q (w 0xcbc12288d7158a 0x68448b4659865a 0x2ba436c41a18b5a 0x101c43289170302) (w 0xcb432c85730342 0x26e22d6c245065e 0x69232cc09508de 0x266c34c872b048a))))) (q (q (q (q (w 0x1abc46b87870e9a 0xe0a0d2c5730f0a 0x106c20f8ae90dc6 0x245c3a781810db2) (w 0x6942b981a1080e 0x1cac3c182450b5a 0x1e144cd86af0d32 0x1e2439187870e9a)) (q (w 0x259454f88070ffa 0x106c22841a18c46 0x59c0d0880a834b 0x1b620b3c87303ca) (w 0x41c09f41a18846 0x1eaa2d6c0c3018a 0xbfc498416782ce 0x11140278b028d0f))) (q (q (w 0x235e25089c48d33 0x279c2a98583151d 0x1142498c2ff048a 0x28a44984965884a) (w 0x1812498c2450546 0x24c6151893115ee 0x18243c188ed004d 0x9e1518931097a)) (q (w 0xadc25ec5150bc5 0x24c6525879308f6 0x1abc3c9847b0d31 0x9c49886090f0a) (w 0x79431782ff048a 0x9e0b385e710e6 0x23020f2c2a31299 0x79456d8b010d06)))) (q (q (q (w 0x1bf435788cd0e46 0x27143bb87710ef6 0xcbc19687fd0962 0x27120f2c2ff048a) (w 0x2bd43fe4683923a 0x1eac0b3802703ca 0x1abc13140279006 0x796231844082cf)) (q (w 0x169a013c0271019 0x195a34cc40907b6 0x9c3e148738ca2 0x23060c0850e804f) (w 0x1c8c4be8a9315a1 0x249a48ec6fd0e12 0x67c28249278962 0x2b420cfc9170a8e))) (q (q (w 0x24c638486fd13ba 0x153e180854f0bd5 0x12dc4a6c3030bd9 0x277646687349373) (w 0x20242e68a298ebe 0x2afa52ccac7100e 0x1bd2537c36f0a92 0x2b162058a8f8036)) (q (w 0x181a563c56f0c0d 0x169a2bdc32d0af6 0x22443334adb8e9a 0x256c490897495eb) (w 0x1334264803095ef 0x133652c87aa8993 0x1cd24ebc16b13ad 0x5ac31282a31366))))))) (q (q (q (q (q (q (w 0xa5c53e49b3900e 0x2a4452687d70f0a 0x1894165816b1366 0x1334013880b08fa) (w 0x26ce101831a899b 0x1a224ecc9d90fad 0x13343d548db91b6 0x1a36346877c899b)) (q (w 0x1df63b886c9091d 0x201c34389dd0ee1 0x19e633c870e93bb 0x1922266c9dd0999) (w 0x151c3db46498836 0x51c0f181c48e1f 0x227644e826283c7 0x17ea4eec05912ae))) (q (q (w 0x10742484a598c4e 0x2c0e1b4844094fb 0x2c1e028824904c5 0x10ea58bc1250139) (w 0xbfc253826311aa 0x82c080822e91ab 0x17ac2d481ed07b2 0x140c48b819f0bd2)) (q (w 0x266c476874d0a0a 0x1e143c187870e56 0xa2a0cfc5730a8e 0x67c3024b198562) (w 0x91c36c419f8ae6 0x2b361828acc963b 0x140a43ec16510f9 0xf3c1b84b1f95ea)))) (q (q (q (w 0x2c8e19e82ee9643 0x2c9627d81230279 0x140a57acaf513ad 0x87c5184b279606) (w 0xcda518c2f105ea 0x143c14282810236 0x61439388af10f2 0xbda19bc243126e)) (q (w 0x1ae2594c2f103ea 0x1cac2814b2b8db2 0x13ea597c777165b 0xd741c54b31882e) (w 0xc541f4802286bb 0x1c0c2fd85f70626 0xc5c18c80229667 0xdfc1c08866862f))) (q (q (w 0x2cde0378270966b 0x5b42824b39857a 0x2cf623084449677 0x255259fc3ff0935) (w 0x221620d8989110a 0x2d061b7836d10fd 0x1b0c0b6816500b6 0x2d1628d85e29687)) (q (w 0x31c061811f027d 0x1644c18988823f 0x1c6c13149838836 0x2ae33c80aa8e37) (w 0xbca33cc6b3087d 0x190a359c12f0252 0x17aa5a3c2a502d6 0x3f44be4b499282))))) (q (q (q (q (w 0xa9c4ee4b4b8202 0x2d3e2b688e8969b 0xc2632086cd0611 0x17b25a8c08908a5) (w 0xd541db4b539282 0x1b425abc3f516ab 0x12e42f44b598a82 0xc2c32086cc96b7)) (q (w 0xc9406482f08d9b 0xa0a5aec6090922 0x17a25afc33300fe 0x154455f8b6187b2) (w 0x2d8e1b6863c957f 0x2d960ea833f05ed 0xbda5b3c227069d 0x129c21d4b6983aa))) (q (q (w 0x129c2f64b6b883a 0x2dbe188827496db 0x1b625b8c08315a1 0x1b625b9c24f0842) (w 0x1dcc3994b758492 0x65a3b9c50f05de 0x86411e4b778446 0x45608a860896f3)) (q (w 0x11a604a846908bd 0x18525bdc4b11309 0x10141d24b7d867a 0x2e062be860696ff) (w 0x9a25c1c70915a1 0xa4a02ac30700aa 0x12b42f6409b8136 0x2e1e092809e970b)))) (q (q (q (w 0x22ca5c4c6190c29 0x11f42ee46838d06 0x91c1324b8b8a2a 0x58443f4b8d82ca) (w 0x143a5c8c169171f 0x1952106c183041a 0x2aa443281a303d6 0x141436a8b8e83d7)) (q (w 0x2aa410681ea9553 0xeec1ad41eb9722 0x21f21adc8bb06fe 0x17da1ddc36f06da) (w 0xaec0bc487d8c36 0x239a5c7c27104ea 0x39214dc29b0486 0x29c42e548e7820a))) (q (q (w 0x2e5623c80729727 0x25f256dcadb0ecd 0xa5c19b4b439686 0x25961a98964866f) (w 0x1f2a5cbc7650525 0x42c0394b998ada 0x2e7612189e29737 0x2e7e2e6889f12b5)) (q (w 0x158a4aec95d10d9 0x2e862fd85f7062a 0x123c08c80f514d1 0x10a455b4a69892e) (w 0x2e8e2328440956f 0x525d2c0150749 0x8a5d3c2bb057a 0xc3c0114ba98406)))))) (q (q (q (q (q (w 0x2eae137830f861a 0x9cc137810b1751 0xa3c5bb828c9753 0x1c462e2871096ef) (w 0xbba5d6c53d0a45 0xad42ef4baf8622 0x6325d9c5171763 0xeaa5dac0290d2a)) (q (w 0x11125dbc3a906ba 0x14ec2de4bb980de 0x31402380a29777 0x91c5844bbd818e) (w 0x2efe071849a9613 0x218a5e0c36106f5 0x151c4a548638a7e 0x2a3e547840c9297))) (q (q (w 0x23b41838a3304d1 0x15442f44a338d5a 0x2f16336805c9787 0xbd25e3c5410a09) (w 0x23242e54bc981c6 0xa4c0d5828c9193 0x2f2e30d85fa8357 0x13ba1b2c3650715)) (q (w 0x16449441338266 0x27f2494c2a713ba 0x25124eec273008e 0x233447d4bcd8a7a) (w 0x20422948fb8e0a 0x2f460ab82f6979f 0x17b25e9c41b0e01 0x46c2294bd58976)))) (q (q (q (w 0x98a5ecc60917af 0x152c3294bdb8486 0x2f7e0a8817897bb 0x2f8617c815d04dd) (w 0x2f8e2a0895f0a0a 0x28fa5f2c00900e5 0x5744a24a3f8486 0x181c108850e97cf)) (q (w 0x1b6438342118b0a 0x2fae0a2850497d3 0x27f25f6c2430509 0x29525f7c00702a2) (w 0x151c19b4bf18702 0x2fce0038076866f 0x2d225fac06f04e9 0x11e42224bf785f2))) (q (q (w 0x244648883a297f3 0x5e25fdc3110bfd 0x1c444c44bfd82a6 0x300617f85ea97ff) (w 0x1c6a601c2b904e5 0x24743bd4c0585fe 0x12c44df491d8eee 0x27740038b76980f)) (q (w 0x1c0394c0993fa 0x254157828e9817 0x303e19e828a981b 0x1b62608c8d31309) (w 0x12c5c34c138496 0x2c5e0258b16970f 0x2c82573c21d15cd 0xa644c14b2186aa))))) (q (q (q (q (w 0x133612a84cc9307 0x2a0246ac24511a9 0xbc2cc4a818846 0x151459d45978b2e) (w 0x166612189828a8b 0x2352266c6030999 0x18ec2f448d5883a 0x89611280309307)) (q (w 0xdea60ac34513dd 0x305e1d383a907ca 0x30661a185950c29 0xe041bf86c113a9) (w 0x1b0620d89e30b8e 0xad417b8157032d 0x306e085832293ab 0x50408380130185))) (q (q (w 0x64c1454c1d827e 0x10d621a89b4983f 0xf7e1fc83df0831 0x5740bf822b0365) (w 0x204c253882c87f3 0x2e643e6463b8c76 0x2e664a58816936b 0x17a4610c547100d)) (q (w 0x309602580e49847 0x1ea23abc7570f4d 0xcdc3ea4c2782d6 0x17a2614c7f50f52) (w 0x30b620d8c2b8e2e 0x1ffc617c4b10a8e 0x30c640188070ffa 0x30ce3e0824b0f7d)))) (q (q (q (w 0x1166304811b08b1 0x18324e0c9c112a1 0x1f3261ac6d90f06 0x92c1444c37833e) (w 0x20c3c64c398656 0x28f615f8a3c9877 0x3f41c08553151d 0x17a42f684ed06de)) (q (w 0x1c8c4c2897d08a2 0x1e2437e870911da 0x12c420d87850f06 0x6140c4816e987b) (w 0x310620385a6987f 0x3092621c0dd05e9 0x2404f4c25824a 0xff41b183c6988b))) (q (q (w 0x25764ae85f687fb 0x311e27f821f03b1 0x31262c485390c2a 0x143a623cc470a71) (w 0x1112625c60b133a 0x197c3654c4d88e2 0xfdc08d81e901fa 0x8340d1826104ca)) (q (w 0x143c2888281050a 0x22bc43c864b0d6a 0x5ac28387270e5e 0x28e20f4c297030a) (w 0x11c04e420d825e 0x1b2e25889508c97 0x4dc02e866b0d09 0x13bc01a80f7014e))))))))) (q (q (q (q (q (q (q (q (w 0x28201ac41b0876 0xfa4224413788ba 0x185411282928cd7 0x28e610082748d0b) (w 0x14e20bec1ff02f9 0xacc4cb4c4f8aae 0x14140f88260932f 0x3740114c5182da)) (q (w 0x314e17782f103a2 0x2fe262ac1f10611 0x16340184c5780c6 0x189c5d0458b8b16) (w 0x9bc4d7827498b3 0x317630c8ba098b7 0xc5462fc3130045 0x17ec2b085f698c3))) (q (q (w 0x31960b9826e98c7 0x19162be864512d9 0x94c181830110fd 0xb8617282e104a2) (w 0xb964eb86b10e19 0x1ac623b851513fd 0x1e4c150c2a10fad 0x11dc15a85e298cf)) (q (w 0xc4c51a4c698a36 0xadc15a8014946b 0x31b6241872c98d7 0x266620e849d1331) (w 0x31be2db85b10409 0x27dc30a858f0061 0x14e40ad81d898e3 0x163411b85bc98e7)))) (q (q (q (w 0x31d61a1828a8b1b 0x5e263bc8ed1439 0x27f463cc075003a 0x31ee1568c1e93fb) (w 0x6dc0da81f90479 0x4f6084813c98fb 0x8ea347c68f0cad 0x17062e085b903fa)) (q (w 0xc263fc9ad0ec1 0x26a640c3390676 0x2354405409b868a 0x110246ac0590fd6) (w 0xa42059c4490166 0xd1401842918326 0x32160b286349907 0x1102643c1930525))) (q (q (w 0x16445c44c8986c2 0x19ee33d80d09917 0xb7a646c0e10061 0x1a3617f8c010d1a) (w 0x1a124f7c9ef0c29 0x76a647c0310686 0x4a417b820d03ea 0x324e04782c89923)) (q (w 0xe9264ac61918c5 0x32c0674c97863e 0x33e2338bb88197 0x98a233c2530c99) (w 0x112402788b7916e 0x2cfc1af849a9933 0x1c1c35c8bfe9937 0xc9c194886497ff))))) (q (q (q (q (w 0x1cc6398850e993b 0x327e092804b0145 0x3286095812505ed 0x8a621c30f1885) (w 0x215c5cf4ca3862a 0x1f3c3df87cd0f96 0x3296258880290af 0x209a653c5e90ffa)) (q (w 0x172c3f2879f147e 0x218a654c6b90ec2 0x182451148638962 0x1be437f88cd1122) (w 0x205457b88169957 0x2bdc4224cad903a 0x1822657c84b10a6 0x21344128839187a))) (q (q (w 0x174c0cf88509963 0xa5428188910ece 0x5643b7823d0362 0xc946568cb1005e) (w 0x8f6657851d02aa 0xba411e86310bf9 0x13fc24d84d30986 0x32b65e68844847b)) (q (w 0x8f2658c6310bed 0xdec18f8021073a 0x8f626c800b06d2 0x172c4218ac710a1) (w 0x1c9c44888cd0ece 0x32ce4908502958f 0x32de4268cb58c12 0x1d342e58ae10b51)))) (q (q (q (w 0x18243c28787120a 0x8141158ac71446 0x574563850895c3 0x32dc3b7832515c2) (w 0x8c65783250ede 0x13641b484ff06f2 0xba42ff80dd05da 0x20ea11ec23d167e)) (q (w 0x218e421881910c6 0x2b1e41f8b7b1039 0x20aa431c8631091 0xc946558cb5158e) (w 0x18bc5454ac78ede 0x2b86017802d069e 0x206c3d0853d0c6d 0x1f444258829108a))) (q (q (w 0x2b8403a8275158e 0xba40aa80070bfe 0x130c26984ff0936 0xdec18f801f0732) (w 0x8f426c800b06d2 0xbc11f82048c6f 0x1f4c19b87e8958f 0x61462543378f7a)) (q (w 0x7a612181e895c3 0x312e3dd87e70fa2 0x9ba563c155158d 0xaec6324cab8576) (w 0x32e60c28644996f 0x146c1bc8ac70045 0x2cfc17480dd05da 0x16fa11ec23d0c6e)))))) (q (q (q (q (q (w 0x210a2dfc23b0c5a 0x1cac48285cb0eea 0x2322316c6090f0a 0x1f4c42887bd02d6) (w 0x230e4618ca88c6f 0x214c2e5889f1445 0x24843ba4ac790a2 0x2486421884f1702)) (q (w 0x213a5c0c7751009 0x13fc2e588430eea 0x1cac48285ff06d2 0x2b1c19286090f0a) (w 0x17fc27f836909b2 0x1ed2654cb3f05d2 0x141c3ba87cb02d6 0x32a2521ca430e56))) (q (q (w 0xd3211ec23d0a2a 0x8f4017802d09b2 0x1fbc20d87ec847b 0x1f3447b879c9953) (w 0x106c41248f7902e 0x41c03b4cbb902e 0x211265ec0c3018a 0x9144964cbf92b6)) (q (w 0x33063b78502925b 0x330465fccbf1095 0x1112661c90b1983 0x5744644cc58732) (w 0x332601387f8998f 0x1fd2665c10301c9 0x333601387fb033e 0xbc1a64cc99992)))) (q (q (q (w 0x39424d4ccf805a 0x1f5a668c12f000e 0x23345444cd38496 0x335628387271513) (w 0x3342490c92110a1 0x2c1bd831f003e 0x1c9c457888099a3 0x21343f48a23030a)) (q (w 0x288e3de8853108e 0x298c2e6829504dd 0x20343048785120a 0x33540ae849b05d2) (w 0x298e19284ff1242 0x173414a8cc70361 0x20343048785120a 0x13fc192892114c6))) (q (q (w 0x17fc174849a9243 0x335663385cc94c7 0x298c4904cd79012 0xce410c833f1226) (w 0x212a490c12f0062 0x33663b788450a7a 0x18243c2872b1981 0x146c28a8a631446)) (q (w 0xc419f83391242 0xc7c27f839d025e 0x334411e832506d2 0x326c6658cc49243) (w 0x13fc0158921000e 0x288e11e812f0062 0x202c1b4862d1019 0x4bc018833f064a))))) (q (q (q (q (w 0x326c17485ff047a 0x5d4102462d9446 0x2032531c3790046 0x2032521cc4b1486) (w 0x32ca65ac76f196a 0x211442586090a7a 0x290c28b8cb510a6 0xc941b4862d14c6)) (q (w 0xb2c19c8219043e 0x326c17485ff01ba 0x24840978031067e 0x8f627f8a23047a) (w 0x18b600f80210641 0x13a2490c19f1091 0x1dbc2f54a2388be 0x209c20d88628edf))) (q (q (w 0x1d82431c819109e 0x218c521c5cb1986 0x32ce1b0800c94c7 0x1246654cb59322) (w 0x32d611e8cb49983 0x9c3fb8c271191 0x21644044ccb8f86 0x2a26544875e99a3)) (q (w 0x38c6594cdb8b9a 0x337618f823d0936 0x3266fc1851101 0x338e24d8ce181c6) (w 0x14640bd831d0409 0xae41384ce58b6e 0x33a6025809e99cf 0x32675c0990019)))) (q (q (q (w 0x309c3e04ced80d2 0x33be0178346984f 0x32a43f789890f21 0x1fcc29f87f499e3) (w 0xc74102802299e7 0x1fd267ac06900ce 0x9143464cf78ae6 0x1f9c55187ba8d1b)) (q (w 0xffc5df4cf9908a 0x297c6234cfb8062 0x846234cfd844e 0x33f401884031782) (w 0x1f3a623c31f025e 0x5ec28d88c91186 0x18442fb8cf502ba 0x86410f83250686))) (q (q (w 0xb22461c06918ae 0x88c1478cf5035a 0x11c0348219043e 0x2144490884e835b) (w 0x6b60d683489243 0x1f4c2e682451139 0x33fe467889d8ff6 0x20220b3c1670f09)) (q (w 0xd24147829519fe 0xc940d685ff05f2 0x11c034804f0446 0x189467a41ad888a) (w 0x6b428d817b164a 0x19c45c88c309d2 0x315c2228069008e 0x341cc838f072a))))))) (q (q (q (q (q (q (w 0x86467e83610782 0x4bc1b4802f043e 0x6b611e8cb5188e 0x4bc1a6812f110e) (w 0xbb424d41ad835a 0x33740d642ed8a72 0x233430486368693 0x14644048cd50ebe)) (q (w 0xcdc426462b8c56 0x23b461085ea866f 0x312c19b86090f06 0x2c9431585150a36) (w 0x22e401184e90626 0xc3c222864b00ce 0xe3c1ca8c5705f2 0x38c1e082f50732))) (q (q (w 0x87c19c8cb305da 0xda40178227067e 0xb2c65a823d064a 0x18ae1a4812f035a) (w 0x33ec11e83750019 0xd2409781ad0c56 0x20a45e9884e835b 0x2994404423d9036)) (q (w 0x18ae026800c8693 0x232231bc2ff0f85 0xabc13948c3984e 0x309e1258b4e97a7) (w 0x16415182450cf1 0x1fdc3dc879f0f9e 0xabc03a46799032 0x19e23dcc27504de)))) (q (q (q (w 0x19e63fb87cf05fe 0x27143e689cd0f95 0x311c67985e8988f 0x32ce0978030988f) (w 0x224e66c88930b99 0x18aa65acce105e9 0x27244294cdd89fe 0x23dc41249c9909a)) (q (w 0x87c10c820491ef 0x33d64a8880499e7 0x164430a85b70451 0x14040ad803102b2) (w 0x34060b587d099fb 0x1d844768cf51015 0x1d5c31b8a0e9a07 0x140a3abc6c70d5a))) (q (q (w 0xcac3f34a0f94a2 0x15f44024a518ff2 0x341e4668d058c0a 0x100c2df4d098ebe) (w 0x1732685c4e9005e 0x2c440064d0d9a12 0x135c3a28d0f8062 0x26443c04d1189a6)) (q (w 0x345624d801f1a27 0x126a68bc37f08a1 0x4a46604d139a26 0x346e64d84451a33) (w 0x58431c83f71939 0x107c3b6850f0502 0x1b6444b88790a0e 0x1d843b3875f1216))))) (q (q (q (q (w 0x92c0c2829f0ba2 0x21443de87e9103a 0xc7c68a41618ff6 0x1db61cc8d1b06f6) (w 0x30ca3fdc16b0f4d 0x18dc4054c3393da 0xb246874d1585c6 0x1114036807100ce)) (q (w 0xa4a68ec01f06f6 0x14e424d821d184a 0x339268fc31f0062 0x330424d8ced0a6e) (w 0x347c1bc84450046 0x146426c84ff1a3a 0x136c2c486150732 0x32690c1ad0eda))) (q (q (w 0xdec2228d2380ce 0x330413a4d25803e 0x18b424d81791a4f 0x34a61bd831f0042) (w 0x34a4695cced0889 0x30cc68a88c29a5b 0xd242e787610d8e 0x206425886789187)) (q (w 0x6ec06488c31076 0xda418f85390936 0x339429b849a8cf3 0xde422280231982) (w 0x34b41618bbd0cf2 0xe7427f8d251406 0xe64262880b09aa 0x162430a85191a42)))) (q (q (q (w 0x19e60d6876d09b6 0x162c29c8ae70525 0x8424d8129184a 0x230e1bd831f003e) (w 0x1d4a573cd190935 0x345622f8ce58132 0x8a690c0690ea5 0x2dc1464d2d9a46)) (q (w 0x31bc27d8b25015e 0x14dc68e817b0046 0x13a4690831d09fe 0x2b9c1e18379072a) (w 0x34540d688c3088a 0x1db41cc838f0cf2 0x131c6908cca815f 0x181440640b786d2))) (q (q (w 0x3476532890c9997 0x230c22280b7015d 0x19e43b68399035a 0x19a43ab8ca8815f) (w 0x29343c287830692 0x117c69481611866 0x32461284ff0066 0xc7c00f849b0f02)) (q (w 0x586405836906f6 0x66401182350451 0x13fc29b8d250062 0xde42228ae70786) (w 0xe3c1cc81ad02c2 0x162c3b68679015e 0x131c2df40af8eda 0x586015837b0042)))))) (q (q (q (q (q (w 0x19e40b080b70889 0x2bc3b683950732 0x2dc2998abc816f 0x32057c76d015e) (w 0x2de149828b1926 0x32057c519015d 0x66622f8161808e 0x2e221a4c2ff05c5)) (q (w 0xbc51146798b12 0x2af463987810096 0xc7c00f80210936 0x9c3f5475786f6) (w 0x1d5c1bc83171187 0x2ad42ff85af0c4e 0xe640d680af0cf2 0x2be28c876d071e))) (q (q (w 0x218a2d7c6330c29 0x135433cc4c512a6 0x1f223abccd906d2 0x67c40348639802) (w 0x19e25c4c80b1447 0x33a233cccd906d2 0x64c14582930566 0x1fcc60087ca9927)) (q (w 0x140c4308c009953 0x3496649803099d3 0x34a63fa89c50f99 0xc2697c59514bd) (w 0x16542d74d318b2a 0x2bc3b681ad1112 0x14e401781d89a67 0x1c22f859d09d2)))) (q (q (q (w 0x126c55e8c250f02 0xdec18f801f0042 0x233430289c883b3 0x16763b0875f1216) (w 0x15cc3f1893d0fe9 0x167448588cd1392 0x27222cec7610ebe 0x172c3b0890b1712)) (q (w 0x16762ce85ca9393 0xda469989c91241 0x324c2ce49c9815e 0x34ce1b4831f0936) (w 0x8cc11481930b39 0x19c29985370046 0x34cc1bc844515ce 0xc41cc84ff001a))) (q (q (w 0x130c260851d1242 0x272426281ad06d2 0x272426380af0eda 0x1db65cf88148b3b) (w 0x392490c5990f3d 0xc7c00f849b1322 0x3961cc8d1b06f6 0xb8a4e4c2c70ded)) (q (w 0x1b1c3eb8cf119a6 0x172c3af87050ec2 0xbe409f80bf1012 0x14e468f85ff0376) (w 0x136426a80310b2a 0x2b9c61281d90192 0xdec18f801f0936 0xa1461d87c683b3))))) (q (q (q (q (w 0x21e463387d704c6 0x5fc3b0875f0d5a 0xc463382290ba6 0x30cc404800d18ae) (w 0x7d427f81610356 0x2cfc26a860f03f6 0x330408586310636 0x17dc17c8317009e)) (q (w 0x7642ff8379088a 0x14741cc839d071e 0x3942ce80af035a 0x7d667887d483b3) (w 0x20743f48b710f45 0x1c140fa8a491056 0x1d7c66a41f5919a 0x7d640481f5071f))) (q (q (w 0x17dc69284f7017e 0x147461284c30982 0xe641ce849b15ce 0x6b41bd831f003e) (w 0x764262859d015e 0x3096486889c89ef 0x33fc44e8a4b19ed 0x3462b8c67184a)) (q (w 0x29246688166913b 0x22743fb88510f9e 0x13fc0b081ab1866 0x2b9c1e083170a3a) (w 0xbe427a8445009e 0x131427b85ff0bee 0x2bc0d680e503b2 0x59e26d80e58b3a)))) (q (q (q (w 0x17dc0b384c70c61 0x2be2ce80af01ca 0x39637d80ff0e01 0x20da0b3c68f02dd) (w 0x704433416f9102 0xb7c17183270652 0xb7c10781c48357 0x46406941d985c6)) (q (w 0x126c26c835e841f 0xca6156826e864f 0x1fb227bcae51039 0x16763fc87f10962) (w 0x9d2347c04b0019 0x2ee244ec2f9009e 0x2c41494ae588ea 0x22742f64c258516))) (q (q (w 0x1d8446988ed087e 0x207441f84b10b96 0x18dc3f5489d90a6 0x1d2678c5ed1877) (w 0x33de13a826f057a 0x200c67fc4b11015 0x34ce26287fd1a3f 0x2b9c13a8155171d)) (q (w 0x209269ac62d0042 0x1ddc37e89851296 0x106c3234d3799e2 0x1eec41487d102d6) (w 0x2e6440d46479a6e 0x13546998d350c8e 0xdec18f85150a36 0x1112323c0af06d2)))))))) (q (q (q (q (q (q (q (w 0x34ce68d8b999a42 0x55437b4d358732 0xac469cc2731a6f 0x136c26c88e09a77) (w 0x33a269ec61d0c2a 0x1fac40387c30a8e 0x191c69e8d3506d2 0x191e40580af035a)) (q (w 0x17da69acc290f81 0x191e32380af0c2e 0x2c9269ecae704e9 0x1f0a69fc5d7056e) (w 0xb46604d41899a 0xd7e5738c9b06be 0x33064068d410fd5 0xa7419589a110d5))) (q (q (w 0x1e343df81850ae6 0xcae26687cd0f4a 0x15cc43582971341 0x1f443f38a51030a) (w 0x30cc3fc884b0f76 0x34f40aa8178899b 0xdec010831f0c5a 0x3302316c0af0a36)) (q (w 0x2bc28d85150c8e 0xcac69a462d8c5a 0x34ca195cc33099a 0x1e36057862d08e6) (w 0x2c44435c16116ed 0x34d24d0c4731a7e 0xc44d084cd1a82 0x11140d684c70986)))) (q (q (q (w 0x2034316839508e6 0x191c057851b0f1a 0x34588832a899b 0x175c26184c70062) (w 0x1b4033810709f6 0x191c0d6880d099a 0xe543168473088a 0x14543c680af0a36)) (q (w 0xe645cc432b815e 0x18b4222835f0c5a 0x191c1958cc90732 0x1112195c0af0a36) (w 0xbc27244cd95ce 0x2bc28a832a89cb 0x146c5738d388657 0xc5c1f085f70bae))) (q (q (w 0x18b619580af0bfe 0x13a427f812d16ed 0x7a43ea478d9a22 0x1f0c01389a18f52) (w 0x146c57383ff0f1a 0x28241bd84451a36 0x17542eb86250c5a 0xcac2f385f70bfe)) (q (w 0x6b41b480af0c8e 0xcae44e8850815f 0x32bc2b3c567100d 0xbe41158ac715ae) (w 0x74c0c782ef0452 0x33642cb84c30062 0x1474262800d09fe 0x131c5fd8bbf06d2))))) (q (q (q (q (w 0x18b605781ad063e 0x282c323c2110cc1 0x33e42818a0f0aa6 0x242c44b88cd11f6) (w 0x1d843b3875f01ca 0x20243fe87ff0b96 0x1d92072c7ff0836 0x1e366878293055e)) (q (w 0x130c3c680e50ff9 0x1d542808159101a 0x131c3168519098a 0xc7c5df83690982) (w 0xf2c0578bfb035a 0x2b5c2b340e586f6 0xbbc115832b05f2 0xc40e9818f0452))) (q (q (w 0x298c55e84d3195e 0x5cc66c87570b2e 0xda428e800d09fe 0x2fec0d6831f177e) (w 0x33f2115c0e5015e 0x3427f84d909b6 0x2bc18f8bbf0456 0x167c2df432b835a)) (q (w 0x2fec685802d0056 0xdec006802109fe 0x25c43ba4567977e 0xbe4402880b0b3f) (w 0x134c01881d305de 0x13fc1958567157a 0x3941158519001a 0x6b418f8bbf06d2)))) (q (q (q (w 0x3960578bfb072a 0x33da115c4b11029 0x202a195c2ef02a6 0x140c44887790ede) (w 0x13fc19582f919b2 0x7c0728515001a 0x2efc5fd836906f6 0x39605781ad063e)) (q (w 0x8c17781cf0019 0x1a40388379061e 0x39405781ad088a 0xc7e2a0880481cb) (w 0xbda072c39901c9 0x34043dd432b83ae 0x1f4c0f487e88acf 0x15bc3a341e98f7a))) (q (q (w 0x5ac14d45bf92ea 0x210c3e587b50fc2 0x18b65528ce28537 0x167c4274747815e) (w 0x6c414a88931086 0xde401181710466 0x63c06e83690cf2 0xc40e982ef05f2)) (q (w 0x5c619380e109b2 0x1db44948b9f0f35 0x17343b088d311ee 0x1f9449088268cf3) (w 0x334405f86791032 0x1dc6928c9f10ae 0xc4c011813f06f2 0x74c17782f902e2)))))) (q (q (q (q (q (w 0x135426c84c50062 0xda428e8399073a 0x1d1c00380e5035a 0x2bc19380dd01c2) (w 0x312c2cf829a82e3 0xc8c11a8229032a 0x16440e982ef05f2 0x37416583691112)) (q (w 0x322c018429b864e 0x3940d684d90536 0x2bc19380e10e8e 0x8dc114429b82e2) (w 0xc42c881d3031e 0x3840b8829b09b2 0x1d1c05781ad064e 0xa6e56b860482e3))) (q (q (w 0xc9e423859f10a5 0x8a233cc0dd0645 0x34242e54747831e 0x5c440688090eaf) (w 0x1db624c893a82e3 0x2bc0d684ff19c6 0x23920b8c1710f1b 0x1cbe3978243052e)) (q (w 0x2a94671815b05dd 0x21463c680af035a 0x32fa42bc51502e1 0x1e0c39588ed0ede) (w 0xc9c56b86050f0a 0x1e3417c836910ae 0x18744fb432790a2 0x312c597876e90af)))) (q (q (q (w 0x146c2228b9b184a 0x336417c83690732 0xe64522837a8733 0xc40ac88570596) (w 0x6b4316832709b2 0x2af45df817101ca 0x1e34552849b01ba 0x1f82193c0af10a2)) (q (w 0x2b44287827f0a7a 0x266c334850311ee 0x1e1439586fd0e12 0x1ff43ff841b0c0a) (w 0x146c06181e915ae 0x28c1bc8077073a 0x8c2f382cb06d2 0x146c12040778626))) (q (q (w 0x1dc26980310452 0x340ac85970516 0x185c2ea85d70c46 0xbac19383130bee) (w 0x2efc24d8abd01ba 0x2bc07281ad154a 0x1de428878d02e2 0x2be3eb829f0f55)) (q (w 0x2432072c1930451 0x5c6402880d0afa 0x6b62ff837718bd 0x20320f4c8e71a4d) (w 0x16643ce42418536 0xbae40b88250fc6 0xc2115c22b106d 0x2ee2193c4c3098e))))) (q (q (q (q (w 0xd8403b439988f6 0x165e2be89c080ef 0x1e740b582a30d05 0x1edc42587f50f9a) (w 0x18b61878cf68bab 0x1a0e3d789a30fb5 0x76a3c6ca4b1019 0x214617882f5043e)) (q (w 0x57c12381810cb9 0x197c35382308cbb 0x11245ca84408d4f 0xbdc1148c8c9127) (w 0xa1e0c28286913b 0x2ca418680e30f71 0x225c44047b9803a 0x23de56b860691cb))) (q (q (w 0xb7617f824505b9 0x32490c0710891 0x11e442e4929811e 0x24ee50687ea90bb) (w 0x2c3a4b8c0690891 0x9924e0c44908f2 0x196c02d8b0911b2 0xa942aa873d0e7e)) (q (w 0x1cf61f480768aab 0x1cfe48588ed17c5 0x23661b785510a05 0xc0c083830a21) (w 0x12ec5a585ec941f 0x29464328655148b 0x276c5788c550bd9 0xcd2531c9690962)))) (q (q (q (w 0xa459a86d304a2 0x46c01f845104fa 0xa656887290836 0x1da13ec1f317f9) (w 0x110219ac369134e 0x45427946d388e2 0x195437a8865081a 0x12d45e149a78036)) (q (w 0x2c261838bd4958f 0x2ad2597c3c107d5 0x2dd431e4b4b8c4e 0xdb43718a0f1586) (w 0x141c32a86530cae 0x225c476816b1612 0x242c46c8af90ece 0x2d8428146e38ec2))) (q (q (w 0x283e476890b0aa2 0x140a5b0c4fd0019 0xdbc11e8b7587ba 0x1614287423d9036) (w 0xc3c62941838306 0x182401487fe972b 0x1d7c38288cd1246 0x17343b388970306)) (q (w 0x22a5ccc4c10ffa 0x1b64331803f0ce6 0x1ffc568841b0236 0x1ff449186090982) (w 0x225c46687050306 0x172c3b087670ebe 0x22e5cc829f0552 0x200c50786e314c5))))))) (q (q (q (q (q (q (w 0x1c8c47689051016 0x233430480290ed2 0x1d8448685850b06 0xa62e6875f0e0a) (w 0xa214fc4bb1299 0x298c40140298116 0x1c8c4768905141e 0x1d7c46687610ed2)) (q (w 0xa4152808b1016 0xdb42aa40298b96 0x159c49b8c510a0e 0x26e454b45558fa2) (w 0x60c49189a68acf 0x233439189db15f2 0x24144858a0f112e 0x1d843b3875f0ed2))) (q (q (w 0xa440d88130b96 0xa63d5808b0b42 0x328a045c3170bfd 0xfaa339cc53146a) (w 0x140a371c3c1082a 0x1bbc206836f07ae 0x13bc27681150cbe 0x299413487c287af)) (q (w 0x5a40f88507086e 0x12cc04589a70daa 0x168440183d7095e 0x1b8a0b4c9230aae) (w 0x1c8c0b442698aae 0x1d843b4890b0d5a 0x233430285850b96 0x1ff413485cb0ebe)))) (q (q (q (w 0x10de1f7850c82d3 0x2d2c2ab807702d1 0x8c18a85fe82d3 0x269c01381df0f52) (w 0xf5c25784b30116 0x1ecc30289230b0a 0x1da448588cd0e46 0x1eb42e587610ebe)) (q (w 0x9a42d08b4b02d2 0x1d5c014855700ee 0x18e031800c8053 0xf0420a837907d5) (w 0x1dc36941698ab2 0x200c2b387ea84d3 0x202c5ca8a0f15f2 0x23344918609064a))) (q (q (w 0x1d843af890b11da 0x2b344d345678b96 0x1f0c4058a2f157e 0x23b446687231006) (w 0x1da42c185851216 0x2acc68e87610ebe 0x9a42b3c7ab0ace 0x16843ab802902d2)) (q (w 0x1bbe083844484d3 0x33123d4c47109f6 0x159a4a6c92100e2 0x16c42d98a370f52) (w 0xa40b485a104d2 0xc4c46142698eae 0x1124313810b0046 0x2ad403b85ff0116))))) (q (q (q (q (w 0xa40b482690aae 0x21844b440298eae 0x2022134caf90aa6 0x10344bd40298052) (w 0xe04286440d90ca 0x1bd420645678b06 0xc2206c01b0caa 0x1ea626b86f583aa)) (q (w 0x25a607184d305ee 0x8e40e881770409 0x310c011497b861a 0x298e19282f6934f) (w 0x194a55fc4b10ff9 0x156c4bd4b4b959a 0x15144308acc8ab7 0xa628c802890c3))) (q (q (w 0x2d824bdc1930061 0x9143e44b99977e 0x9143e34b9f8fe2 0x97c37d4bc38fde) (w 0x2f56003807484bf 0x242c35688330db1 0x5ac15288e31067 0x41464d844897c7)) (q (w 0x2ad42fb856313ca 0x72c1774bfd8bf6 0x312e122864c9887 0x1cca62fc21f05e1) (w 0x5ac14b8aa31066 0xa44064aa38486 0x32360278bd28053 0x328e2fd85b10bfd)))) (q (q (q (w 0x1b6412982510c69 0x18d2657c36d0862 0xd6a233cac308ce 0x1b9c65786350eea) (w 0x242c46c84bb0ca6 0xd6e36c825104a6 0x17a5dcc4791771 0x83c16e4caf8076)) (q (w 0x5940f1803b03b2 0x91417f88b304c6 0x22ce4f285f6841f 0x32fe412819f1051) (w 0x330640b819f1035 0x41e083810904e1 0x2a7a662c0291711 0x172c664c75f119a))) (q (q (w 0x1c41ca8b2499c7 0x11c457284450882 0x12fe38c84be99f3 0x203238cc19f1071) (w 0x135c4894cc5998a 0x33f66068aa709a6 0xc4418b88a31a25 0x25742fb85fb0696)) (q (w 0x130466280290c62 0x34262098b2e9a03 0x17fc4ae83170bea 0x9ba685c86d00ee) (w 0x343e2ff853b17ce 0xefe1de83bf0715 0x14ec5f38ae71805 0x11fc1d183bf07d6)))))) (q (q (q (q (q (w 0xc5c20983110026 0xae468783170e7a 0x269c10f8326877f 0x19ce00f801d0ce6) (w 0x21dc18c832903e9 0x7c045853b0ce6 0x172c3b0890b1a16 0xa428e8cc5077e)) (q (w 0x1d7c4668d051a02 0x1d9c66a41f58b96 0x5dc19a83291122 0xde468585f50ad2) (w 0x1114369807100ee 0x7d42388ae519f2 0x7d666280290a3a 0xc663af88cd1275))) (q (q (w 0x7d4318895d0ead 0x269a0faccc50052 0x2022194c0dd1476 0x1cec5d641f583ea) (w 0x17321dfc3ad0f06 0xc6614a82b30632 0x19ce2b983351221 0x19ca39eccc90b99)) (q (w 0x1d3444b85a7080a 0x15cc3b087671216 0x11fc28e80130b96 0x17fc339c53b0052) (w 0x24466628029100e 0x79c10583d3045d 0x140c2d485a7122e 0x1d9c485874d112e)))) (q (q (q (w 0x15cc2e589450ec2 0x201c014851d033a 0x17f429d886d01da 0x331401489110c62) (w 0x17f60148806845f 0x5fc0d882b31275 0x1d7c44b88cd122e 0x15cc0fd81ff0ece)) (q (w 0xc6406341b18b96 0x6c418d813b0216 0x1dc6848c610ae6 0x147400981f5198a) (w 0xa423f85fd045e 0xc62063c5fd0ce6 0x17dc66241b18ae6 0x31e01480c70c62))) (q (q (w 0x16a448b81b11429 0x4c3b3874d112e 0x14745f385cb0ae6 0x31c29d88830052) (w 0x2024662822f0bfa 0x6c623c8440818f 0x31c117cad71355 0x25d2063c8090052)) (q (w 0x2a6a18cc75f119a 0x1e1430545fd94ee 0x2b4406a87090232 0x190404380450d02) (w 0x242c282816d0776 0xdbc121841b0bfa 0x3560e88bc8808b 0x1e4a305cb4d0ff9))))) (q (q (q (q (w 0x12bc21f4673854e 0xbf431e83bb0cae 0x107c210816502da 0x217c41988b711a6) (w 0xa9c02c82450ec2 0x20e440b87f512ae 0x182a20fc7cd0f3a 0x1e4c3e187eb048a)) (q (w 0x1b4c2ff82f918c2 0x342465844219962 0x7d406380770842 0x2432210c029198a) (w 0x172a21fc79d054e 0xc663e687cb0632 0x173221fcad7087d 0x28a421f460b8ce6))) (q (q (w 0xa421083190c16 0x2b1218cc0c703ea 0x12fc361442187de 0x205c1b783bb0036) (w 0x141428186d302da 0x1d8448588d3066a 0x121c3ce82a70b9a 0x108221fc4eb0bce)) (q (w 0x169c48c816d07a6 0x1d3444b85050a06 0x15cc3b087671216 0x13ac21f85cb0843) (w 0x14ec43680ed0f86 0x33140fa80c70632 0x1b3c185443f8052 0xeec165865b160e)))) (q (q (q (w 0x179c40b841f06de 0x1ab4153886d01da 0x25140b689570ec2 0x2c52185c53b0f3a) (w 0x1fd453b8609084e 0x159c27485310d66 0x209459f849b12ca 0x11240f28b0f0216)) (q (w 0x59419a85030616 0x242c44b88cd0e0a 0x1d843b3875f128a 0x21b43e1879d12ae) (w 0x7d406383190a76 0x31e21f8029198a 0xe0c0c680530089 0x1b9434a863d06e2))) (q (q (w 0x196c32b83530dbe 0x5b410584070036 0x1a6448c891702ca 0x141428185a90b4e) (w 0x1084485874d112e 0x172c2b987610ece 0x21b407687c3018e 0xc6429d819d090e)) (q (w 0xa428e8cc503ea 0x31e5878c9a808b 0x8ba0fac4450882 0xa64048029008a) (w 0x140a022c41b0bf9 0x17ea117c5050776 0x29e41c1430b9106 0xf8c57384488633)))))))))) (q (q (q (q (w 0x17dc188831707d2 0xa4406441f8bf6 0x108602983ba8053 0x2b4221fc5a309d9) (w 0x82c2d444bf94f6 0x225c3a685770a1e 0x14c60368bf88417 0x322d1c4c50051)) (q (w 0x21ec3d545fd80c2 0xc94305c7d70fd6 0x1a5624283a28ce7 0x257234cc3c11891) (w 0x3545b046cf8c32 0x1b8c01184ff061a 0x16d430a46d380ee 0x8c1e08b2f05da))) (q (q (w 0x2c4a372c0770b12 0xd0417681d719f6 0x3745ca89a716ca 0x1624369801f003a) (w 0xd6c2ce42ed8052 0xd4568435b8836 0x202c1ad880315f6 0xa5415787ff0c16)) (q (w 0x135400680610dee 0x234c12a848709fa 0x1c8c3af87050ec2 0x168c36785cb0ed2) (w 0x13fc0ef82ed0052 0x1ff403b86e30046 0x13f42fe8272806b 0x18627f81770572)))) (q (w 0xc841e08ae719cd 0x1b3c01a80610046 0x1a5201ac2ed0052 0x185426a8a4f0b6a) (w 0x618052 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(7,89470250784577599108833304),(13,224855228514332),(19,1144037462735388731),(20,139654621634779),(26,337600155766174545054606807859830388367481),(30,1270046982970499095),(34,4685968438515697410101),(42,93091900048575592447320089),(48,2765620476368768284931439927803564351504449672),(49,959373384130699413),(59,129758010237125),(69,139104060276917),(77,1148536114761744543),(80,117659959230615),(85,12654718649889257062408),(87,100066833408057),(89,117111142949015),(91,614076899398386931573699428514),(99,8634062623128440471701),(101,27505866598602031528951835),(103,118211795656857),(106,8670956106328527184019),(114,71938096854073946102120617),(131,101167217778845),(138,210015244001311),(143,67707815720607179921850504),(153,1585320401322631193),(155,109413622022295),(158,103914654646424),(167,15384809760547429187619),(176,106663500767381),(179,22971509232241996432949276),(180,1085496717511139533),(183,13208922722241730052134),(184,139653681193016),(190,103915929772194),(193,196821104582697),(204,7969961822627082551445),(207,8523849841),(208,229254282010674),(210,188022327517254),(213,52174369245524134358627785200623632402),(214,76473265913203121821540508),(216,14295793817),(236,6369414459848786694579663816376346),(240,1342104578082299938),(241,1342130966160039973),(242,14430150852),(244,6863004037123065208978),(245,487343506080382692734945417187550313021458),(250,8634062633576015757464),(260,1121489226686472342),(261,233653805088815),(262,12617998495),(263,234990832460128114097232683206361936414370418443780124),(264,210030746918959),(274,131405465313438),(277,8634085149369223168093),(278,231461559689266),(279,13134568215973757943826),(286,107603696221725515723014221),(288,210023768522986),(303,36573142359167619555549221),(308,563003285439881257),(318,11476992165),(323,11437260579666835873814),(328,7010591510958125162646),(333,210022828949631),(335,1711436583582261277),(336,100063678767129),(341,29017651170518961221894172),(360,10330460438842279403528),(366,11585118262331840045098),(368,777464126407284140666438107162),(370,37783101309035419548426281),(373,594275904210571140567858118709),(374,614091105974102074568885100725),(388,2804179850670448672796),(389,1153060608734486715),(391,112162871140533),(395,139101912670389),(396,3173191300486070026258),(398,138551150198964),(399,15704498285),(403,15101288622),(404,586854611093765351191451369629),(405,1058450378587398298),(410,195728707903685),(411,628946082221575640529874427962),(420,94905288791508336031121434),(421,131957302050973),(430,117661570228421),(431,1053962722549907605),(434,14362984647),(437,572004986935435334),(455,226511610380409),(460,136903493329049),(477,3136257270044453732370),(479,1724990265297322091),(490,193520556679200),(491,63477858208096808110015762613158920238),(495,131956429430987),(504,210015244394575),(508,8560118005444689322021),(510,119860459299015),(518,7139685508373517074440129433796633),(527,1153060607526346933),(528,3136257270044453732373),(534,14757800630218742456355),(538,508965587268452402),(539,196819964010575),(543,12987016795679628206172),(556,115465033918148490453106719),(563,15238762551872810606626),(564,1013428126947401881),(594,1531273906789957709),(606,136905372663992),(607,58492968678424516003266866959299608600),(612,15101255854),(614,986407079945781434),(623,17114521774),(624,139653010899158),(626,139653010866351),(635,1144031967324389459),(649,1612358492768223270),(664,14295474329),(666,1076489516310028442),(674,195720250826797),(679,1711436585461309485),(682,266418963156235882823342284178515738294244183518887977),(685,8892389092256921264297),(688,1139543212782231733),(689,139104396091548),(690,138554573168874),(691,196821104910415),(701,1720444884227678255),(709,132507192090782),(710,72846488553457668425375913),(715,69827377848412),(716,3210116307782828728345),(718,9298167936026860560442),(719,68726657941564),(721,136355080052955),(726,67707815720608279433494664),(727,77078319276470424458494142),(735,572019282331656240),(736,77380144857964063808143528),(739,28991701042),(746,623994322212008072021699067996),(768,16711852180),(773,6863008542919232045112),(789,873787398487720084),(790,616558220159672806966648078482),(794,213859441066002),(795,98964435607611),(796,216058464321554),(797,1008926177526521949),(798,218257487577106),(799,222655534088210),(800,220457182003228),(801,66527701696548),(802,8523702310),(803,945894393560710356611623010332),(804,544983389372350486),(805,819742003801809045),(806,27716632626),(808,3252489),(809,213310356422684),(810,216059135492124),(811,217708402933788),(812,9187446923243293974664),(813,222656205258780),(814,1860015785981059107),(815,213860246470686),(816,2878034374362090684444),(817,217708537167902),(818,15975105570906134839331),(819,28454830130),(820,28253503538),(821,130306423758996),(822,3252501),(824,3186967),(825,7047494005754573037624),(826,23576045938027306682605586),(827,3514649),(828,76170407160909068781322395),(829,14351828114618972332050),(830,3219739),(831,222854595620511116751668420626),(833,13208832627163129561174),(834,77380661222659848177696918),(835,1711436585461309493),(836,28723265586),(837,3514711),(838,4612172441275964235802),(839,106663500800151),(840,3350821),(844,5192928280801351725921216281133228),(845,3481897),(846,986392784549527699),(847,3186987),(848,3219755),(851,4132421980222996709406),(854,3416373),(855,3449141),(856,140204444623061),(857,103366643761311),(858,3547445),(859,2924855),(861,3449143),(864,3210116308882407481394),(865,1531274456545533971),(866,119855156830301),(867,3416379),(868,3383643),(869,1711436585058967637),(870,4575134837390646280220),(871,1148557009375551669),(872,563016481123041336),(874,195720317870121),(875,3416411),(876,27985068082),(878,3252549),(880,3187015),(881,8892393622247378100420),(882,5172611207365405887835937504067740),(883,3187019),(884,3219787),(887,118761551306909),(890,1058459174680486046),(891,828761848514101396),(893,544982289659494420),(894,3449173),(896,544986138151632964),(897,9445872513348911407290),(898,3383639),(900,3449175),(902,11363757331797856657449),(903,1080956277935153192),(904,93694961127440391994794022),(905,1032550203062235828234526015529),(907,25569148978),(908,1080987064395079776),(909,37782916629923850497703956),(913,3514721),(914,4612194957624632320041),(916,544983389372350514),(917,3449189),(918,1153058408301502617),(919,13171222995747935125524),(920,66527835914278),(922,25636626545),(923,69826370912318),(924,3383659),(925,3416427),(926,131949919150136),(927,1878102211830980715),(928,3187055),(930,968378385838825619),(931,71938096822548198619160739),(934,3481969),(935,69826572238910),(936,227054654545975),(937,15772172434),(938,1925266),(939,15704514681),(940,103366442524835),(941,1053965465691218016),(942,7969952820925654655112),(945,563016481458847800),(946,117657945956498),(950,1058466322579964091),(951,1711499815500619836),(953,57430876279659116683427878),(954,195721459228740),(958,1715922041670615114),(959,25703579684),(960,102265051635858),(966,139650191056955),(980,8670956121173209342123),(988,542281817286041157509485797540),(1021,819747494782476325),(1032,188022595969094),(1049,15384967394231975297060),(1064,8633923006041897058458),(1066,112161730027669),(1067,1148554810351902895),(1068,100067638714425),(1069,846776796510625849),(1070,117111143178393),(1071,66525956866098),(1072,68726657818669),(1073,114856217815451453128179771),(1074,215509513912350),(1075,2877989338365145890834),(1076,2877989343313283760146),(1077,7158165463547331756181),(1078,139104127639708),(1079,4132435506966810705950),(1080,2761035),(1081,145690391314460),(1082,2809977),(1083,23892107372),(1084,3383607),(1086,140204713017569),(1087,2804202360970796040210),(1088,196820165550118),(1089,1139541013624758459),(1090,3394592769463074332697),(1091,140202430808222),(1092,17114554542),(1093,414379000178327572),(1094,11437260579666835947561),(1095,93694961032856553415655449),(1096,3481957),(1097,959374484850311314),(1098,1531305793096949842),(1099,3481959),(1100,2941239),(1101,3210084785883971903511),(1102,589325654989379256912983703718),(1103,3088741),(1104,140201558532283),(1105,140754468577483),(1106,130306826412186),(1107,1630371791967707210),(1108,1630365194897940522),(1109,118761551470739),(1110,1148554809278136473),(1111,3383655),(1112,315282214042804244),(1113,1153060609002545301),(1114,1121496924677259414),(1115,4464382312605236477972),(1116,118211795796118),(1117,188022327492687),(1118,188022595969103),(1119,69826169684018),(1120,196819963682851),(1121,1144037463138140328),(1122,8121073734),(1123,4612100394677042585650),(1124,8120729636),(1125,1711436584387829820),(1126,3383679),(1127,69827109044280),(1128,1121523865061073065),(1129,3416405),(1130,76169189234391357053116441),(1131,14020088499305101877301),(1132,195721459048525),(1133,22884794418),(1134,824258248953872534),(1135,25703686200),(1136,1148550412171329694),(1137,27918278712),(1138,233653805080614),(1139,851282594758877330),(1140,495441042678890537),(1141,27918327915),(1142,3416445),(1143,3121529),(1144,563016480049299512),(1145,118761551667395),(1146,1121500773102297238),(1147,1720507014755377214),(1148,1139515171880214682),(1149,1860056470931521615),(1150,195721459277860),(1151,17181941821),(1152,139650796011694),(1153,136903694655657),(1154,3449209),(1155,14497259725),(1156,140754200436952),(1157,3416421),(1158,69827109437496),(1159,1153058408301519029),(1161,113262516822174),(1162,1148521271623344282),(1163,196821105123366),(1164,196821105123398),(1165,37782916796574081288208404),(1166,14056855883913907314713),(1167,139650796044455),(1168,117111143178397),(1169,25636626511),(1170,1121523865061089461),(1171,1711436585461620821),(1172,873798943896707223),(1173,1558296054712688666),(1174,11585118262331840045082),(1175,27505239355246035083657239),(1176,15532572889063620878361),(1177,2877975834164675854366),(1178,60480387858500),(1179,195720317935657),(1180,210564866080828),(1182,210015244214327),(1183,8523817022),(1184,3121273),(1185,9445818463007429755055),(1186,8121057316),(1187,968391031162069145),(1188,104576031414278396456689707),(1189,68727060791364),(1190,128107400306845),(1191,1697907642758479892),(1192,208915598762076),(1193,8121057348),(1194,12544200348022960726041),(1196,11363460092572981239833),(1197,195720653922372),(1198,140754468823221),(1199,208915598762044),(1200,195720251088973),(1201,1630365194763722826),(1202,188022327386179),(1203,14295400517),(1204,8670956121172135600275),(1205,139104396083425),(1206,196821105074214),(1207,1121499673590669476),(1208,117111143178387),(1209,25569361956),(1210,210015244656747),(1211,27649736740),(1212,140204713058540),(1213,927842139895029918),(1214,1531274456680013844),(1215,1153058409979224233),(1216,1121496923871953046),(1217,14020507397294648033377),(1218,1531274456680013892),(1219,11364045560524539576356),(1220,1540278906819895321),(1221,4464364296557258154004),(1222,208919893876828),(1223,391858251517845529),(1224,1917075),(1225,196819963797539),(1226,1585320401322614805),(1227,65289927183393321821347976),(1228,4464548965035050205204),(1229,3449191),(1230,3137895),(1231,3137847),(1232,56221765983595998583668789),(1233,196819963797545),(1234,93090424309049696622772249),(1236,28186763374),(1238,126038486647562444502089764),(1239,9150544428997608276117),(1240,959370086870974611),(1241,1067457028019355804),(1242,1080992565509873716),(1243,11363464596172608782377),(1244,1711436584387567645),(1245,563003285909766176),(1246,8523817073),(1247,563016481123303480),(1248,977398230282567835),(1249,572025879535648860),(1250,1711436584052023349),(1251,188026622500934),(1252,74960116246193741512245396),(1253,1603400228895096940),(1254,1711436585461702748),(1255,571989592027619350),(1256,2877899259225504448536),(1257,60478978670662),(1258,616551570440466621900990505114),(1259,1603343596931948585),(1260,15532978199284242858006),(1261,230905831235613),(1262,7822248249101095469207),(1263,195720653414436),(1264,11363464597822077575204),(1265,47834259308594),(1266,1139543212782231701),(1267,3984766966688788135977),(1268,140202162634926),(1269,136903627808916),(1270,102266795630643),(1271,9445881514499979534494),(1272,140754200436951),(1273,140202162372766),(1274,77380661380308926557708457),(1275,1153061708514156719),(1276,140204444623063),(1277,954867035053138066),(1278,524942193923181557990164701330),(1279,1148554810352271576),(1280,139650796044462),(1281,15033704604),(1282,616564567758226169800363810965),(1283,1049457474862760073),(1284,112712626946228),(1285,210015244181535),(1286,1720475121737383995),(1287,27985420365),(1288,981901272838471763),(1289,972886380290646085),(1291,118761685803158),(1292,1058450378654703779),(1293,25636626539),(1294,1711436585126076507),(1295,140754199847065),(1296,855787295844130979),(1297,16107167869),(1298,1058450378654703791),(1299,11363613216609780801565),(1301,11437481256048577101871),(1302,1711436584051974173),(1303,1711436584387518493),(1304,8744810636617775857818),(1305,15385147538217070002205),(1306,1139539911093215405),(1307,132507057873052),(1308,1067456477927940244),(1310,9187451419146339950740),(1311,11437373172956055117849),(1312,8560262142083242205337),(1313,1135039063197163588),(1314,14021056788617881100317),(1315,8633891473697612832933),(1316,210018935758907),(1317,100064081469499),(1318,210019204644991),(1319,14362927298),(1320,63145226128560052625094479424172425246),(1321,819747501359702073),(1322,1540278906014588953),(1323,8892402629996254372016),(1324,139104395993276),(1325,972895727884877970),(1326,127557846032520),(1327,8781713157803979694253),(1328,11437260581316170539046),(1329,102815746965567),(1330,98967321780281),(1331,188022595969046),(1332,7017939052736485233372188291481618),(1333,11363739317399145783337),(1334,572002236612665394),(1335,13134590733973505613865),(1336,25300713522),(1337,1531274456545771597),(1338,1531277205324841037),(1339,229253677801525),(1342,1558296054712672282),(1343,1274554981986754578),(1344,69292946092181662247332874662478839826),(1345,1769967986112372780),(1346,140754199961753),(1347,152287461081116),(1348,25302122558),(1349,1153058408301519001),(1350,1153058408100192409),(1351,4132435506966810689564),(1352,1153058408301518872),(1353,12986944727634592063509),(1354,12765583798204147130397),(1355,38386272807148185243189276),(1356,16107167855),(1358,11437553315291949621270),(1359,25637552255),(1360,27506124907062259125338139),(1361,4685954926615290355753),(1362,15705137349),(1363,968378385838825625),(1364,107598382784731776127565842),(1365,229254281846834),(1366,126038486647562444502089769),(1367,1153058409375523029),(1368,210015244214303),(1369,206720266993785),(1370,140754468872427),(1371,218259165700130),(1372,126039962567232326361038884),(1373,229262402215986),(1374,14698496159),(1375,116556621946973),(1376,140754200223928),(1377,213860716535842),(1379,208915598680141),(1380,986399381149384853),(1381,1657386792662081613),(1382,208915598319661),(1383,231453036814386),(1384,188022327517206),(1385,9187523502032366895240),(1386,11274723365),(1387,131957099847791),(1388,27918327870),(1389,1697919189308506192),(1390,59379131236388),(1391,6896259451301740873991538648252436),(1392,572017629976780841),(1393,14698602670),(1394,123709353795737),(1395,120410080755861),(1396,216059739791394),(1397,1053965466630742112),(1398,27717001278),(1399,208915598368813),(1400,7748821409414953153042148835680284),(1401,7859159740101682217107),(1402,4169446090902021226537),(1403,69826572542020),(1404,195721458720809),(1405,1585320401322893343),(1406,7748752016769568865132611423666200),(1407,12544222867120810532893),(1408,1765480878152605755),(1409,14497259589),(1410,196271215050812),(1412,1711436583582212125),(1413,139103993036956),(1414,767561210961707746907247755289),(1415,98966449619093),(1416,855785096552505507),(1419,100065961246871),(1420,1121500773102297254),(1421,16711852053),(1422,229253677752355),(1423,59379131383858),(1424,178126521458757),(1425,1148521271623344298),(1426,9445746394416664510616),(1427,195727567003756),(1428,104466155413658),(1429,20871528498),(1430,28253716548),(1432,1153054010859258016),(1433,9445872513348911407301),(1434,3210053249690054672402),(1435,959370087072440473),(1436,1121513417821560985),(1437,195720317935661),(1438,123709488275604),(1439,14698537114),(1440,3136257265096450080786),(1441,102762089260012943863881765),(1442,136903694680233),(1443,66527701671977),(1444,68727597793340),(1445,14316384837781590286364),(1447,4169446090902155444265),(1448,1540278906819895327),(1449,68727597662268),(1450,12175256455500821782597),(1451,12175351037690066329669),(1452,563016481055932472),(1453,1711436585125978189),(1454,945890769034245210116815806546),(1455,93696436745360302324047897),(1456,15771910290),(1457,1787975785941057554),(1458,1148547110146531482),(1459,1144045709810909342),(1460,1058450378587496602),(1461,1531292598890307604),(1462,1711436583985127484),(1463,1139513522209980564),(1464,1540278907021221913),(1465,229253879095315),(1466,195719311499332),(1467,828762948025729174),(1468,131954214576300),(1469,12544348973408069525572),(1470,1153061708312830135),(1471,1044943978355556433),(1472,195728774242372),(1473,231453036814358),(1474,1711436583984922653),(1475,117658147291287),(1476,16913399935),(1477,140754200436961),(1478,1387139475112747028),(1479,9187325324954648723604),(1480,2804202359321729925138),(1481,8120844338),(1482,8670956115124821647541),(1483,7896062248093343744146),(1484,1058466322512830626),(1485,851279295821291666),(1486,391858252256043061),(1487,1008908583192756275),(1488,140754468872379),(1489,136903627808964),(1490,8560226107788530876568),(1491,136901614280841),(1492,1067465274222354596),(1493,918837140670292132),(1494,1630365194897940554),(1495,1139515171880214698),(1496,1153058409375260841),(1497,1153058409979240617),(1498,23576045938032805247467550),(1499,8560262145382448480392),(1500,14295670937),(1501,8892402627796626964589),(1502,534854781291855223646099546248),(1503,120410080764051),(1504,14228750533),(1505,963872586918969395),(1506,14646948997100780822546),(1507,195721459228708),(1508,986391685037899923),(1509,140204712927420),(1510,66528037658660),(1511,1540278906819698713),(1512,855786744746107034),(1513,824258248618221716),(1514,954852741670437013),(1515,1540278906819960863),(1516,14094852773211485650975),(1517,11363464596172743024660),(1518,1747458785142210588),(1519,94569275646117),(1520,101167216959525),(1521,544982287713189929),(1522,878300893853974677),(1523,11073953900),(1524,23019012146),(1525,195720317820963),(1526,11437233557519181594646),(1527,7822248249101296885912),(1528,1540278906618568729),(1529,954862087989067925),(1530,959370086870974617),(1531,103912238424172),(1533,139104060137653),(1534,1153060609002791125),(1535,125731495293176623191605273),(1536,1711436585125765173),(1538,37782916625420250870333460),(1539,4612231013362437890104),(1540,64079857665652720261169304),(1541,810737553594581141),(1542,968374537346662553),(1543,1148520721666203814),(1544,1878051627987542084),(1545,229253677801527),(1546,140201558532279),(1547,8560262144282265665672),(1548,1153061708111470767),(1549,1135011022027194517),(1550,67707815720614327284383894),(1551,855785096552505513),(1552,16107151469),(1553,208923316428892),(1554,855784545655660693),(1555,4169446090902423920681),(1556,72542412185420669982818357),(1557,563009333223899186),(1558,4612172457770517962802),(1559,4612194978517433884722),(1560,8855446079359088042034),(1561,102266796671027),(1562,572017631319015474),(1563,1080962875139268660),(1564,11437553315291882373142),(1565,102266662002749),(1566,14130768971994099277909),(1567,10773146265616138952741),(1568,13577312605488510935119),(1569,855787295844196525),(1570,963877533245440151),(1571,114856808354489731648561244),(1573,227054654545973),(1574,15101239444),(1575,9335137999664885350570),(1576,13135468919956313620525),(1577,8670956115124821655739),(1578,4021732515179359797276),(1579,14295441555),(1580,139104395993275),(1581,74961259975859206752632996),(1582,140204713058491),(1583,846779546028302490),(1584,139101912670395),(1585,140754468872373),(1586,846777897163497635),(1587,100065759666233),(1588,136903493345449),(1589,136901614297225),(1590,140754199945369),(1591,77682376290325531360313508),(1592,9445881516148173267102),(1593,71939794188730202393526444),(1594,1148519072331587750),(1595,1878069771338784859),(1596,64079267288767121828520082),(1597,855784546662473897),(1598,72544109294885952004866184),(1599,113949228451416152755028004),(1600,113262516986039),(1601,1148531167496429742),(1602,1751936542487912466),(1603,855784546259771542),(1604,14497259715),(1605,1148557009375183023),(1606,824258248618221589),(1607,9445881496906249781398),(1608,8633932013241286017183),(1609,64684541936385620895318171),(1610,140204713058485),(1611,8560244127685068505224),(1612,64382531563124441716531250),(1613,128657558904986),(1614,1765453939111059511),(1615,117659959255191),(1616,102815747006615),(1617,139104396058812),(1618,123153691680853),(1619,1711491017931202668),(1620,114856586777384762794147946),(1621,1121499673456353444),(1622,9298212923640260730916),(1623,10182981076687983411221),(1625,13825990830),(1626,8080547705979137245346),(1627,1121499673456353443),(1628,69826169462825),(1629,1080981572541087827),(1630,534854176828936405283429826696),(1631,1135039061855035478),(1632,1135039061720817748),(1633,1878139599186640964),(1635,11073953860),(1637,25637666926),(1638,76775644991592916371964029),(1639,139651869827258),(1640,136351657132089),(1641,12214296627),(1642,206720401080441),(1643,206724830511256),(1644,138554573144173),(1645,139646097408056),(1646,1058452575395954836),(1647,1612350796186705961),(1648,986394983572717723),(1649,16107167865),(1650,1058464122952671383),(1651,846776247090618516),(1652,563009331613098037),(1653,968380584794800279),(1654,959373385405841557),(1655,932350138709885086),(1656,1711470125062791260),(1657,8707723493685574607012),(1658,208922913775708),(1659,75263454537274165730443410),(1661,986391134409572499),(1662,8080642279372020424857),(1663,138544975421525),(1665,207274855186524),(1666,25637503103),(1667,27717877887),(1670,128651384266808),(1674,8670942610373790417079),(1675,188022327492675),(1676,12483518613),(1677,8634062633576015896762),(1679,138553498247253),(1680,1058463023441027221),(1681,959373384130732181),(1682,64685132263725575039074459),(1684,114856808138313647308800092),(1685,972894630520987810),(1686,7859231816388424515733),(1687,9408902456310104449197),(1688,1148549312391266462),(1691,828761848514125972),(1693,1121496924677275796),(1696,1080962877890748475)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc41a18a530c15 0x136403084db064a 0x168c176807709fa 0x146400a80290b12) (w 0x17143894035806a 0x2b4422987ad0fb2 0x225c43c87050ffe 0x1d843b3875f00f6)) (q (w 0xa5408285cb009a 0x1bdc13a8bd3001a 0x5e4014806b09aa 0xd0c4e441df803a) (w 0x136c006803100ca 0xa40ef801500c2 0x162427f84d90a32 0x13f403b85a30052))) (q (q (w 0x2b443fe4035806a 0x1a6401140618ffe 0x2d941a0888680cb 0x156451b80dd172a) (w 0x1ec048806083bf 0x1c1400680db009a 0x18627e806b0ebe 0xdec1d184d90715)) (q (w 0x18400a848509fa 0x1852030c4d50b96 0x9dc14a82af0ce6 0xe8a13bc06b17ce) (w 0x9dc00a8485149e 0xdec40585eb05f2 0x14ec0ef80610016 0x23b42ac8a370b66)))) (q (q (q (w 0x16c426a85cb0ec2 0x1b3c2d18589006a 0x1d5201ac5190052 0x1d4a030c30f01aa) (w 0x25c457381df878a 0x1dc0b480610892 0x25340114061806a 0x18601a816900c2)) (q (w 0xd4030894d146d 0xf0c450876c806b 0x1862c481d10a72 0x73444442778052) (w 0xc7427f817b18de 0xc2176c02904ee 0x136430a84db19e6 0x13fc0bd831d05da))) (q (q (w 0x25e401482770b12 0x228430a42778052 0xbda190c4d905db 0x136c26c86110dea) (w 0x37426c82ed0052 0x9dc01485890dca 0x33c440542ed806a 0xd6e559876111da)) (q (w 0x1ca42a9820f0f89 0x23b431b85eb0db2 0x83e2ce86c70d5a 0x206c3dd823d0aa9) (w 0x1a8431c8251041e 0x161c1bf87430cfa 0x1674287851107ee 0x121c114817f06b6))))) (q (q (q (q (w 0x225c356890b0a3e 0x1d843ff82070ece 0xc429b8a651566 0x126c26d84d50c22) (w 0x180c01980db09b2 0x18842db875301da 0x8c27e85890b42 0xbb413b80770dc6)) (q (w 0x182a107c029006a 0x136c19280310686 0x162410784d90c2a 0xd41768a650052) (w 0x2222107c02912f2 0x1b9406e82f703aa 0x162419080610c22 0x146410740618052))) (q (q (w 0x8f60e68c6e841f 0x110c08684790281 0x8c13bc0db00ce 0xc40b4800d047a) (w 0x136c27f817b09fa 0x83c03b851909b2 0xd4030831d0c42 0x112211ec0290c32)) (q (w 0x33cc30a42ed80ce 0x1921adc31d0b12 0x13f4006835b04ee 0xc427f817b063a) (w 0x131426c80770a32 0xd4107823d09b6 0x8f45fe80610052 0x18dc2f54061841e)))) (q (q (q (w 0x23b4107c7eb00cb 0x172c405823d8ec2 0x1842ab853b006a 0xd44fb8888806b) (w 0xd601480610b62 0x8ac3fe86cb1005 0x23b4405806199ea 0x8f213bc5cb0ec2)) (q (w 0x10321adc5cb063e 0x200c3c981bf0afe 0x14a41ec81ed0606 0x1dd45e3895f114e) (w 0x6fe3f588050a82 0x1da4485873b0e46 0x2b9c2e583ad0ec2 0x33d41ad844910ba))) (q (q (w 0x16c403b86210b42 0x23b44058029006a 0xa430c85cb0ec2 0xa430c862104ee) (w 0xeb4573437b806a 0x2ee419a81bf0892 0x1cec3918cf506b6 0x1d843b4890b11da)) (q (w 0x6fe2e580350b42 0x202a19ac4270c71 0xd0c30a41bf837e 0x9da1c5c59106b7) (w 0xa42628035037e 0x25e42b08ca2837f 0x203c5f187ae84ef 0x1ca43fe4555848a)))))) (q (q (q (q (q (w 0x1f0c53282450aaa 0x13545fe82770fd6 0xa41bd81bf0a32 0x9de68185cc837f) (w 0x1932115c22b1089 0x14a213fc51104fe 0x6ec373852516ae 0x4040f682ef0ca6)) (q (w 0x15045e383d905f2 0xdee4a8877512be 0x23b439d88051016 0x172c2aac7611216) (w 0x121c30c86110ab3 0xd60df80350052 0x13640df88e10641 0xd6014803509b6))) (q (q (w 0x18520dfc33d18e1 0xd440443218b22 0x23b439d837a806b 0xcfc645437b9216) (w 0x1676656884a8ac3 0x20a43f3841b0ea1 0x1f8a2d1c7f91036 0x3122d8ccbb1826)) (q (w 0x166a2d9c1210256 0x2dd22dac02d0056 0x25543c745b787b2 0x11022fec7d90f7e) (w 0xb4677460b9382 0x1a561a585fe8ce7 0x20945d6856d1049 0x1b3e00f83c88d33)))) (q (q (q (w 0x1ff43e189a50f25 0x32ec62587cc8da7 0x1b962588c2c8dc7 0x2012210c05b0841) (w 0xda45d146f5914e 0x2ddc27e81608e27 0x1ca615884ff1a76 0x2a2a396c4810e59)) (q (w 0x334c61847438902 0x205c48d88388ea3 0x67c4064775904a 0x11f448747ad900e) (w 0x21ee0b086f68f8b 0x1102443c9710019 0x11dc22048a788e6 0x244603b844091c3))) (q (q (w 0x1eb4405491b8aca 0x1c9614b87249277 0x1eaa4a6c2450f85 0x188c6314957926e) (w 0x2a645258ae092f3 0x269640687d70f56 0x10e23e2c6250f89 0x2645bb49a791b6)) (q (w 0x91457a87aa9357 0x176e2ed83a29383 0x1ecc41b8aa30fbd 0x2726409883f0f92) (w 0x9c250ac41b0ffd 0x28a62e28895912a 0x11bc51dc2bf0bc5 0x124081807494f3))))) (q (q (q (q (w 0x2a2e53b878294f7 0x1c8c3c289b915e1 0x1ae435f86bb11da 0x1f5c3d5818514c2) (w 0x20fa35fca4b0962 0x1e1238cc83d0e32 0xa643c94a9b959e 0x2b1615885de9547)) (q (w 0x502567ccc11039 0x177a090c10d0242 0xafc2f24ae1857e 0x120c51e44818902) (w 0x2c1e6838770947b 0x1fac03289d90eed 0x2c4e23785e293b3 0x2dfa54dca9b0ffd))) (q (q (w 0x16c43c14b1586fa 0x11602287fe965f 0x2d363c98b710fad 0x15cc50687850e12) (w 0x143a506c7fd0ffe 0x16062c0818b8316 0x143a5abc57510c9 0x18d20c3c577030e)) (q (w 0x231a5b8c6531a2e 0x18d2463c2450962 0x19543298865030e 0x2d561e78b54830f) (w 0xd225bac25519a1 0xabc67e4349848a 0x2f8e1228c0496ff 0x324a5fcc02b1921)))) (q (q (q (w 0xe041b54c038056 0x28162418a0486d7 0x6aa194c3290045 0x189c63141ab8496) (w 0x304e27e8cdc980b 0x26aa5fcc12f17f1 0x152c59d49ab800e 0x30b602d843a9677)) (q (w 0x29d459d86551506 0x16c259843a9893 0x11fc20b8a4080b7 0x10941bf89e29483) (w 0x2854463880293c7 0x1062637c7eb0ffa 0x1b0c11743e787ce 0x145424189fe98e3))) (q (q (w 0x188c28b8ae093ff 0xd0c4c787d695c3 0xc43c9841b1916 0x136c26c880b0ffe) (w 0x324663787fd13fe 0x2ecc4068a9b1499 0x95440580270c46 0x1ff46378c91048a)) (q (w 0x146c5d84a9b8fd6 0x23fe47f85989763 0x2ec460c89c11009 0x201c01888ff0fae) (w 0x1ffc30b841b0f26 0x136454d87fd1016 0x143a648cc6f09b6 0x225c49b81a30b4a))))))) (q (q (q (q (q (q (w 0x1ae435e890b0d36 0x165430a832514c2 0xa540b58185100a 0x17843eb87ab1382) (w 0x106c2418a85143e 0x202c40380310c2e 0x136426d8c910ffe 0x169654d87fd18de)) (q (w 0x203440385730089 0x24de5458a9e808b 0x13a409681230411 0x120c009851b14ba) (w 0x1ff42d280449383 0xc82022c7eb1536 0x26243f443218c3a 0x264447345a58f46))) (q (q (w 0x105c4a14a8b8936 0x21324a1c6290a2a 0x14ec4a189370a8e 0x19343b880650062) (w 0x106c12282551016 0x130c26387fd0ffe 0x2cc249bc045098a 0x80c18d810908fa)) (q (w 0x18942fd82550bee 0xbac2b9860c9287 0x28f45d8880d0f1a 0x1b64393878312ae) (w 0x14ec50a82450c9a 0x42c4a186250ffa 0xbe412a831b0212 0x18942fb85fb0406)))) (q (q (q (w 0x1fac02284c5126e 0xbae06d810c808b 0xa42306c0451011 0x25841db42918566) (w 0x334c3344937975a 0x1ddc3ff841b1287 0x1864058061142b 0x285451ecca50bd1)) (q (w 0x1f9c12586c0942b 0x16ec29d8a151052 0x185419283470432 0x177c14a80610b12) (w 0xc82030c61d0a2a 0x18401882198686 0x1f0a030c4db09b2 0x186030832192f2))) (q (q (w 0x203452489430f09 0x1b063ff83478836 0x65c51e81a71775 0x2774383815111da) (w 0x14542f1848308a6 0xac43ff841b00f6 0x100c40588f51632 0x23d4096803107f6)) (q (w 0x139450087c30d82 0x202a030c0610642 0x263451441a78ea2 0x1c1c46988ed0db2) (w 0xd0c47a807b08a6 0xac420d84b10062 0xfee2a38a3c8643 0x266c63d872902dd))))) (q (q (q (q (w 0x2c640bf83fb0eee 0xc8401888390686 0x1ffc26d84d90f86 0x2112190c061034e) (w 0x1c2c44b88810e52 0x23d40bf807b08a6 0x106c1a18c7b1632 0x20a43e880311096)) (q (w 0x136403081a70642 0x226c44041a789b6 0xaec28d85de8643 0x1f5c613880487f7) (w 0x25741fd88070f56 0x1b063ff841b0f86 0x27ea3a8c6171761 0x31b469d85fb1322))) (q (q (w 0x1b043e1875112ba 0x69e03081a70c2e 0x1b064268b2f153d 0x1b044e08a0d1019) (w 0x18343fe8061034e 0x1840d389a48d83 0x1b06360860d0ffa 0x1d463d58cdf0fad)) (q (w 0x1e144a1ca9f1019 0x1ec20d84530e12 0x139450087c311ea 0x1b043ff8061034e) (w 0x20243f5860d0ffa 0x2c4427e887a80c3 0x66a0d3cc7b051a 0x66e0dc81b5042e)))) (q (q (q (w 0x2b120dcc24b14d9 0x131431483470a2a 0x131440642178ffa 0x85e3ff82171712) (w 0x228c4ae84c71515 0x85c31285fb062e 0x222210bc7eb0f86 0x1724030834790ae)) (q (w 0x1b0624184bc8c1b 0xcc4390872707ad 0xdac12186690c9a 0x85449986090836) (w 0xdac61e86090c0a 0xa4a1b5c41b0962 0x1c821ebc28d13aa 0x182457d811b1706))) (q (q (w 0x200c258836b187a 0x16842e480610596 0x1ffc306880d0ffa 0x2e8208dc7c31016) (w 0x18408d836b8c46 0x90c38b411b8b92 0x1bf402d822e8c1b 0x151c65387770e56)) (q (w 0x200c61888070492 0x1ffc3fe841b0236 0x146c51d47179016 0x2d924c6c48310f7) (w 0x1f0a4d2c75501c6 0x23fc3c947178e2e 0x185c5d88a1f0fae 0x2a144c88b9691ff)))))) (q (q (q (q (q (w 0x143c3a8817f067a 0x1eac4eb8727115e 0x201c402856d11fe 0xc2c08d87fd0ffe) (w 0x172403086170bee 0x1f5a38bc7c30e2e 0x1ec44d817f1302 0x1c244cd8ad1122e)) (q (w 0x4d609a84ee91ff 0xdfc1c088ff1351 0x203454c841b13a6 0x46c40387fd0e2e) (w 0x21431e48ff8ffe 0x60c460865710ca 0x29bc624805b15a2 0x1bf4384899b1676))) (q (q (w 0x274c1bf83810e56 0x23fc3d589a90836 0x203440188071532 0x1ff408d87170ffe) (w 0xdfc286411b8f86 0x23fe59481da8e2f 0x21424c0c9a51111 0x26a6187802301ba)) (q (w 0xca65fd855d0651 0xc4419480d50019 0x5e40ff8bc881ab 0x2a7c2d241ff84fa) (w 0x25f437c88cd0e0a 0xca620d8273009e 0x38c13580a10099 0x1394106834e8abb)))) (q (q (q (w 0x12c4194855d05e2 0x1ca4636880b03fe 0x3456780e307f6 0x13fc06a87190c5e) (w 0x1724030811b09fa 0x3562e480611302 0x33ec097876d177d 0x172403081ff96c2)) (q (w 0x35427f834709ca 0x18b206ac5c900c2 0xbd4010801d04fa 0x2bb44bb432990a2) (w 0x291c4068baf064a 0x5745fd853b09ca 0x18408d83111956 0x2fea2aec0d50b92))) (q (q (w 0x37467b81790402 0xc444c8855d0652 0x3542e480610236 0x157646689428653) (w 0x202c25885e90ee2 0x169666c8719159e 0x23da194c0d50652 0x54c5d783250efe)) (q (w 0x14ec1a58cf702ba 0xc4406a800717f6 0xca408d85c900c2 0x54e06a85a5101a) (w 0xca618886170bf5 0xbdc65084d91a49 0x1724030833d11ea 0x76c0f987b88c5b))))) (q (q (q (q (w 0x18419e8c7b0c5a 0xfe42d441f38b92 0x266c3a688fd0a1e 0x17cc3bb87790e56) (w 0x15b440243f99016 0xaec28d83f90c5b 0x336417c8d1f100e 0x46c06a81530652)) (q (w 0x8221fcc5c900c2 0x38464f8a7b027e 0x5dc4d48851003e 0x7cc1fc8cab04e2) (w 0x3542e4806102a6 0x32da0f9c11b0576 0x46c3fe81f307f2 0x1c2c472822a83e7))) (q (q (w 0x82620d84531116 0xbe410487751095 0x65c027821d1646 0x3541948cd90dee) (w 0xac4607817f03e6 0x54c19e88f500f6 0x56408d85c900c2 0x46c0a982b1181e)) (q (w 0x2012104c5c900c2 0x266c3a843f98ea2 0x33fc40289cd0eee 0x54c19488031016) (w 0x3542e480610236 0x1ff4403820903e6 0x7ce18f880a82a7 0x9ca104c8bb076d)))) (q (q (q (w 0x1bf44be804f10ee 0x12c42f487770e56 0x200c0f9c1f31016 0x54c4bc80d50576) (w 0x18744bf43298236 0xca619487fc876f 0x1ef43d180571551 0x25f41b680391a0a)) (q (w 0x1bf44668b7b14ea 0x17a43bb87710e56 0xaf4258831f0dca 0x202c20d880303e6) (w 0x46c0a9897901aa 0x172403083470652 0x2d8a06ac7fd02a6 0x19a421c824f049a))) (q (q (w 0x3543ff411b8dfa 0x54e46d895481ab 0xcec2698913051d 0x13fc00687450132) (w 0x2efa0f9c2b509fa 0x17da126cc610782 0x1ea417a430b8616 0x1d54071824d09a6)) (q (w 0x2a9c2698c80849b 0x9344054329856e 0x80c191424d81aa 0x203449c8a9e868f) (w 0xc40ea8bc905f2 0x3426984b109ae 0x1c6406a84fd09fe 0x1772126c24d0bce)))))))) (q (q (q (q (q (q (q (w 0x1b9623585c98a36 0x2012126c24d0ff9 0x1e2385c7ab1972 0xce402682f10216) (w 0x1e607183290132 0x2663f0853d0fc5 0x1c6615f851b1625 0x1c2c3eb474581aa)) (q (w 0x1d1440683290e17 0x307a194c24d01aa 0x35415a8ae30672 0x191632288048e8b) (w 0x1dd619c828b02fe 0x1dfe1d38361182d 0x1ea652d81590525 0xf9c1d183e91781))) (q (q (w 0x1dd43bf85d70bee 0x35457184d3002a 0xce43d4845d101a 0x93406a874515c6) (w 0x246440347458652 0x203468287851336 0x135c04e845f06fa 0x93406a83290e8a)) (q (w 0x93406a899108d6 0xa3a126c24d0b4a 0x2d12194c45b12f6 0x244c47a45a5856a) (w 0x35423585a48e8b 0xadc4d58cbc8eeb 0x22d23dccb7f012a 0x281c3dc47458e8a)))) (q (q (q (w 0x11ac04a82b71626 0x34ec0aa8c788f73 0x230c1588c091356 0x93406a87750f72) (w 0x117c0488b608eeb 0x2a743f547b986fa 0xdf422f807b0fae 0xa542f148519232)) (q (w 0x1e1435d899b10a2 0x146c403880d149a 0x1dd412680d508d6 0x21de15e8b1290a3) (w 0xfe427f87b91231 0x201c52687851336 0x11bc4288775049a 0x10621fcc80d01aa))) (q (q (w 0xf961d483a707ca 0x1bdc4c885d712b9 0xf9404e864b000e 0x202c1be846b08be) (w 0x1fac525819f0e9e 0x135c26988c3100e 0xfe400a80d5049a 0x93640688510eea)) (q (w 0x8aa1fcc4b119e9 0x8ae2f685eb0a82 0x27450b4775960e 0x2afc2f6409d801a) (w 0x182417c878311da 0xc4192821f05ea 0x2743dcc96901c6 0x200c40584d309ae))))) (q (q (q (q (w 0x7cc27f89f10c46 0x93428b846b14f2 0x165c40241f381aa 0x202c428c7fd0962) (w 0x9344f886231006 0x7ce40681f301aa 0x134c01880790019 0x35427e84ff09ae)) (q (w 0x16e410d823a80f3 0x11743d4421b8b86 0x1dfc4c883891902 0x178c1588c6b00f2) (w 0x354235824d0a2a 0x202c3dc880280f3 0x1f4c45887e88b87 0xdf402785c30f7a))) (q (q (w 0x38c048845f009a 0x134c26b84fd001a 0x7cc160836b09fe 0x93428a85e300f2) (w 0xbd2048c0d508d6 0x214440645c398be 0x7cc048880b1392 0x24603c824d06d6)) (q (w 0xc4026826b0b85 0x3407184d7026e 0x3742e1413789fe 0x167c42341f399ee) (w 0x105456983690eea 0x5540f982f9061e 0x202c28084d70062 0xe241c381371322)))) (q (q (q (w 0x2445d382bd0efe 0x11ac1b585e300f2 0x1e6126851501aa 0x145c15a83290bc5) (w 0x93446184d709a6 0x2ad2048c0d500f2 0x33c20f9c24d0c46 0x29343c188ed157e)) (q (w 0xca6406880b1006 0xf221b5c51714f1 0x158c082849b06ce 0x7cc2fd85f71412) (w 0x93404883290c46 0x24606a807909a6 0xac43a2845b0979 0x24406a84d709a6))) (q (q (w 0x11ac46841f3849a 0x93404880d50a2e 0x1eac14e86be8653 0x1fac40187d70f26) (w 0x21dc40687fd1016 0x25e40f983290a2a 0x1e412680d50122 0x8dc0c981b680f3)) (q (w 0x7ce2358b448123 0x9363e98c370fa1 0x1e606a84d500f1 0x19a206ac6250615) (w 0x11410b43298486 0x193435586d2808b 0xc9c03c42178836 0x1afe5c382f6897b)))))) (q (q (q (q (q (w 0x38c3aa46d38526 0x1ffa3a2c1d505ee 0x1dcc4054775969a 0x33644068ad70ee7) (w 0x874047800d09fa 0xa2c1468b1102fe 0x23e3a182b70c4a 0xc5463084131649)) (q (w 0x1ea623e86250bf6 0xa4c0bf821d0ee5 0x27a3b9c74519b2 0x203456b87731322) (w 0xac04787a90e8a 0xcda047c079064e 0x2032193c80b1446 0x18941858a1f0e16))) (q (q (w 0x2ef219bc08f00f2 0x120415f8bb709f2 0x13e623e851b0026 0xb2c03c8337064e) (w 0x12f4015802f011e 0xcde3848774811f 0x1ea449d44bd8f0a 0x23c3b9c0790e8b)) (q (w 0x1d0c312893a811f 0x1d1603c874500f2 0x16cc1a7802f09f1 0x13e623e8013057e) (w 0x17dc63082e91149 0x13e419386250bf6 0x1e404787450ee6 0xc442fd408f8596)))) (q (q (q (w 0x23c49d8625064f 0x18a4484408f80f2 0x11403c847d011e 0x7ec33c404580f2) (w 0x23e44e82ef05ee 0x11603c84c10089 0x120631485170901 0x17ca27cc2bd1159)) (q (w 0x1e22f9ccd912e6 0x1e4a022c045098a 0x1ffc3e187d70b32 0x90c3eb40798ffa) (w 0x1d1629e88068cf3 0x28fc3d14773900a 0x1e8e41587d30fd2 0x200a3d4c8ff05ed))) (q (q (w 0xac3d443f987f2 0x1ef64518bbe8f73 0x1dda083c107027d 0x1dd43fe4337866e) (w 0x1f4e4fe86f68eeb 0x17223f4c6250bb9 0x2e6c22445c988ee 0x211e20f85fb1666)) (q (w 0x159423b891107c9 0x13542e48365002a 0xbca428c991108e 0x246c2ee42f39736) (w 0x2ccc220488b88f6 0x214423d888b113b 0x1cc1b386ce90a3 0x2142367c44915ce))))) (q (q (q (q (w 0x214626c84c50d62 0x33b2443c4fd110d 0x222e220844506c2 0x2144451c4ff08ee) (w 0x136426d8d30914b 0x45c33f48ad8c2a 0x2f8c4ec80f1006e 0xb0405285470d1a)) (q (w 0x17846148807052a 0x10bc243832508ee 0x1c0c3e1880b1866 0x214445688a50d62) (w 0x222208bc8511302 0x172442881171832 0x19fe23b8902822f 0x1a36395804f1395))) (q (q (w 0x23b43848bff14a9 0x242c55447038eee 0x17a44dc86b9096a 0x61414e8703050a) (w 0x109c12589e30106 0x1a343bb4703931e 0x1f0c0328aa30e36 0x1c0c3d5867f0c6e)) (q (w 0x1f5c125854708ee 0x1e4c40187ff1016 0x185c30f88070fd6 0x19608b84d50c3a) (w 0x18de0e682330451 0x1f0c43d87250f55 0x202c40387eb0fae 0x185c032847b0732)))) (q (q (q (w 0x4fa032c1170c3a 0x242c593468d8dde 0x1c0e39588fc8ddf 0x19fc3a886ef0e65) (w 0x21fa377c54708ee 0x12d41bf84270286 0x24d458f800d060e 0xda41ba859f1296)) (q (w 0x1f0c12188610882 0x20144c8856d0dde 0x26042a387d708ee 0x187c40388030ffe) (w 0x135403281170c3a 0x19608b86171016 0x136c3088c1f0061 0x24442f1459f89b2))) (q (q (w 0x187430b856508ee 0x2e1c14946ef822e 0x56c0ac86d28e37 0xdd468d833d0a02) (w 0x11dc37782b711c2 0x14b426646d380ca 0x11dc2f1844100ee 0xf92369c6d31302)) (q (w 0x31ac47084d906ba 0x187c23b86d30bae 0x135403281170c3a 0x14f456d85ca80cb) (w 0xd7643187f0822f 0x2112369c61917f9 0x1bd4377c84b175a 0x2d1c3dd46f58e76))))))) (q (q (q (q (q (q (w 0x1a543c047258fa2 0x26ca428c99111ce 0x228417748618696 0x34431c03103a6) (w 0x22b60328808914b 0x224a458c9a50061 0x126a461c00906ea 0xf8e1bc83e30c16)) (q (w 0xf246308bbf1149 0x136c26c88c307c6 0x16a40f38c3e8c17 0x1f5c403856d1102) (w 0x25141b886df0d22 0x1d343b0890b0a06 0x319c2e98767112e 0xf2c1a8880503cf))) (q (q (w 0x38c0118293001a 0x2e1c0e581d3043a 0x9545dc8baf11f2 0x14ec2b2834b0c16) (w 0x72e19f84d5085e 0xc541bc89911125 0x72c5fd85ff18c2 0x72c19f85ae8397)) (q (w 0x11e422141cb80ca 0x212c2b681168887 0x13640e580308c17 0xde444941cb89b6) (w 0x14745d24691803e 0x16be1a185ae914b 0x72c22084790d9d 0x17fc52146cf89b2)))) (q (q (q (w 0x326c3c088e70696 0x72c26d86cf06d2 0x167464287d08d9f 0xc0418287c08b3b) (w 0x1dbc1ae84b70cae 0x1b6c36e859d188e 0x23b436c835706e2 0x33642e58a430ec2)) (q (w 0x12de4c886ce86bb 0xd722cec5291045 0x20a430584270812 0x1b64422884b107a) (w 0x1f421aec5cb0ec2 0x13b2204c7f91896 0x79c1e9c3d907a6 0x140c4b189651072))) (q (q (w 0x1c143b0873b1216 0x174c3b487230ebe 0xd8c52741e798ce 0x1a643a281e686c7) (w 0x174c3b0873b100a 0x319c1d68255085e 0xd9c00641e79772 0x79c149819506cf)) (q (w 0x13543b2844915ce 0x107c3088bb90396 0x214464d41e7896e 0x79e0e584db03ce) (w 0x1cec40389631009 0x2b9c1d685cb0ec2 0x79c66c81cb0892 0x1a665f382748c17))))) (q (q (q (q (w 0x182c1af8c9b11ce 0x79c66c84b709b6 0xc5c51c41cb8396 0x36c0118a430116) (w 0x1a41b483791936 0xc425b81cb12e2 0xd720e5c4db09b2 0x17a43fc87d1048a)) (q (w 0x33642e5876111da 0xf8c101856883cf 0xd7620f85f70bf6 0x112423c8b0f05e5) (w 0x88430982f38882 0x32a437743e38396 0x1cec4768cd90a46 0x12de1f98b54883f))) (q (q (w 0xdc436d86e7083e 0xf6444b850d06a6 0x172c52187610ece 0x121c1f181e783ce) (w 0xd742b584d5085e 0x21621a9c1cb0c1e 0x1d842e68ab31a4a 0xd4c1b48c9b1986)) (q (w 0x184c26d84d909aa 0xd4e0e5860f06ba 0x121c1a9869d03cd 0x184c2b584d5085e) (w 0x72c110860f06ba 0x2b9c1d686f483cf 0x15ac24384490ab2 0xd742e587610c26)))) (q (q (q (w 0x218a0e5c1cb0c1e 0x5540f48353861e 0x2a9424d8991001a 0x79c0e5837506f2) (w 0x136401884db09b2 0xbca0aac8ad09b6 0xb3c44741cb8d3a 0xbce19f8c4283cf)) (q (w 0x32720aac4c502a9 0x28fc4c4837f066a 0x1ffc3c98a550702 0x1fac3e18b8d0fae) (w 0x21e43b086ad10b2 0xcd62e5875f0e0a 0x184401881930c6d 0x17fc2fb810b0636))) (q (q (w 0x20221aec5330a5a 0x22941ae83d9866a 0xd761b183df009e 0xd74490886d0115) (w 0x11e44c08ae70782 0x55403284410892 0xd7626d84d909aa 0x136c26c88b102a9)) (q (w 0x107e1a18c8687c7 0x1e7c14c854717c5 0x1f3c3fb884f0fca 0x11c20f83351092) (w 0x1941ae88a50ea6 0xf14027844108f2 0x1124573836307be 0x22240aa84d507c6)))))) (q (q (q (q (q (w 0xf143a98154866b 0xcd44b8844915ce 0x1d4a19ac3e302aa 0xd760aa833506ea) (w 0x1f3c3fb8ce9109d 0x1ab456a89e086c7 0xd8a1f1c5cb0ec2 0xd8e424884f0a8e)) (q (w 0x66c3e183e31341 0x14ec2ff82f902fa 0x20242f3885912a6 0x1524543417d858a) (w 0xb6a162c79d00be 0x4405682d10222 0x1a7c32f865103c6 0x15242ba86530cae))) (q (q (w 0xb1440380ad83de 0xb160f7824504c6 0x18e42a487171049 0x143c0c686930caa) (w 0x7bc3e18165058a 0x1ab448589530a0e 0x1da433b87610d8e 0x1fac2e58767112e)) (q (w 0x8c2ff80ed05f2 0x126c14a86370a5a 0x34942cf819300f6 0x147c217819d083e) (w 0x81c019837906d2 0x30641a18279134a 0xc42ca84d518ae 0x5541ae84d909b6)))) (q (q (q (w 0x2b43db42c5866a 0x1f0c0b582450f16 0x1b1c48589530a0e 0x1da433b8a650ec2) (w 0x25643c540ad8b96 0x141c05687c302d6 0x17fc17c850f0fd6 0x1ec5c3849b0a5a)) (q (w 0xb2405b828d02fe 0x1ab444b82c514ca 0x172c3b087671216 0x1c1ba83690a3e) (w 0xcd462b89a5040e 0xd0c03284d502aa 0xd7426c84db0062 0x1112056c0651012))) (q (q (w 0xb4613182c5809e 0xbe40be87c30736 0x14ec35685ff00ee 0x216466a89530ec2) (w 0x2b44048c3306d2 0x1c19a806518ae 0xd7426d8031134a 0x202a056c15509b2)) (q (w 0x201c4a9817d8a8e 0xe6e38787ba85b7 0x2b403282db06c5 0x136426d8031134a) (w 0x2b619a836902aa 0x21b216dc013176d 0xc5c62b814105d6 0x26c2175c0690116))))) (q (q (q (q (w 0x8c52f82030402 0x284026849901b6 0x165417585af18ae 0x136c1ae80690062) (w 0x55403284d509b2 0x2b6056833506f2 0x5561388173058d 0x14a2056c4c50159)) (q (w 0x1cec40588050a82 0x6ec4048cd50ec2 0x1b4c19f81cb122a 0x110423c80ad00ca) (w 0x3920e5c49b075a 0x150410740e5846e 0x394559876111da 0x202c40283d90686))) (q (q (w 0x72c0ee88090b22 0x40c24d83c90016 0x11e400e804f1736 0x110444986910892) (w 0x136426a86d300ca 0x4c04841cb815a 0x72c44440918566 0xb0c1cb8bbc8397)) (q (w 0x8d40ca818f0b7a 0xc8c501808f00ee 0x218c06e81d3068e 0x13543698065067e) (w 0x2b42c884db09b2 0x2a9423c84cd08f2 0x72c64d8375001a 0x1d844858b80811f)))) (q (q (q (w 0xa4a0c7c80b19aa 0x20220cac343032a 0x23c3b28195031e 0xda403286d309aa) (w 0x72c1ba800d015a 0x23e26d84d90062 0x63e404855519a9 0xa4c135821d05dd)) (q (w 0x63e19f818f051a 0x1ffc3c982d303cd 0x15044af85290fae 0x21e4402880b0fd6) (w 0x1d843af88ed0e76 0x72e4048cd518ce 0xeb40e5819506cd 0x1b4c243818f15ce))) (q (q (w 0x13543b28065015a 0xc4047844910ba 0x7a20c7c4db09b2 0x1d940ca88e702aa) (w 0x13540328c9b1772 0xdd4006835306be 0x23c26c84db06f2 0x136c26c8031031e)) (q (w 0x8f42e6408f9322 0x63e0ed8b2282ab 0x136c26c88b1011d 0x8c176800c8397) (w 0x77611a84ff09fa 0x1124573806703bd 0x2bca033c08f0396 0x13c1ec41df81b6))))))))) (q (q (q (q (q (q (q (q (w 0x5ec22480e503cf 0x8c27f81cd040a 0x7740d88067146e 0x23c0b4858900ca) (w 0x1b4c0e5831d09aa 0x13640188611015a 0x79c224406789b6 0x19404781b11832)) (q (w 0xc403381cb09aa 0x77a033c4db09b2 0x8c00685310282 0x6c60b4823509fe) (w 0x8120eecc570ea5 0x28dc01181cd198e 0x72c18e836902d2 0x2b404780670da6))) (q (q (w 0x7340ef8752839b 0x1b4c0e5831d0362 0x19c1ba81dd0282 0x22b426d80ad011e) (w 0x8c11a85ba80cf 0x19c44441b1946e 0x72e27f888680cf 0x28dc011823514ad)) (q (w 0x115c1c0840c839b 0x154415587ff0f26 0x17b439188c903de 0x23b438285031016) (w 0x1d843af87691216 0x69c14a88090b9e 0xbe4026807b0142 0x73407681df01b6)))) (q (q (q (w 0xdd40068069088a 0x184427f81cb06d2 0x1b4c2d0842f090e 0x81c05681690b12) (w 0x50403284d5011e 0x13626d80671772 0xbe44048a530da1 0x14ec16382711016)) (q (w 0x11141c985b913ea 0x30640d880711242 0x16243698bb9009a 0x194056803502d2) (w 0x1364018808f00ce 0x140a01ac4c509b6 0x17da026c527096e 0x1ffa032c5fb10c2))) (q (q (w 0x21c42054067834a 0x1d6c45d8937022e 0x106c4ad836d12c2 0x70c2b8804c80d3) (w 0x21434f86e715be 0x1a457f83bb0ca6 0x234c0d28ad10842 0xb2c3af87050e76)) (q (w 0x14f44b0854512b6 0x5942e587611216 0x1363fe87ff179a 0x19840428b1d0c69) (w 0xe0453a837f0ca6 0x106c0d28ad11676 0x205441b882315fe 0x1d84469890b009a))))) (q (q (q (q (w 0x1f0c2e5875f0e0a 0x2202026c207100e 0xeec3498087031a 0x2d0c401805b1506) (w 0x594382841b15a2 0x256c4eb85450ffe 0x234c485875f179a 0x172c3b388970ec2)) (q (w 0x1a63e188050ffa 0x13403486e30fe9 0x13610385cb0ebe 0x1a631986850fcd) (w 0x135401a84870099 0x226c14987e4809b 0x2b44440807b02fe 0xdfc1c087070e66))) (q (q (w 0x23e2b6841b13a6 0x1ff2026c04d1011 0xf9c1d140ad806a 0x37403a80bb0172) (w 0x2dbc4c8826f0bfe 0x136401a831111f2 0x22ec1904075867e 0x1d403d80690173)) (q (w 0x1364243833f06f6 0x1f52034c04d09b6 0x8244b140b98172 0x94c12880050dda) (w 0x2e639d80b90db2 0x14742428015074d 0xd0c146841f055e 0xda41b680690172)))) (q (q (q (w 0x14f45e6895b02ba 0x225c485848712c2 0xdf43b0841b0ece 0x1ff4568807b034a) (w 0x172c3af8705009a 0x1d2034c03509aa 0x25141b9807582ba 0x38c29d89a9001a)) (q (w 0x23e45fd886305e6 0x136c26c833f0622 0xabc040879c8173 0x9441a1828d166a) (w 0x1fd436c85b104a6 0x20e4365884b0172 0x106c10388ed00d2 0x1ec0d2837d0ec2))) (q (q (w 0x1c1402687fd15a2 0xd426a85cb0ebe 0x152c0b1894480d3 0x2240438187166a) (w 0x1a4402408786fe 0x1d2034c4d50ffe 0x140c282884f06d2 0x242c41d853d0d96)) (q (w 0x18419f808f11da 0x210c2b689d306fa 0x209c40c841b1092 0x1a4026803509aa) (w 0x1a601a8044809b 0x2d6440d404d809a 0x19a03ac819102a 0x1552033c75f0e0a)))))) (q (q (q (q (q (w 0x158424385cb067e 0x1fc2044c809009a 0x1f0a047c7c91896 0x106c3af87eb1896) (w 0x1340448c950ffa 0xd6c42c85cf006a 0x1342c88619192a 0x135401a808900c2)) (q (w 0x23c2588cf08173 0x1d843af88ed0812 0x21642cf835a811f 0x23c55985cf052a) (w 0x1342c887fd0836 0x2e426a808900c2 0xabc3d0404d806a 0xd0c59a828d0102))) (q (q (w 0x81c3fc85a304a2 0x2742047c03f00f6 0x25f4053c113014e 0x23c25884ef13b6) (w 0x106c10386d91006 0x1c8c568838111a6 0x1da448280670e0a 0x1ff42e587610ebe)) (q (w 0x22403080b9009a 0x13543ff84d5006a 0x25f2026c035008a 0x29d404384b3132a) (w 0x2b4405384ee810f 0x23e30c8ab48113 0x2dc4327815f001d 0xa443d58a6b0caa)))) (q (q (q (w 0x44c04083d50f26 0x1c8c3b3869b0d5a 0x234c57f841b0ed2 0x1c14568807b0ec2) (w 0x21a007c5cb0ebe 0x106c0d28ad10702 0x200c3ff88070fae 0x225c3b088d3040e)) (q (w 0x1c8c3af87050ece 0x135403085cb0ed2 0x21e01a804d134a 0xabc24280150efd) (w 0x2bfc00781ea8173 0x1f0a007c41b14ea 0x1eac28e800f0172 0x1ec146841f052a))) (q (q (w 0x694568838106fe 0xd0c40187ff0fd6 0x1a6c44b8705010e 0x1d7c019890b11a6) (w 0x172c00687610ece 0x2b427e84ff06ca 0x135401a806109b2 0x134047804d134a)) (q (w 0xe04044897c801f 0x234c382872313b6 0x1d7c3b4890500ce 0x200c25887ff0ec2) (w 0x3c05685cb1016 0x1344d2820700c2 0x29a007c03509aa 0x2b4427684ef07de))))) (q (q (q (q (w 0x1c8c4ed897d034a 0x1da448288d30e0a 0xd625887610ebe 0x3e4448069001d) (w 0x45a026c3df192d 0x74429c40618ae2 0x1a62bb818a80cf 0x21e069814705c5)) (q (w 0x1f5c5c9824b0fd5 0x29e2a68b5a8113 0x2b63d582a90f25 0x2eb2007c4c5001d) (w 0x108c4c440b98ade 0x1c410080228177 0x17da06dc2711756 0xda458a41178c4a))) (q (q (w 0x1c8c4c2881109da 0x1d7c3b488d30e0a 0x2adc155415f8ec2 0x96c18386d90cae) (w 0x23b44a8895f0b6e 0x242c5e381650a8a 0x924028826482c7 0x240514051854e)) (q (w 0x62e65f882a82d3 0x63620e841b103d 0x13a2014c00f0051 0x4b40d3c4e3001e) (w 0x20f424e881a8363 0x4d20e1c63b106a 0x15245ee41358946 0x145c3118aae8397)))) (q (q (q (w 0x4b43258444839b 0x2b2422241dd88ca 0x79e389850283bf 0xad40ee41e98e56) (w 0x146c53c84650bc6 0x314c2e1834e83bb 0x1d3c403420998c2 0x24643fa420f8f1a)) (q (w 0x29343c2899b041e 0x2a94104820f901a 0x11140ef84d7161e 0x77e1bc861708ca) (w 0x82645c837d041d 0xde41048c6105e1 0x77c2738129025e 0xe2430b862506fa))) (q (q (w 0x17240e681dd1172 0x119446885e3056a 0x7365d1851b14f2 0x1f0c13182ff0fd5) (w 0x1e14357880b1866 0x135c40041dd949a 0x119416281dc83bf 0xf440798c5483bb)) (q (w 0x4fa104c5e90bda 0xbc208ec109023a 0x2342107cb291836 0x1e3453042358a2e) (w 0x8f625387fc846f 0x63450842639016 0xb0e3c687ea8553 0x636154818d101d))))))) (q (q (q (q (q (q (w 0xaa619282ef0585 0xb1627b800f0319 0x202a175c7090ee9 0x243b242ed8d8a) (w 0x1bdc02387d2863b 0xc862a88c54808f 0xc8e2f485ed15e2 0xc8a19acc110e0d)) (q (w 0xb0c56c432393b6 0xe436c43478c06 0x17412e86d886a7 0xf6c320866f06a6) (w 0x17a421c81f101fa 0x23b4469841d16da 0x976007880080bb 0xd4e2e8889f178d))) (q (q (w 0xd6e1d9857f0a45 0xd7640e84b110a5 0xd8e09688ab013d 0x134c58b85c30061) (w 0x18ba1b2c45f09ae 0xd9e2f085e30a2e 0x80e5e5820310f9 0xdce20b85190751)) (q (w 0x1b321bdc3d30871 0x99413080fd03e2 0xe5e2a38a1c8727 0x1c7436b88cd16b9) (w 0xe9e20e849d0e3e 0x2e9c2eb85d90755 0x10ec1b4804f04e2 0x1b245ae43ab8872)))) (q (q (q (w 0x10141d586f9119a 0x127420e83a709da 0xe9e02287fd1002 0x36c43682b10e15) (w 0x111422083e900e2 0x2fec30b880d0622 0x185c40683a708ee 0xeae18886251006)) (q (w 0xaec06d83e911c1 0x20341d38bfb0756 0xc4431288030c2e 0xe9e038844481b7) (w 0xd3a06dc0db064d 0x50408643ab805e 0x19cc2018614821b 0x1ff40b582168283))) (q (q (w 0x187c2ee421784aa 0xf5626780308793 0xf6630282150c11 0x2544cb81231839) (w 0x97440643e38026 0x11fc009837287cf 0xfbe1578aa686e7 0x126a202c00f103d)) (q (w 0x17a442940d781ae 0x107e10081788813 0x28721d0c3750741 0x181a242c4a10efa) (w 0xbd224cc585065a 0x2ac56844b383ae 0x12de4aa87928157 0x2002262c24302a5))))) (q (q (q (q (w 0x234c63844cd883a 0x22143c944d59216 0x135e3ff87c30fae 0xbd41778127069d) (w 0x22a44a481e089b3 0x1bac1dc853d0b7e 0x1041f9863d0d46 0x1b5c39d8a7d091e)) (q (w 0x19a4302814d0f06 0x107448b85731232 0x5361b6836f1336 0x111226dc33916d1) (w 0x134c07344e384d6 0x27ca081c0490206 0xbbc17a84d9024e 0xb426e834e89b3))) (q (q (w 0x3402482f11966 0x9f40eb827509fa 0xc20ebc2b109b2 0xbbc17a81270206) (w 0x75c137827104fa 0x170c02487548207 0x841e38a5e83af 0x5e420f84fd026e)) (q (w 0x4de01784ff08be 0x8452f8045078d 0x5e420f84fd08ca 0x9d413884ff026e) (w 0xce41138b1703ae 0xbc0ea85c305de 0x2cac53041038206 0xb41d541378496)))) (q (q (q (w 0x15d421b85a682f3 0x89e3be85e883af 0x30321a7c6250e85 0xeae15b8aa7123e) (w 0x178c2f085150c5d 0x13662688030886f 0x16d427bc403034d 0x136228bc6170c2a)) (q (w 0xabc13844d9899e 0x30644f4406b80d6 0x263c3ec452789ba 0x1ff2294c7ed101e) (w 0x25c00644cd899a 0x14b60978614812f 0x1e2298cc8b09b1 0x318c17c846b08ee))) (q (q (w 0x17ec5d98ae10bba 0x127440040798c46 0x2782299c8030ffa 0x1fac0b58c4b0d56) (w 0x1ffc21187c30f56 0x2e845fe84651002 0x1e42fd82f918c6 0x188c2ee85df052a)) (q (w 0x14c41c58c828a8b 0x91410b4531899e 0x1f0c3d587ff0fd6 0xa542a2846b0906) (w 0x318c03c85df0bba 0x111203cc6231742 0x1e210bc5fb1166 0x108c3ee40798a2a)))))) (q (q (q (q (q (w 0x185c40645458fb6 0x2a8c3e145498dca 0x117c096809c8a9b 0x7cc2358387056a) (w 0x34c204ec00b0012 0x2354400445f8b26 0x15563fe87930f86 0x19225bc4b70ff9)) (q (w 0xa8c3d545598a4e 0x20122b0c7930f86 0x1f0c12187ab169e 0xc5402580e68ae3) (w 0x1a141108b2305ee 0x185420185b50b36 0x1ef4423404b867a 0x22742fd847b18c2))) (q (q (w 0x4bc3d44315808a 0x2cfc27284e90807 0x312071c00f01c6 0x139615b85e3073a) (w 0x1ce0398b9b0d29 0x1392071c00701c5 0x1cbc4eb44e5812a 0x4fc27287d702d6)) (q (w 0x326c027806d01c2 0x2e8c4f587ab03ea 0xc5431281cd08ca 0x1e440380db0f86) (w 0xda457b41f5900a 0x1e4403800f101a 0x11ec03944e5900a 0x38c27284410892)))) (q (q (q (w 0x36c18a862503ea 0xefc4ba407380f2 0x2014403844915ce 0x1e4007880d15ae) (w 0xd7c30040e380e6 0x22a039c07301c6 0x112071c01f0696 0x15343eb407380e6)) (q (w 0xc56582850883eb 0x2cb21afc62f155d 0x20fa1dfc44106d2 0x11dc21b44e595d6) (w 0x326c1bc8854886f 0x2a52274c441088a 0x18d400d81e10856 0x153636d86df0d3e))) (q (q (w 0x2b721afc1cd06bd 0x4fa2c2c24302d6 0x31406185b300da 0x267c446413f851a) (w 0x134426782248b37 0x303c19e861f0c2a 0x60c49186a6844b 0x1ccc3c181a31416)) (q (w 0x2ab22cfc1850d2e 0x270a2d1c243052e 0x11ec2f145af8942 0x16ce0378bd28b63) (w 0x3e607c810109dd 0x1d7c01a88cd07b1 0x17a42188502806b 0x3c2e189008863))))) (q (q (q (q (w 0xd761ae883e8b73 0x187c30a859509b1 0xd0419f83d48b77 0x1eac14e87d68b7f) (w 0xd141ea429d8f26 0xac0d343459832 0x98c40043d5805e 0x28e00380a28baf)) (q (w 0x3aa04fc007013d 0x1c07340eb800e 0x2600480e6800f 0x32019c0330019) (w 0x37c00640498092 0x3606c800c81bf 0x2c3206cc0df0f71 0x9e411b40e78496))) (q (q (w 0x145e03c8516846f 0x12a0cfc19f1879 0x179c2f9404b801e 0x17ce30b86148bbb) (w 0x182e30d8c1909b1 0x992311c5c51065 0xf8a029c24900a6 0x2daa132c2b308da)) (q (w 0x13ba02ec8d300ba 0xe2c26c43e3822a 0x18be507864688db 0x27d231bc72900e5) (w 0x30cc42f463b8a32 0x5943118b1c8c8f 0x129c48e83968c47 0x1bf40a684388c97)))) (q (q (q (w 0x127420e87350f0a 0x8d40fa81dc829b 0x776232807906d6 0x2eca11ac2b506cd) (w 0x11ec5f243678c3a 0x1946095809e8c9f 0x23f4330c25b0bd5 0x19ce48588ed0db2)) (q (w 0x3f618480fd16d5 0x1a462e588ef1611 0x221a2c3450c29 0x1a349c68f024a) (w 0x2322092c693024a 0x129c02e469386d2 0x18844fb84d880bb 0x1a762568a2c8d2b))) (q (q (w 0xfc32982d50cf5 0x13bc36c84910226 0x1b5c211845301f2 0x1c1439185ed03e2) (w 0x1d843af876911da 0x168c2cf403f8942 0x168c35c40f982d6 0x1a7e03b88a68cf7)) (q (w 0x2cda353c85709bd 0x84c28646ab855e 0xe1c1d042138a22 0x1b162118bce8743) (w 0xf220f3c90b03cd 0x1a12365c47d0a36 0x136426782210d7e 0x185426582b709a2)))))))) (q (q (q (q (q (q (w 0x89630f833d044a 0x20d441882e5105d 0x1afe57a880485cb 0x27ba366c4cb0ffd) (w 0x187c367c4cf0a5a 0x16fe2df86148da7 0x187c2df86d31865 0x193439389568dc7)) (q (w 0x108c17287b08dcb 0xb9666c87c30dca 0x5f440582ff13cd 0x5f630f85bf0fd6) (w 0x1ebc1cd84230dc9 0x201c3e1817d0f62 0xa54371800f0996 0xf2428a861f0bc2))) (q (q (w 0x8ba0bec6cb08fa 0x1e943d382830d6e 0xa0c4f387c28507 0x1ec0b480a30066) (w 0xe7c22580bf0ffa 0x4ec08584fb072a 0xbe429d886d01da 0xf2437185fb10fa)) (q (w 0xb042658325052a 0x1b4c0be85f30a5a 0x187c23e85e10d96 0x16fc28a817d00ca) (w 0x28e30f847d0792 0x3c40084230d99 0x6142118136817f 0x1eac40087d70ffe)))) (q (q (q (w 0x20142118c26826f 0x1eac40087d70ffe 0x4dc19288070b76 0x132c14a800f0fd6) (w 0x243c2f082bb1716 0x187c2df813788fa 0x253417240a38146 0x268c2a2413b8ffe)) (q (w 0x5f636587aa82d3 0x3362141c5850fad 0x894141853b0bee 0x28c26c85950b22) (w 0x1afa141c17d0c3e 0x1fac40382e5848a 0x13642ca85910506 0x4ea141c17d0146))) (q (q (w 0x16542c887eb00ca 0xa5436580a309b2 0x95430f847d0bc2 0x5a2032c00f0996) (w 0x26b43998065044a 0x5ac14185c5031a 0x132c2b5800f02fa 0x11f42f082950146)) (q (w 0x4ee3e180658c3e 0xc3c09e841309f5 0x134409d84f905de 0x28c26c82210c26) (w 0x4da051c61f08fa 0x1943e180a30c3e 0x28e2bb8b5680cb 0x223209bcd411019))))) (q (q (q (q (w 0xcfc26f413b9132 0x2a4c533413d8c2a 0xaf4073879282d3 0xf045cc417d852a) (w 0x182427f8325172a 0xa1a112cd05149a 0x1eac14e82a90106 0x2ce465b81cf0f26)) (q (w 0x73e13c830f0046 0x73c06e85b905e1 0x9e40078379061e 0xa0e0388600839f) (w 0x5fc0fd80770365 0x30e41378ba9053a 0x5d43f5817d01ce 0x8c2228ced039e))) (q (q (w 0x20c1bc847706ea 0x9e4007880d0f26 0x1141cc82830d76 0xa740c2871080ef) (w 0x262433f82790f56 0x1dc42e879314aa 0x1de02286bb0e12 0x39e00782251019)) (q (w 0x20120baca991345 0xd941be85130206 0x5d428a85e309c6 0x1eac0c282370fd6) (w 0x1ffc1cc867f053a 0x1e1435d899b00ee 0x3c406827901ce 0x2e2203bc04508ee)))) (q (q (q (w 0x24942d285150c6e 0x203423b80770fae 0x245a03bc045001e 0x2e4a073c735133a) (w 0x2c3c10741038846 0x126c1ff803082eb 0xc4097876c82fb 0x338426d849b167e)) (q (w 0x201a0e7c4fd09fe 0x275c40241fb8c5a 0x299a11bc7ab044b 0xadc2d842838e0a) (w 0xcfe21187fe850f 0x219a19ac3350349 0x1cca040c08100fa 0x18a45c543658b46))) (q (q (w 0xe6e64082ee872b 0x4da1e4c89d0089 0x4de1ca87eb00ca 0x6b21ffc0630889) (w 0x1114220806d10da 0xe5c3818776835b 0xf3c1b683b889f3 0x46443286e91296)) (q (w 0x181430483d90af2 0x151c2f48771119a 0xf1431543cf8922 0x18206bc10b01ae) (w 0x9443264061880e 0x4d403e8186878b 0x101e20384ec826b 0x13ee1ba8be5088d)))))) (q (q (q (q (q (w 0x2712289c4ad11e1 0x11447685e70bae 0x23b434388068a8b 0xa6614c89ce8af3) (w 0x9419781c505b9 0x76427f803301a6 0x196c32086a50d02 0x232c363824502ca)) (q (w 0x2b3428f83dd145e 0x300417f85ed09fa 0x2c6c13341c591da 0x15143568245038a) (w 0x23b4600831f05fe 0x7d416841c59006 0x11cc12a84811766 0x2a443eb42d18c52))) (q (q (w 0x1eac38682a3052e 0x1ab417f824505a2 0x7142a2862908e6 0x235c41841c58af2) (w 0x71440642a39072 0xa8a168c00f038b 0x1942a286b10a8e 0x7144768c0105a2)) (q (w 0xbfc4658802838b 0xbb42f642a391da 0xbfc2f382a3105a 0xd22151c00f11da) (w 0xb462458ab7028e 0x91436c80bf0545 0x78e0f182dc817f 0x1b1c12282d10db1)))) (q (q (q (w 0xa8e47682ff0bda 0xf743378acd0c81 0x23b417f85ed1802 0x17c153880885a3) (w 0x29dc219803b05a2 0x17b407f89e1038a 0x91417f826711da 0x33ac315403b8d5a)) (q (w 0x12b4151865680bf 0x7bc17f85ed07ba 0x99e01d88ed1802 0x1a9421384250c7d) (w 0x23b44af81d90db2 0x78a151c1ef0d8e 0x10c06980250232 0x1b1c122895f03b2))) (q (q (w 0x196c35286410d02 0x7bc17f85ed07ba 0x10e01d88ed1802 0x71440440d38916) (w 0x24b40a380d283c7 0x17b401d86c705ba 0x21a069c8ed05fe 0xcbc13380430002)) (q (w 0x190434086d901a6 0xec0f786c7048a 0x300417f85ed07ba 0xa8c3ff400191da) (w 0xc940a38793154e 0xd2414a82a716ea 0x407a8a2705be 0xec36386ad048a))))) (q (q (q (w 0xbfc0e285ed1802 0x2fc40681e311da 0xee06384448003 0xe0a021c9070045) (w 0x23040c0851107ee 0x127420e894e810f 0x48c34640bf8b96 0x42063c47b0cb2)) (q (w 0x12e4539401190e6 0x6061cb880681a7 0xbc450c84fd01bd 0x18941e441e38682) (w 0x137a0f7c04508e6 0x25d41e742678716 0x17a43b888cd0d92 0x129c20e8547044e))) (w 0x44f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229256563482677),(2,224854557343762),(3,981874339568910491),(4,981891931754954907),(6,873801142919995547),(7,2089179),(8,342297763620552713),(13,224855228514332),(19,1144037462735388731),(20,16644907227),(25,13020446739),(26,13909417057455664980053),(29,70730241094254722226225304),(30,1270046982970499095),(31,113945870675642918908911692),(33,118761551397020),(34,16711901396),(35,64079857656638373778096279),(36,106663500800149),(37,77380661434356521877594295),(38,72544109475050830102577288),(40,11363739314099469885459),(41,11363577186163292930067),(42,93091900048575592447320089),(45,12544222866021097578525),(46,1878069770197835800),(47,7932973750639003910292),(48,544997684500242511),(49,959373384130699413),(50,17114800353),(51,8781713157803979792557),(52,196820165124143),(53,846777347407585433),(57,139104932937947),(58,76171477274741064618967096),(59,16711901365),(60,16980582641),(64,26297014565956549695709207),(67,13209336977537991254051),(68,102266796187730),(69,139104060276917),(71,140204713058539),(72,8892375579258613211289),(75,873798943896756375),(76,1080992565644075062),(77,1148536114761744543),(78,1121514517802852504),(79,963859941059395735),(80,117659959230615),(81,215511863255070),(83,1711436585461522509),(85,26297272775326039678287880),(86,92369178271801),(87,100066833408057),(89,117111142949015),(91,614076899398386931573699428514),(92,1630372891680661578),(93,1540281106178695193),(95,544988887333380116),(99,75263897380746718159773832),(101,27505866598602031528951835),(103,118211795656857),(105,1531292598487629901),(106,1139547610694820027),(107,581898014126351560573459841174),(108,8633950029289935356063),(109,139104932552885),(111,873801142920011931),(113,1139542662825025693),(114,72846562137745039782396073),(115,8523751462),(117,981886984288190619),(124,4381527875233023479238519800823849),(126,6896328777757587974243245244186668),(129,66526561099826),(131,1008907483748769950),(134,67706782585846011698282644),(138,210015244001311),(139,139104932954337),(141,15533946489698748350519),(142,123157987205275),(143,67707815720607179921850504),(144,67706893401418442776707220),(146,119857237680279),(153,1585320401322631193),(154,32705024220257642768108135084842449489463422951447),(155,1121520014757101736),(157,13245041498890372005929),(158,1153061708313059515),(159,554662427453251291477529772168),(160,1153061706232447158),(166,572019281593327701),(167,15384809760547429187619),(169,3394583760614417907737),(170,6862999512080477683768),(175,933476912336665663562568097877),(176,106663500767381),(177,15385147566257502584885),(179,22971509232241996432949276),(180,871613154393567495822409670677),(183,13208922722241730052134),(184,139653681193016),(186,9298014799895232446613),(188,139651869827254),(190,120408201478298),(192,1711499808185524315),(193,196821104582697),(195,7261382436133034192561482596843538),(197,1144052859925086294),(198,119861130461267),(199,631420149132809441467375648930),(202,1148518522038804630),(204,7969961822627082551445),(205,70124486759215669169111176),(207,14130777986340179599445),(208,229254282010674),(210,188022327517254),(211,123159665295518),(213,6368941558291520307449680810426386),(214,76473229033234569377570969),(216,123159665295511),(220,69824491774007),(223,9445881516147971907742),(225,1135030266031145053),(226,1878137942200246325),(229,213312839983132),(230,1139547609352544425),(231,129207314636983),(235,1657521483037900879),(236,6369414459848786694579663816376346),(238,616566985277810478990073602175),(239,14429708378),(240,1342104578082299938),(241,1148547110213738655),(242,14430150852),(243,1878137948241305708),(244,1896152346750787692),(245,487343506080382692734945417187550313021458),(247,139104932864219),(249,136903627571369),(250,100067638968377),(253,16108044399),(255,1058466321506091170),(257,140204712927405),(260,114852564963780600281858075),(261,233653805088815),(262,12617998495),(263,9298014799895232462997),(264,210030746918959),(265,24025546799),(267,1153060609002766549),(268,1148554810351870127),(269,77380144848956864553386152),(274,1603410117788082217),(275,572025879736836181),(277,114857251076368393546211388),(278,231461559689266),(279,13134568215973757943826),(282,76776087826061569222434985),(283,1603410121479561269),(286,116556621914203),(288,210023768522986),(294,1144052859924807732),(302,2089050),(303,36573142359167619555549221),(305,138552692940891),(306,1008924526313283737),(307,1153061708514386103),(308,563003285439881257),(315,1135035757078741048),(318,11476992165),(319,15238622938635363082263),(321,227055258755094),(323,1121523864859762841),(328,7010587002960048496790),(332,4685738737340367708182),(333,210022828949631),(334,100066833662009),(335,1711436583582261277),(336,100063678767129),(340,1144017671660322879),(341,29017651170518961221894172),(353,139650460467263),(354,117661972283475),(365,70125667494973017951641753),(368,777464126407284140666438107162),(370,8633585178337899618345),(373,1896133105095721112),(374,138553095626845),(377,1148521271623278765),(388,2804179850670448672796),(389,140754468823227),(391,112162871140533),(394,563009331613106212),(395,139101912670389),(396,3173191300486070026258),(398,117660831645847),(399,15704498285),(400,4612176944325768675356),(401,8519557934584655551831410255560756),(403,140754468430005),(404,231452701024309),(405,1058450378587398298),(410,414379000178720836),(411,1715989117987389525),(415,14362042451),(418,9445881514501926035639),(419,228710902317183),(421,131957302050973),(423,1139547610023387289),(425,563016481055899684),(429,1630362445917413455),(430,9372081019710080008285),(431,628948804444726303968747757737),(433,7969957327272919892119),(434,13245735139544649867305),(435,1148554810351870121),(437,1121528812796190873),(441,1085491218543354009),(445,106398016348957236963983437),(455,226511610380409),(457,6247289200000490015721345511735332),(458,16712081633),(459,1711436585461620827),(460,136903493329049),(461,927844889882189994),(464,8560262145932539855043),(467,118761551470749),(469,76775976992453846698991769),(475,1148554810351853737),(477,3136257270044453732370),(479,231461694906476),(482,227054654545955),(489,193520556679237),(490,15034138799),(491,75262642876032423065501846),(492,25636626479),(495,131956429430987),(497,14094897809208430526495),(498,72544109475053029327159432),(499,1032282),(503,968378385771700377),(504,210015244394575),(508,1711496516294647893),(509,140754199945385),(510,119860459299015),(511,972894630520832153),(513,8633918495294772994202),(514,140202094575702),(515,1585329197751697487),(516,14020669548871533035612),(518,7139685508373517074440129433796633),(527,130303403532450),(528,382843905034723349),(534,14757800630218742456355),(536,14021128846213328314451),(538,508965587268452402),(539,9372081033454781374648),(543,12987016795679628206172),(545,117111142949012),(556,115465033918148490453106719),(559,140203773485214),(563,15238762551872810606626),(564,1013428126947401881),(566,1153061708514468023),(578,4612172460519565443146),(588,210015244214319),(594,1531273906789957709),(601,1058449279075770522),(603,12544740816812556042293),(606,1724996317242130517),(607,58492968678424516003266866959299608600),(610,3394583760614552150041),(612,15101255854),(614,14631469139),(618,15385070996816761626652),(619,7896026217646117322837),(620,17114603694),(621,1058448729051619482),(623,17114521774),(624,139653010899158),(625,972894630185476277),(626,1144042963245850720),(628,1053962723825197228),(635,131406673658014),(636,563012082338586660),(637,7969952813777620795544),(649,4612231004014105788445),(651,77078356174458872030478526),(659,1153061708111732919),(660,64685353606639505583521817),(662,140754603065503),(664,9445881522748665897143),(665,123159933780061),(666,1076489516310028442),(676,1139547609352183934),(678,57495702841006671783939808078193844258),(679,1711436585461309485),(682,76170370371003163035762744),(684,633902378470248616775824892084),(685,8892389092256921264297),(686,27718041840),(688,98967322034233),(689,139104396091548),(690,138554573168874),(691,196821104910415),(696,8633886966795557552183),(701,1720444884227678255),(704,196819762470959),(706,486433843424174121),(709,132507192090782),(710,72846488553457668425375913),(715,69827377848412),(716,3210116307782828728345),(717,14130485214428430483497),(718,109416420715180136038219818),(719,1030004500212532057521963474980),(722,136903694672041),(726,67707815720608279433494664),(727,4686036005156035502171),(729,959367338091905177),(730,131957436268703),(731,23891517517),(736,77380144857964063808143528),(737,103366643802266),(739,28991701042),(740,140754200207529),(746,623994322212008072021699067996),(747,138553096568925),(749,75264229390606602075578504),(750,8855491066419040714788),(761,1148557009912447166),(766,841863306497923736609925775414),(768,16711852180),(773,1148557008972816567),(774,209462468468789),(785,1878047777616207907),(789,873787398487720084),(791,8458710699116307488812897407320092),(794,213859441066002),(796,216058464321554),(797,9445881516149381128361),(798,218257487577106),(800,220457182003228),(801,66527701696548),(802,15704514598),(803,6863008549516301975608),(804,544983389372350486),(805,37783101264017017541402649),(806,27716632626),(807,75263639117312591165358229),(808,963875334557728919),(809,213310356422684),(810,216059135492124),(811,217708402933788),(813,222656205258780),(814,1860015785981059107),(815,213860246470686),(816,14020088505349865627685),(817,217708537167902),(818,15975105570906134839331),(819,28454830130),(820,28253503538),(821,130306423758996),(822,3252501),(824,3186967),(825,15385147569556842758197),(826,23576045938027306682605586),(827,3514649),(828,12214247475),(829,11474847708468532912169),(830,3219739),(831,136903493329065),(833,13208832627163129561174),(834,77380661222659848177696918),(836,28723265586),(837,3514711),(839,106663500800151),(840,563016479579480093),(841,13221437476),(842,140203907621051),(844,846776245681070188),(845,3481897),(846,1711436583984865309),(847,9187541526327622066389),(848,3219755),(851,1148554810352132283),(853,959370087005331609),(854,3416373),(855,3449141),(856,140204444623061),(857,103366643761311),(858,3547445),(861,3449143),(864,136905372401817),(865,1531274456545533971),(866,1540281106178498585),(867,3416379),(868,3383643),(871,1153061708313141431),(872,563016481123041336),(874,195720317870121),(875,3416411),(876,27985068082),(878,3252549),(880,3187015),(884,3219787),(891,828761848514101396),(893,544982289659494420),(894,3449173),(896,544986138151632964),(898,3383639),(900,3449175),(908,136903627448473),(909,7896062248093343768728),(913,3514721),(914,9297969753449839927404),(916,1121525512113922216),(917,3449189),(918,1153058408905482393),(920,66527835914278),(923,69826370912318),(924,3383659),(925,3416427),(926,131949919150136),(927,1878102211830980715),(928,3187055),(931,71938096822548198619160739),(934,3481969),(936,1612388733431980139),(939,15704514681),(940,103366442524835),(942,7969952820925654655112),(945,563016481458847800),(953,16108044397),(977,767599599042507517036168462398),(980,8633932013241286017178),(982,17047617661),(994,1139547610023387317),(1012,1139547610493493464),(1021,819747494782476325),(1032,188022595969094),(1069,846776796510625849),(1071,66525956866098),(1074,215509513912350),(1075,2877989338365145890834),(1076,2877989343313283760146),(1077,7158165463547331756181),(1078,139104127639708),(1079,4132435506966810705950),(1082,2809977),(1083,1121523864993964185),(1084,3383607),(1085,136903694557337),(1086,140204713017569),(1087,2804202360970796040210),(1088,196820165550118),(1089,1139541013624758459),(1090,3394592769463074332697),(1093,118761551470754),(1094,11437260579666835947561),(1096,3481957),(1098,102765631471777038054629458),(1099,3481959),(1103,3088741),(1104,140201558532283),(1105,136904969986229),(1108,1630365194897940522),(1111,3383655),(1114,1121496924677259414),(1115,4464382312605236477972),(1118,188022595969103),(1119,69826169684018),(1120,196819963682851),(1122,8121073734),(1123,4612122914325990432821),(1124,8120729636),(1126,3383679),(1127,69827109044280),(1128,1121523865061073065),(1129,3416405),(1132,195721459048525),(1134,824258248953872534),(1135,25703686200),(1137,27918278712),(1140,495441042678890537),(1141,27918327915),(1142,3416445),(1144,563016480049299512),(1145,118761551667395),(1146,1121500773102297238),(1148,1139515171880214682),(1149,1860056470931521615),(1150,195721459277860),(1152,139650796011694),(1153,136903694655657),(1154,3449209),(1155,14497259725),(1157,3416421),(1158,69827109437496),(1159,1153058408301519029),(1162,1148521271623344282),(1163,196821105123366),(1169,25636626511),(1170,1121523865061089461),(1171,1711436585461620821),(1172,873798943896707223),(1173,1558296054712688666),(1175,27505239355246035083657239),(1176,15532572889063620878361),(1177,2877975834164675854366),(1181,17047716080),(1182,210015244214327),(1183,8523817022),(1184,3121273),(1185,25637667056),(1186,8121057316),(1187,968391031162069145),(1189,68727060791364),(1193,8121057348),(1197,195720653922372),(1198,140754468823221),(1199,208915598762044),(1201,1630365194763722826),(1202,188022327386179),(1203,14295400517),(1205,139104396083425),(1206,196821105074214),(1207,1121499673590669476),(1210,210015244656747),(1214,1531274456680013844),(1217,14020507397294648033377),(1219,11364045560524539576356),(1220,1540278906819895321),(1221,4464364296557258154004),(1222,16711491737),(1223,391858251517845529),(1225,196819963797539),(1228,4464548965035050205204),(1229,3449191),(1233,196819963797545),(1235,414377900465750066),(1239,9150544428997608276117),(1242,1080992565509873716),(1243,11363464596172608782377),(1244,1711436584387567645),(1245,563003285909766176),(1246,8523817073),(1247,563016481123303480),(1251,188026622500934),(1256,2877899259225504448536),(1259,1603343596931948585),(1261,230905831235613),(1263,195720653414436),(1264,11363464597822077575204),(1265,5839020082),(1266,1139543212782231701),(1267,3984766966688788135977),(1269,136903627808916),(1270,102266795630643),(1272,140754200436951),(1275,1153061708514156719),(1276,140204444623063),(1279,140204444623001),(1282,75264229462673541089665173),(1283,1049457474862760073),(1285,210015244181535),(1287,27985420365),(1289,972886380290646085),(1293,25636626539),(1294,1711436585126076507),(1296,855787295844130979),(1297,16107167869),(1298,1058450378654703791),(1300,102765631471777038054629427),(1301,11437481256048577101871),(1303,1711436584387518493),(1304,8744810636617775857818),(1305,15385147538217070002205),(1306,1139539911093215405),(1307,132507057873052),(1312,8892375602349900898457),(1314,14021056788617881100317),(1316,210018935758907),(1318,210019204644991),(1319,14362927298),(1320,63145226128560052625094479424172425246),(1321,819747501359702073),(1322,1540278906014588953),(1324,139104395993276),(1326,127557846032520),(1329,102815746965567),(1330,98967321780281),(1331,188022595969046),(1332,7017939052736485233372188291481618),(1336,25300713522),(1338,1531277205324841037),(1339,229253677801525),(1341,116558635663509),(1342,1558296054712672282),(1343,1274554981986754578),(1344,69292946092181662247332874662478839826),(1346,140754199961753),(1348,25302122558),(1350,1153058408100192409),(1351,4132435506966810689564),(1355,38386272807148185243189276),(1356,16107167855),(1359,25637552255),(1360,27506124907062259125338139),(1362,15705137349),(1363,968378385838825625),(1365,229254281846834),(1368,210015244214303),(1369,206720266993785),(1371,218259165700130),(1372,126039962567232326361038884),(1373,229262402215986),(1374,14698496159),(1376,140754200223928),(1377,213860716535842),(1379,208915598680141),(1381,1657386792662081613),(1382,208915598319661),(1384,188022327517206),(1387,131957099847791),(1388,27918327870),(1393,14698602670),(1394,123709353795737),(1396,216059739791394),(1399,208915598368813),(1402,4169446090902021226537),(1404,195721458720809),(1406,7748752016769568865132611423666200),(1407,12544222867120810532893),(1408,1765480878152605755),(1409,14497259589),(1413,139103993036956),(1415,98966449619093),(1417,1121523864993988761),(1420,1121500773102297254),(1422,229253677752355),(1424,178126521458757),(1425,1148521271623344298),(1427,195727567003756),(1428,104466155413658),(1432,1153054010859258016),(1434,3210053249690054672402),(1435,959370087072440473),(1437,195720653479981),(1438,123709488275604),(1440,3136257265096450080786),(1443,66527701671977),(1444,68727597793340),(1445,14316384837781590286364),(1448,1540278906819895327),(1449,68727597662268),(1455,93696436745360302324047897),(1458,1148547110146531482),(1459,1144045709810909342),(1462,1711436583985127484),(1463,1139513522209980564),(1465,229253879095315),(1466,136351656124469),(1467,828762948025729174),(1468,131954214576300),(1469,12544348973408069525572),(1470,1153061708312830135),(1474,1711436583984922653),(1475,117658147291287),(1476,16913399935),(1479,9187325324954648723604),(1480,2804202359321729925138),(1481,8120844338),(1486,391858252256043061),(1487,1008908583192756275),(1489,136903627808964),(1491,136901614280841),(1494,1630365194897940554),(1495,1139515171880214698),(1496,140754199961769),(1498,23576045938032805247467550),(1499,8560262145382448480392),(1500,14295670937),(1502,534854781291855223646099546248),(1505,963872586918969395),(1506,14646948997100780822546),(1509,140204712927420),(1510,66528037658660),(1512,855786744746107034),(1513,824258248618221716),(1514,954852741670437013),(1515,1540278906819960863),(1516,14094852773211485650975),(1517,11363464596172743024660),(1519,94569275646117),(1520,101167216959525),(1524,23019012146),(1525,195720317820963),(1526,11437233557519181594646),(1527,7822248249101296885912),(1528,1540278906618568729),(1529,954862087989067925),(1530,959370086870974617),(1531,103912238424172),(1532,128655411134623),(1533,139104060137653),(1537,7896062248093947863195),(1538,139104395993269),(1539,4612231013362437890104),(1540,64079857665652720261169304),(1541,810737553594581141),(1542,968374537346662553),(1543,1148520721666203814),(1545,129202952257684),(1546,140201558532279),(1552,16107151469),(1553,208923316428892),(1554,855784545655660693),(1557,563009333223899186),(1558,12544200348022960726045),(1559,4612194978517433884722),(1561,102266796671027),(1562,572017631319015474),(1565,102266662002749),(1568,13577312605488510935119),(1569,855787295844196525),(1570,963877533245440151),(1573,227054654545973),(1574,15101239444),(1575,9335137999664885350570),(1576,13135468919956313620525),(1578,4021732515179359797276),(1580,139104395993275),(1581,74961259975859206752632996),(1582,140204713058491),(1584,139101912670395),(1586,846777897163497635),(1587,100065759666233),(1588,136903493345449),(1589,136901614297225),(1590,140754199945369),(1593,71939794188730202393526444),(1594,1148519072331587750),(1595,1878069771338784859),(1597,855784546662473897),(1598,72544109294885952004866184),(1599,113949228451416152755028004),(1600,113262516986039),(1603,855784546259771542),(1604,14497259715),(1606,824258248618221589),(1607,9445881496906249781398),(1610,140204713058485),(1612,64382531563124441716531250),(1614,1765453939111059511),(1616,102815747006615),(1623,10182981076687983411221),(1626,8080547705979137245346),(1637,25637666926),(1638,76775644991592916371964029),(1639,139651869827258),(1640,136351657132089),(1641,12214296627),(1642,206720401080441),(1643,206724830511256),(1644,138554573144173),(1645,139646097408056),(1647,1612350796186705961),(1648,986394983572717723),(1649,16107167865),(1650,1058464122952671383),(1651,846776247090618516),(1653,968380584794800279),(1654,959373385405841557),(1656,1711470125062791260),(1657,8707723493685574607012),(1658,208922913775708),(1666,25637503103),(1670,128651384266808),(1674,8670942610373790417079),(1676,12483518613),(1680,1058463023441027221),(1681,959373384130732181),(1684,114856808138313647308800092),(1685,972894630520987810),(1686,7859231816388424515733),(1687,9408902456310104449197),(1691,828761848514125972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8e1ec89db15f9 0x185417b812909ed 0xb762c4834485a3 0xb7e14786510515) (w 0x1244247893d0411 0x82638a87770f0a 0x822151c7210545 0x108c0418a670e12)) (q (w 0x9fe13f845485ff 0x124c55b84a30cad 0x35c011432f892e 0xbc459483c10656) (w 0x90c3fd40d781c2 0xbdc0ad80d88657 0x2af21a0c12f01c2 0x35e097812d01ae))) (q (q (w 0x2c422343418682 0x35c20140b1816a 0xac07083410016 0x35e08082aa816b) (w 0x792070c30f0b85 0x21431a434186f2 0x1ba443240858cbe 0xd266798c42868b)) (q (w 0xe0e19e871b1229 0x139a1c5c6c50cbd 0x4ec66f43c98d66 0x15cc2f9880c8277) (w 0xd141dc43cf8ad6 0xf766758b76868b 0x1714457870504fd 0x100e09483d684ff)))) (q (q (q (w 0xcf410c81bf025a 0xac19d8402837f 0x13fc1c48ceb09ce 0x86623b84fd1a2a) (w 0x279c35685530b3d 0x5ac121829704c2 0xf3e19283ce84c3 0x6c40d381230189)) (q (w 0x7e40db412394ba 0x153459041b5836a 0x258c2928acb0b52 0x31fc2e641f98ada) (w 0x62c1cb84048807 0x14220c5c829104a 0x10160ae85cd113e 0x10ce1598929051d))) (q (q (w 0x1b6a239c2a51315 0x82c1e98371010a 0x1da4391876712a6 0x151c41c40858b96) (w 0x142608281248903 0xc620a8c151032d 0x1d24286899303ae 0x19ec44645458e66)) (q (w 0xd944d1454d8486 0xfc61f8886e86cb 0x4ea10cc1cf0431 0x201c3eb87ab0496) (w 0x1fac1618579900a 0x1e416080db12ba 0x178414a87e90a36 0x1646032862508fa))))) (q (q (q (q (w 0x1434460835b0631 0x10a421588af0e72 0x275c57a87270846 0x7bc40083198a7a) (w 0x168e032880d0ade 0x1a8c20581e10b55 0xebc31c863d0de2 0x2e445483b3076a)) (q (w 0x1c9c48587390e92 0x45c29d856f13ae 0x168c1238249048a 0x200440684eb0f86) (w 0x2e63e2806503de 0x1fa428d80d5026d 0x35623e85910f8a 0x3542c880b91009))) (q (q (w 0x1eac4058079100e 0x202c23e87e90a36 0x245c55c87328173 0x5ac3eb81850486) (w 0x1eac31285e1052a 0x201c032880d0f86 0x146c05c872d069e 0x189403c847d0fd2)) (q (w 0x6f443f40b99016 0x149412883b5075e 0x35639c864d0a46 0x1ddc47e825b0be1) (w 0x1bfc37e864d1122 0x135a08bc5470df2 0x95409bc8030962 0x1f5c17f87fe837b)))) (q (q (q (w 0x12c4468846b0f26 0x2034400898d0a36 0x10bc02287c31006 0x1e4c26287d683c3) (w 0xdac0f7c41d0962 0x11440081e1153e 0xbfe401880d085e 0x1e14194c3290fad)) (q (w 0x200420e81e105fe 0x6f217fc42f008a 0x78617f81e1131a 0x201a17fc31f0b5d) (w 0x89e0228801044e 0x167a1a7c80d085e 0x90c14b816b0db2 0xdae18287d70f56))) (q (q (w 0xdac5b683290eed 0x200443b841d0f86 0x1684406842f008a 0x1f0a194c34f0a2a) (w 0x10bc022880103de 0x15c32b41ef9006 0x1bf4069843b0236 0x1e4c3d5820904d2)) (q (w 0x12c40f782550fae 0x10bc0228801083a 0x200c0f08329101a 0x74453d8b8e83df) (w 0x13fc19282a905e2 0x6f425e87c30c12 0xbe42588cf503de 0x2004401880d16da)))))) (q (q (q (q (q (w 0x1b020dec42f008a 0x20341b587c3057a 0x10745b681bd0b42 0xd3c21780451002) (w 0xfc427841bd83c2 0x104068801901de 0x46443286690cfa 0xf64247849107ea)) (q (w 0x1b2439186050c12 0x1ddc3b8877b119a 0x107425887eb037a 0x203421780451002) (w 0x66401834f0b42 0x64524819f0ffd 0x66401880d03de 0x342020c0451001))) (q (q (w 0x201a068c03701e2 0x46449940ef924e 0x18241ec89230922 0x1b02078c8cd0d92) (w 0xd3c00c84b7056e 0x12c421786f9083a 0xac444a419f9006 0xbe40cf87c3037b)) (q (w 0x3c437c87710bda 0x107400c82790962 0x6f20cfc803101a 0x1dc42f68cf105f2) (w 0x6440184b10df2 0x124416c864c8033 0x6446686c90c12 0x12c420e819f0596)))) (q (q (q (w 0x10bc0208803101a 0x10630e81be8033 0x67e21785e70aa9 0x2545028a070185) (w 0x30e15b8b1308de 0x13e20cfc561033d 0x201c3e187ab02d6 0x6400788011006)) (q (w 0x6fe27c8806837b 0xac460481e182ba 0x200c21785a5037a 0x11ac061800f1002) (w 0x243c0cf41ef8032 0x7bc1b3861d0082 0x6400780c308d6 0xa5415b85548187))) (q (q (w 0x10bc2f385150bca 0x10430e890f001e 0x2cec0c3419f8032 0x101c1e983550222) (w 0x1b0c02d848f0922 0x266c36487230872 0x1dc43bd872b0dfa 0x12c45b689bb0eee)) (q (w 0x200c0cf8807083a 0x61e00c800f1002 0x10ec02781e104e5 0x12c45b687770dfa) (w 0x61c3e182b1083a 0x3c4008803033e 0x7844b741878032 0x78617c800f1002))))) (q (q (q (q (w 0x1b244038771072d 0x30ec48a80c914fa 0x200c25882f903c2 0x640cf800f1002) (w 0x1772064c483030e 0x30240f0815d0e52 0x2ec42ef8515037a 0x32421788030962)) (q (w 0x1042aa41878032 0x10bc00785e7037a 0xac414a80190192 0x200a020c187056a) (w 0x10400c861d01de 0x19d42a3820a8193 0xdc088893115a2 0x13bc3ff8807080e))) (q (q (w 0x1b24391843b0922 0x1dc43bd86fd0e12 0x187406487770ef2 0x200c25880c30082) (w 0x640078801083a 0x10609b803784f2 0x33d4061c2eb0eed 0x32601b88030962)) (q (w 0x2d44029805b03d5 0x224435a86f906de 0xe0434b87070e66 0x199c2e3864d134e) (w 0x278c5ce816b0db2 0x62029c2970486 0x106020880713fe 0x1f6c3e3860d0315)))) (q (q (q (w 0x231c53f80d080b7 0x13bc4b281130cd2 0x2dec3618a670922 0x1c2436487230876) (w 0x1ddc3b8877b0dfa 0x34620e84b1072e 0x9fc1f98b510cc5 0x1214384811b0416)) (q (w 0x30bc3bb87790ee2 0x3443df83970a8e 0x179c02085a100b6 0x200420e88030962) (w 0x10601b8019001e 0x1bb42b683b90909 0xdbc00281d70a8a 0x266c3a6824f06da))) (q (q (w 0x23b4615894b0292 0x151c27c87770ef2 0x1620e84b1072e 0x1efc00289f90f99) (w 0x6400788011006 0x16e020844d006e 0x12c40a989ff0f25 0x3c400841d1006)) (q (w 0x1a9c4f640d18032 0x4464fb84de81df 0xdc00c80ef01a1 0x30aa068c05b0082) (w 0x201c2a384f90656 0x200420e88030962 0x3be01b8019001e 0x200c2588c211855))))))) (q (q (q (q (q (q (w 0x640078801083a 0x66c5f9811e8227 0xeec15f801301da 0x45c4a5815d0bfa) (w 0x90c12487e309f2 0x3bc28d846b0226 0x34420e84b1085e 0x200401b804100b6)) (q (w 0x1064018019001e 0x69c27b84110b81 0x16e30e89f70a2a 0x1ffc3eb898f0f25) (w 0x3c400841d0fd6 0x18744f889ff006e 0x293c1d240d18032 0x16240ed83e90016))) (q (q (w 0x185416884150436 0x834097830f061a 0x5406889f700b6 0xedc4ff851513e2) (w 0x2e02080190c3a 0x28a202dc42f0191 0xe741cf83eb061e 0x12145de86fd075a)) (q (w 0x178c08387771856 0xaf42b28cf5063e 0x12c42da805b0906 0x3c400841d1006) (w 0x179c0208019006e 0x29c62a405b8016 0x1ddc4ed898316da 0x12c4217843b0dfa)))) (q (q (q (w 0x3c400841d1006 0x10400c82cb04aa 0xaf443d86f7009e 0x13fc0058483100e) (w 0x30c2f640a78082 0x30e21784b105f2 0xdc40180a7041a 0x16c2ca85930062)) (q (w 0x1ddc0c0405b8032 0x3c40088030dfa 0x132064c00b0032 0x14e41ef83fd0bb6) (w 0x2e9c01081d10402 0xda41388b8f04ea 0x32421d8439009e 0x10bc27f80a70186))) (q (q (w 0x200420e88030962 0x10400c8037001e 0x33d2026c05b0016 0x30202dc4b1066e) (w 0x13bc03d804f0262 0x1a0c053ca670876 0x16c24182bd10f6 0x1bf4384899b0e46)) (q (w 0x12c467a87770ef6 0x3c400841d1006 0x7ec01b80410032 0x30ba026c04d0016) (w 0x192c3c7405b8496 0x1c8c053405b80b6 0x1ddc3bd86fd0e12 0xaf42418c230ffe))))) (q (q (q (q (w 0x104005841d0962 0x200c00c800f1002 0x201c02d87ea8083 0x200401b800b009a) (w 0x1044018019001e 0x143eb40418ffe 0xdc00c800f1002 0x164018041089a)) (q (w 0x16002800b100d 0x20342178395044d 0x312002c00500ca 0x298a005c1390126) (w 0x1cfc402401983aa 0x1062608800806f 0x2e22026c0050ff9 0x179c032880d072a))) (q (q (w 0x1423b87fc80b7 0x2ec5d187fe814f 0x16944c687d70f26 0x1c2440080050ffa) (w 0x5ac3bb83690f56 0x29c0df83971296 0x2034007880105da 0x200c2f388071446)) (q (w 0xa5c07c40a780b6 0x143fe8261060a 0x20343d580a70b42 0x71411a83468183) (w 0x179c12a82cb004e 0x142c52a40c3901a 0x20c35c870717da 0x28bc5638b4a818b)))) (q (q (q (w 0x282c32f80c511da 0x1f5c49183d90c0a 0x21a2062c98d0f26 0x2fb44c48bf1084e) (w 0x1e1435d870916be 0x1e4c04189e3018a 0x3043eb8243131a 0x179c21b82950fae)) (q (w 0x29c358880d1006 0x16c00287fd08ee 0x4cc078871c818b 0x73c40082ed0846) (w 0x182450d8933100a 0x9e43f5892307b2 0x159c563840c8193 0x1c8c57c80550306))) (q (q (w 0x1cac357899b11da 0x3243c287830f12 0xadc3d5879302d6 0x200c06180c5046a) (w 0xa5440684770b42 0x16c05386b1086e 0x30e00287fd0bce 0xee176803b03c9)) (q (w 0x33d4062c8ed11d5 0x1fac10c88050076 0x95411a82b7004e 0x179c21b84771006) (w 0x143fe86b1101a 0x33d4062880c8193 0x5d422240c5900a 0xbe465a83c881a3)))))) (q (q (q (q (q (w 0xc447681d50bda 0xc940bc812f15b2 0x77406284ff01a2 0x10dc40682c1013a) (w 0x11dc06485e70d62 0x31612a80050ffa 0x3243eb86b10181 0x29c06187ff00b6)) (q (w 0x30600287fd08ee 0x2b8c1c68a370b19 0x111427f81991a46 0x314176803b03ca) (w 0x1ffc060898d013a 0x29c23b85150186 0x142f388030ffa 0xf8a01dc05b04aa))) (q (q (w 0x1da4391875f119a 0x3062ca84de813b 0x30e5fc8bd10525 0x1c843bb87850645) (w 0x258c1da81f8818b 0x14441098bb48193 0x1b6412980d481df 0x241404e82a281ab)) (q (w 0x11141bc8d2c81f3 0x18243d141078882 0x6c409480c28227 0x30e19e858f09ee) (w 0x45e30d860b0095 0x18ca08dc50905dd 0x248c317411f89b2 0x4de2588b528267)))) (q (q (q (w 0x1b6209cc8f31a55 0x142417b4181884e 0x18a0c3c39b0307 0x33b41644199835a) (w 0xd2c18d406380c6 0x41e64481068337 0x18ba0cfc105000d 0x2ac449188ed15de)) (q (w 0x23b444b88cd1372 0x6b63b087670ebe 0x6f659181d509bd 0x41a0dfc4410385) (w 0x2bfc25f41c388f2 0x776124863c838b 0x339a0f5c3d306e1 0x161c28641ef80de))) (q (q (w 0x49414641f98426 0xabc19e806b122a 0x2cd412481808403 0x8262ba8c408303) (w 0x8361478bef16ed 0x1faa0ccc1990889 0x182430285831602 0x10a42158639101a)) (q (w 0x1d7c326875f119a 0x12a109c5cf02ca 0x1122025c0790c2e 0x8661b084410c9e) (w 0x536403814d1019 0x32210dc80100f2 0x86c3fe422797d6 0x86e2f380b91006))))) (q (q (q (q (w 0x12a11ac04d1015 0x86a025c6170616 0x86e11a804b008a 0x13f4297800d05e9) (w 0x98624e8802849f 0x200a0f3c1e711d5 0x108c0784269943a 0x1ffa139c4a10ffe)) (q (w 0x9fe3c2870914ce 0x1382151c2e90c55 0x13f402d8d2113d6 0x14bc17b42a98436) (w 0x13fc304800d064a 0x1dc446684fd101a 0x200429d8a3704d2 0x19c11d42b580b6))) (q (q (w 0x10441d485bd07fa 0xcec19c858b0062 0x11dc1438c6b01a2 0x16c28a843718d2) (w 0x86c15485e7056a 0x86c23284e080cf 0xde410d844100b6 0x1392033c21b00ce)) (q (w 0x1dc4466860504e6 0xc7c406827904d2 0x79c41b423b9002 0x165c4064269863e) (w 0x9a440288010942 0x86c16580670476 0x20345c4805b101a 0x13f467240678bce)))) (q (q (q (w 0x9a6322880c8477 0x1f0a139c4ff0535 0x13fc3d58807044a 0x203413987831216) (w 0x19c40580db00f2 0x8940e684e0844b 0x86c033880b0172 0x8141a4823e844b)) (q (w 0x816189855f03a2 0x7410282190a01 0x31a423b817b020e 0x89410d80db00f2) (w 0xffa033c0671016 0x60c510417b88f6 0x27ac04f415782ae 0x2c6415b8175025a))) (q (q (w 0xcf410d8157181e 0x1a096c0670096 0x28841eb81050252 0xcf40968293032a) (w 0x36427b400780ce 0x11242ec83610c2a 0xadc0ba80d113d6 0xcf403288f5051a)) (q (w 0x366033821b0096 0x2ca096c3d50f51 0x4b43478b8706c2 0x33ac1b08ba28167) (w 0x86c00380d90166 0x1e033833d00ca 0x5ec394847701a1 0x1c27e804b067a)))))))) (q (q (q (q (q (q (q (w 0x1c27f821b00ce 0x1c634821a800f 0x74082818e800f 0x19e19c817c8097) (w 0x14542b2869f086d 0x86c00784770bc6 0x2ca2059c00700e6 0x13ec05a8ce100ce)) (q (w 0x11dc00384e9003a 0x2cc15882b70436 0x19c605844480cf 0xadc23b84e9003a) (w 0x1c059821b0562 0x1122003c007039e 0x14dc17a830f07c2 0x2ce22f8b6680cf))) (q (q (w 0xbd429c866b061d 0x7441738b8e816b 0x4ac03380b3016a 0x1c27f8d210c56) (w 0x4bc059406789fa 0xec3e140b3800e 0x19c068c80b016b 0x170c441853881b3)) (q (w 0xb9c29c412d843e 0x304c691886d1616 0x36409680310256 0x2ce059800702f2) (w 0x344096c6170615 0x2f6a059c0670166 0x1e1402787c30d5e 0x5ec304844903ea)))) (q (q (q (w 0x4b4630880d07c2 0x36417c80070fae 0xc94059853705ea 0x19e27f84fd00ce) (w 0x13fc059c0490c01 0x19e03380d989fa 0x180427e804905ed 0x7fa024c06709fe)) (q (w 0x3484107412d83aa 0x108c5f48452825f 0x13f40bd80a082af 0x28623284ff000e) (w 0x364050812f0c55 0x28603384ff09fa 0x1f0c3c282430459 0x36c2f9880d153e))) (q (q (w 0x1f5c23280a100f2 0x124003812d1002 0x744083806709fe 0x14d2024c4ff0092) (w 0x13f4059804900ce 0x93c436404989fe 0x1eaa033c4ff1106 0x1f5c3ff880300a6)) (q (w 0x1c3e187fd031a 0x14e024804501b6 0x135a050c0db0f85 0x1c3fe80b3931a) (w 0x14e02480db00a6 0x14c06cc2610ff9 0x14e02480451002 0x4b602480450a65))))) (q (q (q (q (w 0x185c060c0c10279 0x90c14b89b6825f 0x1e1435787c30f56 0x1e454f80070fae) (w 0x14c097880d01b6 0x12dc3e1417985f2 0x1e1437e8045099a 0x1e40bc8719153e)) (q (w 0x4bc406812d01b6 0x19c2ff804900a6 0x1402487fc80a7 0x14e029880b0093) (w 0x12602980490171 0x1eba029c08302ad 0x1e4a033c78b0176 0x200a096c7ff0176))) (q (q (w 0x10742b8412f8942 0x107447441578ffa 0x90c0ab88170f6e 0x7ec11a80db0f86) (w 0x200402480070fae 0x2844054157808a 0x90c45f40a1800a 0x200420e880d0142)) (q (w 0x28600387d7008a 0x202c05086030a91 0x1c643cd40a1800a 0x20dc121849d02a6) (w 0x2e406d80a10f96 0x1f5c20e80051016 0x1144008049000e 0xec40540a18ffa)))) (q (q (q (w 0x240a0bcc0a1039a 0x5e43e180a108ca 0x2e20abc1570143 0x1dda032c0650f5a) (w 0x3c4008a1d03d2 0x1240ab831f0f5a 0x1eaa032c0651006 0x202c06d87c306ca)) (q (w 0x28400387d700ca 0x55c232804903f6 0x19403c823480cb 0x20340f388048143) (w 0x1e4405831f0d4e 0x196050804900ca 0x1d444008c770e65 0x14fc3fe867f00ee))) (q (q (w 0x200c06d880b000a 0x1c40388050f86 0x15f417f40a18092 0x12440286b1101a) (w 0x202c00287fd1006 0x1dc050880100f2 0x16c05c40a18f86 0xec050c0a100b7)) (q (w 0x185c45f880c8173 0x1f5c05082430bc2 0x1ffc2118805000e 0x124039880100ca) (w 0xafc029879281b7 0x1cc40087ff01b6 0x19402480b91016 0x1c3eb80a10486)))))) (q (q (q (q (q (w 0x364059405388ee 0x14c02288010ffa 0x1c050825500ca 0x25d4406405380b6) (w 0x225c19287870a2e 0x1e440387510276 0xec3d5880b052e 0x90c0328049100a)) (q (w 0x16c00387d70142 0x185c560400780a6 0x185c01340498562 0x19602d880280a7) (w 0x1ce197849f0925 0xa74526859b0f55 0x20343f587d70496 0x1eaa050c0070586))) (q (q (w 0x7cc39440b3911a 0x245c40b40b98562 0x205a06dc801093a 0x13c06d843b01ce) (w 0x64c1a681271826 0x1ec46e88f502fe 0x1e1437e899b04fe 0x2ec430b880d153e)) (q (w 0x1e405c818d0e52 0x1144008065046a 0xd1205cc0071146 0x269c44b836d00d2) (w 0x101c1e680cd0cce 0x123c24884ed100e 0x92c33487150e42 0x127400387eb0fae)))) (q (q (q (w 0x1eaa06dc41d00ca 0x1e406d40e791d2 0x147c02282351002 0x228c3fe88a30172) (w 0x1e40fd89a28173 0x284358857881b7 0x1af444b80db046a 0x1f5c12580b9111a)) (q (w 0x28614e80070fd6 0xd6c24682cf0355 0x1b1c39d8bad1152 0x14f439984290856) (w 0x7ec403850f01ce 0xb0c3fe88050d62 0x1fac12580b90142 0x1eac3eb8185000e))) (q (q (w 0x1e540c685288143 0x28415d867f03e6 0x139a050c487000e 0x22d458c8ccf0256) (w 0x1e144cd850f02fe 0x16c003880d153e 0x39e05c81fb090e 0x7842f783bf0eed)) (q (w 0x185c4058cd90942 0x243c492851501ce 0x19405087fd08ee 0x11ac50940a18172) (w 0x14f42d3850306fa 0x2014403843500ce 0x1e40fd801501b6 0x19a43a580051016))))) (q (q (q (q (w 0x199c44b864d0e4e 0x1fac12586890d16 0x107405c87d7000e 0x5603b88010142) (w 0x541fd86171995 0x1f5c12586690f0a 0x7ec20e80070fd6 0x284002880b00f2)) (q (w 0x5605c80771002 0x1945d886170299 0x1440580791002 0xd641f9886680cf) (w 0x1b5c53e848f019a 0x30d43c182530e6e 0xd344068207153e 0xb7c192812b0092))) (q (q (w 0x11c0a18bef1632 0x541588067041a 0x1074405807903f6 0x2842178005093a) (w 0x1c3f580771002 0xe6400ac0b900ca 0x1ec56887fe808f 0x5fc3c288b50e12)) (q (w 0x1f5c1d582690536 0x202c30b880d0372 0x20043fe8005083a 0x2e400387eb008a) (w 0x541cc801518da 0x202c023804c802b 0x2d400ac01500f2 0x9a023c0791016)))) (q (q (q (w 0x1c3f5805b002a 0x17ec35a89868093 0x185c211816b0b8e 0x202c024800f1002) (w 0x1f0c3d582450076 0x1c3f585610ffe 0x14c405404d802a 0x1c3f587c30076)) (q (w 0x1ca01dc01500b6 0xec54640538196 0x1f0a026cc69009a 0x3640a94067802a) (w 0x91402d87930ffa 0x114400818d00ce 0x13600387eb009a 0x134542898d0075))) (q (q (w 0x171418c88048077 0xb943e1404d8f86 0x1c3f587ab009a 0x13602381fb002a) (w 0x149c0268047100d 0x73400788010c2e 0xec0e680490076 0x31c1c88946809b)) (q (w 0x19e01d805b050e 0x19c2ea8b031295 0x333400788010942 0xec232806500b6) (w 0x134003880b008e 0x1363fe8c69002a 0x5400386170ab1 0x14405803b008e))))))) (q (q (q (q (q (q (w 0x11ac2d28027009a 0x16c00387eb0076 0x107461a403b802a 0x11440087fd0ae6) (w 0xec40682c31866 0x11c0038015100e 0x16c28d835e808b 0x1fac0138045008e)) (q (w 0x9e00a805b000e 0x5440580a70f85 0x11c01386030a92 0x17dc29d8584808b) (w 0x1eac002880b0c2e 0x543e187fd099a 0x9c007803b0fae 0xf3c1b24005808a))) (q (q (w 0x11ac053880b0a9a 0xa5c0238807000a 0x1143d580150f86 0x23a2002c03b0fae) (w 0x15ac3ff87ab0846 0x185c0a081a70a5a 0x54002805b1866 0x1f5c003800f1002)) (q (w 0x12400a80d10076 0x2aa022c98d004f 0x12bc17d82fd0022 0x20c2cc888500b2) (w 0x202c00087068023 0x3c400861714ce 0x1ff42e48299101a 0x7d43c980830022)))) (q (q (q (w 0x6743e187ff008a 0xec3eb8005004e 0x1c3f58065002a 0x5646408292800b) (w 0x118427182c8800f 0x8741cd800509ce 0xce41468293190e 0x18ac67080df0062)) (q (w 0x1466b4007800e 0x10ec02b8b408023 0xce407240158872 0x47c30a402783aa) (w 0x67c17b403b800a 0x492022cca105de 0x11e3d481db003a 0x17b2024c0051011))) (q (q (w 0x17343b088ed0bae 0xa4c0ac8196809b 0x12c0044057867a 0x6443d481290a02) (w 0xcf4007829300ae 0x1ea4023811a8097 0x1ed45a387ca808f 0x17343b0873b0a4a)) (q (w 0x166141875e80af 0x12c023815b0089 0x61a022c00f067a 0x3c5be86850442) (w 0x11e015802f067a 0x1b644da825b0099 0x15c05886430846 0x17341b087ff0ec2))))) (q (q (q (q (w 0x200405b82c90e4a 0x303c14a81d30376 0xf5434a8cd9043a 0x3c017833d030e) (w 0x20a2025c005008a 0x13603a86d10c92 0xbc410782f9088a 0xa5403d804b1806)) (q (w 0x11c27a821d181e 0x61c1ea869519b2 0x114007802f067a 0xbe4026404b800a) (w 0x12c15783630706 0x874607829500f6 0x1a5466c804709ea 0xbc19e818707aa))) (q (q (w 0x20240028045001e 0x6fc13b4047800a 0x116c26583610092 0x303c14a804719d6) (w 0x3c0c3821d03a6 0x11e022802f067a 0xbdc28081050011 0xa4c0ca821d05de)) (q (w 0x3c022802b008e 0x143194009867a 0x11e6128174808b 0x2022025c62105b9) (w 0x2eda026c00518ce 0x15e28c801308fe 0x2ca02dc51905b5 0x4423f805b015e)))) (q (q (q (w 0x92c36c86b90ec2 0x200421184170fae 0xc9426784cb001e 0x1fac26587ff0096) (w 0x1440484cf1142 0x4431086148023 0x40c3ff40118b12 0xa24150808c8097)) (q (w 0x161c64e80251456 0x6244c9851107ee 0x195433887410c6a 0x21e450e85510ca6) (w 0x1d9c3af88ed112e 0x172c18183010ec2 0x10ac125827916a6 0xbb4405851f0852))) (q (q (w 0x92c025844d1006 0x180c1258b930fd6 0x963f5800f1002 0xb5416686c705c1) (w 0x1d841b7836d05a6 0x172c38081371726 0x13f4690827080cb 0x2d4c17c8c3b00cf)) (q (w 0xec40fc4075852a 0x1d0431a849506b2 0xf14329825305aa 0x154436b86d9112e) (w 0x1d9c3af83030602 0x173447889bf0ec2 0x147c03287fd00ea 0x200c00788010c06)))))) (q (q (q (q (q (w 0x21c3d540658fd6 0x1b8431a8271055a 0x225c27e86531a42 0x30ec18183010aa2) (w 0x23c44df876705f2 0x10a426680750b9a 0x1f5c03284230856 0x1fac4058801004a)) (q (w 0x44007880305da 0x4440140258b42 0x1962a8803e8023 0x31dc4ed83210bd9) (w 0x172c3b0890511da 0x2004165880b05da 0x1d60088025001e 0x14441fb8a2b0b0d))) (q (q (w 0x1d0455b81891326 0x195c36c889710f2 0x1d843b3875f0ca6 0x173418383050aa2) (w 0x2dd412188f1137e 0x3c40086030fae 0x29944784077800a 0x6f426f82f9004e)) (q (w 0x1944a240798b12 0x12c2e58b5304b6 0x95403b80790ffe 0x4440582ed00ea) (w 0x200428f85a1004a 0x140478809001e 0x137c3088a248023 0x196002851c804b)))) (q (q (q (w 0xb1a03ac0050c61 0x144d74077800a 0x20e0028c5a80f3 0x3342014c0050051) (w 0x140314087800a 0x18e6758292800b 0x64c04a82b3051d 0x1004018408d8992)) (q (w 0x244009800b1482 0x271c2d6408f8a32 0x16c1d4802d06fa 0x48a02dc0130a32) (w 0x1464009808f04ca 0x1fac19d828c811f 0x106c2e5876114ee 0xa5404784790ffa))) (q (q (w 0xa9c3c9809314ca 0x2a242e5408f810e 0xdf423c83e4812b 0x1c1456884570ffa) (w 0xbc148875f00f6 0x1ffc63e8b790b96 0x4c0da81b704ca 0x16c23c87fc8143)) (q (w 0x104443a87ff15a2 0x1ec049803100b7 0xa3c050809104ca 0x1e4c14a808714ca) (w 0x1ffa048c7c3054e 0xa9c3c98265011e 0x23e53280870f86 0xa340438c151285))))) (q (q (q (q (w 0x23c2e5875f119a 0x21c0c98031052a 0x1932047c09114ca 0xe941b4843d04b2) (w 0x234c38281a506fa 0x1ff420d87610ebe 0xa5401685ad08f2 0x9943ff80130b96)) (q (w 0x21c20882a70f26 0x28604787c314ca 0x3c40080d902bd 0x2842e58ce3101a) (w 0xb42d684790ffa 0x4c4018295011e 0xa9c3c982650ffe 0xb63e18a65010e))) (q (q (w 0x1c146718a6707cd 0x1ffc02d85cb0ebe 0xb403d80930062 0x99414a80910326) (w 0x21c3e182a70f26 0x3640e2402d94ca 0x4fa02dc8030ffa 0x114c03d805b08f2)) (q (w 0x234c38287231676 0x1d843af87691216 0x200440384230b96 0x1ffc01680290a32) (w 0x21c14a82650026 0x1f0c153879314ca 0xb630c82668053 0x1cda02dca991189)))) (q (q (q (w 0x203454c828b064a 0x29940c9829518ea 0x1864298408f810e 0x24e30d86ce8123) (w 0x45a050c4630741 0x3c10040a78d2a 0x10e2388042801f 0x8aa055c627042d)) (q (w 0xf0440040b18bce 0x2d61de88008167 0x200205bc4d31001 0x130c40040b98786) (w 0x32e2638800818f 0x2002066c0dd1001 0x126c40040d199c2 0x37624380e881b7))) (q (q (w 0x3aa06fc487078d 0x106c5c940e5890e 0xe6a073c7ff0ffa 0x2014630803103aa) (w 0x2f34209840f1016 0x1bec1b483a311fa 0x91412b82590fd6 0x11fc14a80130016)) (q (w 0x242c3ff87fd0836 0xdf423485cb0ec2 0xa43e182a70f26 0x39a005c08714ca) (w 0x1e4c005837d08d2 0x21c01487c3054e 0x95c5c9400b900e 0x39e1b487c31192))))))))) (q (q (q (q (q (q (q (q (w 0x3a621189bd07cd 0x2c07480e70881 0x201c1be84690ffe 0x1f0c153879308fe) (w 0x293a005c0870052 0x16c40640e7870a 0xa4005808f09b2 0x16e04687fe8017)) (q (w 0x2eda046c4750155 0xdcc23f841701ce 0x2c22685190026 0x29943e182a70f26) (w 0xa9c3c9805b0052 0x1f0c014808714ca 0x303411183ee8017 0x1d8406a875e80b7))) (q (q (w 0x41c2af85fe811f 0xd0423184ff18c2 0x17fc135862a81cf 0x14e406f801f01ba) (w 0xf74149821d175e 0x165427f84fd19d6 0x31ec015802f04ba 0x6a40a8402b8686)) (q (w 0x1ec5e9828f017a 0x1c144be8453009e 0xabc3b0875f11a6 0xdfc1b68334805f) (w 0x704214805281d3 0x195a029c52b091e 0x11e448340eb956e 0x41668c80da8207)))) (q (q (q (w 0x1ca06ec12901b9 0x1b1c17185210382 0x122c02940738dae 0x1b5c39d8073091a) (w 0x5940c4866480a7 0x2dc01840738382 0xab413e411783be 0x23e453d827104ea)) (q (w 0x2df208dc311175e 0x21aa061c6190186 0xf142334005800a 0x48e310846c823f) (w 0x1bca092c53b12d5 0x1fe2093c40b0c7a 0x36a094c7e70012 0x1d3406440cd819a))) (q (q (w 0x5940b686d70e76 0x2f344a987610ece 0x128407c412b8b96 0x34207cc75f119a) (w 0x33b2068c4fd09fe 0x14640d9413798ca 0x34bc27f81068277 0x17fa09fc4df08c6)) (q (w 0x50601184450216 0x184430787470a01 0x724280414389be 0x50e26f82330286) (w 0x1d84403890b046d 0x4c3ae414d9566 0x740a1838709f6 0x1d740d7826e8027))))) (q (q (q (q (w 0xc5c0bb80a1070e 0xd0423180130286 0x33b418b87588027 0x1f0c0a680488287) (w 0x19403c80a10286 0x13741a084190026 0x15a40a040138996 0x5dc009827480cb)) (q (w 0x118c1a08065062e 0x1e63b985028027 0x2cda050c5cb0091 0xb0c49f41418622) (w 0x1240a6c6030287 0x54602682950282 0x1f5c12e827b0095 0x54402680cf101a))) (q (q (w 0x28402c825c82a3 0x5440a6880d0ffe 0x13406782950282 0x64416f40598092) (w 0x11241bc83168143 0x1d42fd414184e2 0x8c0bb80ac829b 0x1aac138826f00e2)) (q (w 0x12402c8295062e 0x7c010804282a3 0xa5469b415382a2 0x55e02c85b300de) (w 0x299a0adc3790885 0x6a4219415f90ea 0x24a4315811d017a 0x55c0b9844906ee)))) (q (q (q (w 0xa542d9806f0d56 0x2f60a8815300b2 0x6c208ec15f0ffd 0x1ec08e8105016a) (w 0x50404a8325051a 0x164024815302a2 0x158c03a40b5852a 0x55e1888bfb0bf6)) (q (w 0x7e0a88153003e 0x54400f83410169 0x2d61a08150803f 0x2120a8c31d0519) (w 0x1fac08e804b04a2 0xfb440188070ffe 0x1dcc0a8833d182a 0x284676835109fa))) (q (q (w 0x97464a80b50282 0x54c05e80ad003e 0x10bc14a80590092 0x4e64a8012803f) (w 0x222c00980770eb1 0x137a009c5fb08c6 0x348413a405985e6 0x8a426f40a189fa)) (q (w 0x7dc0fe81590c1e 0x118c2b48c151116 0x8a05ac34109ba 0x37431540bd8272) (w 0x34546758389000e 0x1e23184fd1a42 0x56a015c02b09bd 0x233412040dd80de)))))) (q (q (q (q (q (w 0x2e4a09cc5d30ebe 0x1dcc34c414199a6 0x414552844082a7 0x7c602813882b7) (w 0x158c2ff415f8092 0x1c40af814d829a 0x17fc29d869882bf 0x9720afc15f0092)) (q (w 0x1f5c1c78705025a 0x1b620b6c15f0092 0x18440a84175867e 0x4de2fd82ad026e) (w 0xf4c4b286d50269 0x4743d586c50412 0x140c3c987ff100e 0x1d7c382889704ba))) (q (q (w 0x1d8448587690e46 0x174c3b3874d1006 0x2f2c29d8049003e 0x5b409b815f192a) (w 0x4a09bc15f0bfe 0x17ec2ff8137016a 0x1240a9815f192a 0x111a009c15f192a)) (q (w 0x11e45fa815d0d26 0x4e024801300de 0x11241b4840504e9 0x17fc29d8049003e) (w 0x4e0098b0b00e2 0x174c3af87050259 0x56c22240b58fae 0xc441618cda825b)))) (q (q (q (w 0x4de00f80490026 0x4dc12e83410169 0x4c18b8049003e 0x4140598170826f) (w 0xc44024801f0892 0x416009831706f2 0xd6432682d9092d 0x1c144088a670102)) (q (w 0x1d7c1e288fb0dae 0x233c19684230ec2 0x1e4c3f587ff0b9e 0x7c1a08105101a) (w 0x4c18b83110092 0x27c0b08448820b 0x133c2688c8f188a 0x186c43e83e90996))) (q (q (w 0x152c042409f862e 0x1b1445e837f026a 0x1c14391881114ce 0x1d7c3b483c5112e) (w 0x201c2e784230ece 0x1e4c40187eb0ffe 0xc44024801f085e 0x325412e83170796)) (q (w 0x4c09b8105013e 0x37400983170682 0x1cf2009c013062e 0x124009880d010e) (w 0x233443c8112803f 0x4c04385cf0ebe 0x1184055409f8586 0x2ac04f80488157))))) (q (q (q (q (w 0x41a00fc01f18b2 0x7658584b3003a 0x42c1898c0b020d 0x762228b0f003a) (w 0x27e00980870271 0x293423a84ff0331 0x1d7c466809f003e 0x203400980870b9a)) (q (w 0x23400f409f8092 0x90c64c401f813e 0x21c2b483e90fae 0x4c3e1887d0406) (w 0x21e00f8bcb05f2 0x21b4085896712a5 0x21f429d8bcb010e 0x2cc2043c049003e))) (q (q (w 0x21c2b1810908e2 0x7c5e5887d0c36 0x172c2ae875e803f 0x27944b540878092) (w 0x236043844914b2 0x242c04381250a05 0x2341b485cf0ec2 0x23602480130016)) (q (w 0x80c43e860b0335 0x2340488bcb014e 0x343200fc013003e 0x23600f80130052) (w 0x24605980d101b5 0x1d42ab85ff18c2 0x1b40a6409f8616 0x11e4081844518c2)))) (q (q (q (w 0x7c04f808c80db 0x2f5c58e8180811b 0x1f0c3ff84231022 0x181410a87050ec2) (w 0x173c3af88cd0c12 0x23400f80130052 0x3414036801c811b 0x234231801f0026)) (q (w 0x4c00f802911be 0x18e200ec80d0092 0x27844f1842702ca 0x1ffc1228b011896) (w 0x17fc17c89230fd6 0x34143048a9f0aae 0x743af88cd0f86 0xa42e787610d5a))) (q (q (w 0x12036c013003e 0x345427f845d190e 0x4b43048a4d064a 0x7941ba8463088a) (w 0xa400e88df022e 0x2360368013003e 0x91423182130805 0x1b404687c30fd6)) (q (w 0x74009801f0052 0x1e6200ec80d0092 0x28d42bb81c30102 0x5fc0ac816f0e62) (w 0x90c3ef833d0526 0x1ec45e837f0342 0x108c5338451163a 0x317412e88211072))))))) (q (q (q (q (q (q (w 0x1c143b388970ec2 0x201a036c5cf0ebe 0x4aa040c01d18ba 0x1e2046c7e10132) (w 0xd4431a86db03d6 0xcf414981590a02 0x1b641218249011a 0x1ec3b48723085e)) (q (w 0x242c3af870514ce 0x173c3b08b1d18ba 0x4c3e1801f0052 0x23600e825d0846) (w 0x108c36c86790f85 0x128c0e5409f84ba 0x2143988635087e 0x5fc01988bd06fe))) (q (q (w 0xcf414984ff09fa 0x10bc58e808d013e 0x108c22887690e46 0x1d7c3828a6700f6) (w 0x2043e1806d04ba 0x4c01485cf0ec2 0x2322019c01d003e 0xcc3ff406d82ca)) (q (w 0x16403240338092 0xd04630846318ba 0xce00e803301ce 0x37c083855f027d) (w 0xd0423184dd09fe 0x32403c405984ba 0x19640288070ee6 0x1ee2158aa10355)))) (q (q (q (w 0x15fc1ad854300a5 0x18642fd82f900f6 0x2014039858100ca 0x1dac3eb8803085e) (w 0x2aac39d86d70d8e 0x1d343f586d904ba 0x1ab46288767112e 0x30cc2e687611216)) (q (w 0xa400e87c30066 0x162029c013003e 0x12c029805989fa 0xcc00e825d1866) (w 0x89c44040538026 0x1d34402877300f2 0x314402c8807112e 0x242c35686d70e76))) (q (q (w 0x12c3b08767005a 0x1fac40182450b9a 0x1f0c12e842f00a6 0x7c0148033003a) (w 0x772009c0490026 0x29ec518401d848e 0x4c3fe401f97aa 0x12e20e84a48067)) (q (w 0x7a029c4db0061 0xc445b7826f0572 0x1660638030803f 0x19620e84a91859) (w 0x1ffa039c01d0cad 0x29dc20e841b0082 0x1f0c00585d30ec2 0xcc6028c590fd6))))) (q (q (q (q (w 0x55c03cc049010e 0x20618885f880f7 0x1ec042c0290271 0x21203dc0790696) (w 0x1e403a807b0102 0x21945748b9280f7 0x181c16b81c10103 0x23344548ab10af6)) (q (w 0x172c3b0875f0e76 0x201440387eb00c2 0x20343fe880315ae 0x124009807900f6) (w 0x2574014890c80c3 0x1e403a880d1532 0x2032030c04900c2 0xdea03ac0490eae))) (q (q (w 0x155c5fd407b895e 0x21603a80610286 0x1d8449186230101 0x2062e7875f119a) (w 0x90c30483310666 0x23343fe87d70f86 0x21401485cf0ebe 0x216406801300f2)) (q (w 0xc401180b90199 0xbc417a833b03a2 0x34404884db18c2 0x13fc03183d4811b) (w 0x2cc01084fd18e6 0x87462740638116 0x84046806318e6 0x15ac2ab808b0166)))) (q (q (q (w 0x233404a83250c0a 0x203403c85cb0ebe 0x202010c06100ea 0x8401487c3048a) (w 0x1d7c4668ab10932 0x1ff440687eb0b96 0x1e40098085011a 0xd12010c04900ea)) (q (w 0x123c1ec892306aa 0x2334391807b0872 0x1da404e88d30dae 0x172c20e87610ebe) (w 0x4c3fe880301b2 0x8403a851f00f2 0xc9a010c049101a 0x107404480618c36))) (q (q (w 0x18e010825d0066 0x13c3ce815d17a5 0x94c21d8015128a 0x35436c80170952) (w 0x234c20e83c51082 0xecc093407584ba 0x256c5d6825306da 0x1d42d388051726)) (q (w 0x1cec3a683c50096 0x1d9c3af890b11a6 0x1ff420e85cb0ec2 0x18c049856b04ba) (w 0x13ac00980610fd6 0x8443e853b180a 0x574646879280c3 0x141412980150876)))))) (q (q (q (q (q (w 0x1b641e280170952 0x1d7c047890b11a6 0x18200ac41d0ec2 0x5e010861b12ba) (w 0x2fec5c8801f0f65 0x1f7c2548b7301c6 0x216c02789990876 0x234c025831116de)) (q (w 0x256c1b68bcd02ba 0x10742e587611216 0x8412e88070066 0x20143f580170026) (w 0x7c20e8140803f 0x3254010825d0066 0x3c08d401f8042 0x840098311067a))) (q (q (w 0x1fac2b68014801f 0x1ff42e58773100e 0x8464a880504ba 0x5600f800f0026) (w 0x5c12e801301b1 0x1a44e8401f8042 0x2942778b5101ee 0x10743eb80b50ffe)) (q (w 0x1d7c3828767112e 0x172c3b48723080e 0x13c1388295003e 0x4412e8807017e) (w 0x5c4018021002a 0x4f2030c3110066 0x78c22f8061004a 0x9600a80210622)))) (q (q (q (w 0x4c3fe841d0111 0x96012802104ba 0x1e42030c0171005 0x13bc0b48131005e) (w 0x1c8c3af87050fde 0x1d84469843b0ed2 0x5a4497402f883a 0x1ffc08e84ef14fa)) (q (w 0x3c13c83d5005e 0x1c8c3af87050dae 0x1d84469843b0ed2 0x7c01280170b96) (w 0xcc010825d083a 0x394086402f80c2 0xab45ef841f0136 0x21b4138827500d6))) (q (q (w 0x149c01585f50abe 0x234c21d804f005e 0xcc20e85cb0ec2 0x8400a825d003e) (w 0x124012800f002e 0x1f64121885e801f 0x92404c822e802b 0x54032864d0486)) (q (w 0x1d843af890b11a6 0x191a00ac00b0ba2 0x4c16280150d2a 0x1f0c005825d0c06) (w 0x84265800f0042 0x5e30d830a802b 0x132c2e882c514e1 0x4c00a80171866))))) (q (q (q (q (w 0x3c010800b0c06 0x4c55d8760802b 0x29c3f5824504ba 0x8400787c3002a) (w 0x124007800b0ba2 0x10846258392802b 0x266421c824309aa 0x12c40180d90fae)) (q (w 0x19420e86ad0ebe 0x173c3b088d30ffa 0x179c01487c304ba 0x3c00a80210026) (w 0x12740748a80802f 0x9145cf82491786 0x4401680c30db2 0x234c12e8065083a))) (q (q (w 0x7e010800f0f86 0x312c4ef80730725 0x13541dd836d100e 0x29d43618439003e) (w 0x1074032880301b2 0x234c35687050066 0x173c3b0875f1216 0x1f0c12e80130bce)) (q (w 0x3c00a80290042 0x1b62007c049002e 0x4e3f187cd0486 0x202a00ac6c51265) (w 0x1743b04017801e 0x97c464401f8b96 0x2b0c5c982491682 0x242c34888d90ca6)))) (q (q (q (w 0x172c3b088ed159a 0x862e987610c46 0x19d40b582a500a9 0x2cd4317845501de) (w 0x2c745ec82430492 0x2b3438286ad1726 0x844491876111da 0x1d9c44b875f119a)) (q (w 0xdc403640258b96 0x6c32986df0c6a 0x23c407f88b68053 0x109c014402b860e) (w 0xd6422c4029884a 0x194c3178a690c6a 0x436b869d0c12 0x8444768acd141e))) (q (q (w 0x1a74020402d963a 0x5c0058020805f 0x8602487fd0f86 0x14142db81ed0555) (w 0x90c09440338202 0x1d843af86d91896 0x54304404b801e 0x1b64124802c802b)) (q (w 0xa4012402d8846 0x5ac51987ff0053 0x23b4566842f0f56 0x11c223404f941e) (w 0x68c264817f0672 0x282c35487d70462 0x1fac01781330caa 0x242c0b5850706d2)))))))) (q (q (q (q (q (w 0x16844768acd0002 0x3c2308a0f0422 0x1a6c010804f0f56 0x1d7c4668767112e) (w 0x1f0c51185cd0ec2 0x1822017c80d002e 0x2bbc4918a0f152e 0xc0c289404791da)) (q (w 0x1d7c4668761008e 0x7b4282404f8b9a 0x132202ac5530bd6 0x282c2c587d7004e) (w 0x20143ff862f021e 0x1fac0b1802d0d3a 0x13ac217804f0f86 0x242c47680550e0a))) (q (q (w 0x1d9c44b89230ec2 0xb62e6875f119a 0x31c30480190061 0x1fac40280cb01a2) (w 0xb43e1800102c6 0x23343b084eb085e 0x8440685cd0ebe 0xa200cc017005e)) (q (w 0x1d8450788ed159a 0x171401240298b9a 0x35a012c0290056 0x16dc0b2810101d6) (w 0x1d8c33988fd0bd6 0x23b4566890b0a8e 0x2132014c5cd0ec2 0x6412680291446)))) (q (q (q (w 0x13ac010842f002e 0x12c2e94019801e 0x4412e88290846 0x643e184cb001e) (w 0x141433081748057 0x974471890b11da 0x4440aa402d8f86 0x1884015831f005a)) (q (w 0x19ca00cc0190022 0x2d92009c0130a8e 0x201a015c33d1806 0x1f0c00c80170052) (w 0x66010842f09d6 0x18d2012c0251041 0x1974283805106ae 0x1284078402d82d6))) (q (q (w 0x11cc0168cae805f 0xee4249402d8b8a 0x26fa018c4290942 0x17a025c551096a) (w 0x740688351041e 0x1fac3eb86d9005e 0x45a00ec00f0002 0xb401887ab004e)) (q (w 0x4640e384ff003a 0x1fac3eb856b064a 0x24343048a1b100a 0x84449186d70d5a) (w 0x4cc50586530002 0x1d7c4668767112e 0x196c35286570cda 0x154507801b0dda))))) (q (q (q (w 0x17343b088ed1216 0x28bc401401b9006 0x762e6876111da 0x6e00e842f0035) (w 0x6c0128a8f09e5 0x283c00e8133022a 0x242c2d0842f00aa 0x1da4391876111da)) (q (w 0x23343b388971246 0x3c40585cd0ebe 0x64010880d0f86 0x20da00dc00f1276) (w 0x23b418f8a1d02c6 0x17343b0880b003b 0x97400c8021085e 0x3c00d80110f86))) (q (q (w 0x53c10a81c6804b 0x5940c489930502 0x4c3f185c5156e 0xbe43528825037a) (w 0x17b432b865b007e 0x12c50e83971a52 0x21e43b388970942 0x242c02a80010ebe)) (w 0x17343b088ed0d3a 0x628f87c304ba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,631421964255501249253049376824),(2,7859186774344568422549),(3,42207755764806536052177070559291703387),(4,1148556459149582519),(5,12080586809),(6,873801142919995547),(7,253),(8,17114734827),(10,63477573697278458053409381212286730265),(11,124),(12,123707138711608),(13,139650057314360),(14,126039150779926629648597045),(15,563016479982395416),(16,1736884),(18,132503231733816),(20,37783396483982539509661749),(21,77077691934020390253617321),(25,107598382874818615370743869),(26,13909417057455664980053),(27,1878129699823460477),(29,9408974516655337488558),(30,1270046982970499095),(32,15101255770),(33,123709353722012),(34,141304157569248),(35,15386305002358799032348),(36,120),(38,12215058489),(39,4686036011202208292920),(41,8670897558983346995354),(42,208931101057069),(43,72846082630499260366659737),(44,123706736361562),(45,968374537346736281),(51,1058463023038398645),(59,101717040758936),(65,7859159752197920850084),(67,2081008),(72,129206375112794),(75,873798943896756375),(80,1058463023038374052),(81,215511863255070),(86,92369178271801),(87,100066833408057),(88,14020579461491594338364),(89,129206375243866),(91,14430101594),(93,1540281106178695193),(94,7969952806080502579356),(96,1153061708111732923),(98,15495837047794686459956),(99,15101190234),(101,15100797018),(103,118211795656857),(104,129205166891098),(105,1531292598487629901),(107,29017651170518961222033452),(109,13557252186),(110,117111747158169),(112,918837140468916378),(124,13909417057455665012760),(126,6896328777757587974243245244186668),(139,14429831258),(143,15238762551873884405819),(144,67706893401418442776707220),(145,140203907621047),(151,123153691680859),(153,1032557458388221129003198824476),(157,8892159402627806052516),(161,1144016572148342905),(179,22971509232241996432949276),(197,14020660535081114017878),(214,1697926886896443451),(235,1657521483037900879),(236,6369414459848786694579663816376346),(247,959370086871015577),(261,233653805088815),(264,210030746918959),(285,129207046168727),(286,116556621914203),(302,2089050),(305,138552692940891),(306,1008924526313283737),(318,11476992165),(335,1711436583582261277),(337,58639949758828816805052564),(354,117661972283475),(388,2804179850670448672796),(391,112162871140533),(394,563009331613106212),(399,15704498285),(425,563016481055899684),(430,9372081019710080008285),(453,117580653940344504654872601),(467,118761551470749),(482,227054654545955),(508,1711496516294647893),(516,14020669548871533035612),(534,14757800630218742456355),(536,14021128846213328314451),(559,140203773485214),(576,1080987064260730976),(588,210015244214319),(612,15101255854),(620,17114603694),(621,1058448729051619482),(679,1711436585461309485),(685,8892389092256921264297),(691,196821104910415),(718,109416420715180136038219818),(729,959367338091905177),(731,23891517517),(737,103366643802266),(789,873787398487720084),(791,8458710699116307488812897407320092),(797,9445881516149381128361),(800,220457182003228),(806,27716632626),(809,213310356422684),(810,216059135492124),(811,217708402933788),(827,3514649),(842,140203907621051),(848,3219755),(853,959370087005331609),(867,3416379),(872,563016481123041336),(875,3416411),(876,27985068082),(878,3252549),(891,828761848514101396),(896,544986138151632964),(898,3383639),(913,3514721),(925,3416427),(927,1878102211830980715),(934,3481969),(982,17047617661),(1074,215509513912350),(1084,3383607),(1093,118761551470754),(1099,3481959),(1126,3383679),(1129,3416405),(1142,3416445),(1144,563016480049299512),(1152,139650796011694),(1154,3449209),(1157,3416421),(1169,25636626511),(1173,1558296054712688666),(1183,8523817022),(1184,3121273),(1186,8121057316),(1199,208915598762044),(1206,196821105074214),(1214,1531274456680013844),(1225,196819963797539),(1244,1711436584387567645),(1247,563016481123303480),(1285,210015244181535),(1287,27985420365),(1294,1711436585126076507),(1314,14021056788617881100317),(1320,63145226128560052625094479424172425246),(1321,819747501359702073),(1331,188022595969046),(1363,968378385838825625),(1368,210015244214303),(1394,123709353795737),(1399,208915598368813),(1404,195721458720809),(1427,195727567003756),(1434,3210053249690054672402),(1435,959370087072440473),(1438,123709488275604),(1444,68727597793340),(1449,68727597662268),(1462,1711436583985127484),(1474,1711436583984922653),(1500,14295670937),(1506,14646948997100780822546),(1520,101167216959525),(1530,959370086870974617),(1531,103912238424172),(1539,4612231013362437890104),(1552,16107151469),(1553,208923316428892),(1574,15101239444),(1600,113262516986039),(1641,12214296627),(1642,206720401080441),(1658,208922913775708),(1666,25637503103),(1680,1058463023441027221),(1685,972894630520987810)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x7400080291071 0x1f0c12e8021085e 0x942e687610036 0x6007880b0032) (w 0x98a009c00f0089 0x3c2044019801e 0x76007835c8037 0xea010c00f0315)) (q (w 0x3c0044025801e 0x34406380528013 0xd43ff400f8196 0xa64b68822804f) (w 0x4ca016c41700ad 0xbe47689b91562 0xc602383031709 0x24ac533803d09dd))) (q (q (w 0xa1403f80a2806b 0x16201dc1891326 0x129c409403d8196 0x201fca1d0bd2) (w 0x954000c0490016 0x200c0d685ca8017 0x312022c7eb101a 0x11400b40478942)) (q (w 0x2032025c041008b 0x12e3f5804b009e 0x2f2028c547164d 0x14e000817702e6) (w 0x47a025c04b002d 0x35c1b686530862 0x26fc2f585030606 0x242c47680550ebe)))) (q (q (q (w 0x2db202bc5cd0ec2 0x114202cc00b01fa 0x17638283c5166a 0x764171814b0a21) (w 0x1f402e85c5089e 0x200c57287930152 0x23c407f80f501f6 0x219409986a10606)) (q (w 0x15c2a087ff1562 0x12c3f5804f005e 0x1da433b8a0f0d8e 0x1d8448588ed00aa) (w 0x1d9c44b89230422 0x42e6875f119a 0x4cc14f87fc805f 0x15401787eb1562))) (q (q (w 0x242c4768897119a 0x17343b087670ebe 0x11a017c017101a 0x15418440478016) (w 0x26fa027c00b0097 0xbc12e831f025e 0x176572800080af 0x188420b863b09b1)) (q (w 0x17e017801100ae 0x20a030c0cf0001 0x14144af815d05f2 0x23b4485831f0fe6) (w 0x108c36c8cd30002 0x17c12e80610ffe 0xbc00880570246 0x15a031c5cd0ec2))))) (q (q (q (q (w 0x15e01780110246 0x1d840178011006d 0x17c031805700ee 0x26fa01bc5cd0002) (w 0xdc017825d0032 0x5c0178011063e 0x15e11e8c22806f 0x17e2e6876111da)) (q (w 0x23b4031c12f1845 0xbc12e85cd0ec2 0x201a032c017006e 0x11840284069806e) (w 0x82c1c587fe80a3 0x225c3a6854703ae 0x1443af87050ece 0x1d843c9890b04ba))) (q (q (w 0x1a43f5854f0ca6 0x12b4255806500ba 0x17343b088ed1846 0x146017825d006e) (w 0xdc017805f04b9 0x2017c01700a2 0x642f440379772 0x14660388028033)) (q (w 0x5cc02182390275 0x11c444583a70322 0x10e01782950002 0x23b446680310fd5) (w 0xc62e587610ebe 0x102021c0430089 0xc6022880d0062 0x2bbc5588a450265)))) (q (q (q (w 0x23b43f587ff0ffa 0x1d7c44b88cd11a6 0x20342e587610ece 0xc600b80430062) (w 0x10e000805b0991 0x12645588a0f14a1 0x234c3f587fd15de 0x1d7c466892311da)) (q (w 0x17400b85cb0ec2 0x2b440680430ffe 0xc601780450062 0xc601881431019) (w 0x21a01fc941007d 0xc9449f40318062 0x2d245f089448087 0xc7c01f40458002))) (q (q (w 0xc402b825c80b7 0x15e2e5876111da 0x11200cc9410031 0x4418f802f052a) (w 0x3484626405f8062 0x1cfc031880509fa 0xa542e5876111da 0x17c017803104ba)) (q (w 0x17c02b8001002e 0x404025402f802e 0xc7c67a86d10b6e 0x242c476802f0596) (w 0xc600585cd0ec2 0x15e46988ed00b1 0xbe418780910161 0x172c3b088ed005e)))))) (q (q (q (q (q (w 0x10c17840598002 0x3414021c02f01a2 0x172c3af88cd00b2 0x195c01c8bc480bf) (w 0x154c36c897d01a6 0x74162801b148a 0x234c476805f1056 0x2c05285cb0ec2)) (q (w 0x45dc82650ffa 0x45dc87fc8037 0x170c48082f0803b 0x2ee400d803980b2) (w 0xfe4000802f01a2 0x742e5876111da 0x7602c80428037 0xe601780d10071))) (q (q (w 0xb202cc1490db1 0x6e00d8041018e 0x36c01e80b301c1 0x5a016c00101a2) (w 0x7c3fe401b8036 0xbe40978b52807b 0x17e00082b9166e 0x17c01ec0a50079)) (q (w 0x2b943fe405f8036 0x17c052801f0002 0x320200dc0170036 0x41578aa7016e) (w 0x7c0138802803f 0xbc01b85cb0ffa 0xe418f8050803f 0x12a013c0af0ffa)))) (q (q (q (w 0x40401782cb0b6e 0x9a028c00b0bd2 0x7e00d8037003e 0xbc35580dd061d) (w 0x200a013c03d0002 0x2bc05285cd01f2 0x203400d801f004e 0xbc165804a803f)) (q (w 0x172c3b0890b11da 0x12e4005831f1692 0xc7c5a481010066 0x242c275802f001e) (w 0x10a007c5cb0ec2 0x3c5a98cf505f2 0x20342e5876111da 0xc7c028400f803e))) (q (q (w 0xbc016831f0da2 0x173c3b088ed1216 0xc7c18a4027815e 0xbe4225836909fe) (w 0x16cc35586f702ba 0x4157806f08ea 0x7c00d800f007a 0x10e02e801e801f)) (q (w 0x3c00f803d004d 0x3e00b80430036 0x6e0008bf703dd 0x57450e8353106d) (w 0xbe43b08bf511da 0x6c05786d10b9e 0xc7c017800904ba 0xfc000800f0022))))) (q (q (q (q (w 0x3c008825d063e 0x3c0178695002e 0x6e1568000801f 0x200fc26d0001) (w 0xc3c000402780e2 0x10e1378000807b 0xc22025c55b0001 0x2c0b340518016)) (q (w 0x17e69080008017 0x2031cd2b0001 0x284000406580ce 0x6003800080cf) (w 0x1e007825d0f59 0x16a034c00f0f59 0x18400380690182 0x4e0078013005e))) (q (q (w 0x7c424783d10c81 0x17b421180f30d02 0x8450e892b006a 0x3c01782cb0942) (w 0x23b436b87050e46 0x1d843af87690902 0x4c00785cb007e 0x3082009c037000e)) (q (w 0x64003400f801e 0x5c007801300ba 0xf42e18116800f 0x482007c09101a2) (w 0xf401182f1004e 0xb4025809101a2 0x201c009c02f000e 0x17c1514019863e)))) (q (q (q (w 0x8ec27e8065051a 0x19a010c01b09fe 0x2cf40298043003e 0xbe4023880308c2) (w 0x18bc07684ad11e2 0x1f5c49185531416 0x225c4828761101a 0x17343af88cd0ece)) (q (w 0x64017831f0042 0x248c1088014803f 0xb2c40687930ffe 0x1ffc05d8007005e) (w 0x7c011c0070f26 0x1d7c44b88cd0e0a 0x7e00c85cd0ece 0x1c01780210099))) (q (q (w 0x233438280228043 0x172c3b3875f112e 0xc7c00f80210047 0x4440340198032) (w 0x662a3831f0032 0xda422084611005 0x242c4df84a10a06 0x7e66a804d0ec2)) (q (w 0x64010c01b0089 0x19042168058804f 0x141402a85b70016 0x23b42f581011216) (w 0x33540268761137e 0x10bc0ce8007004e 0x7a013c44d0032 0x6400380270042))))))) (q (q (q (q (q (w 0x7c0118012803f 0xc1b84013810e 0x141432b800b0dba 0x40421780550a06) (w 0x200c25a89bf0bd6 0x242c476804d137e 0xe0038cd50ec2 0xcc21180291055)) (q (w 0x524326800309d6 0x154282800b028a 0x225c2f581010b6e 0x1d9c3af890b11da) (w 0x13466a89bf0ec2 0x4c010842f000e 0xe00f8019033a 0xa34012809708bd))) (q (q (w 0x13fc19e802b09fa 0x2092009c0110036 0x108c3eb87970076 0x2c32a81490c9a) (w 0x21e4003850500aa 0x9744df84ad0956 0x1d7c3b3889711da 0x33543b0890b009a)) (q (w 0xbc0088013000e 0xc00f8019033a 0x108c244859c8027 0x2c0a481470c9a) (w 0x12b4255850500aa 0x1d7c48588ed0e76 0x13466a89bf0ec2 0x1c01780130012)))) (q (q (q (w 0x97400f8019033a 0xf6c02b40038006 0x2d4c380876103e2 0x129c01782cb0b96) (w 0x23b425385e9083a 0x13a005c5cb0ec2 0x23b467a84bb0972 0x172c5a487611216)) (q (w 0x4e18f802f0596 0xb401c84db022d 0x66017800301a2 0xc00dc00b0ff9) (w 0x203200cc019003f 0xc017802d003a 0x1ff200cc0190046 0xe00c80030026))) (q (q (w 0xe001801f04b9 0x14315800d0001 0x1c27f823b09fa 0x192000c02f001e) (w 0x1dc05688f105f2 0x40978003000e 0x6017800f0006 0x118427f84fd00c5)) (q (w 0x9f403340018002 0x244068803d05ea 0xbc00180010046 0x16406801d0003) (w 0x36000801b0082 0x16017802d0009 0x159c10880bb0029 0x203c44b88cd0e0a))))) (q (q (q (w 0x1d9c3af8795103a 0xbc16585cb0016 0x40068005000e 0x1c05680308003) (w 0x13a000c0010006 0xc7c2f5802f0596 0x26fc25684ab0022 0x1d84476890b04ba)) (q (w 0xbc0048a530b9a 0x4418f8003000e 0x142002cc210002 0xbc16587ab15f2) (w 0x26fc2f584ab095a 0x242c47680ad000a 0xc00385cb0ec2 0x12400b800104ba))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1799 100)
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
  have u51 := (R (R (R Z4096 u32 32) u96 96) u115 115)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4093 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1102 70),(R u111 (R u71 Z2002 71) 111),(R (R Z3210 u110 110) u122 122)⟩,⟨Z481,(R Z1344 u59 59),Z2268,Z3446⟩,⟨(R u6 Z653 6),Z1490,(R (R (R u113 Z2537 113) u114 114) u115 115),Z3713⟩,⟨(R u51 Z902 51),(R u51 Z1763 51),(R u51 Z2819 51),Z3881⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4124,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),(R u57 Z2074 57),Z3298⟩,⟨(R Z525 u67 67),Z1385,Z2332,Z3519⟩,⟨(R u71 Z720 71),(R Z1531 u96 96),Z2710,Z3760⟩,⟨Z956,(R u100 Z1846 100),Z2859,Z4030⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4158,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1215 u72 72) u96 96),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3327⟩,⟨Z576,(R Z1422 u96 96),(R u111 Z2409 111),Z3579⟩,⟨(R (R Z790 u72 72) u96 96),Z1576,(R u50 Z2758 50),Z3818⟩,⟨Z1022,Z1886,Z2910,Z4049⟩⟩,⟨⟨Z450,(R Z1291 u58 58),Z2250,Z3384⟩,⟨Z622,(R Z1452 u61 61),(R u111 Z2429 111),Z3642⟩,⟨(R u50 Z849 50),(R u113 (R u65 Z1676 65) 113),Z2793,Z3859⟩,⟨(R u6 Z1060 6),(R u70 Z1938 70),(R (R Z3101 u122 122) u123 123),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4099 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1113 7),Z2025,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨Z493,(R Z1348 u59 59),Z2281,Z3477⟩,⟨(R u70 Z673 70),(R Z1502 u32 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3719⟩,⟨(R u51 Z913 51),(R u100 Z1777 100),Z2834,Z3885⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4130,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1158,(R u57 Z2081 57),Z3307⟩,⟨(R Z550 u44 44),Z1395,Z2336,Z3546⟩,⟨(R u111 (R u71 Z727 71) 111),Z1546,(R (R Z2725 u49 49) u61 61),Z3776⟩,⟨Z980,(R u100 Z1850 100),(R (R Z2881 u52 52) u64 64),Z4034⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4162,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1226 57),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3337⟩,⟨Z580,(R Z1427 u96 96),(R u111 Z2413 111),Z3596⟩,⟨(R u1 Z800 1),(R Z1582 u96 96),(R u50 Z2765 50),Z3827⟩,⟨Z1031,(R Z1901 u69 69),Z3052,Z4055⟩⟩,⟨⟨Z457,(R Z1295 u58 58),Z2256,Z3403⟩,⟨(R Z630 u69 69),Z1457,(R u111 Z2433 111),Z3663⟩,⟨(R u50 Z858 50),Z1693,(R Z2802 u114 114),Z3863⟩,⟨(R u6 Z1071 6),(R u70 Z1950 70),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4114,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1127 7),(R u100 Z2043 100),(R u111 Z3247 111)⟩,⟨Z504,(R Z1373 u123 123),(R (R Z2299 u47 47) u61 61),Z3496⟩,⟨(R u7 Z688 7),Z1514,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3733⟩,⟨Z926,(R u100 Z1835 100),Z2841,Z4018⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4136,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1187 u8 8) u32 32),Z2122,(R Z3315 u96 96)⟩,⟨Z556,Z1405,Z2341,Z3568⟩,⟨Z739,Z1552,Z2736,Z3784⟩,⟨Z998,Z1863,Z2896,Z4039⟩⟩,⟨⟨⟨Z424,Z4166,Z424,Z424⟩,(R u57 Z1234 57),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3353⟩,⟨(R Z601 u5 5),Z1431,(R u111 Z2418 111),Z3610⟩,⟨(R u65 Z821 65),Z1640,(R u50 Z2770 50),Z3833⟩,⟨Z1039,(R u6 Z1915 6),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4061⟩⟩,⟨⟨Z466,(R (R Z1318 u89 89) u122 122),(R u100 Z2260 100),Z3422⟩,⟨(R u6 Z638 6),(R (R Z1477 u89 89) u125 125),(R (R Z2459 u47 47) u64 64),Z3690⟩,⟨Z872,(R (R Z1715 u2 2) u36 36),Z2809,Z3873⟩,⟨(R u6 Z1077 6),(R u7 Z1968 7),(R (R Z3183 u58 58) u61 61),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4120,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1144 71),(R Z2061 u72 72),Z3292⟩,⟨Z516,Z1378,(R u111 Z2317 111),Z3510⟩,⟨(R u7 Z700 7),Z1526,(R u100 Z2692 100),Z3749⟩,⟨(R (R Z948 u67 67) u115 115),(R u100 Z1839 100),(R Z2854 u115 115),Z4024⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4143,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1202,(R (R Z2138 u44 44) u58 58),Z3319⟩,⟨Z567,Z1415,Z2346,Z3574⟩,⟨Z772,Z1571,(R Z2750 u125 125),Z3801⟩,⟨Z1003,(R Z1875 u5 5),Z2906,Z4045⟩⟩,⟨⟨Z437,Z1272,(R (R Z2196 u47 47) u59 59),Z3376⟩,⟨Z612,Z1440,(R u111 Z2422 111),Z3629⟩,⟨(R u113 (R u65 Z834 65) 113),(R u1 Z1653 1),Z2782,Z3840⟩,⟨(R Z1051 u69 69),(R u6 Z1923 6),Z3097,Z4066⟩⟩,⟨⟨(R Z473 u66 66),Z1322,(R u100 Z2264 100),Z3439⟩,⟨(R u6 Z647 6),Z1481,Z2481,Z3707⟩,⟨(R (R Z894 u66 66) u114 114),(R u100 Z1730 100),Z2814,Z3877⟩,⟨(R u70 Z1095 70),(R u71 Z1988 71),(R (R Z3206 u122 122) u125 125),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4094 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1103 70),(R u111 (R u71 Z2004 71) 111),Z3211⟩,⟨Z484,(R Z1345 u59 59),(R u100 Z2269 100),Z3469⟩,⟨(R u70 Z664 70),Z1491,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3715⟩,⟨(R u51 Z905 51),(R (R Z1768 u3 3) u36 36),(R u51 Z2823 51),Z3882⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4127,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1153 71),(R u57 Z2076 57),Z3301⟩,⟨(R Z526 u67 67),Z1389,Z2333,Z3521⟩,⟨(R u111 (R u71 Z721 71) 111),(R Z1533 u96 96),(R (R Z2721 u49 49) u61 61),Z3762⟩,⟨(R Z973 u52 52),(R u100 Z1847 100),Z2862,Z4031⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4159,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1220 57),(R (R Z2165 u105 105) u110 110),Z3331⟩,⟨Z577,(R Z1423 u96 96),(R u111 Z2410 111),Z3581⟩,⟨Z792,Z1578,(R u50 Z2759 50),Z3820⟩,⟨(R Z1025 u5 5),Z1892,Z2911,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨Z451,(R Z1292 u58 58),(R u100 Z2251 100),Z3385⟩,⟨Z625,(R Z1453 u61 61),(R u111 Z2430 111),Z3644⟩,⟨(R u50 Z852 50),(R u65 Z1679 65),Z2794,Z3860⟩,⟨(R u6 Z1063 6),(R u70 Z1941 70),(R (R Z3102 u122 122) u123 123),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4100 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1116 7),(R (R Z2033 u8 8) u36 36),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨(R Z495 u3 3),(R (R Z1370 u89 89) u123 123),Z2283,Z3479⟩,⟨(R u70 Z676 70),(R Z1505 u32 32),(R u51 Z2613 51),Z3721⟩,⟨(R u51 Z916 51),(R (R Z1798 u67 67) u115 115),Z2835,Z4015⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4131,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1163,(R u57 Z2083 57),(R Z3312 u96 96)⟩,⟨(R Z551 u44 44),(R Z1400 u32 32),Z2337,Z3563⟩,⟨(R u71 Z729 71),Z1547,(R (R Z2726 u49 49) u61 61),Z3778⟩,⟨Z986,(R u100 Z1851 100),(R Z2882 u52 52),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4163,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1229 57),(R (R Z2169 u110 110) u122 122),Z3339⟩,⟨Z590,Z1428,(R u111 Z2414 111),Z3598⟩,⟨(R u1 Z804 1),(R Z1583 u96 96),(R u50 Z2766 50),Z3828⟩,⟨Z1032,Z1905,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4058⟩⟩,⟨⟨Z459,Z1307,(R u100 Z2257 100),Z3413⟩,⟨(R Z632 u69 69),Z1462,Z2435,Z3665⟩,⟨(R u50 Z860 50),Z1698,Z2806,Z3864⟩,⟨(R u6 Z1073 6),(R Z1952 u110 110),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z4077 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4115,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1129 7),(R u100 Z2048 100),(R u111 Z3257 111)⟩,⟨Z506,(R (R Z1374 u89 89) u123 123),(R (R Z2300 u47 47) u61 61),Z3500⟩,⟨(R u7 Z691 7),Z1516,(R (R u51 (R Z2620 u49 49) 51) u59 59),Z3735⟩,⟨Z929,(R u100 Z1836 100),Z2846,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨⟨Z368,Z4137,Z368,Z368⟩,Z1190,Z2124,(R Z3316 u96 96)⟩,⟨Z557,Z1409,Z2342,Z3569⟩,⟨Z746,Z1553,(R u113 Z2738 113),Z3786⟩,⟨Z999,Z1866,Z2897,Z4040⟩⟩,⟨⟨⟨Z431,Z4167,Z431,Z431⟩,(R u57 Z1235 57),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3372⟩,⟨(R Z602 u5 5),Z1433,(R u111 Z2419 111),Z3611⟩,⟨(R u65 Z824 65),(R u1 Z1644 1),(R u50 Z2771 50),Z3835⟩,⟨Z1041,(R u6 Z1918 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4062⟩⟩,⟨⟨(R Z468 u66 66),(R (R Z1319 u89 89) u122 122),Z2261,Z3425⟩,⟨(R u6 Z641 6),(R Z1478 u125 125),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3691⟩,⟨Z873,(R u100 Z1720 100),(R u51 Z2811 51),Z3874⟩,⟨(R u70 Z1089 70),(R u7 Z1971 7),(R (R Z3184 u58 58) u64 64),Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4121,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1146 71),(R u57 Z2067 57),Z3293⟩,⟨Z519,Z1379,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3512⟩,⟨(R u7 Z703 7),(R Z1528 u96 96),(R u100 Z2693 100),Z3756⟩,⟨(R (R Z950 u67 67) u115 115),(R u100 Z1840 100),(R Z2855 u115 115),Z4027⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4144,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1210 u72 72) u96 96),(R (R Z2140 u44 44) u58 58),Z3320⟩,⟨Z569,Z1416,Z2348,Z3575⟩,⟨Z778,Z1572,Z2753,Z3803⟩,⟨Z1004,(R Z1876 u5 5),Z2907,Z4046⟩⟩,⟨⟨Z440,Z1274,(R u111 Z2203 111),Z3378⟩,⟨Z613,Z1449,(R u111 Z2424 111),Z3632⟩,⟨(R u113 (R u65 Z837 65) 113),(R Z1661 u49 49),Z2783,Z3841⟩,⟨(R Z1053 u69 69),(R u6 Z1924 6),Z3098,Z4067⟩⟩,⟨⟨Z474,Z1325,Z2265,Z3441⟩,⟨(R u6 Z648 6),Z1486,(R Z2487 u110 110),Z3708⟩,⟨(R (R Z895 u66 66) u114 114),(R (R Z1744 u66 66) u114 114),Z2815,Z3878⟩,⟨(R u70 Z1097 70),(R u111 (R u71 Z1993 71) 111),(R (R (R Z3207 u110 110) u122 122) u125 125),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4097 u32 32) u96 96),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1105,Z2011,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨Z487,(R Z1346 u59 59),Z2272,Z3470⟩,⟨(R u70 Z667 70),Z1499,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3716⟩,⟨(R u51 Z907 51),(R u100 Z1773 100),(R u51 Z2824 51),Z3883⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4128,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1155 71),(R u57 Z2078 57),Z3302⟩,⟨Z527,Z1390,Z2334,Z3524⟩,⟨(R u71 Z723 71),Z1534,(R (R Z2722 u49 49) u61 61),Z3763⟩,⟨(R Z975 u52 52),(R u100 Z1848 100),Z2863,Z4032⟩⟩,⟨⟨⟨Z391,Z4160,Z391,Z391⟩,(R u57 Z1223 57),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3333⟩,⟨Z578,(R Z1424 u96 96),(R u111 Z2411 111),Z3589⟩,⟨(R u1 Z795 1),Z1579,(R u50 Z2760 50),Z3823⟩,⟨(R Z1027 u5 5),Z1895,(R u57 Z2928 57),Z4052⟩⟩,⟨⟨Z453,(R Z1293 u58 58),Z2252,Z3386⟩,⟨(R Z627 u69 69),(R Z1454 u61 61),(R u111 Z2431 111),Z3651⟩,⟨(R u50 Z854 50),(R u113 (R u65 Z1682 65) 113),(R Z2800 u114 114),Z3861⟩,⟨(R u6 Z1067 6),(R u70 Z1944 70),(R Z3103 u123 123),Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4101 u32 32) u96 96),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1120 7),(R (R Z2034 u8 8) u36 36),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨(R Z496 u3 3),(R (R Z1371 u89 89) u123 123),Z2294,Z3486⟩,⟨(R Z682 u110 110),Z1512,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3722⟩,⟨(R Z919 u3 3),(R u100 Z1826 100),Z2836,Z4016⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4132,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1170,Z2086,(R Z3313 u96 96)⟩,⟨(R Z552 u44 44),Z1403,Z2339,Z3564⟩,⟨(R u111 (R u71 Z730 71) 111),Z1549,(R u113 Z2732 113),Z3780⟩,⟨Z992,Z1852,(R (R Z2884 u52 52) u64 64),Z4037⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4164,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1231 57),Z2170,Z3341⟩,⟨Z596,Z1429,(R u111 Z2415 111),Z3602⟩,⟨(R u1 Z806 1),(R Z1584 u96 96),Z2767,Z3829⟩,⟨Z1034,(R u6 Z1909 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4059⟩⟩,⟨⟨Z460,Z1309,(R u100 Z2258 100),Z3415⟩,⟨Z633,Z1468,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3670⟩,⟨(R u50 Z863 50),(R u50 Z1701 50),(R u51 Z2807 51),Z3866⟩,⟨(R u6 Z1074 6),Z1958,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4118,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1130 7),(R u100 Z2049 100),(R (R Z3259 u123 123) u125 125)⟩,⟨Z510,Z1375,(R Z2301 u61 61),Z3505⟩,⟨(R u7 Z694 7),Z1517,(R u100 Z2690 100),Z3737⟩,⟨Z935,(R u100 Z1837 100),Z2847,Z4021⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4138,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1193,Z2126,Z3317⟩,⟨Z563,Z1410,Z2343,Z3570⟩,⟨Z752,(R Z1555 u32 32),(R u113 Z2739 113),Z3787⟩,⟨Z1001,Z1869,Z2902,Z4043⟩⟩,⟨⟨Z433,Z1269,(R (R Z2194 u44 44) u59 59),Z3373⟩,⟨(R Z604 u5 5),Z1434,(R u111 Z2420 111),Z3613⟩,⟨(R u113 (R u65 Z828 65) 113),(R u1 Z1647 1),Z2777,Z3837⟩,⟨Z1045,(R u6 Z1920 6),Z3095,Z4063⟩⟩,⟨⟨(R Z469 u66 66),(R (R Z1320 u89 89) u122 122),Z2262,Z3427⟩,⟨(R u6 Z642 6),(R (R Z1479 u89 89) u125 125),(R u111 Z2467 111),Z3696⟩,⟨Z876,(R u100 Z1721 100),(R u51 Z2812 51),Z3875⟩,⟨(R u70 Z1091 70),(R u7 Z1974 7),Z3199,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4122,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R u57 Z2070 57),Z3295⟩,⟨(R Z521 u67 67),Z1383,Z2330,Z3515⟩,⟨(R u71 Z714 71),(R Z1529 u96 96),(R (R Z2695 u114 114) u115 115),Z3758⟩,⟨Z951,(R u100 Z1841 100),(R Z2857 u115 115),Z4028⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4145,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1213 u72 72) u96 96),(R (R Z2141 u44 44) u58 58),Z3321⟩,⟨Z574,Z1417,Z2351,Z3577⟩,⟨(R (R Z786 u72 72) u96 96),Z1573,(R u50 Z2754 50),Z3810⟩,⟨Z1013,Z1880,Z2908,Z4047⟩⟩,⟨⟨(R Z442 u2 2),Z1275,(R u111 Z2214 111),Z3380⟩,⟨Z616,(R Z1450 u61 61),(R u111 Z2425 111),Z3635⟩,⟨Z845,(R u65 Z1670 65),Z2787,Z3854⟩,⟨(R Z1055 u69 69),(R u6 Z1925 6),(R (R Z3099 u122 122) u123 123),Z4068⟩⟩,⟨⟨Z478,Z1334,(R u100 Z2266 100),Z3443⟩,⟨(R u6 Z650 6),Z1487,(R u121 (R u113 Z2531 113) 121),Z3710⟩,⟨(R (R Z896 u66 66) u114 114),Z1746,(R u51 Z2817 51),Z3879⟩,⟨(R u70 Z1099 70),(R u71 Z1997 71),(R (R Z3208 u110 110) u125 125),(R (R Z4091 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4098 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1110,Z2019,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z490,(R Z1347 u59 59),Z2276,Z3472⟩,⟨(R u70 Z670 70),Z1500,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3718⟩,⟨(R u51 Z911 51),(R u100 Z1774 100),Z2830,Z3884⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4129,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1156 71),(R u57 Z2080 57),Z3304⟩,⟨Z528,Z1391,Z2335,Z3545⟩,⟨(R u71 Z726 71),Z1545,(R Z2724 u61 61),Z3775⟩,⟨Z978,(R u100 Z1849 100),(R (R Z2880 u52 52) u64 64),Z4033⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4161,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1225 57),(R (R Z2167 u105 105) u122 122),Z3335⟩,⟨Z579,(R Z1426 u96 96),(R u111 Z2412 111),Z3591⟩,⟨(R u1 Z798 1),(R Z1581 u96 96),(R u50 Z2764 50),Z3826⟩,⟨(R Z1028 u5 5),(R Z1900 u69 69),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4053⟩⟩,⟨⟨Z454,(R Z1294 u58 58),Z2253,Z3388⟩,⟨(R Z628 u69 69),Z1456,(R u111 Z2432 111),Z3661⟩,⟨Z856,(R u113 (R u65 Z1685 65) 113),(R Z2801 u114 114),Z3862⟩,⟨(R u6 Z1069 6),(R u70 Z1947 70),Z3158,Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4113,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1124 7),(R u100 Z2042 100),(R u111 Z3245 111)⟩,⟨Z503,(R (R Z1372 u89 89) u123 123),(R (R Z2297 u47 47) u61 61),Z3491⟩,⟨Z686,Z1513,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3724⟩,⟨Z925,(R u100 Z1828 100),Z2840,Z4017⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4135,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1184 u8 8) u32 32),Z2117,(R Z3314 u96 96)⟩,⟨Z554,Z1404,Z2340,Z3566⟩,⟨(R u111 (R u71 Z732 71) 111),Z1550,(R u113 Z2733 113),Z3783⟩,⟨Z997,Z1860,Z2890,Z4038⟩⟩,⟨⟨⟨Z421,Z4165,Z421,Z421⟩,(R u57 Z1232 57),Z2185,Z3352⟩,⟨Z599,Z1430,(R u111 Z2416 111),Z3603⟩,⟨(R Z814 u49 49),(R Z1585 u96 96),Z2768,Z3830⟩,⟨Z1035,(R u6 Z1912 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4060⟩⟩,⟨⟨Z463,(R (R Z1317 u89 89) u122 122),Z2259,Z3417⟩,⟨(R u6 Z635 6),(R (R Z1476 u89 89) u125 125),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3689⟩,⟨(R Z866 u2 2),(R u50 Z1710 50),Z2808,Z3868⟩,⟨(R u6 Z1076 6),(R u7 Z1965 7),(R (R Z3182 u61 61) u64 64),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4119,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1142 71),(R u100 Z2054 100),Z3291⟩,⟨Z512,Z1377,(R (R Z2302 u47 47) u61 61),Z3509⟩,⟨(R u7 Z697 7),Z1525,Z2691,Z3746⟩,⟨(R (R Z947 u67 67) u115 115),(R u100 Z1838 100),(R Z2853 u115 115),Z4022⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4142,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1196,Z2135,Z3318⟩,⟨Z565,Z1411,Z2345,Z3572⟩,⟨(R (R Z760 u8 8) u32 32),(R Z1558 u32 32),(R u113 Z2745 113),Z3789⟩,⟨Z1002,(R Z1874 u5 5),Z2903,Z4044⟩⟩,⟨⟨Z434,Z1271,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3375⟩,⟨Z610,Z1439,(R u111 Z2421 111),Z3620⟩,⟨(R u65 Z830 65),(R u1 Z1649 1),Z2781,Z3839⟩,⟨Z1048,(R u6 Z1921 6),Z3096,(R (R Z4064 u32 32) u96 96)⟩⟩,⟨⟨(R Z472 u66 66),(R Z1321 u122 122),(R u100 Z2263 100),Z3437⟩,⟨(R u6 Z644 6),(R (R Z1480 u89 89) u125 125),(R u111 Z2471 111),Z3703⟩,⟨Z882,Z1724,(R u51 Z2813 51),Z3876⟩,⟨(R u70 Z1093 70),(R u7 Z1977 7),(R (R (R Z3205 u110 110) u122 122) u125 125),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4123,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),(R u57 Z2072 57),Z3296⟩,⟨(R Z522 u67 67),Z1384,Z2331,Z3517⟩,⟨(R u71 Z717 71),(R Z1530 u96 96),Z2700,Z3759⟩,⟨Z952,(R u100 Z1844 100),(R Z2858 u115 115),Z4029⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4146,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1214 u72 72) u96 96),(R (R Z2143 u44 44) u58 58),Z3325⟩,⟨Z575,Z1421,Z2353,Z3578⟩,⟨(R (R Z789 u72 72) u96 96),Z1575,Z2755,Z3816⟩,⟨Z1019,Z1883,Z2909,Z4048⟩⟩,⟨⟨(R Z443 u2 2),Z1277,(R (R Z2220 u105 105) u123 123),Z3382⟩,⟨Z618,(R Z1451 u61 61),(R u111 Z2427 111),Z3641⟩,⟨Z847,(R u65 Z1673 65),Z2788,Z3858⟩,⟨Z1057,(R u70 Z1935 70),(R (R Z3100 u122 122) u123 123),Z4069⟩⟩,⟨⟨Z480,Z1336,(R u100 Z2267 100),Z3445⟩,⟨(R u6 Z651 6),Z1488,(R u121 (R u113 Z2532 113) 121),Z3712⟩,⟨Z898,(R u51 Z1760 51),(R u51 Z2818 51),Z3880⟩,⟨(R u70 Z1100 70),(R u111 (R u71 Z1999 71) 111),(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R Z4092 u32 32) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
