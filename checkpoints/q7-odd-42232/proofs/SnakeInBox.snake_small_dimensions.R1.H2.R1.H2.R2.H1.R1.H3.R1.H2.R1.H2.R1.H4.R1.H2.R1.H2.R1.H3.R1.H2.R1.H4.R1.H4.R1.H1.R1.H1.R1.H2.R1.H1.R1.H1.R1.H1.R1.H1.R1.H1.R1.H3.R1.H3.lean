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
private def s2451806 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138553095848026) (lf 286739) (lf 286739)) (lf 1369121227842879528) (lf 118761551593620) (lf 3482023)) (node (lf 47830836387863) (lf 1414163272302936090) (lf 17114603735) (lf 3277117)) (node (lf 2214846487) (lf 5704818755) (lf 68726792478797) (lf 3359091)) (node (lf 6789194545579406164104) (lf 5167996997) (lf 9445818464107209818288) (lf 128654940913716))) (node (node (lf 630813) (lf 1532051) (lf 123709622509721) (lf 3326223)) (node (lf 18143619768341) (lf 68723570860061) (lf 1843297) (lf 3178833)) (node (lf 88521357631641) (lf 5302198343) (lf 1135039063399416012) (lf 3375485)) (node (lf 129204227498147) (lf 7449747535) (lf 1153058409375531192) (lf 1523770))) (node (node (lf 5570207763) (lf 1396149973036613654) (lf 9150593986187843240088) (lf 3391779)) (node (lf 50031738724379) (lf 1564735) (lf 24025874502) (lf 3391835)) (node (lf 2751766563) (lf 1477224663142137864) (lf 69826438324303) (lf 1245208)) (node (lf 7315234853) (lf 12396716465226540220488) (lf 25636626494) (lf 1966192))) (node (node (lf 46732801187861) (lf 136901614297269) (lf 68725718605901) (lf 3391797)) (node (lf 4093878299) (lf 860289795624386718) (lf 1630363545428901930) (lf 3539301)) (node (lf 3691372583) (lf 58829979623499) (lf 1657386792662171728) (lf 117659019165736)) (node (lf 4228243499) (lf 6107586579) (lf 141303956250849) (lf 128657088397396)))) (node (node (node (node (lf 1597587) (lf 138553498501216) (lf 1597587) (lf 1597587)) (lf 132503030849705) (lf 188022327492630) (lf 3178761)) (node (lf 10256632915856673923090) (lf 12685107355) (lf 14698602703) (lf 3547567)) (node (lf 4228112407) (lf 11953868503918762827842) (lf 7584194605) (lf 3506547)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 2039929) (lf 139650057355316))) (node (node (lf 1679533) (lf 1387141674337476628) (lf 123709622493385) (lf 3162391)) (node (lf 10330428900450345598984) (lf 11658900734477227884572) (lf 193520556703776) (lf 3391829)) (node (lf 123156108132508) (lf 12027664488512367419458) (lf 1957999) (lf 3473789)) (node (lf 129205167022243) (lf 13893198023) (lf 208915598639164) (lf 123157785346106))) (node (node (lf 10134659219) (lf 1515577) (lf 50033349713947) (lf 3211559)) (node (lf 10404368998033204142098) (lf 69823216705583) (lf 136905372803241) (lf 3342685)) (node (lf 3557105701) (lf 119310502125705) (lf 110621361578709332567638062) (lf 119856968712216)) (node (lf 15906218155) (lf 132505178579145) (lf 17249067199) (lf 116561655005256))) (node (node (lf 99516339626131) (lf 101716973658265) (lf 53332555767837) (lf 3522869)) (node (lf 6241394717) (lf 1144019320927797406) (lf 131407411765419) (lf 3457383)) (node (lf 100067236438178) (lf 12175328513094859710530) (lf 132507192107241) (lf 131952670539816)) (node (lf 11879702699) (lf 46734814781461) (lf 1157564758855909600) (lf 139652204838996)))) (node (node (node (node (lf 40134926082057) (lf 138554169589866) (lf 40134926082057) (lf 40134926082057)) (lf 1499317) (lf 14564384967) (lf 3244301)) (node (lf 118208171548823) (lf 105015911211163) (lf 17114554527) (lf 3211591)) (node (lf 12819095707) (lf 117111747322053) (lf 110016824881924623630434348) (lf 3408249)) (node (lf 58827831877675) (lf 14027432139) (lf 25233924152) (lf 116560447045686))) (node (node (lf 148439304618014) (lf 12416622741) (lf 119311307448473) (lf 3490073)) (node (lf 119309428007061) (lf 139100906021037) (lf 141302345375905) (lf 3539285)) (node (lf 2885984291) (lf 117661570236615) (lf 8523751535) (lf 3383707)) (node (lf 1417261) (lf 1958095) (lf 140754468831420) (lf 138550948364346))) (node (node (lf 1269907) (lf 31339772715033) (lf 1558295504352788506) (lf 3522857)) (node (lf 120409073901723) (lf 11732412989545260630046) (lf 136355549880488) (lf 3440993)) (node (lf 98967322140834) (lf 128107668906181) (lf 140203907735759) (lf 138548666662936)) (node (lf 15906218149) (lf 5839167571) (lf 141304359002353) (lf 128656283091016))) (node (node (lf 117108525703317) (lf 833265998702641304) (lf 105180088500219139439820828) (lf 3473719)) (node (lf 10537361557) (lf 5570601027) (lf 129758144315562) (lf 3195245)) (node (lf 31339370061861) (lf 129206509461699) (lf 141303419347177) (lf 100067638165556)) (node (lf 11745452199) (lf 1531270608053633044) (lf 3195139) (lf 131955757547606)))) (node (node (node (node (lf 110512261243017) (lf 139654083887216) (lf 110512261243017) (lf 110512261243017)) (lf 1532087) (lf 119311441764553) (lf 3162383)) (node (lf 819742003801809042) (lf 33539064504365) (lf 1008926177661403294) (lf 3457353)) (node (lf 1318945) (lf 116561924391109) (lf 139104127639757) (lf 3506553)) (node (lf 10994736874783114616866) (lf 15906513101) (lf 140754200363224) (lf 128655075131446))) (node (node (lf 13825851550) (lf 31339772698647) (lf 136904298930329) (lf 3277083)) (node (lf 7969822190145161576584) (lf 851282596235411612) (lf 23891312676) (lf 3473751)) (node (lf 1351843) (lf 40136939708425) (lf 69826572574767) (lf 3506559)) (node (lf 3288703013) (lf 53331750395977) (lf 140754468831420) (lf 1753174))) (node (node (lf 46732801122323) (lf 66524279119913) (lf 53332555817037) (lf 3309867)) (node (lf 981886983952621714) (lf 140200551866543) (lf 59930564976683) (lf 3391845)) (node (lf 3154452519) (lf 7969930299079227113608) (lf 1080995317913600174) (lf 102265856147496)) (node (lf 3288719403) (lf 6107619411) (lf 141304358904033) (lf 139651399532616))) (node (node (lf 954862087519248530) (lf 34638710399003) (lf 15101288655) (lf 3359035)) (node (lf 12684861589) (lf 111063963566275) (lf 68727060930667) (lf 3408241)) (node (lf 10920724719606218145800) (lf 1053955576194228418) (lf 141303419314353) (lf 116560312827956)) (node (lf 16040583343) (lf 118761551593620) (lf 3326211) (lf 123159932829786))))) (node (node (node (node (node (lf 548899) (lf 128657893703776) (lf 548899) (lf 548899)) (lf 1369155862660497452) (lf 1761367) (lf 3514795)) (node (lf 47832447000599) (lf 1414164371814563866) (lf 15101255839) (lf 3309885)) (node (lf 4228128799) (lf 5167980613) (lf 68726792478765) (lf 3391859)) (node (lf 8560118009301034123428) (lf 7315497035) (lf 9445818464106941382832) (lf 131953475846196))) (node (node (lf 147339658756124) (lf 837769598329962642) (lf 136903762043081) (lf 3195157)) (node (lf 18143619751945) (lf 68723570810925) (lf 193520556802128) (lf 3211601)) (node (lf 123705863954585) (lf 5839069255) (lf 1135039063399415980) (lf 3391869)) (node (lf 129205167038635) (lf 5302214727) (lf 2072701) (lf 109963645616186))) (node (node (lf 1812127763) (lf 12416639127) (lf 9150593986187843141784) (lf 3522851)) (node (lf 50031738740763) (lf 34638576148527) (lf 24025874470) (lf 3440987)) (node (lf 3557072931) (lf 128106595147973) (lf 69826438324271) (lf 109961363914776)) (node (lf 7315365933) (lf 12396716473473078771788) (lf 210015244632126) (lf 2031736))) (node (node (lf 10182836931263069331474) (lf 101717107875993) (lf 68725718605853) (lf 3424565)) (node (lf 6241361947) (lf 1144019321196298414) (lf 131407546245323) (lf 3359079)) (node (lf 10846928735012546469922) (lf 58829979639883) (lf 1657386792662171696) (lf 119858042454056)) (node (lf 4228243495) (lf 1744981) (lf 1157564759124410608) (lf 131955623329876)))) (node (node (node (node (lf 1597603) (lf 139653010145376) (lf 1597603) (lf 1597603)) (lf 132503030833321) (lf 1540278906820018198) (lf 3227913)) (node (lf 10256777031044749778962) (lf 103916399583387) (lf 17114554583) (lf 3178821)) (node (lf 10805829783) (lf 112713432342723) (lf 68727060930605) (lf 3539315)) (node (lf 8560118009301034107016) (lf 6241755205) (lf 3080313) (lf 102266795671606))) (node (node (lf 13691617436) (lf 1387139475112755220) (lf 136904298930389) (lf 3227927)) (node (lf 101715094462613) (lf 103916399665325) (lf 1585320401323032608) (lf 3424597)) (node (lf 123156108132504) (lf 113812943986883) (lf 7584211051) (lf 3506557)) (node (lf 837765199746654370) (lf 1695947) (lf 1711436585126035516) (lf 128655343566906))) (node (node (lf 10403094675) (lf 31339772813353) (lf 1558296054712647754) (lf 3408169)) (node (lf 102815008792731) (lf 69823216705567) (lf 132506789159081) (lf 3318163)) (node (lf 3557138469) (lf 128106595147913) (lf 140203907735787) (lf 123155503644696)) (node (lf 11879686309) (lf 132506252353737) (lf 17114718399) (lf 117661166649416))) (node (node (lf 117108525670547) (lf 136901614280873) (lf 68725987057741) (lf 3359031)) (node (lf 4093878293) (lf 1597507) (lf 130857723322570) (lf 3539303)) (node (lf 1384489) (lf 120410282221763) (lf 141303419363565) (lf 136350717116456)) (node (lf 11879702695) (lf 51132995510293) (lf 1157563659344281824) (lf 119861129461846)))) (node (node (node (node (lf 145138219417609) (lf 139653681234026) (lf 145138219417609) (lf 145138219417609)) (lf 1532085) (lf 14564384919) (lf 3260685)) (node (lf 118209782161559) (lf 12550758555) (lf 17114521807) (lf 3342663)) (node (lf 1302683) (lf 112163609419970) (lf 139104396091627) (lf 3424633)) (node (lf 58827831894059) (lf 13758980293) (lf 25233924152) (lf 117659958689846))) (node (node (lf 1433759) (lf 103915996881045) (lf 136903762026649) (lf 3522841)) (node (lf 6789122479188201341064) (lf 139100906021021) (lf 1153045214162190496) (lf 3359063)) (node (lf 2886000675) (lf 117661570228418) (lf 7584211023) (lf 3408255)) (node (lf 3288703019) (lf 1712209) (lf 17181941948) (lf 139650460008506))) (node (node (lf 1220629) (lf 66524279136297) (lf 14698504347) (lf 3162411)) (node (lf 120409073868947) (lf 11732696719070832476190) (lf 131957033337000) (lf 3490145)) (node (lf 98967590576290) (lf 119310502109321) (lf 140203907735727) (lf 139648178307096)) (node (lf 15906349229) (lf 6107603027) (lf 141304359002337) (lf 131954818023496))) (node (node (lf 117110136316053) (lf 1116994424628740248) (lf 105181121531399715726917660) (lf 3506487)) (node (lf 12684861595) (lf 13356277955) (lf 130857655943338) (lf 3162479)) (node (lf 31339370061833) (lf 129207314800843) (lf 132507057856721) (lf 102266661453876)) (node (lf 12819226795) (lf 1531274456545656852) (lf 3219847) (lf 136353804124246)))) (node (node (node (node (lf 11275534473) (lf 138555109113976) (lf 11275534473) (lf 11275534473)) (lf 1499299) (lf 136903762043093) (lf 3211535)) (node (lf 963857191877664914) (lf 33539064504349) (lf 1144037465285902494) (lf 3162443)) (node (lf 53328528793625) (lf 1630279) (lf 139104127639725) (lf 3539321)) (node (lf 10994736881380318609451) (lf 15906480325) (lf 140754200363192) (lf 131953610063926))) (node (node (lf 1204243) (lf 1396149973103861798) (lf 136903761928345) (lf 3178785)) (node (lf 7969822190145161560200) (lf 1135011022429913260) (lf 195720318058532) (lf 3490135)) (node (lf 1400995) (lf 1477224663142154308) (lf 8523735147) (lf 3539327)) (node (lf 4094042157) (lf 62128917192781) (lf 2089087) (lf 1785946))) (node (node (lf 29139004497941) (lf 66524279119897) (lf 68725987057755) (lf 3178801)) (node (lf 1286173) (lf 140200551866527) (lf 1630363545496281162) (lf 3424613)) (node (lf 3691323431) (lf 8560262142083443769480) (lf 1144046262788145326) (lf 1376296)) (node (lf 3288719399) (lf 5839151171) (lf 141304224751857) (lf 117661971955796))) (node (node (lf 1237015) (lf 1414164371881812010) (lf 17114603739) (lf 3391803)) (node (lf 846764701413228692) (lf 1613893) (lf 8389501035) (lf 3441009)) (node (lf 10920724719606218129416) (lf 1053962173398221003) (lf 9445818464107210014928) (lf 117659824472116)) (node (lf 8781505959783715651750) (lf 14497259668) (lf 3350935) (lf 128657491050586))))) (node (node (node (node (node (lf 141841429446674) (lf 131956428636256) (lf 141841429446674) (lf 141841429446674)) (lf 97318524526761) (lf 47834326425623) (lf 3547567)) (node (lf 47832446984211) (lf 12819341499) (lf 17114603727) (lf 3277119)) (node (lf 2080595991) (lf 5704851525) (lf 8389533805) (lf 3424627)) (node (lf 8560081976655523119240) (lf 5436448837) (lf 9445818463007429755056) (lf 136351522422836))) (node (node (lf 1417373) (lf 1482805) (lf 119311441666201) (lf 3227925)) (node (lf 10330428900450345598996) (lf 68723570810909) (lf 193520556802080) (lf 3342673)) (node (lf 123705863938201) (lf 5839052867) (lf 1080994218401956012) (lf 3416479)) (node (lf 129204361715875) (lf 7449731143) (lf 208915598770268) (lf 116560715481146))) (node (node (lf 5570224147) (lf 12282290327) (lf 1794139) (lf 3178789)) (node (lf 50031738707987) (lf 34638576148511) (lf 24025546790) (lf 3490139)) (node (lf 29140078370853) (lf 110514274869385) (lf 8523735119) (lf 116558433779736)) (node (lf 11611234469) (lf 132505178595529) (lf 210015244632126) (lf 2064508))) (node (node (lf 10182981046451145187346) (lf 136901614297257) (lf 53332555767885) (lf 3473717)) (node (lf 2214830101) (lf 1144019321196298398) (lf 131407546245291) (lf 3408231)) (node (lf 96218610196643) (lf 58829979607107) (lf 1657386792661942320) (lf 123156577386536)) (node (lf 7449468967) (lf 51132995625029) (lf 1157564759124410592) (lf 136353669906516)))) (node (node (node (node (lf 13020446866) (lf 131957099724906) (lf 13020446866) (lf 13020446866)) (lf 97318457409704) (lf 188022327394326) (lf 3178765)) (node (lf 118207768879251) (lf 12819325099) (lf 14698602655) (lf 3227973)) (node (lf 12819112095) (lf 117111478853827) (lf 8389501005) (lf 3252619)) (node (lf 1400875) (lf 7315497029) (lf 25233924152) (lf 1490998))) (node (node (lf 385055) (lf 1387141674136010772) (lf 123709622493337) (lf 3277079)) (node (lf 101715631349909) (lf 103916399665309) (lf 15101272273) (lf 3473749)) (node (lf 1335331) (lf 118210990497987) (lf 69826572574827) (lf 3539325)) (node (lf 1053937981860438178) (lf 1695943) (lf 141304224653501) (lf 131953878499386))) (node (node (lf 1220755) (lf 31339772813337) (lf 1558296054712647706) (lf 3424553)) (node (lf 120407060603027) (lf 69823216672815) (lf 136904835670185) (lf 3375457)) (node (lf 10773132750418941878306) (lf 128107132035269) (lf 132507192090831) (lf 128653061865496)) (node (lf 12685025453) (lf 1008921229322191048) (lf 140754603065534) (lf 119860189937736))) (node (node (lf 117110136283283) (lf 136901614280857) (lf 68725987057693) (lf 3408183)) (node (lf 6241361941) (lf 4765294659) (lf 130857723322538) (lf 3359083)) (node (lf 26940786663461) (lf 129206375243971) (lf 132507192107185) (lf 138549740404776)) (node (lf 12819243183) (lf 1531274456545771588) (lf 3162371) (lf 123159664394326)))) (node (node (node (node (lf 145140366901257) (lf 136355548954736) (lf 145140366901257) (lf 145140366901257)) (lf 1482915) (lf 118761685827734) (lf 3293453)) (node (lf 118209782145171) (lf 855787295844155546) (lf 17114521759) (lf 3375433)) (node (lf 1302679) (lf 116561655931074) (lf 132507057873101) (lf 3449251)) (node (lf 58827831861283) (lf 15906480331) (lf 141303956185305) (lf 119858981978166))) (node (node (lf 1695903) (lf 846777897163456660) (lf 136904298930377) (lf 3162395)) (node (lf 7969714099905612644488) (lf 139100905971885) (lf 23891640388) (lf 3408215)) (node (lf 1306066984232058915) (lf 1646665) (lf 7584210991) (lf 3441023)) (node (lf 3020251173) (lf 53331750412361) (lf 140754468831420) (lf 1638472))) (node (node (lf 29138736029715) (lf 66524279136281) (lf 14698496154) (lf 3195179)) (node (lf 837756402579759250) (lf 105015911309487) (lf 136355079848104) (lf 3514795)) (node (lf 1368103) (lf 128106595131529) (lf 140203773485263) (lf 98967321215016)) (node (lf 8707709976289488486564) (lf 5704933443) (lf 141304358969585) (lf 136352864600136))) (node (node (lf 117110136348821) (lf 1531963) (lf 105181121517887267174711324) (lf 3522871)) (node (lf 10805813397) (lf 13624713411) (lf 1941613) (lf 3285391)) (node (lf 10920724719606218145828) (lf 129207314768067) (lf 141303419347121) (lf 1474612)) (node (lf 16040452267) (lf 119311307415701) (lf 3227907) (lf 138552827412566)))) (node (node (node (node (lf 13423018121) (lf 139654620758136) (lf 13423018121) (lf 13423018121)) (lf 1499283) (lf 119311441764505) (lf 3244303)) (node (lf 963870386419851410) (lf 68723570860085) (lf 1144037465285836958) (lf 3195211)) (node (lf 53328528777241) (lf 47833655337027) (lf 139104396091597) (lf 3187075)) (node (lf 102816082665643) (lf 1062963875027697860) (lf 140754200232120) (lf 138550679928886))) (node (node (lf 1543675923) (lf 1396149973103861782) (lf 9150593986187843240136) (lf 3211553)) (node (lf 1269787) (lf 1135011022429913244) (lf 195720318058532) (lf 3539287)) (node (lf 1351717) (lf 1477220814650114056) (lf 7449960527) (lf 92369177608216)) (node (lf 7315267629) (lf 62128917192777) (lf 25636626542) (lf 1835104))) (node (node (lf 46731190542357) (lf 11511308765289750265880) (lf 53332555816989) (lf 3211569)) (node (lf 2214830107) (lf 140200551833775) (lf 1630363545496281130) (lf 3457381)) (node (lf 3154436131) (lf 8560262142083443753096) (lf 1974385) (lf 109962437656616)) (node (lf 7449485359) (lf 5839151123) (lf 141304224751841) (lf 119860995244116))) (node (node (lf 30238247673875) (lf 1414164371881811994) (lf 15101288607) (lf 3522875)) (node (lf 1302559) (lf 4899512387) (lf 7315742797) (lf 3457393)) (node (lf 128104447402149) (lf 1679437) (lf 9445818464107210014896) (lf 119858847760436)) (node (lf 1450033) (lf 118761551593620) (lf 3416479) (lf 131956025983066))))) (node (node (node (node (node (lf 1335443) (lf 136354475212896) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 188022327492678) (lf 3383707)) (node (lf 47832447049751) (lf 12685107371) (lf 17114603679) (lf 3350935)) (node (lf 4228112411) (lf 5704884293) (lf 7584194637) (lf 3473779)) (node (lf 8560118005452542083208) (lf 6241787981) (lf 3031122) (lf 138550545711156))) (node (node (lf 1679517) (lf 1387141674337476644) (lf 136903762043033) (lf 3277077)) (node (lf 10330428896601853558792) (lf 11658617006051033448476) (lf 1585320401323032608) (lf 3375445)) (node (lf 88521290514584) (lf 5839118407) (lf 1135039063399170220) (lf 3441021)) (node (lf 129205167055019) (lf 1712335) (lf 208915598770236) (lf 117660227125306))) (node (node (lf 5570256915) (lf 855785096552431766) (lf 51133398278171) (lf 3326245)) (node (lf 10404224882845128286226) (lf 69823216705591) (lf 136905372803273) (lf 3277149)) (node (lf 3020234789) (lf 114912455614601) (lf 8523735087) (lf 117657945423896)) (node (lf 12684992683) (lf 123709085556937) (lf 17249067247) (lf 2080894))) (node (node (lf 117108257235091) (lf 136901614297241) (lf 68725987057749) (lf 3506485)) (node (lf 4093911069) (lf 1144019321196232862) (lf 130307900137643) (lf 3424615)) (node (lf 100617059377319) (lf 12175256455500821782594) (lf 1657386792527724592) (lf 128654135607336)) (node (lf 7449600047) (lf 51132995624981) (lf 1157564759124345056) (lf 138552693194836)))) (node (node (node (node (lf 1122313) (lf 136355146301546) (lf 1122313) (lf 1122313)) (lf 131953275027628) (lf 1540278906820018198) (lf 3195149)) (node (lf 100615985504407) (lf 12819325083) (lf 17114554575) (lf 3342661)) (node (lf 1319071) (lf 117111747289283) (lf 8389500973) (lf 3375481)) (node (lf 32438747504683) (lf 7315628109) (lf 25233924152) (lf 109963377180726))) (node (node (lf 647199) (lf 11363464596172608667668) (lf 136903762026697) (lf 3424537)) (node (lf 119307280490633) (lf 139100906021045) (lf 17248821465) (lf 3490133)) (node (lf 2617548835) (lf 113263121064130) (lf 62129856929871) (lf 3359103)) (node (lf 1053944578930204834) (lf 16040714439) (lf 17181941996) (lf 136351925076026))) (node (node (lf 1237139) (lf 66524279136309) (lf 1558296054712582170) (lf 3457321)) (node (lf 120409073885339) (lf 69823216672799) (lf 136355549880520) (lf 3408225)) (node (lf 95119098552483) (lf 114912455598217) (lf 132507192090799) (lf 131951596797976)) (node (lf 12684992677) (lf 1080978823360118984) (lf 141304359002361) (lf 123158724870216))) (node (node (lf 99516339658901) (lf 136901614182553) (lf 68725718556701) (lf 3424567)) (node (lf 6241624093) (lf 5033730115) (lf 1071986469458493610) (lf 3391851)) (node (lf 31339370061863) (lf 129207314784459) (lf 141303419363561) (lf 139649252048936)) (node (lf 16040468655) (lf 1531274456545771540) (lf 3187075) (lf 128657222615126)))) (node (node (node (node (lf 145140367032329) (lf 138554572243056) (lf 145140367032329) (lf 145140367032329)) (lf 1482899) (lf 123709622509781) (lf 3326221)) (node (lf 118209782210711) (lf 1548349) (lf 1144037465285902542) (lf 3424585)) (node (lf 1564831) (lf 116561924366530) (lf 132507057873069) (lf 3473785)) (node (lf 10994520702001000833058) (lf 14027432133) (lf 141303956185273) (lf 123157516910646))) (node (node (lf 1695919) (lf 1499191) (lf 123709622395033) (lf 3244315)) (node (lf 7969822186296669536392) (lf 139100905971869) (lf 23891640356) (lf 3424599)) (node (lf 11476967587) (lf 44535120453701) (lf 69826572574799) (lf 3473791)) (node (lf 7315234859) (lf 62128917192783) (lf 16980476092) (lf 1736788))) (node (node (lf 46730922074131) (lf 31339638497305) (lf 53332555817045) (lf 3244331)) (node (lf 981871590655615122) (lf 140200551866551) (lf 1925227) (lf 3375461)) (node (lf 2751782947) (lf 128107132035209) (lf 140203773485231) (lf 100066832859176)) (node (lf 1433647) (lf 5704933395) (lf 141304358969569) (lf 138551887888456))) (node (node (lf 810733705035423890) (lf 34638710399019) (lf 15101288663) (lf 3178809)) (node (lf 12684894365) (lf 13624729795) (lf 7584194667) (lf 3375473)) (node (lf 10920724715757726105608) (lf 981897982156300482) (lf 141303419314385) (lf 109963242962996)) (node (lf 16040452263) (lf 14497259716) (lf 3293443) (lf 139652339056726)))) (node (node (node (node (lf 13423149193) (lf 139654889193596) (lf 13423149193) (lf 13423149193)) (lf 1532067) (lf 136904298930391) (lf 3260687)) (node (lf 1253401) (lf 68723570860077) (lf 1144037465017401502) (lf 3342667)) (node (lf 1297054836638056472) (lf 47834058006599) (lf 139104396091565) (lf 3219847)) (node (lf 129204361732267) (lf 5436465223) (lf 136904768684216) (lf 139650191573046))) (node (node (lf 1812111379) (lf 1396146674501730326) (lf 8265118743802991411352) (lf 3277089)) (node (lf 50029859676187) (lf 1135011022027194524) (lf 7449665575) (lf 3359067)) (node (lf 29139809902627) (lf 1477224663142154248) (lf 7449960495) (lf 102264782405656)) (node (lf 4094009381) (lf 12396644407632502292552) (lf 210015244632126) (lf 1917034))) (node (node (lf 46732801155093) (lf 101717107974297) (lf 68725718605909) (lf 3375413)) (node (lf 1946378261) (lf 140200551833759) (lf 1630362445917274154) (lf 3506533)) (node (lf 3691307043) (lf 1663051) (lf 62129856946225) (lf 116559507521576)) (node (lf 3154468903) (lf 6107586627) (lf 141304224686305) (lf 123159530176596))) (node (node (lf 30238650343447) (lf 11584834534455803985946) (lf 15101255887) (lf 3178813)) (node (lf 2214846491) (lf 46734412128323) (lf 7315742765) (lf 3482023)) (node (lf 128104447385737) (lf 5436448843) (lf 8892402629997261095088) (lf 123157382692916)) (node (lf 62125695688745) (lf 14295793812) (lf 3449251) (lf 136354072559706))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dd2410c0f10055 0xff2127c78d049e 0x24c20a482380e6 0x209e17a84ea904b) (w 0x163438087310e1d 0x17fc39348298b0e 0xc2416c5a51057 0x1c7c30d482f8c36)) (q (w 0x20c600280310be2 0x16fa419c15f02c2 0x14640154835858e 0x1b8c26045198a36) (w 0x20e638e86a0906f 0x20ee303870f0b15 0x20e430c483d8d66 0x20fe398866a9073))) (q (q (w 0x1c7430648418e1e 0x14421c0230bda 0x13c2423c061108b 0x17b4002484986ea) (w 0x212e29584c28bdb 0x8c2f9c5f30c1d 0xaa427c61b109b 0x13b427981d3072a)) (q (w 0x214e159851890a3 0x210e002814b1085 0x1a9a41bc607106d 0x123c01c48558c0e) (w 0x1aca42cc49110af 0x56c11d485590aa 0x2176041823c90b7 0x12d442fc6010db9)))) (q (q (q (w 0x218e37f86e890c3 0x21441948658ce2 0x1c943884867810e 0xe2435c6d910d3) (w 0x16ba436c2db05b2 0xe5422a486f872a 0x21ce0fc803890e3 0x136a376c7310dd9)) (q (w 0x13dc26e487589f6 0x7660ec819690ef 0x167243cc3d30b0d 0x12e243dc5d70872) (w 0x1cc4371487d860a 0x220614e822690ff 0x1982441c5e10b31 0x22162c8886990d2))) (q (q (w 0x1cd2443c4190829 0x222e35b88898e2a 0x164a446c6d90971 0x19e2447c6070e1e) (w 0x224613d86798c0e 0x223638885fd1119 0x16a2449c3210981 0x1c5437d489588b6)) (q (w 0x1cc439748978e26 0x199244dc70f1133 0x9ac2cf489d90be 0x228639286a8913f) (w 0x1abc451c6d50ccd 0x1ab2453c22b114b 0xfc4356c6dd0dfe 0x22a630186ae8dbb))))) (q (q (q (q (w 0x226c2c748ab87e2 0x22b62a980389137 0x1c442c748af892a 0x19a630286689163) (w 0x1672459c5fd0dc9 0x106c2cf48b58836 0x22e63928722916f 0x164c2d488bb8e22)) (q (w 0x22fe18783f6917b 0x161c32f87310e01 0x1806300864e9183 0x16ca327c505096d) (w 0x133444f48c3852e 0x18d638e8634918b 0xfda463c5ff0e25 0x131c2cc48c98622))) (q (q (w 0x18c636a86309197 0x1b6228fc51f0055 0x226c2de48cd8e4a 0x19863928660919f) (w 0x16f233fc67f0551 0x9842ce48d18742 0x235618d84c091a7 0x1caa46bc45b0949)) (q (w 0x180e35785a90c06 0x1b3246cc8af0b99 0x1cba46dc5bd1132 0x14c4261472f9076) (w 0x237e29884c091bb 0x147a470c82b0cc5 0x226436b451f8a3a 0x193638a864c91c7)))) (q (q (q (w 0x1942472c5450b79 0x14142d246058c0a 0x239e179832e8ca3 0x23a637187310d29) (w 0x9f2475c3bd0951 0x17ec31048ed853a 0x147401545fb8062 0x23be28285a68c43)) (q (w 0x1882478c3230981 0x1a12310c2b7056a 0xb44342c61f0dea 0x21fc36b42d18062) (w 0x23d639886b291e7 0x101a35bc7150d6d 0xc8c2e0888b9116 0x23e639886d691ef))) (q (q (w 0x166a47dc8990e41 0x9b42ce48fd84da 0x2406450871091ff 0x1a62481c2c70b81) (w 0x1cbc2e046998dfe 0x241e388858a920b 0x7bc2bd49098bfa 0x21ac2c5457b8b0a)) (q (w 0x243620e84149217 0xaea487c04f0131 0xc5a15dc2bd004a 0x1a6a15ec2f50726) (w 0x1ab41f6469b8e3a 0x1c8a356c305096a 0x20b436d49099212 0x244e1828911896a)))))) (q (q (q (q (q (w 0x169248ac05f0451 0xc8c203491789f6 0x17b62f785ec9233 0x12d22f7c90b0969) (w 0x17c1f7491b860a 0x1c4a48fc3d1123b 0x96c2c74713905a 0x183630680229243)) (q (w 0x8a241dc83b0dc5 0x20dc37b492380b6 0x249619183bd0ac2 0xc2493c0830815) (w 0x1c7c2f8484f909e 0x24a627b84b48be3 0x169a495c5db0b5d 0xc1c25a492d89f6))) (q (q (w 0xf5c422492f89fa 0x1312498c46907aa 0x13d42db493382b6 0x24de17d83fe926b) (w 0x16ba49cc4670b49 0xc0c25a493b8bbe 0x24fe29d84c2927b 0x15824a0c3bd0acd)) (q (w 0x20ac36d4943877a 0x25160b685629057 0x16f24a3c82b1259 0x14ec26049498a5a) (w 0x253636b84b69297 0x253e48d83050db9 0x12da4a8c5d10b5d 0x163c38885fd0db2)))) (q (q (q (w 0x254e1e888288db3 0x12a24aac90b096d 0xf441f749578236 0x256e135859a92b3) (w 0x197a485c90b10f9 0x14a4260495d91ea 0x25861de84a292bf 0x89a4b1c3d107d9)) (q (w 0xc141f64965852e 0x25764ae822892cf 0x181c03d86b30811 0x25ae041840892d3) (w 0x8aa4b6c8f50e1d 0x1b34252496f8292 0xfb2359c6b30c0e 0xc8c182840710aa))) (q (q (w 0x1c94381497187a2 0x25d62c389738d6a 0x181e30387010b0d 0x1c0635d86d50ce5) (w 0x2e24bbc15f0985 0x1c5437349798126 0x19ba4bec73512f7 0x25fe39a866f8e2a)) (q (w 0x22cc38149818476 0x56c459c5870986 0x26160ad84c29307 0x12d24c3c05f0455) (w 0x1aa44b3498989ea 0x16f2354c6cf0bfa 0x1b9c2ff898b8e6a 0x1b9e29885bc8bff))))) (q (q (q (q (w 0x23fa4c6c72f0b79 0x23e4335498f884e 0x26460a484b691f3 0x24324c9c2fb07f9) (w 0x14a42e649958126 0x1b8c11d84c30582 0x14c4c9466b8cd6 0x257e18d895e9327)) (q (w 0x13024cbc4f50b61 0x99c05c49998a56 0x267645c86ce9337 0x26324cfc4a50b52) (w 0x1c4c2c649a18a62 0x23ee47d85bc9347 0x1bda4d2c55b09d5 0x141438946f78e62))) (q (q (w 0x1c8c2d247138b1a 0x23d436645fd8bfa 0x269e14e85a88e47 0x12d24d4c07b0819) (w 0xbec25a49ab8a0a 0x13e42d249ad87fa 0x1b4e36a86d2935f 0xb1c2e0897f0479)) (q (w 0x26ce29d898c9363 0x47a4dac5290b01 0xc430f86f50c7e 0x1bfc37484c0936f) (w 0x26e620386b90dd3 0x187401849bb8646 0x8f4433823a8c3b 0x26fe44585bc937b)))) (q (q (q (w 0x12da4e0c5310646 0x228c11449c389ee 0x24041f646af8d5e 0xef419d48a38b16) (w 0x1bfc37e49018646 0x1bfe1ec89188dfb 0x17024e2c5ff11bd 0x1c124e3c8df12fa)) (q (w 0x22262c385bd1112 0x1ae2447c88f0dc5 0x1ba438b49c990c6 0x273618283f29397) (w 0x3524e7c5051235 0x272c2c549d180a2 0x19d634486749397 0x12924e9c66f0479))) (q (q (w 0x1c5434b49d581ce 0x1ba637487368d2f 0x16f2317c7150c5d 0x275e35d86d50e72) (w 0x1be236dc7150db5 0x1aaa2fec5610bfa 0xc14416c3ed105a 0x1aae38a86aa93b3)) (q (w 0x25624ecc50513b1 0x1bd431640a18142 0x18b601880890c3e 0x1de2379c71d0de5) (w 0x18843bd49db8c42 0xfec20d878493bb 0x147c4efc0f9056e 0x25442d989db13ba))))))) (q (q (q (q (q (q (w 0x161c4b9840693b7 0x278607c851e93bb 0x23ce26088f30969 0x89a4f1c2f506f1) (w 0x218438349e5913a 0x186638e861890c3 0x25ce2c3897312d5 0x88a4f3c0f308a9)) (q (w 0xe24f4c0090016 0x27944c849eb892a 0x15cc2d749e58292 0xc14430887893db) (w 0x27be20d83fa90c3 0x1d743b188610ebd 0x2794125878c90c3 0x13d44f089ef10c2))) (q (q (w 0xa5c17081ed0b02 0x27ce16e803893e3 0x131c26489ed13e2 0x173424984950916) (w 0x27cc13849f18baa 0x14741e649f5844a 0x7b44fbc57d0b06 0x108c4fa826505c2)) (q (w 0x27c42cd8599084e 0x17342408493092a 0x73415c49f18baa 0x27c42a888ae93eb) (w 0x27c621188ca915f 0x1ed44fcc3d312cd 0x175445785b293f7 0x12542498038915f)))) (q (q (q (w 0x8242a9858293fb 0x154c16c85cc93ff 0x175445789eb1403 0xc143e648af8926) (w 0x1c0c4ed8879096a 0x19b439887250dae 0x1624201823b0cd6 0x13d4160848b115e)) (q (w 0x27c44fb89ed0b02 0x154c2ea84810926 0x19ae0ad89fd03da 0x9442ce84270e81) (w 0x19ae2ea866b0492 0x218428f89df0b65 0x1c0c2c3486189ea 0x162433588608e07))) (q (q (w 0x12044fb89ed0b02 0x122c4fe855303da 0x17544f88493115e 0x218615b85b28cd7) (w 0x160433587710a3e 0xb7424089f713da 0x22bc4fe855303da 0x13242ea89f10926)) (q (w 0x154c0f6848113ee 0x124c2ea89f113fa 0x19ae24985d511b2 0xf3243cc4c912b5) (w 0x13e42b048af8732 0x166246cc3bd0a56 0x43c094495b8baa 0xd2c20a49db81ea))))) (q (q (q (q (w 0x99c04989db0172 0x9c01482b893b7 0x27b616785c093bf 0x1b4423689d50b51) (w 0x25b420649d58e4e 0xb8a4fbc3230b16 0x1492171c2e50066 0x1e32172c027004a)) (q (w 0xa42914a03906a 0xf643ee45218a42 0x1b8e37b86e28a47 0xecc1ac46f78ac2) (w 0x4642544a0585f6 0x7f40aa8180940f 0x282e19684149413 0x16f241cc8390061))) (q (q (w 0x1a141694a0d8a76 0xb4e29985350062 0x2e2342c45b0b49 0x54a507c0190876) (w 0x10ec2d04137826e 0x14c1144a11899a 0x1a36386868c9427 0x285601183090c22)) (q (w 0x80401185f30cb9 0x17c62f880048be7 0x93411f87010819 0x116c3ee465d8106) (w 0x285e1ec84068fbb 0x185601186cb0c29 0x8a250cc0ed0451 0x8ea50dc05b054a)))) (q (q (q (w 0x8a50ec1e703ca 0x169415282a308d6 0xa942d44a1f8b4e 0xc2511c46d1443) (w 0x3b42d446198c32 0x145428b802a944b 0x140c2808022944f 0x186c38f860f143e)) (q (w 0x140651185410062 0x198a281c7250ddd 0x6405d45418e2a 0x186e126885c8c1f) (w 0x278a331c01906b5 0x6cc0ec46ef8726 0x4de0e2813683b3 0x28420e2c26f141d))) (q (q (w 0x14ac47849e384de 0xb4e29882d2941f 0x122fac5f50009 0x17e400245f78bee) (w 0x17e63098022800b 0x8a308c6110045 0x187c01840238c2e 0x184e32181348063)) (q (w 0x161a09ac6410269 0x1c142c346178e0e 0x190638485868c3f 0x1aea2c3c70b0b0d) (w 0x1b5436246438daa 0x18ce34486328d77 0x184a33ec6890cf9 0x1cc435f46138d12)))))) (q (q (q (q (q (w 0x19ee392867a8d13 0x4d235fc7250d81 0x1c9438141358e4a 0x187e38a861e8d83) (w 0x194a314c71d0c51 0x1c7c31146538e3a 0x195638f86548c47 0x1bc234ec71f0d39)) (q (w 0x1c3430546c58e3e 0x189638686248c17 0x17d2315c70d0c55 0x1bd42fc45f58e1a) (w 0xc637a80308bf3 0x191a2fbc6cb0bed 0x1a1c00246478d0e 0x8e3438022800b))) (q (q (w 0x13ca343c147096d 0xbe20e4c4eb0392 0x87400646cb86ea 0xff2378c21b0dab) (w 0x276c44380b7068a 0xd16218859f0126 0xdd41b7831307ed 0x1c0e0a488808deb)) (q (w 0x1c1627581c90a4d 0x1314383c405047d 0x352384c15b0d82 0x23842d3470b804e) (w 0xa7428287030e1b 0xbd418787048e2b 0x4ec1bb84f28e0b 0x14ac401471d8016)))) (q (q (q (w 0x26e08a809a8e3f 0x1c962b7857109d5 0x125e24d8035092d 0xec42ad8033093d) (w 0x141427d880c8937 0x1cc627d84b48ab7 0x136a508c11301a9 0x13ec4094a1f8a56)) (q (w 0x1e32515c4b51453 0xb1c3c64a2d9206 0x28c651687a0945f 0xbe2519c3ad0665) (w 0x6aa51ac3ad0756 0xeac0e4c4f30392 0x289c2754a37806e 0x6a451384ec9473))) (q (q (w 0x28ee041840c8353 0x28f61dd83b7109d 0x28fe1d383ad06b5 0x1dd2520c19f09dd) (w 0x1022521c75b04b2 0x1aac3614a4587b2 0x374072844d07de 0x2344018863f023e)) (q (w 0xf4c22b84a3094a 0x18ee31d811e948f 0x1d22524c61f0e69 0x25ba525c74b148e) (w 0x1b043884a4d80be 0x294627a85ae949f 0x143494a53897a 0x295e2fc863e94ab))))) (q (q (q (q (w 0x230c1134a59823e 0x294e1828a5294b7 0x187252eca491205 0x374063462b8c56) (w 0x8b2021c1010086 0x96441440c787d6 0x167252fc7630ffe 0x1842530c2670876)) (q (w 0x17043e34a638c4a 0x299e062884494cb 0x10cc534c2670b39 0x1d02536c74114d7) (w 0x1632537c59d04ce 0xb244274a7184b2 0x14c43e04a738596 0x29de29d888894eb))) (q (q (w 0x18da53cc2c70479 0x29ee06480650c4a 0x92c53ec15b1301 0xfba53fc903058e) (w 0x2582540c05f08ae 0x236c4b047238e46 0x29d42de48db8a62 0x2a1634d860c9507)) (q (w 0x2a1e40683bd0fa1 0xf841ef80c31061 0x2a2e0ad893e9513 0x2a3614c8145044d) (w 0x1164547c3b90945 0x5640ab88309523 0x2a561ef86c09527 0x198425c89930455)))) (q (q (q (w 0xa5c2dc4a97919a 0x52425b822709ea 0x16e633088cd04b2 0x2a6612c858d0e22) (w 0x1f0a54dc149152d 0x2a760a48a970836 0x2a7412488b50f85 0x1ccc5064a999532)) (q (w 0x166254cca99153b 0x2a643e24a9f8836 0x170254cc7c7092e 0x2a643ad4aa18596) (w 0x2a8e521858c9533 0x1efc552c5130b5d 0x92454b87331506 0x1f0c0a4841b0b3a))) (q (q (w 0x198452d4aa78f8a 0x20bc1c6884c9553 0x16e43e24aab8972 0x2a9c12c858d0e22) (w 0x1f1c24b8a990eb6 0x2a661f085f48b73 0x12da2dcc5b90ee9 0xa5c39a86db132e)) (q (w 0x265e39a8541044e 0x115c4b34aa78292 0x108c3a2874307a6 0x92412b859d084e) (w 0x259e39a86ab154e 0x17b2553c465151d 0x1eea556c3d507ae 0xf4c30f496792ce)))))))) (q (q (q (q (q (q (q (w 0x259c3f287ff155f 0x229c48e47ff8e6a 0x29bc51848a780be 0x259e2ce8249114e) (w 0x1d0a453c257114d 0x108c4538a4b0d52 0x1aa60a48967084e 0x19a422682790451)) (q (w 0x247435386b10d12 0x115c1e9825700be 0xf4c22b86a884f3 0xb2416582750f6e) (w 0x1ffc3dd87c30b82 0x9e452346a98f8a 0x9e62e082c90596 0x8ac1f4c3e90971))) (q (q (w 0x16240a48a5f0d63 0x163c3888661119a 0x2264369827904b2 0x1edc2c7870f0e32) (w 0x2a3213cc75b04b2 0x119442647ff84b2 0x9e435448a788d2 0x1f1c2dc84970eb6)) (q (w 0x16e633e873a84f3 0x9e63ba82790f79 0xc4c01582f513cd 0xfec1ff842f0736) (w 0x12c50846a983a6 0x3e4015886f08aa 0x16cc2d781d30d52 0x1cee1d586ee8d53)))) (q (q (q (w 0x259e3db82750d51 0x279e01186c908e9 0x9e613c89670f89 0x23344b3c1490979) (w 0xffc17d858f0e22 0x13d43e182b901f2 0x9d42d985af03a6 0x9643e14a478eb6)) (q (w 0x291e3ad8a471497 0x2aaa253c11f094d 0x297e0a489910a8e 0x2aae28383bb0ac1) (w 0xd02523ca470f6d 0x37c13e4ab18022 0x291c3e24ab38452 0x184114427984f2))) (q (q (w 0xf4430f4a478536 0x2ade041873c956b 0x13b255cc3d10811 0x7fc51e4abb8342) (w 0x29ba55ec5630ac2 0x1d6a55fc741084e 0x150452d4ac18292 0x273602f89cc94b7)) (q (w 0x2b0e3df852d0f81 0x2792562c51f0a32 0x16cc14b875b09ea 0x5245294ac78b5e) (w 0x25a40594a538db6 0x12f407c80f70dae 0x16cc2d784f5158a 0x1cd42de8149060a))))) (q (q (q (q (w 0x7c3da83d114a6 0x2afc537843b0f72 0x92c12b878d0e82 0x2ce3ad8ac70492) (w 0xfb225ec8d10945 0x1b0217fc3d505fe 0x23340a486b18d62 0x1f0c2c787110cc2)) (q (w 0x5d24b4c0b30eb6 0xe2529c1dd03ca 0x2cc5254ac58912 0x290c3b54ac792d2) (w 0x2ce0598969158e 0x25324b4c42714d1 0xf443fb494d8c0e 0x2ce05987c6958f))) (q (q (w 0x182c0ab801502ed 0x16430686110bda 0x2cc13c401580c2 0x9e639985c08167) (w 0x17d408286370191 0x199442f887c8c6f 0xf541eb85f08ccb 0x2ce05987c49593)) (q (w 0xbfe30682ff0be1 0x20ba059c0b30ee9 0xbfe25e861905fe 0x2a34114813f00b2) (w 0xb2c14e8227148e 0x1c9c2a086ab0592 0x1cac36987211132 0x2b2e5258467134e)))) (q (q (q (w 0x269c11483e70c0d 0x1c4438788b90cc2 0x9642c68259053a 0x269a565cacb100e) (w 0x1d943b584671212 0x1504381476b9596 0x187a566c7271597 0x52411686db07d2)) (q (w 0x269c3938541053a 0x52c17f43e988ce 0x8a402c88990286 0xb241658227148e) (w 0x2b3e0a18ac885ff 0x97402f891d045a 0x12f430c882f0cee 0x1b4c1f482ff0b12))) (q (q (w 0x1cac35585411132 0x119c4d387270e42 0xb2416382cb053a 0xbfe44588e484bb) (w 0x1ef21f4c8630c2d 0x976059876b04ba 0x19de1eb805907dd 0x8b41f7813f1591)) (q (w 0x1c8444c85c08ed7 0x2b46233888b934e 0x2a340db88910cbd 0x18d631a860c9123) (w 0x1cd2569c50f0c19 0x2b5e2e08ad59596 0x2cc12e8ad10f79 0x2b6608184a484bb)))))) (q (q (q (q (q (w 0x12a212ec25d0f8d 0x1ffa468c8d1023e 0x234441747ff910a 0x234639a86d10c7a) (w 0x17e401f86390191 0x234256dca8d0452 0x1c443308a8d109a 0x234616482cb0b1e)) (q (w 0x2b7642688e5105d 0x143c39a82c90596 0x169c4d3846b1446 0x2b2e5668acb053a) (w 0x8741fb82f30019 0x2436049890d0436 0x20bc08f83b50951 0x514116463d8c7a))) (q (q (w 0x2cc5258aca828b 0x2b7e0a4822c959b 0xf601e83dd0811 0x1edc12b8a6d145d) (w 0x9740598acb159a 0x101c022808894db 0x10744864089881a 0x2a3e2358a8e921b)) (q (w 0x192536ca6d0eb5 0x238450d4a6394c6 0x19e45594acb9446 0x288c39387210a82) (w 0x2a400883c09567 0x1940cc84f90952 0xb4017810501fe 0x2b6c35186250cb2)))) (q (q (q (w 0x184430a813f007e 0x8a413e827b109a 0x150433d86d3044e 0x1cd439987390c5e) (w 0x169c23588910b82 0x2aca017c29d134e 0x192017c02f053a 0x18940a4822d007e)) (q (w 0x169c23581b70c22 0x22e414e89a71446 0x150433d827d04f6 0x95c2e087350e66) (w 0x29b43ad829d15ae 0x1b1a054c25d0166 0x4fe23880b38bf2 0x2a63e380a90f79))) (q (q (w 0x18ea0dbc45b1115 0x12f4252861901ca 0x97622d87ba81cb 0x1c9a238c4670fb9) (w 0x18be4d386258c3e 0xb24417850d1099 0xe441e6463b8596 0x1a8e28785a68723)) (q (w 0xe2442746c7853e 0x169425184bd053e 0x170416482cb0b52 0x222e03580fa8fbb) (w 0x1a1a054c0a90ee9 0xb2441748918a1e 0x9643ff4a6d8596 0x25be029896e8fff))))) (q (q (q (q (w 0x248a559c48d1589 0xa6c50c49238536 0x2b164b783fa9433 0x8ea566c5190b6d) (w 0x21060ad858d1082 0x8a256bc0f107fd 0xb2c14d8a1901ca 0x1da56dc5c10592)) (q (w 0x32570c0f10096 0x239452f4ae386ea 0x23343ff82cb0b7a 0x96438886611246) (w 0x12923ffc5c11242 0x18fc08f84a9070e 0x2b6c46888e50062 0x1c6446386610da6))) (q (q (w 0xb241658a710e22 0x26da1c3c5c104b2 0xe1a468c4a5097a 0x28f425343878ffe) (w 0x1ffe0898454894f 0x11521c3c3870eb5 0xe1c3e14a5f95c2 0x29c6060844c870f)) (q (w 0x24d64b382971269 0x1f0a1c3c3870f79 0x279a1c3c3870e5e 0x3a425449e7871e) (w 0xffa56dc3bd12c2 0xef455882fb12de 0x95c39a86970a82 0x47c1dd8a5692df)))) (q (q (q (w 0x47e25284a30202 0x256252bc45d14e1 0x29b2538c46900c2 0x176c53a4ae58be2) (w 0x2ba62de87c515cf 0x2bae17983430625 0x1ed2576cae70b79 0xffc21782fb1562)) (q (w 0xa5c114805307f6 0x14c455e84f50b6e 0x28f65468923147a 0x28f43a084331589) (w 0xb2416585db0f82 0x1cd434b85410f8a 0xe1c57487370dfa 0xa640a24a3d8152))) (q (q (w 0x16dc27a8abc828b 0x52411682970536 0xfec0298531028a 0x176c3a087c10866) (w 0x28f43e282570596 0x1cd439b85410dfa 0x5161c380a915d2 0x28f60548ae7070d)) (q (w 0x16da558ca1108a9 0x95c5624abd852e 0x25844f38560958b 0x2b1421787b5077a) (w 0xf8c12b8923151a 0x24d41164923888a 0xfdc02982fb0292 0x248c3a0843307f6))))))) (q (q (q (q (q (q (w 0x150437e86d30f82 0x1cd439b87390db6 0x2a42ed8a3d0b7e 0x5163e28145070e) (w 0x2a6a491c11b109d 0x24d63998257085e 0x1f0449a896f0f69 0x2a41c385db15da)) (q (w 0x2a45768386926b 0x279e50380ba92df 0xd143dc83d90c3d 0x13dc3df434584ce) (w 0x52455e822c940f 0x15844f384f500a6 0xd1400f87b5077a 0x10cc2a082670a62))) (q (q (w 0xd1453f878c868b 0x1cdc37e87bb0e82 0x1cd43e087390da6 0x2a449a896f0bb6) (w 0x5160a287c5070e 0x1cd42a08a4d0f6d 0xd1612b87c10dce 0xc4453863f094d)) (q (w 0xbb400a4031905e 0x2aac46f822b0972 0x18f200ac3350292 0x543da8961114e) (w 0x2a3452380310a6e 0x2372018c2c90596 0x1b020b7c56502de 0x20bc46e81571592)))) (q (q (q (w 0xc4298816f076e 0x266a018c2cb0592 0x52253c093084e 0x1bf44bd864d0db6) (w 0x1cd42a08a8d0e6e 0x3fc14b827c802b 0x7fc27a863d0b6e 0x12a42b28561114e)) (q (w 0x543da83bd12c2 0x15045468a470a62 0x1bf4399867b0e6a 0x5639c86d30e6e) (w 0xf5456486910651 0x271c0ab86c107a2 0xcd40b783b711ba 0xd0414b80c682df))) (q (q (w 0x5cc0b884f50b6e 0xef44b085650ac2 0x54298816f0f6a 0x193436d87330062) (w 0x1cd44bd86970a82 0x1ce436987370dfa 0xd1454187c10f6e 0xf4420340158bb6)) (q (w 0x51400a87c48063 0x1b0200ac3870152 0x3d409440c787b2 0x1d6a0a2c0b70172) (w 0x11ac5694015802a 0xa744d38a230b4e 0x5c614e88ee82df 0x2b7a0b9c8f50d29))))) (q (q (q (q (w 0x269a0ffc3fb00a6 0x2674251434588b6 0x18fe22d863d934e 0x279428785450c75) (w 0xf6c203463b853a 0x95c565863a8c9b 0x18ec56a85bc8c77 0x22e4017463b84ae)) (q (w 0x18ec0db85c10e66 0x2392017c3e304ae 0x6de2a283210dd2 0x150425c89930459) (w 0x18640b787270db6 0x131c3da8149036e 0x1d0421982670b3e 0xa7416582c9145e))) (q (q (w 0x1d0421981fe82df 0x5bc2e087350a82 0x2a42f3829d005e 0xbe00a85a3070e) (w 0x1daa054c2571229 0x2a425e8a6d01ca 0x1aac2a088990da6 0x269c39387210e56)) (q (w 0xb2c16487b708ce 0x23844d340a9853a 0x2a456887b681cb 0x1ef43ad8015005e) (w 0xbe20e83fa802b 0x1932054c41907ed 0x543e3416f863a 0xeec1c6856083ff)))) (q (q (q (w 0x5ce0b9833a863b 0xcea1c3c60b0c21 0x7fc3ba438d8646 0xbd41c9831283ff) (w 0x182e0ab84c2897b 0x12da31dc4670ca1 0x194646e8505128a 0x1adc35580a11571)) (q (w 0xa7c28585a68143 0x2754547860c8a17 0x11b449146958da2 0xef44b08a8f0952) (w 0x1dae15085a88d2f 0x226437348e188da 0x1f0c2c6870f11df 0x259a48aca4b0f82))) (q (q (w 0x1a92491c3070a0e 0xefe1df89358046 0x16fa4a2c3051251 0x158229cc2c90a72) (w 0x217c30b496f8dfa 0x291c42689231327 0x238c4a44923951a 0xe24cec9291337)) (q (w 0x1d6a4f3c48308fe 0x22941f84915922a 0x270e0a489c2947b 0x1b9a523c97b11e1) (w 0x5242ee8257132e 0x92c52d49978f82 0x29bc518878d0e6a 0x177413a8149132e)))))) (q (q (q (q (q (w 0xc1451e8922932f 0x17042de853714da 0x17c1e88ab50e6a 0x1edc3dc87b504ae) (w 0x10ac20f84350e82 0x1f143e089970872 0xae248ac91503fe 0x274c3c6492383a6)) (q (w 0x16641a683ce932f 0x100425983a7072e 0x22a432049d38bba 0x245648a875a947b) (w 0x112a33ec67d0e59 0x1c82396c7210d12 0x23be3e0817111de 0x2452319c6330d79))) (q (q (w 0x14143b446bd91de 0x14dc18f89be91df 0x4c40da8198922b 0x24844348228836b) (w 0x177c2d9486980be 0x293617d83f6937f 0x239e20a83ad11cd 0x8fa02ac0550451)) (q (w 0xfba52dc23d03c6 0xa7422f8229114a 0x76c07785f2914b 0x169c2b181bf0716) (w 0x12d446e86510b4a 0x25ec45c86fd096e 0x1cd439987370db6 0x14c42de85310a0a)))) (q (q (q (w 0x1a8e15186a28ca3 0x12d2421c1431085 0xe041844a7f9326 0x3dc07c89d2951b) (w 0x12cc087812693a7 0x274c0158399158b 0x274e2d785b303a6 0xfec57086f508a9)) (q (w 0x2b464c989c29597 0x12d2569c8cd0df1 0x225c2c64ad5949a 0x4241694adf8ac2) (w 0x20fc261823f0476 0x26440ad86d710fe 0x2b9e360866c85a7 0x12ca574c6db0969))) (q (q (w 0xbcc1994aed8796 0x17c35783f08667 0x33c22a46af87a2 0x2a061e98a8095df) (w 0xacc578c39b0055 0x2bce2d985af0562 0xadc0154af58d52 0x52c25b4af7856a)) (q (w 0x2bee20b83fa95f3 0x247257ec3ab08a9 0xf4442ac96b10aa 0xc1c180884495ff) (w 0x19dc0a5814300c2 0x2c0e266859e9603 0x2462582c51309d5 0x25aa583c3d10e46))))) (q (q (q (q (w 0x25761e8805f12ba 0x8a2357c3050d5d 0x18cc053470d8e1a 0x18ce137859c814f) (w 0x52443e4b09884e 0x524332822a9617 0x7f41d989b48ccb 0x5e41a084c309ea)) (q (w 0x180434c8863096a 0x8ec3368671119a 0x19140a6417982b6 0x44c14a41fd955a) (w 0x52436c4645822e 0x47425546d984b2 0x2c361ec8828936b 0x21a2587c1a709d9))) (q (q (w 0x14ac4c1486984b6 0x249e19189269623 0xa9e2fc8681054d 0x8fa340c0870811) (w 0x24242d44b138cea 0xd9e1778366962b 0x8f258bc32313b9 0x169203fc2cf00fe)) (q (w 0x14344b38b198716 0x199602f866492cf 0x9c242ac3d310a9 0x42c04e4b1b8992) (w 0x2c760fc82e88217 0x159258fc1a709e5 0x117c2d44b21877a 0x2c960418ab89647)))) (q (q (q (w 0x13aa593c1030b81 0x108420a4b298762 0x153427544218126 0x119c4b14b2b86e6) (w 0x2cbe3048012965b 0x16fa598c2fd0971 0x1adc55c4b338a76 0xc1436e8b0a966b)) (q (w 0x2c2e2e885cc8dbb 0x1b72072c0e51101 0x10d42cc46dd80be 0x50c1154881898e) (w 0x5060a08844966f 0x294c2614b39828e 0x6f44264a5382b2 0x2cee549882f02ea))) (q (q (w 0x50625b86870281 0x2ce40a08a531675 0xc1c18088429673 0x2cee2e985ae9087) (w 0x162a59ec0f301a9 0x10c403b4a4f949e 0x25be4b78716967f 0x28525a0c39b0625)) (q (w 0x288c178846b08ce 0x285645c86c10b4a 0xb4a580cb0112b1 0xbb432642d38496) (w 0x2d0e07c80768c9b 0x2d161dd84650945 0x2d1e2c6886b1251 0x12941da80e7109d))))))))) (q (q (q (q (q (q (q (q (w 0x1462073ca8f0946 0xacc28f43b590c2 0x2a62430c5b30b5e 0x106c1fb4a9987be) (w 0x2d2e110800c9693 0xab40154b4d843e 0x13dc26d42ab8556 0x2d3e132859a855b)) (q (w 0x8443c64b518992 0xd6c199835c96a7 0xd7603983fa8667 0x2ec05c80490139) (w 0xf6452485c096ab 0x2d6646686b496af 0x12d25adc4671225 0xef4182856115a6))) (q (q (w 0x1be445c89ae95a7 0x11525aec8d908ce 0xf444dd4b5f81a6 0x20b627c882c96c3) (w 0xf02488c5051221 0x19c2214935926a 0xa94512822e96c7 0x1692512c6611172)) (q (w 0xa741144b658a1a 0x2da627d84b696cf 0x16ca446c88d0b15 0x13dc4aa4b6b8ba6) (w 0x2dbe02f894e96db 0x16a2040c0810811 0x1c06a4b7188de 0x21743808a3a96e7)))) (q (q (q (w 0xcbe17b832e8e03 0x12aa5bac5090c19 0x170a255c38f0712 0x2403b4b7792fa) (w 0x2dee46684b496f3 0x54a5bec13d12a9 0x78c2614b7f8272 0x12da0f1c5470b7e)) (q (w 0x119c4884b81825e 0xc9c51d4b83860a 0xb4e28282d2970b 0xd625c3c43107f5) (w 0xabc2db48d591aa 0x2e2e1e889d89713 0x25aa375cb130dd5 0xa742d347078e0e))) (q (q (w 0x17c12682289627 0x2e3e14e870c971b 0x2a32197c3a9065d 0xec451b43a985de) (w 0x2576126895c946f 0x524ddc52b1375 0x89435e40158b76 0x13fe27f8af88d7b)) (q (w 0x1af200ac2250029 0xf4c45246bd8b76 0x199612b8664914b 0xe2238c4710b49) (w 0x7e42ac4a8d83ee 0xef40b989189723 0x5ce1e88323060a 0x2e4e16e85570b99))))) (q (q (q (q (w 0xc9c19286751379 0x19d61e889dd0b0e 0x2da15fc0f9057d 0x4a409580f50032) (w 0x2e561f48998937b 0x211e1ea8143108d 0x2e5e2d285050f81 0x1e2a5ccc1490eb1)) (q (w 0x2e6e3d6875905a6 0xf445cec6250b49 0x2e862338505173f 0x1ef43e087b70f72) (w 0x2e961e886ac9747 0xc145d3c32311e5 0xc8c29d88f29753 0x183432981969757))) (q (q (w 0x23ee47d8916832f 0xf4c3bd848b0ef9 0x19443c14bad87a2 0x2ec6137860e975f) (w 0x3ac193850f1269 0x16942d484a3060e 0x1b4c4b18959080e 0x1ce435586b71172)) (q (w 0x25c41e887350e66 0x57c0a6440788ce 0x3d4093414d82b6 0x283c4e4840c824f) (w 0x1cdc373440d8646 0xed42d7493590c6 0x27260f981aa876b 0x6aa5d9c54b1471)))) (q (q (q (w 0x2ed627884eb03ea 0x2dde2988b7711b9 0x170e2e1897d0985 0xfec1ff84290625) (w 0x3ac30c867e976f 0x8ac1d281090376 0x8fc5298175044e 0x19a426184c50476)) (q (w 0x1b8443f883f0c0a 0x56c0a484b90dae 0x12404c41bb8496 0x19fe28c84ec8c0b) (w 0x27c2529c467122d 0x13ec4894bb98bc2 0x2ef624880389777 0x25e25dfc1cf02a5))) (q (q (w 0x70c113497984c6 0xaa5e0c14b096e 0x70c1534bc3819e 0x2f160338b86854f) (w 0x15362a6854f0071 0x21825e3c5df10c1 0xac40154bc98ba2 0xe25e6c2b31797)) (q (w 0x13d44a14bcf834a 0x16cc31085ae97a3 0x14ec2ff893e97a7 0x270c44e8702927f) (w 0x10bc263895a913b 0x95612a878c97ab 0x9942cf4bd78e82 0x134a5ecc4cd085e)))))) (q (q (q (q (q (w 0x23f647e88ff0876 0x27bc5a480f915e1 0x15e42b881d495e3 0x17342a8803897b7) (w 0xf444ee45519402 0x153c104857e97bb 0x2f8621683fa97bf 0x2ed25f1c8b90d09)) (q (w 0x45c4394bb586ea 0x22943e248738762 0x91a452c05f0f42 0x91a5f2c2df011e) (w 0x2fa64fe8be782ce 0x17b25f5c2df0071 0x154c5854bed8286 0x2c4c33e827c97df))) (q (q (w 0x27cc2e6467d853a 0x2fce2e88bd297e3 0xd72533c0c114cd 0x14c05d4bf5883a) (w 0xfb41e987ea97ef 0x22141144bf992c6 0x2fee1ff8053110b 0x2ff657e86ef08a9)) (q (w 0x1c1e35a866d0e0d 0x19dc1f9884707d9 0x2284497884790fa 0x12ca497c305119a) (w 0xb144174bff872e 0x223c2614c018586 0xac1b78a38911f 0x301623387bc9807)))) (q (q (q (w 0x20b2603c5a50f6e 0x2db4408482d88ce 0x302e2f485ae9813 0x1704606c8e30969) (w 0x304623388a2981f 0x203c3f2882d100d 0x24fc408482d902a 0xc8c3e94c13903e)) (q (w 0x204449a8a0e982b 0x1e7a60bc81f0fea 0xb4e3b7878905a6 0x1e1a2e1c15b0b85) (w 0x30663b6879d0376 0x305e3eb8c17102d 0x1e2249fc15b127d 0x20743b78a290db2))) (q (q (w 0x8342f285809453 0x162c398880e841b 0x207a60dc6db118e 0x30444054a299452) (w 0x304640e881f0fd2 0x207c2c5886b1455 0x238c3984a2b903a 0x238e407881b1666)) (q (w 0x1d9a60ec7310f7d 0x12e439887810292 0xb9a610c6db183f 0x87c01b8035091e) (w 0x1e9c1e887a49847 0x1f8c1e887f0984b 0x2e407a8078984f 0x283c3bb4079816e))))) (q (q (q (q (w 0x2362614c77b0f02 0x24a440846e38dc6 0x30b62ad84b49857 0x30ae6168c2b102d) (w 0xd441fd4c2d919a 0x30c609e888c985f 0x352619c1ff0f61 0x19443d64c3581e2)) (q (w 0x30cc61bc1ff0f66 0x1c06a84549867 0x22645324c39822e 0x238e471881c94cb) (w 0xc5c15e80271871 0x7cc2764c398016 0x162c3e14c3b83f2 0x30fe5eb858c987b))) (q (q (w 0x13dc40b4c418f86 0x30aa621c55b1022 0x30e2615c7350db6 0x30bc1894c39843e) (w 0x2ff406a8c35004e 0xcc61c800b000e 0x179c2ce40d59876 0x1036041840c9873)) (q (w 0x1fd440b87510f3a 0xe2622c7d71022 0x356611811701aa 0x303e2ad8c0f0f8d) (w 0x205c2e084f71819 0x3036607881f1022 0xc6206ac21f01a9 0x1c2a607c34d072e)))) (q (q (q (w 0x1c2e18a83190012 0x1c444668c1f0f89 0x238c611ca430b1a 0x311e328881491c7) (w 0x238a624c55b0b4d 0xb042e482e30422 0xbec2c084cb098e 0x1c2c0f681f9181e)) (q (w 0xf4441648e38066 0x20b63f2881b0fe6 0x303e2c58c2d0e21 0x2c42616c2fb105a) (w 0x1db43fa8c4b87a2 0x20443f388170f3a 0x122c61684cd1746 0xcc38582dd08f6))) (q (q (w 0x303617d8c0c8e17 0xaf422a870b0582 0x12e0258c348e17 0xaf422a88e30e15) (w 0x1ebc5cc888c8e17 0x16da471c77503fe 0xcc0288c2d967a 0x1c2e15e84550e16)) (q (w 0xb9a5eec32317b9 0x1c2e385811710ae 0x1f0a61ac87f141d 0x29943874c4d849e) (w 0xa3c22a4a658b1a 0x1c2e3858c4f857a 0x1cc2628c15b1095 0x314e2c5886b90d6))))))) (q (q (q (q (q (q (w 0x1154069c0d30019 0xd341cb83cc98ab 0x3166028800c98af 0x1ee43da8c350f7d) (w 0x156c3e084b50dae 0xfec2198c450ab7 0x160462c830d099e 0x12c17d81ed05ba)) (q (w 0x122c62b80390222 0x123c2e585c908f6 0x1c2c06a8bfd0222 0x16042ca85e48223) (w 0x1c5c61e4c3598ae 0x27bc0258bfc987b 0x315c24f85810bca 0x12b4257858098b3))) (q (q (w 0x2ff402583fa98b7 0x7b401b8c5918b6 0x45c08882e703f2 0x1b4006470b8e16) (w 0xb043858c0c98b3 0x13ec5d541118222 0x203c40d87d50fe6 0x2e665cc87728e17)) (q (w 0x16dc5fe80f313a1 0x133a088c1170222 0x2ff25d5c5e50b02 0xb82088c111051e) (w 0x2d743bc4c0d806e 0x1e0c3bb877f0f02 0x1ed450787c096bb 0x25ac39f4c5d8f72)))) (q (q (q (w 0x1f8a39fcc250f4e 0x1e443e48745081a 0x1eb2206c7e10fb6 0x26e262fc7ab09f2) (w 0x1fdc19183d10a56 0x318640987d91032 0x20443ce8a8b0ed9 0xe41d58b5e98c7)) (q (w 0x2cce4be8b3298cb 0x207640e8c471035 0x442623c8850f11 0x45c42b8c3b9876) (w 0x215e61d811705ce 0xa46277829108a9 0x2062627cc4f10ad 0x21cc14842d385a6))) (q (q (w 0xc340064873897a 0x319408880d510e6 0x313c08b88571876 0x1f944b187f281ab) (w 0x217c45487170b16 0x217c39841118dbe 0xa743ba4857987a 0x30ee10a800c90e7)) (q (w 0x283c40b4c3d842e 0x313e40887d70fea 0x1e02632cc290f05 0x26be4d38783135e) (w 0x1692633c2170019 0xc4a4d7c9af18be 0x26ac40f4c5f8996 0x68c2784c699032))))) (q (q (q (q (w 0x7cc0f681d498d7 0x31be263831298db 0x1efa638c9610f69 0x215c3df4c73922e) (w 0x1e1a42bc7c505f6 0x31cc3e24c758292 0x20d263bc7111172 0x1ec4408879d0a76)) (q (w 0x85c08580b698f3 0xb1c3ce410b8176 0x14ec3df4c7b8f62 0x31fe44c8c7d8b7a) (w 0x320e2c68c818e1e 0x2842506c8991419 0x11540138c8580a2 0x322625e8313190f))) (q (q (w 0x12a642cc8508a9 0x2ff41fd8c8b8226 0xc5c15e8c86991b 0x32241a88c8d191f) (w 0x324e16387909923 0x32560af85ed0d29 0x325e3fa89190fad 0x32442a584bd09d5)) (q (w 0x326e0cf80389933 0xfea64ec06b0019 0x1340064c9f98b2 0xaf409d83fb1943) (w 0x152c2e6872509da 0x32641a880d51922 0x326655d800c8e4b 0xaa645cc8b08a9)))) (q (q (q (w 0x1d40368ca39932 0x329e64e802a994b 0x326e2768bcf1936 0xbec23e8ca511c5) (w 0x32962de87c691c7 0x1ecc654ca43119d 0x13aa3d9c1ff0f5e 0xdcc64d4cab857a)) (q (w 0x32ac18883fb1916 0x153464884d506a2 0x11f41064c9b9922 0x83601983170052) (w 0x83418888e307f5 0x13541a683510e4a 0x1eca106cc9b1922 0x834294847d187a))) (q (q (w 0x30d2106c7251936 0xfec01b820918b6 0x1c2a684ef0356 0x115464587ff1422) (w 0x9c0148393062a 0x32441068c5f0996 0x684278420d8e4a 0xc565e784ec8343)) (q (w 0x12620a80490019 0x2c2a392c29d0501 0x7fc3d047b38a96 0x32ac1888af711c7) (w 0x2a942db856f0bbe 0x135406a820d0f66 0x16e413f4b0b9922 0x1f1c3d08a2f145a)))))) (q (q (q (q (q (w 0x153410884ef031a 0x16dc05e829713be 0x317c1c984550ffe 0x324410687b31616) (w 0x17ac2e6420d81aa 0x11ec2f7882c84ff 0x1ece1a884ce8b73 0x1f02416cb130efd)) (q (w 0x2f3e3e28b0b8ca2 0x323261ac6510f35 0x1ece1068c8f0f66 0x16e662182fb0b71) (w 0x1eae3d58b130f01 0x317e25a882b1625 0x155c648c19f09d9 0x1eb44d387829937))) (q (q (w 0x29062ab8a409957 0x9fa656c5570071 0x1ecc06a88590aae 0x16f46344caf841a) (w 0x1c4438788cd1132 0x32ce626858c9963 0x1c444668bcf18d1 0xbec657881d0b16)) (q (w 0x7d42784c69841a 0x67c6534caf89d6 0x32bc1b7831509da 0x3d42f184b2996b) (w 0xac0a78ca08bc7 0x163412481810bc6 0x14a40fb81ef1962 0xdbc40e83fb196a)))) (q (q (q (w 0x32bc15e8039195e 0xd541a6803905f6 0x11e426784d106a2 0x8343d98c6908f6) (w 0x11520a7cc6908fa 0xc5c15e802713a2 0x133c1a88c8d03df 0x71c33f42bd841a)) (q (w 0x3e42f482b90b8e 0xc441fd85af15ee 0x133c1a881ef0b6e 0x178e15e814f041a) (w 0x1d4a39fc73f0f15 0x1fdc3f4879f164a 0x226447a873f145a 0x1ece3878c3e8e7f))) (q (q (w 0x311a39fc7c30e7e 0x60412487c3119e 0x134433f8529151a 0xd540e681cf038e) (w 0xdbc25e802b15ee 0xfec0298c8b01f2 0x16bc14b84af08f2 0x178c23d81ef0b6e)) (q (w 0x7be0a7820d057a 0x11f42f442bd8922 0x8340f785af057a 0x119c3ed414f829e) (w 0x24643e441ef8fda 0xe343c7420d8fb6 0xd5648c878e857b 0xb0c16281951061))))) (q (q (q (q (w 0x24ca161c27d0502 0xef415e438d8646 0xaf63c787970f26 0xa0413e81e10331) (w 0x15940de856083c3 0x115424786ee837b 0x1ef459687b88bc7 0x2ca233fc7b70f8a)) (q (w 0x1c41fd437386e6 0x20c656387e8903b 0x2cb43f049d19822 0x14ec40887ef1006) (w 0x1c3c45088990b7a 0x14ec5b04ac78e22 0x203c3ea87e50fe6 0xd72594cac70b16))) (q (q (w 0x25f463c4c11885a 0x21cc3d04c4798c6 0x202448087d698c7 0x16a2480c7f5102e) (w 0x7bc3fa4c6998c6 0xfec10a8c5883df 0x32c6644835118f3 0x1734248848f1159)) (q (w 0x317a65bc5d5196b 0x1e843e087750a0a 0x323c65b8cb105f6 0x32c63e2814f01aa) (w 0x16ba65bcb9b0ee5 0x32c6658814f0b9e 0x269665783731349 0x12a35ec6bd0ee9)))) (q (q (q (w 0x322c5fe86ef006a 0x20d412589808097 0x1e7463d815b0a62 0x1ec440b876d0f0e) (w 0x20d663087e88f63 0x53c647842b18f1 0x1ec435e8cb69303 0x13344c087c70de2)) (q (w 0x322a3d8ccb1029e 0xfec3d88981897a 0x1ec60a78c8f0856 0xfec3d884c71301) (w 0x1ec60a78c8f0856 0x126e006849b1575 0x32c424d82150091 0xac03683430f62))) (q (q (w 0xc441a883fb00ea 0x1b6c60e4049991e 0x12a1a1cc470e6a 0xd4464783fb0092) (w 0x133465887b11866 0x322c1fd4049829e 0x1260248c8886a3 0x321a1a1c3431461)) (q (w 0x1242638c6f097a 0xe4c6424049829e 0x1242db82b715ee 0x1d640dd878a8727) (w 0x1334378877503fe 0x17741c989df0626 0x1242d185af0b6e 0x12617d814f1962)))))))) (q (q (q (q (q (q (q (w 0xe20a7c54b1805 0x78c4274393995e 0x206c23388068937 0x12e444681110fca) (w 0x1e2e4a387308223 0x1efa3d8c4670fc1 0x31d43b6494789f6 0x300e0be81fa9303)) (q (w 0x23a648088e9189d 0x122423c8b2913a1 0x203c3c5881a9203 0x2ca662688ce93a3) (w 0x1f0a619cac30b79 0x308c4e84c479846 0x294c3f24c61852e 0x162c393880f100e))) (q (q (w 0x44456389811836 0x204c3c5881e9303 0x306e294898c958f 0x162a637c16503f5) (w 0x2d340244c759902 0x315610f8c548093 0x23c263cc5d51401 0xdcc1c94935926a)) (q (w 0x2ca43e143738ffe 0x5f40fd83938a52 0x14a4594870a82fb 0x75401583970b02) (w 0x8641498a2b02fa 0x135410482fb0512 0x27446268c829653 0x3545944ac7958e)))) (q (q (q (w 0xbd41b98455019e 0x31840ea4b298092 0xac0a8819d040e 0xe4594830b0996) (w 0x2c17d847908ee 0x11543ff8373019e 0x1602594c04905ea 0x5f21d3c3a70762)) (q (w 0xe40ce81d50432 0x16020bec20b074e 0x86401c82090726 0xac1cb830f1202) (w 0x135406780d502fa 0xaa0bec2fb1456 0x24041d3830f0416 0x306c2c0439385f6))) (q (q (w 0xe4c01c8c570412 0x28ac0be829713a2 0xdcc06782fb09aa 0x12417a84550ffe) (w 0x132c623417d9652 0xbd41b982fb02fa 0x1d6a0bec2130092 0x2602129c78d04a6)) (q (w 0x67401c848908f2 0xc2c186802b17b6 0xbec26a81511452 0x11e45d543938016) (w 0x67460181d4874f 0x201c27d8b5a9303 0x2ca61e889189453 0x20f45d5c7e10fde))))) (q (q (q (q (w 0x1c2c4d98c1b8fa2 0xc3c51585e508ee 0xe9c01c89810056 0x35417d83930996) (w 0x84c2bc856f0aee 0xe9e0b381fa8727 0x308c56384790072 0x15bc06a89d10bca)) (q (w 0x1c2e17d82970af2 0x7ec0aa878b1825 0x240423b80391836 0xaac185830f0bca) (w 0xa5c14589d10e16 0x33c06a82fb0726 0x11540be85790ade 0x12417a83730ffe))) (q (q (w 0x20544cd84b482fb 0x1f1c619872f101e 0xdcc17d817d1886 0x26020bec04905ea) (w 0x135401582050512 0xa2e2a9830d061e 0x674103828903a9 0x21ac60d419d8056)) (q (w 0x28a43f242ab8b16 0xaae155880f0faa 0xf4438788f5192d 0x206c3fa87e70b16) (w 0x4f40ce830b0556 0x35417d828b0222 0x11ec3ff848f0072 0x33c1b9817d0916)))) (q (q (q (w 0x44602482f508aa 0x4442dc830d099d 0xbd41b9817d0916 0x2eac3e841118092) (w 0x16dc1878bca82fb 0x44414485b6833b 0x44602482f508aa 0x12417a837310ad)) (q (w 0x11543ff8c2c8517 0xbd400481110516 0x1cd463e41118092 0x84c60c828b9842) (w 0xe2155c2750992 0x1f1a185c48f18f2 0xc2c1b982fb0556 0xbd408882190ffe))) (q (q (w 0xaae088892b0092 0xc2e18c80271561 0xa2e3e3828b0f89 0xbd41b982ab1919) (w 0x84414543938092 0x165465a87c70686 0xaac26482fb0726 0x12417a811106e6)) (q (w 0x131c004830b01aa 0x12417a82ab0222 0x1f1a06ac1111256 0xbec61581119866) (w 0x1e6c4ae874e8517 0x200a155c7e30fe2 0xdcc145430b8f62 0xa2e02482f501aa)))))) (q (q (q (q (q (w 0xe21a1cc5d0f7d 0x23a21c9c47908fa 0x122c23d82fb0ab6 0x1b7c454867e8ab7) (w 0x156c1868c43096a 0xbec145847b0916 0x35402482f506e6 0x1ffc1448b3c81ab)) (q (w 0xd72144c5b708aa 0xa2406a428b8866 0x126024800905ea 0x39206ac53b11f5) (w 0x1e0c3a7814904ae 0x3963b488170f5a 0xa263af815b0f21 0x1d944018c4b0f2d))) (q (q (w 0xef43e4455b8fbe 0x28bc3e345958fbe 0x19fe4a5880e8b73 0x80e30c865b0405) (w 0xfdc1ff80730885 0x1c2e15185a88dbf 0x2c3a3d8c2cd0c31 0x2cfc1fb47e58a9e)) (q (w 0x119c3e7485787fe 0xbe4006486b8f92 0x21ae43587d691d3 0xcf419f83850785) (w 0xf0e14e827a867b 0xcf62fd86a50679 0x208a2fdc07507fd 0x280c3d048238862)))) (q (q (q (w 0x200c54385609203 0x1b41ff499b901a 0x27460a48b6880db 0xe2c0778a15027d) (w 0x13fc60f8917125a 0x285627d88cd1172 0x28a61ff843115c1 0x3bc1d18a8506cd)) (q (w 0x24b443a838b037e 0x1b6c47d8b690e62 0x1ccc28188b90e6a 0x143425a48fb8b7a) (w 0xca42624a2b860e 0x16a2001c00302ae 0x119c4ea87dd054e 0x262402449399272))) (q (q (w 0x10a41fb4a8585f6 0xf0459384a8950f 0x8c42686a5105e 0x2b1e2358b649563) (w 0xe72587c2a516e1 0x177c5524b3f86de 0xc55686c096cb 0x2c3c426860d0d22)) (q (w 0x224438b88631172 0xe38888cd1456 0x23342868b190969 0x212400646919172) (w 0x12d2424c1a31576 0x151c2614abb871e 0xf44360415982b2 0x1edc23b87b91633))))) (q (q (q (q (w 0x24e25b8c58b0e22 0x1f143de86910006 0x1c6436988b9118e 0x233c2a2889912a6) (w 0xe2c6870f0e22 0xa237c46f0ed5 0xe5b884d5066a 0x231c34889390f79)) (q (w 0x1c4438c86d31172 0x2dc43e2870f1132 0xe2c5800304b2 0x2ac23b5c8e114e5) (w 0x2754448815911ca 0x1a4443188990da6 0x1c3c38c88c7119a 0x1f7c2c587110e2e))) (q (q (w 0xcd42ae80030fce 0xe3ad8b7109aa 0xe7249ccaf70b6d 0x12d25b8c36f0792) (w 0x1a841e083070712 0x12942518b270c32 0x290c11787748713 0x51c0e184b907d6)) (q (w 0x11a449c8ab10d0e 0x15743de838908ca 0x2dc20a3c8e50a26 0x1b4c0a3422f8a26) (w 0x1c4438c88cd0cc2 0x22642de85470b16 0x8bc19a858b0e1e 0xe7c26041478f6e)))) (q (q (q (w 0x144c024814687d7 0xacc2db414796ca 0x7fc0d887590056 0x119423489391562) (w 0x16f447285470712 0x233444c86d30eca 0x162c388870f0e32 0x15745b281470ebe)) (q (w 0x144c024822f066a 0xe63a84d50006 0xe720a3c0670019 0x14541b783c90622) (w 0x12454384d48363 0x1ef43b587a0845f 0x1f1410986911122 0x22e444c88e50b82))) (q (q (w 0x162c388870f119a 0x259c3518ab08793 0x1ef43ba87c51446 0x233445c88990da6) (w 0x1c3c38c85450a8e 0xf245518ca90e22 0x8bc1e4c75b066a 0x8be2ae84d50006)) (q (w 0x12cc07ac0f507f5 0x1d461746878852 0x1b643ac46a18bf6 0xf2426a47598ee6) (w 0x15c42b98a270d0e 0x31d4001855d045e 0xac4471422f89aa 0xffc2ef80f90056))))))) (q (q (q (q (q (q (w 0x2a9402485b71272 0xc0d8822f0a26 0xe3e184d518ea 0x255a117c64d0611) (w 0x1302158c82f0782 0xac21e4c545064e 0xac6011884d0d4a 0x19fa343c1a70071)) (q (w 0x14ec47d85bd12fa 0x246c3f3467f901e 0x257c51c46a58fae 0xc523b5c37505f2) (w 0x34448c0390a9e 0x255e0058bb491f7 0x1eda448cb2b1121 0x1a8c306496788ce))) (q (q (w 0x2ac625e83fe92fb 0xc1446688a1108d 0x13fc41586a2908f 0x8b40a181e09057) (w 0x29cc32a80ed01c6 0x269c36385c114da 0x198433d86911132 0xa74388870f1172)) (q (w 0x2dc60b38038964f 0x1daa5d5c3231475 0x2a145a6837515de 0x1c4438b88cd10c6) (w 0x82c62d476b8b16 0xffc03a8a270056 0x2c9c3d04bb587ee 0x28c410888e50eea)))) (q (q (q (w 0x1dac2c584d70f8a 0x31d43b5c7c30e5e 0x2c9c33f881a964f 0x18a33fc4450ed6) (w 0x12ac0a183410146 0xf5c56480210772 0x246c45183f30a22 0x1a6445083051216)) (q (w 0x1c4446687190da6 0x704453858b0e2e 0x1c44466890b1236 0x2b3c25c40218b16) (w 0x32031c8cd0d82 0xc1403140a3843e 0x1ed2031c7cf0efe 0x188c36280630042))) (q (q (w 0x168c2ae87a114da 0x22642e088e50e22 0x16da010c58b0e1e 0x16ba031c4ed050e) (w 0xd061b7839d0aee 0x18e2de852900c5 0x162c38788990a26 0x24e426b80208773)) (q (w 0x2d941a087b70a26 0x132c1dc85130092 0xac0e384ec8043 0x15dc2b780f9167e) (w 0x842db85af07fe 0x19fc00185130092 0xe4d987bf0f86 0x50c42389310d81))))) (q (q (q (q (w 0xe00187c28043 0xd0646686610d61 0x9660a482591162 0x27840798bfd07fd) (w 0x16cc55285af0a3e 0x12ae353891e8773 0x92c54583410dc9 0x289c44846238292)) (q (w 0xe00187c68cff 0x1ac62d985710b6d 0x219a3b5c43106b9 0xe4427748478a7a) (w 0x27842d743918b02 0x16444b68b289147 0x21f40a580208b23 0x19443fa48b1919a))) (q (q (w 0x19443f3490b8fe2 0xc5e7491f8fc6 0x1c3c44c8a829263 0x11ca4d9c58b12db) (w 0x1b2601184738d92 0x1f1a545c6511009 0x21bc64249319262 0x16cc17282af15ee)) (q (w 0xc2f483b50b5e 0x2cfa567c4771262 0x2bdc2d68b27878e 0x49430745ad876a) (w 0x183e21b826900de 0x146402485ad0b6d 0x84c39789008b5b 0x183c2d68ac30422)))) (q (q (q (w 0x84c108873e8b5b 0x134426789310b5a 0x30fa2d6cacf0006 0x2a14108885f0e2e) (w 0x133c2d68c11150e 0x226448045ad8006 0xed463a460f8e1e 0x24c400185ad0bd2)) (q (w 0x140c15645ad8f86 0x1632397c35f0e66 0x183e12482630c1e 0x1cfe2988a8511a9) (w 0x1cfa46ac96d0b19 0x1bf443185610766 0x14c43888717119a 0x10dc26880190b16))) (q (q (w 0xece27a8003099e 0x24c400187c10b6e 0x76c1c285f28e7f 0x158c2b088dd0372) (w 0x233437e8863096a 0x162c4aa87110e2e 0xc268816b0a62 0x13d428c80db0f82)) (q (w 0xc39f85e90b6a 0xc3e0473f9262 0x604131890092db 0x218c44c88dd02aa) (w 0x7340e787170e1e 0x2ea480c58b0a62 0xae409280f90c1e 0x2c9c5e685311202)))))) (q (q (q (q (q (w 0x642d689310092 0x10dc4b6873f09a2 0x25b41d98003099e 0xece298860e8177) (w 0x2ec2f485af1261 0xecc50440bb8006 0x1bf4431856311ba 0x162c29880190e2e)) (q (w 0xc26784d116fa 0x25b405d84f510a6 0x2ee3e189310e7e 0x26321d9c43107ed) (w 0xc05d84d19586 0xf4444440bb8f86 0x1cfe43487b68c1f 0x210c308846507e5))) (q (q (w 0x50c0a5829b0bea 0x221445083d507ae 0x17c38888290682 0x1f8c3d6892104b6) (w 0xf563c1874f100a 0xa5c3a0873f0ee9 0x1246058a870b6e 0x133c49885ad0176)) (q (w 0xe7c1df43d78006 0x8c2398676877f 0x52c3f183071086 0x2a1425b84b5150e) (w 0x163438888cd1142 0x168c222874f04b6 0xe141df44738942 0x12d42b088df0296)))) (q (q (q (w 0x233437e8863096e 0xefe29887110e2e 0xcd425084730b16 0x13d428c80db0eea) (w 0x24c42d680bb07ae 0xaa2239c003099e 0x9d430a80550d06 0x1f8c1ea83071086)) (q (w 0x96c28c80db0b46 0x52c49087110cc2 0x15627a874f12aa 0x1b042e083dd15c9) (w 0x127c27386450f5a 0x2bf422a864d0792 0x2a457080f90fe2 0x2a1425a805507fe))) (q (q (w 0x218c44c88f50286 0x1c5c3878955119a 0x1dd43a789210e22 0x2ec1eb84f50a32) (w 0xc26789310b5a 0x183c194405588e6 0xbb434786930612 0x237c0a583b70046)) (q (w 0x12dc25a8561063a 0xefc46686fd10c6 0x162c29887110e2e 0x146406d877500aa) (w 0x24c42d683d709ea 0x15600184cf066a 0x134205dcae117f9 0xe3e1800300aa))))) (q (q (q (q (w 0x15625b88430969 0xca20a5c8530b65 0x322c1ff42a994aa 0x2bdc1cd8395063b) (w 0xca62d985af055e 0x2ae2001c0030f8d 0x76c2b1411f823e 0x218c37e85350986)) (q (w 0xf260388b86877f 0x1d6a1eac47b0005 0xf5e160878d1082 0xed2239c36f1765) (w 0x15dc2e644cf8ba2 0xac1b78b3f0522 0x2ef2148c0490a96 0xc0a78b2b1936))) (q (q (w 0x319c248889089a3 0x94001821312ae 0x27242e644d189a2 0x319c1ba84f30b5b) (w 0x1a4e25287bc8d07 0x92412f83d70b99 0x1be0378b7d046a 0x6c2208a3306b1)) (q (w 0x1f142d3829700de 0x84c341800b062e 0x289c2b984f509aa 0x1c4445c85150a2e) (w 0x13442b8848b0b16 0xc26783d50a96 0x5fe0bf823480df 0x1a60348ae31915)))) (q (q (q (w 0x5fe134817f016d 0x4ac07d845309e5 0x12444fb807b02fe 0x122c3dc85cd1392) (w 0x169c14b821500d2 0x10f410987b50d4a 0x289c27a806f0996 0x1c4445c88cd0a2e)) (q (w 0x13442b8848b0b16 0xc26783d50a96 0x1be110884880d3 0x322c248837511f5) (w 0x1bc1ff848f00da 0xc03480490a96 0x1bc350802a80df 0x1be03484d50362))) (q (q (w 0x152c5da848b0dbd 0xdbc148831c82ff 0x124001817f0052 0x12403785fb0996) (w 0x2c2d6406f80d2 0x84c25e831309e6 0x145c28a85fb0d42 0x1a40378571144e)) (q (w 0x1732034c0030a96 0x13b2037c48f10da 0x1244247854b0d0e 0x31a43e2417f8006) (w 0xdca11ac7111172 0x2c643db425f86ea 0x162c388848b0f72 0x9c23942698006)))))))))) (q (q (q (q (w 0xc5e0cf8bda8523 0xfe407d84310255 0xac1acc0cd00d6 0xe40d8800d062e) (w 0x1244448815104be 0x9a402484cb091e 0x1a40bf82bb0bb2 0x300a1b9c0030ba2)) (q (w 0xc5e2bc8317033e 0xac1eac06b07fd 0x2cfc01c800d062e 0x12442e4889104be) (w 0xaec1b984d5091e 0x152c2e8857702fe 0x9a402480690006 0xdce1048038862f))) (q (q (w 0xf5e26a83cd0b02 0xaec2a58c6d0b99 0x10f41ac814e887b 0x54415d825f001a) (w 0xf5c26580391122 0x123c148854b0092 0x9a418b849108f6 0xee40bf800300d2)) (q (w 0x169a0a7c269062e 0x9a63d0817f90e6 0x1f14148c7111172 0x144c27a80690b16) (w 0x280442c4069829e 0xc0a7857100d2 0x1edc52987bc80d3 0x1f140a7cc730616)))) (q (q (q (w 0xc2e2c587111172 0xc5e2c589470521 0x1d040c9853d0561 0xe2c0df82a10f7a) (w 0x2da4496887509be 0x1e843df84fb0e62 0x233428186d30327 0x162c1af87110e32)) (q (w 0xffc19a88231916 0x157463983170dbe 0x1a42b880490bb2 0x22e43e280030916) (w 0xc2e8858b0e22 0xc2e885d90616 0x2a1436f42b180d2 0x162c38888cd062e))) (w 0xd66001848b00d2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,139654621634779),(2,224854557343762),(10,1008898684031033397),(16,1032471312351421610261391704101),(17,224855228514332),(23,118211795427476),(24,188022327517254),(30,188022326992915),(33,1270046982970499095),(36,129758010237125),(37,1053962722549907605),(42,13134568215973757943826),(49,14094452012777966362751),(52,9150670557278388314233),(54,117111143178387),(55,1153061708313092283),(60,534854176828936405283429826696),(63,11437553313642614874137),(64,1540278906819698713),(68,103373414358607431060406296),(77,117657945956498),(80,15532572889063620878361),(81,13020651666),(83,12654718649889257062408),(84,118211795820740),(89,191869879681052),(93,8634062623128440471701),(99,27985141847),(105,986394983572717723),(106,69827377848412),(114,623994322212008072021699067996),(115,7139717694815054989658788267917342),(122,118761551306909),(133,534854781291855235190636052616),(136,210023768522986),(143,58492968678424516003266866959299608600),(147,88521290481813),(154,1878024136908111907),(155,12080996517),(159,29017651170518961221894172),(160,107598382784731776127565842),(162,67707815720608279433494664),(163,959373384130699413),(165,1153060608734486715),(166,10773146265616138952741),(167,1711496516295360637),(172,196821104582697),(183,188022327418947),(184,1711436585461309493),(185,508960090045980745),(188,5192893567699168426237971558375432),(190,12618626906392110891114),(191,1711466822836781115),(201,34714700806110459623995541625021994420759498932296),(203,22971730602180279628218396),(206,76473265913203121821540508),(208,1062978718233108643),(212,8892402629444485013660),(216,8892389109851255054537),(218,1342130966160039973),(219,8523472969),(221,4575098806944158621737),(222,1657386792661942317),(226,9187383865151929393302),(228,8781708636061336715426),(236,1342104578082299938),(240,777516413555760094552778883098),(241,210030746918959),(247,9298167937128117018710),(254,25692736060538478311809058),(255,1144037462735388731),(257,4132421980222996709406),(262,12618536833299245596754),(279,103375111459069910397288517),(282,1697995610467500124),(295,100067638714425),(297,100066833408057),(298,100063678767129),(300,66526158168105),(302,119855156830301),(303,129758144454851),(308,1711470125062791276),(316,27918327870),(319,77078319276470424458494142),(324,954863187835650087),(325,136903493329049),(328,1697959326180679788),(339,4021732515179359797276),(340,25994783138088236209160210),(341,594275904210571140567858118709),(342,1630365194897940554),(344,77682634580796102411763833),(349,138551150198964),(350,812156373513215163103913214006),(351,1135011022027194517),(353,6368941558291520307449680810426386),(360,2877975834164675854366),(361,628946082221575640529874427962),(369,139650796044470),(370,131957302050973),(383,572004986935435334),(389,1135035763991937145),(394,8781713157804248031390),(395,1053944579466698873),(398,986405429940093114),(404,1153060607526346933),(407,13624737991),(409,70125667494973017951903880),(414,6652907677583645515864133500911624),(416,1878047777616207908),(417,1612420623699198152),(418,14020088499305101877301),(424,986407079945781434),(426,12618473766404204675126),(428,41210956506994638346109098462085619833),(430,118761551470745),(435,12175256455500821782597),(441,1085480771773603998),(451,145690391314460),(452,520010614440729052037249127326997874802734),(454,1612336500253843497),(456,42540184515162581979670905412962877610),(457,15101288622),(467,71938096854073946102120617),(468,1459212463790161989),(473,117111478845593),(474,140754468823221),(476,1153060609002791125),(479,233653805088815),(481,11585118262331840045098),(484,117111478526105),(490,117111142981779),(500,2941010),(501,196819964010575),(515,14130768971994099277909),(518,594281948913591324390368411732),(528,1013428126947401881),(567,1711436583582261277),(568,14020507397294648033377),(587,139653010899158),(589,945894393560710356611623010332),(595,9187446923243293974664),(597,15200531495736849113113),(606,13624737989),(639,195720250826797),(640,7707630123940640769769795096002590),(641,3416427),(645,1711436585461309485),(652,139104127639708),(655,139104396091548),(656,138554573168874),(657,981901272838471763),(668,1720444884227678255),(672,3449141),(678,132507192090782),(680,9445881516148173267102),(685,579423646053695622638165819479),(701,9445818463007429755055),(707,3539026),(712,544983389372489784),(714,8265096218101628436561),(732,139650191056955),(737,572017629976780841),(753,1148546562538381466),(758,213859441066002),(759,8121057348),(760,216058464321554),(761,2804125800877313556508),(762,218257487577106),(763,222655534088210),(764,220457182003228),(765,117111143178397),(766,4612194985665668808784),(767,24093122670),(768,3481897),(769,187475121897532),(770,819742003801809045),(771,3383378),(773,196819963682851),(774,213310356422684),(775,69826371051605),(776,217708402933788),(777,1950081730946039843),(778,222656205258780),(779,3473490),(780,213860246470686),(781,11437373172956055117849),(782,217708537167902),(783,3448914),(784,1139543212782231733),(785,4685954926615290355753),(786,3121234),(788,3186967),(789,153387106943006),(790,23576045938027306682605586),(791,563000536459599925),(792,3514649),(793,1153058408301404313),(794,155585995964444),(795,27203266064684668397215762),(797,1711436585461620821),(798,4612122918174146912309),(799,4612122917624391098421),(800,3506258),(801,3514711),(802,103366643761311),(803,3350821),(806,188022327386179),(807,195721459277860),(808,8523849841),(809,3186987),(810,3219755),(814,3210048751039504760857),(816,3416373),(817,70125667467947571359850649),(818,382846104058011673),(820,3547445),(821,1148557009912471767),(823,3449143),(826,391859900986622007),(827,1531274456545533971),(828,3383611),(829,3416379),(830,4612172441275964235802),(831,8892389109847899226268),(832,1540278906819895327),(834,1711436585126076507),(836,3383643),(838,3252549),(840,27985420365),(841,193529079627808),(842,15497012487297430003756),(843,7139717699650942758082637268877337),(844,3481929),(845,3187019),(846,3219787),(849,208915598319661),(852,9445872513348911407290),(853,3449173),(854,486439342995816521),(855,26297272851906477079044121),(856,139104396058812),(857,188572754477088),(859,3449175),(861,3514715),(862,1080962877890748475),(863,3416411),(864,3416146),(866,3219821),(867,208915598368813),(868,37480242601799905119141916),(869,1058466322244468931),(873,3514721),(874,13020618914),(876,66527701671977),(877,3449189),(878,3136315827835799674905),(879,74961665921339462379929781),(881,13245325257006467784777),(883,25636626545),(884,25703596102),(885,1616823056242884630),(886,3383659),(887,128656686538949),(888,1589431),(889,3187055),(890,8670956121723435049160),(891,1616854396015837264),(894,3481969),(895,188022595969097),(896,3210048754887996923929),(897,11363757331797856657449),(898,76171182144862936817508547),(899,125731495293176623191605273),(900,126043725959745584501284905),(901,1711436584051974189),(902,4612172440176251281428),(905,563016481458847800),(906,4612194957624632320041),(910,8781708644858772160675),(911,1053965465691218016),(913,1544796801105363017),(914,11585118260682169860122),(918,1715922041670615114),(919,1724990265297322091),(920,195721459228740),(925,15705137349),(940,6862999535719977680954),(949,117111478722713),(965,68726657941564),(981,114856586777384762794147946),(984,14352138889383889002526),(985,226511610380409),(1006,7748821409414953153042148835680284),(1010,1085497268340482223),(1023,14698496159),(1038,118761551274137),(1040,112161730027669),(1041,959377234703327385),(1042,972895730301067417),(1043,1071986469458452675),(1044,8120844344),(1045,68726657818669),(1046,114856217815451453128179771),(1047,215509513912350),(1048,1144031967324389459),(1049,2877989343313283760146),(1050,76775645036644307956203646),(1051,27716862022),(1052,185272944148510),(1053,2941049),(1054,2809977),(1055,3383607),(1057,3136257270044453732370),(1058,2804202360970796040210),(1059,33551639489387188598398999),(1061,196820165550118),(1062,216059135492124),(1063,2878034374362090684444),(1064,1071985916615409820),(1065,1139541013624758459),(1066,27808651550417786673471513),(1067,7859218306689590853778),(1068,17114554542),(1069,1396149973103861801),(1070,11437373172956122243097),(1071,3481957),(1072,140754468872379),(1073,3481959),(1074,2941239),(1075,3210084785883971903511),(1077,9298167936027800084552),(1078,140201558532283),(1079,140754468577483),(1080,130306826412186),(1081,98964435607611),(1082,1630371791967707210),(1083,1630365194897940522),(1084,1153058409979224233),(1085,1148554809278136473),(1086,195718774595620),(1087,3383655),(1088,1153058409979584713),(1089,1121528813937500376),(1090,544968544019193876),(1091,968391031363518614),(1092,8523726930),(1093,7859159740101682217107),(1094,8120729636),(1095,66527835914278),(1096,8892393622247377756318),(1097,196819963994185),(1098,1711436584387829820),(1099,3088753),(1100,3383679),(1101,25703686200),(1102,37783101309035419548426281),(1103,1121523865061073065),(1104,3416405),(1105,1153060609002545301),(1106,76169189234391357053116441),(1107,1769967986112372780),(1108,3514709),(1109,1932090974889607188),(1110,1148550412171329694),(1111,1067476271016558792),(1112,15385021453371966038069),(1113,7382646822),(1114,1153058408234655928),(1115,1121523864994226360),(1116,3416445),(1117,3121529),(1118,563016480049299512),(1119,118761551667395),(1120,2531410),(1121,17181941821),(1122,1121515067961417897),(1123,3449209),(1124,118761551667401),(1125,1153058409979510985),(1126,3416421),(1127,69827109437496),(1128,7748752016769568865132611423666200),(1129,1153058408301519029),(1130,131949919150136),(1131,1585335794821455904),(1132,13577366650333239713865),(1133,572019281593335881),(1134,196821105123366),(1135,196821105123398),(1136,1711436584387567645),(1137,1144037463138140328),(1138,25636626511),(1139,972895730435399830),(1140,909835989534654610),(1141,1585329197751541792),(1142,11585118262331840045082),(1143,1080956277935153192),(1144,196819964059721),(1145,60480387858500),(1146,3383639),(1147,572004986935386174),(1148,2924855),(1150,9445854494000049094809),(1151,1153058408301502617),(1153,210015244214327),(1154,8523817022),(1155,3407993),(1156,3121273),(1157,1135039061855035478),(1158,118211795673241),(1159,100066162573463),(1160,68727060791364),(1161,563009333223923785),(1162,4685981949314378358857),(1163,208915598762076),(1164,188022327492681),(1165,195720318197833),(1166,12544200348022960726041),(1167,1135039061720817748),(1169,1067457028019355804),(1170,4169459615997507592265),(1171,12617964804669790674969),(1172,195720653922372),(1173,139104932995308),(1174,208915598762044),(1175,126034464712434765168812076),(1177,196817279442985),(1178,572019282465710153),(1179,14295400517),(1180,139104060276917),(1181,139104396083425),(1182,195720318132297),(1183,69826169462825),(1184,13577312604388260913200),(1185,13577312605488510935113),(1186,1603343596932210761),(1187,15704498285),(1188,210015244656747),(1189,196821105074246),(1190,7248429092),(1191,486435494503718932),(1192,140204713058540),(1193,66526292647992),(1194,8121057316),(1196,1531274456680013844),(1197,1148554810352271576),(1198,3210116307782828728345),(1199,24026931399),(1200,1585329197751697481),(1201,1531274456680013892),(1202,1387212592837468196),(1203,116556621946973),(1204,1153058408234410137),(1205,1540278906819895321),(1207,1697919189308506192),(1208,50583374045257),(1209,47834259185689),(1210,2809938),(1211,196819963797539),(1212,65289927183393321821347976),(1213,3449191),(1214,14316384837781590286364),(1215,3137847),(1216,39549320100205198233345256197312585897),(1217,60478642905129),(1218,196819963797545),(1219,11363577186163292930073),(1220,23892697156),(1221,28186763374),(1223,1153058408234393753),(1224,195720317935657),(1225,2924626),(1226,968391031162069145),(1227,1896115502842314774),(1228,196820165550150),(1229,911196413097301902847384584298),(1230,69826572542020),(1231,563003285909766176),(1232,8523817073),(1233,563016481123303480),(1234,9372026983113165594826),(1235,1711436584052023349),(1236,188026622500934),(1237,195721459277892),(1238,1603400228895096940),(1239,114856808354489731648561244),(1240,571989592027619350),(1241,16107167865),(1242,12986944727638283100185),(1243,2877899259225504448536),(1244,60478978670662),(1245,508965587604095049),(1246,554662427010529426012456075414),(1247,139104395993276),(1248,572019280922165321),(1249,1603343596931948585),(1250,69826572566598),(1251,69826572238910),(1253,8121073734),(1254,12544200348022356746265),(1255,1603350194404630601),(1256,1603350194001715241),(1257,633901773859764862371132776600),(1258,230905831235613),(1259,23019380846),(1260,4612194975768520573001),(1261,5050896939075388783014477957374101),(1262,5839142982),(1263,112712626946228),(1264,1139543212782231701),(1265,1153058407294771353),(1266,486421748863377449),(1267,15101255854),(1268,107214867447988),(1269,140202162634926),(1270,210015244181535),(1271,136903627808916),(1272,1153058409979502793),(1273,1148531167496429726),(1274,851282596235452572),(1275,66526292549654),(1276,1531274456948449353),(1277,1531333830643507285),(1278,17114521774),(1279,77380661380308926557708457),(1280,1153061708514156719),(1281,1720475121737383995),(1282,7969898772228406386757),(1283,15704399981),(1285,972895730502492310),(1286,27717001323),(1287,1612350796186968137),(1288,102265051635858),(1289,1387190602873372725),(1290,69290755809845188005318813134113800245),(1291,188022595969094),(1292,11363613216609780801565),(1293,11363757330148387692569),(1294,1396176911138742319),(1295,1630365194763722826),(1296,1711436584051974173),(1297,1711436584387518493),(1298,15385147538217070002205),(1299,132507057873052),(1300,8006846305224648720539),(1301,195721459048525),(1302,210018935758907),(1303,100064081469499),(1304,210019204644991),(1305,14362927298),(1306,13893140675),(1307,129206509322402),(1308,1085498367852232860),(1309,1540278906014588953),(1310,2793554),(1311,1044953874698936456),(1312,9408902456310104449197),(1313,98967321780281),(1314,188022595969046),(1315,231454580334665),(1316,3137618),(1317,136343267483689),(1318,14497259589),(1319,991314),(1320,17181941869),(1321,1711436585058967637),(1323,12765583798204147130397),(1324,2804103275731411501080),(1325,1396146674501804054),(1326,69824491774007),(1327,986399381149384853),(1328,1153058407294886041),(1329,25390246315180194898550802),(1330,139646097408056),(1331,27505866598602031528951835),(1332,1153058408301519001),(1333,1153058408100192409),(1334,1765480878152605755),(1335,1153058408301518872),(1336,12544222867120810532893),(1337,38386272807148185243189276),(1338,16107167855),(1339,8523702354),(1340,11437553315291949621270),(1341,222854595620511116751668420626),(1342,1724912745901908009),(1343,7248429124),(1344,12544222869319833788441),(1345,25637552255),(1346,195728707903685),(1348,27506124907062259125338139),(1349,1080987064395079776),(1350,131405465313438),(1351,1585335794821341257),(1352,1585320401255899209),(1353,2877989335616702365714),(1354,27985141827),(1355,15385557452095024963620),(1356,218259165700130),(1357,15385557452095024963625),(1358,27918327915),(1359,1153058409375523029),(1360,210015244214303),(1361,206720266993785),(1362,140754468872427),(1363,1585320400853246025),(1364,15385737618070352338980),(1365,1657386792662081613),(1366,213860716535842),(1367,28253577301),(1368,117111613096084),(1369,14698602670),(1370,28253544533),(1371,6198790603742216781847),(1372,188022327517206),(1373,195719311499332),(1374,16980475965),(1375,1153058408234410008),(1376,11274723365),(1377,131957099847791),(1378,9445746394416664510616),(1379,208915598680141),(1380,216059739791394),(1381,71032472549158379721228440),(1382,139103993036956),(1384,508965587268313129),(1385,4169459615997507575881),(1386,195727567003756),(1387,117111142981787),(1388,1585320401322893343),(1389,1585329197751541789),(1390,115457101588490671811182620),(1391,4464621033075992297528),(1392,98966449619093),(1395,2547794),(1396,28253716548),(1397,128106796474565),(1398,9445818456959042003104),(1399,120410080764061),(1400,9187546020030839234732),(1401,140754468511931),(1402,9445872513348911407301),(1403,139101912670389),(1404,195720317935661),(1405,123709488275604),(1406,14698537114),(1407,3394592769463074332697),(1408,102762089260012943863881765),(1409,1121515067961442473),(1410,1139543212849717450),(1411,4169401060405587648585),(1412,1153058408234295449),(1413,16107167869),(1414,66526561099832),(1415,1711436583582212125),(1416,508965587268329513),(1417,1711436585125765173),(1418,68727597662268),(1419,5839142985),(1420,27985109077),(1421,75264524651094624347521176),(1422,1144045709810909342),(1423,1071985917487964335),(1424,13577312605487772540976),(1425,1711436583985127484),(1426,1540278907021221913),(1428,188022327517257),(1430,12544348973408069525572),(1431,213307940339721),(1432,195717969240100),(1433,197370860888126),(1434,231453036814358),(1435,1387139475112747028),(1436,487343506080382692734945417187550313021458),(1437,140204713017569),(1438,851282594758877330),(1440,130305551278274),(1441,851279295821291666),(1442,1585329197751640141),(1443,544997684500004920),(1444,136903627808964),(1445,13020651682),(1446,1589435),(1447,1153058409375260841),(1448,1153058409979240617),(1449,1482806),(1450,534854781291855223646099546248),(1451,69825095983166),(1452,2924887),(1453,563009333559468105),(1454,594281949282526205864425005108),(1455,120410080764051),(1456,60478978695241),(1457,614085967338297851005363200147),(1459,11363757331797856657428),(1460,195721459228708),(1461,140204712927420),(1462,66528037658660),(1463,3984879570974465761305),(1464,927842139895029918),(1465,837759151493054619),(1466,1747458785142210588),(1467,69826572173350),(1468,878300893853974677),(1469,27985281092),(1471,12081004709),(1472,195720317820963),(1473,563012082338537545),(1474,1540278906618568729),(1476,139104060137653),(1477,4612194975768654815305),(1478,11363577188362450542617),(1479,4612172439626495467540),(1480,1080995317913600191),(1481,1153061708111470767),(1482,62129588289606),(1483,208923316428892),(1484,837768498012176421),(1485,72542412185420669982818357),(1486,68726725247058),(1487,563009333223940181),(1488,563012082338553941),(1489,1080987070234263677),(1490,486439343130058825),(1491,495455338477723716),(1492,495455338477822025),(1493,1540278906215915545),(1494,1148516866730909748),(1495,1080962875139268660),(1496,75263602169766953224446100),(1499,1013427027838517396),(1500,1121528813467656393),(1501,563008783468109897),(1502,140202431070382),(1503,103915929772194),(1504,1603450795893104685),(1505,986400481130938523),(1506,117111478493331),(1507,139104395993275),(1508,140204713058491),(1510,139101912670395),(1511,16913399935),(1512,13577871053491706536009),(1513,140754468872373),(1514,1148554810352115913),(1515,100065759666233),(1516,1121513418693992617),(1518,5839167561),(1519,72846488553457668425375913),(1520,123709353566356),(1521,1878069771338784859),(1522,9408668240539762811033),(1523,7010591510958125162646),(1524,77076953956169401547169942),(1525,1148531167496429742),(1526,1751936542487912466),(1527,1148557009375183023),(1528,9445881514499979534494),(1529,140204713058485),(1530,118211795656857),(1531,7969822190145161461781),(1532,12544767872495180750916),(1533,7859195747451714076725),(1534,128657558904986),(1535,9445746394416463519904),(1536,1765453939111059511),(1538,123153691680853),(1539,1711491017931202668),(1540,9298212923640260730916),(1542,932350138709885086),(1543,1135039063197163588),(1544,123709353795737),(1546,1080973869248602183),(1547,76776087785534670000160892),(1548,76169042061304768508756026),(1550,195728774242372),(1551,13135135721761327259716),(1554,963886880972759098),(1555,1080981572541087827),(1556,108207494895616090706944052),(1560,11073953860),(1561,210022828949631),(1562,1080963974650896438),(1563,76775644991592916371964029),(1564,76776087826070365852598456),(1565,13020602514),(1566,1589429),(1567,206720401080441),(1568,206724830511256),(1569,138554573144173),(1570,623994323983048643079346258044),(1572,1711499815500619836),(1574,136351657132089),(1575,108208159095515028542521468),(1576,1612350796186705961),(1577,68727597785156),(1578,120410080821435),(1580,959373385405841557),(1583,563009331613098037),(1585,102266662002749),(1586,108207716346624665693093940),(1587,13020602530),(1588,1711470125062791260),(1589,1062978718233223341),(1591,71938096822548198619160739),(1592,1585377027581288540),(1593,208922913775708),(1594,15704514681),(1595,207274855186524),(1596,1148554810351902895),(1598,25637503103),(1599,27717877887),(1600,25301958783),(1601,128651384266808),(1605,120410080755861),(1606,8634062633576015896762),(1608,1071986469458272429),(1609,7822239212209657339963),(1610,8518921547862667570683904331669522),(1611,12618707971184597631058),(1612,8781713157803442806930),(1614,959373384130732181),(1615,972894630520987810),(1616,13020446869),(1617,71939794188731302441877650),(1618,25637666926),(1619,7859231816388424515733),(1621,114856808138313647308800092),(1622,1148549312391266462),(1623,129758144315567),(1625,1693489811548438649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64c1ff835f1915 0x31cc18b876b150a 0x233445c85030da6 0x1a42ae87110e32) (w 0x64e2c58359066a 0x1f121acc3dd0be1 0xb742e641938326 0x64c18543d78aa6)) (q (w 0x64e001847b00d2 0x10f63ed88f10f91 0x1e9c3d18c251231 0x1dec55388b08883) (w 0x1b4c38887db0fda 0x1eda239c58b0e32 0x23343ba84ff125e 0x133e3da858b0e22))) (q (q (w 0x13464a886210d61 0x65402380e30c6d 0xa5c13d827d0d82 0x145e160867b0b6a) (w 0x1de423a84ff0165 0x12d448d80db0716 0x27dc28b84f50a3e 0x23342d1847302de)) (q (w 0x162c38788f50e22 0x11ce1e886068167 0x133a23ac7c90f96 0x23d422084750166) (w 0x13442e6858b0e1e 0x123c248817d115a 0x23d403484450916 0x64c1dc858b0e1e)))) (q (q (q (w 0x1d82059c0030562 0x1eda12cc7db04b2 0x1dd4521825912a6 0x132c24583b909a2) (w 0xc15881930166 0x1f12059c00308f6 0x31dc2c64193922e 0x1c4445c819284b3)) (q (w 0x14fc0a181968327 0x2da41c582a509be 0x1cc449684fb10ea 0x22e446687c509fe) (w 0x16340c987110a06 0x1c243b641938eea 0x245c0cbc7f50f3a 0x218c3888a431172))) (q (q (w 0x2a8c387883f0e2e 0x13141ee8c948563 0xc8c351816f1232 0x200c3e887990fde) (w 0x22e446388110f02 0x23d438b88630e22 0x260401c44418e1e 0x11d626a892d052e)) (q (w 0x2f0a267c8330989 0xd7c1ce845508ea 0x22e402482750326 0x11043e28c4d0e22) (w 0x1a3411741938432 0x307c50a86110ef6 0x24b44668b69037e 0x24b41c580ef1172))))) (q (q (q (q (w 0x65c45c88cd183e 0x8643df82b11486 0x23d40c983350996 0x1c5c3878863107e) (w 0x11141f1858b0e22 0x15dc2ec80b300d2 0x17442b885790ade 0x17242458491091e)) (q (w 0x1764034830b0006 0x2cc10980030ba2 0x2cc456806e80d3 0xc0348491091e) (w 0x1be16b855080d3 0x1f0a059c5530b99 0xb645f7406980d2 0x65e60488168327))) (q (q (w 0x219a117cc270d81 0x1562158c327064a 0x2aea16bc0350066 0x28a41fb430b8716) (w 0x6860d0800c873b 0x16da220c0351819 0x14ac3f8447585ca 0x1d02268c7f1055a)) (q (w 0x13563db8775130e 0x2e7a28bcc270c0d 0xfa4499455188ce 0x15c607686c88ab3) (w 0xfc22b9c8750f7d 0x324c3d243f18ae2 0x15de00480988ae3 0x258a2bcc305183d)))) (q (q (q (w 0x5e21f8c8a107e2 0x5e600882c704a2 0x213a2c0c2fb1691 0xf442ac43218642) (w 0x1fb43ef87970646 0x10e447f45598eca 0x16d621c8a688b5b 0x1cc13684330215)) (q (w 0x1f0432887c68217 0x18de1828a7e8c43 0xfc2341c43511a5 0x2e9c37285090a0e) (w 0xfc61e8830511e2 0xfda343c06d0019 0x14ac40946a18856 0x1241fb46a59586))) (q (q (w 0x1f12364c5210d63 0x14c440f47098c42 0x1f5c3fa83f1102e 0x2e943e94731902e) (w 0x1c5239fc7f10fc6 0x26443ad47158496 0x1e9619187b48f33 0x1ddc63286e30f01)) (q (w 0x2f4a371c7830efe 0x28bc2e1481f8bb6 0x1f1c3c6875b14ea 0x1a0e2ee86828b87) (w 0x70409781fd0c3d 0x1b6c182887d096a 0x1e3c1588ab8825f 0x1304261812f0f96)))))) (q (q (q (q (q (w 0x1cd435b897b087a 0x1e8a097c5311406 0x14c409787a7126a 0x4be0b582250f8e) (w 0x1d4a158ca3d07d9 0x1e243ec876f0cca 0x1e8e568875a887b 0x1f3a3d3c3050561)) (q (w 0x188c3cb45598ab2 0x202c3bf87651006 0xf443dc46238fbe 0x1ed44e687408ecb) (w 0x21060dc84b68f2f 0x167a424cb690f7d 0x21a6213884f84de 0x21d63da8bbb0f7d))) (q (q (w 0x1b4c39a88e10fb9 0x19b4339866f1172 0x1e343ad815b0476 0x202a339ca2f08ce) (w 0x1cd23eec8091516 0x9343a048b1956a 0x23fe48f87e891f7 0x1682480c26f0b35)) (q (w 0x248621c891f84de 0x1c82497c43b1761 0x1f1c2338c6918fe 0x265c39349318f7a) (w 0x1eda49ac7a102fe 0x13dc56949319262 0x254e213859e92a3 0x1ed24abc8b10f71)))) (q (q (q (w 0x258e3de87bf12a2 0x2b0c4b6c7c10f6e 0x261e21189818f8e 0x1ee2117c22f0e65) (w 0x2c943c6460f8c1e 0x1cd435b898d8e82 0x1edc3dc85311406 0x1b6c010887c932f)) (q (w 0x14242df87350e66 0x862988ad30a0e 0x130a4e4c62518d1 0x14fe29f89cd82c2) (w 0x130a501c533105d 0x18ba0aec53502ba 0x5742f6462f88ce 0x2826426860d105e))) (q (q (w 0x31321b3c38106cd 0x74c5784a15844a 0x295664683f69453 0x274a17fc32705fd) (w 0x10ec4ed49d38856 0x29a62ef8bd293b7 0x31aa352c55d0d49 0x17744e94a878a36)) (q (w 0x14062a1850093a7 0x22222a1c50915f1 0x11a41f748898a62 0xf2c331406180c2) (w 0xc944ee4663886e 0x18bc3de4a8b87b6 0x18be3d087b70eca 0x2a9e263843b12b5))))) (q (q (q (q (w 0x24062ed84c91201 0xb7455dc9730f19 0xe43a083d117de 0x124424787c50f72) (w 0xf4458b87b4959f 0x2a9c3dc87b715c7 0x2b3e31787b7159e 0x2d443e389571461)) (q (w 0x8943e281ff0bb6 0x255e3db862f159e 0x29464668a510969 0x2d3a4abc9570f41) (w 0x10fc2ce4acf899a 0x2572572c265159e 0x1e8c3df48c39186 0x230c3c68ae51726))) (q (q (w 0xf443a087c10072 0x1edc3e287b90b9e 0x18bc248848f12ae 0x1e3e0b9878e95cb) (w 0xc145948a510d69 0x157c2614a518fa6 0x1804431899102ea 0x8ec3368671119a)) (q (w 0x1efc2ab85cd0582 0x1e8c124814902b6 0x278c2ce878d0eb6 0x5cc3da843b14c2) (w 0x1f0401c85cf07a2 0x25423d1c7c50f7a 0x1e8c3dc49518a56 0x18bc247849115ca)))) (q (q (q (w 0x183a317c9570f6e 0x183e3e387c10a62 0x7123d1ca491505 0x28fc24f8115021e) (w 0x71621d8019099a 0x255c3db862f0c1d 0x2ce2ea80b28c1f 0x18be2c188af0af9)) (q (w 0x178426383cb0af5 0x1e8c28288188af7 0xe427a87b50af6 0x190c3908b2902fe) (w 0x8943e286410c0e 0x15ee3db87b907a2 0xc8c60a88890fb1 0x15ea3d1c3d113ba))) (q (q (w 0x183c23d847908fa 0x222621a8aec8af7 0x1edc4448ae30f71 0x16bc0e982b901ee) (w 0x22262ee85b3044a 0x16e415585310b89 0x1e644978acf0f8e 0x181c36086d70e66)) (q (w 0x17743db84f50eca 0xaac3d187b88557 0x3dc07c88890f6e 0x74c14b82250572) (w 0x15ec2ee85af0b66 0x3de3d0860f08f6 0x1f0a155c4c9123d 0x98c5f3457b81ee))))))) (q (q (q (q (q (q (w 0x1e1c23389c88c1f 0x1ee23b2c77f175a 0x53c3d1c727156a 0x30142d2414f8f8a) (w 0x19d43ce47a38f46 0x15f427a87a30fea 0x173416082e103da 0x166c124814f0a96)) (q (w 0x1f2a0a7c5d5098e 0xe4427a8b5b0aa2 0x173417081ed03e6 0x156423388750a96) (w 0x53e2ea814f0f8a 0xe41c8c2dd0165 0x123c3b28879029e 0x1dd20a7c5d50922))) (q (q (w 0x28b20a7c14f103e 0x15461e887c71492 0x53c3ba82110f72 0x15665d187c4829f) (w 0x1dd233ac9750811 0x53c2ac47658422 0x2ae4433884a8ab3 0x2a2c19386b50dca)) (q (w 0x1e3c3e88b950d82 0x13341e88a5102e6 0x1efa0b9c26b0b36 0x1d6c3c6878f9622) (w 0x1dd41da81730f82 0x13342cd417387a2 0x156c3e787a384d6 0x20141da871f07e2)))) (q (q (q (w 0x168c22281730efe 0x15642e787650f72 0x8bc5414173829e 0x265c3e3422f9032) (w 0x1dd4117812f038a 0x15ec3db814f02e6 0x53c0b985c2825f 0x4be097857b0f6e)) (q (w 0x53e3ad8c510f19 0x4ba0b9ca830f8d 0x1f0c3d0857b0eca 0x61c0f58168825f) (w 0x8442a841c58316 0x1dd43dc87b708f6 0x30d43ce41eb8f42 0xfc663c8858845f))) (q (q (w 0x167a2a8c589025e 0xe222acc43b098e 0x181c16686d10dae 0x25c41e882ff0c3e) (w 0x16f40f382d10b82 0x119c17f84070b82 0x2cd4368438987a2 0x101c2e08ad90212)) (q (w 0x9d43de84670712 0x1edc2ae8589025e 0x1f143dc85510f8e 0x15462ed88608713) (w 0xe262c4812f0712 0x13ca2adc7c51746 0x69c051857b86ea 0x133442745c38aae))))) (q (q (q (q (w 0x170a3bfc43b0e3f 0x230c3a045c38442 0x173c56789e30f1a 0x1efc2958ba90f6a) (w 0x8640a7484f8f82 0x1d6c4e186d710fe 0x1ee43e087bf109e 0x52c27a83890f6e)) (q (w 0x162409785cf0b5e 0x283a2adc7750ab6 0x1bde29583bd0dee 0x219c427c2190f19) (w 0x1adc4bd8ab911ba 0xc9c2c4812f1316 0x29d41e889b9064a 0x1f043db855b0f8e))) (q (q (w 0x21621c4c7b90712 0x1bdc3da455b8b86 0x21d61ba89a490cf 0xe22438c8710a4d) (w 0xe262c4812f0426 0x5ca2c4c5cf0769 0x169439088899132 0x84c09748c388ce)) (q (w 0x24be29587be923f 0x21e24abc14f0f7d 0x28f448e49758baa 0x97c57785189317) (w 0x87c110800d06ea 0x52e0a585ae932f 0x230a4d2c9970f89 0x168c3ee887509ea)))) (q (q (q (w 0x166243ac9a5169a 0x269621188c3899a 0x1efa43ac8750f6d 0x204a49fc75b127e) (w 0x202c40c87d912a2 0x2b0c4b187c092a3 0x9bc4a984cd12a2 0x1e324a8c8750712)) (q (w 0x1f1c10c893f927e 0x25463db887512a2 0x1f024a5cb331295 0x31f439a897b11be) (w 0x26420a831b0f8e 0xe244a88219091a 0xe24110898710ea 0x1b2c378487590ea))) (q (q (w 0x25ec54284c10636 0x14c42de87350db6 0x9942cf87c70f82 0x7e42bd800c92a3) (w 0x86c10e82e703e6 0xb9e2098b71048e 0x1234244826512a2 0x1fa2209c38910ea)) (q (w 0x844471443d887a 0x104e43a84130af7 0x26024a8c2651605 0x108c4a844138826) (w 0x21d42bd83890826 0x1dd451780208827 0x1e843db87c10f6a 0x3454286ca8043)))))) (q (q (q (q (q (w 0x15ee18d8415011a 0x21f2010c0210f8d 0x142436d815f03fa 0x2974569873516ee) (w 0x1e343da8a2d145e 0x1f0411285310f42 0x104c01087c70f6e 0x863de887502d6)) (q (w 0x1ec3c68a790f41 0x7f646f831b082a 0x25ec0fe82490b3d 0x1f1c51887350cde) (w 0x8421184cd0f82 0x8620988750712 0x237a0fec26d12a5 0xa245bb457b8af6))) (q (q (w 0x8542bd42898ae2 0x1cd44bd86db12ae 0x9b42cf87c11462 0x84209887511c6) (w 0x15c63e38389084e 0x76c234816d0be5 0x2c844b0887d037a 0x10520b6caab077a)) (q (w 0x5b43da8423121e 0x28bc5bb89c70636 0x1f0429882890f42 0x1ce436d86fd0da6) (w 0x123451887350e6e 0x1ef42b8838910ea 0x863e380210826 0x7120b6c5db16a1)))) (q (q (q (w 0x1ec434a441382a6 0x143c35585c111ca 0x1dd44f689130f2e 0x1dd2234c78d0f6a) (w 0x11a439a86ab0f2e 0x15443de87c508ce 0x1edc1c484c910d2 0x1f1c10982190042)) (q (w 0x3404c8a0a88d3 0x87c24682210133 0x11a421188690432 0x11a61c480210992) (w 0x1edc23380d50f7d 0x1f5c1828c1881ab 0x19943ba45718fce 0x1edc3da87410eb6))) (q (q (w 0x2acc2a78b1e8af7 0x199610f8b4b06ea 0x1f1a34ac3890042 0x1a543e2862301aa) (w 0x864010855108d2 0x24c43e240d58426 0x994173859e88d3 0x238c24684890992)) (q (w 0xb9e1c480d50042 0x354010816d11c5 0x5b606a82e708d2 0xb9e01085db1549) (w 0x1ccc45c896718d1 0x1f1c3e287bd1462 0x188e264886888d3 0x3cc22a89e906f1))))) (q (q (q (q (w 0x16cc2d789df0a3e 0x5b423485db05ce 0xe2406a84890042 0x21f2173c21102db) (w 0x1b6c10a81c5027a 0x7451887b50e6a 0x9ac21187c70f6e 0x354264889f0c46)) (q (w 0xb9c010816d0712 0x1d6c128867288d3 0x1e843de878d0e82 0x1f1c339c7b70f8a) (w 0x2fdc1f9469583fa 0x119c34983050232 0x1aac3e287bd0f6e 0x28c439c86d30e6a))) (q (q (w 0x1ed4339842704da 0x1a54263801f0f8e 0x19ce4bf8a3087e7 0x207c173846907e5) (w 0x354010838902da 0x8240b381888043 0x5b62118b0281ab 0xb9e3c48baf0f0d)) (q (w 0xe261c4848b0041 0xd0a117c22f0f3d 0x1d3a1f9c73512f6 0xfcc61944698ca2) (w 0x1a4e2ee814a87e7 0x242a1f9c3f31069 0x1a5647f8a831162 0x206448c8b59139d)))) (q (q (q (w 0x1a543fb88310fb2 0x111425088ff0e62 0x166234ac3890d26 0x1d3e319873189a6) (w 0x1a541f947978872 0x3de07b81ea87e7 0x220a0f5c38907e6 0x197c26a43f38992)) (q (w 0x54a26ac3d10c0e 0x61410f869583a2 0x12b42c18585151a 0x11e426485e10b32) (w 0xe400e820908fa 0x1324490847908fa 0x16160f583890bc2 0x62425681f70b05))) (q (q (w 0x8242c2826b0b42 0x7423c847d0072 0xe242f084c91242 0x2ea43da41f783d6) (w 0xe2223cc7b70f72 0x1b2c00643938726 0x1b6c2bc44ad843e 0xc6411084ac8af3)) (q (w 0x87c47443198a2a 0xc6427644ad8442 0x15e439a4319834e 0x1f1c3da87b718fa) (w 0x9d418c82190ae2 0x7dc0f58389178e 0xc661c980370662 0x1edc3dc89471751)))))))) (q (q (q (q (q (q (q (w 0x153c10c85710f6a 0x2f1c13a83190a52 0xe4c0fb81eb0712 0x7ae1c480f70426) (w 0x2b120fbc98d0f71 0x16cc1598bcd078e 0xb4a18cc4350bba 0x1f1a169c7c51616)) (q (w 0x17740a589e3127e 0xf1e10c838903d6 0x9bc19984b116a9 0x10d426680191242) (w 0x7ac1c483c705a6 0xcc01b821904ea 0xc6438442d38726 0xb4e169838903d6))) (q (q (w 0x1c242ee82af0b65 0x232a169c38905a6 0x7ac21a82d30bc2 0x11a43a841eb8712) (w 0xe240f580f685a7 0x248207bc38908ee 0x21ea0f5c5e10992 0x11ec1c4431984da)) (q (w 0x25743a040f781ee 0x1edc3dc87750f1a 0x1dbc36e87528713 0xe4e3f487d90f12) (w 0x1efc1e3c4f70f81 0x12c65c587b488d3 0x1e243cf861b0ea5 0xdd43ff45158fee)))) (q (q (q (w 0x15e64378b5e8ae3 0x16620fbc1f70f6d 0x1bac49945858bba 0xc8c0ad82510106) (w 0x1b4428586968dd7 0x14cc35a86b71172 0xc8c4928a3b0a6a 0x1ef443387b88edf)) (q (w 0x1e263e087bf09f2 0x178c1ff479f988a 0x1ec621788c28bc7 0x178e02680510bc5) (w 0x16cc57a8b4307fd 0x2d0c14a47e98652 0x1fa4245879e906b 0x14c49b8c1e90cf))) (q (q (w 0x1b8c3938b8f0db6 0x1e8462187c502fe 0x844123824904ca 0x122c04d88670432) (w 0x7e454685e30fd2 0x1b242cc46e38066 0x1fa4371842f0d93 0x10cc36446e38bc6)) (q (w 0x219e57a83f68d93 0x1b2637184330d92 0x1aa43cf842f14a9 0x2952371c2d905ba) (w 0xb64371879f8866 0x1b2636485cd0916 0x1ed43ad86eb0f19 0x1324371c7410f72))))) (q (q (q (q (w 0x122c05981ed0c5e 0x1b245ea83910aa6 0x1b24500879f08f6 0x124417040b388f6) (w 0x2cc5de46c98b9a 0x18ce21986328167 0x13ca059c48f0165 0x10cc371479f897a)) (q (w 0x1b240f9879f07ee 0x2f542a585cd0916 0x124424789f30166 0xfc4059854b0b9a) (w 0x13241b9862e87e3 0x152c248847b07e2 0xdce059848f17aa 0x1e7c1f8c6cb0d0d))) (q (q (w 0x12442e582e103e6 0x110419880b3042a 0xfec3828c5885c3 0xb8421785cb07ee) (w 0x2cc10a86a906e6 0x123c2488cac85c3 0x2cc17086878b9a 0x134c2cd42e18916)) (q (w 0x10cc39846c984e2 0x10cc13846c98d92 0xfc0828a7a8e63 0x19f45c7893501be) (w 0x924138809f0a0a 0x10bc2ce8b9b0f82 0xf8c22282c10d92 0xdcc35487750f8a)))) (q (q (q (w 0x156c059868705c2 0x2e4c42c40df8166 0x37e05980df020b 0x1ed43c685050edd) (w 0x1e843a087bd0f72 0x11ec24583730f82 0x1aa406f87b10f8a 0x2ca06fc0df0c66)) (q (w 0x41406f42e18ab6 0x2312059c0b305c2 0x14c4d640df885e 0x12f422a41058db6) (w 0x1adc3838a3a85c3 0x5021b9c7271172 0x2384336846b119a 0x9441b9823f0b4a))) (q (q (w 0xf74545808302b6 0x414393437392e6 0x1dd40bf88fb0e1a 0xdcc3ad80df10e6) (w 0x14143b787b5085e 0x1ef43dc87c50f1a 0x175c3e087a10e82 0x2cc24585d50b9e)) (q (w 0x67c10281fa820b 0xfdc25e835082ff 0x1c7c38a875a83f7 0x1e843c6877503f6) (w 0x10cc14587c50f82 0x2cc2ea85cf020a 0x3d607a8128820b 0x17542eb855b0f11)))))) (q (q (q (q (q (w 0x2b52094c1050166 0x1b6c32741fb919a 0x53c0fd86e4840b 0x7ee282842f01be) (w 0xc941ee812d1089 0x29fc00682a508d6 0xc343c5891111e6 0x1dd441583f705f6)) (q (w 0x1efc110852b03f6 0x1ee42ad8505085e 0x175c09487c10f7a 0x122c08280b30baa) (w 0x41605985cf0f8a 0x59c123821d0135 0x123c24885c90072 0x175c2ea87888137))) (q (q (w 0x1b2c36a41298166 0x4b438286d4825b 0x175424785c70662 0x41410d80b30b9e) (w 0x173c3e241298252 0x1b52059c1290166 0x86c21783f7061a 0x2ce24581050166)) (q (w 0x4163de89430f69 0x12ea094cbfd07ed 0x1b643ad412d9732 0xfda0fdc7c30eea) (w 0x25bc2c5437396c6 0x20b43d444bb89ee 0x1a1e2e883b88cfb 0x1b2640b82ad1021)))) (q (q (q (w 0x1db22b9c5030ae6 0x162a36ac7870db2 0x1bdc40a4235846a 0x1f543f9880f100e) (w 0x1b66407881509ee 0x1c1e38b88630685 0x122c23d86d90b16 0xb9449146d98166)) (q (w 0x1f441c687668e1b 0x13ec0fd438d8fde 0x87c20981fb871a 0x163c38b88630052) (w 0x7442bf438d849e 0x22b40fd820b0316 0x93c2c7871710c6 0xe34015838d079a))) (q (q (w 0x2bc3e282190f1a 0xfdc22180710162 0x1a1c248848f07fe 0x2cc36f86d900d2) (w 0x13120e8c47b0916 0x27dc478816f108e 0x1f5c408879d0646 0xc3c05141fb8fea)) (q (w 0x81c4c4857e8147 0x28c1e6802b10b2 0x163c38888cd115a 0x11ec248848f049e) (w 0xbec36c80b300d2 0x2d7c10980cf0432 0x1f0c0e8873b17fa 0xc5c3e240a38166))))) (q (q (q (q (w 0x7ea105c6df03a3 0x1c3c43188f50422 0x1efa0fdc58b0e2e 0xbec0e881fb18a6) (w 0x2cc245847b0416 0x1f0c05186d90d0e 0x93c12c40a38166 0x7ee05987c283a3)) (q (w 0x133a105c2bd0f35 0x20dc02280870742 0x27dc0b789190676 0x1c5c43186990646) (w 0x1162c5870f11ea 0x1c5c34c820b0f72 0xa0c09640878b16 0x13ac27984f5031a))) (q (q (w 0x91c31682630212 0xe84262815503ca 0xcec41b807b07ba 0x2f419189f71232) (w 0x322c1ff82fb08aa 0x1c4433d88cd013e 0x23d438b88630d32 0x1ee411b858b0e1e)) (q (w 0x322c1ff82fb010e 0x4b61a884430f6a 0x19c03885191945 0xdbc1ba84bd07fe) (w 0x17242e3855b025a 0x28c059848b08f6 0x5bc22186f482df 0x11ec24580b3025a)))) (q (q (q (w 0x28c2ad85c70b92 0x114108820a825b 0x1ee42c587170d32 0x4b436f82fb0f6a) (w 0x4b623d80b30916 0x3cc07c8ab108a9 0x4b42d785b30a32 0x170c01c412d8146)) (q (w 0xac27a8c9882df 0x1f1403380710522 0x162c19886cb07fe 0x156c18e836f195a) (w 0x122c2478491025a 0x110c1fb420b8146 0x2cc245847b0416 0x21c5c980388417))) (q (q (w 0x12442f587b505f6 0x122c23d80a3091e 0x82c043c0b3025a 0x4b404386de825b) (w 0x1f0c23d848b0166 0xdcc1ff40878166 0x82e0f4857e825b 0x13d4448812d0019)) (q (w 0xcc436587c50522 0x124436f816f0b16 0x21c05986870916 0x4b6051848f08f6) (w 0x97c12cc4f50bdd 0x11410e878c8507 0x13d4448800d0f72 0x1f143da858b0522))))))) (q (q (q (q (q (q (w 0x122c248855b0506 0xbec05180870d0e 0x5542624087825a 0x1ee40228b528147) (w 0x122c043812d05f6 0xe5c10540458f6a 0x21e25e831309de 0x11605980450f85)) (q (w 0xc82096c8f10fd9 0x223c55584c103b6 0x76e1de81bd1642 0x82e004830d10ad) (w 0xc441ca839d08a9 0xa0c1bc8c548507 0x82e24780450416 0x212c2b181b90299))) (q (q (w 0x191c3c687c10a56 0x12d44aa83090d1e 0x218c37e8711119a 0x5365eb85930e2e) (w 0x82e17282130415 0xacc188822110ad 0x1145c485b7179a 0xb6413f420b8416)) (q (w 0xfe2105c0b30416 0x14ac25d42b38862 0x82c01c42bd902e 0x215a105c491091e) (w 0x9fa18bc0270622 0x16dc005822305ba 0x322c07c82e506f2 0x82c05983ff10ae)))) (q (q (q (w 0x88e2478045062e 0x2cf417285b7181d 0x88c17d8bfd1422 0x16da111c20b0922) (w 0x2fb43c3427f93be 0xa8c3b94197832e 0x19f42368611053e 0x1a340cb89af1892)) (q (w 0x1b0417883090d16 0x162c60787111172 0x1341ff41979886 0xbc40288bfc85e3) (w 0xeec0cb42238446 0x20243fa82bd07ba 0x1c443608811102e 0xe1425141978b16))) (q (q (w 0x20140a682bd8716 0x233425a8a1f0c9a 0x1c3c47a87110a06 0x2f5c2c987190da6) (w 0xbc617b8a32829b 0x1efc26883c70299 0xf8c2c987110a06 0x2f5c1af8225066a)) (q (w 0xffc64582110ed6 0x114111820b0916 0x82e1868c3a829b 0x85c0228223029a) (w 0x124424780390446 0x22e42d28196829b 0x65e621858b0e22 0x16cc14181d30a49))))) (q (q (q (q (w 0x20d2111c3290b5e 0xfdc1ff843115c2 0x7d402285cb0507 0x1eac36441f5829a) (w 0x140c45c8c4309b6 0xc741d18366863b 0xbb4184868b0d36 0x1c5c1c588630982)) (q (w 0x65c2c58c0f0e22 0xf8c22281f5032f 0x88c294848b066a 0x7d60a680450b8e) (w 0xc34006821f032d 0xcd41f1844503ea 0x171c11185290916 0x65a0fac14d008a))) (q (q (w 0xf8c22281f50442 0x88c294848b066a 0x65e0a680450b8e 0x84c645835f0ae5) (w 0x162c388852907fe 0x1140a685c70446 0x14461d414d832e 0x534186873b08aa)) (q (w 0x123c01c8045032e 0xa0a028c1fb0922 0x9dc42e414d8442 0x14623d8050832f) (w 0x25ac19283591801 0x1d0451d83270c36 0x1dd459b878d0f72 0x1c44330824f0f42)))) (q (q (q (w 0x162c38788f5107e 0x88e10d8ca083eb 0x88c0fac1f50f85 0x146449c422380a6) (w 0xdd41b782230bf6 0xffc218855b1916 0x14402280b307ee 0x5bc02842238916)) (q (w 0xc52141c491091e 0xbb6006802510e2 0x1dd43d08b670f89 0x215a190c24f063b) (w 0x10c41ff8ae105da 0x1244247804d07ee 0x322c1ba80450446 0x1442ab828307fe))) (q (q (w 0xdd461d404d90b2 0x13403683ff1916 0x60a026c28300a2 0x96418a406d84e6) (w 0xc3417d87c3001a 0x134248848f195a 0x60e059804500a2 0x1e143d78c5f1035)) (q (w 0x198456082268447 0x88a12cc58b0e22 0x88e40a881b0a0a 0x2efc0e282590ee9) (w 0x17bc27a85b7052e 0x71613987c3049e 0xfea12cc21d0305 0xbb6114828380a6)))))) (q (q (q (q (q (w 0xa5c0e2877506a6 0x13d433085b70092 0x93c61f85ef0e22 0x2f1412c87c305f6) (w 0x1c02680450166 0x14143e241c58306 0xc963e085ef04b3 0x88a194c8ef0ed9)) (q (w 0x170c0e280b3064a 0x14424784910072 0xcca026c04d05f6 0x85c0c140518032) (w 0x13ec26f404d809a 0x1c4428187c50f7e 0x8640c687c3187e 0x2cc34382d9029a))) (q (q (w 0x1141fb8431009a 0xe9a0a6c45506be 0x13ec13441838412 0x60c55187111172) (w 0x1f143df81f505ba 0x5340d787c30aa6 0x3c422a83790016 0xffc218802500a6)) (q (w 0x2cc1fb8857062e 0x123c2458687008a 0x6406a414d809a 0x53442c41af84c6) (w 0x10c410f8350829b 0x114186800d0e76 0x233460e41c5829a 0x1f0c3e28c3f0e22)))) (q (q (q (w 0x2cc34381c50436 0xc34006804d05f6 0x1d020a6c14d008a 0x137c3c687b9032e) (w 0x1f143d084fb125a 0x22e4281883f0f7e 0x30fc5eb87110e1e 0x322c1af82110f86)) (q (w 0x2cc02686870426 0xffc02288230916 0x82c0224197829a 0x1b520a6c197029a) (w 0x5320cbcc3f0522 0xa442c6414d8bc6 0x82e00c8184838b 0x1244247816f0299))) (q (q (w 0xac1ea800c82df 0x15d4103889104be 0x88e1d98044842f 0xdd4006821b03e9) (w 0xffc0298c8b00d6 0x88c0b7848b0166 0x334445406b829a 0x13d413487c4819b)) (q (w 0x14c07d8453195e 0x1c4445c86610642 0x7d2134c2bb0b16 0xffc0c181f580a6) (w 0x22440cf81d502a2 0x88c0358a270056 0x6c42a580b3042e 0x12442458045029a))))) (q (q (q (q (w 0x134343816f0576 0x124424780390b92 0x2e4c0fa83fe80d7 0x122c059814d0446) (w 0x123c01c806b02de 0x4ac066406b8922 0x2244015800d0792 0x5460d88575040e)) (q (w 0x2f141e4867f0019 0x67c61881d483eb 0xbec0d88a270056 0x1ac343816f0576) (w 0x67e022804d029a 0x334006821b04d1 0x5bc15d8151033e 0xc340fa812b0d0e))) (q (q (w 0x114026814d00d6 0x15f20a8c1fb0922 0x67e513802b040e 0x6220cbc1970f85) (w 0x27fc1048165069e 0x3444884f5032e 0x12440958273019a 0x5bc15d806b061a)) (q (w 0x5440cf8b930d0e 0x1140d880b300d2 0xf24026814d0a96 0x6c42a58151033e) (w 0x1140598069029a 0x322a026c859009a 0x122c1ff83f105e2 0x319a035c2150b86)))) (q (q (q (w 0x53410a806b061a 0x123c01c804d008a 0x1fb2022c47b0922 0x1363ef87cf1652) (w 0x1ae2d9870d0b5d 0x212a059c5950fc5 0x210c324808502c6 0x2c043de8061114e)) (q (w 0x50c47a83d11572 0x24a44e184ff0f72 0x2284466870f16da 0x162c38b88630e22) (w 0x145c3ba87bf0f6e 0x1140eb858b0e1e 0x1eda066c7c30916 0x2c64388414d808a))) (q (q (w 0x58e2c581518f6e 0x59624587b9008a 0x334022848b123d 0x11407b40cd82ca) (w 0x16440f740cd819a 0x8640e8824f10d6 0x3340c9848b0f6e 0x2fba0b2c7c3008a)) (q (w 0x123c2e8862f03da 0x5be06680690aa6 0x8d43dc8bdd10d5 0x59409787b702de) (w 0x84c0b2c48b008a 0x1345298c9682df 0x1c3c45c88f502fa 0x1edc1e8858b0e22))))))))) (q (q (q (q (q (q (q (q (w 0x5945f9816f025e 0x1ee4022848b019a 0x64c3e2404d8916 0x40441c4165819a) (w 0x129415e839f0782 0x5942338b2d0946 0x1b4c0188ab90f7a 0x1c3c38c88a111ea)) (q (w 0x13419a81d70e22 0x114066855d0f6e 0x1bc0d7809a8063 0x2a8c2c78249049e) (w 0x122c03484910062 0x1ee410980cd009a 0x4ba018c7c30916 0x122c022803102c6))) (q (q (w 0x11407b848b0f72 0x1362e88aa48063 0x162c38784730f71 0xc42e1848b025e) (w 0x2f9c5214031808a 0xc40a640458492 0x25143da403190b2 0x1be46687bf00d3)) (q (w 0x273204dc52f0975 0x4c414040cd8a6a 0x301c3e2412f8192 0x102a0a6c7111172) (w 0x11ec01841658c86 0x31d40b7c7c70063 0x40411e417d8f86 0x14b415641038206)))) (q (q (q (w 0xe42ab871c8327 0x124c24a804f001a 0xf644b5404f882a 0x67e2ee85ae832f) (w 0x6c62d783990965 0x1b043088a99027d 0x245c496830b054a 0x2da40a184ff1172)) (q (w 0x2404e41d1919a 0x75e48587f683ab 0x7b61e983d10fd5 0x127a001c0310005) (w 0x4540f7c4990062 0x7ee1a5801e83eb 0x2dd2103c5c917d1 0x176c54f42178a0e))) (q (q (w 0x18141fd42238992 0x239c11ac41b022a 0x18cc132826987ee 0x9ce20d87b10b3a) (w 0xfea148c41b11cd 0x9140c042bb94be 0xc4c107800b02a6 0x7403b8027004a)) (q (w 0x127401b83fb012a 0x165c2ee85cf0446 0xa4411a809704e6 0x106c26684bd0576) (w 0x133414882350422 0x27a40d040959692 0x60627b8560812f 0x6860148aeb1691))))) (q (q (q (q (w 0x1b6c107c5810969 0x1a9427b85610df6 0x25a122c3bd1026 0x146424e83ab150e) (w 0x9428c86b1004a 0x202c12287d8812f 0x281c4a142459032 0x1bf43da87c10f7a)) (q (w 0x9145618c7d0e6e 0x10540468091012e 0x173c2ee841b0342 0x3410f827e811b) (w 0x19c015839b061e 0x2345a489ef00e2 0x24c14883f680cf 0x133404a8bf500ce))) (q (q (w 0x19e13982230836 0x8d2046c41b04d1 0x21a420d859f04ca 0x271c3e0409180ce) (w 0x237c3d640958b72 0x28c439a897b012a 0x234443831b0f8e 0x2342e7830d169a)) (q (w 0x99413982230122 0x19c434841b0b3e 0x150418e40679692 0x1f1c048ca310e6a) (w 0x25e17087ba812b 0x1eea0d0c45b1692 0xf7c01c8223891a 0x6141d6861f0412)))) (q (q (q (w 0x1f40aa84150bda 0x19bc11e823b00f6 0x167c12485c10e6a 0xb3407342358836) (w 0x1294306811b046a 0x1ed403387c5151e 0x199454c87ba846b 0x251c28686110c3e)) (q (w 0x1b4436788b90b4a 0x4f40df81a1046a 0x2cdc11582291436 0x1f143a0878d0f7a) (w 0x179c00e87c70eea 0x2a7c029809515c2 0x19c20d859f0492 0x4f607385a8812b))) (q (q (w 0x1ed43de89ed0342 0x1e3416686a30f1a 0x1f1c570877504f2 0x1b4c32f88990cc2) (w 0x2542a087270cce 0x106c1fd80670f8a 0x106c1418090812b 0xe0c07082a68123)) (q (w 0x227a070c5a50b52 0x16e411d41a18992 0x91622f87b6846b 0x7b429142698f8a) (w 0x9fe2dc87a084e7 0x7b613981ed0fb5 0x1f2a139c8310062 0x1adc0fb42838c6e)))))) (q (q (q (q (q (w 0x9fc3e385c10e6a 0x97612e87c48577 0xa9a170ca450f75 0x9fc13c42a78a1a) (w 0x10ac1fd42798b76 0xc5e2ff88f085e3 0x1eea18ec4d3153d 0x14f426d43218062)) (q (w 0x13242f3432586c6 0x2cea19dc59d0b3e 0x27021a7cb6b03a6 0x275c522435987b2) (w 0xf2c265835a86c7 0xdce27b87d086cf 0x20821bcc5050d09 0xe0e1fb83fb0736))) (q (q (w 0xba21c2c3050e85 0xe6c1fb4037806e 0x11041d885cc85d3 0x1edc0a484d48717) (w 0x2e343c6438d844a 0xe5e2eb8598872b 0x17f21cec4850071 0x17021cfc3bd08b6)) (q (w 0x26f21d0c5bd03ce 0x640498979021e 0xe9e19087c68747 0x2cdc11380eb14c5) (w 0x1ed2075c1430002 0x641b343b38f4e 0xe840734367886e 0x1b6105806c81cf)))) (q (q (q (w 0x16fa105c0310fd5 0x2ae21ddc5470592 0xf4c3dd40a7814e 0x22843678c708783) (w 0x28f454043c7923a 0x1dd43dd874107a6 0xf263db8b090f7a 0x1dd43c68aff0e81)) (q (w 0x27e43e943d58f72 0x1f4c32887d687e3 0x102e39186fe87f3 0xbe2209cae70475) (w 0x61400e834906a6 0x132c036434984de 0xde01a803686a7 0xfae29983eb0ac1))) (q (q (w 0x16d2229c72d0b49 0x131c2f344738bba 0x220a23dc59f0b3a 0x594320448b8856) (w 0x123e243803882cb 0xb5c248c3b103dd 0x123a16bc5cf0b9a 0x2e4c4f5448f890a)) (q (w 0xe143a244998926 0x1f6c4b98790870b 0x127e1e087b6893b 0x1ed225dc1170b99) (w 0x133e3a0875b0dba 0x1dc215dc3c90575 0x1d041ca877b12d6 0x190433486430f6e))))) (q (q (q (q (w 0x16ec33582730b0e 0xf265f7848e872b 0x13461ff89e91681 0x278414b839517aa) (w 0x21845a8892b0b66 0xe562ed890117a6 0x2d445e989e109a1 0x24ac2ed85b310c2)) (q (w 0x1edc31b87b489ab 0x24ac27a84d509b7 0x108c217838889ab 0x16645e9829709aa) (w 0x176c2d98b511202 0x10ac07b81ec8713 0xe242ed8599083e 0xe2401082ba8713))) (q (q (w 0x2f4c5a88901072a 0x134215dc5db10c2 0x2f4c43082bb0f62 0x2d4449585b313c2) (w 0x197c11342bb8bb6 0x1dd43ad81490c0e 0x106c3dd87b907b2 0x16cc14b8bd30772)) (q (w 0x16642cd82490576 0xe5607b83898bb6 0x1d043ba86dd0f6d 0x1d84357875489a3) (w 0x7b4268873d0ebe 0xe241ca82490f6a 0x16cc14b8bd30576 0x7b21cac5db0b36)))) (q (q (q (w 0xe5421c84db0042 0xe242dd859909ea 0x15ea010c5db1256 0xaec5e98021084e) (w 0x861c485db0b32 0x2faa1cac66b0879 0xf2624283c907ae 0xe54139843f0726)) (q (w 0x11e21c9c5db04e2 0xe2c0f784bb0a52 0x109c13387c70bb6 0x13d401083930872) (w 0xaec4958bd310c2 0xe242ed85990b36 0x1d6c1c687b88043 0x84211843b0eea))) (q (q (w 0x166c2cc82490712 0x862ed8bd30576 0xaee2d988a307f5 0xe262ed83b901ed) (w 0xfa41c6c3d90f75 0xe561ec8b168727 0xe4c19189330ec6 0x1e3401084c90712)) (q (w 0x8426387b50f72 0x5dc19c84b88727 0x56c49981490496 0x19b4466875b0f1a) (w 0xce633888630c02 0x8426484c70f6a 0x15443d043b98eea 0x1e340ad824b046a))))))) (q (q (q (q (q (q (w 0x19ac1dc87750eb6 0xe4e01084c90726 0xee63c983d90f29 0x1d8c3a486eb0f29) (w 0x1ee221ec3d90f9a 0x13241c4843d011a 0xe4a23cc021098e 0xe4a25cc5db131e)) (q (w 0x7c23c84b90216 0x11e601084c70992 0xe241c6c38d0f71 0x167412182908973) (w 0x84263824387ee 0x11e425c841b0bb6 0x1d141e9874888f3 0x1f341e987c88973))) (q (q (w 0xf0423c87b689ab 0x8d40dd43898712 0xc140ad824b0672 0x168c3ad878d0eea) (w 0x1ee20ddc0210992 0xf061c48339962e 0x6ec1e0896909a1 0x1d6c1c483e30bb6)) (q (w 0x1ee20ddc0210992 0x6ec2ed898f17ba 0x1e840bc874088f3 0x84264875b0f1a) (w 0x176c0dd83050426 0x6ec10887c708f2 0x5e601084c70f6a 0x6ee01084c70f69)))) (q (q (q (w 0x6ec0bc866b0781 0xf063d3877682f3 0x6ea1c9c81f0725 0x90a0ddc3890672) (w 0x8426387b70836 0x176c1c981bb02f2 0x1f1a0bcc9d30043 0x1dd20ddc9a50b9e)) (q (w 0x45404c424391f6 0x108c1968265082a 0x266005800902da 0x1eea19cc5551959) (w 0x1edc3a08775114a 0xfb402f83848713 0x2c6c2ce438587de 0x126403543938b32))) (q (q (w 0x1e1c36e876c88f3 0x1dd412b875a89a3 0x13443eb44db8e82 0xb4c3a944d18fce) (w 0x1346268875085a7 0x1f0226fc78f0eb5 0x1dfc3cb44ff8042 0x2f342bc87e88a2f)) (q (w 0x3dc43385b30866 0x1dc5a184748a47 0x1f1c17d899c80ef 0x1efc01087c10062) (w 0xffc219807688eb 0x84c110847507ee 0x1cbc4a440778042 0x1efc3e083ff1916))))) (q (q (q (q (w 0x8401887c71586 0x1bf40c0422180ee 0x1ed44a483bd0e6e 0x88402583fb085e) (w 0x1efc3e387bd1586 0x177401080310f82 0xae2025c0770d52 0x1de07c81cf0466)) (q (w 0x3da0c0c6f70fb1 0x2ec350404b8096 0x90c3c640bb85e2 0x8ce20d833a8443) (w 0x167a121c5e7153d 0x2062178c0f70856 0x1a5a0c0c8130302 0x296c51d8c15063e))) (q (q (w 0x8bc169824d0106 0xfdc17d8ae8845f 0x3124151822f0866 0x19bc35b88b90da6) (w 0xfe439a87330e72 0x310c60b81811866 0xc402581d70fba 0xbc42f3859a845f)) (q (w 0x1662169c04b0062 0x90c2f3822f085e 0x99413582e701ee 0x2ec025803105a6) (w 0x3dc169826f04d6 0x2b0c18b83f88177 0x75a0c0cc430302 0x1a843ee81811692)))) (q (q (q (w 0x133402480310096 0x3dc02585210176 0x60620d81a08177 0x295a117c42f08f5) (w 0x17b401181d907c2 0x766345868f0ca6 0xd72121c0670485 0x173c2cc42d3884e)) (q (w 0xd760a4894c85e3 0x12c1fd80711599 0x239410144758866 0x1ccc0ba89ed02b2) (w 0x5d60ad864b0dca 0x13aa290c24b1535 0x14be25e87051682 0x42a2a8c4330b3d))) (q (q (w 0xf3a085c01f05a6 0x1e2169c4b3090a 0x99c00f821d0422 0xf9425a401f8126) (w 0x155c24740798b4a 0xe7210ec5d70b9a 0x1e3216cc2db05b2 0x9463a0875b04a2)) (q (w 0xb6e5c982df0739 0x102448c80830e85 0x9a43dd42df86aa 0x1d8c22f875e86ab) (w 0x1e003809c873b 0x35a04ec00901b1 0xec00640098012 0xee022824e801b)))))) (q (q (q (q (q (w 0x21a022c2370469 0x8416b40878a9e 0x366328840681af 0x1732027c031009d) (w 0x16ac3f342358b9e 0x93e353872107de 0x123a16bc47f079d 0x8aa1e7c5d31726)) (q (w 0x10941d1405980b2 0x1a4424d426384c6 0xf9626589fe8747 0x3da1a0c1430681) (w 0x6425e44078516 0xae402481cd0316 0xfec1a8851900ee 0x9bc025847507ee))) (q (q (w 0x2c1a03bc433103a 0x175c3cb41cd88ae 0x1026557873486a3 0x88404844258dce) (w 0x106c01086230342 0x11d6132833a8123 0x2d4223fc6b30dfd 0x116c23f449b8baa)) (q (w 0x156e22b88da88ff 0x2de200fc427003d 0xe8416845738866 0x15d608485c085a3) (w 0x2c3a2bcc5451125 0x17322bdc58b1176 0x23045c642db85b6 0x16062318a208aff)))) (q (q (q (w 0x16460a4852102e9 0x2522cac5210cd9 0x25626481810c46 0x13022cbcc7913f9) (w 0x2020f2c4c503ca 0x2334107408187b2 0x10d42668396841f 0x9cc4c989448b33)) (q (w 0x1f6c21a87cb0b76 0x87420f87ef0856 0x117c4a386ac8b57 0x16ac3f880210fea) (w 0x10d43e585bb04e6 0x10ac3ed80310fd6 0xb7a2d5c21d083e 0x9cc2dcc6410c86))) (q (q (w 0x9841c445bf8b76 0x8443aa45c38492 0x172430384aa8b93 0x1db43af873d073a) (w 0x354247439d8042 0xc42e1839d0992 0x16ec20f842b04e6 0x16ac21a8439003a)) (q (w 0x1b5c4e8439d8042 0x5ac112860709a2 0x251c22f8ba48957 0x1df43bc87770b87) (w 0xc4255821109a2 0x5ac01085bb04e6 0x10d410e85bf073a 0x16ac20f842b0872))))) (q (q (q (q (w 0x1f442e187e0873b 0x841ce88110ff6 0x87421a842b0062 0x14a45b0439d8b56) (w 0x117c39f44ab846a 0x107c25588171886 0x10ac3f1821d0b56 0x10d43e980310ffa)) (q (w 0x844035439d873a 0x1bc35a44ab8aba 0x175c25582df081a 0x10ac13984350872) (w 0x157410e85bb083e 0x313a037c5ab073a 0x9cc21a806f07d2 0x8742dd841f0856))) (q (q (w 0x16e2037c39d0aba 0x9cc21a84390422 0x16ac2dd841f0856 0x13464dd87fa8957) (w 0x1f322e4cb950fc1 0x170c2e444d189a2 0x93a2e1c4d10646 0x13e422f805f0c0e)) (q (w 0x170c3e887c90e86 0x93e26885a3053a 0x12ac12783e91851 0xc43d0839d00de) (w 0x10ac13984350872 0x16ac10e85bb083e 0x1bc10c85be80df 0x10ac21a84390b56)))) (q (q (q (w 0x9cc360406f883e 0x1ad42dd841f0856 0x10d42dd827305be 0x93e20f842b0872) (w 0x1bc12782dd091d 0x1902037c41f0f72 0x6c2127c3051156 0x2b65e68401015a)) (q (w 0x20043fe889d0ff5 0x9ce24087b88363 0x175c24284bb17e1 0xb6616c85cc85bf) (w 0xe7630386d70f31 0xe741ec81b10ec5 0x27920d8cc430eea 0x1e8412c87c5053a))) (q (q (w 0xe7212cc5d705b2 0x1d8c3b0832907b2 0x12043e0877504b2 0x175c2ce82490062) (w 0x16640378397098e 0x8f447c805484b3 0x1dd202ac7550eae 0x1c006805513ca)) (q (w 0x2d43db807b03aa 0x12cc1a683570802 0x146406d812501f2 0x16cc59d829709ea) (w 0x12041608249072e 0x96411a84bb04e2 0x1bc2ce859905be 0x131c12c806b0bae)))))))) (q (q (q (q (q (q (q (w 0x175c037839705b2 0x197c381875a800f 0x843e287a10c0e 0xf64139405589a6) (w 0x15405ac0310f76 0x1674124839705b2 0x15600385d700de 0x190432189270f71)) (q (w 0xe343da878d0e82 0x15426485170902 0x1bc1cb82df0062 0x1e3ba80070bae) (w 0x1ee40ad83d90825 0x1563ad87bb0f1a 0x1ee43df83d91621 0x8743ad87bb0f1a))) (q (q (w 0xc402a82c10f82 0x9ac44084810492 0x175c03788d30b3a 0x1b8a092c00700ab) (w 0x167413588d30632 0x49400385d700de 0x6c43dc40078902 0x6c64c283b8824b)) (q (w 0x310a0eac5990eb5 0xd7410ec4f50b5e 0x1c24785570aa6 0x49212cc1d50bae) (w 0x155c2a987a100d6 0x9242cc8007091e 0x8942eb806f0b3a 0x6c2092c0310902)))) (q (q (q (w 0x2a5c37281250432 0x7540a4825903da 0x1c24085290062 0x175c037859d0492) (w 0x49402a8774824b 0x49c5ff82d280ab 0xc40f683fb07ee 0x310c5268a7e824b)) (q (w 0x1bc02a835102f2 0xc142df87ca8363 0x75410e8a7e83ab 0xd4424081b1081a) (w 0xe5c02a84d304ca 0x4942eb806f0b3a 0x123c2ab855306a2 0x1542408007090e))) (q (q (w 0x280a003c5d700de 0x1af43e340558a6a 0x49607c829480df 0x1e5a0d8c0070e11) (w 0x6c20eac1b10bba 0xc4c1fe41b18bba 0xb5a10ec6050aee 0x2bec09384b317fe)) (q (w 0x120c0ea841f1692 0x219442d41278362 0x96622d870a8363 0x30f2139c2131461) (w 0x9cc3e342d3861a 0x84c3d042d78062 0x9443ad815b008a 0x1cd4337828b01be))))) (q (q (q (q (w 0x3dc018823705ae 0xf64527404596a6 0x6e40ee85f285af 0x1f020eec5610ace) (w 0x115c1f842d9925e 0x16cc056817885bf 0x10ac2ee859d15e6 0xc661338550815b)) (q (w 0x1f6a194c3d90f71 0xd363e587f513b2 0x22021a8c5210dc9 0x219c07b43578bc2) (w 0x1e84003806e871b 0x51c1fd406f86ae 0x105408a821c872f 0x134c45b421d8836))) (q (q (w 0xee60558290873b 0xfdc03885190339 0x814393419d87f6 0xc041b4420586f2) (w 0x20bc34e89110702 0x17041d08537020e 0x169439088990b7a 0x26a1c0c44d0a0a)) (q (w 0x225c2b3409b876e 0x1ffc0f743e98b16 0xff614d81e087e3 0x2c0a1dbc3b70945) (w 0x118c45e4401885e 0xfec1248a12881b 0xd544d344838b3e 0xd5607b88b90b46)))) (q (q (q (w 0x121e0da802d0191 0x5c645c81710f81 0x121a126c24d1361 0xb1c52e83c3008e) (w 0xb2c0cc83c2858f 0x86c00680c9005a 0x18e40f082c70f1a 0x50c30a85f90cb2)) (q (w 0xe3c51188950cf6 0x16a412f86a309ae 0x22e458984f5053a 0x2dcc0d5879e801b) (w 0xfc422a87ff0762 0x12f404380270052 0xfec024842f0626 0x8b402983ff13de))) (q (q (w 0x198413a825f001a 0xa7427a817106aa 0x1eec45c8b13128e 0x1ef445c829d112a) (w 0x2d4411082ec801b 0x1784215822503d6 0x92c537878c8053 0xa43ad870304ae)) (q (w 0x17842158661053a 0x360b8800d06aa 0xa640283450ff9 0xc4006c00d0f8d) (w 0x21e264848a8093 0x1e7c1d58b4903dd 0x45c1e1818d09de 0x2f542a585cd0582)))))) (q (q (q (q (q (w 0xa20b8c0070baa 0xd5427a81710a0a 0x251c02480070cf6 0x3600688b91626) (w 0x22e414e88950f79 0x1fe412e85a88053 0x22e414e85a30052 0x4c439240298062)) (q (w 0xa2024c4471532 0xf0a014c6c1016a 0x12436040b5836a 0x22e414e85a90cf6) (w 0x189c35185f88093 0xa742d48b13071e 0x96c3e141719172 0xf9c020817100ca))) (q (q (w 0x3b4113800d0d82 0xa7411688b90b52 0x12430840418cc2 0xa742d4838f08c6) (w 0x10445c8b130382 0xf741ed85f68093 0x24b40f086c10cb2 0x1960e0867b1172)) (q (w 0x32401681070169 0x19ec49681e1008e 0x185432c85f90c72 0x70414e85a9071e) (w 0x11e02088b91626 0x343e140b5888e 0x23b409880b48193 0x16a4020867b0786)))) (q (q (q (w 0x4ba05ac8b9053a 0xb2c02480470002 0x17e431c86c1016a 0xe3c02081c10cf6) (w 0x22e4589829d0b52 0x243403287b88003 0x285409887410f6e 0x38c50c872504b6)) (q (w 0x10433d86610002 0xa7400685a91626 0x2020c0c91172 0x1f1c45c8041161e) (w 0x23d45d540018052 0xda405f844e8083 0x80432d869b0c32 0xaa023c1b903ba))) (q (q (w 0xc341fb40499192 0x129c08780f480cb 0x19437840b58866 0x3262958ade817f) (w 0xfe200bc387002d 0x41e3e382e701be 0x4be09b869509d9 0x1f12098c69f06d1)) (q (w 0x17741c641378962 0x27f20b8c0f70856 0x25241c0418d87ae 0x169439088990d12) (w 0x117c1e9850508a6 0xe844ea88d08333 0x167421184d28357 0x152c16d41b98b36))))) (q (q (q (q (w 0x112c48180e08383 0x1b0c3938735089a 0x1dec1ec877c81c3 0x1ccc0cb81aa83bb) (w 0x187c16786b50d9e 0x6ae1ec8b570d82 0x20c52286b701c1 0x116c0d541eb87b2)) (q (w 0x2a6422e86108357 0xafa100c451089e 0xffc322836b179a 0x2c01981ad0ffe) (w 0x22e428087bc8017 0x1efc3ba858f0e22 0x226c3e38c4d0b7a 0x3f43e287c3189a))) (q (q (w 0x6b610c803108fa 0x6b4116c5711699 0x2c0128b78835b 0x2d3401a86ef07fe) (w 0x6b421987ff045a 0x2e11680d10252 0x8b4005804b02f9 0x3bc09f400b8426)) (q (w 0x4fe18880a88253 0x20ba0bec07101f5 0x20430c41ad8d3a 0x7bc5c884ba8103) (w 0x1c06b85cf0042 0x6c60d88c50845b 0x14a429882350f8d 0x6b60d6836884af)))) (q (q (q (w 0x234a08ac1150521 0xb82148c42b0bc2 0x154214ec0830d6e 0x14bc5a442bf84de) (w 0x19842878174858f 0x524125822713ca 0x95e160825685b7 0x7d40f7810f0171)) (q (w 0x72c0c4410f947e 0x7641d44189830e 0x287c26e8aab0ac6 0xde410541cb8a56) (w 0x75e3fa87f103ae 0x1f3a0eccb471009 0x8e4262412d825a 0xce20b2c1650dca))) (q (q (w 0x7d65a4852f022a 0x82e16c8529058d 0x2d2211cc2c71885 0x15542ab8039022a) (w 0x216a08acc430472 0xc6c4e242398b2a 0xd444c242c7904a 0x61c108815285c3)) (q (w 0xbb6132821b0312 0x1f043c681b10eb5 0xd1613f83138f7e 0x841388213076a) (w 0x16741248585099a 0xd4600385dd086a 0x130430583250551 0xf7c1f0887f0dda))))))) (w 0x270c56886d707b2 0x1eec19a82a989ee 0x1c3e3852d02e2 0x1aac6830eea))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229256563482677),(1,16644907227),(2,224854557343762),(3,17114800353),(4,981891931754954907),(5,120410818961567),(6,1878137942200246325),(10,1008898684031033397),(11,2804229382568962916361),(15,75263565325835445680275609),(16,16980582641),(17,224855228514332),(20,1878141240735129653),(23,118211795427476),(24,2089179),(27,139651869827254),(29,7010573492159891054649),(30,188022326992915),(32,1860034479759220761),(33,1270046982970499095),(34,136903896146101),(35,2256092354415704541802486498930710489556335517893422022693),(36,972894630990676124),(37,139104932937947),(38,140204713058539),(39,77077691943042984080621762),(40,574469468118818963061996855449),(42,215511863255070),(44,11363577186163292930067),(48,12544222866021097578525),(49,14094452012777966362751),(50,118761551634627),(51,1139547609352544425),(52,1603391426090852437),(53,9445872508402115494068),(54,5030612046639080542809119111037092),(55,9187491969136917381288),(59,626472923591306703037158203545),(60,14021128846213328314451),(63,11437553313642614874137),(64,117580653940344504654872601),(67,1121528813467639977),(68,103373414358607431060406296),(70,9187446939738652983448),(72,616566985277810478990073602175),(74,5152348606313134148576962541961385),(75,109964384485466),(76,9187446933141247565976),(77,544997684500242511),(78,981891933634019483),(80,15532572889063620878361),(81,24026341446),(83,26297272775326039678287880),(84,118211795820740),(86,1139547610023633083),(89,8855446078258770772049),(90,75263897380746718159773832),(93,1121528264315855017),(95,118761551634615),(99,27985141847),(100,4464621031976413560888),(102,196820165124143),(105,986394983572717723),(106,72846340749794557503545480),(107,77078356174458872030478526),(108,14130777986340179599445),(111,1121513418693976233),(112,1039908021006592595017949700148),(114,623994322212008072021699067996),(115,63477776521384770808578285148565766174),(117,762596454446163486473525157912),(122,1008925078082298014),(123,16711901396),(129,1396146674501689375),(130,13577812554525507960940),(131,628949711471168431014017564724),(133,75263491484806059574755481),(135,574471886044272187463028646024),(136,210023768522986),(138,631425591549739192666281279597),(143,58492968678424516003266866959299608600),(146,7010605014608973611157),(147,9187559536327413899464),(148,29017651170518961222033452),(150,13208877680753736794208),(151,1071985916011389090),(152,15053020588593549762626),(154,1878024136908111907),(155,9298059795203669811285),(158,7708187196957802614492246814588958),(159,118211795853513),(160,107598382784731776127565842),(162,67707815720608279433494664),(163,959373384130699413),(165,140754468823227),(166,1697995613017899116),(167,1612388733431980139),(168,25301778519),(172,196821104582697),(174,196820165058595),(177,14228070487),(178,15348082927578603003959),(182,1121514518205628585),(183,1794174),(184,139104932864219),(185,25637667056),(186,1030004500212532057521963474980),(188,1139547610023633048),(190,7859159740101682217113),(191,71939757092565227463319718),(192,9187564034429348651177),(193,72846562137745039782396073),(196,8560118007651766681736),(198,1153061708514386103),(201,1630372891680661578),(203,1540281106178695193),(204,572025879736836181),(206,76473229033234569377570969),(207,139104932954337),(208,1121528812863398057),(212,8892402629444485013660),(213,4686035998008068988983),(214,32039412254177979615526942),(215,72846340826355751168843929),(216,4169446079907106316329),(218,1342130966160039973),(219,8523472969),(220,9445854494002330927272),(221,9335174015815238623358),(222,1657386792661942317),(224,9445881516151193477303),(226,6862999512080477683768),(228,8781708636061336715426),(229,275403362832066760837184308593404889899602909040312354),(230,4169401059855831834697),(232,15385147566257502584885),(234,1121528263711719577),(235,14020660535081114017878),(236,72543813863217157588418616),(237,61151749208359883171773623204518805532),(238,981902378591215668),(240,777516413555760094552778883098),(241,210030746918959),(242,24025546799),(245,314474552304960331947182555161),(246,119861130461267),(247,123159665295518),(250,631425591549739203661531881672),(251,1540348734533451928),(253,128106460676233),(254,1121523864993964185),(255,1144037462735388731),(256,856683826994258540659382435866),(257,4132421980222996709406),(258,563012082338586660),(259,77682892718092603582914710),(261,76171514195252467727925359),(262,12618536833299245596754),(263,1878137948241305708),(267,213312839983132),(270,616559127186155482906608713880),(272,100067638968377),(273,14429708378),(278,9408979025202498945230),(279,76776087826061569021255864),(281,628949711471096374522444972201),(282,1148557009912447166),(284,65289852851419342617092137),(289,628948804444726303968747757737),(290,116556621914203),(294,4685738737340367708182),(295,46734747705364),(296,100066833662009),(297,100066833408057),(298,100063678767129),(299,1139547602506604607),(300,14020088499305101828141),(302,138553095626845),(303,129758144454851),(305,8265109729454964678809),(308,138552692940891),(313,210018936201343),(316,228710902317183),(319,139650460467263),(321,7896107242852562149458),(324,64079931448118265894543444),(325,136903493329049),(328,9187564039926906806453),(334,1896135295729328153),(339,4612176944325768675356),(340,34156213169744683026784297),(341,9445854494552153727129),(342,1630365194897940554),(344,50583239802948),(345,959377234703098004),(349,1153060609002766549),(350,193520556679237),(351,1121523864859648153),(353,6368941558291520307449680810426386),(355,65289927183384523513405550),(360,115457101597507217854480414),(361,117111478853813),(363,8120918103),(364,16108044399),(365,38388006963219050990575657),(367,102767550005180365070360661),(368,7969952767039987163177),(369,139650796044470),(370,131957302050973),(371,1144052859924807732),(372,130306625151181),(374,9187523484437563359368),(376,1148557009912398040),(383,69824827506767),(389,23891517517),(393,8855491097760222396472),(394,8781713157804248031390),(395,69826371051593),(396,1121523864859762841),(398,77380440014867096902631592),(400,2089050),(402,1630362445917413455),(404,14362042451),(407,13624737991),(409,70125667494973017951903880),(412,140203773485214),(413,76776087826061569222443177),(414,6652907677583645515864133500911624),(416,1878047777616207907),(417,1612420623699198152),(418,76775645036628912779886648),(420,41376927425160588730478380039221330084),(422,623986465153501310516911063122),(423,140204712927405),(424,9335174021312796868760),(425,5030634329559787679654067295273124),(426,626472923812613587072380133417),(427,136905372737737),(428,572019281190641737),(430,59379131260969),(433,572017631923200022),(435,8892344063958369771673),(441,1053952271551668296),(444,1711436585461620827),(449,1067471873238204571),(450,841863307161880389488084664373),(452,76170370371003163035762744),(453,1153061706232447158),(456,1148554810351870127),(457,77380440019371244205277336),(458,6107619401),(459,972894630520832153),(462,75264487676557078006530216),(463,37783101322573159217193033),(464,25636626479),(465,8458710699116307488812897407320092),(467,1032282),(473,109957337489490),(474,140754468823221),(475,1585329197751697487),(476,616559127186137466857959137429),(477,210015244214319),(479,233653805088815),(480,7379508327999987138612),(483,495210171447638951433953779737),(484,9445881522748665897143),(487,1148557008972816567),(490,7896026217646117322837),(498,77380661380295731948413097),(500,544997684567212080),(501,1657521483037900879),(505,1121528813467664553),(510,6369414459848749774066619427037210),(512,1121513418694000809),(515,136903895982233),(516,25703440469),(517,4169401060405856100425),(518,4612231004014105788445),(521,369329258063388710),(528,1013428126947401881),(530,69826572410965),(542,65893836686374275201556563),(544,113812272791734),(564,16108044397),(567,1711436583582261277),(568,14020507397294648033377),(569,1139547610023387289),(570,76776087826061569222434985),(572,633902378470248616775824892084),(573,76776087826061569222582456),(575,4612122917624860975136),(577,93096475633829028909514805),(583,17114603694),(584,131406673658014),(587,139653010899158),(588,1153061708111732919),(589,1148554810351870121),(590,7896161326729886580761),(591,14631469139),(598,111063963566267),(604,981901277200539672),(605,140754603065503),(606,13624737989),(615,7379454317789807525941),(618,981901280421765192),(621,98967322034233),(623,1053934679365402679),(639,16980582512),(641,3416427),(645,1711436585461309485),(650,767599599042507517036168462398),(652,139104127639708),(655,139104396091548),(657,1153060609539662011),(663,76171182144862936817533125),(668,1720444884227678255),(671,196819762470959),(672,3449141),(673,195720653479981),(678,132507192090782),(684,1121528811856789657),(685,4685981954812540526665),(697,75263639117312591165358229),(698,210015243984919),(700,196821104844873),(701,563016479579480093),(703,3136315820689108410393),(704,1711436583984865309),(706,1139547610493493464),(707,3539026),(708,1148557009912422581),(712,4381527875233023479238519800823849),(715,1148554810352132283),(726,1153058408905482393),(730,1153058408905498777),(732,900819991233486930),(758,213859441066002),(759,8121057348),(760,216058464321554),(762,218257487577106),(765,117111143178397),(769,187475121897532),(771,3383378),(774,213310356422684),(775,7010587002960048496790),(776,217708402933788),(777,1950081730946039843),(778,222656205258780),(779,3473490),(780,213860246470686),(782,217708537167902),(783,3448914),(784,17047617661),(785,1121528812796190873),(786,3121234),(788,3186967),(789,153387106943006),(790,23576045938027306682605586),(791,633898146676441619514552549552),(792,3514649),(793,1153058408100077721),(794,155585995964444),(797,1711436585461620821),(798,4612122918174146912309),(799,4612122917624391098421),(800,3506258),(801,3514711),(807,195721459277860),(809,3186987),(810,3219755),(814,3210048751039504760857),(816,3416373),(817,72846340934452039373889689),(818,1085496717511155899),(820,3547445),(823,3449143),(825,170986541858943),(826,5839142934),(827,1531274456545533971),(828,3383611),(829,3416379),(832,1540278906819895327),(833,9335174021312796876981),(834,1711436585126076507),(836,3383643),(840,27985420365),(841,1139547610694820027),(842,130304208838818),(844,3481929),(849,208915598319661),(853,3449173),(854,486439342995816521),(859,3449175),(861,3514715),(863,3416411),(864,3416146),(866,3219821),(867,208915598368813),(873,3514721),(877,3449189),(879,74961665921339462379929781),(884,25703596102),(886,3383659),(888,1589431),(889,3187055),(894,3481969),(895,188022595969097),(896,3210048754887996923929),(897,11363757331797856657449),(898,76171182144862936817508547),(899,1697989016619237576),(905,563016481458847800),(911,1121515067961319577),(920,75263639117307093741633704),(935,9445854494002398167193),(940,6862999535719977680954),(946,1499188),(949,117111478722713),(959,136902687924377),(975,1071985917353828522),(977,1153058407294869673),(978,13422485575),(979,50583239802953),(984,1153058408100339881),(985,226511610380409),(1010,1085497268340482223),(1038,118761551274137),(1043,1071986469458452675),(1044,8120844344),(1047,215509513912350),(1049,2877989343313283760146),(1051,27716862022),(1053,2941049),(1054,2809977),(1055,3383607),(1056,195720317902893),(1058,2804202360970796040210),(1060,195728774242340),(1061,196820165550118),(1062,216059135492124),(1063,1531958),(1064,1071985916615409820),(1065,1139541013624758459),(1066,27808651550417786673471513),(1069,1396149973103861801),(1071,3481957),(1073,3481959),(1078,140201558532283),(1083,1630365194897940522),(1084,1153058409979224233),(1090,544968544019193876),(1092,27718041840),(1094,8120729636),(1097,196819963994185),(1099,3088753),(1100,3383679),(1101,25703686200),(1103,1121523865061073065),(1104,3416405),(1108,3514709),(1111,1067476271016558792),(1113,7382646822),(1114,1153058408234655928),(1115,1121523864994226360),(1116,3416445),(1118,563016480049299512),(1119,118761551667395),(1122,1121515067961417897),(1123,3449209),(1126,3416421),(1127,69827109437496),(1129,1153058408301519029),(1130,131949919150136),(1131,1585335794821455904),(1132,13577366650333239713865),(1133,572019281593335881),(1134,196821105123366),(1136,1711436584387567645),(1137,1144037463138140328),(1138,25636626511),(1141,1585329197751541792),(1142,11585118262331840045082),(1144,196819964059721),(1146,3383639),(1147,572004986935386174),(1150,9445854494000049094809),(1153,210015244214327),(1154,8523817022),(1155,3407993),(1156,3121273),(1160,68727060791364),(1162,4685981949314378358857),(1164,188022327492681),(1165,195720318197833),(1179,14295400517),(1180,139104060276917),(1181,139104396083425),(1182,195720318132297),(1184,13577312604388260913200),(1185,13577312605488510935113),(1187,15704498285),(1188,210015244656747),(1189,69826169585726),(1191,486435494503718932),(1192,1121515067961434281),(1193,1121523864993988761),(1194,8121057316),(1196,1531274456680013844),(1197,1148554810352271576),(1198,3210116307782828728345),(1199,24026931399),(1200,1585329197751697481),(1202,1387212592837468196),(1204,1153058408234410137),(1205,1540278906819895321),(1206,8855491120852920500334),(1208,50583374045257),(1209,47834259185689),(1210,1148554810351853737),(1211,196819963797539),(1212,65289927183393321821347976),(1213,3449191),(1214,14316384837781590286364),(1217,60478642905129),(1218,196819963797545),(1221,414377900465627161),(1223,1153058408234393753),(1224,195720317935657),(1226,968391031162069145),(1227,139103993290939),(1228,196820165550150),(1229,911196413097301902847384584298),(1231,563003285909766176),(1232,8523817073),(1233,563016481123303480),(1236,188026622500934),(1237,195721459277892),(1241,16107167865),(1242,12986944727638283100185),(1243,2877899259225504448536),(1245,508965587604095049),(1247,139104395993276),(1253,8121073734),(1258,230905831235613),(1260,4612194975768520573001),(1261,616564567758221658504155046037),(1262,5839142982),(1264,1139543212782231701),(1265,1153058407294771353),(1267,15101255854),(1268,107214867447988),(1270,210015244181535),(1271,136903627808916),(1272,1153058409979502793),(1274,851282596235452572),(1275,66526292549654),(1276,1531274456948449353),(1277,1531333830643507285),(1278,17114521774),(1280,1153061708514156719),(1282,7969898772228406386757),(1284,7261382436133034192561482596843538),(1286,27717001323),(1290,136351656124469),(1291,188022595969094),(1294,1396176911138742319),(1295,1630365194763722826),(1297,1711436584387518493),(1298,15385147538217070002205),(1299,132507057873052),(1300,1121526613773295805),(1301,195721459048525),(1302,210018935758907),(1304,210019204644991),(1305,14362927298),(1306,13893140675),(1307,129206509322402),(1308,1085498367852232860),(1309,1540278906014588953),(1312,9408902456310104449197),(1313,98967321780281),(1314,188022595969046),(1315,231454580334665),(1316,3137618),(1317,136343267483689),(1318,14497259589),(1319,991314),(1323,12765583798204147130397),(1324,2804103275731411501080),(1326,69824491774007),(1328,1153058407294886041),(1330,139646097408056),(1331,27505866598602031528951835),(1332,139104395993269),(1333,1153058408100192409),(1334,1765480878152605755),(1335,1153058408301518872),(1336,12544222867120810532893),(1337,38386272807148185243189276),(1338,16107167855),(1339,8523702354),(1340,11437553315291949621270),(1342,1724912745901908009),(1345,25637552255),(1348,27506124907062259125338139),(1349,712771),(1352,1585320401255899209),(1353,2877989335616702365714),(1354,27985141827),(1356,218259165700130),(1358,27918327915),(1359,1153058409375523029),(1360,210015244214303),(1362,140754468872427),(1363,1148554810352017561),(1364,15385737618070352338980),(1365,1657386792662081613),(1366,213860716535842),(1367,28253577301),(1369,14698602670),(1371,6198790603742216781847),(1372,188022327517206),(1373,100061397270553),(1374,16980475965),(1375,1153058408234410008),(1377,131957099847791),(1378,9445746394416664510616),(1379,208915598680141),(1380,216059739791394),(1381,71032472549158379721228440),(1382,139103993036956),(1383,1153058407294886057),(1386,195727567003756),(1387,117111142981787),(1389,1585329197751541789),(1390,115457101588490671811182620),(1392,98966449619093),(1403,139101912670389),(1406,14698537114),(1407,3394592769463074332697),(1410,1139543212849717450),(1412,1153058408234295449),(1413,16107167869),(1414,66526561099832),(1416,508965587268329513),(1418,68727597662268),(1422,1144045709810909342),(1425,1711436583985127484),(1431,213307940339721),(1432,195717969240100),(1435,1387139475112747028),(1436,487343506080382692734945417187550313021458),(1437,140204713017569),(1440,130305551278274),(1442,1585329197751640141),(1444,136903627808964),(1446,1589435),(1448,1153058409979240617),(1449,1482806),(1454,594281949282526205864425005108),(1461,140204712927420),(1463,3984879570974465761305),(1468,878300893853974677),(1469,27985281092),(1471,12081004709),(1472,195720317820963),(1473,563012082338537545),(1474,1540278906618568729),(1476,139104060137653),(1482,62129588289606),(1483,208923316428892),(1486,68726725247058),(1488,563012082338553941),(1490,486439343130058825),(1493,1540278906215915545),(1499,1013427027838517396),(1500,1121528813467656393),(1503,103915929772194),(1504,1603450795893104685),(1507,139104395993275),(1508,140204713058491),(1510,139101912670395),(1511,16913399935),(1512,13577871053491706536009),(1514,1148554810352115913),(1515,100065759666233),(1516,1121513418693992617),(1519,72846488553457668425375913),(1520,123709353566356),(1521,1878069771338784859),(1522,9408668240539762811033),(1529,140204713058485),(1530,118211795656857),(1532,12544767872495180750916),(1533,7859195747451714076725),(1536,1765453939111059511),(1544,123709353795737),(1561,210022828949631),(1563,76775644991592916371964029),(1564,76776087826070365852598456),(1566,1589429),(1568,206724830511256),(1574,136351657132089),(1585,102266662002749),(1588,1711470125062791260),(1589,1062978718233223341),(1591,71938096822548198619160739),(1592,1585377027581288540),(1594,15704514681),(1598,25637503103),(1600,25301958783),(1601,128651384266808),(1608,1071986469458272429),(1614,959373384130732181),(1615,972894630520987810),(1618,25637666926),(1619,7859231816388424515733),(1621,114856808138313647308800092),(1623,129758144315567),(1625,1693489811548438649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1614266869300dd 0x1be21a83510d06 0x1bc1a883550f7d 0x1d6c3e280210f82) (w 0x1f1421a8585099a 0x237455486e480df 0x9240a4878d02b6 0x1dd43ad85dd0b3a)) (q (w 0x11cc3e080070f8e 0x1614266806f0b5a 0x1f142ee8021086a 0xd4601081d480df) (w 0x127c3db805f049d 0x5e63ba874102f2 0x1ed2127c3d316dd 0x2aea0bcc35102f2))) (q (q (w 0x10ac3dc88d307b2 0x841a88741024e 0x64442243558bba 0x21dc1b28361032a) (w 0x15c02e86ed0326 0x1edc034894f0dae 0x1f1c27b8355093e 0xd443a087c10f6a)) (q (w 0x8416c80070f76 0x5e42ee83b50f7e 0x1f1403781710f42 0x1dd412787b680af) (w 0x13d43dd87b50e82 0x84c0cf8523015a 0x1bc1a885dd00ae 0x115c3d340578f8a)))) (q (q (q (w 0x1d0c3a284b90e96 0x1ef423383d480bb 0x1ee2037c22500d3 0x108c3a0878d03d6) (w 0x1dfc2668467113e 0x1dd43de87c70f76 0x1d020b8c3e301ee 0x5e61e984671316)) (q (w 0x1eec0b88a830c46 0x1ef43e383e301ee 0x3dc3dd83d31492 0x1dfc037419187c6) (w 0x1f020b8c19102e2 0x64607b87bb0332 0x5d20c9c7c707c6 0x1d6c12581490d82))) (q (q (w 0x2c8a0bac2a30f1a 0x1dd40ccc1750c4a 0x3dc3dd81fd07a6 0x131c2ae87c707c6) (w 0x5e43ba419f8326 0x1ef41f180f70f76 0x1e3430f80e082f3 0xf4c2338179044a)) (q (w 0x1f1c1f180f70f76 0x3863de8171033e 0x1bc0bcc2130ee9 0x9b42ac406f81c2) (w 0x15743e381750eea 0x1eec1e98b2300de 0x5c40c983e301ee 0x1eec1e987a10c4a))))) (q (q (q (q (w 0x1ee2037c3e301ee 0x3840378a2d01b2 0x27ea037c7bd0f8e 0x36623387350d56) (w 0x1eea070c3e301ed 0x39a06cc0e101b2 0x16942d480ff0386 0x1b3c393844d094a)) (q (w 0x1a9c45086ab0d12 0x119c1e987b513f2 0x1eea06cc0d90f8e 0x1bc06c80e781ee) (w 0x1f02037c7bd07c6 0x8643d040d98c76 0x31a20bac06f02e3 0x1ef423387210422))) (q (q (w 0x5d413a860700de 0x1be1f180e707a6 0x5d61f185a30711 0x276c05b81fb0829) (w 0x254c21380930efe 0x81c00f40b784ce 0x99c1f18969016e 0x11c205bc06f0126)) (q (w 0xf8c1c286ab0e4e 0x1eec1e987bd08ce 0x2d720c9c06f0062 0x2dc1f181930422) (w 0x1bc24c89470846 0x64c1c889fc8327 0x136c0ba419380de 0x1f045c187b482eb)))) (q (q (q (w 0x108c0c985d5033f 0x1ef20c9c06f0f7a 0x524102419f833e 0x1ef43e087750eb6) (w 0x70e03780310f76 0x70a0f5c2050f81 0x67c4a881c38422 0x234c0ba419f8326)) (q (w 0x67c24d85d50432 0x1bc01880b70326 0x119c30189fa816f 0x318c01887bb0f7a) (w 0x99c1c4417580de 0x5d426385a10492 0x234c01883e30b46 0x5d603782190baa))) (q (q (w 0xbbc07f85431411 0x112c22683b7057a 0x1b4c1f6867700c2 0x1b6c355897b0d12) (w 0x267c39387210e56 0x1f041e984671646 0xc43dd87bd02ea 0x318a0bac76500de)) (q (w 0x5d60ba82110432 0xf4c3de84670f4d 0x1ed403780310f76 0x70a0c9c1750876) (w 0x10fc567859b098e 0x2dc0c983e302ea 0x168c10c838882eb 0x1bc0c983e30062)))))) (q (q (q (q (q (w 0x5d60ba82610492 0x1bc2ea80d90f79 0x14141df40d982ea 0x3fc0508ab90c5a) (w 0x1ee43e083b7007e 0x1b4c1f7844d094a 0x1cac35586b70d12 0x36439387290e42)) (q (w 0x119c05b81750baa 0xc43dd83d30f7a 0x1a401fc23700de 0x1640308b3880d3) (w 0x19a435383070d02 0x192c35a86e510be 0x161c30382b1064e 0x27740a486c10c2e))) (q (q (w 0x25c43bb40599516 0x92c02c4061954e 0x1ed44f1875b0f1a 0x175401887bb07a6) (w 0x1ef4233806112e2 0x1a43e0803f00de 0x18940eb40598f72 0xf4c312837880c3)) (q (w 0x15745d0806080d3 0xf4c3de85a300b2 0x16603780310f76 0xf02030c5051739) (w 0x1a43c185d513e2 0x1eec1e987bd08ce 0x16602c806f0062 0x27e43a08aa70f69)))) (q (q (q (w 0x119c4c586070d4e 0xc43dd83d30f7a 0x28044fe40a180de 0x1660508058816f) (w 0x1ef423380610f81 0x1bc01887bb07a6 0xfc3c6405980b2 0x119c4a38b9c80c3)) (q (w 0xc43dd83d30f7a 0x56c20940a180de 0xb04030875b07a6 0x2842a582510b9a) (w 0xfc01887bb131e 0x1bc02c89750baa 0x8541098a3680c3 0x152c2e6811703de))) (q (q (w 0x18403780590baa 0x36610980588143 0x256401e8a570281 0x190c35d875d1456) (w 0x190419186d70d4e 0xa0c4ee8a8b0c0e 0xf64a383d308ce 0x28401e80d90f41)) (q (w 0x25d401887bb0f7a 0xf6030806f00b2 0x1ee43c689730e81 0xe2c25d81ee80b3) (w 0xf4c02c40618baa 0x2a9c01f80310f76 0x1bc2ea803d13e2 0xc403487ba807b))))) (q (q (q (q (w 0x1f0201fc7bd00de 0x64201ec03f007a 0x1c3e383e306ae 0x1c310403f807a) (w 0x1e32034c03d00b3 0x1d0422f87b910aa 0x17841c9406f8eea 0x1be03780e68143)) (q (w 0x3dc3dd83d30331 0x1c3e384390556 0x17842ae877507c6 0x1ba06cc03d00d2) (w 0x178406c8393083e 0x1be1f1803d00d2 0xf42da85e103a9 0x133a06cc06f007e))) (q (q (w 0x3643dd83d3007e 0x1bc01e85e116a2 0x1a63ba80e100d2 0x1be091808f0171) (w 0x7da05ccaaf0f75 0xc145fc86a711ea 0x1eec22f85ad0f6a 0xfc2f083e301ee)) (q (w 0x1a4108803d00d2 0x3dc20487ba81b3 0x1a43e3827307c6 0x107c469803d000e) (w 0x1a401e85e101b2 0xd3206cc7c100d3 0x1eec0f6845f026e 0xfc2d183e301c2)))) (q (q (q (w 0x27643e040d981b2 0xf4c034803f0f6a 0x11dc3dd403f88be 0xf406c803f00d3) (w 0x2f3a01fc7b7007b 0x1c3e385a307e6 0x164206cc03f0856 0x1642ae82db0546)) (q (w 0x1e3406c875b0496 0x1c3e3803f0856 0x19a4381817080b3 0x167412489910dc2) (w 0x17845a8875b0856 0x5ec2bc820281b3 0xb24165864b0dca 0x143c10c87a1001a))) (q (q (w 0x5242ae80070f8e 0x29bc008859d0492 0xd5c3da875b0856 0x36606c85e116a2) (w 0x181c0ab8a8911d9 0x5dc2bc81590cf2 0x1c0c32586e50cbe 0x8643dd87a1001a)) (q (w 0x1c3e382251596 0x9240a485b506ae 0x38621585e10b3a 0x14ec36b88990b89) (w 0x36407087bf1092 0x1d6c3da81490022 0x17845a8835714de 0x1c3e3803f0856))))))) (q (q (q (q (q (q (w 0x1c3e38bcf00b2 0x102c3dc40118b46 0x1ef4217841b0f6a 0x1ee202cc03d0f6e) (w 0x1e343a081971692 0xf43db89510efe 0x14cc02340d98f76 0xc0c17e88d90a6a)) (q (w 0x1ed41de839f1282 0x1adc37e868901b2 0x1ca439082fb0eb6 0x141448881490e4e) (w 0x97402c81eb06f2 0x2c2c3e380310f76 0x443de85a30f82 0xb3c351813c808f))) (q (q (w 0x151c38087210d9a 0x1ee418b83230082 0x1f1c1128221012a 0x1edc26482bf0e82) (w 0x1e343de87b5007a 0x256c00885a308ea 0x2b7202cc0470992 0xb3c24187350546)) (q (w 0x1c0432f86b702c2 0xc8c0208bab0cba 0x11ac236808d0f72 0x1d04110878d00b2) (w 0x256c15f87c708ea 0x1ef411285a30992 0x11c01e87b70022 0x92c2c840418f6a)))) (q (q (q (w 0xf43db82db0546 0x1f1c3ad80470aba 0x543d0884f00b3 0x5602080110f8e) (w 0xc43dd83950f71 0x126411c878c812b 0x152c2e682c1012a 0x3662ea859d0492)) (q (w 0x1c0c3dc85970f41 0x1b8447a86690dfe 0x52406c88490dae 0x17543dd859d0492) (w 0x1043ad80150062 0x1ed4023803d0f6e 0x10604a87b4802b 0xf43db80150836))) (q (q (w 0x3439a82d0812b 0xbfc35a86b70236 0x1bfc23f81ab11ee 0x1d043da87bd07b2) (w 0x5420d87b90866 0x1f1c008803d0f6e 0xf744ee40d9812a 0x27b432e8a8b1066)) (q (w 0x1cd447282190f1a 0x213a070c7410d6e 0x10cc3a080e11756 0x5420d87b90646) (w 0x1f1c3da803d0f6e 0xdd40e440e1812a 0x14a406a821b0de2 0x28c42de8c7d04ca))))) (q (q (q (q (w 0x7fc00684c90e66 0x3643dd80e10f42 0x10cc00e80950f8e 0x1edc0088225002a) (w 0x9e200ac047007a 0x9d40ff800d08ea 0x363e385a3044a 0x1ad411f84bf1475)) (q (w 0x25f204ac0830cda 0x25445c8a23158e 0xe842de89ed0c32 0x1dfc3a0878d11ca) (w 0x2e141ee8832812b 0x1adc03f823f12d6 0x2a2c04a87350cde 0x1e343bf87410106))) (q (q (w 0x8bc124878d00b2 0x2f543e387bd0b46 0x1edc00a842f008e 0x340b88011007a) (w 0x540238bd5085e 0x3601e87b70022 0x89423a81ff02e1 0x1edc5ea85a3085e)) (q (w 0x2d34048407f807a 0x8bc3e382710132 0x1edc03f85a317aa 0x162048c225007a) (w 0x4403f878d17aa 0x1edc00a842f008e 0x1dfc0484059807a 0x5400687b900b2)))) (q (q (q (w 0x2d32006c011008e 0x155c4fe40598132 0x287c1b281ca80ff 0x2561c5822c8123) (w 0x329a04cc25f1699 0x3561fb83fb0622 0x226406cc5c10a29 0x38639387210cde)) (q (w 0x51a073c8e50745 0x19464f40ff833a 0x4de17282b88247 0xcf2032c06501a9) (w 0xe8a06ac619165e 0x2a8447288b90d8e 0x22e4431889911c2 0x4f638887170e1e))) (q (q (w 0x32208fca71023d 0x3fc1fd4141877a 0x151453687a081ff 0x1f1c0a3c5c10b7a) (w 0x22641ef83e10be2 0x50c38786070e1e 0x4143e041578b1e 0x1cd452387b8820b)) (q (w 0xfdc2b983fe82b3 0x1f0421287c682c3 0x2420bac7bb0042 0x5d43db41779702) (w 0x5ee0f6820c82eb 0x5d20c8c03f0f89 0xf1c3a1417581ee 0x64e1e988db0eee)))))) (q (q (q (q (q (w 0x1dd20ccc4570f79 0x83c54e419d8022 0x6ae34287bc833f 0x374021837f0c69) (w 0x1b4c1b184a50946 0x1ce435d844b089a 0xe5a021c3d90b7a 0x9c411740dd8866)) (q (w 0x8640f7808d00b2 0x1664cb800b0062 0x10ac00880a105cd 0x11541ba80dd00b2) (w 0x1f140188219006e 0xde109821f132e 0x45c02cc3391639 0x70e006877481bb))) (q (q (w 0x173c0a541c98f8a 0x10a0eac1c90397 0x1dd429487b904b2 0x13d43de84ed08b6) (w 0x10ac21980e10356 0x8643e387c504ea 0xbd41b8886d07ee 0x84c01b87bb0582)) (q (w 0x13ca070cb4d051a 0xa3410c80e101ba 0x21403e874681bb 0x8ac0df86110bea) (w 0x1dd422c8229166e 0x14c11087bd047a 0x1f606d80fb02fa 0x43407a84330255)))) (q (q (q (w 0xd7c194844a810b 0x14a402187b881b7 0x8ac0df80db09e6 0x1ef403e87750452) (w 0x3ec0be80530442 0xbac3c68275159a 0x1afc39a866f0a82 0x1f1c10c85c10e66)) (q (w 0x2b404280ad0396 0xdc3dd82c101ba 0x2d3414682850426 0x13cc17a8b48806f) (w 0xa3401b811700b2 0x1e7a01bc219169a 0x10e1fd83ff085e 0x49201bc28f006d))) (q (q (w 0xfdc2198b7915c2 0x84c5a684f305ea 0x2bf2021c043006e 0x69c00580390526) (w 0x1661ec867480a7 0x2b403ec235092d 0x125a056c053010b 0x2861c980a10baa)) (q (w 0x1c41d682f907ea 0x1c1451a40db9472 0x84c029821901b6 0x21402184e7169a) (w 0x216021803700a6 0x1f63e2805700f9 0x10ac2f08be10725 0x125c2ea85cc81b7))))) (q (q (q (q (w 0x1f42d1852f01b6 0x14c10c82f9061a 0x139c5a68213006e 0xffa03ec0850086) (w 0x2145a6807d05e6 0x10c01b80ac80fb 0x1b4c46b87bc810b 0x4640d5872b015b)) (q (w 0x28421583f501f6 0x4840be40a18f76 0x2143e2852f0142 0xbe4186830f0056) (w 0x84c02981a30432 0x13d41498287169a 0x69c03e803909ce 0x10bc19840858086))) (q (q (w 0xbcc03e83f70143 0x72203ecb4d010a 0xa1c109807d0b6e 0x209c1fb407d8086) (w 0x874038802e810b 0xac1fb830d05e6 0x1f420d808505d2 0x86402181a3169a)) (q (w 0x960128382805f 0x1054055807f1871 0xc341798ae1024e 0x289c20d83f713de) (w 0x2d3414a80250a32 0xdc2728a290426 0x31aa021c41b005e 0xfdc03ecb4d05ea)))) (q (q (q (w 0x16f2021c0430836 0xc6c03f87c70dd2 0x14a4187836d095a 0x2d34021802b005e) (w 0xbcc40e821c8087 0x106c1fb8027061a 0x9e10c8043169a 0x6aa021c6db1355)) (q (w 0x10c39340858a0a 0x1eec2a587c1010a 0x2b439c40438f8a 0x3ec3e281190b7a) (w 0xa1c29487c70b6e 0x10ac27880530f76 0x84c0ea802f07f6 0x14c17a83fe80a7))) (q (q (w 0xebc0504053969a 0xbc01384ad07ee 0x10e0218496810b 0x1cd43dc829d0e81) (w 0x10c00387c70b7a 0x16dc274808505f6 0x3e403882950132 0x14a410c878d00a6)) (q (w 0x10e01b802f004e 0x14e02b82130339 0x1c627882f507ed 0x1c40d188bf0055) (w 0x10c1098b790866 0x1f40154071969a 0x10c03883ff061e 0x3e42b94043969a)))))))) (q (q (q (q (q (q (q (w 0x1cc2038c3ff07ee 0xfec0b4859b0692 0x153c2b5856d0ad2 0xac293815301f2) (w 0x74c4298071061e 0x10c27284e3052a 0xdc10c8b4d0426 0x412015c21f005e)) (q (w 0x16f439b80378dfa 0x10ac19c854d0f8e 0xac29480250196 0x22012c02f09ea) (w 0x2c24840098226 0x9c017842b0012 0x1d3c5bc40098056 0x340ee400b8426))) (q (q (w 0x1a24096845b089a 0x6ac393872112f6 0x14a42f380310f76 0x9c01780530f8a) (w 0x2c109802b017a 0x1464513800907f6 0x2627a830d004a 0xffc1fb80f10ae5)) (q (w 0x26109802b0012 0x13c417a821302c1 0x2b5c01582930012 0xa4c00484f105ea) (w 0x1eda004cb4d0056 0x1f1c54187350172 0x173c0ba400b81ee 0x1eda012c14b0012)))) (q (q (q (w 0x243db40278332 0x2601287c5007a 0x1ca2012c08300b1 0x1eec015c1ab006e) (w 0x65c3b0402f85b2 0x65c3a040378e7a 0x1ef202cc7b90087 0xf4c26f407188b6)) (q (w 0xf4c4c1407d8f6e 0xb6403e87e30ed2 0x1eec00482190f1a 0x29dc3e3407d81ee) (w 0x3dc3dd83d3010b 0xf4c2bf805c8133 0x16cc14b87750f76 0x16ec2e781bb1612))) (q (q (w 0x3dc10c878d0132 0xf43e280570426 0x266c4fc837280bb 0x1be445484270e3e) (w 0x262c36086410e9a 0x1e04401880d08ae 0x8410982d900ba 0xf4c01e87c500ae)) (q (w 0x1edc07b87bb0012 0xcd4008810680bb 0x106c00383f3024e 0x1f12008c0670f8a) (w 0x1740338099801a 0x106c0d087748143 0xaa055c0a100ba 0xb644a3841b118a))))) (q (q (q (q (w 0x2405d87bb0f8a 0x17403380110156 0x1f4008c0a10eea 0x1c31080568057) (w 0x1dd4170875a80bb 0x4410c878d0426 0xac20d800905b2 0x4401081908023)) (q (w 0x1f1c0cf87be8057 0x843e289470b2e 0x4601580090022 0x212015c00d02f1) (w 0xf643df859d0b9e 0x12c3dd80110f72 0x943a0407d8012 0x1eec3dc807d04de))) (q (q (w 0x2401587c50096 0x9610c878d0022 0x1f043da83d91375 0x1eec015c7b90f7e) (w 0x4400480210096 0x5e404c8025085e 0x843bf8342804b 0x1b043e283d50dca)) (q (w 0x1eec00687b7004e 0x2401280f703da 0x8640bc82250022 0x25243e3402580a6) (w 0x218c160873701ae 0x843e0814f0362 0x343ad87c50496 0x5e400880090f7e)))) (q (q (q (w 0x9402982190f1a 0x4611b808c8013 0xc40174025813e 0x1dd2017c947000e) (w 0x8dc00687410216 0x963dc802502d6 0x5ac01085cf0639 0x35c220822c80a7)) (q (w 0x2401287c500a6 0xfda012c007046e 0x106c4fe81f30f3e 0x17542a580610b9a) (w 0x7d2029c0070012 0x106c02984d305e2 0x8dc01287b900c3 0x173c04a402582d6))) (q (q (w 0x13243ad407d8012 0x1f12042c41b12b6 0x256042802f805e 0xfec5a483b90119) (w 0x134c178408d8836 0x21420d809500ce 0x7d2012c0250f72 0x1ee4029806100ce)) (q (w 0x7fa012c237004a 0x1e8411b80110216 0x8dc04640118012 0x1862f088b51772) (w 0x21633787351459 0x1ee2046c19d00ad 0x1e3442d8a79156e 0x21404ac0090f42)))))) (q (q (q (q (q (w 0x9b43c6827f00c2 0x1674124808d0522 0x10ac02e85e1010e 0x243d080070f8e) (w 0x1e02b803d0f6e 0x1dd401080150f89 0x1e34012801080af 0x15c201800704c2)) (q (w 0x1c008878c80bb 0x84402e88b50baa 0x1f1401e87b700ae 0x173c0dc40118042) (w 0xe740c8405784c2 0x156c3dd405780ae 0x1f1c1ce87b701ee 0x4402b87b50022))) (q (q (w 0x15e00887c104c2 0x1edc24f8027078d 0x1f142e7831d157e 0x1c3e08775002a) (w 0x17601887bb0022 0x1ef2030c5cf03fd 0x19c1194085800e 0x108c23d4087800e)) (q (w 0x23600380210022 0x10a04ccbd50021 0x1c4b640438d6e 0x80422c844e8143) (w 0xa241e98a5c8157 0x1f0414580f70f76 0x9b4108808d0f1a 0x23600487a10f8e)))) (q (q (q (w 0xa2c07b81ed14b9 0x1e3404687a10f8e 0x5ea046c2110012 0xcec01e84270866) (w 0x1dfc13680070f8a 0x4c405540ad880e 0x6f45558a89000a 0x14c40668977036e)) (q (w 0xf841e984d50166 0x1f041458a5d07be 0x1afc37e80ad0042 0x1ccc39b86b712f6) (w 0x8443c68a310e6a 0x234203877f0f76 0x1f1c00384d7010a 0x642002c0090f42))) (q (q (w 0x642002c0050b12 0xa2c002408d8b9e 0x171c38283f6800b 0x1f4a056c5d5187a) (w 0x1b4c63887b90dfe 0x2e5c393872b0d6e 0x116c2ea80ad0836 0x1f1404280310f76)) (q (w 0x2563398094815b 0x9ac130801104fe 0x2ce3e380090492 0x2413f82510129) (w 0x2e610880958f8e 0x84451840bd800a 0x28c17640cb8012 0x1ed45d583230f1a))))) (q (q (q (q (w 0x132400ec01d0e82 0x32c39a897b0d6e 0x1c2f38005017a 0x28e3dc80ad0f8e) (w 0x2cc05180870021 0x1400380ad0bce 0x9ac00884d2800b 0x28e00288b5153e)) (q (w 0x1f1c05e8879179d 0x1f02002c0a3000a 0x21422d80ad8816 0xc43dd87b90f6a) (w 0x84402940b38f8a 0x1605180050166 0x1ed429881591505 0x173c3e384ff00a7))) (q (q (w 0x28e0028021076a 0x134c4f78231116d 0x1401080a300ce 0x28e10a8122800b) (w 0x1d6a002c005085e 0x1e341288a3114fa 0x2ce004827f0f8e 0x1e3205ec85b0eb5)) (q (w 0x1c9c5cb40438086 0x2f5422d87b90086 0x1f1404a80310f76 0x31c416f4043810a) (w 0x1cd439c86ab0da6 0x1eec3e387b71506 0x1c013808501ee 0x10fa04ac0f70f76)))) (q (q (q (w 0x6b2065c59d0932 0xac44318301019a 0xedc1bf80c30c2e 0x112c22684a30f82) (w 0x1e3430f86c30da2 0x21422b80090f42 0x260c3ad40c387a6 0x1eec01080c281af)) (q (w 0x84426b80f70322 0x1600287b7000a 0x30e01082d91309 0x10c05980990625) (w 0x19c443180c30322 0x9443c6800510b6 0x112413b82c28087 0x140c1568877064a))) (q (q (w 0x1b941ef83e10cf6 0x1f0426180d709ee 0x1edc3df8bd505b2 0x1e84002804304fe) (w 0x1d6c3c6815b0012 0x1d140f6849c8087 0x10c13580df02da 0x2812021c211088a)) (q (w 0x158425a831b0846 0x1f045ca803709ee 0xb6400d80c30f7e 0x1bec01e87c50042) (w 0x218c30386d70c3e 0x1e3432086430c2e 0x1eec02183d3000a 0x173c652401b808a))))))) (q (q (q (q (q (q (w 0x187c39a801b0f46 0x1f1401082d907a6 0x1143dd8043007a 0xd1200dc211000a) (w 0x84412880050042 0x2c443e040378012 0x9424f87bf0eb6 0x1e3401b807d0806)) (q (w 0x14010804b0422 0x2b43da40378036 0x1eec22d878d004a 0x10e3e280850062) (w 0x6c00280570055 0x6c3db8043010a 0x1f1401887bb007a 0x11605c8043806e))) (q (q (w 0x22d446982490689 0x10c2f380450836 0x1400380090f6e 0x10e01b87c5007a) (w 0x6c02180110171 0x9421e85b88023 0x1e340088031007e 0x6c01b87c50422)) (q (w 0x1eec4ba802a8023 0x4400d80050062 0x25ec00d83428057 0xac3e38c7d0e6a) (w 0x743dc4037800a 0x1adc4bd80370992 0xac3e38c7d0e6a 0x76008801b000a)))) (q (q (q (w 0x4401081810321 0x21c04a402b803a 0x1f0427b86ac806f 0x1edc24f80270f7e) (w 0x6c00387bb0f6a 0x44002802b0176 0x10c033802e8087 0x9ac00e802b006e)) (q (w 0x46002801b0022 0xb64050401b8516 0x2d4a002c0050036 0x1f142e787c714ba) (w 0x1eec3db803d07a6 0x23f400487a101ee 0xa2c00880050efe 0x6c01f40058022))) (q (q (w 0x1600280210f8a 0x4601087c50386 0x1e84003800503fd 0x19a44b2401b8012) (w 0xf640a485870b66 0x6c01887bb0b9e 0x1dd43ad800d0f8a 0x7600284db0f72)) (q (w 0x1dd400680610f89 0x1400380090f42 0x8653380aa801b 0x7600e800d14d5) (w 0x1eec2e7863f0f89 0xae00487a10062 0x2f643e3801100a5 0x745ec8041003a))))) (q (q (q (q (w 0x1dd200ec0110f82 0x9c4c5402f800a 0xbc00387410f6e 0x7407b87bb03da) (w 0x29843bf800c805f 0x1f040e6802f0f6a 0x3dc3dd80850022 0x743db87b9003a)) (q (w 0x1dd415487be801b 0x4416c80050eb6 0xbe00887c0803b 0x1eec2e78499003a) (w 0x6c00680670062 0x265200ec00d00ce 0x1c18c80b50696 0x2934488403f801a))) (q (q (w 0x116c3da803f01ca 0x1c61b80310f76 0x44006841b010a 0x1400e80090f8a) (w 0x745ec87b4803b 0x174042401d8f6e 0x7419a800d000a 0x1c00487a103fe)) (q (w 0x21c3db403f800a 0x10601f8265001a 0x24c21382070b39 0x32c035404384ca) (w 0x454105839e808b 0x4404280670f8a 0x3419a80310f76 0x10401f801d0f6e)))) (q (q (q (w 0x11200ec0110f82 0x1c00480370b9e 0x9941f18011000a 0x7401e87c5001a) (w 0x1f1c29882c6806f 0xdc21387c10086 0x1f1a01bc00d0022 0x7c017819300ba)) (q (w 0x115c0068005006e 0x2141f180f70f76 0x173c23c401f803a 0x3400880050012) (w 0x7fc00e803d0f8a 0x3400f842312a2 0x1400380090f42 0x2e008800a801b))) (q (q (w 0x4400384cd0485 0x243d081ff0016 0x1dd2005c005000e 0x6ec00287c5008e) (w 0x76008800b0b76 0x173c2d784f506b9 0x127c3ad803d0f8a 0xc400287750f6e)) (q (w 0xb82005c01d0016 0x11c3e2823904ae 0x443e0800b0846 0x1d6c00287750496) (w 0x2e006878d003a 0x543e2806703fd 0x1c00487a1004a 0x1dd4201800d0f1a)))))) (q (q (q (q (q (w 0xeca00ac00b000a 0x1c3db849f004e 0x5407b87bb0016 0x1d6c1ec89828017) (w 0x7bc25d85290f72 0x2c00385cf0716 0x1e3400480310f76 0x6c00281c9001a)) (q (w 0x1f1412e863c802b 0x143ba80090f42 0x21400887c1077a 0x9c27a8ba48037) (w 0x173c31985af0f6e 0x1ee400a80070036 0x7601887bb0016 0x1ed44f184010119))) (q (q (w 0x7600a826f003a 0x26dc14c818f04f5 0x2d14340891514b2 0x1adc13f809f07a2) (w 0x12a456d867b0e6a 0x1ccc3bf87b5077a 0x1f0400a80050eea 0x240c39c86d30022)) (q (w 0x243d0801d0f8e 0x1e34042800b0f72 0xd643dd401f801a 0x1ed400f87b700ee) (w 0x1ccc00087c50efe 0x1e8400e87c71206 0x54006878d0012 0x443e080050eea)))) (q (q (q (w 0x16ba00ec00b0f72 0x7bc25d852917a2 0x291435c838b0dfa 0xc43dd802b0036) (w 0x243d0824d0f8e 0x20c00280070eea 0x743a0800d0f1a 0x2141de800b0f72)) (q (w 0x29a003c0110f82 0x119414c829b002e 0x20c4ae8aff00be 0x1f1400086b48023) (w 0xc43dd85cf148a 0x1edc3d8824d0f8e 0x20c00387b50022 0x1ee400e82210e82))) (q (q (w 0x2c00a816b0eea 0x214002800d0f1a 0x3104002c0090f42 0x69c16a8182800f) (w 0x2e17d8b7a8013 0x702006c0050f85 0x2f5c3e140118bb2 0x1b040b24015800a)) (q (w 0x17b40da8b30802f 0xc8c00b401b8ca6 0x1ee43da83d9161a 0xc43dd800d0f1a) (w 0x132c02840178902 0x7412980bc803b 0x19b43888007086e 0xf641e5878d0d82))))) (q (q (q (q (w 0x5c24080310f76 0x1ee400882c1090a 0x1e00287c30902 0x152c00385d90b99) (w 0x4616b87b8800f 0x287412082550115 0xe942a48c01005a 0x17b40af8977098a)) (q (w 0x183442686290de6 0x218c41f86850a1a 0x1c4438b870f1172 0x2c542c582a1053e) (w 0x135c1ef83e1046e 0x100c3de825d0f8a 0x16ec52787a10022 0x318a00bc0310f76))) (q (q (w 0x1f1400b8b1516a6 0x1c01887bd04ba 0x1c3de40178aba 0x275415385a8800f) (w 0x1c4446388b917c6 0x9d43e2825d0b16 0x1c00b80310f76 0xe9450e8548803f)) (q (w 0x2a640af8977098a 0x1b04431883f0de6 0x1c5c387860d0c22 0xa94151850d0e22) (w 0x285445e89a30b1a 0xc43dd85bb0f1a 0x97400f8219000a 0x157400b80070f8a)))) (q (q (q (w 0x1343e1803109ae 0x10645a04007800a 0x162a00bc3fb07fe 0x18ba00fc477029a) (w 0x13cc00181e90bca 0x30f41ba832d160a 0x153c23b8489000e 0x160a012c0051566)) (q (w 0x13cc45781e90bca 0xc1978b05195e 0x2acc2a78477000e 0x1e82015c0050912) (w 0xb600381ff0fca 0xb427a8b4d0eb1 0x1b2016c00703fe 0x1c5c43184c502aa))) (q (q (w 0x1437882090636 0xc00286f11966 0x4e434a402f800a 0xac196802d005e) (w 0xbe01284771566 0x4bc1a381f10309 0x153c18a8bdf09da 0xb4001802f0412)) (q (w 0x11dc012802b065a 0x14559848d0912 0x144c5df85b6804b 0xb62a78b048057) (w 0x110a012c0250019 0x142f2402f800a 0xf600285e8806f 0x1b7a01fc0051495))))))))) (q (q (q (q (q (q (q (q (w 0x140014041800a 0x10e00283528007 0xda002c0051899 0x7a42be803108ee) (w 0x2acc2a784ed0006 0x7c64e8016808b 0x114513800d09ea 0xde01b862e802f)) (q (w 0x7fc10482e318dd 0x11dc13a8ab3187a 0x153c00b81a50062 0x5e00b821b1566) (w 0x11427a801f0019 0x7c1868036803f 0xbe427981e90006 0x11dc018801706ea))) (q (q (w 0x94559854f0912 0x7e1b7802c802f 0x8241e686f10085 0x24e40ff802b17be) (w 0x97c2468489062a 0x2acc2a780170a26 0x7c001803108ee 0x13b200fcab3002e)) (q (w 0x5c289801f03e2 0x1e8200bcab30a9e 0x13ca00bc0170cca 0x7cc0fc86f105ee) (w 0x24c21089e70c1e 0x198c1d68038803f 0x132c0d7801900de 0xc6c4d48144804b)))) (q (q (q (w 0x132c00e835b006a 0x98c087401d8032 0x962658019004a 0x2242a285470c55) (w 0xc8c38788f5106e 0x10c40b1402b8b16 0x1f1c01587b5004a 0x3f452182370492)) (q (w 0x96002825b0e82 0x12ec0aa85291165 0x1eec2e88be507b2 0x1d0412480250062) (w 0x1eda012c00504b6 0x1ee455c801d0862 0x2dfa00ec3c5107a 0x290c00c81870312))) (q (q (w 0x1dd412d87410492 0x140008170805b 0x942c587110f8a 0x96c3a082630f72) (w 0x9652180050eea 0x1f1c01882d70f75 0x98c3dc80251366 0xe43ba825b0e82)) (q (w 0xb4521800502ce 0x5142188150804b 0x642c58249006a 0x96c3a082630f72) (w 0x943ba8a43000a 0x26cc52283a6804b 0x742c5870f11ea 0x1ec04780390f72))))) (q (q (q (q (w 0x9240168167004a 0x1dd412d874104c6 0x47a00eca43000a 0x963de87b7004e) (w 0x150c0128431017d 0x233445088f50da6 0x162c388870f0e32 0xc26587bb0f82)) (q (w 0x1413187b9003a 0x1dd412d87411486 0x14cc08089b68007 0x23c456d88eb0a6a) (w 0x1c5c43187b913ee 0x1ef42c587190da6 0x1eec0188172803b 0x1d040028995004e))) (q (q (w 0x258400e870f1132 0x162c38c86d304b6 0xc3da87bd0f82 0x10444bc40258eea) (w 0x9418d833f001e 0x1a6452188eb0232 0x162c38c86d30e2e 0x1f0400e87bd077a)) (q (w 0x96c3a080030f6a 0x2c12007c0050eea 0x7663e85bd0a52 0x1f1c012c5d10319) (w 0x1e8400087c5003a 0xeb41988219003b 0x22643888005065e 0x1dd4001858b0e1e)))) (q (q (q (w 0x15d4316402d801e 0xf7401881e50f8e 0x27dc37f89190f76 0x96c00282370646) (w 0x23d444c871710c6 0xc3da858b0e1e 0x15140b740358eea 0x1bfc47880350f76)) (q (w 0x1c3c47a871710c6 0xe00187b50b16 0x1eec24f80270895 0x5c63e87c6804f) (w 0x741af80270062 0xc3dc89950432 0x1afc44c800f005a 0x142c587110e1e))) (q (q (w 0xe3ba825b0e82 0xc43dd83d90c0d 0x1c3c50687c7001f 0x10843dc87bf0b16) (w 0xc3ba825b0e82 0x20ec4cc4017800a 0x5e00b831b0f7e 0x103a00eca751395)) (q (w 0x1f1403d80290d6a 0xb741e783d9048e 0x743e380310f76 0x59c12482190f42) (w 0x1f0400b801f0f72 0x1dd412d87410006 0xf2200bc0051486 0x10a402440278ba2)))))) (q (q (q (q (q (w 0xb62ef82ba8053 0x1eea018c36f0f75 0x12243dd403586ea 0x10e06887ba806f) (w 0x1eea022c0cf0f75 0x11543dd404781a6 0x12e22284968093 0xdea026c44506ed)) (q (w 0x111404e4051888a 0xf644d083a680a7 0xc6c21087b9149e 0x1dd412d87410f82) (w 0x28ca02bc0050006 0x743e3405d8656 0xc02b8017091e 0xd9c3d287b8802f))) (q (q (w 0x27da00ec31b0842 0x23940f280d50aea 0x218c44c800f0f8e 0x162c38b870f0d32) (w 0xb2007c55d0942 0xfc0074057885a 0x96c3a08017003a 0xc0028a430eea)) (q (w 0xf2c02e8332801f 0x132c00c8367086e 0x5c201800f0f6a 0x290c3ba825b0e82) (w 0xb044a5400f8006 0x1efc240803b0f8e 0x1ee400f809313ce 0x1d0400b801d001e)))) (q (q (q (w 0xc0028a4304b6 0x32444fe400f8eea 0x5e20c80650a36 0x2f34032851b0b6d) (w 0x6609f8419043e 0x112c0ca83df0041 0x2a64308401d89c2 0x13640ca80aa803f)) (q (w 0x8635f867b0502 0x8422484470039 0x184a00ec6bf0a06 0x860ca814302be) (w 0xde11180370071 0x250a01cc4f51275 0x13aa01dc58b112e 0x6a4023403f806a))) (q (q (w 0x19201fc045007e 0x1064520807f062a 0x11e24a89fd0926 0x200a02ec4690969) (w 0x12bc1fd405f83b2 0x19e299889280c3 0x2412035c58b0019 0x342dd806d84fe)) (q (w 0x44190406f8426 0x1bc00a8bf50f8e 0xf42d9406f801a 0x1ee18882b280ef) (w 0xf203ec02f07f5 0x2e242d980838a3e 0x8440374085855e 0x21e20c80a280df))))) (q (q (q (q (w 0x16dc5668b410bf5 0x1ce039807a8113 0xfdc03a84170105 0x30ca03dc04107fe) (w 0x12d417d807b0bbe 0x1c4438788cd1132 0x16cc2db84f50b1a 0x1ee006806f0f8e)) (q (w 0x164c38788990221 0x266419b80c88107 0x17c40187cf100a 0x1ed40a087c080bf) (w 0x1c5c431805f0f7e 0x3403784f50b26 0x1ec2db8bf316d6 0x2b3403a806080bf))) (q (q (w 0x16dc1da8513007a 0x14c07d406180be 0x1f44fe80330256 0x2b3403a80890426) (w 0x1c42019cb6b0642 0x3403785930016 0x2fd402085b709ea 0x184019806116d6)) (q (w 0x14ac01d400b80be 0x1ed43df87c108d2 0x1bc53480828067 0x147c2db403b801a) (w 0xee03a803b00ee 0xec020c2d307fd 0x164190403b8016 0x14e3c687b311ea)))) (q (q (q (w 0x1b0201dc03b001a 0x84401d405f8652 0x2a01dc00b010e 0x1dac01d40418082) (w 0x1d4020400b8016 0x162005c00b159a 0x1e342c9870f11ea 0xadc15a80288077)) (q (w 0xabc13f8a648053 0x106037800d0016 0x2b1420b87070b25 0x2cec1da83990052) (w 0xadc006806f0ba6 0x1045f9800b15ee 0x16601987bc8053 0x3402c813f00a5))) (q (q (w 0x1045f9800b15ee 0x6cc2b340538052 0x30400d860d042e 0x9f409981df018a) (w 0x1e841de823b04f6 0x1e343e087b50f7a 0x233426b832106fa 0x1c5c37e87110cf6)) (q (w 0x6e2c9870f107e 0x1594284884d00a9 0x213202cc37d07d2 0x76c02a855f1082) (w 0x1c44466837d00b2 0x164c38b88630dfa 0x4744754055877a 0x1ed43d082c500aa))))))) (q (q (q (q (q (q (w 0x1ef43a087c10f1a 0x164c38c86d30036 0xabc14b800d00de 0x14c014804117e6) (w 0xea00dc00b15ee 0x104190801b027e 0x2c57b800d00de 0x2c343dc401b8422)) (q (w 0x2a84481802a8053 0x1ed42c9870f1132 0x1bc3e387a10f72 0x2fd4039809f055e) (w 0x2c57b800d0036 0x296450e81bc8057 0x23ac081831f136e 0xf6450b83bd14ae))) (q (q (w 0x1ed43e087bd0f1a 0xdf415787a10f72 0x1c4435f8321013e 0x23d441f87170dfa) (w 0x164c38c86d30e1e 0xac5f98bf51822 0x2c57b801b00e6 0x2e108800d00de)) (q (w 0x2c3e3800511a9 0x20fc06c401b801a 0x142c7870f1132 0xb2015c27f0016) (w 0xac006402d882e 0x6e00d8bc7005a 0xae00580050105 0x10b4016c21f01fd)))) (q (q (q (w 0x2264015801b1462 0x2c002858d0e1e 0x12f4278402b8f8e 0xae015800c8077) (w 0x6e01580570035 0x14292839b17f5 0x2c3ba8b3b069e 0x1600d8b6b052e)) (q (w 0x146407c89370bdd 0x2cec27a8b6b000a 0x2eda002c00d0036 0x2dac4f0851d13d2) (w 0x145e3800b1676 0x222438740058036 0x25c1ff401b8b16 0x32015c0f901e6))) (q (q (w 0x3c46a401b8036 0x106006800b0f8e 0xffc4df89e11275 0xe425a40538036) (w 0x163c38888cd0036 0x2c007805305f6 0xf3c09b4039801a 0x2dac10c834f1676)) (q (w 0x2c0028039004e 0x2c0018c82800b 0x343e38027800a 0xfc021854c8073) (w 0x12c0188049007f 0xe428985b7179a 0x32018c041000a 0x62c4714043804e))))) (q (q (q (q (w 0x2bc05888510ade 0xec1ff83f7005e 0xae44fa81c7039e 0x2a9428985b70056) (w 0xc402080050016 0x2af4113402f8072 0x163c388866102ae 0x1400580030eea)) (q (w 0x10c289802f0062 0xbe3e3800d0082 0x163c387889900c5 0x10c0a5803d0a26) (w 0x3400580050006 0x3403680318f8e 0x16dc01582b88073 0x14a40bf8a830a26))) (q (q (w 0x7fc46782c102ce 0x9c01b87a1120a 0x163c38788990072 0x14001802f0062) (w 0x2552013c00d0016 0x55c3628bc10a22 0x135c54181470aba 0x22643698a911902)) (q (w 0x1c3c38c88cd0cc2 0x1dd43da806b0e22 0x142d180030f7a 0x3401380310016) (w 0x50c2f840278f8e 0x181c1138a8b07ba 0x23943d087b914da 0x2a0c28985b7052e)))) (q (q (q (w 0x22643ba8c7d0b82 0x1c4433080310e1e 0x2c00280030b1e 0xc343788a308057) (w 0xc018889b0152 0x9c015800b000a 0x24f2013c7c7001a 0xc414402b8a0e)) (q (w 0xc841ec800b000a 0x50c446402f804e 0x3401787b88063 0x2a6402d8b36805f) (w 0xde1f0861d1412 0x26d2016c41d0059 0x46c475403988ba 0x33401c884d105e))) (q (q (w 0xac3a082190f1a 0xef40338543005a 0x1ed43de87c10066 0x218c01787750642) (w 0x233438c86d30e2e 0x14001858d0e22 0xb60138bc90016 0x2d34186832d0959)) (q (w 0x4fc249832100a2 0x9c017802d0032 0x257c2794019801a 0x13420c813b009e) (w 0xb62498321027e 0x134032851b008d 0x4fc20c8493005a 0xcd4048402d8642)))))) (q (q (q (q (q (w 0x1f04019846900ba 0x2a24161402f8f7e 0x13f400e403987c2 0xa5c01c853d064a) (w 0x14fc01785d10b66 0x1ef41f187bf0042 0x1afc33d871b0f1a 0x1b041908a950a06)) (q (w 0x1c5c43186fd0f42 0x1c4446686611782 0x9c3ba80190b1a 0x7600580050006) (w 0xdc30e80eb1531 0x23ac01580670206 0x1f0401680cd0f6a 0x2f0400e800713d2))) (q (q (w 0x1b04431883f0da6 0x1c644668661152a 0x4438887170e1e 0xf8c3de878d0b1a) (w 0x6401387750642 0x7600580050006 0x5e10d807f002d 0x174425833502ed)) (q (w 0x1bf43df803308d2 0x1842010c7c110c6 0x2a64533865707fa 0x3ac08d8036805b) (w 0xac033802d02ba 0x135c00b87b511d6 0x1b4c3e08bc10042 0x140c54a86c110c6)))) (q (q (q (w 0x2334330867b0d7e 0x1c4438b8719004a 0x1e843de858d0022 0x1dd419083e3003a) (w 0x140018019004e 0x1edc002c00d0016 0xf4403487b88017 0x164c38886c107a6)) (q (w 0x6c0058a69001e 0x5e0428011801a 0x20a00cc2af0b61 0xb9400b801b8006) (w 0x6400d40178022 0x5e008803d002e 0x664178ac9149d 0x21dc5508539032a))) (q (q (w 0x1c4438785031132 0x1f043d0809b0b16 0x1edc3de8ac30f7e 0x1400880170f8e) (w 0xc4674017801a 0xf43e38a75076a 0x5e00680170022 0x6e0068c750f8d)) (q (w 0x5c03685131711 0xd0400c40178036 0x1c3c44c871111ca 0xb3416780198b1e) (w 0x1edc3c687750b82 0xc2c7870f1132 0x1f1c0028011002e 0xc00c8774802f))))) (q (q (q (q (w 0x226455083bb0422 0x1f1c3d0858b0e1e 0x1400b82190f6e 0x293a001c00d0022) (w 0xc190800b07a6 0x163e28003801a 0x28ac3068aad149d 0x22e435188cd0af6)) (q (w 0x1c441a0858b0e22 0x289c01f400b8b26 0xc240184011808a 0x8c306868f0bda) (w 0x22f40768884802f 0xf7400b4019854a 0x4244fb401787b6 0x96c009401b920a))) (q (q (w 0xcf454980190c12 0x131400d83a30c32 0xc8c52783db07ba 0x1c4445c86a30d32) (w 0x1c3c44c81e311ca 0x4e2c5871710c6 0x2a00cc58100d1 0x1edc3ba8005001e)) (q (w 0x5c527400b801a 0x52451287b90026 0x1a8c25083e30eb6 0x4e348855d1172) (w 0x6407389ed109d 0x22e435180010f42 0x1c5c431800b0026 0x1634388870f1132)))) (q (q (q (w 0x1f1c00287751616 0x1a4453985c08027 0x5e45c86c711ca 0x1c4400b82a10819) (w 0x5e2c6870f1132 0x143c2d381bf096d 0x1e3400489e68033 0xe8c07e89ed0a9a)) (q (w 0x31c2c087bf0f72 0x5c3ba87a103a2 0x22e400c84a107c6 0x218c4728711119a) (w 0x163438788990e2e 0x12401a8b4c8013 0x7443d087bf0022 0xf8c00487750002))) (q (q (w 0x1f1c2c687110942 0x2600280130016 0x50c077801f0251 0x1b0432785a70616) (w 0x1a8c46685050e26 0x462c687111172 0xb9c0088b0b1031 0x2c1f180050012)) (q (w 0x1fd2004c0030942 0x12040018321161a 0xa419040138012 0x6c05b81c48037) (w 0x1c2ec8013128e 0x443e040098012 0x12843ba8009000a 0x268a004c00b07c6)))))))) (q (q (q (q (q (w 0x1e82009c50d08d6 0x39c4f68001109e 0x1c3c44c871710c6 0x1c4445c88cd0032) (w 0x288c3de401b8b1a 0x6c2c687111172 0x1f1c3ba80030f8a 0x744401401b8012)) (q (w 0x7645c89470d0a 0xf8c2c687110f8a 0x1dd419080090016 0x7e001801b000e) (w 0x8ec09a81e70335 0x2a640a1815f12ee 0x196410c86c10f36 0xde465586110c2a))) (q (q (w 0x1c5c431845b0026 0x64000870f107e 0x1c4445c8581119a 0x135c3ba83210b1a) (w 0x400888048003 0xc8400583e3003a 0x1634388801b0eea 0xc3e28009003e)) (q (w 0xe00182688003 0x22e44708aa101cd 0x169422f87de8013 0x3c000400b8d0a) (w 0x4f42c54001801a 0x143d087c70f7a 0x5c3e3400f80d2 0x2b52007c7a1001e)))) (q (q (q (w 0x3c00240118a0a 0x4a403c8606801f 0x6438789a30b4e 0x163438888cd1172) (w 0xa0409984c48027 0x294303840503c2 0x3a43de8c110e82 0xa8445e80ed01c6)) (q (w 0x2a8441780e70caa 0x2400984fb0f72 0x19ec00787a1002e 0x6438c86310d22) (w 0x78c38888cd1172 0x226438b886311ca 0x26000858d0e1e 0x2a84073846f0f6d))) (q (q (w 0x226400c80090f42 0x1c3c46688b910c6 0x1f1c2c687110e2e 0x1c44d14009800a) (w 0x3e0048321128e 0x123a009cc110001 0x5e2ec83cb07ca 0xc8200cc2110001)) (q (w 0x1204388800900be 0x16340048007001e 0x9145cb400f800a 0x163438888b90037) (w 0x22e40388b96803b 0x24190858d0e22 0x1f0200fc005001e 0x105c0084021801e))))) (q (q (w 0xefc04087b88023 0x218c37e850507d6 0x4438788f50e2e 0x1c443a088cd0642) (w 0x843d0850b0c1a 0x118c230801f0026 0x163438888b9172e 0x460048321001e)) (w 0x3c004801d0641 0x4c0050022 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,180),(1,14227841115),(2,124),(3,17114734827),(4,12483239992),(5,14020534418892412256347),(6,120),(9,15101239449),(10,12215058489),(11,1148550411231764649),(12,183),(13,1711499814024224859),(54,1144016572148342905),(213,1711491012092592219),(297,100066833408057),(400,2089050),(949,117111478722713),(1116,3416445),(1126,3416421),(1155,3407993),(1156,3121273),(1165,195720318197833),(1187,15704498285),(1544,123709353795737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x1eda001c0030b49 0x251c46687b51236 0x1b43e3400f920e 0x242400540118032) (w 0xc82005c76b0642 0x1c4445c80110036 0x24240d540198b16 0xc8400289470037)) (q (w 0x4400380170022 0x140058010802f 0x2424001400b8002 0x1f04282800b0026) (w 0x140088321002e 0x4400d83208007 0x251c005cc11000a 0x1c0078001000a))) (q (q (w 0xe00180050022 0xc3e085050015 0xc00c8001000a 0x8441294003800a) (w 0xe00080090006 0x2400182110029 0x3400082130002 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h89 h96 h105 h110 h111 h114 h115 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R u89 Z1216 89)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u51 := (R (R (R Z4096 u32 32) u96 96) u115 115)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4138,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1184 u8 8) u32 32),(R (R Z2169 u110 110) u122 122),Z3335⟩,⟨Z481,(R (R Z1453 u25 25) u61 61),(R u111 Z2414 111),Z3602⟩,⟨(R u7 Z691 7),(R u50 Z1701 50),Z2761,Z3833⟩,⟨Z998,(R u6 Z1912 6),Z2909,Z4058⟩⟩,⟨⟨(R u6 Z262 6),(R u121 (R u89 Z1261 89) 121),Z2256,Z3390⟩,⟨Z528,Z1491,Z2435,Z3689⟩,⟨Z766,(R u51 Z1752 51),(R Z2800 u114 114),Z3873⟩,⟨Z1037,(R u7 Z1968 7),(R Z3103 u123 123),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z377 1),(R (R Z1348 u25 25) u59 59),Z2272,Z3479⟩,⟨Z590,Z1534,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3735⟩,⟨(R u50 Z849 50),(R (R Z1825 u44 44) u52 52),Z2820,(R (R Z4019 u32 32) u96 96)⟩,⟨(R u6 Z1076 6),(R Z2034 u8 8),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R (R Z4098 u32 32) u96 96)⟩⟩,⟨⟨Z440,Z1405,Z2337,Z3564⟩,⟨(R u6 Z641 6),(R Z1581 u96 96),(R (R Z2726 u49 49) u61 61),Z3783⟩,⟨(R u51 Z916 51),Z1860,(R (R Z2880 u52 52) u64 64),Z4038⟩,⟨(R u7 Z1124 7),(R u57 Z2083 57),Z3307,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4145,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1196,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3351⟩,⟨(R Z495 u3 3),(R u89 Z1460 89),(R u111 Z2419 111),Z3620⟩,⟨(R u7 Z703 7),(R Z1715 u2 2),(R u50 Z2766 50),Z3840⟩,⟨Z1002,(R u6 Z1921 6),Z3052,Z4062⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1292 u25 25) u58 58),Z2260,Z3422⟩,⟨(R Z552 u44 44),(R Z1505 u32 32),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3708⟩,⟨(R (R Z789 u72 72) u96 96),(R Z1768 u3 3),Z2806,Z3877⟩,⟨Z1048,(R u71 Z1997 71),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4082⟩⟩,⟨⟨(R u65 Z396 65),Z1375,Z2294,Z3500⟩,⟨(R Z602 u5 5),Z1549,Z2691,Z3749⟩,⟨(R u50 Z860 50),Z1834,Z2830,Z4023⟩,⟨(R u70 Z1093 70),Z2049,(R u111 Z3247 111),Z4102⟩⟩,⟨⟨Z453,Z1415,Z2342,Z3570⟩,⟨(R u6 Z648 6),(R Z1585 u96 96),Z2742,Z3789⟩,⟨(R (R Z950 u67 67) u115 115),(R Z1875 u5 5),Z2886,Z4044⟩,⟨(R u71 Z1139 71),Z2126,(R Z3315 u96 96),Z4122⟩⟩⟩,⟨⟨⟨⟨Z161,Z4160,Z161,Z161⟩,(R u121 (R u89 Z1246 89) 121),(R u111 Z2201 111),Z3375⟩,⟨Z507,Z1468,(R u111 Z2424 111),Z3644⟩,⟨(R u71 Z726 71),Z1730,Z2777,Z3859⟩,⟨Z1013,(R u70 Z1935 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4066⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u89 Z1298 89),Z2264,Z3437⟩,⟨Z569,Z1516,Z2481,Z3715⟩,⟨(R u1 Z798 1),(R (R Z1797 u67 67) u115 115),(R u51 Z2811 51),Z3881⟩,⟨Z1057,(R u111 (R u71 Z2004 71) 111),(R (R Z3206 u122 122) u125 125),Z4088⟩⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z1383,(R (R Z2302 u47 47) u61 61),Z3515⟩,⟨Z622,(R Z1555 u32 32),(R (R Z2695 u114 114) u115 115),Z3760⟩,⟨(R (R Z895 u66 66) u114 114),Z1839,Z2840,Z4030⟩,⟨(R u70 Z1102 70),(R u57 Z2067 57),Z3292,Z4108⟩⟩,⟨⟨Z460,(R Z1422 u96 96),Z2351,Z3577⟩,⟨(R u70 Z664 70),(R u1 Z1649 1),(R (R Z2751 u113 113) u125 125),Z3811⟩,⟨Z962,Z1890,Z2896,Z4048⟩,⟨(R u71 Z1148 71),(R (R Z2141 u44 44) u58 58),Z3319,Z4128⟩⟩⟩,⟨⟨⟨⟨Z187,Z4164,Z187,Z187⟩,(R u121 (R u89 Z1255 89) 121),Z2251,Z3382⟩,⟨(R Z521 u67 67),Z1486,(R u111 Z2430 111),Z3656⟩,⟨Z739,(R (R Z1745 u66 66) u114 114),Z2787,Z3863⟩,⟨(R Z1027 u5 5),(R u70 Z1947 70),(R (R Z3099 u122 122) u123 123),Z4072⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1330,Z2268,Z3446⟩,⟨Z578,(R Z1528 u96 96),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3721⟩,⟨(R u89 (R u65 Z826 65) 89),Z1803,Z2815,Z3885⟩,⟨(R u6 Z1069 6),Z2022,(R (R Z3210 u110 110) u122 122),(R (R Z4092 u32 32) u96 96)⟩⟩,⟨⟨Z431,Z1390,Z2331,Z3524⟩,⟨(R Z632 u69 69),Z1575,Z2710,Z3776⟩,⟨(R u51 Z905 51),Z1847,(R Z2855 u115 115),Z4034⟩,⟨(R u7 Z1113 7),(R u57 Z2076 57),Z3298,Z4112⟩⟩,⟨⟨(R Z472 u66 66),Z1431,(R u111 Z2410 111),Z3589⟩,⟨(R u70 Z676 70),(R (R Z1687 u105 105) u113 113),Z2755,Z3827⟩,⟨(R Z976 u52 52),(R Z1901 u69 69),Z2903,Z4052⟩,⟨(R u71 Z1156 71),(R (R Z2165 u105 105) u110 110),Z3327,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4142,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1187 u8 8) u32 32),Z2170,Z3337⟩,⟨Z484,(R (R Z1454 u25 25) u61 61),(R u111 Z2415 111),Z3603⟩,⟨(R u7 Z694 7),(R u50 Z1705 50),Z2762,Z3835⟩,⟨Z999,(R u6 Z1915 6),Z2910,Z4059⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u89 Z1263 89),Z2257,Z3413⟩,⟨Z538,Z1499,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3690⟩,⟨Z772,(R u51 Z1754 51),(R Z2801 u114 114),Z3874⟩,⟨Z1039,(R u7 Z1971 7),Z3158,Z4078⟩⟩,⟨⟨(R u1 Z379 1),(R u89 Z1351 89),Z2274,Z3486⟩,⟨Z596,Z1545,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3737⟩,⟨(R u50 Z854 50),Z1828,Z2821,Z4020⟩,⟨(R u6 Z1077 6),(R Z2035 u8 8),(R (R (R Z3236 u47 47) u59 59) u64 64),(R (R Z4099 u32 32) u96 96)⟩⟩,⟨⟨(R Z442 u2 2),Z1409,Z2339,Z3566⟩,⟨(R u6 Z642 6),(R Z1582 u96 96),Z2729,Z3784⟩,⟨(R Z919 u3 3),Z1866,(R (R Z2881 u52 52) u64 64),Z4039⟩,⟨(R u7 Z1127 7),Z2117,(R Z3312 u96 96),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4146,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1202,(R (R Z2194 u44 44) u59 59),Z3353⟩,⟨(R Z496 u3 3),Z1462,(R u111 Z2420 111),Z3632⟩,⟨(R u71 Z717 71),Z1720,Z2768,Z3841⟩,⟨Z1003,(R u6 Z1923 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4063⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1293 u25 25) u58 58),Z2261,Z3425⟩,⟨Z556,Z1512,(R (R Z2461 u44 44) u64 64),Z3710⟩,⟨(R (R Z790 u72 72) u96 96),Z1773,(R u51 Z2807 51),Z3878⟩,⟨(R Z1051 u69 69),(R u111 (R u71 Z1999 71) 111),(R (R Z3183 u58 58) u61 61),Z4085⟩⟩,⟨⟨(R u65 Z399 65),Z1377,(R (R Z2297 u47 47) u61 61),Z3509⟩,⟨Z609,Z1550,Z2692,Z3756⟩,⟨(R u50 Z863 50),Z1835,Z2834,Z4024⟩,⟨(R u70 Z1095 70),Z2054,(R u111 Z3257 111),Z4103⟩⟩,⟨⟨Z454,Z1416,Z2343,Z3572⟩,⟨(R u6 Z650 6),Z1640,(R (R Z2747 u113 113) u125 125),Z3792⟩,⟨Z951,Z1883,Z2887,Z4045⟩,⟨(R u71 Z1142 71),Z2135,(R Z3316 u96 96),Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4161,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u121 (R u89 Z1249 89) 121),(R u111 Z2203 111),Z3376⟩,⟨Z510,(R u89 Z1471 89),(R u111 Z2425 111),Z3651⟩,⟨(R u111 (R u71 Z727 71) 111),(R (R Z1742 u66 66) u114 114),Z2781,Z3860⟩,⟨Z1019,(R u70 Z1938 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4067⟩⟩,⟨⟨(R u71 Z311 71),Z1312,Z2265,Z3439⟩,⟨Z574,Z1517,(R Z2487 u110 110),Z3716⟩,⟨(R u1 Z804 1),(R (R Z1798 u67 67) u115 115),(R u51 Z2812 51),Z3882⟩,⟨(R u6 Z1060 6),Z2011,(R (R (R Z3207 u110 110) u122 122) u125 125),Z4089⟩⟩,⟨⟨Z421,Z1384,(R u111 Z2317 111),Z3517⟩,⟨Z625,(R Z1558 u32 32),(R (R Z2696 u114 114) u115 115),Z3762⟩,⟨(R (R Z896 u66 66) u114 114),Z1840,Z2841,Z4031⟩,⟨(R u70 Z1103 70),(R u57 Z2070 57),Z3293,Z4109⟩⟩,⟨⟨Z463,(R Z1424 u96 96),Z2353,Z3578⟩,⟨(R u70 Z667 70),(R u65 Z1670 65),(R (R Z2752 u113 113) u125 125),Z3818⟩,⟨Z968,Z1892,Z2897,Z4049⟩,⟨(R u71 Z1150 71),(R (R Z2143 u44 44) u58 58),Z3320,Z4129⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4165,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u121 (R u89 Z1257 89) 121),Z2252,Z3384⟩,⟨(R Z522 u67 67),Z1487,(R u111 Z2431 111),Z3661⟩,⟨Z746,Z1746,Z2788,Z3864⟩,⟨(R Z1028 u5 5),(R u70 Z1950 70),(R (R Z3100 u122 122) u123 123),Z4073⟩⟩,⟨⟨Z368,(R (R Z1344 u25 25) u59 59),Z2269,Z3469⟩,⟨Z579,(R Z1529 u96 96),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3722⟩,⟨(R u89 (R u65 Z835 65) 89),(R (R Z1820 u44 44) u52 52),(R u51 Z2817 51),Z3886⟩,⟨(R u6 Z1071 6),Z2025,Z3211,(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z433,Z1391,Z2332,Z3545⟩,⟨Z633,Z1576,(R (R Z2721 u49 49) u61 61),Z3778⟩,⟨(R u51 Z907 51),Z1850,(R Z2857 u115 115),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u7 Z1116 7),(R u57 Z2078 57),Z3301,Z4113⟩⟩,⟨⟨Z474,(R (R Z1450 u25 25) u61 61),(R u111 Z2411 111),Z3591⟩,⟨(R Z682 u110 110),Z1693,(R u50 Z2758 50),Z3828⟩,⟨(R Z977 u52 52),(R Z1902 u69 69),Z2906,Z4053⟩,⟨Z1158,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3328,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4143,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1190,Z2185,Z3339⟩,⟨Z490,(R u89 Z1455 89),(R u111 Z2416 111),Z3610⟩,⟨(R u7 Z697 7),(R u50 Z1707 50),(R u50 Z2764 50),Z3837⟩,⟨Z1000,(R u6 Z1918 6),Z2911,Z4060⟩⟩,⟨⟨(R u70 Z277 70),Z1269,Z2258,Z3415⟩,⟨(R Z550 u44 44),Z1500,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3696⟩,⟨Z778,(R u51 Z1760 51),(R Z2802 u114 114),Z3875⟩,⟨Z1043,(R u7 Z1977 7),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4079⟩⟩,⟨⟨(R u1 Z383 1),(R u89 Z1362 89),Z2276,Z3488⟩,⟨Z599,Z1546,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3739⟩,⟨Z856,Z1829,(R u51 Z2823 51),Z4021⟩,⟨(R u70 Z1089 70),Z2043,(R (R (R Z3237 u47 47) u59 59) u61 61),(R (R Z4100 u32 32) u96 96)⟩⟩,⟨⟨(R Z443 u2 2),Z1410,Z2340,Z3568⟩,⟨(R u6 Z644 6),(R Z1583 u96 96),Z2730,Z3786⟩,⟨Z925,Z1869,(R (R Z2884 u52 52) u64 64),Z4040⟩,⟨(R u7 Z1129 7),Z2122,(R Z3313 u96 96),Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4158,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1210 u72 72) u96 96),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3372⟩,⟨Z504,(R u89 Z1465 89),(R u111 Z2421 111),Z3635⟩,⟨(R u71 Z720 71),Z1721,(R u50 Z2770 50),Z3854⟩,⟨Z1004,(R u6 Z1924 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R Z4064 u32 32) u96 96)⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1294 u25 25) u58 58),Z2262,Z3427⟩,⟨Z565,Z1513,(R u111 Z2466 111),Z3712⟩,⟨Z792,Z1774,Z2808,Z3879⟩,⟨(R Z1053 u69 69),(R u111 (R u71 Z2002 71) 111),Z3199,Z4086⟩⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z1378,(R (R Z2299 u47 47) u61 61),Z3510⟩,⟨Z613,Z1552,Z2693,Z3758⟩,⟨(R Z866 u2 2),Z1837,Z2835,Z4027⟩,⟨(R u70 Z1097 70),(R Z2059 u72 72),(R (R Z3259 u123 123) u125 125),Z4104⟩⟩,⟨⟨Z457,Z1417,Z2345,Z3574⟩,⟨(R u6 Z651 6),(R u1 Z1644 1),(R (R Z2748 u113 113) u125 125),Z3801⟩,⟨Z952,Z1884,Z2889,Z4046⟩,⟨(R u71 Z1144 71),(R (R Z2138 u44 44) u58 58),Z3317,Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4162,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u121 (R u89 Z1251 89) 121),(R (R Z2220 u105 105) u123 123),Z3378⟩,⟨Z516,(R Z1478 u125 125),(R u111 Z2427 111),Z3652⟩,⟨(R u111 (R u71 Z730 71) 111),(R (R Z1743 u66 66) u114 114),Z2782,Z3861⟩,⟨Z1022,(R u70 Z1941 70),Z3095,Z4068⟩⟩,⟨⟨(R u71 Z312 71),(R Z1321 u122 122),Z2266,Z3441⟩,⟨Z575,Z1525,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3718⟩,⟨(R (R Z814 u25 25) u49 49),Z1799,(R u51 Z2813 51),Z3883⟩,⟨(R u6 Z1063 6),Z2016,(R (R Z3208 u110 110) u125 125),(R (R Z4090 u32 32) u96 96)⟩⟩,⟨⟨Z424,Z1385,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3519⟩,⟨(R Z627 u69 69),Z1571,(R (R Z2697 u114 114) u115 115),Z3763⟩,⟨Z898,Z1841,Z2846,Z4032⟩,⟨Z1105,(R u57 Z2072 57),Z3295,Z4110⟩⟩,⟨⟨Z466,Z1428,Z2354,Z3579⟩,⟨(R u70 Z670 70),(R u65 Z1673 65),Z2753,Z3823⟩,⟨(R Z973 u52 52),Z1895,Z2900,(R (R Z4050 u32 32) u96 96)⟩,⟨(R u71 Z1152 71),Z2158,Z3321,Z4130⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4166,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u121 (R u89 Z1258 89) 121),Z2253,Z3385⟩,⟨(R Z526 u67 67),Z1488,(R u111 Z2432 111),Z3663⟩,⟨Z752,Z1748,Z2793,Z3866⟩,⟨Z1032,(R Z1952 u110 110),(R (R Z3101 u122 122) u123 123),Z4075⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1345 u25 25) u59 59),Z2270,Z3470⟩,⟨Z580,(R Z1530 u96 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3724⟩,⟨Z845,(R (R Z1823 u44 44) u52 52),(R u51 Z2818 51),Z4015⟩,⟨(R u6 Z1073 6),Z2028,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R (R Z4094 u32 32) u96 96)⟩⟩,⟨⟨Z434,(R Z1400 u32 32),Z2333,Z3546⟩,⟨(R u6 Z635 6),Z1578,(R (R Z2722 u49 49) u61 61),Z3780⟩,⟨(R u51 Z911 51),Z1851,Z2859,Z4036⟩,⟨(R u7 Z1120 7),(R u57 Z2080 57),Z3302,Z4114⟩⟩,⟨⟨Z477,(R (R Z1451 u25 25) u61 61),(R u111 Z2412 111),Z3596⟩,⟨Z686,(R u50 Z1696 50),(R u50 Z2759 50),Z3829⟩,⟨Z981,Z1905,Z2907,Z4054⟩,⟨Z1163,(R (R Z2167 u105 105) u122 122),Z3331,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4144,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1193,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3341⟩,⟨Z493,(R u89 Z1459 89),(R u111 Z2418 111),Z3613⟩,⟨(R u7 Z700 7),(R u50 Z1710 50),(R u50 Z2765 50),Z3839⟩,⟨Z1001,(R u6 Z1920 6),(R (R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59) u61 61),Z4061⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1291 u25 25) u58 58),Z2259,Z3417⟩,⟨(R Z551 u44 44),(R Z1502 u32 32),(R (R Z2459 u47 47) u64 64),Z3707⟩,⟨(R (R Z786 u72 72) u96 96),(R u51 Z1763 51),(R Z2805 u114 114),Z3876⟩,⟨Z1045,(R u111 (R u71 Z1993 71) 111),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4080⟩⟩,⟨⟨(R u1 Z386 1),(R Z1373 u123 123),Z2283,Z3496⟩,⟨(R Z601 u5 5),Z1547,Z2690,Z3746⟩,⟨(R u50 Z858 50),Z1832,(R u51 Z2824 51),Z4022⟩,⟨(R u70 Z1091 70),Z2048,(R u111 Z3245 111),(R (R Z4101 u32 32) u96 96)⟩⟩,⟨⟨Z451,Z1411,Z2341,Z3569⟩,⟨(R u6 Z647 6),(R Z1584 u96 96),Z2736,Z3787⟩,⟨Z929,(R Z1874 u5 5),(R (R Z2885 u52 52) u64 64),Z4043⟩,⟨(R u7 Z1130 7),Z2124,(R Z3314 u96 96),Z4121⟩⟩⟩,⟨⟨⟨⟨Z141,Z4159,Z141,Z141⟩,(R (R Z1213 u72 72) u96 96),(R (R Z2196 u47 47) u59 59),Z3373⟩,⟨Z506,(R u89 Z1466 89),(R u111 Z2422 111),Z3641⟩,⟨(R u111 (R u71 Z721 71) 111),Z1724,(R u50 Z2771 50),Z3858⟩,⟨Z1006,(R u6 Z1925 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4065⟩⟩,⟨⟨(R u7 Z296 7),(R Z1295 u58 58),Z2263,Z3434⟩,⟨Z568,Z1514,(R u111 Z2467 111),Z3713⟩,⟨(R u1 Z795 1),(R (R Z1795 u67 67) u115 115),Z2809,Z3880⟩,⟨(R Z1055 u69 69),(R u71 Z2003 71),(R (R (R Z3205 u110 110) u122 122) u125 125),Z4087⟩⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z1379,(R (R Z2300 u47 47) u61 61),Z3512⟩,⟨Z616,Z1553,(R (R Z2694 u114 114) u115 115),Z3759⟩,⟨Z872,Z1838,Z2836,Z4028⟩,⟨(R u70 Z1100 70),(R Z2060 u72 72),Z3291,Z4105⟩⟩,⟨⟨Z459,Z1421,Z2348,Z3575⟩,⟨(R u6 Z653 6),(R u1 Z1647 1),(R Z2750 u125 125),Z3803⟩,⟨Z956,Z1886,Z2890,Z4047⟩,⟨(R u71 Z1146 71),(R (R Z2140 u44 44) u58 58),Z3318,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4163,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u121 (R u89 Z1252 89) 121),Z2250,Z3380⟩,⟨Z519,Z1481,(R u111 Z2429 111),Z3654⟩,⟨(R u111 (R u71 Z732 71) 111),(R (R Z1744 u66 66) u114 114),Z2783,Z3862⟩,⟨(R Z1025 u5 5),(R u70 Z1944 70),Z3096,Z4069⟩⟩,⟨⟨(R u71 Z313 71),Z1322,Z2267,Z3445⟩,⟨Z577,Z1526,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3719⟩,⟨(R u65 Z824 65),Z1800,Z2814,Z3884⟩,⟨(R u6 Z1067 6),Z2019,(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R Z4091 u32 32) u96 96)⟩⟩,⟨⟨Z425,Z1389,Z2330,Z3521⟩,⟨(R Z628 u69 69),Z1573,Z2700,Z3775⟩,⟨(R u51 Z902 51),Z1844,Z2847,Z4033⟩,⟨Z1110,(R u57 Z2074 57),Z3296,Z4111⟩⟩,⟨⟨(R Z468 u66 66),Z1430,(R u111 Z2409 111),Z3581⟩,⟨(R u70 Z673 70),(R u65 Z1679 65),(R u50 Z2754 50),Z3826⟩,⟨(R Z975 u52 52),(R Z1900 u69 69),Z2902,Z4051⟩,⟨(R u71 Z1155 71),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3325,Z4131⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4167,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u121 (R u89 Z1260 89) 121),Z2255,Z3386⟩,⟨Z527,Z1490,(R u111 Z2433 111),Z3670⟩,⟨(R (R Z760 u8 8) u32 32),Z1751,Z2794,Z3868⟩,⟨Z1034,(R u7 Z1965 7),(R (R Z3102 u122 122) u123 123),Z4076⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1346 u25 25) u59 59),Z2271,Z3472⟩,⟨Z584,(R Z1533 u96 96),(R u51 Z2613 51),Z3733⟩,⟨Z847,(R (R Z1824 u44 44) u52 52),(R u51 Z2819 51),Z4018⟩,⟨(R u6 Z1074 6),(R Z2033 u8 8),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z4097 u32 32) u96 96)⟩⟩,⟨⟨Z437,Z1404,Z2335,Z3563⟩,⟨(R u6 Z638 6),Z1579,(R (R Z2725 u49 49) u61 61),Z3782⟩,⟨(R u51 Z913 51),Z1852,Z2863,Z4037⟩,⟨(R u7 Z1122 7),(R u57 Z2081 57),Z3304,Z4115⟩⟩,⟨⟨Z480,(R Z1452 u61 61),(R u111 Z2413 111),Z3598⟩,⟨(R u7 Z688 7),Z1698,(R u50 Z2760 50),Z3830⟩,⟨Z993,(R u6 Z1909 6),Z2908,Z4055⟩,⟨Z1170,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3333,Z4137⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
