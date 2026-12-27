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
private def s2438119 : Store4 := (node (node (node (node (node (lf 286739) (lf 29140480991253) (lf 69825498701855) (lf 3383707)) (node (lf 100066162565266) (lf 17114325179) (lf 1117020816129196200) (lf 123159932829786)) (node (lf 53328528777241) (lf 181424653688898) (lf 210015244501054) (lf 53328528777241)) (node (lf 163830319898658) (lf 1531274456545771540) (lf 3440955) (lf 163830319898658))) (node (node (lf 385055) (lf 105015642742935) (lf 1585320401457348688) (lf 139648178307096)) (node (lf 10404368998033204142098) (lf 12752126112) (lf 2089199) (lf 10404368998033204142098)) (node (lf 15235063971) (lf 1695823) (lf 3547567) (lf 15235063971)) (node (lf 4228243499) (lf 136904298930377) (lf 3375445) (lf 4228243499))) (node (node (lf 14161207443) (lf 11511308765289750265880) (lf 811075) (lf 126455917625396)) (node (lf 6241394717) (lf 117111478853827) (lf 15638077617) (lf 6241394717)) (node (lf 1368103) (lf 16040845519) (lf 3227927) (lf 1368103)) (node (lf 20401496110) (lf 121510733439179) (lf 3391845) (lf 20401496110))) (node (node (lf 99516339658901) (lf 4094124085) (lf 1612349146651181094) (lf 139650460008506)) (node (lf 6375596059) (lf 126457260597442) (lf 3080313) (lf 6375596059)) (node (lf 127005875364007) (lf 5704933443) (lf 3309873) (lf 127005875364007)) (node (lf 3691405331) (lf 6510321693) (lf 3252619) (lf 3691405331)))) (node (node (node (lf 1597587) (lf 11363464594523139899412) (lf 123710025195727) (lf 3506559)) (node (lf 119307280507029) (lf 17114325167) (lf 15235375275) (lf 126458870415456)) (node (lf 10805829785) (lf 14698520779) (lf 17114579134) (lf 10805829785)) (node (lf 12550774955) (lf 119311307415701) (lf 3277119) (lf 12550774955))) (node (node (lf 1695919) (lf 104465886920854) (lf 123710025179345) (lf 1376296)) (node (lf 120409073885339) (lf 13356277955) (lf 16040911023) (lf 120409073885339)) (node (lf 29139809902627) (lf 7449731147) (lf 3244301) (lf 29139809902627)) (node (lf 7449600047) (lf 1008925627771322520) (lf 3490133) (lf 7449600047))) (node (node (lf 46730922074131) (lf 11584834534455804051482) (lf 15504007363) (lf 116560447045686)) (node (lf 10537361557) (lf 116561655931074) (lf 15973613744) (lf 10537361557)) (node (lf 56628540153895) (lf 114912858317001) (lf 3277083) (lf 56628540153895)) (node (lf 1450159) (lf 999920078253867210) (lf 3408231) (lf 1450159))) (node (node (lf 810733705035423890) (lf 1564735) (lf 1071984270166999206) (lf 126457259802696)) (node (lf 10805829787) (lf 1477224663142137864) (lf 25233924152) (lf 10805829787)) (node (lf 1384489) (lf 14698586323) (lf 3473717) (lf 1384489)) (node (lf 12550840499) (lf 123709890977997) (lf 3449251) (lf 12550840499)))) (node (node (node (lf 110512261243017) (lf 99517749035156) (lf 140202699612367) (lf 102264782405656)) (node (lf 972861642219094152) (lf 140200551866527) (lf 15168258218) (lf 139654620758136)) (node (lf 15100813469) (lf 981897982156300482) (lf 3187075) (lf 15100813469)) (node (lf 837765199746654370) (lf 972894631594852500) (lf 3162439) (lf 837765199746654370))) (node (node (lf 3422724115) (lf 31339772715033) (lf 1013431976714764496) (lf 136350717116456)) (node (lf 120409073868947) (lf 15235342531) (lf 16040911055) (lf 120409073868947)) (node (lf 1315079681179164706) (lf 14027448523) (lf 3162383) (lf 1315079681179164706)) (node (lf 11745452199) (lf 52233044189211) (lf 3277149) (lf 11745452199))) (node (node (lf 46731190542357) (lf 105015911211163) (lf 811077) (lf 136351656640566)) (node (lf 14832345237) (lf 56629748359235) (lf 811059) (lf 14832345237)) (node (lf 96218610196643) (lf 15101206735) (lf 3309861) (lf 96218610196643)) (node (lf 1450153) (lf 999919527894007962) (lf 3162479) (lf 1450153))) (node (node (lf 1252017190694215698) (lf 69823216705583) (lf 16712016103) (lf 126458065109076)) (node (lf 12819095707) (lf 128107668906181) (lf 16712007896) (lf 12819095707)) (node (lf 10920724719606218129416) (lf 14698569875) (lf 3408183) (lf 10920724719606218129416)) (node (lf 12282388643) (lf 123709890928845) (lf 3219847) (lf 12282388643)))) (node (node (node (lf 1417373) (lf 11437260579666835947558) (lf 1144037465621479582) (lf 119856968712216)) (node (lf 50031738724379) (lf 12752126112) (lf 69826438291503) (lf 50031738724379)) (node (lf 2885984291) (lf 14027432133) (lf 3416479) (lf 2885984291)) (node (lf 1433647) (lf 123709622493337) (lf 3162443) (lf 1433647))) (node (node (lf 10134659219) (lf 66524279119913) (lf 1013431976446263456) (lf 109963242962996)) (node (lf 1946378261) (lf 5704818755) (lf 140203773452495) (lf 1946378261)) (node (lf 99517413531813) (lf 13893198023) (lf 3293455) (lf 99517413531813)) (node (lf 16040452263) (lf 12765561280206010400794) (lf 3408225) (lf 16040452263))) (node (node (lf 10182981046451145187346) (lf 104466155389082) (lf 195719646969892) (lf 1523770)) (node (lf 4228128799) (lf 127007083520195) (lf 1859763) (lf 4228128799)) (node (lf 127005338443943) (lf 15101206729) (lf 3162411) (lf 127005338443943)) (node (lf 3557187619) (lf 6241869909) (lf 3359091) (lf 3557187619))) (node (node (lf 100615985488019) (lf 11732412989545260630046) (lf 128108608430249) (lf 1835104)) (node (lf 14966841503) (lf 8560262138234951729288) (lf 2089087) (lf 14966841503)) (node (lf 1044928033423917192) (lf 51132995624981) (lf 3211577) (lf 1044928033423917192)) (node (lf 1482805) (lf 1008927826794610844) (lf 3441021) (lf 1482805))))) (node (node (node (node (lf 548899) (lf 11363464596172608782372) (lf 69825364451407) (lf 3408255)) (node (lf 1253401) (lf 12819292335) (lf 16040878283) (lf 126458467762266)) (node (lf 1297054836638056472) (lf 120410416455883) (lf 140203773386943) (lf 1297054836638056472)) (node (lf 11745468587) (lf 1531270608053633044) (lf 3178813) (lf 11745468587))) (node (node (lf 148439304618014) (lf 104465887019174) (lf 1585320401457348640) (lf 100066832859176)) (node (lf 120407194837147) (lf 1441952) (lf 1958095) (lf 120407194837147)) (node (lf 11476983971) (lf 5436465227) (lf 3383707) (lf 11476983971)) (node (lf 7449468971) (lf 123709622395033) (lf 3391829) (lf 7449468971))) (node (node (lf 7748434236364146507923) (lf 1531963) (lf 811043) (lf 136351522422836)) (node (lf 4093878293) (lf 117111747289283) (lf 15973810384) (lf 4093878293)) (node (lf 30239321546787) (lf 8781650092566125297862) (lf 3408153) (lf 30239321546787)) (node (lf 11879702701) (lf 121510733373595) (lf 3424613) (lf 11879702701))) (node (node (lf 117108525703317) (lf 4094124061) (lf 1612345298024710182) (lf 116561655005256)) (node (lf 6375596055) (lf 126457663258823) (lf 25233924152) (lf 6375596055)) (node (lf 819750800968704162) (lf 5704933395) (lf 3375413) (lf 819750800968704162)) (node (lf 3959840803) (lf 6241820701) (lf 3375481) (lf 3959840803)))) (node (node (node (lf 1597603) (lf 11363464596172608667668) (lf 123710025195679) (lf 92369177608216)) (node (lf 119307817394325) (lf 17114325151) (lf 15973761226) (lf 136354475212896)) (node (lf 15100813471) (lf 13893198019) (lf 140203706269886) (lf 15100813471)) (node (lf 11745452195) (lf 121510330671253) (lf 3309887) (lf 11745452195))) (node (node (lf 13825851550) (lf 31339772813353) (lf 123710025113761) (lf 119858042454056)) (node (lf 102815008776339) (lf 13624713411) (lf 17114718415) (lf 102815008776339)) (node (lf 2751766563) (lf 6375989319) (lf 3260685) (lf 2751766563)) (node (lf 11879702699) (lf 1117012018828214424) (lf 3359067) (lf 11879702699))) (node (node (lf 46731190509587) (lf 11584825526706189451290) (lf 15504007331) (lf 1490998)) (node (lf 14832345243) (lf 116561924366530) (lf 130857454665904) (lf 14832345243)) (node (lf 56628540137507) (lf 14027448525) (lf 3440927) (lf 56628540137507)) (node (lf 11879686313) (lf 999920078253867162) (lf 3424615) (lf 11879686313))) (node (node (lf 954848893111279762) (lf 34638576148527) (lf 1044962122311188646) (lf 1736788)) (node (lf 12819112095) (lf 128106595147973) (lf 16712007896) (lf 12819112095)) (node (lf 10920724719606218145828) (lf 14295916739) (lf 3506485) (lf 10920724719606218145828)) (node (lf 12148170915) (lf 123709890977949) (lf 3473785) (lf 12148170915)))) (node (node (node (lf 13423018121) (lf 99517749035156) (lf 140202699612319) (lf 109961363914776)) (node (lf 972865490711134344) (lf 140200551833759) (lf 130857051963562) (lf 972865490711134344)) (node (lf 15100813465) (lf 14027432139) (lf 3195139) (lf 15100813465)) (node (lf 11879686315) (lf 990909030104334484) (lf 3211591) (lf 11879686315))) (node (node (lf 5570207763) (lf 66524279136297) (lf 8302034753247350751392) (lf 139649252048936)) (node (lf 837756402579759250) (lf 8338874188302428700867) (lf 16040911023) (lf 837756402579759250)) (node (lf 95119098552483) (lf 14027448519) (lf 3211535) (lf 95119098552483)) (node (lf 12819226795) (lf 51133398278171) (lf 3277151) (lf 12819226795))) (node (node (lf 46732801155093) (lf 102816351084699) (lf 811045) (lf 139650191573046)) (node (lf 990879889489084564) (lf 56630151028807) (lf 679987) (lf 990879889489084564)) (node (lf 100616656707747) (lf 123709085556937) (lf 3309863) (lf 100616656707747)) (node (lf 1466419) (lf 1810525) (lf 3285391) (lf 1466419))) (node (node (lf 87421443301523) (lf 69823216705567) (lf 15638257865) (lf 136353669906516)) (node (lf 14966579355) (lf 128107668971721) (lf 16712007896) (lf 14966579355)) (node (lf 128104984289445) (lf 981901281160872082) (lf 3424567) (lf 128104984289445)) (node (lf 12282388627) (lf 123709890928797) (lf 3375485) (lf 12282388627)))) (node (node (node (lf 1679517) (lf 11437260579666835947542) (lf 1144037465621381278) (lf 123155503644696)) (node (lf 50031738740763) (lf 1556656) (lf 1648378493358686254) (lf 50031738740763)) (node (lf 6644129827) (lf 14832771277) (lf 3449251) (lf 6644129827)) (node (lf 3288719399) (lf 136903762026697) (lf 3260747) (lf 3288719399))) (node (node (lf 10403094675) (lf 66524279119897) (lf 1013430876934635680) (lf 116560312827956)) (node (lf 4093878299) (lf 5704851525) (lf 140203773452463) (lf 4093878299)) (node (lf 94569275629730) (lf 14966972619) (lf 3227925) (lf 94569275629730)) (node (lf 16040583343) (lf 12765570287405265141786) (lf 3440993) (lf 16040583343))) (node (node (lf 99516071190675) (lf 102816283967642) (lf 1892455) (lf 123157785346106)) (node (lf 6375612447) (lf 127007486189767) (lf 1728691) (lf 6375612447)) (node (lf 127005875314855) (lf 1008921229322191048) (lf 3309867) (lf 127005875314855)) (node (lf 3557187603) (lf 6241869853) (lf 3391859) (lf 3557187603))) (node (node (lf 86871620378770) (lf 12819325111) (lf 16712016073) (lf 1884262)) (node (lf 8191210140627843104918) (lf 8560262142083443769480) (lf 69826438225983) (lf 8191210140627843104918)) (node (lf 1044931881915957384) (lf 46734814781461) (lf 3277113) (lf 1044931881915957384)) (node (lf 33538930286643) (lf 1826911) (lf 3506557) (lf 33538930286643))))) (node (node (node (node (lf 141841429446674) (lf 11363464596172608782356) (lf 69825364451359) (lf 3441023)) (node (lf 10330428900450345582600) (lf 12819292319) (lf 16040878251) (lf 136354072559706)) (node (lf 10805829789) (lf 120410282221763) (lf 17114710238) (lf 10805829789)) (node (lf 102815948431523) (lf 1531274456545656852) (lf 3277117) (lf 102815948431523))) (node (node (lf 1433759) (lf 104465887019158) (lf 1585320401457250336) (lf 102265856147496)) (node (lf 102814874558611) (lf 5033730115) (lf 1958063) (lf 102814874558611)) (node (lf 15235113123) (lf 6376005711) (lf 3178765) (lf 15235113123)) (node (lf 4228243495) (lf 136904298930329) (lf 3424597) (lf 4228243495))) (node (node (lf 1220629) (lf 34638710399003) (lf 6913024035) (lf 102266795671606)) (node (lf 6241361941) (lf 117111747322053) (lf 15973810352) (lf 6241361941)) (node (lf 56627600613411) (lf 1712209) (lf 3490073) (lf 56627600613411)) (node (lf 11879702697) (lf 122610245001371) (lf 3457381) (lf 11879702697))) (node (node (lf 117110136316053) (lf 4094074909) (lf 131407277777063) (lf 1638472)) (node (lf 6375858207) (lf 126457663250626) (lf 25233924152) (lf 6375858207)) (node (lf 1035923583082487970) (lf 6107586627) (lf 3391797) (lf 1035923583082487970)) (node (lf 3959840787) (lf 12839366271999406669852) (lf 3408249) (lf 3959840787)))) (node (node (node (lf 13020446866) (lf 12148162724) (lf 140202833862863) (lf 98966247473176)) (node (lf 720660063086346376) (lf 105015911309487) (lf 15973761194) (lf 139653010145376)) (node (lf 10805813401) (lf 14698537163) (lf 140203706269886) (lf 10805813401)) (node (lf 12550791339) (lf 990910679573217476) (lf 3350935) (lf 12550791339))) (node (node (lf 1204243) (lf 31339772813337) (lf 123709890896033) (lf 123156577386536)) (node (lf 120407194820755) (lf 15235326147) (lf 17114718383) (lf 120407194820755)) (node (lf 3557072931) (lf 7449731143) (lf 3293453) (lf 3557072931)) (node (lf 11879702695) (lf 1117015867454455960) (lf 3391835) (lf 11879702695))) (node (node (lf 46732801122323) (lf 105015911276715) (lf 1859779) (lf 123157516910646)) (node (lf 10805813397) (lf 116561924391109) (lf 15570960560) (lf 10805813397)) (node (lf 56628540203047) (lf 123709085573321) (lf 3277089) (lf 56628540203047)) (node (lf 11879686313) (lf 999920078253801626) (lf 3457383) (lf 11879686313))) (node (node (lf 954862087519248530) (lf 34638576148511) (lf 1071984270166769830) (lf 119860995244116)) (node (lf 14966595743) (lf 114912455614601) (lf 2040040) (lf 14966595743)) (node (lf 10920724715757726105608) (lf 14295916691) (lf 3522869) (lf 10920724715757726105608)) (node (lf 12148170899) (lf 121510733455565) (lf 3506553) (lf 12148170899)))) (node (node (node (lf 13423149193) (lf 12148048020) (lf 1144037465621479630) (lf 116558433779736)) (node (lf 972865490711117960) (lf 9371806279240076607646) (lf 1957999) (lf 972865490711117960)) (node (lf 1008894837821505688) (lf 13758980293) (lf 3219847) (lf 1008894837821505688)) (node (lf 11611234469) (lf 123709622493385) (lf 3227975) (lf 11611234469))) (node (node (lf 1812127763) (lf 66524279136281) (lf 1013431976714764448) (lf 100067638165556)) (node (lf 981871590655615122) (lf 1613893) (lf 17114718415) (lf 981871590655615122)) (node (lf 99517145063587) (lf 14966989007) (lf 3244303) (lf 99517145063587)) (node (lf 16040452267) (lf 12765570287955625001034) (lf 3318163) (lf 16040452267))) (node (node (lf 46732801187861) (lf 104466155454634) (lf 6644342821) (lf 109963645616186)) (node (lf 1302559) (lf 1468216364308684866) (lf 203416228479026) (lf 1302559)) (node (lf 127004935774371) (lf 14027432137) (lf 3408169) (lf 127004935774371)) (node (lf 3691421747) (lf 6510321755) (lf 3309935) (lf 3691421747))) (node (node (lf 100615582834835) (lf 69823216672815) (lf 15638257833) (lf 139652204838996)) (node (lf 12819095703) (lf 7969930299079227113608) (lf 761917) (lf 12819095703)) (node (lf 792726454291169416) (lf 1744981) (lf 3473719) (lf 792726454291169416)) (node (lf 12550824099) (lf 1008927827197264028) (lf 3391869) (lf 12550824099)))) (node (node (node (lf 1679533) (lf 11437233557518980268054) (lf 1144036915530023070) (lf 126454038577176)) (node (lf 50031738707987) (lf 1556640) (lf 1648386740299874350) (lf 50031738707987)) (node (lf 11208532131) (lf 14832738501) (lf 3482023) (lf 11208532131)) (node (lf 4228259887) (lf 119311307448473) (lf 3178833) (lf 4228259887))) (node (node (lf 10403111059) (lf 66524279021593) (lf 1859683) (lf 1474612)) (node (lf 6241361947) (lf 1459212463588810818) (lf 16040927441) (lf 6241361947)) (node (lf 98967322140834) (lf 16040714443) (lf 3277077) (lf 98967322140834)) (node (lf 8781505959783715651750) (lf 122610379350219) (lf 3490145) (lf 8781505959783715651750))) (node (node (lf 117108525670547) (lf 855786745484361882) (lf 61029808365607) (lf 126456320278586)) (node (lf 2080595991) (lf 127007486173379) (lf 15168323762) (lf 2080595991)) (node (lf 100617059360931) (lf 1728595) (lf 3178801) (lf 100617059360931)) (node (lf 3959873587) (lf 6510321749) (lf 3424627) (lf 3959873587))) (node (node (lf 100065759912082) (lf 12819325103) (lf 16712016041) (lf 2031736)) (node (lf 1318945) (lf 8560262142083443753096) (lf 210015244632158) (lf 1318945)) (node (lf 1044931881915941000) (lf 51132995510293) (lf 3359035) (lf 1044931881915941000)) (node (lf 31339638579221) (lf 69825498701915) (lf 3539325) (lf 31339638579221))))) (node (node (node (node (lf 1335443) (lf 11363446580124630417428) (lf 12913153249393756454942) (lf 3473791)) (node (lf 88520954929301) (lf 17114325175) (lf 16040681643) (lf 139652607492186)) (node (lf 123705863954589) (lf 13758980291) (lf 17114710206) (lf 123705863954589)) (node (lf 11611234467) (lf 121510599237829) (lf 3309885) (lf 11611234467))) (node (node (lf 1695903) (lf 100617260679318) (lf 1585320401323032608) (lf 116559507521576)) (node (lf 120407060603027) (lf 6644392003) (lf 16040911055) (lf 120407060603027)) (node (lf 1351717) (lf 7449747535) (lf 3195149) (lf 1351717)) (node (lf 7449468967) (lf 136903761928345) (lf 3473749) (lf 7449468967))) (node (node (lf 29138736029715) (lf 11584834534455804051498) (lf 1892579) (lf 109963377180726)) (node (lf 10805813403) (lf 112163609419970) (lf 130857454665904) (lf 10805813403)) (node (lf 56628003282983) (lf 184723389923400) (lf 3162395) (lf 56628003282983)) (node (lf 11879702697) (lf 120410684874907) (lf 3359079) (lf 11879702697))) (node (node (lf 117110136348821) (lf 1423171021246464028) (lf 1071984270166999238) (lf 123158724870216)) (node (lf 86441664369572614550798358) (lf 1646665) (lf 25233924152) (lf 86441664369572614550798358)) (node (lf 1035927981531652258) (lf 6107586579) (lf 3424565) (lf 1035927981531652258)) (node (lf 12282405043) (lf 123709890978005) (lf 3424633) (lf 12282405043)))) (node (node (node (lf 40134926082057) (lf 12148162708) (lf 140202833862815) (lf 100065759117336)) (node (lf 972865490711134356) (lf 140200551866543) (lf 15973564586) (lf 139653412798566)) (node (lf 123705863938201) (lf 14698504387) (lf 3162371) (lf 123705863938201)) (node (lf 12550758563) (lf 990910679573217428) (lf 3227973) (lf 12550758563))) (node (node (lf 1812111379) (lf 66524279136309) (lf 123709622460577) (lf 126455112319016)) (node (lf 120409073901723) (lf 13624729795) (lf 17114718439) (lf 120409073901723)) (node (lf 3557105701) (lf 7449862223) (lf 3326221) (lf 3557105701)) (node (lf 12819243183) (lf 1794139) (lf 3440987) (lf 12819243183))) (node (node (lf 29139004497941) (lf 105015911276699) (lf 1859747) (lf 126456051843126)) (node (lf 14832378013) (lf 1630279) (lf 811091) (lf 14832378013)) (node (lf 10847144912193109418018) (lf 14027448521) (lf 3178789) (lf 10847144912193109418018)) (node (lf 1450157) (lf 990912328639266970) (lf 3506535) (lf 1450157))) (node (node (lf 30238650343447) (lf 69823216705591) (lf 1071983720075411622) (lf 123159530176596)) (node (lf 10671579287) (lf 128107132035269) (lf 2040024) (lf 10671579287)) (node (lf 10920724719606218145800) (lf 14698569923) (lf 3359031) (lf 10920724719606218145800)) (node (lf 12550856883) (lf 121510733455517) (lf 3187075) (lf 12550856883)))) (node (node (node (lf 2195484) (lf 1499191) (lf 1008928926708908190) (lf 1245208)) (node (lf 1269787) (lf 12819243169) (lf 69826438291535) (lf 1269787)) (node (lf 1335331) (lf 14832738507) (lf 3227907) (lf 1335331)) (node (lf 96768634470564) (lf 136904298930389) (lf 3457353) (lf 96768634470564))) (node (node (lf 5570256915) (lf 31339638497305) (lf 1013431976714698912) (lf 102266661453876)) (node (lf 1286173) (lf 4899512387) (lf 17114718383) (lf 1286173)) (node (lf 99517413499043) (lf 16040730831) (lf 3260687) (lf 99517413499043)) (node (lf 12819226791) (lf 12765570287955625000986) (lf 3375457) (lf 12819226791))) (node (node (lf 10182836931263069331474) (lf 104466155454618) (lf 565285) (lf 116560715481146)) (node (lf 2214846487) (lf 113812943986883) (lf 1859795) (lf 2214846487)) (node (lf 100617059377319) (lf 15101206733) (lf 3457321) (lf 100617059377319)) (node (lf 3959857203) (lf 53332555816989) (lf 3482023) (lf 3959857203))) (node (node (lf 100615985504407) (lf 69823216672799) (lf 136904835915977) (lf 1785946)) (node (lf 14966579351) (lf 8560226109437932765320) (lf 25502122044) (lf 14966579351)) (node (lf 1044931881915957412) (lf 51132995625029) (lf 3178809) (lf 1044931881915957412)) (node (lf 12550824083) (lf 995415378645057692) (lf 3416479) (lf 12550824083)))) (node (node (node (lf 13691617436) (lf 11437260579116744491030) (lf 1843297) (lf 136349643374616)) (node (lf 10404224882845128286226) (lf 12752126112) (lf 1958119) (lf 10404224882845128286226)) (node (lf 11476967587) (lf 990906280989769924) (lf 3514795) (lf 11476967587)) (node (lf 7449485359) (lf 136903762026649) (lf 3342673) (lf 7449485359))) (node (node (lf 12013723795) (lf 11511025036863824265240) (lf 843875) (lf 123157382692916)) (node (lf 4093911069) (lf 112713432342723) (lf 16040927409) (lf 4093911069)) (node (lf 98967590576290) (lf 16040714439) (lf 3162391) (lf 98967590576290)) (node (lf 1450033) (lf 122610379350171) (lf 3514795) (lf 1450033))) (node (node (lf 117110136283283) (lf 33539064504349) (lf 1612349146651181126) (lf 136351925076026)) (node (lf 4228112411) (lf 113263121064130) (lf 2039929) (lf 4228112411)) (node (lf 127005875298467) (lf 6107603027) (lf 3211569) (lf 127005875298467)) (node (lf 3691405347) (lf 53332555767837) (lf 3506547) (lf 3691405347))) (node (node (lf 100066162573463) (lf 12819325087) (lf 15638012073) (lf 2080894)) (node (lf 53328528793625) (lf 1663051) (lf 210015244632126) (lf 53328528793625)) (node (lf 1400875) (lf 1531274456545771588) (lf 3391803) (lf 1400875)) (node (lf 33538661834773) (lf 69825498701903) (lf 3359103) (lf 33538661834773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x842349c0650721 0x56c2354695826a 0xab4155848a8d2f 0x176430085e28d33) (w 0x8a34dc4d509c6 0x17c4299469d8a66 0x1a7e00280230a26 0x1a5a350c26f09fd)) (q (w 0x7a412b469789b2 0x148c2f184e08d47 0x15be300856e8d4b 0x5c28785ef0a49) (w 0x13402a86a7800a 0x113418784908d53 0x143e28780048d57 0x5c293c5150a4d))) (q (q (w 0x32299c5330d5b 0x1ac60fa86af83ee 0x1ace1b8836f0019 0x171235ac1490431) (w 0x9fc12b46b78a3a 0x1aee05883ca8d73 0xe0235ec045040d 0x175c2e646bf808a)) (q (w 0x1b0e2fb85e48d83 0x12ac28246c58b82 0x1b260dd802a8d8f 0x124a365c4a70055) (w 0xcfc0154493831e 0x1b3e19f86c88d9b 0x145428984410009 0x1b4615d84588a2b)))) (q (q (q (w 0x158c369c6010b8d 0x8ac0a4820708c6 0x984101456383aa 0x79c11346d583ae) (w 0x1b0e36185648daf 0x17842ca46d989ce 0x148c2f184e88b2b 0x15f6291857c8db7)) (q (w 0x170436ec43f08b1 0x1b7e27385e50a32 0x178a370c3d509ed 0x18042ff46d38da6) (w 0x13fc372c5e30dc7 0x15a635b85688dcf 0x15aa35bc5f70b45 0x169a2b5c5a90b7e))) (q (q (w 0x169e1c185c50bae 0x13922e2c51f0b51 0x14842b646e58dca 0x15b61f383ca8a43) (w 0x15b2374c6d90405 0x744151456d86d2 0x1bb60f382248dd7 0x1a8a377c3fd0a01)) (q (w 0x17dc2fa46f18502 0x13dc37ac5e50de7 0xb0c1c646f789d2 0x147628e85568df3) (w 0xa822abc1ef0449 0x7bc12b46fb83a2 0x140419784fe8dfb 0x151e2f78546865f))))) (q (q (q (q (w 0x13aa28dc51b0bcd 0x16fc2a245e788f6 0x17062fb85c08a8b 0x1592372c6e509f9) (w 0xc9c27e45658bee 0x13dc28f85fa864f 0x6dc015451f8b52 0x150e2b285428b53)) (q (w 0x14122ffc6a50bfd 0x56c23444b98972 0x155e13d85568d4b 0x13f237fc43f08c5) (w 0x134c1c14701892e 0x1c1605883d08e07 0x922383c4d90919 0x7a4106470984c2))) (q (q (w 0xc9e19283268e17 0x9e429b85d30b11 0x128428245898046 0x1c3e37185f28e1b) (w 0x165a388c6b70bc9 0x17fc28045978bae 0x1c562f284e08e27 0xe0c2d187178a32)) (q (w 0x1c6e36284e08e33 0x13f238ec1d10535 0x12a4365471f892a 0x1c8616d84668d97) (w 0x1422391c3a30871 0x12b42864725850e 0x3c042450d8512 0x1ca618e82ca8e4f)))) (q (q (q (w 0xf2a395c15b02f5 0x474108472d86d2 0xaac18a82ca8e5f 0x16662f785988e63) (w 0x126c29c85b50ba9 0x1c5c2fa47338046 0x17b42e283808beb 0x143e288850e8e2f)) (q (w 0x1392288c0530701 0x149400b47358476 0x1cde14385068a4b 0x144a299c5330045) (w 0x52423145138be2 0x1ce60f3820c8be3 0x137238dc71b0da1 0x1254263473b8242))) (q (q (w 0x1cfe15d837e8e7b 0x13523a0c12f040d 0x1182291c5230bb2 0x122a2ecc43f0296) (w 0x1c5c2734743888e 0x80c2b486d089cf 0x17a42e54569825e 0x15ca38bc6050b97)) (q (w 0x1d1630285738bd2 0x1cfa3a3c14908c1 0x97228cc5190b46 0x17c10945a3890a) (w 0x124e22784928e93 0x1bda2dcc6f30b71 0x19404a474b84c2 0x17c621f85f08e9b)))))) (q (q (q (q (q (w 0x1d3e24584d904ad 0xf423a8c26109ed 0x136c18786ab04a6 0x16f62df85bc8ea7) (w 0x77428087450435 0x125426445bf84de 0x175c2e6845e8e8b 0x14d629a80228b9b)) (q (w 0x146627085190bc9 0xdce003800b06e5 0x175e270871106fd 0x171a388c49509fd) (w 0x125424645c78db6 0x1d5625785048db7 0x83a3abc48904b9 0x2fc211475980be))) (q (q (w 0x158e09785628eb7 0x170a2e6c5cd0c0d 0x7bc26e45c38bd2 0x16962f485a48ebb) (w 0x80a3afc1e7041d 0x17bc2e8476183ae 0x14c62f785308ba3 0x1d8e0eb81d50c89)) (q (w 0x1cfa3b2c47d09d9 0xa24283473f86be 0x141a3b4c4ad0ecf 0x1352147c4ad051e) (w 0x1dc11245db8bb6 0x1d6c27b476b850a 0x1d6e2fc85bb07c2 0x1db60ee826f0491)))) (q (q (q (w 0x16423b7c15b0445 0x10fc23045918bde 0x1dce1ac84ca8ee3 0x9523bac1e904a9) (w 0x440464777831e 0x163e2f0858e8ef3 0x157a383c70704a9 0x12293c0170a4e)) (q (w 0x3b415045138a26 0x1df621784cc8ef7 0x14b23bfc3d50cd9 0x812296c0170b6a) (w 0x9941024781818a 0x10042804783809e 0x8623c3c2770f0b 0x13da3c4c1a9034e))) (q (q (w 0x1e361f0878b84ca 0xaa298c5310045 0xa723c7c4a50946 0x17a42b34791818e) (w 0x1e4e00880948acf 0x122a3cac30d0685 0x1e5e18684470962 0x10dc21881130755)) (q (w 0xbd61a482f48f33 0x24a1a4c30d0921 0x7c4397479b8022 0x1628b80048e5f) (w 0x5a28bc52b002d 0x14bc00b45298a52 0x14ae29b8022802f 0x39a011c5390045))))) (q (q (q (q (w 0x177426a40e78a96 0x13562ef84d48a5f 0x15fa29bc6010b55 0x17dc2d645398bee) (w 0x15fe2fb85da8a97 0x14fa297c5e90a5d 0x17bc2ac453f8bde 0x14ee2f0853a8ab3)) (q (w 0x122a0c5e10a81 0x174c2cd40058bc2 0x145e2e985168b37 0x8a295c5d30a55) (w 0x163400b40238b6a 0x163613d86fc802f 0x1b522d5c30f0565 0x7b43ac45ad825e))) (q (q (w 0x174e0c9848c8b6b 0x176e0f6836d09b9 0x17761c880d10719 0x177e2ee83f50719) (w 0x83c10a81eb0275 0x1374090820c8bc3 0x113426e412183d6 0x9c20a45e986d6)) (q (w 0x17c432944158832 0x140220cc6330d1e 0x3cc05945ef84de 0x17de23984668be3) (w 0x1232300c33b0915 0x3b408a46d5831e 0x1a341ea8686822b 0x8f400781708dfb)))) (q (q (q (w 0x8d4119860a8eb3 0x188c11e860e8f3b 0x19c107479d8f3a 0x1a2c1ea86848f3f) (w 0x1e8e0c1848e8f43 0x19da3d2c1dd0431 0x1e9e33f867907fa 0xa7234fc4430d3d)) (q (w 0x1a7a3d4c42301fa 0x10fc33d469f8882 0x11de23b84ec8f57 0x40c180859b0a99) (w 0x40c28b854c8b37 0x17bc2bf86028f5b 0x1ec60f881648f5f 0x13ba29dc53b0a51))) (q (q (w 0x11c427647b3873e 0x138a3dbc67b0f6b 0x9c429947b98472 0x73c26447bb84e6) (w 0x1efe1b380048f7b 0x1f061b083630a1d 0xdee267837b08b1 0xf7c35647c3840e)) (q (w 0x119e24f846687bf 0x1b6609786d90ec1 0x9223e2c4990a65 0x8123e3c2050172) (w 0x1f260eb825f00aa 0x1f2e22781870919 0x5aa3e6c3270841 0x19f23e7c19f034e))))))) (q (q (q (q (q (q (w 0x7cc00647d18472 0xd8c28947d383e2 0x110c28a47d586c2 0x149402585128a2b) (w 0x1f54273837f0572 0x12e298869d07be 0x14cc1efc3ff0f99 0x9c413987c90a27)) (q (w 0x17cc37185f90ace 0xf743a885fb0b7a 0x60412547cd8fa2 0x14942a385590142) (w 0x1f241028129009a 0x17942b285390ec2 0x138c11c81d704c2 0xebc3e6868b0472))) (q (q (w 0x1d422a3c27104e6 0x18b431883dd0bea 0x159c2d645478a8e 0x1d443e6c5f90ab3) (w 0x14ba3ecc3dd0faf 0x170c34e851506f6 0x4bc104804d0bf2 0x159c138827303ae)) (q (w 0x17ec2de83df0bf2 0x1d4413085f30dc6 0x1b8c289437b87ba 0x145613882730f92) (w 0x1444104812d0fa9 0x1a742bb824100a6 0x137c0eb83df0a62 0x1b8c2de837b0a2a)))) (q (q (q (w 0x17cc2fd85a50ace 0x9841ee87510bf2 0x19e4138826f04e6 0x1341c0437b8a8e) (w 0x4643ea451586c6 0x28402a82090702 0x1454295869d0a92 0x17e42b385a5075e)) (q (w 0x15f412381a30492 0x100427f826103ae 0x17cc371850107fe 0x1b6202ac3dd0ea2) (w 0x15642c045158472 0x75c13081a3048e 0xdec02a86788347 0x152405040558cfe))) (q (q (w 0x75c1028517005e 0x98436c867c86f7 0x9cc1ff85328a8f 0x1e34356457784e2) (w 0x1f2613882730d3a 0x15dc3e487010f6d 0x15de2fc86050f1a 0xffc19387ad0849)) (q (w 0x1eb61cf8616864f 0x151e2a385590aed 0xc9c34e45598fa2 0x1eb427743278d5a) (w 0x156433582370aef 0x151e31480550a8e 0x9222acc53b00b1 0x180c2b3853906f6))))) (q (q (q (q (w 0x1a740d184ff0c0a 0x10040eb82610d5a 0x15f43e341a387fe 0x1e342fc85f30ace) (w 0x156c01081808f8f 0x91c296812906f6 0x159c29c87610492 0x68c28086050c06)) (q (w 0x1f1a094c1d704c2 0xebc09481d704c2 0x68e2bb867c8253 0x19ac0948239046e) (w 0x4a602a85470c52 0x16c21bdc2610db1 0x2121f2c3e50a2e 0x30406287830a86))) (q (q (w 0x1f340eb875107ca 0xe6c30d8667001e 0xdec34584ef0f66 0x1ecc30d40858cde) (w 0x8e411b868b0183 0x4a4316866f010a 0x15633f8055075e 0xd606e80350141)) (q (w 0x8dc34887b30c41 0x1c3c28040858472 0xf541fe80dd8ea2 0xdee1ea86768253) (w 0x16b429085fd0ea2 0xec4280452180aa 0x178c29c86e30492 0x148433c43b18bca)))) (q (q (q (w 0xf743bf45218c52 0x151e3d387a88a87 0x151a2b3c59b0845 0x150c3a885fb0b7a) (w 0x8dc02a81a304d2 0x18620d1c5210472 0x27434f45478f66 0xed41db84fd0652)) (q (w 0x17cc29785370dc6 0xf641af87510bf2 0x186c3d987a70cde 0x9c40d186810d16) (w 0x8e402a81d704e6 0x1d4204ec521046e 0x150c06e41a38e1e 0x4a434285470f4e))) (q (q (w 0x14041ec81a281bb 0x186c3d987a70cde 0x27406e86810d16 0x148402a8239046e) (w 0xc8c2b3409d8c52 0x26404d82a70842 0x14bc3d383b5076e 0x75c3ec835f046e)) (q (w 0x14dc2fc86870d1a 0x1d442fd85bd0be6 0x1bf43eb40dd8dfa 0x37433a80850c66) (w 0x15602a809d0c66 0x144a042c31306b5 0x276280827104e6 0x1d0202ac0550c79)))))) (q (q (q (q (q (w 0x1e0206ec5e50aca 0x16cc203412984be 0x3743dc41a38a56 0x4a60eb812881bb) (w 0x97e1ff84010f89 0x88a153c0c90725 0x3cc1e7432382ba 0x101e187800c86b7)) (q (w 0x137204cc099076d 0x14860f88513889e 0x262295c5ff0cf9 0xf743a5409987ae) (w 0x159e11c86288a8f 0xb1a1adc35b0791 0xf3a175c2a905d6 0x14dc2db459b8be2))) (q (q (w 0x1d442dc84208b63 0xb4c2e687008b67 0xda43d345b7892e 0x17361ee866a8b73) (w 0x145208dc11b0301 0xc54163451584c2 0x118233ac2ab0bfb 0x1e92222c445028a)) (q (w 0x69c0b746878292 0x7c4191419f833e 0xc8e13184f6834f 0x66c0e0469187c2) (w 0xe0a0b6c17102da 0xce416f41718ad6 0x171426a419b855e 0xce628a867c855f)))) (q (q (q (w 0x81226ac1190301 0x171602987350d86 0x1a7e27783970cd5 0x11a2361c39709dd) (w 0x76c10246d9893e 0x112c00646fd808e 0x15ac1c0470f8892 0x15ae13083d9040a)) (q (w 0x1d0622181d90afd 0x7a233c44708cd 0x15fc2b8474b862e 0xaa615482e48eff) (w 0xf3a3c0c065041d 0xae435347a98676 0x1f1e14085088f8b 0x1b4410384cf02e1))) (q (q (w 0x143a0b8c12f0576 0x1d123e4c4410886 0xba423081bf068a 0x14742cb86c102de) (w 0x10fc0a487a50aea 0x1f042a78130837f 0xd1c080842685d3 0x165e228837e8a9f)) (q (w 0x81a3a2c6b70afe 0x634246437d86fa 0x9d43c484fe8f9b 0x55c14182288fa3) (w 0x1f6611d85c48faf 0x9523c2c2730f09 0x148c2f147db8502 0x15ae029856a8fbb))))) (q (q (q (q (w 0x1f7e145840f0a11 0x161628b858504cd 0x151a2b5c35f0ad5 0xda41c94547845e) (w 0x27e017809e8fc3 0x9dc10d80e30a01 0x140419781a281c7 0x9de15c80048437)) (q (w 0x9723f1c32b08bd 0xf743a847e5831a 0xd7c1ec83808fcf 0x1fae1ec84f68fd3) (w 0xc962138325068d 0x5923f6c1db0afd 0x36c28041b7836e 0xd0424540d981b2))) (q (q (w 0x122a3f7c3c901b7 0x11623f8c30d0946 0x1b4215bc2b70882 0x5c6097817109a2) (w 0x88c113828500f5 0x1fd61ec85d68fe7 0x13e132804f0415 0x13da105c4050a01)) (q (w 0x169c0b847f787b6 0x3bc03d41718576 0x111c25987cc8b4f 0x13c623e84f08967) (w 0x81a3fcc05302e1 0x1a9a3fdc12d03b2 0x754374412b8256 0x32c05a46a7845e)))) (q (q (q (w 0x1ff6066829e8dd3 0x13823ffc1950321 0x32c12c47dd8fba 0x19ec34386589003) (w 0x1fce26d87f28d0f 0x1ea61b487a90e59 0x1d9a401c3590875 0xe5421844bb8976)) (q (w 0x31c05a476786b2 0x20160f48780818f 0x15fa3dfc3650f7d 0x63c248480788a6) (w 0x89c0db82249013 0x17f634c85fc836f 0xbf2405c1d10989 0x202154c2fb0552))) (q (q (w 0xbf604a80930072 0xfe020803f09b9 0xf3a020c2ad058d 0xab4165480d8162) (w 0x2046058825a901f 0x1b1627086c508b1 0x1c0a409c0ff0845 0x171611d85c500a6)) (q (w 0x1c0e26586e30e3d 0x1aea38fc30f0791 0xdbc26e46bb86e2 0x205e1348710902b) (w 0x1ec611287b10451 0x2ca40cc3e309ed 0x2c4396481b800e 0x207e0f38222903b)))))))) (q (q (q (q (q (q (q (w 0x1dc2034c00900d1 0x208624c84ff034a 0x1284411c2810a0d 0xe140228214904b) (w 0x47c09d4827824e 0x20ae03282109053 0x83a416c3ff0e01 0x9bc3d2482f808a)) (q (w 0x169e01e85a69063 0x1ffa390c7210055 0xa9415e47ff823e 0x20262278808854b) (w 0x15aa419c3410c01 0x13e402a456b83ae 0x6e4015483583f2 0x20e6008817a906f))) (q (q (w 0x1b3a41dc01102f9 0xc6416546cf81ea 0x10e241ec2f905f6 0x12dc283483f8226) (w 0x32c18e83f89083 0x210e39883d10792 0x150c33783d90d01 0x211601e80b28a87)) (q (w 0x1892423c01907f1 0x77431a4849825e 0xe842f3484b8c6e 0x6a41948732909b) (w 0x14dc28084fd076a 0xa2401543298dc6 0x5560aa8178909f 0x1322428c1570445)))) (q (q (q (w 0x42c015442b8856 0x9bc0ee821e90a7 0x216198808490ab 0x1332198c0f50085) (w 0x38404f44cd88fe 0x20e204fc3b9076a 0x3bc42243b988fe 0x2116004807a9073)) (q (w 0x64242bc1f50019 0x123c22788598366 0x6d40c8485b8916 0xf3a42ec4910916) (w 0x1c5c3b8485f87da 0xfc41f9801e8e2f 0xe4c1ca82c687e7 0x1b3c2344861871e))) (q (q (w 0xaa235c22708d6 0x7a367c4110826 0x11b2431c3ef07da 0x219623984a705b6) (w 0x95c0c480a9003d 0x3c4374486784aa 0x1cca374c25b04aa 0x185a434c4ff065e)) (q (w 0x1c2a402c235100a 0x9ec111486b823a 0x3426d886b10db 0x21b2435c36d06d6) (w 0x18f411c862902a6 0xdac00684db10d6 0x201431e486b86da 0x138c435864b045e))))) (q (q (q (q (w 0xdac0c7800c900b 0x136c3ed486b86da 0xd4421b47db90d6 0x341b484930622) (w 0xfec2dc836d06d6 0x13fc280801b092a 0x3c413480b5018e 0x136c374825b04aa)) (q (w 0x20142f186e306da 0x1f6c33f836910d6 0x3e4206884e818f 0xaa249c5050a0e) (w 0x1f7c015418b8316 0x124c25684ab0b73 0x12b625085068927 0xac25586010a09))) (q (q (w 0x135c25682890516 0x18a40328694895b 0x8d4119863d0c2e 0xdac00684db045e) (w 0x194397469586da 0x8e411e863d0c2e 0x136c11181530c52 0x192c1b6836b001a)) (q (w 0x8f430b46e98d2a 0x54c108862900ca 0xdac00684db023a 0x1cbe34a864b06da) (w 0x1a8413482230c95 0x1d423edc67f09fe 0x1bcc13081d70762 0xe6441f47df8bca)))) (q (q (q (w 0x19e41fd83510fe6 0xa1437785010056 0x136c11182690506 0x19fc1b4867706da) (w 0x13842f186e3095a 0x15fc22e8868900b 0x9bc07182190f12 0x1f6c402864b03ba)) (q (w 0x31c32c84db06ba 0x1b8c2f284ad0cfe 0x86627085e30ade 0x1f7c22ec20d0c79) (w 0x138410c811d09b6 0x31c32c84ad0cfe 0xdac00683690cee 0xce422e47db86da))) (q (q (w 0x9bc32581530c52 0x136c10c811d0fb6 0x137c1b6836b001a 0x12b433f80c70cb2) (w 0x1f7c397863c8433 0x1ba43258269100a 0x19fc27082190d2a 0x19dc0638659095a)) (q (w 0x4d410640c786d2 0xce61b8800c8433 0x2a422ec309003d 0xda439684ad8792) (w 0x12b625683ca8d2b 0xaa374c15b044d 0xa2c283472f8956 0x122c09281908fb7)))))) (q (q (q (q (q (w 0x7ac0064125891e 0x4ec10a47df83da 0xb7e19982de900b 0xcce23481610e41) (w 0x83403580190275 0x1c86187885c88d3 0xa14435c2830055 0xd0407c86c890db)) (q (w 0x21be235876e8d93 0x21c60e78115053d 0xa4c114c0770451 0x21ce0e281748527) (w 0x1a5e23c82d90d2d 0x148a43ac1390429 0xd64391487783ca 0x55609a81548e47))) (q (q (w 0x5ea43cc35f0ced 0xa8243dc1d108ea 0x9b434e487d8506 0xdbc38f426b84d6) (w 0x171e2e387708e3f 0x21fe077803d0101 0x220600f83090915 0x2022441c3e70ecd)) (q (w 0x11ec16448858e62 0x73c39d8196910f 0xf24181801f03ea 0x1ea4054825106d2) (w 0xcec404473b910a 0x1814280473b8e76 0xd0426b8880910b 0x6c39883cd079e)))) (q (q (q (w 0x6c05982cb003a 0x9c003800b0596 0x151c31e48898e76 0x151e33c867d0c96) (w 0xe3a384c1d70e11 0x2cc3d4488b85e2 0x2c00382c70036 0x2236013873b1112)) (q (w 0x7a447c0c90165 0x7c41068067026e 0x1ea4447838e9123 0xbc40138369000e) (w 0x1cee39d8889111a 0x222607c80f10799 0x222401581bb0915 0x1232446c73b0e62))) (q (q (w 0xf220d9c1bb0366 0xb2c398801b0b36 0x2c003888d09ae 0x223613e802a8b37) (w 0x2232449c3cd015e 0x1cec398889301f2 0x113c0d9459b8b36 0x224e088801e911b)) (q (w 0x225607c80f10e59 0x166c44a888d0055 0x4dc0cb459b8e76 0xbbc18c82cc8e77) (w 0x225e01d888e911b 0x3244cc6b3079d 0xce41e7889b8162 0x227e09e8196913b))))) (q (q (q (q (w 0x18da214c4290991 0x79c10848499092 0x228e014841a9143 0x197c32181d70491) (w 0x192c34386288c87 0x1d260f687488d0f 0xcec406c3711019 0x1e8c42d48a58056)) (q (w 0x7442d47a38376 0x20cc1a0880f10b7 0x1e8c01586b30792 0x1322453c7311112) (w 0x17f417781af0376 0x222a0d7c1bb0f46 0xf241e58675112e 0x216c16348a986d2))) (q (q (w 0x1ef400f45fd8bfa 0x64020885c90b7 0x19d41e780b30036 0x22ae160800c8083) (w 0x229c44a83690082 0x222c2fe40418b36 0xac3d48341112e 0xda445480410012)) (q (w 0x6bc2cd88a7112a 0xf24186802a8083 0x17f6419802a835f 0x3c400683710795) (w 0x6be1b881ae9117 0xf3426b82510921 0x1a6400648a78792 0x9441e741bb8376)))) (q (q (q (w 0x22b6245848f09ae 0x22b4457c3410055 0x222440688a70376 0x6ee020859b0e62) (w 0x1c7c406c6bb0019 0x229e020859b1113 0x22b2458c27d0081 0x166c45586750d92)) (q (w 0x10445388b1114a 0x2ca020c1bb112a 0xf420ddc0cb01e2 0x1ca400481bb06de) (w 0x6ec1e8459b8e62 0x225601482948377 0x19d416380090375 0x229618e82cd06d2))) (q (q (w 0x32453c7950055 0x48400648ab8086 0x1cbc45345db8bb6 0xc74175828b0512) (w 0x1cbe02088a505de 0x3c400681f30085 0x1e543e5886b01ea 0x128c142802a8087)) (q (w 0x1962021c043094a 0x342da81f380aa 0x1e561f388630f96 0xf4424185db03e5) (w 0x1e54252829501e2 0xf9c1b4847f0086 0x113c1a4404390c6 0x10a0f9c1870056))))))) (q (q (q (q (q (q (w 0x166c1c582c10e5e 0xc7417588a505de 0x203c2fe40438082 0x140c3de42eb863a) (w 0x197c42486c48693 0x1f4c21e820f00aa 0xd2420d82951066 0xbbc07c847b08fe)) (q (w 0xf9c18e82b5058e 0x3e417588630716 0x10402183bd0f46 0xa544578698852b) (w 0x10c07c83bd0f46 0x9c44a40438082 0xbae1f5801e852b 0xdbc004830f0375))) (q (q (w 0xd2612681968377 0x84a241c7290081 0x7d409e450383d2 0x6240f9889e8b37) (w 0x17f644d825a8bb7 0x7a42818195026e 0x9f413f81cf0bb6 0x120c431838b0086)) (q (w 0x11fc163438b8082 0x10418e838b0907 0xe2e0c484908083 0x9441e880f9115d) (w 0xdbc24881b30d32 0x10c02082ad0556 0x10e23d82c68083 0x320d9c1e90b35)))) (q (q (q (w 0xf0c12d45038e0a 0x6ce0d983488787 0x1b3a1a4c1c90991 0x176e284859b9082) (w 0x19d4163831d0791 0x98c3c485328d9f 0x1db435080e3065e 0x1a1a382c1dd04de)) (q (w 0xbbc218472f84de 0x12a41a4478985e2 0x1e560e4802a8953 0x9aa3d1c0f3112d) (w 0x5740154833865a 0x212a0aec223001a 0x1f2c00648418ec6 0x128402085069097))) (q (q (w 0x120424f874290d7 0x1e8c1e748958cea 0x17400648a58792 0x212e425801e80bb) (w 0x642453c0a3015a 0x122c247844f0692 0xd261658731003a 0x22b6227818b0919)) (q (w 0x106c40187bd1125 0x22a41c788a5061a 0xbc44358349058a 0xbbe3c7889505de) (w 0x6421a4c2610495 0x1e3c214848f1146 0x22942f8838f000e 0xc5416486cf079e))))) (q (q (q (q (w 0x11fc0e8801b003a 0xbbe43582ef0906 0x18dc32e82390dbd 0x15432f86251092) (w 0x19c02f884a862b 0x1cb41c7840b062a 0x1cc443582b5114e 0x11cc17883090906)) (q (w 0x10a6177835b0cea 0x17c00f873b0019 0x42c401406780ce 0xc54033838e8cbf) (w 0x10a425f84870cbe 0x19d424182f108e6 0xbbc1ad83090e62 0xa6a033c86b056a))) (q (q (w 0xbbe43181cf0082 0xc52033c0670e52 0x102c3c44315841a 0x128c08f818b062a) (w 0x122c248885d0942 0x1cc400e847308fe 0xda439482cb0592 0xad403384d709b6)) (q (w 0x47e09c820c80cf 0x1e4a0c5c4b70055 0x17bc32742c9821a 0x8ec30743158cba) (w 0x6d42484429845e 0xf7434441b58916 0x12fe01c800c8907 0x175e38c80c50bad)))) (q (q (q (w 0x1d442e6c5cd0cf1 0x6840c0465f8cb2 0xf220d0c24b0492 0xf9236fc30d0812) (w 0xc3406d47298252 0x60c0e1819681b7 0x1cee18687ee8387 0x229c07484bd086d)) (q (w 0x195a3c4c40b0e5a 0x323f7c65b07ba 0x1304150403d807a 0x212e03b802a9093) (w 0x1b3a435c88700cd 0x13ba2cdc3690b36 0x19c435859b05e2 0xe94277459b8082))) (q (q (w 0x19c361886a910f 0x5860b082229127 0xa42518191091d 0xd6c2f8841b000e) (w 0x7418e83c9079e 0x11ec02186750036 0x19c43583690b36 0x208429940439126)) (q (w 0x7d40c7825c80cf 0x17c635782568b37 0x7d43bb46af878a 0x13641e287568eef) (w 0x1ddc357889c878b 0x1ddc40680410086 0xaa357c0430082 0xdbc1ad873b036a)))))) (q (q (q (q (q (w 0xcd41a084c88e77 0x203609786308eaf 0x1cea0dec1570379 0x1abe35782ab055a) (w 0x21ae31d812f0c4d 0xaa449c795053d 0x10d244ac4090816 0x61412e48a3872e)) (q (w 0xefc43185f103ea 0x104021831d0596 0x14ac27e40438d5e 0xac20983fb0cfe) (w 0x1a6406d81b5092a 0x10c15686af077a 0x36e076829c8087 0x65a076c7b310e1))) (q (q (w 0x4f609e8185839e 0x218c1f7804101d9 0xc7423d82cd07ce 0xb32020c6af0086) (w 0x1ddc09e404388f6 0xbbc35740ed8312 0x1cc4407838a827b 0x10442183eb003e)) (q (w 0xc7409e82cb06de 0x3a421c42ef8d5e 0xbc444682ef0166 0x1cc41e88009059a) (w 0xdbc020884307d6 0x1abc18e813d0596 0xac05783d08083 0x7442340b386de)))) (q (q (q (w 0x14c42ae81c0827b 0xb3624c85308597 0xe341c980650759 0xbc61f3838c85df) (w 0x1f32175c3e905d5 0x125437343bd894a 0xbcc21a43ef84d2 0x95a179c2eb086e)) (q (w 0x7dc408452b8162 0x1abe20886c68abb 0x215a363c8630e59 0x1832373c25b0aba) (w 0x192a398c239047a 0x75c123472f8e5e 0x5fc36d47cd84c2 0x1604302824709fe))) (q (q (w 0x1b6e05383ca8b03 0x203e31d822f0c91 0x160628d82610b01 0x32349c3690d25) (w 0xe74349481180ea 0x210e02f87e08d27 0x892423c357003d 0x44c391485790da)) (q (w 0x51416a84628e47 0x100402544638006 0x2742c284f68097 0x22361ee88718eb6) (w 0xbc2414c1951051 0x1092178c369072a 0x167c34e834701b2 0x118a00bc0170d5a))))) (q (q (q (q (w 0x99440c44258b2a 0x117c19581a284cb 0x1b0441084fb01ca 0x10fc2f186e30bd6) (w 0x1f043f680048b2b 0x14a415c859308c6 0x99422c86ad0a4a 0x17ac36086f3025e)) (q (w 0x118e21f85e50b82 0x164e18483e9063d 0x1f2c2cfc6ab0019 0x44417947ed8312) (w 0x12541ac87bd003e 0xebc2ca84ff05e7 0x178c371841f07f6 0x1dc240cc3590b26))) (q (q (w 0x20620a3c1470932 0x138424088198082 0x12c2128534914b 0x179435b83ff0802) (w 0x17ac3608147087e 0x109622685aa8097 0x12e173804b0cf1 0xd1c27b80bf084d)) (q (w 0x14c4356859d07c2 0x19bc1ff84010d3a 0x16f437982e70096 0x17ac36081470bda) (w 0xd1c213404b8bca 0x13dc1a3c59d017e 0x10041ee8531064e 0xb9c33c842787fe)))) (q (q (q (w 0x16f42f186e30de6 0x1b040a385e50bda 0x12c11e866b0bd6 0x12e27088a50902) (w 0x153a2d5c81909c1 0x14c421386ad0b3a 0x1b8c2de88210d3a 0x178c2f686f30d82)) (q (w 0x13841ee85e50bd6 0x16ac31683ff0802 0x1204173804b0c4e 0x109e02085928097) (w 0x13fc0ce81a502d5 0x12c33d419d8f9e 0x6960f488668097 0x178c37182f309f9))) (q (q (w 0xbce1ac842709c2 0x9a442d81111125 0xd6427e8501092a 0xbcc20584090bfe) (w 0x1204179c359084e 0xf8c191454f8096 0x69432d87bb0647 0x146c231888d0c7e)) (q (w 0x17942f685bd0de6 0x178c371850104d2 0x138c37284970b57 0x1204173804b0a9e) (w 0x3401d82128f9f 0x146c231888d0c7e 0x1b8c2f685bd0de6 0x178c2f286e5092e))))))))) (q (q (q (q (q (q (q (q (w 0x11341e8813b09c6 0x220426b84d9089e 0x1f3c00d801d0612 0x12c2a786e5092a) (w 0x16aa109c48105ce 0x98c3dd45ab85ce 0x13dc44682570cb6 0x16f4379851b08c6)) (q (w 0x140413485e50bda 0xf4c1df85e30dc6 0xd54440831f09b2 0x16ac00d801d0612) (w 0x125424b80410426 0x120417384e30dca 0x16aa109c54f0096 0x12042f186e30e02))) (q (q (w 0x18fa1dfc04b0a9e 0x113c09d888d041a 0x6c00e888109b2 0x16f427e8495077e) (w 0x17b428d86f30dc6 0x153c02585e50bc6 0x84e27082130472 0x5a1dfc6910f75)) (q (w 0x1d6c0a384638e02 0x146c36086e30b7a 0x16ae2f585e30bda 0xb9c109866f09c2) (w 0x18a42a7804b0902 0xf7c0d480168427 0x16f43ad84fd0a02 0x178c2f6851b0dc6)))) (q (q (q (w 0xbcc27086890906 0x12c109867105ce 0xf0c247404b8902 0x1a52109c8630312) (w 0x7a4109881d0fda 0x229c44742f387f6 0x1cb438f88430fc2 0x3b40e781b28787)) (q (w 0x227a076c8630426 0x1a540e781890f96 0x6ce1fd82f301da 0x219c109c7530d61) (w 0x6cc24a84ff04d2 0xd1c35641b387f6 0x19e4200869d0a62 0xcbc37982e709ee))) (q (q (w 0x16f41fd83c307a6 0x1b040a385e50bda 0xbce27f84950bd6 0x18dc32d878d04bd) (w 0x1bcc27f82f300aa 0xefc0d1425f8bca 0x394011858b04f2 0x13ec22f87470656)) (q (w 0x1b040a381b304be 0xebc2f285eb0de6 0x120402583fb1106 0x17fc2708041087e) (w 0xfb418f40238c52 0x6ce1848355058a 0x12c0d980230cf5 0xbc424040238902))))) (q (q (q (q (w 0x4dc2cf425f8082 0x1ce400f85b5032a 0x17bc3dd864d016e 0x4de13481a50cb6) (w 0x16f428d875b002d 0x178c37187010bda 0x1b8c2808701026e 0x17ac36081470bc6)) (q (w 0x1f8200bc2e709c2 0x219c07681d30d7a 0x18fc32d812f0472 0x7dc203848a81db) (w 0x6cc433877709b2 0x9a42d580ec826f 0x1b8c27e8501092a 0xb9c2f285e30aca))) (q (q (w 0x5c27080550366 0x6cc011804104be 0x118a00bc4810096 0x1b0437185bd1042) (w 0x178c2f6851b0eb6 0x3b617384e10bd6 0x140424a8269026d 0x7bc433413789fa)) (q (w 0x3b4316419584f6 0x12c011825f002e 0x4541e140178902 0x79c1e9829d0f3e) (w 0x69432e8315013a 0x16f43ad850104d2 0x17b428d84950dc6 0x8f427186e50bc6)))) (q (q (q (w 0x1a2402086930c3a 0x178c371813681db 0x190432e823909c6 0x5c31780ed00aa) (w 0x120402581b304be 0x218c34a40178046 0x9f413f802a8047 0x5e00b867c8097)) (q (w 0x164a076c1f70a55 0x4cc006411586ae 0xe2a09bc1970aba 0x4da0d2c4d70782) (w 0x6ce0c481cd0d56 0x63c2cd83ef0919 0x2a426b84e1001a 0x7c38f86bb095a))) (q (q (w 0xfec00b81b305d6 0x6120d9c041022a 0x62409b41858266 0x4de09e81cd0e3e) (w 0xc3c3f883bd0165 0x2a4373425f889a 0x124426b850284f3 0x9e41fc83091012)) (q (w 0xaa13cc3fb04be 0x340fb852b0662 0x34405483d1061a 0xfe418485028153) (w 0x63c0c683390152 0x2a61fd825f04f2 0xf1c27f826904b9 0x135c2468491092a)))))) (q (q (q (q (q (w 0x63c19c41f789b6 0x97c05484ad03ee 0x138409b85e30dc6 0x2a600b83fb0366) (w 0x3209bc78d00cd 0x8c0c4825f0aba 0x8c0c4818507f6 0x2a600b80a907f6)) (q (w 0x1baa0c2c3091011 0xc3c24541b38216 0x44c15141f7889a 0x9e63c784c884bf) (w 0xa8a178c10b085a 0x5c0e682f1039a 0x8540d7806a85e7 0x640d9825f0386))) (q (q (w 0x6ce1fd8139039a 0x4ce0998187032d 0x1d4431c871b0c75 0x1234093843d0cb2) (w 0xac3c781830386 0xdc41e586df015a 0x1c7c0e68133001a 0x12944298436830f)) (q (w 0x113c3e587f1097a 0xcae1fd871f001a 0xddc31d880f0e51 0x107c0e1812708b2) (w 0x1f5c42085230cb2 0x1e3c0c1848d087a 0x1b7c41c80ad0056 0x61c19583710796)))) (q (q (q (w 0x17942f185c10aca 0x641fd847f075e 0x2a400b84e10366 0x320c3c5f505e6) (w 0x60c0cb41b38266 0xdc41e580ad035e 0x5c0e681390366 0x4ca0c1c13d0e3e)) (q (w 0x1c143244133839a 0x1f5c32c8547101e 0x25c41c80ad035e 0x4cc00683710796) (w 0x4f438f80190306 0x15bc37185e50a72 0x61c00b84e10bc6 0x218200cc0a907f6))) (q (q (w 0x15b438f8789112e 0x2b61b4801d07ce 0x7340d981bb0535 0x1972099c1390e92) (w 0x18fa09bc637026e 0x190209ec65b0ea2 0x4dc3a8826300ce 0x13dc09e83ff0802)) (q (w 0x1bcc36086e3026f 0x13842f285eb0bc6 0x2b400b83d30266 0x2b61fd80a90032) (w 0x4ce38f81cd0365 0x1cb4099803b0fc1 0x640208017015a 0x1294456401987f6))))) (q (q (q (q (w 0xeac0308210815b 0x11fc4568107086a 0x113c3f881eb026a 0x10dc08783aa8267) (w 0x3409984bd0862 0x10408a801f08fe 0x43e1fd82eb0e3e 0x43c099c3710db5)) (q (w 0xfec08a82eb003e 0x30c2c2410f8082 0x195432b82bb070a 0x1c8209ec5e50d6e) (w 0x1b420c1c00b089a 0x19bc21f82bb104e 0x1adc2e086890cce 0x1004033867a830f))) (q (q (w 0x4f4131818707fe 0x179437983d309ee 0x178c37185eb0d82 0x2a400c810f03f2) (w 0x14b2087c01708fe 0x4c417485510bae 0x10fc15d81170da2 0x1a24333866f001a)) (q (w 0x2b401541178b82 0x832056c44f0fe2 0x34098c13503d6 0x29c22e413d8306) (w 0x61e1b883cb0792 0xfec00b810f027a 0x14c2087c0190152 0x14942ca80d5065e)))) (q (q (q (w 0x19740068821015a 0x1b8c2f586c1075e 0x1dac327413d8bc6 0x148c2c0843f04de) (w 0x136c1d5863d03ae 0x28c21a83cb06ba 0x3422780ad020e 0x107c2f183fb027a)) (q (w 0xbac00f8133016e 0x60c02083fb022a 0x75c2ca8580816f 0x17941d78689022e) (w 0xf740338670820f 0x35408383ff0d22 0x1bcc006844f015a 0x1b8c2f586c10bca))) (q (q (w 0xf4c3f781870bc6 0x1b8c08780b7026e 0x17ac2f186f30d82 0x5c23f81690bca) (w 0x2a400c818307f6 0x2b400640b789c2 0xc2400f80a3014e 0xda443186c70792)) (q (w 0x2a41fd80b70306 0xb3427f40198032 0x100434883bf0a4a 0x6433e40a387fe) (w 0x29e1ab84268033 0x17fc28082690e39 0xe0a00bc019002e 0x63442940198402))))))) (q (q (q (q (q (q (w 0x1324383829f06a2 0x5e00b867c8153 0x5d2056c2010e31 0x1c03540b78272) (w 0x15943e1857e820f 0x9f414f410f8b82 0x724252842a822b 0x4ce181831e822f)) (q (w 0x96a09bc04b04ad 0x5c33f413d83ea 0x1f0443b850e802f 0x1bfc19682d48307) (w 0x14920a2c145088a 0xcc02c41878306 0x5460a88872832f 0x59a0d7c4d30701))) (q (q (w 0x320d9c1b10246 0xdbc21241bb80b6 0x7ae357884e8387 0x80624684d904b9) (w 0xb36226830f0e75 0x16b216ac111086d 0x4640c342e98472 0xd8412482470172)) (q (w 0x1b441bf838509a6 0x17cc2be85a50576 0xf7427b85f90b86 0xa2c0f540b9887e) (w 0x5e00b85db002e 0x18a40c3c2330c95 0x3a6074889683d7 0x122a179c1cb0531)))) (q (q (q (w 0x3a41c7432b861a 0xf9c2b683971146 0x8c40df40e986d2 0x12fa0dfc00f04de) (w 0x1d7c26e81b7089a 0x272198c12103ce 0x14ca04ec6910146 0x57219cc45f092e)) (q (w 0x1dac3f881e710da 0xea426b837106de 0x11ec27781e70662 0x28c211415d88fa) (w 0x1e1428b854d0206 0x173c36085bd0c0e 0xb4c29940a38d22 0x40e21f81470672))) (q (q (w 0x2152169c7850c52 0x108c06b864b0292 0x18142b981030802 0x35e16986090b7a) (w 0x18a42e686910146 0x1a4416940a388fa 0xc9c13180b88207 0x19ac325814704de)) (q (w 0x1b8c2de87850c52 0x17e42f985fb0b96 0x272051c47d0146 0x1bcc2de86070b9a) (w 0x19e42e485cf0d82 0x18a42e680d6813b 0x2e623e86790d22 0x18a432582310e5d))))) (q (q (q (q (w 0x27405c85f90ae6 0x199423e86790146 0x19640ae809d88f6 0x11f432c8055002e) (w 0x32051c0170e1a 0xdbc3f980b9823a 0xcc439c888706e2 0xbf407a829c81af)) (q (w 0x57608983a50126 0x192c30b82bb037d 0x19940dfc6290cd6 0x35e00a80d702ba) (w 0x10d403a83eb00d9 0x44c1d28093012a 0x57623d847d002a 0x984169c2370ad1))) (q (q (w 0x19ac30b863d03ae 0x10fc23e815d0c52 0xbf407a884882bb 0x44c1d280930872) (w 0x6fc23d847d002a 0x35c332847d02ba 0x196400b847b08fa 0x181408140a38146)) (q (w 0x15d42b986f30d82 0x9bc11886870ae2 0x19e4314864b0c2e 0x11f402a83310f66) (w 0x28c07483690e1a 0x11ec3328659002e 0x19ec386867f002e 0x49c02288a08147)))) (q (q (q (w 0xa140b2822281af 0x32074c1e7004a 0xe6c277405f80be 0x57617083428207) (w 0x6fe11582370c1d 0xce615d82af06fd 0xce2051c0a309d9 0x1afc1074339887e)) (q (w 0x1aa1a3c1d309a6 0xa8a035c03b0192 0x18a2064c1d10efa 0x8dc3fc436f85a6) (w 0xdde1d284f286e3 0x12421e0c0cf01f5 0x6821e1c1b50ffe 0x113c36a402f805e))) (q (q (w 0xfbe1b4885e878f 0x2da1a4c1d70691 0x3e444540b78396 0x1096051867c880f) (w 0x104c213c7690055 0x11f438144118822 0x1542f9834503a2 0x19e42e6865f0b66)) (q (w 0x7e41fd84110cfe 0x10c61d385e6885b 0x10b6212842d0cb1 0x19941b780c909e1) (w 0x9840eb8617109a 0x18a416986648193 0x32423e847b0c2e 0x1ff2064c26103ae)))))) (q (q (q (q (q (w 0xac03681c90506 0xbf404a809300ea 0xe94218847d002a 0x19ac06483770226) (w 0x10b4205840903f2 0x19f43d58659084a 0x1adc1a3857e80db 0x25620880a28127)) (q (w 0x32619884d70fe1 0x36e05180f901b5 0xcd433f809d0985 0x25406d841b0682) (w 0x1d94064409d8146 0x28c06d841b013a 0x19ec31e8659012a 0x6b40b3406d80da))) (q (q (w 0x19f204ac17d02f2 0x7743d7406d80da 0x72408b82a2813b 0x28c204840b0056) (w 0x36e22688148193 0x108a059c30f0165 0xa4428441018202 0x20a42ae42918826)) (q (w 0xac057825a85a7 0x63c1de848d0946 0x9da1b7c1e9089e 0x14bc1bf81e103be) (w 0xa4401541e18b4a 0x226213bc28f0d5e 0x1d41d4428f861a 0x13bc06d847b001a)))) (q (q (q (w 0x219c0c2822509da 0x137c03681ef04f6 0xa4623d84ec830b 0xb2a157c2af0a21) (w 0x1dc40a38787092e 0x15542e4860302d6 0x4bc1158149021e 0x192c0ea87650c52)) (q (w 0x19ec21f866b030a 0x1aaa0c2c6790cfe 0x1d94169800d1052 0x61431e870b06de) (w 0x1b413b84df00da 0xab441e406d89be 0x7d4289418585f2 0x71c0ab817a83eb))) (q (q (w 0x724141829a8457 0x9401380b284ef 0x3b42cd800c8167 0x5f2059c0b3015e) (w 0x70c00640ed8026 0x10c10080b10eee 0xaa021c18d014e 0x136444a87f10166)) (q (w 0x7a053c0a710ce 0xbac21b81110266 0x2c61a887bd0082 0x29e03680a709d9) (w 0x132c08a842f09d5 0xa417180430392 0x29c25280a700da 0xa5c17584368087))))) (q (q (q (q (w 0xd4420484cb039e 0xac44a84a30162 0x1b4021827f04fa 0x1b4426806d0192) (w 0x1b635884dc8087 0x10a053c1890919 0x11a410740b18f6a 0x32614387b08167)) (q (w 0xa62099c675091d 0x73426341c38212 0xa5e03282148403 0x5f2156c3450e79) (w 0x131a0bec1cd0272 0xb1c24783190356 0x7b410741cd8cea 0x6f60e381bc85a7))) (q (q (w 0x18f21a2c4110e19 0x59a1b7c64b045e 0x58a1bbc83b023a 0x174c26243a58246) (w 0xf0c21e8458877b 0x240404411824e 0x54c0bc42e585ca 0x34209c081026a)) (q (w 0x3d4084829c884b 0x7b40f38081085b 0x9417241ed841e 0x7a172c1670052) (w 0x43418c843990ea 0x443c982fb05f2 0x5ec2d48298887b 0x11160148025038a)))) (q (q (q (w 0x5ec14c822102cd 0x2240f64221888a 0x5640e2817a8113 0xc64179801e82b3) (w 0xb6403082fb05f2 0x3d4084800d0f26 0x440aa808900e6 0x1a94040407388f2)) (q (w 0x19402d8337030a 0xac16d843d05f6 0x4423c815900e6 0x72c11040738112) (w 0x61625f82bf003e 0xb5c015822b0101 0x104c25f818505f2 0x4402d8061010e))) (q (q (w 0xb920c2c0730112 0x20ec0bd813502ae 0x10f40398011038a 0xb4c21240738112) (w 0x10f4039802b05ae 0x1ce0448011030a 0x1cc08480f50df5 0x20404382d280e7)) (q (w 0x224008842d05fa 0xbd20abc75f0103 0xa6415f886d05ae 0x12fc09c8173003e) (w 0x18404381310e72 0x224039808102ae 0x2dc00f40738022 0x21e03082c88103)))))))) (q (q (q (q (q (q (q (w 0x22620b83450835 0x2de09a81510055 0xbec08e82d70019 0x7441a7817b1076) (w 0x24402d847f0022 0x20ea098c0730022 0x7a0a8c1390396 0xaa404a813906aa)) (q (w 0x3416c802b0fae 0x21c0988109016e 0x1e6c008809100b6 0x7a048c47f00e6) (w 0xaa417c831902fa 0x564015409588fe 0x1e6c084801108f2 0x24404a813100e6))) (q (q (w 0x21e00880870262 0xd5417b82bf0019 0x440be801f0022 0x11fc00880b70123) (w 0x20dc1aa84c6812b 0x10e40e2847f02f6 0x4404a805b0056 0x441bb817a812b)) (q (w 0x2dc14281c2816f 0x4c6012847f03a2 0x1cc030810d0ef1 0x7443af80b6821b) (w 0x4c404a802908fe 0x22c3754095821a 0x1bfa045c087012a 0x19f433d84e10da6)))) (q (q (q (w 0xb3c0e883b90282 0x21e04383a70116 0x22e26c84db0565 0x256043847902a1) (w 0x2de1aa84a7098d 0x16c04882d90171 0x2dc0158109011a 0x7c0e8887b1076)) (q (w 0x11e40ac8155012a 0x44039810d010e 0x1ce07b808880b7 0x402043c0d70705) (w 0x47c00f409187ae 0x2de43c866a812b 0x2ca05cc67f068a 0x19e201cc20f0072))) (q (q (w 0xc43a240b386f6 0x7fc3e4857e8063 0x145c29e803100ae 0xd7c3f580c30a4a) (w 0x11fc3b940318de6 0x524418405783a2 0xaec30940d78466 0x13f40d485008203)) (q (w 0x80c0618558821b 0x47e09680010ff6 0x4c632c81dd0c95 0x18a433283710cd5) (w 0x111c36c41398c2e 0x55616d85f682a3 0x111c25386010ea9 0x10d41ac83aa82af))))) (q (q (q (q (w 0x11d40a84159886e 0x9fc14f417382b6 0x5f61ab84c282f7 0x111c26383130915) (w 0xdac0064185893e 0x70e09a81a986da 0x194a04ac79f0129 0x9520e2c621046a)) (q (w 0x136c10641cb84fe 0x126413884fe83db 0x4f60c7813c83ff 0x16ec2d2882f0fd1) (w 0x8ce14687e48443 0x9560ee877f0f49 0x71c11582ed098d 0x11d423688650056))) (q (q (w 0x4fc0bc41c782b6 0x71c16f80130402 0x1c3c225846d00ea 0x1ba407a846b0d96) (w 0x1d60ad84750ede 0x22209fc40f0055 0x103409f41798682 0x4060808614827f)) (q (w 0x71e08983a30875 0xa82100c1c910f9 0x1312115c1c90512 0x320d6c1b9035a) (w 0x224286407980f2 0x15cc44241b98056 0x4e609c863c84e3 0xac03b82850f61)))) (q (q (q (w 0xace1ba813880ef 0xa720c5c4b50315 0x12dc09f42bf8502 0x1f2164c5090a0e) (w 0x1fac30c403f807e 0x1c03d407d8c2a 0x1e00380b480f7 0x32004c0090169)) (q (w 0xec006402d805a 0x2ae055800c8077 0x1f4a006c0a50019 0x12bc3a140a58d2e) (w 0x8ce0f78232816b 0x732169c0ab0be1 0x6a426e41cd894a 0xb6e085843685af))) (q (q (w 0x38607080e50c85 0x39626784d3021d 0x43e0ed804d040d 0xc635b80310fd1) (w 0x108a16fc4011025 0x139a06cc40101b2 0xa6a172c3e300a2 0xbce0e882ed850e)) (q (w 0xbd609f84b90b71 0x1d0217bc1130541 0x1a217cc12d01ca 0x3d403d42fd873e) (w 0xbd625d82f480f7 0x1fa2189c45506f9 0x202a19bc5850186 0x754071434f88ea)))))) (q (q (q (q (q (w 0x1bd41324355845e 0x1f04292436b89c2 0xaec26786c5025a 0xdc6235822286db) (w 0xdde38084970fc5 0xf601e80ef0011 0xf601e80ef000d 0xa6c08881cf003d)) (q (w 0x79c42b40ef853a 0xdf61ec803086f7 0xe9e1ec835f0a31 0xeae23a815b08d9) (w 0x1fd21dcc12f0339 0xf6c3c543d78576 0x7441ac84cc87c7 0x1cdc1a08072881b))) (q (q (w 0x11c413b80c90e4a 0x1834118863484ef 0xa0416441bf837e 0xb2614382c8881f) (w 0x4c433d83d90671 0xe8433284f90172 0xe5c33583450cee 0x13bc17a840f0592)) (q (w 0x164000802e8593 0xac20383c4805f 0x226c11983cf0f52 0xda43ae85211112) (w 0x6520f7c1ef01b6 0x11620cac1ef07da 0x21e2e086b7010e 0xc420f7c05f041d)))) (q (q (q (w 0x8ce2468491067a 0x5ea078c0f1000d 0x113c119417b8216 0x212c112400b8016) (w 0x78c291422582c2 0x2241e442f58886 0x50c10e431186b6 0x56c052886e8673)) (q (w 0x11d400b40a588f2 0xe8605786b8867b 0x97a08ac1150055 0xf6c37b43c58392) (w 0xe7c1cd80ec880f 0x3b6278847d03a2 0x75c21f80b70afd 0x19c43f58682816f))) (q (q (w 0x1ed43798261016e 0x8405040b78162 0x16fa209c4d5081f 0x3b43114417845a) (w 0x1f3401b84128837 0x1f32209c26f013a 0x28401082730302 0x104c20d8521005a)) (q (w 0x68404b83cb07f6 0x14b428b855b0a92 0x49c097812d08a6 0x1e34370853903ae) (w 0xf4c16680b706d2 0x606379826109ee 0xd0440d81910265 0x7418883ef06b6))))) (q (q (q (q (w 0x19d40e686cf0036 0xe3c020839b058e 0x60410480450726 0x75c1218369059a) (w 0x13dc1e980b70aca 0x18aa020c6f304c2 0x82401782370eca 0x159413081d70ec2)) (q (w 0x18aa0c0c3750a72 0x604093812f01da 0x14b428b855b0a7a 0x1e3437080b70082) (w 0x18b2020c6f304c2 0x3b6093812f01da 0x18b2060c2370181 0x3b43b080c10eca))) (q (q (w 0x2dc2b282610082 0x188c116860a8083 0x2da060c1f9037e 0x1ca020c0410d86) (w 0x1ce28380c9096a 0x123a020c0410cfd 0x1f34044817f0676 0x2de283826901f2)) (q (w 0x326164870d0942 0x32205bc0b70a09 0x2da020c0410a72 0xd2205bc4a10a72) (w 0x3261d987bf0232 0x4fa05bc493016d 0x13543e640ed8456 0x75c064880682ff)))) (q (q (q (w 0x1bcc13084f70a72 0x1c24207811a8193 0x15fc05080df0f9a 0x14e40eb8379009a) (w 0x1bcc132826109ee 0x156c01781a107b2 0x145c29685490a7a 0x31429c81d70e82)) (q (w 0x824379826109ee 0x1360eb856504c2 0x13402387c90a49 0x1bcc27b80c50afe) (w 0x15940eb82610412 0xf2c3d48088808f 0x284342841f01aa 0xf4c04b83b307ca))) (q (q (w 0x145c2a4867306ba 0x16411d867c809b 0x11c1bc80330a76 0x13dc06287610082) (w 0x75c13082090de6 0x1e401540478aca 0x744436829a80b3 0xd4425184c2818b)) (q (w 0x5e3cb80168237 0x19b40c0c7bb0761 0x8ec3ec878309c6 0x13dc2b281d700fa) (w 0xf9203ec6f304c2 0x8ec3c184e30302 0x98427b856503ae 0x32429441818de6))))))) (q (q (q (q (q (q (w 0x60430c81bf87b6 0x13dc00b807d06ea 0x11c02086f304c2 0x74431840178642) (w 0x11c3c7812f0992 0x107c00b8041004e 0x203200bc3510236 0x6fc27b407d867a)) (q (w 0x46e02386f304c2 0xf920c0c56505d1 0x159410283790236 0x13dc229857f083e) (w 0x75c02386f304c2 0x10a40628628837f 0x31409481be818b 0x1bcc13084f70302))) (q (q (w 0x10433e80170aca 0xd40708416802f 0x90c3b680370142 0x1524020853903f2) (w 0x13201ac2610a2e 0x4b416681a1005a 0xd4328817702a6 0x18c422981d10afe)) (q (w 0x1e34296855b025e 0x1a2c1d7807d0fce 0x14e40eb861f0f42 0x13dc1e98047024e) (w 0x1bcc020801704c2 0x2843718784806b 0x1cd409681a10bc6 0x14b41f285490ab6)))) (q (q (q (w 0x75c11d87830a2e 0x13dc02385390aca 0x185c026c6f304c2 0x49c0bb8153005a) (w 0xcf41d781d1008e 0xf4c1668035106a 0x10400b826109ee 0x132016c3750de6)) (q (w 0x156c2bf802f0066 0x145c29684530a7a 0xb421482050252 0x14e42b281d706ea) (w 0xd413084f7008e 0x132016c6f3075e 0x1854017c23b0dfa 0x186a019c56504c2))) (q (q (w 0x115c01983dd0b8a 0x13dc02386b7005a 0xd43798261002e 0xbc30c402d875e) (w 0x13dc2a183750aca 0xb408d86f304c2 0x5fa00bc017006a 0xdc050802101be)) (q (w 0x152429c81d70342 0x984296855b0a2e 0x9cc050402d808e 0x408c82470496) (w 0x114c2bf811b005a 0x14e40eb85170a92 0x19e2000c261008e 0x18a413481d105ee))))) (q (q (q (q (w 0xf8405e81810492 0x9840eb84f70002 0x600b85390de6 0x92408982690539) (w 0x75c1f080bd0d16 0xbe020853904c2 0x8142bf8379032d 0x9bc09784530482)) (q (w 0x14f4041856503ae 0x401785170af6 0x1bcc13084f7002e 0xb42bf4033808e) (w 0x14a40eb84530192 0xcc3e68119008e 0x1bcc13084f7005e 0x400b80470a72))) (q (q (w 0x5e1ca88028003 0x605b80010cfd 0xc3c166838b05d5 0xc94211402d889a) (w 0xce08280d2805f 0xd61c982b50821 0xf201bc2c10721 0xb041c6403d8f22)) (q (w 0x11e0e1882a8083 0x1361db82450a01 0x18a203ec6cb0665 0xdf438a40a180b6) (w 0x136c0328036816f 0x3e420e40378fbe 0xf1414e813f052a 0x1961d18113107e)))) (q (q (q (w 0x1c8a050c1870141 0x1e02062c11301da 0x6ac14c4037806e 0x1964064c27d0eea) (w 0x138c2f186e30bde 0xfec32580a10cfe 0x1024205802b0226 0x9bc071821a81c3)) (q (w 0x1b8c1d7865903ba 0x66427185e30ade 0x44c20f867f0192 0x86a064c64b0142) (w 0x77433f87d104de 0x19642b786e3075e 0xe82076c4e30bc6 0x46606a80ed03d2))) (q (q (w 0x7cc01681a50a05 0xb6175802b061a 0x23c414887f04b5 0x10ca047c1e9042a) (w 0x464015834d005a 0x324050864b083e 0xb608980e10746 0x3b433f813101c5)) (q (w 0x178c371856f005a 0x107c32580a109c6 0xfdc030808e805b 0x16c1ac880300ca) (w 0xe8c01b802d0226 0x4ec1b98120811f 0x74016805b0e16 0x23c1a981c707e2)))))) (q (q (q (q (q (w 0xb4047835300ca 0xde1ce8036805b 0xd8c3ea80710671 0x1a742a086290e8a) (w 0x16f42f283df0a6a 0x15bc3e880e30bda 0x19e427285e30dc6 0x13942f286b7068e)) (q (w 0x20c33f866b0b9a 0xb432580a100b6 0x6ec402402d806e 0x4240e78009000e) (w 0xa0415f87910536 0x1a02003c3450de2 0xfec211866f0062 0x72401584ab0a16))) (q (q (w 0xa7414d80fd0212 0x17b42de85e50a86 0x1a1a004c083068a 0x15bc3d2814110ca) (w 0xac32c84e50bc6 0x2413482890516 0x16c06284e5000e 0x284325802d006e)) (q (w 0x2618a868e800f 0x1ea016c0f302f1 0xc636b881f110e 0x16e113807b0445) (w 0x19605786b10d71 0xd6c431818904b1 0x1940578369061e 0x136c023406584fe)))) (q (q (q (w 0x1ee02f838e808f 0x2112047c1e70f01 0x16a050c05f01d2 0x31608e805b83e2) (w 0x26604c85b10121 0x222064c2310d69 0x1ac2070c029004a 0xa1c03940e98116)) (q (w 0x13fa039c7690592 0xf42c640ed8e2e 0x227a01ec55704f6 0x740e781890016) (w 0xd440bd802a8017 0xfec38640f38992 0x1f1c01688228213 0x1232016c2c90de2))) (q (q (w 0x4660b381b3094a 0x37208dc4d7071d 0x108c33c40dd8472 0x17f2093c6090b7a) (w 0x1e3c0c481f70426 0x1941b4802303ea 0x10c1b483308253 0xfec09480b0825b)) (q (w 0x152094c4f90f4e 0xfec051413f8eca 0x4a43da84f90f4e 0x28e1fd870d0cfe) (w 0xe9208ec11d02c9 0xaf422c41298362 0x59e3e4845882cb 0x2c20bdc1e10a69))))) (q (w 0x48c247417f86ea 0x130c0d6808502c6 0x11c43b2849f02a2 0x48e39f8646810b) (w 0x5ea042c2910109 0x1cfc334843f105a 0x1e1c1fe810d06be 0x54633c83dd0cfe)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27984879669),(2,218257487577106),(3,905323592807555193),(4,115461787755116711727906910),(5,981887535184978088),(6,873801142919995547),(11,1013430876733251744),(12,102761830983068566870712357),(17,999919528095211692),(22,140204444180661),(23,12988021090698809376800),(24,9187491959240977072291),(25,990879339733270676),(26,881479806750528402717960085652),(27,117111478722713),(28,64079746962663132638675095),(29,106663500800149),(30,14631264439),(31,124257028997271),(32,8117540287063797604547),(33,136904634491092),(35,959382731254735001),(37,13825990843),(38,7748737161488986760129612878422075),(39,11363446580123690835993),(42,1144037462735388731),(43,130856984846505),(44,7600932357313037353111),(45,100616455348376),(46,959373384130732181),(47,959373385405841557),(50,120410818961567),(51,115465624213967644983017500),(52,878300893853974677),(53,116558635663509),(54,124258908389563),(57,9408961000357890547880),(58,8523269560998917718185),(59,8486430116046624325785),(60,873798943896756375),(61,66498890031626629506572450),(62,8560329705973458854046),(64,7527086826525925015688),(66,136904701640886),(67,126037269018361483487756356),(68,123160269275294),(69,909835989534924979),(71,117110270763161),(72,12986944728738532925465),(73,15385399762888564580434),(74,959378882964111529),(76,29319919523413264909443097),(78,4685914399168258334775),(79,7018411948854286449054533474811925),(80,4665481626611654494922750465073301),(81,16711942239),(82,1040455772226904233),(83,130857051840685),(84,1071980419124519088),(85,873801142920011931),(86,36573142359167619555549221),(88,16711901396),(89,15034171485),(90,17114652874),(91,66526561083416),(92,14228111443),(96,819747501359177781),(98,100616388239512),(99,14295916665),(100,93695551328666362029875225),(107,93696437038120666986373161),(108,14094897809208430526495),(109,14698438834),(110,544964695325745172),(112,15034212527),(113,115463853326510728799469599),(114,15384967409075583623204),(115,126940679326662691903455254),(116,909835989534859443),(118,572017632728301606),(119,15101165758),(120,981889733067243675),(121,1071980418923102382),(128,954873082366435352),(129,16711852233),(131,954852741670437013),(132,2089055),(134,210015244501039),(135,11363577186163292930067),(138,927844339387990174),(139,123710024835233),(140,1035952171324334242),(141,1022438076189417620),(142,1035923583082487973),(143,93090387415561549203660824),(144,14094344355),(145,102766074184578679494582326),(146,1071967774472257708),(147,1725001808894197792),(148,100067035119783),(149,297260117878079506),(150,9187514497030457565352),(152,12483739699),(153,130855307092138),(155,113262248476826),(156,7822320306145646018642),(158,12550693018),(159,1144051209583624251),(162,108210888596555718231138339),(163,1612358492499599401),(168,69958372000525794739780100461437820983),(170,1071983720075485385),(171,17114652879),(172,74961702850860255913705624),(174,589328980125760083292073820354),(176,1040435979809603759),(178,107606351877260708141350948),(179,1752095972680564754),(182,11216953493094186385416),(184,25692699261632521009700884),(185,15503646889),(188,131406673731742),(190,130857454805197),(191,16711901269),(193,124835942883499305475727394),(194,127558852649136),(197,17114718366),(202,120410818961591),(205,13624737991),(206,115463336817676664395079716),(207,10920972421984172711944),(209,3542202753600092225566),(211,104465886994595),(212,14295916706),(215,1531274456545517588),(218,15168258223),(219,8486326530506013032598),(220,140202766614686),(222,8781505963632006348969),(226,9371765728147974070329),(229,102816283967647),(245,100066833408057),(246,14161453220),(247,959373385405972642),(250,14094393507),(255,1720444883556589615),(256,12282355872),(261,1720444882751307807),(268,99517749076131),(272,1589870186210222165),(274,8523323608042938187929),(276,855784545655709849),(281,1017933376244957354),(298,29621708125842119395303462),(303,15100936345),(306,208912913965085),(309,1765453939111059511),(312,170982581715006),(315,9408961002007225098408),(316,13960085662),(327,990912328437612698),(328,2040009),(329,1148518521434792089),(331,117110136406169),(338,1459212463790161989),(339,8117526774614708166811),(340,70126184012814281074090120),(342,127555160891473),(343,29622077164319029198209049),(345,7379508369785925312594),(347,195717969240100),(356,17114800353),(357,42884242194462),(358,14765744323),(361,873802793865199775),(362,1013431976714698909),(363,124259109585058),(365,1013431976714698911),(367,12987079838376688607257),(370,4464494916889773056025),(374,17114259632),(375,614085967448973810198726082741),(376,123709890625697),(377,17114259625),(378,227054654545955),(380,1878047777616207907),(382,75263639117312591165358229),(393,762600988545306953025147281458),(401,208912914014237),(403,945892580172066486567167033368),(404,1022576859608056051528337342494),(405,130857052102863),(407,210015244378174),(411,12544195844421924110388),(418,2089179),(423,15973802153),(426,115463853326546462927396895),(437,66526158168093),(438,4464494917440669917212),(439,100067638714425),(440,8560329705972250853542),(443,14094924830806597451855),(445,113261980065942),(446,229254281994264),(453,124258371461293),(467,66526561083465),(469,1071983718196240553),(476,115463336817676664797782057),(478,130857454813357),(479,14020097506503484235835),(480,67103537305263849730162838),(481,124258371453093),(483,15973441699),(491,544985588395819081),(495,14094897809208430526543),(497,208913316618269),(498,432396697558745116),(505,123709890928812),(515,544985586717884445),(518,15101141161),(522,139653010940122),(524,108208232837426736717086790),(531,17114448030),(533,1071980421339021473),(536,16711753881),(563,15571148998),(571,16711999689),(585,2089185),(596,15503851695),(601,15503679663),(647,213859441066002),(650,66524413337641),(651,3285020),(653,3449209),(654,3481897),(655,22884876348),(656,14094360739),(657,227055728476210),(658,3178524),(659,2498588),(660,3244060),(662,3317788),(663,231453774987314),(664,213860246470686),(665,42884040736796),(667,3383643),(668,3416379),(671,3186967),(674,3514649),(677,3416411),(689,31133455732197362363605012),(690,3416373),(691,92367097372725),(693,3357690259822816436249),(695,3383607),(697,3449143),(699,16711852056),(703,229254751731762),(708,2877975834164675854366),(710,12550856858),(711,3252549),(712,3187015),(715,1531278305306255442),(716,3187019),(721,8818566088814734229658),(722,3449173),(723,10403119255),(724,113262516822174),(731,4685936919366223913033),(734,3514721),(736,3416421),(739,544996034964029478),(741,3449191),(744,3187055),(748,1612349146650828835),(750,972894631594852509),(751,67707889651730002742968516),(752,99517346414740),(756,14295785650),(759,1720444882952609847),(826,13624737989),(835,93700237360177264957308984),(840,208913719320605),(844,15973523651),(845,544989436484976690),(846,215509513912350),(847,16711950420),(848,1720444884026351671),(849,104466155479194),(850,8781695141208057634985),(851,544968543952085028),(852,382842255767257109),(853,14698438826),(854,3219484),(856,13020651699),(857,14698569890),(858,93695551328666912121307177),(859,3416405),(864,3481959),(865,16711950549),(866,66527030706212),(868,16040845503),(869,16040911006),(870,131404995608734),(872,1603335349118509092),(875,100617462005910),(878,195719982514212),(881,3383679),(885,1384608),(886,104465887043734),(887,1720444883154198590),(889,3416445),(891,66526627987512),(892,8117540287063797637315),(895,196819494158374),(899,130854635921578),(902,2089182),(904,210022760964158),(905,69827109306430),(906,3407993),(908,544982289659494420),(910,1556649),(914,17114579127),(915,84627500849882925092773908),(917,8560329682332281020552),(920,810731503931039785),(921,499955638966009886),(923,17114710199),(924,12282405028),(927,1531274456948449353),(928,229253677752355),(930,1878051627853299762),(931,13208364209366475661353),(933,121509659377820),(934,7969952806079697199240),(935,1071967774740799642),(938,17114652894),(939,14966972592),(940,89464975092337560468619289),(941,230903952162845),(943,12282405012),(945,102266795630643),(946,2039977),(947,1013431976714739913),(949,100617260621977),(950,11585127268431583174682),(953,1071984269764141232),(955,12752216227),(957,122608298623135),(960,117110136520857),(962,1720444883153936415),(963,1720444883153903647),(966,208913719271453),(967,1958046),(970,13825876126),(972,74961702850860255914098888),(974,819747501359702073),(975,117110136520861),(977,122608030015637),(978,11437260581316170539046),(980,990912328840634522),(981,1884259),(982,136903762026520),(985,16711852185),(986,2040039),(987,2039910),(988,206716306628649),(989,572000037857878044),(990,15973613741),(991,218259165700130),(992,213860716535842),(994,382843903759581202),(1000,115463853326510728799469615),(1001,13020618931),(1005,17114710175),(1006,66527030820914),(1007,13020602547),(1012,186923084324884),(1013,208913316880444),(1015,1008922877246545978),(1019,208913316675613),(1021,1387139475112747028),(1024,995399983804268701),(1026,815246101829664916),(1032,873798943896707223),(1035,210022761488511),(1037,837759151493054619),(1039,104465887043750),(1040,1720571878760570927),(1041,17114710203),(1042,2089147),(1046,1720444883556900943),(1049,14462747292383817719863),(1059,123709085286556),(1062,16711950537),(1064,855784546461147305),(1068,860289794953273506),(1070,1017924578943795362),(1073,121510733455532),(1076,14093884485546027630622),(1077,954862088324022309),(1078,13825990839),(1080,8519557934584655551816016891445300),(1091,16711950489),(1096,7859231810341714550933),(1101,986394983572717723),(1102,8117553791814291906722),(1104,100617461989524),(1109,63475763668198435427893396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438119,get4 s2438119 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438119 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xedc17f80970e9d 0x5442d78097876a 0x1404134835f07ba 0x17bc32c84fd092a) (w 0x54633f867907fa 0x5442d08537012d 0x17bc13484950cb2 0xd7c1ee850109fa)) (q (w 0x25e33c867f07fa 0x14bc04e81d504cd 0x19a4296843f0b0e 0x13dc1db80bb0e7e) (w 0x180c2d286f30a96 0xd7c1ee80970c0a 0x25e33c867f07fa 0x4341db80df0d39))) (q (q (w 0x1b8c29b86ad0a02 0x16842d2875b0b6e 0x191c3278123087e 0xd7c1fe8085012e) (w 0x19fc1ee817f0cee 0xf2042c2910cf2 0xdd432c80978162 0x2ee39c80848163)) (q (w 0x180c2d285970125 0x207c13485010c0a 0x3f410080bb023a 0xf740f382210846) (w 0x19dc1fe835f0eca 0x21427684710086 0x24e33c867f06ea 0x1d9404980550161)))) (q (q (q (w 0x1cc3864055810a 0xea2039c0550eca 0x1cc1ba84ef08ee 0x24e3928054810b) (w 0x5e427684650525 0x1cc04280930a0e 0x1ce02a828700aa 0x208c140877b02f1)) (q (w 0xabc3b181d10e1a 0xd7c3da867b087e 0x185c33c807307ba 0x21602a83450cee) (w 0x3042b588250cb1 0x1541a28677010a 0x21631e861700e6 0x10c42d0873f0cc9))) (q (q (w 0x18f43d581d50a46 0xd7c33c83dd0c96 0x1ed402a83450cee 0x2162039c08500e6) (w 0x1d5c2278193005a 0x1284283848b091e 0x3e40dc870d0676 0x1cc38684a10a0e)) (q (w 0x156426802d80aa 0xaca039c0e30345 0x221c016408580aa 0x19dc1af8765010a) (w 0x77c3e2408582fe 0x124028852f0c8e 0xdfc08084510576 0x1541ba85a50702))))) (q (q (q (q (w 0x15633b83d906be 0x1324049c42f0545 0x1e3c01684ef0392 0xc401c4025804a) (w 0x1ce40f3811d0dae 0xc644387650f6a 0xa8c1fd84c1086d 0x196408880d1009a)) (q (w 0xb2433f813d020e 0x1c44264403980d6 0x73c077809304d2 0x1eac291404d803a) (w 0x4ec2d0820d03a6 0x178402280390fd2 0x17e430287eb009a 0x13bc01880550b5e))) (q (q (w 0xb2433f802509da 0xf641af88870eca 0xb43da80430cee 0x97a012c375010a) (w 0x21b4077402d83a2 0x362018c35706a2 0x17b42de85e30dc6 0x4442d480808073)) (q (w 0xd5c38e86eb01d6 0x1814438404386a2 0xaa026c5bb0bf2 0x226c12e87a9031a) (w 0x15603282cd0d62 0x16f401c83df0b11 0x6a403d40818bda 0x10fc1bb806680f7)))) (q (q (q (w 0x1bac01b8014810b 0xde08983990e9a 0x3140d486f900f5 0x7543e840939142) (w 0x6a4020807a8163 0x1ee41680668083 0xba05dc6910f0a 0x30c05f83850576)) (q (w 0x3062c1859d04ce 0x60a002c1db0009 0x21e04382f50572 0x31626784550e31) (w 0x3661c682fd0725 0xf2075c0250cd5 0xcaa01ec097032a 0x624364825b09b2))) (q (q (w 0xa3c186886307a2 0xda40fa83690096 0x40c1a5815c812f 0x4061c484ee81f3) (w 0xfcc20a4107863e 0x7c07c8335020e 0x1ecc03f405d80ba 0x1224242805d1156)) (q (w 0x1b412d84470312 0x9fc02581a90d62 0x17601e8281012e 0x1134185824d0921) (w 0x4f402e804b0bd2 0x3c400d823280bb 0x9440fa844f06d2 0x1fe02e824f0bd2)))))) (q (q (q (q (q (w 0x2c247874b0725 0x128c08187650266 0xec128804b041e 0x17a444d81a9001a) (w 0x2e02e824f00fe 0x94c06d405d8e0e 0xac19d87a9113a 0x624032802310c6)) (q (w 0x208c20a4023831a 0xc64032c2e10686 0x46c1c983970736 0x2ac01584890046) (w 0x624006801f031a 0x6a42f4803b00ba 0x2c3bb82d7088e 0xe441cd806480ff))) (q (q (w 0x1fc1f9831d0636 0xec055801f0056 0x8c0c68189001a 0x111c24481a90bd2) (w 0x174005877705ae 0xee20a80fa801b 0x36005800d04ad 0xe5c1f986990719)) (q (w 0x177c18b848a80cb 0x1ac203fc699071a 0xaa04bc00d0d32 0xc1c185801f0782) (w 0x63404b83930916 0xfc411841504a6 0x1ac4032807f073e 0x6a402e81890046)))) (q (q (q (w 0x3426c800b0eee 0x1eac2b14097807a 0x1d9431e867b0c52 0xc2c07482cf05ba) (w 0x1a406680fb0056 0xfc04b80450712 0x19420a807f073e 0x6a401e864b1046)) (q (w 0x1ddc011818d0312 0x1ac40f484d90016 0x3602e800d04a6 0x136435882ab0715) (w 0x1ac42d1806c808b 0x105407d878e80bb 0x3a407d86cc80cb 0x1e3a036c387019e))) (q (q (w 0x105403680d3020a 0x124401185e9036a 0xe7c01f839703ea 0x3402e844d09de) (w 0xca036c03d0016 0x12d4171808b070e 0xe6c03680b50316 0x3402e85e909de)) (q (w 0x20041c940338016 0x17401982ab090e 0xea019c00b001a 0xe6c171802b095e) (w 0x3a42ee833f072e 0x2c006805d0bd2 0xfc0c684870202 0x18c066825900aa))))) (q (q (q (q (w 0x7d401e803301a2 0x2c006805d089a 0x8e01186aa8067 0x7a401dc7b300d1) (w 0x3402e80330bd2 0x49c27e40558016 0x12bc33f806501fa 0xc1c074833f05c6)) (q (w 0x2c1e9838707ea 0xfc2f4800d092a 0x8c051803d089a 0x11400f403d8736) (w 0xe7c01e403f8586 0xfc1c88393072e 0x17a40fa803300aa 0xce005800d00ba))) (q (q (w 0x7a41cb803b0721 0x94c22684910556 0x36201dc0330bd2 0x8c0f4803b07ea) (w 0x1244155830703ea 0xcc2f48253089a 0x8c40082a68047 0x113412984910556)) (q (w 0x8e019800b0bd2 0xcc00680ab0f1d 0x6a2006c1f50046 0x19ac005800d0eee) (w 0x15cc073400b804a 0x1bc136809b043a 0x1182006c1dd01fe 0x5bc3d582cb033e)))) (q (q (q (w 0x1a1c2ba851d0d82 0x141c21382690642 0x3c00684a10fb6 0x185c33286790462) (w 0x19dc16482170f66 0x5a40058659068a 0x2172006c1090292 0x1d943144023889a)) (q (w 0x2840db400d801a 0x19ea019c1e7041e 0xa44332400d801a 0x19e4012869e8077) (w 0x2c09f8658807b 0xfe27c803d083e 0xec173800d0c95 0x9da022c03f0cfe))) (q (q (w 0x19fc02284ed0eca 0x19ac01e841f007e 0xb7a012c7b5004a 0x140434e86090b7a) (w 0x196434883bf0d5a 0x2443dd403d8016 0x17ec37185bd0a02 0x172c0a3803d0be6)) (q (w 0x3201ec5b7009a 0x1d9413b864b0f6a 0xec17386c309da 0xb4437f400d81d6) (w 0x16c29281410a1e 0x14bc01981e303ca 0x13404c864b0b96 0x2cc3d687ab013a))))))) (q (q (q (q (q (q (w 0x7e400586590cf2 0x28c01d87b30eca 0x19fc33b84ef0d86 0x3ac01287b5001a) (w 0x18a2019c7b50cf6 0x19e405987ad007a 0x19fc01984cf0cf6 0x2c32c8677001a)) (q (w 0x1ed43b281f90076 0x13bc07586c30146 0x4b4325400d804a 0x3401287b50eca) (w 0x28c13880c8804b 0x1964012826f0d86 0xd14075867f0016 0x1ecc30b84d3001a))) (q (q (w 0xce3b2862901d6 0x1ed411887ab04a9 0x2c33f865904de 0x524019800d068a) (w 0x3aa005c0250f6e 0x2c314400d8aee 0x1f12005c765001a 0x361bf838100a2)) (q (w 0x960c6828d0379 0x222019c00b0cf9 0x12843aa81570fb6 0x1eac3ee403b8926) (w 0x128439b864b03ba 0x8d4038403d8076 0x127410f87a50042 0x176437f832d04d6)))) (q (q (q (w 0x14fc2e8850f0296 0x15bc34885250d5a 0x17ac2f186f30d82 0x192c33d84e10bca) (w 0xf4269836706ca 0x1cdc1a2867709f2 0x19e432c803b0942 0x2c33e88250926)) (q (w 0xf600584808043 0x1e6201fc00b0759 0x2c17740458016 0x2e005815880a3) (w 0x1a9415884d900e9 0x19da02ac4750756 0xf3433b405d87a2 0x1961e4867680c7))) (q (q (w 0xca02ac6cb00a9 0x8433f406986de 0x1be253815480db 0x2142038c1e90395) (w 0x8f4393407f8506 0x1d63e980748113 0x512045c22f0161 0xda433b40918006)) (q (w 0x2663598676812f 0x19da04dc3090ced 0xc0c33b409d861e 0x28e18686768143) (w 0x19da055c3e70ced 0xfac33b40b187d2 0x2d620486768167 0x19da064c40b0ced))))) (q (q (q (q (w 0x2bc33b40cd860a 0x33e1f68676815f 0x19da068c89b0ced 0xf3c33b40d38796) (w 0x36e268831281b3 0x192073c1d9023d 0x57c1b840e98156 0x432c40eb8896)) (q (w 0x1943d180d881e3 0x3ee197869c81f3 0x10da07ec3fd0099 0x2a07fc351016a) (w 0x5b2005c0c90216 0xaa2027c04f0a4e 0x7a080c2fb067e 0x185a058c0b10166))) (q (q (w 0x192081c0330476 0x122a082c0a3016a 0xab421041078146 0x12c4083410989fa) (w 0xb4c0154107888e 0x122c051809d0096 0x46e2598447078e 0x9d424c814d01d9)) (q (w 0x274226848a81db 0x47c1e380d0823f 0x113c22681ee81a3 0x86402f412389b2) (w 0x11fc00941278fbe 0xa8a096c17502ee 0x4ce05881cf05e2 0x16a09dc0a300c9)))) (q (q (q (w 0x54c02d413f82be 0x11e0d4804700b7 0x19e20a0c6ef0cf1 0x1e3a0a2c4fd07fa) (w 0x122a068c0d1015e 0x3e20a3c44d060e 0x764002414b8cea 0x5360c782d2800b)) (q (w 0x34a0a8c0c90055 0x21a2057c0af0192 0x6422c41538fa2 0x24200cc1db0f8a) (w 0x4ac2c887c10da2 0x1b042f285c10a4a 0x4ae1b183610bd6 0x31635480c5040d))) (q (q (w 0x18a20aac35f0cd5 0x27402e41578e62 0x576436822482b3 0xa82025c04b053d) (w 0x392085c10b050a 0x1f12072c629025e 0x1a6c17281d903b6 0x74423a872a82c7)) (q (w 0x11cc1ac84c282df 0x39409c4175893e 0x4e60ab84e10bca 0x21ac331800f009d) (w 0x18f409c86270c2a 0x17942f585650a3a 0x5cc0ab817509c2 0x7440858054809f)))))) (q (q (q (q (q (w 0x13e027803282af 0x1f041c180db02c5 0x159435b80530ff6 0x54206dc4e50bca) (w 0x2c408882d501fe 0x5f41de81c9003e 0x111c23983590ee6 0xd3c09c4163893e)) (q (w 0x1adc24f87e902c6 0x14c03484e50bca 0x19ac31e804f0c2e 0x36c292404f8066) (w 0x1a40ab856680a7 0x13941be85e481b7 0x13c04180db02c6 0xee431141398c7a))) (q (q (w 0xadc354408b8116 0x18a4332812f02e2 0x17942e080e505f2 0x36c027802d09ca) (w 0x59a027c1390c7a 0x99408785250f8a 0x1704379856505f2 0x36e09787b90bca)) (q (w 0x13e019804f0cd5 0x76c3e280ad0d89 0xdac29287c10fba 0x1d14029861c815b) (w 0x2b426784d1087e 0x13842f2836b05f2 0x14e31e804f0206 0x15a072c02d0acd)))) (q (q (q (w 0x18bc23f80110202 0x2b2008c3a306b2 0xbe406d8011087e 0x2b2008c4e30bca) (w 0x15e27485e505f2 0x14c072804f0021 0xdb433240118c7a 0xdac2f280ad0e82)) (q (w 0x14e33d843f09c2 0x19ac027863d0022 0x15fc13280188023 0x170435b86f305f2) (w 0x4600880328033 0x179426984d10031 0x1104062401989ca 0x159400c80570886))) (q (q (w 0x6631e84e50bca 0x112403a404f8cd6 0x147c0d74057814a 0x1d61ee81fd03f6) (w 0xe436086e300f5 0x13841b585eb0bc6 0x15c33c83dd0cf6 0x4431e80690ace)) (q (w 0x2e43ee40a5809e 0x1a343478075087e 0x18f42b38057014a 0xbb4008804f00d2) (w 0x1a431e856703a2 0x8a2008c66b009e 0x4c0ad8055050a 0x18f42b3805302de))))) (q (q (q (q (w 0x19ac00c80690022 0xff43ad40118066 0x9bc07181528033 0xd44088804a809f) (w 0x12e0c284cb003e 0x14e377810d0101 0x39c221875902c9 0x7040b5814f0006)) (q (w 0x18a4001c12f033a 0x14a42a985610b1e 0x147437183e30a5a 0x178c2e086f30aca) (w 0xdd427185e50bd6 0x85c31e845b0022 0x1efc201832880ab 0xd540a184f50d3a))) (q (q (w 0x4bc001816b0d4e 0x17ac28e85650b82 0x1ab42f1856f0dc6 0x704294858f0aa6) (w 0x1bcc1f1852d0ac2 0x22c31484e30bca 0x178c28e86e30ade 0xdd427180550bd6)) (q (w 0xe31e845b0022 0x80c3df84f5013d 0x3c00280e701ba 0x159428a812f056e) (w 0x145c2a485290a96 0x17942e086f307c6 0xc33f400589c6 0x127c053804a8007)))) (q (q (q (w 0x11d40e88659088e 0x422007c5e50002 0x16f42f186e307aa 0x50427d86790bda) (w 0x3c2f186e3028a 0x18f400181d108ea 0x1962001c06d09c6 0x1794000849f0236)) (q (w 0x84001863d09c6 0x2d408b802a8007 0x2ac0578767002e 0x1e52007c659012e) (w 0x1e3c06984c5016a 0xeea00bc0af01a2 0x24415280df0f7e 0x10142c8858f0a02))) (q (q (w 0xf8c04285250a52 0x152c1ba82e7001e 0x4bc36e86f30002 0x140b6400f8b82) (w 0x1ab42cc855f0602 0x1609783e30a4a 0xadc00280ab002d 0x1964007803d0cca)) (q (w 0x1bcc1ba812f018e 0x10fc36083770002 0x178c37185c10cf6 0x138c2f285eb0a3a) (w 0x18f400180110c52 0xc33d40058cfe 0x10ac05a81148007 0x2bc068878f01a6)))))))) (q (q (q (q (q (q (q (w 0x19c3dd820a801f 0x101a00bc43f06ee 0x17ac360801704c6 0x12e27185e30dc6) (w 0x1964325802501e5 0x3541aa878f03a2 0x12c31e83e300ce 0x17ac36083770ade)) (q (w 0x179437985e30dc6 0x1962012c43f09c6 0x2ac31e8001001e 0x138c2f28025012e) (w 0xc00281d10022 0x172002c0210cfe 0x3442c6400f87f6 0xf5432586590023))) (q (q (w 0x178c37185010102 0x1e3404284010f0e 0x1b0400288210cf2 0x1bcc2f186e30bd6) (w 0x19fc27185e50002 0xe01080030c7a 0xca002c09701d1 0xf5402940038006)) (q (w 0x962f186e307fa 0x27405186b1026d 0x1cca029c0d100ba 0x13f4086803907be) (w 0x16f42f186e307fa 0x2ea02ac3d50bda 0x98c3fb40578de6 0x19e2036c01700bb)))) (q (q (q (w 0x85c32c8011004a 0x13842f2800109c2 0x18f400180690cfe 0x1e3c05440018066) (w 0x74408580f104f6 0xc03487150ace 0x6019863d0002 0x1a431e82f30acd)) (q (w 0x601980010006 0x5c346400383f2 0x17a402f875e8023 0x5e00081e70a42) (w 0x4b2012c3d501f9 0x46404e83c3052e 0x74426e81210fbe 0x19c00c80010246))) (q (q (w 0x1b0437183770f0e 0x138c2f585e30a36 0x1914330865b087e 0x2f43b640198cba) (w 0x1a82034c64d07ca 0xffc0ee87d10936 0x14b4004864f0baa 0x1bdc034869100ae)) (q (w 0x1b8c2f586c10a72 0x179437985e30ade 0x38c326406989c6 0x17ac3608057010a) (w 0x17942f1856f0dc6 0x1f44299407589c6 0x193c3c2808187fe 0x74c03a86890012))))) (q (q (q (q (w 0x1a4131812309ba 0x178c2b786e306ea 0xba034c00109c6 0x1f7c3c086110112) (w 0x1bdc08f80bf0186 0x14c424a83e10b3a 0x1e1c41685c700ce 0x189432d80ed0292)) (q (w 0x1b0432e86450cc2 0x15142f186e30bd6 0x427185ed0b7a 0x18b406b864c805f) (w 0x774040406780ae 0x193c00486910f0a 0x1b0437980670d12 0x178c2b786e30bd6))) (q (q (w 0x20ca004c4e30bca 0x1a443a386b50d5a 0x18cc20c843f03ba 0x2434786530d1a) (w 0x17ac36086f3005e 0x138c2f285e30ade 0x30401c85308013 0x1fbc410882d0dee)) (q (w 0x1adc32e86570cb6 0x1b8c2f586c10bca 0x138c2f685bd0bc6 0x42c13c402f8006) (w 0x12400640398062 0xd7c1ec87e905ea 0xc19b87ea801b 0x4cc16d82788093)))) (q (q (q (w 0x19e00081d10086 0x17bc3e8832f00e5 0x9bc0ee86e30ade 0x14041fd813a80e7) (w 0x1203ac26910da 0x72404d802b0192 0x2ac082803901de 0x19e40558075012e)) (q (w 0x17ac3608057012e 0x179402585e30dc6 0x4ac043400589c6 0x178c21f85e50a4a) (w 0x19ac19186290002 0x15c33c803903a2 0x17ac36085e30dc6 0x1427185e50de6))) (q (q (w 0xd410840058cb2 0x25c067809b01f2 0x21b40f380ef0002 0x404b80ab020a) (w 0x19ec002867e806b 0x6404b8068800b 0x2604b80050012 0x6600083950081)) (q (w 0x10632c80730c95 0x107c00284e30bc6 0x12c32c40098012 0x2633d80090097) (w 0x179401780570cf1 0x178c37185eb0d82 0x107c020402f89c6 0x1427185e3005e)))))) (q (q (q (q (q (w 0x19ec025867b0012 0xc01240058cfe 0x3bc07f886c8013 0x6e00d81110166) (w 0x9c05a881b00c5 0x160108004804b 0x3ea013c08f0001 0x1a4413787d10d5a)) (q (w 0x19e432581310f0a 0x1b8c2f286f30cfe 0x196427285e30ade 0xb6403c837a805f) (w 0x111c233806f00fa 0x423981e701d6 0x84002802f0083 0x5a017c00502ea))) (q (q (w 0x3dc0ac4017812e 0x57c015809900f2 0xdec40f81610b4e 0x40f3810710da) (w 0x26409a81ec8097 0x41c0ae40578002 0x12e00081e70096 0xd3a027c1dd009d)) (q (w 0x1be0028069893e 0x12c0cd812908dd 0x127c223848b091a 0x1be017800500de) (w 0x116c325804f0cb1 0x13e2b786e3000a 0x7c02f8307091d 0x12a43de875f0322)))) (q (q (q (w 0x127c01b8031027e 0x1ce00081e70f3e 0x138c33c80550cfd 0x1401d806f08b6) (w 0x19fa02ac00500e6 0xec27185e3009e 0x1992002c055000a 0x140aa866b07ae)) (q (w 0x195a002c06f005e 0x211a017c655074e 0x324046804500c2 0x3fc14e802b01ea) (w 0x97c08981c9039e 0x44344403b8002 0x18b411e861a8023 0x1a4403d861c808b))) (q (q (w 0x193a027c7850de6 0x1e14027823500f6 0x186a02ac6f30d22 0x1b8c02a864d046a) (w 0x17942f585e30d82 0x1ab202ac4e1038a 0x179437986590d22 0x20c11f857909c2)) (q (w 0xc0b48217000a 0x49c06680f880c3 0x25406782c50726 0x1be000804703ce) (w 0xfc028814b0125 0x11c04a80cf00de 0x1bb201fc00103ce 0x403a80d90b4e))))) (q (q (q (q (w 0x32c007804c808f 0xe00183d307f2 0x178c371851b008e 0x16c02c837a801f) (w 0x11e00081e700fe 0x11a011c05b0046 0x15c007809d0146 0x8c2518124801f)) (q (w 0x26c00081e700fe 0xfc270800f003a 0x3e33c867f00c2 0x85440f80e10239) (w 0xc07c807500ca 0x135c24540038002 0x79c3b5878f0006 0x69c40840038002))) (q (q (w 0x4436807706f6 0xc04e80a30047 0x49401480228007 0x79c3b5878f028e) (w 0xc04d8001003a 0x178c37180170a36 0xe33c800f09c2 0x13c11e80bb0c5d)) (q (w 0x1b8c00180450cb2 0x17ac2f186f30d82 0x3c00284e10bca 0x17400840038cfe) (w 0x19fa007c6f30cb6 0x1b04371800f0012 0x17942f585e30a36 0x146c004400f89c2)))) (q (q (q (w 0xe00780028023 0x1a440ff8785064d 0x179437980830cb2 0x1b8c33d85ed0b7a) (w 0x8d4322400f8bc6 0x7600280550c22 0x19fc270800f0cf1 0xa6a001c003003a)) (q (w 0x1882007c4cb102e 0x3a00ec633047a 0xe2007c5e30dc6 0xa011c00303a2) (w 0x32413c4029805a 0x1034009804300ce 0xc014800103a2 0x187411a864e8027))) (q (q (w 0xfe05b866a805b 0x1b2021c083006e 0x178c37986c10dc6 0x196427085e50bd6) (w 0xa40e2802d008f 0x4e00280230026 0x97a011c0b502a1 0x8c21b80b1039e)) (q (w 0xa601881130402 0xe341c782c51121 0x2ac04b83950032 0x1ac40240198002) (w 0xac0508063004a 0x8c058801f0016 0xa400d81c9039e 0x6401c800b8002))))))) (q (q (q (q (w 0x3a00cc0130006 0xd40058031007a 0x6427085e50b82 0xc0028029003a) (w 0x2c401d400b8026 0x97c0008037039e 0x2c3ce8007002a 0x40098003000a)) (q (w 0x40018043000f 0x1c023867a8007 0xc0098005003a 0x138400880168007) (w 0x140b98027008a 0x2433740078006 0x179428d804b06fa 0x1c001808309c2))) (q (q (w 0x1384008804a800f 0x5cc0028007008a 0xc039867f0006 0x8f40068626800f) (w 0x1adc025803f005e 0x10427085e50bc6 0x1c001800502e6 0xe0348002800f)) (q (w 0xc00381eb0009 0xfec02940038042 0x19fc13480990e26 0xc06886a3027a) (w 0x1bcc02440058002 0x7a400040078d6e 0x2e10780008013 0x2006c05f0001)))) (q (w 0x1c2f2400180e2 0x1e001824309c2 0x6000827f0299 0x1e3c1e3800d0015) (w 0xc00485e90002 0x14003866a8003 0x1980210002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h43 h44 h50 h52 h54 h58 h59 h61 h64 h92 h94 h96 h107 h114 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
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
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R (R (R (R (R Z3206 u94 94) u118 118) u122 122) u125 125) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u62 := (R (R (R Z4130 u43 43) u107 107) u126 126)
  have u53 := (R u62 (R u54 (R u50 Z2758 50) 54) 62)
  have u56 := (R u62 (R u54 (R u50 Z2764 50) 54) 62)
  have u38 := (R u62 (R u54 (R u50 Z2770 50) 54) 62)
  have u22 := (R u62 (R u54 (R u50 Z2771 50) 54) 62)
  have u117 := (R (R (R Z4127 u43 43) u53 53) u107 107)
  have u120 := (R (R (R Z4128 u43 43) u56 56) u107 107)
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1277,Z2392,Z3881⟩,⟨(R (R Z526 u67 67) u107 107),(R u96 Z1564 96),(R Z2697 u114 114),Z4132⟩,⟨Z752,(R (R (R Z1875 u5 5) u38 38) u53 53),(R (R (R Z3234 u59 59) u61 61) u64 64),Z752⟩,⟨(R (R (R Z1027 u5 5) u22 22) u53 53),(R (R Z2140 u44 44) u58 58),Z3593,(R (R (R Z1027 u5 5) u22 22) u53 53)⟩⟩,⟨⟨(R u7 Z295 7),Z1365,(R (R Z2456 u44 44) u64 64),Z4031⟩,⟨(R Z602 u5 5),(R (R u96 (R Z1638 u92 92) 96) u128 128),(R u120 (R u117 Z2834 117) 120),(R Z602 u5 5)⟩,⟨(R u65 Z828 65),Z1958,Z3339,(R u65 Z828 65)⟩,⟨(R u7 Z1124 7),Z2266,Z3707,(R u7 Z1124 7)⟩⟩,⟨⟨(R u65 Z409 65),(R Z1400 u32 32),(R u57 (R u50 Z2496 50) 57),Z4057⟩,⟨(R u6 Z648 6),Z1721,(R u120 Z2904 120),(R u6 Z648 6)⟩,⟨Z898,(R u71 Z2004 71),Z3425,Z898⟩,⟨(R (R (R (R Z1187 u8 8) u22 22) u32 32) u56 56),Z2307,Z3776,(R (R (R (R Z1187 u8 8) u22 22) u32 32) u56 56)⟩⟩,⟨⟨Z459,(R u62 Z1488 62),(R (R Z2616 u52 52) u59 59),Z4089⟩,⟨(R u7 Z701 7),(R (R Z1796 u67 67) u107 107),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u7 Z701 7)⟩,⟨Z942,(R u57 Z2072 57),Z3550,Z942⟩,⟨(R u57 Z1232 57),(R u62 Z2345 62),Z3854,(R u57 Z1232 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1294 u58 58),Z2410,Z3885⟩,⟨Z557,(R u96 Z1569 96),(R u117 Z2745 117),Z4141⟩,⟨(R u96 Z771 96),(R u117 Z1886 117),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u96 Z771 96)⟩,⟨(R u117 Z1039 117),Z2158,Z3610,(R u117 Z1039 117)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1373 u92 92) u123 123),Z2466,(R (R Z4038 u43 43) u107 107)⟩,⟨Z616,(R u65 Z1670 65),(R u120 Z2839 120),Z616⟩,⟨Z847,(R u7 Z1974 7),Z3375,Z847⟩,⟨(R u7 Z1130 7),(R Z2271 u107 107),Z3713,(R u7 Z1130 7)⟩⟩,⟨⟨Z425,(R Z1451 u61 61),(R u121 Z2528 121),Z4066⟩,⟨(R u70 Z664 70),(R (R Z1743 u66 66) u114 114),(R (R u120 (R Z2909 u118 118) 120) u128 128),(R u70 Z664 70)⟩,⟨Z907,Z2038,Z3446,Z907⟩,⟨(R u120 (R u96 Z1198 96) 120),(R Z2323 u125 125),Z3786,(R u120 (R u96 Z1198 96) 120)⟩⟩,⟨⟨(R Z468 u66 66),Z1534,(R Z2642 u123 123),Z4107⟩,⟨(R u71 Z714 71),(R (R Z1825 u44 44) u52 52),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u71 Z714 71)⟩,⟨Z951,(R u121 Z2096 121),Z3568,Z951⟩,⟨(R u121 Z1249 121),Z2357,Z3861,(R u121 Z1249 121)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1319 u92 92) u122 122),Z2422,Z4018⟩,⟨(R Z577 u92 92),Z1576,(R (R (R u117 Z2751 117) u118 118) u125 125),Z4166⟩,⟨(R u96 Z781 96),(R Z1900 u69 69),Z3318,(R u96 Z781 96)⟩,⟨(R Z1051 u69 69),(R Z2167 u122 122),Z3642,(R Z1051 u69 69)⟩⟩,⟨⟨(R u1 Z376 1),Z1383,(R Z2482 u128 128),Z4045⟩,⟨Z625,(R u65 Z1682 65),(R u117 Z2844 117),Z625⟩,⟨(R (R Z866 u2 2) u22 22),(R u71 Z1988 71),Z3382,(R (R Z866 u2 2) u22 22)⟩,⟨(R u71 Z1148 71),Z2280,Z3746,(R u71 Z1148 71)⟩⟩,⟨⟨Z434,Z1468,(R u54 (R u50 Z2547 50) 54),Z4074⟩,⟨(R u70 Z677 70),Z1749,(R u57 Z2927 57),(R u70 Z677 70)⟩,⟨Z925,(R u120 Z2045 120),Z3495,Z925⟩,⟨(R u120 (R u96 Z1207 96) 120),(R Z2328 u125 125),Z3818,(R u120 (R u96 Z1207 96) 120)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z1549,(R u120 Z2678 120),Z4117⟩,⟨(R u71 Z726 71),Z1839,(R (R (R Z3103 u92 92) u123 123) u128 128),(R u71 Z726 71)⟩,⟨(R Z977 u52 52),(R u121 Z2109 121),Z3574,(R Z977 u52 52)⟩,⟨(R u121 Z1257 121),Z2366,Z3868,(R u121 Z1257 121)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1344 u59 59),(R Z2431 u107 107),Z4023⟩,⟨Z590,(R u96 (R (R Z1634 u92 92) u94 94) 96),Z2824,Z590⟩,⟨(R u1 Z798 1),(R u70 Z1944 70),Z3331,(R u1 Z798 1)⟩,⟨Z1110,Z2262,Z3661,Z1110⟩⟩,⟨⟨(R u65 Z396 65),Z1390,(R Z2486 u128 128),Z4051⟩,⟨(R u6 Z638 6),(R u50 Z1701 50),Z2849,(R u6 Z638 6)⟩,⟨Z882,(R u71 Z1997 71),Z3388,Z882⟩,⟨(R u71 Z1155 71),(R Z2301 u61 61),Z3759,(R u71 Z1155 71)⟩⟩,⟨⟨(R Z443 u2 2),(R (R Z1478 u94 94) u125 125),(R (R (R u50 Z2565 50) u52 52) u58 58),(R (R Z4080 u43 43) u107 107)⟩,⟨(R u7 Z694 7),Z1775,(R u121 Z2943 121),(R u7 Z694 7)⟩,⟨Z931,(R u120 Z2054 120),Z3517,Z931⟩,⟨(R u57 Z1225 57),(R u62 Z2335 62),Z3833,(R u57 Z1225 57)⟩⟩,⟨⟨Z512,(R Z1555 u32 32),Z2683,(R (R Z4124 u43 43) u107 107)⟩,⟨(R u71 Z732 71),Z1849,Z3211,(R u71 Z732 71)⟩,⟨(R Z1001 u92 92),Z2124,Z3582,(R Z1001 u92 92)⟩,⟨Z1269,(R Z2381 u126 126),Z3876,Z1269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1291 u58 58),Z2396,Z3882⟩,⟨Z527,(R u96 Z1565 96),(R u117 Z2738 117),Z4134⟩,⟨(R (R Z760 u8 8) u32 32),Z1880,Z3257,(R (R Z760 u8 8) u32 32)⟩,⟨(R u117 Z1034 117),(R (R Z2141 u44 44) u58 58),Z3598,(R u117 Z1034 117)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1370 u92 92) u123 123),(R (R Z2458 u44 44) u64 64),Z4033⟩,⟨Z610,(R (R u96 (R (R Z1639 u92 92) u94 94) 96) u128 128),(R u120 (R u117 Z2835 117) 120),Z610⟩,⟨(R u65 Z830 65),(R u7 Z1962 7),Z3341,(R u65 Z830 65)⟩,⟨(R u7 Z1126 7),Z2267,Z3708,(R u7 Z1126 7)⟩⟩,⟨⟨Z417,Z1428,(R u57 (R u50 Z2497 50) 57),Z4060⟩,⟨(R u6 Z650 6),Z1724,(R (R u120 (R Z2906 u118 118) 120) u128 128),(R u6 Z650 6)⟩,⟨Z900,Z2005,Z3433,Z900⟩,⟨(R u96 Z1191 96),Z2311,Z3778,(R u96 Z1191 96)⟩⟩,⟨⟨Z460,(R u62 Z1491 62),(R (R Z2618 u52 52) u59 59),Z4102⟩,⟨(R u7 Z704 7),(R (R Z1797 u67 67) u107 107),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u7 Z704 7)⟩,⟨(R Z945 u67 67),(R u57 Z2074 57),Z3563,(R Z945 u67 67)⟩,⟨(R u57 Z1234 57),(R u62 Z2348 62),Z3858,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1295 u58 58),Z2412,Z4015⟩,⟨Z566,(R u96 Z1570 96),(R (R (R u117 Z2747 117) u118 118) u125 125),Z4144⟩,⟨(R u96 Z775 96),(R u117 Z1890 117),(R (R Z3261 u125 125) u128 128),(R u96 Z775 96)⟩,⟨(R u117 Z1043 117),Z2161,Z3611,(R u117 Z1043 117)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1377,Z2470,Z4039⟩,⟨Z618,(R u65 Z1673 65),(R u120 Z2840 120),Z618⟩,⟨(R u50 Z849 50),(R u7 Z1976 7),Z3376,(R u50 Z849 50)⟩,⟨(R u71 Z1139 71),(R Z2273 u107 107),Z3733,(R u71 Z1139 71)⟩⟩,⟨⟨Z428,(R Z1453 u61 61),(R u121 Z2529 121),(R (R Z4067 u43 43) u107 107)⟩,⟨(R u70 Z668 70),(R (R Z1744 u66 66) u114 114),(R (R u120 Z2910 120) u128 128),(R u70 Z668 70)⟩,⟨Z913,(R u120 Z2040 120),Z3463,Z913⟩,⟨(R u96 Z1200 96),(R Z2325 u125 125),Z3787,(R u96 Z1200 96)⟩⟩,⟨⟨(R Z469 u66 66),Z1545,(R Z2644 u123 123),(R (R Z4113 u43 43) u107 107)⟩,⟨(R u71 Z720 71),Z1828,(R (R (R Z3099 u122 122) u123 123) u128 128),(R u71 Z720 71)⟩,⟨(R Z973 u52 52),(R u121 Z2098 121),Z3569,(R Z973 u52 52)⟩,⟨(R u121 Z1251 121),Z2359,Z3862,(R u121 Z1251 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1320 u94 94) u122 122),Z2424,Z4020⟩,⟨(R Z578 u92 92),Z1579,(R (R u117 Z2752 117) u125 125),(R Z578 u92 92)⟩,⟨(R u96 Z784 96),(R u70 Z1935 70),Z3319,(R u96 Z784 96)⟩,⟨(R u70 Z1086 70),(R Z2168 u122 122),Z3644,(R u70 Z1086 70)⟩⟩,⟨⟨(R u1 Z377 1),Z1384,Z2483,Z4047⟩,⟨(R Z627 u69 69),Z1687,(R u117 Z2845 117),(R Z627 u69 69)⟩,⟨Z872,(R u71 Z1991 71),Z3384,Z872⟩,⟨(R u71 Z1150 71),Z2283,Z3754,(R u71 Z1150 71)⟩⟩,⟨⟨Z437,Z1471,(R u54 (R u50 Z2548 50) 54),Z4076⟩,⟨(R Z682 u94 94),Z1752,(R u57 Z2928 57),(R Z682 u94 94)⟩,⟨Z926,Z2048,Z3505,Z926⟩,⟨Z1216,Z2329,Z3823,Z1216⟩⟩,⟨⟨Z501,Z1550,(R u120 Z2679 120),Z4120⟩,⟨(R u71 Z727 71),Z1842,(R (R (R Z3104 u92 92) u122 122) u128 128),(R u71 Z727 71)⟩,⟨Z990,(R Z2112 u107 107),Z3575,Z990⟩,⟨(R u121 Z1258 121),Z2368,Z3873,(R u121 Z1258 121)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1345 u59 59),(R Z2433 u107 107),Z4024⟩,⟨Z596,(R (R u96 (R (R Z1635 u92 92) u94 94) 96) u128 128),(R (R Z2829 u53 53) u56 56),Z596⟩,⟨(R u1 Z811 1),(R u70 Z1946 70),Z3333,(R u1 Z811 1)⟩,⟨(R u7 Z1116 7),Z2263,Z3666,(R u7 Z1116 7)⟩⟩,⟨⟨(R u65 Z399 65),Z1391,(R Z2487 u128 128),Z4052⟩,⟨(R u6 Z641 6),(R u50 Z1707 50),Z2850,(R u6 Z641 6)⟩,⟨(R (R Z894 u66 66) u114 114),(R u71 Z1999 71),Z3415,(R (R Z894 u66 66) u114 114)⟩,⟨(R u71 Z1156 71),(R Z2302 u61 61),Z3760,(R u71 Z1156 71)⟩⟩,⟨⟨Z450,(R (R Z1479 u94 94) u125 125),Z2594,Z4082⟩,⟨(R u7 Z695 7),Z1778,(R u121 Z2944 121),(R u7 Z695 7)⟩,⟨Z933,(R Z2059 u72 72),Z3524,Z933⟩,⟨(R u57 Z1226 57),(R u62 Z2339 62),Z3835,(R u57 Z1226 57)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R u96 Z1561 96),(R u120 Z2690 120),(R (R Z4126 u43 43) u107 107)⟩,⟨Z735,Z1850,Z3231,Z735⟩,⟨(R Z1002 u92 92),Z2126,Z3585,(R Z1002 u92 92)⟩,⟨Z1270,Z2382,Z3878,Z1270⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1292 u58 58),Z2398,Z3883⟩,⟨(R Z553 u44 44),(R u96 Z1566 96),(R u117 Z2739 117),Z4137⟩,⟨(R u96 Z768 96),Z1883,(R (R (R Z3258 u123 123) u125 125) u128 128),(R u96 Z768 96)⟩,⟨Z1035,(R (R Z2143 u44 44) u58 58),Z3602,Z1035⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1371 u92 92) u123 123),(R (R Z2460 u44 44) u64 64),Z4034⟩,⟨Z612,(R u1 Z1647 1),(R u120 (R u117 Z2836 117) 120),Z612⟩,⟨(R u65 Z837 65),(R u7 Z1967 7),Z3372,(R u65 Z837 65)⟩,⟨(R u7 Z1127 7),Z2268,Z3710,(R u7 Z1127 7)⟩⟩,⟨⟨Z421,Z1431,(R u57 Z2503 57),Z4063⟩,⟨(R u6 Z651 6),Z1730,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R u6 Z651 6)⟩,⟨Z902,Z2011,Z3437,Z902⟩,⟨(R u96 Z1194 96),Z2317,Z3780,(R u96 Z1194 96)⟩⟩,⟨⟨Z463,(R u62 Z1500 62),Z2627,(R (R Z4103 u43 43) u107 107)⟩,⟨(R u7 Z706 7),(R (R Z1798 u67 67) u107 107),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u7 Z706 7)⟩,⟨(R Z947 u67 67),(R u57 Z2081 57),Z3564,(R Z947 u67 67)⟩,⟨(R u57 Z1235 57),(R Z2351 u38 38),Z3859,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R Z1317 u92 92) u94 94) u122 122),Z2416,Z4016⟩,⟨(R Z574 u92 92),Z1571,(R (R (R u117 Z2748 117) u118 118) u125 125),Z4146⟩,⟨(R u96 Z777 96),(R u117 Z1892 117),(R (R Z3262 u123 123) u128 128),(R u96 Z777 96)⟩,⟨(R u117 Z1045 117),(R Z2164 u122 122),Z3613,(R u117 Z1045 117)⟩⟩,⟨⟨Z368,Z1378,Z2476,Z4040⟩,⟨Z619,(R u65 Z1676 65),(R u120 Z2841 120),Z619⟩,⟨(R u50 Z854 50),(R u7 Z1977 7),Z3378,(R u50 Z854 50)⟩,⟨(R u71 Z1142 71),(R Z2274 u107 107),Z3735,(R u71 Z1142 71)⟩⟩,⟨⟨Z431,Z1465,(R u121 (R u117 Z2531 117) 121),Z4069⟩,⟨(R u70 Z670 70),(R (R Z1745 u66 66) u114 114),(R (R u120 (R Z2911 u118 118) 120) u128 128),(R u70 Z670 70)⟩,⟨Z916,Z2042,Z3472,Z916⟩,⟨(R u120 Z1202 120),(R Z2326 u125 125),Z3789,(R u120 Z1202 120)⟩⟩,⟨⟨(R Z472 u66 66),Z1546,(R Z2645 u123 123),Z4114⟩,⟨(R u71 Z721 71),Z1832,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R u71 Z721 71)⟩,⟨(R Z975 u52 52),(R u121 Z2100 121),Z3570,(R Z975 u52 52)⟩,⟨(R u121 Z1252 121),Z2360,Z3863,(R u121 Z1252 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z1321 u92 92) u94 94) u122 122),(R Z2429 u107 107),Z4021⟩,⟨(R Z579 u92 92),Z1586,Z2806,(R Z579 u92 92)⟩,⟨(R Z787 u72 72),(R u70 Z1938 70),Z3320,(R Z787 u72 72)⟩,⟨(R u70 Z1089 70),Z2260,Z3645,(R u70 Z1089 70)⟩⟩,⟨⟨(R u1 Z379 1),Z1385,(R Z2484 u128 128),Z4048⟩,⟨(R Z628 u69 69),Z1693,(R u117 Z2846 117),(R Z628 u69 69)⟩,⟨Z873,(R u71 Z1993 71),Z3385,Z873⟩,⟨(R u71 Z1152 71),(R Z2297 u61 61),Z3756,(R u71 Z1152 71)⟩⟩,⟨⟨Z440,(R (R Z1476 u94 94) u125 125),(R u50 Z2551 50),Z4078⟩,⟨Z686,(R (R Z1768 u3 3) u43 43),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z686⟩,⟨Z928,(R u120 Z2049 120),Z3509,Z928⟩,⟨(R u57 Z1220 57),(R u62 Z2332 62),Z3824,(R u57 Z1220 57)⟩⟩,⟨⟨Z503,Z1552,(R u120 Z2680 120),Z4122⟩,⟨(R u71 Z729 71),Z1847,(R u62 (R u54 Z3178 54) 62),(R u71 Z729 71)⟩,⟨(R Z998 u92 92),Z2117,Z3577,(R Z998 u92 92)⟩,⟨(R u121 Z1260 121),(R Z2379 u126 126),Z3874,(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1346 u59 59),(R Z2434 u107 107),Z4026⟩,⟨Z599,(R (R u96 (R (R Z1636 u92 92) u94 94) 96) u128 128),(R (R Z2830 u53 53) u56 56),Z599⟩,⟨(R u65 Z821 65),(R u70 Z1949 70),Z3335,(R u65 Z821 65)⟩,⟨(R u7 Z1118 7),Z2264,Z3689,(R u7 Z1118 7)⟩⟩,⟨⟨(R u65 Z405 65),Z1395,Z2488,(R (R Z4053 u43 43) u107 107)⟩,⟨(R u6 Z642 6),(R (R Z1715 u2 2) u38 38),(R u120 Z2891 120),(R u6 Z642 6)⟩,⟨(R (R Z895 u66 66) u114 114),(R u71 Z2000 71),Z3417,(R (R Z895 u66 66) u114 114)⟩,⟨Z1158,Z2304,Z3762,Z1158⟩⟩,⟨⟨Z454,(R Z1480 u125 125),Z2607,Z4084⟩,⟨(R u7 Z697 7),Z1784,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 Z697 7)⟩,⟨Z935,Z2064,Z3545,Z935⟩,⟨(R u57 Z1229 57),(R u62 Z2341 62),Z3837,(R u57 Z1229 57)⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),(R u96 Z1562 96),(R u120 Z2691 120),(R (R Z4129 u43 43) u107 107)⟩,⟨Z739,Z1851,(R (R (R Z3232 u59 59) u61 61) u64 64),Z739⟩,⟨(R Z1003 u92 92),Z2135,Z3589,(R Z1003 u92 92)⟩,⟨Z1272,Z2385,Z3879,Z1272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1293 u58 58),(R Z2404 u43 43),Z3884⟩,⟨Z554,(R u96 Z1567 96),(R u117 Z2742 117),Z4139⟩,⟨Z769,(R u117 Z1884 117),(R (R (R Z3259 u123 123) u125 125) u128 128),Z769⟩,⟨(R u117 Z1037 117),Z2154,Z3603,(R u117 Z1037 117)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1372 u92 92) u123 123),(R (R Z2461 u44 44) u64 64),Z4037⟩,⟨Z613,(R u1 Z1659 1),(R u120 Z2838 120),Z613⟩,⟨Z845,(R u7 Z1968 7),Z3373,Z845⟩,⟨(R u7 Z1129 7),Z2269,Z3712,(R u7 Z1129 7)⟩⟩,⟨⟨Z424,(R Z1450 u61 61),(R u121 (R u117 Z2525 117) 121),Z4065⟩,⟨(R u70 Z661 70),(R (R Z1742 u66 66) u114 114),(R u120 (R Z2908 u118 118) 120),(R u70 Z661 70)⟩,⟨Z905,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3441,Z905⟩,⟨(R u120 Z1196 120),Z2320,Z3784,(R u120 Z1196 120)⟩⟩,⟨⟨Z466,(R (R Z1502 u22 22) u32 32),(R Z2641 u123 123),Z4105⟩,⟨Z709,Z1799,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z709⟩,⟨(R Z950 u67 67),(R u57 Z2083 57),Z3566,(R Z950 u67 67)⟩,⟨(R u121 Z1246 121),Z2356,Z3860,(R u121 Z1246 121)⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z1318 u92 92) u94 94) u122 122),Z2418,Z4017⟩,⟨(R Z576 u92 92),Z1575,(R (R (R u117 Z2750 117) u118 118) u125 125),Z4157⟩,⟨Z778,(R u117 Z1895 117),Z3317,Z778⟩,⟨(R u117 Z1048 117),(R Z2166 u122 122),Z3635,(R u117 Z1048 117)⟩⟩,⟨⟨(R u1 Z373 1),Z1379,Z2479,Z4042⟩,⟨Z622,(R u65 Z1679 65),(R u117 Z2843 117),Z622⟩,⟨(R u50 Z860 50),(R u7 Z1978 7),Z3380,(R u50 Z860 50)⟩,⟨(R u71 Z1144 71),Z2276,Z3737,(R u71 Z1144 71)⟩⟩,⟨⟨Z433,Z1466,(R u121 (R u117 Z2532 117) 121),Z4071⟩,⟨(R u70 Z674 70),Z1746,(R u57 Z2926 57),(R u70 Z674 70)⟩,⟨(R Z924 u3 3),(R u120 Z2043 120),Z3488,(R Z924 u3 3)⟩,⟨(R u120 (R u96 Z1204 96) 120),(R Z2327 u125 125),Z3791,(R u120 (R u96 Z1204 96) 120)⟩⟩,⟨⟨Z480,Z1547,(R Z2646 u123 123),Z4115⟩,⟨(R u71 Z723 71),Z1837,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R u71 Z723 71)⟩,⟨(R Z976 u52 52),(R u121 Z2107 121),Z3572,(R Z976 u52 52)⟩,⟨(R u121 Z1255 121),Z2362,Z3866,(R u121 Z1255 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8) u22 22) u38 38),Z1322,(R Z2430 u107 107),(R (R Z4022 u43 43) u107 107)⟩,⟨Z580,(R u96 Z1621 96),Z2823,Z580⟩,⟨Z792,(R u70 Z1940 70),Z3321,Z792⟩,⟨(R (R Z1105 u94 94) u118 118),Z2261,Z3656,(R (R Z1105 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z386 1),Z1389,(R Z2485 u128 128),Z4049⟩,⟨Z633,(R u50 Z1696 50),(R u117 Z2847 117),Z633⟩,⟨Z876,(R u71 Z1994 71),Z3386,Z876⟩,⟨(R u71 Z1153 71),(R Z2299 u61 61),Z3758,(R u71 Z1153 71)⟩⟩,⟨⟨(R Z442 u2 2),(R (R Z1477 u94 94) u125 125),(R u54 (R u50 Z2560 50) 54),Z4079⟩,⟨(R u7 Z691 7),Z1773,(R u121 Z2942 121),(R u7 Z691 7)⟩,⟨Z929,(R u120 Z2051 120),Z3512,Z929⟩,⟨(R u57 Z1223 57),Z2333,Z3830,(R u57 Z1223 57)⟩⟩,⟨⟨Z506,Z1553,Z2681,(R (R Z4123 u43 43) u107 107)⟩,⟨(R u71 Z730 71),Z1848,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R u71 Z730 71)⟩,⟨(R Z999 u92 92),Z2122,Z3581,(R Z999 u92 92)⟩,⟨(R u121 Z1261 121),(R Z2380 u126 126),Z3875,(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1348 u59 59),Z2435,Z4029⟩,⟨(R Z601 u5 5),(R (R u96 (R Z1637 u94 94) 96) u128 128),(R u120 (R u117 Z2833 117) 120),(R Z601 u5 5)⟩,⟨(R u65 Z824 65),(R Z1952 u118 118),Z3337,(R u65 Z824 65)⟩,⟨(R u7 Z1120 7),Z2265,Z3696,(R u7 Z1120 7)⟩⟩,⟨⟨(R u65 Z408 65),(R Z1396 u32 32),(R u57 (R u50 Z2490 50) 57),Z4055⟩,⟨(R u6 Z647 6),Z1720,(R u120 Z2892 120),(R u6 Z647 6)⟩,⟨(R (R Z896 u66 66) u114 114),(R u71 Z2003 71),Z3422,(R (R Z896 u66 66) u114 114)⟩,⟨Z1163,Z2306,Z3763,Z1163⟩⟩,⟨⟨Z457,Z1487,(R (R Z2615 u52 52) u59 59),Z4087⟩,⟨(R u7 Z700 7),(R (R Z1794 u67 67) u107 107),Z3052,(R u7 Z700 7)⟩,⟨Z939,(R u57 Z2070 57),Z3546,Z939⟩,⟨(R u57 Z1231 57),Z2342,Z3840,(R u57 Z1231 57)⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R u96 Z1563 96),(R u120 Z2692 120),(R (R Z4131 u43 43) u107 107)⟩,⟨Z746,Z1852,(R (R (R Z3233 u59 59) u61 61) u64 64),Z746⟩,⟨Z1004,(R (R Z2138 u44 44) u58 58),Z3591,Z1004⟩,⟨Z1275,Z2390,Z3880,Z1275⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
