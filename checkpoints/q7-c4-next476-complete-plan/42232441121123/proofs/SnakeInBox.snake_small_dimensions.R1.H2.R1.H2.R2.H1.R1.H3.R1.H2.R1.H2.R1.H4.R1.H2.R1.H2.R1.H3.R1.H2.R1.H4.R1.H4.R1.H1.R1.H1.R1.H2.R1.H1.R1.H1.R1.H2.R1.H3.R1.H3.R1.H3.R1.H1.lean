import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 286739) (lf 103366039732372) (lf 778273) (lf 136349643374616)) (node (lf 1253401) (lf 16980091067) (lf 13429788191944845393964) (lf 1253401)) (node (lf 87650737709102135901454371) (lf 6912860231) (lf 140754602934462) (lf 87650737709102135901454371)) (node (lf 3020251173) (lf 119311307415701) (lf 3522881) (lf 3020251173))) (node (node (lf 148439304618014) (lf 3825655849) (lf 195720318304324) (lf 138550679928886)) (node (lf 102814874558611) (lf 69823216705591) (lf 131407411994831) (lf 102814874558611)) (node (lf 1368103) (lf 58829979607107) (lf 3383707) (lf 1368103)) (node (lf 12684992677) (lf 122060220711062) (lf 3342685) (lf 12684992677))) (node (node (lf 1220629) (lf 136901614182553) (lf 1071984270166999206) (lf 119861129461846)) (node (lf 10537361557) (lf 1144019320927797406) (lf 1851570) (lf 10537361557)) (node (lf 1035923583082487970) (lf 630853) (lf 3162391) (lf 1035923583082487970)) (node (lf 16040452263) (lf 122060489179290) (lf 3285391) (lf 16040452263))) (node (node (lf 47830836387863) (lf 105015911211163) (lf 130307900334251) (lf 136355146301546)) (node (lf 14966595743) (lf 13624729795) (lf 208915598770236) (lf 14966595743)) (node (lf 1400875) (lf 14966972615) (lf 3309867) (lf 1400875)) (node (lf 1466531) (lf 8523604055) (lf 3391869) (lf 1466531)))) (node (node (node (lf 1335443) (lf 11437260579666835947558) (lf 876643) (lf 116559507521576)) (node (lf 84122774184073) (lf 16980091037) (lf 138554371817644) (lf 84122774184073)) (node (lf 11476983971) (lf 118211393151171) (lf 17249059064) (lf 11476983971)) (node (lf 7315267629) (lf 14295793812) (lf 3195211) (lf 7315267629))) (node (node (lf 13825851550) (lf 3825541145) (lf 1612349146651181126) (lf 126456320278586)) (node (lf 120407194820755) (lf 69823216672799) (lf 140203773452495) (lf 120407194820755)) (node (lf 56628540203047) (lf 120410282221763) (lf 3260685) (lf 56628540203047)) (node (lf 4228259887) (lf 136903762026649) (lf 3375461) (lf 4228259887))) (node (node (lf 117108257235091) (lf 34638576115755) (lf 136904835915945) (lf 136353804124246)) (node (lf 12684861589) (lf 1441185969646010400) (lf 25233924152) (lf 12684861589)) (node (lf 26940786663433) (lf 14027432133) (lf 3408153) (lf 26940786663433)) (node (lf 3288719401) (lf 745501) (lf 3473779) (lf 3288719401))) (node (node (lf 10256632915856673923090) (lf 855787295844155546) (lf 129207851638955) (lf 2064508)) (node (lf 12819095703) (lf 1613893) (lf 16980476092) (lf 12819095703)) (node (lf 10994736874783114616866) (lf 1712334) (lf 3408183) (lf 10994736874783114616866)) (node (lf 12282388627) (lf 69825364451415) (lf 3539325) (lf 12282388627)))) (node (node (node (lf 2751668233) (lf 101717107859607) (lf 6913024067) (lf 102266795671606)) (node (lf 7969822186296669536392) (lf 4228341807) (lf 69826438324327) (lf 7969822186296669536392)) (node (lf 1351717) (lf 117661570228418) (lf 3195139) (lf 1351717)) (node (lf 90673421238059478307651620) (lf 1540278906820018198) (lf 3473749) (lf 90673421238059478307651620))) (node (node (lf 5570224147) (lf 12416639129) (lf 128108608643271) (lf 139650460008506)) (node (lf 981871590655615122) (lf 140200551866543) (lf 1076488969238724782) (lf 981871590655615122)) (node (lf 100617059377319) (lf 129207314768067) (lf 3211535) (lf 100617059377319)) (node (lf 7449600047) (lf 136354006204568) (lf 3359079) (lf 7449600047))) (node (node (lf 117108525703317) (lf 11584834534455803985946) (lf 16644907176) (lf 136354072559706)) (node (lf 6375612447) (lf 5033730115) (lf 141303956185273) (lf 6375612447)) (node (lf 128105521160357) (lf 5436465223) (lf 3162395) (lf 128105521160357)) (node (lf 11879678120) (lf 1024077) (lf 3424633) (lf 11879678120))) (node (node (lf 100615985504407) (lf 4094124077) (lf 1062978719843958954) (lf 139654889193596)) (node (lf 270367) (lf 117111747289283) (lf 210015244501054) (lf 270367)) (node (lf 102816082649251) (lf 5704933395) (lf 3522871) (lf 102816082649251)) (node (lf 12685041813) (lf 122610245099679) (lf 3441023) (lf 12685041813)))) (node (node (node (lf 1417373) (lf 828762948696850582) (lf 15504007331) (lf 126456051843126)) (node (lf 50031738724379) (lf 4228309023) (lf 69826438324271) (lf 50031738724379)) (node (lf 1315075283132653602) (lf 180325276237892) (lf 3416479) (lf 1315075283132653602)) (node (lf 15906218155) (lf 122609976533143) (lf 3473751) (lf 15906218155))) (node (node (lf 10403111059) (lf 136901614297241) (lf 131407143526567) (lf 128657088397396)) (node (lf 4093878299) (lf 860289795624386718) (lf 811059) (lf 4093878299)) (node (lf 127005338427555) (lf 1679437) (lf 3326223) (lf 127005338427555)) (node (lf 11745452199) (lf 14899962058) (lf 3506535) (lf 11745452199))) (node (node (lf 1237015) (lf 105016045559963) (lf 13355938164705535475786) (lf 136354877866086)) (node (lf 6375858207) (lf 97322144410151951708749891) (lf 140754200363192) (lf 6375858207)) (node (lf 8560081976655523119240) (lf 16040730831) (lf 3522851) (lf 8560081976655523119240)) (node (lf 3959840803) (lf 1826911) (lf 3539321) (lf 3959840803))) (node (node (lf 819742003801809042) (lf 8389107757) (lf 7315742797) (lf 819742003801809042)) (node (lf 10805821592) (lf 14228750533) (lf 141304358756543) (lf 10805821592)) (node (lf 837765199746654370) (lf 6107586627) (lf 3350935) (lf 837765199746654370)) (node (lf 12684927125) (lf 140202699579551) (lf 102264782405656) (lf 12684927125))))) (node (node (node (node (lf 548883) (lf 103366442385556) (lf 193520355377184) (lf 138548666662936)) (node (lf 10330428900450345598996) (lf 139100906021037) (lf 139104127639757) (lf 10330428900450345598996)) (node (lf 11208532131) (lf 6912925767) (lf 140203706269886) (lf 11208532131)) (node (lf 4094009387) (lf 14497259716) (lf 3547567) (lf 4094009387))) (node (node (lf 1433759) (lf 3825655833) (lf 195720318304292) (lf 139650191573046)) (node (lf 120407060603027) (lf 69823216705583) (lf 131407411994799) (lf 120407060603027)) (node (lf 56628003282983) (lf 12175256455500821782594) (lf 3178765) (lf 56628003282983)) (node (lf 15906218149) (lf 136903762043093) (lf 3318163) (lf 15906218149))) (node (node (lf 1243008891927830546) (lf 1116994424628641944) (lf 1044962122311188646) (lf 126458199326806)) (node (lf 12684861595) (lf 4228259873) (lf 2039929) (lf 12684861595)) (node (lf 1035927981531652258) (lf 893005) (lf 3211543) (lf 1035927981531652258)) (node (lf 16040583343) (lf 745557) (lf 3482023) (lf 16040583343))) (node (node (lf 47832447000599) (lf 102816351084699) (lf 130307900137643) (lf 138554169589866)) (node (lf 10671579287) (lf 15235342531) (lf 141304224653501) (lf 10671579287)) (node (lf 58826892337187) (lf 16040714439) (lf 3457325) (lf 58826892337187)) (node (lf 1466515) (lf 6376054815) (lf 3416479) (lf 1466515)))) (node (node (node (lf 1597587) (lf 11437260579666835947542) (lf 811075) (lf 117659019165736)) (node (lf 119307280507029) (lf 1135011022429847708) (lf 130307833036972) (lf 119307280507029)) (node (lf 12013854883) (lf 127007486173379) (lf 17249042680) (lf 12013854883)) (node (lf 4094009381) (lf 1761367) (lf 3342667) (lf 4094009381))) (node (node (lf 1204243) (lf 8120639529) (lf 1612349146651181094) (lf 128655343566906)) (node (lf 120409073901723) (lf 105015911309487) (lf 140203773452463) (lf 120409073901723)) (node (lf 10846928735012546469922) (lf 129207314784459) (lf 3293453) (lf 10846928735012546469922)) (node (lf 7449485359) (lf 136354006221012) (lf 3391845) (lf 7449485359))) (node (node (lf 10537312403) (lf 94902964506261946789871642) (lf 16644907238) (lf 138552827412566)) (node (lf 846764701413228692) (lf 1441185969645944864) (lf 25233924152) (lf 846764701413228692)) (node (lf 10920724719606218145800) (lf 15906480325) (lf 3424537) (lf 10920724719606218145800)) (node (lf 3288703017) (lf 696397) (lf 3252619) (lf 3288703017))) (node (node (lf 10256777031044749778962) (lf 846779546229620890) (lf 1071986469458690250) (lf 2080894)) (node (lf 14966579351) (lf 5704818755) (lf 2089087) (lf 14966579351)) (node (lf 102816082665643) (lf 5839167571) (lf 3424567) (lf 102816082665643)) (node (lf 12550824099) (lf 69825364418591) (lf 3359103) (lf 12550824099)))) (node (node (node (lf 1245321) (lf 105015642742935) (lf 7181459491) (lf 116560447045686)) (node (lf 7969822190145161576584) (lf 4228341791) (lf 61030076833871) (lf 7969822190145161576584)) (node (lf 24741763391523) (lf 126457663250626) (lf 3219847) (lf 24741763391523)) (node (lf 11879686315) (lf 1540282755446259734) (lf 3359063) (lf 11879686315))) (node (node (lf 10134659219) (lf 16711622839) (lf 128108608643239) (lf 117661971955796)) (node (lf 981886983952629915) (lf 140200551866527) (lf 1144045712696787118) (lf 981886983952629915)) (node (lf 127005338443943) (lf 981897982156300482) (lf 3244303) (lf 127005338443943)) (node (lf 11879702699) (lf 1794139) (lf 3408231) (lf 11879702699))) (node (node (lf 14295441557) (lf 11584825526706189451290) (lf 1925227) (lf 138553095848026)) (node (lf 2080595991) (lf 5570601027) (lf 141303956054201) (lf 2080595991)) (node (lf 128104447385737) (lf 7449747535) (lf 3195163) (lf 128104447385737)) (node (lf 3959873587) (lf 1024029) (lf 3449251) (lf 3959873587))) (node (node (lf 118209782161559) (lf 4094124061) (lf 1071985919098699946) (lf 118209782161559)) (node (lf 270365) (lf 13691822274) (lf 1720444884026638398) (lf 270365)) (node (lf 129204361715875) (lf 6107619411) (lf 3391803) (lf 129204361715875)) (node (lf 12013838485) (lf 140202699612367) (lf 3539327) (lf 12013838485)))) (node (node (node (lf 1679517) (lf 855785096552431766) (lf 15772442819) (lf 128655075131446)) (node (lf 50031738707987) (lf 8523341879) (lf 69826438291535) (lf 50031738707987)) (node (lf 11342749859) (lf 1663051) (lf 3449251) (lf 11342749859)) (node (lf 11879686309) (lf 122060287959238) (lf 3490135) (lf 11879686309))) (node (node (lf 12013723795) (lf 12416524441) (lf 127008828350631) (lf 1736788)) (node (lf 270365) (lf 1144019321196298414) (lf 679987) (lf 270365)) (node (lf 127005875298467) (lf 5167996997) (lf 3178773) (lf 127005875298467)) (node (lf 12819226795) (lf 14899962010) (lf 3539303) (lf 12819226795))) (node (node (lf 30238247673875) (lf 103916399648923) (lf 13355938164705535475754) (lf 138553901154406)) (node (lf 10805829787) (lf 13356277955) (lf 140754200232120) (lf 10805829787)) (node (lf 8560118005452542083208) (lf 13893198023) (lf 3178789) (lf 8560118005452542083208)) (node (lf 3959840787) (lf 6376087639) (lf 3187075) (lf 3959840787))) (node (node (lf 963857191877664914) (lf 8389107741) (lf 7315742765) (lf 963857191877664914)) (node (lf 10805805208) (lf 1630279) (lf 140203773386943) (lf 10805805208)) (node (lf 1053937981860438178) (lf 6107586579) (lf 3375425) (lf 1053937981860438178)) (node (lf 103366442500260) (lf 1004422578034032798) (lf 116558433779736) (lf 103366442500260))))) (node (node (node (node (lf 548899) (lf 1499191) (lf 1859683) (lf 139648178307096)) (node (lf 10330428900450345598984) (lf 139100906021021) (lf 139104127639725) (lf 10330428900450345598984)) (node (lf 11476967587) (lf 56630687883331) (lf 141304359002361) (lf 11476967587)) (node (lf 3288703013) (lf 14497259668) (lf 3490115) (lf 3288703013))) (node (node (lf 1695903) (lf 8120639543) (lf 195719646969892) (lf 116560715481146)) (node (lf 120409073885339) (lf 69823216705567) (lf 140203773485263) (lf 120409073885339)) (node (lf 56628540153895) (lf 12175328519692063703115) (lf 3195149) (lf 56628540153895)) (node (lf 15906349229) (lf 119311441764505) (lf 3490145) (lf 15906349229))) (node (node (lf 1243039678521843730) (lf 1531963) (lf 1071984270166769830) (lf 128657222615126)) (node (lf 10805813397) (lf 4094042145) (lf 3080313) (lf 10805813397)) (node (lf 1384489) (lf 13758980293) (lf 3227927) (lf 1384489)) (node (lf 8781505959783715651750) (lf 745549) (lf 3359091) (lf 8781505959783715651750))) (node (node (lf 47832446984211) (lf 855787295844221098) (lf 131407411962059) (lf 139653681234026)) (node (lf 12819095707) (lf 15235375299) (lf 17181941996) (lf 12819095707)) (node (lf 58827831877675) (lf 16040845519) (lf 3309873) (lf 58827831877675)) (node (lf 12550856883) (lf 8523604047) (lf 3441021) (lf 12550856883)))) (node (node (node (lf 1597603) (lf 11437233557518980268054) (lf 811043) (lf 1376296)) (node (lf 119309428007063) (lf 1564735) (lf 138554371571884) (lf 119309428007063)) (node (lf 15235080355) (lf 127008023044291) (lf 3162371) (lf 15235080355)) (node (lf 7315234853) (lf 1540282755446358086) (lf 3375445) (lf 7315234853))) (node (node (lf 1543675923) (lf 8120639513) (lf 1612345298024710182) (lf 1523770)) (node (lf 120409073868947) (lf 105015911309471) (lf 1144045712696983758) (lf 120409073868947)) (node (lf 100616656707747) (lf 120410416439491) (lf 3326221) (lf 100616656707747)) (node (lf 4228243495) (lf 119311374647448) (lf 3424613) (lf 4228243495))) (node (node (lf 14295408787) (lf 11584834534455804051498) (lf 15638249640) (lf 139652339056726)) (node (lf 1302559) (lf 1441185969377509408) (lf 25233924152) (lf 1302559)) (node (lf 92919941079177) (lf 1062963875027697860) (lf 3490073) (lf 92919941079177)) (node (lf 1369121227842879528) (lf 1024085) (lf 3375481) (lf 1369121227842879528))) (node (node (lf 100615582834835) (lf 855786745484361882) (lf 1071986469458690218) (lf 138555109113976)) (node (lf 14966841503) (lf 696389) (lf 210015244632158) (lf 14966841503)) (node (lf 129204361732267) (lf 6107603027) (lf 3473719) (lf 129204361732267)) (node (lf 12550824083) (lf 122610245099727) (lf 3383707) (lf 12550824083)))) (node (node (node (lf 1376393) (lf 855785096552530086) (lf 15772475619) (lf 117659958689846)) (node (lf 7969822190145161560200) (lf 8523341883) (lf 61030076833839) (lf 7969822190145161560200)) (node (lf 2751766563) (lf 126458200178887) (lf 3227907) (lf 2751766563)) (node (lf 11611234469) (lf 122610110881991) (lf 3408215) (lf 11611234469))) (node (node (lf 10403094675) (lf 101717107875993) (lf 131407277777095) (lf 119860995244116)) (node (lf 981886983818403986) (lf 140200551833775) (lf 1144045712428351662) (lf 981886983818403986)) (node (lf 127005875314855) (lf 1053955576194228418) (lf 3260687) (lf 127005875314855)) (node (lf 12819243183) (lf 12765570287405265141786) (lf 3424615) (lf 12819243183))) (node (node (lf 14295474325) (lf 11584834533905444192282) (lf 61030211084363) (lf 128658296356966)) (node (lf 4228112407) (lf 6644342851) (lf 136904835801273) (lf 4228112407)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 3244315) (lf 6789194545579406164104)) (node (lf 3691405347) (lf 8389304397) (lf 3473785) (lf 3691405347))) (node (node (lf 118209782145171) (lf 8389107771) (lf 1941613) (lf 118209782145171)) (node (lf 270361) (lf 14228693186) (lf 141304358887647) (lf 270361)) (node (lf 129205167055019) (lf 5839151171) (lf 3440955) (lf 129205167055019)) (node (lf 12685090965) (lf 140202699612319) (lf 92369177608216) (lf 12685090965)))) (node (node (node (lf 1679533) (lf 855784546461073558) (lf 15772442787) (lf 1490998)) (node (lf 10404368998033204142098) (lf 8523341871) (lf 69826438291503) (lf 10404368998033204142098)) (node (lf 11611218085) (lf 58829979623499) (lf 3482023) (lf 11611218085)) (node (lf 12685025453) (lf 122060287959190) (lf 3539287) (lf 12685025453))) (node (node (lf 12013756563) (lf 16711622825) (lf 131407143297191) (lf 138552693194836)) (node (lf 237589) (lf 1144019321196298398) (lf 203416228479026) (lf 237589)) (node (lf 127005875364007) (lf 7315497035) (lf 3277077) (lf 127005875364007)) (node (lf 16040452267) (lf 122060489179290) (lf 3391851) (lf 16040452267))) (node (node (lf 47830433718291) (lf 103916399583387) (lf 13355938164155175485482) (lf 139653412798566)) (node (lf 10805829783) (lf 13624713411) (lf 136904768684216) (lf 10805829783)) (node (lf 8560118009301034123400) (lf 14966972619) (lf 3227943) (lf 8560118009301034123400)) (node (lf 1499315) (lf 8523604059) (lf 3219847) (lf 1499315))) (node (node (lf 963870386419859607) (lf 12685107373) (lf 8389501005) (lf 963870386419859607)) (node (lf 2885984291) (lf 5839052867) (lf 140754603065566) (lf 2885984291)) (node (lf 1053944578930204834) (lf 1744981) (lf 3408193) (lf 1053944578930204834)) (node (lf 103366442500244) (lf 1144036915530023070) (lf 126454038577176) (lf 103366442500244))))) (node (node (node (node (lf 141841429446674) (lf 30239992635415) (lf 843875) (lf 100066832859176)) (node (lf 10330428900450345582600) (lf 16980091053) (lf 138554371817676) (lf 10330428900450345582600)) (node (lf 15235063971) (lf 56630687948871) (lf 17249059068) (lf 15235063971)) (node (lf 4094042157) (lf 118761551593620) (lf 3457353) (lf 4094042157))) (node (node (lf 1695919) (lf 31339772715033) (lf 61029808136231) (lf 117660227125306)) (node (lf 102815008776339) (lf 69823216672815) (lf 140203773485231) (lf 102815008776339)) (node (lf 56628540137507) (lf 120410416455883) (lf 3244301) (lf 56628540137507)) (node (lf 1433647) (lf 136903762043033) (lf 3514795) (lf 1433647))) (node (node (lf 10268876947) (lf 34638710399019) (lf 1071983720075411622) (lf 1753174)) (node (lf 12684894365) (lf 1441185969646010416) (lf 25233924152) (lf 12684894365)) (node (lf 26940786663461) (lf 15906480331) (lf 3375385) (lf 26940786663461)) (node (lf 1450033) (lf 1024091) (lf 3391859) (lf 1450033))) (node (node (lf 47832447049751) (lf 855787295844221082) (lf 131407411962027) (lf 2031736)) (node (lf 14966579355) (lf 1017924579749298371) (lf 17181941948) (lf 14966579355)) (node (lf 58827831861283) (lf 1712209) (lf 3359031) (lf 58827831861283)) (node (lf 12282388643) (lf 8523603999) (lf 3473789) (lf 12282388643)))) (node (node (node (lf 13020446866) (lf 11437260579666835849238) (lf 7181492323) (lf 139649252048936)) (node (lf 6789122479188201341064) (lf 4228341815) (lf 1957999) (lf 6789122479188201341064)) (node (lf 15235113123) (lf 127008023109831) (lf 3187075) (lf 15235113123)) (node (lf 7315365933) (lf 1540282755446358038) (lf 3391829) (lf 7315365933))) (node (node (lf 1812127763) (lf 12416639145) (lf 131407277777123) (lf 138550948364346)) (node (lf 837756402579759250) (lf 140200551866551) (lf 1144045712696983726) (lf 837756402579759250)) (node (lf 127004935774371) (lf 129207314800843) (lf 3162383) (lf 127004935774371)) (node (lf 7449468967) (lf 136354006220952) (lf 3457381) (lf 7449468967))) (node (node (lf 10537345173) (lf 11584834534455804051482) (lf 136355080093864) (lf 1785946)) (node (lf 4228128799) (lf 1441184869865881632) (lf 141303956185305) (lf 4228128799)) (node (lf 128104984289445) (lf 1695823) (lf 3522841) (lf 128104984289445)) (node (lf 11879694508) (lf 696349) (lf 3408249) (lf 11879694508))) (node (node (lf 118207768879251) (lf 1548349) (lf 1071986469458493610) (lf 139654620758136)) (node (lf 8191210140627843104918) (lf 5704884293) (lf 210015244632126) (lf 8191210140627843104918)) (node (lf 129205167038635) (lf 5704933443) (lf 3506487) (lf 129205167038635)) (node (lf 12416606357) (lf 140202699612375) (lf 3408255) (lf 12416606357)))) (node (node (node (lf 147339658756124) (lf 855785096552530070) (lf 15504007363) (lf 119858981978166)) (node (lf 1269787) (lf 4228309039) (lf 69826438324303) (lf 1269787)) (node (lf 3020234789) (lf 5436399625) (lf 3350935) (lf 3020234789)) (node (lf 12684992683) (lf 122610110881943) (lf 3424599) (lf 12684992683))) (node (node (lf 12013707411) (lf 136901614297257) (lf 131407143526599) (lf 126458065109076)) (node (lf 981886983952621714) (lf 140200551833759) (lf 811091) (lf 981886983952621714)) (node (lf 100617059360931) (lf 1053962173398221003) (lf 3293455) (lf 100617059360931)) (node (lf 16040468655) (lf 122610245001371) (lf 3457383) (lf 16040468655))) (node (node (lf 954848893111279762) (lf 105016045559979) (lf 61030076801067) (lf 1884262)) (node (lf 6375596055) (lf 6644359235) (lf 140754200363224) (lf 6375596055)) (node (lf 8560118009301034123428) (lf 7449862223) (lf 3277083) (lf 8560118009301034123428)) (node (lf 3691405331) (lf 12839492371139302883356) (lf 3506553) (lf 3691405331))) (node (node (lf 118209782210711) (lf 68723570860077) (lf 8389501035) (lf 118209782210711)) (node (lf 10805821596) (lf 116561924366530) (lf 141304358887615) (lf 10805821596)) (node (lf 129205167022243) (lf 5839151123) (lf 3522875) (lf 129205167022243)) (node (lf 12416491669) (lf 140202699579599) (lf 100065759117336) (lf 12416491669)))) (node (node (node (lf 13691617436) (lf 1515577) (lf 1053968771877191842) (lf 136351656640566)) (node (lf 120407194837147) (lf 8523341855) (lf 140203773485287) (lf 120407194837147)) (node (lf 94569275629730) (lf 58829979639883) (lf 3547567) (lf 94569275629730)) (node (lf 15906250925) (lf 118761685827734) (lf 3391835) (lf 15906250925))) (node (node (lf 801725406134829203) (lf 16711622809) (lf 1071984270166999238) (lf 139652204838996)) (node (lf 499741) (lf 1144019321196232862) (lf 1859763) (lf 499741)) (node (lf 819750800968704162) (lf 663629) (lf 3326229) (lf 819750800968704162)) (node (lf 12819226791) (lf 14698496154) (lf 3342701) (lf 12819226791))) (node (node (lf 30238650343447) (lf 105015911276699) (lf 130307900334283) (lf 1917034)) (node (lf 12819112095) (lf 15235326147) (lf 2072701) (lf 12819112095)) (node (lf 8560118009301034107016) (lf 16040714443) (lf 3457321) (lf 8560118009301034107016)) (node (lf 1532083) (lf 6376054863) (lf 3375485) (lf 1532083))) (node (node (lf 963870386419851410) (lf 12685107357) (lf 8389500973) (lf 963870386419851410)) (node (lf 2886000675) (lf 6912794691) (lf 140754603065534) (lf 2886000675)) (node (lf 3288703019) (lf 1531270608053633044) (lf 3440961) (lf 3288703019)) (node (lf 101167016476820) (lf 1144036915261587614) (lf 1245208) (lf 101167016476820))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe7a339c22b0c0d 0xb74235467580e6 0x17b42e6467785be 0x19e625e84c70b8a) (w 0x8233dc51b0bc9 0x1774298467d8a62 0x19fe00380210a22 0xb9a340c1270252)) (q (w 0xa842774683865a 0x1a1e1f983b88d0b 0x120c00f4689865e 0x1734262468b890a) (w 0x444211468d8a42 0x1a462f685668d1f 0x5c28685db0a45 0x14340034693800e))) (q (q (w 0x5c28985248a1b 0x7a292c5310a27 0x11b423981a5068e 0x1a5620a84c08a63) (w 0x82234bc4610981 0x18c1054699824a 0x1a7628e85ae8d37 0x140a34fc0ad0775)) (q (w 0x16da350c2b307f2 0x15b62b686a38b86 0x1a02352c2090856 0x173a353c06700ca) (w 0x1092354c5ab0bc6 0x5ac13446ab85d2 0x1ab61a384e484d3 0x1172357c347077d)))) (q (q (q (w 0x70c01446b18812 0x102423b84588d67 0x1ad61b186b288b3 0xe1235bc3a30739) (w 0x101c21146b9809a 0x1af617684248d77 0x86235fc5ed0b61 0x17c2360c1dd0466)) (q (w 0x1b162cb86c38ba6 0xc1c1c683570851 0x14842e684cc8d8f 0x15762e5855c8d93) (w 0xe82180c3010851 0x17b42f546cb87de 0x1372367c5cd0d9b 0x170c2c846d1847a))) (q (q (w 0x8622c8c37f0b5e 0x13222d7c1dd045e 0xfc41d046d38d9e 0x1b5e1ec839c8dab) (w 0x136a36cc3dd09e1 0xe8c26e46db8746 0x1b7e2f185e08dbb 0xf02370c2f10705)) (q (w 0x157a371c3ed065e 0x8cc10b451d8a3a 0xa04133455f83ba 0x14842f584f08dcb) (w 0x1b3e36784f08dcf 0x99a2a9c5dd0aa5 0xd5c27746e983be 0x174c2bf46eb89e2))))) (q (q (q (q (w 0x176c2a846ed8ba2 0x174628d85d08aa3 0x1bbe2b385ed0af5 0x1532361c6c309dd) (w 0x178c2d5454d8b4e 0x100c1a984ec8b57 0x8cc26d46f187ca 0x1bd60df80288de7)) (q (w 0x17aa37bc1350b5d 0x12a427e468d8d1a 0x1bee1f084f08df3 0x10a237ec4070859) (w 0x101426046ff880e 0x16462c886bc8e03 0x16a2381c1bf057d 0x1c1e27887058d9a))) (q (q (w 0x9b2384c49b09d9 0x8cc26e470b815a 0x1c3e16d83128e1b 0x145e01085170a71) (w 0xe1229cc3030851 0x1afc2d4471180a6 0x164e2f685928e27 0xe322cbc5d30b2d)) (q (w 0xf8437d87158d8a 0xa6c27847178606 0x137238dc3e10e33 0x1b342ef471d874e) (w 0x1c8611f84da8e3f 0x1bea391c29b09dd 0x48422347258542 0x170c2c34727880a)))) (q (q (q (w 0x1a3634684f08b0f 0x146628c85cf0989 0x13122c7c37f0b1e 0xa3c16447298d52) (w 0x19341d1863e8e57 0x1cbe00880868e5b 0xbda01dc03b00f1 0x178217bc2dd068a)) (q (w 0xc0c1c645198a32 0x1436287850c8e63 0x1082287c7290841 0x148c00b473385da) (w 0x1cd607a80828a47 0xb3239bc28109cd 0xc8a39cc0f10532 0xcf622e845b067a))) (q (q (w 0xe4239dc0630721 0x614163473d85f6 0x149401041858316 0x14462ee85108a4b) (w 0x1b0e10486c30ad5 0x7ea39fc50509c9 0xb94260474184de 0x1d1623b84e08e87)) (q (w 0x151e2b385ed0a8d 0x102423c82ef0841 0x159e092842c85df 0x17b6031828f0415) (w 0x10aa3a3c3750a19 0xc0c21647498922 0x8cc0ee81fa8e97 0x19ee33d85ac8e9b)))))) (q (q (q (q (q (w 0x1d123a7c1d30415 0xf8427647518cf6 0x1d562d484228ea7 0x16022f5c5eb0a42) (w 0x107c260451f8a3e 0x1d5e004800b0b03 0xb22265c22d0995 0x1d6e14a875981ea)) (q (w 0x111a3aec2950db1 0x1414273475f8276 0x19e61b586788ec3 0x13623b1c7290845) (w 0x9bc2744765847a 0x1da639486bc8ecf 0x13023b5c2370431 0x18c1c7476d821e))) (q (q (w 0x1dc62c985cc8edf 0x1dce004800b083d 0x148629085c50979 0x17162cd85a70add) (w 0x1dd620381270855 0x17c43bbc5d30b69 0x15ae2e9856a8ef3 0x494215477b8be2)) (q (w 0x146c2f884ec8efb 0xe9c390451b8b6a 0x119e233826c8b6b 0x24a3bfc0530485) (w 0x141c26b47818472 0x108c088874c8f07 0x1e1e02c838e8f0b 0x10823c4c1df04c9)))) (q (q (q (w 0x77c260478b85d2 0x16962d385a48f1b 0x10a23c7c1dd0981 0xe342cc85c30b6e) (w 0x14ce29980208b6f 0x1e4610586a70411 0x13ba37fc3030dfd 0x78c2604793852a)) (q (w 0x16c636485b08f2b 0x1302364c6a30b31 0xf4057479783c2 0x1e6e234826c8f33) (w 0xf022b8c5830ae1 0x174c2a5479d88d2 0x16b62e985ac8a97 0x13f22e9c1e50981))) (q (q (w 0x142c27e479f8a0a 0x10a438984208f43 0x1e8e16e83348e27 0xefa297c5db0a5d) (w 0x102432a47a58186 0x3a41d04655880e 0xadc1fc85008f4f 0x1eae1d183848f53)) (q (w 0xeea3d6c2b109fd 0x103c35247af81ca 0x1ec614484e68d4b 0x8222e3c5c70979) (w 0x8840e987b3851e 0x1ede13a862a8f6b 0x7fc0fd80c900ad 0x1eee07682be8f73))))) (q (q (q (q (w 0xf7c20183510719 0x13143b8839286a3 0x8c15d47718606 0x1ab400f42bb857a) (w 0xeec1dc81a50186 0x122a3dec4e7057b 0x8723dfc01b0032 0xa8412747c18276)) (q (w 0x4d410a47c383a6 0x121c00e84888f8b 0x9940618530890f 0x101c215448984da) (w 0x1f1e1f785028a63 0xf743e4c49109d9 0x1f3624f85028f97 0x17862f185e109c1))) (q (q (w 0x1dba3e7c71f09c1 0x144400347d18976 0x18d61e386348a23 0x1f4e1f483730719) (w 0x14ae00b85a30a55 0x8223eac3e709e1 0x100a0d7c1b1035e 0x6640bd41b186ce)) (q (w 0x14be297802086cf 0x173a3ebc16f04c9 0x178c2de45e18bc2 0x118e23183be8b7b) (w 0x11aa2f0c5e10991 0x1f6619784150942 0x1f123edc32f0771 0x64c0e747dd83ca)))) (q (q (q (w 0x46c08e817a8327 0x12ec39e84448fbf 0x1cf6107820b0242 0x1b923d1c3450f45) (w 0x79c3e046e583be 0x1d5e01e87568f83 0x1a389c4070e25 0x14a400b40078a2a)) (q (w 0x149e29380168a2b 0x8200bc52d002d 0x14dc01045298a6a 0x4062ac81008043) (w 0xb620c8c5630321 0x172425e42d98b0a 0x6462e18190897b 0xb62296c5a70b35))) (q (q (w 0x160c2a742d98b4e 0x14de2c185768a6b 0x15ca080c5830201 0x178c2cf454f8bc6) (w 0x158e2f185c68ab3 0x16222a0c5db0a81 0x172c2a245738bba 0x1e2e580068a8b)) (q (w 0x14a228ac5c10a29 0x168c01045298b82 0x14fe2bc853e8043 0x64a00bc579002d) (w 0x66423941938366 0xcc417341b388d6 0xcac17983828aef 0x68408f45798662))))))) (q (q (q (q (q (q (w 0x1340d0c1ff03fa 0x187407a872a8b07 0x87c11f82330bfe 0x11ac0d9848c8b0b) (w 0x166e00d80ae8b13 0x160e00481e30b05 0x162616e82f10b11 0x17da2cfc075042d)) (q (w 0x17d22d1c2290442 0x168e2d186070446 0x7f410181e1023d 0x130408381fa8b4f) (w 0x105c21f45c183c2 0x171e075807a8b87 0x1e5a2e4c41b0981 0x8c1ff45cb883a))) (q (q (w 0x12d61b284b50bb7 0x197a2eec2a109e1 0x102421045e388ee 0x1cae38c86108c0f) (w 0x10823f0c2750e89 0x19923f1c65508ee 0x39c05747e58c0e 0x1f9423b86648fcf)) (q (w 0x1fa614a84f08fcb 0x103c3a4472b8e56 0x1fae075807c8e93 0x1fb623981b302f1) (w 0x111a3f7c02706ba 0x18c1c947f18272 0x1fd6147824e8fe7 0xa2244c1770911)))) (q (q (q (w 0x11ba3fbc3f707f2 0x74c104416d82da 0xf741f086408ff3 0x1ff623a84e48ff7) (w 0x1ffe2ee85630bdd 0x6422a2c5450a65 0x127c31c419188f6 0x200620384090c6e)) (q (w 0x1a4a401c28f0c45 0x8e426d409b8136 0x72c0b28190900b 0x85a0b2c11704e2) (w 0xd8c1884191897e 0x201e150820a8397 0x1d220e4c1c90a49 0x1cc10b4809824a))) (q (q (w 0x20361bc85629017 0xe94407c0730739 0x204e1d184d69023 0x120624080170b7d) (w 0x1ada2dfc37b000d 0x143240ac3d900b2 0x144a40bc36f06e2 0x1e9240cc3cf0796)) (q (w 0xd2c179801f05ba 0x1f9a3d2c1a50712 0x7c35683bf006a 0x6943de87a50192) (w 0x1e8a3d2c4e709ca 0xaf427247bd86ba 0x16841eb42bd89ce 0x18c2fa4017802e))))) (q (q (q (q (w 0x20761b5838e9037 0x82c0d7854500d5 0x207e40c867c80d7 0x193216ac2d50ac5) (w 0x16436b482186d6 0x15a42f7820b09e2 0x208e08481788daf 0x203a412c3e11039)) (q (w 0x115c0b44827874e 0x94e07f825288af 0x1eaa414c4bf0881 0xddc1c7482b8082) (w 0xc4034482d805a 0x136a417c393071a 0xf7c33e48318752 0xbc04e40d981b2))) (q (q (w 0xf3431a40d381a6 0x20ce13a87588c6b 0x9de13b847f09c1 0x93412881db0139) (w 0x201e0e9880684a3 0x15f241ac0d30f85 0x4f4223457d8a9e 0xcfe19f8402906f)) (q (w 0x130241cc0e7077d 0x20f60f3883b883a 0xee241fc1e90981 0xb6c17948399072) (w 0x1cc1d387809083 0x210e1b5838c8f03 0x211617e83750719 0xb74423c34505e5)))) (q (q (q (w 0x212e09287f89093 0x213611480f50599 0x213e21484b70719 0x17a225ec69d0979) (w 0x6040b445378a6e 0xba41c140fd81fa 0xe7c1b0870e82d3 0x17a625f87ec8303)) (q (w 0xbf61ba82fd0721 0x105c1bac419001d 0x214607180788fdb 0x214e1fb84a90a05) (w 0x85242ac3a30735 0xadc03d48578466 0x12f625e842090b3 0x85401982ad00f5))) (q (q (w 0x108242dc2330d82 0x9b20b4c40502d2 0x15a242ec267032e 0xf7c3f9485f8ac6) (w 0xa141a5801e8fe7 0xa1627384e50506 0xa2400f48618f4a 0xc1c33f4287850e)) (q (w 0xb0c107467f860a 0x14d42b8814b010a 0x1cec2cc859d0a3a 0x49403183030022) (w 0xb0e364842c8297 0x3da28ec05303f9 0x39415c40e181c2 0x1b261ae83be8a6b)))))) (q (q (q (q (q (w 0x13fa39dc40f0b6d 0x37407b4863893e 0x1432432c0950122 0x462433c40b081a) (w 0x156e40b81198ab6 0x6be15381af09dd 0x138228cc51909c1 0x2ec164486984ea)) (q (w 0x1f52436c0bf10d7 0x14842e642a5854a 0x21be033838e8fab 0xc8a106c5710419) (w 0x17c10542d185a2 0x35c27843238552 0x14ba06bc2a90416 0x4fc22342a9892e))) (q (q (w 0x1ff63fe842090e3 0x1fa439c44909b9 0x1bb4164487581ba 0xac413646ed8992) (w 0x70c160487782ea 0xd561aa842890f3 0x111243dc17504d9 0xa04100487d8266)) (q (w 0x15ac2cb873c90ff 0x75c1b885628e7b 0x22060df814086e3 0x13c2441c2af0a05) (w 0x140a067c0cf01a2 0x11aa068c4a507e6 0xe3a442c3b906ca 0x13c2443c37307b6)))) (q (q (q (w 0xfa41c7488987d2 0x223624884ee9117 0x872445c3731115 0xf6c1c6488f80ee) (w 0x224e181889186e6 0x138244ac0e300f5 0x20a44bc47f04f2 0x454349408380c6)) (q (w 0x8f408f4115822e 0x111a44cc1fd0402 0x7ea44dc415093e 0x30c057489d823e) (w 0x6760ce81ce913f 0x13b23eac7d50989 0x1541c248a187d2 0x22961a582f29147))) (q (q (w 0x176428f87670591 0x1d9e11680f5099a 0x212e321884b0c4d 0x82c09280630bf9) (w 0x872453c84b0412 0x1ea454c5010b8e 0x1b241dd48ab81d2 0x13402a80b08d93)) (q (w 0xdc40ea8006915b 0x33c0d5867c915f 0x1bb2458c4ef0dd6 0x4cc22044018802) (w 0x1ec63d8868a9167 0x16fa45ac1df0a39 0xe8c1c1437986f2 0xfc405483ba8b7f))))) (q (q (q (q (w 0x1afc2c9884e916f 0x213e22486d08d7f 0x22e60f581ed001d 0x7a45dc1a5003d) (w 0x7ec13fc27d04fe 0x32445d48bd83be 0x11c245dc1ff03f6 0x220410b48bf82ee)) (q (w 0x19dc42348c18432 0x1e2614087888cef 0x254049803300fd 0x230e16f88a4908f) (w 0xbca462c23d0899 0x2b41df48c785be 0x1d0608887409193 0xe22465c3e10a35))) (q (q (w 0x14c1d748cd809a 0x234602483ae919f 0x9aa469c4770845 0x1aa421248d5815a) (w 0x62416346a9898a 0x236601c83ba91af 0xc4a46dc45f0771 0xcc3dc48dd85c6)) (q (w 0xa7c15448df83fe 0xcc41dc42a9853a 0x1a6e14d869a91c3 0xa7614e849d09dd) (w 0x18603083eb071d 0x1cc2107c225041d 0xc4a471c37307d2 0xf7438c48e585c2)))) (q (q (q (w 0x239e11584c68e33 0x108a474c103023d 0x11dc20487450e82 0x1d060ee885688ef) (w 0x1d161f3829f09e1 0x73242bc231042d 0x63c1674187830e 0xa7c37d41898312)) (q (w 0x23b6088876291d7 0x127427781ad0a61 0x23be0ee8694835b 0xb2416781a90399) (w 0x1d3e147874e8353 0x802478c12d0429 0x9bc28c48f380a6 0x23de14084e891eb))) (q (q (w 0x16ea47cc105023d 0x8ec0ff420d841a 0xf9438445bb80a6 0x237c00488c091f7) (w 0x86247ec1dd0f72 0x23fe0ee80730462 0x2252480c2a10ff1 0xe442848958072)) (q (w 0x23961ad88e490a3 0x22fa411c1b91045 0x10643f848bf883a 0x1fbe1b287ee8fe3) (w 0x216a2c4c2df0b11 0x8840a5485b83ca 0x12e625c88ae8297 0x12b62568027095d)))))))) (q (q (q (q (q (q (q (w 0x167a257c0c1003d 0x114c3f1459f83d2 0x1a6e111869a8fc7 0x1ad2457c1c10051) (w 0x6d40ae490381d2 0x1a9e353838e920b 0x13fa483c1c30961 0x129427e4909894e)) (q (w 0xad4484490b87ee 0x243609882149213 0x1082487c2f70771 0xa3c4194911880e) (w 0xe405749138446 0x245e1988310922b 0x2466434871f0fd1 0x1162389c4910e25))) (q (q (w 0x1c7c434431b8636 0x116e0b0845a88b3 0x1eba38fc0a504d5 0x38c48a491b81da) (w 0x24762558502922b 0x87248fc00b00f5 0x1124220492180ea 0x1ec63d884e49247)) (q (w 0x249620e81bb02f1 0xa3c493c2250f21 0x11ac492846e9253 0x11ac0de8178924b) (w 0x1de4298492b88e2 0x8cc01981a0925b 0x24be0f480090d82 0x1e2498c1c1027d)))) (q (q (q (w 0xd7c1dc49338066 0x110c4818440926b 0xca41dc49038432 0x1a2c2364937803e) (w 0x6940d182029273 0x24f614d866a9277 0xa249fc34b0711 0x250e1f9894187ea)) (q (w 0x234a4a2c1a30401 0x63c46b48d38812 0x7ec3bf8200831f 0x235e18e85248eff) (w 0x2c24a3c283003d 0x13fa4a4c26b01ca 0x5cc014494b8956 0x11040e5844282e7))) (q (q (w 0x253608d81fa8397 0x146e248851b0e91 0x17da4a7c2b51239 0x1f5a2fbc22d044a) (w 0xcac00f47d78506 0x25461dd83b9014a 0xe824a9c1350431 0x12ac01449558fee)) (q (w 0xad410a49578952 0x47a4adc13d12b3 0x25763dc80570032 0x24324afc417001d) (w 0x73a4b0c1dd045e 0x66e0ae815b0336 0x1f124b1c50b0a01 0x9924b2c1dd045e))))) (q (q (q (q (w 0x10f41d0445b88b6 0xe8221ec3f900ee 0x3b4359496780ea 0x2f400b46b386ca) (w 0xecc1be8087067e 0xff41d880f51066 0x5942a685a50a3e 0x13342ea85d70bb2)) (q (w 0xf6430284c30022 0x1d43f640178c1e 0x25a618684468c1f 0x3a447c2b7111d) (w 0x255c3f6896b92d2 0xa24abc88f1242 0x3a4b6c96707ee 0xc244aa496f861a))) (q (q (w 0xfe44b649718052 0x43c1b3496d92ce 0xe24045838286cf 0x25d615b802892e7) (w 0x15940d44977856a 0x14de29b824e8353 0x7a4014813d1241 0x255c1cc87f09243)) (q (w 0x25aa4abc13d043a 0x4f44ab84bf03ce 0xfde1fc83f71242 0xfe60f481e7001d) (w 0x2ca490c7ed088d 0x26404d49578186 0x26e22884448133 0x1c424b5c11d0405)))) (q (q (q (w 0x12fc0ff4979874a 0x25f60ed852092f7 0xefa4bfc0ab0775 0x21fa4c0c6c90f46) (w 0x1254215487f83be 0x16c429841238246 0x38c01c807e8b63 0x1c7e13f871e80ff)) (q (w 0xfcc1dc835f09f9 0x261620c84c09307 0xc9c46349878896 0xfcc0f583b90982) (w 0x262e20486a89313 0x7ec100823b00ad 0x263e28484e4931b 0x19224c8c00d05e9))) (q (q (w 0xc9c179499387c2 0x26561818656864f 0x19ac32b851b0cbd 0x2654248873a932f) (w 0x1cee33586570cbe 0xf8432349998c8e 0xf84321499b8cd6 0x19c41f0864a933b)) (q (w 0x3419383b8933f 0x191c4ca87129343 0x178c33586570cbe 0x268e11e81fa8e27) (w 0x19a24a6c23d1299 0xd7445f89a58e26 0x262417489a107da 0x2614364825909d2)))))) (q (q (q (q (q (w 0xc9c343498983d6 0x1c143f14327801a 0x198432c866d111a 0x18ec1b586468cb3) (w 0x2686207842a8e0b 0x42e223810b0981 0x1d2e326874b0cb9 0xafa4d3c0c1015d)) (q (w 0xc9c4d4c025004e 0x3941de43279312 0x131c33743bd81da 0x1a7436685d509e2) (w 0x196433749898b52 0x70c0dd846c8cb3 0x26b64cd84f09357 0x131a3bcc7791011))) (q (q (w 0x178c33448098bee 0xac41598028935f 0x2bc00d82f29363 0x8c00680091302) (w 0x26d620e89aa9367 0xe5418849b39366 0x246c4d98028936f 0x1b3c40449b3864e)) (q (w 0x26e60f589848d9f 0x1b9c3f249bb9366 0x17dc40489890b9a 0x1f9436786708fcb) (w 0x22d411d844e8d9f 0xba44dd86590d9e 0xa415582b1051a 0x1e8c1dc83d91236)))) (q (q (q (w 0x260412c84e9064e 0x1132227c9b31322 0x7ac2278985129a 0x26d44d9898104b2) (w 0xc9e193891b0052 0x113e00d801d0515 0xbd417c800b0b35 0x18fc1e686708b37)) (q (w 0x19ee33d88688cb3 0x1302367c5e309c1 0x166c1df47e585be 0x202601182f70b37) (w 0x13a24a6c035134d 0x1a1c0144989913e 0xbdc1de82bf05ee 0x1f9400743bd9012))) (q (q (w 0xefc12f84c08fcb 0xef417b82f505be 0xef6224887085ef 0x7f2404c8490771) (w 0xbcc22788718476 0x1d5c21883af0136 0x264601e8795070a 0x1d5c26a84490341)) (q (w 0x3c01e8991070a 0x18b433d88d29323 0x19ee08885e30cbe 0xe1426a86690406) (w 0x2bc22380c30896 0x264400582db05be 0xfbc37a80e5129a 0x39440483f309f6))))) (q (q (q (q (w 0x80e17b83271302 0x234e33184910cb5 0xee24c8c2db0621 0xe124d3c0270f46) (w 0x26a4d9c981129a 0x26cc1ca83970dee 0x26c1d186f28137 0x8dc26d409b8a0e)) (q (w 0x26c225844d0746 0x269c013850707fe 0xafc15d81c3037e 0x26e10182f71236) (w 0xa2101c309001d 0x7740ff430987da 0x199400b866e934f 0x1d6430040178c62))) (q (q (w 0x17cc2e8851f099a 0x87c00b84f10be2 0xffc1d285af0432 0xafc15d8027037e) (w 0x21241dc83d909f2 0x2bc48a84cf007a 0x9bc4a680c3070a 0x26c274898109ca)) (q (w 0x5e17b891b051a 0x1f9204dc2dd001d 0xc9c4c080ad04be 0x9c15c4017802e) (w 0xbde20786788577 0xc9e0ee88df0431 0x174630a884b0c15 0xe841cd83a710a1)))) (q (q (q (w 0xa41ae88c88ccb 0x1a7c04d83b88eb3 0x70c0b689248137 0x5c0e1867702db) (w 0x19dc34480288cef 0x246c15f80171236 0x9841df46778cee 0x5c42486b308de)) (q (w 0x80200bc6771012 0x111c32a467784fe 0x1ca430347e5880a 0x212e2e5800e8e53) (w 0x7a401f49b38f2a 0x26d607480e5001e 0x13f24ddc231134d 0x8bc4d349bd8386))) (q (q (w 0x7ec1188056937f 0x78c00749c18402 0x78c02b49c383c2 0x1d4e3a98626938b) (w 0x19da4e3c0e90051 0xf84322467783be 0x272e1f980289393 0xc2442a49cd8562)) (q (w 0x273e16f878c8613 0x274632b84910cbd 0x18e24e9c7730f29 0xa543154639879a) (w 0x275614a862e8c57 0x2542c188750121 0x18bc15086208123 0x21d609e821c812b))))))) (q (q (q (q (q (q (w 0xe144ebc0e71299 0x275c1df49d99302 0x5cc23649db8772 0xa6c30849dd883a) (w 0xe141fa894c93bf 0x20224f0c8091302 0x7844c249e393b2 0x7f40a8820093cb)) (q (w 0x4740fd49e7889e 0x6c3cc89e693d3 0x278c073838105e6 0x114417a88091302) (w 0x12ac099844693cf 0x128c073802893d7 0x2124404846b077e 0x3a3ecc7d9082a))) (q (q (w 0x9c0bc49ed8152 0x1f6422549ef88de 0x6f423849e793ce 0x53c4bd49f188d6) (w 0x740be823b038a 0x11444c384c10266 0x13d43cc802905e6 0xe1427280c3075e)) (q (w 0xefc4ed82f509d2 0x5c1f983ef0f46 0x279a0a7c9e71012 0x1f64225814f131e) (w 0x5f6019800e829f 0x13a20a7c14f0895 0x25ee19587d9850e 0x53c41c80250f46)))) (q (q (q (w 0x74c2b1414f93ce 0x263e05e858e930f 0x17424f3c28f0c39 0x17463138615051e) (w 0x17f6321876f0bf9 0xeec1df83f30f45 0x77411781fa93e7 0x27de1f0862693eb)) (q (w 0x1d4a442c32f1109 0x208431f47538f26 0x208607183a08c7f 0x18a2337c9930cdd) (w 0xf343124993852a 0x200c31849f98c5e 0x27ee48a83ba9007 0x13c431584911325))) (q (q (w 0x18ae31c86628923 0x1e623dac1250f69 0x15a4c9c3bf1072 0x80610081fb047e) (w 0x19a24fec3cd0cb5 0x27f431b49ff879a 0x130408381a09403 0x77411989a71407)) (q (w 0x264c4ed81fc940b 0x113400d844f047a 0x281e0a7884905e6 0x53a504c4cf09fd) (w 0x10bc5044a0b8e7e 0x264c4ed84c1070a 0x212417982f50036 0x53c00b8a0b140e))))) (q (q (q (q (w 0x1e8c012894c885f 0x191a503c9db1302 0x4f410a4a09932a 0x28364ed83849417) (w 0x1d5a0bcc17908dd 0x1f9c1ff800913de 0xee41df8839096a 0x6c00e8a0d0746)) (q (w 0xbd4217884905e6 0x9c2ed442f829e 0x13544c281a08bb7 0x264c2248a0d0702) (w 0x10bc42482f30036 0x14920a7c14f05ea 0x1d443f1442f835a 0x1d464dc800e8a4b))) (q (q (w 0x53c42488c90896 0x1a742f386ce8fc7 0x19a44d7826f02d2 0x77c45f810f04ca) (w 0x77c260800f11ee 0x5c4248385009a 0x3a0b4c14f05ea 0x41c00745e7930a)) (q (w 0x21240ff84c11192 0x1f8c0b4838109aa 0x53e17a814f03be 0x18ea0b4c17704d9) (w 0xa6c30c417793fe 0x1a7649e861c85eb 0x13a2367c1ed0981 0x2ac13647e38506)))) (q (q (q (w 0x186e14d861a917f 0x198633085250cd9 0x5a2336c9d109d9 0xedc3cd416983d6) (w 0x27c4014479b897e 0x19ca442c839110a 0xdac3984673844a 0x27be34e84f0927b)) (q (w 0x11424e7c9cf029d 0xbc44a349f193d6 0x6f4223494789d2 0x12442764a0f8372) (w 0x138430387b68923 0x13142e785ab0dbe 0xba433489af0cce 0xb744e782df110a))) (q (q (w 0x20e44c44a11829e 0x2c4e78a11077e 0x10824c4c14f05ba 0x17c42d689af0caa) (w 0xef433582e90cda 0x284616f82db001a 0x184a4d2c4491349 0x26942d34a13879a)) (q (w 0x227c3d584d50032 0x20e44ed89e30fce 0x12ca4d2c2e9077e 0x2c4d24a1586ca) (w 0xfc401449a585ba 0x181c3154a1787da 0x9bc27085e50b5a 0x740ee811f1382)))))) (q (q (q (q (q (w 0x19a44d782f90036 0x5043a0462b85d2 0x2c3158a109433 0x1124389462b801a) (w 0x269450b86690c56 0x18ae1ec82e9142a 0x18ac4d280230b35 0xb7416f88851312)) (q (w 0x5522cdc9cf029e 0x6dc22686690cf6 0x4c27f894b115e 0x27841d484cf09aa) (w 0x6c1fa83f305f2 0xfd401489f30fce 0x5c4e7859b07e6 0xb7c44289890016))) (q (q (w 0x227a00bc14f05ba 0xefc41c84c104b6 0xea4388425b89d2 0x227c00c88988b37) (w 0xee2315c0af129a 0xb7416f825b002e 0x270200bc14f0016 0xa0c134414f83ba)) (q (w 0xfd44a5802884b7 0x4944cb426987e6 0xb7630686570c3a 0x19ee13f81df0401) (w 0x191430a81251341 0x200a305c60b0c86 0x2ac1e04645852a 0x6ec0bd47118052)))) (q (q (q (w 0xa2389c6e904d6 0xcb40074885865a 0xe0c46783889313 0x265e47283a0919f) (w 0xee40528329003d 0x7b446a49a58776 0x267444689c891ab 0xa2373c6cd0dce)) (q (w 0x1a1a4cec2ad0556 0x1d6434f49899312 0x270605183ba8eb3 0x10a24e4c0550711) (w 0x1b400749cf8822 0x18b4342861c93c3 0x8ac11685f49423 0x16f418d83b89437))) (q (q (w 0x16ac36f84768637 0x13b415484f0943b 0x23e60ca88f88553 0x244250fc3d30a25) (w 0x28862d5847d0682 0x176428f827b10d5 0x288e1a1842090d7 0xf9c50fca1f0cf9)) (q (w 0x106c2bb4a2587ca 0x289e00b834c8aef 0x122620e81eb0911 0x9b41f881750051) (w 0x2b40f6869f0dc6 0x77c38f801e9453 0x28ae42483888e3f 0x9f408e81df03f5))))) (q (q (q (q (w 0x2ee05d81a8945b 0x12020d4c1e711e1 0x1dcc3674481831a 0x23c60dd82668d9f) (w 0x1bf2517c32b04fd 0x25f42864a3185f6 0x7f240bc523102e 0x2542062c0c5018e)) (q (w 0x41c3dc497d8366 0xe6c3b982e3083e 0x1a2a3dcc4c1045e 0x28ce2748871009e) (w 0x1c7a4fbc79313ed 0x1d8a231c0a508c6 0xcc4007471f880e 0x28de056800e946b))) (q (q (w 0xe2251cc16f11a9 0xd2c1a38a3b93b6 0x139c2728281050e 0x28fe1f784fc947b) (w 0x1722520c86913f1 0x1e7446a41ef83de 0x25341c4479d815a 0xac4244800e9487)) (q (w 0x27e43f08638948b 0x1f8615a84fe8c73 0x233a523c6810859 0x23340074a499012) (w 0x293617283be9497 0x293e1bb83e30d01 0xeea4bec32f12f9 0x3944a64a439486)))) (q (q (q (w 0x18da528c3bb0712 0x1a7c0074a53879a 0x1ed42b6856694ab 0x295e434862c8adb) (w 0x140a52cc8091485 0x261c30e4a5b8962 0x3a404949878e0a 0x74c4944a5d81be)) (q (w 0x297e0e189749253 0x298601280230961 0xd8c1af82e7001d 0x59e0b3881694c7) (w 0x19e240bc23100f5 0x18a43128627080e 0xd061a08a2294cb 0x2c19680af0781))) (q (q (w 0xad428140af804a 0xaee01282ba865b 0x1402511c7bf09d1 0x1ed43064a67920e) (w 0xcd23dac6570c3a 0xa3c29b4a6986be 0x14de0e9827510d2 0x27b647089ed0775)) (q (w 0x14e2535c935120d 0x23941dc4a6d8eee 0x23f2538c39b14df 0xba42df4a73904e) (w 0x232e465853894eb 0x16ca53bca6f10a9 0x5f218dc5390636 0x281426088c10836))))))))) (q (q (q (q (q (q (q (q (w 0xeea0bec5cb03ba 0x8cc0be45398cca 0x14e6537853882fb 0x7ec02081110b21) (w 0x2422c8c2ed03fa 0x246029823f0752 0x29ca332c3cd0c75 0x266c39d4a6f8466)) (q (w 0x284239dc6470e0a 0x197c306861d0ef2 0x130417283b88ef3 0xaec4834a7383ba) (w 0xc5253cc50109fa 0x212a057c577015e 0x2724057884b919a 0x2be404844b14ee))) (q (q (w 0x19ac4e8831b0c8d 0x29dc32a865f0cd2 0x2be2258177015e 0xe0c52884cf0a01) (w 0x5dc22580af1012 0x1874207856c815f 0x191c32f860d132a 0x29b4305431b8c5a)) (q (w 0x259c007456d8eee 0xee426088e5083a 0xbb431d460b91c2 0x2bc32b4a6d8842) (w 0x1de64e88778815f 0x68c49d89c503f5 0xcd400d89fa9277 0xee4195873a938b)))) (q (q (q (w 0x7743828591050e 0x164620380af0c76 0x29c439dc4cf0579 0x16424fdc44b015e) (w 0x11344fd844b047a 0x16544cd893c8b23 0x27ee31d89870c8e 0x195a53dc5390895)) (q (w 0x29ec4fd45918b22 0x16443168657080e 0x17c44fb89ee8b23 0x274432f840f0ada) (w 0x1e7c3d88a6a8adb 0x2bc22585050a02 0x1a2c50345918b22 0xeec1c180c1002e))) (q (q (w 0x16443d284cf070a 0x1372057c44b015e 0x15a2c8c3a70482 0x1a6a060c0350182) (w 0x15a60e985630ad2 0x17b60e982230bd9 0x17b24fbc23309b1 0xaec28146ef8dde)) (q (w 0x1d1e1bb874693f7 0x29e2535c5510139 0x141426c87b10466 0x195a53cc177015e) (w 0x122a3bcc66b0ef2 0x217c2f64a7b868e 0x181431f862303a6 0x184a31fc64d0c62))))) (q (q (q (q (w 0x17ee31985fb0bda 0x17ba2fec5fd0c31 0x18b43c98633930e 0x29e432a863f13a2) (w 0x29f608381fe8c7f 0x130406082e5083e 0x8cc0ee83bb0772 0xb9420f463f8c7e)) (q (w 0x269c260811b14ff 0x14e411981dd140a 0x18fc1dd83b90182 0x191c14a87168c7f) (w 0x19ac32b862d0e0a 0x8fc38e49a794f2 0x2bc31f89a70e3b 0x14e40ee860a8c7f))) (q (q (w 0x2682305c63f134e 0xc9224ac4950252 0x14b416c838d07be 0xa4c07886ec85b3) (w 0xb4619d82d0864b 0x191219dc361136d 0x10643af4245848a 0x191607689cc8c7f)) (q (w 0xee2376c4a71489 0x103c091475f87de 0x42e20c810a8247 0xe0a1fbc4ab07ed) (w 0x77c38949a793b2 0x26de27589ee8e27 0xe0a231c463003d 0x12ec3fa49cd93c6)))) (q (q (q (w 0xfde15a83f68feb 0x1ff24d6c4eb1359 0xeb426d47fd8b56 0x24f43fe859493b3) (w 0x4843a047fd85da 0x1dbc2e285ec93c7 0x4561e781148b8b 0x27fc28287fd0c8d)) (q (w 0x27ba3b7c60b07b2 0x1dbc1ec866b0c66 0x1d2a319c60b0c76 0x165c35185f10fd2) (w 0xdac1ec838f0b32 0x1d042af812100b2 0x1dbc30585db0f76 0x18b431d86330c8e))) (q (q (w 0x1ec432a438f8cae 0x14143d846338a0a 0x1dbe203838e8e97 0x20d2319c63313f9) (w 0x1c291855504e2 0x194003c40d10ce 0x16416b855f0c32 0x20941c683cb079e)) (q (w 0x17c42f785970a9e 0x176c32e87bb0fd2 0x18dc32186290c66 0xecc1c784b70ede) (w 0xee216bc60b07b2 0xb5c333438f86b6 0x17b42a3808285af 0x1ffa041c0f50446)))))) (q (q (q (q (q (w 0xcc4239454783a6 0x129c0ba86ed0836 0x18ce19887108aab 0x5a401183f514aa) (w 0x2b443b46438156 0x190a2aac55503da 0x1554376c0290566 0x1dcc41f47118d12)) (q (w 0x1ff60f2876a8edf 0x1ffe1fa82b30a01 0x85241ac305139d 0x21740bd487783ca) (w 0x3443218028939f 0x120c23146438aaa 0x1abc246446391ee 0x130c3c682d68d5f))) (q (q (w 0x118c51c800e93df 0x10740bb84638502 0x130c16b89ef0836 0x28e607a860493fb) (w 0x2b43ce8a2f0781 0x6447c867a8f3b 0x77c389826b003a 0x13ce4e884f28cf7)) (q (w 0x1e2414686e70ea9 0x11d42ed87df0cd6 0x44408e88f7134a 0xa0432a81df1346) (w 0x27bc20f84c305ae 0xf84279475593fa 0x47c0d188f6945f 0x19ec0528201148b)))) (q (q (q (w 0xa044f787730eaa 0x27f426182d703be 0x1d560fc826a8cf7 0x28ba33dc67b02ed) (w 0x4143c4828d0bd6 0x11d43df82010222 0x2432a81df11ee 0x130c16b828113fa)) (q (w 0x17ae0bb866b0cf6 0x130233dc2810ec1 0x1d8612e83bf14fe 0xb5c2f5867b13fd) (w 0x130e323863b0986 0xe7a2f5c7df11f1 0x1cc2e983ed11ba 0x86233dc3a7104e))) (q (q (w 0xfb44ce47df8dea 0x209c11c880b13df 0xd2c17c482783ca 0x27f60db815c85f3) (w 0x9f419586af08dd 0x21e40ba88d504fe 0x1b8c1f8899d0052 0x3c51480ad0f3a)) (q (w 0x172c26085c908c6 0xf0213ec4c303be 0x1f2430d46af90a2 0xbd627982f509e6) (w 0x17c42d686bb0cad 0x23dc1ec847505ea 0x13c088811d126e 0x170443889a3001e))))) (q (q (q (q (w 0x19ec33581df0502 0x186e13e84c30482 0x7ea33dc2810b81 0x77c140867b148a) (w 0x243230dc61b047e 0x1ee233dc1e50556 0x9f411b867b142e 0x1aee26181e50c36)) (q (w 0x116e23a84e308b5 0x7440e2810f0ec1 0x16f422d84e90506 0x84432f84ed0bde) (w 0x237426b84dd073e 0x174c0f28655089a 0x285c15583ed07b2 0x29c433589d10986))) (q (q (w 0x9f425684c30d76 0xa0e42883ba8423 0x10a432b445b873a 0xbd42f887770caa) (w 0xe7c17d866b13a2 0x116c1ec83f100f2 0x9f4261861b0422 0x4b439d819a8423)) (q (w 0x4c1dc82e5001e 0x8dc33d85d3074e 0x12b611b867b142e 0x1a4a30dc5390985) (w 0x1af417f8421031a 0xdc417783cf05da 0x10a43ba865f0c76 0x29ba0c6c9d10caa)))) (q (q (q (w 0x15242d586bd0222 0x3d41148011010a 0xbfe26185ff0c1a 0xbfc02c89970771) (w 0x87217fc4c30caa 0x197c28d812113de 0x18ec17f83d9072e 0x195c1d381e5095a)) (q (w 0x130c36782110cd6 0x1ddc0c6421184fa 0xbd42f885ef0b5a 0x187432b861b07b2) (w 0x5dc13e866b0422 0x84603a800e831b 0x172c0ee85af0b92 0x6343058a170262))) (q (q (w 0x293213ec17d0986 0x46c20f82ff8c56 0x1cc0ee83270982 0x10a417d839f00ea) (w 0x195c33685f10eee 0x4c432a866b13a2 0x182c1f883d9142e 0x8dc0c6827d0986)) (q (w 0xc9e37a855e84fb 0xfb413e83970b5e 0x130c0c6860b07e2 0x8cc22684dc84fb) (w 0xc9c360427d84fa 0xfb413e8397064f 0x130c0c6860b07e2 0xf2c1e7848084fb))))))) (q (q (q (q (q (q (w 0x17c42d686bd0842 0x18b43f4840705da 0x19ac32b863b08a6 0x11ec2ad448189be) (w 0xbb435e85630c0e 0x17bc316865f03a6 0x1ddc3ba86550b5a 0x18ec4e882f50be2)) (q (w 0x1204335861d0cae 0x182c0a2827d07b2 0x141c2da42f5831a 0xbd617a81768903) (w 0x18b214dc29b0415 0x1cac2f8856b0f6a 0x9f40c6860b07b2 0x1aba0c6c66b05ea))) (q (q (w 0x9f61cd839d11ca 0xbd611b867b142d 0xab437a80ad0405 0x265c10b812d0782) (w 0x8dc0f287fd0742 0x7ac41d420385ea 0x12b603b802885eb 0x1d5228dc06f073d)) (q (w 0x23f450288f90182 0x15260ef88270466 0x1caa2adc8f104d5 0x1f7c40545ad8ef6) (w 0x12322d7c0730472 0xa230dc01b0032 0x6a433d80771312 0xabc34f82370406)))) (q (q (q (w 0x130c0c683ef0c16 0x6341f7860b0a92 0x6341f785390986 0x2744391418d8986) (w 0x130e06782c88407 0x3a29cc44d09ad 0x1a7c0b8816b134a 0x15263e784f082d7)) (q (w 0x19ea305c1ed0e15 0x19b6014862b846e 0x19ee1af835b087d 0x1abe22188af087d) (w 0x1e2235dc2370fb9 0x22fc014416b82d6 0x4e622081390212 0x110c21f81c10965))) (q (q (w 0x1a7c3f6878c8dc7 0x22141dc470b831a 0x1a0a391c027004a 0xb8400746838616) (w 0xee41dd80ab0d5e 0x1d560e184b28e77 0x1abc37a86b50881 0xd7c1ad863e8ec3)) (q (w 0x1124219892e8eeb 0x1b344db866a8f3b 0x273c13647b58bbe 0x19a43da84e08f73) (w 0xd841b2843e8f6b 0x3c0f687b88f93 0x182c00747cf8046 0x182a3eeca15037a))))) (q (q (q (q (w 0xa4222800f0372 0x1d54222460b8fba 0x3a305c60b0dea 0x1c2c30580270eb2) (w 0x1e3420a8419082e 0x7d426e460b831a 0xe641ca855b007e 0x3c01483ff015a)) (q (w 0x12fc385860b06c2 0x6343c68419082e 0x1d564d787b48c17 0x1d523acc2c10f71) (w 0x105438583d90502 0x156c137818d0f1a 0x105420c84bf0eb2 0x6343c687ed015a))) (q (q (w 0x6343ce87ec8eab 0x182e30587550f1a 0x182c05580ed0f9d 0x1e3420b8419082a) (w 0x10fa305c18d0e16 0x2472185c4a90616 0x243c341470b8562 0x1c2c014818d001e)) (q (w 0x257c34f818d0c16 0x3da3aac18d0d3e 0x26e43aa40c5818a 0x12ac09c4755831a) (w 0x10640f580291362 0x1d6618884448273 0xa418884ab0fe1 0x14140bb479d801a)))) (q (q (q (w 0xfcc01482b11296 0x1d56305818d0eaa 0xacc01181df0f71 0xacc3e689b90156) (w 0x634305875507ea 0x18b43fc861c8eab 0x1f7625184728f6b 0x5a3efc95d0341)) (q (w 0xb8435742f985f2 0x240c3e247fd8cf6 0x1aba3e2c135046e 0x128c45948278622) (w 0x18c10685668947 0x8361818125044e 0x1be2113c487002d 0xc6c32b456787e6))) (q (q (w 0x20ee4f983888637 0xd3417485250cbd 0x121c137827f076e 0xc6c334826504da) (w 0x3a292c369097e 0x8f40aa810705fe 0xbfe00984bf0046 0xedc3b28a2704fd)) (q (w 0xda417f826504da 0xfbc25f88a90a4a 0x274c51e84870a02 0x70c45781b7037a) (w 0x77c18d43698046 0x5c0f983888a4b 0x121c11e876502aa 0x14940f9ca3d0026)))))) (q (q (q (q (q (w 0x157c260850107de 0x274c28083ef0b8e 0x8c0e188af036e 0xea439041b786d2) (w 0xc6a0dbc1b706d3 0xad40da89d305fe 0x7cc18d42ff8562 0xad415882ff0982)) (q (w 0x28fc37a8369036a 0x6d601181b709fe 0x52a0dbc8c3002d 0x13f20a5c20d0976) (w 0x6d60da84b11282 0x6d20f9c23d1459 0x230c23941b59306 0x15dc525420d9092))) (q (q (w 0x2124106846e85ff 0xae40dd82ff0637 0xbfe2e583f509f6 0x6d417f880914a1) (w 0xa217fc2bb062a 0x3441fa8369894e 0x29da068c50109fe 0xbfc06844fb87de)) (q (w 0x26c2068c4fb036a 0x272c27e42ff894a 0x190c2aa87ff05fe 0x6d40be81b501a2) (w 0x272c0f9895085ff 0x6d42aa87ff05fe 0x13644a180ae83e7 0x7cc0688909046e)))) (q (q (q (w 0x244a068c1b505fe 0x1874323862d0dde 0x14fc2d041b58bfe 0xcfc05e83d7008a) (w 0x20c2b783770b4a 0x192c07a85ed0b8a 0x6d431786210c06 0xf64282837d0766)) (q (w 0x2832041c0d107de 0x166c04140bd9092 0xae437a89048107 0x22bc4fe41f38576) (w 0x6d433442ff8052 0xf5e06881b58a0a 0x20c1eb82830d6d 0x101c0a540838b36))) (q (q (w 0x17fc30e86470c1a 0x293c37e414b8cae 0xe441c982fd0fe6 0x18c50e85950b66) (w 0x187432389950cbe 0x20c0ef823d0bfe 0xe0a141c6570296 0x13040cd84cf036e)) (q (w 0xbd40a181df047a 0x4c0a582830aaa 0x20e2cd808301a2 0x25f41e0841b146d) (w 0x52e1f984a5065e 0xfbc1d1859b08b5 0x34428286690106 0x1b0442c82148107))))) (q (q (q (q (w 0x140a141c23303ba 0x70444088c10b8e 0x250c53942fd8282 0x43400782fd0262) (w 0x8cc26087730506 0x171a141c08303ba 0x4c410d821503d2 0xfcc1fa84f90052)) (q (w 0xa0e2cd828285fb 0x28321ebc2af0c85 0x20c1eb83a90af2 0x116e2e4800e87af) (w 0x202441e81dd119a 0x5f2292c2830106 0x20c068852505fa 0x20c119828307ae))) (q (q (w 0x1dd4007408389f6 0x22543dc40d1910a 0x79420c821712b6 0x862141c2af0ba6) (w 0x7a441f80330866 0x77453985e685fb 0x20c26e838705fa 0x140452f84fc87af)) (q (w 0x10ce04184cf0ace 0xee227dc1350335 0x79c4c240d181a2 0xfd42e383268a4b) (w 0xe1c1eb82fd07e6 0x3a17ec08309ba 0x10cc27d858314e6 0xc9e0418525129e)))) (q (q (q (w 0x133c01482b51295 0x282a1ebc3f507e6 0x13d4014813d1052 0xfd41eb84d909f2) (w 0x4c17e832707e6 0x64217ec0830b36 0x264426c86af09f2 0x20e4343889507ae)) (q (w 0x281c1c289810772 0x166c14182fd1092 0xad443a42838106 0xa0e119828285fb) (w 0x242428285891475 0x174c00783310bd2 0x105424f8695107e 0xa0e04185250506))) (q (q (w 0x3c20b830b0e75 0x11240cd812f0d3e 0x1fb2097c0830e16 0xf5e3c683278b06) (w 0x166c009812f0106 0x111420b833a825f 0xa409989230867 0x112443984d909ea)) (q (w 0xfcc1fa83d709f7 0x1302097c12f0106 0x1ff41df43d7882e 0xb841df453f882e) (w 0x133c4a581bf088e 0x20c20b84ab0a7e 0x160c3f38943001e 0x13ec3ce812f1392)))))))) (q (q (q (q (q (q (q (w 0xe0c04183f307ea 0x15be20b83108a7f 0x14022bcc4a913f5 0x4bc1418a51036a) (w 0x140a097c53f0b36 0xb842e141b58f5e 0x9a426785c28a7f 0x250c25582b1001e)) (q (w 0x20c4dc88491192 0x1374282822684d3 0x2644134458389b6 0x160c4dc809b0d0e) (w 0x26e09788490106 0x133c35784bf0341 0x89a134c4fb0f3a 0x264413484d90f4a))) (q (q (w 0x20e404d83b907e6 0x20c42485830702 0x1eb4014409b825e 0x4bc2558942825f) (w 0xfd41f9808309a6 0xa2097c09b0706 0x26c26985670ffe 0x4bc1c180830e16)) (q (w 0x6fc2198760825f 0x13f427f83f50572 0x294428042278ace 0x89c255802907ea) (w 0x20c26984d50ace 0xe0c097809b0506 0x9a64af86ae825f 0x134400b8861090d)))) (q (q (q (w 0x264446482688867 0x21241f983f504d3 0x4bc21980831372 0x13ee09788090136) (w 0x134c01484ab044d 0x20c1f983f5141a 0x10cc27d88490506 0x4bc404809b025e)) (q (w 0xfcc1fa88268137 0x3c4a18632825f 0xbd42aa81ed0296 0x7b6041814b8d2a) (w 0xe244ed80371469 0x1a541f983f50f3a 0x89e04d81ed0106 0x10fc08581bf0779))) (q (q (w 0x15e447083111136 0xef624f84150f9a 0x2644507820d08d9 0xfcc1fa82270052) (w 0x105424f81ed077a 0x26e04182830136 0xc340f6c9b914a9 0x83604183ef10aa)) (q (w 0x1a52113c9c50771 0xc3410682271386 0xfbc35b8855061e 0x233c041c0830136) (w 0x19ec20c89888137 0xa0e20b830a841b 0xa41dc869f0419 0xc2e464800e841b))))) (q (q (q (q (w 0xfd43de813904d1 0x26c404809b07e6 0x6dc4f5894284d3 0x20c228809b1322) (w 0xa204dc3f304d2 0x105c341826992fe 0x3a1dec09b0e16 0x1e74007443383d6)) (q (w 0xef404d81ec88db 0xa204dc09b1012 0x26a0f6c4170d06 0xb8451d409b8296) (w 0x27c40a5c33b05b6 0xcee04d8083134e 0x273400788d10711 0x20c19d8417036e))) (q (q (w 0xfcc1fa879d0136 0xcee1f983f50052 0x1abc3fe82db1475 0xfd41f9809b025e) (w 0x279c3da412f8676 0x18b426685cd0d22 0x384047821f0cce 0x20ec00a807f0146)) (q (w 0x1240908133027a 0x1e74255800f088a 0x105c188833b07ea 0x269c1d783f3025e) (w 0x1fe4a180830136 0x4cc220856f0889 0x1fc52440a38956 0x2944281407f8106)))) (q (q (q (w 0x13f4041850a81c3 0xae42bc80a2825f 0xa41ad84448267 0x140c09982b5026a) (w 0x15e40df87588267 0x1d8209ec5030572 0x140c2bc813d082e 0xb6c0a58382827b)) (q (w 0x27c4357414b8622 0x250c04d80830296 0xfcc1fa807f082a 0x202452887cc8297) (w 0x1fe03f809b0296 0x1a7c05588850ea1 0xfbc1dd83b90e16 0x3861f780e08137))) (q (q (w 0x38421a882114b1 0xee41dd88490136 0x83204dc07f07de 0x3861f7870b0d42) (w 0xeec39d80ab0271 0x384254869f0fda 0x26e03f809b07de 0x3861868797001d)) (q (w 0x22dc07187ed0daa 0xee41dd88491486 0x1fe04d807f07de 0xc3c2bc896701a1) (w 0x7a04dc3ef004e 0xb9c1db832904b6 0xebc21980511286 0x13041c483830d9e)))))) (q (q (q (q (q (w 0xfbc1f983150106 0x146041850b00fe 0x11d433386550a1d 0x1fc2608433128e) (w 0x1ef446482e90106 0x13fc0288981014a 0x26bc287866681a3 0x14417480d10273)) (q (w 0x20c03f865509fe 0x20c1f788ce80a3 0xba4142813881a3 0x195402884f501a2) (w 0x146041807f0c8a 0xb7c20f81710f11 0x1914028894301a2 0x143c330414b80fe))) (q (q (w 0x994137814b135e 0xba416f841f02e2 0x14425f894301a2 0x20c03f86450caa) (w 0x227c51187e680a3 0x195409c414b8eae 0x34417489810296 0x1441fa807f0106)) (q (w 0x5c44d8826480a3 0x5aa068c1eb0052 0x1e8c0118a430562 0x4e601380510772) (w 0x4e42858a6709f9 0x9c028807f0106 0x20c0288a488273 0x220c4248a4282d7)))) (q (q (q (w 0x38c014885106be 0x5ac53883a1074a 0x1441dc88e50776 0x1a02028c13900fe) (w 0x15544a141398532 0x12dc1a98a4682d7 0xc6435f803100ce 0xc0c3b888450e62)) (q (w 0x164c2ea86a30b0e 0x215a033c4c50b9a 0x19c02c861d03ba 0x28341d786470ee2) (w 0x233c17488490cae 0xf6402884f902d6 0x19e04183ef00fe 0x30c0648a2b077d))) (q (q (w 0x19c27284e70d16 0x2294237406780a2 0x162427f81bb1092 0x142c0148051094e) (w 0x19c1f983f50106 0x199c1f78083119e 0x8c52c40678106 0x1fe03380510aaa)) (q (w 0x254409784850fc5 0x1bb2041c05100ce 0x1fc0288083094a 0x20e05483c080ff) (w 0x19c2e589ed14b1 0x1302028c07f00a2 0xa1c4a240678fda 0x4dc0e2407f8fb2))))) (q (q (q (q (w 0x10543b0412f856a 0x5ae01180270f9a 0x142c37280ad00cd 0x12ac15881df09fe) (w 0x5c60ee82fc80cf 0x8940e987270411 0x5c430e89e7130e 0x210c40e82fb00b2)) (q (w 0xf6431d86470c5a 0x164c34885cf0956 0xfbc03384c50b9a 0x210a033c66700a2) (w 0x17342c9863b132a 0x1441ec8067098a 0x1e42033c3ef0c8e 0xddc25d82250272))) (q (q (w 0x19e03386668273 0x256a051c4490145 0x1cfa0b8c23303ba 0x74c25e89ff08ea) (w 0x102417681710c3a 0x18ec382865f0c5a 0x1443aa818d07de 0x102433c41c580ce)) (q (w 0x96e4c3862c841b 0x1882142c0510c75 0x245c23942fd9426 0xfbc0df81bb1136) (w 0x63420a84a707e6 0x1124251431580a2 0x14143344319882a 0x1440c6831510c6)))) (q (q (q (w 0xa12033c1c500ce 0x832033c067079a 0x19c4a141c5844a 0x83617083b880cf) (w 0x96a18ac9c11271 0x210c17d889b0fca 0x13242e785cd0b26 0x1874255838b044a)) (q (w 0x6fc38580510cce 0xa14033891d056a 0x105c106844684b7 0x2fc13885128677) (w 0xe2c011846c817f 0x5fc1254353804e 0x148a125c271058e 0x18b40e9824b0796))) (q (q (w 0x14a42978557013a 0x17642a7851f10da 0xf8c11284c90b9e 0xac30e809d87be) (w 0xa340d383b306a6 0xa1412d8667056a 0x24740df870b0676 0x1a9a125c4ab00ce)) (q (w 0x4e618283070272 0x1a8c34888351251 0x89426685d50b9a 0x9c6033850284b7) (w 0x6f43c443538562 0x8721a9c2b106a6 0xdde0ee8215102e 0xcb43b788af056a))))))) (q (q (q (q (q (q (w 0x19c32a862d130e 0x13142e78023004e 0xe2c125835305ae 0xbac16c43a580a2) (w 0xdc40ea84b90cfe 0x101c1e5822514ca 0xb661b5838b0c22 0xa3c49480030139)) (q (w 0x4e41c6400387be 0x8940e987b30006 0xcb432b862d0c3a 0x1a442c983a5094e) (w 0x19c1d984c50b9a 0xd4c16b836b034e 0xa14125838b00a2 0x4e61f1886e813b))) (q (q (w 0x258a103c2070859 0x27fa125c0670562 0x92a04ec285013a 0x274323424b86a6) (w 0x6141398166813b 0xbbc127825506de 0x16ac2a785630a3e 0x13242e785cd0bb2)) (q (w 0x10243b481d3044a 0x18ec316865f0c3a 0xa3415a83bb012e 0x92c0338051123a) (w 0x1b2c106831282cf 0x1734348820b00b2 0x279c0e98225098a 0x2740b3862d0c3a)))) (q (q (q (w 0x82e03380270496 0x1b2c1cd80730761 0x14421482fb041b 0x1a8c32b832d091e) (w 0x131432b840f0baa 0x2740b3820b0cbe 0x2384007416780ce 0x140c0dd83148417)) (q (w 0x25ec0b64313894e 0x172c105831311b6 0x59c253809d0f8e 0x129c3d080670496) (w 0x276333806702ce 0x3c268803d0341 0xad43ce80a3027a 0x9c255891d09fa))) (q (q (w 0x187201ec023129a 0xeea051c6690a6e 0x6fc3aa833b007a 0x6342558067123a) (w 0x68201ec051013a 0x4c25f841903e6 0x133c1d384d30ec2 0x89c1dd839d129a)) (q (w 0xcec27e82b5004e 0x12ac3aa891d037e 0xf4028818d0046 0x245209ec09d00ce) (w 0x12341ce83bb0032 0x26ac23984cf068e 0xf409e841502d6 0x12ac0dd879f09fa))))) (q (q (q (q (w 0x2740c68755123a 0x1b9201ec06700a2 0xf404ec0290156 0x4f603385030952) (w 0x3020b3c7230bcd 0x5440a981fd108e 0x29405680f7131a 0xbb42c7415183be)) (q (w 0x21fc02086670e0a 0x18ec0a8826b0bd6 0xf422881df0502 0x1441d5813d0566) (w 0x1a7c14185e682a3 0xf409e82b30052 0x4f603381df02a2 0x5460f58723001d))) (q (q (w 0x2720a9c4a90051 0x4f444182af0952 0x210a04ec067007a 0x74c0e2413d87be) (w 0x199c316865f0c3a 0x274028863b0c8e 0x2240ce815482d7 0x26fc4fa822f11be)) (q (w 0x2260ee86f7026a 0x1c8c08d88d9001d 0x22602886f70112 0xa2038c07110ad) (w 0x2264b282b70112 0x263a038c1dd00e1 0x1ac42b9851305a2 0x55614882490cfa)))) (q (q (q (w 0x55443681c91099 0x1c42ff80f506a2 0x140c2478029019a 0x8ac204867912ea) (w 0x173c2de83cb0c8e 0x17342c985d502ca 0x176428f85d70b4a 0x1d9c021415591ce)) (q (w 0xbac303858f08ea 0x148c28a850d0a7a 0x12a4281828d10da 0x16ac0b2851f02aa) (w 0x17641e581db03b2 0x239c33c85cf0baa 0x22430684090456 0x199c316865f0e0a))) (q (q (w 0x2740b5863b0c8e 0x19c028803d0766 0x276183813c8113 0x75433f82070721) (w 0x1a8c20782f703ae 0x17342c981390baa 0x1a8c24a836b0992 0x195c14284c90baa)) (q (w 0x191c30e82250112 0x5ea09ec6670cbe 0xddc0a78109032a 0x1e2437280a5015a) (w 0xabc53080a58502 0x25d452d40ad9106 0x2920a7c067007a 0x94028803d055e)))))) (q (q (q (q (q (w 0x29609e8089029e 0x4b44fa819d02ad 0x55611789890236 0x17342c983e31279) (w 0x55c091881e82af 0x13142ea86a302ca 0x48c0aa860c8247 0x18b4057834f0ede)) (q (w 0x53c05280510c76 0x4f432b8067007a 0x29632f86470112 0x22416b80670159) (w 0x294028803d027a 0x22402881768113 0x29615789628113 0x140c15b81330d0d))) (q (q (w 0x48e20c81a0815b 0xb62099c7110111 0xa5c33e85330ae6 0xc421413d851e) (w 0x1fe412d8129084e 0x173c34885d7027a 0x13142e68593013a 0x23844d94003844a)) (q (w 0xf448d82b8829f 0x96a0aac2710266 0x18dc4008429060e 0x127c24786250c26) (w 0x14426285d50d46 0x1a040eb892682af 0x27441a8531027a 0x1a8c2eb85cf0c52)))) (q (q (q (w 0x164c09c86910baa 0x2761b584c50b9a 0x164c09c80030cad 0x131404e836b0b9a) (w 0xc37f86188007 0x1a8c24784530766 0x4cc0ab84c50baa 0x2240aa849f00a2)) (q (w 0x2764ba87cc8007 0x27b209cc41b0f1d 0xf4014878f083a 0x191c044800300ce) (w 0x4fa001c0890d12 0x10540a7413d8212 0x19c028800305ae 0x9a2001c0890266))) (q (q (w 0xeea044c03d00ce 0xa418686d501c6 0xc3e380670962 0x10dc0704133807a) (w 0x89c1dd86cb0152 0x12c404480290266 0xf400187c700ce 0x19c01e80290f5e)) (q (w 0x1194041800e8113 0x1d7c19889b30b96 0xc3e3803d0052 0xa448d808900ce) (w 0xec45384083807a 0x5440b3408980a2 0x1be18786cb00de 0x15e4037869f00f1))))) (q (q (q (q (w 0x20c18786cb004a 0x2482037c00300ce 0x1b2c037896d0426 0xf4429830f0952) (w 0xe3a037c0830006 0x77c0fe40a980ce 0xe6c046808b0502 0x20c00180a90d96)) (q (w 0xec413e40e180ce 0xc03380e100a2 0xae43e3406f80de 0x9401e806f126a) (w 0x1be041800300ce 0x1bc1dc835b0419 0x144041800300ce 0x24d415d87c680df))) (q (q (w 0x42c0338a5481c3 0xf418784a903da 0x19c4878083004a 0x20a085c0510006) (w 0x29f426040a98152 0x22c046898903d6 0x9408586cf00f2 0x2a41cd86cb0106)) (q (w 0x20c344800300ce 0x1be0378067014a 0x19c001808301c2 0x22e012809a80f3) (w 0xe3c36580730111 0xc04180790116 0x223a001c06f00ce 0x141415e406f887a)))) (q (q (q (w 0x140a03cc0670006 0x63401e806702a6 0x2b2041c00300a2 0x1443aa818d0892) (w 0xeec4a68029140a 0xae427b80510eaa 0xf403387550106 0xa2041c0510006)) (q (w 0x63401e80670df2 0xa2044c00300a2 0xf404480830116 0x1440018755031a) (w 0x20c03381b48107 0x25c4d780a28113 0x1d5403389f90776 0x1e603c800300a2))) (q (q (w 0x20c1dd80e30abd 0xc42045c0670006 0x22c03c408d85c2 0x1d9203cc08909ee) (w 0x1ebc28040898892 0x1e6041806700f2 0xeea041c7db0139 0x1e43e680830a6a)) (q (w 0x1d5401e8067031a 0x1802001c0510006 0x13dc077403d8446 0x2f42df405189ea) (w 0x68c00f40678746 0x77c0fe88bd00aa 0x46c096815a80f3 0x22e1e186528107)))))))))) (q (q (q (w 0x26e1fd800307fd 0xb9a045c08b0c79 0x3ac04d409d897e 0x29633d83348147) (w 0xea4054c3c30c75 0x24c52e80c4815b 0x5444380590abe 0xaa2049c23303ba)) (q (w 0x148c04985970be2 0x2f633583db028a 0x2b439085050792 0x114c4d7847908f6) (w 0x221c02c895281c3 0x77411c88930cae 0xa343c3855e81c7 0x16541b983db09e2))) (q (q (w 0xf1c33440ef8bde 0x141405688048217 0x3be077866b0216 0x7ec05e8339050d) (w 0x14141e48111022e 0x8e42d584770cd2 0x2b439086df03ba 0x1024070842301de)) (q (w 0x266205ec0ef0b56 0x141405e860d10e6 0x2b439084770cd2 0x114c07785ab0dbe) (w 0x8e41b983db0716 0xbd83ba 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2089179),(3,427415756355313198590093403929942987825170),(11,129758010237125),(16,222656339492894),(29,819753549076562071),(30,1116976278525124663),(40,77682892826165798889537686),(48,12618144951404268347417),(51,1121516718168645818),(53,421968579764885573702909716409178833223698),(55,77077839584549566758142111),(56,104465886863513),(60,8744716069821761413304),(63,1139522867857563796),(65,8560118013149324796040),(68,140754200354985),(69,138553096568956),(70,117661570261191),(72,75263528436841001277137032),(73,846826250473288809640706662487),(74,9297996782744386895935),(76,27505866598602031528951835),(77,122609909481630),(78,909835989534924979),(81,122609909481623),(82,70730720777161780380655810),(84,1736795),(86,136903761535067),(87,1049465171914481850),(93,122113313967531487679283229),(94,9187302791558986424407),(95,216059135631419),(96,116558635663509),(98,101167016452254),(103,210015244001311),(104,9408767322481753350302),(105,1270064574820999191),(107,115463853326510728799469599),(108,1765463286570541102),(113,103372344879851152603832407),(126,1342130966160039973),(128,130869835760325128897200163),(133,2064475),(138,3136288802388939415570),(140,1747420847360221218),(145,8523418180336242458772),(151,77077802474867196211576995),(156,15772180663),(158,819750801170038951),(165,76473192202802313695576219),(180,1058450378587398298),(184,1148554809680781487),(185,1058459173606678686),(187,2064596),(188,589330793994077818007768629410),(190,1121525515268055208),(192,8486506695384983183510),(194,1441185969377484837),(195,1369127825113989160),(196,1441211807900737568),(198,136904634491092),(199,1441211808303480877),(200,1022421581367271574),(201,1450155),(205,8560118008201522495624),(206,12685025454),(208,828760199246659732),(212,855785096552456355),(214,1720571878760570927),(215,115463853326510728799469615),(216,193528073011232),(217,1071985919098699949),(219,128108340142277),(229,8560329705974331359398),(247,129205704007829),(256,75263454537272516463001746),(257,1720503715952058423),(263,11437526295343385591830),(264,968380584794800279),(290,139650191056955),(296,6369374840931900075437192479227932),(297,94902890714777103783714842),(315,208915598368813),(319,13691756731),(323,16980213949),(333,11437553313642615029782),(334,210015244574767),(338,210015244214303),(349,113812272791734),(350,140754468716763),(353,1544791303614152742),(362,1878046129221296178),(366,9371999958213309300830),(375,195720251088973),(378,15772115107),(380,128107803214021),(382,138552693669942),(383,72241877939066984071413896),(384,1612349146651181135),(388,75263712913305982071062686),(389,986399382089195682),(396,1121525515335098537),(397,130857655902378),(401,93696436745360302324047897),(402,544968544220545055),(403,1040456322788032680),(414,7343049350197241128486661276581930),(415,193520355352608),(416,23891558477),(426,13208364209366475989071),(435,1067481769782395051),(436,1148549312391266462),(440,1878054926387961875),(442,127008828309650),(444,218259165700130),(491,15503745202),(507,9408879931715770310831),(508,13020618931),(512,544987785875390520),(535,7748766872050261587590893558546460),(551,138552223965370),(555,90069069184355891866329122),(556,210564866211899),(557,129204562968722),(561,9335110967619009077410),(563,72241988714110318246510746),(576,1144052860529074329),(579,16913375466),(580,1071985916682657955),(584,14094366441083222614110),(586,1612347497383387183),(598,968387181864665239),(599,112161730027669),(602,1144045712428490966),(609,115464222261395501860978719),(613,25233924121),(633,14094366441079262920766),(646,213859441066002),(648,216058464321554),(649,216059135492124),(650,220457182003228),(651,224855362748446),(652,68727597793340),(653,972895730300821651),(654,959370087072415897),(655,3547457),(656,227055728476210),(657,213310356422684),(658,15503646883),(659,217708402933788),(660,220457316237342),(661,222656205258780),(662,3514711),(663,213860246470686),(665,217708537167902),(668,1153058409241313448),(671,1071984270166810819),(672,3186967),(674,153387106943006),(675,4685914399168258334775),(676,4686036004055584063548),(677,3449113),(678,3514649),(679,3416379),(680,3186971),(681,3219739),(684,3416411),(685,846779546229661850),(686,3252519),(687,136901949841558),(689,229254751731762),(692,38387010726461174886883353),(693,3449143),(694,5152311464787040517725577374851175),(696,3547447),(699,1058466322244468931),(702,2629947),(704,1053968769662468258),(706,1441288782371848251),(708,9298230999067840258243),(712,1121523864993865881),(713,3383639),(715,3449175),(717,16711852185),(719,968378385838825619),(721,100066833662009),(722,3514721),(723,846777896559509652),(725,3416421),(726,1400721750908461150),(727,75263565298804501731590297),(728,544996034964029478),(730,140754200223897),(731,33249260510085932840009798),(733,959364588507529369),(734,3416427),(735,136903627808964),(736,12617973923),(737,1071984270166769859),(738,3468379744108913549337),(739,1004420374849577106),(740,15772180658),(741,1925283),(744,767592345487607844760214749240),(745,15168135351),(749,139652943757487),(750,1720444882952609847),(752,563016481123041336),(753,15704498285),(758,1396163717200535577),(763,100065759666233),(765,93699647181460495489728571),(766,846820508001854151458145681490),(771,195720318378052),(773,1144051209248342203),(775,1040456322922242199),(781,16913375389),(789,1121499123834806441),(794,14631469181),(796,14020660531782445645949),(799,1071983718196240547),(810,15705358435),(812,139654889898110),(818,1736829),(822,9187406393047214530718),(823,1144050659156230239),(825,100066833408057),(826,972895730301067417),(827,112162736734356),(830,215509513912350),(832,31132717844420014532444178),(834,1720444884026351671),(837,139104127639708),(838,69827109306430),(839,195724143591522),(840,3383607),(841,2804202360970796040210),(843,130307899932843),(844,93695551328666912121307177),(845,11437553330685045260313),(846,17047142463),(847,122060489056403),(849,3481959),(850,272379151208766884959312298022),(852,66527030706212),(853,195726290993188),(854,140754468577483),(857,16040845503),(858,131404995747998),(859,1121518367436087446),(860,14497259667),(861,9187518984687434784937),(862,195719647109156),(863,15237506057474258165830),(864,136901479940246),(865,38387453335714659312222246),(866,3137879),(867,108211478892380371997573199),(868,14698537114),(870,3383679),(872,136904768684201),(873,25703686200),(875,1030031402612367521627907743794),(876,210015244476478),(877,1153058408234655928),(878,1121523864994226360),(879,3416445),(880,118761551667395),(881,76775423666717570975252678),(882,139100973129882),(883,15238064573655093862462),(884,104466222637210),(885,210015244378174),(888,1720568580225490976),(889,140754200232119),(890,113262516822174),(891,127005875314838),(893,210015244443710),(894,196819494158374),(896,1458275),(897,1144019321196175518),(898,14363033683),(899,196271349153854),(900,1720444883556876367),(902,136904768684215),(903,126457663250629),(905,8633923006041897058458),(906,1724930340168548422),(907,572013783364026430),(908,210015244476471),(909,210015244443703),(910,136904768675993),(911,66527702081572),(912,140754200232089),(914,1720444882482847799),(916,66527702114372),(917,1720477324451766366),(918,9372067505057135509588),(919,10330428905398617710612),(920,1540287703718486098),(921,195720318304341),(922,1261038683667218452),(923,17181941947),(924,1441182670775517215),(926,8539483772722273414750446920589334),(928,136901949841574),(929,13624697010),(930,25636626463),(931,213860850753570),(932,1612358492768493606),(933,140204713124075),(934,136901815623844),(935,1396148323836420118),(937,1720492717882990702),(938,136903896236219),(941,11806488197316097802265),(942,210015244476475),(945,66527702040612),(946,140754200363177),(947,1139540456217493529),(949,9187302805307043135638),(950,11946778787),(952,544992186069606422),(955,3449191),(956,9371999958213577851048),(957,3137847),(958,13208364209366475661353),(959,74961259975859206551306404),(960,9187446923243293974664),(961,1144052860529213656),(962,13135203280154790821986),(964,139100973129898),(965,195726291075170),(966,1851579),(967,1851575),(969,210015244632123),(970,1851539),(971,1851555),(972,837767947586076827),(973,71032767728592055201939643),(975,1148557009912447198),(978,1153060607526346938),(979,999917328065355935),(980,1153061706769293471),(981,136903627808916),(984,17181941995),(987,1053944575775555645),(988,70729171052474814881349786),(989,1144036913717919918),(990,128657827389637),(991,15906717853),(992,1040435979809480854),(993,11585127268431583174682),(994,75264192600716638376313001),(996,1044962122311393487),(997,1720444883825385563),(999,70729318639943150436868250),(1000,12617996332614753345561),(1001,1540300897656692806),(1002,66527030820914),(1003,9335110951675620638893),(1004,16980476108),(1006,8671010170415783207082),(1007,64079857643127574895984786),(1008,1153061708312797359),(1012,210015244501051),(1013,1004420376862851223),(1014,15504007314),(1015,8670987650768714547362),(1016,1071983718196175011),(1018,11584929110047978872858),(1019,140202699579566),(1020,11437260581316170539046),(1021,119861129764959),(1022,8560329705973593170078),(1025,1144016572148334655),(1027,11437553315291949621270),(1028,14899962053),(1029,7932955736791659724953),(1030,1878054926790713394),(1031,999917878961954969),(1032,999917329071923353),(1033,1153058409375523029),(1034,1121514519010205719),(1036,26374479916),(1037,6198790603742216781847),(1038,1540282755446382614),(1041,102266125508775),(1042,1540300897388240918),(1045,136903627808789),(1046,1540282755445858323),(1047,846835010684043062270151082008),(1048,1153058408100200601),(1049,11806479191216354689049),(1051,8781690634857772146863),(1052,14698496159),(1054,15772082339),(1055,15168102547),(1056,13691838661),(1057,1540282755446382662),(1058,188022797295683),(1060,1663173),(1061,129206912057538),(1063,136904701575337),(1064,100065961246871),(1065,1148544913002586302),(1066,1121518367436087494),(1069,75263528319747960587092117),(1070,855786745484386458),(1071,170980635459634),(1074,7969822187946138304648),(1075,26106159122),(1076,208915598770235),(1077,1697925783156621341),(1080,846774597823176852),(1081,1121523315305283753),(1083,855786745887121574),(1084,1144045709810909342),(1085,8670825501388973662362),(1086,8781695141206178521257),(1087,139100771614868),(1088,1035932928931324066),(1089,1148548761762881719),(1091,188022595969046),(1092,1720444882751512638),(1093,1540300897656692758),(1094,1720444883825385534),(1095,9408807852129016660127),(1096,188022595969094),(1098,117658147291287),(1099,25502392365),(1100,9187325323305381281940),(1101,1148547113099509926),(1102,6936804531914306551970),(1104,1720444884026613847),(1105,14497259677),(1106,15906414786),(1107,51512250320768887432064321741725777961),(1109,963875333819523218),(1110,981901827359596693),(1111,131405465313438),(1112,14463967798669093511201),(1114,959370087273791641),(1116,13020651699),(1117,1067465274222330020),(1120,69520023853916902279889046),(1121,15906660549),(1122,136904835907769),(1123,15235383493),(1124,120410080764051),(1125,572017632728596567),(1126,14295793811),(1127,136353804886212),(1129,9298212981914779746415),(1131,264946674347497482404600463388),(1134,126459072594119),(1136,129207516225731),(1137,1540300898462031959),(1140,94569275646117),(1141,210015244443679),(1142,90717830348898),(1143,15772475575),(1145,959370086669648025),(1146,103912238424172),(1147,16980476091),(1148,11476992165),(1149,210015244574799),(1151,118209782268057),(1152,11437553315291949621286),(1155,1076488969238724799),(1156,1153061708111470767),(1157,1153061708111732943),(1160,195720318345284),(1161,1441220604195168281),(1164,572025879401316411),(1165,14698406047),(1166,1148544913472209071),(1167,963877533245440151),(1170,71939794188730202729169068),(1173,71335294344902343740719266),(1174,210563859537958),(1176,1076460377775333538),(1177,819742003801809045),(1180,9335124487216131555484),(1181,71636677078431928077746328),(1183,130306423758996),(1188,539799590273130441112164728978),(1192,1058467972921122988),(1193,8523224525002509721750),(1194,1148536115768443030),(1195,981888635099136155),(1196,9408668240540568248486),(1200,104465886994601),(1202,127006345191593),(1204,8781690634858913095846),(1205,846777896626626708),(1207,1040449724778561682),(1208,9408807858725817925782),(1209,117111142949015),(1211,140201558532279),(1212,14430150809),(1215,122060489056415),(1216,128657558904986),(1218,15503605923),(1221,66527634685988),(1224,117661570228421),(1225,986399381552259228),(1226,15435751495),(1229,17047404639),(1231,1144052858179518559),(1232,1612349146919657510),(1233,1121499673255026852),(1234,999919526887252140),(1236,139651869827258),(1237,1062978719843868847),(1238,210021083242558),(1239,16913350765),(1242,7158196988744320671892),(1243,210018935758942),(1244,15503679651),(1245,100616321048724),(1246,1153061707239121071),(1247,100616656683156),(1249,1589427),(1251,113262516879511),(1256,128658296529007),(1258,1135009369202589759),(1259,122608030015637),(1260,9445854479708478439576),(1261,120410080755861),(1262,8781713157804248031390),(1263,837769594772381754),(1264,873798943896707223),(1265,136901949841447),(1266,1892515),(1267,12214329403),(1268,846777896962203817),(1274,103366375317668),(1275,140754200363191),(1276,138552693702714),(1280,138553901875302),(1281,828760199246684308),(1282,136901479956628),(1283,1053962722549907605),(1284,15436791879),(1285,8523251547150365376687),(1287,1040455772025512107),(1288,1720477324451766382),(1290,1144045712696926382),(1292,75264118629069118711857314),(1293,92369178271801),(1294,1878102211629654123),(1295,4612037340982852026398),(1296,229256563843149),(1298,4686035996907550392364),(1304,196825936879654),(1305,9335110950575504957593),(1307,986394983572717723),(1308,139648178307105),(1312,14020660519686072410220),(1317,117111143284898),(1321,126458065297510),(1322,999919526820143266),(1323,208919692550252),(1328,131407344877727),(1329,8818561594561559543954),(1332,1076488967493869762),(1333,14351972229807048187922),(1334,195727297708130),(1338,136903627808837),(1341,130307833028780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2458785 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8c14689e30859 0x38c20385990e2e 0x141432b89950cd6 0x8e41b9872110e6) (w 0xa0444e40e1815a 0x18b424784890fae 0x13c43f484ed051a 0x17c42cb809281c7)) (q (w 0x1c84282866b01c6 0x8e41ed80e1015a 0x42c05e865f03ba 0x2f622484d88127) (w 0x188a045c6350115 0x24cc1c240e18b8a 0x3ac387885481c7 0xe8c07180ef804a))) (q (q (w 0x4ce0c086b6822f 0x4fe1d1823d09b5 0xafa099c3a30265 0xd2c01381a911ee) (w 0x210416d870f001e 0x6a401387ba829f 0x5c47b800f07fa 0x7a0a8c34b05e2)) (q (w 0x1540a8828713d2 0x53c1cd81dd0f56 0x1124099807500ee 0xe8c09f850509a2) (w 0x16fc2248133022e 0x3bc499407592f2 0xe6c07580e281df 0x205414d40e3873e)))) (q (q (q (w 0x1b342bf856b0e56 0x1d436841178af6 0x36c07b40758746 0x9144ef40c7818e) (w 0x39443c40db9006 0x210a07bc26b04ca 0x4fe1f086fb0d8a 0x15ac2cb87d10d35)) (q (w 0x53e1f0871b0be2 0xf1c32089a514a9 0x1d5404541518c96 0xe5c1ae80a28117) (w 0x28e4a983bb077e 0x54e0d080330fbd 0x55632583c70c81 0xf6c31180030c2d))) (q (q (w 0x11841b3415787c2 0x19dc257826b0ab6 0x110a0b2c4bf04fe 0x183c3e241679262) (w 0x5ae22481dd0dee 0x1e0440580df0189 0x278a062c23f03ba 0x1ae400740df851a)) (q (w 0x17241d182f502db 0x17c438c418183be 0x13a20dac88b0b2e 0x67c0e741c58d16) (w 0x7564a487888393 0x1e2413582ad0161 0x5ea0ebc1df0502 0x41447c862b1466))))) (q (q (q (q (w 0x1d5402381d7032a 0x7f402781fb116a 0x75e0ef8281047e 0x7520f5c68b11ed) (w 0x1ba20eac1df0502 0x77c058855b0582 0x8c0f5817a83db 0x65428281d703da)) (q (w 0x11c0ea81fb020a 0x7f402788b50eaa 0x139c0ef8281047e 0x231c26041958502) (w 0x7403c84d30706 0x23dc39b81df0502 0xe141a584ae83af 0x77c13584d30706))) (q (q (w 0x1ddc215865683db 0x19ac4e884f30be2 0x216c2e184050242 0xd842e084c1001e) (w 0xffc26782c1142a 0x16fc1c183d90bb6 0x120c1a3834b0772 0x7b40fe8079115a)) (q (w 0x1e24135828d01ca 0x14140ca81df0502 0x7b639b81d711ee 0x120c0bd81b902b9) (w 0x1e4009810511f2 0xa0426984cf03f6 0x1cdc0c9819503be 0x5ee451868a820b)))) (q (q (q (w 0x5ec245834b0705 0x23dc0f6810511ee 0x9c199410583ae 0x6c3df82c108e6) (w 0x754006810701ca 0x47c3c4826b01ee 0x77c14081a311f2 0x640b284c081ef)) (q (w 0x8cc07b82010036 0x14140ef8281047a 0x1cdc082875511ee 0x1efc34b826a81ef) (w 0x3dc0fe80570182 0x77c14088f7020a 0x118c3de4057832a 0x182c34f88c9119a))) (q (q (w 0x2c00487370a0a 0x7403f40f780ae 0x77c140889900ff 0x23da082c0570012) (w 0xa0413587130332 0x30402581eb03be 0x15c0048195020a 0x7417983868097)) (q (w 0x1340fe889909a6 0x15c004800b0096 0x12e14081df0e6e 0xaec27f83650a01) (w 0x416411847280af 0x41e1f487151111 0x59644486c51115 0x276a0bdc2311015)))))) (q (q (q (q (q (w 0x2494281419383be 0x27e04f83be8333 0x41a0eac2250c45 0x3b43d3410786e6) (w 0x75e4b784470dea 0x7ae21f8a630dc5 0x105424f81051135 0x7b60d1811e820b)) (q (w 0x203206ec0dd0195 0xa8c27741f38822 0x3a450c4201893a 0x77411988c10046) (w 0x82e4708a54840f 0xa2106c52d110d 0xfc41ca82ff10fa 0xaac43d422787da))) (q (q (w 0x74c42f87f8848b 0x92e0ef826a8493 0x11212dc50709b1 0xb60428087005a) (w 0x11600684190395 0x26a0e5c4490b21 0x140427f8a6106ca 0x1ea401442658a0a)) (q (w 0x10fa134c90b1212 0x22ac360416782ce 0x2fc33e42718e82 0xa0e11e81fc84fb) (w 0xa1627f80ed09f9 0x181201fc03f001d 0x922070c63101c2 0xeb43794249851e)))) (q (q (q (w 0x171c0048140852f 0x1cc214dc217042a 0x1f72151c3030586 0x10540dd8837011a) (w 0x6ee18f88d6811b 0x7740f1896f02cd 0x78e252836882cf 0x64a05ec2410179)) (q (w 0xc1c481eb05c2 0x18720f5c00f082e 0x17bc2a7862d0f86 0x1cf42ba4241936e) (w 0x188c3fa822300c6 0x18c439680e10c0a 0x9bc00180db0482 0x12fc461821709d2))) (q (q (w 0x133c04b837d0f92 0x26041d4889509a6 0xd9400189a907b2 0x1e943d588390136) (w 0x281c1c288490772 0x20e41dc814b01ee 0x38607b89811092 0x9c4335856d0cad)) (q (w 0x3c086898502b6 0x1f640f883290982 0xc27181f9119a 0x1e9426984cf0b7e) (w 0x4c07b838913b6 0x52e07083830752 0x17043a681eb0ef1 0x57c00188cd1176))))) (q (q (q (q (w 0x122c0d184d3033e 0x13a41c489db068e 0x3dc3d284cf0296 0x3841c183a90026) (w 0x8c3f687fc81c3 0x3de1af84b314d2 0x2920a5c30d0b85 0x29607b853f06ea)) (q (w 0x69427384d11275 0xd1c052848b0f7e 0x296070818d0006 0xca400789c31309) (w 0x294070818d0fb2 0x264c4c2818c814b 0x29400180e10c16 0x3dc1eb800e81ef))) (q (q (w 0x634001860b1326 0x1f62052c0a501c2 0x29407bc01b0f7e 0x19ac3838732814b) (w 0x67e06d84050c76 0x17fc30e87050ad1 0x68e335862d0c8e 0xaf41ec8475033d)) (q (w 0x29ec4ed8795140a 0x22427284e7034a 0x63400180a50c16 0x246c381419f81c2) (w 0xc2af86c1034b 0x112405186d083d7 0x8cc0f581530072 0x28e00480030c16)))) (q (q (q (w 0x17c42b588070c39 0x48c10f866b136e 0x1fac1cb884f0c5a 0xe401983bb07b2) (w 0x28c3ca860b00b2 0x294001800b1386 0x452019c0e1031a 0xbbc35e803986de)) (q (w 0x74c36b85ab0ac6 0x187430685a30346 0x19ac316863b0cbe 0x384305840501b6) (w 0x1d6c2ff41158006 0x26dc2f985a30a3e 0x13a4137866b0c5a 0xf641ae8335068e))) (q (q (w 0x6844ed80c10776 0x24305811509a6 0x270c05187950056 0x2940cf80030016) (w 0xb2a015c0e1031a 0x187407a87c30afa 0x71c335862d0bfe 0x10ec141815d04de)) (q (w 0xeec1d08097006a 0x1e5400983ad044e 0x2c4e180a301b6 0xcc001860b014a) (w 0xac427823d0892 0x151a015c0e1031a 0x18744cd87050812 0x74c31640338cbe))))))) (q (q (q (q (q (q (w 0xcc33540978c3a 0x182c31680e10006 0x1092019c00301c2 0x158c1b882ef0072) (w 0x102411086d70b56 0x1874306809705da 0xe9c32f863b0cd6 0xcc06d818d0396)) (q (w 0xc070860b0056 0x85c0d282188067 0xc25f87ed00da 0xc305878f0472) (w 0xcc01580e1031a 0xce07a85fe8057 0x12fc01cc1e102cd 0x1124283876480db))) (q (q (w 0xac001818d012f 0x2960ab86148147 0x25e0158003012d 0x8f4015800304b5) (w 0x2744465865681c3 0x191a08ac6550cd6 0x5c00181150b7e 0x28c015848701c2)) (q (w 0x28e2268097812e 0x3864b783990f81 0x1d042cf813b0fbd 0x45611981dd02d6) (w 0x1ad40f381e903ad 0xc3c40780ed0b5e 0x3820a9c3a70cea 0x12fc2d740e18b3e)))) (q (q (q (w 0xc3c07080ed02a6 0x8e41d3880f0cea 0x1fb4218851a81c3 0x270c4b7857682a7) (w 0x130401582f90f2a 0x12041e1864f0f2e 0x1c740a9859b0c76 0x14143904153874e)) (q (w 0x193c08583a702a6 0x42a0a9c1530006 0xc32781578a0a 0x59e085864e82bb) (w 0xc0cfc3c70c9d 0x193c04880a88347 0x57405e80150006 0x193c323809302a6))) (q (q (w 0x193a048c1530006 0x2f601580938786 0xaa0aec8310cc9 0x19a41e1864f0f62) (w 0x8fc418863b02ba 0x69614485a682bb 0x5dc02088650032 0x21cc00a82ed06fe)) (q (w 0x166c382863b047e 0x151c03441c782a6 0x14ec066854110ce 0x20b42508043115e) (w 0x165c21f8443104a 0x1fa409f85f105f6 0xac3168415052a 0x193c1e781770c16))))) (q (q (q (q (w 0x20417680ad06fe 0x2444cd866b0c8e 0x54c2cd87050c76 0x10e0ae81c7099e) (w 0x654034c7e90c59 0x10c2c686cd0cd6 0x141c0a980911336 0x1372021c09102ba)) (q (w 0x14c4dd40918752 0x336001864e815b 0x193a09fc5050a71 0x5760c681538152) (w 0x2302021c0430b36 0x65625f8219021a 0x41620a81b30209 0xe2c1ed80cd1335))) (q (q (w 0x167c0d4800e8367 0x20fc41e800e838f 0x75e50787dc8397 0x17f20f0c79508b5) (w 0x10c2ff41e98e62 0x1ee004807a83d7 0x2da004c0090169 0x2c05840b58016)) (q (w 0xd601a800e8017 0x3a01bc037001d 0x1240074047808e 0x29e053800e8093) (w 0x3a050c0a1001d 0x7740bd400f809a 0x2c60f28244809b 0x112a05bc0a70f9d)))) (q (q (q (w 0x127c08240a38146 0x5ee1c581e8820b 0x29020f4c4df0c71 0x81408b41f189be) (w 0x88628284fe822f 0x14ba113ca21085d 0x6320d5c3570356 0x1eec14d418d8b36)) (q (w 0x84409942418bb6 0x96e4e184c0848b 0x1ea138c5cb001d 0x854360828381d2) (w 0x130420b800e8537 0xa6a154c1dd0a4a 0x4ee11981dd0276 0x85436080e9123d))) (q (q (w 0x72a14dc23303ba 0x23bc01541cb882a 0x1c2424d8354855b 0xaf63bd87248567) (w 0x8441098417088d 0x28dc01f42c18c7e 0xb2e07a872e8587 0x130a168c2310a39)) (q (w 0x29d421042d7853e 0x37c44642d98b56 0x28742d985ef0e92 0x49412440df83ba) (w 0xb8622689f68493 0xae437a84ab088d 0x70c4e342eb8576 0x80c16c85ee85df)))))) (q (q (q (q (q (w 0x10c4186825a8407 0x13fc15887f685b3 0xbe404e42b189fa 0x270c01c8331061a) (w 0x199201cc4150982 0xbb4303409d8746 0xa448d879a85db 0x28dc05883bf0d92)) (q (w 0x17242e9883d0416 0x176c0bc40b183ca 0x2024122801d096a 0x20f4001884905e6) (w 0x20f452541798396 0x24fc179417982f2 0x117c4ed81cb8712 0x5e61fc84c102f2))) (q (q (w 0x20e40c987ab0135 0x106c47083310fde 0x2c441e81790b92 0xaa406f865682f3) (w 0xc3358233140a 0x25c01586690cbe 0xaa450240df82f2 0x916001866a8417)) (q (w 0xa8a154c1a30cd1 0x266c48c42a386e6 0x59c0018669135e 0x53c30e42f78716) (w 0xbdc316875501be 0x5da06fc1eb02ce 0x59c24380170b7e 0x59c12280df0c8e)))) (q (q (q (w 0x82c2828296802f 0x14143f087f7089a 0x37e00b848f0f3e 0xa6c03d841f0f1d) (w 0x191a122c1dd0ed6 0x48432b864f0546 0x37c2248655048a 0x1e7c3fb83d90056)) (q (w 0x5c28282850fc2 0x37e3358043091e 0x26c282804b00ad 0x19ac28282850f3e) (w 0x91606f8017091e 0x16d426a80e30151 0x91428280df05b2 0x2a214bc0170cd6))) (q (q (w 0x112414b8123001e 0xbac20b84bf0fe2 0xac406f828505b2 0x1e7c12287f70a0a) (w 0x5c247866b0442 0xa5e1e18608848b 0x5c01582450c9d 0x113403a8152848b)) (q (w 0x91600b82450056 0x37c110804b0575 0xa143cf82450136 0x19ac24780170a0a) (w 0x18ec05e801681bf 0x2744224820b017b 0x20ac043424581be 0x17c40a7854b0c8e))))) (q (q (q (q (w 0x3d412289b70c3a 0x5c015864f07ba 0x7ac1148011017a 0x37c4e884490c1a) (w 0x5e01581528023 0x21e20b8419001d 0x18647586c500c1 0x141c0a789f70c39)) (q (w 0x7ac00883a30c8e 0x443c184eb09be 0x2f633284df09d6 0x37e05e80170cd1) (w 0x58c0ec81130201 0x148c30681210826 0x19f437b86c10a22 0x16402e88450a5e))) (q (q (w 0xdcc0b2859700c2 0x17c42f983c9078a 0xe8c14a875d0c8e 0x7ac025870d0c5a) (w 0xf7432f84970932 0x193c4e8801101be 0x17605e86690056 0x74c2c2832304f9)) (q (w 0x18b42b5851f078a 0x26dc02585f10be6 0x12640f586dd043e 0x17430e865f092e) (w 0xac327801107ba 0x193c05480bd0cd2 0x18605e86690056 0x1874030814f0c8d)))) (q (q (q (w 0x92202ec1eb00ba 0x11141b68657081e 0x26c40983950c76 0x15c30e860d037e) (w 0x27dc11e862d0572 0x135c26c821f0096 0x14143cf8221050a 0x197c08580030c9e)) (q (w 0xc327848f0022 0x96a008c05d0cd6 0x3c0fe40578296 0x18611c809080bb) (w 0xe12048c19708dd 0x22e426040498092 0x18742f68646817b 0xcc401f40df8bfe))) (q (q (w 0x148204fc0c9013e 0x3a080c40d03b2 0x4740ee81ff0b92 0x23fc440880a8227) (w 0xb4c16a414b83ba 0x44413789a282c7 0x16a42ef842309c2 0x193c3e9864682cb)) (q (w 0xafc0e1808c832f 0x2e4069408d9352 0x115a05cc24d04aa 0x158c3e182550306) (w 0x84018802f0ac2 0x6bc06b835700d6 0x1a142ee82a1100e 0x852018c54f03a6)))))))) (q (q (q (q (q (q (q (w 0x17fa06bc2190506 0x66a0a7c647029e 0x29ac29141838286 0x149a078c0f301e2) (w 0x6be1da83790792 0x19bc1ed80030ca1 0x27c00f41c38c92 0x99c42e832b02d2)) (q (w 0x1db405b409f8156 0x25fc07680ab04da 0x27c41c40b79172 0x2dc45c80ed01d6) (w 0x20e204fc0ab0776 0xf0205bc09f0662 0x77c3dc80ed0e86 0x2ac04f800d016e))) (q (q (w 0x10e40a0409f8046 0x644281821d045e 0x107423840ab8f1e 0x3b650d84cc816f) (w 0x26c01489bd0a01 0x5a60d986468137 0xb420c8c23b12d5 0x46c4df41d983ba)) (q (w 0x26c483828483ff 0x249204dc2650a0a 0x1d450440918122 0x3c103891e842b) (w 0xfe410888c0840f 0x35e0f380d68443 0x79e2ee8815100d 0x148a077c0ef0265)))) (q (q (q (w 0x24b427741338356 0x16fc07787aa8357 0xf9c1e88a1e81df 0x6242f0422987ca) (w 0x14ac2b2418984f2 0x8d44f082188473 0x916112861c8477 0x21c19384d5070d)) (q (w 0x11243aa84c1036e 0x40c0a0424983be 0x95620d878c8207 0x201a09ec1b90279) (w 0xb041d0425b857a 0x12a44bb8267861e 0x5c43fb811512ee 0x5c61fb87f6822b))) (q (q (w 0x106420b80470245 0x63c0c2871e8247 0xb6c0eb8028831f 0x105447083890fde) (w 0x21c26041d78662 0x64e0c981d684f3 0x89a0ebc9c303c1 0x5b2113c4070566)) (q (w 0x11f4289427d8dc2 0xc8c02d86808507 0x30443f405b900e 0x1a060c2310dca) (w 0x14c43840078816 0x5fc01780f0850b 0x93412782c9058e 0x153c348851f0e9e))))) (q (q (q (q (w 0xa3c2e785cd0bb2 0x10043f4402f83a6 0x1aa078c2950da6 0x1bac0e980310002) (w 0x144c0bf82508003 0xa5445882c50aa6 0xf4c19f85228063 0x5fe297822900d7)) (q (w 0x4ac07f80050679 0xc8418e8692800b 0x4ae025866881ff 0x9aa114c04b0115) (w 0x28620d84610142 0x12203cc27f00f1 0x67c09540498752 0xc240c68894849f))) (q (q (w 0x85c3dc8a3705c6 0x130404f86bb0352 0x8dc12781e50452 0x1124051418d8c56) (w 0x6a644a86c88147 0x9642f1868f13e9 0xac33484050d92 0x254c37385a90982)) (q (w 0x27c33680610352 0x1b74001866b03ca 0x8a411b824f0146 0x1e12030c18d051a) (w 0x1b9c2a485a904de 0x79426084050cd6 0x19a400181690bc6 0x247a051c24f0056)))) (q (q (q (w 0x21dc086841f0b36 0x27c0ca80a3051a 0x93c0f282290982 0x282c3dc406180c2) (w 0x1b2401440a383ca 0x105c51b80a30556 0x130404f80610832 0x16fa030c24f03ca)) (q (w 0x130403086dd036e 0x8cc0f2824f0452 0xe22030c24f0162 0x11a4125827f068a) (w 0x2c60f188788147 0x92c237893f04fd 0x5bc12b8898831b 0x3a405180b1031a))) (q (q (w 0xbd43c68271007e 0x28e0ef85c900c2 0x2c40c6c31b0711 0x3942e482f5006a) (w 0x184051825f04c2 0x172401a826c8147 0x28c244818d03be 0xc2c13185c88163)) (q (w 0x2544014835d0d92 0x5d60ba816f013e 0x5bc01a825d1131 0x2c405184890b92) (w 0x18740da8150806b 0x3ac281866b00c2 0x1240b7805900fa 0x5d432780610b92)))))) (q (q (q (q (q (w 0xe8c05184890162 0x2c4138803e8163 0x28c24485c9006a 0x12242e4816d0096) (w 0x2f201ac1df0146 0x28c12a88b908ce 0x1240a740a3806a 0x19ac0c080610c3a)) (q (w 0x28c12a80a703c6 0x28201ac03505ea 0xd40454049897e 0x12c15440358096) (w 0x286025810a8117 0x21c20b807d0585 0x92426089b91026 0x141c050864f013e))) (q (q (w 0x8a42cd81df0116 0x19aa03ec04b00c2 0x1954030861d0406 0xd42f1822900fa) (w 0x195a045c12b0346 0x8342dc409f80fa 0x1df403180030c9e 0x5a430681eb05ba)) (q (w 0x184045861d0c8e 0xd4008809f0caa 0x12c4d7409f80fa 0x166c0bd40a1806a) (w 0x5a40ef81650b26 0x22c1b9804b0cd2 0x193c03e865500c2 0xd404f80970142)))) (q (q (q (w 0xd6114808b0c8e 0x12e13282bb0135 0x1b743d581ef04e1 0xd40254061889a) (w 0xc10281550097 0xaa403a813e80fb 0x1d4085408b8746 0x1f6045807c8137)) (q (w 0xc0cf874b0cd1 0x2654083407d80fa 0x206c2e8408b852a 0x18740e988a7100e) (w 0x230204fc0350c5a 0x2860ee81a1040e 0x18b430e85a30e9d 0x221c2ce8571006a))) (q (q (w 0x19aa051c20b0c9e 0x22400888a102ae 0x221c2cb85f10146 0x18c0f540a38c9e) (w 0x29e051861d00c7 0x16405386f70415 0x782051c59b0146 0x166c1c581dd0276)) (q (w 0x37a053c0a3082a 0x1c94058c5f10ad6 0x59c3d885050cd6 0xd42cd838b0c5a) (w 0x28e053861d0146 0x4433484590ea5 0xd4316802b135e 0x64a053c0030cd6))))) (q (q (q (q (w 0x13044e183311072 0xe2c053841513ca 0x96a051c0a3006a 0x87c119861d00c6) (w 0x18e33580350c5a 0xf3c2a38065000d 0x17ec1b5881d0796 0x6cc01a862d0c3a)) (q (w 0x28c001866b0766 0x17c42cb856b0716 0x2762003c5ef0a9e 0x28c031838b0a0e) (w 0xab400387e880c7 0x6cc01a862d00c6 0x1e02180030cd6 0x54a031c4bf0245))) (q (q (w 0x135a003c0a3000e 0xaa43348507013a 0x79c01c801080cb 0x177c2b586cd0f26) (w 0x187401a862d0bca 0x19e01a80668147 0x28c033803903d1 0x141c2da85a3033e)) (q (w 0xd433482a90cd6 0x1bca033c0650892 0x19c3348507013a 0x2741058114813b) (w 0x112400a8067018a 0x56003864700ca 0xaa003c0070c8d 0x18ec04980398072)))) (q (q (q (w 0x66a032c015000e 0x193c090802b0632 0x74c11183c30d86 0x141430e80db0cd6) (w 0x8f4044844902d6 0xd4316863b00ca 0x10c003801303d6 0xc340074067802a)) (q (w 0x279410587ab01c6 0x19c044c3a300ea 0x19e00380150086 0x15a049c3c5035d) (w 0x15e2478011082a 0x15c224808900c9 0x19600a800700ce 0x25a413789c303f5))) (q (q (w 0x58409e88f9049a 0xd4316861d03a6 0x6402781a48113 0x17bc2a780891272) (w 0x19ac32783dd0e56 0x384282803901b6 0x19411f85b50b36 0x4420a80570892)) (q (w 0x540038067091e 0x1440f14007806a 0x168c2d6809e802b 0xe6335803501b6) (w 0x204a027c2a90a0d 0x13c00386db118a 0x22c0bc864e80a3 0x19ac0a786470c3a))))))) (q (q (q (q (q (q (w 0xd43168043000e 0xe2028c2a900a2 0x1c0be805782d2 0x1443d885050086) (w 0x36c05889ac80cb 0x19e01a862d0cd6 0xf643fd88091095 0x8540bc81968113)) (q (w 0x165c3d885050cd6 0x172404480690be2 0x19c01a866b03ba 0x19402187b10a0a) (w 0x182032c00700a2 0x1c028806500ea 0x282028c00702ba 0x3a41fe885500f6))) (q (q (w 0xbec36087411352 0x1ddc21584290242 0x19ac1ee80690be2 0xecc0038655006a) (w 0x18602880110466 0xb8200bc051002d 0x18400b4065800e 0xac32780650a0a)) (q (w 0x5e003865700a2 0xf740a980ef0071 0xac32780070cd6 0x193a01cc01700a2) (w 0x197a015c02b052e 0xa3c01581250d4a 0xd431681d30022 0x12c1c5865700fa)))) (q (q (q (w 0x5c30e85a30072 0xaa400bc051000e 0xe600386568057 0x67c4fb8241015d) (w 0x19a402b823303ba 0xac2838007006a 0x244c2fa404b802e 0x74c3618117024a)) (q (w 0x1bcc10f861d01b6 0xe402583a30db6 0x18ec015866b0a0e 0x14401a862d0022) (w 0x5e00b8669079a 0x6cc1b982150b6d 0xeb432386570caa 0x193c11e850509b6))) (q (q (w 0x5c00880070006 0xc327810b00a2 0x191c47186568023 0x17c42cb80970c9e) (w 0x19ac00b81690922 0x1440038011006a 0x14404b8152800f 0x25c327809b002e)) (q (w 0x10c0288017000e 0x4604c8092800f 0x1c2fb803d0c3d 0xae02484c0802f) (w 0x1a641bd850d0231 0x255a01ac56303e6 0xfc10b81fd01ca 0x7742e4821104e2))))) (q (q (q (q (w 0xe2e58003045e 0x114201cc41511b9 0x1c225403d800e 0x12600383b08087) (w 0x199a025c007075d 0x1c2844051800e 0x186003824280af 0x233a032c0070efd)) (q (w 0x1c0e14067800e 0x1a602a81ca800f 0x20bc24d849d0a89 0xc0c2e685930d7e) (w 0x1acc1d04075898a 0x12fc1fc830d12d2 0x1ee09a89530436 0x1ea03ec3b90c9d))) (q (q (w 0x914028407b80e6 0x1ee11a807a8113 0x20a045c4150fb9 0x8c40a54083845e) (w 0x25e1fc823a8127 0x193a04cc32b0c9d 0xcbc327409b8662 0x27e51b864e813b)) (q (w 0x2ca050c3bf0c9d 0xecc19940a38766 0x2be1d98336814f 0x2a058c3b30169) (w 0xecc004400b8766 0x2ce11781128013 0x13647f81bf0099 0x2d620784930601)))) (q (q (q (w 0x82409381850069 0x24740378028806b 0x1be0b888530a06 0x8c44f0895300c5) (w 0x18e20c841703ba 0x2f631d83c30199 0x100c29e83170059 0x11e407a83c90a2a)) (q (w 0x5a42ff889108f6 0x15342d2865f0c8e 0x17342eb802d8b26 0x18c193821f099a) (w 0x1bc4b280cd0982 0x23bc05e837d03ba 0x5c413340c580a2 0x4206fc9770952))) (q (q (w 0x76c1e4884501fe 0x1f542ac85930202 0xdcc26285cf0b9a 0x18b423d84790812) (w 0x37c32f864702d2 0x33406282af00a2 0x11c0c840c591de 0x12404881990126)) (q (w 0x8441d0839d06b6 0x77441e84c10836 0x1fdc28189771106 0x3ec0048014808f) (w 0x42423880a70036 0x504060800d083a 0x1dc10b822f0206 0x78c27b888f00e2)))))) (q (q (q (q (q (w 0x7740668047094a 0x640cc400984d2 0xabc27b835b0146 0x2ac1d080e512ee) (w 0x20f41388211007e 0x33413480090b92 0x17fa004c7f703ba 0xa3402884750ece)) (q (w 0x2a2006c7f70a06 0x1fdc066800d1022 0xd8c03983a0801b 0x10ac0a382ce802b) (w 0x195c4c580330c1a 0x1764351851f0cbe 0x7fc50d80ed0baa 0xba41788381083e))) (q (q (w 0x1f64274834d04de 0x5405484c10736 0x12c41b1835906be 0x1954028800d091e) (w 0x11d40ee80cd0012 0x13c13440098fee 0x314004800d935e 0x13a40fa803e8013)) (q (w 0x11bc053801b0146 0x88410e81b90f12 0x2774260841b0422 0x9c0ee80cd094e) (w 0x5615a89610046 0xa1c1a680330361 0x175c2d284e908ea 0x14450d8475099a)))) (q (q (q (w 0x130420f82e505be 0xf6402681dd026e 0x43c0e8812e8033 0xb7c463841f003a) (w 0xe5c26080a90706 0x3342818019043a 0x5415a896103ba 0x117200cc475001a)) (q (w 0xa4c12382730376 0x2140a482cd059e 0x17642de854d0a3e 0x16c423d85cf0bae) (w 0x18b430680f5099a 0x16432f85ff0cae 0x256410e8789043e 0x6424781c1037a))) (q (q (w 0x3400a865500a2 0x69c15a804d12c2 0x11d40ee80cd0012 0xf0c0164009818a) (w 0x8b426585cd0bae 0x42006c5ff00a2 0x268431684550202 0x86410b8121055e)) (q (w 0x2244443830500b2 0x8c42ac86a30b26 0x342e785d50b9a 0xdcc23c847b098a) (w 0x197c32381690cae 0x2406281dd019a 0x77c479400d80a2 0x275c05040118502))))) (q (q (q (q (w 0x39c051401580fa 0xb604f80a08033 0xb9a023c0df00dd 0x11aa024c417061a) (w 0x5cc045404f813a 0x128402740298052 0x39c014404f882a 0x26449580a100fa)) (q (w 0x4a40d54029809e 0x11aa037c2a7093a 0x1e62038c09b0836 0x1de050807d01ce) (w 0x12fc20e841b00b9 0xde01b858080bb 0x73203ec00d0c39 0x1ce402f820f028e))) (q (q (w 0x14ac29785650532 0x1f424a83c90a46 0x262c23c80b508f6 0x197c32b85ff0e52) (w 0x176435186910a3e 0x33426685d50b9a 0x1f602b84e680bf 0x1a3400382250149)) (q (w 0x4b406b400781b6 0x1ab41408014810b 0x10c0af401589ce 0x47450d408b8026) (w 0x7f40fd8055003e 0x77410f828703b2 0x672048c0510112 0x10c045815b0262)))) (q (q (q (w 0x87c50140938026 0x22405681dd00a6 0x23c0a68096813b 0xbc44f0803f018e) (w 0x76404e811b0712 0x77410f80ad00a6 0xe12047c0910112 0x21413e40978096)) (q (w 0x21c04940858096 0x15c272893f03f2 0x286c0ee84c100fa 0x87c0448051011e) (w 0x26d4051409d8122 0xbc410881c7007e 0x6c0ee81ff0712 0xdc10989708037))) (q (q (w 0xad4001801b0336 0x20c06682af056e 0x87c0ee80470086 0x2240488013013a) (w 0xe028808f1436 0x25840e788ed0115 0x7400480470006 0x2740ee84c1080a)) (q (w 0x224028808f1436 0x286c0428091043e 0x2240288091011e 0x21c1c44003843e) (w 0x11408f40099186 0xa1403f88e9007a 0x25e402981df0022 0x19dc08d802a8023))))))))) (q (q (q (q (q (q (q (w 0x120c03c805500c2 0xa040ef88f7038a 0x214406e803a8037 0x13a403481c48057) (w 0xee02b87b0806f 0x19a022c75d0c59 0x77c23a87010f16 0xc26685cf0b56)) (q (w 0x50a034c4e900a2 0x1e60e48159021a 0x156c068800b083d 0x2e06680270046) (w 0x1e40fb811b0305 0x1942e081ec804f 0xe24005802700c2 0x4c00488c30086))) (q (q (w 0x77c03489790982 0x2603e80f709d2 0x16ac005c6070cbd 0x19a009c4cd0b9e) (w 0x11d4009c01305d2 0x9e27480510006 0xd1c05782bb10a5 0x3344f2800f0092)) (q (w 0x279c0e98034801f 0x1d8c34886570c5a 0x176428f85cd0b9e 0x18740078655099a) (w 0x3e23a80cd0712 0x16ac00782e90015 0x2401384cd0b9e 0x13a423a80510006)))) (q (q (q (w 0x1cd42ff400980fa 0xb2c306400b80b2 0x1d8c08889f50bfe 0x1c0446183890082) (w 0x13342eb854d0982 0x11d400481dd03b2 0x26028800309d2 0x2c4065400f8076)) (q (w 0xac4aa802301f2 0xe2420d82db0982 0x15401b801b012e 0x41200dc0cd038a) (w 0x229416d88490022 0x244432b401189d2 0x173c2d582e90022 0x144001800f099a))) (q (q (w 0x19c00484e908ea 0x4e400d401192f2 0x240078011006e 0xe8401280388013) (w 0xb22007c0190146 0x13342ec851f0066 0x444f3862c8023 0xa04028800304de)) (q (w 0xa5431640118012 0x24fc27240198cd6 0x17343668045002a 0xc3358057099a) (w 0x24143828100a2 0x3cc01885f8802b 0xb2451c80cf01ea 0x153c366851f058e))))) (q (q (q (q (w 0x6e2e785cd0bb2 0x1304108800f007d 0xa0441e85c904e2 0x4a007c1dd0512) (w 0x12c13e85cb001a 0x5414380510006 0x652006c0090022 0x7e40fa80930016)) (q (w 0x17c17483890082 0x130426485d70a9a 0x334006800f008e 0xc00881dd002a) (w 0x1f52005c00900a2 0xbc40e989c30e02 0xdcc02983890c3a 0x25e4323862d019a))) (q (q (w 0xa1c00580150502 0x1aaa004c00900a2 0x4443c78389080a 0x173c2d58009015a) (w 0x1440058053099a 0x212405040038006 0x32406180098712 0x1bdc074808c8017)) (q (w 0x123c038400d92ca 0x4604c834c801f 0x4e16681870591 0x10242e785ab14d9) (w 0xc23a865f098a 0x5402b84e4802b 0x206200ac03b00a2 0x28c41d04023831e)))) (q (q (q (w 0x9647f80730242 0xe00180bd0029 0x23fa00ac06d0981 0x1dc2013c04d0206) (w 0xae1f5868d01aa 0x11fc270818b0845 0x8413d80ba8063 0x101c15981ad044e)) (q (w 0x21ac11c80128067 0x147c01980cf053e 0x16ac36f80310bb2 0x6b42e78a21080e) (w 0x173436685d50d46 0x143a44013898e 0x162c33188d30f96 0xacc299855d0a2e))) (q (q (w 0x89a002c0030cb6 0x11fc141403387a6 0xde001862e806b 0x192a01cc0030515) (w 0xc338403b8006 0x10e001865a8083 0x18f2022c0030cd1 0xc30140478006)) (q (w 0x12e00186208093 0x113a026c0030b11 0xc4ea40558006 0x166001809480af) (w 0x27e202fc003135d 0xc0bb40618006 0x1a6001899e80cb 0xbf2036c0031401)))))) (q (q (q (q (q (w 0xc32c40718006 0xe001861a80e7 0x1e61e982a5044d 0xec021802b00e9) (w 0x30c01c402b80d2 0x17410880b3007e 0x1724260883d04e2 0x178c01cc22f03ba)) (q (w 0x173c36f862d10d2 0x9c056403b898e 0x2894297806a804f 0x225c47d874501ea) (w 0x18c42fc81ad1442 0x19aa01fc6df0c52 0xd0c13a801b052a 0x9c01f86df10d2))) (q (q (w 0x173436685d70b4a 0x131c2e785d50d46 0x1201dc3c70076 0x16f410281450072) (w 0xa942ea86a30b9e 0xdc26385cd0d9a 0xd0405f40058082 0x1401380490eb6)) (q (w 0xacc0d682a50cfa 0x16ac35186cd0a3e 0x173c2ea85cd0bb2 0xdc0208407098e) (w 0x6a002c03b0086 0x1b7c4bc88690686 0x1406d84c70b9e 0x6e31683c704ea)))) (q (q (q (w 0x58c05c80fd0d51 0x402d85610aae 0x240440380210a52 0x13bc375888d054a) (w 0x153c36686910db2 0x1bc26385cf0b9a 0x12c02c840703a6 0x6c02180370082)) (q (w 0x182000c38b000a 0x1b342ea86a300f2 0x1b7c0f8847f0b9a 0x131c52980730b9e) (w 0x15c01140058002 0x80415288fb0cfa 0x17342ec86cd0a3e 0xdc0208047098a))) (q (q (w 0x600080050086 0x1e4c16b8133058d 0x1b3428f82770fd2 0x176443583d50dbe) (w 0x9d426385cf0b9a 0x189c4758032800b 0x16ac36f80310002 0x101c2ea86a30b9e)) (q (w 0x1e426385cd0d9a 0x173c2d586df0062 0x1b3420385d50d46 0x3c200dc4c70b9a) (w 0x6e00d862904ea 0x12ec3a380d304a5 0xc1c36386fd0726 0x101c14880d90cfa))))) (q (q (q (q (w 0xc0c41740218aa2 0x150c01088330802 0xf4c19280350a46 0x9d432683c7005e) (w 0x164c2ea86a30a9e 0xd042ec851f0b9a 0x101c36f803110d2 0x197426385cf0b56)) (q (w 0x6e00d86310002 0x173436680690fd1 0x6c01b8041098e 0xbb431240018002) (w 0x1140d180008037 0x105400e80288003 0x1bdc4d584ac803b 0x2842010c41512ca))) (q (q (w 0x279433581d7001e 0x13c01080cd082a 0x123c02682f2801f 0x74335875300ce) (w 0x3c032801d819a 0x131c2e686cd0002 0x5601e8014801f 0x19ac31d80190009)) (q (w 0x3c00a801d0c5a 0x17343668001082a 0x1da002c0cd098e 0x279426081d70136) (w 0x40028003082a 0x9d400d4001878e 0x16ac36f84e10f6e 0x1b7c52b40038bc6)))) (q (q (q (w 0x42f184c70b9e 0x2c00f4001808a 0x7640568055023a 0x44bc8016800b) (w 0x411280708017 0x56112804a801f 0x752005c00b001d 0x1e0058001000e)) (q (w 0x1b2005c34900cd 0xf1c002400f804a 0x2044bc866b0056 0x3c4d64005840a) (w 0x1a3435186cd07b2 0x131414a85d50b9a 0x16002862d0cd6 0x13142e7800d0005))) (q (q (w 0x111c4c88973008a 0x259437b89a905de 0x14031807b026a 0x8b42ff4003800e) (w 0xe0008003000b 0x4001822b0c19 0x1e3a003c1a30007 0x25e402a8067118e)) (q (w 0xc06680a903b2 0x41e38014801b 0xe0068003019a 0xc000822d0091) (w 0x212405b4001800e 0x146423a85e30712 0x7640d088f904de 0x40ef8231015a))))))) (q (q (q (w 0x23d4142400380a6 0x1992003c00103be 0xbc4016400d92f2 0xf1c1c48099001f) (w 0x14c00381ff00be 0xc00081d904fe 0x26400780108007 0x17c13f83c70016)) (q (w 0x21c42dd811b08ea 0x3400081df000e 0x1a744d6400780a6 0xf1c36680cd0cd6) (w 0x1c33984c90b9a 0x114332800d0006 0x19ac00280128007 0x68c0a280030cae))) (q (q (w 0x5fc14e8656800b 0x3d43a281890de2 0x286c00185ff0cd6 0x176436685a50a3e) (w 0x1426285cd0bae 0x22001c1a30006 0x9e44f28417013e 0xc00081df0f1a)) (w 0x1440228065078e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h44 h46 h48 h50 h52 h56 h58 h59 h61 h64 h90 h100 h105 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u36 := (R (R (R Z4109 u56 56) u100 100) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R u90 Z1320 90) u122 122),(R u48 (R u46 Z2439 46) 48),Z4029⟩,⟨Z527,(R u90 Z1514 90),(R Z2777 u56 56),Z527⟩,⟨Z814,(R u36 Z1752 36),(R (R Z3260 u123 123) u125 125),Z814⟩,⟨(R u6 Z1063 6),Z2158,Z3619,(R u6 Z1063 6)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u32 Z1380 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z4075⟩,⟨Z612,Z1547,Z2844,Z612⟩,⟨Z898,Z1869,Z3341,Z898⟩,⟨(R u70 Z1100 70),(R (R Z2222 u105 105) u123 123),Z3749,(R u70 Z1100 70)⟩⟩,⟨⟨Z421,Z1421,(R Z2642 u123 123),Z4123⟩,⟨(R u70 Z664 70),(R Z1585 u96 96),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u70 Z664 70)⟩,⟨(R Z947 u67 67),(R u46 (R u6 Z1923 6) 46),Z3422,(R Z947 u67 67)⟩,⟨(R u71 Z1155 71),(R (R Z2328 u105 105) u125 125),Z3823,(R u71 Z1155 71)⟩⟩,⟨⟨Z481,Z1468,Z2733,Z4159⟩,⟨(R u71 Z721 71),(R u65 Z1679 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z721 71)⟩,⟨Z1004,(R u71 Z2002 71),Z3524,Z1004⟩,⟨(R u121 (R u90 Z1251 90) 121),(R u48 Z2388 48),Z3874,(R u121 (R u90 Z1251 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1344 u59 59),(R u57 (R u50 Z2493 50) 57),Z4037⟩,⟨Z555,(R u90 Z1526 90),(R (R Z2801 u114 114) u120 120),Z555⟩,⟨(R u65 Z830 65),Z1783,(R (R (R Z3315 u96 96) u112 112) u120 120),(R u65 Z830 65)⟩,⟨(R u6 Z1073 6),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3663,(R u6 Z1073 6)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u32 Z1392 32),(R (R Z2615 u52 52) u59 59),Z4084⟩,⟨Z619,Z1553,Z2849,Z619⟩,⟨Z916,Z1883,Z3376,Z916⟩,⟨(R u7 Z1118 7),Z2265,Z3775,(R u7 Z1118 7)⟩⟩,⟨⟨Z451,Z1439,Z2682,Z4129⟩,⟨(R u70 Z676 70),(R (R u32 Z1610 32) u64 64),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u70 Z676 70)⟩,⟨Z957,(R u70 Z1944 70),Z3433,Z957⟩,⟨(R u32 Z1168 32),(R u48 (R u46 Z2333 46) 48),Z3839,(R u32 Z1168 32)⟩⟩,⟨⟨(R Z495 u3 3),(R Z1478 u125 125),Z2745,(R (R Z4163 u56 56) u120 120)⟩,⟨(R u71 Z729 71),Z1693,(R (R (R Z3209 u110 110) u122 122) u125 125),(R u71 Z729 71)⟩,⟨(R Z1027 u5 5),(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),Z3574,(R Z1027 u5 5)⟩,⟨(R u121 Z1258 121),Z2394,Z3879,(R u121 Z1258 121)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z1356,(R u57 Z2502 57),Z4063⟩,⟨Z577,(R u32 Z1536 32),Z2817,Z577⟩,⟨Z845,(R (R Z1794 u67 67) u100 100),Z3319,Z845⟩,⟨Z1079,(R (R Z2194 u44 44) u59 59),Z3712,Z1079⟩⟩,⟨⟨(R u1 Z383 1),(R u90 Z1404 90),Z2623,Z4089⟩,⟨(R Z628 u69 69),Z1575,(R Z2855 u120 120),(R Z628 u69 69)⟩,⟨Z929,Z1895,Z3384,Z929⟩,⟨(R u7 Z1130 7),(R (R Z2275 u100 100) u112 112),Z3784,(R u7 Z1130 7)⟩⟩,⟨⟨Z460,(R Z1452 u61 61),(R (R (R Z2699 u100 100) u114 114) u120 120),Z4137⟩,⟨(R u7 Z695 7),(R u1 Z1647 1),Z3096,(R u7 Z695 7)⟩,⟨Z992,(R u7 Z1965 7),Z3441,Z992⟩,⟨(R (R (R Z1215 u72 72) u96 96) u120 120),(R u48 (R u46 Z2343 46) 48),Z3860,(R (R (R Z1215 u72 72) u96 96) u120 120)⟩⟩,⟨⟨Z506,(R u32 Z1483 32),(R Z2751 u125 125),Z4167⟩,⟨(R u48 (R u32 Z749 32) 48),Z1724,(R (R (R Z3234 u59 59) u61 61) u64 64),(R u48 (R u32 Z749 32) 48)⟩,⟨Z1041,(R u57 Z2074 57),Z3579,Z1041⟩,⟨(R u90 Z1301 90),Z2421,Z3883,(R u90 Z1301 90)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1372 u123 123),(R u121 Z2529 121),Z4071⟩,⟨Z590,(R u32 Z1540 32),Z2821,Z590⟩,⟨(R (R Z866 u2 2) u26 26),(R (R (R u36 Z1820 36) u44 44) u52 52),Z3331,(R (R Z866 u2 2) u26 26)⟩,⟨(R u70 Z1093 70),Z2214,Z3721,(R u70 Z1093 70)⟩⟩,⟨⟨(R u65 Z405 65),Z1411,Z2633,Z4118⟩,⟨(R u6 Z641 6),(R Z1581 u96 96),(R u57 Z2927 57),(R u6 Z641 6)⟩,⟨Z937,Z1905,Z3390,Z937⟩,⟨(R u71 Z1148 71),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3791,(R u71 Z1148 71)⟩⟩,⟨⟨Z474,Z1457,(R Z2721 u61 61),Z4155⟩,⟨(R u7 Z706 7),Z1661,(R (R Z3100 u122 122) u123 123),(R u7 Z706 7)⟩,⟨Z1000,(R u71 Z1994 71),Z3486,Z1000⟩,⟨(R u57 Z1234 57),Z2382,Z3864,(R u57 Z1234 57)⟩⟩,⟨⟨(R Z521 u67 67),(R u32 Z1496 32),(R u50 Z2759 50),(R Z521 u67 67)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z1745 u66 66) u100 100) u114 114),Z3247,(R (R (R Z790 u72 72) u96 96) u112 112)⟩,⟨(R Z1051 u69 69),(R u57 Z2081 57),Z3613,(R Z1051 u69 69)⟩,⟨(R u90 Z1312 90),Z2427,Z4018,(R u90 Z1312 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u90 Z1321 90) u122 122),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z4030⟩,⟨(R Z550 u44 44),Z1516,Z2787,(R Z550 u44 44)⟩,⟨(R u65 Z821 65),(R u36 Z1754 36),(R (R Z3263 u123 123) u125 125),(R u65 Z821 65)⟩,⟨(R u6 Z1065 6),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3620,(R u6 Z1065 6)⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1381 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z4076⟩,⟨Z613,Z1549,Z2845,Z613⟩,⟨Z905,(R Z1874 u5 5),Z3372,Z905⟩,⟨(R u70 Z1102 70),Z2252,Z3756,(R u70 Z1102 70)⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),(R Z1426 u96 96),(R Z2644 u123 123),Z4126⟩,⟨(R u70 Z667 70),(R u32 Z1595 32),Z3052,(R u70 Z667 70)⟩,⟨(R Z950 u67 67),(R u46 (R u6 Z1925 6) 46),Z3424,(R Z950 u67 67)⟩,⟨(R u71 Z1156 71),(R u48 (R u46 Z2330 46) 48),Z3830,(R u71 Z1156 71)⟩⟩,⟨⟨Z484,Z1471,Z2736,Z4160⟩,⟨(R u71 Z723 71),(R u65 Z1682 65),Z3199,(R u71 Z723 71)⟩,⟨Z1011,(R u71 Z2003 71),Z3531,Z1011⟩,⟨(R u121 (R u90 Z1252 90) 121),(R u48 Z2389 48),Z3875,(R u121 (R u90 Z1252 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1345 u59 59),(R u57 (R u50 Z2496 50) 57),Z4038⟩,⟨Z557,(R Z1531 u96 96),(R (R Z2802 u114 114) u120 120),Z557⟩,⟨(R u65 Z832 65),Z1784,(R (R (R Z3316 u96 96) u112 112) u120 120),(R u65 Z832 65)⟩,⟨(R u6 Z1074 6),Z2170,Z3670,(R u6 Z1074 6)⟩⟩,⟨⟨Z368,(R u32 Z1393 32),(R (R Z2616 u52 52) u59 59),Z4085⟩,⟨Z622,Z1571,Z2850,Z622⟩,⟨(R Z919 u3 3),Z1886,Z3378,(R Z919 u3 3)⟩,⟨(R u7 Z1120 7),(R (R Z2270 u100 100) u112 112),Z3776,(R u7 Z1120 7)⟩⟩,⟨⟨(R u90 Z453 90),Z1449,(R (R (R Z2694 u100 100) u114 114) u120 120),Z4130⟩,⟨(R Z682 u110 110),(R (R u32 Z1611 32) u64 64),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z682 u110 110)⟩,⟨(R Z976 u52 52),(R u70 Z1950 70),Z3434,(R Z976 u52 52)⟩,⟨(R u32 Z1174 32),(R u48 (R u46 Z2340 46) 48),Z3854,(R u32 Z1174 32)⟩⟩,⟨⟨(R Z496 u3 3),(R Z1479 u125 125),(R Z2747 u125 125),(R (R Z4164 u56 56) u120 120)⟩,⟨(R u71 Z730 71),(R u50 Z1701 50),Z3211,(R u71 Z730 71)⟩,⟨Z1032,(R u57 Z2067 57),Z3575,Z1032⟩,⟨(R u121 Z1260 121),Z2401,Z3880,(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z1365,(R u57 Z2506 57),Z4066⟩,⟨Z578,(R u32 Z1537 32),Z2818,Z578⟩,⟨Z846,(R (R Z1795 u67 67) u100 100),Z3320,Z846⟩,⟨(R u70 Z1086 70),(R (R Z2195 u44 44) u59 59),Z3716,(R u70 Z1086 70)⟩⟩,⟨⟨(R u65 Z396 65),(R u90 Z1405 90),Z2624,Z4113⟩,⟨(R Z630 u69 69),Z1576,(R Z2856 u120 120),(R Z630 u69 69)⟩,⟨Z931,(R Z1900 u69 69),Z3385,Z931⟩,⟨(R u71 Z1139 71),Z2276,Z3786,(R u71 Z1139 71)⟩⟩,⟨⟨(R u90 Z463 90),(R Z1453 u61 61),Z2700,Z4138⟩,⟨(R u7 Z697 7),(R u1 Z1649 1),Z3097,(R u7 Z697 7)⟩,⟨Z993,(R u7 Z1968 7),Z3443,Z993⟩,⟨(R u57 Z1229 57),(R u48 (R u46 Z2345 46) 48),Z3861,(R u57 Z1229 57)⟩⟩,⟨⟨Z510,(R u32 Z1484 32),(R Z2752 u125 125),Z510⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R (R Z1742 u66 66) u100 100) u114 114),(R (R Z3236 u59 59) u64 64),(R u48 (R u32 Z755 32) 48)⟩,⟨Z1043,(R u57 Z2076 57),Z3591,Z1043⟩,⟨(R u90 Z1303 90),Z2422,Z3886,(R u90 Z1303 90)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1373 u123 123),(R u121 Z2531 121),Z4072⟩,⟨Z599,(R u32 Z1541 32),Z2823,Z599⟩,⟨(R u90 Z873 90),Z1852,Z3333,(R u90 Z873 90)⟩,⟨(R u70 Z1095 70),(R (R Z2217 u105 105) u123 123),Z3722,(R u70 Z1095 70)⟩⟩,⟨⟨(R u65 Z408 65),(R u90 Z1415 90),Z2636,(R (R Z4119 u56 56) u120 120)⟩,⟨(R u46 (R u6 Z648 6) 46),(R Z1582 u96 96),(R u57 Z2928 57),(R u46 (R u6 Z648 6) 46)⟩,⟨Z939,(R u6 Z1912 6),Z3412,Z939⟩,⟨(R u71 Z1150 71),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3792,(R u71 Z1150 71)⟩⟩,⟨⟨Z477,Z1460,(R Z2722 u61 61),Z4156⟩,⟨(R u71 Z714 71),(R u65 Z1670 65),(R (R Z3101 u122 122) u123 123),(R u71 Z714 71)⟩,⟨Z1001,(R u71 Z1997 71),Z3488,Z1001⟩,⟨(R u57 Z1235 57),(R u48 Z2383 48),Z3866,(R u57 Z1235 57)⟩⟩,⟨⟨(R Z522 u67 67),(R u32 Z1497 32),(R u50 Z2760 50),(R Z522 u67 67)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1746,Z3257,(R (R (R Z791 u72 72) u96 96) u112 112)⟩,⟨(R Z1053 u69 69),(R u57 Z2083 57),Z3614,(R Z1053 u69 69)⟩,⟨(R (R u90 Z1317 90) u122 122),(R Z2430 u112 112),Z4021,(R (R u90 Z1317 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1322,Z2488,Z4031⟩,⟨(R Z552 u44 44),Z1517,Z2788,(R Z552 u44 44)⟩,⟨(R u65 Z824 65),Z1760,Z3291,(R u65 Z824 65)⟩,⟨(R u6 Z1069 6),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3629,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1382 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z4079⟩,⟨Z616,Z1550,Z2846,Z616⟩,⟨Z907,(R Z1876 u5 5),Z3373,Z907⟩,⟨(R u70 Z1103 70),Z2253,Z3762,(R u70 Z1103 70)⟩⟩,⟨⟨(R (R Z446 u2 2) u26 26),Z1428,(R Z2645 u123 123),Z4127⟩,⟨(R u70 Z670 70),(R u32 Z1601 32),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u70 Z670 70)⟩,⟨Z951,(R u70 Z1938 70),Z3425,Z951⟩,⟨Z1158,(R u48 (R u46 Z2331 46) 48),Z3833,Z1158⟩⟩,⟨⟨Z490,(R Z1476 u125 125),Z2738,Z4161⟩,⟨(R u71 Z726 71),(R u65 Z1685 65),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u71 Z726 71)⟩,⟨Z1013,(R u71 Z2004 71),Z3550,Z1013⟩,⟨(R u121 Z1255 121),(R u48 Z2390 48),Z3876,(R u121 Z1255 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1346 u59 59),(R u57 (R u50 Z2497 50) 57),(R (R Z4044 u56 56) u120 120)⟩,⟨Z563,Z1534,(R (R Z2805 u114 114) u120 120),Z563⟩,⟨(R u65 Z834 65),Z1786,Z3317,(R u65 Z834 65)⟩,⟨(R u6 Z1076 6),(R (R Z2191 u44 44) u59 59),Z3707,(R u6 Z1076 6)⟩⟩,⟨⟨(R u1 Z370 1),(R u32 Z1394 32),(R (R Z2618 u52 52) u59 59),(R (R Z4086 u56 56) u120 120)⟩,⟨Z625,Z1572,(R Z2853 u120 120),Z625⟩,⟨Z926,Z1889,Z3380,Z926⟩,⟨(R u7 Z1127 7),(R (R Z2271 u100 100) u112 112),Z3778,(R u7 Z1127 7)⟩⟩,⟨⟨(R u90 Z457 90),(R Z1450 u61 61),(R (R (R Z2696 u100 100) u114 114) u120 120),Z4131⟩,⟨Z686,(R (R u32 Z1612 32) u64 64),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z686⟩,⟨Z980,(R Z1952 u110 110),Z3437,Z980⟩,⟨(R (R Z1186 u8 8) u56 56),(R u48 (R u46 Z2341 46) 48),Z3858,(R (R Z1186 u8 8) u56 56)⟩⟩,⟨⟨Z503,(R Z1480 u125 125),(R Z2748 u125 125),Z4165⟩,⟨(R u71 Z732 71),(R u50 (R u36 Z1707 36) 50),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z732 71)⟩,⟨Z1034,(R u57 Z2070 57),Z3577,Z1034⟩,⟨(R u121 Z1261 121),Z2419,Z3881,(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R Z1370 u123 123),(R u121 Z2525 121),Z4067⟩,⟨Z579,(R u32 Z1538 32),Z2819,Z579⟩,⟨(R u50 Z849 50),(R (R Z1797 u67 67) u100 100),Z3321,(R u50 Z849 50)⟩,⟨(R u70 Z1089 70),Z2201,Z3718,(R u70 Z1089 70)⟩⟩,⟨⟨(R u65 Z399 65),Z1409,Z2626,Z4114⟩,⟨(R Z631 u69 69),Z1578,(R Z2857 u120 120),(R Z631 u69 69)⟩,⟨Z933,(R Z1901 u69 69),Z3386,Z933⟩,⟨(R u71 Z1144 71),(R Z2302 u61 61),Z3787,(R u71 Z1144 71)⟩⟩,⟨⟨(R u90 Z466 90),(R Z1454 u61 61),Z2703,Z4153⟩,⟨(R u7 Z703 7),(R u1 Z1650 1),Z3098,(R u7 Z703 7)⟩,⟨Z998,(R u7 Z1976 7),Z3445,Z998⟩,⟨(R u57 Z1231 57),(R u46 Z2346 46),Z3862,(R u57 Z1231 57)⟩⟩,⟨⟨Z516,(R u32 Z1485 32),Z2753,Z516⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R (R Z1743 u66 66) u100 100) u114 114),Z3245,(R u48 (R u32 Z758 32) 48)⟩,⟨Z1045,(R u57 Z2078 57),Z3593,Z1045⟩,⟨(R u90 Z1307 90),Z2424,Z4015,(R u90 Z1307 90)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1374 u123 123),(R u121 Z2532 121),(R (R Z4073 u56 56) u120 120)⟩,⟨(R Z602 u5 5),(R u32 Z1543 32),Z2824,(R Z602 u5 5)⟩,⟨(R u90 Z882 90),Z1860,Z3335,(R u90 Z882 90)⟩,⟨(R u70 Z1097 70),(R (R Z2219 u105 105) u123 123),Z3724,(R u70 Z1097 70)⟩⟩,⟨⟨(R u65 Z411 65),(R u90 Z1416 90),Z2639,Z4121⟩,⟨(R u46 (R u6 Z651 6) 46),(R Z1583 u96 96),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u46 (R u6 Z651 6) 46)⟩,⟨Z942,(R u6 Z1915 6),Z3417,Z942⟩,⟨(R u71 Z1152 71),(R (R Z2326 u110 110) u125 125),Z3803,(R u71 Z1152 71)⟩⟩,⟨⟨Z478,Z1462,(R Z2726 u61 61),Z4157⟩,⟨(R u71 Z717 71),(R u65 Z1673 65),(R (R Z3102 u122 122) u123 123),(R u71 Z717 71)⟩,⟨Z1002,(R u71 Z1999 71),Z3501,Z1002⟩,⟨(R u121 (R u90 Z1246 90) 121),(R u48 Z2385 48),Z3868,(R u121 (R u90 Z1246 90) 121)⟩⟩,⟨⟨(R Z525 u67 67),(R u90 Z1512 90),(R u50 Z2770 50),(R Z525 u67 67)⟩,⟨(R u1 Z798 1),(R u36 Z1748 36),(R (R Z3258 u123 123) u125 125),(R u1 Z798 1)⟩,⟨(R Z1055 u69 69),Z2117,Z3615,(R Z1055 u69 69)⟩,⟨(R (R u90 Z1318 90) u122 122),(R Z2432 u112 112),Z4026,(R (R u90 Z1318 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1336,(R u57 (R u50 Z2490 50) 57),Z4033⟩,⟨(R Z553 u44 44),(R u90 Z1525 90),(R (R Z2800 u114 114) u120 120),(R Z553 u44 44)⟩,⟨(R u65 Z828 65),Z1763,(R (R (R Z3314 u96 96) u112 112) u120 120),(R u65 Z828 65)⟩,⟨(R u6 Z1071 6),(R (R Z2167 u105 105) u122 122),Z3656,(R u6 Z1071 6)⟩⟩,⟨⟨(R u71 Z313 71),Z1383,Z2613,Z4080⟩,⟨Z618,Z1552,Z2847,Z618⟩,⟨Z913,Z1880,Z3375,Z913⟩,⟨Z1110,Z2259,Z3763,Z1110⟩⟩,⟨⟨(R u90 Z450 90),Z1430,(R Z2646 u123 123),(R (R Z4128 u56 56) u120 120)⟩,⟨(R u70 Z673 70),(R (R u32 Z1609 32) u64 64),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u70 Z673 70)⟩,⟨Z952,(R u70 Z1941 70),Z3432,Z952⟩,⟨Z1163,(R u48 (R u46 Z2332 46) 48),Z3835,Z1163⟩⟩,⟨⟨Z493,(R Z1477 u125 125),Z2739,(R (R Z4162 u56 56) u120 120)⟩,⟨(R u71 Z727 71),(R Z1687 u105 105),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u71 Z727 71)⟩,⟨Z1022,Z2011,Z3572,Z1022⟩,⟨(R u121 Z1257 121),(R u48 Z2392 48),Z3877,(R u121 Z1257 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1347 u59 59),(R u57 Z2499 57),Z4047⟩,⟨Z574,(R u32 Z1535 32),Z2806,Z574⟩,⟨(R u65 Z837 65),Z1789,Z3318,(R u65 Z837 65)⟩,⟨(R u6 Z1077 6),(R (R Z2193 u44 44) u59 59),Z3708,(R u6 Z1077 6)⟩⟩,⟨⟨(R u1 Z379 1),(R u90 Z1403 90),Z2621,Z4088⟩,⟨(R Z627 u69 69),Z1573,(R Z2854 u120 120),(R Z627 u69 69)⟩,⟨Z928,Z1892,Z3382,Z928⟩,⟨(R u7 Z1129 7),(R (R Z2274 u100 100) u112 112),Z3780,(R u7 Z1129 7)⟩⟩,⟨⟨(R u90 Z459 90),(R Z1451 u61 61),(R (R Z2697 u100 100) u114 114),(R (R Z4136 u56 56) u120 120)⟩,⟨(R u7 Z694 7),(R (R u32 Z1613 32) u64 64),Z3095,(R u7 Z694 7)⟩,⟨Z990,Z1958,Z3439,Z990⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),(R u48 (R u46 Z2342 46) 48),Z3859,(R (R (R Z1213 u72 72) u96 96) u120 120)⟩⟩,⟨⟨Z504,Z1481,(R Z2750 u125 125),Z4166⟩,⟨Z735,(R u50 Z1710 50),(R (R (R Z3233 u59 59) u61 61) u64 64),Z735⟩,⟨Z1039,(R u57 Z2072 57),Z3578,Z1039⟩,⟨(R u90 Z1298 90),Z2420,Z3882,(R u90 Z1298 90)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1371 u123 123),(R u121 Z2528 121),Z4068⟩,⟨Z580,(R u32 Z1539 32),Z2820,Z580⟩,⟨(R u50 Z858 50),(R u36 Z1806 36),Z3328,(R u50 Z858 50)⟩,⟨(R u70 Z1091 70),Z2203,Z3719,(R u70 Z1091 70)⟩⟩,⟨⟨(R u65 Z402 65),Z1410,Z2632,Z4117⟩,⟨(R Z632 u69 69),Z1579,(R u57 Z2926 57),(R Z632 u69 69)⟩,⟨Z935,(R Z1902 u69 69),Z3388,Z935⟩,⟨(R u71 Z1146 71),Z2317,Z3789,(R u71 Z1146 71)⟩⟩,⟨⟨(R Z469 u66 66),Z1456,Z2713,(R (R Z4154 u56 56) u120 120)⟩,⟨(R u7 Z704 7),(R u1 Z1656 1),(R (R Z3099 u122 122) u123 123),(R u7 Z704 7)⟩,⟨Z999,(R u7 Z1978 7),Z3446,Z999⟩,⟨(R u57 Z1232 57),(R u46 Z2354 46),Z3863,(R u57 Z1232 57)⟩⟩,⟨⟨Z519,Z1490,(R u50 Z2758 50),Z519⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R Z1744 u66 66) u114 114),Z3246,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨Z1048,(R u57 Z2080 57),Z3596,Z1048⟩,⟨(R u90 Z1309 90),Z2425,Z4017,(R u90 Z1309 90)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1375,(R Z2537 u114 114),Z4074⟩,⟨Z610,(R u32 Z1544 32),Z2843,Z610⟩,⟨(R (R Z894 u66 66) u114 114),Z1866,Z3339,(R (R Z894 u66 66) u114 114)⟩,⟨(R u70 Z1099 70),(R (R Z2220 u105 105) u123 123),Z3735,(R u70 Z1099 70)⟩⟩,⟨⟨(R Z417 u105 105),(R u90 Z1417 90),(R Z2641 u123 123),Z4122⟩,⟨(R u46 (R u6 Z653 6) 46),(R Z1584 u96 96),(R u121 Z2943 121),(R u46 (R u6 Z653 6) 46)⟩,⟨(R Z945 u67 67),(R u46 (R u6 Z1920 6) 46),Z3420,(R Z945 u67 67)⟩,⟨(R u71 Z1153 71),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3817,(R u71 Z1153 71)⟩⟩,⟨⟨Z480,Z1466,Z2732,(R (R Z4158 u56 56) u120 120)⟩,⟨(R u71 Z720 71),(R u65 Z1676 65),Z3158,(R u71 Z720 71)⟩,⟨Z1003,(R u71 Z2000 71),Z3512,Z1003⟩,⟨(R u121 (R u90 Z1249 90) 121),(R u48 Z2387 48),Z3873,(R u121 (R u90 Z1249 90) 121)⟩⟩,⟨⟨(R Z526 u67 67),(R u90 Z1513 90),(R u50 Z2771 50),(R Z526 u67 67)⟩,⟨(R u1 Z804 1),(R u36 Z1749 36),(R (R Z3259 u123 123) u125 125),(R u1 Z804 1)⟩,⟨(R u6 Z1060 6),(R (R Z2141 u44 44) u58 58),Z3616,(R u6 Z1060 6)⟩,⟨(R (R u90 Z1319 90) u122 122),(R Z2433 u112 112),(R (R Z4028 u56 56) u120 120),(R (R u90 Z1319 90) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
