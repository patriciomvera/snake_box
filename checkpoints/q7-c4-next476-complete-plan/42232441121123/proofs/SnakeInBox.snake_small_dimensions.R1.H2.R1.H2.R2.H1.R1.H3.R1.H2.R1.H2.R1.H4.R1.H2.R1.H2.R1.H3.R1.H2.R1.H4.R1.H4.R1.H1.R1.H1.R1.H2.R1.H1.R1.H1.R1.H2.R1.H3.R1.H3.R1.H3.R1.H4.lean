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
private def s2454559 : Store4 := (node (node (node (node (node (lf 286739) (lf 11584834534455803985946) (lf 1957999) (lf 10201653272)) (node (lf 1543675923) (lf 47833655337027) (lf 210015244501054) (lf 11274764328)) (node (lf 10671579287) (lf 1744981) (lf 3457321) (lf 139654889193596)) (node (lf 4094009381) (lf 1144036915530088606) (lf 3482023) (lf 4094009381))) (node (node (lf 319495) (lf 1564735) (lf 16040911023) (lf 15436144742)) (node (lf 47832446984211) (lf 1477220814650114056) (lf 3195139) (lf 15704342582)) (node (lf 1351717) (lf 122060287959238) (lf 3350935) (lf 1351717)) (node (lf 11879702699) (lf 195720318304292) (lf 3219847) (lf 11879702699))) (node (node (lf 1417361) (lf 69823216672799) (lf 1153052362330144944) (lf 1187898)) (node (lf 1269787) (lf 14027432139) (lf 3260685) (lf 15435874376)) (node (lf 126455515504774) (lf 14899962058) (lf 3195211) (lf 126455515504774)) (node (lf 797232803100295312) (lf 15638257833) (lf 1106053) (lf 797232803100295312))) (node (node (lf 1302663) (lf 97322144410151951708749891) (lf 141303956054201) (lf 16912621692)) (node (lf 12684861589) (lf 16040714443) (lf 3408153) (lf 138552827412566)) (node (lf 58827831877675) (lf 1826911) (lf 3391845) (lf 58827831877675)) (node (lf 3825655849) (lf 130857655943338) (lf 14362386518) (lf 3825655849)))) (node (node (node (lf 13020217476) (lf 1414163272302936090) (lf 69826438324303) (lf 1105974)) (node (lf 10109185061857406386195) (lf 56630687899719) (lf 140203773386943) (lf 119858042454056)) (node (lf 14966579351) (lf 14497259716) (lf 3211569) (lf 14966579351)) (node (lf 15906218155) (lf 6376005665) (lf 3473779) (lf 15906218155))) (node (node (lf 1368199) (lf 8523341883) (lf 131407411994799) (lf 16644104312)) (node (lf 118208171548823) (lf 12175256455500821782594) (lf 3350935) (lf 589882)) (node (lf 11611218085) (lf 136903762043093) (lf 3522881) (lf 11611218085)) (node (lf 12819226795) (lf 1612349146651181126) (lf 3441021) (lf 12819226795))) (node (node (lf 1679493) (lf 4094042145) (lf 1153051262549885104) (lf 14228267092)) (node (lf 50031738707987) (lf 15906513101) (lf 3211535) (lf 17046683720)) (node (lf 26940786663433) (lf 122060489179290) (lf 3359063) (lf 26940786663433)) (node (lf 1351829) (lf 1925227) (lf 10200743941) (lf 1351829))) (node (node (lf 1695903) (lf 111063963566275) (lf 140754200232120) (lf 10200989720)) (node (lf 2214846487) (lf 1712209) (lf 3522841) (lf 136354072559706)) (node (lf 10994736874783114616866) (lf 8523604055) (lf 3359079) (lf 10994736874783114616866)) (node (lf 66524279136297) (lf 7315742765) (lf 15436128358) (lf 66524279136297)))) (node (node (node (lf 303109) (lf 4094124061) (lf 13503516619794991923246) (lf 1105992)) (node (lf 14295441557) (lf 127008023044291) (lf 140203706269886) (lf 138549740404776)) (node (lf 270365) (lf 1761367) (lf 3408183) (lf 270365)) (node (lf 3288719403) (lf 876643) (lf 3375481) (lf 3288719403))) (node (node (lf 79791760533807327459983364) (lf 8523341871) (lf 16040960233) (lf 17046757502)) (node (lf 10330320810210796666888) (lf 129207314768067) (lf 3514795) (lf 15435874362)) (node (lf 30239724216359) (lf 136354006221012) (lf 3342663) (lf 30239724216359)) (node (lf 16040583343) (lf 131407277777095) (lf 3383707) (lf 16040583343))) (node (node (lf 918828892453732484) (lf 1441185969377509408) (lf 3080313) (lf 14630920282)) (node (lf 2214830107) (lf 5302214727) (lf 3326223) (lf 128657088397396)) (node (lf 128105521160359) (lf 745501) (lf 3490135) (lf 128105521160359)) (node (lf 31339772698647) (lf 13355938164705535475786) (lf 1089590) (lf 31339772698647))) (node (node (lf 139273) (lf 5704851525) (lf 208915598770236) (lf 117657945423896)) (node (lf 6375596059) (lf 6107603027) (lf 3277083) (lf 136354877866086)) (node (lf 1417261) (lf 140202699612375) (lf 3506535) (lf 1417261)) (node (lf 8120639513) (lf 13429788191944845393964) (lf 16644087928) (lf 8120639513)))) (node (node (node (lf 1351813) (lf 8389107741) (lf 16040943823) (lf 14362402902)) (node (lf 30238247673875) (lf 44535120453701) (lf 17249050873) (lf 14227767350)) (node (lf 2617548835) (lf 1540278906820018198) (lf 3522871) (lf 2617548835)) (node (lf 7449468971) (lf 6913024067) (lf 3473785) (lf 7449468971))) (node (node (lf 368657) (lf 69823216705591) (lf 17248919785) (lf 11275477032)) (node (lf 10330428900450345582600) (lf 7315497035) (lf 3227913) (lf 17046683706)) (node (lf 56628540203047) (lf 1794139) (lf 3457353) (lf 56628540203047)) (node (lf 3288703017) (lf 127558852591782) (lf 3506559) (lf 3288703017))) (node (node (lf 9961593105864873607174) (lf 5033730115) (lf 25233924152) (lf 15704662122)) (node (lf 499741) (lf 14027448523) (lf 3277077) (lf 119861129461846)) (node (lf 8560118005452542083208) (lf 1024085) (lf 3440993) (lf 8560118005452542083208)) (node (lf 1396146674501730326) (lf 130857723322570) (lf 1089608) (lf 1396146674501730326))) (node (node (lf 1187977) (lf 954875284410613892) (lf 2089087) (lf 136349643374616)) (node (lf 10805829787) (lf 5839151171) (lf 3309861) (lf 138554169589866)) (node (lf 7315234859) (lf 140202699579599) (lf 3342701) (lf 7315234859)) (node (lf 16711622809) (lf 139104127639757) (lf 17046741118) (lf 16711622809))))) (node (node (node (node (lf 9518817198302440767492) (lf 1414164371881812010) (lf 69826438324327) (lf 11274616839)) (node (lf 1812127763) (lf 56629748359235) (lf 1720444884026638398) (lf 11274879016)) (node (lf 12819095707) (lf 5704933397) (lf 3195179) (lf 12819095707)) (node (lf 7315234853) (lf 1144036915261587614) (lf 3359091) (lf 7315234853))) (node (node (lf 581639) (lf 4228341815) (lf 17114718415) (lf 15704342535)) (node (lf 47832447049751) (lf 1477224663142154248) (lf 3219847) (lf 16643981366)) (node (lf 2751766563) (lf 122060287959190) (lf 3375425) (lf 2751766563)) (node (lf 11879702695) (lf 195719646969892) (lf 3375485) (lf 11879702695))) (node (node (lf 1679505) (lf 12819218590) (lf 1071986469257216176) (lf 589841)) (node (lf 32437673631771) (lf 13758980293) (lf 3293453) (lf 15704342600)) (node (lf 1384489) (lf 14899962010) (lf 3375445) (lf 1384489)) (node (lf 1548473) (lf 136904835915945) (lf 1187845) (lf 1548473))) (node (node (lf 1433735) (lf 13356277955) (lf 136904835801273) (lf 17046683665)) (node (lf 846764701413228692) (lf 14966972615) (lf 3424537) (lf 139652339056726)) (node (lf 58827831894059) (lf 6376087639) (lf 3424613) (lf 58827831894059)) (node (lf 3825655833) (lf 1941613) (lf 14630469637) (lf 3825655833)))) (node (node (node (lf 1089541) (lf 1414164371814563866) (lf 69826438324271) (lf 475143)) (node (lf 1220629) (lf 56630687883331) (lf 140754603065566) (lf 126455112319016)) (node (lf 14966841503) (lf 14497259668) (lf 3244337) (lf 14966841503)) (node (lf 15906250925) (lf 663585) (lf 3506547) (lf 15906250925))) (node (node (lf 1630343) (lf 4228309039) (lf 140203773485231) (lf 16912449543)) (node (lf 86871620378758) (lf 120410282221763) (lf 3416479) (lf 14227767354)) (node (lf 1368103) (lf 119311441764505) (lf 3547567) (lf 1368103)) (node (lf 16040452267) (lf 1612349146651181094) (lf 3473789) (lf 16040452267))) (node (node (lf 1417373) (lf 11806195463340117327904) (lf 811091) (lf 14362001425)) (node (lf 10404368998033204142098) (lf 15906480325) (lf 3244303) (lf 117661971955796)) (node (lf 10920724719606218145828) (lf 745557) (lf 3408215) (lf 10920724719606218145828)) (node (lf 12685090965) (lf 61030211084331) (lf 10201636888) (lf 12685090965))) (node (node (lf 1695919) (lf 1613893) (lf 136904768684216) (lf 10201022488)) (node (lf 4228128799) (lf 5436465225) (lf 3162395) (lf 138553095848026)) (node (lf 129204361732267) (lf 6376054815) (lf 3408231) (lf 129204361732267)) (node (lf 66524279136281) (lf 68726792478765) (lf 15704342533) (lf 66524279136281)))) (node (node (node (lf 565253) (lf 8389107771) (lf 13503584176538449985582) (lf 14227767303)) (node (lf 14295474325) (lf 127008023109831) (lf 141304359002361) (lf 139649252048936)) (node (lf 270361) (lf 47834326425623) (lf 3424567) (lf 270361)) (node (lf 4228259887) (lf 811075) (lf 3408249) (lf 4228259887))) (node (node (lf 684626317392527492) (lf 8523341855) (lf 17248936173) (lf 10200743953)) (node (lf 10330428900450345598996) (lf 981897982156300482) (lf 3547567) (lf 15704342586)) (node (lf 56628003282983) (lf 119311374647448) (lf 3375433) (lf 56628003282983)) (node (lf 8781505959783715651750) (lf 130857454854342) (lf 3408255) (lf 8781505959783715651750))) (node (node (lf 253969) (lf 1441184869865881632) (lf 25233924152) (lf 15435874321)) (node (lf 4093878299) (lf 6375989319) (lf 3424531) (lf 136353669906516)) (node (lf 128104447385737) (lf 6107603021) (lf 3539287) (lf 128104447385737)) (node (lf 34638307581975) (lf 13355938164705535475754) (lf 475141) (lf 34638307581975))) (node (node (lf 270353) (lf 5704884293) (lf 17181941996) (lf 119856968712216)) (node (lf 4228112407) (lf 5704933443) (lf 3457315) (lf 138553901154406)) (node (lf 3288703019) (lf 122610245099679) (lf 3539303) (lf 3288703019)) (node (lf 66524279021593) (lf 16980484331) (lf 16912449541) (lf 66524279021593)))) (node (node (node (lf 1613957) (lf 16980091053) (lf 16040943791) (lf 14630469639)) (node (lf 30238650343447) (lf 40136939708425) (lf 141304291885304) (lf 14362001462)) (node (lf 2885984291) (lf 1540282755446259734) (lf 3359035) (lf 2885984291)) (node (lf 4228243495) (lf 6913024035) (lf 3506553) (lf 4228243495))) (node (node (lf 630801) (lf 69823216705583) (lf 17248886993) (lf 442385)) (node (lf 6789122479188201341064) (lf 663629) (lf 3178765) (lf 14227767368)) (node (lf 88858040197222780681601030) (lf 6107521051) (lf 3490121) (lf 88858040197222780681601030)) (node (lf 11215841098488869093392) (lf 1071984270166769830) (lf 3539327) (lf 11215841098488869093392))) (node (node (lf 1302673) (lf 5570601027) (lf 25233924152) (lf 16643981329)) (node (lf 10805813403) (lf 14966989007) (lf 3211543) (lf 126458199326806)) (node (lf 8560118009301034123400) (lf 696349) (lf 3490145) (lf 8560118009301034123400)) (node (lf 11437260579666835849238) (lf 130857723322538) (lf 14227767301) (lf 11437260579666835849238))) (node (node (lf 1319057) (lf 116561924366468) (lf 69826438225983) (lf 138548666662936)) (node (lf 10805829783) (lf 5839151123) (lf 3211559) (lf 139653681234026)) (node (lf 3288703013) (lf 140202699579551) (lf 3285391) (lf 3288703013)) (node (lf 136901614182553) (lf 16980484301) (lf 1187847) (lf 136901614182553))))) (node (node (node (node (lf 1597573) (lf 1414164371881811994) (lf 61030076833871) (lf 11275395112)) (node (lf 5570224147) (lf 47834058006599) (lf 1720444884026638398) (lf 116559507521576)) (node (lf 14966579355) (lf 46734814781461) (lf 3260715) (lf 14966579355)) (node (lf 7315365933) (lf 778321) (lf 3391859) (lf 7315365933))) (node (node (lf 1122439) (lf 4228341807) (lf 17114718383) (lf 15704580202)) (node (lf 84022336846697872777953286) (lf 1477224663142137864) (lf 3227907) (lf 16912449590)) (node (lf 3020234789) (lf 118761685827734) (lf 3408193) (lf 3020234789)) (node (lf 12819243183) (lf 195720318058532) (lf 3391869) (lf 12819243183))) (node (node (lf 1286277) (lf 139650795946142) (lf 1153052362329948336) (lf 1187912)) (node (lf 50031738724379) (lf 15906480331) (lf 3326221) (lf 16643981384)) (node (lf 26940786663461) (lf 122060489179290) (lf 3391829) (lf 26940786663461)) (node (lf 1515669) (lf 16712016041) (lf 1089553) (lf 1515669))) (node (node (lf 1695879) (lf 13624713411) (lf 140754200363224) (lf 17046839422)) (node (lf 1302559) (lf 16040714439) (lf 3473689) (lf 126458467762266)) (node (lf 58827831861283) (lf 8523604059) (lf 3457381) (lf 58827831861283)) (node (lf 8120639543) (lf 8389501035) (lf 14630821978) (lf 8120639543)))) (node (node (node (lf 73733) (lf 1548349) (lf 69826438291535) (lf 1105978)) (node (lf 10182981046450943836164) (lf 56630687948871) (lf 140754603065534) (lf 128654135607336)) (node (lf 270367) (lf 118761551593620) (lf 3309873) (lf 270367)) (node (lf 15906349229) (lf 193520355377184) (lf 3539315) (lf 15906349229))) (node (node (lf 40134926082057) (lf 4228309023) (lf 140203773452495) (lf 16912539772)) (node (lf 117658348609670) (lf 129207314784459) (lf 3449251) (lf 14362001466)) (node (lf 30239321546787) (lf 136903762043033) (lf 3424579) (lf 30239321546787)) (node (lf 12819226791) (lf 1612345298024710182) (lf 3539325) (lf 12819226791))) (node (node (lf 1679517) (lf 1441185969646010416) (lf 24831082578) (lf 14362484822)) (node (lf 10604478619) (lf 1062963875027697860) (lf 3260687) (lf 119860995244116)) (node (lf 10920724719606218145800) (lf 745549) (lf 3424599) (lf 10920724719606218145800)) (node (lf 12684927125) (lf 59930564976683) (lf 11275378728) (lf 12684927125))) (node (node (lf 927837191354318982) (lf 4899512387) (lf 2072701) (lf 10201137176)) (node (lf 6375612447) (lf 114912791199888) (lf 3195163) (lf 139652607492186)) (node (lf 11678351531) (lf 8523604047) (lf 3424615) (lf 11678351531)) (node (lf 3825541145) (lf 8389501005) (lf 15704563818) (lf 3825541145)))) (node (node (node (lf 1122437) (lf 68723570860077) (lf 16040943847) (lf 14228185172)) (node (lf 954848893111279748) (lf 963883583311200390) (lf 17249067261) (lf 475190)) (node (lf 88521290514576) (lf 1540282755446358086) (lf 3473719) (lf 88521290514576)) (node (lf 7449485359) (lf 811043) (lf 3424633) (lf 7449485359))) (node (node (lf 756683911430455428) (lf 34638576148527) (lf 17248936169) (lf 10201735192)) (node (lf 10330428896601853558792) (lf 1053955576194228418) (lf 3383707) (lf 16643981370)) (node (lf 56628540153895) (lf 136354006220952) (lf 3408201) (lf 56628540153895)) (node (lf 1450033) (lf 130857454854310) (lf 3441023) (lf 1450033))) (node (node (lf 385041) (lf 1597507) (lf 25233924152) (lf 15436226662)) (node (lf 270365) (lf 7449731143) (lf 3178773) (lf 138552693194836)) (node (lf 6789194545579406164104) (lf 8389353557) (lf 3391835) (lf 6789194545579406164104)) (node (lf 1396149973103861798) (lf 13355938164155175485482) (lf 1089594) (lf 1396149973103861798))) (node (node (lf 401425) (lf 117111747289283) (lf 17181941948) (lf 126454038577176)) (node (lf 6375596055) (lf 5704933395) (lf 3178789) (lf 139653412798566)) (node (lf 3020251173) (lf 140202699612367) (lf 3391851) (lf 3020251173)) (node (lf 12416524441) (lf 15906726093) (lf 16912523388) (lf 12416524441)))) (node (node (node (lf 73735) (lf 16980091037) (lf 17114718439) (lf 14630838362)) (node (lf 47830836387863) (lf 44535120453641) (lf 3162371) (lf 14630469686)) (node (lf 2886000675) (lf 122610110881991) (lf 3391803) (lf 2886000675)) (node (lf 7449468967) (lf 7181459523) (lf 3539321) (lf 7449468967))) (node (node (lf 9887797121271134814212) (lf 69823216705567) (lf 17248886961) (lf 1187894)) (node (lf 7969822186296669536392) (lf 630853) (lf 3195149) (lf 14362001480)) (node (lf 127005338443943) (lf 12765570287405265141786) (lf 3539273) (lf 127005338443943)) (node (lf 11879702697) (lf 130857387475110) (lf 1105925) (lf 11879702697))) (node (node (lf 1433745) (lf 6644342851) (lf 141303956185305) (lf 16644186232)) (node (lf 10537361557) (lf 13893198023) (lf 3227927) (lf 128657222615126)) (node (lf 8560118009301034107016) (lf 1024077) (lf 3514795) (lf 8560118009301034107016)) (node (lf 1396149973036613654) (lf 1071986469458493610) (lf 14228168788) (lf 1396149973036613654))) (node (node (lf 1450129) (lf 1630279) (lf 210015244632158) (lf 139648178307096)) (node (lf 12819112095) (lf 6107586627) (lf 3227943) (lf 138555109113976)) (node (lf 4094042157) (lf 1144036915530088654) (lf 3309935) (lf 4094042157)) (node (lf 136351858360472) (lf 16980484269) (lf 1187975) (lf 136351858360472))))) (node (node (node (node (lf 1597575) (lf 11584834534455803985946) (lf 61030076833839) (lf 442375)) (node (lf 5570256915) (lf 56630151028807) (lf 141304358756543) (lf 117659019165736)) (node (lf 12819095703) (lf 1531270608053633044) (lf 3309867) (lf 12819095703)) (node (lf 11879686315) (lf 778273) (lf 3424627) (lf 11879686315))) (node (node (lf 1237127) (lf 4228341791) (lf 140203773485287) (lf 16643981319)) (node (lf 84023517438318590189256710) (lf 1663051) (lf 3326211) (lf 17046683702)) (node (lf 10773096719422698307588) (lf 122060220711062) (lf 3440961) (lf 10773096719422698307588)) (node (lf 11745452199) (lf 1892455) (lf 3416479) (lf 11745452199))) (node (node (lf 1417349) (lf 4228259873) (lf 1153052362061512880) (lf 14227767313)) (node (lf 50031738740763) (lf 14027432133) (lf 3162383) (lf 16912449608)) (node (lf 22542605918217) (lf 14698496154) (lf 3473749) (lf 22542605918217)) (node (lf 1548437) (lf 136355080093864) (lf 1187973) (lf 1548437))) (node (node (lf 1433759) (lf 13624729795) (lf 140754200363192) (lf 92369177608216)) (node (lf 2214846491) (lf 16040845519) (lf 3490073) (lf 128657491050586)) (node (lf 10994520702001000833058) (lf 6376054863) (lf 3539301) (lf 10994520702001000833058)) (node (lf 31339772715033) (lf 7315742797) (lf 15435874309) (lf 31339772715033)))) (node (node (node (lf 172037) (lf 4094124077) (lf 69826438291503) (lf 589831)) (node (lf 10182981046451145187332) (lf 98531217821735768159698950) (lf 140754602934462) (lf 136350717116456)) (node (lf 2214830105) (lf 14295793812) (lf 3359031) (lf 2214830105)) (node (lf 1433647) (lf 843875) (lf 3252619) (lf 1433647))) (node (node (lf 79790579942186610048679940) (lf 8523341879) (lf 140203773452463) (lf 17046683655)) (node (lf 1253401) (lf 129207314800843) (lf 3482023) (lf 14630469690)) (node (lf 56627600613411) (lf 136903762026649) (lf 3227975) (lf 56627600613411)) (node (lf 16040452263) (lf 1612349146650951718) (lf 3359103) (lf 16040452263))) (node (node (lf 1679533) (lf 1441185969646010400) (lf 2039929) (lf 14630469649)) (node (lf 1286173) (lf 7449747535) (lf 3293455) (lf 126458065109076)) (node (lf 128104447402149) (lf 1024091) (lf 3473751) (lf 128104447402149)) (node (lf 103366442385556) (lf 61030076801067) (lf 442373) (lf 103366442385556))) (node (node (lf 1187857) (lf 5167980613) (lf 8389500989) (lf 116558433779736)) (node (lf 2080595991) (lf 5839167571) (lf 3244315) (lf 128658296356966)) (node (lf 15704883371) (lf 8523603999) (lf 3457383) (lf 15704883371)) (node (lf 8120639529) (lf 8389500973) (lf 16643981317) (lf 8120639529)))) (node (node (node (lf 1220741) (lf 8389107757) (lf 17114718443) (lf 14362001415)) (node (lf 1237015) (lf 1035941177349128326) (lf 17249067257) (lf 589878)) (node (lf 88521290481808) (lf 1540282755446358038) (lf 3506487) (lf 88521290481808)) (node (lf 3154468903) (lf 7181492323) (lf 3449251) (lf 3154468903))) (node (node (lf 237585) (lf 34638576148511) (lf 17248936113) (lf 11274616849)) (node (lf 10330428900450345598984) (lf 1679437) (lf 3178761) (lf 16912449594)) (node (lf 56628540137507) (lf 136354006204568) (lf 3424585) (lf 56628540137507)) (node (lf 3288719401) (lf 1071984270166769830) (lf 3473791) (lf 3288719401))) (node (node (lf 647185) (lf 4765294659) (lf 25233924152) (lf 15704342545)) (node (lf 237589) (lf 7449862223) (lf 3227925) (lf 139652204838996)) (node (lf 8560081976655523119240) (lf 696397) (lf 3318163) (lf 8560081976655523119240)) (node (lf 1396149973103861782) (lf 131407546245323) (lf 589829) (lf 1396149973103861782))) (node (node (lf 663569) (lf 112163408068740) (lf 16980476092) (lf 128653061865496)) (node (lf 6375858207) (lf 6107619411) (lf 3227941) (lf 136355146301546)) (node (lf 4094009387) (lf 140202699612319) (lf 3309933) (lf 4094009387)) (node (lf 16711622825) (lf 15906726061) (lf 17046683653) (lf 16711622825)))) (node (node (node (lf 188423) (lf 138551150084252) (lf 16040911055) (lf 15435874311)) (node (lf 47832447000599) (lf 1477224663142154308) (lf 3187075) (lf 15435874358)) (node (lf 10699552938607316860963) (lf 122610110881943) (lf 3522875) (lf 10699552938607316860963)) (node (lf 7449600047) (lf 195720318304324) (lf 3187075) (lf 7449600047))) (node (node (lf 1286289) (lf 69823216672815) (lf 1153052362330144976) (lf 475153)) (node (lf 7969822190145161560200) (lf 893005) (lf 3244301) (lf 14630469704)) (node (lf 95668787273862) (lf 122610245001371) (lf 3162443) (lf 95668787273862)) (node (lf 11879686313) (lf 16712016103) (lf 1089543) (lf 11879686313))) (node (node (lf 1695889) (lf 6644359235) (lf 141303956185273) (lf 16912449553)) (node (lf 12684861595) (lf 14966972619) (lf 3375385) (lf 136353804124246)) (node (lf 1400875) (lf 1024029) (lf 3375461) (lf 1400875)) (node (lf 1515577) (lf 129758144315562) (lf 14362001413) (lf 1515577))) (node (node (lf 1712273) (lf 43435608825923) (lf 210015244632126) (lf 11274731560)) (node (lf 14966595743) (lf 6107586579) (lf 3424553) (lf 139654620758136)) (node (lf 7315267629) (lf 1004422578034032798) (lf 3342703) (lf 7315267629)) (node (lf 33539064422427) (lf 1135037413930401964) (lf 10200743943) (lf 33539064422427))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1162381c1ef0cfd 0x244186445983ca 0x1c1e13283d88e0b 0x114c2c185b10b21) (w 0x12b42d44709889a 0x1c3626480588e17 0x16425085a10991 0x4dc09c870f8006)) (q (w 0x1c4e11c847e8e23 0xabc38ac3750681 0x12d42c884508e2f 0x143a38dc5490e33) (w 0x1c7e2c8871d8b62 0xf424e859f0975 0x127400147218006 0xf425184bc8e47))) (q (q (w 0x752264c4c90e4b 0x27c0eb4727826a 0x1cae25785648e53 0x1454396c5810add) (w 0x28c05087108e5f 0x15842d385928e63 0x1cd624a848a8e67 0x122a39bc2c508e5)) (q (w 0x6c40364739892e 0xe441f283d08e77 0x1cf620a83e087a3 0xc8a172c2e50e75) (w 0xe3c1d0473b8652 0x1d0613883a28e7f 0x14123a1c5b10ad1 0x111a282c4f10af6)))) (q (q (q (w 0x163c2974745883a 0x1d1e2cb85b48a5f 0xb5c1d447498a9a 0x14ea3a5c28d062a) (w 0x163c27e453b8962 0x1d361c783a289fb 0xc9a3a7c2870751 0x1d0c2c8475186e2)) (q (w 0x16ba3aac3a90ea7 0x1d662c887578b62 0x11aa3adc45b08fe 0x169c2a2475d83ee) (w 0x15942c085468ebf 0x9f41924761860e 0x1d963ac84548ec7 0x11fa3b3c371091d))) (q (q (w 0xdcc19347698b5e 0x1db61b083228ed7 0x12023b7c3650901 0xca4234477186c2) (w 0x1dd62d385a48ee7 0x107424647778b26 0x140625785008ef3 0x4c00782ef060d)) (q (w 0x12d42d784808ef7 0x11543ac84808efb 0x13b62d084ec8eff 0x1e0624082d708fd) (w 0x149c256859508a5 0x16542cb85268f07 0x1e1e2cf84ea8f0b 0x148a3c4c4ad0b29))))) (q (q (q (q (w 0x11fa3c5c50f0b62 0x157427347478e8e 0x115405c859b0f1b 0xff61fe80508f1f) (w 0x11523c8c5a70ac1 0x1e4e27384b10b36 0x1b23cac3bf08c9 0x343c74797835a)) (q (w 0x1c642d7478f801e 0x1e3a3ccc47f0e33 0x122a3c7c11303e2 0x1e6e1bc842d885a) (w 0xeb23cec3690901 0xe3c1d4479f871e 0x1e8e04f85ce8f43 0x1d321fec3fb07f9))) (q (q (w 0x1d023a6c0130022 0x1d5c2af47618ec2 0x13fe2cb84fe8f4b 0x2e23d3c40d08f9) (w 0x1dc419147a98226 0x2e426f84b50b5e 0x25c007800d0226 0x125c2fb47718bbe)) (q (w 0x12642f947718ee2 0x1dc419485db06b2 0x8bc2e747718bbe 0x178a3b8c7710f57) (w 0x176a3d6c371069e 0x17cc3d6873b06b2 0x25c3b885f70926 0x98c14b47718bbe)))) (q (q (q (w 0x14e415085d68f5b 0xc9413e8013001a 0x12bc27287a88f5f 0x1ebe007800d0f5e) (w 0xd6410684750be5 0x138c2568527049e 0x3c00681130172 0x1ebc2ef47b18bb6)) (q (w 0x1d9c2f147af812e 0xca43d847678696 0x1eac3b385f68f63 0xca42ed87b10442) (w 0x1d9e2ef87710f5e 0x179a3b8c1e30b9d 0x1dc43b347ab8e9a 0x12a426847678f46))) (q (q (w 0x1e3c2f744a980b2 0xf2c10344d18ece 0x1dc614483a88ecf 0x12bc2db478f872e) (w 0xc2a2b2c56508fe 0x1d0c2af47a38122 0x15262d885488f5f 0xc522a6c5970a99)) (q (w 0xa241b4879d0e92 0x1ece11784808f63 0x105c39c47b586d2 0x1ee6196846a8f6f) (w 0x119a3ddc7570b45 0x7e423447bd83f2 0x1f06117847e8f7f 0x1e723e1c3e50bd5)))))) (q (q (q (q (q (w 0x107c1d947c58472 0x1f262c085388f8f 0x11423e5c7190901 0x15143e6c4ab0b26) (w 0x1ccc22847cf860e 0x1b8c19486d68fa3 0x1fc1ff84488fa7 0x4fa3eac0410086)) (q (w 0xa441d983b90842 0xa4e14987c68faf 0x1f1e13282c304f1 0x32a29fc59f0a7d) (w 0x146c102844d010e 0x155c2be40878b06 0x146e02c8411099e 0x1c8a2bec2890629))) (q (q (w 0x9c41cf4723893e 0x1f6e25d803c8fb3 0x1fc03e84950e89 0x1f7608980b28e8b) (w 0x1f7e20084950919 0xf143f0c1f702b9 0x2da3f1c07d00f2 0x25c19347e58226)) (q (w 0x44c1c680b706c2 0xa6c326832b0c6a 0xea413e82890532 0x17402d82428533) (w 0x100c3ef86648537 0x100422283ff0536 0x1f402180410532 0x164425a856900fe)))) (q (q (q (w 0x139c2ca84ad0ab2 0x197422b859b0962 0x191413886490fc6 0xa6e32c83910242) (w 0xa6c3efc1e50c79 0xe441cf87e30cba 0xa6e2b081210cb2 0xf8c1f284730cc1)) (q (w 0x190214dc6590536 0xf943f3c4710426 0x100c33284950cc2 0x164425a85690756) (w 0x4ac22e865d08a2 0x1f403c815502ba 0x9423f4c5a50722 0x1640dd810d045a))) (q (q (w 0x127c25184c70a12 0x12ec25e8407080a 0x85c324803d0532 0xe7c3ec82bd0432) (w 0x170c03783e508e2 0x16942b083910bf6 0x12d42b481df0286 0x12b42ac85270b22)) (q (w 0x166c25884e70b2a 0x18f4230865d08a2 0x128e20187c08533 0x125433082990c89) (w 0x16bc31e84a30cca 0x19742288591096a 0xa6632c87e908c2 0xf541e982b90551))))) (q (q (q (q (w 0x48414c829a8573 0x43c26a808c8533 0x94a087c0b7093e 0x110a14dc18102f6) (w 0x10420e874507fe 0x12f603f807d0086 0x4ac26ac22f03a9 0x1fa625e86650e8b)) (q (w 0x1fa23f5c09f0631 0x116c2c884b50a1e 0x55c0ae81df0c7a 0x195403e80790782) (w 0x9323f4c1210532 0x1623f6c18102f6 0x168425044c98992 0x13ee00184fb0943))) (q (q (w 0xca432282710c91 0x19741e187e08fdf 0x1e414c86550fd2 0x11ca14cc12100fa) (w 0x1fa633087e18932 0x127c25d803d06be 0x1bc17d8003093a 0x11323f8c5fb0b86)) (q (w 0xc3a3f9c6590722 0xffc24c8475038e 0x10c02087f30fe2 0x9bc13686490c9a) (w 0x48c092858504e2 0x1fbc13582990c72 0xf9423847f18c8a 0xf8c1f287e88fe7)))) (q (q (q (w 0x16c426f47e9873e 0x126423345b18a1e 0x1fc43f447f5877e 0x1fa62b086590722) (w 0xe441f38273073d 0x100c117876884e7 0xed433284b50caa 0x10cc21c84950b22)) (q (w 0x18f409f847708b6 0x196402e85fd08ea 0x88c293824e8ed3 0x116c2ca863d095a) (w 0x83432087f18226 0x1fa432e81f30ed2 0x75a3b4c2990c72 0x88c3fbc4570e3e))) (q (q (w 0x25c31e864103d2 0x1fe603d80790176 0xd6c17982f50e41 0x9cc3fc808b060e) (w 0xcac322864904e2 0x170c03787690c6a 0x15842a286590bf6 0x1fa432e8123024a)) (q (w 0x19222a2c2990c72 0x1da619586450fb2 0xa3fcc3590c91 0x127405a863d0132) (w 0xc3c24f84e70116 0xf42cd84bb0962 0x9bc136835f08b6 0x7cc3fc8645005a))))))) (q (q (q (q (q (q (w 0xe7c13587690c6a 0x1bc2a2866107ca 0x19641c885fb0b86 0x197409181250ac2) (w 0x151614c86390fd2 0x116a3fdc1350759 0x9ac18747fd83be 0x19340fe85448fff)) (q (w 0x19820fec7e90532 0xdbc043480186b2 0x190433282230f66 0x127c106849509d6) (w 0xf425d847708e6 0x12d42d7834b06b6 0xf9c3fe86610b22 0x192431e83e307ca))) (q (q (w 0x15140fe832b0ed2 0xe442e1806f0c9a 0x197409285610cb2 0x21e14c86390fd2) (w 0x19241c882ef0899 0x7f604385850cb2 0x17f404880ad0175 0x127e03d807900b6)) (q (w 0x1fc225dc2230c79 0x1fa432e864103de 0xc440fe849f0c6a 0x83414c8639010e) (w 0x151611181d689d7 0x1fc631e8769813e 0x27c0ec81470169 0x13ac0e7808b0c7a)))) (q (q (q (w 0x12d4258850f09ce 0x7cc22b85910b36 0x18e4090849f0c6a 0x197404383110532) (w 0x1f7224fc1fd0fd2 0x125424744eb83be 0x1ff617c87228fbb 0x200e13682810541)) (q (w 0xf9c402c26f073d 0x51c087849c900f 0x27c0ec800309d6 0x113431e82f905f6) (w 0x19641c885fb0b86 0x7f418081230b0a 0x139c2c884b50a1e 0x77c22b859b0962))) (q (q (w 0x21c14c8639093e 0xa82087c7e90cba 0x75418981470ffe 0x1134320822303ae) (w 0x18d4048863d0c8a 0x161432c8391021e 0x164425a850f03fa 0x115c2cc84af0a72)) (q (w 0xa6431c849f03be 0x21e3f4865d010e 0x21a087c4030755 0x1c2c2b141fd8f9a) (w 0x1e41e2815c8533 0xa643f9431380fa 0xee224fc39f093b 0x1fbc32282a104fa))))) (q (q (q (q (w 0x51c09a864d0caa 0x75c0ea809f0256 0x18f431a86410446 0x118c0fb81f90c72) (w 0x12ac29a851103be 0x12be0fe865d010e 0x2ec12581130c69 0x75c0ea8097028a)) (q (w 0x83431e81e10446 0x48403d8079039e 0xb40f680b8828b 0xcb432286350226) (w 0x19340f687f08497 0x19040a2808b0496 0x160c22644b18c72 0xc1c2a184e7896a))) (q (q (w 0x192432282ef04e2 0x19342588635065e 0x19040a2808b0496 0xe4409083130c72) (w 0x14940fe865d095e 0x21c25584e10a22 0xda423e40878cb2 0x7f62008665028b)) (q (w 0x16a425685630741 0xe4433083e50fe6 0xea2125c0870cb2 0x72c23343138806) (w 0x18e409a863c895f 0x12c614483ad078a 0x191425883bf0ca9 0xe842af84b50ad2)))) (q (q (q (w 0x21c32c8391095e 0x12be106824b0932 0x1f82258c4b30a51 0x83412584af07c6) (w 0x193419480948497 0x2bc01f85c70496 0x92e0f88456812b 0xe842b084ab0b26)) (q (w 0x197404386590722 0x125423944ab812a 0x12ce089824e895f 0x143e0f884eb8452) (w 0x149c28784af0cc9 0x19041258595095a 0x12ac1f183e50cc2 0x196410680950cba))) (q (q (w 0x12ae114876e812b 0xf8c1f284770cc1 0xe82287c0950cb2 0x143c04386590722) (w 0x126432e45298fa2 0x15941d045298a52 0x25429484748a6b 0x14a63e883a0812b)) (q (w 0x19522a1c6590722 0x11141df84010ee2 0xe4403f807d0faa 0x10c02083ff0cb2) (w 0x110c24b81fc8ac3 0x1914326856108ba 0x16bc1ac86490652 0xe842af84b50ad2)))))) (q (q (q (q (q (w 0x1041ff807f00fa 0xe4404386610086 0x7dc23341fd8cb2 0x150c0fe865c8ac3) (w 0x256043850f012a 0x1d020fec20d08ed 0xe44322850f8fa2 0x25431a80910c92)) (q (w 0x150e32e8659010e 0x191417782710ec1 0x19242a1832d0c9a 0x22c04a86350122) (w 0x25604386590722 0x11122a1c4010751 0x1fc03e841707e6 0x15a604f83168acb))) (q (q (w 0x16122c1c5490b21 0x145a2cac54b0b4e 0xeaa385c5510aba 0x1eca3b0c38f026e) (w 0x15b225ac4b50b5e 0x1f362da85af8b2e 0x16d4289c5970a25 0x1fa609a83aa8fab)) (q (w 0x12d622884b50b21 0x11f23f7c3e3073d 0x12b62b684ad0b6a 0x12643f8c3bf088d) (w 0x1efa3ffc07f00fa 0x24405f4809865a 0x150e13e85429017 0x1fea3b1c0970ec5)))) (q (q (q (w 0x105c222480d871e 0xcbc405480f8cb2 0x202e03d807903f2 0x16c2fe80910155) (w 0x156e2ae855a9023 0xea2409c4010889 0x11422b7c5810ade 0x132c02c47558eaa)) (q (w 0x75c39881d48997 0x74e0e983ae902b 0x15a4117870b03ad 0x1e8240bc09f03c6) (w 0x8a423f47a18512 0x160429c82a09033 0x11141f986588a73 0x1fc03e84010806))) (q (q (w 0x2076396854e9037 0x33240fc4270915 0x1d6a410c05b007e 0x14623adc22f03ca) (w 0x165c29b45198a56 0x93c3c581d68a6f 0x15be2b785b69047 0x158a271c59709c5)) (q (w 0x17f400445638b2e 0x124c24545fd8b8e 0x5c00d830e904b 0x11342ca8314904f) (w 0x5c07083fc9053 0xea43d7839e9057 0x20b613282b48f5f 0x15a2263c59f098d))))) (q (q (q (q (w 0xd1a2cac44d0b2a 0xe44377459f81be 0x18a4036482f871e 0x20ce194830a9063) (w 0x20d600b801b0619 0xd0a3cbc0290f2d 0xf142b048378206 0x16162c2844c8ac3)) (q (w 0x78441cc22303a9 0xb2616482ec9077 0x15b241ec2130d65 0x160c18d47478e8e) (w 0x14241fc28908a2 0xd040c680df0e6e 0x812420c4750686 0x15b41d548438472))) (q (q (w 0xf8c1ed456d8b2e 0x211e1c783aa908b 0x1b32424c44b0631 0x21241d4484b85ee) (w 0x213626f80b69093 0x56a427c3710921 0x11f2428c1b50256 0x109c24848538806)) (q (w 0x169c2d2847090ab 0x215e3dd84708b4b 0x1b32250c4a10005 0x155c2614859869e) (w 0xdbc24044c3807a 0x75242ec24110b7 0x212242fc19f033a 0x131c02c48498512)))) (q (q (q (w 0xfd41fb8050898f 0x16962d2859287eb 0x11522bac5a70ae9 0xabc1a045a58b4a) (w 0x218e1b2877e90c3 0x20b23e3c01b0f8d 0x6c13d482d8586 0x9de00d827684f7)) (q (w 0x50213cc01b04f1 0x1ec08a41418052 0x2b601380ac822b 0x2aa09fc029027d) (w 0xac17240ab804e 0xce012803285cb 0x70208bc07b022d 0x1fc17641c180fa))) (q (q (w 0xd6012803485db 0xa5214bc02b052d 0x12542b242958056 0x1eb601587ac8acb) (w 0x23a164c07f0591 0x34017408f801e 0xc60068030805f 0x4ea147c023051d)) (q (w 0x7c052413b8042 0x49e0088126814b 0x6ea046c00f0119 0x7c05341bb80ea) (w 0x1c460108710814f 0x1f5a398c01f0e61 0xe3c3d747d7800e 0x129625280028f5f)))))))) (q (q (q (q (q (q (q (w 0xf2001c4a70005 0x12fc01e44a78982 0xf6262803c897f 0x162260c4cd00b1) (w 0x134c0444059899e 0x47e279811e8113 0x1132130c52d04c1 0x161c22644c58b12)) (q (w 0x133e2c5844c899b 0x47a226c58d0899 0x15742a8411f8b02 0x13a629584e889a7) (w 0x1472279c52b0a3d 0x169c2aa451d8b4e 0x14ae2d385848a3f 0x982044c5970111))) (q (q (w 0x165c26642618b2e 0x140e2d08502899b 0x12e2296c5a10a81 0x163c26b44b98b1e) (w 0x13762c784dc89af 0x129227bc58f09ed 0x15ec25344a58b1e 0x13062bd84c0894f)) (q (w 0xa02cc55700b1 0x148401e40038a42 0x9e0138008807b 0x22032c0650011) (w 0x9400445218b7a 0xa60148008804b 0x22015c02b0011 0x18c004406180c2)))) (q (q (q (w 0x150630e800880c7 0x222a8c60d0011 0x188400445558c0a 0x157630080088aaf) (w 0x222bdc6110011 0x18c400445818c4a 0x161e31480088b0b 0x222c4c62d0011)) (q (w 0x1854004458b8c12 0x2630c80088b1b 0x1b2003c00700d9 0x74017406d8b82) (w 0xc600e8030805f 0xc2017c071005d 0x54019403180e2 0xd600a80348067))) (q (q (w 0x92290c00b0a41 0x171c0364025802a 0x15062f2854080db 0x15522a8c5d50aa1) (w 0x17a42ab45558b9a 0x15762e5855c8aaf 0x16022bdc5d90af5 0x17e42c245818bda)) (q (w 0x161e2f885868b0b 0x162a2c4c5f50b11 0x17742c6458b8ba2 0x262f080088b1b) (w 0xf822c7c1250e7d 0xc220c4c3d90312 0x165e15882ad04ee 0x168601580290779))))) (q (q (q (q (w 0x169e00c8017039d 0x15022dec04d0199 0x78433445c1869e 0x78c33345e583da) (w 0x14522f8c5e50cfe 0x48c0b281d9023e 0xd208fc391025a 0x424056403580f2)) (q (w 0x10d421c83d88beb 0xe04034837c8c03 0x1bd440686a686fb 0x8e424043818d26) (w 0x18261c8839e8c0b 0x1fca306c7b30d29 0xf941cf46118426 0x4140664615905e))) (q (q (w 0x18761f286fa8c33 0x1834310c2290901 0x43e1cb810e8c1b 0x189601580270649) (w 0x6261f0818902d9 0x1bb2314c3f507b1 0xf94350462d869e 0x203604f831a8c63)) (q (w 0x160422c87770fe5 0x8122c0c5870b16 0x9323bbc6b30446 0x219e11188658426) (w 0x14aa434c34f0dd1 0x14c2435c593071e 0x14ac2d940038006 0x132a436c6050a63)))) (q (q (q (w 0x1c2a044dd89ba 0x1cc1c646518ca2 0x88c353486f80ee 0x21ce064872090e3) (w 0x132243ac3bf08cd 0x75a43bc23d0476 0x12c42dd48798472 0x21f629f87da90f7)) (q (w 0x1c3a43fc135021d 0x14aa440c133025e 0x187c264488385fa 0xca423248858ca6) (w 0x222612b828e910f 0xf61f8803d0af1 0x1cea2bcc2ff0949 0x1c8a445c361012e))) (q (q (w 0x1c92446c2f305ea 0x16ea447c35b06ae 0x10541d9489189e6 0x144132859e9127) (w 0x209c18782cb04ee 0x18641a3459f831a 0x3840288737112b 0x63441388410b3e)) (q (w 0x20b20c6c47508e6 0xb4152459f85be 0x210600380288e6f 0x133244bc2ef062d) (w 0x1b721cec2f3073a 0x14140b448998722 0x137405345058196 0x1c32053c1d710be)))))) (q (q (q (q (q (w 0x97429544dd911e 0x226e060834284bb 0x1b8a44ec3910ded 0x25c3b6489f85de) (w 0xbcc17a84a08edb 0x228e1b488969143 0xa82452c38f0e81 0xb5418a48a784e2)) (q (w 0xf3e1e781689153 0xc5a455c4f10195 0x822456c2fb0106 0x134405a48af823a) (w 0x19c2007c00f001a 0x1bc205ac329065e 0x21405244d18806 0x812052c31b062a))) (q (q (w 0xd9c38648b18a3a 0xa1415148b381ee 0x64c0a6428585d6 0x3bc04180ca916b) (w 0x21661ac885881df 0xbb2259c2130965 0xfbc23848b78582 0x8a425948b9842a)) (q (w 0x22f61f7858e9177 0x80a45fc0ef1085 0x5e610a847102f2 0x7520afc15f07b5) (w 0x1c7e09a84530e3e 0xb415188890549 0x230608283469113 0x812461c02d0541)))) (q (q (q (w 0x23041a048c581de 0x231e17783149183 0x14ca464c2f70a55 0xbe418a48cb8a92) (w 0xa1c2b787a6919b 0xcac1854287881a 0x233e045830e8adf 0x12fa466c2811199)) (q (w 0xb0c13b44b98972 0xeaa469c26511a3 0x942097c39b025e 0x1f6a46ac1ed0226) (w 0x22ea46bc35f06ba 0xefc23548d983da 0xea4225831491b7 0xc625b803091bb))) (q (q (w 0x237e011801f0631 0x1312470c39109cd 0xbbc34248e38e56 0x13ce27985ac91cb) (w 0x154a473c78701dd 0x5a2474c0b709d2 0x1eb20b4c11b02ea 0xed2475c32505c6)) (q (w 0x1c01348ed882a 0xbe4140831891df 0x75c0cd81d88503 0xb4c07b870c91e3) (w 0x23d608080aa91e7 0xe6404c809b0e21 0x1c7427381d703aa 0x23e6194832091ef))))) (q (q (q (q (w 0x13e626184f9024d 0x131a471c8e3073d 0x23ee0eb88f1045a 0x59e0cb811d02cd) (w 0x14420cbc09f0cf9 0x87402848fd8a56 0xa34387421b8436 0x91c0ed48ff8516)) (q (w 0x13a428c814d016e 0x1fac2a785530a02 0x4d404f8289005a 0x207640e83ac848f) (w 0x12c1ff49018632 0x2842524903809a 0x241609a839903b2 0x2ea483c3690c19))) (q (q (w 0x6c4121810701fa 0x452484c825091e 0x243605d890b81fe 0x54484832d0bea) (w 0x24262498469002e 0x44c0f1809f1045 0xc9c1d882969047 0x1a408388230012)) (q (w 0x209424781b10486 0x8342498467000a 0x17442d385d50446 0x15041a585dc8763) (w 0x208e00283710652 0xbdc2c6818d0a81 0x145c2698569112e 0x171c002809f03ae)))) (q (q (q (w 0x6344118008831b 0x88c0f183b106c2 0x17542e8800508d2 0xca441a418d8926) (w 0x24240c6855c8763 0x11d402280050386 0xb7c1a3418d8926 0x3e448583428b8f)) (q (w 0xd2c2a040f9822a 0x225c04b80bb01f2 0x7e430685b50a9a 0x11400b8015000a) (w 0xbbc1b488170b96 0x178441385dd0ba2 0x162207cc18d0bf2 0x1407c818d86b2))) (q (q (w 0x220207cc8270bba 0x123240bc3ad013a 0xfcc1ec4823884e 0xe4c1ca8722904b) (w 0x2f40548114906b 0x11400b8015017e 0x1424c818c822b 0x3e41d885dd08ca)) (q (w 0x6d4174881288cb 0x53415283ab07c6 0x14043e4872d073e 0x75428885150f22) (w 0x9c4409c38f026a 0x17642ab8909805a 0x1774232845f077e 0x15740ef80f90762))))))) (q (q (q (q (q (q (w 0x140fb855503f2 0x117e2e885d50446 0xecc1dc8421027d 0x107438985f888cb) (w 0x68c0e0490f8802 0x1d5c4878447076a 0x119413e82a10a66 0x204c2f4829305da)) (q (w 0x88c0ef80470092 0xb423085d10baa 0x7dc2aa81f90aba 0x17742318271000a) (w 0x3e422f85d90762 0x117e27a81268527 0x79c4844461911a 0x17642aa85570aba))) (q (q (w 0x11a42b083bf065a 0xec42ee800508ce 0xec614985d101f2 0x11c0228499043d) (w 0x108c1bd806c808f 0x17e4246848f084a 0x11c1d882210472 0x17542e882930b4e)) (q (w 0x16542ae404781f2 0x17842a080bb05ee 0xddc07f8109072e 0x155c03685ed06f6) (w 0x1094211841706c2 0x17e4246848f083a 0x5c00a82210472 0x3e62e885d5000a)))) (q (q (q (w 0x161c04f81eb0fed 0x172a07fc005008e 0x542fa80ff121a 0x3e42e88045002e) (w 0x32447f40ff8bc2 0x81418c816502c6 0x145c28e84d30406 0xbdc04f81d70a22)) (q (w 0x2ec2a081e50aba 0x3f408381030692 0x1b42f682b501ca 0x109421184170aae) (w 0x3fc247848b083a 0x5400580490bc2 0x17542e285bf002e 0x161c2e885a7041a))) (q (q (w 0x12607c8005008e 0x41c064c297064d 0x1074212842300da 0x124002848f0916) (w 0x149c3c4824a81fb 0x161c07fc113049e 0x4520f5c005008e 0x7ac2e580bb063e)) (q (w 0x12407e890b03ca 0x8340228017002a 0x11c2c385d10b4e 0x1742022c0f9000a) (w 0x140238587096a 0x13b41a980ee8093 0x3440b9870d0e4a 0x93c12680f10332))))) (q (q (q (q (w 0x80c23f878103ae 0x1d5c38e84b11086 0x164c2c8859d0a3a 0x17142df800b08aa) (w 0x14023858703ca 0x17e402488270bba 0x174410680f9008a 0x161a022c5a70baa)) (q (w 0x126002804708aa 0x1502068c2f70e11 0xdec1bb85e11192 0x28447f40f1800a) (w 0x1d8409c81d70bc2 0x88408385d1064e 0xea413e80f1091e 0x1644396871d0756))) (q (q (w 0x39422985930b32 0x155c03685ed072e 0x10742128423082e 0x161c2e285bf0016) (w 0x1140ef8005008e 0x20642a840e58802 0x17e420085910eae 0x161c229800501ca)) (q (w 0x1140ef8005008e 0x1140ef804881cb 0x4ac26a85d08093 0x44c2ae40f183be) (w 0x6d412881f5000a 0x75409a85cd02ae 0x77c00a8019045e 0xed42ab859d0962)))) (q (q (q (w 0x1242c8871d01e2 0x162c00280e5008a 0x228447b40f1800a 0x7d42ab855d026e) (w 0x16fc002800b0782 0x238207cc1df0b8a 0x4d409684111142 0x1400580f90aaa)) (q (w 0x1c7442f81d50b7e 0xc3c2c640f983be 0x1c34254857f01f2 0x1c4c3c080f510be) (w 0x8bc0eb85d50c1a 0x6c00b80f10ba2 0x1c743ab85c50b7e 0x77c00280490b22))) (q (q (w 0x70c23a4017808a 0x17042c4401b808a 0x21142c04049800a 0x6a42ea82130b4a) (w 0x161c024837500da 0x122c08581df008e 0x162402280e5091a 0x5c2fc80050036)) (q (w 0xd64413858c802f 0x1424a8589000a 0x217c23f401b802e 0x7942c54045847e) (w 0x12600280470b0e 0x11fc3c0885f0e19 0x16fc00584a110ba 0x164438e87570b8a)))))) (q (q (q (q (q (w 0x11c2c3804908aa 0x17e400285d1045e 0xe4c273400b8036 0x12422a859105e6) (w 0x177400280470b0e 0x10dc1da406d904e 0x17342f483c102ae 0x5400c812d026e)) (q (w 0x164438e81d50256 0x124023858708aa 0x5c00285d1045e 0x15ea00ac01b0bf2) (w 0xbd4040830704e2 0x75c03680150016 0x209c2ee85d1045e 0x164c2c8875f0e3a))) (q (q (w 0x6c2fc804908aa 0x1600280470b0e 0x93a005c21308e1 0x5e06c801581aa) (w 0x164200cc23d10b5 0x28c18b401b89ce 0x12628c81d8808f 0x1692036c2590551)) (q (w 0xaec14f40e587ca 0x26c0eb40f184de 0x3d424040f98482 0x131a07ac24103ae) (w 0xd8c2b440fd8812 0x3ee07d80ac822b 0x55e22a8785049d 0xba0ccc2d30751)))) (q (q (q (w 0x16d43da41c38972 0x87e24c879483d7 0x123a11ec7750a49 0x1202120c491086a) (w 0xc62076c0eb01da 0x10641ec424b85de 0x8cc2644259855e 0xaa6201847e8527)) (q (w 0x11442c887570edd 0x6e4092814a855f 0xbdc1b183148297 0xfbc10b84708577) (w 0x2ce04f80b2863f 0x1cfc2c781230e41 0xc6416983168247 0xd4e20a83b68633))) (q (q (w 0x3321d8c4270779 0x7c407f43b781be 0x14194862481ff 0x6e00d84508823) (w 0xb2c13b44378722 0x14600280508597 0xfd21fec00507f9 0x142d043f5800a)) (q (w 0xae002802a88c7 0xa2250c0050c49 0x140324029800a 0x9e002802680cb) (w 0x18a2030c00500c1 0x1403144b5800a 0x12e6002884080c7 0x86a27ac00511dd))))) (q (q (q (q (w 0x1c9c36d4005800a 0x4d404f86748437 0x160610d81d503ae 0x157631a80070ab9) (w 0xe922c7c5c70685 0x4fa009c0130022 0xecc1de83a58782 0x1656231818904ce)) (q (w 0x168635b88390d49 0x1e0407681950e19 0xe1c0ab45a788fe 0x18f4003858a8b7f) (w 0x17061f688048b17 0xf0409ec13d0769 0xbf617e85788b8b 0x23722bcc3290611))) (q (q (w 0x205a2e3c7430a92 0x103422582f905f6 0x15242e383150636 0xf0c3ae42f98e86) (w 0x12a6254857e8b97 0x1a522bfc70711a1 0x105c32c45cd8426 0xf8c1f2880e8ba3)) (q (w 0x20022eac07f00fa 0x8f412745d98932 0x17861b484ac8bbb 0xe822f4c0910669) (w 0x1ccc1d145ed87ca 0x5fc12643a388a2 0x17e61f184ae8beb 0x1ca2312c2b10681)))) (q (q (q (w 0x85c1264629845e 0x1c2641083428e0f 0x1c86118840f08fd 0x14ca399c2d71151) (w 0x1fc23b0c28905f2 0x1e1603f807d083a 0x20323f8c1e503b5 0x1c2e1b487290e16)) (q (w 0x9dc13188110649 0x10c2bc83291066 0x7ae2a681ea8fef 0x1582400c7c10c79) (w 0x17663fb86490bb2 0x7dc44980950175 0x18d413e80970eba 0xbbc2b48315062e))) (q (q (w 0x15341e2807b00f2 0x18d40f18728862f 0x1c2432847f79016 0x16c02f836106ca) (w 0xc5c324480580ba 0x5042ec864d0fee 0x144c40281f702b6 0x1f403c805d0b6a)) (q (w 0xc5e1e2863d045e 0x11fa2ecc3f308e5 0xc5e31e822f062e 0x7943fbc7651001) (w 0xc5e31e83170cba 0x1d161e087450769 0x1eca400c267052d 0xac42fe480586ca))))))))) (q (q (q (q (q (q (q (q (w 0x19441f9880f87b2 0x17402f863d100a 0x8643ed481180b6 0x1ecc26385bf042e) (w 0x204433085c110ba 0x103c20186590c8a 0x1d1432a838f081a 0x8bc2fd806f0b86)) (q (w 0x1d5c38e85930f22 0x10040f284530b22 0x5023a2c63d062e 0xffc0fb815b0b2a) (w 0xf1422384430932 0xc5c20087450cba 0x1e402e80410086 0xd020adc07f00fa))) (q (q (w 0x17f401f82b1112a 0xe3c09a856c807f 0x105423f86550b6a 0xd8438443178802) (w 0xfc328456d8f66 0x16c02e805f069e 0x1984020804307fe 0x8bc18b880e807f)) (q (w 0x19440ad8639007e 0x17c31e8661069e 0x126a021c05b00ba 0x110c2228655077e) (w 0x1fc03e84010806 0x1dd43f343ff88f2 0xffc23f85b30e13 0x18f411780430cb2)))) (q (q (q (w 0x1352021c03f0cc2 0x200419043ff8a26 0x194432683610682 0x16d440287b50f66) (w 0xefc32a813507fe 0x110c222849b08ba 0x10c1f28659062e 0x16c02f8661007e)) (q (w 0x11e403f807d00ba 0x56c31c81e1045e 0x15b4328403f8c7a 0x16c02e805f100a) (w 0x10043ff40438c7a 0x16d43c484530cba 0x56c31c81e10086 0x206a02fc03f0c7a))) (q (q (w 0x17c32a43178932 0x1e24229865d062e 0x18e40f080430b6a 0x10e01f863d02b6) (w 0x19641f183910a69 0x87c20a8449010e 0x1f43ff83bf0932 0xfc31e822f00fe)) (q (w 0x1d1c1d5403f8086 0x17e117838f026a 0x195401f87f70cb9 0x18e40f0804300be) (w 0x114a01fc63d02b6 0x8cc240404383de 0x5f40dd408786de 0x5fc0c2825282b7))))) (q (q (q (q (w 0x5fe119879c82fb 0xe7a18bc7cd0905 0xffe2c9838f0f22 0x211a224c095061d) (w 0x14d6207847f0336 0x199227dc4fb0275 0xe822b6c03f083a 0x2da3a2c3950232)) (q (w 0xe2604f880d0712 0x170c04d80990e1d 0x9b43f285fb00de 0x1e3415182a105d6) (w 0x115c2cc859b0f92 0x19740968131005a 0x9f41e083bf0c72 0x4ac2b683bd076a))) (q (q (w 0x26e31e81e30c8a 0x17f2098c4970f09 0xa8c1c4864d0522 0x166c3e485490f1a) (w 0x7cc22b85990b22 0x7ce31e827d005a 0x18e40f9813f0779 0x1f402e84470782)) (q (w 0x4c432e841d00fe 0x2320f9c03f0cca 0xd741af84a709b2 0x2041ac806f0b86) (w 0xb40a580b70172 0x44c24a86610136 0x166c3c685990a02 0x4c432e81f108b6)))) (q (q (q (w 0x1be0f9803f0cca 0x18e41e085950979 0x199402e841d00de 0x1124184406f807e) (w 0x1be03786448137 0x1982098c1e30c79 0x17e43ec414b8ff2 0x52c0378655071e)) (q (w 0x1914324803f0cca 0xe7c135809a8297 0x125423983e303e7 0xe3c01f86650aca) (w 0xbae0a5806f0caa 0x1bc32a838f03e5 0x198432c83e50296 0x64c0dd406f85d6))) (q (q (w 0xf6a0a5c24f04a6 0x17402083e302da 0xfc332806f082e 0x88c2ee84708083) (w 0x190431e821303c6 0x1984020806f8226 0x125c32e404185d6 0x166401f866508a2)) (q (w 0x19020c9c0410e56 0x4c4089824f0976 0x159c2588475041a 0x1992020c1930082) (w 0x1bc098c03f0baa 0x1060c980410cc2 0x1f64135809b0c91 0xe4423983e3073e)))))) (q (q (q (q (q (w 0x11442c987910cb2 0x191401f86650aca 0x1c242c9406f8cba 0x1f7c22d81310137) (w 0x1be32e806f0cc2 0x26e32e809b08a1 0xf8c1f285d10885 0xfc332807f00fa)) (q (w 0x244187407d8136 0x10e42bf83590c92 0x196403e8601086a 0x10431a809b07ca) (w 0x1bc24a866100de 0x1f8c037c03f0cca 0x2fc19680ac80fb 0x1ec03c805b0176))) (q (q (w 0x10431a806f03f2 0xec4133818880b7 0xe7c1c78655084e 0x9c418385470e56) (w 0x254326864505de 0x17f401f8665065a 0x18d4037880b0c92 0x1f409f808b0082)) (q (w 0x17602e805b0392 0x18d402e84970f7d 0xfc332806f0082 0x198424b81308083) (w 0x71c02083e308ee 0x1bc01f866500b6 0x1060248572807f 0x1e7202dc36d0f4d)))) (q (q (q (w 0x75202ec31b0e92 0xfc3cb406f8472 0xfc003846280f3 0xfc003855680f7) (w 0x1fe16e880080fb 0x23ca04ac1a702d9 0x10842e2409b8046 0x6261cb83128263)) (q (w 0x22020c9c5e71109 0x8c47f41c98042 0x91e0f0824683e7 0xbae01f80dd00a1) (w 0x18a2183c3c90c29 0xfc25c431383c6 0x16220d7c1af0713 0xe7a224c03f000e))) (q (q (w 0xfc27a4463871e 0x78c11184b28973 0x12f615882948977 0x136600587bb0c41) (w 0x1212153c2a707a1 0x2a242c52b0b66 0x70227ac8190f76 0x8e40ee4187830e)) (q (w 0xb6616c88b683bb 0xba61f182e9087d 0x392211c4230915 0x21ac22845478426) (w 0x6041b784c88aaf 0x102c1d085c101b2 0x15961c887f307ca 0x1f622b3c10b106d))))) (q (q (q (q (w 0x404066456d871e 0xf0e1e183b48b13 0xace16e82670565 0x205216ec1a902d9) (w 0x15422cac22303ca 0x5b22a8c03f000e 0x5b61ef83d90356 0xd022e0c7cd108d)) (q (w 0x1c2aa45c385c2 0x8f400545c5807e 0x1c740ec423d9176 0xdd41bb88308ba3) (w 0xfc41845d5807e 0x17b61c885ec8bbb 0x30e25f80c30995 0xeea186c32b0619))) (q (q (w 0xfc1c480070056 0x14601f80508713 0xca172c03f05c9 0xfc1fe4033807e) (w 0x17e601f882a87fb 0x1a1fac03f07e9 0xfc25a4007807e 0x1601f8004896b)) (q (w 0x210a01fc7591031 0x17f62d985fb8a3a 0x18560f0812d09a9 0x146a0c2c1850be9) (w 0x1228dc47f0f02 0x11d423985f587f6 0x100c256810e8c53 0x7c40f28668895b)))) (q (q (q (w 0x3f620580fc8c6b 0x81231cc2ef1051 0x1c004463d9136 0x1906148802a8013) (w 0x7020b6c2b102d9 0x62e223843f0316 0xef221fc0070b09 0x14340a546458522)) (q (w 0x13ce27982048c93 0x21ca326c4950c51 0x24418640c5818a 0x44408981c2861b) (w 0x195619587a28387 0x163e2c7882d068d 0x8d611a82370e19 0xbbc14f853b099d))) (q (q (w 0xe4447142378512 0x2b608080ac8cb3 0xdd41a082e10915 0x19761b486de85c3) (w 0x1b6a330c3590da5 0xda4370466586d2 0x134437b47098e02 0xaa43d2830689a3)) (q (w 0x1d2637b86f10dfa 0x1e1635682ef0d55 0x3323cbc3970755 0x40c1a247a581ba) (w 0x1d2437f43458216 0x6c40d483da8e93 0x1f7e31a84528f77 0x1f8e066804d04ed))))))) (q (q (q (q (q (q (w 0x9ea3f2c87b11b1 0xd6438047e78b7a 0x198437e47f78dae 0x16ae2d5800a8ff3) (w 0x19c3e387e7068d 0x1ffe1db84768fcf 0x1fe2400c3590df9 0x16f413c480b88a2)) (q (w 0x1f1c38a8347000e 0x1f9c3e38345048a 0xd16469834084f3 0x11122dec2c705d9) (w 0x1c3f14715834a 0x122424385bd0e2a 0x163c081834506ea 0x1be420186f2890f))) (q (q (w 0x1ac41683408e2b 0x1f8e3f286208f8f 0x126c41987a50b1d 0x1ac2de8383088a) (w 0x9143e381a50362 0x9e613c8567090e 0x9e423b83b70b1d 0x1ac12142798ace)) (q (w 0x3e00785c8890f 0xa243e3c7cd0311 0x1b1436f86f10552 0x230a3f2c6ff0dee) (w 0x86c34347e78512 0xcb447a421b8d36 0x1a42406c3270642 0x1be435286f310fe)))) (q (q (q (w 0x1b743f38676901f 0x1f9e361868d0dde 0x15fc408c1b107b1 0xf620d8c2790362) (w 0x9e41a284890afe 0x6c60d88567048a 0x1a4081882d0691 0x16ac3958306848b)) (q (w 0x1f44304427987ca 0x1bf438f86908913 0x1b822b3c6a50de6 0x1ab22bfc6d505de) (w 0x42c1224145828a 0x1c7e1ac86d0848b 0x1a940f482230acd 0x159e35b86fd0d22))) (q (q (w 0x1d2240ac2290d65 0x20623a4c6b50452 0x8a435b48178806 0x1a8431886089037) (w 0x1a9420187129043 0x209e35b86f30df2 0x2fe05f80fb0179 0x1bca07dc35f10ed)) (q (w 0x11f440a8403060e 0x16443c887570902 0x1d263a484510b26 0x9dc414c04d1129) (w 0x1dc2415c34511a6 0x1bcc370881b062e 0x4143d243178d8e 0x21062c7830b1063))))) (q (q (q (q (w 0x1a62422c87b09d5 0x20543ce485b8472 0x88c352486b8dba 0x1bcc2be86c690e7) (w 0x20c41a3487f8dc2 0x224410148818682 0x22561178694910b 0x8a43108891040d)) (q (w 0x210642083449123 0xf6a450c2ef11c5 0x1a7a0b5c42b02d6 0xf7a454c6b10c0a) (w 0x11da0d5c3d90356 0x35c3e743df800a 0x1f3e111869881af 0x86a45dc3590d95))) (q (q (w 0x86e356869b0446 0x15a636e85690ced 0xd0c1a383751059 0x1544310843e9193) (w 0x23461b486ac8aa3 0x1b5a0a2c8190289 0x197437f489f913e 0x237611486b08cbb)) (q (w 0x238635b83590d55 0x1f9635a82290fc9 0xd0a438c8710d71 0x100c46e48e38b12) (w 0x1be2477c481102a 0x8a435448f38e3e 0x1a3446c867691ef 0x209a47fc6b30df2)))) (q (q (q (w 0x20ea407c80f0f9a 0xd643794827826a 0x242645d86e09077 0x1e92485c83b0d9d) (w 0x163c416890d80d2 0x16d4306490f9102 0x12c418388fe9223 0x203c2da85bb0ac6)) (q (w 0x244e440830a91ff 0x21ac30684030cc9 0x1a8a0a2c8ff028a 0x14d426448ff845e) (w 0x6360c6858c922b 0x1f9a24ec49d060d 0x17ac33b868d0ec2 0x195c31186c30dde))) (q (q (w 0x1bdc24e86fc8ec3 0x1bec24e87008fcf 0x9640d58006922f 0xb9c22241ab9182) (w 0x68c1de425985b6 0x70412c4919888a 0x7943814259800e 0x246e177857c8e07)) (q (w 0x245a477c8ef08f9 0x245e35c87010426 0x245a48ec71911dd 0x1d261b0826b0e92) (w 0x1ac21085bd1231 0x1d241e0849b04b2 0xd1c30c804b04c6 0x20ac13288c10356)))))) (q (q (q (q (q (w 0x16f6304883c84b3 0x11be23783e50eed 0x208423785bd0b49 0xcd405d81df0b42) (w 0x1e4428e871d1082 0x9ac22885930b22 0x1cac30440bb806a 0x1bf437b83e50b56)) (q (w 0x4ac05680bb0d6a 0x30413583c7077a 0x53c0a881ce815b 0x9ec05681bd0366) (w 0x220413181b1084a 0x5bc06d804d076e 0x6ac1a386190096 0x994460800706e2))) (q (q (w 0x2b612c83751056 0x2b41a388c10ffd 0x1aca056c82b04ca 0xe4424f40bb87ca) (w 0x53e1f284d881b7 0xd020a8c3910df1 0x2b64158265015a 0x21020b7c82904f5)) (q (w 0x6ce41582650356 0x1a0a2c145122d 0xdd41bb848d084a 0xcbc194845d028a) (w 0xefc1e2826b0366 0x20ac13280ad0356 0x20ac132816f0362 0x1a62056c0ad0fc2)))) (q (q (q (w 0xcbc3d1414586b2 0xa241b4863882df 0x1b1c37986e10daa 0x99405683408363) (w 0x209c34b40ad9056 0x6ce35486830d82 0x1ada0dec72f104d 0x4d434c425990e6)) (q (w 0x128c34a42658d0a 0x9ee35986b90d62 0x1bda237c22910e1 0x131a24fc6f10312) (w 0x17a418744a3881e 0x12e406445bd8612 0x1fc19340c9800e 0x1b1c14486e08973))) (q (q (w 0x18e61ac86ba8bd3 0x23fc37f47498d8e 0x1e8e07e87da8eef 0xc3a3f0c1331169) (w 0x74c42447ff8126 0xe641d441d38512 0x9ee40c827a8753 0xa9e2ba82a70681)) (q (w 0x364168887d00d9 0x1fcc1e882bd0302 0x16d42b185ed060e 0x11f42d985750eea) (w 0x10e3c4804280db 0x2b206cc35f0e49 0x1c1a168c26b0fde 0x841d641b98372))))) (q (q (q (q (w 0xaf423143d18046 0x522f6c79107da 0x562ce84b10432 0x211a383c2bf073d) (w 0x1c32099c133081e 0x3661b6836f01b2 0x189418780610f49 0x1d412847898686)) (q (w 0x14d406c47ef80e6 0x1cb43ab831f1053 0x16642c887750bda 0x1ffc028482b8b26) (w 0x21061f983de80a3 0xa6645e8299063d 0x127a424c87b0c41 0x17bc036847d0f9a))) (q (q (w 0x1bc437b84030cb6 0x21ee0f684ea90e7 0x21f61fd800508e9 0x1b5245ac3590b19) (w 0x15b637986c70ada 0x12e2460c6251169 0x1c241a183410b12 0x12e02583611182)) (q (w 0xd8402580ad0f11 0x9a42a184b48097 0x20ac35842698562 0x12d62e9860b0c7e) (w 0x184c32385db1055 0x150e22883590d9e 0xd0415682eb061d 0x34c45542eb8686)))) (q (q (q (w 0x103c10582030982 0x46408d884708f6 0xf2415c2f508c2 0xdbc415835701ae) (w 0x17cc1e4833906da 0x9c435b865f0c56 0x60c2cc872d0a3a 0x11442c987910ada)) (q (w 0x1b1c379838f0a1e 0xbac2a1882b8daa 0x2b41b083c70286 0x191c48a404b8096) (w 0xd641ae86cf0c26 0x11c410a836d06de 0x1cb43ba882b096a 0x4c2c887570b32))) (q (q (w 0x33c22885930f22 0x374469830e842b 0x50c10a83430682 0xfd41f18361078e) (w 0x1f442b6404b8096 0x187c2b286c0842b 0x4c20184090ca6 0x1e441b083e5054e)) (q (w 0x17b441442a78eea 0x195c31185eb0dde 0x1d5c2cc872d0b26 0x1dd435988b90b22) (w 0x11442c982a70b26 0x5d41d042a78096 0x4ec11c816707d2 0x14b427e82b9023a)))))))) (q (q (q (q (q (q (q (w 0xa0c07b84cb0a06 0xaa40cd82d30136 0x1cb43ab810f0312 0x16642c887910aea) (w 0x1b1c38a84510b26 0x18ac32f86f30df2 0xf1c0a18339054e 0x11fa025c04b105e)) (q (w 0xd7c07d87db0946 0x1fe204dc36d06de 0x4e435140f78096 0x131c2d7840f108e) (w 0x17bc04d87db0b6a 0xdbc1b6865b0c4e 0x1bc40b8835d06be 0x26e02586b50dfa))) (q (q (w 0xd041a282ad00a1 0x14607b83610136 0x1bf41f284f50d69 0x14437b86f10806) (w 0xc7c149404b8096 0x21bc3a683d106be 0x1204396847d033e 0x1dd42f687570ab6)) (q (w 0x16642c8859b0f22 0x1d2414384510b26 0x146485804b071e 0xfc42bb835b0985) (w 0x17cc1e4809b86ae 0xe3c28781830cbe 0x1b1c36a82150de6 0x22e407d405180a2)))) (q (q (q (w 0x35606a864881ef 0xa8a028c0510ff1 0x1dc038864b0512 0x235c11984c680ef) (w 0x1c64025860c81f7 0x24c13485868277 0x158c2d782d1061e 0xe3c02886210b6a)) (q (w 0x4ec35a804b0de2 0x59e16885bc80a3 0x100c23e806d0f8d 0x1b62eb86430d86) (w 0x14409d88730df9 0x1af2025c3390096 0x10ec239405186d2 0x2b41ef82ad059a))) (q (q (w 0xaa209dc04b07e6 0x11442c8875711ee 0x26a0b8c13b0d86 0x1b442f5865708da) (w 0x164c3c887d90306 0x20bc368850f08a2 0x1d5c3b5886a8137 0x3743d285910b12)) (q (w 0xd04187845100fe 0x12c04d8343068a 0x9ea04dc1710276 0x100c22885910eae) (w 0x1d9a04dc13b0136 0x237423b847f041a 0x1d5c3ec889b07c6 0x164c2c887910a3a))))) (q (q (q (q (w 0x1b0441786cf08a2 0x19920b8c6b10dde 0x16243ab88ef064e 0x114403f80dd0b22) (w 0xd0c1a28341061e 0x12c09d809b02e2 0x26c1b0891c8137 0x205c35a409b8276)) (q (w 0xfa4230852a82e3 0x1d04304810f0232 0x16d42d985630b5e 0x17bc417814302e2) (w 0x9c437b86f10c4e 0x4ec04d86c50da6 0x1624193410f878e 0x1fc18780dd0fca))) (q (q (w 0x26c1a1834111a6 0x1a8a06ec10f0276 0xa7405c80b103a2 0x22c33c8113071a) (w 0xd84184830f0656 0x10e41db847482e3 0xdcc0b880ad0b1e 0x156c24f87710dbe)) (q (w 0x16d42dc84e30b5e 0x3741b08853095a 0x1b1437b8403021e 0x4ec417809b0de2) (w 0xbbc34c404b8096 0x37c2c7830e8137 0x176423983fd0bf2 0x111206fc47501bb)))) (q (q (q (w 0x89c065410f8342 0x408d82030412 0x11d421c84768237 0x5c613e879e8277) (w 0x1cc20bac2690b09 0x22dc1ee419b880a 0x24c0ba419f888a 0x1ae4005861d061e)) (q (w 0x166439687750fee 0x11442c9879105a2 0x1c0437a838f0dfe 0x83409d41758096) (w 0xce409386b90236 0x1f6c3c3851d0286 0x198c1ad84bf09ee 0xd5c28781830bee))) (q (q (w 0x11442c987910fb2 0x1b2437f86d702ea 0x12c37a838f078e 0x55415580288097) (w 0x2440e588810066 0x10f41e381cd07be 0x37421c80ad061e 0xa60ba804b0276)) (q (w 0x12e40c87c10d29 0x1ab206ec38f0a51 0x1762093c6e10966 0xac40c64155892a) (w 0x55420b83d902eb 0xdc424541838052 0x72e16e848c831b 0x73a0e6c00b11c1)))))) (q (q (q (q (q (w 0x5d4440415382a6 0x20fc44b86ce82eb 0x7d40a980bc842b 0x38c19f83e0817b) (w 0x85404b80bd022e 0x122c16e836106ee 0x5d40c68909091a 0x1d242b68471041a)) (q (w 0xfd41f183c70662 0x164c3ba879107ee 0x63422885910a92 0x55420b81830872) (w 0xdc43c440bd8052 0x2f405680290b7a 0x234c0e583e081c7 0x10e41fa83f70ffe))) (q (q (w 0xa420b80bd01c6 0x38e15881aa817b 0xc3a08bc4170915 0x40c12041538f4a) (w 0x5d61a1830f0f4a 0x5d20c1c1130165 0x5d60148439015a 0x6ae47086110e3d)) (q (w 0x48419b81f5039d 0x1b1c03f87410642 0x1e941db86d5078e 0xd0c1a082410206) (w 0x1dd40d58791105e 0x12540ba84510b26 0x13220e5c0bd0052 0xdac1d6819d01ae)))) (q (q (q (w 0xa243b8827107d2 0x17cc363856d10fe 0x1d2c139865f0c56 0x35e37986d505de) (w 0x1be40e5819d9212 0x1dd439685490356 0x164c2cc85910f22 0x1254417817508a2)) (q (w 0x16f20bac0bd0052 0x5d41b88439015a 0x35c37c41cb8052 0x1cb42a481ab1212) (w 0x16642c887910eea 0xdc40e584510b26 0x20bc014849502ea 0x12e41a440d7817a))) (q (q (w 0xdc4083c1070206 0x90421280c902eb 0x72e1b8818d05c2 0x11442c9879102cd) (w 0x35c0e580bd105e 0x5d422441678052 0x63412082e1084a 0x6ac37c819d06e2)) (q (w 0x1e443ba872d0a92 0x11442c985990b22 0x35c417802902ce 0x17d409d40bd817a) (w 0xa405e80d7895e 0x4ee38883ac817b 0x190a0b3c3450b79 0x161a03bc65300ee))))) (q (q (q (q (w 0x2f437b843901c6 0x2c1f1819e82eb 0xdd420b86fd0eea 0xa42ea81a9034a) (w 0x5ec3ed419d817a 0x1cac39188670e7e 0x16ac067813703a2 0xd743cf831b05f6)) (q (w 0x15f446683e307ea 0x15ac362819f0512 0x1a8c0ce85250a96 0x189c2f781a50352) (w 0x105c37e86f10cb6 0xdd41b081cb0dbe 0x33e05e80290baa 0x2c10183e302bd))) (q (q (w 0x57e10987750a3a 0x5d408b80cf0919 0x1ad401486f7082e 0x78c35140cf817a) (w 0x1ad418686790966 0x16f20bac2210dfa 0x9ac0ba817b84d6 0x1fcc2d684b1093a)) (q (w 0x2f437e86b50426 0x1cc427d4175819e 0xc6c20282fb0e8a 0x1e3c136857d0f3e) (w 0x17bc0a186c50512 0x67636f865b0c4e 0x67434788270d45 0x9041b085d5031e)))) (q (q (q (w 0xa421a8175109e 0x144c24e83e50de2 0x16a42b185af0a9a 0x1bf435a82130fe6) (w 0x12320bac0cf017a 0x72c0bd419d884a 0xa4067849d02ea 0x2f435a86fd0426)) (q (w 0x2f605e86fd0cc2 0x2f2067c495022d 0xd0a014c02901ae 0x40c3d240bd82a6) (w 0x1a6206bc343061e 0x1b3a081c26503aa 0x1cbc3fd411786b2 0x5d61448153904e))) (q (q (w 0x1b840bdc2ef09cd 0xd1405e41cf8daa 0x74615e8706817b 0x93c0c880e70a09) (w 0x1a424340e7849a 0x1ab40c1866a8323 0x79435041838d2a 0x2c11184f283eb)) (q (w 0x189403042158426 0x9960f381d88483 0x1cc43cf4269813e 0xf9413888a084f7) (w 0xa0e36786db0d82 0x1aec34c81750d09 0x14643b881b28527 0x6ce262844d0e5a))))))) (q (q (q (q (q (q (w 0x6cc17782930f09 0x1bbc14186f28367 0x20bc0d94283905e 0xf1420089090506) (w 0xa424b848b0396 0x1a440ba86a48367 0x6ca141c6b70d8e 0x122c21880ad01ae)) (q (w 0x6ce0148497091e 0xa7636884030dad 0xa9e36184030d91 0xaae37184030db9) (w 0xc84166c07f0681 0xb4e42d86aa85a3 0x157c20187430701 0xb761f283070f5e))) (q (q (w 0x1acc34681530d41 0xa741f284f485d7 0x1b5435586d10dae 0x1fdc40781b306b2) (w 0x242c01481b3078a 0x1ebc1358578860f 0x9f417583e50806 0x17843b842eb91f2)) (q (w 0x1b219fc6ad0663 0x13d419f406d80a2 0xbac03683e50806 0xa41e28307105e) (w 0x274263433f8672 0x15342d7831b0266 0xd7c3ce87db0b6a 0x157c2d188bd01ee)))) (q (q (q (w 0x19dc3b082f904de 0x1a3432b86230bd6 0x5bc36e83690512 0x1acc36e8369050e) (w 0xce4175806d067e 0xa41e28307105e 0x3de16688f880db 0x1e4417d835f0245)) (q (w 0x1cb4137826d098a 0x1a4c1c082dd0ad6 0xa24331862f0bee 0x187407b86e30d92) (w 0x20bc1e2806d0df6 0x1b618381b30052 0x15cc28c88790d49 0x25c13e81df0312))) (q (q (w 0xca439d88f908d2 0x1c2418b41238e02 0x1c0437c87150246 0xa4417806d0d6e) (w 0x19d2091c3070366 0x11a40ef87bf047a 0x19940a7426f8652 0x1bbc37983e504de)) (q (w 0xc1c09186b10dea 0x1b82091c1b30052 0x6243b8827d0642 0x1c5440c85b50b5e) (w 0x1adc38086f90d8e 0x11740d9882f00da 0x19d2036c0290246 0x12c436788d90e0a))))) (q (q (q (q (w 0x2c24e85ad04e2 0x1b0437983e50426 0x1ac434586f50dde 0x117421c80ad00da) (w 0xa41e281b30246 0xb34406834280db 0x1a1a0a7c0290247 0x1f343fd418991ca)) (q (w 0x22ea137c7c50367 0xa4a166c2290f62 0x18e416688bb05de 0x53c470838f078a) (w 0x54c334414f8052 0xb763ea81da859b 0x2440fc832f017d 0xb341b487e2817f))) (q (q (w 0x1c2a166c289071e 0xb3433f86670be2 0x209a166c2290512 0x19c446c82eb8f16) (w 0x19b2183c6870d36 0xb3434180510fc6 0x14601a80bf060e 0xda434a81b30c19)) (q (w 0x1ab434086a90512 0x3dc1e2838f00a2 0x6c2028c029029e 0x144014838f0246) (w 0x1a4413786a4829f 0x3dc3708289071e 0x14435b86c7029e 0x1fdc028c029078a)))) (q (q (q (w 0x53e014806d0f6e 0x15cc0f3809f0091 0x2fc1c081350cfa 0xa2437186930d4e) (w 0x1b240a780f70dc6 0x1edc1e2803500a2 0x242c024c06d0052 0x79c289858080a3)) (q (w 0x22a411c86750b6a 0x3dc332869f017e 0x1ac434586f500a2 0xd403687b70092) (w 0x1fa201ac029078a 0x9c43644049837a 0x3042fd40518dae 0x3de24c862880db))) (q (q (w 0x13615a804d11c5 0x53e01480f70069 0x11aa0d8c1e30965 0x6f619681b383f6) (w 0x8dc1cf840105d1 0x131439582710f42 0xc6a0fdc2ef071e 0x24243a48289118a)) (q (w 0x14742da854d0452 0x24241b486210b66 0x191c3ed87870dae 0x8de26c83ef0bb6) (w 0xd7436b83690426 0x2384484835906be 0x14c4310426f8672 0x1b84384838f05de)))))) (q (q (q (q (w 0x9bc35b86d50e02 0x8da137c90b0246 0x84c1b4835f06ba 0x32211bc6ab0d96) (w 0x5ec08140c9820e 0x16a42d185130436 0x7dc485882f0356 0x119c0ef82210f6e)) (q (w 0x1ce4212814f0192 0x9bc24b848f05c2 0x1cb40fd86c6820f 0x1b5437082ef098a) (w 0x1edc41781070de6 0x1ce4212814f0192 0x9bc24b848f05c2 0x1f3c0d886988193))) (q (q (w 0x5ee0f18768820f 0x7ee25981b18f16 0x78c36586990cde 0x86e3e786990cde) (w 0x19b4333839702e9 0x1ff20bac6770cd2 0x1e1c065426f85f6 0x32607b80c88197)) (q (w 0x214a15ac1f90f71 0x4e43cb42cd86d2 0x1d412942e9880e 0x4340ab425380e6) (w 0xdc41a04157844e 0xc1e09a85d0844f 0x1182006c00d0385 0x1d42d341c38022)))) (q (q (w 0x1eec16282b2862f 0xef403d81a907c2 0x1e6c245837b00f2 0xc86213818d1046) (w 0x2412006c0730019 0x13c4077432d8736 0xd26003857a867f 0x11020cec4970339)) (q (w 0x1b22164c4470592 0x134c2d9891b0c42 0xe3617784cf0a56 0x1b2c24b85610525) (w 0x1b5c19c82368527 0x8de14980f70daa 0xd64141c2830dc1 0xa4e07b84970ac2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,12064467880474358890500),(2,16980213949),(3,113262785314974),(4,963883581633183830),(5,208915598770235),(6,342297763620593673),(7,153941828894725),(9,23891640325),(10,1697925783156621341),(11,175926021652509),(12,210015244214303),(13,8120975442),(18,1589385),(19,1589399),(20,136355080093915),(21,1630402),(23,145138219417609),(24,213310087823369),(25,1245321),(26,1135035214638858459),(30,307042076882410848209233641476),(31,207266465562683),(32,1616823056242884630),(33,28253823017),(34,14094708658021329199151),(35,12617996332616565317663),(36,4058747620857750151209),(37,25636626542),(38,70730351788226115477717143),(40,139652204838981),(44,14942214005766452543494),(45,210015244574799),(46,4685896380920652873750),(47,572017632728244265),(48,1589407),(49,1589423),(50,1695938),(54,15385282685239023853623),(55,11437553315291949621286),(59,180335343747089),(60,113262516822174),(61,1071983718733037726),(62,1035941175671111782),(63,15436701895),(67,25636626463),(68,15532527819528014561299),(70,1243039678521843730),(71,1243039678521868309),(74,11544125607),(77,116554071695414),(82,846835010684043062270151082008),(83,3456766605433942619774236396733917710283571206),(85,10604445847),(86,129758010237125),(89,84628017358724685541613588),(90,1121515618521759768),(93,128651249950778),(94,122060489269406),(95,1121513969254867080),(97,65798368007487139863547262943834980356),(98,15121510078609214046209153087049875460),(100,1121522765952409812),(101,14351972229807048187922),(103,140204713009374),(104,544989437089210424),(106,122113313967531487679283229),(107,999919528095285439),(108,2576175533388375817046445634142212),(109,563009334230417468),(110,66527702081572),(111,140754468692181),(113,129758144454851),(114,563016481055932472),(115,3568263526443546791099684667418792828747341842),(118,210015244001311),(119,1270064574820999191),(120,180325074935878),(122,14094708658021329199135),(123,2072825),(124,11437553313642614874137),(125,2576175528249961468338355193298948),(126,117572721930475793989894150),(127,66524614721561),(129,93699573196282381774340152),(131,11806871039020229943321),(135,9445804952206936760491),(138,12617982821817683206169),(139,126458065297510),(141,777511577262185825676904652828),(143,32340942642723846604742678),(145,1121522765952409815),(147,96723363692001087008997401),(151,1612349146650714147),(152,15503581353),(153,1612358492499599401),(157,487301465229098891434045356416121683705860),(158,1071984270166581417),(159,11678318759),(160,15436464295),(162,14228103222),(165,96725281459813916304801824),(167,128108541493467),(168,138554169589859),(169,3800470670434516787241),(170,17114833131),(171,544968544220545055),(173,1369127825113989160),(175,15385656543386085605435),(179,1117014768077160661),(180,1342130966160039973),(181,1148547663123570861),(182,1062978719374139564),(183,16711852185),(184,196825936879654),(186,70728359238068347177754648),(188,14020939695025891532845),(189,1396163717200535577),(190,1441211807900737568),(191,210015244443679),(193,10331140535164382674964),(194,1441211808303480877),(195,97318457401512),(196,963886879764799528),(197,9445804950007913496744),(198,1153061708313092311),(200,1695935),(201,569483248557709473859642834972),(203,9371630605862884007959),(204,13208364209366475989071),(205,18445208914385243129858577282233401348),(206,140204444205231),(207,77380034168494071429333162),(213,1711506412571099261),(215,131405465313438),(216,1445703313101611033),(217,1121523865060974745),(220,11806479191216153272361),(221,1369121227842879528),(222,1121523864993865881),(224,97318457409704),(225,25692736024507482068238342),(228,2089281327771039405301756061679620),(229,9445881511752811372759),(230,1711506411093991532),(231,15238145629652159266914),(232,23891558477),(233,886468435344656942433586110519),(238,11437553315291882373142),(245,188574767702071),(249,2089303612203088261587729672962052),(250,128650981490745),(253,37782141875681603420086297),(254,16980475965),(266,563009331009085466),(269,7896161310239963643963),(271,139104932913368),(275,140202431144138),(282,118477608298068373619736582),(283,616560336148904561147195850811),(286,4686036004053235204121),(288,129207516225695),(290,1053962722549948575),(291,31133049957880832020783129),(293,1540278907021344790),(297,175925887434769),(300,16912449599),(302,229253677883459),(304,127243058445614023782727747),(306,11437229046221966090262),(308,11437373169106824773657),(311,14351958748145626693636),(313,195720251088973),(315,13691822274),(316,1035896640953155643),(317,59485042114989304906479123748639342596),(320,1540278906216013846),(321,9298122875837170376802),(322,1477228511835529224),(323,4685936919366223913033),(327,12027736550504854511682),(329,9408960991553743765589),(330,117661570228418),(331,126457663250626),(332,68726389317673),(333,1441182670104338464),(334,9371999948312939389012),(339,1144042955662483528),(340,1720444883825385534),(341,9371999949412451016790),(343,69827109281854),(345,119860459299015),(346,136904768675993),(348,7343049350197241128486661276581930),(349,188022595969094),(356,1153052362061496496),(357,15906414786),(358,1720444883825385559),(360,1035949974784508119),(361,116556756058175),(364,1712331),(366,14130485214428430385174),(368,140754602909903),(370,131404995747998),(372,1612347497383387183),(373,1445712109194633257),(374,14027440332),(380,562167573737144375381204210022444532023300),(382,14647124667723489001476),(387,15237474506435725697046),(390,118211795779737),(393,1396185709312139289),(395,118488824206697214043758598),(396,1540278906820091926),(399,25502392365),(400,1153061708111864023),(406,65969227092849154427492348359520337924),(408,4685968447312663076937),(415,1801489330850717719),(418,14899962053),(420,113261375897672),(425,1058473471284658342),(446,139652943790294),(448,13209012797536503578694),(452,8781695141206715383966),(454,76770590016212583129456699),(462,231454378991683),(465,66527030706212),(466,128108608209063),(468,1612349146650951747),(472,1148547113099509926),(475,12684869787),(481,1121527164602491046),(487,90069069184355891866329122),(488,196819494387719),(495,16980476108),(506,15906726044),(510,16980484252),(511,207265190436932),(520,136903627808962),(529,140754602934479),(534,1153061707843354831),(539,8121049170),(543,1144027566728003710),(548,1135020367473262716),(550,28991832146),(556,25233924151),(559,1747420847360221218),(561,195720318345284),(562,127558852591784),(567,17046167611),(578,4685968444563615531070),(580,66527702114372),(592,14497276098),(594,14647012050793696116740),(595,14794631044877875544068),(596,13540261456164526620678),(597,210015244476475),(598,572015983461122086),(599,17114833132),(600,3547457),(601,11806479191216354689049),(605,1441220604195168281),(606,8670956120623453659335),(607,14610163604140780027908),(608,14794640053176776130566),(609,14942204997467551956996),(611,14351918195407746891782),(612,1582216129875072045039775274549252),(613,14610172612439680614406),(614,28253634642),(616,9150639029325103300719),(618,1396185707231764518),(619,3252501),(620,572025879401316411),(622,210473382429295761660389146628),(625,3449113),(628,3547417),(629,11806488197316097802265),(630,3219739),(634,572025879535648827),(636,188180185631299740482142339076),(639,3449129),(640,3481897),(647,544989436686442532),(649,3449143),(652,3547447),(653,7748194937405214223364851924860934),(654,3416379),(655,3416411),(656,1589253),(661,27985199186),(663,3252551),(664,25703497810),(666,1720571878760570927),(667,3449161),(668,1914069978505052168),(669,3514697),(671,3187019),(672,14631321690),(674,1396148323836420118),(675,563016481055924280),(676,3383639),(678,3449175),(680,14094456499880825438302),(682,13020495912),(683,8121016402),(685,3514721),(686,927837191354384408),(688,17181909161),(689,3449189),(691,1135043460975624316),(692,846821716927538632809194864695),(695,118211795427476),(698,3416427),(700,136903627808964),(702,12618036868861838114889),(703,1135024768069632083),(705,3088727),(708,10470252695),(709,113261375897654),(710,14228668500),(711,128657558904986),(714,421970241644703555866608611577192878489604),(715,1058466323452567755),(719,128657827389637),(720,1396254431271911462),(722,563016481123041336),(725,233104854581307),(727,3449191),(728,2547993),(734,136353804886212),(735,544987785875390520),(736,210563859537958),(737,131406539481295),(738,927837192025522216),(739,15237506057474258165830),(741,136904701575337),(742,8389107766),(746,9408956492909703970936),(748,17181941995),(750,1117005968963780728),(754,10201014313),(756,1135024762163880007),(758,229256563843149),(760,11275534393),(766,14130777950603501297690),(768,141303016661194),(770,1720444882952609847),(772,195720318378052),(774,25636626526),(778,1396185707164540963),(780,14966554779),(782,1144042956669296749),(784,210015244501051),(786,129207516225731),(788,2097405),(790,139652607492221),(792,128651249950774),(794,10201538617),(798,11585555197807559147579),(800,15503909063),(802,1071983719337189542),(806,2089213),(808,981897980142665818),(810,14430150809),(812,59380809220164),(814,1144050659156230239),(816,136353669947512),(818,1035945570563047519),(897,11275280441),(900,1144052858179518559),(902,14462598659850004201478),(903,1582191371073917402547305542893572),(904,2089281327771555914135819929124868),(905,1720444884026351671),(906,9298212981914779746415),(907,140203504918735),(908,3137657),(909,2809977),(910,3383607),(912,210015244574767),(913,14351864145614343290884),(914,14499483139698522718212),(915,11437445230550160171049),(916,11437373172956122243097),(917,3481957),(918,3481959),(921,1540292101295194191),(922,140204713033950),(923,12101424440460393652249),(924,140204444598494),(925,1121518367436087446),(926,129208120066218),(927,195720318345252),(931,197370860912702),(932,16913170504),(933,108211478892380371997573199),(935,13208364209366475857993),(936,1148538315932745878),(937,3088743),(938,544996034964373574),(939,3383679),(940,3137913),(941,69827109437495),(942,136904768684201),(943,3416405),(945,118761684787223),(946,25703686200),(949,986406529182982294),(950,118761684983831),(951,210015244476478),(952,13208364209366475923529),(953,1153058408234655928),(954,3416445),(955,139654620708927),(956,140754603008190),(957,186922815889413),(958,227057674731582),(959,572023679438274616),(960,210015244378174),(961,21542936632),(962,117661971931194),(963,3186971),(966,3514649),(968,3416421),(969,18858582072),(970,140754200355032),(972,69827109437502),(974,210015244443710),(975,196819494158374),(976,1612349146651091017),(977,21103746045493684438857653879073456132),(979,1720444883556876367),(980,1261038683667202056),(981,23892639749),(982,126457663250629),(984,4685936913318104604734),(985,210015244501047),(986,210015244443703),(989,129758144225455),(990,140754200363161),(991,140754200232089),(993,128651249950725),(994,1720444882482847799),(996,3481929),(997,69827109306430),(999,116553870204987),(1001,9372067505057135509588),(1002,3137847),(1003,1044962121572966568),(1004,1603340847549161545),(1005,14315015698961427202052),(1006,140204712902846),(1007,25234178169),(1008,89464310964519309100261384),(1009,4686035996356653686809),(1011,76171477274750962639601724),(1012,13208364209366475661353),(1013,12617964804669589348377),(1014,1441185969377484837),(1015,175926021652497),(1016,11437526295343385591830),(1017,208915598762044),(1018,139104932913336),(1019,139654889898110),(1020,138555109834872),(1021,13208332681418425950249),(1023,14295793821),(1024,138555109081173),(1025,1477228511432826888),(1026,210015244476471),(1027,1603340297793282121),(1028,140754200223897),(1029,206725099487444),(1032,1062978718233256111),(1033,5192551896248325661282099400089608),(1034,128651384143935),(1036,210015244632123),(1037,138546988941375),(1038,1544791303614152742),(1039,1153061708111864030),(1040,1603410118593511478),(1041,1153061708111863998),(1042,139104194748618),(1043,1396172513293557801),(1046,128656686538949),(1047,15705358435),(1048,14966546581),(1049,136903627808916),(1050,1751954682080706564),(1051,122060489089183),(1052,1396148323836420134),(1053,138553900974165),(1054,128651249926205),(1055,4464575988282216226838),(1056,16980467916),(1057,11585127268431583174682),(1058,14130777950603501305881),(1060,176480139853883),(1061,981901272838471763),(1062,15200369335909667225608),(1063,1148548761561784510),(1064,8560118005450527875111),(1066,1148547113099706558),(1067,210564866211900),(1068,14631469181),(1070,210015244181535),(1071,1396176911138742319),(1072,129207516225743),(1073,572023679236948024),(1074,11806479191216354689072),(1076,136354072600696),(1078,4685914399168258334775),(1079,23623090193),(1080,17046683711),(1082,140754200355000),(1083,21103076649220553042591711637287256068),(1084,11437553315291949621270),(1085,11806488197316097679385),(1086,17181941997),(1087,103372455772009514413047890),(1088,14698496149),(1089,229254751805507),(1090,1724912746170376234),(1091,1153058409375523029),(1092,6653437517734143567478510691098649),(1093,1121514519010205719),(1094,14351949740946371952644),(1095,1769961385753706500),(1096,4685896366076507537434),(1097,129208187412678),(1098,8523341882),(1100,128657222557782),(1102,136355146301539),(1103,1144031967324389459),(1105,1540300897388240918),(1106,1603338097897578532),(1107,1477227411921223688),(1108,1720501510016385118),(1110,1540282755445907475),(1111,11584825526705451196442),(1112,1878035133500973082),(1113,118478235595455469220659206),(1114,14228668541),(1115,14027440331),(1116,208915598368813),(1117,117661972275286),(1118,1603350193733214249),(1119,6369374852115496924540640952549399),(1121,12101392913613734617113),(1123,1540282755446382662),(1124,1148546562538381466),(1125,2810185),(1126,1540282755446284355),(1127,14295793685),(1128,117656267776058),(1129,1663173),(1130,1441185968840581145),(1131,1747465377849409540),(1133,136904701575352),(1135,188022327492615),(1136,16913170490),(1139,1751949734949642263),(1140,12654718653737749102600),(1141,8486506695384983183510),(1142,129208187412646),(1143,1720503715952058462),(1144,1396146674501804054),(1145,138554170310762),(1146,10403119255),(1148,1121518367436087494),(1149,963211045192990294948427464710),(1150,20871659602),(1152,31133455808773400576704534),(1153,138554371817629),(1155,25636626519),(1156,138552828133462),(1157,138553901875302),(1158,13892804757),(1159,128657558904981),(1160,28186763358),(1161,120411020501194),(1162,4259929638372363518329334689455885696635027460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2454559,get4 s2454559 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2454559 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec21c6c38d1175 0x1b8438086c705de 0x3dc1b0846f071a 0x8de11b80c90526) (w 0x1ada149c0f711c1 0x8dc149438d86b2 0x1b3c07b883a846f 0x17644174237846e)) (q (w 0xe3c11b42938926 0xa4e149883a8737 0x1f6c277820f117d 0x2841ca8835094a) (w 0xd5c1ad825f0d3e 0x153428e88a3062a 0x1bd431085b50b66 0x194c36d86b10526))) (q (q (w 0xe6c30f86cf0bce 0xd8419c82370896 0x97e33082378192 0x1bf2149c87d095d) (w 0x97e11b825f0c9a 0x78c0bd85b10165 0x68c0a040b38226 0x14aa0a0c15d02b2)) (q (w 0x18842d986d305de 0xe3c36f86ff0cba 0x8dc35a86f104be 0x97e14583a882b3) (w 0x19f21cdc4a90825 0x22d4224439f8226 0xeb624b85608753 0x23ca1e3c0d90f65)))) (q (q (q (w 0x6f21f8c47107ca 0x22943794407878a 0x158c0a0812106b2 0xcc30687490b6a) (w 0x1b5408386aa8827 0x16ec25884130cde 0x101c0fb87f70c1a 0x8dc0648361078a)) (q (w 0x209c352440781ee 0x40a209c6b70d22 0xb4c342869903c2 0x16d4289841306b2) (w 0x40e3fb890b0c1a 0x1c0420987d50c19 0x3dc203810285a7 0xc9a064c0c906c2))) (q (q (w 0x1322013c02b004e 0x40e2f586230cae 0x48a14ec29d0d9d 0x32611b80c906e2) (w 0x19ec34882470d49 0x48e37086f30d8e 0x205204dc09b0d35 0x215c240423787ca)) (q (w 0xe5e1cb83d2848f 0xeca153c2a70d81 0x9a0d7c3b9035e 0x7ac18a43b9800e) (w 0x7ae38486e10d4a 0xf4e36587b50d31 0x6bc03c82e50769 0xb8c17383b285cb))))) (q (q (q (q (w 0xed620e838885c7 0x6ba203c42907c1 0xefc1da41af852a 0x27c02087fa876b) (w 0x106144813503ce 0xc3a214c3750859 0xcbc3df442d9192 0xa0e14186f28863)) (q (w 0xbb418782c11101 0xb061648445015a 0x138c25884b30305 0x60e2f885a90b5a) (w 0x173434080410d51 0x10d60c184710016 0x5d621a81750cd5 0x1ab433881830015))) (q (q (w 0x2cc34f417582ea 0x5d433a86db0d62 0x240c066842d0116 0x88403382c107c6) (w 0xb241e2882f0506 0x10940c6819d034a 0x90a059c43101be 0x5d639c848d06ee)) (q (w 0x242c580410b89 0x60e03e855d0692 0xddc247824501ad 0xeb4059882f0306) (w 0x60e0e588868167 0xb840c184310165 0x60e46983e08167 0x6940cf83f50ffe)))) (q (q (q (w 0x123417081750352 0x1572059c0b3082e 0x35a0bac0bf0082 0x6c425d418d868a) (w 0x2ce24b80b2833f 0x6c61ba8377000d 0x1ce20e5c5971225 0x125c43a4245883a)) (q (w 0x12341bb82e48507 0xefc20e84290916 0x6ba059c0b3092e 0xd020d7c37506ee) (w 0xf9437e404d809a 0xddc03d42c18dee 0x10bc09e407b86ea 0x37e24a80de827b))) (q (q (w 0x2b42c789030199 0x2cc06f83770b7a 0xecc13185bc819b 0xb2c163844285c3) (w 0xeec0d185bd04ee 0xe2405982e1052a 0xddc1ba841d019a 0x208a066c0b302ce)) (q (w 0x68e20386010352 0x69c411843907b5 0xac414a83b100f2 0x6ba0d1c4270346) (w 0xddc03d81a305c2 0x33421380b306ea 0xd1406b885480f7 0x63203dc0cd00f6)))))) (q (q (q (q (q (w 0x1ec20e884f06e2 0x2cc1b885bc80f7 0x23340cd879e819b 0x1a94144883f0ee2) (w 0x17cc37086c70df2 0x1cb42a4882f0de6 0x197c22885990b22 0x63613c86b081af)) (q (w 0x6340cdc3ff08a1 0x1654410418d87ca 0x171c14f88cd059e 0x1e443e4871d0a92) (w 0xa242c985990b22 0x1b7436186b308a2 0x1bbc2f586230cae 0x16f413580d7031a))) (q (q (w 0x2cc1b8836100f6 0x9ac3f340d781be 0x1bf435a82130b7a 0xdc403d80b301ae) (w 0x2cc0b380d781be 0xc9c19588f482cf 0x1fc1a1816705a2 0x1fe03d80d70682)) (q (w 0x35e0df812902b9 0x4ea094c22d0e21 0x214051844b059e 0x23342be829f0b8e) (w 0x1cb43e48289107e 0x11442c885490b32 0x5760d084428277 0x1bcc35882150d3d)))) (q (q (q (w 0xd1c1f180c10336 0x33413582b101c6 0x59e03d807f01be 0xddc03e818d80c6) (w 0x162a0d0c07b06ea 0x2403b85210276 0x16640c687c90692 0xd840b381a108a2)) (q (w 0xdd4066826b06ee 0x118a066c07b06e2 0x4ee1f185ab0e56 0x9dc1ee82c702b9) (w 0x9ac09d80e311a6 0x37c37e83710b7a 0x3342ea86f10d6a 0x1fc20b807b0052))) (q (q (w 0x90405e40298166 0x90401480bc80f7 0x2152014c02900fe 0x1fe033806b05ca) (w 0x1b52059c3c10279 0x2f636986d101ca 0x1a1436a81ef0a8d 0x33636986d10d56)) (q (w 0x1dd40d58151039d 0x114406fc5930b22 0x2cc066880101cb 0x2ce326802906e2) (w 0x16442a488c71211 0x1aac10d86d4819b 0x15241ac887e8277 0x4f617784510b22))))) (q (q (q (q (w 0xfac10488e711ad 0x171c1af84710796 0x164c2c887750a3a 0x84c41f828908a2) (w 0x1b3c35586bb0daa 0x176c32386cb0da2 0x2cc3268159027a 0xce4014836106e2)) (q (w 0xa41b8864d1212 0xefc0d282c88167 0x2cc064819d092e 0x2ce1ba8029084a) (w 0x1a643e781e503a9 0xa5209ec3b10256 0x1c740b5813d02da 0x11542d2859107c6))) (q (q (w 0x1aac342821303de 0xdd41b880290daa 0x224a098c1550262 0xddc1ba83710346) (w 0x3360668450827b 0xdc41b080290262 0x2cc09e827d02aa 0xa405981550ff2)) (q (w 0x4f60aa80b28263 0x16540a2c1450d49 0x47445680e682bb 0x5e4101820503aa) (w 0x147438e85490962 0x164c2c8859d0eea 0x1f3c0f28459002a 0x1b5435586990426)))) (q (q (q (w 0x21bc0ae41678d96 0x1d7c38e855b0ef6 0x11442c985910b36 0x334011828d0516) (w 0x59c48488e11216 0x4f419c80cd8792 0xdc4059813102b2 0xf82098c02906c2)) (q (w 0x6b40d483b1097a 0x324215837506e2 0x4c4059819d0052 0xa432683a88167) (w 0xddc1ba80b30362 0x4c613383408167 0x5cc100413d877a 0x16520acc20f049a))) (q (q (w 0x1644396871d04be 0x5760f2845b0b32 0x5ae05984250e69 0x116405e815f0b25) (w 0x1aac34c821303ca 0x68c03f40bd8daa 0x202a0b6c06700d6 0xc44059816d01be)) (q (w 0x11a06fc02902d6 0x7942df404786d6 0x1f3c10980cd02db 0x164c3ba81ab0d32) (w 0xce436a86ab08a2 0x37c188802902d6 0xdac1cd815c831b 0x18ac35b86a506ce))))))) (q (q (q (q (q (q (w 0x242c1ac865f0be6 0x63407283c9019a 0x5ac0c784790672 0x33606f83110052) (w 0x1fe206fc0ef02b1 0x336014816b019a 0x25c3a88131052d 0x51c0e1413183ae)) (q (w 0x14ac15085a10232 0x9c40f281590a1e 0x1d2431586a502a2 0x1f2438e84b10356) (w 0x16442ce87750a3a 0xe3422885930b32 0x1d44060827d017a 0x1ac09e804d0686))) (q (q (w 0x109442781ad0442 0x2cc066816b1212 0x794098404d8052 0x1dd438e81ab0d4a) (w 0x2cc03585930b22 0x18f205ec4510052 0x13405e41198426 0x2424212884f0442)) (q (w 0x136014816b019a 0x1fe03f84390f75 0x238205ec51d0231 0xa5c3a841318052) (w 0x1a940f281d7012e 0x1fc312822100d6 0x1c74215884f0916 0x22dc221413d8b22)))) (q (q (q (w 0x4f400583e31022 0x53c0d2806b0262 0x2424427848b00fe 0xa4026842b019a) (w 0x164c3ba80b302d6 0x5ac3fc404d88a2 0x1ce2026c04d0052 0xa402680c9085e)) (q (w 0xd9c463404d8166 0x1c8c050831880ff 0x92c30b40cd898e 0x1fa098c023003e) (w 0x9c4363407f851a 0xa432680e4827b 0x51e20e849081cb 0xa432680e50ff1))) (q (q (w 0x33405088f081cb 0x33625f87db094a 0x33a0a7c3f308ed 0xec2067c0e50166) (w 0x5661e08295027e 0x18940ac82951125 0x566072804d0166 0x1a643e7821302d9)) (q (w 0x57636a81670d56 0x1c3427680df09b9 0x1fbc00b81d70272 0x1fc02382231072) (w 0x12c43bd81450262 0x1d7c28e871d0a92 0x11542c985910b3a 0x7940a2401785de))))) (q (q (q (q (w 0x242c0ae88e1002e 0xf2419c81591212 0x218401480cf01ca 0x177200bc0e50166) (w 0x2cc00b804d0482 0x5e072871701ca 0x11e3b581010685 0x51a03fc0b30fb9)) (q (w 0x5c02683b9106e 0x20bc3aa40cf8166 0x33c200827d1216 0xee441b807f109e) (w 0xa40598017009a 0x2cc02683b9008e 0xac40304047802e 0x5c02683b9044e))) (q (q (w 0x213a023c0470166 0x11c03fc5c30322 0x1f72023c0b3002e 0x2cc02685dd106e) (w 0x5c059807f008e 0x11c01486d31002 0x2cc24b848e802f 0xa60268243002e)) (q (w 0x123a00bc497002d 0xa40598017106e 0xa60f18678802f 0x11e07580e903ad) (w 0x1882026c2f70229 0x89446a407f910a 0xd2c37540b3836e 0x1b6206fc859019f)))) (q (q (q (w 0xe0a072c2f105de 0x1e7a074c37f002e 0x1b52075c4510ea6 0xd2c36a40cf819e) (w 0x33e42c80ce8203 0xc0419781970fa5 0x4243d688f8822b 0x23ac39d406980d2)) (q (w 0x1a405541318652 0x51e1e2875c80d3 0x19ec348887b0d6d 0x57623781d482b3) (w 0x1b9a0b3c0e51095 0x1c020b5c6eb07ca 0x18c4352416d8c3a 0x21c42378894831b))) (q (q (w 0x63413880da832f 0x1a6435086970d4a 0x1bec0b6865881b7 0x12a028c051113e) (w 0x4ac1dd819d8802 0x133428c85b503aa 0x1b2a0d0c197089a 0x1a92072c16701ca)) (q (w 0x232c15041678b9a 0x1b8409e802d0fd6 0x19ec34886a50daa 0x59c06d41a38d8e) (w 0x227c00b80e481b7 0x4ec1ac81a282cf 0x15a41c881a08277 0xda43ce85b50a9a)))))) (q (q (q (q (q (w 0x9f444980db00a2 0x77c48481970276 0xefc199821f11b6 0x54443686b680a3) (w 0x9f444980db0356 0x16cc2a68775062a 0x65c1b4879d0b6a 0x7e43fa87f71212)) (q (w 0x15fa028c3bf00a2 0x39c10240db86b2 0xf941f7835f0c2a 0x1fc289851d0962) (w 0x16d42d985bb09b2 0x84c0f082fb06d2 0x59c06d86cb07a6 0x39419c87850136))) (q (q (w 0x65c0c480f70afe 0xd2c34e405180a2 0x1aac1a586ae80ff 0xd64083866e8137) (w 0x83c3c084dc81b7 0x17cc32f815910ba 0x19ec34880b30c56 0x36c35286d50e02)) (q (w 0x2ce0cb85270b6a 0x396449815110d9 0x2e413e83850606 0x4f401682a1054a) (w 0x1c042f281130e92 0x19ec34886a50daa 0x41e1df8051056a 0x1dd41f8841502bd)))) (q (q (q (w 0x41c06d85250426 0x238405984e30a6e 0xefc0cb8051056a 0xefc015889280a3) (w 0x125c14980ce8057 0x3dc02840b3802e 0x98c23240b38166 0x27c3be884c820f)) (q (w 0x8bc08981e3005a 0x1c0438486e10d8e 0x4ee33d86910d4a 0x23c05088ad0111) (w 0x1f6c26b84a504de 0x18540dc88cd097e 0xc4c33385ff0cda 0x156c258800f10de))) (q (q (w 0x16ec27185130a9a 0x1ed41b485b50b72 0x1f8c3564089845e 0x26412b8002811f) (w 0x185415187371112 0x138c2898537016e 0x362001c02d0226 0x149c0dc88d5036e)) (q (w 0x23c1c2836d0006 0x177c34380b50d7a 0x8bc044864b0c2e 0xd7c194832f0602) (w 0x1f8c34a400386ba 0x1a6c33f866906d2 0xcbc1d385f10006 0x5ec35c40038652))))) (q (q (q (q (w 0xb405b84df0e3a 0x1b2408a85f10226 0x1a9c34987d30cfa 0x4ec19783010006) (w 0x2cc07b832f0652 0x23e3eb84108007 0x1b6205ac0b3077e 0x226376869d0112)) (q (w 0xc24083802b121d 0xefc18080890616 0x2d446d81f903be 0xc1af835d069e) (w 0x144c18940898166 0x5240ed40b58b6a 0x16d412880b70a26 0x27c3ce852309be))) (q (q (w 0x8bc38486e10efa 0x1a9404787010226 0x7e4044867b0d22 0xefc00188db03be) (w 0x23a2001c0b301ee 0x44c026802d013e 0x1a9437586c70dc2 0x1f6a026c67b0d22)) (q (w 0x1c74142831f11f6 0x139426f87750f92 0x44c04f80b709c2 0x19cc34486d9005a) (w 0x186c2f1869d0c9e 0xd7c1ae834f0d7e 0x7e4443804d002e 0x5c141849703be)))) (q (q (q (w 0xefc05980f70006 0x78c18981268007 0x12c42da8513045e 0x38c015404d8b76) (w 0x1fcc1f186770113 0x19ec335821309b2 0x1fd42d98775009a 0xeb41be836103ee)) (q (w 0x1ae2026c3610f66 0x23e0f1819703f6 0x2ce38086e30cfa 0xeb40fb87f5009a) (w 0x1f540bd404d8006 0x2f436c40e38f6a 0x1b84093834f0a4a 0x1ed2071c1e301c6))) (q (q (w 0x38c35680b5816a 0x16cc05e867281c7 0x19ec33587b5069e 0xeb405980e30ce2) (w 0xeb40cb81f70fea 0x1c02026c04d0006 0x2240c640b3816a 0x1a7434a84d907c6)) (q (w 0x1a9c3528369069e 0x7dc3fa804d0d36 0x6aa026c003075a 0x91c3ba83e30112) (w 0xf4c10983690b66 0x65c48483590dae 0x13419780cf11c2 0x7dc3fa83bf0eba)))))))) (q (q (q (q (q (q (q (w 0x392044c003075a 0x15fc0f5870904fa 0x23840a280890e02 0x1d741d6804d065e) (w 0xc0fb87f5077e 0x11fc10787a2809b 0x22629385b509d6 0x12c42d0885104a1)) (q (w 0x2f62da85bb0a26 0x1be401582b10e79 0x2540ea85130112 0x217420083c30256) (w 0xd5c1ad80bd08fe 0x1b5438081e30226 0x197c2f9862b0cf6 0x65c0de803301ae))) (q (q (w 0x51406788e1075a 0xefc3ae804d0652 0x22600181f70fea 0x2f62d684b101b5) (w 0x6ac44982910055 0xca44708089017a 0x1d743fa804d037a 0xe1df800303ee)) (q (w 0x1a92015c34f0db1 0x5aa026c67b0166 0x702044c16d002e 0x1a72059c2ed009e) (w 0xda41b186a7002e 0x193c00b8662817b 0xb24059818a81af 0x13602686e08167)))) (q (q (q (w 0x145447c872d02e1 0x4d4169841306c2 0x13437986910d4a 0x236c0e2830a81b7) (w 0x32206dc14701b6 0x172c06d80cf00a2 0x14606d80cf0192 0x1632013c0270011)) (q (w 0x32206dc0070696 0x36c2a080e38006 0x940ba40db800e 0x36c20880090b16) (w 0x3961da807d000e 0xe3c07283ad0aa9 0x1f61da807d000e 0xcbc2508025017d))) (q (q (w 0x162a012c00701b6 0x157403e843f016a 0x36c2088009004a 0x1772004c349000e) (w 0xd4a004c00908a2 0xda401340258782 0x11e42a8402786c2 0x1c01385910eae)) (q (w 0x193421f40078012 0xd3c2244009800e 0x10fc00b86510012 0xc43f04007800e) (w 0x27c05081f30e46 0x4bc2a4850103a6 0x7540798399075e 0x166439683ab03b2))))) (q (q (q (q (w 0x164438e813503d2 0x9e1a586d68013 0x64424682e7091d 0xdec1bc80068063) (w 0x2fe3b6887880fb 0x1ac434f817b0ce9 0x108420f800681b7 0x41e0f286a681cb)) (q (w 0x1a08ac3d70765 0x186030806500c6 0x452031c3370645 0x220a032c2c50566) (w 0x8ec23f41158732 0x23f40ea4127881e 0x106420d8006825f 0x2e4040808c8277))) (q (q (w 0xf943464081816e 0x4f604e81c8811b 0x15f20a4c223025d 0x3a20acc289103a) (w 0x208c40f810b0062 0x42e1bc84228063 0x1a6a0afc2910765 0xca40a340bd817a)) (q (w 0x3ee07d879c82cf 0x5bc33b80b50d41 0x6ca0b8c40301c6 0x13643584175865e) (w 0x3dc1b4871507ca 0x1b6a0bdc0030806 0x100c071817b02ce 0xbec09440e38006)))) (q (q (q (w 0x133439481d90502 0x16a4289854d054e 0x1bec20285f7074e 0x1ae204fc1e3013e) (w 0xe9c417809f0016 0x5b4380833901ae 0x19f4353801701ee 0xca419782ab02e2)) (q (w 0xe9c00b80c9028e 0x1ccc42f84ca813f 0x1fec051844b065a 0x1cb438e8549060e) (w 0x7a42cc85910012 0x4a617b84368013 0x1b820b8c1130cf5 0xf620bdc6eb06c6))) (q (q (w 0x2d43164189884e 0x1761b4805c8323 0x37a0d0c46d0355 0x11b40e640df8602) (w 0x5661c781588347 0x131a0d4c5ed1229 0x1ada0d5c2d7032a 0x6be35781ad869e)) (q (w 0x183204dc0c90135 0x14642db81db1116 0x18320d8c5730e5a 0xc941b0809705ba) (w 0x6c43cf827d11f2 0xca423581df032e 0x12b40e586b28363 0x4d40d8803506c2)))))) (q (q (q (q (q (w 0x1ac434a81670d02 0x26c19480f70d72 0x3ea01ac0f7035e 0x26e2d4831f0b6a) (w 0xc6c3cf80850279 0x3ee2a685af062a 0xd435683691221 0x233413d413d8d72)) (q (w 0x4f42a685af0636 0x174c31f8289050e 0xda434a86b1071e 0x1aa401a86ad0d72) (w 0x1abc07b81ac806b 0xd60018035002e 0xc209ec26b0549 0x10343a740318642))) (q (q (w 0x1e9c2068198835b 0x6be1f286768333 0x6c634881ed0cf5 0x6c404681ed035d) (w 0x3241aa816a835f 0x5bc36841b18602 0x7bc16080030362 0x6c604681af07ca)) (q (w 0x6ce0b780c9019d 0x1a440f782c10006 0x1b0a0d7c1af0362 0xf9436e41b187ca) (w 0xf941f78102836f 0x6e63ea87c48207 0x5aa0dec3e50ddd 0xc16041bf869e)))) (q (q (q (w 0x39403c83ba8383 0x71600b81be80f3 0x11b40e241c982da 0xf94311851a838b) (w 0xfb41b78103006e 0x1c7402287810902 0x8e41d384550b22 0x724236818d0176)) (q (w 0x11642c8875703ca 0x94205dc46d031a 0x2ec0e041bb8376 0x6f60de80bb88da) (w 0x2261b483630111 0x1ecc04683ad02d9 0x153439685b50ff6 0x20bc04482bb0a9e))) (q (q (w 0x6340de82890176 0x1ed40b6408988da 0x1e820e0c46d002e 0x16bc3fd808d013e) (w 0x2240b581c10b6a 0x20bc2368289031a 0x76a044c1bd0176 0x6bc09a87fb0ec6)) (q (w 0x324194882f011a 0x6f404481b70176 0x8dc0c685af0a26 0x59c236801702da) (w 0x2ec0648089036e 0xf1a04fc5b5011b 0x188c32b840f030a 0x234154847f0a4e))))) (q (q (q (q (w 0x11ac0ef818d046e 0xca43e183ed015a 0x5c0b681bd013e 0x6dc05d80c908da) (w 0x3242bc83e30112 0x6fc04481b70176 0xd7c081408988da 0x166439681ad07da)) (q (w 0x1d5c39080bb105e 0x11b40e2816d0b22 0x16443ab8087037a 0x5b404482c108a2) (w 0x2260d881c508da 0x122046c1350291 0x1a943798691071e 0x27e13886088093))) (q (q (w 0x2b637182690d4d 0x2b205dc16f0dad 0x4d43f585530a32 0x2b637186a70512) (w 0x1b8c056844b0081 0x42405540418d4e 0xca4055c8f9064a 0x22c27487a8815b)) (q (w 0x9ac15088330a7a 0x15e413e86c90cfa 0x1a9c0f386c9005a 0xca405586930cfa) (w 0x2ae07b87f68117 0xc04055408b8116 0x22e04580bb8176 0x19f436480410de9)))) (q (q (q (w 0xc04586930176 0x103c11887468083 0x98c1d9408b8266 0x40e12d825c8177) (w 0x42631385ef0e1d 0x1f4c33e808f0d4d 0x1c04055832f0602 0x106020814701ee)) (q (w 0x197a047c0030cb5 0x78431d40ab81ee 0x94402185268267 0x4cc03a80730446) (w 0x23c021c63b0c7e 0x53409a863a8267 0x4cc0c9807500e2 0xe402b80370076))) (q (q (w 0x149c27f805300aa 0x94c109863e806f 0xd543274037806e 0x18cc0b786470192) (w 0x2ac099803703da 0x3241a5864e806f 0x10c32d40398c8e 0x79431d4037806e)) (q (w 0x10e3c980b68077 0x35a029c03b08a9 0x1fba02ac36306d2 0x18ec117803b0f06) (w 0xd843ee865e80af 0x944110886f069e 0x166c2ce855b0962 0x198c01d807500e6))))))) (q (q (q (q (q (q (w 0xee029805701ae 0xe432d4053811e 0x18dc0b380530076 0xde01d865b006e) (w 0x21bc2ac853700ed 0x14c01b864b00aa 0xe607b86e8806f 0xee22b858311bd)) (q (w 0x7c011838f1201 0x14e30d82f70042 0xda400f80230635 0xd202ac0170c5e) (w 0x18bc010801f03ba 0x154c28c8607002e 0x8c075405580aa 0x15402bc6270042))) (q (q (w 0xd3c315405380a6 0x15600b84930c36 0x146430581dd0c0d 0x18bc010801f0ae6) (w 0x15401080230f3e 0x1c6228862680ab 0x10a02ac05500ad 0x10e00e801f0226)) (q (w 0x1464010801f04c9 0x185c02b88090bfe 0x180c303805500a6 0x184a039c3d10ae6) (w 0x7dc3078773114e 0x15400e802300e6 0x14ec029861700ae 0x14e1c783d10ae2)))) (q (q (q (w 0x14e02980030c3d 0x7600e8023114d 0x183a011c05300e1 0x184c2cc87c9003a) (w 0x10c2ff401d8046 0x14c01d86268047 0x167422c403b85ee 0x7c11787f10a32)) (q (w 0x14c31386070042 0xec32a8616803f 0x18bc00b861b003a 0x189c30381e5003e) (w 0x181c0f2802300a6 0x3ba00ec0530c4e 0x7e101820b01a6 0x210c1058177079d))) (q (q (w 0x21404185070a56 0x3d416b80a700b2 0x181411c8879008a 0xdc00e851d0e26) (w 0x8e45486f48043 0xa240f2800908ad 0x1e82004c037003a 0x10e2da803b8b5e)) (q (w 0x1f6a029c0370e21 0xdc3924055806e 0x1c601b84be80af 0x129a039c0370985) (w 0xdc02c4075806e 0xdc2604059803a 0x742634077803a 0xdc2654085806e))))) (q (q (q (q (w 0xdc386408f803a 0x7439140ab803a 0x34e00e84a4816f 0x35e00e80371165) (w 0x29e00e8037014d 0x3ae01b801d10ed 0x223207ac037111d 0xdc46b4133803a)) (q (w 0x52600e8316828f 0x53601b801d05f1 0x30a0b3c01d05f9 0x3f2061c037003a) (w 0x31207ec01d006e 0x8d2062c01d006e 0x3620b6c037003a 0x70a06cc037003a))) (q (q (w 0xdc01e4177803a 0x63600e826e807b 0x33600e80370199 0x6a20c9c03709f1) (w 0x26a0d4c037003a 0x3ea04dc037003a 0x740d540fb806e 0xdc084401d806e)) (q (w 0x4260428054806f 0x15206dc0db0db5 0x32e088810d0196 0xcf40b3835100e1) (w 0xd8c00b86e8821b 0x17aa0d5c6df0cba 0x6b62fb85e70806 0xd841b283410dd1)))) (q (q (q (w 0x6c629f8054835f 0x1ce405982db0315 0x1a409840b3892e 0x19b40cf86bc80d3) (w 0x19c07441318d2e 0x170423f406780d6 0x62e227803880d7 0x62c37583ad0321)) (q (w 0x1a42bc418b8d3a 0xc0c586d900d3 0xf140ba418b815e 0xe4067818b0ce6) (w 0xe406f4175889e 0x5bc33940df889e 0xd741af81088317 0xa64045836d06de))) (q (q (w 0x5d434485e30fc6 0x1bac00186e5006a 0x62c020844f0072 0x12ea01cc0df0d9a) (w 0x202436c408b85d6 0x22c0a986730512 0xe424b81750d12 0x1b941c780f70dd6)) (q (w 0x1a7401a86bf0006 0x85c0be85a48117 0x1ce039850c81bf 0xd8c02080170115) (w 0x5f636e817586d2 0x4620c5c1750d0d 0x144428e822906c2 0x62c0018665104e)))))) (q (q (q (q (q (w 0xd405e80170082 0x22407184f48233 0x1ec00b804102fa 0x464064803506c2) (w 0xd8c015807b8006 0x1de2015c07b0116 0xc7403c407b892e 0x1ec39c810b06f6)) (q (w 0x125c1df841d0f2a 0x1b54182881280f3 0x2b401680b9011a 0x202413e867b02e2) (w 0x145c1c7878d02a6 0xf14348841303c2 0xd40d286a50592 0x42c246807d0442))) (q (q (w 0x1bcc24b86c70e72 0x221c067407b80f2 0x12203ec497002e 0x100401a807d078a) (w 0x1a92024c07900f6 0x1a443798159026a 0xbdc0bd83c5077e 0x12437080170116)) (q (w 0x19c05940798d8e 0x1ef203dc41d048a 0xbdc03d8123092e 0x12437080170116) (w 0x4fa024c3ad00f2 0x5bc0344079834e 0x1f60dc887880f7 0x1360b780490099)))) (q (q (q (w 0x5bc194804900a1 0x40401c404d809a 0xe6024804d0192 0xe2024c339019d) (w 0x61c22240398006 0x1fb406e404d87b6 0x11c1274051830a 0x12c42c8871d045a)) (q (w 0x8ac0ea40478b3a 0x32403f408d8272 0x3dc352407f8d32 0x2ce34c8359015b) (w 0xd3c35240b982de 0x1fc05c806881c7 0xfbc04e810880ff 0x158c2a683a10636))) (q (q (w 0x50420781210136 0x7dc1c782870662 0x22c00b86a7078a 0x1a941a7835d06be) (w 0xcc33480bd0b9e 0x1a7c34b82890172 0xc07b807f0d36 0x3cc46780b08067)) (q (w 0x51c3ce808501da 0x230c07d826b0b6a 0x137c29988bd1006 0x534143840f0abe) (w 0xe3c14481750662 0x1a434d407f805a 0x2e433485cf00fe 0xc34f80330cfe))))) (q (q (q (q (w 0xce05686970166 0x5c34e80f701c5 0x6a2019c0330d4e 0x1a72034c38f0332) (w 0x22c374807f83ca 0x22c22986e8810b 0x2761f680568137 0x14a04dc0850135)) (q (w 0x14e43c80f90132 0x1dd404cc0890015 0x201a056c4530b26 0x193437640b18722) (w 0xc3c09e86be8167 0x341c586730122 0x15c284814b0226 0x2c109835d07de))) (q (q (w 0x50c04285e306be 0x16643e485930eea 0x1abc04d859d0962 0x1afa006c0b30dd6) (w 0x1c426b8081005a 0x44c06f835f06ba 0x1e3418085e30ce6 0x114c2ce84b10b36)) (q (w 0x1bac042800d0d12 0xb604586e90166 0x62437280090d39 0xc3c35f86d911a6) (w 0x11c41f1816b0caa 0x164c3ba86ed0bc6 0x214006868908a6 0x22c37480b30dd6)))) (q (q (q (w 0x1aba004c02d0122 0x2cc37580090426 0x32a004c0b3019e 0x93c12681730106) (w 0x12c42a28203040a 0x16442ce851d0e3a 0x1882006c2230b26 0xb611487650b7e)) (q (w 0x7440788393051d 0xafc15e84630d7e 0x7404780550a5e 0x12c440c8251032a) (w 0x16743c887c90eae 0x11542c985990b22 0xda41b7836d070e 0x84410782290bc6))) (q (q (w 0x1dfc04586e9005a 0x22c37480090452 0x8400080a68013 0x5cc10140018f02) (w 0x8a40a4824900ae 0x1ba403f8008803b 0x1c2004c6af0116 0x10437f4021869a)) (q (w 0x20601a86b480ff 0xe2041c34f0011 0x21600b8009069e 0x13aa041c0170105) (w 0xd4109802b1092 0x2162045c67103c6 0x3dc01c807b0192 0x23e1a6810c80f7))))))))) (q (q (q (q (q (q (q (q (w 0x26e00180f70365 0x2aa053c6210069 0xc6c206840f0146 0x36c2a682890076) (w 0xd7c0bc85c900ae 0xcc098831306ba 0x1dd42da85130452 0x26c05385b30a3a)) (q (w 0x21402080030056 0xca015c0350072 0xe404d802b0116 0xc03d80850082) (w 0x5c004400381ee 0xce43486fc8057 0x1a8a01ac003002e 0xa600186350052))) (q (q (w 0xe61c983950199 0xaea01dc5570de5 0x117a020c6e10e36 0x45439382ff016e) (w 0xd3c37e407b8a56 0x372045c003010b 0x1441c7813700f6 0x3c37986a50b42)) (q (w 0x1c743c684b1069e 0x164c2c8859b0b3a 0x1ee014808b0fbe 0x2403d834f04b1) (w 0x5541f1807b802e 0x1b54178803a8117 0x66c135830c8077 0x241a786f30076)))) (q (q (q (w 0x240458085002e 0xc1f18155002e 0x16442a4887e8077 0x1b840bd845105ee) (w 0x55401d8033069e 0xee00180170012 0x19447680950e79 0xfdc01d80310872)) (q (w 0x99c0304031802e 0xee01881890762 0x13c15983a51125 0x5c01d8095034e) (w 0xc40c4841707b6 0xc1a785668063 0x5c00481550062 0x5c0aa80328077))) (q (q (w 0xd3c37940338006 0x5c40c281ba809f 0x1b54285865500f6 0x23409b82f102ce) (w 0x9640f281d50a56 0x164438e81430d4a 0x1eac1c7859d0962 0x11442c98791009e)) (q (w 0xec01980170012 0xce04181550062 0x1bcc01dc5e90081 0xd41a780170012) (w 0xcc0aa80170012 0xc3fc40178062 0xce00186f08063 0x1b4a01ac0030cf1))))) (q (q (q (q (w 0xc36f40418006 0x1960018334809f 0x1bf203dc0030d89 0xc24d40858006) (w 0x26e00186a28117 0x17ba051c0030ded 0xc34740a78006 0x2de00185bc8167)) (q (w 0xb0205cc0030eed 0xc44e40c98006 0xde00180368197 0x6ba031c00300c5) (w 0xc0d540cd8006 0xe00184d0819f 0x28a06dc3410011 0x114404240df83ea))) (q (q (w 0x46008819281c7 0x2201dc03b0109 0xac400440f1855a 0x3de1b9800881e7) (w 0x2207cc3430011 0xce41be4009868e 0xe6225803881f7 0x1c0c04d81e10165)) (q (w 0x42e32680c88203 0x982086c5b30955 0x59c055826d04fe 0x58c0b280c7018a) (w 0xe441018205079a 0xf9c1f4807100ae 0x2ac063820a80e3 0x102c1e5835100ae)))) (q (q (q (w 0x1ea063c51d0812 0xd4404781ff00e2 0x14741c883d502ca 0x120c2da85750a3e) (w 0x28c1f383e9018e 0x1fc1148365014e 0x83410340718216 0x1c41e6833b08ee)) (q (w 0x32405183e30a3a 0x434085807f0452 0x1c6040810b00fe 0xcc00180430599) (w 0x17f424040438146 0x23e00480cd0182 0x26a063c2c307bd 0x31c0408229011e))) (q (q (w 0x1fc23b820d061e 0x20b448680f8811f 0x20c400440cd8b3e 0xa4275410d81b6) (w 0x2441068115806a 0x13c3ce85bb0962 0x20411480f70233 0xa442240f780fe)) (q (w 0x3a419580350c1a 0x1fc1b082df01ee 0xc9a074c081041a 0x162408c80f78c82) (w 0x33418480e901f2 0x11dc04780e1021a 0x38603f80810452 0x1fc027804300f5)))))) (q (q (q (q (q (w 0x3a4195811481d3 0x83408680cd0612 0xcc15485bb0962 0x1fc04082290146) (w 0x2408283b6819b 0x33418780c701b6 0xf8c038847701c2 0x1c606480410216)) (q (w 0x1214099835b00a9 0x84444840cd814e 0x4cc06980550186 0x21b405382f505e6) (w 0x334204840b0796 0x80a061c09b0472 0x18142d9851d03fa 0xf8c06181650472))) (q (q (w 0x26c1f483e70722 0x324085807100fe 0xbd401b40c38146 0x404097818f023e) (w 0xf04095813f0166 0x26c1c883b30c8a 0x1512059c29104aa 0x2a42da80290a26)) (q (w 0x2cc20080e508fe 0x1841488327012e 0xdb41b783610136 0x2a603f8229019e) (w 0x80c15c82110361 0x58c0b280368167 0x14742ba82f50166 0x16d42d984cd073a)))) (q (q (q (w 0x2a401980030552 0x28c1c880a70452 0x1fc1b6836f06ca 0x42c1f483e70186) (w 0x11fa01bc0710146 0xdc040407181fa 0x21c3c080aa806f 0x23341a680c48167)) (q (w 0x30e03d80a7009e 0x36a064c0f101b5 0x1b400440cd86c2 0x103c09c806a80db) (w 0x3cc1ec406b847e 0x2430c80da81a7 0xc3c13a806081cb 0xecc02140e9800a))) (q (q (w 0x10e4219826307e6 0x18423a830f08ee 0x1144027807b01d2 0x3a601486550122) (w 0x2f606781e50179 0x11e4085c1970f96 0x241c3ac80e8821b 0x4340148655009e)) (q (w 0x1a9a074c0290caa 0x43607481e50c9a 0x43408ac64d00fd 0x24c1fe40e981d2) (w 0x196032830a821b 0x182208cc2af0cf9 0xff4049830f04d6 0x44c127820d08ee))))) (q (q (q (q (w 0xdc0518655006a 0x16ec25885b50ac6 0x23c21c82e2823f 0x10c0048105000e) (w 0x244187807b11a6 0x3ec03380b5006a 0x3a4314811f009e 0x8bc1b0848108f2)) (q (w 0x23d407b40078136 0x201415480f90066 0x26c11780a3023e 0x1e00380e90caa) (w 0x4740b080c501c1 0x210c1018043119a 0xadc10684d500f6 0x3a41ef84770102))) (q (q (w 0x33c1178479014e 0x14742da854d0a26 0x1c02787b50b66 0xb2a033c0a30136) (w 0x23e048830f0176 0x10cc027807b0086 0xd431480670872 0x26c003804f016a)) (q (w 0x3c40044007822a 0x1d5c10288050182 0x13ac29285230a3a 0xf7c23b8081041a) (w 0xfcc07480350136 0x193405c807f000e 0x5cc06180e68087 0x93c126811d0222)))) (q (q (q (w 0x12c40ea88430406 0x284289854d0a3a 0x1f42da85b30b76 0x83402780cf120e) (w 0x26c23b856f0102 0x1fc05c80430122 0xf24074864d07e6 0x4341874007800e)) (q (w 0x19e0cd86f48087 0x1d5c477876f0199 0x1f60cb84550b22 0x234c13b815f00ce) (w 0xfec21c843304d6 0x11d423b83e30086 0x1f2033c00701d2 0x3a405b808f11a6))) (q (q (w 0x1942198439000e 0x11dc23a83fd0126 0x9ac021406580ce 0xf8c03286fb0912) (w 0x53c326800708ee 0xc3c06380e48087 0x141fd821d038e 0x3fc08c40658086)) (q (w 0x65c106800700ca 0x19aa032c64d0086 0xe7c0898111003a 0x12c4007824d049e) (w 0x167428e87570f1a 0x3e2c985910b36 0x17dc353800d0d71 0x11542c887570c1a))))))) (q (q (q (q (q (q (w 0xfec06380db06c2 0xadc10680e9061e 0x1403280070122 0x4a437d401d8086) (w 0x3a400e88630dc6 0x65c03280070caa 0x41409d83d8803b 0xfe407880db0012)) (q (w 0x6c0b980388013 0x11c10182f706a2 0x17dc35386b90dc6 0x1524258876f049a) (w 0x167428e87570e3a 0x2422a85930b22 0x8340748197003a 0x1940038655056e))) (q (q (w 0x163268043000a 0x93a003c03f08a1 0x11fa004c25102b6 0x1fb41d0401b8172) (w 0xe607a801d87d2 0x164c2ce87910962 0xda42ef8455007f 0xdb420580ab0452)) (q (w 0x234400380bd06de 0x226400283690d96 0x18a003c3690dba 0x21e40008097015e) (w 0x164c2c887570e3a 0x794023c4530087 0xe2031c6ab0d32 0x164c3c883910ba6)))) (q (q (q (w 0x19622a859d0962 0x19402185cf0071 0x164c2ce87910962 0xe44002806308aa) (w 0x14e201cc40b0156 0x1a5c13e859904e2 0xbc1e083b308a2 0x7c40f281ef0202)) (q (w 0x100407e84b70072 0x11a017c00500c6 0xbc35986a101be 0xda41b0847b000a) (w 0x1e003836f06da 0x1e00387190095 0xbe14e875b0d31 0x2ac0f2803f08b1))) (q (q (w 0xdb4201840b0d3e 0x3d201cc47b06de 0x2ac258803f80a2 0x1bbc22a840f0b3a) (w 0xdbc1b6803901be 0xe641781ad08f6 0xbc01c81970f31 0x1832003c007000a)) (q (w 0xbe22885910eae 0xba01cc1250741 0xfa401c4007800e 0xa6c39f402f8722) (w 0x12c42c9879107d2 0x7f408d40398b3a 0x1543c3852b0266 0x143c3ec83e307d2))))) (q (q (q (q (w 0x17dc13986b90d92 0x14743c886fb0722 0x1c36b835b0b26 0x1c36b834b000a) (w 0x26a003c451000a 0x27c03d40438f66 0x1040548080808f 0x18e00380a3000a)) (q (w 0x158c00280470081 0x18c03f80430b6a 0x10e00380370146 0xf04023c15f00c1) (w 0x1fc40c808080c7 0x32c02180030a62 0x1cfa032c00700fe 0x2040b0816502ee))) (q (q (w 0x16cc2b18575072e 0x26c00d805f0b6a 0x194002804100fe 0x10c019807f0006) (w 0xe00380370146 0xf7a003c34b0081 0xfcc20a882501e2 0x3241ef401b8006)) (q (w 0x183400183f306c2 0x10e22885910eae 0x46008803d01b9 0xf60888211049d) (w 0x4dc01e83570021 0x1ae4028815d104e 0x12c400d86f5032e 0x11642c8859d0e3a)))) (q (q (q (w 0x17dc36b86a703ca 0xf24002846d0086 0xd8406440118006 0x120403685b28037) (w 0x3c423b820d0036 0xc1f980811082 0x4404d80b900fe 0x1d5c25586aa8007)) (q (w 0x141a584510b22 0xc00280270006 0x19340018005000e 0xb64087804c8007) (w 0x22420a83db07b2 0x2fc240400587c6 0x1e38e87570472 0xfbc23881810741))) (q (q (w 0x16410c80d48023 0xe3c0cc853500d2 0x2603980088037 0x6c0768233002a) (w 0x1dd4008859d0962 0x164c2f6838f0f22 0x1d5c2cc872d0a6a 0x1a200ac4530b22)) (q (w 0xfbc04e401b86be 0x10e00186b6804f 0x1b82026c0030d21 0xc36340518006) (w 0x196001870080bf 0x1b52033c0030de5 0xc042406d8006 0x1f600186a480e7)))))) (q (q (q (q (q (w 0x1be2042c0030115 0xc2f9408b8006 0x24600185a0811f 0x238204bc0031035) (w 0xc071409d8006 0x2860018708813f 0x542051c0030825 0xc0a240a98006)) (q (w 0x2d60018170815f 0x12205bc0030fed 0xc12c40498006 0xee001803a8173) (w 0x1a2001c0030061 0x1ae2018c35f0032 0x5635885d3002a 0x195400582bf001d))) (q (q (w 0x65c22985930eea 0x3e0a180150426 0x40c00f81690745 0x4029850709e2) (w 0x1bc43c805900ee 0x11fc3c082a90032 0x14743ab871d0ede 0x1ac22985930b22)) (q (w 0x19403e8097071e 0x604780670086 0x1a0445e885d0035 0x1cb435886950d72) (w 0x1eac2c887570b32 0x5622985930f22 0x7e3ba88b90061 0x64022836d0211)))) (q (q (q (w 0x1a7c011835d06be 0x1cb43ba88b9003e 0x164438e87570b32 0x114c2c987910f56) (w 0x15c16a816c803f 0xd7c45e87e90e4e 0x1a4c1c0838f06ba 0x5400f86f50d4e)) (q (w 0x164438e85990e5a 0x114c2c987910f56 0x61888001001e 0x166439680310139) (w 0x68c1f785910eae 0x45c05b85930eea 0x114c2c987910f56 0x25c01f400f8002))) (q (q (w 0x49c00c805b0156 0x16442ce87570962 0x10c032806d08a2 0x4007808f00ce) (w 0x1ab40bf801a8003 0x1dd400887ab0002 0x166439685930f22 0x114c2c88757071e)) (q (w 0x1dd400887ab0062 0x166439685930f22 0x114c2c88757071e 0x1ac4109802c801f) (w 0x3bc457400f801e 0x1d2c3cf831b031a 0x89406b80ab051a 0x1b2200ac787071e))))) (q (q (q (q (w 0x12cc2df80a50512 0x9c02a84db002a 0xd3c006835f02ae 0x147410986e30bee) (w 0x16442a485990e5a 0x2c0e8859d0962 0x1e441c787750022 0x437a84530b26)) (q (w 0x1882006c00f0d72 0x114c2c887570142 0x4006804300ca 0x122006c0830003) (w 0x4015803b0caa 0x22007c00d00ce 0x1f405c82e9007a 0x1cb42588043011e))) (q (q (w 0x16642ce834d0072 0x22c033802b08aa 0x2d40a18001002e 0x28a000c00d001e) (w 0x404f85910e3a 0x1832000c00d00ce 0x2a004c6b911a2 0x1dd40428001000a)) (q (w 0x16443ab80090b26 0x6d4432400d88aa 0x40d084150882 0x16742588197010a) (w 0xf8c2c887570012 0x11542c987750346 0xf0403c873c8013 0x184322815f01e6)))) (q (q (q (w 0x34c030400f882a 0x2540124011882a 0xc3c165818304c6 0x441fa83f70126) (w 0x10540234011882a 0xf0400880090782 0x32004c0010056 0x24000802b001e)) (q (w 0x102c06c4009869e 0x12c306831f06ba 0x24056400d8d72 0x4c238883d001a) (w 0x16443c887750eae 0x2404484530b26 0x1d419f40098106 0x1540758070801b))) (q (q (w 0x22c054801d0162 0xd94043803d001e 0x1e04310808f0142 0x1e4404b800100ca) (w 0x1d5c2ce84b10b26 0x19402f84530b22 0x18a009c0090086 0x8200ac051083a)) (q (w 0x2e40968167007a 0x54026802f0122 0x1e44295871d0962 0x114c2c985910b3a) (w 0x5c04580a901a2 0x4c03e802b011e 0x600480430002 0x2600086550051)))))))) (q (q (q (q (w 0x4e00081e5015d 0x4a00ac1e500f9 0x42c08340098012 0x52004c0090002) (w 0x240158001069e 0x29a004c0730003 0x3445840138002 0xd7c2d9805d07de)) (q (w 0x33c3ce828909b2 0x1ec1ae8655009e 0x1fc1a782290426 0x400480130102) (w 0x15c04680b2801b 0xfbc1af85130eae 0x8f42938523057e 0x8a404d80290976))) (q (q (w 0x2400980350102 0x403f800d0002 0xe00080330006 0x22006c3590081) (w 0x20c0014013869e 0x67403140038012 0x8a4001879d009e 0x56000807f0102)) (q (w 0x1dd404c834f0021 0xc04080150b66 0x1a008c0010012 0x91c2d180cf0656) (w 0x21400180050016 0x1fc04082290426 0x400881010136 0x1600480830012)))) (q (w 0x8f4027800f006d 0x26c014819f069e 0x1fc00280350006 0xe00480010102) (w 0x3400180130055 0x90002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h50 h52 h58 h59 h61 h64 h89 h90 h100 h105 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have good : Claims4 f s2454559 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1449 u25 25),Z2806,Z3944⟩,⟨(R u1 Z370 1),Z1748,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4034 u93 93)⟩,⟨(R u71 Z723 71),Z2117,Z3512,Z4167⟩,⟨(R u6 Z1074 6),(R Z2431 u112 112),Z3830,(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1534,(R u120 Z2839 120),Z3968⟩,⟨Z490,(R (R Z1823 u44 44) u52 52),Z3319,(R Z4072 u91 91)⟩,⟨Z845,(R (R Z2217 u105 105) u123 123),Z3613,Z845⟩,⟨(R u71 Z1139 71),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3868,(R u71 Z1139 71)⟩⟩,⟨⟨(R u70 Z272 70),Z1553,(R u120 Z2907 120),(R Z3988 u93 93)⟩,⟨Z580,(R u70 Z1935 70),Z3376,(R Z4107 u100 100)⟩,⟨(R (R Z950 u81 81) u91 91),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3663,(R (R Z950 u81 81) u91 91)⟩,⟨(R Z1210 u96 96),(R u120 Z2680 120),Z3898,(R Z1210 u96 96)⟩⟩,⟨⟨(R u71 Z308 71),Z1661,Z3097,Z4012⟩,⟨(R u70 Z676 70),(R u71 Z2000 71),Z3433,Z4130⟩,⟨Z1013,Z2382,Z3776,Z1013⟩,⟨(R u32 Z1380 32),(R (R Z2752 u113 113) u125 125),Z3920,(R u32 Z1380 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R Z1453 u25 25) u61 61),Z2820,(R Z3950 u91 91)⟩,⟨(R Z391 u25 25),Z1754,Z3257,Z4039⟩,⟨(R u71 Z730 71),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3546,(R u71 Z730 71)⟩,⟨(R u70 Z1093 70),(R u48 Z2444 48),Z3839,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u32 Z1538 32),Z2845,Z3974⟩,⟨Z507,(R Z1874 u5 5),Z3328,(R (R Z4078 u93 93) u100 100)⟩,⟨(R u90 Z882 90),Z2252,Z3619,(R u90 Z882 90)⟩,⟨(R u71 Z1150 71),(R (R Z2615 u52 52) u59 59),Z3876,(R u71 Z1150 71)⟩⟩,⟨⟨(R u70 Z276 70),(R u32 Z1601 32),(R u120 Z2911 120),Z3994⟩,⟨Z599,(R u70 Z1947 70),Z3384,(R Z4112 u100 100)⟩,⟨Z957,(R (R Z2328 u105 105) u125 125),Z3716,Z957⟩,⟨(R u90 (R u89 Z1303 89) 90),Z2700,Z3903,(R u90 (R u89 Z1303 89) 90)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1687 u105 105) u113 113),(R (R Z3101 u122 122) u123 123),(R Z4017 u91 91)⟩,⟨(R u7 Z691 7),Z2011,Z3439,Z4137⟩,⟨(R Z1027 u5 5),(R u48 Z2388 48),Z3784,(R Z1027 u5 5)⟩,⟨Z1384,(R u50 Z2760 50),Z3928,Z1384⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u32 Z1484 32),(R Z2829 u56 56),(R Z3956 u100 100)⟩,⟨(R u90 Z463 90),Z1786,(R (R Z3263 u123 123) u125 125),Z4046⟩,⟨(R u48 (R u32 Z755 32) 48),Z2170,Z3574,(R u48 (R u32 Z755 32) 48)⟩,⟨(R u7 Z1113 7),(R u57 (R u50 Z2493 50) 57),Z3858,(R u7 Z1113 7)⟩⟩,⟨⟨Z163,(R u32 Z1543 32),(R u120 Z2886 120),Z3978⟩,⟨(R Z549 u44 44),Z1895,Z3337,(R Z4084 u93 93)⟩,⟨Z903,(R (R Z2270 u100 100) u112 112),Z3651,Z903⟩,⟨(R u71 Z1156 71),Z2626,Z3881,(R u71 Z1156 71)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R u32 Z1612 32) u64 64),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3998⟩,⟨(R u6 Z635 6),(R u7 Z1971 7),Z3390,Z4118⟩,⟨Z986,(R u48 (R u46 Z2333 46) 48),Z3722,Z986⟩,⟨Z1330,(R Z2721 u61 61),(R Z3910 u91 91),Z1330⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u50 Z1707 50),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4022⟩,⟨(R u7 Z701 7),(R u57 Z2070 57),Z3446,Z4155⟩,⟨Z1057,Z2420,Z3791,Z1057⟩,⟨(R u32 Z1394 32),(R Z2777 u56 56),Z3934,(R u32 Z1394 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u32 Z1497 32),(R u120 Z2835 120),Z3960⟩,⟨Z477,Z1800,(R u120 Z3301 120),(R Z4066 u91 91)⟩,⟨(R u1 Z795 1),(R (R Z2194 u44 44) u59 59),Z3579,(R u1 Z795 1)⟩,⟨(R u7 Z1126 7),(R u57 Z2502 57),Z3862,(R u7 Z1126 7)⟩⟩,⟨⟨(R u6 Z256 6),Z1547,(R u120 Z2896 120),Z3982⟩,⟨(R Z553 u44 44),(R u6 Z1915 6),Z3353,(R Z4089 u93 93)⟩,⟨Z916,Z2276,Z3656,Z916⟩,⟨(R u32 Z1174 32),(R (R Z2644 u113 113) u123 123),Z3885,(R u32 Z1174 32)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u1 Z1647 1),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4006⟩,⟨(R u46 (R u6 Z653 6) 46),(R u71 Z1988 71),Z3417,Z4123⟩,⟨Z1001,(R u48 (R u46 Z2341 46) 48),Z3760,Z1001⟩,⟨(R (R Z1346 u25 25) u59 59),(R (R Z2747 u113 113) u125 125),(R Z3916 u100 100),(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1744 u114 114),Z3211,Z4029⟩,⟨(R u71 Z714 71),(R u57 Z2078 57),Z3495,Z4160⟩,⟨(R u6 Z1067 6),Z2425,Z3817,(R u6 Z1067 6)⟩,⟨(R u90 Z1417 90),Z2787,Z3938,(R u90 Z1417 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1450 u25 25) u61 61),Z2817,Z3945⟩,⟨(R u1 Z379 1),Z1749,(R (R Z3236 u59 59) u64 64),(R Z4036 u100 100)⟩,⟨(R u71 Z726 71),(R u46 Z2124 46),Z3519,(R u71 Z726 71)⟩,⟨(R u6 Z1076 6),(R Z2433 u112 112),Z3833,(R u6 Z1076 6)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1535 32),(R u120 Z2840 120),Z3969⟩,⟨Z493,(R (R Z1824 u44 44) u52 52),Z3320,(R Z4074 u91 91)⟩,⟨(R u50 Z849 50),(R (R Z2219 u105 105) u123 123),Z3614,(R u50 Z849 50)⟩,⟨(R u71 Z1142 71),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3873,(R u71 Z1142 71)⟩⟩,⟨⟨(R u70 Z273 70),(R (R (R Z1581 u91 91) u93 93) u96 96),(R u120 Z2908 120),(R Z3991 u100 100)⟩,⟨Z583,(R u70 Z1938 70),Z3378,(R Z4108 u100 100)⟩,⟨Z951,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3707,Z951⟩,⟨(R u90 (R u89 Z1296 89) 90),Z2682,Z3900,(R u90 (R u89 Z1296 89) 90)⟩⟩,⟨⟨(R u71 Z309 71),(R u65 Z1670 65),Z3098,Z4013⟩,⟨(R Z682 u110 110),(R u71 Z2002 71),Z3434,Z4131⟩,⟨Z1019,(R u48 Z2383 48),Z3778,Z1019⟩,⟨(R u32 Z1381 32),Z2753,Z3921,(R u32 Z1381 32)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1454 u25 25) u61 61),Z2821,(R Z3951 u93 93)⟩,⟨Z421,Z1760,(R (R Z3258 u123 123) u125 125),Z4042⟩,⟨(R u71 Z732 71),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3547,(R u71 Z732 71)⟩,⟨(R u70 Z1099 70),(R u48 (R u46 Z2450 46) 48),Z3840,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1539 32),Z2847,Z3975⟩,⟨(R (R Z521 u73 73) u91 91),Z1883,Z3331,(R Z4079 u93 93)⟩,⟨Z898,Z2253,Z3620,Z898⟩,⟨(R u71 Z1152 71),(R (R Z2616 u52 52) u59 59),Z3877,(R u71 Z1152 71)⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1608 32),(R u57 Z2926 57),Z3995⟩,⟨(R Z602 u5 5),(R u70 Z1950 70),Z3385,Z4113⟩,⟨(R Z973 u52 52),(R u48 (R u46 Z2330 46) 48),Z3718,(R Z973 u52 52)⟩,⟨(R u90 Z1307 90),Z2704,Z3904,(R u90 Z1307 90)⟩⟩,⟨⟨(R u71 Z313 71),Z1693,(R (R Z3102 u122 122) u123 123),(R Z4018 u93 93)⟩,⟨(R u7 Z694 7),(R u48 Z2016 48),Z3441,Z4138⟩,⟨Z1034,(R u48 Z2389 48),Z3786,Z1034⟩,⟨Z1385,Z2762,Z3929,Z1385⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u32 Z1485 32),(R Z2830 u56 56),Z3957⟩,⟨(R u90 Z466 90),Z1789,Z3291,Z4047⟩,⟨(R u48 (R u32 Z758 32) 48),Z2185,Z3575,(R u48 (R u32 Z758 32) 48)⟩,⟨(R u7 Z1118 7),(R u57 (R u50 Z2496 50) 57),Z3859,(R u7 Z1118 7)⟩⟩,⟨⟨(R Z189 u100 100),(R u32 Z1544 32),(R u120 Z2887 120),Z3979⟩,⟨(R Z550 u44 44),(R Z1900 u69 69),Z3339,(R Z4085 u93 93)⟩,⟨Z905,(R (R Z2271 u100 100) u112 112),Z3652,Z905⟩,⟨Z1158,(R (R Z2641 u113 113) u123 123),Z3882,Z1158⟩⟩,⟨⟨(R u7 Z285 7),(R (R u32 Z1613 32) u64 64),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4003⟩,⟨(R u6 Z641 6),(R u7 Z1976 7),Z3405,Z4120⟩,⟨Z993,(R u46 Z2334 46),Z3724,Z993⟩,⟨Z1339,(R Z2722 u61 61),(R Z3911 u93 93),Z1339⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u50 Z1710 50),(R (R (R Z3205 u110 110) u122 122) u125 125),Z4023⟩,⟨(R u7 Z703 7),(R u57 Z2072 57),Z3483,Z4156⟩,⟨(R u6 Z1060 6),Z2421,Z3792,(R u6 Z1060 6)⟩,⟨Z1395,(R u120 Z2781 120),Z3935,Z1395⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u90 Z1525 90),(R u120 Z2836 120),Z3961⟩,⟨Z480,Z1803,(R (R Z3313 u96 96) u112 112),(R Z4067 u91 91)⟩,⟨(R u1 Z798 1),(R (R Z2195 u44 44) u59 59),Z3589,(R u1 Z798 1)⟩,⟨(R u7 Z1127 7),(R u57 Z2503 57),Z3863,(R u7 Z1127 7)⟩⟩,⟨⟨(R u6 Z257 6),Z1549,(R u120 Z2902 120),(R Z3985 u91 91)⟩,⟨Z574,(R u46 (R u6 Z1920 6) 46),Z3372,(R Z4102 u100 100)⟩,⟨Z919,(R u46 Z2285 46),Z3658,Z919⟩,⟨(R Z1186 u56 56),(R Z2645 u123 123),Z3886,(R Z1186 u56 56)⟩⟩,⟨⟨(R u71 Z301 71),(R u1 Z1649 1),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4009⟩,⟨(R u70 Z661 70),(R u71 Z1993 71),Z3424,Z4126⟩,⟨Z1002,(R u48 (R u46 Z2342 46) 48),Z3762,Z1002⟩,⟨(R Z1347 u59 59),(R (R Z2748 u113 113) u125 125),Z3917,(R Z1347 u59 59)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z1745 u100 100) u114 114),Z3231,Z4030⟩,⟨(R u71 Z717 71),(R u57 Z2080 57),Z3500,Z4161⟩,⟨(R u6 Z1069 6),Z2427,Z3823,(R u6 Z1069 6)⟩,⟨Z1421,(R u120 Z2793 120),Z3940,Z1421⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z1451 u25 25) u61 61),Z2818,Z3946⟩,⟨(R u1 Z383 1),Z1751,(R (R Z3237 u59 59) u61 61),Z4037⟩,⟨(R u71 Z727 71),Z2126,Z3522,(R u71 Z727 71)⟩,⟨(R u6 Z1077 6),(R u48 (R u46 Z2437 46) 48),Z3835,(R u6 Z1077 6)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1536 32),(R u120 Z2841 120),Z3970⟩,⟨Z495,(R (R Z1825 u44 44) u52 52),Z3321,(R Z4075 u91 91)⟩,⟨(R u50 Z858 50),(R (R Z2220 u105 105) u123 123),Z3615,(R u50 Z858 50)⟩,⟨(R u71 Z1144 71),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3874,(R u71 Z1144 71)⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1584 u93 93) u96 96),(R u120 Z2909 120),(R Z3992 u100 100)⟩,⟨Z590,(R u70 Z1941 70),Z3380,(R Z4110 u100 100)⟩,⟨Z952,(R (R Z2326 u110 110) u125 125),Z3708,Z952⟩,⟨(R u90 (R u89 Z1298 89) 90),(R u120 Z2691 120),Z3901,(R u90 (R u89 Z1298 89) 90)⟩⟩,⟨⟨(R u71 Z310 71),(R u65 Z1673 65),(R (R Z3099 u122 122) u123 123),Z4014⟩,⟨Z686,(R u71 Z2003 71),Z3436,Z4134⟩,⟨Z1022,(R u48 Z2385 48),Z3780,Z1022⟩,⟨(R u32 Z1382 32),(R u50 Z2758 50),Z3922,(R u32 Z1382 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1481,Z2823,(R Z3952 u93 93)⟩,⟨(R Z446 u26 26),Z1763,(R (R Z3259 u123 123) u125 125),Z4043⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R Z2167 u105 105) u122 122),Z3550,(R u48 (R u32 Z749 32) 48)⟩,⟨(R u70 Z1103 70),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3841,(R u70 Z1103 70)⟩⟩,⟨⟨Z161,(R u32 Z1540 32),Z2849,Z3976⟩,⟨(R (R Z526 u73 73) u91 91),Z1886,Z3333,(R Z4080 u93 93)⟩,⟨Z900,Z2259,Z3625,Z900⟩,⟨(R u71 Z1153 71),(R (R Z2618 u52 52) u59 59),Z3879,(R u71 Z1153 71)⟩⟩,⟨⟨(R u70 Z278 70),(R (R u32 Z1609 32) u64 64),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z3996⟩,⟨(R (R (R Z627 u69 69) u73 73) u93 93),(R Z1952 u110 110),Z3386,Z4114⟩,⟨(R Z976 u52 52),(R u48 (R u46 Z2331 46) 48),Z3719,(R Z976 u52 52)⟩,⟨(R u90 Z1312 90),Z2710,Z3906,(R u90 Z1312 90)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u50 Z1696 50),Z3158,(R Z4020 u100 100)⟩,⟨(R u7 Z695 7),(R (R Z2059 u100 100) u112 112),Z3443,Z4139⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),(R u48 Z2390 48),Z3787,(R (R (R Z1051 u69 69) u81 81) u93 93)⟩,⟨(R u32 Z1392 32),(R u50 Z2770 50),Z3930,(R u32 Z1392 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1490,(R u120 Z2833 120),Z3958⟩,⟨(R Z469 u73 73),(R Z1794 u100 100),(R u120 Z3292 120),(R (R Z4063 u91 91) u93 93)⟩,⟨(R (R Z789 u96 96) u112 112),(R (R Z2191 u44 44) u59 59),Z3577,(R (R Z789 u96 96) u112 112)⟩,⟨(R u7 Z1120 7),(R u57 (R u50 Z2497 50) 57),Z3860,(R u7 Z1120 7)⟩⟩,⟨⟨(R Z190 u100 100),Z1545,(R u120 Z2890 120),Z3980⟩,⟨(R Z551 u44 44),(R Z1901 u69 69),Z3341,(R Z4087 u93 93)⟩,⟨Z907,(R (R Z2274 u100 100) u112 112),Z3653,Z907⟩,⟨Z1163,(R (R Z2642 u113 113) u123 123),Z3883,Z1163⟩⟩,⟨⟨(R u7 Z286 7),Z1640,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4004⟩,⟨(R u46 (R u6 Z648 6) 46),(R u7 Z1977 7),Z3412,Z4121⟩,⟨Z998,(R u46 Z2335 46),Z3735,Z998⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z2726 u61 61),(R Z3912 u93 93),(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1724,(R (R (R Z3207 u110 110) u122 122) u125 125),Z4026⟩,⟨(R u7 Z704 7),(R u57 Z2074 57),Z3488,Z4157⟩,⟨(R u6 Z1063 6),Z2422,Z3803,(R u6 Z1063 6)⟩,⟨(R u90 Z1415 90),(R u120 Z2782 120),Z3936,(R u90 Z1415 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u90 Z1526 90),(R u120 Z2837 120),Z3962⟩,⟨Z481,Z1806,Z3317,(R Z4068 u91 91)⟩,⟨(R u1 Z804 1),Z2201,Z3591,(R u1 Z804 1)⟩,⟨(R u7 Z1129 7),(R u57 Z2505 57),Z3864,(R u7 Z1129 7)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1550,(R u120 Z2903 120),(R Z3986 u91 91)⟩,⟨Z577,(R u46 (R u6 Z1923 6) 46),Z3373,(R Z4103 u100 100)⟩,⟨Z931,(R Z2302 u61 61),Z3660,Z931⟩,⟨(R u120 Z1196 120),(R (R Z2646 u113 113) u123 123),Z3896,(R u120 Z1196 120)⟩⟩,⟨⟨(R u71 Z302 71),(R u1 Z1650 1),Z3095,Z4010⟩,⟨(R u70 Z664 70),(R u71 Z1997 71),Z3425,Z4127⟩,⟨Z1003,(R u48 (R u46 Z2343 46) 48),Z3763,Z1003⟩,⟨(R (R Z1348 u25 25) u59 59),(R Z2750 u125 125),Z3918,(R (R Z1348 u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1746,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4031⟩,⟨(R u71 Z720 71),(R u57 Z2081 57),Z3501,Z4165⟩,⟨(R u6 Z1071 6),(R Z2429 u112 112),Z3824,(R u6 Z1071 6)⟩,⟨(R (R Z1426 u91 91) u96 96),(R u120 Z2794 120),Z3942,(R (R Z1426 u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z1452 u61 61),Z2819,(R Z3949 u91 91)⟩,⟨(R u1 Z386 1),Z1752,Z3247,Z4038⟩,⟨(R u71 Z729 71),(R (R Z2141 u44 44) u58 58),Z3524,(R u71 Z729 71)⟩,⟨(R u70 Z1086 70),(R u48 (R u46 Z2439 46) 48),Z3837,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u32 Z1537 32),Z2843,Z3973⟩,⟨Z496,Z1852,Z3327,(R Z4076 u91 91)⟩,⟨(R Z866 u26 26),(R (R Z2222 u105 105) u123 123),Z3616,(R Z866 u26 26)⟩,⟨(R u71 Z1148 71),Z2594,Z3875,(R u71 Z1148 71)⟩⟩,⟨⟨(R u70 Z275 70),(R u32 Z1595 32),(R u120 Z2910 120),Z3993⟩,⟨Z596,(R u70 Z1944 70),Z3382,(R Z4111 u100 100)⟩,⟨Z954,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3712,Z954⟩,⟨(R u90 (R u89 Z1301 89) 90),(R (R Z2697 u100 100) u114 114),Z3902,(R u90 (R u89 Z1301 89) 90)⟩⟩,⟨⟨(R u71 Z311 71),(R u65 Z1679 65),(R (R Z3100 u122 122) u123 123),Z4015⟩,⟨(R u7 Z688 7),(R u71 Z2004 71),Z3437,Z4135⟩,⟨(R Z1025 u5 5),(R u48 Z2387 48),Z3783,(R Z1025 u5 5)⟩,⟨Z1383,(R u50 Z2759 50),Z3927,Z1383⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u32 Z1483 32),Z2824,(R Z3955 u100 100)⟩,⟨(R Z447 u26 26),Z1772,(R (R Z3260 u123 123) u125 125),Z4045⟩,⟨(R u32 Z751 32),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3572,(R u32 Z751 32)⟩,⟨Z1110,(R u57 (R u50 Z2490 50) 57),Z3854,Z1110⟩⟩,⟨⟨Z162,(R u32 Z1541 32),Z2850,Z3977⟩,⟨Z527,Z1892,Z3335,(R Z4081 u93 93)⟩,⟨Z902,Z2265,Z3645,Z902⟩,⟨(R u71 Z1155 71),(R (R Z2619 u52 52) u59 59),Z3880,(R u71 Z1155 71)⟩⟩,⟨⟨(R u70 Z279 70),(R (R u32 Z1610 32) u64 64),Z3052,Z3997⟩,⟨Z633,(R u7 Z1968 7),Z3388,Z4117⟩,⟨Z981,(R u48 (R u46 Z2332 46) 48),Z3721,Z981⟩,⟨(R (R u90 Z1321 90) u122 122),Z2713,(R Z3909 u91 91),(R (R u90 Z1321 90) u122 122)⟩⟩,⟨⟨Z315,(R u50 Z1705 50),(R u46 Z3178 46),Z4021⟩,⟨(R u7 Z697 7),(R u57 Z2067 57),Z3445,Z4153⟩,⟨(R (R (R Z1055 u69 69) u81 81) u93 93),(R u48 Z2392 48),Z3789,(R (R (R Z1055 u69 69) u81 81) u93 93)⟩,⟨(R u32 Z1393 32),(R u50 Z2771 50),Z3933,(R u32 Z1393 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u32 Z1496 32),(R u120 Z2834 120),Z3959⟩,⟨Z474,(R Z1795 u100 100),(R u120 Z3295 120),(R (R Z4065 u91 91) u100 100)⟩,⟨(R (R Z790 u96 96) u112 112),(R (R Z2193 u44 44) u59 59),Z3578,(R (R Z790 u96 96) u112 112)⟩,⟨(R u7 Z1122 7),(R u57 Z2499 57),Z3861,(R u7 Z1122 7)⟩⟩,⟨⟨(R u6 Z255 6),Z1546,(R u120 Z2894 120),Z3981⟩,⟨(R Z552 u44 44),Z1905,Z3351,(R Z4088 u93 93)⟩,⟨Z913,(R (R Z2275 u100 100) u112 112),Z3654,Z913⟩,⟨(R u32 Z1168 32),(R Z2643 u113 113),Z3884,(R u32 Z1168 32)⟩⟩,⟨⟨(R u7 Z287 7),(R u1 Z1644 1),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4005⟩,⟨(R u46 (R u6 Z651 6) 46),(R u7 Z1978 7),Z3415,Z4122⟩,⟨Z1000,(R u48 (R u46 Z2340 46) 48),Z3756,Z1000⟩,⟨(R (R Z1345 u25 25) u59 59),Z2729,(R Z3915 u100 100),(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1742 u100 100) u114 114),(R (R (R Z3209 u110 110) u122 122) u125 125),Z4027⟩,⟨(R u7 Z706 7),(R u57 Z2076 57),Z3491,Z4159⟩,⟨(R u6 Z1065 6),Z2424,Z3816,(R u6 Z1065 6)⟩,⟨(R u90 Z1416 90),(R u120 Z2783 120),Z3937,(R u90 Z1416 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1531 u93 93) u96 96),(R u120 Z2838 120),Z3967⟩,⟨Z484,(R (R Z1820 u44 44) u52 52),Z3318,(R Z4071 u91 91)⟩,⟨(R Z814 u25 25),Z2203,Z3596,(R Z814 u25 25)⟩,⟨(R u7 Z1130 7),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3866,(R u7 Z1130 7)⟩⟩,⟨⟨(R u70 Z271 70),Z1552,(R u120 Z2906 120),(R Z3987 u93 93)⟩,⟨Z579,(R u46 (R u6 Z1925 6) 46),Z3375,(R Z4104 u100 100)⟩,⟨(R (R Z945 u81 81) u91 91),Z2317,Z3661,(R (R Z945 u81 81) u91 91)⟩,⟨(R u120 Z1202 120),(R u120 Z2678 120),Z3897,(R u120 Z1202 120)⟩⟩,⟨⟨(R u71 Z303 71),(R u1 Z1656 1),Z3096,Z4011⟩,⟨(R u70 Z667 70),(R u71 Z1999 71),Z3432,Z4129⟩,⟨Z1004,(R u48 (R u46 Z2345 46) 48),Z3775,Z1004⟩,⟨Z1375,(R (R Z2751 u113 113) u125 125),Z3919,Z1375⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1747,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4033 u91 91)⟩,⟨(R u71 Z721 71),(R u57 Z2083 57),Z3510,Z4166⟩,⟨(R u6 Z1073 6),(R Z2430 u112 112),Z3825,(R u6 Z1073 6)⟩,⟨Z1436,(R Z2804 u114 114),Z3943,Z1436⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
