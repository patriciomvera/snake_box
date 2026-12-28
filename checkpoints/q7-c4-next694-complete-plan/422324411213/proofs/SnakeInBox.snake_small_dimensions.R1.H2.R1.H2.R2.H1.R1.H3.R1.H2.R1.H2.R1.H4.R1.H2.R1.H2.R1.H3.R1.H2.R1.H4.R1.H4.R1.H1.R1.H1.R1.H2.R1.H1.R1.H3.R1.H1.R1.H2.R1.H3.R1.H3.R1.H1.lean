import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2474881 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277145) (lf 286725) (lf 286725)) (lf 6715398561535624495238) (lf 15235326147) (lf 131407411962027)) (node (node (lf 1433735) (lf 1089553) (lf 1433735) (lf 1433735)) (lf 8707709976289488486564) (lf 14027432133) (lf 140203907735727)) (node (node (lf 87971199107220) (lf 12080783412) (lf 87971199107220) (lf 87971199107220)) (lf 11363464596172608782356) (lf 8120868937) (lf 141304358887647)) (node (node (lf 8191210140627843104918) (lf 128655075131446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685107381) (lf 778333) (lf 3195173))) (node (node (node (lf 73733) (lf 3408231) (lf 73733) (lf 73733)) (lf 128104984289445) (lf 116561924366468) (lf 8389533805)) (node (node (lf 1812111379) (lf 14630821978) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 7449731143) (lf 13577312605488510795824)) (node (node (lf 102815008776339) (lf 16107315312) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 122610245001371) (lf 17249050865)) (node (node (lf 6644129827) (lf 15435874376) (lf 6644129827) (lf 6644129827)) (lf 9298010295745849426076) (lf 7181459523) (lf 3211569))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 1663051) (lf 1135039063399415980)) (node (node (lf 46732801122323) (lf 1187975) (lf 46732801122323) (lf 46732801122323)) (lf 11879702697) (lf 101553901283135817486237712) (lf 811059)) (node (node (lf 6241624093) (lf 131951596797976) (lf 6241624093) (lf 6241624093)) (lf 11511308765289750265880) (lf 8389369933) (lf 3211529)) (node (node (lf 3020234789) (lf 136354072559706) (lf 3020234789) (lf 3020234789)) (lf 12819292319) (lf 1612349146650951718) (lf 3522875))) (node (node (node (lf 1679505) (lf 3391869) (lf 1679505) (lf 1679505)) (lf 3288703013) (lf 981897982156300482) (lf 61030076833839)) (node (node (lf 10256524826167014998022) (lf 15436144742) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3959840803) (lf 121510330671253) (lf 208915598639164)) (node (node (lf 2080595991) (lf 100067638165556) (lf 2080595991) (lf 2080595991)) (lf 102816351084699) (lf 1826911) (lf 3211543)) (node (node (lf 56628540153895) (lf 139654620758136) (lf 56628540153895) (lf 56628540153895)) (lf 140750240579760) (lf 131957033582760) (lf 3227975)))) (node (node (node (node (lf 548871) (lf 3342685) (lf 548871) (lf 548871)) (lf 26940786663461) (lf 1613893) (lf 1071986469458493610)) (node (node (lf 1695919) (lf 11274616837) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 15906480325) (lf 140203773485263)) (node (node (lf 1269787) (lf 12483436602) (lf 1269787) (lf 1269787)) (lf 103366241173668) (lf 1549304248150851608) (lf 140754603065534)) (node (node (lf 2214830105) (lf 139650191573046) (lf 2214830105) (lf 2214830105)) (lf 103916399665325) (lf 778273) (lf 3227943))) (node (node (node (lf 1122437) (lf 3391851) (lf 1122437) (lf 1122437)) (lf 1044931881915957412) (lf 12027628456416746422278) (lf 68727060930605)) (node (node (lf 3422773267) (lf 15704563818) (lf 3422773267) (lf 3422773267)) (lf 16040452263) (lf 14966989007) (lf 132507192107241)) (node (node (lf 981871590655615122) (lf 16912621692) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465886920854) (lf 120960977551514) (lf 3187075)) (node (node (lf 12013838499) (lf 16912449608) (lf 12013838499) (lf 12013838499)) (lf 69823216705591) (lf 15772442819) (lf 3391797))) (node (node (node (lf 684626317392527492) (lf 3473779) (lf 684626317392527492) (lf 684626317392527492)) (lf 129205167038635) (lf 58829979607107) (lf 1957999)) (node (node (lf 83418980732527781374738436) (lf 11275395112) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030833321) (lf 5704933443) (lf 1851570)) (node (node (lf 12684861595) (lf 98967321215016) (lf 12684861595) (lf 12684861595)) (lf 33539064487979) (lf 121510733455565) (lf 3244301)) (node (node (lf 95119098552483) (lf 131956831289446) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309487) (lf 128108608413863) (lf 3162431))) (node (node (node (lf 918828892453732484) (lf 3506557) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315234853) (lf 5436448843) (lf 69826438291503)) (node (node (lf 12282175639) (lf 16107233392) (lf 12282175639) (lf 12282175639)) (lf 12148170899) (lf 14295793812) (lf 140754468831452)) (node (node (lf 6375596055) (lf 119858847760436) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 8523604047) (lf 3244315)) (node (lf 88859811084653856798556166) (lf 140750106263712) (lf 59930565173291) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (lf 10920724715757726105608) (lf 5167980613) (lf 7584194667)) (node (node (lf 401425) (lf 12214255621) (lf 401425) (lf 401425)) (lf 7449468971) (lf 5436465227) (lf 9372026984762366017742)) (node (node (lf 50031738707987) (lf 14228267092) (lf 50031738707987) (lf 50031738707987)) (lf 103366241058964) (lf 12765570287955625001034) (lf 141304359002361)) (node (node (lf 10805813401) (lf 126456320278586) (lf 10805813401) (lf 10805813401)) (lf 139100906021021) (lf 1859683) (lf 3457321))) (node (node (node (lf 1105927) (lf 3162479) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 15503843527) (lf 139104396091627)) (node (node (lf 12013707411) (lf 16644087928) (lf 12013707411) (lf 12013707411)) (lf 62125695688745) (lf 16040714443) (lf 141303419314353)) (node (node (lf 1946378261) (lf 98966247473176) (lf 1946378261) (lf 1946378261)) (lf 66524279136309) (lf 6241869901) (lf 3326211)) (node (node (lf 12013887651) (lf 128657088397396) (lf 12013887651) (lf 12013887651)) (lf 69823216672799) (lf 195720318304324) (lf 3408183))) (node (node (node (lf 630801) (lf 3424633) (lf 630801) (lf 630801)) (lf 129205167022243) (lf 129206509478091) (lf 62129856929839)) (node (node (lf 117110136283283) (lf 12214919222) (lf 117110136283283) (lf 117110136283283)) (lf 1466419) (lf 12470404363979179180050) (lf 17181909224)) (node (node (lf 14832378013) (lf 116559507521576) (lf 14832378013) (lf 14832378013)) (lf 11584825526706189451290) (lf 139103053766813) (lf 3162383)) (node (node (lf 774711505958748292) (lf 131957099724906) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200551866527) (lf 1044962122311188646) (lf 3350935))) (node (node (node (lf 253959) (lf 3408255) (lf 253959) (lf 253959)) (lf 12684992683) (lf 5436448837) (lf 132507192090855)) (node (node (lf 1253401) (lf 16912539772) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 1818822) (lf 139104060407996)) (node (node (lf 12819112095) (lf 136351522422836) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 14967070927) (lf 3211553)) (node (lf 127004935774371) (lf 5570601027) (lf 13355938164705535475754) (lf 3211601)))) (node (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 117111747289283) (lf 7315742797)) (node (node (lf 1450129) (lf 1089608) (lf 1450129) (lf 1450129)) (lf 11879702699) (lf 5302214727) (lf 9372026984762097385646)) (node (node (lf 120407194837147) (lf 15436226662) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579666835947542) (lf 12765570287405265141786) (lf 17249067257)) (node (node (lf 2885984291) (lf 138550948364346) (lf 2885984291) (lf 2885984291)) (lf 16980091053) (lf 811043) (lf 3244331))) (node (node (node (lf 581639) (lf 3375473) (lf 581639) (lf 581639)) (lf 58827831861283) (lf 5436416071) (lf 139104127639725)) (node (node (lf 801725406134829203) (lf 17046741118) (lf 801725406134829203) (lf 801725406134829203)) (lf 11216124826914660876304) (lf 1712209) (lf 9445818464107209818288)) (node (node (lf 4093911069) (lf 116558433779736) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 68725718605909) (lf 3482023)) (node (node (lf 29139809902627) (lf 139652204838996) (lf 29139809902627) (lf 29139809902627)) (lf 12819325103) (lf 1892455) (lf 3211577))) (node (node (node (lf 630829) (lf 3539321) (lf 630829) (lf 630829)) (lf 3288703019) (lf 120410416439491) (lf 69826572574799)) (node (node (lf 117110136348821) (lf 14227767303) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 51132995624981) (lf 2072701)) (node (node (lf 8117414157133615939732) (lf 131952670539816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399583387) (lf 995415378645057692) (lf 3293455)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (lf 17248542909) (lf 132506789404841) (lf 3227973))) (node (node (node (lf 1302673) (lf 3539327) (lf 1302673) (lf 1302673)) (lf 15906250925) (lf 14027432139) (lf 140203907735783)) (node (node (lf 88520954929289) (lf 10201735192) (lf 88520954929289) (lf 88520954929289)) (lf 33538661834789) (lf 14899789974) (lf 210015244632126)) (node (node (lf 14966579355) (lf 12214403126) (lf 14966579355) (lf 14966579355)) (lf 68723570810925) (lf 140202699612319) (lf 3391779)) (node (lf 100617059360931) (lf 5570650179) (lf 131407546245347) (lf 3277139))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (lf 8486285992611741450374) (lf 13624729795) (lf 129207851638955)) (node (node (lf 1695879) (lf 1187973) (lf 1695879) (lf 1695879)) (lf 1433647) (lf 14832771277) (lf 140203773485287)) (node (node (lf 84122707067016) (lf 12214255633) (lf 84122707067016) (lf 84122707067016)) (lf 11363446580124630417428) (lf 991305) (lf 141304358887615)) (node (node (lf 1318945) (lf 131953610063926) (lf 1318945) (lf 1318945)) (lf 12685107373) (lf 6376104017) (lf 3227941))) (node (node (node (lf 172037) (lf 3424615) (lf 172037) (lf 172037)) (lf 128104447385737) (lf 1630279) (lf 7584194637)) (node (node (lf 5570207763) (lf 15435874309) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 7449862223) (lf 13577312605488510795824)) (node (node (lf 120409073901723) (lf 16643981329) (lf 120409073901723) (lf 120409073901723)) (lf 104465887019174) (lf 122060556427466) (lf 17249018097)) (node (node (lf 87650737709102135901454371) (lf 15704342600) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1564735) (lf 15772475619) (lf 3244337))) (node (node (node (lf 40134926082057) (lf 3359091) (lf 40134926082057) (lf 40134926082057)) (lf 129204361732267) (lf 58829040083011) (lf 1080994218401956012)) (node (node (lf 29139004497941) (lf 10200743943) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849705) (lf 114912791199888) (lf 679987)) (node (node (lf 85837127663781805736280084) (lf 136349643374616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11511308765289616048152) (lf 8389369885) (lf 3227913)) (node (node (lf 3557105701) (lf 138553095848026) (lf 3557105701) (lf 3557105701)) (lf 17114325175) (lf 128108608643271) (lf 3178813))) (node (node (node (lf 1417373) (lf 3416479) (lf 1417373) (lf 1417373)) (lf 4094042157) (lf 1053955576194228418) (lf 69826438324303)) (node (node (lf 10268893331) (lf 15704342535) (lf 10268893331) (lf 10268893331)) (lf 12282405043) (lf 14765695172) (lf 141304224653533)) (node (node (lf 4228112411) (lf 102266661453876) (lf 4228112411) (lf 4228112411)) (lf 855787295844221098) (lf 6376087631) (lf 3227927)) (node (node (lf 56628540137507) (lf 139654889193596) (lf 56628540137507) (lf 56628540137507)) (lf 140750240579744) (lf 136355080093864) (lf 3342663)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (lf 31339370061863) (lf 4899512387) (lf 1062978719843958954)) (node (node (lf 927837191354318982) (lf 11275378728) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 15906611405) (lf 140203773485231)) (node (node (lf 50029859676187) (lf 589841) (lf 50029859676187) (lf 50029859676187)) (lf 103366241173652) (lf 1794139) (lf 140754602934462)) (node (node (lf 10625473221738958618640) (lf 12482838586) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399665309) (lf 761937) (lf 3309863))) (node (node (node (lf 1220741) (lf 3441003) (lf 1220741) (lf 1220741)) (lf 1044928033423917192) (lf 13893165251) (lf 8389501005)) (node (node (lf 5570256915) (lf 16107044869) (lf 5570256915) (lf 5570256915)) (lf 16040583343) (lf 16040730831) (lf 141303419363561)) (node (node (lf 981886983952621714) (lf 17046683665) (lf 981886983952621714) (lf 981886983952621714)) (lf 855784546461073558) (lf 122060489179290) (lf 3195139)) (node (node (lf 15235063971) (lf 17046683720) (lf 15235063971) (lf 15235063971)) (lf 69823216705583) (lf 15772442787) (lf 3424565))) (node (node (node (lf 756683911430455428) (lf 3252619) (lf 756683911430455428) (lf 756683911430455428)) (lf 102816082649251) (lf 12175256455500821782594) (lf 62129856929895)) (node (node (lf 86321931657363) (lf 12080021511) (lf 86321931657363) (lf 86321931657363)) (lf 16174686381) (lf 5704933395) (lf 2039929)) (node (node (lf 14832345243) (lf 100066832859176) (lf 14832345243) (lf 14832345243)) (lf 34638576115739) (lf 139103053766869) (lf 3260685)) (node (node (lf 99517145063587) (lf 136354877866086) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309471) (lf 131407143297191) (lf 3211583))) (node (node (node (lf 253969) (lf 3539325) (lf 253969) (lf 253969)) (lf 7315365933) (lf 5167996997) (lf 110620845065368920025317422)) (node (node (lf 12282159251) (lf 16643981319) (lf 12282159251) (lf 12282159251)) (lf 12550856883) (lf 120960574849172) (lf 140754468831420)) (node (node (lf 6375858207) (lf 126455917625396) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 8523603999) (lf 3277083)) (node (lf 88859811120685952352403462) (lf 1597507) (lf 61030076801099) (lf 3293515)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (lf 10920724719606218145800) (lf 5704851525) (lf 68727060930667)) (node (node (lf 663569) (lf 12214902838) (lf 663569) (lf 663569)) (lf 4228243495) (lf 5436465223) (lf 9372026984762366017710)) (node (node (lf 10404224882845128286226) (lf 14630469649) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 12765570287955625000986) (lf 141304359002353)) (node (node (lf 725166411895472272) (lf 128655343566906) (lf 725166411895472272) (lf 725166411895472272)) (lf 12685058221) (lf 843875) (lf 3522857))) (node (node (node (lf 73735) (lf 3211631) (lf 73735) (lf 73735)) (lf 32438613270563) (lf 1035941177349128326) (lf 132507057873101)) (node (node (lf 10403111059) (lf 16912449541) (lf 10403111059) (lf 10403111059)) (lf 62125695672361) (lf 14966972615) (lf 9445818464107210014928)) (node (node (lf 4093878299) (lf 100065759117336) (lf 4093878299) (lf 4093878299)) (lf 31339772715033) (lf 8389369947) (lf 3350935)) (node (node (lf 15235113123) (lf 131955623329876) (lf 15235113123) (lf 15235113123)) (lf 11732412989545260630046) (lf 195720318304292) (lf 3424567))) (node (node (node (lf 368645) (lf 3449251) (lf 368645) (lf 368645)) (lf 837765199746654370) (lf 120410282221763) (lf 69826572574823)) (node (node (lf 99516339658901) (lf 12482723847) (lf 99516339658901) (lf 99516339658901)) (lf 3691421747) (lf 1744981) (lf 2097401)) (node (node (lf 12684861589) (lf 119858042454056) (lf 12684861589) (lf 12684861589)) (lf 11584834533905444192282) (lf 139103053717709) (lf 3211535)) (node (node (lf 810740302977712260) (lf 136355146301546) (lf 810740302977712260) (lf 810740302977712260)) (lf 140200551833775) (lf 1071984270166769830) (lf 3547567))) (node (node (node (lf 385055) (lf 3441023) (lf 385055) (lf 385055)) (lf 15906218155) (lf 6241755205) (lf 140203907735787)) (node (node (lf 3825410071) (lf 17046683655) (lf 3825410071) (lf 3825410071)) (lf 12550824083) (lf 1818774) (lf 2089087)) (node (node (lf 14966595743) (lf 138550545711156) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 17114587355) (lf 3277089)) (node (lf 100617059377319) (lf 6644342851) (lf 13355938164705535279146) (lf 3342673)))) (node (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (lf 128104984289447) (lf 112163408068740) (lf 7315742765)) (node (node (lf 1712273) (lf 14227767301) (lf 1712273) (lf 1712273)) (lf 11879702695) (lf 6375989323) (lf 1974385)) (node (node (lf 102814874558611) (lf 15704342545) (lf 102814874558611) (lf 102814874558611)) (lf 11437233557518980268054) (lf 122610379350219) (lf 17249067249)) (node (node (lf 3422855203) (lf 139650460008506) (lf 3422855203) (lf 3422855203)) (lf 16980091037) (lf 7181492323) (lf 3260715))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (lf 10994520702001000833058) (lf 5436416069) (lf 139104396091597)) (node (node (lf 1220629) (lf 139271) (lf 1220629) (lf 1220629)) (lf 97318524526761) (lf 7583965263) (lf 9445818464106941382832)) (node (node (lf 6241394717) (lf 119856968712216) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 68725718605901) (lf 3547567)) (node (node (lf 2751766563) (lf 126458467762266) (lf 2751766563) (lf 2751766563)) (lf 12819325087) (lf 1612349146651181126) (lf 3359035))) (node (node (node (lf 9887797121271134814212) (lf 3187075) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3020251173) (lf 129206509461699) (lf 69826572574767)) (node (node (lf 6641530511650192507012) (lf 14228185172) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 6241820741) (lf 68726792364093)) (node (node (lf 1302559) (lf 136350717116456) (lf 1302559) (lf 1302559)) (lf 105015911276715) (lf 1135028616763703452) (lf 3326223)) (node (node (lf 30239321546787) (lf 138554572243056) (lf 30239321546787) (lf 30239321546787)) (lf 17248542881) (lf 136904835915945) (lf 3293509))) (node (node (node (lf 1433745) (lf 1105925) (lf 1433745) (lf 1433745)) (lf 12684992677) (lf 13758980293) (lf 132507192058063)) (node (node (lf 88520954912905) (lf 11274616849) (lf 88520954912905) (lf 88520954912905)) (lf 33538661834773) (lf 696393) (lf 210015244501054)) (node (node (lf 12819095703) (lf 116560447045686) (lf 12819095703) (lf 12819095703)) (lf 68723570810909) (lf 17114587343) (lf 3424547)) (node (lf 127005338427555) (lf 6644392003) (lf 131407546245291) (lf 3342675))))) (node (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (lf 8486322024707295297670) (lf 15235342531) (lf 1071986469458690250)) (node (node (lf 1433759) (lf 10200743941) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 15906513101) (lf 131407411994831)) (node (node (lf 87971199107208) (lf 12215001142) (lf 87971199107208) (lf 87971199107208)) (lf 11363464594523139899412) (lf 598041) (lf 141304358756543)) (node (node (lf 2214846493) (lf 136351656640566) (lf 2214846493) (lf 2214846493)) (lf 12685107357) (lf 6376103969) (lf 3162407))) (node (node (node (lf 303109) (lf 3457383) (lf 303109) (lf 303109)) (lf 128104984289417) (lf 56629748359235) (lf 7584194605)) (node (node (lf 1812127763) (lf 15436128358) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 14027448523) (lf 1657386792661942320)) (node (node (lf 120409073868947) (lf 16644186232) (lf 120409073868947) (lf 120409073868947)) (lf 104465887019158) (lf 122060556427418) (lf 1157564759124410608)) (node (node (lf 11208532131) (lf 16107044936) (lf 11208532131) (lf 11208532131)) (lf 34638576148527) (lf 15504007363) (lf 3309873))) (node (node (node (lf 79791760533807327459983364) (lf 3391859) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102815948431523) (lf 58829979623499) (lf 1135037413930401964)) (node (node (lf 46732801155093) (lf 10201653272) (lf 46732801155093) (lf 46732801155093)) (lf 16174686383) (lf 131955422773392) (lf 203416228479026)) (node (node (lf 10805813403) (lf 138548666662936) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 68725718556701) (lf 3178765)) (node (node (lf 3557138469) (lf 139652607492186) (lf 3557138469) (lf 3557138469)) (lf 17114325167) (lf 131407277777095) (lf 3277117))) (node (node (node (lf 1679517) (lf 3441021) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 1053962173398221003) (lf 69826438324271)) (node (node (lf 100615985504407) (lf 15704580202) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 120960574849172) (lf 141304224522429)) (node (node (lf 6375596059) (lf 12080185396) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 8523604059) (lf 3162395)) (node (lf 56628540203047) (lf 1153025970829394080) (lf 136355549880488) (lf 3162443)))) (node (node (node (node (lf 548899) (lf 3375457) (lf 548899) (lf 548899)) (lf 10920724719606218145828) (lf 5167947843) (lf 1071985919098699946)) (node (node (lf 139273) (lf 12080021509) (lf 139273) (lf 139273)) (lf 3154468903) (lf 8707854109071898132676) (lf 140203773452495)) (node (node (lf 50031738724379) (lf 1187912) (lf 50031738724379) (lf 50031738724379)) (lf 99517749035156) (lf 52233044189259) (lf 1153061708313116862)) (node (node (lf 10805829789) (lf 116560715481146) (lf 10805829789) (lf 10805829789)) (lf 139100906021045) (lf 761889) (lf 3408169))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (lf 1044931881915957384) (lf 127007486173379) (lf 8389500973)) (node (node (lf 10134659219) (lf 16107217008) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 13893198023) (lf 141303419347177)) (node (node (lf 1286173) (lf 17046839422) (lf 1286173) (lf 1286173)) (lf 31339772813353) (lf 1810525) (lf 3219847)) (node (node (lf 11476983971) (lf 119860995244116) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 1053968771877191842) (lf 3473717))) (node (node (node (lf 237585) (lf 3375481) (lf 237585) (lf 237585)) (lf 129204361715875) (lf 12175328513094859710530) (lf 69826572574827)) (node (node (lf 99516071190675) (lf 12080701492) (lf 99516071190675) (lf 99516071190675)) (lf 16174686377) (lf 6107586627) (lf 25233924152)) (node (node (lf 10805813397) (lf 102265856147496) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051498) (lf 121510733455517) (lf 3293453)) (node (node (lf 99517413499043) (lf 138553901154406) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866551) (lf 1071984270166999238) (lf 3277119))) (node (node (node (lf 385041) (lf 3359103) (lf 385041) (lf 385041)) (lf 11879686315) (lf 6241755211) (lf 110621361578709332567638062)) (node (node (lf 12282224791) (lf 16644104312) (lf 12282224791) (lf 12282224791)) (lf 12282388643) (lf 120960574849172) (lf 140754468700348)) (node (node (lf 10805829787) (lf 128654940913716) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 69825364451407) (lf 3375389)) (node (lf 96218610196643) (lf 4765294659) (lf 61030076801067) (lf 3342667)))) (node (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (lf 10920724719606218129416) (lf 5704884293) (lf 62129722712141)) (node (node (lf 1187977) (lf 12482723845) (lf 1187977) (lf 1187977)) (lf 7449468967) (lf 6376005711) (lf 8855513644349823500462)) (node (node (lf 10404368998033204142098) (lf 14630920282) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638441930791) (lf 12765570287955624935450) (lf 17249067261)) (node (node (lf 1335331) (lf 131953878499386) (lf 1335331) (lf 1335331)) (lf 12685058205) (lf 876643) (lf 3162411))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 44535120453701) (lf 132507057873069)) (node (node (lf 12013723795) (lf 16912523388) (lf 12013723795) (lf 12013723795)) (lf 11215841098488869093392) (lf 16040714439) (lf 9445818464107210014896)) (node (node (lf 6241361947) (lf 102264782405656) (lf 6241361947) (lf 6241361947)) (lf 66524279136297) (lf 6241869853) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 136353669906516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11732696719070832476190) (lf 195719646969892) (lf 3522871))) (node (node (node (lf 368669) (lf 3473785) (lf 368669) (lf 368669)) (lf 1053937981860438178) (lf 129206375243971) (lf 62129856897103)) (node (node (lf 117108525703317) (lf 589831) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 5704933397) (lf 2040040)) (node (node (lf 14832345237) (lf 126455112319016) (lf 14832345237) (lf 14832345237)) (lf 103916399648939) (lf 139103053717661) (lf 3244303)) (node (node (lf 810742502000967812) (lf 138554169589866) (lf 810742502000967812) (lf 810742502000967812)) (lf 140200551833759) (lf 1071983720075411622) (lf 3178821))) (node (node (node (lf 647199) (lf 3473791) (lf 647199) (lf 647199)) (lf 11879686309) (lf 7315497029) (lf 132507192090831)) (node (node (lf 3825410069) (lf 17046757502) (lf 3825410069) (lf 3825410069)) (lf 6863008549520194945170) (lf 1622166) (lf 69826438225983)) (node (node (lf 10671579287) (lf 139650057355316) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 14967070879) (lf 3293473)) (node (lf 127005338443943) (lf 5033746499) (lf 13355929156955920744490) (lf 3162451)))) (node (node (node (node (lf 873787397950718084) (lf 3539301) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104447402121) (lf 116561454579844) (lf 68726792478797)) (node (node (lf 1204243) (lf 14228168788) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 7449731147) (lf 1657386792662171728)) (node (node (lf 120407060603027) (lf 15704662122) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579116744491030) (lf 122610379350171) (lf 141304224751857)) (node (node (lf 2886000675) (lf 14227767368) (lf 2886000675) (lf 2886000675)) (lf 139100905971885) (lf 6913024067) (lf 3309867))) (node (node (node (lf 1237127) (lf 3441009) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 44535120437257) (lf 139104396091565)) (node (node (lf 29138736029715) (lf 1187847) (lf 29138736029715) (lf 29138736029715)) (lf 11879702701) (lf 7583965261) (lf 9445818463007429755056)) (node (node (lf 4093878293) (lf 126454038577176) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 68725718605853) (lf 3383707)) (node (node (lf 3557072931) (lf 128657491050586) (lf 3557072931) (lf 3557072931)) (lf 17114325179) (lf 1612349146651181094) (lf 3391803))) (node (node (node (lf 1286289) (lf 3219847) (lf 1286289) (lf 1286289)) (lf 4094009387) (lf 129207314800843) (lf 69826438324327)) (node (node (lf 7822122132367603810436) (lf 14630469639) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405347) (lf 5704818709) (lf 208915598770268)) (node (node (lf 2214846491) (lf 138549740404776) (lf 2214846491) (lf 2214846491)) (lf 105015911276699) (lf 1135028616763637916) (lf 3227925)) (node (node (lf 56627600613411) (lf 139654083887216) (lf 56627600613411) (lf 56627600613411)) (lf 17248526497) (lf 136905372803241) (lf 3342661))) (node (node (node (lf 1695889) (lf 1089543) (lf 1695889) (lf 1695889)) (lf 15906218149) (lf 14832738507) (lf 132507192058031)) (node (node (lf 720660063086346376) (lf 11275477032) (lf 720660063086346376) (lf 720660063086346376)) (lf 33538930286629) (lf 991317) (lf 1720444884026638398)) (node (node (lf 14966579351) (lf 119858981978166) (lf 14966579351) (lf 14966579351)) (lf 11658617006051033448476) (lf 17114587295) (lf 3457315)) (node (lf 127005875298467) (lf 13356277955) (lf 130307900137643) (lf 3424597))))) (node (node (node (node (node (lf 286727) (lf 3440987) (lf 286727) (lf 286727)) (lf 1384489) (lf 1017924579749298371) (lf 1071986469458690218)) (node (node (lf 1695903) (lf 10201636888) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 14832738501) (lf 131407411994799)) (node (node (lf 87971199090824) (lf 12482723857) (lf 87971199090824) (lf 87971199090824)) (lf 99517816152213) (lf 991257) (lf 140754603065566)) (node (node (lf 2214846489) (lf 138550679928886) (lf 2214846489) (lf 2214846489)) (lf 16980091067) (lf 778321) (lf 3211559))) (node (node (node (lf 565253) (lf 3359083) (lf 565253) (lf 565253)) (lf 792726454291169416) (lf 56630151028807) (lf 68727060930637)) (node (node (lf 5570224147) (lf 15704342533) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 14027448519) (lf 1657386792527724592)) (node (node (lf 837756402579759250) (lf 16912449553) (lf 837756402579759250) (lf 837756402579759250)) (lf 100617260679318) (lf 999920078253801626) (lf 3162371)) (node (node (lf 11476967587) (lf 16643981384) (lf 11476967587) (lf 11476967587)) (lf 34638576148511) (lf 15504007331) (lf 3375413))) (node (node (node (lf 6198790635083801870468) (lf 3424627) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204227498147) (lf 58829979639883) (lf 1135039063399170220)) (node (node (lf 46732801187861) (lf 11274616839) (lf 46732801187861) (lf 46732801187861)) (lf 11879686313) (lf 6107603027) (lf 1859763)) (node (node (lf 10537361557) (lf 139648178307096) (lf 10537361557) (lf 10537361557)) (lf 34638710399003) (lf 105181121517887267174711324) (lf 3195149)) (node (node (lf 88253503491431971867082756) (lf 128658296356966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 17114325151) (lf 131407277777063) (lf 3309885))) (node (node (node (lf 1679533) (lf 3473789) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 1679437) (lf 69826438291535)) (node (node (lf 10671562903) (lf 16107044871) (lf 10671562903) (lf 10671562903)) (lf 12148170915) (lf 14765695124) (lf 139104127525053)) (node (node (lf 4228112407) (lf 116560312827956) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 6376087583) (lf 3195163)) (node (lf 88858040197222780681601030) (lf 140750240481440) (lf 1925227) (lf 3195211)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408225) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 5704818755) (lf 1941613)) (node (node (lf 270353) (lf 12080685108) (lf 270353) (lf 270353)) (lf 4228243499) (lf 1695823) (lf 140203773452463)) (node (node (lf 50031738740763) (lf 14227767313) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 51133398278171) (lf 140203706269886)) (node (node (lf 10805829785) (lf 119859250413626) (lf 10805829785) (lf 10805829785)) (lf 139100906021037) (lf 1585318752055590944) (lf 3424553))) (node (node (node (lf 1613957) (lf 3342701) (lf 1613957) (lf 1613957)) (lf 1044931881915941000) (lf 15503777987) (lf 110016824881924623630434348)) (node (node (lf 10403094675) (lf 16643981317) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 14966972619) (lf 132507057856689)) (node (node (lf 2214830107) (lf 92369177608216) (lf 2214830107) (lf 2214830107)) (lf 31339772813337) (lf 6241869909) (lf 3227907)) (node (node (lf 12013854883) (lf 126458065109076) (lf 12013854883) (lf 12013854883)) (lf 69823216672815) (lf 7315677221) (lf 3359031))) (node (node (node (lf 368657) (lf 3408249) (lf 368657) (lf 368657)) (lf 129205167055019) (lf 120410416455883) (lf 62129856929871)) (node (node (lf 117108257235091) (lf 12214255623) (lf 117108257235091) (lf 117108257235091)) (lf 8855234388183685070992) (lf 6107586579) (lf 17181909224)) (node (node (lf 12684894365) (lf 11274879016) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051482) (lf 139103053766861) (lf 3326221)) (node (node (lf 99517413531813) (lf 139653412798566) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866543) (lf 1071984270166999206) (lf 3309887))) (node (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (lf 11611234469) (lf 7315497035) (lf 110621361574202983892762670)) (node (node (lf 6715326495144419672198) (lf 16912449543) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388627) (lf 14966907031) (lf 1153060608667254972)) (node (node (lf 10805829783) (lf 131953475846196) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 69825364451359) (lf 3522845)) (node (lf 100616656707747) (lf 5033730115) (lf 13355938164705535475786) (lf 3178833)))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 97926090784102505085681668) (lf 8389501035)) (node (node (lf 1319057) (lf 589829) (lf 1319057) (lf 1319057)) (lf 7449600047) (lf 7449747535) (lf 9372026984762365821102)) (node (node (lf 102815008792731) (lf 15435874321) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835947558) (lf 12765561280206010400794) (lf 141304358969585)) (node (node (lf 2617548835) (lf 136351925076026) (lf 2617548835) (lf 2617548835)) (lf 16980091061) (lf 811075) (lf 3195179))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (lf 58827831894059) (lf 4899528773) (lf 139104127639757)) (node (node (lf 12013756563) (lf 17046683653) (lf 12013756563) (lf 12013756563)) (lf 11216124826914795126800) (lf 16040845519) (lf 8892402629997261095088)) (node (node (lf 2214830101) (lf 10201137176) (lf 2214830101) (lf 2214830101)) (lf 66524279136281) (lf 51133398294605) (lf 3449251)) (node (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 12819325111) (lf 195720318058532) (lf 3178809))) (node (node (node (lf 630813) (lf 3506553) (lf 630813) (lf 630813)) (lf 1417261) (lf 129207314784459) (lf 62129856897071)) (node (node (lf 117110136316053) (lf 1105992) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 51132995625029) (lf 17181909224)) (node (node (lf 14832607389) (lf 128654135607336) (lf 14832607389) (lf 14832607389)) (lf 103916399648923) (lf 1135028616763703500) (lf 3260687)) (node (node (lf 810742502202318980) (lf 139653681234026) (lf 810742502202318980) (lf 810742502202318980)) (lf 9371806279240076607646) (lf 136905372803303) (lf 3195205))) (node (node (node (lf 9961593105864873607174) (lf 3506559) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12685025453) (lf 7315628109) (lf 132507192090799)) (node (node (lf 88520954929301) (lf 10200743953) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 14899789974) (lf 210015244632158)) (node (node (lf 12819095707) (lf 102266795671606) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 140202699612367) (lf 3359011)) (node (lf 127005875314855) (lf 5570617411) (lf 13355938164155175485482) (lf 3227987)))) (node (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (lf 97318121808009) (lf 954875284410613892) (lf 68726792478765)) (node (node (lf 1543675923) (lf 14630469637) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 6375989319) (lf 1657386792662171696)) (node (node (lf 120409073885339) (lf 16107044881) (lf 120409073885339) (lf 120409073885339)) (lf 100617327796375) (lf 121510733373595) (lf 17249050873)) (node (node (lf 3422871587) (lf 14630469704) (lf 3422871587) (lf 3422871587)) (lf 139100905971869) (lf 6913024035) (lf 3178801))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (lf 10994736881380318609451) (lf 4899512329) (lf 1135039063399416012)) (node (node (lf 29139004465171) (lf 1105937) (lf 29139004465171) (lf 29139004465171)) (lf 132503030849709) (lf 7583965257) (lf 811091)) (node (node (lf 6241361941) (lf 128653061865496) (lf 6241361941) (lf 6241361941)) (lf 66524279021593) (lf 8389369941) (lf 3178761)) (node (node (lf 29140078370853) (lf 131956025983066) (lf 29140078370853) (lf 29140078370853)) (lf 12819292335) (lf 1612345298024710182) (lf 3440955))) (node (node (node (lf 1417361) (lf 3375485) (lf 1417361) (lf 1417361)) (lf 7315234859) (lf 129207314768067) (lf 61030076833871)) (node (node (lf 1237015) (lf 15435874311) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 12544200348022960848916) (lf 208915598770236)) (node (node (lf 4228128799) (lf 139649252048936) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 1135028616360984732) (lf 3277077)) (node (node (lf 56628003282983) (lf 138555109113976) (lf 56628003282983) (lf 56628003282983)) (lf 104466222547104) (lf 136355549880550) (lf 3211591))) (node (node (node (lf 1302663) (lf 139269) (lf 1302663) (lf 1302663)) (lf 15906349229) (lf 15906480331) (lf 140203907735759)) (node (node (lf 720660063086346376) (lf 12080021521) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464596172608782372) (lf 696345) (lf 1720444884026638398)) (node (node (lf 14966841503) (lf 126456051843126) (lf 14966841503) (lf 14966841503)) (lf 11658900734477227884572) (lf 1144036915530023070) (lf 3522851)) (node (lf 127005875364007) (lf 13624713411) (lf 131407411962059) (lf 3178841))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc324f2c0d709d1 0x3a427a49e78396 0x10041ff860493d3 0x27b639b886493d7) (w 0x1d4c03b49ef8dba 0x1d4a4f9c72d13e3 0x3c03b872b10ba 0x27de0f181e513eb)) (q (w 0x1be222cc459080d 0xe041b249f98752 0x15dc29149fb85ca 0x1a24ffc45d13fb) (w 0x1fba500c6390c6e 0x1eba501c7e510b6 0x216c3a247af90de 0x2816007805b0e4e))) (q (q (w 0x281e2d4845f0c15 0x1d1a393c727001d 0x282e02d8a098e5a 0x11fc0344a0d8ea6) (w 0x283e303860d04fe 0x284617882f30039 0x1b22509c54f00d1 0x78418b4a158b46)) (q (w 0x206e39c881a942f 0x149250cc1250a49 0x1c3a50dc36502fe 0x209250ec3d10afa) (w 0x218c4274a1f9082 0x1c1a511c8171443 0x1ba2512c67f0e26 0x11fc2944a2788fe)))) (q (q (q (w 0x28ae2d3801c9453 0x22a516c7170e0d 0x21bc4134a2f8556 0x17ba518c85f104f) (w 0x1832519c5950c2e 0x18442f84a358ce2 0x9443064a378b2a 0x1a3c25a808a9473)) (q (w 0x28be25a8a2e9477 0x28f63f2885b0fa9 0x3a51fc2850475 0x1cb6396872b0b2e) (w 0x1a2513c47d144d 0x18a402d4a418726 0x164c2d94a438c4e 0x291e20985b4948b))) (q (q (w 0xbfa524c86f103d 0x1e6a525c2d506e6 0xe5c375479b906a 0x1ea2527c715149b) (w 0x212c3f04a219442 0x294642988728fc3 0xc0a529c6bf0b69 0xb5452ac0250046)) (q (w 0x296638a86e894af 0xd343ddc73d0f75 0x1e26425878894b7 0x16d252ec84110a9) (w 0x109c2dd4a5f8b26 0x298e29986e094c3 0x299642888531079 0x21b2533ca491099))))) (q (q (q (q (w 0x29ae4268a6990de 0x1b4a536c81b0f59 0x1ea41814a6f8e3e 0x1a2538c84f10c6) (w 0x117c2954a738732 0x29de32485ce94eb 0x13e253cc2cd07d1 0x29743c84a7b8aea)) (q (w 0x29f6171832494bb 0x208253fc5650df5 0x218c4304a818e6a 0x2a162a986e89507) (w 0x2a1e3b3885d0ec1 0x138a368c5db0da1 0x11742954a898832 0x21bc4214a8b8ae2))) (q (q (w 0x1e42546c6c50f4e 0x287c2de4a8f8e72 0x20e434f4a9190aa 0xc92549c86d0e7a) (w 0xb341f34a9585d6 0x1bdc14b83b2952f 0x2a6e3108a449533 0x1d4c3b3c85d0ecd)) (q (w 0x1be254ec077022a 0x1b3254fc6fb0946 0x1b32550c73710a2 0x21b439e8aa3909a) (w 0x1d9642d8764954b 0x225a553c73710a1 0x294437c4aa98a0a 0x2aae31e806894a3)))) (q (q (q (w 0x1bda556c863102d 0x218c3d44aaf954a 0x29c653886cc9563 0x1b3a559c4970ded) (w 0xa9c0454ab58bae 0x1bdc534880c956f 0x2aee34687069573 0x2ab43c64abd8af6)) (q (w 0x2b060fb85ce957f 0x16f254ac3b71529 0x16fa561c5930ca6 0x164c2dd4ac58b26) (w 0x1eaa564c653158f 0xf0c53e4acb93da 0x2b3e31d8aaa959b 0x2b46013802514bd))) (q (q (w 0x2052569cacb0dc1 0x214c3c74ad594d2 0x2b5e33386f68f1f 0x1bb239dc73b0f25) (w 0x207c5624793872e 0xdaa551caa30e7a 0xb4c1814ad9824a 0x2b7631086dc95b7)) (q (w 0x223256fc3fd0865 0x2b444514ae185a6 0x2b96363860695c7 0x1d6a573c373069d) (w 0xf7a399c0770e66 0xe04184475b859a 0xb041ef4ae985ca 0x2ace24a8ab295d7)))))) (q (q (q (q (q (w 0x1f32576c6210dbd 0xecc3e6c757106a 0x292440a4aef80ee 0x2bce534885e95e3) (w 0x213c3664af58dba 0x175257cc73515ef 0x2be43d44afb83b2 0x2be633d85cc8f53)) (q (w 0x16da57ec2c7045d 0x122c5554aff8c1e 0x192437b4aab82a2 0x1ce442a86cc9603) (w 0xe5c18547398f22 0x2c0e1e1870a8f23 0x2702509c5511425 0xe645094b058aca))) (q (q (w 0x1bb2583c6e90dd6 0x284c0348b098736 0x2c1e583863d0c76 0x107a585c67d0d75) (w 0x10c457c4b0d890e 0x1c2c1e38a2e95f3 0x7ec2e74b0f8e0e 0xe6c5394b118cfa)) (q (w 0x2c4e0fb822c94e7 0x27e258ac0b501dd 0x1b8442f873d10da 0x1bac2aa8ace962f) (w 0x18ec5424b198dda 0x2a163908b1914e6 0x107a58cc1a50619 0x1f9258dc3ff08f6)))) (q (q (q (w 0x111450247e590b6 0x144408681110892 0x2c7611a82390a26 0x19ac3ac880b106d) (w 0x27bc40c4b1f80ee 0x2c8e2098b218b62 0x1b72592c0c50601 0x1ca43934b278c2e)) (q (w 0x1ca64f987468e4f 0x21424f9c4130b61 0x1d1402d485193de 0x27be06183008e8b) (w 0x17dc2f8846f0895 0x2ca616983188bef 0x1caa506ca0d00ed 0x18442d8472b90ba))) (q (q (w 0x1eca596c5951657 0x1b7a528c31714a2 0x7842df4b2f8c2e 0x2cce29f86dc9663) (w 0x16f259ac4110b61 0x12fc3534b378cba 0x2cee25f869c9673 0x1a7a4f6c9ed1031)) (q (w 0x27b45974b3d8412 0x1cdc40c85b2967f 0x16ea5a1c8651683 0x20542d94b458cba) (w 0x1b225a3c86d0e7a 0x118c2954b498b5a 0x2d362ca85b29697 0x213c39a88170b65))))) (q (q (q (q (w 0x19345a386f6902f 0x2d460fe85d4969f 0x2d3e2ca8611169d 0x1bda5a9c54b0a45) (w 0x19242dd4b558c9a 0x2d660d986c896af 0x1b825adc1c30605 0x16945154b5d86da)) (q (w 0x1b12515c8c11106 0x16f2421c73d1086 0x157a5afc59303c6 0x4125b0c06100ba) (w 0x2d9647c8b6381d2 0x2d925b3c5a30c09 0x2d9604b8095067a 0x2da604b809516c5))) (q (q (w 0x70c17f8a6d148d 0x2db6429882296d7 0x214c3d94b6f90e6 0x16f454088448f67) (w 0x16f2540c1e10d8a 0x13ec4864b7183c2 0x2dd627e892496e7 0x24425bbc60f0b61)) (q (w 0x21cc37b4b7996e6 0xdaa5bdc8230e6e 0x141447c4b7d8c02 0x24325c0c90d16ff) (w 0x2e164928b838a06 0x13a25c3c1c31489 0x3441874b898812 0x2bfe57f86ea9717)))) (q (q (q (w 0x1b4a5c6c0bb1711 0x108c5ab4b8f8e22 0x2e46175836296af 0x23e251cc5ab1471) (w 0x166c2dd4b938a0e 0x2e3c5c24b958c96 0x17403085730aba 0x1e42a5857e971f)) (q (w 0x203a5cbcb7900fa 0xd543644b999506 0xf7c2d1860d0742 0x194c1d1891d1232) (w 0x1bdc37d8b550c92 0x26404b805f00ba 0x2e065b48b809737 0x1b84550caa110c9))) (q (q (w 0x2e7e42886cc973b 0x1b745d0caf30ded 0x2e9657986e09747 0x23e45d3c0d7020d) (w 0xcc419b89011753 0xf7a5d5c097012a 0xd925d6c3a306da 0x1a643024baf85ca)) (q (w 0x2ece31089209763 0xe8c1d489fb1211 0x1cf443686fb1736 0x24a45d986dd10be) (w 0x24143918921125a 0x2ece43788389737 0x2ede34e8bb590da 0x14745c18b9b1249))))))) (q (q (q (q (q (q (w 0x1f403c857f0a36 0x2e3c5cb85610a5a 0x292442f4b9b9702 0x2cc62c98b309773) (w 0x17742eb88fd1232 0x208c36e86211242 0x21cc39e873710be 0x1884428473790da)) (q (w 0x183c35c48518d9a 0x218437b86dd0c92 0x213c39e873510da 0x26c04c86cd109a) (w 0x2eec42889209777 0x2de42b0852d1756 0x2e3c5cb8929125a 0x2de65cd8b81120a))) (q (q (w 0x2e6c5bc86d31249 0x1cd443086dc96f3 0x1cf442f86dc8e6b 0xdcc370473d903e) (w 0x2b4e56982fe971f 0x2e5e04b8095174d 0x117c50383610a55 0x28c651885f09737)) (q (w 0x2d2a5d3c1b10d91 0x1b725ddc019024a 0x3440774bbd8c26 0x2efe03c88c101ae) (w 0x2c0a408c8131021 0x20942dd48138e2a 0x1d5403b48259082 0x2f063088b4c8eab)))) (q (q (q (w 0x20fa5e1ca1104a5 0x21d43528bc59082 0x19345db8b54978f 0x2f2e21784f09793) (w 0x2d965d58b651209 0x185c35b86711239 0x2eae04d80990c1e 0x2f3602e80610ab9)) (q (w 0x2f325e7cb7b1591 0x2da447c4bcd8e3e 0x2f4606f84f296d3 0x2f343694bd38632) (w 0x16ec21184f0979b 0x2f5e17a86c897ab 0x1be25e6cbcd1709 0x18844f94bd98746))) (q (q (w 0x2dc09349f38b26 0x24642d1891c816f 0xdaa5edc6530c9a 0x180c1b44bdd8c06) (w 0x188434e4bdf8a56 0x640598b4a97c3 0x117c0d88bc29697 0x6c636486050c0e)) (q (w 0x2e725e1c0d10615 0x1cf45644be386da 0xb8c364473d8c42 0x247432381b097cb) (w 0x184324864d17b6 0x1ec02f88831182 0x1cdc36a491d9242 0x24a4211891d0df2))))) (q (q (q (q (w 0x1b24301852a8e6f 0x1b4a301cbbb06d6 0x241439b891d8e46 0x180c484473789e2) (w 0x1cdc301c3a30752 0x2cc482807d00c2 0x1c64383473789e6 0x2d2c29585ff17b7)) (q (w 0x1cdc49685ff8d92 0x2e5c0778b150166 0x230403e80610a5a 0x2de42798b8100f2) (w 0x2f345b08b83124a 0x13cc05985fe8e6f 0x1f403086028bff 0x2eec5ef81b08c07))) (q (q (w 0x2424307836d0c92 0x2e3c36e86e10df2 0x218c3e9886110f2 0x180c18c87b10f6a) (w 0xcbc05985ff125a 0x1f403088f901de 0x1e402f88831182 0xb4c27980df00f6)) (q (w 0x2ad20d8c9051202 0x101421945ff8e46 0x6c407186c91456 0x1cdc27888c100fa) (w 0x24a45c08b7909e6 0x14b45e68b83124a 0xd5c1ae83de8363 0x230450884030a56)))) (q (q (q (w 0x13c404c80971106 0xf7a301cbcd16f2 0x1ec03c86f307ae 0x1b4a3dac099012e) (w 0x1c6438548798e32 0x1ed443c892c9107 0x1cdc0d886030742 0x2e0c492805f00ba)) (q (w 0x209443a41b19702 0x249453781b08c07 0x214c40c41b19706 0x1ed65a186dc8e6f) (w 0x20ea412c2eb0d91 0x1c1a39ac69d0e6a 0x214c3fe48c18d06 0x23e638887068ffb))) (q (q (w 0x20c2484c2d505fd 0xef4387483190b6 0xac01784ea9457 0x16ec57885b0956b) (w 0x2d2e1ff846295e3 0x1d425b0ca6d05fd 0x16544e3475190b6 0x23b40454b818b26)) (q (w 0x70c5b08b869707 0xf542be870a96c3 0x2f7e1c386ec979b 0x2f9e16a82d312ed) (w 0x1c2c5f4c17b09e5 0x262a5f6c57d17d7 0x2fc64c68bef89f6 0x2fce015802f09d1)))))) (q (q (q (q (q (w 0x2fd634083cf0e11 0x1b1255bc03f156d 0x12142614845908a 0xf04072832497ef) (w 0xc240a980dc97f3 0x184c34e4bfb861a 0x1a25fec4bf0c96 0xbfa5ffc5550aa6)) (q (w 0x2edc4fc4c019442 0x5ec0bf84f2976f 0x52451380689807 0x3016292852304fe) (w 0x190a603c54b0dda 0xcaa604c06500c6 0xea41a74c0b83fa 0x7dc1914c0d85b6))) (q (q (w 0x16dc2cb8416981f 0x19c3204c118b66 0x183c303463f8c7e 0xd8c0a48a0e8c83) (w 0x2a0c41d4a0f86d6 0x16f260ac6df1827 0x18844d94c178b26 0x306e22d84069833)) (q (w 0x64a40fcbb3103d 0x1b725d9c16d028a 0x1c3a60ec69d0b16 0x14cc4284c1f8ae6) (w 0x308e0c881069843 0x1bdc612c56109e1 0xb941b14c278846 0x30ae12883629853)))) (q (q (q (w 0x1594616c65d0ded 0x1dc3e683b4985f 0xd8a3e6c6550cae 0x2bcc36f4c3184de) (w 0x30d629986dc9867 0x1baa61bc6111361 0x18844db8c39870e 0x21743eb4c3b8c1e)) (q (w 0x30f612783628faf 0x1d243ecc84b0fb1 0xd8a61fc05b082e 0x28243d04ae595ca) (w 0x1f6a504c2b500b6 0x11c43d284171016 0x11c634f869d056a 0x11c2395c72b001d))) (q (q (w 0x309c564447187da 0x309e1fb85ba8fb7 0x17342178a110d91 0x26bc4d885db0b46) (w 0x26e44d986530c9a 0x236c44e87190e46 0x1b444d74a118c92 0x192438489b90ca6)) (q (w 0xe0c24280689883 0x1ad41f086bb070a 0x31044d985dd059a 0x244444e86491422) (w 0x208c43687da890b 0x20f441c885310de 0x2ef23edc6210d3a 0x26ba436cb5515e6))))) (q (q (q (q (w 0x12fc3ed86d50bb6 0x1c7c4dc89b3136e 0x12144ce87190e46 0x1f6e60a869c890b) (w 0x1b5a242c4850da5 0x20fc5f046d78bba 0x305643a8a119082 0x2672620c5331359)) (q (w 0x184c36f4c438a06 0x311e62189b4988b 0x21845764485890a 0x202c3a64c4990c6) (w 0x188459c474d80b6 0x313609f83009897 0x313e061837b0601 0x1bea521c7291485))) (q (q (w 0x314e1d88c518ad6 0x315614b8295062d 0xdec1bc854100b5 0x1b8262bc6df0dba) (w 0x316e2a18c5986f6 0x290a62ec4510c09 0x1da521cc5318b6 0x1ca462b47518ea2)) (q (w 0x196432d8a4318a6 0x290e12483628e53 0x317e319863500d1 0x2aae3758aab0dd9) (w 0x315c30f861d00b5 0x1dc3a9885d0e8e 0xf8a30fcc5b0cc6 0x218c4144747828a)))) (q (q (q (w 0x1eae42987aa8ea7 0x20b2414c5fd0a51 0x12fc238482d9082 0x1a742d886df04ce) (w 0x18845228ac903ca 0x20fc3298ac30b26 0x210440c882310c2 0x21c443a885310c6)) (q (w 0x26dc32986f910e6 0x226c391871f1366 0x26e41d18207121e 0x12141db897b077a) (w 0x1b52238cc47135e 0x11c623888618bb6 0x11742d186850c09 0x11c62388c4698af))) (q (q (w 0x2b2421ac4350d39 0x2064411883f0b62 0x21cc43a88531082 0x26e432983a30df2) (w 0x30ec2c98485077a 0x26bc4d9899d08e2 0x1ad425586bc890b 0x121423886d68957)) (q (w 0x20660c883e8890b 0xfa2242c485188d 0x1baa411c3871556 0x11c4368483f8c62) (w 0x1752238cc47090a 0xbac60744858862 0x2c6e0178b1a9557 0x2eca5a5c47b1695)))))))) (q (q (q (q (q (q (q (w 0xb40e94bb3812e 0x74601681d083a7 0x10820eac02d03a9 0xbc20d4421805e) (w 0x107e017841e8837 0x812101c03f0405 0xb40eb4205807e 0x75e01f8200805b)) (q (w 0x28ba077c03d01dd 0x25c0c942018082 0x28be12c8a3e8327 0x11a024c03b0091) (w 0x26416740478076 0x37601580dc859f 0x130a015c02b01b5 0xec02540db8136))) (q (q (w 0x1076017841c8097 0x1312219c0410865 0xf458a44c38136 0xbe0178b0c898b) (w 0x2fda51fc04115bd 0x1c7c61c409b8136 0x130604984c095bf 0x105a022c0210089)) (q (w 0xe42144417804e 0x7ae01b81ea8853 0x7a20f3c03703cd 0x940e341e9806e) (w 0xad604882b4838f 0x62a064c0230191 0x24415c418b811e 0x28d62d18a348573)))) (q (q (q (w 0x38215bc091056d 0x10451d40e1806a 0x2c362d38b109477 0x2c62588c2ed1815) (w 0x1c845834b1585da 0x2c3e0208b0e960f 0x2bc24fbc03713ed 0x18843da4af18b26)) (q (w 0x1f3632987cc8f6b 0x3a397c72f001d 0x1d2c02d400f8e62 0x1d263a4805a8e63) (w 0x1da02dc74f00b5 0x1d6403b474b8eae 0x1d3e3b7814280ef 0x68a0a1c76d0285))) (q (q (w 0x1dfc0d147578eee 0x1db63bd81a28eb3 0x68a3b7c7790345 0x1fdc26841a38efa) (w 0x1de63fd84d08eef 0x13423bdc7f509a1 0x212436244d18ff2 0x1b1642386c48efb)) (q (w 0x1f020d1c8410345 0x1f4c3a7477f8fa6 0x1d663e987588e9f 0x1d5a3e0c86f1005) (w 0x218c3de475790de 0x1f4e43188048f7b 0x21123b7c8630edd 0x214c3b647f590c6))))) (q (q (q (q (w 0x1b1642986c48edb 0x1e523c2c85b0f09 0x216c3e4479590b6 0x1dee42d877a8f93) (w 0x1e5a3c0c85d0f01 0x21743f3479790ba 0x1d0e42587428fcf 0x1d8a3aec84b0eb9)) (q (w 0x212c3c147639096 0x1cbe425872e8f07 0x1cc23bbc84b0eed 0x20d43a54731906a) (w 0x1dd640587748e97 0x1da3f5c80b0fd5 0x1f4400740779016 0x16e3e8805a801f))) (q (q (w 0x7201ec03d0039 0x21ec00e40838106 0xc6018801c8fa3 0x7201dc03b0039) (w 0x10400e403f807e 0x1fe03f801c8083 0x72040c0810039 0x232400e47f7917e)) (q (w 0x1fee470801c8ff3 0x72401c8c50039 0x235c00e4805919a 0x20d6472801c9017) (w 0x72420c8f50039 0x23c400e484591da 0x2126468801c908f 0x72425c8db0039)))) (q (q (q (w 0x44045401d91d2 0x4e009808a8023 0x11200ac0150115 0x122022c08d0066) (w 0xa402340498052 0x12e014804a808f 0xc200fc01f0fa1 0xa401d403190fa)) (q (w 0xee44087f68053 0x1fea045c88b0ff1 0x221c40147d1914a 0x1fe644788048fef) (w 0x20d23fdc8991015 0x22e442048039152 0x202e4588844900b 0x212241ac8b5108d))) (q (q (w 0x227442548419126 0x76456801c908b 0x2912411c7211045 0x14cc4c748478382) (w 0x1814139860c9093 0x214e22f84069097 0x138a424c8490db9 0x115c28d885b8836)) (q (w 0x9ec0e8485d88be 0x1a2431c30d0616 0x21be28d854d1096 0x21ee27484e7090e) (w 0x2206244848b09d9 0x70c52548878c8e 0x181442586469127 0x10401f85d4914b)))))) (q (q (q (q (q (w 0x22fe03281269153 0xca2462c529114a 0x232617a803d007e 0x224c466cacb0dbd) (w 0x2292468c3730c42 0x181a46bc3ff0832 0x14cc4b448db84da 0x2b74470c6df06e6)) (q (w 0x23a6075832491cb 0x21be5bc854910dd 0x138a476c2e90d91 0x138a478c4e902aa) (w 0x2c6647888f58aba 0x212642488e10db9 0x23862d485ab0039 0x14a2472c62111c9))) (q (q (w 0x2540254b79824e 0xc4417381d08097 0x16942e64bf78616 0x250c28289a69817) (w 0x140c28389369873 0x16a43644c399872 0x16ac17386c89877 0x1a642e284f498c3)) (q (w 0x12dc2bf808502fa 0x273c598898898c7 0x14144d54b3192be 0xea437d4c65928e) (w 0x188430b89d098cf 0x31ae2ca85b098d3 0x185c2d84c6d9006 0x275a638cb8118df)))) (q (q (q (w 0x5e40934c7398d6 0x31de32585ee98eb 0x31e64c18b551301 0x185c4eb4c7b98ce) (w 0x26f2639cc7318fb 0x166c59b4c7f8a66 0x10401e84f4966f 0x12cc25784069903)) (q (w 0x183442582529907 0x321e04484af190b 0x181a644cc5f0c09 0x2782645c25118be) (w 0x32364c2899718ce 0x64a647c1fb0ba9 0x14cc4e24c9182e6 0xcfc02182149927))) (q (q (w 0x325e281894e992b 0xc2a64cc6171301 0x283264dc0d9072a 0x283a64ec4bd0976) (w 0x101427a4a0f84a2 0x15f400a4c9f9902 0x14cc4e04ca18af6 0x13a41fe84f49947)) (q (w 0x329e1218608994b 0x252a654c2db062d 0x2582655c9490662 0x32ae65583350676) (w 0x16644fa4cad8d9a 0x32c63b389f0995f 0x1fd2657c597195d 0x164c5404cb38b26))))) (q (q (q (q (w 0x62c39887729503 0x319c3fa8870996b 0x32e61768202996f 0x28023b1c7630ea9) (w 0x32ee37486ed0736 0x1fd2658ccb10225 0x29cc3754cbd85aa 0x15542a98cbf9402)) (q (w 0x24b44eb8cc19976 0x1d743a448b99172 0x33160888a049987 0x22c44928cc113a5) (w 0x332619d86cc998f 0xc92665ca8513b1 0xeac5064ccd8d8e 0x186c1b88ccf875a))) (q (q (w 0x1bec37b86630c32 0x27c430c8a0a99a3 0x129c06d4cd38b66 0x33561d48318894f) (w 0x268a66bc7e50e89 0x27d266cc9d1097e 0x336e26784cd021e 0xbfa66ec1e1166d)) (q (w 0xc9266fc36f037e 0x19745574ce181d2 0x339626687f499c7 0x3a42794ce78b42) (w 0x16545c485b499d3 0x2ac418188b90176 0xcec366884f155a 0x22e616a895f0386)))) (q (q (q (w 0x2ac42da8b8d0605 0x14144a34b8d955a 0x33b636989e099d7 0x22e64ba89e31172) (w 0x1654677c1c31719 0xcec16a86cd109e 0x22c44928cca99e3 0x33c40e18b4f0da6)) (q (w 0x33ce16586b89997 0x33d648b88df1419 0x33de25f864d0d39 0x159467cc6d31381) (w 0x332e6788ccb19f7 0x29a42d98cd11211 0x213c4268aad1562 0x70c2ca833b0d9a))) (q (q (w 0x33c636989de99a3 0x22cc49388ef19a2 0x22e466589c30aca 0x1b345358c669997) (w 0x2f22535ccab1296 0x256a5e4c611097e 0x33fe64b8cfd8da6 0x33044ab4ccb9996)) (q (w 0x332c4ae88fd1116 0x340e3698cc69a03 0x14144a24cf199e2 0x33044de4d059352) (w 0x159445089151386 0x70c2c98b8c922b 0x13a42048afe9a0f 0x2ac418180bb155a))))))) (q (q (q (q (q (q (w 0xcec55882ff06da 0x1afc2894aff8386 0x1f4c2738b8d0a5a 0x342655883030176) (w 0x16d44f884751415 0x2bfc68489c29a17 0x213453486fb068e 0x1b344278ab105fe)) (q (w 0x24540e1833b05aa 0x22e46658d0119e2 0x2456267872e9173 0x25c457fc50312c9) (w 0x22e645c86d31997 0x256a5e8c56117a1 0x25443698cf189fa 0x342627d89369a03))) (q (q (w 0x11a4686c4910899 0x1dc43f6818b0b1e 0x16542cc872b001e 0x434088810f07f6) (w 0x1b1427f85130a22 0x2704263852f0aca 0x1b4c4da88af11d6 0x21c43e9887305aa)) (q (w 0x80a234c8771022 0x10bc215857f010a 0xfc687c4f509e6 0xc9419482ed05de) (w 0x323427f894301d2 0xd1436989b51162 0xc0a688c6fb0746 0x194c4fc4d1394da)))) (q (q (q (w 0x11a467d8d109a2b 0x144c35f85b288d3 0x32ec375852d0c1e 0x33441b683471362) (w 0x244419d81c31212 0x2364487889b113a 0x2ac43e98a690df6 0x1b34427884d155a)) (q (w 0x340419d89ad136e 0xb5466f434789fa 0x26b267dc33b19bf 0x11a41a3856509fa) (w 0x13f44f043479172 0xd1c4dc86d308d3 0x19344fc43479172 0x344633885cc9a03))) (q (q (w 0x345e36984fd12e1 0xd1e45c834712ce 0x31d245cc54b09cd 0x289c2948d19815e) (w 0x301c45c815300d2 0x1bb4374827f156a 0x12bc5a548b98a96 0x347650086ea9a37)) (q (w 0x32ec2a78551197d 0x26cc5a789b11977 0x227448881c3160e 0x347e5a689b0997f) (w 0x30163768c050dd1 0x26a254ec2911539 0x20242a34d218a0a 0x2ec273454780b6))))) (q (q (q (q (w 0x348e3d583011013 0x12242948d1909d5 0x30141cd8a73144e 0x1ba455a834511fa) (w 0x2422513c54b0dda 0x21cc3d58d198386 0x34962a586ed06da 0x2762693c1c30b6d)) (q (w 0x24946638b0716aa 0x2422694c54b156a 0x34a4695c1c30f52 0x289c2a586ed06da) (w 0x301c69589249a53 0x2ad46928d290ac2 0x152c37686e906da 0x70c5a74c07944e))) (q (q (w 0x3014583856113b2 0x301c19d8925198e 0x289e2a58ab5144e 0x183c31c81c31a3d) (w 0x284c55683990dd6 0x15843668c05109e 0xcec44e8911197e 0x62c2c7439992a2)) (q (w 0x16543328cd2969f 0x2e1c3348d0a980b 0x1a72603c1c30b26 0x26d265fc623097a) (w 0x34aa1ccca270732 0x152c19d86ed06da 0xe644af89b913c2 0x183c5c485b68733)))) (q (q (q (w 0xbbc41a845f0c0a 0x27342d186c905da 0x334405d89d51a0e 0x23bc16a81c30606) (w 0x2ac455688b3124e 0x261c37b8649109e 0x1b344268a6918ce 0x452513c9df0676)) (q (w 0x1e5c11e83510142 0x289c4ae4b898ece 0x32544d44a27936e 0x33a465f82b7128a) (w 0x27c43a88a0b0f3e 0x1be44fc83ab130e 0x2f14459892711de 0x21345348855151e))) (q (q (w 0x10bc57d8210998f 0xbbc4a288350086 0x2bee4d48ce905da 0x1b2457d8bd3130d) (w 0x301c4ea89cd0b46 0x331c32486f5180a 0xb540e18d2b06e2 0x2ab4459892711de)) (q (w 0x21343d78855151e 0x1b344278ab119f6 0x15844ae89df0676 0xd3a57dc5690ad6) (w 0x289a5e9c3010262 0x4401f4a2795f6 0x289c4f14afb802a 0xe661a386d30732)))))) (q (q (q (q (q (w 0xb541b880c70601 0x16ac1238606944f 0x13242d086c4980b 0x1a741588c9c980f) (w 0x2da44824cc78d3e 0x3346674898496d3 0xc6462a876301c1 0xfce1f987f48ec7)) (q (w 0x334e14582950419 0x832683c4fb134d 0x16544e94d0b83d6 0x23404882149a3f) (w 0x34a627e8d069a4b 0x10c457d4d2d8da6 0x15c457d4d2f83fa 0x34be69781fd09f2))) (q (q (w 0x1bea1cccd2d0731 0x1ec4438831917a2 0x34c6074898697a3 0x1bec2b084f317a2) (w 0x34ce3d38ab114d2 0x1caa69ac1ad04a5 0x21ca264c4c90996 0x16643964d239a46)) (q (w 0x25b4326896e8e5b 0x345c45c89669a6f 0xd1c1cc890112e6 0x1eac4494347868a) (w 0x2e3c68bc8650733 0x34ee50f877c9a73 0x289c18080c10229 0xcb46684a2785aa)))) (q (q (q (w 0x250c4f88767144e 0x13f427f88eb1246 0x21943d5850b06e6 0x1584678853f171e) (w 0xc12513c5690ad6 0x33c60e18cd1818e 0x34aa69ec5ed0479 0x296c3d34d3f8676)) (q (w 0xc123d3ccdf04be 0x1540df81150182 0xd340d085ed047a 0x1eac36287bb069e) (w 0x296e16a886510be 0xa441a683990f7d 0x21ca6a0c2d506e6 0x33b26a1c6fb0732))) (q (q (w 0x2a3c1064d458676 0x337c13281eb0f5a 0x1cc40068ad7037e 0x1dac3c487770e96) (w 0xeb405581150ed2 0x13426a3c3ab0752 0x8f46a4c00b001a 0x97c3a687310f3a)) (q (w 0x1bdc30f8d4706a2 0xeac1d682d50b02 0x15041b986df18b6 0x351e43987bf171e) (w 0x1cc4050876b0229 0x352e16a8cdf0602 0xadc00581c31a15 0x1dac56b8659022a))))) (q (q (q (q (w 0x1cc43c387a113e2 0x1eb4547862d1416 0xea41d683731a96 0x224a685c6f70756) (w 0x1e7411e81a1151a 0x342c1a8825f0e9a 0x351c2c086f70c3e 0xeac1d6850b05aa)) (q (w 0x15041b986df18b6 0x1efe43987bf171e 0x23aa546cd2b115d 0xdcc54687bf1a56) (w 0xdcc69589228f7f 0x2a341cc87be951b 0x33a449c43999a2e 0x17a411e47bf92f6))) (q (q (w 0x18742d085ee8bd3 0x1cbc5058b890886 0x15a437a875513e2 0xeac1d682d506e6) (w 0x168636983988887 0xfa30ec56119d1 0xbb417784e307fa 0x3a419284f50652)) (q (w 0x342e0df8304951b 0x2e3c6a3c52d1519 0x26144a188b10746 0x272a6a6c9b50752) (w 0x274c2178d4f8cba 0xbb4177886f007e 0x13d419483250d8e 0x19244588ce901d2)))) (q (q (q (w 0x354e0e183049aa3 0x70c404c8090609 0x1bdc6a8cd511aab 0x219442f87ab14d2) (w 0x26144a1861d1a9a 0xe8c16a8373136a 0x168419c833b0752 0x1b7a2d0c3471a5a)) (q (w 0x115c20d4d4d93da 0x33fc36985a09aaf 0xdcc69f89b48b43 0x330e66180c89ab3) (w 0xd3a3d3c2d50f4d 0x21c43d587bd1a96 0x27c46a086f910e6 0x1b7c2a087a71416))) (q (q (w 0x15ac16a8373171e 0x2f454e4d418ad2 0xc041a7834d0df2 0x217c3d587bb14d2) (w 0xb541b98d4110ca 0x313a6adc5690ad6 0x2f42627cc5b1596 0xb546a08d5d9506)) (q (w 0x2364487889b0a16 0x5842a08d4a9abf 0x1ef418c8b8f069e 0x21c43d587b31506) (w 0xdcc6af86fb10e6 0x243c44d850b05aa 0x1eac3dd8bd29abf 0x2f4e62d886510be))))))))) (q (q (q (q (q (q (q (q (w 0x2e3a6acc6d31ab1 0x350e6a18d618b02 0x246ad85071245 0x8f42f686c50eee) (w 0x1dac3ae879b0192 0xa442b581150ed2 0x1be437d81b90142 0x337c180834f069a)) (q (w 0x1eec5348a551212 0x350c432885f0f56 0x2628582d506e6 0x17b616a837317a5) (w 0x4543d887bd069d 0xd4467876b0632 0xb546a08731000a 0x1e9c5c785410bda))) (q (q (w 0x1dde2b583730dbe 0x14b46b08d230df5 0x345c16a8373171e 0x18744a1479b9ab2) (w 0x2f4e36987a7930a 0x2e0a691c0131015 0x2a342ba8571077e 0x350649288b119d2)) (q (w 0x70c18280a10191 0x22bc49187490eba 0x1b7c2a0825f0da6 0xb541b98b8f18b6) (w 0x1ef41a7834d1506 0x1bec43988710f56 0xcb419d833917a6 0x1e6e16a83730f36)))) (q (q (q (w 0xd3437c80a11539 0x1eec5348301069e 0x3584432885f0f56 0xb541b9856b0ad2) (w 0x2a762f688c711f6 0x2cbc5e9c0730479 0x1cc43ce876b022a 0x66405085410e9a)) (q (w 0x2e3c1a7834d04b6 0x2a0c3de89090602 0x1bec43988710f56 0xb541b985ed153a) (w 0x24ba54ec88911f6 0x350e655833d0c3a 0x4c0454d5999fa 0x15c41df80150022))) (q (q (w 0x24bc6748a8d0aea 0x222c47e8cab067a 0x2e3c2968cfd12a2 0x356437d88711506) (w 0xd1c2d0879b153a 0x34aa2d0cd2d0a16 0x4d41a7479b86e6 0x34b60b18d4a953b)) (q (w 0xd1c4af879b19d9 0x29408a4ced8b42 0x3514676416182c2 0x27d22d0c5a112be) (w 0x6e4060849d07f6 0xc0437b85110d8a 0x29a42b284c71212 0x23ac49187ab0f82))))) (q (q (q (q (w 0x219442f89c1115e 0xdcc29f8b8f09fa 0xfee1d583ad05aa 0xdcc1fd8d2b1369) (w 0x33b62998d3887f7 0x29a427e8b050df5 0x2c1629f8b8f10be 0x15945c78af30df5)) (q (w 0x1e6c4e04d2b8a66 0x16841a386d319da 0x14fc6204ced99fe 0xbbc68788c89883) (w 0x3a4194832505da 0x22c44c2894319ff 0xce42d083a3068a 0x1b4c676832d0676))) (q (q (w 0x343c6958cf89a1f 0x33b42d083470676 0xcf467f892e99f3 0xea44a58cfd1116) (w 0x33e44a98d2b0746 0x16841a2834719da 0x257c6498d3899db 0x1684676895f1a8a)) (q (w 0x4c3fc4347868e 0x16864808011002a 0x33a44b082db17a1 0x33e623c80da99db) (w 0x259267ec61d0df5 0x32bc3624d0f89f6 0x1444088834b093a 0x219442f87c10a26)))) (q (q (q (w 0x351631686de995f 0xd1c6654d5986ea 0x335616d8cd4868f 0xd1a423c62d108d) (w 0xeac4f843478da6 0x2ec5ad4d63875a 0x34bc2178a7a96b7 0x2c4417781ff1192)) (q (w 0x29ee07483250652 0x2542623cd29188d 0x32fc5054d2f89fa 0xb541b889ee9acb) (w 0x359e27e897a93df 0x260a626c3711899 0xb546264d6999d2 0x35ae5ad84e6989b))) (q (q (w 0xdb42318a010de1 0x11ec180808700f2 0x51c057812707fe 0x139c29285230176) (w 0x35b62a58ab509c6 0xd144278ab1133e 0xcec366856105aa 0x350c3d48d6c9adf)) (q (w 0xb541a28d6f12a6 0x26a428185650ac2 0xaa3d4cc470a06 0x26926b7c0eb028e) (w 0x99415a4d718e42 0x35ce25f869d0d4a 0x3c42798d6f09cd 0x14941d487a7130a)))))) (q (q (q (q (q (w 0x15842b289c10a96 0x35b45588bd09adf 0x27042b087a7065a 0x51c2754d758aca) (w 0x29cc3788a010836 0x19344e9845708be 0x35bc37c872113b2 0x24942a585230a4a)) (q (w 0x1ea44ef89c11162 0x311c1a385610aca 0x51c057802a8f53 0x35e60fc83229aef) (w 0x230c6bdcce9119d 0x62c298858e9afb 0x240a6bfcc9d1416 0x25e26c0c8f719d2))) (q (q (w 0x70c1084d8399d2 0x1752019c033006e 0x16ac5a54d8583fe 0x31d417685290d92) (w 0x35c62818d709b0f 0x36260c5874b0ee5 0x35aa6b8cd71068d 0x2ac46c5c2d50a96)) (q (w 0x363619d86cd109e 0x21f44618cff119d 0x2d3e64e8b4e9b1f 0x2d3c4be8d471275) (w 0x358c3a587731afe 0x1dce1d583ad0746 0x1dcc47b8cff1205 0x363c5f98d3f06e2)))) (q (q (q (w 0x204452b8cfb1b1a 0x1b3442788571562 0xcec2838d710cb2 0xe8c37b8c67068a) (w 0x1dce62387a90df6 0x10bc2bf817d09e9 0xc7c2ea4a57990e 0x14a267dc42f09f2)) (q (w 0x23f453d4d4782f2 0x24bc4458cff1116 0x256432989550a0e 0xd143b9894b0e42) (w 0x1bec1d18c67068e 0x27523b9c7a90dee 0x27343638c890cba 0x29ec192854d0a36))) (q (q (w 0xe8c1a280e9151a 0x22d437b86490df6 0x251463389871252 0x1bec1d1834519fe) (w 0x25146338987116a 0x261c283894519d2 0x311c1a387730e4a 0x21ea3b9c7a918ce)) (q (w 0x22a422f85291aee 0x152c36482ef05da 0x295c454487b8b46 0x21ec36482ef05da) (w 0x33ec454487b8b46 0x21ec36482ef05da 0x2494458864901e2 0x272c5aa89d30b46))))) (q (q (q (q (w 0xd1c39089d90ca6 0x21ee1a28c8d0dee 0x250c52bca7b19fd 0x276432989cb10f6) (w 0x22c44928c8d0e42 0x1bdc1d1877313be 0xd1c1a287a90df6 0x4342894773988e)) (q (w 0x21ee2d586c88f53 0x2a9c6644c8d85da 0x361c0204cfb90e6 0x15c407484f507fa) (w 0x3542718ab519d2 0x2ad62a584e7019e 0x141c67d892f14d6 0x3c461c4d71868a))) (q (q (w 0x151e23b85469aff 0x35fc4a183451569 0x35aa55ac7731ae2 0x256c55a8985065a) (w 0x1eac16a854b1ae2 0x277a55ac77310e6 0x2a9c55a895d1992 0x24ba55ac77310e6)) (q (w 0x33ec3b94d6b9992 0xf04259857e99f7 0x33a40748cff09ea 0xd1467d888b14d6) (w 0x2a9c55a85071ad6 0x2572535c77310e6 0x14d43d44d6b9992 0x35c61ed81048f53)))) (q (q (q (w 0x26140748cff0096 0x361e458895b065a 0x35c60748d7119fd 0x15fc0b98b5b01fd) (w 0x37c27984f50966 0x35c44c283a90632 0xd1c1a28d870096 0x21cc3d987ab05aa)) (q (w 0x35fc4a188b112b6 0x29ae3b98ab514d6 0x33ec6a18d6d12a5 0x15843d582d5068a) (w 0x1dcc4398a6b0aca 0x1dcc4398aa71ad6 0x35d419c8d6c956b 0x256c4ef89c11ade))) (q (q (w 0x29ac2b08565156a 0x21cc3d582d5068a 0xbbc3644a6b8ee6 0x2a9c6648d2e956b) (w 0x341c4da4cc990e6 0x1dcc5358cc919f7 0x29ae25d844c8ee7 0x17b426983990011)) (q (w 0x1dca004c4d30732 0x34a41cc479b8f36 0x1e6c64b439987f6 0x1e6e19d8c9687f7) (w 0x34ac664c3a319fd 0xfee3cd83fa9a0f 0x34e2513c291144d 0x264ad80091946))))))) (q (q (q (q (q (q (w 0xd3437c8a270df5 0x217c3dd8a69069e 0x26d4582853f171e 0xdcc16a80090732) (w 0x14b46a0400992b6 0xcb419c89851286 0xfec4ad87730012 0x21943d58d508733)) (q (w 0x1bdc1d18399171e 0x250c1b982d50df6 0xcb419c87a7130a 0xfec4ad87730012) (w 0x289e16a8d548733 0x14b41b988730f56 0xe644388a83171e 0xe661fd877312b6))) (q (q (w 0xd141cc8d071381 0x261419c89431162 0x256c3b98009065a 0x261fd8cfb07f6) (w 0x148a1ccc71f130d 0x1dce46283fb9a8e 0xbb441a88b188be 0x27342d186c905de)) (q (w 0x261c5aa865313aa 0x1924391871f13b6 0x117c41a48c58dee 0x1b2442582ef05da) (w 0x194c4ea89cd0b46 0x1a439189db16aa 0x15342a588b5130e 0x192446285490362)))) (q (q (q (w 0x35dc29248c58dee 0xff420d4b0589ce 0x153401584e91947 0x13c40758b050a92) (w 0x3c438f898709e6 0xd144628561160b 0x33a44a24d078752 0x158438f89871a53)) (q (w 0xea41a28d07118a 0x194c53d89cc918b 0x24a445a83a3068a 0x341e4a283a9130e) (w 0x3134697c547198d 0x313666f82d514aa 0xc0448481b91711 0x282c1ef861506da))) (q (q (w 0x163c3b882af0306 0x32745a78cc70d4a 0x185666f82d514aa 0x313430a83711a31) (w 0x142c2698d211a0e 0x23bc1d583ad0746 0x2c146944615924e 0x1c8c4ed86150ac2)) (q (w 0x1eac1d48d8b130e 0x2f1443887bd10e6 0x231443b881110ea 0x342a30ac3470012) (w 0x2ec52ac2d506de 0x134c2968d2f09ce 0x35943b84b058a16 0x22cc49388ef169e))))) (q (q (q (q (w 0x189434f4b4f8672 0x2c145a74b898566 0x2e24459892711de 0x163c25f89a8960b) (w 0xdc4182813f026e 0x18740e182d5160a 0x251439189db1a0e 0x185419c871f130e)) (q (w 0x21dc3d58bc51022 0xeac462887310ea 0x241a383ad0752 0xd1c38f80088c2b) (w 0x8f40508352918b 0x2e3418185990e5a 0x19344f887970386 0x337c39189db0cb6))) (q (q (w 0xcb45e88d330f7a 0x34844a28ce9130e 0x1be454f85610ad6 0x249c47782d50df6) (w 0x60c5b14b059166 0x138a5a7c4bf0b1e 0x2d3c454852d11ae 0x12c4d482ef05da)) (q (w 0x27544e685a30d92 0x22d4324864d0ca6 0x2a72626c61d13b6 0x2d3c34e854706e2) (w 0x2e2402589a9097e 0x134c16a861d189a 0x1ef445989270a16 0x2d6c081454793b6)))) (q (q (q (w 0xcb418c80df0096 0x34844a28547130e 0x1ecc5e288110e46 0x21c443a88770f56) (w 0x18544628b0510e6 0x151e00482d5068e 0x1d7c2c785310e61 0xdc407f80c90306)) (q (w 0xc0c48480bb013e 0x282a04fc0df05aa 0x3fe19c89ef19be 0x319c37d8cc9130d) (w 0x25142b288b5068a 0x151c46289c31a42 0xc6469881028c2b 0x337c181809f0176))) (q (q (w 0x2514459892705aa 0x261c1d4832d0386 0x12c4d484bf1ae2 0x21dc3d587b31022) (w 0x34844a2861510e6 0xd1c1a2872313b6 0x159445a800909a6 0x27e2a388c51386)) (q (w 0x26a22a3c7df0851 0x1f7e4db861589f6 0x241a3809f0e3e 0x27c38f895c813f) (w 0x269204fc009068e 0xce446888b58a0a 0x27c1a388c58e46 0x14b42734a9d8012)))))) (q (q (q (q (q (w 0x197443789d0960b 0x29ec19289c90d8e 0x25046748a8d01d2 0xd1449088ad1306) (w 0x192437d83a318ce 0x2a344424b4f8dee 0xdcc57648859122 0x2ec52a8a0a95db)) (q (w 0x14b42a084e7110a 0x12fc2844b5b97e6 0x36245ad8b898b1e 0x31363a887ff09a6) (w 0x32761a881b90479 0xb5409b812f060a 0x150c5c48cc980aa 0x1d443cb87ff189a))) (q (q (w 0xe8c26983731ac6 0x245a626c3ab075a 0x313447b890314f6 0x21a43d587bb1022) (w 0x2fcc576886510be 0x2d5432c865316d2 0x1c8c3658345169e 0x319c37d83a30dee)) (q (w 0x194c53d88de969f 0x22f446188e7119e 0x1bdc1d18b4f10fa 0x1c8c1a286fb18ce) (w 0x2e3c2968a2690fb 0x21cc43887ab1506 0x27c1b98a9d10fa 0x239243ec009068e)))) (q (q (q (w 0x2e3a45ec8711506 0x33fc4c14a278a66 0x26fc69583a30752 0x1c8c1a288ad1282) (w 0x2404f887d118a 0x244c66748ad868e 0x15042998629113e 0xd145c78c5b1092)) (q (w 0x24ec67f897c9093 0xe8c1a285331142 0x24c047858e9143 0x2e246648d8892fb) (w 0x1d2c6b188010f2e 0x2044450897d1003 0x217c43487ab0f76 0xdcc365884910ca))) (q (q (w 0x21f41a388c509a6 0x2d546338009013e 0x196437d83ab075a 0xe8c6c788ad0dee) (w 0x23141a286fb18ce 0xd1c004809f10fa 0x27c43e88ad117a 0x2f40dc84429093)) (q (w 0x1eb45e286a290fb 0x3fc450c2b30c52 0x250207fcd63199e 0x22845ad48ad9ad2) (w 0x1bd42b48d63199e 0x150c2a085611b02 0x2fcc29688850b06 0xc12442c3a90746))))) (q (q (q (q (w 0x24da450c023004a 0x158434e84bf1b06 0x2e3c4338bc50c42 0x1bd44568d7d110a) (w 0x1dda442c5610752 0x22b4674832d1aba 0xb54455891f1282 0x8f23bbc5650ac2)) (q (w 0x22f600580a114aa 0x4c411e81b90609 0x1dac45e811500aa 0x193403b874b0f3a) (w 0xd3c1a686f90cb6 0x217c3d587bb14d2 0x35f42c08b8f10ca 0x15841b982d51b02))) (q (q (w 0x22f62b4856b0aca 0x2840708a8702c1 0x1eec1808319069e 0x219442f87ab0f66) (w 0x22f41968d610bda 0xb5446288850eee 0x15ac2b2872306e6 0x2404f83471092)) (q (w 0x109c3018ad68eef 0x34b464e46038cce 0x21c43d587bd1496 0x19643ce86f710e6) (w 0x184c3148ccf0e9a 0x226c48788d91366 0x1b7c2a0853f0a66 0x313c1d58373171e)))) (q (q (q (w 0xce468b82d50672 0x1b7c29f8c189093 0x22f61b98885971e 0x14fc66786591365) (w 0x14fc4be48c58a82 0x150c462497d921e 0x194c53d89ae918b 0x26cc49c89ad14f7)) (q (w 0xd14488889d12f6 0x1bdc543c3a90746 0x62c24b858e953b 0x1b1439687711ac6) (w 0x70c18280c109aa 0xdcc3d588a1075a 0x2a7467886f705aa 0x21943d588a1118a))) (q (q (w 0x29a437b82d506e6 0x21a4408897d10be 0x29ec49c4497917a 0x244444e897b1366) (w 0xe8c1a2853f1882 0x19644d247718752 0x8cc0f5820e918b 0x13041a886530566)) (q (w 0x1e242c78115008a 0x36243b387f30e86 0x23146b187330eaa 0x1dc454380c109f6) (w 0x15402c81bf14aa 0xeb41b982d5092e 0x1eac3c783ab0752 0x29a437b87bb10ca)))))))) (q (q (q (q (q (q (q (w 0x21a4408897d10be 0x1374693420f917a 0x239c31081c3060a 0x1eac39b820f11b2) (w 0x22f416a837310ca 0x2d5432c8800841f 0x1eac1d583ad1366 0x131c65742338dee)) (q (w 0xeac1d686cb0466 0x228443488110f76 0x1bdc16a88650f56 0x2352119c85f14d2) (w 0x14cc11988d909f6 0x21a4408897d041e 0x83e1b98849117a 0x160c44d80ff1365))) (q (q (w 0x1bd42b485410a7e 0x3fe16a8339189e 0x292c1808cdf10f9 0x1eac41687bb1142) (w 0x2e3c432886710be 0x313c2b2837301fe 0x243a07fc2d50672 0x2b2c180423389fe)) (q (w 0x14fc0628b8f092f 0xce411980ff11b2 0x1efa062c37305aa 0x135436240ff8a7e) (w 0x219c41684430342 0xd4443287ab1142 0x1d9c2b280c1022a 0xeb406385691ac6)))) (q (q (q (w 0x2e3c42f87bb06e6 0x161c351444385aa 0x354c22186290566 0x1eac4338bc50dea) (w 0xb541b98b8f10ca 0x35f41d48561115a 0x31407f87bf1b02 0xea4391820f0ac2)) (q (w 0x3fe19c8b24818b 0x1d346a5879d17a5 0x26cc0dc85410c26 0x2e3c36f834f069a) (w 0x228407f8a4b19be 0x21c43d58a830f7a 0xb54627837310e6 0x356a107c3390466))) (q (q (w 0x313c695889b11b2 0x8ce19c823305aa 0x14fc07f8acb171d 0xb5410786fb0466) (w 0x2212107cd2b06e6 0xdcc37d88711506 0xcb42f68d5e8467 0x158469589ad0f7e)) (q (w 0x3342221c20f0466 0x132c26481150372 0x27c43ce876b14b6 0x1eac45080770e96) (w 0xd34148834f10ca 0xa4616a885f0f76 0xdc461831d1af5 0xcb45e844c9806a))))) (q (q (q (q (w 0x1be426482911b02 0x217c54187b314d2 0x110c29f8b8f10ca 0x8cc2b0856b0ad2) (w 0x34ac1b982d5041e 0xd1c3bb80c50e46 0x2322062c09f0012 0x1b2417782ed1162)) (q (w 0x194c4ab89550b46 0x222c37b8b550c92 0x3124438420f92b2 0x14cc4a9820f0467) (w 0xe8c36c83450a5a 0x83e4ac83a91296 0xa460628505129d 0x18840e282b50d4d))) (q (q (w 0xd044a78a4b097e 0x19643a8879f0f6e 0x1eac5e28a690dee 0x2e3c432886710be) (w 0xa44497861d041e 0xeac4a5872312b2 0x1b2c1a383ad0752 0x231c47d809f06e6)) (q (w 0x8ca107c009018a 0x2a0c3d8423386e6 0x7a44a5831d0e52 0x2d4045819505da) (w 0x37c3c485a30d92 0x1d544ab8955085e 0x193432984f109e6 0x1be42b0856b0cb6)))) (q (q (q (w 0xb5411986fb153e 0x656463888911f6 0x83c0ca872312b1 0x31404f8009068e) (w 0x27e0d085e88013 0x2784062c5031355 0x1a720d0c009032b 0x26e2107c4bd08ea)) (q (w 0x1c7c0d0423389fa 0x686004834713c6 0x163a148c3731a7d 0x2e642c743419022) (w 0x26e420989aa8887 0xc1420480bb09d2 0x219439b87ab1a4e 0x27740e186210dbe))) (q (q (w 0xdcc14889e10e46 0xb54004895f0342 0x132666581a1868e 0xffc26ac47b0835) (w 0x16f22c3c4e309bb 0x1be22f4c59f03ba 0x1c7c26445ed978e 0x1ca60d0834712e6)) (q (w 0x2b0c3108b3d1489 0x1dc631486de8e87 0x1414498477786ea 0xd14329896b14ae) (w 0x25bc4b28901111e 0x25d41d489610746 0x305437b47b78342 0x25bc4b284bf0f6e)))))) (q (q (q (q (q (w 0x1ede0d089750e52 0x33c46b8d570ee5 0x239429684e709c6 0x24c427d896715ba) (w 0x25b44b585a30a0a 0xd14324864d0ca6 0x21c454189650db2 0x2f145f0896f0df6)) (q (w 0x12fc3db86fb10ea 0x6844b7897512ca 0xbb46bc47738e52 0x150c1bb86e08f6f) (w 0x150431386dc8f7f 0x1fce3bb87bf0e8a 0x1d443f98a1110cd 0x232c44683ab0dea))) (q (q (w 0x12fc2b4856b11fe 0x196c15885ec9003 0x93432086a68563 0xc742d087f90416) (w 0x10c406f80e701c6 0x13c427982db085e 0x24c467e8ced12c2 0x25b44b585a30a0a)) (q (w 0x1be4324864d0ca6 0x2a0c3d98bc514d2 0x1fcc432886710be 0x12fc40082b10ea2) (w 0x15842b5856912ca 0x22344a4896f0ee6 0x6844ba88ff1196 0xd1c26487230e52)))) (q (q (q (w 0x84414382b68343 0x193437c4211842a 0xd1e41d869c8563 0x2cb2264c1c31a49) (w 0x196c37c45ed8826 0x1a921d5c3ab0c83 0x1df2394c0930122 0x2b545aa47739036)) (q (w 0x194c4e34801965a 0x2f02424c6f716aa 0x221639b887d8386 0x14423bfc77f10d5) (w 0x333a444c85f0f82 0x1a9a445c53b0a7a 0x223e04980910c42 0x96e0cc825b0479))) (q (q (w 0x144a450ca210601 0x15b437b48ad898e 0x22f625a8a3e9163 0x231627a84b3147d) (w 0x2b5a464c6710b9d 0x5401e48e58ada 0x1b1c642492f8026 0x25f664d8a40929f)) (q (w 0x284605e82d90601 0x288624f816b13e1 0x29062d285a71005 0x1c3a52ac17501dd) (w 0x1a7a52bc57b0d1a 0xa4c1448ac3103e 0x138a40fc6530c42 0x10244878a5b8a5a))))) (q (q (q (q (w 0x2a0c2d889f30dba 0x1ca441e883b0e6e 0x28824f9c5930c42 0x10440a0881f1416) (w 0x1b7436f86f904ce 0x29a452285b115a2 0x20ec41c87371506 0x194c2c98621107a)) (q (w 0x10e434e4a218072 0x27cc32986211442 0x10d42d844398ca6 0x21cc43a8737178a) (w 0x164c31084390dee 0x1e8415a44358ca6 0xa1c0a08a088873 0x1ca434f826708e6))) (q (q (w 0x2b0c3a186dd0dbe 0x2f1452285b115a2 0x21d439b8b6d1506 0x164c310887310e2) (w 0xfb421447438ca6 0x1b72510c49f13e7 0x16c440d88670b06 0x1a7439987e31442)) (q (w 0x5ac2c986210e52 0x10d401c86f9103e 0x194c3a186f7093e 0x1f5c26d8416903f) (w 0x1b741f6854708e6 0x20ec39b8a830b62 0x10d424f881f107a 0x1d0c37b85930c42)))) (q (q (q (w 0x160c34e44358ca6 0x1cf45b6883d09b7 0x1d0c37b84350b76 0x10d631085930ca6) (w 0x1cf62cc82d70fe9 0x34423a1c3791a89 0x1dcc2d8481f8b46 0x288623584168ee7)) (q (w 0xbfa53dc3cd06c5 0x1eac543c5b30d82 0x2ab441d4a9d8e6e 0xa340ce823a9597) (w 0xc5c0b387cc95a3 0x29243d785bd0636 0x164c5c381e1102a 0x9c41b5416785a6))) (q (q (w 0x47c294427186ca 0xe4424480688f9b 0x152c37686e9071e 0xe7c03448b99172) (w 0x18c3224b25873a 0x35c1854b3d80ca 0x2d6e0e28b4c969f 0x253a5c4c4af0a51)) (q (w 0x210c42f4b998d0a 0x2f1e310801c9783 0x1b7a441c3bd1105 0x23341804bd190ca) (w 0x2fcc27d889c919b 0x14fc5c748999132 0x165c2cc8726913b 0x2fce0bd80fc97a7))))))) (q (q (q (q (q (q (w 0x30560bf817906cd 0x70c40bc8170d99 0x313612786069893 0x313e1d78c550df1) (w 0x32160f983bf0651 0x7d464ec2c10559 0x19642b486f6995f 0x2c3e38a8b0e9993)) (q (w 0xd8a628c3ad18a1 0xe1c1b14ccb8702 0x1b3266fc3bd19a3 0x2a460f083351522) (w 0x33b639887c506f9 0x112a678c7190e11 0x1cc43e24cfd87de 0x4241b24cff86fe))) (q (q (w 0x159437d85130746 0x342e28187fa9a0f 0x44a3b8c3790ee1 0x11cc36e4d118142) (w 0x34663158d271a2f 0xec418c81690df5 0x3486331875082d3 0xdaa694c1d70ba9)) (q (w 0x7a2696c24f079e 0x127c2dd4d2f8f12 0x34ce127836a9a63 0x1b8269cc4bf0d49) (w 0xe341874d3f8a72 0xb7c26587f49a83 0x35161e187089a87 0x2a526a3c2a70405)))) (q (q (q (w 0x1aac3854d4b81d2 0x12dc3024d518e1e 0x1c4c3854d538a46 0x102c2cb85b49aab) (w 0x356e32e86f89aaf 0xf8c1ef86b10e49 0x357e21a801c9abb 0x1bea6b0c0ed0655)) (q (w 0x10cc27c4d658ade 0x35ae2ba84f29ad3 0x31326b6c6830e11 0xc0a6b7c5a30d0e) (w 0x2aaa6b8c1bd05ae 0x6ec5024aab876e 0x334c2de4a058382 0x6740f44d7583be))) (q (q (w 0x35ee2d185d49af3 0x1b32640c8991901 0x300619882d31802 0xf926bec1510325) (w 0x5443764d7f829a 0x9bc1294d81872e 0xf402084f89b07 0x5240934d879132)) (q (w 0x3636244841a9b17 0xfc42a0853f187d 0x2a0c3fa86dd18b6 0x59e1968166987f) (w 0x363e0ab814b06cd 0x1a2500c8991401 0x226450940699132 0x2c1e44c8b069427))))) (q (q (q (q (w 0x2a12539c89914e5 0x22645674a859132 0x2fee44c8bfa959f 0x2ffa62fc89918bd) (w 0x22644114bff9132 0x327e44c8c9e9047 0x102454c8991151 0x226401f40419132)) (q (w 0x20e44c8082807f 0x1fa01ec8990079 0x2264437407f9132 0x322644c8c8890df) (w 0x283a040c8990101 0x22646454a0f9132 0x2bee44c8afa9917 0x2a3265dc8991975))) (q (q (w 0x22646604a8d9132 0x347644c8d1c9983 0x2c92497c899125d 0x22644be4b259132) (w 0x226644c88b892fb 0x2cb245ccb890a49 0x16da5c4c6cd1446 0x191a6c8c027004a)) (q (w 0x17540eb8d938bb2 0x253c23f84030b9a 0xb9c45482e305ca 0x32026cac2e90b46) (w 0x1af26cbc2e705d2 0x21026ccc721059a 0x24140098011002a 0x36761e287089b37)))) (q (q (q (w 0x2cd26cfc7150d1e 0x7d42e74da18c56 0x1bb26d2c5d91b47 0x2b3a6d3ca01073e) (w 0x36a637686e90722 0x14440b181351961 0x133448a4cb18a32 0x122c0ab8068922b)) (q (w 0x168c21a897e9b57 0xf5c04386969b5b 0x16bc3fa4daf8556 0x189c1bb87449b63) (w 0x19026d9c6dd0dc2 0xe2c03446418512 0xb94184838b8712 0x36de128860a9b6b))) (q (q (w 0x351e1938d470649 0x25dc4cd8cdd1325 0x36ee4f584d49b73 0x30a26dec6110bdd) (w 0xe6c5004c29871a 0x370616686b49b7f 0x370e49484351241 0x37162da86c10605)) (q (w 0x36326e3c0d709cd 0x100420d4dc98802 0x373629f8b229b97 0x104c34e8acb0b61) (w 0x2a0c5de4dcf897e 0x37465fe853f1076 0x107a6e9c1250a51 0x14fc5de4dd58802)))))) (q (q (q (q (q (w 0x2c863108b209baf 0x1b723f8c7f10981 0x185c2d94dd98c56 0x377609283689bb7) (w 0x1e4a6efca230b69 0x10142194de18e42 0x379622f85229bc7 0x125624a84a30d39)) (q (w 0x1be26f3c6690df1 0x37ae32d8de9875e 0x32e61928cb90651 0x282a2a2c5450dc1) (w 0x1b2229dc53d0a76 0x35c4804ded85ca 0x89a480c0bb0602 0x1b540ea85db040a))) (q (q (w 0x6c1fe84f5177e 0x18427184e70836 0x26404a807b00be 0x100c219405f8362) (w 0x37be1b086c8977f 0x2c9a6f8c6250e89 0x6dc1844df38a66 0x2cbc2d9836d1beb)) (q (w 0x2eaa6fbc6170b2a 0x248631089210bae 0x1be25d5c2e30645 0x1c8c6e14df9974a) (w 0x640154dc38e3e 0x216e00c885a9bf7 0x246648c8dc30da5 0x2dcc4888b9716fd)))) (q (q (q (w 0xcb4689490d921a 0xb4c47e81c31a4e 0x3c45b18b6900be 0x138c05d802b0812) (w 0x25c04a805d09ce 0x168403081b110b6 0x248403e807b00f2 0x1b4c38f890d1252)) (q (w 0x1765b989111232 0x141c5d4405f96ea 0x17c4888097012a 0x244202fc05d124a) (w 0x249427e86cd16ca 0x1e402f85a100ba 0xc62030c07d00f6 0x41c06f8901175a))) (q (q (w 0x26404b8095020a 0x2d8c5b2890505a6 0x25c04a84fd1222 0x17c2d0805d124a) (w 0x2ac403e807b00f2 0x18442687af109e 0x1be41498c1680bf 0x17c5c940618cd2)) (q (w 0x16ca02ec05d124a 0x2c8202fc599032e 0xc6a03cc4130a7e 0x1c543c9407b85a6) (w 0x2561de870880fb 0x59a04bc6730e36 0x2ac454340998c42 0x7bc1914167955a))))) (q (q (q (q (w 0x6c61288606832f 0x242218cc1a703a1 0x21e45c245a194da 0x373202ec05d125a) (w 0x6bc0eb485b8b26 0x24061b986de91fb 0x2332482c56915ad 0x5c015490d86e6)) (q (w 0xb8c07483269223 0xbac1e683229233 0x24961d48ca89243 0x2bea494c3c30645) (w 0x17455b492d8026 0x256c0fb89ca94db 0x5400988a8950f 0x1f4255bc05d0022))) (q (q (w 0x1740098011002a 0x29062d18a4095f7 0x360a52ac0b314a9 0x12b45df4b65834e) (w 0x2dce1508d3496d3 0x29ea04fc25f013d 0xfbc510425f85d6 0x29ee3418d7a9443)) (q (w 0x323a5bac5ab1b6d 0x19f46d24b7f8b4e 0x2d162cd8b44970b 0x36f25c9c4b7190d) (w 0x228c67a4b978b2a 0x235e20088d69753 0x3122047c08f1b11 0x1bcc0044bad8676)))) (w 0x2efe17b81a08013 0x502c0251409 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,810740300426731573),(7,15089733908562725355524),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,1080970574069645424),(15,106663500726277),(20,106663500726409),(21,810733705035423890),(22,98967590600869),(23,121510263562434),(24,106663500726279),(25,1333096279584350215),(29,106663500726289),(30,106663500767378),(31,106663836401810),(32,109414427410578),(34,145140366901257),(35,92369178460297),(36,10201727113),(37,1376393),(45,15089778950057228369924),(46,145),(47,195720317820963),(48,1720571878760570927),(52,112161730035856),(59,14942214005766452543494),(60,563012082405646409),(61,11437233557519181594646),(62,140204712886453),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,873790697559441448),(71,23575750731575332442406918),(74,140754603065531),(75,140203907702971),(76,2535581006037317224051904484605958),(77,15906513102),(79,1342132618984276011),(91,837767947586076827),(98,17046683769),(100,10182981046451145187346),(109,14027440332),(110,954848893111279762),(112,1252017190694215698),(119,819742003801809042),(127,93090424327064095132295193),(161,124522753891449939326877716),(176,1270064574820999191),(179,15385070979222629425188),(180,115463853326510728799469599),(197,1297054836638056472),(201,88521290514584),(202,17047683198),(203,855784546461098147),(208,139650057699387),(209,128451984121095870547787811),(216,8781713157805590405283),(227,10773132750418941878306),(232,94569275629730),(233,98967322140834),(234,98967590576290),(235,819750800968704162),(243,10846928735012546469922),(244,10847144907794660253730),(245,10847144912193109418018),(256,1076469725167599760),(257,1035923583082487970),(258,1035927981531652258),(263,1657386792661917765),(264,752757008528485587979675664392),(281,139652204839033),(301,1342130966160039973),(303,1148521271623344298),(312,855786745484386458),(328,563016477834649641),(344,1720444884228071486),(346,1369121227842879528),(347,1369155862660497452),(348,1369155862660481064),(359,1080961229026328744),(396,94569476980901),(416,1932095923363119136),(419,1873559574775955536),(453,918838240383246480),(460,1157562005646704694),(469,1720444884227678255),(505,1878046129221296178),(509,120960977551519),(523,11953868503918762827842),(525,13691822274),(526,14228693186),(527,116561924366530),(528,14228750533),(532,1468216364308684866),(537,126457663250626),(538,69827377897575),(540,1765437995051483176),(545,1715923141249335328),(556,8338914723447854104771),(564,139654620758101),(568,116560783286356),(578,1071983720075485350),(586,1657386792527847503),(587,14056689230934203318292),(595,14027423943),(597,9445818463007429746864),(608,12396716465226540220488),(609,16107839694),(610,819753549076562071),(612,1333096279584350225),(616,14757800629119163580434),(618,13624713410),(621,13577312605488510918749),(622,1663173),(669,118781573882040539880226820),(674,1711436583582269469),(675,1765453939715137602),(707,14765695179),(720,13171245517045613633572),(756,1612349146650714147),(758,1603343596932210761),(763,7343049350197241128486661276581930),(767,16712081639),(769,4685936919366223913033),(778,16912449621),(782,12282175583),(783,517250301749835605489713145393023891324932),(799,138554573168874),(800,1720444884227596335),(866,231453774987314),(872,140754200354985),(875,140754200436905),(915,14351864145614343290884),(916,202317723713553),(917,14499438098204019703812),(918,1769969080590188548),(919,14647012050793696116740),(920,14794631044877875544068),(921,15089787958356128956422),(922,4612194985665668808784),(923,3449189),(924,19932323896),(925,3547433),(926,229253677752355),(929,208915598319661),(930,14315015698961427202052),(931,1153025970829238427),(932,14610163604140780027908),(933,14794640053176776130566),(934,14942204997467551956996),(935,130869614444426742494085140),(936,14351918195407746891782),(937,3416427),(938,14610172612439680614406),(939,124825206662251983023669283),(940,130869835760325128897200163),(941,1085471976418779296),(942,3252501),(945,3456766604104390090580079209756419800803966982),(946,3186971),(947,3219739),(950,127243058301481241373081635),(951,126034132481866612198375459),(952,1711436585461260333),(953,486442641329258546),(954,3318049),(955,1711436585461309485),(956,15052948534298516406290),(957,14351972259497553444882),(958,233103042428978),(959,3121467),(960,3219749),(961,3252517),(962,3186983),(964,3252519),(967,3449129),(968,139100369076372),(969,140754468700341),(970,3186987),(971,3219755),(973,92367097372725),(979,1116958684661334040),(980,12765570287405265018909),(981,3449141),(983,3383607),(985,3449143),(986,563012082405703716),(987,104465886994595),(989,3383611),(990,3416379),(991,208915598368797),(992,3383643),(996,3187007),(998,990912328102273181),(1000,1035934577795940454),(1001,3416411),(1003,3219781),(1004,3252549),(1005,4612194985665668710460),(1007,16913170556),(1008,3252551),(1010,3187019),(1011,3219787),(1013,3318091),(1016,14462751801482010001480),(1017,117279824591127128993562628),(1018,229254751731762),(1019,873787398353469464),(1020,873797294629208116),(1021,106663500726344),(1022,3449173),(1024,572019282264440900),(1025,1053948976305422442),(1026,1144020968852832382),(1028,93095405637018588191014948),(1029,1116999371088609400),(1032,3514721),(1033,140204712902839),(1035,544994935116857380),(1036,1153024870512304281),(1037,3481957),(1039,1085496718383702214),(1041,1139543209426682000),(1042,15168135351),(1043,3383659),(1044,8744815157811736830106),(1046,3481963),(1048,3187055),(1050,1135013769598091388),(1055,1153060609002922172),(1056,873798394140835894),(1057,227055728476210),(1058,954869784503271508),(1059,1603350193733214249),(1060,14094366441079263076446),(1061,1071985919098699949),(1064,563016481458847800),(1065,8670987648569087393987),(1069,563009333962121289),(1070,1058468522677149899),(1072,16711999657),(1073,815249400364548244),(1078,4686036006805235810396),(1079,71939757254721205549359317),(1084,2089209),(1085,15772041379),(1086,1603343596931948585),(1088,130306423758996),(1089,140204444467387),(1090,1896077572711030825),(1091,9298240007366606422164),(1092,14056842373115293614154),(1093,172884213469760300553041749172905796747268),(1095,202318529044497),(1097,11363757331797856657449),(1100,9445872496855834206352),(1102,1711436583582261301),(1104,13909115278344526905364),(1106,76171182144862937689981130),(1108,8781690634857503539346),(1110,12765570287955625025562),(1112,1720444884026613839),(1114,16107044889),(1116,120960977592474),(1118,131407076188357),(1119,923340188796805266),(1120,1153061708111864030),(1122,126458804084886),(1124,8892389116999288766630),(1126,37782916629923850497703956),(1128,4612194957624632320041),(1131,76171182144862936817508547),(1133,8781713157805590323373),(1136,1080993118420090992),(1138,1720444883556851791),(1140,104465887019155),(1142,15168086163),(1144,14295793821),(1146,9298140914980060954780),(1148,1148557009912447198),(1150,819753550150434983),(1152,1711436585125765173),(1154,210015244574799),(1156,11363464597822077575204),(1158,37782916625420250870333460),(1160,810737553594581141),(1162,14647124667723489001476),(1164,100617462005913),(1166,2040049),(1168,140200283398310),(1170,11437553315291949621286),(1172,140200014921894),(1174,927837191958413456),(1175,7600842271575050961040),(1191,71939757146614470708412578),(1214,7859231813640249557136),(1266,117111143178393),(1267,815249400431665300),(1268,13289054361),(1269,1071986469458452675),(1270,3121509),(1271,11363460092572981239833),(1272,14462598659850004201478),(1273,1468216364308684869),(1274,1582191371073917402547305542893572),(1275,2089281327771555914135819929124868),(1276,1720444884026351671),(1277,104466155479194),(1278,1148538865957069002),(1279,1148547112361484495),(1280,1139541013624488080),(1281,2761035),(1282,188186834760201105790816354310),(1283,1062978719374139562),(1284,188181697009966716149051817988),(1285,14499483139698522718212),(1286,1582216129875072045039775274549252),(1287,589330491430527478378198753424),(1288,11363464596172608577555),(1289,1139532216457855120),(1290,15772475570),(1291,93695551328666912121307177),(1292,999920078253678739),(1293,66499000599488435621978266),(1294,140203705983135),(1295,3481959),(1296,1459212463790161989),(1297,3088741),(1298,1148557009375445199),(1299,1711436583984914485),(1300,1067474072664383642),(1301,140203706269883),(1302,1148554810352320734),(1303,1342104578082299938),(1304,14056914439506498437162),(1305,1630371791967707210),(1306,1085496718316355754),(1307,1630365194897940522),(1308,1071985917487964323),(1309,9408915964909761839248),(1310,2711877),(1311,126457663250629),(1312,127008827916394),(1313,8670825501939333480621),(1314,195720318345252),(1315,1603335349118509092),(1316,3383655),(1317,11363757331797856657444),(1318,140754468831413),(1319,140204713017525),(1320,38387453335714659312222246),(1321,195718640336932),(1322,100065961246871),(1323,140203236384958),(1324,140204713017564),(1325,14295793757),(1326,3088681),(1327,195719982514212),(1328,13208364209366475857993),(1329,208915598630972),(1330,3088753),(1331,3088743),(1332,3383679),(1333,99740549559793661095010370),(1334,113262516822174),(1335,2072825),(1336,4464364296557258113044),(1337,139101912670352),(1338,1058467972921188506),(1339,1044962122310926447),(1340,1153054008375845024),(1341,1148547113099509926),(1342,104465887043734),(1343,210015244476478),(1344,4058747612061388652585),(1345,3416445),(1346,139104395894928),(1347,9150409311109021220904),(1348,120960574922947),(1349,129207314800794),(1350,990909028762050713),(1351,3481897),(1352,4464607518428148195369),(1353,1724940787072729136),(1354,12550856854),(1355,1153054008510062752),(1356,945882304302586260768028016670),(1357,1603350194404778020),(1358,15532644931812305838116),(1359,210015244378174),(1360,25569468472),(1361,544992184458739750),(1362,25703686200),(1363,3449209),(1364,204805),(1365,127006143865001),(1366,3416421),(1367,572023680512278584),(1368,3416373),(1369,210015244394575),(1370,15168102547),(1371,8781690634858308944030),(1372,194072326029406),(1373,1153061707843354831),(1374,140754603008207),(1375,2924841),(1376,8781695141208057634985),(1377,1612358493171146790),(1378,196819494158374),(1379,196819964190790),(1380,1612358493171146822),(1381,3023205),(1382,140200014946454),(1383,1139543212781961360),(1384,1342104577746755623),(1385,37782326334113491792052260),(1386,3137893),(1387,1720444883556876367),(1388,8080529691030267969683),(1389,11363446581224343371796),(1390,208915598811228),(1391,139104932954299),(1392,98959737905157),(1393,23892639749),(1394,71939794188723605458084010),(1395,94905288805022433649508378),(1396,12550840484),(1397,855787295038840992),(1398,1711436585461309493),(1399,193137688850243785514731831302),(1400,495455339551440964),(1401,3137917),(1402,210564866211932),(1403,27918278712),(1404,1085495069049110735),(1405,1035941175671111782),(1406,1044930232648499336),(1407,12080586804),(1408,210022760964190),(1409,140754602934455),(1410,14295400541),(1411,139104395944080),(1412,140754468700317),(1413,77380144830941916288123055),(1414,1085495069048692899),(1415,1148557008100188304),(1416,1040435979809480854),(1417,8560329682332281020552),(1418,824258248819630228),(1419,38388006954229444257472567),(1420,1135026967160651972),(1421,14228742341),(1422,470968576149796767899684002923542193684484),(1423,2271904730338006148787891343589382),(1424,563012082405703748),(1425,4612172461069388390473),(1426,1139522868595826832),(1427,208915598762076),(1428,11437260579666835972118),(1429,1603343596932317252),(1430,195720653922372),(1431,208915598762044),(1432,108208232837426736717086790),(1433,208915598770261),(1434,1603340847549096009),(1435,1612358492768493606),(1436,1657386792527667248),(1437,1657386792662171721),(1438,138554371817629),(1439,196271215042620),(1440,231454446207012),(1441,209464213651492),(1442,1612358492768493638),(1443,210563725279268),(1444,1053968769662468258),(1445,128656686538949),(1446,195720318378020),(1447,959370086871089305),(1448,8781690634857772146851),(1449,1139532766214004938),(1450,1720444884228071518),(1451,1612420071593664610),(1452,11946778787),(1453,1603340848152879149),(1454,208919893876828),(1455,1612349146650828835),(1456,32644797429120939409686569),(1457,100616052613256),(1458,102266259726501),(1459,1071986469458731210),(1460,15436701895),(1461,242661940067096226279310377001),(1462,3449191),(1463,3137895),(1464,13208364209366475661353),(1465,102266125508775),(1466,1062978718233223331),(1467,195728975347780),(1468,66499000662538279307149458),(1469,197370860912734),(1470,72241988714110318246510746),(1471,1071983718196175011),(1472,15705358435),(1473,9150512897751291920504),(1474,1085494518957334697),(1475,1603340847884443689),(1476,544997684500004920),(1477,7859159751647963676819),(1478,126038375449184045097173028),(1479,1711436584052023349),(1480,855787295844262058),(1481,8670987650768714547362),(1482,1612350796187099206),(1483,1630365194897940554),(1484,581901641568073349944506171554),(1485,71335294326897291684176051),(1486,563016480049299512),(1487,563016481123303480),(1488,209465488818270),(1489,4686036005156035477596),(1490,210564866080828),(1491,15168004259),(1492,569483248557709473859642834972),(1493,104465887043750),(1494,544994935116832809),(1495,855787295844245658),(1496,5152326321881675633144491138433198),(1497,10805797016),(1498,3137905),(1499,38387564232380472663433271),(1500,3121511),(1501,70730351788226115544768659),(1502,1711436585461702748),(1503,139649251500085),(1504,209463542431794),(1505,959370086871089299),(1506,3481969),(1507,8855310942778535420013),(1508,572019282264440905),(1509,15503966403),(1510,140754602614943),(1511,4685981961960171487302),(1512,230905831325756),(1513,1751954682080706564),(1514,1612410719772139618),(1515,8338766090915047293074),(1516,210019539738734),(1517,140204444598494),(1518,71032767638504118662086810),(1519,140754468700347),(1520,1657393389933281360),(1521,851249057170686008),(1522,15168102581),(1523,102266795630643),(1524,14899732639),(1525,140754602934431),(1526,17181958303),(1527,12482945082),(1528,14228602938),(1529,7047376899518871273608),(1530,1153061708514156719),(1531,846776247292067988),(1532,100617260621977),(1533,7822234736652945916050),(1534,13577366650333239763017),(1535,1139532216055201936),(1536,544968543952085028),(1537,1564831),(1538,1071986469458256035),(1539,1896074272699867186),(1540,131957302050973),(1541,1071984270166769859),(1542,11585127268431583174682),(1543,1040435979809603753),(1544,881511234947454604767563907076),(1545,3121521),(1546,1004406083547381919),(1547,196819964190758),(1548,1080980467190964308),(1549,8670987641972017627331),(1550,14021182889409192509548),(1551,140203706245310),(1552,563016481458839608),(1553,86321931649160),(1554,1622111),(1555,13208364209366475890755),(1556,1139515171880214698),(1557,8670825501939333480611),(1558,1720444883825385566),(1559,1720444883825385563),(1560,7010609527555859259557),(1561,210564866211900),(1562,208915598770267),(1563,1053958868621434964),(1564,2031768),(1565,15772180658),(1566,8670825501939333480623),(1567,567611759402302391572713949965457681416196),(1568,119860995530845),(1569,14228070484),(1570,1711436585461702716),(1571,2031828),(1573,1657393389932978224),(1574,8781713157805590405295),(1575,115463853326510728799469615),(1576,210015244214303),(1577,210015244181535),(1578,11437481256048577101871),(1579,1062978720179642575),(1580,1711436584051974173),(1581,208915598319645),(1582,8781713157805590569165),(1583,1085497818096042128),(1584,15772065955),(1585,9372026984762298851546),(1586,17046896766),(1587,1720444882952609847),(1588,131957099831405),(1589,195720318378052),(1590,107603031895715890569510980),(1591,1603350194002083908),(1592,13135135749246232125508),(1593,13135225823437870047300),(1594,1004404981955256466),(1595,109411956125732189210689610),(1596,115461271264294843655634998),(1597,115461271264294843655635003),(1598,1144042956669296749),(1599,1053962167961600093),(1600,13020446866),(1601,1017936125225369795),(1602,100617059377302),(1604,72846562340430664325890192),(1605,596759038692807993911825105040),(1606,15772082339),(1608,122606352302232),(1609,1144034160576274525),(1610,89464975092337560468619289),(1611,11275280424),(1612,1053942376752324662),(1613,117110136520861),(1614,8781505959233624285350),(1615,124805442617490),(1616,1148540513613627536),(1617,13691838661),(1618,117111075815572),(1619,8781713157803979694253),(1620,11437260581316170539046),(1621,819754099503210553),(1622,1693453527530406009),(1623,8781690615065019236521),(1624,3858156880637391879129872562009310750438457350),(1625,229255087276082),(1626,188180185373013794954013704196),(1627,38387010757986372278476850),(1628,8486358058452586397846),(1629,1153060608600137872),(1630,1878054926186668085),(1631,202317723713613),(1632,1153060608600088720),(1633,1703910586891928834940339568640004),(1634,123875410563966681466545386598760192196612),(1635,500914421684394344904658361086213282119684),(1636,210015244656719),(1637,855786745685754026),(1638,124807321936022),(1639,21103076649220553042591711637287256068),(1640,1139515171880190122),(1641,10920972421984172711972),(1642,11437553315291949621270),(1643,12212086874558538317828),(1644,131957099675729),(1645,15121652085187000624538223610226065412),(1646,13208440772759499759657),(1647,1148557005751206058),(1648,104465887019161),(1649,4686017989107923009592),(1650,1878054926790713394),(1651,1878059874593038386),(1652,14899667097),(1653,139648178307145),(1654,188185324230183448801647394820),(1655,126038375449184045097173033),(1656,140204444598462),(1657,9445818464107209818285),(1659,13577375657532561645641),(1660,14027440331),(1661,16644735096),(1662,12175256455500821782597),(1663,307032101584110996091390001156),(1664,14093884491596361588791),(1665,1153060607122931818),(1666,16912679036),(1667,7748737179928536990979777603788882),(1668,10201243672),(1669,106663500726393),(1670,12175328514744127152194),(1671,12080291892),(1672,10404224882845128286229),(1674,14093884491596093153335),(1675,1711436585125912645),(1676,14021128846211247677481),(1677,128657827389637),(1678,9445872505650249171088),(1679,136355146301539),(1680,963155738054457713162245505030),(1681,614080526323379183558149144696),(1682,1333096278779002897),(1683,1603340845535633449),(1684,589329282504743889796995547298),(1685,4686035994707587719221),(1686,9408897926320587399322),(1687,14647174186978827886626),(1688,13208364209366475989071),(1689,8670825501388973662362),(1691,8855491096657959706676),(1692,1657386792661884976),(1693,197368914526258),(1694,90069069184355891866329122),(1695,1711436583985127484),(1696,9334894773945100435604),(1697,1878054926387961875),(1698,140754603065527),(1699,8486326530506013032598),(1700,1801489334609272867),(1701,12550856857),(1702,196271215050812),(1703,9150620958301275152491),(1704,1148550411768807614),(1705,71335294344912241560248522),(1706,1148557009375445182),(1707,195717969240100),(1708,208915598368813),(1709,1720444883825385534),(1710,76776087821562915652599968),(1711,72542707243241762295095399),(1712,855784546461073567),(1713,118479416146543790858043398),(1714,1720444882751307807),(1715,116560447348790),(1716,1035949973911912598),(1717,14698143894),(1718,1153061708111863998),(1719,1062978720179380399),(1720,1387139475112747028),(1721,111232391533909935412068392),(1722,886454532439454422123831173156),(1723,98966449619093),(1724,10847144907794861588519),(1726,121506840690840),(1727,9445588753034396278933),(1728,1153060604975784093),(1730,8781690634857772146863),(1731,122058811130002),(1733,851282594758877330),(1734,15906414786),(1735,995399983804268701),(1736,23891640325),(1737,76171071441878296795906217),(1738,5111756551216446610158013136617644),(1739,13020602547),(1740,9335137998565172445353),(1741,927841590474686518),(1742,140754603065519),(1743,140204712976559),(1744,1603350193397932105),(1745,8781695141208057569449),(1747,77380587575319883282817168),(1748,9445872508950931792016),(1749,1067474620406661264),(1750,71032767543893887709749302),(1751,76775645059173299799933110),(1752,1878060973500547109),(1753,7870515798429806254981881165643780),(1754,918837140468826256),(1756,886441843551791801869598670889),(1757,1071986469458501829),(1759,1139541013624758416),(1760,9445818464107210014889),(1762,107605761446326966176481300),(1763,120960574726297),(1764,15906660549),(1765,15235383493),(1767,4169459615997574684745),(1768,4612194984016065765449),(1769,990912328102273171),(1770,124808798503109),(1771,1711436585461702741),(1772,208915598639181),(1773,1603350194002083876),(1774,8080520683831013228691),(1775,207264519061540),(1776,139104395952309),(1777,126459072594119),(1778,1058467972988494019),(1779,1720444883556614191),(1780,1720444884026318895),(1781,1720444884227645487),(1782,15168135349),(1783,124257364697243),(1784,117269973957713831009583108),(1785,208915598762075),(1786,103366241173541),(1787,14021128877004351840363),(1788,4686036005154961473596),(1789,878300893853974677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474881,get4 s2474881 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474881 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c8a624c6f30341 0x1942ad4b238b26 0x22434945578aae 0x51c034455b8d22) (w 0xbbc474469180ba 0x23a630d8b5a8d27 0x225adc5e718e1 0x81c624400985ee)) (q (w 0x31c662086dc9893 0x366c01f803d0655 0x15f465080130022 0x1744964c8780ba) (w 0x802647c2a9125b 0x18146344cf582f6 0x4441a4d138c1e 0x34d602e8013002a))) (q (q (w 0x1c1a6bdc68b0e11 0x35ea6c1c57b0d12 0x5f46474d8987a6 0x36960f983229b37) (w 0x157a5cacd3b1729 0x14ac291814b090e 0x13ec4d04d3b9636 0x36f62c985b09b6f)) (q (w 0x370e02e8011125d 0x26526e6c0b3024d 0x18c2af4dfd8c42 0x148c0a581269bff) (w 0x70c4a64e018a56 0x2f065e086dc9c07 0x2582702c47d08c5 0x31ba703c96305b6)))) (q (q (q (w 0x127458f4c6f8b2a 0x1bec37b8511052e 0x28ca704ca690f82 0x2e845934e0b8882) (w 0x1fd443886fe9c1b 0x17c2708c3a91c1f 0x2a40894e138462 0x385621a896e8153)) (q (w 0xc7270bc1a112c5 0x27e270cc3a905b6 0x129467c4e1b90e2 0x33e60bd80b8894b) (w 0x1c1a70ec1d9182d 0x594688467f8cfe 0x1a72688c5170a22 0xcdc4b04e1f8976))) (q (q (w 0x388621a8972866f 0xda2711c65d12d9 0x15ac4f84e25823e 0x36840a082671416) (w 0x185c59386650b66 0x3732713c595165e 0x1a3c3874dcd82ea 0x38ae075832a9c53)) (q (w 0x38b600d845b04a9 0x38be256840308c1 0x3882718c7230dad 0x38c44b786d30e3e) (w 0x21844b5887912ea 0x17438f8cba9c43 0x1746d386e89977 0x38ce15182529b4f))))) (q (q (q (q (w 0x38d630286090b56 0x182c30282a504a5 0x38e62a485289c6f 0x1bf471dcb6f182d) (w 0x38f615481d68dfb 0x373271fc0ad01dd 0x33d42e74e418296 0x33d602e83270ba2)) (q (w 0x390e02e8a010c0d 0xc425fbc0d317ed 0x2d3a722c27f04fa 0xe2a723c05d12fa) (w 0x323c195438b80ba 0x32844054e498e12 0x1742be857b0026 0x2c8e30b8b229c97))) (q (q (w 0x392c2be857b0021 0x15e45c14e4b80ba 0x348a5c1c05d0aee 0x752691c05d002a) (w 0x16546ed41d584f6 0x35c0a884e69bb7 0x15342a480689c9b 0x1042e94e4f80ba)) (q (w 0x24b400880150026 0x9ac17f45d380ba 0x33b2728c1c5148a 0x1745004e5384d6) (w 0x1a602e80689403 0x122100c05d0401 0x174023404980ba 0x28ee02e8a3a808f)))) (q (q (q (w 0x2c1a509c05d1425 0x1745394b0780ba 0x2a1602e8a8494e7 0x317a567c05d159d) (w 0x1745ff4c5f80ba 0x208e02e882297ff 0x52650c05d1941 0x174008401580ba)) (q (w 0x4e02e80128023 0x283a644c05d1911 0x1746454a0f80ba 0x330602e8cc09917) (w 0x24ba68ec05d1a39 0x174592492f80ba 0x25f602e897c964b 0x2c3a44cc05d1131))) (q (q (w 0x1746d44b0f80ba 0x36d602e8db49b53 0x36fa6d5c05d1b55 0xd7c719405d80ba) (w 0x38ce12283629b7f 0x2c7e37c8a9f163d 0x28c272ac3b70645 0x28c62ca8b2f0c2e)) (q (w 0x283272bc0bb09d9 0xe3c0344e59888a 0xe0c0344e5b8722 0x5dc0944385870a) (w 0x1a3c3844e5d86d2 0x398612680129cbf 0x30d2731caa114c5 0x14ec6d94e658c42)))))) (q (q (q (q (q (w 0x2a7c2b7875113e2 0x213c54187770df6 0x14ee4268a690756 0x1ddc44587511b65) (w 0x19644584777875a 0x29a41d5853b0eee 0x14ee427884d1506 0x1dde42f8a6914fd)) (q (w 0x1d4c36283490be1 0x2c921a4c87310e2 0x18ee37686e90c76 0x2cda445c71f1981) (w 0x2c92458c65d16f6 0x2dee37586e90aa6 0x1a2521c38f1485 0x1494291811f08ae))) (q (q (w 0x54c24480689b67 0x1a2733c4e709c6 0xa02734c3950726 0xc9a735c6b10d5a) (w 0x34c1854e6d83ee 0x36662ec8d989cdf 0x94a690c6651a41 0x6ce30486050366)) (q (w 0xbc4167863104a9 0x52c6c783650532 0xf84245827900d2 0x2ae42c742538e3e) (w 0x2ae61e6870e8c63 0x370a738cca109f1 0xb3a739c68d0d1e 0x2a0c61a427584ea)))) (q (q (q (w 0x37403181d09ceb 0x169401e4bfb97f6 0x170c27c4e778b4e 0x39b273cc5d3156e) (w 0x1a342424e7b85c6 0x39f60fe85a70026 0x10bc21880110081 0x3a061718c0e9cff)) (q (w 0x38da741ce1306c5 0x1e0c3a44e8588be 0x19ec33e8dc28f07 0x1a1c3428dc29d0f) (w 0xefc6e183269d13 0x3a2e1e08a6d05c6 0x2012746c0eb09f1 0x39da747c011002a))) (q (q (w 0xedc1b24e9181d6 0x3a5621785d49d27 0x3a5e07683c10655 0x358274ccc8f0ba1) (w 0x3a5401e4d6187aa 0x38ac7398e9b9cee 0x39ca74ecd610656 0x10bc0204e7381da)) (q (w 0x3a8622f86049d3f 0x39c2751c0e50651 0xca2738c0150856 0x3a46748ca103e6) (w 0x13a4478802a9d4b 0x3a9e02482268057 0xd3a754c0e90651 0x3aae1b989010efe))))) (q (q (q (q (w 0xf54739820109ed 0x39e2756c70b0e0e 0xc842ea4eaf925e 0x3abc04185a51ce2) (w 0xf543818e7d1cfe 0x3a7c27c432187a6 0xc843878e731622 0x1c3c2e58e2a8643)) (q (w 0x39fa381ce8d05de 0x3a3438183d307aa 0xc847564703802e 0x39f464043218e06) (w 0xc842be868f1942 0x24bc64f8ab68e07 0x1c0c38483d31cfa 0x1c0e190857b0afa))) (q (q (w 0xbbc00883d31c91 0x15ec2be870301d6 0x7fc71547038642 0x2dfa497c2ef0022) (w 0x7fc1958e9d09de 0xbb474f85d4993f 0x24bc0ff8c9f0d8e 0x2ada497c57d0af6)) (q (w 0x1c044978c870d8e 0x15f42bd87030e0a 0xbb464043218642 0x15ec496470185de) (w 0x24be07180b88e07 0x75a381c57d0e05 0x4346624c87854e 0x331607184f8993f)))) (q (q (q (w 0x13cc21880e71b85 0x73c1884e2b89e2 0x121c5ff8b251c93 0x39c64f280d709ce) (w 0x39ce17482e71d3d 0x2dd273ec6830e1d 0x48c2924e8d88fa 0x1a47348e6e9d3b)) (q (w 0x22e45a585289cdf 0x35061728d409d5b 0x3abe1ce863d0dd5 0x3ac616083bf07cd) (w 0x3a3a5cac59b1729 0x19842de4e8f8026 0xe9c4f84eb383be 0x299c36643a5874a))) (q (q (w 0x19c1d04a67982e 0x15342734eb580ca 0x5ec0ba836a9d6f 0x38961c58e249d73) (w 0x3aee03484571911 0x148a75ec2e51aed 0x21f44a84ebf9636 0x278c40089d49d83)) (q (w 0x15c42914ec393b6 0x3b1e1c386f09d8b 0x1b22764cad50b61 0x1cdc2db4ecb8b4e) (w 0x13c2766c6fb10e6 0x22e476284ad0a42 0x3b4617886c89d9f 0x278c4ea88b11399))))))) (q (q (q (q (q (q (w 0x25d404c89889da7 0x24ac479895f139e 0x31cc5658bfc9dab 0x2ff64d589d7139e) (w 0x22c2764cec91091 0x1cdc2da4ed783c2 0x353e6a789d29db3 0x2d6a6efcddf0d99)) (q (w 0x272c4ef8d5b15aa 0x169c7684edb93a6 0x274c63789de9dbb 0x3b8645889ae9dbf) (w 0x2752771c59b0b79 0xb545734ee5965a 0x3b9677289da9dcf 0x3ba6093814709cd))) (q (q (w 0x2662775c1a1132d 0x51c0934eed8342 0x3bc621a89949ddf 0x3bb40d0899b1322) (w 0x5fc0bb85269de7 0x1bec36689e09deb 0x205440d8a6910aa 0x3b6e76d89e09def)) (q (w 0x3bd4032801716f1 0x2de600d841f1636 0x181a573c7bd15cd 0x4a77cc2ab0546) (w 0x3bf60bf8efb8772 0x31a44ea861113b5 0x2c6c77e85229dff 0x4a5bccb791d9e)))) (q (q (q (w 0x6d277ec3cf07a2 0x3ba47564f018496 0x2de60428b79002e 0x2de65bc85ab1df1) (w 0x1492774cb4f1871 0x4a781c17f02ee 0x2de67678f0316f2 0x274c37d8ad51bb5)) (q (w 0x120420d4f0593c2 0x3c0c77d4f078d72 0x10725bccb791d9e 0x120435c4ecf87fa) (w 0x108400c88be9e13 0x31cc4f14f0b883a 0x268c28089b09e1b 0x3c4627e89b69e1f))) (q (q (w 0x1b7a789c43513b1 0x2cac4ed4f1598d2 0x10043644b2b93aa 0x3bbe0578eee9e2f) (w 0x2c6c785cf0b0a51 0x362c3784f19810a 0x27742ca80789e37 0x26e44eb89ab13c6)) (q (w 0x4445f841e9e3b 0x13f44c648bf802a 0x2c6c2944f1f8342 0x3c8476288be9e43) (w 0x1e42762cb1b1dea 0x3c647624f2185c6 0x2a9c3668ede9d8b 0x3bdc78686fb10e6))))) (q (q (q (q (w 0x11a623489b89dbf 0x4941ae8f170101 0x3b1458d8b790a52 0x15c400a841c9d8b) (w 0x3b1458d8ef51d7e 0x34a62ed8d289d7f 0x14a4762c1251901 0x3c8e2b880149e33)) (q (w 0x5dc792ceef09cd 0x36a75fcebf1d5a 0x19744e64f278902 0x10ac0204f2993aa) (w 0x3cae2788dc301d6 0x3cb600a80111901 0xcc44ba4f2f8ae2 0x388c4b54f319312))) (q (q (w 0x3cce1df8f2e9c47 0xc32701ce0312c5 0x3ec2734f3585c6 0x278c5fe89dc9e6f) (w 0x2d2c1ff808297fb 0x1b242008c809e73 0x1bfe32e86fe9e77 0x3ab4092835d1e75)) (q (w 0x2d1275fcebf16f2 0x34dc4ba4f3b96de 0x3cf634b8ab69a6f 0x36e64c88db91299) (w 0x273a79fc2d51d55 0x26e44d589dd1ba2 0xc226e8c9d713c6 0x2e2a4bec2e312fa)))) (q (q (q (w 0x374a5c5ce6905d2 0x148a7a0c011095e 0x38d279cca191e72 0x14a2653c2ab194e) (w 0x38d245fcb1b117e 0x2e4c25b8dd500ce 0x3bd465388bf0a46 0x3bdc2da48bf9636)) (q (w 0x3b6443986fb1e62 0x277c78989ca9bab 0x36ec6534e3593c2 0x14926ddcebf0556) (w 0x3c0c7974ef59e4a 0x3c0c77a8dbb16f2 0x22fe5bc8ebf117e 0x36ee304835f0a51))) (q (q (w 0x3bde6f28a191b0d 0x3c4e45f8ebf16f2 0x3afc15584dd1b75 0x546404f25917e) (w 0x3d0426e8dbb096e 0x3c9475f8b791e06 0xc3a45fc8bf1e26 0x5dc0934b798716)) (q (w 0x1b745954dbb8296 0x14aa75fcaad1506 0x121c2104dbb9b76 0x2762792c8bf1e27) (w 0x14aa7a1c9df1642 0x3d1604381771696 0x106a75fceff1d7d 0x3d2645f8f47890e)))))) (q (q (q (q (q (w 0x3d2400c83ff1b75 0x3d2e2b98dbb917e 0x33ca7a6c08907ad 0x372c2ea4f4f8e46) (w 0x3a1e65184f51d0e 0x39ac0db81cf1ba9 0xaac1518cf307b2 0x178c00d80151e66)) (q (w 0x2e047938e4f0836 0x15c45368e871db6 0x36ec2b0848702fe 0x3d2c45f8f250a96) (w 0x3c32679c4090746 0x217c39b8a690df6 0x3bfc76186dd10ca 0xe8c2048cf31bab))) (q (q (w 0x22fc792854b0a5a 0x33ce6dd85611e96 0xaac7938f4f1c9d 0x3c9467984f51b86) (w 0x5fc45f84871946 0xc42679cdbb0ae2 0xbd4743c1cf1cd2 0x1b2400c801b0bc2)) (q (w 0x328c6e5841b0baa 0x3b6e734830a9d87 0xaac67983bf1d85 0x15c453684f51b86) (w 0x393c27084871946 0x36ec0bf88bf1e4a 0x121c65184f099e7 0x13d2761c8bf1b77)))) (q (q (q (w 0x146c2b88ca71b86 0x121c6518ec302fe 0x218a45fccf3117e 0x12dc00a4ca785c6) (w 0x3b0e0438f4c99e7 0x3c960aa8157061d 0x26a2799c5710025 0x141449c4f4b8a06)) (q (w 0xc4417480dc9273 0x2e3c4b84f4d8612 0x12dc34c4f4f932e 0x2de27a8c51b0c0a) (w 0x15cc2784b7985ca 0x3d4c10087069ea7 0x4c7974f558ae6 0x3d6627885711eaf))) (q (q (w 0x3d6e0bd817f09ed 0x32027aec2f103a5 0x1b247afc2f305e2 0x3d160bf8f449ec3) (w 0x25e27b1c2490c15 0x16547a14f658a06 0x5fc6794f4393a6 0x3be44f5835f0a56)) (q (w 0x33ce20083ff0c16 0x3d627aec2e51eb9 0x33cc7a283fd0772 0x274245fc8bf1e92) (w 0x271a679c9c90cba 0x33ce67986530c9a 0x148c77a80871695 0x3d2616286b89e8b))))) (q (q (q (q (w 0x148a7b3c1c312e5 0x3da626e841b090e 0x32664c08c9918d5 0x2c9a637cc6f1325) (w 0x275c4f18f0d13da 0x32641d48c6e9e1b 0x26641d4898698df 0x3dae281898a9933)) (q (w 0x13d27b6c1a1132e 0x373427a4f6f8866 0x107c58d852900ca 0x2ab4637402f805e) (w 0x3b7c3668c99109e 0x319c56a8c6a9637 0x274c4ef89850c2e 0x5e47774ad5932e))) (q (q (w 0x3dc61d4897a9dbf 0xc8c01e81f91b85 0x2f9c7034f73864a 0x148c76f852897cf) (w 0x3ac2d5803c9c0f 0x139a7bac4f50d92 0x39843034f779c0e 0x2b46404f798b56)) (q (w 0xd427bec4f51ef7 0x12c45a54f7f86e6 0x3ab476f84e69f03 0xb9c7654f459e8a) (w 0x3e1621a89829f07 0x148a7c3c1cf0611 0x17527c0c70f1f02 0x25ba7c4c68f03ea)))) (q (q (q (w 0x1a627c5c995171e 0x7240da4f8d810a 0x4c6af8e8e836b 0x2bee0088d3515f6) (w 0x357e4c88c6712fd 0x194c4c18c671329 0xcf44994f8f9abe 0xa842ea4f918662)) (q (w 0x1814152860a9f27 0x260440089829f2b 0x228645086cc9f2f 0x2dfe55b8b7f1151) (w 0x71a7ccc2db1309 0x54c6bf47838f06 0x1d1e0a487469aff 0xd441a7828f0479))) (q (q (w 0x1a94132869c869f 0x3e760b181149f37 0x149429485771695 0x3e8617183089f3f) (w 0x3e8e01e803f0651 0x90c7d2c2bd0501 0x354e22e8d529f4f 0x2da7d4c0d509cd)) (q (w 0x2d544ca4fab828a 0x3e3e7c786f69f5b 0x3ebe0be81750a4d 0x25b2059c0b30079) (w 0x25ba7d8c9930012 0x264a7d9c9950012 0xc2263dcc7b1f5a 0x184c34f4fad9cd2)))))))) (q (q (q (q (q (q (q (w 0x3ede25984329f6b 0x24b64968dc30651 0x1b227dcc4fd135d 0x3946e14fbb8e02) (w 0x307c25a84329f7b 0xfec05b4fbf9ea6 0x14fc4e64fc18a52 0x3f1629f89da9f87)) (q (w 0x218a7e1cfc3135d 0xb8c79a86c90356 0x106c2438f768357 0x354c5d84fc789ba) (w 0x21c7774bb19f2a 0xbe767802e9ddf 0x2bea767c1ff0645 0x3f26040808300fe))) (q (q (w 0xba7e5c0f707bd 0x13747bb402f9f8e 0x18147ca86989f8f 0x3f363398eba8d33) (w 0x3dca780cf010025 0x28327b9ca7d1f5e 0x2cfc5ad4faf80c2 0x3f3e29f89b0967f)) (q (w 0x4c0f682c3044d 0x2abc4024fd18396 0xb941c08b4e9fa7 0x1fec28287f69fab) (w 0x3dcc52a84f48fef 0x3da471c85710866 0xb9445f84dd0836 0x139c0688dc7005e)))) (q (q (q (w 0x3b2c3fb4f73883a 0x139c6e380d11ee6 0x1fde017841d05ca 0x393c1c58c3116f1) (w 0x10743fb848709c2 0x1fde01788bf05ca 0x17c2618c25106d5 0x3f144d94f738ea6)) (q (w 0x276c32689e29f8b 0x20c03f8f3c9faf 0x3d9c4ae4fd98102 0x86610c82ac9ecf) (w 0x3f627edccf31741 0x20044024fdd85e2 0x4a7efc01d1006 0xbc42d38f0103f6))) (q (q (w 0x15cc7c04fe18ae2 0x3ce42b08fde9f03 0x12dc2ea4fdf8812 0x19345494fe38966) (w 0x3b747ef4a9396aa 0x22fc75681251f02 0xcec6ef4f81805e 0x200c04585950386)) (q (w 0x377e204880b0ff2 0x3f827efc6171ecd 0x377c20d8067005a 0xfec3fb85d91ba6) (w 0xbc7c08f6909ba 0x22fc3418c1e805b 0x3e0617986c89bbf 0xb42d1802f1902))))) (q (q (q (q (w 0x3f96091836a9fc3 0x3f8417882510026 0x22fc0168c571ade 0xca4420402d805e) (w 0x3f8601e803f0662 0x149423d811f00d1 0x15cc79c4fe78a46 0x338c4024fe9805e)) (q (w 0x1f444018fe11fd2 0x346c6e9880b0ff2 0x1fdc45f8f390ac2 0x277a671c02d005e) (w 0x177a7f4c9d3167e 0xb42f14feb805a 0x7b416182ac9fdb 0x27f400986810496))) (q (q (w 0x48c7f58fed09ba 0x338c01788bf1f3e 0x3e7e67986f693fb 0x92e1b1824b1e65) (w 0x3f9c122838306c5 0xbc67182f1117e 0x275c59f89e29e67 0x6dc79b82269fdf)) (q (w 0x21cc1f381931db2 0xab432486ab0dee 0x3fbc2b8801303da 0x10241b68359059a) (w 0xb46718b81117e 0x14a408f83fb0ac2 0x27f40178f331a36 0x92c7f58fed083a)))) (q (q (q (w 0xfec67182f1117e 0x27f60178f331a36 0x27f64fe8ec7005d 0x148a0f6c1ed0559) (w 0x34b47a044d589aa 0x338e2bc82f3024a 0x182a618c2f11861 0x30aa76cc52906b2)) (q (w 0x2c047474c2b85e2 0x1d12580cfcd1d76 0x5a4747c75118b6 0x7c018860300c2) (w 0x7e16985930076 0x210400f85731009 0x18b458086c70656 0x287c53487af0b62))) (q (q (w 0x21544268aad1506 0x3f842c986cd109e 0x1f443fd88350106 0x1fe401f803d0102) (w 0x374c1fd86f11016 0x194033846708f6 0x22fc2048c2b0836 0x27f4016802f0fee)) (q (w 0x2f7200fc4d50ac2 0x30c2018c6c70a42 0x3f4a01dcb750a42 0x3f8430486490ce6) (w 0x14a440587f906b2 0x7c20d847b1ba6 0x135401d85610fee 0x177c45f802f13fa)))))) (q (q (q (q (q (w 0xabc783401f805a 0x7841968723041a 0x1b1c324832b1082 0x22fc4028b010dee) (w 0xfec20d806700ca 0xf401f8f690ac2 0x205453480830102 0x70c52f881d0e76)) (q (w 0x1f4420487f70ff2 0x374c2ee808b0bae 0xb600f802f09ba 0xb438b86730e11) (w 0x22fc0178c2b003e 0x1fde6f7860a89ab 0x374c2948fc90b46 0x22fc0178c2b09ba))) (q (q (w 0xd8430544d589aa 0xd8c3008cf08ff3 0x137429487f70d8e 0x22fc017801f09aa) (w 0x19cc01644d58de2 0x137429483590c12 0x3f22016c4d5005e 0x13746e98ed90b46)) (q (w 0x180645f802f0076 0x164c3108d4d0b61 0x338c3e8801d106a 0xdb420486011bbe) (w 0xbc01d802d09aa 0x11ec78c402d917e 0xb41c8838f00d2 0x135401788bf0076)))) (q (q (q (w 0xb426e8522805b 0x209476b8840805b 0x200c40287d10116 0x175c2ee8dd30b5a) (w 0x22e61689568077 0xec125c2f10495 0xe4668d83fb0ac2 0x2ab43fd883b19ed)) (q (w 0x74402861318da 0x374c2048803106a 0xe4412584d59a36 0x92e2b98d1b07f6) (w 0x3ce47f382f11c65 0xbc45f86f10496 0x1352125c02d003e 0x15cc68d85610076))) (q (q (w 0xe4648e801e8077 0x1cdc5418f151655 0x1bdc26ac87310e2 0x16b65c08fef19e6) (w 0x3b2c2b084090722 0x14a41ab836d0076 0x7c125802d1a36 0x1c5c5fa402d805e)) (q (w 0x7c43c802c8077 0x3da400f802f15be 0x354c7ca8014803f 0x3c24034402d87f6) (w 0x1ae2125c241054a 0xf821c8c4a9096e 0x22fc2b880150586 0x2cfc78746018bc6))))) (q (q (q (q (w 0x3fa41c284191e22 0xb4204860106da 0x7c1ff83fb0802 0xbac47e8fe28c03) (w 0x541c8826d06c6 0xafc12582808723 0x3f8a15fc4010722 0x6c00a87d183ae)) (q (w 0x20d614d85d48fef 0x20943fb867d0d72 0xff415f80690902 0xafe00d81d30802) (w 0x1a413b8f270d71 0xafc2b880150cfa 0x14a408f85d9117e 0x180400f83ff07f6))) (q (q (w 0x9dc2408f4884ef 0xfec2b880150cfa 0x9de300801f07fe 0xafe00d839104a9) (w 0xd8c15f82990495 0x9dc17283810802 0xfec45f86010bb2 0x10040168529023e)) (q (w 0x3c8a125c01f07fe 0x86414042778482 0x2d6c78742198482 0x2abc4278aad1e52) (w 0x14044bc42bf8d9a 0x14fc5d143918662 0x25b471189730c2e 0x216a15fc2bf0722)))) (q (q (q (w 0x269c4e583918c2e 0x209415f89df13a6 0x11a415fc56108e2 0x5410c80690832) (w 0x22fc20485e30ae2 0x140635886ab0802 0x11c2300c27700d1 0x10642f186b989fa)) (q (w 0x1fde17283630c02 0x197440a88270be1 0x274c4e58b5b0c2e 0x2e0420487f713be) (w 0x1fde17283630462 0x1064184826f00d1 0xd8c3fb89e10466 0x140645f850105ca))) (q (q (w 0x178a3fbc1f30559 0x10041c28419057e 0xafe204836d1fde 0xab40ec8b3f1da5) (w 0x10642b880151e1e 0xd647f482bf0716 0x22fc204850106da 0x1ac4355811f0ac2)) (q (w 0x1a413b8280855b 0x16d213bc01b03a6 0x3c3c2ca8c6b1fbe 0xafe656884f155a) (w 0x29a43a28d210ded 0x20541d8837906f6 0xcb46ed8f0516d6 0x26140e182d30b2a))))))) (q (q (q (q (q (q (w 0x274c4d389b512b6 0x23ac491897113be 0x11a441282bf115e 0x102413b84670832) (w 0x95213bc5610802 0xd8c30080671f26 0x6c45f827705ca 0x1aac08f840107fa)) (q (w 0x9de15685d90d62 0xffc29483571e2d 0xfec294824b04ee 0x7c1ff8401005a) (w 0xe0c1208fa48497 0xb0439283e084ef 0x15c400a88bf0bca 0xafe1ab86c8855b))) (q (q (w 0xfec1258401055a 0x15cc00f83ff0a52 0x259c0e189508497 0x100415f86f0855b) (w 0x7c1ff85290496 0xa8415285d48497 0x373a1acc255057f 0x3572233c5950c9a)) (q (w 0x31d40a283fb1b16 0x92c1ff85290032 0x11a62b988bf003e 0x3c6a280c4fd1885) (w 0x92c234852907f6 0x148c00f83ff0032 0x2752125c01f07fe 0x247412544698b2a)))) (q (q (q (w 0xd8c14c83e08c03 0x31ac69389568d57 0xa0414f88348d63 0x178436483571eba) (w 0xdb42d648358482 0x176c15d855b0432 0x102420c8069106a 0x25b210cc40107fa)) (q (w 0x1cdc15dc6b118d6 0x22fc10c8f228ab7 0x1584200802d0496 0x14a408f83fb0c02) (w 0x219210cc01f07fe 0x13ec4d9455b8ab6 0x3f3c36e45ad934a 0x206c534886716aa))) (q (q (w 0x26da15dc2bb102a 0x119e4ea89a908ce 0xb9478e85ad0576 0x3bfc20084090d92) (w 0x2e0476485ac8577 0x3bfc15d85db1ba2 0xb412584090432 0xffc30085610802)) (q (w 0x1a5a10cc573003e 0x15d47ac424b896e 0x15c42ba80148577 0x1ac60428f0a8c03) (w 0x119e77f846713b5 0xb43008f450d61 0x86400f83ff0802 0x1b241ab8d8a8433))))) (q (q (q (q (w 0x1ac6378852907f6 0x100435882190a45 0x7e00f801907fe 0x866178824506d5) (w 0x86413882f31901 0x121c20f851d1c9e 0xbe00f88bf005e 0x7c28d8f950c01)) (q (w 0xd9a20fc02f0802 0x180412086b1870a 0x14747278487005e 0x3fa2120c8bf003e) (w 0x25c44ef899706e6 0x13d40748c38906b 0x3a1c2f1484197ae 0x325c19a8f6491fb))) (q (q (w 0x2c6c47e85d913fb 0x21045f2819515aa 0x158424384091ea6 0x10041fe801b0032) (w 0x393c270802f083e 0x2106120801f0a96 0x30e41d480e91f2d 0x13d40ca8dd51ed6)) (q (w 0x9044208f431ea6 0x158429684090a96 0x107c01783fd003e 0xbe00f84870842) (w 0x3afc4384241923a 0x2ff45c085611f3e 0x1b744f68c6e883f 0x6dc0748ecd1932)))) (q (q (q (w 0x15841ef82811922 0x165426a48419dfe 0x36143248fb10dee 0x21041b68e6905ea) (w 0xaf415f85611e1a 0x107c2ed82bf0d62 0x6400d86c91f2a 0x106c6e582bb09ea)) (q (w 0x14b445f84091946 0x90428e851b090e 0x393c2a6802f0ae6 0x7a017c01f0a96) (w 0xa02017c02f1e26 0x268a120c2cb070a 0xbc6dd42bb8a06 0x12fc4ce401f803e))) (q (q (w 0x54091852a805f 0x272c5a289d2883f 0x21060338dfe89ab 0x6e416b81dd0ead) (w 0x1d443cf82b68373 0x22fe1388e4e83bb 0x1b8247ec6690ea1 0x19d43024ad586f2)) (q (w 0x370c6b44b0188ba 0x19dc6264b1b802a 0x2cfe0088d229657 0x138a5b5ca831889) (w 0x11f42af4b759c9e 0xd942958e4f02ae 0x2f5e0928a1904e2 0x2f7629684410a45)))))) (q (q (q (q (q (w 0x148c08f845300d1 0x393c2754bf58a4a 0x2bd657a86f897fb 0x1814621c4b50d31) (w 0x3772622c45f080e 0x15dc33f4c4d85e6 0x31be727852498db 0xda263ac2eb1d25)) (q (w 0xe1463a48299052 0x338e3f38d629923 0x33c619d833f1261 0x348e1b982d50699) (w 0x25ea5fec0d917f9 0x25e26a6c9670662 0x140c6a9c9650662 0x35a66748c389abb))) (q (q (w 0x127c41e8b6d1689 0x20b443a4d85892a 0x274466c869c9b17 0x374e06884ea9b77) (w 0x2daa6eace8b0649 0x148a1a4c8710692 0x2a0c593852d1c16 0x70c6ed4b6b8ea6)) (q (w 0x30962118c249bbb 0x105a61fc2f9187d 0x7c2714ddf8fba 0x127c1fb84289bdf) (w 0x2ab45418df69bff 0x126466b8cfc9bef 0x28cc23982670282 0x38346ed8b5b165e)))) (q (q (q (w 0x1d4c54188730e6e 0x33f266bc6f710e2 0x9bc18c4e0b8936 0x10245bb801e8633) (w 0x37662a08dd896ef 0x1512719c507127d 0x345c6de454586f6 0x345e5418aad0c56)) (q (w 0x16c2743c24900d1 0x19a460b4e9388ee 0x16a442941df83be 0xa24149820c90a7) (w 0x3a1a144ccd30df2 0x334e1b28363023e 0x1302743c38b05ca 0x1efc66747ef8fde))) (q (q (w 0x124e24985ba9d77 0x23da75fc5071269 0x30ec6404ec98a0e 0x3b4e6a589629d9b) (w 0x24f276bcbfd00d1 0x393c6d94ed98a0e 0xee41dd8b3e9b67 0x3c1e1798bd69e0b)) (q (w 0x283e2d582f1141d 0xdac2ba824f0021 0x4941798bd71516 0x202c2d48ea09e13) (w 0x2dbc26a4ea1941e 0x248c4578cd70dee 0x3c2e4e589d30cba 0x20a2788c54b09c5))))) (q (q (q (q (w 0x163a1c5c2e50716 0x73c140415f82be 0x20a61c482c90492 0x30140da86491c39) (w 0xb947128068836b 0x2c04595841e9c3b 0x42595c5a908be 0x2f5e1798bd719f2)) (q (w 0x313267ccc5b1f5d 0x9245958d0b0706 0x902685c5611b66 0x9240338d0b0392) (w 0x2682120c5611b66 0x9042804d0b8a06 0x36cc28042418bc6 0x9062b082410c6a))) (q (q (w 0xa6014803f044d 0x38966c380e309e5 0x3c4e2d4845f1095 0x7260e482470501) (w 0xa60e78b5d0052 0x7c5aec9e51871 0x1b346b48d5c9e2f 0x241c67c89909ad3)) (q (w 0x33e644a896311a6 0x23fc44688cb1f5d 0x33e45c7837712d6 0x1b7431585690ad6) (w 0x2a0c50f8a690dc2 0x35a44278855109a 0x140412b852d1e2e 0x7c27185610482)))) (q (q (q (w 0x2d5c64442418a02 0x33e62d4845f080e 0x3de2120c2411e95 0x16a47424f1b8cee) (w 0x3c6c0094e858036 0x1d1278dc5ab1602 0x1a442724f238e86 0x393c637852308ae)) (q (w 0x90400f85610a02 0x3c9e26e84ea8483 0x393c6378523028e 0x317c31a85610a02) (w 0x2f742fa42418482 0x8c47198617164e 0x73c5bc828101ae 0x1d4c54185610712))) (q (q (w 0x3a3a140c067109e 0x1845eec5690ad6 0x229c4e3896d1a2e 0x213c541891b11c6) (w 0x21345348855143e 0x389c4d04e8f84ae 0x1974331891711be 0x158430b8b6b1b22)) (q (w 0x3a3a48bca83155a 0x213c48b82c90502 0x13ac06b8e328503 0x25b43a18bdc9c4f) (w 0x1841408e4f1c4e 0x238c45389c71a2e 0x213c54189171236 0x21345348855143e))))))))) (q (q (q (q (q (q (q (q (w 0x15ac3df8a0c8503 0x264c68b80610ad2 0x246c47188a7138e 0x215450f884f1506) (w 0x245c5eec84d14d2 0x2f72713c257109e 0x213c54189931ab2 0x2ddc140884f122e)) (q (w 0x38ca140c84f155a 0x389c5bc80d7122e 0x3a3a5eec067109e 0x16cc0db8bdd122e) (w 0x2f76427860f155a 0x2f74322847f0a45 0xa0430786dd0a5a 0x2e042b0884f1506))) (q (q (w 0x15845ae8d688503 0x1b7429685228c8b 0x1374307881b10ce 0x1584322801f16ee) (w 0x9042f182811702 0x202a120cf4b0a02 0x7261248c4d0392 0x3aec3a288fd0df1)) (q (w 0xa062b4856b0f7e 0x33ea322c6351051 0x18d478b48298482 0x115c76b48fd9052) (w 0x393c6f285231ed2 0x23f6414856111fa 0xb2459583830391 0x2cae2b08db30c6a)))) (q (q (q (w 0xa040848ae710e1 0x14b42a085251d76 0x23ac45785611e9e 0x25c44cb82d51246) (w 0x33c49742818ad2 0x181c40586c7125f 0x19240848231180a 0xea458b8c0d1a46)) (q (w 0x269c2828c390f4e 0x160442f87bb06e6 0xa044328b6d19f2 0x95c0318635003e) (w 0x265c4b889cb0b26 0xe8c3078eaa8503 0xb0c12681ed1e36 0x47459f880b0cee))) (q (q (w 0x115c22e80690232 0x31bc6f285230212 0x265c16a82811c9e 0x20a447e89711656) (w 0x9044ef85610bc6 0x274c1c889de823b 0x73c7d641ed9396 0x3f42126c2e500ce)) (q (w 0x27943488049089e 0x148c27581231016 0x393c6378bf51fce 0x1be41d18f07049a) (w 0x277c2b0891710e2 0x2612126c9cb0cba 0x27e40ec83a31756 0x20844388b370df2))))) (q (q (q (q (w 0x1584126899716d6 0x9364e5865d13be 0x20ac3a287371b41 0x2b4451885f106f6) (w 0x27b43a142818c2e 0x1e74140439191d2 0xa4c0b580770ea2 0x135459b86f9093e)) (q (w 0xd1448b882110e2 0x269c49188eb115e 0xe444e5865d0b26 0x338c225428193a6) (w 0x13542f786f9093e 0x217c5b6882d14d2 0x1044205886510ce 0xa044cb88351202))) (q (q (w 0x7b44da824d12e2 0x4744e986170cba 0x272c4d389df0b26 0x142c12088eb1246) (w 0x356475d411d8bc6 0x9060de834e83db 0x1e5c09f8135060a 0x356437d8d63199e)) (q (w 0x1ef468b8a69171e 0x213c4268a831562 0x7a09ac2d506e6 0x1a41af8bfd0716) (w 0x9367278e871c3a 0x393c12686331bdd 0xe14669424d8c8a 0x30e2140c2eb076e)))) (q (q (q (w 0x25e4175838b99c2 0x19a41d187510762 0x235456b86f70df6 0x135644b890b0e8a) (w 0x1b3461c8d4b1aa5 0x1d0c62d84d48c8b 0x21345418d1714d2 0x9344b28645109e)) (q (w 0x26a44d08c47023a 0x2ddc5ae424d8bc6 0xb8c1c544d58e6e 0x1bec63383a312f2) (w 0x26842c984d510e6 0x7cc754438b9316 0x15c42ba892d03e7 0xe8c4bc8d691872))) (q (q (w 0x2b5c37d8c67026a 0x242c46a88970bce 0x4d64b2898b1342 0x3a478d8c851e5d) (w 0x30e46a985750c1e 0x2a0c3668d691202 0x4d44398871154e 0x9344c5838b12ca)) (q (w 0x311c08e85e31352 0x13743e68c5e826b 0x93672784e3003e 0x14a209ac5030269) (w 0x117c67c811f0a9a 0x6dc5368f008717 0x183c6d98a450aea 0x322c303845d00c6)))))) (q (q (q (q (q (w 0x16ac1288a3905e2 0x1aa40918f1a89ab 0x393c3e646459862 0x202c31a8c5f08be) (w 0x932354ca0f1d42 0x1aa409282f304e2 0x1bdc37d86490746 0x93609a8c47023a)) (q (w 0x18d4164836d0391 0x7262968e4f0dc2 0x202c0928a8b1e09 0x1cdc5bb838b09aa) (w 0x272c2c9887316da 0x13566238135049a 0x19dc59f817f1d39 0xe2c0e484d50cea))) (q (q (w 0x21cc5b6873716ee 0x21c454189cb0b26 0x311c09a89df049a 0x191435441c98bc6) (w 0xe2c0e48f091016 0x21cc5b6873716ee 0x4d44e58593049a 0x117c64441c9988e)) (q (w 0x3014349880b0b52 0x319c32483a3130a 0x93631a86f70df6 0x3d3c0e78b8b0051) (w 0x21c45b68a8319f2 0xb2400f824d10e6 0x393c2a4854d0c6a 0x7b2014c9970a5a)))) (q (q (q (w 0x9365568a831b42 0x30e20cbc2ed032d 0x319c1d18985151a 0x3411e438b8df6) (w 0x2ac08a84d100e6 0xb547738d230d8a 0xb9c0da44d58ed6 0x317c40582470b56)) (q (w 0x381c67c845700d2 0x25c42758dd301b2 0x1d34398879d09aa 0x2ddc6d08d590f7e) (w 0x2db454187bd049a 0xe2c43988710e6e 0x134c2f3850b0052 0x248c47588af188e))) (q (q (w 0x277c4e585930c06 0x265c2f189a7023a 0xaea014c1350392 0x3cea09ac6f70cba) (w 0x268c32e86f719ae 0x2d120dac8971216 0x2db415d8b5b086e 0x6d409a88730e6e)) (q (w 0x342c285811d0052 0x3c2c4ef41359e96 0x142c08e8029026a 0x16d423a862e8053) (w 0x65c3498fa2823b 0xa65838028826b 0x20520dac1cf044d 0xb5442141c9904e))))) (q (q (q (q (w 0xe2e1518364849b 0x39aa26ac2f106d1 0x2b3a2f1c245039a 0x1c8437783e90322) (w 0x139629684e48c8b 0x65232ec0a30191 0x10d44db40298052 0x53c18546a99366)) (q (w 0xcc4594414d829a 0x20a628389409017 0x393a014c0290bbd 0x30fc36f48359c8a) (w 0xbcc49748fd9506 0x212c6d94917824a 0x24be0698c22925b 0x284c2a881cf1e99))) (q (q (w 0x2cda518c3970a96 0x4940414ae796da 0xa840d68204960f 0x305c143869e962f) (w 0x2ca650f8bc50cae 0xf2595c223020d 0x2cac1884b5d81c6 0x16a422f802c9657)) (q (w 0xf3c5078080805b 0x3d542b98be896d7 0xf4c3844b8b9aa2 0x2fa67e789d497bb) (w 0x2fd62918b6909e1 0x2e2a45fc51d117d 0xcec4494b8b8ae6 0xa438d8b8a9127)))) (q (q (q (w 0x2e2e3408d9c8053 0x1c225fecc6d167d 0x317c5804c058d02 0xf1c1e28bfc9603) (w 0x178e1c485e297fb 0x14aa496c45d1259 0x3c1c03f4c2388fa 0xf143864c3f87a2)) (q (w 0x2b747c5470d8d02 0xa601485de95bb 0xf7a623cdfd0db9 0x5dc3874cd3858e) (w 0x338e0e5831099af 0x2f1e0088013178d 0x5ee0b8817b0209 0x31da67cc45d1095))) (q (q (w 0x21434a4c778b36 0x73c7d04d0b810e 0x11ce2398e929aa3 0x2cfe1e283c7167d) (w 0x14aa6a9c7150e15 0x25c26b1c5231c82 0x388c4ba4d69865a 0x13c45b48d629b3b)) (q (w 0x37be7b8898c9ba7 0x13ca70ec01901dd 0x13ec4d54dd39ba6 0x389e778899a9c47) (w 0x10d4354885b1349 0x3dec4314e419ba2 0x393c0e7897c9cd7 0x192c4eb497d8a92))))))) (q (q (q (q (q (q (w 0x122c3234e8799e6 0x3a4e0438f8c9d1f 0x3a764ed865313c5 0x3bfc6e88e4108cd) (w 0x39067d989dc9ba3 0x26aa750c4fb1349 0x164c21a89b900f2 0x3aee20989a49d57)) (q (w 0x3b5e4d58dcf1371 0x376057814701b9 0x26e2778ca5509e5 0x2d9430546a98d52) (w 0x183c34e4f019f2a 0x1af425580da9e0b 0x3c2e3088dce8957 0x268278bc47f0c85))) (q (q (w 0x3c6e4e489c71e16 0x3b8a799c0a1069d 0x27c279bc66103ca 0x9fc6d54f3b8caa) (w 0x3d060b68faa9b57 0x38b267ec46b19f9 0x11ac7054e2d8112 0x1c3638d870c9c17)) (q (w 0x3602645c5ab1915 0x169c5a84d8187b6 0x399e13f8e6696a3 0x6e27a1c2d51efd) (w 0x16e474341b98b3e 0x6d616381b48b3f 0x3ea25b5c68b16d5 0xb544864e878a9a)))) (q (q (q (w 0x3ace2cd8eb2921b 0x31225e3c015178d 0x18c5fb4c4985ee 0x94e373825297ef) (w 0x2bea373cdc31cf1 0xee43554afb802a 0x39e63638fdc8d57 0x30420eec09103b9)) (q (w 0x4945eb4c119b22 0x331e3948cc697af 0x167a733cdab1ccd 0xe545fb459f8d36) (w 0x94e1298ade97ef 0x39e2797c5751e5d 0x184c1a44e7985e6 0x187e332861e8693))) (q (q (w 0x291247ec02511f9 0x1df27a2c625038a 0x4c4224f49905a 0x5400987fa9e9b) (w 0x547a64f4f8022 0x2bcc6334f4d8022 0x35ee1e28d7a9ea7 0x1ad27aace271331)) (q (w 0x1c2a04dc6bb0136 0x301235dc71b17fa 0x1aec6368b83167e 0xb6c65b46bb8e36) (w 0x261a5fec5931707 0x19245074c059f0a 0x32de37d86f70746 0x154472d8acf0dd5))))) (q (q (q (q (w 0x36a638e8da90a9e 0x18327aec8411d1d 0x2dac2d48f6588be 0x107a5b5c68b049e) (w 0x15e461f8f7188be 0x30fe0918c31010a 0x2dac17981251a59 0x1140df821496d7)) (q (w 0x9520dfc73f0e8a 0x147c1b3473f84e2 0x3e547a88d3a8a3f 0x2ec622f8bb1188a) (w 0x28a63238e8f1451 0x3132354c6a9135d 0x9ee18c81d104f6 0x1b827a8c45d0a51))) (q (q (w 0x53c0c94497892e 0x147e28f8f629ef3 0x10827bfca6d064d 0x9fc5144f858912) (w 0x295652a852a9453 0x36927c6c4fb1345 0x3d5a7c9c2eb0792 0x3c6a7abc5710aea)) (q (w 0x2e0478e8dd119e6 0x38142924dd18d52 0x141449a4e058a56 0x3e344d849359316) (w 0x3e3627d89789e37 0x13c42798b6914a9 0x24e627d893894ab 0x24e44ce84ff126d)))) (q (q (q (w 0x21ee178887a926f 0x1b8436f861717d1 0x370e0768dc297d3 0x32047cbc0e309e9) (w 0x3e8e0668c809f3f 0xda27d2c40509e1 0x3dfc670438b8716 0x94c5ef4fab81d2)) (q (w 0x3e9462242538e3e 0xee45458b1a9f4b 0x3f2478481250776 0x34ec5fa8f5d1f4a) (w 0x95423e86b09f4b 0x214091807f083e 0x164c6e74fad810e 0x3b5a6e7c9db1352))) (q (q (w 0x14fc5d189dd0b26 0x3f0c5d14dcf9b9e 0x19246e789cf139a 0x117c503860d0c1e) (w 0x93c7848fc90b52 0x373e43d8afb0772 0x3b5e537887b1f49 0x15842b885751b9d)) (q (w 0x247453786a91dae 0x373e48e8a6f1ba2 0x229c471891b1419 0x246e7ed86dc914f) (w 0x191a76bc2a90c19 0x3f047d2c06500c6 0x2ec622f8bb11eba 0x1edc7e48c3b0b52)))))) (q (q (q (q (q (w 0x247457d83bf0d26 0x373c6e985750ae2 0x16ac7cf4fc39976 0x3e7e61d86c90866) (w 0x2d600c80b51edd 0x3e3c4e78eab13b9 0x1b84755c85f14d2 0x3aac36e4f6f86da)) (q (w 0x3dbc1ef8ef90c1e 0x13d407c86150a7e 0x6bc0d48433044e 0x1b1c05a82f50036) (w 0xb0435485611f3e 0x32ec57d8fc31de6 0x373c6e985750ae2 0x25d470a8972816b))) (q (q (w 0x2d449b40f992d6 0x1b1c5d88d96816b 0x373c6e985711f3e 0x247449b80b51976) (w 0x2d45378dd0816b 0x3b479540b5923a 0xf4461f8d0a844f 0x1c2a219c087143a)) (q (w 0x220c6e94615877a 0x3dc205ac0b50ae6 0x1fa50ec085010e 0x28740918f071862) (w 0x2624602897e95f7 0x24f421a89409763 0x30fe024822e980b 0x1bea6e7cf551321)))) (q (q (q (w 0xbcc56c4c339866 0x3134178808095b3 0x166c2f840818716 0x301660289449ba3) (w 0x385625884ad0b99 0x3aae2e88c8f0b99 0x3c2a5cdca011735 0x7442287fb0c9a)) (q (w 0x16942c88a41100a 0x92428f47fb8b4e 0x396c50985511402 0x3f942e9451f8a9e) (w 0x7ee2e781fb035a 0x34a2402c64d1361 0x28643fd48458d2e 0x3a645bf4a41816a))) (q (q (w 0x1734154869696ff 0x1045bf46978ba2 0x2bec6b780150026 0x3a7c2784e999e0e) (w 0x3cae36482f11de7 0x3d562d285a71b0d 0x13c27b7ca191e56 0x2eec7954f9f8862)) (q (w 0x3d5228fc54f0a3e 0x153c28f85a31776 0x147e05a8f6f1f3e 0x35bc00a80131b0d) (w 0x363a57dcf0715f6 0x101c23e855f06b2 0x3b444208fd91d3e 0x34ec7b78f5d15f6))))) (q (q (q (q (w 0x2d428f8f071eaa 0x2f7a1acc0b51f3e 0x1c7c368451f8e3e 0x2d2129c2530da3) (w 0x10b422c4afb8ff6 0x22a408f8a7488b3 0x3c1c74c867118be 0x3aac201804094eb)) (q (w 0x3a6629185250246 0x10601f80410ba1 0x54162867d0135 0x10474c88411f5a) (w 0x3c1c05a85d714ea 0x2be476e87231b52 0x175c6d48f071eaa 0x1a5a04dc0b506b2))) (q (q (w 0x15442958b9b0806 0x1043648e9906ba 0xaac15385d4858b 0x32ec7ec8403108a) (w 0x1b24412835d0a56 0x1be2162cf81058a 0x16541acc5ef1b16 0xb1234bc64d0c22)) (q (w 0xb1604d80b51da2 0x29042a78bbb0ff5 0xb1605a82c50b46 0x3aac53682010b9d) (w 0x5545eb8d86908b 0x117c7ae855f1df2 0x26c295852508fa 0x3d745034a75858a)))) (q (q (q (w 0x4941af8d871bca 0x3cf4162809b14ea 0x26c05a83bb0772 0xb141dd8efa858b) (w 0x308c5dd42c58136 0x2bec520812506bf 0xb1605a82c50b46 0xda2520c42d080d)) (q (w 0x153c5098e5b048a 0x12b45a8424585e2 0x1a1451c4a138962 0xb147cf80b494eb) (w 0x29d622e8a74858b 0x157c12a81571899 0x211257dc8410abf 0x26c05a85d70776))) (q (q (w 0xb142eb8af9058a 0xd7c50c409b816a 0x113c2af435f824a 0xd7c29588410112) (w 0x168c7aa81251432 0xb146d4809b0b4e 0x18d4303409b816a 0x20144d942c58492)) (q (w 0x201619689808abf 0xa9615082a50b9d 0x173e14f829b0b9d 0x3aaa39fc73f06d5) (w 0x28a40404b519d3e 0x93c306852108be 0x1732040cd6f0d0e 0x2d42514c4b3096e)))))))) (q (q (q (q (q (q (q (w 0x211479e82a515b2 0x2b6605a809b1452 0x18fc20e84c30919 0xd8c28e8521070a) (w 0x2b6400d82f106d6 0x28a44228f3d054a 0x1ac2152c0b50136 0xafc203852108a6)) (q (w 0x116400a8e9f0772 0x3aec2af441d8032 0x3c6c246c6f716aa 0x2fa442f855b14d2) (w 0x15c479e838b06da 0x107473c8fd9024a 0x26c2b08f1d08ce 0x18fc00f8eff0bb6))) (q (q (w 0x3b7405a8ded054a 0x34a451442a5816a 0x3cf412582450966 0x147c1db83b90a3a) (w 0x26c05a82a504a6 0x32040408012848b 0x2114755842f1e12 0x20940eb42a59452)) (q (w 0x32ec04085db1fc6 0x7425f8734883b 0x3d3c324853f178e 0x3d3469a80150022) (w 0xa94040841d156e 0x2d404d82451976 0xa9453a8012854b 0x32ec04d80b50102)))) (q (q (q (w 0x20604d8575048a 0x4a122cba50ded 0xbcc39f42a5961a 0x20220ec08500fe) (w 0x268a040c0b50bfe 0x12342af89d100f2 0x217c2ad8a690dee 0x3bfc78e846717d2)) (q (w 0xe2c574825306da 0x494008827b0772 0x1b542ed85710ff6 0x1b1c2c8809b0ac2) (w 0x2d404085a30b4e 0x107203cc0b50bfe 0x168c03c812302fe 0x26c04085a50b4e))) (q (q (w 0x2b2c2f64079816a 0x1a3421685cc8103 0x94e1e78e288137 0x117422788f915f5) (w 0x2864008852b0d1a 0x1e41298017024a 0x23e469d4125816a 0x2d4346808308b2)) (q (w 0x1654785408380f2 0x1924341880304f7 0x2adc7a68f4f003a 0x1e41298083002a) (w 0x4947aa8125016a 0x20e05a8edd016a 0x4c77e868f03f5 0x20a092c5a705e2))))) (q (q (q (q (w 0x174a041c0790ae6 0x1c5c01d8c6d0cf2 0x1e405a80830bae 0xec2bc88828077) (w 0x1a1c306403b80f2 0x20e5fd886280f3 0x3aaa0fdcf85003d 0x368a178ce150806)) (q (w 0x15e45f543cf8d0e 0x2b2c34e441d8e32 0xd1a216c4bf10fa 0x3c421a3caad097e) (w 0x372400f44679132 0x13746e4860c891b 0x148626e86090987 0x27942adc01f0da9))) (q (q (w 0x157e6e380d7106a 0x30ea2e9c0cf09d1 0xbd600c801b05ea 0x25e233cc64b0fb5) (w 0x2c1a3fdc9330a0a 0x1174496852b0b52 0x2a6a401c5770d12 0x15e400a48358e6e)) (q (w 0x183c6de45778aee 0x211617588be8af3 0x3b2a441c73716ed 0x100c605489985da) (w 0x1c3c0bb8e050a56 0xe241378368925b 0x107a1c4c2e516f2 0x3dc204dc5a50136)))) (q (q (q (w 0xbcc40188a90aee 0x1a0c2d1887b16d6 0x1946e6441f942a 0x15de6b184631c0a) (w 0x277a401cead09c5 0xf7a454c9d30c2e 0x137404d4933831e 0xf7a04dc2531ed2)) (q (w 0x5250cc383057a 0x283222cc5a508b2 0x21477a4a0d8822 0x2b2e1b987da94eb) (w 0x24b256cc3c51c51 0x5dc55b492d810e 0x168c4ff852514ea 0x2ada4ffce7d0d06))) (q (q (w 0x393c67c8ad9078e 0x27fc3418e7d0b46 0x29d62e284f093ff 0x307c1e38f9f0dcd) (w 0x15cc53a857315b2 0x28ae2b98a2a94eb 0x149474c81230249 0x116451d8b7e824b)) (q (w 0x86477944598d1a 0x393c22c83d10246 0x1a341af8f55024a 0x15cc129809b1456) (w 0x2b64373409b94ea 0x15cc7cf8573125a 0x15dc279412594ea 0x1a34278842f0433)))))) (q (q (q (q (q (w 0x26e04d81250ae6 0x4964b98bad12b9 0x26c2b9841f13fd 0x94e06b83108137) (w 0xd7e04d857317e9 0xf461de871b0e15 0x73e16481cf045d 0x2c6c15e8fcb09d1)) (q (w 0x13cc7df84b507fa 0x307c2198c3909e2 0x26c1de838307a2 0xd7c2a58e4f0ae6) (w 0x15cc04d8dd310f2 0x12fc325869c8137 0xb266858cd6857b 0x33021afcf9d06a1))) (q (q (w 0x1d443f943838e2a 0x107e25f8be087a3 0x10ce5108a3d19f9 0x276c4b783731329) (w 0x114c03f812688b3 0x358c279407f80ca 0x12b42018e04824f 0x276c63b89cc88a7)) (q (w 0x114c27844ad93aa 0x3e4419b8930896b 0x15de5dc8ac4866f 0x1fda346cac71399) (w 0x132447d42c38586 0xbb419546e791fe 0x14aa0fcc3d303f2 0xbc4d9445388a6)))) (q (q (q (w 0x9fc0a783a0805f 0xf841f383851cd2 0x17542018e00829f 0x14021d0c0190b4a) (w 0xf146a943e78136 0x12d429547f38ae6 0x166c3248bd4896b 0x26d46eb886516da)) (q (w 0x274c71489cb0136 0x27641e2870f0d16 0xf9c3f989df0d76 0x22410c46bb8ae6) (w 0xec71482a70742 0x26c05a80850d1e 0x373210cc6bb0ae6 0x191c279852500c6))) (q (q (w 0x3be43068f5d08fe 0x28b447c82190b46 0xec714868f0546 0x15cc04d86bb016a) (w 0xe8620989a68433 0x305a209c23b0be9 0x9bc12a468f83ca 0x1fce2d388628d77)) (q (w 0x1a3a3fbc1ad03ad 0xc4c190468f8cae 0x21047478e848643 0x24b60918e0491f3) (w 0xf9e1f3809b19f5 0x3804008807f08c5 0x5400980111c0a 0x2d410c85731576))))) (q (q (q (q (w 0x1c641f3809b0076 0x461f3841d07ce 0x2d4008868317b5 0x461f385730136) (w 0x1c2a00ac68117b9 0x8c46e8407f879a 0x86608a834e8137 0xf9e31a88db0d69)) (q (w 0x104a1d0c3a11369 0x140c4d2441399fa 0x118e3268b96883b 0x15ce4cb890d12e1) (w 0x1a231acfc709c5 0xc2c6da80d904fa 0x218405a468185ca 0x24360718e9a91b7))) (q (q (w 0x24c61cb871f0dd5 0x27fe06c8e4d020d 0x6dc78085910b69 0xb6405e83029457) (w 0x39240344a2d867a 0xb041164a3b9cd2 0x334c0344a3d83ea 0xe5c1844a759cd2)) (q (w 0x2b660e582e7156f 0x29d606980f714e9 0x1bac57dc48b0ab1 0x2c6e3638406960f) (w 0x26da5a8cb731dad 0x2dae62089c30a5e 0x17c13082090f05 0x27d2104ca450d3e)))) (q (q (q (w 0x2a72213c425084e 0x33825bcc1c30c42 0x37c25b1cb6307b6 0x2d5c7894b7f8c46) (w 0x13d25cbc85316af 0x645cdc4f31f6e 0xae274802b015a 0x139c00c85530835)) (q (w 0x13c25d2ce3f01de 0x2ee6043817d147e 0x1a2462c8c509e5 0x5f471f4bbb9f0e) (w 0x13c40be8ba4978f 0x5f42784ba589ea 0x641fe8ca501de 0x139c27484870836))) (q (q (w 0x11bc0998e5297ab 0x1bda5ebc6dd0dc2 0x3dfa5edc9e31d3a 0x38fa5eec4b31806) (w 0x28fe4628a3f010e 0x278a2e7c5cf1615 0x2b40414b0b98fa 0x324c4f1408390c6)) (q (w 0x278c2b289c2815b 0x307e11b834c97f7 0x37b2611c5051345 0x18c2ae4c418b46) (w 0x2f4654e8bd0989b 0x1572636cc830afd 0x27946e38c7d890e 0x13c24ffc9ff0abe))))))) (q (q (q (q (q (q (w 0x444954cbb8aea 0x197c2f74cd79226 0x38f42e84d29888e 0x34ee38f89fe9a6b) (w 0x3d5257dcc0915f5 0xf2662c5cd198a 0xf607380e3054a 0x354e274848709cd)) (q (w 0x3d926b1cd3b0da5 0x146c2034d879d12 0x1c8441f4d8b89c6 0x4e0098f2c907f) (w 0x6826d1ca010de1 0x127c2e04da994fa 0x33fa24fcad70cce 0xc0c17f813d04d6))) (q (q (w 0x33fe30889a28b83 0x4a1cec39d0dd5 0x2fb66bd8d8317da 0x1f046834d7b8e32) (w 0x39746144d0794d2 0x1a42614c2e5071a 0x36d627184e70912 0x4a6e4c0d91401)) (q (w 0x14cc39a43d587aa 0x176c0044dcd897e 0x1bdc14b86fa9be3 0x15f42bd80129c03) (w 0x38563e0885e9c0b 0x330a714cb730c19 0x2c6b882ff027a 0x11246584cc3837a)))) (q (q (q (w 0x35c616e82df0e5e 0x381e7038ebd0a51 0x6c03384891c6d 0x9b416744018802) (w 0x277c12289e084db 0x32262d18c889c7b 0x3a3a464c5a31191 0x315c4258b011402)) (q (w 0x148c0a586850b46 0x2c06545845d0ae2 0x252465581e11545 0x19ec0094c5792c2) (w 0x4642944e5b8cfa 0x1adc23c8c888233 0x11e633880650c66 0x28ec747848909d9))) (q (q (w 0x3976722818d1402 0x39e62ec8e45110d 0xba4640845b129d 0x1e440a28ce3175e) (w 0x39e4500805d1b02 0x176472e80130d0a 0x175465184ea828b 0x39142d1863717fe)) (q (w 0x391434381f5110e 0x5dc1eb48878bb2 0x564340822107be 0x18dc5ff8f210622) (w 0x39e41c18a0100ba 0x5167228887028a 0x6340ac817707bd 0x17443428217191e))))) (q (q (q (q (w 0x2d9427583fd0986 0x338c34082e91902 0x18dc5ff87910622 0x39142d18a0100ba) (w 0x19c46ca405d828a 0x22047228edb0c8e 0x168c0a283cf00ba 0x172c024822a80bb)) (q (w 0x19c23f8d95080e 0x2bf20a2c5a3079e 0x85e034818d8092 0x51410b422b8912) (w 0x3442d180410456 0xb9c06c8a0101ae 0x23d2020c05d060e 0x6d42e4803f10a6))) (q (q (w 0x35c50080690092 0xba4173805d01b2 0x11946418706807f 0x51636380110e2a) (w 0x21c761819307bd 0x119451884e2842f 0x171c58d8145042e 0x35c02481b50b92)) (q (w 0x190c6408a3b058e 0x39a401f863f1812 0xba417182e505ce 0x122c271403f8bb2) (w 0x6d201fc03f028b 0x1742e380d70092 0x176431f8d9311ae 0x17210bc4890836)))) (q (q (q (w 0x35c5d2405d9b92 0x85c02e8c091476 0x176401f84891946 0x35c115403f85c6) (w 0x30243218a3b04fa 0x634321405d8912 0x190c51d827d01ae 0x2a1402e8c09028a)) (q (w 0x73a02ec03f0082 0x28ec03480d70092 0xfc020863f167a 0xc1c61f418d80ba) (w 0x63424584eb01ae 0xfc020863f059a 0xc1c115418d80ba 0x122459e8a3b01ae))) (q (q (w 0xfc020805d031a 0x326c7348bba807f 0x17624481448083 0x8a201fc03f0082) (w 0x27620a2c5d9059a 0xba47ec418d8c9a 0x2e620e7c6c705ce 0x85e2d1801305e2)) (q (w 0x1e4a115c6d11871 0xf3e13e86430916 0x16942d38fa30f21 0xf3c18444658d8e) (w 0x29b40da43cf872e 0xf8407d818f1d86 0x28ec03482c707d2 0xf3c17287930916)))))) (q (q (q (q (q (w 0x3ee11583971812 0xf3e0088afb00f9 0x3dc67a822107d1 0x39ec7408f211f42) (w 0xf3c07d82e303ee 0x8ac2328397007e 0xf3e0748e7a81f7 0x29b2261c3070d91)) (q (w 0x172674f85d51eb6 0x130c5748daf1d86 0x13d21e7c0cd079e 0x3a7c203847f14ea) (w 0x3ec38a8465079e 0x3e140668ad91902 0x2c6a066c03f0456 0x3e1417481cf1d3e))) (q (q (w 0x39141858ce31e2e 0xfc07d8715019a 0x54432240cd872e 0xb343908acf14f2) (w 0x2fcc10b40fb872e 0xf8c1608221043e 0x5d407e41cf87d2 0xb04110821f042e)) (q (w 0x4ac22f807881fb 0xf7c6df817707ae 0x1c54371815901fa 0xb941748c81039e) (w 0x39bc1888ce31e42 0x280431c819101a6 0x119407d80cd0c6e 0x4a066c3970456)))) (q (q (q (w 0x1a1c00940d38776 0xd8a07ec68501f7 0x15947a9412b8776 0x1a0c7148a7a839f) (w 0x28a475542178b46 0x8ae13e81d08443 0x24fa13ec7d10025 0x33921e7c9470c9a)) (q (w 0x222461a43d78b3a 0x1352261c53308cb 0x5340c944d584a2 0x16765ed89cc829b) (w 0xd921e8c56b07a1 0x15945d145cb870a 0xec53785568ba3 0x18de3458e048aaf))) (q (q (w 0x1c2c72f857d0025 0x13ec4cf457d957a 0x26a421a89a08c73 0x18941044643934a) (w 0x3c4c5ba42099e8a 0x55c273462591ae 0xf24699464581aa 0x1b4624384e88d03)) (q (w 0x181c306847f08c1 0x1216342848488ff 0x1e4e30384b10c15 0x282a3e8c2e506d1) (w 0x1a72429c72b081a 0x4a249c6550926 0x33d2440c6750cee 0x17646078e6d1d22))))) (q (q (q (q (w 0xa74167488783ee 0xc2a14ec3e307d2 0x15945aa42cf81ba 0x28a65b78b7091eb) (w 0x360c6c48bcd0025 0x1bb658386ec9463 0x2eda2e6cd350b99 0x10d44aa4a6d8c9a)) (q (w 0x29e65fb8ace94eb 0x29ee38583c70025 0x382a55ecb411079 0x1e743f580770ade) (w 0x30a224dc49b0476 0x35041b480af028e 0x2522b7c2e5071a 0xa6c35a47eb8e32))) (q (q (w 0xea437f46b58552 0x2e605c8c808dff 0x26e2178c5a505e1 0x141449e4ad99bde) (w 0x2bf62b289ac95f7 0x32e238ec71d0da5 0x39600980e50782 0x1732223c4471cb1)) (q (w 0xba617182e91d3e 0x1812125c7030495 0x5f4631857f095e 0x4a381c4f109ea) (w 0x3732344c6890d16 0x15ec33f4b078c26 0x19fe60289468af7 0x190a59ec3a91a55)))) (q (w 0x119c01d4b4189f6 0x2dbe2178c0a88cf 0x2dd62d285a71901 0xfa41f081711af9) (w 0x5ccc27902e3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,92367500042293),(7,15089733908562725355524),(8,2089179),(9,13825851550),(10,1153061708514123951),(14,1080970574069645424),(15,129758010237125),(20,136355080093915),(21,1035945025438384280),(22,1062978719441445059),(23,131955623100497),(24,71032767728592055201939643),(25,1333096279584350215),(29,136903896236219),(30,72846340961476385648615575),(31,1067480119575486633),(32,959378882964111529),(34,145140366901257),(35,11275534473),(36,1245321),(37,1376393),(45,15089778950057228369924),(46,15906545869),(47,195720317820963),(48,1720571878760570927),(52,13691617436),(59,14942214005766452543494),(60,8671010170415783207082),(61,11437233557519181594646),(62,140204712886453),(63,1153061707239088311),(64,1661890392088027209),(65,64079746962663132638675095),(69,115461049606098145554186280),(71,23575750731575332442406918),(74,140754603065531),(75,140203907702971),(76,2535581006037317224051904484605958),(77,13356212885382383886439),(79,1342132618984276011),(84,10404224894390134603803),(86,1144052858447970397),(89,106663500800151),(90,136904634491092),(91,837767947586076827),(92,7158138430403755819156),(98,17046683769),(100,10182981046451145187346),(102,1139541013356257449),(105,113262516986030),(109,14027440332),(110,116558635663509),(112,1252017190694215698),(114,8486430116046624325785),(119,819742003801809042),(124,9372081028507381432372),(125,1076489519061647518),(126,131407411994782),(127,93090424327064095132295193),(140,990912328102043805),(142,7383678546518012194749183076696100),(146,76168968220261088685293666),(147,122060489179322),(149,846779546229620895),(154,106665380077737),(161,124522753891449939326877716),(162,1085494515132055716),(166,815249399894753432),(167,9445868003151207448752),(175,12986931216839401267231),(176,1270064574820999191),(179,15385070979222629425188),(180,115463853326510728799469599),(184,1153043013259624600),(189,105014032015496),(197,1297054836638056472),(198,9150665994297548857451),(201,88521290514584),(202,17047683198),(203,104465886945443),(208,139650057699387),(209,128451984121095870547787811),(213,100617462022292),(216,8781713157805590405283),(217,71939794188730202393526444),(218,815246651652620424),(220,15237474504785585840163),(223,4326747475466501712712138131430251301357879300),(227,10773132750418941878306),(228,2974053),(231,1715941283123912759),(232,94569275629730),(233,98967322140834),(234,103915929772194),(235,819750800968704162),(238,33852800861986789043453958),(239,1612358492499599401),(243,10846928735012546469922),(244,10847144907794660253730),(245,10847144912193109418018),(246,63140905975311754404091089074960515076),(249,855784546259771545),(252,1148518522038804630),(253,128107803214021),(256,131404995747998),(257,1035923583082487970),(258,1035927981531652258),(260,500954797045618510128357145979593173368836),(263,1657386792661917765),(264,752757008528485587979675664392),(267,77077692010589831262847148),(268,28685292827509674815923575552947507181664432521234),(272,8560329705974935371934),(275,999899734268461207),(277,130303403532450),(281,139652204839033),(288,52178243255081260602010120081843200026),(290,4686036005155095937084),(293,8855513644349353476263),(294,1860040527677186101),(297,959370086870974617),(301,1342130966160039973),(303,1148521271623344298),(310,1080961229026320552),(312,855786745484386458),(314,1080961229026295973),(315,1062952328142102692),(317,508967238213738569),(318,571996610686721521227194974366),(320,1058466322647048375),(324,115463336817676664395079716),(328,563016477834649641),(334,9445813933015496458400),(338,8892375605648972603550),(342,954862088324022309),(344,1720444884228071486),(346,1369121227842879528),(347,1369155862660497452),(348,1369155862660481064),(349,15704465514),(350,13577312604388932247625),(351,1040455772025512107),(353,72846562137745039782396073),(354,8892402629447102455981),(356,77077876491556762013655195),(359,7822266263500544499864),(372,70126220951323579547713698),(376,1044962120767660190),(378,1058453127299514548),(396,11476992165),(400,17114652855),(411,819754098429468729),(416,1932095923363119136),(419,1607847196761096265),(420,948299853193923863182257569851),(423,6369414459848786694579663816376346),(428,38387453542908282603651134),(431,52177918696914427649436388845980712978),(449,140204713009365),(450,13691756731),(452,7527113854721228750996),(453,846779546229661850),(456,68726657818669),(460,1157562005646704694),(462,1153060608666935469),(464,136353669906501),(466,118477608298068373619736582),(469,1720444884227678255),(487,9371999915327724838936),(488,517250301749840553624015223829512690122756),(490,1148531167496429742),(491,1878057675569782834),(499,77380144857965714686623917),(505,1878046129221296178),(509,120960977551519),(512,8670893063630996660410),(521,33070154573203964195338958588485237834499903291426),(523,11953868503918762827842),(525,13691822274),(526,16107118704),(527,1657393389933281353),(528,14228750533),(531,17115291237433247915540746219387142148),(532,1468216364308684866),(534,34156213174257078814285865),(537,3320792278522405650501),(538,69827377897575),(540,1765437995051483176),(545,1715923141249335328),(547,17780270328602092265278209970992627716),(553,1053964373293850778),(556,9298239979326844829757),(561,1630372891680661578),(562,37782916783066031587999818),(563,1153060609539662011),(564,138554169589859),(568,116560783286356),(569,195719647174733),(572,8892389116999288594608),(575,71939757254718455763452074),(578,1058472921193373862),(582,128108340142277),(585,111234383782268798545707087),(586,1657386792527847503),(587,37782326334113491792052244),(589,172879228499638258845803380607088704225286),(591,14094924830806597296166),(594,1712331),(595,14027423943),(597,9445818463007429722288),(598,896344759624742164810521477194),(602,128657760411802),(608,12396716465226540220488),(609,4612172458870298001482),(610,819753549076562071),(612,1333096279584350225),(616,14757800629119163580434),(618,1058449279075770522),(621,13577312605488510918749),(622,1663173),(626,117111142907997),(640,1736825),(655,139104932823227),(656,130857655902378),(669,7646782895129759473395760938139652),(674,1711436583582212125),(675,1765453939715137602),(683,136904030453947),(685,136905037144261),(687,1121516718034165913),(695,9335034388832285180068),(697,614074481177551579073395228692),(699,209463877877798),(700,195728975388740),(701,140754603090127),(702,140754603008190),(707,14765695179),(718,115461787854225593565413470),(719,1144042955796766823),(720,13171245517045613633572),(726,16107864176),(736,419248481291501684398401637844056799313924),(740,71939609680759268010377362),(741,918838790139035802),(742,70126220951332925597876386),(743,77380144830941917496344751),(744,4686036005156035461211),(745,117111142949011),(753,77682376290324982141395107),(756,1612349146650714147),(758,1603343596932210761),(763,7343049350197241128486661276581930),(767,16712081639),(768,122610244935854),(769,4685936919366223913033),(778,140754602934459),(782,12282175583),(783,63140905975321729185755990396451733508),(786,76171182144862937220292803),(792,4685968442364458041376),(794,120960977641658),(795,140203773485279),(796,14630469717),(797,1153060609002799285),(799,138554573168874),(800,1720444884227596335),(801,1135039062928777288),(802,117110673219737),(814,10182981076687983411221),(828,37783101313565410609201212),(831,9372081028507381202968),(832,8670811988391068295322),(836,140203773485214),(838,13209003790334295916614),(839,1612350795918270511),(840,112161730027669),(841,12752183443),(843,572019282264277054),(844,628946084214071732561583390922),(852,9372081028507381694548),(853,1153024871250673839),(856,918838790138970266),(858,9445818463007429484711),(860,116560783286393),(861,1053937981793280162),(866,231453774987314),(872,121510330736788),(875,140754200436905),(883,1333164457022914577),(886,9445872496306011209884),(894,4685968447312394436646),(895,115457101728133599696740407),(896,13020618931),(897,628946084214071734210850930886),(902,140203907596463),(910,16980582641),(915,14351864145614343290884),(916,202317723713553),(917,14499438098204019703812),(918,1769969080590188548),(919,14647012050793696116740),(920,14794631044877875544068),(921,15089787958356128956422),(922,4612194985665668808784),(923,3449189),(924,19932323896),(925,3547433),(926,229253677752355),(927,70729171052474814881349786),(929,208915598319661),(930,14315015698961427202052),(931,140750240325787),(932,14610163604140780027908),(933,14794640053176776130566),(934,14942204997467551956996),(935,130869614444426742494085140),(936,14351918195407746891782),(937,3416427),(938,14610172612439680614406),(939,124825206662251983023669283),(940,130869835760325128897200163),(941,1085471976418779296),(942,3252501),(945,3456766604104390090580079209756419800803966982),(946,3186971),(947,3219739),(950,127243058301481241373081635),(951,126034132481866612198375459),(952,1711436585461260333),(953,486442641329258546),(954,3318049),(955,209465488662590),(956,15052948534298516406290),(957,14351972259497553444882),(958,233103042428978),(959,3121467),(960,3219749),(961,1541591888941272553707278082113540),(962,3186983),(964,3252519),(967,3449129),(968,139100369076372),(969,1062978719843999914),(970,3186987),(971,3219755),(973,92367097372725),(979,1116958684661334040),(980,12765570287405265018909),(981,3449141),(983,3383607),(985,3449143),(986,563012082405703716),(987,104465886994595),(989,3383611),(990,3416379),(991,208915598368797),(992,3383643),(996,3187007),(998,990912328102273181),(1000,846779546430947482),(1001,3416411),(1003,3219781),(1004,3252549),(1005,4612194985665668710460),(1007,16913170556),(1008,3252551),(1010,3187019),(1011,3219787),(1013,140204444598459),(1015,14315177848892333588552),(1016,14462751801482010001480),(1017,8523418178686975017108),(1018,229254751731762),(1019,819750801170038951),(1020,71335294344902343807885467),(1021,12215058486),(1022,3449173),(1024,572019282264440900),(1025,1053963273782337690),(1026,8633895939906193498153),(1028,93095405637018588191014948),(1029,11437526295343385714710),(1032,3514721),(1033,140204712902839),(1035,544994935116857380),(1036,1153024870512304281),(1037,3481957),(1039,1085496718383702214),(1041,139104395681968),(1042,15168135351),(1043,3383659),(1044,131951596871792),(1046,3481963),(1048,3187055),(1050,1896084170183860260),(1055,139104396075196),(1056,138553297895597),(1057,227055728476210),(1058,67405768890801585246396599),(1059,1603350193733214249),(1060,14094366441079263076446),(1061,1071985919098699949),(1064,563016481458847800),(1065,7971157823259966379557825250639876),(1069,563009333962121289),(1070,1058468522677149899),(1072,16711999657),(1073,815249400364548244),(1078,4686036006805235810396),(1079,71939757254721205549359317),(1084,2089209),(1085,15772115107),(1086,1603343596931948585),(1088,132507192090782),(1089,1896143550926069858),(1090,1896077572711030825),(1091,1085494516071678121),(1092,14056842373115293614154),(1093,139104932946133),(1095,202318529044497),(1097,11363757365882918445097),(1100,15503646883),(1102,1711436583582261301),(1104,4464382312605236477972),(1106,76171182144862937689981130),(1107,579387977797812130688010534940),(1108,1135043461243666541),(1110,12765570287955625025562),(1112,572015983461122086),(1114,16107044889),(1116,120960977592474),(1118,131407076188357),(1119,67405768890801585246396594),(1120,1153061708111864030),(1122,15436652694),(1124,1085496718383702182),(1126,37782916629923850497703956),(1128,4612194957624632320041),(1131,76171182144862936817508547),(1133,136903896236201),(1136,1080993118420090992),(1138,1720444883556851791),(1140,195720250826797),(1142,15168086163),(1144,14295793821),(1146,1720444884228071515),(1148,623994324019973666871531036858),(1150,69288544848913866158778558344990072848),(1152,1711436585125765173),(1154,210015244574799),(1156,11363464597822077575204),(1158,8781690601870007148695),(1160,810737553594581141),(1162,14647124667723489001476),(1163,986405428933107859),(1164,100617462005913),(1165,594281949503504287544094998620),(1166,2040049),(1168,140200283398310),(1170,11437553315291949621286),(1172,140200014921894),(1174,70730351788226114873680031),(1175,99516339658888),(1176,139104932954293),(1177,855787295105867929),(1178,12483493946),(1179,1736856),(1180,14228324425),(1191,71939757146614470708412578),(1214,8154447286008286716073),(1266,117111143178393),(1267,815249400431665300),(1268,13289054361),(1269,1071986469458452675),(1270,3121509),(1271,11363460092572981239833),(1272,14462598659850004201478),(1273,1468216364308684869),(1274,1582191371073917402547305542893572),(1275,2089281327771555914135819929124868),(1276,1720444884026351671),(1277,104466155479194),(1278,100066833408057),(1279,9298280526566965584008),(1280,139104127639708),(1281,2761035),(1282,188186834760201105790816354310),(1283,1062978719374139562),(1284,188181697009966716149051817988),(1285,14499483139698522718212),(1286,12961453745653626024509715028163739652),(1287,1071985916682657955),(1288,11363464596172608577555),(1289,1040445327000658083),(1290,15772475570),(1291,93695551328666912121307177),(1292,855786745283059872),(1293,66499000599488435621978266),(1294,8670969634170376511647),(1295,3481959),(1296,1459212463790161989),(1297,3088741),(1298,1148557009375445199),(1299,1711436583984914485),(1300,14130701413051953242153),(1301,107603105867361763047284804),(1302,11363739314099469885459),(1303,1342104578082299938),(1304,140754603040951),(1305,1630371791967707210),(1306,1085496718316355754),(1307,1630365194897940522),(1308,1071985917487964323),(1309,918833841128571028),(1310,1044962118888398984),(1311,8486398598546350866581),(1312,8523413689382609649859),(1313,9335110951675620638893),(1314,195720318345252),(1315,1603335349118509092),(1316,3383655),(1317,11363757331797856657444),(1318,140754468831413),(1319,140204713017525),(1320,38387453335714659312222246),(1321,195718640336932),(1322,1035949974784229528),(1323,140203236384958),(1324,140204713017564),(1325,14295793757),(1326,3088681),(1327,195719982514212),(1328,13208364209366475857993),(1329,208915598630972),(1330,3088753),(1331,544996034964029478),(1332,3383679),(1333,99740549559793661095010370),(1334,38387564223372723652878391),(1335,2072825),(1336,4464364296557258113044),(1337,16980213949),(1338,8486258948471169884200),(1339,1044962122310926447),(1340,9335137999111505379481),(1341,1153061707239243950),(1342,104465887043734),(1343,210015244476478),(1344,4058747612061388652585),(1345,3416445),(1346,16980517077),(1347,9150409311109021220904),(1348,120960574922947),(1349,129207314800794),(1350,990909028762050713),(1351,3481897),(1352,4464607518428148195369),(1353,4685981960860928294960),(1354,12550856854),(1355,1153054008510062752),(1356,945882304302586260768028016670),(1357,1603350194404778020),(1358,15532644931812305838116),(1359,210015244378174),(1360,25569468472),(1361,544992184458739750),(1362,25703686200),(1363,3449209),(1364,204805),(1365,127006143865001),(1366,3416421),(1367,572023680512278584),(1368,3416373),(1369,210015244394575),(1370,15168102547),(1371,139100369076388),(1372,1148548761762881719),(1373,1153061707843354831),(1374,202867143884836),(1375,2924841),(1376,8781695141208057634985),(1377,1612358493171146790),(1378,196819494158374),(1379,196819964190790),(1380,1612358493171146822),(1381,37783101322573158076080181),(1382,140200014946454),(1383,139104396091548),(1384,1342104577746755623),(1385,37782326334113491792052260),(1386,1711436584051974189),(1387,1720444883556876367),(1388,9371900854832250650687),(1389,11363446581224343371796),(1390,14020606462196490149980),(1391,139104932954299),(1392,98959737905157),(1393,23892639749),(1394,71939794188723605458084010),(1395,1896085269292834854),(1396,12550840484),(1397,855787295038840992),(1398,1711436585461309493),(1399,193137688850243785514731831302),(1400,495455339551440964),(1401,3137917),(1402,4686036005156035461182),(1403,27918278712),(1404,1085495069049110735),(1405,126454038577225),(1406,981901275522916436),(1407,12080586804),(1408,129208120205519),(1409,140754602934455),(1410,14295400541),(1411,4612194985665601691721),(1412,140754468700317),(1413,1144052859521712237),(1414,1085495069048692899),(1415,140204712902855),(1416,1040435979809480854),(1417,8560329682332281020552),(1418,824258248819630228),(1419,126456052408487),(1420,1135026967160651972),(1421,909835989534924979),(1422,470968576149796767899684002923542193684484),(1423,63473212942080005790860637184259653638),(1424,563012082405703748),(1425,4612167960218540089417),(1426,139101912670389),(1427,208915598762076),(1428,1914091971288031279),(1429,70426865783568316243320980),(1430,195720653922372),(1431,208915598762044),(1432,108208232837426736717086790),(1433,208915598770261),(1434,1603340847549096009),(1435,1612358492768493606),(1436,1657386792527667248),(1437,1657386792662171721),(1438,4686035994707386359861),(1439,1148554258247311480),(1440,1135039062928777301),(1441,209464213651492),(1442,1612358492768493638),(1443,210563725279268),(1444,1053968769662468258),(1445,128656686538949),(1446,195720318378020),(1447,959370086871089305),(1448,71032730740510171787002023),(1449,1139532766214004938),(1450,1720444884228071518),(1451,886436100600804864116411654242),(1452,11946778787),(1453,1603407919570575428),(1454,106663500783767),(1455,1612349146650828835),(1456,32644797429120939409686569),(1457,1157525721494790280),(1458,102266259726501),(1459,1071986469458731210),(1460,15436701895),(1461,138553096568925),(1462,3449191),(1463,130857454854339),(1464,13208364209366475661353),(1465,102266125508775),(1466,15504007314),(1467,1603409575146987618),(1468,127244054709397895025958953),(1469,1153060608667197621),(1470,72241988714110318246510746),(1471,14315182367881767813124),(1472,15705358435),(1473,4685914399168258334775),(1474,1085494518957334697),(1475,1603340847884443689),(1476,544997684500004920),(1477,140754603090095),(1478,126038375449184045097173028),(1479,1711436584052023349),(1480,855787295844262058),(1481,8670987650768714547362),(1482,4169446102448839639090),(1483,886436100600791353317529542754),(1484,9445800440359629987992),(1485,15436628118),(1486,563016480049299512),(1487,563016481123303480),(1488,209465488818270),(1489,4686036005156035477596),(1491,15168004259),(1492,569483248557709473859642834972),(1493,104465887043750),(1494,544994935116832809),(1496,9372081028507381448758),(1497,10805797016),(1498,3137905),(1499,38387564232380472663433271),(1500,126457058943127),(1502,1711436585461702748),(1503,139649251500085),(1504,4612172461069388365874),(1505,959370086871089299),(1506,3481969),(1507,1004402782663532693),(1508,572019282264440905),(1509,15503966403),(1511,4685981961960171487302),(1512,4612172440176251281444),(1513,1751954682080706564),(1514,117110203416724),(1515,7707625162205517230153575222607876),(1516,210019539738734),(1518,8228144178215949582486),(1519,140754468700347),(1520,1657393389933281360),(1521,851249057170686008),(1522,15168102581),(1523,102266796671027),(1524,14020660531782445146172),(1525,140754602934431),(1526,17181958379),(1527,12482945082),(1528,14228602938),(1530,126458737164507),(1531,99517077889177),(1532,100617260621977),(1533,1144052858447954015),(1534,4685936917166395187255),(1535,139103053717676),(1536,544968543952085028),(1537,1564831),(1539,1896074272699867186),(1540,131957302050973),(1542,11585127268431583174682),(1543,1040435979809603753),(1544,107606351922296704683540516),(1545,3121521),(1546,1004406083547381919),(1547,196819964190758),(1548,1080980467190964308),(1549,8670987641972017627331),(1550,14021182889409192509548),(1551,94904624722236330264117295),(1552,563016481458839608),(1553,15704342553),(1554,778311),(1555,13208364209366475890755),(1556,76472601713314080195051666),(1557,1058450378654703779),(1558,1720444883825385566),(1559,1720444883825385563),(1560,1058450378587398298),(1561,4686036004055584063548),(1562,208915598770267),(1563,1053958868621434964),(1564,2031768),(1565,15772180658),(1566,8670825501939333480623),(1568,129208119943349),(1569,5152326322788406913863808940851399),(1570,5152326321881675633144492010799299),(1571,14020606462192798892090),(1572,69822948220969),(1573,1657393389932978224),(1574,1135028616763637933),(1575,115463853326510728799469615),(1576,210015244214303),(1577,210015244181535),(1578,11437481256048577101871),(1579,55012766377003427652223028),(1580,1711436584051974173),(1581,208915598319645),(1582,8781713157805590569165),(1583,132507057873052),(1584,15772065955),(1585,9372026984762298851546),(1586,17046896766),(1587,1720444882952609847),(1588,131957099831405),(1589,195720318378052),(1590,76775128478272846137155742),(1591,999919528095088794),(1592,1711487719396319340),(1593,13135225823437870047300),(1594,103366643867802),(1595,13355951675504417628234),(1596,115461271264294843655634998),(1597,115461271264297046370148446),(1598,1135028616763580572),(1599,1053962167961600093),(1600,13020446866),(1602,100617059377302),(1603,860287595661549730),(1604,8892402629447438123164),(1605,8892402629444485013660),(1606,15772082339),(1608,112162736890010),(1609,1144034160576274525),(1610,89464975092337560468619289),(1611,11275280424),(1612,9297996782744386895935),(1613,117110136520861),(1614,8781505959233624285350),(1615,15121510078609214046209153087049875460),(1616,140202699415726),(1617,13691838661),(1618,117111075815572),(1619,824258248886730900),(1620,11437260581316170539046),(1621,819754099503210553),(1622,1693453527530406009),(1623,8781690615065019236521),(1624,3858156880637391879129872562009310750438457350),(1625,229255087276082),(1626,188180185373013794954013704196),(1627,14094370921041806483550),(1628,8486358058452586397846),(1629,14698463391),(1630,1878054926186668085),(1631,202317723713613),(1632,140754468823253),(1633,419241834482153723785581903619685368332292),(1634,8781695141207789322393),(1635,61146779990770794055744428843531812868),(1636,210015244656719),(1637,855786745685754026),(1638,124807321936022),(1639,21103076649220553042591711637287256068),(1640,1139515171880190122),(1641,855787294904623264),(1642,11437553315291949621270),(1643,8456454161),(1644,131957099675729),(1645,15121652085187000624538223610226065412),(1646,13208440772759499759657),(1647,1148557005751206058),(1648,104465887019161),(1649,846776247090700436),(1651,1878059874593038386),(1652,14899667097),(1653,139648178307145),(1654,188185324230183448801647394820),(1655,126038375449184045097173033),(1656,810731503931039785),(1657,1080992568865448047),(1659,13577375657532561645641),(1660,8781708649257691111597),(1661,16644735096),(1662,1486237360290619461),(1663,128650444644424),(1664,14093884491596361588791),(1665,1153060607122931818),(1666,16912679036),(1667,1022595298863129988764095176786),(1668,10201243672),(1669,1080995317913796767),(1670,12175328514744127152194),(1671,12080291892),(1672,7018411948854286449054533474811925),(1673,8855509136350269907053),(1674,14093884491596093153335),(1675,229256563843149),(1676,14021128846211247677481),(1677,128657827389637),(1678,1153060608599883932),(1679,136355146301539),(1680,117572721930475793989894150),(1681,11585118262331840045098),(1682,1333096278779002897),(1683,1603340845535633449),(1684,109411771653785653128945743),(1686,9408897926320587399322),(1687,14647174186978827886626),(1688,13208364209366475989071),(1691,9372026982009962094644),(1692,1657386792661884976),(1693,9482747967304061100168),(1694,90069069184355891866329122),(1695,1711436583985127484),(1697,1878054926387961875),(1698,140754603065527),(1699,8486326530506013032598),(1700,1801489334609272867),(1701,12550856857),(1702,7822239241349198676025),(1703,9150639029325103300719),(1704,846777347407716521),(1705,14295867540),(1706,1148557009375445182),(1707,195717969240100),(1708,208915598368813),(1709,1720444883825385534),(1710,100067638714425),(1711,115460902113240587350884446),(1712,1148518522240155807),(1713,1121513417351569544),(1714,1720444882751307807),(1715,116560447348790),(1716,9150395774467387613225),(1717,14698143894),(1718,1153061708111863998),(1719,1062978720179380399),(1720,2433861836607928409737972631427313985704641059885557006340),(1721,111232391533909935412068392),(1722,886454532439454422123831173156),(1723,98966449619093),(1724,10847144907794861588519),(1725,17114800363),(1727,1153025970023932053),(1730,38387564223372725196677199),(1731,581901642269126190886332645527),(1732,1153061708111470767),(1733,68312537042488852502577347),(1734,15906414786),(1735,995399983804268701),(1736,23891640325),(1739,13020602547),(1740,9335137998565105336489),(1741,1076482920313839767),(1742,9371999958213174616116),(1743,140204712976559),(1744,1603350193397932105),(1745,1139539913106489500),(1746,855784546461147305),(1747,1153060608600146101),(1748,9371801773990242074683),(1749,15906611389),(1750,71032767543893887709749302),(1752,1878060973500547109),(1753,8670969634171584471212),(1754,1067474072261460123),(1755,15435874389),(1756,886441843551989962457528729658),(1757,13577884630811042218090),(1758,195720318345284),(1760,9445818464107210014889),(1761,113261980008599),(1762,107605761446326966176481300),(1763,120960574726297),(1765,15235383493),(1766,4612194985665668800585),(1767,9372081028507381481530),(1768,13355938164705535516714),(1769,126458737156282),(1770,927842140700426390),(1771,1711436585461702741),(1772,25502392397),(1773,195721459228708),(1774,1603350194001715241),(1775,15052921508301967499330),(1776,139104395952309),(1777,126459072594119),(1778,1058467972988494019),(1779,1720444883556614191),(1780,1720444884026318895),(1781,1720444884227645487),(1782,15168135349),(1784,9187528014422650347573),(1785,208915598762075),(1786,103366241173541),(1787,1878100562362212459),(1788,4686036005154961473596),(1789,878300893853974677),(1790,1080966173539803194),(1791,1468225710895726663),(1792,210015244501039),(1793,837768498012176421),(1794,17114587310),(1795,8117553791813284987029),(1796,4605276765550311644441555680910001317462802438),(1798,4686036005155968368732),(1799,38387453497865138430525490),(1800,314470019054511214022663528498),(1801,13356212885382383886434),(1802,3121499),(1803,1144016572014460980),(1804,11437553315291882373142),(1805,1873567271356948535),(1806,878301993499820183),(1807,1657386792662171727),(1808,136901278638132),(1809,17046683733),(1810,122058811130009),(1811,9372026955617991974970),(1813,127008492601497),(1814,932356736383549611),(1815,119860459299015),(1816,16712081577),(1817,128653061988458),(1818,9372081032906099441784),(1819,71335294344902343740719266),(1820,986405430141468826),(1821,210563859537958),(1822,628949711433734454281432170556),(1823,819742003801809045),(1824,9372026955621683495024),(1825,9335124487216131555484),(1826,130304276013204),(1827,959378882964111513),(1828,846776247359185044),(1829,1148554259388022904),(1830,959366237238042777),(1831,121510733455532),(1832,107605761603952953134563373),(1833,269893900405549592242462785540),(1834,102816619577510),(1835,120960574849045),(1837,132507192058014),(1840,1058459173606678686),(1841,563016479982190648),(1842,208915598811227),(1843,15906545853),(1844,13691756725),(1845,7158151949999670575255),(1846,1040432131183288470),(1848,1139527815861182617),(1849,127006949154995),(1850,229256563884123),(1851,127008827957394),(1854,1148547113099706558),(1855,1040440927007817886),(1857,7342702750563246543845719276347490),(1859,120410818715801),(1860,1076489519061254295),(1861,113262516953269),(1862,8707921670213134147747),(1863,1135039063399309484),(1865,1144046262788341919),(1866,1071983720075387046),(1867,100617260679327),(1870,9372081028500267327591),(1871,127006948999314),(1872,16107044949),(1873,855784545655709849),(1874,9408717783985095516313),(1875,792726454291169432),(1876,104465886920857),(1879,1153060609002479789),(1880,1153022121666224288),(1881,1612347497383321641),(1882,1135019818724311220),(1883,120410818715796),(1884,842270998262964375),(1887,102264782921786),(1888,107602220121856116385284149),(1889,1144028117624897718),(1890,986394983572717723),(1891,139104060407995),(1892,10201538577),(1894,129204562968722),(1895,1040435979809603759),(1897,824257698123431988),(1898,5152301546758361939615233331830842),(1900,126454038732902),(1902,15503679651),(1903,122608030015637),(1904,69521056619344413252550694),(1905,1612349146919657510),(1906,13135216819544397938756),(1907,11585118262331840045082),(1908,1117009818194190514),(1909,9372062984418702459000),(1910,9372080998817211940988),(1911,113811936993429),(1912,122058005766296),(1915,8670969634721742938274),(1916,1062978719843868847),(1919,138554573144173),(1920,8707921672961711882405),(1921,120960977461407),(1922,1657454962584436816),(1926,9372081025201866506308),(1927,128657088520298),(1929,1071985918628880557),(1930,1711499815500619836),(1932,8117553791814291906722),(1934,9372081028507650130046),(1935,9371900854832117121145),(1936,139100503318676),(1937,960756323050346804231322861572),(1938,995395035397914781),(1939,120960574906516),(1940,9298212981914779746415),(1943,122610244763810),(1944,9371765743541136859193),(1945,52178243255081260601996605983754985491),(1946,100617461989524),(1947,1612347497383387183),(1948,70730351792736861527957666),(1949,970579147049783329211019296774),(1951,4612172441275964235802),(1952,102266595188891),(1953,11585118260682169860122),(1954,1603343596663513133),(1955,14832672962),(1956,199567937781810),(1957,16912449657),(1960,1058466873409659034),(1963,14967070894),(1964,120409812222110),(1967,13020651699),(1968,15168192699),(1969,8707921672961711890605),(1970,8781708649257691013290),(1971,1135006073419169829),(1973,12483239994),(1974,1144050657277673640),(1977,15385080012813586153514),(1978,1058454777103835314),(1979,990912328840593594),(1980,103914654646424),(1981,106663500767381),(1982,108864671596693),(1985,15503630499),(1986,15906537669),(1988,9408879933363896836265),(1989,114856808138313647308800092),(1990,12214509622),(1991,115461271246282647860666462),(1993,102816619552937),(1994,1062978719843958959),(1995,13288808595),(1996,1116992771199557683),(1997,1657386792661942317),(1999,15503966415),(2000,103366375415972),(2001,873797844385079445),(2002,138554573168797),(2003,8707921652069178908836),(2004,120960574529689),(2005,927842140498935961),(2007,4259929638372363518329334689455885696635027460),(2008,8633913994994082898026),(2009,8855274923878597517424),(2010,13577366650333441122352),(2011,126458804101314),(2012,126458065264742),(2013,15168192695),(2014,927842140230459543),(2016,8117553791813754970268),(2018,1135039061720694877),(2021,7010609521506867404949),(2023,1053958869426716765),(2026,117110539198617),(2027,9372081028500267327595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474881 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1c174c2e705d1 0x2ebe0738d6a974b 0x2eee3638bc316e9 0x12b434e84bf0865) (w 0x2db43a9883d095b 0x108c5648af11042 0x142c2b08d8509e2 0x278c79489d509a6)) (q (w 0x29bc4ed89cd0022 0x2f1424984ac9593 0x21c443a8b6d0ea6 0x2754424880110e6) (w 0x2b244ed89cd1e52 0x444f184d30a16 0x29bc77f8b8114de 0x30b46128b44895b))) (q (q (w 0x190c6dd8b3b1392 0x26aa424ceff19e6 0x275c4ee89cf057a 0x2db45e28a691092) (w 0x1b74432886710be 0x3bfc25684e30a5a 0x1b5400f801114de 0x218446d8a6f0c7e)) (q (w 0x12b62af8cea857b 0x1ea2424c2bd0bc1 0x16c5178567099e 0x1f743ca87510e4e) (w 0x13bc5884a2f8faa 0xbbc2e444ef9d3e 0x5fc7d5820105da 0x8064f4843119d2)))) (q (q (q (w 0x3eaa277c69309dd 0x13bc0bf82010d8e 0x80667489e90862 0x13be5ba85c31f2d) (w 0x183c7b0842f0e05 0x21946ee86dd13a2 0x17263d687ab1036 0x41c24381510ab9)) (q (w 0xc0c05d84e709d2 0xcb44ed82d30b92 0x13bc0e182011306 0x361c31f45c98daa) (w 0x3d646c582bf003e 0x3d8474f8bcb09ea 0x29bc5d789171dba 0x1722349c6d509de))) (q (q (w 0x16b434989bf0a66 0x29bc4ed89dd1f66 0x25bc43089590096 0x12c69d85ac8b93) (w 0x17262e486d310c2 0x17223d6c0e31ced 0x1d433545c990f2 0x127c0ee491780e6)) (q (w 0x21c4106816903be 0x7843c687b11042 0x164c1968cee83bb 0x874193449f85a6) (w 0x17242f080e916c6 0x246a3c6c9830da6 0x138c689894f0a5a 0x15847978c630806))))) (q (q (q (q (w 0x33a44f488c5190a 0x1b1c2f0887901d2 0xbbc00e82eb05da 0x27744c1878d05da) (w 0x764ed85c910f2 0x374c42e886f1f81 0x2db45ab42ed8d8e 0x1b742b0886509e2)) (q (w 0x393c7b1860f1746 0x1894324845f0a5a 0xd7407b8a1885df 0x180446284190d22) (w 0x2fd427384e30a52 0xbcc640845f05de 0x37e2177c6c710f6 0x18d41d486490a5a))) (q (q (w 0xbbc4ca845905da 0x276c4ee89c90b26 0x762e48879003a 0x122c3028c430e05) (w 0x13c2176c55d08fa 0x1812177cc63117a 0xbbc179c8d71b1a 0xbb427182ef89ba)) (q (w 0x172443c86c7003a 0xbb629985d0803b 0x212477f8cf3137e 0x23142e945d193b6) (w 0x238436440e381c6 0x174400e85c901c6 0x7643c89dd0b92 0x174600f88d71b19)))) (q (q (q (w 0x35c51d86d11b8d 0x762e485e1003a 0xbba179c4dd05e5 0x274407184e911c2) (w 0x1bec4388a83164e 0x26fc1ef85650746 0x14b42a68157044a 0x3540c884e7020e)) (q (w 0x276c36a85e1003a 0x172443c89dd14de 0x38e06b8f34803b 0x16b2112c04b1ac5) (w 0x39145ff42ef803a 0x16b606b807d16f6 0x172603e848b0dd5 0x85e2d1884b042d))) (q (q (w 0xf840a8827900d1 0x1bac2e9c48b07c6 0x3441378c288c03 0x1a460aa8bff0a96) (w 0x1c0e55a8c8d1901 0x2ce23c6c8ed1d99 0x3284278486f9826 0x23861778940917b)) (q (w 0x2cea2cecbfb0b39 0x5c07748ed976a 0x5e00b812881df 0x320200cc0190251) (w 0x2bc640409d813a 0x2c60588c80815f 0x3202067c0cf1901 0x3ac64040cb8196)))))) (q (q (q (q (q (w 0x4860908c8081d7 0x320208dc11b1901 0x1a0c5b340d181a2 0x25061718ce08253) (w 0x3222340c2eb0d01 0xb9c4f34a198ce2 0x279e2cd8d2885cf 0x85a424c8490051)) (q (w 0x365c73542178d06 0xb260bc82c8956b 0x3112564c7011ee9 0x164c2494af18022) (w 0x82602c82088927 0x3732588c4bf13b5 0x3a225abc6130c9a 0xe9460f4b6382fa))) (q (q (w 0xb6c397872b0eaa 0x1dfe3bf8d2296cf 0x6f44294b759202 0x214e39685b30b62) (w 0x3eba5bdce651329 0xf0c1f04ba39a2e 0x2f2e53789989787 0x21e448e89911c4e)) (q (w 0x2f6e07588c4979b 0x263a5f9cd970d91 0x263429685330c6a 0x138a31acbcb17de) (w 0x31840684bcb87fe 0x1b242d280d097df 0x89244cc2e31132 0x2f3449a8bf590c2)))) (q (q (q (w 0x349c0b48a0c980b 0xdec39b87b314d2 0x196c432885f06f2 0x1cd46238ad30cb2) (w 0x26647018dfd097e 0x266c391871f132a 0x241c46988790da6 0xcb45f38635112a)) (q (w 0x2534602896312ee 0x8044c58bcd10c2 0x1c0a31ac935179a 0x18d45f847038b46) (w 0x2a6c17c86de8c6b 0x164c5568a830fea 0xb3425286b691a7 0xf9c5b949358bb2))) (q (q (w 0xb4c0b443e79192 0x6f42da4a0d8662 0x2f9c19888a0979b 0x258c31a899712ee) (w 0x2b5c3338d30980b 0x2cc0ba801895af 0x2cc0ba80168167 0x302e48e88a88167)) (q (w 0x22a6454891d1dfd 0x3752609ce8b1281 0xf040094c1f85c6 0x185c4d14c25877e) (w 0x10bc218803c9853 0x30fe24180da807b 0x13c407387ad0441 0x72c0a247ad89ea))))) (q (q (q (q (w 0x31160d086349887 0xa22614c5031851 0x14f462c4c478386 0x318e0c1858e98b3) (w 0x31a436c8c291815 0x23145e384f09817 0x28fe27384e3147e 0xa562df82950b75)) (q (w 0x296a2dfc4871b95 0x2a0c2d886dd0812 0x38c44a54bc7955a 0x21cc629861e9853) (w 0x168c4124c6990ca 0x1dfe3bf8b8e9903 0x3cea641c0191ebd 0x106c2744c898cae))) (q (q (w 0x2fca20dce3f1c3a 0x31e2647c5c3085e 0x31e60e1830305a6 0x2aba56ac53315a9) (w 0x3cca650c6590ada 0x2822672c0c90016 0x1a7435382610516 0x286e0918a1a99df)) (q (w 0x149429484af0025 0x2c6a50dca1b0716 0xba422f842f03f6 0x7ee2d186c91b2e) (w 0xc2174ca831cc9 0x14a445c80131e06 0x323477b8ec50d02 0x3a744e64031904a)))) (q (q (q (w 0xbac61d803099eb 0x1c0c6468bda8063 0x381c75b4d2989c6 0x34a461d845f1f82) (w 0x15840934d2985de 0xb8c3248459048a 0x277461d845f1e26 0x13ca093c9db0022)) (q (w 0x32340758ac91f6e 0x152c72781270e06 0xa02093cd290a5a 0xc609380310a92) (w 0x3c72093c8990355 0x34da0d5c01114de 0x6ac3da81c3095a 0x257c53789e30a5a))) (q (q (w 0x26ac4eb8595057a 0x6aa140c01113ba 0x29bc31f801f09c6 0x192c4ea41ab8502) (w 0x2382140c9cd13b6 0x21e44e74459916a 0x12b443c859e895b 0x24ea256c45919e6)) (q (w 0x21bc5de459f8a0a 0x34dc4f28cea8e07 0x3c343da84090386 0x257c4d58c931e3a) (w 0x12b42ca85db13ba 0x1166326845890df 0x3f5a437c87910de 0x31e2437c86f10f2))))))) (q (q (q (q (q (q (w 0x26044b680bb065a 0x60c1008d63020e 0x204427d858f1362 0x217c43487ab14d2) (w 0x336436e856510ca 0x268c02589d718fe 0x24fc43c89bd12ae 0x176c43789d51846)) (q (w 0xc0a083c4ad1dfe 0x16443608825100a 0x70c05d87b51f62 0x255c2af896d09d2) (w 0x21943d5801113ae 0x274427d89b10dba 0x201428283ce900b 0x3f3a1e7c9d10022))) (q (q (w 0x3bfc1e7852d09c6 0x176c4d1863f003e 0x116408384ad13aa 0x41e53781070356) (w 0x6ae5ff8dab1731 0x2ce21e7cd9f1c09 0x34222cc2b30c52 0x1b52256c5a50b4e)) (q (w 0x3d1c2744107820e 0x139c2df84e8900b 0x21be068830a8b7f 0x278a381c6130e05) (w 0x275c53789dd1bae 0x156e2ad84e29133 0x399459389c50a5a 0x29bc4f189b90c7e)))) (q (q (q (w 0x22664eb89dd1132 0x18444d58b3b13b9 0x2f144eb89dd020e 0x4a44cc89910ce) (w 0xf2e1b183cb0792 0x181c30584b108c1 0x24ee0bb8016916b 0x106a49fc0cf09cd)) (q (w 0x106e27884f502fa 0x724d1cb8f12e9 0x358c0d08ed5123a 0x12c6328e231372) (w 0x5f446b8c6c803b 0x373427884f50c92 0x1a4c7b089c5085e 0x226431088d10c6a))) (q (q (w 0x1b5448e84ef13ba 0xcb44d586d9003a 0x358c4ba895f1312 0x12c6328e231372) (w 0x7453789e2803b 0x1b5439185e0803b 0x319400e86d30402 0x1cd432488a4803b)) (q (w 0x21925ccc52d0a92 0x26fa41ace65106a 0x10d44dd4bbd8aca 0x2ef65de856517f6) (w 0x2c8426f80a10e59 0x11ac207844c89bf 0x58c4f887e709be 0x1bdc37d8e010cb2))))) (q (q (q (q (w 0x217c53488650ffa 0x137e28986210dba 0x1cb600d85ab1169 0x13a23f3c9a31335) (w 0x31244c747fd819e 0xc924b4c95312d2 0x2e24c7cecf1f7a 0x55c0a9811908be)) (q (w 0x2b437089e28233 0x268e281841682a7 0xd3a532ca650d4d 0x17640144c2386e2) (w 0x3ce468d85288053 0x4446d801c98db 0x31fe61d80d098f3 0x44649ce310039))) (q (q (w 0x22fc778827099b3 0x446324ceb9c9e 0x3c4c29087fc98cb 0x21ec4d58b3b0c92) (w 0x20f443287e70492 0x188472782bd0a5a 0x31942af854b13c6 0x33644ee801d18f2)) (q (w 0x146c5cc47e78022 0x21ec4d58dd3097e 0x393c5cb87fd0b56 0x36f42048b6d0b26) (w 0x278c31087e70e6e 0x152c4ee8861139e 0x336415e8c7918ca 0x2e7228dc011003a)))) (q (q (q (w 0xfc41f947e78a7a 0x2276541889c87e7 0x2a0c1b98b050dc1 0x3702582c89d121e) (w 0x7bc1144b978bb2 0xa60168029019e 0x143c48a8799069d 0x1fd416680291226)) (q (w 0x18842d7852d123e 0x1b84597860f1816 0x21fc3de8a831202 0x1b2c44e890f1176) (w 0x6f40db889311f6 0xcc4481804f060a 0x2ec180833d11ee 0x2ac41b982d5160a))) (q (q (w 0x24ac71880088053 0x10d449541ef90f2 0x247c5418aec8453 0xa6014892303de) (w 0x2a0c36c8b6b171d 0x238407f895883df 0x181a07fc5d70bb6 0x1c8c2eb83e787ce)) (q (w 0x2fa44d985a30ce2 0xd14480860f15da 0x2d454183730db2 0x19c41f3487f83de) (w 0xd144808be90c1e 0x2bb407f83730db2 0x7bc05a887f1506 0x3fe16a83731562)))))) (q (q (q (q (q (w 0xf9e36c8fc5171d 0x1b6407f85a317d1 0xf9c0f780b506e6 0xf9c3918a8315da) (w 0x45207fca8315da 0xf9e12d81ef80e6 0xcbc6918a4b1422 0x1dac4c18c0d0752)) (q (w 0x1d3439880310f3a 0x22ac5318543137e 0x1d0c5978f1511c2 0x2404370847715da) (w 0x1ef45588a8306e6 0xf9a018c0ff0052 0xea45c18d230156 0xeb411e8d2287cf))) (q (q (w 0x323404e811500e6 0x14942b083e71852 0x1e743b5834f0212 0x6f42d7874d0e62) (w 0x1ef416a80250386 0x11dc62d8a630052 0x14b401687430bce 0x240430783730dc2)) (q (w 0x2ac416a88091506 0x1b84296803101fe 0x2a0c4808c0b06e6 0xce436b8952805b) (w 0xb54484830519ca 0x134c3de8ab106e6 0x70c718895287cf 0x1c8c3ce875f07ce)))) (q (q (q (w 0xb444f874d0e62 0xc407f80290e86 0x1b8423b8c5b14c6 0x240460585e706e6) (w 0x289c4df402d9506 0x138c5bb86d48063 0x2ab44e780b50b26 0x218401680110a36)) (q (w 0xf9e0168011003a 0x2a0c1b986d902a5 0x138a016c3e7005a 0xe8c69182310a42) (w 0x54e38b86730e12 0x14b40a986210061 0x1ef407f83730dc2 0x2a0c4808c0b07ce))) (q (q (w 0x6647a1402d805a 0x27d2018c50f122a 0x348a07fc8eb115e 0xc46d8415384b6) (w 0x1b8448087bd05aa 0x27a018ca8306e6 0x58c6918ee703de 0x136406087f5022a)) (q (w 0x1b8448087bd05aa 0x14e4541854506e6 0x1d7c3ce8ce5069e 0x1cf4398874d0ed6) (w 0xa43de82d50e86 0x4fc48084770046 0xc1454183730dc2 0x302c2f38ab106e6))))) (q (q (q (q (w 0x27e16a8a831202 0x2f44758bd31e45 0xa43fa809f067a 0x11dc0118909005a) (w 0x2a0c370813f1202 0x2ac416a8373060a 0x1d7c3a18730813f 0x1b8448084770052)) (q (w 0x3220f7ca8306e6 0x136405181ef01ea 0x4fc0118909013e 0xdcc1828a830dc2) (w 0x1d2204fcab105aa 0x94014853d0062 0x9a41b986e108ee 0xc604f8a831202))) (q (q (w 0x1c5318b2f0431 0x54a002c00500e2 0x2ac08a807302c6 0x1ef416a8b2f069e) (w 0x1d343ce87310ed6 0x1b8423b8029004a 0x2a0c480826906e6 0xeb408a4007813e)) (q (w 0x2c0cc834d06a2 0x1fd40028031000e 0x1d343b5879d0b5e 0xa43de82d50e62) (w 0x11dc04f8269004a 0x2a0c48083730dc2 0x2a0c1b986e10a86 0x6642878006800b)))) (q (q (q (w 0x27c3de8d231dce 0xc654183730dc2 0xd7a038ca830f7d 0xc4003800b0332) (w 0x1cc42d7876b0fea 0x2404370826908ee 0x2a0c1b982d514c6 0x27c01280290f7a)) (q (w 0x117c7af400780e2 0x13a43228c7c8053 0x35c5a78dc70abe 0x1c671189b88063) (w 0x113408585670a29 0xad43cf87e50ea2 0x2ce4039c26119de 0x1044205883b0f82))) (q (q (w 0x2f1c42f86570caa 0x399441a8dcd1642 0x23cc49589c5015a 0x22642f38207116e) (w 0x164c53789e30c42 0x7403889ab097e 0xd1a04fcc9313ba 0x138c2e88b770c92)) (q (w 0x18842c9809f0a36 0x1b5453789e31356 0x1c4649889913ba 0x7600e8861139e) (w 0x139a038cd970081 0x1024515409f81a2 0x3ca434640ab89d6 0x190415a40ad93c6)))))))) (q (q (q (q (q (q (q (w 0x4c22d86048193 0x171c0fe81ff1f46 0x3a2419340f58b46 0x243a08ac5a30baa) (w 0x2d8c27a415381ae 0x168c21785d509e2 0x76450a8d9703df 0x24404686e70426)) (q (w 0x1b3442a8a8f040e 0x13ec445890e811b 0x1e3c41e888f124e 0x242c2eb891f0dce) (w 0x84e103808d1246 0x141448789ff11ed 0x84c537821989f6 0x234491890b0096))) (q (q (w 0x140c485408d840e 0x240c17589068427 0x86447f832d005a 0x188459c883b0d92) (w 0x175c48f890b0096 0x24449382131246 0xb604685a3040e 0xce4481820111ed)) (q (w 0xc9e0468269865a 0x23dc5fb8a011261 0x240a19ec2070666 0xc9c47f833d17ca) (w 0xc9e016808d0b46 0x3d408a85c51c85 0xc245008bf90632 0xe5c7908bf705c6)))) (q (q (q (w 0xcec47b890311fe 0x168c103833f066a 0x248a016c02d011a 0x1322016c02d064e) (w 0x236491833b0e72 0x3d63668a5d1a49 0x1b3208ac7470165 0x84c491430994ca)) (q (w 0xb601686d5064f 0x1a9219ecc0b173d 0x243c48f81070102 0x24c06b85ff1216) (w 0x13403588a70122 0x13c037805100da 0x20601682131246 0x24404986110d45))) (q (q (w 0x1ac453869b020e 0x1bc028806d009a 0x864485433f809e 0x81c0408047156e) (w 0x11e18682131246 0x1a8c040c8851079 0x244049891f020e 0x1b4026806b114e)) (q (w 0xb4027806f00a2 0x1ac45386170bfe 0x1bc028806d009a 0xb402388ff009e) (w 0x229c040833e8433 0x144036804d00d6 0x11c47f804f00de 0x249c38e891f005a))))) (q (q (q (q (w 0x2afc43e40818432 0x23210cc91f0992 0x11e02388ff0102 0x41c3088abd0d41) (w 0x24c36a85d7123e 0x165402381b70122 0x134035802d114e 0x13c037805100da)) (q (w 0xb8c4814047864e 0x20619d833511fe 0x1c7c493853f0e05 0x243c19fc6d30122) (w 0x229c103890b044a 0x144036804d00d6 0x247c016804f00de 0x23fc04089230bfe))) (q (q (w 0x23da040c04704d2 0xb8c48180810666 0x206023826911fe 0x1b4c134cec91245) (w 0x27e438c892a868f 0x184c351883914d2 0x9a42ff891f020e 0xb445380910126)) (q (w 0x144036804d00d6 0xb94483804f00de 0xd1c02382e31206 0xac45da872884d3) (w 0x247c32683a9069f 0x249c38a87211256 0xb4453834704d2 0x144036804d00d6)))) (q (q (q (w 0xb94483804f00de 0x9a602382e31206 0x24ac48f864d069d 0x247a1a3c7150e42) (w 0x1bac3078a790612 0x2440498397068e 0x135c0a983108613 0x16c459787f506da)) (q (w 0x2a0c30b833d0b2a 0x1b340db884f155a 0x13403588a701ea 0x13c037805100da) (w 0xb4023808105a2 0x1c5430040f584d2 0xe8c1d4892b00fa 0x3d449383970612))) (q (q (w 0x1ac01688a7040e 0x1bc028806d009a 0xb944838081009e 0x9a402382e31206) (w 0x243c19f891e808f 0x248c11285ff1216 0x229c1038269008e 0x1b4026806b005a)) (q (w 0x11e027806f00a2 0xb445385ff0431 0x144036804d00d6 0x23fc040804f00de) (w 0x11c47f808d008e 0x11e0d28918805b 0x188435382e91075 0x1bcc66b80910126)))))) (q (q (q (q (q (w 0x2ea4114891d123e 0x1bc0268051005a 0x247c035806d009e 0x2f645d54081923a) (w 0x241c3078ade811b 0x23447f8009170e 0x2b0c5b881d91206 0x2db439b82070b26)) (q (w 0x1ca441c8a69107a 0x249c38e891f0ca6 0x1440168ba90102 0x1b4027806f009a) (w 0x21e4495400980d6 0x24a2004c009005b 0xb8c55b408185c6 0x2461758e54811b))) (q (q (w 0x19e2004c009064d 0x12cc61240938c26 0x54e08d806881eb 0x23ea10cc5a70ff9) (w 0x84c491800910c2 0x84c53789228453 0x8a421a8ba884d3 0x13c037804d00a2)) (q (w 0x247a026c06b00da 0x84c491804d1c62 0x9a4493800911f6 0x261098923005a) (w 0x33ea016ce051c55 0x13638e87211982 0x48408b845500d1 0x3992027c2510492)))) (q (q (q (w 0x237447788e70aee 0xe400887110e2e 0x1c7c4774039806e 0xe601c88f3086a) (w 0xe4028c72311cd 0x23ac28188d48073 0x381201cc03900d7 0xe0417286150d56)) (q (w 0x2c0c00a8e0480db 0xe4369806a80df 0x1ae28288d48073 0x14b446c82f309c5) (w 0x188434d86dd1666 0xe446f85a311de 0x18d434988d8822f 0x21943d98e1909f6))) (q (q (w 0x1a6c01b8035022e 0x233c46a871911e6 0xd601c88df0402 0x358c465832d0065) (w 0x13ec43288d90f1e 0x8044678621186a 0x2362019c03911be 0x165413d883b178e)) (q (w 0x1a6c471810719ee 0x2c0407d40378c42 0x23745d78037006a 0x12c03588c30066) (w 0x81c38c88f311aa 0xce477803911be 0x237c0198861118d 0x1b4c38f80510072))))) (q (q (q (q (w 0xcc28188ea8067 0xd638680128067 0xa72019c03311a9 0x137a01bc3e904f2) (w 0x217c53487c116aa 0x131c31084650dba 0xe600480330a72 0xd341a9813302c1)) (q (w 0xe5c5fb8da280a3 0x3ee14c826c80d7 0xe5c14e80370739 0xd4c12e8d3c806f) (w 0x2943ce87f5181a 0x128c3b18077014e 0xea466a8c4f02d2 0x1ef416d89f918ce))) (q (q (w 0x13d2052c0090066 0x15ec01a41178166 0x39c08040358e36 0x2bf46334161831e) (w 0x75a109c97b131a 0x15fc23f80850036 0x1fda114c60d095e 0x1bf2114c229057e)) (q (w 0x261432981e10752 0x27644e5895b13c2 0x272c5fe898484d3 0x273a136c9e1132e) (w 0x3e644cb42999abe 0x4ae1c0812a853b 0x2c7215fc00913ed 0x187a174c0330012)))) (q (q (q (w 0x1d12184c0090066 0x2450543278012 0xcfe0048748867b 0x1d3202dc00900b5) (w 0x2439843478012 0xcc0048076869b 0xcc004874a80ef 0xcc0048732869f)) (q (w 0x24019875086a3 0xcc004875486a7 0xcc00489f086bf 0x11960198726873b) (w 0x336a23fc0330e5d 0x1caa251c0330012 0xcc00744c98066 0xcc0048762801f))) (q (q (w 0x23e019808e89af 0x13660048033199d 0x26226fc033198d 0x281204cc0330012) (w 0x2452287c0330012 0x24658451b8066 0x2470445218066 0x24729453d8066)) (q (w 0x24019853a8a8b 0xcc0048d208a77 0x15ee0198bd28aef 0x169e0198009193d) (w 0xe9600480330749 0x16be0048033163d 0x33b22e2c00911f9 0xcc0f645d18012))))))) (q (q (q (q (q (q (w 0x240df41ed8012 0x18060048a08837f 0x170230ac0090f05 0x245eb45c18012) (w 0xcc00484268c3f 0xcc00483d0884f 0x19160048cc287a3 0x35c232bc00916fd)) (q (w 0x822339c0090066 0x2424d42098012 0xcc5d1449b8066 0x2457746798012) (w 0xcc0ee46a18066 0x24019885283bb 0x2401984468d47 0xcc0048b66888f))) (q (q (w 0xcc0048a2e8d57 0xcc0048c688daf 0xcc0048c888dcf 0x1c0e0048cb48dfb) (w 0x1ca07fc00901fd 0xc9a004c0330012 0x1194193403386a6 0x1444633861e80e7)) (q (w 0x201c43288730a26 0x1c3618c86068c3f 0x32ac4ad8d691309 0x146c29a833e8e23) (w 0x20ea28cc5190a2a 0xa7442147179ee6 0x30c408c80688e4f 0x48c1b2827108ae)))) (q (q (q (w 0x1ca659789de8233 0x200a0c6c18d13a5 0x24b40bf88bf0246 0xfea043cf5f010e) (w 0x5fc0be88bf0232 0x9c2043c0871ebe 0x21c6378f5f1806 0x299c4e740878246)) (q (w 0x302c36e411993c2 0x25b419889808e57 0x9fc60a472f93a6 0xfec72782491ec6) (w 0x21c50e845f0b52 0x3d5c2298cba810f 0x21e0438123010a 0x2ba21fdcf570969))) (q (q (w 0x309457544538396 0x41c0c644b58112 0x1cc67628c6c831b 0x287c34f8287166d) (w 0x3ed2143c653178a 0xac4320828f0e2e 0x166c329828710ea 0x2f142c5869c850f)) (q (w 0x194c37c8af510ea 0x2a0c5e28c1c851f 0x112a2c5c87110ea 0x11b4286833d0006) (w 0x1b7c36e814104ba 0x67410581e68007 0x2cdc366869f062a 0x219c5b68aa7178a))))) (q (q (q (q (w 0x31dc6e8800310ca 0xd443f6839d0ca6 0xa3c0b5835f0f12 0x136c36e4003850e) (w 0x20b43a988671076 0x194c2c58b550006 0x16ec24c8c768007 0x21cc4388b6d0ea6)) (q (w 0x166c3298d850dee 0x5f426240038006 0x1bac2a98a728417 0xf4c1ea428f94b2) (w 0x15945a989c087a7 0xb2c0b843d58ac2 0x5c656786ef17fe 0xb2e3718fa91401))) (q (q (w 0x136e2d186850c19 0x139a286c2e3169d 0x31322c5cdcb0aa6 0x1b94724471780ce) (w 0x15fa399c0d717fe 0x2ee44624739982a 0x1c040758d468e7b 0x1d1e1d486348e8b)) (q (w 0x111a3a4c7e106bd 0x285a11bc237046a 0x1e240f344478666 0xe7c185474b86be) (w 0x12cc10b439f82aa 0x35b41de8b3f095e 0xb2464142179182 0xb2600886b106c6)))) (q (q (q (w 0x1c2c702829f07c1 0x13c2385c7150e12 0x1c2c1e28e4b161e 0x1d361728cca8e17) (w 0x155a3a8cb1b1ebd 0x10b228fc51f1116 0x10ac34c442d8c22 0x41c3098b3a8aaf)) (q (w 0x155a34cc9bd137e 0x38ec37c45578806 0x10d438c801c8eab 0x21844dd4763937e) (w 0x29bc4e147638ec6 0x1d8e36987230ec6 0x1a642ca8bc71075 0x1a66310869b137a))) (q (q (w 0x167a3c1c6590739 0x1d8c31c89ad044a 0x171c114459f933e 0x1e3e21781ef09e2) (w 0x26ec2d187630daa 0x3d8400e89c3086a 0x267c34c85a3104a 0x10d44dd8639135a)) (q (w 0x25a400e8a6f1386 0x167e00e87630b3e 0x167e2cf891d137d 0x18e62a085430065) (w 0x2a541db811518e9 0x2ac431681dc822b 0xb4c19682ff16c2 0x21e42cf46998386)))))) (q (q (q (q (q (w 0x1b638c806c8ec7 0x1bb63758c090dd9 0x32fc34f86d71441 0x200e3258c771ba2) (w 0x4123a4c7490851 0x29c20b6c16d02ea 0x16ac3fe41758386 0x1b3451185b69013)) (q (w 0x2c5c33b860690a7 0xcec0ba4205840a 0x152c123872c82eb 0x2b3a123c55317fe) (w 0x3c6ef433b8aaa 0x1b0416b82d90b6a 0xe5c06686f08e5b 0x368c22b8a72819b))) (q (q (w 0x21fe2a58e871eee 0x16ac067858b0ff9 0x2e4c279458b8b52 0x2d7445a82430026) (w 0xff44f482f48487 0x90e27481610486 0xbd2215c42b1835 0x13da17ac9330782)) (q (w 0x3e546698e2f01ee 0xbd4009857f1df2 0x90c27080cf0856 0x154c12386e5058e) (w 0x21fc1c18cc117fe 0x2e9c30540f78b16 0x29cc20c847b019e 0x3dc37884e309ce)))) (q (q (q (w 0x68460240f78b16 0xf6405d80f7151a 0x1bc42738ec706da 0x90e66082cb0706) (w 0x38bc22d873909e1 0x91e1248f63116a 0x1b9412380f71ed9 0x90c5ff85530a96)) (q (w 0xe0c44582cb0b16 0x222c61c80f79982 0x1f340148a1a8487 0xa62a58da3023e) (w 0x91e1728c9b1401 0x9242b786910f21 0xa41238ec717fe 0x265a014c39705ca))) (q (q (w 0x222c774424784d2 0x13a2134c243072e 0x12c40098fa7060e 0x181c3058e9307fe) (w 0x2a1413486c71b2e 0xe5c3788bff0706 0x94c61c42698486 0x1bc45ff826904de)) (q (w 0x9a612183971116 0x1b8c61c8e7100d5 0x222c660824304d2 0x304063807284d3) (w 0x31e0a480b28183 0x682137c8f91bc9 0x3a547b042cb9c62 0x3bc70e8ab485eb))))) (q (q (q (q (w 0x6960d2820281df 0x151a1ecc2a10fed 0x2b1c5af84930992 0x139a258c8211076) (w 0x171c0f744f78aba 0xc0c05d84e911ae 0x13c2181c5d71562 0x3d8417a842f0452)) (q (w 0x2fec37b8649031a 0x1b2c43884ef0d26 0x6844cc86d50bae 0x8a6112887913c6) (w 0x164423483031ec1 0x6844cc8229171a 0xcb47b386d510f2 0x8944b982d312ba))) (q (q (w 0x127c4b94229930e 0x287c43a859d0abe 0x1c8c4ed8ac31042 0x8a44e681e10da6) (w 0x257443c89e3130e 0x38c02388628453 0x11e11482e301ae 0x27a40748bdd19c1)) (q (w 0x3bb217ac22919d2 0xbac17a430390f2 0x11e11480470606 0x27a42b08423179d) (w 0x27344f1822999d2 0x1b542ee8cf513b6 0xbd6023886110f2 0x26643078af11ec1)))) (q (q (q (w 0x20f45bb89f91676 0x287c5b68aad10ea 0x27342c989db1042 0x20f444187508607) (w 0x183c5db8b3b1332 0x13c47ac885d1f2a 0x2ebc1818ac70846 0x33d44ed89e3057a)) (q (w 0x1b1c17a89870b26 0x21845888879139a 0x11c36a85dd1352 0x127e3d182b48607) (w 0x2d7c28d8d391f36 0x2db43628bc50d1e 0x167c2ce887310ea 0x22cc1688b110606))) (q (q (w 0x33d44ed89a9040e 0x164c43c86d50bba 0x261c0238861139a 0x127c69c430385ea) (w 0x3d143478b5f0a36 0x1cdc5b686c5178a 0x167c2ce887310ea 0x21e467a89db1166)) (q (w 0x127e16989cd0b26 0x30ec364848d1011 0xc44b9849f057a 0x177417a89870606) (w 0x81c36a88611352 0x25f40154031808e 0x12d47ac404789c6 0x328c7338fa50326))))))))) (q (q (q (q (q (q (q (q (w 0x2f6c00f873d0832 0xaf436a8c8d008e 0x1a045458012808f 0x105c2da41939d8a) (w 0x13d40be80ee85eb 0xc468240ef89e2 0x2acc1a987ee8063 0xc601887de82fb)) (q (w 0xd92181cbbf0c69 0xe1c08a41218242 0x12dc6cd411588ce 0x1c6403f8091152a) (w 0x3d5c137407f8fd6 0x1b242ed8a3d1b2e 0xec05a85a303f6 0x119e0be858e84df))) (q (q (w 0x17fc177804904dd 0xb2c56e426f816a 0x1b74395862104de 0x1b6429f88711506) (w 0x9be269803b0c6a 0x343c00e8df10da9 0x134c05a803b0c6a 0x2d446d81fa8597)) (q (w 0x41c4fc8f8c83f7 0x9bc16585ff03f6 0x134c05a803b0c6a 0x2e84395426f803a) (w 0x399475042cb820e 0x1d1a24fc8711506 0x13ec084897913f6 0x399442f87c10a26)))) (q (q (q (w 0x127c37d83a31d42 0x1594263853f0bfe 0x225c01c449f803a 0x742b28ea109f6) (w 0x75c0d686088073 0x232435986b5094a 0x1cac3078e310ce2 0x6b639185d70dba)) (q (w 0x173c0eb8a391889 0x23243028633094e 0x168c7188671103e 0x19ca25ac7230bae) (w 0x17ac1af86c515c2 0x1bec700853d093a 0x3e346298c6705da 0x144422084b51816))) (q (q (w 0x219442f8a690f82 0x127c01c869b035a 0x1594263853f0b72 0xe600e826f0ec6) (w 0x24746db86531d41 0x6b600e85650dee 0x1b145c182d306f9 0x26841a385930f8e)) (q (w 0x4cc13584fb112e 0x1b84288851308de 0x21c454187d30dba 0x131c29f81ad10e6) (w 0xe47c6801d0aca 0x342201cc26f0ec6 0x8045a041ad89fe 0xe436c801d035a))))) (q (q (q (q (w 0x144c0b186a08073 0x1f0437d8e01120a 0xe20d6c56514d2 0x130a01cc879123a) (w 0xe743258567089a 0x132424984b10fda 0xb7c2078415001e 0x66c5b68bc51652)) (q (w 0x219c5418bc11642 0x13ec310883510ca 0x9ae263853f1cca 0x9be248849d0e69) (w 0x1fa2135c59304d5 0x22c4aa42df88fe 0xdf63908a4c8117 0x103e22285370a21))) (q (q (w 0x85224fc0770f49 0x2852010c021004a 0x112440144b185c6 0xe6225acc7713ce) (w 0xe66369897b0072 0x1ccc2048b21130d 0x164c6e384e90a5a 0x1774430898312fe)) (q (w 0xe6406b86d30daa 0x2ec2112c399044a 0x1b4c391887914de 0x3d84349878e89df) (w 0x21e44c48dad10f2 0xe64537898709de 0x1b4c39189830daa 0x2604083842c8733)))) (q (q (q (w 0x252c36987231306 0x13be112896112f2 0x21e427783990605 0x2ec2112c22512c2) (w 0x21e4391822510c2 0x8963fd86d314de 0x1b22181c40b0b61 0xa543a54399895a)) (q (w 0x1e3214ac593158a 0x19c435b44ad9b2e 0x355451283d289df 0x5638980151c0a) (w 0x1d8c4e08503133d 0x14de063836287a7 0x83e34f820f0c01 0xc5a2a3c05f03d1))) (q (q (w 0xd7a02fc05f05ba 0xbf436f42dd9a5e 0x19e22b7c5b305fb 0x27a2c5c59315ae) (w 0x5bc60f459d9512 0xb8c61283df029a 0x167e315833c82df 0x34a2e7c6270065)) (q (w 0x38b40a940d38772 0x924027801308a2 0x5ac350404f849e 0x2b5c66e8d5b185a) (w 0x313a0a9ceb30b36 0x12dc009416b85a6 0xdaa155c2ab02fe 0x31e17583cb018e)))))) (q (q (q (q (q (w 0x13c22ebc1d91ac1 0x3a4c2bf45eb9ce6 0x52400b4673896e 0x16062c086dc8d23) (w 0x97c55c824f1c09 0x1ace1cb883e84bf 0x29f41ef80ed0299 0xd20a6c2e31282)) (q (w 0x381201ac71b17d6 0xd638d80351716 0x1ad61c082e50615 0x2fb2365c3af1bcd) (w 0x9cc16446e58e2a 0x1bac5ff85530aaa 0xe0c38a83bd17be 0x3a52139ca85070e))) (q (q (w 0xca438080ed1d12 0x7dc2428c25181e 0x2aec53d42c98b46 0x1422a9c7151b3e) (w 0xc2437b45559af2 0x213c4268a8314d2 0x1c4e1de8e7c8613 0x1ce62b589170ded)) (q (w 0xc2618485690739 0x1de239ec2d908fd 0xb7c2254747801e 0x14611e805085bf) (w 0xb6c052800b09ad 0x342fb40a5953e 0x6c20cec1e7033a 0x195470f41b18b56)))) (q (q (q (w 0x135e19e87f0847b 0x1f9411d8cfd0be5 0x111403945f38f2a 0x744f040738892) (w 0x195631a8996888b 0x11c208ac71f0229 0x1d8e08a80310072 0x1e3643d85a90e89)) (q (w 0x3b823c7cc5d00d1 0x76443689b30bfe 0xec0488b6b15fa 0xc400e80391362) (w 0x1e323e6c07f022a 0x1d8c1758825142a 0xe435447638f9a 0x1594165478d8062))) (q (q (w 0x3204165c01d0a66 0x21c23e6c3d30bfe 0x21ec07547ef9cea 0x246a3f8c2eb1876) (w 0x2ef429987f11816 0x1f3436c83d3003a 0xc23e6c91d152a 0x1fe03f87cd022a)) (q (w 0x1b542ee85db1091 0xf24422411580fe 0x1fc0438f5909e2 0x178c48845dd8ec6) (w 0x12cc3a2884919d2 0x177420285c31bc6 0x138c27488f11c9e 0x1b2436a86d3091a))))) (q (q (q (q (w 0x454175807f0ec6 0x30ec6468192822b 0x1d8c03f8087022a 0x1b1c67c407f85d6) (w 0xe1412482ab06d2 0x11742a48e4f0a56 0x3df208ac0d31ea2 0x16fc7bd84f30966)) (q (w 0xbb20c9c0d31ec2 0x183430586490c1e 0x30ec2d4845b06b6 0xc4069811507a6) (w 0x64c1de801d1116 0x354c2ae411590f6 0x46c057888b09ce 0xd7443d8c3b1d8a))) (q (q (w 0x290c27b4115822a 0x64e08a80690d8e 0x390c16288d709d1 0x363c03481931ec2) (w 0x18220c9c11509ce 0x64c1adc48b08fa 0xe14572419389ce 0xd74500855c86bb)) (q (w 0xd6e08a8d8f06b6 0x1b1c7af8bcb0c19 0x2bc1b5435b86b6 0x64c1ad835d9876) (w 0xdaa0c9c115141e 0x3d7a1adcc3b1d8a 0x64c1ad86c71eca 0x30ea0c9c115141e)))) (q (q (q (w 0x12bc45c8f1906c2 0x21c6d98e4f0026 0x139a1b0c24f0492 0x4545078c3b015e) (w 0x46c05780690da2 0x4545078c3b0492 0x33c015445b8326 0x1b242d18c3b17de)) (q (w 0xd940ab8069090e 0x454507824908b6 0x1a424384e90326 0xd940c9824902ae) (w 0x28fa0abc11508b6 0x1b242d18157127e 0x454507807f1876 0x35fc35786ce82af))) (q (q (w 0x235c4f580690e46 0x181222dc88b0832 0x138c58c848b08fa 0x1b3c35783de88fb) (w 0x1a439184e702a2 0x106446b89eb08b6 0x3d7c1aa888b08fa 0x9241b081570d8e)) (q (w 0x55e08a8a0f0326 0x64e0318d8f1b69 0xff46bb8fcb09e9 0x1c5a1aac4e309ce) (w 0xd861fe84f10a3a 0x1c5c28e8fcb09e5 0xd541b084e91aee 0x64c0348a0104f2))))))) (q (q (q (q (q (q (w 0x399c6f68f6106ce 0x4542fc805d0bf6 0x100c08b419382ae 0x1b1c7af8f63140e) (w 0x45e124836306ce 0x21ec1ab835b0ab9 0x45c1c7824900ce 0x157213cc1150326)) (q (w 0x9e41388f5f140e 0x45c1c7824900ce 0x3d8a08bc1150326 0xd743638f5f07fe) (w 0x92408b84e309ce 0x45e0c9887b022a 0x30ec2d484550ff1 0x12c08240af815e))) (q (q (w 0x18dc0b986731c62 0x10bc00980e709e6 0x10ac7ca8e391bf6 0x106422a82e50ea2) (w 0x2bc0ab8c3b0b52 0x64c08b80691aa6 0x2df47b0427190f6 0x2bc13882799ebe)) (q (w 0x45408b80691aa6 0x2be0c9887b02ae 0x22f407384b70afd 0x3e5427a84f11d0e) (w 0x16a41ff83fd0836 0x9e2032c8f100ca 0x64c05780650236 0x55c08a807f10f6)))) (q (q (q (w 0x2be2bf84f080cb 0x4561ec8c8706cd 0x51c00c893b1f45 0x1f441b1812b01ba) (w 0xe04574830b0632 0x194238803b05ca 0x37628f80310072 0x2bc278808904f9)) (q (w 0x1fc6bd8f61085e 0xe403284710076 0x2be2d1851f0062 0x19243388c1905d9) (w 0x747b08e95022f 0xe401d83d31af6 0x168c032851f0062 0x11c4057808503ae))) (q (q (w 0xc401c89af00fe 0x1faa057c0650a3e 0x183c3f7411b8d06 0x45c05781b1196e) (w 0x46c00e8afd07a6 0x147c0188039135e 0x105a057c0650076 0x11943ee86450a0a)) (q (w 0x3764267832700b6 0x2ac41eb87f514be 0xde40ee8aad1506 0x25c00e869906f6) (w 0xb4c19680991366 0x3742c98967055a 0x226c2388951015e 0xd1428f80310072))))) (q (q (q (q (w 0xec1e9807f044a 0x2f14782406580ca 0x1bdc018887515be 0xec1e98afd16ae) (w 0x26cc03281071362 0xef438c857c812f 0x26740178096815f 0x25e2ff80af003a)) (q (w 0x19438f83870dd9 0xe4018871d0076 0x302c73a403b812e 0xe045dd86c8812f) (w 0xc206ec03b05ca 0x19453781178596 0x1cc427140af815e 0x13d413b842f1c9e))) (q (q (w 0x2f546bb8e3f07f6 0x18fc043807f0d26 0x3b740e9806514de 0xf4c06e88610076) (w 0xbb400e403b815e 0xee2ff803a815f 0xaf41e98879015d 0xc40328c0b020e)) (q (w 0x45a057ce3114de 0xff401540dd80ca 0xb947af84c509ea 0x34a015c03b00fe) (w 0x28fc52a8ceb0ae2 0x21c015803b00fe 0xdec6c884de8057 0x219c4668737178a)))) (q (q (q (w 0x95c05d83b110ca 0x13a41698af50dba 0x3e42968e4f065a 0x3f542ad8a75003e) (w 0xf4c01582ef0daa 0x41c057822501ba 0x19477f863f0062 0xec43c807f003a)) (q (w 0x1b404c8966803f 0x26cc35489af12a2 0xd140188039003e 0x2bc01d807f044a) (w 0x1aea00fc91d14de 0x15a4301402b834e 0x19600f8c448077 0x17ba036cc8f01dd))) (q (q (w 0x13d203fc5f1046e 0x1452043c4f10416 0x31fa04cc5190a62 0x441e940af860e) (w 0x3be67f89a481bb 0x10bc0f7831f09e9 0x45e2d18a151f76 0x18d443c8bf50341)) (q (w 0x37c4321411b803e 0x1c8c36a801f0c6a 0x51e4b286d30e3e 0x1b20abc56907a1) (w 0x1b542ed811b024e 0x190c00e814700db 0x21e400e891d14de 0x2c60588b488237)))))) (q (q (q (q (q (w 0x267401c8a6f0061 0x388470b411b8236 0x8945378031167a 0x741e9801f0c6a) (w 0x344c176412790f2 0x2da43398653080a 0x27a467482ef1736 0xc448e83d301d2)) (q (w 0x19fa0a3c01d14de 0x21e40a3811b0a0a 0x51e0938a6f123a 0x8746128ea30afd) (w 0x33a408284b30096 0x24f40c180e913d2 0x12fc40785050b1e 0x51c4b589c9000e))) (q (q (w 0x247436a80310a66 0x742b2812714de 0x46c00f863510f2 0x15846e9410587a6) (w 0x3212093c105003e 0x21c47c7804701d2 0x18d407c806507ce 0x3d5c0938a6f0062)) (q (w 0x4400e80b51ba6 0x19205ac105003e 0x41400880b51c62 0x18d443081a080cb) (w 0x19643c8065003e 0x2cea05ac3cf0aa5 0x24e408d4105957a 0x31c45798212824f)))) (q (q (q (w 0x8945db810703f6 0x21e400e878d0402 0xbc032801f0c6a 0xbbc01880390c42) (w 0xbe48e8a6f024e 0x19fa01cc5050235 0x39a41294107923a 0x34ec6a9804b0446)) (q (w 0x29bc36a810701ae 0xbc01c88790da6 0xba01cc5b900ca 0x2bea036c06500da) (w 0xe4036811b1b8e 0x38da083c065005e 0x13742df82e71d1e 0x7c08384e10bc2))) (q (q (w 0x7436a8b57138e 0x24744e4811b10f2 0x1940178a6f0062 0x1782083c06d0072) (w 0x1c5c6e38a3f1aa2 0x29bc36a891d0726 0x49e0368065005e 0x49c08389e515f5)) (q (w 0x194017811b07a6 0x1892083c03900da 0x2f540688bb70c92 0x18840238c61044a) (w 0x41c2af88490bc2 0xc403689c9097e 0x1b5443c8a6f003a 0xbc08d801f0c6a))))) (q (q (q (q (w 0x7601c891d00ca 0x274c088810d00e5 0x7e00e88af132e 0xbe12783c90585) (w 0xc6303804f0c09 0xdaa01ccf5f0241 0x11e75c83630d22 0x1cfc12a80630165)) (q (w 0x11a031c73f0a6e 0xf3454a806316b2 0x2482023c2eb0022 0xf3400880c70542) (w 0x62031c0470112 0xd8c1b58b490292 0xcac0fc82a103fe 0x44023808500c6))) (q (q (w 0x84200cc3cd05d6 0x1c1461e40478086 0x44c28a40639c0a 0x1b65508c3480cb) (w 0x1452039c0d51949 0x42437084411c2a 0x93c696836d0c12 0x441e98e0500c6)) (q (w 0x344402809e8023 0x2ce2998972813f 0x144428b81650151 0x32141df8da88153) (w 0x41e00e85e4818f 0x272a089c01d0bbd 0x744a1411b803a 0x49e00e89708243)))) (q (q (q (w 0x269a0a3c01d1369 0x744ef4149803a 0x64e00e872482cb 0x26120d3c01d13b1) (w 0x744e941d3803a 0x77600e88ae83af 0x30e20f7c01d12b5 0x743d341f9803a)) (q (w 0x7fe00e8a8683f7 0x38d2100c01d1dd5 0x741d0420b803a 0x87600e85728427) (w 0x347a111c01d1c79 0x741364225803a 0x3fe00e80fe846f 0x65212ac01d0539))) (q (q (w 0x741234195803a 0x85e00e8216848f 0x1ca2136c01d0e4d 0x743854271803a) (w 0x9e600e83d484ef 0x1c4208cc01d0231 0x74397427d803a 0x7600e8d4e853b)) (q (w 0x16633800510e1 0x176456086c7110d 0xab629583d28543 0x10bc74a82ab09f1) (w 0x39b419486c70e02 0x149c1e942ab83ee 0xaae07482aa857b 0x7ba150ce5b0541)))))))) (q (q (q (q (q (q (q (w 0x140c0ee42c3992e 0xb9e7b586548597 0x75a177cf310889 0x35340a3431f8576) (w 0x13e128804e865b 0x100203cc5a300f1 0x168c242425188f6 0xd5e38a85ac86ab)) (q (w 0x174a125c2a90495 0xe5c2e442a99b56 0xd7617583ca86b7 0x1ba095c2e50255) (w 0x169474a406f8e36 0xdae2d4842a86c3 0xe221c7c3bf1b49 0x9430a438980ce))) (q (q (w 0x30601180c08743 0x5921d8c4c7081d 0x315c0934125824a 0x6ae37181aa877f) (w 0x1a8a0f6cdd903d9 0x16a42ab43c99b22 0x5ae198816a8797 0x6fa000c0010c89)) (q (w 0x14c10440218042 0x6fe12c86d680a7 0x1732004c0250011 0x6e2d2801b085e) (w 0x24c12e86390e69 0x15ac48282cb1ba2 0xa1c41c8a690dee 0x1d4c58380dd032a)))) (q (q (q (w 0x192c25f869d1076 0x115c1e940938c26 0xa1e22f83d28413 0xf4a165c44f07a5) (w 0x11741e943318ae2 0xf3e2ba83d2879b 0xf4a1e8c54f07a5 0x48c1e943d58a96)) (q (w 0x47e08f83d28247 0xf4a1f3c55107a5 0x15241e943fb8a9a 0x100676283d287ff) (w 0xf4a202c52507a5 0x14a41e9440f8a46 0x1066285846087a7 0x156200bc50b002d))) (q (q (w 0x142c2bf441b8a16 0x113e285855c8857 0xa3a1adc71506b5 0x1b1c3f9428f8e2a) (w 0x8662d2821888af 0xc2001c6130005 0x10bc1e540318362 0x2a636180a88797)) (q (w 0x14a000c2d70001 0x32415c405380aa 0x6fe14281be8193 0x2502004c0090d4d) (w 0x49a153c919054e 0x16a420342b995fe 0x11764f5836a88b7 0x117e2cd865f14c1))))) (q (q (q (q (w 0x26ca230c0b3173d 0x18440d3447b986e 0xb842d3447d83ae 0xb863e987f5115a) (w 0x1f4c17084490a21 0x1216542814685c3 0x139a246c51b067d 0x3bbc20244af87aa)) (q (w 0xf4a262cd1b1696 0x138a270c40f1dbe 0xf5425784e1098a 0xf8661283e0898b) (w 0x22a2274c2551c21 0x48223ec47d090a 0x13ec0a4448589fe 0x13e619c812089ef))) (q (q (w 0x8e40de81e30eb1 0x1c845cb44ff8b2a 0x1ba41e88a728a17 0x165470745198dd6) (w 0xf3c19880128a3b 0x11f627b847c8a3f 0x3664377867b187d 0x142e39083870a16)) (q (w 0xae3e8838b0055 0x734291c3d100d1 0x103a00bc14b002e 0x640e945258882) (w 0x148a00cc2d30caa 0x8c43a6452387ce 0x14a628f84048a4f 0xf0c6a2824b1d51)))) (q (q (q (w 0x482125c7151026 0x10bc203432f865e 0x4241b4452b8b4a 0x1f4c17088ad0caa) (w 0x1012170c4c703ba 0x370c19245318802 0x47c1e943259d9e 0x15260c78e5a8a6f)) (q (w 0x5ec0b683cf0301 0x74a0b6c0e7031e 0x13ec196417b9aba 0x1536104840e8a97) (w 0x190424fc49f0191 0x15a437a86a51f36 0x395c182454f8ad6 0x154e1e686048aa3))) (q (q (w 0xea41ef83850ca9 0xe6c40c45578746 0x32c14383d28737 0x32e08f84d502b2) (w 0x12ec3ea81bf0be5 0x98451082850332 0x1a7c34e8cbf07de 0x16cc27e8463146e)) (q (w 0x1f4c3a98bc5165a 0x21cc43888750e6e 0x2ab4541856e82b3 0x6fe0de849a8333) (w 0x98613b805d14e5 0x9fe13f805d0c8d 0x1c3c1ef856118c5 0x9641e486fc850b)))))) (q (q (q (q (q (w 0x43408d8111021e 0x19540168f3f16ea 0xa141d183bd078a 0x204459c82af04fe) (w 0x21a43248737178a 0x14cc6e6886510ce 0x49c30784bf1cca 0x9840b280dd034e)) (q (w 0x9666ae81490a96 0x32213fce8f0aa1 0x23b46f54551838a 0x1e22acc60f0cb6) (w 0x2d522adc0131cc2 0x16c42f884630936 0x71439b875314d2 0x20f441d8839037a))) (q (q (w 0x4165368b3b020a 0x1d0c6ec8c5b0c01 0x1a9c0a380f702ca 0x49c0ee84bf09f6) (w 0xbf42db449b834e 0x21c439b82fd9506 0x2ab417e455d90e6 0x1e7c2a885b685fb)) (q (w 0x196443283530e6e 0x20ec59d849b0d4e 0x15746f58c5305fa 0x13ec0a380f702ca) (w 0x5ec13e8207097e 0x5240d381270c1e 0xbf612c82ef1aba 0x95c1bc81c504fd)))) (q (q (q (w 0x21943cf87ab0192 0x314c32c849b06a6 0x21c459d86a71bd6 0x69c30782071076) (w 0x3dc0b2812705a6 0x2a0c52d86dc84ff 0x10ec07b816504fe 0x5ec17e84090426)) (q (w 0xbbc6ae81490c1e 0x41213fc27d04b2 0x6341128559097e 0x964177827f053a) (w 0x357409381a70292 0x49a082c60f02f6 0x9660bd8337065e 0x29da13fc33b09c5))) (q (q (w 0x158406786f703e2 0xf400984f302c2 0x1eb457c8b85085e 0x2d1408d85d90432) (w 0xbbc0cc882110e2 0xa74093860f04fa 0x41413f8165044a 0x84c21b803504b2)) (q (w 0x102412c81050292 0xfec3bb86dc8433 0x3542ab84ed0a5a 0x18cc62f82ef0322) (w 0x183c0bd8219006a 0xb34109827f02ca 0x964082840904fa 0x2b3c390839a8433))))) (q (q (q (q (w 0xf4279427f859a 0x160437b403d8f5a 0x1cdc53488670dce 0xa7463588151036) (w 0x49c0ee860f02f6 0x9fc177821902ca 0x86613e8259020a 0x15941fd8f27081d)) (q (w 0xfec06542fd8ac2 0xdcc43886551cea 0xbf461986fb06da 0x317c0c880d50aae) (w 0x183c0bd82190c66 0xbbc0b28127059a 0x9f412c810504fe 0x41401a81490a96))) (q (q (w 0x1a2065cd5d04b2 0x41630282c50412 0x322c08285a91c49 0x3b8c18a86f88433) (w 0x168c342855284ff 0xcbe2548cc485fb 0xfa45e282af1a71 0x88c37b836d10ea)) (q (w 0x86c3d643378ca6 0x1954069843106aa 0xdb41b983e307d2 0x29a4629808e8437) (w 0x88c42f865b0cb2 0xcdc08d821b0dc2 0x3c42c6886d03ae 0x5240d3818302ca)))) (q (q (q (w 0x18a4381421b8326 0x196c1d78af50c4e 0x16142b58569011e 0x69c0ee80f10436) (w 0x324625408f82ca 0x5242b480770f4a 0x86e0d38a691bd6 0xe1422085150411)) (q (w 0xe8c2d183e30c0a 0x1bec324818d0236 0x195410d8223066e 0x29a43dd87c1181a) (w 0x4bc433885f178a 0xdec62d81850276 0x81c0c1808f00aa 0x64c0b28149034e))) (q (q (w 0x316c2a18442811f 0x1b7462985ce825f 0x19645418a690ee2 0x18c4407880d0cb6) (w 0x1bda09dc12f0b1e 0x60e6f58c530f06 0x4a10dc65b0f05 0x56c2d18d6f0aa6)) (q (w 0x634329821b0236 0x2f1432a8be10c92 0x60c4388875000e 0x69c0a484bf02ca) (w 0x35bc0188528866f 0x1924329811b0b46 0x2d5437b865503ae 0x217c6198a690752))))))) (w 0xcf41bc87710c52 0x14b42a08533066e 0x5940ee812f0276 0x4ee0d38149097e))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,4686036011203685081191),(2,4686035996356653801525),(3,229256563482677),(4,275401898732385808325498840201502745307169862822723621),(7,1842008533760098308),(8,349852647164888249034058158166436066607196),(9,13825851550),(10,140204713058487),(11,76472712366748128125370523),(12,9408893385879266435123),(13,1044962120230682792),(14,1053968765165699183),(15,579412157863798495400436187163),(16,64473561576999749432685049346540142616),(20,1139539912636719285),(21,70729097265500169579045018),(22,140203236114585),(23,72846562340409222574235817),(24,8781713157805590405275),(25,23576857594774246886965252),(26,2089201),(27,9445872508398558576800),(28,7158192487895150117023),(29,572013784102199369),(30,1085495069049077913),(31,1067480119575486633),(32,959378882964111529),(34,145140366901257),(35,6166585413865981180072854299115545),(36,1245321),(37,1376393),(38,139104396075128),(39,1058457525413044379),(40,3501622659608114601553775306775470912531873815),(41,111234309995293603218694183),(45,1842014031989407748),(46,15906545869),(47,107605835413450544845873187),(48,1720571878760570927),(49,77682892808186036942758066),(50,57494830689966377311292556309455667218),(52,13691617436),(53,9335110968167892320409),(54,563016481123295288),(55,17114734775),(56,959378883836551337),(57,959373933550968982),(59,222656339492894),(60,1058472919582498986),(61,11437233557519181594646),(62,140204712886453),(63,60149798141751235799932432834730622980),(64,140200014946470),(65,64079746962663132638675095),(67,108863866429592),(69,115461049885343864050139176),(70,139100503318692),(71,345768760341903367386489826737932848242721),(72,12550856870),(73,563012083009773641),(74,140754603065531),(75,229263878889563),(76,856682920299884805994901094404),(77,13356212885382383886439),(78,13020446739),(79,117111008960674),(82,567654464948785534241815476311057653547032),(84,856739739850376759401481920540),(85,7221122197631046799544653849075860),(86,108208232936534519982293062),(87,8670929080880995778709),(88,1053968769662337173),(89,1135006068385734708),(90,17114833127),(91,837767947586076827),(92,7158138430403755819156),(96,25692477869176789232009237),(98,17046683769),(99,1144014922411327547),(100,14094681636423095124008),(101,130304343179321),(102,1139537714083176617),(103,959373384130699413),(104,959373385405841557),(105,13825990843),(109,14027440332),(110,2089050),(112,1252017190694215698),(113,959367338091905177),(114,8486430116046624325785),(117,106664910143639),(119,131957099700296),(122,122608902725815),(123,1139539912636661913),(124,9372081028507381432372),(125,131953275003048),(126,131407411994782),(127,36270652577777240387076114),(130,596759038729742035897977897050),(131,16108036264),(137,16108036326),(138,56826413423918640950165658),(139,15772475575),(140,9371981886635362418726),(141,15436021862),(142,7383678546518012194749183076696100),(143,102814874558554),(144,10201530392),(145,102815008776282),(146,9297969753449839820898),(147,12080578612),(148,1148547663124029642),(149,102816485294239),(151,4612109400776382873629),(154,106665380077737),(157,5111761502670387300108138459865120),(161,124522753891449939326877716),(162,1085494515132055716),(163,14228062292),(164,983112),(166,855787295575810224),(167,9445868003151207448752),(169,115465624213969845684224041),(171,940872817863856750815674220548),(172,521333690071762181305547881823560056389636),(175,12986931216839401267231),(176,10671562900),(178,16912449656),(179,15385070979222629425188),(180,115463853326510728799469599),(181,115463853326546462927396911),(182,87421443178586),(183,7600905335715743006872),(184,77380587593322185016705176),(186,544964695325745172),(189,100067638190134),(190,945824577541238800366258470942),(193,14463967798672516431927),(197,1297054836638056472),(198,1080992561953177711),(201,141304291885296),(202,2080894),(203,104465886945443),(204,15385147566807392395317),(206,4036884102509738602490587085209888001314062375),(208,139650057699387),(209,128451984121095870547787811),(210,1035923583082487973),(211,16107110512),(213,1139541012685430936),(214,1022576859644940531926141714486),(216,1071986469458370723),(217,71939794188730202393526444),(218,815246651652620424),(220,15237474504785585840163),(223,21103421447709748394294634281234161701),(227,10773132750418941878306),(228,2974053),(231,1715941283123912759),(232,94569275629730),(233,12214796342),(234,103915929772194),(235,15704457322),(238,983045),(239,1612358492499599401),(243,10846928735012546469922),(244,10847144907794660253730),(245,10847144912193109418018),(246,114852638899377332426334212),(247,11275272232),(249,855784546259771545),(252,152),(253,65977073451032),(255,824250549083619368),(256,1144016572014461048),(257,1035923583082487970),(258,596758434229916222437499134114),(260,129206375243866),(261,1144052859925217400),(263,61146779990770794978104158224533127172),(264,752757008528485587979675664392),(265,14228062277),(267,1153061708111863928),(268,4888650045274046740061836423667802),(269,1765480880501809182),(270,56221692002962723429613588),(272,8560329705974935371934),(273,76776087245034536940830780),(274,15704457315),(275,999899734268461207),(276,6752197451547256143975),(277,130303403532450),(281,139652204839033),(283,76775275885572453290459218),(286,1657386792527913039),(288,52178243255081260602010120081843200026),(289,139103993241780),(290,4686036005155095937084),(291,628946083992490100903155531870),(293,9408979020254696366233),(294,1860040527677186101),(296,1058458625595957434),(297,959370086870974617),(298,102266796179507),(300,100067638968377),(301,1342130966160039973),(303,9408911463508419764407),(304,1148557009106935928),(308,139103993381077),(309,37783101291038615171162116),(310,15237848374478392541266),(311,4612194984565083332683),(312,1711506404919828540),(313,1148557008637173947),(314,1080961229026295973),(315,140204712624248),(316,9335011879076861247583),(317,508967238213738569),(318,100067639099449),(319,945894393560854488846088740919),(320,9298240005718479437935),(322,871586865459414112519722860624),(323,129206240960602),(324,115463336817676664395079716),(327,140204713017557),(328,563016477834649641),(330,886396200846194710691126198302),(332,115461787755116711727906910),(334,1053942380443287609),(336,1085494516071604382),(338,8892375605648972603550),(339,100617462079641),(340,140753394966718),(341,127005875314841),(342,122059347935322),(344,1720444884228071486),(346,1369121227842879528),(347,1369155862660497452),(348,1474612),(349,15704465514),(350,999920077112557658),(351,255039224581488759049782706180),(353,1376296),(354,8892402629447102455981),(356,129208119910569),(357,113813212455002),(359,7822266263500544499864),(366,30830486299436118354182174),(367,222852783929093840212819329028),(368,38092482935294612961031556987166186615184172875820),(371,1523770),(372,7017978670445036409790575547867140),(374,572025879535648859),(375,1144014372990861369),(376,1044962120767660190),(377,76171182144862937690054853),(378,881511234578519723293373120548),(382,1062978720179544154),(385,1603340847549063235),(388,7951638009809082923611800402640900),(396,11476992165),(399,1917034),(400,17114652855),(402,1040444776372428978),(403,1747438439814627332),(406,954863188640956473),(407,71939646596767063907811481),(408,14966972506),(414,1769956437951479812),(415,1783467236833591300),(416,1932095923363119136),(419,1823999633479925764),(420,948299853193923863182257569851),(422,1805985234970443780),(423,220457316237342),(424,224855362748446),(425,213860246470686),(426,129208120107174),(427,1148557007496061081),(428,38387453542908282603651134),(429,140204712763573),(430,927844889882189994),(431,217708537167902),(432,130857387450534),(437,129206509404355),(446,139104396083381),(449,140204713009365),(450,13691756731),(452,842272647731691668),(453,846779546229661850),(455,100617260753065),(456,68726657818669),(460,1040448624059105429),(462,215509513912350),(463,1139532213907767453),(464,22971509232241996432949276),(466,1765453939111059511),(469,1720444884227678255),(472,12765628835850292469837),(479,6715425583129092997172),(484,118790096345335697382801426),(485,9372026983113165430979),(486,129206509461594),(487,14966579290),(488,139103053652058),(489,120959836307546),(490,139103053717594),(491,1878057675569782834),(492,100067035119783),(496,1153034766922473648),(499,139103053258842),(505,229252805451826),(509,121510330343514),(511,121510330736730),(512,873801142919979098),(514,122060555894874),(519,122060556288090),(521,33070154573203964195338958588485237834499903291426),(523,11953868503918762827842),(524,927853687049044059),(525,995412079572910171),(526,16107118704),(527,1657393389933281353),(528,14228750533),(531,255037713608641146354984435716),(532,1468216364308684866),(533,1144036914724323419),(534,4169459615446140887081),(537,3320792278522405650501),(538,69827377897575),(540,1765437995051483176),(546,17046683768),(547,93695551328666362029875225),(551,1135028615823720539),(553,102816485286051),(555,1040456320640417940),(556,13577366650330957586473),(557,1058456976395632835),(558,1071986469458534595),(559,1612347497383583817),(560,623976186073945330224055386164),(561,1630372891680661578),(562,1751936541212688388),(563,520009945263151855116157540855777828536350),(564,138554169589859),(568,116560783286356),(569,195719647174733),(572,8892389116999288594608),(573,1080992567657341012),(574,15704457325),(575,1787965338231652356),(578,10201530453),(582,27506124898046812728033284),(585,13578415989046484197455),(586,1657386792527847503),(587,37782326334113491792052244),(591,945824576286716071671379591198),(593,225330175238654026754770034692),(594,1712331),(595,14027423943),(597,9445818463007429722288),(598,1058470170266607778),(599,139102516314202),(600,129208119910581),(602,2256104348320290904778213977691630479967569563546630242308),(608,12396716465226540220488),(609,4612172458870298001482),(610,1139539362880897114),(612,1769950939722170372),(616,14757800629119163580434),(618,1058449279075770522),(619,277323052425806766473933455364),(620,314460346836157933512206548996),(621,1058472919918264490),(622,1663173),(623,7464206541842137946257864849063940),(624,990902981179383898),(626,117111142907997),(628,30908242615020200460830801913004384311),(631,72846488553457669969150128),(635,983125),(636,684613117883621417),(639,1072088416587109031195374403619),(640,1736825),(645,9335137998565105164457),(646,959370087005331609),(647,2804202359321729925138),(652,140754468831322),(653,1787979085415464964),(654,38387453538397535076859954),(655,14966702170),(656,57491017589530227767376192838092308498),(657,139103053381722),(658,122060555370571),(659,104466155479083),(661,127007150604483),(664,8191345267310241005658),(667,990902981246558298),(669,113945944534685603877838852),(670,68623971425746554798507030023783464990),(674,32946032764349315459284996),(675,107605245117662175701565479),(676,1085498917339275417),(677,954863188640866361),(678,1058467972988379226),(679,945897415875417029619294396456),(682,3501617215090162736899945286100056214966951959),(685,8671010159420666831006),(699,1751970081485447198),(700,195728975388740),(701,213861655527428),(707,14765695179),(709,69293758047160790948467845551450456068),(718,990909029768667298),(719,14499703851815465615364),(720,13171245517045613633572),(723,225328059175747842285173432324),(727,945824577541351404649922805790),(736,51177793126404014208789262432135839748),(738,8458074322377180927585273235472421),(741,918838790139035802),(744,22971841336692315527544836),(747,1148518522240098343),(756,1612349146650714147),(757,127008492658867),(758,1603343596932210761),(763,7343049350197241128486661276581930),(768,22971398560786952654913540),(782,12282175583),(783,69787045954241170062310506688334430212),(797,1153060609002799285),(801,1135039062928777288),(810,12483231802),(811,1747458785141817348),(814,10182981076687983411221),(828,567654465922341199449848743887566182514692),(832,1058448729051619482),(836,140203773485214),(838,13209003790334295916614),(839,1612350795918270511),(843,572019282264277054),(848,2877975834164675854366),(853,427412432859333708665878816354712972050436),(856,918838790138970266),(857,139104396075189),(858,12550840468),(860,116560783286393),(866,231453774987314),(869,1720444883556556847),(882,17114833131),(883,1039908021006678172205150806020),(895,115457101728133599696740407),(896,13020618931),(897,22971214034791723016847364),(902,8781713157805590249637),(905,1148547113099706555),(917,208922913775708),(918,7220745815798841815902688892977156),(921,77682818958153849293316249),(922,4612194985665668808784),(923,3449189),(924,115465919361877774017806367),(925,3547433),(926,14647012061241271402500),(929,208915598319661),(931,27203930368168594872877060),(932,2878016373708953075742),(933,23576045938032805247467550),(934,104466155479210),(935,130869614444426742494085140),(936,909835989534859443),(937,3416427),(938,572017632728301606),(939,124825206662251983023669283),(941,1085471976418779296),(942,3252501),(946,3186971),(947,3219739),(950,127243058301481241373081635),(951,126034132481866612198375459),(952,1711436585461260333),(953,486442641329258546),(954,3318049),(956,15052948534298516406290),(957,14351972259497553444882),(958,233103042428978),(959,4612100383681926307882),(960,3219749),(962,3186983),(964,3252519),(967,71939794188743397942329500),(968,139100369076372),(969,1062978719843999914),(970,3186987),(971,3219755),(973,92367097372725),(980,12765570287405265018909),(981,3449141),(982,127558852591769),(983,3383607),(985,3449143),(986,563012082405703716),(987,104465886994595),(989,3383611),(990,3416379),(991,208915598368797),(992,3383643),(996,3187007),(1000,846779546430947482),(1001,3416411),(1003,3219781),(1004,3252549),(1005,4612194985665668710460),(1007,16913170556),(1008,3252551),(1010,3187019),(1011,4612231004014105788445),(1016,129205167120535),(1018,229254751731762),(1024,572019282264440900),(1025,151404599881235030769198111991806663833254538265028754042201063428),(1029,11437526295343385714710),(1032,3514721),(1033,140204712902839),(1035,544994935116857380),(1039,1085496718383702214),(1041,139104395681968),(1043,3383659),(1044,131951596871792),(1046,3481963),(1048,3187055),(1050,563012082741239844),(1056,138553297895597),(1057,227055728476210),(1059,1603350193733214249),(1061,1071985919098699949),(1064,563016481458847800),(1065,544994933103591460),(1069,563009333962121289),(1079,7859186777094220038306),(1086,1603343596931948585),(1088,132507192090782),(1092,14056842373115293614154),(1104,4464382312605236477972),(1106,76171182144862937689981130),(1110,12765570287955625025562),(1112,572015983461122086),(1118,140201021694126),(1124,1085496718383702182),(1128,4612194957624632320041),(1129,126035128889809657284673589),(1138,1720444883556851791),(1140,195720250826797),(1146,1720444884228071515),(1152,1711436585125765173),(1154,210015244574799),(1158,8781690601870007148695),(1160,810737553594581141),(1163,13503521126143666995231),(1164,100617462005913),(1170,11437553315291949621286),(1175,99516339658888),(1177,855787295105867929),(1178,8892402629997193945257),(1179,1736856),(1191,71939757146614470708412578),(1223,8523323608042938187929),(1233,11954035141503290482754),(1266,117111143178393),(1268,13289054361),(1269,1071986469458452675),(1270,3121509),(1271,11363460092572981239833),(1273,1468216364308684869),(1276,1720444884026351671),(1277,104466155479194),(1278,100066833408057),(1280,139104127639708),(1281,2761035),(1286,115463853326546462927396895),(1287,1071985916682657955),(1289,1040445327000658083),(1290,15772475570),(1291,93695551328666912121307177),(1292,1085496718316355740),(1295,3481959),(1296,1459212463790161989),(1300,14130701413051953242153),(1302,11363739314099469885459),(1304,140754603040951),(1305,1630371791967707210),(1306,1085496718316355754),(1307,1630365194897940522),(1309,918833841128571028),(1312,8523413689382609649859),(1314,195720318345252),(1315,1603335349118509092),(1316,3383655),(1319,140204713017525),(1320,38387453335714659312222246),(1321,195718640336932),(1323,140203236384958),(1327,195719982514212),(1329,208915598630972),(1331,544996034964029478),(1332,3383679),(1333,99740549559793661095010370),(1334,38387564223372723652878391),(1337,16980213949),(1343,210015244476478),(1344,4058747612061388652585),(1345,3416445),(1346,16980517077),(1350,990909028762050713),(1351,3481897),(1352,4464607518428148195369),(1353,4685981960860928294960),(1354,12550856854),(1355,1153054008510062752),(1356,945882304302586260768028016670),(1357,1603350194404778020),(1358,15532644931812305838116),(1359,210015244378174),(1361,544992184458739750),(1362,25703686200),(1363,3449209),(1364,204805),(1365,127006143865001),(1366,3416421),(1367,572023680512278584),(1368,3416373),(1369,210015244394575),(1378,196819494158374),(1379,196819964190790),(1380,129205905408183),(1381,37783101322573158076080181),(1382,140200014946454),(1383,139104396091548),(1384,1342104577746755623),(1385,37782326334113491792052260),(1386,1711436583984865325),(1387,14094924830806597451855),(1388,9371900854832250650687),(1389,11363446581224343371796),(1393,23892639749),(1395,1896085269292834854),(1396,12550840484),(1398,1711436585461309493),(1402,4686036005156035461182),(1403,27918278712),(1412,140754468700317),(1413,1144052859521712237),(1414,1085495069048692899),(1417,8560329682332281020552),(1418,824258248819630228),(1424,563012082405703748),(1425,4612167960218540089417),(1426,139101912670389),(1427,208915598762076),(1428,1914091971288031279),(1429,70426865783568316243320980),(1432,108208232837426736717086790),(1433,208915598770261),(1434,1603340847549096009),(1435,1612358492768493606),(1436,1657386792527667248),(1437,1657386792662171721),(1438,4686035994707386359861),(1441,209464213651492),(1442,1612358492768493638),(1443,210563725279268),(1446,195720318378020),(1447,959370086871089305),(1448,71032730740510171787002023),(1450,1720444884228071518),(1453,1603407919570575428),(1454,106663500783767),(1455,1612349146650828835),(1456,32644797429120939409686569),(1458,102266259726501),(1460,15436701895),(1462,3449191),(1463,130857454854339),(1464,13208364209366475661353),(1465,102266125508775),(1466,4612172441275964235818),(1468,127244054709397895025958953),(1469,14020606462192798883898),(1472,15705358435),(1474,1085494518957334697),(1475,1603340847884443689),(1476,544997684500004920),(1480,855787295844262058),(1481,8670987650768714547362),(1482,4169446102448839639090),(1483,9445818464107210006697),(1486,563016480049299512),(1487,563016481123303480),(1490,1044962119291134120),(1492,569483248557709473859642834972),(1493,104465887043750),(1494,544994935116832809),(1496,9372081028507381448758),(1497,10805797016),(1499,38387564232380472663433271),(1501,1040456322788065461),(1505,1153061704957354160),(1506,3481969),(1508,572019282264440905),(1510,1603335347977494563),(1512,4612172440176251281444),(1520,1657393389933281360),(1521,851249057170686008),(1523,102266796671027),(1526,17181958379),(1527,1058463023441027221),(1528,14228602938),(1529,15168192693),(1531,99517077889177),(1536,544968543952085028),(1539,1896074272699867186),(1540,131957302050973),(1541,15704498285),(1542,11585127268431583174682),(1544,107606351922296704683540516),(1545,113261980065945),(1547,196819964190758),(1551,113261980065942),(1552,563016481458839608),(1553,52178243255080958149180773441946755098),(1554,13825990839),(1555,13208364209366475890755),(1557,1058450378654703779),(1558,1720444883825385566),(1559,1720444883825385563),(1561,4686036004055584063548),(1562,208915598770267),(1565,15772180658),(1568,129208119943349),(1569,8892371074559071535267),(1571,115463336817676664797782057),(1572,69822948220969),(1575,115463853326510728799469615),(1576,210015244214303),(1577,210015244181535),(1578,11437481256048577101871),(1580,1711436583984865309),(1581,208915598319645),(1583,132507057873052),(1584,15772065955),(1587,1720444882952609847),(1589,195720318378052),(1593,13135225823437870047300),(1594,103366643867802),(1595,13355951675504417628234),(1597,115461271264297046370148446),(1600,129208119943351),(1602,100617059377302),(1605,8892402629444485013660),(1606,15772082339),(1608,112162736890010),(1610,89464975092337560468619289),(1612,9297996782744386895935),(1613,117110136520861),(1614,8781505959233624285350),(1616,4686017992405652463672),(1619,824258248886730900),(1620,11437260581316170539046),(1622,1693453527530406009),(1623,8781690615065019236521),(1625,229255087276082),(1627,14094370921041806483550),(1628,8486358058452586397846),(1630,1878054926186668085),(1632,140754468823253),(1634,8781695141207789322393),(1636,210015244656719),(1638,124807321936022),(1640,1139515171880190122),(1642,11437553315291949621270),(1646,13208440772759499759657),(1647,1148557005751206058),(1648,104465887019161),(1649,846776247090700436),(1651,1878059874593038386),(1652,14899667097),(1656,810731503931039785),(1657,1080992568865448047),(1658,9372081028507380973679),(1664,14093884491596361588791),(1665,1153060607122931818),(1666,16912679036),(1667,1022595298863129988764095176786),(1669,1080995317913796767),(1670,12175328514744127152194),(1672,7018411948854286449054533474811925),(1674,14093884491596093153335),(1675,229256563843149),(1676,14021128846211247677481),(1678,1153060608599883932),(1683,1603340845535633449),(1695,1711436583985127484),(1697,1878054926387961875),(1700,1801489334609272867),(1701,12550856857),(1707,195717969240100),(1708,208915598368813),(1709,1720444883825385534),(1710,100067638714425),(1714,1720444882751307807),(1715,116560447348790),(1718,1153061708111863998),(1719,1062978720179380399),(1721,111232391533909935412068392),(1722,886454532439454422123831173156),(1732,1153061708111470767),(1736,23891640325),(1739,13020602547),(1742,9371999958213174616116),(1744,1603350193397932105),(1745,1139539913106489500),(1747,1153060608600146101),(1749,15906611389),(1756,886441843551989962457528729658),(1758,195720318345284),(1761,113261980008599),(1762,107605761446326966176481300),(1763,120960574726297),(1765,15235383493),(1766,4612194985665668800585),(1767,9372081028507381481530),(1768,13355938164705535516714),(1772,25502392397),(1773,195721459228708),(1774,1603350194001715241),(1776,139104395952309),(1780,1720444884026318895),(1781,1720444884227645487),(1785,208915598762075),(1786,103366241173541),(1787,1878100562362212459),(1788,4686036005154961473596),(1789,878300893853974677),(1791,1468225710895726663),(1792,210015244501039),(1793,837768498012176421),(1794,17114587310),(1798,4686036005155968368732),(1801,13356212885382383886434),(1803,1144016572014460980),(1804,11437553315291882373142),(1805,1873567271356948535),(1817,128653061988458),(1819,71335294344902343740719266),(1824,9372026955621683495024),(1827,959378882964111513),(1830,959366237238042777),(1832,107605761603952953134563373),(1835,120960574849045),(1837,132507192058014),(1841,563016479982190648),(1842,208915598811227),(1844,13691756725),(1848,1139527815861182617),(1850,229256563884123),(1855,1040440927007817886),(1857,7342702750563246543845719276347490),(1862,8707921670213134147747),(1867,100617260679327),(1870,9372081028500267327591),(1873,855784545655709849),(1874,9408717783985095516313),(1875,792726454291169432),(1879,1153060609002479789),(1880,1153022121666224288),(1882,1135019818724311220),(1887,102264782921786),(1888,107602220121856116385284149),(1889,1144028117624897718),(1891,139104060407995),(1895,1040435979809603759),(1897,824257698123431988),(1900,126454038732902),(1905,1612349146919657510),(1906,13135216819544397938756),(1910,9372080998817211940988),(1919,138554573144173),(1920,8707921672961711882405),(1927,128657088520298),(1930,1711499815500619836),(1935,9371900854832117121145),(1938,995395035397914781),(1940,9298212981914779746415),(1947,1612347497383387183),(1951,4612172441275964235802),(1952,102266595188891),(1953,11585118260682169860122),(1954,1603343596663513133),(1956,199567937781810),(1957,16912449657),(1967,13020651699),(1968,15168192699),(1971,1135006073419169829),(1977,15385080012813586153514),(1980,103914654646424),(1985,15503630499),(1986,15906537669),(1988,9408879933363896836265),(1989,114856808138313647308800092),(1993,102816619552937),(1999,15503966415),(2000,103366375415972),(2001,873797844385079445),(2008,8633913994994082898026),(2012,126458065264742),(2026,117110539198617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474881 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc43148f3f0ca9 0x1504202833d0212 0xcde0ee852d0a86 0x34c19dcf5f0b95) (w 0xcdc3bf86550062 0xf3414382090462 0x46c2d186050c0e 0x63432986f50436)) (q (w 0x15942b081a70c92 0xe1401c43378ad6 0xa1c10480d30026 0x168c0d88605079a) (w 0x48c0c0439b9ade 0x2f14534854e87c7 0x316c6fc886710be 0x189c314833d06f6))) (q (q (w 0x12fc0ee82070e6a 0x4ec19b81a70292 0x9f40bd8259011e 0x3574093816505de) (w 0x18a43ed43e98196 0x150c2a0833d06f2 0x52425f81dd07d2 0x23c09d8337034e)) (q (w 0xbbc13e817b04b2 0x32c6ae812702ca 0x69c20f814887d3 0xe746f58875178a) (w 0x15ac2b4833707d2 0x96413e808f0276 0x69c0bd81270196 0x23e1778d5d02ca)))) (q (q (q (w 0x3ad47c484030831 0xe8c1428a57005a 0x14cc59c8b75055e 0x168c3038231097e) (w 0x20ec40780dd0252 0x69c3108149000e 0xb6093865502ca 0xe9c12684cf0d55)) (q (w 0x6f420585a71e7e 0x31ac1c8864f1b42 0xb414e82251bb6 0x9640bd827d0c92) (w 0x23c06e81dd0196 0x219439b814906e6 0x1884480885f0f76 0x49c32a8165034e))) (q (q (w 0x23c06e8dcd1aba 0x5940d386210292 0xe9c79f402d9aba 0x102c26784a301fe) (w 0x29146de826d037a 0x46c34784930b26 0x219442f8737005a 0x7740bd86211202)) (q (w 0x23c06e8149034e 0x1954003883b1042 0xb66ae8165024e 0x16f42dd81e5084d) (w 0x1a2c303412996be 0x574289413b849e 0x15841a9851b025e 0x1c3c3cf87a30c02))))) (q (q (q (q (w 0x193c15a84110f82 0x217c0de86490ca2 0x1ed46e68b391642 0x20ec25f85331cca) (w 0xa7411283910332 0x49c0ee827d040e 0xb41de80dd0292 0x5940d38621011e)) (q (w 0x1b1c09d412f9aba 0x1c3c2b08e050022 0x14cc6e68649012a 0x3740b28149034e) (w 0xb41de8621025e 0x35740b281a70196 0x13dc1964011811e 0x357400880cb051e))) (q (q (w 0x23e2b58128805b 0x75a04acd5d09ed 0xf542b28bc901ee 0x52401682ef04b2) (w 0x357404a8147034e 0x11f453641298022 0x5ec12c80f7053a 0x19540d38149097e)) (q (w 0x2540a381291d8e 0xbbc6ae80110196 0x5e42ad4011805a 0x82471b83d3081e) (w 0xdc40a1402d85fa 0x3042b3807f0b12 0x8e411a82e9003e 0x17c426381dd0caa)))) (q (q (q (w 0xda200fc44908fa 0x1fe36385a90802 0x9fa04ac0071c35 0x166c0cc882110e2) (w 0x11f414e812702f6 0xbbc6ae801d0236 0x30441181648183 0x3574008827d059a)) (q (w 0x292404786fe8183 0x31ac265881514d2 0x2a1419682130ee6 0x5ec09382d303ba) (w 0xbbc00e847d0292 0x59414e811b0b36 0x357432a8d5d0022 0x740608655012a))) (q (q (w 0xbbc6ae817b024e 0x1594263851c811f 0x5dc27182bd065a 0x1294240848302fe) (w 0x12ac54b86491cb6 0x49c1698b970d7a 0x23c2ec829d059a 0xea413e80cb0022)) (q (w 0x5ec1778d5d0caa 0xaf424184a68183 0x158435b8935198a 0x2cf461986490212) (w 0x59404a83731e7e 0x176416681270e42 0x152406041298752 0x5ec32a8129172e)))))) (q (q (q (q (q (w 0x23c6ae847d05de 0x9f412c80cb0022 0x4a62ec803c8183 0xa94215840106c9) (w 0xf6c7af81290952 0x2e5c35b8b6f07ba 0x1764166818f1cb6 0x4be218832e8253)) (q (w 0x120c24084e30a95 0xb3435b812f01b6 0x23c6ae85d90292 0x9f412c80cb0022) (w 0xeec28f83e281b7 0x396c33e82ed01ce 0x59409480db0c92 0x11f404780c10a16))) (q (q (w 0x3574065825904fa 0x13ba047c2ef0022 0x30640f8479094e 0x88a06dc2cd0bb2) (w 0x5942b083cf0a66 0x14cc2b282228253 0xdb409481810246 0x39c32a80d307be)) (q (w 0x220433a8095031e 0x39e02681650c92 0x18ac3628b5f0919 0x1bdc4398b6d0b26) (w 0x3682094c56505da 0x1db2097cdd913da 0x19a411f81bd03c6 0xcfc094879d0a36)))) (q (q (q (w 0x164c3628b3d068e 0x7142d9412985a6 0x4bc39b81290c5a 0x380401941298b26) (w 0x21944398ad518a6 0x164c097803b0252 0x1e5c11f41298aca 0xe7415f81bd0eae)) (q (w 0x133c2668c5301fe 0x217c33486c514d2 0xdec62c822310ca 0x159459e812900aa) (w 0x59416981dd0a66 0x11fa02ac5930076 0x109421b809d179a 0x6c40828ac50b52))) (q (q (w 0x319c37d8655062a 0x1dfa082c59303ba 0x96c10c86550752 0x1342094c7970bce) (w 0x355c1828a47017e 0xd3c08285610252 0x4b401d839d06be 0x1eac39b854306f6)) (q (w 0x164c43286c516da 0x217c5348c5305a6 0x217c53486cb18b6 0x7943aa40bf98b6) (w 0x116a082c3af0cd2 0x119404e828713d6 0x2b1c5af8423084a 0xa1c2d486048253))))) (q (q (q (q (w 0x2e4067854a8277 0x6c47af8b5d0802 0x96443880070caa 0x1340b28149024e) (w 0x32c09d8d5d0022 0x18b40e28b428173 0x314c1ce833d0e86 0x15405f81050172)) (q (w 0x39c2c9803b025e 0xb3409381dd02f6 0x5942f382ef0292 0x23c06d811b009a) (w 0x9f412c80cb0022 0x4600880351aba 0x100201dc9350c09 0x23e08f813b1916))) (q (q (w 0x100205cc03113f5 0x5e405b40bf9482 0xc4205bc3d3081e 0x21ba065cf0109c2) (w 0x33e36385ab0b52 0x17d42f886630895 0xa341fa874881cf 0x2b5c2f78dd10ad6)) (q (w 0x30b42cd8ee3168a 0x75c222811b003a 0xf34207414388fa 0xf542c3840e82bb) (w 0x2a3407a89e882f3 0x2cec0a440f599d2 0x74c274865482f7 0x1b0c1a585128303)))) (q (q (q (w 0x26840778dbc831f 0x8662b3839c8427 0x7fa111c565155d 0x8ba0ffc1d91162) (w 0xc3a089c0490226 0x136a11acc3b17de 0x13741e942399426 0x48c440424d89d6)) (q (w 0x8241e9808f811e 0x16a422a860484b3 0x9f609e82fe84db 0x12d213fc6231669) (w 0x140c2144285837a 0x1e64611833e851b 0xa7616a851b0b4e 0x1cf2152c3210021))) (q (q (w 0x67c0f342bd85ae 0x15b424c8510833f 0xb5e62785ae857f 0x25b2177c38d0dd5) (w 0x2c9468e430591ea 0xc3e6d383e707a2 0x8c0128dc51119 0x3abc2914023804e)) (q (w 0x7042d940258c76 0x1302013c5950c36 0x52c01541c19406 0xb941778acf1e4a) (w 0x862015c63b071a 0x8fc3b742198ac6 0x3d242f842ef83c6 0x118c2b085248623))))))) (q (q (q (q (q (q (w 0x2b64158431596aa 0x11c4760432d9362 0x32ca197c9b112ce 0x260c4b789c905a6) (w 0xcb6552832c866f 0x21a1a5ccf10585 0x34c6684087885e 0xa1c1e685fd1ebe)) (q (w 0xe1c3788da30a6e 0xa1c1e5840686d3 0x1014091801286e3 0xcb44d9438d82ba) (w 0xb6c1d48554865b 0xe9e68a892519aa 0x1f421d7c3d506d1 0xf440348249059e))) (q (q (w 0xe1c172836907ce 0x15942818432859f 0x2d542318b891992 0x29a4427875312ae) (w 0x28da1ddc6cd109a 0xac432683a30a4e 0x131c2978d068563 0x1b240438d968797)) (q (w 0x147c1c643d18b46 0x11c401480f6871b 0x14021edc1f909fa 0x821eec0110052) (w 0x8543538d27087a 0xdfc131865700b2 0xd4c600813d0f86 0xb4c50681c302ea)))) (q (q (q (w 0x2f144278aad0db2 0x37ac3d78855151e 0x86366884d14d2 0x3dc02cc95112ce) (w 0xd140788ca109fa 0x213c5588aad0046 0x8c02c42158d9a 0x1b344278ab1155a)) (q (w 0x21345348cc909fa 0x3c410a83af0d9a 0x1660fc83db068a 0x5c53f807f0f25) (w 0x4ac3e883a301a6 0x2ba450083190e9a 0x5e1c38bf700d6 0x5c02c80f71acd))) (q (q (w 0x7e4366884d14d2 0xaea00bc3dd07b6 0x2134534856516aa 0xc5415d40598d9a) (w 0x29a402c86b907aa 0x1b344278753109a 0x140202cc0170022 0x7e402c80f79faa)) (q (w 0x21f4010898080b3 0x4ae00883051942 0x26044b68cc90041 0xeec09583d5062a) (w 0x29a43a9834509a6 0x2ab45588023109a 0x860088cad109e 0x2ab401084fd065d))))) (q (q (q (q (w 0x16407b8cad109e 0x107400b81f901e2 0x29fc27e8ad8802f 0x2fc2010c84d14d2) (w 0xd7c3b38789074e 0x33246f58169073a 0x21343d78a690f7a 0x8410386cd109e)) (q (w 0x443668be70486 0x6845f84021802e 0x359c12180170042 0x13f419640218486) (w 0x8463d8565098a 0x44366884d14d2 0x1ccc0664021802e 0x27e202cccc104d2))) (q (q (w 0x41c5d240cd814a 0x2d3c13480590257 0x7e40108501072e 0x31ec2b284c480b3) (w 0xc7c0778b4c842b 0x85443987370a06 0xe5c00b8253036e 0x140402c81f90042)) (q (w 0x90c2804017883a 0x7e46a580168043 0x56430e86f680b3 0x264c44a86110a06) (w 0xaac6798b8100b2 0x166010801703f2 0x1654308879b102d 0x352c7d889631c06)))) (q (q (q (w 0x840fc801700b2 0x140c11489a080b3 0x1640d082ab19e6 0x8601081f9002e) (w 0x8aa02cc3b719a1 0x168c18c87930472 0x5bc767827481df 0x56617180ef184a)) (q (w 0xe5c06c83d51b45 0x856286850082df 0x3be0778c25131d 0x69615381a51231) (w 0x19c305841b050d 0xc647d181d10b52 0x8e614d82748453 0xe5c00b821503f1))) (q (q (w 0xc9200bc41d0042 0x35243a54021984a 0x8f611e8802842b 0x12b200bc0170189) (w 0x31843648263810e 0x8aa13ac3971776 0x6a61298b4f0352 0x3be17180ef02b1)) (q (w 0x8f20acc0b5002d 0x2ca4474822b89fe 0xb9c4bc89a10426 0x134c15c831f0a06) (w 0x1f4c42c828f0c1e 0x2b8c42a8bc50ea6 0x213c3fa84cd155a 0x9cc5f380110d9a)))))) (q (q (q (q (q (w 0x5c06e83831702 0x3cdc115421382b2 0x11ec6738b8911d2 0xb4c197898d135e) (w 0x359c27e85031e1e 0x2f1450f8ae30dca 0x216455687d30ea6 0x374366884f10aa)) (q (w 0x56400880170572 0x28c2109c41d0426 0x3de45e1422b8e2a 0x1a540f982c11d62) (w 0x12dc05a822b1a16 0x204c38a83c30e12 0x5c115821283e7 0x24446fd80b08457))) (q (q (w 0x29cc6d5848909da 0xa7c1478c0907c2 0x204c12584b70d2a 0x2c638a83c30e12) (w 0x564109824b126e 0x6aa0acc22b002e 0x6ae527807d06ae 0x30245c986890e0d)) (q (w 0xe7c0aa86c719c6 0xf1c00983bd072e 0x1c5452782a9078a 0x106c00b815900fa) (w 0xd6c03e80dd0356 0x5a0aac01702b2 0xda109c1590356 0x374109841b02a2)))) (q (q (q (w 0x5c38a807d06b6 0x51a00bc15902aa 0x1f600b803789ee 0x14140a441518486) (w 0x15940bc41558242 0x69c0a48bc90ac2 0x11140a881d7002e 0x9ec0a44179802e)) (q (w 0x6340eb8179028e 0x5c0d3844502a2 0x5c130828e82f3 0x1d4466f421382f2) (w 0x105463b801f0882 0x201c41584230812 0x210c5ca87730462 0x131c29783110d8a))) (q (q (w 0xb4c23e8213028e 0x166c09381f303a6 0x2fb40eb864b01ba 0x5e405a811b0e2a) (w 0x9d200fc017034e 0x1f41348e710592 0x2f240a44179803e 0x1d4c23141f3834e)) (q (w 0x2cec13c883b0882 0x5c0d3814903e6 0x11f40eb818d00fa 0xe5c13b844502f2) (w 0x2c2200fc01f002e 0x146431e8acf0a46 0x5e6242814680fb 0x2a14109c501006d))))) (q (q (q (q (w 0x9da00fc01f0457 0x16c211ec017072e 0x14e2c98053041e 0x28da03ec72100f9) (w 0x6340eb887d0392 0xbac02c823102a2 0x7bc0d381270402 0x16600b8445003e)) (q (w 0x3bc13481a5126d 0x16400f808d072e 0x53411c8baa81df 0x8945a386f90746) (w 0x6dc077818d08fa 0x111402c8397011a 0x5e202cc017003e 0x36241c18d6d01ca))) (q (q (w 0xf0c38484b7003e 0x5e2046c8130e2a 0x23405a824b0162 0x16600b8059047a) (w 0x23602c8a85006d 0x54046801f1e3d 0x24da00ac059150a 0x16400a8d4b150a)) (q (w 0x2d3c64d8170802b 0x106a046c3970e42 0x37841be839f0916 0xb8c0468721004a) (w 0x140200ac059002a 0x9da012c159150a 0x9401b4059870e 0x2c60268150811b)))) (q (q (q (w 0x69c0c6842d0291 0x111404681d7150a 0x94093801f03de 0x1682058c0250162) (w 0x19540e1887d06da 0x16468181a704ee 0x2340588715150a 0x4401281ef024e)) (q (w 0xaa012c015003e 0x68a015c6b30e42 0x43c07f850f03b6 0x144428984490222) (w 0x201c1d887a905d2 0x1b143be86650cc6 0x159412a86550302 0x1f4015852f098e))) (q (q (w 0x540e981dd004a 0x14040a3801f03de 0x1d4c70982e08057 0xb9443882b3082a) (w 0x6045aa8a931002 0x5429784c70aca 0x7c0f78025072e 0x140401581a7028e)) (q (w 0x16cc0e482b080b3 0xb946fa808d968e 0x6ec16f40b1872e 0x21c45a38c071a86) (w 0x1a5c25d84bd10e6 0x19541d48a6d1a02 0x63402c80b104aa 0x94222802b034e)))))))) (q (q (q (q (q (q (q (w 0x7bc00a81d303ba 0x75c23e8147003e 0x8f2015c501044a 0xae012802b006a) (w 0x280420d8e8d0451 0x24dc0358bf715d2 0x94015801f0d6a 0x734114879080b3)) (q (w 0x1b8c29183e715d2 0x1641878369059e 0xac012801f05ca 0x1ae09586c880b3) (w 0x2d600f80b18b46 0x46c3298a291a29 0x7bc0e986bf016a 0x9dc222801f034e))) (q (q (w 0x2a02077c397009a 0x2d408d410f8ca6 0x95432a80ef021e 0x69c13b844500b2) (w 0x941cb802b009a 0x7c0f7801503a6 0x2a1400b402b8a02 0x8ac0f9404d8056)) (q (w 0x1340eb84450aca 0x2340db8ae8809b 0x75c1128445098a 0x1f400b81a708fa) (w 0x9401581ab009a 0x7c0588246809b 0x2a1400b8029002a 0x9401581ab009a)))) (q (q (q (w 0x15940b784ae802b 0x2a1400b8445002a 0x9401581ab009a 0xb342ec8b12802b) (w 0x7e143852a802f 0x960b58c471295 0x47c014cc5f011d 0x2e7409f88a08057)) (q (w 0xb5400c404d86f6 0x166338839a8033 0x7dc15083c11d45 0x48200bc0170092) (w 0x543ef407d9a96 0x86c5598be0811b 0x71454e408f873a 0x6442140b586f2))) (q (q (w 0x2f8c63a4019844a 0x19c41cd80310166 0x25cc3078c0b0b46 0xa44b640ef802a) (w 0x17441b28027023e 0x1b7c61a854306da 0xbac1db80ef173e 0x25240d08e171bb2)) (q (w 0x2ab44b7888d12e6 0x54366884f1506 0x2fa014c96f002e 0xe6c615804f0912) (w 0x3f403483e10b46 0x47c07d825712da 0xd8c2e883150246 0x150417583b718ea))))) (q (q (q (q (w 0x1a6c0c981a11c2e 0x213453487530a5a 0x2a0c36f814106da 0x214431086cd109e) (w 0x22344ba80291842 0x1bea027c01512e6 0xeac0ab8cc903da 0x25cc4468aab12c6)) (q (w 0x2a0c534804f002a 0xa4366884f109a 0x54059402992ea 0x38042818466809f) (w 0x15142b28c530272 0x18ac0278b9d0342 0x25844ba888d12e6 0x20444268a690052))) (q (q (w 0x118400a86cd10ae 0xb5a027c01512e6 0x2f9c05fc3a902d2 0x185c338839b12c6) (w 0x25cc2dc860f1816 0x25bc3d78a6912c2 0x17f41b340ef802a 0xe6c62f811f0a6e)) (q (w 0x25b42d786710746 0x174413380270512 0x6844b1854118a6 0x1b7c296836d0282) (w 0x25cc2dc80ef173e 0xa44b08975111a 0x2a3c4278a83155a 0x1b344268a6910aa)))) (q (q (q (w 0x54027896f1292 0x99c22c8c10804f 0x6841af85d10fb2 0x2ab42a08cc918a6) (w 0x29a46f58855178a 0x5044468975109a 0x213c54186210dbe 0x25cc42889490d9a)) (q (w 0x84c2698027002a 0x1512013c02912c2 0x2044633858f0272 0x2e74426885714d2) (w 0x12e405985650d9a 0x183c605862b09de 0x25844ba888d12e6 0x9c16685d90052))) (q (q (w 0x17c0f4404f802a 0xb6c1d48925189e 0x2ab419e85d10f0e 0x21343d78a69109e) (w 0x11844b940fd8d9a 0x13e4b7804f002a 0x14dc1d185fd0d61 0xe6c03485af023e)) (q (w 0x1b043388479189e 0x376c2d9896312da 0x3f412b82671ab2 0x14b40a0854118a6) (w 0x1ebc07786dd0dbe 0x21345568a8314d2 0x25cc2dc86cd109e 0x544b78961111a)))))) (q (q (q (q (q (w 0x17c412e85d081df 0xb34077410f93f2 0x13c4b785d9040e 0x13e013802912ea) (w 0x23c13387d71821 0x140c2a08c5301fa 0x37ac42a8bc5155a 0x1b7c0a0884d14d2)) (q (w 0x1884366884f1506 0x9c103804f10a2 0x22344ba802912c2 0x16e410984d312e6) (w 0x352c6824027802a 0x540d089990053 0x166464a82f4809f 0x8340f5800d0002))) (q (q (w 0x360e18289056e 0x159453f87391531 0x1c1a387cf106e 0x316430b862d0c56) (w 0x2ac45348023009e 0x213c4268aad1506 0xc4c01385b90d9a 0x11dc529853c809f)) (q (w 0x17042b2861908ea 0x261c1698a0d0342 0x1ebc53485b91ece 0x2ab45588023109a) (w 0x3be00a86cd109e 0xe7428d856d0a79 0x300450681db0db6 0x2ab40e1800d041a)))) (q (q (q (w 0x29a442a8a8f1562 0xcf430b884d0f5e 0xadc19f87d90f16 0x316431583470f4a) (w 0x18b4366884f1506 0x163c283870281fb 0xe74559856d0a66 0xcf407e894b141a)) (q (w 0x18b43158c59004a 0x1ebc408802301de 0x2a0c5588a8f14d2 0x21544268857155a) (w 0x134c366804f109e 0x8e01385b90426 0x145c3b480a108fd 0x1afc2cc85971a22))) (q (q (w 0x11dc23785b51b8a 0xdfa012c05708ea 0x22cc1a387c71892 0x14f2027c015027a) (w 0x32044c38a0d09ca 0x84c1b789990aca 0x21343d78a690b72 0x26a2050c0150d9a)) (q (w 0x13a077c0150822 0x5405d895d0142 0x10240ba816701de 0x1b042348595109e) (w 0x49436688530d7e 0x8c013895d1ece 0x8e011806d002a 0xbfc28d86db1a21))))) (q (q (q (q (w 0x10c15e800102ea 0x2ac414881c31aae 0xd343b5833f0fa6 0x2a0c68c874318b2) (w 0x26ac366884f155a 0x2a3c0e184d30422 0x31641a387a510aa 0x2a0c68c8743116e)) (q (w 0x19c430786050882 0x37744eb85a313ba 0x257c366884f155a 0x5d2027c01513c6) (w 0x1b0429684091cae 0x13c5d68b9f10a6 0x8c4f1895f0386 0x8e00a80270426))) (q (q (w 0x302a027c0151e95 0x30d4036c60f0182 0xb342ec884f1506 0x1b340278023083a) (w 0x325413282108047 0x1e8c6a589450086 0x22cc16982bd130e 0xa44c34043802a)) (q (w 0x18642e082d30053 0x22cc307805913aa 0x1b344278ab11332 0xfec27540a1802a) (w 0x5d402c80bb18be 0x349c36084690812 0x213c55680a1024a 0x25747b389990d9a)))) (q (q (q (w 0x6841098023004e 0x16417340a1802a 0x304202cc60f1816 0xcfc0e185030fb2) (w 0x376405dc37b0586 0x2a0c6c887430dbe 0x134c366884f155a 0x8c01380a100b2)) (q (w 0x304202cc1a10426 0xe6c3078d27087e 0xd4c2b486f70c92 0x1e943ec87390422) (w 0xc9c1a3833f1062 0x376462d828913a2 0x2a3c5348ddd0e86 0x21544268aad1506))) (q (q (w 0x256436681c3109e 0x1644ed88ab1c82 0x9c2dc821309a6 0x183202cc0150046) (w 0x17c16e40a1850e 0x17e1d48925153e 0x1b1c20081d50715 0x2e1458682e7028a)) (q (w 0x147c217800503ea 0x25e401e87ad0ac2 0x176400b850303f2 0x19242b48aae807b) (w 0x314c0b5839b06a6 0x29a43d78327132a 0x213c426804d000e 0xb244c186cd05a6))))))) (q (q (q (q (q (q (w 0x183c605862d0c56 0x93c657404d9156 0x27441d1838d0d0e 0x314c0b583090b5e) (w 0xcf42968aab1306 0x376462d86dd132a 0x1c53487af0e86 0x16e4427884d1506)) (q (w 0xf402686cd1156 0x1640118027009e 0x764053807a8047 0x8e01180c4807b) (w 0x1b7a026cc21009d 0x18846ec8d910176 0x1dc4556821309a6 0x13c366884f1506))) (q (q (w 0x60a02cc0270046 0x3244bc86a70b06 0xcf44c587a51556 0xdec6ec8503068e) (w 0x29a46c887710dbe 0x2ab45418007178a 0x1b344278855109a 0x164103862110a2)) (q (w 0x6540138023009e 0x5401a89da8047 0x381438940278046 0x30d4395860f1ade) (w 0x1c01a89950a66 0x374366884f1506 0x13401380230572 0x2b6a011c02301ba)))) (q (q (q (w 0x1702013c2d304fa 0x26644598043004a 0x10c3964025802a 0x2a3c50f80ad07da) (w 0x2e1c30c8a5f1166 0x10e00a89d5139a 0x146c0de811d1489 0x20bc15e87f51ca2)) (q (w 0x164c459835106be 0x13600a8ab1155a 0x345c33c84d91ac9 0x2a0c6ac859315ae) (w 0x1641bb87e680b3 0x29a442a8a1f109e 0x16ca02cc6cd109a 0x1ee31686df04ce))) (q (q (w 0x2ee19b862111a5 0x14841f780250e59 0xb64361856514fe 0x5445984750b82) (w 0x32441ff8258804b 0x261c02180250056 0x183c23a85c105a6 0x4940d08eed14be)) (q (w 0x84c269895d1ece 0x2ab44b988b30d36 0x2a3c42787d31562 0x29a4030859315ae) (w 0x1b3442a8a1f109a 0x544f18023139a 0x10242bc89ea804b 0x1924794804386d6))))) (q (q (q (q (w 0x7640768a670026 0x4d47c98091152a 0x26641698987076e 0x2ab42c98cbd0fea) (w 0x544e686cd109e 0x30bc0ce8b368123 0xd443f689d51e52 0x273456b835f0f12)) (q (w 0x133402640c1802a 0x108c4f48d04809b 0x179c0268d49052a 0x1a6c26983130182) (w 0x213c04882070ea6 0x2b5c0308c51069e 0x29a42c98855143e 0x544e686cd109a))) (q (q (w 0x29fc0f18050818b 0x32644928cd51ab6 0x1dac3ce80c5130e 0x2664628834f00ee) (w 0x164c56b87af0f7a 0x287c4268a6900c2 0x2443618e5110aa 0x1b344278aad1562)) (q (w 0xa2028c015139a 0x2b5c617804d18a6 0x213453480610b26 0x1b344278855143e) (w 0x147c1134029802a 0xedc7c98a95032e 0x2b41fb85f6809b 0x544f189d51e52)))) (q (q (q (w 0x316283865c815b 0x18bc02b837f0602 0x213c5568ab11ca2 0x20bc1a787c50ebe) (w 0x1ebc361816906a2 0x215450f8ad700c2 0x1b344268a690b26 0xa1c28f82ac8193)) (q (w 0x13541b3809d049e 0x2284405836d0746 0xfc426880a3014e 0x179c01580c91b7a) (w 0x1fb43ce823b015a 0xd3c1a880771a92 0xa4026898702d2 0x1b0c7288051068a))) (q (q (w 0x2b5c03080250122 0x1d4c50f8a690f5e 0x21544268aad1562 0x278c2c986cd109e) (w 0x84c2698973139a 0x9600a869b0046 0x15ec05e85030089 0x84456d82d30fea)) (q (w 0x2ac455681c3001a 0x21345348855151e 0x1e843c38741064e 0x316c19f87d9067a) (w 0x213c5418dd90e86 0x1ce429e400d8d9a 0x29a42b28df30a66 0xfac1db81348053)))))) (q (q (q (q (q (w 0x228c16982bd12fe 0xab4127851e808b 0x192404e82870c1a 0x25fa026caaf196e) (w 0x2ea4104816b1922 0x1342b08569055a 0x16542bd802b0e72 0x1143fa85911702)) (q (w 0x20cc00689550052 0x264419e8327067e 0x1ebc6ec8c5b0e86 0x2134541800714d2) (w 0x228c34d86cd109e 0x84c269802312d6 0x1b0c0628174801b 0x127448b80648053))) (q (q (w 0x133c2998e010cd6 0x29a42b282231be6 0x382022c6cd109a 0xecc18d80a70a0e) (w 0x1d8436183090b5e 0x21343d78a690f96 0x1d7401481e90d9a 0x1146a48787067e)) (q (w 0xcf441983270eca 0x316c1a687d3000e 0x2a0c3a188a31bb2 0x39c18185c48053) (w 0x1ce430b8b5b1bb6 0x2ab435f823b0052 0x29a43f287950ea6 0x1146a486cd109a)))) (q (q (q (w 0xcf441983270eca 0x316c1a687d3000e 0x2a0c3a188a31bb2 0x25fc6a58ed88053) (w 0x29a43d7802902d6 0x264434d86cd109a 0x134c011896b000e 0x273c57b800d0426)) (q (w 0x1a02006c0250046 0x14b4059838d0056 0x17446298b9d12c2 0x367400a8d170b16) (w 0x15ac6288aaf12c6 0x29a442a8a1f0b16 0x2ab4541807b109a 0x25d42c986cd109e))) (q (q (w 0x1161e682ac8053 0xd941c580d30a3e 0xdb4683804d8056 0x150c4b1872b0dc2) (w 0x1fd416880290f7e 0x21345418593004a 0x1b344278aad15c6 0x1464ba800d0046)) (q (w 0x163c22685030381 0x150c2b284cd0a2a 0xfdc05384d080cb 0x25241df81e10636) (w 0x268a056c9610d86 0x81c0e385b507e2 0x2b43c087d71a92 0x25840b4839d069e))))) (q (q (q (q (w 0x4e4032802b18ea 0x1cac370836d0266 0x1efc2a18963164e 0x18402886c30052) (w 0x134c4ba8d1715ae 0x287c3e9869b0426 0x21343d78a6910aa 0x8c57188571022)) (q (w 0x213c5568a8300f6 0x9400685930d9a 0x28b41f884648053 0x1460e181b914be) (w 0xbc09a80430025 0x2f9c6708ebe805f 0x14cc0d6404385a2 0x302c5d6808a815b))) (q (q (w 0xffc31982588117 0x31601585cb0167 0x1bec1d180430116 0x2f9a021c2d10426) (w 0x36f460580c51592 0x2a8c211842513e6 0x2b40218207033e 0x1fd416882bd07d6)) (q (w 0xe8c19f87e10f12 0x162c2b58c530df6 0x287c56b806118b6 0x345c4268a6910aa) (w 0x164c541807b000e 0x8c4278aad15c6 0x1972021c2130d9a 0x146361817500a2)))) (q (q (q (w 0x1334299844d0a29 0x2a8c1fb828c8117 0x1440458d4903ce 0x30b411f81630086) (w 0x1f843ce87ed0df6 0x15ac629875d0f12 0xd1c02d834d064e 0x18462d858b067e)) (q (w 0x84c2698d1715ae 0x215450f87d31562 0x8c571884d14d2 0x164c5568a8300f6) (w 0x10e366884f000e 0x3163158541173d 0x26242838d4b128d 0x220401740c985a6))) (q (q (w 0xbe1db8a9501da 0x317c14383fb0a6d 0x146c2328129013a 0x16ec5af83f70852) (w 0x1d4440866d141e 0x1f842c9869b02b6 0xfac19d409d8bce 0x146c23f802b0166)) (q (w 0xc5c40581e3014e 0x11fa04ec09d076a 0x78c053866d184e 0x34c18b880b091e) (w 0xbc4c4809d0746 0x179c11f805112be 0x2ac4556869b09a6 0x21343d78855143e))))))))) (q (q (q (q (q (q (q (w 0x213c3fa875d1336 0x104a028c5930d9a 0xfc420b81bd08be 0x275c63985b3186a) (w 0x1d4c26980511616 0xc9c0038855143e 0x1f3c3ce833f0fb2 0x16c3f68347106e)) (q (w 0x2a0c03d8c5b018a 0x1b3442787f5155a 0x35d2028c0150b26 0x46204ec5930386) (w 0x299a053cc5503ca 0xc8c4eb81d90cc2 0x26241db82eb005e 0x14404e895f014e))) (q (q (w 0x215450f8a8f0192 0x2ab4571884d0f5e 0x1b3442780071336 0x9400680290086) (w 0x20a2006c0230426 0x162c5068bb11a96 0x1d0c62d84351b9e 0x2b8c3d78a83000e)) (q (w 0x215450f884f155a 0x654366884d14d2 0xea410a4025802a 0x3bb46e782070122) (w 0xd3c11185bd0df2 0x9474e8aaf0ad6 0x18410984d301f2 0x29a40ca859315ae)))) (q (q (q (w 0x1b3442a8a1f109a 0xa600a8023001a 0x2a443fa8d731bfd 0xa41a286a105a6) (w 0xd4c1a8879f0fc6 0x2abc37c868d0ad6 0x3e40128e9d13b6 0x164c56b8bc5109e)) (q (w 0x29a442a8a1f00c2 0x65401186cd109a 0x25fa012c015001a 0x93c5d4835d141a) (w 0x271c1c680890506 0x1b7c296836d062a 0x21447328cc91b9e 0x1c3a18c5b0c42))) (q (q (w 0x944e689c9018a 0x2a0c3a98a690f5e 0x3e4366884f109a 0x54011800d032a) (w 0x305a012c035001b 0x97c32486890bae 0xa5c11f402985d6 0x78c5af83170ede)) (q (w 0x260c361851b037a 0xdb43ce80290176 0x3e2c370833f068e 0x287c29980c51cca) (w 0x1c42687af10aa 0x31642c98aad00f6 0x374366884f1506 0x37404b85e70572))))) (q (q (q (q (w 0x213c5568ae3001a 0xa601180250d9a 0xbba017c7f11529 0xd1c28d879d037a) (w 0x10e1698593067e 0x2eb41e484390d4d 0x10c25e862300a3 0xb4c34787f5099e)) (q (w 0x3742f3802f130e 0x26645568f450b26 0x14c2de4043802a 0x3bfc1408b29175a) (w 0x2b8c50f8bc50b26 0x16d2029c01513b6 0xa743ec81bd1346 0x2ab47a287bd067e))) (q (q (w 0xb541eb85930fea 0x142048c6cd109e 0x24425e86231652 0x10c16a87f5099e) (w 0x37426980530bce 0x215450f8bc50b26 0x2ab44ed8f4515c6 0x10e00a86cd109e)) (q (w 0x4c42c78a6b0131 0x14629a8057026e 0x4e404c8d0d0b1d 0x86402888a10266) (w 0x133c28d84c90fd2 0x9c3fa83d7037a 0xbc4c382d30d1e 0x1f4c55885930bce)))) (q (q (q (w 0x215c4088855143e 0x1b344278aad1e8a 0x5406e853500ae 0x205c2818284804f) (w 0x3bfc77289d51652 0x2f143a987d30b26 0x276c7a28ae310aa 0x54366884f155a)) (q (w 0xf5c000829c805f 0x266416a89ef0fea 0x164c0218057004e 0x3d1457187bd1562) (w 0x1b344278aad13b6 0x134c06e802f0bce 0x3415c8213002a 0x601280290046))) (q (q (w 0x14cc42880351391 0x3406e8001139a 0xf4a000c0150046 0x3d7c034828707f6) (w 0xe1435883650492 0x125a006c0b30056 0xdcc16a85430186 0x9e316859e804b)) (q (w 0x2f40e287370791 0x1b7c10e8bd110ca 0xdcc0ee8025004e 0x540b281270caa) (w 0x1eec0988240804b 0x150c42f849715a6 0xb54316802718b6 0x4c432e402986e6)))))) (q (q (q (q (q (w 0x96c36287bb1e86 0x8745e8886510be 0x1e7401280290dbe 0xd7c03b839d0eba) (w 0x21c456b806118a2 0xb5400383731042 0x49c0b281dd0caa 0x112012c0150b26)) (q (w 0x3401580d30662 0xbe45108dc4801b 0x2ac455680a905f6 0x2f3428d40298fa6) (w 0xa41eb87f5082e 0xa63ec8593155a 0x1bec26b815f0739 0x20844388ad700c2))) (q (q (w 0x15942c98029101e 0xa61a6876b067e 0x3ac440845d0025 0x1d6c101832b1d2e) (w 0x30ac1b18bb3049e 0xedc1758d4b18ea 0xdb4014805503a6 0x77462d86e1004e)) (q (w 0x179c22285b90d36 0x18b43078533068a 0xa600a81650c56 0x314c0b1808b0359) (w 0x16c01387ed073a 0x1f04315862d0a66 0xae2b28a690df6 0x1d3c0e980c300f9)))) (q (q (q (w 0x14cc0c2810b18a6 0xbe00a816506f6 0x5f42c781890a11 0x542b281650a66) (w 0xd4c35087ff00aa 0x1bec015802f805e 0x29a44088ad700c2 0x217c434886b16da)) (q (w 0x774315802910ca 0x179c2c9869b02ca 0x542228565068a 0xe7462980ac8053) (w 0x77419f833d0a36 0x3fa015c01502ca 0x130c04c84cf02c6 0x1f040ee846b081a))) (q (q (w 0x540b28c3510be 0x10c017802a8087 0x2d42d985b1037a 0x199c33486fb0e6e) (w 0x21c4432885f10d6 0x39d461a82ed101e 0xd1400685650052 0x59426985e7004a)) (q (w 0x11142c9869b024e 0x6f43a54025802a 0x2b5c59b806118a2 0x2d84410887117a2) (w 0xb540038373012a 0x2b447b940298b26 0xae61688b110e2 0x28cc1498ae71055))))) (q (q (q (q (w 0x103c1ce844106b2 0xac2b085690ad6 0x14b41a3833d0f3a 0x164c6ec8b2718b6) (w 0x1bda015c2ed0722 0x28cc6e88061037e 0x20b45348b5b0b66 0x219c42f873716da)) (q (w 0xe44014802b10ca 0x9423e81d7003a 0x5940ee85b90b26 0x9600a8445024e) (w 0x2572014c0151331 0x544f1402b802a 0x10e00a89cc805f 0x2512022c015136d))) (q (q (w 0x540b24051802a 0x15600a898680a7 0x229202bc0150325 0x5475a4077802a) (w 0x22e00a8c9880fb 0x82a048c0151dc9 0x544204095802a 0x26600a814e812f)) (q (w 0xbca04ec0150c85 0x5467a40a7802a 0x2b600a82708153 0x113a059c0151b9d) (w 0x17640364015802a 0x764492406d859a 0x176400b88c903a6 0x195400387b10342)))) (q (q (q (w 0x46c222812700a6 0x2ee0008213004a 0xd8473f80d30071 0x31d408a85d506aa) (w 0x1b0c44440398b46 0xe41b68ad30dc2 0x18140f784410386 0x1b40d88d6f0062)) (q (w 0x14cc33885a30c1e 0xaf4362403180a6 0xcfc0de840b0a36 0x1cdc6d085b30b62) (w 0x14f40b185128073 0x317c49a406d8f82 0x70c09681ef1432 0x1b435f85b30072))) (q (q (w 0x1a6c02981dd0df6 0x52408d86710bce 0x217c43880b50e6e 0xc461a8e7510ca) (w 0x2ec00685330aca 0x46c222812700a6 0x360008213004a 0x3c3bc8b3d03a5)) (q (w 0x31ac05183f1002e 0x6f439b86c50342 0xdcc4808bd110ca 0x134c32a821d05aa) (w 0x49c02981dd0426 0xbc2007c001088a 0x101420785310246 0x5140fa81f10a3e))))))) (q (q (q (q (q (q (w 0x6dc0e181ef0bb2 0x7bc02381208063 0x1a6c00080171a96 0x15a41fc844a8073) (w 0x1b9c42186f71466 0x52401c81d305a6 0x1cdc53488270e76 0xc46ed8815103a)) (q (w 0x16c29687a50fda 0x2c9c62d8c35068e 0x14c1c881dd1bb2 0x512018c001024e) (w 0xe62698747007a 0x133c700866301fd 0xfc401c856505da 0x74c16981691086))) (q (q (w 0x7bc0db81bd002e 0x29a46ee8ddb18d6 0x219442f87370f66 0x14c0ee82130062) (w 0x8940078001024e 0x46c006847d03ae 0x42228213004a 0x61c26b858e801b)) (q (w 0x37a41a9400f80ea 0xeac02f40258aee 0x10d431081d318a2 0x5ea018c44500a6) (w 0x1cdc01882c9031a 0x1ec441d887103de 0x2bb400388d110ca 0x14c0d38621088a)))) (q (q (q (w 0xee41278c9c800f 0xe32018c1f50d0e 0xe636e8c350a5a 0x2ce46f58659093d) (w 0x2f1453481691676 0x219c42f87b3016a 0x524018803910ca 0x81c0298621088a)) (q (w 0xc655581d305a6 0x2f146358b3b0b89 0x21c443a8b470e6e 0xf61c8862110e6) (w 0x4bc3ed837b064d 0x15a40128149097e 0xe4401e8c5316aa 0xc40eb8225031a))) (q (q (w 0x11140ee8aab03a6 0x195402981a70c42 0x3d82012c095000e 0xe41278079050e) (w 0xf92018c5a3186a 0x31d41b18bb301f6 0xe61db82eb1a96 0x23c19e84110291)) (q (w 0xe40e98deb18a6 0x1cdc5e28a691a4e 0xc4432886710be 0x1c32a805703ba) (w 0x2f441bd837906da 0x69c31081ef0386 0x137a018c053088a 0xe441d81d318a6))))) (q (q (q (q (w 0x63443e8b47155a 0xdec01881d7044a 0x70c5e8836d06f2 0x1c32a802503de) (w 0x254222812703ba 0x340d3862100ae 0x74a003c00100a6 0x14c00281a1002e)) (q (w 0x1a002c445024e 0x102c004400d806a 0x179c0a484bf04fe 0x36f45c38b6d0926) (w 0x1f042c98b291536 0x1cdc4338bc510be 0x14cc3108e6510ca 0x12d2004c0dd00a6))) (q (q (w 0x6f400481d70126 0x134c5948a9b1b7a 0x20b45e2873703ba 0x2d442f87c110ce) (w 0x188406e8e6510ca 0x4340c5400980a6 0xed428285150b1e 0xc5c03a849504de)) (q (w 0x20c43ba85470cde 0x1e7c3d287850f92 0x1ecc39b8533056a 0x204442f87c110ca) (w 0x2cec14584bf10d2 0x219c5e286211672 0x3d7c03140259cca 0x6c32a836d0e26)))) (q (q (q (w 0x81c4688b79020e 0x74c1698149004a 0x219405a86f30642 0x69c31080dd1cca) (w 0x46c10b85e700a6 0x1c00681a70012 0x260008213024e 0x2cec59c86510569)) (q (w 0x6f4232879f0292 0x21f46ed84cf099a 0x77400481d70032 0x219c5e2873710be) (w 0x3747328865016a 0x340d38621000e 0x1e0008053024e 0x1e3a004c3b71721))) (q (q (w 0xffc034400d858a 0x1e6c4b1401987f6 0x6e0088c85018e 0x54166807d1265) (w 0x6c28f80e50026 0x3094670870100e6 0x352c07a89e90966 0x1c00880e919d2)) (q (w 0x162a009c21303f2 0x6e54187bf18a2 0x3a46a580c70ca9 0x75a012cce90a3e) (w 0x7fc033805d1c6e 0x6bc1038b69002a 0x333465c80d505d6 0x4045468ce10652)))))) (q (q (q (q (q (w 0x10ac042817302fe 0x27a40fd84b3004a 0xc4c07880e919d2 0x4410981f9088a) (w 0x42009c013000e 0x4e009800700de 0x4400b879b0571 0x1952012c013000e)) (q (w 0xc4c0fd80051a96 0xb0c09383390242 0x1c0098011002e 0x49a002c035004a) (w 0x272009ccf109f2 0x1400bc1950a06 0x268400189a4804b 0x4d2001c503063e))) (q (q (w 0x94018c3c31d4a 0x940088000804b 0xae43cd8000804b 0x7e2012c1f9004a) (w 0x9400080110556 0x1e6c769834a8073 0xe40d080010022 0x8e00880228003)) (q (w 0x8c01283210001 0xeb46b24001804a 0x1400080948047 0x44c1578b38804b) (w 0x1c00880310292 0x70c0f781b70c42 0x374029811b106a 0x40938005034e)))) (q (q (q (w 0x164c31081991076 0x1400381a7024e 0x402980250236 0xaac6a58200804b) (w 0x9400380110002 0x19540c68aca8063 0x4c0f78aab0592 0x49c0a484bf0062)) (q (w 0x188401280070022 0x11140298005034e 0xa9400340018002 0xbdc000c0250002) (w 0x147c2a68992800b 0x1041c78df707fe 0x6a003c00105c6 0x37dc4e389d700f6))) (q (q (w 0x460008a83155a 0x147c2a680139702 0xb8c020838f07fe 0x1c0008aad15c6) (w 0x40e580ae800f 0xdb47d0830b0026 0xb8c00382e71cc6 0x21345348855143e)) (q (w 0x1b344278aad15c6 0x34465340078002 0x264c012cc8d1876 0x26444cd894d02a6) (w 0x92018c00105c6 0x4c012c00105c6 0x45568ae305c6 0x40d280e28027))))) (q (q (q (q (w 0x287c00980308073 0x213c4268a6910aa 0x1532003c0070d9a 0x4d2009c3ff0a3e) (w 0x2a41d18c5f04da 0x4c1118a7f0c92 0xb8c0208c9b071e 0x1b344268a69005e)) (q (w 0xc4c10380c10002 0x215450f884f0ea6 0x1b344268a6918a2 0x142018c02f0052) (w 0x18401880390a0e 0x21544268a1f14d2 0x10c01785930d9a 0x94c7534007800e))) (q (q (w 0x365c10282871e02 0x33c16686c918c2 0x19430f40318002 0x317c0188565007b) (w 0x2c9c1b681390266 0x4b42a18b9d0e56 0x1ec56b8c530cf2 0x1f4c50f8a691022)) (q (w 0x215c5538aad1506 0x3144278855109a 0x266c34d85930d9a 0x2cc4c8889512ee) (w 0xffc51d4043800a 0x406b8dc707f6 0x313c33589f8808f 0x25fc41b856905b6)))) (q (q (q (w 0x1efc00d83470532 0x2e7436f84770c42 0x1ebc5348855143e 0x213c5418d59109a) (w 0x287c00d40518d9a 0x35644268a6910aa 0x15e366884f1506 0x31442b48c4f1751)) (q (w 0x15c14c897f018a 0xddc06786c905a2 0x2a0c6ac805106da 0x21343d78a69109e) (w 0x2b8c00085e70d9a 0x654366884f155a 0x210c005877a80a3 0xb441f983a1064e))) (q (w 0x442d885b308e6 0xddc5348aad09a6 0x1454186df06ea 0x2a0c6058b810e56) (w 0x287c0288aad15c6 0x1b344278855109a 0x5c207000e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,180),(1,8855491124145750515833),(2,53),(3,76775276007171846480797752),(4,103366643867818),(5,42207654347798596870639972789091000376),(6,596759038729742035899320328348),(7,479136183723396652061384732384393034932228),(9,1058463024179167322),(10,121509726355547),(11,139654084739193),(12,121510330466394),(13,8458710699116307488826642309414916),(14,1053968765165699183),(15,1058472919180009562),(16,127007418933426),(17,1720444882751283231),(18,129206911951016),(19,1769983380348436484),(20,12483264570),(21,11275305000),(22,4787230568104063350751535895511130),(23,17046683772),(24,40047780603588392023363564019394093146),(25,23576857594774246886965252),(26,2089201),(27,1736824),(28,1035945024565870745),(29,72846562344939213702316201),(30,11596120242604024301027154325424005127194849604696851443456037528929517572),(31,1067480119575486633),(32,959378882964111529),(33,42207654347798597350453479290247266360),(34,14228095060),(35,117109331009626),(36,1245321),(37,1376393),(38,8892389092807079772250),(39,1015929),(41,1015928),(42,12214829110),(43,38388007003775087405367300),(44,314474553374925533617156718596),(45,1842014031989407748),(52,13691617436),(53,1080990919330013352),(56,959378883836551337),(59,8855509141299683492042),(61,1711563579859943469),(63,71032767570948473843105882),(64,140200014946470),(65,64079746962663132638675095),(67,1040438728521572504),(69,837769594772881471),(70,1736828),(72,1603413424443719748),(74,139654084739192),(75,14832795821),(76,1153051810426503344),(77,13356212885382383886439),(79,117111008960674),(80,8781708649256080195674),(82,567654464948785534241815476311057653547032),(83,8855509141299683565765),(85,7221122197631046799544653849075860),(86,208915263217724),(87,8670929080880995778709),(88,1080993118688813224),(89,1144046262184001594),(91,8117477221823526699098),(92,71939794188743396801601717),(95,63476924660177488761593153445322743858),(98,68727597539384),(101,4787230566592684634230225771077722),(102,69293757928318544852583434088874229784),(103,1058470721297547445),(105,13825990843),(109,1085497268340842665),(110,2089050),(113,959367338091905177),(123,102816485154937),(130,69825901027375),(131,16108036264),(135,34897388199037962686445561363029571942702590951428),(139,15772475575),(141,15436021862),(144,10201530392),(157,1071986469458436186),(161,945895611009718453702929350728),(163,14228062292),(164,983112),(170,1245304),(174,1058467972988395610),(176,10671562900),(182,87421443178586),(190,945824577541238800366258470942),(198,1080992561953177711),(199,104575551798932478733279283),(202,2080894),(211,16107110512),(212,8744716061025198473369),(217,71939794188730202393526444),(218,815246651652620424),(231,1715941283123912759),(232,94569275629730),(233,12214796342),(235,15704457322),(238,983045),(239,1612358492499599401),(246,114852638899377332426334212),(247,11275272232),(252,152),(260,129206375243866),(265,212),(272,8560329705974935371934),(274,15704457315),(281,139652204839033),(282,8670929084730360348836),(283,76775275885572453290459218),(290,4686036005155095937084),(294,990909026345844826),(296,1058458625595957434),(297,959370086870974617),(298,102266796179507),(305,581901642268959550004142555288),(309,37783101291038615171162116),(323,129206240960602),(332,115461787755116711727906910),(341,127005875314841),(342,122059347935322),(351,104576769284041344838918215),(356,129208119910569),(357,113813212455002),(374,572025879535648859),(382,1062978720179544154),(396,11476992165),(399,1917034),(403,1747438439814627332),(408,14966972506),(414,1769956437951479812),(415,1783467236833591300),(416,1932095923363119136),(420,948299853193923863182257569851),(422,1805985234970443780),(431,217708537167902),(432,130857387450534),(440,628946084214071730360546779226),(452,842272647731691668),(455,100617260753065),(460,1040448624059105429),(462,215509513912350),(464,22971509232241996432949276),(466,1765453939111059511),(485,124828527693253172456546389),(486,129206509461594),(487,14966579290),(488,1058472918240370840),(489,120959836307546),(492,100067035119783),(509,121510330343514),(511,121510330736730),(512,873801142919979098),(519,122060556288090),(528,14228750533),(533,1144036914724323419),(546,17046683768),(547,93695551328666362029875225),(553,102816485286051),(555,1040456320640417940),(562,1751936541212688388),(569,195719647174733),(574,15704457325),(598,1058470170266607778),(600,129208119910581),(620,314460346836157933512206548996),(622,1663173),(624,990902981179383898),(640,1736825),(646,959370087005331609),(653,1787979085415464964),(655,14966702170),(669,113945944534685603877838852),(718,990909029768667298),(744,22971841336692315527544836),(756,1612349146650714147),(757,127008492658867),(758,1603343596932210761),(810,12483231802),(828,567654465922341199449848743887566182514692),(836,140203773485214),(843,572019282264277054),(858,12550840468),(902,8781713157805590249637),(917,208922913775708),(923,3449189),(941,1085471976418779296),(983,3383607),(985,3449143),(987,104465886994595),(989,3383611),(991,208915598368797),(992,3383643),(1001,3416411),(1018,229254751731762),(1032,3514721),(1046,3481963),(1057,227055728476210),(1059,1603350193733214249),(1061,1071985919098699949),(1069,563009333962121289),(1088,132507192090782),(1110,12765570287955625025562),(1118,140201021694126),(1138,1720444883556851791),(1154,210015244574799),(1158,8781690601870007148695),(1164,100617462005913),(1175,99516339658888),(1179,1736856),(1191,71939757146614470708412578),(1266,117111143178393),(1278,100066833408057),(1290,15772475570),(1291,93695551328666912121307177),(1295,3481959),(1300,14130701413051953242153),(1306,1085496718316355754),(1309,918833841128571028),(1314,195720318345252),(1320,38387453335714659312222246),(1327,195719982514212),(1329,208915598630972),(1331,544996034964029478),(1332,3383679),(1345,3416445),(1363,3449209),(1364,204805),(1366,3416421),(1382,140200014946454),(1393,23892639749),(1396,12550840484),(1402,4686036005156035461182),(1418,824258248819630228),(1424,563012082405703748),(1425,4612167960218540089417),(1429,70426865783568316243320980),(1432,108208232837426736717086790),(1433,208915598770261),(1447,959370086871089305),(1448,71032730740510171787002023),(1458,102266259726501),(1462,3449191),(1463,130857454854339),(1464,13208364209366475661353),(1465,102266125508775),(1469,14020606462192798883898),(1486,563016480049299512),(1487,563016481123303480),(1490,1044962119291134120),(1497,10805797016),(1499,38387564232380472663433271),(1528,14228602938),(1529,15168192693),(1531,99517077889177),(1541,15704498285),(1542,11585127268431583174682),(1545,113261980065945),(1551,113261980065942),(1554,13825990839),(1562,208915598770267),(1568,129208119943349),(1569,8892371074559071535267),(1575,115463853326510728799469615),(1576,210015244214303),(1577,210015244181535),(1583,132507057873052),(1584,15772065955),(1587,1720444882952609847),(1594,103366643867802),(1619,824258248886730900),(1620,11437260581316170539046),(1646,13208440772759499759657),(1652,14899667097),(1664,14093884491596361588791),(1675,229256563843149),(1695,1711436583985127484),(1700,1801489334609272867),(1701,12550856857),(1708,208915598368813),(1709,1720444883825385534),(1739,13020602547),(1756,886441843551989962457528729658),(1761,113261980008599),(1763,120960574726297),(1765,15235383493),(1766,4612194985665668800585),(1772,25502392397),(1773,195721459228708),(1798,4686036005155968368732),(1804,11437553315291882373142),(1817,128653061988458),(1827,959378882964111513),(1830,959366237238042777),(1837,132507192058014),(1842,208915598811227),(1844,13691756725),(1850,229256563884123),(1857,7342702750563246543845719276347490),(1875,792726454291169432),(1887,102264782921786),(1889,1144028117624897718),(1920,8707921672961711882405),(1930,1711499815500619836),(1952,102266595188891),(1985,15503630499),(1986,15906537669),(1999,15503966415),(2000,103366375415972),(2012,126458065264742),(2026,117110539198617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2474881 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x65402c85650531 0x2ab4571884d14d2 0x2c008c6cd109e 0x292005c0070086) (w 0x1ebc37c8c510a0e 0x1b34427884d14d2 0xa401780550116 0x365c5a78ebe8053)) (q (w 0x317c5ce813b06da 0x19e4324812d0a86 0x211c629890514ce 0x266c4a68db903c2) (w 0x287c059899112ee 0x2b8c4268a6910aa 0x4366884f155a 0x2a0c6ac801a805f))) (q (q (w 0x313c2b480328037 0x3143df8c5105b6 0x356400d897f0532 0x29a442a8a1f1506) (w 0x2ab4571884d0f5e 0xe9200dc6cd109e 0x2dc450b833d0942 0xb6c06287bf108e)) (q (w 0x26244af8b310b26 0x2a0c017801b139e 0x21343d78855143e 0x1b344278aad15c6) (w 0x4e4099803c8037 0x298c29985650cf2 0x345c66e884718a6 0x266c4a6869b11ca)))) (q (q (q (w 0x44059899112ee 0x29a44088ae30036 0x2ab454187d3143e 0x21544268857154e) (w 0xa400586cd109e 0x3ee2003c005000e 0x213c5568ae300ae 0x2e0038bf10d9a)) (q (w 0x8ca008c0270739 0x112005c0070016 0x1e003800b09fa 0x82427080ab0619) (w 0x332005c00107fe 0x1ebc534884f0752 0x14ec4c1401b909a 0xa1c06540299122))) (q (q (w 0xd4003402f8002 0x372c34480a6807b 0x58429684870e56 0x406b8dc713ca) (w 0x35c58a8ca68087 0x10a022c0810002 0xf4366884f1506 0x1da028c501000e)) (q (w 0x121c0488dcb0d12 0x27940b0840909ba 0x1b344278aad1b8e 0x35c01e8051000e) (w 0x7e4028808d0002 0xb8c17e8020800f 0xffc016403d8002 0x28d2016c5a300ce))))) (q (q (q (q (w 0x2dbc14385d907b2 0x45c63084ad06c2 0x14600086710b46 0x1a02bc2db017d) (w 0x2fdc000405180a2 0x168c01f803a80b3 0x1c201dc0010ce2 0x11c01686c9010e)) (q (w 0xf6000803d0b46 0x3741b882510841 0x1442d1803d17e6 0x168c0358001000e) (w 0xf6000800700a2 0xfc0128dc707a1 0x7c5f940258002 0x1b7429680251f0a))) (q (q (w 0x2a0c01e85a30c1e 0x400386cd109e 0xbc1ca80b6803f 0x960008d97050e) (w 0xd82017c0571305 0x12c430384ad07b2 0x19c400085a31f06 0x7e201ec00701b6)) (q (w 0xf462f803f17ee 0xf62808001000e 0xbc00d8aa90a75 0x6545bd80290046) (w 0x7c2f380070b72 0x1ebc534884f1506 0x1c16486cd109a 0x3e0c131401b807a)))) (q (q (q (w 0x2a0c00d86c90086 0xf42d186cd109e 0x140400080070592 0x6c01e80b08037) (w 0x38ca00dc001000e 0x47d081b71bb6 0xe6200fc0010a1a 0x371c273809f010e)) (q (w 0x429680071f06 0x2a0c36f836d003e 0x1b345cf884f155a 0x13c280801b1816) (w 0x33a425984f4800f 0x40fc80e91826 0x1d6c761842a8037 0x541fe8e4d09e2))) (q (q (w 0x5842438e6900e2 0x11c6e380d713ca 0x27f4000850103f2 0x307a00dc0070036) (w 0x279200fc0011b86 0x40208dc7090e 0x264356822c8047 0x212c5a882a30c66)) (q (w 0xb344a780a10c0a 0x46cb82870d8e 0x52c62f81b28053 0xf34156815d012e) (w 0x212a017c0890662 0x372c034872b1102 0x5b429683ff09ba 0x12c6e389e517ee)))))) (q (q (q (q (q (w 0x2dcc753403d8002 0x417180208087 0x40f88c428043 0x45b7809e809f) (w 0xac19a805480a3 0x5e00d80168057 0x10bc11081911655 0x365c2f58e691476)) (q (w 0x8c0b084870d8e 0x406b8dc713ca 0x5e0fc80170a02 0x10451d83fb0049) (w 0x401f85a3005a 0x15600080d7004b 0x94c5d28f010005 0x391c6e5802b0352))) (q (q (w 0x137424380e91cd2 0x35c6e389e50206 0x5c00381070096 0x7e4000801b032a) (w 0xf141ef40038a02 0x64449788bd043e 0x39a451d83fd04a6 0x279401184871b2e)) (q (w 0x406b80031b8e 0x200bc50103f2 0x27f4003401b808a 0x140400b80030036) (w 0xb94026400383f2 0xa003c0010702 0x2001c00101ee 0xe0400040178726)))) (q (q (q (w 0xae17280008037 0x2022c0050685 0xc1c000404d85c6 0x17606b800080af) (w 0x202fc0d90001 0x31840004061959a 0x19648c800080c7 0x2035c9e50001)) (q (w 0x371c000406d9cd2 0x1ce7ea800080df 0x174203ac1b50001 0xe240004077800a) (w 0x1f600283a080f3 0x2040c4570001 0x10400040838106 0xfe01f80008083))) (q (q (w 0x2042cd970001 0x2e94000408781c6 0x22e60f80008113 0x2046c50d0001) (w 0x3e84000408f9826 0x24e57480008123 0x2038c0710001 0x3e0c000409784a6)) (q (w 0x27622980008133 0x204fcc410001 0x167400040a18d6a 0x29605780008147) (w 0x2054c0cf0001 0x8d400040ab8172 0x61cc8000815f 0x1fa002c005021d))))) (q (q (q (q (w 0xac364407f8b56 0xaac0fe81d08163 0x932032c08700ca 0x1d6a00cc0790032) (w 0x29405040799766 0x1fd2043c09d0126 0x1f41a68d490336 0x2ab42d9807b08e6)) (q (w 0x1ee54186df0282 0x24203ec3ff0145 0x2600d80090632 0x1fa001c00303f1) (w 0x6c05880af0632 0x17c006407f8056 0x3605580d30142 0x2642d284010031))) (q (q (w 0x601580b10002 0xac04e807d0081 0x6ec28d88428033 0x14e001805280fb) (w 0x103a049c00303b9 0xe3c28f801f0596 0x276026804107fe 0x27604e803903f1)) (q (w 0x7c017c675005d 0x216c23e804d071e 0x2740a3811b0292 0x20a051c0530006) (w 0x7c612808b0f6e 0xbe026802f011e 0x20b45348b230285 0x2194433885f16da)))) (q (q (q (w 0x14fc01781d70e56 0x46c051809d028e 0x3032017c00300a6 0x4241b688150f76) (w 0x18cc1e980310016 0x195402083ff0412 0x1d6a005c00303a6 0xab40368f4102ee)) (q (w 0x220433b83cf0026 0x21403182870052 0x2e02380490016 0x356c57a807b10e1) (w 0x2c0eb847d003a 0x74c1d4811b0b26 0x81c26984450caa 0xbc00180530126))) (q (q (w 0x1efc62880328017 0x2a0c43988471bb2 0x1ec43d98667155a 0xea4199844714a2) (w 0x14c049810503c2 0x37c3d98e188027 0xf4025810310ca 0xc029805d0caa)) (q (w 0x78400981210053 0x111408d800b03de 0xbc12a81d30caa 0x22005c2130006) (w 0x6c1db8c7500f2 0x64005400980e6 0x2b42a180048033 0x75c23e801d0e56))))))) (q (q (q (q (q (q (w 0x3764415811b0b26 0xc049805310ca 0x75c66e8b6d10e6 0x74c00c81ef00fe) (w 0x2c222811b0012 0x26c1b140058006 0x356c43383a3105a 0x75c23e801d0e56)) (q (w 0xc029802b0236 0x1caa00cc01b000e 0x644388a83000e 0x2c00281470a7e) (w 0x160018053088a 0x11443048b650085 0x8c1c7801f0cea 0x1043198067059a))) (q (q (w 0x747064007809a 0xc029844503ae 0xc7407980448017 0x1ee423281e31952) (w 0x1efc6ac8027064e 0x1ecc5418e751bb2 0x133c266887310e2 0x95411b83a918ce)) (q (w 0x46c103800703a6 0x14cc22285650016 0x24c0018655000a 0x6241a0400780a6) (w 0x5f40f684d910d2 0x18ac3168c510df6 0x4200cc0530126 0x2a0c40887bf001e)))) (q (q (q (w 0x18ac00c887110ee 0x3e02980930c5a 0x29140c7807d06bd 0x1cdc3e08c510df6) (w 0x39d4432885f10e2 0x15942998593186a 0x14c04986690cce 0x44282800e8023)) (q (w 0x159429986670cd2 0x4600180530caa 0xafc52f8437001d 0x17a42dd81b70a36) (w 0x1f4c048833f03be 0xdb41bb873716da 0x18b4315887310e2 0x4417686f7048a))) (q (q (w 0x19542b285330b26 0x3e00180530126 0x46c00780390241 0x3e00181ef088a) (w 0x1bc02c84870029 0x954009812100d6 0x1c0f7800f03a6 0x1114002811b0d36)) (q (w 0x1e10980030caa 0x3600d80a90019 0x3e62f805f0141 0x32008ca290ded) (w 0x7bc0088649001e 0x164c00481d3010e 0x5f2004c0030aca 0x74c082887118a6))))) (q (q (q (q (w 0x163c4568d4b0fa6 0x1dc09c8133126e 0x2ccc6ec8d3f0c5a 0x13ec1e5885f101a) (w 0xac00d8009028e 0x15940058007068a 0x111408d869b0a66 0x14c0498003000a)) (q (w 0xe8c4168e82800b 0x14fc5998af510ce 0xc029802b028e 0x1601a8004800f) (w 0x14046801700c9 0xbb432480508013 0x13c01d847d008e 0x14c00284450bb2))) (q (q (w 0x764486400b8006 0x12c08180991cb6 0x1403981610052 0x240e9844500ba) (w 0x25a006c0030016 0x183c1b686710e1a 0x2a0c73a86e10e56 0x14cc2b28c6710e2)) (q (w 0x11140058081001a 0x1cc32a805d000a 0xc029800903a6 0xc01b81f9006a) (w 0x1400181a6800b 0x1400180948013 0xc07481548017 0x7e2006c00b00c2)))) (q (q (q (w 0x51c204800f80d6 0x374299826b1642 0x24049859303a6 0x34005800300a6) (w 0x522005c0030236 0x1884029400d9b9a 0x171c11740118012 0x15c09d82c700ea)) (q (w 0x17c020807100d2 0xfc0128049005a 0x27c109800b00aa 0xb2400540138016) (w 0x14c0e78e64802b 0x111400a81d30012 0x27c00186550026 0x29c00740138016))) (q (q (w 0x1400986830b46 0x3e00180370016 0x2c00780891429 0x3e002800f020e) (w 0xcc47cf4013863e 0x2200ac00b0042 0xc0088053001a 0x1400a8445031a)) (q (w 0x2eda006c00f0006 0x16c3f6844b0922 0x11b478a8d5906ee 0x2bd434b8a8307f2) (w 0x34041d488710692 0x340e98445031a 0xc0098005044a 0x14c04980110012)))))) (q (q (w 0x432a400d801e 0x1c0058003001a 0x6c222818d044a 0x44009800d0caa) (w 0xbb400780050006 0x14c0088445031a 0x3740078003000a 0x141403581208003)) (q (w 0x8942998b210812 0x402980090006 0x160018149001e 0x219439b85ed0291) (w 0x140a385390e56 0x4c00780030012 0x100a6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h92 h96 h100 h105 h107 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474881 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R u1 Z6 1),(R u1 Z6 1)⟩,Z945,(R u65 Z1676 65),Z2739⟩,⟨⟨(R u71 Z309 71),Z3901,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1105,(R u70 Z1944 70),Z2841⟩,⟨⟨(R (R Z576 u92 92) u108 108),Z3984,(R (R Z576 u92 92) u108 108),(R (R Z576 u92 92) u108 108)⟩,(R Z1292 u58 58),(R u44 Z2237 44),Z3245⟩,⟨⟨Z735,Z4072,Z735,Z735⟩,(R u96 Z1508 96),(R u48 (R u44 Z2436 44) 48),Z3489⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3786,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z990,(R (R Z1745 u100 100) u114 114),(R u50 Z2764 50)⟩,⟨⟨(R u1 Z373 1),Z3922,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1148 71),(R u7 Z1977 7),(R Z2882 u52 52)⟩,⟨⟨Z618,Z4008,Z618,Z618⟩,Z1365,Z2317,(R u96 Z3305 96)⟩,⟨⟨(R u1 Z811 1),(R Z4107 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1532,(R u57 Z2505 57),Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1032,Z1852,(R Z2801 u114 114)⟩,⟨⟨Z431,Z3942,Z431,Z431⟩,(R u96 Z1194 96),Z2034,(R u57 Z2927 57)⟩,⟨⟨(R u6 Z653 6),Z4028,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1400 u32 32),(R u48 Z2343 48),Z3352⟩,⟨⟨(R u50 Z858 50),Z4137,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u96 Z1566 96),(R (R Z2619 u52 52) u59 59),Z3596⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3874,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1069 6),(R Z1900 u69 69),Z2819⟩,⟨⟨(R Z496 u43 43),Z3968,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u57 Z1234 57),Z2161,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4048,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1471,Z2382,Z3424⟩,⟨⟨Z907,Z4166,Z907,Z907⟩,(R u96 (R Z1635 u92 92) 96),(R (R Z2696 u100 100) u114 114),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3749,(R u1 Z11 1),(R u1 Z11 1)⟩,Z952,Z1693,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3905,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1118 7),(R u70 Z1950 70),Z2846⟩,⟨⟨Z580,Z3988,Z580,Z580⟩,(R (R Z1317 u92 92) u122 122),(R u44 (R Z2247 u43 43) 44),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u48 Z752 48),Z4076,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1512,(R u48 (R u44 Z2442 44) 48),Z3501⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3803,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z999 u92 92),(R Z1768 u43 43),Z2768⟩,⟨⟨(R u1 Z385 1),Z3930,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1155 71),(R u71 Z1993 71),Z2886⟩,⟨⟨(R Z628 u69 69),Z4012,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1373 u92 92) u123 123),(R (R Z2327 u105 105) u125 125),Z3318⟩,⟨⟨(R u65 Z826 65),(R Z4111 u100 100),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1547,(R u121 Z2531 121),Z3564⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3839,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1039,Z1869,Z2806⟩,⟨⟨Z443,Z3946,Z443,Z443⟩,Z1202,(R u57 Z2072 57),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4032,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1433,Z2360,Z3375⟩,⟨⟨Z872,Z4154,Z872,Z872⟩,Z1571,Z2630,Z3606⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3878,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1076 6),(R u6 Z1909 6),Z2824⟩,⟨⟨(R u107 Z510 107),Z3972,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u121 Z1252 121),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z704 7),Z4054,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),(R u48 Z2390 48),Z3445⟩,⟨Z921,(R u96 (R Z1639 u92 92) 96),Z2707,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z975 u52 52),(R u50 Z1705 50),(R u50 Z2754 50)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3909,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1126 7),(R u7 Z1962 7),Z2853⟩,⟨⟨Z599,Z3994,Z599,Z599⟩,(R (R Z1321 u92 92) u122 122),(R Z2297 u61 61),Z3291⟩,⟨⟨(R u96 Z777 96),Z4084,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1517,Z2488,Z3512⟩⟩,⟨⟨⟨Z88,Z3818,Z88,Z88⟩,Z1004,(R u107 Z1789 107),Z2781⟩,⟨⟨(R u65 Z402 65),Z3934,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1170,(R u71 Z2000 71),Z2903⟩,⟨⟨(R u6 Z638 6),Z4016,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1379,(R u48 Z2331 48),Z3327⟩,⟨⟨(R u65 Z835 65),Z4118,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1553,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3574⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3860,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1048,Z1881,Z2810⟩,⟨⟨Z457,Z3950,Z457,Z457⟩,Z1216,(R Z2086 u43 43),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u70 Z674 70),Z4037,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1453 u61 61),Z2365,Z3382⟩,⟨⟨(R Z894 u114 114),Z4158,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1576,(R Z2644 u123 123),Z3613⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3882,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1091 70),(R u6 Z1918 6),Z2833⟩,⟨⟨Z527,Z3976,Z527,Z527⟩,(R u121 Z1260 121),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z720 71),Z4060,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,(R u107 Z2419 107),Z3470⟩,⟨Z928,(R u1 Z1649 1),(R Z2722 u61 61),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,Z981,Z1724,(R u50 Z2759 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3916 u100 100),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1139 71),(R u7 Z1971 7),Z2857⟩,⟨⟨Z610,Z4004,Z610,Z610⟩,(R Z1345 u59 59),(R Z2302 u61 61),(R u96 Z3297 96)⟩,⟨⟨(R u1 Z798 1),Z4088,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1522 96),(R u57 (R u50 Z2497 50) 57),Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3826,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1022,(R u44 Z1804 44),Z2788⟩,⟨⟨(R Z417 u105 105),Z3938,(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1189 u32 32),Z2011,Z2909⟩,⟨⟨(R u6 Z647 6),Z4021,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,Z2335,Z3335⟩,⟨⟨Z847,Z4122,Z847,Z847⟩,(R u96 Z1562 96),Z2594,Z3582⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3864,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1060 6),Z1889,Z2814⟩,⟨⟨Z466,Z3957,Z466,Z466⟩,(R u57 Z1226 57),Z2124,Z3158⟩,⟨⟨Z682,Z4044,Z682,Z682⟩,Z1462,(R Z2377 u112 112),Z3388⟩,⟨⟨Z898,Z4162,Z898,Z898⟩,(R u96 Z1617 96),Z2680,Z3635⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3886,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1099 70),(R u70 Z1935 70),Z2837⟩,⟨⟨Z558,Z3980,Z558,Z558⟩,Z1274,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),(R Z4065 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1499,Z2424,Z3479⟩,⟨Z935,(R u1 Z1658 1),Z2727,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,Z947,(R u65 Z1679 65),Z2745⟩,⟨⟨(R u71 Z310 71),Z3902,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1110,(R u70 Z1946 70),Z2843⟩,⟨⟨(R (R Z577 u92 92) u108 108),Z3985,(R (R Z577 u92 92) u108 108),(R (R Z577 u92 92) u108 108)⟩,(R Z1293 u58 58),(R u48 (R u44 Z2240 44) 48),Z3246⟩,⟨⟨Z739,Z4073,Z739,Z739⟩,(R u96 Z1509 96),(R u48 Z2437 48),Z3491⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3787,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z993,Z1746,(R u50 Z2765 50)⟩,⟨⟨(R u1 Z377 1),Z3927,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1150 71),(R u7 Z1978 7),(R Z2883 u64 64)⟩,⟨⟨Z622,Z4009,Z622,Z622⟩,(R (R Z1370 u92 92) u123 123),(R (R Z2323 u105 105) u125 125),(R u96 Z3308 96)⟩,⟨⟨Z814,(R Z4108 u100 100),Z814,Z814⟩,Z1534,(R u121 Z2525 121),Z3547⟩⟩,⟨⟨⟨Z161,Z3833,Z161,Z161⟩,Z1034,Z1858,(R Z2802 u114 114)⟩,⟨⟨Z433,Z3943,Z433,Z433⟩,Z1196,(R (R Z2059 u100 100) u112 112),(R u57 Z2928 57)⟩,⟨⟨Z656,Z4029,Z656,Z656⟩,(R Z1401 u32 32),(R u48 Z2345 48),Z3353⟩,⟨⟨(R u50 Z860 50),Z4138,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1567 96),Z2623,Z3598⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3875,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1071 6),(R Z1901 u69 69),Z2820⟩,⟨⟨(R u107 Z504 107),Z3969,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1246 121),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3198⟩,⟨⟨(R u7 Z700 7),Z4049,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1476 u125 125),(R u48 Z2384 48),Z3425⟩,⟨⟨Z913,Z4167,Z913,Z913⟩,(R u96 (R Z1636 u92 92) 96),(R (R Z2697 u100 100) u114 114),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,Z956,(R u50 Z1696 50),(R Z2751 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3906,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1120 7),(R u70 Z1951 70),Z2847⟩,⟨⟨Z584,(R Z3991 u100 100),Z584,Z584⟩,(R (R Z1318 u92 92) u122 122),Z2276,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z760 u32 32),(R Z4078 u100 100),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1513,(R u48 (R u44 Z2446 44) 48),Z3505⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3805,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1001 u92 92),(R u107 Z1783 107),(R u50 Z2770 50)⟩,⟨⟨(R u1 Z386 1),Z3931,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1156 71),(R u71 Z1994 71),Z2890⟩,⟨⟨(R Z632 u69 69),Z4013,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1374 u123 123),(R (R Z2328 u105 105) u125 125),Z3319⟩,⟨⟨(R u65 Z828 65),(R Z4112 u100 100),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1549,(R u121 Z2532 121),Z3566⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3854,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1041,(R Z1874 u5 5),Z2807⟩,⟨⟨Z448,Z3947,Z448,Z448⟩,(R u96 Z1204 96),(R u57 Z2074 57),Z3052⟩,⟨⟨(R u70 Z668 70),Z4033,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1440,Z2361,Z3376⟩,⟨⟨Z873,Z4155,Z873,Z873⟩,Z1572,Z2639,Z3608⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3879,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1077 6),(R u6 Z1912 6),Z2829⟩,⟨⟨(R u107 Z516 107),Z3973,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u121 Z1255 121),(R (R Z2168 u105 105) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u7 Z706 7),Z4057,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),(R u48 Z2392 48),Z3446⟩,⟨Z924,Z1640,Z2712,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z976 u52 52),(R u50 Z1707 50),Z2755⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3910,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1127 7),(R u7 Z1965 7),Z2854⟩,⟨⟨(R Z601 u5 5),Z3997,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,(R Z2299 u61 61),Z3292⟩,⟨⟨(R Z787 u112 112),Z4085,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1518 96),(R u57 (R u50 Z2490 50) 57),Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3820,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1009,(R Z1795 u100 100),Z2782⟩,⟨⟨(R u65 Z405 65),Z3935,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1176,(R u71 Z2002 71),Z2906⟩,⟨⟨(R u6 Z641 6),Z4017,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1383,(R u48 Z2332 48),Z3328⟩,⟨⟨(R u65 Z837 65),Z4119,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1555 u32 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3575⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3861,(R u6 Z259 6),(R u6 Z259 6)⟩,(R Z1051 u69 69),Z1883,Z2811⟩,⟨⟨Z459,Z3951,Z459,Z459⟩,(R u57 Z1220 57),Z2117,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z676 70),Z4039,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1454 u61 61),Z2372,Z3384⟩,⟨⟨(R Z895 u114 114),Z4159,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1578,(R Z2645 u123 123),Z3620⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3883,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1093 70),(R u6 Z1923 6),Z2834⟩,⟨⟨(R u44 Z537 44),Z3977,(R u44 Z537 44),(R u44 Z537 44)⟩,(R u121 Z1261 121),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3211⟩,⟨⟨(R u71 Z721 71),Z4061,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,(R u107 Z2420 107),Z3472⟩,⟨Z929,(R u1 Z1650 1),(R Z2724 u61 61),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,Z984,(R (R Z1742 u100 100) u114 114),(R u50 Z2760 50)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3917,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1142 71),(R u7 Z1973 7),Z2859⟩,⟨⟨Z612,Z4005,Z612,Z612⟩,(R Z1346 u59 59),Z2304,(R u96 Z3299 96)⟩,⟨⟨(R u1 Z800 1),Z4089,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1523 96),(R u57 Z2499 57),Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1025 u5 5),(R u44 Z1810 44),Z2793⟩,⟨⟨Z421,Z3939,Z421,Z421⟩,Z1190,(R u48 Z2019 48),Z2910⟩,⟨⟨(R u6 Z648 6),Z4023,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,Z2337,Z3339⟩,⟨⟨(R u50 Z849 50),Z4134,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u96 Z1563 96),(R (R Z2615 u52 52) u59 59),Z3589⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3866,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1063 6),Z1890,Z2815⟩,⟨⟨Z468,Z3958,Z468,Z468⟩,(R u57 Z1229 57),(R u44 Z2128 44),Z3178⟩,⟨⟨Z686,Z4045,Z686,Z686⟩,Z1465,(R Z2378 u112 112),Z3390⟩,⟨⟨Z900,Z4163,Z900,Z900⟩,(R u96 Z1623 96),Z2682,Z3639⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3896,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1100 70),(R u70 Z1938 70),Z2838⟩,⟨⟨Z564,Z3981,Z564,Z564⟩,Z1275,(R u48 (R u44 Z2234 44) 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4066,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1500,(R u107 Z2425 107),Z3481⟩,⟨Z937,(R u1 Z1659 1),Z2730,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,Z950,(R u65 Z1682 65),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z311 71),Z3903,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1113 7),(R u70 Z1947 70),Z2844⟩,⟨⟨(R (R Z578 u92 92) u108 108),Z3986,(R (R Z578 u92 92) u108 108),(R (R Z578 u92 92) u108 108)⟩,(R Z1294 u58 58),(R u48 (R u44 Z2241 44) 48),Z3247⟩,⟨⟨(R u48 Z743 48),Z4074,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u96 Z1510 96),(R u48 Z2439 48),Z3498⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3789,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z996,Z1749,(R u50 Z2766 50)⟩,⟨⟨(R u1 Z379 1),Z3928,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1152 71),(R u71 Z1988 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z625,Z4010,Z625,Z625⟩,(R (R Z1371 u92 92) u123 123),(R (R Z2325 u105 105) u125 125),(R Z3311 u112 112)⟩,⟨⟨(R u65 Z821 65),(R Z4109 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1545,(R u121 Z2528 121),Z3550⟩⟩,⟨⟨⟨Z163,Z3835,Z163,Z163⟩,Z1035,Z1860,(R Z2804 u114 114)⟩,⟨⟨Z437,Z3944,Z437,Z437⟩,(R u96 Z1198 96),(R (R Z2062 u100 100) u112 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z661 70),Z4030,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,Z2348,Z3372⟩,⟨⟨(R u50 Z863 50),Z4139,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u96 Z1569 96),Z2626,Z3602⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3876,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),(R Z1902 u69 69),Z2821⟩,⟨⟨Z506,Z3970,Z506,Z506⟩,(R u121 Z1249 121),(R (R Z2165 u105 105) u108 108),Z3200⟩,⟨⟨(R u7 Z701 7),(R Z4051 u100 100),(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),(R u48 Z2385 48),Z3441⟩,⟨Z916,(R u96 Z1637 96),(R (R Z2699 u100 100) u114 114),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z973 u52 52),(R u50 Z1699 50),(R Z2752 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3907,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1122 7),Z1952,Z2849⟩,⟨⟨Z590,(R Z3992 u100 100),Z590,Z590⟩,(R (R Z1319 u92 92) u122 122),Z2278,(R Z3262 u123 123)⟩,⟨⟨(R u96 Z768 96),Z4079,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1514,(R u48 (R u44 Z2448 44) 48),Z3509⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3806,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1002 u92 92),Z1784,(R u50 Z2771 50)⟩,⟨⟨(R u65 Z396 65),Z3932,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R u71 Z1997 71),Z2896⟩,⟨⟨Z633,Z4014,Z633,Z633⟩,Z1377,Z2329,Z3320⟩,⟨⟨(R u65 Z830 65),Z4114,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,(R Z2537 u114 114),Z3568⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3858,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1043,(R Z1875 u5 5),Z2808⟩,⟨⟨Z450,Z3948,Z450,Z450⟩,(R u96 Z1207 96),(R u57 Z2081 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4034,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1450 u61 61),Z2362,Z3378⟩,⟨⟨Z876,Z4156,Z876,Z876⟩,Z1573,(R Z2641 u123 123),Z3610⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3880,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1086 70),(R u6 Z1914 6),Z2830⟩,⟨⟨(R u107 Z519 107),Z3974,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u121 Z1257 121),(R (R Z2169 u108 108) u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4058,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,Z2396,Z3451⟩,⟨Z925,(R u1 Z1644 1),Z2713,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z977 u52 52),(R u50 Z1710 50),Z2756⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3911,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1129 7),(R u7 Z1967 7),Z2855⟩,⟨⟨(R Z602 u5 5),Z3998,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1327,(R Z2300 u61 61),(R u96 Z3294 96)⟩,⟨⟨Z792,Z4086,Z792,Z792⟩,(R u96 Z1519 96),(R u57 (R u50 Z2493 50) 57),Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1013,Z1800,Z2783⟩,⟨⟨(R u65 Z408 65),Z3936,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1184 u32 32),(R u71 Z2003 71),Z2907⟩,⟨⟨(R u6 Z642 6),Z4018,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1384,(R u48 Z2333 48),Z3331⟩,⟨⟨Z840,Z4120,Z840,Z840⟩,(R Z1558 u32 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3579⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3862,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1053 u69 69),Z1884,Z2812⟩,⟨⟨Z460,(R Z3955 u100 100),Z460,Z460⟩,(R u57 Z1223 57),(R u44 Z2121 44),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z677 70),Z4042,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1459,Z2374,Z3385⟩,⟨⟨(R Z896 u114 114),Z4160,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1579,(R Z2646 u123 123),Z3632⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3884,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1095 70),(R u6 Z1924 6),Z2835⟩,⟨⟨(R u44 Z543 44),Z3978,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1263,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3231⟩,⟨⟨(R u71 Z723 71),Z4062,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,(R u107 Z2421 107),Z3473⟩,⟨Z931,(R u1 Z1653 1),(R Z2725 u61 61),Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3783,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z987,(R (R Z1743 u100 100) u114 114),Z2761⟩,⟨⟨Z368,Z3918,Z368,Z368⟩,(R u71 Z1144 71),(R u7 Z1974 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z613,Z4006,Z613,Z613⟩,(R Z1348 u59 59),Z2306,Z3301⟩,⟨⟨(R u1 Z804 1),(R Z4102 u100 100),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1525,(R u57 Z2502 57),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3828,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1027 u5 5),Z1812,Z2794⟩,⟨⟨Z424,Z3940,Z424,Z424⟩,(R u96 Z1191 96),(R u48 Z2025 48),Z2911⟩,⟨⟨(R u6 Z650 6),Z4026,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,Z2339,Z3341⟩,⟨⟨(R u50 Z854 50),Z4135,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u96 Z1564 96),(R (R Z2616 u52 52) u59 59),Z3591⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3868,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1065 6),Z1892,Z2817⟩,⟨⟨Z469,Z3961,Z469,Z469⟩,(R u57 Z1231 57),(R u44 Z2132 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z688 7),Z4046,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1466,(R Z2379 u112 112),Z3415⟩,⟨⟨Z902,Z4164,Z902,Z902⟩,(R u96 Z1629 96),Z2691,Z3641⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3897,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1102 70),(R u70 Z1940 70),Z2839⟩,⟨⟨(R Z574 u92 92),Z3982,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1280,(R u48 (R u44 Z2235 44) 48),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4068,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1502 u32 32),(R u107 Z2427 107),Z3483⟩,⟨Z939,(R u65 Z1670 65),Z2736,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3737,(R u1 Z10 1),(R u1 Z10 1)⟩,Z951,(R Z1687 u105 105),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3904,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1116 7),(R u70 Z1949 70),Z2845⟩,⟨⟨(R (R Z579 u92 92) u108 108),Z3987,(R (R Z579 u92 92) u108 108),(R (R Z579 u92 92) u108 108)⟩,Z1303,(R u48 (R u44 Z2242 44) 48),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u48 Z746 48),Z4075,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u96 Z1511 96),(R u48 (R u44 Z2440 44) 48),Z3500⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3801,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z998 u92 92),Z1752,Z2767⟩,⟨⟨(R u1 Z383 1),Z3929,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),(R u71 Z1991 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4011,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1372 u92 92) u123 123),(R Z2326 u125 125),Z3317⟩,⟨⟨(R u65 Z824 65),(R Z4110 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1546,(R u121 Z2529 121),Z3563⟩⟩,⟨⟨⟨Z188,Z3837,Z188,Z188⟩,Z1037,Z1866,(R Z2805 u114 114)⟩,⟨⟨Z440,Z3945,Z440,Z440⟩,(R u96 Z1200 96),(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z664 70),Z4031,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1431,Z2354,Z3373⟩,⟨⟨Z866,Z4153,Z866,Z866⟩,(R u96 Z1570 96),Z2627,Z3603⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3877,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),Z1905,Z2823⟩,⟨⟨(R u107 Z507 107),Z3971,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1251 121),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3204⟩,⟨⟨(R u7 Z703 7),Z4052,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),(R u48 Z2386 48),Z3443⟩,⟨Z919,(R u96 (R Z1638 u92 92) 96),Z2700,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3759,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z974 u52 52),(R u50 Z1701 50),Z2753⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3908,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1124 7),Z1958,Z2850⟩,⟨⟨Z596,Z3993,Z596,Z596⟩,(R Z1320 u122 122),Z2283,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u96 Z771 96),Z4081,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1516,(R (R u48 Z2459 48) u64 64),Z3510⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3817,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1003 u92 92),(R u107 Z1786 107),Z2777⟩,⟨⟨(R u65 Z399 65),Z3933,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,(R u71 Z1999 71),Z2898⟩,⟨⟨(R u6 Z635 6),Z4015,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1378,(R u48 Z2330 48),Z3321⟩,⟨⟨(R u65 Z832 65),Z4117,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1552,(R u50 Z2548 50),Z3572⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3859,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1045,Z1880,Z2809⟩,⟨⟨Z451,Z3949,Z451,Z451⟩,Z1212,(R u57 Z2083 57),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),(R Z4036 u100 100),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1451 u61 61),Z2363,Z3380⟩,⟨⟨Z882,Z4157,Z882,Z882⟩,Z1575,(R Z2642 u123 123),Z3611⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3881,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1089 70),(R u6 Z1915 6),Z2832⟩,⟨⟨Z521,Z3975,Z521,Z521⟩,(R u121 Z1258 121),(R u107 Z2214 107),(R Z3208 u125 125)⟩,⟨⟨(R u71 Z717 71),Z4059,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,Z2398,Z3458⟩,⟨Z926,(R u1 Z1647 1),(R Z2721 u61 61),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,Z978,Z1715,(R u50 Z2758 50)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3915 u100 100),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1130 7),(R u7 Z1968 7),Z2856⟩,⟨⟨Z609,Z4003,Z609,Z609⟩,(R Z1344 u59 59),(R Z2301 u61 61),Z3295⟩,⟨⟨(R u1 Z795 1),Z4087,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1520 96),(R u57 (R u50 Z2496 50) 57),Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1019,(R u44 Z1801 44),Z2787⟩,⟨⟨(R u65 Z411 65),Z3937,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1187 u32 32),(R u71 Z2004 71),Z2908⟩,⟨⟨(R u6 Z644 6),(R Z4020 u100 100),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1385,Z2334,Z3333⟩,⟨⟨Z845,Z4121,Z845,Z845⟩,(R u96 Z1561 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3581⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3863,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1057,Z1886,Z2813⟩,⟨⟨Z463,(R Z3956 u100 100),Z463,Z463⟩,(R u57 Z1225 57),Z2122,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨(R u70 Z679 70),Z4043,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1460,(R Z2376 u112 112),Z3386⟩,⟨⟨(R Z897 u114 114),Z4161,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1586,Z2678,Z3633⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3885,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1097 70),(R u6 Z1925 6),Z2836⟩,⟨⟨Z554,Z3979,Z554,Z554⟩,Z1269,(R (R (R u107 Z2221 107) u108 108) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4063,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,Z2422,Z3477⟩,⟨Z933,(R u1 Z1655 1),(R Z2726 u61 61),Z3701⟩⟩⟩,⟨⟨⟨⟨Z35,Z3784,Z35,Z35⟩,Z989,(R Z1744 u114 114),Z2762⟩,⟨⟨(R u1 Z370 1),Z3921,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1146 71),(R u7 Z1976 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z616,Z4007,Z616,Z616⟩,Z1362,Z2311,(R u96 Z3303 96)⟩,⟨⟨(R u1 Z806 1),(R Z4104 u100 100),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1526,(R u57 Z2503 57),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1028 u5 5),(R u44 Z1814 44),(R Z2800 u114 114)⟩,⟨⟨Z427,Z3941,Z427,Z427⟩,Z1193,(R u48 Z2028 48),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z651 6),Z4027,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1395,(R u48 Z2341 48),Z3351⟩,⟨⟨Z856,Z4136,Z856,Z856⟩,(R u96 Z1565 96),(R (R Z2618 u52 52) u59 59),Z3593⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3873,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1067 6),Z1895,Z2818⟩,⟨⟨Z474,Z3967,Z474,Z474⟩,(R u57 Z1232 57),(R Z2142 u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4047,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,(R Z2381 u112 112),Z3417⟩,⟨⟨Z905,Z4165,Z905,Z905⟩,(R u96 (R Z1634 u92 92) 96),(R (R Z2694 u100 100) u114 114),Z3644⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3899,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1103 70),(R u70 Z1941 70),Z2840⟩,⟨⟨(R Z575 u108 108),Z3983,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1291 u58 58),(R u48 (R u44 Z2236 44) 48),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z732 71),Z4071,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1505 u32 32),(R Z2432 u112 112),Z3486⟩,⟨Z942,(R u65 Z1673 65),Z2738,Z3725⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
