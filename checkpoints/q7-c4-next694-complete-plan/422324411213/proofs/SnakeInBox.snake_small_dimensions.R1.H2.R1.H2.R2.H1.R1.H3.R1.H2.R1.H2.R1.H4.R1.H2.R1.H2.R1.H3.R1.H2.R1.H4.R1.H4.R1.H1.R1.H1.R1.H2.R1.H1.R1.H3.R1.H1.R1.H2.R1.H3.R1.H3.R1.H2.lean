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
private def s2337424 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15704342545) (lf 286725) (lf 286725)) (lf 12684992683) (lf 16040714439) (lf 210015244632126)) (node (node (lf 927837191354318982) (lf 16643981384) (lf 927837191354318982) (lf 927837191354318982)) (lf 1387141674136125476) (lf 8389369933) (lf 3424547)) (node (lf 120409073868947) (lf 139100906021045) (lf 1071984270166769830) (lf 3391835)) (node (lf 774711505958748292) (lf 1630279) (lf 69826438324327) (lf 11275378728))) (node (node (node (lf 172037) (lf 136349643374616) (lf 172037) (lf 172037)) (lf 4228243495) (lf 46734814781461) (lf 17249067249)) (node (node (lf 10134659219) (lf 128658296356966) (lf 10134659219) (lf 10134659219)) (lf 1499305) (lf 69825364451407) (lf 3260715)) (node (lf 14832345243) (lf 12819325111) (lf 13355929156955920744490) (lf 3359083)) (node (lf 127004935774371) (lf 58829979623499) (lf 140203907735727) (lf 16643981317))) (node (node (node (lf 40134926082057) (lf 12080185396) (lf 40134926082057) (lf 40134926082057)) (lf 11215841098488869093392) (lf 14899789974) (lf 3547567)) (node (lf 117108525703317) (lf 11584834534455804051498) (lf 1859683) (lf 3359035)) (node (lf 10671579287) (lf 12819341489) (lf 7315742797) (lf 3424627)) (node (lf 15637815465) (lf 5436448843) (lf 132507192107241) (lf 1105992))) (node (node (node (lf 1679533) (lf 136351656640566) (lf 1679533) (lf 1679533)) (lf 3959873587) (lf 12765570287405265141786) (lf 3227925)) (node (lf 10330320810210796666888) (lf 1548349) (lf 6644342821) (lf 3211591)) (node (lf 87650737709102135901454371) (lf 13624729795) (lf 139104127639725) (lf 3473789)) (node (lf 129205167022243) (lf 5436465227) (lf 17181909224) (lf 11274616849)))) (node (node (node (node (lf 286739) (lf 16912449553) (lf 286739) (lf 286739)) (lf 12684992677) (lf 7583965261) (lf 141304358887615)) (node (node (lf 663569) (lf 126458065109076) (lf 663569) (lf 663569)) (lf 846776247694688404) (lf 121510733455517) (lf 3162407)) (node (lf 1946378261) (lf 16980091053) (lf 136904835915945) (lf 3490145)) (node (lf 1368103) (lf 13893165251) (lf 69826438291535) (lf 589829))) (node (node (node (lf 1220741) (lf 100066832859176) (lf 1220741) (lf 1220741)) (lf 11879702695) (lf 121510330671253) (lf 17249018097)) (node (node (lf 12013723795) (lf 139653412798566) (lf 12013723795) (lf 12013723795)) (lf 16711606425) (lf 14967070879) (lf 3244337)) (node (lf 14832345237) (lf 12819292335) (lf 131407546245291) (lf 3342701)) (node (lf 127005875298467) (lf 12175256455500821782594) (lf 140203773485263) (lf 17046683653))) (node (node (node (lf 237585) (lf 128654940913716) (lf 237585) (lf 237585)) (lf 132503030849709) (lf 8120868937) (lf 3178765)) (node (lf 7822122132367603810436) (lf 103916399648939) (lf 811043) (lf 3277117)) (node (lf 14966579351) (lf 2105505) (lf 8389533805) (lf 3408249)) (node (lf 58827831894059) (lf 7315497029) (lf 141303419314353) (lf 15435874311))) (node (node (node (lf 647185) (lf 116560715481146) (lf 647185) (lf 647185)) (lf 12550840499) (lf 122060556427466) (lf 3490073)) (node (lf 50029859676187) (lf 68723570860077) (lf 195720318058532) (lf 3244363)) (node (lf 15235080355) (lf 4899512387) (lf 1135039063399415980) (lf 3383707)) (node (lf 3288703019) (lf 6375989323) (lf 208915598770236) (lf 12214255633)))) (node (node (node (node (lf 1335431) (lf 100065759117336) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 6107603027) (lf 140754602934462)) (node (node (lf 1712273) (lf 138552693194836) (lf 1712273) (lf 1712273)) (lf 1396146124410372118) (lf 139103053717661) (lf 3375401)) (node (lf 4093911069) (lf 1564735) (lf 131957033582760) (lf 3424613)) (node (lf 56628003282983) (lf 1035941177349128326) (lf 110621361574202983892762670) (lf 14630469637))) (node (node (node (lf 73735) (lf 126455112319016) (lf 73735) (lf 73735)) (lf 16040452267) (lf 14295793812) (lf 3195139)) (node (node (lf 29138736029715) (lf 139653681234026) (lf 29138736029715) (lf 29138736029715)) (lf 16711590057) (lf 17114587295) (lf 3424565)) (node (lf 2080595991) (lf 17114325151) (lf 1071986469458690218) (lf 3309935)) (node (lf 1384489) (lf 129207314784459) (lf 8855513644349823500462) (lf 10201653272))) (node (node (node (lf 368669) (lf 139650057355316) (lf 368669) (lf 368669)) (lf 16174686381) (lf 991257) (lf 3293453)) (node (lf 10256524826167014998022) (lf 105015911276699) (lf 7181459523) (lf 3277119)) (node (lf 10625473221738958618640) (lf 5033730115) (lf 68727060930605) (lf 3506553)) (node (lf 10994736881380318609451) (lf 14832738507) (lf 811091) (lf 16107233392))) (node (node (node (lf 9961593105864873607174) (lf 136351925076026) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282388643) (lf 122060489179290) (lf 3277083)) (node (lf 10404224882845128286226) (lf 11658617006051033448476) (lf 1612345298024710182) (lf 3178833)) (node (lf 29139809902627) (lf 5704851525) (lf 62129856929895) (lf 3506559)) (node (lf 3288703013) (lf 100949364644900102929465414) (lf 139104127525053) (lf 589841)))) (node (node (node (node (lf 1597603) (lf 119856968712216) (lf 1597603) (lf 1597603)) (lf 7449485359) (lf 6107586579) (lf 141304359002353)) (node (node (lf 1812127763) (lf 131956025983066) (lf 1812127763) (lf 1812127763)) (lf 105015642742935) (lf 8523604059) (lf 3522857)) (node (lf 85837127663781805736280084) (lf 69823216672815) (lf 61030211084363) (lf 3408231)) (node (lf 88858040197222780681601030) (lf 44535120437257) (lf 132507192090799) (lf 15704342533))) (node (node (node (lf 1122439) (lf 138549740404776) (lf 1122439) (lf 1122439)) (lf 8781505959783715651750) (lf 1818822) (lf 3350935)) (node (node (lf 46732801187861) (lf 138555109113976) (lf 46732801187861) (lf 46732801187861)) (lf 2039961) (lf 778321) (lf 3359031)) (node (lf 6375596055) (lf 140200551866543) (lf 1941613) (lf 3457393)) (node (lf 1333088032240467976) (lf 129207314768067) (lf 1657386792662171696) (lf 12080701492))) (node (node (node (lf 1679505) (lf 119858981978166) (lf 1679505) (lf 1679505)) (lf 3691421747) (lf 12765570287955625001034) (lf 3244303)) (node (lf 12282159251) (lf 855787295844221082) (lf 15772442819) (lf 3178821)) (node (lf 2885984291) (lf 6644392003) (lf 139104396091627) (lf 3375485)) (node (lf 129204227498147) (lf 14832738501) (lf 1859763) (lf 16912539772))) (node (node (node (lf 1695879) (lf 14630469704) (lf 1695879) (lf 1695879)) (lf 6863008549520194945170) (lf 8389369947) (lf 3277089)) (node (lf 102814874558611) (lf 12685107357) (lf 131407143297191) (lf 3342675)) (node (lf 3020234789) (lf 112163408068740) (lf 62129856897103) (lf 1089553)) (node (lf 7315234853) (lf 13893198023) (lf 139104060407996) (lf 14630469649))))) (node (node (node (node (node (lf 155655) (lf 16107044881) (lf 155655) (lf 155655)) (lf 15906218155) (lf 16040845519) (lf 210015244501054)) (node (node (lf 139273) (lf 16912449608) (lf 139273) (lf 139273)) (lf 1387141674136125460) (lf 8389369885) (lf 3522851)) (node (lf 837756402579759250) (lf 139100906021037) (lf 1071983720075411622) (lf 3440987)) (node (lf 810740302977712260) (lf 56629748359235) (lf 61030076833871) (lf 12080021509))) (node (node (node (lf 303109) (lf 138548666662936) (lf 303109) (lf 303109)) (lf 7449468967) (lf 6241820741) (lf 141304224751857)) (node (node (lf 10403094675) (lf 131956831289446) (lf 10403094675) (lf 10403094675)) (lf 1499289) (lf 69825364451359) (lf 3309867)) (node (lf 10805813397) (lf 12819325103) (lf 13355938164155175485482) (lf 3391851)) (node (lf 127005338443943) (lf 58829174300739) (lf 140203773485287) (lf 16644087928))) (node (node (node (lf 79791760533807327459983364) (lf 116560312827956) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11216124826914795126800) (lf 696393) (lf 3383707)) (node (lf 117110136316053) (lf 11584834534455804051482) (lf 843875) (lf 3391803)) (node (lf 12819095707) (lf 17248542909) (lf 7315742765) (lf 3473779)) (node (lf 8560081976655523119240) (lf 5167996997) (lf 141303419363561) (lf 14227767303))) (node (node (node (lf 918828892453732484) (lf 138550679928886) (lf 918828892453732484) (lf 918828892453732484)) (lf 3691405347) (lf 122610379350219) (lf 3277077)) (node (lf 10268893333) (lf 33539064504365) (lf 195720318304324) (lf 3227975)) (node (lf 11476967587) (lf 15235342531) (lf 139104396091597) (lf 3506557)) (node (lf 837765199746654370) (lf 5436465223) (lf 2072701) (lf 11275477032)))) (node (node (node (node (lf 548899) (lf 17046839422) (lf 548899) (lf 548899)) (lf 15906218149) (lf 7583965257) (lf 141304358756543)) (node (node (lf 1187977) (lf 128657088397396) (lf 1187977) (lf 1187977)) (lf 1499191) (lf 139103053766861) (lf 3211559)) (node (lf 4093878299) (lf 16980091037) (lf 136905372803241) (lf 3514795)) (node (lf 30239321546787) (lf 127007486173379) (lf 69826438291503) (lf 1089608))) (node (node (node (lf 1351813) (lf 11274879016) (lf 1351813) (lf 1351813)) (lf 16040468655) (lf 14765695172) (lf 1157564759124410608)) (node (node (lf 12013756563) (lf 131957099724906) (lf 12013756563) (lf 12013756563)) (lf 1482921) (lf 140202699612367) (lf 3309873)) (node (lf 14832607389) (lf 12819292319) (lf 130307900137643) (lf 3162479)) (node (lf 127005875364007) (lf 12175328513094859710530) (lf 140203773485231) (lf 17046741118))) (node (node (node (lf 368657) (lf 131953475846196) (lf 368657) (lf 368657)) (lf 11879702697) (lf 5704851481) (lf 3195149)) (node (lf 1237015) (lf 103916399648923) (lf 7181492323) (lf 3309885)) (node (lf 14966841503) (lf 1153025970829394080) (lf 7584194637) (lf 3424633)) (node (lf 58827831861283) (lf 7315628109) (lf 9445818464107210014928) (lf 15436144742))) (node (node (node (lf 253959) (lf 126456320278586) (lf 253959) (lf 253959)) (lf 12148170915) (lf 122060556427418) (lf 3162395)) (node (lf 50031738724379) (lf 68723570860061) (lf 1892455) (lf 3293515)) (node (lf 15235113123) (lf 5167947843) (lf 1080994218401956012) (lf 3408255)) (node (lf 3020251173) (lf 7449731147) (lf 208915598639164) (lf 12215001142)))) (node (node (node (node (lf 1597575) (lf 102264782405656) (lf 1597575) (lf 1597575)) (lf 3288719403) (lf 5704933443) (lf 1153061708313116862)) (node (node (lf 1204243) (lf 139652204838996) (lf 1204243) (lf 1204243)) (lf 11437260579116744491030) (lf 1135028616763637916) (lf 3408169)) (node (lf 4093878293) (lf 69823216705591) (lf 136355080093864) (lf 3457381)) (node (lf 56628540153895) (lf 44535120453701) (lf 132507192090855) (lf 14630821978))) (node (node (node (lf 188423) (lf 128654135607336) (lf 188423) (lf 188423)) (lf 12819226791) (lf 120960574849172) (lf 3219847)) (node (node (lf 46732801122323) (lf 136355548954736) (lf 46732801122323) (lf 46732801122323)) (lf 16711590041) (lf 1144036915530023070) (lf 3473717)) (node (lf 4228112411) (lf 105015911309487) (lf 1071986469458493610) (lf 3375473)) (node (lf 26940786663461) (lf 120410416439491) (lf 9372026984762097385646) (lf 11274616839))) (node (node (node (lf 630813) (lf 102266795671606) (lf 630813) (lf 630813)) (lf 16174686377) (lf 1549304248150851608) (lf 3326221)) (node (lf 10268893331) (lf 105015911211163) (lf 15772475619) (lf 3309887)) (node (lf 725166411895472272) (lf 5570601027) (lf 8389501005) (lf 3539321)) (node (lf 102816082665643) (lf 15906480331) (lf 811059) (lf 16643981319))) (node (node (node (lf 1302673) (lf 138550948364346) (lf 1302673) (lf 1302673)) (lf 12282388627) (lf 1810525) (lf 3375389)) (node (lf 10404368998033204142098) (lf 11658900734477227884572) (lf 128108608643271) (lf 3211601)) (node (lf 2751766563) (lf 5704884293) (lf 69826572574827) (lf 1105925)) (node (lf 4094042157) (lf 14027448523) (lf 140754468831452) (lf 1187912)))) (node (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 3154468903) (lf 12470404363979179180050) (lf 17249067261)) (node (node (lf 5570224147) (lf 136354072559706) (lf 5570224147) (lf 5570224147)) (lf 855784546461073558) (lf 6376087583) (lf 3162411)) (node (lf 10805813403) (lf 69823216672799) (lf 61030076801067) (lf 3424615)) (node (lf 88859811084653856798556166) (lf 4899512329) (lf 132507192058063) (lf 15704563818))) (node (node (node (lf 1237127) (lf 139649252048936) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 1818774) (lf 3416479)) (node (node (lf 83418980732527781374738436) (lf 139654620758136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16711491737) (lf 778273) (lf 3408183)) (node (lf 6375858207) (lf 140200551866527) (lf 7584194667) (lf 3482023)) (node (lf 1333091880732508168) (lf 981897982156300482) (lf 13577312605488510795824) (lf 12214255623))) (node (node (node (lf 1417349) (lf 126456051843126) (lf 1417349) (lf 1417349)) (lf 3959857203) (lf 12765570287955625000986) (lf 3260687)) (node (lf 12282224791) (lf 855787295844155546) (lf 15772442787) (lf 3195205)) (node (lf 2886000675) (lf 13356277955) (lf 132507057873101) (lf 3391869)) (node (lf 129205167038635) (lf 15906480325) (lf 1851570) (lf 17046757502))) (node (node (node (lf 1433759) (lf 15435874376) (lf 1433759) (lf 1433759)) (lf 1482805) (lf 6241869853) (lf 3293473)) (node (lf 120409073885339) (lf 16980091067) (lf 1071984270166999238) (lf 3424597)) (node (lf 3557105701) (lf 116561454579844) (lf 62129856897071) (lf 10200743941)) (node (lf 7315365933) (lf 14966972619) (lf 2089087) (lf 14630920282))))) (node (node (node (node (node (lf 286727) (lf 16643981329) (lf 286727) (lf 286727)) (lf 12685025453) (lf 1712209) (lf 1720444884026638398)) (node (node (lf 270353) (lf 17046683720) (lf 270353) (lf 270353)) (lf 1387137825643986964) (lf 121510733455565) (lf 3195173)) (node (lf 981871590655615122) (lf 139100906021021) (lf 136905372803303) (lf 3318163)) (node (lf 810742502000967812) (lf 56630151028807) (lf 69826438324303) (lf 12080685108))) (node (node (node (lf 565253) (lf 139648178307096) (lf 565253) (lf 565253)) (lf 7449600047) (lf 5704818709) (lf 17249050873)) (node (node (lf 12013707411) (lf 136354877866086) (lf 12013707411) (lf 12013707411)) (lf 2039991) (lf 14967070927) (lf 3178801)) (node (lf 14832378013) (lf 12819325087) (lf 131407546245347) (lf 3441003)) (node (lf 100617059360931) (lf 58829979639883) (lf 131407411994831) (lf 16912449541))) (node (node (node (lf 684626317392527492) (lf 119858847760436) (lf 684626317392527492) (lf 684626317392527492)) (lf 11216124826914660876304) (lf 991317) (lf 3178761)) (node (lf 117110136348821) (lf 11584825526706189451290) (lf 876643) (lf 3440955)) (node (lf 14966579355) (lf 2105535) (lf 68726792478797) (lf 3252619)) (node (lf 1400875) (lf 7315497035) (lf 141303419347177) (lf 14228185172))) (node (node (node (lf 253969) (lf 139650191573046) (lf 253969) (lf 253969)) (lf 3959840803) (lf 122610379350171) (lf 3211543)) (node (lf 720660063086346376) (lf 33539064504349) (lf 195720318304292) (lf 3342663)) (node (lf 11476983971) (lf 1017924579749298371) (lf 139104396091565) (lf 3539325)) (node (lf 1053937981860438178) (lf 6376005711) (lf 68726792364093) (lf 12080021521)))) (node (node (node (node (lf 9518817198302440767492) (lf 92369177608216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906349229) (lf 101553901283135817486237712) (lf 140754603065566)) (node (node (lf 1319057) (lf 131955623329876) (lf 1319057) (lf 1319057)) (lf 1396149973036711974) (lf 139103053766813) (lf 3227943)) (node (lf 6241361947) (lf 139100905971885) (lf 136355549880550) (lf 3375461)) (node (lf 56627600613411) (lf 15503777987) (lf 110620845065368920025317422) (lf 14227767301))) (node (node (node (lf 1613957) (lf 116559507521576) (lf 1613957) (lf 1613957)) (lf 11745452199) (lf 120960574849172) (lf 3162371)) (node (node (lf 801725406134829203) (lf 136355146301546) (lf 801725406134829203) (lf 801725406134829203)) (lf 1482905) (lf 140202699612319) (lf 3375413)) (node (lf 1302559) (lf 17114325175) (lf 131407411962027) (lf 3211631)) (node (lf 6715398561535624495238) (lf 129206509478091) (lf 140203773452495) (lf 1105937))) (node (node (node (lf 630801) (lf 136351522422836) (lf 630801) (lf 630801)) (lf 132503030849705) (lf 991305) (lf 3244301)) (node (lf 30238247673875) (lf 103916399583387) (lf 6913024067) (lf 3162431)) (node (lf 2214846493) (lf 1597507) (lf 7584194605) (lf 3449251)) (node (lf 10994520702001000833058) (lf 14027432139) (lf 8892402629997261095088) (lf 15704342535))) (node (node (node (lf 385055) (lf 128655343566906) (lf 385055) (lf 385055)) (lf 12148170899) (lf 999920078253801626) (lf 3195163)) (node (lf 50031738740763) (lf 68723570810925) (lf 1612349146651181126) (lf 3342667)) (node (lf 8338730055520019054755) (lf 5704818755) (lf 1135039063399170220) (lf 3441023)) (node (lf 4094009387) (lf 6375989319) (lf 141304224653533) (lf 12482723857)))) (node (node (node (node (lf 1335443) (lf 10201137176) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 5704933395) (lf 140203706269886)) (node (node (lf 1812111379) (lf 126458467762266) (lf 1812111379) (lf 1812111379)) (lf 12282290327) (lf 1826911) (lf 3424553)) (node (lf 6241361941) (lf 69823216705583) (lf 136355549880488) (lf 3539301)) (node (lf 56628540137507) (lf 4899528773) (lf 140203907735787) (lf 15435874309))) (node (node (node (lf 319495) (lf 131952670539816) (lf 319495) (lf 319495)) (lf 16040452263) (lf 120960574849172) (lf 3227907)) (node (node (lf 29139004497941) (lf 138554572243056) (lf 29139004497941) (lf 29139004497941)) (lf 1384601) (lf 778333) (lf 3506485)) (node (lf 6375596059) (lf 105015911309471) (lf 1062978719843958954) (lf 3408241)) (node (lf 1333091880732508196) (lf 129206509461699) (lf 1974385) (lf 11275395112))) (node (node (node (lf 630829) (lf 12214403126) (lf 630829) (lf 630829)) (lf 8855234388183685070992) (lf 1794139) (lf 3162383)) (node (lf 10671562903) (lf 102816351084699) (lf 15504007363) (lf 3350935)) (node (lf 1335331) (lf 5570617411) (lf 8389500973) (lf 3187075)) (node (lf 129204361732267) (lf 14027432133) (lf 679987) (lf 16644104312))) (node (node (node (lf 1302663) (lf 139650460008506) (lf 1302663) (lf 1302663)) (lf 12550824099) (lf 6241869909) (lf 3522845)) (node (lf 102815008792731) (lf 12685107381) (lf 131407277777095) (lf 3227987)) (node (lf 3557072931) (lf 97926090784102505085681668) (lf 62129856929839) (lf 1089543)) (node (lf 7315267629) (lf 14027448519) (lf 140754468831420) (lf 14227767313)))) (node (node (node (node (lf 1089541) (lf 128653061865496) (lf 1089541) (lf 1089541)) (lf 4228243499) (lf 1744981) (lf 141304358969585)) (node (node (lf 3422773267) (lf 138553095848026) (lf 3422773267) (lf 3422773267)) (lf 1499317) (lf 8523604047) (lf 3195179)) (node (lf 10537361557) (lf 11732412989545260630046) (lf 13355938164705535475786) (lf 3457383)) (node (lf 88859811120685952352403462) (lf 1663051) (lf 132507192058031) (lf 16107044869))) (node (node (node (lf 1368199) (lf 100067638165556) (lf 1368199) (lf 1368199)) (lf 62125695688745) (lf 1622166) (lf 3449251)) (node (node (lf 117108257235091) (lf 139654889193596) (lf 117108257235091) (lf 117108257235091)) (lf 1531963) (lf 761889) (lf 3424567)) (node (lf 10805829787) (lf 140200551833775) (lf 68727060930667) (lf 3359091)) (node (lf 1333091880732491784) (lf 1053955576194228418) (lf 1657386792661942320) (lf 12214919222))) (node (node (node (lf 1417373) (lf 128655075131446) (lf 1417373) (lf 1417373)) (lf 3557187619) (lf 12765570287955624935450) (lf 3293455)) (node (lf 6715326495144419672198) (lf 846779546229620890) (lf 1053968771877191842) (lf 3227973)) (node (lf 3422871587) (lf 13624713411) (lf 132507057873069) (lf 3416479)) (node (lf 102816082649251) (lf 15906611405) (lf 3080313) (lf 10200743953))) (node (node (node (lf 1695903) (lf 15704342600) (lf 1695903) (lf 1695903)) (lf 33538661834789) (lf 68725718605853) (lf 3359011)) (node (lf 102815008776339) (lf 103916399665325) (lf 1071984270166999206) (lf 3178841)) (node (lf 3557138469) (lf 954875284410613892) (lf 69826572574799) (lf 10201636888)) (node (lf 11879686315) (lf 16040714443) (lf 69826438225983) (lf 15435874321))))) (node (node (node (node (node (lf 548871) (lf 16644186232) (lf 548871) (lf 548871)) (lf 15906250925) (lf 7583965263) (lf 141304358887647)) (node (node (lf 401425) (lf 119860995244116) (lf 401425) (lf 401425)) (lf 11363464594523139899412) (lf 139103053766869) (lf 3227941)) (node (lf 1286173) (lf 16980091061) (lf 132506789404841) (lf 3408225)) (node (lf 810742502202318980) (lf 12027628456416746422278) (lf 69826438324271) (lf 12214902838))) (node (node (node (lf 1122437) (lf 98967321215016) (lf 1122437) (lf 1122437)) (lf 11879702699) (lf 12544200348022960848916) (lf 17249050865)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 16711606441) (lf 17114587355) (lf 3211569)) (node (lf 12684861589) (lf 17114325179) (lf 131407546245323) (lf 3457387)) (node (lf 127005338427555) (lf 58829979607107) (lf 131407411994799) (lf 16912523388))) (node (node (node (lf 756683911430455428) (lf 126455917625396) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702701) (lf 696345) (lf 3211529)) (node (lf 6641530511650192507012) (lf 11584834533905444192282) (lf 811075) (lf 3178813)) (node (lf 12819095703) (lf 2105533) (lf 68726792478765) (lf 3375481)) (node (lf 58827831877675) (lf 6241755205) (lf 132507057856689) (lf 14630469639))) (node (node (node (lf 385041) (lf 12482838586) (lf 385041) (lf 385041)) (lf 12282405043) (lf 122610245001371) (lf 3277079)) (node (lf 1269787) (lf 68723570860085) (lf 195719646969892) (lf 3162443)) (node (lf 12013854883) (lf 1613893) (lf 1135039063399416012) (lf 3359103)) (node (lf 1417261) (lf 7449747535) (lf 208915598770268) (lf 12080783412)))) (node (node (node (node (lf 1204359) (lf 98966247473176) (lf 1204359) (lf 1204359)) (lf 8707709976289488486564) (lf 114912791199888) (lf 140754603065534)) (node (node (lf 1450129) (lf 136353669906516) (lf 1450129) (lf 1450129)) (lf 1396149973036711958) (lf 139103053717709) (lf 3309863)) (node (lf 2214830101) (lf 139100905971869) (lf 1117024664621465768) (lf 3391845)) (node (lf 30239724216359) (lf 15503843527) (lf 110621361578709332567638062) (lf 14228168788))) (node (node (node (lf 1105927) (lf 119858042454056) (lf 1105927) (lf 1105927)) (lf 12819226795) (lf 14765695124) (lf 3187075)) (node (node (lf 1220629) (lf 138554169589866) (lf 1220629) (lf 1220629)) (lf 2039989) (lf 17114587343) (lf 3391797)) (node (lf 4228128799) (lf 17114325167) (lf 1071986469458690250) (lf 3285391)) (node (lf 8486285992611741450374) (lf 129206375243971) (lf 140203773452463) (lf 10200743943))) (node (node (node (lf 368645) (lf 138550545711156) (lf 368645) (lf 368645)) (lf 16174686383) (lf 598041) (lf 3260685)) (node (lf 30238650343447) (lf 105015911276715) (lf 6913024035) (lf 3211583)) (node (lf 2214830105) (lf 4765294659) (lf 68727060930637) (lf 3473785)) (node (lf 10994736874783114616866) (lf 13758980293) (lf 9445818464107209818288) (lf 15704580202))) (node (node (node (lf 647199) (lf 131953878499386) (lf 647199) (lf 647199)) (lf 12550856883) (lf 120960977551514) (lf 3244315)) (node (lf 50031738707987) (lf 68723570810909) (lf 1612349146651181094) (lf 3457359)) (node (lf 1351717) (lf 5167980613) (lf 1957999) (lf 3473791)) (node (lf 7315234859) (lf 7449862223) (lf 141304224522429) (lf 12483436602)))) (node (node (node (node (lf 1597587) (lf 116558433779736) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 6107586627) (lf 141304359002361)) (node (node (lf 5570207763) (lf 128657491050586) (lf 5570207763) (lf 5570207763)) (lf 100617327796375) (lf 6376087631) (lf 3457321)) (node (lf 6241624093) (lf 69823216705567) (lf 1925227) (lf 3359079)) (node (lf 56628540203047) (lf 5436416071) (lf 132507192090831) (lf 15436128358))) (node (node (node (lf 581639) (lf 136350717116456) (lf 581639) (lf 581639)) (lf 16040583343) (lf 14966907031) (lf 3326211)) (node (node (lf 46732801155093) (lf 139654083887216) (lf 46732801155093) (lf 46732801155093)) (lf 2039977) (lf 6376104017) (lf 3522869)) (node (lf 4228112407) (lf 140200551866551) (lf 1071985919098699946) (lf 3441009)) (node (lf 10920688686960707141640) (lf 129207314800843) (lf 1657386792662171728) (lf 12080021511))) (node (node (node (lf 9887797121271134814212) (lf 116560447045686) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1466419) (lf 51133398278171) (lf 3211535)) (node (lf 12282175639) (lf 855787295844221098) (lf 15504007331) (lf 3547567)) (node (lf 2617548835) (lf 5570650179) (lf 110016824881924623630434348) (lf 3219847)) (node (lf 102815948431523) (lf 14832771277) (lf 203416228479026) (lf 16912449543))) (node (node (node (lf 1433735) (lf 14227767368) (lf 1433735) (lf 1433735)) (lf 12550824083) (lf 6241869901) (lf 3211553)) (node (lf 120407194837147) (lf 12685107373) (lf 131407143526567) (lf 3277139)) (node (lf 29140078370853) (lf 117111747289283) (lf 69826572574823) (lf 1106053)) (node (lf 4094009381) (lf 14966989007) (lf 140754468700348) (lf 14228267092)))) (node (node (node (node (lf 73733) (lf 131951596797976) (lf 73733) (lf 73733)) (lf 7449468971) (lf 5704933397) (lf 17249067257)) (node (node (lf 5570256915) (lf 139652607492186) (lf 5570256915) (lf 5570256915)) (lf 16711606453) (lf 8523603999) (lf 3244331)) (node (lf 12684861595) (lf 11732696719070832476190) (lf 13355938164705535475754) (lf 3539303)) (node (lf 96218610196643) (lf 58829040083011) (lf 140203907735759) (lf 16107217008))) (node (node (node (lf 1630343) (lf 102266661453876) (lf 1630343) (lf 1630343)) (lf 62125695672361) (lf 14899789974) (lf 3482023)) (node (lf 117110136283283) (lf 34638710399003) (lf 1585318752055590944) (lf 3522871)) (node (lf 14966595743) (lf 140200551833759) (lf 8389501035) (lf 3391859)) (node (lf 128104447402149) (lf 1679437) (lf 1657386792527724592) (lf 589831))) (node (node (node (lf 1679517) (lf 131953610063926) (lf 1679517) (lf 1679517)) (lf 3557187603) (lf 12765561280206010400794) (lf 3326223)) (node (lf 1253401) (lf 855786745484361882) (lf 7315677221) (lf 3342661)) (node (lf 6644129827) (lf 15235326147) (lf 139104127639757) (lf 3441021)) (node (lf 129205167055019) (lf 1695823) (lf 17249018089) (lf 10201735192))) (node (node (node (lf 1695919) (lf 16107044936) (lf 1695919) (lf 1695919)) (lf 33538661834773) (lf 8389369941) (lf 3391779)) (node (lf 120409073901723) (lf 103916399665309) (lf 1044962122311188646) (lf 3359067)) (node (lf 88253503491431971867082756) (lf 116561924366468) (lf 69826572574767) (lf 11274616837)) (node (lf 11611234469) (lf 14966972615) (lf 210015244632158) (lf 15436226662))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x474081807300c5 0x10f245fc0290146 0xd7429748c181ae 0x18f43af48c386be) (w 0x1c2463c5e7118b 0x232e31988c98cae 0x1c431887570cad 0x6540cb88cd801a)) (q (w 0x23461d98364919f 0x11a2469c3130c01 0x235e1db88d58956 0x157e2b0855f00c5) (w 0x236637387550de1 0x192246dc7690d71 0x3402b862d0eaa 0x13641dc853491bb))) (q (q (w 0x18b6316800c91bf 0x192a470c57109dd 0x239602b88e38c66 0xf4c03148e78cae) (w 0x23a62988537041a 0x32475c48b00c5 0x134c2ed48ed8c62 0x1c4e31f871291df)) (q (w 0x1c72478c10108d5 0x1d743a448f38e76 0x17ca47bc70f11eb 0x1da434848f987a6) (w 0x23f611b808091f7 0x1472390c7690e41 0x14da47fc4c50a7e 0x14ec28f49018b26)))) (q (q (q (w 0x10040404903898a 0x100447e49058b5e 0x1b9c3aa86d891fb 0x84e10981cc920f) (w 0x18cc31884c70019 0x23e61e888f89213 0x242e2a7855100ad 0x139a486c4c309c9)) (q (w 0x1da438b490f86e2 0x96c17382809223 0x1a8639786a09227 0x245630d83070be9) (w 0x1b8a47ac8f50d5d 0x174427346e38e8a 0x24661c0843c922f 0x246e01180210509))) (q (q (w 0x186c2f9491d84b6 0x1b0632186c0923f 0x1d1434649218582 0x248e26184e68d1b) (w 0x17aa492c38509d9 0x24443a3492788f2 0x24ae3b487669253 0xa12496c7130d65)) (q (w 0x24be3a4875d0d5e 0x1ada498c30900c5 0x15bc27e46b78c82 0x24d624c86029267) (w 0x1c3c277863b0e31 0x190c34881b8926f 0x1d743ad46b98d72 0x24ee24785f29273))))) (q (q (q (q (w 0x24f633687570cc9 0x1cf249fc3b708e1 0x25062eb86ad0ed2 0x13ba4a1c63f0d2d) (w 0x180a4a2c74f11e6 0xc724a3c6430ece 0x1ab24a4c5ff044a 0x15244864947928e)) (q (w 0x19b63ab866c9297 0x253603880f30cae 0x253e30183ef0c01 0x254631e874b0bb9) (w 0x190c4a9c7470bb9 0x1d5433549558ece 0x255e31e874a8cd7 0x19a23c4c44f0f11))) (q (q (w 0x159403146698e16 0x256e3ae870e92b3 0x1aba4aec9550bfd 0x24bc2ee495f8eba) (w 0xf9e1f385fe925f 0x2024b0c5050bc1 0x16b430649638466 0x13ba4b3c4af12cb)) (q (w 0x13c24b4c4c30aee 0x130c276496b8986 0x1ac24b7c57712db 0x158c4ac4971918a) (w 0x94011892292b3 0x25d64b885ea92e7 0x1a524bbc92b0e19 0x16242ff46958e9a)))) (q (q (q (w 0x1906320869892f3 0x25aa34cc3070bed 0x254e4a986430e2e 0x179a4bdc2590509) (w 0xd6c1c8497d8a92 0x26064b9879492ff 0xb0a4c1c5d90a61 0x18e432f498585ce)) (q (w 0xf941f3463980e2 0x197e2a485e887cf 0x1b4632d872f0da1 0x1d624c3c071063a) (w 0x1d242ee49899256 0x140a4c6c63b1317 0x2634357498f8312 0x26362cd84fa8d5f))) (q (q (w 0x17fa4c8c53909d1 0x1d3c2ee49938ade 0x184231fc6970c7e 0x12344754697865a) (w 0x265624c889a91d7 0x17cc2fa830911d5 0x266618585f6932f 0x15942b188eb00c6)) (q (w 0xf641be499b932e 0x26361c7898c933b 0x1834308833111f9 0x16740d384fc933f) (w 0x24c618589309343 0x25624d1c0a901b9 0x26962fb85f50922 0x269449885631275)))))) (q (q (q (q (q (w 0xf3c1be493b8c4e 0x1d5437349a786ba 0x26a649684e48dcf 0x3bc1d383a111b9) (w 0x72c22d845901d6 0x1c1439849ab838e 0x26b6038858d0cba 0x26be27188c70e21)) (q (w 0x2dc14149b186e2 0x26d629f85e69367 0x192a316c62f0c59 0xdc4271462f9196) (w 0x1d2e463874a9197 0x11aa324c64900ad 0x2d414148c7892a 0x147c1e283a8936f))) (q (q (w 0x96414745238a46 0x239e47380709373 0xdb6319836d11d9 0x138a318c7570c61) (w 0x17a2319c4c50a76 0xdbc27148ed8a7e 0x26f62c084ee9377 0xc4c1a582fb0fdd)) (q (w 0x102c2df47ef8622 0x270620585b6937f 0x16e2462c8c50e21 0x231447649c38366) (w 0x18f438884e4938b 0x160427649c78ebe 0x272e38684e49393 0x176a4e6c7670c86)))) (q (q (q (w 0x18642fa49cf89ba 0x27461de84708c33 0x13924e9c4c509c9 0x1c3e3a4863b0e1e) (w 0x27562b989cd0bfd 0x27524ebc2a50fd5 0x11a24eac4c50a76 0x15cc2ff49d9890e)) (q (w 0x5ae0b585da93b7 0x13724eec17b0509 0x175a4efc015002e 0x13ba4f0c6430e7a) (w 0x243a4f1c4c3032a 0x27960bd8281125a 0x1db44f3c74d0e35 0x1af63a686bc93d3))) (q (q (w 0x2dc14249eb8eda 0x18f43b685fe93db 0x14b416f463d8e36 0x1f7e22787de8e37) (w 0x27be403844d0fe5 0x10c24f8c17b1219 0x26442fa49f386ce 0x27d605789f29323)) (q (w 0x1f7e3f982b90fbd 0x1fce2b884cb09d9 0x1d7a3efc7df13dd 0x27be2f5895192a2) (w 0x17fa4fbc74b0bb9 0x27ee2f389f99312 0xb624fec9890bd5 0x1da439949ff84d2))))) (q (q (q (q (w 0x1d9e2db87671403 0x1d2e2ee85490e95 0x175c0dc88fb0e79 0x18ec3ad85e68e7b) (w 0x190c3ac85e68c77 0xb9c2f546438e2e 0x25d64ba828091f7 0x274600b810113a1)) (q (w 0x1a5a384c70b0e11 0x1c74276470b8c36 0x1964038471d8e76 0x280e29d89d28cb3) (w 0x16f4502c73b0e71 0x1d9c4ed4a078ede 0x2343f747678ae6 0x32c21d47ef811e))) (q (q (w 0x275a505c28f1413 0x9e42ed47ef8fde 0x130c2a488ca84f3 0x275e2a485b69197) (w 0x27ba35fc6d70d7d 0x190c4b74a0d85c2 0x99c2ed46438a92 0x283e314896092df)) (q (w 0x1842508c313051d 0x1c743b74a138c3e 0x1c463a687108e3b 0x176a4e3c9c70bcd) (w 0x18ec39a4a1584de 0x168c306463b8b6e 0x1bee3a686fa942f 0xa0250cc6170c19)))) (q (q (q (w 0x1d543954a1b84b6 0x287619386148e57 0x287e014802d0865 0x2886014812712b1) (w 0xa02511c35d0779 0x1d5432a4a25925a 0x130c26288a08cab 0x5ec51289f0944f)) (q (w 0xcfc2588610944b 0x28ae17d85f69453 0x18c2f983d70b9d 0xd04040877712b2) (w 0xd0619783090616 0xf5e12d825910a5 0x1dde01d803f0879 0x183425784b10681))) (q (q (w 0xd0630e87df0c1e 0x10ea3e2c4430f89 0x12c4429c611028e 0x16843bb8081145b) (w 0x18743ef83410b3e 0x21a422188668683 0xa401684308eef 0x1f024d2c9a5145f)) (q (w 0x269419780810f8a 0x183430784af0962 0x18643ef85e10b82 0x258a1a0c61d0682) (w 0x1cfc2eb45c1807a 0x124424780628c33 0x1f1647a82808e7f 0x258e0a3814b0875))))))) (q (q (q (q (q (q (w 0x83408f88f900c5 0x17dc518c46b08d2 0x1742b54a33890e 0x6a414d4a3580be) (w 0x13a42638374946f 0x1842b44a3989ca 0x47c47445678ace 0x1cd22b4c2df05ae)) (q (w 0x13ba51dc5e91272 0x15244464a3d8986 0x29061da8364947f 0x1c5a521c451102d) (w 0x46c0a947179402 0x129c30a413d827a 0x291623c874a9403 0xb5a523c26905ad))) (q (q (w 0x16042ff4a4983c2 0xc7a526c4991497 0x15e42bd80710da2 0x293e0ff82d68da3) (w 0x17d2528c4790bcd 0x1d5c36d4a5385f6 0x295605782828db7 0x290a52bc1df05ad)) (q (w 0x296615b888f056a 0x193436ec7450db9 0xb5a52dc05706ea 0x238c35349839306) (w 0x32471c24100ae 0xd5427646318c62 0x28ee51d85b694bb 0x1ce639d873913ad)))) (q (q (q (w 0x21da52fc479110d 0x298e4478a61889a 0x1d6e3ae875b0cbd 0x194602b87050ca1) (w 0x299605a82ef0505 0x180a485c62f1215 0x29a618d8a67893e 0x29ae11282230519)) (q (w 0xbbc176848100ad 0x17aa536c5e90bce 0x29c62418a6f85de 0x242a539c20303c9) (w 0x1c2485ca6914e2 0x18bc53646558caa 0x15f42bf890b14d2 0x242e0ed82d68c5f))) (q (q (w 0x29d62ad855d00c5 0x29b42a3854500ad 0x1c432b87570c96 0x1c8a2a3ca710b0a) (w 0x1d34358464b8eba 0x1ac639d87268caf 0xedc26985a50a5d 0xe4e1c985b68e47)) (q (w 0x140a393c5590be9 0xb44d34a6d871e 0x288e1e78a22934f 0x60a09ec08d0279) (w 0xac0c041838056 0x61601581848303 0xde21bfc02d06fd 0xb41be4379805a))))) (q (q (q (q (w 0x6be01e81ae86fb 0x6b2015c02b030d 0xec06e4187807a 0x6b601f88fc81bb) (w 0x84a046c08d02a5 0xe4022415383d2 0x23e0478254808b 0x31a064c0290191)) (q (w 0x24420740298052 0xe601c80468123 0xe42023c02d06f5 0xec4d140c7807e) (w 0xb6016899c83d3 0x294a109c03f12fd 0x22420642558c4a 0x10e00f804286f7))) (q (q (w 0xe1a1bac02506e9 0xd40ce4387806e 0x66601a8198833b 0x5fa0cdc0350335) (w 0x21c120417f8046 0x2ee01080ba8483 0x912042c08502a1 0x134c4804151810e)) (q (w 0x90e0438242848b 0x2412068c03301a1 0x135c4d04391807e 0x103e1388a36881b) (w 0x267a47ec6271335 0xd44674901807e 0x24162a489c6919f 0x32368c5770da1)))) (q (q (q (w 0x18dc00646358c6a 0x18de3278056801b 0x15a326c64d00ad 0x196c03840578ca6) (w 0x1c632e80708c9f 0x462329c6750231 0x19f40b041198ce6 0x197634181608cb7)) (q (w 0x582339c68102c1 0x1bbc1f841618cfe 0x19d637a841a87e3 0x106a33ec6f90835) (w 0x1d0c2eb441b8dee 0x175e3a085d68cff 0x194a1f8c73b07e1 0x1b5c32e46538dae))) (q (q (w 0x1a063b486fe8cbb 0x1b0a32dc7690cb5 0x1d7438046838eba 0x5863ae81608d87) (w 0x19ca30cc75d0c31 0x1d342eb46738e9a 0x1a263aa86888baf 0x1b3234dc7550d35)) (q (w 0x1d5c34246cd8eaa 0x1a763ab869c8d0b 0x1a1a330c7450cc1 0x1d1431a46878e8a) (w 0x19d63a286748c6b 0x193a31bc72f0c6d 0x1c1433d464f8e5e 0x1b5e38286ea8cf7)))))) (q (q (q (q (q (w 0x32038c70500e1 0x1b5402b400d8daa 0xee01d801a80af 0x6a03cc0790035) (w 0xbc00d46d58ee6 0xf601e801a805f 0x6a01fc03f0035 0x1dc00d407580ea)) (q (w 0x1bae3d6801a80ef 0x6a377c7b50035 0x1ec400d46f58f96 0x1be63dc801a8def) (w 0x6a37fc7c10035 0x1f6c00d47018f9e 0x1cbe3ea801a8e0b 0x6a39dc7d90035))) (q (q (w 0x1f4400d47418f7a 0x3e00780808037 0x202008c0110101 0xc402140138026) (w 0x9c02240438106 0x9e0138038808b 0xba00ec01d0da9 0x1de4375402f8eea)) (q (w 0x2063c086ee8073 0x1bda36ac7970de9 0x1e1437c46eb8efa 0x1bd63c586fe8ddf) (w 0x1c1237bc79b0e01 0x1e8c39746f98f56 0x1c063d3873a8dff 0x6a382c7870e81)))) (q (q (q (w 0x80c29b401b8f3e 0x1224031872f8a5e 0x10c421783d908c6 0x1d060bd89128e77) (w 0x15b6297872f0ad9 0x1d0e01f803d0a05 0x15b43a2c05f0205 0x25c42f4474d88de)) (q (w 0xb9c2a487410eab 0xd741bb856c8eaf 0xb9c23c88448adb 0x10aa3aec97d0bd2) (w 0x10aa3b4c4310252 0x1d723b9c7690926 0x40c237475d8a92 0x9e04580268f37))) (q (q (w 0x2202045c4d509f5 0x20523cfc821089e 0x1e7e3cf844d08a2 0x176a3d3c4d90bb5) (w 0x10f23d6c4db04d6 0x1ec0a485b309ea 0x22122d9c4030966 0x180a3d8c825089e)) (q (w 0x14fc45547b58626 0x131427147b98a92 0x1f0629f84e28f7b 0x1ef445847cb944e) (w 0x1f460a281028f9f 0x21723eac5710a39 0x1f663da885f13b6 0x1f3c3edc53f1161))))) (q (q (q (q (w 0x25fe26589bc8f9f 0x266e40987b51021 0x267601f803b0879 0xfec29b872f03c5) (w 0x29d4297499f80fe 0x78453a85309343 0x21c43da88ba9347 0x69c28149bd90c2)) (q (w 0x28de09f808c938f 0x6f244fc479113d 0x11344154a538082 0x29e629f885c94ef) (w 0x239a4cdc99b1049 0x15a253dc409080e 0xd8c21e456983c2 0x12c40094363933a))) (q (q (w 0x11e444d4a7d895e 0x10c41ad843c94ff 0x7560ea85329503 0x2322541c2610519) (w 0x130c30c4a858cda 0x21431b8678950f 0x17dc185855e9513 0xae440b4a8b8be6)) (q (w 0x2a1654280f0951b 0x17d235fc6bf0519 0x2a462af8a8f9262 0x2a4e5458491091e) (w 0xc4c42e87870fd6 0x202c54988b0952b 0x19843264a978f56 0x237607788dc9533)))) (q (q (q (w 0x16044258505108d 0x209254dc5ff13b6 0xa9442c4a9d8572 0x22b2550c7b5153f) (w 0x2a8e3d188071526 0x239a552c93b1165 0xb94553c317062a 0x17fc2c285410a86)) (q (w 0x15044724aa98c06 0x242555c4e51192 0x2a4c45043f587ea 0x1f623cbc7970ffe) (w 0x27ac54147ff854a 0x27ae3da83130326 0xa9441e4aad90c6 0xa02558c7b5155f))) (q (q (w 0x2572559c2e302ee 0x105c30c4ab58b02 0x10ea55cc4d1156f 0x27cc2734abb81ae) (w 0xa1454b80af098a 0x17743a4895b12be 0x2a5e12d883b02f6 0x257c27389f50509)) (q (w 0x113c41249f592b6 0x2afe44282b9157b 0x22f454b8ac19176 0x5ec4fa4a9790a2) (w 0x96c2ee8749098a 0x131412d89f49587 0x201c5524ac582f6 0x9442e74aa58f46)))))))) (q (q (q (q (q (q (q (w 0xfdc3ff895904a3 0x2a0421c81490966 0x1f7c39f837906b6 0x28bc2188491091e) (w 0xa140578aa5085e 0x2b1e2ff856f04b6 0x1f263fe87c911cd 0x2a8422e896101d6)) (q (w 0x2a9421584730ffe 0x150c28c802506ce 0x1a0427284e70a82 0x2b1c35986ad0e26) (w 0xc5c0bd84c50a2e 0x16042c28603062a 0x2754562876b0bfe 0x16da28ccac302f6))) (q (q (w 0x226429d840b0ae6 0x272444a896110f2 0xe044fa87190e6a 0x226c262817b0872) (w 0x2b0c28c84950932 0x2aa450d451984b6 0x256c4af892b09ca 0x13142ee87490e8e)) (q (w 0xa9455647fd82f6 0x1ff445c8961114e 0x20243eb89d5116a 0x227424c817b0f4a) (w 0x58228cca970a32 0xa9441448998396 0x10f40658a111543 0x1af44f384ed0702)))) (q (q (q (w 0x96c2c085ff0eda 0x102c3b34aa5898a 0x20ac41a87678a76 0x20dc552883112c2) (w 0x1464417849914ee 0x2a4c4194519952e 0x146441c87e30f02 0x180c1528a94954b)) (q (w 0x96c4fa8a958ed6 0x2aa655184c302f6 0x2aa445c82a510c5 0xa540c349eb93d6) (w 0x16cc259850300fe 0xd6c54084390292 0x10c424783790032 0xa1426080af085e))) (q (q (w 0x258454a895f13ea 0x1e5c0bd825b0bc2 0x113c41142959546 0x1e5e15c85b39106) (w 0x27ac14a8a959172 0x22745498896852b 0x1e4e24c87930ff6 0x15c3944295852a)) (q (w 0x130c4fa47fb8aae 0xd9c4c8489782f6 0xa14057895b0862 0x257c14082e112be) (w 0x174422d499182f6 0x1b0c21789f508e6 0x27ae4af8285015e 0x139c46483c911c9))))) (q (q (q (q (w 0x26444f5889c93eb 0x1d1c4958603057e 0x17743a4895f0502 0xa543c9817b04b6) (w 0xa5654b8519154a 0x211c42083951391 0x2754273884b0a0a 0x212a1cac5e1098a)) (q (w 0x16141f888410816 0x19641c08961074a 0x63c31a843d108e 0x32c06780cd0326) (w 0xc4c1478a831572 0xa94407883d04c2 0x279c1ca81730572 0x1dac3b787110d7a))) (q (q (w 0x1e0c2f08a9b0eda 0x5ce24c87e50f6e 0x21021cac4190c69 0x146642683f1889a) (w 0x21220b9c82702e6 0x213c42281731526 0x2a5c14a87850fce 0xa5624a8a0882e7)) (q (w 0x20b415c84471019 0x1e1422288368f0b 0x113c43b4785905a 0x264615c8793902e) (w 0x2dc15c84431029 0x195c12d82851322 0x20624c8c17b0eda 0x27ae22389c98572)))) (q (q (q (w 0x282620984150c59 0xf0454bc3e10755 0x19dc3768085097e 0x13142648631001a) (w 0x3ac07780ed06b2 0x175c223845b08b2 0x226c20884750932 0x264444787a10fa6)) (q (w 0x1dac361876d04b6 0x215a076c7710e12 0x19de3da83c1854a 0x111c15282b91335) (w 0x208233bc2bd0cee 0x26f422387718546 0x19de15e8677111e 0x234a4c8c49913d5))) (q (q (w 0x264444d499b8aee 0x3b433b8499110e 0x116c2e884e481db 0x2a2c2fa84730a72) (w 0x1ff417082bf1116 0x1e3c3fb817b1436 0x180c3e187f50f1a 0x256c4af86c31256)) (q (w 0x22442ee87490e8e 0x139a15fc785110e 0xafa210c5d10842 0x96c55942bf888a) (w 0x126422288868cef 0x5cc3c280ed057e 0x224c2238a9c81db 0x1e1622288ba857f)))))) (q (q (q (q (q (w 0x5cc0768893057e 0xafe2c984fa81db 0x111c4c8c2b9101d 0x213254dc84313d7) (w 0x3b44218a9b088a 0x1fbc4a340ed82e6 0x49c1ed80630506 0x287c217842b015e)) (q (w 0x10ba0b9c20d05c2 0x28c3e847ef890e 0x18c47c846f128f 0x287c51987ef024e) (w 0x121c2fb85f3041a 0x2a761fd8a229537 0x10bc0b988bf118d 0x17cc1068a9b00b2))) (q (q (w 0x96c15e84870bee 0x5ce2af85f480b3 0x2a2c245848d1521 0x22344ea888b117f) (w 0x1e3c3fb817b11fa 0x2a464e9888a918f 0x17dc29c848d0abe 0x195c50d82e10bea)) (q (w 0x5ec3c787f70e22 0x17dc51885f2954b 0x1e3c3fb8a8e9463 0x15cc46983c0951f) (w 0x157c4ac888b111a 0x122c552876d151e 0x231c24a8a31091a 0x25321e0c7f70f1e)))) (q (q (q (w 0xf04416494d843e 0x2a6c449405980b2 0x1e5c15e80591016 0x2bc217405981da) (w 0x2a3e32b82830783 0xf6c23789470865 0x28c4185893111f2 0x17cc50f82bd0fc6)) (q (w 0x286a185c4870bee 0xb843b6865702f6 0x13a247cc4870bee 0x276c459494782f6) (w 0x287c4038aa311fa 0x1abc50d4aa5890e 0xb8455286af82f6 0x2a9618584870bee))) (q (q (w 0x125451986af100d 0xb8450f88f9154a 0xc2c24385f70be6 0x15840bd8a908617) (w 0x256c18485f50a72 0x1774518874911d6 0x1e3c3fb88c7092a 0x161c55547f7905a)) (q (w 0x162c4fa48c7898a 0x23e60bd84c313e2 0x27d62a584090b6d 0xc2e18587f7111d) (w 0x121c2fb82e10d5d 0xc2c41d88931176 0x14e44f984e88617 0x9cc38083b90a5e))))) (q (q (q (q (w 0x229c26985db04e2 0x1ff405788af112e 0x1f5c12d817b050a 0x257c4ad87a51012) (w 0x218c2ff856f0e92 0x17743a3892b0f6a 0x25407947f79172 0x19b434e81cf058a)) (q (w 0x22443fb88388ffb 0x208c52988828fef 0x1a9455d89f50486 0x218c464865511ca) (w 0x1f5c30088d3062a 0x250c50287a51012 0x225e3a3892b0e9e 0x1041c6898f0371))) (q (q (w 0x9c413988230e02 0x218a4c7c8831576 0x134c2ed898f1416 0x231c47c88af114e) (w 0xb9444b856f0bfa 0x1f5c12d817b0d5e 0x250c4ad87a51012 0x19dc3a388db0e9e)) (q (w 0x22e42ee874912be 0x127424f84951072 0xa0c08482c28faf 0x1f5e3eb87f6912f) (w 0x1fde009800f0079 0x22f2463c13f0695 0x3b402c830b0fae 0x2a2c239842680b3)))) (q (q (q (w 0x138431a88330166 0x28242eb84c7098a 0x5d44fa86490c9a 0x1f8c3f088fd106a) (w 0x1bec3d987810efe 0x1dbc502876d04b6 0xb9405c82828617 0x275441a442784b6)) (q (w 0x12342af89591066 0x286c17085f70bea 0x1e043f184270616 0x13862ff876d0cae) (w 0x286a37dc8bf1065 0x195c27082e302fa 0x1bea270c5ff0eda 0x1f8c47e88350ae6))) (q (q (w 0x138627086fb8f02 0x195c27284270615 0x131429c876d0e22 0x24c42fa85611066) (w 0x28c447581e70916 0x1e043f184e1092a 0xc2c4698aa08617 0x136c0ec85308617)) (q (w 0xd841de899d0abe 0x34c081847107f2 0x76621d843901aa 0x29ea185c6fb0615) (w 0x13862dc85b7047a 0x1df2212c42509d1 0xa0c47580b70572 0x17cc17083090fbe))))))) (q (q (q (q (q (q (w 0x12344cc46fb8bea 0x1f5e0bd830a8f03 0x96c212c4250509 0xb842fa85390e22) (w 0x1f8e3b686571436 0x23ac3c3c2a50f0d 0x22fe2fa85f30612 0x23e615c82a51021)) (q (w 0x1f5c3f188d3088e 0x16c0ec881e8faf 0xb0c073846a80b7 0x24ac3da87868fc7) (w 0x1f7c50d88eb0d5a 0x17d42f982e10612 0x1c4432b8424931f 0x109629c825b0eda))) (q (q (w 0x1ffa4eac78711f9 0x27543c387810abe 0x1f7c4c784250f6a 0x26422380d0884b) (w 0x193c33388bf051e 0x1de416182c1043e 0x23ac46d86c10eea 0xb8418487df0d5a)) (q (w 0x96c2fa85f30df6 0x157c0ec881c8613 0x16c2b9848b11d6 0x111c475848b0ade) (w 0x1df202dc78111fa 0x16e02d82b9088e 0x286c35686c10fc5 0xaf402d85f705c2)))) (q (q (q (w 0x17f418487df04b6 0x109424a849f093a 0x16e18587d702f6 0x76610c82230369) (w 0x6d2184c4431101 0x1314456430b833a 0x20c04381bc884b 0x1bee22283088ccf)) (q (w 0x13144d4405b80b6 0x5ec05b88b1050a 0x265c41285390abe 0x202c3d587810572) (w 0x1de64f089ca8eeb 0x111445d825b0ee9 0x164076805b1076 0xa3c14a860280b7))) (q (q (w 0x22e214ac6bb0ed6 0x78a3bac4450572 0x1054318477d82ca 0x111c41144138826) (w 0x16602c805b0eea 0x242202dca8f0ed9 0x9941b647758992 0x10843ba89e109ce)) (q (w 0x21242b9884a84cb 0x11144f5884c86db 0x108454d88428843 0x3b402c87e7109e) (w 0x195c3a04059857a 0x23ec210c75f01db 0x2a843c3c47f0f03 0x23cc33f47ab8626))))) (q (q (q (q (w 0x1643d586fa8faf 0xa0c05980f28f57 0x2324336825b084e 0xb9c22287d3100a) (w 0x23ec3af865708aa 0x109e24e849f08fe 0x9923f1c0b9050d 0x23240bd82870166)) (q (w 0xae43ee87af0ef6 0x1c443ac825b05ce 0x20ac10f875f0cae 0x12742138443088e) (w 0x1804301821f093e 0x1b0449582c30582 0xb9c23f88fb0eb2 0x2484356426584b6))) (q (q (w 0xa1a3f3c67703de 0x1440bb80f30166 0xb040af851b039e 0x195c2eb86c10586) (w 0x1ffe12d875f0eb2 0x87c16080ed0d89 0x1db2405c25b05ce 0x23ae30188bf81da)) (q (w 0x99602c87ab04c9 0x16413287871075 0x1acc4a181b484cb 0x5dc33b81f5033a) (w 0x193c31b800b12f2 0x19bc338868d0cea 0xc4c18b809f01e6 0x2c20d4787862a)))) (q (q (q (w 0x1a8c0e787ab8012 0xb140f786510c6e 0x12d42ff85470f0e 0x29c418a831704b6) (w 0x23ec24082e70bd2 0x23923c3c76d0d8a 0x19c407948fd8aaa 0x19dc1418637012a)) (q (w 0x5ec185490984b6 0x15f407982430012 0x1a9c464867112f2 0x155447286370d16) (w 0xb9c48486b31286 0x17fc18a8313062e 0x57c4a087408617 0x7bc32886a3039e))) (q (q (w 0x17fc2a3830b058a 0x115412d8787096a 0x17a45388315062e 0x1b1447d848105ce) (w 0x1abc3d0430b8eda 0xc2c35787d28f0f 0x17fa185c2e70f0e 0x1a8c24e81cf0a8e)) (q (w 0x239432882c51192 0x286c33b890902e2 0xc5418b825b05ce 0x1b1447d848114e2) (w 0x1abc40246c58eda 0x3b4185478785ce 0x1f0a185c4210f0e 0xa0c36280af085e)))))) (q (q (q (q (q (w 0x11cc173825b1236 0x205a362c75f11f6 0x23f23c3c8571576 0x120417385e914e2) (w 0xae43bd48fd91f6 0x248615c87ae8ef7 0xc5418b88fd1191 0x25061d8809091fb)) (q (w 0xe7c2a284d10a39 0x232431a88e50ffa 0xb9c24e85fd0cb2 0xe7e18a831704b6) (w 0xa9442f896110b5 0x151647e89790afa 0x1dec18989210bfe 0x17fc18985448ef7))) (q (q (w 0x1f0c1e080e08a8b 0x1e242a280330062 0x12d425e86690ef6 0x1b1447d86b508e6) (w 0x3b422a875f0eda 0xa943f440318616 0xc6189830b0062 0xa1a070c4951575)) (q (w 0x160445240ed82ee 0x15160bd8286897b 0xf060bd83c1050d 0xde2334c8c50bd1) (w 0xc402c46b58762 0xa9441b403184ca 0xc4362c82914ee 0x1abc44740318626)))) (q (q (q (w 0x2ea3c4c2e70ef7 0x96c3f347fd9532 0x1a0c48482c28fcf 0x18043b6876b0cae) (w 0x1f9c47288c91016 0xb9c47d85e90902 0x202e24e849f04b6 0xb0430080b11299)) (q (w 0x1b0449582830586 0x202c3af87590cae 0x127424f825b05ce 0x29c44b88a6491fb) (w 0x180c54688fd131f 0x1e3422a825b117e 0xa5245fc7c30fea 0x96c40589979272))) (q (q (w 0x1f0c3fa878d08aa 0x4c424089089353 0x1a0c14788fb0586 0x1dac32b86bd1272) (w 0xb9c4d486030eda 0x1fd43c6845504b6 0x195c36088969353 0x225e538875f0eb2)) (q (w 0x23ea3c4c8bf0f11 0x23ae47588bf896a 0x1c47e84511009 0x73c28d85d70cea) (w 0x19c433086a10176 0x87c24f80f30cde 0x18043018171012a 0x19dc14182c30582))))) (q (q (q (q (w 0x1b04495891b1436 0x23ac3af87590cae 0x1e22a825b05ce 0x146e12d82e7112d) (w 0x3cc35d86830585 0xcc3dd8671051e 0x96c40586370006 0x1f9c47d84810a36)) (q (w 0x19d624f82e70bd2 0x11cc45f805b0c05 0x108412d82e711f6 0x384410405b8f12) (w 0x4437f40e190c2 0x180404a894c8d43 0x24ac14182c30582 0x1d7c3ac86570d82))) (q (q (w 0xb9c24f849d117e 0x146c3d987e104b6 0x1f9e03681ce8f13 0x1a8c33880f311da) (w 0x25424086510c6e 0xb0c16081eb02b2 0x1a0c50d828311f6 0x1db43b586571272)) (q (w 0xb9c28d87890c06 0x1e263bf87e104b6 0x1e2244bc0110101 0x115402c803100b6) (w 0xb9c357403184ca 0x996099890880b7 0x16441d805b1581 0x26407940318062)))) (q (q (q (w 0xd6446640998262 0x175c0b880b307d6 0x286c14185ff08b2 0x1a0449584990822) (w 0x1e843e988050cae 0x11143af87591136 0x96c173847f11f6 0xb9c3bd8315062e)) (q (w 0xd6623c87808263 0x24ac22289950c05 0x1dee23f88fb0eb2 0x126447d89890c05) (w 0x16c44d478988f2 0x11e454f435986b2 0x1d0435b876511f6 0x180a1acc31306b2))) (q (q (w 0x1adc49587651016 0x1f1c3fc87410d5a 0xd6428d87890f22 0x1b121acc03100b2) (w 0xd6441787890626 0x297a1acc03100b2 0x227c3c046ad88fe 0x16401883591076)) (q (w 0x23242a988e48063 0x172c4c6894086b3 0x212c26985050a5e 0x161c2bf88471092) (w 0x1e0c1ac856f0b16 0x127c29c87e50f6e 0x98414a4359893a 0x24235bcabb107a))))))))) (q (q (q (q (q (q (q (q (w 0xbac1ac46c5879a 0xd662f585e705d2 0xba43c8c5550bd1 0x1fe601885188f8f) (w 0x2ac41ac88d3155d 0x202e1308a1086b3 0x10ec06582a5107a 0x1d7c35e8ab1092a)) (q (w 0x12d4558435986b2 0x16442887f906b2 0x25f442543598062 0x2a0c0c9884712c2) (w 0x24e4152883d0626 0xc5c18a88c8913f 0x17a40f782c091d7 0xe8c28e41ef85d2))) (q (q (w 0x17940e784d10b0a 0xb0c163862d1192 0x33404c818b031e 0x26441478a83019e) (w 0x2394324866b0d36 0x20f4130831303de 0x227c2408483054a 0x1af449c86830c96)) (q (w 0x1fe41ac876d0ed6 0x1edc3c1882708aa 0xc402c88510fca 0x211424c8ab0819b) (w 0x1dac35e889e819f 0x11e428c80cf0eda 0x214441380cd108a 0x2772018c0590062)))) (q (q (q (w 0x1bec5314059815e 0x96c17289b6819b 0x63e2228856819f 0x10ba0f7cabb10bd) (w 0x157c2fc435980b2 0x1f403982e1077a 0x40c1ae83cf0506 0x11a4057811d0146)) (q (w 0x287c215842f08d6 0x1d244af8879090e 0x177424a825b057a 0x1134441844d0932) (w 0x4740144073819a 0x189c43f43a381b2 0x16f40fa824088ab 0x10ba268c40b0b6e))) (q (q (w 0x218406f843b0746 0x121c235831301c2 0x38624a84991136 0x157c1bc811d0865) (w 0xec41dc89310bf2 0x189c4598573115a 0x11a423580e10c02 0x226c3d18807090e)) (q (w 0x125424c80731172 0xa2039c0cd0062 0x1eea070c11d0146 0x1fe63d783a39576) (w 0x23940428477097d 0x2aec3f4489f94f6 0x113422a491b8fba 0x121c1ac44558062))))) (q (q (q (q (w 0x17743a4895f04b6 0x1ebc15187ba9283 0x216415188188f77 0x23ac3278679113e) (w 0x1fa233cc315062e 0xb9433c87dd0546 0x19dc4a087bb0d5e 0x1d444af8709123a)) (q (w 0x11542be85dd0e92 0x180c2ff87b508a2 0x10f222ac0cd00e6 0x267c1c684b30292) (w 0x110414b85028cf3 0x5142374297871a 0x1144151880c8d5f 0x1cc3da84551052))) (q (q (w 0x1144151882288ab 0x1cc3da845510c6 0x11bc070873a88ab 0x9cc13887430772) (w 0x1cee26984870bb6 0x9cc13886790e85 0x19e6269873b0bb6 0x9cc13882970e85)) (q (w 0x15bc06f86790bb6 0x22b426988070f46 0x22cc2bb88a513b6 0x26f42ff80310c4e) (w 0x22e44de8771057a 0x33415e807308aa 0x336075845a80e7 0x1e7a14bc4db0bb5)))) (q (q (q (w 0xd6441b445581be 0x195c12d848712aa 0x22e21acc0730eda 0x1db44ab83590bba) (w 0x2554039435980e6 0x33623d80cc8cf3 0x12cc09f805901c9 0x32c21d843d07fe)) (q (w 0xa8c4308313051e 0x1af432b825b004e 0x115441088370eda 0x9e03983590cf2) (w 0x255402cc309111d 0xeaa013c073004e 0xc2c0034073880e 0x1074185851b083a))) (q (q (w 0x39602d8026800f 0x4c609886fb0615 0x109a072c0e514ed 0x29fc3c0413f843e) (w 0x180a003c837000e 0xb0c1608601027e 0x23ec3ac86c11256 0x4c4447877b08fe)) (q (w 0x20dc173825b000e 0x4c612d83c0800f 0x1e0728007004d 0x1d34013c6af08d1) (w 0x4fe1ad837881cb 0x3b612d82e301d9 0x1e5c0188625000d 0x19dc4724309800e)))))) (q (q (q (q (q (w 0x1b841c3430b819e 0xf06227887e86b3 0xc4213c6290eae 0x10ba22ac0070612) (w 0xb9c32f467988e6 0xb140b881ce8cbf 0x1b863da88f88d5f 0x24e447d84730261)) (q (w 0x1b843b6876b0cae 0x1c18482e708aa 0x115615c881e8263 0x1b860588171073d) (w 0x15443598a050b75 0x23ac553830b047e 0x7be0f7881e8617 0x1ace0108023050d))) (q (q (w 0x19d237dc31311f1 0x207c0f78abb132e 0x125412d879d1006 0x3b40e746758932) (w 0xa1a076c009012a 0x14408481cf02e2 0x1a8c33880ed01e6 0x15fc2b980710c9e)) (q (w 0x24ac16182c10c02 0x1d7c3ac86570d82 0x246c3fc84b511f6 0x126424a82e704b6) (w 0x262076c49d093e 0xb0c04a80d1127a 0x1af43608283051e 0x146c3af87590cae)))) (q (q (q (w 0x1bec33a80ed117e 0x18a4173825b084e 0xc4098849f0932 0x25e2076c0070612) (w 0x4c62c483850e3a 0x1a0c48982650d5d 0x17fc3b6876b0cae 0x2a9c328857d0d46)) (q (w 0x1f0c446853d0aa2 0x11fc23c878d0fea 0xb9c47d85e90902 0x108412d898f062a) (w 0x17a423f8a3e84cb 0x99447c438591f6 0xc2c44642658626 0x120423f84b70f1a))) (q (q (w 0x96c4c785fd093a 0xa0c33b86e08617 0x1ac436086b31226 0x1d7c3b087590cae) (w 0x1264173830b11f6 0x1fd2185c25b131e 0x25c41414421888e 0x11fc05b88fb084f)) (q (w 0x108418587c3016f 0x1e1a185c2e704b6 0x107c2eb44b588fe 0x1d84358839f02be) (w 0xb143af86570d66 0x19b424c80b301e6 0xc5c05c849d11d6 0x23ec3ac86c105ce))))) (q (q (q (q (w 0x12e42dd415f84b6 0x15140af8551047e 0x195c3b08a050bfa 0x96c17388fb0ebe) (w 0x1fe4189849503de 0xc2c25a87871236 0xc4c3148265092a 0x242435187e682bf)) (q (w 0x5c4240853d0ca2 0x17a416182c1111a 0x26cc489867711f6 0x195c49c86830d66) (w 0x263c173876d0ed6 0x23f20f7c42104b6 0x263c3c4878d0f86 0x180c05b842104b6))) (q (q (w 0x1e24173825b03de 0x1dac49c8384816f 0x26a20f7c2e70c06 0x1e2444387870a36) (w 0x99605b81ef092a 0x104c07981710fc5 0x1a8c33887ff082a 0x1acc038864f1192)) (q (w 0x87c161875f0cae 0x96c3ac86c10582 0x1ebc14983a2843f 0x246a019c033006a) (w 0x1804019821f052a 0x1d6449c86bd1256 0x99423f88fb0ebe 0x7bc24a849f093a)))) (q (q (q (w 0x1e24173825b016e 0xc4076815f0c52 0x1daa019c309000e 0xc4c55040358eb6) (w 0xd205bc0070066 0x24e435d403585ce 0x66c41482930c5e 0x2a4040815504e2)) (q (w 0x32c34684d30bb6 0x19644198831071a 0x15cc2bb84390876 0x180424a849f0afe) (w 0x96c01a8603129e 0xd63d9877f0fc2 0x2dc01a86291069 0xcc18480070062))) (q (q (w 0xce2268884800f 0x2a600380359176 0x2de20483c90b6d 0xc445e86250151) (w 0xdc444240a9800e 0xd9c05784311126 0x1c4432b8947050e 0x5ec2a485e90ebe)) (q (w 0x16c45d8629116e 0x1c41d80a905ce 0x1464054c03104b6 0x5561e7837881db) (w 0x7be215815f86ba 0x3b210fca070c01 0x2a4018884f0c4a 0x15244e1890c84cb))))))) (q (q (q (q (q (q (w 0x15442f4428792d2 0x3b214ac2e90527 0x2144189883d054a 0x1ad407242e98152) (w 0x10bc21580bd0ada 0x210c4be875d08e6 0x134c227880f0886 0x15cc2bb8849108e)) (q (w 0x21042f182bd0ade 0x212c301876b1272 0x180c3b78a0513ae 0x2144420840b05d2) (w 0x39613280a91096 0xba624182eb0bd5 0x1924240854f0bcd 0x1d8214ac29505d2))) (q (q (w 0x17f432a82950e72 0x1f943db8783062a 0xbae205849d093e 0x87e2bf823d043d) (w 0x24e422786b7101d 0xbac10f8655052a 0x127c24e88410816 0x209c42580e5092a)) (q (w 0x21443f287b70f06 0x3b431482650152 0x85412140318062 0x1802054c1bd0372) (w 0x5ec33340e58ae6 0x87e2bf860081db 0x21c2de423d862a 0x1c4c33f42658112)))) (q (q (q (w 0x18cc4bb89da852b 0xc260bd8a0285d7 0x1a0422c430b8e22 0x15242df43158eb2) (w 0x73a1c2c089010e 0xa0a0f5c15903d6 0x1564548439f91ea 0xffc10943a38a72)) (q (w 0x164c27e4413887a 0x44009803a882b 0x108626588e0883f 0x12d61f6813b1191) (w 0x16e225cc14101b9 0x88410b89690e2e 0x10aa28cc5770a92 0x179c1b387f508e6))) (q (q (w 0x1c4449c84e31196 0x152413287370e6a 0x239425a451b8986 0x7dc1b781170a32) (w 0x25cc2f385e90c02 0x24e4495890d09c6 0x1cdc39a87330e22 0xdc2bb84c30a92)) (q (w 0x12d41cb85b6896b 0x15dc28d85770a92 0x28141c984e2872f 0x17fc3b6876f0e22) (w 0x15dc2618549072e 0xe5e35382408727 0xf1c10a811711c5 0x17a413285b903ee))))) (q (q (q (q (w 0x25cc4b482870bce 0x24e4502890d09c6 0x1dac3b7871113ce 0x15dc26185490eda) (w 0x12d61a78386850f 0x12dc2f3451b87da 0x146c27187130ec2 0x9942db86390dca)) (q (w 0x146409d84c30a92 0xfb41c980370c02 0xde2bb82870bfe 0xf1c36d842306e9) (w 0x138c2f3834f06b2 0x1cdc39a87111272 0x15241c983ed006e 0x15dc14385ff0986))) (q (q (w 0x1cdc25b85b6806f 0xdc276864313ce 0x130c2bb82870bfe 0xbb43c840378a92) (w 0xa1e26982be8277 0xdd214ac29509c5 0xcdc16b42bf8786 0x13942e9828086b3)) (q (w 0x108e38886570727 0x29ca28cc95b0e69 0x146e4ff82dd045e 0x86e10d815b0399) (w 0x1b422a2c193126d 0x13bc148828d026e 0x64c386891111b6 0x4de12c84c313e2)))) (q (q (q (w 0x80616c820105bd 0x18a2a7c6190d75 0x274a186c30d061e 0xfec237430f82fa) (w 0x17f61938a128b7b 0xa0a317c75f0bd1 0x110c3c746438eaa 0x23ea333c78b145e)) (q (w 0x1324316467588fe 0x51416d4677898e 0x1c3c2ee46af8296 0x14c235ac17b0d67) (w 0x29ac30046b783be 0x92c11c46d18632 0x17fa37dc1a30dc3 0x2402387c57d093a))) (q (q (w 0xc5c53347178c36 0x1ce6115808e8e3b 0xb5a39dc2f505ad 0x1d56193874d85f6) (w 0x1d6e0c989450bb9 0xbc631b86c905e1 0xea23aec61f0c1d 0x18dc364477186a2)) (q (w 0x39c16c477b85e6 0x1264301845b0622 0xa4e176829281cf 0x179a3bfc09501e1) (w 0x154c4a383c7878e 0xa3c09c86028f03 0x161432a41398636 0x77c19c82de851f)))))) (q (q (q (q (q (w 0x1e2e346819a8f0f 0xb7a3c7c3ed09d9 0xc04144479183be 0x1884196860e8f47) (w 0x11a4201852e8f5f 0xda426384e68f67 0x1eee2c086008f6f 0xa6a3f1c0370035)) (q (w 0x168c30747e781b6 0x134c2d386b68ff3 0x5d412e82848d6f 0x6440ec84ee8fff) (w 0x201e0ad819a8323 0x267242cc4d30a05 0xac40c0489f8cce 0x1f142ee48bf8512))) (q (q (w 0x48408247c584b2 0x2386092808c9197 0x1102091c1230695 0x23ae333803b007e) (w 0x296a47ac11f0205 0x29c41a9848108fe 0x23e649c86190bce 0x23f6095812105b5)) (q (w 0x23a22afc6670abd 0x199c03148e98cce 0x2406333893080c7 0x2562484c6671275) (w 0x199c53a491b8cce 0x1cfe333873e923b 0x1d0a1b1c66706c5 0x199c01f47438cce)))) (q (q (q (w 0xf6333803c807f 0xea03cc66700f1 0x199c03a403b8cce 0x24c633389a080eb) (w 0x15a203bc66700ed 0x199c4d145698cce 0x1fde33387f6926f 0x5ca49dc6671525)) (q (w 0x199c20f41738cce 0xc36333830c883f 0x18ca2dec5bd08d5 0x13a2333c5dd11ee) (w 0x227a49ec0250046 0x1c124a0c26b04da 0x1fac008800f0026 0x2516197860e8fd7))) (q (q (w 0x256630d894d8b5e 0x13f24b4c5531375 0x246a4b8c5070346 0x25ce2fb85f3060a) (w 0x1164099810d1509 0x105c1ca410d88c2 0xf740958062872b 0x262626f861892fb)) (q (w 0x18a10fc217043d 0x14d217ec2fd05fe 0x230c0aa42ff83c2 0x263e29d851c931b) (w 0xa124c8c301148d 0x265e27389958ba6 0xde2061c0c3085d 0x11fc4d8499d86be))))) (q (q (q (q (w 0x16dc28c84e29343 0x11ba4d1c40b06e2 0xd7c1be49a98202 0x26be2a489ae9363) (w 0x179a379c6f306f5 0x14fc27249b38aa6 0x26f647b84e6936f 0x16da4e1c3b908d1)) (q (w 0x18021f2c3e507de 0xfbe2bf83198632 0x17ca4e5c2690bb5 0xd8406349d38ab2) (w 0x277616a85da93ab 0x26d24f5c54d0c91 0xae406e49f388f2 0x5c01449ff854a))) (q (q (w 0x1ae635c82909407 0x162c30082211479 0x13240ab84e4940f 0xdc423f89ae82af) (w 0x26be12c829086e3 0x4da504c61b0d31 0x257c1c941378a92 0x784298439392b6)) (q (w 0x6060b181809417 0x2682508c92d1435 0x62449949a18986 0x59e0b381869267) (w 0x25e2509c2e70bd1 0xb9c3214a1b893a 0x287e00a80288c87 0x1fda517c3131505)))) (q (q (q (w 0x1f7c2e047f78022 0x4c00887428b83 0x1b52518c7df001e 0x1f7c008800f0026) (w 0x12e605384b89467 0x1df24eac3f913a9 0x9bc1ac477d845a 0xafe1a882be86b3)) (q (w 0xbfa42cc5a310b1 0x135c4e342ff89b6 0x25c62ce8970938f 0x263a4cfc403133d) (w 0x1e543e4498f898a 0x15b61af856c8f93 0xc2003c5fb000d 0x4740314a3f8bf6))) (q (q (w 0x150c1874a478fbe 0x1f2e28b87ca861f 0x28fa003c27b000d 0xec14d4a3f8362) (w 0x4400787eb007a 0x296e3ef84b114fa 0x8d43fbc7df0fed 0x298e0a381ac94bf)) (q (w 0x44009800f0e01 0x16ac3074a658fbe 0x29ce2d4860c94cf 0xcf45334a75895e) (w 0x1f5e3eb87f294f7 0x107a3f9c4c309c5 0x183253fc7df001e 0x298e3ef861114c6)))))))) (q (q (q (q (q (q (q (w 0x40a542c0a70205 0x2a2e23884690242 0x20f2546c3d10779 0x1f02547c83f04c2) (w 0xfac4d647c1898a 0x180c2ff8459044a 0x3c2548c92b0d02 0xdc425409d813a)) (q (w 0x2a66018883e9527 0x1b12469c76b11a5 0x167c30643f387e6 0x116409a877e8b3f) (w 0x101c2db46c588be 0x1dfe2c08848880f 0x1852542c1411509 0x36414d4a9f8b5e))) (q (q (w 0x641da81e49543 0xfe41b083ba954b 0x136c11781e2954f 0x11ba0f1c52f0a66) (w 0x27a451e4aa9890a 0x8d40c346058c0a 0x27a605080dc846b 0x225a555c1211509)) (q (w 0x14c244bc7df0026 0xbf2556c7df0abe 0x297c14d42fd8fbe 0x29f437f4aaf8c1e) (w 0x1f7c25884af0022 0x12c4257800e9563 0x1a82558c7df1562 0xa22350c7df0026)))) (q (q (q (w 0x1f7c18685f50416 0x61610481848417 0x18a104c4c5136d 0x26de3ef8489090a) (w 0x4c008803f0a01 0x14063ef87f7001e 0x5f448681fb0501 0xb5c0a188ca8fef)) (q (w 0x7ec17848cb85ba 0x157e3ef855e9567 0x18a474c7df11d1 0x1f7c0d640638fbe) (w 0x1163ef8044835b 0x24021c8c7df0721 0x1f7c48449018fbe 0x246e3ef891a9213))) (q (q (w 0x28824d2c7df1349 0x1f7c48e4a218fbe 0x1cfe3ef873e923b 0x4a53ec7df14f9) (w 0x1f7c00740138fbe 0x463ef8010801f 0x15a2498c7df1261 0x1f7c49b45698fbe)) (q (w 0x2a6e3ef8a9a926f 0x5ca49dc7df1275 0x1f7c20f41738fbe 0xc363ef830c883f) (w 0x25ca38bc7df0e2d 0x1f7c4be49738fbe 0x18044a789ac8fbf 0x26b6057843492fb))))) (q (q (q (q (w 0x18a55cc3a111cd 0x18a55dc3050606 0x183a561c2f905ee 0x15245284ac58b5e) (w 0x158e2b1830c958f 0x25fa564c6251275 0x1d0231ec5810c7a 0x2b2e1848741925a)) (q (w 0x17d42f9848f0619 0x242a186c9a50ac6 0xec403145638606 0x242e235846901f6) (w 0x10ac09383db00c5 0x17141074acd885e 0x161c14745c58b92 0x23c2ac81e4851f))) (q (q (w 0x23f416c822704ea 0xf7410380630242 0x80c09e82da959f 0xd2c09282b900c6) (w 0x2b3e1ee8625159e 0x1852568c229011d 0x29f42204ad3866e 0x16b42d78a7e95ab)) (q (w 0x2b6649c8a5095af 0x2b6e26b84d50075 0x140451884f30881 0x442d68a6c89e7) (w 0xfa0d4c1a909ae 0x2b761c6838f001e 0x29fa343c6870c99 0x29fa2cdc59b0b3a)))) (q (q (q (w 0x110256fc5a70b4a 0x4c37c4ae181b2 0xc8416c4ae3801e 0x2b9e1c6850295cb) (w 0x2ba606d832b0535 0x1f9a575ca5f09fd 0x2b9c01d47e7867e 0xa6c5508ad715b6)) (q (w 0x36c56b4aed8fce 0x2b5e1c6803e81b7 0x2b56009838915a9 0x2bbe21887690051) (w 0xcfc06d81ad087d 0x13ca0d6c6110c1a 0xa64281443f883e 0x10fc03c84d515aa))) (q (q (w 0xcfc30481a915ba 0x2b5c2204299867a 0xa6430a80db081e 0x185427c8aa081b7) (w 0x2b7214ccae104e6 0x2b8414c833d067e 0x36c0d64299802a 0x6a444f40db8532)) (q (w 0x36c25885af14fa 0x107c1b18a30835b 0x6b4307833d0352 0x6a606d84af0962) (w 0x9cc007833d155d 0x12bc25881a901b2 0x6ac55041a981b6 0x271a0d6c273001e)))))) (q (q (q (q (q (w 0x6ac14d8aed086e 0x9c456b85028533 0x6b40d582990bb2 0x28c20d6c4b1095e) (w 0x181c0d68a5b0bb2 0x12c425781a90c16 0x9c444f40db81b6 0x8cc0c341a984e6)) (q (w 0x8ce07588dc835b 0x11ba139c5a30c29 0x1e8a14cc5bd1446 0xa8c046433f84d2) (w 0x132c3eb43638696 0x107e0088ae2881f 0x10de51e89290bb9 0x51e0a3814105bd))) (q (q (w 0x10fe03183b11261 0x20b2220c9a708d1 0xbac45744f98612 0x11a2303c8b5117a) (w 0xbec2fc4609894a 0x1f5e26b85da8f47 0x18241fc84670871 0x9d42ed48dd8b7a)) (q (w 0x12f625e88ac9253 0x24a24dec9bd0bb9 0x1f0445c492989ae 0x18cc4574a5b915a) (w 0x261612d89848c67 0x10ba319c6331169 0x21c2550c103023a 0xc44394aaf8062)))) (q (q (q (w 0x47608e810295ab 0x11b2570c03710dd 0x22ea236c14b0286 0x24ac3a786030bba) (w 0x1e6a389c70d0e26 0x269c236805f002a 0x14c23cdc01906fa 0x42571c237045e)) (q (w 0x2bce0a58af18646 0x1ee4457853b1169 0x269c579846895eb 0x423cdc79b11ba) (w 0x5b2579c3390676 0x2a8414c416d83ba 0x1e6e03d879b002a 0x1e6e3cd84db15c5))) (q (q (w 0x11aa550c2ad0f3d 0x4257bc14b0286 0x1e6e46e8af70f36 0x22b430189770411) (w 0xf541bc4af99176 0x2bdc5784afb8b9e 0x11a3cdc79b11ba 0xf542e748dd86b6)) (q (w 0xdfc00b874495e3 0x1f3c45e4afd808e 0x21f4224888a95ff 0x2c0622288908893) (w 0x176a581c0371165 0x28c08e4b0586be 0x269c57e846e823b 0x23d42fc4afd80f6))))) (q (q (q (q (w 0x22dc2628370960f 0x224c4588885117a 0x2c26018886886e3 0x4c007874506f9) (w 0x2c2e4d3846e8e8b 0x11b458586090e89 0x296a304cafd134e 0x180c3b689570bba)) (q (w 0x224a4abc71315fe 0x2c1403b47858f0a 0x1e6c237810105a2 0x1082304c609134e) (w 0x4c02344218326 0x269c2368441094a 0x40444f44418c12 0x4a52dc46f0c13))) (q (q (w 0x4742174afd894a 0x110414c81431617 0x2461ea80908883 0x16064578581114d) (w 0x2c3643786431095 0x2c3e009800f113d 0x1dfc4234b11894a 0x288c1ae80788eff)) (q (w 0x176c1af889e9627 0x1e6c14c810105a2 0xdb442844418882 0x3c1fd89a886db) (w 0x23c45898468962b 0x8dc0ea81e29627 0x269c3a2846e83ab 0x26c403081e28e8b)))) (q (q (q (w 0x1d14234899f0806 0x78e4d3846d03aa 0x2292236c71309cd 0x1c4e45d88b91606) (w 0x110411b898d03a9 0x2636585846a8e8b 0x1d143cd8af71621 0x11040f18af7131a)) (q (w 0xb4c23741e38f36 0x23c447547458a66 0x78c220879b1386 0x8dc0af8744933f) (w 0x227a4d8c1e30882 0x1d1420189c38026 0x1e6c57b8b1502be 0x78c4cf89b10882))) (q (q (w 0x110617e828883c7 0x11c409081430205 0x78c1ec837e8207 0x50c51184708243) (w 0xf641bc474580fa 0xd74081479b83c6 0x40e0f1879b002e 0x18a4128499f894e)) (q (w 0x166c4ce85029363 0x11b22cdc13f087a 0x9441a185c502de 0xde40098237045e) (w 0x166c5138091136e 0xf640a584a50b82 0x78c0908103092a 0x9461b38311133e))))))) (q (q (q (q (q (q (w 0x1c44495860315fd 0x181c2f3875f0eb2 0xc441b3825115ea 0x78c090848708e6) (w 0x9460818495133e 0x8dc04889b1136d 0x484128843d14fe 0x52c0f183d9027e)) (q (w 0x1442090c103094a 0x26742818343856e 0x29fc11b8121027e 0x4fc25285c1087a) (w 0x40c0a581e307b2 0x4fc21c410384a2 0x9460f1812187b2 0x12940ea8a7f0879))) (q (q (w 0x4fc128814b08c6 0x40e08181e307b2 0xa220eac4030025 0x420f1c1290256) (w 0x11344414251894a 0x1446227881688db 0x10e2220c2690881 0x44588459b894e)) (q (w 0x171621c84a50b83 0x181e13b8275113d 0x52c3a2499f8bb6 0x26c60ed85348e8b) (w 0xb4c238814b03a9 0xd7429a8ae31186 0xc8c2e241d586be 0x1e6c0ea874506b6)))) (q (q (q (w 0x93c2e741038206 0x93e0bd884e83ab 0x57c1bc83d908d1 0x217453c87bc85a7) (w 0xc4c3e0886c8e8b 0xc4c43147458e8a 0x1134433479b90e6 0x2b8e01888710f83)) (q (w 0x2bde4108447111d 0x11bc02f8a850879 0xb6016837d134e 0x1e6c3a4895b0e89) (w 0x1ef23a2c9570bba 0x218429f87b512ee 0x255e43888ad1172 0x215a4bbc1450239))) (q (q (w 0xf5c54749a78626 0x11a44bb846e87af 0x36426d803a951f 0x10ba57fc43d0bb6) (w 0x28444f4b03951e 0xb12588c43d1617 0xab44704b1785ce 0xff451148e18696)) (q (w 0x2c6e01b885e9633 0x2c6630a8b1908d1 0x23ee43788fb1095 0x107a58ec4511045) (w 0x299451980110fc6 0x8b428147e3801e 0x14bc118853494cb 0xe7e1cf85dc963f))))) (q (q (q (q (w 0x271e51889c70e85 0x4f2343c68702fd 0x48a590c34b056a 0x8740e74123824e) (w 0x3ca161c2c50586 0x12ac5114b238266 0x83a592c46b08de 0xedc3d94247848e)) (q (w 0x306060842e8f67 0x21ba0e0c1c10695 0x29c01d4b2793b6 0x21bc003884a814f) (w 0x1f64593886c9653 0x21b629e85b88fb3 0x31a593c3ff018d 0x10062cd8a010802))) (q (q (w 0x28de1518a370d2d 0x32614482b30191 0x57c1bc83d91605 0x47603e811c8513) (w 0x2a3e54782991446 0x1f8a016c8dd0059 0x1d603b807900ea 0x10fa016c2890059)) (q (w 0x5b400842898b2a 0x1f8e50388e682db 0x222a46ec9c50f95 0x30c3cf447f88fe) (w 0x257437c49c5808e 0x1bd422786ea9607 0xa7c25c843c8dd7 0xb4c55484a5018e)))) (q (q (q (w 0x30c4e2815f06f2 0x1f5c37540c7808e 0x10bc06180bf018e 0x30e016804704d2) (w 0x26dc17e8a4f0881 0x11c06183d90852 0x30e016810304d2 0x147a063c1e105bd)) (q (w 0x93c41c42fd8c96 0x6fe0df8238849f 0x6c37b82eb0df1 0x5b40d3801085d7) (w 0x5b6252827509ae 0xbaa220c4a71631 0xbae1b38b13092a 0x1bae1ff84030a05))) (q (q (w 0x404220892905d5 0xbae01681030532 0x204262817b1379 0xd9c37f86ef0dee) (w 0x1f5e29f824e8883 0xde4030802b02d9 0x30c28389a90882 0xbac169815f004e)) (q (w 0x168c500402b805a 0x9dc2ed416d8206 0xac269802d113e 0x110607f82de85d7) (w 0xbac13a81e10022 0x40c01587230d6e 0x3ec031402b805a 0xbae234846b079e)))))) (q (q (q (q (q (w 0x1c8e01684a71625 0x1bdc3918ab50df1 0x2a744d486ff0daa 0xac0168b13092a) (w 0x22b446e88b88e47 0x2716015850c937b 0x8e2527c02b0a25 0x16840ee819f049a)) (q (w 0x293c0af88d50022 0x40c59280ff138a 0x94246ac723005a 0xb5a128c2d703ba) (w 0x40c17581d705ee 0xbae016872304ea 0x2aa645888dd1179 0x67c11c856f12b9))) (q (q (w 0x2aa44de84a50022 0xd9c17082cd04a6 0x125401587230206 0xbac54e846f004e) (w 0x271452788d5005a 0x1c8c13a810304a2 0xb41758a9d004e 0x67c3d1802c833f)) (q (w 0x5560aa8468833f 0x9dc08087871629 0x9d40634239895a 0x11bc1668534818f) (w 0xbae13a8a4884a3 0xa2421f8993083d 0x195453886488513 0xbc0988a070272)))) (q (q (q (w 0x9642618039003a 0x7425386f8803b 0xa242ec829b0e0a 0x24ac46d84e30aaa) (w 0x1d1c4ad893911e6 0x130c2ee87490e9e 0x1b5437a870100f2 0x1bbc01e803b00ee)) (q (w 0x26a401385f90dfe 0x17c03083bf079e 0x40c1b382eb06f2 0x67c015802d0186) (w 0x31a00ec155092a 0x2c0a017c2ff08ce 0xb34299856f0b2a 0xf3c4d4846f0dfe))) (q (q (w 0xbc24a801d06f2 0x40c016819f02aa 0x2bea00ec02b0a1a 0x64c31481b50476) (w 0x17642b7829b0e0a 0x40c37c82890bfe 0x9c1bc806100be 0xec01e82d3092a)) (q (w 0x1c34495807900ee 0x5ec49187150c82 0x1b541b380c30dde 0x26a428580810a0a) (w 0xae00e802d02be 0xac30e85950c1d 0x40c01682eb003a 0xf64ee85348073))))) (q (q (q (q (w 0x26a4237807509a6 0x40c01682eb02be 0xb5429a40398072 0xb5c296875c8103) (w 0x57c237803d0bb2 0x40c016801d0072 0x165401540398bf2 0x57c23782cd0a66)) (q (w 0x1d2015c039005a 0x57c4d4825109a6 0xf6081802d005e 0x130c2a4866909c5) (w 0x8e436a801b0e02 0xb841b3803d02da 0xb4017802b0072 0xf3c52d402b8206))) (q (q (w 0xac182830300c6 0xe40168103005e 0xac0af84688057 0xbe52588328057) (w 0x11c15c8029085d 0x2a7423780fb1352 0xac01680c3003a 0x2c7c009401d85a6)) (q (w 0x18a015c0270f66 0xe60e9823115e2 0xf61fb84030b9d 0x1294009824d1641) (w 0x1122023c5130206 0x2b0c1bb8b0111ba 0xd9c02382e1137a 0x11bc013835f0056)))) (q (q (q (w 0x1baa023c01d06ba 0x7f416b826f02ce 0x83a01ec013007a 0xd7c01e82490072) (w 0x4c0c386ea80eb 0x8a428140c38032 0x2854061859d0b9e 0xd6c03a806307aa)) (q (w 0x1d600c818306be 0x18c10280910b9d 0x1d425280130b3a 0x11bc07d85070206) (w 0x11c00e835d004e 0x1d41ea81d480eb 0x9c25280130b3a 0x1d6023801d06ba))) (q (q (w 0xf600c803d03c9 0xb5c01e82270071 0x1d413482f506be 0x9c08180470a0e) (w 0xd7c015846f01f6 0x2bf201cc01d06ba 0x6fc107403d83a6 0x1f2c224404783a6)) (q (w 0x25743a4895b0b02 0x14fc4d040758bba 0x22e44568881114a 0x1d624a8a5900ea) (w 0x11c03183770f0a 0xd9c28984a50026 0x11e2e485c30206 0x2962048c03d00c5)))))))))) (q (q (w 0x1d428940c3888a 0xb845548ac306ee 0x11e07d804706ce 0x60c031803d041d) (w 0x1f5c273403d8032 0x256c22484c50f7a 0x17fa03ac5dd0e92 0xbbc4958649051e)) (q (w 0x2794386831b05da 0x964262820915f2 0x223c41b886102f6 0x213445c88ad1102) (w 0x1d43d087d3100a 0xefc1bb8785142a 0x12541af8367007a 0x7b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,92367500042293),(6,15089733908562725355524),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,8707912662465063198914),(19,120960977551519),(20,810733705035423890),(21,71335294344912241560207555),(22,120409745277114),(23,115461049606098145554186280),(24,139650057699387),(25,17046683769),(26,17047683198),(27,69827377897575),(28,348491019439542551576262430789097016041659),(29,106663500767378),(30,12756615667408119788453665572624822165963894408704062372692124),(31,109414427410578),(33,145140366901257),(34,1245321),(35,12907278372015978611448584110197637967757167555999930686619803),(43,15089778950057228369924),(44,16644735096),(45,563016477834649641),(49,13691617436),(56,14942214005766452543494),(57,99740549559793661095010370),(59,106664373272722),(60,113812473921682),(64,71335294344902343807885467),(66,1297054836638056472),(69,1071984270166769859),(70,88521290514584),(71,1080961229026328744),(72,552187453737053390368972980380),(76,1270064574820999191),(78,10404224894390134603803),(83,106663500800151),(84,91889283267630803605291016),(91,1657386792661917765),(93,10182981046451145187346),(96,120960574529689),(97,14228463737),(99,1058450378587398298),(100,616558219569349973360910762130),(102,12765570287405265018909),(103,1387141124380139545),(104,1252017190694215698),(109,140203236188214),(110,819742003801809042),(112,98966449619093),(114,1720444884228071486),(115,7748737179928536990979777603788882),(118,162731278016529),(129,1062977619862528191),(134,3858156880637391879129872562009310750438457350),(140,124522753891449939326877716),(142,113811936993429),(144,14899978437),(145,1153025970023932053),(152,4685936919366223913033),(155,2535581006037317224051904484605958),(156,14094708658021262049311),(157,208915598319661),(158,10805797016),(159,13691838661),(163,842270998262964375),(168,1369155862660481064),(169,1342104578082299938),(171,195720317820963),(175,1663173),(176,126034132481866612198375459),(181,11946778787),(185,1153060608599883932),(191,10773132750418941878306),(192,94569476980901),(193,98967322140834),(194,103915929772194),(195,819750800968704162),(199,116560447348790),(200,108209781791925588034134052),(204,10846928735012546469922),(205,10847144907794660253730),(206,10847144912193109418018),(212,13020618931),(214,860287595661549730),(215,1035923583082487970),(224,9445782408918690242720),(236,1333126515751460900),(241,995395035397914781),(244,819753549076562071),(245,1342130966160039973),(247,14765695179),(256,855786745484386458),(260,195721459228708),(261,77380587426671405947003028),(265,126457663250629),(269,1342104577746755623),(271,1720444884227596335),(281,15121510078609214046209153087049875460),(282,1076460377775333538),(286,1720444884227678255),(288,1369121227842879528),(289,1369155862660497452),(290,1085496718316355754),(291,8707709975739732672676),(295,1135006073419169829),(298,139104932954299),(306,202317723713553),(313,1148547113099706558),(316,8338766090915047293074),(323,1085496718383702214),(327,117572721930475793989894150),(329,1711436585461260333),(330,486442641329258546),(331,15772041379),(332,1053963273782206618),(351,1459212463790161989),(353,6369414459848786694579663816376346),(361,122060489138370),(372,208915598368797),(373,1058450378654703779),(376,188185324230183448801647394820),(382,15385080012813586153514),(388,1603343596931948585),(389,1896077572711030825),(390,1153060609002741941),(391,195720250826797),(394,14056842373115293614154),(396,1720444884026318895),(415,1139513522209980564),(416,140204713124081),(417,136905305694438),(428,1148521271623344298),(433,77378263064861623882858652),(438,9372026982009962094644),(440,9372081028507650130046),(442,11953868503918762827842),(444,13691822274),(445,12396716465226540220488),(446,116561924366530),(447,14228750533),(450,202318529044497),(451,1468216364308684866),(456,1148549312122773662),(457,1878060422268362788),(458,14647124667723489001476),(459,1765437995051483176),(463,544968543817842708),(465,107603733083701110133915684),(480,16107044889),(483,1711436585125912645),(491,102266796671027),(498,1657386792527847503),(499,210015244394575),(503,1720444884227645487),(504,12080586804),(505,1712331),(506,14027423943),(512,1148544363515101374),(515,1657386792662171727),(518,1085495069048692899),(519,4169446102448839639090),(521,126458804084886),(522,8892389116999288766630),(525,14757800629119163580434),(528,13208377722364716572713),(529,1896074820777844772),(530,136355146301539),(531,1715904446934171668),(539,66527836299302),(544,8080529691030267969695),(554,136905304703000),(566,16912449657),(575,1053958869426716765),(602,1468216364308684869),(604,100065961246871),(606,9150639029325103300719),(616,111232391533909935412068392),(624,500914421684394344904658361086213282119684),(633,71939609662744868360011926),(636,107602220121856116385284149),(640,8781695141206715383966),(648,116558433779785),(652,3023205),(653,586854307718535750471763902618),(657,7343049350197241128486661276581930),(674,13171470721219056558121),(675,517250301749835605489713145393023891324932),(679,170980635459634),(687,139104127639708),(689,9335110951675620638893),(691,138554573168874),(692,71939757254703061325463715),(694,76171182144862936817508547),(704,9298212981914779746415),(717,17114554566),(719,1153061708514443471),(729,16912679036),(734,120960977592474),(736,1004423127252713630),(738,120409812222110),(747,231453774987314),(766,140204444467387),(770,4685968447312394436646),(771,13020651699),(772,986394983572717723),(780,229254751731762),(790,14351864145614343290884),(791,230905831325756),(792,14499438098204019703812),(793,13135216819544397938756),(794,14647012050793696116740),(795,14794631044877875544068),(796,15089787958356128956422),(797,4612194985665668808784),(798,572015983461122086),(799,2433145),(800,3547433),(801,4612172439626294116372),(804,14315015698961427202052),(805,3416427),(806,14610163604140780027908),(807,14794640053176776130566),(808,14942204997467551956996),(809,130869614444426742494085140),(810,14351918195407746891782),(811,3449141),(812,14610172612439680614406),(813,124825206662251983023669283),(814,130869835760325128897200163),(815,1711436585461309493),(816,3252501),(819,66528037658692),(821,3186971),(822,3219739),(825,127243058301481241373081635),(826,1711436583582261301),(827,1751954682080706564),(828,14295400541),(829,3318049),(830,15052948534298516406290),(831,233103042428978),(832,3383643),(833,3416379),(834,3219749),(835,1541591888941272553707278082113540),(836,3186983),(838,3252519),(842,3449129),(843,140754602934455),(844,140754468700341),(845,3186987),(846,3219755),(848,9150512897751291936888),(854,119860995530845),(855,1004406083547381919),(856,3481963),(857,66527702040612),(858,544994935116832809),(859,1062978720179380399),(860,16624574878776999966588936),(862,3449143),(863,1950092727203282982),(864,3383611),(865,3416411),(866,7018411948854286449054533474811925),(870,3187007),(872,14094708658021262049327),(875,3318091),(877,3219781),(878,3252549),(880,8781505959233624285350),(881,3252551),(883,3187019),(889,14462751801482010001480),(891,1053948976305422442),(893,8781690615065019236521),(900,3514721),(901,140204712902839),(903,210015244656719),(904,3449189),(905,9372081032906099441784),(907,140204712902855),(909,72241988714110318246510746),(910,210015244214303),(912,3383659),(915,1153060609002922172),(917,3187055),(919,1071985919098699949),(924,1080995314088116392),(925,855786745685754026),(926,29621708071789027054092296),(927,139103053717676),(928,1607853790407860265),(929,8781690634857503539346),(930,42208100647480187694647301407154880580),(933,68727597834332),(934,1139515171880190122),(938,1148557005751206058),(939,563012079788138537),(941,4464607518428148195369),(947,572019282264440905),(948,14295793821),(952,12175256455500821782597),(953,1135026967160651972),(954,1769969080590188548),(955,14228602938),(956,486442641329111076),(957,307032101584110996091390001156),(958,102266125508775),(959,8634112153374935605300),(960,14021128846211247677481),(963,9408897926320587399322),(964,4686035994707587719221),(965,14647174186978827886626),(967,13208364209366475989071),(968,8670825501388973662362),(969,14228324436),(971,16913473660),(973,9297996782744386895935),(975,2031768),(977,139104060407995),(979,15772180658),(981,1801489334609272867),(982,15772065955),(983,140203907727543),(984,17046896766),(986,1720444882952609847),(987,195717969240100),(988,131957099831405),(989,1720444883825385534),(990,195720318378052),(992,12483239994),(994,544968543952085028),(995,208915598368813),(996,569483248557709473859642834972),(997,1603407919570575428),(999,13135225823437870047300),(1000,1004404981955256466),(1002,109411956125732189210689610),(1004,115461271264297046370148446),(1005,1144042956669296749),(1007,130306960498860),(1009,4259929638372363518329334689455885696635027460),(1011,1148518522240155807),(1013,927841590474686518),(1015,139102919499924),(1017,195720318345284),(1019,13135468945794836873261),(1020,1153061708111863998),(1021,2515296122368746694291070814126084),(1022,1703910586891928834940339568640004),(1023,169328347734036),(1027,10847144907794861588519),(1029,1396185707433091094),(1065,140754602934431),(1068,1148547113099509926),(1078,13577366650333441122352),(1099,7600842277073078861864),(1100,1032474335145509418911721095203),(1103,13020446866),(1119,75262569062031781549850772),(1120,13289054361),(1121,1071986469458452675),(1122,3121509),(1123,9445737372922416595103),(1124,14462598659850004201478),(1125,66801195160903945496641682),(1126,1582191371073917402547305542893572),(1127,2089281327771555914135819929124868),(1128,8338914723447854104771),(1129,1873567271356948535),(1131,1148547112361484495),(1132,2761035),(1133,3383607),(1135,1062978719374139562),(1136,77379406772004142244561054),(1137,188181697009966716149051817988),(1138,14499483139698522718212),(1139,1582216129875072045039775274549252),(1140,8781708649255677542556),(1141,122058811130002),(1142,208915598762044),(1143,15772475570),(1144,999920078253678739),(1145,3481959),(1146,851282594758877330),(1147,3088741),(1148,567611759402302391572713949965457681416196),(1149,114856808138313647308800092),(1150,995399983804268701),(1151,1630371791967707210),(1152,16980213949),(1153,1630365194897940522),(1154,563012082405703716),(1155,2711877),(1156,16980517077),(1157,8670969634721742938284),(1158,195720318345252),(1159,1603335349118509092),(1160,3383655),(1161,1387177408666705956),(1162,140204713017525),(1163,195718640336932),(1164,1228871),(1165,139104396091548),(1166,132507057873052),(1167,140204713017564),(1168,16710303751),(1169,195719982514212),(1170,13208364209366475857993),(1171,208915598630972),(1172,15503679651),(1173,3383679),(1174,2924853),(1175,544964695325704212),(1176,8892402629447102578844),(1177,1044962122310475815),(1178,210015244476478),(1179,72846562340430663319314588),(1180,3416445),(1181,140754468823253),(1182,23891640325),(1183,1058467972921286810),(1184,13020602547),(1185,3481897),(1186,140754603065519),(1187,1603340845535633449),(1188,945882304302586260768028016670),(1189,1603350194404778020),(1190,140754603008175),(1191,210015244378174),(1192,3121273),(1193,66527366266918),(1194,3137657),(1195,5111781309108729951427243186831428),(1196,140204712976559),(1197,3416421),(1198,69827109437534),(1199,3416373),(1200,140754200436967),(1201,1564831),(1202,1153061707843354831),(1203,140754603008207),(1204,1603350193397932105),(1205,196819494158374),(1206,196819964190790),(1207,15168102581),(1208,1085494518957334697),(1209,1153060609002799291),(1210,4612100382582012002340),(1211,122608030015637),(1212,1720444883556876367),(1213,1387138925356941332),(1214,63473212942080005790860637184259653638),(1215,1612358492768493606),(1216,23892639749),(1217,71939794188723605458084010),(1218,11585118262331840045082),(1219,193137688850243785514731831302),(1220,1878060973500547109),(1221,3407993),(1222,8191345281055881379998),(1223,1630365194897940554),(1224,1139515171880214698),(1226,1387163114612752404),(1227,13135468926553383272468),(1228,140754468700317),(1229,14093884491596093153335),(1230,15235383493),(1231,15168192699),(1233,4169459615997574684745),(1234,1153060609002741948),(1235,7822239212209657339963),(1237,470968576149796767899684002923542193684484),(1238,120960574849045),(1239,1396146124611698710),(1240,8707921672961711890605),(1241,208915598639181),(1242,208915598762076),(1243,121510733455532),(1244,1396149973036736534),(1245,1603340847549096009),(1247,1657386792527667248),(1248,1657386792662171721),(1249,927837191622869138),(1251,589329282504779927391449628818),(1252,136903828127768),(1253,15168135349),(1254,210563725279268),(1255,1053968769662468258),(1256,70730351788226115544768659),(1257,1153060609002922204),(1258,15436701895),(1259,1657393389933281360),(1260,1139532766214004938),(1261,1720444884228071518),(1263,128658297348243),(1264,227055728476210),(1265,1612349146650828835),(1267,3449191),(1268,819742003801809045),(1269,117269973957713831009583108),(1270,11363577184513824161817),(1271,68727597662268),(1272,1603340847884443689),(1273,208915598762075),(1274,202317723713613),(1275,68727597793372),(1276,209465488818270),(1277,4686036005156035477596),(1278,210564866080828),(1279,136899802095762),(1280,140203706245310),(1281,878300893853974677),(1282,3481969),(1283,1720571878760570927),(1284,140204712886453),(1285,8781713157805590405283),(1286,103912238424156),(1287,16712081639),(1288,1607818056279957540),(1289,1711436585125765173),(1290,15168135351),(1291,1153061708111864030),(1292,1148557009912447198),(1293,210015244574799),(1294,140203706269883),(1295,810737553594581141),(1296,1139543212782231701),(1297,128656686538949),(1298,3984960623671788322857),(1299,15705358435),(1300,140754602614943),(1301,140754468700347),(1302,17181958303),(1303,1396185707433091110),(1304,8781690634858308944030),(1305,1035941175671111782),(1306,131957302050973),(1307,1153061704621629596),(1308,881511234947454604767563907076),(1309,4612194985665668710460),(1310,196819964190758),(1311,98964569808937),(1312,8670987641972017627331),(1313,116558434082900),(1314,68727597834331),(1315,112161730027669),(1317,1720444883825385566),(1318,1720444883825385563),(1320,208915598770267),(1321,10920801280799883427865),(1322,1387190602873348146),(1323,8670825501939333480623),(1324,14228463700),(1325,8117553791814291906722),(1326,13208364209366475890755),(1327,131405465313438),(1328,14228070484),(1329,1153061707239186583),(1330,8781690634857772081323),(1331,1153061708111528111),(1332,210015244181535),(1333,1396176911071592495),(1334,1071983720075485350),(1335,1711436584051974173),(1336,208915598319645),(1337,1153061708111790287),(1338,140754603040975),(1339,11275280424),(1340,1053942376752324662),(1341,1153061708111470767),(1342,140202699415726),(1343,113261375897751),(1344,117111075815572),(1345,1396149973305188390),(1346,102265051635863),(1347,229255087276082),(1348,188180185373013794954013704196),(1349,8191340768108593004690),(1350,1053963822665654466),(1351,8634067138823836876949),(1352,4605276765550311644441555680910001317462802438),(1353,8855247873140889280564),(1354,16912449656),(1355,12175328514744127152194),(1356,1144016572014460980),(1357,1153060607526346938),(1358,128657827389637),(1359,1148544913472209071),(1360,2031797),(1361,9445872512798752178282),(1362,7637866384454172639403),(1363,119860459299015),(1365,121508518387863),(1366,9335124487216131555484),(1367,9372062984418702459000),(1368,1148554259388022904),(1369,269893900405549592242462785540),(1371,1878054926790713394),(1372,145655974592827369775372087065332959723524),(1373,139101912670395),(1374,139648178307145),(1375,17047691390),(1376,17046683768),(1377,13691756731),(1378,1153061707843092655),(1379,208915598811227),(1380,139104932946133),(1381,4612194984013112713257),(1382,1067474072261599404),(1383,626472924255425520687281299624),(1384,1080961228892078247),(1385,1148548761762881719),(1386,9372080998817211940988),(1387,127006948999314),(1388,229256563884123),(1389,127008827957394),(1390,1040440927007817886),(1391,1076489519061254295),(1392,8855274894738653503546),(1393,1144050657277673640),(1394,846779546565230746),(1395,1071983720075387046),(1396,100617260679327),(1397,72241878051680066983215262),(1398,77077544251979210161438882),(1399,959374484850278546),(1401,1148531167496462499),(1402,138554573144173),(1403,136353670168696),(1407,1058454777103835314),(1410,13222043826),(1411,76473265944722269415891090),(1412,9371900854832117121108),(1413,106663500767381),(1414,594267440548985490276962680852),(1415,113261375930526),(1416,108864671596693),(1417,70730351792736861527957666),(1419,94905288791508336031121434),(1421,8855256880340144021558),(1422,138548666663033),(1423,1062978719843958959),(1424,9445588753034396377243),(1425,10404369016175146000402),(1427,126458804101314),(1428,8855274923878597517424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2337424,get4 s2337424 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2337424 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2440308a6503c9 0x40c01e826905ae 0x3ec1af835b0032 0x11c28385c90b86) (w 0x11bc1658b04807b 0x11bc01c803d06ba 0xd741af802b004e 0x74c1234039803a)) (q (w 0x18ac590403d85ee 0x4c08185150496 0xb2c2ed4047894a 0xe41af804700eb) (w 0x741ae846f004e 0x5ec4164039894e 0x1d42fc40479086 0xd74237803906be))) (q (q (w 0x1d144ab4039803a 0x144c1508075806a 0x1d1414e8ae28123 0x1d044264155806a) (w 0x255c29f829d0f7a 0x21c445c88ad106e 0x244283803502aa 0xd7c0158367092a)) (q (w 0xae00e803906ba 0x140a048c62b0381 0x18ac1a5873915a2 0xd7c1ad80910a1e) (w 0x1f4408d805d11ea 0x9c081802b002e 0x741ae846f0072 0x1114530402b894e)))) (q (q (q (w 0x11bc0138b068123 0xd7400b80390056 0x741ae8469003a 0xe626288ae8057) (w 0x46e00b89ff0879 0x741ae802706b6 0x12a4009401d8056 0x75c16f402b894a)) (q (w 0x9dc44f415584ea 0x11944db81550402 0x40c01683d906fa 0x2c7c015402d803a) (w 0xb41af801d08c6 0x5b656182da82cf 0xf64016802b03a6 0x40c00e8465136e))) (q (q (w 0x10f406b879e8057 0x25bc03a410384f2 0x12541b3859b0206 0xd7c1ad8019002e) (w 0x74243802d02ce 0x741ec837f0056 0xb62ef834a8057 0xf6409f811b06f1)) (q (w 0xae00e802b0952 0x48203ac44d10f9 0x215a00ec01d0056 0x11c2015c82d0326) (w 0x196a081c01301fe 0x46e0b8825d031a 0x17aa090c201136d 0x3c350416785da))))) (q (q (q (q (w 0x67e255859e82e3 0x2b920dfc9b708d5 0x80c16b41c184de 0x2b0c0e041d385ee) (w 0xb9c12d82c083ab 0x816358876e83af 0x23e2107c17b0411 0x1b7c1ba422984fa)) (q (w 0xfb41aa83868473 0x91e1f487708477 0x26ca0c0c1ff0301 0xf1c3f941ff8902) (w 0x92649c895b0aa6 0x180410b82210369 0x1bc41bd41d983b2 0x92e1f184ec842f))) (q (q (w 0x204a126c00f112d 0x114440d425188a2 0xa264db890a84f3 0xb3626d82750ad1) (w 0x12fa17ac4870855 0x231409d412f825e 0x5d416142f7861e 0x139c1e4855685ff)) (q (w 0xc6e390870c860b 0x288408f82990865 0x26944e985f31236 0x8bc16c437d890e) (w 0xdfe0a588c6845f 0x10b21dfc27505b9 0x25c05d43c788e6 0xf3e228881e8177)))) (q (q (q (w 0x8a649c82290bd1 0x25fa1eac72f0511 0x40403c43e393ce 0xfde2228a4287db) (w 0x15ec51e82150b71 0x1da20fc8f3140a 0x48203bc339059a 0x16844a2412188ca)) (q (w 0x10fe2d0860e885b 0x11c21eac3b707a9 0xcbc309444987a2 0x50c30a44638b42) (w 0x14361db872e88cf 0x16c2287c4cb0fa9 0x5c2289c07d00f6 0x11c20b8c32f0662))) (q (q (w 0x2142296c4691556 0x275429645698efe 0x269c43445958872 0x167600b80dc8b37) (w 0x1a5a2cac5950875 0x2b8443a45a18c3e 0x22d42bb88bc8b87 0x173e59488b68b93)) (q (w 0x20b22efc4b90875 0x19a6421888d0eae 0x268a34bc6230bc1 0xf4c2b546a18a76) (w 0x1bae10687de8dab 0x2a92377c3c30ee1 0xf0c12346f180fe 0x118e3108462848f)))))) (q (q (q (q (q (w 0x2b3237ac4db126d 0x96c58b46f9841a 0x46e267811a8dff 0x30203bc5ab00ed) (w 0x96c32144cf8912 0x10a62148a8e8c87 0x146a13dc27b147d 0x184105451b84d2)) (q (w 0x17c62f88ace8417 0x28da279ca7f09e5 0x24f451c43498692 0x138613284e08e03) (w 0x95237cc6eb0df1 0x161c2a345f18be2 0x8a601182288a8f 0x161e2a6817d1219))) (q (q (w 0x10fa33fc6b10cfd 0x299a21fc32f0c3a 0x170c439461d865e 0x1c1658d88628b87) (w 0x17fc188856f0599 0xee429b47238c06 0x77c03b84d90e73 0xee408140778b56)) (q (w 0x9dc08087868e83 0x5dc0de407780ee 0x5de32286490086 0x11ba322c20103c9) (w 0x109c2f54745876e 0x12e625c8470884f 0x170625284a90b81 0x1d762388a8d08d5)))) (q (q (q (w 0x1dc6433844f1025 0x10e421d89d50971 0x144622185108973 0x144443b84471029) (w 0xa5e13a82968a23 0xb723bfc53f1091 0x17c4515422f845e 0x200447345f18c4a)) (q (w 0x213a3c2c7990f9a 0x1e1e42388511526 0x16523ccc2b90a21 0x1f43a047b38bfa) (w 0x1c1442d47cd80f6 0x170c435470590ca 0x1f46265851e8b87 0x1f561fe83f909f5))) (q (q (w 0x1f5e27f8a5f09f5 0x69c0b284410a01 0x2bac4e341a789fa 0x140656b84388883) (w 0x1f7e26a84d711d5 0x28aa400c38f0871 0xe2c46848138c4a 0x1f5c1b0803e902b)) (q (w 0x207e234846b01fe 0x81628e82050c01 0xd92224c44913a1 0x112447848678716) (w 0x15cc43e41018202 0x1574298444990fe 0x8c427e455d83b6 0x191416f44fd845a))))) (q (q (q (q (w 0xffc20184fa8c8b 0x231e4fe85fe912f 0x13ea468c40d0021 0x2a7a1c5c5ad0716) (w 0x131435043398672 0x2bcc2d781a68d43 0x69e26b82750022 0x1f5a26bc5a70a6d)) (q (w 0x214a2d7c7d506c2 0x13723eac61f095a 0x171226ec0130022 0x4c007803f807e) (w 0x67c21f85c58022 0x1afa0cfc7d50c3e 0x183c0c9871f0622 0x1fac00d86f70842))) (q (q (w 0x9340098a330b62 0xc2428c85b68037 0x129c308424d8816 0x187c00d8421865e) (w 0x176c12b819f0faa 0x129c2d0401b856e 0x6c30e89c2887f 0x6e3ea861f087e)) (q (w 0x1e41d985fd1515 0x6e3ea801b0956 0x187400784ab127d 0x10c42b3801c80f3) (w 0x2940cf83b38bc2 0x2ac03c82771536 0x187c3ea801b0bb6 0x442558a728037)))) (q (q (q (w 0x48c01440798c3a 0xcbc307822b0766 0x9ac00a819f0572 0x1e42ed82751536) (w 0xa630f87d50036 0x1e630683fd1515 0x9d401480110956 0x187c2ed801b002a)) (q (w 0x187401f401b8faa 0x1f5430f84db09b2 0x108426e40298036 0xa400d87d50c3e) (w 0x12ac2fe80788053 0xa63ea861f0052 0x187c007861d13bd 0x3e014801b0faa))) (q (q (w 0x3e00784ab0f65 0x3c4a687d50b89 0x12ac4b2401b8c3e 0x3e30f800f0036) (w 0x28ea00dc44f10f5 0x113c42a40298ae2 0x13641f6403f9022 0x16a41db83d508e2)) (q (w 0x12b400940798956 0xd8404540ab8956 0x18540a1875d08e2 0x13541c581028117) (w 0x1d0c05587408207 0xa5c03b827700f2 0x1de47785a309a6 0xef43ae805f1509))))))) (q (q (q (q (q (q (w 0xa6421540798a5a 0x22b429f88b88157 0xb4c0af8102833f 0x205400941038672) (w 0x1ec4c6401389aa 0x9d61978a9e82bf 0x28c2045c07d0115 0x235c235815f0286)) (q (w 0x50e13985a309a6 0x143413a83311461 0x168c13984d3136e 0x13d421c41438286) (w 0xcc440084f282bf 0x57c25382751402 0x129c50e415f894e 0x207c07f81a684ef))) (q (q (w 0xe4422041a788d6 0x1402009c5ad0026 0x4c19d80ff02aa 0x4043ef81a7136e) (w 0xce408182770b5a 0x13ca009c15f094e 0x2004253808b04ea 0x10ea045c15f094e)) (q (w 0x16b421c838d00f2 0x4e009808b094e 0x1e642786b51071 0x4c25380770285) (w 0x1de07184308027 0x10e421d840106b6 0x129c00983270f3e 0x129c0098595001e)))) (q (q (q (w 0x4e2898466801f 0x24ea045cb230589 0x241c37741018c36 0xd843ae4103857e) (w 0x10a43f7414387f2 0x57e0a1843882ab 0x1f820d3c96d114d 0xa6a13ac7e501da)) (q (w 0x69619e81a504e2 0x2420a1c14308e1 0x57c2384271801e 0x9de007879882bf) (w 0x28f214cc1cd0a41 0x5940c342d3832e 0xb4e2bd82d28673 0x1d7206dc28b01b5))) (q (q (w 0x3c02c433b81fe 0x322007c27704e2 0x19a443440c983c6 0x9c607982c283c7) (w 0x9de103820d0695 0x21fa14cc6ef0531 0x15cc4c7433d889a 0x21c4321884c8717)) (q (w 0xece53184388723 0xef618386250be9 0xf5612f80b10509 0x22421f6c5d906c9) (w 0xfe6356889d08ea 0x55c0f881b30d0d 0x108a0d9c90d0b72 0x27aa200c17b0a92))))) (q (q (q (q (w 0x2c9c21e44218a96 0x2bbc05080170876 0x123c1bc40a18862 0x27a406e842f002e) (w 0x52410984388853 0x10ea21fc42900fa 0x28421f84138826 0x142415882a7087f)) (q (w 0x27a2153c5e10576 0x52421442b18292 0xa9a15dc43d0872 0x52421c42a78c4a) (w 0x5c1ad8a8101ba 0x10bc21883d906f2 0x84c03e89e881bb 0x1f6c45e42138826))) (q (q (w 0x110653c88628853 0x124a233c44f10f9 0x108c31744a780ba 0x12b625484388957) (w 0x13761d285830a39 0xea11ac23509fd 0xee06a80d311a2 0x13ce21883d9085d)) (q (w 0x2c3a27ac6270e4d 0x157c2fc40118022 0x44c0fd877a89ff 0x21f2280c2850502) (w 0x28b400845198a76 0x187c296c61d14ea 0x24ac34080e68af7 0x4a40b188be81cf)))) (q (q (q (w 0x80c39f80630192 0x17dc1ee82691196 0x22fa064c3010bea 0x82a094c05d0252) (w 0x5cc031851b0146 0xf7413480150252 0x4a618085f50bee 0x4a406484870f31)) (q (w 0x291a064c3010bee 0x4a6215842f07b6 0x18ea064c6250191 0x180a0b1c40b08f2) (w 0x42105c5ff044a 0x14da180c4b1095e 0x44c3fe451b8efa 0x5d400487ff0502))) (q (q (w 0x7f60fe808e8b2b 0x168645c88c71175 0x10522d6c4d31261 0x64c4a9441589a6) (w 0x11ba2e2c83d104e 0xf342d640f781ee 0x164c02f855b0b9a 0x149e29384fa8bfb)) (q (w 0x18361ed83dd0855 0x4230ac5731165 0x169c0084325864a 0x2a9c293461d8b4a) (w 0x21621e9c4d307a6 0x146e26985a30a36 0x2bda293c8970fad 0x15cc40e43f787ee)))))) (q (q (q (q (q (w 0xcbc008462f904a 0x133455b46438662 0x11e418a8a50899b 0xefe0f083be8cd3) (w 0x27ea343cac305b1 0x12c400846ad8932 0x1afe4b38611158a 0x6ce2c3854d0365)) (q (w 0x2aec311848f12e5 0x1bbe19987908a9b 0x29b237bc3d90861 0x153c54145a58b4a) (w 0xdac472454f84c2 0x92c2db471f8c62 0x1664008424b8af2 0x12644ed45978b2e))) (q (q (w 0x29ec51480108b33 0x8d427d472794ea 0x13ee29f8832846b 0xcc630883310021) (w 0x1b5c03884a3048d 0x91e1f481cd0d46 0x16ba056c0ad113d 0x104442143e989aa)) (q (w 0x112c44344a3908a 0x2692225c8791032 0x1e622a6c6230a9a 0x224a1bec62306fa) (w 0x27a4218459b8b36 0x10e421e82bb0292 0x205c20888188577 0x20bc208882c8b5f)))) (q (q (q (w 0x21e420888768daf 0x225420888888e83 0xe540c688988e87 0x17542e887fb0c9a) (w 0x7ec05a825510d2 0xa04142836f0746 0x256c4af89f109ce 0x17542e885b50bc6)) (q (w 0x5ec28287430e82 0x1fd434b850b0dae 0xdf448488870f86 0x24241548792831b) (w 0x243c49689ec83f7 0x17542e8817b03f6 0x1a5c3a0850b0dae 0xdf448482a90b5e))) (q (q (w 0x7ec14f84a283f7 0x128a0fdc37d1212 0x256c0c683a3077a 0x16bc02081b90d26) (w 0x1e343a086d70572 0xdf43a181fb0056 0x242434b850b0a0a 0x6341578046831b)) (q (w 0x63634b89090a16 0x10441be89090895 0x1e620c6c2b9031a 0x10439e41b9883a) (w 0x1a5c282843e83f7 0x11c01581fa84ab 0x95443b882d102e 0x63434b850b0986))))) (q (q (q (q (w 0x22220fdc3d70372 0x1a5c28281fb087e 0x96439e41fb8372 0x11c01584c30082) (w 0x222442b88171086 0x7ec2a68877105a 0x63434b85050a16 0xd042cd40478372)) (q (w 0x21a401584c30a9e 0x63434b850b10ae 0xc3402380c90372 0x206a015c0470c46) (w 0xac34b85050036 0x2ae200dc2a50572 0x2b5c11a402b874a 0x42023c26704da))) (q (q (w 0x58a064c5a90b56 0x12bc2cf418d8a7a 0x956189878883f7 0xbd40aa84871025) (w 0x9ac02341558f32 0xacc55e40478bb2 0x126c20c80cc84cf 0x1954316805702a6)) (q (w 0x33636c86df0d36 0x1de2069c0d315b5 0x16320a9c25902f6 0x25aa135c06d00de) (w 0x11e4356426d9232 0x134c397851a850b 0xaa653e8438853f 0x41200ac0150209)))) (q (q (q (w 0x24c44f4017802e 0x28e051889e8127 0x227a052c0a5113d 0x36444f40bd817a) (w 0x3f607e889e81b3 0x227a07cc0f9113d 0x9bc37740bf817e 0xbd62c985ac820b)) (q (w 0xa7a186c4cb09b9 0x514009429f8b46 0x5160d48afe8027 0x6ca0d4c4c30495) (w 0x185c30741b380aa 0xd060a48ade8497 0x139427181750e3d 0x9243f1437d8eea))) (q (q (w 0xe9615c87708747 0x2fa1dec35d0855 0x9f42f440bf8f5a 0x256c49c86191296) (w 0xfcc2e6443f8986 0x4e21f9c50704a6 0x5d4273444b84b2 0x25e42c4878e8947)) (q (w 0x29c0a08016895f 0x29c0a08014814f 0x50629f881c814f 0xca6194832b0021) (w 0x222a195c53f10f9 0xe3c01d44dd8a7e 0x34c293403b871a 0x34e21e843901aa)))))))) (q (q (q (q (q (q (q (w 0x22821c7c0310749 0x1134195450b8a7e 0x149e0bd81d88a37 0x1ee428d8a0f033d) (w 0x142e285854d8bc6 0x2822a7c47d14dd 0x110c195459f855e 0xabc0cf44dd89ba)) (q (w 0x1ae22d1c5e30a36 0x10420980cb02f6 0x96415c81410142 0xa9427d84410326) (w 0x1374285854d056e 0x1dfc2f1851b033e 0x10e20a0c32b0b46 0x10ac10984130562))) (q (q (w 0x88c2764213885e 0xf644ce422389e2 0x1db453485468563 0x134c50a432b8ebe) (w 0x110600b86068827 0x27a42ce83790861 0x59e23c816686f3 0x13762be84a112b9)) (q (w 0x16fc0f8821911c5 0x5541b844f18b6e 0x99c1b64371801e 0x22f4239890502f6) (w 0x131415b883b02aa 0x3c45b88851162 0x74215837084cf 0x99e13381550ace)))) (q (q (q (w 0x229c45a8571115d 0xdc61e0845486db 0x20321e0c44f1031 0x15cc1b844fb889e) (w 0xae4157880e8a17 0x272423c890502f6 0x210228dc44f08aa 0x1d7c3888309055e)) (q (w 0x146c43f8879158e 0xae427d451b898a 0xd0c284851b1056 0xae440e44fb8f2e) (w 0x241227dc4fb08ce 0x10c40bd80af132a 0x195c41982b31092 0x110c44585e70ebe))) (q (q (w 0x113c317451b9156 0x146e455800f0a36 0x146c239842b08fd 0x21f42b3801d15ea) (w 0x13ec1a188af0a12 0x7627d82670a16 0xc02133c9590601 0x15bc1258a19065e)) (q (w 0x112200ecabf003a 0x1152125c01d089e 0x17ec15c824b0c5e 0x15444df401d803a) (w 0x15cc233423f847e 0xdc415c85fb0c5e 0x10bc15884308497 0x178430f87b08563))))) (q (q (q (q (w 0x76125801d0572 0xb5c19a83330021 0x14d41fe83ba8497 0x2f421743338a62) (w 0x10f40a48378866b 0x283c2cf43718872 0xeee05e843086f3 0x49c07b83b90159)) (q (w 0x11341ba40ad8256 0x49e17282c281ef 0xff65898a9d08dd 0x26dc09085df0401) (w 0x115649c86748893 0x24e417386790bd5 0x96c52a84550fea 0x244a22ac95f05ce))) (q (q (w 0x56437f446792be 0x233223fc457072a 0x75a27dc7d30f42 0x11fc4c4450983d6) (w 0x17ac509868304b6 0x11f4326893905ce 0x17ac1e5802308aa 0x24e450981f905ce)) (q (w 0x23b4138447d88ce 0xc0358005124e 0x1b409985088007 0x23b4161809f01e6) (w 0x18dc338868304b6 0x115401186510d46 0x7e417385eb0796 0x1623389391426)))) (q (q (q (w 0xb04162831701e5 0x11f4002800902b2 0x1a8c26f86190006 0x96c31b86510ce2) (w 0x7e401184550d06 0xb9c2f583cb08ce 0x17ac24189391426 0x12001c93905ce)) (q (w 0x75c4c2815908ae 0xb9c2f584670d06 0x24e4174406b9272 0x240ac808a80db) (w 0x19c430c806b000a 0x7e41e5863709be 0x96c4938a130bd6 0x1154341893905ce))) (q (q (w 0x1603684670046 0xeac074849b08b9 0x90435286e70caa 0x69a004c1f109e2) (w 0x902035c8bd0b02 0xd0421e406d843e 0x134c1c685030872 0x6ec0c488ef1282)) (q (w 0x6c4043808304ea 0x22e2ee874f1286 0x20242218ac90fe9 0x9d434a8737070a) (w 0x20143f885051006 0x1f7204fc1b10116 0x1fc404f844f0566 0x1fc2045c08b100a)))))) (q (q (q (q (q (w 0x18fc076409f889a 0x240427a40f3900a 0x156429785cb079a 0x10520acc4d30b26) (w 0x189c0ac41d78312 0x24cc0dd41598116 0x1d3c502894304ca 0x134c04380830bba)) (q (w 0x5660ac88030116 0xae43fa84470fb9 0x5660ac88051592 0x6da0f8c08b0829) (w 0x6de0bd80870106 0x14c448e80fb07a5 0x11543f682dd048a 0x7c40c481b70d26))) (q (q (w 0x1f940ac880909a6 0x1a4a0f8c08b0b26 0x181c0db87ed000a 0x105412283610312) (w 0x22c0ac8809050e 0x1fb417c88e883f3 0x6da122c69308aa 0x7e40f8824503ae)) (q (w 0x564404808b09a6 0x1fb20ebc5930fca 0x6dc34984550826 0x202404584150312) (w 0x13f40b2818702b2 0x22c26981b1082a 0x3b2045c1d70fca 0x16fc3f287370d2a)))) (q (q (q (w 0x22404588030a92 0x22e0ac8809010e 0xabc076c09f1009 0x16ea045c08b02b3) (w 0x7404380890a76 0x12403287850b6a 0x12c034804d00ce 0x61e185873682cb)) (q (w 0x224401801d0b76 0x1240328785010e 0x12c034804d00ce 0x1e1429f8a0f0116) (w 0x134033804900ca 0x5643f2804b00d2 0x61c0b240898116 0x19c02480650f0a))) (q (q (w 0x1f940258069009a 0x6c401808b02b2 0x1f9407980891012 0x32c136408982b2) (w 0x1a4448888db0522 0x96404380830376 0xa943f481930fca 0x12402680890f92)) (q (w 0x194033804b00d2 0xa2024c0ed055e 0x3e403140298a7a 0x12415b87e08097) (w 0x162024c09f100a 0x6e00d86271276 0x3f407a83af00c5 0x1efa026c1e103b6))))) (q (q (q (q (w 0x1f4a02cc921089e 0xcfa02cc059089a 0x42032c9910302 0x1643df406788c6) (w 0xb1c085809880b3 0x89c0fe40698582 0x21e053843c8107 0x19e31081fb00cd)) (q (w 0x15dc0c983130c09 0x229441b88bb10c2 0x12446740899166 0x16402489aa8117) (w 0x12402c85468133 0x32e0248648813f 0x1932076c04911c9 0x12402b40f38092))) (q (q (w 0x3d6024865080af 0x1c20acc0490c6d 0x193a038c0590092 0x18e20b2c0590092) (w 0x19520c0c0590092 0x19620c3c04900b2 0x23220dbc0590092 0x18b20ddc0590092)) (q (w 0x16431a41d780b2 0x7e602c863083e3 0x1382006c0590019 0x12409b41fb80b2) (w 0x1641ca413780b2 0x164024810c83fb 0x1640248a90821b 0x9160248ab2844f)))) (q (q (q (w 0x99602c8049051d 0x8ca136c0590ced 0x25f2119c0590092 0x8a2138c04900b2) (w 0x12417842298092 0x5de024817684eb 0x1402147c04911c5 0x1242ca42b38092)) (q (w 0xb0e02484208583 0x91a0d9c0490365 0xe8a123c0590092 0x261a162c04900b2) (w 0xdf2163c0590092 0xaa178c04900b2 0x332015c04900b2 0xcaa066c0590092))) (q (q (w 0x2a2217cc0590092 0x12427d430b8092 0x1640248008862f 0x1260c380ca8013) (w 0x3ca02cc1d70195 0x118422e81fd08f6 0xcfe17e87348657 0xec406380ad00c5)) (q (w 0x2b607f82d90402 0x2aa063c6151159 0xcec0a5812101fe 0x9a03ec60700fa) (w 0x52c0a48121015a 0x80203ec07d0c0e 0x1f40df860712c6 0x10dc454407d81fe))))))) (q (q (q (q (q (q (w 0x5042f340ab9176 0x26c410686ae815b 0x136401389b703b6 0x9e03e87cd0772) (w 0x1ec2e081430959 0x57a013c02701fe 0x74063407d8b82 0x48630483fc818f)) (q (w 0x23cc2dc821512fd 0x21b20a1c577140a 0x39410f821d067e 0x132c2bb81430ede) (w 0x17d424789008287 0x276444d4149923e 0x157a0afc4950932 0x10ba060c5ed0182))) (q (q (w 0x129a0dfc99d091e 0xecc21d420d80c2 0x87635784b2842b 0x4fe1ec813f06e1) (w 0xae0e481c70055 0x7260db868d0331 0x186c49d82ad07ed 0xfec1ff829e843f)) (q (w 0x285c3fc832702e2 0x208219dc61b053f 0x54c2238837056a 0x54e45284c310c2) (w 0x54c53d82a1011d 0x3c44d84110696 0x23c53a8642811f 0x87c426833b111e)))) (q (q (q (w 0x24ec0b98561024a 0x186c2fb85f50a72 0xb5c0098440811f 0x184a009c00f02da) (w 0x27c20a9c51306fe 0x23415a88370a8a 0x9dc1a4886102a6 0x14e451a856b040e)) (q (w 0x22cc45285710996 0x23630d83dd115a 0x144c180822b11c1 0x234426860f0c22) (w 0x1c5c21c408d8c36 0x17d4046832f1562 0x236047861b0bee 0x259c55881710c21))) (q (q (w 0x23630d808d12b2 0x181a047c2690e75 0x14ec126415387da 0x5ce2be81ba82e3) (w 0x87e43c82b90781 0x93624084830091 0x27d42dc80cd057d 0x3362b8850f0fa2)) (q (w 0x13a213bc17b125d 0x8e219dc5dd11ee 0x97412f84e7001a 0x6fc1dd42398ba6) (w 0x6fe26c84db017a 0x17e219fc3891481 0xd0649d80c1068e 0x2a9c1da821d0871))))) (q (q (q (q (w 0x8760ed89b10666 0x17bc10e82b515c5 0xd0439f848f090e 0x40456480c1037e) (w 0x2b243cf80c19276 0xaac1a28064837f 0x19649d855f018a 0x1e8c39f83450ac5)) (q (w 0x19649d826900ca 0x2a82044c08910e1 0x16210ec1bf1592 0x29a059c0b30172) (w 0xd0c2f040b9823e 0xcce09f82128557 0x10ba19cc22d0671 0xdd427343418926))) (q (q (w 0xf9c0c382168687 0x4fe09f8378842f 0x12fa07ec0fd05b1 0x27e40564349842e) (w 0x4cc1634379803a 0x180c1058a1b08b6 0xdf624c892b0d02 0xdfe1f083eb0c75)) (q (w 0x1aaa017c02f1061 0x8c0de438580e2 0xe9c066401f803e 0xfa186c50f061a) (w 0xda4271403f8572 0x4fe09f82128713 0x130c4b582230391 0xe562c985cc8447)))) (q (q (q (w 0x87c44d844d10f1 0xe8e05c82d6843f 0x2de2dc80b7051d 0xa32147c1570335) (w 0x6da0abc15704c6 0x12bc16242638f16 0x154c07642c58986 0xc9619183248767)) (q (w 0x441d686f10095 0x12e0ef81db009a 0x42026c2590da1 0x52e11b814b0806) (w 0x9bc12580b905bd 0x8de0c487e68173 0xc0200ac11f0029 0xd661ac8ad303be))) (q (q (w 0xeb6239842b07f1 0x19e310885300cd 0x1884033842d0601 0xeee30d852c80cf) (w 0x123c24882030025 0xc9c51585f50e7e 0x242417d81010c36 0x25644b283308027)) (q (w 0x201c03442038c36 0x24ac04f85fe8663 0x27e3a487471272 0x17fa139c32704e5) (w 0x6ea1e0c49f04d6 0x7c204fc09f093a 0x3433e43cd84be 0x1a60e7806887a7)))))) (q (q (q (q (q (w 0x6640ad800b0a45 0x73e26d8a0a82b7 0x1bca1f0c579080d 0xe8402c43ed81da) (w 0xe944384059874e 0xfde1808ad28743 0xde21fcc1b914b1 0xde655f84790932)) (q (w 0x52c16e85d90a19 0x26dc2388ac303b6 0xc943a283b7090a 0x10ec1ff8b108297) (w 0xc944cf82b11616 0x15bc29c82848563 0xed416785370a6a 0x52c10f87a709b2))) (q (q (w 0x2afc5648797064a 0x52e14b82b1064e 0x2b2421784f30925 0x1e9c30480f90146) (w 0x52e0a582d1052e 0x18c2ec85630681 0x15b421842b18296 0xac44cf8aad0aba)) (q (w 0x52c21788fd00c6 0xf741e885328563 0xac621782b1059f 0x124a168cac31305) (w 0x23f416782d10abe 0xef429b42cf8296 0xb3e16785d90c0e 0xb463d380a305bd)))) (q (q (q (w 0x52c16682b1059e 0x1e9c30482de8563 0x176439c8606859f 0x52c16682b1059e) (w 0x296c16a87a68563 0x26dc00883fb0b7a 0x77c0ed80270512 0x1e9c051842e8513)) (q (w 0x18c37b814b059a 0x1e9c0ed80f90146 0xb56158814b059a 0x1e9c05f80bd0141) (w 0x18c1ec85db09a6 0x76c16a82d90256 0x10c4158814b059a 0x76c095806307b2))) (q (q (w 0x52c16a82d90562 0x2f419a8212817b 0xa943d385db09a6 0x178205ec14b059a) (w 0x18c31481230b8e 0x2b241bb856d1186 0xf741e8852e817f 0xb2091c42b0ee6)) (q (w 0x10bc09285e10b8e 0x230c05f80630c52 0x2b2409183770ada 0x2f42ec86070592) (w 0xb3415881db0512 0x23f4094402d8296 0x38c21e40bd80ba 0x10ac217835b01c2))))) (q (q (q (q (w 0x10e4232820c817f 0x1dc21d40e386b6 0x10c4070820d08ca 0x18c2af80bf01c6) (w 0x272c4cf82db017a 0x149430685290df2 0x21a03bc02d0296 0x181c4d888df06c2)) (q (w 0x76c16b82db0bb2 0xb2c1678492810f 0xc0c0ed8061052e 0x2f60a58077010e) (w 0x80430388df0925 0xc0c0ed8061017a 0x1860a58077010e 0x1764303835d1361))) (q (q (w 0x184215842f05a2 0x1dc14b814b03b6 0x13641d7808080c3 0x280a040c0a30f4e) (w 0x13cc3d382690572 0x267a043c06100c6 0x21c051c6070e36 0x18403184f30102)) (q (w 0x1dc14b802d0296 0x35420184b280c3 0x10f421c84cf0552 0xd741ad8371163e) (w 0x17e3b4805f09b2 0x18402f80f90145 0x52c152829700ee 0x6b416d402d805a)))) (q (q (q (w 0xb43cc405f8672 0xc9c30f86be805b 0x1de0a08ad880c3 0x258c1918add0575) (w 0xadc15285f10572 0x1e5a040c7991252 0xb4040808786f2 0x484215406180c2)) (q (w 0x10f401e838d136e 0x37407089e900fa 0x159c01382a50572 0x24a40c1802d02aa) (w 0x87c15782b70f32 0x21a01eca0f00c2 0x187c155402d805a 0x28203ec03d00c3))) (q (q (w 0x181c0f4843d06b6 0x20601e82a504d2 0x12e422484a50649 0x20401e82a50426) (w 0xb410f82b9004e 0x4dc421402780fa 0x2234444882d055e 0xaf43cb81b9004e)) (q (w 0xadc01e82a5007e 0x9c31282aa804f 0xae409f4027807a 0x9c01e82a5005b) (w 0xa2c01640278f32 0x1274098402d80c2 0x186013838e807b 0xae28f802b0a39))))))))) (q (q (q (q (q (q (q (q (w 0x1f6195847708b9 0x21fa040c00f043d 0xadc00340878a32 0xabc01383a51082) (w 0x2b2c3cb4007957e 0x28e4208027074a 0x28c10a82670555 0x21f430f82af10fe)) (q (w 0x1c15b882b0af6 0x28c4b0802c8147 0x1c152861f007e 0xb605289ce800f) (w 0x9c3cb81b903c5 0x1e0038798807f 0xae415283330141 0xadc03040a18f32))) (q (q (w 0x9c0b18b0c80c3 0x741eb80af000e 0x15ec15280dd0282 0x184007821f0572) (w 0x1e0508a0f004e 0xc400ec2670405 0xe940038797054e 0x282003c0a1004e)) (q (w 0x740504061941e 0x18400382b7007e 0xfc0138b08807f 0x1c1fc80070372) (w 0x3ac02c4007855e 0x1e8443888ad01de 0x12c2974027800e 0x181c07e403f8a62)))) (q (q (q (w 0xb5c00a82de80b3 0x1740534015828e 0xfda02ec64503ca 0x176c0b481af09ee) (w 0xa8413783370536 0x191402e83a280c3 0x1740b5801480bb 0x9bc007833700c2)) (q (w 0x15c43d788b2802b 0x29443b086b10a3e 0x22e4456819f114a 0x289c11881c5043e) (w 0x774116826f15da 0x3c03f83370172 0x2c7202ec007002a 0x17743a48939015a))) (q (q (w 0x28541af805d075a 0x2e40ee80d901ae 0x5403f8337001e 0x273c08f801680bb) (w 0x8b40d582d705be 0x1ec02e829b034a 0xcdc137800f002a 0x5602080a8801f)) (q (w 0x5e180860b14ad 0x294202ec0f108b9 0x11e4427406192a2 0x117c09a809c80f7) (w 0xad4022409d88b2 0x1c28a40458386 0x28e00388a48143 0x2132052c0071041))))) (q (q (q (q (w 0x1c44740a7800e 0x2f600388808173 0x22ca05fc0070c55 0x1c43040d5800e) (w 0x37600388ac81af 0x20da070c0070f41 0x1c55140e3800e 0x3c6003879e81df)) (q (w 0x1c4a07cc007155d 0x1c0cf40fd800e 0x4860038390823f 0x1092091c0070b41) (w 0x1c18b4125800e 0xd600380348253 0xa7a044c0070111 0x1c046412b800e))) (q (q (w 0x4c6003815e811b 0x12f2055c0070155 0xc3b54007800e 0x11c410f40038f6a) (w 0x4de53b80e2826b 0xe8209fc44d01c1 0x1d406e41478f82 0x12e0f0804a8297)) (q (w 0x16920aac4d309ad 0x9bc125415f89a6 0x5a626a8ae682c7 0x2ca0b5c4d9067d) (w 0x1e454a40b38042 0x60e2e280a680f3 0xb020cfc93d05e1 0x7c0bb40018002)))) (q (q (q (w 0x13e02781b2803f 0x8d2004c0230011 0x6626a8019071a 0xa40f6824d0c75) (w 0x127c50d813f0fa2 0x50c399892b0bfe 0x192c0c68081006a 0x15c420585b70e6a)) (q (w 0xec410f40298a7a 0x50e1dc821e827f 0x87a0bbc4a5043d 0x12a410f418d876e) (w 0x6ae245821e834b 0x87a0d6c487043d 0x3ec10f40ff81fe 0x6ce246821e81f7))) (q (q (w 0x87a0dcc489043d 0x182410f41c3890a 0x786235821e83bb 0x87a0f1c469043d) (w 0x186c0a441e588de 0xfe0e7803e8293 0x204ec5d50139 0x144027400184ba)) (q (w 0x1b60368150809f 0x29a004c0090b7d 0x13641b2415187e2 0x5ae461816a83d3) (w 0x7b626585831249 0x352100c07b13ed 0x2e2101c0dd0a76 0x7f4079420d9212)))))) (q (q (q (q (q (w 0x87e0d6842e8427 0x2a74511811d03c1 0x78c4bb81e4823b 0x8b408e842a845b) (w 0xd8a08ec1ad043e 0x83408f422d8652 0x111c052411f8406 0x83622180bc8407)) (q (w 0x72c0ba81950cb9 0x6ac4804231898a 0x4211ac5f50be6 0x47a0d2c1a502ee) (w 0x6ac031411f841a 0x92e1ce81e28357 0x9641d0800f01ad 0x6ae0d981aa801f))) (q (q (w 0x112047c1c5011d 0x7740f0404584a6 0x93607d81e48367 0x91a133c38500d9) (w 0x1834480424782ea 0xec21d4289811a 0x5cc2ff403b81a6 0x5ca14bc3ef14d2)) (q (w 0x181c34341738afe 0x445618058853f 0x6340a1813f064a 0x1adc26981cf0a5e) (w 0x12ec1728118854b 0x9c059849b0056 0xe840e581c70132 0x47c28f841101c2)))) (q (q (q (w 0x144694027874e 0x17f41fa83948057 0x278c1094099850e 0x279c26185530bae) (w 0x126414285ff0eda 0x7fc46289688167 0x5d40ca86728233 0x1a8c0fe858b03a2)) (q (w 0x95407a80f30166 0x2ce12c84c30bae 0x2cc2aa817d09c9 0x2ce26181190e22) (w 0x59c534820b0091 0xf4059875f0eda 0x12624c84c30232 0x5d432d869d03a1))) (q (q (w 0x29a409481bb0116 0x175c4958419082e 0x48c3af87590b16 0x12402882ef0a9e) (w 0x38423c849904aa 0x130c01e8a9504b2 0x50c46181e8807b 0xe041c181d70126)) (q (w 0x14ba024c96d13c6 0x772028c14309b2 0x14607d80510dea 0xea2045c86703b9) (w 0x2ce290851f0b0a 0x78a091c18d03c5 0x1fca0b3c1ad03de 0x6ea043c87b010e))))) (q (q (q (q (w 0x12644ae41c78936 0x14407f85968397 0x7a609f81e500a3 0x26ea0f7c1130501) (w 0x5d418642138a96 0xa9e2268386850f 0x8cc34f812701e5 0xf32093c25b03fa)) (q (w 0x5740cc423384ba 0x976368827082bb 0x1e0a154c5991091 0x940108023132e) (w 0x150c0bc84e48043 0x23641bd4023898a 0x5e624b81c6804b 0x71e0ca81d102c1))) (q (q (w 0x1b52155c67f0a3d 0x125418881e303a6 0x92a0e9c9db01ca 0x92e4ed838b092a) (w 0x396445859b01c9 0x222c4218a5909f1 0x228c12c8a86855f 0x392158c85f1096)) (q (w 0xc943a640e592aa 0x50c0c6852b0c0e 0xbec2fc84ff049a 0x78407f8010856b) (w 0x39444641238246 0x984189833081cb 0xade4cd8a2f1016 0x40a15ac1ad0569)))) (q (q (q (w 0x199c3878499089a 0x192c41989db0716 0x17743a3892b0e92 0x48e0d281228207) (w 0x111452c80650181 0xe6400f42b981e2 0x1540de85bf128e 0x1b1c17981f30586)) (q (w 0x9dc0c387c50226 0x178c12c844b02f6 0x250c502874912b6 0x24ac1f788db0e9e) (w 0x210c00fc5dd0e8e 0x11140608055905a 0x8415e80df09ba 0x17743a4895f12b6))) (q (q (w 0x256c0108054837b 0x11142ee874912be 0x17743a3892b0e1e 0xaf406f81bd056a) (w 0x63a02ac0f10572 0x3c415680550182 0x12644ed807480ab 0x3062ee87471256)) (q (w 0x30c0d6824b00e9 0x192c3a3892b0182 0x1d602a85dd0e92 0x1374184801f10b9) (w 0x1c3c00f40c18552 0x6b4125885d1092 0xaf420e81030182 0x843a3892b0c96))))))) (q (q (q (q (q (q (w 0x17743a4895b12be 0x30622282ae803f 0x17743a4895b003e 0x3c406f8075055a) (w 0x166a00fc33d00aa 0x1d1c4958935088a 0x1a3415b877680ab 0x4e40dd81b70cda)) (q (w 0x24ac341870f07de 0x17743a4874711b6 0xf5c0df80550362 0x1dda02ac01f0bba) (w 0x6fc00f80550062 0x39202ac1bf031e 0x1f6424c811d088a 0x17743a3892b00aa))) (q (q (w 0x284023401f803e 0x3c4156801e808f 0x7e07882a3067a 0x13fa02ac3210e99) (w 0x1d618380c5035a 0x332061c7ab0391 0x7c01940c587c2 0x312066c01d003f)) (q (w 0x21c20f830f0462 0x11340a3885510f6 0x14e420e81510296 0x192c36187530292) (w 0x256c4c0874f140a 0x17743a48619082e 0x404513801307ae 0x4e066801f0102)))) (q (q (q (w 0x1d244ad83bb0181 0xcf4009801f0bba 0x4c30d87268027 0x280c0164087803e) (w 0x1bac1ed8435143e 0x52451a822d1202 0xa8c20185b10456 0xcb430785130e16)) (q (w 0xa8c288802d8c36 0x21c00f80cd0026 0x12c419788e08027 0xc1c30d82150602) (w 0x2454504873f040e 0x7e009801f010f 0x7c060c2ad0a21 0x83405c401f8026))) (q (q (w 0x6fc066c01f018b 0x125424c816681bf 0x7c06a80bd0ece 0x7c56080df01ba) (w 0x2e435080bc81cb 0x37c06380dd01ca 0x39600f80d51582 0x39400f82890291)) (q (w 0xe740a987548207 0xd9c1b9850f004e 0x71438187250702 0x175c4f0840f052a) (w 0x2e420884750556 0x35c12c811f0206 0x20426580a70542 0x186c29680dd0ae2))))) (q (q (q (q (w 0x354072801d0146 0x8740664027803e 0x3543b380bc81cb 0xe74325838a8207) (w 0x40c4e081310e6a 0x33400f80d5017a 0x39408f80dd018e 0x7c183808d1582)) (q (w 0x6ac4cc4027804e 0x33611a85651236 0x31205cc2030171 0x4c648480e58122) (w 0xc1c0464027804e 0x2dc2714149803e 0x332027c4c3009e 0xc6c48140b78c4e))) (q (q (w 0x37c06380dd0612 0x3e41378055038a 0x9c07180d5014e 0x15614e801f1582) (w 0x33608082a30171 0x74151802d0171 0x7c02a8149019a 0xa8c4848510803b)) (q (w 0x2424048401d803a 0x19c04640138026 0x4c062402d85f6 0x6e00d80de80ab) (w 0x35406381710179 0x2b0402a80dd1212 0x4c053802701c6 0x284200dc0130036)))) (q (q (q (w 0xe840bd830905c2 0xb407780d5011a 0x15400d861b1212 0x9c00980e3014e) (w 0x176a00dc0c10027 0x7a016c4d3008e 0x40a023c01b1212 0x37456084990262)) (q (w 0x23c28f4047808e 0x74c3b5864b068a 0x2b0408e857304d2 0x17e408f80dd024a) (w 0x6b400f80d50d32 0x21c1838047016e 0x222023c0130036 0x19400e8027005a))) (q (q (w 0x21c0238909003e 0x87a00ec0130036 0x2b0400e849900ea 0x21c0238909003e) (w 0x20a2009c0130036 0x14200dc04d0a4e 0x7e07d801d923a 0xbbc4f78115073d)) (q (w 0x4c12d800e804f 0xb62c982a4801f 0x275a023c2a30149 0x1460dd817307ce) (w 0x156176817d0845 0x3e092800f13c1 0xfc03d8a0d0381 0x5042698593054a)))))) (q (q (q (q (q (w 0x196009884f0a72 0x8c07d801d1091 0x120c170827505b2 0x1944fb85e914a2) (w 0x2a640ff826f0642 0x1e0c42788270062 0x1d2449c895b1096 0x7615080130bba)) (q (w 0xbac02583db0115 0x18c11684d3054a 0x20c0f388490c3a 0x9d412580ff01f6) (w 0x9bc19081c105ae 0x2fc0188a990902 0x24ac32584730b6a 0x17a408b82e10e8e))) (q (q (w 0x15242ee87491272 0x214400e8a450e96 0xa84009884f0f06 0x12e009807a803b) (w 0x444105844d0691 0xc4122849914d2 0x213c2a9804b13de 0x7441e88510f06)) (q (w 0x1d4438487471256 0x213c10080130bba 0x4e412e404b8026 0xa9441f83d70626) (w 0x14e40a0853f0b26 0x24ac41e884f09d6 0x196009884b11b6 0x3ec126852b05b5)))) (q (q (q (w 0x164c18882a5123a 0x8c0ec884904e2 0x1204534827503ee 0xb8408b8031107e) (w 0x1944fb85e908e6 0x21443c1884f09d6 0x24e44ad801d107a 0x24ac3a789430e92)) (q (w 0x212c41385dd0e8e 0x1c02011c0130096 0x9d436e81f7047e 0x1c3c5348031036e) (w 0x1d3c502895b0902 0x21443a3892b07de 0x15242f481170f06 0x209c2ee87491272))) (q (q (w 0x8c009884f0e96 0x7441e80e5083a 0x12fc08882448047 0x1d4449587090f6a) (w 0x12642ee89ef0e8e 0x154c1ca840500f6 0x1e0c42785390282 0x141c00e883d10a2)) (q (w 0x12e009802304a6 0x28bc36881570335 0x9d434582610626 0x24ac3a4895b01da) (w 0x1d62ee874711b6 0x12c0098201109d 0x14ac0b6404b9096 0x9c407d824d0622))))) (q (q (q (q (w 0x17f436882a500c6 0x20fc42485d30b26 0x7dc3e3820909ca 0x1204534807503ce) (w 0x179c2f48473022e 0x24e449588db00ca 0x17743a4874712b6 0x20f43c1884f09d6)) (q (w 0x6c412980131096 0x2144025884b0a0e 0x1c02025c023003a 0x1d402881f70db6) (w 0x256c226848114d2 0x24ac1f7874f140a 0x24e42f481170e8e 0x1d2c2a485dd0e92))) (q (q (w 0x20f401181b10096 0x213c3c18851003a 0x4c27580e5083a 0x8e15185b2803b) (w 0x294c1a1404b8026 0x67400580010992 0x5ec0ec8243036a 0x24d41e089488017)) (q (w 0x3d436987310932 0x14fc2aa8553000a 0x24ac010804b0a9e 0x1d1c4ad893912be) (w 0x7427585dd0e92 0x245c113404b8516 0x12642a083c90796 0x96422580310566)))) (q (q (q (w 0x24ac275824f10c6 0x257c010874711b6 0x4c2ee874912b6 0x7f4250822680cb) (w 0x112c0c585e50376 0x5ec00581b50f8a 0x1d3c4a1895f12b6 0x14fc3a388db1256)) (q (w 0x3cc36e868f01da 0x154c07a86ab0486 0x17743a489390a9e 0x114418540758aaa) (w 0xf9c2508479097e 0x1d4414844b0376 0x154c2a7801b01da 0x1c2401080650aaa))) (q (q (w 0x257c4a1892b11b6 0x1d1c3a8895b1272 0x177402587490e9e 0x7427580e5083a) (w 0x19bc04a81f08037 0x132426386c508be 0xf1427389970ba2 0x8602983c90796)) (q (w 0x3d4365827b05e5 0x12e00981130f4a 0x218c22583c7044d 0xb8c43984990826) (w 0x236c49584eb01ca 0x19600985dd0e8e 0x1d6009836f1105 0x2bc41c80650095)))))))) (q (q (q (q (q (q (q (w 0x9dc1c980750026 0xe4262874906ce 0x177419d85d10ba6 0x7441c824f00f2) (w 0x6c03080130036 0x7f42f286c48037 0x8cc00082770502 0x16c0bd87b70082)) (q (w 0x19c407986c312be 0x1e0409d854f02b2 0x17743a4895b1272 0x5ec20e80a9110a) (w 0x3d4355874f1286 0x1e0409d87a90a9e 0x14e4297839d1272 0x22c426988b70b26))) (q (q (w 0x17743a4895b041e 0x12e00988bd1076 0x11cc1b389ad04ed 0x1ad44fb833b0ba6) (w 0x22f441d817b0096 0x4c00e80e50036 0x12e009846c8037 0x16e29c80990281)) (q (w 0x141c3a4893914a2 0x12c00d833d04a6 0x7d4054401b8bba 0xa8c411804114a6) (w 0x96411988630d52 0x218a020c0130f4a 0xacc12c80238046 0x14e401688af0a82)))) (q (q (q (w 0x1d244af88730f4a 0x10ca030c0130bba 0xb4057891d0372 0x174c01c836704ee) (w 0x256c0308079128e 0x93c43985dd0e92 0x39400d801d1072 0x51a01cc0130062)) (q (w 0xb629c8141005a 0x5ec22686dd0e01 0x186177813701e6 0x24f409d85e903fe) (w 0x17743a4895b1272 0x7401c802d083a 0xb601880e50036 0x14e44a3839b0e01))) (q (q (w 0x12742ff856f054a 0x1b741e080a9030e 0x3d4079872b0d56 0x29c40ec88ab0196) (w 0x24ac107813b03fe 0x1d1c4ad89391286 0x17740bd87490e9e 0x22d43ce85cf106a)) (q (w 0x13ac072841d005a 0xb6009801b003a 0x28bc4a7815704c5 0x61411740398626) (w 0x51c02285d903ba 0xc0d18971081a 0x34c24a81a5071a 0x113407888550076))))) (q (q (q (q (w 0x2572001c5070542 0xa940c3856f093a 0x32c4378a69009a 0x9c002892b11b6) (w 0x177412c87490e8e 0x15542a982a110be 0x9e3ce85390282 0x48c2d381df0df5)) (q (w 0x27c13888ab0622 0xa8442f8a69009a 0x179c43780ed08e6 0x236c09d81ff14e2) (w 0x1d1c49c80051256 0x17743ce84eb0e92 0x740258003004e 0x26ba001c02d0036))) (q (q (w 0xca00dc1890136 0x291402540038006 0x24f403085e8804f 0x39420e854903fe) (w 0x1d2449c829312b6 0x74001804b0bba 0x16fc25b8296805b 0x1aac150806d10aa)) (q (w 0x7fc22680f501da 0x24f414985e905de 0x256c49c8a051256 0x17743a4874f0e8e) (w 0xb40d885490e96 0xd400e80030096 0x4c03388b48007 0xc04139401d8006)))) (q (q (q (w 0x294405685390d6e 0x14033886f08f2 0x2042ee87491272 0x9c00e800302a2) (w 0x25ea001c0030102 0xaca00ec25903de 0x4c3d280410042 0xd3c02082388043)) (q (w 0x1e944a188f300d6 0x229c4f885411246 0x2432013c013115e 0x1fdc0fe8175060a) (w 0x6dc39482330c32 0x256c26187a50302 0x1392016c01312be 0xce2aa85e903ee))) (q (q (w 0xee1588549087d 0x4341a880210471 0x97c2ea8499126a 0x4c3d283c90566) (w 0x7540e181e88043 0x218c0138021003e 0x14e41e482b304b2 0x1e40188ad51246)) (q (w 0x39420e8839049e 0x256c42787a50b6a 0x250c3a486c312be 0x24ac50384c3095e) (w 0x17743a788f30e8e 0x4c45e8003114e 0x96415088628043 0x17743a484c30c32)))))) (q (q (q (q (q (w 0x25fa013c013114e 0x22bc2c08a4d02b6 0x6dc34681810dda 0x10600988a7095e) (w 0x16ca016c4170059 0x1eac11183811182 0xa2c0208517005a 0x6c432585b5083a)) (q (w 0x1c740b28749004e 0x1d3c47984af140e 0x17743a3892b0986 0x1a2020c013114e) (w 0x202c3dd8935032a 0x104431879b145e 0x59403886710d46 0x236c34188730e3a))) (q (q (w 0x24ac50384c3095e 0x1fdc3a788f30e8e 0x256c4af80270baa 0x4c45385dd0e92) (w 0xb453480228083 0x281c26184af149a 0x1d3c47987471256 0x8e00985dd0e92)) (q (w 0x160403583550a45 0xb600988bd115e 0xa0c025c4510175 0x1fdc2ab805305e6) (w 0x198c3a4895b12be 0x60439481650d92 0x281c46d85d50272 0x130c3a788f3095e)))) (q (q (q (w 0x1862ee87471256 0x77c0a181a50269 0xc441df82db0126 0x26c1cf89b905c2) (w 0x1fcc1a9841b012e 0xb428b801f00c2 0x1eac37686a3039a 0x4e40b2818100e2)) (q (w 0xaf401182a110c6 0x9c2ea87f70082 0x236c2578a070042 0x257c32588f31256) (w 0x1d243a7874712b6 0x229c45e84c30bba 0xc072841d109e 0x10a010c0130b6a))) (q (q (w 0x186413680b1089a 0x2c054897b04b2 0x250c4af895b02f6 0x32c3a3892b0e9e) (w 0x3b4353868b0c8e 0x4ec53880f30dba 0x17743a4893903fe 0x11e41e082268017)) (q (w 0x8e495849913e6 0xb612c82a110b5 0x14dc09a81df0349 0x1c8c2b780930286) (w 0x75442d404192ba 0x4d43e4813f009a 0xf040208495093a 0x289c262826d003e))))) (q (q (q (q (w 0x8c01686190982 0x32c396800b1062 0x29c409d886b01da 0x1449588db03fe) (w 0x17743a487471272 0xc42387950b6a 0x9da005c0e5083a 0x172011c5d50096)) (q (w 0x82c2c683eb04d6 0x72c4f9841908f2 0x17743a3892b0932 0x26c22880d0805b) (w 0x27c138831d0522 0x24ac36786650baa 0x66c2ee874711b6 0x1a2c07986610046))) (q (q (w 0x32c335802d0f56 0x1b0c00280ed0e5a 0x1e540ff8a7102b2 0x8a2011c9390276) (w 0x1f2c10480b30712 0x73401183c10a7e 0x1a6c325895b0ba2 0x17743a3892b0dce)) (q (w 0x32c335802d0f56 0x1b0c00280ed0e5a 0x1e540ff8a7102b2 0x9e2011c9390276) (w 0x8c026885b0546 0x17743a3892b11b6 0x107400188470b6a 0x22a44c5800b01ca)))) (q (q (q (w 0x412005c0210006 0x11cc03d8123003e 0x9d453489ef107a 0x15a40098249058a) (w 0x127c38e895d107e 0x24ac3a788f3058a 0x256c49c80330e8e 0x214426185dd0e92)) (q (w 0xb60c681348047 0xb641178325034a 0x17ac17080e7003e 0xba4241883f015a) (w 0x8430c82570046 0x26043a389390986 0xc2ee874912b6 0x92020c8510016))) (q (q (w 0x117425f83ab089a 0x962418499082e 0xa441aa809b0835 0x175441381830326) (w 0xd4c07b4043907a 0x1eac0d8817f09ce 0x59402186850db6 0x70441e81390376)) (q (w 0x42c0888025003e 0x26d405685eb05c2 0x8c1748483107e 0x12bc50380410baa) (w 0x39420e88510492 0x1d3c47986c30b6a 0x1c243a388db1256 0xcc00189810ea2))))))) (q (q (q (q (w 0x17743a4895b1272 0x8e010800b0986 0x248c1ea835303ad 0x942012c17b0236) (w 0xdf2020c3d70546 0x1ad4017404388f2 0x156c0f4402f8282 0x7c343804b8386)) (q (w 0xc44020802f009b 0xbe12b80e50c06 0x504026814507ad 0xe041c184b50fe6) (w 0xbc0d8815d12a6 0x95c119834d0086 0x3cc371868d0c32 0x127c53486030622))) (q (q (w 0x12bc5038a71058a 0x1d1c495874f11e6 0x24e401980050492 0x1d244ad89810986) (w 0xbe07285dd0006 0x175413b80250175 0x11e41d5845c804b 0xd541534041882e)) (q (w 0x1043d5819912a6 0x744099802f004a 0x1a8c37686031496 0x29a4330868d0dc6) (w 0x15c0ac80cb093e 0x29c416280f301ea 0x107412484af140e 0x23cc361895f01ca)))) (q (q (q (w 0x26043a3892b0e9e 0x256c49c80330006 0x17743a480050986 0x154c24089f6805f) (w 0x11441518824809b 0x93202ec25910ca 0x24c48e81430372 0xe1c0fe81d70092)) (q (w 0xb3427689e306aa 0x4b403785970b1e 0x145c37184c30b6a 0x12c1a6829e8093) (w 0x26c0fe81f1003e 0xc7c14689b9032a 0x29740f840498092 0xf7c0ca809b0b1e))) (q (w 0xc44192828d1372 0x20ec15088650092 0x107428b81d1004a 0x23cc4af895b0b6a) (w 0x21d43a388db0e9e 0x17743a486190cc2 0x258986 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93090387505633541348417560),(1,15503622265),(2,229256563482677),(3,1053968765165699183),(4,275401898732385808325498840201502745307169862822723621),(5,1144046808583839846),(6,1842008533760098308),(7,15238159151439983296565),(8,13825851550),(9,253),(10,752757008528562149173340962841),(11,77682892808186036942758066),(12,1044962120230682792),(13,11437733472471116849171),(14,1387138925356941341),(15,1085496715363180634),(16,1144046808583864441),(17,1144046808583839796),(18,10961284276689743262936356659507569425247252993442406834659287055171026948),(19,8486263450421261123637),(20,563012083009773641),(21,4686036005152746823733),(22,1058467972115546202),(23,72844422031673823488434229),(24,139650057699387),(25,1711563579859943469),(26,2080894),(27,69827377897575),(28,520010613588867847475137468712038716211230),(29,8458359085461553602718622504599605),(30,42208100347864240849891401991566319669),(31,8781713157805590405275),(32,57495804322383866378292173406414143514),(33,1022576860456646810765263061046),(34,1085495064887869604),(35,12281905176),(37,8892389106552183152730),(38,8389599309),(39,500954797045618511640510549182010079019012),(40,970660456792886996737064288286),(42,1896084169847906349),(43,1842014031989407748),(44,7158192487895150117023),(45,8892375605646959026285),(46,1143983582705262643),(47,56826413423918640950165658),(49,13691617436),(51,2089201),(56,222656339492894),(57,99740549559793661095010370),(59,229263878889563),(62,856682920299884805994901094404),(64,2089050),(65,131953275003048),(66,1297054836638056472),(78,856739739850376759401481920540),(80,16108036264),(81,15436021862),(82,10201530392),(83,12080578612),(85,1144040757645918246),(93,10182981076687983411221),(94,983112),(95,141304291885296),(97,66463225414109136984164693175081164830),(99,1080992561953177711),(100,140203773485214),(101,1747438439814627332),(103,1387141124380139545),(106,16107110512),(107,12214796342),(108,106664910143639),(109,17114652855),(110,15704457322),(112,983045),(113,11275272232),(114,212),(118,1769956437951479812),(120,152),(121,1783467236833591300),(122,1823999633479925764),(123,11954035141503290482754),(126,1144052859925217400),(127,102815008776282),(140,68726054035529),(143,15704457325),(144,6862999512080410574868),(145,1058466871261904986),(146,15704457315),(147,427412266969547655196163672719884716097540),(148,36270652577777240387076114),(149,1153061708111863928),(151,12986931216839401267231),(156,14094708658021262049311),(157,208915598319661),(158,10805797016),(161,129206240960602),(168,1474612),(170,1058472919582498986),(172,1805985234970443780),(175,129208120107174),(176,126034132481866612198375459),(177,927844889882189994),(178,220457316237342),(180,130857387450534),(181,1071986469458534595),(182,918838790138970266),(187,14966972506),(188,215510655131694),(192,224855362748446),(195,213860246470686),(200,108209781791925588034134052),(207,118790096345335697382801426),(210,14966702170),(211,13209003790334295916614),(212,13578415989046484197455),(215,1035923583082487970),(217,8191345267310241005658),(219,217708537167902),(220,121510330343514),(221,215509513912350),(224,103366643867802),(227,4650111008089364958651736194094351541703311395),(228,23576045938032805247467550),(229,69827109437531),(231,1071986469458370723),(235,1751936541212688388),(240,122060555894874),(241,122060556288090),(242,120959836307546),(245,1342130966160039973),(246,1612347497383583817),(252,1769950939722170372),(253,7464206541842137946257864849063940),(254,1787979085415464964),(255,25502392397),(258,38387453542908282603651134),(260,195721459228708),(261,210015244501039),(263,1603350194001715241),(265,1603343596328165449),(267,945824577541238800366258470942),(269,1342104577746755623),(275,68623971425746554798507030023783464990),(276,8458074322377180927585273235472421),(281,1787965339506991108),(283,1148518522240098343),(285,1468225710895726663),(286,1720444884227678255),(288,1369121227842879528),(291,21103421447709748394294634281234161701),(293,115465772206768196493860954),(298,4686035994707386359861),(306,1751970081485447198),(307,945824576286716071671379591198),(313,1148547113099706555),(322,572025879535648859),(323,18482006821439823091943128905249836891894329896100292519567364),(327,107605245117662175701565479),(332,33070154573203964195338958588485237834499903291426),(351,1459212463790161989),(354,69293758047160790948467845551450456068),(355,2877975834164675854366),(361,1612350795918270511),(373,1058450378654703779),(378,1085496718316355740),(379,68726657818669),(380,1039908021006678172205150806020),(382,15385080012813586153514),(383,52178243255081260602010120081843200026),(388,1603343596931948585),(390,2256104348320290904778213977691630479967569563546630242308),(394,14056842373115293614154),(396,1720444884026318895),(402,13825990843),(428,9408911463508419764407),(438,9298240005718479437935),(442,11953868503918762827842),(446,1022576859644940531926141714486),(447,4612194984565083332683),(459,1765437995051483176),(463,544968543817842708),(464,12483231802),(473,14499703851815465615364),(487,131951596871792),(489,27203930368168594872877060),(497,1896085269292834854),(498,1657386792527847503),(500,1044962120767660190),(502,277323052425806766473933455364),(503,1720444884227645487),(505,8892402629997193945257),(512,15532721522143297708073),(522,1085496718383702182),(527,1914091971288031279),(531,4612100382582012002324),(532,1144052859521712237),(549,14094708658021262073887),(593,1603335347977494563),(597,563009331076177956),(599,14094924830806597451855),(614,1878057675569782834),(616,111232391533909935412068392),(662,17181958379),(679,1711436583984865309),(707,1603343596663513133),(715,132507192090782),(737,9372081028507381481530),(740,9372081028500267327591),(747,231453774987314),(771,13020651699),(780,229254751731762),(793,13135216819544397938756),(798,572015983461122086),(800,3547433),(805,3416427),(809,130869614444426742494085140),(815,1711436585461309493),(816,3252501),(820,4612172458870298001482),(829,3318049),(830,15052948534298516406290),(832,3383643),(833,3416379),(836,3186983),(856,3481963),(857,66527702040612),(858,544994935116832809),(859,1062978720179380399),(862,3449143),(864,3383611),(865,3416411),(870,3187007),(878,3252549),(880,8781505959233624285350),(895,11585118260682169860122),(898,9372081028507381448758),(900,3514721),(903,210015244656719),(904,3449189),(910,210015244214303),(912,3383659),(917,3187055),(933,68727597834332),(939,563012079788138537),(941,4464607518428148195369),(963,9372081028507381432372),(990,195720318378052),(996,569483248557709473859642834972),(997,1603407919570575428),(999,13135225823437870047300),(1000,13355938164705535516714),(1017,195720318345284),(1133,3383607),(1145,3481959),(1149,114856808138313647308800092),(1151,1630371791967707210),(1166,132507057873052),(1173,3383679),(1180,3416445),(1185,3481897),(1187,1603340845535633449),(1189,1603350194404778020),(1197,3416421),(1198,69827109437534),(1199,3416373),(1204,1603350193397932105),(1210,4612100382582012002340),(1215,1612358492768493606),(1216,23892639749),(1227,13135468926553383272468),(1231,15168192699),(1242,208915598762076),(1247,1657386792527667248),(1248,1657386792662171721),(1254,210563725279268),(1261,1720444884228071518),(1264,227055728476210),(1265,1612349146650828835),(1267,3449191),(1272,1603340847884443689),(1282,3481969),(1283,1720571878760570927),(1289,1711436585125765173),(1298,3984960623671788322857),(1303,1396185707433091110),(1309,4612194985665668710460),(1310,196819964190758),(1317,1720444883825385566),(1320,208915598770267),(1332,210015244181535),(1333,1396176911071592495),(1336,208915598319645),(1354,16912449656),(1355,12175328514744127152194),(1376,17046683768),(1377,13691756731),(1379,208915598811227),(1386,9372080998817211940988),(1388,229256563884123),(1390,1040440927007817886),(1396,100617260679327),(1402,138554573144173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2337424 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xdd40ba81ed0531 0x1f3c2728a5106a6 0x107401284291162 0x143a788f30c96) (w 0x1a8c07986dd0196 0x1bb407a87310da6 0xcc538804d00ae 0x1d2430c895b1272)) (q (w 0x9600984c30bba 0x126261817b0321 0x18653581970155 0x20ec03082a110c9) (w 0x250c02e80250092 0x1d1c46d874f11e6 0x17743a4895b1302 0x840058023005e))) (q (q (w 0xf3a005c00301ca 0xb1422587050546 0x24e409d8a71006e 0x1d244ad898111b6) (w 0x1d1c495874f11e6 0x8600980350bba 0x6c401383130185 0x13bc3008ad50b86)) (q (w 0x257424f81650396 0x10743c380210b92 0x130c2578a0701ca 0x23cc3a3892b006a) (w 0xc00585dd0e9e 0x134411d40238026 0xb1c12c875b0c32 0x1a943728023057a)))) (q (q (q (w 0x69c24f81870302 0x172445a895d0c02 0x28143a487870042 0x23cc50384c3095e) (w 0x17743a3892b0e9e 0x4c00580350006 0x58c225885a8043 0x1fc10881df0f92)) (q (w 0xb8412588a10246 0x1c3c2e185e908e6 0x29c42a4874b158e 0x228c02680050276) (w 0x24ac46d8021114e 0x1d243a389390c96 0x2c01a87870bba 0x19c005c0130006))) (q (q (w 0x32411b8a3c8043 0x8e13783590ade 0xa340b0822503a1 0x7f40ba819513c6) (w 0x8c01d885f0baa 0x3cc07a82e10d46 0x13456388fb0bd6 0x236c3a788f308f2)) (q (w 0x256c01980050e8e 0x1d2449c854f0986 0x145c0a880810bba 0x2604005808100ee) (w 0x842ee874912b6 0xd1c01140258006 0x5d40e340238a5a 0x3cc07a81fd0d46))))) (q (q (q (q (w 0x16fa013c2590986 0xbe35a819f072e 0x106401384090a96 0x218c12c82d30c32) (w 0x130c04085170046 0x4c439895b0b0e 0x1ad402784ee804f 0x130c57a836d083e)) (q (w 0x22d44c088f3140a 0x3dc27340338026 0x3cc09386dd02ea 0x18644ad85870d06) (w 0x1d2412d84cd0986 0x107c01740358bba 0x106401a84090a96 0x145c013825b0c32))) (q (q (w 0x130c040841d0066 0x26043a788f3140a 0x1d244ad88b50b0e 0x1f2013c0130bba) (w 0x43c08484bf00e6 0x12fa017c47b00a6 0x42c088807d152e 0x1ba40bc802f073e)) (q (w 0x5d420c81fd03f2 0xb4c00e8619099a 0x145c011886304b2 0x23cc361895f0986) (w 0x161c3a887090e9e 0x14c2ee874912b6 0x76009808108f6 0x107c359844d050d)))) (q (q (q (w 0x130c57a8633115e 0x1d3c502864b0d86 0x256c45a85871302 0x8e00985dd0e92) (w 0x18642668001024d 0x74439825b019e 0x257c261802700a6 0x22d42c389810d06)) (q (w 0x145c2ee874912b6 0x4c20e80810046 0xc005815101ca 0x228a000c021004a) (w 0x229c23c874b00ce 0xc00580810002 0x6e40f240018026 0x76c30380630286))) (q (q (w 0x7c561816d05b2 0x2d421340038096 0x2e173825b0906 0x67a00ec5550765) (w 0x1d7c058817d0e22 0x742f481210956 0xe8417380e10016 0x2e0098a95014e)) (q (w 0x25d4360810905fd 0x29c42418759084e 0xb9c12d8555003a 0x1bfc08480ba8043) (w 0x1d640f585d70d82 0x17a409084ab0ebe 0x1984351800b0042 0x1c740db80710376)))))) (q (q (q (q (q (w 0x1c643b584af140e 0xe8412d800505ce 0x130c0538a9501c2 0x5dc016400b8026) (w 0xe001801f064a 0x9fc13e82bf132d 0x1b0c4af895b013a 0xdd425181fc803f)) (q (w 0x256c00f84cd0c32 0x6ea00fc6dd0986 0x281c30183ed025e 0x1c1c38c876b095e) (w 0x3cc24c84c3003e 0x4200fc1590ce2 0x2ba406c859702d6 0x77c15081af0536))) (q (q (w 0xc8413782eb05ae 0xb8400f803d01ae 0x38453885eb003a 0x145c56084eb0b6a) (w 0x155429c8479057a 0x460098a950aa6 0x29a4099804106f9 0x15c00e86ed0376)) (q (w 0x1a042a9855508f2 0x7624c892b0c06 0x194c06b80b5008d 0x11e40a680e914d2) (w 0x7e0098a9505de 0x85c25f814f08a5 0x4c24c8a9508f2 0x61c16386fd007a)))) (q (q (q (w 0x180c00e801f803e 0x24ac38484af140e 0x1d643b1876513ce 0x3842a980110ebe) (w 0x145c26185b5152a 0x4c5608499057a 0x6ec53480428023 0x38407980ed03fa)) (q (w 0x4a200ec013152a 0x19a403e84190266 0x1a0407083c306d6 0x4c54a8a510eb2) (w 0x8400f801c8043 0x15427284e302ea 0x16242c586030e22 0x1dac3af87590eca))) (q (q (w 0x2b6452882850e0e 0xaf400184990022 0x2a5420e85170016 0x2b0426185b5014e) (w 0x5d40e4400b8026 0x12bc4bf8a070e3a 0x289438c876b0956 0x96c00282e70056)) (q (w 0x86c17e40118986 0x76525863d0ed6 0x23fc11083e30e49 0x78c0dd839d040a) (w 0x7424a849d093e 0x11cc07a80ed0d46 0x130c0ff89b514e2 0x17fa00ec28505ee))))) (q (q (q (q (w 0x23fc3e88a07048e 0x1ac449587cb09ca 0x1d843ac871113ce 0xbdc008801d0ebe) (w 0x2c08f80dd000e 0x2a5407084eb0986 0x1e0098ac1014e 0x2fa005c0131529)) (q (w 0x4c07e40118026 0x94c283805a8027 0x35c0c48a2e803b 0xc428382a1082a) (w 0x2c1d080050d76 0x1c0518ac1014e 0x16200fc00101ca 0x57c0b48add064a))) (q (q (w 0x134c0e0805f0a06 0x17ac2ea83148043 0x5ec01082e112ea 0xfc29780e3073a) (w 0x14e400e81cf0d6e 0x2c23c859309a6 0x7f411985d6803b 0x138c079817506d2)) (q (w 0x86388896909ca 0x1a04113813308b5 0xbd448e83f28047 0x840bd810701c6) (w 0x180c01185d109ca 0x145c2da800b01c2 0x1c4405e80a30b26 0x1d7c3ac876b00aa)))) (q (q (q (w 0x126400e8a5115b2 0x2c00f800308f2 0x1c0518ac1014e 0x35a001c00101ca) (w 0xa84006867d04aa 0xc43de809706a6 0x1d7c0ba87110bae 0x96c1738a130956)) (q (w 0x39420e83a10242 0x2b04053800b01c2 0x3fc1f4400d8002 0x6940f081e30366) (w 0x141c02281a30342 0x760b7817b01c6 0xa8c07180150149 0x562da80010542))) (q (q (w 0x23fc24e83570751 0x96417c89e10bfe 0x190405e801501ae 0x1c54388892b0e42) (w 0x1bb400e82090e1a 0x3d402b84730d56 0x7fc4da8a7114a2 0x29c00582f701c2)) (q (w 0x6c02240158002 0x6e283841d07a6 0x106410585850251 0xd4c00d8499050a) (w 0x35c12c813913c2 0x38c0b781750542 0x24ac10782090f7a 0x1d7c3ac87110d7a))))))) (q (q (q (q (q (w 0x2c07080e5002a 0x4940068001014e 0x28c001811f01ba 0x456080e5000e) (w 0x99418c81868007 0x1c7411e8038800f 0x2c01b854901ae 0x38c38882a11582)) (q (w 0x1d5c3af86bb0ed6 0x2c06a865f000a 0xc8c0ef86e0800b 0x48a006c1a30b4e) (w 0x562f38a5108e6 0x26fc1f7857d04cd 0x281449581391382 0x1d843ac86bd00aa))) (q (q (w 0x2f400680150ebe 0x6c400585491582 0x3615080d704b2 0x28143de89c10451) (w 0x1dac3b789cd0e22 0x6e17b85490eda 0x46451d82ef0195 0x127400380bd0816)) (q (w 0xbdc00d8a6913b6 0x3406e8125018e 0x2b0407082a101ae 0xe8400580d50a92) (w 0x267a003c013000a 0x540ef81550286 0xd2a006c4d314a2 0x70416b813d0106)))) (q (q (q (w 0x56190826f0546 0x144076836f0179 0x5406b83ef14d2 0x1c44502892b128e) (w 0x343af87610eb2 0x141d0801101c2 0x12ac17782ed05c2 0x3542a480e302f6)) (q (w 0x7ea006c00b1582 0x5439a80d714d2 0x31c18489cd12b6 0xbbc00680dd024a) (w 0x5ec25582e105da 0x141d0800701c6 0x4c56080a701c2 0xc06a85490022))) (q (q (w 0x19c001c0010016 0x84c1b48008800b 0x6a428b80bd0816 0x252c3f989f113ce) (w 0x1d6434084c3083e 0x1d7c3888761140a 0x2c23c8549158e 0xa418640078102)) (q (w 0x1fcc0ba800701ba 0x38420e841f1296 0x1d843588a050e22 0x1d7c02a87590d02) (w 0x2c2a48081158e 0x12fc0758084800f 0xdfc18f844f08ba 0x1644146806f07ca))))) (q (q (q (w 0x1b34395867b051e 0x90435286ab0d12 0x1d7c35e871108f2 0x1d8c38487590d02) (w 0x26fc4e082190816 0x2b1c3b08a050a92 0x9cc30380168013 0x28400c83a105c2)) (q (w 0x240d887570802 0x36c06b8259017a 0x2b1c3af80550bf6 0x2c06a85490102) (w 0x1c051812b0a2e 0x29c001800501aa 0x902003c00101ca 0x2f44e089bf0aea))) (q (q (w 0x105c0ba81d70d4a 0x3c18482090832 0x1d64070800701ba 0x1543b08a050e22) (w 0xc0408ac70ebe 0x29c00280d50a92 0x3c415680010016 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u28 := (R u92 Z1375 92)
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2337424 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4005,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u70 Z1091 70),(R u71 Z2003 71),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4110 u100 100),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1291 u28 28) u58 58),(R u48 Z2343 48),Z3481⟩,⟨Z625,Z1514,(R Z2645 u123 123),Z3735⟩,⟨(R Z894 u114 114),Z1746,Z2817,Z3906⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4029,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1127 7),Z2126,(R u96 Z3299 96)⟩,⟨⟨(R u65 Z396 65),Z4153,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u96 (R u92 Z1406 92) 96),Z2396,Z3522⟩,⟨(R u70 Z668 70),(R u96 Z1561 96),(R Z2725 u61 61),Z3801⟩,⟨Z928,Z1860,Z2841,Z3933⟩⟩,⟨⟨⟨Z161,(R Z4051 u100 100),Z161,Z161⟩,(R Z1184 u32 32),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3339⟩,⟨Z460,(R Z1450 u61 61),Z2488,Z3589⟩,⟨(R u71 Z723 71),(R u96 Z1615 96),(R u50 Z2759 50),Z3837⟩,⟨(R u92 Z995 92),(R u6 Z1909 6),Z2886,(R Z3956 u100 100)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4074,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1229 57),(R Z2302 u61 61),Z3415⟩,⟨(R Z548 u28 28),Z1481,(R u50 Z2551 50),Z3644⟩,⟨Z814,(R u65 Z1679 65),Z2788,Z3877⟩,⟨Z1048,(R u7 Z1962 7),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4011,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1100 70),(R u48 Z2025 48),Z3246⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4117,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1320 u122 122),Z2362,Z3498⟩,⟨(R u6 Z638 6),(R u96 Z1522 96),Z2682,Z3762⟩,⟨Z898,(R u107 Z1783 107),Z2823,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4033,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1142 71),Z2161,(R u96 Z3308 96)⟩,⟨⟨(R u65 Z408 65),Z4157,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u92 Z1411 92),(R u107 Z2421 107),Z3547⟩,⟨(R u70 Z677 70),(R u96 Z1565 96),Z2730,Z3817⟩,⟨Z939,(R Z1874 u5 5),Z2846,Z3937⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4058,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1193,(R u44 Z2237 44),Z3372⟩,⟨Z469,Z1459,(R u57 (R u50 Z2497 50) 57),Z3602⟩,⟨(R u71 Z730 71),(R u96 (R u92 Z1632 92) 96),(R u50 Z2764 50),Z3859⟩,⟨Z1019,(R u6 Z1924 6),Z2903,Z3967⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4079,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u121 Z1249 121),(R (R Z2323 u105 105) u125 125),Z3437⟩,⟨Z584,Z1490,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3665⟩,⟨(R u65 Z834 65),(R u50 Z1696 50),(R Z2801 u114 114),Z3881⟩,⟨(R u6 Z1060 6),(R u7 Z1973 7),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4017,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1110,(R u57 Z2070 57),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4121,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1346 u28 28) u59 59),Z2374,Z3508⟩,⟨(R u6 Z647 6),Z1534,(R (R Z2696 u100 100) u114 114),Z3778⟩,⟨Z905,(R Z1795 u100 100),Z2832,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4042,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1152 71),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3319⟩,⟨⟨Z424,Z4161,Z424,Z424⟩,(R u92 Z1416 92),(R u107 Z2427 107),Z3566⟩,⟨(R u7 Z697 7),(R u96 Z1570 96),(R Z2748 u125 125),Z3824⟩,⟨Z951,Z1886,Z2855,Z3944⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4062,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u96 Z1204 96),(R u48 (R u44 Z2242 44) 48),Z3378⟩,⟨(R Z496 u43 43),Z1466,(R u57 Z2505 57),Z3610⟩,⟨(R Z760 u32 32),(R u1 Z1647 1),Z2768,Z3863⟩,⟨(R Z1028 u5 5),(R u70 Z1940 70),(R u57 Z2926 57),Z3972⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4087,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1257 121),(R (R Z2328 u105 105) u125 125),Z3446⟩,⟨(R Z601 u5 5),(R Z1502 u32 32),(R (R Z2618 u52 52) u59 59),Z3689⟩,⟨Z847,(R u50 Z1707 50),Z2807,Z3885⟩,⟨(R u6 Z1069 6),Z1979,Z3204,(R Z3991 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4023,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1120 7),(R u57 Z2083 57),Z3292⟩,⟨⟨(R u1 Z379 1),Z4136,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1365,(R u48 Z2385 48),Z3515⟩,⟨Z656,Z1552,Z2703,Z3786⟩,⟨Z919,Z1812,Z2836,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4046,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1158,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3328⟩,⟨⟨Z440,Z4165,Z440,Z440⟩,(R u96 (R u92 Z1420 92) 96),(R u48 (R u44 Z2440 44) 48),Z3572⟩,⟨(R u7 Z704 7),Z1575,Z2753,Z3829⟩,⟨(R (R Z975 u28 28) u52 52),Z1895,(R (R Z2881 u52 52) u64 64),Z3948⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4068,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1220 57),(R Z2297 u61 61),Z3385⟩,⟨(R u107 Z516 107),(R Z1477 u125 125),(R u121 Z2531 121),Z3632⟩,⟨(R u1 Z798 1),(R u1 Z1659 1),Z2781,Z3873⟩,⟨Z1037,(R u70 Z1949 70),(R u121 Z2943 121),Z3976⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4104 u100 100),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1263,(R u48 Z2332 48),Z3472⟩,⟨Z612,(R u96 Z1510 96),Z2639,Z3706⟩,⟨(R u50 Z858 50),(R (R Z1742 u100 100) u114 114),Z2812,Z3901⟩,⟨(R u6 Z1076 6),(R u71 Z1997 71),(R (R Z3209 u122 122) u125 125),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4007,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u70 Z1093 70),(R u71 Z2004 71),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4111 u100 100),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1292 u28 28) u58 58),(R u48 Z2345 48),Z3486⟩,⟨(R Z627 u69 69),Z1516,(R Z2646 u123 123),Z3737⟩,⟨(R Z895 u114 114),Z1749,Z2818,Z3907⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4030,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1129 7),(R u44 Z2128 44),Z3301⟩,⟨⟨(R u65 Z399 65),Z4154,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 (R u92 Z1407 92) 96),Z2398,Z3524⟩,⟨(R u70 Z670 70),(R u96 Z1562 96),(R Z2726 u61 61),Z3803⟩,⟨Z931,Z1864,Z2843,Z3934⟩⟩,⟨⟨⟨Z163,Z4052,Z163,Z163⟩,(R Z1187 u32 32),(R u48 (R u44 Z2234 44) 48),Z3341⟩,⟨Z463,(R Z1451 u61 61),(R u57 (R u50 Z2490 50) 57),Z3591⟩,⟨(R u71 Z726 71),(R u96 Z1617 96),(R u50 Z2760 50),Z3839⟩,⟨Z1000,(R u6 Z1912 6),Z2890,Z3957⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4075,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1231 57),Z2304,Z3417⟩,⟨(R u92 Z556 92),Z1486,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3645⟩,⟨(R u65 Z824 65),(R u65 Z1682 65),Z2793,Z3878⟩,⟨(R Z1051 u69 69),(R u7 Z1965 7),Z3158,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4014,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1102 70),(R u48 Z2028 48),Z3247⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4118,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1322,Z2363,Z3500⟩,⟨(R u6 Z641 6),(R u96 Z1523 96),Z2691,Z3763⟩,⟨Z900,Z1784,Z2824,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4036 u100 100),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1146 71),(R (R (R Z2164 u105 105) u108 108) u122 122),(R Z3311 u112 112)⟩,⟨⟨(R u65 Z411 65),Z4158,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u96 (R u92 Z1412 92) 96),Z2422,Z3550⟩,⟨(R u70 Z679 70),(R u96 Z1566 96),Z2736,Z3818⟩,⟨Z942,(R Z1875 u5 5),Z2847,Z3938⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4059,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u96 Z1194 96),(R u44 Z2238 44),Z3373⟩,⟨Z474,Z1460,(R u57 Z2499 57),Z3603⟩,⟨(R u71 Z732 71),(R u96 Z1637 96),(R u50 Z2765 50),Z3860⟩,⟨Z1022,(R u6 Z1925 6),Z2906,Z3968⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4084,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u121 Z1251 121),(R (R Z2325 u105 105) u125 125),Z3441⟩,⟨Z590,Z1491,Z2594,Z3668⟩,⟨(R u65 Z837 65),(R u50 Z1699 50),(R Z2802 u114 114),Z3882⟩,⟨(R u6 Z1063 6),(R u7 Z1974 7),(R (R (R Z3181 u58 58) u61 61) u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4018,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1113 7),(R u57 Z2072 57),(R Z3262 u123 123)⟩,⟨⟨Z368,Z4122,Z368,Z368⟩,(R Z1348 u59 59),(R Z2379 u112 112),Z3509⟩,⟨(R u6 Z650 6),Z1547,(R (R Z2697 u100 100) u114 114),Z3780⟩,⟨Z907,Z1800,Z2833,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4043,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1153 71),(R (R Z2168 u105 105) u122 122),Z3320⟩,⟨⟨Z431,Z4162,Z431,Z431⟩,(R u92 Z1417 92),(R Z2432 u112 112),Z3568⟩,⟨(R u7 Z700 7),Z1571,(R Z2750 u125 125),Z3826⟩,⟨Z952,Z1889,Z2857,Z3945⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4063,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u96 Z1207 96),(R u44 (R Z2247 u43 43) 44),Z3380⟩,⟨(R u107 Z504 107),Z1468,(R u121 Z2525 121),Z3611⟩,⟨(R Z787 u112 112),(R u1 Z1649 1),(R u50 Z2770 50),Z3864⟩,⟨Z1032,(R u70 Z1941 70),(R u57 Z2927 57),Z3973⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4088,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1258 121),Z2329,Z3451⟩,⟨(R Z602 u5 5),(R Z1505 u32 32),Z2623,Z3690⟩,⟨(R u50 Z849 50),(R u50 Z1710 50),Z2808,Z3896⟩,⟨(R u6 Z1071 6),(R u71 Z1988 71),(R (R Z3205 u122 122) u125 125),(R Z3992 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4026,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1122 7),(R Z2086 u43 43),(R u96 Z3294 96)⟩,⟨⟨(R u1 Z383 1),Z4137,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1374 u123 123),(R u48 Z2386 48),Z3517⟩,⟨(R u70 Z661 70),Z1553,Z2713,Z3787⟩,⟨Z921,(R u44 Z1814 44),Z2838,Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4047,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1163,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3331⟩,⟨⟨Z443,Z4166,Z443,Z443⟩,(R u92 Z1421 92),(R u48 (R u44 Z2442 44) 48),Z3574⟩,⟨(R u7 Z706 7),Z1576,(R u50 Z2754 50),Z3830⟩,⟨(R (R Z976 u28 28) u52 52),(R Z1900 u69 69),(R Z2883 u64 64),Z3949⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4071,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 Z1223 57),(R Z2299 u61 61),Z3386⟩,⟨(R u107 Z519 107),(R Z1478 u125 125),(R u121 Z2532 121),Z3633⟩,⟨(R u1 Z804 1),(R u65 Z1670 65),Z2782,Z3874⟩,⟨Z1039,(R u70 Z1950 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z3978⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4107 u100 100),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1269,(R u48 Z2333 48),Z3473⟩,⟨Z616,(R u96 Z1511 96),(R Z2641 u123 123),Z3710⟩,⟨(R u50 Z860 50),(R (R Z1743 u100 100) u114 114),Z2813,Z3903⟩,⟨(R u6 Z1077 6),(R u71 Z1999 71),Z3211,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4009,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u70 Z1097 70),Z2011,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4112 u100 100),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1293 u28 28) u58 58),Z2360,Z3489⟩,⟨(R Z628 u69 69),Z1517,Z2678,Z3756⟩,⟨(R Z896 u114 114),Z1752,Z2820,Z3908⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4031,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1130 7),(R u44 Z2132 44),(R u96 Z3303 96)⟩,⟨⟨(R u65 Z402 65),Z4155,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u96 (R u92 Z1408 92) 96),(R u107 Z2419 107),Z3545⟩,⟨(R u70 Z674 70),(R u96 Z1563 96),Z2727,Z3805⟩,⟨Z935,Z1866,Z2844,Z3935⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4054,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1189 u32 32),(R u48 (R u44 Z2235 44) 48),Z3351⟩,⟨Z466,(R Z1453 u61 61),(R u57 (R u50 Z2493 50) 57),Z3593⟩,⟨(R u71 Z727 71),(R u96 (R u92 Z1620 92) 96),Z2761,Z3854⟩,⟨Z1004,(R u6 Z1915 6),Z2896,Z3958⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4076,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1234 57),Z2306,Z3424⟩,⟨(R Z575 u108 108),Z1487,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3651⟩,⟨(R u65 Z830 65),(R Z1687 u105 105),Z2794,Z3879⟩,⟨(R Z1053 u69 69),(R u7 Z1967 7),Z3178,Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4015,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1103 70),Z2034,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4119,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1344 u28 28) u59 59),Z2365,Z3501⟩,⟨(R u6 Z642 6),Z1525,(R (R Z2694 u100 100) u114 114),Z3775⟩,⟨Z902,(R u107 Z1786 107),Z2829,Z3917⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4037,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1148 71),(R (R Z2165 u105 105) u108 108),Z3317⟩,⟨⟨(R Z417 u105 105),Z4159,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u96 (R u92 Z1413 92) 96),Z2424,Z3563⟩,⟨Z686,(R u96 Z1567 96),Z2739,Z3820⟩,⟨Z945,Z1881,Z2849,Z3941⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4060,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1196,(R u48 (R u44 Z2240 44) 48),Z3375⟩,⟨Z477,Z1462,(R u57 Z2502 57),Z3606⟩,⟨(R u48 Z743 48),Z1640,(R u50 Z2766 50),Z3861⟩,⟨(R Z1025 u5 5),(R u70 Z1935 70),Z2908,Z3969⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4085,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 Z1252 121),(R Z2326 u125 125),Z3443⟩,⟨Z596,Z1499,(R (R Z2615 u52 52) u59 59),Z3670⟩,⟨Z840,(R u50 Z1701 50),(R Z2805 u114 114),Z3883⟩,⟨(R u6 Z1065 6),(R u7 Z1976 7),Z3198,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4020 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1116 7),(R u57 Z2074 57),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z373 1),Z4134,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u92 Z1356 92),Z2382,Z3510⟩,⟨(R u6 Z651 6),Z1549,(R (R Z2699 u100 100) u114 114),Z3783⟩,⟨Z913,(R u44 Z1801 44),Z2834,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4044,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1155 71),(R (R Z2169 u108 108) u122 122),Z3321⟩,⟨⟨Z433,Z4163,Z433,Z433⟩,(R u96 (R u92 Z1418 92) 96),(R u48 (R u44 Z2436 44) 48),Z3569⟩,⟨(R u7 Z701 7),Z1572,(R Z2751 u125 125),Z3827⟩,⟨(R (R Z973 u28 28) u52 52),Z1890,Z2859,Z3946⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4065 u100 100),(R u6 Z263 6),(R u6 Z263 6)⟩,Z1212,Z2276,Z3382⟩,⟨(R u107 Z507 107),Z1471,(R u121 Z2528 121),Z3613⟩,⟨Z792,(R u1 Z1655 1),(R u50 Z2771 50),Z3866⟩,⟨Z1034,(R u70 Z1944 70),(R u57 Z2928 57),Z3974⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4089,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1260 121),(R u48 Z2330 48),Z3458⟩,⟨Z609,(R u96 Z1508 96),Z2626,Z3701⟩,⟨(R u50 Z854 50),Z1715,Z2810,Z3897⟩,⟨(R u6 Z1073 6),(R u71 Z1991 71),(R (R Z3206 u122 122) u125 125),Z3993⟩⟩⟩,⟨⟨⟨⟨Z35,Z4027,Z35,Z35⟩,(R u7 Z1124 7),Z2117,Z3295⟩,⟨⟨(R u1 Z385 1),Z4138,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u96 (R u92 Z1402 92) 96),(R u48 Z2390 48),Z3519⟩,⟨(R u70 Z664 70),(R Z1555 u32 32),(R Z2721 u61 61),Z3789⟩,⟨Z924,Z1852,Z2839,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4048,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1170,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3333⟩,⟨⟨Z451,Z4167,Z451,Z451⟩,Z1428,(R u48 (R u44 Z2448 44) 48),Z3575⟩,⟨(R u71 Z714 71),Z1578,Z2755,Z3833⟩,⟨(R (R Z977 u28 28) u52 52),(R Z1901 u69 69),(R (R Z2884 u52 52) u64 64),Z3950⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4072,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1225 57),(R Z2300 u61 61),Z3388⟩,⟨Z521,(R Z1479 u125 125),(R Z2537 u114 114),Z3635⟩,⟨(R u1 Z806 1),(R u65 Z1673 65),Z2783,Z3875⟩,⟨Z1041,(R u70 Z1951 70),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3979⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4108 u100 100),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1274,Z2339,Z3477⟩,⟨Z618,Z1512,(R Z2642 u123 123),Z3725⟩,⟨(R u50 Z863 50),(R Z1744 u114 114),Z2814,Z3904⟩,⟨(R u70 Z1086 70),(R u71 Z2000 71),Z3231,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4010,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u70 Z1099 70),(R u48 Z2019 48),Z3245⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4114,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1294 u58 58),Z2361,Z3491⟩,⟨Z633,(R u96 Z1520 96),Z2680,Z3759⟩,⟨(R Z897 u114 114),(R Z1768 u43 43),Z2821,Z3910⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4032,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1139 71),(R Z2142 u58 58),(R u96 Z3305 96)⟩,⟨⟨(R u65 Z405 65),Z4156,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u92 Z1410 92),(R u107 Z2420 107),Z3546⟩,⟨(R u70 Z676 70),(R u96 Z1564 96),Z2729,Z3806⟩,⟨Z937,Z1869,Z2845,Z3936⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4057,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u96 Z1191 96),(R u48 (R u44 Z2236 44) 48),Z3352⟩,⟨Z468,(R Z1454 u61 61),(R u57 (R u50 Z2496 50) 57),Z3598⟩,⟨(R u71 Z729 71),(R u96 (R u92 Z1626 92) 96),Z2762,Z3858⟩,⟨Z1013,(R u6 Z1923 6),Z2898,Z3961⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4078 u100 100),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 Z1246 121),Z2317,Z3427⟩,⟨Z580,Z1488,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3661⟩,⟨(R u65 Z832 65),Z1693,(R Z2800 u114 114),Z3880⟩,⟨Z1057,(R u7 Z1968 7),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1105,(R (R Z2059 u100 100) u112 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4120,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1345 u28 28) u59 59),Z2372,Z3505⟩,⟨(R u6 Z644 6),Z1526,(R Z2695 u114 114),Z3776⟩,⟨Z903,(R u107 Z1789 107),Z2830,Z3918⟩⟩,⟨⟨⟨Z88,Z4039,Z88,Z88⟩,(R u71 Z1150 71),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3318⟩,⟨⟨Z421,Z4160,Z421,Z421⟩,(R u96 (R u92 Z1414 92) 96),(R u107 Z2425 107),Z3564⟩,⟨(R u7 Z694 7),(R u96 Z1569 96),(R Z2747 u125 125),Z3823⟩,⟨Z947,Z1884,Z2850,Z3943⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4061,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u96 Z1198 96),(R u48 (R u44 Z2241 44) 48),Z3376⟩,⟨Z480,Z1465,(R u57 Z2503 57),Z3608⟩,⟨(R u48 Z752 48),(R u1 Z1644 1),Z2767,Z3862⟩,⟨(R Z1027 u5 5),(R u70 Z1938 70),Z2909,Z3970⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4086,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u121 Z1255 121),(R (R Z2327 u105 105) u125 125),Z3445⟩,⟨Z599,Z1500,(R (R Z2616 u52 52) u59 59),Z3684⟩,⟨Z845,(R u50 Z1705 50),Z2806,Z3884⟩,⟨(R u6 Z1067 6),(R u7 Z1978 7),Z3200,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4021,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1118 7),(R u57 Z2081 57),Z3291⟩,⟨⟨(R u1 Z377 1),Z4135,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1362,(R u48 Z2384 48),Z3512⟩,⟨(R u6 Z653 6),Z1550,Z2700,Z3784⟩,⟨Z916,(R u44 Z1804 44),Z2835,Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4045,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1156 71),(R u107 Z2214 107),Z3327⟩,⟨⟨Z437,Z4164,Z437,Z437⟩,(R u96 (R u92 Z1419 92) 96),(R u48 Z2437 48),Z3570⟩,⟨(R u7 Z703 7),Z1573,(R Z2752 u125 125),Z3828⟩,⟨(R Z974 u52 52),Z1892,(R (R Z2880 u52 52) u64 64),Z3947⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4066,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1216,Z2283,Z3384⟩,⟨(R u107 Z510 107),(R Z1476 u125 125),(R u121 Z2529 121),Z3620⟩,⟨(R u1 Z795 1),(R u1 Z1658 1),Z2777,Z3868⟩,⟨Z1035,(R u70 Z1946 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3975⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4102 u100 100),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1261 121),(R u48 Z2331 48),Z3470⟩,⟨Z610,(R u96 Z1509 96),Z2633,Z3703⟩,⟨Z856,Z1724,Z2811,Z3898⟩,⟨(R u6 Z1074 6),(R u71 Z1993 71),(R (R Z3207 u122 122) u125 125),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4028,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1126 7),(R u44 Z2121 44),(R u96 Z3297 96)⟩,⟨⟨(R u1 Z386 1),Z4139,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u92 Z1405 92),(R u48 Z2392 48),Z3521⟩,⟨(R u70 Z667 70),(R Z1558 u32 32),(R Z2722 u61 61),Z3792⟩,⟨Z925,Z1858,Z2840,Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4049,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1176,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3335⟩,⟨Z457,Z1431,(R (R u48 Z2459 48) u64 64),Z3579⟩,⟨(R u71 Z721 71),Z1579,(R u50 Z2758 50),Z3835⟩,⟨Z981,Z1905,(R (R Z2885 u52 52) u64 64),(R Z3955 u100 100)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4073,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1226 57),(R Z2301 u61 61),Z3390⟩,⟨Z527,(R Z1480 u125 125),(R u50 Z2548 50),Z3641⟩,⟨(R u1 Z811 1),(R u65 Z1676 65),Z2787,Z3876⟩,⟨Z1045,Z1958,(R u92 Z3096 92),Z3980⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4109 u100 100),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1275,(R u48 Z2341 48),Z3479⟩,⟨Z622,Z1513,(R Z2644 u123 123),Z3733⟩,⟨Z866,(R (R Z1745 u100 100) u114 114),Z2815,Z3905⟩,⟨(R u70 Z1089 70),(R u71 Z2002 71),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
