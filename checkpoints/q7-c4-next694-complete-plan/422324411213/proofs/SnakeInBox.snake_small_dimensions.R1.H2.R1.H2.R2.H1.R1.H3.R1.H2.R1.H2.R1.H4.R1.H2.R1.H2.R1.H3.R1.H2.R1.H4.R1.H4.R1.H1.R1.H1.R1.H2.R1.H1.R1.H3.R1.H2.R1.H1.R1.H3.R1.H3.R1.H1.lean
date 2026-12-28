import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2193973 : Store4 := (node (node (node (node (node (lf 286739) (lf 105015911211163) (lf 61029808136231) (lf 126455112319016)) (node (lf 120409073868947) (lf 112713432342723) (lf 7584210991) (lf 120409073868947)) (node (lf 56628003282983) (lf 7449747535) (lf 139104060407996) (lf 56628003282983)) (node (lf 12819226795) (lf 122610245066907) (lf 3318163) (lf 12819226795))) (node (node (lf 1679533) (lf 139100906021037) (lf 128108608430249) (lf 109963645616186)) (node (lf 14832345237) (lf 127008023109831) (lf 1080995317913600174) (lf 14832345237)) (node (lf 101716705222793) (lf 14027448525) (lf 3482023) (lf 101716705222793)) (node (lf 132504104607919) (lf 139103053766861) (lf 3309935) (lf 132504104607919))) (node (node (lf 7748434236364146507923) (lf 106115691405487) (lf 131407546245323) (lf 119860189937736)) (node (lf 12819095703) (lf 1044949476249747592) (lf 1085498367919587536) (lf 12819095703)) (node (lf 129204361715875) (lf 14698569923) (lf 3195163) (lf 129204361715875)) (node (lf 3422871575) (lf 14967038111) (lf 3539321) (lf 3422871575))) (node (node (lf 101715631349911) (lf 869299194305118368) (lf 132507057873101) (lf 136355146301546)) (node (lf 11208532131) (lf 7315497035) (lf 25233924152) (lf 11208532131)) (node (lf 12684992677) (lf 991319) (lf 3375425) (lf 12684992677)) (node (lf 136901614182553) (lf 876643) (lf 1245208) (lf 136901614182553)))) (node (node (node (lf 1597587) (lf 855787295844155546) (lf 128108608643271) (lf 138549740404776)) (node (lf 1946378261) (lf 13691846853) (lf 7449927759) (lf 1946378261)) (node (lf 127004935774371) (lf 14027448519) (lf 25636487230) (lf 127004935774371)) (node (lf 16040583343) (lf 999920078253867162) (lf 3424613) (lf 16040583343))) (node (node (lf 1433759) (lf 864795044787617948) (lf 136904835670185) (lf 131953878499386)) (node (lf 4228112411) (lf 1646665) (lf 1657386792662171728) (lf 4228112411)) (node (lf 8560118009301034123400) (lf 132505178579145) (lf 3195149) (lf 8560118009301034123400)) (node (lf 864788446912544936) (lf 1135028616763637916) (lf 3457393) (lf 864788446912544936))) (node (node (lf 10470228117) (lf 105565935485086) (lf 1071986469458690250) (lf 136352864600136)) (node (lf 1297054836638056472) (lf 58829979607107) (lf 1085497268139327664) (lf 1297054836638056472)) (node (lf 1053937981860438178) (lf 1531274456344330260) (lf 3162411) (lf 1053937981860438178)) (node (lf 1396149972701069334) (lf 14967087313) (lf 3391869) (lf 1396149972701069334))) (node (node (lf 828750302635278472) (lf 13356277955) (lf 139104396091597) (lf 138555109113976)) (node (lf 15235113123) (lf 14027432139) (lf 16712106168) (lf 15235113123)) (node (lf 1433647) (lf 8120885273) (lf 3547567) (lf 1433647)) (node (lf 34638710399027) (lf 15772475619) (lf 117657945423896) (lf 34638710399027)))) (node (node (node (lf 110512261243017) (lf 68723839311931) (lf 1044962122311188646) (lf 1753174)) (node (lf 10805813403) (lf 118210990497987) (lf 132507192090831) (lf 10805813403)) (node (lf 26940786663461) (lf 14966972619) (lf 3162371) (lf 26940786663461)) (node (lf 62126769446957) (lf 1810525) (lf 3424615) (lf 62126769446957))) (node (node (lf 1812111379) (lf 4362592315) (lf 1117020816129196200) (lf 117660629778496)) (node (lf 6375858207) (lf 110514274869385) (lf 1657386792527724592) (lf 6375858207)) (node (lf 10994736874783114616866) (lf 1728595) (lf 3211535) (lf 10994736874783114616866)) (node (lf 483379) (lf 6376087583) (lf 3424627) (lf 483379))) (node (node (lf 87421443301523) (lf 11806208975238511067168) (lf 1071985919098699946) (lf 131955757547606)) (node (lf 106113677893785) (lf 129207314784459) (lf 2007251) (lf 106113677893785)) (node (lf 4094009381) (lf 12617996332616565440534) (lf 3359031) (lf 4094009381)) (node (lf 8120705081) (lf 14899970256) (lf 3539325) (lf 8120705081))) (node (node (lf 10404224882845128286226) (lf 15235342531) (lf 1080994218401956012) (lf 10404224882845128286226)) (node (lf 3020234789) (lf 14027432133) (lf 208915598770268) (lf 3020234789)) (node (lf 4228243495) (lf 8120770585) (lf 3391829) (lf 4228243495)) (node (lf 11584834534455804051498) (lf 15772442787) (lf 131951596797976) (lf 11584834534455804051498)))) (node (node (node (lf 368669) (lf 11658630518499585654812) (lf 132506789404873) (lf 1966192)) (node (lf 10805813397) (lf 127008023060679) (lf 131407411994831) (lf 10805813397)) (node (lf 101716168335497) (lf 16040845519) (lf 3227907) (lf 101716168335497)) (node (lf 106114751783085) (lf 8389369885) (lf 3441003) (lf 106114751783085))) (node (node (lf 10403094675) (lf 516155) (lf 61030076801067) (lf 131954281152576)) (node (lf 14966595743) (lf 128106595131529) (lf 132507192074417) (lf 14966595743)) (node (lf 102815948431523) (lf 679955) (lf 3326223) (lf 102815948431523)) (node (lf 3959840787) (lf 14967070935) (lf 3408249) (lf 3959840787))) (node (node (lf 86871620378770) (lf 106115557105825) (lf 8389533805) (lf 131956831289446)) (node (lf 864779649745649816) (lf 981897982156300482) (lf 1728691) (lf 864779649745649816)) (node (lf 12684992683) (lf 118211594469526) (lf 3522871) (lf 12684992683)) (node (lf 66524816023593) (lf 14899871904) (lf 3441023) (lf 66524816023593))) (node (node (lf 120409073885339) (lf 565315) (lf 62129856929895) (lf 120409073885339)) (node (lf 11544076450) (lf 15906480325) (lf 139104127525053) (lf 11544076450)) (node (lf 11879702695) (lf 12765561280206010400794) (lf 3391835) (lf 11879702695)) (node (lf 105016045559963) (lf 195719646969892) (lf 102265856147496) (lf 105016045559963))))) (node (node (node (node (lf 548883) (lf 102816351084699) (lf 1612349146651181126) (lf 128654135607336)) (node (lf 837756402579759250) (lf 112163609419970) (lf 7449960551) (lf 837756402579759250)) (node (lf 6912548903) (lf 7449731147) (lf 1139544861982818492) (lf 6912548903)) (node (lf 16040452267) (lf 122610245001371) (lf 3342687) (lf 16040452267))) (node (node (lf 13691617436) (lf 139100906021021) (lf 136905372803273) (lf 117660227125306)) (node (lf 14832607389) (lf 963883583378350274) (lf 1080995317645164718) (lf 14832607389)) (node (lf 128105521225897) (lf 14027448521) (lf 3547567) (lf 128105521225897)) (node (lf 106114751766697) (lf 139103053766813) (lf 3375473) (lf 106114751766697))) (node (node (lf 1243008891927830546) (lf 106115691405471) (lf 130307900137643) (lf 126457259802696)) (node (lf 14966579351) (lf 1044949476249731208) (lf 1085498367919587504) (lf 14966579351)) (node (lf 129205167055019) (lf 14698569875) (lf 3277089) (lf 129205167055019)) (node (lf 1396149973103820838) (lf 122610245099727) (lf 3187075) (lf 1396149973103820838))) (node (node (lf 101715631349897) (lf 869299194305052832) (lf 132507057873069) (lf 138554169589866)) (node (lf 11476967587) (lf 5436448837) (lf 136905641238713) (lf 11476967587)) (node (lf 15906218149) (lf 712729) (lf 3408193) (lf 15906218149)) (node (lf 105565532782744) (lf 811075) (lf 102264782405656) (lf 105565532782744)))) (node (node (node (lf 1597603) (lf 846779546229620890) (lf 131407277777095) (lf 1523770)) (node (lf 4093878299) (lf 1630279) (lf 7449927727) (lf 4093878299)) (node (lf 127005338443943) (lf 14966989007) (lf 25636356158) (lf 127005338443943)) (node (lf 8781505959783715651750) (lf 999920078253801626) (lf 3457381) (lf 8781505959783715651750))) (node (node (lf 1695903) (lf 1135012671898615964) (lf 1117024664621465800) (lf 136351925076026)) (node (lf 6375596059) (lf 44535120453701) (lf 1657386792662171696) (lf 6375596059)) (node (lf 8560118009301034107016) (lf 16174948557) (lf 3260685) (lf 8560118009301034107016)) (node (lf 1080961229026328744) (lf 1826911) (lf 3482023) (lf 1080961229026328744))) (node (node (lf 1237015) (lf 105015844126878) (lf 1071986469458690218) (lf 138551887888456)) (node (lf 10805829789) (lf 12175328513094859710530) (lf 811059) (lf 10805829789)) (node (lf 1417261) (lf 1761367) (lf 3195179) (lf 1417261)) (node (lf 1515577) (lf 14967087265) (lf 3416479) (lf 1515577))) (node (node (lf 828750302635262088) (lf 13624713411) (lf 139104396091565) (lf 828750302635262088)) (node (lf 8338730055520019054755) (lf 13758980293) (lf 136905574121656) (lf 8338730055520019054755)) (node (lf 4228259887) (lf 991305) (lf 3195211) (lf 4228259887)) (node (lf 33539064487979) (lf 15504007363) (lf 119856968712216) (lf 33539064487979)))) (node (node (node (lf 11275534473) (lf 68723570860077) (lf 1071984270166769830) (lf 1785946)) (node (lf 10537361557) (lf 127007083520195) (lf 132507192090799) (lf 10537361557)) (node (lf 31338833174565) (lf 16040714443) (lf 3187075) (lf 31338833174565)) (node (lf 62126769446953) (lf 6241869901) (lf 3457383) (lf 62126769446953))) (node (node (lf 1812127763) (lf 532543) (lf 1117024664621220008) (lf 119859653066816)) (node (lf 10805829787) (lf 128107132035271) (lf 132507192107217) (lf 10805829787)) (node (lf 96218878664867) (lf 712787) (lf 3244303) (lf 96218878664867)) (node (lf 417827) (lf 6376054863) (lf 3473779) (lf 417827))) (node (node (lf 118207768879251) (lf 106115691421857) (lf 1941613) (lf 136353804124246)) (node (lf 10805813401) (lf 120410416439491) (lf 2007219) (lf 10805813401)) (node (lf 7315365933) (lf 122609976631495) (lf 3408183) (lf 7315365933)) (node (lf 3825541145) (lf 122060556337312) (lf 3359103) (lf 3825541145))) (node (node (lf 102815008792731) (lf 15235375299) (lf 1135037413930401964) (lf 102815008792731)) (node (lf 1315075283132653602) (lf 14832771277) (lf 208915598770236) (lf 1315075283132653602)) (node (lf 7449468967) (lf 1794139) (lf 3424597) (lf 7449468967)) (node (lf 11584834534455804051482) (lf 1053968771877191842) (lf 136349643374616) (lf 11584834534455804051482)))) (node (node (node (lf 147339658756124) (lf 106115557187757) (lf 132506789404841) (lf 2031736)) (node (lf 12684894365) (lf 118211393151171) (lf 131407411994799) (lf 12684894365)) (node (lf 128104984289445) (lf 8781650092566125297862) (lf 3350935) (lf 128104984289445)) (node (lf 132503030849709) (lf 14832853197) (lf 3457387) (lf 132503030849709))) (node (node (lf 10403111059) (lf 4228341807) (lf 13355938164705535475786) (lf 136352327729216)) (node (lf 10671579287) (lf 1044949476249747652) (lf 132507057856721) (lf 10671579287)) (node (lf 129204227498147) (lf 14698602707) (lf 3195157) (lf 129204227498147)) (node (lf 12550824099) (lf 14967070927) (lf 3424633) (lf 12550824099))) (node (node (lf 117658348617879) (lf 106115288670369) (lf 8389501005) (lf 136354877866086)) (node (lf 1335331) (lf 1053955576194228418) (lf 134155586912434) (lf 1335331)) (node (lf 15906218155) (lf 122060220711062) (lf 3359035) (lf 15906218155)) (node (lf 106115288604825) (lf 14765654176) (lf 3473791) (lf 106115288604825))) (node (node (lf 102815008776339) (lf 5167980613) (lf 7584211051) (lf 102815008776339)) (node (lf 11544101029) (lf 15906611405) (lf 139104597410012) (lf 11544101029)) (node (lf 12819243183) (lf 122610379350219) (lf 3440987) (lf 12819243183)) (node (lf 103916399648923) (lf 195720318058532) (lf 105564391079976) (lf 103916399648923))))) (node (node (node (node (lf 141841429446674) (lf 855787295844221098) (lf 1612349146651181094) (lf 131952670539816)) (node (lf 981871590655615122) (lf 13423386818) (lf 7449960527) (lf 981871590655615122)) (node (lf 6912598055) (lf 6375989319) (lf 7449862207) (lf 6912598055)) (node (lf 12819226791) (lf 120410684874907) (lf 3375461) (lf 12819226791))) (node (node (lf 385055) (lf 139101174472877) (lf 136905372803241) (lf 126456320278586)) (node (lf 1302559) (lf 1035941177416278210) (lf 1076488969238724782) (lf 1302559)) (node (lf 6789194545579406164104) (lf 16174948559) (lf 3383707) (lf 6789194545579406164104)) (node (lf 132504104607917) (lf 16980353229) (lf 3408241) (lf 132504104607917))) (node (node (lf 86321931657363) (lf 105565935583406) (lf 131407411765419) (lf 128656283091016)) (node (lf 14966841503) (lf 1663051) (lf 1085498367919390896) (lf 14966841503)) (node (lf 129205167022243) (lf 680005) (lf 3309861) (lf 129205167022243)) (node (lf 1396149973103820822) (lf 122610245099679) (lf 3219847) (lf 1396149973103820822))) (node (node (lf 720660063086346376) (lf 869299194036617376) (lf 139104127639757) (lf 136355548954736)) (node (lf 11476983971) (lf 6241787981) (lf 16712106216) (lf 11476983971)) (node (lf 15906349229) (lf 8120885321) (lf 3440961) (lf 15906349229)) (node (lf 136351858360472) (lf 811043) (lf 105563317338136) (lf 136351858360472)))) (node (node (node (lf 13020446866) (lf 855786745484361882) (lf 1071984270166999238) (lf 1572928)) (node (lf 4093911069) (lf 56629748359235) (lf 110620845065368920025317422) (lf 4093911069)) (node (lf 127005338427555) (lf 16040730831) (lf 210014103650366) (lf 127005338427555)) (node (lf 1450033) (lf 990912328639266970) (lf 3359079) (lf 1450033))) (node (node (lf 1695919) (lf 1564735) (lf 1117024664621465768) (lf 138550948364346)) (node (lf 4228112407) (lf 5436416071) (lf 13577312605488510795824) (lf 4228112407)) (node (lf 1400875) (lf 16174948553) (lf 3293453) (lf 1400875)) (node (lf 1080969475564880044) (lf 6376087639) (lf 3359091) (lf 1080969475564880044))) (node (node (lf 5838675991) (lf 1581121) (lf 1071986469458493610) (lf 126458199326806)) (node (lf 10805829785) (lf 120410416455883) (lf 203416228479026) (lf 10805829785)) (node (lf 4094009387) (lf 6376054807) (lf 3309867) (lf 4094009387)) (node (lf 4362543145) (lf 14966988961) (lf 3441021) (lf 4362543145))) (node (node (lf 1269787) (lf 15235326147) (lf 1135039063399416012) (lf 1269787)) (node (lf 1351717) (lf 14832738507) (lf 16712007864) (lf 1351717)) (node (lf 4228243499) (lf 598041) (lf 3178833) (lf 4228243499)) (node (lf 34638576115755) (lf 15504007331) (lf 126454038577176) (lf 34638576115755)))) (node (node (node (lf 13423018121) (lf 68723839311917) (lf 1071983720075411622) (lf 1884262)) (node (lf 12684861595) (lf 118211393167559) (lf 132507192058063) (lf 12684861595)) (node (lf 10920724719606218145800) (lf 14966972615) (lf 3195139) (lf 10920724719606218145800)) (node (lf 11216124826914795126824) (lf 8389369947) (lf 3359083) (lf 11216124826914795126824))) (node (node (lf 5570224147) (lf 4362592303) (lf 1925227) (lf 126456722931776)) (node (lf 10805829783) (lf 114912455614601) (lf 132507192107185) (lf 10805829783)) (node (lf 102816082665643) (lf 745555) (lf 3260687) (lf 102816082665643)) (node (lf 417811) (lf 6376054815) (lf 3252619) (lf 417811))) (node (node (lf 118208171548823) (lf 106115691389089) (lf 7584194667) (lf 138552827412566)) (node (lf 12953329821) (lf 129207314800843) (lf 1859795) (lf 12953329821)) (node (lf 11879686315) (lf 122060220809414) (lf 3424567) (lf 11879686315)) (node (lf 8120639529) (lf 14899970208) (lf 3383707) (lf 8120639529))) (node (node (lf 120407194837147) (lf 8338874188302428700867) (lf 1135039063399170220) (lf 120407194837147)) (node (lf 94569275629730) (lf 15906513101) (lf 208915598639164) (lf 94569275629730)) (node (lf 7449600047) (lf 12765570287955625001034) (lf 3424599) (lf 7449600047)) (node (lf 11584834534455803985946) (lf 195720318304324) (lf 138548666662936) (lf 11584834534455803985946)))) (node (node (node (lf 1417373) (lf 106115557187741) (lf 136904835915977) (lf 2064508)) (node (lf 14832378013) (lf 127007486173379) (lf 1080995317913796814) (lf 14832378013)) (node (lf 101716168319113) (lf 1712209) (lf 3416479) (lf 101716168319113)) (node (lf 106114751783081) (lf 16980353243) (lf 3211631) (lf 106114751783081))) (node (node (lf 12013756563) (lf 516143) (lf 13355938164705535475754) (lf 138551351017536)) (node (lf 12819095707) (lf 936859236700815496) (lf 132507057856689) (lf 12819095707)) (node (lf 129205167038635) (lf 14430134467) (lf 3277077) (lf 129205167038635)) (node (lf 12550824083) (lf 14967070879) (lf 3449251) (lf 12550824083))) (node (node (lf 117658348609682) (lf 7121298999747529801888) (lf 8389500973) (lf 138553901154406)) (node (lf 2617548835) (lf 1053962173398221003) (lf 16980582645) (lf 2617548835)) (node (lf 12685025453) (lf 999917328870719638) (lf 3391803) (lf 12685025453)) (node (lf 136902151184553) (lf 1859683) (lf 3539327) (lf 136902151184553))) (node (node (lf 120407194820755) (lf 598085) (lf 7584211047) (lf 120407194820755)) (node (lf 1368103) (lf 8707854109071898132676) (lf 139104597409980) (lf 1368103)) (node (lf 16040468655) (lf 122610379350171) (lf 3211615) (lf 16040468655)) (node (lf 103916399583387) (lf 1892455) (lf 109962437656616) (lf 103916399583387))))) (node (node (node (node (lf 1335443) (lf 855787295844221082) (lf 1612345298024710182) (lf 136350717116456)) (node (lf 1286173) (lf 13691822274) (lf 7449960495) (lf 1286173)) (node (lf 96218610196643) (lf 7449862223) (lf 25636487262) (lf 96218610196643)) (node (lf 16040452263) (lf 999920078253867210) (lf 3391845) (lf 16040452263))) (node (node (lf 148439304618014) (lf 139101174472861) (lf 132506789159081) (lf 128655343566906)) (node (lf 6375612447) (lf 1035945575865442498) (lf 1974385) (lf 6375612447)) (node (lf 8560081976655523119240) (lf 14027432137) (lf 3178765) (lf 8560081976655523119240)) (node (lf 132504104607913) (lf 16980353181) (lf 3441009) (lf 132504104607913))) (node (node (lf 10470203538) (lf 105565935583390) (lf 129207851638955) (lf 131954818023496)) (node (lf 8191210140627843104918) (lf 58829979639883) (lf 1085498367650955440) (lf 8191210140627843104918)) (node (lf 837765199746654370) (lf 761925) (lf 3457321) (lf 837765199746654370)) (node (lf 1396149973103722518) (lf 1004422578034032798) (lf 3375485) (lf 1396149973103722518))) (node (node (lf 828746454143238280) (lf 869298094524989600) (lf 139104127639725) (lf 138554572243056)) (node (lf 12013854883) (lf 6241755205) (lf 136905574121656) (lf 12013854883)) (node (lf 8707709976289488486564) (lf 5839069209) (lf 3522881) (lf 8707709976289488486564)) (node (lf 1531963) (lf 7181492323) (lf 109961363914776) (lf 1531963)))) (node (node (node (lf 40134926082057) (lf 1548349) (lf 1071984270166999206) (lf 1638472)) (node (lf 6241624093) (lf 56630687899719) (lf 132507192090855) (lf 6241624093)) (node (lf 95668787273890) (lf 13893198023) (lf 210014103650366) (lf 95668787273890)) (node (lf 62126769446959) (lf 999919527894007962) (lf 3408231) (lf 62126769446959))) (node (node (lf 13825851550) (lf 4362592315) (lf 1080992019110232232) (lf 109964048269376)) (node (lf 6375596055) (lf 128106595147973) (lf 1657386792661942320) (lf 6375596055)) (node (lf 10994520702001000833058) (lf 1080978823360118984) (lf 3162383) (lf 10994520702001000833058)) (node (lf 1466419) (lf 6376087631) (lf 3391859) (lf 1466419))) (node (node (lf 10256777031044749778962) (lf 11806208975238779568176) (lf 1062978719843958954) (lf 128657222615126)) (node (lf 12953329823) (lf 120410282221763) (lf 2007267) (lf 12953329823)) (node (lf 4094042157) (lf 52232641372183) (lf 3309873) (lf 4094042157)) (node (lf 4362543129) (lf 14832771233) (lf 3473789) (lf 4362543129))) (node (node (lf 50031738707987) (lf 13624729795) (lf 1135039063399415980) (lf 50031738707987)) (node (lf 2751766563) (lf 15906480331) (lf 2072701) (lf 2751766563)) (node (lf 7449468971) (lf 991257) (lf 3211601) (lf 7449468971)) (node (lf 34638576115739) (lf 15772442819) (lf 128653061865496) (lf 34638576115739)))) (node (node (node (lf 13423149193) (lf 68723839311901) (lf 136905372803303) (lf 1917034)) (node (lf 14832345243) (lf 127007486189767) (lf 132507192058031) (lf 14832345243)) (node (lf 128104447402149) (lf 16040714439) (lf 3219847) (lf 128104447402149)) (node (lf 97318524526761) (lf 8389369933) (lf 3391851) (lf 97318524526761))) (node (node (lf 10134659219) (lf 4362592287) (lf 61030076801099) (lf 128655746220096)) (node (lf 12819112095) (lf 128107132035269) (lf 132507192074449) (lf 12819112095)) (node (lf 129204361732267) (lf 680003) (lf 3293455) (lf 129204361732267)) (node (lf 3959840803) (lf 12913148743045081579550) (lf 3375481) (lf 3959840803))) (node (node (lf 118208171532435) (lf 106115557171361) (lf 8389501035) (lf 128658296356966)) (node (lf 12953329817) (lf 129207314768067) (lf 1859763) (lf 12953329817)) (node (lf 11611234469) (lf 122060220809366) (lf 3473719) (lf 11611234469)) (node (lf 8120639513) (lf 122060556337312) (lf 3408255) (lf 8120639513))) (node (node (lf 120407060603027) (lf 1613893) (lf 1957999) (lf 120407060603027)) (node (lf 11275640994) (lf 14832738501) (lf 139104664527069) (lf 11275640994)) (node (lf 11879702699) (lf 12765570287955625000986) (lf 3359067) (lf 11879702699)) (node (lf 11584834533905444192282) (lf 195720318304292) (lf 1376296) (lf 11584834533905444192282)))) (node (node (node (lf 1679517) (lf 139101174472891) (lf 136904835915945) (lf 105565599039546)) (node (lf 12684861589) (lf 127008023044291) (lf 1080995317913796782) (lf 12684861589)) (node (lf 128105521160357) (lf 1513254010252525640) (lf 3449251) (lf 128105521160357)) (node (lf 132503030849705) (lf 14832853149) (lf 3285391) (lf 132503030849705))) (node (node (lf 14161240211) (lf 516127) (lf 13355929156955920744490) (lf 117661166649416)) (node (lf 14966579355) (lf 1044945627757707400) (lf 132506789224625) (lf 14966579355)) (node (lf 102816082649251) (lf 14430134419) (lf 3227927) (lf 102816082649251)) (node (lf 4228276247) (lf 14967038159) (lf 3473785) (lf 4228276247))) (node (node (lf 1253401) (lf 869299194305118384) (lf 139104396091627) (lf 131957099724906)) (node (lf 3422904355) (lf 1679437) (lf 16913465589) (lf 3422904355)) (node (lf 15906250925) (lf 712777) (lf 3277117) (lf 15906250925)) (node (lf 136902151184537) (lf 843875) (lf 92369177608216) (lf 136902151184537))) (node (node (lf 120409073901723) (lf 630853) (lf 7584211023) (lf 120409073901723)) (node (lf 2751782947) (lf 6376005711) (lf 139104597278908) (lf 2751782947)) (node (lf 11745452199) (lf 121510733439131) (lf 3277151) (lf 11745452199)) (node (lf 105015911276699) (lf 61029808365607) (lf 117659019165736) (lf 105015911276699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1042335c1d10c19 0x9ac224466d8212 0x147c2e6466f84da 0x9a339c4f10ce3) (w 0xb4c13a46758a62 0x19e614c83548cef 0x8a33dc2390a11 0x154233ec46708ca)) (q (w 0x1a062db867f8baa 0x6c28885c30a4d 0x14440024683800a 0x1a1623c84048a23) (w 0x14a600d85170a51 0x61407545318a62 0x59417780228d0f 0x19f2344c44b08a2))) (q (q (w 0xe84011468b8446 0x1a3e08181c28d1b 0x162a026c04d0389 0x9e41fa46918a42) (w 0x1a5604083888d27 0x155c2c9c5ab0b25 0x161c2e585b88d2f 0x13640fd83888d33)) (q (w 0x1a7617784fa8d37 0xe3234fc4d30409 0x56c01146a185de 0x62401746a385de) (w 0x16562ea85948d4b 0x115c21d46a78b8e 0x123c22846a987c2 0x42420f84108d57)))) (q (q (q (w 0xf8422a843c8d5b 0x1ac60a284508d5f 0x12359c3170d49 0xf8e28b851507c6) (w 0xfda28bc2ed0d39 0x9f41fc469d87be 0x1ade2ea858c8d6b 0x176235cc2990821)) (q (w 0x14942ad46bb8b7a 0x16ec2de85a68ab7 0x1afe2ea85d28d7b 0x1b0e28486c18b6e) (w 0x8a2b8c5cb0ae1 0xcb41ec46c5844a 0x1b261d583568d8f 0x142a28ec51d0b1d))) (q (q (w 0x172c2e446cb8756 0x107c0ee84e68b93 0x151e290854689cf 0x12aa366c21109e9) (w 0x1b3e2e985250b46 0x142a368c1a704c9 0x1502369c5250ba6 0xc1c28445418b8a)) (q (w 0x16dc27046d58a16 0x1b662e985250daf 0x147c2dd46db8a12 0x1b7e26884e48dbb) (w 0x15462a885d50ac1 0x1392370c29906b5 0x1aec28446e38846 0x138423e86c28d77))))) (q (q (q (q (w 0x1b9623580228d87 0xd5a2c3c5cb0b0d 0x1b6428346e78772 0xc0618085068db3) (w 0x1392374c28b0805 0x61401746eb882e 0x1bbe14c840c8ddb 0x1bc61ef847d0809)) (q (w 0x1bce23e83df0805 0x1612372c4690dc9 0x122428346f58d7e 0x1be6040820c8def) (w 0x1b9a37dc45909e1 0x146c29c46e78676 0xc0228dc583004e 0xc8417e42ff85fe))) (q (q (w 0x142429085da8603 0x1adc2c243218b16 0x14e62de85748a43 0xeac2bac2330a15) (w 0x162e35f85c68b07 0x143a37ec50b09e2 0x161423e85250ba6 0x1c0611985088dff)) (q (w 0x1302381c4950819 0x1a2382c4c902fa 0x1a32383c1db01ae 0x304131468d8746) (w 0xe8c0414709816a 0xe3c1c3835d0076 0x894346435d8676 0x13fa385c4fb09fa)))) (q (q (q (w 0x125c263470d844e 0x1c4617b82868e1f 0x10342088497021d 0x11ca389c00b053e) (w 0x1c5617d8023074e 0xf52381c2a10e05 0x103a38bc0d5074e 0x1b1238cc497021a)) (q (w 0xbac14346c5844e 0x168238ec26b0e37 0x9c24685370b02 0x1c7e33985888b43) (w 0x115c278472187ea 0x144628985108e47 0x16ea289c27d07e9 0x149c00d45bb8ce6))) (q (q (w 0x14c629880268a4f 0xfd228ac5c50a29 0x1c961f0867388aa 0x1c9e0e186bb0aa9) (w 0x101a394c45709e5 0x120c202472b8206 0x19c633885888e5b 0x1ca2088c1110955)) (q (w 0x120c201472f8ce2 0x159a399c28f0e63 0xb6c1c745238a46 0x1cd61ce84fe8acf) (w 0x141a39bc3430105 0x64c255473988f6 0x4560c981148e77 0xfce003800907e5)))))) (q (q (q (q (q (w 0x16b629285ad0999 0x164239ec3e90891 0x1d062ec873f8b7a 0x17642aac5bd0aa9) (w 0x8cc2ba87438386 0x101428e85ae8e8b 0x101228ec103099a 0x114c1fa47478206)) (q (w 0x147c2ec85068e93 0xfcc26d451f8b22 0x1ac61f886b087e7 0x13c43a5c58b0a0d) (w 0x1d3e25184488e9b 0x174c3a8c5d50b45 0x138422c85ba8ba7 0x14942e384f08b77))) (q (q (w 0x2042b345258b1a 0x14cc01347538012 0x1d5611885088a67 0x16a23abc2d9089d) (w 0x11dc28445a98b56 0x1d6e36085068eb3 0x8323aec03d0105 0xec2b34447888e)) (q (w 0x15a42ac45678012 0x116429286f28ab3 0x15a62de85888a4b 0xfd22b9c5bd0ae5) (w 0x16262de82770b12 0x1d7e201852107e9 0x14ba3b0c26b05b5 0xf8432b452f8b86)))) (q (q (q (w 0x3041ab476387be 0x16be2d784cc8ecb 0x70a3b3c4dd09c9 0x1da60e681b1045e) (w 0x1dae31382110c6d 0x1db600f80210451 0x1dbe1d283a70045 0x91235dc6bb0b21)) (q (w 0x8a122c2470052 0xe1c0b280950a2e 0x7c00e8470848f 0x6c411c81f28ee3) (w 0x16f42c884048ee7 0xfe01f83f28b23 0xfce236802108dd 0x1a22236c4530895))) (q (q (w 0x11be1068205012a 0x131a3bac3df0809 0x10a42764777865a 0x16363a8858c8ef3) (w 0x1c1a3a8c31d0579 0xa2c3a847078022 0x1dee19d84da8ea3 0x8123bec20f04bd)) (q (w 0x120c283477f828a 0x1e0e00880688f03 0x1e1607380e50409 0x11a3c3c0e301f1) (w 0x13f23c4c0390126 0x50c102478b843e 0x1e3e145835a8f1b 0x1dda28ac5150009))))) (q (q (q (q (w 0x13b23bbc1a7084e 0x10942764791883e 0x130c17a84c68f27 0x1e5e0ee84ec8f2b) (w 0x14b600d85810a59 0x1e660ba81730385 0x812297c52f004d 0x118c011479b827a)) (q (w 0xcac1eb479d88c2 0x165e2e585968f3f 0x1ce23d0c4430719 0x4403547a38d7e) (w 0x166e2d5859a8f4b 0x11222d5c33b06a9 0x1e9e16a83e90932 0x12a23c5c4dd0f15))) (q (q (w 0x34413342ab8556 0x1e4e0ee879281a3 0xf6a3d4c5d30a11 0xa8420a47ab81ae) (w 0x1ebe010822a8f5b 0x1d820d6c1550359 0x55c3c3476185d6 0x1ab61f686ac8f0f)) (q (w 0x1c62355c3e90d55 0x7843c1471987da 0x1ec60f087788f07 0x159a3a9c3430ea5) (w 0xf401f45678686 0xfe1ef875e807b 0x6a002c5190009 0x14d4013401b8a56)))) (q (q (q (w 0x9e29b80268a33 0x1332295c5b30999 0x17542bb44cd8b62 0x14de2e5855c8a6b) (w 0x16ba2aec5cb0af1 0x16f426645778b96 0x15262e18548899b 0x152a29dc5c50a75)) (q (w 0x17142b5454b8b8a 0x14fe2da853e8ad7 0x6a002c5b50009 0x167c28c401b8b3e) (w 0x9e2c080268a33 0x1c4a0d6c1770359 0x3c434e457987d6 0x70c2a8824e8b03))) (q (q (w 0x6c411781cd0206 0x3d60ab80f48aa3 0x55e224815b08a1 0x167e11781cd049d) (w 0x11d207ac0e301e9 0x20a2d7c44902ae 0xfac20645b1803e 0x16d611c850a8b67)) (q (w 0x16f622c84570cbd 0x187a2e1c3e107e9 0x115c1fa45c58aea 0x20a2eac7630b97) (w 0x16d42e24713817e 0x1cb61f3872c8b8b 0x10323afc0c300b5 0x55c0a347b38832))))))) (q (q (q (q (q (q (w 0x1ed6016831108a2 0x1ede0a2879d0895 0x3aa3dcc10d0829 0x177a3ddc183030e) (w 0x11ba3dec1d703aa 0x4dc22647bf828a 0x1f0e0d881c28f83 0x13843e2c1d50bed)) (q (w 0x1f262ec86dd0f8f 0x1f2e30681d90bed 0x15da3e6c3df0c99 0xbdc27d47cf87be) (w 0x1f4628b827505f2 0x13a23e9c5770bad 0x14fc29947d583be 0x1f5e113867c8a7f))) (q (q (w 0x15423ecc4fb09fe 0x1b1427e45518326 0x107427247db8cfa 0x1f4e0d887d28fbb) (w 0x1a3a3efc2390389 0x40c39647e18472 0x1f9623d84a88fc7 0x14423f3c7cb09c1)) (q (w 0x12ba288c3370672 0x11ec33d44af831a 0x1fae247840c8fd3 0x13f23b0c3110ec1) (w 0xe8c3ed47ed8cfa 0xe223edc7d90742 0x91e27f84fb048e 0x112a3f7c0b904c5)))) (q (q (q (w 0x1c3209dc3f10276 0x11ec31c470d8746 0x9f41fd47f18c6e 0x1e6429f804e87f7) (w 0x1b40f9404f838a 0xf84330453f841e 0x1fd614c83588fe7 0x1b223fbc4dd0fa9)) (q (w 0x175c0e2850b0096 0x3940a346c98aa6 0xf8e1f283e28ff3 0x1bba3fdc2990829) (w 0x11ec30c47fd8832 0x11f430a47ff8c2e 0x185a401c6191003 0x10e4098480587c2))) (q (q (w 0x201e0d284c88873 0x16023efc1b10fbd 0x4b4225480988ba 0x138434087c29017) (w 0x14dc2b146818206 0x150e28c85428ac7 0x136a406c0bf0719 0x20341c3480f87e2)) (q (w 0x204618782da901b 0x204e13482af0505 0x142a40ac7130719 0x115431b48178462) (w 0x1bbe20e86ee9033 0xa0a064c5430191 0x1a722a1c26b05d6 0x44637884590222))))) (q (q (q (q (w 0xf5240dc2d1065d 0x142240ec39d0772 0x13441aa481f88f6 0x896112876e9043) (w 0x1c92411c7d90fda 0x1204284482584fa 0x1a44295423b8476 0x209e37a87388a57)) (q (w 0x20ae30188298e4a 0x1f663ec83a71045 0xeda411c56d063d 0x20b6057851b8a36) (w 0xf52417c1650451 0x14d41ba483181ae 0x15bc18f48338b8e 0x15be29482ff04fa))) (q (q (w 0x131241ac3610bfd 0xcac1ed4837834a 0xdc41b386529073 0x20ee1d786f686cf) (w 0x19d2342c3e70d09 0x3241ec3050162 0x21061f5883f87da 0x12aa421c0bb00b1)) (q (w 0x5c40b586f10b1a 0x20f20b5c47d08b2 0x9ec047816b0a52 0x13c4279850902a2) (w 0x172435f869d07ea 0x169c2d285a30ad2 0x9ee23e83df08b2 0x116413d82ad0951)))) (q (q (q (w 0xaac1fa427b88fa 0x17642ed85690b52 0xf7c22c827b0a0e 0x1514079427b88fa) (w 0x374173808f0a5a 0x44427884f302a2 0x16a434e83f50de2 0x176c2b4873f0b92)) (q (w 0xf7c22c85d90bae 0xb8c18f40dd88fa 0xb9418f40f3860a 0xfd434885cf09e2) (w 0x12a4297856d01e6 0x5ac05883df08b2 0x141c182827b0a12 0x13c2079c47d01ba))) (q (q (w 0x15a42e483f5068e 0x116407985a70b4a 0x5442b740f387be 0x1a7427984a9011e) (w 0xb9c2c385c90b4e 0xfc292858f0e7e 0x11f406e80f30806 0x1faa047c45907be)) (q (w 0xbb401140dd87d2 0x13441c4838f0146 0x44629583f481e7 0x16920a8c0b901b1) (w 0xfd40b5c73b0b0e 0xf4a13dc3e108f6 0x1af427042ab8166 0x56410642ad8952)))))) (q (q (q (q (q (w 0x15dc2a942e3840e 0x149619683da85cb 0x712153c269054d 0xb0a295c22f05ca) (w 0x7423945458846 0x16b42e34473803e 0x163605e838e8adf 0x10542d1c41d0545)) (q (w 0x64c2cf46bd881e 0x1fae26984e48de3 0xeda41ec1e109d1 0x15fe28c857f06c2) (w 0x1c02422c0d704cd 0x50c22548478d7e 0x8f43cc85089093 0x944046824e9097))) (q (q (w 0x11e41f3851c811b 0x147610f820488f3 0x1fc1c784450419 0x6c2af8218909b) (w 0xc601880708037 0x142a038c2e709e1 0x2be11f81c5015e 0x866107839109e9)) (q (w 0x103a11fc10f0829 0x11ec35742e782fe 0x213e21184ec8abf 0x146a428c42503c5) (w 0xf62429c50b0daa 0x6241244855819a 0x21661ca84f490af 0x216e02580fd038d)))) (q (q (q (w 0x21760da83390aed 0x217e1c383190891 0x14c2430c3ad0a15 0x120c2844863846e) (w 0x219e1d6873890cb 0x21a622e821509e5 0x21261f4849b1091 0x1a0e07880ef0d05)) (q (w 0x141a435c0950105 0x25c104486d875a 0x644298486f8146 0x138434c87248323) (w 0x7bc21b84cc90e3 0x14d42e6837706ea 0xcb41e844378b8e 0x13ec11186e490e7))) (q (q (w 0x88427e487589fe 0xe9c3b786e510ef 0xefc18d487990ea 0x28c011487b892a) (w 0x1a1c237487d85f6 0x11061f8844102c6 0x7c2343c145089d 0x8bc0d8859f0ac6)) (q (w 0x1774291824e83e3 0x17763f186268ac7 0x130a21dc4550875 0xa9c161487f834e) (w 0xdc02e48818582 0x102441c06b00d2 0x2041c6475f8ebe 0x221e1368286910b))))) (q (q (q (q (w 0x1c82444c39509e1 0x115c1fb488b88b2 0x223e040820a911b 0xa9234cc69907f1) (w 0x8cc026427184e2 0x224623d8754809b 0x1a52449c21109e5 0x8b43ac46958686)) (q (w 0x63e0c781908eb3 0x13d20c8c1d1038d 0x1b6a10bc2170732 0x13ea36dc23303a2) (w 0x9bc152489588be 0x4a407080f8912f 0x40c2c848998256 0x11ec3d4873a8b23))) (q (q (w 0x40c35d84048f53 0x138244dc23307be 0x3ec075489d83b2 0x228611b850a913f) (w 0xa9e2a282a70581 0x162451c3330b59 0x5c43ba48a58faa 0x13ea0b8c48b0a12)) (q (w 0x1c02348a789ba 0xaf637482bc9153 0x20a073c0e7021d 0x8e43e146e98012) (w 0x22b610f84fe9157 0x225a421c03b1085 0x5fc3fc4897861e 0x1a1e1f886868ff3)))) (q (q (q (w 0x1cc23dcc3ed0f71 0xc643da43e787ce 0x10ee1f0843a8e63 0x127624e802d093d) (w 0x13224fc4350ba9 0x115413d404d839e 0x9ee0c3802e839f 0xa1a2eac0110251)) (q (w 0xafe15f82c105e2 0x134c267814308dd 0xac415a82fc8f6b 0x22be1ef83f48563) (w 0x1862458c03b0105 0x25c04148b388b2 0x22d6268838f070e 0x20822b7c56f09e1))) (q (q (w 0xbb416d48b78532 0x22ee0d8860a9173 0x1c4245ec4230575 0x4c2a282c104d2) (w 0x213c1e881df03ba 0xfa2a2c423065a 0x185430b828f08ae 0x22fe23b84950922)) (q (w 0x1514460c35f0c1d 0x172e1f085ca9187 0x77c462c3630bc1 0x55409081a8918f) (w 0x185c2648493089e 0x1c741fa849f08a6 0xaec16088c704ee 0x183c211832d09da)))))))) (q (q (q (q (q (q (q (w 0x1cfc201828b051e 0x186428385d90ad2 0x137430e84cf011e 0xeac30a83df08ee) (w 0x185c24786189193 0x232e278872308b2 0x233610281eb0c15 0x13cc1f0820f099a)) (q (w 0x18642de86170abe 0x60c0c484970936 0xe5430983bd005e 0x175c2e485971196) (w 0xc6446485070bb2 0x137430e84d308ee 0x812464c3ab0666 0x103c1dd83bd0dda))) (q (q (w 0x7ac20e86130c16 0x183c1078395025a 0x209427984f10abe 0x15a426685c90b2e) (w 0xf8439c85d90bae 0x11641d584d3099e 0x1832465c4dd0c3a 0x182c271889304be)) (q (w 0x50c0c08177081e 0x137430e84cf02fe 0x133c08680ea919f 0x1243af48d189a6) (w 0x1344376826301ae 0x234400686bd09a6 0x58c0af88930c1a 0x82c23a860b003a)))) (q (q (q (w 0x112c1c182d105ae 0x13cc10788cf08a2 0x186422c84d3099e 0xef401784dd0c3a) (w 0x16d4305475f8776 0x8b4469c7b5119f 0x171c35f88d58a16 0xeec1de802f0ebe)) (q (w 0xd8c021475f8756 0x9e41a480890087 0x14f42b582cb0006 0x16bc28c867505be) (w 0x5d423f82c50152 0x142c283837506ee 0x171c2b986bf0a6a 0x184c1ca84f10b9a))) (q (q (w 0x116446586170ebe 0xccc1a584cf0c32 0x137430e88c90756 0x5d418185a08007) (w 0x14d4285850706ea 0x5543fc40898d7e 0x83c261844b040e 0x171c278885908a6)) (q (w 0x134c26784350112 0x142a044c395094e 0x14e435f8351037e 0x1c8c2b785cd0b8e) (w 0x22430b83e108ae 0xe5405280c5017e 0xccc1a58613078e 0x22626e861d0756))))) (q (q (q (q (w 0x131c0bac32d1181 0xef401782cb82f2 0x103414583150112 0xff40018417081e) (w 0x2302001c8c9099e 0xb7e26380898846 0x185c1e3c4831135 0x5dc26784bd0896)) (q (w 0x67c2fb81a10c1a 0x137430e808f0c32 0x182c2e48892897b 0x8ac28382050bae) (w 0x134c30b84730906 0x114c30684dd0c3a 0x224c2c588168a33 0x14643da860b0a7b))) (q (q (w 0x183425e84c108a6 0x6840bd81770336 0x137430e808f0c32 0x7bc103860a897b) (w 0xf6c285837710fa 0x15bc2e386bf0a6a 0x2fc309839509e2 0xccc26980b9077a)) (q (w 0xb7c0af845307be 0x1874047861902ea 0x2324001861509ba 0x162445e40b98756) (w 0xd7c278860f0b9a 0xc541dd8613072a 0x23c30c817507be 0xbc06280b88a33)))) (q (q (q (w 0x12f426084530a32 0x23c30c817505be 0xc30a84dd0c3a 0x186404483ab1192) (w 0x18740018615011e 0x112c30b400389ba 0x13c439184530113 0x60428585d70b92)) (q (w 0x137430e84cf045a 0x5d6271825e8173 0x5dc36684c30c1a 0x18643da844b0c16) (w 0x114c22c8617041e 0x133c278872310b2 0xb7e26e861d072a 0x7bc03783e30add))) (q (q (w 0x1ed4224860b08a6 0x137430e8395099e 0x105c173820c80df 0x10dc30c86150c16) (w 0x1bc30b847b0906 0xb1403680a90cea 0x141c1ba83770606 0x171c35f85350a16)) (q (w 0x133c1ca80b905be 0x5a426e861d09a6 0xa2c0df835080df 0x186430a8417081a) (w 0x142c28387390906 0x17342e385390d7e 0xf8422b87230ade 0x137430e8333099e)))))) (q (q (q (q (q (w 0x6840ba84c28153 0x114c10786190c1a 0x13c427a86fb0d9a 0x182c46985d70b92) (w 0x2e405486170f6a 0x8a054c4dd0c3a 0x133c04a8689026e 0x3540cc80228173)) (q (w 0x5d6463826104be 0x844229880b03e9 0x5d430688930462 0x187426787b50c16) (w 0xb4405c806d09ba 0x2a41c88389070e 0xccc001806f0c26 0x175c29b85c909a2))) (q (q (w 0x8c220800c8173 0xb5c16880790102 0x7dc1f2813082eb 0x14b42a681b10aee) (w 0x13cc0ba860b0426 0x8b40c0844b08a6 0x175c2e485370172 0xe5c0b484d3099e)) (q (w 0xe1c26e861d0732 0x2a41c8838900da 0xccc001806f0c26 0x2e646a843509a2) (w 0x186430a8417081d 0x165c354847b0906 0x8b4376850b0bae 0x4c626e861d099e)))) (q (q (q (w 0x10fc107812d1199 0x13342e485970e52 0xf8426985d90bae 0x6fe26e861d08ae) (w 0x9bc0bc879505b5 0x185420b840d081e 0x141c39c84830c32 0x2e430b8131037e)) (q (w 0x2a41c88387058a 0x1344267806f0c26 0x2a601680030666 0x17dc30686a310fd) (w 0x160410a820500f2 0x7a41c485290c16 0xe441cb8399041e 0x13342e784f10e52))) (q (q (w 0x1aa42cc859b0ad2 0x103c30a848310ca 0x134c26884cf0596 0x19d41d686130666) (w 0xc05483b3076a 0x185c22b83e102d2 0x4c616284dd0c3a 0x6fe1478483007d)) (q (w 0x105c307861504fa 0x185c22b81310846 0x12b2098c4dd0c3a 0xe6418f8529029e) (w 0x20942788729072e 0x165c2b485cf0b4a 0x11ec35485990b36 0x19d416281310c32))))) (q (q (q (q (w 0x5a41da852f0ada 0x185c22b80a90766 0x4ba0a7c4dd0c3a 0x7be28480df03da) (w 0x10f20fac47b0abe 0x81445d41ef83de 0x103c261817f02ca 0x7bc2418615082e)) (q (w 0x1afc0fa86190336 0x173c2e3814b0b36 0xe6c391856f0046 0xe1c2a58391073e) (w 0xeb41da86130cea 0x133c0b480a90766 0xf8419984d309a2 0xc26e861d08ae))) (q (q (w 0xa5c03f802e8153 0xd7c309860f071e 0x4bc21f82c50592 0x182c0da81b30a2a) (w 0x121c268854b0362 0x11ec30c8417081a 0x133c00184830c2a 0xf8422b83330ade)) (q (w 0x187439185cf0b36 0x2b41a841f589ba 0xd22056c3b50a16 0x6428a82790086) (w 0x14ec0fa81b50366 0x15cc29c80ad0cea 0xccc391856f0b9a 0x137430e845707c2)))) (q (q (q (w 0x10341458485090e 0x133c23d8619082e 0xf4200cc4830c2a 0x9bc16d82a30652) (w 0xe543098387061e 0x105c20680190722 0x11ec24186190c2a 0x137430e84d1099e)) (q (w 0x10e00186170696 0xb3400681390045 0x8140a7802f05a6 0x182c03f80790102) (w 0x173c394820f03d2 0x8b42cc859b099a 0xccc26985090d52 0xb141c483e1086a))) (q (q (w 0x18741ca8613070e 0xe44268800309ba 0x53c376840e8367 0x18540168029082e) (w 0x11ec24180430c32 0xe5430983870366 0x187426884cf0722 0x10e21a800309ba)) (q (w 0x103c0c281310151 0x186430a8029082e 0x133c23d84830032 0x8a00cc043086a) (w 0xe6c0f780a98296 0x19d41c3854b073e 0xed4162816d0c26 0x1aa421e83b3075a))))))) (q (q (q (q (q (q (w 0x166c00c85070a12 0x10c391856f0b9e 0xf84001833309a2 0x6626e861d08ae) (w 0x5342938549025d 0x1aa40b780df03d6 0x184c1c382c5087e 0xe441cb83950732)) (q (w 0x17242cb84f10e52 0x642ec85d7099a 0xccc26883e108ae 0x6626e861d0006) (w 0x812021c5690d25 0x112c0c487bb02c2 0x8c006814102ea 0xb5416882d7005e))) (q (q (w 0x1e403f84d3099e 0x6430841318102 0x52e412860f0dde 0x53e26785990ad2) (w 0xe540b6c3870c25 0x137430e84d10722 0x173c348814a82df 0x1aa4162816f0e46)) (q (w 0x1874267847b029e 0xc54376414b89ba 0x184c1dc8610829f 0x222c0bac3950006) (w 0x107430781b384fa 0x6d61f084dd0c3a 0xf8426e81b30c39 0x7a600186108367)))) (q (q (q (w 0x133c0d9860f0dde 0x23c30a414b8296 0x137430e814b03d7 0xaec13b888a8297) (w 0x1284189830d02de 0xf842678411030e 0x127420e84dd0c3a 0x7be21a814b094e)) (q (w 0x2541cd80a9025d 0x81410683870a96 0xecc30586130cea 0xb1406f81ed075a) (w 0x1abc2848507015a 0x14e42cd86bf0d52 0x15bc2e685cf0b8e 0xf8426984d10e46))) (q (q (w 0x18740a5847708ae 0xf42054c33309ba 0xe440b782db05d2 0x5a40c181890152) (w 0xa2c18b82930942 0x127445b861103de 0x2a621a814b094e 0x16540b782c50d51)) (q (w 0x9f441285851116 0x137430e80a90c1e 0x2a60a5847707c2 0x1044307829903d1) (w 0x12840da81870366 0x52c0548319093a 0x2a621a84cf094e 0x2b600183c10c21))))) (q (q (q (q (w 0x187206fc74b0e45 0x143a0a5c4dd02ea 0x37a0b4c5770bae 0xeac26e861d08ee) (w 0xefc01741758296 0x2b600180ad0c22 0xee4309833500dd 0x5d405680030c22)) (q (w 0xdb42f0406f8756 0x183c006805302eb 0x105c3fe829f0e32 0x6ce0548619099e) (w 0x1c5201fc27d007d 0x108c26384c10336 0xfc307832d07a2 0xa2c0d986150906))) (q (q (w 0x64308835506ae 0x187422b843509a2 0x2a430c806f09ba 0x182c35f87548367) (w 0x59439182050b8e 0x132430683910e2a 0x108c196854507a2 0x10d426e861d09a6)) (q (w 0x6d6054861900de 0xa2c14783550c21 0x18540da860f007e 0x5f40c18189092e) (w 0x115c26881b308ee 0x2a430c84dd0c3a 0x1540ba403f80de 0x1c0c01783570367)))) (q (q (q (w 0xfc03784d1099e 0x6d60548619082e 0x37e1ca83ad01bd 0xe4435486a70e45) (w 0x13441c78389058a 0x1d542c5889283d3 0x7a403f860b03db 0x183401780df0c26)) (q (w 0x6446188bf08ee 0x187422b81b50c22 0x9f401f806f09ba 0x37e30780a90c32) (w 0x1aa4162816f09e1 0x161434885950b9e 0x37c30a848307ea 0x115c1f0860f04fa))) (q (q (w 0x37e03784dd0c3a 0xa5401780b50d8d 0x186426883571042 0x37c01f806f0152) (w 0x1c8c42385c6807f 0xf4430684770722 0x187419685450032 0x186406f806f09ba)) (q (w 0x6601f86110152 0x112c1888181005d 0x6430b84cf0892 0x234c056403f818a) (w 0x171c35f850b045a 0xeac00c861709e2 0x1be26e861d0296 0xf3406a879d0989)))))) (q (q (q (q (q (w 0x184c2e482de8153 0x184446983b90bae 0xeac00c86170006 0x2b40378453007e) (w 0xfe0aa81a88007 0x1854037c08f0c31 0x52e24d849301bf 0x6d6278858b0ae9)) (q (w 0x1874001814b0159 0xe00c861709ba 0x1d341c880cf07a9 0x23c30a8499005e) (w 0x52c23b84590006 0x137430e80190c2e 0x224c03f860a815b 0x175c30985c90712))) (q (q (w 0x6d42ba8391072a 0x137430e800309a2 0x23c30a8499005e 0x6430b814b08b2) (w 0x137430e80ad0c1a 0x7a64628610815b 0x7be26e81eb0c39 0x187411684590df9)) (q (w 0xcbc1e841f589ba 0x1bb4207841d0427 0xb541688389017a 0xe441ca816f0c26) (w 0x187426884cf03ea 0xc00c861709ba 0x7d60f780ad094e 0x2e410ac0cf005d)))) (q (q (q (w 0x184429e860d07aa 0x4c430582130dde 0x184c16a82d10712 0x133c1c8839502de) (w 0x129c00c861709a2 0x2b400181ef08b2 0x233a13cc4dd0c3a 0x9e427885c70d7e)) (q (w 0xb2626e861d08b2 0x178401780510019 0x20841b682a1053e 0x1344377860f06ae) (w 0xc16487bf0f6a 0x2b400c861703de 0xb2e26984cf03ea 0x1ec2f080cd018d))) (q (q (w 0xbc00683630096 0xa2c14b829306a2 0xd7c307841d081a 0x1efc16586110666) (w 0x173429c82c90f6a 0x7bc0fa827909e2 0x185c26984cf015a 0x187422c80030032)) (q (w 0x1c087407b89ba 0x19415a83d8815b 0xb4423a801d008e 0x3407284510896) (w 0x6430b8783015a 0xa4c20784a70006 0x103414b802f019a 0x23c30a84cf083a))))) (q (q (q (q (w 0x722056c4dd0c3a 0x31e30582390362 0x304028800d0f7e 0x185c269802f015a) (w 0x13c42e685550032 0xa5c20780fd08b2 0x133c20e840d0526 0x137430e808f0c2a)) (q (w 0x61423780c680a3 0x103c07e805102fe 0x6430b84d3099e 0x116427885cd0aaa) (w 0x18740478615083a 0x1344426405189ba 0x8e430540ad89a6 0xbc11680ad018f))) (q (q (w 0x11dc0a584990a12 0xeb430a861300a2 0xc00c8617011e 0x116427885c70d7e) (w 0x1ec1a684dd0c3a 0xd7c30783630bc2 0xbc05983d480a3 0xe441c482d50296)) (q (w 0x184c00c861709a2 0x5bc26e861d072a 0x10c00240ad8006 0x14cc26581b70372) (w 0x1afc2ad823b03e6 0x8c410885cd0b8e 0xecc305806d1126 0xe24098807b076a)))) (q (q (q (w 0x6430b816f09a2 0xc1c883950c26 0x137430e845900a2 0x183441888c48087) (w 0xc02883910086 0xb5416882128087 0xe441ca816f0c26 0x6430b84dd0c3a)) (q (w 0x50446840518006 0xa8414f802f001a 0x20842f0805300aa 0xfec1b680ed06ae) (w 0x134427885cd0ad2 0x116400180190c2e 0x10c30884dd0c3a 0x1bbc307805100f7))) (q (q (w 0x10c30884a7099e 0x1ec307405183de 0x184400188b7015a 0x18740f580510086) (w 0x225c0b7404389ba 0x1a442e7882109e2 0xc26e861d07ea 0x1854307827d07be)) (q (w 0x12440d9802e80a3 0x208444b84490296 0x187426884cf06ae 0xc021861909ba) (w 0x1ee30780190c2e 0x1ea056c3350c25 0x1b22028c05108a6 0x144411c81b10aee))))))))) (q (q (q (q (q (q (q (q (w 0x3410380db0c16 0x15c060852701e6 0x8c017808700ea 0xca40bb815505b2) (w 0x134c0e584c10986 0x10c30c842307be 0xa4414a84d106ae 0x117422d80031042)) (q (w 0x114c22584dd0c3a 0x1ee00c8617099e 0x15540e281cb109d 0x8e40d8867b0bb2) (w 0x2ec060820d0c16 0x11dc0a58445005e 0x186426e861d09a6 0x12c00c86170086))) (q (q (w 0x208414a84d106ae 0x1ec27641b38006 0x10c30c84230366 0x182c3e9867a80f7) (w 0x343098145066a 0xbc05d8057071e 0x112422784770296 0x1874267845300f6)) (q (w 0x6430b83df09ba 0xa4414a84d106ae 0x182a03dc0031042 0x5140d9c6bf0cf6) (w 0x15c278800d0b8e 0x52c222802f02de 0x185c26e861d08ee 0x134400183570032)))) (q (q (q (w 0xe3c056856e8373 0x137430e84d102de 0x14ca0b7c00307be 0x72428486d502e6) (w 0xcdc2aa86bf000a 0x15bc2e685c70672 0xe24309400589e2 0x141c8839502e7)) (q (w 0x182c002c2390362 0x15c00680db028a 0x137430e80a50176 0x12c00c861707be) (w 0x726268800306ae 0x6c40b784430985 0x5dc305800d0076 0x72401781430282))) (q (q (w 0x185c02186190372 0x134400183570032 0xe2404886c682df 0x118416c84d1073e) (w 0x114441082950522 0x133c249844b0f3a 0x10c30c80190c2e 0xe7c1c441b98006)) (q (w 0x1ec0b781b88393 0xc41082950522 0x6e602186190846 0x3430580db0009) (w 0x2ec02b80c1041a 0x5bc0dc802f014a 0x12c14a829100f6 0x14421183571042))))) (q (q (q (q (w 0x137430e84d309a2 0x10c30c861507be 0xd7c30840058006 0x4a02bc00500a3) (w 0xbc06682a70242 0x1304264814b0922 0xf441ec809d0f3a 0x183c211832d09da)) (q (w 0x185c26e861d00ae 0x10c30c80030032 0x21540174005800a 0x183c05c8297065a) (w 0xc1b1835f0bc2 0x6430b80dd091e 0x10c30c8005082e 0x1ee086802e80af))) (q (q (w 0x17840298055001a 0xc268836d06ae 0x37414f8703081e 0x133c3fe860f082e) (w 0x6430b8005091e 0x29630880430c32 0x304020405780ae 0xe2407980a1040e)) (q (w 0xbc00680230262 0x3940aa87f905b2 0x130c13782e902fe 0x134c26884490896) (w 0x133c247840f0006 0x6430b80dd0612 0x10c30c8005082e 0x185c1cf879c8173)))) (q (q (q (w 0x36e02186190032 0x1dc01787190019 0xb6406d838900ea 0xc2400184d104de) (w 0x1e74002841701ba 0x185c021861908c2 0xeb405240778032 0xbc039838f0c26)) (q (w 0x1dc355817f0ff2 0xc2405c84630f3a 0x103c06e800309a2 0x105c00c8617091e) (w 0x133c0218619000a 0x32c1ec405780ae 0x29603a81c880ef 0x13043ce800300ed))) (q (q (w 0x14247841700ae 0x10c30c80190c2e 0x1de46086108007 0xc0178703052e) (w 0x37402b84c702f2 0x6430b848f081e 0x10c30c8005082e 0x1b142804003899e)) (q (w 0x661b5860e800b 0xba021c3610c21 0x178202bc3bf0782 0x109c26440b986de) (w 0xdd405580308197 0x35c1ec403186f2 0x3763e7861481b7 0x62090c1d70bc1)))))) (q (q (q (q (q (w 0xc30d81290022 0xc00c861a8263 0x13341a283f88297 0x3b433d85d90ad2) (w 0x1854092847d07be 0x6c40e584210022 0x72c30c81310296 0x183c00888828263)) (q (w 0x186c308836501ae 0x5be21385d48297 0x620dcc4830c2d 0x904305813102de) (w 0xc30d87c50cd6 0xbc376817b0396 0x183c00887c48263 0xd5c034861106ca))) (q (q (w 0x4c406280c1016e 0x72c001861b09a2 0x4c6001861b0242 0x7ae001836b0c35) (w 0x183c14a80571041 0x72c3e2814b03d6 0xdbc2f0802d0056 0x924001861b0262)) (q (w 0x1384098802b005a 0x2082098c0030c36 0x1434145814b8756 0x117c30c847d0de6) (w 0x16fc2c9800309be 0x1afc11688650c2e 0x185c22581310b6e 0x1afc11684cf10ca)))) (q (q (q (w 0x6040c481310b6e 0x7be26787fa83d7 0x6140f781eb0c29 0x3143b241eb8312) (w 0x7ae26881eb005e 0x7be26980790415 0x186420c832d0981 0x2194284861508f6)) (q (w 0x16dc35f875883eb 0x8b436542138262 0x8ee09885b70d7e 0x2184309839d09bd) (w 0x4c42db86bf045a 0x8ec1c442798006 0x7d4044423b89a2 0x16dc35f822d099e))) (q (q (w 0x1f9430b40898262 0xcb404886190cfa 0x114c1e883d5063a 0x60426f80890d96) (w 0x9e411d80bd005e 0x184c2df85a90006 0x16dc35f822d10c2 0x7ac30882130262)) (q (w 0x226001861b0032 0x20820f5c00309bd 0x208430841f58542 0x183c1ef85128427) (w 0x184415082950c2a 0xc541c3861310c2 0x16e42c3822d09a2 0x22409885b70d7e))))) (q (q (q (q (w 0x8ee0f584f708a6 0x8b426886cb070d 0x13dc09885b70d7e 0x52c308427983d6) (w 0x9e430988610a16 0x16dc35f822d0476 0xc9443d414b8262 0x11ec30a86190542)) (q (w 0x11dc224861710ca 0x133c43085090c22 0x4c42db86bf045a 0x6211dc14b0112) (w 0x185423b86190f66 0x185c432850908f6 0xd741c78201089e 0x8b426884cf0786))) (q (q (w 0x16dc35f80030c36 0x7ac044802b0262 0x4c611d86130296 0x52e00183610c35) (w 0xe1a098c1310c22 0x184c0988315073a 0x7ac04484d10476 0xc3c0a582128263)) (q (w 0x22604481310622 0x32098c0bb1161 0x7ae0de814b8376 0x103a109c4210d71) (w 0x294011423b883e 0x13440e440a585a2 0xfc40c081468393 0x51a13cc449089a)))) (q (q (q (w 0xa4622784490306 0x143414ac7410ee9 0xad633e844a854f 0xcba15dc41d0575) (w 0xb261ea83d905e6 0x212165c2330c71 0xf8444642d3812a 0xb9e03c802285bf)) (q (w 0x134c1028207027a 0x6e0a9801a85e7 0x113c0c18491005d 0xfc400643038892) (w 0xba188c30307de 0xce624883378926 0xd1627086c10ea9 0x16821a6c1390409))) (q (q (w 0x11d21a8c5090daa 0x112c345816505de 0x8a1aec4d50d62 0x8a1bcc2230442) (w 0x13ea10ec21d0436 0x504017439789a2 0x120c28f872c8733 0xed626e84da8767)) (q (w 0x5461ed815107a1 0x75e0eb81d10bc9 0x8a1e1c2210f35 0xe241c3807905a2) (w 0x6ac22f814887c7 0x21bc10381770376 0xbec0af8023012e 0x6f41ce80848357))))))) (q (q (q (q (q (q (w 0x56c10482050166 0x6ac131809d0046 0xef4052408585f6 0x125424b802e814b) (w 0x126c24c802e82b7 0x10de42084148357 0x10f618c80c50d49 0x5ae22a816b07ed)) (q (w 0xf6a1fbc17b0989 0xa7c006443f865e 0x110e02a802e8883 0x111617882f707b5) (w 0x17222ec3e10221 0x21c205dc0bb0076 0x186c30c86170cd6 0x121615b83d088df))) (q (q (w 0x1c9432744878856 0x20a433144ad8ca2 0xeec1c344bd8cce 0xa1c17883d08a23) (w 0xfd2289c3bb0016 0x146628585158dea 0x147e32c83b30cbd 0xeca299c3ed09b5)) (q (w 0x1bd424f45358206 0x198432d866910ca 0x19842e586688a73 0x152624f86168a77) (w 0x195433187330cb9 0x15a439f85490c96 0x15a42a4455b8bb2 0x157c2ec850a8abf)))) (q (q (q (w 0x15ae19986228abf 0x11a2b7c3330ca1 0x26603380690132 0xfd22b9c7250cc5) (w 0x15cc33345818b7a 0x24c04145738b02 0xe3426c80ea8b03 0xbc37680830302)) (q (w 0x2f41c54589800e 0x16262c48595818a 0x16122ccc00b0509 0xeac1fc85d58da6) (w 0x8b4349c76307f3 0xe2c22487b901da 0x1c01780830312 0x1c742ca801f0b12))) (q (q (w 0xabc0058277050e 0x112a2c4c5130b32 0xe1a2ccc1890302 0xa1c38e801f102a) (w 0x2c003858909aa 0x17fc44e86308b13 0x195c0e786348d47 0x18ea353c6010cb2)) (q (w 0x19943038661039e 0x1f2428546ab86c2 0x8b434385390756 0x49407683f88d73) (w 0x176436e84e10396 0x8b429c86b90a16 0x1ae634387630756 0x135428181f90719))))) (q (q (q (q (w 0x1d8c34c46c1899e 0x75e0eb84e08d33 0x17ce32983630be5 0x174033869903ae) (w 0x3b407d811f0772 0x1ae402386c101d6 0x1bb434381bb000e 0xbc0bd8241027e)) (q (w 0x1154333405d818a 0x15ca34cc5bd0cc6 0x1d8c28585d90ad2 0x227a35cc3ab0ae7) (w 0x10a421186b90d82 0x1bb409f87b900ba 0xf44062843d005e 0xbc434382b9055e))) (q (q (w 0x1c74142801f0042 0x2c1168277050e 0x1762c481bb0a26 0x220a21ec13f01d5) (w 0x157c30e451381ae 0xabc13482848abf 0x1b0617884c48b13 0x1b1e15b82f10511)) (q (w 0xa1414480090b61 0x1b2e1b586448b63 0x1992366c3610ca9 0x16f427946d3811e) (w 0x198c33986668ddf 0x1c0e12a83da8de7 0xd04392c3430019 0x62436384c48e53)))) (q (q (q (w 0x173c449472d82f6 0xfd408886910ad6 0x6c419984788e67 0xd6401d843688f3) (w 0x9dc1ee8518886f 0xe42c04519845a 0x162428c84148073 0x12f42de81850312)) (q (w 0x3b4092451984ee 0x1c0c28c842d0d26 0x614363822d04ee 0x16c415c83ab02f6) (w 0x10742b941258052 0x9dc3968245024a 0x16c41c383ab045a 0x1c7402e8729071a))) (q (q (w 0x1ba414341258052 0x916280876d012a 0x10dc2ea86ab0959 0x10de13b85890842) (w 0xd8433086730cc9 0x142c2ec8569095a 0x10dc1dc87630a33 0x1b1c1168277098a)) (q (w 0xeac0bd81850312 0x1ca41c683870b62 0x10de014871d00ba 0x137401e886b0a05) (w 0xa42d88437083a 0x174394838d024a 0x94c1ed403d8e3a 0x1b1c092803d0a02)))))) (q (q (q (q (q (w 0x1c742ca824a807b 0x138429d403d807a 0x175428585d90dba 0x94e1b5863e824b) (w 0x10542af443786c2 0x9b42c482770756 0x2040fc800d0a02 0x614394838d070e)) (q (w 0x1c7402e822d0312 0x40c3424185807a 0x14ee1a0800c83f3 0xba2afc695070e) (w 0x16542af85738776 0x17401e81850e3a 0x61620f823e807b 0x189c31588710c51))) (q (q (w 0x157e241865c847f 0x160631883650c5d 0x194c32d8457037d 0x6fe33086690c92) (w 0x320dcc1b90c29 0x1d041f345bd84d6 0x194c32d8865051e 0x17e2147c6610c92)) (q (w 0x186a1f3c6250bba 0x11e430a45d58f8e 0x186430586170bee 0x19743f1860888f3) (w 0xd0c44245dd8cc6 0x1a542de83868c93 0x6243e082788b7b 0x221c01082788ce7)))) (q (q (q (w 0x1ca41c387310632 0x1c742ca8673005e 0x19a4369865a84f3 0x17413c803c8d0b) (w 0x1354100844e84f3 0x32349c3870716 0xe32355c1890cde 0x112422684d50402)) (q (w 0x1ba618c802e8da7 0x192434986ab0da6 0xf402e871d0b2a 0x22cc279403d84f2) (w 0x20a02ec5d70b92 0x1bca05ec097017a 0x9e62c385c909e2 0xd0400480bd071d))) (q (q (w 0x2f638e803d0e22 0x1a4e32a83610cd1 0x13a2355c7630e41 0x1aaa369c3d904aa) (w 0xd8432747038d32 0x131434c86fc8e43 0x6241d58391045a 0x44c1fc46fd82f6)) (q (w 0x197430483b3024a 0x12f41f08419084e 0xeac11686fd0cc6 0xece0d881108227) (w 0x199c37986ff0cb9 0x108c20e87630e06 0xeac1c8822d0226 0x9dc05e80c50ae6))))) (q (q (q (q (w 0xf417b82890d8e 0x19921fcc03d073a 0x9e237ec6691116 0xb412542798d32) (w 0xfde0c483f68dff 0x197433486810c11 0x10400646818c5a 0x846108860c8e07)) (q (w 0x221c0058731005d 0x19cc06282f70e22 0xfe401e80bd06f6 0xdbc1b085e8817b) (w 0x19ce075800c87f3 0x1bfa12ac25507b1 0xccc32a46ff8056 0x1cc61cf80228e5b))) (q (q (w 0x1c0a3a5c7110079 0x3da381c4d707e2 0x7ac26d474d8376 0x1d7e21382828eb3) (w 0x3141dd8113005d 0x148629087e28227 0x197a3b2c13d089d 0x169425586670e46)) (q (w 0xfd434885870b9e 0x1a8e1b086a28d23 0x1bf633083e10df9 0xe3c0ff84df09b5) (w 0x9ac13b81130682 0xbdc14486c704da 0xe7405e874b007a 0x3143744113807a)))) (q (q (q (w 0x16643378201071e 0x9b41358341089e 0x2f43a5811303ff 0x6040bd81668227) (w 0x1e435c838e82f7 0x806116868d0046 0x1aac13c858f0bb9 0xc6a26fc6990ec6)) (q (w 0x21dc26f466f8776 0x8061a082010722 0x107410084dd09bd 0x9dc14484230852) (w 0x44c01e82f70722 0x2f43a581ff04d6 0x1964241865e807b 0x11f423d8656817b))) (q (q (w 0x1c8c3b540bd817a 0x8bc340411389ea 0x19a4304863d03aa 0x68426241ff8c5a) (w 0x18ac11c85388403 0x189c118863689bf 0x18ec11885388d03 0xbdc1c346b98c56)) (q (w 0x1dca141c5430506 0xe1a374c5370422 0x1d2e38887238e3a 0x19ea2e5c5cb0c4d) (w 0x18b432e86630906 0x172e11c85ca8ed7 0x142a3c1c2390c59 0x161c35f876b0b96)))))))) (q (q (q (q (q (q (q (w 0x13823cdc5b90b6e 0x137e26f879b0f7a 0x1f2624f81d50c05 0x1e0c2dc85870b95) (w 0x170a3c1c12509c2 0x19a422b85b50dea 0x179a3e7c62b0cc2 0x141a1b2c5e906ca)) (q (w 0x161c35f849f0abe 0x138434085b90b6e 0x14922afc7cb024a 0x15a43e4468181ae) (w 0x35c2e281ff0bb2 0x1e0c26f81cb1106 0x196c290849e89bf 0x137c33086070cd2))) (q (q (w 0xa1415c8419084e 0x1d2c1d583bd0772 0x2fc01c44df84ee 0x14861fc85f28073) (w 0xee41ed824501ae 0xadc38e838d017e 0x137c3888723050a 0xe2c1558082817f)) (q (w 0x137e3cd87c6848b 0x198433484570765 0x9141d584df0c56 0x109c27d8763003e) (w 0xa14363871d0832 0xcc41a18711050e 0x2fe13b80bf09a2 0x1cf209dc13b0019)))) (q (q (q (w 0xece2a18431091e 0xe61c380390719 0x121226fc7cb0db1 0x1ba42b545f3877a) (w 0x17142ec85d7099a 0x4c41ee83591176 0xe3422483ab00da 0xa1c38e801f070e)) (q (w 0xecc20c82af03fe 0x7fe05f8339017e 0x7fe0ff871d1019 0x1d403e813b0045) (w 0x1f6213828480eb 0x51a09dc71103fe 0x112422683f10402 0x51e143871d0042))) (q (q (w 0x7fe1f883990895 0xecc15b81470275 0x1f405f8339017e 0x150c0678524828f) (w 0x1c4409d8147101a 0x12442f983988277 0x84224844f0522 0x1c4414382850e3a)) (q (w 0x4ee05f813b09aa 0x22520a3c2330c3d 0xabe05f813b0e22 0x133c38e880d0605) (w 0xabe38880bf055e 0x1c4415784d11129 0x141a05fc0bf0276 0x172a09dc0bd0a2a))))) (q (q (q (q (w 0x19c3de42af8dea 0xeac3e787830396 0xe1c1c680390262 0x9dc143871d003e) (w 0xc0e05f84330572 0x2f428c82af0a0d 0x12f414284210ec6 0x1d2c1d583b904ee)) (q (w 0xabe05f87110606 0x15a43e783610959 0x1ee423b85070bb2 0xef41dd802f0e52) (w 0xcec21682450756 0xeac09d43038686 0xc0c2108763048a 0x1b1c38e8589003e))) (q (q (w 0xd0c3888287050a 0x2fc13b8699055e 0x20341cc8290855f 0xa1c38e8021089e) (w 0xc0e1f487a70e22 0x1d601484a300e9 0x18a21d9c5b50c49 0x1afc1d9847d0b6a)) (q (w 0xaba1d9c5b70eb6 0x60c22743038606 0x19c1fc44ad8892 0x4c41d984e10396) (w 0x1c7400f838d0072 0x1a1415c83ab050e 0x1d2c1dc83030856 0xe2a01cc0bf0e22)))) (q (q (q (w 0xc0e04183990632 0x91618183bd0489 0x84224844f0522 0xa1c363871d003e) (w 0xe426a83430e22 0x16d411f4039855e 0x186c2db87c50d7e 0x9dc14284210baa)) (q (w 0x20a4314423f8756 0x1d8c28c82390c4e 0x1c8c1d583b9047e 0x2fe38880bf04ee) (w 0x13ea01bc0370019 0x20c0038291099e 0x1c7400f8021071a 0x2fc01c8711050e))) (q (q (w 0xef41558388817f 0x2fc4068543056e 0x1ee400640bf8e22 0x6c42bb423f805e) (w 0x2fc3888396855f 0x1eec39440398072 0x9ec33940bf89b2 0xb5428843038896)) (q (w 0xef403a83888767 0x2543ae40758766 0x6660cc8166812b 0x18a21fcc2d510bd) (w 0xaac1c545118e72 0xec00642ab877a 0x14661b086308a2b 0x14462da85110c4d)))))) (q (q (q (q (q (w 0xd941b383690c7d 0xd9e1dd83d086cb 0x1daa2a1c4bf04c9 0xe1a2e5c5dd0e82) (w 0x182a2eec33b0772 0x40c3b445f38422 0xe34406875c8ce7 0xfe43a746e989b2)) (q (w 0x154430646f5895a 0x84430c86150bee 0x1d1c2fb45518c16 0x8e43a1867a8e7b) (w 0x1784081847d03a6 0x74e30c86150bee 0xa4422783430489 0x172a122c6f50892))) (q (q (w 0x17642e242918aa2 0xe1c19983ab099a 0x17741ee84d50c22 0x1c4414888bb048a) (w 0x8400f871d0d8e 0x10742148423050e 0x182a122c039050a 0xf6c06b88bb03a6)) (q (w 0x108c3638711048a 0xe4142841d0852 0x9162b485c283a7 0x182431e847d1135) (w 0x13ea148c65d0cce 0xe40e984dd0e22 0x112425684a28073 0xf76343800c83a7)))) (q (q (q (w 0xa3e31d8233051d 0x2fe11f80bf005d 0x193221ec43d005d 0xef41c5455186c2) (w 0x8cc29c45cb80fe 0xf1c32745398c76 0xf1e32685ff0c62 0x13123a0c53906c2)) (q (w 0xbc21e87bb02f2 0x127e397849e8e87 0x834397c0e50829 0xac014807f0942) (w 0x41c21e474b87da 0x514106474f805e 0x136426a874e8eb7 0x1d7611986348e9f))) (q (q (w 0x343a58367017d 0xf741a184d909aa 0x1b1c1a18039007a 0x3ec20c85890e3a) (w 0xa1c01082850842 0x41c08d818a817f 0x19bc017874f027e 0x341ee849d0b96)) (q (w 0xd0c01c803d085a 0x2fc2c4871d0d8e 0x13541b38742817f 0x1b1c39285cb09b2) (w 0xa1421380fb0e3a 0xe405f82870042 0x46e08b818a817f 0x12121b3c41d0509))))) (q (q (q (q (w 0xbc09f820d0702 0xe401e85cb0cde 0x162438e86c709b2 0xa14211800d093a) (w 0xf741a180bf06ce 0x2fe01c83430e3a 0x6ec1f6807b0879 0x3ec00683bb07bb)) (q (w 0x1084324880d070e 0xa1c142871d0042 0x1052242c0bf0072 0x1b3a2c4c3150632) (w 0x19222e5c73908f6 0xe1a337c00d0e3a 0x832367c0bf0e36 0x1c96017871b80fe))) (q (q (w 0xb9a3a1c2330c6d 0xb9e1c3838905d6 0x1d84175c6490019 0x1d2e05f80390b7a) (w 0x19a6330849f0cd1 0x127e30e849f0c2d 0x1afc3b4c0bd0a0d 0x4fc2b9476b8b8e)) (q (w 0x1bbc1078783840a 0x6ec13b84bd0ed6 0x26429044bd8756 0x41c05d818b0246) (w 0x1c1dd83b9005e 0x7f415c849d085a 0x1d841c6842b101a 0xf4242874b090e)))) (q (q (q (w 0x10f204cc039017e 0x133c3c381238776 0x26428182050f0a 0x121c3b0880d097a) (w 0x1d2c0dd80bf007a 0x187204cc4850072 0x1f9c2dc85870a92 0x86c21ec61b0573)) (q (w 0x109c09c82050442 0xf413b828305ce 0xe43a581bb017e 0x127a141c099090a) (w 0x19a2243c277041e 0x3a409142b98572 0x121c102878501ea 0x12143a581bb007a))) (q (q (w 0x2fc1418761101a 0x35c1b240e98072 0x11dc36c81cb04ca 0x19a42ee80f5898a) (w 0x9dc107822b034e 0x1e41d58485007a 0x2fc1418761071a 0xbc401084270072)) (q (w 0x1e0c04c80e90ebe 0x20343a581bb007a 0x2fc01c82830ec2 0x186c0dc84de81d3) (w 0x121428083ab043e 0x1f407480390506 0x6ec3ad407d8132 0xe340fe844e8133))))))) (q (q (q (q (w 0x1924406831081d3 0xe0c0f582068247 0x6f4006428383a6 0xf40918383040e) (w 0x1b3c03e80bf0072 0xc46040800c8247 0xf409181bb0efd 0x3a2091c07d0072)) (q (w 0xe0c22340e98e3a 0x3a41b2c2eb09ae 0x1a1c1c1809881d3 0x111c05f80e8888f) (w 0xf401c807d0d9e 0xa0c36741238246 0x1214091803d0072 0xd9403e80bf07f2))) (q (q (w 0xe403e86cf088e 0x1b3c22380e9007a 0x1f405f8039007a 0x1f4211828480fb) (w 0xe4223866e81d3 0x1e0a091c6cf007a 0x1d8440682eb0376 0xb9c0dd834c8507)) (q (w 0xe401e82830b7a 0x17ba141c123017e 0x1bca142c64f06c6 0x175c2b485c90dde) (w 0x1d8c05e85070bb2 0xeac13b80e905cf 0xa0c091820f06ce 0x1c8c03e88a700fa)))) (q (q (q (w 0x12b4017407d817e 0x2fe1a0880d07f2 0x11dc29c866b0db1 0x45c08f818b04be) (w 0x1b6407a866a81d3 0xbc42628477037e 0x80c07481670046 0x10c40cf827703f6)) (q (w 0x60c360802281d3 0x15d431b4117826a 0x1d7424186bf0247 0x138409286d90b6e) (w 0x872092c6690cd6 0x19a409280f505e2 0x3a408b8205041e 0xf413b8431033e))) (q (q (w 0x2fc1a0838d00f2 0x3a603e826b04da 0x59c107821d0571 0x8c07b81350336) (w 0xbc0748281084e 0x2c13b83bb0772 0x9b405f80790756 0x9ac1a0838d101a)) (w 0xe980fa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2040053),(2,1139540462862434497),(12,1638521),(13,4021732516828828614684),(19,222656339492894),(24,7018411948854286449054533474811925),(27,106663500767381),(28,8707912661913830965434),(30,1062977619862528191),(31,864788446912536744),(33,1753209),(38,1396163717603147801),(39,51509836397080758508655968491233542162),(40,1753161),(43,14967038126),(46,210572583870524),(55,16107151463),(56,1711436585125912645),(58,39881627104115277797644629952857391263),(59,1753288),(61,1040444774828761246),(62,8707912662465063198914),(66,626469296887544765651485155496),(68,2007231),(70,11806208975238511067165),(71,8389533799),(74,851282596168188059),(76,1058450378587398298),(82,8670956118424228823199),(84,72846562340429014454632609),(86,1785939),(87,1720545485716340767),(92,1245305),(93,14362566807),(94,131957100691567),(95,71335294344912241560207555),(99,1523775),(100,2877899259225504448536),(101,8892393607402762928297),(104,7121289990348714778777),(109,122059750908057),(110,229263610101810),(111,16108011645),(115,98417969004711),(116,343045836812820396170152393220864695902395),(121,9039904515644164767898),(136,486442641329258546),(137,14020579443897663463516),(138,89464679908407982143356936),(139,596758432827769990563335856284),(141,589329885639389040764133908645),(144,10201538617),(145,1720503713401749598),(152,102265051635863),(157,72544183288991541053079620),(163,105565599031354),(165,106665178718354),(167,1004412131129745566),(168,990906280116977816),(171,1071985919098699949),(173,132507192058014),(180,4058725100662133604402),(181,34156213169748530847621156),(182,999920077649821786),(183,72845197051658138817970329),(184,210030746722351),(185,999920077649428570),(186,1245257),(189,8707723493685574607012),(194,616566079247609641456335437986),(199,34155032438498081972142108),(200,11437526296993122795542),(204,71333744647248522018898084),(213,131407411994782),(214,131954281685163),(217,27717484654),(218,563009333358198849),(220,15705358447),(228,1103503969194582170),(231,508965586328887337),(233,72544257098552912828285130),(235,206721072169081),(244,1753240),(245,13020651699),(246,563010433809129531),(247,9039890987802718191773),(248,2398346977998698528809),(250,1103508917198708943),(252,1612350796187099177),(255,8781713157804248031390),(256,8892402629995650359471),(264,105561505374267),(265,8523413693780588830886),(266,113262651097249),(267,208915598417949),(268,208922041884797),(270,112163139592379),(274,139103053553853),(285,9187550532427431878822),(287,71939609590682877617750162),(290,231454446280772),(291,9335151501666667946194),(297,117661166936150),(298,999913479439114425),(312,1035952722691031239),(316,126039814934830801083924548),(317,131405465313438),(322,128657222991978),(327,74962034928279080364671096),(328,9298240003516906406012),(330,210563859537958),(339,495452590168326182),(341,990912328505049247),(342,4464621033075992297528),(343,229254751731771),(344,71334740848004541286244489),(346,9335124487216131555484),(349,9187518994583979081924),(350,886427939687426135477235540066),(351,1044945627757691016),(356,1080985970185666720),(357,131954281152575),(361,981888633220063378),(367,195721459228708),(369,855786745484386458),(370,170980635459634),(371,76171182126845781541945404),(377,74055377407511161772409019),(383,25636249679),(384,8707854108522142318788),(385,39216992801523040988052408341697380498),(392,986394983572717723),(400,23958765630),(411,1085498917608079518),(412,132507192090782),(418,544996032413917240),(424,115456548321307236879417374),(430,594283158614169680468738654371),(435,1121524415823651010),(444,139101912670395),(459,139104060408019),(460,1058459173606678686),(473,1058466873409683663),(474,1139547610090717362),(481,9335110951675620638893),(483,8634112172070995820630),(494,8523323606392395554974),(497,71032583247640519694049452),(499,13208922725545164472378),(505,138554573168874),(507,1085497266528575663),(508,71335294344912241560273103),(509,195720318099492),(539,14362935417),(540,90069069184355891866329122),(541,1630365194897940554),(542,76171477274750967472259140),(543,8855428060561995792544),(544,1040449724778561682),(545,968387181260513431),(546,13758931104),(558,486447589131583538),(566,1071985919098437741),(567,1117024664688263236),(569,138554371817629),(572,8855491124149710291031),(590,131957436268774),(598,1062978719843958959),(599,1657421977235603536),(614,231453774987314),(627,1121530463137570985),(648,1720507014755860574),(649,7896075759441444806792),(650,106663500800151),(651,139104597156043),(652,117660630065216),(653,3505286745255513014302),(654,9334921800491271078058),(655,8855491124144743628838),(656,16644751512),(657,3547457),(658,132505916743840),(659,213310356422684),(660,216059135492124),(661,29621708139352918277373974),(662,222656205258780),(663,213860246470686),(664,2878034374362090684444),(665,1099005316765728931),(666,58830785069097),(667,3416379),(669,120410684539026),(670,563009333357977659),(671,11585406543835483824178),(672,3219739),(673,72846377755878194171805856),(674,1121528813266215105),(675,3481897),(676,1603410125640409156),(677,3219755),(680,126458199482470),(682,3449143),(684,3547447),(685,948338241053349184282267762756),(686,3416411),(687,41875712484232014315308357349741936708),(689,14130498728526183071792),(691,70730351788226115544473747),(692,3449189),(693,117660227100730),(695,131955757547603),(696,3416405),(697,122610244763806),(698,25636356161),(699,229254751731762),(700,8892375605649576845480),(703,4464539957285569806366),(704,963880284305956928),(705,25637412929),(707,3416421),(708,1040455773703495846),(709,3137917),(710,8191340772507713527967),(712,1896075923175522345),(713,3481959),(714,990912328102305951),(715,3416427),(716,1062978719843868847),(717,3481963),(719,11806208974139200765993),(720,33854018603831621241389086),(721,75264229494198190269325506),(724,3481969),(725,122060489285830),(726,227055728476210),(727,76171182144862937689981130),(728,900828239852978331),(729,1071984270166769859),(730,25636356155),(733,563016481458847800),(737,195720318378052),(738,210019607330910),(740,3416445),(741,508966138702184496),(745,3137905),(746,25234964648),(750,120960977658058),(761,105565599539261),(804,990912328102273171),(821,12885893177),(822,8560329705973257412771),(824,3121509),(825,1396172513696243753),(826,215509513912350),(827,68312389428000567644946627),(828,1040453574143393993),(829,25636487227),(830,139104127639708),(831,3383607),(832,1085488469965807769),(833,2804202359321729925138),(834,1135043461647220856),(836,8781708649255677542556),(837,1139541013624758459),(838,139103053766828),(839,11437445230550160130089),(840,5111761502065297146961323725717552),(841,138555109851260),(842,999920078253678739),(843,2941239),(844,138554573144173),(845,8191345281054270775475),(846,195720318345252),(847,1103486374928408746),(848,8744747603266966757530),(849,1693471120521756793),(850,131405465510046),(851,72544183289037725239132228),(852,1630371791967707210),(853,8634112123137090617412),(854,1121523314097201315),(855,1630365194897940522),(856,1071985917487964323),(857,131404995747998),(858,195719647010852),(859,3383655),(860,623996741834759925533955260484),(861,24092983358),(862,616566079173800140566827647142),(863,3383679),(865,544997684231520312),(866,139101912703165),(867,15638077637),(868,15348659458699113726002),(869,128656283213930),(870,138552827412601),(872,8892199942722040438944),(873,9187577549076186013887),(874,25636233278),(875,27649843256),(876,66527836225592),(877,8121073729),(878,3449209),(879,16712007891),(880,1040453574143320214),(881,136905574195401),(882,139104396091548),(883,14698602646),(884,8117553791813754970268),(885,136905574195431),(886,113262516822174),(887,1711499815500619836),(888,11806425149670160818217),(890,4868362683607822023804939866357962),(891,210013633888335),(892,8080529691030267969683),(893,208915598811228),(894,76171477301774759427276868),(895,13893099706),(896,25636487233),(897,71032767670031512862113940),(898,1085497268139327663),(899,905329639316201622),(900,869298093987979415),(901,1139544861982810305),(902,1139544860841746589),(903,8892375605649106927791),(904,14832672962),(905,1004404981955256466),(906,130307833176236),(907,139103120662685),(908,1085495069048692899),(909,8080529691030267969695),(910,1663173),(911,196271215050844),(912,128657222738026),(914,66196289538246061134823594),(915,495430047629721638),(916,14698569890),(917,1612345298024710185),(918,138552827412563),(919,8781690634857772048547),(920,121510733381804),(921,529894556476927298981226618930),(922,139104597270716),(923,8080624266071344644251),(924,210014305083486),(925,13577312605488510672937),(926,1612381032958189666),(927,3449191),(928,623996741834759937628986212420),(929,128655746220095),(930,423374102859235366),(931,1612349146651181097),(932,195728975347780),(934,102816351060133),(935,63778437885496107359035550),(936,905331286368460871),(937,70730351788226115544768659),(938,210014103412795),(939,584378731273512068515274178730),(940,1099002567986790587),(942,126456722931775),(945,15705358435),(946,8707921672961711890605),(947,16980582632),(948,1720507014756221022),(950,112712828297402),(951,16980353196),(952,131957302050973),(953,172627352576026),(954,196819964190758),(955,1085498365570457769),(956,136902688047273),(957,1099002568590942386),(958,869299194036617277),(960,210013902397534),(962,855787295844130979),(963,1400997),(964,1269909),(965,1139547610761666747),(966,8670825501939333480623),(967,122060220317767),(968,136904701313193),(969,136905372475561),(970,1085498367650930864),(971,136904768495785),(972,1396176911138701359),(974,132507057873052),(975,1085489570752602272),(976,71637525772793750729613466),(977,227056735314014),(978,7416419872882147139732),(980,4169450608246349348905),(981,120960239280281),(982,8781690634858913194150),(983,1135019818925662364),(984,136902687924377),(985,8892402627248079315142),(986,9039976582034362949807),(987,72846562340430663319314588),(988,1071983718196175011),(989,8818561578617231671459),(991,71939757254703061325463715),(992,8781713157803979694253),(993,1396149973305196582),(994,11275280441),(995,25234309241),(997,105564391546937),(998,126458199302230),(1000,76473561119662243826942147),(1002,136905573802137),(1003,1139541013624791229),(1004,139104597401793),(1005,1139544861915701441),(1006,136905574113481),(1007,170428262187030),(1008,11437445228900892688425),(1009,196819762864169),(1011,206721072300153),(1012,210014305083451),(1013,16712007859),(1014,1139544861915447452),(1015,8228117156068765073567),(1016,1080992566315180096),(1017,136355146301539),(1018,1040449725517078678),(1019,139104932602009),(1022,8892402627248079429833),(1023,16108044399),(1024,15435964527),(1025,16108011631),(1026,1917027),(1027,8892393620597372362925),(1028,1603350193733214249),(1030,990912328639266975),(1031,1099007515788984483),(1032,1053954476615459010),(1033,128106796474565),(1035,210013029670971),(1036,1053947873505157184),(1037,72544220132995625156960456),(1038,139102919516320),(1039,210014305083454),(1041,1747441190875791432),(1042,195720653922377),(1043,196270409736286),(1044,62129588387908),(1045,8633832893362184159272),(1046,3505286745255513014295),(1047,1067458677488173212),(1048,122060556214425),(1049,14056842373115293614154),(1050,117659019452456),(1051,8892402629995650359469),(1052,132505916776608),(1053,210013633863759),(1054,136905573605529),(1055,127008828309650),(1056,15504007314),(1057,10403119255),(1058,869298094524989593),(1060,1062978720179380399),(1061,1720545485716340783),(1063,136905372541112),(1064,9187564044323544047768),(1065,14093717843563721900062),(1067,131404525985950),(1068,208915598630972),(1069,1396207703839719480),(1070,27985199123),(1072,210012828524606),(1073,23576857680353086241341468),(1074,210013902397502),(1075,1720437187243892823),(1076,208915598417965),(1077,851282594758877330),(1078,210014103625815),(1080,544997684500004920),(1081,132506051117257),(1082,1139544862318362811),(1084,139104597450939),(1086,130306960498860),(1088,70126184003807081819349128),(1089,7896035213850658939016),(1091,15235383493),(1092,208915598770267),(1095,8080520683831013228691),(1096,1720437187243679803),(1098,1139544862318485724),(1099,126457461932231),(1100,8560118009301235474568),(1101,60480052273193),(1102,206716306726953),(1104,210013029670943),(1105,227055728517170),(1106,9187577533129911623826),(1107,139104932954332),(1108,10940022933),(1109,170428262187046),(1110,1139544860908855483),(1111,195720318345284),(1114,74054897792164145543757970),(1116,1053963822665654466),(1117,1523763),(1120,1638487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2193973,get4 s2193973 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2193973 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d618583190989 0x55410280e70b11 0x59a073c02f01ea 0x9b4073819b022e) (w 0xbc087858881cf 0x10520aac00b024b 0x125c262819f82f2 0x8c1788155037f)) (q (w 0x3dc136826901ce 0x106414440e78016 0x804115415581d2 0x125c0aa802105e2) (w 0xf407383bb005e 0xd041c6880d00f2 0x3a420d807d04d6 0x3a60bb811681cf))) (q (q (w 0x6fc01781a901e9 0x4d408d8166822f 0x556119863a8237 0x9dc3b186990275) (w 0x9ac13680bf0756 0x66209dc0e700fa 0x1ce41654199826a 0x6620dfc50b0246)) (q (w 0x6fc2b982018436 0xeac3e385b70d7e 0x209c2e142838c36 0xa0a15cc6610cca) (w 0xa24210800b01ee 0x177421b42838046 0x1a6414182810572 0xeac13b80e70276)))) (q (q (q (w 0xd041c68079101a 0x1f4135826d017e 0x8c110850081cf 0xd041c6807901ce) (w 0x1d7209dc07d04d6 0x1afc36c850b0906 0x39a141c4e10b6e 0xa0c36542b98a02)) (q (w 0xeac1dc828f0cd6 0x4ec14082b9043e 0x9ac073826d017e 0x87c08b428380fa) (w 0x9a4141841b0a02 0x39c363826d101a 0x4ec010826b0682 0x60c20a411780fa))) (q (q (w 0x8140a4828382fe 0x11ba147c50309a6 0x10ac147821f04ee 0x4ec0108281022e) (w 0x9a4136826b017e 0x39c01e807d0016 0x98c0d0802e81cf 0x7c14441178776)) (q (w 0x9ac1c680090e26 0x4ee03e80e70682 0x1064213855f0d71 0xeac13b81170276) (w 0x1c4c048880d10d6 0x2fc1a0838d0012 0x1f4073826b04da 0xeec21f413b807a))))) (q (q (q (q (w 0xa3c15b83da851f 0x1c4c048801f0276 0xd041c680e70012 0x140209dc07d04d6) (w 0x4ec1c6880d10d6 0x9ac1a0800901ce 0x9ac1a0838700fa 0xf8433140e780fa)) (q (w 0x141c24181228277 0xade36383da8247 0x15241e388a30b09 0xae63b181af0c3a) (w 0x131423b855b0a0d 0x812165c7630342 0x84165822b0572 0x9dc15b83cd0512))) (q (q (w 0xee421284230756 0xf413684ad082e 0xd041c6807901d2 0xeec01780e704d6) (w 0x17a2074c07d077a 0xd8c2f342b786da 0x16c41c642cb86be 0xef4211826b0682)) (q (w 0x229c03e80e701d2 0x1d340b340e981ce 0x68413142eb83f6 0x6660cc802285e3) (w 0x83c0cc430b843a 0x9dc21782e70502 0xd36165864e8333 0x4442c287a30add)))) (q (q (q (w 0x35c1a683e10b86 0x6bc1448277088a 0x3dc0cc841d09b6 0x9b434c83ab0016) (w 0x8140bb825e8223 0x44600181108333 0x7740ce877d05cd 0xeac13b8111083e)) (q (w 0x67e0be819e8223 0x15a4173c5c30c2d 0x6fc34c85d906cb 0x3a408882770756) (w 0x39c1dc838d00f2 0xbc13680bf007a 0xd04135880d0776 0xd8c2f840bf80fa))) (q (q (w 0xd942e640e98ca2 0x10bc140830a8223 0xba140c00b01ee 0xd961dd830b877a) (w 0xf6a1e3c3190941 0x1b1c1c687130122 0x1f413583410012 0x39c4538387017e)) (q (w 0x1f603e834104d6 0x12b41b240bf8e22 0x2fc136807d06f6 0x82410e82b8817f) (w 0xdf401e827705c6 0x125c0c180bf0772 0xe7c011819b098a 0xa2421383650792)))))) (q (q (q (q (q (w 0x45a073c07d05ee 0x172408984f5041e 0xeac34985070bae 0x11dc07383b9077a) (w 0xe4401e819b098a 0xf2c1e48365017e 0x1f417b839f0046 0x193c414865081cf)) (q (w 0xee407386fd06c2 0xeac03e839104ee 0x2fe03e839d017e 0x17f432186730c5d) (w 0x108c14440e78c42 0x2fc03e82f70227 0x1da413c85d6822f 0xa24256841d0ec6))) (q (q (w 0x9dc388826d06ca 0xdec1d582f70722 0x2fe08b80bf00fa 0x2fa08bc4dd0e15) (w 0x82205fc07d073a 0x40c28f419b843a 0xa22136c6050cb2 0x107414442b985ee)) (q (w 0x193c1b0866086f7 0x13641bf82e28793 0xac05a82c88797 0x36c213843c887f) (w 0x10f61a0838f1086 0x65c08d821d0cd5 0xc6c2dc802f09c2 0x1a14216849d04f2)))) (q (q (q (w 0xf413b835b087a 0xa2436388130722 0x1d943b1838f00fe 0xd0405f839f0046) (w 0xbdc443871d050e 0x9dc3a0411b80fa 0x1c741cf80230eca 0xa24213811b110e)) (q (w 0x148221ec07d05ee 0x2fc363843d01b6 0x1aac366443d8236 0x46c21e86850d32) (w 0x221c1c882770eca 0xbdc1cf80230e3a 0x2cc1ec411b80fa 0x1b1c08d843d8106))) (q (q (w 0xe7c38e838f0012 0xbdc1438341017e 0x634348411b80fa 0x163c20280fd0316) (w 0x1d8c13c80bd0d4e 0x4d4140849d0d32 0x1d9424e831b005e 0xe3c1cf807f0046)) (q (w 0x2fc1c8803d04ee 0x1b1c443871d1026 0x10a408982870682 0x1f417b82890236) (w 0xe3c1cf843c807b 0x24363871d017e 0x1f417b82870682 0xf603e839d007a))))) (q (q (q (q (w 0x1a6427882450b99 0xe7c01187650792 0x10641a083550d26 0x1c744438289050e) (w 0xf405f839104ee 0x44e03e82f71026 0x20c05986c707b1 0x9ac1c780970012)) (q (w 0x1f408980390682 0xe603e839d017e 0xd04017807f071d 0x1f417b837a8107) (w 0x20a01cc03d0072 0x4e409a800d0536 0x1f619d838f0102 0x142204bc1610455))) (q (q (w 0x2fe2db86bf0372 0x1ed2089c24105e1 0x1cc208dc5990926 0x16643c6418b8736) (w 0x134c0798206848b 0x9ae0c583d481e7 0x3ce26982e301e5 0x20434a82e30315)) (q (w 0x1e4167802284f3 0xa061a08389070e 0x9d4224831703a5 0x31401741d385ae) (w 0x74e1a081d28537 0x1a32178c1bd111d 0xbc40a542f78442 0x18543f185f68297)))) (q (q (q (w 0x1f1c2df85930c2e 0xe3c1cf81308637 0xd5c44b837b870e 0x19421e4c33b0b56) (w 0xcb406d440586c2 0xf42222c3ab087b 0xe7443944478316 0x2cc04880d888df)) (q (w 0x2ce10f85008123 0x20b2241c1d509c1 0x40c20381c7069e 0x9fc22d83f4869f) (w 0x121e10b8862890b 0xf613b87490079 0x15fa24ec2d105f9 0x14140588403060a))) (q (q (w 0x1afc2df859302e2 0x22ba058c3df0b6e 0x17242c3845b00e2 0xb441cd82fc80e3) (w 0x354135430588c2 0x118c41b426b8046 0xd3a135c32d04d6 0x164c2db867f06e6)) (q (w 0x1b540ea83df0b7e 0x164c0b883730162 0xd3e2db86bf0b7e 0x406080848b0ee9) (w 0xf6424884930429 0x120a10ac32d04d6 0x29c128434f869e 0x1b542a78675032a))))))) (q (q (q (q (q (q (w 0x21a4058852d0a52 0x16e403885c9042e 0x164c0b885c10a46 0x13842db86bf0b7e) (w 0x11dc0588508814f 0xc1405385fb04d6 0x16dc2c386bf007a 0x129c1b984e10b72)) (q (w 0x29e19683df0756 0xdbc2ef80db0f95 0x18241d5832d014e 0x29e18d8431069e) (w 0x132c058c4850a51 0x146c24680af0b3a 0x19fc35f85b90b0e 0x2c42be40db8b6e))) (q (q (w 0x943cc83b70996 0x1d7428486d501b6 0x85c43485510696 0x10d42538373049a) (w 0x1afc2dc85c90b0e 0xc12012c5b70cfe 0xf5a058c4610072 0x8b406782630432)) (q (w 0x12442498509005e 0x2c413584770972 0x1afc2dc85c9065a 0x76401240db8b6e) (w 0x120c1d580db0c6a 0x10c405386010cba 0x10c41d5846f0636 0x17240388486804b)))) (q (q (q (w 0x1bdc285861d014f 0x4042dc85b70d7e 0x36e27085bf0b26 0x161c06d88090c39) (w 0x183206dc4e10b72 0x2c436c847704d6 0x10c401280db065a 0xee402140db8636)) (q (w 0x142a06dc1d501b6 0x172435f8869014e 0x16e42db84890916 0x9343e584e10db2) (w 0x5c61dc8214814f 0x2c405385fb106a 0x10c406d8609065a 0x6a2053c0250636))) (q (q (w 0x1314225817702ba 0xeec36284cf066e 0x140444a80b1077a 0x117c1ce832d08de) (w 0x29e18d8431014e 0x1afc06dc75d0a15 0x5de126889d0b6e 0x5dc31a81710aa1)) (q (w 0x5c419480b082e3 0x10c401280a70c02 0x19c443440258636 0x6f413c40a79012) (w 0x96012861a8163 0x5c61f881bb0f7d 0x620bbc143005d 0xd5a012c025084e))))) (q (q (q (q (w 0x21120cac00d00a6 0x9430d421583b6 0x8741208262804b 0x1e7424987c08433) (w 0xe1c39b838a849b 0x68424980a884d7 0x6060c082068153 0x9e626981ef00f2)) (q (w 0x82a182c0c50fdd 0x133c08d431b8376 0x194404786548237 0xf4415983548653) (w 0x19ac27042b38676 0x1be012806e866f 0x18721a7c0250c31 0x1272037c61500de))) (q (q (w 0xe740374373864e 0x113c18984a2876f 0x119c0d68197056a 0x6b60d985b6832f) (w 0x128c122866b09c2 0x134c1fc82b508ee 0x19f428184cf09a2 0x2941dc88828367)) (q (w 0x140c22784d10392 0x1ac04983f1003a 0x1d44254409381a6 0x161c35b85a50806) (w 0xf7c23e869d0b0a 0xa1c04984530c2a 0x7c00e80f90016 0x3b43c3811f0366)))) (q (q (q (w 0xedc30c842b0022 0x24e012842d00de 0x65c0b38137005d 0x1bd4168802300ea) (w 0x133c26881d30766 0x29633e80390a06 0x7c13c824905e5 0xdc0a0830281f3)) (q (w 0x1a4035802f008a 0x19ec380861e806f 0x1afc30a847d008b 0xdc0e584e10b6e) (w 0x74c1d9807501f2 0x140c26784d109a6 0x34c00f80110072 0xf415e4037814a))) (q (q (w 0x12a418e83df08fa 0x161c2d48593007b 0xcdc23e85b90b7e 0x94215842d0022) (w 0x1d6229861500d7 0x10b430c8093006e 0xedc03780250856 0x1e43d081ee806f)) (q (w 0x11f40d6409389a2 0xdcc1bc8615066e 0xdc1db806f0072 0x1d4012842b069e) (w 0x16a401e4037869e 0x17642ed85690e7e 0xde01b861a807b 0x1ac03ac4550c2d)))))) (q (q (q (q (q (w 0x185401280370c32 0xf40aa886480d7 0x2f4215842d0022 0xdc33084550cb6) (w 0xde012806b0cca 0xf5440e83bd1105 0x76c008839d01ae 0x94215842d006e)) (q (w 0x4f4178403780de 0x14841dc82b2807b 0x10ac0378037073a 0x24c27f4025804a) (w 0xde33e83a30d16 0x13ca035c0530019 0x3541eb406f8422 0xe1c44b83548127))) (q (q (w 0x7042d640a58676 0xbb41c740f9880e 0x19cc34b872a826f 0x5561b186548283) (w 0xd5a0cbc1a304b9 0x30403441ad8886 0xb540ab41b3816e 0xe3c176838882af)) (q (w 0x185201dc03b0ace 0xc4c16d41c187be 0x74e05b83d88393 0x7be311835f0c41) (w 0x11a108c35f056d 0x3042a14245873e 0x35c03483d91106 0x108c212801703be)))) (q (q (q (w 0x108c1e4860f0422 0x85c3414211804a 0x161c2e4885d0d6a 0x1ccc146855308b6) (w 0x9f40d881410ce6 0xf7c1af85ff0c62 0xccc15785528283 0xf7c0a0863f01ce)) (q (w 0x109421183c90422 0x108c1e481ef004a 0x1932073c61d004a 0x108c32183c906be) (w 0x102073c02501ce 0x23c30e414180b6 0x39e07381ef8c32 0x17d2108c2fb08e9))) (q (q (w 0xac441415582aa 0x97606b81df0592 0x1ea2073c0e70c29 0x13743ed427988aa) (w 0xbd4155826a851b 0xe7438686c50a2e 0x26c1ea426b8e6a 0x229c0b2826b0452)) (q (w 0x39c26e839d0e6a 0x58c27e4025804a 0x17dc39d860c81cf 0x15dc2a9804c8453) (w 0x210c1ab404d8362 0xabe199804c8557 0x132426384630949 0x9400184e48567))))) (q (q (q (q (w 0x7860f084ec804b 0x15da15bc1df09d9 0x59443e42bd8ec6 0x2560fd809485db) (w 0x20da178c3f10f6d 0x7412642f388d6 0xc0e26a8702849b 0xd72042c4f90109)) (q (w 0x9040cc434f828a 0xc0e1f783028333 0xf52042c0850f15 0x9ac385435d819a) (w 0xdce0ef884e84d7 0xece211832d0e09 0xdcc21280171105 0xede15b80d703be))) (q (q (w 0xcb43c980131101 0xfc61db84230793 0x7821fcc8bb0999 0x7743bc4403884a) (w 0x18641d988c08857 0x183429e808f08a6 0x6e444a88028767 0x143c1fc85d8885b)) (q (w 0xecc30e839d085a 0xbc30a83ab0006 0x8c419983bd0776 0x704308860d004a) (w 0xfc416543b38c16 0x11e2165c611076e 0x1874307828d0856 0xb2c30c808f06be)))) (q (q (q (w 0x18541d983bb077a 0x13f2165c0250c22 0xe841d183790dca 0xb5c04143a390ea) (w 0x13ec17b84fc8767 0x19e05d806685ef 0x1a8205dc2e30291 0x14320a4c4750422)) (q (w 0xdc17b42e3817a 0xa2617c8288806f 0x8aa0a4c1650291 0x58407d422b82ca) (w 0xede421838e85f3 0x18d42fd85350c6d 0xb8c3c0874287e3 0x122171c2e30eba))) (q (q (w 0x1d430c409f813e 0xfe60e685f680eb 0x10b632b889b0c05 0x16a413684550451) (w 0x2f4171842d0bb6 0x22e41c4426d87e2 0x1f7c0a342e3871e 0x225c1db41c5838a)) (q (w 0xede19d835506ae 0x185a06dc12301b5 0xfc6278812388ae 0xd62216c1bb101d) (w 0x604105443180a6 0x137404288ac8303 0x7be0f78614810b 0xbdc1bc82f507a1)))))))) (q (q (q (q (q (q (q (w 0xeca17bc39d0e6a 0x321d9c0290056 0xecc03f80b10132 0x165440d83d28887) (w 0x82a227c0b70056 0x62c1f14457869e 0x17b404785f088df 0xca6194864c88eb)) (q (w 0x11e641e842f09c9 0x11d2241c1df0a25 0x1e404b436386c6 0x9ec1068205024e) (w 0x49e014802d0306 0x17d2243c18b0501 0x13a2246c64b06da 0x6f437c449d83c6))) (q (q (w 0x128e1de8442893f 0x54204fc09f0301 0x13fc1118379064e 0xeac1364151873a) (w 0x1dc17b80370f62 0x1ec406f82908447 0x7ba111c0770446 0x54603b822302a2)) (q (w 0x88e19483630c39 0x198a0a5c14b0301 0x199c31e860904f2 0x1dc371815084db) (w 0x13a40ef822282a3 0x1dc0a8842b010a 0xa4623a85f48447 0xbc1dd83230da5)))) (q (q (q (w 0x1dc11182430482 0xeec2a2422382a2 0x88c1b984230792 0x1de165807702a2) (w 0xee401282f703dd 0xbac26d415180ee 0xc9425d84bf04e2 0x1f41db806107b2)) (q (w 0x225c212818b071e 0x1b8c27284e9014a 0xee419d835706aa 0x1dc1dc802502a2) (w 0x841cd83e2804b 0x96001802480c3 0x1de20783170821 0x1f6189830f0819))) (q (q (w 0x29615186ad0019 0x546208827b0819 0x105411f80e50e35 0x43407287248447) (w 0x12840c24271881e 0x5c424d802e84f7 0x107c08584108597 0x10340c384a085d7)) (q (w 0xfec32241878822 0xd8e22083548653 0xd5204bc09707b9 0x137445643738542) (w 0x13742738084876f 0xf8e14e86768793 0xe8a15dc2970575 0x9bc00643a389ba))))) (q (q (q (q (w 0xe1c1c4807f02a2 0xd0c0de83b487f7 0x11d60c484a08823 0x54437686b3081d) (w 0x4de09b8752894b 0xde4256c1390415 0xe860dd83a10d1a 0x12e616a84990d61)) (q (w 0x1a5225dc01f0f5d 0xbda09bc081026e 0xc26d42f789ba 0xecc00681bd097b) (w 0x126c2d743b38e52 0x137e00682d7005e 0x1841d984a50162 0xece17b80250e52))) (q (q (w 0x21220e9c1d30945 0x1a5401e802f05da 0x11bc19781d309be 0xecc20e82f700c2) (w 0x14ca01ec729004a 0x6ec01280618006 0x110c16541d3807a 0x129403f84568597)) (q (w 0xece0a281bb0596 0x123402ec05d0a11 0x113c12280648887 0x9405280170886) (w 0x19605b80c1045a 0x11dc116805d0c39 0x1fc105820f0766 0x5140dd81d3094a)))) (q (q (q (w 0x9417b803d0596 0xf740b188488183 0x11bc16480b7005e 0x1920e9c41d0596) (w 0x82c107834f08ee 0x6ec005800700fe 0x107417b82cb028a 0xf406081d30676)) (q (w 0x126c11f4065804a 0xcec1518065005e 0x2c060841d03a6 0xf6012803d000e) (w 0x19631e823304d9 0x1912060c505037d 0x9f432381d388f6 0x25425e424585ce))) (q (q (w 0xfcc07b81670597 0x4d401481790216 0xb2e01482ca869f 0x183a1d9c2330c19) (w 0x113e30b8443904a 0x115e2e685690c32 0x3dc41e815509e2 0xb2c102816709a6)) (q (w 0x62c09a83910e52 0x1a64012840f02fa 0x12941a782f707e6 0x62c041838f0052) (w 0x341fd826f0526 0x1ca40c381370882 0x20e01e82f7004a 0x91402e86a90e85)))))) (q (q (q (q (q (w 0x17342e785690b36 0xe44162806509ea 0x12f40fd869b071e 0x1a6420e841f041e) (w 0x55617b8025007a 0x3cc0c080b7005d 0x1e240338090816f 0x136c27182c9016e)) (q (w 0x9420e841f002e 0x5ec104406782aa 0x9bc0c5827b026a 0xbdc1f9838f0712) (w 0x4dc006841f01ee 0x59c137819e816f 0x74a079c281070e 0x15a425582e704fa))) (q (q (w 0x13c42e785a90b9a 0x62c0b3818d0c32 0x80c01780f30722 0x19c03280b700fe) (w 0xfcc34c841d02aa 0x34041841f01ee 0xbdc012803d026e 0xbc03f80b680cf)) (q (w 0x19c24382010436 0x4dc07b800d06c6 0x9404183f3083e 0x19e39482f7007a) (w 0xe3c1cf807f012d 0x2c25d82db070e 0x5843cb80fa8107 0xbdc25282050106)))) (q (q (q (w 0xbc09f83dd0376 0x20e00582e300fe 0x15a404bc2df0651 0x9b427880b78b9a) (w 0x6641e8822d0722 0x840b0832f040a 0x107c20e84e301f6 0xf7409f80ed0106)) (q (w 0x1a64171807f005e 0xbdc01e80250a66 0x20e03381bb0016 0x1eec23a811d024d) (w 0x42411d84a102fa 0x1ffc02e40f38376 0x9c4116861d023b 0xbe41ee80290942))) (q (q (w 0xbdc10781bb01e6 0x94033803d09d6 0x812079c08309a2 0x38c207812788ea) (w 0x103a09ac1bb01c2 0x1fc250820b01ca 0x3cc09a83dd0052 0x19c0dd803d004a)) (q (w 0x19405b84f281e7 0xf434c841f01da 0x94079841d05ee 0x47403240b7841e) (w 0xa42508223045a 0x1c10780b707ba 0xf417b841f0376 0x94079841d0546))))) (q (q (q (q (w 0x20c19d80670016 0x38c0938414816f 0x82a070c1bb01c2 0xa403f84a10e5e) (w 0xa8c05b80e107ba 0xf401280f3083a 0xcec03381bb0016 0x128411140b78106)) (q (w 0x2c00380290486 0xbe407040078376 0x1074151800707ba 0xcec05b84e709ca) (w 0x19c005808309a2 0x112a003c025007a 0x11ba01ec13d08c6 0x105c247803d0dbe))) (q (q (w 0x1ca43f584bc80cf 0x20e0128007082e 0xb8a05bc7eb0409 0x1c64017807f0dbe) (w 0x105c03380830016 0xe1a003c025000e 0x55c39480678316 0x20e25c82d50932)) (q (w 0x386160811909d5 0x187434c811109e1 0x3414e827504ee 0xe1c1c783910102) (w 0x1c394808300fa 0x1d62071c2f7004a 0xfcc01c83e30006 0x1ca404182f701c6)))) (q (q (q (w 0xaea071c025000e 0x6ec03040f38646 0x44601280e300c3 0x4662f8836d0c8d) (w 0xafc1e980630025 0x18e14b832309d6 0x18441af82330c5d 0x171c35f80c100ba)) (q (w 0x1a64032811d09e6 0xdfc031805d841e 0x394124820d0f0a 0xac17b80770212) (w 0x940038083005a 0x134407181bb0016 0xf2a031c1110676 0x1e12060c18b0492))) (q (q (w 0xc04011405d80ba 0x81c09c8079070a 0x105208ec1bb040a 0x7f41c5830f0626) (w 0x17408e82f901d6 0x107c19d81bb0492 0xfcc0058367083a 0x30417b808300c6)) (q (w 0xac01680e30222 0xc0202ec025000e 0xf2c0c54063859a 0x18c10e811c8183) (w 0x87425640c18182 0x6ec1cd818b06fe 0x59c0768096823b 0xf4c06a80230272))))))) (q (q (q (q (q (q (w 0x12a4255831d031a 0x17642ed85690b52 0xd3204bc21d0a12 0x123408c809708f6) (w 0x47403183f30d32 0x5c060822d0906 0x1b7c20e836707e6 0x134419d805d09ce)) (q (w 0xbdc071800b0222 0x9400380830056 0x13040af844680bb 0x105c24a8325098e) (w 0x1e012800700ba 0xb400682490161 0x1c1f683eb0056 0x4dc420405d804a))) (q (q (w 0x1c1f484d500ba 0x1240a0405d804a 0x1c44079801704ba 0x340408695073e) (w 0x18e012802b06e6 0x139c03181370019 0x135c26a84cf00ba 0x1c1f483ed07d6)) (q (w 0x1c26786eb004a 0x1761dd8007804a 0x1c1dc81e103d1 0x5fc0c1840e80c7) (w 0x171c35f81be8107 0x5f40bc840e812f 0x1bbc10780b68163 0x1c1d5809700ca)))) (q (q (q (w 0x1294017808300c6 0x9402e8007077a 0x127c16b800c80c7 0x30624d814308a2) (w 0xef4252830b00c6 0x18e012805d000e 0x13ca05dc0bb0419 0x9e2032c065012e)) (q (w 0x185c30685f70466 0x18c20f8619012f 0x5240a54063804a 0x50c228838305ae) (w 0xc2c071c8490936 0x9402e800700c6 0x1ca4030c02500c2 0x3b615187b880c7))) (q (q (w 0x8342528189083a 0x1af2079c02f027e 0x83404c80e50942 0x18c0798029018a) (w 0x13641a0833b0702 0x174003802500c2 0x254167838c80c3 0x13741ce873506f2)) (q (w 0xef420883b5001a 0x104429d8061000e 0x168c111406380c2 0x31404c84a104e2) (w 0x1dec1c080f30052 0x18c00581bb0a66 0x17403084dd0822 0x103202ec007004a))))) (q (q (q (q (w 0x1a7a030c3150632 0x130c23984e50456 0xbc24b80830162 0xe8c20b8061094a) (w 0x9402e8007077a 0x1294060802e80c7 0x105c0308063077a 0x18e012800700ba)) (q (w 0x18403187190615 0x1c012805d082e 0x171c3d1834c80bb 0x83c074848d0dde) (w 0x1c02e82b70756 0x342208293016e 0xbc041849f02a2 0x940038061094a))) (q (q (w 0xac41dc80a480c7 0xfcc17c81dd0252 0x8141be8383043a 0x6ec1ee810d041a) (w 0x54402e80630016 0xbc041849f0162 0x940038061094a 0xe0c167819a80c7)) (q (w 0x20e120828304ea 0x9940c685cb0509 0x136c27184830232 0x107420f80170756) (w 0x9041dc80630d32 0x9400383bb005e 0x172c1a6409980ba 0x120c1318119031a)))) (q (q (q (w 0xbf41e68099012a 0x9bc1c680790046 0x107c00b83ab0106 0xfcc01c8699083a) (w 0xbc12083b900c6 0x17401280070776 0xa0c24f40398316 0x80401c800d0546)) (q (w 0xee41dd802f0482 0xfcc20e805d000e 0x94031841f01ee 0xf7417c81988073) (w 0x138c1dd81bb005e 0x1c01c81bb0a66 0x94031841f00ba 0x341dd80f28073))) (q (q (w 0xd041a1833b0702 0x1c012803909b2 0xc540c280608073 0xdf401783c70742) (w 0xe41e483b70482 0xe602e8007004a 0xa341dd80e3005d 0x1c02e8039004a)) (q (w 0xeec07987288073 0xcec1a084d9004a 0xef400380390702 0xf3410c4039800e) (w 0x125c0d0870f0f2a 0xba031c0610616 0x18c02e40838e32 0x940038039082e)))))) (q (q (q (q (q (w 0x340de80ba8073 0x133c272405d8052 0x145c32440638072 0x19204ac39d06f2) (w 0xeac10780950d32 0x9401c83e9099e 0x2040178181000e 0x107c01c84d71082)) (q (w 0x1c1dd802500c6 0xbc04f804080cb 0x120c02d88410102 0x139c031841d002e) (w 0x133c00383b90776 0x9401c84d709aa 0x105c031401780ca 0x17200bc025002e))) (q (q (w 0xfa400b807f018a 0x1c01c83eb07da 0x9f422e4007804a 0x5e2b586210c4e) (w 0xe603e826f02a1 0x1dc14b832301c1 0x16e13785b28083 0x4c202ec10b0825)) (q (w 0xdec16d82e3003e 0xfac1f1802e80c7 0x18e031835680cb 0x186a040c771105d) (w 0x70439e40958cd6 0x13fc04084fa8133 0x176210805c8103 0x1de1f6810900ed)))) (q (q (q (w 0x27e0af816504c5 0x2de186831907b1 0x1dba03ec07d05b5 0x2ee27e84fb0442) (w 0x119c3b740c189ba 0x22c00d40e189fe 0x6e27884f505c2 0x18f2045c0b10e1d)) (q (w 0x8e40a340e3872a 0x3ce019804e81d3 0x36207bc4dd09d1 0x2761e883d9013a) (w 0x1fd43fe805502b5 0x544061835881b3 0x28c1d4411180c2 0x7409e82b48147))) (q (q (w 0xcb420c82c0803b 0x17642658590823b 0x49e08185090e4e 0xb02070c68b01c1) (w 0x2ea098c32d084e 0x40c45540e181c2 0xcf41ab413583aa 0xb60168248826f)) (q (w 0x1314139832505b1 0x139209cc44d0d12 0x1d5a0a0c4dd096e 0x2d40248303026e) (w 0x15c1ec80cd0122 0x14401784dd0fb2 0x124c15984230c1e 0x56409c848f0922))))) (q (q (q (q (w 0xe9c27e876f02ba 0x22541ce845f074a 0x56409c814109ba 0x1dbc1ce84fd02ba) (w 0x225422f83a5074e 0xe9c3f6404989ba 0x76c368413789fe 0xcd441988888273)) (q (w 0x4d2071c63d01c6 0x4c209ac7e30d2e 0xa5c3d941318022 0x51e36282608283) (w 0x526230832b0981 0x220a0a5c243005d 0x1840a841558186 0x54623d85ee80c3))) (q (q (w 0xfac14f811106a9 0x5160a2831a8223 0x190a0abc41f09c9 0x23e323864b011e) (w 0x56619f833d0019 0x112c22882ef05b1 0x57e26a833d0676 0x1ba0b0c4990f59)) (q (w 0x1f0a0b3c5090b16 0xb20bcc1b105ca 0x2244301402d8056 0x177a0bdc6050bf2) (w 0x5aa0bec5fd06da 0x3bc097416b87c2 0x19d42a5816b01e2 0x165c357843b058e)))) (q (q (q (w 0x8dc22a873b0b4a 0x184a077c279046a 0x186c30580ef000e 0x1cec2d386dd113a) (w 0x218430840ef88aa 0x19041b685ea81e3 0x1d9c20b8024825f 0x1cf402481b882d7)) (q (w 0x105c21285570b26 0x182a024c3df0ece 0x17dc306867310f2 0x12426e8767084a) (w 0x1263b384170c2a 0x2b20c0c3390989 0xdb42f6416b82d6 0x61e1178178830b))) (q (q (w 0x1220c2c1850c85 0x1a3c0be418b8fee 0x61407b81cb0472 0x154c2c783e70316) (w 0x21e43ec88bb057a 0x105c21284dd0092 0x1260b587670846 0x186207bc1090425)) (q (w 0x13440ab416b8886 0xd6a0abc4d1093a 0x57a0bec2a100b2 0x13a20afc1590732) (w 0x2720c2c4e510a2 0x27615283090056 0x23a0c5c36d0c1d 0x1862047c29106da))))))))) (q (q (q (q (q (q (q (q (w 0x66630b860d04f2 0x12720bec02b02f9 0x10fc02c419b89a2 0xcf4212809d06b6) (w 0x127436f8157067e 0x1dbc040409d89a2 0x3ac3a783990266 0x41c04784e9023e)) (q (w 0x13540cd841f084a 0xbc0ac84d909a2 0x139404e83bf0782 0xb4c102408f89a2) (w 0x27609f8241041a 0xac06783c10591 0x17342b4844e820f 0x123409788890232))) (q (q (w 0x102c0af81198d32 0x16419d835b02fa 0x126c08c411f867e 0xd4c1df802f047e) (w 0xcfc19e842f023e 0x13a40ee84e50676 0x466047810709a2 0x134407d82f901cd)) (q (w 0xb2412b84fe81cf 0xa0c09983530ede 0x1354017810d01d6 0x41c0ac84d909a2) (w 0x41c1df817c820f 0xcfc08c842f01ce 0x134427481dd09ca 0xbec2624107811e)))) (q (q (q (w 0xc5c12d80d50752 0x1641ad83d907a2 0xcfc01583bf064a 0x28c384410d8676) (w 0xf541ec832b097e 0xcfc1ad88a5016a 0x12426884e50676 0x8e40dc850e8147)) (q (w 0xaf42c785d707ce 0xcc426a87bb02be 0x22ec017815909b2 0x18543f085f6816b) (w 0xaf42a9858f07ce 0x3ec01082d9049a 0xbc04e88bb016a 0xa9405183ab0782))) (q (q (w 0x41c0248417021a 0x139427481cb03ba 0x136419884d1011e 0xcec19f833d02b2) (w 0x8426887d48043 0xec424080c8811f 0x1b542848251011a 0x174435f85230aea)) (q (w 0x183437d82330b8e 0x1bac30c8193072a 0x18542fb861d039a 0xcec268860d0c26) (w 0x236010808f00be 0x155407580fd1155 0x1bc40f88565025a 0x38409b860b041e))))) (q (q (q (q (w 0x39c13e81cf0c2e 0x183430785f70326 0x72c0ac84d909aa 0x12430c84d109d2) (w 0x134441e808f011a 0x8cc093408d8042 0xff430685f71006 0xff423c8020811f)) (q (w 0x27626884a7011a 0x1ac400f802d05b1 0x6e430582f102e2 0x8cc44d817908ee) (w 0xcf40ac83310382 0x40c19d83fd0396 0x134427485f70c1a 0x20f4046809d0c32))) (q (q (w 0x13443ea802109a2 0x210401c40218042 0xc4c25081c90052 0x16c41f807c805b) (w 0x59427f402d805a 0x12426e82ef08e2 0x13740404039914e 0x1f6024805b800e)) (q (w 0xd941dd87bb01d9 0x136c1a0877b04d6 0xd040068767083a 0x13fc37482f909b6) (w 0x1f408b84e70ee2 0x1c26e80391082 0x143a01cc049004a 0x1dcc29b85d70ffe)))) (q (q (q (w 0x1f7445d80170472 0xe3403685dd0756 0x91c10786c50a2e 0x137408b845309fe) (w 0xd0c0248025000e 0xe74024805b0072 0xb6167802c802f 0x172430e806f0c15)) (q (w 0x10ac07485090bae 0x11dc03b8007014a 0x21040068109081e 0x1b9a01cc025083e) (w 0x1284014803900b2 0x3403b8109081e 0x210400b8699083e 0x16c41c5400d804a))) (q (q (w 0xf8c45a80410572 0x1c1b284a10056 0x107c01683411082 0x17cc3774029804a) (w 0x1142eb85c90c3a 0xa4c00a812903ba 0xa4175810b0162 0x210400b841f08ee)) (q (w 0x56012800d000e 0x3a430587ff02cd 0xae00381dd0053 0x182a01cc1a300cd) (w 0x992020c0e902ce 0x10406780390b1a 0x5c34c802b0ffe 0xd041348065005a)))))) (q (q (q (q (q (w 0x42c1b2841f0b66 0x9442080150476 0x5c30e8007001a 0x7743c88024801b) (w 0xae1b9803a802b 0xd0c01283b90dce 0x7b42f2400d801a 0x17c42fa81510bc6)) (q (w 0x1954026863c805b 0xa409d862d0e5a 0x540068699005a 0x1842006c007002e) (w 0x182c2f08805055e 0xd8a00ac0070c1a 0x941dc86e70056 0x1c03140298676))) (q (q (w 0x1dc04183c50676 0x3420f80290016 0x343c98025002a 0x9420f81e0800f) (w 0x10242184007800e 0x14c420400b9082 0x5600184e8801b 0x18c2014c47d0e8d)) (q (w 0x24023402b8466 0xb601b80168013 0x142201bc33d0221 0x1b8201cc481046a) (w 0x98a01dc3c100aa 0x35418c83050d4a 0x1b9438a80418126 0x1ddc264845f08d6)))) (q (q (q (w 0x11e0d3832d084e 0xa6419d83b906a9 0x14e06b8138809b 0x56202cc3b11141) (w 0x18202dc4d50cda 0xd641aa8055001a 0x16c1ac400d80b6 0x69c19680ca80ab)) (q (w 0x18e0c684c480c3 0x19639d85d310d9 0x13a401081cb0d91 0xc45d82390fba) (w 0x17542e481e703de 0x62033c5cd0dba 0x7bc4448613009a 0x19c30d861908b2))) (q (q (w 0x1b60c585e0809b 0x13400187d50fba 0x186422c806700de 0x40c0c3404d83de) (w 0x18541fc808e80cf 0x38c319406f8c1a 0x114c16280fd0e8a 0xa0c4248451082a)) (q (w 0xee41e081250356 0xa7c0d783550756 0x72c3ac842d09b6 0x10bc0058619012e) (w 0x1de274802109ca 0x1dc305804d0c39 0xb72026c7d5107a 0xd543e88275077e))))) (q (q (q (q (w 0xa240708759053e 0x3ca03bc0bb005a 0x71405787550daa 0x15942b085550d7e) (w 0x4dc107859f03e6 0x1b2413c85370c2e 0x3a430685f70326 0x2c03b860b1176)) (q (w 0x13a423c883d0396 0xd2c01084e5009a 0x2e3ea861900be 0x1832026c6970d1d) (w 0x14242ec86dd113a 0x78c00a405f8766 0x15642e087e6802b 0x47203bc0150c36))) (q (q (w 0x17841b8860f0532 0x4e00a861b0026 0xa64370885b0829 0x3f4219840e80fb) (w 0x1f4307800f022a 0x151c35f850b0756 0xfa444e85bf0b6e 0xecc02f84770ffe)) (q (w 0x17dc03b85e107f2 0x5430d80130c32 0xda4308400f8c1a 0x186c2f0800f0027) (w 0xecc0e3400f802a 0x1e3c203405f8206 0x40c1d981c30996 0x16dc33f805f0096)))) (q (q (q (w 0x18342c185bf0b26 0x186c00985b70d7e 0x178430683f903ae 0x5430d800f0c2a) (w 0xebc36c400f8bee 0x1374070401388fe 0x103c150807a802b 0x17e26a8159081a)) (q (w 0x1de22d871f0909 0x40424582350d75 0xf940db85ac80f7 0xc6018834880fb) (w 0x602040c1a30045 0x5ba041c0cf079e 0x11a4362408d83b6 0x232023c061008e))) (q (q (w 0x5fc0874061834e 0x12430d408d81ca 0x108414c800c811f 0x108402d8678801b) (w 0xc9c3d5405b8532 0x7dc0a684388127 0xcc2a685770ee6 0xc1c0278027006a)) (q (w 0x8e43ef884b015e 0x14dc0d8867b0b6a 0xd641f6806a804f 0xce06c82990af2) (w 0x14c201ac1b10c55 0x17242ed821700b2 0x6a04bc58f0b26 0x17641bb83750b6a))))))) (q (q (q (q (q (q (w 0x186a00dc57b0b9a 0x14bc411409d8f8a 0x13602681f88147 0x1402052c0c5029d) (w 0xa5428440b188d2 0x2ee0e88638816b 0x78a062c0030dc5 0x137427487670852)) (q (w 0x954191802e8193 0x2141d582410486 0x13408188bb054e 0x72c3ec86150ffe) (w 0x1f743b3842909d2 0x3242fb804909ba 0x1f6430b87670852 0x12430c84dd0192))) (q (q (w 0x8b404280c6809b 0x1d9c21480c9009a 0x183411880ee809b 0x21623d84350332) (w 0x1ba026c04d0c39 0x10a402681df0092 0x13743ee876709d2 0x83c2b1404d8c3a)) (q (w 0x64c30b813710c2 0x3a42fb80850c22 0x1be30984dd0092 0x19413e83ad1055) (w 0x1ffc30784530c22 0x184c03780150182 0x77c0e5800b107a 0x12430c84dd09d2)))) (q (q (q (w 0x34c14783d4802b 0x1cd4453876d0cfa 0x1241ce8017005a 0x5e26e84e903be) (w 0x77c00b80150c19 0x5aa00ac4dd09d2 0x5d200bc6170642 0x1874026860f002a)) (q (w 0xc3ee80de802b 0x115c37d402d818a 0x3a024c619005a 0x1241ca8613000e) (w 0x1ffc00b4007830a 0x226c2fb400f805a 0x1bac20186150372 0x1c30683b3001e))) (q (q (w 0x100c04c8614800f 0x176439f81850dd6 0x11b2007c3b30a12 0x1ac0da814307de) (w 0xd541ac83ab00ae 0x25c395842d0516 0x19c01080770c16 0x1ec2448051072a)) (q (w 0xfe430980ad014e 0x9430a81c10bee 0x11dc0c286eb0806 0xb43078007001e) (w 0x2c02840078c1a 0x5d4003802d0c1e 0x1b2003c02d0c1e 0x1e00387d5005a))))) (q (q (q (q (w 0x1312004c00900d5 0x1a005c44b007e 0x20ec29740038006 0x3fc013400780b2) (w 0x19fc35f85b91156 0xbcc3b7400f8b6e 0x34200bc32d0a4a 0xc00a402183b6)) (q (w 0x5601d815a8007 0x19f2012c2410295 0xb628083d701aa 0x51c12f80d50101) (w 0x1e7c002403f8d8a 0x1b141d380408093 0x12cc25a84690dca 0x13600e876e8083))) (q (q (w 0x6c40138001009d 0x1d8c0b440018daa 0x1460d8852a809f 0x194a032c0030c35) (w 0xc33240678006 0x1be00181e480d7 0x18ea03bc0030cc1 0xc303407b8006)) (q (w 0x21600187f28103 0x27201ac0030069 0xc04a40978006 0x25636580768007) (w 0x3da04cc51900f5 0x2ec035409d87da 0x2b61f48160814f 0xca05dc4950281)))) (q (q (q (w 0x11ec0774033801a 0x31635b80f88183 0x184a063c33b0c25 0xb4430940c98e52) (w 0x34616b86128197 0x184a06ac2d50c25 0xe7c30940d9873a 0x3861dc861281bf)) (q (w 0x184a071c3bb0c25 0x1fc30940e5877a 0x1e603c861280ff 0x184a073c3110c25) (w 0x37c1e940eb871a 0x14c04b40d381a6 0x206431c40df8242 0xce20c803281db))) (q (q (w 0x5ca077c0c902d9 0x9bc40840f38a7e 0x57421381a881ef 0x3e619684c50982) (w 0x3ba07dc0e702e5 0x29403040ef81b2 0xc06f843d0262 0xf6a030c121012e)) (q (w 0x22a400440a58ede 0x37e02b83d48013 0x1a6034815507a9 0x12207fc3ab0a21) (w 0xcac37f83f70536 0x89c10f86e5044a 0x38c0b640498d8a 0x89c01040e381aa)))))) (q (q (q (q (q (w 0x68c0b282148203 0x1f64044803e8207 0x25c00181cb08ca 0x11c417a80a4807f) (w 0xfc06b80a58206 0x84201fc0970006 0x30c1ea82ed032e 0x35c38388830366)) (q (w 0xfc0f7800d0022 0xc04b81cb0032 0x35c05283f2807f 0x67402b8068814b) (w 0x1f5c01084f70e2e 0x8606b87d90cfa 0x56201fc03f00c9 0xa8405683550212))) (q (q (w 0x4840324069877e 0x22640b1812a815b 0x1b92061c011084e 0x192080c1a70202) (w 0x69c06181038032 0x25c00181cb007e 0x18400c403f815a 0x184400681ee80c3)) (q (w 0x1841b5860f06c2 0x36056809709de 0x12030c0d90a01 0x1e9400480a1003e) (w 0xd8430880d70e0e 0x3430e836b0c1e 0xfc05680030396 0x15c0d64009812e)))) (q (q (q (w 0xf40658022801b 0xfbc0ca401f8892 0x1dba00fc2f1003e 0xfe10a85010346) (w 0x1b12004c00900c9 0xfc11287ab064e 0xfc0248052812f 0x7e063801e8093)) (q (w 0x8f424581050169 0x3441f7844880a7 0x28417880e68143 0x3540b640a180f2) (w 0x205c3f88506815b 0x30e1d980f0816b 0x184430b88670c31 0x18441d685c481ab))) (q (q (w 0x28403f833881e3 0x3ea050c0cb01d6 0x31c0b640c98192 0x3ba075c0e101b2) (w 0x1e40a240ef8d62 0x3441bc80230192 0x32606c80ef0196 0x3be18f818f0961)) (q (w 0x5cc06580790045 0x1dbc07080c701d6 0xd601a84cc8047 0x7ac102818903fd) (w 0x4f403f802f01ce 0x5cc05680d10442 0x31c075802301c2 0x2f436d407981b2))))) (q (q (q (q (w 0x26636d809880ff 0x832056c04300c9 0x7ac28a818310ae 0x15c01b805500ba) (w 0x16c04e84210782 0x11ec11440378532 0x1f9c2df85a90c2e 0x1dc060808080ab)) (q (w 0x1d430c805500f6 0x18e202ac1e7006e 0x15e05e806b0db6 0x21c417f827f0145) (w 0xe411b8003055a 0x1ae05e805d8a12 0x1d62ec86dd066d 0x19430b860d00d6))) (q (q (w 0x2b402a82a900ae 0x1fc03240578206 0x2b402a805701da 0x11ec04c40558206) (w 0x176202bc4050e42 0x182c1998755006a 0x1ec3ff808500ce 0x14201ac05500ae)) (q (w 0xcc4025817b03b2 0xeac33c86e100b6 0x14605e8629016a 0x176436e80a709c1) (w 0x14632f83e100a2 0x14402bc0030689 0x11ec30b40518c52 0x1d422a805c80b7)))) (q (q (q (w 0x176028805b0552 0x16c02e80570c4d 0x19e2028c60d00a2 0x1440324057818e) (w 0xd60818055006a 0x1e2000c36f0001 0xc2011c02308ce 0x3bc19a827f0726)) (q (w 0x11442298087058a 0x1054046844b056a 0x11dc380403187d2 0x15742b882a90062) (w 0x79c2df85a90b72 0x14bc2b686750a82 0x8c01c801300b2 0x186427085b70d7e))) (q (q (w 0xd405680370532 0x200438040138206 0x4c27085b70d7e 0x3f40c840138c32) (w 0xfa437084150096 0x2011c4770532 0x8c31281b1015e 0x1afc33f85b90696)) (q (w 0xeac36184e10b6e 0x1afc07485c5008a 0x2b430c84e10b6e 0x60098103006a) (w 0x4e06380e106a9 0x19400180010c19 0x93c19580628003 0xe280820f06f2)))))))) (q (q (q (q (q (q (w 0xf6a011c6bf0185 0x33416182930e22 0xcb40f480110262 0x8c2db40318832) (w 0x130423482868047 0x4c40ad82c30526 0xcb40f480310022 0xc621b80010832)) (q (w 0x13ec372809b07b5 0xd606c832d09fe 0xd741eb809102e5 0x2ec045802f01ca) (w 0x36401a84cf09a2 0x1a8a01ac419065a 0x401880350046 0xeac06d4031886e))) (q (q (w 0x421b832d07a2 0x8c06c85b70d7e 0x8e018800909c2 0xcac0a4841b0015) (w 0xf43b7850106f2 0xfa4247845f1092 0xc642585a08017 0x140443080f904a5)) (q (w 0x11dc01e876f0192 0x133c28585090756 0x8c22f88790236 0x8cc2c040358002) (w 0x11dc436802a806f 0xde4050803701f2 0x8b41e1876f0a02 0x13842db86bf006a)))) (q (q (q (w 0x46c26984d10012 0x4011845f10f2 0x1404079860a8057 0x3c422f80d9072e) (w 0x1afc29b850b0756 0x16e445d80e90b6e 0x24270802b0002 0xf841a840238046)) (q (w 0x1ff400c402b9096 0x16dc35f850908ee 0x133c270860d0466 0x443c80230012) (w 0x21cc44b8012806b 0xde06c80e101d6 0x2411980bf09c1 0xd601a80398c1a))) (q (q (w 0xd52025c76d0161 0x384075804b01ee 0x15da025c0d9018e 0xaa028c3351176) (w 0x19fc02c80510996 0xff42dc85b70d7e 0x1384253860d03a2 0x8c000804b0012)) (q (w 0xae01c803501d2 0x19fc02c884b06a1 0x2ac01840358d7e 0x7dc02285c50daa) (w 0x16dc29b86bf0cfe 0x2425384e10b72 0x4b430588bb07fa 0xfa4005844b01d2))))) (q (q (q (q (w 0xac22f8435091e 0x1dbc001400b8002 0x148c2848477007a 0x117c2db85c10d7e) (w 0x8cc2708879099e 0xcd406240038012 0x7140e1840107fe 0x1afc33f8035008a)) (q (w 0xc400486d68063 0x129c00180e91176 0xdc0158009086a 0x183400080230016) (w 0xa64209400180ca 0x1cc33e40038832 0x87c1218501040e 0x29404b400b8002))) (q (q (w 0x134406c80e28047 0xb2015c0010fb2 0x32c33c832f0d8a 0x36407580e10056) (w 0xae00087d909a2 0x3840b988310555 0x43ec84d101b2 0x2e0058176805b)) (q (w 0x421b802303d1 0x4052803e8047 0x410f836f0bc2 0xf4417480f68063) (w 0x36407580e10026 0x9e03e80268027 0x16e42db86bf0cfe 0x182c1b7833509c2)))) (q (q (q (w 0xd2c00480310026 0x76c01040318046 0x10dc0f48011012e 0x1dbc00540118002) (w 0x134c01283c30a3a 0x9a005c0010fb2 0x2c305836f066a 0x16e42db86bf0cfe)) (q (w 0xd2c034802b09c2 0x8600480310022 0x11c41918025013d 0x36403080930f56) (w 0x96000821f01ae 0x36401280ff07a9 0x1f1c2db86bf01aa 0x421b81e901ae))) (q (q (w 0x98c18e84ae804b 0x207c1d5822d07b2 0x35c30b847b0e72 0x410f836f0bc2) (w 0x16dc35f85bf0b52 0x185a013c00909c2 0x1afc013860b0fd2 0x2430c84e10b6e)) (q (w 0xae1df81f4804f 0x13841b7800f0bed 0xd2c015800b0c16 0x9c3ec80090086) (w 0x92007c0010042 0xa42ff40218046 0x164c1b087cd0c9a 0x2420284e10b7e)))))) (q (q (q (q (q (w 0x4600780210022 0xefc05b804d07a9 0x43ec84cf0016 0x8445d80dc8043) (w 0xdbc19a85e101ae 0xb400484e10b72 0x3c0008011004e 0x11c036400f80ca)) (q (w 0x122008c00f0002 0x4400080d70202 0x4d430a4011801e 0x8630b85f70c16) (w 0x183c30880150005 0x5e41b5836101fa 0x182c01083350472 0x201a001c3e10012))) (q (q (w 0x106400b876f0082 0x406b8681065a 0x2e40088002802b 0xeac23b804e8007) (w 0x25421e8017002a 0xc31383350472 0x405c80d71176 0x10c3b780de8007)) (q (w 0x35c0448263034a 0x87c43c81130002 0x405c80d70006 0x7a434084368007) (w 0xc06c80010026 0x3d4017400380ca 0xf4406780a904b2 0x1404002832b1072)))) (q (q (q (w 0x10da002c45f0002 0x1bc0068305087a 0x98c2cc86ff0496 0x1dbc0d2808304ce) (w 0x72002c005044a 0x2cc005876f0922 0x43ec84cf08be 0x117c00880048017)) (q (w 0x1f6400584d1099e 0x3c0018001011e 0xe07080568003 0x17a002c0b900c9) (w 0xec20c803302b6 0xd841b586110c1e 0xfd2002c065000a 0x70409183f1068e))) (q (q (w 0x42e485870c3a 0x2bc00f88ba8017 0x1e74284885308ee 0x38421e80d30766) (w 0x36004832d0696 0x187430684450035 0x1c293400f8002 0x22240a9800f042e)) (q (w 0x341ca833510b2 0x1afc33f80b90016 0x16dc36e85c900e2 0x2427080530b72) (w 0x1430a80430c3a 0x1603280190002 0x16ec1ca80030085 0x430e80050c32))))) (w 0x140f780190012 0x650002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h27 h42 h44 h50 h52 h58 h59 h61 h63 h64 h90 h91 h106 h112 h114 h123 h125 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have good : Claims4 f s2193973 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1468,Z2613,Z4042⟩,⟨Z625,Z1720,(R u63 Z2815 63),Z625⟩,⟨Z905,(R u7 Z1968 7),(R (R Z3208 u125 125) u128 128),Z905⟩,⟨(R u71 Z1150 71),Z2315,Z3756,(R u71 Z1150 71)⟩⟩,⟨⟨(R u70 Z279 70),Z1516,Z2683,Z4078⟩,⟨(R u70 Z677 70),Z1789,(R Z2856 u127 127),(R u70 Z677 70)⟩,⟨Z994,(R u112 Z2039 112),Z3335,Z994⟩,⟨Z1198,Z2363,Z3824,Z1198⟩⟩,⟨⟨Z417,Z1562,Z2729,Z4104⟩,⟨(R u71 Z729 71),(R Z1850 u108 108),(R Z2906 u128 128),(R u71 Z729 71)⟩,⟨Z1043,(R u121 Z2107 121),Z3443,Z1043⟩,⟨(R u27 Z1336 27),(R u112 Z2415 112),Z3864,(R u27 Z1336 27)⟩⟩,⟨⟨Z559,(R Z1636 u128 128),Z2782,Z4159⟩,⟨(R u65 Z821 65),(R u6 Z1915 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u65 Z821 65)⟩,⟨(R u70 Z1100 70),(R u44 (R u42 Z2226 42) 44),Z3614,(R u70 Z1100 70)⟩,⟨Z1421,(R u57 (R u50 Z2493 50) 57),(R (R Z4016 u26 26) u90 90),Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1478 u125 125),Z2623,Z4046⟩,⟨(R u6 Z638 6),(R (R (R Z1745 u66 66) u106 106) u114 114),(R u63 Z2823 63),(R u6 Z638 6)⟩,⟨Z928,(R u71 Z1991 71),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z928⟩,⟨(R u71 Z1156 71),(R Z2325 u125 125),Z3778,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1528 u90 90),Z2693,Z4086⟩,⟨(R u7 Z700 7),Z1799,(R (R Z2880 u52 52) u64 64),(R u7 Z700 7)⟩,⟨Z1002,Z2049,Z3373,Z1002⟩,⟨(R Z1210 u72 72),(R Z2380 u106 106),Z3829,(R Z1210 u72 72)⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),(R (R Z1585 u91 91) u127 127),(R Z2747 u125 125),Z4110⟩,⟨(R (R Z761 u8 8) u48 48),Z1869,(R Z2911 u128 128),(R (R Z761 u8 8) u48 48)⟩,⟨(R Z1053 u69 69),(R (R u42 Z2142 42) u58 58),Z3517,(R Z1053 u69 69)⟩,⟨(R (R u27 Z1348 27) u59 59),(R u112 Z2463 112),Z3874,(R (R u27 Z1348 27) u59 59)⟩⟩,⟨⟨(R Z578 u108 108),(R u65 Z1670 65),Z2793,Z4165⟩,⟨(R u65 Z837 65),(R u70 Z1935 70),(R (R (R Z3101 u108 108) u123 123) u128 128),(R u65 Z837 65)⟩,⟨Z1110,(R u44 Z2233 44),Z3620,Z1110⟩,⟨Z1429,(R u121 Z2525 121),Z4022,Z1429⟩⟩⟩,⟨⟨⟨Z187,Z1485,(R Z2644 u123 123),(R (R Z4053 u26 26) u90 90)⟩,⟨(R u70 Z661 70),Z1774,Z2835,(R u70 Z661 70)⟩,⟨Z952,(R u71 Z1999 71),Z3317,Z952⟩,⟨Z1178,Z2329,Z3787,Z1178⟩⟩,⟨⟨(R u1 Z373 1),(R u63 Z1538 63),(R Z2697 u114 114),Z4092⟩,⟨(R u7 Z706 7),Z1829,(R (R Z2885 u52 52) u64 64),(R u7 Z706 7)⟩,⟨(R Z1027 u5 5),Z2064,Z3384,(R Z1027 u5 5)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R u63 Z2398 63),Z3837,(R u57 (R u27 Z1229 27) 57)⟩⟩,⟨⟨Z501,(R Z1612 u64 64),(R Z2752 u125 125),Z4128⟩,⟨Z777,Z1886,(R u121 Z2933 121),Z777⟩,⟨(R u6 Z1074 6),(R Z2196 u59 59),Z3572,(R u6 Z1074 6)⟩,⟨(R u27 Z1382 27),(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3879,(R u27 Z1382 27)⟩⟩,⟨⟨(R Z601 u5 5),(R u65 Z1682 65),(R Z2802 u114 114),(R Z601 u5 5)⟩,⟨(R u50 Z858 50),(R u70 Z1944 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u50 Z858 50)⟩,⟨(R u7 Z1127 7),(R u44 Z2243 44),Z3708,(R u7 Z1127 7)⟩,⟨(R Z1450 u61 61),(R u121 Z2532 121),Z4028,(R Z1450 u61 61)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z1502 u26 26),Z2679,(R (R Z4059 u26 26) u90 90)⟩,⟨(R u70 Z670 70),Z1780,Z2844,(R u70 Z670 70)⟩,⟨Z985,(R u71 Z2004 71),Z3321,Z985⟩,⟨Z1191,(R u42 Z2348 42),Z3805,Z1191⟩⟩,⟨⟨(R u65 Z399 65),(R u63 (R u27 Z1547 27) 63),Z2713,Z4098⟩,⟨(R u71 Z721 71),Z1841,Z2892,(R u71 Z721 71)⟩,⟨Z1035,(R u57 (R u42 Z2074 42) 57),Z3390,Z1035⟩,⟨(R u57 Z1235 57),(R u112 Z2409 112),Z3859,(R u57 Z1235 57)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z1627,(R u50 Z2764 50),Z4154⟩,⟨(R Z786 u72 72),(R Z1900 u69 69),(R u121 Z2944 121),(R Z786 u72 72)⟩,⟨(R u70 Z1091 70),(R (R Z2220 u108 108) u123 123),Z3579,(R u70 Z1091 70)⟩,⟨Z1393,(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3883,Z1393⟩⟩,⟨⟨Z616,(R u50 (R u42 Z1701 42) 50),Z2807,Z616⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u70 Z1950 70),Z3204,(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1142 71),(R Z2301 u61 61),Z3735,(R u71 Z1142 71)⟩,⟨Z1457,(R (R (R u50 Z2565 50) u52 52) u58 58),Z4034,Z1457⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1471,(R (R Z2615 u52 52) u59 59),Z4043⟩,⟨(R Z627 u69 69),(R (R Z1742 u66 66) u114 114),(R u63 Z2817 63),(R Z627 u69 69)⟩,⟨(R u27 Z907 27),(R u7 Z1974 7),(R Z3209 u125 125),(R u27 Z907 27)⟩,⟨(R u71 Z1152 71),Z2317,Z3757,(R u71 Z1152 71)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1517,Z2690,Z4080⟩,⟨(R u70 Z679 70),(R Z1794 u67 67),(R Z2857 u127 127),(R u70 Z679 70)⟩,⟨Z995,(R u112 Z2042 112),Z3339,Z995⟩,⟨Z1200,Z2365,Z3826,Z1200⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),Z1563,Z2736,Z4107⟩,⟨(R u71 Z730 71),(R Z1851 u108 108),(R Z2907 u128 128),(R u71 Z730 71)⟩,⟨Z1045,(R u121 Z2109 121),Z3472,Z1045⟩,⟨(R (R u27 Z1344 27) u59 59),Z2419,Z3866,(R (R u27 Z1344 27) u59 59)⟩⟩,⟨⟨Z570,(R Z1637 u128 128),Z2783,Z4160⟩,⟨(R u65 Z824 65),(R u6 Z1918 6),Z3093,(R u65 Z824 65)⟩,⟨(R u70 Z1102 70),(R u44 (R u42 Z2227 42) 44),Z3615,(R u70 Z1102 70)⟩,⟨(R (R Z1422 u90 90) u91 91),(R u57 (R u50 Z2496 50) 57),Z4018,(R (R Z1422 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1479 u125 125),Z2626,(R (R Z4049 u26 26) u90 90)⟩,⟨(R u6 Z641 6),Z1746,(R u63 Z2824 63),(R u6 Z641 6)⟩,⟨Z931,(R u71 Z1993 71),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z931⟩,⟨Z1158,(R Z2326 u125 125),Z3780,Z1158⟩⟩,⟨⟨(R u71 Z312 71),(R Z1533 u90 90),(R Z2694 u114 114),Z4087⟩,⟨(R u7 Z701 7),Z1800,(R (R Z2881 u52 52) u64 64),(R u7 Z701 7)⟩,⟨Z1003,(R u112 Z2051 112),Z3376,Z1003⟩,⟨(R Z1212 u72 72),Z2382,Z3830,(R Z1212 u72 72)⟩⟩,⟨⟨Z474,(R (R Z1586 u91 91) u127 127),(R Z2748 u125 125),Z4111⟩,⟨(R u112 Z769 112),(R Z1875 u5 5),(R u57 Z2927 57),(R u112 Z769 112)⟩,⟨Z1057,Z2170,Z3519,Z1057⟩,⟨Z1375,(R u112 Z2465 112),Z3875,Z1375⟩⟩,⟨⟨(R Z579 u108 108),(R u65 Z1673 65),Z2794,(R Z579 u108 108)⟩,⟨Z840,(R u70 Z1938 70),(R (R Z3102 u108 108) u123 123),Z840⟩,⟨(R u7 Z1118 7),(R u44 (R u42 Z2237 42) 44),Z3663,(R u7 Z1118 7)⟩,⟨Z1433,(R u121 Z2528 121),Z4023,Z1433⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1490,(R Z2645 u123 123),(R (R Z4054 u26 26) u90 90)⟩,⟨(R u70 Z664 70),Z1775,Z2836,(R u70 Z664 70)⟩,⟨Z953,(R u71 Z2000 71),Z3318,Z953⟩,⟨Z1181,(R u42 Z2334 42),Z3789,Z1181⟩⟩,⟨⟨(R u1 Z379 1),(R u63 (R u27 Z1541 27) 63),(R Z2699 u114 114),Z4093⟩,⟨(R u71 Z714 71),Z1831,Z2888,(R u71 Z714 71)⟩,⟨Z1031,(R u57 (R u42 Z2067 42) 57),Z3385,Z1031⟩,⟨(R u57 (R u27 Z1231 27) 57),(R u63 Z2399 63),Z3839,(R u57 (R u27 Z1231 27) 57)⟩⟩,⟨⟨Z504,Z1616,Z2753,Z4129⟩,⟨(R u112 Z778 112),Z1889,(R u121 Z2934 121),(R u112 Z778 112)⟩,⟨(R u6 Z1077 6),Z2207,Z3574,(R u6 Z1077 6)⟩,⟨(R u27 Z1383 27),(R u112 (R Z2483 u108 108) 112),Z3880,(R u27 Z1383 27)⟩⟩,⟨⟨Z609,(R u65 Z1685 65),(R Z2804 u114 114),Z609⟩,⟨(R (R Z866 u2 2) u26 26),(R u70 Z1946 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z866 u2 2) u26 26)⟩,⟨(R u7 Z1129 7),Z2276,Z3710,(R u7 Z1129 7)⟩,⟨(R Z1451 u61 61),(R Z2537 u114 114),Z4029,(R Z1451 u61 61)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1509,Z2680,(R (R Z4060 u26 26) u90 90)⟩,⟨(R u70 Z673 70),Z1783,Z2845,(R u70 Z673 70)⟩,⟨Z990,Z2005,Z3328,Z990⟩,⟨Z1193,(R u112 Z2357 112),Z3806,Z1193⟩⟩,⟨⟨(R u65 Z405 65),(R u63 Z1549 63),(R Z2721 u61 61),Z4099⟩,⟨(R u71 Z723 71),(R Z1846 u108 108),Z2897,(R u71 Z723 71)⟩,⟨Z1037,(R u121 Z2102 121),Z3413,Z1037⟩,⟨(R u121 Z1260 121),(R u112 Z2410 112),Z3860,(R u121 Z1260 121)⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z1630,(R u50 Z2770 50),Z4155⟩,⟨Z792,(R Z1901 u69 69),(R (R (R u121 Z2945 121) u123 123) u125 125),Z792⟩,⟨(R u70 Z1093 70),(R (R Z2221 u108 108) u123 123),Z3589,(R u70 Z1093 70)⟩,⟨Z1418,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3884,Z1418⟩⟩,⟨⟨Z618,(R u50 Z1705 50),(R u63 Z2808 63),Z618⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u70 Z1951 70),(R (R Z3205 u125 125) u128 128),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1144 71),Z2304,Z3737,(R u71 Z1144 71)⟩,⟨Z1460,(R (R (R u50 Z2567 50) u52 52) u58 58),Z4035,Z1460⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1476 u125 125),(R (R Z2616 u52 52) u59 59),Z4044⟩,⟨(R Z628 u69 69),(R (R (R Z1743 u66 66) u106 106) u114 114),(R u63 Z2820 63),(R Z628 u69 69)⟩,⟨(R u27 Z916 27),(R u7 Z1976 7),(R u63 Z3231 63),(R u27 Z916 27)⟩,⟨(R u71 Z1153 71),Z2320,Z3775,(R u71 Z1153 71)⟩⟩,⟨⟨(R u7 Z295 7),Z1522,Z2691,Z4084⟩,⟨Z686,(R Z1795 u67 67),(R Z2858 u127 127),Z686⟩,⟨Z998,(R u112 Z2045 112),Z3341,Z998⟩,⟨Z1204,(R u112 Z2369 112),Z3827,Z1204⟩⟩,⟨⟨Z448,(R (R Z1582 u91 91) u127 127),Z2742,Z4108⟩,⟨(R u71 Z732 71),Z1852,(R Z2909 u128 128),(R u71 Z732 71)⟩,⟨Z1048,(R u44 (R u42 Z2119 42) 44),Z3495,Z1048⟩,⟨(R (R u27 Z1345 27) u59 59),Z2421,Z3868,(R (R u27 Z1345 27) u59 59)⟩⟩,⟨⟨(R Z575 u108 108),(R Z1638 u128 128),Z2787,Z4162⟩,⟨(R u65 Z830 65),(R u6 Z1920 6),(R (R (R Z3099 u108 108) u123 123) u128 128),(R u65 Z830 65)⟩,⟨(R u70 Z1103 70),(R u44 Z2231 44),Z3616,(R u70 Z1103 70)⟩,⟨(R (R Z1425 u90 90) u91 91),(R u57 (R u50 Z2497 50) 57),Z4019,(R (R Z1425 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1480 u125 125),(R Z2641 u123 123),(R (R Z4050 u26 26) u90 90)⟩,⟨(R u6 Z647 6),Z1749,Z2829,(R u6 Z647 6)⟩,⟨Z937,(R u71 Z1994 71),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z937⟩,⟨Z1163,(R Z2327 u125 125),Z3784,Z1163⟩⟩,⟨⟨(R u71 Z313 71),Z1534,(R Z2695 u114 114),Z4088⟩,⟨(R u7 Z703 7),(R u44 Z1804 44),(R Z2883 u64 64),(R u7 Z703 7)⟩,⟨Z1004,(R u112 Z2054 112),Z3378,Z1004⟩,⟨(R Z1213 u72 72),(R u63 Z2394 63),Z3833,(R Z1213 u72 72)⟩⟩,⟨⟨(R u27 Z484 27),Z1587,(R Z2750 u125 125),Z4126⟩,⟨(R u112 Z772 112),Z1880,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u112 Z772 112)⟩,⟨(R u6 Z1065 6),(R u44 Z2177 44),Z3524,(R u6 Z1065 6)⟩,⟨(R u27 Z1380 27),(R u112 Z2470 112),Z3876,(R u27 Z1380 27)⟩⟩,⟨⟨Z580,(R u65 Z1676 65),(R Z2800 u114 114),Z580⟩,⟨Z845,(R u70 Z1940 70),(R (R (R Z3103 u108 108) u123 123) u128 128),Z845⟩,⟨(R u7 Z1124 7),(R u44 (R u42 Z2238 42) 44),Z3689,(R u7 Z1124 7)⟩,⟨Z1439,(R u121 Z2529 121),Z4026,Z1439⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1496,(R Z2646 u123 123),(R (R Z4057 u26 26) u90 90)⟩,⟨(R u70 Z667 70),Z1777,Z2838,(R u70 Z667 70)⟩,⟨(R Z976 u52 52),(R u71 Z2002 71),Z3319,(R Z976 u52 52)⟩,⟨(R Z1186 u8 8),(R u42 Z2335 42),Z3801,(R Z1186 u8 8)⟩⟩,⟨⟨(R u1 Z383 1),(R u63 Z1543 63),Z2700,Z4096⟩,⟨(R u71 Z717 71),Z1832,Z2889,(R u71 Z717 71)⟩,⟨Z1032,(R u57 (R u42 Z2070 42) 57),Z3386,Z1032⟩,⟨(R u57 (R u27 Z1232 27) 57),(R u63 Z2401 63),Z3854,(R u57 (R u27 Z1232 27) 57)⟩⟩,⟨⟨Z507,Z1619,(R u50 Z2754 50),Z4130⟩,⟨(R u112 Z781 112),Z1892,(R u121 Z2942 121),(R u112 Z781 112)⟩,⟨(R u70 Z1086 70),(R (R Z2217 u108 108) u123 123),Z3575,(R u70 Z1086 70)⟩,⟨(R u27 Z1384 27),(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3881,(R u27 Z1384 27)⟩⟩,⟨⟨Z610,Z1687,(R Z2805 u114 114),Z610⟩,⟨(R (R Z892 u66 66) u90 90),(R u70 Z1947 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z892 u66 66) u90 90)⟩,⟨(R u7 Z1130 7),(R Z2297 u61 61),Z3719,(R u7 Z1130 7)⟩,⟨(R Z1452 u61 61),(R (R (R u50 Z2562 50) u52 52) u58 58),Z4030,(R Z1452 u61 61)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1510,Z2681,(R (R Z4061 u26 26) u90 90)⟩,⟨(R u70 Z674 70),Z1784,(R Z2853 u127 127),(R u70 Z674 70)⟩,⟨Z991,Z2011,Z3331,Z991⟩,⟨Z1194,(R u112 Z2358 112),Z3820,Z1194⟩⟩,⟨⟨(R u65 Z411 65),(R u63 (R u27 Z1552 27) 63),(R Z2722 u61 61),Z4100⟩,⟨(R u71 Z726 71),(R Z1847 u108 108),Z2898,(R u71 Z726 71)⟩,⟨Z1039,(R u121 Z2104 121),Z3417,Z1039⟩,⟨(R u121 Z1261 121),(R u112 Z2412 112),Z3861,(R u121 Z1261 121)⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z1634,(R u50 Z2771 50),Z4156⟩,⟨(R u1 Z795 1),(R Z1902 u69 69),(R u121 Z2973 121),(R u1 Z795 1)⟩,⟨(R u70 Z1097 70),(R Z2222 u123 123),Z3591,(R u70 Z1097 70)⟩,⟨Z1419,Z2488,Z3886,Z1419⟩⟩,⟨⟨Z619,(R u50 (R u42 Z1707 42) 50),(R u63 Z2811 63),Z619⟩,⟨Z898,Z1952,(R (R Z3206 u125 125) u128 128),Z898⟩,⟨(R u71 Z1146 71),Z2306,Z3752,(R u71 Z1146 71)⟩,⟨Z1462,Z2594,Z4036,Z1462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1477 u125 125),(R (R Z2618 u52 52) u59 59),Z4045⟩,⟨Z633,(R (R (R Z1744 u66 66) u106 106) u114 114),(R u63 Z2821 63),Z633⟩,⟨Z925,(R u7 Z1978 7),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z925⟩,⟨(R u71 Z1155 71),(R Z2323 u125 125),Z3776,(R u71 Z1155 71)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1523,Z2692,Z4085⟩,⟨(R u7 Z695 7),(R Z1798 u67 67),Z2859,(R u7 Z695 7)⟩,⟨Z1000,(R u112 Z2048 112),Z3372,Z1000⟩,⟨Z1207,(R u112 Z2371 112),Z3828,Z1207⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),(R (R Z1583 u91 91) u127 127),Z2745,Z4109⟩,⟨Z735,Z1866,(R Z2910 u128 128),Z735⟩,⟨(R Z1051 u69 69),(R u44 (R u42 Z2128 42) 44),Z3512,(R Z1051 u69 69)⟩,⟨(R (R u27 Z1347 27) u59 59),(R Z2434 u127 127),Z3873,(R (R u27 Z1347 27) u59 59)⟩⟩,⟨⟨(R Z577 u108 108),(R Z1639 u128 128),Z2788,Z4163⟩,⟨(R u65 Z832 65),(R u6 Z1923 6),(R (R Z3100 u123 123) u128 128),(R u65 Z832 65)⟩,⟨Z1105,(R u44 Z2232 44),Z3619,Z1105⟩,⟨Z1428,(R u57 Z2499 57),Z4020,Z1428⟩⟩⟩,⟨⟨⟨Z161,Z1481,(R Z2642 u123 123),(R (R Z4051 u26 26) u90 90)⟩,⟨(R u6 Z653 6),Z1754,Z2833,(R u6 Z653 6)⟩,⟨(R (R Z945 u67 67) u91 91),(R u71 Z1997 71),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R (R Z945 u67 67) u91 91)⟩,⟨Z1172,(R Z2328 u125 125),Z3786,Z1172⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u27 Z1535 27),(R Z2696 u114 114),Z4090⟩,⟨(R u7 Z704 7),Z1828,(R (R Z2884 u52 52) u64 64),(R u7 Z704 7)⟩,⟨(R Z1025 u5 5),(R Z2060 u72 72),Z3382,(R Z1025 u5 5)⟩,⟨Z1216,(R u63 Z2396 63),Z3835,Z1216⟩⟩,⟨⟨(R Z496 u3 3),(R Z1609 u64 64),(R Z2751 u125 125),Z4127⟩,⟨(R u112 Z775 112),Z1883,(R u121 Z2932 121),(R u112 Z775 112)⟩,⟨(R u6 Z1071 6),Z2188,Z3550,(R u6 Z1071 6)⟩,⟨(R u27 Z1381 27),(R u112 Z2476 112),Z3877,(R u27 Z1381 27)⟩⟩,⟨⟨Z599,(R u65 Z1679 65),(R Z2801 u114 114),Z599⟩,⟨(R u50 Z849 50),(R u70 Z1941 70),Z3158,(R u50 Z849 50)⟩,⟨(R u7 Z1126 7),(R u44 (R u42 Z2239 42) 44),Z3690,(R u7 Z1126 7)⟩,⟨Z1440,(R u121 Z2531 121),Z4027,Z1440⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1497,Z2678,(R (R Z4058 u26 26) u90 90)⟩,⟨(R u70 Z668 70),Z1778,Z2839,(R u70 Z668 70)⟩,⟨Z981,(R u71 Z2003 71),Z3320,Z981⟩,⟨Z1190,(R u42 Z2346 42),Z3803,Z1190⟩⟩,⟨⟨(R u65 Z396 65),(R u63 Z1544 63),Z2712,Z4097⟩,⟨(R u71 Z720 71),Z1837,Z2891,(R u71 Z720 71)⟩,⟨Z1034,(R u57 (R u42 Z2072 42) 57),Z3388,Z1034⟩,⟨(R u57 Z1234 57),(R Z2404 u48 48),Z3858,(R u57 Z1234 57)⟩⟩,⟨⟨Z513,Z1625,(R u50 Z2758 50),Z4153⟩,⟨(R u112 Z784 112),Z1895,(R u121 Z2943 121),(R u112 Z784 112)⟩,⟨(R u70 Z1089 70),(R (R Z2219 u108 108) u123 123),Z3577,(R u70 Z1089 70)⟩,⟨(R u27 Z1385 27),(R (R u112 Z2485 112) u128 128),Z3882,(R u27 Z1385 27)⟩⟩,⟨⟨Z613,Z1693,Z2806,Z613⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u70 Z1949 70),Z3201,(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1139 71),(R Z2299 u61 61),Z3733,(R u71 Z1139 71)⟩,⟨(R Z1454 u61 61),(R (R (R u50 Z2563 50) u52 52) u58 58),(R (R Z4032 u26 26) u90 90),(R Z1454 u61 61)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1511,Z2682,Z4077⟩,⟨(R u70 Z676 70),Z1786,(R Z2854 u127 127),(R u70 Z676 70)⟩,⟨Z992,(R (R Z2033 u8 8) u48 48),Z3333,Z992⟩,⟨Z1196,(R u112 Z2359 112),Z3823,Z1196⟩⟩,⟨⟨(R u65 Z412 65),(R u63 (R u27 Z1553 27) 63),(R Z2725 u61 61),Z4103⟩,⟨(R u71 Z727 71),(R Z1849 u108 108),Z2904,(R u71 Z727 71)⟩,⟨Z1041,(R u121 Z2106 121),Z3425,Z1041⟩,⟨(R u27 Z1334 27),(R u112 Z2413 112),Z3862,(R u27 Z1334 27)⟩⟩,⟨⟨Z527,(R Z1635 u128 128),Z2781,Z4158⟩,⟨(R u1 Z809 1),Z1905,(R (R (R Z2998 u90 90) u106 106) u114 114),(R u1 Z809 1)⟩,⟨(R u70 Z1099 70),(R u44 (R u42 Z2225 42) 44),Z3602,(R u70 Z1099 70)⟩,⟨Z1420,(R u57 (R u50 Z2490 50) 57),Z4015,Z1420⟩⟩,⟨⟨Z622,(R u50 (R u42 Z1710 42) 50),(R u63 Z2814 63),Z622⟩,⟨(R u27 Z900 27),(R u7 Z1967 7),(R (R Z3207 u125 125) u128 128),(R u27 Z900 27)⟩,⟨(R u71 Z1148 71),Z2309,Z3754,(R u71 Z1148 71)⟩,⟨Z1466,Z2607,Z4038,Z1466⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
