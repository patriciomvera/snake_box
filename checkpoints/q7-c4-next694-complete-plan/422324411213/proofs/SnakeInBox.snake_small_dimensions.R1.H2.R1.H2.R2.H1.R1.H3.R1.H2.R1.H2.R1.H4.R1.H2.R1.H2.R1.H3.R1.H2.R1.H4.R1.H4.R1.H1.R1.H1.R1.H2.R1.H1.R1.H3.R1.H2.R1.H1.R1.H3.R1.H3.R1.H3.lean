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
private def s2473926 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3391851) (lf 286739) (lf 286739)) (lf 97318121824393) (lf 598085) (lf 136905372803273)) (node (node (lf 139273) (lf 16912523388) (lf 139273) (lf 139273)) (lf 11879702695) (lf 5436448837) (lf 7449960495)) (node (node (lf 828746454143238280) (lf 136350717116456) (lf 828746454143238280) (lf 828746454143238280)) (lf 1396149973103820838) (lf 6241804357) (lf 139104664527069)) (node (lf 14966579351) (lf 16980123837) (lf 6376087639) (lf 3195179))) (node (node (node (lf 303109) (lf 3473779) (lf 303109) (lf 303109)) (lf 58827831877675) (lf 118211393167559) (lf 131407546245291)) (node (node (lf 12013707411) (lf 15436144742) (lf 12013707411) (lf 12013707411)) (lf 62126769446957) (lf 1695823) (lf 1974385)) (node (node (lf 120409073885339) (lf 131954281152576) (lf 120409073885339) (lf 120409073885339)) (lf 12953526441) (lf 712777) (lf 3219847)) (node (lf 2617548835) (lf 4228341807) (lf 14967087265) (lf 3350935))) (node (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 128107132035271) (lf 68726792478765)) (node (node (lf 10537345173) (lf 13422362641) (lf 10537345173) (lf 10537345173)) (lf 8855301943827497320592) (lf 16040714443) (lf 1085498367919587504)) (node (node (lf 4093878293) (lf 126458467762266) (lf 4093878293) (lf 4093878293)) (lf 11584834534455803985946) (lf 12765570287955624935450) (lf 3326221)) (node (lf 3020202019) (lf 11806208974138999439392) (lf 15504007363) (lf 3293515))) (node (node (node (lf 1679517) (lf 12885991488) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 129206509478091) (lf 1135039063399415980)) (node (node (lf 963857191810515078) (lf 109961363914776) (lf 963857191810515078) (lf 963857191810515078)) (lf 12685090981) (lf 16174948553) (lf 16980582645)) (node (lf 4228128799) (lf 68723570860061) (lf 6241869901) (lf 3178785)) (node (lf 127005338443943) (lf 5033746499) (lf 128108608643271) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (lf 97318121808009) (lf 109964384813188) (lf 1117024664621465800)) (node (node (lf 1187977) (lf 11274616839) (lf 1187977) (lf 1187977)) (lf 12819226795) (lf 7315628109) (lf 132507192090855)) (node (node (lf 50029859676187) (lf 117660227125306) (lf 50029859676187) (lf 50029859676187)) (lf 1396149972701069334) (lf 6376054855) (lf 139104060407996)) (node (lf 35736342749209) (lf 16980091037) (lf 6376054863) (lf 3309873))) (node (node (node (lf 1351813) (lf 3424633) (lf 1351813) (lf 1351813)) (lf 10994736874783114616866) (lf 127007486173379) (lf 1071986469458690250)) (node (node (lf 14161207443) (lf 16107233392) (lf 14161207443) (lf 14161207443)) (lf 97318524526761) (lf 7449747535) (lf 1657386792662171696)) (node (node (lf 120409073868947) (lf 119860189937736) (lf 120409073868947) (lf 120409073868947)) (lf 16711622825) (lf 5839069209) (lf 3350935)) (node (lf 3422871587) (lf 106115691405487) (lf 122060556337312) (lf 3473729))) (node (node (node (lf 237585) (lf 3473791) (lf 237585) (lf 237585)) (lf 3288703013) (lf 936859236700815496) (lf 68727060930637)) (node (node (lf 47830836387863) (lf 14630469649) (lf 47830836387863) (lf 47830836387863)) (lf 417827) (lf 8781650092566125297862) (lf 1085497268139327664)) (node (node (lf 10537361557) (lf 138553095848026) (lf 10537361557) (lf 10537361557)) (lf 105015911276699) (lf 121510733439179) (lf 3260687)) (node (lf 11611185315) (lf 106115691323553) (lf 1053968771877191842) (lf 3244369))) (node (node (node (lf 385041) (lf 14362386518) (lf 385041) (lf 385041)) (lf 1433647) (lf 120410416439491) (lf 1957999)) (node (node (lf 3825410069) (lf 128653061865496) (lf 3825410069) (lf 3825410069)) (lf 16443023509) (lf 745555) (lf 25233924152)) (node (lf 6375596059) (lf 11658900734477227884572) (lf 68725718605853) (lf 3195173)) (node (lf 1035923583015338118) (lf 13624713411) (lf 131407143297191) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (lf 128105521225897) (lf 56629748359235) (lf 1117024664621220008)) (node (node (lf 1204243) (lf 12885426183) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 15906480331) (lf 132507192058031)) (node (node (lf 50031738740763) (lf 131953878499386) (lf 50031738740763) (lf 50031738740763)) (lf 8120705081) (lf 12617996332616565440534) (lf 25636487230)) (node (lf 10805829785) (lf 35738356244511) (lf 14967070927) (lf 3424567))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 8486430125394151096454) (lf 1071985919098699946)) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 6375989319) (lf 1657386792527724592)) (node (node (lf 981886983952621714) (lf 136352864600136) (lf 981886983952621714) (lf 981886983952621714)) (lf 136902151184537) (lf 991257) (lf 3547567)) (node (lf 11476967587) (lf 105565935485086) (lf 14765654176) (lf 3457347))) (node (node (node (lf 630829) (lf 1089553) (lf 630829) (lf 630829)) (lf 7315365933) (lf 1044949476249731208) (lf 139104396091627)) (node (node (lf 84023517438318590189256710) (lf 16107044881) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1532083) (lf 114912858317001) (lf 203416228479026)) (node (node (lf 14832378013) (lf 138553901154406) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 122610245001371) (lf 3227927)) (node (lf 3154452519) (lf 869299194305118384) (lf 195719646969892) (lf 3424597))) (node (node (node (lf 1302673) (lf 15436128358) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 981897982156300482) (lf 62129856929839)) (node (node (lf 101715094462613) (lf 102265856147496) (lf 101715094462613) (lf 101715094462613)) (lf 1098979476094877844) (lf 14698602707) (lf 136905574121656)) (node (lf 10805829787) (lf 139101174472891) (lf 16980353243) (lf 3211559)) (node (lf 31339370061863) (lf 14161600707) (lf 1071984270166769830) (lf 3506533)))) (node (node (node (node (lf 873787397950718084) (lf 3539313) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118005452542083208) (lf 56630687948871) (lf 13355938164705535475786)) (node (node (lf 5570224147) (lf 14362001415) (lf 5570224147) (lf 5570224147)) (lf 62125695688745) (lf 14832738501) (lf 1080995317913796782)) (node (node (lf 102815008792731) (lf 117660629778496) (lf 102815008792731) (lf 102815008792731)) (lf 35737953443865) (lf 122060220809366) (lf 210014103650366)) (node (lf 12953329821) (lf 532543) (lf 122610245099727) (lf 3391803))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (lf 129205167055019) (lf 44535120453701) (lf 62129722712109)) (node (node (lf 10182728842672787832836) (lf 11275477032) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132504104607917) (lf 14966989007) (lf 132507191877809)) (node (node (lf 6241361947) (lf 128657222615126) (lf 6241361947) (lf 6241361947)) (lf 33539064487979) (lf 51133398278171) (lf 3195149)) (node (lf 15235080355) (lf 11806208975238779568176) (lf 811075) (lf 3227975))) (node (node (node (lf 1286277) (lf 11275378728) (lf 1286277) (lf 1286277)) (lf 15906218155) (lf 12175256455500821782594) (lf 139104127639725)) (node (node (lf 118208171532435) (lf 16912449553) (lf 118208171532435) (lf 118208171532435)) (lf 12550824083) (lf 16174948559) (lf 1859795)) (node (node (lf 8117414157133615939732) (lf 136355548954736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026797) (lf 999920078253801626) (lf 3277083)) (node (lf 6912598055) (lf 869298094524989600) (lf 1612349146651181126) (lf 3391835))) (node (node (node (lf 1433759) (lf 16107217008) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 5436448843) (lf 7584211023)) (node (node (lf 101715631349897) (lf 119858042454056) (lf 101715631349897) (lf 101715631349897)) (lf 3825623079) (lf 14698569875) (lf 208915598770268)) (node (lf 10671579287) (lf 139100906021037) (lf 16980353229) (lf 3424553)) (node (lf 10920724719606218129416) (lf 8338874188302428700867) (lf 132506789404841) (lf 3424615))))) (node (node (node (node (node (lf 548883) (lf 3441003) (lf 548883) (lf 548883)) (lf 128104984289447) (lf 630853) (lf 136905372803241)) (node (node (lf 270353) (lf 1187975) (lf 270353) (lf 270353)) (lf 12819243183) (lf 6241787981) (lf 7449927759)) (node (node (lf 828750302635278472) (lf 138549740404776) (lf 828750302635278472) (lf 828750302635278472)) (lf 1396149973103820822) (lf 761925) (lf 139104597410012)) (node (lf 14966841503) (lf 139101174472877) (lf 52232909938719) (lf 3244331))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (lf 58827831894059) (lf 127007486189767) (lf 130307900137643)) (node (node (lf 14161191059) (lf 15704342535) (lf 14161191059) (lf 14161191059)) (lf 62126769446953) (lf 5436465227) (lf 62129856946257)) (node (node (lf 102815008776339) (lf 136352327729216) (lf 102815008776339) (lf 102815008776339)) (lf 12953526425) (lf 991319) (lf 3227907)) (node (lf 2885984291) (lf 4228341791) (lf 14966988961) (lf 3375425))) (node (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703019) (lf 128107132035269) (lf 8389533805)) (node (node (lf 702645114753925252) (lf 13422960712) (lf 702645114753925252) (lf 702645114753925252)) (lf 8855301943827363070096) (lf 14966972615) (lf 8892402629997261095088)) (node (node (lf 6241624093) (lf 128657491050586) (lf 6241624093) (lf 6241624093)) (lf 11584834533905444192282) (lf 12765561280206010400794) (lf 3162383)) (node (lf 3020234789) (lf 106115691421881) (lf 15504007331) (lf 3342667))) (node (node (node (lf 1679533) (lf 13422362629) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 120410282221763) (lf 1080994218401956012)) (node (node (lf 1253401) (lf 117657945423896) (lf 1253401) (lf 1253401)) (lf 12685090965) (lf 8855378520966094717072) (lf 2040053)) (node (lf 6375612447) (lf 68723839311917) (lf 8389369947) (lf 3211553)) (node (lf 127005338427555) (lf 5570650179) (lf 131407277777095) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (lf 128104984289445) (lf 112163408068740) (lf 1117024664621465768)) (node (node (lf 1319057) (lf 11275395112) (lf 1319057) (lf 1319057)) (lf 16040452267) (lf 14027432139) (lf 132507192090831)) (node (node (lf 32437539397651) (lf 119859250413626) (lf 32437539397651) (lf 32437539397651)) (lf 1515577) (lf 6376054807) (lf 1139544861982818492)) (node (lf 35736342732825) (lf 9298023808194401632412) (lf 6376054815) (lf 3326257))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (lf 102816082665643) (lf 127008023044291) (lf 1071986469458690218)) (node (node (lf 12013756563) (lf 16643981319) (lf 12013756563) (lf 12013756563)) (lf 106114751783085) (lf 5302214727) (lf 13577312605488510795824)) (node (node (lf 837756402579759250) (lf 126457259802696) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622809) (lf 8120885273) (lf 3416479)) (node (lf 6644097059) (lf 106115691405471) (lf 14899970208) (lf 3522881))) (node (node (node (lf 368657) (lf 3506559) (lf 368657) (lf 368657)) (lf 4094042157) (lf 8560226109437932765320) (lf 68727060930605)) (node (node (lf 5838675991) (lf 15435874321) (lf 5838675991) (lf 5838675991)) (lf 417811) (lf 1712209) (lf 811091)) (node (node (lf 12684861595) (lf 128658296356966) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 121510733439131) (lf 3293455)) (node (lf 11611218085) (lf 106115557171361) (lf 7315677221) (lf 3342673))) (node (node (node (lf 647185) (lf 14630469637) (lf 647185) (lf 647185)) (lf 3288719403) (lf 129206509461699) (lf 62129856929895)) (node (node (lf 84626873552489231146975240) (lf 131951596797976) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 846777896962130068) (lf 680003) (lf 16712106216)) (node (lf 6375596055) (lf 12953559227) (lf 8389369933) (lf 3227941)) (node (lf 1384489) (lf 14161584323) (lf 1071984270166999238) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (lf 128104984289417) (lf 56630151028807) (lf 1925227)) (node (node (lf 1543675923) (lf 12886007872) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 14027432133) (lf 131407411994831)) (node (node (lf 50031738707987) (lf 136351925076026) (lf 50031738707987) (lf 50031738707987)) (lf 3825541145) (lf 122609976631447) (lf 25636356158)) (node (lf 12953329823) (lf 4362592315) (lf 14967070879) (lf 3473719))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 8486466157489772093574) (lf 1941613)) (node (node (lf 1677893651) (lf 10200743953) (lf 1677893651) (lf 1677893651)) (lf 132504104607919) (lf 7449731143) (lf 132507192107241)) (node (node (lf 1286173) (lf 138551887888456) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 1549304248285069336) (lf 3383707)) (node (lf 15235063971) (lf 105015844126878) (lf 1859683) (lf 3490115))) (node (node (node (lf 9887797121271134814212) (lf 10200743941) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686315) (lf 1663051) (lf 132507057873101)) (node (node (lf 87421443301523) (lf 16107315312) (lf 87421443301523) (lf 87421443301523)) (lf 1466531) (lf 14027448525) (lf 2007267)) (node (node (lf 12684861589) (lf 131957099724906) (lf 12684861589) (lf 12684861589)) (lf 846779546229620890) (lf 120410684874907) (lf 3277079)) (node (lf 56628003282983) (lf 869299194305118368) (lf 1603340847549022244) (lf 3424599))) (node (node (node (lf 1302663) (lf 15704342533) (lf 1302663) (lf 1302663)) (lf 3154468903) (lf 1053955576194228418) (lf 7584211047)) (node (node (lf 101715631349911) (lf 105564391079976) (lf 101715631349911) (lf 101715631349911)) (lf 1098981675118133396) (lf 14430134467) (lf 16712007864)) (node (lf 10805829783) (lf 12685107373) (lf 14832853149) (lf 3227943)) (node (lf 31339370061861) (lf 15235342531) (lf 1071983720075411622) (lf 3539301)))) (node (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (lf 8560118009301034123400) (lf 98530627489893313900199942) (lf 13355938164705535475754)) (node (node (lf 3422773267) (lf 14362402902) (lf 3422773267) (lf 3422773267)) (lf 62126769446959) (lf 15906480325) (lf 1080995317913600174)) (node (node (lf 120407194837147) (lf 119859653066816) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023593) (lf 118211594469526) (lf 3162371)) (node (lf 12953329817) (lf 4362592303) (lf 122610245099679) (lf 3440955))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (lf 129205167022243) (lf 5436416071) (lf 8389501035)) (node (node (lf 86321931657363) (lf 12482723857) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 16040730831) (lf 132507057856721)) (node (node (lf 2214830101) (lf 131955757547606) (lf 2214830101) (lf 2214830101)) (lf 33539064487963) (lf 52232909905947) (lf 3244301)) (node (lf 8338730055520019054755) (lf 11806208975238779568160) (lf 811043) (lf 3162443))) (node (node (node (lf 1417349) (lf 12482723845) (lf 1417349) (lf 1417349)) (lf 11879686309) (lf 12175328513094859710530) (lf 139104396091597)) (node (node (lf 711652314142883974) (lf 92369177608216) (lf 711652314142883974) (lf 711652314142883974)) (lf 12685090995) (lf 14027432137) (lf 1859763)) (node (node (lf 1302559) (lf 138554572243056) (lf 1302559) (lf 1302559)) (lf 35738222026781) (lf 990912328639266970) (lf 3522845)) (node (lf 88859811084653856798556166) (lf 1597507) (lf 1612349146651181094) (lf 3440987))) (node (node (node (lf 1695903) (lf 16643981317) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 5167996997) (lf 7584210991)) (node (node (lf 6789122479188201341064) (lf 126455112319016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228325415) (lf 981902380672499858) (lf 208915598770236)) (node (lf 12819095707) (lf 139100906021021) (lf 16980353181) (lf 3457321)) (node (lf 97318121824421) (lf 1613893) (lf 136904835915977) (lf 3457383))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457387) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168335497) (lf 112713432342723) (lf 132506789159081)) (node (node (lf 401425) (lf 10200743943) (lf 401425) (lf 401425)) (lf 16040468655) (lf 6241755205) (lf 7449927727)) (node (node (lf 828750302635262088) (lf 105565599039546) (lf 828750302635262088) (lf 828750302635262088)) (lf 1396146674166186006) (lf 1531274456344330260) (lf 139104597409980)) (node (lf 8191210140627843104918) (lf 139101174472861) (lf 6376087631) (lf 3309867))) (node (node (node (lf 1122437) (lf 3375481) (lf 1122437) (lf 1122437)) (lf 58827831861283) (lf 127008023060679) (lf 131407411962059)) (node (node (lf 10403111059) (lf 15704580202) (lf 10403111059) (lf 10403111059)) (lf 91880723694654925561987088) (lf 5436465223) (lf 62129856946225)) (node (node (lf 120407194820755) (lf 138551351017536) (lf 120407194820755) (lf 120407194820755)) (lf 16711688377) (lf 712729) (lf 3293443)) (node (lf 3422855203) (lf 516143) (lf 14832771233) (lf 3408193))) (node (node (node (lf 7379382255801213173892) (lf 3408255) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3020251173) (lf 128106595131529) (lf 7584194637)) (node (node (lf 1237015) (lf 14362001425) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 16040714439) (lf 1085498367919390896)) (node (node (lf 85837127663781805736280084) (lf 131956025983066) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105016045559963) (lf 122610379350219) (lf 3211535)) (node (lf 10773096719422698307588) (lf 106115691421857) (lf 15772442819) (lf 3178833))) (node (node (node (lf 918828892453732484) (lf 13422862408) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906349229) (lf 129206375243971) (lf 1135037413930401964)) (node (node (lf 2214797335) (lf 119856968712216) (lf 2214797335) (lf 2214797335)) (lf 12684927125) (lf 1728595) (lf 2072821)) (node (lf 2080595991) (lf 68723839311901) (lf 6241869853) (lf 3277089)) (node (lf 783718705347707014) (lf 97322144410151951708749891) (lf 131407277777063) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (lf 101716168319113) (lf 112163609419908) (lf 1080992019110232232)) (node (node (lf 1450129) (lf 12482723847) (lf 1450129) (lf 1450129)) (lf 12819226791) (lf 13758980293) (lf 132507192090799)) (node (node (lf 50031738724379) (lf 126456320278586) (lf 50031738724379) (lf 50031738724379)) (lf 4362543145) (lf 52232641470487) (lf 7449862207)) (node (lf 10625473221738958618640) (lf 1564735) (lf 12913148743045081579550) (lf 3359031))) (node (node (node (lf 73735) (lf 3473785) (lf 73735) (lf 73735)) (lf 129204361732267) (lf 127008023109831) (lf 1071986469458493610)) (node (node (lf 14161240211) (lf 16644104312) (lf 14161240211) (lf 14161240211)) (lf 132503030849709) (lf 6375989323) (lf 13577312605488510795824)) (node (node (lf 981871590655615122) (lf 128656283091016) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288604825) (lf 991305) (lf 3449251)) (node (lf 3422904355) (lf 105565935583406) (lf 122060556337312) (lf 3547567))) (node (node (node (lf 630801) (lf 3539327) (lf 630801) (lf 630801)) (lf 7315267629) (lf 1044945627757707400) (lf 8389501005)) (node (node (lf 5838659603) (lf 15436226662) (lf 5838659603) (lf 5838659603)) (lf 3959840803) (lf 62127843418185) (lf 811059)) (node (node (lf 14832345243) (lf 131956831289446) (lf 14832345243) (lf 14832345243)) (lf 855787295844221098) (lf 121510733373595) (lf 3326223)) (node (lf 774711505958748292) (lf 106115288670369) (lf 195720318304324) (lf 3375445))) (node (node (node (lf 385055) (lf 14630821978) (lf 385055) (lf 385055)) (lf 3288719399) (lf 129207314800843) (lf 7584211051)) (node (node (lf 88520954929301) (lf 136349643374616) (lf 88520954929301) (lf 88520954929301)) (lf 1098981675520901284) (lf 679955) (lf 136905574121656)) (node (lf 6375858207) (lf 106115557187757) (lf 8389369885) (lf 3309861)) (node (lf 26940786663461) (lf 15235326147) (lf 1071984270166999206) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 56630687899719) (lf 61030211084363)) (node (node (lf 1812111379) (lf 13422362631) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 14832771277) (lf 131407411994799)) (node (node (lf 10404224882845128286226) (lf 138550948364346) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639529) (lf 122609976533143) (lf 210014103650366)) (node (lf 106113677893785) (lf 4362592303) (lf 14967038159) (lf 3522871))) (node (node (node (lf 1122439) (lf 3375485) (lf 1122439) (lf 1122439)) (lf 102816082649251) (lf 8486466157489704943750) (lf 7584194667)) (node (node (lf 1946329107) (lf 10201735192) (lf 1946329107) (lf 1946329107)) (lf 106114751766697) (lf 7449862223) (lf 132507192074449)) (node (node (lf 2214830107) (lf 119861129461846) (lf 2214830107) (lf 2214830107)) (lf 1116998273120665752) (lf 1794139) (lf 3211529)) (node (lf 11476983971) (lf 1581121) (lf 843875) (lf 3162439))) (node (node (node (lf 1286289) (lf 10201636888) (lf 1286289) (lf 1286289)) (lf 11611234469) (lf 58829979623499) (lf 132507057873069)) (node (node (lf 118207768879251) (lf 16643981329) (lf 118207768879251) (lf 118207768879251)) (lf 1466515) (lf 14027448521) (lf 2007251)) (node (node (lf 14832345237) (lf 136355146301546) (lf 14832345237) (lf 14832345237)) (lf 855786745484361882) (lf 999920078253867210) (lf 3424537)) (node (lf 6912548903) (lf 869299194305052832) (lf 195720318058532) (lf 3227993))) (node (node (node (lf 1433735) (lf 15704563818) (lf 1433735) (lf 1433735)) (lf 4228243499) (lf 1053962173398221003) (lf 62129856897103)) (node (node (lf 101715094462601) (lf 109962437656616) (lf 101715094462601) (lf 101715094462601)) (lf 1098981675520786580) (lf 14430134419) (lf 2072701)) (node (lf 12819112095) (lf 12685107357) (lf 139103053766861) (lf 3309863)) (node (lf 10920724715757726105608) (lf 14161633475) (lf 136905372803303) (lf 3359079)))) (node (node (node (node (lf 73733) (lf 3391859) (lf 73733) (lf 73733)) (lf 8560118009301034107016) (lf 118210990497987) (lf 13355929156955920744490)) (node (node (lf 10134659219) (lf 14630838362) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 15906611405) (lf 1080995317645164718)) (node (node (lf 102814874558611) (lf 126456722931776) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023577) (lf 122060220711062) (lf 3187075)) (node (lf 7084274890716363292816) (lf 4362592287) (lf 1004422578034032798) (lf 3522875))) (node (node (node (lf 40134926082057) (lf 3473789) (lf 40134926082057) (lf 40134926082057)) (lf 837765199746654370) (lf 5436416069) (lf 7315742797)) (node (node (lf 10268876947) (lf 12885426193) (lf 10268876947) (lf 10268876947)) (lf 7084346957107568115856) (lf 13893198023) (lf 132507057856689)) (node (node (lf 4093911069) (lf 136353804124246) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051498) (lf 12765570287955625001034) (lf 3260685)) (node (lf 1351717) (lf 11806208975238779502624) (lf 7181492323) (lf 3195211))) (node (node (node (lf 1679493) (lf 12483338298) (lf 1679493) (lf 1679493)) (lf 12685025453) (lf 12175328519692063703115) (lf 139104396091565)) (node (node (lf 7895918115861830975622) (lf 102264782405656) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685041813) (lf 132505178579145) (lf 1728691)) (node (node (lf 2214846491) (lf 138555109113976) (lf 2214846491) (lf 2214846491)) (lf 68723839311931) (lf 999919527894007962) (lf 3490079)) (node (lf 96218610196643) (lf 4765294659) (lf 1612345298024710182) (lf 3490139))) (node (node (node (lf 1695919) (lf 16644087928) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 6241755211) (lf 7449960551)) (node (node (lf 720660063086346376) (lf 128654135607336) (lf 720660063086346376) (lf 720660063086346376)) (lf 4228276263) (lf 761939) (lf 208915598639164)) (node (lf 14966579355) (lf 12953559213) (lf 1135028616763637916) (lf 3522857)) (node (lf 92919941079177) (lf 565315) (lf 136904835915945) (lf 3539303))))) (node (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 128104447402121) (lf 918844288368394372) (lf 136904835670185)) (node (node (lf 663569) (lf 10201653272) (lf 663569) (lf 663569)) (lf 11745452199) (lf 7315497029) (lf 110620845065368920025317422)) (node (node (lf 1269787) (lf 109963645616186) (lf 1269787) (lf 1269787)) (lf 1396149973103722518) (lf 1761367) (lf 139104597278908)) (node (lf 1318945) (lf 16980091053) (lf 6376087583) (lf 3211569))) (node (node (node (lf 1220741) (lf 3408249) (lf 1220741) (lf 1220741)) (lf 10994520702001000833058) (lf 118211393151171) (lf 129207851638955)) (node (node (lf 12013723795) (lf 16107044871) (lf 12013723795) (lf 12013723795)) (lf 91882494582086001678942224) (lf 6376005711) (lf 1657386792662171728)) (node (node (lf 120409073901723) (lf 117661166649416) (lf 120409073901723) (lf 120409073901723)) (lf 12416524441) (lf 8120885321) (lf 3326211)) (node (lf 2886000675) (lf 516127) (lf 14899970256) (lf 3440961))) (node (node (node (lf 7379454313395251101828) (lf 3441023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094009387) (lf 1044949476249747652) (lf 7584194605)) (node (node (lf 2080579607) (lf 14362484822) (lf 2080579607) (lf 2080579607)) (lf 483379) (lf 16040845519) (lf 1085498367650955440)) (node (node (lf 10805813403) (lf 136354072559706) (lf 10805813403) (lf 10805813403)) (lf 103916399648923) (lf 122610379350171) (lf 3244303)) (node (lf 11342749859) (lf 106115691389089) (lf 15772442787) (lf 3211601))) (node (node (node (lf 253969) (lf 14362001413) (lf 253969) (lf 253969)) (lf 8707709976289488486564) (lf 129207314784459) (lf 1135039063399170220)) (node (node (lf 2214797333) (lf 126454038577176) (lf 2214797333) (lf 2214797333)) (lf 16443220133) (lf 712787) (lf 2039929)) (node (lf 4228112411) (lf 11658630518499585654812) (lf 68725718605901) (lf 3178789)) (node (lf 1035920284480454790) (lf 13356277955) (lf 128108608413863) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (lf 128104447385737) (lf 1630279) (lf 1117020816129196200)) (node (node (lf 1712273) (lf 12483354682) (lf 1712273) (lf 1712273)) (lf 16040452263) (lf 14832738507) (lf 132507192058063)) (node (node (lf 32437673615379) (lf 128655343566906) (lf 32437673615379) (lf 32437673615379)) (lf 4362543129) (lf 52232641372183) (lf 25636487262)) (node (lf 106113677910169) (lf 4362592315) (lf 14967070935) (lf 3408183))) (node (node (node (lf 188423) (lf 3539321) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 7896134315035445444742) (lf 1062978719843958954)) (node (node (lf 7748434236364146507923) (lf 16912449543) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783081) (lf 7449731147) (lf 1657386792661942320)) (node (node (lf 981886983818403986) (lf 131954818023496) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184553) (lf 598041) (lf 3482023)) (node (lf 11208532131) (lf 105565935583390) (lf 14899871904) (lf 3391811))) (node (node (node (lf 368669) (lf 1089543) (lf 368669) (lf 368669)) (lf 4094009381) (lf 1044949476249747592) (lf 8389500973)) (node (node (lf 5838725143) (lf 15704342545) (lf 5838725143) (lf 5838725143)) (lf 3959840787) (lf 12396576851988690042896) (lf 679987)) (node (node (lf 12684894365) (lf 136354877866086) (lf 12684894365) (lf 12684894365)) (lf 855787295844221082) (lf 122610245066907) (lf 3227925)) (node (lf 1368103) (lf 7121298999747529801888) (lf 195720318304292) (lf 3391829))) (node (node (node (lf 9961593105864873607174) (lf 15435874309) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 129207314768067) (lf 62129856929871)) (node (node (lf 84122774184073) (lf 138548666662936) (lf 84122774184073) (lf 84122774184073)) (lf 1098981675520901268) (lf 6107619411) (lf 16712106168)) (node (lf 86441664369572614550798358) (lf 106115557187741) (lf 14832853197) (lf 3326245)) (node (lf 31338833174565) (lf 13624729795) (lf 1044962122311188646) (lf 3457381)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (lf 8560118009301034123428) (lf 56630687883331) (lf 61030076801067)) (node (node (lf 1812127763) (lf 13422878792) (lf 1812127763) (lf 1812127763)) (lf 35737416622121) (lf 15906513101) (lf 1080995317913796814)) (node (node (lf 10404368998033204142098) (lf 109964048269376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639513) (lf 122060220809414) (lf 210014103650366)) (node (lf 10805813401) (lf 4362592287) (lf 14967038111) (lf 3359035))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (lf 129204361715875) (lf 1646665) (lf 68727060930667)) (node (node (lf 1946361877) (lf 11274616849) (lf 1946361877) (lf 1946361877)) (lf 132503030833321) (lf 14027448523) (lf 132507192074417)) (node (node (lf 4093878299) (lf 126458199326806) (lf 4093878299) (lf 4093878299)) (lf 1531963) (lf 52233044189259) (lf 3178765)) (node (lf 12013854883) (lf 35738356260913) (lf 876643) (lf 3211591))) (node (node (node (lf 1679505) (lf 11274616837) (lf 1679505) (lf 1679505)) (lf 12684992683) (lf 58829979607107) (lf 139104127639757)) (node (node (lf 118208171548823) (lf 16644186232) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 132505178595529) (lf 2007219)) (node (node (lf 14832607389) (lf 138554169589866) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 999920078253867162) (lf 3195163)) (node (lf 6912532515) (lf 869299194036617376) (lf 1892455) (lf 3359067))) (node (node (node (lf 1695879) (lf 16107044869) (lf 1695879) (lf 1695879)) (lf 7449468971) (lf 1679437) (lf 62129856897071)) (node (node (lf 88520954912905) (lf 117659019165736) (lf 88520954912905) (lf 88520954912905)) (lf 4228325427) (lf 14698569923) (lf 68726792364093)) (node (lf 14966595743) (lf 16980091067) (lf 139103053766813) (lf 3408169)) (node (lf 10920724719606218145800) (lf 15235375299) (lf 132506789404873) (lf 3408231)))) (node (node (node (node (lf 172037) (lf 3424627) (lf 172037) (lf 172037)) (lf 1400875) (lf 127007083520195) (lf 131407546245323)) (node (node (lf 10403094675) (lf 15435874311) (lf 10403094675) (lf 10403094675)) (lf 62125695672361) (lf 8707854109071898132676) (lf 1076488969238724782)) (node (node (lf 120407060603027) (lf 128655746220096) (lf 120407060603027) (lf 120407060603027)) (lf 66524279021593) (lf 999917328870719638) (lf 3195139)) (node (lf 1335331) (lf 516155) (lf 14967087313) (lf 3277117))) (node (node (node (lf 79791760533807327459983364) (lf 3539325) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1053937981860438178) (lf 128106595147973) (lf 68726792478797)) (node (node (lf 10537312403) (lf 12886089792) (lf 10537312403) (lf 10537312403)) (lf 8855234388183685070992) (lf 14966972619) (lf 1085498367919587536)) (node (node (lf 6241394717) (lf 138552827412566) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051482) (lf 12765570287955625000986) (lf 3293453)) (node (lf 2751766563) (lf 11806208975238511067168) (lf 15772475619) (lf 3244363))) (node (node (node (lf 1417373) (lf 12885426181) (lf 1417373) (lf 1417373)) (lf 15906250925) (lf 120410416455883) (lf 1135039063399416012)) (node (node (lf 963857191877664902) (lf 105563317338136) (lf 963857191877664902) (lf 963857191877664902)) (lf 12013838485) (lf 16174948557) (lf 134155586912434)) (node (lf 2214846487) (lf 68723570860077) (lf 1810525) (lf 3522847)) (node (lf 127004935774371) (lf 5033730115) (lf 1612349146650951718) (lf 3211615))) (node (node (node (lf 927837191354318982) (lf 16912449541) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 7315497035) (lf 7449960527)) (node (node (lf 828750302635278484) (lf 131952670539816) (lf 828750302635278484) (lf 828750302635278484)) (lf 4228177943) (lf 680005) (lf 1711436585126035516)) (node (lf 12819095703) (lf 12953559197) (lf 1826911) (lf 3162411)) (node (lf 128104447402149) (lf 5167980613) (lf 128108608430249) (lf 3359083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17ba4afc30b05d9 0xfa4314496183be 0x1cb441d496387da 0x1ba4b3c6f912cb) (w 0x20cc3a249698e8a 0x25ae002806f0e3e 0x145a4b6c1d703b2 0xe7c388496f884a)) (q (w 0xb441b5834e92e3 0x196432b806492e7 0x1e36421878c92eb 0x20c439b4977904a) (w 0x25e600280530e36 0x25ee2e2846f0c5d 0x176a38dc71b0009 0x1c8439c497d8cd6))) (q (q (w 0x1d163a2873980a6 0x1924bfc28d0375 0x18ac31882650922 0x260e1bd89749303) (w 0x1b7a4c2c57500c9 0x75418049878b7e 0x262e06583029313 0x17344c6c72f0fdd)) (q (w 0xd3a4c8c82d131f 0x4a42ab49938756 0x265e40b87fa932b 0xc042ed89998f26) (w 0x1fac41c88269337 0x267e2488702933b 0x1924d0c4910ab5 0x1fa4d1c49104b2)))) (q (q (q (w 0x210c3ff49a58522 0x16dc31d86188fff 0x26a637186de934f 0x26ae2db86350c35) (w 0x26924d6c23b0c61 0x9ac11349a5898a 0x1c7c2dc8004935f 0x123c4cf47218e42)) (q (w 0x26c627486d0933f 0x17424d9c5b50b9d 0x210c3fa49b58802 0x17bc36c851a936f) (w 0x1c124dcc4250bf6 0xf624ddc6e50702 0x208c3dc49bd8702 0x26fe21285ee8f73))) (q (q (w 0x1bb24e0c5970b5d 0x20ac42349c3864a 0x1e5e3998796938b 0x20b23b9c8230ee5) (w 0x16d42e849c7902e 0x20a441588129393 0x27364db88249397 0x20944e7c8431081)) (q (w 0x1bc24e9c71113a3 0x1f3a4eac6e30652 0xe0c03247cf9072 0x1ccc420871093af) (w 0x276e33485ec93b3 0x1dea4eec2bb07b1 0x13842d749c7938e 0x27862bf851893bf))))) (q (q (q (q (w 0x20da4f1c72b0fed 0xcbc37649e59072 0x11b42ae49e78bfa 0x1cbc3bd49e98b32) (w 0x27ae1ae86fc8ef7 0x27b641689970bb5 0x2104399880f0d51 0x27c61bb834e93df)) (q (w 0x1c4a4f9c2bb07ad 0x1c3a4fac7331082 0x20cc3ab49f78cf2 0x1c4c25a87108eaf) (w 0x27ee36a851893f3 0x1ba24fec60713a9 0x1e9a4ffc72d1052 0x1ba2500c8291056))) (q (q (w 0x21043998a03904a 0x20a2503c711140b 0x1b543754a098e5a 0x2836212851c9417) (w 0x1c42507c6010dd5 0x27143884a118ce6 0x1ba433989d29427 0x285632e806493a7)) (q (w 0x146250bc8390fd5 0x28143874a198b1e 0x1b8c19286ee9437 0x287e254870e943b) (w 0x1baa510c6e30ddd 0xa3403f4a238bea 0x289e21285ea944b 0x28a62da86730bb5)))) (q (q (q (w 0x1762515c5b50bb9 0x28be3398a2d8b6a 0x272250ac65b1429 0x1fa2518c0230042) (w 0x20ac3bc4a33939e 0x28d6341870e8ef3 0x1c1a3bec7310ef9 0x1fd45154a378702)) (q (w 0xd5251cca030e66 0x28c44374a3b8252 0x28662788a18947b 0x1d3251fc6db0c55) (w 0x1f94394c06f0e52 0xb441b582ec8e9b 0x290619089dc8fcb 0x1bea50fc4a7143d))) (q (q (w 0x29161ae8a438c86 0x291e2de84150bb1 0x2122524c4d3093d 0x1cbe3f787110e5e) (w 0x1fa23f7c32b1441 0x1b8c3784a4b936e 0x20ac3e94a4d8656 0x293e1cc87128fa7)) (q (w 0x273c41a4a518afe 0x1c4c52ac6f914a7 0x1ccc420871894af 0x17aa52cc7e90ce6) (w 0x209c3744a5b8b7e 0x16cc0e785ec94bb 0x29861cc871094bf 0x21ca531c52310cd)))))) (q (q (q (q (q (w 0x73c2f94a658c76 0x29a63348a1a94cf 0x29ae2ca84210a39 0x1afa536c1dd0431) (w 0x2772537c6c9050a 0x108c2f54a718336 0x29d61c082ee94e7 0x29de196819b0205)) (q (w 0x29e626084b70d8d 0xe0c4c2c5771309 0x1c1a53dc7030e0a 0x196c4c28065070a) (w 0x16ba53dca7b0cba 0x1b1a53ec08b011e 0x12642054a7f8d22 0x17bc34881e49503))) (q (q (w 0x2a0e00b842b0bd6 0x1274032857b0cc9 0x2a1e4cf8470950b 0x2a260cc857b0b55) (w 0x2a2e34881e30bd9 0x275a546c4f10af9 0x29c06d49d7870a 0x1ccc4208970814f)) (q (w 0x102a547c6fd106a 0x1eea548c3e9091a 0xe4c38a47bb9062 0x115c22a89789527) (w 0x14fc29e810d0226 0x202a54ac221044a 0x1bc343874b0fc6 0x27a627889e89017)))) (q (q (q (w 0x173454bc9670fd9 0x2a6e31d86f89533 0x173238dc71d0e35 0x259c414471d8802) (w 0x1cde39b80529053 0x1ba4b3c67d14c1 0x20cc38f47458e8a 0x2a7631a85cc8e3f)) (q (w 0x284c3c84a9f8b6e 0x18ec37d4aa18602 0x18f420185cc9547 0x7542ee463d8b6e) (w 0x32c1c78302954b 0x2aa633e85da954f 0x1aa24b2c9650fd9 0xb1c18141ed83da))) (q (q (w 0x2ab64b28aa29557 0x2abe39687ed0b9d 0x173a558c67d0bb1 0x2ace42087330fd2) (w 0x1572398c7310f55 0x16dc2e747ab88e6 0x1cac3f585ce956b 0x2acc38747eb904e)) (q (w 0x2ae62b88706956f 0x1c3a55dc4f90255 0x19a42ec4abd8cda 0x2b0633486c2957f) (w 0x235a561c2a30d51 0x149445a4ac58a46 0x220c04e80e0958f 0x148c4634ac980e2))))) (q (q (q (q (w 0x37c19581049597 0x220c5648acb11ae 0x1c6045808900e2 0x220e463832b158d) (w 0x2b1a564c3570df9 0x1c404588830206 0x231c56288c70112 0x4c00a85c880e3)) (q (w 0x1ccc40d86d09107 0x16d40eb85da9037 0x1542c7857c918f 0x22fa02ac07100ae) (w 0x22c1858311137a 0xe041ea4057811a 0x293c38988bf071a 0x22c50187331082))) (q (q (w 0x15402b857f011a 0x1c62df862880af 0x230c3f7852f1169 0x26f637086eb0bf6) (w 0x211c562c82b0ff1 0x19cc38a85db158f 0x180429788c28e2b 0xe642da871511a6)) (q (w 0x22d445f88b903aa 0x1c563f78a1d0652 0x211c3c8c82b0f21 0xe6452783011173) (w 0x176c4f1881c917f 0x2332461c1d50da2 0x1bbc37589bd0e2a 0x15fc02b88d70dc2)))) (q (q (q (w 0x7542ed405580aa 0x1c5631985cc80af 0x1fe439688470e1d 0x220e44186de8e5b) (w 0x26b2466c40f157d 0x16f42ec48d38b8e 0x27fc41d48d78cd6 0x1ba24dec6fd135b)) (q (w 0x294c38749e39052 0x1bf255fc6f913ff 0xb441a74acb94a6 0x2b3e421880e959b) (w 0x2b4635388419082 0x2b4e37486431051 0x1cae39588370df1 0x1fd439988350df1))) (q (q (w 0x2b5630186ea8e67 0x1eaa56bc6430b99 0x1be23d5c0150252 0x1fec2ec4ad98c6e) (w 0x1d1c03747fb902e 0x4c00b84fa8e8f 0x2b6e1c9871089f7 0x145a40ac8171029)) (q (w 0x77c2f64add8856 0x28bc563871295bf 0x1c3c4e2881e95c3 0x20543d449c58da2) (w 0x2b964e8870e95c7 0x1c72573c32d079d 0x4aa574c5b50c86 0x190c3534aeb8156))))))) (q (q (q (q (q (q (w 0x1e563d6879495db 0x1cce3218733145d 0x2122577c6270ab9 0x20ac3aa47fb8ff6) (w 0x1fb641587ec8eab 0x1cae353872b1021 0x2b5a3e8c82b0fa1 0xa8c3584ad78b6a)) (q (w 0x176452585cc95e3 0x2bd61f4847295e7 0x1d0a4c7c98f1041 0x16dc4a547439062) (w 0xfd42394af78b6a 0x26c21fac5570ab2 0x28924c7c401131e 0x16f44cd49b18072))) (q (q (w 0x289618586ee9337 0x1baa40ec81d0da1 0xe3c1804af98dc2 0x2bf61868afb858e) (w 0x2bfe487835d123d 0xbc417681530185 0x15e42bd80649603 0x1fe650987f89607)) (q (w 0x1fee36687fb0e21 0x1c4a509cad112e1 0x2c161d38ad18b16 0xeb61d780790759) (w 0x9940a5899f00c9 0x17c33143af8aaa 0xe7c19f4b0780c2 0x20c43da4b09858e)))) (q (q (q (w 0x220e05688828f6b 0x197e32f80630cc1 0xd541a6814b1301 0x1bec4f288108cc3) (w 0x16d42ed4b0b8d52 0x2c3e27086c6961b 0x1fd2588c6070de5 0x190c58547f5959e)) (q (w 0x2c4e10f89aa959f 0x1b7a58ac04114ed 0x73c10a4b1789e2 0x1aa42ed81bd052a) (w 0x107428b4b198b9e 0x2c7624b84489637 0xd3258fc2d10699 0x19f43874b218476))) (q (q (w 0x2c960e783049647 0x1142593ca530df5 0x1b8c3f24b298082 0x6dc0da834c9657) (w 0x2cbe11c834c965b 0xd3252dc42514b5 0x1c7c0024a3f947e 0xaec3028b0e8e3f)) (q (w 0x2cc630186f2961f 0x2cce36084970d8d 0x290a59ac6370df5 0x20de4138839106e) (w 0x1cfe02987e30e7d 0x2cde13e827b0601 0x18a259cc259047d 0x1d0c0374b3b88c2))))) (q (q (q (q (w 0x2cf621684c88e87 0x19259fc6e50e09 0x16b25a0c6530caa 0x20e44004b4389be) (w 0x2d16311855a9003 0x16a25a3c0410209 0x10942234b498afe 0x201640b88049697)) (q (w 0x18a25a6c4f10a2d 0x2d3e23685bf0d26 0x155221cc4390d4d 0x6541ec4b518daa) (w 0x2d56328870496a7 0x2902598c32f1661 0x2d661b58b578336 0x16c25adc8410e21))) (q (q (w 0x10b42f94b5d8336 0x2d86268844896bf 0xb025b1c46d0c5d 0x7142e74b6584a6) (w 0x2a425b3c6cd0592 0x123457a4a918056 0x73601481cc95eb 0x101a206c02b0819)) (q (w 0xac20544078056 0x7a601c81e88817 0xb020f3c03903cd 0xdc07042c1811a) (w 0x79601c81e481c3 0x37206fc03701bd 0xdc06d40dd806e 0x269601d89a481b7)))) (q (q (q (w 0x1124d7c243135d 0xd40214045806a 0x676045819c8087 0xaf2161c08d0585) (w 0x23415f42bd811a 0x30e01380c2857f 0x11a271c08f09c5 0xac2044047806a)) (q (w 0x10c601d84308813 0x10ba219c03b0865 0xec21a442f8076 0x29e01b80a6886b) (w 0x2d92540c02b1501 0xc94595408d811a 0x2e600f80b89657 0x133a01fc01d007d))) (q (q (w 0xcc20d44cf810e 0x76e01881da8837 0xa920e2c0210389 0x20c0c642a5810a) (w 0xa9e04282a6831b 0x2a2a068c02f01a1 0x1b8c56a4a8b8b86 0x27c616889f096cb)) (q (w 0x291a5b4c6e5146d 0x13e43d54a478cd6 0x2ae05588828f57 0x2a0a441c03112d9) (w 0x16d4579496d8022 0x2bce2db898e9507 0x12391c7230009 0x1c9c00247258e4a)))))) (q (q (q (q (q (w 0x1c9e39e8052800b 0x14a39dc73b00a5 0x1d2403740538e82 0x1be3a5806e8e7b) (w 0x5ba0a2c75b0289 0x1d7c0b747418eba 0x1d263d983e482df 0xf923a5c7af07c9)) (q (w 0x208436843e58f62 0x1b4640f86d08eb7 0x1f721f2c81707c9 0x1f9c3a0475d8fce) (w 0x1d263f387488e83 0x5123afc7ad0f39 0x1eb40b741458f5a 0x1e7642187d682df))) (q (q (w 0x1f623ccc8390f31 0x20e43a547ad9072 0x1ebe41c881c8e97 0x1dfa368c82b0da1) (w 0x20cc3b4477f9062 0x1e0641987808ed3 0x1d3a3d8c8330f79 0x208c3a8474f9046)) (q (w 0x1dae411876a8ea3 0x1c8a3d9c8230fa9 0x202439347239046 0x1cf6404873c8e4f) (w 0x1c923dec7e30f81 0x1f8c03747258fc6 0x1dbe3d0876e80df 0x123c5c7a10f15)))) (q (q (q (w 0x1e8402940058f42 0xde01b801880a7 0x6203bc0770031 0xe400c4035806a) (w 0xee01d80188073 0x62039c0730031 0x227400c407580ea 0x1f0644780188f43)) (q (w 0x623eac88b0031 0x221c00c47d79142 0x1f7644b80188fb3 0x623f1c8a50031) (w 0x22c400c47e7915a 0x205e44980189013 0x6240ec89b0031 0x3403f40199152))) (q (q (w 0x3e007807e801b 0xfa008c01100fd 0x11201fc081005a 0x940214045804a) (w 0x11e01280468087 0xd203fc27f0119 0x21b43d04035804a 0x1e8642e87c0811b)) (q (w 0x1f5a3e0c8590fa9 0x21543ec47d590e2 0x1f6643287dc8faf 0x1f9a3eec8750fc5) (w 0x220440447e390fa 0x202643088168fcf 0x6240bc8691039 0x17044b6401990f2))))) (q (q (q (q (w 0x207e0e189b2903b 0x208631482590c61 0xee2411c46f07f1 0x1bc2415c38f061a) (w 0x9840e648318bf6 0x199a419c2f105de 0x17ca41cc6291042 0xbd2421c03b0072)) (q (w 0x4aa436c029004e 0x94c315487580c2 0x17142e380189103 0xc3418788da910f) (w 0x11e04480469117 0xbbc17a82d30399 0x1b7c0d982ec8113 0x17042f5488f85a6))) (q (q (w 0x225e0c080e09127 0x1b7a06ec18101b9 0xbc244dc5c705a6 0x1c4a44ec029004e) (w 0x18ec4a948a1873e 0x16dc2e648a58c86 0x22b652789049153 0x2bdc458c63b0b99)) (q (w 0x2dae0be812a92db 0x22b25b6c66b0c31 0x36c28d48ad9142 0x2aa25b7c07b0986) (w 0x130c21a4aa98b7a 0x23ac57888da96e3 0x37e0c080de96e7 0x2dd601d80370a35)))) (q (q (q (w 0x2dde31888210479 0x18a25bcc07d097e 0x2d043154b7b9682 0x78c2f94b7d8476) (w 0xa2c14781ba96ff 0xc5c18a88da9703 0x2e1611d86609707 0x2e1e1c7835d0771)) (q (w 0x2e265ba83f30a35 0x2e2e25c84c3089d 0xc025c6c22d0c59 0x1ebc4224b8f858e) (w 0x1bba5c9c8a11723 0x1d443a34b958662 0x1c1c1c289748ea3 0x275c3824b978e06))) (q (q (w 0x17ec3754b9992ea 0x2e7608989789737 0x1bb25cfc2c71721 0xe843a246ed8bea) (w 0x19f44e24ba18746 0xe7c18149c58b7a 0x2e963dd87369747 0x2aa25d3c2a30d5d)) (q (w 0xa8c1dc4ba983aa 0x2eb633e8a1a9757 0x2ebe465889f0e89 0x1c6a5d8c3a30e25) (w 0x28ba5d9c4eb09da 0x19cc4b84bb5881e 0x2ee63368970976f 0x1c125ddc6890bd5)))))))) (q (q (q (q (q (q (q (w 0x15dc5cc4bbd92ea 0x155a2bacb970aea 0xebe3838703075e 0xe201ec03d03ed) (w 0xf525ccc011001a 0x139c3684bbf82ee 0x171c118862a9783 0x247c33689209787)) (q (w 0x2f1e339891c978b 0x3425e4c4010ba9 0x1d461818b370ea2 0x7e25e5c5b712a9) (w 0x146a5e6c081010a 0x3144f04bcf884a 0x1e3c42283030e26 0x2f460da823c93c3))) (q (q (w 0x2f4e27584ed0e3d 0x17ca390c5bb0e41 0x1ec44b44bd5884a 0x2f662fb8a2697af) (w 0x8a25edc9970eb5 0x19f44a746178c2e 0x2f7e4b286fa97bb 0x1f025f0c00f0fc5)) (q (w 0x25c08b4be3801e 0x193c37d411782ca 0xb1c5d14be586be 0x2f9e327881e9747) (w 0x2fa61d183a112d1 0x177e41689970bbd 0x7543748977171d 0x2fb63cc87a497d7)))) (q (q (q (w 0x156a5f7c73d0ec9 0x171c36f4bf182fa 0x2fd63bf822897e7 0x101a5f8cbf10aa9) (w 0x156a5fbc3e7087e 0xe4c3894bf996d6 0x2ff62da86d097f7 0x1aa25ffc635123d)) (q (w 0x63214fc29f0c96 0x12342034bef97de 0x7545c7440787d2 0x9c413d81f69803) (w 0x190c0f689b284f7 0x192c37d41ed9452 0x1bf2601c35f0c97 0x18cc3854c0586c2))) (q (q (w 0x30262968932980f 0x245a605c9cf1159 0x14c3e54c0d8a5a 0x19b43884c0f899e) (w 0x304e36a85169823 0x2e5c5de83831605 0x305e2388838982b 0x16c260cc52d125d)) (q (w 0x29f4045808f00aa 0x22e290893080ab 0x1c42047c401153d 0xe861d08a7d8cf6) (w 0x306e04380850d5d 0x2af260ec98d0eb5 0x308654f8c1f9466 0x308e2cb85951731))))) (q (q (q (q (w 0x2e5e5cb857b1829 0x5ac3a6c74d0b19 0x30962908932982b 0x16aa4ecc9d90f45) (w 0x1d7c41f4c278336 0x20d43ce853c8ebf 0x159c2b48ba09853 0x30ae32186b09743)) (q (w 0x287c20087c7099d 0x190c47f4c2d8e72 0x30c629188f6985f 0x9160d182450451) (w 0x14fa619c2b90d89 0x137c2d84c3589d2 0x30e62c2870e986f 0x28d261dc6890bd9))) (q (q (w 0x66c0824c3d8b0a 0x3c0088036987f 0x2dde36d8b769883 0x25a24bec5bd12f9) (w 0x31162588c4382da 0x311e2e085c30fb9 0x1f92624c17901b5 0x1fd43544c4b8646)) (q (w 0x190c13c826f1452 0x1fb45744c4d8ce6 0x3112574cc1b1026 0x50c6268c458e72) (w 0x1bec388824f07fe 0x26cc2e68a310df2 0x203c3f689e5139e 0x16d432188131022)))) (q (q (q (w 0x1a9a1ffc0330ce6 0x19cc32183ff0876 0x17321ffc67315d2 0x21243f688150872) (w 0x190c1ff870f108e 0x7121ffc6730b6a 0x50c21cc73f0eda 0x306c12781a1090a)) (q (w 0x28a40f686f90df6 0x20544d985cd1462 0x21243f68ac513ca 0x16d43218847108a) (w 0x120426741ed8ce6 0x133a574c4b10877 0x263441e86f90906 0x1d0c3e28ae90b9a))) (q (q (w 0x16d43218c1b0d4e 0xcc3888c4d02da 0x7b438784b107fe 0xcc62243ff8ce6) (w 0x173428186f895d3 0x204c40887ed13ca 0xffe2da864307fe 0x1a9c0a1824f1859)) (q (w 0x204c4d986fb1836 0x8c2428a1713ca 0x2a0c39987f7158a 0x19cc0f683ff0bb2) (w 0x2eea0f6c6430b6a 0x30742e643ff8b7e 0x5de0bb819c8e67 0x210654988411585)))))) (q (q (q (q (q (w 0xd941b18483181d 0xf02549c6fb0df2 0x20425ddc3650316 0x17345618c0f942e) (w 0x2ce260ec5b70cda 0x30b656683530512 0x9ce13981a7044d 0x1ba2622c1710b51)) (q (w 0x313e3538c4d9396 0x95e1a7825706a9 0x1e3a628c14d06a5 0x1fb42e64c538f5e) (w 0x16c262bc83b18ab 0xf9c21a4c5989c2 0x3176270844e98b7 0x317e1c78c530605))) (q (q (w 0x31861c3838900c9 0x318e20b841912d5 0x1992632c60108a1 0x1bba633c06100be) (w 0x1a4c5bb4c698dae 0x31ae40d883496ef 0x100c636c3fd12f1 0xcac1c5886c98df)) (q (w 0x1b5c02d805905a2 0x21b62fd842e80b7 0x21a2638c5ed0be6 0x75445f4c738a42) (w 0x149442a833110c2 0x1f0418582c50b02 0x1bac5cd86070faa 0x2346348c730fb2)))) (q (q (q (w 0x2c00480070ae2 0x1f5a634c8690dae 0x16045274c738a4a 0x31a416d870698eb) (w 0xb6e36b86ef0dae 0x21a2634c1ed0fa9 0xa8c4154c778a4a 0x16c1958c3e98f3)) (q (w 0x9c0128c7710aa 0x1b5c375405b85b6 0x31de18586f085b7 0x146a634cc690031) (w 0x2dbc2cb8431014e 0x2dbe36e800b000e 0x145c053807b0861 0x1bba5b7cb6f0a32))) (q (q (w 0x16ec38d43338666 0x17d45b74c7b8b72 0x1b7436b800b141e 0x265c514405b80b6) (w 0xb140ea83010f26 0xb4442e838f0616 0x2400383290f82 0x2dbe19288610016)) (q (w 0x17ec63ec52f10c9 0x16c00c8b6f10e2 0x24003832b0fae 0x71202dc2db0016) (w 0x1bba5b7cbb30ece 0x217202dc6d700b6 0x21a263fc2d1073e 0x148c2c64c818a46))))) (q (q (q (q (w 0x3ea3f0c73d0fc2 0x1fac3744c8382fe 0x30fe61f88548fd7 0x1eba642c19b07b1) (w 0x1ba43f14c878a02 0x24003805b1913 0xe641804c8b8016 0x39407e8854991b)) (q (w 0x61c0628027004a 0x215611c862a81cb 0x323e1d28b370e21 0x1c02d83110fc5) (w 0x30fa648c00b0012 0x9c012830b062e 0x324e02d87e3187f 0x202264ac519102d))) (q (q (w 0x2c0038c911926 0xabc1494c918012 0x1aa264bc1e11927 0x1c4a64cc29b166e) (w 0x322c41289cf18fe 0x1f8a64dc57f1922 0x24003805b0a46 0x31436e8c950016)) (q (w 0x20943c68c7f0606 0x240038c911916 0x16e64d82c50016 0x4f61df813d0771) (w 0xafa072c0e50775 0x16f44614c7f850a 0xdac1a64c8b8cd6 0x325619282f09923)))) (q (q (q (w 0x9c014838105e5 0x27b43744c9b80b6 0x32524f6c1d5062a 0x325602d80270052) (w 0xd9e393879f06cd 0x16aa64ec3df08b1 0x2a3417882f30796 0x9c02e80290daa)) (q (w 0x205c28c805b00b2 0xc0c2bf850b018a 0x1c4e7878d1142 0xe7c163800b0012) (w 0x15ac37c405d9406 0x30fc37a805c8797 0x21f43718c9480bb 0x326a02ec85d00ba))) (q (q (w 0x2400587e70dca 0x1e7a02ec05d000e 0x14c43eb479f8e4e 0x280e04a811490bb) (w 0x1c4a546c4850df1 0xe9c1818c3f82d6 0x326e33f8742992b 0x327e1ab855f0df9)) (q (w 0x2172650c66d1355 0xa41b582eb0646 0x9c0058009000e 0x1bca42ec05d00b6) (w 0x17ec6344ca38c02 0x2174595887c98d3 0x1d3202ec02900ba 0x1bc242ec71313f2))))))) (q (q (q (q (q (q (w 0xa441d84ca58bfa 0x32a63b981da994f 0x1762655c0930ea1 0x9241dc4cad8962) (w 0x21c45118878995f 0x1f041dc81d50546 0xbc4179832906ae 0x2400380290dc6)) (q (w 0x218402d80270016 0xd5c0724cb180ba 0x16c013802905e6 0x396181805d10c2) (w 0x21c43ec8bcf102d 0x1ebc2da852d0a46 0x2c004800709d2 0x23450c8c809967))) (q (q (w 0x31437488271966 0x2400586d50606 0x21f2072c0e5000e 0x39618080e51962) (w 0x31f2640c5630df9 0x32c43888171372 0xcac3e087d703aa 0xa437182f10652)) (q (w 0x9c0058009000e 0x73c18180c500b6 0x1e9c5048c890602 0x2c004800701ca) (w 0x2f4c073850481cb 0x27242e681bf0912 0x12cc4b487390806 0x213c00d85dd0bb6)))) (q (q (q (w 0x288c3ea85b510a2 0x6240c588791962 0xee414b82a3053a 0xd5c3e087d70776) (w 0xbc417983290656 0x20bc374887d0dc6 0x285c3e789970f4e 0x1e3c3c987910f2a)) (q (w 0x24003802901ca 0x218402d80270016 0x1b8c43e40e580ba 0x16c1858311113a) (w 0x39414bc05d10c2 0x1741cc886081cb 0xddc17940e581ca 0x9c01486e50967))) (q (q (w 0x9343a2487180b6 0xeec1dc827102c6 0x1bec38889f90e26 0x20bc4f289cf0e62) (w 0x6c3748827104a 0xe6414b8851109e 0x15ac2b6805d10c2 0xb1c3d088710fce)) (q (w 0x1c004800b01ca 0x14a42788816913b 0x138409388650aae 0x1642d585a7033a) (w 0x1f5c16387a100ba 0x16600580070012 0x211c0658791060d 0x15fc2c78a4f10d2))))) (q (q (q (q (w 0x1f5c3ea81d500b2 0xca41958a230f82 0x158c046889d10fa 0x21c43f382970abe) (w 0x2c07282c70f42 0x21841cc80070012 0xbcc1ab82f100ba 0x16602d80270052)) (q (w 0x13842ee841110c9 0x25a42d787d50e3e 0x58c0c38a231962 0xee443e82710afe) (w 0x27e438887130776 0x28244e787310dd2 0x20ec41a883f158a 0x213c00d80590dfa))) (q (q (w 0xb2c366829710a2 0x1e8443887e70592 0x2400580e5058e 0x1744308399000e) (w 0x9c01482f306ae 0xca442c405980b6 0x1ba41dc887d0546 0x20ec41f8a090e62)) (q (w 0x1744308399052e 0xd5c02c80191486 0x9c01482f105e6 0x1e8443887e700b6) (w 0x2400580e5058e 0xd8c6364027800e 0x22742b6856b0b9a 0x213c00d8ad30c86)))) (q (q (q (w 0x1b3402e886110a2 0x21c43f382c90596 0x285c07282c70f42 0x1b8c3f186e9104e) (w 0xa5c0058009000e 0x114c1fe874a8053 0x11242aa8723081e 0x1f64046873b09c2)) (q (w 0x1c742af85630ad6 0x2400d80070df2 0x213c01580250016 0x964f28a1710a2) (w 0xff428285310171 0x193439d874f0e46 0xd941b180250dee 0x2184428884f0036))) (q (q (w 0xb2c36786cd00ba 0x1e8443887e70592 0x1c004800b058e 0x227437e401b8f9e) (w 0x15fc01488790036 0x20944f289cf0e26 0x1b8c3f186e9104e 0x1f9c14b80270daa)) (q (w 0x39416387a110e2 0xe6400380090016 0x1eba003c05d10c2 0xee2004c2cb09da) (w 0x1be2005c27904da 0x66c1e7401b8abe 0x9e4f287a4804b 0x1c4a014c3b90df6)))))) (q (q (q (q (q (w 0x18a2015c16102c6 0x1c4a02cc555098e 0xe743a2405b8b02 0x23626c86be80bb) (w 0x1c4205cc2950d85 0x7b400c40e58cfa 0x1c7e2c38712852f 0x1d3e1b285690df9)) (q (w 0x2de0c580b70289 0x516088839102dd 0x1bea0b7c5811579 0x2152427c64f06c6) (w 0x25e2428c5bf0d2a 0x21860e18859837e 0x207e4d9881f10b1 0x17ca42cc007172d))) (q (q (w 0x1b745ba48658b7e 0xbcc19481cc90d3 0x210c3ea487185de 0x310a43cc6690ce6) (w 0x734176487d894e 0x25e60a6812c913b 0x8f243cc00710f1 0x52c0954a4384aa)) (q (w 0x21a60038868972f 0x1f625e9c5810e1d 0x1c4c14c438a4e 0x25d600389749307) (w 0x1924c0c0071301 0x1c4d14065800e 0x261600389849347 0x275a53dc00714f5)))) (q (q (q (w 0x1c50a49d7800e 0x2a160038a84942b 0x2d02580c0071601 0x1c3304b41800e) (w 0x2c0e0038b028cc3 0x210a5c4c0071711 0x1c01d4843800e 0x2dd60038b748077)) (q (w 0x1da01cc0070071 0x1c01b4077800e 0x1ce0038072806f 0x1d25bdc00716f5) (w 0x1c5c24075800e 0x2df60038b7c970b 0x15d25ccc0071731 0x1c1d74575800e))) (q (q (w 0x2ef60038bbc875f 0x308a620c0071881 0x1c6304c23800e 0x31861508744800f) (w 0x31b617880a31601 0x300649b8c011211 0x3c008800d0fad 0x2a406e47d7916a)) (q (w 0xc043348a668153 0x2a7a06ec39f12e2 0x1c8a45ac6e9133a 0x1752533c0090592) (w 0xbaa63ec0230042 0x21a2175c2f50dae 0x17b217ac2d305aa 0x13842d3486983c2))))) (q (q (q (q (w 0x25d41c487069913 0x1c0c1bd8a149963 0xde43824cb38e0e 0x15ec5818a15196b) (w 0x16542644cb39966 0x12740ab8064996f 0x1d763ae884a9973 0x32ee194832b0085)) (q (w 0x1bf432483610e6d 0x17f44ea4cbd8df2 0x29f61378a7c997f 0x187c131897f0cc1) (w 0x994032497f8b8e 0xdcc1ba80649983 0x331616882ed1987 0xbc417681531981))) (q (q (w 0x330611d862e82a7 0xb1c4158bed0679 0x18d430c482b871e 0x331e1bb8b1e97db) (w 0x1b02664c38512e9 0x316c2284ccb8576 0x2740704c5b889e 0x16a666c1050206)) (q (w 0x156a667c4ef1722 0xfb42054cd18252 0x335601383ba99a7 0x2a6266bc5630df1) (w 0x159c37c4cd98c86 0x337631d85ce99b7 0xeea66fc12906a5 0xd5c1dc4ce18312)))) (q (q (q (w 0x338e31986a50e16 0x10c2126c24d0771 0x2745804ce587e6 0x1b946034ce785e2) (w 0x11bc2aa4c0786ee 0x262e1cc898a99d3 0x1a9a675c66d15b5 0xee2676c4a7096a)) (q (w 0x30c1794cef86c6 0x33ce1ae86fa99e3 0x1c4267ac64319ad 0x33e61cd8cf78d0a) (w 0x1c424cac4f91329 0x18a267dc67b074a 0x14f437c84530c66 0x318614d8c6099fb))) (q (q (w 0xc1a325c3630c95 0x15b437e4cff8622 0x159c39c4d0186ca 0xb4436f4d038ad2) (w 0x341e09f83ba9a0b 0xe64684c311140d 0x343632887029a17 0x2b0a687c3ef0861)) (q (w 0x176a5adc66d16b6 0xe642da81d50ff2 0x344e32387369a23 0x73268ac31b0dd1) (w 0x6f41764d17835e 0x2a8c2e783571a33 0x1c4a68dc63b0b6e 0x92c1534d1d873a))))))))) (q (q (q (q (q (q (q (q (w 0x348656587109a3f 0xffa691cac70e2d 0x2c321ffc4250bee 0x3496342871104f2) (w 0x173a693c6e10e05 0x1bba0d0c5bb0342 0x9bc1534d298652 0x2aaa137c3bb0782)) (q (w 0x2ecc3d74aab871e 0x8ec3154d2b8e6e 0xda63cf83689a5b 0x1e7e37283770e15) (w 0x31e2697c1b10399 0x34c61ae8cf3004e 0x7924edc1cf13b5 0xc9c17841b7836e))) (q (q (w 0x34d61ae8c789a67 0x2e3a69bc73910f9 0xdc43834d39873e 0x2e660078b989a77) (w 0x210a4d8c0551361 0x1540068011001e 0x2022539ca731a7b 0x154007800d0022)) (q (w 0x3400887d49a7f 0x311a6a0c055001e 0x2946244c478b7e 0x290e0d88a429893) (w 0x2f42687c4bd1a1d 0x171c6604bd1850e 0x2dfe2e18b7e9983 0x270a43ec08710f9)))) (q (q (q (w 0x1b645c449c38dc6 0x2ac62de8ab09713 0x2fb25bcc4c716f1 0x21bc5d74bed8b6e) (w 0x21c63718870975f 0x2182631c03318c5 0x1b3453348618042 0x1a5c03e869894cf)) (q (w 0x1540a480648d2f 0x25b6309896c8d33 0x30724c5c30f1315 0xb1c06e4c1d8c6a) (w 0x2e6602a8b9881bb 0x10410d4d43851e 0x113c249840a9a8b 0x352621a8d47889a))) (q (q (w 0x3c008800d0fcd 0x181c2234d4b80aa 0x353e2108c129a9b 0x1b5c36982390cc1) (w 0x2f6c46b4d5180aa 0x2f6e06b851891af 0x31026a9c5b50b99 0x4aa620c055001a)) (q (w 0x190c4884d55814a 0x356663586f89aaf 0x11ca6adc4251825 0x10545414d5d891e) (w 0x2a026b0c4011abf 0x10c632844f07ce 0x328c2d38331065e 0x319602a860109c2))))) (q (q (q (q (w 0x3442458c5b71161 0x294c5fd4d638cfa 0x8a26b3ccf31acb 0x114c4d341ad835a) (w 0x27fe4ff8a9a9ad3 0x35ae3d788450e31 0x10045414d6d873e 0x35be0ef82189507)) (q (w 0x35c656d8a5319e5 0x168c0cc8b410d89 0x94c15e4d7380aa 0x1be45298a4e9aeb) (w 0x35e60c985aa9aef 0xc226bdc0d300e5 0x1a9a184c39f058e 0x5fc0574d7d8996))) (q (q (w 0x360606c80729aff 0x1b226c1c2b907b1 0x5a45014d858c0a 0x2fd2501c5430a7a) (w 0x18dc39b800b034e 0xcfc19e84890272 0x27ac6798c03171e 0x1e644f2835d058e)) (q (w 0x1cc4412878d104e 0x66c2d7400b905e 0x69e392876c8273 0x2fd61b182a10771) (w 0x35126c3c9ad19e5 0x1b4c5ea4d458c0a 0x3626090835297ab 0x138435f4d8b8dae)))) (q (q (q (w 0x10b46094d8d8bee 0x35560bc8d549b1f 0x8fa4dfc5ff137d 0x11c26c8c01708d6) (w 0x1c0a6c9c4bd07de 0x8f2658c0551962 0x18b42e38d958512 0x443d04d978c52)) (q (w 0x1e8602a800f001a 0x18bc314828b0479 0x366e5638b0c9b33 0x36a6cec28f03c9) (w 0x445f14d9f813a 0x25d43154be380aa 0x170c3e04da180aa 0xc8c0444da38b82))) (q (q (w 0x9c67940898182 0x99413182ea804f 0x330e02a8cc29b4b 0x138a005c00b0dd1) (w 0x369e2d585af092a 0x37a005c3110015 0xe6449040df8a2a 0x1540088be08a2b)) (q (w 0x36a613182f297c3 0x36ae02a80070e0a 0x15410a89bf0089 0x33762db8cdc9b5b) (w 0x44007803b0be1 0x36be02a8b99001a 0xd3c119812100c9 0x36c602a86d7069a)))))) (q (q (q (q (q (w 0x13ae27584ed1105 0xd4c1a6817b12f1 0x36ce128836692f3 0x25d24c1c0551305) (w 0x1544c0497580aa 0x19602a80649303 0x1124d2c0551349 0x154021404580aa)) (q (w 0x268e02a89a28087 0x29ea4c2c0551309 0x1544eb4a7b80aa 0x285602a8a1493af) (w 0x2d02542c0551509 0x1543304b4180aa 0x2c0e02a8b028cc3 0x32008c0550021))) (q (q (w 0x154007400d80aa 0x2dee02a8b7a801f 0x2df25c2c0551709 0x1542ba4b7d80aa) (w 0xebe02a83ae8aeb 0x308a5dec0551779 0x1540034c2380aa 0x216602a8858800f)) (q (w 0x3312659c0551965 0x1540a94cc580aa 0x32ee02a8cba82a7 0x25fa65cc0551971) (w 0x154664497f80aa 0x332636c896e80ab 0x36d6345868d0019 0x32ba6dbc66d0e5d)))) (q (q (q (w 0x9441264caf849e 0x1c444fc880a849b 0x23dc18d89189017 0x99424886669b73) (w 0x1b64469862b1306 0xdec1bc80649b77 0xdbc1b6806486f7 0xd4c0bd812c9b7b)) (q (w 0x7241c382f29b7f 0x3a6e0c6dd0daa 0x26b437d4237846e 0x2e1c7800a935b) (w 0x1d0c4b48d031979 0x300c38989f90b0e 0x273c1d0882713ca 0x1d0c65e4d03904a))) (q (q (w 0xe8e1d18c031742 0x340c1d186791871 0x20944f289cf0742 0xce430d43a3904e) (w 0x211c42288010da2 0x2e8632d80068673 0xbb2681c7070e06 0x1cb45544dc3838e)) (q (w 0x1b8436f472d8cfa 0x16c40bb85a69b8b 0xc5c18888de82ef 0x13dc27c87d49b8f) (w 0x18c44108bd09b93 0x119c0324dcb8db2 0x37362ab85550242 0x1926e7c49b00c9))))) (q (q (q (q (w 0x150a1bec37f06fa 0x3041774dd18ac6 0x326e3408c9a9ba7 0x1a346eac2b10d85) (w 0x3040e682ea9baf 0x376e40a86b09bb3 0x17c253ac6e514e9 0x96c15f4ddd8bfe)) (q (w 0x30c02f81cc9bbf 0x170401b4b019602 0x2a8c4964de18b86 0x96c1604de39266) (w 0x113a160c21b0432 0x5540614de58086 0x3400788169bcf 0x53c0ce4de98022))) (q (q (w 0x10b4006803a9bd7 0x1a446204ded8856 0x1a4c6204def8d1e 0x37842f94df18d2a) (w 0x60c148800e9be7 0xa0c3624df5898e 0x37e64eb87089bef 0x17ca6fdc4e30b61)) (q (w 0x14b44704dfd8856 0x37f401b4dff8a62 0x10ac01d4e019bc2 0x381615782149c07) (w 0x7923afc75f067d 0x10946ee4e07851a 0x2eae18d8baa9bbb 0x147a5cec10d1739)))) (q (q (q (w 0x35c6204e0981aa 0x38360e582ea9c17 0x383e36986db05e1 0x35ba708c2cf1035) (w 0xdf46e94d6f838e 0xb442594dd380ca 0x197459f44b38dca 0x16f446b4e13870e)) (q (w 0x33a627b8ce891af 0x1ba270ac2d906a9 0x25024e6cb0d139a 0x38270bc9510ac6) (w 0xec270cc179014a 0x5e41aa4e1b851a 0x330c6c44e1d82fe 0x18ac3298b411b13))) (q (q (w 0x12743144e1f85a2 0x19b462387d49c43 0x169a3eac8790ce6 0x2a7c49c48798886) (w 0x30844ab4e239276 0xc9c0614e2592b6 0x1552713c2ed05e6 0x124c2d34e298b22)) (q (w 0x38ae2c880170816 0x1c4c716ca330b99 0x38c62e186de9c5f 0x370a719c32905d9) (w 0x1fb42e84dc38652 0x2f765ee89549c6b 0x25740728a3312d9 0x257271bc955129e))))))) (q (q (q (q (q (q (w 0x38d271cc9551162 0x10fc28b4e3595ee 0x38f627389089c77 0x27b633585bd13d9) (w 0x176a71fc4e71275 0x2a7c4ab4e418b7a 0x390e45285cc953f 0x390c54fca9f12b5)) (q (w 0x39160a4812a9c87 0x6ea723c1ed1221 0x4ac144855b0dba 0x3926009800f1362) (w 0x392e0c1817b0ab1 0x5c2044e499c92 0x27d64fa87e89c9b 0x1742727c5231c6d))) (q (q (w 0x2bdc728c57f13ea 0x2dfc0de838d1ca7 0x4ac14885590c52 0x1847248013001e) (w 0xfec2058a911c96 0x38ac726843f002e 0xa44144862a9c93 0x1845fc85549c9b)) (q (w 0x392436c840b1522 0x24625fcc0170026 0x393c724c8f71a2a 0x2bdc2e8898d105a) (w 0x307448e4e4f9c6e 0x395647d894d1296 0x24044aa8c1d1245 0x1ba272bc52312b2)))) (q (q (q (w 0x1c4c4238a0912be 0x1b4c36c855b068a 0xb5c72981bd0376 0xe346608e370afe) (w 0x396e1a2855a9cb3 0x23b272ecdc70dd1 0x396272fc93d0a4a 0x3c11a89b10f3e)) (q (w 0x18d44ad4e598306 0x390a730c8a512ae 0x2bdc38988470fda 0x1e7c731c57f1c87) (w 0x3c5bf8e590c02 0x10fc2d381831bea 0x2a4420484931982 0x5c1c683fb0816))) (q (q (w 0x6ea5fccbf91c56 0xb5c1468df5846a 0x39660cd8ccc9c57 0x39964998527127d) (w 0x99a502c3111409 0xf9c2044e678392 0x18c1c54e69887e 0x124c362438b80c2)) (q (w 0x110c249840c9cd7 0x103400a88749cdb 0x14b44964e6f8812 0x39ce291893e9ce3) (w 0x1bea73ac1ed12b1 0x2a744ad4e77914a 0xf1c2d84e7992ae 0x13dc27c80749cf7))))) (q (q (q (q (w 0x312472281049cfb 0x39b43624e7f814a 0x33ca740c2830522 0x1ccc4c68e3d107a) (w 0x2946f94e3d8b9a 0x2bdc7174df38a36 0x15fc71288a51be6 0xfec2d98e2e9d07)) (q (w 0x27c7224e2f871a 0x39a471785f29d0b 0x3894452828d0522 0x6f410a4e2f87f6) (w 0x39ec717860b1ca6 0xa34736838d07f6 0x39bc222857f0506 0x17ec7214e2f80f2))) (q (q (w 0x3a041d68e2f1c87 0x15542bf838d07f6 0x2fe473e855b1cde 0x1c0a717c0791522) (w 0x395c7114e7b8dca 0x39a42ff8df313ea 0x2a744ac4df387f6 0x1fb4711852312aa)) (q (w 0x2bdc54ec713108e 0xfec3628df30b1e 0xa341488e6d071a 0x1554737857f0506) (w 0x2a445fc8e7d0ab6 0x2e5c3854df380f2 0x37cc2fd86e10156 0x156c71780791cde)))) (q (q (q (w 0x2ae5488bf91cfa 0x2ac38483c50b61 0x102a055ce6d1c5e 0xf16008800d10ea) (w 0x21d627b84f900ed 0x2ac5488e4b0765 0x28243748e388157 0x27d64fa8713108e)) (q (w 0x37ce291852d124d 0x1fb471185231795 0x38be54e8713108e 0x38cc42381bd1c69) (w 0x17cc30687130dc6 0x15fc362858f1c5e 0x38d62fb8e529c67 0x38be2bf8e831c5d))) (q (q (w 0x38d471785fb1cc5 0x10140328267037a 0x39b473483fb1c66 0xd2403a870907da) (w 0x155409483450242 0xa241418e7d0ab6 0x2fe41c68291051a 0x25f2719c0ab1522)) (q (w 0x148c6f44e3583aa 0x21d4729c7e31c73 0x26542aa84f709e2 0x62737ca911caf) (w 0x4400687dd1842 0x2f8a740c57f0b22 0x10244fa8605062a 0x1644008800d17c2)))))) (q (q (q (q (q (w 0x39be1fd8e6f0afe 0xfec7378e811cad 0x395e5488e4b071a 0x7343628b2b0579) (w 0x440318555098e 0x180c204840d09ee 0x2a447258e6d0c02 0x2fe40558e331cae)) (q (w 0x102463487e69cdf 0x2a444ca855509ee 0x3a062c8801098d3 0x1022741c00d0031) (w 0x3a042bf83fb1c86 0xe3472b8e6f18d2 0x2ac5488e4b17f2 0x1b5472d4c699c66))) (q (q (w 0x2ac63487030e12 0xc9c17740ab9522 0x244c45a891098d3 0x19f44a848b5921e) (w 0x390e701851a9c67 0x395e48f80e51239 0x16f472dcb9101c9 0x247452389209cdf)) (q (w 0x2ac2523c919122e 0x39420a8e87958e 0x3a2e1be82f29d13 0x34f2600cc0111ed) (w 0x2ea44814e8d8d36 0x146a747c95712a2 0x13e46684e91813a 0x1f8c291881699a3)))) (q (q (q (w 0x3a5656380e49d27 0x3a5e1488b8d1b2d 0x102c36c80631b31 0x2a441e280110ab6) (w 0x334c0318d96878b 0x21d42aa8b79098e 0x2a447258e97078a 0x257473a894e9b2f)) (q (w 0x2fe46cb80aa9ceb 0x1cc27c85569b2f 0xd2c3174e9982f6 0x3a6e2aa85590db2) (w 0x3a76148896300e9 0x18b436c834b0ab5 0x17ec34e4e9f8c52 0x163c7494ea18c02))) (q (q (w 0x4420480771d42 0x3a6c74e8e9f098e 0x2fe45488e4b19a2 0x1ba2055cd970156) (w 0x330c1794bf98622 0x5340bd812a9b2f 0x279437c8e789d3b 0x3a742ae4e9f942e)) (q (w 0x2ac54084f7002a 0x148c4ae4e9d9522 0x2bdc54c4ea1927e 0x24e2751ce611533) (w 0x398452b4ea58a46 0x15fc2af838d0d8a 0x394252bc2830522 0x240c39689f503de))))) (q (q (q (q (w 0x16dc2fb860512a2 0xe3452b89571c4a 0xb1c3994a578afe 0x39e452c89509ca3) (w 0x17ec57b8ea312b6 0x157c1c68a570c02 0x3a740c18e810afe 0x10345408e6d07f6)) (q (w 0x2ac2b880ab0932 0x257466c895894b3 0x5ec57a855c9cf3 0x398474f4e8180f6) (w 0x3a8e03e83b29d3f 0x240a6fbc2911bed 0x24544a8895d17d6 0x3c2e38b6297d7))) (q (q (w 0x2de40084b638462 0x12645408cd3002e 0x3a742a28e970306 0x4252cca590156) (w 0xb1c6454e97898e 0x14c429188e29917 0xf1e1e385ae9d3b 0xbca751c07b1d45)) (q (w 0x2dd20abc15502ae 0x192753c2d305aa 0xb540394ea98ae6 0x1a72755c6df1136) (w 0x18ac3178ead88da 0x2aa757ce4d0466 0xb446cb4eb19502 0x26464c886e89b2f)))) (q (q (q (w 0x1b7c16c82d716e9 0x3a060c18e809d67 0x60c2c88a570021 0x258c345801094af) (w 0xfec0c18a571c9a 0x2ac24c840d07da 0x1b7a75aceb11cda 0x13240084eb78692)) (q (w 0x3ae61338df70d6e 0x2ea275dce9d1c6d 0x4e475d4a4b9496 0x304c75c81bd1c9e) (w 0xd14032897b1d6e 0x15742b981270696 0x13dc1c683fb1d6a 0xf9c736860507da))) (q (q (w 0x17dc52c8eb107d2 0x3ad60558499081a 0x3ad675a85710155 0x254a75bc2330c5d) (w 0x2044354895b1536 0x17344c68a17107a 0x20b42918e489d73 0x3aee73085d5131a)) (q (w 0x39e64aa85b71cf1 0xa0c13381bd1d75 0x40a75dce790762 0xbac13380c30792) (w 0x4045c18a068793 0x19a436f83c905d2 0xea41e380110992 0x17fc28b80e11d76)))))))) (q (q (q (q (q (q (q (w 0xd141a58015071a 0x39e427b855d0692 0x256c4228a108693 0x2bdc54c8e9f12a2) (w 0x295c2b980650692 0x157c1c683fb1cc2 0x3ad41f683e707d2 0x126420684451cda)) (q (w 0x3ac427b8e810156 0xd26055857114b2 0xd2c2ae81831d2d 0x13dc3178e4d12c6) (w 0xd241a5c3ed07d2 0x99a1a4ca591d62 0x15721e3c2890506 0x261403281211cc6))) (q (q (w 0x1fdc74743c9871a 0x398457b8a991d3e 0x281e2c884c892c7 0xf242af8cb512c5) (w 0x1b844b143c989ee 0x180430385fb0792 0x12642af83fb081a 0xd2c1f483490156)) (q (w 0x254a055ca591d62 0x252a1a4c94d0cfa 0xd261a486730cda 0xd2e37e8a9b15fd) (w 0x249418a838f17d5 0xf2648a895d1206 0x1b124b1ca810b4d 0xe7c71b4a118566)))) (q (q (q (w 0xe4c48f4a579226 0xe4c71b4a59921e 0x24925f5c9131246 0x155265ac9150726) (w 0x243a731ca811522 0x19f44b848b19162 0x3a0648a895112ae 0x2452458c39f1161)) (q (w 0x22c43894e97873e 0x209450b89cf1d02 0x2e0c3744e81904e 0x295e52b8e811d63) (w 0x3a064b6831511f9 0x3a5c4138a171161 0x22a275ac9f50dd2 0x257431d88a11466))) (q (q (w 0x1c3a75dc91312aa 0x285c4e7896d1c66 0x1ba452c8827104a 0xc2c17549f593ea) (w 0x66c62c49f593ea 0x211c3f68e809c67 0x33340cd88ad0792 0x3a0675a8a570616)) (q (w 0x25744a78a4b12d9 0x181474089551202 0x163c20484450bee 0xfec731857f0b26) (w 0x5f60be8e849d03 0x39ea72fce9d1cbd 0x3a067408e7b9502 0x4aa75ec3230205))))) (q (q (q (q (w 0x393a75fc559188a 0x211c0de87ed1162 0xe2c1e488ad05da 0x3ad418581030336) (w 0x18ec72843c994ae 0xf24489895512ba 0x18475f857f112e 0x17dc302870315ee)) (q (w 0x10247368a91088a 0x13c427c8a810816 0x3a0436a84e50dba 0x3a1417943c987f6) (w 0x18c1c5855b039a 0x1c244bc40b1522 0x1c6203860f0d12 0x5f62aa817d0ab5))) (q (q (w 0x225a52bc59310f1 0x156c3148aeb0b8e 0xf242058a9100c2 0x393e0ea89cc912f) (w 0x35045f08d3f0636 0x1a346da868b17c6 0x1c42fb88970cd2 0x2a445f848978792)) (q (w 0x18a244bc8971ca3 0x34fa740c6d31522 0x1a2c5f18d411a22 0x3a04334868d1b6a) (w 0x1c42fb88971ca2 0x181420448978792 0x18ba44bc8971ca3 0x225a740c5c70462)))) (q (q (q (w 0x284411e48979502 0x18c314862d0b8e 0x18aa760c40b1522 0x3b162e38ec3846e) (w 0x1c42218ec1112d 0x3c1e240718792 0xf24038868d0d16 0x64c62c40719ca2)) (q (w 0x225c0388bf1080e 0x295c11b40719502 0x18a43178d990d16 0x102c2048a9100c6) (w 0xf2403886d91502 0xf161cc890480e3 0xf240388a811a19 0x18a46da8b6a880f))) (q (q (w 0x1842aa855b17e2 0x101c369840b1522 0x3432203ca810792 0x1c454084070daa) (w 0x139c39940718792 0xd24716870e8793 0x225e51988b0880f 0x2494458c1ed1241)) (q (w 0x15fc5a64a33923a 0xc2c0808b8294af 0x35542bf8ebb1d6a 0x1842aa855b02fa) (w 0x11141fd840b1522 0x1c3a686c0710c22 0x2bdc1a48a9d112e 0xfec71284090bfe)))))) (q (q (q (q (q (w 0x3434731857f0b1e 0x388a44bc0711502 0x211c3f68ebb0a46 0x39f45bf86690e1e) (w 0x15fc2c985911d1a 0x13c436c860b1d7e 0x15fc2034a9d89f2 0x2a742ff8af71d7e)) (q (w 0x39b45488e6900c2 0x13e4540840b0812 0x1c41fd8e61112e 0x2fc411b8d98880f) (w 0x102c54880630c5e 0x225e2df8b4f1502 0x1ca54ec22d17a1 0x25c448a4125824a))) (q (q (w 0x3c56b80189a1b 0x2b5e0068d4b1a82 0x8b403a81dd0375 0x350400782969b6b) (w 0x243214bc00d1a96 0x22844884d4b9142 0x273c711cd4b0ce6 0x101a716c82515ca)) (q (w 0xa2c3174897912e 0x40474e4e518c52 0x355471686e90616 0x2a44030855b02fa) (w 0x39d4222857f0816 0x398c2c788970c12 0x1562038c0711502 0x11160958237098e)))) (q (q (q (w 0x3afa44bc32105e1 0x36642228e638b26 0x18403186290c5e 0x2a042058e6d1522) (w 0x101c03886d909f2 0x101e19a883280e3 0xda038ce7b00e1 0x2dfc4214445813a)) (q (w 0xb1c3d74d3d9a7a 0x38a62368e289cf7 0x24820a5c14b15d5 0x8dc0dd4bc7978e) (w 0x16623680589d3b 0x244275ac6b50b59 0x31142ac4ebb957a 0x179c28f4c458b26))) (q (q (w 0x24341c9891c9d83 0x3b2605280369d8f 0x243a765c5231231 0x1aa275dc8a11d76) (w 0x4fc1e04ecd8c6e 0x3b4656389709d9f 0x3b4e278858f0aa9 0x18dc48889eb1241)) (q (w 0x3b5637e86f915fe 0x242257ec1d515f9 0x19a46864ed78a46 0x3b663398ada9a1b) (w 0x2b6a76dc4310a39 0x27aa76ec9eb14a6 0x2fc45754d659aca 0x30a575c6dd0ab6))))) (q (q (q (q (w 0x3b7e17982ed0656 0x3b7c17984f902f9 0xa4c14b4ee195d6 0x398c75f86970b22) (w 0x6c40d780130c5e 0xb0c3718ee1039a 0x102c03180610716 0x73275fca811522)) (q (w 0x3afc3718ee10366 0x2a040558a1d0716 0x18c0308a911cda 0x17ec30386010816) (w 0x22a275fc0710812 0x19cc6884ee18fda 0x256c48189251dc7 0x1cc14b4ee592a2))) (q (q (w 0x1c0a773c07500ee 0x1c475f86e11502 0x18a4728869c80e3 0x3ba666080771d7f) (w 0xb441b58c4b19e1 0x24ac293893699e3 0x37d66fa800e9dd7 0xa5a776c523126d)) (q (w 0x1562777cdf503ba 0x1452778c1270b26 0x15fc1a48e251616 0x15541ab82951c5e) (w 0xd541a6829319e2 0x8d40ee86d30db2 0x1a5c50382971dde 0x3b9c66081c71cc2)))) (q (q (q (w 0x334416883fb0c16 0x1843cf8e691cda 0x2ac5488ef10816 0x33047494b0b80e2) (w 0x248c1cc8e369c4b 0x24646b189389c5f 0x1d12779c93711ee 0x148c7794ef59a4a)) (q (w 0x3bde7698e2f9c5e 0xf34362828b0d3d 0xd34061859105d6 0x31641b5819b10f2) (w 0x389403082d11dee 0x2c2c20486051cda 0x1e7c668840b1da6 0xfec03880ab1522))) (q (q (w 0xd341b58e2e9def 0x3bdc16881cd0362 0x3b4c58586051c4a 0x2ac5488cd107f6) (w 0x18c038879f0812 0x2ab44b64b0b8816 0x33044288e52955b 0x3bc47698cd1169e)) (q (w 0x1b7a5a7c0711522 0xd541a682e70a9e 0x3c0f182351bea 0x2022712c2d10b86) (w 0x1f043ee8019183a 0xfec43c85911c4a 0x2d4243cc5ff0bee 0x6c46fa8cf10b22))))))) (q (q (q (q (q (q (w 0x3bc466885c3165a 0x2d46168836b069a 0xd345a88075047d 0x3bc45a7887906d6) (w 0x2ac5488cd105a2 0x102c031806100e2 0x17ca43cc4091616 0x279473b4b0b836a)) (q (w 0x176c77287f7169f 0xd2472a8293039e 0xd341ab836b0586 0x1a5c5038297046a) (w 0x3bc47738cc115ee 0x281e668879f05a2 0x281a5a8c66b1585 0x21e430086070bf6))) (q (q (w 0x10247368e6900c6 0x2ac54883fb0816 0x247a43cca8100e2 0x8ec1aa4a078c76) (w 0x3896400861a99e3 0x3a32729c3991239 0x3a3603a807700e6 0x102277bc1ff0525)) (q (w 0x78c0074ef98bf6 0xb5c2e18df51df7 0x130c26385f29beb 0x2af433689ee9dfb) (w 0x3c0609383549dff 0x2572781c399123d 0x1c3a782c955155a 0xb5c6784f078692)))) (q (q (q (w 0x3c260cc8c5899e3 0x23a2590c2d71641 0x3bfa785c9390a4a 0x39440084f0d8c6a) (w 0x16627b8bf100b2 0x8ac1458e6b00c9 0x3c3e527891e9cd7 0x3c4625c84c70d89)) (q (w 0x21144f2852d1bc5 0x124c36286690e1e 0xd341ab8cc31e0a 0x164400882b11cd6) (w 0x15fc05583fb0c1e 0x3c440084de385a2 0x330c1a6822b04a6 0xb446f1840500ca))) (q (q (w 0xfb402c81210156 0xfa427b855b17e2 0x6dc77e4de390f2 0x447888253069a) (w 0x3bf60f28efc836f 0x1a4436282810be5 0x5c0db823e9e0b 0x6dc13f8e6a836f)) (q (w 0x3c420dbc3ed069a 0x23ca735c011057a 0x39aa788c311062a 0xdcc1b584931e0a) (w 0x17e416881b71986 0x2fc41f380ab1bc6 0x16427b855b0242 0x6de43c83e907da))))) (q (q (q (q (w 0x378e1158ef704cd 0x1452735c3991245 0x3bde3898f0f157a 0x25544ac8c1f1151) (w 0x3c16661834c983f 0x2ac032822b05a2 0x37ca789c5910022 0x3c4c2028c1f1da6)) (q (w 0x15fc1fd81b71cc2 0x13dc2ad812117e2 0x21e41f483ed00b2 0xa2c2f941b78f3e) (w 0xacc0084c1f850e 0x1032789c59107aa 0x156c00a8b6b00c2 0x21e40db84f707d2))) (q (q (w 0x7344fa8bea9e2b 0x3c4c78a85f70c0a 0x5f42bf801707f6 0x51c02f8bf1172e) (w 0x13dc2ad801516d6 0x6dc1f483ed00b2 0x37ea4fac0ab10f2 0x110c2d84beb8b22)) (q (w 0x51c03089f517d6 0x156c0db801516d6 0x110e43c83e909ee 0x156c5f88b970e11) (w 0x13dc00a81b70886 0x243a0dbc87907d2 0x6dc2aa44438c76 0x6de43c83e909ee)))) (q (q (q (w 0x3c3a4fac5b712ad 0x238a5cbc70f0cfa 0x2382471c9270a5e 0x37ee2908beb8a4a) (w 0xacc1ea48e391c6 0x37ee6fd89389e2b 0x3c5e1a6827f07a1 0x341278cc1ed0a29)) (q (w 0x13dc1f68f1b8dc6 0x3c5a0dbc879036e 0x3c76168836b064a 0x3c7e49d852511d5) (w 0x42523ca47123d 0x16c2790c5910b26 0x31525b5cb6b028e 0x2dac2ad4c5595ee))) (q (q (w 0xfa427b80151cda 0x240a0dbc1b710f2 0x6dc2aa4b6b9586 0x6de43c84f707d2) (w 0x6dc2a28e511e41 0xd42791c87907da 0xa2c2a380ab06e6 0x15cc03282ad0d8a)) (q (w 0x126443c8f210b3e 0xd5c7894547836e 0x21144f2834b0dfa 0x164c2bf8ea10e1e) (w 0x1b1433485470b1e 0x3c8c2af80ab055a 0x16842cf88791e42 0x6dc24c857300ca)))))) (q (q (q (q (q (w 0x24e4610893a8697 0x163c1a58e790a46 0x15fc0db855f07f6 0x14b4495434b9e46) (w 0x6dc2b8834a8a8f 0x24ac57e89168697 0x103243cc90711ea 0x6dc24c8e798c02)) (q (w 0x3a7c4224f138696 0x39442fd8af71e0e 0x2a041f68f21081a 0x15fc24c855f07f6) (w 0x3c4c1a581b70a8a 0x10321a5c1b70ae2 0xdc28e45458bf6 0x9547824f138076))) (q (q (w 0x25526cbcd9705a2 0xb4476f4f058a46 0x3c1449c4f239986 0x1b742a582569e4b) (w 0x24e40ea8e409e4f 0x2412720c8f7126e 0x3ca6487890d12ce 0x31244ef80ed1b2d)) (q (w 0x378a4efc4f70aba 0x132400882a906e6 0x14744ef860b0d2e 0x39b45fb80ab1826) (w 0x3adc2ae8127081a 0x13dc1a5857300ca 0x12646698a910816 0xfec71742a9836e)))) (q (q (q (w 0x2a442b980651d6e 0x103430282a919a6 0x397a4efc1b70932 0xd2c73689df0272) (w 0x2a6473949df8552 0xaa44ef8e751cc2 0x334c2af83fb1d6e 0x12642b980651522)) (q (w 0x5c42d742a9836e 0x39b415489df8256 0x15cc548855d002a 0x126420584f70696) (w 0xa5475c42a9836e 0x1fdc2ed81cf0526 0x2bdc74f83491caa 0x8ac78e86971cc2))) (q (q (w 0x3adc34b84c90022 0x15742b9812700ca 0xd2c2af80ab07f6 0x39b46698a9117ee) (w 0x181c73c840b09ee 0x6dc24c840d0552 0x15742b989de8157 0x547368a910696)) (q (w 0x6dc24c840b09ee 0x2ae0db85710156 0x398437c8ee11075 0x15cc0328eb71e4a) (w 0x17dc27b85171d42 0x2a44669840d0816 0x2ac1a5855f07f6 0xaa60db849917ee))))) (q (q (q (q (w 0x4ac0b88e6d0b5d 0xfa42ae814d002a 0x6dc154807109ee 0x1c60db85710696) (w 0x13dc00881270ab9 0x6dc24c85448257 0x20ca038c0ab00e2 0x2ac44aa41b7864a)) (q (w 0x109c09542a9929e 0x4a4117822b0076 0x8fa1a5c4f10aba 0xfa656683530512) (w 0x3c52264c4690021 0x1a2c31445db8752 0x15bc75449df88da 0x2cbe7268b2e9533))) (q (q (w 0x37a242ac68d10a9 0x3c008800d1886 0x310e0068be097ef 0x2cd2669c3231ba5) (w 0x2a642d54b3593ca 0x265412b8a989b2f 0x114c2aa4dd38252 0x48423180649bc7)) (q (w 0x13dc717c5570aaa 0x3a7e0cd85a89cab 0x117c789807517ed 0x484093806508c6) (w 0x2a644ca85570aaa 0x3aa620e83f897ef 0x310a52aca550e21 0x337a75cce4d0306)))) (q (q (q (w 0xde44c24cdf85b2 0xdb412c834c9dc3 0x3c561a4871086db 0x1c3c28a86731ca5) (w 0x188c1a94f258e26 0x3cae6e685590dba 0x13c41a9823b1d25 0x33442ad86dd09ee)) (q (w 0x23c2311c3530c46 0x11dc0324e93862a 0x3cb6290893c88ef 0x3552797c58b0e31) (w 0x3cc62aa855d0ae6 0x13c45a685191a1e 0x2ac279ac58f1e67 0x33b42588813158a))) (q (q (w 0x3ce6291893a9e6f 0x3cee2b6856b0e6d 0xfd279ec8051091 0x3ca21fac07b0b26) (w 0x25c44884f2992e2 0xc6c18e88da9e7f 0x3d0e29689069e83 0x6647a2c4df00c9)) (q (w 0x3d1e54c85ab0b4e 0xce642283391669 0x2a6c2af8d690aa9 0x163c59ac80113ca) (w 0x138409c4d698cfa 0x12c40b6874c9e93 0x265c50d85d90e22 0x1ba441289cf105a)))))))))) (q (q (q (q (q (q (w 0x3d3654c85a69e97 0x3d3e270858f1866 0x141c7a786691e95 0x15c46444f4f8a6a) (w 0x3d4e24d80aa9ea3 0x378a727c67d1c9d 0x346c4d3855f0daa 0x285c4f288011536)) (q (w 0x25b42818a9a9a37 0x393e18a8e4e9bc7 0x93c242814315d1 0x2a8c5588d2501ca) (w 0x273c66e896d1536 0x209450b89e5132e 0x2cd2574c827105a 0x23da68dcd1b0dba))) (q (q (w 0x2ac42078509169a 0x1ba41858d1b0fee 0x215c33e890315d2 0x259a7aac57f116e) (w 0x259e3748825139e 0x1b9453d88f31e22 0x2e9464e4f559eaa 0x121412781430956)) (q (w 0x33744b68aa3134e 0x279442387ed13fe 0x2e9638788451002 0x240c3728a7b1e21) (w 0x211c5628ab1174a 0x22dc7aa870f1436 0x14d433e8e4f10ae 0x3d562568c9c9c9f)))) (q (q (q (w 0x279454d855f1911 0xc543744f578afe 0x1b9453d8e529eb3 0x1b942b88d029eb7) (w 0x209c7ab89511ebb 0x27946f14f579eb2 0x209c7ac4de3942e 0x3d865048d149ebf)) (q (w 0x1c4c48e8f63908e 0x25443728f5b14f6 0x23ec7ab8f5f1bc6 0x3d2a53dc60f1c9e) (w 0x228c467870d1e0a 0xc1c2878c149bc7 0x1732287c1d50bba 0x143a60ac4030c9a))) (q (q (w 0x233c29a8de313f2 0x3494412878d1146 0x169a6f1c82d132e 0x27947a786330036) (w 0xc546f1401b89c2 0x3d6447e4de391fa 0x20944e78de29c9f 0x29ec4a58af71c9e)) (q (w 0x176680805c9bc7 0x247c752858f0035 0x285c5f38c1500ba 0x1c4c387868513ca) (w 0x233c4518873146a 0xf4c2b7837c8037 0xc7c474819b18b2 0x17448f801b0616))))) (q (q (q (q (w 0x285c4f28be7182a 0x21cc45188cf104e 0xe343878685146a 0x20944e789570e26) (w 0x954697401b9eb2 0x2bdc7ae801a9a5f 0x2aa00dc8fd1296 0x6a055c3fb0e2a)) (q (w 0x6e3078a7b1bc6 0x1f8214ec29d19dd 0x2c342ec80310962 0x265c692870d02da) (w 0x16d441289cf105a 0x29ee29888de8e2b 0x1772677c40f1699 0x354a6f1c0330062))) (q (q (w 0x279450b864d151a 0xd9468386fc951b 0x20bc398882713ca 0x119c2b7849e9a0f) (w 0x8cc0324e4f8ca6 0x1940cc8d969e0b 0x30ce32a8c329b2f 0x143a6cbc4e11b2e)) (q (w 0x378c412878d0a6a 0xc542da882d132e 0x349429a871513f2 0x20944e7882d132e) (w 0x3d2e0ea81f68a1f 0x22ca7a7c0850102 0xc6c18f88bd0272 0x23ba7abc4e11e9e)))) (q (q (q (w 0x12242e64f5b8a62 0x73434c82f28913 0x2c846d8834f0466 0x32d41688cc3069a) (w 0x1a145864cb5871a 0x3d5c28741d383a6 0x183c2bf882d0ef6 0x1a340c987d68a1f)) (q (w 0x365c09c85af0d16 0x143c7ac4db189c2 0x208e2e288228a1f 0x25a41538163077d) (w 0x1cfc39c89f90f12 0x2794680884f0e2a 0x20bc3988827151a 0x273c41689971a4a))) (q (q (w 0x1c420b1c6e9104a 0x365c3348f578e2a 0x2ac727816311e6 0x209c4128a17139e) (w 0x15fc35085350dd2 0x22dc44488570b6a 0x4e4788416389c2 0x13840b1853111b6)) (q (w 0x183c28789030afe 0x305439c41638036 0x325440386cd0a1f 0x209c50b874d0d0e) (w 0x201e412878d139e 0x1634366850f0fbd 0x27e4403806d166e 0x3bb42838e530e22)))))) (w 0x14d41da8d01109e 0x227c46586130d42 0x209c4f28a1710de 0x143e412878d139e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,16980213949),(4,27985199123),(5,37783396483965495401381892),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,614091105900306089425524555897),(18,7121298999747529801881),(19,1445724207110955067),(20,37782916652445147639250992),(21,25635856415),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(30,89463204128345290686382105),(31,145140366901257),(33,11275534473),(34,13423018121),(35,13423149193),(41,15089778950057228369924),(42,1139541013624791229),(43,1612349146651181097),(44,71335294344912241560207555),(45,210012828524606),(46,517249968489476739393014261832059510112260),(50,13691617436),(55,14942214005766452543494),(56,129758010237125),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,131954281685163),(68,73751596286476130765217945),(69,136352864600151),(70,1085498367919587535),(71,195720653922377),(83,98416895131799),(84,1004420378809008279),(85,13135131245652913725538),(91,130869614466960133793726489),(92,8892402629997261094961),(97,85772108734610),(104,10256777031044749778962),(109,86871620378770),(110,115463853794978558131003448),(111,122608902406295),(112,117658348609682),(114,210013902397502),(139,1270064574820999191),(146,986394981894971547),(149,67103463590368790980288686),(156,122059750908057),(158,11806208975238511067165),(162,1072084487135500449676905406486),(165,851282596168188059),(169,9003078573244483518628),(171,1098999817059991709),(177,41875712501564082961769560559839928415),(183,1720437187243892823),(187,990906280116977816),(190,8117553796212875280533),(198,1297054836638056472),(206,864779649745649816),(208,195720317820963),(211,10810089283462109380612),(214,10994736877532027912235),(219,75264635151411232279642260),(226,1315075283132653602),(230,94569275629730),(233,196819493969961),(237,10847144907794660253730),(242,95668787273890),(243,126455112851618),(244,126455515504802),(246,8389533799),(283,1058459173606678686),(290,1342130966160039973),(294,11806407135271785529389),(299,855786745484386458),(311,6491123774564741343056225133461536),(313,1342104577746755623),(317,10920972421984172711944),(331,76171182108818195604684958),(334,96718677547956825762406441),(335,13577366650333440614441),(338,11215908654132681343016),(339,11216124826914795126824),(340,13208985778141923311686),(350,864788446912544936),(351,1080961229026328744),(352,594281343638898662748470952072),(353,1080969475564863656),(365,16712007859),(373,103366442385556),(378,14429995187),(388,170428262039574),(409,136905573605529),(412,7768472397364624291697602515845179),(420,131957100691567),(421,549711574064342531236320092331),(435,188186231035255645813549957124),(436,307032101584110996091390001156),(438,8744625990132565426349),(445,139101912670395),(446,13691789501),(453,1135019818925662394),(464,210014304690223),(465,933444572722413705096765423620),(470,12886466746),(471,9335151501666667946194),(482,105565599031354),(483,8707723493685574607012),(484,486442641664802866),(485,208915598770253),(498,128451984265228652957433923),(500,70729097265498519908925594),(506,8634067138824306417818),(511,1085496718316462281),(515,614092011044896566137612075156),(516,13423386818),(517,13691822274),(518,13691846853),(525,12027664488512367419458),(535,963883583378350274),(536,1035941177416278210),(537,1035945575865450695),(538,1035945575865442498),(540,188180185631299740482142339076),(541,1513254010252492869),(545,1053944575775580218),(546,106663500767381),(571,11544002637),(580,1603335349655412804),(601,139100771614868),(612,986399931912011934),(615,1513254010252525640),(625,1080978823360118984),(629,31132902365895150459289604),(637,119861130453155),(647,513185857077083998962954814659866141401144),(650,131954281152575),(674,1121524415823708357),(675,126457259958374),(698,1139544861915701441),(749,8892199941622730186912),(751,1697917539570991142),(779,90069069184355891866329122),(785,5030624436316744991532801758478490),(798,23891632205),(805,1711436585461358637),(815,138554573168874),(816,71939757254703061325463722),(843,131957436268774),(844,112161730027669),(872,231453774987314),(886,1121530463808970936),(906,113945723074667631889342480),(909,14351864145614343290884),(910,195720318304329),(911,210012828319775),(912,1769969080590188548),(913,14647012050793696116740),(914,14942159955973048942596),(915,14794631044877875544068),(916,15089787958356128956422),(917,4612194985665668808784),(918,58830785069094),(919,23958765630),(920,3547457),(921,486442641329258546),(923,14315015698961427202052),(924,14499483139698522718212),(925,14610163604140780027908),(926,14794640053176776130566),(927,14942204997467551956996),(928,129660762420795607546544150),(929,14351918195407746891782),(930,1582216129875072045039775274549252),(931,14610172612439680614406),(932,129660910084843282132140099),(933,126034132625999394608021571),(934,235235811468354868127023104006),(935,1711436583984963613),(936,3456766605433942619774236212266476973188055046),(938,3449113),(939,3219739),(941,233103042428978),(942,3137883),(943,14056698240332883968026),(948,3219749),(949,3252517),(951,3350821),(953,3252519),(956,3449129),(957,3481897),(958,3547433),(959,3186987),(960,3219755),(965,3350833),(966,3383607),(968,3449143),(970,3547447),(971,3383611),(972,3416379),(974,3383643),(975,139104060407995),(976,927843789497942074),(981,70730351788226115544768659),(982,3416411),(983,229254751731762),(984,3219787),(985,3252569),(986,3187015),(988,3252551),(989,3187019),(990,3318091),(992,873790697559441448),(999,3416405),(1000,3449173),(1001,3449175),(1002,873787397950546031),(1003,927837191354384408),(1004,900826588974825544),(1006,1053948976305422442),(1008,299610204816043113297922359302),(1009,1116999371088609400),(1010,1098984424501346468),(1011,1135013769598091388),(1013,544994935116857380),(1014,3449189),(1015,2039961),(1018,3023207),(1020,24092983358),(1021,495452588557713459),(1023,3383659),(1024,3416427),(1026,3481963),(1028,873803891698974784),(1029,7748157799204035661956604951134214),(1034,3481969),(1035,963876983758012502),(1037,227055728476210),(1038,8892375605649576845480),(1039,484580037162635844347011856612615077806084),(1040,1071985919098699949),(1041,8670956118423893475523),(1044,207266331328604),(1045,2398346977998698528809),(1048,1121530463137636536),(1049,9002839868169507848340),(1051,207266331369532),(1052,76171182144862937689981130),(1056,34156213174249931451883561),(1057,8781690634857503539346),(1063,208915598417965),(1064,1062978720179380399),(1066,8892393622247847714991),(1068,139104597401793),(1070,945813394018091088325082480646),(1072,188186834760201105790816354310),(1074,1071985919434211494),(1076,8781695141208057569449),(1078,75264229494198190269325506),(1080,9187325323305381281940),(1082,120410684907682),(1084,93700237423233158507462728),(1086,14462675240287337824262),(1088,8781713157805590323373),(1089,255039224581416696507137130500),(1091,1080993118420090992),(1093,92369177813049),(1095,1098993770417291427),(1097,1071984270166769859),(1099,9002880400566221308052),(1101,134156190892195),(1102,73751411801024293963628706),(1104,25636356155),(1106,131957099831405),(1108,195720318378052),(1110,210019607330910),(1112,1080969472074637376),(1114,74962256307206961366515768),(1116,3137847),(1119,423374102859235366),(1121,4058747620859293614121),(1123,196819964190755),(1126,1612420071593664610),(1129,1071985917487964323),(1131,4169446102448839639090),(1137,14362935448),(1199,1098981675118133305),(1200,8560329705973257412771),(1201,122059750940866),(1202,3121509),(1203,544994385696661560),(1204,14462598659850004201478),(1205,1582191371073917402547305542893572),(1206,1603407919570575428),(1207,1040453574143393993),(1208,25636487227),(1209,106115624296602),(1210,139104127639708),(1211,3088695),(1212,66801195160903945496641682),(1213,1062978719374139562),(1214,1612350796187099174),(1215,4807512969243795248667651682418851),(1216,8781708649255677542556),(1217,1139541013624758459),(1218,139103053766828),(1219,1099007517198532786),(1220,11437445230550160130089),(1221,1396163717603147801),(1222,3481957),(1223,486442641933279282),(1224,544994935116955704),(1225,7121289991998116454554),(1226,999920078253678739),(1227,3481959),(1228,2941239),(1229,33249408106538926386593830),(1230,3088741),(1231,139104597156043),(1232,8744747603266966757530),(1233,130305752391836),(1234,131404995747998),(1235,1630371791967707210),(1236,136904365981874),(1237,1630365194897940522),(1238,563016481123041336),(1239,1342104578082299938),(1240,113262516822174),(1241,195720318345252),(1242,195719647010852),(1243,3383655),(1244,9187518998432269516950),(1245,16980476097),(1246,563016480049299512),(1247,8523413693780588830886),(1248,118211459940511),(1249,16712007873),(1250,481941791286378546),(1251,3088681),(1252,195719982514212),(1253,3088753),(1254,544996034964029478),(1255,3383679),(1256,3137913),(1257,544997684231520312),(1258,16712007849),(1259,139101912703165),(1260,21542846526),(1261,1044962122310475815),(1262,8892199941622528811168),(1263,8892393622247847977167),(1264,15348659458699113726002),(1265,563016481123303480),(1266,3416445),(1267,1121530463137570985),(1268,1058466323385409690),(1269,1711436584052072507),(1270,544997684500291625),(1271,1724940787072729136),(1272,139100973129882),(1273,8892199942722040438944),(1274,138554169589859),(1275,210014304976975),(1276,25636233278),(1277,134705074331798),(1278,16711753897),(1279,563010433742258268),(1280,3088705),(1281,7018411948854286449054533474811925),(1282,25703686209),(1283,1053947874310463552),(1284,3449209),(1285,16712007891),(1286,1040453574143320214),(1287,136905574195401),(1288,8892402629995650359471),(1289,508967238280806459),(1290,139104396091548),(1291,3416421),(1292,14698602646),(1293,66527836225592),(1294,2040001),(1295,25636249679),(1296,2039992),(1297,136905574195431),(1298,16712106041),(1299,8781695141208057897161),(1300,196820165517350),(1301,196819494158374),(1302,196819964190790),(1303,196820165517382),(1304,23891599365),(1305,1135039062929309760),(1306,210013633888335),(1307,139104597278913),(1308,544992184458739750),(1309,8080529691030267969683),(1310,23892639749),(1311,71939794188723605458084010),(1312,1085473625686220960),(1313,102266259726501),(1314,1711436585461358651),(1315,886437612311621326649788203072),(1316,8707854108522142318788),(1317,196270007050281),(1318,16712007833),(1319,25636356161),(1320,25637412929),(1321,3137917),(1322,563010433809350718),(1323,120410953269343),(1324,1053947878404079679),(1325,8781708652557031366857),(1326,27918278712),(1327,1071984270165958695),(1328,25636487233),(1329,14362288133),(1330,128651249950725),(1331,15386372522813138452484),(1332,131399760461880),(1333,118211393167510),(1334,70124486727690471777525896),(1335,1085497268139327663),(1336,8892199941622528811161),(1337,71939646596776409353797790),(1338,1139516820946305172),(1339,869287647083937928),(1340,1085495067438309552),(1341,105563317805120),(1342,210014304608303),(1343,8892375605649106927791),(1344,14832672962),(1345,495455339551465542),(1346,130307833176236),(1347,9335151499466705035458),(1348,139103120662685),(1349,1085495069048692899),(1350,229256563843149),(1351,563010432735346747),(1352,1663173),(1353,7707625167041441959623966649876484),(1354,470968576149796767899684002923542193684484),(1355,196271215050844),(1356,14832853164),(1357,208915598762076),(1358,1058448178758901927),(1359,13135216819544397938756),(1360,495430047629721638),(1361,208915598762044),(1362,1612345298024710185),(1363,93694961046369001632317465),(1364,196819762864166),(1365,1396151622572638230),(1366,1035896640953155644),(1367,231454446207012),(1368,196819762864198),(1369,210563725279268),(1370,195720318378020),(1371,495455339216093220),(1372,139104597270716),(1373,8080624266071344644251),(1374,210014305083486),(1375,563010433809367132),(1376,8892393620597372223599),(1377,13577312605488510672937),(1378,3449191),(1379,3137895),(1380,208919893876828),(1381,210564866080828),(1382,104466222637210),(1383,563012083210747952),(1384,210012559884319),(1385,563016481458847800),(1386,136905574195369),(1387,7221161813223830109583615036997700),(1388,1711436585461702748),(1389,210014103412795),(1390,1040453574143393987),(1391,8781695141208057520291),(1392,508963389050503230),(1393,3023169),(1394,25300942942),(1395,58337681405927365620793497),(1396,933476307467972528670226120708),(1397,8117553791813754970268),(1398,1657393389933281360),(1399,71032767724088456044175514),(1400,13577312604387119996969),(1401,486447589735604274),(1402,128656686538949),(1403,15705358435),(1404,16980582632),(1405,1396151622572638246),(1406,1396172513696243753),(1407,8633941019887496151101),(1408,604170356326765431141451341970),(1409,16980353196),(1410,25636298783),(1411,131957302050973),(1412,172627352576026),(1413,8781690634857772048547),(1414,196819964190758),(1415,1085498365570457769),(1416,136902688047273),(1417,1630397080936497259),(1418,905329639316201622),(1419,1099002568590942386),(1420,500955134281426225119985460445264598589538),(1421,999917328870744259),(1422,8744680039376146169992),(1423,104466222637226),(1424,1058450378654703779),(1425,210013902397534),(1426,1396207697464279062),(1427,210564866211900),(1428,8560226109437798326425),(1429,136902151200932),(1430,855787295844130979),(1431,71335294344894647226482863),(1432,136905372475561),(1433,1085498367650930864),(1434,126038708035597594008600683),(1435,1396176911138701359),(1436,1067481766225600674),(1437,8781713157805590569165),(1438,71939609662749818444439754),(1439,16980476092),(1440,132507057873052),(1441,1085489570752602272),(1442,71637525772793750729613466),(1443,7416419872882147139732),(1444,120960239009887),(1445,8560329699926614810820),(1446,122060489285830),(1447,1878133001713328188),(1448,111225344855154132972478505),(1449,7121289990348714778777),(1450,1139544862318485692),(1451,1085473625686220953),(1452,1085473625619112089),(1453,4169450608246349348905),(1454,120960239280281),(1455,8781690634858913194150),(1456,7637875394953573073032),(1457,71335294313361752313847966),(1458,16712081577),(1459,107605171330657843182632964),(1460,16980345025),(1461,911200037439340121213755031617),(1462,109411956125732189210689610),(1463,25086834250646370157379588),(1464,1035950524204638402),(1465,911196410662007375365004599320),(1466,968389381626019986),(1467,581901641568073349944506171554),(1468,8670987650768714547362),(1469,8892402629447102578844),(1470,72846562340430663319314588),(1471,1071983718196175011),(1472,8818561578617231671459),(1473,92369178271801),(1474,71939757254703061325463715),(1475,11806479192865622130736),(1476,1022435323785953426),(1477,1044957722989633672),(1478,8781713157803979694253),(1479,1396149973305196582),(1480,210563054059570),(1481,441404446032224306),(1482,136905573802137),(1483,1720503713401725022),(1484,113261375971486),(1485,136905574113481),(1486,15121510078609214046209153087049875460),(1487,210563054059579),(1488,139104396091581),(1489,170428262187030),(1490,4665263727099113608598516486242308),(1491,13577312605486631624745),(1492,196819762864169),(1493,96718530190178667869995049),(1494,544994385696899128),(1495,569483248557709473859642834972),(1496,210013029621791),(1497,1751945887061426180),(1498,196825936961639),(1499,210014305050683),(1500,210014305083451),(1501,96718677547953526690521113),(1502,1139544861915447452),(1503,8228117156068765073567),(1504,231453775028274),(1505,1071986469458256035),(1506,1080992566315180096),(1507,1080990367291924544),(1508,195720318099492),(1509,136355146301539),(1510,1333096278779002897),(1511,1040449725517078678),(1512,102266125508775),(1513,210014103625815),(1514,9039976579837017530534),(1515,12212095882857438904326),(1516,8892402627248079429833),(1517,999917328870400153),(1518,1117021365884354671),(1519,196271215050812),(1520,9150512897751291936888),(1521,7600842277073078861864),(1522,208915598368813),(1523,1603350193733214249),(1524,14462598669197799194630),(1525,109961364037704),(1526,1630365194897940554),(1527,193132549993065123368197554182),(1528,990912328639266975),(1529,1099007515788984483),(1530,96718677764131257546375213),(1531,549711573879866076701893345401),(1532,25233924161),(1533,210013029670971),(1534,231454110531634),(1535,1053947873505157184),(1536,767592345487607837058130231352),(1537,1711436585461309485),(1538,1711436584052023325),(1539,139102986395757),(1540,138551887888505),(1541,227062037561438),(1542,109964048670784),(1543,3023205),(1544,210014305083454),(1545,134705074331846),(1546,195721459155021),(1547,5111761503278835184085114667237570),(1548,131954818097264),(1549,202317723713553),(1550,508965586328887337),(1551,1040455772025512107),(1552,62129588387908),(1553,1004420926081917090),(1554,138551887888471),(1555,122060556214425),(1556,14056842373115293614154),(1557,1657393389933035568),(1558,71637488735172820901052570),(1559,1080956277935153192),(1560,117659019452456),(1561,8892402629445894545581),(1562,1558297154291458074),(1563,132505916776608),(1564,210014103625807),(1565,8892389116999288766630),(1566,210013633863759),(1567,210010881908759),(1568,113261375897751),(1569,1117005968963780728),(1570,990912328505049247),(1571,127008827916394),(1572,10403119255),(1573,1098984424501182617),(1574,24764162104),(1575,4464621033075992297528),(1576,8154307660125851435165),(1577,170980635459634),(1578,1896144101419352132),(1579,209464213651524),(1580,132505916743840),(1581,70126184003807081819349128),(1582,1085495067035615368),(1583,29621708139352918277373974),(1584,18776927656597554358921924727409786884),(1585,2089303612203088261587729672962052),(1586,1121528813266215105),(1587,138554371817629),(1588,9002857882568084365460),(1589,209463542431794),(1590,9002961468658652840088),(1591,170849024859902946555495235588),(1592,616566079173800140566827647142),(1593,873787398353469527),(1594,210012828524609),(1595,136905574121529),(1596,11806425149670160818217),(1597,1751954682080706564),(1598,23891640325),(1599,1080995314088116392),(1600,208915598630972),(1601,57732997009081030029770888),(1602,869298094524989593),(1603,1878054926924947506),(1604,132506051117257),(1605,4169446102448839548969),(1606,1396151622371262502),(1607,1720545485716340783),(1608,869299194237960362),(1609,71938207566063035659657382),(1610,1720545485716340767),(1611,71939609532131683140452521),(1612,911217564834510601242796245039),(1613,14352066847730554765318),(1614,12175256455500821782597),(1615,208922041884797),(1616,199019188805674),(1617,136905372541112),(1618,1121530463137497257),(1619,131404525985950),(1620,14647174186978827886626),(1621,28317832031714857941190543050886979367105661632518),(1622,13208364209366475989071),(1623,11806208975238511042597),(1624,139104597401820),(1625,139104597450939),(1626,623992812272326762186331357247),(1627,8781618567368733704390),(1628,130306960498860),(1629,16711622793),(1630,7870515798429806254981881165643780),(1631,16711999657),(1632,1062978718233223331),(1633,13691756731),(1634,1098990471815299236),(1635,139100973129898),(1636,1040456323392266441),(1637,8892402629997260972201),(1638,7896035213850658939016),(1639,441402797100351538),(1640,990912328102273171),(1641,9002929948409063637145),(1642,14056711752231344865312),(1643,208915598770267),(1644,563012082405703748),(1645,1711436585126027341),(1646,195721459228708),(1647,986391685037899923),(1648,96716463925156082222358553),(1649,53174251885207593049578039965913694264),(1650,1035952722691031239),(1651,9002839868169239330967),(1652,1058467972988494019),(1653,1720437187243679803),(1654,1657386792527847503),(1655,122060489285703),(1656,1058450378587398298),(1657,1711436585125814331),(1658,208915598811227),(1659,210013633626159),(1660,210013633650735),(1661,25636511791),(1662,63145348102836858871132214381618356306),(1663,11437526296993122795542),(1664,208915598417949),(1665,139104597450972),(1666,134155586912443),(1667,13909408017268712341533),(1668,66527835988030),(1669,8121073729),(1670,1720513612161171580),(1671,126457461932231),(1672,60480052273193),(1673,117269973957713831009583108),(1674,206716306726953),(1675,94569275646117),(1676,1098981675520901157),(1677,126038708035583300357439595),(1678,210013029670943),(1679,11216124833512066236456),(1680,563010432735363132),(1681,197369719930942),(1682,210030746722351),(1683,139104932954332),(1684,16712106153),(1685,69287997144611896906402090765097418756),(1686,8781713157805590405283),(1687,11476992165),(1688,4612194984563271229481),(1689,9002812841623672791188),(1690,11806479219254303875113),(1691,15786225513309700026372409321471393796),(1692,170428262187046),(1693,1139544860908855483),(1694,589329282504779927391449628818),(1695,927847088032825408),(1696,1035941175671111782),(1697,131405465313438),(1698,72845197051658138817970329),(1699,1044945627757691016),(1700,70126184003805981972119688),(1701,1720501513975808094),(1702,9187415407944057520297),(1703,1103503968926556361),(1704,9039976582034362949807),(1705,195720318345284),(1706,102265051635863),(1707,1080966173539803194),(1708,4612172461069388365874),(1709,1103508917198708937),(1710,1053963822665654466),(1711,4058770141606545268804),(1712,495455339551580233),(1713,58830784831529),(1714,563001636642365499),(1715,563009333357977659),(1716,126038597337118753241784423),(1717,4058725100662133604402),(1718,4058725100662133579826),(1719,8560329682881567023240),(1720,563010433809129531),(1721,72846562340429014454632609),(1722,864788446912536744),(1723,563009333358198849),(1724,122060556214431),(1725,873787398823288983),(1726,1657439569421647980),(1727,63475652987732343903125651),(1728,968380583385489559),(1729,8892199941622528843936),(1730,8892393607402762928297),(1731,4612231013360290193464),(1732,8080592741425051156637),(1733,9039890987802718191773),(1734,1085498367919579337),(1735,1103508917198708943),(1736,7637866384454172639403),(1737,119860459299015),(1738,860289794953273506),(1739,596759038692789997108253499585),(1740,71335294344902343740719266),(1741,210563859537958),(1742,131402915176610),(1743,86871620378773),(1744,9335124487216131555484),(1745,1040456319767822376),(1746,130304477339796),(1747,1080985970185666720),(1748,9003078564447987802260),(1749,9335151491768244347028),(1750,4685796232327844858647966997840024),(1751,8781695141206715383966),(1752,596758131518796421174503415832),(1753,269893900516243570782137090052),(1754,4766925864395369621936667918368914),(1755,196270409736254),(1756,7896071247043240837177),(1757,594283158614169680468738654371),(1758,112163139592379),(1759,539799590273130441112164728978),(1760,1139526715812634772),(1761,9187577530382474879139),(1762,1139547610090717362),(1763,105563317805113),(1764,1035948324979753062),(1765,8781708641010212880551),(1766,71032583247640519694049452),(1767,130305349746844),(1768,12765709898993713627162),(1769,8191340761511590510739),(1770,72846562344937562890952873),(1771,72846488553457668425375913),(1772,56826302698418202083565721),(1773,1914091971287842864),(1774,8781690628810659405990),(1775,1080961229026295973),(1776,127008827957394),(1777,196819494387719),(1778,8560226109437932535960),(1779,121506236637330),(1780,963883581633183830),(1781,864795043109781656),(1782,8523364145386782736542),(1783,1085498917339250839),(1784,1076489519061254295),(1785,14362935417),(1786,8523323606392395554974),(1787,1085497266528575663),(1788,1139540462862434497),(1789,1053959973971886186),(1790,8781690634858913095846),(1791,13423018105),(1792,71939609631197679930499218),(1793,1040449724778561682),(1794,58337459986447837458366600),(1795,105014636109986),(1796,8191322758108935299219),(1797,968387181260513431),(1798,846777896626626708),(1799,124806919127188),(1800,1860040527677186067),(1801,16980517037),(1802,855786744947359891),(1803,1135033564565127261),(1804,14362566807),(1805,105565935427742),(1806,842270998262964375),(1807,72846562340430665466994858),(1808,8781708649257825312970),(1809,14094393462680986706014),(1810,15385080012813586153514),(1811,73751411773997747860111506),(1812,1058466873409683663),(1813,8338788611661627687075),(1814,1697989016350572638),(1815,67103500542408131601719468),(1816,1099005316765728931),(1817,1085488469965807769),(1818,1612350796187099177),(1819,76171477274750962639601726),(1820,963883581633183865),(1821,8597182655677521797317),(1822,529894556476927298981226618930),(1823,131955757547603),(1824,108207494967681380520935510),(1825,8523364151433291284626),(1826,837756402512601234),(1827,1080966173539754042),(1828,13872915419314231648342),(1829,990912328102305951),(1830,1062978719843868847),(1831,8892389109850919510212),(1832,1062978719843958959),(1833,126456722931775),(1834,8191345281054673428652),(1835,14094366441083624751166),(1836,7896075759441444806792),(1837,3948067156417036402738),(1838,206721072169081),(1839,16644751512),(1840,138554573144173),(1841,544759813648946585956085104786),(1842,1135024767264325753),(1843,8707709976289488486563),(1844,15637995717),(1845,136352327729215),(1846,15638077637),(1847,481941790480908338),(1848,128656283213930),(1849,138552827412601),(1850,1135043461647220856),(1851,1711499815500619836),(1852,1121528814004437189),(1853,229254751731771),(1854,120410684645538),(1855,56221839734562193939816584),(1856,1062978718233108643),(1857,72543150109230114912059504),(1858,102265185853589),(1859,210563658211398),(1860,481941790816542782),(1861,9002929948409063571604),(1862,72544183293560018309496978),(1863,13209003792540433186940),(1864,968389381894348947),(1865,837761897788293177),(1866,197369518678078),(1867,138550948364351),(1868,67103500542399335240056991),(1869,584378731125947130271543845051),(1870,581900130373797246123438792862),(1871,999920077515530393),(1872,138555109851260),(1873,13893099706),(1874,128657222738026),(1875,118211594436787),(1876,68312241854045229390790851),(1877,9003069578141601644703),(1878,72544367779017354615808174),(1879,4868362683607822023804388231307437),(1880,206719461556345),(1881,9003029039697641357499),(1882,8892407131946950033568),(1883,8707921672961711890605),(1884,614089594779893530239920758904),(1885,1720507014755860574),(1886,869282699281612936),(1887,72544257098552912828285130),(1888,70428452388231532109947030),(1889,71939794188743397875146910),(1890,8781713157804248031390),(1891,1035933479894564927),(1892,106663500800151),(1893,117660630065216),(1894,13577366650333441122352),(1895,96717496956335008839499805),(1896,24092983355),(1897,120960977658058),(1898,114856808354493030586097756),(1899,117660227412026),(1900,1720437186975244347),(1901,69521425950597087592202390),(1902,563010432735387707),(1903,75264635128893233874305170),(1904,1139532216457994427),(1905,62129319714857),(1906,9298240003516906406012),(1907,9298240003517040574610),(1908,4868362683607822023795042583797906),(1909,1035945575462150246),(1910,126458199482470),(1911,2810220604306991830235117953189093103283495070),(1912,990912328102273183),(1913,8634112172070995820630),(1914,520010941697286677950813439790964336017412),(1915,1720507014755909726),(1916,1121524415823651010),(1917,1040444774828761246),(1918,69823805015482679592026274),(1919,508966138702184496),(1920,8080529691030267969695),(1921,128655746220095),(1922,1058458075168858268),(1923,1720507014756221022),(1924,1085488469965807773),(1925,128657222991978),(1926,62129588387888),(1927,1720503713401749598),(1928,105564391546937),(1929,999917327796682898),(1930,1720507014756220990),(1931,58337681405933413941526703),(1932,1080969472074637375),(1933,136904365981883),(1934,1121502422839550127),(1935,131955757875312),(1936,122610244935854),(1937,75264635200955775714558098),(1938,1720507014487474270),(1939,8154447284909244899501),(1940,14094366441083625750638),(1941,4807512974987410561600737579991194),(1942,136353804124233),(1943,1720435536634036255),(1944,8191340772507713486999),(1945,8486502193434623279290),(1946,1035948325248499898),(1947,4169450608248899756111),(1948,131955757621360),(1949,14315236402282276978692),(1950,3137899),(1951,1720507011534028910),(1952,756688308402659385),(1953,109963646017594),(1954,132505178308764),(1955,1085489570685395116),(1956,1085489569477435545),(1957,10920936393187220856840),(1958,122060489228460),(1959,1333122118308929553),(1960,1139543211775844553),(1961,1049465171713040581),(1962,12175278980096028401733),(1963,945900135737136727250594119696),(1964,25233924137),(1965,138548666663033),(1966,16980517083),(1968,231455318351913),(1969,210564597424169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473926,get4 s2473926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163632980711c9d 0x64c1ea8c9f0b59 0x1a343888d41071a 0x365c33486b70d16) (w 0x209c4f284e10b1a 0x143a35bc825139e 0x15fc35b891d0636 0x58c47d89511eb2)) (q (w 0x4f20b1c01b0c1e 0x3d440b1450f854e 0x1720b1c60f0afe 0x32d435bc9e5151a) (w 0x20944e78a350e26 0x378c4138a171462 0x20b44cb81d30b6a 0x48478247df876a))) (q (q (w 0xb44403c34f069a 0x16344568c9f9986 0x273c389838d09c2 0x286c3348d97104a) (w 0x58c37484e10b1a 0x32d27a8c01b0c1e 0x273c38987df17ce 0xed44138a17104a)) (q (w 0x148c46247df8dd2 0x35cc1be83d4996b 0x148c48c8de90566 0x286c3898669071a) (w 0x3d7e3748825139e 0xacc1d48d7307a9 0x1f7c7af4f658d1a 0x163c2c98591196a)))) (q (q (q (w 0x13842c681631ea2 0x1f7e18a801b0c1e 0x1c4a602c56d1809 0x27944e7884f0d6e) (w 0x209c41286830d0a 0xed478886e91436 0x1ade45b888910ae 0x215e298858f1b61)) (q (w 0x163435b88f31862 0x183c3ef890309c2 0x1c2a35bc1630036 0x17623efc6e5000e) (w 0x345f14db1894a 0x1ade7ae86b697c7 0x273c7a8ce530e25 0x3d7e1da8d15104a))) (q (q (w 0x3d7c48e88571dd9 0x137626e858c90af 0x58c35b88fb10ae 0xefa00dc01b0c1e) (w 0x3aa20b1c083010a 0x399a35bc5c508de 0x153466048578462 0x25ec66f83530fc6)) (q (w 0x2f824bdca990466 0x8ec42a8353024e 0x3a6c3f1846d0b8e 0xb444bd899519d2) (w 0x2bf24bdccc3193e 0x1bf441d8be18f22 0xcfa733c91306ba 0x25a40b48341035a))))) (q (q (q (q (w 0x2f9c39f87390f0a 0x213a0d6ca170f32 0x2bf21a0cbe712ca 0x1a140d689658f1e) (w 0x22ac43d89f90e22 0xd741c9861311aa 0x2f865f08846835b 0x399c2b6856b035a)) (q (w 0x25742bf897b1226 0x337c3f144dd89ba 0x3ae411c85c70b8a 0x25ec2c985911886) (w 0x13842c68cc3193e 0x244c5f08bfa92f7 0x240449184dd12f6 0x19a4768805689bb))) (q (q (w 0x2f86270858d1b2e 0x1644621868d1421 0x25ec4898be10b26 0x240430784dd09c2) (w 0x137600d894f0b6a 0x106634184190bb1 0x374a02ec39b00b9 0x119c6de497b85b2)) (q (w 0x2e12508ccc11642 0x325c2c5c705ae 0x27a41aa859b0472 0x2f8609482d91ba6) (w 0x207a74dc40f0551 0x305454d83fd0ada 0x285c4f2800912da 0x18ec2da8ba90fee)))) (q (q (q (w 0x253c4808955103f 0x257443d88ab11aa 0x1c3c56382a89d53 0x19f446a887b174a) (w 0x3aa275cc94f12aa 0x13767ae801b09ba 0x2a641688cc30c45 0x19545a086530242)) (q (w 0x188e00d8ea909ba 0x20d42b589cf0359 0x365c4918cf31cce 0x24044ae857f1226) (w 0x2a6478441ad8266 0x6b44898d671246 0x183c32a8b410ca6 0x13743598633129e))) (q (q (w 0x6b600d862312ba 0x3aa221fc43f1699 0x1c1a00dc01b035a 0x196c4c286e5000e) (w 0x6e26e801b0cba 0x6b611981cb04cd 0x8ec1448e990761 0x2a640908ce906a6)) (q (w 0x327c66181ad00ca 0xadc0d644dd85a2 0x84466241ad86e6 0x393a108c4dd0416) (w 0x66452044dd89be 0x1b5466180650422 0x13740d68a991b9a 0x152475b421180e2)))))) (q (q (q (q (q (w 0x84400d460f8db2 0x362403242118afe 0x2154095462385a2 0x36262e2846f13be) (w 0x365e31184670c5d 0xb646e98d7f0019 0x374e1c683549aff 0x16b2660c4671981)) (q (w 0x48454c8f2b029e 0x84435d86551682 0x27ac48e42118afe 0x35428c4e4f921a) (w 0x11bc4104e679e26 0x3cd46f94ea98b8a 0x844768c01b0c0a 0x3cae1968c849e13))) (q (q (w 0x8b611686d30c55 0x277c007868d1d89 0x2a6c73849df8b8e 0x343c1a54f3593ca) (w 0x37cc1858cc51826 0x11ca1a5c0630dd2 0x155409384c900ee 0x265471386d50aae)) (q (w 0xd2c4138f350abe 0x72c133822f0456 0x18c2bf82d106e6 0x18ec738434b80be) (w 0xd2e1a58c088993 0x3d7e738850312d9 0x9140e282cd0679 0x34944da877f0ed6)))) (q (q (q (w 0x243c39b873b0e2a 0x233c439894b125a 0x265c3cc863b0dee 0x305441289cf105a) (w 0x1c562b68827142e 0x23044958ae91259 0x1c547b3cc7d0e3a 0x209c79a8827142e)) (q (w 0x3cd238acaf703d6 0x3caa7afca171ebe 0x3d7c4228e5706fa 0x3d0c6ff8bf9073e) (w 0x18c12085350e2a 0xd2c6048715856e 0x2ba4495434b856e 0x18ec63e871d1182))) (q (q (w 0x3d7e4138a171ce2 0x304c28e80ed1a65 0x2fdc68782d7038e 0x2a642788ed30b56) (w 0x2fde3028df31bfe 0x30327afcaf71ebd 0x30227a3cf4717f2 0x18141a58f471ebe)) (q (w 0xd2e784857f0036 0x3d1e4138a171ecd 0xd34422838d1cad 0x157c1688f3517f2) (w 0x3d1c6ff85a71e56 0x99438a8af70afe 0x30242d38a9904b2 0xd2c31986bd0d76))))) (q (q (q (q (w 0x3c242bf801b0c0a 0x6b632a81ac8697 0x277c0ba8eb50c55 0x1b643f18cf10476) (w 0x1946e689950242 0x362403884dd1532 0x24c47998f2c89bb 0x84400d86050afe)) (q (w 0x9e455442118696 0x5b43f4874d136e 0x38dc4b68d5f0962 0x235445584011506) (w 0x255433e895d0c76 0xd2c4988211129e 0x84600d86050a6a 0x18146f9858f17ed))) (q (q (w 0x16321a5c01b035a 0xdf41e8458d89be 0x3b4238ac2bb0642 0x163c26e434b8696) (w 0x18cc26ec521127a 0x16d42008a170b9a 0x1f8e0d686051262 0xe3464f865309b9)) (q (w 0x6b43f188450e26 0x248a26ec6051262 0x13f46b28ac916ae 0xb1c42287af13ca) (w 0x24c429788ed1142 0x16d426e89130c0a 0x6c1a5894f12ba 0x36f4403434b8422)))) (q (q (q (w 0x1c3c33e8e7089bb 0x21146b48e7089fb 0x30242a384f109fa 0xd2c108801b0c0a) (w 0x1c3c5d28e8689fb 0x230449687e38cfa 0x23143f1480790c6 0x9ba3f1c93910ce)) (q (w 0x149c3f1413f827e 0x13f47328eeb100e 0x6c30282110696 0x3ae44ae401b8a6a) (w 0x14d4108834b0036 0x1b94658401b9eba 0x852137c5710423 0x30a1a5c3210396))) (q (q (w 0xea41ea44fd8026 0x1ffc3f445279b7a 0x155455d85588fc7 0xacc3468d72900f) (w 0x2e96144834e9577 0xd4a5dfc183177d 0x105c3a54bf785ae 0x6cc0d88d968e97)) (q (w 0x194c6604cb1839a 0x2ecc708871a9abf 0xf640ca8a149767 0x337c7134d698e12) (w 0x2a6466181cb0466 0x35ce16885730ade 0xa5c2e38e2b1641 0x3b9c0b883730396))))))) (q (q (q (q (q (q (w 0x16ac2ab8dcd1c52 0x13c435b8d73132a 0xd2467785d89ae7 0x2ac41689971ae6) (w 0x33be2da8827142e 0x35ce49d81ed127d 0xc9c0768cc31c19 0x16bc475856f1532)) (q (w 0x103c2208a2f0b4e 0x13c46778c130a32 0x265c29185311ae6 0x136c2d34cef905a) (w 0x26547734d898ade 0x72c0e38a991c5e 0x16bc0b98eee9c23 0x1464220841d088a))) (q (q (w 0x33143698c131a9e 0x36246618e1105d6 0x35cc37484f10616 0x182c168852319de) (w 0x331600d8e750c12 0x237446f89eb11dd 0x2b246868bc299df 0x3a9c73382ed02a6)) (q (w 0xc9c0e584f10d6e 0x34361a48f289593 0x273c0558cef1592 0x209c4128a1713ca) (w 0x6c3048d890c16 0x3ab2564ca990abe 0x171c7408bc31b6a 0x3a9c73381530026)))) (q (q (q (w 0x2f0e0e584f10d6e 0x2f0c76a8bf91249 0x285c4f280ab19de 0x1ba41858a990abe) (w 0x237c76c88ea9c57 0x2f0c6864e3791ba 0xc2c71588451c6e 0x39d43058ac90dd2)) (q (w 0x6c3048d890b6a 0x2c6c7534ac99532 0x169c22085169a1b 0x14c45644e2b89e2) (w 0x39d43048e2b087e 0x35ca21fc01b198a 0x39d421f8ac98a46 0x3546da443f8036))) (q (q (w 0x11cc0b9819d1882 0x10740e5855d0b5e 0x15cc54c8d550882 0x353c71585191826) (w 0x1b5c2918d731b12 0x182c21f86d30daa 0x331400d8e750c12 0x33161888ad2887f)) (q (w 0x33142af8e2b1dd9 0x10fc4a68951123a 0x10fe00d8e750c12 0x10fc2c78ac91dd9) (w 0x6ea21fc01b1cea 0x24440e78cc58476 0x2e8c1838887038e 0x29dc08280d5088a))))) (q (q (q (q (w 0x38ae190819b0082 0x38ac71bc53111d5 0x11b47774e2b82d6 0x73c74e4e5791a6) (w 0x2444722830913d2 0x111444381c71cae 0x10453b810501aa 0x23aa722c3210336)) (q (w 0x5ac7158e45062e 0x343435b874d02b6 0x234429a850709e2 0x1c34564857f114e) (w 0x38ae0f686690d06 0x38ac41289cf1ead 0x1e344a980ab1a4a 0x2ba450b8997139e))) (q (q (w 0x14d4413882d104a 0x10fc73a86090c16 0x7b443b88d10b6a 0x38ec35b4ae98036) (w 0xd846954e2b89e2 0x24445f28b09058e 0x395c4f28799151a 0x39140cf81c70f1e)) (q (w 0x1f840b48e2b088a 0xd243418685110e 0x23442da85350cd2 0x35c06288a710ee) (w 0x15fc6868a7701aa 0x66c0828f3909e2 0x23ac374830b0082 0x2c320cfc1ed0a62)))) (q (q (q (w 0x273c4db871105f6 0x2a64717829685f7 0x1d3415a82af0942 0x5b41d2836b079e) (w 0x14d43888f3f071a 0x1f862bf88a711a2 0x13540e38b8115ad 0x11242228e4509fe)) (q (w 0x103c44386b70da2 0x2c342ec895305f2 0xbe63c88ac51a36 0x2ac3f08847108a) (w 0x34340cf82fb0fd2 0x41406280d701aa 0x23ac0cd804114ee 0x3ce4298830b09e2))) (q (q (w 0x15fc57486e90a46 0x10fc73a86090c16 0x67e00d81ed0b6a 0x388c5c28be11dcd) (w 0x2b2433484f10d6e 0x1c3c7838713071a 0x209450b89cf0156 0x388a27fc5b5104e)) (q (w 0x71c3c88e57108e 0x221c71584451c8a 0x35c06286690692 0x13c42c78d0d01aa) (w 0x211405582f88fc3 0xbec38787e9108e 0x35c06a8d0d0fc2 0x1040828103018a)))))) (q (q (q (q (q (w 0x13c42c788eb0336 0x1ba479c85310616 0x1824305819f09fe 0x16d421f801b1cea) (w 0xa541a5419f83da 0x132c26d86af00ca 0x10408284490182 0x220a17cc3210336)) (q (w 0x35cc2c584170012 0x28a420784b114ae 0x209c4168997145e 0x256c46c887f0b6a) (w 0x381217dc01b033e 0x384462081dd83ba 0x2454210841d0076 0x12c62788971169a))) (q (q (w 0x28a420781cf05f1 0x2b1440a80ab145e 0x12c442388490fda 0x414081809d01ae) (w 0x23bc055c19b0082 0x1ba473985310616 0x39d4304860b05f6 0x256c33985b5087e)) (q (w 0xbe62bf801b033e 0xbee4ad867315c9 0x256c33985b50155 0x39cc7ad858f0616) (w 0x67c17c82fb0dd2 0x6c73a86090c16 0xea474240ab887e 0x66c0208105079e)))) (q (q (q (w 0x14c4473419f855e 0x56c6a0819f05f3 0x19ec714874d0aae 0x227c46585350692) (w 0x33b427885070afe 0x1be42af882d102a 0x209c4f286fb06ae 0xc844a8894d0c86)) (q (w 0x29f42418d3685f7 0x1aa435387110496 0x1be437d82fb0286 0x20944f28815139e) (w 0x227c4658827105a 0x25444a6864310de 0x35046da8a988497 0x395c6aa89e90aae))) (q (q (w 0x13c422281c70b8e 0x40c05e80c11c56 0x34340cd8041020a 0x35c334834909e2) (w 0xbee020819b0206 0x12844b9819f1a81 0x5b4486874d06d6 0x33ec3888971071a)) (q (w 0x67e44f88cb0a6a 0x1a9c2af84cb0b51 0x21244f288150df2 0x35c17d819f108a) (w 0x239c0cd80410206 0x15fc4a8894d0a62 0x92c374830b0a0e 0x3bb44a8894d0c86))))) (q (q (q (q (w 0x16a440a8d7c833f 0x2afc387855f1092 0x14c4473819b05f6 0x163c4a8894d0642) (w 0x2534321819f1dda 0x2ac3048e7512a2 0x2ae00d860b087e 0x1c5e1869918d1)) (q (w 0x155c76986e508ce 0x13c42c78d0d0ae2 0xc444b3419f864e 0x92e4a6892112a6) (w 0x247c7818a051e29 0x1e7c09089a285f7 0x1c44794838d198e 0xbec5f688051092))) (q (q (w 0x92c17dc34908a6 0x15c42ab8ed3033e 0x3c4a0cfc4f10b1e 0x1a6408f82f3038e) (w 0x1c3ef865912ea 0x3b4c37286b708ce 0x163c68685710aae 0x67c71b82fb09e2)) (q (w 0x15c42ab8ed31522 0x182430584f10b1e 0x25d20cfc0ab0036 0x1b943858c690182) (w 0x3040cb8b4685f7 0x2ed4776443f864e 0x136c4db84491e72 0x72c2e780650fd2)))) (q (q (q (w 0x2fb475244a1837a 0x3ca422988451002 0xbb412582d115d6 0x373c250424b8692) (w 0x1c2c319824b0396 0x10d2125c5710dca 0x34ca21ac45f08c6 0x2dc427b8aeb02fa)) (q (w 0x127c31984a11b12 0x15c43728449086a 0x136c1bb843f0082 0x92c0038f53000e) (w 0x10421f826f15ee 0x18243058e5f064e 0x67e055819f0036 0x67c125c3811571))) (q (q (w 0x2aa0cfc0ab0dca 0x72c17644358ae2 0x163c2488d0d0cc6 0x112224fc4f11da6) (w 0x136c24d89b71d36 0x72c2e780650fd2 0x12864a785b5037a 0xbb473582c51cb5)) (q (w 0x127c49e84e70942 0x16d4372870b160e 0x18d40208327129e 0x2c6224fc95912aa) (w 0x21243f68ac5102a 0xddc4898adb108e 0x255431a8435093e 0x16d4055892304de)))))))) (q (q (q (q (q (q (q (w 0x67c4a789590ce6 0x18243058041064e 0x2ac372824b0036 0x9be13780aa886b) (w 0x71464e87bd0ed9 0x1a9c2408caf094a 0x173c15488c70c32 0x200440a87310b9a)) (q (w 0x212442687ed158a 0xc3c0728847108a 0x253c33985b51cd6 0x9bc4aa86351246) (w 0x67c4ac843511da 0x6c305853503d6 0x6e05586e50496 0x2412055c58f1e71))) (q (q (w 0x362a0cfc97114c2 0x92e36a8121168a 0x9be14381b503d1 0x1c1a154c23319bd) (w 0x25d42bb89830496 0x10d63de87888497 0x1aa20afc15f0319 0x205433b8b0d04da)) (q (w 0x83c082426d932e 0x128606a8036893f 0x208a24fc49f05d5 0xc9c24f44b189ee) (w 0x18ac36d8354893f 0x4a45778cde89ff 0x11bc02c45778db2 0x6642d640598b8a)))) (q (q (q (w 0x155468785168c13 0x33c63147bd89e2 0x208e53387468fc3 0x2a92441c48f0ab9) (w 0x1054443cafd1332 0x27a657e894e92cf 0x201e030849d100d 0x388252bc2b5079d)) (q (w 0x38fc73d4a6788ce 0xc840e382ea94ef 0x2b26705851894fb 0x248221ac4350549) (w 0x1bf46ab864306ba 0x5fc0814ad78df2 0x2fe469f4ae582ea 0x2bbe236883895d3))) (q (q (w 0xd9a586c46d1041 0x16f45b64b199176 0x13041fc8076968b 0x12142444b4d898a) (w 0x2db601b85188913 0x36462046b78d6e 0x24ea06cc5190d6e 0x247a335c9370cd6)) (q (w 0x2bf447e46b78622 0x23fa5dac94b123e 0x25345e1c92115fa 0x2f065e0893c9a37) (w 0xd74679838f0ebd 0x299c41c475f858e 0xdf22a4c6d90a92 0x5d42d74a6789be))))) (q (q (q (q (w 0x34ce29087d89a57 0x34de007800d0022 0x259c4924d7d9bd2 0x259e48a89331206) (w 0x24aa6c4c67d1259 0x5406d4d8b8a42 0x3096612893e9b6b 0x241a6e7c1d50611)) (q (w 0x382e4848e058a42 0x40c666817f07a5 0x287400d4e118336 0x26d468088609c43) (w 0x193450b89e50012 0x2bf471e84110f1e 0x246420082c7110e 0x148447b88c51132))) (q (q (w 0x39ec3c74e238b6a 0x388c493887909ce 0x18047998e210b6a 0x3ccc705801b0c06) (w 0xc1a710c01b0c02 0x28744b348b99172 0x18043018f33127e 0x259e710801b0b6a)) (q (w 0x24ac7998521126d 0x259e00d89670c02 0x23fc53b89651241 0x287472385b503da) (w 0x15a4b2c01b12ce 0x25923facac30fea 0x259600d86e31a52 0x6c53bca1d1dc9)))) (q (q (q (w 0x1484499860712ce 0x25964b2893f0036 0xb0c12d825d05e5 0x189c0db83ad0526) (w 0x3640f384450c4a 0x1b8c44d86df1e62 0x108468685191c76 0x13c400d8517083a)) (q (w 0x207c47f40d98c1a 0x254c43b88a711a2 0x25944b380d903da 0x181c799896481b3) (w 0x20ca06cc01b01b2 0x181c79941b7888a 0x1ff43ca8dce8587 0x145c062840f145a))) (q (q (w 0x245427889030a32 0x259c4ad89650ce6 0xb0c00d40d981b2 0x138a06cc96501b2) (w 0x3a0a161c4b70916 0x12743334625801e 0x2596339895a903f 0x30026e7c28d03d1)) (q (w 0x362a600ce411332 0x34c448e4d8b8c0e 0x253432188fb143a 0x24346c58d3192a2) (w 0x362e06c801b12ce 0x181c6c58f33126d 0x24344b3801b1a62 0x28406140d981b2)))))) (q (q (q (q (q (w 0x349c5d087068143 0x259e3708e13130a 0x3c324c2c63516b5 0x18d45614b5b8546) (w 0x369405082ec9743 0x311440340a184c6 0x349c0038491092e 0x6c37085711572)) (q (w 0x1b842ba40d981b2 0x127424a86c88aeb 0x245c29788de900f 0x27c0a480c2988b) (w 0x1ebc3c7898a9a63 0x312428c4d8b858e 0x388e02b88f09c43 0x38a61638c5315f9))) (q (q (w 0x1baa715c4e71b15 0x36606c8e2f8dc6 0x2a9e163830f154d 0x18ba71dc3310de5) (w 0x2ea2521ce511486 0x148448b4e3d9332 0x391624886629c83 0x25a21fbc3f70b91)) (q (w 0x2141e04e518cea 0x99465c4e578106 0x2a628980a89973 0x32720a5c3470295) (w 0x1f46c8434788f6 0x364623d8f54993b 0x370a5bec5c716f9 0x175c1a44dc385a6)))) (q (q (q (w 0xd2e15a834a9cb7 0x3a62686c6dd1a19 0xea478e4e658306 0x30b61688c2c9cf7) (w 0x2224bfc23b12fd 0x18c6d5408980be 0x36ee11d8dba9b57 0x3b7a14bc011052d)) (q (w 0x5e473f4e818dc6 0xfa616883e89cff 0x2dba741c3a91e2d 0x216c58c4b6f8042) (w 0x2d9e63e8b669633 0x35fa731cef11cc5 0x21c5494d7f8252 0x384c5818d029527))) (q (q (w 0x1b8c6e14d038dca 0x384e3508e5a9b87 0x25fa6e8c4e91ba1 0xdfc044497f85ae) (w 0x36ae3728daa8113 0x32f256ec4f315b9 0x18dc19c4cbd9806 0x396e0c885aa8673)) (q (w 0x1b023adc8050eb5 0x338c2e64e858c06 0x4400787d899c7 0x294c4504e87801a) (w 0x328e1988ca29d33 0x3a1274dce471229 0x138453742b18562 0x10c62d4a6f8c02))))) (q (q (q (q (w 0x2c42742c4e11662 0x38d44794b11865e 0x24345cf8d4a9d4f 0x86414081e89a97) (w 0xb1c5c94ead843a 0x15fc75ac4e71727 0x15fc5c94eb981b2 0x3ae62da8eb89da3)) (q (w 0x1a341588afd11ed 0x18ec42389390f22 0x359c5fd8d730c66 0x3ae448c893f1bd2) (w 0x3642c885930afe 0x2bf616386d08563 0x139c1cf8b9f0e31 0x231c1508b6e9d73))) (q (q (w 0x2b144e28eff1366 0x211c42082c70fda 0x226448c893b1272 0xd241cf8eb90e32) (w 0x349c108863315ee 0x15fc15889670ae2 0x31ec6a542b181b2 0x277c02c80750122)) (q (w 0x193c39b894d1296 0x15b431986430c76 0x35946b3855f0ad6 0x232c437889f0afe) (w 0x139c2c985911a82 0x2e4a048c0d9126e 0x25442b8821115ee 0x24dc48e84e70122)))) (q (q (q (w 0x24606c857f0562 0x13843798cbb18b5 0x24547238e050c02 0x3532158c90d1212) (w 0x2b844788907081e 0x1fd46b0849b092e 0x18cc33980070732 0x15c469389110e0e)) (q (w 0x15fc2da82b112ce 0x36448689090b22 0x2463718091120a 0xf4a158c5b51725) (w 0x1ca3fac3d90506 0x2112420c46f0476 0x19a45c24967966a 0x277e237812a938b))) (q (q (w 0x2b863818ee10e09 0xefa63dc731077d 0x8fa1cac3950536 0x34c41f44d4b84ae) (w 0x199c40f89a087d3 0x35362338cc29343 0x34bc0e6826119bd 0x1a3411c8e1e84c3)) (q (w 0x2f406980ae9c0b 0x15dc6a6855c9d73 0x330a2bbc1290db2 0x3c09383531abe) (w 0x8ec7028e1f0d16 0x1c5a6afc2d10b8e 0x2dac4ad47178692 0xb2c3914b6b924a))))))) (q (q (q (q (q (q (w 0x3b56697834c9c3f 0x1032125c24b15c1 0x9944d04ed98936 0x3b7e142821a9343) (w 0x1572770cacb1e49 0x14641f78eeb9892 0x3c0a776c4f10a2e 0x1c5c72987171646)) (q (w 0x252c68888fc8e2f 0x25345d088fa9ddf 0x3a5674a8ab09743 0x3c2622683ed1a8d) (w 0x28b448e8ba11295 0x211c4248ac5102a 0x155a786c3490e2e 0x31246aec55d1aba))) (q (q (w 0x3c765cc82c09e2f 0x3ca61818ba30789 0x3baa68dcd1b1221 0x13c428b85191a1e) (w 0x3bb42108f169dd7 0x3bb627885170a32 0x2fca5cbcb971ea1 0x273c5cb4bf385ae)) (q (w 0x35428d4b97906a 0x344447a4f1796ea 0x18b26c4c92b1b12 0x2e941a94d4d9a9a) (w 0x3405782e3174b 0x4a42bb859b01be 0xb4436f8bf30076 0xea46bf40df89e2)))) (q (q (q (w 0x13c4789844517c2 0x2f843718bf297c3 0x145c28c8421083a 0x233c3a24be189e2) (w 0x199a3a2c8731146 0x169a6bfc06100be 0x2b841bd8f2d892e 0xfd2570c5711572)) (q (w 0x277a799c5a90916 0x1ca4efc07900f6 0x277c093897b19e2 0x1b746dd83529e6b) (w 0x392c2ab8e651082 0x392e4ef8127132a 0x8cc7738cc319bd 0x15242b78a9917e6))) (q (q (w 0x2b844ef8f351c96 0x152603d80790d3a 0x277e0938f331de1 0x291c725c34914c1) (w 0x20ec41a8ac5139e 0xd4c0d88e809ccb 0x118c36e806100e6 0x2654778855707ea)) (q (w 0x39dc37c83570abe 0x30942a488a51cca 0xeea2a4cae1024e 0x10543fd4f338056) (w 0x6440b8e131cde 0x13946e487dd0fb2 0x22c448e47d989ee 0x12c45a684328ff7))))) (q (q (q (q (w 0x33a42b7840d1072 0x20e677385c508de 0x20e416c85770dbd 0x3c6472948b197e6) (w 0x20d44e78711169b 0xd5c77486330df6 0x2e1459085530cd2 0x13e427b86d919e2)) (q (w 0x36ec2a98ba49b93 0x372465383b10c62 0x13dc27c8ee70476 0x309445886d90dba) (w 0x1b7c0d983f69163 0x155c2aa81211d02 0x31520d9c2d1132a 0x291c6e18d890802))) (q (q (w 0x211c56281b30fb2 0x157c4ca8b4d1e2a 0x399473b86f906ae 0x2b8461288b11cc2) (w 0x2a646e641b38a92 0x239c0f688ea87ef 0x13747968a108a93 0x26546748ee705ae)) (q (w 0x1f666b9893689bb 0x16b40cd85490a4a 0xa5c23688d30976 0x3b9c26e83ab0752) (w 0x30940d9899519d2 0x3c9c41c44dd95c2 0x22c654c82a91642 0x2bbc319866914a9)))) (q (q (q (w 0x20e2508c38d1d5e 0xa5c50886d90b8e 0xaa445883ab0752 0x157c2b78a991b7a) (w 0x6cc57084dd184a 0x38ec199860c89bb 0xbbc0e383e89073 0xb44595836b0396)) (q (w 0x6cc41c84dd065e 0xcbc30689c2865f 0x148449641b38366 0x14943f78548865f) (w 0xfa61258c250fb2 0xcce199860d0dd5 0x3c7c0478beb124d 0x1c5a26ec7ed1e16))) (q (q (w 0xfa419984dd108e 0x3842199c1b30afe 0xcc472c43e98662 0x183410983d689bb) (w 0x38ec198819b199a 0xcc429285488663 0xa5c1d48c250fb2 0x16442c983331a76)) (q (w 0xaac29343318366 0x15bc2b88a99052e 0x164c19983310b42 0x3bfa0d9c1b30b22) (w 0x3a6c48643318c6e 0x24650e80908667 0x168656a81b38366 0x183603d8f350d3d)))))) (q (q (q (q (q (w 0xaf4129825d0699 0x1f5c2978e8684a7 0x24cc29788ee84bb 0x16442c98d7c8c6f) (w 0x20e66c489168e2f 0x18aa458c63b1e05 0xfd42ab88410db2 0xfd609389951de2)) (q (w 0xdd454c89a31de1 0x2b3412b83550d8a 0x34ac09382d104a6 0x268e1318f2284af) (w 0x1b142b785731532 0xec44bd82530b4e 0x3a02129c2d104ae 0x2a6469782330f56))) (q (q (w 0x49c1fa83530ae6 0x1f7212bccc305a2 0x350464f83991d12 0x440078de91d0e) (w 0x95c1d8800d1a7e 0x94c26f84d90d76 0x6cc2d087170dd6 0x1cc1548a9884a7)) (q (w 0x163425885a91986 0x10cc34f81751abe 0x1c435a807b0c1a 0x3b5479142578d66) (w 0x169c2b785731986 0x1ad412b83b112f6 0x1c5c37582d104a6 0x1d2129c5a10366)))) (q (q (q (w 0x385412bcb850962 0x194c5a0840d0242 0x13fc094825687eb 0x8e42c683f51cf2) (w 0x12c6593871284af 0xfd46338a9902ed 0x1b1c35f827f055a 0x3a02156c07d0866)) (q (w 0xd3409081291a5e 0xab21fac2d1159a 0xfd466184df149a 0x3bcc556832e855b) (w 0xcbe61288390802 0xfd41ab82ad04ae 0x268a12bc07d0866 0x330c3118cdf00be))) (q (q (w 0x1d2156cb330d82 0x16342e28cc319be 0x1562219ce051abe 0x330c1a28cb90922) (w 0x20e42908ef2868b 0xa0c14482ad0866 0x16841298cb304ae 0xd5c19742578366)) (q (w 0x1a341458291069a 0x168412982d104ae 0x11a129c1b31966 0x95e71d83e90c06) (w 0x34c41a98b311a5d 0xdac19282ef04ae 0x6cc12982d11656 0xb6451d41b38122))))) (q (q (q (q (w 0x337c16b807484a7 0x5d44ef4257974a 0x2d3425842ad8b26 0xfa64fe81b2865f) (w 0xec454c85931b99 0x255a219ce4d1d5e 0x256c4928903130a 0x392c5638e3489ff)) (q (w 0x256c492890312ae 0x16f430d458d92a2 0x330402c8ee68b43 0x1c42306c46719a2) (w 0x39544e78ee7138a 0xcbc37d857f106a 0x33443068633169a 0xcbe2b78ee508ce))) (q (q (w 0x273c306ce4b0ff5 0x3b941978e77106a 0xd5c1bb8cc306e6 0x3bc2197c3e907ea) (w 0xec454c84f91082 0x393475784331b2e 0xa246a68ba48867 0x16442c98297194e)) (q (w 0x171477381290aee 0x10ce16884330b8e 0xa2477385c50c61 0x334465383b111a6) (w 0x188e2b784671de2 0x199c02f82a91345 0x92c21986231986 0x15c41bb87068553)))) (q (q (q (w 0x188e68888fe8867 0x3bbc40a8ba103da 0xd2478a87fb1092 0xe3415484330b1a) (w 0x6cc50783e9065e 0xcbe2a488ee8553 0x66c1f4cd3106a5 0x377c1ec82ef1a5e)) (q (w 0x2cac1b583251cf6 0xaa40d98b1105a2 0x3a142c88c648867 0xaa42198ca30c02) (w 0x3412048c0910366 0x3cc2d784d919ca 0x145c50786ef1dd6 0x3ce2c784f10a32))) (q (q (w 0x4a474081c90075 0x15cc54c855d1986 0x145c3de8d0f0ade 0x163c06c82d109e2) (w 0x226c2bb8ee68367 0x3bba154c2d10dbe 0xd243fd860d12ce 0x6cc4fe8ee50552)) (q (w 0x3cc16886df07e6 0x364278851715c2 0x3bb2079c0910b1e 0x3cc5ca8eeb17c2) (w 0x246048858f01b2 0x24206cc6691a41 0x13142f740918dc6 0x12f42f540f38bda))))))))) (q (q (q (q (q (q (q (q (w 0x350c2f541b38982 0x6d478042a98bde 0x36ba1f9c5f31a7a 0x17b40f181b51e02) (w 0x2e1434a800e8867 0x17ac147869a897b 0x2f2449645778bde 0x17042e18b6c8b1b)) (q (w 0x1c5e21685168d67 0x1ef601c803b0bdd 0x210627c82d91b89 0x226e30c8f3d0e21) (w 0x259e33686350b6e 0x17b24d1c2910d35 0x271615489b1134a 0x277e27b84f90f79))) (q (q (w 0x284627b84f91d19 0xd4a3d5c8830f55 0x1a4c4694883845e 0x1eac4ca4a3b88da) (w 0x1b8457047ab8252 0x291e4ef8f1a932b 0xd5c1fa4aad8122 0x972563c2a3159e)) (q (w 0x2b1c404825d89ba 0x1f0473e84f1008e 0x1f0627b84f900e6 0x13e42788d33102d) (w 0x2ab42fd8f1b09ee 0x3cd425e4aad8122 0xd146608cc2958f 0xb5c4e2812706a6)))) (q (q (q (w 0x2445568ac70476 0x37d4131885095ab 0xfdc6d38175001e 0x32c2570c5fb158e) (w 0x17940dd834506e6 0xb5c09383531b76 0x2b842fe8ac70476 0xd160488aad15aa)) (q (w 0xd1400786951a79 0x17ec57084f1085e 0x2ab4009801715aa 0xe6427f43458122) (w 0x19b449644ff924a 0x284478d4aad925e 0x1632508c3450122 0x20ec3f6858d99ba))) (q (q (w 0x398c57a8450958f 0x32ec2b784db1bea 0x4c661837505c2 0xd142bb842f0de2) (w 0x2442788a11002e 0xd322bbcf1b0daa 0x6c42f68ad59346 0x17b2570c2d7035e)) (q (w 0x1a6c1a98aef836a 0x2b846fa8079024e 0xb5c1a280910aee 0x2b1c37d45779422) (w 0x39842fe81bd09fe 0x15dc2fd8995068a 0xab2563c3570122 0x1a6c1f98cc30ade))))) (q (q (q (q (w 0x4c5638df500f2 0x17ec217834505ae 0x284400b80910aee 0x17ca156cf1b09e2) (w 0xb5c0d781b115aa 0x1a6c5858352958f 0x2b1c6fa8079024e 0x15dc2fd842f055a)) (q (w 0xb5c00b83450122 0xab678d84f11422 0x1e41d5869b07e5 0x15de16b80170026) (w 0x10bc2bb8e7b001d 0x13c415686eb0bf6 0x284400b8f1b0daa 0x18aa156c091068a))) (q (q (w 0xfda1a2c2330caa 0x17d434483451416 0x277c16d89a887ef 0xb6e04882ad0bea) (w 0x3c0938a0b1ab9 0xfdc16d80171516 0xab604882ad0bea 0x2c3443a8a990aa9)) (q (w 0xb6e51d846d0d26 0xfde15688751e35 0xfdc16b86e31c61 0x14bc49745778122) (w 0x3e4021487591d6 0x13543788d470b52 0xe6448b40f98846 0x29246614a118a42)))) (q (q (q (w 0x152c32f80f90812 0x6d41d88355165a 0x265407981b303be 0xab416d807d00f6) (w 0xfdc16b80170122 0x3c9a07cc5770daa 0x192204ca990762 0x8bc09085531492)) (q (w 0x28ee16b834d069e 0xfd2524c45f1491 0x10245248cc30762 0x3e42fe8ef90cbe) (w 0xb6c03e807b132a 0xfdc00b8091055a 0x3c9c54c40f98aee 0x29246de8a3a87eb))) (q (q (w 0x36f444143f587ea 0xb5c2b78a990a96 0x99c0de858c8813 0x16a40cc8065045e) (w 0x1a9c35484cb052a 0x211c42487ed102a 0x37ea133cdbd0e22 0x18dc43a82670cda)) (q (w 0x1024524865f1cc2 0x11c1fa838d09ba 0x282c2fd8ef90cbe 0x1b5427880f913ce) (w 0x26541fb80170aee 0x24415682db00f6 0x1afc12f8f4c81f3 0x17d434784d90d8e)))))) (q (q (q (q (q (w 0x3e604882ad01f2 0x1f403b83b112f5 0x3e42e185c100f6 0x2b0c5f142678122) (w 0x36bc59a85fd1022 0x1f9c404869b0faa 0x311c03a80730032 0x170436c82670f56)) (q (w 0x16fc4ca8e610b86 0x2caa133c09101f2 0xab603b826184c2 0x1a6c6d785fb1a6d) (w 0x1acc03a80731bd2 0x99c4f382ad0f56 0x170c2e086d90da6 0x288c04880f90b7e))) (q (q (w 0x3e604880f90da6 0xa2c2f642678b22 0x273c77b42ad850e 0xa042f642db906a) (w 0x343de43f5850a 0xea1fbc5931e42 0x8e4318825308de 0x352c1aa42538d2a)) (q (w 0x13fc16d86fa8813 0x11bc4d0825685b7 0x1a5411c86310aa2 0xec43e0425790a2) (w 0x642fe85fb0cd2 0x277c42187e700e6 0x13dc13380911cfa 0x2dfa2a5cf1b09f2)))) (q (q (q (w 0x271414885fb085e 0x1546007823506aa 0x33c40da869b18e1 0x154403c818306aa) (w 0x13dc278854f0a96 0x3e40488f1b0dba 0x118c2ad454b84ce 0x2ae41bd814b08c7)) (q (w 0x15120a5c6e10ae2 0x52c74645458936 0x92c04888411b8a 0x152c07c85930dc2) (w 0x13dc1258e8c8297 0x152c42086e10296 0x21b41f9414b8122 0x60c678869b0866))) (q (q (w 0x2c5c2a7855100f2 0x52c00b82d71c62 0x99c2a586e11082 0x17aa0a5c0f90122) (w 0x291a125c4c3098e 0x99e048814b0bea 0x3a1f9c3991249 0x92c1338a8b0b26)) (q (w 0x3e4048814b0bea 0x3a342c885508297 0x13dc27c84f10a9e 0x3e40488f1b0dba) (w 0x164412983f684cf 0x16444e282a9097a 0x95c023825c84a7 0x164412985fd0bf6))))) (q (q (q (q (w 0x99c04885750b1e 0x97212bc0f90296 0x15442fd8e7d006a 0x1b74048859104a6) (w 0x153c27884f909ee 0x52c07c826704ae 0x1c3a129c0f90b26 0x168c29342579596)) (q (w 0x1a441598a7f1666 0x97400783f684bb 0x2a2c007425d8496 0x17d412e814a84cf) (w 0x52e04880f904a6 0x1e403982d90811 0x3e42c9814a84a7 0x52c36986ea8297))) (q (q (w 0x645ad880884bb 0x170c2e08c471b46 0xdec4cf8cd087ef 0x398416d44098ae2) (w 0x1b4c2bf83570812 0x3e4048814b0b7e 0xfdc094800d174a 0x17f40a586db0afe)) (q (w 0x3e42c8809104ba 0x1704639881685b7 0x11c26e82610b86 0x163c4f3825d0bf6) (w 0x52c2e186d301f2 0x972130c2db0122 0x97604882610bea 0x974093818304a5)))) (q (q (q (w 0x52c2e085c30b7e 0x23a07cc09101f2 0xcac418414b981e 0x9865c7891084bb) (w 0x20ca16dc6950c61 0x151403843f79602 0xfbc15440718122 0x1a5443444098366)) (q (w 0x12f616a89a88867 0x3b7a26ec9971455 0x1b7a293cf1d1a86 0x7842f845458b82) (w 0x35740308d548a97 0x25722a7cf3108e6 0x2b9a2a8c9550c76 0x31e447a4575831e))) (q (q (w 0x72c10e4577922e 0x17fc10b47ab856e 0x1f0620f83f88f7b 0x1f9e3ef80071b51) (w 0x36a2404ca2d12a1 0x30bc48148179972 0x210e0208c5a9083 0x1ef22a5c5ff0a95)) (q (w 0x1ef619082af03c2 0xee2434c3590e71 0x58c630873906b2 0x21b6047890686b3) (w 0x12ca43ac4011261 0x18724bdc1bd0162 0x21b44874995844e 0x267e291889890db))))))) (q (q (q (q (q (q (w 0x18e615086390d51 0x20ca12ac255047d 0x32f24d0c6d30b86 0x3a024d4cc031e76) (w 0x2d3c413415782ae 0x1e2c3e549df8dd2 0x297c18042a5854a 0x2fbc1df478b8f5e)) (q (w 0x69a0e8c2a303a2 0x2bc20d3cb670592 0x19241e549e79526 0x23cc18f88de8797) (w 0x3400787dc9417 0x4d45f747dd8022 0x44312413582ba 0x189626a8b2882bb))) (q (q (w 0x220632a88810d81 0x2af2187c30f11d9 0x25744ab8925140a 0x28b63368a1a9447) (w 0x1b9416883771a31 0x286c3f6830b0b9e 0x18d455e866d108e 0x163c752857f0b6e)) (q (w 0xa843f681a69477 0x211400487af07fa 0x26142738eff108e 0x16dc31a8abd1842) (w 0x25547358923127a 0x15fc51d887b1156 0x1dbc3e541a78b1e 0x128c3b7c4cf038a)))) (q (q (q (w 0x92423d81a3087a 0x186430d86a703e6 0x1fb440088150b9e 0x211c42288491436) (w 0x3aec3368c211dfe 0x3a942bf85b70c6a 0x24f42db8eb4887b 0x69c21e89551226)) (q (w 0x15fc511857f0b1e 0x69c0558958834f 0xd1c13584348157 0x1a9c0f982490946) (w 0x20542e78bed1356 0x212477f87ed1002 0x18d450d8847108a 0x19b455e8c210b6e))) (q (q (w 0x15fc1da85351d4a 0x163c79c80ab0b1e 0x25742b88b68834f 0x2fb2055c0ab034e) (w 0x35470041a78cda 0x9ae2bc80068493 0x10d637287051a4e 0x10f638184970b61)) (q (w 0x1f2e1be8e0d00c9 0x113c22681950926 0x288e1968041168e 0xabc10d89b1079d) (w 0x86a51dc07d00f2 0x17ba51dca3b03d2 0xabc10d4a4783f6 0x295c0324a4983c2))))) (q (q (q (q (w 0x11342498a5786fa 0x2d1c20f80c1089e 0x34c0bf818f00e6 0x17fc19680411ade) (w 0x3c2451380e081a7 0x288c22780bd0976 0x29240698c410846 0x34e19680410bfe)) (q (w 0xdf403282b51475 0x351a249c445080a 0x29b400780e10842 0x382511c017038e) (w 0x1114249844d083a 0x2f406080ed1446 0x386069832d0082 0xcb4070819b168d))) (q (q (w 0x72c26d806481c3 0x1ec06b8c5b1d5a 0x2d1c02080d30182 0x124e070832d031e) (w 0x35c24980171a91 0x34c02080e100f6 0xe043728e2681c3 0x16a2249c1c705a6)) (q (w 0x28ee26d84491502 0x292627484e71269 0x295c0c080171475 0x136c2244a5f82fe) (w 0x295c52f8445080a 0x110409c4a5f82fe 0x6045a380c114be 0x3841968041031e)))) (q (q (q (w 0x110619680411cb2 0x77462085951475 0x295c2028445038e 0xcb40208b470182) (w 0x11040708e6901ae 0x29fe1a5806494bf 0xbb252fc19b14bd 0x134425c837d1a9e)) (q (w 0x77462084210892 0xbd617a8037038e 0xcb406080ed14ad 0x2d1c0ca87ca81db) (w 0x2552076c32d01da 0x13464ac894f12fa 0x107422484db01d9 0xcb40208a5f05ea))) (q (q (w 0x3b622080d701aa 0x26c41a584db19a5 0xfb458d84490972 0x35c02086d30db6) (w 0x25f622084f3083a 0xfe424584b708e9 0x6545a344759cda 0x7a252bc32d0182)) (q (w 0x1940e5834b078e 0x11d4224840506fa 0x5c20e84f312fa 0x384303801b0082) (w 0xf1e52b844101a6 0x7746208697196d 0x71c7368e691522 0x197c1e3803705ea)))))) (q (q (q (q (q (w 0x354302832d0082 0x384069844101ae 0x312c1d942f581da 0x13cc01b81c703ba) (w 0x35c06a832d0daa 0xdc2028b60878f 0xd4c119823b00ca 0xecc210836b05a2)) (q (w 0x25f41fc44759882 0xdc2028465083a 0x8541a581c700ca 0xf1c23a82af051a) (w 0x295c096832d0082 0x34c07086070036 0xbd422080d701aa 0x101403240e181da))) (q (q (w 0x12e40f484490696 0xabc79540ed80fa 0x35c02080ed1882 0x124c01b841d0702) (w 0x110452b80e101aa 0x1074279851701a6 0x295c0708493006e 0x146a069c44101aa)) (q (w 0x34c58a40e189e6 0x1b6c36e83f881a7 0x6ce0d9847281db 0x1c1438183791605) (w 0xf1e1ee841a85eb 0xf7638386591605 0x220a220c6451a25 0x60428b447385ae)))) (q (q (q (w 0x11fc09b8db288eb 0x246a23fc6f90dfa 0x18ec4a144938732 0xe7c1e246979292) (w 0xd340bd8ca6878b 0x17d4717488386a6 0x20cc04e83f692fb 0x20ce1ad886887ef)) (q (w 0x20d2376c6e30dd9 0x12b422d48699816 0xc04a8dd1186a 0x295e37086ee8007) (w 0x169c2d781510339 0x2f6406b8dee94bf 0x36742f74a8b979e 0x9e0138b869527))) (q (q (w 0xb4c0538e0308e9 0x11d66ef83ce814f 0x146a563c3571901 0x2b2e12582a90302) (w 0x2b5660986d30daa 0x2b8621285fb1736 0x17ac36c8e090d65 0x35413380368d67)) (q (w 0x288c01d403781ae 0x10419380d701aa 0x25bc1478c2284cf 0x5c1f588930bde) (w 0xa3e2128d471e12 0xfae02f82331b41 0x3401d803518b9 0x1f72449c00f0022))))) (q (q (q (q (w 0x14b47434a238c52 0x1f72449cc431126 0x1f76334867d16f6 0x286a573c4e10891) (w 0x2f8c03087dd062a 0x15fc6a0840b1522 0x3c4c2fb860515ce 0x14b46f48e871712)) (q (w 0xd462088930a46 0x3c008800d0076 0x38e4621403b9886 0x40c0cd8ae88fbb) (w 0x286c423830b1412 0x14c43eb87d50e1e 0x643ee8f130afe 0xd46208c430076))) (q (q (w 0x66008800f001a 0x645ba86d50ddd 0xd6008800d001e 0x2b0c31986351445) (w 0x181c14b8be3150e 0x1c3c42488150dd6 0x2e245cc89b90d3a 0x1a8436a857f1882)) (q (w 0x2dd42788f130faa 0x44006800f0032 0x14bc19587d68077 0x6401a803b1d0e) (w 0xd450e8d3e806b 0xcac37740358032 0x283c743852f0fae 0x2dd436a803502ba)))) (q (q (q (w 0x44006800f0032 0x3e3008c5c801b 0x37a429287ef0fad 0xf72006c019001a) (w 0x181422740119306 0x25d4385403589c2 0x2c2412382288077 0x4417a415d8686)) (q (w 0x1c0c13587048023 0xc540ea8d38852f 0x1a761e5873887bb 0x31121c3c387167d) (w 0x36fc66347d5864a 0x1f7657283b08faf 0x1f5e16883770fad 0x1dc03a80730019))) (q (q (w 0x5540d8887080e7 0x25e412c806502ae 0x1b84383849d05a2 0x21c203ac377167e) (w 0x36aa03bc05f02aa 0x2ef40328c2d013e 0x1274168801300ee 0xddc59f86e10e0e)) (q (w 0x1dc07c807480ef 0x1de279851880eb 0x55e49c898511ed 0x295a438c07d0761) (w 0x14bc4834893864a 0x1c1c2bd8bbc92f3 0x26e635283c09307 0x1c4a4f9c32d13e5)))))))) (q (q (q (q (q (q (w 0x335a511c70f04fa 0x26641ee4a579852 0x107413343dd9752 0x2a1e2748d5884cf) (w 0xd2574c1af03c9 0x14345d140358082 0x14364e7878d1142 0x366257ac2c71211)) (q (w 0xfb400b80630936 0x2c0612b895c87db 0x30ea585c5bf16f5 0x120c5784b0d8b7e) (w 0x2a3434386f91623 0x1ca439c880d0c9a 0x28e258ac9e512d2 0x3cbc4b44b2783aa))) (q (q (w 0x1a3c0064b2997d2 0x158c4a34b2d8d22 0x36f41d583d4966b 0x194c26f86be968f) (w 0x1b0c2458b0a969b 0x2c2e34480610ca6 0x3a625a7c48b0c51 0x24d25adc6f90b02)) (q (w 0x24fc484893b0746 0xe8e44c88c510ce 0x2d8641289cf1d75 0x25625b6c1db0601) (w 0x17f44e14b758cda 0xb4c16a8e8c970f 0x10245bb4b898db6 0x1ca204c5bf001a)))) (q (q (q (w 0x29a5bbc4f909ee 0xf3c10582ed0dba 0xc8406d817f02e6 0x390a053c6e50702) (w 0x3825cac6dd05a6 0xbb40e380731c06 0xe0419080a7172a 0x14bc49840a78dca)) (q (w 0x2da2070cdff11da 0x2fc1318065093a 0xc8416a8a7505da 0xf6205fc6e50702) (w 0x380c0a885ef03f6 0xbbc53e87cb0db6 0x2da424e8de705d6 0x29c37283810642))) (q (q (w 0x29e5c38e5f017e 0x2c1c03282b51e55 0x29c1c08b69093a 0x80c2ba800c817f) (w 0x3dc10a41fb83c2 0x5446b440f7879e 0xc8415d8a151482 0x320c20442038702)) (q (w 0xf4c157820b0412 0xb4416a807307b2 0x30466982eb14fa 0x195c4ba8659032a) (w 0x1b940538203017e 0x3fa053c3210702 0x2fe31889a502fe 0x16fc16880ed1b2a))))) (q (q (q (q (w 0xeac006419580e6 0x10266ca8289042b 0x1b541fc8429017e 0x16fc039819505de) (w 0x2fe19083cf14fa 0x65616a817b1d71 0x16fc20482db0019 0x17ac0ff85f285b7)) (q (w 0x7fc26185a883ff 0x1b540ca82db0d26 0xf3c05f82d505de 0xc841758a7d0b7e) (w 0x2fc1048104817f 0x369440f80d31db2 0x1f2c24b849105d6 0x66c19080a71afe))) (q (q (w 0x1a4c34a800c817f 0x8261d5834c832b 0x2b92105c20b148d 0x7f457242db841e) (w 0x82c1e782db0bde 0x82e0c785bf0642 0xfe403981df0375 0x3aaa16dc2ed0daa)) (q (w 0xb6c36b86dd01da 0x2f42df83210416 0x187c34a8621001a 0x82e05f80d31db2) (w 0x81c0fd8ae50019 0x82c2f585f303c2 0xbb20fdc5bf0642 0x11ac1fc80ed0daa)))) (q (q (q (w 0x7fc2f981df0072 0x16fc19081fb0d26 0x2fc05e80d31db2 0x7ee70c81028073) (w 0x2f441e78acd0402 0xc8431888210812 0xfbc21580170b7e 0x10a40f0800d031e)) (q (w 0x7ec56642018072 0x84c006823d031e 0x208420480f7055e 0x16fc10085ed0c62) (w 0xfbc2158017017e 0x7ee19080390852 0x279437c8df31669 0x2d24750870f108a))) (q (q (w 0x199c40f849717e2 0x85c0c782b513aa 0x1a542f185e9001a 0xc8431981fb0cd2) (w 0xfc421580a701a6 0x7ee01c842907de 0x261a100c1811999 0xfc40fd82e905be)) (q (w 0x3a7a0fdc039017e 0x3da103c42f0986 0x146408181830426 0x10b411b80d7031e) (w 0x199c40f8497040e 0x96431086d50bda 0xb4c0e381bb05da 0xe40fd807303be)))))) (q (q (q (q (q (w 0x16fc19080bf017a 0x2b3201cc0a701a6 0x341b583ab0246 0x38205fce03085a) (w 0x31b207bce5f084a 0x30a0fdc6d50dba 0x98c6d281fb1d22 0x784611420780be)) (q (w 0x6042df8df10be6 0x397c07b851b0a2e 0x4c053865f0417 0x85e12582a88427) (w 0x305a11ec2630399 0x112432f84b91be2 0x3a2c20586d30dca 0x27416a80150302))) (q (q (w 0xb6e24d8b1c8497 0x84c021823d0496 0x3dc28d851701c2 0x199a109c0131cbe) (w 0xfdc17586e50716 0xb540098335040e 0x10f40034207813a 0x67437282f31972)) (q (w 0x81c1058b070cbe 0xb5400985170302 0x397c07b851b013a 0x125c223419d8426) (w 0x82c2ff86630936 0x3dc0ce8263047a 0x197a0cec01301c2 0x81e2df8c2d06ee)))) (q (q (q (w 0x8f417582db1985 0x85c2ff8043066a 0x604109819d040e 0x27400980e10a2e) (w 0x397c07b851b014a 0x8140fe8e0e833b 0x85c6a385f10086 0x2e4a103c5f7165a)) (q (w 0x3974105c94709d2 0x2d2c1fd88b516c2 0x12c4477421389b6 0x257459a8b008497) (w 0x1c730824b0a62 0xa2c1aa83c50426 0x19a4263800d1346 0xc2c10283571bba))) (q (q (w 0x15fc67382f3112e 0x27410380a505aa 0x85c2df86d30b66 0x146c0c08d470086) (w 0x3dc72f80e10a2e 0x82c4894205802a 0x84e6e382128417 0x1fb44f28e77153d)) (q (w 0x29d475d8847108a 0x136c5a583fb0426 0x92a109c20b06ae 0x1c1e28e610a62) (w 0xd54105821306fa 0x131c00689a30516 0x7f41778ddd06ae 0x16fc0218205041a))))) (q (q (q (w 0x85c6a385b30da6 0x81c05282d50afe 0x146c0c08015013a 0x3dc72f80e10a2e) (w 0xf0c4b98eba83fb 0x1b7c0db85bf066a 0x17cc54e800c840b 0x3aec6f88b790c56)) (q (w 0x32105c1810afe 0x37c4314885108c2 0x83473b84fe841b 0x1b94105836b1986) (w 0x6042bf82050da6 0x81628b851b06ae 0x18b42d98e610fd5 0xa3438482910be6))) (q (w 0x34238859f07aa 0x102c22484b90b46 0x34bc0e6806304b6 0x6dc1798335037a) (w 0x27410382d50026 0x10c28b8181002a 0x105c51b1706 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,7018530801072249304749169099055123),(2,15089733908562725355524),(3,16980213949),(4,27985199123),(5,37783396483965495401381892),(6,13825851550),(7,1121528811856904328),(8,139104597401787),(12,136353267695774),(13,136355080093915),(18,7121298999747529801881),(19,4612172442925231702064),(20,37782916652445147639250992),(21,25635856415),(26,1085478024403820697),(27,596757225156455090229926371479),(28,594282856382804851003082743961),(29,9335151508813493272732),(30,89463204128345290686382105),(31,145140366901257),(33,11275534473),(34,13423018121),(35,13423149193),(41,15089778950057228369924),(42,1139541013624791229),(43,1612349146651181097),(44,1062978719441445059),(45,210012828524606),(46,63140865294125578539186310157405569028),(50,13691617436),(55,14942214005766452543494),(56,136904835817669),(57,13020446866),(58,16980582587),(59,122060220686486),(63,131954281685163),(68,1098984423226056857),(69,136352864600151),(70,1085498367919587535),(71,195720653922377),(72,16711991515),(80,73753219599961214611062936),(83,1139541013356355753),(84,122609707712663),(85,9150666053128334041212),(91,130869614466960133793726489),(92,8892402629997261094961),(95,69823399079018971216068770),(97,85772108734610),(104,10256777031044749778962),(105,110513871986841),(108,1076429036592807996),(109,86871620378770),(110,115463853794978558131003448),(111,40546220779979516836871471025920352408),(112,16644636824),(114,210013902397502),(118,909835989534924979),(121,1044962122311262374),(123,136354945622168),(124,16711901371),(139,1270064574820999191),(146,986394981894971547),(149,67103463590368790980288686),(154,23575750731573682906464262),(156,122059750908057),(158,11806208975238511067165),(159,53175285961242823747539360430483111965),(162,1072084487135500449676905406486),(165,202867479502921),(169,9003078573244483518628),(171,70730056410586219985510462),(174,6369414459848860481555958788800538),(175,1297054836503805975),(177,1441187619047669777),(183,1720437187243892823),(187,990906280116977816),(190,8117553796212875280533),(198,1297054836638056472),(202,131407411994782),(206,614090803779522636413559570579),(207,210019607330926),(208,195720317820963),(211,199019188805706),(214,1085496715363328169),(217,70730720777161780380655810),(219,73751633161953178209763479),(226,1315075283132653602),(230,94569275629730),(232,29231292844900675058727803568180447063220460584966),(233,196819493969961),(237,10847144907794660253730),(238,58337459986447837324140680),(242,95668787273890),(243,126455112851618),(244,126455515504802),(246,8389533799),(253,116010826104984),(254,74961961145808584847851667),(255,8781690634857772032165),(256,67405510478729426813247624),(257,9335137999112310694041),(258,19185152482161369623437959711318698489772677992382958207713432),(259,4888632710183233344310888136638612),(260,7121289991998116544671),(261,185597922433500415770806292553451564152318968514895993),(262,584378731458015537498491699351),(264,16980467932),(266,927847638929727662),(267,8560329705974935371934),(278,9039976582587138564269),(283,1058459173606678686),(286,130303403532450),(290,1342130966160039973),(292,71939609631197679930515607),(294,11806407135271785529389),(297,70729318639943150436868250),(298,1053937981793280162),(299,563010432869826620),(302,1121530463137636505),(304,93700606295020249127780390),(307,70125630542933125091238039),(309,16980353213),(310,1914091971288031279),(311,15436439719),(313,1342104577746755623),(317,10920972421984172711944),(327,8560329699926145015944),(331,16980541676),(334,96718677547956825762406441),(335,13577366650333440614441),(338,12433393762997511749672),(339,11216124826914795126824),(340,8560329705973794521246),(342,1044962122311000235),(344,56631157735483),(350,864788446912544936),(351,1080961229026328744),(352,594281343638898662748470952072),(353,131955422748872),(373,103366442385556),(378,139104597409979),(380,126454038732902),(381,76473229051235222850707609),(388,170428262039574),(391,1116976278525190201),(407,1135039062928982040),(408,563012083009699888),(409,1135039062929260602),(412,948299853193923863182257569851),(416,563006582632587305),(418,8892402629447102455981),(419,1486237360290619461),(420,131957100691567),(421,869289847181066376),(428,35901702239992659190927823656884683787388370075652),(435,188186231035255645813549957124),(436,307032101584110996091390001156),(438,8744625990132565426349),(445,139101912670395),(446,13691789501),(451,16980476077),(458,11806425149669892284448),(464,210014304690223),(465,113950556738675721029238870),(470,12886466746),(471,9335151501666667946194),(482,12886425663),(483,12027664488512367419461),(484,486442641664802866),(485,208915598811213),(494,544994385696612393),(498,128451984265228652957433923),(500,6936818042713054314645),(501,9335124487216131694765),(502,8670893063630996660410),(505,138551351017535),(506,1044962122311016623),(507,73751264200044608293634199),(511,1085496718316462281),(515,614092011044896566137612075156),(517,13691822274),(518,13691846853),(524,1612345298024849487),(525,12027664488512367419458),(536,1035941177416278210),(537,8671014676765800259753),(538,16980582636),(540,188180185631299740482142339076),(541,1513254010252492869),(543,110512261275801),(544,14315182367881767813124),(545,1053944575775580218),(546,106663500767381),(561,8117553796213076680858),(569,846779545894019226),(570,4868256207162478294758052183974048),(571,11544002637),(575,7707625162205517257178471521714180),(580,195719647174733),(585,119859653066815),(591,8597029507998067925140),(592,968380583385440407),(601,139100771614868),(606,136904365981843),(612,1053952272357073005),(615,1513254010252525640),(616,108208011521562439939194918),(622,233653133688870),(625,1080978823360118984),(629,31132902365895150459289604),(637,119861130453155),(638,89620667891861),(646,1860034480430342200),(647,53175285961234361156103573687935238173),(650,131954281152575),(659,4868370110340477774517897425830024),(674,1099005316765868210),(675,126457259958374),(676,1080990364607684632),(677,8781690621113876734121),(679,579423041849166354041236045975),(680,1135043461243666541),(699,792342078517930498563280175163),(710,13135135732753557717028),(720,13355938164705535516714),(749,8892199941622730186912),(751,1697917539570991142),(772,999920077515530397),(774,14094393464882963415165),(775,71335294322393693130547373),(779,90069069184355891866329122),(785,8855193821698016993345),(786,8560221605838170955929),(795,138551888117884),(796,13577312605488443564077),(798,23891632205),(805,1711436585461358637),(815,138554573168874),(816,71939757254703061325463722),(821,8855473100950074122326),(843,1135035763588440154),(844,112161730027669),(846,973135723443367235218724487172),(857,71939646596774211270262937),(859,1053947874042003513),(872,231453774987314),(886,136905372786872),(906,1085479673335890089),(907,1040453574143393999),(909,14351864145614343290884),(910,195720318304329),(911,210012828319775),(912,1769969080590188548),(913,14647012050793696116740),(914,14942159955973048942596),(915,14794631044877875544068),(916,15089787958356128956422),(917,4612194985665668808784),(918,58830785069094),(919,23958765630),(920,3547457),(921,486442641329258546),(923,14315015698961427202052),(924,14499483139698522718212),(925,14610163604140780027908),(926,14794640053176776130566),(927,14942204997467551956996),(928,129660762420795607546544150),(929,14351918195407746891782),(930,579387977797812130688010534940),(931,14610172612439680614406),(932,129660910084843282132140099),(933,1032473126219815922666714988611),(934,235235811468354868127023104006),(935,1711436583984963613),(936,3456766605433942619774236212266476973188055046),(938,3449113),(939,3219739),(941,199567937781810),(942,3137883),(943,563009331411771418),(948,3219749),(949,3252517),(951,200569863221943472371527884834),(953,3252519),(956,3449129),(957,3481897),(958,3547433),(959,3186987),(960,3219755),(965,8458532399486750099253676430786610),(966,3383607),(968,3449143),(970,3547447),(971,3383611),(972,3416379),(974,3383643),(975,139104060407995),(976,927843789497942074),(981,8892375579808234807432),(982,3416411),(983,229254751731762),(984,3219787),(985,3252569),(986,3187015),(988,3252551),(989,3187019),(990,8523301091693531832484),(992,69823804956933137469309123),(997,7527140877967991996564),(999,3416405),(1000,3449173),(1001,3449175),(1002,1121506270794416192),(1003,9335034388831546867858),(1004,1135039062929490006),(1006,7084410013000043536520),(1007,139104060408012),(1008,2089303612203088261583881382264836),(1009,2974053),(1010,1098984424501346468),(1011,76473561092637345715691668),(1013,544994935116857380),(1014,3449189),(1015,2039961),(1018,869298094524981408),(1020,24092983358),(1021,1080990367292039232),(1023,3383659),(1024,3416427),(1026,3481963),(1027,1085495068377850032),(1028,13209003790334295916614),(1029,7748157799204035661956604951134214),(1034,3481969),(1035,9003078582589929660564),(1037,227055728476210),(1038,8892375605649576845480),(1039,1135039063399309484),(1040,1071985919098699949),(1041,8457957943318032884827864413814788),(1044,207266331328604),(1045,2398346977998698528809),(1048,1121530463137636536),(1049,118779765975004035110010884),(1051,207266331369532),(1052,8634112164374414426184),(1056,1135039058767880232),(1057,574473699359187614264108327065),(1063,208915598417965),(1064,1062978720179380399),(1066,8892393622247847714991),(1067,8707921652069246017699),(1068,139104597401793),(1070,945813394018091088325082480646),(1072,188186834760201105790816354310),(1074,1071985919434211494),(1076,209469851517022),(1078,13135135732757651398714),(1080,113812339941534),(1082,136352864600133),(1084,93700237423233158507462728),(1086,14462675240287337824262),(1088,8892402629447505428653),(1089,8818408461728264634538),(1091,3800470670434919473193),(1093,92369177813049),(1095,1098993770417291427),(1097,16980582593),(1101,4058770143806306730046),(1102,73751411801024293963628706),(1104,25636356155),(1106,131957099831405),(1108,195720318378052),(1110,210019607330910),(1112,1053947874310463551),(1116,1724912745901768726),(1119,423374102859235366),(1121,4058747620859293614121),(1123,196819964190755),(1126,1612420071593664610),(1129,1071985917487964323),(1131,4169446102448839639090),(1137,14362935448),(1199,1098981675118133305),(1200,8560329705973257412771),(1201,122059750940866),(1202,1135039055815106663),(1203,62129588224062),(1204,14462598659850004201478),(1205,1582191371073917402547305542893572),(1206,1603407919570575428),(1207,1040453574143393993),(1208,25636487227),(1209,106115624296602),(1210,139104127639708),(1211,3088695),(1212,109963645501465),(1213,139100770574357),(1214,16712081639),(1215,71637525696214962529476771),(1216,8781708649255677542556),(1217,139104597401788),(1218,508965586127536169),(1219,1099007517198532786),(1220,11437445230550160130089),(1221,1396163717603147801),(1222,3481957),(1223,486442641933279282),(1224,544994935116955704),(1225,7121289991998116454554),(1226,60153611234756722313895573175625154594),(1227,3481959),(1228,2941239),(1229,33249408106538926386593830),(1230,3088741),(1231,14362288135),(1232,8523418180336242458772),(1233,1080995317913600191),(1235,1630371791967707210),(1236,117279824591127128993562628),(1237,1630365194897940522),(1238,563016481123041336),(1239,1342104578082299938),(1240,113262516822174),(1241,195720318345252),(1242,195719647010852),(1243,3383655),(1244,792315781392715601670683688992),(1245,16980476097),(1246,563016480049299512),(1247,8523413693780588830886),(1248,118211459940511),(1249,16712007873),(1250,8560329705973794463902),(1251,3088681),(1252,195719982514212),(1253,3088753),(1254,544996034964029478),(1255,3383679),(1256,3137913),(1257,544997684231520312),(1258,16712007849),(1259,139101912703165),(1260,21542846526),(1261,1044962122310475815),(1262,8892199941622528811168),(1263,8855491066420986871864),(1264,15348659458699113726002),(1265,563016481123303480),(1266,3416445),(1267,63145794036036813738244070229735186436),(1268,93700901641088210332770345),(1269,1711436584052072507),(1270,544997684500291625),(1271,1724940787072729136),(1272,139100973129882),(1273,8892199942721033732249),(1274,138554169589859),(1275,210014304976975),(1276,25636233278),(1277,134705074331798),(1278,16711753897),(1279,563010433742258268),(1280,3088705),(1281,7018411948854286449054533474811925),(1282,25703686209),(1283,1053947874310463552),(1284,3449209),(1285,7084306412612870471737),(1286,1040453574143320214),(1287,136905574195401),(1288,109964048392255),(1289,508967238280806459),(1290,139104396091548),(1291,3416421),(1292,14698602646),(1293,66527836225592),(1294,2040001),(1295,25636249679),(1296,2039992),(1297,25636356143),(1298,16712106041),(1299,8781695141208057897161),(1300,196820165517350),(1301,196819494158374),(1302,544997684500217912),(1303,196820165517382),(1304,23891599365),(1305,1135039062929309760),(1306,210013633888335),(1307,139104597278913),(1308,544992184458739750),(1309,67102947059014529885405320),(1310,23892639749),(1311,71939794188723605458084010),(1312,1085473625686220960),(1313,8707921672961711882405),(1314,1711436585461358651),(1316,14631485523),(1317,196270007050281),(1318,16712007833),(1319,25636356161),(1320,25637412929),(1321,3137917),(1322,563010433809350718),(1323,37782916783066031587999818),(1324,1053947878404079679),(1325,8781708652557031366857),(1326,27918278712),(1327,999913479371735192),(1328,25636487233),(1329,14362288133),(1330,128651249950725),(1331,132505178480829),(1332,131399760461880),(1333,118211393167510),(1334,70124486727690471777525896),(1335,1121528814205739183),(1336,8892199941622528811161),(1337,71939646596776409353797790),(1339,9298280541413661016188),(1340,1085495067438309552),(1341,105563317805120),(1342,869298093518250132),(1343,7527140869721453461640),(1344,14832672962),(1345,495455339551465542),(1346,130307833176236),(1347,4612172461069388439602),(1348,139103120662685),(1349,72846304045475188969119897),(1350,229256563843149),(1351,563010432735346747),(1352,1663173),(1353,72241878051680066446098594),(1354,470968576149796767899684002923542193684484),(1355,196271215050844),(1356,14832853164),(1357,208915598762076),(1359,13135216819544397938756),(1360,495430047629721638),(1361,208915598762044),(1362,1612345298024710185),(1363,1396163717603221529),(1364,196819762864166),(1365,1396151622572638230),(1366,1080992566852051016),(1367,231454446207012),(1368,196819762864198),(1369,210563725279268),(1370,195720318378020),(1371,495455339216093220),(1372,139104597270716),(1373,8892389112048935887009),(1374,210014305083486),(1375,563010433809367132),(1376,8892393620597372223599),(1377,13577312605488510672937),(1378,3449191),(1379,208919893876827),(1380,8191322758109472342169),(1381,70126220951346671708160198),(1382,104466222637210),(1383,563012083210747952),(1384,210012559884319),(1385,563016481458847800),(1386,1103509467558502598),(1387,14020606465495427686492),(1388,1711436585461702748),(1389,210014103412795),(1390,127008492937411),(1391,8781695141208057520291),(1392,136904701567177),(1393,3023169),(1394,860288694569083016),(1395,1085478024404041864),(1396,95668787273893),(1397,8117553791813754970268),(1398,1657393389933281360),(1399,8781695141208057536675),(1400,13577312604387119996969),(1401,486447589735604274),(1402,117660227125299),(1403,15705358435),(1404,16980582632),(1405,1396151622572638246),(1406,231453774987323),(1407,8633941019887496151101),(1409,16980353196),(1410,25636298783),(1411,131957302050973),(1412,172627352576026),(1413,8892389116999288594608),(1414,1085496718383702182),(1415,1085498365570457769),(1416,111225344855146434646253609),(1417,1630397080936497259),(1418,2556477943876021332444841470726139236318843533231491432452),(1419,1099002568590942386),(1420,56217854805443375624716316),(1421,999917328870744259),(1423,104466222637226),(1424,1058450378654703779),(1425,210013902397534),(1426,1396207697464279062),(1427,544992184458739753),(1428,7951650384070138960901682816483334),(1429,136902151200932),(1430,132507192058014),(1431,71335294344894647226482863),(1432,136905372475561),(1433,1085498367650930864),(1435,1396176911138701359),(1436,1067481766225600674),(1437,8781713157805590569165),(1438,71939609662749818444439754),(1439,16980476092),(1440,132507057873052),(1441,1085489570752602272),(1442,13355951675504417628234),(1443,7527140879617729233055),(1445,8560329699926614810820),(1446,1085498367852478669),(1447,8781713157805590585549),(1448,111225344855154132972478505),(1449,7121289990348714778777),(1450,1139544862318485692),(1451,1085473625686220953),(1452,1085473625619112089),(1453,4612172457770786414651),(1454,120960239280281),(1455,8781690634858913194150),(1456,1697989016619008094),(1457,71335294313361752313847966),(1458,16712081577),(1459,13135396890949443747880),(1460,16980345025),(1461,911200040095977542840100962412),(1462,6288274916705013683692542533894178),(1463,3062357696612105732102),(1464,1035950524204638402),(1465,911196410662007375365004599320),(1466,1117024657037189227),(1467,14698569890),(1469,8892402629447102578844),(1470,8892402629444485013660),(1471,1071983718196175011),(1472,8818561578617231671459),(1473,92369178271801),(1474,1071985916682657955),(1476,1080992568933105843),(1477,1044957722989633672),(1478,8781713157803979694253),(1479,1396149973305196582),(1480,210563054059570),(1481,53882378666043),(1483,1716000116325220446),(1485,136905574113481),(1486,15121510078609214046209153087049875460),(1487,210563054059579),(1488,911196412949475699200350797889),(1489,170428262187030),(1490,846779546229661850),(1491,13577312605486631624745),(1492,196819762864169),(1493,96718530190178667869995049),(1494,544994385696899128),(1495,569483248557709473859642834972),(1496,210013029621791),(1497,1022656044101540738214270124036),(1498,93700385132293735796523067),(1499,210014305050683),(1500,210014305083451),(1501,96718677547953526690521113),(1502,1139544861915447452),(1503,1004408832393609375),(1504,15533275520426828382258),(1505,93700606322072636573409339),(1506,1080992566315180096),(1507,1080990367291924544),(1508,195720318099492),(1509,136355146301539),(1510,1333096278779002897),(1511,1040449725517078678),(1512,102266125508775),(1513,210014103625815),(1514,9039976579837017530534),(1515,12212095882857438904326),(1516,8892402627248079429833),(1517,999917328870400153),(1518,1117021365884354671),(1519,196271215050812),(1522,208915598368813),(1523,1603350193733214249),(1526,1630365194897940554),(1529,1099007515789058211),(1530,96718677764131257546375213),(1531,846779545692692634),(1532,25233924161),(1533,210013029670971),(1534,231454110531634),(1535,1053947873505157184),(1536,4746653364356956448973407507693624),(1538,208915598368797),(1539,139102986395757),(1540,138551887888505),(1541,227062037561438),(1542,109964048670784),(1544,210014305083454),(1545,134705074331846),(1546,195721459155021),(1548,131954818097264),(1549,202317723713553),(1550,508965586328887337),(1551,1040455772025512107),(1552,62129588387908),(1555,122060556214425),(1557,1657393389933035568),(1558,8744810636617775857818),(1560,117659019452456),(1561,8892402629445894545581),(1562,1558297154291458074),(1563,132505916776608),(1564,210014103625807),(1566,210013633863759),(1567,210010881908759),(1570,109964048924736),(1572,10403119255),(1573,1098984424501182617),(1574,24764162104),(1575,4464621033075992297528),(1576,8154307660125851435165),(1577,170980635459634),(1579,209464213651524),(1580,132505916743840),(1581,70126184003807081819349128),(1583,29621708139352918277373974),(1584,18776927656597554358921924727409786884),(1585,2089303612203088261587729672962052),(1586,1121528813266215105),(1588,9002857882568084365460),(1589,209463542431794),(1591,170849024859902946555495235588),(1594,210012828524609),(1595,136905574121529),(1596,11806425149670160818217),(1597,15975173135896869732384),(1598,23891640325),(1599,1080995314088116392),(1600,208915598630972),(1602,869298094524989593),(1603,1878054926924947506),(1604,132506051117257),(1605,4169446102448839548969),(1606,1396151622371262502),(1607,1720545485716340783),(1608,869299194237960362),(1609,71938207566063035659657382),(1610,1720545485716340767),(1611,71939609532131683140452521),(1612,911217564834510601242796245039),(1613,14352066847730554765318),(1614,932356736383549611),(1616,199019188805674),(1618,1121530463137497257),(1619,131404525985950),(1620,14647174186978827886626),(1621,28317832031714857941190543050886979367105661632518),(1622,13208364209366475989071),(1623,11806208975238511042597),(1626,14362288145),(1628,15906611389),(1631,16711999657),(1633,13691756731),(1634,71032730672951778725888163),(1635,139100973129898),(1636,1040456323392266441),(1637,8892402629997260972201),(1638,7896035213850658939016),(1639,441402797100351538),(1641,9002929948409063637145),(1642,14056711752231344865312),(1643,208915598770267),(1644,563012082405703748),(1645,1711436585126027341),(1646,195721459228708),(1648,96716463925156082222358553),(1649,3969968248809894539795619995785271166615666744),(1650,1035952722691031239),(1651,9002839868169239330967),(1653,1720437187243679803),(1654,1657386792527847503),(1655,114857250887196314448920600),(1656,1058450378587398298),(1657,1711436585125814331),(1658,208915598811227),(1659,210013633626159),(1660,210013633650735),(1661,25636511791),(1662,63145348102836858871132214381618356306),(1663,11437526296993122795542),(1664,208915598417949),(1665,2072817),(1666,134155586912443),(1667,13909408017268712341533),(1668,66527835988030),(1669,8121073729),(1670,122060220735667),(1671,126457461932231),(1672,60480052273193),(1674,206716306726953),(1675,94569275646117),(1677,93700606493222621519609968),(1678,210013029670943),(1679,11216124833512066236456),(1681,197369719930942),(1682,210030746722351),(1683,139104932954332),(1684,16712106153),(1686,8781713157805590405283),(1687,11476992165),(1688,10403119253),(1690,11806479219254303875113),(1692,170428262187046),(1693,1139544860908855483),(1694,589329282504779927391449628818),(1698,72845197051658138817970329),(1699,1044945627757691016),(1703,1103503968926556361),(1704,9039976582034362949807),(1705,195720318345284),(1706,102265051635863),(1707,1080966173539803194),(1708,4612172461069388365874),(1709,1103508917198708937),(1712,495455339551580233),(1713,58830784831529),(1714,563001636642365499),(1715,563009333357977659),(1717,4058725100662133604402),(1718,4058725100662133579826),(1719,8560329682881567023240),(1720,563010433809129531),(1722,864788446912536744),(1723,563009333358198849),(1724,122060556214431),(1725,873787398823288983),(1727,138554573168797),(1728,968380583385489559),(1729,8892199941622528843936),(1730,8892393607402762928297),(1731,4612231013360290193464),(1733,3615953696698992648217),(1734,1085498367919579337),(1735,1103508917198708943),(1736,1486240109874995269),(1737,119860459299015),(1741,210563859537958),(1743,86871620378773),(1744,9335124487216131555484),(1746,130304477339796),(1750,4685796232327844858647966997840024),(1752,13208364209366475874383),(1754,107212988154007),(1755,196270409736254),(1756,7896071247043240837177),(1758,112163139592379),(1760,1139526715812634772),(1761,136901815509155),(1763,105563317805113),(1765,8781708641010212880551),(1767,126456656355490),(1768,1558314196654440474),(1769,842270998262923327),(1770,72846562344937562890952873),(1771,72846488553457668425375913),(1772,56826302698418202083565721),(1773,1914091971287842864),(1774,8781690628810659405990),(1775,1080961229026295973),(1776,127008827957394),(1777,196819494387719),(1778,8560226109437932535960),(1779,121506236637330),(1781,864795043109781656),(1782,8523364145386782736542),(1784,1076489519061254295),(1785,14362935417),(1786,8523323606392395554974),(1787,1085497266528575663),(1788,1139540462862434497),(1790,8781690634858913095846),(1791,13423018105),(1793,1040449724778561682),(1795,105014636109986),(1797,117661167468602),(1798,846777896626626708),(1803,1135033564565127261),(1804,14362566807),(1805,105565935427742),(1806,842270998262964375),(1807,14647012060140618694660),(1808,999917328870367384),(1809,108205723800969948540190778),(1810,15385080012813586153514),(1812,3800470677031989239849),(1813,441400596600676377),(1814,1697989016350572638),(1816,1099005316765728931),(1817,1085488469965807769),(1818,1612350796187099177),(1819,131951596871792),(1822,170981239611433),(1823,131955757547603),(1824,109964048392256),(1826,1080994218401947820),(1827,1080966173539754042),(1828,13872915419314231648342),(1831,114856439230457069416792156),(1832,970579147049783329211019296774),(1833,126456722931775),(1835,1441187618913452049),(1837,122060555935897),(1838,206721072169081),(1839,16644751512),(1840,138554573144173),(1843,8191322758108666937497),(1845,136352327729215),(1848,128656283213930),(1849,138552827412601),(1850,1135043461647220856),(1851,1711499815500619836),(1855,6863017545722722705544),(1857,7121289991998519263407),(1863,13209003792540433186940),(1865,837761897788293177),(1866,58830784872510),(1867,138550948364351),(1868,25569247291),(1870,581900130373797246123438792862),(1873,13893099706),(1874,128657222738026),(1875,108205945161900482590728256),(1876,1071985918628880557),(1880,206719461556345),(1881,9003029039697641357499),(1883,8707921672961711890605),(1885,1720507014755860574),(1886,869282699281612936),(1887,72544257098552912828285130),(1888,70428452388231532109947030),(1889,71939794188743397875146910),(1890,8781713157804248031390),(1891,1035933479894564927),(1892,106663500800151),(1893,117660630065216),(1894,13577366650333441122352),(1895,96717496956335008839499805),(1896,122602123837499),(1897,120960977658058),(1899,117660227412026),(1900,15906439365),(1901,69521425950597087592202390),(1902,563010432735387707),(1904,72544035543911511116972092),(1905,62129319714857),(1914,520010941697286677950813439790964336017412),(1915,1720507014755909726),(1917,1040444774828761246),(1918,69823805015482679592026274),(1919,508966138702184496),(1921,128655746220095),(1922,1058458075168858268),(1923,1720507014756221022),(1926,72544183289037725239066694),(1927,1720503713401749598),(1928,105564391546937),(1930,1720507014756220990),(1931,7933045816481526595737),(1935,131955757875312),(1936,122610244935854),(1938,1720507014487474270),(1940,11437846119086717026326),(1941,869298093988061337),(1945,115464221982172324964007967),(1947,4169450608248899756111),(1948,131955757621360),(1951,1720507011534028910),(1952,756688308402659385),(1953,109963646017594),(1954,132505178308764),(1956,1085489569477435545),(1957,10920936393187220856840),(1959,1333122118308929553),(1964,25233924137),(1965,138548666663033),(1968,231455318351913),(1969,210564597424169),(1970,72846451605904883659006127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18aa109cefd0019 0x307c5d28b611be2 0x81410586d30426 0x209c41289e5139e) (w 0xb54009857f0dd2 0x274103819d014a 0x2e0c28b8181002a 0x17fc72f80f70a36)) (q (w 0x1122052c0e103fa 0x244a102ca810b3e 0x1e444aa8ba310a2 0x335c55f883b0cda) (w 0x25644ae86430ac6 0x6dc1c083348417 0x81410586e50e12 0x24041898595001a))) (q (q (w 0x31405288ed128e 0x67416a80130afe 0x60400a809d040e 0x3dc72f85170a36) (w 0x3840fe85ff0086 0x145c0c0858f01b6 0x27672f80f70a36 0x6f431a85b7156d)) (q (w 0x1a545c0895912aa 0xaa469e85f70cd2 0x15fc2ca8597001a 0x13cc03986dd0db2) (w 0x205c58140a589ea 0xe045b487051bce 0x132c4b18448833b 0x13cc32185630e56)))) (q (q (q (w 0x37aa0dbc4f1128e 0x126c51d870b02e6 0x2e020fec40b1502 0x37c4006866304c6) (w 0x5e44f8819e840b 0x81440789cf02fe 0x12ec0038b3f0d5e 0x7f422484cb09b6)) (q (w 0x25740ce89230546 0x1cc36c8669036e 0x25640528a0d09e6 0x17dc2ff89010086) (w 0x6de36a86dd09ea 0x1e3c4ae89e519e9 0x244c19a8ba3033a 0x36c70e81fb0626))) (q (q (w 0x6dc2f981b5035e 0x17dc2ff89591202 0x1cc36e86d50db2 0x251c47684f509e6) (w 0x29450680c509e2 0x17bc0ef8042814b 0x1b6405281b79a8e 0x29627a84f300e6)) (q (w 0x273c31986a71e7d 0x20b44128a43102a 0x2e0c19a86e919ce 0x313c3218f5a83fb) (w 0x1ba441289cf1e7e 0x112426581fd033a 0x28ec678840b08e2 0x5fc0bc869b1706))))) (q (q (q (q (w 0x38403d807902e6 0x36c334804300e6 0x13c436e86d50be6 0x1cc0db85f70bfe) (w 0x29436c84f309ea 0x2a472f80f701c2 0x19b447441fd813a 0x39846278531040b)) (q (w 0x11c422486310996 0xcd451d819d0816 0x2e0c0fd807b02e6 0x6d40d785e501b6) (w 0x1b7436a80a903fa 0x38dc2ff804309e2 0x13d403981b70bee 0x27405286d909e6))) (q (q (w 0x2a672f80f701c2 0x34f43348b831435 0x1474535857f0b2e 0x1b640db85ff0152) (w 0x29427a84f300e6 0x397c07b80e1013a 0x2965658516813b 0x17b2054c5c10856)) (q (w 0x3de2e181e31702 0x25744918edd1225 0xb0403c8526833b 0x7f611d8bf6836f) (w 0xd3c1b6814d00c9 0xd340bd83b0840f 0x7b4495417b86a6 0x26ba105c92f1266)))) (q (q (q (w 0x18d477f89ab152a 0x1c8c3c187bf08b6 0x14f460d809b0956 0x1eb44008815186a) (w 0x1c3c0d488451092 0x19cc51786d11bc6 0x8c56284e91452 0x6a62da83fd0806)) (q (w 0x1ca109c1830019 0xbba125c4f509e6 0xdac1928d2f07d2 0xaa637182d11656) (w 0x1462160c07b0761 0xd3c160800d0306 0x17140398445013e 0x8ec179824b0dbe))) (q (q (w 0x1b8c168817b1a5e 0x34c45d242a98552 0x11c45c642c185a2 0x8f42e280df00c6) (w 0x2fcc36f851b039a 0x11c206fc07d05a2 0x13c431586310922 0x37c11ec6d909e6)) (q (w 0x312416082f305de 0x8e45d2834d0522 0xaa437182d100fa 0xaa63498b5e81bf) (w 0xb0631584c10c5d 0x314c5c742db8db2 0xb441a942df858e 0xdb603d887085d3)))))) (q (q (q (q (q (w 0x20ec5fa8d010d39 0x16ec0ed438b8f4e 0x36c435343c38b6a 0x1a3400643e98cea) (w 0xb6403943f18d16 0x102610f862c85b3 0xf4c1ec8283057d 0xb4c16a80728853)) (q (w 0x10f63ae853c885f 0x10d2235cb850495 0x12c610889831972 0x284a25cca930bd5) (w 0x33ac47e44c18cda 0x360a261c8ff11e2 0x36436243838706 0xe0e1c18b0281b3))) (q (q (w 0x81a27ac1ed11f5 0x23f2103c49d1972 0x22450a44ff8c76 0x98c5a086648a4f) (w 0x2abc4094575893a 0x27c0a487d68b3f 0xb441bb84b306a6 0x17ac0dc81e4813f)) (q (w 0x2bc03941b98be2 0x246c1c9890a815f 0x178e1f886c48b47 0x24a22f2c4e911f1) (w 0x13a44a045ef89d2 0x187e1c782de8be3 0x12e2310c57913ad 0x26fa16ac2d51c06)))) (q (q (q (w 0x8dc11e465783be 0x14bc10546758496 0x1a76148800c8d1b 0x23723aec52f11d5) (w 0x99438347d792f2 0x340c37084910cc6 0x125c0bb44919a4e 0x38c46e08065086a)) (q (w 0x24424880f915d6 0x1512061c0c30dc2 0x2bac061807309ee 0x124404880f90dc2) (w 0x18458387de8187 0x30e5b48d030186 0x24ec4758e3f1b15 0x2c2443644919222))) (q (q (w 0x211c42287ed0f32 0x3b4c3ea84911d76 0x16cc1d7857f06ae 0x12f44d0855b020e) (w 0x1c1c1328e4502fa 0x2e2465f84f90e06 0x30c00a86e101f2 0x2445cd8d030122)) (q (w 0x261447a40c38dc2 0x15c43f780c282fb 0xb5616982d48187 0x3546f043af8db6) (w 0xc1c3f08a2a81ab 0xb241658791158a 0x16d402d8ccf108e 0x12f6590824a8923))))) (q (q (q (q (w 0x2cfa141c2831bbd 0x192053c381014e 0xf4c1e8815104be 0x14042e64151893a) (w 0x29ca27bc6cb0df2 0xb6227cc00d0d26 0x47c03942d985ae 0xe8414c89ee823f)) (q (w 0x13e621984f88533 0xf4a280c7ef1e3d 0x241a141c3d90506 0xc4c47945458aee) (w 0x23aa2bbc88b11be 0x51c0fe47038fde 0x158c47c4147829e 0x36e00980da829f))) (q (q (w 0x4b2098c0130261 0x4c09747d58026 0x5600a812c8027 0x1ca051c0a300e5) (w 0x4a403940ad815a 0x2f605e80728253 0x1ca05dc0bb00e5 0x47403941238246)) (q (w 0x2a627980a880e7 0x2c6a08ec12304a5 0x16d41f4412d89e6 0x74618681d0825f) (w 0x33920c0c1811be1 0x170c22242538bc2 0x1dd40ed43e98b82 0x1f8637289148bc3)))) (q (q (q (w 0x1c42407c5231225 0x21c633d886d8736 0x3bd2445c39d15a1 0x35c5064897951a) (w 0x3d40a948b58b2e 0xb6c23084b70892 0x17fc57481b51522 0x1acc2f98dcb0cea)) (q (w 0x1b741258df116fe 0x10944b78d5b141a 0x208a07ac5bf116a 0x1e343898305074e) (w 0x209c41283db139e 0x1ba406284a10cf2 0x3a4c0e7851b1436 0x1a545bf85f30cea))) (q (q (w 0x85c00685ff04d2 0x16fc07a857f0b2a 0x109442d88bb111a 0x54e29888dd116a) (w 0x17045458a2d1221 0x2dfc2a584a11d26 0x34c48243db884a 0x19a450d8d0b1d26)) (q (w 0x2a2c48843db87b6 0xf6c48785bf02a6 0x1654006857f0a26 0x54e29888dd116a) (w 0x17fc3348e931435 0x1b64125821716fe 0x16540068153179e 0x237445a84250afe))))))) (q (q (q (q (q (q (w 0x16dc3f541538a62 0x6f44888e930c6a 0x78c5c08691137e 0x24120f1c42516fe) (w 0xf6e3368d0b0272 0xf6c4888b2d17b1 0x243c0f187a109aa 0x332407a86dd0496)) (q (w 0x237445a815312de 0x1a741ea40f58a62 0x18240cc84c7177e 0x194432e8a15150a) (w 0x13843028b0f0d92 0xa3c22641538576 0x27f402185fb084a 0xa3e6ab8cd683c7))) (q (q (w 0xf6e32381c31791 0x144e25a82710e85 0x242232ec6e510b1 0x3b8c48846918a4a) (w 0x27f4507890511e2 0x14bc48386e3143a 0x1a763f788dd121a 0x1094278858f0a2d)) (q (w 0x1e862c489f68d67 0x243c48585bf162d 0x24542178c1d0ac6 0x24443718af90152) (w 0x1a7465f88f112fa 0x84460e890e9047 0x23c4482897d1222 0x2c5a475c69d197e)))) (q (q (q (w 0x145c2158253085e 0x242c278858f0e2e 0x208c47589150ac6 0x241c371855f0802) (w 0x287434e8e0b120a 0x242c359869084a7 0x2be446e89150ac6 0x1b8c12985fb04ba)) (q (w 0xd5c1de42538d3a 0xe5c0c483be9047 0x24ce4be869c91d7 0x1a745708a4d0fad) (w 0x1a4652688dd0d22 0x323409e852f03a1 0x273c3988c9519da 0x1b346bb8791102a))) (q (q (w 0x20ec41e8835107e 0x223456b8cd91aae 0x241c20082531176 0x2414151830d0bf6) (w 0x1a7434885fd11e2 0x28741e289331222 0x14bc2908caa83a3 0x1b342828c951e52)) (q (w 0x94c45d888d0d96 0x67c3d387910fa2 0xee43d189cf13f2 0x1f8448a898306ae) (w 0x100460e890f03a2 0x244415185fb120e 0x17f4478830d1266 0xf14482869d0d22))))) (q (q (q (q (w 0x18cc21a4253943a 0x1e9c3f682530b9a 0x1f844c183570772 0x307448781d1122a) (w 0x17ec4838401078a 0x287448282a3061a 0x1a7434885fd11e2 0x203c0e8c9331222)) (q (w 0x34c46e42539212 0x74448983171d26 0x94c2128ad4886b 0xc4421a89048bfb) (w 0x2c6221ac1d11226 0x1be437d824f0ada 0xaec71146919366 0x18cc35f86c90cd2))) (q (q (w 0x279454689970d22 0x1384413882d142e 0x1b9448a8e470dd2 0x244c2da83b5086a) (w 0x1a462fe890d03a2 0x174234ec19b13e5 0x341c5468c6f0872 0xb2c3728915109e)) (q (w 0x28e479481d503ae 0x304c28c840f018a 0x273c3c688ad0afe 0x209c4128a1713ca) (w 0x24141e285b517f2 0x22ec44684350d22 0x1b540e8891310b6 0x17f612985fd121a)))) (q (q (q (w 0x94a348c5871a39 0x114c29e857f1826 0x28e4334840f0c52 0x244c21a81d500ae) (w 0x20b44cb87ad0da6 0x243c31985b509d2 0x355c30288f11536 0x24544f285630df2)) (q (w 0x6c48588270dca 0x17f60e885fd0bae 0x244c2fe84350dd1 0x3d4129443583a2) (w 0x10d448681d11226 0x2c344408bd081eb 0x3d0a21ac6890da6 0x3d60e8891301ea))) (q (q (w 0x17f651a86831959 0x1b2e2fb84d70d7d 0xf440cc82b900c9 0x23a23ebc37d07a6) (w 0x13fc18987e18c76 0x240c18988ee901f 0x1fbc2a8480f901e 0x203e40783151267)) (q (w 0x18ec49649639206 0x269631d893892f3 0x193c46788971295 0x203c27f49af8c76) (w 0x193c3a244ff92c6 0x10b401b480f8c76 0x258412540378856 0x35410b49618db2)))))) (q (q (q (q (q (w 0x258428d851701ae 0x258e4b0851a81ab 0x2cb400682b30d81 0x252a046cb2d011a) (w 0x135c22749bf8c76 0x269629189a493df 0x324f8c52f0fc1 0x39c24f9c5950b2e)) (q (w 0x27de31d88a50bee 0xe9438886811ce1 0x116c4518bd6945b 0x14fc1f184af0c2a) (w 0x15a44de81370a82 0x27dc04645418092 0x2bba30ac8a50c66 0x4641a8823f0b86))) (q (q (w 0xe341cf84431b7a 0x20944e78a2d1016 0x19445188cf0dd2 0x138426f82b90c76) (w 0x332c35f86c109fe 0x175c45286a10c66 0x56c03c89f70dea 0x137c5a3423f8c2a)) (q (w 0x15fc2d781930d72 0x273c4b8870f0886 0x64c4528669104a 0x110c27f86e88887) (w 0x8fe37a8615047e 0xaec36484e10991 0x22944fb8633047e 0x110e6648bd8847f)))) (q (q (q (w 0x22942968979134a 0x19a45038a4f0afe 0x185611f88b10e22 0x1852153c2a7077d) (w 0x8fe11f8a07140a 0x8fc2a8897d1149 0x3e40e8423f8dea 0x22947a484c88c2b)) (q (w 0x1b262c789a48d73 0x2c3c40784ff0a81 0x14f43348167095e 0x1c3c3898a23186a) (w 0x229437a89cf0f3a 0x12be27485630c9a 0xd5c18589dd09fd 0x20d44128c810dd2))) (q (q (w 0x1b2434b84c9095e 0x15fc0cd88a50dea 0x8fc4df44af8d72 0x15062708d848993) (w 0x13246f18a65135d 0x1f8235cc23f15ee 0x1502257c4af0a62 0xbf43d745418576)) (q (w 0x1afc5c5869e8d93 0x18042708a6f18ca 0x1f84021852f12f2 0x154411f88a50c66) (w 0x24ca34fc6f5095e 0x1a7a3f0c6f5095e 0x154445287e11662 0x5da34fc6f5095e))))) (q (q (q (q (w 0x1f8603084df0932 0x1bf2499c7ef13e1 0xe7479949a599aa 0x24cc2968550935f) (w 0xc4450349338dea 0x29b400c49bf8d3e 0x40c05e8191038e 0x108402082670202)) (q (w 0x26fc3744019883a 0x99e34f88b08203 0x203c3c3802b054d 0x58c683824d0e72) (w 0x299432688a50d42 0x273c67c882f0e62 0x1a7c5038101104a 0x2bdc2fe82670992))) (q (q (w 0x273c4168997047e 0x7ac2648101104a 0x3404503424d937e 0x40441389e50d3e) (w 0xefc33480b884cf 0x1ae41ce802b0e22 0x93427f82670bfa 0x8fc57b86330dea)) (q (w 0x209c34f8a070992 0x20944e7882d132e 0x1384080882f0e62 0x2e64998979114a) (w 0x1a5c348874f0d71 0x273c05c801b0bfa 0x20b441289e5132e 0x2bdc37a8101104e)))) (q (q (q (w 0x281c37384c9047e 0x1b8c507401b8d3e 0x24cc4bc88a50173 0x6e37a801b0aa2) (w 0x32080c1d50c3d 0x1b8c258424d8326 0xa9e6da843084cf 0x16ba258c6771ca1)) (q (w 0x19ac60044c9830e 0x158c66c44ff9272 0x19ae66180de8c3f 0x19de4ad8ca112ad) (w 0x1b0a34fc9991311 0x972156c2ad1aea 0x161450d425d8dc6 0x326c61c46b98cf2))) (q (q (w 0xbb23a7c6910e86 0xa0e37283810506 0x11bc215807101d9 0x16fc58b842f05aa) (w 0x100445440718dc6 0x146c2cb8db481db 0x254216ac4f30a2e 0x17ec1a4478792ca)) (q (w 0x203e297892c8bf7 0x17ec40787ef11d1 0x24bc2978702901f 0x203c33685fb114b) (w 0x51606481448bf7 0x203e4a2866d1285 0x25a2458c5fb15f1 0xa8c3d3838b11d6)))))))) (q (q (q (q (q (q (q (w 0x78c49c49338632 0x35dc2978581125a 0x3e4324856b101e 0x2eec5fa81d10e8a) (w 0xc6415188eb1a6a 0x22c44ab82051e06 0x270c5e2867b0cf2 0x78e2fd83490cda)) (q (w 0x31c4a18ba30c29 0x192c3a246158b0e 0x34041e58f0f0c2a 0x1e943d189e5139e) (w 0x3c0c499879103c6 0x21cc45186790cf6 0xc644588957119e 0x19b44e18bc5040a))) (q (q (w 0x32fc47e41e38bf6 0x78e336834903c6 0x78e0f185fb1499 0x24ec570852f1559) (w 0x78c38183490a4a 0x17b42168efa83c7 0x81636c824b0bd6 0x102a2f5c0bd015d)) (q (w 0x3c22883e70fc2 0x293427086010086 0xa342f6400f8c02 0xa361a6888302f6) (w 0x95e2b1858104ad 0x18aa2fdc281079d 0x294c66b42ad855a 0x30840d488468c2b)))) (q (q (q (w 0x141404a87208353 0xff422d47a599b2 0x25a43d887a508f6 0x1c4c511867902ce) (w 0x273c41d87d10e1e 0x14fc32186f9106a 0x295c41a879d02cf 0x190c70b86f888f7)) (q (w 0x17c43d247e183da 0x133c20184791ba2 0x19ec3a189690f8a 0x20543ce8ac315e2) (w 0x20ec41e88350fa2 0x161c2c286430fc2 0x250443788cb113e 0x29dc0f68e1711f6))) (q (q (w 0x28745198091086e 0x62c1b289a48f4b 0x193454b8c148317 0x1a141cd87f8901f) (w 0x14540c541d383a6 0x203c0e987430e6e 0xc642c385850ac6 0x256c4a683410b6a)) (q (w 0x234447f8703128a 0x2443d288a710ee 0x2532381ca1d1466 0xd5c77046238c46) (w 0x188c0f1850101be 0x256c2b18d6503a2 0x28cc04887ef128a 0x190c23d87e08c47))))) (q (q (q (q (w 0x250443788cb113e 0x1e1c33985f11c2e 0x42461a447b8cda 0x1f1c3a187390aca) (w 0x191c25284cf0f8a 0x2b0c0e986af0c8a 0x25244a888090546 0x21fc45788d91206)) (q (w 0x27943d688150fc2 0x211c4228849158a 0x1c0c311847b0e1e 0x287421b80911466) (w 0x11ec3718b9a88f7 0x12964348ad688f7 0x2fb430e8671044d 0x1cec3c2872307be))) (q (q (w 0x206a2f8c5b70e7e 0x1c0e2dd8623859a 0x264a3c3c9cb0d61 0xd744de47a5824e) (w 0x1fe62af89e28fc3 0x15f2404ca030a09 0x37da434c06300be 0x66c64283d71972)) (q (w 0x15a44de48738566 0x22ac43d896a9147 0x12ee25d85ac915f 0x1be41b2864d0e7d) (w 0x159c39f48b18dfa 0xd4a458c8b10ad2 0x1b6c31384671b7a 0x189e2e285c70252)))) (q (q (q (w 0x11bc02c8eb71531 0x215400640598b8a 0x3212313c46d0c4e 0x16942f148558646) (w 0x26e445e45a58326 0x23ae04183570702 0x2f3c45a8e9d0495 0x27429680f11182)) (q (w 0x148c46286e70b7e 0xbb429188c50552 0x2040fb81cf0b7e 0x24ce5e681bd010a) (w 0x6ec46088b5046d 0x261c125852d03f6 0x16fc29188c50552 0x7dc0e7893305c6))) (q (q (w 0x2f340de80850102 0x145c0c0851a8377 0x23140c0c42b0be6 0x6ec36e842f0a46) (w 0x2040fb81cf0b7e 0x16fc0c041bb810a 0x60636e842f196a 0xb8e3748a011cad)) (q (w 0xb8c45e83230139 0x60417982f106ae 0x73c0de81bb0dce 0x21404081f7179a) (w 0x606374882d0ef6 0x20643988399077d 0x190c50e88bd0d62 0x17d4468826711b2)))))) (q (q (q (q (q (w 0x20c043818111aa 0x6ee5128181810a 0x6040dd831511a9 0x6ee29688c08303) (w 0xb8e0c086e311aa 0x1ac44098a091eb1 0xb8c2fb88d10c86 0x2354042808711b2)) (q (w 0x60437281810dc6 0x1b5c4c984348303 0x1945aa8709029a 0x122c15e800d13ae) (w 0x1afc440827f096e 0x194431586290d82 0x2c32171c5bf0d12 0x20b43bd81f7039e))) (q (q (w 0x6040f582e2886b 0x306c4ed81f685c7 0x18cc4758b3e8ca3 0x205439886b11836) (w 0xc54374882d105e 0xb8c4688085010e 0x1de440a865085c7 0x21404087a70f52)) (q (w 0x2352328c1810b7e 0x2f32171c2e304ce 0x2322360c6e9138e 0x1e1c37448819902) (w 0x23ae1cc81628f0f 0x25f446888bd0ca2 0x1946371818118ee 0x2040c084351a29)))) (q (q (q (w 0x22f432888d50636 0x30ac4684435810a 0x34544168815086a 0xb8c46c8085010e) (w 0xb8e32888d5117a 0x22d410b8df10a39 0x148c4628425144e 0x6ec46a85bf013a)) (q (w 0x60417189c311aa 0xb8e00d89e28303 0x60435988c90ac6 0x14b44608523118a) (w 0xefc62588bc886b 0x1ebc16382fd1176 0x20c35988c909d2 0x230429188c5010a))) (q (q (w 0x1cc40fb809d0a5a 0x209c416882f0ef6 0x236437285b70dd2 0x1d140428081086a) (w 0x1a402480670302 0x1b9c025806b009a 0x52c35742fd862a 0x1bb446088d103c6)) (q (w 0x214043832b1062 0x1a402480670e8a 0x1b8c025806b009a 0x52e0c082fd11aa) (w 0x21c21ac6350d59 0x1d1435081e3010a 0x134034804900ce 0x2342328c04b00d6))))) (q (q (q (q (w 0xbfc0fb46ad92fa 0x22f418c80eb02c6 0x1d5404280810106 0x206439888130ef2) (w 0x6044be88d10ca2 0x2c40a588b3143a 0x2342075c2fd11aa 0x1ea440a897d0ca2)) (q (w 0xc941ab88bd1cae 0x3ac17882f30616 0x60417e88d50dc6 0x18d42cf86aa81d7) (w 0x31dc2fa88d103c6 0x3ac0de8085010e 0x19c0c087450b6e 0x1ac02680690092))) (q (q (w 0x78c21a414b8096 0x337446c8d0311a2 0x1ddc3bc8a171026 0x1d140428087179a) (w 0x134034804900ce 0x6f40a5804b00d6 0x52e371818101d6 0x3ac0de83150d81)) (q (w 0x2352075c14b11aa 0xc3445e8315143a 0x231421582d48297 0x10bc4098791154e) (w 0x3ac16888bb1166 0x287445e86350d56 0x21404386a103c6 0x12403381810e8a)))) (q (q (q (w 0x12c035804d00d2 0x1e9a178c09d0d5a 0xbf61c783bf1ec2 0x234217fc6d70a4d) (w 0x2cfc31982ff0f0e 0xbfe04280870702 0xb8c2db8c870b99 0x1ba44138a170c76)) (q (w 0x1a402480670e8a 0xb14025806b009a 0xb8e0c080eb0296 0x7ac17182ff11b1) (w 0xb8e17880eb0296 0x20c17182fd1179 0xb4445d814b010a 0x2b8c1df42e381d6))) (q (q (w 0x214041838f1836 0xbf650e88bc8107 0x1bb446881e30106 0xbc417188d50656) (w 0x3ac0c082d11176 0x3d3c5d740838296 0x1ac024804d0106 0x1de403380690096)) (q (w 0xbf418688eb0f4e 0x20b43bd8f4a81d7 0x2ebc04280810dd2 0x1ac024804d0106) (w 0x235403380690096 0x3ac46a831501d6 0x20e6268c1a8103 0x3162075c5311165))))))) (q (q (q (q (q (q (w 0x34c459414b8706 0x6ec04088b7062e 0x60418888bc8303 0x157c24e80d88303) (w 0x1ce039806481b3 0xb8e5fc8a0102c5 0xb8a178c32d1a89 0x196c4eb42e38302)) (q (w 0x1aba0a9c54102a6 0xaec17842fd8ce6 0x20445b80eb05e3 0x20b440a82fc81d7) (w 0x21c07588d10dd2 0xb8a075c181010a 0x3ae07588bd0732 0x14ac45981910b61))) (q (q (w 0x377412f88c5150a 0x17fc58686c70d7e 0x22dc07588cb09c2 0x27640b142fd8102) (w 0x23120b1c1810732 0x22cc29585af0b2e 0x58c45e82f10326 0x22dc27082fd0cd2)) (q (w 0x377465a41638102 0x3ac4658163165a 0x376a0b1c081116e 0x1ba43a2882d0c6a) (w 0x21c02585ed0b7e 0x1a4033804d0092 0x17fc0c0808500d6 0x20445b80eb1196)))) (q (q (q (w 0x19a40c0808281d7 0x20e0b188d101d6 0x6ea075c18111d5 0x136400640838106) (w 0x3ac32e88bc82c7 0x18d432188cf11b2 0x205404280870d62 0x1ba44178731105a)) (q (w 0x2d1c0b140858302 0xd1403281990d8e 0x1a242df808303c2 0x22dc2fc82bb1616) (w 0x34e445d40878102 0x73c0c080870377 0x3ac45e40878106 0x1cc4412878d010e))) (q (q (w 0x23440c086e9105e 0xe3458f4087810a 0x395c17188bb06ae 0x1cc4412878d15f6) (w 0x21c13786e9105e 0xb8e0c08083039e 0xb1431984f70f5d 0x279450b834d147e)) (q (w 0x16d413786e9104e 0x21c5d789cd0cd2 0x1240c08083039e 0x134033806900d6) (w 0x189c44042f18096 0xd5c6de86530c5a 0x1ba441389e505e2 0x22f4137808511a2))))) (q (q (q (q (w 0x2e140f4807905c6 0x21c5d789cd0cd2 0x1240c08083039e 0x134033806900d6) (w 0xdc45aa42f18096 0xbf417888d885fb 0x23445c281e91aa2 0x2ebc4e68669010a)) (q (w 0x60404181cf010e 0x19c034806b0092 0xb8c45e804b009a 0xba40a48a7c83d3) (w 0x7a46e78b7d06de 0x2144688081116e 0x2ebc4e6866904de 0x60404181cf010e))) (q (q (w 0x19c034806b0092 0xb8c45e804b009a 0x1e3404181cf0376 0x21e0c086e9104a) (w 0x20c0e781810375 0x1b1c0c981628377 0x20c0f082bb07aa 0xd5c04088b70bf2)) (q (w 0x4ac46441639546 0x4742bf84530a6e 0x1a3c596870f134e 0x279454d81630cd2) (w 0x23440dd89cf1002 0x209c412878d010a 0x20bc39880eb117a 0x2aa446581df03c2)))) (q (q (q (w 0x20b44cb80870e8a 0x1a403580490dd2 0x604025804d00ce 0x20c04088b7039e) (w 0x47405388d8823b 0x20bc39880eb117a 0x21c3a28aa91196 0x124374882d132e)) (q (w 0x134033806900d6 0x20c0e781810096 0x147a08ec081116e 0x22ca05fc24b017e) (w 0x2fc46280cb10aa 0x1c4c062857f06d6 0x273c08e838d060e 0xaec412878d0376))) (q (q (w 0x20bc39880eb117a 0x77c0f0808511a2 0x21c3a28aa91196 0x124374882d132e) (w 0x134033806900d6 0x22dc0e781810096 0x2352041c0830102 0x20445b8083197e)) (q (w 0x23440f688d8810b 0x1bcc37786030dc2 0x2145d78081116e 0x12c0358049009a) (w 0x20c46a806700d2 0x235404088b70652 0x17a40db40498106 0x13668189448097)))))) (q (q (q (q (q (w 0x19e0da828703c9 0x192034c07902f5 0x8cc091811908ca 0x385c727406b8476) (w 0x3204485408192a2 0xf8444d4083922a 0x116a042c67d1d2a 0x21e1ef87b10c76)) (q (w 0x1ba205fc2c91c3d 0xc401986730bbe 0xc40198a388197 0xc401984dc81d7) (w 0x46629888848067 0x225208ec5971cb5 0xdac538412b8a5a 0xc4418a88911112))) (q (q (w 0xc2444686e90616 0xbc0198793105a 0xc5c07540338062 0x4aa019c033110a) (w 0x2244444888501a6 0x32c1888315062e 0xce4558033114e 0x74459583991121)) (q (w 0xc1c0fa82c7037a 0xb40178313060a 0x22143ca877d0062 0x1ff444480330fde) (w 0xcc3718d291bc6 0x14bc44a40338b6a 0x2214019889f15c2 0x148444c40cb8fde)))) (q (q (q (w 0x97444240eb8196 0x227c07588950a4a 0x32e06588990066 0x3ae2ff842501a9) (w 0x10942ff896112dd 0x27419180248257 0xe341cc889106d6 0xbc1848307111a)) (q (w 0x1e340658033113e 0x1dec0fb8295104a 0x1ba40168031105a 0x22ac18a80cb1156) (w 0x3ac4cf40258196 0xcc44f852d112a 0x9444480cb1156 0x9606588ab0232))) (q (q (w 0x2682016c5950e2d 0xacc790402f87d2 0xc642a84e10272 0x34c191814b0505) (w 0x21cc4f940338336 0x23c2065c4e10272 0xd5c1b58c811d32 0x23e443484290233)) (q (w 0x52e481857f0b1e 0xcf4334840911f9 0x2a3c4e787971822 0x23c441a82c7073e) (w 0xdac65c8c81091e 0x58e2af835706fa 0xbb417781af0145 0x356c4b785f3025a))))) (q (q (q (q (w 0x19cc2d988fb084a 0xb1c4b8881b0cd2 0x83466940a3939e 0x22d46ad8a0d103e) (w 0x19cc33688fb11fa 0xc8c06588ff0066 0x198447e418181a6 0xa1413f8ecd035f)) (q (w 0xe341e78295057e 0x23fc0cd81810e22 0xcc48183230196 0x223c0e641b581a6) (w 0x6de36986d905da 0xafc142827f035d 0xe344f283cf15b2 0x6040da87111022))) (q (q (w 0x273c0518e93036e 0x17940cd814b0abe 0x23fc47c816310d2 0xc8c29188f70196) (w 0x28e06980331206 0x28c41a88410df1 0x148c47b80cb0abe 0x34c01989030646)) (q (w 0x52e35984f48147 0x23fc01989030146 0xc8c29188f70196 0xdf43fa40a381a6) (w 0x2d742ca84db001a 0x66c19185ab023a 0x18cc229862c823b 0x2b6437c853d11fa)))) (q (q (q (w 0x1c4c42289e50f5a 0x58e1c682910512 0x23c4229843d1141 0x3a4a0c0ca3f0c5a) (w 0x22845ea85bf1a0a 0x20d433989cf11f6 0x6043198cd7157e 0x60600681630cea)) (q (w 0x9fc0c0833111f9 0xf3c14a8281050a 0x165400681630646 0x17940a7857f0b2e) (w 0x23fc29188f711f2 0x240c0cd80a318b2 0x15fc08c80d30066 0x34c47c80331206))) (q (q (w 0x28346f886748233 0x19b447e88b512de 0x21040f6872b11f6 0x132c26a88ff1206) (w 0x240c0a781190b52 0x66c0518c590066 0x52c069852311ee 0x240c0518c5911fe)) (q (w 0x148c47b819b0066 0x21a472d403381a6 0x97c0068b3f0306 0xc8c1ec83d30556) (w 0x1941be84d50336 0x136c36b80d30112 0x19a475488fc8147 0x2ae44208a130982))))))))) (q (q (q (q (q (q (q (q (w 0x23fc04480650146 0x132c26d84e106fa 0xb44478842f0dae 0x1acc61840a381a6) (w 0x240c47f81ed11f6 0x1b5c0698ab90062 0x343447b4031885e 0x10a208cc57f0b02)) (q (w 0xc8c5ae814b90d2 0x16720a7c0d30336 0xf4c0658ea30306 0x58e0cd8c590272) (w 0x6061ec825f0851 0x58c0a781af8e0a 0xb4436b83230062 0xc606980a30336))) (q (q (w 0x20d44e781191141 0x28e16888f11902 0x28c47c856f08c5 0xb7448180ff1aaa) (w 0xd5c1be837f0702 0x34c191819b0062 0xcc21782d10dba 0x66c68181ae8063)) (q (w 0xc618a80308067 0x273c3ce8abd02cd 0x190c52b86f9106a 0x124012856309d2) (w 0x136c2b785a88147 0x53e3728ab88233 0x1b9406983230065 0x21cc62c40338702)))) (q (q (q (w 0xf3a0b3c19b09c2 0x6be1d48b1f04fe 0x355c37d41b59dae 0x22840da835706d6) (w 0x209c41289e5139e 0x66c2bf80310dd2 0x16442c9800d02ce 0x197473941b58646)) (q (w 0x340b381b50156 0xc8c37385910b26 0xd0c09b81168157 0x6ac1208617067a) (w 0x1d643c2881b00ca 0x1cf4037850d0182 0x3144fc885d01fe 0xe7c4b88c95022f))) (q (q (w 0x3b5c1638ba31a72 0x273c41387990a6a 0x9a437488250f1a 0x94191837d035e) (w 0xc40cd81190092 0x45c4b841af8156 0x2e8c647839f1a72 0x1e6429a8323058e)) (q (w 0x124012878d139e 0x1ba441288271dae 0x45c16887a4822f 0x15720dac37d02b6) (w 0x2d8c02c860f0252 0x1be431984af08da 0x16654c855f001a 0x3fc6978e1906a5))))) (q (q (q (q (w 0x39ca0dbc2d105d6 0x1ba441389e500b2 0x6d400684d50b52 0xc408c837d029e) (w 0x1660cd80ab035e 0x2c140a7caf51929 0x273c3c68059022e 0x46401886e9104a)) (q (w 0xe8a02cc19b0156 0x33d449f40ab8a46 0x279429189351276 0x6da08bc6e9104e) (w 0x31640b1857d0182 0x34c191811709c2 0xdf402c819b0062 0x73427d888e822f))) (q (q (w 0x6be1b583231896 0x148c49b8bad1271 0x18a436981ae836b 0x3426386cb036a) (w 0x34c1b583d30756 0x127403180590062 0x16bc2bf8b5d091e 0xcc08b84db0336)) (q (w 0x39ca0b3c32302ce 0x59c0b18357137a 0x157c02c80310646 0xcc08b84db16ba) (w 0x1ba41b580aa82c7 0x34c19181630852 0x18c02c819b0062 0xe1a02cc033022e)))) (q (q (q (w 0x2ae1c084290302 0x11d208bc9a3079d 0x4a20b1c07d1d46 0xea45d28b1f046a) (w 0xdac20e8421001a 0x91c30b416785a2 0x1e143d78b090686 0x1d440378099012e)) (q (w 0x2e8c6478c95096a 0xb1c4b888a1073e 0x25e02480250f32 0x2664868b2711e1) (w 0x325425a80010ea1 0x25c4450839f012e 0x273c3c68099058e 0x943748827104a))) (q (q (w 0x111c20780998092 0x146c2e184a08303 0x6be5458425103a 0x6d605e84a101fd) (w 0x10bc04c87a502cd 0x38c2078425083a 0x164283803101a6 0x59e1d483508133)) (q (w 0x3fe0c780d701fd 0x38c24c860b0301 0x136c373850701a6 0x1ba20c0c03100b2) (w 0x6042d4857f1c5a 0x6060cd803109b6 0x34c191814b0239 0xdf408ec0330336)))))) (q (q (q (q (q (w 0x31620a5c0590302 0x472065c19b0196 0x164065814b06d6 0x26428b411d8646) (w 0x163c278811906fa 0x26602c819b023a 0x58c63f8df1022d 0x34bc68b83530be6)) (q (w 0xbb404481c90faa 0x356c5068cc90496 0x66c0698d0d0a2e 0x22d435983230196) (w 0x381c2fd4117884a 0x286c33485f316fe 0x47621286d30233 0x15fc1258a6916fd))) (q (q (w 0xbbc1f481188297 0x34c018819b023a 0x164212851b0646 0x2c942f941198132) (w 0x286c41286690f1a 0x46436d82c50dd2 0x340a5851b018a 0xc408b857f0b2a)) (q (w 0x16404c8425116a 0x1e3406e8082822f 0x209c41289e5139e 0x1b6c01740838dd2) (w 0x340a5851b0106 0xbe35984250b2a 0x209448a878d1745 0x3142af86e9137a)))) (q (q (q (w 0x136c0178a0d0b4e 0x45c1ab837d06d6 0xc8c019803101a6 0xbe02c8099116a) (w 0xc62ff85bf09f1 0x253a019c46b1a09 0x111a02cc9130562 0xb1c48940838c0a)) (q (w 0x248c71489008133 0x1af414941179226 0x16d408b894e8233 0x8fc4f14117929e) (w 0x52e1b58208823b 0x58e47d81ed11fd 0x1ce20c0c0490e6d 0x12439d41b78092))) (q (q (w 0x14e02480528377 0x1c9a0f2c0490e7d 0x12403741e98092 0x12439e406f804a) (w 0x12439441f5804a 0x943a141f7804a 0x1243a3420d8092 0x1244b4423f804a)) (q (w 0x9438d4247804a 0x97e012872284bb 0x1c92002c0250009 0x1243a8426f804a) (w 0x94390427f804a 0xa0e0248c628503 0x2182142c02510f9 0xda2143c0250092))))) (q (q (q (q (w 0x12427542898092 0x2e024800a8557 0xac601280491935 0xafe01280491739) (w 0xb1602480251015 0x176012804900b9 0xb7602480250e99 0xd9a171c02516dd)) (q (w 0x945d942f18092 0x940248c6085fb 0xc1602489a885ff 0x10e2192c02506b1) (w 0x12409a43298092 0x12423f4135804a 0x940248c6e8663 0x940248b1486b3))) (q (q (w 0x1240128b2886cf 0xe0e024838a86d3 0x20ca1c3c0490881 0x124248438b8092) (w 0x12401288968747 0x124012851287ab 0x9402484b087bf 0x94024874e8813)) (q (w 0x94024885c883b 0x12401285f08853 0x10e602488ae886b 0x2fa024c0491161) (w 0x74c1d14025804a 0x14a446f88e50732 0x2a943fb8a171462 0x16d40ea8577082a)))) (q (q (q (w 0xe8e1068180817f 0x10f630089d5001d 0x14fc29e88a10661 0xcc63ed883b108e) (w 0x1106320863f0301 0x2552223c0991035 0x6c37c446396ea 0x11d66618ba488d7)) (q (w 0x2d12231c1e308c5 0x2b1440085d90956 0x3cdc3878847108a 0xeea23fc5bd0ce6) (w 0x1ec41234491826a 0x12c62e087c0895f 0x18c20abc1571231 0x383225ac5bf0d26))) (q (q (w 0xb4c71844c1864e 0xe74064874085a7 0x6dc20d81090312 0x1f143e387b5041a) (w 0x1a9c1508479099e 0x205433986a904da 0x38d2064c3e10956 0xd7441541098d3e)) (q (w 0xf863dc823e84db 0x26221efc3df0301 0x35ec07e44798626 0x9ac5de44d58322) (w 0xb44648426b8422 0xfbc2138ebe89bb 0x109e6cd871087df 0x25240f68b651289))))))) (q (q (q (q (q (q (w 0x13ac65f894089d7 0x13ac3708d2889d7 0x13d633c824689d7 0x13e62758d6311f1) (w 0x6fc24480090869 0x27944008cdd0df2 0x20441b183650fda 0x30745618acf1026)) (q (w 0x25f44a281e30546 0x23e443584f91282 0x1a5c4a4833709d6 0x10d64a185b700ea) (w 0x10d621a8a1d1235 0x5243ea80150179 0x34bc17480691a62 0x52616882ef05da))) (q (q (w 0x10f44a080bf1251 0x24d427588f912fa 0x190c1518028817f 0xaf411c862c8053) (w 0x344406c848f0cd2 0x2d0426f894102ee 0x330c014894512fa 0x23e41ab837306ea)) (q (w 0xc2c03a89491236 0x10d450e84930656 0x24d215eca2109d6 0x239415e80df0a4a) (w 0x10d42758a210656 0xbbe3f788e4857b 0x103c4238a510a2d 0x404443879109ca)))) (q (q (q (w 0x250405f85b51312 0xa44a2897d0fde 0xb1c2d183571292 0x246c18682bd03a2) (w 0x250a05fc4eb11f2 0x2fc026898504ce 0x13ac47c891b0b46 0x19ec14c404d857a)) (q (w 0x13650e804c817f 0x250a080c52f1251 0x246c2d18983130a 0x13ac47c8a1d08f6) (w 0x1b8c350804d057a 0x402026c2ef0202 0x23942758a1d001e 0x3e02689450fde))) (q (q (w 0x242c3e3838b18f1 0x18f4337809f099e 0x9645618af1011e 0x2c0c319894304c6) (w 0x21ac3838b3f1306 0x66c055404d8dca 0x14b4494409f8646 0x86412d821a8157)) (q (w 0x5c40bc81028203 0x86621189ee82e3 0x175212cc1e50f11 0x18a214cc6e9133a) (w 0xaf66c98431098a 0x1782177c3111241 0x2bdc6ac426f84de 0x108e0fa876486eb))))) (q (q (q (q (w 0x63221ac7ef0c6d 0x48c1a744238846 0x10d44fe847a8247 0x13ae2ca8d4e887b) (w 0x2e621a80b90879 0x2bdc27785811725 0x31f406488da886b 0x3c340d38635130a)) (q (w 0x2472064c8151742 0x346c5da80c91d4e 0x1fb43c88ac51002 0x211c42288491096) (w 0xb1c08440c98e32 0x247c490891d11e6 0x14740628ba28213 0x1e445628a2f081e))) (q (q (w 0x23fa21ecadb108e 0x10f44a98bc31c7a 0x252a21ec3c50212 0x10f447d894d130a) (w 0x13fc064857f0212 0x7441e281e3086a 0x10dc681807504ce 0x2be43038091001e)) (q (w 0x1b845cd86ef0616 0x3263f780b91126 0x32450e87ef1889 0x1d603a80b88213) (w 0x2e40648d031149 0x14bc04788e8886b 0x1fbc4b888470fda 0x99c68181e303a2)))) (q (q (q (w 0xe4c65f817c887b 0x5f6133892d03a2 0x24ac2de8b9f01c9 0x30c49685ef02fa) (w 0x7441c9843d04ce 0x3240848075086a 0x2e5c23540758172 0x30e22b80248173)) (q (w 0xcdc19d8bfd1c9d 0x21144f286fd108e 0x8c00f85048193 0x27f4507847a803f) (w 0x28a084c6f50dc6 0x1a44123417d8b02 0x273c1c189f910e2 0x1522133c7cd0fa2))) (q (q (w 0x4e219dc6f50d1a 0x10d600684d90b2a 0x10f608487ef11c5 0x147433a857f0171) (w 0x5c06d84310a36 0x74205cc07900fa 0x1eb429f8d050192 0x158c27486e3108a)) (q (w 0x22b2064c091001e 0x32637180c91a0a 0x15fc28b82a70a31 0x10f405c824b0192) (w 0x3c2b187ef0212 0x1e403e897d0122 0x1ad452f40b9943a 0x1c3c2bf86eb143a)))))) (q (q (q (q (q (w 0xfc42358835139e 0x1b8c03c80b90cd2 0x24400785630fde 0x165452f40b992fa) (w 0x1dc76d40c9801a 0x1ec2cb85af02e6 0x42447180778192 0x32605c897d0fde)) (q (w 0xe8a0b9c10911c5 0x27e4326868510be 0x2040cf835d06c2 0x94406f81d1078a) (w 0x335c640846b06ae 0x2d9437a883b108e 0x24400785630fde 0x16d457e408192fa))) (q (q (w 0x24400784e903a2 0x1a840fb880d0d0e 0x6c309808112fa 0x23ec136891c854f) (w 0xa9c342827104ee 0x67c0e88b6512fa 0x33ba136c3c513f2 0x9b442289e50a5e)) (q (w 0x1bd400d866b10f2 0x158c3f78b650212 0x1e444be8091001e 0xaf428e426d8102) (w 0xc0c4f080c509e6 0xf141638375058e 0x158c274810903a2 0x165c35d86ef0616)))) (q (q (q (w 0x9b466b89e50f22 0x1b8c375843d0102 0x2e426c800d02b6 0x24400780c909be) (w 0x1c7441c427192fa 0x9b4138866b15ee 0x56c21e80810fda 0x32426f84d9001a)) (q (w 0x4245b2897d0fde 0x3602040ca1d0172 0x2e6672800d05aa 0x5dc35a84d90526) (w 0x17c12d8869075a 0xb8469781cd06a6 0x1bbc37586db0122 0x25f45b281e70dc6))) (q (q (w 0x2e2064c7ef1892 0x374a03bc07709b2 0x273c60587130472 0x15fc1ab8c81106a) (w 0x36d428b82f30b92 0x1f403c8ce51b3e 0x1bd462480c900ee 0x3c3f786e30212)) (q (w 0x20436d86d90122 0x1de4be843d143a 0x146c28c859519c9 0x339428b40b98db2) (w 0x1dc06d807b0b2e 0x20436c843d0172 0x1de3f7897d0212 0x83c3ee40818a02))))) (q (q (q (q (w 0x5241768ba5159a 0x320461a8357020e 0xb442b189e50f5a 0x2114508805a8193) (w 0x4242c084a50192 0x1b8c19586f100ee 0xc0a064c00f0ac6 0x8fc12f85050126)) (q (w 0x16ec2dc82670f22 0x19ec33c85870d9a 0x35dc66c830d1076 0x100447b8cd714aa) (w 0x219c65283990c86 0x3243ec8919124e 0x1bd40078a490ac6 0x1b8c19580770212))) (q (q (w 0xd7418680288127 0x2f22064c91911ee 0x15143b38243038a 0x83419e8d35077a) (w 0x1fb43cb87030e62 0x16242c5867b026a 0x1d7c41d8835107e 0xd745228d671ae2)) (q (w 0x390432182c709ce 0x7441e280c90212 0x24c0488ca501f2 0x2040b980e30656) (w 0x185402d40818dc6 0x60405a82808127 0x1334254820d048e 0x21c434883db1586)))) (q (q (q (w 0x273c46d850516e6 0x32fc3f687d1102a 0xcbc41d883d106a 0x14bc66b8cd910a6) (w 0x13a403b86f50c86 0x92a064c4010ac6 0xd5c68280df1b86 0x1fbc640846b15ae)) (q (w 0x158c37180770102 0x1dc064875c81bf 0xefc14280a28193 0x336405980e70502) (w 0x158c274801f0a0a 0x2fd2059c3190546 0x1f1c10681b7073a 0x2cc20184cf0f8a))) (q (q (w 0x2bc45dd867b0cf2 0x190c15183191586 0x324470892f11ea 0x158c19d8cbf003e) (w 0x3114084807709d2 0x2054398801f8212 0x20ec41e883f0fa2 0x2e8a059c7ef01be)) (q (w 0x16340de8ce70616 0x1b8c08487ed0f22 0x25c2064c01b018a 0x78c21780c9108e) (w 0x74428b80710856 0x28642c784f1197e 0x2cc007809101f2 0x287403b80810fde)))))))) (q (q (q (q (q (q (w 0x1dc084833a80e3 0x1cc450e801e80ef 0x20f441f87d1102a 0x16fc00d8cd71076) (w 0x153a00fc07100ee 0x238c0168a190b1e 0x3e42e085bf0db2 0x1c403b801f001e)) (q (w 0x268200fc7ef0212 0xb62e185c1017a 0x1c63488c3d0419 0x14f203bc32d16a5) (w 0xf2040c4550ac2 0xd8c0c0403d863e 0x1a8c25486fb041a 0x21ac29689e68123))) (q (q (w 0x12a441389e50ac6 0xee437b8ac315e2 0x205441787310546 0x2ce18d86e9105a) (w 0x19e4106864b0301 0xc6c374882713ca 0x840fc40c984fa 0x1924588401d803a)) (q (w 0x741cb80c881bf 0x205406f82a30ef6 0x32618d86e9105a 0x286a07cc3651d9d) (w 0x20bc39880f90192 0x42618d82a30dd2 0x129c13c803d099d 0x63408487c7050a)))) (q (q (q (w 0x1bdc3b183c102c2 0xa7c5d38ac3036e 0x37c3bd801d0192 0x1cc407c882d102a) (w 0xc6c15186e9105e 0x25dc67f401d8166 0xf618d81d50dd2 0x5d40cc89b114fd)) (q (w 0x137c38a837d1482 0x26b44a340b389b2 0x282a064c643001e 0x1eb467e40df9e82) (w 0x7c03a40f993ca 0x1094125851e803f 0xb5c66240758cae 0xc6c00e89bc8213))) (q (q (w 0x4d61ae800f128e 0x5260078bf9128d 0x251a0b0c53111c9 0x251a0b9c00f0622) (w 0x5d649a800f0a46 0x69416583590b99 0x93c321886b0d9a 0x251c3748827142e)) (q (w 0x6840ed4177801e 0x78e00e8328834b 0xd1c30e81a3044d 0x12140c0877f0f76) (w 0x337445485b70ce2 0xc020f3c64315b2 0x8fa107c1a10592 0xc0464a83671952))))) (q (q (q (q (w 0x5dc2e742438622 0x124c10782430d9a 0xd941b181e710e2 0xc441da8643106e) (w 0x279450b886b0016 0x20b440a88271002 0x2fe4412878d139e 0x5da005c00f128e)) (q (w 0x2b4c37d85cf0286 0x285c18886430d9a 0x251c5fc882713ca 0x12a40054177801e) (w 0x20543218ac315e2 0x3c4a38bf9105a 0x1aa404886b083cf 0x76c18083b7072e))) (q (q (w 0x1dc40f189b303ce 0x5dc64c8a17036e 0x20b440a88250f1a 0xd8c1888ad30286) (w 0x209c4f286430df6 0x21ac007894717f2 0xc44569856b02ef 0x2a0edc00f128e)) (q (w 0xb24646400b8cf2 0x209c50b83110342 0x251c5fc88250f1a 0x120c0bb41a1801e) (w 0x684576831115a6 0x2fe441688150016 0x2e00789470c86 0x1ac20bbc82d0291)))) (q (q (q (w 0xd941db81b70902 0xc041cb84090192 0x26cc463878d0382 0x75c16488251aa6) (w 0x1ba44c68815132e 0x190c0bb800b03b6 0x3c4a3831110d6 0x16d42fe83d48017)) (q (w 0x5ce0b9891a8193 0x14c4494802f11c9 0x5de00789470a5a 0x6861d0820d0609) (w 0x251a0b9c17702e5 0x6da0e0c00f0dd2 0xc841e841d78c9a 0xea410a41db8576))) (q (q (w 0x5ce0b981c083c7 0x1ca0e0c497169d 0x1ac0068461193a 0x37e2035c2390466) (w 0x60c1d940739686 0x8561c68c1083cf 0x1c4c4238a0902e5 0x5dc48d83990afe)) (q (w 0x73c1938d4482e7 0xf467f829511f2 0x10a4015816b077e 0x19a4221894119f2) (w 0x5cc1cc8711149e 0x20943c689cf0622 0x23940a4882f0e62 0x24d40bb891b0a62)))))) (w 0x251c29689290a46 0x121c945001e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,7018530801072249304749169099055123),(2,1842008533760098308),(3,16980213949),(4,27985199123),(5,981853445827543105),(6,13825851550),(7,16711893082),(8,139104597401787),(9,981886984288174235),(10,981891931754954907),(12,614088385116091549476063617177),(13,15704498285),(14,65891069400013400969846825),(15,249),(18,218257487716356),(19,4612172442925231702064),(20,37783101119885884734767145),(21,25635856415),(22,8523418180336242458777),(23,110513871855737),(24,1058472919515340958),(25,73753256705141637079613627),(26,1085478024403820697),(27,72846340961481333786484887),(28,594282856382804851003082743961),(29,9335151508813493272732),(30,4464575972337619640342),(31,145140366901257),(33,11275534473),(34,13423018121),(35,13423149193),(36,122417759324477208761040900),(37,39881687943916750231799607849148293256),(38,61151709136283127892607206220850798633),(41,1842014031989407748),(42,1139541013624791229),(43,1612349146651181097),(44,9150620990736868032594),(45,210012828524606),(46,940872211666786350893770309636),(50,13691617436),(51,11476992167),(52,7084396503850697441439),(53,8670884048183659610267),(55,222656339492894),(56,14353287321034642956334),(57,76473450484240395919696032),(58,69823805010983479823114390),(59,7121289985950198505625),(63,131954281685163),(64,12765628835850292445261),(65,8892267502764704694441),(66,3984978661712817840190),(67,118781573954090989240541253),(68,1098984423226056857),(69,136352864600151),(70,8892393620598915866782),(71,195720653922377),(72,517249969199447736159755682663382762356740),(73,563009333156831294),(75,1032557456617149014059281301528),(76,136351925076019),(78,16644890776),(79,1139542660073455769),(80,73753219599961214611062936),(81,563012082137260036),(82,8560329705974398599366),(83,139103724642473),(84,127558852731075),(85,119860190191706),(86,116011497177243),(87,63475763668198435427893396),(89,1085482422114787464),(91,130869614466960133793726489),(92,1035952723295010966),(93,873787398689071253),(94,106663500783765),(95,508966135480573993),(97,14647196729718325272580),(100,8458710699116233602738718129750020),(101,8892299027961760645273),(104,10256777031044749778962),(105,110513871986841),(106,8560329699925943459993),(108,596753899761855870115477176380),(109,89620802109591),(110,115463853794978558131003448),(111,864783497633407033),(112,16644636824),(114,210013902397502),(117,1040449724912836761),(118,195720318378057),(121,1044962122311262374),(122,16443195450),(123,8560329679583434801315),(124,8458354135214176801479273143296082),(127,7932969247588931018900),(128,8560118007651766681736),(132,8670987630974753603747),(139,74961887183174309537316946),(140,596759038766626497054127767718),(142,8634116626737590403128),(143,986394981894955163),(145,58639912860837070832418975),(146,986394981894971547),(148,986394983572717723),(149,1040453574143320233),(150,122060220735683),(151,13578415989046484197455),(152,981886984288190619),(154,65891069363971957688066089),(156,122059750908057),(158,11806208975238511067165),(159,53175285961242823747539360430483111965),(162,8782516118614831367528893548584985),(163,1058448727709327517),(164,206722816491585),(165,869297544366473375),(167,115463853718395366716932127),(168,8744752092571600650424),(169,1139543210366345385),(171,70730056518702849424277566),(174,6369414459848860481555958788800538),(175,1297054836503805975),(176,119856968966234),(177,1080990365681426472),(179,7121289991997915218074),(183,1720437187243892823),(184,828749753013706888),(185,14967062618),(186,14631485530),(187,14631313498),(189,7084396503850697474218),(190,563012081935900676),(192,1747438439814627332),(197,37782326356634788664942617),(198,1297054836638056472),(202,131407411994782),(206,76171477085575589034573916),(207,210019607330926),(208,945901042579088887864721915908),(210,107605245117662175701565479),(211,199019188805706),(212,115758816674203193123242075),(214,1085496715363328169),(215,596757225156455092429419511961),(217,70730720777161780380655810),(218,7932973751188759773337),(219,1769956437951479812),(220,8781695141206178513064),(221,1783467236833591300),(224,1071985919098757325),(226,1315075283132653602),(230,94569275629730),(232,16711630906),(233,56629211291689),(235,14499703851815465615364),(237,1085473625820594345),(238,58337459986447837324140680),(241,113262651236539),(242,1823999633479925764),(243,122608365813934),(244,1805985234970443780),(246,8389533799),(250,220457316237342),(251,224855362748446),(253,116010826104984),(254,1058449279075770522),(255,8781690634857772032165),(256,67405510478729426813247624),(257,9335137999112310694041),(258,8781695141207319666846),(259,8744752092571600642226),(260,7121289991998116544671),(261,1135039062929375304),(262,213860246470686),(263,13135477955743474712611),(264,16980467932),(265,122609372487854),(266,210019539624043),(267,8560329705974935371934),(268,8892375605649040023688),(278,9039976582587138564269),(283,1058459173606678686),(286,8781708643209840279722),(287,217708537167902),(289,14630649946),(290,1342130966160039973),(291,215509513912350),(292,71939609631197679930515607),(293,14430134434),(294,113262651097249),(297,14362820666),(298,1053937981793280162),(299,563010432668459068),(300,1373639670742876164),(302,1751936541212688388),(303,1787965338231652356),(304,93700606295020249127780390),(309,139104597401756),(311,252559716987521837669936152580),(313,1342104577746755623),(317,10920972421984172711944),(319,51509836397080758508655968491233542162),(320,216060678782980),(321,255041944849009797557095907332),(323,2804202359321729925138),(324,37479504587904174327562244),(326,574474002033292308199849214122),(327,14020606462192798883898),(331,16980541676),(332,544994933103591460),(334,96718677547956825762406441),(338,12433393762997511749672),(340,8671010170416655884454),(341,3800403120836810358788),(342,40047821170884991263719642327080763560),(344,213862461562910),(351,225328059175747842285173432324),(352,1062978719843999914),(353,131955422748872),(354,115456548321307236879417374),(361,134155922456739),(364,13020651699),(365,1062978718837366954),(366,3505286745255513014302),(367,3615931167705336840230),(369,373822961012219938),(372,103366643761306),(373,103366442385556),(375,1080969471806275641),(376,22971952030670855201849348),(378,139104597409979),(380,126454038732902),(381,76473229051235222850707609),(382,124835942883488859645296644),(383,279798025736176287515788148740),(388,170428262039574),(391,1116976278525190201),(402,4382532011717853905142556598740806126390181892),(404,22971214066320769101824004),(407,1135039062928982040),(408,1039907415399984655133370220548),(409,1135039062929260602),(412,948299853193923863182257569851),(416,563006582632587305),(418,8892402629447102455981),(419,1486237360290619461),(420,131957100691567),(421,869289847181066376),(428,2545848859249099292676),(436,118488824130149766220177454),(438,13893107903),(445,139101912670395),(446,13691789501),(449,1039988414573691529155249111044),(451,1747458785141817348),(453,14499483151245609754628),(458,11806425149669892284448),(464,210014304690223),(465,23576857594774246886965252),(470,12886466746),(471,1044962121572835496),(481,1324112719359836199),(482,12886425663),(483,12027664488512367419461),(484,486442641664802866),(485,208915598811213),(490,69293758047160185673788709002958569476),(493,1603343594650181673),(494,544994385696612393),(495,274851403513696068247367155716),(496,179775386009630),(498,128451984265228652957433923),(500,127008827957397),(501,9335124487216131694765),(502,8670893063630996660410),(503,594282554151345461889915740355),(504,132507192090782),(505,138551351017535),(506,1044962122311016623),(507,73751264200044608293634199),(511,1085496718316462281),(515,614092011044896566137612075156),(517,13691822274),(518,13691846853),(524,1612345298024849487),(525,12027664488512367419458),(526,14353287323233666211886),(529,2877899259225504448536),(531,60480052248614),(532,14093717843563721900062),(535,1589427),(537,8671014676765800259753),(538,8892299023562438852761),(540,614054530138126393590352691218),(541,1513254010252492869),(543,110512261275801),(544,14315236411082597957636),(546,106663500767381),(547,15238127599854312767570),(561,131957099790447),(565,208922913775708),(569,846779545894019226),(570,918837140267589786),(571,11544002637),(572,11437445230549757403161),(575,508966138702258255),(580,195719647174733),(584,6490564211461995290235635803316248),(591,8597029507998067925140),(592,968380583385440407),(599,181974409265182),(600,8523341629039725543619),(601,139100771614868),(602,1058472919918264490),(604,8560329705973257404578),(605,1076482371497877664),(606,8670938104574602870971),(608,846771849044107412),(609,115461271264297045430116392),(612,14899871777),(615,1513254010252525640),(616,108208011521562439939194918),(618,7158066371160383324296),(622,106115624296618),(625,1080978823360118984),(629,134704604504265),(634,1765473183785664542),(635,1711563579860025427),(638,89620667891861),(647,53175285961234361156103573687935238173),(650,131954281152575),(672,1085497266058829993),(675,126457259958374),(676,1080990364607684632),(677,8781690621113876734121),(680,1135043461243666541),(698,9298244510966770606236),(720,13355938164705535516714),(722,72846488553451620104798369),(749,8892199941622730186912),(753,8892393622246639665310),(757,63475763668198435427917974),(766,1720571877149917263),(772,999920077515530397),(774,14094393464882963415165),(778,210564866211931),(783,563012082405695556),(784,139103053553853),(785,1860040527677186083),(786,8560221605838170955929),(796,13577312605488443564077),(798,23891632205),(811,8523413693780588830883),(814,16980467905),(815,138554573168874),(816,71939757254703061325463722),(826,8781708643209840279710),(827,13356577748428912558122),(840,210012828344351),(844,112161730027669),(846,1085473625820438681),(859,1053947874042003513),(860,544997683426353208),(868,1878054926186700839),(872,231453774987314),(897,227054654545955),(906,1085479673335890089),(911,210012828319775),(917,4612194985665668808784),(918,58830785069094),(919,23958765630),(920,3547457),(921,486442641329258546),(932,129660910084843282132140099),(933,1032473126219815922666714988611),(939,3219739),(941,199567937781810),(943,563009331411771418),(948,3219749),(949,3252517),(951,200569863221943472371527884834),(953,3252519),(956,3449129),(957,3481897),(959,3186987),(960,3219755),(965,8458532399486750099253676430786610),(966,3383607),(968,3449143),(971,3383611),(972,3416379),(974,3383643),(975,139104060407995),(976,210014304919631),(981,8892375579808234807432),(982,3416411),(983,229254751731762),(984,3219787),(985,3252569),(988,3252551),(989,3187019),(990,8523301091693531832484),(997,7527140877967991996564),(999,3416405),(1000,3449173),(1001,3449175),(1002,981874339568910491),(1003,1085479673335890104),(1004,1135039062929490006),(1007,139104060408012),(1008,4612231004564197171256),(1009,2974053),(1010,1098984424501346468),(1011,76473561092637345715691668),(1013,544994935116857380),(1014,3449189),(1020,995364245246672952),(1021,1080990367292039232),(1023,3383659),(1024,3416427),(1026,3481963),(1027,1085495068377850032),(1028,57496007535188843879516166207763333148),(1031,68726054158413),(1034,3481969),(1035,9003078582589929660564),(1037,227055728476210),(1040,1071985919098699949),(1041,11806767423241975103520),(1044,207266331328604),(1057,574473699359187614264108327065),(1063,208915598417965),(1064,1062978720179380399),(1066,106115489988761),(1067,8707921652069246017699),(1068,139104597401793),(1074,1071985919434211494),(1078,210014103412783),(1080,210014304739375),(1081,72845935029516825112469657),(1082,136352864600133),(1089,8818408461728264634538),(1093,210012559908895),(1102,73751411801024293963628706),(1104,25636356155),(1105,4612231004014105788445),(1108,195720318378052),(1110,210019607330910),(1114,1040449724912754841),(1116,1724912745901768726),(1119,423374102859235366),(1121,4058747620859293614121),(1123,196819964190755),(1126,1612420071593664610),(1129,1071985917487964323),(1131,4169446102448839639090),(1199,1098981675118133305),(1201,8560329699925943459990),(1203,62129588224062),(1206,1603407919570575428),(1207,1040453574143393993),(1208,25636487227),(1209,106115624296602),(1210,139104127639708),(1213,139100770574357),(1215,71637525696214962529476771),(1216,8781708649255677542556),(1218,508965586127536169),(1221,1396163717603147801),(1222,3481957),(1223,486442641933279282),(1224,544994935116955704),(1226,60153611234756722313895573175625154594),(1227,3481959),(1229,33249408106538926386593830),(1233,1080995317913600191),(1234,37782326356634788933599264),(1235,1630371791967707210),(1237,1630365194897940522),(1239,14094753659933010886687),(1241,195720318345252),(1242,195719647010852),(1243,3383655),(1245,16980476097),(1246,563016480049299512),(1248,118211459940511),(1250,8560329705973794463902),(1252,195719982514212),(1255,3383679),(1256,3137913),(1257,544997684231520312),(1259,139101912703165),(1263,8855491066420986871864),(1264,15348659458699113726002),(1265,563016481123303480),(1266,3416445),(1268,93700901641088210332770345),(1269,1711436584052072507),(1270,544997684500291625),(1273,14967038126),(1274,138554169589859),(1276,25636233278),(1277,134705074331798),(1279,563010433742258268),(1281,7018411948854286449054533474811925),(1282,25703686209),(1284,3449209),(1286,1040453574143320214),(1289,508967238280806459),(1290,139104396091548),(1291,3416421),(1295,25636249679),(1300,196820165517350),(1301,196819494158374),(1303,196820165517382),(1305,1135039062929309760),(1307,139104597278913),(1310,23892639749),(1312,1085473625686220960),(1314,1711436585461358651),(1317,196270007050281),(1319,25636356161),(1322,563010433809350718),(1324,1053947878404079679),(1325,8781708652557031366857),(1326,27918278712),(1328,25636487233),(1329,14362288133),(1331,132505178480829),(1333,118211393167510),(1336,8892199941622528811161),(1340,1085495067438309552),(1341,105563317805120),(1342,869298093518250132),(1344,14832672962),(1345,495455339551465542),(1346,130307833176236),(1347,4612172461069388439602),(1348,139103120662685),(1350,229256563843149),(1352,1663173),(1357,208915598762076),(1359,13135216819544397938756),(1360,495430047629721638),(1364,196819762864166),(1365,1396151622572638230),(1366,1080992566852051016),(1368,196819762864198),(1369,210563725279268),(1370,195720318378020),(1373,8892389112048935887009),(1374,210014305083486),(1376,8892393620597372223599),(1377,13577312605488510672937),(1378,3449191),(1379,208919893876827),(1380,8191322758109472342169),(1382,104466222637210),(1383,563012083210747952),(1385,563016481458847800),(1387,14020606465495427686492),(1388,1711436585461702748),(1389,210014103412795),(1390,127008492937411),(1391,8781695141208057520291),(1394,860288694569083016),(1395,1085478024404041864),(1398,1657393389933281360),(1400,13577312604387119996969),(1401,486447589735604274),(1403,15705358435),(1405,1396151622572638246),(1407,8633941019887496151101),(1409,16980353196),(1410,25636298783),(1411,131957302050973),(1412,172627352576026),(1415,1085498365570457769),(1417,1630397080936497259),(1424,1058450378654703779),(1425,210013902397534),(1430,132507192058014),(1431,71335294344894647226482863),(1433,1085498367650930864),(1435,1396176911138701359),(1436,1067481766225600674),(1437,8781713157805590569165),(1438,71939609662749818444439754),(1439,16980476092),(1440,132507057873052),(1445,8560329699926614810820),(1446,1085498367852478669),(1448,111225344855154132972478505),(1451,1085473625686220953),(1452,1085473625619112089),(1453,4612172457770786414651),(1454,120960239280281),(1459,13135396890949443747880),(1460,16980345025),(1461,911200040095977542840100962412),(1462,6288274916705013683692542533894178),(1464,1035950524204638402),(1467,14698569890),(1469,8892402629447102578844),(1470,8892402629444485013660),(1473,92369178271801),(1474,1071985916682657955),(1480,210563054059570),(1487,210563054059579),(1489,170428262187030),(1490,846779546229661850),(1492,196819762864169),(1493,96718530190178667869995049),(1496,210013029621791),(1499,210014305050683),(1500,210014305083451),(1504,15533275520426828382258),(1506,1080992566315180096),(1507,1080990367291924544),(1508,195720318099492),(1509,136355146301539),(1511,1040449725517078678),(1512,102266125508775),(1513,210014103625815),(1517,999917328870400153),(1518,1117021365884354671),(1519,196271215050812),(1522,208915598368813),(1523,1603350193733214249),(1526,1630365194897940554),(1532,25233924161),(1533,210013029670971),(1535,1053947873505157184),(1538,208915598368797),(1539,139102986395757),(1540,138551887888505),(1542,109964048670784),(1544,210014305083454),(1545,134705074331846),(1546,195721459155021),(1548,131954818097264),(1555,122060556214425),(1558,8744810636617775857818),(1561,8892402629445894545581),(1562,1558297154291458074),(1563,132505916776608),(1566,210013633863759),(1567,210010881908759),(1572,10403119255),(1576,8154307660125851435165),(1579,209464213651524),(1580,132505916743840),(1581,70126184003807081819349128),(1583,29621708139352918277373974),(1588,9002857882568084365460),(1589,209463542431794),(1594,210012828524609),(1596,11806425149670160818217),(1597,15975173135896869732384),(1598,23891640325),(1600,208915598630972),(1602,869298094524989593),(1604,132506051117257),(1605,4169446102448839548969),(1607,1720545485716340783),(1609,71938207566063035659657382),(1610,1720545485716340767),(1611,71939609532131683140452521),(1619,131404525985950),(1623,11806208975238511042597),(1628,15906611389),(1633,13691756731),(1634,71032730672951778725888163),(1635,139100973129898),(1636,1040456323392266441),(1637,8892402629997260972201),(1638,7896035213850658939016),(1643,208915598770267),(1644,563012082405703748),(1645,1711436585126027341),(1646,195721459228708),(1648,96716463925156082222358553),(1649,3969968248809894539795619995785271166615666744),(1651,9002839868169239330967),(1657,1711436585125814331),(1658,208915598811227),(1659,210013633626159),(1660,210013633650735),(1661,25636511791),(1663,11437526296993122795542),(1664,208915598417949),(1665,2072817),(1666,134155586912443),(1667,13909408017268712341533),(1668,66527835988030),(1669,8121073729),(1671,126457461932231),(1672,60480052273193),(1674,206716306726953),(1679,11216124833512066236456),(1681,197369719930942),(1682,210030746722351),(1686,8781713157805590405283),(1687,11476992165),(1688,10403119253),(1692,170428262187046),(1693,1139544860908855483),(1705,195720318345284),(1708,4612172461069388365874),(1712,495455339551580233),(1714,563001636642365499),(1715,563009333357977659),(1717,4058725100662133604402),(1718,4058725100662133579826),(1719,8560329682881567023240),(1720,563010433809129531),(1723,563009333358198849),(1724,122060556214431),(1727,138554573168797),(1728,968380583385489559),(1731,4612231013360290193464),(1734,1085498367919579337),(1735,1103508917198708943),(1736,1486240109874995269),(1743,86871620378773),(1744,9335124487216131555484),(1746,130304477339796),(1750,4685796232327844858647966997840024),(1755,196270409736254),(1756,7896071247043240837177),(1763,105563317805113),(1765,8781708641010212880551),(1768,1558314196654440474),(1770,72846562344937562890952873),(1771,72846488553457668425375913),(1772,56826302698418202083565721),(1778,8560226109437932535960),(1782,8523364145386782736542),(1785,14362935417),(1786,8523323606392395554974),(1787,1085497266528575663),(1790,8781690634858913095846),(1791,13423018105),(1795,105014636109986),(1805,105565935427742),(1808,999917328870367384),(1810,15385080012813586153514),(1813,441400596600676377),(1817,1085488469965807769),(1819,131951596871792),(1826,1080994218401947820),(1828,13872915419314231648342),(1833,126456722931775),(1837,122060555935897),(1838,206721072169081),(1839,16644751512),(1840,138554573144173),(1843,8191322758108666937497),(1845,136352327729215),(1848,128656283213930),(1849,138552827412601),(1850,1135043461647220856),(1851,1711499815500619836),(1855,6863017545722722705544),(1857,7121289991998519263407),(1863,13209003792540433186940),(1865,837761897788293177),(1866,58830784872510),(1867,138550948364351),(1873,13893099706),(1874,128657222738026),(1880,206719461556345),(1881,9003029039697641357499),(1886,869282699281612936),(1888,70428452388231532109947030),(1889,71939794188743397875146910),(1890,8781713157804248031390),(1891,1035933479894564927),(1892,106663500800151),(1893,117660630065216),(1896,122602123837499),(1899,117660227412026),(1900,15906439365),(1915,1720507014755909726),(1922,1058458075168858268),(1923,1720507014756221022),(1928,105564391546937),(1930,1720507014756220990),(1931,7933045816481526595737),(1938,1720507014487474270),(1940,11437846119086717026326),(1941,869298093988061337),(1948,131955757621360),(1953,109963646017594),(1954,132505178308764),(1956,1085489569477435545),(1965,138548666663033),(1969,210564597424169),(1970,72846451605904883659006127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473926 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5d40b9812b0155 0x2522055c00f128e 0x5dc48d82430016 0x173c5818c0682e7) (w 0x5820bac1bd0396 0x285c0ba82ed064e 0xb441bb8149104e 0x3c4a381771236)) (q (w 0x25042da81730dca 0xb8c3d741498156 0x1e34398820f195e 0x209c412882f142e) (w 0xe3c5fc82c70fd6 0x251c0bb891b0622 0x25042da81eb001e 0x2ae0a4890b0156))) (q (q (w 0x1b940558633052d 0xac1df40ab82e6 0x5dc005891a8293 0x1b94008400b8486) (w 0x2e00589490023 0x209c50b83770099 0x20bc398882d102a 0x23e418d82430dd2)) (q (w 0x251c0bb891b0156 0x7456c4161801e 0x2c4a181611292 0x90c374882713ca) (w 0x246c05588f90636 0x2e007894702ee 0x31e44a483570099 0x209c50b890b026a)))) (q (q (q (w 0x20bc398882d102a 0x23e418d82430dd2 0x251c0bb891b0156 0xb6a005c00b001e) (w 0x33da007c24b0476 0x4b4250401d874a 0x2ae0628aaa809b 0xb1c04b800104fd)) (q (w 0x171c696400193f2 0x4b6597817a812f 0x19209ac1d11225 0x171c08441619676) (w 0x5ce26384ba8213 0x5d60338e0706a1 0x108a0bbc1b104a9 0x4f41df89f90d22))) (q (q (w 0xb20d8c7a7108e 0xb1c62f402d8db6 0x90e0fb880c83a3 0x18a2057c0bb015d) (w 0x48a035c62b00d6 0x158c4f140bb85b2 0x95626d844a8247 0x22e00f808b1279)) (q (w 0x7c6e3830f1245 0x99e302884284b7 0x184208bc01f022d 0x7c4a7426d803e) (w 0x9e600f88ec84e3 0x24c213ec01f1279 0x7c4ae427f803e 0xa4e00f8958850b))))) (q (q (q (q (w 0x248a14bc01f12a9 0x7c43d429f803e 0xaf600f8900854f 0x397a165c01f0669) (w 0x7c73a42d5803e 0xb6e00f8e6a85af 0x27a2170c01f1781 0x7c2a842e3803e)) (q (w 0xc3e00f8874860b 0x382195c01f09a1 0x7c04e40e1803e 0x67600f819c813b) (w 0x2f2a00cc01f0031 0x7c02c4335803e 0xcee00f843880b3 0x101a04cc01f0131))) (q (q (w 0x7c2234351803e 0x7e00f8bdc86cf 0x2a057c4a1015d 0x156400543758aba) (w 0xe5e7388296871f 0x4d21dbcf430269 0x1adc14b43c19d26 0x1006739828487a3)) (q (w 0x15d2203cecb053d 0x38dc1494409942a 0x10c62e186568847 0x10ca177c2ef0525) (w 0xc843e544338b7e 0xfb624683ec8873 0x542154c5bf0551 0xb440a541519972)))) (q (q (q (w 0x10f62e08dfc8297 0x862135c6e504d5 0x392413e42198bee 0x8601083288887) (w 0x1a2011c02306b1 0x121c04340698412 0x2062748080810f 0x2ba104ca63054d)) (q (w 0x1b943f340af8496 0x28613280a08653 0x5120d7c0eb035d 0x158c00141458b06) (w 0xd662e283ee8007 0x36200cc3270031 0x10ac25c40d9892a 0x2a1f7c5c1002e))) (q (q (w 0x2ddc005444789e2 0x1156233800a8897 0x2a233c46f0015 0x1664005445f88be) (w 0x11b6236800a88df 0x2a23dc56f0015 0x15cc00544818ae2 0x12162c7800a8907)) (q (w 0x2a243c5910015 0x166c005448d8b26 0x12562a9800a8927 0x2a093c1270015) (w 0x46c00541218242 0x12962a6800a8237 0x2a234c4690015 0x4a4005411f823e)))))) (q (q (q (q (q (w 0x496092800a8253 0x2a253c5570015 0x156c00544b98aaa 0x11c629a84708017) (w 0x4c200ac5350029 0x14d43ea41318a6a 0x4e29a80128977 0x1aa268c5350af9)) (q (w 0x18c194406b812e 0x28602f80a08653 0xd620a2c1890289 0x120c2d443598856) (w 0xc3415e44f1832e 0x31ac640430d8622 0x158c41444f389d2 0x158c27480f889f3))) (q (q (w 0xa5c31a829281f3 0x13fe5ff892089f7 0x1ebc61a82cd057d 0x115c29e42bf8f5a) (w 0xe8a15fc7ad057e 0x3aca22bc111021a 0x2646b645018b86 0x124c237800c8a1b)) (q (w 0x6be2fb81ae88df 0x144e03c817700d1 0x5de1748ba502ed 0x146228dc4530971) (w 0x1372026c24b009a 0x112c25c4527843e 0x129c24781b28a53 0x41c25341b386ea)))) (q (q (q (w 0xc1468184fa891f 0xdf426f8138860b 0x14ae5ed80e089f7 0x1412297c52104fd) (w 0x1e7a09dc7d10276 0x9a411345358902 0xd3c36e84a68a6f 0x16b229fc127091a)) (q (w 0x35e22a2c4d9090e 0x131462d454d891a 0x120c032454f889e 0x92c1fc455188f6) (w 0x154e00b85c10856 0x17e031805f09a1 0xd4a17ec62305f9 0xafc61a8135020e))) (q (q (w 0xafe27482a70f5a 0x16a2268c52104f9 0x4a425345558b2e 0x14a624085288aaf) (w 0x6122accb030b61 0x63c57281710926 0x8042d5417181ae 0x84c039418f8206)) (q (w 0x188426f8ea31bee 0x275c1c28371142a 0x80622a84b880e7 0x138c25b81730c59) (w 0x121c25c42138b52 0x129a1c2c46d06e3 0x18a2271c0650242 0x994795455b88da))))) (q (q (q (q (w 0x125c2ac4265856a 0x66c32f82650cc6 0xabc4f9818e84cb 0x15403b87011512) (w 0x1560cd885912ea 0x1de06780cd0675 0xaa428b81df0495 0x1462067c595085a)) (q (w 0x8206ac0d5006e 0x17342ea85bb049e 0xabe2478b08831f 0x1b42247c9f31591) (w 0x10a4089853b0502 0x19224bc169048e 0xad4581453b88aa 0x18a22accf2b0e12))) (q (q (w 0x1a4c2ad453b8a76 0x19ec27a455b8b7e 0x92c0548e6689eb 0x15fc2c0827d0abb) (w 0x15764f9855c8adf 0x25c428824b091d 0x2d7426d89d68ae3 0xd4a2b9c5590c42)) (q (w 0xd4e36d85c50252 0x1ce2ac80730d39 0x109a2bac5c315bd 0x7661d2868503b2) (w 0x109e23385c50c51 0x4842138b7d0251 0x340938acc8aef 0xdac2ad885103c6)))) (q (q (q (w 0x1a6c14584dc8afb 0x158c54345839346 0x163e22a862e8b1b 0xae432a85a507b1) (w 0x164623d855106fa 0x164e36985c71139 0x2df4469806108e1 0x31442d64061802e)) (q (w 0x8ec0a3836f097e 0x5c16c8b7d11a6 0x11b425c414789b2 0x11c6286813486df) (w 0x14361868f11053d 0x331a2ccce21094d 0x20441c688011626 0x24ec1cc8c108b37))) (q (q (w 0x160477b459d9272 0xdc623483708b3f 0x5403c8b3900d1 0x1c3a00ac017185a) (w 0xd4203ccbfb178a 0xbcc0e482f30396 0x11cc03484ba85e7 0xe4c4884069845e)) (q (w 0xd462bf8ef6845f 0x11ce2bb812707e1 0x11962e284650c51 0x146421585010941) (w 0x27b447845018a2e 0x155a2bbc90d121e 0x34c461645578896 0x9411f44fd89fa))))))) (q (q (q (q (q (q (w 0x14b468589168b47 0x16b660c85a58cda 0x1c2c581857b00d1 0x16b62d68e708b7b) (w 0x87c4e78215198d 0x22a43f487ff1356 0xa4c2318305061e 0x12e210ac5ad052e)) (q (w 0x121424085ad888e 0x172660c82928b87 0xc3c1c98db71151 0x169414f8305026a) (w 0x14a210ac2150b92 0x8541cb45a58afe 0x90e1218686842b 0x25d401d822d00c9))) (q (q (w 0x1154090800d06f6 0x111c2e184a706de 0x56c34884850902 0x14a646985288077) (w 0x7f22e4c23b0175 0xdec03285570242 0x1204294845508ce 0x7ac136437b890a)) (q (w 0xc043d7878b0786 0x177e3728ce28a53 0xe2c192810b067d 0xc964ba853a8217) (w 0x53e1888523029d 0x1b3401283fd0bbd 0x2c0c1bd84e90a52 0x218c49585bf07d6)))) (q (q (q (w 0x285c3c687310a5a 0x1ba44138825105e 0x8fc3b986730cd2 0xcfe18886790cf6) (w 0xb1c21484e90a51 0x2094483892b0f1a 0x141c374852d104e 0x19cc334833f0622)) (q (w 0x19e433d823f0ee6 0x133c17f86b0867f 0xbea1bdc38705ff 0x96c1868007085e) (w 0x14b45d1890685f7 0x1e34456816b05f6 0x170c23384550902 0x273c334803b0d22))) (q (q (w 0x20944e7833f104a 0x8ec11e416b97f2 0x3414019824b06da 0x5ac6f940338dca) (w 0x5ae6848c19042a 0x19217dc48d0019 0x170c25384550242 0xcfe5818485088e)) (q (w 0x5ae606839902d5 0x12042e184550fbd 0x1dcc1e183088717 0x222c438823f00ee) (w 0x16ec09a89cf0f1a 0x5ac04543c38b72 0x92c11d88828117 0xb441bb8d050066))))) (q (q (q (q (w 0x22c019c5bf0dca 0x47c4ba43eb842a 0xe2c16984a708ce 0x120422385c3090a) (w 0x6442aa42d38dca 0x70421786df0cea 0x6120e0c5bf08ca 0x64406b824b0026)) (q (w 0x1a544f9800d091e 0x2a421740138382 0x3b220c2cc69093e 0xfbc07e81790262) (w 0x5640c2804704da 0x2c0c1c480c1032e 0xb4c372865912ea 0x11842698b3c81fb))) (q (q (w 0x4a098c5950d26 0xe242bc8131075a 0x38407e8b3f000e 0x22c10a86e505a6) (w 0x1cbc6a9400787d6 0x2e2009c6730c66 0xba409685c51d92 0x1e7c2de8b030466)) (q (w 0xb441bb80130a6a 0x26436840138dca 0x18cc1c584e901fb 0x1c4442387ed1aa6) (w 0x22c18782150026 0x9c42da82930ce6 0x3b12003c16b000e 0x4a416c834d0522)))) (q (q (q (w 0xde41198127001a 0x1214253836f08ce 0x120422385c3067e 0x5ac16d80068027) (w 0x107c2028254800f 0x5dc13180bd0d32 0x31a402082ed1ade 0x22e2ff82d1064e)) (q (w 0x4a424d844b0961 0x194722859d0b3e 0xbcc4e78177038e 0x397427e88250966) (w 0xddc16886e50116 0x1f141bd4131960e 0x55e291815682b3 0x4c60038f390262))) (q (q (w 0x1a400a80bd09f9 0x1b945818481102e 0x4c200ac37705a2 0xb52034c4070732) (w 0x1b944c282bd0116 0xa4c16d829706ee 0x1a60038069053e 0x72c176832705a9)) (q (w 0x22e1bb82d10dca 0x22c1cc81571e71 0x87c15f408b880e 0x1eb440080811356) (w 0x9f40b78581108a 0xa5c1498463066a 0x157c58182410116 0xb44034879f0a6a)))))) (q (q (q (q (q (w 0xd24685406986ee 0x22e03484070103 0x4c6176832709f9 0x342c20341578966) (w 0x98c098832882d7 0x4c61bb82d10dca 0xddc16886e502ad 0x3c1c5e985a482af)) (q (w 0x71c4d987e9139e 0x4c47228157037a 0x166c5a84131960e 0x54098416f930a) (w 0x6a45e94131960e 0x1e7c29a855f0b02 0x9c40b782bd0262 0xa5c149846304fa))) (q (q (w 0x1a4045829f060a 0x3c41a88a0c80d3 0x1b9425982ed09fa 0x3c5a045c37705a2) (w 0x170c2a984bb015a 0x19472284230936 0xb440bb82630a26 0x2b6583842506ee)) (q (w 0x55c0458f6311fd 0x1a40038b07015a 0xbd2045c9210526 0x20404580ad8dca) (w 0xbd2040c9210526 0x17fc0e6408b8c66 0x126c2e18b4b0976 0x144c0328e4509b6)))) (q (q (q (w 0xddc168817704c6 0x92a098c0ad160e 0x22d45358bcf1bea 0x12cc17684fd01e2) (w 0x1b940568b070262 0x257a078c37705a2 0x26cc098c6e9037a 0x168440187ed1412)) (q (w 0xe34663821f1ca6 0x55e1bb82d10dca 0x1fb450481310b9d 0x1b940ab8c11108e) (w 0x1ba2098c37705a2 0x1ee43e4415787a2 0x4bc20183c7099e 0x265c2e686a7145e))) (q (q (w 0x209c4168a17102a 0x10dc098894b02ae 0x9ca097caf70a0e 0xcac30d86390f02) (w 0x2b1440088150f6e 0x211c42288490836 0xb6c6088e95010a 0xa7c14b827108fe)) (q (w 0x141c19b8437025e 0x3c41a48af70102 0x1b94045800700d2 0xa2c653835480d3) (w 0x258c2a582d91d92 0x17fc2cb89f30152 0x206212812b0862 0x5aa042c2db0e21))))) (q (q (q (q (w 0x22e79c8ea50cda 0x139c56d80fd108d 0x118c19a827d026a 0x22e034808b053e) (w 0x314261831b03a1 0x25bc506812b09ca 0xd2448880790afe 0x282417786e881e3)) (q (w 0x254c2db80f1108e 0x19b40cf40f19a16 0x128c0d1876e81fb 0x4be4d586a70c72) (w 0x18f455a8d15034e 0x1fb45048801102a 0x3f442388451092 0x37207ec66d0c6a))) (q (q (w 0x4ac66484c30636 0x1e478a857f084a 0x55c41289cf0f1a 0x3c407e890f14b2) (w 0x7cc1524079886e 0x128c1118221099e 0x69c4d586a70d52 0x205431e8ab50dd2)) (q (w 0x21243f68a091002 0x24140cf8847108a 0x2f1448f892109fe 0x4aa03cc43700f2) (w 0x3c6212854b13e6 0x205431e812f0b9d 0x211442487ed1002 0x2b6c4b38985108e)))) (q (q (q (w 0x111c4b740fd8726 0xc1421b80fc825f 0xcd42318293052e 0x22c03c829f026a) (w 0x44034c00700d2 0xa644bd85048023 0x31f40ac84030ac2 0x20b450b87cf102a)) (q (w 0x22e27486e9104e 0x25d419280630fbd 0x3f6298800080c7 0x209c412878d029e) (w 0x274448483930dd2 0x4429183110dd2 0x281456d4131880e 0x4c420385231212))) (q (q (w 0xf0c40d41318022 0x7142ea414f8132 0x42c02884030c8a 0x1e3c2dd82810f32) (w 0x1e8c2858ba303a2 0x139c153814f0fd2 0x2643b481350726 0x53e2dc80768217)) (q (w 0x1e34381881b1e52 0x6320abc099026a 0x55c3d183bf0a4a 0x42c15180630266) (w 0x9c42df866909ce 0x120427a8bfb0ce6 0x1d8409a839300b6 0x19e414f888b041a)))))))) (q (q (q (q (q (q (q (w 0x42e03482930cf6 0x55e12d843f0619 0x16c240810b00c6 0xa7c09a8393000e) (w 0x19cc13885bf0cd2 0x53a031c0690526 0x2643688f290b76 0x42e13e84e70f22)) (q (w 0x1dc10d81cf0611 0x36842dd85b900fe 0x55c36880410bfe 0xa7c04c825b061a) (w 0xc2c3c884e7026a 0x18c423810b0b7e 0x19cc33c867b04e2 0x4403480070cd2))) (q (q (w 0x18e098827d0526 0xa6c1ca813d02bd 0x2b0c2e581f88217 0xfc085826f0546) (w 0x33414087350ec6 0x262c0d585b50b72 0x26455086d11e52 0x1e443bc8393054e)) (q (w 0x1cc44248815108e 0xa7c09a8adb109a 0x9f42738007086e 0x4c4149801100c6) (w 0x8740e58bd08217 0x12a03fc07f0436 0x18bc548844d0582 0x9c42ff807f0c56)))) (q (q (q (w 0x1042d985b512ea 0x96c18686d102ae 0x42c185829f0132 0x139c0318adb108e) (w 0x4c414f827d026a 0x12e03480070022 0x1eba031c1cb1605 0xcc034407f8556)) (q (w 0x15fc28e410b8096 0x3145158f25081e 0xeea098c03d03aa 0x143a0a7c3bf1a3e) (w 0x14c40a7818d009e 0x8343c487610262 0x42c4a6868500de 0x265c4e787310076))) (q (q (w 0x1ba44168825105e 0x1454334804b00d2 0xcfc32c80128077 0x273c28a87108027) (w 0xee01d86e9104a 0x16144e785150e25 0x4c374803b104a 0x37201dc04b00d2)) (q (w 0x1fa027c4250b7e 0x21dc13082c7192a 0x25342da807f9222 0x20944e7878d009e) (w 0x27e448886e9104e 0xec412822f139e 0x1c034804b0dd2 0x202201dc2ef1242))))) (q (q (q (q (w 0xbfc27484030ac2 0x18cc099845318fa 0x19c3158da10c62 0x2982027c5bf0be6) (w 0x285c21b804f0cd2 0x205441387ad0f9e 0x91c3ab8337105a 0x1ae4348820d0f8a)) (q (w 0x20944e7801310e2 0x204212803b0dd2 0x13e00380690096 0xa841078b6716d9) (w 0x7ac29881b10d4a 0x1e344138a171412 0x8fc3b982470ed2 0x20944e788710d22))) (q (q (w 0x1c3433986b90dd2 0x4f41c3808a8217 0x1cc408588fb0546 0x1ae4348820d105e) (w 0x28f441289cf10e2 0x19cc3748827142e 0x273c7928a610e1a 0x10dc02786e9104a)) (q (w 0x12c00980070076 0x73c67f404f80d2 0x16fc50685f3018a 0x3f2045c669084a) (w 0x22c48682c7192a 0x273c3c688270a0e 0x15fc4e986e9104a 0x273c1e288ad033e)))) (q (q (q (w 0x12c01d86e9104a 0x13e027800700d2 0x27ca045c42510c9 0x3f6506808b0d2a) (w 0x42e22384850a2d 0x16fc06e80331209 0x1e344e78bc7084a 0x1a402586e9104a)) (q (w 0x28a2098c04f000e 0xcc48e85b50d92 0x241400984e90e22 0x209c01d813112e2) (w 0x20944e7882d132e 0x13c034804b0dd2 0x1e7c03182ec8027 0xce37282d106ee))) (q (q (w 0xee2c284ab0a79 0x67a027c3110025 0x16d42748905173e 0x24745e3838b0066) (w 0x3c4421f80eb12ea 0x4c027830b04b6 0x4e00380690096 0x8f4071807b01b5)) (q (w 0x147428b81b10496 0xb4c151857f0f22 0x19c15e88bf15f6 0x19ec04580f1039e) (w 0x26409a82930cd2 0x2ac07e404f884a 0x2a8442381cf0f22 0x26409a804f0e22)))))) (q (q (q (q (q (w 0x103c242851c809f 0x2aac51784e9018a 0x211c3c88ac50da2 0x13c13885b5176e) (w 0xb6c00881350132 0xa7c003804b00d2 0x67a008c0130526 0x16d427480991722)) (q (w 0x9c41c580330ce6 0xc340ab80eb12ea 0x12c034800704b6 0xc2c0098293053e) (w 0x129a003cd030022 0x42a008c127091a 0x323c16240139a1e 0x12e3a980d08067))) (q (q (w 0x13e135857b0421 0x3c5a031c4e104cd 0x186a033c5c5081e 0x5405640698eb6) (w 0x562bd80070cba 0x2af40d3857f0a35 0x1c2408a368157 0x5469d40ad8dca)) (q (w 0x244200ac6e5000e 0xf7447f40d18aee 0x1a06dc953129a 0x3ac49740a7814e) (w 0x3c679c84230a5a 0x3f600382650ab1 0x4c6003809f0139 0x16546c74133814e)))) (q (q (q (w 0x23745dc88e882af 0x1ba44128531139e 0x57e5b4800682b3 0x57c58180a11375) (w 0x1b941c0832101fa 0x2e0c0ac40fd800e 0x5406880db013e 0x197407e8133000e)) (q (w 0x154132409f800e 0x1c19680410ae6 0x34614085cc80ab 0x111c233835907f1) (w 0x3f62ff8a5a81b7 0xdbc25381270019 0x36042338374824f 0x16fc03a80311892))) (q (q (w 0x26aa03ac4470862 0x3044336838d0a4e 0x111c23781268267 0x60008970824f) (w 0x17fc2128493042d 0x2bca03ac5bf00ea 0xf820acc27f0132 0x16142c383c70446)) (q (w 0x11c4399806911ae 0x4d40ac84370132 0xa4c283801509d2 0x2b42318297060a) (w 0x27c027833504e2 0x54c07040a7814e 0x1ca0acc0a7000e 0x1c039c19b0406))))) (q (q (q (q (w 0xb54053c0a702b2 0x9fc05384d082b3 0xc3c1e4415f813e 0x1540af416b866a) (w 0x1cc13c405582b2 0x154053827d0a4a 0x54c6f94073800e 0x1cc0038055014e)) (q (w 0x173c3f18132800f 0x64c1e940559566 0x27a039c1e3001a 0x4c4138409f9a06) (w 0x5409a84e91916 0xa4c0568297057a 0x27c681804f000e 0x56242812e800f))) (q (q (w 0x154a027c0071eb5 0x119c2ab409f88ce 0x126c2a040a78972 0x2d2c227840b0086) (w 0x17dc21284e10152 0x6bc5968204815b 0x1462097c8b50bee 0x1572098c485088e)) (q (w 0x1a242fc84330aea 0x5660038c0882a7 0x27ca0afc5030b99 0x138464485b11576) (w 0x5e6003840082df 0x11ca0c2c4851911 0x203a0c6c1211682 0x2f7c2e941a98ad6)))) (q (q (q (w 0x1aa20d5c007050a 0x287c57641af89ea 0xab20dec24709ea 0x1a242df84e10bee) (w 0xe7c64a80328383 0x6c3448cca8067 0x21b420e41cd8c66 0x3d944f941d18562)) (q (w 0x74634881d083e7 0x18c20e6c5f90399 0x159c4f141f988ce 0x4401842038c92) (w 0x36440b684ae8063 0x2af46088275095a 0x255c54f8677034e 0x20a0b6c0070d42))) (q (q (w 0x20e2708b0f119a 0xf540d3c39f0e3d 0x27945f285b50bfa 0x8141b088a2840b) (w 0x273c4168997104e 0x173a102c6e9104a 0x84632786fb049e 0xd943c4813f1379)) (q (w 0x17f469280c900de 0x9640a7413f8b6a 0x4fc015839d1a0e 0x2794108882f0e62) (w 0x209c54685b5142e 0x273c41689971a4a 0xdd209fc6e9104a 0x2e940f1846f08da))))))) (q (q (q (q (q (q (w 0x75a10ac18d069e 0x9cc71241d78c9e 0x85e591872d108a 0x240a10dc0071229) (w 0x1c333423d800e 0x93e00386648483 0x254212ac007127d 0x1c4ad4259800e)) (q (w 0x98e00388ee84c3 0xa12132c0071249 0x1c4ab4267800e 0x9be003887e84d7) (w 0x3982139c0071d2d 0x1c7474275800e 0xa2e00382d6850b 0x27d214cc00716d5))) (q (q (w 0x1c3ec429b800e 0x82e003820a854b 0x28ca0cec0070339 0x1c1f942ab800e) (w 0xac6003832e855b 0xcca15fc0071afd 0x1c02f42c1800e 0x37b40f180ba800f)) (q (w 0x5d42f982a9087a 0x8e4649405f8b7e 0x2ee0f086950752 0x13d40d283a70601) (w 0x1ffc05541758cf6 0x5861a281608157 0x6962208cdb0301 0x1be430c855f0a35)))) (q (q (q (w 0x27020f0c9e51002 0x27ca0c9c19309c2 0xb4e7a4819b0bb6 0x379216bc6150e1d) (w 0xb6627084250256 0x802177c52304a9 0x162c5d84201888e 0x441c2800c85e7)) (q (w 0xbfe119855085eb 0x80c1d1430185ea 0x8e40b342038d72 0x804271405f80be) (w 0x59e22384850aa2 0xc3632484cd0e55 0x4fa192c44b05e9 0xb04486885b0d42))) (q (q (w 0x60427b82fc8583 0x1bec6a9836107fa 0x16d44f28211104a 0xbf63748827142e) (w 0x6a194c52d0415 0xee2195c6330bc6 0x2fec56d89af07be 0x27944e7873117ca)) (q (w 0x20944178d070ad6 0xd7437487e1104e 0x243448e8ec7065b 0x325416e432f90de) (w 0x14c401788dc8667 0xf342c8433f876e 0x64c0b785af0656 0xd16242801b09c2))))) (q (q (q (q (w 0x66c19185910b55 0xd14070834f890a 0x2a3410282fd0036 0x1ba44138a17147a) (w 0xbf41cf807e85fb 0x273c3c685fd067e 0x209c4168825132e 0x1fe2da81ed0dd2)) (q (w 0x7b664789f90665 0x151c298802f11cd 0x228203fc07f05fb 0xb1c4e7878d03da) (w 0x1ebc27481ed873e 0xb1c3748827104a 0x141c12c821b0b6a 0x273c61f80c88667))) (q (q (w 0x20b44128d07132e 0x1ba41a0803d104e 0x243442d89050582 0x8140f642c1878a) (w 0x209c4128a17147a 0x1fc16085070dd2 0xcb448e43458666 0xf14160834510de)) (q (w 0x154203fc33300fe 0x27ec2a080a18142 0xc84242802f1912 0xbcc60283d48583) (w 0x8442fe833f03da 0x27944cb89cf147a 0x209c4168825142e 0xcce17e85b50dd2)))) (q (q (q (w 0x285c51e8205067d 0xbf419986e9104e 0xbf403f817885fb 0xe4c4d7842885fb) (w 0x322199c91906ba 0x81419982f3180a 0x28f41088d251dae 0x27944cb89cf0e62)) (q (w 0x20b4412882f142e 0x1fc2da86e9104e 0x5e417e832f05fa 0xe7c000407f80fe) (w 0x20943c689cf104e 0x273c0d3850701c6 0x3af2000c6e9104a 0xe4467042058336))) (q (q (w 0xbf610882f085e7 0x2da197c0ed120d 0x2de086856506b6 0xcce03f802f0139) (w 0xd165968dd50019 0x107c1a280bd09a9 0x10401a8d6f0432 0x86627085f7064e)) (q (w 0x2721a2c07f013a 0xd1403f8b41087e 0x114424d824e86a3 0x138419380410f56) (w 0xd141a8809d049f 0x94a1a2c07f0bee 0x2cb43618295004e 0x9c76b4253891a)))))) (q (q (q (q (q (w 0x64459686c3052a 0x1fc20382530b52 0x3b5c2af87e0804f 0x48c00d8407004e) (w 0x13842fb812f0036 0x1fc19983450382 0x3b5a013c07f013a 0x110a091c4071ace)) (q (w 0x1e445048aab0a16 0x3b5c0918cf31076 0x9c0978633080e 0x9e199834500fe) (w 0x48e2038d871dad 0x9e03f80270139 0x64622581c703f5 0x34c408d84550871))) (q (q (w 0xc840c884a70972 0x10c412580a484a7 0xa3a052c5ff084a 0x209c4f2807f01ba) (w 0x376412878d139e 0xcb2147c01500fd 0x9c1998921045e 0x48a117c0271222)) (q (w 0x3ac03a432d8666 0xa3c06e86e880eb 0x1fc2df8027084a 0x8ba147c32d01bb) (w 0x374104828f0c86 0xccc013807881bb 0x37400d812301ba 0xb1c01940278666)))) (q (q (q (w 0x46c762811e8067 0x4940064079884e 0x1e4032822d0462 0xcc07a4079884e) (w 0x109c019c42f0dbe 0x1fc2df86130bae 0x1ba4412878d139e 0x3b6404f803281bb)) (q (w 0x184c2eb844701ba 0x273c34486a10b7e 0x9c37488250f1a 0xce0138df300fe) (w 0x36e06d83ed0819 0x10e415a88570179 0x84a06ec37d00ca 0x129c100869500f2))) (q (q (w 0x156c242848f0336 0x111c2df842f0dbe 0x65403c862a8237 0x121412984a70402) (w 0x10bc36f855b0236 0x87203cc4470b7e 0x11140228dad1d82 0x37415a81cb10ae)) (q (w 0x11ec24185510872 0x157c37e8357090a 0x16fc19080db00f2 0x9c374882713ca) (w 0x1e603f84470066 0xc8c0cd8e7f0409 0x11c03f809d01b7 0x1b7c0f680f4823f))))) (q (q (q (q (w 0x16fc03c826d075e 0xcc01386e9104a 0x1e6223807f0a0e 0x129c1008d310871) (w 0xafc2238039090a 0x1be42af86fb06ae 0x47c25340f58c66 0x1be42af80f5090a)) (q (w 0x1fc22380790c66 0x9c374882713ca 0x1e60138df30066 0x121425c82c30b4d) (w 0x2b5c6f9855f088e 0x1ba441389e500f2 0x272019c033004e 0xcc03f833f0002))) (q (q (w 0x40138df28003 0x1e63218c7c8003 0xedc2b189eb1819 0x9c374882713ca) (w 0x352000c0330002 0x111c2fc80e1090a 0x157c2428c268067 0x1fc04e811d0ac6)) (q (w 0x3047a240f58002 0x5fc24680fb0b4e 0xae42a283d3001a 0xc8c42a819b0566) (w 0x9c07a8df28183 0xd74076891681eb 0x279437d8aff065e 0x3d452e801b142e)))) (q (q (q (w 0xe3a000c001004e 0x121406d85a90586 0x540bc40278336 0xb6206dc00100fe) (w 0xffc097829b1da2 0x36c274852304aa 0x410d807f0bee 0x95207ac00102b2)) (q (w 0x9ac33481cf0116 0x2ee44b88d3900b6 0x273c3c680db04e6 0x86c03f86e9104a) (w 0x56400080f504c2 0x4bc05640018002 0x135c34586c280ff 0x36e27d8a70815b))) (q (q (w 0x15046cf8da50aa1 0x36c16081931912 0x121406d80e1090a 0x30da07ac0010616) (w 0xecc1be84df10e6 0x1a7453880db0306 0x54464440db8336 0xb5c52a857f071a)) (q (w 0x64c2a0832b0cd2 0x158c15d84e1161e 0x36c08ecdff01f7 0x3d6000830b01ea) (w 0xdf41c680d9186d 0xacc1ec83d706ae 0x11c08180d7086a 0x3d45c1802f0336))))))))) (q (q (q (q (q (q (q (q (w 0x37ca06cc0010616 0x36416a80d901a6 0x47e0178df281eb 0x290475182910499) (w 0x239a091c37d0e2a 0x121c17d4125862e 0x30453385a682a3 0xacc15c81510aa2)) (q (w 0x3d408f8b828183 0x56206cc00101b2 0x13c06c80f5805e 0x2d0436240d981b2) (w 0xc6c11e411f87e2 0x15fc278417f84ca 0x826188826483db 0x6601a86050031))) (q (q (w 0x64109c3111819 0x410dc25b1e22 0x8b61888406843b 0x36606c821d0002) (w 0x87611e831f04c5 0x11ac41d87910611 0x8c618a823c845f 0x201c59681830b4d)) (q (w 0x29c41be84df1666 0x93615d85f90d3a 0x10fc10c8b41049d 0xc5c15842198bf2) (w 0x53453e80ae84a7 0x10bc08d80dd02aa 0xdf42068039013e 0x2be29882b0813f)))) (q (q (q (w 0x412980d30651 0x11ec10040dd81b2 0x57204fc0d3013e 0x20d43c081130f2e) (w 0x335c27a85bb0502 0x15fc04f81a70b1a 0xb1c1cf89711142 0x184c29688630c86)) (q (w 0x3c419f83a101a6 0xe5a089c0d901ba 0xcfc06981131772 0x44e06e80d901e2) (w 0x29f204fc485013d 0xd5c0e381dd01de 0x10b473b800d0942 0x4c404f852b0856))) (q (q (w 0x33d424284470216 0x3c4089884513ca 0x34c06e80010616 0x37cc069815901b2) (w 0x37606e809d01a6 0x8742a4831f02c5 0x364017832881df 0x1a4c23688208227)) (q (w 0x72407b848e8237 0x111c0858551085a 0x157c1174027804e 0x6e40e7819502e6) (w 0x9b403e842d01e6 0x3dc17283ce80fb 0x3ce00689c507ea 0x6d406280d700fa))))) (q (q (q (q (w 0xebc0548205020a 0xc2c089802d0336 0x11c00082310782 0x36406e802f04da) (w 0x3ba016c02f1be6 0x364000802d013a 0x117c1c7402d81ba 0x23d203ec47b090e)) (q (w 0x148c15240a9862a 0x3de18882aa81bb 0x44e000802d01b2 0x401680eb0425) (w 0x4016822d0226 0xaac18e82b08227 0xb408980d9013a 0x40168f110002))) (q (q (w 0xb610d822c8003 0x111c1b582d10429 0x44e5ac800081b3 0x8142ed80d70869) (w 0x41b58df30336 0x44e089802f008e 0xe61b580390af9 0x160c0da8235192d)) (q (w 0x55c215848f03c6 0x82c28085170072 0x37cc2968485088e 0x66c06981130646) (w 0x78c25e40398002 0x82c05d80cf091e 0x44c1b58df30a5a 0x163205dc00101a6)))) (q (q (q (w 0x2b4c52a85b705ee 0x2ec556892d0036 0xe42b18c190a5a 0x34c0ac811301a6) (w 0x55c07981b48073 0x82c56e83e90a02 0x5c40818485088e 0xb446f9852d020a)) (q (w 0x9b4023819b0646 0x401c8113005e 0x1e603c88768177 0x158c29680a915a5) (w 0xe401780bb1832 0x163a017c0f50226 0x7f42e38cc30ca6 0x18a01cc18d0476))) (q (q (w 0x8640b3818d00fa 0x1043d5843f00ca 0x264203ec605064e 0xfec0178019045a) (w 0x181402084e108a2 0x16b2054c21915ee 0x6c05440bb890a 0x11d203ec00100fa)) (q (w 0x112c00582f508aa 0x63401c85510017 0x209a054c2d1035a 0xe5c374867d03c2) (w 0x1214223802d0a8e 0x6c0178af71be6 0x37ca067c0010152 0x111c06a40338066)))))) (q (q (q (q (q (w 0x33a06ac5f9090a 0x3a52019c07d0066 0xd41568259081e 0x9ac0ac802f0432) (w 0xce00080330152 0x20bc0c3829518f5 0x1ba42d483990d86 0x8b42038b710a9e)) (q (w 0xf9c10c802f0032 0x1384228849b006a 0x1043d5843f00ca 0xf9c5408605064e) (w 0x13840208451006a 0x28f409f407d8c0a 0x1ba44138a170a8e 0x15a40e881a48153))) (q (q (w 0x6c235839718fa 0x273c42780a902a6 0x209c4128a1713ca 0x37cc0168c0d0dd2) (w 0x1f40f586a1005e 0x1f40ac402d8066 0x1a044ca402d805a 0x293c6858d91041e)) (q (w 0xbc43e187850732 0x1224108805303ca 0x419b8c7d1152 0xce2db86f90286) (w 0xba203ec3650191 0x2bdc0af40a985fe 0xe400540cf8036 0x157c067800b831a)))) (q (q (q (w 0x112c18040cf85a2 0x63401c8ba505d2 0x33c37e846b06ae 0x1ba44138a1713ca) (w 0x33e788800105a2 0x1b0c5a080331d49 0xeec1df86f7052a 0x19a42d484f1030e)) (q (w 0x1cc452787110afe 0x279440089cf0f1a 0x209c412882f142e 0x101c1cc84e10dd2) (w 0x6a019c55f005e 0x278c079c6330382 0x4bc2fb803301eb 0xb40178f11019e))) (q (q (w 0x2e168800a8067 0xd5c054c18d0152 0x1a4406440cf88d6 0x150c04382468207) (w 0x50409b85870a0a 0x13a400e8c3d0662 0x419b891d05e2 0x9ec388401d84a2)) (q (w 0x394c47d82c5007e 0xd940eb80c90e6a 0x38c326801d0d22 0x26f412887ad0f9e) (w 0x28f4309802f1e22 0x1dec4cb89cf0036 0x209450489e3142e 0x1ba42b18827105a))))) (q (q (q (q (w 0x3d200ec02f1e22 0x10dc350801d0ac6 0xb4019802f1e22 0xe5c28188a8803b) (w 0x42af800b0036 0x3c443748827142e 0x33c4de4033805e 0x209c4f280010066)) (q (w 0xce0178f110dd2 0x30342a3869100f9 0xfe50b8a3d005e 0x2b341b685711be5) (w 0xfc2df868900d6 0x11ac1ab863304a2 0xcc2b189bd13c6 0x265c41389e50002))) (q (q (w 0x1ba441289cf105a 0xbc016801d1e22 0x31422585ea803b 0xe45a0818d084e) (w 0xb4412c8285007a 0x8f401782650002 0xcc09781788067 0x1384416899709e2)) (q (w 0x1c4c2bf87110cd2 0x5fc3748825139e 0x240254033805e 0x33e42da803d03ea) (w 0xbbc2c0812f04b2 0x27e438980330d22 0x209c13280e3055a 0x8f43748825139e)))) (q (q (q (w 0x74017802d02fe 0x2a00ec01d02b2 0x171c1a9400b8aa2 0xbc78889e2805b) (w 0xdcc016812c8067 0x18cc13a81670466 0x724084402d85a2 0x20944e7860d014e)) (q (w 0xd3470d82ab17f2 0x330c032800d0456 0x169c0cb848b096e 0x157c05d80110b56) (w 0x111c242800105a2 0x278a008c01d005e 0xb4008803981ee 0x46000802f003a))) (q (q (w 0xb9c0e3826d0519 0x342508df5046a 0x1b4c0ab842b01ae 0x25bc28085170262) (w 0xb4424284470022 0x4600e802f0002 0x13460c8cfb0405 0x1c442bf8669012e)) (q (w 0x94403c8f250d22 0x20944de8a17139e 0x2fe41888d07104e 0x18cc01787fb0732) (w 0x742b1800104ea 0x190c60c402d8022 0x158c01c403d803a 0x44016801d005e))))))) (q (q (q (q (q (q (w 0xce2b18032805b 0x22d44b7800f0019 0x9d4428803d13e6 0xb400e80010c66) (w 0xf62b180108073 0x3ac01e821313c5 0xcc01c802d005e 0x3ce2008c0110072)) (q (w 0x372016c011003a 0x3c4019c011003a 0xf63218039803a 0x6ec0ba83fd0049) (w 0x213c3888771031e 0x273c3c683830df6 0x28242b58a1713ca 0x278c6838827104a))) (q (q (w 0x219c188839917f2 0x175c008802f1232 0xf401c85230066 0x1740a4403383d6) (w 0x2bc443886790122 0x273c398884f1586 0x15ac2b689e5102a 0x209c4168825105e)) (q (w 0x36e447b8ad30546 0xbc48c88670886 0xb401985230022 0x562008c02d0c86) (w 0x964388866901fa 0x285c0b682ad13a6 0x20041308825139e 0x4410486e9104e)))) (q (q (q (w 0x440bc801d005e 0x1c4435281b0805b 0x99407182ad10e2 0xbc104801d04c2) (w 0x20944e78a090022 0x4410486e9005a 0x2d9c2944033805e 0xa843b687750256)) (q (w 0x1bc2bf82590cd2 0x1ae44e987110362 0xab43488871149e 0x2824130826501c6) (w 0x1e344e78827142e 0x7410486e9104a 0xbc274803303d6 0x440bc802d0022))) (q (q (w 0x2eac09e8288805b 0xa8c1378001066e 0x44132801d04c2 0x191432382ad005e) (w 0x1ba4417873104c2 0x8f4017801d0412 0xb72019c011005a 0x21c452783bf0056)) (q (w 0x6c2015c265055a 0xac13282ad10e2 0xa8c10480e30a0e 0x44132801d04c2) (w 0x2bc42548179005e 0xb411e80330532 0x282440a89cf0e62 0x1ba44168825105e))))) (q (q (q (q (w 0x82400e826104ca 0x1c4a008c011005e 0x38200ec587074e 0x18cc29885490a82) (w 0x8e426e402b8022 0x94c3fc402d8752 0xb400880d9024e 0x474129402f8002)) (q (w 0xac017856313c6 0x1bea015c3210022 0x285c4f28a3d05fa 0x278c413856d0ad6) (w 0x6c00083370dd2 0x117c21c402f95ee 0x664253800d1a62 0x121405d854d1d06))) (q (q (w 0x44168855f1482 0x111c000832106d6 0xfec04180e08067 0x20ec3f68ac50b9a) (w 0x4409280330df2 0x440578af70036 0xae1da802b005e 0x38429880fb0561)) (q (w 0xb5419080110056 0x4fc473402b8022 0x28f40088a7b0a62 0x96c72e8827142e) (w 0xac0f580110d42 0x1722015c011015e 0xbe1b5814b0756 0xce000856301b1)))) (q (q (q (w 0xfda01cc01101c1 0x51c2758a6b079a 0xfc4006832b0b5e 0x1be401c819309c2) (w 0x44168882713ca 0xac0f98033005a 0x3ac2019c00106d6 0xac01980398022)) (q (w 0xdcc11982e88067 0xf6000818d02ce 0xd94081801105f1 0x273c416899714f6) (w 0x209c50b8a3d104a 0x26f44f182510dd2 0xac00880df0ac6 0x4416a8033007a))) (q (q (w 0xf633488d28067 0xce0088033015d 0x6142af8b8313c5 0xac00880e105aa) (w 0x252a01fc0330036 0xe2025c10303a2 0xcc00d802b09f2 0x440774039807e)) (q (w 0x269c0de8952807f 0x12c6c8839d0736 0x1eec1a48f071e2a 0x12240db82f10302) (w 0x273c51e82110b9a 0x27944008815132e 0x209c4168825142e 0x277c4f186e90286)))))) (q (q (q (q (q (w 0x6c57b8039007e 0xac00083370066 0x1ac04b805e8003 0x331200dc5bf06d6) (w 0x16fc16881c703be 0x125425a81e28057 0x112c11d81fd1642 0x51c030403386d6)) (q (w 0x4404e80008073 0x154408d81e28003 0xcc2be82f5040e 0xce2df802d05a2) (w 0x2e00583730151 0x8cc41084a505d1 0x4027403f86e6 0x48478240018022))) (q (q (w 0x330c1688acd069a 0x12e00082668023 0x602026c001054d 0x12c0268c0517ca) (w 0x111c2428598809f 0x176190859101b6 0xb5400080d30a5d 0x176000805d04fa)) (q (w 0x2c3c644847b0245 0x182423b405f890a 0xd2c3df855108b2 0x231c30c81cf04be) (w 0x1fa44db87ff1552 0x25b4209841109da 0x11454180b30e66 0x121402f827f061e)))) (q (q (q (w 0x26413885b501b6 0x7c18282970642 0x4025804d00ba 0x7141a385d280bf) (w 0x16241b487690f62 0x1fa411082250446 0xd9c0348d6b0c32 0xb842738803108e)) (q (w 0xc1400f805f04fa 0x16d40f5805d052e 0x4d41cf809904e2 0x30cc2a8405d8002) (w 0x19a407084e102de 0x11e43c9899700ae 0xe7c2da834f04f2 0x32c13f40578002))) (q (q (w 0xc4c50b827901da 0x2ea44cd87f70616 0x15c14b8305003e 0x413881d5073e) (w 0x1054719827e80af 0xc4c2ee859104f2 0xb7c3fb801f0616 0x9f427387af1186)) (q (w 0x17415e81d500ae 0x16d409a8099073e 0x28202bc00104e2 0xc842a08c8909d6) (w 0xd2c2a880ba80bb 0x2aa430c81cf08a6 0x25b43f489b70ffe 0x16d402e830f008a))))) (q (q (q (q (w 0x116000804b04e2 0x13f425c847b0871 0x9fc302854114f2 0x544022827d1ac2) (w 0x3a0c0cc819103c6 0xaec5208b5703b6 0xdac16882710642 0x2c00f8305052e)) (q (w 0x364438c40458002 0x1426e87c3071a 0x186c0df83fd043e 0x212466e896d0c32) (w 0x265c50b88010012 0x11415e8ba90fee 0x2c14b8305003e 0x13413885b500ae))) (q (q (w 0x27fa002c0010096 0x40258297003e 0x9fc0eb898e808b 0x4340888b0f048e) (w 0x30d433486830d0a 0x1f6c2b1813508e2 0x13a42da80990da2 0x15e000804b009a)) (q (w 0x1504644849d0245 0x15c2bf80e1161e 0x14138832101b6 0x11c10240578002) (w 0xc2413c80c50196 0xb7c3c7830b0626 0x2641cf81d50f5e 0x13a409a82710b6a)))) (q (q (q (w 0x402b82bd000a 0x305422b8c3480bb 0x1a0c34287db17ce 0xd9c23882e10fd2) (w 0x17413e85810132 0x158c2748057057a 0x1413885b5026a 0x15e000804b009a)) (q (w 0x13ac644840919cd 0x1654190854114d6 0x17e292827c80bb 0x9e40f180e100ba) (w 0x29045ab81db0332 0x176000836b05a2 0x664032849915cd 0x342d780070842))) (q (q (w 0xdac01681f302de 0x32030c19309c2 0x9421087830a6e 0x186c1fd83fd0892) (w 0x285c4008be712da 0x2ea446187f70592 0x18414b8305003e 0x13840c982d30086)) (q (w 0xaf41b583370b6a 0x12c02684e904e2 0x1364039400d8002 0x7cc01683230272) (w 0x3b2021c0e106d6 0x10c14b83051496 0x17415e800d04fe 0x4002827100ae)))))))) (q (q (q (q (q (q (w 0xe46ec8b7a801b 0x1c26384bf0b26 0xc8c5ae8f4900e6 0xb4270836b05a2) (w 0x148413f82d5005b 0x2ea201cc00104fa 0x66c1e9838d1a46 0x415e836b0646)) (q (w 0x10c29282788087 0x160401c8297003e 0x15c02e800d04fa 0x160008271000a) (w 0x12c182801f1ae1 0x2a0425c400d8002 0x10422883e71522 0xe62708605006a))) (q (q (w 0x21142af8799055d 0x4d41ae88ad1aca 0x10e000804b053e 0x2c22009c0130175) (w 0x20d416e879702d2 0x157c0ce89eb0d06 0xe40ec80430026 0x2642798447090a)) (q (w 0xd7413885b50a0e 0x12c002829f026a 0x9dc12340138002 0x340419e819f03ae) (w 0x16243cd884719e6 0x16417088350b16 0x9f4273809906ce 0xd7413885b50026)))) (q (q (q (w 0x1414f81350726 0x4e000804b009a 0x14140e280e9195d 0x1dac0eb83fd0356) (w 0x2dc11f82470676 0x1a142c387d10e62 0x359441d883f0d06 0x320416782cd033a)) (q (w 0x16d4279856309d2 0xa7c09a839306ba 0x15e025804d0002 0x67432a82b71581) (w 0x614302855f0aa2 0x147a02cc00109c2 0x2ec2538d0f1892 0xb7202ec447090a))) (q (q (w 0x6744d286830312 0x1640ec805d0abe 0x141c24284470086 0x9e402b839306ba) (w 0x4d4006827103d6 0x14009825b053e 0x9f2021c0010096 0x4c13c80431c56)) (q (w 0x1414f82710b6a 0x2c22009c001026a 0x1a0c3cc87a70922 0xb8c688878f0f22) (w 0x74c1c9835d0a1a 0x414f8271057a 0x11743a540438096 0x272420c82cf050e))))) (q (q (q (q (w 0x140c3f68ac505c2 0x184c5fd8847108a 0x1eec13e84e7001a 0x6a41a0856d0302) (w 0x12c00082710b6a 0x16241234057809a 0x6dc02b80598b16 0x9f40e983410ada)) (q (w 0x13413885b50352 0xf9202bc0010096 0xa0c19d845d07fa 0xb8438187c3059e) (w 0x20ec41e883503ee 0x35944f586830b16 0x343098057033a 0x6a414f81d3026a))) (q (q (w 0x9f427382710b6a 0x36025804d0002 0x4d400280e30085 0x10a2021c0010026) (w 0x27ac58482f30a72 0x27943cc87a7108e 0xb8c08b878f0f22 0x4d41c9835d0a0e)) (q (w 0x9e418c827103a6 0xaf4002829f0086 0x15e000804b0026 0x4c15e80050019) (w 0x91a006c00100ae 0x2b140a281b70832 0x211c426864d0ad2 0x160402d8d671aca)))) (q (q (q (w 0x9e402b827d001a 0xaf41a081d30086 0x16d409a83930026 0x134002829f04e2) (w 0x2112006c0010096 0xc1400f80e503c2 0x1214223800b052e 0x4e000804b04e2)) (q (w 0x340401080230ba1 0x1b444f280090592 0x2114327864d0fda 0x16d45278d77108e) (w 0x12c2b184e903d6 0xb240e289b48043 0xd9441d84f30fda 0x12c32781d71a02))) (q (q (w 0x315c66b4043809a 0x8fc123876b0086 0x16d413f830f03b2 0x161400c80010096) (w 0xb6c00980210b0e 0xa7c13885b503d6 0x66000800d000a 0x9c42da82db0025)) (q (w 0x4e000800d000a 0x25c2ee86d900cd 0x21143198ac501f2 0x158c5278d77108e) (w 0x1ecc29940218096 0x10dc0108587047e 0x42da80e30a0e 0xc1c06280b88043)))))) (q (q (q (w 0x211c422879101f2 0x2692021c04b149e 0x34041b2883b0276 0x10c2c38247036e) (w 0x7c3418021061e 0xb6c0ea8d110cd2 0x4c27485630a1a 0xaf41a081d30352)) (q (w 0xa7c13885b50032 0x134025800d000a 0x1b40a740198002 0x14143ac80e7022a) (w 0x30d43c4802303d2 0x1cc416480491a02 0x1b444f287ad0012 0x2134327864d0fa2))) (q (q (w 0x293c6bb8847108a 0x12c026856309d2 0x860c5804a8013 0x1cc428280e7029d) (w 0x20ec41f83fd0fa2 0x75c2c68cd7004a 0x8fc03782470f12 0x1342b1802109d2)) (q (w 0x161c2c281d90096 0x16d412d82db0012 0x7ac13c8337053e 0x1413886a10002) (w 0x40098019001a 0x13 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,856754248177764807157875908627),(2,16175120577),(3,14832476251),(4,132506587947177),(5,132506923262042),(6,16175120570),(7,8707921666915002081467),(8,1058458075370315866),(9,132506587947098),(10,127008023060570),(12,132506587947161),(13,589330793994208438341156167848),(14,25636331551),(15,128658296471663),(16,3394493677626955374617),(18,218257487716356),(19,2676405244245996999466964391531119177660170330),(20,37783101119885884734767145),(21,1058472918575816867),(22,596758130743916067140326858843),(23,1058452578013503647),(24,581901642047724732904847515738),(25,1058472918978617434),(26,1085478024403820697),(27,72846340961481333786484887),(28,72845971932016568826011738),(29,12765561280206010441799),(30,1058456975657164911),(31,71939757254720103755653210),(34,128658296258652),(35,13423149193),(37,124),(38,5),(39,213330757779515),(41,1842014031989407748),(42,58337570387655563754094628),(44,215510655098926),(47,14362279961),(49,72846267097938897615003801),(55,222656339492894),(56,14353287321034642956334),(58,8671010164368402096218),(59,36270984673224758609068055),(63,1085494518219350209),(64,8523364146487502528681),(66,210019606790254),(68,1098984423226056857),(69,8781708652006201696422),(70,8892393620598915866782),(71,195720653922377),(73,563009333156831294),(76,12483231795),(78,1892504),(79,594282251772249033503505850458),(81,563012082137260036),(82,1040455773166575785),(83,71032583247635570348015706),(85,124835685178590150712451162),(86,72846488553457668358480048),(93,120960709115994),(94,106663500783765),(95,508966135480573993),(96,8892199935573134213210),(97,14647196729718325272580),(104,14500744182781242916868),(105,110513871986841),(106,8892371093250769100890),(109,8892199940523017183385),(112,1638552),(121,72846303932872551081943149),(124,126039298403474342845071451),(127,7932969247588931018900),(128,8560118007651766681736),(133,14430027866),(140,596759038766626497054127767718),(143,8892389103801457688732),(148,873801142919979098),(151,1085494518219350169),(152,14429634650),(153,14094942881494627917931),(154,12483231802),(156,122059750908057),(168,14966702170),(169,8892389116448458743961),(171,134705678311631),(176,596759038729742035899320328348),(179,1058464122482819162),(181,8633977012399490392114),(187,8633923006042299736218),(189,7084396503850697474218),(190,563012081935900676),(192,1747438439814627332),(199,107598382784732876981469212),(200,950360687787573338),(202,131407411994782),(206,864793391090483292),(208,945901042579088887864721915908),(212,8389410893),(215,14463904740580815929374),(217,4746658321256524306631940568727642),(218,7932973751188759773337),(219,1769956437951479812),(221,1783467236833591300),(222,118488825292099363151396894),(224,72846488553457118199939240),(226,1315075283132653602),(230,8892371081156140965997),(233,56629211291689),(235,1769983380348436484),(240,8458314513573406986869857877508186),(241,113262651236539),(242,1823999633479925764),(243,122608365813934),(244,1805985234970443780),(246,936835044424278106),(252,8781708649256080195674),(253,116010826104984),(254,1058449279075770522),(255,8781690634857772032165),(258,106113140965512),(262,213860246470686),(267,6044430441341785766748164249305132),(268,1085494517279563929),(283,1058459173606678686),(287,217708537167902),(288,131957301805228),(289,33854018603831621241389086),(290,1342130966160039973),(291,215509513912350),(292,71939609631197679930515607),(293,14430134434),(294,8892371081157147959449),(295,72846525442442215747297433),(299,563010432668459068),(302,1751936541212688388),(310,131957033337000),(312,15436021862),(316,10201530392),(318,14362280022),(319,13422755912),(325,16108011640),(329,16107110512),(331,15704457322),(334,96718677547956825762406441),(335,12885884992),(340,1058472920455176358),(350,11275272232),(357,105565532782744),(362,1753240),(363,563010433809367131),(365,12885884991),(366,3505286745255513014302),(368,1896133098921017394),(373,103366442385556),(376,22971952030670855201849348),(383,1058467421017694298),(386,15704457325),(388,170428262039574),(390,4612194985664594944073),(391,13422755909),(402,8670960609377526235226),(405,8892267489018124410989),(410,15704457315),(412,948299853193923863182257569851),(413,36270652577777240387076114),(416,563006582632587305),(440,990907380635557978),(442,999914579554418778),(446,13691789501),(470,12886466746),(471,1044962121572835496),(485,208915598811213),(493,1603343594650181673),(503,1044962121572966568),(538,8892299023562438852761),(541,1513254010252492869),(543,110512261275801),(547,14430134362),(549,14161297498),(554,129206375243866),(561,131957099790447),(564,113813078171738),(565,208922913775708),(568,6862729287854954627154),(573,14832738394),(578,14967038042),(579,14966972506),(582,14966579290),(583,968389382431424665),(587,573098978458700963815260915874775360036868),(592,968380583385440407),(605,734173611150237787),(608,846771849044107412),(612,14899871777),(616,14362280009),(634,215511863255070),(640,73752998392171762340552857),(646,12886278201),(663,13422755927),(671,8117423179728046776410),(680,14832468058),(683,8191345267310241005658),(695,70126220663077806273192027),(696,589330793994208438342028583065),(705,8855513644348212781243),(710,563009333626626098),(721,2877989341114730266628),(783,563012082405695556),(786,8560221605838170955929),(816,71939757254703061325463722),(846,1085473625820438681),(872,231453774987314),(897,227054654545955),(920,3547457),(932,129660910084843282132140099),(939,3219739),(943,563009331411771418),(948,3219749),(959,3186987),(960,3219755),(968,3449143),(971,3383611),(972,3416379),(974,3383643),(976,210014304919631),(982,3416411),(984,3219787),(990,8523301091693531832484),(1000,3449173),(1001,3449175),(1003,1085479673335890104),(1010,1098984424501346468),(1014,3449189),(1024,3416427),(1026,3481963),(1034,3481969),(1041,11806767423241975103520),(1063,208915598417965),(1064,1062978720179380399),(1066,106115489988761),(1081,72845935029516825112469657),(1093,210012559908895),(1104,25636356155),(1108,195720318378052),(1116,1724912745901768726),(1203,62129588224062),(1207,1040453574143393993),(1208,25636487227),(1209,106115624296602),(1215,71637525696214962529476771),(1216,8781708649255677542556),(1221,1396163717603147801),(1222,3481957),(1237,1630365194897940522),(1255,3383679),(1264,15348659458699113726002),(1266,3416445),(1269,1711436584052072507),(1276,25636233278),(1281,7018411948854286449054533474811925),(1286,1040453574143320214),(1289,508967238280806459),(1291,3416421),(1314,1711436585461358651),(1319,25636356161),(1322,563010433809350718),(1336,8892199941622528811161),(1344,14832672962),(1346,130307833176236),(1357,208915598762076),(1368,196819762864198),(1369,210563725279268),(1378,3449191),(1379,208919893876827),(1382,104466222637210),(1383,563012083210747952),(1394,860288694569083016),(1400,13577312604387119996969),(1410,25636298783),(1412,172627352576026),(1430,132507192058014),(1435,1396176911138701359),(1440,132507057873052),(1446,1085498367852478669),(1453,4612172457770786414651),(1470,8892402629444485013660),(1474,1071985916682657955),(1490,846779546229661850),(1500,210014305083451),(1508,195720318099492),(1513,210014103625815),(1522,208915598368813),(1526,1630365194897940554),(1538,208915598368797),(1545,134705074331846),(1562,1558297154291458074),(1566,210013633863759),(1572,10403119255),(1579,209464213651524),(1580,132505916743840),(1588,9002857882568084365460),(1594,210012828524609),(1602,869298094524989593),(1638,7896035213850658939016),(1643,208915598770267),(1644,563012082405703748),(1661,25636511791),(1664,208915598417949),(1687,11476992165),(1688,10403119253),(1708,4612172461069388365874),(1712,495455339551580233),(1715,563009333357977659),(1719,8560329682881567023240),(1720,563010433809129531),(1723,563009333358198849),(1734,1085498367919579337),(1765,8781708641010212880551),(1768,1558314196654440474),(1771,72846488553457668425375913),(1805,105565935427742),(1817,1085488469965807769),(1837,122060555935897),(1851,1711499815500619836),(1889,71939794188743397875146910),(1890,8781713157804248031390),(1956,1085489569477435545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2473926 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2b143d6803b0bb1 0x30f43418847108a 0x1c406388b88047 0x840db8181048e) (w 0x6a4011839903aa 0x74c18c84e90ac6 0x4c00482bd0682 0x9c42da801904f2)) (q (w 0x12c0268005053e 0xd5c17640098002 0x61c36a81c7077a 0xe42ab82950e62) (w 0x2a04361884d199a 0x1ec24384c507ce 0x189412782db010a 0xc9c03180350082))) (q (q (w 0x9fc30284e105a2 0x2413e801f1ac2 0xa7c006800b060a 0x4e0008271000a) (w 0x1342b5856d036d 0x4c16a40198096 0x16410b40138012 0x15b400c81e50f0a)) (q (w 0x2ac2010c04b009a 0x11ac41d8ac50a12 0x74c0d48021008a 0x7c00982bd0682) (w 0x16d40058297060a 0xcdc002829f04e2 0x12c004827d001a 0x1cc441140138002)))) (q (q (q (w 0x21340c3829518d2 0x333405680bd0da6 0x2d045be8161149e 0xb6c03d862507ce) (w 0x18c01a8041087e 0x11400682d1064e 0x9fc3028005053e 0x4c2c085630a42)) (q (w 0x12c000800904fa 0x7e004866905aa 0x2b3408a815b0761 0x1d6461a81070136) (w 0x7a417087ad1bae 0x211c42286330c9a 0xb5c1ab836306ca 0x181400f825717a6))) (q (q (w 0x138400683370b6a 0x114138852104fe 0x9f400985810ac6 0x4002829f0012) (w 0x9f2006c04b009a 0x144200fc00118ea 0x1f0c0b2845b082e 0x14f40eb8053048e)) (q (w 0x1eb466b8d01186a 0x211c42287d313ca 0x74c0d48023003e 0x184c00682bd0682) (w 0x13bc2c08563008a 0xa7c004827d0026 0x13413885b5000a 0xf62002c0010096))))) (q (q (q (q (w 0x1e3c15989e5158e 0x31406b8309086a 0x12c191819b040a 0xdf415c8c848013) (w 0x4e42d584df0aa2 0x27424283230336 0x21cc0a8400d800a 0xc8c2708f491c66)) (q (w 0xcac08f816a8027 0x137c23d85a7091a 0xdac1bf837d0132 0x4c02380c110aa) (w 0x9f40028323049a 0x2740258001001a 0xeb408c400d800a 0x2cb40058ec5046e))) (q (q (w 0x114c3a44013800a 0x6ec2af80250176 0xa74680846b0d9e 0x285c398883d13c2) (w 0x6a43f887f3131a 0xa5c18283351152 0x128424785e70026 0x10b421580d7006e)) (q (w 0xaf40858131081e 0x35418782db0a1a 0xa7c002812f088e 0x4025804d001a) (w 0x2d040f68d668027 0xa7c00581c1026a 0x12c002821909c2 0x64123400b8002)))) (q (q (q (w 0x27e4445829d0d02 0x1fcc4e78731010a 0xb6c13e829f0fd2 0x662e680010096) (w 0xa5c00c8c5708d5 0x66000804b066a 0x1a0433f858b0b45 0x140c52a8d771ab2)) (q (w 0x139c14f801907fa 0xcd414b82db04fa 0x2c000804b009a 0x86415e80f30a1a) (w 0x4009800d000a 0x4c13e852f0096 0x2e002809d0002 0x73c1548ec30491))) (q (q (w 0x2c102800901ae 0x4d46c680470b7e 0x73434486330036 0x12c0008305000a) (w 0x9fc2688005013a 0xc1434486331b1a 0x36a004c001000a 0x11c21a869d0752)) (q (w 0x1fc191810501fe 0x10d2006c19b000a 0x29c4159804715ca 0x1bfc1ab8c8507a6) (w 0x2c428287d11076 0x1fc0cd830f001a 0x13a4002809d0646 0x12c004800b0ac6)))))) (q (q (q (q (q (w 0x79c3eb40098002 0x2c344802d169a 0x21cc7a485f7049a 0x9fc270819b18b2) (w 0xc8c004827d0a42 0x360008005013a 0x19a41e9836b08e1 0x2a140468d8d0306)) (q (w 0x1c2bf800d066a 0x9fc62c85f71e92 0x27429083230336 0x9f400584e9000a) (w 0x2112003c0010012 0x260258a4f01f2 0x90c41d8791166d 0x4d404c819d13d6))) (q (q (w 0x158c00285d70d42 0x12c003829f0016 0x55c280400d8002 0x161c0068571001e) (w 0x1434004857f0b0a 0x18ec2df868902a6 0xa7c0058633060a 0x12c0038005013a)) (q (w 0x1b342e640098002 0x54c121850d166e 0x1c2eb86a10c26 0x4002812f061e) (w 0x344548296801b 0x161c41d87ed0f22 0x35dc37c8a550b0a 0x158c097830f0012)))) (q (q (q (w 0x1404e829f0016 0x12c000800705b6 0x9fc10c80f28013 0x2413e85210126) (w 0x274003800b05b6 0x16000804b000a 0x1e00280010525 0x2600280010515)) (q (w 0x12c003830f0c3d 0x190c025400b8002 0x2c140d0400d800e 0x12c026883b108e) (w 0x34c04e400f800e 0x130412040138012 0x18ac6b78455017a 0x10fc31881f91302))) (q (q (w 0x9e410f8041064e 0x1e443cb898b067a 0x35c441d88350cd2 0x4d404c8a4506ba) (w 0x9f42ff800d0b7e 0x14009829f00ea 0x1c02580010012 0x1be42af80308033)) (q (w 0x24015844b001a 0x2b9470d401b8096 0x11ec2a880110202 0x273c527857f014e) (w 0x104193801b106a 0xac225829f0bfe 0x1d416a80090002 0x400982db0032))))) (q (q (q (q (w 0x429740138012 0x9f404f80e08033 0x2400280010032 0x27940c786fa8037) (w 0x15b442388450fda 0x29544b8801f8ad6 0x12c1cf800d03d6 0x1d7c0b482dc8043)) (q (w 0x6400d829f1ace 0xc3c010867b0cf2 0x12c009800d026a 0x29a00cc0070002) (w 0x9f42428167007e 0x112c2df86690a42 0x6e00480010056 0x6c52a801f0e21))) (q (q (w 0x64187803305b6 0x340f5801304fe 0x4e00480010096 0x2c241a1835f0451) (w 0x27e427a84970f02 0x25c44508703003a 0x2641cf8b5b19f6 0x20ec41a89cf0f2e)) (q (w 0x4d4274856319ae 0x12c009800d0c26 0x660008007009a 0x34c13c80a500bd) (w 0x6e00480010b7e 0xa7c63a808104f9 0x20d44e780190036 0x24009800d19ae)))) (q (q (q (w 0xa00cc04b0002 0x1ec406881c500a2 0x6f428285bb0ed2 0x9fc1878bc90016) (w 0x1e7467d801d0032 0x1fb43e88815139e 0x335c41d883d106a 0x184c00984e90ac6)) (q (w 0x134025800d03d6 0x22009c001000e 0x10ec2ea4019802a 0xc0c0f881ef0d62) (w 0x1c0c2dc80770612 0x1fb43c886d1102a 0x3c3e2883d106a 0x2c143d0820d0342))) (q (q (w 0x190c15e80bf09ce 0x4003839f0026 0x6ba007c04b009a 0xc24181810f03e2) (w 0x6dc11480cd0686 0x30145f2877f04ba 0x16e42dd83cb009e 0x1b444f28799102a)) (q (w 0x211c42288490f22 0x2fc04c839f001e 0x184c00c827d09ce 0x4d43218013057a) (w 0x12c0268007086e 0x114c6e5400f8002 0x19a44b78dd10116 0x2fc4fc857f092e))))))) (q (q (q (q (q (w 0x2641cf88a112e2 0x4d400982bd0a0e 0x20d43ce89cf1076 0x24321800f19ae) (w 0x1c000804d0096 0x640be827c8033 0x1c026804b001e 0x9c0da400f8002)) (q (w 0x24002819b0646 0xebc02383ef01c2 0x14004801304da 0xd7428680288033) (w 0xaf400c829f0726 0x12c0008013026a 0x3c13f84d1000e 0x1c341a140198002))) (q (q (w 0x6043c2830d048a 0x1bc19d8095016a 0xf6c5e48505041a 0x1f443cb85850b0e) (w 0x16ec05180bf0fda 0x20ec41a86cd0b72 0x13a42b18cd70016 0x3c13f830f0032)) (q (w 0x4c15e8613026a 0x13402580070c86 0x24019800f8002 0x2e1411c83248033) (w 0x11ec16885bf0cc2 0x14fa00dc0090022 0x19a40ca8acf06ae 0xa8c008847b0036)))) (q (q (q (w 0x1c0258013057a 0xec2008c0010012 0x90200dc1511cb6 0x18c4094845512fe) (w 0x214411c8ba503f2 0x2400282d10b7e 0x5ec17f801a803b 0x1a5400e401b85a2)) (q (w 0x1544053401d8012 0x8cc11d82cb03f6 0x5440bd801b1a5e 0x14340148357003a) (w 0x6414f8011071a 0x3c1688013057a 0x4600080070096 0xbc62480890975))) (q (q (w 0x304c125801703fa 0x9f4212896f141a 0xdac051857f0b02 0x24008800f0026) (w 0x1c026804b0002 0xefc2bf84c8802f 0x132c16d850d1aee 0x5c14f82a315e2)) (q (w 0x20f441f88150e62 0xaf4008856319ae 0x402586430026 0xf41864017800e) (w 0x2d4501800308a6 0x6f419d87570f62 0x1e742b7850519f6 0x2743e88815139e))))) (q (q (q (q (w 0x20f441a85850b0e 0x28c2dc85bb1076 0x2c274856319ae 0x9fc1368011061e) (w 0x184c0078337002e 0x12c00386430026 0x1402680090002 0xc00082968007)) (q (w 0x11642518a128017 0x2f941b080530f86 0x27941f1847d1cee 0x211419c8a5512ce) (w 0xcd42318bb9073e 0x1c000800b000a 0xc025804d001a 0x1fa42af80aa801f))) (q (q (w 0x7840478cd9108a 0x54242827f061e 0x1c2318335088e 0x4006804b0016) (w 0x460018009000a 0x25cc0d9846903c5 0x5443698d3106ea 0xdac3de87e505d6)) (q (w 0xc8406981910bfe 0x7fa009c0090006 0x17041b8841f0b06 0x71c0bb85510252) (w 0x34c0c880130396 0xc190836b05a2 0x4d42978009000a 0x4008827d001e)))) (q (q (q (w 0x39dc2b682f08013 0x14025804d1536 0x4ca008c00b0006 0x20f441a8805139e) (w 0x6a402a81c30022 0xcd41da8009057a 0x2c003800f026a 0xc000804b001a)) (q (w 0x89c0d18ab28013 0x7940bd878504d2 0x26ac1ab8365043e 0x2794400884f1cee) (w 0x29544b3884508fa 0x2414f82db010a 0xcd4007813505a2 0x2c006800708c6))) (q (q (w 0xc002804b009a 0x30c2c640098002 0x20f4402833517da 0xe942c3823f19ae) (w 0xb5c2c2856314aa 0x2c026800908c6 0x4003800d0096 0x50006)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h27 h42 h44 h50 h52 h58 h59 h61 h63 h64 h90 h91 h106 h112 h114 h123 h125 h128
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
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u26 := (R u90 Z1269 90)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473926 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R u1 Z15 1),(R u1 Z15 1)⟩,Z983,(R u50 (R u42 Z1707 42) 50),Z2690⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3936,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1142 71),(R u6 Z1918 6),(R u63 Z2821 63)⟩,⟨⟨(R Z577 u108 108),Z4045,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R u27 Z1344 27) u59 59),(R u42 Z2122 42),Z3201⟩,⟨(R u71 Z730 71),(R u90 Z1520 90),(R u63 Z2394 63),Z3519⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3839,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1013,Z1777,Z2730⟩,⟨⟨(R u65 Z402 65),Z3968,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1178,Z1958,Z2859⟩,⟨⟨Z616,Z4098,Z616,Z616⟩,(R u90 Z1412 90),(R u44 (R u42 Z2225 42) 44),Z3320⟩,⟨(R u1 Z795 1),(R u63 Z1549 63),(R u112 Z2465 112),Z3613⟩⟩,⟨⟨⟨Z187,Z3880,Z187,Z187⟩,Z1057,Z1831,Z2762⟩,⟨⟨(R u90 Z459 90),Z3991,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1213,(R u71 Z2000 71),(R Z2907 u128 128)⟩,⟨⟨(R u6 Z650 6),Z4134,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1452 u61 61),(R Z2300 u61 61),Z3380⟩,⟨(R u50 Z852 50),(R Z1613 u64 64),(R u121 Z2528 121),Z3668⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3914,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),Z1881,(R Z2801 u114 114)⟩,⟨⟨(R Z526 u91 91),Z4020,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u90 Z1306 90),(R u112 Z2054 112),(R u121 Z2973 121)⟩,⟨(R u7 Z694 7),Z1491,(R u42 Z2334 42),Z3469⟩,⟨Z931,(R u1 Z1653 1),Z2623,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,Z989,(R (R Z1743 u106 106) u114 114),(R Z2694 u114 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3945,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1150 71),(R u6 Z1925 6),Z2833⟩,⟨⟨Z584,Z4080,Z584,Z584⟩,(R (R u27 Z1348 27) u59 59),(R u44 Z2175 44),(R (R Z3208 u125 125) u128 128)⟩,⟨Z745,(R u90 Z1526 90),(R u63 Z2399 63),Z3550⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3860,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1027 u5 5),Z1784,(R Z2747 u125 125)⟩,⟨⟨(R u65 Z409 65),Z3972,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1190,(R u7 Z1968 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z625,Z4104,Z625,Z625⟩,(R u90 Z1416 90),(R u44 Z2232 44),Z3328⟩,⟨(R u1 Z806 1),Z1562,(R u112 (R Z2483 u108 108) 112),Z3617⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3884,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1069 6),(R Z1847 u108 108),Z2767⟩,⟨⟨Z481,Z3997,Z481,Z481⟩,(R u57 (R u27 Z1231 27) 57),Z2005,(R Z2911 u128 128)⟩,⟨⟨(R u70 Z664 70),Z4138,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1466,Z2307,Z3386⟩,⟨(R u90 Z876 90),Z1621,(R Z2537 u114 114),Z3691⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3920,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1110,Z1889,Z2806⟩,⟨⟨(R u44 Z543 44),Z4027,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u90 Z1315 90),(R u57 (R u42 Z2070 42) 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u7 Z701 7),(R Z1506 u26 26),Z2339,Z3489⟩,⟨(R Z950 u91 91),(R u65 Z1673 65),Z2639,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,Z995,Z1749,(R Z2699 u114 114)⟩,⟨⟨Z368,Z3953,Z368,Z368⟩,(R u71 Z1156 71),(R u70 Z1941 70),Z2839⟩,⟨⟨Z596,Z4086,Z596,Z596⟩,(R u27 Z1382 27),(R Z2196 u59 59),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u112 Z772 112),Z1537,(R u112 Z2410 112),Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1037,Z1795,(R Z2752 u125 125)⟩,⟨⟨Z421,Z3976,Z421,Z421⟩,Z1196,(R u7 Z1976 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z632 u69 69),Z4110,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1420,(R u44 (R u42 Z2239 42) 44),Z3339⟩,⟨(R u65 Z824 65),(R (R Z1585 u91 91) u127 127),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3627⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3901,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),(R Z1851 u108 108),Z2781⟩,⟨⟨Z496,Z4007,Z496,Z496⟩,(R u121 (R u90 Z1249 90) 121),Z2038,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z674 70),Z4156,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1478 u125 125),Z2317,Z3425⟩,⟨(R u27 Z903 27),(R Z1635 u128 128),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3710⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3928,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1120 7),(R Z1900 u69 69),Z2810⟩,⟨⟨Z556,Z4034,Z556,Z556⟩,(R u90 Z1319 90),(R u121 Z2102 121),(R (R Z3102 u108 108) u123 123)⟩,⟨(R u71 Z714 71),Z1511,(R u112 Z2358 112),Z3500⟩,⟨Z956,(R u65 Z1681 65),(R Z2645 u123 123),Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3832,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1001,Z1763,(R Z2721 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3959,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1170,(R u70 Z1949 70),(R Z2854 u127 127)⟩,⟨⟨Z609,Z4092,Z609,Z609⟩,Z1392,(R (R Z2219 u108 108) u123 123),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R u112 Z781 112),(R u63 (R u27 Z1541 27) 63),Z2419,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1045,Z1800,Z2757⟩,⟨⟨(R Z442 u26 26),Z3982,(R Z442 u26 26),(R Z442 u26 26)⟩,Z1204,(R u71 Z1993 71),Z2895⟩,⟨⟨(R u6 Z642 6),Z4127,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1433,Z2283,Z3373⟩,⟨(R u65 Z834 65),(R Z1609 u64 64),(R u57 (R u50 Z2496 50) 57),Z3645⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3906,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1093 70),(R Z1874 u5 5),Z2788⟩,⟨⟨Z513,Z4011,Z513,Z513⟩,(R u121 Z1261 121),(R u112 Z2045 112),(R u121 Z2942 121)⟩,⟨⟨Z682,Z4162,Z682,Z682⟩,Z1483,(R Z2326 u125 125),Z3446⟩,⟨(R u27 Z916 27),(R Z1639 u128 128),(R (R Z2615 u52 52) u59 59),Z3735⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3932,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1127 7),(R u6 Z1909 6),(R u63 Z2814 63)⟩,⟨⟨Z570,Z4039,Z570,Z570⟩,(R u27 Z1324 27),(R u121 Z2109 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z723 71),Z1516,(R u112 Z2369 112),Z3510⟩,⟨(R Z977 u52 52),Z1687,Z2680,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3805,(R u1 Z16 1),(R u1 Z16 1)⟩,Z984,(R u50 (R u42 Z1710 42) 50),Z2691⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3942,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1144 71),(R u6 Z1920 6),(R u63 Z2823 63)⟩,⟨⟨(R Z578 u108 108),Z4046,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R u27 Z1345 27) u59 59),(R u44 (R u42 Z2128 42) 44),(R (R Z3205 u125 125) u128 128)⟩,⟨(R u71 Z732 71),Z1522,Z2395,Z3521⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3854,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1019,Z1778,Z2736⟩,⟨⟨(R u65 Z403 65),Z3969,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1181,(R u7 Z1962 7),Z2862⟩,⟨⟨Z618,Z4099,Z618,Z618⟩,(R u90 Z1413 90),(R u44 (R u42 Z2226 42) 44),Z3321⟩,⟨(R u1 Z798 1),(R u63 Z1550 63),(R u112 Z2470 112),Z3614⟩⟩,⟨⟨⟨Z188,Z3881,Z188,Z188⟩,(R u6 Z1060 6),Z1837,(R u50 Z2764 50)⟩,⟨⟨(R Z469 u106 106),Z3992,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1215,(R u71 Z2002 71),Z2908⟩,⟨⟨(R u6 Z653 6),Z4135,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1454 u61 61),(R Z2301 u61 61),Z3382⟩,⟨(R u50 Z858 50),Z1614,(R u121 Z2529 121),Z3670⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3915,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),Z1883,(R Z2802 u114 114)⟩,⟨⟨Z527,Z4022,Z527,Z527⟩,(R u90 Z1307 90),Z2060,(R u121 (R u90 Z2976 90) 121)⟩,⟨(R u7 Z695 7),Z1496,(R u42 Z2335 42),Z3470⟩,⟨Z937,(R u1 Z1658 1),Z2626,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,Z990,(R (R Z1744 u106 106) u114 114),(R Z2695 u114 114)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3946,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1152 71),(R u70 Z1935 70),Z2835⟩,⟨⟨Z586,Z4081,Z586,Z586⟩,Z1375,(R u44 Z2177 44),(R Z3209 u125 125)⟩,⟨Z751,Z1531,(R u63 Z2401 63),Z3551⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3861,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1032,Z1786,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z411 65),Z3973,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1191,(R u7 Z1971 7),(R Z2882 u52 52)⟩,⟨⟨(R Z627 u69 69),Z4107,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u90 Z1417 90),(R u44 Z2233 44),Z3331⟩,⟨(R u1 Z808 1),Z1563,(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3619⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3885,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1071 6),Z1848,Z2768⟩,⟨⟨(R u27 Z484 27),Z4003,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 (R u27 Z1232 27) 57),Z2011,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z667 70),Z4153,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,Z2309,Z3388⟩,⟨(R u90 Z882 90),Z1625,(R u50 Z2548 50),Z3696⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3921,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1113 7),Z1890,Z2807⟩,⟨⟨Z548,Z4028,Z548,Z548⟩,(R u90 Z1316 90),(R u57 (R u42 Z2072 42) 57),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨(R u7 Z704 7),(R u90 Z1508 90),(R u42 Z2346 42),Z3491⟩,⟨Z951,(R u65 Z1675 65),(R Z2641 u123 123),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,Z996,Z1752,Z2700⟩,⟨⟨(R u1 Z370 1),Z3954,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1158,(R u70 Z1944 70),Z2844⟩,⟨⟨Z599,Z4087,Z599,Z599⟩,(R u27 Z1383 27),Z2209,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R u112 Z775 112),(R u63 Z1538 63),(R u112 Z2412 112),Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1039,Z1797,Z2753⟩,⟨⟨(R u42 Z425 42),Z3979,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1198,(R u7 Z1977 7),Z2886⟩,⟨⟨Z633,Z4111,Z633,Z633⟩,Z1421,(R (R u44 Z2248 44) u48 48),Z3341⟩,⟨(R u65 Z828 65),(R (R Z1586 u91 91) u127 127),Z2488,Z3629⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3903,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1086 70),Z1852,Z2782⟩,⟨⟨Z501,Z4008,Z501,Z501⟩,(R u121 (R u90 Z1251 90) 121),(R u112 Z2039 112),(R u121 Z2932 121)⟩,⟨⟨(R u70 Z676 70),Z4158,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1479 u125 125),Z2320,Z3427⟩,⟨Z905,(R Z1636 u128 128),(R (R u50 Z2566 50) u58 58),Z3719⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3929,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1122 7),(R Z1901 u69 69),(R u63 Z2811 63)⟩,⟨⟨Z559,Z4035,Z559,Z559⟩,(R u90 Z1320 90),(R u121 Z2104 121),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨(R u71 Z717 71),(R u90 Z1512 90),(R u112 Z2359 112),Z3501⟩,⟨Z962,(R u65 Z1682 65),(R Z2646 u123 123),Z3783⟩⟩⟩,⟨⟨⟨⟨Z35,Z3833,Z35,Z35⟩,Z1002,Z1768,(R Z2722 u61 61)⟩,⟨⟨(R u1 Z385 1),Z3960,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1172,(R u70 Z1950 70),(R Z2856 u127 127)⟩,⟨⟨Z610,Z4093,Z610,Z610⟩,Z1393,(R (R Z2220 u108 108) u123 123),Z3317⟩,⟨(R u112 Z784 112),(R u63 Z1543 63),Z2421,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3876,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1048,(R u44 Z1804 44),(R u50 Z2758 50)⟩,⟨⟨Z448,Z3987,Z448,Z448⟩,Z1207,(R u71 Z1994 71),Z2897⟩,⟨⟨(R u6 Z644 6),Z4128,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1434,Z2289,Z3375⟩,⟨Z840,(R Z1610 u64 64),(R u57 (R u50 Z2497 50) 57),Z3661⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3911,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1095 70),(R Z1875 u5 5),Z2793⟩,⟨⟨(R Z521 u91 91),Z4015,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u90 Z1296 90),(R u112 Z2048 112),(R u121 Z2943 121)⟩,⟨⟨Z686,Z4163,Z686,Z686⟩,Z1484,(R Z2327 u125 125),Z3458⟩,⟨Z921,Z1640,(R (R Z2616 u52 52) u59 59),Z3737⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3933,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1129 7),(R u6 Z1912 6),(R u63 Z2815 63)⟩,⟨⟨Z574,Z4042,Z574,Z574⟩,(R u27 Z1327 27),(R Z2112 u106 106),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z726 71),Z1517,(R u112 Z2371 112),Z3512⟩,⟨Z978,Z1693,Z2681,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3806,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z985,Z1720,Z2692⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3943,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1146 71),(R u6 Z1923 6),(R u63 Z2824 63)⟩,⟨⟨(R Z579 u108 108),Z4077,(R Z579 u108 108),(R Z579 u108 108)⟩,(R (R u27 Z1346 27) u59 59),(R (R u42 Z2142 42) u58 58),(R (R Z3206 u125 125) u128 128)⟩,⟨Z735,Z1523,(R u63 Z2396 63),Z3524⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3858,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1022,Z1780,Z2738⟩,⟨⟨(R u65 Z405 65),Z3970,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1184,(R u7 Z1965 7),Z2863⟩,⟨⟨Z619,Z4100,Z619,Z619⟩,(R u90 Z1414 90),(R u44 (R u42 Z2227 42) 44),Z3325⟩,⟨(R u1 Z800 1),(R u63 (R u27 Z1552 27) 63),(R u112 Z2476 112),Z3615⟩⟩,⟨⟨⟨Z189,Z3882,Z189,Z189⟩,(R u6 Z1063 6),Z1841,(R u50 Z2765 50)⟩,⟨⟨Z474,Z3995,Z474,Z474⟩,Z1216,(R u71 Z2003 71),(R Z2909 u128 128)⟩,⟨⟨Z656,Z4136,Z656,Z656⟩,Z1457,Z2304,Z3384⟩,⟨(R Z866 u26 26),Z1616,(R u121 Z2531 121),Z3689⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3916,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1103 70),Z1884,(R Z2804 u114 114)⟩,⟨⟨(R u44 Z534 44),Z4023,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u90 Z1312 90),Z2064,(R u121 (R u90 Z2979 90) 121)⟩,⟨(R u7 Z697 7),Z1497,(R u42 Z2336 42),Z3472⟩,⟨(R Z945 u91 91),Z1661,Z2627,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,Z991,(R (R Z1745 u106 106) u114 114),(R Z2696 u114 114)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3951,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1153 71),(R u70 Z1938 70),Z2836⟩,⟨⟨Z590,Z4084,Z590,Z590⟩,(R u27 Z1380 27),Z2183,(R u63 Z3231 63)⟩,⟨(R Z761 u48 48),Z1534,(R Z2404 u48 48),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1034,Z1789,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z412 65),Z3974,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1193,(R u7 Z1973 7),(R Z2883 u64 64)⟩,⟨⟨(R Z628 u69 69),Z4108,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1418,(R u44 (R u42 Z2237 42) 44),Z3333⟩,⟨(R u1 Z809 1),(R (R Z1582 u91 91) u127 127),(R (R u112 Z2485 112) u128 128),Z3620⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3886,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1073 6),(R Z1849 u108 108),(R u50 Z2770 50)⟩,⟨⟨(R u27 Z490 27),Z4004,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 Z1234 57),Z2023,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z668 70),Z4154,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1476 u125 125),Z2311,Z3390⟩,⟨(R Z894 u114 114),Z1630,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3707⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3922,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1116 7),Z1892,(R u63 Z2808 63)⟩,⟨⟨Z554,Z4029,Z554,Z554⟩,(R u90 Z1317 90),(R u57 (R u42 Z2074 42) 57),(R (R Z3100 u123 123) u128 128)⟩,⟨(R u7 Z706 7),Z1509,(R u42 Z2348 42),Z3495⟩,⟨Z952,(R u65 Z1676 65),(R Z2642 u123 123),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,Z998,Z1754,Z2703⟩,⟨⟨(R u1 Z373 1),Z3955,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1163,(R u70 Z1946 70),Z2845⟩,⟨⟨(R Z601 u5 5),Z4088,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1384 27),Z2214,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨Z777,(R u27 Z1539 27),(R u112 Z2413 112),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1041,Z1798,(R u50 Z2754 50)⟩,⟨⟨(R u42 Z428 42),Z3980,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1200,(R u7 Z1978 7),Z2891⟩,⟨⟨(R u6 Z635 6),Z4123,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1426 u91 91),Z2276,Z3352⟩,⟨(R u65 Z830 65),Z1587,(R u57 (R u50 Z2490 50) 57),Z3642⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3904,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1089 70),Z1860,Z2783⟩,⟨⟨Z504,Z4009,Z504,Z504⟩,(R u121 (R u90 Z1252 90) 121),(R u112 Z2042 112),(R u121 Z2933 121)⟩,⟨⟨(R u70 Z677 70),Z4159,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1480 u125 125),(R Z2323 u125 125),Z3434⟩,⟨(R u27 Z907 27),(R Z1637 u128 128),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3727⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3930,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1124 7),(R Z1902 u69 69),Z2812⟩,⟨⟨Z561,Z4036,Z561,Z561⟩,(R u90 Z1321 90),(R u121 Z2106 121),Z3158⟩,⟨(R u71 Z720 71),(R u90 Z1513 90),Z2363,Z3505⟩,⟨(R Z975 u52 52),(R u65 Z1684 65),Z2678,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3835,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1003,Z1774,(R Z2725 u61 61)⟩,⟨⟨(R u65 Z396 65),Z3962,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1174,(R u70 Z1951 70),(R Z2857 u127 127)⟩,⟨⟨Z612,Z4096,Z612,Z612⟩,Z1394,(R (R Z2221 u108 108) u123 123),Z3318⟩,⟨Z786,(R u63 Z1544 63),(R Z2434 u127 127),Z3596⟩⟩,⟨⟨⟨Z161,Z3877,Z161,Z161⟩,(R Z1051 u69 69),(R u44 Z1810 44),(R u50 Z2759 50)⟩,⟨⟨(R u90 Z450 90),Z3989,(R u90 Z450 90),(R u90 Z450 90)⟩,Z1210,(R u71 Z1997 71),Z2898⟩,⟨⟨(R u6 Z647 6),Z4129,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u61 61),(R Z2297 u61 61),Z3376⟩,⟨Z845,(R Z1611 u64 64),(R u57 Z2499 57),Z3663⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3912,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1097 70),(R Z1876 u5 5),Z2794⟩,⟨⟨Z522,Z4018,Z522,Z522⟩,(R u90 Z1301 90),Z2049,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z688 7),Z4165,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1485,(R Z2328 u125 125),Z3465⟩,⟨Z925,(R u1 Z1644 1),(R (R Z2618 u52 52) u59 59),Z3739⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3934,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1130 7),(R u6 Z1914 6),(R u63 Z2817 63)⟩,⟨⟨(R Z575 u108 108),Z4043,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u27 Z1333 27),(R u44 (R u42 Z2118 42) 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z727 71),(R u90 Z1518 90),(R Z2380 u106 106),Z3515⟩,⟨Z980,(R u50 (R u42 Z1701 42) 50),Z2682,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,Z987,(R Z1742 u114 114),Z2693⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3944,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1148 71),(R u6 Z1924 6),Z2829⟩,⟨⟨Z580,Z4078,Z580,Z580⟩,(R (R u27 Z1347 27) u59 59),Z2170,(R (R Z3207 u125 125) u128 128)⟩,⟨Z739,(R u90 Z1525 90),(R u63 Z2398 63),Z3546⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3859,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1025 u5 5),Z1783,Z2745⟩,⟨⟨(R u65 Z408 65),Z3971,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1186,(R u7 Z1967 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z622,Z4103,Z622,Z622⟩,(R u90 Z1415 90),(R u44 Z2231 44),Z3327⟩,⟨(R u1 Z804 1),(R u63 (R u27 Z1553 27) 63),(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3616⟩⟩,⟨⟨⟨Z190,Z3883,Z190,Z190⟩,(R u6 Z1065 6),(R Z1846 u108 108),(R u50 Z2766 50)⟩,⟨⟨(R u27 Z480 27),Z3996,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2004 71),(R Z2910 u128 128)⟩,⟨⟨(R u70 Z661 70),Z4137,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1460,Z2306,Z3385⟩,⟨(R u90 Z873 90),Z1619,(R u121 Z2532 121),Z3690⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3919,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1105,Z1886,(R Z2805 u114 114)⟩,⟨⟨(R u44 Z540 44),Z4026,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u90 Z1313 90),(R u57 (R u42 Z2067 42) 57),Z3052⟩,⟨(R u7 Z700 7),(R Z1502 u26 26),Z2337,Z3488⟩,⟨(R Z948 u91 91),(R u65 Z1670 65),Z2630,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,Z993,Z1746,(R Z2697 u114 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3952,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1155 71),(R u70 Z1940 70),Z2838⟩,⟨⟨Z592,Z4085,Z592,Z592⟩,(R u27 Z1381 27),Z2188,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z771,(R u27 Z1535 27),(R u112 Z2409 112),Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1035,Z1794,(R Z2751 u125 125)⟩,⟨⟨Z417,Z3975,Z417,Z417⟩,Z1194,(R u7 Z1974 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z631 u69 69),Z4109,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1419,(R u44 (R u42 Z2238 42) 44),Z3335⟩,⟨(R u65 Z821 65),(R (R Z1583 u91 91) u127 127),(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3623⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3897,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1074 6),(R Z1850 u108 108),(R u50 Z2771 50)⟩,⟨⟨(R u27 Z493 27),Z4005,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 Z1235 57),(R Z2033 u48 48),(R u57 Z2928 57)⟩,⟨⟨(R u70 Z673 70),Z4155,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1477 u125 125),Z2315,Z3415⟩,⟨Z898,Z1634,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3708⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3927,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1118 7),Z1895,Z2809⟩,⟨⟨Z555,Z4030,Z555,Z555⟩,(R u90 Z1318 90),(R u57 Z2076 57),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨Z709,Z1510,(R u112 Z2357 112),Z3496⟩,⟨Z953,(R u65 Z1679 65),(R Z2644 u123 123),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,Z1760,Z2713⟩,⟨⟨(R u1 Z379 1),Z3956,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1168,(R u70 Z1947 70),(R Z2853 u127 127)⟩,⟨⟨(R Z602 u5 5),Z4090,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1385 27),(R (R Z2217 u108 108) u123 123),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u112 Z778 112),(R u27 Z1540 27),(R u112 Z2415 112),Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1043,Z1799,Z2755⟩,⟨⟨(R u42 Z434 42),Z3981,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1202,(R u71 Z1988 71),Z2892⟩,⟨⟨(R u6 Z641 6),Z4126,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1428,Z2278,Z3372⟩,⟨(R u65 Z832 65),Z1589,(R u57 (R u50 Z2493 50) 57),Z3644⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3905,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1091 70),Z1869,Z2787⟩,⟨⟨Z507,Z4010,Z507,Z507⟩,(R u121 Z1260 121),Z2043,(R u121 Z2934 121)⟩,⟨⟨(R u70 Z679 70),Z4160,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,(R Z2325 u125 125),Z3443⟩,⟨(R u27 Z913 27),(R Z1638 u128 128),Z2594,Z3733⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3931,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1126 7),Z1905,Z2813⟩,⟨⟨Z564,Z4038,Z564,Z564⟩,(R u27 Z1323 27),(R u121 Z2107 121),Z3178⟩,⟨(R u71 Z721 71),(R u90 Z1514 90),Z2365,Z3509⟩,⟨(R Z976 u52 52),(R u65 Z1685 65),Z2679,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3837,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1004,Z1775,Z2729⟩,⟨⟨(R u65 Z399 65),Z3967,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1176,Z1952,(R Z2858 u127 127)⟩,⟨⟨Z613,Z4097,Z613,Z613⟩,Z1395,(R Z2222 u123 123),Z3319⟩,⟨Z792,(R u63 (R u27 Z1547 27) 63),(R u112 Z2463 112),Z3602⟩⟩,⟨⟨⟨Z163,Z3879,Z163,Z163⟩,(R Z1053 u69 69),Z1828,Z2761⟩,⟨⟨(R u90 Z453 90),Z3990,(R u90 Z453 90),(R u90 Z453 90)⟩,Z1212,(R u71 Z1999 71),(R Z2906 u128 128)⟩,⟨⟨(R u6 Z648 6),Z4130,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1451 u61 61),(R Z2299 u61 61),Z3378⟩,⟨(R u50 Z849 50),(R Z1612 u64 64),(R u121 Z2525 121),Z3665⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3913,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1099 70),Z1880,(R Z2800 u114 114)⟩,⟨⟨(R Z525 u91 91),Z4019,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u90 Z1303 90),(R u112 Z2051 112),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨(R u7 Z691 7),Z1490,Z2329,Z3467⟩,⟨Z928,(R u1 Z1647 1),(R (R Z2619 u52 52) u59 59),Z3752⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3935,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1139 71),(R u6 Z1915 6),(R u63 Z2820 63)⟩,⟨⟨(R Z576 u108 108),Z4044,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u27 Z1339 27),(R u44 (R u42 Z2119 42) 44),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u71 Z729 71),(R u90 Z1519 90),Z2382,Z3517⟩,⟨Z981,(R u50 Z1705 50),Z2683,Z3801⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
