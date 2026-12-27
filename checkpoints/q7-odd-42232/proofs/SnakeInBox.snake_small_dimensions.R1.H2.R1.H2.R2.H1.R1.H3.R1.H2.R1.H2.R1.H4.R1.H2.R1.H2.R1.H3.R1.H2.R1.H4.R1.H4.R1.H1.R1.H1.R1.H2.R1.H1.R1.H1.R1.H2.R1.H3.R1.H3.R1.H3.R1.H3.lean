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
private def s2454559 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12483354682) (lf 286739) (lf 286739)) (lf 128104447385737) (lf 120410282221763) (lf 136904835801273)) (node (node (lf 927837191354318982) (lf 128654135607336) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 14497259668) (lf 3178773)) (node (lf 10330428900450345598984) (lf 33539064487963) (lf 69825364418591) (lf 3342663)) (node (lf 2214846489) (lf 1144019320927797406) (lf 7315742765) (lf 3375481))) (node (node (node (lf 172037) (lf 16912539772) (lf 172037) (lf 172037)) (lf 102815948431523) (lf 15906513101) (lf 210015244501054)) (node (node (lf 5570256915) (lf 117660227125306) (lf 5570256915) (lf 5570256915)) (lf 12685090965) (lf 122060220711062) (lf 3244315)) (node (lf 10404224882845128286226) (lf 855787295844155546) (lf 663585) (lf 3391829)) (node (lf 11476967587) (lf 13624713411) (lf 61030076833839) (lf 3383707))) (node (node (node (lf 79790579942186610048679940) (lf 14362484822) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315234853) (lf 14966989007) (lf 3162371)) (node (node (lf 10537345173) (lf 119860995244116) (lf 10537345173) (lf 10537345173)) (lf 105015777091735) (lf 122060489179290) (lf 3309867)) (node (lf 270365) (lf 16980091053) (lf 196819964190758) (lf 3440993)) (node (lf 30239724216359) (lf 1630279) (lf 140203773485287) (lf 12214255621))) (node (node (node (lf 1679533) (lf 10201137176) (lf 1679533) (lf 1679533)) (lf 3288719399) (lf 5704933443) (lf 3227913)) (node (node (lf 118207768879251) (lf 139652607492186) (lf 118207768879251) (lf 118207768879251)) (lf 66524279021593) (lf 8389304349) (lf 3359035)) (node (lf 4228112407) (lf 69823216705583) (lf 61030211084363) (lf 3441003)) (node (lf 8486322024707295297670) (lf 1035941177349128326) (lf 1071986469257216176) (lf 16643981317)))) (node (node (node (node (lf 1204357) (lf 14228185172) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 129207314768067) (lf 136904768684216)) (node (node (lf 401425) (lf 102266795671606) (lf 401425) (lf 401425)) (lf 3288719401) (lf 52232641372183) (lf 3162391)) (node (lf 119309428007063) (lf 94902964506261946789871642) (lf 140202699612367) (lf 3457353)) (node (lf 270365) (lf 1441185969646010416) (lf 13429788191944845393964) (lf 3473785))) (node (node (node (lf 1220741) (lf 10201735192) (lf 1220741) (lf 1220741)) (lf 129205167022243) (lf 5436465227) (lf 141304358887615)) (node (node (lf 10403111059) (lf 136351925076026) (lf 10403111059) (lf 10403111059)) (lf 12349374612) (lf 136903762026649) (lf 3178789)) (node (lf 120409073885339) (lf 4094124077) (lf 1892515) (lf 3408215)) (node (lf 1400995) (lf 1663171) (lf 69826438291503) (lf 3506559))) (node (node (node (lf 237585) (lf 15436226662) (lf 237585) (lf 237585)) (lf 11611234469) (lf 16040714443) (lf 3227907)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (lf 101167352037526) (lf 745549) (lf 3244337)) (node (lf 10537361557) (lf 4228341815) (lf 15638257831) (lf 3391845)) (node (lf 56628540203047) (lf 47834058006599) (lf 140203773452463) (lf 589829))) (node (node (node (lf 647185) (lf 126454038577176) (lf 647185) (lf 647185)) (lf 7449468971) (lf 5839151171) (lf 3244301)) (node (node (lf 118209782210711) (lf 139653412798566) (lf 118209782210711) (lf 118209782210711)) (lf 16711622839) (lf 6376087631) (lf 3178813)) (node (lf 10805829787) (lf 96114251522628260181950494) (lf 1630363545496281130) (lf 3211631)) (node (lf 26940786663433) (lf 44535120437257) (lf 679987) (lf 17046683653)))) (node (node (node (node (lf 1335431) (lf 14630838362) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 7315497035) (lf 17181941996)) (node (node (lf 1450129) (lf 119858981978166) (lf 1450129) (lf 1450129)) (lf 11879686313) (lf 1540282755446259734) (lf 3375385)) (node (lf 7969822186296669536392) (lf 11584825526706189451290) (lf 1144036915530088654) (lf 3195211)) (node (lf 1335331) (lf 1441184869865881632) (lf 139104127639757) (lf 3219847))) (node (node (node (lf 188423) (lf 12215001142) (lf 188423) (lf 188423)) (lf 1417261) (lf 5302214727) (lf 140754603065534)) (node (node (lf 46731190542357) (lf 14362001480) (lf 46731190542357) (lf 46731190542357)) (lf 31339772698647) (lf 136354006220952) (lf 3309863)) (node (lf 120409073868947) (lf 8389107757) (lf 7315431461) (lf 3539287)) (node (lf 10773096719422698307588) (lf 5167980613) (lf 17114718443) (lf 1106053))) (node (node (node (lf 9887797121271134814212) (lf 16644186232) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12685025453) (lf 8781650092566125297862) (lf 3350935)) (node (node (lf 47830836387863) (lf 128657222615126) (lf 47830836387863) (lf 47830836387863)) (lf 3825655849) (lf 8389353549) (lf 3277107)) (node (lf 846764701413228692) (lf 4228309039) (lf 131407143297191) (lf 3359079)) (node (lf 127004935774371) (lf 56630687883331) (lf 17248936169) (lf 14362001413))) (node (node (node (lf 1433745) (lf 139648178307096) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 102157552558725185994768402) (lf 3162383)) (node (node (lf 7896026205551422750854) (lf 138555109113976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416524441) (lf 8523604055) (lf 3375425)) (node (lf 10671579287) (lf 140200551866543) (lf 15906726059) (lf 3482023)) (node (lf 10920724715757726105608) (lf 1477224663142137864) (lf 25233924152) (lf 1187975)))) (node (node (node (node (lf 1597603) (lf 15704580202) (lf 1597603) (lf 1597603)) (lf 10994520702001000833058) (lf 14027432139) (lf 2089087)) (node (node (lf 3422724115) (lf 138550679928886) (lf 3422724115) (lf 3422724115)) (lf 3691405331) (lf 122609976533143) (lf 3490073)) (node (lf 32437673631771) (lf 103916399583387) (lf 1144036915261587614) (lf 3211601)) (node (lf 2886000675) (lf 5570601027) (lf 1135037413930401964) (lf 3441021))) (node (node (node (lf 1237127) (lf 1187912) (lf 1237127) (lf 1237127)) (lf 3288703013) (lf 7449731143) (lf 17249067261)) (node (node (lf 10268876947) (lf 16643981384) (lf 10268876947) (lf 10268876947)) (lf 11437260579666835947542) (lf 12765570287405265141786) (lf 3522857)) (node (lf 1286173) (lf 12685107357) (lf 195720318058532) (lf 3342685)) (node (lf 774711505958748292) (lf 117111747289283) (lf 16040911055) (lf 10200743941))) (node (node (node (lf 1286277) (lf 17046839422) (lf 1286277) (lf 1286277)) (lf 15906349229) (lf 12396576851988690042896) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 126458467762266) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279136297) (lf 696349) (lf 3473719)) (node (lf 4228128799) (lf 8523341855) (lf 136904835915945) (lf 3506535)) (node (lf 100617059360931) (lf 118211393151171) (lf 17248886961) (lf 15435874309))) (node (node (node (lf 1695879) (lf 116559507521576) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 46734814781461) (lf 3293455)) (node (lf 84626873552489231146975240) (lf 1116994424628641944) (lf 69825364451415) (lf 3547567)) (node (lf 14966579351) (lf 860289795624386718) (lf 1071986469458493610) (lf 3473779)) (node (lf 92919941079177) (lf 58829979607107) (lf 25233924152) (lf 11275395112))))) (node (node (node (node (node (lf 548883) (lf 589831) (lf 548883) (lf 548883)) (lf 128105521225897) (lf 129207314784459) (lf 140754200363224)) (node (node (lf 1187857) (lf 136350717116456) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 118761551593620) (lf 3195157)) (node (lf 10330428900450345582600) (lf 33539064422427) (lf 122610245099727) (lf 3375433)) (node (lf 2214846489) (lf 4228259873) (lf 68726792478765) (lf 3408249))) (node (node (node (lf 303109) (lf 17046683655) (lf 303109) (lf 303109)) (lf 129205167038635) (lf 15906480325) (lf 1720444884026638398)) (node (node (lf 82814444134824463330082835) (lf 119859250413626) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12684927125) (lf 136903762043093) (lf 3277083)) (node (lf 10404368998033204142098) (lf 103366643761306) (lf 193520355377184) (lf 3424597)) (node (lf 1351843) (lf 1614019) (lf 69826438324303) (lf 3408255))) (node (node (node (lf 79791760605864921497911300) (lf 14630469649) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315365933) (lf 16040730831) (lf 3187075)) (node (node (lf 14295441557) (lf 126458065109076) (lf 14295441557) (lf 14295441557)) (lf 105015642742935) (lf 14698496154) (lf 3457325)) (node (lf 4093878293) (lf 16980091037) (lf 196819494158374) (lf 3490145)) (node (lf 56628003282983) (lf 43435608825923) (lf 140203773485263) (lf 12214902838))) (node (node (node (lf 918828892453732484) (lf 116558433779736) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228259887) (lf 5704933395) (lf 3326217)) (node (node (lf 100615985504407) (lf 128658296356966) (lf 100615985504407) (lf 100615985504407)) (lf 11511308765289750265880) (lf 12839492371139302883356) (lf 3391803)) (node (lf 6375596055) (lf 69823216705567) (lf 61030211084331) (lf 3309933)) (node (lf 1384489) (lf 44535120453701) (lf 1153052362329948336) (lf 16644087928)))) (node (node (node (node (lf 1335429) (lf 14362001415) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 1053955576194228418) (lf 2072701)) (node (node (lf 663569) (lf 12214403126) (lf 663569) (lf 663569)) (lf 3288703017) (lf 1540282755446358086) (lf 3211543)) (node (lf 119309428007061) (lf 11584834534455804051498) (lf 140202699612319) (lf 3490121)) (node (lf 270361) (lf 1441185969646010400) (lf 16980484331) (lf 3506553))) (node (node (node (lf 1351813) (lf 11274616849) (lf 1351813) (lf 1351813)) (lf 837765199746654370) (lf 5436465223) (lf 141304358756543)) (node (node (lf 84672462880915) (lf 138550948364346) (lf 84672462880915) (lf 84672462880915)) (lf 12617810068) (lf 136354006221012) (lf 3227941)) (node (lf 102815008776339) (lf 4094124061) (lf 1925315) (lf 3424599)) (node (lf 1351717) (lf 1613893) (lf 13503516619794991923246) (lf 3539327))) (node (node (node (lf 368657) (lf 15704342545) (lf 368657) (lf 368657)) (lf 12684992683) (lf 14966972615) (lf 3260675)) (node (node (lf 30238247673875) (lf 139652204838996) (lf 30238247673875) (lf 30238247673875)) (lf 855785096552431766) (lf 1024091) (lf 3309873)) (node (lf 12684861595) (lf 4228341807) (lf 128108608413863) (lf 3424613)) (node (lf 88858040197222780681601030) (lf 56630151028807) (lf 9372022478413690945710) (lf 1089608))) (node (node (node (lf 647215) (lf 128653061865496) (lf 647215) (lf 647215)) (lf 4228243495) (lf 5839151123) (lf 3260685)) (node (node (lf 6715326495144419672198) (lf 136355146301546) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107875993) (lf 8523604059) (lf 3277117)) (node (lf 10805829783) (lf 105015911309487) (lf 1630362445917274154) (lf 3285391)) (node (lf 26940786647049) (lf 1477224663142154308) (lf 24830951474) (lf 17046741118)))) (node (node (node (node (lf 1597575) (lf 15435874311) (lf 1597575) (lf 1597575)) (lf 58827831877675) (lf 663629) (lf 140754468831420)) (node (node (lf 1712273) (lf 126456051843126) (lf 1712273) (lf 1712273)) (lf 797232803100295312) (lf 122610110881991) (lf 3408153)) (node (lf 7969822190145161576584) (lf 11584834533905444192282) (lf 1004422578034032798) (lf 3244363)) (node (lf 2617548835) (lf 1597507) (lf 139104127639725) (lf 3375485))) (node (node (node (lf 319495) (lf 12482723857) (lf 319495) (lf 319495)) (lf 3288703019) (lf 6375989323) (lf 140754602934462)) (node (node (lf 10182728842672787832836) (lf 14630469704) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 34638307680295) (lf 136354006204568) (lf 3408169)) (node (lf 837756402579759250) (lf 8389107741) (lf 23891640388) (lf 3391835)) (node (lf 11342749859) (lf 5704851525) (lf 16040943823) (lf 1187845))) (node (node (node (lf 1286289) (lf 16912449553) (lf 1286289) (lf 1286289)) (lf 15906250925) (lf 1712209) (lf 3416479)) (node (node (lf 47832447000599) (lf 136353804124246) (lf 47832447000599) (lf 47832447000599)) (lf 3825655833) (lf 8389353501) (lf 3359031)) (node (lf 1302559) (lf 4228309023) (lf 1071984270166769830) (lf 3408231)) (node (lf 100617059377319) (lf 56630687948871) (lf 17248919785) (lf 14362386518))) (node (node (node (lf 1695889) (lf 100066832859176) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 1744981) (lf 3211535)) (node (node (lf 1253401) (lf 139654620758136) (lf 1253401) (lf 1253401)) (lf 16711622825) (lf 6376054815) (lf 3408193)) (node (lf 12819095707) (lf 140200551866527) (lf 130307900137643) (lf 3359091)) (node (lf 10920724719606218145800) (lf 1663051) (lf 25233924152) (lf 10200743943)))) (node (node (node (node (lf 873787397950718084) (lf 16643981319) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 13758980293) (lf 69826438225983)) (node (node (lf 1812127763) (lf 139650191573046) (lf 1812127763) (lf 1812127763)) (lf 3959840803) (lf 122060287959238) (lf 3522841)) (node (lf 50031738724379) (lf 105015911211163) (lf 778321) (lf 3342673)) (node (lf 3422904355) (lf 5033746499) (lf 1957999) (lf 3473789))) (node (node (node (lf 1368199) (lf 14227767313) (lf 1368199) (lf 1368199)) (lf 4094042157) (lf 7449862223) (lf 17249067257)) (node (node (lf 117108257235091) (lf 16912449608) (lf 117108257235091) (lf 117108257235091)) (lf 11437233557518980268054) (lf 122610245001371) (lf 3162411)) (node (lf 4093878299) (lf 16980091067) (lf 195720318058532) (lf 3318163)) (node (lf 1368103) (lf 112163408068740) (lf 16040911023) (lf 10201636888))) (node (node (node (lf 1417349) (lf 92369177608216) (lf 1417349) (lf 1417349)) (lf 8707709976289488486564) (lf 114912791199888) (lf 3547567)) (node (node (lf 84023517438318590189256710) (lf 128657491050586) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3825541145) (lf 1024077) (lf 3506487)) (node (lf 6375612447) (lf 34638576148527) (lf 16712016041) (lf 3539303)) (node (lf 127005875298467) (lf 127008023044291) (lf 17248690353) (lf 15436128358))) (node (node (node (lf 1433759) (lf 117659019165736) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 1531270608053633044) (lf 3326223)) (node (lf 10330320810210796666888) (lf 1531963) (lf 69825364451407) (lf 3424579)) (node (lf 14966841503) (lf 1144019321196298414) (lf 1941613) (lf 3506547)) (node (lf 128104447402149) (lf 12175256455500821782594) (lf 141303956185305) (lf 12214255623))))) (node (node (node (node (node (lf 548899) (lf 1105992) (lf 548899) (lf 548899)) (lf 6789194545579406164104) (lf 120410416439491) (lf 140754200363192)) (node (node (lf 139273) (lf 138549740404776) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 14295793812) (lf 3227925)) (node (lf 119307280507029) (lf 34638576115755) (lf 140202699612375) (lf 3408201)) (node (lf 270367) (lf 4094042145) (lf 8389501005) (lf 3424633))) (node (node (node (lf 565253) (lf 17046757502) (lf 565253) (lf 565253)) (lf 102816082649251) (lf 1062963875027697860) (lf 1720444884026638398)) (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 12617973924) (lf 119311441764505) (lf 3408159)) (node (lf 120407194837147) (lf 104466155389082) (lf 1925351) (lf 3473749)) (node (lf 11476983971) (lf 13624729795) (lf 69826438324271) (lf 3441023))) (node (node (node (lf 684626317392527492) (lf 14630920282) (lf 684626317392527492) (lf 684626317392527492)) (lf 90673421238059478307651620) (lf 13893198023) (lf 3195139)) (node (node (lf 14295474325) (lf 128657088397396) (lf 14295474325) (lf 14295474325)) (lf 104465954168998) (lf 122060489179290) (lf 3178801)) (node (lf 237589) (lf 1135011022429847708) (lf 1612349146650951718) (lf 3514795)) (node (lf 56628540153895) (lf 47833655337027) (lf 140203773485231) (lf 12482723845))) (node (node (node (lf 253969) (lf 117657945423896) (lf 253969) (lf 253969)) (lf 7449485359) (lf 50033618214979) (lf 3178765)) (node (node (lf 118209782161559) (lf 136354877866086) (lf 118209782161559) (lf 118209782161559)) (lf 12416639145) (lf 1826911) (lf 3440955)) (node (lf 6375858207) (lf 69823216672815) (lf 59930564976683) (lf 3342701)) (node (lf 26940786663461) (lf 40136939708425) (lf 1153052362061512880) (lf 16912449541)))) (node (node (node (node (lf 1597573) (lf 14362402902) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 1679437) (lf 8389500989)) (node (node (lf 1187977) (lf 116560447045686) (lf 1187977) (lf 1187977)) (lf 11215841098488869093392) (lf 1540282755446358038) (lf 3227927)) (node (lf 6789122479188201341064) (lf 11584834534455804051482) (lf 140202699579599) (lf 3539273)) (node (lf 88521290514576) (lf 1441185969645944864) (lf 15906726093) (lf 3539321))) (node (node (node (lf 1613957) (lf 11275477032) (lf 1613957) (lf 1613957)) (lf 1053937981860438178) (lf 6376005711) (lf 140203773386943)) (node (node (lf 1220629) (lf 139650460008506) (lf 1220629) (lf 1220629)) (lf 103366442385556) (lf 119311374647448) (lf 3309861)) (node (lf 120407194820755) (lf 8389107771) (lf 1925283) (lf 3473751)) (node (lf 2751766563) (lf 4899512387) (lf 13503584176538449985582) (lf 1105925))) (node (node (node (lf 630801) (lf 15704662122) (lf 630801) (lf 630801)) (lf 15906218155) (lf 16040714439) (lf 3285391)) (node (node (lf 47830433718291) (lf 119861129461846) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 745501) (lf 3162419)) (node (lf 12684894365) (lf 4228341791) (lf 16040911015) (lf 3457381)) (node (lf 96218610196643) (lf 56630687899719) (lf 16040960233) (lf 14227767301))) (node (node (node (lf 9961593105864873607174) (lf 136349643374616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 6107586627) (lf 3293453)) (node (node (lf 7895918115861830975622) (lf 138554169589866) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297257) (lf 6376087583) (lf 3309887)) (node (lf 12819112095) (lf 105015911309471) (lf 1630363545428901930) (lf 3309935)) (node (lf 10920724719606218145828) (lf 1477220814650114056) (lf 2039929) (lf 1187847)))) (node (node (node (node (lf 1335443) (lf 15436144742) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 630853) (lf 17181941948)) (node (node (lf 1204243) (lf 128655075131446) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 122610110881943) (lf 3424537)) (node (lf 7969822190145161560200) (lf 105016045559979) (lf 1144036915530088606) (lf 3342667)) (node (lf 2885984291) (lf 4765294659) (lf 16980484301) (lf 3391869))) (node (node (node (lf 581639) (lf 12483436602) (lf 581639) (lf 581639)) (lf 3020251173) (lf 7449731147) (lf 140203706269886)) (node (node (lf 10182981046450943836164) (lf 15435874376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 30239992635415) (lf 1794139) (lf 3424553)) (node (lf 981871590655615122) (lf 11658900734477227884572) (lf 23891640356) (lf 3178845)) (node (lf 11611185315) (lf 5704884293) (lf 16040943791) (lf 1089553))) (node (node (node (lf 1417361) (lf 16912621692) (lf 1417361) (lf 1417361)) (lf 12684992677) (lf 5436465225) (lf 3449251)) (node (node (lf 47832446984211) (lf 138552827412566) (lf 47832446984211) (lf 47832446984211)) (lf 8120639543) (lf 696397) (lf 3408183)) (node (lf 2214846491) (lf 8523341879) (lf 16712016103) (lf 3424615)) (node (lf 127005338443943) (lf 98530627489893313900199942) (lf 15906709713) (lf 14630469637))) (node (node (node (lf 1302663) (lf 102265856147496) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 5704933445) (lf 3244303)) (node (node (lf 18143619768329) (lf 139654889193596) (lf 18143619768329) (lf 18143619768329)) (lf 16711622809) (lf 8523604047) (lf 3440961)) (node (lf 14966579355) (lf 140200551833775) (lf 16040943787) (lf 3391859)) (node (lf 10920724719606218129416) (lf 58829979623499) (lf 25233924152) (lf 10201653272)))) (node (node (node (node (lf 1089541) (lf 16644104312) (lf 1089541) (lf 1089541)) (lf 102816082665643) (lf 15906480331) (lf 210015244632158)) (node (node (lf 3422740499) (lf 12482838586) (lf 3422740499) (lf 3422740499)) (lf 3959840787) (lf 122060287959190) (lf 3162395)) (node (lf 50031738740763) (lf 104466222637226) (lf 778273) (lf 3277139)) (node (lf 10699336765825203077155) (lf 11880072519325024026691) (lf 69826438324327) (lf 3539325))) (node (node (node (lf 1630343) (lf 14228267092) (lf 1630343) (lf 1630343)) (lf 7315267629) (lf 14027448523) (lf 17249050873)) (node (node (lf 10537312403) (lf 17046683720) (lf 10537312403) (lf 10537312403)) (lf 11437260579666835849238) (lf 14899962058) (lf 3195179)) (node (lf 237595) (lf 139100906021037) (lf 1892455) (lf 3375457)) (node (lf 30239321546787) (lf 116561454579844) (lf 17114718415) (lf 11274616837))) (node (node (node (lf 1417373) (lf 100065759117336) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 5839167571) (lf 3383707)) (node (node (lf 84023517546408279781031942) (lf 136354072559706) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8120639529) (lf 1024029) (lf 3522871)) (node (lf 2080595991) (lf 34638576148511) (lf 136355080093864) (lf 3359083)) (node (lf 127005875364007) (lf 127008023109831) (lf 1153052362330144976) (lf 15704342533))) (node (node (node (lf 1695903) (lf 119858042454056) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 119311307415701) (lf 3424531)) (node (lf 10330428900450345598996) (lf 34638710399027) (lf 69825364451359) (lf 3227973)) (node (lf 1318945) (lf 1144019321196298398) (lf 8389501035) (lf 3539315)) (node (lf 128104984289447) (lf 12175328513094859710530) (lf 141303956185273) (lf 12214919222))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 129207314800843) (lf 140754200232120)) (node (node (lf 270353) (lf 139649252048936) (lf 270353) (lf 270353)) (lf 1450033) (lf 1761367) (lf 3277077)) (node (lf 119307280507017) (lf 32439015923739) (lf 122610245099679) (lf 3424585)) (node (lf 2214830105) (lf 11806195463340117327904) (lf 8389500973) (lf 3449251))) (node (node (node (lf 1122437) (lf 10200743953) (lf 1122437) (lf 1122437)) (lf 129205167055019) (lf 1695823) (lf 141304358887647)) (node (node (lf 10403094675) (lf 128655343566906) (lf 10403094675) (lf 10403094675)) (lf 12617973908) (lf 136903762043033) (lf 3391779)) (node (lf 120407060603027) (lf 1548349) (lf 1892547) (lf 3359063)) (node (lf 1368227) (lf 1630403) (lf 69826438291535) (lf 3473791))) (node (node (node (lf 756683911430455428) (lf 15435874321) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686315) (lf 14966972619) (lf 3219847)) (node (node (lf 7822122132367603810436) (lf 136353669906516) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104465954168982) (lf 745557) (lf 3211569)) (node (lf 499741) (lf 1564735) (lf 15638257863) (lf 3375461)) (node (lf 56628540137507) (lf 56629748359235) (lf 140203773452495) (lf 12483338298))) (node (node (node (lf 385041) (lf 119856968712216) (lf 385041) (lf 385041)) (lf 3154468903) (lf 6107619411) (lf 3195149)) (node (node (lf 118209782145171) (lf 138553901154406) (lf 118209782145171) (lf 118209782145171)) (lf 12416639129) (lf 6376087639) (lf 3522875)) (node (lf 86441664369572614550798358) (lf 69823216672799) (lf 1630363545496281162) (lf 3162479)) (node (lf 22542605918217) (lf 44535120453641) (lf 1153051262549885104) (lf 16912523388)))) (node (node (node (node (lf 1204359) (lf 14630469639) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 5167996997) (lf 208915598770236)) (node (node (lf 1319057) (lf 117659958689846) (lf 1319057) (lf 1319057)) (lf 11879702697) (lf 1540278906820018198) (lf 3277079)) (node (lf 7969714099905612644488) (lf 11584834534455803985946) (lf 140202699579551) (lf 3162443)) (node (lf 88521290481808) (lf 1441185969377509408) (lf 15906726061) (lf 3187075))) (node (node (node (lf 73735) (lf 12214255633) (lf 73735) (lf 73735)) (lf 1053944578930204834) (lf 7449747535) (lf 140754603065566)) (node (node (lf 46730922074131) (lf 14227767368) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 1117012018962530456) (lf 3227943)) (node (lf 120409073901723) (lf 68723570860077) (lf 128658297077922) (lf 3490135)) (node (lf 3020234789) (lf 5704818755) (lf 13503584176538181550126) (lf 1089543))) (node (node (node (lf 368669) (lf 16643981329) (lf 368669) (lf 368669)) (lf 11879686309) (lf 16040845519) (lf 3326211)) (node (node (lf 30238650343447) (lf 126458199326806) (lf 30238650343447) (lf 30238650343447)) (lf 1515577) (lf 8389353557) (lf 3227955)) (node (lf 12684861589) (lf 8523341883) (lf 15503777959) (lf 3506533)) (node (lf 100616656707747) (lf 47834057990211) (lf 17248936173) (lf 14228168788))) (node (node (node (lf 1302673) (lf 138548666662936) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 6107586579) (lf 3326221)) (node (node (lf 7896026205551489900678) (lf 139653681234026) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136901614297241) (lf 6376054863) (lf 3350935)) (node (lf 14966595743) (lf 140200551866551) (lf 16040960235) (lf 3342703)) (node (lf 10920688686960707141640) (lf 1477224663142154248) (lf 3080313) (lf 1105937)))) (node (node (node (node (lf 1597587) (lf 15704342535) (lf 1597587) (lf 1597587)) (lf 58827831861283) (lf 893005) (lf 16980476092)) (node (node (lf 1543675923) (lf 136351656640566) (lf 1543675923) (lf 1543675923)) (lf 3691405347) (lf 119311441649815) (lf 3473689)) (node (lf 1269787) (lf 105016045559963) (lf 1144036915530023070) (lf 3178833)) (node (lf 3422855203) (lf 5033730115) (lf 16980484269) (lf 3416479))) (node (node (node (lf 1122439) (lf 589841) (lf 1122439) (lf 1122439)) (lf 7315234859) (lf 6375989319) (lf 141304359002361)) (node (node (lf 10182981046451145187332) (lf 15704342600) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 11437260579666835947558) (lf 6107521051) (lf 3457321)) (node (lf 981886983952629915) (lf 12685107373) (lf 23891312676) (lf 3277149)) (node (lf 11611218085) (lf 97926090784102505085681668) (lf 17114718439) (lf 1187973))) (node (node (node (lf 1679505) (lf 17046683665) (lf 1679505) (lf 1679505)) (lf 15906218149) (lf 5436448841) (lf 3482023)) (node (node (lf 47832447049751) (lf 139652339056726) (lf 47832447049751) (lf 47832447049751)) (lf 31339772715033) (lf 1024085) (lf 3424567)) (node (lf 2214846487) (lf 8523341871) (lf 15638257833) (lf 3457383)) (node (lf 127005875314855) (lf 98531217821735768159698950) (lf 17248886993) (lf 14630821978))) (node (node (node (lf 1433735) (lf 11274879016) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 5704933397) (lf 3260687)) (node (lf 31338296188951) (lf 136901614182553) (lf 8523603999) (lf 3522881)) (node (lf 12819095703) (lf 140200551833759) (lf 15772246187) (lf 3424627)) (node (lf 97318121824421) (lf 58829979639883) (lf 25233924152) (lf 11274616839)))) (node (node (node (node (lf 73733) (lf 16912449543) (lf 73733) (lf 73733)) (lf 129204361732267) (lf 14027432133) (lf 210015244632126)) (node (node (lf 5570224147) (lf 116560715481146) (lf 5570224147) (lf 5570224147)) (lf 11289668611578869858322) (lf 118761685827734) (lf 3195163)) (node (lf 50031738707987) (lf 104466222637210) (lf 6376005665) (lf 3375445)) (node (lf 11208532131) (lf 13356277955) (lf 61030076833871) (lf 3359103))) (node (node (node (lf 40134926082057) (lf 14362001425) (lf 40134926082057) (lf 40134926082057)) (lf 4094009381) (lf 14027448519) (lf 141304291885304)) (node (node (lf 14295408787) (lf 117661971955796) (lf 14295408787) (lf 14295408787)) (lf 11437260579116744491030) (lf 14899962010) (lf 3260715)) (node (lf 4093911069) (lf 139100906021021) (lf 196819964190790) (lf 3408225)) (node (lf 56627600613411) (lf 954875284410613892) (lf 17114718383) (lf 11275378728))) (node (node (node (lf 1679517) (lf 102264782405656) (lf 1679517) (lf 1679517)) (lf 3288719403) (lf 6107603027) (lf 3178761)) (node (node (lf 100615582834835) (lf 138553095848026) (lf 100615582834835) (lf 100615582834835)) (lf 8120639513) (lf 8389304397) (lf 3178809)) (node (lf 4228112411) (lf 69823216705591) (lf 1925227) (lf 3391851)) (node (lf 8486285992611741450374) (lf 963883583311200390) (lf 1153052362330144944) (lf 15704563818))) (node (node (node (lf 1695919) (lf 126455112319016) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 14497259716) (lf 3490067)) (node (lf 10330428896601853558792) (lf 34638710399003) (lf 69825364418639) (lf 3162439)) (node (lf 2214846493) (lf 1144019321196232862) (lf 7315742797) (lf 3252619)) (node (lf 128105521160359) (lf 120410416455883) (lf 141303956054201) (lf 12482723847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaa247bc2dd10e5 0xb542fb48f98186 0x23ee06184828bef 0x17c43b987a10f01) (w 0x19543cc48fd8bd6 0x2406339806c91ff 0x1b432287910ce5 0x71c0e48903800e)) (q (w 0x241e1af861e920b 0x101c484c5090979 0x164c2c880629217 0x19743c085ee8b27) (w 0x14d2487c727121b 0x1e8436949118356 0x17d415b87811227 0x19043c78664922b))) (q (q (w 0x1a48bc00700a2 0x75414249198c82 0x14432386669237 0xada48fc673123b) (w 0x34c15c4921838a 0x249632b874c9247 0x18d2493c131097d 0x1d5a494c3730a1e)) (q (w 0x24b636c892b8ee2 0x24be06b80d51209 0x24c63a487970f05 0x16f4499c6390c5d) (w 0xdcc1b88080926b 0x24e620e8610926f 0x18ba49dc5290035 0x1e843ae493d8c76)))) (q (q (q (w 0x24fe2be85668ebb 0x12724a0c25f0431 0x117c2f549438946 0x251e05f8480928b) (w 0x1d424a4c3b30a6d 0x1dac35f494b8f42 0x10ac1f846bf8d46 0xba4164494d87da)) (q (w 0x25462db85e4929f 0x1cac4a9c7870f49 0x122c21d853e92ab 0x1e242fc495787a6) (w 0x1c2a4acc7090cae 0x256e1f6870b8cb2 0x19744aec7810bf1 0x258632e86e092bf))) (q (q (w 0x1e22357c77f0d5d 0x259638489638ee2 0x12824b3c3cb0a7d 0x252c3c049698a0a) (w 0x1e7a4b6c53f12d7 0x25c63c0896f8f42 0x18224b9c5f90c3e 0x1e5c390497585e6)) (q (w 0x1d343b8872492ef 0xf0424f497988f6 0x25f617282c892f7 0x2024bfc9710be5) (w 0x17ca4c0c50f0b7e 0x141431949838f06 0x261e4af86d2930b 0x1ada4c4c5070941))))) (q (q (q (q (w 0x139424e496392c6 0x263627586209317 0x181a4c7c4e50c41 0x128c30449918946) (w 0x26563cb87949327 0xf6c25049978f06 0x266e2db86309333 0x13124cec3b908fd)) (q (w 0x1ada4cfc503080e 0xba416349a18cae 0x269622e847a9347 0x1ef41e681d70fb1) (w 0x844d249a787da 0xcec18f49a5804a 0x19743cf86209353 0x122c21c861c9357))) (q (q (w 0x26be4b88620935b 0x26ce27889b18be6 0x191c34f84eb0245 0x1a7a339c06d0ce6) (w 0x10ec30f469f8f22 0x5ec1c049b58c42 0x19543c285f0936f 0x1e1c37a49b98dea)) (q (w 0xc9c1c549bb8f0a 0x26fe3c7869c937b 0x1bc24e0c6550f09 0x15124e1c6d30f42) (w 0x254c30f49c58b3a 0x27263a28698938f 0x17cc08189cb8f16 0x273e2cb8062939b)))) (q (q (q (w 0x18724e8c7970e91 0x1e2c2f949d392fe 0x275e34c89d58cb2 0x148c4ecc42f0c39) (w 0x6ec4a749db89ea 0x277e174860693bb 0x1d024f0c5550c05 0x9fc04049e38caa)) (q (w 0x18c44c0863293cb 0x1cf64b7873c9303 0x25f24f3c3471345 0x7c4e649e983ae) (w 0x24343cf49cd8042 0x27324f5c61f121b 0x18ba4e6c18b05be 0x27be28689ed8b8e))) (q (q (w 0x1f224f8c4f10c41 0x253c0dd81f1134e 0x1c240128023003e 0x40c34b86570d6e) (w 0x150a35bc021003e 0x1f643e489a7879a 0x1d624f9c1bb03ae 0x1f244f983cd12b6)) (q (w 0x1ef44a781d70fb2 0x1adc012801f05b6 0x34c3e0818b0192 0x256e2ca89ce8d6f) (w 0x273e01280230a6d 0x1d1a4bcc9791291 0x1e1c35a49f392de 0x27d62d3861c8d6b)))))) (q (q (q (q (q (w 0x150a35cc65b0d71 0x27de4ae865d0ea2 0x40a4fcc1310649 0x263c24e49fb8316) (w 0x40c348865d0f3e 0x27f6010801f0316 0x148a4ffc2e90c11 0x3244fe4a0189ca)) (q (w 0x18ec3f449fd8fa2 0x18f43f249fd93fa 0x280e25187cd09ae 0x1f024fec7d113fa) (w 0x324502c3551346 0x1f524fec9fd068e 0x1f32503c5050996 0x1f94503894309ae))) (q (q (w 0x3244fe87e90c6e 0xe7c1f049fd8fa2 0x1c241f687c8873f 0x127c1e08025003e) (w 0x195c34b89fa940f 0x281e010801f140e 0x135c19386150fc9 0x1a5432a86f50716)) (q (w 0x8400f818b0206 0x281c3e84a098f9a 0x26143ea4a078192 0x14841f84985898e) (w 0x28262518a088a43 0x1fa2502c3471409 0x28241a38a05130a 0x27f450384a30f9a)))) (q (q (q (w 0x2024c2c7d10192 0x127c24e844b02f6 0x1ef44d1894f03a6 0x1eb416982db0f82) (w 0x18124feca030f66 0xb3c16d87bd0ab6 0x1f44064898513fa 0xd1c0dd82ca8f7b)) (q (w 0x1ade35b87bc930b 0x19ee03686510cf5 0x27623dec59500c5 0x27343f0442d885a) (w 0x4c405546b78d6e 0x158c18749cd817e 0x27f61e6853e93b3 0x1ef61a183410f79))) (q (q (w 0x1d1a501c0c30901 0x1e843934a059296 0x1cae3c3872a940f 0x27c4504c9550915) (w 0x1882505c3cd09e2 0x283e2788a0d86aa 0x1822508c5b11279 0x25bc3c94a13894e)) (q (w 0x285e0dd82c8942b 0x181250cc9a50fa1 0xbd43034a1b85ea 0x287e1aa861e943b) (w 0x1f722a7c54f0941 0xd7c4f84a218afa 0x28963c485ee9447 0x1c22513c59b13d5))))) (q (q (q (q (w 0x27042f74a298ee2 0x28b648686209457 0x28be32987830bdd 0xb22518c47b0e42) (w 0x24c42f74a33839e 0x235c25188ca946b 0x28e601f8102946f 0x15c04985990bcd)) (q (w 0x12844064a3b80aa 0xefa51ec039007a 0x1c3a1dfc3a10836 0x284091470f8f1e) (w 0x1dcc370830d0bd6 0x19e439d876c8143 0x1e52370c06d0b56 0xf34245476d945e))) (q (q (w 0x24663218918947f 0x14ca520c4bd1089 0x13ac5204a438766 0x19940284a4189ca) (w 0x24431c8950948b 0x62c07e49518126 0x292631c8630948f 0xbcc1064a4b8b36)) (q (w 0x244046855b149b 0x29460c58100949f 0x1394529c0c90941 0x20a40c585230202) (w 0xf8c1f28841094a 0xf9629f83c1079a 0xde452ac33b0c29 0x2966038806f14af)))) (q (q (q (w 0x29642ce8a4b10b1 0x166c2f1859905ca 0x24402b805507ca 0x1e0432e87510126) (w 0x1a643c286550e82 0x21442fa878b0cb2 0x20e41d9883d149e 0x148a525c84d0356)) (q (w 0x20a431784e50316 0xf8c42c8841094a 0x150c2cd859d079a 0x292c10281bb0a82) (w 0x197432a87510e82 0x2342fa87810f0a 0x20f452788510122 0x21340d588390766))) (q (q (w 0xb7c47c88289497 0x293c4288a4b059e 0x14cc41c83b3107a 0x2152525c7490356) (w 0x15ec2be8a4f8c22 0xa92525c84d1496 0x15f43078a59864e 0x167442c863910aa)) (q (w 0x1e0432e87510a82 0x6ec2fd88510bde 0x2440468205041a 0xd4c1c74a5b8f2a) (w 0x1b1c036828d030a 0x167c32186470ce2 0xf9433286670b42 0xccc198883d00a2))))))) (q (q (q (q (q (q (w 0x183c2998a43082a 0x1fb43d980830afa 0xb3c0f187950e92 0x1bd43c0865d0ea2) (w 0x1a643c286550e82 0x21442f7878b0cb2 0xf9617288310bfe 0x20e2323c59d143d)) (q (w 0x216431c885507ca 0x1e7c17288310c8e 0x21442f787810cba 0xf964268a5b0bfe) (w 0x15b42b4841107f5 0x6ac1f28a4a8823 0x199e06982ba87cb 0x292e11f82390721))) (q (q (w 0x254452dc5990bc1 0x24402b80550b6e 0x194438a4a5d8126 0x3242a7465187f6) (w 0x283c15e84e51082 0x21640dd8355141a 0x34c247454f94ba 0x1b4c3cf854e94bf)) (q (w 0x20c42fc87810cba 0x81c10681d7059e 0x2124048808d0aae 0x123a103c1ab07ca) (w 0x183c42a454f8782 0x8fc11c838894c3 0x247e48f806c94c7 0x1912532c18b0721)))) (q (q (q (w 0xd1c16646458f22 0xadc4e386d694cf 0x20e41d9883c94d3 0x15645264a6b8946) (w 0xf94424820710a2 0x81e0d58091011a 0xcec1bf86370c21 0x17aa1f2c07100de)) (q (w 0xcec41a8a4d852a 0x29be31e861094db 0x2986152832714c2 0x1374538ca6f10a9) (w 0x1904321866500a2 0x1ecc041846b000e 0x69c0ef4a738fda 0xb24302855514eb))) (q (q (w 0x20d42f582951062 0x18f405f833b01da 0x29842cc82a9054a 0x1bc3f8805700aa) (w 0x102a530c4a900e2 0x2fc09984c30752 0x18f430a84850676 0x119c53988450b32)) (q (w 0x15c02a805314c2 0x2986420807300de 0xd54424895110b1 0x254615d82b9038a) (w 0x10cc27386510c9d 0xa642b3848d000e 0x1b4c39389510bd2 0x62c08086910cba))))) (q (q (q (q (w 0x28ec418859b01a6 0x17fc30082e90bca 0x20a401f8a61059e 0xec41d6883d0952) (w 0x1ecc04980910766 0x1d7c0d5884d0fda 0x6b40d787950eea 0x14c41d58207105a)) (q (w 0x14c641c8a6b1082 0x2154328c57d0c1d 0x2442bd85e692a3 0x2b41544a618126) (w 0x29de22e847b14e7 0x14cc2bd857d14e1 0x155431e860494e3 0x21342988a7094f3))) (q (q (w 0x7ac08145318e92 0x196437a86990722 0x17e43c2878b0caa 0x14ca538c2e10316) (w 0x29c253dc57f076a 0x29fe5398a7d864e 0x14c442881ab054a 0x245a540c207105a)) (q (w 0x11ec26c846108c6 0xecc53d82a9015a 0x20a42528839107a 0x1fb43d980831502) (w 0x1d2439081ab109a 0x81c41681ad035e 0x20e4521883c9503 0x135c41e4a83894a)))) (q (q (q (w 0x2a1e0e28542950b 0x2d2544c2cf0bf1 0x1a243218681028a 0xc9c1c5816101ba) (w 0x40405680970556 0x1ecc157818b0206 0x2a2e01f82cf0fda 0xbe2546c3ab0909)) (q (w 0x196437a86991516 0x2a243c2878b0caa 0x20b442884731072 0x1a2406e4a8b9052) (w 0xd340f586430202 0x1441c583910cca 0x2c441a818b055e 0x29f419d82f9015e))) (q (q (w 0x1bd434c82ab064e 0x1e143c586550cb2 0x1fb43d980831512 0x20f453d8829059e) (w 0x6bc4208a811516 0x2144103882d0356 0x2be42687490a62 0x14cc53ec57b0c2d)) (q (w 0x199426c8050951f 0xebc00386410c86 0x1fb43d98083151e 0xa84063809514f6) (w 0x213402987b7015e 0x21045408a8b107a 0x20b40d781ad0a62 0x2be0d58749040e)))))) (q (q (q (q (q (w 0x2bc547c4d710a9 0x81c0d58a8b107a 0x2be4208a810a62 0xd2450684f70141) (w 0x1a7441a8859052a 0x190c193833b0c72 0x14433286170c22 0x19743cf84c709b2)) (q (w 0x15fc54488550f02 0x20f4418857b0afa 0x2bc25282e71506 0x1ecc04188411502) (w 0x21440d78749109a 0x286103882d0a62 0xb9c1558a6d1061 0xa742f540af8216))) (q (q (w 0xebc19d8007106a 0x19040578a77054a 0x215402886650c86 0x1ecc04184d709b2) (w 0x6ac257845d0fda 0x2112085c83d090e 0x29ec08544af8986 0x1d24390884d107a)) (q (w 0x20b40d681af0eea 0x42e29880a1040e 0x20a42988a7f10a1 0x81c416810b11f2) (w 0xd2415c469d8356 0x1a74152472181a6 0xb3c523469d8356 0x14cc20a805091f3)))) (q (q (q (w 0xcd2536c57d0666 0x1ba45368a77828e 0xa7c36686430cca 0x21343d9808305fa) (w 0x1b3631c863285fb 0x29fe27284f110b2 0x119417f83f90971 0x1cdc003833509c6)) (q (w 0x190c32686410dd6 0x104c02886650cd6 0x182c53f8523028e 0x21343f687b30106) (w 0x246217fc34708e6 0x17ac332846588d2 0xbf417f885514da 0x7ac07a8a71071e))) (q (q (w 0x1ccc3f687b30106 0x6b40d787750e92 0x1e1432a87410dea 0x2b447c80d3019a) (w 0x17d43c586590d32 0x14c4428810b059e 0x20b434e80a1109a 0xf141f640a1840e)) (q (w 0xec429940f5875a 0x27ea17fc57f05fb 0x196434c80ad0142 0x1a7416785f50f16) (w 0x6ac155853110a2 0x20a406182aa8143 0x28608581ab0142 0xd2415b81e50711))))) (q (q (q (q (w 0x2bc19d85e9106a 0x20c419382cf0356 0x1974369895105ce 0x1e1432a86f50f02) (w 0x2be19382cf0bea 0x166c2db85411091 0x79442c86390c62 0xe2c1c88347069e)) (q (w 0x215419d88350316 0x1e0432e87510ca2 0x17d43c286550dea 0x2bc4148327059e) (w 0x14c4428869d0142 0x1dd43ca8207105a 0x16742a040a1909a 0x42e51780a0815f))) (q (q (w 0x1d2a103c2e90549 0x156c106453191fe 0xae2320c091011a 0xcec51d4643852a) (w 0xfc08180ad0556 0x6ac04888390316 0x18042ff82cf0d26 0xbd441482f3105a)) (q (w 0x284329810b10a2 0x196629886508c9b 0x2b415546658a66 0xe1c08183270d33) (w 0xadc0f281e70316 0x193441a8349052a 0xbd441688311052 0x6ac16782f305d2)))) (q (q (q (w 0x194c37986d50d26 0x193608588510142 0x40a34ec1ab0551 0x20a40c5803f05b6) (w 0xe1a39bc4a71072 0x62c16d810303d6 0xc9c1c3c2c7068e 0x32406982a51062)) (q (w 0x21040d582db148e 0x20b434e80ad0e6e 0xb1c1f2834491f3 0x14cc41882a50af6) (w 0x195c3b9874d149a 0x11ec38f87250cba 0x20f441c845d0766 0x23e441484a9020a))) (q (q (w 0x1a7405687371082 0x20b402a8053106a 0x2a121f2c1ab0c82 0xe1c418471f8952) (w 0xb6c52380c901a6 0x2154420871f1052 0x2b4193833b0e6e 0x20b41f282a9054a)) (q (w 0x42c428864d0c82 0x28432986930de6 0x13c430e40a18356 0xe1e2cd88590217) (w 0xf9632a874b0a69 0x21542be86510f32 0x14fa320c0a1109a 0x1c7e1e6864d8b3a)))))))) (q (q (q (q (q (q (q (w 0x20c239bc2a10c09 0x12440e280c9129e 0x18bc2ad84e5105a 0x6ec2cd859d10b2) (w 0x23e61e685430a7e 0x20e447c85551091 0x1d1c32e87270ea2 0x28442687370a6a)) (q (w 0x23e62e585e48e6f 0xc9c320863d0e6d 0x196e32d86f68e6f 0x14ba37bc7ab0716) (w 0x29ba47fc015002e 0xc9c32087370af6 0x179c2aa852e8c83 0x15ec2be88550c7a))) (q (q (w 0x1cde42680930122 0x1c9423d845f095d 0x1cdc29c874d0cae 0x5400b80a70816) (w 0x128c535883d018e 0x14c3db86411082 0x2b4050807300ae 0xb7c2fa405381e6)) (q (w 0x1d243298783095f 0x14c42880a10a6a 0x194e31c86108c83 0xd3c32bc18b0715) (w 0x216239bc2df0e4b 0x195437a87370ca6 0xcec41a84af0f0a 0x19042bd857d10aa)))) (q (q (q (w 0x2134193805310a2 0x19061a7898c80a7 0x15ec2be861710a9 0x14d239bc053109a) (w 0x1d3651a87370142 0x18543a6863d10a1 0x1c7c424405380a6 0x117447e471f8aaa)) (q (w 0x254651a85348e9b 0x15542cd89fd1091 0x24c0488a3b0bc6 0x28be02b80550b32) (w 0xe1a0c1c1830a45 0x28bc2fd85e10c76 0x20f425188391082 0x19743a8879f09ae))) (q (q (w 0x24c04885350e8e 0x215402b80550b32 0x13c442c43878142 0x28ee1798604945f) (w 0x14c4a8838710a1 0x185a029c0a10e6e 0x28d44a44387864e 0x30c41e88390e6f)) (q (w 0x214405080531052 0x11741d9897894db 0x29b425388411072 0x14c41480c3107a) (w 0x2152029c0a1015a 0x25e62be8a610c7a 0x18ba530c2ed0591 0x122c29f84e50b36))))) (q (q (q (q (w 0xf3431d87270ea2 0x15542e585e28e4f 0x1c42bd89790bf6 0x2134049809100e6) (w 0x12141d183ba8b97 0x29b602980570f6e 0x20f2527c4d7149d 0x1c9c22e8a6d94da)) (q (w 0x19742aa88391092 0x252453647278e8e 0x1c9e05087271072 0x20e429a8a050e3d) (w 0x213439388590b96 0x166c2f045cb8142 0x15431e861d0b32 0x1c7e049809100ae))) (q (q (w 0x1c7c2f2859b0215 0x14d43a3865d0f3e 0x24c04884f112f2 0x216442685cb0142) (w 0x14fc1e688388e3f 0x29742f288490b36 0x1c7c04980910c76 0x14d43a3865d0ea2)) (q (w 0x213405085cb12f2 0x16c42c585e28b97 0xde238fc0930122 0x1c4037833b13be) (w 0x27564ea872e8e4f 0x34c2464a6d891a 0x29fe503878094e3 0x20a23c2c9e30f09)))) (q (q (q (w 0x23416782df0226 0x149c49d4113811e 0x1dd249dc7f10f6e 0x17aa4f1c7290f2e) (w 0x1b6a540c65d0ee6 0x1502541c72f0e8a 0x1e7c5064a85838e 0x1e1c3aa465d8cba)) (q (w 0x1b5a544c7a50f3f 0x2a2e3d286d78f0e 0x17ba548c1c50a81 0x19743c047858f0a) (w 0x15ec299465d8bde 0x19543d2861c9527 0x15542f246558eaa 0x2a5604980910c7a))) (q (q (w 0x287254bc90d0c39 0x15d41924a99894e 0x2a6e06182f88aeb 0x18c254ec0bf0555) (w 0xadc2a083470b36 0x25ea369c6d30ea2 0x6ac103497b8192 0x3242484a9f8a6a)) (q (w 0x1d0e3a287429543 0x2a8e1a482d50571 0x178a552c59d152d 0x1d5c29f4aa78b36) (w 0x122c39687578ee2 0x17ba555c3cd1553 0xf34247496d92da 0x19d633a806c955b)))))) (q (q (q (q (q (w 0x2abe15c892f056d 0xb12558c34f0c3d 0x1c241f64ab3868e 0xfc0f847098ee2) (w 0x254c3bb4ab5838a 0x21324a9c5eb0c3a 0x2a542c588490b3a 0x24c048859b0bc6)) (q (w 0x1d464af8750956f 0x18ba4afc92b0e59 0xfaa55cc6390b6e 0x15dc1924abb8766) (w 0xd5416a8972957b 0x1b7637c86dc92e7 0x1c1a4c3c9870579 0x15dc26247078f0e))) (q (q (w 0x1d5e3ab87a6957f 0x187234ac7870d29 0x2b0639787450f52 0x1c8a3a5c7870e95) (w 0xdbc16647238f0e 0x19dc3b5868e9587 0x1d9a562c06d01b2 0x1f3c3de47678f1e)) (q (w 0xa401684848f7b 0x1ef41a1895b158f 0x122a3dec6530c2a 0x256a4f1c5eb13c6) (w 0x14ca564c029029e 0x102a502c53f140a 0x1e3c3384acb8742 0x2b360a584c28ce3)))) (q (q (q (w 0x202567c1770941 0x18ec52a4ad1903a 0x20b455a883095a7 0x1e5c35982f305d2) (w 0x20a441c85390e92 0xb3c2538a6b0142 0x173442486050c06 0x1d262bd863b0b6e)) (q (w 0x180424a8a750591 0x1bc3f8872706f2 0x17942ad861500e2 0x1d243178631152a) (w 0x24c38f865315a6 0x184238fc63b0122 0x128c24045d58baa 0x17942ca845a8e4f))) (q (q (w 0xb424147498bbe 0x143449a482d8052 0x16fc1b8863094d7 0x279601d89e494eb) (w 0x18c428784930aa6 0x16dc55c89e10aaa 0x2ad6535871f0c76 0x204569c173097d)) (q (w 0x18cc3178a3d0b7e 0x1c7c31d84870a0a 0xe9c1f04a3d94d6 0x5dc5358ab50942) (w 0x1dcc5264ad58a1e 0x2b5404047738f42 0x28ea526ca6b0e3e 0xecc4594a3b8ab6))))) (q (q (q (q (w 0x1dd43de89450a66 0x1b543d087970e8e 0xd1c51e82b70da6 0x1d242ea85e30af6) (w 0x16fc31d871f14d6 0xb440e28a4d04ea 0x256c1a186148da7 0x17aa3dec7bf0f43)) (q (w 0x1b4c3de47758eea 0x1d242ea85e3052a 0x29ac52685bf04ea 0x1e82369c63b0e3e) (w 0x17542f186d30f8e 0x29342df82750e92 0x18ec38f8a6b126e 0x1b4c3e187a08da7))) (q (q (w 0xdd43a485d50bc6 0x29ac52685bf04ea 0x1e82369c63b0e3e 0x178c55a86d30fb6) (w 0x1c7c53587490baa 0x293413a85bf0c76 0x16fc13a87490ab6 0x29ac31d871f149a)) (q (w 0x29ac38f863b1302 0x4c008852e8bab 0x18c455a85d50b62 0xd2415b46d38c76) (w 0x1d2616882950e3f 0x1dc4a78a570da5 0x175401c803b00ea 0x108422d45d58c76)))) (q (q (q (w 0x1b4e19688a68843 0xaa4152814f018d 0x1ef631d86028f43 0x122a49bc17b06fd) (w 0x251627785230856 0xf7c21f844d0bc1 0x1d564e387549303 0xf342f78a7f0921)) (q (w 0xdf403d837a938f 0x52c49c806286f7 0xdf625f84bd04b2 0x76c1664a3d8c2a) (w 0xa541af830c949b 0x29ae0eb82c494af 0x230237fc78f0dfd 0x1a440804ab588ce))) (q (q (w 0x2b5e282863495ab 0x2b6614381bb0415 0x2a5a56dc4e50c39 0x167430e4add89d6) (w 0x2a5a570c4eb15bf 0x170431a4ae389e2 0x1e5c3ca860e8b83 0x2b9650a860e8f2b)) (q (w 0x29c2573c1a50639 0x98415b4ae98bd2 0x1dfc37e4aeb84c6 0x191632280068dfb) (w 0x230256dcadb0935 0x119c2454aed8996 0x1cec3364aef89f2 0x13dc310466d80a2))))))) (q (q (q (q (q (q (w 0xada579c36715e3 0x8b257ac26f04da 0x19c4036424d849a 0x2bde111831c8ce3) (w 0x2be62c6858f00c5 0x1e0a57dc175063d 0x1e5c3af47958f2a 0x15ce2b984c28ebf)) (q (w 0x179a3cac7950be5 0x12f2221c5df0886 0x13ac4d84afd880e 0x6cc0db822c95ff) (w 0x17a42a785529603 0x153e15e82b90376 0x2b2a1dfc02d077d 0xac0dc4acb8836))) (q (q (w 0xeee01683ba8373 0x7820efc03b03bd 0x23c0c641e18076 0x3c601c80f0831b) (w 0x3b2077c03901dd 0xe407540ed8072 0x2506119894081d7 0x63a022c0370089)) (q (w 0x244149418f811e 0x31e01480c68527 0x11a22dc09308b5 0xb41de4047806e) (w 0xef601e83e0805b 0xe7a1efc03d07bd 0x24c210439f807a 0x2ce01080b287c3)))) (q (q (q (w 0x1162021c01f0085 0x8405b44218116 0x10600f8040816f 0xf5a1dbc025076d) (w 0xd41ea43d7806a 0x72e01981ca87ab 0x37206cc03101b1 0x8c0d840dd8062)) (q (w 0x2d601080b48363 0x36a146c0890519 0xf44c040db8062 0x2416019890488b3) (w 0x1a497c031125d 0x192c00346498c92 0x1e32780068c97 0x142327c66b00a1))) (q (q (w 0x19bc02846698cd2 0x19ae33b806c80a3 0x28a036c67900d9 0x19f4051466f8cfe) (w 0x59e35281668147 0x9120cec6a70339 0x1b3c14f42458d86 0xa7e368829e8cef)) (q (w 0x11c21cec6fb0739 0x1de42f544718e3a 0x19f63bb85ea8cf3 0x17aa33fc77b0bd5) (w 0x1dc412245eb8efa 0x1a963a2872e848b 0x1a6a337c7450cdd 0x1be4373469b8df2))))) (q (q (q (q (w 0x1b0e3cb86e28d4f 0x672367c7970e65 0x1e5c3ba419d8f2e 0x28e3c380a28da3) (w 0x19f21cec7870739 0x1e3c344467d8f0e 0x1aee3c786ba8d13 0x1af2341c7910d05)) (q (w 0x1e4438846bd8f22 0x19863bf86608dc7 0x1a32342c77f0d09 0x1dfc355468d8efe) (w 0x19263bf86488d57 0x192a33bc77f0ced 0x1dac327464b8ed6 0x19ae3b5866a8c9f))) (q (q (w 0x198a036c73b00d9 0x1bbc00346638dde 0x1463778050800f 0x6a01cc0390035) (w 0x1eb400d407980f2 0xde01b801a8dcf 0x6a01dc03b0035 0x1d400d403d807a)) (q (w 0x1de03b801a80eb 0x6a377c7ef0035 0x204400d46f98fe2 0x1c46400801a8df7) (w 0x6a38ec7f90035 0x1fd400d472f902a 0x1cee402801a8e67 0x6a3a2c8190035)))) (q (q (q (w 0x207400d476b904a 0x1dd6410801a8ee3 0x6a3bbc7fd0035 0x203400d47799012) (w 0x3e00780808037 0x202008c0110101 0x1ec404040138026 0x10e01780428103)) (q (w 0x10a020c02f0081 0x2140204043810a 0x11601380448083 0x1b9a023c027008d) (w 0x9c01b46e7803a 0x1bbe3da86ee806f 0x20237cc7b70df1 0x1f5c37d40818f6e))) (q (q (w 0x1c463e387108df7 0x1cba38ec7bf0e39 0x1eec399472f8fb6 0x1cee3e5873a8e67) (w 0x1daa3a2c7df0e89 0x1f8c3b8476b8fd6 0x1dd63f387748ee3 0x1de23bbc7c30eed)) (q (w 0x1f4c00d47798f9e 0x1dee0d785348037 0x71415b89c30711 0x1df614a834905a2) (w 0x102420183bb08fd 0xa9c12a81b88eff 0x5405f87878552 0x1e4626586fa8f1f)))))) (q (q (q (q (q (w 0x21723cbc0e7058d 0x216a3d6c2db05a2 0x1ec63d6887305a6 0xa92023c08d008d) (w 0x5e407647bf8346 0x1e403a85188faf 0x145403e85108fbf 0xac01482a88a23)) (q (w 0x1f9e03d85188a2b 0x221c4748a871135 0x1fc61af86208fdf 0x19423faca0d1111) (w 0x15f429947f9865a 0x20060ba81328ffb 0x14cc402c57d11dd 0x20361a786209013))) (q (q (w 0x132c46d47f58fea 0x20560bc80ee9023 0x206601e8039093d 0x225240ec4cb11c1) (w 0x34c24848218afa 0x17dc4cb8650904b 0x26063b887770e8a 0x2c0e1a4832d0711)) (q (w 0x2c16286850f0025 0x15e2583c4cb11b9 0xa5415b4b09843e 0x235c27388e09617) (w 0x13ac27888cc961b 0x1232586cb0d161f 0x1a7c4804b1188ce 0x1c0600387009627)))) (q (q (q (w 0x2c563f886d10f45 0x19d258bc7a31019 0x16043bd4b198d1a 0x9162c082449637) (w 0x1bea090cb130241 0x2114009800f0022 0x22c0438522908b 0x2c761a4889a9627)) (q (w 0x245a58bc6d1162d 0x324163411f823e 0x12a41778606963f 0xa2c10982449643) (w 0x1812122c1af0652 0xd8448f4b238aaa 0x16744a94b2586c6 0x2c9e1af82b892a7))) (q (q (w 0x2912594c65b0f55 0x7140574b2b8e1e 0x2cbe07282c6965b 0x240a598c4c91489) (w 0x1b42599c1c3037e 0x39424e4b3588da 0x294259cc4a5166f 0x204c48f4a51807e)) (q (w 0x128c3014b3b908e 0xf5e1ca83d6967b 0x1d962c480510ec9 0x250a59fc46f0c91) (w 0x24625a0c4e50192 0x24725a1c46108c6 0x1eaa5a2c4d909aa 0x169430f46a78d4e))))) (q (q (q (q (w 0x18c1d08acc968f 0x2b1c24284230776 0x29c4004acd84b2 0x53c03189390986) (w 0x9645638a3d159a 0x2b2a12cc6150c22 0xdf43084939888e 0x1ce4271437d8c2a)) (q (w 0xfc1f8473980a2 0x4c007803a947b 0x2d2622e867c959b 0xe2a5a5c0d310b5) (w 0x11742464b4d830a 0x2d46230867c969f 0x1afe09186bf0435 0x36a5a9c3b30a75))) (q (q (w 0x2c6615c8af51632 0x7b25aacb451201 0x12fa5abc26504da 0x2240fa4b59822e) (w 0xf7456641f5810a 0x140c5664b5b83b6 0x2d765ad81db0942 0x262a5afc45d11ad)) (q (w 0x694115498b8192 0x1184231864496c3 0x2d962788b4e96c7 0x24625b3c3b307d9) (w 0x28244fa4b69853a 0x10e42454b6b89fe 0x26b627f89ac96db 0x11c25b7c4a7166d)))) (q (q (q (w 0x48a238c001000a 0x26c2464b718d46 0x6641884b7388d6 0x7c35b80fe96eb) (w 0x12a443240218042 0x2ce44694b778946 0x148a5bcc4e509e2 0x16744724b7b88aa)) (q (w 0x25c235848c96fb 0x122c04f80d896ff 0x1b0c1864b818922 0x225c5bc886c9707) (w 0x2e16008877096f3 0x181a5c3c0110e39 0x13bc4804b898952 0xf241f74b8b82ca))) (q (q (w 0x26c0914b8d88aa 0x135c576415d82ba 0x2e3e196865695db 0x245220cc41908b5) (w 0x161c3074915838a 0xa740914b91865e 0x2e3a5c9c30b061e 0xa545934b95869e)) (q (w 0x2e5e2c3877a964f 0xcbc30782370615 0xfbc1eb83f0846f 0x104c29143d7807e) (w 0x2e6e0ba84c29733 0xc325cec03f07d9 0x2e6c25e4b9f82ba 0x2e8622e848a9737))))))))) (q (q (q (q (q (q (q (q (w 0x122a5d1ca070e05 0x1d5c4fa4ba588d2 0x1b523abc5a70796 0x12942404ba7932a) (w 0x2eae04b80da9753 0x2e925d6c0ad0909 0x19843344baf878a 0xe8420d83ba8cc3)) (q (w 0x2ece0df85409763 0xe3a5dac1c51615 0x29125dbc2db0316 0x2e525dcc4dd09b6) (w 0x15543044bbb85b6 0xd4018848e977b 0x2f064928678977f 0x21e25e1c03f16cd))) (q (q (w 0x26fc0ae4bc588ba 0x2f2634d8730978f 0x9a44804bcb8202 0x29b622e8a6c84d3) (w 0x86e0ca82350435 0x20da5e6c4fb0c39 0x2f3e045808507e2 0x2f4624f844b073d)) (q (w 0xe227dc4fb13e9 0x123a5e9c0110026 0xaea1e2c469078a 0x24025eac2b904d6) (w 0x1d125ebc43702ca 0x3aa5ecc5270a52 0x171c31a4bdb82e2 0x24745eb4bdd8a1a)))) (q (q (q (w 0x2f86251849a97bf 0x2f8e33686ad0361 0xb125efc03517bd 0x6ec5594be585d2) (w 0x2f042994be78c3e 0x2fa620783b69783 0xae45ea83530ce1 0xc8c13d824c97ab)) (q (w 0x66410c4beb863e 0x92c192426784ce 0x34c438424b863e 0x2fbe36886d497db) (w 0x18a5f8c1290985 0x240a5f9c3410686 0xaf25fac3d107a6 0x1b740f981010706))) (q (q (w 0x1cb439889a10d36 0x34c1e6803f14be 0x257c2a14383838a 0xaaa5fcc48f17ef) (w 0x1742cc4bfb864e 0x30c1534bfd80be 0x300627887f497ff 0x1bea0b7c16f0319)) (q (w 0x2d3c233877904b2 0xae436d86a514e2 0x34005800901a6 0x128c41642598f6e) (w 0x300e22384c28f6f 0xed61da83af122d 0x2cca602c4d70ee9 0x2a9a603c54301a2))))) (q (q (q (q (w 0x15042bd828708a6 0x24ac29981f307e2 0x1b644e889a11452 0x1b660e28b0b0daa) (w 0x2d0c553c6a90361 0x16fc2de80809813 0x302e1de84a08103 0xe2c37a89c1095d)) (q (w 0x5d41904c0d8316 0x17cc3b8432182f6 0x304623388fc981f 0x1cca609c355056d) (w 0x2b1c3bc4c158316 0x2c00484d7158f 0x30663ba8c17801a 0x2bd61b28af50c3d))) (q (q (w 0x306e48e81631201 0x183a60ec76d0c1d 0x131c5634c1f865a 0x3086006800b0012) (w 0x51c611c1410715 0xe3c09f8388984b 0xd8e1b18af0827f 0x1e023c8c4bd0f21)) (q (w 0x142c25e4af19502 0x30a62858632984f 0x1232615ca7f14e1 0x1b7415d4c2d81ae) (w 0x30c61cb83fa985f 0x15f43ca4435886a 0xa5427882589867 0x1baa12cc7c706be)))) (q (q (q (w 0x29fc2474c358c9e 0xec420983ea986f 0xd9c06782b88827 0xae40b18620819f) (w 0x168c338436786ce 0x2dee2778b7a9873 0x17da61dc4e714e1 0x5ac0784c3d932e)) (q (w 0x30fe4dd838a82d7 0xdc41924c418be6 0xa0c1c04c43844e 0x311e21b853e988b) (w 0x1272624c2270649 0x9c252810f02de 0x26f202cc0590052 0x43c60a416f8cb6))) (q (q (w 0xaac193838b02fa 0x3400580090056 0xae40648029004e 0x195c39940278f86) (w 0xaa415582f5064e 0x18f44f0410f8fc6 0x2460b877502fb 0x7143ed800d0016)) (q (w 0xac15482f30e3a 0xa4006800b0012 0x270460787c3056e 0x2c00480270dea) (w 0x17c40874027801a 0x1b5c36e86f50f1a 0x2c004802b004e 0x1452013c029001a)))))) (q (q (q (q (q (w 0x9e013810f859e 0x1c44155833b1831 0x2401580270692 0x1f0c014800d0016) (w 0x1f8e19d82aa804f 0x1f3a4dec0290056 0x26f43ba882d09ae 0x1f0c01382950e22)) (q (w 0x9e004800b001a 0x1c44416c9bd1831 0x30562ea8c18981f 0x312e00680090016) (w 0x153a626c3471335 0x195a2a7c6d70e56 0x313e37a82ab064e 0x34c2ff8c4d0a9e))) (q (q (w 0x2400582f50e66 0x16dc62587d3001a 0xa401582a90c02 0x153e3e1810f004e) (w 0x34c15e86d7189d 0x71408782f50e66 0xac15482f30e3a 0x153c39787c30052)) (q (w 0x153e00680090016 0x2c2a78c150035 0xc922a7c00d0012 0x2042d8822d02ea) (w 0x1c443188a750c66 0x242a783470692 0x1f0c02d800d0016 0xa401582a90bfe)))) (q (q (q (w 0x34c5a7405b804e 0x2c40e086728a9f 0xc344da86210196 0x4040818b0b06ce) (w 0x1a5436b86c312de 0x1c9437a86f30de2 0x1f3c3e5818b007e 0x43c3da87af0f6e)) (q (w 0x1ccc179871d064e 0xa541aa82a905ea 0x1dd419d87c70f86 0x24005800d182e) (w 0x2c6014802b0556 0xcec05882590fa5 0x16c3f58c170eea 0x17fc155810f0f86))) (q (q (w 0xaa417a8733004e 0x2400580290056 0xd24607405b801a 0x24006800b0f86) (w 0xa40158bfa8163 0x1645c687d28383 0xa340f181e905f2 0x291448e86710d8e)) (q (w 0x16c3da87af003a 0x614014802b0552 0xa340f182f90212 0xaa402d802704c2) (w 0x247436380290056 0x9e3da801d0312 0x148202cc9bd0ee9 0xa343e781e90766))))) (q (q (q (q (w 0x1e245148261004e 0xe2c0a0891d0d8e 0x196c0e08389047a 0x16c3b885f30f1a) (w 0x2c4006800b0012 0x1ed420b801d021e 0xfb4215867084b3 0x6c40f5828907e2)) (q (w 0xa5c32483ad0a6e 0xaf415b81570532 0x19a452286ab04b2 0x7411e8141082e) (w 0x1e0c4e887b50f5e 0x1e0448987891452 0x196c0e0838b0712 0x2c43e185f30f1a))) (q (q (w 0x2402d8771021e 0x16212cc00d0016 0x2c458587110f2a 0x43c2f987811226) (w 0x2c004805b0ee2 0x2d4a02cc7c3001a 0x9c14687cf03ca 0x740a0891d0d8e)) (q (w 0x28a43c189d10f6a 0x164130838b0f12 0x196c0e0838904b2 0x16c3b885f30f1a) (w 0x2c4006800b0012 0x8e429a401d821e 0x196c1c4878313a2 0x43c05885f30f1a)))) (q (q (q (w 0x16c3b881c104b2 0x9e006800b0012 0x96401382fd0039 0x1dc42f9878313a2) (w 0x34005800900b6 0x118c368401d821e 0x7439d40278532 0x76006800b0012)) (q (w 0x16613582610711 0x195a02dc1df0599 0x1bca058c327068e 0x9fc0ef41e5932a) (w 0x10ae1b7863484b3 0x148631a85d10c65 0x5660ac815b0c41 0x19ce2e185090c69))) (q (q (w 0x12323d7c45d091d 0xb1a3dac46709ce 0x13e431047b7868e 0x1f2e1ac891e8f87) (w 0x12323dbc0c90f6d 0x32450b47cf89f2 0x114c14385e0942f 0x2fee2ce861e96a7)) (q (w 0x27d23e7c4670f9d 0x3a41664c0f89fe 0x1ec074805a982b 0x263260bc01d0016) (w 0x17bc625c78112de 0x2461086fa989b 0x18d2610c00d0016 0xe2c1a38c170102))))))) (q (q (q (q (q (q (w 0x196c29e85050316 0xb9c39985ef0f1a 0x7461082e90ee2 0x3400580090a2a) (w 0x1c92040c10f0382 0x2043f54c178382 0x17bc3c6865b182e 0xba417387710e66)) (q (w 0x2428a810f0f8e 0x20600e800d0016 0x20b260bc0e51815 0x204006800b0012) (w 0x20b61e68bc28103 0x2f0e14581af03d9 0x308628a82e70039 0x24006800b158d))) (q (q (w 0x1454174801c958f 0x1ccc416873a989f 0x17bc3c48a291842 0x1c745638c4f0ee2) (w 0x1f4c006800b0012 0x32416640818102 0x139c24547d38376 0x2b1e1e6882d88ce)) (q (w 0x145400e82e50101 0x30860b880ec8103 0x313e2c383310c1d 0x3400580091831) (w 0x16dc0588a489833 0x1e3432d80810fb6 0x7417487710bf2 0x3400580090a2a)))) (q (q (q (w 0xa401582ab021e 0xe2c1a787eb1832 0x1dc42fc878d0cb6 0x34005800905d2) (w 0x26f43e381c1021e 0x62c28a801d1832 0x2417387ba8013 0xb1a004c01d0a2a)) (q (w 0x34c07e400b81d2 0x760d68916801b 0x56c07e4029835e 0x70c5ab85408057) (w 0x7b411e891c8103 0x72058cb331202 0x2c200ec5350ef6 0x206014801d0102))) (q (q (w 0x6e2058c2e50371 0x43e15382ab05e6 0x30320d7c14b0265 0x128c40c41c185be) (w 0x2bc42f741ed8012 0x1eee21183ba8a2b 0x164a3e3c9d50915 0x2403145938012)) (q (w 0x1f6e004895a80c7 0x2be23d0c0090f41 0x2401e47eb8012 0x20660048818807b) (w 0x1e201dc0090075 0x2401c40798012 0x1d600480748073 0x1da3efc0090fbd))))) (q (q (q (q (w 0x245ae40778012 0x256e0048acc922f 0xdf24dec00916b5 0x245e9437d8012) (w 0x260048bf293ab 0x2282566c3951749 0x21a257cc8cf176a 0xadc15c81c501a6)) (q (w 0x5dc0764b5795f2 0x4c007873296b7 0x12fa5aec8290022 0x31409a4ba59806) (w 0xa5c3244bb5817e 0x8c29d4bd3804e 0x1c7c44c453b804a 0x9944804bf39156))) (q (q (w 0x300e30f89b502b2 0x1dda606c51d1881 0x20c4008800f0026 0xbf62c282fc9833) (w 0x12e40af813d0241 0x4f62368b3e8243 0x12fa0afc4a308fd 0x14fa236c507025a)) (q (w 0x11ac6034b3f9296 0x122c24885a708d2 0x11a64a58a07167e 0x1dba603c55912e9) (w 0xce40314c518cf6 0x314e1528339866e 0x31561648259058d 0x181262bc33b0639)))) (q (q (q (w 0x222262cc55b05da 0x12f44224c5b865a 0x10842914c5d898e 0xa7e325829e98bf) (w 0xeea630c3a30f75 0x281c51f4c638746 0x18bc22e874709ca 0x15ec2e688410a66)) (q (w 0x135c42a86110baa 0x318c23f883d0766 0x15c4f088491072 0x25bc56d46038c06) (w 0xf041e687471082 0x2adc2bd8a050a66 0x278442488390c22 0xecc547860310b2))) (q (q (w 0x20e4631847f107a 0x4c4261460380ae 0x14b405486f8956f 0xe9c422840b097e) (w 0x126c24e84eb1482 0x15c27284f11082 0x2b6e038806f00e6 0x2a3a52cc1ab14b1)) (q (w 0x180e3018c658c7a 0x180c41e8c6308fd 0x318c242460380ae 0x31a6278865498cf) (w 0x2fc296852b0df1 0x31b62428c6b80a6 0x15402b8a9514b5 0x187252dc0930122)))))) (q (q (q (q (q (w 0x14d43a3896f1482 0x102c4bc88590b36 0x21340508a5d14b6 0x15c29285270aaa) (w 0x23e24bcc60300e6 0x135c42a863d0baa 0x24c048807100e6 0x31942f348f992f2)) (q (w 0x15be04980910ade 0x178452dc58b151d 0x24447c856f14bb 0x24452e456f8126) (w 0x28bc55448f98126 0xf3447c859b0b62 0x15bc42085cb08ba 0x15be4bc88490c06))) (q (q (w 0x180c2fd85cd149d 0x296c2f148f98ade 0x17ec049809111f2 0x2902048c56f0c06) (w 0x167430e856707e6 0x15ec2cc85d510b2 0x25e4424805500ae 0x29bc5474055909a)) (q (w 0x1d1c4b7875d00aa 0x2842e589491082 0x20f441c86030122 0x1546358c6680ab) (w 0xeea02ac60300ae 0x1212048c3a300ae 0x1c642104093817e 0x172e636847e8adf)))) (q (q (q (w 0x24604884d7107a 0x12c22eac0c30961 0x252441c46038176 0x23e62be85348ebb) (w 0xe2a4bcc1310645 0x318c2e54a2f8302 0x24c429b45cb80ae 0x7fc1634a418bde)) (q (w 0x8f41c441ff859a 0x5141368c1a949f 0x14fc2a1848f0826 0xf3451f824108f6) (w 0x20e44a48a430766 0x28a44958a0712ae 0x1e243c089d112ee 0x210422e85ef0f06))) (q (q (w 0x20f43f680830f66 0x104e02a88510b96 0x2112420c3a70779 0x2a425f8a5b898e) (w 0x20f4038806f00e6 0x102c62e4a5d8b96 0x1cc02b86f90a5a 0x172c41e807100de)) (q (w 0x126c24e83a714ba 0x141452d40578826 0x2943d046f990b2 0x1c9437c4a5b8552) (w 0xcec52d8835059e 0x1c403780731052 0x196c209809110aa 0x172c41e85ef0f1a))))) (q (q (q (q (w 0x1be193805510a2 0xcec41a82951545 0x24442a805510a2 0x185c03780e51062) (w 0x127c0d5857b0192 0x20e442089491486 0x1e0c3c089d11226 0x24442a80730bde)) (q (w 0x214429e85cb107a 0x15e02b841300aa 0x284120855f0ec9 0x1ecc4a48a4309aa) (w 0x1e0c4e880910106 0x172c41e80570bde 0x136441c805510a2 0x194a02bc5cb107a))) (q (q (w 0x3cc259406f8af6 0x20c2038c5cb00aa 0xb3c16a810d01be 0x154428808f011a) (w 0x1ce02b88491276 0x17cc3c189d10eb9 0x172c41e805510a2 0x149402980730142)) (q (w 0x1c441480571092 0x2b6c55c885880a7 0x2124048885509ca 0x20a2038c05300ae) (w 0x20c408982df01be 0x24ec02a885105aa 0x14e02980571092 0x29141ab83591871)))) (q (q (q (w 0x1364039c6210c3a 0x15ec2c0865310b2 0x27444b78a7b0a66 0x14c2fc87830f02) (w 0x21543f680830f66 0x2124292884d0122 0x1c402a885100ae 0x172c41e88390766)) (q (w 0x15619d8a7c80a7 0x248a02bc4090979 0xcc41c4407186aa 0xd5c2d4861e8107) (w 0x281c4b789ac811b 0x24621d8b6c811f 0x2861e684690e05 0x1232089c2d50579))) (q (q (w 0x54099441382c2 0x248c54188248b97 0x162c30846f989e2 0x1ece1d283bc8ebb) (w 0x2d3a3f6c4eb1419 0x1502414c7a50e56 0xd540e288318eaa 0x20e616e85f0906b)) (q (w 0x14d241ec19f0371 0x21262be865114b2 0x1882426c4eb0c39 0x215627b885186b2) (w 0xa3242cc2e7058d 0x90c1c8493b8476 0xd644f8423d847a 0x29762548bbc935b)))))))) (q (q (q (q (q (q (q (w 0x27c2537ca890c45 0x9ac2a04a7d95ca 0x2f92541c5a90c3e 0x64c29a4a8f868e) (w 0xe44131828c952b 0xd2432142638716 0x2a8e0e782c48c87 0x185a554cc350669)) (q (w 0x6840dc4adb8676 0x2db6617875a8343 0x30c60dc2f10551 0xfac28d8a3e986b) (w 0x319627a89f498bb 0x1e8452d801518a9 0x39417382c898cf 0x31b64aa89f098d7))) (q (q (w 0xdbc1624c6f8922 0x40450b81f098e3 0x2c2a639c6950d6a 0x2d9446a4c7586be) (w 0x256a63bc8c911ea 0x14c4f2495b8022 0x220c0eb88e493cb 0x30860548c2098f3)) (q (w 0x4400780130e5d 0x14945ec4c7b80a6 0x2f6e0548bda97b3 0x2d823d9c4450f65) (w 0xe5c5f44b6184f2 0x2f5e01a8bd6872f 0x2cca59dc7d91675 0xd45fa4b338066)))) (q (q (q (w 0xe0e168838297d3 0x18a014c0230051 0x1c25fac0530292 0x14c4ad407185a6) (w 0x1dd2140c28112b7 0x14c0088013001e 0xc940d281de98fb 0x74c1624c7f85da)) (q (w 0x14c00789d49903 0xb4c1a48b8e9907 0x321e0548132990b 0xecc644c3cd1409) (w 0x32362ce88349917 0x2032647c995183d 0x2812648cc1f142a 0x862649c3cd0b3a))) (q (q (w 0x24fa64aca450d76 0x1e8c3124c9787e6 0xecc5024c998da2 0x7460e882089937) (w 0x32765588a15183d 0xafe1af8295057d 0x177221ec43d0831 0x2bc264fc57b08a6)) (q (w 0x2bc62fa845d052a 0x6c2650c5bd0c5d 0x30ca651c1c5038e 0x13dc48f4ca5865a) (w 0x32a60948322994f 0xbf40a3823f194d 0x19442be85a50a6a 0x32ae0bd8ad2994f))))) (q (q (q (q (w 0x18d2643c171190d 0x5c0764cad8b92 0xb32658c3df195f 0x257c2484cb381ce) (w 0x14b413d822a92bf 0x16c42bc8631196b 0x32e6341868a996f 0x2abe1a482d5155d)) (q (w 0x1c4265accb50af1 0x14c008800f0026 0x188c54485408e23 0x32f65e986689977) (w 0xf2e1e5845507dd 0x3aa22ac17b15f5 0x112425e4afb814a 0x14c0098b86997f))) (q (q (w 0x18c20184c0970f 0x14c19f833d062e 0x2e540f28c1e9983 0xce6029833883cb) (w 0x12125cac94b150d 0xa041664cc38846 0x142c5684cc58c62 0x2e12568c0530a12)) (q (w 0xaaa5c2c0530026 0x149c3b8425784ae 0x46433a4cc78a52 0x129424141198cd2) (w 0x332e2c585789993 0x4c008803d0aa5 0x3336029895b001e 0x333e46f87c311e9)))) (q (q (q (w 0x18a2c9c0530b25 0x14c022406380a6 0x1f6e02987da808b 0x1faa564c0531591) (w 0x14c58247eb80a6 0x4e0298012960b 0x42007c053001d 0x14c48b401180a6)) (q (w 0x26f602989bc922f 0x27521bec05306f9 0x14c00449d580a6 0x14e0298c528013) (w 0x314e295852d0e39 0x33462d985b5001d 0x295a669c9711561 0x335e3d18cd58d86))) (q (q (w 0xb4414b81bd1825 0x293e1218a4e99b3 0x1b8630f89b50dc1 0x2b6a66dc2dd10f5) (w 0x337e52a8cdd8ba6 0x2a6e1528a9b0555 0x18d416682eb0fad 0x18a670c36f18e2)) (q (w 0x18c2671c33f067a 0x16540044ce58b92 0x33a630a861119cf 0x2ba675c1b30549) (w 0xea32ac59d0caa 0xb7c4354ced839e 0xb7c16a885c99df 0x33ce176860899e3)))))) (q (q (q (q (q (w 0x18a19ec33d15ed 0x12fc25e81290806 0x17642e9825a95ef 0x33de0eb82c899eb) (w 0x2b6c15380c10fb5 0x16f464140c18676 0x17ba67cca750c62 0x30e261bc45d186e)) (q (w 0x6a41154c398b4a 0x11744f14cfb8af2 0x2c1658284a093c7 0xfc2fc89cb01fd) (w 0x149c01c40ff85c2 0x194445b49cb8a52 0xb946404cfd9176 0x34065ac830c99ff))) (q (q (w 0x1282681c09701b9 0x1282682c1dd137a 0x6a2a3cccd0a8e 0x341e009800f0022) (w 0xf6c1ee800f0079 0x342e1728a6a9a13 0x143c07485510941 0x177412982929a1b)) (q (w 0x16ec64142538bca 0x39c2504d0f8b72 0x5ec14180109a23 0x4c3b54d13889e) (w 0x113c1418d15801e 0x51439c4d1782f6 0x12d423981031732 0x145c259818b171e)))) (q (q (q (w 0x9144e487430cb6 0x17e43c4878b0f1a 0x21c42f688bd007e 0x221c27288570fd2) (w 0x344e6898d168e73 0x272a60ac3771829 0x4a68bc2cd1966 0xb3268cc37506ee)) (q (w 0x1b2c1314d1b83a6 0x347e2df8a489a3b 0x32ce00781dd1965 0x256a68bc1dd1a2d) (w 0x18e46744d218a1a 0x14a429387769a47 0x34862878d209a4b 0x47a693c14b026d))) (q (q (w 0x384250411b8236 0x33260618cc8823f 0x280a1b4c6ed06d1 0xa7454046ed894a) (w 0x34ae09784be9a53 0x130a0e8c1b303a1 0x3452696cba51596 0x16842a04d158022)) (q (w 0x2402698c1c31a5f 0x15021adc35b06ba 0x1c2c33f435d8ea2 0x1d461e6845d07d6) (w 0x3c60b880a901e1 0x34ce0bb81710649 0x18a654c3391951 0x1124317433f867e))))) (q (q (q (q (w 0x31a69ac509097a 0x34de15282ab05e2 0x234a69cc0190059 0xffc1dd4d3b89e2) (w 0x34fe26b88c69a7b 0x239a6a0c4d71195 0x350e47a88ed0caa 0x23526a2c4f1119d)) (q (w 0x12f26a3c8f509e2 0xa926a4c0191a7a 0xbcc6754d4b85e6 0x353e0e286549a9b) (w 0x34f600c8d3d1211 0x20225becb7d11d5 0x23cc47a85ef1262 0x2fec4f987fc9aa3))) (q (q (w 0x27ce47588e511e2 0x17bc47587fd11e1 0x185c1d5852d1aa7 0x18843d2874b1382) (w 0x34f46a884e5068e 0x185c6a4852d0756 0xa926a4cba5062e 0x1fc14985e30bfa)) (q (w 0x113c5d283170ab6 0x2e543a34d55897a 0x23a444d83cd0ffa 0x221c47788f511ae) (w 0x68c6aa4d57917a 0xeec030841b083e 0x227a6a4c0191a92 0x22f26aac8a108ba)))) (q (q (q (w 0x356646b88e9134e 0xdfa6adc1490265 0x34f46aec07d00fe 0x5cc2604d3d9a92) (w 0x17c44794d4982f6 0x24944b787890c42 0x27cc4794d5f8e8e 0x358e41c88869ac3)) (q (w 0x17c26b2ca891659 0xdcc0084d6799e2 0x17c1dd4d6986e2 0x546968d6b8266) (w 0x35b6296807b0032 0xf7a6b7cb291775 0x35b40084d718926 0x359a6b6cd3d1956))) (q (q (w 0x26ac40449af935e 0x33c46b38d5f0f02 0x357c4d788f49abf 0x2ffc178855c935f) (w 0xeac2948d61135e 0x441b58371068e 0x2b2c25e84e51956 0x34b418b86171a7a)) (q (w 0x1efa4d7cd6d1a72 0x107c1dd4d398bfa 0x26bc00c8d390bc6 0x34b418b82750506) (w 0x35b469e8cab0022 0x1841a249af8a5a 0x135c47a4d3980be 0x34fc4784d3d9196))))))) (q (q (q (q (q (q (w 0x1e6e3cd8c1e9abf 0x23c26b6c0a71ab5 0x17bc6af4d7389ae 0x35de1d180769aeb) (w 0x1ff26bcc0130059 0xb26bdc5ef1262 0x20643ef4d7d8746 0x36065d884bc9aff)) (q (w 0xa9a6c1c41f08b5 0x361e69c8d8585e2 0x9d42f14d898776 0x4c0078d6a9b17) (w 0x18b43158d831b16 0x34b40b98d810a12 0x178c2fd863e9ad7 0x16744734d8b9b06))) (q (q (w 0x2a40764d8d91da 0x1fc56584bc9b1f 0x35be6b7880c9b23 0x18fc3938d6d1a59) (w 0x1fc6c185190bc6 0xdfc6c882750506 0x35ae6be8cab1ad6 0x354a1ecc3d90079)) (q (w 0x18843d2874b1382 0x3c40c4d539aa2 0x324a6c1c5030026 0x22e446988e50afa) (w 0x23ca649c8eb11e2 0x1ce645688ef0e72 0x196c2fc865710d9 0x18843d287ab1382)))) (q (q (q (w 0x25f416482cf0e72 0x1fc13f8519094a 0x1394315837f06f6 0x321c2fd8bb1097a) (w 0xc9c6b6814b0902 0x35ac30b8d2d0c22 0x1ce66be8cab068e 0xe8656583a100f1)) (q (w 0x13941a383ab1aa5 0xe8c0f687de9aa7 0x2b426a9c36f1aa6 0x1e2429785ef0aaa) (w 0x1d142be8533124a 0xdc4484801318fa 0x18fc2f14d6b897a 0x35ac6bb83809b23))) (q (q (w 0x185c65583ab1aa6 0x4c41d084bd062e 0x35f439c89af1a5a 0x354e03f83788e73) (w 0x217a6b5cb830f05 0x29c66aa88a114e2 0x1932010c0210f71 0x2fec1e68d7d9512)) (q (w 0x23ac45c88d311ca 0xf345ce4d9391e6 0x223c57c887a9b2b 0x126c2538bda95f3) (w 0x2cb44424d978942 0x3666476889911ce 0x238c4688d9510d5 0x2ada6cac8b71102))))) (q (q (q (q (w 0x12f26cdc00f088e 0x2fea1d0c9270742 0x28b43b84d9d9512 0x32d26cfc76b09ca) (w 0x32d2584c2831612 0x2ec45844cb580c2 0x32d41dd4da18e72 0x4c6c0862d1762)) (q (w 0x1ce46558da11216 0x32d66d08cab06fe 0x130a6cfc00f1b3d 0x35e26d0c5790636) (w 0x12f46bb8da1089e 0x26bc1df8d49156e 0x36821dfccb50e72 0x1ce41418d499762))) (q (q (w 0x18b46a44d77996a 0x18b665a8d810e72 0x1e7c4fe81ed1a0d 0x149463d86250f4a) (w 0x344c009873b1b3e 0x2ec46d0859b089e 0x32ac6cd84e5068e 0x36046bb8739135e)) (q (w 0xefe31683bf196a 0x1312316c3390555 0x1ce603e81731596 0x14ca4d7c8ff0265) (w 0x35ec3a24cb5946a 0x344e0098011001e 0xaaa6a4cc7d15a2 0x1d26bbc24f04a2)))) (q (q (q (w 0x35e60bb81730156 0x18ba6cfc2e70551 0x34c42f4da38506 0xb941544da59142) (w 0x36a613a82049b4f 0x36ae464845d11a9 0x228216cc2d91229 0x141424d49158216)) (q (w 0x36be0088d829b5b 0x1ce26d8ca410ee1 0x140c641473982f6 0x36d627888d09b67) (w 0x4a6dbc1b704b5 0x96a6dcc3710a12 0x127a6ddc27b04ea 0xa126d9cbe11b66))) (q (q (w 0x54007822f0a92 0x176428585090266 0x18d402f80610986 0x16dc5d883bb0c62) (w 0xf3467889f69b7b 0x22ec47388f111aa 0x130c61389ae93ef 0x36f45d883bb00be)) (q (w 0x135c46249af877e 0x18c42ec82849b7b 0x6a400881a70b7e 0x3c0994dbf8a5e) (w 0x14242858d489b83 0x225c1af8d609a93 0xd3c4534d619152 0x37162ce8ab09b87)))))) (q (q (q (q (q (w 0x14ca6e3c34f1155 0x1ff44534dc99042 0x22642ce89069b97 0x373645588e711da) (w 0x4543c7816b0221 0x37241af8dca822b 0x22ac1af889882d7 0x373e26e8b249b97)) (q (w 0x229c46888e3181e 0x9046c687fd102e 0x187452085330046 0x28a44b78bcf0c42) (w 0x1e0c3c4878113a2 0x1882607cc930bde 0x27444b78dcd02d6 0x35842f787830f02))) (q (q (w 0x6e469c82aa82d7 0x5aa649c01500c2 0x303c2818dc11a36 0x5d40538c930aae) (w 0x10342618801190e 0x2ec41dd8d5100be 0x26bc1df84e50756 0x256c166416b9b02)) (q (w 0xb324eac00f13aa 0x29bc4fe4c0f83ba 0x22ec47388d51b96 0x324e2a482cc94df) (w 0xb946d381fb0595 0x35aa649cc930aba 0x226c6b182950692 0x225a68dc8ad11e6)))) (q (q (q (w 0x1b0c2fc88a914ae 0x1fd43d287a31382 0x346e3c782cf1a36 0x324c68d855711fd) (w 0x20046438327014e 0x130c02f8617022e 0xefc5d883bb005a 0x5ac6c084e5135e)) (q (w 0x26be0ba8d6c82d7 0x223268dcd2d0902 0x7646414d6186be 0x358e16382c50072) (w 0x35ae4688dc313e1 0x22ea6e8c3491131 0x374e46a88e7147e 0x35b42408d870961))) (q (q (w 0x15742618c270a0a 0x2ec41dd802d1b02 0xb32613c16b0a4a 0x14b403a4d87990e) (w 0x2d865b082cc9bab 0x130a6ebc5250ab9 0x5aa6ecc4bd135e 0x4b46ea4ddb9bae)) (q (w 0x1fc1478d8a9bab 0x33442bc822b0902 0x37645cd8801002a 0x106c0168d810986) (w 0x376c1dd805f00c2 0xc2a613cc2702d6 0x16c45244d8b8d4e 0x376e1aa88889493))))) (q (q (q (q (w 0xd243c186c30611 0x23cc44d85ef052a 0x1a9c1874ddd915a 0x30fa353c34f101a) (w 0x17bc678818b06aa 0x1a9c454885f1112 0x83c28c84a51bba 0x324c67d857900fe)) (q (w 0x2a4240832719a2 0x185c27281171002 0x36042618dd91736 0x17c030841b005a) (w 0x5ac6138a490776 0x346c6c0416b877e 0x309e22e8bc09493 0xb1416682eb1b1d))) (q (q (w 0x1d24eac9d503a6 0x1fc44494c3f825a 0xbe43c34d1b914a 0x377605280389b1f) (w 0x3772538ca711111 0x185a0ffc1ff0a5a 0xa5444b4ddf8012 0x5160a28a309bc3)) (q (w 0x22fa6f1c3491119 0x28fc4574de589ae 0x2be26f3c8c3117e 0x2be6450888f0692) (w 0xa926f4c3cd150d 0x13c44504deb85ca 0x24526f7c34f1bdb 0x2d7c46549159562)))) (q (q (q (w 0x13060b884c096bf 0x130269dcd3b11e5 0xd3c45244c182f2 0x22ac26b889e9be3) (w 0x22a41a78d929be7 0x2c7658e88ac9beb 0x12fa6fbc0a90071 0x16746f84df9990e)) (q (w 0x256c64182ca9bf7 0x37ee6fd8dc29bfb 0x36f44764dff8c42 0x380e1a7889c9c03) (w 0x38162ce896b13f9 0x23b44408bbb10d5 0x2a246e64e07914e 0xf3462e4d999b32))) (q (q (w 0x1e2451488d716be 0x31762f78781140e 0x36b456b844d0779 0x1d260e28748889b) (w 0x23526e6c4d711cd 0x37344614e099bca 0x38360d187869c17 0x3702707c2e90552)) (q (w 0x18c428585090b7e 0x14845d8805f0986 0xefc0b583bb0c76 0x384603e8d6c9b83) (w 0x384e6ec8d2d1596 0x1daa70ac7a50fe9 0x7741624e178a5a 0x386e6ec84809c33)))))))))) (q (q (q (q (w 0x1f9a115c22b0af1 0x16cc11547e780fe 0x146400a88ff00fe 0x12f42618b9b1002) (w 0x17c0308e1b0946 0xb46e083bb1762 0x1304076422b82d6 0x370629487869003)) (q (w 0x156470d847d0c02 0x5ac016822b1762 0x8ae5b288ce82d7 0x364e44b83551b25) (w 0x268c17484c11ac5 0x38761aa88968983 0x323444649f393e6 0x387e4618879118a))) (q (q (w 0x21ec4688c8d111d 0x2a0c48f4c8d919e 0x1d146bd87749c43 0x30143bc4e238ee2) (w 0x196632c87fc980b 0x23b445d8e050bdd 0x23c447a88e711aa 0xc7415082049c0b)) (q (w 0x4411281cd051e 0x88c7114e258366 0xce4031831d0442 0x25bc50688209c47) (w 0x359c67887810f2a 0x36440fe82cb1b26 0x38142ae83270542 0xa941018d9083fb)))) (q (q (q (w 0x113c6a8880103fa 0x389429689090a06 0x15745cd841f0366 0x106c25e84e5008a) (w 0x120406280bf1c46 0xeac1df8adb1406 0x1dda0fec16b005a 0x341c4e380d319c2)) (q (w 0x1cec01d844d0b62 0x35fc397807900ee 0x1e0c4e887fd0e8a 0x1dc43ba87330bde) (w 0x12f42ae84e503fa 0xeac711841b1736 0x280c0b58adb077e 0xb424080bf018a))) (w 0x3fb 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,16980213949),(5,968378385838825631),(6,84628017358724685541613588),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,963876983758012502),(14,59152836500852785484785768382091804676),(16,153941828894725),(19,229253879095315),(20,188186834760201105790816354310),(21,84628312506616670285119508),(22,14228693186),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,145138219417609),(33,145140367032329),(34,1245321),(35,1376393),(40,15089778950057228369924),(41,112162736898212),(42,16980074605),(43,129207516225731),(44,1441184869865873447),(45,69520245214843587771252886),(49,13691617436),(54,14942214005766452543494),(55,17114833005),(56,11437553330685045260313),(57,63473212929696977661236224025010683908),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,2194800032385321308686015562851482927395126465505192361988),(65,11806479191216153296941),(70,210015244574767),(71,1860056470931521615),(72,1540292101295194191),(73,14295793811),(80,447832698451709051657621022389812670283780),(81,127242468005662085500534803),(87,1612358492768493606),(88,833266547921559714),(89,1243008891927830546),(90,1243039678521843730),(91,1243039678521868309),(96,139100771778713),(99,954848893111279762),(103,93696436745360302324047897),(108,10256632915856673923090),(109,10256777031044749778962),(110,10256777044239291965458),(117,819742003801809042),(118,963857191877664914),(119,963870386419859607),(120,117659959255191),(122,1477228511432826888),(127,4464440851152175808532),(133,210015244632151),(135,1121499672852316308),(137,11437526295343385591830),(138,4381530377107664070375893198078088),(140,65798368007487139863547262943834980356),(141,15121510078609214046209153087049875460),(143,999917328065044627),(144,3858156880637391879129872562009310750438457350),(158,14647124667723489001476),(159,1441185969377509405),(162,544982289659494429),(172,210015244001311),(174,1270064574820999191),(175,136903627808964),(179,125731753507048062728749078),(181,8707912661913830965434),(183,1950162546661457952),(190,139104932913368),(193,1585318751249883161),(198,10805821596),(199,10805821592),(206,15384809760547429187619),(208,94569476980901),(215,851282594758877330),(216,1315075283132653602),(220,94569275629730),(224,66524614721561),(229,10846928735012546469922),(232,8560329682881567023240),(239,1035923583082487970),(240,1035927981531652258),(242,4686036004053235204121),(246,9187446939738250166418),(250,1333096278779002897),(254,614089594706124566145239916738),(255,71032988958900606261862549),(259,136901815623844),(269,1342130966160039973),(277,103371644043164846922571798),(283,114859537981652103437107245),(286,1441211807900737568),(290,1914088669464338473),(293,104466155413658),(294,1067481766225600674),(297,9445804950007913496744),(299,130304745775252),(300,1035932928931324066),(305,96725281459813916304801824),(307,1342104577746755623),(308,118478825850722435089956870),(320,131405465313438),(326,1369121227842879528),(329,97318457409704),(335,163425616602532670644250787844),(351,11437553315291882373142),(364,4464575970687882510377),(382,195721458982985),(383,195720251023433),(400,1004406083547381919),(412,13691756731),(414,1139539911093215405),(415,1139522868595876012),(429,118477608298068373619736582),(430,544996034964029478),(433,210015244214303),(435,115463853326510728799469599),(436,122106156644342787438133278),(445,139650796044470),(446,140754468716763),(449,31133049957880832020783129),(451,16980475965),(459,1459212463790161989),(462,15532527845919515246659),(463,126457663250629),(464,8634076146023091626146),(474,1724175665335251888982071854546948),(475,11953868503918762827842),(477,13691822274),(478,126457663250626),(479,1062977619862528191),(482,1540278906216013846),(485,1477237307928551432),(490,12027664488512367419458),(491,6653437517734143567478510691098649),(492,968387732694122642),(495,117661570228418),(496,15906513102),(498,28253716516),(520,896368328881499156793367478314),(521,12617996332616565383199),(524,14027440331),(528,1513254010252525640),(533,1148548761762881719),(534,210015244394575),(538,12175351037690066329669),(542,1712331),(545,1153051262549876912),(550,77077507489113596361195710),(554,122608164495519),(556,8707908155565558743216),(557,14027440332),(562,117571246064808974679588868),(564,562167573737144375381204210022444532023300),(566,120410952949907),(568,14757800630218742456355),(599,25233924121),(608,616560335853711670005523210386),(637,1720444883556851791),(648,139652943790294),(650,8120844338),(656,140203370725566),(664,3121509),(669,23891640325),(675,589329282357246511595123884182),(679,12617996332616766644249),(695,1765455589385273416),(697,1067482319001313434),(698,1076489516310028442),(713,139104127639708),(736,1148547113099706558),(741,837759151493054619),(746,1117012018962538645),(757,28991701042),(763,25233924151),(769,9150562459341116579987),(790,112162736734356),(800,210015244476475),(801,1396148323836420118),(802,14499438098204019703812),(803,1720444883825385527),(804,14647012050793696116740),(805,14794586003383372529668),(806,1612358492768493638),(807,14794631044877875544068),(808,208915598762044),(809,17114833132),(810,572015983461122086),(811,1441185969646010393),(812,68726657941564),(813,3547457),(814,69827109306423),(816,9777116656828877504516),(817,3350793),(818,563009334230417468),(819,93694961005834405559975961),(820,14610163604140780027908),(821,14794640053176776130566),(822,14942204997467551956996),(823,129660319644891343849947155),(824,14351918195407746891782),(825,1148547112294277310),(826,14610172612439680614406),(827,14646976032994008252434),(828,28454830130),(829,15089787958356128956422),(830,28253503538),(831,28723265586),(833,3219733),(834,3252501),(836,3186967),(838,3252503),(842,3449113),(844,12617809941),(845,3547417),(846,12349243429),(847,3219739),(850,3514711),(851,4685896366076507537434),(853,3252517),(855,3252519),(858,3449129),(859,1677910021),(860,3547433),(861,3186987),(862,3219755),(863,17614096474918247351157474233877225490),(865,3416379),(870,140204712902846),(871,3416411),(872,27985068082),(873,1053944575775555645),(875,3449143),(876,42537385134066283817236469635111788552),(878,3547447),(880,7748194937405214223364851924860934),(881,3219787),(883,106663500726277),(886,14430150809),(887,106663500726289),(891,1724912746170351648),(892,314463066697886632295178584089),(893,981891382267494490),(894,3252549),(895,3187015),(896,12064467880474358890500),(899,3449161),(900,1914069978505052168),(901,3514697),(903,3187019),(904,927843789497942074),(910,873790697559441448),(911,11437247068867953836070),(912,93694961019345754533543961),(913,3449173),(914,11806488197316097802265),(915,136903627808916),(917,3449175),(919,1035934577795940454),(921,873787398353469464),(923,66526158331940),(924,1053962722549948575),(925,106663500726344),(926,3137889),(929,3514721),(930,1053948976305422442),(932,1396172513293557801),(933,3449189),(934,544983389372350514),(936,31133049971395480401772594),(938,197370860912702),(939,572013783833763913),(942,17181941995),(943,3416427),(946,307042076882410848209233641476),(947,3187055),(949,1144020968852832382),(950,3121273),(952,1116999371088609400),(953,227054654545975),(954,1135013769598091388),(955,873798394140835894),(956,954869784503271508),(957,195720317870121),(958,3800299527601094262825),(959,1058466323452567755),(962,2891897),(963,101166345371796),(967,117110337765523),(968,8191264202515270484093),(970,563016481123041336),(971,968378385838825619),(973,233104854581307),(975,3449191),(976,954864287079399570),(982,100065759141929),(983,1540278907021344790),(984,100066833662009),(985,15436701895),(986,188022595969046),(987,101167351193623),(989,15906414786),(990,140204444549336),(991,12617973923),(993,1720444882751512638),(995,4464535452036943626296),(997,21103076649220552562976365720838914052),(999,1540300897656692758),(1001,104465885880343),(1003,1004420374849577106),(1005,16980484252),(1007,9371950409822120460434),(1009,139100771614868),(1011,139652943757487),(1013,15906726044),(1014,210015244476471),(1015,108208232837426736717086790),(1016,1720444882952609847),(1018,1720477324451766366),(1020,208915598762043),(1022,195721459228740),(1024,8080637785665917083794),(1026,1144042956669296749),(1028,13135225823437870047300),(1030,210015244501051),(1032,128657491206250),(1034,1004420376862851223),(1036,972895730032459922),(1038,139652607492221),(1040,1053942376752324662),(1042,12617996332615760011289),(1044,1724930340168572950),(1046,188022595969094),(1048,572017632728301606),(1050,572017632728244265),(1052,25233924137),(1054,94569275646117),(1056,15436726471),(1058,981897980142665818),(1060,1711563583819587691),(1062,210015244632155),(1064,210015244501023),(1066,25636626463),(1068,104465886814358),(1147,819747499278802998),(1148,195721459228708),(1149,118761551593625),(1150,66525956866098),(1151,15705358483),(1152,14462598659850004201478),(1153,1582191371073917402547305542893572),(1154,2089281327771555914135819929124868),(1155,1720444884026351671),(1156,140202431078602),(1157,140203504918735),(1158,3137657),(1159,2809977),(1160,23892107372),(1161,3383607),(1162,1720492717882990702),(1163,571994494771393794046346641558),(1164,14351864145614343290884),(1165,71939609518613187676946601),(1166,14499483139698522718212),(1167,1582216129875072045039775274549252),(1168,93695551328666912121307177),(1169,93694961032856553415655449),(1170,3481957),(1171,122060489056403),(1172,1148548761293119647),(1173,3481959),(1174,2941239),(1175,2089303614319446410256819423412228),(1176,3088741),(1177,140204713033950),(1178,140204712902863),(1179,1144036913717919918),(1180,128657827389637),(1181,1369127825113989160),(1182,140204444598494),(1183,1630371791967707210),(1184,1342104578082299938),(1185,1121518367436087446),(1186,12988048106798344429600),(1187,14497259667),(1188,195718774595620),(1189,3383655),(1190,1477224113386323976),(1191,136901479940246),(1192,8121057316),(1193,4685954936513512489010),(1194,3137879),(1195,13209409044479287640143),(1196,22079807544),(1197,113261375971486),(1198,27649843256),(1199,1616843949111558166),(1200,3383611),(1201,3088681),(1202,3088713),(1203,1612349146651025481),(1204,1148538315932745878),(1205,3088743),(1206,66527836299334),(1207,3383679),(1208,3137913),(1209,69827109437495),(1210,136904768684201),(1211,3416405),(1212,986391685037899923),(1213,118761684787223),(1214,100616656699542),(1215,25703686200),(1216,614088988804152516958414151740),(1217,27918278712),(1218,828762946816958503),(1219,4464391319804625338390),(1220,986406529182982294),(1221,118761684983831),(1222,210015244476478),(1223,210021687222334),(1224,1153058408234655928),(1225,1121523864994226360),(1226,3416445),(1227,3121529),(1228,1040453574143271062),(1229,140754603008190),(1230,118761551667395),(1231,1058466323385409690),(1232,3481897),(1233,136901949841558),(1234,186922815889413),(1235,1612345297286537254),(1236,139100973129882),(1237,227057674731582),(1238,210015244443679),(1239,122608030015637),(1240,572023679438274616),(1241,572023678968512568),(1242,210015244378174),(1243,1144036913717887150),(1244,21542936632),(1245,3088705),(1246,69823399079013472785457310),(1247,3186971),(1248,3449209),(1249,2629943),(1250,13208440772759499882534),(1251,4464575988282216226838),(1252,3514649),(1253,15503384722),(1254,986405428933083283),(1255,2916357),(1256,3416421),(1257,572023680512278584),(1258,64685132263725575039074459),(1259,18858582072),(1260,777459896384585245913946480666),(1261,1720568580225490976),(1262,136901479809063),(1263,140754200232119),(1264,140754200355032),(1265,423386199433461810),(1266,113262516822174),(1267,136901479809087),(1268,127005875314838),(1269,69827109437502),(1270,1153061707843354831),(1271,1153061707843297487),(1272,210015244443710),(1273,623996741834759920032437698628),(1274,1720444883556876367),(1275,623996741687113909850401112102),(1276,986392784549527699),(1277,1261038683667202056),(1278,1612349146651091017),(1279,136904768684215),(1280,193529012420640),(1281,14497259673),(1282,495455339551440964),(1283,3383639),(1284,1724930340168548422),(1285,4685936913318104604734),(1286,210015244501047),(1287,210015244443703),(1288,140204444573918),(1289,1121523864993988761),(1290,3137917),(1291,101167350997015),(1292,186931338715141),(1293,140754200363161),(1294,140754200232089),(1295,210015244632119),(1296,128651249950725),(1297,1720444882482847799),(1298,3473529),(1299,131400163336254),(1300,3481929),(1301,3448953),(1302,69827109306430),(1303,11806195463340117188633),(1304,544982289659494420),(1305,828762948092846230),(1306,2924665),(1307,9372067505057135509588),(1308,84627500849882925092773908),(1309,17181909161),(1310,12101424440460393652249),(1311,12618036868861838114889),(1312,8120729636),(1313,195720318197833),(1314,14315015698961427202052),(1315,1261038683667218452),(1316,8634062633576015896762),(1317,1441182670104338464),(1318,1040435979809480854),(1319,1441211808303480877),(1320,10330505474839224197142),(1321,122060220710935),(1322,17181941947),(1323,11585127268431583174682),(1324,12348530725),(1325,954864287079399575),(1326,1121523315103957145),(1327,12617964804669589348377),(1328,1121496923871953046),(1329,1441185969377484837),(1330,1441184869865881625),(1331,100616455241791),(1332,38387453335714659312222246),(1333,1040435979876753577),(1334,4464535452037144838166),(1335,5111736737222686579664201213395038),(1336,846815672224806747541147992122),(1337,12349374485),(1338,140754602647727),(1339,1423205656064114732),(1340,139104932913336),(1341,195720251088973),(1342,4686036004055114301500),(1343,3088727),(1344,27716632626),(1345,1720571878760570927),(1346,1612349146650828835),(1347,1612345296145539113),(1348,3137895),(1349,3137847),(1350,14295400517),(1351,136901479940159),(1352,1612349146650828841),(1353,23892697156),(1354,195720317820963),(1355,69827109437534),(1356,140754200223897),(1357,9150544430646875717796),(1358,117110606168211),(1359,1603418369159520364),(1360,1540314091997552710),(1361,855785096552456355),(1362,572023680311025758),(1363,1747420847360221218),(1364,307032101584110996091390001156),(1365,4058747618660606165065),(1366,12618036865013211799574),(1367,3456780219553411529659257746040382752955613188),(1368,210015244632123),(1369,101167352037439),(1370,981901272838471763),(1371,120410080764051),(1372,140204712976606),(1373,1477227412391010374),(1374,1058457525614502042),(1375,1058467972920991898),(1376,188574767890526),(1377,1148520721598955670),(1378,1582161660512826952449269436645382),(1379,1540287703517159497),(1380,139104127262869),(1381,128656686538949),(1382,1540282755446251587),(1383,999917328065355935),(1384,9408956492909703970936),(1385,122060489089183),(1386,15200369335909667225608),(1387,1148548761561784510),(1388,8560118005450527875111),(1389,16980476091),(1390,69827109437531),(1391,1720444883825385566),(1392,1720444883825385563),(1393,69827109437527),(1394,210564866211900),(1395,855787295844130979),(1396,12617996332614753345561),(1397,11437233557518980358191),(1398,14631469181),(1399,1540300897656692806),(1400,4464503925738496786487),(1401,210015244181535),(1402,115463853326510728799469615),(1403,1058467972921122988),(1404,767592345487607844760214749240),(1405,819742003801809045),(1406,129207516225743),(1407,572023679236948024),(1408,1053937981793312933),(1409,11806479189566885912624),(1410,9408807860376494784662),(1411,136354072600696),(1412,8707921659766834151599),(1413,11437260581316170539046),(1414,139652608213087),(1415,119861129764959),(1416,1540282755714834454),(1417,23623090193),(1418,4685896378171135549490),(1419,572008835225968690),(1420,28317832031714857941190544562782150670487830790150),(1421,195720250761257),(1422,1144016572148334655),(1423,104465954168855),(1424,1153058408100192409),(1425,140754200355000),(1426,21103076649220553042591711637287256068),(1427,11437553315291949621270),(1428,3137857),(1429,12212086874558538317828),(1430,13208440772759499759657),(1431,968378385838825625),(1432,14315083252955837759492),(1433,2089281327771039405301756061679620),(1434,229254281846834),(1435,999917878961954969),(1436,999917329071923353),(1437,569483248557709473859642834972),(1438,1153058409375523029),(1439,227056533954630),(1440,1121514519010205719),(1441,14351949740946371952644),(1442,1769961385753706500),(1443,1720444883825049647),(1444,231453036814386),(1445,6198790603742216781847),(1446,1441185969646010399),(1447,1540282755446382614),(1448,231452902449202),(1449,1071986469256175665),(1450,210473382429295761660389146628),(1451,51512250320768887432064321741725777961),(1452,14899961883),(1453,963875333819523218),(1454,927837191354384408),(1455,1144031967324389459),(1456,7010600518157178593430),(1457,14499523693536048365572),(1458,1540300897388240918),(1459,1477227411921223688),(1460,117570471193480834744107012),(1461,4685936913318104653894),(1462,13245014476742516326422),(1463,1121518367435841689),(1464,14757800599428658323474),(1465,1540282755445907475),(1466,94902890714777103783714842),(1467,1121515618521759768),(1468,74961259701105538850275352),(1469,1585314902892421152),(1470,9150639029325103300719),(1471,1540282755445858323),(1472,846835010684043062270151082008),(1473,15384863813639971684378),(1474,9150512897751291936888),(1475,7600842277073078861864),(1476,1153058408100200601),(1477,118478235595455469220659206),(1478,1477228511835529224),(1479,11806479191216354689049),(1480,208915598368813),(1481,6369374840931900075437192479227932),(1482,1860043275650916393),(1483,195721458720809),(1484,193520355352608),(1485,14698496159),(1486,12101392913613734617113),(1487,6369374840931900075437193016082455),(1488,1540282755446382662),(1489,2810185),(1490,14698537114),(1491,3121463),(1492,118211795427476),(1493,10256777031044749778965),(1494,14295793685),(1495,1540282755446284355),(1496,1663173),(1497,1612349146650714147),(1498,981901827359596693),(1499,1441185968840581145),(1500,1747465377849409540),(1501,11806488233050225582105),(1502,136904701575352),(1503,188022327492615),(1504,59379131383858),(1505,1333096279047479334),(1506,954855485818429480),(1507,1751949734949642263),(1508,2810137),(1509,12654718653737749102600),(1510,1720444884026613839),(1511,22012264465),(1512,8486506695384983183510),(1513,1032561981787847661557481783300),(1514,7890624882220976496232911356428294),(1515,14462675234789779685392),(1516,15503343722),(1517,100065961246871),(1518,1148544913002586302),(1519,1927017100693637863179502787624964),(1520,1121518367436087494),(1521,188180185631299740482142339076),(1522,136901949841574),(1523,14094141235259371274279),(1524,2089303612203088261587729672962052),(1525,8744810636617775857818),(1526,9371630605862884007959),(1527,20871528498),(1528,120410080764061),(1529,767598993546580010801077567526),(1530,112161730027669),(1531,188573156950054),(1532,3800421137436423536662),(1533,1720444883825385534),(1534,138554371817629),(1535,117110606332057),(1536,1720477324451766359),(1537,970660447901263577446470516742),(1538,1135023667350356114),(1539,136904701575337),(1540,210474893512765293103008497668),(1541,8486502191234995994774),(1542,544987785875390520),(1543,1040435979809579158),(1544,544985588529823794),(1545,11437553313642615029798),(1546,1148536114761744543),(1547,69521425950597087189459097),(1548,927841590474686518),(1549,92919739654292),(1550,68727597793340),(1551,208915598770235),(1552,117658147291287),(1553,1441185969646010397),(1554,175926021652509),(1555,486436594216632370),(1556,1153061707037786271),(1557,13909268417776233930777),(1558,12617996332616565317663),(1559,15975132599651529965590),(1560,12175256455500821782597),(1561,563016481055932472),(1562,117109331099801),(1563,544983389372465174),(1564,117572721930475793989894150),(1565,12617982821817683206169),(1566,25569468471),(1567,986394981894971547),(1568,544969643799281696),(1569,1148547110146531482),(1570,1144045709810909342),(1571,1612349146651156559),(1572,1058450378587496602),(1573,207266465407038),(1574,69827109281854),(1575,25502392365),(1576,13540261456164526620678),(1577,129203891748904),(1578,8486331036854419472534),(1579,139100973129898),(1580,140754199961769),(1581,837769594638147638),(1582,628938225310309569642866745412),(1583,106397868761486151220002848),(1584,1941701),(1585,1671365),(1586,210015244574799),(1587,69521056876091378421235864),(1588,197370860912727),(1589,118209782268057),(1590,188574767702078),(1591,4685896380920652873750),(1592,1148520721666203814),(1593,8539350060382232735795873960894472),(1594,11437553315291949621286),(1595,103372529658065006959230998),(1596,9150409311109021220904),(1597,1035941175671111782),(1598,1135020367473262716),(1599,5050889501158213557734320394002586),(1600,855785096552505513),(1601,113261375897751),(1602,1441220604195168281),(1603,102265051635863),(1604,4058770141606545268804),(1605,4058770141606545367113),(1606,70730646913600100204798038),(1607,229256563884091),(1608,572025879401316411),(1609,9150634503739001716884),(1610,1541606744826354489052078899593220),(1611,1630414673927848043),(1612,4685968442363786805298),(1613,4058770141606411051078),(1614,572025879535648827),(1615,1153052362060701777),(1616,140754602934479),(1617,10773362440047520178213),(1618,563016481055924280),(1619,4237626170915343822404785250656909279457492996),(1620,986400481130922141),(1621,14698406047),(1622,1148544913472209071),(1623,963877533245440151),(1624,7896134314482937823383),(1625,69823399110542519071654035),(1626,8121057348),(1627,77380661357792577285734572),(1628,2285845),(1629,4685968447312394436646),(1630,567605112613207126375382856332930004860932),(1631,131406539481295),(1632,76473229060259465408258235),(1633,130306423758996),(1634,77380661222659848177696918),(1635,136354945187960),(1636,118211795779737),(1637,1139541563380678826),(1638,8781695141206715383966),(1639,115461787854213491823665214),(1640,131407411396755),(1641,207266465562683),(1642,15385156547615750807578),(1643,14130777950603501297690),(1644,1396185707164540963),(1645,963862687354896441),(1646,141304224620731),(1647,16980451515),(1649,139101912670395),(1650,1153061707843092655),(1651,16980484285),(1652,2097405),(1653,103366442426531),(1654,873798944366583954),(1655,1053925883809447993),(1656,100065759666233),(1657,1121523865061089449),(1658,9482675895965591093412),(1659,1040432681274646678),(1660,9445881488110425194647),(1661,71939794188730202393526444),(1662,1711506412569952316),(1663,104465886994601),(1664,94908868180439524536967218),(1665,10256777044239291965461),(1666,69823657405488098287272086),(1667,963883581633183830),(1668,8523364145386782736542),(1669,127006345191593),(1670,77077839584549566758051999),(1671,131407142961303),(1672,999917328065290387),(1673,70729761289727380026236996),(1674,1144027566728003710),(1675,1040449724174753967),(1676,1148531167764930743),(1677,115460902113240587350884446),(1678,122113313967531487679283232),(1679,140204712640687),(1680,1148540514955804839),(1681,2089213),(1682,127005808017462),(1683,981888635099136155),(1684,227054654545939),(1685,122060489056415),(1686,128657558904986),(1687,1612347497383321638),(1688,1612347497383321641),(1689,102815747006615),(1690,140754602909903),(1691,7822266256902535217298),(1692,138552223965370),(1693,1144050659156230239),(1694,139654889898110),(1695,136353669947512),(1696,139652204839037),(1697,76776087758510867172016166),(1698,1035945570563047519),(1699,1144052858179518559),(1700,631425591512818687319546904644),(1701,136901815509156),(1702,136901815509155),(1703,4685954936513512267817),(1704,9372081032905695936580),(1705,932350138709885086),(1706,963886880972759098),(1707,5152356031837971032941251190046788),(1708,13209012797539590586406),(1709,837756402512601234),(1710,139651869827258),(1711,138555109834872),(1712,7822239212209657339963),(1713,62266837902639098355761298),(1714,14130777976444977340457),(1715,206720401080441),(1716,1148531167496462499),(1717,14094366432287129591914),(1718,102265185853589),(1719,4686035996356653686809),(1720,1004422027741290690),(1721,138555109081173),(1722,206725099487444),(1723,11879686292),(1724,873803341943267476),(1725,68727597785156),(1726,1724948483452756038),(1727,9371950410921632088210),(1728,14899962053),(1729,67405695090315589963759774),(1730,103365435662484),(1731,7010600518156775817371),(1732,76169595526687273203736724),(1733,14130485216627722174506),(1734,9298212981914779746415),(1735,9150404808061968646292),(1736,76776087821565667518841008),(1738,812159396418123052736374980676),(1739,9187478466035421986971),(1740,623992510446619157859797033084),(1741,8228234248008869593235),(1742,1616862092395864126),(1743,100616321048724),(1744,71939794188739549316243643),(1745,1153061707239121071),(1746,7896044216645155479575),(1747,100616656683156),(1748,57732997076640522871013512),(1749,1135024768069632083),(1750,1148538315999994054),(1751,67405695090315592111341726),(1752,9150458847957887778852),(1753,616560336222705108720767320222),(1754,1053959969072562271),(1755,8707709976289488486569),(1756,77077249234685017944711326),(1757,8707723493685574607012),(1758,128657088553066),(1759,631420150793210075530938269854),(1760,127005942415508),(1761,1053944575909773375),(1762,1720444883825385531),(1763,1135009369202589759),(1764,13135135722857952739382),(1765,9297996782744386895935),(1766,138553900974165),(1767,21104029927427613984798421182691983364),(1768,1135007169977507899),(1769,103372455772009514413047890),(1770,1058466321975730331),(1771,136355214336168),(1772,120410080755861),(1773,837769594772381754),(1774,106663500767381),(1775,16980476108),(1776,1116992771199557683),(1777,954863182198333499),(1778,117661972275286),(1779,103371644043211575629873234),(1780,13208332675371313324073),(1781,103366375317668),(1782,963872583362273338),(1783,963872583362273343),(1784,1035930177400258623),(1785,138552693702714),(1786,628948501991901458728179720312),(1787,106663500800151),(1788,999919526283018391),(1789,8634112156673470488639),(1790,7600914343464887763102),(1791,115461049885353759654928478),(1792,138554170310762),(1793,102263104798783),(1795,792357796103193085969385381994),(1796,138552828133462),(1797,138553901875302),(1798,101166345396372),(1799,136901479956628),(1800,113811936993429),(1801,1053962722549907605),(1802,1891614110291845214),(1803,1144043510988685438),(1804,1040435979876753583),(1805,986407079945781434),(1806,1116992771669819455),(1807,70730646904592900950057044),(1808,4259929638372363518329334689455885696635027460),(1810,510088727061851849669437726856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2454559,get4 s2454559 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2454559 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc3ba80791a25 0x155c6eb8529198e 0x2fc0fe8bb11736 0x2b6c01683ab0902) (w 0x274c3b541fd82d6 0x12c42bc89690b36 0xaa460d8319059e 0xe452081ab0556)) (q (w 0x331e2968771007a 0x35442cd89d313e5 0x80c25885051b22 0xaa46d38c1b059e) (w 0x36c2101c55d09ca 0x331c10181ab0366 0x2602101c4e50aba 0x8b4649831d064e))) (q (q (w 0x14a401c80770eea 0x18420f82030a4a 0xeec6c084c3156e 0xeac0fe847d1762) (w 0x5ac56d802d077e 0x80e2968dbe83fb 0x24ac543855b18a5 0x1ddc1e688250e5a)) (q (w 0x1cbc399801b0a5e 0x142426082030e76 0x120405f8a03089a 0x3652101c4e51736) (w 0x1f7443588810142 0x212c40b88b711c6 0x239c6a788988143 0x32340508659110a)))) (q (q (q (w 0x355c0d4831d064e 0x156c05f88011346 0x13945d882030a5a 0x280c1df84811b02) (w 0xeac0b5802d15b6 0x2f6c24f416b83fa 0x113628183bd0982 0x80c226816b0fbd)) (q (w 0xefc5d88d810986 0x120405f8a0303fa 0x5ae0fe8555005a 0x1840d1855b0371) (w 0x11f430083bb0552 0xb601681fd02d6 0x15a20b5c2290649 0xd5444941fd8ebe))) (q (q (w 0xefe1aa88948407 0x12fc20d812900c5 0x1964478444d897a 0x11744a944c191d6) (w 0x21fc2ce88808e5f 0x4c46218d9a9003 0x12ec55e49818a16 0x2af631d8a7493e7)) (q (w 0x178a60dca0d1129 0x23da629c441089e 0x117451f48f785aa 0x231447188d11927) (w 0x338645b890f198f 0x1d9e2d587671771 0x22da016c3a30059 0x37fc30e4cc7998e))))) (q (q (q (q (w 0x218a6a7c90d1a27 0x229a333c88d0cce 0x15f46484d578afa 0x18742ce8c1a9b27) (w 0x365626b888c9837 0x280a6d8c4a31b65 0xa544f14db38952 0x226446483cd09e2)) (q (w 0x22ac45d88e711aa 0x22d43a4888a93c7 0x257a6ebc89d10ee 0x1d224afc9fd079a) (w 0x37444554dff925a 0x21e40e2888c9ba3 0x229432388889c0b 0x2c72323c8a7115a))) (q (q (w 0x4bc2624e23869e 0x23aa714c0131c4f 0x2fea715c8e50c9a 0x9ec1164e2d92e2) (w 0x4a717c31f0646 0x101403c4e31880a 0x38d61e38b329c67 0x121271bc5a90ce1)) (q (w 0x302a2eac47f0baa 0x1282605c0131906 0x11745564e398f66 0x2e160078b84955b) (w 0x18a71dc3f30979 0x12fc25e81290802 0x35145fd8db49c7b 0x426dac96f1356)))) (q (q (q (w 0x235271fc36d06d6 0x2422720c8bb079a 0x366c4934e339c66 0x390e26b88ae9b37) (w 0x38744794e459176 0x15ce2b983229c3b 0x1212723cc391489 0x37c01c4e49818a)) (q (w 0x191e55886469c97 0x3936452859d114d 0x393e16e82df10b5 0x12f25f3cbe70a81) (w 0x212264bc75f192e 0x2f7a728c9d1132a 0x2fec11f8415028e 0x1ff4328864d1506))) (q (q (w 0x2654495896f11f2 0x1e0c3c4878113a2 0x10c45958c309ca7 0x24fc20a823f028e) (w 0x1d2c47c87fd0ca2 0x1e8c3af89950f4a 0x10cc6184b2b8c3a 0x39563ed8ada8867)) (q (w 0xd1c6f889a90252 0x396627087ca9caf 0x24020d0c2490341 0x2d3648e8aa9169a) (w 0xb272dc4dd1239 0x20a549c3ab1526 0x100c21240838516 0xd401985429cbb)))))) (q (q (q (q (q (w 0x161420a85329cbf 0xccc6114e6193a2 0x18a731c78d0cb6 0x105c2994e658446) (w 0x70c2d485409ccf 0x13dc72d89008387 0x32407e4e5b89ea 0x1b14146813e9cd3)) (q (w 0x16a44808671123a 0x293c29a413f8c3e 0xc740948e649cd7 0x39b619c8e65863e) (w 0x1082737c2710af1 0xcf419f4e718e2e 0x3c5c3433d9cca 0x12146ea8d5a867f))) (q (q (w 0x2e1e25f80570126 0x356e0438089071d 0x313c732ca831cb5 0x2654730892b12de) (w 0x39ce3c187890f02 0x377a73ace4900c5 0x14c46274e778b16 0x2ca44064531972e)) (q (w 0x240421081829653 0x60e028891d0e36 0x3a72cc3571cb1 0x267c1928507044e) (w 0x1dc273cc131124e 0x38aa73dc52d0a56 0x1f84595861d1512 0x2394475859d109e)))) (q (q (q (w 0x39fe16d87249cfb 0x18522b9c3390ae5 0x36da740c5950012 0x36de19b82910446) (w 0x3642654cca900c5 0x36dc57b4d9188b6 0x1de2741c55d09ca 0x290c4644e8589ae)) (q (w 0x163c57b4e879176 0x3a12741c4e51d06 0x33446c84e898a5a 0x12fc25e812d080e) (w 0x157414880611d12 0x321c71c412d80ae 0x4b46a384bf097a 0x4b602e8e8309ca))) (q (q (w 0x4b4668c02d170d 0x2292096c4e51d06 0x1f143ff88331ce6 0x20ec3e68e729b23) (w 0x17bc26b88c3100e 0x100c5fa84849ce7 0x2dc2744c4bf097a 0xc4c185866b0276)) (q (w 0x6542a0861b0b52 0x17a42318c090326 0x13540a2876496e3 0x12d427a84f716e2) (w 0x214c40f87e50abe 0x24ac36183b31156 0x274474382410f12 0x239c39b85ef0f06))))) (q (q (q (q (w 0x39cc5b8c8c91176 0x13942ae81e31d12 0x4b6096802d1d06 0x230c403883b1c41) (w 0x13d427b84d709b6 0x2dc46c8860f065e 0x25bc3c4892b132a 0x1e0c4e8853b0f02)) (q (w 0x1212197c1390bde 0x12fc25e81491762 0x13942ae81e3065e 0x4b43f5857b1d06) (w 0xcbe03c840a825b 0x17419b81b71a6d 0x2d8c0a24b71924e 0x9ac0c98bdf17ae))) (q (q (w 0x20ec3e68e5297bf 0x34de26b88c3118a 0xecc53d858117bd 0x2bc3268bfb0e6e) (w 0x23b445d88c91d0e 0x1f9440f885311ce 0x34dc4e8892b12de 0x17bc3c187890f02)) (q (w 0x28d47434bdf825a 0x4fc0b1802a946b 0xefc4358e61136a 0x212c40b87dd11c6) (w 0x27243c0896f0f06 0xae3c6865b0f16 0xac2be8e3b0ad5 0x2b406182cf041e)))) (q (q (q (w 0x37ac316805304b6 0x13940f18337036e 0x18411887830ebe 0x204c65388b480a7) (w 0x14ec2ce85a3108e 0x2744272857d192e 0xa44029413f932a 0xb94627802a80a7)) (q (w 0x30c0228205059e 0x78c0d98485015a 0xa3c0e68783132a 0x1d1403183ff0022) (w 0x12f471e8129025e 0x4fc02984bf124e 0x3992015c78309ca 0x205c3ee88e31cc2))) (q (q (w 0x1e2449587831096 0x4fc029c78112de 0x14a12dc2310f06 0x1e0c4ca88a71722) (w 0x2a4c0158783027e 0x12f2015c78313a2 0xac12d8599083a 0x6dc152402b89ca)) (q (w 0xac2f74053866e 0xae5ef812d0aba 0x99c2c082350a69 0x10440cc81cb06be) (w 0x19d435e86e30d5e 0x10dc5eb83c702ca 0x2bc3268bfb04d6 0x27443af892b12de))))))) (q (q (q (q (q (q (w 0x96e3c187890f02 0x23b445d8d8d0bde 0xac40f885311ce 0x4b42ae81e3096a) (w 0x291471b861e8057 0x13d427b84dd1b9e 0x10762c78db6825b 0x2bda3a2c02b1abd)) (q (w 0xb9444b4bdf883a 0x15040dd81c9040a 0x1e94338879f0b52 0x206c3f0812d148a) (w 0x137427b84f5109e 0x34ec664804509b6 0x163c14881b7005a 0x22a447888e50462))) (q (q (w 0x1574272874517be 0x100c73a412d8056 0x139409684bd1b02 0x37ac70e412d8e8a) (w 0x38923a2c337036e 0x33245fa804507fe 0x12f4242812f0ee2 0x1d1425f8e3d089a)) (q (w 0x187c4698347124e 0x4fc3a987a313fa 0x167447888b909ca 0x3274454413f91ca) (w 0x1674478857d027e 0x23ac6b988c711ca 0xae2ae802b025a 0x397c26e8c4f0f95)))) (q (q (q (w 0x18741378b13139e 0x25bc3a186211256 0x1e2c4e889951cc2 0x17bc3c187890f02) (w 0x382c0158e450eae 0x1d8c26c866c825b 0x157c09fc4d50b12 0x1cdc12088530fca)) (q (w 0x4b445d88c9146a 0x1626486880c825b 0x34723a2cb911b9d 0x4b46af41418282) (w 0x39242b9802c825b 0x39b465480630636 0x2fc43f54573883a 0xfba3b1c02d1762))) (q (q (w 0x22c042883f079a 0x25bc5068c188f97 0x1dc01d878112fa 0x140c29585ef092a) (w 0x14b455b8b9b08fe 0x15cc20187630baa 0x4b4015855d17be 0x2ee41ac86708ec7)) (q (w 0x121429581fe946b 0x18841a387f51526 0x15742f7878313a2 0x24343b1802b025a) (w 0x2adc201857283ff 0x7fc295852d0ee2 0x39ea2b9c55d025a 0x1d2c54987638126))))) (q (q (q (q (w 0xac096880d0f4a 0x4b60ff85731152 0x2a5a0ffca930ba9 0x8fc30745739b1a) (w 0x28d43b8c58712a2 0x1f742f78783132a 0x16742d4884b102e 0x243430e862113ea)) (q (w 0x1dc40394a978ae6 0x26544b784dd05fa 0x17bc3c1878113a2 0x204c3ec88b511c6) (w 0xac2b98a97108e 0x2cac6be4073825a 0x20dc45b859d0c3a 0x39f447845738f92))) (q (q (w 0x12d4015812d00e6 0x1ce27888b08057 0x100c21285d70c21 0x1dc640688a0825b) (w 0x162c016812d1bbd 0x2b43f1412d8056 0xecc5e747c98356 0xdf254bc25b1076)) (q (w 0x2fea595c02b19ba 0x17bc3c0896f1c06 0x2f7e71685ee979f 0x4b445b8b2b179d) (w 0x212c305813e979f 0x290c12088c50fba 0x1cdc2f7878313a2 0x26246b5413f918a)))) (q (q (q (w 0x35b43c08c8712de 0x12142f787b30292 0x4fc25f8d81097a 0x2f3c0968b2b0056) (w 0x397c54b8ade827f 0x1e04514892b12de 0x12d42f7859d0f12 0x2241678390952f)) (q (w 0x6ec12d82cb010e 0x397c0578adf0c8e 0x24ac4b7865b064e 0x1e3430b8c871956) (w 0x5246b687890f02 0xdf424285ef0ba6 0x167454b84bf1b02 0x78c25a8bcf027e))) (q (q (w 0x4b4595855d0056 0x187c19389d8827f 0x2d642bd8e570c2e 0x2744361896f1486) (w 0x230c2f787830f02 0x96e45288e3116a 0x25bc68984a11a89 0x1ecc0a48781190e)) (q (w 0x360425e84850bde 0x2cac09f825b097e 0x353a09fc02b025a 0xac09f8cdf09ca) (w 0x3714454413f825a 0x1aa45b486d084b7 0xf1c323c1b11812 0x38ac05781930b02)))))) (q (q (q (q (q (w 0x1d2c3cf89490a66 0x22a412d87a50f46 0x206c3f081e31656 0x231c1d988eb11ca) (w 0x1574096813f1172 0x2b6c32388a884b7 0x64c2bd8581078e 0x1e7c4a485331c56)) (q (w 0x19543d287a30e96 0xecc12d84e515be 0x1f8401581e3118e 0x23942ae88b91036) (w 0x96e096813f11d6 0x37d41e3cc870941 0x174c242814915b6 0x12f41be8bb10f66))) (q (q (w 0x96c096813f097e 0xac444b437d8056 0xf9c4be810301f6 0x2b4436818b0a46) (w 0x11fc2428495094a 0x18521f3c1bb09ca 0x34b42e988ff035e 0x141c66f83e7005a)) (q (w 0x1d0c71589fd11a6 0x1e943d486950f3e 0xdf42728adf0caa 0x22e4475859d04b6) (w 0xac096813f11ca 0x1174446402b8aba 0x52c6968484825b 0x1d7430887db1592)))) (q (q (q (w 0xc7212dc615027f 0x9ec18f421d843a 0xac51588f286fb 0x249c02b8e1687cf) (w 0x16840ca8c948c8f 0x24fc2b5895109b6 0x1fa442b84bd07e6 0xbec3b088e911e6)) (q (w 0x183c0a3833111de 0xf9c3cc88f5100a 0x191e01586470056 0xc2c188834d0245) (w 0x6000829b032a 0x2014668802b1a79 0x191c4568c1f0af6 0xf9c3cc802b11ea))) (q (q (w 0x191e201833887cf 0x33d2354c1bb06b9 0x185a0dac221036a 0x337c1f342218ba6) (w 0x88611086148ec3 0xf1c25f461587ce 0x22f43d983b318ba 0x10941a188f31196)) (q (w 0x165401686110bae 0x2401588e90ec2 0x2c721e3c61507ce 0x1e3432d838b058e) (w 0x32ac2f782df0316 0x30c6b682a110e2 0xf1c25f8485190e 0x241a18595005a))))) (q (q (q (q (w 0x18543b0832711e6 0x150a1e3c02b07ce 0x34a448c43e78782 0x14ac70b46159686) (w 0x27662cf892e8ec3 0x40c1f487611aa1 0x148c2428093015a 0x332443882df0316)) (q (w 0x1e2c3a18d3d1392 0x139445e88f30bde 0x15e23b0cd3d0baa 0x1d82515c5e30832) (w 0x17bc3c189d11526 0x1d8601583c711e6 0xc9c1104a9399be 0x2a4c0d888ad0002))) (q (q (w 0x26fc36181e3096a 0x136433486ab148a 0x1cdc12087e910ae 0x1e0c4e88a4309aa) (w 0x23cc46587610bde 0x2a5e015855d117a 0x100468a81cd0075 0x140c2838045040a)) (q (w 0x175406182a11bb2 0x2a4c15180931bbe 0x17642ae83c70056 0x4fc2e9802d090a) (w 0xae3b08a970442 0x279209fc0271209 0x31ac59785030a0e 0x287c44441cd966e)))) (q (q (q (w 0x4c403c43c79562 0x287e11189788ec3 0x121237bc6f717f5 0x38401c4a939bb2) (w 0x23545c788a0952f 0x4c00787789657 0x1d7259bc3731ad2 0x175c318475d8c72)) (q (w 0x18c2018e5d1b42 0x15725acc02d0b62 0x2da60158b59083a 0x366c5e7c4091809) (w 0x310c1b98da10452 0x1740948e6d1952 0x1d742d88b6900be 0x2e46024b698056))) (q (q (w 0x2fc6178852b0552 0x31763ae852d036e 0xd142018dd91b09 0x1d742ae8c5d00c6) (w 0x2b4a62ecb690056 0x10ec5aa4c958a16 0x2ab44fe8c9302c6 0x391470487cb1cbe)) (q (w 0x1e244958a291b9a 0x33c40108781140e 0x2ab62f7878b1392 0xc9c55681c110c5) (w 0x3c12e83751b76 0x30141188347192a 0x135c14a86668463 0x29c44fb8e091b2a)))))))) (q (q (q (q (q (q (q (w 0xa1467f81bb19e2 0x1394285800f043e 0x12cc6d682310a42 0x30140db82911082) (w 0x14b4295855d1216 0x281c4898b690b62 0x1d7462e85ef0f02 0x175c65b421f8056)) (q (w 0x87c03184031cba 0x87e5b4802d0056 0x33fc0fd8bf101dd 0xa3c515862b050a) (w 0x142c2828577001e 0x49c25f84c30156 0x242c2ae8c05017a 0xac3ae85b10a5a))) (q (q (w 0x18ba0fdc21f0a56 0x307c6f9421f8a0a 0x1de4649873a8463 0x36e40078d0718f6) (w 0x87c3178d3509ca 0x32a4621822906e6 0x8a62d881291cda 0x3762100c2010559)) (q (w 0x230a142c0bd179e 0x442333c9c7169e 0x3012088c2f10402 0x54409382018a56) (w 0x199c0648111031e 0x382431784e50a16 0xc9c2968285043e 0x8a47228e870c1e)))) (q (q (q (w 0x1fac2bd855d0956 0x26544e8858d0b1e 0x17bc3c08a070f06 0x16c40fd85d3043e) (w 0x2e1a088c02b0eba 0x18c20e85d50a0a 0x100c5ac8a92824f 0xb4015812700c2)) (q (w 0x444016855d1c92 0x1fac6308e48824f 0x446088812703f7 0x25e2093c9f30a41) (w 0x2322114c131157e 0x16c431742859292 0x199e6b684848957 0x14824fbc52d00ed))) (q (q (w 0x12fc2428d6d02e6 0x2ab605280ec9527 0x2a4a006c18b0019 0x2a4e01585d3005a) (w 0x1fe66f987f91b79 0x6ac25982f10559 0x22ec3d989490936 0x35b40d788c90aba)) (q (w 0x148471c81730152 0x1fe44e884bf097a 0x2a4c2f78783132a 0x2afe088802b0c72) (w 0x150c1368145123d 0x27f41d9858109e6 0x22ec7438dd3079a 0x29ec429881f0fca))))) (q (q (q (q (w 0x239c464845d12ae 0x2afc5b4ce0916b3 0x24ac50387f911da 0x1e243c089d1132a) (w 0x18e454985ef0f06 0x1752549c1110056 0x2afe28285d3005a 0x37625c3c02b1526)) (q (w 0x2f3e2428dbf0752 0x1fe47048b5911d9 0x27444ca892b140e 0x17bc3c187890f02) (w 0x18e45498505170e 0x1312549c1110056 0x2e1e0bb81731c72 0x16fc6058bf18a0a))) (q (q (w 0x141410f8d350a42 0x1e0c4e881fe98bb 0x2a4c0ffcc5d0bde 0xddc63e4c958056) (w 0x18bc2908ca78b7e 0x16fc5f88c7c996f 0x141410f85211a6a 0x16fc1ba8630843f)) (q (w 0x23b410f8b6899a3 0x26544958a070ff2 0x1e0c3c4878113a2 0x2a4c0158c950bde) (w 0xa54186421f8222 0x325669a8cb69527 0x4c68389fd0e75 0x16fc63d8011001e)))) (q (q (q (w 0x355451f4cb78b36 0x337645288a1113a 0x8863298ce70441 0x21ba10fc02b043e) (w 0x3644c88d5001a 0x41c0d181a70409 0x126c0758e330212 0xdc43d98e391816)) (q (w 0x10ac4948ad7097a 0x41e01585d5124e 0xc6c60583ff1951 0x2b5c25f84bd06e2) (w 0xad45404ca99252 0x328c2a142b58a86 0x20ec33483cd0d56 0xecc0a3823f1186))) (q (q (w 0x23e46ca82fd004a 0x2d64355c7fd0ca2 0x38045acce451c12 0x26544958a071952) (w 0x1e0c3c4878113a2 0x157408385ef16e2 0x174c01685d90222 0x87c2e8842b0c72)) (q (w 0x24142a141078056 0x2afe55f802a8ba3 0xc9c35589d5063d 0x2da43288e451c12) (w 0x26544e8855d19c2 0x281c3c4892b0f06 0x15aa355c5ef0f02 0x83c3878569086a)))))) (q (q (q (q (q (w 0x51c11f831d148a 0x23e40128415064e 0x10d63fe86510afa 0x14143158abf0d55) (w 0x41c27285090a16 0x87c088802b0c72 0xf3428d8aba820f 0x231445b88d1198e)) (q (w 0x32dc31746ab91c6 0x24ac29083731a6a 0x317410f85ef0f12 0x7fa4eac02b020e) (w 0x17520ffc02b020e 0x33e46624abf9b02 0x337c5ac4b6986de 0x2754284850b16d2))) (q (q (w 0x1e0c4ca89d1043e 0x1e0450386ab1256 0x7fc2f787891452 0x444015810718ba) (w 0x4463e58836820f 0xf4465e41ff908e 0x174c0168762843f 0x28aa355c10711d6)) (q (w 0x23c44ca8c1f0af6 0x9ec13a85090b62 0x1d8e083802b15a2 0x2c0c29a82391489) (w 0x71c15889251232 0x1244235879b0272 0x15ec3f584db0a86 0x28ac1e68a3f175e)))) (q (q (q (w 0x1bcc39487531172 0x9d413d88970ec6 0x213c40d87e106ea 0x234c2d888f111ca) (w 0x2b4428484e518ba 0x12ac31881070056 0xac47585b10d56 0x33b2158c1071152)) (q (w 0x11426282051c62 0xdd41548d6d017e 0xb4c16d88971106 0x33244368b8f059e) (w 0x176447888a917e2 0x1766015862b068e 0x1764355c3ab0ba9 0x1e7432d86590756))) (q (q (w 0x1e643a588f90356 0x23c4454832d0ca2 0x2f3a2ecc2b1020e 0x176429085090a16) (w 0x19641d5855f0056 0x41c47888a9065a 0x34d45c245d98562 0x1f2e3a488968ec7)) (q (w 0x1aaa423c5bf0c61 0xac432c85d918ba 0x22a4478832d0056 0x41c4788d3f020e) (w 0x12ae31c84aa8563 0x88601582210561 0xc5c1ff81b500c5 0x12fc25e8e330252))))) (q (q (q (q (w 0xdc41b98b85124e 0x34d401581070442 0x8841b88373170a 0x10d20dac1070056) (w 0xac64e889950ebe 0x6d601581b50a41 0x15e221ac9811cf5 0x89c2df8371024e)) (q (w 0x49c2e98a74824f 0x166419c821c824f 0x34fc2ea802d0846 0x49c1b8850511e2) (w 0xac11081b515a2 0xdcc3b14127820e 0x6d631c863306e2 0x6d456883711a3d))) (q (q (w 0x41c1108127036b 0x199c25f402b8056 0x12140b98d6c820f 0x2c2c4464127897e) (w 0x2a4a10ec89f1c0a 0x8864528893065a 0x230a290c14b0689 0x249c03a45d989ae)) (q (w 0x1d244968a868ccf 0x2392496c3cd0ec7 0x11743b947cb8f96 0x22ac46488d51132) (w 0x26066c081068ee7 0x275600780111d09 0x2752549c295155d 0x18ca4eacd1906ee)))) (q (q (q (w 0x6dc6f54aaf994e 0x2d6620a8e669607 0xe2c12f81550d7d 0x52c03141558712) (w 0xdd431a46bf84aa 0x2f3e03e8d5296e3 0x2c0a5f8c2d51129 0x2d244694b038682)) (q (w 0x15c61f84be9693 0x329e49785429947 0x15f41d98295184d 0x230c46788b51126) (w 0x22344968878984f 0x27f46eb4ca9915e 0x19e42f5892b0dba 0x11746548d54996f))) (q (q (w 0x309c4734cb7996e 0x322a613c8a511c6 0xa5444c888b1042 0x309c65b8df31952) (w 0x3252613c59b1c12 0x31742ad8c2713aa 0x18bc2df86331a6a 0x22624eac02b0c76)) (q (w 0x22ac45d8885125a 0xb409389d4925b 0x18ec319862f0b9a 0x167446545cd8056) (w 0x167445e49d5918a 0x16744684c27916e 0x1ecc25e4c8b91ae 0x227a65bc49b192b))))))) (q (q (q (q (q (q (w 0x6ec1624cbd9ac2 0x5c0754cc597f2 0x16744a587ee998f 0x15f43fe8a050e8e) (w 0x22043b188948ffb 0x15f464e4cc9914e 0x227c46288cb13aa 0x173426b8cdf9192)) (q (w 0x6ac5b78c6699c3 0x1e7c4a489fd1c12 0x2fec17487a50e96 0x22ec6e38d8d1b32) (w 0x34f466f8ce111da 0x382c01585cd0ab6 0x339e1d5815e99bf 0x33b62be859d140a))) (q (q (w 0xf0467689df1991 0x2a3a664c4a317c2 0x31a44fe4ced8376 0x15ca67ac8a118d3) (w 0x327467a457380e6 0x33242b9857d0b3a 0x12d4015855b19be 0x70c068867099eb)) (q (w 0x1e94395879f0922 0x1d1426e89f1148a 0xec43a38793172e 0x1f7443580a108d2) (w 0xf34440884b102e 0x1d5c6d988d109e2 0x33d445388d109e2 0x337c25a8cc90ae6)))) (q (q (q (w 0x2f82050c02b0ab6 0x137400e4573992a 0xeb433c89d108d6 0xa543a9892b0762) (w 0x221c44d87ef0ffa 0xf3442b88230fd2 0xb6c6768b8e8e8b 0x394437987531ab2)) (q (w 0x1d1459082e910e2 0x235c45688bd110e 0x28447788050ae6 0x337c2e6802b0ab6) (w 0x2c9c4ef88988143 0xb3c326875b0dba 0x2f8430380c90782 0x1d1647a84a31286))) (q (q (w 0x3243d389e70c49 0x29bc4fe895f1256 0x36343a28d4711aa 0x22ac47a88ed1176) (w 0x337c2e6802b0142 0x28740f288688143 0x18962518607059e 0x15f43128d451b25)) (q (w 0x229447488e311ce 0x17340158cdf0142 0x17ec23f8ce08143 0x2842e9802d0056) (w 0xf0424d88d48c4b 0x1e943cf864d13fa 0x23b445d8d8d1562 0x173431288ab11ea))))) (q (q (q (q (w 0x189601580a10bf6 0x230c5dd88fb10d1 0x19643ce83b30cb6 0x239c2be832d183e) (w 0x21fc47488e3116a 0x174c0168625114a 0x156c2e680a10bf6 0x14ac6ee40a18056)) (q (w 0x17362968e0f18aa 0x1732312cd97097d 0x325431245cd85d2 0x156c3a2c5cd0c4b) (w 0x21ea3fec02b0142 0x2a2454348fb978a 0x3792537ca2313cf 0x32a2544c34f1416))) (q (q (w 0x17345448de508ba 0x37cc050855b1c86 0x21723fec02b0ffa 0x2a2c15e4a898ec6) (w 0xbd425481149643 0x13c46b741158186 0x1be2544c3cd1512 0x21cc42d82950f62)) (q (w 0x1be61a783cd1512 0x2eec544c9c30e91 0x2f1643d888f10ca 0x21dc0398d6f10c1) (w 0x173408a8bc50df2 0x279c3fa4073808e 0xf3427885cd1112 0x1cc4508875113a)))) (q (q (q (w 0xac3fe85730ab6 0x1d144f140738142 0xac050855b0b9a 0x29bc44c46f980e6) (w 0x23541e688850b9a 0x22ac45d86f90ae6 0x284015855b00e6 0x2845088d3d00e7)) (q (w 0x34c61746f98056 0x714438875b05ae 0x226c08a87ef052a 0xf3446b88870b9a) (w 0x22b437c857311ae 0x156c0238073117a 0x1ce050802b1422 0x1b5c5ab46f99c16))) (q (q (w 0xa5443487a505ae 0x224c08a8d1b06be 0x1be42b98d450b9a 0x1cc452887f11d2) (w 0x156c02380a11422 0x6ac53940738056 0x268c0648cc48143 0xa04641894e8ae7)) (q (w 0x37fc548428186ee 0x232c1d988bc8df3 0x1ff62ce8c9c8e8b 0x253a4f1cddd0f0d) (w 0xea425e49e78076 0x29ce08b8cd494df 0x1e925e2c63d19d1 0x2d9446843e587ca)))))) (q (q (q (q (q (w 0x17c6fc4c2f918a 0x2f140394c958816 0xb4c5c74cc58056 0x8744e18bba9993) (w 0x232c6f1887910c6 0xbdc3044cd59192 0x31a66fc4a705ef 0x327a670c0a70292)) (q (w 0x27f43a885330b36 0x117433c89250766 0x383c0db85208ea3 0x12fc67082a9054e) (w 0x17a45cf84908a43 0x38247228de7079a 0x1b0c3d2872b069e 0x3824278880d0f46))) (q (q (w 0x20ec52289bf1196 0x2e7e64885870f9a 0x136c46584f1065a 0x37cc70484d709ba) (w 0x84433a4c9f896a 0x5741948153061e 0x9fc351866906fe 0x268c4a7864b0c92)) (q (w 0x3241e883d31132 0xa5414d829d09b2 0x1b0c26a8c770916 0x1e943d1872b0cfa) (w 0x351c6e3845d101a 0x214c46488f511aa 0x327c45587e5103e 0x14843124c9f896a)))) (q (q (q (w 0x14866628609094e 0xa9c1548d390d7d 0x148464f46bf99c2 0x136c5cf45219c16) (w 0x22fc19684f109ba 0x135c66a4b9f913e 0xba417982f51be6 0xba444c4c9f859e)) (q (w 0x20343d2867d052a 0x23d446a8d4708ba 0x382c64f88ab1192 0xba43124c9f8a42) (w 0x2312290cc9f0a42 0x2e1c6054c9f927e 0xa545c7885c970f 0x2224548887499ab))) (q (q (w 0x87422e8a8119aa 0x1b5c3cf865b15f2 0x1fe43cc87930f3a 0xba417982f51c16) (w 0xb3c1a3859b1422 0x16fc6628b870c0a 0x18ec3198d35127a 0x1d4445d4cd58a42)) (q (w 0x117414a86791256 0x232455788d51132 0x2e1c66a88ab11ce 0x34d449e85bf198a) (w 0x1486290863b0c66 0x19e66f18cc91119 0x1c8614a82d30e41 0x1c823a8c2e90c09))))) (q (q (q (q (w 0x2e1e5c789c39386 0xb4c45f888d10c6 0x33266f1888d10c6 0x5460a8816d031d) (w 0x11920b6cbcf0c69 0x26fc091418f88d6 0x11965e285208247 0x110e2f3844308b5)) (q (w 0x284a0d1c1a30551 0x13c456f452185ea 0x16840e485409427 0x1626278858899ab) (w 0x33d61ab85a90c45 0x33e604380890721 0x31061a681851881 0x35c2618c40f1861))) (q (q (w 0x103c2194d198896 0x10ce17d8e22881f 0x7324dec1dd1379 0x77448b41cd85ce) (w 0x300617d8c00922f 0xa02694c5050979 0x320c2a342818506 0x151e0118c088507)) (q (w 0x300a5b5c3d316d5 0x292423f4c038112 0x7629d801c9493 0x2d320c1cb130305) (w 0xdd468b4b4d9ab6 0x34de2838d829813 0x178a6a7c6a302b9 0x443bc4d5184a2)))) (q (q (q (w 0x4c008873a9aa7 0x18ec4234d61801e 0x3c0098d52908f 0x6be47f81ae9aa7) (w 0xf862f283e10bbd 0x1e8c649880d1179 0x117433f86d10d4a 0x28ec1ba8ca88cff)) (q (w 0x354c45f863b108e 0x1a96232850b0a12 0x232446584b5173d 0x2352352c6a5178a) (w 0x211a496c4d7125a 0x256c4a74b9f86ea 0x35ae5cf8ca99906 0x142c2848a3b125a))) (q (q (w 0x24b65e2863b08ca 0x379433f82951b29 0x22ec22e8a0a8cff 0x10cc33f88d511ea) (w 0xf342b9467f89ca 0xba46f2845d1c8a 0x371c6368c768ae7 0x3242b988d511ea)) (q (w 0x1f9c49b867f1346 0x1a94232892d178a 0x19fe5e28df28ae7 0x19fa352c4d71155) (w 0x2f146e645738ae6 0x34fc2b9c5731186 0x24b674086528cff 0x12f2636c3b31171))))))))) (q (q (q (q (q (q (q (q (w 0x348c4784d3f888a 0x78233fc5730cfe 0x786106820904e6 0x8441c6818517d1) (w 0xca40ae830f0466 0x24643248a450d42 0x1354368829d0536 0x117440d884f0fc2)) (q (w 0x12d41e886c3118e 0x2d9426c87ab0cb6 0x1e8c3d2872b0916 0x231c22e834f101a) (w 0x234c4798d3b11ca 0x8462b988a90cfe 0x354a2b9c2951629 0x1e8a33fcc7d09ae))) (q (q (w 0x285432846a1992e 0xb1c63f82cc942b 0x14ac2968078962b 0x18f631e8a5498ff) (w 0x27da52ac371166d 0x102471449f78a56 0x1ec2858667166f 0x310a333c12f02d6)) (q (w 0x199a4fbc9f70262 0x6142914c4386e6 0x29546148d529ae3 0x30a655e863b1a6a) (w 0x142c6bec3730c65 0x18ec69a8b5d1b07 0xf4429f4d91957a 0x3666125822c9b27)))) (q (q (q (w 0x30622d6cc510b59 0x2b0e4ad8c831586 0xce403181291c5d 0x368626b889898a3) (w 0x27dc0088d690ccd 0x35a60c588708ccf 0x23d444288351131 0x191c2624dad91ce)) (q (w 0x2ada114c1310452 0x366c114817b13e6 0x17b41088bc50402 0x84410082290fce) (w 0x31f2100cbc50bda 0x142c00786479d0a 0x18ec508852b1a6a 0x2f14296820113ee))) (q (q (w 0xc8a100c5ed0422 0x66c2084db78546 0x19a452286770e1e 0x122c26c809d07a2) (w 0x1e8c395875f16ca 0x254c2c0857f0f4a 0x23b46c68b6b0c3a 0x1f9447a8d4710a6)) (q (w 0xa7a33bc4d708ba 0x15a404e83d10336 0x1cac3af8b650916 0x254c50987a50f46) (w 0x351c40f88ed1b1a 0x135c22e87e511ea 0x316431d829f8cee 0xbec1008bc5055e))))) (q (q (q (q (w 0x382c25a85ed0422 0x136410f4c59978a 0x1e943d1872b0916 0x283c4a985810afe) (w 0x351c429881f11da 0x135c22e87e511ea 0x2f4c389421f8cee 0x122c2b383d107f6)) (q (w 0x1e8c395875f09aa 0x36345b589530f4a 0x207c4768899141e 0x11743f288f51a8e) (w 0x12d410fc21f09ae 0x31642f6821105f6 0x2f147058bc50402 0x2f4e31d8a3a8cef))) (q (q (w 0x1bf40d583970a71 0x327c19386691a96 0x1d7c4fe860f189e 0x13743a5879f132a) (w 0x15f43d287a309b6 0x275446288c90216 0x230c3e6883b1196 0x2f141008bd30cee)) (q (w 0xabc25a829e8217 0x17b410882fb1c16 0x36b214fcbc50402 0x382a1cbc8f51b1a) (w 0xbec25a829f043e 0x2f1410085ed0422 0x360c26b8c7c843f 0x87c55e863b1a6a)))) (q (q (q (w 0x87e5e285ed0422 0x284c1748e510f45 0x232461488cb1c3e 0x42c10f88c3118a) (w 0x17b41088201178a 0x80672d8a0c8217 0x42e0858bc51c11 0x18ec69a8d831a0d)) (q (w 0x20a456f421f957a 0x19de1a38cba853f 0xb22414cb010341 0xb22580c0390076) (w 0x39c1b6899f13ca 0x14b458087970262 0x2ada614c2ed0a56 0x315262ccce30806))) (q (q (w 0xbbc59785031c7e 0x34da64fcb6f01ca 0x129c5b78b2f06d6 0x32ee0728a3296df) (w 0x1cf6291873d15bd 0x320269bcd9d0c99 0x141c6d74c8186d6 0x69c1664daf8a06)) (q (w 0x36ee5ed84be9b73 0xe9c53081cf00f1 0x29826dfc4971082 0x140c283849512b6) (w 0x373e4f289a29b8b 0x37e624a8df592fa 0x22326e7cdcf129d 0x18826ffc86305a6)))))) (q (q (q (q (q (w 0x2dba60dcc1b0406 0x37125b7c2ed1976 0xe26e2c2ed1902 0x296c0db81b31c7a) (w 0x23fc6df8dc50942 0xbb42ad8c290c12 0x36ba52dc10b16de 0x2dbe1768c811b8a)) (q (w 0xdb44f2813107b1 0x38e416381cf098a 0x2dbc1768a610942 0x2dbe1aa86f687b3) (w 0x279463e828f0415 0x4c4114899f0a0e 0x302a4cfc7751cf2 0x8a463f807700ea))) (q (q (w 0x36da114c52b0a5a 0x354c09880ab044e 0x141c24a84d70ef2 0x7844cf82290a06) (w 0x267e022852d0a56 0x23b40c582d316dd 0x2dbe473886f1132 0x3802605cd970989)) (q (w 0x306a614c60f0afa 0x30a43c98c7f92de 0xc9c5b78c0b09ca 0xea41d380c7054e) (w 0x6cc628852f00be 0x267c47f87a1036e 0x296c4ba82f319be 0x34f42ad863d0216)))) (q (q (q (w 0x33846db40c78c7a 0xba46338e0f0342 0x2e46bf47a1993e 0x14b429582290f0e) (w 0x21dc41a888a933f 0x387a43bc8b5184e 0x267c1cb8d3d09ae 0x1e8431e84a705ea)) (q (w 0x15e24cfc10b018e 0x25e419c858d0806 0x1dd463e859b044e 0x5bc4bc458d9b5a) (w 0xd5450682270f56 0x37fc6a987790316 0x350426b8863111a 0x139428185070b1a))) (q (q (w 0x18f4296852b0452 0x267c08580c70f42 0x2a441aa8d9c82df 0x22146c688ed1132) (w 0x2cb4446422991ce 0x135c46188c510f2 0x177413b82928b1b 0x1e8431242778bce)) (q (w 0x1e7c2c645e78216 0x179c2728c1b0f4a 0x42c06387a10452 0x18f469e863d02de) (w 0x5be1be8322818f 0x25d2114c55b19bd 0x17341bec55b1bf2 0x31c23285030a0e))))) (q (q (q (q (w 0x129c0e6458d8216 0x1fe41428e44894f 0x1e943d1874b132a 0xa146898d3c850b) (w 0x16342538c670356 0x140c27282e906fa 0x42c06384650a0e 0x6ac4a44285978a)) (q (w 0x1e943a5852d03c2 0xdf602287f51c8a 0x218c4648679113d 0x1fd43d5865b06fa) (w 0xca4542854686fb 0x22645b789490ae6 0x239c455881f1b1a 0x26543fc8e451192))) (q (q (w 0x1e943d1874b0f3e 0xbcc69e87f506fa 0x13940f1855b0452 0x2f1408580c708ca) (w 0x1d2444c4229850a 0x8721bec8ab110a 0x32f443c888d05a2 0x1e9436b837d09ae)) (q (w 0x87669e8e0b0fea 0x872253ca8b0fe9 0x13945e282850452 0x82a063c0c708ca) (w 0x128210ec28f03a6 0x247a01cc03d0072 0xf63ee88171096 0x320a114c9d51185)))) (q (q (q (w 0x2a8c64080e91c66 0xdbc49382ed07b2 0x42c063850508ca 0x31c28284650f42) (w 0x31c28286250216 0x1f459b40c78216 0x5ac03a410b80f6 0xa16085812f124e)) (q (w 0x21bc44283831131 0xf6646a88e71176 0x223a232c1590715 0x94418e412d825a) (w 0xefa2c6c293048e 0x2b9431045e78afa 0x1e861768c808c4b 0x22d248fcc831be9))) (q (q (w 0x1e8448f4979984e 0x267e1768a6a923f 0x1fc03e8e310979 0x296e493807893ab) (w 0x2a1629385290071 0x2b9600980110071 0x2cb629385291809 0x2cde45f8a0f1119)) (q (w 0x18f44938b2d018d 0x30166cc832496df 0x3012605c3551131 0x9e44fc4c2780f6) (w 0x2ac150860893f3 0x327e1c08c0498a3 0x314624c849318a1 0x31442a989e513f1))))))) (q (q (q (q (q (q (w 0x1fc2dd87e702de 0x2dbc5968131193e 0x31c2aa85250a52 0x366c3ef49f98c7a) (w 0x272c4f34c518fce 0x32ca4f3c5290a4e 0x140c4f3800f06d6 0x14a42938b6f18a2)) (q (w 0x309a4f3c9f9018e 0x14944f3812f02f6 0x279e0638b6f0a52 0x33324fcc3711959) (w 0x2af469a8b6f8b6e 0x279c06385550c76 0x4bc1b98c2698a3 0x142c1b985c10a52))) (q (q (w 0x170606389e718a2 0x2dba628c0110a5d 0x2db45434b6f8aaa 0xf340e282d701a6) (w 0x327e28489ec96db 0xb2659c4a91439 0x34e43df4cbd98c2 0x18041d480770816)) (q (w 0x32f423f84851bb2 0x9d41f0825b11fe 0x180653a85bf108e 0x24f4318850b06f1) (w 0xcfc14a8b6c9b2f 0x35846838c190e22 0x49a6cccc7b16ba 0x366428586330e72)))) (q (q (q (w 0xe0a39ccbd30c02 0xcfa6cccb6d0bd2 0x31ec6b08d9917a6 0x360c561821f1b22) (w 0x35aa300c6010e72 0x142c6b5473986ee 0x180630087390c66 0x180239ccc5d1679)) (q (w 0x14a300c7391966 0x34d43004c5d85e6 0x9d40fd8a2a8c03 0x18c469a8d9704f6) (w 0x18042e686010b62 0x4546cc8b5c83f7 0x358463d833f04f7 0x2af45b4821f1586))) (q (q (w 0x1ce469a804703f6 0x2f4c3008a110a16 0x2ec4630857883f7 0x49e6c08126843f) (w 0x1d4a19fc9c31909 0x14ac3b046019ca2 0x1ce62848407098a 0x4a0fdc63b03f5)) (q (w 0x386a3b0c5090a16 0x14a4197477f8efe 0x152416449c39c62 0x14a45804a2b814a) (w 0x18242418a2b14de 0xa043174a6f83f6 0x7ec2fd8c9f0c66 0x270e4e184bc8503))))) (q (q (q (q (w 0x142428587d71b9d 0x18242418a6f1456 0x18ec3024a2b83f6 0xdd467242818502) (w 0x18ac70c8dfc94df 0x142428585550c0a 0x7ec6d98a2b0502 0x181431582c68503)) (q (w 0x34b425e8c210aaa 0x7ec6d982811762 0x28ae1ba8c0e8503 0x7ec29282e90501) (w 0x2c0629380788503 0x7ec64fc5b71279 0x154c2938d189967 0x142c55e8b6e99cb))) (q (q (w 0x32ce0fd8cb30a12 0xf7a591c63b1645 0x171c0b64d198a4e 0xcdc124832282db) (w 0x9fc67242498c5a 0x18bc318850b06f2 0x18ec2aa85b70f7a 0xa0614081fb1966)) (q (w 0x128c29489271031 0x7ec2828be107b6 0x18b664a84bc866f 0xf741ed83370a4a) (w 0xa04282894317c2 0xa062ea81fb83f6 0xcde475857d11e1 0x171c3decd2b1585)))) (q (q (q (w 0x32564fc82af0856 0x333431386111a91 0x149c6308ab700ee 0x142428589390a52) (w 0x360414083ab03f6 0x32f42ea42818502 0xa06292828103f6 0x154a301c6030909)) (q (w 0x7562e481d51a32 0x4ca12dc63904b5 0x17540168d2d17fa 0x142c14080170c23) (w 0x2922313c1fb04b6 0x1dc0fd82810c06 0xb2301c5290c4e 0x180e31386030f76))) (q (q (w 0x7ec301800f0c21 0x96c284850b0502 0x1eec20f85e08503 0x154c13985d50776) (w 0x33340fd852707be 0x142c28485b70502 0x229a139c1fb157e 0x14a403a42818ca2)) (q (w 0x5b40ea46038a4e 0x11142a9461186f2 0x18441ba81d7199a 0x149413946118c6a) (w 0x126c2528dba84e7 0x24a414183dd0942 0x16dc28289f9192a 0x1414093462784e6)))))) (q (q (q (q (q (w 0x189c13985b715ae 0x5b468889c2824f 0x5b6282807f07ba 0x9ce0fd85050ba9) (w 0x142c284876118a1 0x25964b283f08c4f 0x234445b8de91101 0x27642a149c391c6)) (q (w 0xf344e389fd175e 0x235445d88ed1132 0x37224ecc8e70fca 0x27444ec82b11386) (w 0x1e04503892b0f06 0x17bc3c48a2903fe 0xb3417387d69493 0x17841478a491ac6))) (q (q (w 0x69c2df8371083e 0x318c63083a30a5e 0x142427284b50c4e 0xac12d85050a16) (w 0x2adc1d5812703f6 0x1e0a313c2731272 0x225a524c5ef0562 0x3240dd892f059a)) (q (w 0x2ebc24885430b3e 0xeac39487531912 0x213c3f085d50562 0x22e447288d3079a) (w 0xdc447888eb066e 0x7ec25a8627170a 0x142428284e5024e 0x2762158c25b0a16)))) (q (q (q (w 0x24ac50381ab1b3e 0x17bc3c487811482 0x2a4c6e4462790a6 0xfac5d7842f1b3e) (w 0x244c5038b3f0356 0x1e0452089d11452 0x17bc1e687830f12 0x212c46888b7114e)) (q (w 0x35ec47187dd102e 0x384c24084b10c4e 0x139409385d50756 0xac412d81fb0a0a) (w 0x17541d584c08c4f 0x189c47888a9065a 0xac412d850503f6 0x16fc1b886348563))) (q (q (w 0x1fc565807b020e 0x2afa260c2b1097a 0x41a313c1fb0562 0x2f6c224842b1762) (w 0x128425281711906 0x1ecc25f8627196e 0x130409382b1097a 0xac63068388820f)) (q (w 0x239c46a89fd1175 0xa440db820c8893 0x189e35583ea8983 0x1742355c3531209) (w 0x2cfc04f80d7085e 0x271c5d78a3f07d6 0x1e244958a29079a 0x10be2f78781140e))))) (q (q (q (q (w 0x36222e8cd390775 0x9c42f0492f8186 0x1b9c2178ac284e3 0x358463d8d070dde) (w 0x27dc3338d9b0ec2 0x142c284850509ca 0x276629581068ccf 0x88411b81550615)) (q (w 0xd2414a8b0b037a 0x886452832d055e 0x2afe1ba80df10b1 0x21fc16e82211126) (w 0x2fc24084b1125e 0x13742968077012a 0x265436189130cb6 0x12d43c187810f1a))) (q (q (w 0x142c63d89d90abe 0x142413983ab0cce 0x239c08381fb0a0a 0x8862f7825b024e) (w 0x24ac16681bb0a85 0x32444c878906ea 0xf344e3842f0bde 0x214c45d88d518fa)) (q (w 0x12ec7374bfd8fca 0x32422980ab0bc2 0x13941e689c707d6 0xb7455f8af88977) (w 0x12c449784bb10f6 0x14b403b80bf0902 0xac33385330af6 0xeac11089d90b62)))) (q (q (q (w 0x41c093825b04e6 0x1e24514878313a2 0x7ec28287811226 0x24bc55f8dd68977) (w 0x1cec05f84810962 0xeac4ec86670a5a 0x7ec093825b04e6 0x1e0448981070a0a)) (q (w 0x18ac2ee44bb8976 0xfac60c8453059a 0x1b9c1e6842f0af6 0x320c68381ff183e) (w 0x3c6b0895b0022 0x12ec4ca8a290e22 0x2ff42f787830f12 0x142c27289d90442))) (q (q (w 0xac13983ab0cce 0x141412d85090b62 0x886093810703f6 0x15ec3cd89250a65) (w 0x15e420f827084e7 0x14ac138cbb10776 0x14142ea83ab04e6 0x10d4454825b11e2)) (q (w 0x49c015822115a2 0x8860fd81070b62 0x260212dc52d0e71 0x2a6a139c52d1946) (w 0x1784128824f0522 0x10ac030858f08b6 0x8842d88af704b6 0x49c0fd802b020e)))))))) (q (q (q (q (q (q (w 0x15c6ea84be8057 0xac1108980824f 0xae1108107024e 0x41e45d89a711a9) (w 0x49e12d8c431709 0x7ee293852900ed 0x8866ef800904ad 0x17c20080750265)) (q (w 0x93e29f88e68267 0xb3212bca6510bd 0x18d20ecc37503b2 0x155c0ea425b86e6) (w 0x35414c866e83ab 0xa408b818f16fe 0xbf45d7831f1772 0x1374193823f035a))) (q (q (w 0x1e544a889d1140e 0x15f43c187810f16 0x232444682d50be6 0x22fc46288af10f2) (w 0x231c3e6883b100e 0x28c41d98cfc885f 0x2ac18f80ad064e 0x2d3c06481fb0262)) (q (w 0x1e0c3c08995140e 0x7ee22e84e50bde 0xdc468f842f1ae6 0x1394282850903aa) (w 0x14140158e090056 0x2322217c3711a3e 0x10d646388c51866 0x10d46b981fb1c11)))) (q (q (q (w 0xb9c610831f064e 0x77463882cf1456 0x14141b88d1f085e 0xb7465241fb8056) (w 0x231444f88791192 0x28ac3b9442f918e 0x38243fc8b4f0192 0x1e0c3c08995140e)) (q (w 0x10be2178d730bde 0x10ba25dc9970ff1 0x141427281d503f6 0x756691802b0a12) (w 0x38220fdc76d0ff1 0x10be3c08a071742 0x199e44f8cc91191 0x20ec4628a491191))) (q (q (w 0x348c25a88c70cdf 0x374a373c3710056 0x17bc3c08a0709ae 0x754272871188ba) (w 0x38243738d230a0a 0x35cc0158d230a0a 0x2ee2373cd230dce 0x160c2f48311178e)) (q (w 0x13743078de70ac6 0x26543618a07167e 0xf342f787830f02 0x22bc464832d138e) (w 0x22fc46288c3113e 0x84438887cd1076 0x14140ea8d230dce 0x382425a802b09ca))))) (q (q (q (q (w 0x75601585051a46 0x18ec2aa827507c1 0x16fc0ea80c7108e 0x17ba0eac5090056) (w 0x14940ea4311885e 0x12443e985428b07 0x25429580768dcf 0x1ce63ae81d48e23)) (q (w 0x2a4c39dcd951131 0x6645b981548edb 0x8dc185830d1616 0x1b0c4898a070cb6) (w 0x1e0c3c0878d132a 0xb542fb82951cc6 0x227c446832d1bc6 0x1db23cdc8bf1192))) (q (q (w 0x244c3a189a51626 0x1e0c3c0878b12ee 0xd41e983d10bde 0x38246f98e0b0622) (w 0x1b9a188c55f0f36 0x1e243c0892b140e 0x22fc1ba84e50bde 0x202373c02b0a0a)) (q (w 0x33fc43c82dd1882 0x14ac2968779012a 0x268449584dd09b6 0x1e241e983d113a2) (w 0xcb42f786e70f06 0x22fc46188c9113e 0xdd43e6883b100e 0x7544fb82110622)))) (q (q (q (w 0x12d401584e50a0a 0x2f0c3b2801c8dcf 0xb3416e81bb09aa 0x3242af8cff110a) (w 0xdd438884d909ae 0x3240ec8b13134a 0x1d0c01a83d1169e 0x27444bb89a1140e)) (q (w 0x1e243c0878b085e 0xc443738e0b0f06 0x160c1088739096a 0x139428281d513ee) (w 0x27dc10885ef0056 0xac282858303aa 0xac28287391c12 0x10be0188ac483ab))) (q (q (w 0x3c0158d230c8d 0x14240ea80110ec2 0xe9425e41d58a16 0x51c194891c874b) (w 0xe2411983088a0b 0x364c54943098652 0x1e243c0892b1226 0x24ca284c2d50bf2)) (q (w 0x10d2285c1d50b7e 0x223419682d50a4a 0x1dca2c1c8c9113e 0x1e0c3c089950ff2) (w 0xdd42928d750c8f 0x121c0ea8cad13f2 0x30b2373c02b0a16 0x8fc4a8471189e6)))))) (q (q (q (q (w 0x26940a38a450486 0x90e2f7878312ee 0xdc40ea85bf0c69 0x1d8616a8c0c8e73) (w 0x22346f1832d0622 0x26542df8b710ff2 0x232444f85ef0f06 0x121c015850b096a)) (q (w 0x1db637381d50e72 0x1422323c6470bdd 0x226427784f30b5a 0x214c3f2881f1156) (w 0x157c1888e0b09ae 0x1db42df8b710c8e 0x142c12e8619096a 0x75439c84870056))) (q (q (w 0x57418443118dce 0x142c1888d5e8a13 0xe941de43118056 0xe9615c80c912d2) (w 0x25a424d80e50965 0x64c0f385468b5b 0x1cdc36883ed17e6 0xecc14a82d50612)) (q (w 0x1fe4722881f1132 0x1b0c51489130cb6 0x1e243c0878d132a 0x160c35285ef0f06) (w 0x12fc4b481170782 0x2dc403f85270c5a 0x38242df8ad7068e 0x75418887390a16)))) (q (q (w 0x30f43fc41938056 0xe920f3c8ab1112 0x1fe444c829505aa 0x1e0c3c089951226) (w 0xac0ea807f03ce 0xcb468041e78bde 0xd1c0c981e68613 0x38242df8b7115ae)) (q (w 0x142c39c831103aa 0x1b0c18441938056 0xe960158df283cf 0xae406483bd12d1) (w 0x1fc44c829505aa 0x149402b834716e2 0x1e0448985c515ae 0x77b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,777511577262185825676904652828),(3,15089733908562725355524),(4,16980213949),(5,968378385838825631),(6,693322592222474877832591245332),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,963876983758012502),(14,7220805236920506040623262741954566),(16,153941828894725),(19,229253879095315),(20,188186834760201105790816354310),(21,17114554581),(22,129758010237125),(27,106663500726409),(28,999917327796682898),(29,106663836401810),(30,579387977797812130688010534940),(32,145138219417609),(33,145140367032329),(34,1245321),(35,1376393),(40,15089778950057228369924),(41,102816686645417),(42,16980074605),(43,129207516225731),(44,1441184869865873447),(45,69520245214843587771252886),(49,13691617436),(54,14942214005766452543494),(55,17114833005),(56,11437553330685045260313),(57,9298208478321528496314),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,2194800032385321308686015562851482927395126465505192361988),(65,11806479191216153272361),(70,210015244574767),(71,1860056470931521615),(72,1540292101295194191),(73,14295793811),(80,12348334101),(81,127242468005662085500534803),(87,1612358492768493606),(88,833266547921559714),(89,1243008891927830546),(90,1243039678521843730),(91,1243039678521868309),(96,139100771778713),(99,136904634491092),(103,93696436745360302324047897),(108,10256632915856673923090),(109,10256777031044749778962),(110,10256777044239291965458),(117,819742003801809042),(118,963857191877664914),(119,963870386419859607),(120,117659959255191),(122,1477228511432826888),(127,4464440851152175808532),(131,13209003781538202837030),(133,8670969634170376511647),(135,1121499672852316308),(136,180334269095953),(137,11437526295343385591830),(138,75263528436841001277137032),(140,65798368007487139863547262943834980356),(141,15121510078609214046209153087049875460),(143,999917328065044627),(144,3858156880637391879129872562009310750438457350),(145,14351972229807048187922),(147,77078171643959491331211384),(150,963886880704323638),(153,66196252703304158041825426),(158,14647124667723489001476),(159,69288098578951299164379678737409638404),(160,122113313967531487679283229),(162,544982289659494429),(168,7047502999208993161364),(170,3568263526443546791099684667418792828747341842),(172,210015244001311),(174,1270064574820999191),(175,136903627808964),(179,125731753507048062728749078),(181,1058450378587398298),(182,5172593874693108241112054520823966),(183,103366643802266),(190,139104932913368),(193,479133192635847967051101789558443071291396),(198,10805821596),(199,14351958748145626693636),(201,9408956498957017931897),(206,15384809760547429187619),(208,11476992165),(209,12349366420),(215,8634112158326697738395),(216,1315075283132653602),(218,9408979024651736277112),(220,94569275629730),(224,66524614721561),(225,1612358492499599401),(229,10846928735012546469922),(230,986407080079843481),(232,8560329682881567023240),(234,17114587355),(236,1148518522038804630),(239,1035923583082487970),(240,574473698252265855907775398024),(242,4686036004053235204121),(243,126038708035550860536143922),(246,9187446939738250166418),(250,1333096278779002897),(253,9298212972023134527609),(254,1878061525001658410),(255,180335343747089),(256,63473212974257378134567412989639573508),(257,1035927978377003071),(259,136901815623844),(264,8486488679886760657016),(269,1342130966160039973),(270,8560118013149727498376),(271,130857655902378),(272,139101912539284),(276,9371999958215322099796),(277,103371644043164846922571798),(280,14020660519686072410220),(283,114859537981652103437107245),(286,1441211807900737568),(289,117270269006544769584177168),(290,1914088669464338473),(292,918837139931873428),(293,104466155413658),(294,1067481766225600674),(295,13209003790334295916614),(297,9445804950007913496744),(299,96720928442545886531616816),(300,1035932928931324066),(301,1148548761762881695),(305,96725281459813916304801824),(307,1342104577746755623),(308,118478825850722435089956870),(312,71939794188746695806304431),(313,1058467972921335994),(315,9445795942808658739368),(317,186343470699751238619803023478901173565092009410486313),(320,14020579440595034406970),(321,71939609662749818309951646),(322,8670969634170040967327),(326,1369121227842879528),(329,97318457409704),(335,38387342839918694645800982),(344,11806479217055079268400),(346,124834799207883084621340695),(351,11437553315291882373142),(364,4464575970687882510377),(379,1121523865060974745),(382,195721458982985),(383,195720251023433),(388,94908868180474159287459890),(392,1148554259119595607),(400,1004406083547381919),(407,8633995072433504403602),(411,1135043461243666541),(412,13691756731),(414,9335110967619680190651),(415,562997786136993817),(429,118477608298068373619736582),(430,544996034964029478),(433,210015244214303),(435,115463853326510728799469599),(436,122106156644342787438133278),(445,139650796044470),(446,93701049016916508178088039),(449,31133049957880832020783129),(451,16980475965),(459,76776087758510871064936572),(462,15532527845919515246659),(463,126457663250629),(464,8634076146023091626146),(466,1148556458142941242),(474,1724175665335251888982071854546948),(475,11953868503918762827842),(477,13691822274),(478,513188183570889966138366423307402265698363),(479,1053942376886517823),(482,1540278906216013846),(483,1720477324451766382),(485,1477237307928551432),(490,12027664488512367419458),(491,6653437517734143567478510691098649),(492,623991300930485710775752032338),(495,117661570228418),(496,1153052362061496496),(498,25703579684),(499,196825936879654),(519,1486240109874995269),(520,896368328881499156793367478314),(521,12617996332616565383199),(524,14027440331),(526,129205167038633),(528,1513254010252525640),(533,1148548761762881719),(534,210015244394575),(535,193134968324319696343904960528),(537,139650191056955),(538,76171477274741064618967096),(542,1712331),(545,1153051262549852336),(548,13209003790340335829102),(550,999919527021469868),(554,122608164495519),(556,8707908155565558743216),(557,14027440332),(562,115464222261395501860978719),(564,562167573737144375381204210022444532023300),(566,120410952949907),(568,14757800630218742456355),(595,1400721750908461150),(597,140204713009374),(599,25233924121),(605,13909980067340188336253),(608,1044936280230928520),(637,1720444883556851791),(642,14499483149046451929092),(644,435613607577498147358500571998905897811991),(645,140204712878255),(648,139652943790294),(650,8120844338),(656,136904768675993),(664,8388976681),(669,23891640325),(675,25692736024507482068238342),(679,12617996332616766644249),(695,1765455589385273416),(697,572008835225968695),(698,1076489516310028442),(708,69827109249083),(710,855786745417285800),(713,139104127639708),(726,631424381627700822464548880567),(736,136903896236219),(741,837759151493054619),(742,1121525515268055208),(744,1135015421013369018),(746,136353804886212),(748,126458065297510),(755,8633895951455629451327),(757,28991701042),(763,25233924151),(768,197374686240875),(769,15503450258),(776,42373970153603864432187192540487032990),(778,1022656043621925392297821782020),(786,4686036004055584063548),(787,99141067757347575878459462),(798,16980582587),(800,210015244476475),(801,1396148323836420118),(802,14499438098204019703812),(803,76170960675835015050215545),(804,14647012050793696116740),(805,14794586003383372529668),(806,1612358492768493638),(807,14794631044877875544068),(808,208915598762044),(809,17114833132),(810,572015983461122086),(811,1441185969646010393),(812,68726657941564),(813,3547457),(814,69827109306423),(816,9777116656828877504516),(817,3350793),(818,563009334230417468),(819,76170222797050573493567572),(820,14610163604140780027908),(821,14794640053176776130566),(822,14942204997467551956996),(823,623992509782554388350387306580),(824,14351918195407746891782),(825,1148547112294277310),(826,14610172612439680614406),(827,7047228253789777281062),(828,96721887808381444122173465),(829,15089787958356128956422),(830,28253503538),(831,1135023668155760798),(833,3219733),(834,3252501),(836,3186967),(838,3252503),(842,3449113),(844,12617809941),(845,3547417),(846,12349243429),(847,3219739),(848,14131205879983705538667),(851,4685896366076507537434),(852,752167665607172152),(853,2089281327771851134103541122203652),(855,3252519),(858,3449129),(859,1677910021),(860,3547433),(861,3186987),(862,3219755),(863,9298113878537547243672),(865,3416379),(870,140204712902846),(871,3416411),(872,27985068082),(873,1053944575775555645),(875,3449143),(876,42537385134066283817236469635111788552),(878,3547447),(880,7748194937405214223364851924860934),(881,3219787),(886,14430150809),(887,106663500726289),(891,38387342839901100647579680),(892,495452587819458601),(893,981891382267494490),(894,3252549),(895,3187015),(896,12064467880474358890500),(899,3449161),(900,1914069978505052168),(901,3514697),(903,3187019),(904,1540278906819895327),(910,873790697559441448),(911,11437247068867953836070),(912,1396163717200535577),(913,3449173),(914,11806488197316097802265),(915,136903627808916),(917,3449175),(919,38387342839918694645801010),(921,873787398353469464),(923,66526158331940),(924,140202430914735),(925,138552693669942),(926,4685954936513512472608),(929,3514721),(930,139652204838981),(932,1396172513293557801),(933,3449189),(934,544983389372350514),(936,140754200363191),(938,197370860912702),(939,572013783833763913),(942,17114833131),(943,3416427),(944,544987785875390519),(945,463909248486006825),(946,307042076882410848209233641476),(947,2535576055185477864299206549831684),(949,1144020968852832382),(952,14094276344897459699798),(954,1135013769598091388),(955,873798394140835894),(956,954869784503271508),(957,195720317870121),(958,3800299527601094262825),(959,1058466323452567738),(962,2891897),(963,101166345371796),(967,117110337765523),(968,8191264202515270484093),(970,563016481123041336),(971,968378385838825619),(973,41875022827822829876713800590072430676),(975,3449191),(976,1121499123834806441),(982,100065759141929),(983,1540278907021344790),(984,100066833662009),(985,15436701895),(986,188022595969046),(987,101167351193623),(989,15906414786),(990,77077212341202917571018806),(991,12617973923),(993,1720444882751512638),(995,4464535452036943626296),(996,139100770574357),(997,93700901641122298884218921),(999,1540300897656692758),(1003,1004420374849577106),(1005,16980484252),(1007,9371950409822120460434),(1009,139100771614868),(1011,139652943757487),(1013,15906726044),(1014,210015244476471),(1015,108208232837426736717086790),(1016,1720444882952609847),(1018,1720477324451766366),(1020,14020660531782445645949),(1022,4686036004056456814651),(1024,8634112146777865838632),(1026,1144042956669296749),(1028,13135225823437870047300),(1030,210015244501051),(1032,128657491206250),(1034,1004420376862851223),(1036,972895730032459922),(1038,139652607492221),(1040,1053942376752324662),(1042,12617996332615760011289),(1044,128654538793125),(1046,188022595969094),(1048,572017632728301606),(1050,572017632728244265),(1052,25233924137),(1054,94569275646117),(1056,15436726471),(1058,981897980142665818),(1060,1711563583819587691),(1062,210015244632155),(1064,210015244501023),(1066,25636626463),(1068,104465886814358),(1083,76775423657683429792669768),(1147,100066833408057),(1148,195721459228708),(1149,963886879764799528),(1150,66525956866098),(1151,15705358483),(1152,14462598659850004201478),(1153,1582191371073917402547305542893572),(1154,2089281327771555914135819929124868),(1155,1720444884026351671),(1156,140202431078602),(1157,140203504918735),(1158,3137657),(1159,2809977),(1160,23892107372),(1161,3383607),(1162,1720492717882990702),(1163,69823546725023656029962390),(1164,14351864145614343290884),(1165,71939609518613187676946601),(1166,14499483139698522718212),(1167,9187406393047214530718),(1168,93695551328666912121307177),(1169,93694961032856553415655449),(1171,122060489056403),(1172,1148548761293119647),(1173,3481959),(1174,17181958397),(1176,3088741),(1178,140204712902863),(1179,1144036913717919918),(1180,128657827389637),(1181,1369127825113989160),(1182,140204444598494),(1183,1630371791967707210),(1184,1342104578082299938),(1185,1121518367436087446),(1186,12988048106798344429600),(1187,14497259667),(1188,195718774595620),(1189,3383655),(1190,1477224113386323976),(1191,136901479940246),(1192,8121057316),(1193,4685954936513512489010),(1194,3137879),(1195,13209409044479287640143),(1196,22079807544),(1197,113261375971486),(1198,27649843256),(1199,4058747618660606091286),(1200,3383611),(1201,3088681),(1202,1697901044883292168),(1203,1612349146651025481),(1204,1148538315932745878),(1205,3088743),(1206,66527836299334),(1207,3383679),(1208,3137913),(1209,69827109437495),(1210,136904768684201),(1211,3416405),(1212,1144042963648503880),(1213,118761684787223),(1214,100616656699542),(1215,25703686200),(1217,27918278712),(1218,828762946816958503),(1219,4464391319804625338390),(1220,986406529182982294),(1221,118761684983831),(1222,210015244476478),(1223,210021687222334),(1224,1153058408234655928),(1225,1121523864994226360),(1226,3416445),(1228,1040453574143271062),(1229,140754603008190),(1230,118761551667395),(1231,1121523313560445097),(1232,3481897),(1233,136901949841558),(1234,186922815889413),(1236,139100973129882),(1237,227057674731582),(1238,210015244443679),(1239,122608030015637),(1240,572023679438274616),(1241,572023678968512568),(1242,210015244378174),(1243,1144036913717887150),(1244,21542936632),(1245,3088705),(1246,8523364145387386757278),(1247,3186971),(1248,3449209),(1249,108207494967681380520902711),(1250,13208440772759499882534),(1251,4464575988282216226838),(1252,3514649),(1253,15503384722),(1254,986405428933083283),(1255,2916357),(1256,3416421),(1257,572023680512278584),(1258,122060489220291),(1259,18858582072),(1261,1720568580225490976),(1262,136901479809063),(1263,140754200232119),(1264,140754200355032),(1265,873799494055248023),(1266,113262516822174),(1267,1144051209248342203),(1268,127005875314838),(1269,69827109437502),(1270,1153061707843354831),(1271,1153061707843297487),(1272,210015244443710),(1273,8670974137770540777659),(1274,1720444883556876367),(1276,1148544913472184495),(1277,1261038683667202056),(1278,1612349146651091017),(1279,136904768684215),(1280,193529012420640),(1281,14497259673),(1282,495455339551440964),(1283,3383639),(1284,1724930340168548422),(1285,4685936913318104604734),(1286,210015244501047),(1287,210015244443703),(1288,140204444573918),(1289,1720444883825385559),(1290,210564866203708),(1291,101167350997015),(1292,186931338715141),(1293,140754200363161),(1294,140754200232089),(1295,8670956106328527184019),(1296,128651249950725),(1297,1720444882482847799),(1298,3473529),(1299,131400163336254),(1300,3481929),(1302,69827109306430),(1303,11806195463340117188633),(1304,544982289659494420),(1305,828762948092846230),(1306,2576175528249961468338355193298948),(1307,9372067505057135509588),(1308,84627500849882925092773908),(1309,17181909161),(1310,12101424440460393652249),(1311,12618036868861838114889),(1312,8120729636),(1313,195720318197833),(1314,14315015698961427202052),(1315,1261038683667218452),(1317,1441182670104338464),(1318,1040435979809480854),(1319,1441211808303480877),(1320,10330505474839224197142),(1321,122060220710935),(1322,9408794353975390855252),(1323,11585127268431583174682),(1324,12348530725),(1325,8191340770857909182626),(1326,1121523315103957145),(1327,12617964804669589348377),(1328,1121496923871953046),(1329,1441185969377484837),(1331,100616455241791),(1332,38387453335714659312222246),(1333,1040435979876753577),(1334,4464535452037144838166),(1335,1153061707843035311),(1336,846815672224806747541147992122),(1337,15385282685239023853623),(1338,140754602647727),(1339,1423205656064114732),(1340,139104932913336),(1341,195720251088973),(1342,4686036004055114301500),(1343,3088727),(1344,27716632626),(1345,1720571878760570927),(1346,127008492937362),(1347,1612345296145539113),(1348,1445712109194633257),(1349,3137847),(1350,14295400517),(1351,136901479940159),(1352,1612349146650828841),(1354,195720317820963),(1355,968380583385440407),(1356,140754200223897),(1357,9150544430646875717796),(1358,117110606168211),(1359,1603418369159520364),(1360,1540314091997552710),(1361,855785096552456355),(1362,572023680311025758),(1363,1747420847360221218),(1364,307032101584110996091390001156),(1365,4058747618660606165065),(1366,963857191877664917),(1367,633902378433350628878411292796),(1368,210015244632123),(1369,101167352037439),(1370,981901272838471763),(1371,120410080764051),(1372,140204712976606),(1373,1477227412391010374),(1374,140204444180655),(1376,188574767890526),(1377,9408767321931125080118),(1379,1540287703517159497),(1380,139104127262869),(1381,128656686538949),(1382,1540282755446251587),(1383,999917328065355935),(1385,122060489089183),(1386,15200369335909667225608),(1387,1148548761561784510),(1388,8560118005450527875111),(1389,16980476091),(1390,69827109437531),(1391,1720444883825385566),(1392,1720444883825385563),(1393,69827109437527),(1394,8191322755908301471890),(1395,855787295844130979),(1396,12617996332614753345561),(1397,11437233557518980358191),(1398,14631469181),(1399,1540300897656692806),(1400,4464503925738496786487),(1401,210015244181535),(1402,115463853326510728799469615),(1403,1058467972921122988),(1404,767592345487607844760214749240),(1405,819742003801809045),(1406,129207516225743),(1407,572023679236948024),(1408,127007485870226),(1409,139100503253161),(1410,9408807860376494784662),(1411,136354072600696),(1412,8707921659766834151599),(1413,11437260581316170539046),(1414,139652608213087),(1415,119861129764959),(1416,1540282755714834454),(1417,23623090193),(1418,616563659809352239834249511062),(1419,572008835225968690),(1420,28317832031714857941190544562782150670487830790150),(1421,195720250761257),(1422,1144016572148334655),(1423,104465954168855),(1424,14130485214428430385174),(1425,140204444541112),(1426,21103076649220553042591711637287256068),(1427,11437553315291949621270),(1428,176480139853883),(1429,792357795365323277934986199065),(1430,138553968984210),(1431,968378385838825625),(1432,14315083252955837759492),(1433,2089281327771039405301756061679620),(1434,229254281846834),(1435,14094276359194802118740),(1436,999917329071923353),(1437,569483248557709473859642834972),(1438,1153058409375523029),(1439,227056533954630),(1440,1121514519010205719),(1441,14351949740946371952644),(1442,1769961385753706500),(1443,1720444883825049647),(1444,15533275520426828275762),(1445,6198790603742216781847),(1446,3568288024780407063678496407207455066809221124),(1447,1540282755446382614),(1448,231452902449202),(1449,1071986469256175665),(1450,210473382429295761660389146628),(1451,51512250320768887432064321741725777961),(1452,2916429),(1453,963875333819523218),(1454,927837191354384408),(1455,1144031967324389459),(1456,7010600518157178593430),(1457,14499523693536048365572),(1458,1540300897388240918),(1459,1477227411921223688),(1460,9445881496906518421662),(1461,572013783364026447),(1462,31133049917338539434254361),(1463,9408961000906505437342),(1465,1540282755445907475),(1466,94902890714777103783714842),(1467,1121515618521759768),(1468,74961259701105538850275352),(1469,1585314902892421152),(1470,9150639029325103300719),(1472,846835010684043062270151082008),(1473,15384863813639971684378),(1474,1117005968963780728),(1475,37782141875681603420086297),(1476,1153058408100200601),(1477,118478235595455469220659206),(1478,1477228511835529224),(1479,11806479191216354689049),(1480,208915598368813),(1481,6369374840931900075437192479227932),(1482,1860043275650916393),(1483,195721458720809),(1484,193520355352608),(1485,14698496159),(1486,12101392913613734617113),(1487,140204444147887),(1488,1540282755446382662),(1489,2810185),(1490,14698537114),(1491,3121463),(1492,118211795427476),(1493,10256777031044749778965),(1494,14295793685),(1495,1540282755446284355),(1496,1663173),(1497,1612349146650714147),(1498,981901827359596693),(1499,1441185968840581145),(1500,1747465377849409540),(1501,11806488233050225582105),(1502,136904701575352),(1503,188022327492615),(1504,59379131383858),(1506,2072825),(1508,2810137),(1509,12654718653737749102600),(1510,1720444884026613839),(1511,113812272791734),(1512,8486506695384983183510),(1513,17114800297),(1514,7890624882220976496232911356428294),(1515,14462675234789779685392),(1516,15503343722),(1517,100065961246871),(1518,1148544913002586302),(1519,572023680311025726),(1520,1121518367436087494),(1521,188180185631299740482142339076),(1522,136901949841574),(1523,115465624470716807497236583),(1524,2089303612203088261587729672962052),(1525,8744810636617775857818),(1526,9371630605862884007959),(1527,20871528498),(1528,1053942376483864633),(1529,767598993546580010801077567526),(1530,112161730027669),(1531,188573156950054),(1532,3800421137436423536662),(1533,1720444883825385534),(1535,117110606332057),(1536,1720475121737195579),(1537,118488824206697214043758598),(1538,8633932013241286017178),(1539,136904701575337),(1540,1148544913002389679),(1541,1135007170179334207),(1542,544987785875390520),(1543,1040435979809579158),(1544,544985588529823794),(1545,11437553313642615029798),(1546,1148536114761744543),(1547,69521425950597087189459097),(1548,927841590474686518),(1549,14094366441082954178654),(1550,68727597793340),(1551,208915598770235),(1552,117658147291287),(1553,1441185969646010397),(1554,175926021652509),(1555,8633932013240480686234),(1556,14020660531782445146172),(1557,13909268417776233930777),(1559,103371791617164167521058838),(1560,1486237360290619461),(1562,117109331099801),(1563,544983389372465174),(1564,117572721930475793989894150),(1565,12617982821817683206169),(1567,986394981894971547),(1568,544968544220545055),(1570,1144045709810909342),(1571,1612349146651156559),(1572,1058450378587496602),(1573,207266465407038),(1574,69827109281854),(1575,25502392365),(1577,1153051261945897136),(1578,8486331036854419472534),(1579,139100973129898),(1580,9335110967618673533075),(1581,837769594638147638),(1582,136901748433065),(1583,106397868761486151220002848),(1584,1941701),(1585,1671365),(1586,210015244574799),(1587,69521056876091378421235864),(1588,572017632728506441),(1589,118209782268057),(1590,136347495604293),(1591,4685896380920652873750),(1593,8539350060382232735795873960894472),(1594,11437553315291949621286),(1595,103372529658065006959230998),(1596,9150409311109021220904),(1597,1035941175671111782),(1598,1135020367473262716),(1599,15238064573652946378846),(1600,842274297670394025),(1601,113261375897751),(1602,1441220604195168281),(1603,102265051635863),(1605,9371999949412451016790),(1606,70730646913600100204798038),(1607,229256563884091),(1608,572025879401316411),(1609,12618036868861838139465),(1611,15385584476995955048555),(1612,4685968442363786805298),(1613,4058770141606411051078),(1614,572025879535648827),(1615,140204444541150),(1616,140754602934479),(1619,59485042114989304906479123748639342596),(1620,1121509569195262110),(1621,14698406047),(1622,1148544913472209071),(1623,963877533245440151),(1624,7896134314482937823383),(1626,8121057348),(1627,1035949974784508119),(1628,2285845),(1629,7932928714643200041113),(1630,15638159557),(1631,131406539481295),(1632,76473229060259465408258235),(1633,130306423758996),(1634,1049465171914481850),(1635,878301993499820183),(1637,1139541563380678826),(1638,8781695141206715383966),(1639,115461787854213491823665214),(1640,140754602614959),(1641,207266465562683),(1642,1612347497383387183),(1643,14130777950603501297690),(1644,1396185707164540963),(1645,963862687354896441),(1646,103371644043211581803970618),(1647,1121523864993865881),(1648,116558635663509),(1649,139101912670395),(1651,136903627808837),(1652,2097405),(1653,103366442426531),(1654,136901479096359),(1655,1053925883809447993),(1656,100065759666233),(1657,1121523865061089449),(1658,1720444883556876335),(1659,1040432681274646678),(1660,175925887434769),(1661,71939794188730202393526444),(1663,104465886994601),(1665,10256777044239291965461),(1666,69823657405488098287272086),(1667,963883581633183830),(1668,8523364145386782736542),(1669,127006345191593),(1670,77077839584549566758051999),(1671,131407142961303),(1673,14094366441083222614110),(1674,1144027566728003710),(1675,1040449724174753967),(1677,115460902113240587350884446),(1678,122113313967531487679283232),(1680,1148540514955804839),(1681,2089213),(1682,127005808017462),(1683,981888635099136155),(1684,140202431144138),(1685,122060489056415),(1687,1612347497383321638),(1688,1612347497383321641),(1689,102815747006615),(1691,572015983460925502),(1692,138552223965370),(1693,1144050659156230239),(1694,139654889898110),(1695,122060489220295),(1696,139652204839037),(1697,76776087758510867172016166),(1698,1035945570563047519),(1699,1144052858179518559),(1701,136901815509156),(1702,136901815509155),(1703,1801489330850717719),(1704,9445804952206936875181),(1705,954876382378442836),(1706,963886880972759098),(1707,1053944575775580218),(1708,13209012797539590586406),(1709,175926021652497),(1710,139651869827258),(1711,138555109834872),(1712,113261375897672),(1714,14130777976444977340457),(1715,206720401080441),(1716,139648178307105),(1718,102265185853589),(1719,4686035996356653686809),(1720,193520355377183),(1721,138555109081173),(1723,11879686292),(1724,873803341943267476),(1726,1153061707239088287),(1727,9371950410921632088210),(1728,14899962053),(1730,103365435662484),(1731,7010600518156775817371),(1733,14130485216627722174506),(1734,9298212981914779746415),(1735,9150404808061968646292),(1737,1612349146651091011),(1738,116560447381558),(1740,3800421132487614603289),(1741,986391134409572499),(1743,100616321048724),(1744,138550679609398),(1745,1153061707239121071),(1746,7896044216645155479575),(1747,100616656683156),(1748,57732997076640522871013512),(1749,1135024768069632083),(1752,75263712913305982071062686),(1753,16711852185),(1754,15238064573655093862462),(1756,104465886896278),(1758,128657088553066),(1760,127005942415508),(1761,1053944575909773375),(1763,1135009369202589759),(1765,9297996782744386895935),(1766,138553900974165),(1768,1135009372893577279),(1769,103372455772009514413047890),(1773,837769594772381754),(1774,106663500767381),(1775,16980476108),(1776,1116992771199557683),(1777,954863182198333499),(1778,117661972275286),(1781,103366375317668),(1782,963872583362273338),(1783,963872583362273343),(1784,1035930177400258623),(1785,138552693702714),(1787,106663500800151),(1789,8634112156673470488639),(1792,138554170310762),(1795,792357796103193085969385381994),(1796,138552828133462),(1797,138553901875302),(1798,101166345396372),(1799,136901479956628),(1800,113811936993429),(1801,1053962722549907605),(1802,1891614110291845214),(1804,1040435979876753583),(1805,986407079945781434),(1806,1144050657008746559),(1807,70730646904592900950057044),(1808,4259929638372363518329334689455885696635027460),(1811,999919527357014175),(1815,8633923006041897058458),(1817,1148538315395580050),(1818,17115392654440582375701934513366106116),(1822,999919526887252140),(1824,1135024762163880007),(1825,14228103240),(1826,16913170504),(1827,21103746045493684438857653879073456132),(1828,14295793821),(1829,873798943896707223),(1830,8634112156673470488634),(1831,92369178271801),(1832,229260523446379),(1834,16980074652),(1836,21104029944759379477336912660824899588),(1837,2576175533388375817046445634142212),(1839,24025817095),(1840,27985420365),(1841,1697925783156621341),(1844,10330856755609555116052),(1845,13135522966450578235428),(1846,1058466322647072955),(1848,1747441190875791432),(1851,16980467916),(1855,11806488197316097679385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2454559 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ec58484190bc1 0x1fc1d283bd183e 0x2b5c2928cc504ea 0x64c2e283111c12) (w 0x75439c850b0056 0x64e2f78783132a 0x64c015850b1abd 0x31c2e4893c8327)) (q (w 0x64e0ea802b0326 0x28c2188c3b31461 0xe961d987370f92 0xe221dec2190ad5) (w 0x10665a68aa90512 0xd40188c371015 0x160e2778ba08a17 0xd401887af1015))) (q (q (w 0x38e07188588c5b 0x13cc5a781570a45 0x1e2c3a18781140e 0x1a9619381c082af) (w 0x10822c1c3d30b05 0x281c27981571926 0x34c45aa46e78f02 0x3094028871b0dce)) (q (w 0x1e2449582dd048a 0x274453d878d0cb6 0x15aa39cc5ef0f06 0x30c4388893f04d2) (w 0x29140c88715031e 0x249c719891d00a2 0x15f4299833109b6 0x20ec3e684b5086a)))) (q (q (q (w 0xac46288c9100e 0x1d7c5038269884e 0x398c3c1878113a2 0x223452a82d50bee) (w 0x18d41a3802b1192 0x22ea3b6c1d50b6e 0x10640d847738766 0x106633686ad052e)) (q (w 0x106457583350711 0x2d1432789010dd6 0x1dcc52085330482 0x1c4453d8427184a) (w 0x214c44c8c7d05aa 0x244c4e8845d068e 0x1e3432d8781140e 0x17bc3c18977134a))) (q (q (w 0xdcc17d819309ae 0x1db40ea85b70c6a 0x348c3b6850b1c02 0xac6918e090056) (w 0x9060158d230c8e 0x10d452a814704d1 0x274416a84b50cde 0x1e0450387830ebe)) (q (w 0x754446802b0bee 0x166c22442698056 0x75463e83730c6a 0x16044a843358326) (w 0x30941c48b4d0472 0xcd42de8635068e 0x29ec66a86710486 0x214c47685830e22))))) (q (q (q (q (w 0x373422e82fb03aa 0x196c3c4892b13a2 0x1e0c4bb89a50f1a 0x17cc3c08a070c5a) (w 0x9a46d084d705aa 0x348c70482411a46 0xac69186470056 0x10ac2de87bc8473)) (q (w 0x8e4157819303aa 0xac0fd88c88483 0x2ca121cd230482 0xa434280f5007e) (w 0xa740a2847b0cd2 0x1b4426a83b3048a 0x155c72288850e6e 0x1e0c3c489771452))) (q (q (w 0x1f94429845d0bde 0x9a647688ab103e 0x22144f485291c95 0xcd616f82dd10de) (w 0x18d41bb86111211 0x240422981568833 0x2edc14382890bc2 0x14cc23d857b0166)) (q (w 0x19a430a8685075e 0x22141228b45148a 0xa6c26a84d90832 0x214c22e874d053a) (w 0x23b4455881f0fca 0x1e043c48427068e 0x196c3c1897713a2 0x149c19a85f30f1a)))) (q (q (q (w 0x16dc31a837718fa 0xac134819303aa 0x90c69182410472 0x55c01581fa82af) (w 0x23520abcd230482 0xac691815703f6 0x24ac22441578482 0xddc31a859b0f12)) (q (w 0x348c11c815718fa 0x21ba0fdc1d50326 0xddc0fd84af01c6 0x348c11c819318fa) (w 0x8542d0856c81c7 0x191438a89011862 0x1b9a0fdc3af000e 0xebc0fd80070e36))) (q (q (w 0x2f8a0fdc7830ebe 0x7ec2998a410b02 0x207c3f288530e72 0x1b4414d829d13a2) (w 0x135426c845d0f06 0xd1c21388ed11ce 0x22ac07185bd0c6a 0x90c0ab88d50482)) (q (w 0x17bc0ea84b51a46 0x348c01584ba81c7 0x38e2f780e30482 0x357a0abc5b70c69) (w 0x38e0158d2301c6 0xac12d890b1aa5 0x354a0fdc1d50326 0x7ec2e18a55050a)))))) (q (q (q (q (q (w 0x7ee0c981d50056 0x754660858b0c2d 0x8e60ea80e30c6a 0x1d457b8c59143d) (w 0x42e085812f02d6 0x4fc2a0424198f6 0x442c187110dde 0x117460c800f0026)) (q (w 0x4fe6c98977134a 0x64c29282410216 0x4fc63d410b83aa 0x24ac503810b06e6) (w 0x17bc3c187890f02 0x166c0fd81930a4a 0x42e07182390b86 0xcf456184031c4d))) (q (q (w 0x4fe157836f0ce6 0xdcc33982851a0d 0x4fc485810b1a0e 0x42e071819303aa) (w 0x64c339802b0cfd 0x42c0ea80e3050a 0x42c0c9867e827f 0x242c09f83730056)) (q (w 0x38c0c9812701c6 0x38c0ea84aa8217 0x4fe29280e2824f 0x22346f1832d0ec1) (w 0x7ee464879b113e 0x240434f850916a9 0x356c61282b90392 0x1c4414a83490e3e)))) (q (q (q (w 0x269439d862d0b06 0x1b0c4898a070cb6 0x1e0c3c0878d12ee 0x1cea11cc45d0be6) (w 0x7ec6f9823905aa 0x12d409f8e091c16 0x49c08580e30abe 0x16c431a413f8056)) (q (w 0x7ec1bb867e83f7 0x38c09f802b024e 0x75457e81d50326 0x1494108412781c6) (w 0x38c085802b024e 0x42e0078ae481c7 0x49e4c48171097d 0x55a09fc1d50d99))) (q (q (w 0x38c0c9810b15a6 0x25b4705415783aa 0x2b5c0ab859b0782 0x64c0858ad3027e) (w 0x49c01581d501c6 0x38c0ea81930216 0xac2598cb68217 0x4fe0ea8d3e824f)) (q (w 0x55e25e84450b59 0x7ee65f8bcf15ad 0x149c29481d514b5 0x4fc08542118216) (w 0x4240d18e32827f 0x84447f80eb020a 0x126c4b4810b00fa 0x242c07181d5027e))))) (q (q (q (q (w 0x16f421541098216 0x42608581d50212 0x754071810b03f6 0x5b41ff8d28827f) (w 0x394093416d80fa 0x2bf40b68d3f12d2 0x754071810b027e 0x35cc0da81098212)) (q (w 0x42e084802b118e 0x1b32093cd0d1829 0x7540c98b8515a6 0x55c0fd413f8212) (w 0xac07181d5027e 0xac4638d730216 0x18ec31940e38212 0x102a084c0e303aa))) (q (q (w 0x1062085c00f0266 0xac2e080c70ab2 0x12f46b6810b1c1e 0x4ce01585c1097e) (w 0x42e25f810b0979 0xde431485290265 0x75429385c10212 0xac07180c70326)) (q (w 0x4c008810a8267 0x31c0c981d513da 0x42e071802b0b82 0x18a4099816d0505) (w 0x64c0ea81090216 0xac07185c1018e 0x42e31d80e28213 0x7540858ad30c65)))) (q (q (q (w 0x38c06385250212 0x85c185402b8056 0xdbc31940e3864e 0x42e169886c8213) (w 0x2032099c4671875 0x149c3b5413f9b16 0x23844f380bf0a52 0x3f45e487b482af)) (q (w 0x2fa207ec0ad02ae 0xa6414b848f0e22 0x3844e5416d8bd2 0x64e0d5853681c3) (w 0x68e144834b176d 0x6d60d981cf0411 0x2bb40eac4c711bd 0x117c22e88cc83f7))) (q (q (w 0x144c01585188413 0x17bc4b585428423 0x7560ea88c88473 0x11ea120c1790421) (w 0x131c46440a18142 0x75657681d48487 0x11cc2548bed146d 0x5e41cf8be084b7)) (q (w 0x2f444a1426980fa 0x9a457d42858946 0x5340b4818c84d3 0xe7c03e8afa829b) (w 0x156c4ba4169850a 0xcd623e8d78831b 0x21bc4428e7f1155 0xe7e2198b0a867b))))))) (q (q (q (q (q (q (w 0x1a421ffc2091569 0xd546a3800d1356 0xd54448400d9132 0x237c2be88da8817) (w 0x109e40288f48833 0x10d65858da50579 0x22aa224c8211131 0x10cc6ed42818502)) (q (w 0xecc3324433963a 0x225444588990892 0xa545e044ab911a 0x1d145af88ad084e) (w 0x154c2cd83c68977 0x1b743d284350376 0x10cc14a85eb0cfa 0xffc10488be886b))) (q (q (w 0xffe62d88988413 0xfc52f8ba307d9 0x226446488d50ee6 0x142645d886f110a) (w 0x19421ffc3ff0955 0xac10444ab974e 0x25545d0450b96be 0x1422289c4f113e2)) (q (w 0x29c2284c66709ae 0x27c43d2872b086a 0x14941ff84bb09e2 0x382421985090782) (w 0x12b40be8bbd059e 0x15cc455417d8aaa 0x265429283ff0ff2 0x10cc27889f10f46)))) (q (q (q (w 0xbd453c8d3d1c12 0x135c6d5417d82fa 0x33640aa830c87ff 0x196c2be858709ba) (w 0x324409f86d70d86 0x13c43d287a30f56 0x2cdc19682d108d6 0x142c2f483ff117e)) (q (w 0x82425a8d55025a 0x10cc47d8bc51b56 0x131c448412d82fa 0x227c26388a2827f) (w 0x170431e81d482fb 0x218a096c12d07ff 0x2d5221ac4d70cf2 0xcf45798329136a))) (q (q (w 0x68c40f87e510a6 0x232447a886f110a 0x1bd43d284351132 0x11dc2b9433d8866) (w 0xfc1f881030a36 0x1eb40c58e450ee6 0x221444c88c911ea 0x1554096852110de)) (q (w 0x26542928c2887e3 0xfc421a86f3065a 0x37cc19e86950e0e 0x15542e0812d0a42) (w 0x24b40ea412d83aa 0x4b219ec02b0c76 0x318a19ec33d178a 0xcf21f8c277083e))))) (q (q (q (q (w 0x35dc2214477890a 0x11dc63083f100c2 0xfc62aa86050542 0x226447a82d30019) (w 0xd5453e400d90de 0x2f643b5801b0afa 0x3429385291a4a 0x12a45e282a9015a)) (q (w 0x17fc3c783270946 0x3702006c33d07e2 0xfc42ff800d0546 0x1f7c1978790801b) (w 0xeec24280bf0eea 0x149429481b900c2 0xcf42518bc50a4e 0x34c4d58ad48373))) (q (q (w 0xd540c582d3007e 0x23d46a388d51176 0xcbe43788851132 0x28a1f8cae900e1) (w 0x2dc14c80d516e6 0x29143428649031e 0x33640418baf0cd2 0xfc442d87f310c2)) (q (w 0x1d0c32d80211626 0x1eac34a86d70e56 0x283c27887a50f52 0x1a6408140a386aa) (w 0x62c31087a50d2a 0x32c1ca8700816f 0x33641f78a3d07ae 0x1a5436b87070202)))) (q (q (q (w 0x396a1cac03f0316 0x1bd40418bb70512 0x2dc28d84f5072a 0x21ec5bb88b1007e) (w 0x28c41f880b0fa2 0x128c254847306aa 0x1ec469284db09ba 0x20e54e84a90a7a)) (q (w 0x1c8445680fd0555 0xfc08086911226 0x22f412d87b10316 0x226c4438a3710e2) (w 0xcbc25484730106 0x12a4251800d0372 0x2062006c33d178a 0x149c39380bf0a52))) (q (q (w 0x2de19e800d0107 0x238444880a31199 0x35fc1d08e128147 0x14a405f85270a4a) (w 0x11cc051848108fe 0x2dc5de82f5059e 0x3426e84db0996 0x1cac1f840a3867a)) (q (w 0xaf205bc7a50dae 0xe3c08086d703d2 0x27c437886910f4a 0x351c46a89ab01a6) (w 0x20c47a818b06aa 0x28c43788851132 0x345de82cf05ea 0x2f2a006c33d178a)))))) (q (q (q (q (q (w 0x62c099803f01a6 0x226446f88bb11aa 0x2ba2041c86f110a 0x291449e8bd509ca) (w 0x244c5038b8d189e 0x1a5c34889951452 0x62c06981010d26 0x219c43e88cd007e)) (q (w 0x203c3ea88911086 0x137426d84cb1166 0xbd459e80830056 0x2c8c31d85b7059e) (w 0xcf45e2800d0056 0x366c580400d8aaa 0xc9c6a684550422 0x62c1f8838b1656))) (q (q (w 0x1b5c1aa84e505a6 0x1eac32d87a50e56 0x149c4e687de8107 0x149443540a38a22) (w 0x28c42f832d0ca2 0x135c431804503a2 0x1e8c4ca808310de 0x14442aa82f314f2)) (q (w 0x13945068bd30fce 0x10cc5c388ac8107 0x232c02281d10146 0x235c43884d705a6) (w 0xbcc53c808311ea 0x20542aa800d17a6 0x283c54587208107 0x1bcc0f388cc8147)))) (q (q (q (w 0x28c46a8b2b0996 0x283a051c2d3052a 0x3f627880b7816e 0x219a051c0a31142) (w 0x132c14a87a303ce 0x2194437885f141e 0xcfc45640a38146 0x28c47a88d710e2)) (q (w 0x10cc1798a7917a6 0x28e041800d17a6 0x2de47a8d47016d 0x55c470844d0909) (w 0x55e05b84cb01fa 0x233471e89270035 0x1cca00dc8d50996 0x132c4338e3d124e))) (q (q (w 0x74400d815710de 0x55e1798c5d008a 0x55c0dcc5c103a9 0xbcc53c80830146) (w 0x20e2aa800d17a6 0x34940498bb1156d 0x324429284488127 0x132c44880931112)) (q (w 0x226c44c84f11b2a 0xbcc53c8083111e 0x1fe2041c00d17a6 0x1e8c4ca80938a4a) (w 0x170426b88cb166e 0x25d404184a903aa 0x2f4c1798a790aaa 0x351c2b940a3801a))))) (q (q (q (q (w 0x1cec05188f51b56 0x12a40ea85c11be6 0x15544ba8bd30106 0x20e00682f314f2) (w 0x1c9430f83291c8d 0xe3a051c6f50f4a 0x1b5c32d8bf315b2 0xa0a0abc7a50f56)) (q (w 0xa3c59683dd08da 0x29e42aa820b0aa6 0x28c29288ec83d3 0x7a40dd82b70dae) (w 0x187c57984e50b36 0x135426c8157141a 0x232447a82d30316 0x214c3f2881f10de))) (q (q (w 0x2f4c2198cdf008a 0x7542e08df3052a 0x25d404184a30e76 0x341798a790aaa) (w 0x1e7432d84348147 0x17046f980a30126 0x20c66f84a303aa 0x34179897514f2)) (q (w 0x111c120400d8aaa 0x33dc25f84c3092a 0x278c00b87d68107 0x24dc5f289a303b6) (w 0x12fa049c2e90fce 0x29e40ea85c10d7e 0xb22051c00d05d2 0x24c24a8507122e)))) (q (q (q (w 0x27fc35f80830146 0x7542e08b230aaa 0x24e00682e914f2 0x268c0ee8937097d) (w 0x7542e082e90592 0x55e0b9837e8147 0xb244d180a303ba 0xba44ff8e0f020a)) (q (w 0x272a051c1d50b82 0x28c67b80830152 0x15544ff81d50126 0x341748a791646) (w 0x333c4aa84908107 0x188440e409391aa 0xf040498811142a 0xc8c2a98b0d064e))) (q (q (w 0xdfc1168d0f1b36 0x14944e580c90152 0x13040e8834702ee 0x342c0eb8cf7043a) (w 0x27fc2518a791646 0x20c52e80450aaa 0xea049c00d05d2 0x3b416481db0a4e)) (q (w 0x15544ff84a314ba 0xba404180930f1e 0x132c466403b801a 0x23d2054c8d50147) (w 0x180c01d4105903a 0xba404180930f1e 0x2dc44c400d801a 0xac20c403b90de)))))))) (q (q (q (q (q (q (q (w 0x1841494083884e 0x141c24d409388b6 0x1204142816915f6 0x224205bc4a302be) (w 0x13c4273889b0056 0x210c015885683a3 0x17d449888f883d3 0xfdc2cf85668417)) (q (w 0x47e08f8a84843b 0x24e1f0809304a5 0x2fcc45582951131 0xee01d88d48483) (w 0x2fc29385290ee9 0x14b44a387748507 0x24ac1f342f58946 0xe5c29582f4865f))) (q (q (w 0xa0c24042f58076 0x31a141c18d05ea 0x301c14181d5025a 0x4b614181d5018e) (w 0x9da01cc0391a0d 0x131c3bc427780c2 0xa0e0098011001e 0x1bec17ac00d018d)) (q (w 0x4c008800f0506 0xdc0f1827a8507 0x7b46838ca91832 0x3c00880130506) (w 0x1c7213dcb6f18f6 0x44009827b17a6 0xdc08a427b801e 0xa0c25488191952)))) (q (q (q (w 0xde00780110026 0x12a401b855b05ed 0x3f460c40378506 0x45613d8d151952) (w 0x1f3c39587a50fd9 0xdc08a8b5c84f7 0x4c14181ed1a0e 0xde6b0800f0022)) (q (w 0x4563e784f91581 0x7b601b85ef1709 0xe2141c5930c2d 0x1dda01cc4e509e2) (w 0x256c506862114ce 0x4c008800f1906 0x3c01c878112de 0x3e0f680130022))) (q (q (w 0x484245839b07f9 0x2b6a008c46709f2 0x348c68a40138b16 0x132c63e4039801e) (w 0x345401588450072 0x186c16c400f801e 0x184a01cc5e91522 0x131c46541218682)) (q (w 0x12042118bf483db 0xba4153433d88fe 0x8860308220872b 0x120a1cbc07f0701) (w 0xddc00743a18776 0x2204176889487af 0x1874137862087e3 0x143c286800e87ef))))) (q (q (q (q (w 0x13e450487c287fb 0x1f0c4aa87ce886b 0x113622f85148887 0x2cba236c98b164d) (w 0x1c84434447785ce 0x3a256c8a51126 0x232a25dc5bb0b72 0x4942614509899e)) (q (w 0x146616a889a824b 0x1d403c8077001d 0x1de233843480eb 0x127203cc17b159d) (w 0xd8430f44358966 0x249c03a43618b52 0x5cc1c0405780ae 0x31221c0c323063a))) (q (q (w 0x17fc24e452186d6 0xa545f78b0a8ab3 0xe5e03e83968b27 0x16b62d985b5001d) (w 0x40408180970169 0x21c435282a6816b 0x23cc4e580df014a 0x27a4685800d068e)) (q (w 0x32463740a585ca 0x13ac39e40df89e2 0x16ee22782108b67 0x178205ec0bd00e9) (w 0x13e440645eb8526 0x2f945ad894e89f3 0x180e2be88808bff 0xa9a302cb1f0f69)))) (q (q (q (w 0x2ac03a461185e6 0x184e0688b328157 0x28fa2c9c3490b25 0x3a314c3cd17ee) (w 0x32822e1c5c30b8a 0xdcc00745c58a1a 0x7460e8888e8c5b 0x2f82323c4a30319)) (q (w 0x2b7c32684e50782 0x22541f889848ccb 0x20942a189f10192 0x1cac3cf896f0922) (w 0xfc627887990f26 0x205c333ca3513e1 0x24ac3d387dd1096 0x6ec47f85fe8cdf))) (q (q (w 0x225433785430bff 0x21ac1f880fd189e 0x363417a81e31b66 0x16a42d3859d178a) (w 0xac0068979079a 0xbde25482f687e3 0x224c24887b713e1 0x394407e87290f46)) (q (w 0x13c41798db310d2 0x2cec19886588cdf 0x27c426e83e306b2 0x1cfc3d1852309b6) (w 0x36cc4348e510316 0xbd433784f105e6 0x2f146c685a50b46 0xac4bc800d0b3a)))))) (q (q (q (q (q (w 0x191c46743e3801a 0x342ce82f507c6 0xf1423586aa87c7 0x25e433e89230576) (w 0x1e6436b872b02da 0x167c2d087e90a7a 0x5b616980d311de 0x3944279835302cd)) (q (w 0x35347178901022e 0xc9c19888ad123a 0x194460f84db09ba 0x12d40f480d302da) (w 0x109c47a88230fd2 0x23bc2cf85a1178a 0x34e179818b0056 0x39443a985ff1ab1))) (q (q (w 0xbcc26080d31136 0xfc447788f510e2 0x128c2548c8b008a 0x31c5e2855b031a) (w 0x383a069c53d0056 0x25e401f8103015a 0x23bc1748e510d26 0x221c16d8bc511ea)) (q (w 0x235a0b3c02b0316 0x2de4438d99016e 0x21c444d88e901a6 0xac45e80c71b66) (w 0x21c405b889a82db 0x22f447480c71b66 0x139464b40b78056 0x5b44fe895f0ea6)))) (q (q (q (w 0x2dc0c68a3704b6 0x11cc44d8bc511ea 0x22f447788e9018e 0x18044fe40b78056) (w 0x12a4304416d81a6 0xf160618d9e84b7 0x14521f8cb950f01 0x69c62a45ff88ce)) (q (w 0x2e6462f46018592 0x196623a85328ca3 0x1f1a337c45d011d 0x2a8c03a467388ba) (w 0x62c43746798f2e 0xff46be80368cff 0x1a9660588f48d33 0x1aae46f84e711a9))) (q (q (w 0x3b235fc37713c9 0x5407540ed802a 0x5600a813481d7 0x1d200bc0170269) (w 0x29c03a4095812a 0x4c60988074814f 0x1d205cc0b900e9 0x39c03a40bb8176)) (q (w 0x4ae095807481cf 0x309a03ac0bf00e9 0xabc1cf40bf8256 0xe7e07e881c826b) (w 0x31ba138c5b504e1 0x186443b45b589e2 0x7ee23981fa8dcf 0x3772118c60b0461))))) (q (q (q (q (w 0x187a375c5270a52 0x398471046ef86ae 0x396461c861e8df7 0x138627084df148a) (w 0x1c0621d82650ce1 0xeb43ca83330051 0x32d416e820b0762 0x25443a800d1152)) (q (w 0x20cc3ff85290a4e 0x227429288a70afa 0x1c766d980c68417 0x228c38fc4cb1155) (w 0x5f6063817c8e43 0xf0424d84e515bd 0x14cc502874712de 0x39342be815f0756))) (q (q (w 0x229445685cd114e 0x5f42518bc51156 0x126c2ad8cf28937 0x1fd224dc17d0946) (w 0x1b743d382bd1682 0x1fd2394c75b1256 0x127c27280c91642 0x1ca42a183c117c2)) (q (w 0x128c30482cf0866 0x19543bf88a68e53 0x714394807309ca 0x126c444864710ea) (w 0x128c5e288ad114a 0x5f65e2872102fa 0x313c24dc7a50ccd 0x3244ee46678f32)))) (q (q (q (w 0x1cac3cf84910a86 0x31a43ab85a90cce 0x1ffc44e84f1079a 0x229445687c51066) (w 0x5f44508bc51156 0x150c04f86128e43 0x1cac3cf848b0922 0x13c43908e148c27)) (q (w 0x1ca6456817d1142 0x1e7c2488baf194d 0xf343ab87290e56 0x222445287c51066) (w 0x228445684f10e42 0x1c7a0bec89d02fa 0x5f401588a3178a 0x124450b89c482fb))) (q (q (w 0x2b7c3d2872b0f3e 0x1c8627b8d708e3f 0x1d20bec00d02f9 0x5dc07647298a5a) (w 0x253c0bb8cae81db 0x2142399c2e9058a 0x169c4b344fd89fa 0x27d42d38c468e73)) (q (w 0x37dc0b880168e7f 0x1d340b880148e9b 0x1d862be886a8e9b 0x1dae44282db10dd) (w 0x1dac30182db0ec1 0x31c26784188ed7 0x36cc462476d88e6 0xb7419b800d0eda))))))) (q (q (q (q (q (q (w 0x1db6301876b0afa 0x36cc3b9c0c703a9 0xb7419b800d0eeb 0x1db63b5876d110a) (w 0x23423bbc57d116d 0xeac52047798afa 0x161c01e477f890a 0x1f743b3478f8afa)) (q (w 0x5844e3857d0b0e 0x18741fb86210f1e 0x1d9e2f9878112de 0x1d9c21683c90c4d) (w 0x28a42f6848709ba 0x2c4c3c0896f0f12 0x30a420b878b0e86 0x17cc3c189950c1a))) (q (q (w 0x1b42313c60b09e2 0x14a40734767852e 0x2a2c511479187b6 0x1e662be88e28f2f) (w 0x1e6e2838503001d 0xcda3cec4cb0831 0x27942a947ad801a 0x12fc20c47af8976)) (q (w 0xe24144878e8f6f 0x20341a784ff1cc6 0x1e044b7860b0502 0x105c306878d0cb6) (w 0x1e72140c783132a 0x1ef621384ff8056 0xd1c09887c30831 0x944123858d0646)))) (q (q (q (w 0x392c4f447c38526 0xb7c29487610a4e 0x1eda3e3c60b0eda 0x27a40648df70f9e) (w 0x182c0eb85530896 0x16e629385290b72 0x16e430187c30501 0x25bc03f85290a4e)) (q (w 0x1f1c2f98781140e 0x25bc4d6860b066e 0x1f1c21385f30f02 0xcda140c60b066e) (w 0x16dc213859b15c6 0x299a2dcc00d0c16 0x25bc4c4861f0aa2 0x17c456e87810832))) (q (q (w 0x3a42cd89e90eda 0xcdc25d85b90ef2 0x182c2db8427001a 0x39452887608aa3) (w 0x1e6c3ce45b98192 0x27242dc84a1181e 0x180c3b685f10f16 0x154a3cdc7770c16)) (q (w 0x1e6c3dbc55703ae 0x1e6e30587ad0aa2 0x1f0e294852701cd 0x17743e3c00d0c7d) (w 0x15244f28d210882 0x128403c860b03ba 0x15ec2a8879b0f86 0x143431084268f93))))) (q (q (q (q (w 0x1436272860b001e 0xdac213880d0415 0x1e044b7850d06ea 0x154c2aa83370be2) (w 0x1f0c25084e50f92 0x1db43cd834700f2 0x82e2a8860b0f6e 0x143630589b10f59)) (q (w 0x139424c82c9059e 0xdd421381dd068e 0x1e3a24cc20b0c16 0x26d4306841708ca) (w 0x1e34731896f0cb6 0x182c3b685f10f02 0x11942aa833688cb 0x18fa232c60b0aae))) (q (q (w 0x1e442ef82c90ab2 0x9d4213849908ca 0x182c12e81dd06ea 0x82c1a385510af6) (w 0x1064275850c8933 0xd1c16482cf097e 0x109c0b9817b01d2 0xf7424c800f06ee)) (q (w 0x24a286c20b0c16 0x154428681d70f8e 0xf7424c800f06ee 0xac2286c20b0c16) (w 0x17c4144878d0cb6 0xcdc301876d08ca 0x109c28685550aae 0xd1c24c800f06ee)))) (q (q (q (w 0xac610583dd0c16 0x82c4de87910599 0x2d4c1f743778562 0x1d821f7c03f03e6) (w 0x268451483ef08ee 0x182c19b85f10f12 0x6ec16382cf0af6 0x1ddc00680e9059a)) (q (w 0x180c2a583c10aa2 0xddc07482cd03ae 0x13fa105c20b0562 0x3414042b18c16) (w 0x1edc293845907be 0x1de42a8857b0aae 0xcda140c2b10416 0xa043b6800d0c4e))) (q (q (w 0x182c15884270eee 0x1b82105c20b0ef2 0x1e3c024857d102e 0x26d4310858509ee) (w 0x17cc3c0891315ea 0x355c14a835f0a7a 0xa06305820b0892 0x25bc3058a0f0f79)) (q (w 0x24a21bbc5f70f02 0x139469543df8b6e 0x109c2658a0d0832 0x17dc3c0896f07be) (w 0x82c22483770ef2 0xa043de43778c16 0x17dc3c0896f05aa 0xa06305820b0892)))))) (q (q (q (q (q (w 0x3c08983dd14a5 0x13943c7825d04da 0x398c30f89b50ef2 0x179c5078af3141a) (w 0xa041bb82b1084e 0x17dc3c0896f1226 0x82c22482d50b0a 0xa341c7420b8c16)) (q (w 0x182c10587ac8503 0x20a1bbc7990417 0x3d2041c4f109ce 0x180c3838613007e) (w 0x1d5c2d480d30936 0x205c425858718d2 0x36cc21387610e3e 0x82c510802b018e))) (q (q (w 0x20c1748377079a 0xfbe305879d0c16 0x28343018bd3084d 0x1cac49587a5150e) (w 0xf34041882d0e5a 0x182c1f7844906ee 0xac50784268107 0x34c4fe44598c16)) (q (w 0x1e943cf8a870c06 0x1124041841908b2 0xddc30583cd07de 0x2a1c4bd82bc8107) (w 0x128c301876d038a 0x20c3bc820b018e 0x11243cf86d706ee 0x182c01584270bce)))) (q (q (q (w 0x31c04187790c8e 0x62c51c40d38416 0x120c05681cd0ec2 0x6343b686030d2a) (w 0x31c25187a501a6 0x182c04187790416 0x7342dc8284839b 0x182c0c686030eda)) (q (w 0x1de410580c70946 0x1e9406986950106 0x15ec01689fe839b 0xfbe10580c70946) (w 0x212c2d48a4f0401 0x2fec30f86f5102e 0xfbc22485e701a6 0x16140168609059e))) (q (q (w 0xddc0e684a31442 0x31c305802b084e 0x15ec04187790416 0x1de410580c702be) (w 0x20e305879d0106 0x18ec55e85c50d31 0x7361738bfe81a7 0x8062a1826d0a7d)) (q (w 0x1ce42c284dd0f1d 0x25bc04687891256 0x182c15884270f02 0x1e044b7885506ee) (w 0x109c04183370bde 0x20e3bb82b10c16 0x224405b859d18d1 0x222c44988950996))))) (q (q (q (q (w 0x215404b8e348417 0x40c1e580af0c9a 0x1c143a987a30202 0x226c0c58e510d26) (w 0x223c25186070c76 0xfc3e0882f0416 0x3444988951116 0xac642e87b110e6)) (q (w 0x1824251820b111d 0x36cc158855b001a 0x339c299420b85e6 0x18b431942b193a2) (w 0x167455543778b7a 0x74015846b1136 0x7441d684dd1122 0x14cc17e84cb111e))) (q (q (w 0x1fec41789d10562 0x1994509888e85fb 0x22421e5c7a30ea6 0xf2c44d802b0996) (w 0x34449888b05fa 0x2254041820b10e6 0x2bc6768bfa8417 0xbf672887530f46)) (q (w 0x22121e5c1c50b25 0xfbe44c88e70df2 0xe8657d8cc70741 0x18bc318837107f9) (w 0x130c295813086e3 0x39b42968403084f 0x19c461c8bcc8893 0xbd4576445989fa)))) (q (q (q (w 0x128c0ea44658946 0x3c65589f28933 0x4c429084c3174a 0x15a24dc52d00ae) (w 0x11242968347131e 0x126e295849a89ff 0x14362428cc30775 0x236217ec2e905f9)) (q (w 0x23a429fc02b0996 0x15464b087468a97 0x27444bb80a10a6d 0x11642668b308143) (w 0x2d22acc7a50516 0x14a403a457d899a 0x37022dcc5270b27 0x179e294852700ea))) (q (q (w 0x96a301c075054d 0x2b4546425b85de 0x181e01581d485df 0x240a304cdb303a9) (w 0x232a313c0d1019a 0xdac007462d9b66 0x226a34cc31d06da 0x2db21c1c8d70706)) (q (w 0x226c46b83830bd2 0x2ee05d84808707 0x2f8424f81790741 0x1a6c4fd43a18946) (w 0xfb4393870d015a 0xf0445e88710756 0xb5c45e803f02be 0x1b8644388711136))))))))) (q (q (q (q (q (q (q (q (w 0x127c0bc8afb0e4d 0x1b8625186e117c2 0x1a4c72885cd11dd 0x23d40c582db0206) (w 0x21c401f82e9178a 0x2b43708887117a 0x1be600684a30906 0x1c160c582db0201)) (q (w 0x3241f6870d0d36 0x1be41d5800d050a 0x22f4438803f0782 0x126c70d46f9910e) (w 0xeac47a8bb11012 0x27445e2810502be 0x127c06487050d26 0xfc25186e10df2))) (q (q (w 0x41644388bd10e2 0x414349cbc51a79 0x18b42398692820b 0xfb2082c1050c5b) (w 0x1a44381810305de 0x27f42e6816685df 0xe0c47082ef1296 0x235c47483cd0996)) (q (w 0xb6c0c588bd007e 0x221c47a862d10e2 0x340828bc51a7a 0x16a41ab8754820b) (w 0x102405541678386 0x2a02092c14f024a 0x167c54842ef8536 0xfb609883228707)))) (q (q (q (w 0x6dc154852b00e9 0x31ac12c8b2e8c5b 0xe661cc86d084b3 0x240a370c02b101d) (w 0x26da37cc81b0fc2 0x22b457b84490fce 0x128c44d80b7067e 0x28dc43884cb11c2)) (q (w 0x11417984c108e6 0x4142ad86930952 0x28dc0b688ee816f 0x22f408282f308e6) (w 0x34e4631416d8d26 0x14ac03a8611090a 0x2dc0da816d0936 0x41417980450ab6))) (q (q (w 0x23a447a84cb11c2 0x345e286930952 0x352a05bc105031a 0x14d430781ab064e) (w 0xf52082c7470f26 0x2ecc0df85430872 0x23d46c6824e82db 0x17c44dd8cf8837f)) (q (w 0xf561558327049f 0x18462f8896303e9 0xf52349c103104d 0xc9c67c43d585ba) (w 0xd5422681e88e1b 0xb9c4178d5b0566 0x30c41d870d054a 0x196c0f98103104e))))) (q (q (q (q (w 0x1e2c3c689a11392 0x21404385ef0f12 0xb741ea80ad0112 0xf56006884e8567) (w 0x2f1442942b38566 0x1c364e888f9089b 0x253c41382d7105d 0x149c3c389e30172)) (q (w 0x2140f781bb0a52 0xacc0d581e30112 0x1c3435941ef859e 0x149401e81ef0d67) (w 0x1a402482b30356 0x12c026806500ce 0xf435981f483df 0x134033804900ca))) (q (q (w 0x6ac0f7804b00d2 0x184201ec5250566 0x213c15981ab05ba 0x31ac088403d807a) (w 0x32405680f9104e 0x20bc174894f0552 0x7cc0d581bb038a 0x224042808703ea)) (q (w 0x124026803d1676 0x194033804b00d2 0x1bd438386b50d2a 0x1fc13c869881f3) (w 0x81c5f2819f03be 0x18c422a85ba8223 0x215c069863b0c66 0x20cc088882f06aa)))) (q (q (q (w 0x356c193832d068e 0xf40f180f919f2 0x31c267884281f3 0xb6c4138db31076) (w 0x20ba07cc03d01f2 0x3e42264111838a 0x31c263884281f3 0xb9c34941ef9076)) (q (w 0x272415582a5015a 0x17c4127878b064e 0x213c16e8085010e 0xb740fa81ab01f2) (w 0x20e20fac0f9109e 0x3e442789a10f12 0x7cc0fa8110840f 0x22404282dd040e))) (q (q (w 0x124026803d1676 0x194033804b00d2 0x148a01ec0f9109e 0x44627880f98f0a) (w 0x139402b8157097d 0x1d0c4c685231086 0x17bc3c0878b12de 0x289449580af1096)) (q (w 0xd1c30c80870116 0x32ec0e981bb08ee 0x31ac0eb8b3b059e 0xb5441782df104e) (w 0x124026803d1056 0x194033804b00d2 0x12c088883e8097 0x3e2025c0870116)))))) (q (q (q (q (q (w 0x7a4043808b09ce 0x2ce40ea404d8096 0xdd435f8d21126a 0x13441f847718d6) (w 0x215c01582df104e 0x12e16a882f0096 0x136025895903fd 0x32402bc9d70201)) (q (w 0x214043804d13d2 0x209c025803d1056 0xecc4b285f4809b 0x19e02580850116) (w 0x7a2034c04b0be5 0x44627380f989e2 0x2d404b8cb901b9 0x1e2c4e481030202))) (q (q (w 0x13403384870bea 0x1940438049106e 0x209c157804b010a 0x20fc26380f88093) (w 0xd1c0e684771076 0x148c67c838f064e 0x1e2c3c687430cb6 0x1a404480870116)) (q (w 0x356a024c0490096 0x20bc1aa804b1372 0x1b3442940498092 0xd1c58984cb09ca) (w 0x1e343a1865b071e 0x12c04480870f16 0x1a402481e910ae 0x213a025c3d50093)))) (q (q (q (w 0x191c025804903de 0x124427803d1056 0x1d0438381fe807b 0xf441f81111626) (w 0x1984021403d8096 0x237200fc03d003e 0x1a641c04049978a 0xa9a025c07b00fa)) (q (w 0x13617289e90dd6 0x1962fa8a7f177d 0xcc018803517f1 0x1242033c80f08ce) (w 0x208c2788031006a 0x11240be40698056 0x208c0198031057e 0x126c0be40858056))) (q (q (w 0xd1c04287fb101a 0x1e944e2881713e2 0x1cc4395892b0dba 0xd427880690e5a) (w 0x1a601588230066 0x206c01980350471 0x19e0338069010b 0x207a034c79f0a85)) (q (w 0xac31b880f0996 0x325c2248816810f 0xd1c27284eb101e 0x2ac430f861d02fa) (w 0x15143a9892b0f4e 0x2f1440f8033006a 0xd1c07389a28113 0x13ac3f686210ff6))))) (q (q (q (q (w 0x14b429584ff101e 0x27fa045c0671016 0x203c23287fb00e6 0x203432082bf09ca) (w 0x1b743d3808b0ffe 0xcc018875b1256 0x208c033880b0a7a 0x205c2a18bc5103e)) (q (w 0xcc01a80890b3a 0x206a039c0871046 0x1cc04240878bde 0x2261758cba80e7) (w 0xbc018818b00ad 0x22e66883fc80af 0x2a64174899118cd 0xd54069882281bb))) (q (q (w 0xaec15e829502fa 0x1b74019803105ae 0x202c0428a990fe6 0x200a07cc07300ce) (w 0x26440d588071292 0x3e43fd82e901ba 0x19c405853d0fee 0x1d4c4e8875b00e6)) (q (w 0x201a06ec0851cbe 0xbcc401899116ce 0x1cc017803501ba 0x1c2c033880b010a) (w 0x204a033ce5f0eb2 0x208a039c067001a 0x12443da84f10dc2 0x2d9a042c031006a)))) (q (q (q (w 0x21a01ac02f006a 0xd4401408780e6 0x21c40387891452 0x1fcc16f8056806b) (w 0x15e02b87f2810f 0x17bc3c08a070109 0x1cc40d80e51016 0x27a4039881b010e)) (q (w 0xf12033c0671026 0x1e244d081f10356 0x206c019802f0be2 0x1fdc16e803500e6) (w 0x15c039881b00ce 0x206c03387f705ba 0x19440d402f80e6 0x17da032c46700e6))) (q (q (w 0xd5408986dd0f1a 0xbc3fd80330062 0x202a018c0731036 0x203c01a80650dda) (w 0xb5401888230056 0x1cc40d802f0ff6 0xbc3fd82d500ae 0x1f8a017c0731036)) (q (w 0x4ec0ae40318342 0x1b42019c30b0626 0xd9c21d8b19013e 0x241c3f8835f164e) (w 0xd601e802f052a 0x22a202bcd1b11d1 0xfc42fa40659bc2 0xb12033c3cd05aa))))))) (q (q (q (q (q (q (w 0x27f2039c2c901da 0x3f443040858f3e 0x27e04287a4810f 0x2cca06ec03d1209) (w 0xf452240ed807a 0x40601e891c81f3 0x142088c03d0cd1 0xf43364051807a)) (q (w 0x4ee01e864e8227 0x1b6017803d00d9 0x55e017803d0cd5 0x75e017803d0cf5) (w 0x7a601e802f0ce1 0x7be017803d0ce9 0x7ce017803d1201 0x19220fac02f1231))) (q (q (w 0xbc32241ff805e 0x8e6017864a840f 0x2e2a003c02f000d 0x2c62127c02f007a) (w 0x2c92159c02f007a 0x2d1215dc03d005e 0xbc5a142bf807a 0xd9e0178b6285af)) (q (w 0x2ee21c0c03d17d1 0xf45eb43d5807a 0xf4017801c87e3 0xf40178080803b) (w 0xbc01e80288103 0x10ee0178c028053 0x112601e802f08d1 0x2aa209ec02f0279)))) (q (q (q (w 0xbc08c444d807a 0xf461c4119807a 0xf408d4469805e 0xbc1ad411b805e) (w 0xbc72d435b807a 0xf472c44ff807a 0xbc0c14545805e 0x151e01785468307)) (q (w 0x1d92308c02f0c29 0xbc0c74615807a 0x10be01e842e831f 0x18de017803d16a9) (w 0xed2322c03d17c5 0x421dac02f007a 0x1412008c03d005e 0xf42704505807a))) (q (q (w 0xbc37d44e1805e 0xbc3334649807a 0xf4309464b807a 0xf401787008c27) (w 0xf401785588c9f 0xbc01e84588ab3 0xbc01e862688b3 0xf601e86f8805f)) (q (w 0x3e2313c1e901f1 0x21c458466183ea 0xa8c150820c810f 0x12b625688ce841b) (w 0x199e46c8a3f1165 0x3e2247c2b5091d 0x48e0c481850246 0x12e409e84cd0221))))) (q (q (q (q (w 0x139c01588dc8cd3 0xfb2335c8d31a76 0x19b629683390446 0xb2416381bb0ced) (w 0x5ac09280628ce3 0x4bc18f824b0806 0xc940d480be824b 0x5ae695817b025e)) (q (w 0x5ec0bc81251735 0x49609784bf02d6 0x5ae479835d11d1 0x2e6a125c36d1809) (w 0x1312204c1250812 0x1024602817b0752 0x1ec09781250032 0x52c18b85ca824b))) (q (q (w 0x16743ee417b82e6 0x3a204c7e90fb2 0x315c451424b8496 0xe3c11d844c8b97) (w 0x221c32088748ceb 0xf5e1ba83d68cef 0x21bc33f803f0af9 0x125e24b80aa8afb)) (q (w 0x139427584bd11b9 0x3c6d186328cf7 0x1d424046938422 0x1ad60d98da68d67) (w 0x17ae03f85bd0bd5 0x3e2190c3210a2d 0x110412945178e1e 0x24e31d893d0126)))) (q (q (q (w 0x34e40758afb021d 0xe84069849f00c2 0x39a414240eb8946 0x94e393815f015a) (w 0xa121d0c0e718a9 0xcfc458426984d2 0x40a142c88b10c2 0x62c16d87051a06)) (q (w 0x252c503848e867f 0x1abc0e5448f8bd2 0x1ec10846bf83de 0x5d458a46dd80fe) (w 0x113c5cf8b6902f2 0x822227c36f0c62 0x366431488670952 0x18ba104c8cd038a))) (q (q (w 0xdde0be8abd06ee 0x1a60dd80690c95 0xe7a370c5ed0091 0x224437088df17a6) (w 0x57c1348726873f 0x341cf88cd04d3 0x16a4034439f81e6 0x1d463487570e66)) (q (w 0x18ec0da80b7161a 0x237c1e687d50ab6 0xe7c32388cd0dc2 0x3cc02282f31166) (w 0x2a844a7406991b2 0x150c1f581bb0a36 0x1d3c4a58a070e16 0x12141d585370e8e)))))) (q (q (q (q (q (w 0xf340348da70356 0x22cc46c8647119a 0x1a651d800d073e 0x219c1cfc55b05ed) (w 0x17b402481d500d2 0x17b402481fa80d3 0xfae6d9886683f7 0x1d407e87271199)) (q (w 0x14ac2e6852d1122 0x340fd88c100d2 0x20d444846e1816e 0x1a443e859d05fa) (w 0x236c37083ea8dd7 0x237c00688d90dd6 0x7ec46085ed0092 0x13743134049816e))) (q (q (w 0x7ee27a84f709b6 0x52400a80170171 0x684191804b19c2 0x32121f5c2a7054a) (w 0x287443346e19512 0x23344488d990412 0xddc27283fd089e 0x1a443e82fb14ea)) (q (w 0x3446c80490c76 0x2a6446642099166 0x1b843b18867079a 0x12431d806910fa) (w 0x3446c8bc511be 0xdde104817d1166 0xba227cbc50c11 0x2e3407a8201035a)))) (q (q (q (w 0x1c1c3cf8c730e0a 0xfc0c582db0d2a 0xa2c3134609879a 0xe440d18b7b069a) (w 0x182437a87410716 0xb6c19684db09ba 0x1264466428b8316 0xba422788670516)) (q (w 0x5f41bb889113be 0x21f43ea88b30412 0x237c024863b00d2 0x1a600688d9178a) (w 0x82603485ef11b9 0xa2e198823d0f29 0x23044338b391121 0xdde27584e5161e))) (q (q (w 0x1b2a227c68d03dd 0x392c16444998226 0x33541c0460985d6 0xfb421e8d508dc3) (w 0x163c111852b0af2 0x49457b852d0b5a 0xdcc2de869287db 0xcfa21ec6330c5e)) (q (w 0x163e01f81a3089e 0x18be01584cb00d1 0xfb446882fd1919 0x15542ad88cf198a) (w 0x2dc2788b0d09ca 0xac03442fd8c5e 0x18be27884e7016e 0x18bc43d469391a2))))) (q (q (q (q (w 0x1be631788ce8dd7 0x2fea37dc2fd0ea1 0xd540068d451aca 0x28ec375802b016e) (w 0x1d22380c6fb03a2 0x1bac64f86f90956 0x1bec0e8832d1476 0x1c04586843d02fa)) (q (w 0x15ec647443d89ca 0x1d2414386d50bbe 0xbf42928d450efa 0x28440e8832d016e) (w 0xa1e272843d0d26 0xa1e1438a3b0dd5 0x166c48a81e70f45 0x1d440e88287052a))) (q (q (w 0x2dc17e82fb069e 0x1a4c2728a11161a 0xfb40be41e7887a 0x1a4c5088b0d03ce) (w 0x19b20f3c4e5087a 0x139457b80610a56 0x16743508bfa850f 0xa1c34982fd89ca)) (q (w 0xac05b81d106aa 0xfb60068d44850f 0xa1e01580b7050e 0x29840d389d50261) (w 0xbdc48f84bf1842 0x170409284e50ab6 0x4c42938c54887b 0x12ae27284bf1842)))) (q (q (q (w 0x10f425581a700e5 0xba42e0828704b6 0x36cc55644ab850e 0xb42aa84830c02) (w 0x12ac2fd85fd0ba6 0xa1c0f38125087a 0xbf405b402d8b82 0xac05b83ed0056)) (q (w 0x28545fd41e78d26 0xd1408742879a8a 0x36042608e4900ea 0x1140f3852d0a56) (w 0x5f41a784e505ee 0xac2ad80b7005a 0x79e17a82ed0c16 0xd3c196800d050d))) (q (q (w 0xac05b802d02fa 0x1a4c00685cc850f 0xc220f3c1e7050e 0x1b54361834f09ca) (w 0x1bac0068d450e92 0x74414a802b016e 0x79e016817d03ce 0x1a4c04183e31939)) (q (w 0x1394139802b016e 0x79c063802d02fa 0x139c051802d801a 0x1d32016c02d00d2) (w 0x18ec4cd40a38296 0x143c24987ae83cf 0x27840f3893d0b8a 0x79e31d85550b6e)))))))) (q (q (q (q (q (q (w 0xf2c46484790db1 0x19fc075803f0206 0x1d8c54c83c110de 0xdf416886db1392) (w 0x22641f0855b110a 0xf5c1a3817d04ea 0x18c41b8850f07fa 0x18ec45d893d0b8a)) (q (w 0x752075c1e711ce 0x9ce31d802b167a 0x5f4139855b07dd 0xff43198aaf06e6) (w 0x166c2de85bf001e 0x3ae31d81e701d6 0x7520f3c03f0e09 0x3240f3886f1712))) (q (q (w 0x1a6c44c82e9129e 0x18a439881bb038a 0x155444288e71ba6 0x119c355863b0ab6) (w 0x3ac46a802b00d2 0x1b7404942739176 0x286a143c5b7193e 0x166c4fe42f58c76)) (q (w 0xbd41ec8b9f0126 0x239c6e9872d1256 0x1a423386ab050e 0x22ec07588d50056) (w 0x77a049cbd304e6 0x25c21740eb833e 0xa1e6d9826884e7 0x39c217ac797164d)))) (q (q (q (w 0x371a17bc42d03d2 0x1e9c46f89f10936 0x41c314892b08ce 0x23d427884871a86) (w 0x3447388bb0126 0x2f941a380de820f 0x6ec08340df929e 0x23d42438e4101be)) (q (w 0x37e00688e70126 0x1e94083c69504a5 0x94c547862084a7 0xb6c33f800d11ea) (w 0x128c049818d110a 0x36cc43780df11aa 0x24c2e681be84a7 0x1a5c49583c1001a))) (q (q (w 0x2f844a180c90e0a 0x22ec01f825309ca 0x6344428db310de 0x94e06f88d50946) (w 0x23d42a085cd1b19 0x24c0c6800d11ce 0xba434e42fd8946 0x1ae408181f1015a)) (q (w 0xbf43ac875b1392 0x22ec129803f0376 0x19fc0c6888505b6 0x21bc06f88d50946) (w 0x24c01d40df9b66 0x4b201dc0df1b66 0x36cc251809301be 0x90c024403b8076))))) (q (q (q (q (w 0xee049803b018e 0xea024c4b503a9 0x1f0c250403b801a 0x37e1eb809387ba) (w 0x1724093c127001d 0x37c31a412d8b8e 0x30241fe40df825a 0x7c604b82b8825b)) (q (w 0x14a429380b91b81 0xae60ff871284a7 0xbf627e84fb03d1 0x6060c083590ded) (w 0xc263a987a30cc9 0xdc65278a6312a1 0x28321b9c06d0d95 0xb541aa897f181a))) (q (q (w 0x147c282838a8797 0x7144c343d988ae 0x122406d43e185ba 0x7bc14c868d056a) (w 0x2341f082d90072 0x26d450687891256 0xe63c0896f06aa 0xad60e48351056d)) (q (w 0x266c3db844b07ad 0x24d21f0cab90b6e 0x31c09f43e398a6 0x2f1444c413f911a) (w 0xfbe44684d707db 0x132c44c442d9b66 0x4fc2168268887b 0x161c068862688af)))) (q (q (q (w 0x1d2c39585350922 0x7842d481ab0c96 0x82c296875718d2 0xac44d855b05e6) (w 0x132c26d84dd00d2 0x74409f87c11132 0xf34216804510ba 0x115c44788931116)) (q (w 0xeb4299413f978a 0x4fe006813e83c3 0x5640b08bad01f5 0x1e941ea89f103d2) (w 0x3d45ce86130756 0x1d1c3488703172e 0x31a422487570b52 0x3d601f83cd0c5e))) (q (q (w 0x1f0407a8269111d 0x4fc439842d10ba 0x222c1f7800d1126 0x2f1421e40f587da) (w 0x3d444d802b1122 0x404345833e81eb 0x150c10086be81f7 0x82e0368368827f)) (q (w 0x51623d81450165 0x9a6474802b11b1 0xf5a1b4c18b10cd 0xc721eac6cd126a) (w 0xa5c15b43ed8146 0x2d6427f4297952a 0xd4e1a981f287df 0x1dfa216c73f0c91)))))) (q (q (q (q (w 0x219c0618c350356 0x2bb403488dd05be 0x10f416e887c887b 0x1aca21ec06911ba) (w 0x17c446e4449933a 0x1614080445780d2 0x115e21e845688f3 0x2c9c06780cb01b9)) (q (w 0x1a6405183248197 0x26540418c1e8147 0x21f2067c5f10f06 0x6ec07682cb05ca) (w 0x27d423580c90a86 0x236433389c7079a 0x1a446e8baf0faa 0xcec02640dd9166))) (q (q (w 0x11ae01f80b481db 0x120e0b08165169d 0x52244c6391335 0x26cc46640158296) (w 0x124e21e806911ba 0xfea255c47f03a9 0x291c43342b98572 0x2382260c0ad0186)) (q (w 0xdbc6dc44fb9a46 0x13040f180c905f2 0x228c24286450186 0x307c30783ab047e) (w 0x39444e4853311f2 0x1e2c26e89d1132a 0x1f5422b84db0f06 0x237c21e806911c2)))) (q (q (q (w 0x14b420c88db0322 0x30d41b4450f89f6 0x14dc30681ab04c6 0x27440f1843d0a66) (w 0x115c3c6865b0f06 0x137426d81010d8e 0xfa450043698faa 0xe9c0c581030942)) (q (w 0x130403a88670192 0x12142ea80ad0186 0xda21f4c0690756 0x1e0c4e885330b0e) (w 0xa2c00f436988ae 0x30c433818b0206 0xeac1f48485015a 0x10f426e84db06d2))) (q (q (w 0x1d0c4e481e30a1e 0x115c3c6865b0f16 0x13ec46f806911ba 0x40e0618d84803f) (w 0x1a1405a803f1165 0xa2c26e84db0222 0x11cc3ea88670316 0x1e3432d878b1392)) (w 0x10f400f887d0be2 0x1a446e84fb11be 0x6d3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,777511577262185825676904652828),(3,1842008533760098308),(4,16980213949),(5,968378385838825631),(6,2040039),(7,13825851550),(8,31608786783903552322944493797692688067226759446546),(9,16980467899),(10,981888633555632283),(11,981891931754954907),(13,76170517953963501185941590),(14,107598382784731776127565842),(15,981901828097556570),(16,153941828894725),(19,229253879095315),(20,2804202359321729925138),(21,2089179),(22,136903559979103),(23,215425143324316055107249823748),(24,1139513521538924692),(25,777511577262194832877031866391),(26,8458710684609197477786517288443928),(27,136903023509662),(28,933445177480525458588888711192),(29,16913473660),(30,614054530138126393590352691218),(32,145138219417609),(33,145140367032329),(34,1245321),(35,1376393),(36,16913170523),(37,1144017671995867295),(38,127006210973865),(40,1842014031989407748),(41,102816686645417),(42,16980074605),(43,115461787755116711727906910),(44,1441184869865873447),(45,69520245214843587771252886),(49,13691617436),(50,1116994974384062515),(51,4464575984432985858089),(52,16711893082),(54,222656339492894),(55,17114833005),(56,11437553330685045260313),(57,7896035226495579611288),(58,117111008805013),(59,572007186294161470),(60,118210789105823),(64,32705069070835729072779648942522450199650622390276),(65,15704498285),(66,1896075923175432265),(67,963853891664412727),(68,968374536541331609),(69,1153061707306426551),(70,210015244574767),(71,1860056470931521615),(72,1540292101295194191),(73,1040453574143369399),(74,13020446739),(79,1724939137335353417),(80,1878102205388177476),(81,65894058083342404176658583),(82,1144041311227420798),(83,106663500800149),(84,138553096585302),(85,873787398487720084),(87,1612358492768493606),(88,833266547921559714),(89,1243008891927830546),(90,693329840980671586912967008264),(91,17047691390),(92,106663500783765),(93,972894630520832153),(94,106663500816533),(95,8633950029289935356063),(96,139100771778713),(99,136904634491092),(101,3456788386330035060783271328283228950782746628),(103,1053911040402087992),(105,140204444410043),(108,10256632915856673923090),(109,10256777031044749778962),(110,4259929674097942117726283050286773589777244190),(111,1148544913472413879),(112,127008022667415),(113,94907650190927501373882403),(115,968380584794800279),(117,1035923583082487973),(118,1139537711868600489),(119,963870386419859607),(120,117659959255191),(122,16711598134),(124,1747438439814627332),(125,381130541694002607626079833437507380379652),(126,69824827285529),(127,4464440851152175808532),(128,1769956437951479812),(129,117110606209177),(130,1855619947016724588),(131,1042420777197031867059213172761),(132,1153061707239088311),(133,1116976278525124663),(135,1121499672852316308),(136,1783467236833591300),(137,1823999633479925764),(138,572017631923200022),(140,980472087971674499862600310788),(141,225328059175747842285173432324),(143,1040453574143295641),(144,140754468831405),(145,27203635044604887640981508),(146,14698373279),(147,77077839584549568301686958),(149,873801142920011931),(150,1148544913539522743),(152,986394983572717723),(153,1540281106178695193),(154,11438125272444625674278),(157,1805985234970443780),(158,1787979085415464964),(159,886396200846194710691126198302),(160,122113313967531487679283229),(162,841882647060106913235037519890),(166,12684894363),(168,7047502999208993161364),(170,3568263526443546791099684667418792828747341842),(171,220457316237342),(172,210015244001311),(174,1270064574820999191),(175,136903627808964),(179,69825900961833),(180,5050889508714959224075677533929621),(181,76775940166486703441641510),(182,886463599383047497444481114147),(183,103366643802266),(189,105016045363355),(190,16711630906),(192,38387342839900000867311641),(193,58487938554180660040417698920708382724),(198,16711876777),(199,1751948089373245444),(201,23892107332),(206,15384809760547429187619),(208,11476992165),(209,1441184319506030617),(215,8634112158326697738395),(216,1315075283132653602),(218,8560118013149324796040),(220,138555176943803),(223,108208232936534519982293062),(224,66524614721561),(225,1612358492499599401),(229,10846928735012546469922),(230,117110606323865),(232,117659958763574),(234,16913219796),(235,224855362748446),(236,1148518522038804630),(239,1035923583082487970),(240,195720318099523),(242,4686036004053235204121),(243,1261048030589820950),(244,213860246470686),(246,139652204839003),(247,217708537167902),(248,93694038668630720082255891),(249,215509513912350),(250,1751936541212688388),(253,4686035996905537110020),(254,1878061525001658410),(255,1787965338231652356),(256,196819494158383),(257,1035927978377003071),(259,1769950939722170372),(260,25234718810),(261,38084041293694983679098910),(262,8560140527299170836616),(264,122609909481630),(269,1342130966160039973),(270,13355929156956256428111),(271,130857655902378),(272,16979959956),(276,9371999958215322099796),(277,103371644043164846922571798),(280,1711484419116605548),(283,114859537981652103437107245),(284,1805979736741134340),(286,1441211807900737568),(288,93701049016916505224740902),(289,138552693194843),(290,1914088669464338473),(292,918837139931873428),(293,70729761348287922366070938),(294,1067481766225600674),(295,1765463286570541102),(297,127005942415513),(299,96720928442545886531616816),(300,69521167556555820678529177),(301,1121523864859762841),(305,96725281459813916304801824),(307,1342104577746755623),(308,126452293746778),(312,8707921676259911286959),(313,23576045938027306682605589),(315,9445795942808659009704),(317,572007186294038550),(320,792373505792582579763554877472),(321,139103993036956),(322,7896026202251142430779),(323,1121522765482598582),(325,11806479223651746291744),(326,1369121227842879528),(329,97318457409704),(331,107605835413450544845873187),(335,38387342839918694645800982),(344,1878137948241305708),(345,421968579764885573702909716409178833223698),(346,11437445227251558137903),(348,222852783929093840212819329028),(349,314460346836157933512206548996),(351,216059739471876),(363,1751946989861617668),(364,4464575970687882510377),(375,227054654545955),(378,4685864840329158909974),(379,115457101611025164501631006),(382,14353287334229588009006),(383,195720251023433),(388,125737472686861167922864231),(392,544982289659535380),(400,76775017775283808136290474),(407,233659576410150),(410,65592084914384825035800735),(411,1135043461243666541),(412,13691756731),(414,1067471873238204571),(415,693330445517359368271074369544),(425,1765453939111026734),(429,1765453939111059511),(430,544996034964029478),(432,1720444883556589615),(433,210015244214303),(435,1769961388371099652),(436,981901826956705882),(440,1441218405373247533),(441,167680758104094),(443,8043352425522480463896),(445,139650796044470),(446,93701049016916508178088039),(448,255041944849009797557095907332),(449,13208350698566318481449),(451,16980475965),(458,136901815623828),(459,139651869827254),(460,229252805451826),(462,15532527845919515246659),(463,136903493230745),(464,69521167601592367714730146),(466,9334894740953509806153),(474,25692219515670119061798916),(475,11953868503918762827842),(477,13691822274),(478,7342970121430263846237767754678306),(479,1053942376886517823),(482,117110270623897),(483,1720477324451766382),(485,69827109027895),(490,140204712902839),(491,140201558532279),(492,7971779284575226037171450659930116),(495,1148544913002422431),(496,9445881522747994464425),(497,9445881522748330205360),(498,25703579684),(499,196825936879654),(501,76774833280811577604767912),(502,8043636202882311872663),(503,107599083981698902085959684),(504,1765463285496799278),(507,210015244501039),(510,140202699579566),(511,16711844027),(516,1144042963648503813),(517,981884782848458815),(519,1486240109874995269),(520,896368328881499156793367478314),(521,12617996332616565383199),(524,1135035763588440154),(526,129205167038633),(528,1513254010252525640),(531,1058466322512830626),(533,1148548761762881719),(534,69293758047160790948467845551450456068),(535,23576045938027306682605586),(537,139650460467263),(538,9150584977888942162070),(541,14463967798669093511201),(542,119855156772921),(545,572007186294095894),(548,118761551667362),(550,37479504587904174327562244),(551,153387106943006),(554,122608164495519),(556,14353287334229856444462),(557,14027440332),(562,136903762043005),(564,1751970081485447198),(565,5679758057314288937383070208851993),(566,767588114283866921491436601399),(568,14757800630218742456355),(571,118210252169369),(572,14499703851815465615364),(577,1540278907021287455),(580,140204712976574),(583,15237474523479162675251),(585,8043744256284999499838),(587,65592158710368317182525588),(588,1373639670742876164),(589,129207314636983),(595,1400721750908461150),(597,138553096601796),(598,93700237486280254487199846),(599,25233924121),(605,16040911006),(624,7748194943147796437575462155436036),(636,1720444882751512635),(637,139102851678298),(638,210015244476447),(639,38388006886666652814245892),(642,1769956439092584452),(644,1144030862041391195),(645,117661972283475),(646,130306423668884),(648,139652943790294),(649,572004987136688190),(650,8120844338),(651,1490733261054509060),(652,1144014369366941753),(656,1058448729051619482),(664,8388976681),(669,23891640325),(671,140203168604262),(674,314474552046647362073315868676),(675,3136320315491635994658),(677,126452293935206),(679,12617996332616766644249),(680,2924859),(684,1039908020342505281672618254340),(695,1765455589385273416),(697,572008835225968695),(698,1076489516310028442),(702,46528578421490386968849675039411732521),(705,1540287703248707663),(708,69827109249083),(710,855786745417285800),(711,53174799119034920887929257022305058841),(713,127007888785557),(726,16040943774),(729,4685954936513311146016),(730,572004986129989654),(732,15503892629),(733,131406606549150),(737,140203773485214),(741,9335034390480813768762),(742,1121525515268055208),(744,1135015421013369018),(746,136353804886212),(748,126458065297510),(755,127007888703656),(757,77077728908584877448069288),(763,25233924151),(767,66526561099826),(768,1035929081647267990),(769,959373385875783842),(770,12618428731513885122647),(771,17114824916),(772,7158160952250988773529),(776,124835942824942064489480196),(778,37480722275684917994291204),(786,4686036004055584063548),(787,23576857594774246886965252),(790,8670929082530800148642),(795,3136297798593279148036),(798,16980582587),(800,210015244476475),(801,1396148323836420118),(802,22971214066320769101824004),(803,136903627808937),(806,1612358492768493638),(807,1751961284318208030),(808,12988021089048602411040),(809,17114833132),(810,572015983461122086),(811,1441185969646010393),(812,195720318197843),(813,3547457),(814,69827109306423),(816,22972025741072761161400324),(817,3350793),(820,7017946483096730252800011519868932),(821,136353804124255),(823,1860056470931546191),(824,55617339886213690209132638),(825,4464535452037144952888),(826,53171635038373114295630696966674153476),(827,14094456488885305958440),(828,7932973754488771240105),(829,1117003766786097247),(830,28253503538),(831,138548666662945),(833,3219733),(834,3252501),(836,3186967),(844,927844889882189994),(847,3219739),(850,1144052856032034879),(851,4685896366076507537434),(852,752167665607172152),(853,1135026967227105375),(855,3252519),(857,118761551577250),(858,100616656674964),(859,1677910021),(861,3186987),(862,3219755),(865,3416379),(871,3416411),(872,27985068082),(873,1053944575775555645),(875,3449143),(878,14967029935),(880,59485123284244520890231058257175265284),(881,3219787),(883,8634112154477198827592),(886,14430150809),(887,210015244632111),(891,38387342839901100647579680),(894,3252549),(895,3187015),(900,1914069978505052168),(901,3514697),(903,3187019),(904,1540278906819895327),(910,136904634491033),(912,193522569969695),(913,3449173),(914,11806488197316097802265),(915,136903627808916),(916,129206912041109),(917,3449175),(919,38387342839918694645801010),(923,66526158331940),(925,138552693669942),(926,4685954936513512472608),(927,1720571878760570959),(929,3514721),(930,139652204838981),(932,1396172513293557801),(933,3449189),(934,119857237680279),(942,17114833131),(943,3416427),(947,229253677768739),(949,9298212947831596884025),(950,1135035760232996921),(952,14094276344897459699798),(953,138555177091284),(954,138555177091225),(957,195720317870121),(963,101166345371796),(970,563016481123041336),(975,3449191),(976,1121499123834806441),(983,8560329694978141315230),(984,100066833662009),(985,15436701895),(986,188022595969046),(987,1071983718196240553),(989,15906414786),(991,12617973923),(993,127008022913175),(997,93700901641122298884218921),(999,1540300897656692758),(1005,16980484252),(1013,15906726044),(1014,210015244476471),(1015,108208232837426736717086790),(1016,1720444882952609847),(1018,1720477324451766366),(1022,4686036004056456814651),(1024,8634112146777865838632),(1030,210015244501051),(1044,128654538793125),(1046,188022595969094),(1048,572017632728301606),(1050,572017632728244265),(1052,25233924137),(1054,94569275646117),(1056,15436726471),(1060,1711563583819587691),(1062,210015244632155),(1066,25636626463),(1147,100066833408057),(1148,195721459228708),(1150,66525956866098),(1158,3137657),(1159,2809977),(1160,23892107372),(1161,3383607),(1165,71939609518613187676946601),(1167,9187406393047214530718),(1168,93695551328666912121307177),(1172,1148548761293119647),(1173,3481959),(1179,1144036913717919918),(1180,128657827389637),(1181,1369127825113989160),(1184,1342104578082299938),(1186,12988048106798344429600),(1188,195718774595620),(1190,1477224113386323976),(1192,8121057316),(1193,4685954936513512489010),(1195,13209409044479287640143),(1198,27649843256),(1203,1612349146651025481),(1206,66527836299334),(1207,3383679),(1208,3137913),(1209,69827109437495),(1211,3416405),(1214,100616656699542),(1215,25703686200),(1217,27918278712),(1222,210015244476478),(1224,1153058408234655928),(1225,1121523864994226360),(1226,3416445),(1228,1040453574143271062),(1229,140754603008190),(1231,1121523313560445097),(1232,3481897),(1236,139100973129882),(1238,210015244443679),(1239,122608030015637),(1240,572023679438274616),(1242,210015244378174),(1243,1144036913717887150),(1247,3186971),(1248,3449209),(1249,108207494967681380520902711),(1251,4464575988282216226838),(1252,3514649),(1255,2916357),(1256,3416421),(1257,572023680512278584),(1261,1720568580225490976),(1266,113262516822174),(1268,127005875314838),(1269,69827109437502),(1270,1153061707843354831),(1271,1153061707843297487),(1272,210015244443710),(1276,1148544913472184495),(1281,14497259673),(1283,3383639),(1285,4685936913318104604734),(1286,210015244501047),(1287,210015244443703),(1289,1720444883825385559),(1292,186931338715141),(1299,131400163336254),(1300,3481929),(1302,69827109306430),(1303,11806195463340117188633),(1305,828762948092846230),(1308,84627500849882925092773908),(1311,12618036868861838114889),(1312,8120729636),(1313,195720318197833),(1317,1441182670104338464),(1318,1040435979809480854),(1319,1441211808303480877),(1323,11585127268431583174682),(1324,12348530725),(1329,1441185969377484837),(1332,38387453335714659312222246),(1333,1040435979876753577),(1334,4464535452037144838166),(1335,1153061707843035311),(1337,15385282685239023853623),(1339,1423205656064114732),(1341,195720251088973),(1344,27716632626),(1345,1720571878760570927),(1350,14295400517),(1352,1612349146650828841),(1355,968380583385440407),(1357,9150544430646875717796),(1359,1603418369159520364),(1361,855785096552456355),(1362,572023680311025758),(1363,1747420847360221218),(1368,210015244632123),(1369,101167352037439),(1373,1477227412391010374),(1379,1540287703517159497),(1380,139104127262869),(1381,128656686538949),(1382,1540282755446251587),(1389,16980476091),(1390,69827109437531),(1391,1720444883825385566),(1392,1720444883825385563),(1395,855787295844130979),(1398,14631469181),(1399,1540300897656692806),(1400,4464503925738496786487),(1401,210015244181535),(1402,115463853326510728799469615),(1403,1058467972921122988),(1404,767592345487607844760214749240),(1407,572023679236948024),(1409,139100503253161),(1410,9408807860376494784662),(1411,136354072600696),(1412,8707921659766834151599),(1414,139652608213087),(1416,1540282755714834454),(1419,572008835225968690),(1421,195720250761257),(1427,11437553315291949621270),(1428,176480139853883),(1431,968378385838825625),(1434,229254281846834),(1436,999917329071923353),(1439,227056533954630),(1443,1720444883825049647),(1444,15533275520426828275762),(1445,6198790603742216781847),(1448,231452902449202),(1451,51512250320768887432064321741725777961),(1452,2916429),(1456,7010600518157178593430),(1458,1540300897388240918),(1461,572013783364026447),(1466,94902890714777103783714842),(1468,74961259701105538850275352),(1470,9150639029325103300719),(1472,846835010684043062270151082008),(1473,15384863813639971684378),(1479,11806479191216354689049),(1480,208915598368813),(1481,6369374840931900075437192479227932),(1483,195721458720809),(1484,193520355352608),(1486,12101392913613734617113),(1488,1540282755446382662),(1490,14698537114),(1492,118211795427476),(1493,10256777031044749778965),(1495,1540282755446284355),(1496,1663173),(1498,981901827359596693),(1501,11806488233050225582105),(1506,2072825),(1513,17114800297),(1517,100065961246871),(1518,1148544913002586302),(1519,572023680311025726),(1520,1121518367436087494),(1523,115465624470716807497236583),(1525,8744810636617775857818),(1528,1053942376483864633),(1533,1720444883825385534),(1535,117110606332057),(1536,1720475121737195579),(1538,8633932013241286017178),(1542,544987785875390520),(1544,544985588529823794),(1545,11437553313642615029798),(1547,69521425950597087189459097),(1549,14094366441082954178654),(1550,68727597793340),(1551,208915598770235),(1552,117658147291287),(1553,1441185969646010397),(1554,175926021652509),(1556,14020660531782445146172),(1557,13909268417776233930777),(1559,103371791617164167521058838),(1560,1486237360290619461),(1562,117109331099801),(1567,986394981894971547),(1568,544968544220545055),(1570,1144045709810909342),(1573,207266465407038),(1574,69827109281854),(1575,25502392365),(1579,139100973129898),(1584,1941701),(1585,1671365),(1586,210015244574799),(1588,572017632728506441),(1589,118209782268057),(1590,136347495604293),(1594,11437553315291949621286),(1595,103372529658065006959230998),(1596,9150409311109021220904),(1599,15238064573652946378846),(1600,842274297670394025),(1602,1441220604195168281),(1603,102265051635863),(1606,70730646913600100204798038),(1608,572025879401316411),(1609,12618036868861838139465),(1612,4685968442363786805298),(1613,4058770141606411051078),(1614,572025879535648827),(1622,1148544913472209071),(1623,963877533245440151),(1624,7896134314482937823383),(1626,8121057348),(1630,15638159557),(1633,130306423758996),(1637,1139541563380678826),(1638,8781695141206715383966),(1641,207266465562683),(1642,1612347497383387183),(1643,14130777950603501297690),(1644,1396185707164540963),(1645,963862687354896441),(1646,103371644043211581803970618),(1648,116558635663509),(1649,139101912670395),(1652,2097405),(1653,103366442426531),(1655,1053925883809447993),(1656,100065759666233),(1658,1720444883556876335),(1659,1040432681274646678),(1661,71939794188730202393526444),(1663,104465886994601),(1666,69823657405488098287272086),(1668,8523364145386782736542),(1669,127006345191593),(1673,14094366441083222614110),(1675,1040449724174753967),(1678,122113313967531487679283232),(1681,2089213),(1683,981888635099136155),(1687,1612347497383321638),(1688,1612347497383321641),(1689,102815747006615),(1691,572015983460925502),(1692,138552223965370),(1694,139654889898110),(1696,139652204839037),(1698,1035945570563047519),(1699,1144052858179518559),(1703,1801489330850717719),(1706,963886880972759098),(1710,139651869827258),(1711,138555109834872),(1715,206720401080441),(1716,139648178307105),(1718,102265185853589),(1719,4686035996356653686809),(1724,873803341943267476),(1730,103365435662484),(1731,7010600518156775817371),(1734,9298212981914779746415),(1735,9150404808061968646292),(1738,116560447381558),(1748,57732997076640522871013512),(1749,1135024768069632083),(1752,75263712913305982071062686),(1753,16711852185),(1754,15238064573655093862462),(1758,128657088553066),(1761,1053944575909773375),(1763,1135009369202589759),(1765,9297996782744386895935),(1766,138553900974165),(1768,1135009372893577279),(1774,106663500767381),(1775,16980476108),(1778,117661972275286),(1781,103366375317668),(1782,963872583362273338),(1783,963872583362273343),(1784,1035930177400258623),(1785,138552693702714),(1787,106663500800151),(1789,8634112156673470488639),(1792,138554170310762),(1795,792357796103193085969385381994),(1798,101166345396372),(1800,113811936993429),(1804,1040435979876753583),(1806,1144050657008746559),(1807,70730646904592900950057044),(1815,8633923006041897058458),(1824,1135024762163880007),(1825,14228103240),(1829,873798943896707223),(1830,8634112156673470488634),(1831,92369178271801),(1832,229260523446379),(1834,16980074652),(1840,27985420365),(1841,1697925783156621341),(1845,13135522966450578235428),(1851,16980467916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2454559 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68403383c51121 0x16c4292857911b2 0x121445988cd1762 0x183c2bd84190dda) (w 0x17c43c1899511c2 0x237c21e801f10fa 0x30c03488dd09f6 0x2a3429b401f86d2)) (q (w 0xc9c15580678356 0x27441b480c3003e 0x237c21e85f10f06 0x7e03488dd09f6) (w 0xda60c284830715 0x4441da86850289 0x13ec00f81d487d3 0x8cc04d8122803f))) (q (q (w 0xc2c186838b0712 0x1b0c489865b0c86 0xd243c187810f1a 0x3034406409b852a) (w 0x3e2091c34f12fe 0x2ac41c7864f16b2 0x1e344e8896f0cb6 0x14742f987830f02)) (q (w 0xca41a787d509ee 0x1a446e81230656 0x237400f834f1362 0x266405c432980d2) (w 0x2e4a20cc1db0f0e 0xe1434f81010466 0x23621c2c34f0876 0x27a40dd83c10a86)))) (q (q (q (w 0x2c340728c6b0942 0x24ac4b7880d09ca 0x82430c87890f02 0xb7c448887d10ce) (w 0x237419482d505ba 0x228a104c01f00d2 0xca617382090182 0x11dc53580dd1199)) (q (w 0x11cc1bb8621068e 0x25bc503885503aa 0x17cc3c487811256 0x237419488df087a) (w 0xabc079801f00d2 0x14b446d40dd85ce 0x75406188490f0e 0x26544e882e711be))) (q (q (w 0x1a446e88390f06 0xfaa194c0dd10fa 0x1864194833b039a 0xb9c10488a3003e) (w 0x1bb424940dd81ba 0x7c06e840b11be 0x118c159432983aa 0x9b415e42b38bd2)) (q (w 0x9b634481e91756 0x308a04cc09903e1 0x1a0404c80b30286 0x19d41e5409984da) (w 0x283426c851d09aa 0x1e043c6896f0cb6 0x7c3ea88c10bee 0x1a446e82d50412))))) (q (q (q (q (w 0x1294070849c8167 0x283401c8b0d11b2 0xe5c4b7832110aa 0x21f441c85cb0f02) (w 0x2cc0818a9b0342 0x102c194860b0676 0x237407980dd1122 0x228c00f861900d2)) (q (w 0x1ba453b40398412 0xe3c1c5864f0476 0x182c2f9878d0cb6 0x62c03488dd05be) (w 0xe3c13281fa8167 0x30343c683310cb6 0xb7c00f87d50be6 0x3760c5806911ba))) (q (q (w 0x187c06e80b311bd 0xe443382090c42 0x2ed2059c01f10aa 0xa9c1638ce102e2) (w 0x12842dc884081bb 0x2ed403e845501d2 0xb94018833b19c2 0x7c205803901ba)) (q (w 0x228c4d485cb0676 0x38605983470412 0x77c01885b919c1 0xb341728ae704f2) (w 0x7c205803901ba 0x228c4d485cb0676 0x38461083470412 0xe410488a31352)))) (q (q (q (w 0xc64b780b3068e 0x37626e8b9901f1 0x276c14581e903f6 0x1e2c3c687430cb6) (w 0xd5c01888df0be6 0x1f544b788550166 0x1a446e82df003e 0x257401c88670316)) (q (w 0x237401c886705be 0x3414166401f80d2 0x14a429380bf01ce 0x1420840318a4a) (w 0x15ba01cc1cb0332 0x132408840698202 0x13a45ac86268167 0x7fc1fc84b909da))) (q (q (w 0x4f45408301053a 0x68c1c5832b0166 0x1b3c4e887810316 0x9143c6865b0f06) (w 0xfd433040e18f12 0x2dc479414387f2 0x72e0be88a882e3 0x7c60c283590715)) (q (w 0xe820fdc63d0075 0x8ac46142098a56 0x8ee265801e8457 0x39a136c3170155) (w 0x2ea145c52b0a5a 0x8ec0fd40bb8952 0x36c438e8c2083f7 0xb1c6028131074e)))))) (q (q (q (q (q (w 0xffc092899f1546 0xaf63d082ed03f6 0x37aa180cc211749 0x2e9418b80831222) (w 0x36d43a38bc50076 0x247c12d830119ee 0x264c01580b7024a 0xffc17681fb0ab6)) (q (w 0x2a7a12dc2bd068e 0x36d43128747064e 0xac0168083016e 0xaf60fd8bc50076) (w 0x69c2978db3195d 0x180415e8347058a 0x96c0fd83ff024a 0xaf670c8c0484b7))) (q (q (w 0xaf41b58ba5006d 0x96c29485270262 0x57a01bc1fb024a 0xffc01b8993197a) (w 0x7ec24d82e903f6 0xce420d8484806f 0x31120fdc5770646 0x330c19c425b8b86)) (q (w 0x43a15ec3230af2 0x96c15e8223062a 0x1ca4055817703f6 0x7ee29580370a5a) (w 0x96c15ec21f0909 0x5cc295852d014e 0x7ee01b81fb0636 0xaf429580a70649)))) (q (q (q (w 0x109a12dc1fb0a5a 0x49457b800f088e 0x43a092c2270446 0x14ac11180a70632) (w 0x6a053c25b0a5a 0x2dc01b80f504f6 0x32407781790c6a 0xdc29580bb0446)) (q (w 0x14b412d8125003e 0x2aa00dc4a303f6 0x14ac053801b0e52 0x14ac359863d0a5a) (w 0x7ec2ba401b8a5a 0x4ac2d640a78036 0x6c29680a70a56 0xea00dc63d0372))) (q (q (w 0x29e015801f0996 0xffa05dc02b0475 0x34c05b8e1f0c8e 0xec26b800d006e) (w 0x5a2077c01b178a 0x2f84393815f1406 0xac43d18c1b09ca 0xec07784a30106)) (q (w 0x2dc0068037178a 0x2a2069c01b01a6 0x2f1406980a98056 0xec006853e81df) (w 0x36cc434410f978a 0x3d408780b701fa 0x3406988cf006e 0x1e943cf89c2821f))))) (q (q (q (q (w 0x2dc1aa8a0f1a6e 0x34069803701ea 0x2ec08783cd0036 0x29a092cbc50076) (w 0x1b9c05b412b978a 0x3401b81250256 0x21c07a41258036 0x21e1cf80d3006e)) (q (w 0x17b404380bb02e1 0x21e0928bc50076 0xd5469b80fd10d5 0x21c1e6812b016e) (w 0xdc07a8125073e 0x412043c01b021e 0x3bc05b83551b6a 0x20c006803701ea))) (q (q (w 0x34c5e2803b0036 0x2a40b840ef810e 0x2f1404380ef191a 0x3400d80370bda) (w 0x1c9200dc3ff01a6 0x5f4196802d1652 0xde43282d30036 0x2be203bc3cd00ed)) (q (w 0xa545ab8b271696 0x21e00d817d01ea 0xac2054c2e9050d 0x34e01d85cd0106) (w 0x1bcc18485cd1c0d 0x18ec05b828701a6 0x36cc00d80a91322 0x41c37a40a9978a)))) (q (q (q (w 0xb6c00d817d1776 0x21fc434854b0316 0x2f1401d8db30152 0x2a40638aec8153) (w 0x752054cbc50076 0x132433440d3978a 0x345e2877481df 0x21e2538086820b)) (q (w 0xba40548433005a 0x6c00682cf05e6 0x1ec40434107816e 0x173405b801b0866) (w 0xec016800d020a 0x6c406817c810f 0x12142e88394821f 0x156c0da852b00ea))) (q (q (w 0x4140228087020e 0x21e00d803b014e 0x169c2d480d703e5 0x1cac1e680850922) (w 0x8dc3dc8101095a 0xa5403884db09ba 0xd3c04380f5050a 0x1b0c4ca87a50dae)) (q (w 0xb4082810f0f46 0xec05380b7001a 0x3d2038c01b02fa 0x4140388037010e) (w 0xde05380b70076 0x3401b86470151 0x1c63948484806f 0x34a01bcbc5006d))))))) (q (q (q (q (q (q (w 0xde0068037018e 0x1eac32d8e511c0d 0x6c0168d130f46 0xec05480b7020e) (w 0x2ec0068037178a 0x7a042cbc50076 0x2f4c04240878056 0xb45e2803a814f)) (q (w 0xec0418c90805b 0x29c05b802d178a 0x6e01b801b02fa 0x2f140c684650075) (w 0x1dcc6d9801b010a 0x3ba006c00d178a 0x4b406f401b8236 0xde2db87b6805b))) (q (q (w 0x1a0c33180430169 0x28fc21087190e36 0x148c1e0803711ce 0x27243a18945105a) (w 0x133426484c7140e 0x1aac2f987810f16 0xac00f84670cfe 0x78c43782df11aa)) (q (w 0x194201dc00d11e2 0x75c3b740438cfe 0xb3416786a8810b 0x342cd88f1058e) (w 0xc7400a8324814f 0x1d32054cd33002b 0x176602822d00ba 0x3334220858d0bc1)))) (q (q (q (w 0x149c2a680bf0856 0xb340d381df0a92 0x330c0ea40b786de 0x93418e82a10672) (w 0x2dc1b782c70056 0x10ac2e78108817f 0x69400a832502ea 0xb3401580b7017e)) (q (w 0x29c473401586de 0xdbc17282c6814f 0x1741f64015802a 0x6a4054405d980a) (w 0xdbc00a802b00ba 0x9f436e842a802b 0xac03f836f0146 0x2c1c478405d802a))) (q (q (w 0x2de006802b0153 0x39c24a83a30955 0x9f4112842b00ba 0x1fc1b7802b0146) (w 0x52c00b405d802a 0x77418e83250a5e 0x17416681d904f2 0xdbc015801500f6)) (q (w 0xff458888d4802b 0x176015801f09ca 0x34678810b112d 0x2354487882c80ff) (w 0x11bc0fa8aa68147 0x2fe3688b351242 0x1d7401582bd03a9 0x23c2063c5b10ae2))))) (q (q (q (q (w 0x31a069c00d0996 0x1fac296852b017a 0xa5405f8950817b 0x22641208371038e) (w 0x132c01088ab11ce 0x1e3448989c90cb6 0x359c3c187810f16 0x374205fc07f01a6)) (q (w 0xac00f80bf0996 0xf4411c868e817f 0x342ae40c781b2 0x35e03c837881a7) (w 0x1284160852d0411 0x35c2d886350a4a 0x35e2d883fd0c6a 0x14ac6ee8a971b1d))) (q (q (w 0x35c296842b0942 0x35e00685b107fa 0x15e42f082470bd5 0x16c4222843f0aba) (w 0x37e0068525017a 0x37c07ac5251081 0x157413840d781ae 0x14942958729090a)) (q (w 0xac0ea80d7017a 0x349a05ec00d0eba 0x2ac16382a702e6 0xb9429580e70e52) (w 0x2a206bc52d0056 0x2a6006802b0eba 0x35e01580d703a9 0xa0206fc4cb11cd)))) (q (q (q (w 0x1bb405f867f149e 0x117c09e88c90d92 0xadc36882b5038e 0x22646e8829505aa) (w 0x1e0448981e31156 0x37c4e7878d0cb6 0x7c2f7878313a2 0x2f405480d70056)) (q (w 0x2a605d875d0a4a 0x18d4228831b092d 0x107c11383fd001e 0x12141dd8bb1043e) (w 0x24a429587290d66 0x2a605485b10a5a 0x2a6054875d0c0d 0x21bc2f78c2b1131))) (q (q (w 0x7c23386ab0076 0x390405140bd8056 0x2f605e88d48147 0xac00f80a311cd) (w 0xac00f80b70996 0xae29280a90eba 0x2a642a83f703d1 0x239205bc00d1abd)) (q (w 0x3443640bf801a 0x37e00688c681af 0x234a082c00d0965 0x342584107801a) (w 0x42e00688b88213 0x18fa087c00d11e1 0x3444b4125801a 0x57e00688ea8257)))))) (q (q (q (q (q (w 0x220a0b4c00d0fc1 0x3417c4179801a 0x6360068b7882fb 0x17520d2c00d18f1) (w 0x3470e41a9801a 0x6e60068b48836b 0xcda0eac00d0f95 0x3463641d9801a)) (q (w 0xf6006803c83bf 0x1920fdc00d0869 0x346c74065801a 0x87e006867a8413) (w 0x5aa112c00d0cd5 0x345be416b801a 0x89e062850c801b 0x113a116c0e70599))) (q (q (w 0x2cfc5c085a70b52 0x17bc1e68781140e 0x8e6262801e846f 0x33da11dc4bd003d) (w 0x324588424781ca 0x96e677815e849b 0x91a13dcbf102bd 0x17bc087424785d6)) (q (w 0x926030824884fb 0xed2140c0230c89 0x1adc0174025804a 0x9661738258805f) (w 0x9c2142c2e11471 0x18e41f142718f76 0xac63058c28850f 0x5b2051c0a3021d)))) (q (q (q (w 0xa242ac416d800a 0xaf6201801e8513 0x7a160c503003d 0x141c00f42d3880e) (w 0xba6200801e85c3 0x7a097c12f003d 0x101400f41298252 0x4c6098801e85d7)) (q (w 0x7a176cc3f003d 0x130c00f42f3897e 0xbe625a8510803f 0x5a09bc4b5026d) (w 0x18e41f04017896a 0xc26172862c8603 0x9fe635827f08ed 0x23dc09582d102f1))) (q (q (w 0xc562cf896685a3 0x12e202cc0591a5d 0xa740bf815b0286 0xe2c11982170bd2) (w 0x474187830d0712 0x22c1ea415b869a 0x32b4093408b8c72 0x49e0968bdd0c6a)) (q (w 0x1c6c16382e70085 0x14406483cf175e 0x17424581430036 0xbbc3a186dd099a) (w 0x119c27386cf140e 0x1e0c3c0878b0c6a 0x23543f285810afe 0x17c42db88ed1156))))) (q (q (q (q (w 0x764041876d012a 0x342c09385270a52 0x1762928015010e 0xb9c7258cf704a5) (w 0x1e02093c5290a4e 0x221425780e105de 0x2354233803b0ed6 0x22ac47681d9010e)) (q (w 0x20c43787e5002a 0xd1c09380930077 0x3e2049c62b07ae 0x24c02e40e1899a) (w 0x734024405d8a4a 0xdc149803b04a2 0x171c2bd80870bc6 0x27bc4f6844b0882))) (q (q (w 0x266c537834707ae 0x21a01bc52500ba 0x122401b403b898e 0xa1c090829280bb) (w 0x6a049c3010c72 0xa742668baf0286 0x14543678a0705de 0x119c2f787830f02)) (q (w 0xf5c1ba80928037 0xde2bd803700ba 0x22ea00dc4e70035 0xb3444280c903ce) (w 0x31ac437837519fe 0x18d407480a680bb 0x24e1fe83d7001e 0x29e043808b0485)))) (q (q (q (w 0xd742be859f0305 0x17409d81bb0d0e 0x1e2c4e48743099a 0x1db444285ef09ca) (w 0x16fc67f886f0c6a 0x21c12e837504fe 0x15fc2c088e70fca 0x764053847311da)) (q (w 0xdc01580830116 0x1684130854080bb 0x1a1c05a803f051a 0x196c09d86c7071e) (w 0xcac282892b1392 0x7043c4878b0f1a 0xb7c1a3867f0bf2 0x16f443786351176))) (q (q (w 0x1741fe80931672 0x16042bf80a708e6 0x23b43f288ab11ce 0x22c041801503b2) (w 0x239a02ec0370056 0x21a045c57b0ca6 0x20c045806f0146 0x22e69181d880df)) (q (w 0xe72049c7a30c81 0x4f40f983ad0786 0x85410b811d0236 0x404185830d0aca) (w 0x29e2bf85810222 0x47425c85e90625 0x1584266810103e6 0x13ac2d185a50ac6)))))))) (q (q (q (q (q (q (q (w 0x42a05ac6cf0d86 0x3bc1838303014e 0x1b0c2b68217099a 0x188c3d2875f0d9e) (w 0x57c2bf8581016a 0x5c41a784eb02d2 0xc9c18740a78116 0x29c2b284b70c2e)) (q (w 0x7640af857b0d86 0x24c0458171069e 0x72a049c08b02e2 0x764049805580aa) (w 0x29e23480e08127 0x2d60c481850c4d 0x92a070c33b0399 0x345c29382c10262))) (q (q (w 0x284a077c0310a52 0x57c05f800d013e 0x45c66b8620813f 0x377a08ec01f043e) (w 0xb3c39241218836 0x27a409385e701ae 0x188409587ab0cb6 0x87c0e5834f023a)) (q (w 0x4b616d8178823b 0x7c0a58c870239 0x185c19384850242 0x3844179411d82e2) (w 0x7a0bfc9391596 0x164a0c1c23b135e 0x472121c4a107b6 0xa84163424b8b72)))) (q (q (q (w 0x321c52b81730256 0x72c19381171ada 0x27c0854251829e 0x1fa129c171020e) (w 0x35c39282cf0ce2 0x139412984a5092a 0x5fc23f825105e6 0x1b0c00683270306)) (q (w 0x2fec3d5865b0f46 0x72c1a7815f017e 0x5d40d7425182e2 0x1214090823b003e) (w 0x185c56d824b04a2 0x37c045857b0126 0x5d409b409383b2 0x9465b28106835f))) (q (q (w 0x94e09380e703f5 0x169401e83930a52 0x21544da84e5044a 0xa1e1a7880d1562) (w 0x94e294852704a5 0x282149c4e5044a 0x185c1938725059e 0x17a406b84d9004a)) (q (w 0x49c0b8829b053a 0xa1c3d187ab0cb6 0x19414e847302e2 0x942143c29b05f6) (w 0xb9c33880c901ca 0x1ad4096425182e2 0xe4c05687250a5e 0x185c0fa847b064e))))) (q (q (q (q (w 0x35c26c80f9004a 0x3405f816904a2 0x1ad4297412d82e2 0x70c1c980ad02f2) (w 0x9431b81f508f6 0x136405f816901f2 0x196c09684f709ea 0x1eac391872b0f3e)) (q (w 0xa742f48ab10f4a 0x3414d82fb00ca 0x57c143812d82e2 0x185c07181f48387) (w 0x1b0c1a784d901f2 0x2b7c23184610f46 0x2fc0b8816912a6 0x24c2bd857f0386))) (q (q (w 0x7640af85810116 0xb5c26c80f881c7 0x1a9a0fac1691932 0x7fc07c81190656) (w 0x5a4231846105ae 0x168c2d285630ae6 0x466095835f03ea 0x1e8c36183870615)) (q (w 0x46410b835f0fe2 0x4ac2c0857f0af6 0x117458b411982e2 0x10620fac171020e) (w 0x9fc63580e5126e 0x3a128c2e708ee 0x2e0a143c2e10582 0x1c9405586f3022e)))) (q (q (q (w 0xb2430b83270542 0x39c0fd828703ba 0xb6c26385290a4e 0x15ec0bc825101ae) (w 0x11cc0b8834f05f6 0x9463e189e883bb 0x38c08c81f503ba 0x76404580930386)) (q (w 0x15ec0af857f0b02 0x14a46fb82f281c7 0x97431b41198a4e 0x2e405582ed1a12) (w 0x149c08c81fb0942 0x1394294847302d2 0x89427584f509ee 0xcac28b41dd82e2))) (q (q (w 0xf20fac30b0822 0x118c0fa8215042e 0x19f45a886c30ebe 0x345fd87a50f46) (w 0x5a41a781dd017e 0x13dc27581c302be 0x15ec071817109ea 0x22c0ec85810afe)) (q (w 0x187a01ec09302be 0xf402a408b88d2 0xe6c326403d83b2 0x7cc371856d0822) (w 0xaac17281a080ab 0x315c4d48ce1054e 0x20a402540938676 0x26d40f9404b80f6)))))) (q (q (q (q (q (w 0x187c2d2807b90aa 0x70e1f9823a81c7 0x2a64b7808f0151 0x46a0ecc54517f5) (w 0x5a40838baf0992 0xb4453441f58216 0x894397425d8256 0x71412e42a1820e)) (q (w 0x5e430c812b036a 0xc06177861084bb 0x8ea0ecc7a503b1 0x4a400f430388be) (w 0xc3e15e823a860f 0x7a189c441023d 0xf74189431794e6 0x16a40e488308627))) (q (q (w 0x14b409841c986ca 0x14ac30143198a56 0x33ac03a431b8a5a 0x15a42d183fa863b) (w 0xb4c11d43218ad6 0xca61a88352864b 0x274a19bc4ed03e5 0x594209435189d6)) (q (w 0xd9619d8bfe86a7 0xee415481b30155 0x2452b8117090a 0x1b0c0e58bff064e) (w 0x4ac1128a0d0f46 0xb4437680c30bde 0xdbe167807f06ca 0xdd611282d503a1)))) (q (q (q (w 0x18641bbc433145a 0x30044b8836e86f3 0xd9437681070396 0xd941bc82cf00fe) (w 0xdbe03f86ed059e 0xe5616a8d231135 0x5c21cbc0c906de 0xdbc1cb839b9a46)) (q (w 0xde41ca43978192 0x1fc37682cf06ca 0x110c078801e872b 0xd24691817106de) (w 0x4ac08381cb072e 0xd942428bb1072a 0xb3c03f80c30dda 0x33ec08e809e81e3))) (q (q (w 0x8ec0ba85bb0dba 0x245d88423003e 0xa9c11084850676 0x121c0b8810b059e) (w 0x14c19e8ada8443 0x6a45d88183003e 0xb6c0bc80c30212 0xb3c11080c301ae)) (q (w 0xa0c0064053890e 0x30840a481a113d2 0xc7c62b82a7054a 0xd3c0e5833b01c2) (w 0x121c08a8443068e 0x5c407882cf00a6 0xcd409b80aa822b 0x5e435a867901ce))))) (q (q (q (q (w 0x121406b83b905b6 0x241a18ba90902 0x52616782a70676 0x8140bb827506fd) (w 0x19e40e782058592 0x88623e83b90892 0x8160e782051545 0x9d61618da906fd)) (q (w 0xb0e32a852b02bd 0x9d416281bb034a 0x3a60bc817101d2 0xb2405f81bb0585) (w 0x81403a80e913d2 0x5c416782a309d6 0x30c06b82db02f2 0x344a074c0f10292))) (q (q (w 0xf4275852707ca 0xa94141831d0356 0x5e406282cf01d2 0x52406180d705b6) (w 0x5a074c17101e2 0xa0c18e8beb0096 0xcec56d87bf054a 0x11416d817901d2)) (q (w 0x52406280c301ae 0x1f6a00bc0f1059e 0xa9c30b804b818a 0xba403a40e9859e) (w 0x6961518183040a 0x8ec16481d3050d 0x1ad45d883b901ce 0xcec00481a5090a)))) (q (q (q (w 0xb3c376804501d2 0x39406b41a581e2 0x5e42f3860105b6 0x4540838017034a) (w 0x1ca08ac0f1059e 0x348c08a4073839e 0x2fc03b8052822b 0x32416d817913d2)) (q (w 0x5c408580f1022a 0x41c00b81a480ef 0x5e40b8834f00ee 0x2c140d4401785b6) (w 0x109422985b302e2 0xe9c1d4815f0306 0x74c0e780750a56 0x27a405f80f70592))) (q (q (w 0xb3c19d81150192 0x3c406b82db02f2 0x11f4519844880ef 0x3241678ac900ee) (w 0x35c16d8179022a 0x17c3ed407781e2 0x42203bc0770c2e 0x72c00b80870292)) (q (w 0x1dc15384810676 0x5e16780f101ae 0x2403180c5054d 0xb6c0bc8b03002e) (w 0x5e07882cf01ae 0x54c09b808700a5 0x1a2404a80ab01b2 0xb8c24286df0772))))))) (q (q (q (q (q (q (w 0x32415781e30366 0x2407080f3022a 0xf145d481070686 0x5c06180f1039a) (w 0x1de41e82c880a7 0xf140e6825500a6 0xb3c08a80c9002e 0x6dc727401781e2)) (q (w 0xa9c15280c500c6 0x3c41678009039a 0xb3c7064053802e 0x25607883c50186) (w 0x21d206cc2dd110d 0x3de16e887b0b12 0x53408681f90c11 0x12141dc8e4b0156))) (q (q (w 0x30c0e680950366 0x14c07882cf078a 0x4240398448812b 0x4561a7844280e7) (w 0x254727807300a5 0x1ce16780f1002e 0x526029805f1ca9 0x10942eb85db0419)) (q (w 0x81411080750752 0x16b466540758546 0x2ac6bc813682a7 0x12141dc80e70cf2) (w 0x33a403a81cf8d6a 0x17c07481a50b2a 0x3c416780171c9e 0x14c0a48073008a)))) (q (q (q (w 0x17c0e74017812a 0x1ce626887080a7 0x14ca00bcd23002d 0x1f6c06284850756) (w 0x62c1c583270c2e 0x1d2c01e86ed01ae 0x2563d5865b0f4a 0x27c6308adb0239)) (q (w 0x35c06184850216 0x25408382f901fa 0x13943108619002e 0x1212074c12b06aa) (w 0x2fc5ed8bb10486 0x1fb45fd821f05e6 0xd540af80950c42 0x3a400b86ed0256))) (q (q (w 0x84c08d824a812b 0xc2c04f8baf0332 0xc9c609810b14ae 0x185c03281cb081a) (w 0x5a400b8adb1bbe 0x1b5c11283550c32 0x1e8c36187a50e56 0x4ac04a8107141e)) (q (w 0x149c3dd40e982be 0x42c04f80c3090a 0x3f406b80e9020e 0xe6c0958095020e) (w 0x45c15e801e812b 0x1b0c4b7830d0fda 0xc9c39286f30de2 0x377c30b80650396))))) (q (q (q (q (w 0x5c06b812b15b6 0x6d40b880950b16 0x7d40aa40e99a46 0xe240cc81890466) (w 0xadc52b830b0716 0x1b5c39586c30cb6 0x1e943d187ab01aa 0x41c1128c0105ea)) (q (w 0x2ea403281cb064e 0x30c0958adb0c2e 0x162c0b881b501d2 0x2542af80171a46) (w 0x14ac39482aa812b 0x3a615e818281ab 0xaac15380190161 0x165c3ed80c5044e))) (q (q (w 0x92a058c0950c2e 0x1bc405f896f0c82 0x16541a787250dee 0xc9c19d80090396) (w 0x35c0c580170162 0x3c60af8d2302e2 0x45406489e900ed 0x16540b8809f023a)) (q (w 0x42c0e580951a46 0x2ea412a8009020e 0x30c07082e7039a 0x1de04a80f1078a) (w 0x2ec4392821f1651 0x14ac394848501ae 0x19a070c1710dda 0x30c4f887a50e96)))) (q (q (q (w 0x196c39280d7078a 0x38408389f10f56 0x348c0e58171069e 0x1dc05883270676) (w 0x1212033c017012a 0xeac65a404b8096 0x19c30b857b0096 0x15fc24c828c8097)) (q (w 0x2cc09e8297037a 0x1e04489878313a2 0x62c142407784c2 0x2c62758d12812b) (w 0x235a059c3ab0351 0x2634039889b0266 0x13ac46b40e18866 0x1f407a40f189ce))) (q (q (w 0x1f60d781370942 0x3d60c1817f08fd 0x4566898def1319 0x45e00f893905e5) (w 0x46e1a38c570865 0x38407ac0f50901 0x17cc3c0896f140e 0x6241c240e18212)) (q (w 0x13dc72683890716 0x21c208ecc1b0c3e 0x10cc08e81378382 0x1e044b787830d86) (w 0x2724010878d0cb6 0x246a08ec5f30f16 0x82414384bb051e 0x45c1dc823b05da)))))) (q (q (q (q (q (w 0x8bc2dc84850242 0xd04193811d0a52 0x3842ca837b081a 0x19c025833b0012) (w 0x70403940e1802e 0x10cc193806701c2 0x4da039c04b0676 0xaf411d84e5145a)) (q (w 0xcec219832700ce 0x1ce039804b0012 0x4dc2198c4b1acd 0x10cc193806700e6) (w 0x1ce691804b0676 0x1b8c3e780cd0021 0xd5c1a781f31142 0x13e4438401186b2))) (q (q (w 0x1202066c86510be 0x332070c0f501d2 0x1e344b7865b0cae 0x93445040e98f02) (w 0x4541a7861b149a 0xba07ac347109a 0x20b43da8baf0792 0x22f446b834b09ce)) (q (w 0x33407a802f915a 0x281c4b7819101d2 0x2bbc45040f58f02 0x21341a780110872) (w 0x1b3c07480cd005e 0x1e04503896f0f06 0x3842f980f50abe 0x5c08484490322)))) (q (q (q (w 0x103419d832700ce 0x46039804b0012 0x62c0c4838510bd 0xe241c58d6902b2) (w 0x25bc4e4865b0042 0x1e043c5878d0d86 0x2c245b0402f8f06 0x39c170828702a6)) (q (w 0xaf4296852b0476 0x48411d40cd8b2a 0x16e468b8485050e 0x2502070c0090b2a) (w 0x37c405780550332 0x276c03686c11bf6 0x370c42f82570316 0x3a61ac8357069e))) (q (q (w 0x1cd4146804f09c5 0xe440f4858f0d8a 0x62c1a6834b062a 0x22b445e88ef04d2) (w 0xd1c07080e910e2 0xc9c239860b005e 0x1d7c24382af081a 0x25bc3c4892b0f06)) (q (w 0x1e2c3a189c90f02 0x19c2f9878d0cb6 0x1cc00880cd002e 0x12c19d80090682) (w 0xe2c4c68d68809f 0x1e043c6896f0cb6 0x39c03e80aa819b 0xcec296852b0e52))))) (q (q (q (q (w 0xa2433b407d8686 0x370c1a78d0b04ae 0x2532058c3470162 0x121401f858f0756) (w 0xabc68585b90cee 0xb9403a805281c3 0x23a418a858f0cee 0x16541578ce901c2)) (q (w 0x2419d88ad090e 0x22f4477815b0096 0xd1c0588871115a 0x11419d8327019a) (w 0x1e0c36786c31382 0x25bc3c4892b1452 0x843c6865b0f02 0x19c2f9878b1392))) (q (q (w 0x44027807d002e 0xa02008c04b00e6 0x348c0084021832e 0x226c04d88ac8023) (w 0x1e044b787f50fd2 0x48411d84e50be6 0xc9c00b84850b2a 0x19c061840d0676)) (q (w 0x11602580090022 0x22b446b82950bfd 0x5c0228aff1136 0x10cc00880670dda) (w 0x33ea022c04b0676 0x7c36e81750b5a 0x13e2c882bd0476 0x43416581f9008d)))) (q (q (q (w 0x53464386dd126e 0x165409081170476 0x30c1a1833b090a 0xf1402580090dda) (w 0x11e008804505ce 0x235c4778e6b0035 0x26343f488ad117a 0x1e344e8896f0cb6)) (q (w 0x235a00dc7830f02 0xd1c07886050ee2 0xcec023801b00a7 0xf140d582e7081a) (w 0x17cc3c08a0712de 0x2400886ed008a 0x6e00b80670096 0x235c563852511d1))) (q (q (w 0x13c029898d117a 0x1e044b78a070036 0x5c02282e70be6 0x4437683410676) (w 0x348c025800900ce 0x12145d8801e8013 0x5e0a7814b0023 0x6e15e8319003d)) (q (w 0xdb40738d090941 0x14a4018852706d6 0x116135816a8063 0x132426680690a45) (w 0x11e3c587430316 0x148c2668101066d 0x1aec07c404b816a 0x14e23b8092809f))))))))) (q (q (q (q (q (q (q (q (w 0x14ba033c0850b55 0x14c1df4073874e 0x6d203ac009068e 0x1f6004834700a6) (w 0xe2a042ccd30bdd 0x22b2058c38f1276 0x4e401240cd95e2 0x3862bd87db0a66)) (q (w 0x112074c2d701f1 0x1161a9820b04de 0x13c42c080a901f1 0x3c60da861e8153) (w 0x2faa03ec07d0395 0x2b6c19d87db0252 0x298c29a40f58a52 0x43615f81098b02))) (q (q (w 0x1e0c3c689d10cb6 0x22fc08ec5f3022b 0x186c27887d10012 0x13d427b85a503e6) (w 0xdd40768cda8243 0x24e093809281db 0x187c1a3835503a2 0x17cc090878112de)) (q (w 0x3b600484f101da 0xd3c27887d10239 0x13dc27a85a503e6 0xdd409388648243) (w 0x214278812105be 0x13c445f80ed1bda 0x2c6c01c40858012 0x1af437186b104ce)))) (q (q (q (w 0x3b61f8806d00aa 0x15045fd808d1562 0x27443af892b12de 0x25b43c187890f02) (w 0x35142ce85ef12e6 0x13d427888d1010a 0x3cc0fd408589ee 0x244c59380350192)) (q (w 0x2363c1878112de 0x223416a81218be2 0x1f140864137913e 0x1e3432d878313a2) (w 0x1f0408641398be6 0x274432d8139011a 0x4dc2f987830f1a 0x16940f9800904a6))) (q (q (w 0x1e241d98708811b 0x47c2f7888b0782 0xb5416e807f0082 0x11a432f808d05be) (w 0x1060048253026e 0x229c44a827b0241 0x2407a82530082 0x13d427884e50c36)) (q (w 0xf1a020c08509ee 0x2407a8253121a 0x10604284e50082 0xd1c1a78053113d) (w 0x8a44b9888d17be 0x17da046c8c51186 0x224c0f982d5022a 0x13dc27a859d0b4a))))) (q (q (q (q (w 0xdc415f410d8c36 0x1e340f9865b022b 0x9ec47185f30b52 0x186c27b84f5021a) (w 0x22403984a0821b 0xb74434880101ca 0x16940f9811d05be 0xf9c25040738b3a)) (q (w 0x22663580e50376 0x196c044825b0229 0x7cc3c4878d1256 0x1cc47185a90bde) (w 0x1394204861b021a 0x152039c4f709ea 0x1e0c3c4875f1256 0x80c08d85ef041e))) (q (q (w 0x4364f583bf06ae 0xe402a8b1b04cd 0xd744e8875f1256 0x17bc16f87830f12) (w 0x217c35886c10e2a 0x1b40eb88a5114e 0xd3c1ab805308ee 0x43415789eb068e)) (q (w 0x24042808d00e6 0x13ac27a84f70082 0x1561a380928083 0x25bc40689f1113e) (w 0x22fc32e888d0f02 0x3ba039c5ef0012 0x2034310889f068e 0x91c43c40858012)))) (q (q (q (w 0x2704257883910c6 0x223403980850f4a 0x1ce02080090cba 0x290c0c582f70a45) (w 0x135404e80a9085e 0x3d43fa40858da2 0x2362f7878112de 0x1354054877b01f1)) (q (w 0x24c43a88a11aaa 0xd1c2348a191a16 0x24310861d10aa 0x1e044b7880d13a2) (w 0x2a63c1897709b2 0xfdc42a866f00cd 0x2a4468896f0c3a 0x19e02087810a7a))) (q (q (w 0x2a61298d17050d 0x1040048621068e 0x2343c0896f00ce 0x19e2f7804100e6) (w 0x1ce4628aa51185 0x2362f78c7f0f01 0x233c115845d0109 0xfdc26c8a0713a2)) (q (w 0x168c56f87d910aa 0xd1c029896f0c3a 0x25bc3c182af0c42 0x2163c587430f02) (w 0x274291818b085d 0x3be42a86d105ee 0x3ba086c44d06d1 0x160c077cc9309aa)))))) (q (q (q (q (q (w 0xabc4688c2f08ba 0x1e2c3a18a070f06 0x344c04288e319ea 0x19c0048073011a) (w 0x4763c0896f0082 0x344c04280750c41 0x19c0048073011a 0x4743c0896f0082)) (q (w 0xdc4226838a80cf 0x19e03385ee80e7 0x230c44f80931119 0x203431083470012) (w 0x1e044b78adf141a 0x131c4624075898e 0x19c020800900ea 0x19d40e040418bde))) (q (q (w 0xbc406040678316 0x2161d288bc80eb 0xb5428588d7019a 0x2402088cb1136) (w 0xa5407a88ac811b 0x36c1ec868a8183 0xf0407988bd1576 0x3240b184a103f6)) (q (w 0x3d445684330c86 0x28a400488cb0fd2 0x196c3c089130f12 0x226c16a84e50f1a) (w 0x226c013808d090e 0x1e0c00480411196 0xd1c6128066811b 0x196c30582fb0126)))) (q (q (q (w 0x68c31b40678f1a 0x1fa403388ad048a 0x1e3432d87891196 0x19c093887080cf) (w 0x232c0528a7b110e 0x13bc279878313a2 0x29406c825311ae 0x1044778009011a)) (q (w 0x214465406789ca 0x9c3b386e0810b 0x1e244958781091e 0x7a2046c7830da2) (w 0x309422680f900b2 0x24ac3f4804506e2 0x196c3c08a070f12 0x27444748a7b0f1a))) (q (q (w 0x1c4c20840458f06 0xe040ff82150b42 0x2c6c15f409387a2 0x24c100813f03e6) (w 0x1d7c4e8829d0536 0x1e0c36887891256 0x2343c08a070b06 0xb7c03a88708127)) (q (w 0x160c305804501b2 0x232c3c08a0711d2 0x24c022c8ad0012 0x142c46b84f3011a) (w 0x2446588e90fd2 0x3260708ada811b 0x292c29a411d93a2 0x62c08e811f8b02))))) (q (q (q (q (w 0x1e3432d878313a2 0x221c58d80c8823b 0x22b408e887100ea 0x226c0138767052a) (w 0x9e3c186d113a2 0xbec029834700e5 0x84c2b540538c16 0x8ec01283f30b02)) (q (w 0xa6c14e875f0142 0x69c0bd8d8680e7 0xbcc30b852f0686 0x3e407083010726) (w 0x1cc17288871636 0x14c456829d0536 0x224438818b09b2 0x1e043f486d1004e))) (q (q (w 0x1e3432d87891256 0x23bc4748a7b09ca 0x9e3c189d11196 0x1ce22681131a39) (w 0x196c3c189d1023d 0xfc43f740c98f1a 0x1cc08081e305b2 0x1fa444d8cd509b2)) (q (w 0x1e3432d87891256 0x3243c189d114f6 0x14a08ec8e90316 0x182c0c5811d09b2) (w 0x29ec3c6865b0fd2 0xbec3c189d11196 0x83c0d6819c823b 0x714194811b06ce)))) (q (q (q (w 0x1fbc443843705b2 0x21c4044889b00ea 0x2446587e9023a 0x13943c4892b0f06) (w 0xc0a08dc5e911d2 0xb5c0c8852f0752 0x13943f484d901f2 0x1e0c4e888cb14f6)) (q (w 0x62c064808d004e 0x2402088ef00ce 0xb5c4a4816c823b 0x274407c80290dfe) (w 0x11843c4892b0f06 0x1414345412188c6 0x190c04d816301b6 0x47443880891136))) (q (q (w 0x9c231811b115a 0x244c3c4892b0fd2 0x23a453d84e50f02 0x1e0c4e880091196) (w 0x23bc033808d090e 0x22444d40278082 0x9c16f82d510e2 0x23a427287891256)) (q (w 0x1044778067011a 0x68c1e781e8804f 0x3e41f4861101a2 0x226c05288871636) (w 0x21445680cd0536 0x1b445368673013a 0x1e043f4850b11ae 0x13643c6865b12ee))))))) (q (q (q (q (q (q (w 0x274446588ef14f6 0x3841c340678f06 0x221c1a38b1b005e 0xa7444d80a50152) (w 0x1e0436882ef0182 0x274446588ef14f6 0x21607a88ad0f06 0x185c4df83270001)) (q (w 0xa42bd80f90a8e 0x11d452085331496 0x62c042846108c6 0x196c36187e901e6) (w 0x23bc53d84d90f1a 0x22b43c189d11196 0x512033c06701ea 0x2164bb86d1053a))) (q (q (w 0xb5c000c3870001 0x4ec4df8687010a 0x290c2bd858101f2 0x19c45e87450e6e) (w 0x1fa453d80f5115a 0x1e0c36189d111de 0x2402088cb09b2 0x3440224067804e)) (q (w 0x281c00488cb0a9e 0x43404040458f02 0x21c403a88871636 0x1fa430582fb008a) (w 0x196c3c4892b1342 0x274453d84d90f1a 0x1e0450385830f06 0x19cc1e88a6d013a)))) (q (q (q (w 0x11647480091196 0x61406880c907d1 0x114456809305de 0x235c3688a6d013a) (w 0x25dc3c087e90a16 0x232c4748a7b09b2 0x1163c189d10012 0x1cc03483831135)) (q (w 0x182c29180c900a6 0x196c3c4892b0fd2 0x1e2c3a184d90f1a 0x1e0c4e888cb14f6) (w 0x10c42b6405385f6 0x167c0b6896d0432 0x3e40f486bb0dfe 0x1d44438b1b1a62))) (q (q (w 0x14c0c2818b10e2 0x1e24495875f0fd2 0x27444658a7b09b2 0x14e17d84870f06) (w 0x113403980590169 0x290c1d285810242 0x182c17d8053062a 0x196c3c4892b0fd2)) (q (w 0x232c53d84d90f1a 0x14e243878313a2 0xe2c0f5834d067d 0x29040d883270722) (w 0x9434486ad0c2e 0x32407c811301c2 0x1e3432d89c90316 0x274453d878b09b2))))) (q (q (q (q (w 0x9fc14340258f06 0x21c4042c0890103 0xa5414e889b004a 0x1e0c3f486d105de) (w 0x121c3c4892b0f02 0xb5c2bd8000804b 0x3e42998a41137e 0x1b0c0c580c908ea)) (q (w 0x1e0c4e88a7b09b2 0xdc40e380e88003 0x21444d8433026a 0x22b4012800110e2) (w 0x23a453d804500a6 0x274447787e900ce 0x244c3c4892b0f06 0x13643c6865b0f02))) (q (q (w 0x2402088cb004e 0x142c3a280a08003 0x226c05288e9010a 0x36416f82d510e2) (w 0x1e0c00488cb059e 0x4012c7891256 0x10446584c70082 0x1b42000c5ef0012)) (q (w 0x9e14980f500ca 0x203431080550395 0x42a020ca0d0256 0x84c18540459486) (w 0x1b9426a81dd0a0a 0x1940e580e30cfa 0x94c07a87a3036a 0x2406f8169004e)))) (q (q (q (w 0x894272817102be 0x11406f40278002 0x1043d2874b0012 0xf401381710012) (w 0x1c2c5ce40278002 0x290c24f874f0782 0x5e408581df020a 0x279407380d712fa)) (q (w 0xb041708527024e 0x37c12980a90a52 0x15605c82a880a7 0x2406f89d10089) (w 0x14e42a8830a808b 0x1546c281ab064e 0x7ec17880b903be 0x33640bc85270232))) (q (q (w 0x1e8c0718367042e 0x5a427280450daa 0x41c29485e902e2 0x6d400480df08ba) (w 0x1d2c32c40458256 0x72c02280410f4a 0xf40b880f500a6 0x9c22e810702be)) (q (w 0x9e000800901be 0x159c1e8819b0571 0x1d7c26a8ba10ad2 0x2743d287a30e56) (w 0xa8414f8a1316d6 0x1060b48107044a 0x83c19181291ca9 0x1d7c03285690676)))))) (q (q (q (q (q (w 0x3c43d287a30cfa 0x1f430f404582e2 0x1a62029c1711562 0x38409640558676) (w 0x1540e5829d0426 0x1d2c022823b0582 0x15a40cd820f09aa 0x159c1f987a50cfa)) (q (w 0x10402987a30ebe 0x9c00680df017e 0x5c40af8009007a 0x326c08540418002) (w 0x11607284a10782 0x2c40e383670d8d 0x1fc0c58a69056a 0x4ac2f4816901ae))) (q (q (w 0x85c2a3853480ab 0x15403a81cb0426 0x1b5c3af865b0ad2 0x1e943d187ab0e96) (w 0x4ac078825d106a 0x37c2f48171036a 0x139418140558012 0x65411a854680cf)) (q (w 0x2e6400e84750a72 0x35c0c5806709b2 0x1e943a5846308c2 0xfcc2b487a90e86) (w 0x14c3d1875f0ace 0x37c02085e90542 0xf4013800d017e 0x40b8815f0012)))) (q (q (q (w 0x9fc143804480a7 0x37c2f482a100a6 0x5c4006804100aa 0xf40af8027017e) (w 0x37a013c0010012 0x131c0134041898e 0x6000800901be 0xc3c6ef40278a4a)) (q (w 0x162c029c4e5008b 0x25bc3fa800100ab 0x400985ef0f02 0xa0430a895080cf) (w 0x624195838a80eb 0x1f426a807480fb 0xdc409a8749038e 0x23a40098433115a))) (q (q (w 0x1e34489865b004e 0x226c16a85f70f02 0x182c03387e91196 0x9e000855f0012) (w 0x3c03182d3060d 0xc7c191836d0446 0xc6400d852119c6 0x162c0298a2c80cf)) (q (w 0x162c02240758002 0xb3429580e68113 0x37b41ae81bb0a5a 0x8b2046c3470c36) (w 0x332c29686dd04f2 0x11403082bd19f6 0x274c2cd852b1bbe 0x1b72022c0670b16))))) (q (q (q (q (w 0x14ac67d852d045a 0x24e6ef82bd00c2 0x22941a3808d0089 0x1161a780670a4a) (w 0x217c0428ded19b9 0x24ac503804505be 0x22942f787890f02 0x1d4033834f0a4a)) (q (w 0x11600080270012 0x103430a87450a65 0x162c2af860b1bbe 0x22b403e83710fd2) (w 0x196c3c189d100ce 0x17ba03ac5ef0f1a 0x332a012c045004a 0x19c0498cfb04f2))) (q (q (w 0x162c6ef82bd00c2 0x16b40ba801e80c3 0x377c04482bd00c2 0x9403a83470b16) (w 0x1140048001004e 0x9e272830e804b 0x9c31083170f45 0x39dc15e8617064e)) (q (w 0x42c580130396 0x9409581b502e2 0x9e73b80008027 0x123414e829b018d) (w 0x41c0dc845d0a26 0x1cac05f80df02d2 0x204022c6210f4a 0x1c940f880d70112)))) (q (q (q (w 0x1eac32d8617064e 0x162c00480550c42 0x19c0e5834f055e 0x4009852502e2) (w 0x62c0224055804a 0x1c6c21087210a46 0xa7414d83d1000e 0x11742898a0b16d6)) (q (w 0x37c0b481070372 0x1ea43a187a5017e 0xb1a003c34f0c42 0x7c1438c871612) (w 0x103415e8007061e 0xb3c029802700be 0x162c004852500aa 0x19c0e582af02e2))) (q (q (w 0x1e01280010026 0x25bc3208adb113d 0x131c2c585ef0f02 0x7b400380010012) (w 0x2402080070012 0x38ba000cd23000e 0x1e5ed8ddd0492 0xc94179812f001d)) (q (w 0x3ac6354009850e 0x168c4e9401384fe 0x19bc270402589ea 0x28b40b089c6804f) (w 0x1bbc22c40418a02 0x20a022c4fd08d2 0xd5c5a340538a4a 0xd7c236862080ab)))))))) (q (q (q (q (q (w 0xef202fc91312de 0x18607c81430d76 0x25bc17e84d301f1 0x14d2033c5f10f02) (w 0x1d62c3860f047e 0x10b403683330281 0x2c2040c73f1506 0xd6473180898932)) (q (w 0x1e3432d808102b2 0x39844e8899500ea 0x1e244958a830f06 0x2062f8878112de) (w 0x36345708039015d 0x1abc0eb871511da 0x4473873f03de 0x23616982388073))) (q (q (w 0x13742164093850e 0x2962c384788143 0x19543d1826703f9 0x445540a995be) (w 0x2d60008884815f 0xd12060c0010b31 0x446a40c78002 0x34600088ba819b)) (q (w 0x239a06dc00111e9 0x446440e18002 0x3a6000886e81c7 0x2262075c001021d) (w 0x409240f18002 0x41600088ec81eb 0x902086c0010fc9 0x463b410f8002)))) (q (q (q (w 0x46e0008d388233 0x373208ec0011b8d 0x46e541218002 0x4a60008df2824b) (w 0x3632096c00104f9 0x46a3412f8002 0x4de0008e00826b 0x1cea09cc00106f9)) (q (w 0x46d5413f8002 0x50e00086a48283 0x34f20a2c0010cfd 0x40df41498002) (w 0x1260008048829b 0x181a021c0010085 0x400a414f8002 0x54e0008dd0802b))) (q (q (w 0x2f2051c0010145 0x405b40bd8002 0x46450780ee8003 0x319406681350282) (w 0x1d7c0e18566816f 0x2e1b6800a81df 0x55626e83630859 0x3840688041046d)) (q (w 0x22b2020c135019a 0x56645287c50102 0xc24055814b018d 0x14b4394831b01ce) (w 0x20c055c2e50a56 0x1e0c4ca8159183e 0xf12063c1e30be2 0x7a406e40138026))))) (q (q (q (w 0x319442a818b09fe 0x217c5418e61189e 0x273c4ca88a5115a 0x9c402d40dd93a2) (w 0x14b429580e700e2 0xcb4069802f068e 0x265460f84170106 0x1e2c3a1801301ba)) (q (w 0x1e24495878112de 0x132c06385f10f06 0x78c055803880b7 0x24ac3c1875f055e) (w 0x1e044b783630f12 0xe606d80af0be2 0x3a43928b590a09 0xd8c0f980390026))) (q (w 0x25bc32d873f1506 0x1e043c689d11256 0x36c2f887830f12 0x16c08680e1015e) (w 0x307c20b802e8027 0x17c43c189950dda 0x132c19680130866 0x17c1e302b2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1736824),(3,579414578224627323079304085655),(4,1058464122482835546),(5,968376736571383967),(6,1053968765165699183),(7,13825851550),(8,117108324335706),(9,628943061124660341508901118008),(10,140203437547703),(11,117110673219674),(13,129206375112794),(14,107598382784731776127565842),(15,13557252186),(16,2804134806976788209692),(18,572023680310829112),(19,68629143477339429735105625996673662980),(20,2804202359321729925138),(21,2089195),(22,140203236450487),(23,5152301556733217517633221646295096),(24,1040453574143205559),(25,777511577262194832877031866391),(26,8458710684609197477786517288443928),(27,140203236188269),(29,2089045),(30,15704457325),(32,628943061087379509704506392600),(33,106397869022720219582939208),(34,1752110270291730523),(35,933435202735596412830990147588),(36,1736795),(37,871537293671134320691700400132),(38,127006210973865),(39,1346618072978653188),(40,1842014031989407748),(41,15503171693),(42,210015244607535),(43,115461787755116711727906910),(44,108210667253658274253701167),(46,140202162446445),(47,124829560836994047647612983),(48,4036581900696822965115780380337608353726480388),(49,13691617436),(50,102266796179507),(51,21104030033898618645717759491429466116),(52,24483625881584896529629188),(54,222656339492894),(55,1148546563276718189),(57,53171635038371905185280582409527721988),(58,208931101057069),(59,4203836125897716669413858223876497450819878916),(60,118210789105823),(61,1765621069173473326),(62,1441185969578901533),(63,12215058489),(64,38388007003775087203909636),(65,15704498285),(66,13208837131311506055258),(67,2089050),(68,53170661448048003973264896455512129540),(69,14353287334229856206878),(70,1058467972115546202),(71,1860056470931521615),(72,1540292101295194191),(73,8670938102374505594970),(74,10330721656967186817044),(76,435612939495198313991628153483903323275285),(77,933433993256293404051216195588),(79,8634112124237407510601),(80,8458710699116307488826641302667268),(81,117656066515035),(82,1769983380348436484),(83,314470321617993996908305301508),(84,6044472531907621290990120114536492),(85,8670938105673846022313),(87,12483264570),(88,96725281468821115693760544),(89,14363041861),(90,11275305000),(91,4650225383843259146541341885613914619860656174),(92,106663500783765),(93,2089085),(94,9408803340831062720633),(95,15436021862),(96,130307833036972),(100,1697915887149228064),(101,3456788386330035060783271328283228950782746628),(102,14362312790),(103,1053911040402087992),(104,1015880),(105,15638249640),(106,129206911991972),(107,10201530392),(108,1144006672785547321),(109,17046683772),(111,14228062292),(112,15436054630),(113,14228095060),(116,10201563160),(117,1015928),(118,148936142239307987193240862386188260997158778335796587739878842398),(119,15385584417071430459482),(120,12214829110),(122,2105598),(123,7896044225445879554105),(124,1747438439814627332),(125,381130541694002607626079833437507380379652),(126,69824827285529),(127,4464440851152175808532),(128,1769956437951479812),(129,117110606209177),(130,15704490090),(131,14362280022),(132,13135522991189992603693),(133,983112),(134,1015813),(135,11437819095294492999718),(136,1783467236833591300),(137,1823999633479925764),(138,118788768238326778845134852),(139,128656082157658),(140,12618716978384657678358),(141,13758865594),(142,102263105224767),(143,13135522991189589860384),(144,15435874389),(145,572023677156548664),(146,837769594772881471),(147,15503646873),(148,14228602938),(149,12214796342),(150,3080316),(151,1053968765165731951),(152,873801142919979098),(153,1540281106178695193),(154,139652339040351),(155,15705210986),(156,11437819095297446346855),(157,1805985234970443780),(158,1787979085415464964),(159,14228570166),(160,117661972267091),(161,139650191556671),(162,10201563169),(164,17047388286),(166,13209012799739687567430),(167,2089172),(168,7047502999208993161364),(169,102266796212287),(170,8458710699116307488826642309414916),(171,220457316237342),(174,1270064574820999191),(175,15704457322),(179,69825900961833),(180,983045),(183,103366643802266),(184,17046683768),(188,11275272232),(190,101717040758936),(192,38387342839900000867311641),(198,7858884998530018492440),(199,1751948089373245444),(201,23892107332),(208,11476992165),(212,14363041988),(218,139650191523903),(224,66524614721561),(228,69825901027375),(229,12483231802),(230,117110606323865),(234,11438017253677828890665),(236,69787045954245099477025600059384102916),(240,195720318099523),(242,4686036004053235204121),(243,1261048030589820950),(244,213860246470686),(249,215509513912350),(255,1787965338231652356),(259,1769950939722170372),(260,819747502031044756),(264,122609909481630),(269,1342130966160039973),(270,13355929156956256428111),(274,14362280031),(280,1711484419116605548),(284,122059347935322),(285,14899822682),(286,1441211807900737568),(295,1765463286570541102),(296,127008022913193),(300,8486470648442867957913),(301,128653061865529),(305,96725281459813916304801824),(310,58639949758828816805052564),(313,23576045938027306682605589),(315,9445795942808659009704),(319,118209782341785),(320,2804103279580172009500),(322,84629271813875194875027476),(323,122609976328282),(325,129207046168727),(326,1369121227842879528),(331,107605835413450544845873187),(344,1711496515489341500),(345,421968579764902911211131952977571412688920),(346,11437445227251558137903),(349,314460346836157933512206548996),(360,12215189561),(373,113813078171738),(375,227054654545955),(377,14899429466),(382,14353287334229588009006),(383,195720251023433),(392,544982289659535380),(393,1040449725450018969),(396,129205166891098),(397,129206911991992),(400,7343049355335212795869379200303146),(404,215509514051639),(407,233659576410150),(412,13691756731),(415,693330445517359368271074369544),(424,572023680512254008),(429,1765453939111059511),(430,544996034964029478),(432,1720444883556589615),(433,210015244214303),(441,167680758104094),(443,76774685589762095054790713),(444,7896044233142460948537),(460,229252805451826),(475,11953868503918762827842),(477,13691822274),(478,7342970121430263846237767754678306),(482,117110270623897),(483,1720477324451766382),(485,69827109027895),(495,1148544913002422431),(503,107599083981698902085959684),(507,210015244501039),(519,1486240109874995269),(526,129205167038633),(528,1513254010252525640),(534,69293758047160790948467845551450456068),(537,139650460467263),(550,37479504587904174327562244),(557,14027440332),(564,1751970081485447198),(565,5679758057314288937383070208851993),(568,14757800630218742456355),(571,118210252169369),(599,25233924121),(638,210015244476447),(639,38388006886666652814245892),(644,1144030862041391195),(645,117661972283475),(650,8120844338),(652,1144014369366941753),(656,1058448729051619482),(664,8388976681),(669,23891640325),(708,69827109249083),(730,572004986129989654),(732,15503892629),(748,126458065297510),(786,4686036004055584063548),(787,23576857594774246886965252),(795,3136297798593279148036),(812,195720318197843),(813,3547457),(816,22972025741072761161400324),(857,118761551577250),(858,100616656674964),(865,3416379),(872,27985068082),(873,1053944575775555645),(875,3449143),(880,59485123284244520890231058257175265284),(886,14430150809),(891,38387342839901100647579680),(894,3252549),(903,3187019),(904,1540278906819895327),(916,129206912041109),(926,4685954936513512472608),(927,1720571878760570959),(929,3514721),(933,3449189),(943,3416427),(947,229253677768739),(957,195720317870121),(963,101166345371796),(970,563016481123041336),(983,8560329694978141315230),(985,15436701895),(986,188022595969046),(1015,108208232837426736717086790),(1018,1720477324451766366),(1022,4686036004056456814651),(1030,210015244501051),(1046,188022595969094),(1060,1711563583819587691),(1066,25636626463),(1147,100066833408057),(1148,195721459228708),(1150,66525956866098),(1161,3383607),(1168,93695551328666912121307177),(1173,3481959),(1179,1144036913717919918),(1192,8121057316),(1195,13209409044479287640143),(1207,3383679),(1209,69827109437495),(1211,3416405),(1217,27918278712),(1222,210015244476478),(1226,3416445),(1228,1040453574143271062),(1238,210015244443679),(1242,210015244378174),(1243,1144036913717887150),(1247,3186971),(1248,3449209),(1252,3514649),(1255,2916357),(1256,3416421),(1257,572023680512278584),(1261,1720568580225490976),(1266,113262516822174),(1268,127005875314838),(1272,210015244443710),(1276,1148544913472184495),(1283,3383639),(1285,4685936913318104604734),(1286,210015244501047),(1289,1720444883825385559),(1292,186931338715141),(1299,131400163336254),(1302,69827109306430),(1303,11806195463340117188633),(1312,8120729636),(1313,195720318197833),(1319,1441211808303480877),(1324,12348530725),(1329,1441185969377484837),(1333,1040435979876753577),(1345,1720571878760570927),(1352,1612349146650828841),(1369,101167352037439),(1382,1540282755446251587),(1390,69827109437531),(1401,210015244181535),(1402,115463853326510728799469615),(1421,195720250761257),(1427,11437553315291949621270),(1431,968378385838825625),(1452,2916429),(1466,94902890714777103783714842),(1472,846835010684043062270151082008),(1473,15384863813639971684378),(1479,11806479191216354689049),(1480,208915598368813),(1483,195721458720809),(1484,193520355352608),(1495,1540282755446284355),(1496,1663173),(1501,11806488233050225582105),(1523,115465624470716807497236583),(1533,1720444883825385534),(1535,117110606332057),(1542,544987785875390520),(1544,544985588529823794),(1547,69521425950597087189459097),(1550,68727597793340),(1551,208915598770235),(1560,1486237360290619461),(1562,117109331099801),(1568,544968544220545055),(1574,69827109281854),(1575,25502392365),(1585,1671365),(1586,210015244574799),(1588,572017632728506441),(1589,118209782268057),(1594,11437553315291949621286),(1600,842274297670394025),(1602,1441220604195168281),(1608,572025879401316411),(1614,572025879535648827),(1624,7896134314482937823383),(1626,8121057348),(1633,130306423758996),(1642,1612347497383387183),(1648,116558635663509),(1668,8523364145386782736542),(1669,127006345191593),(1688,1612347497383321641),(1696,139652204839037),(1703,1801489330850717719),(1710,139651869827258),(1715,206720401080441),(1719,4686035996356653686809),(1724,873803341943267476),(1730,103365435662484),(1738,116560447381558),(1758,128657088553066),(1778,117661972275286),(1825,14228103240),(1831,92369178271801),(1832,229260523446379)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2454559 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xe64019821b1481 0xd406586c10d46 0x31d4593806d02ae 0x26344da8bfb06c6) (w 0x1e04361896f1226 0xa540e485f10f06 0x2bc06d80f1024a 0x282019c10d01c2)) (q (w 0x22b443a8b9715e6 0x1e2449588a51112 0x27444e7878112de 0x55201ac5f10f06) (w 0x189a01cc9951722 0xd8c14a8af509ea 0x224c02b84db09ba 0x24ac4ca8b910072))) (q (q (w 0x1e04489896f0f12 0x17c43c189d1139e 0x40421c835a8073 0x13745cb8a911242) (w 0x221c3f7829509b6 0xd401c88e91136 0x1e0448987891256 0x17c43c189d1139e)) (q (w 0x121c0098033005e 0x24ac0aa81288027 0x161c3c0896f0f12 0x1e0c4ca8231005f) (w 0x27444e785d90292 0xce00985f10f06 0x31940f9811d0229 0x25bc32d836106c6)))) (q (q (q (w 0x38c2f787810f1a 0x43407080af01b6 0x282009c0130066 0x273c00988a1135a) (w 0x1e0c4e8899500ea 0x1e044b787891256 0x1d44e781550be2 0x24ac3c189d1132a)) (q (w 0x17c43c0896f0f12 0x229419681228067 0x5745ba40338066 0x150c24885e9031e) (w 0x93c0f983d312ae 0x22f201ac9bf0696 0x2e3c6068b81079a 0x29407c868b006a))) (q (q (w 0x132c04d84dd1882 0x1b0c19688d70fd2 0x1e0450387891256 0x307c5ac878d0cb6) (w 0x1e0c4e8899500ea 0x22b400988e90be2 0x4d440640338066 0x36c2f8878112de)) (q (w 0x4e0098033015e 0x28ba019ca190f99 0x290c44e4035869a 0x2ec0094039913e) (w 0x16e376804880af 0x38400980870146 0x1f4044406d80ae 0x434078815319aa))))) (q (q (q (q (w 0xdcc1314071815e 0xa94193803500b2 0xb9429a821d0356 0x24ac32d807100ba) (w 0x132406489d10ebe 0x17cc3c187890f1a 0x2bc0708087017a 0x78c009802b020a)) (q (w 0x15c036814501d2 0x105404e8028806b 0x32d44a888fd159a 0x119c27387b5099a) (w 0xac04380cd00de 0x17c43c08a07016a 0x11e28d80468053 0x78404b84cd0039))) (q (q (w 0x12c02381e7050a 0x2c6c264805d043a 0x274408680870052 0x1d0c4e487830ebe) (w 0x1e244958d310f16 0x2d4070802b020a 0x4b43c089130272 0xd403680e9028a)) (q (w 0x4e02b801301c2 0x9a00ec4d710c5 0x14940094027989e 0x279405c8d788053) (w 0xd623b8c6b03b6 0x313c26d85a509fd 0x11e45683c70fea 0x1340238029019d)))) (q (q (q (w 0x14ec30783270da6 0x1e044e8899512de 0xa404185f10f06 0xabc07d404b8026) (w 0x313c42a84db007e 0x227443a885f008e 0x1e044b78c1f115a 0x274429d878b1392)) (q (w 0x265430781470da6 0xa404185f10f06 0x11e243804b0dda 0x2744025c0b30a65) (w 0x11c026c5f30f06 0xe2023c0290106 0x27444ca860f065a 0xa402389830106))) (q (q (w 0x4ec6a740298176 0x3e415d808a8073 0x15e09a8a2c808f 0x41408482ff008d) (w 0x43442a807d0a4a 0x47400980db136a 0x1e3432d878313a2 0x3442f8878112de)) (q (w 0x11e01480af01b6 0x15a413780910b5d 0x61c1c54059860a 0x16453181110656) (w 0x7fc1e2876901d2 0x38c14e81ab040e 0x304429a83b1075a 0xac08285331486)))))) (q (q (q (q (q (w 0xdc30c810d0a7a 0x119c1778a070ebe 0x1e3432d802d019a 0x1e04043878313a2) (w 0xe3a016c0d10be2 0x129403e8077028a 0x43c35981530212 0x41408685290a4e)) (q (w 0x1e0448989d1019a 0x117c071878d0cb6 0x3c414a87830da2 0x17c4043802b015e) (w 0x3c414a80871822 0x2bc0098047005a 0x1ff442f40138052 0x96c16f886910e2))) (q (q (w 0x4c05580830dda 0x6dc00b80628053 0x5e0e683c50236 0x21c442f858910c9) (w 0x4c014801705be 0x5cc3d98238802f 0x394143837f0942 0x72014c27f08ee)) (q (w 0x5c009802905be 0x25dc019802e8053 0x17bc3c189950462 0x5c01485d91a82) (w 0xcbc3c440178996 0x6ec1bf85ef00f2 0x38413f8c6b08ee 0x5c00982df01d2)))) (q (q (q (w 0x5c06d811d00ae 0x357449b8c16802f 0x96413f84770032 0x4a014c0131c9e) (w 0x135c43c402d81ee 0x364014802c805f 0x2d200bc013002e 0xb7443c402985ba)) (q (w 0x4c376807e805b 0x4c16a813e8067 0x11e16a80f0806f 0x1462019c033006d) (w 0x5c019801306ee 0x3944cc8034802f 0x2cbc13f8d5d126e 0x4c16782511c9e))) (q (q (w 0x49c6584033802e 0x27a46ae81770f5e 0xba01ac5571a16 0xeec0d4402f85ba) (w 0x7343c3811b0032 0xa4727802f0186 0x4c1678017006a 0x107c0d440198066)) (q (w 0xce189845a805f 0x177414885250181 0xce2ab80330bca 0x2e4019811b1b09) (w 0x1fc51385270a52 0x3d41bc801311ee 0x6428c8433002e 0x29644a840178026))))) (q (q (q (q (w 0x2ec00b4019983a 0x46c63181a88067 0x21c02481cd0dda 0x132c0234037802e) (w 0xdc00b80870026 0x4c16f80e8802f 0xac2009c033002e 0x4c19383390036)) (q (w 0x5e2f78783132a 0x28b400784e50119 0xc6418f834706da 0xee409840338026) (w 0xce400d8485022e 0xde06181cd0d6a 0xc6429080170065 0x394409b40338026))) (q (q (w 0x350401985ef0f06 0xde1788013006e 0xce400d80831839 0xbc40098bff064e) (w 0x26dc2bb823880af 0x5c191816f063e 0xa0200bc0130632 0xd5414b88f916b2)) (q (w 0xcc46ca813705aa 0x1e044e889130666 0x20c2f78c1d0f06 0xdc02b8149002e) (w 0x214070403783c6 0xabc09380578082 0x1e2449580db01e6 0x11341e540598bde)))) (q (q (q (w 0x290c20b8a4f09b2 0x28b409a86ed01c6 0x164023814301e2 0x1e0c3c689d10cb6) (w 0x4c17d80d10bde 0xde01b80db021a 0x11dc02040598996 0xd1c0a1835514d6)) (q (w 0xdc17880f3189a 0x28201bc05901b6 0x21e446188550a62 0x1e044b787891256) (w 0x17bc3c189d1139e 0xcc4248dbc8083 0x17626b804080b3 0x103c14b85a50779))) (q (q (w 0x1b041aa8a0d12e6 0x1d402881130e2a 0xbec29d853316b2 0x36f4036c1470026) (w 0x10a4034406f9b2a 0x844220827680d3 0x7c6318cc302ea 0x1bb40d48bb10476)) (q (w 0x7e06980c301ea 0x1bb400f80530095 0xdc2f7878313a2 0x5241738058803f) (w 0x17bc3c189d1132a 0x1bc158404b803e 0x17447b801700a6 0x25bc48981490096))))))) (q (q (q (q (q (q (w 0x1e044e889950ebe 0xdc00f85ef0f06 0x1cfc0ec401f8996 0x16646888cf0097) (w 0x230c298816700cd 0x13443e68879005a 0x13f4216402d899e 0x33455989f080cf)) (q (w 0xf143c3819f18d6 0x1e044b780db05ce 0x1be06180290be2 0x50c4f886ed0199) (w 0x1e044b780db00de 0x7c01b80290be2 0x36c079805680df 0xa1c0184057855e))) (q (q (w 0xfdc139403184fe 0x4d408c8311011e 0x15c0188141019a 0x281c0798013055e) (w 0x25bc42a80e301a2 0xacc188403181b6 0x27c44da861f0132 0x2154018814301e2)) (q (w 0x25bc06d80f30092 0x1bc07180d11226 0x1e043c6892b0cb6 0x7c01485f10f12) (w 0x9c471401f806e 0x9e4b788cf1186 0x21a014c0bb003d 0x1782018c01f00b6)))) (q (q (q (w 0x154c661802f03ee 0x30d408185570672 0x1982017c0c30b6e 0x2c6c0688baf0992) (w 0xde273810d016a 0x38401b802f029d 0x1c4426683c10dc2 0x24ac5038299105a)) (q (w 0x1e04368876713a2 0x17cc23387830f12 0x11c0788031019a 0x21c014810d020a) (w 0x4c00f802b002a 0xce40b78008803f 0x542004c01b0632 0xce4031831f018a))) (q (q (w 0x7c20e801b0632 0xbe04180298026 0xc6c163872904d9 0xb94296828b0a56) (w 0xbe265802e8063 0x6201bc2df0101 0x126017804785ca 0x4ec23881970da1)) (q (w 0x14d403a8b590502 0x2654307814713a2 0x1e0c4e889cf00af 0x78c00f80491ace) (w 0x132c243802f08e6 0x16e172831a8093 0x11c00f807f0099 0x3a017c049005e))))) (q (q (q (q (w 0xb9400585210126 0x232c01b88c2808f 0x52201bc01f10c6 0x133c00b802f0066) (w 0x27444e781e3006e 0x12601785ef0f06 0x338409881b30559 0xa1c11d82f305d6)) (q (w 0x27444e78037099e 0x17bc60e8783064e 0xb940058c81001e 0xbc0f1801f0026) (w 0x1452005c0490106 0x1d4007c9510042 0xdc0a3865909be 0x27444ca89cf0c1e))) (q (q (w 0x78c00f8d670f06 0x860248083005e 0x16404089ad004d 0x25bc3c4892b1382) (w 0xcc44ca84df0f02 0x1e0c4e889cf006e 0x2c60e81e30bde 0x124041802f0042)) (q (w 0x3e285800e804f 0x96c19081950501 0x9c29983af12a2 0xcc40288715001e) (w 0xdc0a384cf09be 0x1e0c4e8875f139e 0x8400585ef183a 0x20c01781e3003e)))) (q (q (q (w 0x352005c0bb0092 0xc6419c83230342 0x2c265800f8036 0x2c02e40218026) (w 0x8601081490042 0xcfa013c02d0a11 0x10b443488b5007e 0x22f2016c01f10aa)) (q (w 0x2b40168871012a 0x40424282af0d16 0x2d6402b83ab02fa 0x51c23985330032) (w 0x1e24495878313a2 0x1e2c4e4878112de 0xcc400f8e4f0bea 0x14cc0598487183a))) (q (q (w 0x17d43c189d1139e 0x20c005801f1c9e 0x12c09040198042 0x307419881370082) (w 0x1e2449589c10106 0x27444e7878112de 0x7c72785f50f06 0x27445ac81490016)) (q (w 0x7c72785f50f06 0x6600580210032 0xb6033804511c5 0xc04e80ff076d) (w 0x34c409e806111fa 0x23a443888ef035a 0x1bf4056802d110e 0x3e408882ab0a66)))))) (q (q (q (q (q (w 0x27443af892b12de 0xc9c19881ab0046 0x1e243c084d109a6 0x17d43ca89510f06) (w 0x4c17d84731c9e 0x84041800b003e 0x2c00c80270032 0x4c400840038176)) (q (w 0x2e2dc85290a4e 0x660098029001d 0xcc00b40218996 0x5e26580210292) (w 0xc010c00b0025 0x65419040038996 0x3e4140870f000a 0x52447c823f16b2))) (q (q (w 0x51c041853b026e 0x27443af81e3000b 0xc60e85ef0f06 0xcfa011c0170106) (w 0x121c721803f10aa 0x23c6188566804f 0x37944d6818f08d2 0x3e4345870f004e)) (q (w 0x2c6c0d68b590202 0x23e4299801d00da 0x1d7c09b8149000a 0x27243c0891312de) (w 0x51c4e8853b0f16 0x30742f78783132a 0x393c00b80830006 0x3e2002c01f0046)))) (q (q (q (w 0xcc446588c5008a 0x51c00284d1099e 0x1e044e8896f0a76 0xc2f78c1d0f06) (w 0xe05d80170106 0x26340a180310145 0x38400c80db0026 0x11ac02140058056)) (q (w 0x3a40a284eb099a 0x1a0438b8005016a 0x1d0c541873f05fa 0x1e2c495896f1392) (w 0xb7c2f887890f02 0x11cc00f80e901c2 0x64001802b01b6 0x59407640058a4a))) (q (q (w 0x2a0c0a6873f17f6 0x27443af892b12de 0xd743c187890f02 0xb7c4b985f113a6) (w 0xbec04380db025e 0x41400f80e90026 0x5e00180e1000a 0xb7c06d812f06a1)) (q (w 0x6600f800301d2 0x132406484cd00e5 0x78c08682fb028a 0xb7c2f8878d0cb6) (w 0x5c082801f01d2 0x760018013000a 0x40422683290381 0x43400982fb099a))))) (q (q (q (q (w 0x7c00180e90992 0x2d44958a910b3e 0x17bc00e80c90f12 0x6400a80f1028a) (w 0x4c070801705be 0x14082801f01d2 0x6601080178006 0x26341a38d0b0285)) (q (w 0x2e64053401d81b6 0x4340a28add09d6 0x25bc27e878b0e86 0x3a416f85f10f02) (w 0x2d458d8003003e 0x5c3c0896f003a 0xb7c2f8878313a2 0x6406d801f01d2))) (q (q (w 0x760018005020a 0x4342668b9900e5 0xe2c19380068043 0x18d468483470942) (w 0x47c01084e513f2 0x14a4293820903c6 0x4cc06683df0b72 0x274450387430cb6)) (q (w 0x1e0c3c0878b0f1a 0x540a280f11ace 0x6416f801d0b6e 0xbec0028105002e) (w 0xc00f80e90026 0x11c0a180b0800b 0x8f43bd400783c6 0x2d426c84d501f2)))) (q (q (q (w 0x2dc0f486c5000e 0xb7c08680131506 0x1e24495878313a2 0x131c3c6865b140e) (w 0x25bc0a289db10aa 0x12bc3c587430f02 0x14071801f01d2 0x382003c00301b6)) (q (w 0x131c18c80070a4a 0x4c001800501c6 0x9408f8636800f 0xb7c086814510aa) (w 0x1e0c4e8878d0cb6 0x25bc003810500aa 0x7c07484af0f02 0xc06d800501c6))) (q (q (w 0xc00280e30076 0x5a2002c0eb0007 0xe45c140078006 0x1e8c2da85e90b0e) (w 0xf345058c9109ba 0x1bb4083822513e2 0xd3c196810b09b6 0x1c0e581710996)) (q (w 0x1ea009c003000a 0x1b5c4b78101056a 0x1bc420b858709ba 0x1fc64281e50dea) (w 0x72c1a7812b00ca 0xc002800701ae 0x9946348420802b 0x148c1c6828d00d6)))))))) (q (q (q (q (q (w 0x1d0c32d86c70e32 0x1eac20b85870202 0x27c464884dd0f52 0x540558107044a) (w 0xcb400980d70316 0x78c0e58171069e 0x4e0018007000a 0x5c401e800d1939)) (q (w 0xf1200ac003000a 0x12140ea83ab0326 0x27c43d2874b0dae 0xd3c06186ed020e) (w 0xc0bc81cb02e2 0x1bd43a583ee802f 0x5c06b8bbb1ade 0x4c0bc853102ce))) (q (q (w 0x540b880bf0002 0xc00380050396 0x5626b80de8027 0x5e00180050dda) (w 0x3bc3a987a317cd 0x240af803d001a 0xc00980bf02e2 0x4c1728c81050e)) (q (w 0xe3c12f80b08033 0x1d7c32d86cb0ad2 0x1e8c3d584db0226 0x1bdc5fd81470662) (w 0x2fc0af803d001a 0xc002800702e2 0x6403f81b50012 0x5c06b818b0026)))) (q (q (q (w 0x14265800303c6 0x7cc27a80a88033 0x136c08981010d82 0x2fc002800709ba) (w 0x5c4006803d02be 0x136c027401d8006 0x60427b81470152 0x57c01e800d003a)) (q (w 0x1400380bf02e2 0xbec004801d8006 0x2fc0b385310026 0x640bc82db02e2) (w 0x14001801701ae 0x27a004c0050996 0x30c008810b0632 0xce402d40118006))) (q (q (w 0x1a42b340178036 0x1e8c4ca875f189e 0x3404f8a130e7a 0x136c00b815f007a) (w 0x140038107017e 0x3f426e812b0006 0x4406b82250316 0x5c40098009020e)) (q (w 0x72003c0050006 0x3c298816705b6 0x4406b800702f2 0x41c17d80bf02e2) (w 0x1400180130012 0x1c0018000800f 0x1e26580048003 0x600280bb0002))))) (q (q (q (w 0x1894004c5250079 0x1bb40da8327044a 0x5c4000812717fe 0x36002800305e2) (w 0xabc0c680531921 0x72c0b880f30002 0x17a007c003000a 0x18943c98225094a)) (q (w 0xcb40008053183e 0x4ac0b881cb069e 0xc006800f05a2 0x2c000400d800a) (w 0x2ec00284cb001a 0x94401a400d800a 0x240f2400f8002 0x35c000800f00fe))) (q (q (w 0xc0e58171001a 0x14c0f24009800a 0x4004817905b6 0x72c0b8800d01ae) (w 0x2a004c003000a 0x1400480010996 0x400380868003 0x28003002a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2454559 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3952,(R u1 Z15 1),(R u1 Z15 1)⟩,Z993,Z1883,Z3098⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4043,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1155 71),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3412⟩,⟨(R Z552 u44 44),Z1434,Z2401,Z3651⟩,⟨(R u32 Z745 32),(R Z1585 u96 96),(R u50 Z2760 50),Z3858⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3976,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1035,(R u70 Z1947 70),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z386 1),Z4080,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u90 Z1307 90),(R (R Z2222 u105 105) u123 123),Z3445⟩,⟨(R Z601 u5 5),(R Z1478 u125 125),(R u48 (R u46 Z2450 46) 48),Z3708⟩,⟨(R u65 Z824 65),(R u65 Z1673 65),Z2819,Z3881⟩⟩,⟨⟨⟨Z162,Z3996,Z162,Z162⟩,(R u6 Z1076 6),(R u71 Z1993 71),Z3317⟩,⟨⟨(R u90 Z459 90),Z4114,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1354,(R (R Z2326 u110 110) u125 125),Z3524⟩,⟨(R u46 (R u6 Z648 6) 46),(R u90 Z1525 90),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3760⟩,⟨Z903,Z1746,Z2843,Z3909⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4020 u100 100),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1116 7),(R u57 Z2072 57),Z3353⟩,⟨⟨Z504,Z4139,Z504,Z504⟩,Z1395,(R u46 Z2348 46),Z3589⟩,⟨(R u7 Z703 7),Z1549,Z2703,Z3805⟩,⟨Z950,(R Z1795 u100 100),(R u120 Z2908 120),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3958,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,Z1895,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4063,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1168 32),Z2188,Z3422⟩,⟨Z563,Z1449,Z2422,Z3656⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R u32 Z1609 32) u64 64),(R Z2777 u56 56),Z3862⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3980,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1048,(R u7 Z1962 7),Z3246⟩,⟨⟨(R u65 Z405 65),Z4087,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2265,Z3488⟩,⟨Z616,(R u32 Z1483 32),(R u121 (R u113 Z2529 113) 121),Z3718⟩,⟨(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z1685 65) 113),Z2824,Z3885⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4004,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1089 70),(R u71 Z2000 71),Z3321⟩,⟨⟨Z474,Z4121,Z474,Z474⟩,(R (R Z1372 u89 89) u123 123),(R u48 (R u46 Z2331 46) 48),Z3547⟩,⟨(R u70 Z664 70),(R u32 Z1535 32),(R u113 Z2624 113),Z3776⟩,⟨Z916,Z1751,Z2850,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4026,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1126 7),(R u57 Z2078 57),Z3375⟩,⟨⟨Z519,Z4157,Z519,Z519⟩,(R u90 Z1405 90),(R u48 Z2384 48),Z3598⟩,⟨(R u71 Z714 71),Z1560,(R (R Z2722 u49 49) u61 61),Z3820⟩,⟨Z957,Z1812,(R u57 Z2928 57),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3962,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1006,(R u6 Z1915 6),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4068,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u120 Z1202 120),(R (R Z2195 u44 44) u59 59),Z3432⟩,⟨Z577,(R Z1453 u61 61),(R Z2429 u112 112),Z3663⟩,⟨Z792,(R (R u32 Z1613 32) u64 64),Z2787,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3986,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1057,(R u7 Z1971 7),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z434,(R Z4103 u100 100),Z434,Z434⟩,Z1330,(R (R Z2274 u100 100) u112 112),Z3505⟩,⟨Z625,(R u32 Z1496 32),(R u50 Z2560 50),Z3724⟩,⟨(R Z866 u26 26),(R u50 Z1705 50),(R u120 Z2834 120),Z3898⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4010,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1097 70),Z2005,Z3328⟩,⟨⟨Z481,Z4127,Z481,Z481⟩,(R u32 Z1380 32),(R u46 Z2337 46),Z3559⟩,⟨(R Z682 u110 110),(R u32 Z1539 32),Z2639,Z3784⟩,⟨Z928,Z1760,(R u120 Z2890 120),Z3919⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4031,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1139 71),Z2086,Z3382⟩,⟨⟨Z526,Z4165,Z526,Z526⟩,(R u90 Z1415 90),(R u48 Z2388 48),Z3614⟩,⟨(R u71 Z723 71),Z1575,(R u113 Z2733 113),Z3830⟩,⟨(R Z975 u52 52),(R (R Z1825 u44 44) u52 52),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3970,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1025 u5 5),(R u70 Z1935 70),Z3211⟩,⟨⟨(R u1 Z376 1),Z4075,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1232 57),Z2214,Z3437⟩,⟨Z583,Z1462,(R Z2433 u112 112),Z3690⟩,⟨(R u1 Z804 1),(R u1 Z1649 1),(R Z2804 u114 114),Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3992 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1069 6),(R u7 Z1977 7),(R u120 Z3292 120)⟩,⟨⟨(R u90 Z450 90),(R Z4110 u100 100),(R u90 Z450 90),(R u90 Z450 90)⟩,(R Z1345 u59 59),(R Z2302 u61 61),Z3515⟩,⟨Z633,(R u90 Z1513 90),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3749⟩,⟨(R Z894 u114 114),Z1724,(R u120 Z2838 120),Z3903⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4014,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1103 70),(R Z2034 u56 56),Z3337⟩,⟨⟨Z495,Z4134,Z495,Z495⟩,Z1384,(R u48 (R u46 Z2342 46) 48),Z3577⟩,⟨(R u7 Z694 7),(R u32 Z1544 32),Z2682,Z3791⟩,⟨Z935,Z1783,(R u120 Z2903 120),Z3927⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4037,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),Z2126,Z3388⟩,⟨Z548,(R Z1426 u96 96),Z2394,Z3620⟩,⟨(R u71 Z730 71),(R Z1581 u96 96),(R Z2750 u125 125),Z3839⟩,⟨Z980,Z1869,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3955 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,Z995,Z1886,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z315,Z4045,Z315,Z315⟩,(R u71 Z1156 71),(R (R Z2167 u105 105) u122 122),Z3413⟩,⟨(R Z553 u44 44),Z1436,Z2419,Z3652⟩,⟨(R u48 Z746 48),(R u32 Z1595 32),Z2762,Z3859⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3977,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1039,(R u70 Z1950 70),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z391,Z4081,Z391,Z391⟩,(R u90 Z1312 90),Z2252,Z3446⟩,⟨(R Z602 u5 5),(R (R Z1479 u89 89) u125 125),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3710⟩,⟨(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z1676 65) 113),Z2820,Z3882⟩⟩,⟨⟨⟨Z164,Z3997,Z164,Z164⟩,(R u6 Z1077 6),(R u71 Z1994 71),Z3318⟩,⟨⟨(R u90 Z463 90),Z4117,(R u90 Z463 90),(R u90 Z463 90)⟩,Z1365,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3531⟩,⟨(R u6 Z650 6),(R u90 Z1526 90),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3762⟩,⟨Z905,Z1747,Z2846,Z3910⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4021,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1118 7),(R u57 Z2074 57),Z3359⟩,⟨⟨Z506,Z4153,Z506,Z506⟩,(R Z1399 u26 26),(R u46 Z2354 46),Z3591⟩,⟨(R u7 Z704 7),Z1550,Z2704,Z3816⟩,⟨Z951,Z1800,(R u120 Z2909 120),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3959,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1002,(R Z1901 u69 69),Z3158⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4065 u100 100),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1174 32),(R (R Z2191 u44 44) u59 59),Z3424⟩,⟨Z569,(R Z1450 u61 61),Z2424,Z3658⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R u32 Z1610 32) u64 64),(R u120 Z2781 120),Z3863⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3981,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1051 u69 69),(R u7 Z1965 7),Z3247⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4088,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R Z2270 u100 100) u112 112),Z3491⟩,⟨Z618,(R u32 Z1484 32),(R u121 (R u113 Z2531 113) 121),Z3719⟩,⟨Z845,Z1693,(R Z2829 u56 56),Z3886⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4005,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1091 70),(R u71 Z2002 71),Z3323⟩,⟨⟨Z477,Z4122,Z477,Z477⟩,(R Z1373 u123 123),(R u48 (R u46 Z2332 46) 48),Z3550⟩,⟨(R u70 Z667 70),(R u32 Z1536 32),Z2630,Z3778⟩,⟨Z919,Z1752,Z2858,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4027,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1127 7),(R u57 Z2080 57),Z3376⟩,⟨⟨Z521,Z4159,Z521,Z521⟩,Z1409,(R u48 Z2385 48),Z3602⟩,⟨(R u71 Z717 71),Z1571,(R (R Z2725 u49 49) u61 61),Z3823⟩,⟨Z963,(R (R Z1820 u44 44) u52 52),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3967,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1013,(R u46 (R u6 Z1920 6) 46),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4071,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1210 u96 96),Z2201,Z3433⟩,⟨Z578,(R Z1454 u61 61),(R Z2430 u112 112),Z3665⟩,⟨(R u1 Z795 1),Z1640,Z2788,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3987,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1060 6),(R u7 Z1973 7),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z442 u26 26),(R Z4104 u100 100),(R Z442 u26 26),(R Z442 u26 26)⟩,Z1333,(R (R Z2275 u100 100) u112 112),Z3509⟩,⟨(R Z627 u69 69),(R u32 Z1497 32),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3735⟩,⟨(R u90 Z873 90),(R u50 Z1707 50),(R u120 Z2835 120),Z3900⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4011,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1099 70),Z2011,Z3331⟩,⟨⟨Z484,Z4129,Z484,Z484⟩,(R u32 Z1381 32),(R u46 Z2339 46),Z3572⟩,⟨Z686,(R u32 Z1540 32),(R Z2645 u123 123),Z3786⟩,⟨Z929,Z1763,(R u120 Z2896 120),Z3920⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4033,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1142 71),Z2117,Z3384⟩,⟨⟨Z527,Z4166,Z527,Z527⟩,(R u90 Z1416 90),(R u48 Z2389 48),Z3615⟩,⟨(R u71 Z726 71),Z1576,Z2736,Z3833⟩,⟨(R Z976 u52 52),Z1852,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3973,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1027 u5 5),(R u70 Z1938 70),Z3231⟩,⟨⟨(R u1 Z379 1),Z4076,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1234 57),(R (R Z2217 u105 105) u123 123),Z3439⟩,⟨Z590,Z1468,(R u48 (R u46 Z2437 46) 48),Z3696⟩,⟨(R u1 Z809 1),(R u1 Z1653 1),Z2806,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3993,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1071 6),(R u7 Z1978 7),(R u120 Z3295 120)⟩,⟨⟨Z451,(R Z4111 u100 100),Z451,Z451⟩,(R Z1346 u59 59),Z2317,Z3517⟩,⟨(R u6 Z641 6),(R u90 Z1514 90),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3756⟩,⟨Z898,(R (R Z1742 u100 100) u114 114),(R u120 Z2839 120),Z3904⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4015,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1105,(R (R Z2059 u100 100) u112 112),Z3339⟩,⟨⟨Z496,Z4135,Z496,Z496⟩,(R u32 Z1392 32),(R u48 (R u46 Z2343 46) 48),Z3578⟩,⟨(R u7 Z695 7),Z1545,(R u120 Z2691 120),Z3792⟩,⟨Z939,Z1786,(R u120 Z2905 120),Z3928⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4038,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),(R (R Z2141 u44 44) u58 58),Z3390⟩,⟨(R Z549 u44 44),Z1428,Z2396,Z3625⟩,⟨(R u71 Z732 71),(R Z1582 u96 96),Z2753,Z3840⟩,⟨Z981,(R Z1874 u5 5),Z3095,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3956 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,Z998,Z1889,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4046,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3415⟩,⟨Z557,Z1439,Z2420,Z3653⟩,⟨(R u48 (R u32 Z749 32) 48),(R u32 Z1601 32),(R u50 Z2770 50),Z3860⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3978,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1041,(R Z1952 u110 110),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u65 Z396 65),Z4084,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2253,Z3462⟩,⟨Z610,(R (R Z1480 u89 89) u125 125),(R u121 (R u113 Z2525 113) 121),Z3712⟩,⟨(R u65 Z830 65),(R u65 Z1679 65),Z2821,Z3883⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3998,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1079,(R u71 Z1997 71),Z3319⟩,⟨⟨(R u90 Z466 90),Z4118,(R u90 Z466 90),(R u90 Z466 90)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2328 u105 105) u125 125),Z3545⟩,⟨(R u46 (R u6 Z651 6) 46),(R Z1531 u96 96),(R (R Z2620 u49 49) u59 59),Z3763⟩,⟨Z907,Z1748,Z2847,Z3911⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4022,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1120 7),Z2075,Z3372⟩,⟨⟨Z510,Z4155,Z510,Z510⟩,(R u90 Z1403 90),Z2382,Z3593⟩,⟨(R u7 Z706 7),Z1552,Z2710,Z3817⟩,⟨Z952,Z1803,(R u120 Z2910 120),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3960,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1003,Z1905,(R u46 Z3178 46)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4066,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1186 u56 56),(R (R Z2193 u44 44) u59 59),Z3425⟩,⟨Z574,(R Z1451 u61 61),Z2425,Z3660⟩,⟨(R (R Z789 u96 96) u112 112),(R (R u32 Z1611 32) u64 64),(R u120 Z2782 120),Z3864⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3982,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1053 u69 69),(R u7 Z1967 7),Z3257⟩,⟨⟨Z421,Z4089,Z421,Z421⟩,(R (R u90 Z1321 90) u122 122),(R (R Z2271 u100 100) u112 112),Z3495⟩,⟨Z619,(R u32 Z1485 32),(R u121 (R u113 Z2532 113) 121),Z3721⟩,⟨(R u50 Z849 50),(R u50 Z1696 50),(R Z2830 u56 56),Z3896⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4006,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1093 70),(R u71 Z2003 71),Z3324⟩,⟨⟨Z478,Z4123,Z478,Z478⟩,(R (R Z1374 u89 89) u123 123),(R u48 (R u46 Z2333 46) 48),Z3553⟩,⟨(R u70 Z673 70),(R u32 Z1537 32),(R u113 Z2633 113),Z3780⟩,⟨Z925,Z1754,(R u120 Z2886 120),Z3917⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4029,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1129 7),(R u57 Z2081 57),Z3378⟩,⟨⟨Z522,Z4160,Z522,Z522⟩,Z1410,(R u48 Z2386 48),Z3611⟩,⟨(R u71 Z720 71),Z1572,(R (R Z2726 u49 49) u61 61),Z3824⟩,⟨(R Z973 u52 52),(R (R Z1823 u44 44) u52 52),Z3052,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3968,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1019,(R u46 (R u6 Z1923 6) 46),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z368,Z4072,Z368,Z368⟩,(R u57 Z1229 57),Z2203,Z3434⟩,⟨Z579,Z1456,(R Z2431 u112 112),Z3670⟩,⟨(R u1 Z798 1),(R u1 Z1644 1),(R u120 Z2793 120),Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1063 6),(R u7 Z1974 7),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z446 u26 26),(R Z4107 u100 100),(R Z446 u26 26),(R Z446 u26 26)⟩,Z1336,Z2276,Z3510⟩,⟨(R Z628 u69 69),(R Z1506 u26 26),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3742⟩,⟨(R u90 Z876 90),(R u50 Z1710 50),(R u120 Z2836 120),Z3901⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4012,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1100 70),(R u48 Z2016 48),Z3333⟩,⟨⟨Z490,Z4130,Z490,Z490⟩,(R u32 Z1382 32),(R u48 (R u46 Z2340 46) 48),Z3574⟩,⟨(R u7 Z688 7),(R u32 Z1541 32),(R u120 Z2678 120),Z3787⟩,⟨Z931,Z1768,(R u120 Z2897 120),Z3921⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4034,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1144 71),(R u46 Z2122 46),Z3385⟩,⟨⟨Z532,Z4167,Z532,Z532⟩,(R u90 Z1417 90),(R u48 Z2390 48),Z3616⟩,⟨(R u71 Z727 71),Z1578,(R u113 Z2739 113),Z3835⟩,⟨(R Z977 u52 52),Z1860,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3944⟩⟩⟩,⟨⟨⟨⟨Z35,Z3974,Z35,Z35⟩,Z1032,(R u70 Z1941 70),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z382 1),(R Z4078 u100 100),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1235 57),(R (R Z2219 u105 105) u123 123),Z3441⟩,⟨Z596,(R (R Z1476 u89 89) u125 125),(R u48 (R u46 Z2439 46) 48),Z3703⟩,⟨(R Z814 u49 49),(R Z1661 u49 49),Z2817,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3994,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1073 6),(R u71 Z1988 71),(R u120 Z3301 120)⟩,⟨⟨(R u90 Z453 90),(R Z4112 u100 100),(R u90 Z453 90),(R u90 Z453 90)⟩,(R Z1347 u59 59),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3519⟩,⟨(R u46 (R u6 Z642 6) 46),Z1516,Z2594,Z3758⟩,⟨Z900,(R (R Z1743 u100 100) u114 114),(R u120 Z2840 120),Z3905⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4017,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,(R u57 Z2067 57),Z3341⟩,⟨⟨Z500,Z4137,Z500,Z500⟩,(R u32 Z1393 32),(R u48 (R u46 Z2345 46) 48),Z3579⟩,⟨(R u7 Z697 7),Z1546,(R (R Z2697 u100 100) u114 114),Z3801⟩,⟨Z942,Z1789,(R u120 Z2906 120),Z3929⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4039,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),Z2158,Z3405⟩,⟨(R Z550 u44 44),Z1429,Z2398,Z3635⟩,⟨Z739,(R Z1583 u96 96),(R u50 Z2758 50),Z3841⟩,⟨Z984,(R Z1875 u5 5),Z3096,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3957,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1000,Z1892,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4047,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1163,Z2170,Z3417⟩,⟨Z562,Z1445,Z2421,Z3654⟩,⟨(R u32 Z751 32),(R u32 Z1608 32),(R u50 Z2771 50),Z3861⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3979,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1045,Z1958,Z3245⟩,⟨⟨(R u65 Z399 65),Z4085,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2259,Z3479⟩,⟨Z613,Z1481,(R u121 (R u113 Z2528 113) 121),Z3716⟩,⟨(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z1682 65) 113),Z2823,Z3884⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4003,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1086 70),(R u71 Z1999 71),Z3320⟩,⟨⟨Z469,Z4120,Z469,Z469⟩,(R (R Z1371 u89 89) u123 123),(R u48 (R u46 Z2330 46) 48),Z3546⟩,⟨(R u46 (R u6 Z653 6) 46),Z1534,(R u113 Z2623 113),Z3775⟩,⟨Z913,Z1749,Z2849,Z3912⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4023,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1122 7),(R u57 Z2076 57),Z3373⟩,⟨⟨Z516,Z4156,Z516,Z516⟩,(R u90 Z1404 90),(R u48 Z2383 48),Z3596⟩,⟨Z709,Z1553,(R (R Z2721 u49 49) u61 61),Z3818⟩,⟨Z954,Z1806,(R u120 Z2911 120),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3961,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1004,(R u6 Z1912 6),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4067,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u120 Z1196 120),(R (R Z2194 u44 44) u59 59),Z3427⟩,⟨Z575,(R Z1452 u61 61),Z2427,Z3661⟩,⟨(R (R Z790 u96 96) u112 112),(R (R u32 Z1612 32) u64 64),(R u120 Z2783 120),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3985,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1055 u69 69),(R u7 Z1968 7),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z425,(R Z4102 u100 100),Z425,Z425⟩,Z1322,(R Z2272 u112 112),Z3501⟩,⟨Z622,Z1490,(R (R u113 Z2537 113) u114 114),Z3722⟩,⟨(R u50 Z858 50),(R u50 Z1701 50),(R Z2831 u56 56),Z3897⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4009,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1095 70),(R u71 Z2004 71),Z3327⟩,⟨⟨Z480,Z4126,Z480,Z480⟩,Z1375,(R u46 Z2335 46),Z3557⟩,⟨(R u70 Z676 70),(R u32 Z1538 32),(R u113 Z2636 113),Z3782⟩,⟨Z926,Z1757,(R u120 Z2887 120),Z3918⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4030,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1130 7),(R u57 Z2083 57),Z3380⟩,⟨⟨Z525,Z4161,Z525,Z525⟩,Z1411,(R u48 Z2387 48),Z3613⟩,⟨(R u71 Z721 71),Z1573,(R u113 Z2727 113),Z3825⟩,⟨(R Z974 u52 52),(R (R Z1824 u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3969,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1022,(R u46 (R u6 Z1925 6) 46),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u1 Z370 1),Z4074,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1231 57),Z2205,Z3436⟩,⟨Z580,Z1457,(R Z2432 u112 112),Z3689⟩,⟨(R u1 Z800 1),(R u1 Z1647 1),(R u120 Z2794 120),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3991 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1067 6),(R u7 Z1976 7),Z3291⟩,⟨⟨(R Z447 u26 26),(R Z4108 u100 100),(R Z447 u26 26),(R Z447 u26 26)⟩,(R Z1344 u59 59),(R u46 Z2285 46),Z3512⟩,⟨(R Z630 u69 69),(R u90 Z1512 90),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3746⟩,⟨(R u90 Z882 90),Z1715,(R u120 Z2837 120),Z3902⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4013,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1102 70),(R u48 Z2022 48),Z3335⟩,⟨⟨Z493,Z4131,Z493,Z493⟩,Z1383,(R u48 (R u46 Z2341 46) 48),Z3575⟩,⟨(R u7 Z691 7),(R u32 Z1543 32),(R u120 Z2680 120),Z3789⟩,⟨Z933,Z1772,(R u120 Z2902 120),Z3922⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4036 u100 100),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1146 71),(R u46 Z2124 46),Z3386⟩,⟨Z533,Z1421,(R u48 Z2392 48),Z3619⟩,⟨(R u71 Z729 71),Z1579,(R u113 Z2745 113),Z3837⟩,⟨Z978,Z1866,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3975,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1034,(R u70 Z1944 70),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z383 1),Z4079,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1237 u26 26),(R (R Z2220 u105 105) u123 123),Z3443⟩,⟨Z599,(R (R Z1477 u89 89) u125 125),(R u48 Z2444 48),Z3707⟩,⟨(R u65 Z821 65),(R u65 Z1670 65),Z2818,Z3880⟩⟩,⟨⟨⟨Z161,Z3995,Z161,Z161⟩,(R u6 Z1074 6),(R u71 Z1991 71),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u90 Z457 90),Z4113,(R u90 Z457 90),(R u90 Z457 90)⟩,(R Z1348 u59 59),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3522⟩,⟨(R u6 Z647 6),Z1517,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3759⟩,⟨Z902,(R Z1744 u114 114),(R u120 Z2841 120),Z3906⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4018,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1113 7),(R u57 Z2070 57),Z3351⟩,⟨⟨Z503,Z4138,Z503,Z503⟩,(R u32 Z1394 32),(R u46 Z2346 46),Z3581⟩,⟨(R u7 Z700 7),Z1547,Z2700,Z3803⟩,⟨Z947,(R Z1794 u100 100),(R u120 Z2907 120),Z3930⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4042,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3408⟩,⟨(R Z551 u44 44),Z1431,Z2399,Z3642⟩,⟨(R u32 Z742 32),(R Z1584 u96 96),(R u50 Z2759 50),Z3854⟩,⟨Z986,Z1880,Z3097,Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
