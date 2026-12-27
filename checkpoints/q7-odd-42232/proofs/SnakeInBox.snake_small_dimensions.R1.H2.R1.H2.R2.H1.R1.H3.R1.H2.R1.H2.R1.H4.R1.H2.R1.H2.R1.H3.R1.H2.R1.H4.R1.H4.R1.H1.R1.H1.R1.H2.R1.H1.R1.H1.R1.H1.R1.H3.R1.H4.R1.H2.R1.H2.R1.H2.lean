import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2474100 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 136351925076026) (lf 548883) (lf 548883)) (lf 129204227498147) (lf 630853) (lf 132507192058031)) (node (lf 270353) (lf 3691405331) (lf 136903761928345) (lf 69826438225983)) (node (lf 50031738724379) (lf 1548475) (lf 123709958062240) (lf 3195211)) (node (lf 6644097059) (lf 630853) (lf 61030076801067) (lf 16107233392))) (node (node (node (lf 565253) (lf 138553095848026) (lf 565253) (lf 565253)) (lf 11879686315) (lf 7449731143) (lf 1974385)) (node (lf 10403111059) (lf 134153036513444) (lf 999919527894007962) (lf 3227907)) (node (lf 4093878299) (lf 69823216705591) (lf 15504007331) (lf 3342703)) (node (lf 1368103) (lf 127007083520195) (lf 1071985919098699946) (lf 15033573472))) (node (node (node (lf 79790579942186610048679940) (lf 139653681234026) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243495) (lf 62127843418185) (lf 8892402629997261095088)) (node (lf 30238650343447) (lf 104465887019174) (lf 1826911) (lf 3293455)) (node (lf 4228112407) (lf 140200551866527) (lf 60480052543526) (lf 13422362629)) (node (lf 127005875314855) (lf 128107132035269) (lf 132507057873101) (lf 128653061865496))) (node (node (lf 253969) (lf 62125695688745) (lf 8265082710607389065360) (lf 2039929)) (node (lf 252215324504653832) (lf 279256166205571098) (lf 123710025195679) (lf 3162411)) (node (lf 10805829789) (lf 6644342851) (lf 132506789404841) (lf 17046741118)) (node (lf 252227970163572744) (lf 113813212455107) (lf 69826572574799) (lf 102266795671606)))) (node (node (node (node (lf 1597573) (lf 123158724870216) (lf 1597573) (lf 1597573)) (lf 129205167055019) (lf 15906480331) (lf 131407411994831)) (node (lf 1319057) (lf 1532083) (lf 136354006106264) (lf 69826371108926)) (node (lf 10404368998033204142098) (lf 12685107373) (lf 1859683) (lf 3178833)) (node (lf 11476983971) (lf 112163408068740) (lf 486447590205374506) (lf 17046683655))) (node (node (node (lf 1613957) (lf 131956428636256) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 14966989007) (lf 508967238280806448)) (node (lf 7748434236364146507923) (lf 134153036398740) (lf 1024091) (lf 3227913)) (node (lf 499741) (lf 69823216672799) (lf 7315677221) (lf 1105925)) (node (lf 56628540153895) (lf 1035937878814244998) (lf 8389501035) (lf 16643981329))) (node (node (node (lf 7379382255801213173892) (lf 138555109113976) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702699) (lf 101553901283135817486237712) (lf 811059)) (node (lf 3691241495) (lf 855784546461073558) (lf 69825498701903) (lf 3277077)) (node (lf 10805829783) (lf 12819341489) (lf 131407277777095) (lf 15033171973)) (node (lf 127005875364007) (lf 128107132035209) (lf 139104396091597) (lf 139648178307096))) (node (node (lf 9961593105864873607174) (lf 11879702701) (lf 14698569923) (lf 16712106200)) (node (lf 119307280507029) (lf 105016045559963) (lf 140202699612319) (lf 3178809)) (node (lf 15100813471) (lf 13356277955) (lf 136905372803273) (lf 11275395112)) (node (lf 128104984289445) (lf 129207314784459) (lf 69826438324303) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 136352864600136) (lf 1335443) (lf 1335443)) (lf 1053944579064422562) (lf 1062963875027697860) (lf 140203773452495)) (node (lf 1543675923) (lf 12282388643) (lf 51683154018330) (lf 17114579134)) (node (lf 120409073885339) (lf 1548461) (lf 811043) (lf 3342685)) (node (lf 2751766563) (lf 56629748359235) (lf 130307900334283) (lf 11274616849))) (node (node (node (lf 319495) (lf 128658296356966) (lf 319495) (lf 319495)) (lf 15906218149) (lf 16040714443) (lf 132507192074449)) (node (lf 1946361877) (lf 30239992635415) (lf 794701) (lf 3244301)) (node (lf 10805813397) (lf 12819325087) (lf 7248560164) (lf 1187973)) (node (lf 88858040197222780681601030) (lf 40136872591368) (lf 8389533805) (lf 17046839422))) (node (node (lf 630801) (lf 11745452199) (lf 132505178595533) (lf 2007219)) (node (lf 100615985504407) (lf 66524279021593) (lf 6376087583) (lf 3211553)) (node (lf 12819095707) (lf 104466222547104) (lf 1071984270166999238) (lf 15704342533)) (node (lf 8486322024707295297670) (lf 8560262138234951729288) (lf 1135037413930401964) (lf 119858042454056))) (node (node (lf 1302663) (lf 11879686313) (lf 6375923735) (lf 8389500989)) (node (lf 119307280490633) (lf 855787295844221082) (lf 1843297) (lf 3277117)) (node (lf 15100813465) (lf 14161600707) (lf 1117024664621465800) (lf 13422878792)) (node (lf 1044931881915957384) (lf 129207314768067) (lf 110620845065368920025317422) (lf 138550679928886)))) (node (node (node (node (lf 1089541) (lf 126458467762266) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 7449747535) (lf 8855513644349823500462)) (node (lf 225194276496244755) (lf 12013838485) (lf 122060489244874) (lf 3162371)) (node (lf 120409073868947) (lf 16980091037) (lf 7181459523) (lf 3342701)) (node (lf 11342749859) (lf 6912794691) (lf 1071986469458690250) (lf 13422362641))) (node (node (node (lf 1368199) (lf 139653412798566) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 8781650092566125297862) (lf 132507057856689)) (node (lf 10537345173) (lf 252231819058266134) (lf 8389402653) (lf 3162383)) (node (lf 4228128799) (lf 17114325175) (lf 1892455) (lf 12214255621)) (node (lf 100616656707747) (lf 128107132035271) (lf 8389501005) (lf 109961363914776))) (node (node (lf 1417373) (lf 16040452263) (lf 123709085556937) (lf 134155586912434)) (node (lf 1253401) (lf 34638576115755) (lf 8523603999) (lf 3309861)) (node (lf 14966841503) (lf 12752126112) (lf 1071984270166769830) (lf 16644087928)) (node (lf 26940786647049) (lf 58829979639883) (lf 69826572574827) (lf 131952670539816))) (node (node (lf 1695903) (lf 8855234388183685070992) (lf 6308806678) (lf 16980541628)) (node (lf 972865490711134344) (lf 1548349) (lf 123710025113761) (lf 3162439)) (node (lf 2885984291) (lf 1613893) (lf 1117024664621220008) (lf 15436144742)) (node (lf 10994736874783114616866) (lf 5167996997) (lf 132507192090831) (lf 123157785346106))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138550948364346) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 893005) (lf 140203907735759)) (node (lf 401425) (lf 3959840803) (lf 136354476007624) (lf 8523726942)) (node (lf 32437673615379) (lf 12685107373) (lf 123709957996704) (lf 3244363)) (node (lf 11208532131) (lf 112713432342723) (lf 495455339820105802) (lf 16644104312))) (node (node (node (lf 1122437) (lf 139652607492186) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 7449862223) (lf 62129856946257)) (node (lf 14161207443) (lf 134153036513428) (lf 794715) (lf 3350935)) (node (lf 2214830101) (lf 69823216705583) (lf 15772442819) (lf 3252619)) (node (lf 56627600613411) (lf 127007486189767) (lf 1941613) (lf 15435874321))) (node (node (node (lf 79791760533807327459983364) (lf 136355548954736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449468967) (lf 62128917192781) (lf 1085498367919390896)) (node (lf 2080579607) (lf 104465887019158) (lf 6510338139) (lf 3326223)) (node (lf 6375596055) (lf 140200551833775) (lf 56631426072614) (lf 13422862408)) (node (lf 100617059360931) (lf 128107668906181) (lf 132507057873069) (lf 131951596797976))) (node (node (lf 385041) (lf 62125695672361) (lf 8855378520966094717072) (lf 136905641238745)) (node (lf 252219172996694024) (lf 270248416591036442) (lf 140202833862863) (lf 3309867)) (node (lf 123705863954589) (lf 5033746499) (lf 136904835915977) (lf 1105937)) (node (lf 97318121824421) (lf 120410416455883) (lf 69826572574767) (lf 109963377180726)))) (node (node (node (node (lf 1204359) (lf 126457259802696) (lf 1204359) (lf 1204359)) (lf 129205167022243) (lf 14027432133) (lf 131407411994799)) (node (lf 1450129) (lf 1466531) (lf 1794139) (lf 140203773386943)) (node (lf 102815008792731) (lf 12685107357) (lf 843875) (lf 3211601)) (node (lf 12013854883) (lf 112163609419908) (lf 495454789460115498) (lf 17046757502))) (node (node (node (lf 1105927) (lf 136354475212896) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 16040730831) (lf 62129789599792)) (node (lf 1220629) (lf 1499191) (lf 745501) (lf 3293449)) (node (lf 10805813403) (lf 11732412989545260630046) (lf 6644342821) (lf 1089543)) (node (lf 56628003266595) (lf 1035941177349128326) (lf 7315742797) (lf 16912449553))) (node (node (node (lf 7379454313395251101828) (lf 139654620758136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702695) (lf 101553901350691461298487312) (lf 802866)) (node (lf 84022336846697872777953286) (lf 31339772715033) (lf 69825498701855) (lf 3277079)) (node (lf 12819112095) (lf 12819341473) (lf 131407277777063) (lf 15033475168)) (node (lf 6715398561535624495238) (lf 8560262142083443769540) (lf 139104396091565) (lf 100066832859176))) (node (node (lf 1302673) (lf 11879702697) (lf 14698569875) (lf 136905574121688)) (node (lf 119307817394327) (lf 105015911276699) (lf 1008928926708908190) (lf 3211577)) (node (lf 10805813401) (lf 13624713411) (lf 136905372803241) (lf 12214919222)) (node (lf 792726454291169416) (lf 120410416439491) (lf 69826438324271) (lf 128655075131446)))) (node (node (node (node (lf 1597587) (lf 138551887888456) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 1695823) (lf 140203773452463)) (node (lf 3422724115) (lf 12282388627) (lf 122610245066955) (lf 140203706269886)) (node (lf 102815008776339) (lf 1548445) (lf 7181492323) (lf 3162463)) (node (lf 3020234789) (lf 5302198343) (lf 130307900137643) (lf 12214255633))) (node (node (node (lf 581639) (lf 131956831289446) (lf 581639) (lf 581639)) (lf 15906349229) (lf 14966972615) (lf 132507192074417)) (node (lf 10182728842672787832836) (lf 34638307581975) (lf 1024097) (lf 3260685)) (node (lf 12684861589) (lf 17114325179) (lf 6577225764) (lf 10201636888)) (node (lf 88859811084653856798556166) (lf 43985364631560) (lf 7584194637) (lf 92369177608216))) (node (node (lf 9887797121271134814212) (lf 12819226795) (lf 123709085573321) (lf 1859795)) (node (lf 100615985488019) (lf 1405154423445192728) (lf 69825364451407) (lf 3244321)) (node (lf 14966579355) (lf 12752224432) (lf 1071984270166999206) (lf 15704563818)) (node (lf 1384489) (lf 8560262142083443769480) (lf 1135039063399170220) (lf 123156577386536))) (node (node (lf 1433735) (lf 132503030833321) (lf 770118) (lf 8389492796)) (node (lf 720660063086346376) (lf 855787295844155546) (lf 6510338129) (lf 3277119)) (node (lf 8264866511433774596240) (lf 15235342531) (lf 1117024664621465768) (lf 14630838362)) (node (lf 1044931881915941000) (lf 981897982156300482) (lf 110621361574202983892762670) (lf 139650191573046)))) (node (node (node (node (lf 73733) (lf 128657491050586) (lf 73733) (lf 73733)) (lf 4094042157) (lf 6375989323) (lf 9372026984762365821102)) (node (lf 10134659219) (lf 12684927125) (lf 122060489244826) (lf 3187075)) (node (lf 837756402579759250) (lf 1564735) (lf 7181459491) (lf 3162479)) (node (lf 11611185315) (lf 6912860231) (lf 1071986469458690218) (lf 14630469649))) (node (node (node (lf 1630343) (lf 131957099724906) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 1712209) (lf 132506789224625)) (node (lf 702645114753925252) (lf 279253966913847318) (lf 1024077) (lf 3211535)) (node (lf 6375612447) (lf 17114325167) (lf 56631493189671) (lf 12214902838)) (node (lf 127004935774371) (lf 114912455614601) (lf 8389500973) (lf 119856968712216))) (node (node (lf 1679517) (lf 16040583343) (lf 132505178579145) (lf 16980582645)) (node (lf 18143619768341) (lf 34638576115739) (lf 105785658228184424664121374) (lf 3227943)) (node (lf 1318945) (lf 12617908384) (lf 1071983720075411622) (lf 16912449541)) (node (lf 252227970163589156) (lf 58829979607107) (lf 69826572574823) (lf 136350717116456))) (node (node (lf 1695919) (lf 1466419) (lf 136904298930377) (lf 16980476092)) (node (lf 972865490711117960) (lf 68723570860077) (lf 123709622460577) (lf 3227975)) (node (lf 3422855203) (lf 565315) (lf 1925227) (lf 15704342535)) (node (lf 102816082665643) (lf 630859) (lf 132507192090799) (lf 126456320278586))))) (node (node (node (node (node (lf 1204357) (lf 139650460008506) (lf 1204357) (lf 1204357)) (lf 102816082649251) (lf 14027432139) (lf 140203907735727)) (node (lf 663569) (lf 3959840787) (lf 123159866572952) (lf 8523726910)) (node (lf 50031738740763) (lf 12685107357) (lf 1013431976446263456) (lf 3293515)) (node (lf 11476967587) (lf 918844288368394372) (lf 495455339820105770) (lf 16912449543))) (node (node (node (lf 1220741) (lf 126458870415456) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 14027448523) (lf 62129789829200)) (node (lf 12013756563) (lf 134152365310100) (lf 8389402715) (lf 3178761)) (node (lf 270365) (lf 69823216705567) (lf 15772442787) (lf 3187075)) (node (lf 30239724216359) (lf 127007486173379) (lf 7584194667) (lf 15704342545))) (node (node (node (lf 110512261243017) (lf 138554572243056) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 62128917192777) (lf 1085498367650955440)) (node (lf 3691192343) (lf 100617260679318) (lf 8523620447) (lf 3178773)) (node (lf 6375858207) (lf 140200551833759) (lf 60480052314150) (lf 14630469637)) (node (lf 127005338427555) (lf 128106595131529) (lf 139104127639757) (lf 136349643374616))) (node (node (lf 647185) (lf 11215841098488869093392) (lf 8855446076609906966672) (lf 136905574121688)) (node (lf 252219172996677640) (lf 279255615845777434) (lf 140202833862815) (lf 3178801)) (node (lf 10805829785) (lf 6644359235) (lf 136904835915945) (lf 10201653272)) (node (lf 128104447402149) (lf 129206509478091) (lf 69826438324327) (lf 119858981978166)))) (node (node (node (node (lf 1335431) (lf 128656283091016) (lf 1335431) (lf 1335431)) (lf 837765199746654370) (lf 15906513101) (lf 140203773485263)) (node (lf 1712273) (lf 1466515) (lf 6376087627) (lf 17114710238)) (node (lf 120407194837147) (lf 139100906021037) (lf 876643) (lf 3342673)) (node (lf 8338730055520019054755) (lf 1630279) (lf 131407546245323) (lf 10200743953))) (node (node (node (lf 73735) (lf 138553498501216) (lf 73735) (lf 73735)) (lf 15906250925) (lf 13893198023) (lf 62129655382064)) (node (lf 1677893651) (lf 34638307680295) (lf 8389353549) (lf 3178765)) (node (lf 10537361557) (lf 12819325111) (lf 7315431461) (lf 1106053)) (node (lf 56628540137507) (lf 1646665) (lf 7315742765) (lf 16912621692))) (node (node (node (lf 237585) (lf 139654889193596) (lf 237585) (lf 237585)) (lf 12819243183) (lf 114912858317001) (lf 2007267)) (node (lf 87421443301523) (lf 66524279136297) (lf 6376087631) (lf 3277083)) (node (lf 14966595743) (lf 12819243169) (lf 131407143526599) (lf 15435874309)) (node (lf 8486285992611741450374) (lf 7969930299079227113608) (lf 1135039063399416012) (lf 102265856147496))) (node (node (lf 1433745) (lf 132503030849705) (lf 565269) (lf 16712007896)) (node (lf 88520954912905) (lf 105015911211163) (lf 1144037465621381278) (lf 3309881)) (node (lf 123705863938201) (lf 15235326147) (lf 132506789159081) (lf 12482723847)) (node (lf 1044931881915957412) (lf 129206509461699) (lf 69826438291535) (lf 131953610063926)))) (node (node (node (node (lf 1597603) (lf 139651399532616) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 5436465223) (lf 9372026984762366017742)) (node (lf 1812127763) (lf 12550824099) (lf 122610245066907) (lf 140203706269886)) (node (lf 120407194820755) (lf 2072765) (lf 6913024067) (lf 3318163)) (node (lf 10773096719422698307588) (lf 56630151028807) (lf 131407411962059) (lf 12215001142))) (node (node (node (lf 1122439) (lf 136354877866086) (lf 1122439) (lf 1122439)) (lf 8707709976289488486564) (lf 16040714439) (lf 132507191877809)) (node (lf 10268876947) (lf 279253966913945638) (lf 794653) (lf 3293453)) (node (lf 846764701413228692) (lf 12819292335) (lf 59380205125668) (lf 11274616837)) (node (lf 88859811120685952352403462) (lf 43985364615176) (lf 7584194605) (lf 100065759117336))) (node (node (lf 1286277) (lf 16040452267) (lf 132505178595529) (lf 1859763)) (node (lf 711652314142883974) (lf 1531963) (lf 69825364451359) (lf 3277089)) (node (lf 12819095703) (lf 12752224416) (lf 8781695141208057757862) (lf 16107044869)) (node (lf 31338833174565) (lf 8560262142083443753096) (lf 1957999) (lf 126455112319016))) (node (node (lf 1695879) (lf 16174686381) (lf 770070) (lf 16980541676)) (node (lf 972865490711134356) (lf 846779546229620890) (lf 53332622835744) (lf 3309887)) (node (lf 1335331) (lf 14161633475) (lf 1080992019110232232) (lf 15033491552)) (node (lf 1400875) (lf 1053955576194228418) (lf 132507192090855) (lf 109963645616186)))) (node (node (node (node (lf 172037) (lf 131956025983066) (lf 172037) (lf 172037)) (lf 4094009381) (lf 7449731147) (lf 9372026984762097385646)) (node (lf 10403094675) (lf 16443023509) (lf 122060489179290) (lf 3195139)) (node (lf 981871590655615122) (lf 34638576148527) (lf 15772475619) (lf 3285391)) (node (lf 11611218085) (lf 98531217785703672605851654) (lf 1071986469458493610) (lf 14630920282))) (node (node (node (lf 1122313) (lf 136355146301546) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 53331750412361) (lf 1085498367919587536)) (node (lf 1237015) (lf 279253416822489110) (lf 1024029) (lf 3244303)) (node (lf 2080595991) (lf 17114325151) (lf 61029808136231) (lf 12482723845)) (node (lf 100617059377319) (lf 128107668906183) (lf 110016824881924623630434348) (lf 123155503644696))) (node (node (lf 1679533) (lf 8781505959783715651750) (lf 132506252353741) (lf 2040053)) (node (lf 18143619768329) (lf 279256166205636650) (lf 123710025195727) (lf 3309863)) (node (lf 10625473221738958618640) (lf 4765294659) (lf 136905372803303) (lf 16912523388)) (node (lf 252224121671548936) (lf 12175256455500821782594) (lf 62129856897103) (lf 138549740404776))) (node (node (lf 927837191354318982) (lf 3959873587) (lf 123709622395033) (lf 139104597409980)) (node (lf 1269787) (lf 68723570860061) (lf 123709958062288) (lf 3342663)) (node (lf 2886000675) (lf 5167980613) (lf 61030211084363) (lf 15704580202)) (node (lf 129204361732267) (lf 5436448837) (lf 140203907735783) (lf 128655343566906))))) (node (node (node (node (node (lf 1335429) (lf 119860189937736) (lf 1335429) (lf 1335429)) (lf 129204361715875) (lf 13758980293) (lf 140203773485287)) (node (lf 1187977) (lf 1499315) (lf 136354476007576) (lf 8523595838)) (node (lf 50031738707987) (lf 16980091067) (lf 123709555343520) (lf 3342667)) (node (lf 15235063971) (lf 109964384813188) (lf 495455339819909162) (lf 16912539772))) (node (node (node (lf 1351813) (lf 128657893703776) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 14027448519) (lf 62129789829168)) (node (lf 14161240211) (lf 1098981675118133396) (lf 745549) (lf 3211529)) (node (lf 237589) (lf 69823216672815) (lf 1053968771877191842) (lf 3219847)) (node (lf 56628003282983) (lf 927851487757353094) (lf 68727060930667) (lf 16107044881))) (node (node (node (lf 6198790635083801870468) (lf 139654083887216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4058562945784431853606) (lf 101553310987325458780586000) (lf 1085497268139327664)) (node (lf 3691175955) (lf 104465886920854) (lf 6510338079) (lf 3227925)) (node (lf 10805829787) (lf 9371806279240076607646) (lf 128108608643239) (lf 14630821978)) (node (lf 127005875298467) (lf 128107668971721) (lf 139104127639725) (lf 138548666662936))) (node (node (lf 385055) (lf 11216124826914795126800) (lf 8855446076609906933904) (lf 16712106216)) (node (lf 88520954929301) (lf 105016045559979) (lf 140202699612367) (lf 3211569)) (node (lf 123705863954585) (lf 441393450110713923) (lf 128108608430249) (lf 11274616839)) (node (lf 97318121808009) (lf 120410282221763) (lf 61030076833839) (lf 123157516910646)))) (node (node (node (node (lf 1597575) (lf 131954818023496) (lf 1597575) (lf 1597575)) (lf 1053937981860438178) (lf 15906480325) (lf 140203773485231)) (node (lf 1204243) (lf 12550856883) (lf 6376087579) (lf 17114710206)) (node (lf 120407060603027) (lf 139100906021021) (lf 811075) (lf 3195229)) (node (lf 1351717) (lf 4899528771) (lf 131407546245291) (lf 10201735192))) (node (node (node (lf 188423) (lf 139653010145376) (lf 188423) (lf 188423)) (lf 12684992677) (lf 14966972619) (lf 132507192107241)) (node (lf 1946329107) (lf 34638307680279) (lf 8389353501) (lf 3195149)) (node (lf 12684861595) (lf 12819325103) (lf 7248560196) (lf 1089553)) (node (lf 56628540203047) (lf 43985364631620) (lf 68726792478765) (lf 17046683665))) (node (node (lf 368657) (lf 16040468655) (lf 123709085573325) (lf 2007251)) (node (lf 100615582834835) (lf 66524279136281) (lf 8523604059) (lf 3178785)) (node (lf 10671579287) (lf 12685025441) (lf 131407143297191) (lf 15436128358)) (node (lf 8486322024707362447494) (lf 8560226109437932765320) (lf 1135039063399415980) (lf 109962437656616))) (node (node (lf 1695889) (lf 16174686383) (lf 557076) (lf 2072701)) (node (lf 119307817394325) (lf 855787295844221098) (lf 1144036915530023070) (lf 3178813)) (node (lf 15100813469) (lf 13624729795) (lf 136904835670185) (lf 12483354682)) (node (lf 1044928033423917192) (lf 129207314800843) (lf 69826438291503) (lf 136351656640566)))) (node (node (node (node (lf 873787397950718084) (lf 123159932829786) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234859) (lf 6376005711) (lf 9372026984762366017710)) (node (lf 3422740499) (lf 12550824083) (lf 120410684874907) (lf 140203706269886)) (node (lf 120409073901723) (lf 16980091053) (lf 6913024035) (lf 3195245)) (node (lf 95119098552483) (lf 6912811079) (lf 129207851638955) (lf 12482723857))) (node (node (node (lf 1237127) (lf 138553901154406) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 16040845519) (lf 132507057856721)) (node (lf 10537312403) (lf 279253966913945622) (lf 8389402701) (lf 3326221)) (node (lf 1302559) (lf 12819292319) (lf 7248314404) (lf 11275378728)) (node (lf 96218610196643) (lf 128106595147973) (lf 68727060930605) (lf 102264782405656))) (node (node (lf 1417349) (lf 12819226791) (lf 132506252353743) (lf 1728691)) (node (lf 819742003734659206) (lf 34638710399019) (lf 8523604047) (lf 3227941)) (node (lf 14966579351) (lf 104466222547104) (lf 1044962122311188646) (lf 16107217008)) (node (lf 31339370061861) (lf 1663051) (lf 62129856929895) (lf 128654135607336))) (node (node (lf 1433759) (lf 16174686377) (lf 573462) (lf 139104597409980)) (node (lf 972861642219094152) (lf 855786745484361882) (lf 123710025179297) (lf 3350935)) (node (lf 2617548835) (lf 8338874188302428700867) (lf 1117020816129196200) (lf 15435874311)) (node (lf 10994520702001000833058) (lf 1679437) (lf 140203907735787) (lf 119859250413626)))) (node (node (node (node (lf 303109) (lf 136354072559706) (lf 303109) (lf 303109)) (lf 7315234853) (lf 6375989319) (lf 9372022478413690945710)) (node (lf 14161191059) (lf 103366039732372) (lf 120410617757850) (lf 3219847)) (node (lf 1286173) (lf 34638576148511) (lf 15504007363) (lf 3309935)) (node (lf 774711505958748292) (lf 113812943986883) (lf 1062978719843958954) (lf 15033171985))) (node (node (node (lf 40134926082057) (lf 138554169589866) (lf 40134926082057) (lf 40134926082057)) (lf 4228243499) (lf 62127843434569) (lf 1085498367919587504)) (node (lf 1677910035) (lf 105015642742935) (lf 12839492374438240419868) (lf 3260687)) (node (lf 6375596059) (lf 140200551866543) (lf 60480052543558) (lf 12483338298)) (node (lf 127005338443943) (lf 119311039013061) (lf 139104396091627) (lf 126454038577176))) (node (node (lf 918828892453732484) (lf 1450033) (lf 132506252353737) (lf 2072821)) (node (lf 252219172996694036) (lf 279256166205636634) (lf 140202833862875) (lf 3326247)) (node (lf 10625756950164884652048) (lf 5033730115) (lf 132506789404873) (lf 17046683653)) (node (lf 252227970163589128) (lf 12175328519692063703115) (lf 62129856897071) (lf 139649252048936))) (node (node (lf 139273) (lf 3691405347) (lf 136904298930329) (lf 2089087)) (node (lf 32437539397651) (lf 1423171021246398492) (lf 1013431976446263456) (lf 3162443)) (node (lf 3422871587) (lf 598085) (lf 61030211084331) (lf 16107044871)) (node (lf 102815948431523) (lf 663629) (lf 132507192058063) (lf 131953878499386))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1662427c1c10aad 0x1a2428c36d06d6 0x1c9c35d48538d76 0x215600180690d3a) (w 0xdda42bc1ad035e 0xdfc404485987d6 0x2176190868490b7 0xbc2427c655109d)) (q (w 0x126242fc2890602 0x17a430c3ef09ce 0x14fa2e2c5c70b8a 0x1c9438445c7872e) (w 0x1c9435648638d72 0x219600180530d32 0x219e29183f10b3d 0x150234cc6990005))) (q (q (w 0x1a7c35748698bae 0x1aec435c0530d5f 0x8cc204805e8d77 0x1712436c59b0b42) (w 0x147432c486f861e 0x21ce06282b690e3 0xbc243ac37b0a5d 0x46424d48778662)) (q (w 0xbc40ac849a90f3 0x324063885690f7 0x21fe301868c90fb 0x2092440c409093d) (w 0x14342c548838bae 0x221612d807c8b17 0x221e28685a90b05 0x1682444c65d0cb1)))) (q (q (q (w 0x16942c2488b8bea 0x82c2d0488d8a1a 0x221621a8884911f 0x1a7c34e850f0005) (w 0x224623f86688d3f 0x14ca449c50b0a61 0xc5433b489586fe 0xb1244cc65f112f)) (q (w 0xc541ad489b850e 0x13341cd8472913b 0x1bee39186fa899b 0xe6c23984230a7d) (w 0x22861218684913f 0x1b6a451c65b0ccd 0x142c29946db8e46 0xe561ca853e914b))) (q (q (w 0x19aa453c5db0d09 0xc5c02f48a98cba 0x22ae13b81f0862f 0xb0a456c27706b5) (w 0xccc42f48af850e 0x22ce26086869163 0x22d6010801d08dd 0x199a45bc5fd0d1d)) (q (w 0xa3c16148b98aca 0x22f613b83589177 0x1a0a45fc5e10d05 0x224a460c4730842) (w 0xa2417848c38b62 0x1a1c2118684918b 0x22a62b788a8918f 0x19a2464c5cb00bd))))) (q (q (q (q (w 0x106434148cb8cba 0x233e26484f5119b 0x226a468c25700f9 0x184434648d38382) (w 0x235e262868691ab 0x22ea46cc1c10aa5 0x176c2a048bb865a 0xc4c05d48db8a16)) (q (w 0x150a46ec2a1054a 0x23861cb88df8a16 0x176c471c50b0a7d 0x239e19c88ae91cb) (w 0x2292464c5c91191 0x1d34474c021003e 0x23b62f6868291d7 0x13d2477c3150cf1))) (q (q (w 0xc6c46b48f1888a 0x1a435186c291e7 0x1b0e13b83508d47 0x23d614483010541) (w 0x2332389c7250e25 0x16c433948cd882e 0x23e628985c691ef 0x1bca227c44f0821)) (q (w 0x1a419586bf0e3a 0x23ee2fb868c8de7 0xb1247ec65d0ccd 0x6842a948ff8342) (w 0x16a43a849018a12 0x241619088d69207 0x3e2483c1a10ab5 0x9dc1a9490982e2)))) (q (q (q (w 0x24362ea86829217 0xa8a487c3a30aa1 0x11f42824911862a 0x245619c86909227) (w 0x1a5619d86050d29 0x245e21884250c89 0x17c48cc3190cf1 0x172e33a85cb0b92)) (q (w 0x154a48dc6010c89 0xc5a48ec601038a 0x7040f843178632 0x24860c182a4923f) (w 0x248e1b584070711 0x1c7a37fc7250dfd 0x1a42f886c10e2a 0x249e19c8358924b))) (q (q (w 0xd5a494c39708e5 0x1a62495c31b05f2 0xdfc29746998d36 0x24b625987a08d37) (w 0x192a356c6ad00a5 0x18bc33d492f8a1a 0x24ce1cb85429263 0x11da49ac3390d1d)) (q (w 0x1aec0344937818a 0x1a76393869c8d77 0x143449cc5a50a5d 0x24f617c82a09277) (w 0x19ca49fc27d0c95 0xe0429749418b52 0x150a2d5c50d0b56 0x168c33e49438352)))))) (q (q (q (q (q (w 0xdf61be852e928b 0xa824a3c5e50a81 0x13143414949850e 0x14fa4a6c5d91297) (w 0x149c32c494f8bca 0x254e0e3855692a3 0x1a324aac1c70ab5 0x11ac08d49578baa)) (q (w 0x256e2ec868292b3 0x19d24aec1870cb1 0x31423a495f8cb6 0xdcc1b683ce92c3) (w 0x44009852686e7 0x142c0d6854092c7 0x22c044889c92cb 0x259e28e8598913b))) (q (q (w 0x14ba4b4c1a90a81 0x258c32c496b8b46 0x25be2ea868e92db 0xbba4b8c31b0d1d) (w 0x14944474973851e 0x25d62ed8682911f 0x190a4bbc61d0b31 0x2f423a49798b46)) (q (w 0x25f605e847892f7 0x1a0a4bfc5b10a5d 0x1b540ae49818bca 0x260e03486bf0e3a) (w 0x11da4c2c0bd01e5 0x1af40344987872e 0x262615985448d7b 0x19624c5c39711c5)))) (q (q (q (w 0x11141d7498d851a 0x1754342498f872e 0x264e2fe868c9323 0xeba4cac31b0d09) (w 0x16c434d499786fe 0x181c34649998a16 0x2676052811a9337 0x19624cfc31b06ad)) (q (w 0x11c41d949a1851e 0x269614782c89347 0x11da4d3c50b12fd 0x1c7436549a9817a) (w 0x32e03480cb0d7e 0x1c6a365c38d1351 0xccc34b471b8e4a 0x26ae1b583f49353))) (q (q (w 0x20c235cc7250d71 0xfd24d6c50b0a1a 0xdd624d849d06ea 0x19e24d7c78300f9) (w 0x15ac33349b1860e 0x26d61a286909367 0x19124dbc33b0d1d 0x1a3a4dcc26d0c0a)) (q (w 0x23424ddc605067e 0xdfc40348d18072 0xcdc06882c2937b 0x270620a8472937f) (w 0xe9c21384350c81 0x254e29089529387 0xca44e2c4d90d0d 0x27261cb8478938f))))) (q (q (q (q (w 0xb7a4e5c1c70591 0xb024e6c27d0642 0x1c9437c49cf8382 0x25b6053896c8df3) (w 0x17362e6805d0b9d 0x21b22e7c5a30b35 0x21b617b82ef025e 0x19124e8c50b0a81)) (q (w 0xbe433949d388be 0x275e14482ee93ab 0x1a24ecc20b05dd 0x63c0f9486390c6) (w 0xbcc14a820e93b7 0x181c34b42f385e2 0x277e32e88f493bb 0xbba4f0c20f05dd))) (q (q (w 0x18b24f1c18b0312 0x16c44ea44198832 0x279e02280f293cb 0xad24f4c3070ced) (w 0x1b9a4f5c23b0472 0x99613280530d5e 0x191234ec69d0005 0x19ca357c63f081a)) (q (w 0x133c23946e78b4e 0x14c38a86b493db 0x27be26586868d6b 0x90c15a49f18652) (w 0x130434949f3848a 0x138c34949f58baa 0x27e6260869093ef 0x83a4fdc4df0d21)))) (q (q (q (w 0x1ae403449fd844e 0x27fe10182ee8d73 0x28062e085c300bd 0xd52501c15305e1) (w 0x164c24f4a058256 0x282602280fa940f 0x1662505c3ef0871 0x28361f7851d0c12)) (q (w 0x1262507c65b13d1 0x10ac3234a118c9e 0x16fc33b4a138c7e 0x13f40b88488942b) (w 0x133c3434a178a06 0x286e22683cc9433 0x3e250ec3ef0931 0xa3c4e74a1f808a))) (q (q (w 0x6640ce820e9443 0x248e01489229447 0x67a4d5c4071355 0xa41c5419f804e) (w 0xe1601483848717 0x7321c4c0290711 0xe40e841cd8072 0x35e01b80d683a3)) (q (w 0x73a0e5c0390395 0xdc06a41cf8072 0x221601d888481ab 0x1220b9c08902e5) (w 0xd40234049806a 0x9e60458278808f 0x118a05dc0250175 0x2342324463811a))))))) (q (q (q (q (q (q (w 0x1186046846088cb 0xe1a025c0350095 0xec1d443878052 0xe9e01d83a68753) (w 0x119a1d5c03b0755 0x740594467811a 0x112604284488167 0x102225c0850895)) (q (w 0x6c02140418036 0x10e04284468037 0x6d21cec0330739 0xc40d841b58062) (w 0x6ce01881b28363 0x57a0cac01f0329 0x2040ae415f8102 0x111e28e888a82bb))) (q (q (w 0x2472133c08304cd 0x19744d9488b8a42 0x272e14889ca923b 0x23e2512c65f11dd) (w 0xa444904a278bae 0x25b6052896c9243 0x215a4e1c03b1385 0xbc43e48578062)) (q (w 0xe350800290fb 0x14a350c6b300a5 0x1adc02946b18d62 0x1ace35f806880a7) (w 0x1b82034c6c100d1 0x1c9c38046b78e4a 0x1b06393870e8d7f 0x1aa2370c7270e2d)))) (q (q (q (w 0x1c8c36346a98e46 0x1b5e39186d68d8f 0x1a82001c7230005 0x1c7435946a18e3a) (w 0x1aae38a86aa8d67 0x1a2380c7150e09 0x1bdc36f40698e2a 0x14e37b80528dbf)) (q (w 0x5a01bc037002d 0x1ca400b407580ea 0xae01580168def 0x5a01ac035002d) (w 0xec00b40398072 0x1c603880168077 0x5a039c073002d 0x1dcc00b47058ec6))) (q (q (w 0x1c563b780168e1f 0x5a38bc769002d 0x1d9400b471d8ef2 0x1c963b880168e47) (w 0x5a393c77d002d 0x1e0c00b47298f16 0x1d963ba80168ec7 0x5a3b4c787002d)) (q (w 0x1e0400b476b8ed6 0x2e005807c802f 0x1f2006c00d00f9 0x1cb403e400f801e) (w 0x106016804080fb 0x10200dc02d0035 0x1fc00d402d80fe 0x10601180488037))))) (q (q (q (q (w 0x12a023c023008d 0x6437b40498046 0xae395802a8097 0x1c1201ac0230069) (w 0x1cc403e46f78e5e 0x1c163a3870e80fb 0x1c5a387c73f0e29 0x1d3c38e47158e6e)) (q (w 0x1c7639987228e2f 0x1c9a391c7430e49 0x1d8439447258ea6 0x1ca63ac87628e4f) (w 0x1da2396c74b0ec9 0x1cec3b547318eba 0x5e3ab80168e8f 0x16823abc1931125))) (q (q (w 0xdda3aec599044e 0x158c335476387e2 0xa8c117819e8ecb 0x1d742e94769854a) (w 0x142c325476b8b32 0xec01c855a8edf 0x9c01282a88ee3 0x1dd602d811a8ee7)) (q (w 0x1de638284a50e59 0x8b43bec2210b35 0x3143f2478184f2 0x21c02447838f76) (w 0xaa4145819e8093 0x220c41340878546 0x1e2e28f85508f0f 0x13b2441c15701ad)))) (q (q (q (w 0x1962514c07500e2 0xa92515c5250516 0x13b2516c027004a 0x10dc30e8a2f80ee) (w 0x28ce19086869463 0x28d62d885a91075 0x1c9451bc50d0a5d 0x28ee2d4852e9473)) (q (w 0x28dc4204a3d935a 0x29060a9811a947f 0x28fc521c5a91081 0x251e2898946947f) (w 0x2916219842f06ed 0x832523c55f0aa1 0x1ec21785a10eba 0x292e50085989493))) (q (q (w 0x29361058a010b35 0x632527c1c50ab5 0x5ca528c25504b2 0xfc0f04a53829a) (w 0x16a43f54a5585a2 0xb3c16687b294af 0x1f2c16887b48f67 0x82c43647b38f66)) (q (w 0x10a421983d294b3 0x29760fe859c94b7 0x208a52fc27d0569 0x205a530c82f0986) (w 0x298653084c5099e 0x732531c27d0edd 0xc642e24a658522 0x1d5a18cc6750cf2)))))) (q (q (q (q (q (w 0x343824a678b5a 0x1e763ce800f0016 0x29a6042808109e9 0x1aea535c55d0ccd) (w 0x18aa536c3250646 0x10d41d34a6f84c2 0x29ce19082b694e3 0x6d253ac1a9128d)) (q (w 0x6d60f081df02ee 0x29de0d381a310a9 0x190a53cc5190c95 0x1ddc35d4a7b84ea) (w 0xc943434a7d8f46 0x16f4029871894ff 0x12d4258886a8e33 0x2a0e12f862a9503))) (q (q (w 0x1a12542c5f50aa1 0x145c42a4a878bd6 0x2a2e2e286769513 0x110e2d984430c49) (w 0x77a546c03f0769 0x2c01c4a8f807e 0x5341ab4a91801e 0x1494100859a9527)) (q (w 0x2a5e1bf8536952b 0x76a1b0c3610c95 0x20f211ec23d0486 0x20c0f042438a1a) (w 0xdfc23741e180fe 0x2a6e26284749533 0x209a54ec1890419 0x144434f4a9f8bca)))) (q (q (q (w 0x2a8621084728d3f 0x2252540ca8110a5 0xdfc1d84aa38a16 0xdfc1c683ae954b) (w 0x2aa626b88ec954f 0x19b2460c4d71181 0x158c3364aab8ad2 0x16040fc4aad8902)) (q (w 0x2abe2f288348b03 0x1c52558c00d0e51 0xe4c1d94ab3801a 0x8ec0ef443d887a) (w 0x4f404a8108956b 0xb7c2478686812b 0x4f620284608213 0x19ca247c1a90569))) (q (q (w 0x29ca55bc2fb0b76 0x16ec3ab4a7384fa 0x233421083b28eaf 0xc9419188529573) (w 0x29be2f18a6e9577 0xbec339821705b9 0x2af61d98798842f 0x6a452f4abf871a)) (q (w 0x2b0e0e182c09583 0x127a55cc03f1571 0xfec2484ac582a6 0x21ce1908872958f) (w 0x2b26222812509e9 0x127a562cac50931 0xd941ce4acb9482 0x2b364bd82c286cb))))) (q (q (q (q (w 0x2b3e13185b70c4d 0x11ca568c50b1071 0x101c1c24ad3871e 0x68c2a0438586d6) (w 0x14f423941a38a2e 0xbec2db867295ab 0x12e425b86ac95af 0x2b6e131862c95b3)) (q (w 0xa445614add8b6e 0x173e2e7862c9587 0x38a0bec17d03f1 0x14c38649a39346) (w 0x2b86289864a95bf 0x1a1200dc6a50035 0xbc23b4ae38bb2 0xdfc49d4ae58066))) (q (q (w 0x2ba62f1868495cf 0x20c3154aeb8646 0x2ac2374aed810a 0x2bc6384804295df) (w 0xe9a579c97b01f1 0x192a57ac36f085a 0x2a9257bc8530d3e 0x12bc5364af9807e)) (q (w 0x15fc3424afb895a 0x16c43ec457f85ba 0x2bfe1ce847695fb 0x2082580c17106a9) (w 0x5c407d4b03899e 0x2c1e22e8506960b 0x1e62584c4d30d05 0x2c2e042807f076a)))) (q (q (q (w 0x23b2586c5f50aa5 0x3c01b4b0f89a6 0x144c4344b11801a 0xe3e1c7847690d3) (w 0x2c4e15b82410571 0x107c58ac14510a5 0x147c2908724962f 0x2c6e12088da9633)) (q (w 0x10a58bc86b162d 0x1ae438483ff09e6 0x5142d88aed0c4a 0xe5c01986851636) (w 0x2c6e2ed8683083e 0x14fa58bc033162d 0x2c6e28585db1636 0x126a542c51d1509))) (q (q (w 0x2c3964b1d8c9e 0x27f258fc7a1001a 0x27f646282f504a6 0xbda590c14709fd) (w 0x141a591c2f1044a 0xda41d54b2588be 0xe641cd8854964f 0x16c02c85d09653)) (q (w 0x2cb618a87729657 0x3440794b2f8ca2 0x2cc6012802302ca 0x1d2a599c65111dd) (w 0x2ccc3988b358966 0x2cde00280070012 0x219259cc5b1002d 0x19aa59dc38106f6)))))))) (q (q (q (q (q (q (q (w 0x1a42335c4810ade 0x181c3474b3d8666 0x2d064cc8016967f 0x2c125a1cb1b0e2d) (w 0x2d0438b4b4588fe 0xb2c39b88b9123a 0x11fc23d871d0e86 0x1944143873b1196)) (q (w 0x245978731166e 0x1d82597c005000e 0xc6c19084c10d22 0x1cfc13d82b712c2) (w 0xa1c39d80c50512 0x2d143994b2f965e 0x2cdc0128023165e 0x2cde5a18016965f))) (q (q (w 0x2d0628785110d31 0x15442ab86010395 0x2d1624d87049687 0x1d4c5a3c513127d) (w 0x1a3c2fe85f70e2e 0x1418d83210ec2 0xa2439f8009000e 0x1c725a4c2870e76)) (q (w 0x5340798b4b92c2 0x1c00280250046 0xada0a6c4c10012 0x1ca413d80c5059e) (w 0x240038005165e 0x1814301807c8e53 0x1ccc079834b0d1e 0x14441814d0e52)))) (q (q (q (w 0x19443b980250046 0x5365a482870e76 0x1814301833d00f9 0x5360a686910d1a) (w 0xa1c39d84c11465 0x1c12394c2890e7e 0x3f4597c49b0952 0x1c0028657139a)) (q (w 0x9dc0f949cd8012 0xc544e687309693 0x1dcc17c82890e7e 0x14143873b0ca2) (w 0x1d843948009000e 0x130423a414d829a 0x8c0138b488e53 0x2d26104859a939b))) (q (q (w 0x2d3619389f30d09 0x1c002814d1671 0x31c04c414d8012 0x1cc40a68672969f) (w 0x19443b982f9062a 0x5360048007000a 0x37a3b9c33313f5 0x135c45f40df818a)) (q (w 0x17842648682917f 0x2d4e4f5862a96a3 0x9e24f7c32513dd 0x2d1c39f4b55849e) (w 0x1438b873b0666 0x184400480070ea6 0xbba5abc07d0c1a 0x9f43878b598602))))) (q (q (q (q (w 0x5340048007000a 0x2d5c39d8ae116b7 0x184438b8057041e 0x1d4c0048007000a) (w 0x1c3a5abc07d0c1a 0x1413e8b5b0666 0x28b25adc009000e 0x2b8438b4a2d829a)) (q (w 0x2d6c0048005000e 0x954309860f0ea6 0x28b25abc73b16ae 0x13943484b5b8cba) (w 0x2d7e1cb893696bb 0xbfa5b0c33d16b9 0x1cc25b1c6a10de2 0x1d2c516865f0966))) (q (q (w 0x2d960048007000a 0x2d5e5ab833d16ba 0x1a325aec0c908e9 0x197c5964b6796ae) (w 0xd7e1af83dc965b 0x2d5c347441d883a 0x139c271877896af 0x2d5c19d833d00fa)) (q (w 0x145b38b2d0e62 0x2c125abc009000e 0x5f25b3c0250046 0x1ab20bec2dd1282) (w 0x5f417e8b698976 0x50c03486b90dc6 0x231c15b82b513e6 0x6410b86851466)))) (q (q (q (w 0xc8413e872f0e56 0x53c0848b4482fb 0x5c407980d71106 0xa7c399864f05f2) (w 0x9c0be82cf145a 0x8c0048007000a 0xc8413e814d004a 0x42639d8b570ec2)) (q (w 0x4240becb5b0eb1 0x1cc2084c73f166a 0x140848217965a 0xada084c009000e) (w 0x214a060c3290182 0x50c34347339626 0x10a39dc329056e 0x17a435c473f919a))) (q (q (w 0x28b62d48a388eb3 0x2400380050ea6 0x28e60e5855a8ea7 0xa7a446c5d91119) (w 0x53401280270602 0x130c4b041098212 0x2d161bd8002966b 0xebc260843b09f9)) (q (w 0x166a5abc3971252 0x6fc2ac4b6b84a2 0x2dbe2ea855896db 0x192a20ac4150895) (w 0x261423b4b718502 0x1224241839702e2 0x26163a180250046 0x7325b9c17106a1)))))) (q (q (q (q (q (w 0x4ec3434b7584ae 0x10dc2cc41398272 0x19cc2d18b778932 0x11f44c24b7987de) (w 0x2794398498596ce 0x140138b2d053e 0x5340128009000e 0x115c2608a1696cf)) (q (w 0xfbc2fc859896f7 0x2dfe21b807c96fb 0xf3a5c0c4c308e9 0x13044bd4b838ac6) (w 0x2e1e1c883b0970b 0x112a352c6a50059 0x115c31e4b89919a 0x2e3626784749717))) (q (q (w 0x18f421a85f50755 0x8c004845f079e 0x2f447f40298052 0x2d9e5b3801691ff) (w 0x2e3e0048007000a 0x8325c8c5e50d09 0x17d42a9859b0392 0x2e4e0848057000e)) (q (w 0x24c01f8b870d31 0x261432581910e3a 0x2e4c38b850b114a 0x16ec392846f0d5a) (w 0x25041bf874b0b46 0x12cc25d84bd0ce6 0xc04398864d05f2 0x2e3c59682a5053e)))) (q (q (q (w 0x1c00c8005004e 0x1cbc39580250012 0x663a18661029a 0x7040d088e10e2d) (w 0x9c00c873703de 0x8c0048007000a 0x660be87430212 0xb04162833701a9)) (q (w 0x4240a6800502fb 0x1cbe12c8b6a8e57 0x7242a5820d0b35 0x19cc2d18b570e9e) (w 0x1cc432682f90ea6 0x2cb4152829f0602 0x9401384890e56 0x64084814d00ae))) (q (q (w 0x24003800516b6 0x2cba00cc74306fe 0xc04398864f0236 0x9c59682a5053e) (w 0x940048007000a 0x25ec260814d00aa 0x64598817101e6 0x2d9408480250046)) (q (w 0x1a3c12c8b7e8033 0x53419c89150582 0x92c1ac40558212 0x1540ab82c280af) (w 0x1c5a02ac339122a 0x7040d0801711b6 0x1401381ef139a 0x4240118009000e))))) (q (q (q (q (w 0x1c00282168047 0xa43a542178012 0x19cc25987250b46 0x9c14f82f91282) (w 0x940048007000a 0xa610b8019029a 0x1f2395c72f0399 0x1cac1608335066e)) (q (w 0x168c392870516f2 0xbe433989410952 0xa9414f864d0c9e 0x240038005004e) (w 0x85c084814d004a 0x2d9c00c80290abe 0x960048007000a 0x2cda013cb1b002d))) (q (q (w 0x94011856d0ace 0x640048007000a 0x9643474005842e 0x1402a8760800f) (w 0x1a1a002c109029a 0xe5c57c400989aa 0x8e26f868c8033 0x11ca012c6310d19)) (q (w 0x1561cb80298986 0x35203ec56111b1 0x10541d84109829e 0x2d220a6c03f151a) (w 0x19b210bc51d0c16 0x11ec555472f8ad6 0x1d0e23d87648e6f 0x28823a5c339058d)))) (q (q (q (w 0x644432474f865a 0x107c23a47538326 0x157c1e7476188ee 0xf7c1b3476588be) (w 0x227c1efc39906cf 0x14742fa855492f7 0xc6600283188aab 0x17542ed87710e2d)) (q (w 0x1474303855a930b 0x288616c864a939b 0x19e257cc4171629 0x67c1504b158cbe) (w 0x2cbe13e892e965b 0x8324c2c0051309 0x4bc08d4b318446 0x2d5e2678682966f))) (q (q (w 0x1712437c00510dd 0x1402f45c5800a 0x172e00285ca80bf 0x232218bc005062d) (w 0x1446e48c9800a 0x28060028a0091bb 0x1dc2436c00510d9 0x1401d4771800a)) (q (w 0xe600280388077 0xda03ac00500e9 0x140384037800a 0x292e0028a4a80e3) (w 0x1ca514c0051451 0x1452c4073800a 0x29360028a4c94b3 0x2a2a548c0051521))))))) (q (q (q (q (q (q (w 0x145884a8b800a 0x2c461ae8472800b 0x2d6e152809f11b9 0xadc0d480c50f7d) (w 0x195c0be4b65856a 0x3c005871c82fb 0x241a38ec78f001a 0xc8442e82b50baa)) (q (w 0x2dc413f80028f1f 0x8400f8536920f 0xaa4328829e96cf 0x2c0078746853f) (w 0x26da154c795001a 0x9d41a947958c26 0xdf62dc837c96d7 0x15845bcc1bf0aa5))) (q (q (w 0x19d418788c896ff 0x2c6c3f94b878cf2 0x2e3e305860f0fd2 0x1d1a574c23b15d1) (w 0x17a5c9c295052e 0xc2c02f4b958466 0x4cc5ca4b978612 0x167a099c2a50542)) (q (w 0x4c05d4b958416 0xb145ba82c29733 0x201453a87fc96eb 0x16942c14b9b8fc2) (w 0x2e7e13b863e973b 0x4ac0cf81e306a1 0xb0417782f10312 0x2e8602c832d053e)))) (q (q (q (w 0xcb45d0812d10bd 0x1a436e81b09743 0xf4c59383d49747 0x2e962d18640964f) (w 0x3ec07c809b01ad 0x2ea618d88ae974f 0x91a5d5c0bd115d 0xc9c2f18261034a)) (q (w 0x2eb64f181ca848f 0x127a5d7c0ab01c9 0xdb41c44bb18232 0x24f60c7893c9767) (w 0x1e725dac4c11251 0x12cc3d084df0952 0x1ae036806b00de 0x14c2036cadf0891))) (q (q (w 0x46417a406f8b52 0x2ede2df86748f43 0x237244ec89d0f59 0x14c25dcc2a50136) (w 0xfc424c4bbb8b4a 0x105c2118624977b 0x2efe2f78684882f 0x2a8243cc46b10f1)) (q (w 0x86c3134aa18846 0x11d22dbc5b70ce6 0x30e0618bc189b2 0x1a125e1c21b0c59) (w 0x18b25e2c5e3064e 0x11a432c4bc78086 0xd6418d86869793 0x22c04485030982))))) (q (q (q (q (w 0xc6c4c8408b811a 0x2f3605e88e69797 0x234044806b0a05 0x22c3d88a250f5a) (w 0xb0c53282c680d7 0x1a1c0a084748113 0x236008811a8117 0x12b625784ad10d5)) (q (w 0x67a3d6c4cf1251 0x24f429847b18306 0x24f62d4850d1282 0x24b2532c2870581) (w 0x14ba035c89d00d6 0x87435d489d8a16 0x1a1412089d0925b 0x14345dd4bcf8bde))) (q (q (w 0x2f4e32e88b897a3 0x18925eac3390581 0x14c25ebc4450b4a 0xe9a0bbc51102ee) (w 0xa1c3b44bd986de 0x2f76199868e97b7 0x82c2cd4bdf8bee 0x2f8e055829e97c3)) (q (w 0x67a5f2c65f13d1 0x7641da4be7830a 0x62c0e541d9952e 0x87410d81da8317) (w 0x132626488ec97d3 0x2dd25f5c86b15f1 0xa1c46e8bb90022 0x2fbe05582a297db)))) (q (q (q (w 0x21325f8c32114bd 0x345484bf39536 0x234603588d09523 0x2c007800d0ee1) (w 0x2840844bf580d6 0x243e4878bf48213 0x34005800f0e2d 0x147458c4bf780d6)) (q (w 0x2cc60c28b309633 0x2e5254ec2511539 0x14845274b958a4a 0x2be60428af8949f) (w 0x253a5bfc60116fd 0x10dc524494f8a26 0x2e762868b9c9493 0x260a53ec74d14f9))) (q (q (w 0xc453b49838102 0x2ca60198b2894ef 0x241a3a9c01f0ea5 0x1ec30b49078c92) (w 0x4b402f46158c2a 0x15ec51e461780d6 0x1e3e13e878e947b 0x964548c06b1521)) (q (w 0x2fee02281f097f3 0x22125fec04503e5 0x166451a4bff82aa 0x102c1c44c018b46) (w 0xeac601c3d107a6 0x3c0058730980b 0x1412603c06b001a 0x96c30c4c0982e2)))))) (q (q (q (q (q (w 0x303619e8c069817 0x1a44346825b0c1a 0x3046307868e981f 0x26da609c60d0d19) (w 0xd0c60849b78c1e 0x1934104886c9823 0x1262436c06b0ca2 0x10142324c159246)) (q (w 0x306624c8c17884a 0x306e25984a9102d 0x16035800b0009 0x1ac3488bff0d19) (w 0x307e050811a983b 0x28ea610c5b10ffd 0x7140c64c238a1a 0x253a612c6510c9a))) (q (q (w 0x10cc4684c27872e 0x56432685530aa2 0x30ae1eb88869853 0xb02616c1bb03dd) (w 0x28043214c2f837a 0x30c603584f902de 0x191a09ec4250279 0x6b40ca4c338ada)) (q (w 0x15b45fd41ad8352 0x30d608882f497f7 0x4ac2814c378ca2 0x157c22f863c9873) (w 0x30f618d88b29877 0x307a61fc50b0d35 0x184c34b4c1f829e 0x310e00980d49883)))) (q (q (q (w 0x1a7405780ff0131 0x43424d40af90d6 0x3fe03583e900be 0xfce216836f07e5) (w 0x83218cc06b0631 0x311e2928c4584a6 0x17dc525859d0d1e 0x311c2ce4c4980d6)) (q (w 0x3c3874c478b32 0x312e035800d0016 0x167c2cc82550419 0x226c04d8768989b) (w 0x72a627c2930022 0x19542ab878b04b2 0x280e0ac8a0298a3 0xb142ab8bff0aa5))) (q (q (w 0x3c5594bff80d6 0xfa424e4ab380d6 0xc3c18682e900be 0x1204023430d80d6) (w 0x1ac2b183cf0796 0x21e05c8086861f 0xf2e1198231053d 0x26ba5cbc06b172d)) (q (w 0x26be03584e709d2 0x2ac6035800f1561 0x1562037c50d00dd 0x2c007800d0076) (w 0x1562629c06b1522 0x31562af85ff0746 0x1712437c06b10dd 0x1ac02f45c580d6))))) (q (q (q (q (w 0x2216035888480bf 0x11a020c06b0081 0x1ac2e5404780d6 0xc5e03583168b97) (w 0x2802464c06b1191 0x1ac0074a0180d6 0x2e035800a801f 0x292a006c06b0019)) (q (w 0x1ac52c4a4b80d6 0x29360358a4c94b3 0x2e1a545c06b1515 0x1ac0994b8780d6) (w 0x17e42fd800a80d7 0x315e1768c448267 0x316634288c71249 0x140a62dc6130d1d))) (q (q (w 0x3262ec34b0d16 0x12bc35d4207840e 0x1354256885298bf 0x2bac56b8687118e) (w 0x2bee56b8afa895b 0x2bec584c5e11611 0x29c42ab44ad895a 0x172418b4a718aa6)) (q (w 0x2bee0cc82a08b93 0xa1417e82fb10c9 0xb8617282e10506 0xe2432c65b0cb1) (w 0x1c5a630c17d0372 0x2a72631c46908d6 0xfa402f4c658eba 0x126c24c811118cf)))) (q (q (q (w 0xc4c188805e98d3 0x31b60e082c498d7 0x1a3a637c0b90545 0x17ac3ac4c71867a) (w 0x3fe27080fe8eb3 0x2442639c19f053d 0x8a413c49118cbe 0x154c0e4890e8453)) (q (w 0xb4401f81dc98eb 0xb4401f80e083bb 0x31de02c819e81c3 0xda63cc8dd0176) (w 0xed263dc5210a3e 0x5ca20ac3b1082a 0x18444fb4c7d8626 0x273a4fbc1c91522))) (q (q (w 0xfc46264c7f850e 0x320e2fe86929903 0x12642c6d70d61 0x12643c5ff0c02) (w 0xb12644c60b0c12 0x23441438335000a 0xbf41324c8b866e 0x56412d800c991b)) (q (w 0x3c3934c8f886e 0x10dc12d8c918016 0x172433c4c9382b2 0x325609881728b93) (w 0x273a64bc24d0c85 0xc5c33d4c9997fe 0x7042b08c989937 0x327e19682f0993b))))))))) (q (q (q (q (q (q (q (q (w 0x324a650cbf90aad 0x9ac0f54c8f991e 0x159c1d0884e9927 0x328e302868e909f) (w 0x1d1a652c29100e1 0xf3a653c5210a3e 0x95c0e54ca99246 0x32b60ce829e9957)) (q (w 0x32be32686550549 0x244a658c2850c95 0x664616491388be 0x17c6358c6e985b) (w 0xf3c202837698df 0x15840f84cb38706 0xcd41ac4cb584ee 0x32e62d88530996f))) (q (q (w 0x1502648c00d1921 0x214a2f3c1a70bce 0x2ef218fc31d063e 0x12a440c4bbd88d2) (w 0x35a65ec8371977 0x30d265fc14f0142 0x17045008c35972e 0x292a660c2890b36)) (q (w 0x1c5a661c05f07d2 0x26142ed85d91632 0x102c1db8438930b 0x19f2662c389070e) (w 0x126424e864f05d2 0x331c1f18388998f 0x332605d829e998f 0x332e6648aef01ed)))) (q (q (q (w 0x3336422893b107d 0x71c441c8831995 0x148414a8011031a 0x2fbe5f7846e9997) (w 0x148466581830ab5 0x333e25988289997 0x19340c681b91105 0x20aa441c0110542)) (q (w 0xa544414cd18966 0xba466585730332 0x126424f843705da 0x332e51a85369107) (w 0x334e4228bd1107d 0x152c0c6818f1996 0x127466282ed0c2a 0x194c5ca8295198e))) (q (q (w 0xf0c1e283b71106 0x541c3838900b6 0x331e1bc83331246 0x156c0c4830105e9) (w 0x2c6c4124ccb852a 0x332c66784b3147e 0x137421b89e9199a 0x194c3278cc7092a)) (q (w 0xf0c1e283b71106 0x248c1c3805b172a 0xccc00a83790712 0x2e5430a84389107) (w 0x331e259882e93d3 0x331c34288d70f0d 0x25344164ccb999e 0x2114426894d907e))))) (q (q (q (q (w 0xcb40e74ccb9996 0xc6c3438cc6839f 0x24e441f4cd58982 0x26b466a8a0f108a) (w 0xedc2b189e909ba 0x248c1c3840b172a 0xccc00a83790712 0xe5c40748839106)) (q (w 0x289c41b49399066 0x148432c49e9907e 0x211c2628828941f 0x33562628824944f) (w 0x335e42684c51059 0x20cc41d8939129d 0x27a44224cd9908e 0x257447a49e99026))) (q (q (w 0x63c299495d852a 0x19340e7818d19b7 0x1ec24f82ed12ba 0x73e5ca89ad052a) (w 0x257627386031989 0x2e544d68cdb11e9 0x157c2b681cf0c9e 0x220c4918379070e)) (q (w 0x331c42641cf802a 0x2abe557883c9107 0x220a662ca3f1099 0x137432785cb0d0e) (w 0x257424e849f0982 0x127266ec9230636 0x19d46654cdf89ce 0x194c3278c4712aa)))) (q (q (q (w 0x127424f84dd086e 0xedc02e831b19ba 0x46c66f8347070e 0x4400a838900b6) (w 0x73c03d80791246 0x332e63582a0839f 0x14ba66ec5130a81 0x2052670cccd146a)) (q (w 0x46a499c8391266 0x2c6c3ff4ce3825a 0x127c32b818c99cb 0x34468811b04a6) (w 0x54424e4ce78022 0x339e6738ce982b2 0x336a675c015070d 0x96c2cc8a4f135a))) (q (q (w 0x33a402d8ce7001a 0x541bc83891246 0x339e0e78ceb076e 0x33ae12d82530b35) (w 0x248c02d8acb0931 0x4467386530712 0xcbc0064ce7802a 0x33be24e811719db)) (q (w 0x2112678c2e9093d 0x33ce51a883f0b4a 0x33b267ac6871989 0x73c4918cef02b2) (w 0x8140c641cf99ce 0x33be49d884499cf 0xe1a67bc19b0469 0x190a67cc3b706d2)))))) (q (q (q (q (q (w 0x102c1c54cfb8816 0x4c3ba4cfd8782 0x210a67fc3870716 0x28d43394d019636) (w 0x11a423580729a07 0x341e66888489a0b 0x33d2671c09d19c5 0x130418d83790676)) (q (w 0x248c0e78d050932 0x210449d88469a13 0x19ec1a585069a17 0xf0c684833b09da) (w 0x341424f849919fe 0x248c0e7807b00ee 0x130467a4cff99fa 0x2c3ba83889a13))) (q (q (w 0x12cc58f4775801e 0x3c60384df1a1b 0x1d2687ccdf093a 0x1264688c46908d6) (w 0x343a68ac4e71a27 0x343e4918d150eea 0x345e01b80390589 0x127c32b846908d6)) (q (w 0x342424c4d199246 0xd1c68c87751a22 0x33a418d83791a1e 0x193c33a4d0f9246) (w 0x34543ba849f1a37 0x244268ec92319d2 0x34646718d1f850e 0x33fc6878d1d068e)))) (q (q (q (w 0x33fe4918ce9039e 0x6a44344d0f865e 0x28b651687249a33 0x3454007800b180e) (w 0x34564918ce906f2 0x1cc4392855f1479 0x21e424c8469070e 0x5a68ec92306f2)) (q (w 0x3472690c7251276 0x348268ec3791a12 0x342443c849908d2 0x248c18d83791a3a) (w 0x67c4ef4d099a2a 0x34761c58d1580ba 0x73c67f8d0f1a11 0x343e00580169a13))) (q (q (w 0x33c251cc5651471 0x342433a867b0c9e 0x1182678c92319fe 0x20da67fc3c10816) (w 0x1ffa684c83f0bca 0xa92690c7fd1276 0x1ec2764d23850e 0x26ac1b580749a4b)) (q (w 0x34a64b087b69a4f 0x34ae42085a7108d 0x1f4a696cc6b054d 0x209441387e71a32) (w 0x186c5fa4d199052 0x1fec5cd87cc9a5f 0x20dc53a87dc9737 0x2ec2698c83f0fe2))))) (q (q (q (q (w 0x2c2178bb188d6 0x21e469384989a67 0x34d634387269a4f 0x297612d8a5d188d) (w 0xe24329805d1899 0x248c3ba800f093e 0x2ecc02e8c469a6f 0x344424c8a49086e)) (q (w 0x248c6748a5d1a6e 0x2124680883494bb 0x29ec02f4bb39096 0x33c40e78a5c988f) (w 0x1c4235849a94bb 0x28740054d0182a2 0xbb42cf4d3988d6 0x34ee24c849d0ca6))) (q (q (w 0x214612d885100e5 0x167432982ed093d 0x158c30e4d3d8b32 0x130469a4d3f8ad2) (w 0x34f43458437001e 0x33a45d88d3b10a2 0x33c40e7831b1246 0x196c33441cf94ba)) (q (w 0x340058a2c90a3 0xd1a516cc07001e 0x96c64b4a5d80f6 0x33c663582a2992f) (w 0x1fc441b8ac10fb9 0xa1c6654d359006 0x34ee06287b69997 0x1c252ec07914b9)))) (q (q (q (w 0x34f632c8a2b051a 0x12247c2cd091d 0x18345054d4182aa 0x25fc4264a0b89ce) (w 0x197c2e5497f908e 0x94c12682349a87 0x351e26e84389a8b 0x352641985e51075)) (q (w 0x35242ed85d91061 0x352e005811a9a93 0x28b627384e91459 0x18146a6c26f0c85) (w 0x139c3ba849e9a9f 0x1a44651892309d2 0x328c5164775839e 0x1dd432786910cea))) (q (q (w 0x126233ac1cf06f2 0x295c51b4775870a 0x308c3fe4a2d8fd6 0x1fc42f2885c9847) (w 0x35464018837107e 0x2e6c698893f1459 0xc846114b9b935a 0xc843f84a2d945a)) (q (w 0x28b43434c239006 0xb1a698ccc51aa2 0x44276807b039a 0x16c5208c1f02a6) (w 0x35461c48923093e 0x35441bc84c11a61 0x73c1c3855f0ada 0xb226a8cc150cea))))))) (q (q (q (q (q (q (w 0x28b46114d538392 0x18046a64a2d99ea 0x190c5fc82c69aab 0x16c60f8d4b04de) (w 0x13744d58389093e 0x24fc3f94d5789c2 0x356e4d688051ab3 0xf042af8d571a61)) (q (w 0x30542608d51070e 0x354633a81cf06f2 0x25b624f896d1481 0x19626abc15319c5) (w 0x258c0528d5d8cbe 0x127c02d8a410abe 0x30541c383891246 0x22bc5cd40a59aa2))) (q (q (w 0x258e24e8c1f198a 0x28a41608aef1241 0xdc0e180049243 0x13740e1c2c30582) (w 0x1304698892109c2 0xb02490c05b12c6 0x172c49049638cae 0xe1c491855f0ada)) (q (w 0x193c32b846b0712 0x73c1bc8675014a 0x19d654a8070814b 0x259a490c1cf0d21) (w 0xe161c285770bea 0x259e24c8d57093d 0x43408a867500bd 0x14946a6820c8ceb)))) (q (q (q (w 0x248c02e85990b3a 0x81c2cd4b9b8712 0xf045cd4d318a4a 0x34da1c2c0a5070a) (w 0xe142fd85f9001a 0x34941064385814a 0x15b41c34b9b8b3a 0x248c5624385870a)) (q (w 0x59446e4385870a 0x17e40c2820706b2 0x16642cf8c4d0c66 0x11ac1c4892300ba) (w 0xe14329864f0cae 0xa92052c0a5039e 0x29044ce8011033e 0x126424f8967158a))) (q (q (w 0xe24491805b00ba 0x159c4d6852e870b 0x34de6798379070e 0x12626a8cd490d05) (w 0x248c02d856712da 0xd4a4b6c389070e 0x2c6c3f64d5f84d6 0xe164b683849ac3)) (q (w 0x28dc4b6c4b3104d 0x248c24c84df199a 0x1f9a6b1ccf306f2 0x33d42598321115e) (w 0x33d66858ccd1a42 0x352c51686511aa5 0x13046858cf509ba 0x126424f8ac5183e))))) (q (q (q (q (w 0xde41c4892300b6 0x15cc1c281cf1ac6 0xe160528d37014a 0x333433982f917dd) (w 0x28b632b864f19e6 0x127427f81470235 0x33d64d68ce097df 0x2941bc8a2d0709)) (q (w 0x2b141038c4c870b 0xe24491805d0b3e 0x3292516c51d141a 0x4540384ca58526) (w 0x183c0fe859a9a17 0x34de03b861c9a43 0x31342848cdb0549 0x259c520899d0022))) (q (q (w 0x248c02d805d093e 0x336e27483790712 0x2fdc00689a7002d 0x30526a9c00b180e) (w 0x352a66dc38519b6 0x16c24f85990c1e 0x336c32683891246 0xf041db8a0b09d2)) (q (w 0x2941c28a2d0ae2 0x28c45cd43b7982a 0x127c5628a410022 0xe24491805b00ba) (w 0x340138c909417 0x25fa013cc0717ee 0x2c013497f95a2 0x28c6341897e804f)))) (q (q (q (w 0x1fa2568c16b1411 0x1ffa5cdc7fb1466 0x176c3f68cdb9466 0x28c6518897f1736) (w 0x28b460a83b71415 0x30521dbc385014a 0x28b41c24a0b89be 0x166412a859e945b)) (q (w 0x359e01389231acb 0x13041bc8c2f1461 0x15cc0138d670caa 0x73c60a84dd145a) (w 0x2941c283b71416 0xf0c1e08b209417 0x282c27087750936 0x10dc24e43b7876e))) (q (q (w 0x2b7a1e0c11b040e 0x13cc39f8129043a 0x2d9c31285370ce6 0x289c6118aed0b62) (w 0x258c44186830d0a 0x1cfe2ea83ad0c0e 0x2ea3bac4b31049 0x51c0a782a501f2)) (q (w 0x1cfc30e84e9093a 0x2cc423586570c9e 0x13845f7414780f2 0x31340c483c1028e) (w 0xf142cc859f1aca 0x16c02e83f70786 0xe241c38cfd1246 0xe141db865308d6)))))) (q (q (q (q (q (w 0x29605281cf06f2 0x267444b864d1ab9 0xe24491805b093e 0x26c01b4147814a) (w 0xede69487e0870b 0xf063f989610f91 0xe221e2c0c71651 0x1e456289ab07d2)) (q (w 0x293c3b84147828e 0x9f43f7473f97ea 0x258e093846e912f 0x51a4d5cc850329) (w 0x1e7a052c0a51a36 0x2944682414794d2 0x21a44124a0b8cae 0x12cc6034a2d904e))) (q (q (w 0x1fa2527cb1f1463 0x281256fc7e31252 0x17dc3494a05825e 0x248627489209643) (w 0x1f0c3f68939126d 0x2fbe4b087be9273 0x32161f784dd0931 0xb1a68dc4c50ff1)) (q (w 0x8d2694c0370072 0x2dda6aec1fd04d2 0x2b3c35d4b7787de 0x35a627c83569acf) (w 0x35ae0ab814f0939 0x200c6b6c4b30ff1 0x35c605080369adf 0x35ce5488005058d)))) (q (q (q (w 0x20da6bac96d107d 0x35d42f287758eea 0x144c4994d778d06 0x20e43ef87f30352) (w 0x34400249339082 0x20b44c788129af3 0x26724c7c837108a 0x35ee32b849f158a)) (q (w 0x232a6becccf1089 0x29605283870786 0x348c32c81870ed1 0x158c1c34d7f850e) (w 0x360e23f88ca9b03 0x25de6b28b7712ed 0x9a6c2c1c90581 0x361e039807500e2))) (q (q (w 0x1872517c07b145d 0x13f26c4c5991aca 0x339c0064d8b89be 0x339c0db802699cf) (w 0x45c270849c9b1b 0x363432688f49b1f 0x2e540cc86151a8e 0xa242b98d8b1b0e)) (q (w 0x2f9467c8cfd1762 0x362e05289231b1e 0x33226c6cbcf0d75 0x16c592830102e2) (w 0x2ec41c48d8b070e 0x2d62664c0a51246 0x3646144819f030a 0x73c6c5856d1992))))) (q (q (q (q (w 0xe2402e80a5070e 0x1d40388d529993 0x2e5467a4d5380e6 0x248c5d883791aa6) (w 0x293a67ac0a517ca 0x293e039807500e2 0x346a9c20516b1 0x293c144895d1242)) (q (w 0x2f945d88cc919ea 0x24860e780a51246 0x193c24c84c11aed 0x1746628d9111ea) (w 0x2ec41c48a4f172a 0x15b44908be506f2 0x73c4918cc919ea 0x359a490c0a5070e))) (q (q (w 0x1d1c4608247138e 0x17540fa81c312c6 0x12c37b80170e62 0x16642cf87150056) (w 0x2cfc28e8b950e4e 0x2f941448379141a 0x157c1c483f71762 0x248c6c783870ace)) (q (w 0x2842123c0a5039e 0x61467388f509ba 0xbbc6c7852113c6 0x83a38ac2890602) (w 0xc04177871500e6 0x248c5d88289048e 0xe2402e80a5039e 0x12cc39642479242)))) (q (q (q (w 0x33842868d748e2b 0x91c5278b9512bb 0x2f941bc89210abe 0xe1c05289231762) (w 0x351c6a98026848f 0x363c6c38b950c2a 0x2ec45f2828913f6 0xbbc0c282a08c2b)) (q (w 0x293c180865d0512 0x91c2b485630c2a 0x2f941c38cfd19f2 0x2940e789231762) (w 0x20fc6138812814b 0xe1a123c84d106e 0xbda052c0a50786 0x176442643c38416))) (q (q (w 0x1c46974615908a 0xa54490c07300ea 0x10cc21b855a967f 0x332608b82f697cb) (w 0x130426e8d771105 0x339e26e895c99c3 0x33d64208a3d1099 0x1f5a67cc90d0c85)) (q (w 0xf0a67ec7d50bca 0xa544ec43c3852a 0x35466a88cf493b3 0x2b145bb8d65001d) (w 0x33ec02f4d5388d2 0x190a67dc1fb04aa 0x33e26b3c429086e 0xbbc5cb8cf50816)))))))) (q (q (q (q (q (q (q (w 0x3384007826d19f6 0x13040e783790aee 0x359c0074ce18512 0x2e5c17781fb0442) (w 0xa24670838300be 0xdb46a98111039e 0xdac234849f158a 0x62c5f24ce1814a)) (q (w 0x359c11082ef051e 0x62e00a820f001e 0xbbc0c5824919f5 0x1584144830106da) (w 0x44456281cf19c2 0xdb46a98469093e 0x2b620c5c0a506d6 0x275a38dc5f10e36))) (q (q (w 0x357c2bc4ad983f6 0x73c56c805f0706 0xde40888ce7001e 0x127c562818b0602) (w 0xdac1b68d5308d2 0x33fc6a7418b814a 0x137c56284e7001e 0x294234836b0316)) (q (w 0x354c234818b1ac6 0x62e052836b06da 0x62e0c583070cf6 0x4ac5628b3706a9) (w 0x11a424f80131482 0x2940c58a4186d6 0x25843de418b839e 0x2cde2d487fc95b3)))) (q (q (q (w 0x1262670c50d107d 0x2941b584690316 0x15a400a8d1c8317 0x339e052818b0ad6) (w 0x15a41c5805b1595 0x11a41b5818b19ce 0xd5a565c0a50026 0x88c0cf4ce784de)) (q (w 0xa2418088f505de 0x9241a948f5802a 0x197447a4cf585de 0x23d42b28d5091eb) (w 0x27ec56584c106f2 0xdb46a981cf0316 0x33d247ac0a506d6 0x354267cc2890602))) (q (q (w 0xda400a83791472 0x19744d0436986da 0x3c21b836d06d2 0x1f9a1b4c4c108d2) (w 0x34941b44cfb8966 0x2b2c1b68d530316 0x2941b58469158a 0x33e4007436991ea)) (q (w 0x2b140e7836909ce 0xda6052836b08d2 0x23d626e84e1001d 0x2112565c4370c35) (w 0x73c520494d929a 0x1fc20e7c369014a 0x29064018369927e 0x62c4af81cf0931))))) (q (q (q (q (w 0x296052846906d6 0x12820c5c4571a8d 0x73e234800f022e 0x83a1b5cc6b0469) (w 0x33fe46282f504a6 0x3a68ec4c50e59 0x1b941334d2587d6 0xcbc67342678d72)) (q (w 0x2d262fd8b488dcb 0xbda5c9c28f1725 0x2c5584ce78cae 0x140c1e385009563) (w 0x35461eb8498878f 0x126408883e700bd 0x1e826b1c4690936 0xe5c40947a1852e))) (q (q (w 0x21fe273887e9acf 0x976302826f04b9 0x2022699cd3310f1 0x362e4098d778966) (w 0xbba64fc28f193d 0xbd2113c303044e 0x31a424e86570b26 0x1f3416687e09b23)) (q (w 0xecc1fe844a9b27 0x4ec07143b18762 0xff60d38ab48277 0xec209dc1430275) (w 0x126a1d8c6a30e1a 0x263438b444b821e 0x26244c3498d98c6 0x145429f4989872e)))) (q (q (q (w 0x318e05c829e956b 0x2da26cac0cf006d 0x1ca424d4b69897a 0x1ffc42e87ec8e53) (w 0x366663187b29b2f 0xb0a6cdc45d00bd 0x322c1a94d9d9916 0x18ec22b8c6b1b3f)) (q (w 0x30ac24c4da188ba 0x244e0b889129857 0xb6453b83630b15 0x1bd4325832b050a) (w 0x6a40d3803100d2 0x1e4a1b1c145083e 0x6842f2836314ca 0x2e4418d88e90352))) (q (q (w 0x253c2f289d10d06 0x221c3278d5086c7 0x26b41b14a77927a 0x10040948b1686c7) (w 0x253c5e78b91043a 0x35460378a3d1282 0x29de53b86571855 0x1e4439a8d510fb9)) (q (w 0x17941b186831a86 0x368e20d835e86c7 0x368c44384d90eb1 0x4a402986ad0e0e) (w 0x28f44a0821d0802 0x1d343bb87a300de 0x369e6a188369b4b 0xbfa6d2c48b1b4a)))))) (q (q (q (q (q (w 0x1a0c34385e914da 0x1bc609486a10de2 0x28f44a081930802 0x1d343bb87a300de) (w 0xd8c3ea8da51b4e 0xe042dc852e86c7 0x214c25e886a9b4b 0x36a64638da789b2)) (q (w 0x14fc6d5c41f1b4d 0x1d443bd87a50d02 0x1dec3d28da51b52 0x1f5c5e787570ea2) (w 0x20c44d68d43107e 0xa0c1954dad86c6 0xabc0348b290dea 0x192c0a0809708e6))) (q (q (w 0x1a0c2f7809788ea 0x1d44195c8ed0d0e 0x2c9237ac7a50ef6 0x2f9a6d7c47d02e2) (w 0x26b437a4db18446 0x25ac05246f59062 0x36b437a496b86f2 0x11f4604436386c6)) (q (w 0x14fc0188daa8deb 0x2f3c474868113a2 0x369a6d5c50b1b4a 0x142c6d28bcf11d2) (w 0x36b63ab8dab118e 0xc601980310a85 0x2272019c50b1b5a 0x10426d6c5b90802)))) (q (q (q (w 0x17a6d9c5c107d2 0x5bc1e34db58406 0x170c53d4db780be 0x17546dcc45f1b6e) (w 0x13046d586851b77 0x17e46cf4dbd8eae 0x1e4c6358db90c66 0x20c03f81df0352)) (q (w 0x36fe37a878c9b3f 0x367e22f8d9f05a2 0x36f622f8db31b79 0xe061c084030a5d) (w 0x69e0d385ef13a1 0x301c6e0c16906b5 0x36e431985f90bf6 0x36cc6cf8dbd18d6))) (q (q (w 0x142c260836312d6 0x1e7a319c57708be 0x148c3b14d9f8966 0x36a66d58da88ec7) (w 0x18cc66b8d9f0065 0x84c6d586848067 0x36cc6dc8db70baa 0x1e4428584c112d6)) (q (w 0x12cc3e9463388be 0x15dc01987dd0c66 0x2946d9403386c6 0x5a428146338b82) (w 0x17e42fd8bf71b7b 0x370e22f86331b72 0x9040ed4dc58982 0x76e11e86850476))))) (q (q (q (q (w 0x15dc0198dc519a9 0x36d2019cd4306c6 0x8ee17882ef0222 0x1a0a11ecb970512) (w 0x1fc04181df15aa 0x36d604b868695ab 0x142c01888e911da 0x28046234dc5834e)) (q (w 0xcc56a8dc4988f 0x18cc6dd868295ab 0x9bc38e4dbb88be 0x5bc592835908fa) (w 0x1a1c2ea831b188e 0x138426e845f0d06 0x18cc56a82d11b76 0xcc1b1857708be))) (q (q (w 0x1fe425e8a6c95ab 0x23a40188db49b77 0xcc34185ed0bde 0x1c242244db58a16) (w 0x371635c84f50893 0x371e1f4845b0821 0xcc56a81471b69 0x1d9c39a832a95ab)) (q (w 0xcc56a850b0f22 0x1d9e0058ab28657 0x1a0c5fb85d51a99 0x117c6e184e109ba) (w 0x19cc618892a95ab 0x168c31c862f0d0e 0x20dc3ba8dc315aa 0x15dc019832b1a86)))) (q (q (q (w 0x80467b403386c6 0x17ec6e08ab08657 0x36dc6dc82750bf2 0xd8e22f863318d6) (w 0x137455885fb1a99 0x334422f836309c2 0xd8e01988490aee 0x18be2f6839b0a7d)) (q (w 0x2764495c3e9172d 0xa5452c4ad5972a 0x179453b4a598a4a 0x21242608835107a) (w 0x20d44c0883c99ef 0xcc1b18cf799ee 0xc4c1ad43639a86 0x18e45008cd102de))) (q (q (w 0x33dc019884906c6 0x8d2019cd430066 0x9cc1018363833a 0x11746d943098612) (w 0x17c0b788ac99a3 0x33441848b9719ef 0x22543914d4d814a 0x8d43d0818f032e)) (q (w 0x35340194db3972e 0x1742858db29a9b 0x9cc5de87750406 0xa2461a805e9b67) (w 0x36d63268b7c986b 0xfc45be8b49039d 0xfa42cf4db78a46 0x82c68e4db9986a))))))) (q (q (q (q (q (q (w 0x21e463486531b72 0x13046a68db31b6e 0x2e5268ec0330ada 0x30fc4094d4d87d2) (w 0xbe46c84db3906e 0x4446d985a30ce6 0x34742d185c31402 0x347626080330ada)) (q (w 0x364601a803903d5 0x4541538db51a95 0x22b26a5c28d013a 0xfc43ae4db582d2) (w 0x5c41ad4db78a46 0xa7c69c80ba9b73 0x31ac6da8db91aba 0x674139805900ba))) (q (q (w 0x8d26e0c4c11b6b 0xca0cbc1970402 0xc440cb42019b82 0x7f41b541978e2a) (w 0x11ac24d81151a72 0x9cc02e819d032e 0x80466b8bbd0066 0x17ec69841158982)) (q (w 0x227410f8da6832f 0x36b45e784d70a66 0x1bdc025837f0a16 0x80638b802b0e46) (w 0x2c7424480b90549 0x34c40b186750a02 0x2ef40528cd10ada 0x14945be828b0332)))) (q (q (q (w 0x140c0b6848886d7 0xdac318816d89fa 0x334402f856d0402 0x8062608bbd014a) (w 0x17c100846b0895 0x80605284c119a2 0xdae00a85231901 0x1ad2225c18f17c5)) (q (w 0x16ec0ca86d912c6 0xdfc0ba869b112a 0x1e7c396850b1b5a 0x18c641288090e92) (w 0x14945be81970019 0x74c2628630832f 0x319a318c56d06d6 0x11ac24d8499021e))) (q (q (w 0x130401982010c62 0x1c62100c1151a3a 0x334402f8403023e 0x1eac3ad857b0c42) (w 0x20dc2858895043e 0x258c38c46319026 0x1884318882d0962 0xdfc3d5875b0af6)) (q (w 0x142c44a8db3043e 0x804318c813106e 0x45405280330ada 0x12cc61f8824822b) (w 0xe2c0b686311b16 0x168c019856d0982 0x170450085c30c6e 0xb420a4115822a))))) (q (q (q (q (w 0x2c5a0b6c6a70e16 0x36a2100c24112c6 0x2f3c44a869b043e 0x1dec3a88831101a) (w 0x202a318cda50f4a 0x2d9c34d87991aa2 0x802318c6310b52 0x2e441bf85ab0b5a)) (q (w 0x204c6d98947129e 0x1d6c3d58837107e 0x26b4019856d0c62 0x17542e34115822a) (w 0xc262e183088403 0xc6c11e8cd11b15 0x15b4285896b0d0e 0xa82318c033022a))) (q (q (w 0x16c66183010c9a 0x1a1c2ea831b047a 0xa2444a818f0d06 0xcc318850b0612) (w 0x33443ba4309822a 0xc6c11e85c1014a 0xc2608a83090d0e 0xd4a318c45d0c65)) (q (w 0x1a9e13b863398d6 0x1b6631886870636 0x454019856d1aee 0x45436c80328e2f) (w 0x16ec2598dba8db3 0x1a1c6d6850b0d36 0x1b644748031028e 0x454285871711da)))) (q (q (q (w 0x18c435346d98612 0x1a1c18d87750e2f 0x1b6608a80330db2 0x1b8441684b10b79) (w 0x1a1c18d8abb0e2e 0x142c4768895043e 0x20dc4098db31006 0xc2436c87850f56)) (q (w 0x454019856d0c42 0x2e5c11d43098af6 0x1fc1cb83b28477 0x87433945bd810a) (w 0x203236cc5bb0a62 0xb1c3f546e19302 0x2b4c43e81a10636 0x16f44a788df0d0e))) (q (q (w 0xe5c4e480bd11d2 0x2502370c6e111da 0x20c41be86d90de2 0x1e8c3bb874d1016) (w 0xc2412389ad0dc2 0xce019856d022a 0xc6208ac4c51011 0xdfc58542478cbe)) (q (w 0xce6a180328613 0x2ea370c19d03d5 0x3c58f46f18022 0x12644ac849c8e2f) (w 0x1ac6718b1c8e33 0x10c432182310796 0x2276143805d0e32 0x23a613785fb1861)))))) (q (q (q (q (q (w 0x126a4acc0a50821 0x94c178496b9872 0x18dc4b588c89617 0xa5417a496b8cf6) (w 0x4445008196962f 0xa544ec82f502a2 0x21e45de87270416 0x19e4327896a963f)) (q (w 0xa14141869892d7 0x2d8a618c37b0c96 0x14c44a0821d097a 0x2c7c52188411b4a) (w 0x20e4285875f0f5e 0xc0416a8033109a 0x30e62e08d4c963f 0x25ea61fccb10d31))) (q (q (w 0x1bfc6188699147a 0xa146d284bd0d5a 0x319e285864b0506 0x1ebc3ef8c818eae) (w 0x32c641c87890ebe 0x18c46da8c6b19ed 0xdfc34d8cc50b46 0x285a67bc56d102a)) (q (w 0x142c67b4d1d88ae 0x2c7c4028cb11072 0x331c019848b109a 0x2c7e6a18033109a) (w 0x3244658c32f19f1 0xcc58f84dd09c2 0x33de019884d198e 0x1d7c3d7848b1901)))) (q (q (q (w 0x33dc40288390f12 0x3206019884d0fbe 0x2c7c26089291071 0xcc640856d102a) (w 0x1b646d340339a86 0x1d543d3850b0bda 0x36aa58fcb1b0efe 0x2c7c28586850db2)) (q (w 0x2c6c3d38dad179e 0x142c04b4b1f8066 0x2c6c3bf87550f4e 0x2c7c5e7868711da) (w 0x2dc442b40978066 0x9040bf8ba290af 0x31820bfc6850c96 0x5fa476c46908d6))) (q (q (w 0x5fe26c839910ae 0x1c460298711097d 0x239446d841f02fd 0x1d6c285857303a6) (w 0x21142ed87ab0f0a 0x324a0bfc033012e 0x25d442241b7836e 0x25e019809702fe)) (q (w 0x86c57483ff17d5 0x4a431386250d0a 0x215e0218bc282ff 0x1ae438484bb1b4e) (w 0x16c4339817f0bc6 0x1e8c3bb84d90e9a 0x20cc27883ad09ae 0x114579417f906e))))) (q (q (q (q (w 0x1b62472c17108fa 0x2fc53e88530d3e 0x1e8c25d84750282 0x23943df874d0eee) (w 0x1a1c09485e30bc2 0x16c40bf86730d06 0x25c2b888371066 0x20a204bc0330ae6)) (q (w 0x25d441b417f9636 0x13ce279862491cb 0x25d2579cb1b0ee9 0x2bcc41b8b1f99ae) (w 0x25e01980971afa 0x12f45b18c310d59 0x1ebc2008673043a 0x16c428587890ebe))) (q (q (w 0xcc42388c312fe 0x289404b884d1072 0x4445038c368067 0x46403a40978c9e) (w 0x9440c481d092ff 0x21bc04b8678940f 0x14b423740978b8a 0x274411c862690df)) (q (w 0x17dc01142398bbe 0xfa46244af38066 0x35bc3cf8c669747 0x2f0e57287750966) (w 0x352c00584e90935 0x2d46c84beb88d6 0x3642618c523195e 0x348411283f117d6)))) (q (q (q (w 0x30c45be859b0b32 0x17dc54a819d04e6 0x31143478032844b 0x30c6005871497d7) (w 0x59419d8c07001e 0x34d261bc35b06a6 0x1ecc18d833b1862 0x30c663889350d1e)) (q (w 0x30c43b1c4690ec5 0x11541dc8a95186e 0x17dc623805f0c76 0xcc5ef8af3048e) (w 0x2942bb8dc718d6 0x193432a82a08c77 0x30c45f5859a9863 0x2f7c02c85f7033e))) (q (q (w 0x15dc6e38c6b0c76 0x1a4a31dc033014a 0x17a5f5c33d09d2 0x5cc4564ba39746) (w 0x2f7c5d18311044a 0x21820b9c5f717d6 0x5cc02d84611a22 0x18ec2b682770c86)) (q (w 0xcc2fb8beb032e 0x24a4391417395e6 0xccc11e422597ee 0x2fdc56082a8847b) (w 0xcec0058ab31896 0x1a3c43f8d990636 0x18ee1898beb126a 0xfbc006833b04b9)))))))))) (q (q (q (q (q (w 0x67c0c38be70b42 0x17dc5f5863b0f62 0x3c1124187847a 0x1a3443f84c10016) (w 0x4c419d829f0332 0x61c2b688ad06a6 0x170c2e08beb0626 0x17dc0b986391402)) (q (w 0xfc46a941738066 0x5bc28141878a46 0x301a11ec4df044b 0xd0c347425d868a) (w 0x192a31dc6050c73 0x1622158c5430562 0x7d437f8585083a 0x4a410e82ef0d5a))) (q (q (w 0x1bc010840105f2 0x107651e89410b52 0x1e8c2c4c5bd0f31 0x2d9c10e8bc28b7b) (w 0x21862d4806f1282 0x21fc27486050009 0x1fc448a88e7126a 0x2184401864b04fa)) (q (w 0x5cc4d6848b1aea 0x23e2430cd430066 0x1dd46c5892913ea 0x192a4fac3330ada) (w 0x107620e8ab384f6 0x24d43f880c91501 0x299c2f38605113e 0x20b43ee8c0708ea)))) (q (q (q (w 0x10743ad8785106e 0x130427384e9028e 0x122c6ba89f50d22 0x21841998173135a) (w 0x24c4347441d8066 0x2184199841d060e 0x24fc3f5441d8066 0x9450b45e78ffa)) (q (w 0x255c443402589be 0x8f426f871907ae 0x24543488a41067a 0x179c012845f09be) (w 0x137c48a8173135a 0x3172012c033083a 0xc5c346869108ba 0x920b9c4df12d6))) (q (q (w 0x107426f8173167a 0x21fc55840258066 0x1a4465189ae82e7 0x10765008b7c862f) (w 0x9419e833b02e5 0x9401983170066 0x5ce02d8718804b 0xd4218bc6df0e0d)) (q (w 0xcec60645e784e2 0x218665282c08dbf 0x2ce2498c199053d 0x29024abc00b001a) (w 0x864313496b8a16 0x2be05785b50a62 0x21f24d7c0d1115d 0x2d1c67d49f58732))))) (q (q (q (q (w 0x1dd448a8d6f1aea 0x2a060078d0c94cf 0x299c579c60d067a 0xcc348868d04b6) (w 0x2ce6346803294cf 0x976348825b04b9 0x142c34983391481 0x6c418b835e9747)) (q (w 0x8e40bb85830556 0x33cc41f8ccd1482 0x211424584130c1a 0x5de28585d513a2) (w 0x11d426380af10a5 0x6bc1cd839910fa 0x9743f8827d12ca 0x110c4e8853f02ee))) (q (q (w 0x20b42858ba30baa 0x1e143d588371006 0xcc53388450eb6 0x2be012857303a6) (w 0x337c095c12b0e31 0x5de03c8431078e 0x312c5fb8a630551 0x8e612d833d0363)) (q (w 0x2ce40bb89150d22 0xcc0128571015e 0x5de1f7875c815f 0x219a12ec79716c5) (w 0x3fc24c42238446 0x1e403b8618862f 0x110e12380ae878f 0x12642188c0b0d21)))) (q (q (q (w 0x9422180331672 0x302c21887188ae3 0x24643468691078e 0x2bc01985710c9e) (w 0x31aa057c0250886 0x24fc3f4444388ba 0x3c4c587228ae3 0xcf45fb800d0016)) (q (w 0x26b42b887fa8ae7 0x1a442b485728ae3 0x1a3430285d510fe 0xf8c38c4573815e) (w 0x205230cc07900b6 0x17a433c80d0bca 0x140c0b7834d113a 0x186452e845700f2))) (q (w 0x250c3f5487f8ae6 0x219c2f283970fae 0x203453a87e290cf 0x24cc43385c70f9e) (w 0x322c2b88867935a 0x15a42b5857310fe 0x571815e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696116740),(2,113261375897751),(3,140200484659367),(4,69825095778335),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,56629748113433),(13,213310087823369),(17,140203706294491),(18,1117025214377279707),(19,628949711139081997844359790750),(20,6510305350),(21,106663500726279),(22,145138219417609),(24,6913015815),(25,1144050660432199899),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,13423018121),(33,12396644407632502292552),(35,11275534473),(36,13423149193),(37,106663500726277),(41,15089778950057228369924),(42,56631359135817),(43,104465350058144),(47,13691617436),(52,14942214005766452543494),(53,1099008614897959076),(54,2271830445472209030954462866440196),(55,8389484580),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,8892402627248079167657),(67,9002857879269482406041),(68,8486358058452586397846),(69,8523595807),(70,837759151493054619),(74,1270064574820999191),(75,1139541013625004219),(82,129758010237125),(87,9150634525731852083386),(89,1243008891927830546),(93,85772108734610),(96,4685725226541284319257),(97,8523079705),(101,1582161660512826952449269436645382),(106,86871620378770),(107,100066162565266),(111,252231817850200084),(112,4464440851152175808532),(127,71032693923596414051778719),(132,10403119255),(138,1008916276217372744),(149,67103463572345594095845531),(153,1085498917607686291),(156,8523096095),(157,427872753006354440),(158,123159329726664),(163,15033155601),(166,831929559864841930209755471897),(174,1297054836638056472),(175,1297089471455674396),(182,970578844264804520998457376792),(185,8191340769758934417566),(187,8781708649257691111597),(190,950360137830432914),(191,8855446031524493582432),(195,129758144454851),(197,72846562295390820097409222),(202,1315075283132653602),(203,8892393622247377756318),(207,94569275629730),(209,60480052076579),(211,69825900961833),(214,10773362440047520178213),(216,8486430117696428687518),(217,10847144907794660253730),(218,727939572774482331711354249224),(219,788222854529573000),(225,62266837902638548264403090),(229,819750800968704162),(230,1035923583082487970),(231,67103463590368790980288686),(232,1035927981531652258),(236,3984857048028191006761),(237,571987942156083236),(238,4464440851153048338457),(240,30789077336081),(256,131398552535113),(259,1058459173606678686),(267,1062978720179380399),(273,8707921669112951316645),(274,123709957996701),(275,1067457577842262189),(276,1080961229026295973),(284,77077839580041019865383094),(285,8670956115124821647538),(286,1148541614736146589),(289,136355146301539),(291,2072811),(302,56217854791930926535507972),(306,188181697009966716149051817988),(307,277322144661395775843974905862),(316,1080961229026328744),(335,12617810068),(340,927841590474686518),(344,463924642386993175),(368,20770729060696013753853394523672068100),(377,70729171056983362311127194),(388,13422370833),(390,76473229060259465408258235),(391,75264155603631956639121576),(395,71032693937112161205977247),(396,16980541675),(399,118477608298068373619736582),(405,8707921652069246017699),(431,12175256455500821782597),(432,4631060530),(433,8707709976289488486569),(434,12027736557651680100423),(435,6693457642115383086335111113244739),(436,1135007169977794619),(437,8707921669112951423148),(441,8560311681679344820360),(442,8634076146023695745178),(446,68726054035529),(448,802893),(450,106663500767381),(451,13423386818),(452,13691822274),(453,13691846853),(455,4899495958),(458,495452590436900937),(462,12027736546106405347394),(467,113263121064130),(468,126457260597442),(469,126457663250626),(472,18611139245451484388492640042694541318),(475,837769596450357306),(480,1144014371111813214),(481,1058450378587398298),(482,2089263993286127850960416537706500),(483,1080995317913796767),(485,15906218132),(495,6693457643626835562802872377180227),(505,119860459299015),(510,3800313036750172004360),(522,101553901350688712183808008),(523,62129655504975),(524,508967788036612144),(526,8892389113699948421276),(542,53331616145416),(545,132506252353725),(547,1085496718316355754),(548,14315177848892333588552),(549,12616769557),(551,8707876626520279171268),(560,1008921229322191048),(561,1080978823360118984),(562,1080987069898670284),(563,1080987069898670280),(583,4464575970687882510377),(598,314474553079723567647203311620),(612,69825901371471),(614,6912958543),(633,508967238280945759),(682,8892389116999288537254),(696,4888640140846853638397972817895610),(697,77077913380541309805879482),(703,38387416644891793995292722),(704,90069069184355891866329122),(708,13422616593),(709,60480320782378),(725,876621),(731,68727060938797),(734,15436677137),(738,139104127639708),(739,60480052543561),(740,139104597450989),(741,16980541681),(742,138554573168874),(743,71939757254692061242327088),(755,855787294904623264),(778,9372081028500267327595),(779,112161730027669),(780,999919527692705978),(791,69825901379663),(792,8892389117548641870029),(793,13691764912),(796,140203705950383),(797,140203907276975),(821,1121530461124108441),(826,589330793994154389098380648603),(842,140203907596463),(844,14351864145614343290884),(845,7248560201),(846,14499438098204019703812),(847,1769969080590188548),(848,14794631044877875544068),(849,15089787958356128956422),(850,213307940339721),(851,132504842911913),(852,3252489),(853,3318025),(854,14315015698961427202052),(855,1085498367650930864),(856,14610163604140780027908),(857,14794640053176776130566),(858,14942204997467551956996),(859,3186987),(860,14351918195407746891782),(861,1582216129875072045039775274549252),(862,14610172612439680614406),(863,3219787),(864,3219805),(865,1085471976418779296),(867,3252501),(869,1630359),(875,3252517),(876,8389410861),(877,3252519),(879,1148556457270567036),(880,792728653515767944),(882,1085470876840091808),(883,68727060914236),(888,89620667891861),(889,193137688850243785514731831302),(890,1013431975909335193),(891,106663500726289),(892,3187015),(893,3252551),(895,3187019),(896,3318091),(898,981891382267494490),(903,873800593164091450),(904,307038147283201290305710194692),(905,3187039),(906,1008912980031717501),(907,1008919577906888800),(908,8191340768108593004700),(909,170159794904020160678759294520557800914948),(910,927837191354384408),(913,900826588974825544),(914,1053948976305422442),(915,1144020968852832382),(916,120410617364502),(917,71335294362929935181734050),(918,1008912980031717472),(919,136905372663977),(920,1135013769598091388),(921,7950897700204574167159598783528966),(923,136905372737737),(925,571987942693027871),(927,589329282504779927391449628818),(929,1121530463137833161),(931,873798394140835894),(933,140200014823574),(935,127006143865001),(937,188186834760201105790816354310),(939,68726389317673),(940,117572721930475793989894150),(942,1071985919098699949),(944,647190),(945,1058466322244468931),(946,72846304040963891955007624),(947,927837192025522216),(948,1098976176888889492),(949,76171182144862937689981130),(951,843826),(952,8781690634857503539346),(953,140202833830075),(954,138553901973606),(956,8265123236404146618493),(958,8781713157805590323373),(960,72544330885527005354639528),(961,981884784526180375),(963,8634112177563251892320),(965,1071984270166769859),(967,69823804902848700724215863),(970,17114652847),(974,981897980142665818),(976,986391685037899923),(982,69825901322313),(984,94569275646117),(985,819747501359702073),(1063,8523301092793580413097),(1064,16980582616),(1065,14462598659850004201478),(1066,1582191371073917402547305542893572),(1067,6815169433920379014168100794245165),(1068,68312389428000567644946627),(1069,123158724870213),(1070,69826370822199),(1071,12752216218),(1072,873802793596797087),(1073,12433456811741953523718),(1074,1139547610090717362),(1075,76775423657693326337179751),(1076,62129588461606),(1077,14499483139698522718212),(1078,9039976582034362949807),(1079,7315169300),(1080,1099007517198532786),(1081,4685738737890257944601),(1082,7248560195),(1083,846779546229530778),(1084,122060489056403),(1085,66196437103191451556372634),(1086,255039224581488759049312927748),(1088,1067473522304589978),(1089,139654889996414),(1090,131404995747998),(1091,68726859587658),(1092,136904365981874),(1093,1085495069048692899),(1094,69826572541994),(1095,1071985917487964323),(1096,136905574064281),(1097,7248601124),(1098,6577266724),(1099,1116992771199557683),(1100,2072812),(1101,12282282134),(1103,6913015887),(1104,69823149498407),(1105,16980582632),(1106,6912770084),(1107,69826572509246),(1108,136903694819497),(1109,1085495064887869576),(1110,132503768998048),(1111,12752183446),(1112,17114292378),(1113,14966317118),(1114,5),(1115,140203907670206),(1116,136905574113449),(1117,12550856854),(1118,132503903215776),(1119,8523751503),(1120,1040463),(1121,68727060881444),(1122,104466222637210),(1123,8523472958),(1124,139104396091548),(1125,2040024),(1126,8523489359),(1127,69825498570784),(1128,113262516822174),(1129,127005875314838),(1130,140203236507855),(1131,8523620414),(1132,8781695141208057634985),(1133,69826572509222),(1134,1098976176620372114),(1135,6912786470),(1136,6912811046),(1137,7382818886),(1138,9298194910891220017246),(1139,17114259606),(1140,8892389113150460780705),(1141,1884165),(1142,986404329153175704),(1143,2072820),(1144,508960090515644448),(1145,12818833505),(1146,1013432526403297454),(1147,8389533756),(1148,60480321019977),(1149,140203907703006),(1150,2040040),(1151,100617259638807),(1152,1071984270165958695),(1153,128651249950725),(1154,69825498406967),(1155,14647012062340782800900),(1156,1013428673683046536),(1157,132503903371433),(1158,16040058974),(1159,71939646596776409353797790),(1160,16980000916),(1161,1085491220154228889),(1162,17114579127),(1163,1085495067438309552),(1165,8892375605649106927791),(1166,16712081577),(1167,8560329682332281020552),(1168,628946084140266739667064602770),(1169,1663173),(1170,2271904730338006148787891343589382),(1171,140200014905504),(1172,6912983113),(1173,1058466322579955899),(1174,12961514573075396092700485439597887492),(1175,876594),(1176,103365435744404),(1178,17114710199),(1179,4698071065),(1180,8855473093258257825904),(1181,7584178244),(1182,134152364990571),(1183,6577152055),(1184,8389484604),(1185,463924642386993193),(1186,139104597016685),(1187,69826169856038),(1188,134153036554404),(1189,8523726945),(1190,9298240005718076809340),(1191,69826169856070),(1192,73753109108662251763941538),(1193,1044962120432017571),(1194,8781690634857772146851),(1195,72543150109230114643353709),(1196,8707912661914569253066),(1197,69826572542046),(1198,1135039063198007364),(1199,16980582636),(1200,6308683801),(1201,557085),(1202,60480052191267),(1203,986403780672569493),(1204,495452590436704297),(1205,1135009372893577319),(1206,128657893859434),(1207,17114316911),(1208,17114710079),(1209,855787295844262058),(1210,69826572509278),(1211,5152326321881675633144492010913994),(1212,1085498366040080493),(1213,817072466263041450537325723715),(1214,10134208582),(1215,8080606256072827879579),(1216,69826169856094),(1217,23575750731575332442406918),(1218,7158066364011812626543),(1219,6912811030),(1220,495452588759048247),(1221,7382818889),(1222,73752961516700211380240486),(1223,76171182108828091611578436),(1224,16040058942),(1225,140203907670238),(1226,12818833518),(1227,5369307206),(1228,68727060881481),(1229,140203505017054),(1230,837767947586076827),(1231,103365905481791),(1232,1099002567986733239),(1233,28714940023692797698842632),(1234,855786745819873430),(1235,68727060881476),(1236,140203706269883),(1237,188180185631299740482142339076),(1238,15705358435),(1239,104465886863513),(1240,16980541627),(1241,136905574195369),(1242,140202632208543),(1243,17114685615),(1244,9408924972659376513193),(1245,140203907309743),(1246,119860189937733),(1247,100617260621977),(1248,6308896847),(1249,72846488539929276753395888),(1250,8523333663),(1251,8523276319),(1252,56631157661718),(1253,1040435979809480854),(1254,1148547113099509926),(1255,1040435979809603753),(1256,7382818854),(1257,8892402627797768020144),(1258,12684599404),(1259,104466222637226),(1260,1058450378654703779),(1261,1044931881915711525),(1262,1148547113099706558),(1263,16711639204),(1264,579413369298807706251911594146),(1265,855787295844130979),(1266,12684599409),(1267,7416352313939464470676),(1268,9298240005718480060540),(1269,252231819058356271),(1270,8523571270),(1271,69825498406943),(1272,69825498374175),(1273,499930348655099951),(1274,255039224765956199786408443908),(1275,77077544409609045745655966),(1276,17114316895),(1277,140202833830078),(1278,71637488735172820901052570),(1279,8670825501939333480621),(1280,132507057873052),(1281,1004406083547447455),(1282,12751970459),(1283,126456052408487),(1284,7969898756287098986644),(1285,8818561601159636050084),(1286,1062978720179642575),(1287,1099005316765728931),(1288,134705074364618),(1289,1085497268139319472),(1290,1139544862318485692),(1291,1117016417545879752),(1292,8523571262),(1293,65289632134584929007206536),(1294,1058467972921311439),(1295,7969898756287098986646),(1296,53880298102827),(1297,1053937981793312933),(1298,253),(1299,1144046261780742239),(1300,9371954918369550155922),(1301,134156190892195),(1302,8634112177563251769382),(1303,139653010940079),(1304,1135020367473262689),(1305,69825297080375),(1306,131957099831405),(1307,7248633924),(1308,5050909321196418182810300444950690),(1309,68726658187332),(1310,126452226678852),(1311,1144042956669296708),(1312,1135009372893577314),(1313,1144042956669296749),(1314,8338932739496235008195),(1315,8892402627248079315142),(1316,8670987650768714547362),(1317,8892402629447102578844),(1318,72846562340430663319314588),(1319,1135030264420122770),(1320,8818561578617231671459),(1321,1008928922883293336),(1322,4464440855001540362265),(1323,1053942376752324662),(1324,1071985916682657955),(1325,8560293671679284551816),(1326,1144028117624897718),(1327,279255616248537126),(1328,139653010899039),(1329,6912696375),(1330,12752183462),(1332,6510329873),(1333,136905574195431),(1334,21103076649220553042591711637287256068),(1335,572019280452116521),(1336,8560329705973391835302),(1337,571989592027619350),(1338,572015983460802601),(1339,999919522189000811),(1340,7181197362),(1341,1085498367919390893),(1342,569483248557709473859642834972),(1343,69825297080351),(1344,1008919577906888829),(1345,97314363261008),(1346,1085496718383702214),(1347,69826169520175),(1348,17115818597420148480787023611411087364),(1349,1139544861915447452),(1350,360328106927792153),(1351,2693476862731758125081),(1352,113261375971486),(1353,1004407183126167711),(1354,1071986469458256035),(1355,7248355364),(1356,598036),(1357,8523620374),(1358,102266125508775),(1359,8634085102639039438944),(1360,909391),(1361,6912811044),(1362,4899520520),(1363,13355319369),(1364,8523669583),(1365,136905372664009),(1366,136904701452441),(1367,9150639029325103300719),(1368,1117005968963780728),(1369,1466466),(1370,60480052314179),(1371,8389091373),(1372,4685972937716472815641),(1373,118479416146543790858043398),(1374,900763910636969992),(1375,900829332249911304),(1376,3800308534800416170025),(1377,104465886994595),(1378,120410617757855),(1379,51683154042906),(1380,508960090515644445),(1381,9372026984762365960366),(1382,104465887019102),(1383,563012083210625065),(1384,7969898756286897660052),(1385,6308831299),(1386,8707921669112615887011),(1387,68727060521005),(1388,1008889885857923127),(1389,508966136889843753),(1390,563012081197359145),(1391,1035937877672575030),(1392,7181492274),(1393,69826572542014),(1394,7),(1395,7584178249),(1396,69826572066863),(1397,69826572148783),(1398,7584202769),(1399,1220676),(1400,14315105791298295660616),(1401,77077839602568913606787197),(1402,13624737991),(1403,193133759398500078415725510660),(1404,14462675240287337824262),(1405,1098981675118174371),(1406,1080956277935153192),(1407,12027736546106405306390),(1408,123707810349209),(1409,1135026961388634207),(1410,1013428673683030152),(1411,1085491219751608480),(1412,69826572410959),(1413,6936818042713390014618),(1414,8892389116999288766630),(1415,69825901322319),(1416,6308798531),(1417,252231819058339862),(1418,2072764),(1419,846779545692692634),(1420,127008827916394),(1421,69827377897575),(1422,134705074364570),(1423,76776087713418246049636455),(1424,1148550411903025342),(1425,855786745484386458),(1426,1085491219751575712),(1427,70126184012814281074090120),(1428,255037108223340089959562477572),(1429,138554371817629),(1430,9002857882568285814946),(1431,7181131831),(1432,102266259726501),(1433,2072755),(1434,53332421304345),(1435,1053944575775580218),(1437,170849024859902946555495235588),(1438,17114579131),(1439,5152326321277065131352594903883922),(1440,1751954682080706564),(1441,596757225156504625426975752354),(1442,14647025561592578228228),(1443,58830784782391),(1444,8892393622247847714991),(1445,7158066367311622422583),(1446,571987942693027887),(1447,247725469041066003),(1448,69826572460111),(1449,34156213048128250493419567),(1450,1080995314088116392),(1451,8523726939),(1452,104466155454634),(1453,1098994319501852824),(1454,6308683807),(1455,56629748228121),(1456,17114603679),(1457,22971841336687916407193604),(1458,69518842717293552163242025),(1459,884741),(1460,1747465377849409540),(1461,132503903371437),(1462,8781695141206178521257),(1463,1044962120431878255),(1464,6577119251),(1465,1013414382380908697),(1466,8486326530506013032598),(1467,8707921672962852929743),(1468,8781695141208057569449),(1469,9150670551779085189215),(1470,8892393622247847977167),(1471,1085494518957334697),(1472,6510305302),(1473,75264155603631956639121544),(1474,1826967),(1475,139104597450939),(1476,12396784036264589008972),(1477,8892402629997261234383),(1478,8523571222),(1479,72241988511440084516347958),(1480,69826169856062),(1481,106665178718262),(1482,1062978718233223331),(1483,13691756731),(1484,107212853936277),(1485,8486340043501166444638),(1486,62129789821002),(1487,1085498367919587497),(1488,846779546565230749),(1490,8892402627796626964589),(1491,7969813182946242404488),(1492,12282150975),(1493,12752183319),(1494,57430913249739798144680103),(1495,671067132951470088),(1496,120410080764051),(1497,9372081032906099441784),(1498,14966120521),(1499,139104597450987),(1500,1098976176620372119),(1501,62129588420644),(1502,129207516225731),(1503,69825901084719),(1504,8523079702),(1506,69826572116015),(1507,831929862539108766377941991472),(1508,1099002568590778546),(1509,16040583295),(1510,17114259479),(1511,8523669551),(1512,7584178212),(1513,16711999657),(1514,140200014921894),(1515,508967238213836873),(1516,113263322398919),(1517,1098978925667958932),(1518,17114710203),(1519,140203907702971),(1520,8781713157805590405283),(1521,12617809941),(1522,1040455773703495846),(1524,274750366615412774),(1525,140203706245279),(1526,9003047036501145976984),(1527,1035911484024799287),(1528,571989592027619366),(1529,1144052852139499542),(1530,8781690634858308944030),(1531,1035941175671111782),(1532,131405465313438),(1533,8892235963821471350937),(1534,8560194570494699405465),(1535,70126220951329077374369958),(1536,8855509136350269907053),(1537,8560262138234951712904),(1538,70126184012813181226860680),(1539,1135020367473262716),(1540,1013431976446263449),(1541,8855513644349823500479),(1543,1148556459216978044),(1544,140203504623791),(1545,140203504943311),(1546,122060489244869),(1547,131956429430987),(1548,8855446083757605011665),(1549,15034171517),(1550,140202632339607),(1551,102265051635863),(1552,1080966173539803194),(1553,9297996782744386895935),(1554,9039945023850280157347),(1555,69826169856073),(1556,9039976580387847266495),(1557,8191340772502545481835),(1558,1044962118485696648),(1559,855784546461147305),(1561,8892393607402762928297),(1562,986400481130938538),(1564,8892389109850718036131),(1565,8892402629997194125513),(1566,14966841471),(1567,117571651816631147593515012),(1568,1148544913472209071),(1569,107212988154007),(1570,860289794953273506),(1573,927843789497942074),(1574,71335294344902343740719266),(1575,1098978925667991699),(1576,574474001000288147571924598946),(1577,8781695141206715383966),(1578,1085494517682479270),(1579,860282098304696475),(1580,2576143350272859703850055873200134),(1581,140203236245679),(1583,20771033326554860232521195013961465860),(1585,103365100150937),(1586,71939757254709658328064167),(1588,8670969634171383144620),(1589,1671357),(1590,1040432131183288470),(1591,1098990471211221145),(1592,17114710175),(1593,846771299221258388),(1594,71939646596776409353871518),(1595,92370051023005),(1596,73751042794076428299313298),(1597,127008827957394),(1598,1008910231185637528),(1599,127006345191593),(1601,1148550411634589886),(1602,1058469622188753103),(1603,1085498917339250839),(1604,1076489519061254295),(1605,13825990839),(1606,20770729048315706297718023624333590532),(1607,1144045711958466686),(1608,1144027566728003710),(1610,1008894837821472917),(1611,1085497266528575663),(1612,70126220951324678992240806),(1613,16980476108),(1614,8892371099299022782633),(1615,103366643867802),(1616,72241878051680066983215262),(1617,140203907334319),(1619,1040456320707346486),(1620,8560226110537645736072),(1621,860287595661549730),(1622,103365704229012),(1623,15235055764),(1624,1532079),(1625,574472490285780533497394913416),(1626,1085494515132055688),(1627,100617126535328),(1628,68727060840484),(1629,126458467950694),(1630,138553901924454),(1631,12215083159),(1632,72846562340430665466994858),(1633,72846562340430665466871964),(1634,1144052859521712196),(1635,139653010145405),(1636,8080529691030267969695),(1637,134154110296228),(1638,1135039063197188164),(1639,131956428742768),(1640,8892389113150192591044),(1641,1135039063197188132),(1642,1035951068121186399),(1643,1144052858850607199),(1644,9372026982013318266992),(1645,8855274894737781014583),(1646,60480321019942),(1647,1148538315395907738),(1648,138554169589859),(1649,102265185853589),(1650,8855274894738653503546),(1651,950363987530563738),(1652,120410080796831),(1653,1062978719843868847),(1654,927846539149467806),(1655,1135039055815073860),(1656,134154110255252),(1657,138554573144173),(1658,855787295844221103),(1661,123157517148214),(1662,8634112146777865838632),(1663,70729097265498519908925594),(1664,8191340763710882070687),(1665,131957099831356),(1666,120410684645538),(1667,138555109933176),(1668,9298212981914779746415),(1669,986394981894971547),(1671,72543150109230114912059504),(1672,120410684907682),(1673,999919527692681378),(1674,1121509019707834530),(1675,873798944970522770),(1676,72544183289055318365241440),(1677,1008908579635978298),(1678,9150670551780091879624),(1679,16980041876),(1681,134152700854420),(1682,986399931912011934),(1683,70730351788228314098262178),(1684,873802793596764306),(1685,9372026982006338330733),(1686,1098990471211155604),(1687,628946084140266739667870007454),(1688,8781713157804248031390),(1689,986391134409572499),(1691,9372026984762097385631),(1692,8670969634168966987923),(1693,837753097467387927),(1694,9003069578141601644703),(1695,76775977100566077822804142),(1696,113262516879511),(1697,2072817),(1698,8707723493685574607012),(1699,71939388288306286689861830),(1700,1080992568865448047),(1703,1148550411970019503),(1706,1085497268072218799),(1707,122608030015637),(1708,1144014369366753339),(1709,9371999958213577851006),(1710,8707921652069178908836),(1711,104466222538921),(1712,8855256880340144021558),(1713,999919526887252140),(1714,1062978719843958959),(1715,1135017065582485575),(1716,8302039250797919174832),(1717,120410080534679),(1718,123157785583674),(1719,138553499009082),(1720,106663500800151),(1721,927845989125308574),(1722,138554170409066),(1723,123158725107784),(1724,927842140230459543),(1725,986399381552259228),(1726,138554573062256),(1727,1098993770081616020),(1728,1121524415823651010),(1729,16711950489),(1730,1040435979809603759),(1731,76776087785532469634416786),(1732,628946084214071732561583390922),(1734,21103583714416332946942206356913963012),(1735,1013430326239125663),(1737,6863008542919232012345),(1738,873798943896707223),(1739,8855274924975357558894),(1740,56826228893425309376782393),(1741,1085491219281576092),(1742,113261980041366),(1743,15033409553),(1744,1085495618402132151),(1745,12175278980096028401733),(1746,8389410893),(1750,8389451853),(1751,132506252288153),(1752,11476992165),(1755,1071985918628880557),(1756,123707676033177),(1758,123709957996703),(1759,8302034746649272844305),(1762,152462619176768968098183432971709495508998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474100,get4 s2474100 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474100 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ee43d8831116d5 0xb0c160865d1b06 0x219c4d6864b04f6 0x20dc1bf8a3a90cf) (w 0x26b443388311016 0x2bc2b585690ae2 0x309c6ba45718ae6 0x2b02433cd77198e)) (q (w 0x219a43fc3210596 0x2bc2b985710ad2 0x204c66b8928913b 0x15cc0578569113a) (w 0x15c62b887750ae2 0x19645ba85230709 0x197451582871afe 0xa1c64581c28ae7))) (q (q (w 0x2df431b84388387 0xea40e183ef0bf2 0x194c2358469137e 0x19a41438573090a) (w 0xea632e856b0ad2 0x192c31bc27d19f5 0x250a48cc50b113b 0x24ce3e987e7072e)) (q (w 0x35bc2b883a91231 0x60c01c4919815e 0x11a451dc17d1287 0x15cc6658d8308d6) (w 0x63c44a4a678cba 0x2ce65598ac18542 0x5541aa4b6b8a16 0x11fc07c8ba71747)))) (q (q (q (w 0x21fc3f14bc382e2 0x2f0c5b587b90f9e 0x12432e8c6b14ce 0x15a4318856b0f9f) (w 0x31ac59c487f815e 0x21fc3fa8a678cba 0x142c05785690c62 0x11a451d8bec90ff)) (q (w 0x232c2b9847f08d6 0x21fc48c4a3b8cba 0xea4520487f8ae2 0x21fc28580af0ae2) (w 0xea431887ce8753 0x15a440185710ad6 0x220c1d4c87f015e 0x299a3e7c57111f6))) (q (q (w 0x20543e786310a16 0x15c447d83a90ad2 0x1f3e3ba83a9815e 0x9f43df82cb16c9) (w 0x1fa41908d830ff6 0x1f543fd87cf1476 0x15c447d88390ad6 0x333a1d4c0af0752)) (q (w 0x2c6c6be45719636 0x2ac69147cf8752 0xcec579487f831e 0x1f3c66386910d1a) (w 0x24542598d189233 0xea43e78cc71232 0x12cc2e388089477 0x24644d6868d0baa))))) (q (q (q (q (w 0x28ec2b787cf198e 0x2c7c42647cf815e 0xea46078919908a 0xdfc4c74a3b8f9e) (w 0x2d1c3f8498f9026 0x28ec48c883f122a 0x1f3e1d487cf1006 0x201248cc47b1195)) (q (w 0x24642ba4a3b99ca 0x2bc3e783a915e7 0xfa418b8718963f 0x17a18bc05b00ba) (w 0x332c678819d016e 0x19642918d87062e 0xa1c44888ed1456 0x24fc3f648ed8cba))) (q (q (w 0x2c6c6ac4a2b8a16 0x1f3c476850b1456 0xea451d80af163e 0x2fe4002889a9457) (w 0x183c3068239068a 0x1f3c51589fb0d1a 0x20541bf8cc48473 0x28ac58d8cd89457)) (q (w 0xea40578b1f0ade 0x8f438c4a2b8472 0xf1c605842b0862 0x28ac11ec9fb0d1a) (w 0x8e63e783a90472 0x28ae4c589191025 0x2114057884d0bb6 0x17545154b1f8752)))) (q (q (q (w 0x1f3c11c8b1f0d1a 0xdfc40a4239815e 0x28ae2b888828f9f 0x343a231c40508c5) (w 0x7341604b1f801a 0x2d1e1438077066e 0x2d966a485d71081 0x21325b5c0791a6d)) (q (w 0x7425f3c8450bb6 0x28ac4a64c0b84ae 0x2bcc0574a2b9106 0x2bc3ba88ed0752) (w 0x1dd2476c3a90472 0x66446e4c0d8472 0x26346c180110516 0x2ef405782390cba))) (q (q (w 0x2bcc13e864b0a12 0x1fec47687e9181a 0x2be11c80af0752 0x2bc4188d4914ed) (w 0x8e41d48839106e 0x183419e8bf6815f 0x27ec11e868d04b6 0x2bc11c83a90eea)) (q (w 0x196c2e4895e815f 0x8f654d88268473 0xc62057ca25015d 0x142c49943a98cb6) (w 0x4b405d45c99012 0x2bc47e40bb813a 0x5f44a188dc815f 0x5f6143846b08d2)))))) (q (q (q (q (q (w 0x20ba46ec22f00bd 0x5fe416882502fe 0x1f322b8c571198d 0x13ec1ac48ed92d2) (w 0x74412c82570c8a 0x9dc0f881f30306 0x24ce23d866c89f7 0x167a336c47f0cd9)) (q (w 0x1fa24afcd651662 0x26b4325498d97de 0x2cc61a28c4a95e7 0x15025f7c5dd10a5) (w 0x214c34c85df0356 0x323a0d5c86b0d5a 0xfe41af468b8d16 0x282e3298a0a86bf))) (q (q (w 0x29321fcc3f91b45 0xa1c5d04a4d8a4a 0x255629089549743 0x1b825b2c53916c9) (w 0x197462746e184e2 0x303e00a8c50981b 0x2182613c1591a01 0x3c4ab4861866e)) (q (w 0x27f614489fc92af 0x9a043c059010d 0xa2467f4027801e 0x30de1978cf49863) (w 0x99a59fc655167d 0x1cf412e42678106 0x5f6327817c84bb 0x1684675840907e5)))) (q (q (q (w 0x23442ad8bf504a6 0x1474271868f02b2 0x311e303868d09be 0x2d925d0c30b1741) (w 0xc4c0434b658c42 0x2cfe14b8b3e810f 0x59e23e81670a01 0x2c007800d0e45)) (q (w 0x2aae2408aaa9893 0x26b2627ca3b1005 0x16c44234c518752 0x14548889a98bb) (w 0x319e43e886898c3 0x35ca1b4c4b306d1 0x1e19c8a65000e 0xda4640c93f0fcd))) (q (q (w 0x139c2748d6f000e 0x1072003ca25015e 0x17221b4c5730ca6 0x2274520441d8966) (w 0x2bc0ac8157115e 0x15a420e4573944a 0x289452088fd0ad6 0x219c4948812883b)) (q (w 0x15a4242808706d2 0x107433386691366 0x2bc260857309da 0x28946b78007144a) (w 0x1076003857106d3 0x10744268be70d05 0x1c1b480af0982 0x1dd2003c65d144a))))) (q (q (q (q (w 0x142c003c007144a 0x1e0038c510eea 0x7cc0f7824b03a1 0x1c5128d0686d3) (w 0x10764a28892800f 0x1fca242c47f174d 0x2804321457194c6 0x28cc49487e28ae7)) (q (w 0x219e635835a8b93 0x137c26085c90ae1 0x1aba2e4c0af0e6e 0x23a41ad8c6b0c62) (w 0x35ca318c26f0bf6 0x322c16084f700ae 0x172402bc669050e 0x172605784e109ba))) (q (q (w 0x172444ecb9b1071 0x137402b84df0982 0xf122e4c0af09c2 0x35843f843c58192) (w 0x28942b88a3311d3 0x137c26085c9113a 0x2bc27084dd00ae 0x22762918bc88b93)) (q (w 0x73a4a2c7610739 0xd043484b9b87e2 0xe6455a4bc989d2 0x314614782c0956b) (w 0xe72591cb23041d 0x2ec43934b119622 0x323e05d8c309763 0x1e82440c8810ba5)))) (q (q (q (w 0x8be6d8819f045e 0x1e862fd82091981 0x324e05a80cd0151 0x45c17a8c39172d) (w 0x1e8466085f9001a 0x1e8614485250416 0x2d16140827f1689 0xe1261cc65b1361)) (q (w 0xcb4457889d13b2 0x197414483010546 0x33064b087c6994b 0xbbc344c31b0d11) (w 0x263c660866b1b62 0x213466b87f117ce 0x1c144830113be 0x12cc512865d0cc2))) (q (q (w 0x28aa335ca2502fe 0x28943ba866b194a 0x8a2335c661000e 0x199c658835303d2) (w 0x277c180866b0666 0x19ae33080070cba 0x2b024c7c7210be1 0x15a447e4a2b8a16)) (q (w 0x12cc51588129583 0xa2418082391582 0x288c6d84a2b8cba 0x1c515866a9447) (w 0x1745334a2b8cc2 0x26cc560819f1012 0x277c32e866b0f42 0x20223d0c661000e))))))) (q (q (q (q (q (q (w 0x179405d898b1556 0x1e84511882705ea 0x277c515882f0a16 0xc04151866b1962) (w 0x197433080070512 0x1e8633582390eea 0xccc48e8db105dd 0xa244ef83010f42)) (q (w 0x1e33080070cd6 0xd4a335c64f0ccd 0xe2a3d0c35918fa 0xdb460149b3881e) (w 0x23444574a2b87a2 0x102c2324a679136 0x35d2232c3d307a2 0xbd2652c6730b52))) (q (q (w 0x2a8c41b4b0b9616 0x33160de81f09547 0x1e9435d426d84da 0x174a35dc7510ef6) (w 0x1e82667c05b00b2 0x2ba3d0c26f066a 0x1e45cd4cd9967a 0xf0c0384b9b80ee)) (q (w 0xf0e5cd811710f2 0x23a63f988e90fd1 0x1efe3df8b1b0f85 0x2ef46c3830113b1) (w 0x2ec1514b9b90f2 0xba4215850302e2 0x9c1f7849d111e 0xa545cd8331065e)))) (q (q (q (w 0x26c443c8bbd1b0e 0x6646474b9b800e 0x277c180819d0546 0x1c4488b9b0512) (w 0x22442ba88fc9123 0x5c423f85008aeb 0x31441258d729123 0x19a419684f706b2)) (q (w 0x323e0b781349737 0x9a242c1710909 0x137427089b11962 0x1fea2bac0070aea) (w 0x33965128c4f989e 0x15d600385750b92 0x8140fd8d6300e5 0x339c24d41fb90f2))) (q (q (w 0x13ec397420583f6 0xd540b880ba89f7 0x122397c30110be 0x2f0e3368bc30ad6) (w 0xbd46d8856b09f5 0xcb45e180410176 0x277c18082a30e5e 0x13ee00385750512)) (q (w 0x17243fd89290fe9 0x1c27d80af0982 0x13ee27083c2815f 0xbd22bac5130b09) (w 0x36c40b8872f8176 0x32c4114835b0546 0x22a414489df0602 0x1cdc00380af08f6))))) (q (q (q (q (w 0x313a454c007015e 0x22a451287370b92 0x31a2057c007015e 0x197405745c980ba) (w 0x1c26f8cd88e6f 0x10d42ab47378e6e 0x10b42a848a98aa6 0x2fe42a84bc38862)) (q (w 0x17645eb4cd98aae 0x1c9c00b872d0e46 0x1c8e290851f1632 0xec01a8c17079d) (w 0x2f5e43c84991a4e 0x156c39f81891991 0x6246648c5299cf 0x28e20e2c553038a))) (q (q (w 0xe846074cf58c36 0xec60b830e981f 0x21e424c8d270e46 0x1474290851f0ca6) (w 0x28c438b430f8e6e 0xe9c39f860b19ef 0x3286650873e99f3 0x33fe52c860b0019)) (q (w 0x125c177841111b9 0x8140fd8a0b0222 0xe1c32c8ce70c36 0x81639b8b3f1242) (w 0x155c2a882590c35 0xec01a8b8291bb 0x14843918c151832 0x1d25c1c6530a3e)))) (q (q (q (w 0x21e43048bbd14b2 0x11a469284989833 0x2032680c07b00f2 0x34fc67c4d07952e) (w 0x1dc403985571a1b 0xc0c4ec80390076 0x21e439b8bbd18d2 0x343e24d81171872)) (q (w 0x7ec6b1830313ad 0x346459f88889a33 0x126c08b8d0f1a5e 0x34346504d0f8e6e) (w 0x1cdc682803b0ee2 0xf0c67f8ca188d2 0x343c61c88790e6e 0x119c1d382049a1b))) (q (q (w 0x343c234864f10f2 0x81661c8d0d0b9a 0x71430d825516b1 0x343449082050ac6) (w 0x1cdc687865708d2 0x15945eb41c590f2 0x148428e830f0e46 0x21e439b86530a3e)) (q (w 0x2e5c5d6855a840b 0xf8c21689550aca 0xc3e03d84311786 0x104421584270ab5) (w 0xbbc0ff805f08cf 0x2cfc1c3830113c6 0x277a0ffcc390b9a 0x7fc2b188a91286)))))) (q (q (q (q (q (w 0x2484187849d0222 0x8140e28c191a02 0x22220e2c73710f2 0x2e0c39b41ff8512) (w 0x1c8e1d28858861f 0x1cdc6888921182a 0x196c5c3430f861e 0x33641b7803a90b3)) (q (w 0x2cfe24c849b022e 0x2e0e01c803b0aad 0x2e1e5c18469167d 0x2eb643c87370aba) (w 0x3408b8b1d0ccd 0x15745d6888b9116 0x14845274b1d8e6e 0x19ac24c4a4f8a3e))) (q (q (w 0x293c58e8bad9786 0x216443c87370aba 0xa5c43241c5838a 0x95c2ad4b1d88d6) (w 0x24841b78cf504b6 0x268417584a10752 0x2c745c3865b10ca 0x11a41d4892084af)) (q (w 0x171212bcb1d04ae 0x82c33e82f50222 0x186a175c295061a 0xcc446845c584b6) (w 0x95c17585c50aa6 0x21960e2865b0e6e 0x158c1d383310e7d 0x5417585c510ca)))) (q (q (q (w 0x71439b8b1d04ae 0x154a12bc2050cb6 0xbae66c88d1110a 0x2196234846b1705) (w 0x45c08c8bbd19f1 0x1cdc2b182570936 0x11ac0388ca09343 0x95e12b89a108d2)) (q (w 0x2686234846b1241 0xcbc17582571a5d 0x95e0e287370662 0x71412b833119d9) (w 0x4641874205840a 0x8146888a1d0942 0x2f0c2168a3884af 0x1cdc19682570862))) (q (q (w 0x95e102807b038a 0xc3e218842d12a9 0x28e61f78609111d 0x2c76454818313bd) (w 0x125c2334b878e6e 0x60c0c282f5186a 0x173418089df0336 0x7fc51c8b871b02)) (q (w 0x95c00a82951872 0x1d212bc2050e6e 0x95c28f852110f2 0xbaa102c737040a) (w 0x1cdc2ae82578662 0x25fa0e2c205038a 0x2f0c2a884a1074a 0x157443281c50bfe))))) (q (q (q (q (w 0x712175c737040a 0x8142ae82eb163a 0x21e452741c58e6e 0x1cdc1028859038a) (w 0x3c305876a838b 0x81643c8b8307e2 0x1724102833109f5 0x71461c873710ca)) (q (w 0x195c68a823a840b 0x1dc439385d5132a 0x15940ff846908d6 0x33fa102c737040a) (w 0x81412b82eb8786 0xcc417542578e6e 0x1cfa175c737040a 0xe9c175800d0c16))) (q (q (w 0x4400a82570ac6 0x2032102c737040a 0x7fa12bc80f0bb2 0xbae10287371342) (w 0xe9a1e1c06f1a0d 0x119e46e866508f6 0x1dc198861b19cd 0x13ee14a80150022)) (q (w 0xe9c27d8cb10019 0x7fc32784670ac6 0x1cdc10282eb002a 0x170c2cd4205838a) (w 0x21e459f42038406 0x1cdc102855d10ca 0x1cdc102855d1116 0x28e41f78d12840b)))) (q (q (q (w 0x1cdc5e1849885d7 0x21e449044679a22 0x119c2e680a50e46 0x8141758c391a22) (w 0x197450744678e6e 0x13ee39b8467052a 0x30d2227c3e3089d 0x113c4ef81850336)) (q (w 0x13ec3358d810b9a 0xbac61c8467002a 0x71639b81c5040a 0x8140e2855d1759) (w 0x8bc4ef41c58e6e 0x1c9c4c28c2a840b 0x21e458c80170e62 0x714290851f0ca6))) (q (q (w 0x23f20e2cc390e6e 0x1cdc0e2822f8aba 0x94412a8552838b 0x93c125855285d7) (w 0x119e59182f6889f 0x13ee21984370aa1 0x277c1808db105e9 0x195c32787371172)) (q (w 0x7fe0e281ff092a 0x83a24ac11710bd 0xa5c23345c98442 0x329a332c07700e2) (w 0x814290851f1696 0x23f42b18049090a 0x130426e8b9b1172 0x7fc290864d038a)))))))) (q (q (q (q (q (q (q (w 0x34cc51442058e6e 0x148428f81c5145e 0x81639b820503fe 0x81408b81590cc9) (w 0x7fc28f85210a3a 0x316a0e2c737038a 0x139c67b41ff867e 0x30e459e8c5b13f6)) (q (w 0x2f240e287370666 0x182c2d041c5838a 0xcfe63c8768840b 0x2de2242c1c11931) (w 0xce4044466b8c16 0x139c274800e8113 0x1c9e1488a0e8e47 0x21221a1c34318b5))) (q (q (w 0xd423b5c83d0b52 0xcec620477182ca 0x222e19e8bf490b3 0x7ce139819d03e5) (w 0xfa40868a010ce9 0x9ce5de84990936 0x1a4a33ac8e11025 0x7b246ec33b0c1e)) (q (w 0xe841bb49218ace 0xf9c038811a92ff 0x6f45ea411b80b6 0x268657e87dc87cf) (w 0x2db2012c55f0049 0xb243f349fb8ace 0x192c0d0887d04f6 0x28b4289839b0732)))) (q (q (q (w 0x319a507c0bd104a 0x28a63fd87e1113e 0x27d644f89f510d1 0x248613581bf1241) (w 0x28b61bd875300dd 0x28a63fd83991451 0x27d641b89f50fe1 0x21a44fa81a11349)) (q (w 0x283c25988370a26 0x28a2434c0bd116a 0x192c4738a410c6e 0x1dd231bc0bd116a) (w 0x51c43486370a26 0x35f46ba847508e6 0xcec31bc4c1144a 0x26dc19d8ca30f2a))) (q (q (w 0x11cc1e2847490d3 0x32a1e2c64b0a2e 0x1c54603402f805e 0x34391800b144a) (w 0x139e43484e709d2 0x1a4238acc171951 0x21a627387238676 0x1dd2263c4c716b9)) (q (w 0x298c3f3496b92d6 0x144c52049a58ff2 0x2b9c3fa49f5907e 0x6b60d682b4941f) (w 0x1fe2507ca0f0ff9 0x31c3b04a299902 0x2742517c6b90d32 0x144c5144a41835e))))) (q (q (q (q (w 0xd041784a29904a 0x14843b44a4f822e 0x293c6034afd8c9a 0x26a418082890c22) (w 0x192a58ec4e710d2 0x31c5894b2399c2 0x1ac43568003145e 0x2d2e13e8b22967f)) (q (w 0x28943f88b1d1006 0x2a0258ec4e7122a 0x18441808289149e 0x2c7427388691352) (w 0x1f9c59788269353 0x2c744d484b30ff2 0x1a424d4c4e7122a 0x20da527c33309ce))) (q (q (w 0x28a441349f593ea 0x7424fac9f50966 0x27d2514cbfd0306 0x26a64d48a4f144a) (w 0x26a24faccdd107d 0x91c4d4c4e7122a 0x14741a28bf49503 0x72a1a2c9dd0c0e)) (q (w 0x14744454b1d8312 0x21a427389dd0c0e 0x177c520488b9352 0x293c540896a93bb) (w 0x293c3ba89a50966 0x6aa445c88b1502 0x192c44f84bd050a 0x142c09b8ad71b4a)))) (q (q (q (w 0x1e7c41687171052 0x2ef443041ab916a 0x12cc60389d10342 0x2b9455a8d6f0356) (w 0x2c8434b85d50eea 0x139c44583450672 0x2a0452789a910d2 0xc7406382bc8357)) (q (w 0x2ad45178699035e 0x2da20d7c27d12ca 0x139c60942bd95ae 0xfd20d5c9a90356) (w 0x126c24c800b0236 0xc7627489b48237 0xd160d584df0e45 0xfd632589010569))) (q (q (w 0x1892273c7730355 0x1ae220bc4171382 0x34392426184c2 0xaa2274c00f0016) (w 0x139c5b08c4b165e 0x245234bc1ab068a 0x1a5c391c1ab09be 0x1a5c5b084e88d2f)) (q (w 0x140a1a2c3450356 0x6ac26f8cdf0256 0x1a34215843100f2 0x139c0d584df068a) (w 0x16ac5168a368257 0x3c58f43458b4e 0x25c186867a8b4f 0xc5c2c68c9a812f)))))) (q (q (q (q (q (w 0x25c18c864f1422 0x6ac26f80230d22 0x8c36f86908047 0xb82011c1ab09be) (w 0x1a64033810303f2 0xaf425d86b7035e 0x192c28a851715ae 0x1bdc025802b04fa)) (q (w 0x2c0068bf70552 0x175418d8bbd1896 0x1a3434889b716c2 0x139c39180230af6) (w 0x4ac0d584df1336 0x170c3be863e8047 0x1a342fb85a680cf 0x6ac26f8c11063a))) (q (q (w 0x23745b085a6812f 0x6c2081c1ab09be 0x17dc5908beb0666 0x137c4cd88dd0206) (w 0x4ac01180970356 0x4ac0d584df1826 0x20fc4ad88448047 0x13040118a25109a)) (q (w 0x40e2ec8b9c812f 0x1412095c22306d5 0x14ba0d5c42b086e 0x5944f341af8f9e) (w 0x12a441141b1819a 0x88e0aa834683f3 0xb861d5801301ad 0x103c626864712b9)))) (q (q (q (w 0x7ba186c3791246 0xc5e06b81990372 0x1dc170431d806e 0x17a170c1d100f6) (w 0x102c1b5cc6b195a 0x28241e983d102d6 0x23441a844df808a 0x1ec03b826b03e2)) (q (w 0xd4415f81d089cf 0xdda28bc4e703e2 0xa1c68b8cf10c9e 0x32fc09a467b819e) (w 0xefe07583bf0cf6 0xe240098ba301ad 0x9dc38a83bf079e 0x114635805f0a2e))) (q (q (w 0x67407480eb08fa 0x128c41043bf8332 0x25744bb8c1b0cf7 0x9640e8469782fe) (w 0x1a5c13b864103e2 0xdc14680a31222 0xde44918383081e 0x20e234bc199079e)) (q (w 0x2a6c51386b79186 0x1b7e0bf847517e6 0x15b422d86cb0d2d 0xa3406789110dbe) (w 0x3a423e80bd008a 0x1b2c1e74697831e 0x1c8e022856d08b6 0x1dc40f486cb1965))))) (q (q (q (q (w 0x347c32b80d702aa 0x3a402283151222 0x1c960cc8697006e 0x1c941c187230dbd) (w 0x11f405e8697006e 0x190234bc199031e 0x149c0d88a010266 0x1a5c22d8373006e)) (q (w 0x60c28b8c6b0626 0x9dc2b68bfb17fa 0x4ce07580e9008a 0x32bc488818f0dbd) (w 0x1b2c1df43738caa 0x35c0aa877103d2 0x31ac4888d1f051a 0xdcc0c786970dbe))) (q (q (w 0x2f423e80e90266 0x5fc2598bf286e7 0x4cc1b9829f062a 0x4ce074847d017a) (w 0x306c4168b811041 0x8c23e80bd06e7 0x10e21dfc3150266 0x292430683e5183a)) (q (w 0x1a5e60d8cd28a4f 0x4d402f844d0a4e 0xa3448882a30c9a 0xce406b8005197e) (w 0xd541358333067a 0x63c498802306b6 0x149e456829f033a 0x149a33dc67b1059)))) (q (q (q (w 0x11f407480eb077e 0x127c1b941338266 0x2844888923017a 0xe0c01b828d0146) (w 0x159c0228c2d08fa 0xf3a050c0e90266 0x155a1dfc3a3089a 0xd441d0852783c6)) (q (w 0x3340aa807118f6 0x3ac14f84e7000a 0x4cc2b38045185a 0x11a41b9472381d2) (w 0x1c463d83a11966 0x7c2392c0bd019a 0xefa3b9c1bf04d6 0x4cc2b380450142))) (q (q (w 0x193432a8cf08143 0x219c14f81e30aae 0x141d180a118d6 0x159c3b980e901d6) (w 0x31aa050c0450266 0x1e439183150e4a 0x4cc2b38c2d0142 0x17a050c04508fa)) (q (w 0x102c074cc6b0bce 0xe8405c83d307a2 0x5540b280711412 0x11461680a1019a) (w 0x236406b40cd8ace 0xf4c05a842b1456 0x33400283a309be 0x28402285670ee6))))))) (q (q (q (q (q (q (w 0x17c1388516819b 0x3ae1c2838318d6 0x1406b826b1989 0xe1407583d1073e) (w 0x2d405c80e7062e 0x4ce06680a1008a 0x7c40cc81bd05c1 0x334022826b17fa)) (q (w 0x1b7a0dec0a109be 0x7c413b834d0d26 0x24441b481d1031e 0xc74008828d019e) (w 0x1452d839f086a 0x282426f8171037a 0x28405e80450266 0x306c33d4133819a))) (q (q (w 0x10346b5867d037b 0xa6c1b7805f08b2 0xda41e8819d053a 0x1e4593838501d6) (w 0x2e406680d1008a 0x28409981651412 0x3ac00a8c0481d7 0x284022813300f2)) (q (w 0x197c15040eb819a 0x6641458133862a 0xc5e22c84fe85c3 0x6f218ec37908dd) (w 0xc741e68c171ad6 0x55c2b682e1062e 0x6f21b4c15501d2 0x10342028d6b1132)))) (q (q (q (w 0xe141c183cd08b2 0x55407480ab06d2 0x35ac51281bc86d3 0xeac1b7815709fe) (w 0x282405c83690772 0x284022807902ca 0xca1b4c0eb019a 0x24441b943ab8046)) (q (w 0x35c0b880e7051a 0x2f40228369174e 0x3ac2b783ab0142 0x5c41b94369819a) (w 0x28405e8a091a3e 0x334075856f0756 0xeac0de437386d2 0x3ac215c56f0773))) (q (q (w 0xe7c50d40cd819a 0x17c1a883831916 0x25241c2819d03d2 0xb8618a865f05c2) (w 0xf3421ac38d08ed 0xf3602280a1017a 0x1164002833501d1 0xc741e640e988a6)) (q (w 0x39c17080cd01d2 0x3441b980ab0172 0x3ac050804506d2 0x33605c8ad08143) (w 0x3a6275802309d9 0x3ae0cc81b70019 0x594022890901d1 0x10aa0dbc0a1143e))))) (q (q (q (q (w 0x24240db8a5b0ace 0x6de51280a1008a 0x28402289090379 0x9c45fe42e1944a) (w 0x113402f8369833a 0x1142b383a307a6 0x32cc02f4373819a 0x674688839f1456)) (q (w 0x7c45fe81830072 0x1c1d580b5019a 0x284022890901ee 0xc741ea439f86e6) (w 0xe7c138805f089a 0x242417080070756 0x28407b80ab019a 0x6f2170c373008a))) (q (q (w 0xec1b8836f0932 0x6dc170816501d6 0x3dc05a8909144a 0x6de0508a1f008a) (w 0x119420581f300bd 0x300a18ecb2707a2 0x1142b38773001e 0xb840508a1f02ca)) (q (w 0xeac18e4373836e 0x6dc1b981bd000e 0x24240668a2505c2 0xe2066c0a1008a) (w 0x116c5fd83cf0706 0x12620dbc04504ee 0x6dc01387151a0a 0x120402280230756)))) (q (q (q (w 0xdac0de847d01d2 0x3ac066847d01de 0x6dc02f42e1808a 0x6f20dbc04503e6) (w 0xdce066831d88fa 0x9ac273829b17f9 0x9c050804501e6 0xdcc01183ab036e)) (q (w 0x3ac066848105c2 0x21e40b94027808a 0xf3a075c1bd0e2a 0x3ac22d8641081e) (w 0xee407481f117f2 0x2d4005836b04d6 0x11f42408045004e 0x28a40f84027819a))) (q (q (w 0x2f9c31540eb808a 0xf3c6be84b30876 0x5fc3ba846f06f2 0x97c13b81bd0046) (w 0xcdc3b842e18772 0xb845fe80eb0536 0x33423e84810772 0x1140b280f300ee)) (q (w 0x5ac4f343738142 0xc321cfc0a10172 0xa1c1a582a30c9a 0xf3c45788bb0306) (w 0x11340f880eb17fa 0x279c1dc82e100ba 0x1204050804506d6 0x9c03d80cd08fa)))))) (q (q (q (q (q (w 0xd6a013c39f06e6 0xee41708bfd0536 0x3bc23e8481008a 0x335a013c0cd004e) (w 0x8c0bf84730966 0x237c3ba40eb837a 0x3ac13b8bfb0342 0x33423e8027071a)) (q (w 0x3ae13b8bfa804f 0x2ff2077c0230379 0x2844f3829f069e 0xb863bc87308537) (w 0xc36066847d1835 0xc3401184b302fd 0x14ca186c0cd08fa 0xc3441b850b08da))) (q (q (w 0x11f41dc829b031e 0x9c05580cd0902 0x224c2ea8ba4861b 0x116c3ba837393a2) (w 0xc3413b8bfb0342 0xdac1dc829b031e 0xe7c23e80270156 0x9e51280cd0902)) (q (w 0xc3632a865706ed 0xda6013856706d1 0x11a40668a250639 0x11f438a851f12fe) (w 0x33402280270ace 0x17544a58c90863b 0x1c41708c530046 0xefc18e82e18e5a)))) (q (q (q (w 0x30b43b980cd08fa 0x17c01380450ace 0xc76512839f06d2 0x159c1c1807505c1) (w 0xc741d082e08773 0x33423e83b9077e 0x1142b38c2d0ee6 0xe7c1b4805f004e)) (q (w 0x193445442e1944a 0xc761a781e30546 0x154424c86090d2d 0xa8c326864f09f6) (w 0xe8c38a828d144a 0xa6c0c780cd08fa 0xb8405a81b10016 0x11401385670ee6))) (q (q (w 0xf366818cd28773 0xa6c0c78a250c12 0xb8405a81b10016 0x11401385670ee6) (w 0xf321e7c3b905f2 0xc0454e83cf0b3a 0xc740f883b905f2 0xefc38a818f081e)) (q (w 0x2c4f3829b0746 0xb8414680b50362 0x1142b3877308fa 0xda402f80a1004e) (w 0x3360668a25073e 0xefc2ff840f0c81 0xe844a141b188b6 0x59407980b5036e))))) (q (q (q (q (w 0x32d45fe81b11522 0xda402f80cd04ee 0x9c2b38773185a 0x9e02280a1073e) (w 0x11cc06580010739 0x11635186fd08ea 0x11ba050c15701d1 0x2f345c040cb90fe)) (q (w 0x14742b28484819b 0x6de251882c8363 0x204a14dc44f1235 0xc7623782e186fe) (w 0x16a440d43698952 0x290c426439f9042 0x297c69d82ba8773 0xf3e52b87f0879b))) (q (q (w 0x29c21e8ccfb0fe1 0x11a42358b830376 0x26c19f43d58ca6 0x102e0c1809b8ed2) (w 0x8c3d7442b915e 0x61c5d8444d8f36 0x1f241438c6e889f 0x116e16682d10fe6)) (q (w 0x299445781c70135 0x2a22232c2870cba 0x21f42a285430bbe 0x2dbc5fb4481818e) (w 0x137e54889810d06 0x2382273c56b1155 0x15a46248bf70352 0x3184154822f11fa)))) (q (q (q (w 0x2c01a84e70ece 0x139e548800f001a 0x324426289850d05 0x5c25187050046) (w 0x34005800f09ce 0x13b6267897489d7 0x5c5fb87370f3a 0x34007800b09ce)) (q (w 0xcfc13d892e89cf 0x2a444e6856509d2 0x34007800b0076 0x150e2548c068a2f) (w 0xaa428b8b5f17ed 0x1c740028a910e96 0x1c5c23d8c4908fe 0x145e47e866309d6))) (q (q (w 0x3141658a730e1d 0x299c19f82a90512 0x324427385650ece 0x1c7447e86630a2e) (w 0x3c005800508fe 0x232c2758717001a 0xd454881f089cf 0x13ae007800d0016)) (q (w 0xc6c28bcd290e8d 0x2ad434284d90902 0xac2ed8975130e 0x2aa41cb86f70096) (w 0x179c45585a68bcf 0x2c01a8a910066 0x139c33f800f001a 0x1e72019cc4917ee))))))))) (q (q (q (q (q (q (q (q (w 0x31245fb80330f5a 0x137c2b085a68067 0x3c005803b12b6 0x2c6439f44df801a) (w 0xec34184df0baa 0x137e005800d001e 0x2f14339892d152d 0x12c015801712ae)) (q (w 0x3c006800b0dee 0x15562b085548b4f 0x19cc09484bb0b4d 0x234c3a345a792ae) (w 0x3c006800b0b4e 0x9dc27545a7800a 0x136426b85a70ac2 0xcc5128c0709be))) (q (q (w 0x15b40f840339892 0x7c601a8d8704ee 0xffc0218ae910c5 0x5c4ab86250c4e) (w 0x1bdc0158a910aaa 0x3c006800b0076 0x191c207838889bf 0x186c13b845f0eca)) (q (w 0x1a0c26c84d709be 0x7c42b385590baa 0xec01a8a910cde 0x13c4006800f0016) (w 0xce01983ad0cfe 0xd613b856d13a5 0x2c0198a250e61 0x150a019c00f001a)))) (q (q (q (w 0x7c6011879d144a 0xe5c4c384d10901 0x32421c4c4cd1252 0xce019848183e2) (w 0xcc38b8a251461 0xb265c982c88067 0x47402c830b13c1 0x34005828908ce)) (q (w 0xb343a587468617 0x1a6400d83fc899b 0x262406280c71652 0x50428a85450346) (w 0x150432482b9056a 0x133200dc1a9059a 0x3c0068a910016 0x1d9c2738ab1000a))) (q (q (w 0xcb416441a38066 0x1454882c98e8e 0xff6007800d0016 0x12c01586810036) (w 0x1d9c0f88c910dee 0x2c2738ab10066 0xf12266c00d001e 0x1bdc0258475055e)) (q (w 0x17bc006800f0016 0x7c464884cd0d06 0x2c0028a910592 0x2ca2002c00d001e) (w 0xa0413f82b10286 0x6a424782bb0c92 0x1a1c2f783fd059a 0x1bdc02580050d0a))))) (q (q (q (q (w 0xcc3b381f11922 0x3c00584e71562 0x6a45f84005801a 0x70c3a34143859a) (w 0x2c002870f0286 0x139c558800f001a 0x7c464880330ece 0x194c28e811a800b)) (q (w 0x145fb800f001a 0x130426787050e7e 0xec34286870baa 0x2c006800517ee) (w 0xc8428b411b801e 0x2c387811b0636 0x2d8a08dc00f001a 0x250410981290702))) (q (q (w 0x2c6428e82ef041e 0x1bdc0258bf50a12 0x2894603800517ee 0x46c180828905aa) (w 0x2c006800f0636 0x194c615830a8287 0x64c5b141c389d2 0x1bc286837d0252)) (q (w 0x2d0c2af8c491282 0x12c274861b0386 0xcc3b3803b0dee 0x34a416a800517ee) (w 0x1754005800d001e 0x4a41ff8b628077 0x12c4ab86730c4a 0x5c56782d50dee)))) (q (q (q (w 0x1a0c260803b0bea 0x2c33f811b0636 0x145fb800d001e 0x50c2ea80330ece) (w 0xbfa00bca25180e 0x250403781290326 0x1bdc01587590dde 0x46c16a80330ece)) (q (w 0x1364006800f0016 0x301c00b86870d0a 0x2c645fa400f944a 0x5c34285d5001e) (w 0x12040028bf70016 0x3e57387ea8017 0x5e53883710aad 0xae1518db10e5d))) (q (q (w 0x1a1a019c37f0f71 0x11ba01dc683048a 0x3132025c69d06ba 0xdb400a805d081e) (w 0x50e11082788237 0x291a0e1c51d1619 0x319422341f18746 0x266c5ef842f17ca)) (q (w 0x1222110c51d0bfe 0xac6281850108be 0xb2630085ff0015 0x704185c5610385) (w 0xdb607f83f286bb 0xff65cb833106ad 0x14741f9886506d9 0x1dc1fe820c86db)))))) (q (q (q (q (q (w 0x120628e8b7e87e7 0x154c0b181bb07e5 0x2c2e186af0a3a 0x115c31f8a010902) (w 0x58e2b085f50c8a 0x14742d0836d1509 0xc2c0dd85c30bea 0x115c240800b02c6)) (q (w 0x17d431f86af0c8a 0x117431e41638ac2 0x9dc0b1430b8b82 0x1904202859882c7) (w 0xdb62fa851d0b82 0x118401389370f91 0x19042a8838d084e 0xd743f985f50a3a))) (q (q (w 0x158413b836d02c6 0x58c2df888287e7 0x5441a8416387e6 0x1d4039800a87e7) (w 0x322c63f407180e2 0x158413b81ec80e7 0x206c5e8881c80eb 0x12063138846884f)) (q (w 0x120624086271b2d 0x123e3f682cf0f85 0x11a6235846900e1 0x11ae3e482cf0fe5) (w 0x7aa266c8d10dc1 0x2132268c35101da 0x1a0c0fc44df8d06 0x1a140fc44df89be)))) (q (q (q (w 0x2084267884c89d3 0x175430384df09d2 0xa246bd8c450b42 0x204a275c31b0a3a) (w 0xcc40054517952e 0x94e62282530a83 0x2214674860709d1 0x145c12985a10baa)) (q (w 0xa8c3278377074a 0x9c28e807109d6 0xc6c14f818f1262 0x54464944eb86a2) (w 0x8140054543851a 0x156a2a2c51d04a6 0x10d42aac55103ca 0x168462b80a9017a))) (q (q (w 0x193c2a185450c12 0xd44275828d0546 0x10d614f89310a3a 0x79c2ab86cb01e5) (w 0x168c21a81e903c6 0xf2c01389b30a3a 0x333c1b58409053e 0x15146af41e7944a)) (q (w 0x6f221ac9310016 0xe9421980711a72 0xf2c498843500f6 0x2894667836b0812) (w 0x10d60f3816502e2 0x1554304860b0015 0xa7c0f38165086a 0x7a429341e78a3a))))) (q (q (q (q (w 0xc6c274851683d3 0x1c444e81e906a2 0x63c0cc829d0532 0x59405a80270a3a) (w 0x1c40dd818c83d3 0x10d6150864f06ee 0x194432b830d1a79 0x2d428e81e9086a)) (q (w 0x181c305858f0016 0x26cc2d185d50b1a 0x7a60f38027144a 0xc7423784a91379) (w 0x6ec01c8763086b 0x26cc28e81e90ab6 0x2d40558027144a 0x193c15041e983ce))) (q (q (w 0xe41f68377061a 0x18242aa855b0376 0x9c4d9851d03d2 0x10d201cc1e7016a) (w 0x289401381e9958a 0xdbc1b881e70156 0xe41d281bf0016 0x9ac0f4800a861b)) (q (w 0x16843ae825309a2 0x2894013851d061a 0xdc400a81e70156 0x7a601c83a506de) (w 0x137c26084ff14c1 0x9c42e9840d158a 0x7bc0f6816501e2 0x182c2a4854f0016)))) (q (q (q (w 0x28940f485d50c0e 0xe941b7837103ce 0xa6443840f18072 0x79c1b880f1053a) (w 0x259c21a40398072 0xa842c9820b0c9e 0x6ec1458199031a 0x2ac05a803900e2)) (q (w 0x2894013851d03ce 0x3c601384348073 0x41c122843f10a9 0xb8c313862d020a) (w 0x26ac10a821905ba 0x258c324850f0a22 0xb84401869b152e 0x1e1442288131042))) (q (q (w 0x3c400e86730f56 0xfdc17c802703a6 0x19ca00ec30118d6 0x3f444040f18b46) (w 0xa9410a864f05c6 0x1924288818f1356 0x200c34d8a97024e 0x2ac07887ab1026)) (q (w 0xc72078c5a303a6 0x22d42d180f10ce6 0x333c2d1801d1af6 0x8cc17c8027144a) (w 0x31ac20483f70602 0x365c423401d8072 0x193c32b8b5a81e3 0x63627d8cd8820f))))))) (q (q (q (q (q (q (w 0x120f3c231033d 0x1a12002c33d0676 0x2c5a0f4c5ef0646 0x16ec62f41ef8416) (w 0x8666d68673179e 0x8ce5de887900e1 0x203c4098b1b1015 0x21042d281ae84a7)) (q (w 0x10c42cf41af908e 0xa2417a426b8b36 0x142c28881b28533 0x3fe07f8ac48367) (w 0xa762fc85fb0015 0x32d403983a30081 0x321c63d8559019e 0x234c63f815517fe))) (q (q (w 0x2a067c1c10ac2 0x1c2171c43302ae 0x13940054297852e 0xd6c1268278861b) (w 0xdbe098831d86aa 0x1a421b8c43701d1 0x138c18644098c6e 0x2de05b8070861b)) (q (w 0xa36145828d00e1 0xb7a206c15901d1 0x11f428341018202 0x232444c443182e2) (w 0x138c127800a8867 0x10d648a8b610d1e 0x32da21fc30d1229 0x16a43eb44d184de)))) (q (q (q (w 0x9bc19d835889bf 0x13a631d843e89c7 0xfe2275c0770f41 0x1b8c380806909aa) (w 0xda0fbc41b03ee 0xc34348403781a6 0x2a6054807081a7 0x2a27dc29d0c85)) (q (w 0x1a4446a88590682 0x201459787f28683 0x151c60645179082 0xa1c393833f0cb2) (w 0x149e5e98736867f 0x20ba2a1c2c90ab1 0xd422a2c825153e 0xccc1aa45478626))) (q (q (w 0x12421f8ba68a93 0x158c2b2879516c2 0x153e23f866d02e2 0x20722abc0bd1719) (w 0x93411445658046 0x1dfc4c18dc48453 0x1594513458f8f4e 0x243a2b2c4f10986)) (q (w 0xa5a2d3c00b0c12 0x81c1024297852a 0x43c038400d801a 0x169e33585a6821f) (w 0x179e4268be70d09 0x8a61ad822906a9 0xc322fcccc10fe1 0x181e348868f0c1e))))) (q (q (q (q (w 0x11d449480c50f71 0x139a307c98d15be 0x1a34348860d067a 0x304421f44e7936e) (w 0x35e00880d6887f 0x47206ac01101a9 0x4c08e40118022 0x23e04780708027)) (q (w 0x1c2051c0a300e1 0x274038411d8526 0x27e04f8070813b 0x1c2053c0a700e1) (w 0x2d403841198232 0x1c60898070816b 0x213c089c2910239 0x2be01180ae823b))) (q (q (w 0x21ca149c0710cc9 0x8c6c4463784fa 0x113e011844e8c77 0x111641684451089) (w 0xe122bac5d70ae9 0x200a331c51f0a42 0x19b66b686658cbe 0x259a0aec13902b9)) (q (w 0x12407d850708c6 0x2244556817109ba 0x118e39b864f08fe 0x312a33dcdad1b19) (w 0xda34bc1c7006e 0x1a5c3fd46cb838e 0x1ff45e783ef07e2 0x193c24c82371856)))) (q (q (q (w 0xb0c01d84c11006 0x133c3fb86510582 0xc6c3f0803b048a 0x1a5e0a08bc0848b) (w 0x1e5c3b682450de5 0x1f82122c8c10d2e 0x291c50b4697915e 0x10b43fe85d90ffe)) (q (w 0x175432683ef084a 0x12646258023100a 0xcdc32e866d0c9e 0x109634b87e1066a) (w 0x1b4c35c89071625 0x37c1bd815f0d9e 0x14d234bc2cf08de 0x1a5c056846d0d3e))) (q (q (w 0x13142dd8673043a 0x21ac23a84d709b2 0x1e5c3b684bd0976 0x34ec40087b70e7a) (w 0xc9c45083cc8a6b 0x136426b853510a6 0x34ec3cb876d08ea 0x200c40087b7059e)) (q (w 0x14d619c8352879b 0x14d445e814918f9 0x14d613b833911ce 0x1a5e2da8193152d) (w 0xc3446a8b310d21 0x2d8462543438686 0x1402369c30d11aa 0x5c41ac46df82e2)))))) (q (q (q (q (q (w 0x192429d82b88def 0x1c0625488028a77 0x12a4382ca251005 0x1fe2387c7370fee) (w 0x10a427747158946 0x141c334846302ae 0x22440b8854f01f2 0x2b4237446388fe)) (q (w 0x41c0c7853689df 0x1a7c06087328a9f 0x9ec44440c18c96 0xb2c27780c10a3a) (w 0x153c19f87e1018a 0x8c40288bf141e 0x1db42548c210fee 0x1ffc32e873d0f2e))) (q (q (w 0x360c3db822f11fa 0x1c3c1bf8bd30f9a 0x30638287f50ff2 0x1fe406085631265) (w 0x28946b740c18e1e 0x30606084f1067f 0xb0444d815501a9 0x1c3e14381c70a9f)) (q (w 0x1212206c42f0819 0x1092242c6510c9a 0x2ffc15f868509ba 0x1944326831b1916) (w 0x8c40287e10cda 0x2f40848728884b 0x12a43fb8425115e 0x197c40187e10c9e)))) (q (q (q (w 0x1c76336847d0e2f 0x10942ea8d85121d 0x12f45b187f7159e 0x308425d86730952) (w 0x193439e87970ffe 0x1f8424287cd0ca2 0xa6c164890e884b 0x1c5a14dc64d08be)) (q (w 0x1f843288425137e 0x1a1c2608504884b 0x117c14d824502d2 0x1c741a18805084a) (w 0x19943f0866d0cde 0xd0e3ca86d28537 0x8c3fb84a50cc9 0xf321a1c3430ff2))) (q (q (w 0x197c22f80c10862 0x19b41a188050536 0x2d8c3868856879b 0x4a425d88c10d46) (w 0x200c6108bc50ce6 0x271c39e87970eda 0x197c212c7ff100a 0xd0c14d83ad079a)) (q (w 0x97214dc66d09e2 0x224c339821d097a 0x175413b88ec8687 0xd0c2d1863d0c8e) (w 0x200c51d845f1b5a 0xa6c3fd850b0cbe 0x19960b888bc879b 0x1b4e3fb865f0e01))))) (q (q (q (q (w 0x264431e47018046 0xd0c1e685a3048a 0x36b43368a3b08be 0x197c4018701100a) (w 0x1b4a122c29b0ff6 0x30412285390756 0x322c2608acc8537 0x1ff421d8c850dea)) (q (w 0x87410d806f0c5a 0x1cf43cb8d9316c6 0x35bc2b386510c9e 0x1ffc25d80c11002) (w 0x1fec2af8c210ce6 0x197c40182450536 0xb041d18c8a8687 0x2b3c0d085d50ab6))) (q (q (w 0x1cf43cb8b6317d2 0x159c3e686510c9a 0x157c61086730ffe 0x200c122829b0ff6) (w 0x12ec1a183cd8cbe 0xf321a1c65f1006 0x1f841a187b705a2 0x12a425e87f7084a)) (q (w 0x35bc25d84f10e02 0x1f341d6865f1006 0xa6c3fd855f0ace 0x9160608801048a) (w 0xe5214dc561173d 0x12f440143438bda 0x87412e43958cbe 0x1fd41ca8671152e)))) (q (q (q (w 0x5540cb43cd848a 0x5c4047835501e6 0x109605587b70166 0x14cc325817b0329) (w 0x10940568a8d1682 0x2e2420a803d18d6 0x1b1c36b870d19a2 0x1ac43568053070e)) (q (w 0x30842dd87fd030e 0x19cc4a085a30b62 0x1cf43cb876d079a 0x1fd425d837f072a) (w 0x20142598d6f048a 0x200c25487f70046 0x9143fa837f08de 0x2ffc16041958cbe))) (q (q (w 0x8665878218848b 0xe1e6b8814f0025 0x217c1c3814f0021 0x53e5d0832d1176) (w 0x18f21c3c5fd17b9 0xf3a1cac55f08aa 0x200c41f8339165e 0x17f43478cf3070e)) (q (w 0xc3434943cd99e6 0x5bc13a805e882b 0x1096635835506a6 0xb2c2f6c5a90f81) (w 0xb2c3e3466d89be 0x20da336c66d0fba 0x15a4409822f130e 0x22bc05e8cf311fa)))))))) (q (q (q (q (q (q (w 0x1f743e382d10ed6 0x2dd2369c66d079e 0x174665819b0136 0x226a0cdc22f050e) (w 0x2fb40cf87b101aa 0x1b4c19b80d58336 0xb443b5865d045e 0xf3c67987dd0f8e)) (q (w 0x29ac06a419b8cda 0x261c40640d5866e 0x22bc05e85a91062 0x199c535856901aa) (w 0xb443b5865d19e6 0xf3c0cd85ed09be 0x360c0de40d58cda 0x197411780af0337))) (q (q (w 0x19d40ea8aa2815f 0x1f740cfc8371026 0x15a646b882c83ab 0x63c333caef053d) (w 0x19d63d8829e8cdb 0xd24170866d1129 0x322c2b484570c86 0xa1c4df82c90636)) (q (w 0x2e341cf43499026 0x33cc21283e10316 0x62c54d882c8317 0x2f40e38d95074a) (w 0x361445782c10016 0xb2467085a30692 0x33cc0ea8287137e 0xf34426418b81aa)))) (q (q (q (w 0x2820c5c1d50316 0x1a4c2718d4f09f2 0x1a3a0eacbf9180e 0xb040ea83498c06) (w 0x168c19c88e7137e 0x75667980d5050e 0x168c1ca8947106d 0x1a0a1e6ccf3107e)) (q (w 0x10dc489856999ae 0x133c344466d8baa 0xeac0d0839f0582 0xe5431e83cd1a12) (w 0x2bc14385a30cda 0x35467984550772 0x3672057c18b03aa 0x5c42b4418b850e))) (q (q (w 0x301c6c284d11a12 0x2bc645818b01a2 0x35414381d50772 0x8bc0cf40af99e6) (w 0xf3c166876b1556 0x1f7406a8cf3015e 0x67e2d4880c815f 0x1cdc0eac4a9073d)) (q (w 0x2bc1e6ccf3045e 0x22e26c808a8ad3 0x16ec3d2867b1061 0x2304045866d8b52) (w 0x22d425e866c8da7 0xee4460808b15ca 0x9d433a4701815e 0x39e1aa835301ce))))) (q (q (q (q (w 0x5c434783711229 0x16a441346758672 0x13441a481a28e2f 0x33cc38083390cea) (w 0xb341e78287137e 0x2bc26f85690ed6 0x216c23741a381aa 0x120c07d80ab0966)) (q (w 0x1c5a1a4cd1d0092 0x235c260834902e2 0xce41dc831b0d0e 0x26fc1648c8b072a) (w 0x1dac16683cf050e 0x35405784df0ad2 0xd262d18cf30346 0x168c5c68959073d))) (q (q (w 0x19d445b83b88ceb 0x39c635845107c2 0x36541d2878b017a 0xb2445782c1038e) (w 0x68c4df8d850016 0x3541a48cf3050e 0x15a43b582cd079e 0x17a057c0af09be)) (q (w 0x104453d80d5844a 0x68e262871681cf 0x137453d83e301a9 0x1aea06ac4571a8e) (w 0x1c6a1a4c5a90b76 0x27242d485bb0ea2 0x28d431083490282 0xf86341803b0d0e)))) (q (q (q (w 0x10f436a80dd02b9 0x1d4423c85bb0d42 0xf842f488cf0726 0x100c0a386830972) (w 0x1d206ec7170346 0x9bc31f41478332 0xf86164800b02bb 0xf82208c33d1905)) (q (w 0x1cda21ec2c91716 0x16a44184451845e 0x18fc509861e88f3 0x101424484fe8ad3) (w 0x363c1ba80d10292 0xa3c08b84671396 0x27ec1dd86408293 0x2c164824d04da))) (q (q (w 0x157c4e78c6d02aa 0x28d40e08c55023a 0xe54005424d8b46 0x168c16485590392) (w 0x1092147ca350abe 0x1a0a1bac7650706 0x17f41dc83750346 0xdc023878b0baa)) (q (w 0x254c14780d102aa 0x19bc1268a350abe 0xf8436582c0849b 0x157c2d18c8b0226) (w 0x9341d083a3146a 0x67c0898d9d049b 0x9345d486848227 0x1e2c2fe83b90baa)))))) (q (q (q (q (q (w 0x19bc51a83a10abe 0xe52089c19f0226 0x67c089824d8bfe 0x6d2089ca350b46) (w 0x99c4d785ed007e 0x28d431084df015e 0xc6c33781370556 0x1af436d8c7f0646)) (q (w 0x135c0a487fd0646 0x1c5c18d839f0982 0x252c3428b570d06 0x16a42dd877b0f4a) (w 0x175408983ad0a72 0xb2409b86010bfe 0x19bc51a85fd0772 0xd220a4ca35045e))) (q (q (w 0x7042ac41b58076 0x52449a42678ac2 0x2c55380d4851f 0xa1c51a85a3137e) (w 0x17b401f89a286eb 0x1c2c0af8b8906ea 0x1d442dd886b0da2 0x18c2dc8a350c42)) (q (w 0xe7c06e84f1046e 0x16a4337803b099e 0x99c28f89c286eb 0x1f62b0807d04ee) (w 0xa3c1dc84bd06e9 0x52403e80af09be 0x168c51a8113075a 0x2eac5c6407d8cde)))) (q (q (q (w 0x12f41a441138636 0xee403e85b91182 0xee4045866f051e 0x37203ec66f051e) (w 0x355422e8a35084a 0x157c0cf85a301ba 0x1dec62c40dd946a 0xa3e25287168293)) (q (w 0x13e422e8c6b06ad 0x320c6a7839f051e 0x9bc33785a30046 0x3741dc4375946a) (w 0x52206ec66f06ea 0x132c1a4804d0b52 0x1a1c2dc8a350c42 0x15fc0a44375918e))) (q (q (w 0x1cec1a4804d05fa 0xee44638b3704fa 0x37418d832f0676 0x14e42dc8621046e) (w 0x1584057807d079e 0xb7a06ec66f146a 0xe7c082827d0ce2 0xf3c09b83470046)) (q (w 0x41659b831b0cde 0x104c35d82fd0201 0x8c19e839f0016 0x16ec18d85b90cde) (w 0x40462c83b88203 0x1e940828a5f034a 0x2cdc13e85a90ef6 0x1f41e785390c42))))) (q (q (q (w 0x137c33780af01ba 0x40618d8a350ac2 0x63c29683010ccd 0x271c1e7410583b6) (w 0x5221cac66f00fa 0x14e431087a5020a 0xe1c1dc831b072a 0x137c33780af0202)) (q (w 0x39a080ca350ac2 0x35622b80d5085a 0xe7a073c5a90201 0xe563378101899e) (w 0xca41ddc4af0691 0xee41ca803b0d0e 0x1f41e785b9082a 0x19bc1cf80e701ba))) (q (q (w 0xe5651a85ff0826 0x6d62dc89f10369 0x19bc1f0c4a5073d 0x2cda1cac3950e2e) (w 0x4165a6827d020a 0x320c1dc84d30776 0x1f41e785b90982 0x28d42b084df015e)) (w 0x4dc337839f01ce 0xeee06e83950016 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696116740),(2,140201558532199),(3,136904634532059),(4,69825095778335),(5,13825851550),(6,71032915316048296867553438),(7,1053942375946723382),(8,981874339568910491),(9,981891931754954907),(11,8560329705974130081958),(12,56629748113433),(13,299614738767378428532627652612),(14,8855504637700391379097),(17,2089179),(18,1117025214377189577),(19,13490266265),(20,6510305350),(21,73751411814535092577280152),(22,145138219417609),(23,193134968324319696343904960528),(24,6913015815),(25,109961363890200),(26,1085498367181136041),(27,873798943896756375),(28,72544293992041607452762265),(29,8523595823),(32,13423018121),(33,12396644407632502292552),(34,16949563685900829422271319307379146758),(35,11275534473),(36,13423149193),(37,118779581367929166826094596),(41,15089778950057228369924),(42,56631359135817),(43,75264635295551161917431966),(47,13691617436),(51,8892402629447505428653),(52,14942214005766452543494),(53,1099008614897959076),(54,2271830445472209030954462866440196),(55,8389484580),(56,873801142920011931),(57,127007418933417),(58,1085494515132055716),(62,1053969318679650413),(67,134151694164121),(68,9408875406123158798486),(69,1040415),(70,837759151493054619),(71,13020446739),(74,1270064574820999191),(75,1080992568396439676),(77,9002812841073782751383),(78,106663500800149),(79,116011497177237),(80,123160269275287),(81,116011497177239),(82,129758010237125),(83,116011497177243),(84,63475763668198435427893396),(87,1135035760232996921),(89,1243008891927830546),(90,106663500783765),(91,106663500816533),(93,10403119253),(96,16711630906),(97,8523079705),(101,134152700067877),(102,140200014258267),(103,1085494516071678121),(105,140202833592494),(106,596759038729696997704828838084),(107,100066498166935),(110,8634125692214585565293),(111,252231817850200084),(112,4464440851152175808532),(115,8634125692215659307117),(116,123160269275294),(117,1085478022457639065),(119,17114824928),(120,9372026955621817253998),(127,8670983144970265133215),(128,9298212975317709856863),(129,69826572542026),(130,579394326392507674705875296297),(131,14161313944),(132,10403119255),(135,986394981894955163),(137,100613837512767),(138,1008916276217372744),(140,986394983572717723),(141,8670893063630996660410),(142,1040442027123564713),(149,8707921669112951423141),(153,16980000932),(156,8523096095),(157,427872753006354440),(158,123159329726664),(161,1080961229026320552),(163,1085494515132055715),(164,4746398317878303484147974434701328),(166,831929559864841930209755471897),(167,14631264439),(174,1085498367919587503),(175,1297089471455674396),(177,9372031486162768306302),(179,1013431975439229081),(182,970578844264804520998457376792),(185,8191340769758934417566),(187,8781708649257691111597),(190,120410684711064),(191,9372081028507381792864),(195,129758144454851),(197,13825925270),(198,8560329705974935371934),(202,16443195450),(203,8892393622247377756318),(205,138555176992921),(207,1053952272356974664),(209,8634085102639979012191),(211,69825900961833),(213,1076484020496883872),(214,722988115070165654201379946533),(215,9372026982011304394850),(216,9187537021625664159913),(217,1324112719359836199),(218,4746398321807423055859557706686492),(219,138553498501211),(222,16913268954),(225,1085496718383702182),(226,16711901371),(229,819750800968704162),(230,1035923583082487970),(231,67103463590368790980288686),(232,1035927981531652258),(234,1135035763588571245),(236,3984857048028191006761),(237,571987942156083236),(238,4464440851153048338457),(240,30789077336081),(243,130303403532450),(244,69825901060143),(247,1058449279075770522),(248,8892402627248079364297),(249,1085495065156329608),(251,172879228499638258845803380607088704225286),(252,139652607492221),(253,999919526350282923),(255,140203236221103),(256,131398552535113),(257,8892402629447102455981),(258,8671010170415783207082),(259,1058459173606678686),(267,1062978720179380399),(268,2576175535806780921640613471895556),(272,1148550411903099087),(273,9371806279240076607639),(274,123709957996701),(275,1067457577842262189),(276,1080967275937570976),(279,16712081639),(281,1058467972921122978),(284,16980582641),(285,8670956115124821647538),(286,1053965466630701078),(289,136355146301539),(290,8560329705972250853542),(291,2072811),(294,1085497268072210633),(297,9298240003517442941000),(299,8855491107653075984456),(302,6862531102530630680604),(304,963151505596342741568137068550),(306,188181697009966716149051817988),(307,8892402627246200119465),(309,1062978719843999914),(310,8892375579258613211272),(313,72846562340428466443927711),(316,1080961229026328744),(326,1589427),(327,1053965466496507995),(329,8633950029289935356063),(331,13020651699),(332,103366643761306),(333,1085498367919579305),(334,132507192090782),(335,12617810068),(340,927841590474686518),(344,9150670551780091494552),(350,14315236413278399889412),(356,132507192058014),(368,138551887888453),(369,122608902586519),(373,1044962122311000235),(377,70729171056983362311127194),(388,13422370833),(389,8892402629447505420493),(390,140202833862830),(391,1040445327000658083),(395,8302034751047589240992),(396,16980541675),(398,1080967276206031008),(399,118477608298068373619736582),(405,8707921652069246017699),(415,15033909306),(416,140203236507835),(417,572013784102199369),(418,309519165923537076751903621126),(420,579393721339162456438645964828),(430,1085496718316200105),(431,1486237360290619461),(432,4631060530),(433,8707709976289488486569),(434,12027736557651680100423),(435,6693457642115383086335111113244739),(436,138551887618068),(437,112161528709268),(438,8892389116999288594608),(439,8855283926679805993109),(440,131406673731742),(441,72846340857877095436828708),(442,579394326392507699997461430318),(446,68726054035529),(448,802893),(450,106663500767381),(451,140203907670203),(452,2292167328366487464378056984018948),(453,13691846853),(455,4899495958),(458,70730757670645529953935469),(462,12027736546106405347394),(463,1135035763588440154),(467,113263121064130),(468,16980582635),(469,136355080093915),(472,18611139245451484388492640042694541318),(475,837769596450357306),(476,1144052859521712237),(477,70730757670645524450877535),(479,70126220865768382243831944),(480,1144014371111813214),(481,1053952272356966436),(482,31133308090688029027598340),(483,1080995317913796767),(485,15906218132),(486,1135044010999521389),(487,1135035761172521014),(488,138553498976310),(490,8560329702125839384745),(495,6693457643626835562802872377180227),(496,9298212975317575639137),(499,1148518522240229545),(505,846773497707618459),(506,71939646596686239668559922),(508,1486240109874995269),(510,918837140133249183),(516,9408920470160737566910),(517,73751042794079177950822551),(518,123160269250751),(520,1148550411634589855),(522,1148548761964232878),(523,62129789829199),(524,508967788036612144),(526,1139544858760634404),(530,132506252312766),(531,1080992568059838500),(533,604172169900007333118124269720),(536,123709018415257),(537,16980517020),(538,1148541612789784753),(542,8892393620598916128926),(543,140203504967863),(545,132506252353725),(546,9298240000213807407177),(547,1085496718316355754),(548,14315177848892333588552),(549,12616769557),(550,8456454161),(551,71335294313377146416152702),(552,16712081627),(557,628947291959015942515170156585),(560,1008921229322191048),(561,616566683636705428886074368136),(562,9187518984687166226584),(564,14698569890),(565,9371765728147974070329),(572,1053968765031391334),(576,76775644820453926810517552),(578,1103509467558240425),(583,8855256894083771007033),(586,120409275457695),(598,314474553079723567647203311620),(611,6510010399),(612,69825901371471),(614,7600918841016261525640),(616,132503433502880),(623,1053934680170930216),(625,140203907211424),(627,140204444573918),(628,140203907621047),(629,1085490667780956312),(630,69826572509275),(631,4563607571),(633,508967238280945759),(637,8892393622246639665310),(651,1144042960696295550),(659,16711901353),(666,9408924968259652231320),(669,3800475174583698645014),(672,113262516986030),(673,8892375605648435757214),(674,9371999958216127406176),(675,104465417109661),(676,140200350539936),(679,824256599485079704),(682,8781690634857772032165),(683,10134478939),(690,131948912320607),(692,628946386445522133719029514414),(696,1144014369366794299),(697,8892402629445894406300),(698,508966138702258218),(704,90069069184355891866329122),(708,13422616593),(709,60480320782378),(711,326689683403668401605515670916842528145432),(723,71032952232065437472727198),(725,876621),(731,68727060938797),(734,15436677137),(738,9372026984762365821119),(739,60480052543561),(740,1053939631262097570),(741,16980541681),(742,138554573168874),(743,71939757254692061242327088),(755,9372081028500267262014),(758,1053925884077907992),(764,1135007171857055838),(771,140203504967870),(775,1035937877673050206),(778,9372081028500267327595),(779,112161730027669),(780,999919527692705978),(791,69825901379663),(792,8892389113150461141167),(793,13691764912),(795,571989592027619353),(796,140203705950383),(797,594282554151345461890184233162),(817,127008827957397),(818,1085491218006483097),(821,8671014676765800259753),(822,38884584145392182098724916701253648388),(829,21104029989325219710870354255985819652),(836,105011884179550),(837,131406606360702),(842,140203907596463),(843,62127306285097),(844,14351864145614343290884),(845,7248560201),(846,14499438098204019703812),(847,1769969080590188548),(848,14794631044877875544068),(849,15089787958356128956422),(850,213307940339721),(851,132504842911913),(852,3252489),(853,3318025),(854,14315015698961427202052),(855,1085498367650930864),(856,14610163604140780027908),(857,14794640053176776130566),(858,14942204997467551956996),(859,9371981886636369518628),(860,14351918195407746891782),(861,579387977797812130688010534940),(862,14610172612439680614406),(863,3219787),(864,3219805),(865,1085471976418779296),(867,3252501),(873,579425456306221814431245975556),(875,3252517),(876,8389410861),(879,123709958062233),(880,95119098560648),(882,1085470876840091808),(883,68727060914236),(888,89620667891861),(889,193137688850243785514731831302),(890,1013431975909335193),(891,123707810250905),(892,3187015),(893,3252551),(895,3187019),(898,12483264570),(903,127005875265688),(904,307038147283201290305710194692),(905,3187039),(906,123157785305146),(907,1053965466496508000),(908,8191340768108593004700),(917,71335294362929935181734050),(923,16711991515),(925,571987942693027871),(929,1121530463137833161),(935,127006143865001),(937,188186834760201105790816354310),(939,68726389317673),(940,117572721930475793989894150),(944,647190),(946,72846304040963891955007624),(948,1098976176888889492),(949,1135043461243666541),(951,843826),(952,855787295105867929),(960,72544330885527005354639528),(961,981884784526180375),(963,8634112177563251892320),(965,1071984270166769859),(967,69823804902848700724215863),(970,17114652847),(982,69825901322313),(984,94569275646117),(985,819747501359702073),(991,8855473066866287550488),(999,139651399532613),(1064,16980582616),(1065,14462598659850004201478),(1067,6815169433920379014168100794245165),(1069,123158724870213),(1070,69826370822199),(1071,12752216218),(1077,14499483139698522718212),(1078,9039976582034362949807),(1079,7315169300),(1080,1099007517198532786),(1082,7248560195),(1083,846779546229530778),(1085,66196437103191451556372634),(1088,76171182140350540895584410),(1089,139654889996414),(1091,68726859587658),(1092,136904365981874),(1094,69826572541994),(1095,1071985917487964323),(1097,7248601124),(1098,6577266724),(1099,1116992771199557683),(1100,2072812),(1101,12282282134),(1103,6913015887),(1105,16980582632),(1106,6912770084),(1107,69826572509246),(1110,132503768998048),(1111,12752183446),(1112,17114292378),(1113,14966317118),(1114,5),(1115,140203907670206),(1116,136905574113449),(1117,12550856854),(1118,132503903215776),(1119,8523751503),(1120,1040463),(1121,68727060881444),(1122,104466222637210),(1123,8523472958),(1125,2040024),(1126,8523489359),(1128,113262516822174),(1129,127005875314838),(1130,140203236507855),(1131,8523620414),(1132,8781695141208057634985),(1133,69826572509222),(1135,6912786470),(1137,7382818886),(1138,9298194910891220017246),(1139,17114259606),(1140,9372081028507381448758),(1141,1884165),(1143,2072820),(1144,508960090515644448),(1145,12818833505),(1146,1013432526403297454),(1147,8389533756),(1148,60480321019977),(1149,140203907703006),(1150,2040040),(1151,100617259638807),(1153,128651249950725),(1154,69825498406967),(1157,132503903371433),(1158,16040058974),(1160,16980000916),(1161,1085491220154228889),(1162,17114579127),(1163,1085495067438309552),(1164,16711950537),(1166,16712081577),(1167,8560329682332281020552),(1168,1040442026586611876),(1170,2271904730338006148787891343589382),(1171,140200014905504),(1172,6912983113),(1173,1058466322579955899),(1175,876594),(1176,103365435744404),(1178,17114710199),(1180,8855473093258257825904),(1181,7584178244),(1182,134152364990571),(1183,6577152055),(1184,8389484604),(1186,12027736542807803314198),(1187,69826169856038),(1189,8523726945),(1190,9298240005718076809340),(1191,69826169856070),(1192,73753109108662251763941538),(1194,1071983718196240547),(1197,69826572542046),(1199,8707921672961711882405),(1200,6308683801),(1201,557085),(1203,986403780672569493),(1204,495452590436704297),(1206,128657893859434),(1207,17114316911),(1208,17114710079),(1209,855787295844262058),(1210,69826572509278),(1212,1085498366040080493),(1213,817072466263041450537325723715),(1214,10134208582),(1215,69823804956933137469309123),(1216,69826169856094),(1217,23575750731575332442406918),(1219,6912811030),(1221,7382818889),(1223,123314566171322526359732270),(1225,140203907670238),(1226,12818833518),(1227,5369307206),(1228,68727060881481),(1230,837767947586076827),(1231,103365905481791),(1232,1135039058767880232),(1234,1008908583327031392),(1235,68727060881476),(1237,188180185631299740482142339076),(1238,15705358435),(1240,16980541627),(1241,15906439365),(1243,17114685615),(1244,9408924972659376513193),(1245,140203907309743),(1247,100617260621977),(1250,8523333663),(1251,8523276319),(1252,56631157661718),(1254,1148547113099509926),(1255,1040435979809603753),(1256,7382818854),(1257,8892402627797768020144),(1258,12684599404),(1259,104466222637226),(1260,1058450378654703779),(1261,1044931881915711525),(1262,62129319632943),(1263,16711639204),(1265,855787295844130979),(1266,12684599409),(1268,9298240005718480060540),(1269,252231819058356271),(1270,8523571270),(1271,69825498406943),(1272,69825498374175),(1273,499930348655099951),(1274,9298212923639522451494),(1275,77077544409609045745655966),(1276,17114316895),(1278,8744810636617775857818),(1279,8670825501939333480621),(1280,132507057873052),(1281,1004406083547447455),(1282,12751970459),(1283,126456052408487),(1285,1076480721626194084),(1286,1062978720179642575),(1290,1139544862318485692),(1291,1117016417545879752),(1292,8523571262),(1294,1058467972921311439),(1296,53880298102827),(1297,128654538793125),(1298,253),(1299,1144046261780742239),(1305,69825297080375),(1306,131957099831405),(1307,7248633924),(1308,8671010166567828152483),(1310,126452226678852),(1311,1144042956669296708),(1314,8338932739496235008195),(1315,8892402627248079315142),(1317,8892402629447102578844),(1318,8892402629444485013660),(1320,8818561578617231671459),(1321,1008928922883293336),(1322,4464440855001540362265),(1324,1071985916682657955),(1326,1144028117624897718),(1327,279255616248537126),(1328,139653010899039),(1329,6912696375),(1330,12752183462),(1332,6510329873),(1334,21103076649220553042591711637287256068),(1335,572019280452116521),(1337,571989592027619350),(1338,572015983460802601),(1339,999919522189000811),(1340,7181197362),(1341,1085498367919390893),(1342,569483248557709473859642834972),(1343,69825297080351),(1345,97314363261008),(1346,1085496718383702214),(1347,69826169520175),(1349,1139544861915447452),(1350,360328106927792153),(1351,2693476862731758125081),(1353,1004407183126167711),(1354,1071986469458256035),(1355,7248355364),(1356,598036),(1357,8523620374),(1358,102266125508775),(1360,909391),(1361,1135033558256656420),(1362,4899520520),(1364,8523669583),(1367,9150639029325103300719),(1369,1466466),(1371,8389091373),(1372,4685972937716472815641),(1373,118479416146543790858043398),(1374,900763910636969992),(1375,900829332249911304),(1376,16712081609),(1377,104465886994595),(1378,120410617757855),(1379,51683154042906),(1380,508960090515644445),(1381,9372026984762365960366),(1385,6308831299),(1386,8707921669112615887011),(1387,68727060521005),(1388,1008889885857923127),(1389,508966136889843753),(1390,563012081197359145),(1392,7181492274),(1393,69826572542014),(1394,7),(1395,7584178249),(1397,69826572148783),(1398,7584202769),(1399,1220676),(1400,14315105791298295660616),(1401,15705358386),(1402,13624737991),(1403,193133759398500078415725510660),(1404,14462675240287337824262),(1405,1098981675118174371),(1406,1040456320439091348),(1407,12027736546106405306390),(1408,123707810349209),(1409,1135026961388634207),(1410,1013428673683030152),(1411,1085491219751608480),(1412,69826572410959),(1413,846779546229661850),(1416,98531217857764565245812805),(1417,252231819058339862),(1418,2072764),(1421,69827377897575),(1422,819750801170038951),(1424,1148550411903025342),(1425,138554169589810),(1426,1085491219751575712),(1428,255037108223340089959562477572),(1429,138554371817629),(1430,9002857882568285814946),(1431,7181131831),(1433,2072755),(1434,53332421304345),(1435,1053944575775580218),(1436,134153035857993),(1437,170849024859902946555495235588),(1438,17114579131),(1439,847518161394742433962626944524475050959618052),(1440,1751954682080706564),(1442,14647025573139664912388),(1443,1035928530884771999),(1444,8892393622247847714991),(1445,1135035757279797303),(1446,571987942693027887),(1447,247725469041066003),(1448,69826572460111),(1449,34156213048128250493419567),(1450,1080995314088116392),(1451,8523726939),(1452,104466155454634),(1455,56629748228121),(1456,17114603679),(1457,22971841336687916407193604),(1458,1144042955796766823),(1459,884741),(1461,1144046262788341919),(1464,6577119251),(1465,1013414382380908697),(1467,8707921672962852929743),(1469,9150670551779085189215),(1470,8892393622247847977167),(1472,6510305302),(1474,1826967),(1478,8523571222),(1479,72241988511440084516347958),(1480,69826169856062),(1482,1062978718233223331),(1483,13691756731),(1484,107212853936277),(1487,1085498367919587497),(1488,12550856861),(1491,7969813182946242404488),(1495,671067132951470088),(1497,9372081032906099441784),(1498,14966120521),(1499,139104597450987),(1500,1098976176620372119),(1501,62129588420644),(1502,129207516225731),(1503,69825901084719),(1505,1044962122311262411),(1506,69826572116015),(1507,831929862539108766377941991472),(1509,16040583295),(1511,8523669551),(1512,7584178212),(1513,16711999657),(1514,140200014921894),(1516,113263322398919),(1517,1098978925667958932),(1518,17114710203),(1519,140203907702971),(1520,8781713157805590405283),(1521,12617809941),(1522,1040455773703495846),(1523,9372081028500267327591),(1526,9003047036501145976984),(1527,970579147049783329211019296774),(1528,571989592027619366),(1529,1144052852139499542),(1535,70126220951329077374369958),(1536,8855509136350269907053),(1540,1013431976446263449),(1541,1035932929870848162),(1543,70126220838741285646262440),(1549,15034171517),(1551,102265051635863),(1552,1080966173539803194),(1553,9297996782744386895935),(1554,9039945023850280157347),(1555,986394983841153183),(1556,9039976580387847266495),(1559,855784546461147305),(1560,8633923006041897058458),(1561,8892393607402762928297),(1563,103366643826863),(1565,8892402629997194125513),(1566,14966841471),(1567,117571651816631147593515012),(1569,107212988154007),(1570,860289794953273506),(1571,140203505017057),(1574,71335294344902343740719266),(1575,9372081028507381481530),(1576,104466155495590),(1580,2576143350272859703850055873200134),(1581,140203236245679),(1582,1144046255204180077),(1585,103365100150937),(1588,8670969634171383144620),(1589,1671357),(1590,1040432131183288470),(1591,1098990471211221145),(1592,17114710175),(1593,846771299221258388),(1594,71939646596776409353871518),(1595,92370051023005),(1599,127006345191593),(1601,1148550411634589886),(1602,1058469622188753103),(1604,1076489519061254295),(1605,13825990839),(1606,20770729048315706297718023624333590532),(1607,1013413280788725908),(1608,1144027566728003710),(1610,1008894837821472917),(1611,1085497266528575663),(1612,70126220951324678992240806),(1613,16980476108),(1614,8892371099299022782633),(1615,103366643867802),(1618,1135035763991224380),(1621,860287595661549730),(1626,1085494515132055688),(1628,68727060840484),(1629,126458467950694),(1630,138553901924454),(1633,72846562340430665466871964),(1635,139653010145405),(1636,8080529691030267969695),(1637,134154110296228),(1638,1135039063197188164),(1639,138554573168797),(1640,8892389113150192591044),(1641,1135039063197188132),(1642,1035951068121186399),(1643,1144052858850607199),(1645,8855274894737781014583),(1646,60480321019942),(1648,138554169589859),(1649,102265185853589),(1650,1144046262184001594),(1652,120410080796831),(1653,1062978719843868847),(1655,1135039055815073860),(1656,134154110255252),(1657,138554573144173),(1661,123157517148214),(1662,8634112146777865838632),(1665,131957099831356),(1668,9298212981914779746415),(1669,986394981894971547),(1677,1008908579635978298),(1679,16980041876),(1685,9372026982006338330733),(1686,1098990471211155604),(1688,8781713157804248031390),(1696,113262516879511),(1697,2072817),(1698,8707723493685574607012),(1700,1080992568865448047),(1707,122608030015637),(1708,1144014369366753339),(1709,9371999958213577851006),(1710,8707921652069178908836),(1714,1062978719843958959),(1715,1135017065582485575),(1716,8302039250797919174832),(1717,120410080534679),(1719,138553499009082),(1722,138554170409066),(1723,123158725107784),(1724,927842140230459543),(1725,986399381552259228),(1726,138554573062256),(1729,16711950489),(1730,1040435979809603759),(1737,6863008542919232012345),(1738,873798943896707223),(1740,56826228893425309376782393),(1741,1085491219281576092),(1743,15033409553),(1744,1085495618402132151),(1746,8389410893),(1751,132506252288153),(1752,11476992165),(1755,1071985918628880557),(1756,123707676033177),(1758,123709957996703),(1759,8302034746649272844305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474100 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd244668421132d 0x16e401d8683095e 0xe7c51a855f033e 0xe5400581370cde) (w 0xa3a1cac3bb01ba 0xe541dc85fd082a 0x28d433780dd073e 0x39c24a428f81ce)) (q (w 0x1f41e78a33166e 0xa3c33780230772 0x2c2098924872b 0x18843bd87a5072a) (w 0xca434181050a72 0x137c05780dd0d0e 0x8c1dc8a350ac2 0x19bc03e83cf051e))) (q (q (w 0x125459b43958b52 0x188409b81490642 0xee408280e70a72 0x137c057828f0046) (w 0x1f41e78a350ac2 0x39e2d487a50cde 0xb2400580d50345 0xee41ca84c101ce)) (q (w 0x3741478023014a 0x2963378a350b46 0x35600580e903f5 0x68c38b84b90369) (w 0x376209866f0772 0xa2418082ef01aa 0x10f4337807d079e 0x8c2d18a35014a)))) (q (q (q (w 0xcbc06e800a81ab 0x19bc03e83cf01aa 0x168c51a80a5087a 0x24141e740d58046) (w 0x37633783b90e2e 0x1c5c29c8b4d06e9 0xf3c59b827d0642 0x2cda073c66f00fa)) (q (w 0x1f401180d501ba 0x168c51a80a5087a 0x19bc21e871707c2 0x3560528a350b46) (w 0x9c09e83d51589 0xb3c13b85ed0c82 0xf3c51a85a3015e 0x354052866f00fa))) (q (q (w 0x39c198849481bb 0xe7c27880d501ba 0xf8206ec66f094a 0x3741dc80e78046) (w 0x139420840dd8cde 0x2e5c08582f2827b 0x316418d8321166e 0x1e9409e83b9020a)) (q (w 0x9d42d4805f0ef6 0x18fc26f80af08ba 0x37438b8b9f0c7a 0x14e451a86210b46) (w 0x294337807d079e 0x29606a813700ee 0x5a431a845d07f9 0x1a0c59b84c10a06))))) (q (q (q (q (w 0x5a451a85d510ba 0x29451a85fd0772 0x19bc03e83cf01aa 0x2cdc18d849481bb) (w 0x12941cf885d0d0a 0x35403e83cf0cde 0x2942fe83b90baa 0x37438b866f146a)) (q (w 0x296186868c80fb 0x19bc03e822f0ed5 0x19bc0ea407d946a 0x2b9408f86d281ab) (w 0x28d4281845d00be 0x19bc1dc807d1206 0x1bda06ec0d50046 0x9d42b4863f04b6))) (q (q (w 0x35401183ab01ba 0x28d4330807d0b46 0x243431f40dd82e2 0x13741dc800b04de) (w 0x19bc01183ab09c2 0x28d4330807d0b46 0x35606e80d50982 0x135410c82f91159)) (q (w 0x1dec3d28831073e 0x17545cf85a90756 0x240c2d186870d0a 0x19bc1dc866100fa) (w 0x28d445e831b146a 0x41603e847881bb 0x1a1425783250691 0xe7c0cf834303d2)))) (q (q (q (w 0x191c2ea83ab0ada 0xc0422e8b370c86 0x16e42d1835318d6 0x1984082807d135a) (w 0x28d413b866f0772 0x526266805e8217 0x1754321845d08ae 0x168c1d680410d0a)) (q (w 0x9dc33783b901aa 0x30ca0d1c31b146a 0x68c0cf41b588be 0x5a40b7810b036a) (w 0x28d42d1827701ba 0x117412d842481bb 0x168c323863f0ad2 0x2a32085c07d146a))) (q (q (w 0x18f20d1c43b0a5a 0x97c52a81a30402 0x168c1d685770216 0x3542f68a350cc2) (w 0x1f44d6810509be 0xc4481866c81ab 0x42e03e89ad020a 0xe7c2ea83ab0c79)) (q (w 0x51426a86850347 0x68a0fdc6610b46 0x42c0fd86830952 0x18bc33085a3097a) (w 0x19bc4d683b9020a 0x3540cf845f00fa 0x6d206aca3501ba 0x36f400540dd84ee)))))) (q (q (q (q (q (w 0x68e01181d48217 0x39a06ac66f01aa 0x6d606a87170cde 0x1b625c806d09e9) (w 0x132c0eac4b90cf5 0x752036c4c900da 0x16ec3d2806d0272 0x16e451a86210b52)) (q (w 0x41426483ad1206 0x1c5c33781b50772 0xab4325406d81aa 0x26b4018806c8273) (w 0x2722036c10500fa 0x1b40cf86870282 0xc4481866d020a 0x12e41dc807d135a))) (q (q (w 0x41433780d50e2e 0x1f44d683b90686 0x414036866f033e 0x171c0cf4031836a) (w 0x1f44d6810500da 0x132c25c834880db 0x1c5c2dc83b9179e 0x108c082866f01aa)) (q (w 0x1c5c073803100da 0x68a018c66f01aa 0x1cdc080406d8cde 0x1dac03e806d0772) (w 0x2cf2036c66f0062 0x1daa03ec9bb061a 0x3563378031079a 0x282073c32d18a1)))) (q (q (q (w 0x22448a8935086e 0x7fc186410189d6 0x316c06941058682 0x68e4dd80d2833f) (w 0x1fc40dac4a90fc9 0x14e44fc860e83ab 0x2994143842a83f7 0x34a0ffc65d17da)) (q (w 0x1040ff856b04da 0x2fb20ffc47b08fe 0x7ea100c8af0816 0x14e423f847b03fe) (w 0x22dc3038af283f7 0x1fa41008a6483ff 0x24740ff827b04fa 0x30423f81fb0cba))) (q (q (w 0x12a440d41fb916e 0x2ed434841ff907e 0x20ca100c47b101e 0x7ee0fd8201033e) (w 0x1fa2100c9ad127d 0xc3412c820114ca 0x304303868f0d22 0x28944f44201833e)) (q (w 0x1884303847b033e 0x15c349419f83f6 0x2d1c0e6807b04b2 0x22bc5dc81e50306) (w 0x11fc53288fd050e 0x6d202bc5390cba 0x1faa0e6cae104fa 0x73440687c116be))))) (q (q (q (q (w 0x11ec23f802300ae 0x15e0cf80c10c0e 0xd541ac831104f1 0x15c100419f82d2) (w 0x44053895080af 0xbdc177812f0026 0xc3412a865d0512 0x1a3c0d18691078e)) (q (w 0x8c3038057020a 0x14ba053c33300af 0xe5c4c583af0c46 0x91c3f8410586fe) (w 0x24fc3f18999001e 0x29c06089390a16 0x32f2097c47f08f6 0x1fa413e8af3048e))) (q (q (w 0x29c0608023025e 0x23ec260860e825f 0x304097827d15e6 0x75423f847b014e) (w 0xce4011812f0472 0x235400540a780ae 0x27c63b8b98825f 0x19744448769020e)) (q (w 0xc3419e812e813f 0x15e05380570676 0xc32053c1690015 0x4be347868d0676) (w 0x232a0d1c25b1a81 0x177c5f7405780ae 0x7560fc884c839b 0x7ee422888d107d)))) (q (q (q (w 0x77607088ff03b9 0x18e2100c2870545 0xd54115827916aa 0x86619c81710dee) (w 0x2a115c11710f5 0x2c2c24d849f085e 0x3614005422b8456 0xdfc51b42599916)) (q (w 0x19cc4b48c8c84db 0x142c4ee83810c4e 0x213441c8ad70b62 0x3c4576885d0ebe) (w 0x6b213ccc4f11d2 0x21ac358831f0dae 0x142c3c487af0702 0x9f458d88c30bba))) (q (q (w 0xe04063869e835b 0x178439d8a7d10a6 0x1e8c3bb883914e6 0x2d9c33982fd035a) (w 0x27cc0118ad70b62 0x2f9c41b41ad84fa 0x62c5618384851f 0x32141f8800b1916)) (q (w 0x193c4418967026e 0x21ac150829f039a 0x1e243d7818f0702 0x2c6c461850b16ca) (w 0x27120e6c2870046 0x1e8c53e82ad94da 0x12ec01188390eee 0x73441c85e115d6))))))) (q (q (q (q (q (q (w 0x19cc47482f905fa 0x2b5c2d881ad16ce 0x6b6011828f189e 0x736420850d035d) (w 0x211c5b288390ac6 0x21142eb883e85e7 0x8c65d42f7906e 0xbdc6a485d71072)) (q (w 0x12943c3431f8ac6 0x210401180571036 0x158c17b8d49063e 0x211c2ea8934863f) (w 0xcf618f85631a92 0x2f741a0c93f0181 0xc7c423833d0fda 0x17542b18d49135a))) (q (q (w 0x1764254881c863f 0x15c0de433d83f2 0x15c0db433d867a 0x6de19e88210c2a) (w 0x7fa19ec0c51719 0xab435c41b7836e 0x12ec25e82bd15ae 0x1e943a8877b03ff)) (q (w 0x71406080231082 0x20fc42085e30bc2 0xab60db80231076 0xc7c4078cf304d9) (w 0x8c17982ad0bb2 0x14ca0dbca25036e 0x6dc47e40cb8196 0x22ec0848c9e855b)))) (q (q (q (w 0x19743a181cc85e7 0xc7e25488230e6e 0x196c334847b035d 0xc7c42688410a1a) (w 0xc7e5128882835f 0x12a442641af835e 0xd260b483fc8687 0x118a1bac1c503f1)) (q (w 0x12a441187370092 0xe56310891906ea 0x27e143870f013d 0x13bc28787530a6d) (w 0x27c3f9827d0c96 0x1cdc28e83950f92 0x12f425484bb1046 0x1e241ba80c10f9e))) (q (q (w 0x1f7c2d881af0f5e 0x21321bac9190c42 0x6bc1ba83958752 0x8bc42343758c42) (w 0x1cdc0fc43a986ea 0x211c11c884d0752 0xa320fcc31f06ea 0x22221bac287181e)) (q (w 0x197447743a988d2 0x158c39b81bd075f 0x330a1dcc91911fa 0xeee2fd859b03fa) (w 0xb0a1e3cc8b16e5 0x192a1e6cd851af2 0x8ea1e7c5110506 0xf561978d6507d2))))) (q (q (q (q (w 0x1be405f894508ed 0x8744d586ad0ea6 0xf863e7846e817f 0x159c0e0811d1931) (w 0x112c2368536823b 0x104608b88768817 0x10863f982cd0fbd 0x1e9c211c5b10c59)) (q (w 0xa744db80a48857 0x2c6c3d740a596c2 0x22430680a0885b 0x2d8400540898d1e) (w 0x3d423e8048885f 0x168c44c444b81e6 0x113e5ca844e88c7 0x208c0d784a90729))) (q (q (w 0x2f4c0fc891d0e6e 0x37442341af83f2 0xbd20fcc5a30b62 0x19542cb83e9172e) (w 0xbd629185250232 0x36dc113868b0931 0x24ac115422787e2 0x61c14b8119089e)) (q (w 0x2d24005439588d2 0x324217ac3ef05ea 0x2e541ea833107de 0xe5414a852515aa) (w 0xfbc2a08a58852b 0xcc466443958b1a 0x193c1748afa87ab 0x25a43ef8c85093a)))) (q (q (q (w 0x142c5ac832d0fe6 0x28e421b88831072 0x223c2ea83d51922 0xa54337820b072a) (w 0x31a4113811885d3 0x11a414a868b0942 0xbb4115422787de 0xfbc11385a105ce)) (q (w 0xba423483311922 0x220c47a8118844f 0x8ec11983e9093e 0x19bc1748469044e) (w 0xcbc4ea82ee844f 0xa542d182270412 0x164408c849e844f 0x89c32985230a4a))) (q (q (w 0x18ca113c289052a 0x220464583e9045a 0x322a115cc85093e 0x20e41f4817317ca) (w 0x60c46185d30582 0xbe4150818f0462 0x11a40be89bf0ce6 0x89c33786530c9e)) (q (w 0x5f614388470b46 0x16c11dcc1f115d 0x2ea14acc8b0ba6 0xc4411683cb078e) (w 0x5f4642822b052a 0x5f63378883044e 0xf2c671816907e5 0x19bc441822d0622)))))) (q (q (q (q (q (w 0x74225422b844e 0xf041e281711072 0x2c60f84c1046e 0x16c1f4817319c6) (w 0x321411585d301fe 0x19bc441875f0f5e 0x20140be87f304fa 0x102c5a7401d844e)) (q (w 0x19cc15e82f90d32 0x11a40ba864b0a1e 0x1e243d780fd003a 0x9f442385a30ebe) (w 0x89c402817d0fe6 0x26409f84da803b 0x102c06384750ec2 0xaf417c87130d32))) (q (q (w 0x5d4325850f0ce6 0x1d7c3c487af08d2 0x2d204cc27d0916 0x20e41e5806b184a) (w 0x1d7c3d783c1078a 0x8dc14682310fe6 0x164c26084e10016 0x126c44083e907e2)) (q (w 0x7404c8c85093e 0x13c40be87f304fa 0x201433788471106 0x2a00ec5a3044e) (w 0x12644418c850c62 0x1ae00e866f158a 0x19bc441816f06b5 0x220a04cc26f0626)))) (q (q (q (w 0xfbc04c8c9101fe 0x28042e1866f00d6 0x1374005406b803a 0x220c0b782b109c2) (w 0x193c32b8c6f0132 0x1704500866f00d6 0x760d7801d0b86 0x1ae2858bdb1ab1)) (q (w 0x126c05484e10141 0x2df41dd800b1a16 0x2014146806b0c9a 0x11a400e8187044e) (w 0x2c270888280d7 0x2642fd863e8133 0x259c04e83ef0936 0x31ac195846900d6))) (q (q (w 0x19bc02e805904ea 0x20e41d5801d030e 0x262035c1af044e 0x2dc24d819700ee) (w 0xfa41f7805f0c2e 0xac204cc18712ce 0x13840b48cd118de 0x11bc0cb888306f2)) (q (w 0x2ac04c864f08d2 0x61c14682270cde 0x4d204cc1af003a 0x17c635810d02c2) (w 0x6c45787f2813b 0x330c6748d6b0baa 0x65c04e805b07d2 0x1e243d7865308d2))))) (q (q (q (q (w 0x6e0d7884b0ebe 0x167410682490c7d 0x2a65628197053a 0x274648829d02b9) (w 0x6c05483e907de 0x1f7c41c83ab0132 0x1ac00e81af044e 0x2740cb8c728037)) (q (w 0x14742cc83e918d6 0x6c00e80990bea 0x309c549827280d7 0x2a540fe84690016) (w 0x61c635806b04ea 0x16641f4859b141a 0x6c28e801d0bea 0x2dc0878c8e8037))) (q (q (w 0x6241c2406b80be 0x322c457829f0582 0x4dc1034099851a 0x143c5a08b3f011e) (w 0x1fcc13e82cd0c96 0x12ec56b82bd0132 0x1ebc6d883cf097a 0x28340c3875f0f12)) (q (w 0x16641f48c6b0b36 0x6c423851d003a 0x212c11388050fbe 0x3fc1034099835e) (w 0x138424d409d952a 0x7f403540a99a16 0x982086c0a91922 0x16c409fc627082e)))) (q (q (q (w 0x1d7c3c487af057a 0x182c00581370baa 0x6c4238a0d0132 0x7411388050fbe) (w 0x338c4af8d2c8133 0x1274329864f0c32 0xa341f78c8509ba 0x63c461415d830e)) (q (w 0x1adc42341619416 0x5ce0c780990036 0x5cc11a8a5100d5 0xa3431d83e918d6) (w 0x18741278255030e 0x19bc4418b6b02ba 0x26400d8227003a 0x259c5ed87f280d7))) (q (q (w 0x1934292859512d2 0x18740b0806b0a12 0x742ea8b6b02ba 0x6c423866f1106) (w 0x26441c82270fbe 0x5860d6827880d7 0x31ac6ae818f1971 0x259c05b83e900be)) (q (w 0x32140548c910ed2 0x142432686530a4a 0xa343378883108e 0x11a40864173830e) (w 0x332c0b0410d98d6 0x61404e864f08b6 0xfa41f7810d152a 0x1ac0b985990b36)))))))) (q (q (q (q (q (q (q (w 0x6c42388830132 0x19bc0d7884b0fbe 0x6e00e8187044e 0x1ae6988a511921) (w 0x193c07f82710655 0xf8204cc1990542 0x41c15280270156 0x26418880ff0c9e)) (q (w 0x2660cc8187051a 0x220c04c815d00d5 0x19bc0cc8187051a 0x1ae00d801d044e) (w 0xa7c6ae80b700bd 0x32446b283e918d6 0x61c33788830152 0x74035846916ee))) (q (q (w 0x4d40b788828133 0x31ac02f80b7021e 0x2640ce895f07d2 0x61c113866f00d6) (w 0x32a00ec01b003a 0x9f401387f30f9e 0x6c11388050c96 0x1ae00e864d0a12)) (q (w 0xbf417d83cf1355 0x220a04cc6731126 0x369404c866f03f2 0x7428e88390a12) (w 0x89c402801b03a6 0x225204ec7af0ebe 0x27440a804113b6 0x2642d8884704ee)))) (q (q (q (w 0x20143af87af1b4a 0x142400d81d3044e 0x7428e83ab1072 0x166200dc06b035e) (w 0x72405a800b07da 0x7628e854b038e 0x14742ad8c890589 0x157c31687a680d7)) (q (w 0x20c0428a990f32 0x27605581e110de 0x21418a84230f55 0x2afc2ad40a98106) (w 0x1fc04285f50abe 0x1e3c3d740cb8a3a 0xa343cb83a1139a 0xa9a07fc51d0512))) (q (q (w 0x1e9c2bc80ff0152 0x6840c7809d0196 0x20c03f81df03c2 0xa8204ec66103a6) (w 0xa1c06587a70152 0x2740d0818f0f26 0x20c03f81df03c2 0x3fe1848798813b)) (q (w 0x27604e87a90ac6 0x20c042855d0855 0x60c06587a6821b 0x1e6c43884690c5a) (w 0x19cc17c82a10952 0x32e1438083010a 0x2c582801d17c9 0x368426880491812))))) (q (q (q (q (w 0x168c2d887a70abe 0x26fc0b8851d0196 0xdfc1da401d850e 0x1e4c00e847d0f32) (w 0x1ea416882cd0f1a 0x74c03f8085021a 0x1eaa00ec7ab013a 0x746cf409d9b3e)) (q (w 0x10aa00eca250f56 0x2143d580ff0abe 0x7600e865f0106 0x166431e84051935) (w 0x7428e85f50b7e 0x214231862c8197 0x32e06587a70106 0x38a086c4a90f35))) (q (q (w 0x214211410f818a 0x322c1aa41358106 0x5bc6cc879903e2 0x17c0ef83b30f62) (w 0x6841c6806718d6 0x17d40e18a850616 0x1fc04281350f4e 0x23f43d48d9f0106)) (q (w 0x32c3d5801d03a6 0xbe44a0401d8a3a 0x1aec488829f0f56 0x18c0268061003a) (w 0x32e027806500a2 0x175416484e114ed 0xb442608dbe82bb 0x6841c681df08e6)))) (q (q (q (w 0x117c0ae8553148e 0x1e6c3cf8799004a 0x193425484b31532 0x25043d382f90542) (w 0x1aec041807f026a 0x1eac06580ab0cc2 0x194026801d0266 0x13c028806100c6)) (q (w 0x2142d28628804b 0x1aec31082ad0106 0x144031804d00c2 0x1e9a065c04f00ca) (w 0x1ea400e80cb045e 0xacc0ef4025804a 0x7403786ba8197 0x1940268025031e))) (q (q (w 0x13c028806100c6 0x576251879e8267 0x4ce0998d430f55 0x14340998bbb0f4d) (w 0x7435d8025031e 0x144031804d00c2 0x1aea012c04f00ca 0x18c0268061125e)) (q (w 0x9ec027806500a2 0x43a00ec025003a 0x29f2012c07f0102 0x134028801d0b12) (w 0x184031804f00ca 0x1132099cac1021f 0x10b43cf867f094a 0x134028801d14fa)))))) (q (q (q (q (q (w 0x184031804f00ca 0x10b20b0c1330f4e 0x7453e816100ae 0x13c032804d00a2) (w 0x4cc3d3806100c6 0x1eac23d88508267 0x176c57641618266 0x8e40bac7a702e7)) (q (w 0x7453e81330f56 0x13c032804d00a2 0x572099c06100c6 0x43c099844d02c2) (w 0x4ce1438bd4821f 0x77c0d081a90f26 0x7453e808300fe 0x13c032804d00a2))) (q (q (w 0x5863d7806100c6 0x5f64738b851229 0x1ea40b082cd0f26 0x29f20b0c7af021e) (w 0x134028801d02ea 0x184031804f00ca 0x11c4471417582c2 0x1a0c03f808101c6)) (q (w 0x14400e8a7d02c2 0x18c0278065009a 0x244c2de418580c2 0x1e7c0c2878d030f) (w 0x5d434184c11296 0xb1a0c2c01d02c2 0x68418d868112fa 0x61429e81a90f26)))) (q (q (q (w 0x20c03f816103be 0x134028801d14fa 0x184031804f00ca 0x13140c3879e830b) (w 0x740c286870982 0x226a0bac16102ea 0x68404080e3017a 0x1fc0ef81a90f26)) (q (w 0x14400e8a7d0106 0x18c0278065009a 0x5d60ba878d00c2 0x14400e817314f9) (w 0x18c0278065009a 0x1e9a0b9c16100c2 0x11f40b88173164a 0xb443c6801d0b7a))) (q (q (w 0x7608787a902ea 0x743cf84c509e9 0x760b08081010a 0x23641c685671579) (w 0x1e8c0e0851d0ab6 0x2142ec85db0f4a 0x175400e879100fe 0xce41f38414821f)) (q (w 0x58408787ae82c3 0x743c882870baa 0xd6c0b78432821f 0x16f20b0c277062a) (w 0x2141d9838d04ce 0x5ce01a879900fe 0x1e4408787a70baa 0x5cc3c8410f803a))))) (q (q (q (q (w 0x1b43394173803a 0xd4c0b482f9053a 0x1a14341831b117a 0x1eac0b9806d84ee) (w 0x1e4427481610f5e 0x1e9a0b0c10f003a 0x21408781610c56 0x91c3d2410f8106)) (q (w 0x4d431687ab0b4a 0x1e9c0b9c083010a 0x138c186850282eb 0x22cc281418588ba) (w 0x11740c287af030f 0x19946dc831b18d6 0x1e340b8817504ee 0x1e440878793059e))) (q (q (w 0x9c07f410f803a 0x62600e879102eb 0x242c1ad83371929 0x27413b8d1f062a) (w 0x6243c682cf0f26 0x27600e8791021e 0x27604e81350f4d 0x274087ca250f55)) (q (w 0x62605e80e2813b 0x1fc04085bd11a6 0x1e3404e801d0f22 0x2a40b087a6832f) (w 0x1e9c22f83728153 0x32e40d081e303ca 0x197c0c7889b0f56 0x2ac05482a3053e)))) (q (q (q (w 0x234c53e850b01ca 0x144040804d009e 0x1fc032806300c2 0xa1c00e8791013a) (w 0x1fc04081890f1a 0x2a60cb878d013a 0x29a426184c50899 0x2a40b0c79f01cb)) (q (w 0x2a600e879102ea 0x2a43c9809d0049 0x2045d7829e804b 0x1fe18a809d00fe) (w 0x1e3403f818f0839 0x1e44013865f062a 0x21743d7407f803a 0xc45cf85d50bee))) (q (q (w 0x7b40c788930b46 0x1e4413b80a90f26 0x4d43d3856d003a 0x743c8807f0f56) (w 0x3ac012878c8063 0x1eba012c01d0f22 0x18ac2ea85db17ba 0xc43cb80250f4e)) (q (w 0x42a018c083010a 0x26e418680350c06 0x18b203fc56d08be 0x154c28e86bb0b4a) (w 0x1440268085009e 0x20c032806300c2 0x1e4401887a30ace 0x17545764031803a))))))) (q (q (q (q (q (q (w 0x3fc01287a70062 0x5e3298016804b 0xff4018c4570015 0x17c0b0816f0c8a) (w 0x147401281bf0406 0x158413b836d0bea 0x22da040c01d0f22 0x2fc452f87af0636)) (q (w 0x1e4c04e80810f2e 0x1e9c01281a10152 0x2acc177408182e6 0x29f4054850b140e) (w 0x19402680250102 0x13c028806100c6 0x167417a810c8107 0x1e9c0418b970b82))) (q (q (w 0x74403b8a0702e6 0x27442ea80a914b2 0x940d0808114fa 0x1840318065009a) (w 0x2852041c04f00a2 0x20c3d54085860e 0x29640e8886d010a 0x17540b987a70152)) (q (w 0x6840408a7d13a2 0x18c032804d004a 0x20e027805100c2 0xc1414c812d1261) (w 0x1e440418c0b149a 0x281c0b987a7003a 0x29f44e885d50152 0x13401281a10102)))) (q (q (q (w 0x144030806300ca 0x25c43d74083809e 0x20c3cb8bf114be 0x20453e89d10baa) (w 0x940d080a90f26 0x1840318065009a 0x20604e804f00a2 0x2a43c9893f0f2d)) (q (w 0x19402686bb0a1a 0x13c028806100c6 0x29f44b789d08107 0x940d083870666) (w 0x1840318065009a 0x20c3d7804f00a2 0x2160b987a70102 0xd5c32281690061))) (q (q (w 0x940df827702c2 0xbe400e87910ac2 0x73c3cd40319282 0xa4c26083d7091a) (w 0x17fc1648683110e 0x1e9c04180310baa 0x1e8c0dd81bf02e6 0x20435d8085128e)) (q (w 0x1840318065009a 0x1e440d0804f00a2 0xc60878025003a 0x3143cf8db90f19) (w 0xc6c15d830101ca 0x20c05487930062 0x2040b987a704ee 0x743c881a1013a))))) (q (q (q (q (w 0x2f4c3c84025804a 0x7601287a9003a 0x1ea402b84ed0f5d 0x14400e8a7d004a) (w 0x18c0278065009a 0x8e43d3815d00c2 0x1ea400e87370f36 0x1cdc0864031804a)) (q (w 0x1eac01287a9003a 0x198c151401d8062 0x70463f88d317fe 0xabc57b4025850e) (w 0x31c46086870076 0x862018c01d08ea 0xb2463a404d89d2 0x1f4a028c9bf009f))) (q (q (w 0x19cc4d084b31b5e 0x9c18a87dd05f2 0x18e25487d080c3 0x214c386885710d5) (w 0x23040458bc50d46 0x2c943ec89a10ce6 0x12cc3e9817108fa 0x1cd41d684bd0976)) (q (w 0x8c3ef866f0f96 0x9c572801d00c6 0x1f645e887d680cb 0x21c0c785cb1516) (w 0x1943ee865f0542 0x59a030c02700c2 0xd54134800b02b2 0x31ac229817106b6)))) (q (q (q (w 0x1944013808700be 0x8b418e406588b2 0x20e33b808186b6 0x1f32032c0650861) (w 0x2160138289120a 0x8c59980630fb9 0x1f4c3e580850fbe 0x186013806100ca)) (q (w 0x1841668b330fe1 0x5c46a1808280c7 0x5c4013808080cb 0x31ac22c84308107) (w 0x6d2041c083010b 0x21e33788e90046 0x4bc3ca81ab0551 0xf24282409d96c2))) (q (q (w 0xe0c1eb897e8153 0x14342ec80e58b06 0x166c1a887eb18d6 0x72c1288cab0496) (w 0xa2c32b86550ab6 0x9c2d8828d0742 0x39463540eb8fda 0x93c3f583510a1a)) (q (w 0x1fb42d88b8f04b6 0xa2424040e58baa 0x3e40ac80a881ff 0xd4452e81a3068e) (w 0x3944f280ff04be 0x2743f980eb0baa 0x20c04383750b62 0xa3432b86550fda)))))) (q (q (q (q (q (w 0xa240318061059a 0x2c9423e8171004e 0x18c67d817108fa 0xd52031c061059a) (w 0x5c4186833b010a 0x20e23e81710a02 0x141a042c47d0dbd 0x35140ac82a90852)) (q (w 0x204114831d06aa 0x31ac22c85068103 0x11f40b880270102 0x1843108085059a) (w 0x20459287ec8103 0x184166847d02e2 0xec04580448103 0x7457289751182))) (q (q (w 0xc5404083d0810b 0x1faa043c061059a 0x2e40c78bd11516 0x27632f89110542) (w 0x1fc404e8d430fd9 0x2043f380870966 0x18603082cd00c6 0xc5432f802700c9)) (q (w 0x19651283d080c7 0x214c040cadd10d5 0x130437a843b14de 0xeb404284d709b2) (w 0x2c943f6873901b2 0x2b9400e847d02e2 0x8c3f984bd0976 0x28943f880270f96)))) (q (q (q (w 0x28943f881b500ca 0x31c094834480cb 0x34ac42084750ce6 0x9c3ef801b108e) (w 0x745728daf0982 0x275c1248350810b 0x32c23a4087865e 0x21c1a887cd04be)) (q (w 0x3084339409d8636 0x1a1c04e82f90602 0x18401380851466 0x2e9c01e84c100ca) (w 0x2c6d7847d02e2 0x275a042c4dd09c2 0x2a6180832f0412 0x91c4268a331006))) (q (q (w 0x2c6d78085012e 0x19426084dd09c2 0x28cc04e8686810b 0x1a045418350812f) (w 0x9242e7409d8636 0x98c12e40cb84be 0x168c339862d0252 0x1474065835119d6)) (q (w 0x2b8c2ea87fb0ffa 0x10c04e8685114e 0x230425d86a30e1a 0x200c3e687ff138e) (w 0x27600e8ae5046e 0xb7417281210129 0x17c0c082130b02 0x2e436686e30c96))))) (q (q (q (q (w 0x231c07a86b300d2 0x217439d8095817a 0x9f45398bf10642 0x8dc2458097013a) (w 0x745728c6b010e 0x20145978840812f 0xeb404b884d0036 0x21c48984f1004e)) (q (w 0x5c423e831718d6 0x18403b8ba7007a 0xc5c6358b1500ca 0xf623e8171010a) (w 0x29e428d8129167d 0x12ec3258ad70ce6 0x6c4238d2b1082 0x2b9413e875f109a))) (q (q (w 0x25442e401b803a 0x29cc5a6832117e2 0x2b94245827d0036 0x12f4040401b803a) (w 0x1a8c429870d0086 0x1ffc5e288c10976 0x200c402873d0f9a 0x6e572801d0036)) (q (w 0x4dc00d82890821 0x114c27f401b98d6 0xeb401e801b0016 0x13c40328061004e) (w 0xc5c6358b151226 0x6e23e8171010a 0xf65398b8d0fed 0x22d44e384cf0061)))) (q (q (q (w 0x10c56d408195ca 0x16c435c87090d5a 0x207425d84bd178a 0x230404087d11042) (w 0x2b9400e89c7116a 0x9c1d68b2503aa 0x6c0b884f100ca 0x6f200dc06308fa)) (q (w 0x1c543fb4063862a 0x6f432f8a331362 0x2c541a1408194c2 0x19403180811046) (w 0x79c09540638036 0xa7c144828b051a 0x2b8c51386868103 0x12c425a858e810b))) (q (q (w 0x21e4148a271182 0x2562ec84f312b5 0x189438483ff0085 0x2543e988c1027e) (w 0xc9c19480870bb2 0xeb433e85a3010a 0x197c032831f01b2 0x9c6a1801b062a)) (q (w 0xc2042c01d15ca 0x8f441380c9098a 0x19418f80850ea2 0x197c18c8ae50036) (w 0x17540bb8c68810b 0xec342800b0982 0x275c35c831b065e 0x2cc6b786c50822))))))))) (q (q (q (q (q (q (q (q (w 0x193c326828104fa 0x2b9400e81270ca2 0x11dc3b7839c810f 0x1bf40598001018e) (w 0x2d3435c86a30d8a 0x49c14f8db1010e 0x2b9446089c70156 0x31c57f4001803a)) (q (w 0x1bf434f850b010f 0x192c1b086a310a6 0x23044e388b5169a 0x1af204ac01d15ca) (w 0x25e00e8ae5168a 0xec00584c11439 0x35bc2088097046e 0x4237809504fa))) (q (q (w 0x271c45a864f0ca2 0x223c11940019182 0x1a1426083ef0baa 0x8dc193803b0016) (w 0x9f46b78411012e 0xeb4237809504f6 0x25646089c7116a 0x25405580810545)) (q (w 0x1272000c3ad0002 0x28cc16f84c101fa 0xfa46b7827d0642 0x417c8c6b0602) (w 0x2cc04b846e8003 0x1a142f587590d8a 0x74572828101b2 0x1b14059804a8103)))) (q (q (q (w 0xabc35c885308ee 0x22d425e8081064e 0xa0413f89c701b2 0x11d2040c01d15ca) (w 0x25626288d7055e 0x230404a80811059 0x21c00140819aea 0x144c35186bd0dfa)) (q (w 0x192c46088b50a36 0x745728b4d138e 0x46ba808114f2 0x3641d6831f010a) (w 0x6c0328061004e 0xc042a4400180c6 0x18612481428037 0x4c00880b518e5))) (q (q (w 0x28141a9816504ea 0xc0445883330036 0x20c0de401b8046 0x651280010046) (w 0x18e2b3851d0b4d 0xdc2032c8971001 0xb84299408182a6 0x1f62041c06f19c2)) (q (w 0x1ab2042c7d51636 0x744354087803a 0x25e00e86b0812b 0x1ad2029c01d00a5) (w 0x74350409d803a 0x2b9400e80688197 0x2b9400e86a280d3 0x7457286b881cb))))) (q (q (q (q (w 0x2b9400e86bc81d7 0x2b9400e885281f3 0x3fe572869881fb 0x1a72001cae50005) (w 0x2b944c1410b95ca 0x745728a6c821b 0x2b9400e8aba821f 0x49e572869e8243)) (q (w 0x2be2095c01d1651 0x743a9412d95ca 0x2b94256413595ca 0x743ac4137803a) (w 0x2b945a0413f95ca 0x745728c588287 0x7457283b082bb 0x59e00e8b6282c3))) (q (q (w 0x30fa0b9c01d0e21 0x74132417595ca 0xbe00e802e82ef 0x606572801d0689) (w 0x2cfa0c4c01d0579 0x26aa0cbcae5003a 0x7459d41a3803a 0x7402241ab95ca)) (q (w 0x2b941c4404595ca 0x2b9402541ad803a 0x2b9400e81f68097 0x74572867a836b) (w 0x2b9400e86f28387 0x7457281fe8393 0x2b9400e80be8397 0x7600e8098817f)))) (q (q (q (w 0xaea018cae50061 0x11da04cc0c50596 0x3ac04341cf8256 0x14bc10f81a283a3) (w 0x21a0eac37f112a 0xa040e741df81fe 0xae4194832704fe 0x6a406282cb0132)) (q (w 0x78600180f8839f 0xb0a0f1c0650c95 0x2e5c58541e58d12 0x7e60758af083ef) (w 0x16820fec6bf01f9 0x21a0ffc51d0c12 0xa442a742038dfe 0x130424e8a608413))) (q (q (w 0x8661448b58841b 0x26dc02b83390111 0x1a3c20685988113 0x8ae4f58176844f) (w 0x208458d891d1039 0x8b60de8057035e 0x8b61168bd31031 0x6dc40c898b100d)) (q (w 0x228c18c88b90ade 0x6de11682390cb6 0x8b61d784f10379 0xaa118c5e101f9) (w 0x197418089df1b06 0x8b440b81b70512 0x11741a4800a8057 0x2062119c64308ae)))))) (q (q (q (q (q (w 0x6dc3e8822f0032 0xee44038d830f76 0x72a00cc22d102e 0x8b645f81b795d6) (w 0x208400c8235903a 0x3040d78745062a 0x19e441042398056 0x6bc3a288bf0396)) (q (w 0x197411c802b0182 0xac0d780c115d6 0xac00c881c8057 0x2cf40408bdc8033) (w 0x306a015c0571162 0x208200cc01900ae 0x6600c8081944a 0x34423a8b7b0015))) (q (q (w 0x11bc055844b017a 0x13446d7880706fe 0x1502068c01902e2 0xf463584250dca) (w 0x285c05e845708ba 0xc405584c10896 0x5c43a289c708de 0x201c1bf87d1059a)) (q (w 0x401ec019103e 0x207c41180d10fca 0x16942ba40d18032 0xe8c22a83d28397) (w 0x1a3430180048473 0x8c00c40058d22 0x91e26284c3035e 0x91c4124249904e)))) (q (q (q (w 0x92e2b28828848f 0x5a127cbbd0519 0x22241d481830772 0x14745de828d0542) (w 0x45200bc0070cba 0x92428683b91672 0x60e01181af0cba 0xa8408a818f152d)) (q (w 0x2ef400b828d0ac6 0x335432e84c10306 0x8c0d7824b1636 0xee434d8114802f) (w 0x92c124850d0b62 0x16c44ea8016822b 0x92c26084e714c2 0x139c5308007045e))) (q (q (w 0x91a003c1150982 0x6bc2608993000a 0x19fc2288a60800b 0x8c60d4005800a) (w 0x160028007035e 0x1022003c05701dd 0x139a00bc33900ae 0x2c7200bc0170112)) (q (w 0x14c386408984a2 0x3ac22440538086 0x24144164115919a 0x2c0c2394183909a) (w 0x213441b87371ace 0x9265e98247800e 0x21340e28a730181 0x1f7416580c5000e))))) (q (q (q (q (w 0x9263e387f10492 0x21341248b030bf1 0x11fc0de4249800e 0x302128c8cb0492) (w 0x11fc12881c50306 0x1c3f888cb0492 0x71c47982c08307 0x20b44a6851d0752)) (q (w 0x1cdc1178007109a 0x9266c18183050e 0x9243878aef0ed1 0x60c143865d05c2) (w 0x20da124c5270e6e 0x8bc67742519252 0x1c4268b0304a2 0x20fc12482e11026))) (q (q (w 0x6c428e809e800f 0x60c1438007048e 0x1c124819a800f 0xdec287852e800f) (w 0x1c603882f0813f 0x1e51283b9000d 0x137427084930019 0xdba006c4690a3a)) (q (w 0x43a02ccb9900b2 0x64c29b418385fa 0x1a1c08785270fa6 0x1445f84bd0976) (w 0x6bc2d8885b0e92 0x20a40e280c10046 0x66e2548018800b 0x114460d4005800a)))) (q (q (q (w 0x6c65608005800a 0x19bc0bf802b0681 0x158c412850b0362 0x1f9a015c00511fa) (w 0x158c0bf802b002e 0x1433788fd0ade 0x2464002c4b30362 0xae39b819a802f)) (q (w 0x265423241b1845e 0x1f8c2868b38845f 0x217417c822f0fd6 0x6c402b81af1a06) (w 0x1cdc45c80171b06 0x714060865d000a 0xa8402c828c802f 0x33a40cf4057853e))) (q (q (w 0x1964006871900ee 0x31ac18983e91af6 0xa8c37883a8801b 0x8a40b784f7049e) (w 0x232c6c1800d00ae 0x197439b88b9038a 0x5e1568016801b 0x66c0d88005001a)) (q (w 0x14740d88016800b 0x1401584a90032 0x147c05a8afc800b 0x2f0c5ec400d8a42) (w 0xe0018702802f 0x1092015c2771b71 0x15e22e84571916 0x1eec3fb82cf0c6d))))))) (q (q (q (q (q (q (w 0xc04196835480b3 0xb44547419b82e2 0x17c1f284388363 0xa7431e8a7b077a) (w 0x5bc0a441c59402 0x1a9c63588ad0296 0x2520a4c45708ba 0x8a625487450976)) (q (w 0x21c2113c2270d19 0x14003422f850e 0x1844309842e800b 0x52c1644007825e) (w 0x9dc1a988ad173e 0x52e175820e825f 0x74646084bb03a1 0x2ce23789630165))) (q (q (w 0x32415b814508e9 0x83e55084168193 0x65a123c8c101d5 0x926324850f0192) (w 0x18b431389f303f1 0x83c12480c90436 0x1eea0fcc5110c92 0x201c0fc82cf0002)) (q (w 0x1d1454b8cb90ce6 0x6440f84bb0b62 0x7e625e84b30556 0x19cc54c82f917c5) (w 0x50a124c5b1031e 0x9f4325852b09de 0x12f425d808702ce 0xaac3a280010f76)))) (q (q (q (w 0x6440f8249100e 0x14b4339424f843a 0x53461d880684a3 0x2cc4bd88190bea) (w 0x5ec04981a301fe 0x14a4237839f0c96 0x13c433782510b52 0x1c2c04386ff0b46)) (q (w 0x1d1406586c9012a 0x24e40e8673043e 0x32e285862f0385 0x207c16780270f75) (w 0xf3c0ba40ff8032 0x1eec0cd87e482f7 0x207c3e882d1059a 0x269c40e41c38032))) (q (q (w 0x201c456881906fe 0x9c0b883010e9e 0x5b2128cc1b0386 0x92454b416d812a) (w 0x22b440e82498b62 0x3fc40381710602 0x306c0e182510fca 0x12f410e816681ff)) (q (w 0x36942d888c30ce6 0x242c40e42518a16 0xcb43a7881904a2 0x1eec16787e50602) (w 0x6440f874501fe 0x3fe60d81c305aa 0x8a20e1c2fb0ce5 0x1bac1bf8963156e))))) (q (q (q (q (w 0x74c01382d3100e 0x1eec15580ff0fee 0x208c06882348453 0x1d143dd8229009a) (w 0x34607f87f71836 0x109c54b8063100d 0xf3c63f81a3066e 0x12f456b801d1032)) (q (w 0x1d1431085b10976 0x175403640638fa2 0x12ec00e881880db 0x191432185610b46) (w 0x3fc3fb874500da 0x208c3e882771836 0x207402b84e9003b 0x207c06882d100c6))) (q (q (w 0x3fc3fb8c1b0032 0x2bac075818880c7 0x4124880681a3 0x18c3f282cf0f76) (w 0x7207fc019103e 0x22b4635845d030a 0x1f440b880ff103a 0x1f9416782cd0f76)) (q (w 0x306c00c881f00c6 0x208c11a87f6803b 0x6f4026819b1b5e 0x263a031c66f0e8a) (w 0x39434189290b5e 0x285c0ed84c103a2 0x34440e809300ae 0x13441188c10116)))) (q (q (q (w 0x19cc3fb8817097a 0x1d1417c83010966 0x18c40384bb0fa2 0xd5207fc019003a) (w 0x207402b8a17187a 0x1fdc460808b01a2 0x5c4026819b1046 0x643378745037a)) (q (w 0x207a031c0ff00c6 0x5d202cc01900b2 0x24bc0b3837b0506 0x4a410e8381010e) (w 0x1b9c49d850d00de 0x93c33940ff8e8a 0x1f9440c88c30b62 0x3fc40d843f188e))) (q (q (w 0x22fc06840ff8102 0x6163a2832502eb 0x614463874501a1 0x136407f88230102) (w 0x3fc41181850d0e 0x53c3fb41858102 0x8740fc4189830a 0x1f94339812905fe)) (q (w 0x271c07586ef0b62 0x6243f28bc5117e 0x61404080ff1046 0x894260896081ff) (w 0x64c037418588be 0x28041fb881b02ce 0x19cc094818500be 0x9d404087450b46)))))) (q (q (q (q (q (w 0x3fc40e82770fa2 0x207c15580010f76 0x73c40c41858032 0x1d140c2863d0abe) (w 0x1eec22f82770fa2 0xaac000805905aa 0x6440f80ff103a 0x57c12386ce830b)) (q (w 0x69407180e10246 0x207c01f81b1018a 0xf43dd40e18032 0x1f440c2880701c2) (w 0x2074278825f04ee 0x20400e89c701fe 0x19cc22e8978807b 0x2952070c2f918d6))) (q (q (w 0x201c3e881238436 0x10042af856102ce 0x1d1444985371032 0x57e0948019103e) (w 0x57c10e84bb02cd 0x206a0afc1290e8a 0x19ca0c2c81914ea 0x191432185a302be)) (q (w 0x36e402c82d50f76 0x20407f881d01c2 0x59c10e812282bf 0x48e33984010252) (w 0x1b940ad878301c5 0x2a3409185a30466 0x1040a487d1007e 0x57c21d845f100e)))) (q (q (q (w 0x36e43dd805905aa 0x207c3a2803d01c2 0x2074040801d0032 0x61200cc2ab01fe) (w 0xd5201ec29d0592 0x1f4401e805982d2 0x2074342831b00da 0x1fdc180808101fe)) (q (w 0x6600c85d510ba 0x25434d821f0a65 0xf6384870b0286 0x11bc4b1814d015a) (w 0x1f443a2837f0976 0x2fa071c0630f76 0x24c0c88671013e 0x2adc0e440938e8a))) (q (q (w 0x76c03781d102ba 0x230425e84bb0126 0x1d1429c80e30186 0x1f4400e80ff09e2) (w 0x643f280630f76 0x12f40e840938102 0x1d5c0d387450186 0x1f9403187bb0fa2)) (q (w 0x24c40c80810032 0x2e44500881a80c7 0x22b440c831b02de 0x191407085611216) (w 0x18c13b806d0c86 0x20400c87e500ae 0x208a00cc0ff103a 0x3fc40e8019014a))))) (q (q (q (q (w 0x1b606a869a80c7 0x201c040850b00c6 0x207400c882300fe 0x1c40c406381fe) (w 0x18e00c882300c6 0x1a5419d826f1ad1 0x115c22e800b18d6 0x201c286806c80ff)) (q (w 0x17f404086450abe 0x4f403f8c471036 0x3fc40e80191046 0x10541a6850280db) (w 0x1fc036826f061a 0x6441185fd027a 0x1fda036c0ff103a 0x1fe18d833314be))) (q (q (w 0x2c842ea8cdd1035 0x25843dd40938d26 0x181413780e11b72 0x1fc04984c1061a) (w 0x1f4403688190352 0x208c27487e500c6 0x2074040801d0032 0xcbc2a0401981fe)) (q (w 0x106c10183dc803b 0x16142c3851907f6 0x56421b800a80c7 0xc6c571406d84b6) (w 0x3ac352816080ff 0x24e2d781c28103 0x6f2048c0910215 0x2efa00cca250032)))) (q (q (q (w 0x9040e4409f864e 0x30e29d8476817f 0x25c0d586c70165 0x3862928be0812f) (w 0x212a071c0c901f9 0x30440040ff835e 0x3632a800c8183 0x1c82091c0230031)) (q (w 0xa5c038413d81ca 0x50e011814e80e3 0x7120a7cb811059 0x56e22b84fd044a) (w 0x57e2878511032d 0x264c1108c7101d1 0x62074c0a50bee 0x1fc20b0c023094a))) (q (q (w 0x5840c2c83714c6 0x58607485f7126a 0x640b084a51005 0x269441240238046) (w 0x17dc49a80e90046 0x89a011cbdf014a 0x16fc05285f70c9a 0x20b2011c023176e)) (q (w 0x5c2a840298052 0x2960028576802f 0x20d2074c0050af1 0x143e24161800a) (w 0x64600284888313 0x21220cbc0051021 0x1442141a5800a 0x6be00287ee834f)))))))) (q (q (q (q (q (q (w 0x121a0d8c0051079 0x1441541c3800a 0x76e00287da839f 0x2eca0fcc0050905) (w 0x1450b4203800a 0x886002876a843f 0x90a113c0050561 0x140324229800a)) (q (w 0x78e00281e280cb 0x33c2002c005155d 0x211205bc05f016e 0x128400c423391ca) (w 0x90e24e8018846b 0x30a2123c4990031 0x364c060406d80da 0x58e01181628493))) (q (q (w 0x19aa102c51d0409 0x101c08d424f8a3a 0x7c62ff81f08237 0x30ba11cc55f0471) (w 0x7c0d14251866a 0x8601081aa803f 0x1420d1c4e90a69 0xbec0c140518abe)) (q (w 0x6ae24581bc8307 0x329205bc28d016d 0x1dc0cf41bd8cde 0x57e324815e80ef) (w 0x620cfc4690031 0xfc400c425d87d2 0x9861f1801884bf 0x62131c3ef0031)))) (q (q (q (w 0x138400c426589ba 0x9a624b801884cf 0x6208bc1170031 0xfac00c41118222) (w 0x46608c801884e3 0x62139c49b0031 0x122c0094019893e 0x4624580108027)) (q (w 0x20a097c561025d 0x71c12240838af6 0x14540d642458a42 0x3654636800c835b) (w 0x9e6290851f050e 0x28e10480a30589 0x62110c4630441 0x1a1213dc2471aae))) (q (q (w 0x2c2c5114281827e 0x4405a428b8532 0x278c2e440118026 0xbbc0738c3706a6) (w 0x5bc2804013865a 0x115c132850281cf 0x99c0b482268523 0xa560b482c88527)) (q (w 0x2ca14cc01d05e1 0x31c36386fb1622 0x11cc23a804501f2 0xa8e13282468167) (w 0xaa60cf82a784c6 0x1662156c261048d 0x136406842af84c6 0xe001835e8563))))) (q (q (q (q (w 0x812159c4a5039d 0x7a102c00b040e 0x14bc29b8511043a 0x23044e380fc840f) (w 0xaba15cc095056f 0x8c2157c51d0c12 0x2e5c03842318bc6 0x97c12e801d0016)) (q (w 0x1474070859904c6 0x4b43424071842e 0x812070cbc50d06 0x313400c824702a6) (w 0x1662096c2af04ba 0x462102c25f0a46 0x8160888205149a 0x7400581171189))) (q (q (w 0x85e18082af042e 0x171430d82550431 0x91c0a9899c84ab 0x9742cf41538032) (w 0x257c13d829e8577 0x7b42b68040857b 0xd342b941eb83d6 0x149459641ed82de)) (q (w 0x98c12342c38c9a 0x6e60dc8208858f 0xa8a050c0a104e5 0xc3c0ff420984e2) (w 0xf6c1ec81e085bb 0xb6614282d90b16 0x81610281170539 0xb7e37880bb13f9)))) (q (q (q (w 0x3e3f1800f0fd9 0x17c2093c1270c95 0xe040ea413d827a 0x3a20eac64904fe) (w 0x192c1fa81b303a6 0x258c25f41b3856a 0x258c22084be84ff 0x2a15ac37f076a)) (q (w 0xf3c04842e584ce 0x24656984751532 0x18b2082c50b0209 0x782173c4410806) (w 0x147408e41e186f6 0x2fe0a280be85d3 0x9ca029c3ff00a5 0x572175c11704ce))) (q (q (w 0x4d4298415d969a 0xb642be83db0956 0xa1416d8491158e 0xc8c286892f0506) (w 0x155c0f242d9864a 0x14c20f2c5e5099e 0x36c27a42db8326 0x244017804b022a)) (q (w 0x3f40e482850506 0x2a6c239864b0962 0xb6a017c03b0116 0x20ea025c50d0b5a) (w 0x2bd412340db946e 0x456519878f0982 0x29cc11880c7024d 0x9fa063c73b10ba)))))) (q (q (q (q (w 0xa141c0810b06f6 0xb1a093c6c10c92 0x9440358c8b05c6 0x1ae0e08c6d139e) (w 0x9fe3f6824b19b5 0xeda16dca33076d 0x1a6c3fa42ed9a36 0x9cc08b800a85e3)) (q (w 0x97c11a42f5858e 0xc1656c87e685ff 0x2b8a183c37f15dd 0x2ec139430985ae) (w 0x9ac16e81e6861b 0xf32135c51d1b62 0x9ae13582dd9916 0x2304188c0910241))) (q (q (w 0x5ac05c80fa862b 0x5a419b835881f7 0xc66114864a862f 0xb6626782d91431) (w 0xc7600e80590015 0xd418b854d0a85 0x157c13b81c1023a 0x9dc2b0891e8647)) (q (w 0x89414882e4864f 0x19c137805f02de 0x157c22f89d30616 0x742033c5f50a3a) (w 0x3240af41d18116 0x44450082048617 0x2e44120812a8223 0xba102c94f128e)))) (q (q (w 0x1d3c3f842419182 0x1c2194ca251006 0x289459140718bea 0x1d6c66b80308657) (w 0x2894416884d13e2 0x86c3848bc68063 0x271c46081d101d6 0x74210dcbc50ce6)) (w 0xcbe460805314de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,110513133658233),(1,222852783892173330467636002820),(2,1053968765165699183),(3,17114652897),(4,69825095778335),(5,13825851550),(6,127008828096665),(7,1080992566852632630),(8,5829873774056508137563),(9,1053945679448563890),(11,8781695141208057798856),(12,115462278168666),(13,1148550408681357465),(14,13825990843),(15,2804103279580172009500),(16,310772565826306066),(17,17114734827),(18,9003056070090022117545),(19,13490266265),(20,1135030259721920582),(21,1085491217872265369),(22,145138219417609),(23,2576143347854823741312842905075716),(24,139653010128951),(25,109961363890200),(26,1085498367181136041),(27,873798943896756375),(28,72544293992041607452762265),(29,8523595823),(30,101854804536431869893427204),(32,13423018121),(33,12396644407632502292552),(34,252568180648994884226788868120),(35,11275534473),(36,13423149193),(37,7181017129),(38,1148541612319899801),(39,72846340961487381234901150),(40,72846304045467490575597721),(41,29017208394611397446828036),(42,56631359135817),(43,132506252353719),(44,123707810349215),(47,13691617436),(48,131953275003048),(49,2231332483792440350187069628448772),(50,102266796179507),(51,8892389116449130094682),(52,222656339492894),(53,581901641678668241595125710938),(54,1103509467558568127),(55,8389484580),(56,8892393622248183259226),(57,127007418933417),(58,1085494515132055716),(59,1080987618379104415),(62,140203907621051),(63,105011884204139),(64,2271867583673276902892168645165080),(65,138551887749156),(66,8855473075662380572712),(67,1747438439814627332),(68,100067035119783),(69,1040415),(70,837759151493054619),(71,13020446739),(72,1769966335502540804),(73,68726657867821),(74,1769956437951479812),(75,22971214039294222864105476),(76,279253416218509337),(77,9002812841073782751383),(78,1823999633479925764),(79,69825901027375),(80,8265087214203660591194),(81,7785399798050401337496),(82,128108541313192),(83,123708883976353),(84,15772115119),(87,1135035760232996921),(89,30831076739379257791463448),(90,106663500783765),(91,1098990472284962978),(93,10403119253),(95,3505232689414258737191),(96,12483231802),(97,463925191203282966),(99,38387564002668302687420420),(100,30790016974879),(101,38388006922677856573292548),(102,140200014258267),(103,1085494516071678121),(104,38388006967732546490843140),(105,140202833592494),(106,15704498285),(107,100066498166935),(109,1080992560946446404),(110,1085497267669508265),(111,252231817850200084),(112,14462819373070754127927),(113,14462598665349240340526),(114,224855362748446),(115,123709958062237),(116,131957033337000),(117,213860246470686),(119,17114824928),(120,9372026955621817253998),(124,217708537167902),(125,118757793144968),(126,215509513912350),(127,17046683768),(128,77077913367027209771221144),(129,69826572542026),(130,7584145481),(131,14161313944),(132,10403119255),(133,1769950939722170372),(134,2877899259225504448536),(135,314460346836157933512206548996),(136,1085496715363180634),(137,100613837512767),(138,4685796230817277659220219603124279),(139,102815008776282),(140,873801142919979098),(141,1058458625595957434),(142,1040455772226904233),(144,1765480878152605755),(145,2089050),(147,973058351120897168132840636420),(149,31132459499919444575141892),(150,4787230568104063305715539621806170),(151,1085497268072054953),(153,17114259622),(154,2804202359321729925138),(155,4686036006804161781764),(156,53880298070055),(157,427872753006354440),(158,33854018603831621241389086),(159,1751970081485447198),(161,17114292407),(163,1085494515132055715),(164,1085491219281551496),(165,70730720777161778232909986),(166,831929559864841930209755471897),(167,1135030259721920534),(169,7748542340349335666778),(173,72846451614928027107532958),(174,2576143350272859703855555109339166),(175,245135099435361030810590478340),(176,15436021862),(177,1085496718316085374),(179,2804179850669911670788),(182,18611139240499724157555140947368673284),(185,37480242588281407508021252),(186,4686036006802014060548),(187,22971398560786952654913540),(189,1751954135546552324),(190,2089143),(191,9372081028507381792864),(192,4612194984011904548882),(193,314474551788383930695167729668),(194,1135033562149388347),(195,1013424276106108990),(196,10201530392),(197,13825925270),(198,8560329705974935371934),(200,14564262040),(202,16443195450),(203,13422755912),(205,123707608981657),(207,14161297498),(209,1148550408412930200),(210,16912449656),(211,16107110512),(213,16913268827),(214,34155954879298854141222916),(215,12214796342),(216,15704457322),(217,48853997212729816275017295943168311342),(218,2576101250941131395784070798860322),(219,4686036006803289366532),(220,100616656674968),(222,128657893859388),(225,15034163352),(226,4888642613401906513302934726623388),(228,2877975834164675854366),(229,62129588461610),(230,1144046262452551806),(231,15033368672),(232,4686035969967367880708),(234,2693472360781331005444),(236,3984857048028191006761),(237,11275272232),(238,453139856041862882764267921428),(239,22972025741072761161400324),(240,23576599340351717395021828),(241,102266796179554),(242,6752310041537537695835),(243,130303403532450),(244,69825901060143),(245,8892123369982295048344),(246,72846562340430114973016225),(247,1058449279075770522),(248,1085494518957596873),(249,1085495065156329608),(251,918837140267589786),(252,15034163400),(253,9298240005711567224874),(254,181974409265182),(255,1058472919918264490),(256,134153036554388),(257,1144052859925217400),(258,38387342839885705471213572),(259,3984839030880432619548),(260,1013425378772410458),(262,1144037464211669087),(263,7584186447),(267,1062978720179380314),(268,12752216234),(269,21104030014093089358893642913304248324),(271,123709957996744),(272,15704457325),(273,9371806279240076607639),(274,123709957996701),(275,1085491220153893016),(276,15704457315),(277,1541601795786501829619875588571140),(278,572025879736573956),(279,1099007517198532791),(280,1765480880501809182),(281,9298240003512543969374),(282,999914579554418778),(284,8892371093803075444872),(285,855786196063977627),(286,1053965466630701078),(288,314470623517434538733471186948),(289,122059347935322),(290,1044962119425343651),(291,122059885199450),(292,837769597523804217),(293,131956428636255),(294,1085497268072210633),(295,1058473471284469929),(296,100617260753065),(297,9298240003517442941000),(298,9372026984762365821115),(299,8855491107653075984456),(300,1040444775902625950),(302,129206375243866),(303,129206240960602),(304,113813212455002),(305,129206509461594),(306,123710025097306),(307,123710024704090),(308,116012101099610),(309,71032915122378117446148249),(310,7248633929),(312,113813078171738),(313,122059884806234),(316,127008828219545),(317,945866984905678938),(319,8855446063963912003696),(320,1751970081216643102),(325,8633923006042299736218),(326,1589427),(327,9372081028507380973679),(328,1085491219147259994),(329,1085491215925968986),(330,1085498917339799713),(331,13020651699),(332,927844889882149018),(333,1085498367919579305),(334,132507192090782),(335,12617810068),(337,1013425378772467802),(339,1058469621584748634),(340,1058469621383053402),(342,999914579890380890),(343,1062978720179544154),(344,38388006967741893614985220),(345,123153691902043),(346,105181121607962558659633160),(347,215512802320430),(348,38386198925586951374602244),(349,8707921672961913077850),(350,584378731273476037518158151770),(353,8670992135124942160040),(355,1058467972317306970),(356,132507192058014),(364,4685954929914093576196),(365,6863008534123541938231),(366,1040444775902625945),(367,71637488735172819424575637),(368,138551887888453),(369,122608902586519),(370,1013432525530710106),(371,62127574949936),(372,1058472919515455657),(373,1013425377429938266),(374,8264979114618329751610),(376,900822187304042554),(377,103366643867800),(378,8670969629222037209178),(379,9298240005718479437935),(383,8670969629222573916250),(386,1008906382290452574),(387,1220681),(388,4685981960308085186603),(389,245135099435361034110064885764),(390,999914576198934618),(391,1040445327000658083),(392,38386863111971241030279172),(394,4685896373223601692676),(395,123707340488863),(396,15704457266),(398,1013423178474021038),(399,17047486590),(401,8892371098750474969257),(403,1085494516071604360),(404,1040424430977105974),(405,15704490034),(407,2576175538829279992168817291919364),(414,69825095720985),(415,15033909306),(430,1085496718316200105),(433,8707709976289488486569),(434,12027736557651680100423),(435,6693457642115383086335111113244739),(436,138551887618068),(437,112161528709268),(438,8892389116999288594608),(440,131406673731742),(446,68726054035529),(448,802893),(450,106663500767381),(453,13691846853),(455,4899495958),(467,113263121064130),(475,837769596450357306),(479,70126220865768382243831944),(480,1144014371111813214),(481,1053952272356966436),(487,483363),(495,6693457643626835562802872377180227),(508,1486240109874995269),(524,508967788036612144),(528,9371765736944067092537),(530,132506252312766),(538,1148541612789784753),(542,8892393620598916128926),(543,140203504967863),(545,132506252353725),(546,9298240000213807407177),(547,1085496718316355754),(560,1008921229322191048),(565,9371765728147974070329),(578,1103509467558240425),(583,8855256894083771007033),(611,6510010399),(612,69825901371471),(616,132503433502880),(628,140203907621047),(637,8892393622246639665310),(651,1144042960696295550),(674,9371999958216127406176),(675,104465417109661),(682,8781690634857772032165),(683,10134478939),(696,1144014369366794299),(697,8892402629445894406300),(725,876621),(731,68727060938797),(742,138554573168874),(755,9372081028500267262014),(791,69825901379663),(795,571989592027619353),(818,1085491218006483097),(843,62127306285097),(845,7248560201),(851,132504842911913),(852,3252489),(853,3318025),(855,1085498367650930864),(864,3219805),(865,1085471976418779296),(876,8389410861),(880,95119098560648),(890,1013431975909335193),(895,3187019),(898,12483264570),(903,127005875265688),(917,71335294362929935181734050),(925,571987942693027871),(935,127006143865001),(939,68726389317673),(946,72846304040963891955007624),(951,843826),(952,855787295105867929),(960,72544330885527005354639528),(965,1071984270166769859),(982,69825901322313),(985,819747501359702073),(991,8855473066866287550488),(999,139651399532613),(1069,123158724870213),(1070,69826370822199),(1071,12752216218),(1082,7248560195),(1094,69826572541994),(1095,1071985917487964323),(1103,6913015887),(1106,6912770084),(1110,132503768998048),(1111,12752183446),(1112,17114292378),(1114,5),(1117,12550856854),(1119,8523751503),(1120,1040463),(1121,68727060881444),(1123,8523472958),(1128,113262516822174),(1131,8523620414),(1133,69826572509222),(1135,6912786470),(1139,17114259606),(1140,9372081028507381448758),(1141,1884165),(1144,508960090515644448),(1147,8389533756),(1148,60480321019977),(1154,69825498406967),(1157,132503903371433),(1163,1085495067438309552),(1168,1040442026586611876),(1171,140200014905504),(1172,6912983113),(1175,876594),(1182,134152364990571),(1187,69826169856038),(1194,1071983718196240547),(1197,69826572542046),(1200,6308683801),(1201,557085),(1206,128657893859434),(1209,855787295844262058),(1216,69826169856094),(1219,6912811030),(1221,7382818889),(1231,103365905481791),(1238,15705358435),(1241,15906439365),(1247,100617260621977),(1251,8523276319),(1255,1040435979809603753),(1256,7382818854),(1257,8892402627797768020144),(1258,12684599404),(1260,1058450378654703779),(1270,8523571270),(1271,69825498406943),(1273,499930348655099951),(1274,9298212923639522451494),(1275,77077544409609045745655966),(1279,8670825501939333480621),(1280,132507057873052),(1281,1004406083547447455),(1292,8523571262),(1296,53880298102827),(1298,253),(1305,69825297080375),(1307,7248633924),(1310,126452226678852),(1311,1144042956669296708),(1314,8338932739496235008195),(1317,8892402629447102578844),(1321,1008928922883293336),(1326,1144028117624897718),(1330,12752183462),(1338,572015983460802601),(1343,69825297080351),(1346,1085496718383702214),(1347,69826169520175),(1355,7248355364),(1356,598036),(1358,102266125508775),(1361,1135033558256656420),(1362,4899520520),(1364,8523669583),(1371,8389091373),(1372,4685972937716472815641),(1380,508960090515644445),(1381,9372026984762365960366),(1387,68727060521005),(1392,7181492274),(1393,69826572542014),(1395,7584178249),(1397,69826572148783),(1402,13624737991),(1408,123707810349209),(1411,1085491219751608480),(1412,69826572410959),(1417,252231819058339862),(1429,138554371817629),(1431,7181131831),(1434,53332421304345),(1445,1135035757279797303),(1448,69826572460111),(1449,34156213048128250493419567),(1451,8523726939),(1459,884741),(1464,6577119251),(1474,1826967),(1480,69826169856062),(1483,13691756731),(1484,107212853936277),(1487,1085498367919587497),(1488,12550856861),(1505,1044962122311262411),(1506,69826572116015),(1509,16040583295),(1511,8523669551),(1517,1098978925667958932),(1522,1040455773703495846),(1529,1144052852139499542),(1536,8855509136350269907053),(1551,102265051635863),(1552,1080966173539803194),(1553,9297996782744386895935),(1560,8633923006041897058458),(1563,103366643826863),(1569,107212988154007),(1570,860289794953273506),(1571,140203505017057),(1582,1144046255204180077),(1585,103365100150937),(1589,1671357),(1590,1040432131183288470),(1593,846771299221258388),(1599,127006345191593),(1601,1148550411634589886),(1605,13825990839),(1611,1085497266528575663),(1614,8892371099299022782633),(1615,103366643867802),(1626,1085494515132055688),(1635,139653010145405),(1638,1135039063197188164),(1639,138554573168797),(1641,1135039063197188132),(1643,1144052858850607199),(1648,138554169589859),(1649,102265185853589),(1650,1144046262184001594),(1661,123157517148214),(1662,8634112146777865838632),(1665,131957099831356),(1668,9298212981914779746415),(1677,1008908579635978298),(1709,9371999958213577851006),(1722,138554170409066),(1723,123158725107784),(1726,138554573062256),(1730,1040435979809603759),(1738,873798943896707223),(1741,1085491219281576092),(1746,8389410893),(1751,132506252288153),(1752,11476992165),(1756,123707676033177),(1758,123709957996703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474100 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc6190873b02b9 0x168c06a85f5173d 0xec09e433b8ac2 0x133c5ab88c10116) (w 0x168c03880d48683 0xfe40a281fc80e3 0x256c571823f0836 0x20fc66681fb0206)) (q (w 0x17ca0feca250c42 0x1c7c4f981770832 0x8ac3134343813a 0x28945a5422b8686) (w 0x1c1c1b3810a8687 0x4ac07280fd13da 0x1f72085c2850116 0x28942e6412b944a))) (q (q (w 0xd2651285d0868b 0x21321a6ca251025 0x28944164357944a 0xd7e512883686b7) (w 0x1f1a1b0ca251089 0x28940d24367944a 0xdbe51287f0834b 0x1d6a1b9ca25107d)) (q (w 0x28945954375944a 0xdee5128bf286f3 0x33321c3ca251845 0x28941014389944a) (w 0xe565128d088407 0x335a1ceca251af9 0x28946ba439f944a 0x5fe512817e8753)))) (q (q (q (w 0x2a8a1d5ca2511d1 0x289466943af944a 0xece5128ce08763 0xb821daca2513e9) (w 0x28941b442e1944a 0x94e512825286d3 0x179a1dcca250889 0x289417b43bb944a)) (q (w 0xa3e512828e85ef 0x7ea057ca25015d 0x289404141fb944a 0xef65128cce8107) (w 0x53a0d5ca250355 0x2894077414f944a 0x616512818481df 0x8ca014ca250051))) (q (q (w 0xcb44b94233944a 0x260405f8946878b 0xa5c14c40bf9722 0x44411a825f04c6) (w 0xa446458358852f 0xd7c494834c8533 0x151447c43c7873e 0xf264128809104e)) (q (w 0x2540bb80e10c55 0xf2e26c8a7e81c3 0xbae17582a70015 0x3862ed8bc501c1) (w 0x2520d6c1ad0c95 0xf365a880fd096e 0x7421e8c9f316a5 0xc9400443d3897a))))) (q (q (q (q (w 0xf5622986f48013 0xc0c4ff43d784ca 0xf6619c89ce8607 0x3ae57583cb01d5) (w 0xf6e2d184fb01a9 0xf6a1eec057062e 0xf8613b81491b7a 0x1b641f1cbcf07a5)) (q (w 0x1fec39e88050a16 0x1a1c26082c687cb 0x32a163c31b1916 0xf8a1f3c4bd0796) (w 0xf8e28586d911d6 0x5ec51e84a907bd 0x21c010889f0dfe 0x192c6d284bd050a))) (q (q (w 0x142c47586d9079e 0x714005417b87ca 0x140c10f822502d2 0x1304418805709fa) (w 0x1a1411b85eb1066 0x43c0e880d10d0e 0x230455b84bd0796 0x20e425d84b3104a)) (q (w 0x5ee1f2817b0e9a 0x192c063850d02b9 0x1fa44e3827d0642 0x5ec1f1874d0ff6) (w 0x20e42b8880482bb 0x42a0aec17b02ba 0xe040f4820503c2 0x142c31782850116)))) (q (q (q (w 0xdd4085c64b079e 0xd7c28583570e0a 0x176c2db415d82ba 0x10941488c8a82f7) (w 0x1faa02dc05b02de 0x1a1442e810f0126 0x99404682428127 0x97c15e416f80f2)) (q (w 0x74636c8166838b 0x5740f0c4a90245 0x65449e87fc83d3 0x5f60be8000840b) (w 0x8c0d1834306dd 0x404597836e844b 0x5f40118373044a 0xd6c02a81228203))) (q (q (w 0x5743828101069a 0xdca02ac1e906be 0xdbc13e802315c2 0x574382805509d2) (w 0x61202ac1e906be 0x1c140ae8123019a 0xed2066c1e906b6 0x6b2080c1a105ee)) (q (w 0x9c026417d84fa 0x10d449341a18002 0xdba0d6c1710672 0x6840d6834d02fa) (w 0x1c141b083750246 0x57402a81e906be 0x10fc080417d819a 0x192a080c35f0266)))))) (q (q (q (q (q (w 0xdbc062827d0186 0x3341b3835f0202 0x5f40ae80550e0a 0x9e4028405583d2) (w 0xbb44024051850e 0x1ef448287b48187 0xdc0c540cd8f92 0x2a140f8804f0742)) (q (w 0x157c14382450a3a 0x96242802482bb 0x8e40c581090141 0x67c17c8025008e) (w 0x91406a84a90ce6 0x1440e1855f050e 0x18dc67d40a182ba 0x406180cd063e))) (q (q (w 0x632050c0550142 0x78405040c385c6 0x62c0f3824c8143 0x914028809b0542) (w 0x1620bec55f050e 0x5f4326804f066e 0x157c06a867305f2 0x28402a832302ba)) (q (w 0x1662548066809f 0x5f601a82951159 0xefa0c6c19302cd 0x9d402f800b081e) (w 0x10f44e9837904de 0xa4a0d0c55f0592 0x5f402381a10952 0x16406a867305f2)))) (q (q (q (w 0x154050804f0002 0x15425482ae809f 0xe7457583d280b3 0xbec1eb80a1863e) (w 0x354681820516ce 0x15414382dd009e 0xb7402c84a90002 0x16602a8001050e)) (q (w 0x67c01b815705fd 0x361408481c70016 0xabc645818b14ca 0x1642548157850e) (w 0xf343f341c380aa 0x2b5c57583cb0c6e 0x4a417688b5019a 0xc7c13f85b10ce6))) (q (q (w 0x67c0cc8106819b 0x12ec25e821a820f 0x1ffc61087e103d3 0x7c602783ad100a) (w 0x7140cc819d016d 0x4b205bcc6b0542 0x17628e80b700ba 0x1fb205bc04f0199)) (q (w 0xf2c0ba87c30c6e 0x2541e880e2825b 0x83c25e805304fa 0x1fcc2d884bb15ae) (w 0x13c40f8812d108e 0x22d40e183ad016e 0x20a205bc059009e 0xc7c25287f9026e))))) (q (q (q (q (w 0x25b4184888c81c7 0x70e681833f073a 0x82012c5670049 0x36c49783cf050a) (w 0xcbc3eb40219076 0x2b8c16b806281b7 0x4a406d85d912b6 0xa14497406385f6)) (q (w 0x18c3ef88410302 0xbec05084f10042 0x4a417c8025040a 0x22d41d680d51a06) (w 0x15402780b7050e 0x7c409685168143 0x13c45a80cd09e2 0x12a405b80590142))) (q (q (w 0x98c327827a80b3 0x9ac16e82a1053e 0x98c0c540a1850e 0xa7c5cc827b070a) (w 0x28438781e7033e 0x168c08e867305f2 0x1641de80550a3a 0x2c4c07e40b7809e)) (q (w 0x31413e80950192 0x1f243f9820f0976 0x7c417d812d108e 0x22d409480cd09e2) (w 0x13c05b80010ce6 0x13c1a280590b46 0x13e0f084a900b2 0xa1c0ab82af05b9)))) (q (q (q (w 0x2de13e833080b3 0x452062c5f50535 0x66467d833f033e 0x9dc02a8c631b72) (w 0x5c22340c9809e 0x3240208cb5153a 0x31ac0628a010b86 0x158413b816306da)) (q (w 0x1542fa851d06ba 0x2ae409e40c9809e 0x1f8c3e587b5064a 0xb6c34386830076) (w 0x13c1db80550a72 0x2bd4044855a8077 0x14742cc859b00b2 0x13c02a80c90bea))) (q (q (w 0xb1c09883548113 0x3ec387819f18e6 0x48c02d81f9198e 0x31ac2e18a010092) (w 0x55406b40cd8b82 0x2e4079835518e6 0x2dc17640d782d6 0x39c02a853919f6)) (q (w 0x644310803b0982 0x4ec0af403b809e 0x12ec34d803f12c2 0x1f7c3e487f305f6) (w 0x19cc01d8805102a 0x35c08f804f116a 0x28042e18c6b019a 0x12404485a30b82))))))) (q (q (q (q (q (q (w 0x15ec02780550192 0xc4c0a9403b8246 0xfe146825f038a 0x2261e581750fd9) (w 0x75411540c9822a 0x16c456b84bd0976 0x32442388150fe6 0x14e401f805d032a)) (q (w 0x13c45a851d0af6 0x48c01d805500b2 0x23dc078403f83a6 0x156c15085d505f2) (w 0x540dd8199074e 0x48c3278657033e 0x13c157851d007e 0x5601d805500b2))) (q (q (w 0x12ec25e869702bd 0x1f8417887cd138e 0x20143ff87f51842 0x1fb201fc04f116a) (w 0x9f4063405d816e 0xf2c0ba805c818f 0x14bc13e830a80bb 0x12ec2d884bd0193)) (q (w 0x211c3e787f315ae 0x22d400a803f00ba 0x15ec02a853900b2 0x56091803b009e) (w 0xa1c63f833700d5 0x12ec1bf820680d7 0x19cc09487f5019b 0x1f3c25d820681af)))) (q (q (q (w 0x41c03580d700ba 0x15429c81d30072 0x4a417c8b670af6 0x13c00a85a30ce6) (w 0x5a035c1230076 0x79c14f827b0b1a 0x14741438245033e 0x1fcc25d80c881b7)) (q (w 0xfc02e82fb0f9e 0x4a403580e901b6 0x168c5b3867305f2 0x15ec02a8539002a) (w 0x56091803b009e 0x5201dcc2101ad 0x16c45b340158952 0x1ae1c081d0807f))) (q (q (w 0x19cc09487fd0a1a 0x1f5a064c0d516ce 0xa1c40687c103ba 0x36e05b87ea81af) (w 0x24e043813f0125 0x3546bb826d0751 0x3c63e78a3e81cf 0x87c133826504b1)) (q (w 0x366a08ac28700ae 0x99c079821f0172 0xa441aa800b02aa 0x36e40b8826f04ea) (w 0x12ec4608092823b 0x39c08a80db0796 0x2d9c02a86210a72 0x35433982fb05fa))))) (q (q (q (q (w 0x13c00a80f10192 0x33412b40938952 0xc6c63f40cd81aa 0x33442e8685001e) (w 0x2f0c151400f83a6 0x9140cf800d05ba 0x1fc06b40cd850e 0x26c055818f115e)) (q (w 0x1fe14382010542 0x42413982670185 0x9140cf88af1b0a 0x2f0c123409b850e) (w 0x193404d8c8b00da 0x9140cf80cd00fe 0x2b9c02e406d850e 0x3a4010806300da))) (q (q (w 0xbe402a8539001e 0xbec06a8b670252 0x70c2788d030192 0x24c00a804f039a) (w 0x1dc4fb40158952 0x52010c3390266 0x1a1c1e0401583c2 0x22d4071404f8636)) (q (w 0x21c087828080bb 0xe7c12088d680c7 0xdd4155815d0766 0x1b61ad862106ae) (w 0x1b403bc03106dd 0x48454380fc80db 0xa0c46083cb024e 0x19c1b983b30c96)))) (q (q (q (w 0xd5c1ba806d09e2 0x1fe251835a80db 0xc8c1b982d90255 0x2862043c37502ba) (w 0x1fc0438093870e 0xd5c382805500da 0xc5446b406d802a 0xd6c1ab8375073e)) (q (w 0x2da04dc34d010f 0x45405bc36f165e 0x18841ab85390136 0x4ac01e814c8187) (w 0xd9c02080ad064e 0xb841a6862106ea 0x4ac16c8340807b 0xa1c01e8279193a))) (q (q (w 0x129c31083750a72 0xb844b183690946 0x14e403680c3016e 0x18841ab870500aa) (w 0xe7c343403d802a 0x49c1b2864a80db 0x2b61ba837b08ee 0xc6c34382a9073d)) (q (w 0xb14457818b038e 0x3f437e80ad017a 0x22fc1e583cf01ca 0xa1c57583ad0a72) (w 0x1541b0835703fa 0x2b600a803d0e0a 0xdd405680c706dd 0xf41b083570e0a)))))) (q (q (q (q (q (w 0x44c50c40ad802a 0x2de056801506ae 0xecc0fd8a2115c5 0x24a061c36106e6) (w 0x541ab80ad016e 0xb1c11d80188127 0xa94635864f04ba 0x2a640c780ab053e)) (q (w 0x1642d183bd152e 0xd5c0fe80ad850e 0xf41b08093069a 0x24205bc055002a) (w 0x2407e8375099e 0xd3457580b71612 0x1c1401e83610126 0x6ca004c01506ae))) (q (q (w 0x231c2ea80690dba 0xe1c13e885d0e76 0x154575800906de 0xd8404983570e0a) (w 0x53a004c015007a 0x239c010803d817a 0x2e1464140218246 0x82048c33911ce)) (q (w 0x86048828707b2 0xdbc13e80230655 0x1c1402a80090042 0x2cd41ad4023802a) (w 0x48c0008c4706ce 0x9f432583b306de 0x154004802106de 0x23c2048c0150e0a)))) (q (q (q (w 0x131c1c983d1021a 0xee459a84c31592 0xd84623835b0052 0x48c1a6864b0766) (w 0xdbc13e80230122 0x5438280550042 0x2ac1b440098012 0x1ef200ac17101e6)) (q (w 0x1ef2010c7d305a2 0x1f9a011c7e7059e 0xf9a014c7d3059a 0x20bc3fc8749156e) (w 0x32a02ac4b3104a 0xb3c3f04091956e 0xc341b540938f6e 0xd4a05bc05b055a))) (q (q (w 0x1f22063c6451796 0xa62064c7df05a2 0x31a065c27702e2 0x2da063c67305f2) (w 0x27544858c8b04ca 0x9dc1ee80cb020e 0x356a05bc4a900aa 0xd1c64b8a010d0e)) (q (w 0x117410f84c104ce 0xac18d831318d6 0x2dc02a80010cca 0xf8413383da8197) (w 0x168c06e80410292 0x26b429840cd84ee 0x96c0f581ed031e 0x5a452e834711a2))))) (q (q (q (q (w 0x19cc17c88ad1216 0x2dc13b80410292 0x35e02a80cb019a 0x22b452e825b014d) (w 0x31a053cc6b0d4e 0x33406b845f0ada 0x15400480cb08d6 0x2de25480b704ee)) (q (w 0x140c065c26505c9 0x33602b817109a2 0xf3c1688285012d 0x81467e86d90c96) (w 0x1a14065815b135a 0x12ec18d83351916 0x19cc09482f906a6 0xa1c00483dd062e))) (q (q (w 0x2ec639409791d6 0x2c130824302de 0x17c1138293069e 0x16c13782750196) (w 0x32404b80d7819a 0x2405b8055019a 0x2941ee80c6812f 0x32404b80d700ae)) (q (w 0x2dc02a8009019a 0x474221821e812f 0x61a052c26f0196 0xd64635831b08ba) (w 0x124063c0a51b72 0x1ecc210800102e2 0x2dc02a8009012e 0x25e6d8829e80ab)))) (q (q (q (w 0x235a02ac4a900a9 0xd6c264839f005e 0xaac1ab8375005f 0x36bc1af850b0002) (w 0x1541e380b78c42 0x36c3d680cc81b7 0xd7c05b834d06ae 0x154382818500aa)) (q (w 0xdd4310802e816f 0xd9c28582cf06ae 0x1541af8009016e 0xa141418002805f) (w 0xe325852f0b06 0x142c239839b0732 0x135c43a800281b7 0x794285800381b6))) (q (q (w 0x168c2ea829d06e6 0xbc18b80dd006a 0x9dc1ab870506ea 0x4ac167836f050e) (w 0x2405b836705a2 0x15ca06dc05506be 0x130410f40dd853a 0x15c1a6835f1252)) (q (w 0xb3c1b780db005e 0x2402a80b706ce 0x4ac1688366805f 0x2de14380ce80ab) (w 0xfdc10281830379 0xddc4d9838b00b2 0xe94209828704e2 0x22bc0e38d95033e)))))))) (q (q (q (q (q (q (q (w 0xb7413c831b14ca 0x9c410640cf850e 0x8d206dc0b519c6 0x3dc6ca8c1f04e2) (w 0xa1c4df82dd01b6 0x83206dc4c101f6 0x26fc06d830f011a 0x7e407d828705ba)) (q (w 0x23605b80510092 0x24f41878a4b0751 0x1a1c046864f033e 0x3ec45a84a9019e) (w 0xb740fc80490bfe 0x2dc143805104f2 0x12cc010408d805e 0x2dc004808d019f))) (q (q (w 0x14404d408d805e 0x24046870500aa 0x23618f802f016e 0x5204dc3110d0d) (w 0xecc34d40db8aae 0x193c522811b015e 0xafc5ed8d95084a 0x87c1718be512aa)) (q (w 0x15c00a846f0156 0x1ec05b804904f2 0x33414382dd0bfe 0x144170834d0012) (w 0xbc04680cd0952 0xe0c1d08764802b 0xcdc0c58425006e 0x1e60ae81a100f2)))) (q (q (q (w 0x15403c84a90229 0x2dc00a870f008e 0x560178009011a 0x28da046c1bb028d) (w 0xd9a071c8410f9e 0xdba072c36f059e 0x392073c12b059a 0x2400a80230966)) (q (w 0x1b2079c0150002 0x88a036c357070e 0x5ac2a380f5049e 0x15840628a010172) (w 0xd8c02f40c584ee 0x297410886c302d6 0x9dc320846100f6 0x286428b405f98d6))) (q (q (w 0xc6c0ac81510486 0x6fc1aa8347002e 0x2d403a80ed0a3e 0xd241b5819d03e6) (w 0x1584635805f06f2 0x3cc0fc80c5011a 0x1aba00bc02f002a 0x5c01782770ac2)) (q (w 0x1dc417c81bc802f 0x175416486850636 0x31406a80e3002e 0x3cc036827703f2) (w 0x1f8a00bc015005e 0x12cc011405f859e 0x2400a806d002e 0xb240ac821e802f))))) (q (q (q (q (w 0xac635845d0d5e 0x9dc2b080270cca 0xcec4ea817c8047 0x5a40c88b0680eb) (w 0x52432282c9014e 0x8c07280750082 0x242b08277002e 0x33ea00bc015005e)) (q (w 0xa421080e7120a 0x5400482490053 0x12a4063402f802e 0x5c4024842101ce) (w 0x5c3d98001005e 0x8ca00ac0150012 0xc7c0bf84c50966 0x1a2017c015002f))) (q (q (w 0x346c1258aeb0796 0x36416986ed0d0e 0xc6c15581d30012 0xc7c039841318fe) (w 0x8f2034c015005e 0x28640cf8ae3058e 0x1a4343870f0496 0x31fc636831b017a)) (q (w 0xbc00a831f050e 0x231c158824a805f 0x33ec45a83211466 0x54036831f067e) (w 0x414423402f805e 0x20ca034c839102a 0x23041e580d10122 0xf3c00f406d91d6)))) (q (q (q (w 0x230c28584bb0db2 0x12f40368839108e 0x1d6285810a803f 0x23ac00f835f06ae) (w 0x7e0e9801519ca 0x19ca048c2531029 0xdfc2d880a7840e 0x2205ac8330976)) (q (w 0x2a9440740938126 0x17542ad838d01d6 0x2b5c04a40c58d0a 0x31442384bd0976) (w 0x31e00a88b50076 0x31c38280c506ad 0x1bac37686ab005a 0x9c13c82d30dd2))) (q (q (w 0x74c00a800901b2 0x31fc18d81c10556 0x31600f80730826 0xd2c2ac8acb0a05) (w 0x942b383a308a6 0x94403981c105d2 0x77a012cc7f050e 0x12ec1e784bd071e)) (q (w 0x31e45a880f156e 0xa9c68184bd001d 0x2f403980c7026e 0x28c45a81d30076) (w 0x31b4621808f0382 0x6e463f8337050e 0x7c00a802f004a 0x98c0ff400f818a)))))) (q (q (q (q (q (w 0x311400780f10952 0x1b840398c7f0372 0xbc01281c10082 0x3e00a801f018a) (w 0xd341c48a190159 0x94007835705c2 0xbc00a8c7f0636 0x12f40b6400f803e)) (q (w 0x203c1bf84bb156e 0x1bb415b82d2803f 0x12ec25e809d012a 0x22d400f8ad715d6) (w 0x16c425d80a6803f 0x7c3e78847097a 0x9600a80090076 0x1b04354802d0569))) (q (q (w 0x21745e2823101f2 0x1a1c46084cf09b2 0xdbc1c38361069a 0x9c012870506ae) (w 0x13c40e9801501b2 0xca012c00f005e 0x12ec103837f00be 0x3942d88673097a)) (q (w 0x1784021402d891e 0x254313862d0e16 0xbec5b38aeb02ee 0xeb433984bd0976) (w 0x24c247802d0b62 0x3c012846b01ca 0x240e9802f09e2 0xb44042400f802a)))) (q (q (q (w 0x282012c0550f7e 0x1824600867305f2 0xc7c02e81c304c6 0xa1c00b82dd001a) (w 0x5419f800f0052 0x2bac022400d8012 0xd841cf808713de 0xb74209800d06b6)) (q (w 0xaac14380170a72 0x3c00480d90052 0x3600a833f063e 0x2400680cf00a9) (w 0x12f4036400d801e 0xa403a835e8053 0x227c029862c8053 0x142c3ab85b103ae))) (q (q (w 0x211c25e81051186 0xa41ab88390fbe 0x540048ce5116a 0xa600684f1001e) (w 0x22c03180ad1075 0x203c25e84bb156e 0xb600a88b50ffe 0xa1c0ca822f0409)) (q (w 0x67c01681b7005f 0x104c1eb80e9048a 0x22d4014828705ba 0x12a40068015001e) (w 0xef40b782a8805b 0x2ca019c05904c6 0xf2c01984cf0136 0x1c141b080c315d6))))) (q (q (q (q (w 0x36400a802d06ea 0xb74209800d0a72 0x3c2016c029050e 0x12a4065803307aa) (w 0xb7403d802d06ae 0xa40068015050e 0xb3439c80888053 0x10840738001003e)) (q (w 0x2406c80290492 0x342788015001e 0x1f0c16887d8803f 0x22d420981b68053) (w 0x4240658272805b 0xb4645818b1b0a 0x1c3c0cf802f0052 0x1ecc01282870952))) (q (q (w 0x3400f80c900aa 0x3600780150012 0x48c0d684a9029d 0x3e00688e7017a) (w 0x53a00ac1e10019 0x239c05e81230202 0x68c14383d9002a 0xcaa007c00d001e)) (q (w 0x1fc3b7835f188e 0x54382836f04fa 0x3e007800d0246 0x39c473804d0079) (w 0x340918009002a 0x12940104015801e 0x5400680550246 0xd4a00fc009001e)))) (q (q (q (w 0x10fc21a80af13aa 0x1ecc19c8055003e 0x340078009002a 0x44425983c88013) (w 0x50c1e384a9193e 0x9c180802b0e9e 0x130414b400d8012 0x331c18d819f0d0e)) (q (w 0xc04088885f03de 0x216c103400f8012 0x35425984bd0976 0x12a40074015837a) (w 0x560e98015001f 0x9dc180833306a5 0x7c00a8076803f 0xc04013802b001a))) (q (q (w 0x4a40e8400d8012 0x3544d686730702 0x56475800905aa 0x2804161872b0581) (w 0x14400a830313b2 0xa24000832d1742 0x7e004800d0602 0x143436c837d02cd)) (q (w 0x2d9c6bb812912da 0x3c010c0d5037a 0x292012c00905aa 0x1240128db90952) (w 0x3400d8301003e 0x17bc0e4401f8012 0x11d434186870282 0x66c1cf835f1552))))))) (q (q (q (q (q (q (w 0xb5400082ab00a2 0x96004801b06ae 0x4440188c9f06dd 0xa7a014c0090602) (w 0xdcc041818f060e 0x2418081ab0052 0x36c052402d869a 0x94024802d1b72)) (q (w 0x3400d801f06ae 0x85a006c0090602 0x5a00dc3010072 0x12a400d401f801a) (w 0x2416a8021003e 0x38200fc00d004e 0xeac04f808102f6 0xe5c4c380bd1176))) (q (q (w 0x12f404584bb016a 0x24447580691182 0x13c40e980d90036 0x9c0068009003e) (w 0x59c10e83c2803f 0x340c5b384bd0976 0x2416a801f01aa 0x784254800d004e)) (q (w 0xd7c147898a803f 0x6e013834d0036 0x16d4012cbc50571 0x63c1d78a970652) (w 0xda44b180ab053e 0xd5c1c4801b094e 0xd841ba830105aa 0x7c1a682e1001a)))) (q (q (q (w 0x1fa00dc009004e 0x6c09183331602 0x6e0048301003e 0xcb41a980610789) (w 0x12cc0bf401f8602 0x59c0c987d2805b 0x2d9c2598a970252 0xb410b85a30ce6)) (q (w 0x12a400482d50976 0x7c00080211aee 0x3400d800905aa 0x203c2d881e88043) (w 0x13c440a87410fc6 0x2dc41c88134805b 0x6a428588a511be 0x63454b402f86fe))) (q (q (w 0x20cc10b85a30ce6 0xb543ec87ed005e 0x81a017c4bb0012 0x19cc54b8039831a) (w 0x2416a802f0b62 0xf0a017c4bb06fe 0xbc06a8d030072 0xdfc00482d5097a)) (q (w 0xfc3aa402f8976 0xe4017802c8073 0x24010819b0002 0x86254800d0036) (w 0xd4405c81650021 0x8646d88061053e 0xc0409188b10666 0x8400f80768023))))) (q (q (q (q (w 0x24006801b0022 0x11040ec82e6803f 0x258c0b9402d8b66 0x1a5c2788375005a) (w 0x4170834d06c2 0x84095801f0336 0x24006801b0022 0x258c34b8024805b)) (q (w 0xdbc1a682e1094e 0xb400f819b0002 0xdd4095836106ae 0x3400d80110042) (w 0x170415d40018012 0x82c0f78525172e 0x9740fb400d8222 0x460cf801905d6))) (q (q (w 0x2416a8b6700d5 0x664b6850d0252 0xa24088800d0021 0x217c260804e8023) (w 0x41c0888297193e 0x6e00480010602 0x41c00d82eb002d 0x2405480010952)) (q (w 0x26200dc1e1002a 0x1f7c41c87c90352 0x32c18d868719f6 0xa5c64f885f0982) (w 0x400d83010152 0x24006819f0222 0x1754447400d8952 0x7bc18d82690d0a)))) (q (q (q (w 0xc04175819f13b2 0x3400b80090152 0x12ec0b38672802f 0x1f7c41c8c5d0eae) (w 0x23ac00482d5002e 0x12a4006801b097a 0x42006c1e1002a 0x3e004800f0952)) (q (w 0x154c1d288d10431 0xb2428f878b0296 0x84c61881170232 0x23425484bb02ce) (w 0x2418082d50ac2 0x354339812916ce 0x643394015801a 0xf0a00bc00f01aa))) (q (q (w 0x12ec0b3821d0342 0x2416a80170526 0x354339812916ce 0x3c00a8047001a) (w 0x267a007c4a90002 0xdc452986870f02 0xbd41de84c11406 0x414480a9042e)) (q (w 0xc1200ac51d0012 0x12cc17a82eb0982 0x5e00480010152 0x1bc41d821b0fd5) (w 0x4a406a8039152e 0x340c10e84bb0966 0xc0400082f28033 0x7fc00e401b8012)))))) (q (q (q (q (q (w 0x82c0f789d904d2 0x5c00fc301033e 0x12a4004800d0036 0xf1405d8096801b) (w 0x5e0008009193e 0x87403780191081 0x2416a84bb02ce 0x340c00d81290072)) (q (w 0x1aba006c00f001a 0x30dc18e836b0bfe 0x4bc13b837905be 0xc0400082890ac2) (w 0x784006400f8012 0x6619e836e801b 0x341ad84a30051 0x5c196890a8037))) (q (q (w 0x64010c0090602 0x41b3801b0022 0x6e004800d06ae 0x236c5e781390391) (w 0xeec29f8145083e 0xb541b08233051e 0xd7c28583570012 0x4e405f4025801a)) (q (w 0xb5431789d11722 0x3428583570012 0x6c1b98357072a 0x96006835f004a) (w 0x7c00a80310651 0xd5c16a835b0946 0x6c00480250602 0x7c1754015801a)))) (q (q (q (w 0x1d3c00b401b8152 0x6400bc0090602 0x41b380150036 0x94004800d06ae) (w 0x9400b8076802b 0x2c406f4019801a 0xd9c1ba8173024a 0x4ac2d5804b0002)) (q (w 0x5c007836f01ca 0x13c400683730002 0x419e8366801f 0x841b74017801a) (w 0xd5c00c800f002e 0x3e0068015004a 0x8fc10a81790369 0x7ec081895b15c6))) (q (q (w 0x3c1b083b10712 0x2416a801506e6 0xd6a007c00d06ae 0xdbc0918b3500fa) (w 0xd9c004800f0286 0x3ba000c001001a 0xccc1b980a901a6 0xbbc0fa81cb0012)) (q (w 0x2414483010666 0x41b0800f06be 0x1c0774001801a 0x694000c00f0002) (w 0x3625981ce8013 0x35a007c0090002 0x16c14980dd04ee 0xa00ac0cd00ae))))) (q (q (q (q (w 0x540d88221000a 0x3c0b0850b01fe 0xe45a80010182 0xc0b0850b03c5) (w 0xa2400940038002 0x91a009c0110602 0x262c0cb856d122e 0x30dc083801d0196)) (q (w 0x58413b802b1216 0x4400283010512 0x29d40ed40058002 0x6c400981af000a) (w 0x3fc00780030022 0x24254800102c2 0x1625980088007 0xa009c2b30245))) (q (q (w 0x452001c00903c2 0x2dc387804700f2 0x56001800f019a 0x87c13380dd0631) (w 0xc4c635806508ba 0x1240528db90602 0x5400180231b5e 0xb2200bc001001e)) (q (w 0x5c01a80198526 0x68200ec00f0006 0x19c00e80470526 0x7600b800f0006) (w 0x9dc0a480190c89 0x30200cc0030ac2 0x40d782cb0c6e 0x1c413681b0803f)))) (q (q (q (w 0x640ed801f0022 0x62400e81970082 0xc00a800f002e 0x4004812301fe) (w 0x69a001c0090952 0x80a008c0030002 0x240f080030002 0x442d88008802b)) (q (w 0x22d44e380d0802f 0x442f080110012 0x6c006401990ba 0x6600c81ae801b) (w 0x67c11a825f006d 0x1c3c08480cb0016 0x322c16e818b1b0a 0x54143800f0066))) (q (q (w 0x30407f80190006 0x3400484a90002 0x12a400a80010012 0x24009800b8012) (w 0x540058c470002 0x2c00081b08017 0x22d411680fe801b 0x3e00080110012)) (q (w 0x248414f80cb0619 0x5401381070602 0xe8412a85548027 0xa2c08c851f0412) (w 0x9c08380130332 0xc00583010512 0x2b9c0cb4013802a 0x30400281cf0026))))))))) (q (q (w 0x40068011001e 0x340c25e8166800b 0x2c0018009116a 0x76c25d85310326) (w 0x5c0078229000a 0x12a400580010012 0x1609180038012 0x542528007039d)) (w 0x400480050006 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h42 h43 h44 h46 h50 h52 h58 h59 h61 h64 h90 h92 h96 h107 h114 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2474100 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4087,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1037,(R u46 (R u6 Z1923 6) 46),Z2839⟩,⟨(R u7 (R u6 Z317 6) 7),(R u57 Z1232 57),Z2269,Z3231⟩,⟨Z590,(R u96 (R u90 Z1508 90) 96),(R (R Z2484 u110 110) u128 128),Z3663⟩,⟨(R u1 Z808 1),(R u50 (R u42 Z1710 42) 50),Z2713,Z3972⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4138,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1086 70),(R u7 Z1977 7),Z2859⟩,⟨(R u65 Z405 65),(R (R u90 Z1317 90) u92 92),(R Z2328 u125 125),Z3321⟩,⟨(R u6 Z641 6),Z1547,(R u121 Z2529 121),Z3825⟩,⟨Z898,Z1775,(R Z2752 u125 125),Z4000⟩⟩,⟨⟨⟨Z162,Z4161,Z162,Z162⟩,(R u7 Z1127 7),Z2023,Z2908⟩,⟨Z480,(R (R Z1370 u92 92) u123 123),Z2382,Z3388⟩,⟨(R u7 Z703 7),Z1576,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3915⟩,⟨Z933,Z1837,Z2782,Z4027⟩⟩,⟨⟨(R u7 Z285 7),Z1170,Z2059,Z3052⟩,⟨(R (R Z551 u44 44) u140 140),(R (R Z1452 u61 61) u157 157),Z2412,Z3517⟩,⟨(R u96 Z768 96),(R u1 Z1650 1),Z2680,Z3938⟩,⟨(R (R Z977 u52 52) u148 148),Z1879,Z2814,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4105,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1045,(R u70 Z1941 70),Z2844⟩,⟨(R u71 (R u70 Z343 70) 71),(R u121 (R u90 Z1249 90) 121),(R (R Z2273 u106 106) u107 107),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z602 u5 5),(R u90 Z1512 90),Z2488,Z3689⟩,⟨(R u65 Z830 65),(R (R Z1744 u106 106) u114 114),(R (R Z2725 u61 61) u181 181),Z3977⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4143,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1095 70),(R u71 Z1993 71),(R (R Z2883 u64 64) u184 184)⟩,⟨Z417,(R (R u90 Z1321 90) u92 92),(R u46 (R u42 Z2335 42) 46),Z3353⟩,⟨(R u46 (R u6 Z653 6) 46),Z1553,(R u50 Z2548 50),Z3896⟩,⟨Z907,(R Z1796 u107 107),(R u50 Z2758 50),Z4009⟩⟩,⟨⟨⟨Z189,Z4165,Z189,Z189⟩,(R u71 Z1139 71),Z2034,(R u57 Z2927 57)⟩,⟨(R u43 Z493 43),(R Z1374 u123 123),Z2390,Z3417⟩,⟨(R u71 Z717 71),(R u96 Z1615 96),Z2626,Z3923⟩,⟨Z942,Z1844,Z2793,Z4031⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u96 Z1191 96),(R u121 Z2107 121),(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨Z557,Z1457,Z2424,Z3581⟩,⟨(R u96 Z775 96),(R u65 Z1670 65),Z2690,Z3946⟩,⟨Z990,Z1886,Z2820,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4110,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1056 u69 69),(R Z1952 u110 110),Z2849⟩,⟨(R u1 Z370 1),(R u121 Z1257 121),(R (R (R Z2302 u41 41) u61 61) u173 173),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z616,(R u96 (R u90 Z1518 90) 96),(R u57 (R u50 Z2497 50) 57),Z3749⟩,⟨(R u50 Z849 50),Z1749,Z2732,Z3981⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4153,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1102 70),(R u71 Z2000 71),Z2891⟩,⟨(R u42 Z434 42),Z1336,(R u46 (R u42 Z2340 42) 46),Z3375⟩,⟨(R u70 Z670 70),(R u96 Z1563 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3902⟩,⟨Z919,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u50 Z2764 50),Z4014⟩⟩,⟨⟨(R u6 Z257 6),(R u71 Z1148 71),Z2040,(R u121 Z2934 121)⟩,⟨Z506,Z1395,(R u43 Z2395 43),Z3470⟩,⟨(R u71 Z726 71),(R u96 (R Z1634 u92 92) 96),(R Z2641 u123 123),Z3929⟩,⟨Z950,Z1849,(R Z2804 u114 114),Z4039⟩⟩,⟨⟨(R u71 Z308 71),(R u96 Z1200 96),(R u43 Z2188 43),(R u46 Z3178 46)⟩,⟨Z568,(R Z1477 u125 125),Z2435,Z3602⟩,⟨(R u96 Z784 96),(R u65 Z1681 65),(R Z2694 u114 114),Z3956⟩,⟨(R Z1002 u92 92),Z1895,Z2829,Z4075⟩⟩⟩,⟨⟨⟨⟨Z35,Z4134,Z35,Z35⟩,(R u6 Z1069 6),(R u7 Z1968 7),Z2855⟩,⟨(R (R Z391 u41 41) u137 137),(R u90 Z1303 90),(R (R Z2323 u110 110) u125 125),Z3317⟩,⟨Z625,(R u96 Z1523 96),(R u57 Z2505 57),Z3817⟩,⟨(R u90 Z873 90),(R u43 Z1760 43),(R Z2747 u125 125),Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4157,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1116 7),Z2005,Z2898⟩,⟨(R u90 Z459 90),(R (R Z1346 u59 59) u155 155),(R u46 Z2345 46),Z3382⟩,⟨(R u7 Z694 7),(R u96 Z1567 96),Z2594,Z3909⟩,⟨Z926,Z1831,(R u50 Z2770 50),Z4020⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1155 71),Z2048,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨Z527,Z1439,(R u43 Z2401 43),Z3495⟩,⟨(R u71 Z732 71),(R (R u96 (R Z1638 u92 92) 96) u128 128),(R Z2645 u123 123),Z3934⟩,⟨Z963,Z1866,Z2808,Z4044⟩⟩,⟨⟨(R u71 Z312 71),Z1212,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R (R (R Z3207 u110 110) u125 125) u128 128)⟩,⟨(R Z578 u92 92),Z1481,Z2470,Z3642⟩,⟨(R u1 Z798 1),Z1693,(R Z2699 u114 114),Z3968⟩,⟨(R Z1027 u5 5),(R u6 Z1912 6),Z2835,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4088,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1039,(R u46 (R u6 Z1925 6) 46),Z2840⟩,⟨(R u7 (R u6 Z318 6) 7),(R u57 Z1234 57),(R (R Z2270 u106 106) u107 107),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z592,(R u96 Z1509 96),(R (R Z2485 u110 110) u128 128),Z3665⟩,⟨(R u65 Z821 65),Z1720,(R (R Z2721 u61 61) u181 181),Z3974⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4139,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),(R u7 Z1978 7),Z2862⟩,⟨(R u65 Z409 65),(R (R u90 Z1318 90) u92 92),(R u46 (R u42 Z2330 42) 46),Z3328⟩,⟨(R u6 Z644 6),Z1549,(R u121 Z2531 121),Z3854⟩,⟨Z902,Z1778,Z2753,Z4003⟩⟩,⟨⟨⟨Z163,Z4162,Z163,Z163⟩,(R u7 Z1129 7),Z2025,(R Z2909 u128 128)⟩,⟨(R u43 Z481 43),(R (R Z1371 u92 92) u123 123),(R u43 Z2383 43),Z3390⟩,⟨(R u7 Z704 7),Z1578,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3916⟩,⟨Z935,Z1839,Z2783,Z4028⟩⟩,⟨⟨(R u7 Z286 7),Z1176,Z2060,Z3092⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1453 u61 61) u157 157),Z2416,Z3524⟩,⟨Z769,(R u1 Z1653 1),Z2681,Z3941⟩,⟨Z978,Z1880,Z2815,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,(R u70 Z1944 70),Z2845⟩,⟨(R u71 (R u70 Z344 70) 71),(R u121 (R u90 Z1251 90) 121),Z2276,Z3257⟩,⟨Z609,(R u90 Z1513 90),(R u57 (R u50 Z2490 50) 57),Z3690⟩,⟨(R u65 Z832 65),(R (R Z1745 u106 106) u114 114),(R (R Z2726 u61 61) u181 181),Z3978⟩⟩,⟨⟨⟨Z88,Z4144,Z88,Z88⟩,(R u70 Z1097 70),(R u71 Z1994 71),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z421,Z1322,(R u46 (R u42 Z2336 42) 46),Z3357⟩,⟨(R u70 Z661 70),(R Z1555 u32 32),(R u50 Z2551 50),Z3897⟩,⟨Z911,(R Z1798 u107 107),(R u50 Z2759 50),Z4011⟩⟩,⟨⟨⟨Z190,Z4166,Z190,Z190⟩,(R u71 Z1142 71),Z2035,(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z495,Z1383,Z2392,Z3427⟩,⟨(R u71 Z720 71),(R u96 Z1616 96),Z2627,Z3924⟩,⟨Z945,Z1846,Z2794,Z4033⟩⟩,⟨⟨(R u71 Z301 71),(R u96 Z1194 96),(R u121 Z2109 121),(R (R Z3102 u92 92) u123 123)⟩,⟨Z560,Z1466,(R Z2430 u107 107),Z3582⟩,⟨(R u96 Z777 96),(R u65 Z1673 65),Z2691,Z3950⟩,⟨(R Z998 u92 92),Z1889,Z2821,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4111,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,Z1958,Z2850⟩,⟨(R u1 Z376 1),(R u121 Z1258 121),Z2313,(R (R Z3261 u125 125) u128 128)⟩,⟨Z618,(R u96 (R u90 Z1519 90) 96),(R u57 Z2499 57),Z3750⟩,⟨(R u50 Z858 50),(R u43 Z1751 43),Z2736,Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4154,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1103 70),(R u71 Z2002 71),Z2892⟩,⟨(R Z442 u26 26),Z1339,(R u46 (R u42 Z2341 42) 46),Z3376⟩,⟨(R u70 Z676 70),(R u96 Z1564 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3904⟩,⟨Z921,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u50 Z2765 50),Z4015⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u71 Z1150 71),Z2042,(R u121 Z2942 121)⟩,⟨Z512,(R (R Z1396 u26 26) u32 32),Z2396,Z3471⟩,⟨(R u71 Z727 71),(R (R u96 (R Z1635 u92 92) 96) u128 128),(R Z2642 u123 123),Z3930⟩,⟨Z951,Z1850,(R Z2805 u114 114),Z4040⟩⟩,⟨⟨(R u71 Z309 71),Z1202,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z574 u92 92),(R Z1478 u125 125),(R u46 Z2437 46),Z3610⟩,⟨Z787,(R u65 Z1682 65),(R Z2695 u114 114),Z3962⟩,⟨(R Z1003 u92 92),(R Z1900 u69 69),Z2832,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4135,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1071 6),(R u7 Z1973 7),Z2856⟩,⟨(R u65 Z396 65),(R u90 Z1312 90),(R (R Z2325 u110 110) u125 125),Z3318⟩,⟨(R Z627 u69 69),Z1534,(R u57 Z2506 57),Z3818⟩,⟨(R u90 Z876 90),(R u43 Z1763 43),(R Z2748 u125 125),Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4158,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1118 7),Z2011,Z2904⟩,⟨(R Z469 u106 106),(R (R Z1347 u59 59) u155 155),(R u46 (R u42 Z2346 42) 46),Z3384⟩,⟨(R u7 Z695 7),(R u96 Z1569 96),Z2610,Z3910⟩,⟨Z928,Z1832,(R u50 Z2771 50),Z4023⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1156 71),Z2049,(R u121 Z2973 121)⟩,⟨Z528,Z1440,Z2406,Z3501⟩,⟨Z739,(R (R u96 (R Z1639 u92 92) 96) u128 128),(R Z2646 u123 123),Z3935⟩,⟨(R (R Z973 u52 52) u148 148),Z1869,Z2811,Z4045⟩⟩,⟨⟨(R u71 Z313 71),Z1216,Z2266,(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨(R Z579 u92 92),Z1490,Z2479,Z3645⟩,⟨(R u1 Z800 1),(R u50 (R u42 Z1701 42) 50),Z2700,Z3969⟩,⟨Z1032,(R u46 (R u6 Z1914 6) 46),Z2836,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4089,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1041,(R u70 Z1935 70),Z2841⟩,⟨(R u7 (R u6 Z319 6) 7),(R u57 Z1235 57),(R (R Z2271 u106 106) u107 107),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z596,(R u96 Z1510 96),(R Z2486 u128 128),Z3668⟩,⟨(R u65 Z824 65),(R Z1742 u114 114),(R (R Z2722 u61 61) u181 181),Z3975⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4141,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),(R u71 Z1988 71),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z411 65),(R (R u90 Z1319 90) u92 92),(R u46 Z2332 46),Z3351⟩,⟨(R u46 (R u6 Z648 6) 46),Z1550,(R u121 Z2532 121),Z3866⟩,⟨Z903,Z1784,(R u50 Z2754 50),Z4005⟩⟩,⟨⟨⟨Z187,Z4163,Z187,Z187⟩,(R u7 Z1130 7),Z2028,(R Z2910 u128 128)⟩,⟨(R u43 Z484 43),(R (R Z1372 u92 92) u123 123),(R u43 Z2388 43),Z3412⟩,⟨(R u7 Z706 7),Z1579,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3921⟩,⟨Z937,Z1841,Z2787,Z4029⟩⟩,⟨⟨(R u7 Z287 7),(R Z1184 u32 32),Z2061,(R (R Z3099 u123 123) u128 128)⟩,⟨(R (R Z553 u44 44) u140 140),(R (R Z1454 u61 61) u157 157),Z2418,Z3545⟩,⟨(R u96 Z771 96),(R u1 Z1656 1),Z2682,Z3944⟩,⟨Z981,Z1881,Z2817,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4108,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1051 u69 69),(R u70 Z1947 70),Z2846⟩,⟨(R u71 (R u70 Z345 70) 71),(R u121 (R u90 Z1252 90) 121),(R u46 Z2278 46),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z610,Z1516,(R u57 (R u50 Z2493 50) 57),Z3696⟩,⟨Z840,Z1746,Z2729,Z3979⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4145,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1099 70),(R u71 Z1997 71),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u42 Z425 42),Z1333,(R u46 Z2337 46),Z3372⟩,⟨(R u70 Z664 70),(R u96 Z1561 96),(R u50 Z2560 50),Z3898⟩,⟨Z913,Z1799,(R u50 Z2760 50),Z4012⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4167,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1144 71),Z2038,(R u121 Z2932 121)⟩,⟨Z501,Z1384,(R u43 Z2393 43),Z3446⟩,⟨(R u71 Z721 71),(R u96 Z1621 96),Z2632,Z3927⟩,⟨Z947,Z1847,(R Z2800 u114 114),Z4034⟩⟩,⟨⟨(R u71 Z302 71),Z1196,(R u46 (R u42 Z2135 42) 46),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨Z564,Z1468,(R Z2433 u107 107),Z3586⟩,⟨Z778,(R u65 Z1676 65),Z2692,Z3951⟩,⟨(R Z999 u92 92),Z1890,Z2823,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4112,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),(R u7 Z1965 7),Z2853⟩,⟨(R u1 Z379 1),(R u121 Z1260 121),Z2315,(R (R Z3262 u123 123) u128 128)⟩,⟨Z619,(R u96 (R u90 Z1520 90) 96),(R u57 Z2502 57),Z3756⟩,⟨(R Z866 u26 26),Z1752,Z2738,Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4155,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1105,(R u71 Z2003 71),Z2895⟩,⟨(R u90 Z450 90),(R (R Z1344 u59 59) u155 155),(R u46 (R u42 Z2342 42) 46),Z3378⟩,⟨(R Z682 u110 110),(R u96 Z1565 96),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3905⟩,⟨Z924,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u50 Z2766 50),Z4017⟩⟩,⟨⟨(R u70 Z274 70),(R u71 Z1152 71),Z2043,(R u121 Z2943 121)⟩,⟨(R Z522 u107 107),Z1428,Z2398,Z3472⟩,⟨(R u71 Z729 71),(R (R u96 (R Z1636 u92 92) 96) u128 128),Z2643,Z3931⟩,⟨Z953,Z1851,Z2806,Z4042⟩⟩,⟨⟨(R u71 Z310 71),(R u96 Z1204 96),(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),(R (R (R Z3205 u110 110) u125 125) u128 128)⟩,⟨(R Z576 u92 92),(R Z1479 u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3611⟩,⟨Z792,(R u65 Z1684 65),(R Z2696 u114 114),Z3964⟩,⟨Z1004,(R Z1901 u69 69),Z2833,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4136,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1074 6),(R u7 Z1974 7),Z2857⟩,⟨(R u65 Z399 65),(R u90 Z1315 90),(R (R Z2326 u110 110) u125 125),Z3319⟩,⟨(R Z628 u69 69),Z1545,(R u121 Z2525 121),Z3823⟩,⟨(R u90 Z882 90),Z1769,(R Z2750 u125 125),Z3998⟩⟩,⟨⟨⟨Z141,Z4159,Z141,Z141⟩,(R u7 Z1120 7),Z2016,(R Z2906 u128 128)⟩,⟨Z474,(R (R Z1348 u59 59) u155 155),(R u46 (R u42 Z2348 42) 46),Z3385⟩,⟨(R u7 Z697 7),(R u96 Z1570 96),Z2613,Z3911⟩,⟨Z929,Z1833,Z2777,Z4024⟩⟩,⟨⟨(R u70 Z279 70),Z1158,Z2051,(R u121 (R u90 Z2976 90) 121)⟩,⟨Z532,(R (R Z1450 u61 61) u157 157),Z2410,Z3505⟩,⟨(R Z760 u32 32),(R u1 Z1644 1),Z2678,Z3936⟩,⟨(R (R Z975 u52 52) u148 148),(R Z1874 u5 5),Z2812,Z4046⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z1229 57),Z2267,(R (R Z3209 u110 110) u125 125)⟩,⟨Z580,Z1491,(R (R Z2482 u110 110) u128 128),Z3651⟩,⟨(R u1 Z804 1),(R u50 Z1705 50),Z2703,Z3970⟩,⟨Z1034,(R u6 Z1918 6),Z2837,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4104,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1043,(R u70 Z1938 70),Z2843⟩,⟨(R u71 (R u70 Z342 70) 71),(R u121 (R u90 Z1246 90) 121),(R (R Z2272 u106 106) u107 107),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z599,(R u96 Z1511 96),(R (R Z2487 u110 110) u128 128),Z3670⟩,⟨(R u65 Z828 65),(R (R Z1743 u106 106) u114 114),(R (R Z2724 u61 61) u181 181),Z3976⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4142,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),(R u71 Z1991 71),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z412 65),(R u90 Z1320 90),(R u46 (R u42 Z2334 42) 46),Z3352⟩,⟨(R u46 (R u6 Z651 6) 46),Z1552,(R Z2537 u114 114),Z3868⟩,⟨Z905,(R Z1794 u107 107),Z2755,Z4007⟩⟩,⟨⟨⟨Z188,Z4164,Z188,Z188⟩,(R Z1132 u151 151),Z2033,(R Z2911 u128 128)⟩,⟨(R u43 Z490 43),(R (R Z1373 u92 92) u123 123),(R u43 Z2389 43),Z3415⟩,⟨(R u71 Z714 71),Z1586,Z2624,Z3922⟩,⟨Z939,Z1842,Z2788,Z4030⟩⟩,⟨⟨(R u7 Z295 7),(R Z1187 u32 32),Z2062,(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨Z554,Z1456,Z2422,Z3546⟩,⟨Z772,(R (R Z1661 u41 41) u161 161),Z2683,Z3945⟩,⟨Z989,Z1883,Z2819,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4109,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1053 u69 69),(R u70 Z1950 70),Z2847⟩,⟨Z368,(R u121 Z1255 121),(R u46 Z2280 46),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z613,Z1517,(R u57 (R u50 Z2496 50) 57),Z3743⟩,⟨Z845,(R u43 Z1748 43),Z2730,Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4146,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1100 70),(R u71 Z1999 71),Z2886⟩,⟨(R u42 Z428 42),Z1334,(R u46 Z2339 46),Z3373⟩,⟨(R u70 Z667 70),(R u96 Z1562 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3901⟩,⟨Z916,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2762,Z4013⟩⟩,⟨⟨(R u6 Z256 6),(R u71 Z1146 71),Z2039,(R u121 Z2933 121)⟩,⟨Z503,Z1385,(R u43 Z2394 43),Z3469⟩,⟨(R u71 Z723 71),(R u96 Z1627 96),Z2639,Z3928⟩,⟨Z949,Z1848,(R Z2801 u114 114),Z4036⟩⟩,⟨⟨(R u71 Z303 71),(R u96 Z1198 96),(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3158⟩,⟨Z566,(R Z1476 u125 125),(R Z2434 u107 107),Z3598⟩,⟨(R u96 Z781 96),(R u65 Z1679 65),Z2693,Z3952⟩,⟨(R Z1001 u92 92),Z1892,Z2824,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4132,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1067 6),(R u7 Z1967 7),Z2854⟩,⟨(R u1 Z382 1),(R u121 Z1261 121),Z2320,(R (R Z3263 u123 123) u125 125)⟩,⟨Z622,(R u96 Z1522 96),(R u57 Z2503 57),Z3811⟩,⟨Z872,(R u43 Z1754 43),Z2745,Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4156,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1110,(R u71 Z2004 71),Z2897⟩,⟨(R u90 Z453 90),(R (R Z1345 u59 59) u155 155),(R u46 Z2343 46),Z3380⟩,⟨Z686,(R u96 Z1566 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3906⟩,⟨Z925,Z1828,Z2768,Z4018⟩⟩,⟨⟨(R u70 Z275 70),(R u71 Z1153 71),Z2045,(R u121 Z2944 121)⟩,⟨(R Z526 u107 107),Z1430,(R u43 Z2399 43),Z3491⟩,⟨(R u71 Z730 71),(R (R u96 Z1637 96) u128 128),(R Z2644 u123 123),Z3932⟩,⟨Z962,Z1852,Z2807,Z4043⟩⟩,⟨⟨(R u71 Z311 71),(R u96 Z1207 96),(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),(R (R Z3206 u125 125) u128 128)⟩,⟨(R Z577 u92 92),(R Z1480 u125 125),Z2468,Z3613⟩,⟨(R u1 Z795 1),Z1687,(R Z2697 u114 114),Z3967⟩,⟨(R Z1025 u5 5),Z1905,Z2834,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4137,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1076 6),(R u7 Z1976 7),Z2858⟩,⟨(R u65 Z403 65),(R (R u90 Z1316 90) u92 92),(R (R Z2327 u110 110) u125 125),Z3320⟩,⟨Z633,Z1546,(R u121 Z2528 121),Z3824⟩,⟨(R Z894 u114 114),Z1773,(R Z2751 u125 125),Z3999⟩⟩,⟨⟨⟨Z161,Z4160,Z161,Z161⟩,(R u7 Z1124 7),Z2017,(R Z2907 u128 128)⟩,⟨(R u43 Z478 43),Z1365,(R u46 Z2353 46),Z3386⟩,⟨(R u7 Z701 7),Z1575,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3912⟩,⟨Z931,Z1836,Z2781,Z4026⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1163,Z2054,(R u121 (R u90 Z2979 90) 121)⟩,⟨(R (R Z550 u44 44) u140 140),(R (R Z1451 u61 61) u157 157),Z2411,Z3506⟩,⟨(R Z763 u32 32),(R u1 Z1647 1),Z2679,Z3937⟩,⟨(R (R Z976 u52 52) u148 148),(R Z1876 u5 5),Z2813,Z4047⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z1231 57),Z2268,Z3211⟩,⟨Z586,(R (R Z1502 u26 26) u32 32),(R Z2483 u110 110),Z3661⟩,⟨(R u1 Z806 1),(R u50 (R u42 Z1707 42) 50),Z2704,Z3971⟩,⟨Z1035,(R u46 (R u6 Z1920 6) 46),Z2838,Z4086⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
