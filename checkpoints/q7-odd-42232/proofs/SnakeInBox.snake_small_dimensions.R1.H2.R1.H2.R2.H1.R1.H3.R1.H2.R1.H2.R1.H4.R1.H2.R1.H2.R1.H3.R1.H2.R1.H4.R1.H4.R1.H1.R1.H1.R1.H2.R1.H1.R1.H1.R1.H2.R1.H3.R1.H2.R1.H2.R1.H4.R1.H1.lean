import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s2108816 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 11275477032) (lf 286727) (lf 286727)) (lf 6789194545579406164104) (lf 1053955576194228418) (lf 3080313)) (node (node (lf 1433759) (lf 136352864600136) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 1531274456344330260) (lf 3260687)) (node (lf 1261025489527668744) (lf 846779546229620890) (lf 6913024067) (lf 3457353)) (node (lf 1335331) (lf 5167947843) (lf 7315742797) (lf 3408255))) (node (node (node (lf 73733) (lf 1966225) (lf 73733) (lf 73733)) (lf 129204361715875) (lf 14832738501) (lf 17248788669)) (node (node (lf 5570207763) (lf 139653412798566) (lf 5570207763) (lf 5570207763)) (lf 4093943829) (lf 136903761928345) (lf 3359011)) (node (lf 10404369013426501156891) (lf 4228341791) (lf 1892455) (lf 3490135)) (node (lf 303139) (lf 56630687883331) (lf 69826438324271) (lf 12482723845))) (node (node (node (lf 1630343) (lf 100066832859176) (lf 1630343) (lf 1630343)) (lf 11879686315) (lf 1071971074416656582) (lf 141304358969585)) (node (lf 1946361877) (lf 105015642841239) (lf 990912328639266970) (lf 3309873)) (node (lf 4093878293) (lf 140200551866527) (lf 1071983720075411622) (lf 3457383)) (node (lf 56628540137507) (lf 8486466157489704943750) (lf 140203773485263) (lf 17046683653))) (node (node (node (lf 1679505) (lf 16107618358) (lf 1679505) (lf 1679505)) (lf 3154468903) (lf 5839151171) (lf 3547567)) (node (lf 100615582834835) (lf 1531963) (lf 712735) (lf 3473723)) (node (lf 2080595991) (lf 6644342851) (lf 61030211084363) (lf 3473779)) (node (lf 1384489) (lf 8560226109437932765320) (lf 141303419314385) (lf 14362402902)))) (node (node (node (node (lf 9518817198302440767492) (lf 12483436602) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034107016) (lf 6241787981) (lf 3080313)) (node (node (lf 1187857) (lf 128657222615126) (lf 1187857) (lf 1187857)) (lf 11215841098488869093392) (lf 5839052823) (lf 3211543)) (node (lf 119309428007063) (lf 4094124077) (lf 15504007363) (lf 3244363)) (node (lf 10699552938607316860963) (lf 598085) (lf 132507057873101) (lf 1105925))) (node (node (node (lf 1122437) (lf 17046839422) (lf 1122437) (lf 1122437)) (lf 1053937981860438178) (lf 663631) (lf 140753327849660)) (node (node (lf 10403094675) (lf 16644964472) (lf 10403094675) (lf 10403094675)) (lf 169328817504276) (lf 136354006106264) (lf 3309863)) (node (lf 102815008776339) (lf 8523341879) (lf 1612345298024710182) (lf 3440993)) (node (lf 368677) (lf 98531217821735768159698950) (lf 132507192090855) (lf 14362001413))) (node (node (node (lf 79791760533807327459983364) (lf 119858042454056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 12396576851988690042896) (lf 3187075)) (node (lf 85772108734596) (lf 855785096552530070) (lf 6241869853) (lf 3473717)) (node (lf 10537361557) (lf 1144019321196298414) (lf 136904835915977) (lf 3457387)) (node (lf 88859811120685952419553286) (lf 12101424440460528091144) (lf 9372026984762366017742) (lf 1187975))) (node (node (node (lf 1417373) (lf 117660227125306) (lf 1417373) (lf 1417373)) (lf 7449600047) (lf 14430134467) (lf 3227913)) (node (lf 118209782161559) (lf 1414163272302936090) (lf 12913288354633530064926) (lf 3375425)) (node (lf 10805829787) (lf 13356277955) (lf 131407546245347) (lf 3375481)) (node (lf 26940786647049) (lf 1663051) (lf 8892402629997261095088) (lf 15436144742)))) (node (node (node (node (lf 1204359) (lf 14362484822) (lf 1204359) (lf 1204359)) (lf 10994520702001000833058) (lf 7315628109) (lf 136904835801273)) (node (node (lf 663569) (lf 126458467762266) (lf 663569) (lf 663569)) (lf 1080961229026328720) (lf 118761685926086) (lf 3408153)) (node (lf 7969822190145161576596) (lf 499757) (lf 1053968771877191842) (lf 3375445)) (node (lf 12013854883) (lf 112163408068740) (lf 16175177933) (lf 1089553))) (node (node (node (lf 1105927) (lf 109961363914776) (lf 1105927) (lf 1105927)) (lf 3020251173) (lf 7449731143) (lf 210015244632126)) (node (lf 12013756563) (lf 170428463505446) (lf 6107521051) (lf 3195179)) (node (lf 837756402579759250) (lf 69823216705583) (lf 131407277777095) (lf 3391845)) (node (lf 94569275629700) (lf 127007486189767) (lf 140203907735783) (lf 15435874309))) (node (node (node (lf 7379382255801213173892) (lf 136350717116456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 1080978823360086160) (lf 3252619)) (node (lf 30238650343447) (lf 101717107875993) (lf 14832853197) (lf 3408183)) (node (lf 14832345237) (lf 4228358193) (lf 136905372803241) (lf 3342701)) (node (lf 127005338443943) (lf 128106595147973) (lf 9372026984762097385646) (lf 11275395112))) (node (node (node (lf 647215) (lf 16107651130) (lf 647215) (lf 647215)) (lf 12819243183) (lf 981902380672499858) (lf 3195149)) (node (lf 6715326495144419672198) (lf 103916399583387) (lf 6241787937) (lf 3547567)) (node (lf 12819095707) (lf 14161600707) (lf 131407411765419) (lf 3473785)) (node (lf 1333091880732491784) (lf 120410416455883) (lf 811091) (lf 1966215)))) (node (node (node (node (lf 1597587) (lf 15436226662) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 15906480331) (lf 136904768684216)) (node (node (lf 1712273) (lf 139652607492186) (lf 1712273) (lf 1712273)) (lf 12282388627) (lf 118211594469526) (lf 3522841)) (node (lf 1269787) (lf 103916332482716) (lf 195720318304292) (lf 3490133)) (node (lf 8338730055520019054755) (lf 56629748359235) (lf 69826438324327) (lf 11274616837))) (node (node (node (lf 581639) (lf 128653061865496) (lf 581639) (lf 581639)) (lf 7315267629) (lf 16040730831) (lf 17181958334)) (node (lf 1677893651) (lf 101717107957927) (lf 120410684874907) (lf 3359023)) (node (lf 1946378261) (lf 105015911309487) (lf 1071984270166999238) (lf 3539301)) (node (lf 30239724216359) (lf 127008023044291) (lf 140203907735727) (lf 1966085))) (node (node (node (lf 630829) (lf 117659958689846) (lf 630829) (lf 630829)) (lf 3288719403) (lf 745555) (lf 3416479)) (node (lf 47832447049751) (lf 101717040758936) (lf 1040475) (lf 3522871)) (node (lf 2214846491) (lf 175926021586976) (lf 1117024664621465768) (lf 3482023)) (node (lf 127005875364007) (lf 128107668906181) (lf 141303419363561) (lf 12483354682))) (node (node (node (lf 1695889) (lf 119860189937736) (lf 1695889) (lf 1695889)) (lf 16040452267) (lf 6241689621) (lf 3326221)) (node (lf 18143619768341) (lf 102816351084699) (lf 876643) (lf 3211591)) (node (lf 270367) (lf 8338874188302428700867) (lf 1071986469458493610) (lf 3219847)) (node (lf 101716168319113) (lf 129206509461699) (lf 1728691) (lf 17046757502))))) (node (node (node (node (node (lf 286739) (lf 12214255633) (lf 286739) (lf 286739)) (lf 8560081976655523119240) (lf 1679437) (lf 3080313)) (node (node (lf 1695903) (lf 139651399532616) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 186923151294484) (lf 3293455)) (node (lf 119307817394327) (lf 855786745484361882) (lf 6913024035) (lf 3539273)) (node (lf 2617548835) (lf 565315) (lf 7315742765) (lf 3441023))) (node (node (node (lf 172037) (lf 16643981329) (lf 172037) (lf 172037)) (lf 129205167055019) (lf 15906611405) (lf 17181802716)) (node (node (lf 1812127763) (lf 16108044394) (lf 1812127763) (lf 1812127763)) (lf 20670021668) (lf 136354006221000) (lf 3162407)) (node (lf 87421711769747) (lf 8523341883) (lf 1612349146651181126) (lf 3277151)) (node (lf 3020234789) (lf 56630687948871) (lf 69826438291535) (lf 12483338298))) (node (node (node (lf 1122313) (lf 102265856147496) (lf 1122313) (lf 1122313)) (lf 11611234469) (lf 1712209) (lf 17249018097)) (node (lf 204821) (lf 100617327796375) (lf 120410617757850) (lf 3375413)) (node (lf 6241361941) (lf 140200551833775) (lf 136905372803303) (lf 3359083)) (node (lf 56628540203047) (lf 1646665) (lf 140203773485231) (lf 17046741118))) (node (node (node (lf 1286277) (lf 136351656640566) (lf 1286277) (lf 1286277)) (lf 7449468971) (lf 5839151123) (lf 3383707)) (node (lf 118207768879251) (lf 11584834534455803985946) (lf 1040463) (lf 3522875)) (node (lf 253979) (lf 5033746499) (lf 13355938164705535475786) (lf 3506547)) (node (lf 26940786663461) (lf 8560262138234951729288) (lf 141303419314353) (lf 14630469639)))) (node (node (node (node (lf 1204357) (lf 13422362641) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 7315529805) (lf 141303956185305)) (node (node (lf 139273) (lf 16107880534) (lf 139273) (lf 139273)) (lf 97318524526761) (lf 1540278906820018198) (lf 3227927)) (node (lf 119309428007061) (lf 4094124061) (lf 15504007331) (lf 3342667)) (node (lf 11476967587) (lf 630853) (lf 132507057873069) (lf 1089543))) (node (node (node (lf 1220741) (lf 92369177608216) (lf 1220741) (lf 1220741)) (lf 1053944579064430763) (lf 7449747535) (lf 15839494332)) (node (node (lf 10403111059) (lf 17047617662) (lf 10403111059) (lf 10403111059)) (lf 169328817504276) (lf 1794139) (lf 3408169)) (node (lf 120407194820755) (lf 8523341871) (lf 1612349146650951718) (lf 3490145)) (node (lf 95119098552483) (lf 118210990497987) (lf 140203907735787) (lf 14362386518))) (node (node (node (lf 79791760605864921497911300) (lf 126455112319016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 132505178595529) (lf 3195139)) (node (lf 1237015) (lf 828762948696850582) (lf 6241869901) (lf 3506485)) (node (lf 12684861595) (lf 1144019321196298398) (lf 136904835915945) (lf 3539307)) (node (lf 100616656707747) (lf 1477220814650114056) (lf 9372026984762366017710) (lf 10200743943))) (node (node (node (lf 1679517) (lf 119859250413626) (lf 1679517) (lf 1679517)) (lf 91277957943850287122169894) (lf 14430134419) (lf 3260681)) (node (lf 100615985488019) (lf 1414164371814563866) (lf 761937) (lf 3408193)) (node (lf 10805829783) (lf 13624713411) (lf 131407546245323) (lf 3408249)) (node (lf 1333091880732508196) (lf 58829979639883) (lf 9445818464107209818288) (lf 15704342535)))) (node (node (node (node (lf 1335431) (lf 14630469649) (lf 1335431) (lf 1335431)) (lf 10994736874783114616866) (lf 14027432139) (lf 140754200363224)) (node (node (lf 1187977) (lf 128657491050586) (lf 1187977) (lf 1187977)) (lf 1080961228892078224) (lf 118761685926038) (lf 3424537)) (node (lf 7969822186296669536392) (lf 499741) (lf 6644342821) (lf 3391829)) (node (lf 15235080355) (lf 112163609419908) (lf 16175177901) (lf 1187973))) (node (node (node (lf 73735) (lf 117657945423896) (lf 73735) (lf 73735)) (lf 4094009387) (lf 909391) (lf 141304358887615)) (node (lf 14161240211) (lf 170428463505430) (lf 121510733439179) (lf 3244331)) (node (lf 981871590655615122) (lf 69823216705567) (lf 131407277777063) (lf 3424613)) (node (lf 1368103) (lf 127008023060679) (lf 132507192058063) (lf 15436128358))) (node (node (node (lf 7379454313395251101828) (lf 139649252048936) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906349229) (lf 1080978823225868432) (lf 3260675)) (node (lf 47830836387863) (lf 136901614297257) (lf 14832853149) (lf 3424567)) (node (lf 14832607389) (lf 175926021685296) (lf 132506789159081) (lf 3285391)) (node (lf 127005875314855) (lf 119311039013063) (lf 9372022478413690945710) (lf 12214255623))) (node (node (node (lf 9961593105864873607174) (lf 136351925076026) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 6241804357) (lf 3244301)) (node (lf 7895918115861830975622) (lf 105015911276715) (lf 193520221159456) (lf 3391811)) (node (lf 12819095703) (lf 15235342531) (lf 129207851638955) (lf 3506553)) (node (lf 128104447402149) (lf 120410282221763) (lf 24831082578) (lf 16643981319)))) (node (node (node (node (lf 1597603) (lf 15704342545) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 14027432133) (lf 1153058409375531192)) (node (node (lf 1204243) (lf 128658296356966) (lf 1204243) (lf 1204243)) (lf 12550824099) (lf 136903762043081) (lf 3195163)) (node (lf 50031738724379) (lf 1564735) (lf 195719646969892) (lf 3539285)) (node (lf 1351717) (lf 47834058006599) (lf 61030076833871) (lf 11275378728))) (node (node (node (lf 1122439) (lf 16107372568) (lf 1122439) (lf 1122439)) (lf 4094009381) (lf 13893198023) (lf 17114710206)) (node (lf 1677893651) (lf 105015777091751) (lf 120960977617098) (lf 3178801)) (node (lf 2214830101) (lf 105015911309471) (lf 1071984270166999206) (lf 3359079)) (node (lf 56628003282983) (lf 127008023109831) (lf 140203773485287) (lf 1966213))) (node (node (node (lf 9887797121271134814212) (lf 119858981978166) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719399) (lf 680003) (lf 3449251)) (node (lf 84022336846697872777953286) (lf 136351858475176) (lf 745503) (lf 3359035)) (node (lf 2214846487) (lf 175925887369248) (lf 1080992019110232232) (lf 3359091)) (node (lf 6715398561535624495238) (lf 119311039013001) (lf 132507192074449) (lf 13422362631))) (node (node (node (lf 1302663) (lf 126457259802696) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 186923151409220) (lf 3162383)) (node (lf 10330320810210796666888) (lf 855787295844221098) (lf 811075) (lf 3227975)) (node (lf 270365) (lf 1613893) (lf 1062978719843958954) (lf 3416479)) (node (lf 128105521160357) (lf 129207314800843) (lf 15168323762) (lf 10200743953))))) (node (node (node (node (node (lf 548883) (lf 12215001142) (lf 548883) (lf 548883)) (lf 8560118005452542083208) (lf 7315497035) (lf 3080313)) (node (node (lf 1695919) (lf 119861129461846) (lf 1695919) (lf 1695919)) (lf 3288719401) (lf 1761367) (lf 3326223)) (node (lf 101715094462601) (lf 1548349) (lf 7181459523) (lf 3162443)) (node (lf 2885984291) (lf 5167980613) (lf 1639370194860736556) (lf 3473791))) (node (node (node (lf 303109) (lf 16644186232) (lf 303109) (lf 303109)) (lf 129205167022243) (lf 8707854109071898132676) (lf 17181802684)) (node (node (lf 5570224147) (lf 136355146301546) (lf 5570224147) (lf 5570224147)) (lf 20670021652) (lf 119311374549144) (lf 3211559)) (node (lf 120407194837147) (lf 4228309039) (lf 1612349146651181094) (lf 3318163)) (node (lf 3020234789) (lf 98530627489893313900199942) (lf 69826438291503) (lf 13422362629))) (node (node (node (lf 40134926082057) (lf 109962437656616) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 5436465225) (lf 141304291852528)) (node (lf 237589) (lf 105015642742935) (lf 1810525) (lf 3391797)) (node (lf 6241624093) (lf 140200551833759) (lf 132506789404873) (lf 3391851)) (node (lf 88858040197222780681601030) (lf 40136939708425) (lf 140203773452495) (lf 1187847))) (node (node (node (lf 1417349) (lf 139650191573046) (lf 1417349) (lf 1417349)) (lf 4228243495) (lf 6107586579) (lf 3178761)) (node (lf 100615985504407) (lf 1414164371881812010) (lf 1040415) (lf 3244351)) (node (lf 253975) (lf 5570617411) (lf 13355938164705535475754) (lf 3539315)) (node (lf 22542605918217) (lf 8560262142083443769480) (lf 9445818464107210014928) (lf 14630838362)))) (node (node (node (node (lf 1335429) (lf 13422960712) (lf 1335429) (lf 1335429)) (lf 58827831894059) (lf 6241755205) (lf 141303956185273)) (node (node (lf 270353) (lf 136353804124246) (lf 270353) (lf 270353)) (lf 132503030833321) (lf 119311441748119) (lf 3277079)) (node (lf 6789122479188201341064) (lf 4094124077) (lf 15772442819) (lf 3178833)) (node (lf 15235063971) (lf 918844288368394372) (lf 15906726093) (lf 1106053))) (node (node (node (lf 1351813) (lf 100065759117336) (lf 1351813) (lf 1351813)) (lf 1417261) (lf 5302214727) (lf 2089087)) (node (node (lf 12013723795) (lf 139654620758136) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 6241869907) (lf 3457321)) (node (lf 120409073901723) (lf 8523341855) (lf 128108608643271) (lf 3514795)) (node (lf 92370051022980) (lf 127007083520195) (lf 132507192090831) (lf 14630469637))) (node (node (node (lf 110512261243017) (lf 128654135607336) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 941365585509941392) (lf 3219847)) (node (lf 30238247673875) (lf 855785096552431766) (lf 761933) (lf 3522869)) (node (lf 14832345243) (lf 1144019321196232862) (lf 128108608430249) (lf 3178861)) (node (lf 127004935774371) (lf 1477224663142154248) (lf 8855513644349823500462) (lf 10201653272))) (node (node (node (lf 1679533) (lf 126456320278586) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 14698569923) (lf 3326217)) (node (lf 118209782145171) (lf 105016045559987) (lf 761889) (lf 3440961)) (node (lf 12819112095) (lf 15235326147) (lf 130307900334283) (lf 3424633)) (node (lf 1333088032240467976) (lf 12175256455500821782594) (lf 9445818464106941382832) (lf 15704580202)))) (node (node (node (node (lf 1597575) (lf 14630920282) (lf 1597575) (lf 1597575)) (lf 10994736881380318609451) (lf 13758980293) (lf 140754200363192)) (node (node (lf 1319057) (lf 16107913306) (lf 1319057) (lf 1319057)) (lf 12550856883) (lf 972895731106496662) (lf 3473689)) (node (lf 7969822190145161576584) (lf 12685107373) (lf 7315431461) (lf 3424597)) (node (lf 12013887651) (lf 1630279) (lf 1080994218401956012) (lf 10200743941))) (node (node (node (lf 188423) (lf 119856968712216) (lf 188423) (lf 188423)) (lf 3288703013) (lf 14027448523) (lf 17181958382)) (node (lf 7748434236364146507923) (lf 170427993604118) (lf 121510733439131) (lf 3260715)) (node (lf 1286173) (lf 69823216672815) (lf 131407143526599) (lf 3457381)) (node (lf 30239321546787) (lf 118211393151171) (lf 132507192058031) (lf 15704342533))) (node (node (node (lf 368657) (lf 102266795671606) (lf 368657) (lf 368657)) (lf 8707709976289488486564) (lf 1728595) (lf 3326211)) (node (lf 47832447000599) (lf 136901614297241) (lf 121510666272924) (lf 3473719)) (node (lf 8117414157133615939732) (lf 175926021685280) (lf 136904835670185) (lf 3309935)) (node (lf 127005338427555) (lf 128107668906183) (lf 132507192107241) (lf 12214919222))) (node (node (node (lf 1302673) (lf 139650460008506) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 6241804309) (lf 3260685)) (node (lf 7896026205551422750854) (lf 105015911276699) (lf 1859683) (lf 3490115)) (node (lf 855771900802187414) (lf 14161633475) (lf 1071986469458690250) (lf 3539321)) (node (lf 101716705222823) (lf 129207314784459) (lf 1859795) (lf 16644104312)))) (node (node (node (node (lf 873787397950718084) (lf 15704662122) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167038635) (lf 14832771277) (lf 17248919773)) (node (node (lf 1543675923) (lf 16108011622) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 119311441666201) (lf 3244315)) (node (lf 50031738707987) (lf 4228341815) (lf 1603340847549022244) (lf 3359063)) (node (lf 2751766563) (lf 56630151028807) (lf 61030076833839) (lf 12214255621))) (node (node (node (lf 1237127) (lf 136349643374616) (lf 1237127) (lf 1237127)) (lf 7315234853) (lf 16040714443) (lf 17249067257)) (node (lf 1946329107) (lf 105015777091735) (lf 120960977617050) (lf 3211569)) (node (lf 4093911069) (lf 140200551866551) (lf 1044962122311188646) (lf 3408231)) (node (lf 56628540153895) (lf 7896134315035445444742) (lf 131407411994831) (lf 16643981317))) (node (node (node (lf 1286289) (lf 126456051843126) (lf 1286289) (lf 1286289)) (lf 4228259887) (lf 679955) (lf 3482023)) (node (lf 84023517438318590189256710) (lf 136351858475160) (lf 712783) (lf 3391803)) (node (lf 4228128799) (lf 1597507) (lf 1117020816129196200) (lf 3391859)) (node (lf 8486285992611741450374) (lf 8560262142083443769540) (lf 141303419363505) (lf 13422878792))) (node (node (node (lf 1433735) (lf 128656283091016) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 186923151409172) (lf 3211535)) (node (lf 1261025489527685140) (lf 855787295844221082) (lf 811043) (lf 3260743)) (node (lf 270361) (lf 4899512387) (lf 1071985919098699946) (lf 3359103)) (node (lf 101716705222793) (lf 129207314768067) (lf 2039929) (lf 10201735192))))) (node (node (node (node (node (lf 548899) (lf 12482723857) (lf 548899) (lf 548899)) (lf 8560118009301034123400) (lf 5436448837) (lf 3080313)) (node (node (lf 927837191354318982) (lf 126458199326806) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288703017) (lf 5839151175) (lf 3522835)) (node (lf 119307280507017) (lf 499771) (lf 15772475619) (lf 3195211)) (node (lf 2886000675) (lf 5167980613) (lf 16175177963) (lf 3539327))) (node (node (node (lf 565253) (lf 17046683665) (lf 565253) (lf 565253)) (lf 837765199746654370) (lf 1695823) (lf 17181671612)) (node (node (lf 10109185061857406386195) (lf 139653681234026) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 20669825044) (lf 136354006220952) (lf 3227943)) (node (lf 120409073885339) (lf 4228309023) (lf 13208364209366475784230) (lf 3408225)) (node (lf 335909) (lf 98531217785703672605851654) (lf 13503516619794991923246) (lf 13422862408))) (node (node (node (lf 79790579942186610048679940) (lf 117659019165736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218155) (lf 5436448841) (lf 3162371)) (node (lf 85771907383428) (lf 855785096552530086) (lf 761947) (lf 3424565)) (node (lf 10805813403) (lf 860289795624386718) (lf 132506789404841) (lf 3441003)) (node (lf 88859811084653856798556166) (lf 1477224663142154308) (lf 140203773452463) (lf 1105937))) (node (node (node (lf 1679493) (lf 109963645616186) (lf 1679493) (lf 1679493)) (lf 7449468967) (lf 14698602707) (lf 3211529)) (node (lf 118208171548823) (lf 1414164371881811994) (lf 8523538463) (lf 3350935)) (node (lf 516127) (lf 97322144410151951708749891) (lf 13355938164155175485482) (lf 3252619)) (node (lf 26940786663433) (lf 8560262142083443753096) (lf 9445818464107210014896) (lf 15435874311)))) (node (node (node (node (lf 1597573) (lf 14362001425) (lf 1597573) (lf 1597573)) (lf 58827831861283) (lf 7315497029) (lf 141303956054201)) (node (node (lf 401425) (lf 139652339056726) (lf 401425) (lf 401425)) (lf 797232803100295312) (lf 119311441649815) (lf 3375385)) (node (lf 7969714099905612644488) (lf 4094124061) (lf 15772442787) (lf 3211601)) (node (lf 11476983971) (lf 109964384813188) (lf 15906726061) (lf 1187845))) (node (node (node (lf 1613957) (lf 102264782405656) (lf 1613957) (lf 1613957)) (lf 3288703019) (lf 647239) (lf 8523735103)) (node (lf 14161207443) (lf 34638307581975) (lf 6241869851) (lf 3522857)) (node (lf 120409073868947) (lf 69823216705591) (lf 128108608643239) (lf 3375461)) (node (lf 94569074278532) (lf 118211393167559) (lf 132507192090799) (lf 14630821978))) (node (node (node (lf 6198790635083801870468) (lf 16107503656) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992677) (lf 1080978823360118928) (lf 3227907)) (node (lf 47830433718291) (lf 855784546461073558) (lf 761885) (lf 3359031)) (node (lf 12684894365) (lf 1144019320927797406) (lf 136905372803273) (lf 3309933)) (node (lf 100617059377319) (lf 1477224663142137864) (lf 9372026984762365821102) (lf 11274616839))) (node (node (node (lf 918828892453732484) (lf 128655343566906) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702695) (lf 14698569875) (lf 3178765)) (node (lf 118209782210711) (lf 105016045559963) (lf 663585) (lf 3522881)) (node (lf 10671579287) (lf 13624729795) (lf 131407411962059) (lf 3449251)) (node (lf 1333091880732508168) (lf 12175328519692063703115) (lf 9445818463007429755056) (lf 1966087)))) (node (node (node (node (lf 1335443) (lf 15435874321) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 14832738507) (lf 140754200232120)) (node (node (lf 1450129) (lf 136354072559706) (lf 1450129) (lf 1450129)) (lf 12282388643) (lf 118761685827734) (lf 3490073)) (node (lf 7969822190145161560200) (lf 12685107357) (lf 195720318304324) (lf 3473749)) (node (lf 15235113123) (lf 47833655337027) (lf 1957999) (lf 10201636888))) (node (node (node (lf 319495) (lf 126454038577176) (lf 319495) (lf 319495)) (lf 4094042157) (lf 14027448519) (lf 140754603065534)) (node (lf 1220629) (lf 105015777091763) (lf 121510733373595) (lf 3309867)) (node (lf 2214830107) (lf 96114251522628260181950494) (lf 131407143297191) (lf 3506533)) (node (lf 56627600613411) (lf 127007486173379) (lf 140203907735759) (lf 15704563818))) (node (node (node (lf 630801) (lf 109963377180726) (lf 630801) (lf 630801)) (lf 1433647) (lf 712787) (lf 3350935)) (node (lf 47832446984211) (lf 136901614182553) (lf 745559) (lf 3506487)) (node (lf 1302559) (lf 1441185969645944864) (lf 1117024664621465800) (lf 3342703)) (node (lf 127005875298467) (lf 128107132035269) (lf 132507192107185) (lf 12482723847))) (node (node (node (lf 1433745) (lf 117661166649416) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 5570600981) (lf 3293453)) (node (lf 1253401) (lf 105015911211163) (lf 843875) (lf 3162439)) (node (lf 1318945) (lf 15235375299) (lf 1071986469458690218) (lf 3187075)) (node (lf 128105521160359) (lf 120410416439491) (lf 1859763) (lf 17046683655)))) (node (node (node (node (lf 1089541) (lf 1966097) (lf 1089541) (lf 1089541)) (lf 102816082649251) (lf 15906513101) (lf 17248919741)) (node (node (lf 1812111379) (lf 136354877866086) (lf 1812111379) (lf 1812111379)) (lf 837769598262853778) (lf 136903762043033) (lf 3277083)) (node (lf 10404368998033204142098) (lf 4228341807) (lf 195720318058532) (lf 3473751)) (node (lf 2751766563) (lf 56630687899719) (lf 69826438324303) (lf 12214902838))) (node (node (node (lf 1368199) (lf 139648178307096) (lf 1368199) (lf 1368199)) (lf 7315365933) (lf 16040714439) (lf 17249067249)) (node (lf 172051) (lf 101717107859607) (lf 120960977551514) (lf 3260721)) (node (lf 6241394717) (lf 140200551866543) (lf 1071984270166769830) (lf 3424615)) (node (lf 56628003266595) (lf 8486430125394151096454) (lf 131407411994799) (lf 16644087928))) (node (node (node (lf 1417361) (lf 128655075131446) (lf 1417361) (lf 1417361)) (lf 7449485359) (lf 6107619411) (lf 3514795)) (node (lf 84023517546408279781031942) (lf 136351858360472) (lf 1040471) (lf 3440955)) (node (lf 270367) (lf 4765294659) (lf 1925227) (lf 3424627)) (node (lf 8486322024707295297670) (lf 7969930299079227113608) (lf 141303419347177) (lf 14362001415))) (node (node (node (lf 1695879) (lf 16107765832) (lf 1695879) (lf 1695879)) (lf 16040583343) (lf 186922480205844) (lf 3244303)) (node (lf 1261025489527685128) (lf 855787295844155546) (lf 7181492323) (lf 3342663)) (node (lf 88521290514576) (lf 4899512387) (lf 1941613) (lf 3383707)) (node (lf 128105521225897) (lf 981897982156300482) (lf 3080313) (lf 11274616849))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22be098800b00dd 0x1da2458c1cd0a79 0x17cc300875b0efe 0x22d633e80729167) (w 0x1cc32587790cf9 0x7040e188b78012 0x22ee1fb83789173 0x18c245ec3b30921)) (q (w 0xfec25d48bf865e 0x163c2c6806e9183 0x230e3b485fe8b1b 0x1dfc36748c58cc6) (w 0x18141588769118f 0x191c3bb866e9193 0x233600488cb80b6 0x143c00e48cf818a))) (q (q (w 0xff42bd48d18a1a 0x191c00448d38a1a 0x235632480bf0c8f 0x235e02d864d0ce1) (w 0x18f431c48d98cfa 0x94c20c806e91b7 0x7246ec5770afa 0x163246fc29b053a)) (q (w 0x134403748e1862e 0x240d488ca91c7 0x11ec33187109197 0x239e28385fa91cb) (w 0x23a632c86c50549 0xaca475c1bd0561 0x197439a48ed81aa 0x12f2478c51711df)))) (q (q (q (w 0xd0431d48f3825e 0x23de3ac874091eb 0x23e606c80d71171 0x1cc447dc77b0ed5) (w 0x23fe31f863491fb 0xcfc04349018b6e 0x85c17f49038682 0x241e20c8622920b)) (q (w 0x72484c4f90acd 0x190431a490b8a16 0x243e13f8086921b 0x14f23a1c77f0e85) (w 0x15f2488c1cd0a96 0x10fc0434913844a 0x10fc48749158b8e 0x192c27d8008921f))) (q (q (w 0x105c48349178c9a 0x246622c85f2920f 0x146a48dc4f70a31 0x1dfc39d491d8712) (w 0xa9c29486c3123f 0x1d4c35a4921837a 0x1252491c69f0d6b 0x152424d853d0bea)) (q (w 0x23ec36249258766 0x17b2493c60511f7 0x1d9c37d49298b62 0x24ae3b787828df7) (w 0x24b61d184330a45 0x24be0128023054d 0x1a9a36dc6630db5 0xa5c00e49318ece))))) (q (q (q (q (w 0x13dc28d49338532 0x24de47e8604926b 0x24e6291891f0ed1 0x1da449dc77f0ef9) (w 0x24fe3048631127b 0x146c4a0c8ef0d91 0x1dec3894943854e 0x251e39686ca928b)) (q (w 0x252e15389498e32 0x253639a87590e2d 0x197c38c494f88fe 0x1dec36282a692a3) (w 0x2556302876b12a7 0x180a49ec93d0c05 0x1c4c4abc6590ed6 0x256e33086cc92b3))) (q (q (w 0x1b3a4aec9270545 0x196439e495f918a 0x258e46386c292c3 0x130a4b2c5b10c6d) (w 0x1dfc3ad496787f6 0x25ae2f989698d86 0x11fa356c65d0d59 0x9c011896d88ae)) (q (w 0x1ec42a187b892df 0x1de434d4971837a 0x1cc08f867d0d37 0x25d619482b092e7) (w 0x189a4bbc4670979 0x18c24bcc4c5060a 0x1db4300497b8866 0x25fe376897d8cb6)))) (q (q (q (w 0x184a4c0c65b0ed9 0x24ac31849838a9e 0x261639686969257 0x1cc24c3c59300dd) (w 0x1dec36249898ef6 0x197c3b986029317 0x262c375498d8d2e 0x26462a18612931f)) (q (w 0x13cc32dc65b0e51 0x9ec04347298e2a 0x26564c586909327 0x18d24cbc3b30a71) (w 0x10fc2f649998b8a 0x26764c486aa9337 0x267e14a833d05f9 0x148a4d0c4f70a51))) (q (q (w 0x16444c349a389ee 0x9c0128934930f 0x269e23387ac934b 0x146a4d4c94f1239) (w 0x18c43be86630e5e 0x269e4d384929357 0x2682357c6610d5d 0x230e46186630e76)) (q (w 0x4024d6c12f0605 0x119c24949af82fa 0x120c26389a69363 0x26ce18282fc934f) (w 0x1a42278c4f1079d 0x840be810112a6 0x120a4dac0250046 0x26943d847298e52)))))) (q (q (q (q (q (w 0x18f426f87c0936f 0x189c26284829373 0x195c34249bb860a 0x8c4aa465780e6) (w 0xe7c2914685804a 0x18c432e878492ab 0x247c39749bd8e6a 0x25c64b881ec937f)) (q (w 0x269a4e0c77f0e39 0x197c38c80270046 0x9401182a70d96 0x26d43ca849f0196) (w 0x1aaa4d3c7bd0f52 0x26e44d349c38ef6 0x844b849a78f7a 0x19643558613004a))) (q (q (w 0x1e743cc82a70d8a 0x9401182d505ae 0x185c4da8795093e 0x1e764da8795093e) (w 0x25ba4b8c5ab1219 0xa9c365865f0e32 0x1e743d480250046 0x186232fc7bd134e)) (q (w 0x6cc165479d893e 0x197439a851a934f 0xca431849b98e2e 0x271e12f8358938b) (w 0xb2a4e4c1b30561 0x16cc29c49cb83ae 0x273e342865e939b 0x11fa380c7590e01)))) (q (q (q (w 0x72c16549d192b2 0x27562a2853a93a7 0x2472362c9c30d89 0x10d42f649c38be2) (w 0x134c47149d7887a 0x124c1e9849891c7 0x2ac269813093b3 0x119c26184bb0932)) (q (w 0x2776022810093b7 0xf402084990fc1 0x2786210839093bf 0x14e429e85b503b5) (w 0x27324f1c01b0772 0x74c10349cd8776 0x279e05680f093cb 0x27a61b584150721))) (q (q (w 0x1462382c7770e09 0x1c943aa49eb9282 0x1d5603985a70d06 0x11ea4b3c46712cd) (w 0x27b61c48517129a 0x11f24f7c0c30549 0x17bc41049f192a2 0x27c64f8877293e7)) (q (w 0x2052323c6490c8d 0xe2428b46498976 0x27de061847c93eb 0x20443fe89f988ae) (w 0x20324fdc49b0942 0x17fc41249fd93ea 0x192626c864893ff 0x16a500c1a71239))))) (q (q (q (q (w 0x18fc494466f8cde 0x3f2494c099012e 0xa8a501c0c302fa 0x6c1e04a05860e) (w 0x2094169849b03be 0x1cec33187690c0a 0x165c0d983950a4e 0x17b410183e10412)) (q (w 0x1e403b87c90aa6 0x148404c80970126 0x281e0be80fe8a4f 0x5f4504c30706a9) (w 0x283619e88091417 0x2032507c6351051 0xdec2938a118712 0x149e40e84f90336))) (q (q (w 0x1494462c8c50e75 0x13e429385169427 0x25b2293c731103a 0x424254496d8186) (w 0x131423d84550932 0x20341cf8811072a 0x285e19e8638942b 0x198c39d8a150a45)) (q (w 0x1c4c27c86050ed2 0x6cc5094a15904a 0x20943118a150402 0x17bc2cb85510aa6) (w 0x149c2bf85150bd6 0x13e404c80970126 0x20a2293c19b103a 0x1cec29285990c7e)))) (q (q (q (w 0x20942ff87690cc6 0x80410481b30c16 0x284e27c80970126 0xfb250ac5991389) (w 0x28662b38565080a 0xcbc2f9821108ca 0x1c1c3538009038a 0x1934328864b0d62)) (q (w 0x59c039867d0cfe 0xe641ce863104ca 0x6cc1018553101a 0x24c04485250a46) (w 0x1d143e2878f012e 0x20a42cc81e10eba 0x1df40d081a90c7e 0x17fc3b486630e76))) (q (q (w 0x149c509860f104a 0xe760cd881d09f2 0x36619380d90565 0xd6a1cec39d1041) (w 0x25d2232c23b046a 0x24a441485278366 0x18243b486630d9e 0x151c10181d3100a)) (q (w 0xe7440c80970126 0x8d41a9464d8336 0x1ca11dc23b0ca3 0x5f41ad467d91b2) (w 0x192e3bc864a8d4f 0x2082352c0090d4a 0x24ac369464d8c9a 0xca4509c2b111b3))))))) (q (q (q (q (q (q (w 0x24a42f688290b2e 0x284250dc099012e 0x115c2f94a118936 0x201450d8820943b) (w 0x8240d981d30c1e 0x1934412854b0406 0x25c049839d1032 0x18f4311439d8336)) (q (w 0x286e32186228c9b 0x287e20083770bf5 0x22405d80c11199 0x27ca510c7c50f1e) (w 0x27ce04c80970afe 0x1b3c511c77f0d1d 0x150c3218614944b 0x28a60d38800944f))) (q (q (w 0x7a4080439d873a 0x16041c5851683d3 0x11744664a2b89f2 0x28be2678a2d88b6) (w 0x17ca518c1bd0a51 0xc74159446388c6 0x149251ac0d51467 0x255c1ce4a378b32)) (q (w 0x8242a8882092af 0x20a251cc0970126 0xac418d83290c72 0xb4c10188050366) (w 0x25c04981a71002 0x1b44308860f0336 0x255c412839d0cb2 0x28ec51c8a289477)))) (q (q (q (w 0x255e0cd8957104a 0x18f4514c4df1051 0x28ee2cc85229473 0x146251ec5d30bd9) (w 0x19843774a3f8e5e 0x1bbe3c383550cc3 0x3dc02e87930191 0x290649b85188193)) (q (w 0xd52521c63f0c45 0x291e1918a4582fa 0x130a524c63f0c49 0x13e428c4a4b8802) (w 0x26f64de8518949b 0x1352527c94d0905 0x14f2528c06100ba 0x75c2a04a5383ae))) (q (q (w 0x295e22b88b294ab 0x207452cc4f91481 0x297622b847c94b7 0x28a252fc3050c55) (w 0x13142bf88211486 0x1c4c3988a5d0a32 0x13e42ff876b0cb2 0x209440e8957016e)) (q (w 0x298e49b891c94c3 0x2984408849d101a 0x255c06487fd09f2 0x26a2530c825103a) (w 0x20344d4c4570712 0x298424f84a11022 0x13e405b80c90ffa 0x26a2064c957103a))))) (q (q (q (q (w 0x190c4f949a989f2 0x299616982ca94c3 0x1cec29185970c69 0xe7c320881d09f2) (w 0x20744ab89a894cf 0x190c2f649a9901a 0x29ae1ca83e094d3 0x2792536c46f0261)) (q (w 0x29be04b809305a6 0x17b440c85970a45 0xe5431185951252 0x11fc262837b07c2) (w 0x197439d871714ba 0x146439787350cc6 0x24c030805f13e6 0x207427c8099012e))) (q (q (w 0x28a44d4845712ae 0x188a4f9ca290c7a 0x153c4104a71898a 0x26a64d489f314e7) (w 0x11ec1c489fb1019 0x1cd432e871708ae 0x1842ca8623098a 0x11ea32ec60b00be)) (q (w 0x299c40c49f388ae 0x19742a78543101a 0x203232ec72f0cc6 0x1974410854f123a) (w 0x28a44ab881d09f2 0x27ee1c4847a8cbb 0x287253aca611041 0x146439786630eb6)))) (q (q (q (w 0x13e44ab865d14ea 0x161c2f54a1d903a 0x26404b85ab14eb 0x29e62bf851894ef) (w 0xa9a53dc9c10ed1 0x196c3b64a7d834e 0x1e4c284890a8cb7 0xe441f0490b8f92)) (q (w 0x1f2403087930782 0x29fe04c809300f2 0x2a0600b80190a21 0x1d6e331875b0be5) (w 0x2a0e08581090169 0x1492542c30705cd 0x1812543c4f70382 0x250448e49f193e2))) (q (q (w 0x1cfa544c1a70546 0x2a363c18a8b8ede 0x1d72369c76f0da5 0x17cc292896192c2) (w 0x2a460de8524951f 0x30c1534a9389ee 0x152424d83e4952b 0x2a5e04c80930766)) (q (w 0x1c4232dc65b0bfd 0x15fc28b4a99923e 0xe74508851c9537 0x13e42af8a610c26) (w 0xe2454d85ea873b 0x153c2a1880d0ba6 0x1e403b84f9073a 0x190c2af8099012e)))))) (q (q (q (q (q (w 0x1cbc3b485ff104a 0x1df43c086630cb2 0x174e2a185ec873b 0x196604c80970c86) (w 0x25c2f6861d0bd1 0x69c28d46638132 0x29860d3891a8efb 0x296a54dca810bf5)) (q (w 0x165c31b4a5b92ae 0xac42928a9d8636 0x244a54fc6cf0e76 0x69c15149138a1e) (w 0x3a416a81149543 0x2072551c0950126 0x16c42d5881909fe 0x2a9e2a98800954b))) (q (q (w 0x1e4c48588d10b99 0x2aa603c80770f92 0x130a555c5710801 0x17e41fe88d305f2) (w 0x2abe06582b2955b 0x12d40978aa90bf5 0x2ac631f88209553 0x292a559c3df1019)) (q (w 0x1caa55ac019025e 0x2ac431c472b8e5a 0x1d643a089a2956f 0x24e649c85fe9573) (w 0xac233fc67f00e5 0x189255dc2b311f2 0x231c3884abd860a 0x5c00d8470957f)))) (q (q (q (w 0x2b061cf89a288e3 0x18c24acc95908f5 0x251c1524ac38646 0x237c11349478e32) (w 0x2b1e1dc8490958b 0x2072564c1cd0a75 0x19642c388190b32 0x26404b85970bd6)) (q (w 0x2b3655784929597 0x16642f585871039 0x2b3e04c80970b2e 0xdcc568c29f0bf5) (w 0x2b4e1df80190036 0x18d238fc8f70e3d 0x3f256ac63f0b62 0x32c5014ad78186))) (q (q (w 0x2b6e18d8ab695b3 0xf1a56ec0ab05f9 0x2ae43b84adf8712 0x2b861c484829573) (w 0x18d2571c5970aed 0x18e42e74ae58b76 0x17ec16182c10a82 0x72573c07700f2)) (q (w 0xa5414b89db07fa 0x2ba6233849901da 0x17414a82990261 0x1f244994aeb80ea) (w 0x2c409849338f26 0x2bbe03a805d15db 0x2012578c3291051 0x2b6c5784af38652))))) (q (q (q (q (w 0x640558a4a95b7 0x32c159880495e3 0xb0450f89da95eb 0xe5424c8af5067a) (w 0x1dfc3a086cf0a46 0x17fc3b887690eb2 0x206418d8597154a 0x29dc56a86390c6a)) (q (w 0x1d403c80610c7e 0x287e4108a5108ce 0x1dcc396869715ad 0x3a43fe860302fa) (w 0x148a34bc8110196 0x17ec2cb874109ea 0x1dc449986630eb2 0x12a430183ab07aa))) (q (q (w 0xe5452885fd08ce 0x130a552c8211032 0xdcc1b785fb15d6 0x1e4552849d077e) (w 0x2a9652884670f92 0x198a55ccab90bfd 0x17ec29ac52d0a6a 0x124c55283b91266)) (q (w 0x208423386970932 0x89a34bca511022 0x161c2d48577032a 0x237c57784c30802) (w 0x1841dc85350bf6 0x17c3c987c900f2 0x14d6528846700ee 0x15dc1fe81951589)))) (q (q (q (w 0x2a9a0cac5fb0aea 0x143429483bf037a 0x285440e819509ea 0x17c3c987c900f2) (w 0x65640c839500ee 0x65430e8acf1345 0x1d643b787410f06 0x198c2ff87710eda)) (q (w 0x65640c839514a2 0x6542cb8329127d 0x208423385351052 0x1b620caca51143e) (w 0x1b3c15946638de2 0x180c3b486cf8efe 0x65424c80cb15e6 0x20a4528880508ce))) (q (q (w 0x6564088697143e 0xefa34bc5730985 0x1f2403c801914e6 0x14ac56588208db3) (w 0xacc36a87590e82 0x3c416b8801037a 0x1d43e488190db2 0x1b6640283950196)) (q (w 0x1b6429ac5351041 0x124419486170c26 0x119c0ca88250926 0x1b664028a511022) (w 0x208250fc36f0985 0x209436c8a738c86 0x24ca36cc829032a 0x1a4a552caeb143e)))))))) (q (q (q (q (q (q (q (w 0x288c07e46938ede 0x148c061873b02fa 0x207448588190b32 0x2a942fd84f511a2) (w 0x1b6455180ed0ffa 0x32c3c987c91052 0x209424883950926 0x29444088467032a)) (q (w 0x17342b784c28db3 0xdcc1df854f1552 0x124430985310bee 0x1e43e48635068e) (w 0x124c30b82bd00ea 0x2944408863908ce 0x65441286d90c7a 0x287c46f473b80ee))) (q (q (w 0xd1c39d85fb05ea 0x18f431c8617057a 0x1f2424984910db2 0x119c03b80750f26) (w 0x6544128a511022 0x14d629a83be8db3 0x126c3e4807906de 0x20440ca88250db2)) (q (w 0x20841ce89c48e77 0x20a4408881d0b32 0x234c2c385d0873b 0xee440c839d0afa) (w 0xbd417c88df156e 0x201439d84c315de 0x1f2403c85fb154a 0x204423380770f26)))) (q (q (q (w 0xdcc29a42f994a2 0x126c3e4807905f2 0x20440ca88250db2 0x1c5c061848285f3) (w 0x255c28d87350eb2 0x13d424f87fd1422 0xacc55f8482873b 0x20145088adb0186)) (q (w 0x1f2426288d101da 0x1b6424f87fd0f26 0x209417c84990196 0x29444088467032a) (w 0x209436c84c5073a 0x146a1cec811032a 0x13fc4ab8a11149e 0x1e4c574881d098a))) (q (q (w 0x126403a89e70186 0xe742fd87c905f2 0x1b6424f87fd08ce 0x29444088195104a) (w 0x182c2a18ae68a6b 0x2ba429a88190a7a 0xe742fd89e70586 0x1b6424f82f90932)) (q (w 0x20442338195104a 0x294403a87930f92 0x20844948a28832b 0x1cca161c1950cba) (w 0x28e430942f98ede 0xa542fd439d832a 0xb0e161839c8a6b 0xb0e16185431041))))) (q (q (q (q (w 0x28a432ec63d15c9 0x1c52161c2c3032a 0x28a40ca46d98ede 0xe541cf8ab28e2b) (w 0x299a399c0990126 0x153c406838911ca 0xb0c40c84c5073a 0x29dc50e819508ae)) (q (w 0xb0e0ca86430e2a 0x20821cec63d0c69 0xcf416742c38586 0x130c55281310e2b) (w 0x64236836f100a 0xf040d980cb11f2 0xf7c49685290916 0x1ccc40687410e3a))) (q (q (w 0xe241c187590efe 0x25643b8876906f6 0x1f243c780790bfe 0x24c044807500ba) (w 0x115c24287c50132 0x137c41484f70a42 0x1cee4dc847a8e67 0xd542318179116d)) (q (w 0x6ec0db86390636 0x29242cb83050a4a 0x200428c857f0bd6 0x18fc53b855312ae) (w 0x1bb426f88291042 0xf84398875d0e82 0xdec3bd87590ede 0x25643b587710eda)))) (q (q (q (w 0x24c044878f0bfe 0x115c3e28099012e 0x209439984a309ee 0x29441618485098a) (w 0x6541d083a3072a 0x1a043a9868c88c7 0x274270807301b6 0x14a4245826711f2)) (q (w 0x1c7423e8523125a 0x1d643bf87130e82 0x1dc43b483830ef6 0x118c2ff89590ed6) (w 0x13dc39984a701ee 0x1f14044878f098a 0x115c24282c3104a 0x208206dc19514a2))) (q (q (w 0xc44151446395aa 0x16c38ec1a30e27 0x20a2338c7790ce2 0x65426f846388c6) (w 0x145a06dc0db1032 0x1002398c523137e 0x2504151473386d6 0x1db647887608e83)) (q (w 0x148a33dc7770cf5 0x23461cf85f312c2 0x226a46fc99d03d9 0x1002472c4f709f2) (w 0xdd625e84bf06ea 0x2982478cad30931 0x11f247cc1a70e82 0x1bc422c84c70e36)))))) (q (q (q (q (q (w 0xa941ba86cd10f2 0x20c44c380c30296 0xc142db85ab0f4e 0x2a7a366ca430b22) (w 0xb4c101882d0366 0x1f343cb882b00a2 0xa9415180c30336 0x1cd43bf87590d92)) (q (w 0xe2454485170e5e 0x16ac47283050d9a 0x18542eb857f0b62 0x242e31f8a430baa) (w 0x18e24b0c3450c71 0x23e4400499d9206 0x19642f688190aa2 0x26e604c80970c82))) (q (q (w 0x30c39c895b0549 0x28444ab87fd0a3a 0x26e42ea8613093e 0x15fc53b881d09f2) (w 0x65431383051486 0x24624dcc641090a 0x11ea3b6c3890eda 0x116426380c3128e)) (q (w 0xe244858891106e 0xa92485c5b1060a 0x242c366496992d2 0x5c40a588ae8d9b) (w 0x1b342338639097a 0x16442ea8613093e 0x26e44868a4304a6 0xe2439d46cd8c82)))) (q (q (q (w 0x54c18c490b834e 0x1b426a49bf8d9a 0x26fe3668153137e 0x130c24c836f0801) (w 0x277c043817102e6 0x26fc23384d10c72 0x26e432084850d9a 0x24342dc85b70b56)) (q (w 0x260e24d89828d9b 0x21ac4dfc45913f5 0x28462ea863493cf 0x1b345248a1f8c26) (w 0x1f92511c6411306 0x28e647287dd0eda 0x120c22c80c31069 0x1cd43ac871708f6))) (q (q (w 0x25a42f947358a2e 0xc1c527c0c312d3 0x219c43c883108b2 0x131447287350712) (w 0x288c366849f0c4e 0x267239ac6411306 0xcfc31b4a239472 0x288c39a4a398b72)) (q (w 0x240432089831372 0x246439687628e6b 0xe2422c847b0e32 0x1b344ce87dd0fca) (w 0x15fc3118a49098a 0x19044c189b90e6a 0x264a366c8e51202 0x25c43664719807e))))) (q (q (q (q (w 0x5cc47846cd95aa 0x240c2dc8087068a 0x119c31c863513be 0x260c4dc84850d9a) (w 0x1b3656a89010c82 0x17ca39ac2d90c29 0xc74158475d8eba 0x240e27b89ec91e3)) (q (w 0x184a20fc41f0899 0x1b418c49198c82 0x7e41f3499380d6 0xcec48741f983f6) (w 0x1cfe495873e933b 0xd22495c50b14a5 0x1ba1a4c34b0102 0x12ec129814b120e))) (q (q (w 0x1ac03485948697 0x26e60eb82ce920f 0xb1a4efc32f05cd 0x1ddc37b49ed83a6) (w 0x2ce0598a9a8def 0xc0c17d814b11b9 0x288e27b852491bb 0x17ea1fcc3f906f1)) (q (w 0xa7456e4a5188ce 0x299e11282fa94a7 0x18ea54dc2750605 0x63c17d4a9f8b76) (w 0x62c0d74aa58322 0x1554250861a8317 0x2a9e11182fa8c37 0x2aa612e825b0561)))) (q (q (q (w 0x145a325c64b0011 0x1c9433b4ab38be2 0x141c2a0467780b6 0x9a413382b0956f) (w 0x2afe123822884d3 0xbea33dc67b00e5 0x162c0374ac5843a 0x1dec3a245898b12)) (q (w 0x1b1e3b786c68e8b 0x1d22026c04d022d 0x119c24847498eb2 0x141c2de85748eb3) (w 0x10e42f74ad387f6 0x161c3124ad78bce 0x2b761fd857a95b7 0x27a2120c2410521))) (q (q (w 0x105439949e9805e 0x6b601681ac8e67 0xe4a0d7c02d035d 0xbc1c64393805e) (w 0xe460178390871b 0x77a0eec03f03b9 0x2540bf41df807e 0x6c601681b082ff)) (q (w 0x3d2148c0970521 0xfc0ed40f5807a 0x3ce01e80f283b7 0x243a078c03d01e1) (w 0xec028490f8082 0x13e01d804e80a3 0xa3a149c0970525 0xac063428f812e))))))) (q (q (q (q (q (q (w 0x113e04c844e818f 0x114a226c0990899 0xec02944538132 0xe3e017838e80a7) (w 0xef21dfc041077d 0x1041e043bd8082 0x114604c84508783 0x29ba4f0c02f13c1)) (q (w 0x18fc53b4a6f8a96 0x2a8e24f8aa294ef 0x90220fc099083d 0x90c0c54241812e) (w 0x12e010804a8317 0x11a121c0910891 0x8402440478042 0x112628589108093))) (q (q (w 0xea21d3c039074d 0xe41d243a98072 0x72601b81c8874b 0x71a0e2c0370389) (w 0xd406f41c7806e 0xa26047828881bf 0x245206ec03501b9 0xa5c4dc49118082)) (q (w 0x2676020899c922b 0x2ad230dc2d70c35 0x11bc57849b988de 0x2ce05880b2956b) (w 0x278a45cc0371171 0x13dc39849e3802a 0x2b9e27c876c8e63 0x22327c64f0011)))) (q (q (q (w 0x195400446538ca6 0x195633a805a8013 0x16a339c67300b5 0x1a04039405b8cf2) (w 0x1ce34180728ceb 0x622053c687014d 0x1ae413541898d42 0x19e637a836684d7)) (q (w 0x17ca1b3c6f306cd 0x1d7c2f946818ec2 0x1a1e3b185f28d07 0x1c822f9c7650be5) (w 0x1cb433c46a18e5a 0x1a6637886988cf3 0x29a35cc6f10dc5 0x1dfc0c440a78de2))) (q (q (w 0x9ae3bf826a8313 0xd9a36ec77b0db9 0x1dec3ae43678ef6 0x1a0e3b786828dc7) (w 0x1ac2351c7770d45 0x1de438346b18ef2 0x19a63b386688de3 0x193a345c7670d15)) (q (w 0x1d4c335464f8ece 0x1afe3a986be8cd7 0x194a379c7530df9 0x1d4c32a46538ea6) (w 0x19d63a986748cab 0x19b2039c72500e5 0x1b9c004466d8dce 0x16e373805a8013))))) (q (q (q (q (w 0x7201ec03d0039 0x1e2400e407f80fe 0xc6018801c8dcf 0x7201dc03b0039) (w 0x10400e403f807e 0x1ee03d801c8083 0x7203ec07d0039 0x1f2400e46f58f8e)) (q (w 0x1c1e3f2801c8dfb 0x72390c7d90039 0x1fa400e47258fa2 0x1d4e3e6801c8e5b) (w 0x723aec7dd0039 0x1fe400e475f8fda 0x1d8e3fa801c8ec3 0x723b2c7d50039))) (q (q (w 0x1fc400e47678fc2 0x460088086803b 0x21a009c013010d 0x1e340434015802a) (w 0x12e019804a810f 0x122023c033008d 0x22c02540498066 0x11e04580468097)) (q (w 0x142024c08b0091 0xa402740518052 0x14e0148052809f 0x62a120c26d0481) (w 0x7c373418b805a 0xc63c5803084db 0x1bd201dc0290075 0x1e4c37e46e78f22)))) (q (q (q (w 0x21e3c980868deb 0x1c8237ec7af0e0d 0x1e6c39247078f46 0x1c963d9872c8e43) (w 0x1d72396c7970ea5 0x1edc3af47538f4e 0x1d7e3e187608ebb 0x1d923b0c7bf0ec5)) (q (w 0x1eac3b347638f3e 0x763dd801c8ecb 0x278a3b3c2c31435 0x69448d476f8a12) (w 0x15d4123857c8eef 0x1dee1fe83788ef3 0x1dfe020803f0a81 0xb223c4c06b0261))) (q (q (w 0x143c00e478d81da 0x35442d47af8a1a 0x3414f47c7906a 0x24c02947c98016) (w 0x17642ef857480a7 0x1f4627c85168f9b 0x13fc51b47d58eba 0x10401e84948fb3)) (q (w 0x1f862c485748fbb 0x1f9611285890aed 0x23720eac1d50a81 0x135c44c47e9844a) (w 0x137c44247ed911e 0x2a823f6c7ed09b2 0x1a6c45a47f1860e 0x1fe627b88868feb)))))) (q (q (q (q (q (w 0x23763b584f70dc5 0x13344f1c38b08f5 0xc34323866f1437 0x13ec27e80c5017e) (w 0x262c37182a70546 0x15fc5384a37928a 0x17cc4ad87f094e3 0x2ba62bf86229543)) (q (w 0x1e02538ca710a3d 0x1a2c33f4aeb8dc6 0x2bce2c1877695e3 0x225a57ac2d50c29) (w 0x1b0c3f84af78c02 0x2bee475888695f3 0x184c16a854910b2 0x20cc43b84a10c2e))) (q (q (w 0x11f423d80c30712 0x180c51b876a95fb 0x212444b8aff834e 0x2c063d687e31026) (w 0x5400880130df9 0x16ec4374815902a 0x2c0e27b84f910da 0x2c1616a84a10c2d)) (q (w 0x2192583c5490c25 0x4744664b09863a 0x2c2e16a8616823b 0x214c493c9270fe1) (w 0x10fc1de4b0d915a 0x30c263847c961f 0x2c4e0a984d49623 0xc3618681a30545)))) (q (q (q (w 0x22da58ac0e90591 0x124a58bc1bb036e 0x1f9c33e4b1981d2 0x13644244b1b902e) (w 0x161402d8750963b 0x19fc34580de963f 0x22d420788d69643 0x131c4fd4b238a36)) (q (w 0x117432349fb88b2 0x1b1c3f84b2588b6 0x27da594c783164f 0x250a595c0c31296) (w 0x17c40d3847508e6 0x21e44c1889488e7 0x1b2c4a884830712 0x250e0d380c3054e))) (q (q (w 0xacc4b1c9630fe1 0xb54065885b0646 0x20d424f86170926 0x136422a84731286) (w 0xc8c3758a0888e7 0x1f8c3d684ed146e 0x11cc0d384d91026 0x22d4051864a9287)) (q (w 0x9a417384fb09fa 0x231c36d875b0566 0xc8c3f883070d86 0x185c16a885b1586) (w 0x250c5958835093e 0x138c27281a708e6 0x136440987e30f5a 0x1a56380869488e7))))) (q (q (q (q (w 0x2ca426c8473112d 0x17c423b851a88e7 0x2c04596c2a71287 0x262c4c485fd034e) (w 0x235a580c6030ed6 0x2c02597c4cf099a 0x1fb458e847309b2 0x22842a188aa88e7)) (q (w 0x1b0c3ad84f71603 0x20fc24f86130fe2 0x116442981a71656 0x101c2794b1d898e) (w 0x2c7457f88ac9663 0x209c429889908b2 0x1fb423987c10fee 0x2bfe35c878688e7))) (q (q (w 0x278a58ec5a90a71 0x163431249e38996 0x188c1a584bc9667 0x98c4b9434b8c4e) (w 0x2cd60d3851e92e7 0x2c8a59bc1a712b9 0x69c27b8a610b4a 0x15962c085649647)) (q (w 0xfa59cc09f023d 0x1fd259dc0150022 0xd4c04f811f04b2 0xc1c17382e5054a) (w 0x1b743c186c70646 0x1fd63c386610f02 0xc3c59ec0c50549 0x2d0622b8682967f)))) (q (q (q (w 0x47c34f86bf0511 0xb9c1528071013e 0xc8c18387f506a6 0x1e1c33087810dba) (w 0x1c63c186c7167e 0xc1c3fac17906a9 0x2d0c0d480709687 0x1f3c3ff84ab0546)) (q (w 0x1e0c36383070646 0x18c25a2c7870cc2 0x1ffc255832300e2 0x238c11684e50f9e) (w 0x137c42384670696 0x15da038c8010f36 0x16345a3c50f0436 0x10ec1b784010fba))) (q (q (w 0x39c07181310986 0x119c24f84930922 0x29144c782a49693 0x2d24415898f8186) (w 0x1c42cb862f060e 0x238c26984d105c2 0x137c42384670696 0x1a0a038c8010f36)) (q (w 0xf9a282c45b0a0a 0x12845834b4b8936 0x2d3e0d38070969b 0x1e0c5a8c6c71409) (w 0x2d560618ae096a7 0x2b0a5abc4f91111 0x222a5a7cb4f16a6 0x2d26032883b1692))))))))) (q (q (q (q (q (q (q (q (w 0x248e08f89230425 0x17c16183190c4d 0x126c5834b5380ba 0x147e1c4851e960f) (w 0x11545acc8e50eb5 0x113421a84c30af2 0x179c2f585430a9e 0x2d265228b4896b7)) (q (w 0x2d225aec5070aed 0xb9c08c8b5b0b2e 0x92c12286db0dd6 0xa8c18c86c31316) (w 0x188c182899309a6 0xb845a985970c4a 0x1ecc24f899096b7 0x2d7e4c387ab0f2e))) (q (q (w 0x2d7c3dd8b4911c5 0x134c1838a4511f2 0x15fc2cb82e109a2 0xd542768afc9693) (w 0x254425e845508ce 0x1b0c3658119118e 0x189c18282a305ce 0x2d4436f86ed1692)) (q (w 0x2d4c26f862f16b6 0x1c45a781a705c2 0x1ff4551881080e3 0x2fc4b94aa3900a) (w 0x2cfc15282e705ca 0x1394271898b0dba 0x2d1430186310ed6 0x1f3c4288323060e)))) (q (q (q (w 0x84a57ec4ab0ffe 0x1a7c32786b50a0a 0x47c3f98b458d3a 0xa140c280bf0bfe) (w 0xb9c17282a3054a 0xc8c1838b4306a6 0x19843c086dd1302 0xc3459f892f0f0e)) (q (w 0xb925a4c7830d8e 0x2d3e36e82e712e6 0x1fec3e586030ed6 0x2bc406e4b51907a) (w 0x1b42578c2b304d2 0x1fcc4118af1169e 0x2d3e59f82a5017e 0xacc57880a305cd))) (q (q (w 0x2d3c36188c70db6 0x2bf25a7c7f31046 0x11325a9c071034e 0x3a4201843513b2) (w 0x119c431866f0986 0x22345a785eb0cf6 0x22a43de87f3107a 0x23414182870c06)) (q (w 0xd4c08c813704c6 0x1bac17382e506aa 0x256c4c586db0eea 0x13945a982a30d86) (w 0x18c42cb84df09c6 0x12ac0388afd1692 0x27661918307131e 0x4642c385911495))))) (q (q (q (q (w 0xb9c45483b90776 0x119c07486db0932 0x2d3c43186c3113e 0x1fc447c883d111a) (w 0x263c4ec857f166e 0x2d2419183070c62 0x137c27184e50956 0x11ea038c07115fa)) (q (w 0x27c21c0c45b0702 0x28da4ecc45d017e 0x262c4c481a7165a 0x193a51bc6030ed6) (w 0x19bc597838113b2 0x2bf633d867f116a 0x19bc597838b0905 0x2bf25a9c67b116a))) (q (q (w 0x2bf6301876b128a 0x2d6e12f826703d5 0x270e1c489c308f5 0x7c25afc4f91149) (w 0x2cea5b0c08b011e 0x12525b1c1d70776 0x268a5b2c49d0766 0x3a45b24b67872a)) (q (w 0x1954266838096d3 0x1a7634e869f0c9e 0x28da5b5c11f05cd 0x28de41387f70f82) (w 0x22aa5b6c49f1615 0x26144ee88831306 0x30c0be82a50d96 0xc744328b6d107e)))) (q (q (q (w 0x1d6c51f4b6f860e 0xe2453889c2947f 0x1b2436588ef12a2 0x220c0d383070546) (w 0x29c616a86170942 0x28dc456831d10ca 0xa1c3374b7190a6 0x1a9c26784cd0cf6)) (q (w 0x25443758a5d09ba 0xc8415286cb1316 0x20fc0618307063e 0x1f045b7888f16e2) (w 0x28dc45688270fee 0x115c447431f90a6 0xac40de8b008643 0x21943f886c3118e))) (q (q (w 0x2c0624f8b6d0c26 0x4dc143869d023d 0xd541a980d7036a 0xacc15882e71686) (w 0x231c36d89510dd6 0xc1c36186cb1316 0x223c53888650fe2 0x1fdc3e084ab1602)) (q (w 0x214c51b88ad104e 0xc1c4c7469d863e 0xc7c34e883f146f 0x1240f6407180e2) (w 0x191c18fc669036e 0x31405f866f0ce6 0x1c603884728d3b 0x89a239c6d11599)))))) (q (q (q (q (q (w 0x13c44ee418f831e 0x30c02283891386 0x2544364870111de 0x192a278c6cb130a) (w 0x27dc538c45b08ba 0x13f448b4acd965e 0x19bc1c0864a922f 0x30606080bb1603)) (q (w 0x2cbc0608a7113e1 0x694060c67b116a 0xe24538895896df 0x2dce2a2899696e3) (w 0x192a5bac3890795 0xe2c1c1866f017a 0x2cbc53889f108f6 0x22d205ec67b116a))) (q (q (w 0x29c2580c67b1602 0x13dc5444b778342 0x117405f847c96f3 0x2cfc59c82a496f7) (w 0x2df624f8b189673 0x3141544b7f88ce 0x2e0634f811e8553 0x44a5c1c19d1199)) (q (w 0x166444f4b8581d2 0x2e2630187f2970f 0x1c825c5c0130ec1 0x1a6c08f4b8d8026) (w 0x59c26e88b4971f 0x11141cd83cc9723 0x584051811e8737 0x2e4e2338b6882c3)))) (q (q (q (w 0x23225cac4130899 0xcc445a4b97837a 0x23ec59f43338666 0x2e4c3f34b998c06) (w 0x84c1e687d90fb6 0x401980370fbe 0x23dc35a86750072 0x47c3b8869f0e02)) (q (w 0x625589d90c02 0x47c59c894916f5 0x43f988b50d36 0xb9c142828709de) (w 0xc1c1a9835505ca 0x137c27184e50956 0x2d42000c6ed0dbe 0x441e89d9060e))) (q (q (w 0x627184e50956 0x12741df8b5d0801 0x1874268836f0876 0x12f426184930932) (w 0x82c08c846701d2 0xb94173883d111a 0x1b7c000830f1732 0x6593859709be)) (q (w 0x13ca277c4671631 0x24404688230cb6 0x1c419186310002 0x8c41318b008003) (w 0x281459f82e5030a 0x1dac4a2898b0dba 0x18c418389d90c06 0x1ffc27284e30646))))) (q (q (q (q (w 0x442887cf0f32 0x196e4c58a7c8003 0x30c35ac6030ed6 0x2d461918a3694fb) (w 0xc1c5a740018002 0x249c431832f117e 0x137c27184e50956 0x218c1978a36969f)) (q (w 0x29c253ecb4f14fa 0x27dc45a82a70306 0x2bc415882690186 0x1da44a2898b118e) (w 0xcbc45f89d90ed6 0x1f3c42888410c06 0x137c53e87ff0f32 0x600084e509c6))) (q (q (w 0xb9c36d86e906a9 0x12f408c8323060e 0x1314493888d08ce 0x22d236dc4ed09be) (w 0xb9c1198263165e 0x25f436f423385d6 0x139419186310466 0x1f3c3cc87ff09c6)) (q (w 0x211c23384bd0232 0x131426f86db10a2 0x249c44b40018002 0x436dc4d91092) (w 0x2fc0b189728003 0x1e6615282e705ca 0xdc0f6c1a703d9 0x82c17248bf8066)))) (q (q (q (w 0x25ce1918a0a924f 0xa642fd497d8cc2 0x12ac5a44a7d88de 0x1b6c000893d10a2) (w 0x133c0628a5c8003 0xda41e8838c8db7 0x2d2626c8894871b 0x12ea45ec49b1179)) (q (w 0x2d762ba8b4f8c3a 0x2c9e59386ed12e5 0x262c36e8b3f0f31 0x2dfc24f886108e6) (w 0x18c44bd888b08ce 0x20ec191830709be 0x2e6625587ef103e 0x27c0ce8b451671))) (q (q (w 0xb9c172830d050a 0x2d0c1a982a50546 0x1fbc3dc8323060e 0x1e1c36e86610d8e) (w 0x2c9c5cc87830f02 0x6763218b490956 0x1c2593c549132d 0x18c20cec001033a)) (q (w 0x198c59f87990f0e 0x11cc159898b0dba 0x2dfc24988410196 0x119c51b882b093e) (w 0x138c26f8849108e 0x1f3c191830709b2 0x6000819d0ffe 0x20ec44a8b7f1115))))))) (q (q (q (q (q (q (w 0x13dc450419d90c2 0x21060008b0c88e7 0x2c36105811905d1 0x22aa59cc6690ce5) (w 0x1c44208b438c86 0x6dc29240718002 0x8cc4f848418a06 0x2bc422e809d0146)) (q (w 0x5f41ac42338566 0x2e66061847e968b 0xaa246ac8d50cdd 0x13fc37142a9861e) (w 0xe401a848a9737 0x2d860d38b60973b 0x245a5cfc8ef0d01 0x252423f4917817e))) (q (q (w 0x2e8e0228b749743 0x1a1a5d2c2530631 0x8c41094ba792a2 0x23ec1524ba9830a) (w 0x2eae06188fb8c06 0x202a5d4cba905c9 0x2eb6048808b079e 0xf25d7c5a90a75)) (q (w 0xa925d8c013002a 0xb4c10240b98172 0xe5c2454bb383a6 0x99415a439788c2) (w 0x59c45a44618566 0x5bc0784bb5885e 0x2ee62e2863a976f 0x2526152894908f9)))) (q (q (q (w 0x2eee01c88d71769 0x2c725dec4fd0dc5 0x6844654b1d8a0e 0x2e7e5cf85169197) (w 0x8425dfc6c70545 0x14925e0c261030e 0x9141814bc3923e 0x23a43684bc585fa)) (q (w 0x1b8c36848e98566 0x30c4a3847e978f 0x49c2604bc988ae 0x2c4622c8b109797) (w 0x22da5e3cbc70565 0x14a21d1c3a10746 0x293238fc48b0e3e 0x5b40864a4d8352))) (q (q (w 0x18e413f834702e6 0x18f40158029073a 0x2f3e0b68638979b 0x12f25e8c4df0f85) (w 0x2f4e2fc817f02d2 0x23325eac4df0f55 0x2f5e1c588cd8706 0x2dec0d481a1018a)) (q (w 0x1c845bc87a697b3 0x150c2a8854f0e4a 0x2de6007800d0016 0x130a5edc5550c31) (w 0x21c4578bdd887a 0x18c03387c9068a 0x9fc2fc879300ca 0x1f261ce863d0c72))))) (q (q (q (q (w 0xd0417a8bdd010d 0xe7431c827f0f92 0x135c3e186fd0c7a 0x3c006800b09be) (w 0x16ec31b47c98bf2 0x44c0b5817e915f 0x1f243d5416b822e 0x2f762f8847e8f93)) (q (w 0x2e1601580291709 0x34007854f0039 0xb5c30b4bdf8016 0xa925f1c49f17c3) (w 0x1ce44a8895b1376 0x6f45e149bb8e6e 0x1edc3cf872f0b32 0x69c2c38295126a))) (q (q (w 0x1c84312870709ee 0x1f0c18283070e4a 0x1b345bc85430aa2 0x2c006800f0f76) (w 0x2f7c3d387c90712 0xa9c2f88ba09787 0x2e860d38389123a 0x161c3ea4bdf8f4e)) (q (w 0x263c18286250afe 0x1e7c36687c30652 0x26ec5ef879b05a6 0x1cb406187a70712) (w 0x3c005800d093e 0x18543e486130936 0x2c006801d1786 0x190c00e47c9801e)))) (q (q (q (w 0x3400787c90fab 0x13c415347c98016 0x13f432344f1834e 0x39c0bf49bb89f6) (w 0xac01481170226 0x16d40ed411380c6 0x21a08bc5390a7a 0xd525e1c5b90b6e)) (q (w 0x132c0b04be592fe 0x22d446b8b010d36 0x61c0518137045e 0xd541a9816304c6) (w 0x18c44bd82b10566 0x231c33089df05ca 0x1dd44a286dd1276 0x7c301876b0ed2))) (q (q (w 0x1f243b087910f16 0x28e007800d0016 0x32c09bc1770219 0x231c33082b306aa) (w 0xca430187690eea 0x1f243b0802b0052 0x586007800d0016 0x58c3cc84af1601)) (q (w 0x2fc0c2823504c6 0xb9c318897b06a6 0xa941518b3f05ca 0x262c36e893b0cc2) (w 0x1dac3b48775128a 0x1e443c5801f0c06 0x3400587c90ec2 0x1e8c0b1c323001e)))))) (q (q (q (q (q (w 0x1e5c0b08763052a 0x2c3e487611756 0x5aa0b0c00f001a 0x5ae031802b0052) (w 0xd54257c31b0c71 0x1e7a4efc1770997 0x18e418d82c10566 0x19844ef810d0196)) (q (w 0x180c3b48775118e 0x1f243b0802b0052 0x277e007800d0016 0x1f0a5e7cbcf02fd) (w 0x1cb24efc16113be 0x1f243b089df1756 0x277e006800b001e 0x21c5f3c3410c71))) (q (q (w 0x29025f4ca391202 0x2dcc3d94beb834e 0x28543a987650b2e 0x24ec4fa84570c62) (w 0x1dac3b489890dc6 0x3400584f90bee 0x1f0c3008329001e 0x161c3cf87b717d2)) (q (w 0x1c1c31282950afe 0x1d844ef8305060e 0x3c006800b0f92 0x2fa62ff876093bf) (w 0x3c006800b0f92 0x29660d38a5897db 0x2dca5f7c5b70c69 0x11e41534bf18b52)))) (q (q (q (w 0x1eac06b83a297e7 0x126454381c30566 0xc6c15b81730f3e 0x149429183950c72) (w 0x1dc43b488f7118e 0x1edc27f81570c02 0x16dc2d58725010e 0x1e2c00f85b10b72)) (q (w 0x1f243b085f90f22 0x277c007800d0016 0x12643b242b78b2e 0xca415980cb0912) (w 0x3c006800b0bf2 0x1e7a1d1c395118e 0x2b0c3838295138a 0x1f0c2cb87691276))) (q (q (w 0x3c006800b056e 0x2c3e487610c02 0x1e7a15bc00f001a 0x1ede0d982b912ea) (w 0xa0c1a9830515b5 0x1d740de879b0406 0xb41948a150562 0x1dd4330893b0052)) (q (w 0x231c3db853b0e4a 0x17dc4ef8bed0ed2 0x3c005800d056e 0x2cfc22c8798942b) (w 0xc8c561897b0dc6 0x1d8c14a87a3060e 0x14ec39284f7142a 0xadc2fb87910f16))))) (q (q (q (q (w 0x24ec3b586dd1316 0x2fb43b488c70f6e 0x277c007800d0016 0x2eac16887968f6f) (w 0x1e8c18387f10f36 0x2c3e48761052a 0xf1a50ac00f001a 0x15fc2f584430746)) (q (w 0x1c941c484f70a2e 0x7fc2a985470f4e 0x3400587c905b6 0x1e7c15b89df001e) (w 0x262c4c487b7142a 0x1da43b887010ed6 0x1f0a0ffc9df17da 0x7fe15b81ff0c6a))) (q (q (w 0x7fa15bc2230aed 0x9a431843a38c7e 0x250c3ad4443866a 0x3045a984fd0306) (w 0x8cc13483090616 0x1e2c00f82b10146 0x1b744a289890f22 0xc8c27284df0ed6)) (q (w 0xe8c3e1893b1586 0x1d843018769118e 0x2c006800f0f92 0x285418381608147) (w 0x1f0c27180a30ec6 0x180c3b5898b0746 0x3400787c90ec2 0xc445a940a38016)))) (q (q (q (w 0x9a45d580c30626 0x139426f863115e2 0x1e443c5801f09c6 0x2dec3b488c71276) (w 0x180c3b58945098a 0x1e7c19487c90ec2 0x3c0518707052a 0xe8c3e1800b001a)) (q (w 0x5860d487128147 0xa543d1830702c5 0x22d20b1c3a30f86 0x1394318897b04d2) (w 0x1e443c5801f0c96 0x180c3b488c71276 0x1e7c19487c90ec2 0x2c006800f02c6))) (q (q (w 0x1d6a2f5c3a30f86 0x180c3b4845b09f6 0x3400587c90ec2 0x177429d4713801e) (w 0x1e6c3d985470406 0xa401681b50382 0x231c15881b30bee 0x1f243b086030ed2)) (q (w 0x3c0b1879f0652 0x1f0c0ff800b001a 0x2f4c08741ff8746 0x131c3a986fd093a) (w 0x11fc4f887970712 0x35c04e80cd0eca 0x1c4c0ff85eb08ba 0x1e7c19482b30196)))))))) (q (q (q (q (q (q (q (w 0x251446380a302c6 0x1f0c301876b0ed2 0x18c01580290746 0x3400587c90ec2) (w 0x59445a40a3801e 0x171c043416391ae 0xe8e0d082a683ff 0x13dc3ae85bb0f65)) (q (w 0x3c006800b09f2 0x3c051801c8bbb 0x297a051c00d0016 0x153410145eb8afe) (w 0x70c148879b0f66 0xa401682570372 0xd52389c1b300ca 0x1f260bd87b78626))) (q (q (w 0x29724efc49d0925 0x297250ac1450282 0x28541aa813f0276 0xd6409e8352827f) (w 0x18c44bd8232827b 0x24ec46384df09ca 0x180c3b587690dba 0xcbc3c8878b003e)) (q (w 0x2aa4134826a8467 0x19ec0c18185066a 0x1e443c5801f164a 0x29ec245426b918e) (w 0x10241e343358c06 0x167c33d4387870e 0x28560ed85408813 0x145a278c0c309e1)))) (q (q (q (w 0x251c4fc4a5f95d2 0xc445dd49478186 0x122c26684cf15b7 0x27e415282b308c2) (w 0x25144c588c71382 0x115c07e86910d1e 0x5f43c8801f0186 0x1f0a574c79f01aa)) (q (w 0x2f4e18d832911b6 0x3f434788c70566 0x2fb6061817d0f3e 0x725e9cbd30f3d) (w 0x184c16c8bf58aa2 0x3c00680f70c2e 0x26c437e4bf78016 0x2fb406589b189b2))) (q (q (w 0x1d945fb863d0f86 0x2c007800d15d2 0x3400587d497ef 0x9ac28e47d5801e) (w 0x111c3ad88ef0cde 0x1ca43888717088a 0x17ec27a838915c2 0x131426a857f08ce)) (q (w 0xc4c3ea86270c4a 0x263c06883050622 0x18c00f806717da 0x5f43cf80a30f22) (w 0x126c3d38bd30186 0x34574876517ee 0x1262135c00b001e 0x18e41a0890f01e2))))) (q (q (q (q (w 0x189c26a84670c6a 0x263c51b83050e0e 0x2f4c13587c30c7a 0x19c0058ae90eca) (w 0x1e4c031800f001a 0x109c555426b81ee 0x119c45a84bb0c76 0xc4437e88d705f6)) (q (w 0x13342678765060a 0x13145748bab098e 0x1e443c5801f00ce 0xc6c13587610146) (w 0xca43e18327064a 0x3c3cf831d0e0e 0x13a2213c00b001a 0x251457489f708b2))) (q (q (w 0x19d439183290ed6 0x1dcc39584f30852 0x1d84213817d0c06 0x3c006800b04d6) (w 0xc943c8878b064e 0x30c08044278f3e 0x80439081e70853 0xac41ac81b30506)) (q (w 0x231c4c28661084e 0x180c3b487730eea 0xb74014802d02fa 0x9ac3b0879f01ee) (w 0x79e007800d0016 0x192a135c4ff0d0d 0xbf438342dd872e 0xacc0b9831d072f)))) (q (q (q (w 0x2c06580f502de 0x1214051800f001a 0x170411444278f3e 0x2822274c279010e) (w 0x5dc0874723863a 0xabc0c182dc9413 0x2cf216ec78b003e 0x68c5c14aab8626)) (q (w 0x1e443c5801f0347 0x2cf6114830095d3 0x2f4e111833f0605 0x17ea5f6c27f069d) (w 0x180c3df86130a5a 0x13a431d4bf78146 0xc6c18e870705f6 0x194007800d0016))) (q (q (w 0x7fa274c79f0146 0x60c5b841ff8b8a 0x231c34482a30562 0x1dac3b480dd1316) (w 0x1d843d3860313b2 0x32c087849f093a 0x3c006801f0016 0x1e5c3c5802b0052)) (q (w 0xd540bc848503ce 0x1b3400e4b718f3e 0x2fa4007800d0016 0x3400586630eea) (w 0x1a2406e4bf9801e 0x8d404e8179165e 0xa941aa835316e2 0x1dd44c586610546)))))) (q (q (q (q (q (w 0x127c3b086030ed6 0x2fe415980cb021e 0x3c006801f0016 0x1e7c3c8802b0052) (w 0x2fe624281e70f2e 0x725fdc42f0a45 0xc6c31c8bfd8c7e 0x3c006800b17f2)) (q (w 0xea25ffc06302fe 0x192c1e481c1085e 0x111c1c28381008e 0x2cbc46b866b0de6) (w 0x7c06e86890d1a 0x276426d87910f16 0x1c043b58945098e 0x11a1e4c6030ee2))) (q (q (w 0xf2c223866b9672 0x12641ca8389078e 0x7841e486fd08ce 0x43424e82db0f4e) (w 0xacc15880cb021e 0x1dc43b48701118e 0x7c00585fd0c06 0xac014800f001a)) (q (w 0x1e5c242879f0f22 0xb6e189831103ce 0x189c487875909a9 0x127c31e839d0c72) (w 0xc1427482db0f7e 0x5fc3c9806717fe 0x19e0f3879700c6 0x2bc216dc2230605)))) (q (q (q (w 0x231c272863112f6 0x180c4ec87691276 0x34005849f0ec2 0x1e5c3c8878b001e) (w 0x190c5fb43c9890a 0x13a62cc87b30f76 0x1c940d389431241 0x1b8c274875d0a0e)) (q (w 0x124439084f5072a 0x3400582d70bf6 0x1f0c3cf80a3001e 0x26240f387970226) (w 0x136437e846717d2 0x198c3c187750c62 0x32c15986d10da6 0x1e5c0158029021e))) (q (q (w 0xca4031817f03ce 0x3c3cf80670f86 0x2cba089c00b001a 0xd5445a84e98622) (w 0x18c44bd84ed04d2 0x24ec463866109ca 0x1d8430187690eea 0x2c089849f0792)) (q (w 0x1e2c007800d003e 0xca40f387970f22 0x19e3cf80670f86 0x2cbc089c3110549) (w 0x7c57888b5017e 0xca40f387910f16 0x231c134876b1316 0x25ec1e4879f0ed2))))) (q (q (q (q (w 0x12140f384e50c62 0x1da449d879f0652 0x3c00689b08793 0x1e5c03380e70016) (w 0xc141cb46f383ce 0x3400583550e46 0xe5e3cf80a3001e 0x2c3c9c63d17d1)) (q (w 0x1e4a4a1c00f001a 0x3c00686ed1302 0x1bcc3e186390016 0xa4015810f02da) (w 0x19c0f3879701ce 0x23dc4d187248f27 0x250c11487710b76 0x1e4c39187070606))) (q (q (w 0x1f0c31c863b0b2e 0x5a424b83950de6 0x2c087817702da 0xac014800f001a) (w 0x2043cf80a300ca 0x79c3cb806701ce 0x340058bfc8de7 0x2cbc3444793801e)) (q (w 0x5dc06e823516e2 0x7c1cb82b306a6 0x231c0ab84850f22 0xa8c3ba86610ed2) (w 0x1dac4c582a5017e 0x1bcc24f87610c06 0x1e7c007800d0016 0x26c60f3879700ce)))) (q (q (q (w 0xca43e187930c71 0x28c17e83051362 0xf243e147938f3e 0x1d8430187930682) (w 0x3400586f3093e 0x79c3cb8067001e 0x4b44fd86fc8793 0x251424e87a70792)) (q (w 0x1d8403386030ed6 0x79c3cb86f3093e 0x19e007800d0016 0x1c8c3e1817717f1) (w 0x1e8c18e83070466 0x180c3ba866100ce 0x2c379849f0ec2 0x1e5c3cf800f001a))) (q (q (w 0x137457e406783ce 0xd4c11a8aa90467 0x3400f800b0ec2 0x19843c8878b001e) (w 0x60c06c8aab0eea 0xc743b488c70562 0x262c15180670f56 0x8d63cf83070ed6)) (q (w 0x6e40f2839b1601 0x189c39084c5061a 0x2c5e6863d05ae 0x1e2c007800d003e) (w 0xc640f387970f22 0x1eac032806305c2 0xa9405f8aab00ce 0x1e7c18382a30306))))))) (q (q (q (q (q (w 0xac411a84a10f4e 0x262c38088c701b2 0x1dac3b88769128a 0x19c3d581e70f2e) (w 0x14ea11ac79f063a 0x1ecc54485dd09ea 0x184416b8721037a 0x2c15881b3179a)) (q (w 0xc74170800f001a 0x12843d383070f3e 0x1e5c11a86030f7e 0xdf4574430d83ce) (w 0x1c8426289f3070a 0x2f3431e82d70c4e 0x2aac15182a5017e 0xc3436889451316))) (q (q (w 0x180c3df84a10f4e 0x3c006800b046a 0xc6418381e70f2e 0x1eac032806305c2) (w 0x109c087423580ce 0x2f943b48177118e 0x1e5c01580290c06 0xc7403387ab03ce)) (q (w 0xb8418c83070f3e 0x72186c06500c6 0xc1c31e861316f2 0x2c11a830d0f7e) (w 0x2f9211ac00f001a 0xe5a186c31302f6 0x5dc0bf816d02d2 0x29e05f80a682d3)))) (q (q (q (w 0x7c15284e914b9 0x1194151437d8f22 0x7c2768b2f0622 0x22e41d343978f22) (w 0x29c1cb89f306be 0x1a6c33f81210df6 0x122c26b8b9109ba 0x1e443c5801f056a)) (q (w 0x1dd433089c1128a 0x115c3b488c701b2 0x180c3b5898b1556 0x29e3cf80670f56) (w 0x14a428183610c95 0xc0a090c78b003e 0x171c2dd812d0452 0x4843d9863b03fe))) (q (q (w 0x2e4437e839713e6 0x3400584d70912 0x1e443c58065001e 0x1dac4c589450146) (w 0x1dd4330877111ee 0xabc090c31b0c06 0x1c1c05382af81ae 0x340058761046a)) (q (w 0xf0c3cf87ab001e 0xa8a1b0c0670946 0x8ca1cdc3110ca2 0x8ce3c8878b003e) (w 0x904148833f05f5 0xc142a6820315aa 0x60c0e082a30f66 0xac40d9839b0466))))) (q (w 0x194014802d06c2 0x198411a87070146 0x1da446380d90eea 0x1dac4c58aab0946) (w 0x3400587610c06 0x1e7c03387ab001e 0x2338f36 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139649252057147),(4,15089733908562725355524),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,131954415779986),(24,106663500726279),(29,106663500726409),(30,873787398286360708),(31,873790147803627652),(32,896322989347455108),(35,145138219417609),(36,145140366901257),(37,145140367032329),(38,65289410679062857581273236),(39,92369178460297),(40,109961364504713),(41,13423149193),(45,15089778950057228369924),(51,14429896837),(56,17047027771),(57,14942214005766452543494),(61,873787398823231620),(62,873794545850138756),(63,932351786366419076),(67,113261375897733),(81,1466501),(83,450650375547816966132731330582),(89,128658296758419),(92,169328817414163),(94,56494644185553516849444606166612099076),(96,462804125168054410030650213721834789060612),(99,10470203538),(100,128657424294033),(108,170430141227039),(109,1810577),(110,10256777031044749778962),(111,10256777044239291965458),(120,819742003801809042),(121,963857191877664914),(122,963870386419851410),(137,20669898772),(139,596757225156504625426975752354),(142,123875410563966681466545386598760192196612),(144,42372935505568699977149844731432460306),(155,6789090952341407989793),(158,175926021586973),(159,1531399801005391901),(176,2523181),(177,1582216129875072036029827240738820),(180,11806735950827450572862),(181,118759605084293),(191,10805821596),(196,15237451980739866558499),(197,1400997),(199,837765199746654375),(202,14832246870),(206,9187559462101720678424),(209,1541626550355567458638367574507524),(214,11275640994),(215,11544076450),(216,11544101029),(226,10846928735012546469922),(227,10847144907794660253730),(228,10847144912193109426215),(234,8781690634857772081315),(237,819750800968704162),(238,1035923583082487970),(239,1035927981531652258),(243,12214902809),(244,84626615338611193600483348),(246,162730472685576),(252,65289669010055928265121957),(255,1148549312122437765),(281,77078171562874353448501288),(282,140199947444283),(285,175926021562405),(288,16107577515),(289,1513254010252525640),(308,170431751839791),(309,235302669836370),(310,106663500726277),(324,1369121227842879528),(327,97318457409704),(328,131953275027628),(329,131953275011240),(340,169328750395421),(343,5172477478707116696429425009737751),(347,8781713157805590405295),(353,16711917713),(365,8670825501388973662362),(366,65305262206336788407680674881234837522),(380,3449189),(390,8120680477),(399,983013855503596981728575774744),(400,139652339056723),(409,118479416146543790858043398),(410,544983389171138582),(420,139650796044470),(421,9445723878067929219204),(435,126034132625999394608021571),(442,8634067138824441004186),(446,14500672235142730407956),(448,186923151368259),(451,1477231810236194886),(454,128106796474565),(455,13423386818),(456,13691822274),(457,13691846853),(459,1770090596087668829),(461,175942530482221),(462,17114800366),(465,20669816852),(466,12027664488512367419458),(468,12027736550504854511682),(478,963883583378350274),(479,1035941177416278210),(480,1035945575865442498),(508,71032730776550515221758147),(516,963155738054457713162245505030),(527,130306155331784),(532,153933775577096),(545,1720545490481111087),(548,1121523314097201315),(550,114912791199944),(551,131955422773452),(552,131955422773448),(553,131955422757064),(560,170427993677846),(561,15503335550),(562,175924880646176),(568,119861130453155),(569,139653412798563),(599,17181958207),(613,1441292635360165920),(631,986407080079843481),(632,4899282969),(642,28253708355),(655,195720318099492),(659,170435510526007),(666,124258908332215),(690,13355938164155175510058),(708,8892398125842777112708),(710,1067482314773233796),(745,77380440019383342121746608),(757,14764843069),(761,28991832146),(781,1153058407294771353),(803,14351864145614343290884),(804,990907380299604095),(805,14499438098204019703812),(806,140204444582108),(807,14647012050793696116740),(809,14794586003383372529668),(810,14794631044877875544068),(811,15089787958356128956422),(812,1121528814340202641),(813,27984732180),(814,140204444573927),(815,8053252101),(816,3547457),(817,3547447),(820,3252489),(821,188180185631259202587132502020),(822,3350793),(823,14315015698961427202052),(824,118788325313782835046383620),(825,14610163604140780027908),(826,14794640053176776130566),(827,14942204997467551956996),(828,129660910084843282132140099),(829,14351918195407746891782),(830,1582216129875072045039775274549252),(831,14610172612439680614406),(832,28454961234),(833,28253634642),(834,991237),(835,28723396690),(837,3252503),(841,3449113),(842,2695449),(843,8670992152169519866010),(844,3547417),(846,27038928882457232248535300587749578342955208458244),(848,3514711),(849,3186983),(850,10883876259756947587076),(851,175925887369241),(854,3481897),(855,3547433),(856,3219755),(858,8120508436),(860,3547451),(863,3285297),(866,2531625),(867,3449141),(870,140204444623063),(871,227053312335894),(873,3449143),(876,3449173),(877,22817726493),(878,3416379),(881,27985199186),(883,106663500726289),(887,210560637960224),(888,3219787),(890,106663500726417),(891,3187015),(893,3252551),(894,981891382267494490),(896,3481929),(898,3187019),(899,873800593164091450),(905,8855342452026900865063),(906,9408681751339450286230),(908,927846537807249552),(910,20669898793),(911,31133455808773400576704534),(912,873790697559441448),(913,175925820317728),(914,1035934577795940454),(916,414375150746861588),(917,3514721),(918,873787398353469464),(920,495455339551440964),(921,128656686538949),(922,9445854489602069692568),(925,441403346520670244),(927,197370860912702),(928,23958356004),(929,3383659),(930,3416427),(932,3481963),(937,900826588974825544),(938,274854729019061305799199555590),(940,120411020517574),(941,27716763730),(942,1053948976305422442),(943,1144020968852832382),(944,1116999371088609400),(945,873798394140835894),(946,963876983758012502),(947,136905372827793),(950,59380205314121),(951,72846340961481333518287016),(955,1603340847884378153),(956,1071985919098699949),(957,71032730817084561135534275),(958,195719646969897),(959,71939609680752668994322564),(964,923340188796805266),(966,7932955736791659724947),(972,427445830382106748159853238012572407562246),(974,1121523864993988761),(983,131957167775890),(987,175926021455901),(995,8043600154838470156311),(996,21475344413),(998,9482711950605160300746),(1000,195720318378052),(1002,17249017989),(1004,1612358492768493606),(1006,65289927305004255789858948),(1008,596759038692808002157692452996),(1010,4888650044971483086125671260487812),(1012,4827795385798881102874204188049540),(1014,17047437526),(1016,20670013481),(1018,175926021685279),(1020,126458199302230),(1034,981897980142665818),(1056,1612349146650714147),(1111,1153061708111863998),(1112,8560329705973257412771),(1113,8120975442),(1114,14462598659850004201478),(1115,1582191371073917402547305542893572),(1116,2089281327771555914135819929124868),(1117,68312389428000567644946627),(1118,1121523315238387913),(1119,19864559623),(1120,1058466873409683663),(1121,66527366266918),(1122,2941049),(1123,3383607),(1124,66524614680614),(1125,188186834612586615306801168388),(1126,1541633978902386855166546592972804),(1127,1541626551262151111359699806633988),(1128,4058747620859629420617),(1129,1062978719374139562),(1130,1541626551262151142886546465669124),(1131,14499483139698522718212),(1132,170982581846078),(1133,17114800318),(1134,25300885586),(1135,1607807609510068232),(1136,8744815140767158894724),(1137,995415925716025476),(1138,15705358435),(1139,129208120131762),(1140,279256165936971796),(1141,1396172513494884393),(1142,1396163717401862169),(1143,3481957),(1144,170428262178854),(1145,990912328639144083),(1146,140203705983135),(1147,3481959),(1148,59380540604457),(1149,8120664084),(1150,3088741),(1151,17114734830),(1152,17114734799),(1153,486445390779531337),(1154,7010609527555657932954),(1155,131957302050973),(1156,1630363545428901930),(1157,441403346520711209),(1158,140204444623086),(1159,1076469725167599760),(1160,9408915964909761839248),(1161,1071985917487964323),(1162,1040435979809480854),(1163,1769969080791515140),(1164,1148554810352271576),(1165,195720318345252),(1166,195719647010852),(1167,3383655),(1168,31133455732197361558257684),(1169,17614096474918247351157474233877225490),(1170,9187518998432269516950),(1171,1414224295399751739),(1172,1148550411701772433),(1173,1044962120432017571),(1174,1612345298024849487),(1175,2523141),(1176,3252519),(1177,106664910282897),(1178,195719982514212),(1179,2924665),(1180,544996034964373574),(1181,3383679),(1182,3137657),(1183,69827109437502),(1184,2924853),(1185,206725435089029),(1186,3416405),(1187,50583373840409),(1188,50583038296084),(1189,22884417556),(1190,2924885),(1191,196268329041940),(1192,3514709),(1193,27984691220),(1194,13208364209366475923529),(1195,128657424261157),(1196,66526628167748),(1197,3547445),(1198,8120664100),(1199,2547833),(1200,140754602614943),(1201,20871340073),(1202,1153061708514517182),(1203,1058466323385409690),(1204,53881573179412),(1205,20737441874),(1206,186922815750169),(1207,22817726469),(1208,140204444623083),(1209,175930383753241),(1210,170432825581606),(1211,120960977658010),(1212,17180631101),(1213,210015244378174),(1214,238052790722585),(1215,2629753),(1216,3449209),(1217,1153058409979502793),(1218,3514649),(1219,1085497812794343556),(1220,3416421),(1221,3416373),(1222,2302073),(1223,4161241113),(1224,1153058409979633880),(1225,13758865594),(1226,2531609),(1227,8781695141208057897161),(1228,140754603008207),(1229,77380144830929271837483184),(1230,8818439988574923710608),(1231,1148521271623344282),(1232,196819494158374),(1233,196819964190790),(1234,23891599365),(1235,828762948696719399),(1236,9187532510326904512532),(1237,4685968444561870536740),(1238,8080529691030267969683),(1239,153933305774088),(1241,855786745484230717),(1242,204805),(1243,23892639749),(1244,8634062628077853696147),(1245,1751954682080706564),(1246,4685968450061441941540),(1247,186923151482953),(1248,3383639),(1249,1603468390495232036),(1250,210015244632119),(1251,1441212907815034912),(1252,170435509993527),(1253,8523224525002509672598),(1254,8892375605650315206863),(1255,188421),(1256,66525956964372),(1257,6789226075724801400982),(1258,8892402627248079315110),(1259,9445818460806728736944),(1260,8120926227),(1261,8080642289268631748766),(1262,10330505466592283009044),(1263,968389382095708310),(1264,14832672962),(1265,186923084300365),(1266,70126220762173494508462216),(1267,12544767857102017863738),(1268,1663173),(1269,169881795051556),(1270,8523251547150365376681),(1271,20670021657),(1272,66526628167700),(1273,186923151450180),(1274,195720318304329),(1275,186923151409177),(1276,186923151450137),(1278,1603391428238344290),(1279,25234964625),(1280,195719647010857),(1281,18790686742),(1282,20670013476),(1283,153933305790472),(1284,7969682573058819293217),(1285,175926021677081),(1286,96723474268936069720817689),(1287,140753461452926),(1288,1153061708514566377),(1289,572017629976780838),(1290,589329282504743889796995547298),(1291,140754602647735),(1292,7343049350197241128486661276581930),(1293,22817685581),(1294,1121524964639514711),(1295,9445881520549642739928),(1296,43826365163391278379114517),(1297,196819964190758),(1298,2547993),(1299,136905372786872),(1300,17046839383),(1301,23891632205),(1302,205521017735412419855581757444),(1303,230281935321941010966839869444),(1304,13208332681418425950249),(1305,170428262178838),(1306,1396163717200535577),(1307,4161232921),(1308,1153061708514156719),(1309,13208440772759500111942),(1310,42540448193914465113535449317458182318),(1311,59380205240356),(1312,66527702040612),(1313,140203907711196),(1314,175926021685273),(1315,1441221703773937689),(1316,140203907711164),(1317,70730241067229276641181850),(1318,195720318378029),(1319,53881573179417),(1320,124259512541362),(1321,855787295843999891),(1322,8781690634857772146851),(1323,8120975447),(1324,66527702114345),(1325,1053961619548086380),(1326,186923151450132),(1327,1603422219597004868),(1328,195720318345257),(1329,66527030747172),(1330,9187302805307043135638),(1331,8670825501939333480611),(1332,9187564047075007660208),(1333,8560226109437798056007),(1334,8080624266071344644251),(1335,1121523313090568337),(1336,1769960285570908164),(1337,17249018001),(1338,9445818464107142709424),(1339,140203907702929),(1340,195728975347748),(1341,3088727),(1342,124259512279187),(1343,8560325195776761806993),(1344,128658297348243),(1345,65591974179868388673921171),(1346,172627486793754),(1347,1612349146650828835),(1348,53880969199657),(1349,3449191),(1350,3137895),(1351,495452590436925478),(1352,13208364209366475661353),(1353,1612349146650828841),(1354,20669825049),(1355,1121523315238314129),(1356,2941269),(1357,7010605019008228188314),(1358,140754602025023),(1359,140203505017022),(1360,53881573171241),(1361,1121476027580071960),(1362,855787295844130979),(1363,8670825501939333480623),(1364,170427993694255),(1365,2523165),(1366,8707921669112951431347),(1367,170434436251703),(1368,17249067153),(1369,195720318181444),(1370,8634062628077853401235),(1371,1071985919434211494),(1372,66527836299334),(1373,51509674140279809521464314398301536260),(1374,17181802557),(1375,1067481766225600674),(1376,1612349146651091017),(1377,210015244632123),(1378,8670825501939333480621),(1379,1040450275608510659),(1380,8781695141208057520291),(1381,9445854494547388653679),(1382,973123631196442754169301942276),(1383,9445818412972603465831),(1384,8338874179505261658258),(1385,1062978720179642575),(1386,17114734823),(1387,9445818463007429746864),(1388,18791718937),(1389,188188346729240459607837638660),(1390,8707921672962852905130),(1391,180325276262470),(1392,186923151335444),(1393,1062978719843696751),(1394,140754603040999),(1395,59380809293897),(1397,25703497810),(1398,837767947586076827),(1399,102266595139729),(1400,421968579764885573702872710316746273325062),(1401,1603340298128564265),(1402,1153058409375260825),(1403,206724830806106),(1404,27649335337),(1405,93700237486225270851952681),(1406,20106155578099720460747616279288922116),(1407,3137851),(1408,3791251920622138898109324799368320405936848900),(1409,1148549309102055482),(1410,1153058407294886041),(1411,1153058409308414153),(1412,1144014369366466619),(1413,1153058408301519001),(1414,1414224301640876091),(1415,1076477972109123778),(1416,22817759257),(1417,121510666272957),(1418,7932955736791659724953),(1419,17115392637100354808231985657279463428),(1420,972895731106373785),(1421,4665206772184756009858194104090628),(1422,1085496718383702214),(1423,32947139636540034250833924),(1424,1744480360882367976155257424183302),(1425,3969705527225974478769626930729194447014248452),(1426,1751945887061426180),(1427,9187550532427432255689),(1428,25703178281),(1429,50583038099481),(1430,195733739954212),(1431,1769965783800217604),(1432,1585317651537240096),(1433,9445791415016285667460),(1434,195720318058537),(1435,8120664105),(1437,62266099929281262238433412),(1438,579412764798963876194101248154),(1439,20670013469),(1440,28253634647),(1441,141304291860606),(1442,175926021586969),(1443,1071986469458256035),(1444,16107913343),(1445,75264192528649149941842056),(1446,1153058409308299417),(1447,1157555411060670666),(1448,8523309081),(1449,56493771962711792333906370367485689860),(1450,186923151335449),(1451,128657222557782),(1452,227064856494162),(1453,1333126515751460900),(1454,77682265618889182166008010),(1455,136355146301539),(1456,19864559633),(1457,4685768992811240399326955795775620),(1458,8523364151435908554902),(1459,196825936937063),(1460,8523364151435908800665),(1461,6369374840931900075437191673905170),(1462,1153058408234410137),(1463,3791291393376701719544353157058175450757513220),(1465,8892402627248079429833),(1466,180324806475784),(1467,1769960285772234756),(1469,22817767443),(1470,1121514518809600153),(1471,1121516718168400025),(1472,14757800599428658323474),(1473,12629004707941658114783833872163454980),(1474,7969961814929762885765),(1475,9150620958301275152491),(1476,25234964487),(1477,614080526323379183558149144696),(1478,510089935508051612032952303656),(1479,14499546182396724600850),(1480,14462639201593573113862),(1481,8523382168583197352089),(1482,114912791191752),(1483,544992183921860649),(1484,186922480205849),(1485,229255355883602),(1486,188022327492615),(1487,59380205240388),(1488,195717969027092),(1489,1477220814649892889),(1490,130304812990620),(1491,22884925522),(1492,777516413555769102302796169253),(1493,8120664089),(1494,180333329285137),(1495,8892389116999288766630),(1496,62266099888742817472839812),(1497,75264192600692997936677000),(1498,14462567143999535185926),(1499,819740354534367378),(1500,140203236384958),(1501,188188346729172904513915453444),(1502,27985068067),(1503,28253323300),(1504,1342104577746755623),(1505,1148550412170936453),(1506,855786745484386458),(1507,441397847620247574),(1508,47833319702553),(1509,8117553796212875288733),(1511,140754602434716),(1512,17046741079),(1513,9408897926320587399322),(1514,14362386559),(1515,170849024859902946555495235588),(1516,841827034553727050306499428356),(1517,1121515067961442473),(1518,186923621056532),(1519,1603391427432488980),(1520,1153058408301404313),(1521,1153058408234295449),(1523,140754602647711),(1524,1693489812353597586),(1525,66527702040617),(1526,1144045709810909342),(1527,140754603090127),(1528,8892389116449197318345),(1529,169331032367140),(1530,9187527994084504649874),(1533,1612349146651181135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108816,get4 s2108816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70c3898ad50f65 0x231c11983250562 0x2c3b086030ed2 0x128c3cf800f001a) (w 0x48415a423380ce 0x2bf400181b50562 0x1c1c3c8878b003e 0x2c007800d046a)) (q (w 0x2aac3b488c701b2 0x180c3b5898b0e3a 0x4863cf80670f56 0x48419281b90561) (w 0x1da4463823309ba 0x3400587610c06 0x1e7c03387ab001e 0xd640658a088243))) (q (q (w 0xa41928aa908c2 0x1e7c0f387970056 0x32c0b4810e8467 0x18c01580290566) (w 0x5a63cf81e70f2e 0x4840b48233055d 0x1da446387750cc2 0x1c1c3b0879f0c06)) (q (w 0x2c007800d046a 0xa8a157c0670f56 0x27cc16e838515b6 0x2e441be8397017e) (w 0xabc15a848b014e 0x1e2c00f84571556 0x1dac4c589450f22 0x4840b482331382)))) (q (q (q (w 0x1da446387750cc2 0x1e7c03387ab0c06 0x3c00682350ec2 0x18f45e740a78016) (w 0x5cc46d412180c6 0x29c005806701ea 0x18d42e287b282d3 0xd041588087037a)) (q (w 0x1c8431c831b067e 0x43c086860f05ae 0x1e7c015802902d2 0x29c09081e70f2e) (w 0x3c00682350e0e 0x250c31c41698016 0x5a60b486630eea 0x340058bc30039))) (q (q (w 0x4343078635001e 0x5a41a080f5021e 0x8d438380a70242 0xa4007800d0016) (w 0x19c0f387970056 0x19e03387ab17a2 0x27d2053c6431321 0x1b8a090c38917ba)) (q (w 0x96c1a9416988ba 0x8ce0c182a283cf 0xb7a0f3c26503cd 0xb1c167823581d2) (w 0xb3a12dc0670146 0x9ec0ee42af83ba 0xd8619e863a85bb 0xdf631d85d90c71))))) (q (q (q (q (w 0x18ea1c2c5370931 0x115c24543978b82 0xb1409b8356874f 0x19c01580290636) (w 0xf262a58bb2826f 0x109e1fd85ad0ae9 0x1eac22b839f0e3d 0xb1c06580e90366)) (q (w 0x13dc03380a30592 0x19c24f8b8489d3 0x5fc0b682c88a07 0x19c05180630206) (w 0x177631f86388207 0x297a328c50317a9 0xe2457084f5098a 0x126c24687a70bf6))) (q (q (w 0x26244a284df0eca 0x2c06580fd0d22 0x30c051800f001a 0x25e4522448d82fa) (w 0x1a4c4a286ed15c2 0x1e6a34dc0c30d22 0x30c34d89dd17ea 0x2c007800d02fa)) (q (w 0x15542a482dc8d37 0xb2c18d869b0ea6 0x1944396848d0592 0x28c3ea86170c2a) (w 0x34005800f00ce 0xcf451b87a285bb 0x1f0c46d80670636 0x19a328c2dd091b)))) (q (q (q (w 0x18d234dc63d142e 0x131448187b303fe 0xc6431286270afe 0x194031863d0d36) (w 0x1e9c08680e508ae 0x5ac25081030f56 0x1f0c32887970a06 0x19c015802905ba)) (q (w 0x2aac38e88d480cb 0x13f427d841108fe 0x24744e18b350be2 0x1e443c5801f0712) (w 0x30c34e416b834e 0x1e2c00f82a70e3a 0x7fe1c181a70f22 0x151439289350716))) (q (q (w 0x2c0d3816b0ea6 0x19ba16ec00f001a 0x120c59284111556 0x1e443c5801f08fe) (w 0xf2a281c98b128a 0x199c32380470732 0x1e2c00f88d70cde 0x199402346518f22)) (q (w 0x10441c083cf0c8e 0x30c06286510816 0x8f40d08503017e 0xe2427b8517123a) (w 0x154c2a387a70e4a 0x7c3dd82dd0f36 0x262c4a289890f16 0x1dc438086ad0ed6)))))) (q (q (q (q (q (w 0x2c03287610c12 0x21a16ec00f001a 0x280c396438181ca 0x3400580cb01d2) (w 0x269a328c067001e 0x28c24588c30196 0xce431d469b80ce 0x137c04387c30b72)) (q (w 0x129c081810d01ca 0xa41f083e30896 0x1214033802f0056 0xec419d80868057) (w 0x1ecc16482cb03b2 0xe54245869b0196 0xb7403380a30056 0x180c3b489c108ae))) (q (q (w 0x3400580650ec2 0xe7c34d402b801e 0x1e6c10281d30e4a 0x270401587a702d6) (w 0x1da44c489451316 0xa422b86030ed6 0xb74032876100ce 0x34005800f005a)) (q (w 0x1e5c09b84e88057 0x6a428180c30542 0x13dc4fa891d0342 0x74c10487250506) (w 0x19840b5879b040a 0x1dd44c489451316 0xb41c486090ed6 0x1943b080670052)))) (q (q (q (w 0xb74007800d0016 0xcec19c80868207 0x2614328408780ce 0x28c30482c90ee6) (w 0x2c032876100ce 0xf8209bc00f001a 0x4dc043844b075e 0xac3b281030ea6)) (q (w 0xa4007800d0016 0x1a6a015c2dd005e 0x1c9422b860314f6 0xe541d783b10f56) (w 0xbc014844b07c2 0x3400580650ec2 0xd4a043c2dd001e 0x1e6c33082090506))) (q (q (w 0xc6c3018b370eea 0x1943b08029005a 0x2c007830705ba 0x1e5a016c7a3001a) (w 0x1e6c06181cf0702 0x1dac4c587f1054a 0xb430482c9058e 0x28c0818753010e)) (q (w 0xc1c032876100ce 0x1e8c006800b001e 0x34005801d0056 0x13ec28d402b801e) (w 0x1664318402d86fe 0x20407782ae80cb 0x21e03380a3001a 0x3412d8a9b03b9))))) (q (q (q (q (w 0xaaa081c5210146 0xb5439680c31366 0x19c05181a70206 0x3400587210056) (w 0x2c4439640a3801e 0x1dac30487bf05aa 0x28c365898b12a2 0x3437e802b00ce)) (q (w 0x14840438133001e 0x1f0a031c00b00c6 0x18c19e808789b2 0x3c00686fd00ce) (w 0xc1c47c40638016 0x1b0c22c875a8147 0x18c3d184f70fe2 0x3400587210dfa))) (q (q (w 0x103c0ff4063801e 0x1ab449a816b0207 0x1dc44c489451316 0x13dc2ff8beb0ed6) (w 0x340058721034e 0x126c2494137801e 0x1a4432889dd0ea6 0x1cb40be80c30cb6)) (q (w 0xac09b87bf05aa 0x3c006800b0e42 0x18e031846700ce 0xfba09bc39f1745) (w 0x1bc428b84050ac2 0x2c5c45a83830cf2 0x148c06980cf0376 0x1e2c00f848b1186)))) (q (q (q (w 0x1dac4c487730f22 0x23dc3b489c1125a 0x1c8427b85ff0ee2 0x115c007800d0016) (w 0x7aa069c0630f56 0x40a0eec287034a 0x1dac49a891d1316 0x1d842ff8beb034e)) (q (w 0x13dc015806705aa 0x3c006800b0e42 0x1cb4061865a8207 0x1dc430487bf05aa) (w 0x3400586ab0d5a 0x7fe0158067001e 0xb5439684df0919 0x34005802b00ce))) (q (q (w 0x96e03187ab001e 0x15642f085db0c69 0x34c1ca83df07c6 0xa426f84d70f86) (w 0x1d4c2538521005e 0x2624081872d026e 0x1dc438081ff0ed6 0x1eac12d87610bfe)) (q (w 0x2c006872100c6 0xefc24c4063801e 0x199c02589ae81a7 0x40e1c5838911ae) (w 0x145a09bc791003e 0x13dc0d081370a06 0x30c0898aab1312 0x1dac3b989851316))))))) (q (q (q (q (q (q (w 0xb4439681e10bfe 0xac03182d30ec2 0x2c007800d00ce 0x1dac4c580c3054e) (w 0xb443b0872d0bfe 0x34005806305a6 0x18e0158067001e 0x262423f85031565)) (q (w 0x2aac0d08103128a 0x1e4400f898b054e 0xb4c5f441038186 0x3400580670056) (w 0x26140814137801e 0x1e6c09b876b0ee6 0xecc24d83e28207 0xa62a4802f0052))) (q (q (w 0x78416f80a70f75 0x18c3d9802b01ee 0x13f453c402f8206 0x3f406786470c46) (w 0x19bc017860f02fa 0x1eac4fc84c5099e 0xa9c36488ef0052 0xe2c1c483830ea6)) (q (w 0x3c006801f0016 0x18c3d987910f16 0xac07b81e105be 0x40c0d389530d22) (w 0x23bc5ef401f8186 0xa9c3b286c90052 0x3c006800b08ae 0x253c5d04029834e)))) (q (q (q (w 0x7c23f402f8712 0x3dc0f082df0052 0x1ecc06181030056 0x40c0d3894b00c6) (w 0xa1c353401f8186 0x1bac3b581370e42 0x7c18881131316 0x30c007800d0016)) (q (w 0x1eec31f8964803f 0x1c1c03187b3067a 0x18243b5898b140a 0x1c840d382d50ec2) (w 0xac00f879705a2 0x2c007800d00ce 0x3437e80870053 0x2f42043c00b001e))) (q (q (w 0x1d4c5c987ab0052 0x262c4a2898902d6 0xb4439086090ed6 0x3401582d50ec2) (w 0x7c3cb800f0016 0x21c03187b300ce 0x36061802e8017 0x1492007c0d501f9)) (q (w 0x235a00fc1bb16b6 0x2c5c45a81eb0472 0x246c3bb8b828053 0xac00f80288057) (w 0x19e2014c4f70346 0xae49683a107de 0x18e1c583831195 0x19e28385bb0a81))))) (q (q (q (q (w 0xa42043c14b0261 0x2f6452e40cf8496 0x2b34333804a8207 0x5f41d181130202) (w 0x13dc3ad41378186 0x68e00588e082d7 0x1ba0ffc00b0b19 0x2c471406f8016)) (q (w 0xabe005898684b7 0x1dfa16ec00b0b11 0x2c02043818016 0xfbe00587dc8083) (w 0x1fa01fc00b007d 0x2c01e407f8016 0x1ee005807a807b 0x1f2202c00b0fc1))) (q (q (w 0x2c3f4407d8016 0x123600587e48897 0x2d8a274c00b1675 0x2c1a545038016) (w 0x15860058b328697 0xd6a005c00b1761 0x20522c4c62b060a 0x1844100458d89ae)) (q (w 0x5cc07945db8406 0x17862fc82c70596 0x4c00a80110e59 0x97c45a46518ffa) (w 0x196e318897b02be 0x4c00880150ec5 0x74429d4679900a 0xc5c15741d18a8e)))) (q (q (q (w 0x1ba34dc6270c46 0x1d8a34ec42302a6 0x15ea379c29b053a 0xb4c30a4713844a) (w 0x1fc2396c5510e3f 0x3d23b1c1a713d6 0x287440840af815e 0x284431140f58d9a)) (q (w 0x184c16188210eff 0xe7c24888108f17 0x2b2c2bf8731072a 0x203416185f50c46) (w 0x264440c86130a9e 0x20341c4878b1052 0x1e2e41086130a9e 0x19223c8c12f0981))) (q (q (w 0x2ac37a46498bea 0x205420084bd0a1e 0x124c26c864906e6 0x18426f88110922) (w 0x17d403b807500f2 0x1e5e1b683908f27 0x20a23cdca611001 0x1e2c16187930c7a)) (q (w 0x1e7e2bf89f48f17 0x1e8e53f837307c1 0x24a420086491051 0x18428385090a86) (w 0x1e9e41082c300f2 0x1e432186cd1479 0x208404c809700ee 0x190c2f747ab8f4e)))))) (q (q (q (q (q (w 0x208404c80970ad2 0x1ece2c385e88ad3 0x26404b87ab0ad2 0x25c3d945699042) (w 0x16ac51447ab8132 0x15a44088a1d0f56 0x188a2b4c8210f16 0x1e2c30582c30baa)) (q (w 0x25c53a88210ad2 0x15a43c5860b0132 0xfa432445699042 0x1b3441485990ac6) (w 0x208416184f50afe 0x1d9c40e87a71032 0x2474408872f0e86 0x13d42b48957143a))) (q (q (w 0x1e8a2b4c8210f16 0x15a4406849b0a9e 0x26404980610f2e 0x15a63d388210f16) (w 0x17fc3b589890ef9 0x1c3e38782428e87 0x17d424e80e301a5 0x1e2e09783008efb)) (q (w 0x1e8e2ff88fd0a35 0x1e9e16781f70591 0x18c23c81450549 0x143437a809b0206) (w 0x145c48d89570a1e 0x13d43e280890f1e 0x1dac4c589451312 0x15a441288110bfe)))) (q (q (q (w 0x1c14263802a828b 0x2fc339866f0c9e 0x27cc23f8411018a 0x145411e81a10abe) (w 0x1f14044878f12ae 0x25143b9845709ea 0x17fc3b888f70ed6 0xd4a23cc569104a)) (q (w 0x11e44ae47058472 0x18ac1828569104a 0x20440a280db0afe 0xf061b983c0828b) (w 0x264049814507bd 0x14841e080610f2e 0x99c0b1414580f2 0x14a424583870286))) (q (q (w 0x8f44f9847f0a46 0x24744fa8389073e 0x27044968145101a 0x26244a2870111ee) (w 0x17fc3b587710ed2 0x2243c7881108ae 0x15a441284f50f8a 0x80c5b78800828b)) (q (w 0x2243c7819b0306 0x20943e280970126 0x20820b1c1b30ad2 0x58c520857f0bd2) (w 0x165c21982670ffa 0xf542918529093a 0x12641ca8373077e 0x1e406581650926))))) (q (q (q (q (w 0x17d427a8099012e 0x1dac4a281450a42 0x20942ff877111ee 0x18bc52241638ad2) (w 0x1ff44108a431052 0x15fc3158305093a 0x290c410416581b6 0x15fc0b287931052)) (q (w 0x59c3fa438781b6 0xf0606d862b060a 0x12c05d817d01f5 0x19fc0df81bb0012) (w 0x127433687fd0782 0xe9424886ff0df6 0xe1c2918395085e 0x17d43e280890f1e))) (q (q (w 0x1dc447b8145090a 0x1dd43308773130a 0xe0c1e181630bfe 0x2094520857f0f46) (w 0x1242025c4f50ad2 0x14a4292839502ca 0x17d427a8a410096 0x19843b888f7028a)) (q (w 0x15a441285ff0eea 0x19841c381448097 0x15a441285ff0eea 0x20140e180c08177) (w 0x14341e086f501da 0x12744ab87fd0a1e 0x10bc0c184990922 0x2ec2918525072a)))) (q (q (q (w 0x2243c7857f047a 0x5142fa84f50f8a 0x1dc447b876b128a 0x20942ff87750cc2) (w 0x1bd205dc04b0ad2 0x192c287850d0136 0x60c24886f912ae 0x14941ca842f074a)) (q (w 0x13d43e2878f0a46 0x3060a284850bea 0xf0440a856d0975 0x14a4133867f09b6) (w 0x192c32786f9074a 0x143c28686f50136 0x1d43c7807912ae 0x13d43e2808900ee))) (q (q (w 0x51424280db0bea 0x30421987750cc2 0x3ee3b888f70786 0x1e4c4148ab10c69) (w 0x20120b2c59701b6 0xe5424c80ed056a 0x14340c186f50a52 0x5944ab80fb0a1e)) (q (w 0x2ec28b83830182 0x17d427a83c30096 0x23dc3b58989028a 0x17fc3b488c70ee2) (w 0x12e0b18569104a 0x143c286877d0de9 0x15a403c89570952 0xefa05dc1450a42)))))))) (q (q (q (q (q (q (q (w 0x2ec24840c186e6 0x12c406891d0182 0x1e42ff876b1312 0x209429085f509ea) (w 0x118a025c1450ad2 0x142420080db0c92 0x1e402588190a0e 0xff425d404b80c2)) (q (w 0x2bbc14d86f48177 0x169431840fb8162 0x11bc47941458656 0x59632d835482c7) (w 0x174a0dfc46d0bf5 0xad604c80970b62 0x14d21c3c45712b1 0x77c10043c18096))) (q (q (w 0x137c40844638a96 0x15a64e2880488f3 0x66c16b8a950ff9 0xac40d98203040e) (w 0x1b4c36380970126 0x154440283290f06 0x161c311456d9042 0xca42b686308ba7)) (q (w 0x24f42b4456d900a 0x15b62b68569904a 0x14ea324c46b0bf5 0x149e02585470a4e) (w 0x89a325c36f077d 0x1dc02f86f5025e 0x5c11281308cdb 0x12f403a805d0cda)))) (q (q (q (w 0x161c2ba857707fa 0x1e426c88150096 0x2074233807500ee 0x65429388190b32) (w 0x136440a88c71022 0x15b42cb86010ed2 0x1dc03c88051042 0x29a20cac4df00ea)) (q (w 0x165c0ca88250aa2 0x26404b88210ada 0x190c4648824832b 0xca40de8821159e) (w 0x149e40281951002 0x69c5f585eb12b9 0x20940ca880101b6 0x15b432c88208adb))) (q (q (w 0x149e29388190b2e 0x12f41fe80fb0bf5 0x207440884670976 0x205429384f909be) (w 0x1d4025807909b2 0x2b3a07dc0db00ee 0x26f2293c8210c86 0x255c40e857f09f2)) (q (w 0x190c05385a90bde 0x26404b86590a86 0x3ec40283291042 0x6f439f8524814f) (w 0x15a22b6c32909ee 0x3ec2b68819014e 0x29e40281951002 0x205207dc4670a69))))) (q (q (q (q (w 0x1e40cac46709b2 0x20222b4c07700ea 0x19842b483c112e6 0x121455186310f0e) (w 0x24fc41280a7055a 0x654408456988f2 0x1dc03a807909be 0x29c14a804b0bf6)) (q (w 0x15a40cac3231012 0x1eac2bf8a5a8ad3 0x209404c80970bd2 0x12c5b988208bd7) (w 0x2c8232cc5690b2e 0x271a336c7c50112 0x1394271866d0656 0x11408080ff013a))) (q (q (w 0x20842f585471002 0x1dcc4c282ad02fa 0x165c2ff87750cc2 0x196440680a70ad2) (w 0x19b641284df1022 0x151c40081a716b5 0x1ab441085eb0deb 0x15a42cb85ff0ee2)) (q (w 0x139433f45eb904a 0xb427e897b0c9e 0x20040d380bf0f46 0x1e3c05b810d05a2) (w 0x1f1404a80930112 0x24ec3b58989014e 0xb61c485ff0ed2 0x2474272823d16a5)))) (q (q (q (w 0x11fc26785f112f6 0x1e3c01681210906 0x25144c487c50112 0x17fc3b4893b0ed6) (w 0x17ac016c62f0712 0x203433687fd01d2 0x209405385690cb2 0xa222f5c4df1022)) (q (w 0xd540228237846e 0x5f407f880d06b2 0x12443fe80cb0766 0x1b0423384ef0926) (w 0x139426c8073102a 0x1d403c819512f6 0x24ec3e2808900ee 0x19843b989850ed2))) (q (q (w 0x17ac05385ff0eea 0x1e626f8811104a 0x208440e86f50f55 0x1dc435680790b42) (w 0x20942b485970bfe 0x103c1898b1e80f3 0x69c5f589350556 0x2dc16881131002)) (q (w 0x2243c7810f022a 0x262427b80950126 0x44e2ff876b1316 0x169424e802d1019) (w 0x209403c88190ad2 0x3a408980a701d2 0x20642cc8825014e 0x13ca016c56900f2)))))) (q (q (q (q (q (w 0xd6a089c4110816 0x19ea08ac239047e 0x4542c2874d09ca 0x16643e280890226) (w 0x19842b485a50b46 0xb43fe817d0eea 0x20642ff87730e56 0x7a208ac82500f2)) (q (w 0x1b0433782890282 0x1cc33d835906aa 0x2243c784e50c5e 0x15a42d285a30f8a) (w 0x246c2328773130a 0x5f43b58989022a 0x1dd4330802d0ffa 0x209403c88190bfe))) (q (q (w 0x6542068b30832b 0x1ff40be81150a2e 0x1dac4c484f7005a 0x20642ff87730e56) (w 0x2562016c82500f2 0xb423c40798716 0x4562938818805b 0x1a64214419594de)) (q (w 0x137c551817d0e06 0x7a605382ad005a 0xe5441085430a71 0x1141c481e90796) (w 0x165c0258b27101a 0x137c55188110ad2 0x45405382ad005a 0xe4208ac02d0ad2)))) (q (q (q (w 0x20020f4c3e506d2 0x15a40168195022a 0x2acc23d402d814e 0x4562d889d4814f) (w 0x20820cac63d0c25 0xb441481b3022a 0xc6c50641158096 0x3cc23383c088f3)) (q (w 0xc1417e8a530266 0x17450583551012 0x11e40be80f700ea 0xa22099c02d1052) (w 0xc1c502835b08ca 0x1aec3728167066e 0x9940e486a31262 0x198423c82cf0266))) (q (q (w 0x18243b587751316 0xab40d9852102fa 0x712099c02d1052 0x2e411981e70d4a) (w 0x1dac3ba898b0cc2 0xd7440483070c06 0x1e3c0998933052a 0x2022099c2ad0f8a)) (q (w 0x189a0e4c2950fe2 0xd5418288210c7e 0x32c0e482cf0636 0x262c4c2866101fe) (w 0x18243b587730eea 0x20a40d980db02fa 0x20340998045005a 0xe744144133822a))))) (q (q (q (q (w 0x4ce0998825005a 0x4cc0e4c5b11041 0x20a2099c02d1052 0x14620e4c02d0392) (w 0x22da119c4fd0306 0x2243c780d1019a 0x11141bf8a070f8a 0x1c044c283cd0796)) (q (w 0x11430287710ee6 0x200441281b50372 0xe5441085470a86 0x12c0e485410a76) (w 0x201408a880d0366 0x190415a40898266 0x1dc435681ec819b 0x22602280890c0a))) (q (q (w 0x2002068c02d141d 0x25c2f685470112 0x33441285b10132 0x20a431f802d1052) (w 0x17a2044c821005a 0x20842bf85b10a8a 0x20a404c80970a32 0x24dc0d384f9005a)) (q (w 0xf9a08ac089101a 0x152440889a903d2 0x2640498061152e 0x153449488208267) (w 0x4cc41281151002 0x20340168829103a 0xf9a08ac0c30112 0x265c1d684a70722)))) (q (q (q (w 0x26404980610a72 0x1ad440041338096 0x3dc2fe81330a9a 0x16ec0618089101a) (w 0x2260168829022a 0x16ec044839d1049 0x2260168829022a 0x15fc48c854f13f9)) (q (w 0x20a453b876701ea 0x15fc52140f5805a 0x206427b89f5022b 0x208401688290112) (w 0xb408a88288267 0x79451089ae822b 0x20042948777033e 0xf9c1ef8553072a))) (q (q (w 0x145c4ab837b0706 0x4cc40681151236 0x207451580990126 0x26143b888f714ee) (w 0x3d441286050ee6 0x20a4044881909ee 0x22606d8821005a 0xd541ad825d0511)) (q (w 0x20a431e89fe81eb 0x2244778771005a 0x189c18284ca822b 0x1ce4330817d01b6) (w 0x45401688290112 0x36c3cf86228113 0x1dac4c4881d09f2 0xb44148a770bfe))))))) (q (q (q (q (q (q (w 0xf9c2a9879a822b 0x145c28c837b12ae 0x45440686230afe 0x24c2ff876b1312) (w 0x207427c80db0132 0x266016882914ee 0xb441485b101a1 0xb1a04cc0991032)) (q (w 0x262405340d18396 0x26441040a7928a 0x119c24c4099904a 0x456112857681b7) (w 0xb44148ab10131 0x4ce0cd8a048133 0xc643138a730131 0xb0c02f805d052a))) (q (q (w 0x118c10441b58132 0x25c049807705ae 0x1de04c80890ffa 0x206406688af0b29) (w 0x6bc03b880111f2 0x18418c829b05da 0x15fc0da805f00ba 0x18f431383050c46)) (q (w 0x264161802d1052 0x188c0648a1e80bb 0x20a44108a770586 0x43a02fc099005a) (w 0x17c50e8b0b015e 0x1ff404a809300ea 0x17402585fb0112 0x2084366881114ee)))) (q (q (q (w 0x18f404c802d1052 0xb601688290132 0xf1a025c19103b5 0xcf4163405d89d6) (w 0x1a6438d405f852a 0x1d600984e880c3 0xe0203bc02d0e31 0xb400880150026)) (q (w 0x4400a87248113 0x2eda049c02d0026 0x10ec32540958156 0x26613a818e812f) (w 0x752057c50f0e25 0xe45da40c98a16 0x63e2da81d0819b 0x2c6a0dac4ff1475))) (q (q (w 0x18b400041c98f62 0x18e01280628003 0x7462e480850b95 0x29320eac2990f19) (w 0xb403a41e58b06 0x243a0f4c27d00eb 0x106c1c8425d82e6 0x27ca13ac3e307ca)) (q (w 0x289407e42b59532 0x354061817d11da 0xbb613f85cc8587 0x18d219bc5c30c6d) (w 0xd0c19b435d8b82 0xdfe105857c866f 0x2aea1c0c1cf058d 0x104c22743ad8706))))) (q (q (q (q (w 0x68446743c1886a 0x13dc28b43c788b6 0xb4008800a8797 0x104e055813087cf) (w 0x130c25d814d0261 0x118e0b98346888b 0x1002232c1a71085 0x115c4814479882e)) (q (w 0xe241cf8730894f 0x13a62cc856c8997 0x2e52277c3890e61 0x7f40274527886a) (w 0x82c12a41fd805a 0x172646e85fe8ad3 0x104a2e5c1710979 0x171c31d441382de))) (q (q (w 0x182607682ce8bd7 0xffe21d836f07fd 0x2aea32cc277044d 0x54383466d863a) (w 0x1a8e01680130022 0xa8a0edc27d03b5 0x256c15881eb06a2 0x1cbc39c88c70d5e)) (q (w 0x6f427b81a70a36 0xd460a6841283d7 0x119c26180db0976 0x97429d46a5887a) (w 0x97601682cb0a7a 0x1abe01680151719 0x1bc12d83f30975 0x3c235ac02d08da)))) (q (q (q (w 0x1b962488499093a 0x1bd601681ff0aed 0xf841ee84a1009d 0x22aa1eec02d0a92) (w 0x7a416747038652 0x545c547138c6e 0xb4458a4719805a 0x4c020853e8e63)) (q (w 0xb403a8011002a 0x246c11f82a28e7f 0x117445c47678352 0xb40d1477d88b6) (w 0x7fe01681fe8347 0x243a037c02d00dd 0xb4028478d805a 0x13e016804e80a3))) (q (q (w 0x96a3c7c02d1221 0xb4157425b805a 0xb7601682dc855f 0x523c9c02d1339) (w 0xb40084015805a 0x4e01680128023 0x112a202c02d0809 0xb4246444b805a)) (q (w 0x140e0168502891b 0x15821a5c02d0695 0xb40054561805a 0x1a6e016869a8017) (w 0x1962016c02d0d39 0x8fc382469d85ee 0x18c44bd87548e0b 0xc5c18a806e8eab)))))) (q (q (q (q (q (w 0x91e12386248f37 0x14f2110c2210025 0x25aa3cfc53b161e 0x91411547ab89ee) (w 0xc1c4cf886c8457 0xc5456247b3860a 0xb54169804e8f77 0x11b423787248f7f)) (q (w 0x49c1fa806e8f87 0x27c23e2c4bd0976 0x9523eac459098e 0xb2a2f1c5e30bbe) (w 0x16dc1f347dd83a6 0xcd22dbca390c6e 0x1684204433588ae 0x18de06a8a028813))) (q (q (w 0xf9a3f0c4690931 0xef23f2c5c50b8e 0x142401e4437886e 0x92414847e98a16) (w 0x1262148c207040a 0x12623fac1d90a06 0x1cfc044852d0bea 0x4400987648ffb)) (q (w 0x440204765802a 0x1ea400c3b90776 0x14dc3f0849908d6 0x14de0778345122a) (w 0x17b42f2824d051d 0x16cc2da83e6849b 0x11ac234875e8fc3 0x3b42358498900b)))) (q (q (q (w 0x8ec14381f09013 0x4400a875e850f 0xce419d87fc901b 0x43a3c9c3bb0f26) (w 0x1f923fec2d100a6 0xee402047e581de 0xd1407582ce9023 0xd0c1a2801481d7)) (q (w 0x207609680929033 0x1822410c29700f5 0x209614c801103b2 0x1fa62a087e901b5) (w 0x19aa08dc11b0239 0x11ea08ec17b02fa 0x24745bd8483078e 0x26244a28a2b078f))) (q (q (w 0x4c406466b8712 0x6ec2ce8524901b 0x2ee23680ba9053 0x1012457c8c51445) (w 0x1ba202c06f07ea 0xbbc31548c5862e 0x13e43d148c9897e 0x233e32286229197)) (q (w 0x22a246ac50b0bf5 0x2376451884f14b2 0x21fa470c4df1119 0x221a471c89d073e) (w 0x23f645088f389be 0x22ac487c4df1115 0x22b43a188529223 0x227c3a1884a9253))))) (q (q (q (q (w 0x24ce5c388a48e87 0x24de47289ab0f46 0x12fa4a1c1a71099 0xf44248494b8262) (w 0x115c434494f87b2 0x255e4b6883a92a7 0x20ea4aec4571115 0x20da4b2c871146e)) (q (w 0x14924b5c86d1416 0x6442fd496d89fe 0x261e038887292f3 0x4a0a4c1490261) (w 0x12fa4cec3450686 0x5c4a5499f82e2 0xe444f4899f00d6 0x9dc2bb40178036))) (q (q (w 0x27a4464494b84fe 0x4a00bc0171193 0x6624d3c33f0682 0xa6c46a421f843e) (w 0xf441b4838e9353 0xf5c20d839287a3 0x11b4237807c87af 0x2a605481489357)) (q (w 0x27a400b89ab0975 0x443c483908293 0x11bc03f4789802a 0x26c625d89af88da) (w 0x267c4d88789097d 0x5e00b814913d2 0x720a4c2f50bf5 0x152c50a47898022)))) (q (q (q (w 0x229c27c89289367 0x5e4648016937b 0x1fa464c0ab01e5 0xd1a4e3c73306d6) (w 0x26d43ca49d5810a 0x27760008868936b 0x27ae42c8afb108d 0x2524f8c5cf0111)) (q (w 0x27ee24c8491093e 0x1923c8c46f0f21 0x5c409849fd951a 0x281e26189ff829a) (w 0x27a44f0801908da 0xa6403f4a09802e 0x43c16c4a0b852e 0x283e20984c2941b))) (q (q (w 0x143c56e4a11892e 0x256250ac21b0026 0x287e0388a1d92a6 0x3544174a21930e) (w 0x13fc5d34a2990d2 0x223444f845713e6 0x1c443a4a3b914a 0x641fe8a06947b)) (q (w 0xec1004a0788da 0x29360b983e68403 0x5a52cc2f70985 0xa6c0d6401793c2) (w 0xa7414d83ee835b 0x110400a4a5b8bf6 0x29a610e857a94bf 0x22a20a4c1490985))))))))) (q (q (q (q (q (q (q (q (w 0x2cf2537c88b070e 0x222a539c339052a 0x11b40a4495792ae 0x282400b836d06d6) (w 0x22742cc88a2802f 0x1d740d388ca8293 0x232e008813086db 0xb3a504c5991585)) (q (w 0x2e008800b00ea 0x27841c889930c55 0x1bc5a3807a94eb 0x15ea53bc1250256) (w 0x15da53cc50f0436 0x2152110c50f0442 0x27a43e64a7b8652 0xb8a53fc5f50ba6))) (q (q (w 0x1cca546c76b0dba 0xb444644733887a 0x73e0e782c7059e 0xa64410400b8016) (w 0x23260d581989043 0x50e4e8814312b1 0x274254bc31d10c1 0x19545c04a998186)) (q (w 0x12fc092806e9537 0x12fa551c5710436 0x2bb2399c63b0e66 0x137c4344aa98296) (w 0x2ace0b784be9563 0x21b2562c8e11159 0x2c2443a4acb8646 0x2b3e000886e959b)))) (q (q (q (w 0x12f256dc00110e1 0xf9c1664add8826 0xc8c43342cd80ea 0xe1c1cf805c95d3) (w 0x17fc3b88701111e 0x2bbe0de88f080bb 0x2bee0d384570e75 0x212a584c31d10b9)) (q (w 0x87c0094b0b8fe2 0x2c3e1788732843f 0x216258bc32910c5 0x221c423888909d2) (w 0x1cce09687329637 0x18ea590c2250605 0x17d458781990a66 0x2ee410f45338bf2))) (q (q (w 0x17d43998533154a 0xbc425f45338bf2 0x2a96194885c85e3 0x27c2381c70310c1) (w 0x27c603e807f00f6 0x5c54f85330039 0x6c42a2846f14ea 0xe44036838f0a9a)) (q (w 0x14ce1c78545119e 0x17fc3b5894512ad 0x22345e4883c92af 0x7dc0268957164f) (w 0x1e8c59341f78ab2 0x6640cd81fb009a 0x2c3c399817f03ee 0xe3c1ec85f5002e))))) (q (q (q (q (w 0xc141c8806b018e 0x7447285590c56 0x11bc233853314ea 0xa02026c37b0bf2) (w 0x134467417f83e6 0x134178857a809b 0x29d431589e90bea 0x1d841b68720809b)) (q (w 0x1e8c3ec894283e7 0x17e42fa821f0366 0x23943a1844111ca 0x24a42ff877111ee) (w 0x7de2338ac511ca 0x7dc10fc12d097d 0x154c2ec81b103e6 0x188c0268a4314fe))) (q (q (w 0x27a41e8806d0a66 0xdec1c8838f07ae 0x1934026c46f14ea 0x7de0f5867883e7) (w 0xbc642981eb10c9 0x153c23381f31221 0x27c2026c04d071e 0xa742fd41f38536)) (q (w 0xf46194885e86db 0x12f420a812700dd 0x7ec0cc44158976 0x2c820fdc1cb058e) (w 0xa6c53345338536 0x1cce3208a388c9b 0x29d431583150829 0x5fc12a404d809a)))) (q (q (q (w 0x6b417d417f842e 0x2cd442641ad8bc6 0xdac25d44158fa2 0xc0a026c04d08da) (w 0x18922f1c29b0432 0xdec51047438f9a 0xc5448247cd898a 0x21ec5778856920b)) (q (w 0x28f242bc867108a 0x2bec427492995b6 0x27cc22b8ba69287 0x2886210839292af) (w 0xe4a521c54f0725 0xa744e34a678a92 0x271e26185e3178a 0x125e020803d092d))) (q (q (w 0x1d9252fc21714bd 0x17321c3c719070e 0x12d45e24a7f80fa 0x6f44b64afb8bf2) (w 0x211c443888910b2 0x2c861918acc961f 0x18942ec8a5f0359 0xf5c1c680170aa6)) (q (w 0x4b412d83150726 0x10841c8846d0986 0x5fa0d6c9e9009a 0x74422080150516) (w 0x29a409681ad0ab2 0x1e5c1c68017062a 0x11b4261825b07ae 0x27a402684210722)))))) (q (q (q (q (q (w 0xdec50f8a3a82ff 0x1d0a0d6c3930aa6 0x13140d688d3048a 0xf64508825b0f2e) (w 0x134c0bf838d0726 0x134210839108da 0x5fc5088a6f13d2 0xf641c684c506f6)) (q (w 0xe4423684d30726 0x5fe4f4804d0842 0x5fc3ac837d14dd 0xe34262801706f6) (w 0x134210839307b2 0xbc44ab8b1a82ff 0x29a429a88e511fa 0x96c3cb84c506f6))) (q (q (w 0x5fc4a7855513d2 0x10841c9839108da 0x15545218929009a 0x5fc02684210726) (w 0x5fe00b817f11b6 0xf642a2849114dd 0xdec57d838d0726 0x5fc21084c5002e)) (q (w 0x1f320d6c04d04b6 0xdac261841301b6 0x29d41b484d308da 0x10841c9854d035a) (w 0x130a0d6c17f009a 0xda62368015025a 0xe4c236894f14dd 0xdec0d6837d13c2)))) (q (q (q (w 0x13421084c5002e 0x134210817f14ce 0x1041da8368802f 0x130c0978219042e) (w 0xfdc00a404d88ce 0x541f380d282ff 0x6b604b849881a7 0xada10bc94b154d)) (q (w 0xa5437942b78b5e 0xe36008871886d7 0x17421ebc3ab06f1 0xa743c543d984fa) (w 0xa0409680128843 0x4a140c29b0606 0x130a379c33b0672 0x1aba3a1c2f507ee))) (q (q (w 0x19e40498719172e 0x1e2e58b88ac8e33 0x2b8a3cbc4090cdd 0x1e0c17286310416) (w 0xf5424947cd8dbe 0x140429143d58932 0x22743ec88a28a03 0x2f041f6890891b7)) (q (w 0x160435886f106be 0x2c8a1afc0cd0a36 0x69c1af48fd8b46 0x10bc5b0832317d6) (w 0x7121afc1e504ca 0x19bc35480c50746 0x19ec03983291456 0xdc0f2835f0ffe))))) (q (q (q (q (w 0x26941328167085e 0x262c4c488e50956 0x6d4356876b0e8a 0x1da449d80650b32) (w 0x180c3b888f70fb2 0x252e55581c886bf 0x18c40b3832b09c6 0x1da449d876b1316)) (q (w 0x13944a549578c02 0x1684300876b1316 0xc4c155459f8b3e 0x167c4ab42ab818a) (w 0x212c5f585830b02 0x1b8a1afc8e506be 0x1dac31880cd14e2 0x210429187691276))) (q (q (w 0x7c300877111ee 0x18043b888f70d5a 0x57c3db459f834e 0x1d343a7867b0cee) (w 0x16120afc7050b0a 0x19de33d874d0ece 0x168c33b832d02bd 0x1dd4330898b0b3e)) (q (w 0x1dc447b86ad003e 0x262428d8beb081e 0x21340d386010ed6 0x206c3f587b51136) (w 0xe9200fc8e506be 0x57e217848706ca 0x59c33f86fb0dc6 0x6d4032842f0656)))) (q (q (q (w 0x1dc43b488f71276 0x2f21afc6010ed6 0xe9429440bd89ca 0x1220dbc007036e) (w 0x8fc33481f10d4e 0x19fc3bb81a50472 0x18bc1958841017a 0x6da0f8c4e509c6)) (q (w 0xfd421242398df6 0xd9612d87c4847f 0x109601c80370a51 0x145a243c21d00dd) (w 0x1694511459f8822 0x8e433f41bb8376 0x137c27184e5017a 0x1dac4c489a5128a))) (q (q (w 0x23dc0dd84f7084a 0x14343bd40bd8ee2 0x2f61e180bc8377 0x1ab44a281f10e09) (w 0x10944d287750cc2 0x1ddc27b877111ee 0xf0c05e876b1312 0x13cc2628588817b)) (q (w 0x2f4048808d011e 0x19843b9872b0b0e 0x101c1e540bd8eea 0x26240be811309e6) (w 0x7c63b9872b0ed6 0x8e614a87bb06c9 0x1aba05ec0bd0c01 0x109c10b8301025a))))))) (q (q (q (q (q (q (w 0x1084390850f0536 0xd9410e831511a6 0x442143cb8b0e 0x137c42384670796) (w 0x1e446b4001817a 0x1243328667164a 0x2d140cf81ef09da 0x2d6c133813d06b2)) (q (w 0x13943aa8631050a 0x2b2c11c8aa480f3 0x207418040bd8636 0x143c14d8427042e) (w 0xc5446984210e4a 0x4f62c38365043a 0x1e43aa81a516b5 0x205c2af80bd1586))) (q (q (w 0x21b427287b10fce 0x1ab449d8661027a 0x119c3b887690eea 0x442588f30bfe) (w 0x600f855d0786 0xbf417d8127090d 0x7c3dd88c4803f 0x1e600886ae803f)) (q (w 0x2f6046808f06b1 0x67e28683fd07ad 0x696287829b0895 0xfec2d68a590af1) (w 0x7be19d8339071a 0x7bc180812d17d9 0x1d84326829b168e 0xd9418a821d0842)))) (q (q (q (w 0x5c0cf898703df 0x42ae8ac508ce 0x1a444c58a94842f 0x32c074883d1406) (w 0x69c562846707aa 0x21442ae856d10c6 0x227c10b88a50b32 0x2ca456142178002)) (q (w 0x214444f88a50b32 0x177c000869b10e6 0x85c2c9825b0b0e 0x6ac53187528003) (w 0x85e12a84210336 0xff421382b706d1 0xfd405742398a1a 0xade0718492850b))) (q (q (w 0x11c1e743cb892e 0x6ac10d825487af 0x4c2d782208357 0x100210dc50f084e) (w 0x8c428c440780fe 0x7141978bc10b06 0x1bc44988a19030e 0xe640b3867f0d62)) (q (w 0x194132842f019a 0x23dc49d87d9036a 0x1dc43b489890e8a 0x6ac3b0432f8ed6) (w 0x28b2213c21d0842 0x112e241847b018a 0xe244c48945078d 0x10c42158ade878f))))) (q (q (q (q (w 0xd9e1cc83668857 0x22c407839f0799 0xa5c06843998122 0xa3410e821681a3) (w 0x161c11c8365062a 0x146c2078584842f 0x29c44d081830466 0x1bfc3a8875b02be)) (q (w 0x1da42d28657116a 0x10943b58989134a 0x202c27b877111ee 0x8ce11684e509c6) (w 0x96c1198ae90c61 0x2a12119c7691276 0x57a1cfc4bd0232 0xcc429186570dfe))) (q (q (w 0x8cc3ad839f0c5e 0x202c43384e309ca 0x1dac36e87690abe 0x85c3b888f7084a) (w 0x2ddc4ac421789ee 0x26941c48a630467 0x23dc212876b1312 0x2cbc27b85ff0ee2)) (q (w 0x2eb411e88b50663 0x13941c48a6313ea 0x269438084330b4a 0x23dc212876b1312) (w 0x17fc10b84f70ee2 0x29c45978958879b 0x2eb40c1823d116a 0x10bc1c48a6313ea)))) (q (q (q (w 0x148c511816704ca 0x1c0410b83cd0c62 0x26244d287691276 0x1dc447b84250ed6) (w 0x59e23384f70bfe 0x131424182a105c9 0xfec53b8092881f 0x2ec25e84bb07ea)) (q (w 0x1d5412b8263081e 0x119c2af85970c5e 0x8ca207c7e7102e 0x103c3188333165e) (w 0x161c53189f5047a 0x1dac36e89451312 0x205c2ff87691276 0x4f443687b10fce))) (q (q (w 0x1394271838908ce 0xea448b86f8827b 0x27444ac84eb15be 0x138c09e85f109f6) (w 0x1f9c3d8887b0712 0x1dc4380848502ce 0x6a4198413d8bfe 0xe641328a63019a)) (q (w 0x85c31885231446 0x1dc447b8701079a 0x269427b87691276 0x59e2ff876b1312) (w 0x1b8a10bc4df10ed 0x1dac2a9816708aa 0x4f447984f70bfe 0xc1c1a9413d8aa6)))))) (q (q (q (q (q (w 0x4f609e800082cf 0x161c11c8315084d 0x2ddc28d4233851a 0x47a198c9890dc6) (w 0xc1c542835702f6 0xb9437582130006 0x157c25583070662 0x22041c487f30f7a)) (q (w 0x8cc439822d0aa6 0x146c5bb847a8427 0x84c36f82f90db2 0x1a7c35b86c10512) (w 0x169433a8073116a 0x1fcc3de81e10c5e 0x131427b83891046 0x220427284e3045a))) (q (q (w 0x2daa109c25b0aa6 0x194c15080c50d3e 0x288c050845b0306 0x1b7428d848308f6) (w 0x1e0417c86d91516 0xc8c27b86310f06 0x139411988730426 0x1ef425584c504b6)) (q (w 0x154c44083890fe6 0x12640f784128143 0x2ec2c386290296 0x12620f7c467097a) (w 0x29dc10d87610156 0xfd404b81ef0bb2 0x28405d84bd0976 0x161c000855308ce)))) (q (q (q (w 0x4f4470813d113e 0x57c1c181428143 0x19ec33786ff074a 0x139451582650cae) (w 0x6d43ec84df09c6 0x4f6405887d00ca 0x50e223866707ad 0x120c1e380c30662)) (q (w 0xe245d689450712 0x1dac4c489a50e02 0x4f43b888f7084a 0x1da449d89a5084a) (w 0x1dac4c4877111ee 0x7be51583c682bf 0x1f9c3d8887b1136 0x1dac0af8989102e))) (q (q (w 0x96c11685ff11ca 0x4f2109c1e1098a 0xfa42b185831276 0x12ec4c4874511ee) (w 0x119c3b587710ed2 0x21f42cc82170bfe 0x2c7a09ec7a50fb6 0x8f40af84cf099a)) (q (w 0x269440d8a6313ea 0x2eb20afc76b1312 0x57c2cc832f0712 0x1dc438088f7084a) (w 0x784255813d0bfe 0x28410988e50aa6 0x11a09ec0010aa6 0xf3c3338b251532))))) (q (q (q (q (w 0x133c2758b2f0cde 0x27d42c181a1078e 0x1dc44c487011456 0xe2453185ff0ed6) (w 0x21ec3d887e7102e 0x23940f0813d1136 0x4f600085530142 0x57e046808f06b5)) (q (w 0x6841e38a2f0dc5 0x1242119c5830427 0xbec25484b7009a 0x119c14a8731178a) (w 0x1e6c12d831b0f16 0xbe40f7404d89a2 0x239403287830f02 0xc8c026887283df))) (q (q (w 0x96c11681ef11c2 0x208c3f987bd098a 0x1364528881113e 0xa5439884a90eb1) (w 0x22d211ec31b0f16 0x1f642b38b2f04c2 0x6a4545874503de 0x19449b87830f02)) (q (w 0x12ec1f48097047a 0x2b1427184e508ce 0x208c3f987bd11ca 0xe24452889f0b32) (w 0x28409e8881009a 0x21ca026c0010aa6 0x8cc3e841ef9412 0x1e0417c8a2b123a)))) (q (q (q (w 0x239402681ef0f06 0x227c41187f30f7a 0x4f44408389114a 0x600085530142) (w 0x1b8a026ca8106d9 0x2864c4898b165a 0x4f625d8a6d097d 0x146a0f7c0a10e79)) (q (w 0x10843af42338e82 0x8e610e8239168e 0x86a11ec29b0601 0xc040b8812705ba) (w 0x1d7c112829b0c9a 0x189210dc1630176 0x86c12d82390bb2 0x166c5fd421b8b0e))) (q (q (w 0x191c27081b68473 0x13dc33780290dee 0x69c1c182390556 0x220c2a98853137a) (w 0x28ac4ec866b0053 0x26244c586ad11ee 0x8b42ff876b0ee2 0x1f0441384c504b6)) (q (w 0x228427b88ad0fee 0xa20dbc001114e 0x1f04413866b16f6 0x262c4a284f70fee) (w 0x7943b888f70d5a 0x18043b589891456 0x2fca014c8ad114e 0x8e642989bd034e)))))))) (q (q (q (q (q (q (w 0x12ec32383e906cd 0x2c944e88467017e 0xe24531805d0342 0x19bc11c85531106) (w 0x209c5158029099e 0x262c27b87f70f82 0x18043b5898903ca 0x18aa014c8a7115a)) (q (w 0x6dc014405d8bbe 0x6de00088a10436 0x220c19881430895 0x154c5d580630342) (w 0x2dec3f88a05167e 0x1f044138a3d060e 0x262c4a288750fee 0x17fc3b887010ed6))) (q (q (w 0x131412d822d0287 0x445084f7115a 0x86c02e86268437 0xa14014405d836e) (w 0x1ad412d81630ebe 0x1e6c2c88317062a 0xa602e80011142 0x209c0a184cd0425)) (q (w 0x154c44187f70f82 0x18043b5898b140a 0x26244c5876710ea 0x2cdc30088530ed6) (w 0x1740148305115a 0x600088a109ee 0xa63378b250eb5 0x228a02ec1691171)))) (q (q (q (w 0x207c3f7889d06be 0x6de32286268287 0x84e19183070f99 0x1bd42bd843d0ba1) (w 0x86e2c782410516 0x432284d30ac1 0x29c40b281668473 0x1b8c49d86610342)) (q (w 0x1dac3b487750142 0x21c427b85ff0646 0x207c3dc87ef113a 0x8e4182831502cb) (w 0x215211cc00104b6 0x21c2130cac3138a 0x5960b28285860e 0x6da145c4f71481))) (q (q (w 0x5920dbc2390002 0x432286230346 0x445481b70472 0x155c1e1814282cb) (w 0x22a4000816511ca 0x1e6c31241438002 0x874210416589a2 0xf540558086836f)) (q (w 0x145a11cc467097a 0x189a150c91b00c6 0x68e0ff84d30346 0x192150c4f70541) (w 0x2fc03142dd8dde 0x50c00088aa862f 0xae01586468003 0x127424b80e307a9))))) (q (q (q (q (w 0xcbe34e84c28287 0x6ea198c0e30079 0x16ac47f41bb88da 0x10821abc0010667) (w 0xd6e2fa812f0d2e 0x1f21afc63f0001 0x6b20d2c33f034a 0x5f4007436787aa)) (q (w 0x5c41b384c2801f 0x16e4069836782e6 0x119c31a8bef06fa 0x232c00a8a4a8733) (w 0x6c1bb8ad08753 0x10041e6c019078f 0xea40b883450986 0x1d6a1ebc4d309a2))) (q (q (w 0xdf42dc83d708aa 0x1dfc3b48bef0c6a 0xd7c2ff835711ca 0x2b043a943578002) (w 0x4c00880150eca 0xf5e2cb85b90126 0x2fbc1be85b91499 0xe64233863507aa)) (q (w 0x2fbc1eb86348733 0x1dc447b837d0682 0xd7c1cc83570bfe 0x4438c43d78002) (w 0xcfc19e834117de 0x154c000837d0636 0xd5e1ab835f07ae 0xa5419e85b70e25)))) (q (q (q (w 0xf5e52b888886bf 0xd141a18bef0719 0x109e5778862881f 0x1ef451d892d0759) (w 0x1cf436888230fe6 0x13dc44684570dc6 0xccc3bf84c5113e 0x103c431831b0732)) (q (w 0xdf41ab80010c7e 0x105c26143578002 0x109e213889e875b 0x1d6420983ab1495) (w 0x5bc1ea443187aa 0xf9a0b7c467097a 0xd9c1ea878d0d4a 0x121e31c827f08ce))) (q (q (w 0x1d62275c3fb0ef1 0x10fc3524553875e 0x15ac09284be8abb 0x20c04085cc8b0b) (w 0x10f41bc807e8b13 0x83c01445ab887e 0x1fc2878a508053 0xf5407683e70582)) (q (w 0x40a160c94f033e 0xe1c373803104da 0xa822dbc765140a 0x50c05f82210afe) (w 0x2aac183882d11f6 0x21743e98803146e 0x118c18d80850566 0xf5431d83670196)))))) (q (q (q (q (w 0x23320a1c94f033e 0x286c5bd8bbd061a 0x1f5c4038a1d12a6 0x15a2110c9450f42) (w 0x59c0cd82e50506 0x884186ca05060e 0x96c30e8621045a 0xc6c36e898b098a)) (q (w 0x46454286a28443 0xb0411084bd1182 0x18ec18d8343068a 0x19843b586dd0c6a) (w 0xd5c2ab85ff0eea 0xacc42a42218002 0x18ec0a180cb0636 0x13dc52b414387aa))) (q (q (w 0x15a643688690583 0x18ec310831b0619 0xb0442c45d18c6a 0xb062b4831d10ba) (w 0xe7c12d858f0ba1 0x8840a185690582 0x1dac36e898b1312 0x1dd43308769118e)) (q (w 0x41ab85570bfe 0x96c25987788287 0xdfc17142218bea 0x2dc0aa81190972) (w 0xc1c1aa88fb02ee 0x19843b586dd0bea 0x167a0aac5ff0eea 0xc144934177881a)))) (q (q (q (w 0x5521bfc62b0aee 0x15a41bf81ff0c3e 0x1dac36e831b0bea 0x18ec11084670bfe) (w 0x50e00081430c6a 0x1e9a0aac9f71059 0x8862fb856f141e 0x1d9437380310205)) (q (w 0x1dac4a28015070e 0x67c2b440318bfe 0xf41ea41038e0e 0x2c34261419f833e) (w 0xc441083fd11a6 0xa5c1838a05004a 0x1dac36e898b0532 0xa64081819f0bfe))) (q (q (w 0x155c11085fb052e 0x13142e185c106ae 0x96c2c7801709a6 0x20b200bc0010c66) (w 0x28cc3e98803026e 0x32c1f380e7125e 0x25141e181e107aa 0x1da4463876b1316)) (w 0x963008773130a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144050660432199899),(4,15089733908562725355524),(5,529900603504439915668638515355),(6,45084876021785),(7,1261055728110739476),(8,113261375897747),(9,113261375938718),(10,113262785314974),(11,23478135667381239496080547899466415614114747719801),(14,131954415779986),(15,8670956115124821647538),(18,38718126615297543503445266582096257083),(20,562164250565698290768409365709772608815108),(21,21545397986826224474102874198336556922632271719656090457128964),(22,130306960498860),(23,45084876021780),(24,337595669013065432708508730191821242933252),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(35,145138219417609),(36,145140366901257),(37,819753550150434983),(38,1053968770736283795),(39,11275534473),(40,13423018121),(41,13423149193),(45,15089778950057228369924),(46,69288098611137740185799565884786868228),(47,1148520721666203814),(48,2793753),(49,2545817330752501710854),(50,1720444883825385534),(51,1148547113099509926),(55,13691617436),(56,17047027771),(57,14942214005766452543494),(58,113261375971486),(59,113262516822174),(60,927837192025522216),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,851282594758877330),(68,8781690634858308944030),(73,1035941175671111782),(74,100065961246871),(75,126457461932231),(76,102266125508775),(80,27985199140),(81,59380540596265),(83,229255422902340),(84,102265185853589),(87,1062978718233223331),(89,128658296758419),(92,169328817414163),(93,129207382008003),(94,21475344401),(96,1035952722691031239),(99,10470203538),(100,1071983718196175011),(102,1765450090820255760),(103,131954080358574),(104,855785096552456355),(105,69521167673662057521463454),(108,170430141227039),(109,120410953269398),(110,10256777031044749778962),(111,10256777044239291965458),(117,9408663734191356371091),(120,819742003801809042),(121,963857191877664914),(122,11807285334449135616032),(125,1017933926738911415),(137,193521361985568),(138,8781713157805590405283),(139,596757225156504625426975752354),(141,15121510078609214046209153087049875460),(142,22971214066318568870453252),(144,1603468391568973844),(153,20670881851),(155,6896781920933231622719789766590468),(158,8117553791813754798236),(159,1531399801005391901),(161,614090199242834866601062776953),(162,210015244574767),(164,1080992568865448047),(170,12544605708823734927414),(175,21475328017),(176,2523181),(177,120960977428627),(178,1153051261811777723),(179,175926021677104),(180,27985199123),(181,27716804690),(183,8597173650677625856159),(187,195719647174733),(191,986399931912011934),(196,15237451980739866558499),(197,1400997),(199,1085494518957334697),(202,140204444549336),(206,9187559462101720678424),(209,1153051812507115707),(210,77077802709064273244840082),(213,71335294173751263377039523),(214,8486470663288624054422),(215,11544076450),(216,11544101029),(218,1612358492768493638),(219,8670956106328527184019),(221,1058466322244468931),(223,124259512377522),(226,10846928735012546469922),(227,10847144907794660253730),(228,569483248557709473859642834972),(231,529895767542884520472601673883),(232,1144046262788374758),(234,968378385838825619),(237,1076460377775333538),(238,162730741145638),(239,1035927981531652258),(242,23891632173),(243,175925887361063),(244,131405465313438),(245,56629412683817),(246,162730472685576),(247,24092885028),(248,1697913690542153753),(249,5152326321277065131352594903883922),(251,62266395108709436267986985),(252,65289669010055928265121957),(253,576948369626382439260745965731),(254,101716705083529),(255,15906726044),(256,480376352324444933156156752018),(265,15496328000635866701883),(267,117661166985288),(269,5152326321579259692758757990015132),(271,990912328102273183),(277,1053946229137195179),(281,53880633655332),(282,9150553436196930125975),(283,1369127825113989160),(284,576946557307708301425872683166),(285,175926021562405),(286,846779545692692634),(287,71335294317890093301997764),(288,16107577515),(289,1513254010252525640),(291,140750106239147),(294,77380144857964063808143528),(301,14832853164),(302,574474002033287802400930152614),(304,1720477324451766382),(308,170431751839791),(309,235302669836370),(310,106663500726277),(314,8560262138234951712904),(320,4827755765672994872631162500858019),(322,16107651133),(323,11807249306751695396872),(324,1369121227842879528),(325,66527702081572),(327,97318457409704),(328,72544109294885952004866184),(329,131953275011240),(336,107598382906308073802039302),(340,169328750395421),(341,20669825053),(343,16175177884),(346,197368511914052),(347,972895731106128019),(352,8486466146493447217215),(353,47832917008409),(358,7600914343464887763102),(365,8670825501388973662362),(366,4685954936511364825120),(374,8855513644349823500479),(376,9371765736944066945092),(380,3449189),(390,792376537183740426608500523067),(395,2545817330752703037446),(399,983013855503596981728575774744),(400,139652339056723),(407,66196437166244044960260258),(408,968380583385440407),(409,17114734827),(410,66526292525078),(411,1153061708111470767),(420,139650796044470),(421,140752254099666),(424,121508518387863),(427,1117025214377279707),(429,8670992152168043602067),(430,140754603040975),(431,77380661380294631497326750),(432,140203705983159),(434,1058466323049701548),(435,70428415481232585808928927),(436,8080601756871784095918),(437,106665178718262),(438,124258908332179),(442,8634067138824441004186),(446,140203907686590),(448,7010591510958326538409),(450,8818584116958682472598),(454,1117005968963780728),(455,13423386818),(456,13691822274),(457,13691846853),(459,140203504820414),(460,77380661380309477790277847),(461,175942530482221),(462,17114800366),(465,20669816852),(466,12027664488512367419458),(467,188022327394326),(468,4746626128467904382927052867879068),(470,995415928266662042),(478,963883583378350274),(479,1035941177416278210),(480,16107839691),(483,7748546848897235337362),(484,9187518980837935972488),(485,7969961829224152318105),(486,945867535265775798),(488,1053942376886517823),(490,1049456924771819670),(491,1053959968669909090),(492,9372026984762097385639),(494,75264155603631956639121576),(499,113261375897751),(503,7969961829224152318098),(508,71032730776550515221758147),(511,119860459299015),(514,72846562340430665466871964),(515,8633995072433504403602),(516,117572721930475793989894150),(519,77380661411839070610841720),(521,102265051635863),(522,1603410121479520324),(527,130306155331784),(528,986391685037899923),(530,196819494387719),(531,93700901641122298884218921),(532,153933775577096),(533,180327356686409),(536,318543013645758195760715427710933231157404),(539,963885232645791938),(545,1720545490481111087),(546,8080619771269689360530),(548,1121523314097201315),(549,6896247069180895982161702070304772),(550,114912791199944),(551,131955422773452),(552,131955422773448),(553,131955422757064),(560,170427993677846),(561,860289795624386711),(562,102265856147493),(568,119861130453155),(569,139653412798563),(572,1053963822665654466),(579,5192928280196778113131461970829498),(582,72846562340430663319314588),(587,972895730032459922),(595,486445390779572297),(599,17181958207),(613,495455339551580233),(628,572015983460802601),(629,8781708649257691111597),(631,495455339551465542),(632,4899282969),(640,1612349146650951747),(641,69823399079013472785457310),(642,28253708355),(655,195720318099492),(659,14027415752),(665,1058450378587398298),(666,124258908332215),(667,77077839584549566758051999),(681,986407080080040137),(686,1076480721894891706),(688,140753260478620),(690,13355938164155175510058),(692,1035945574522626106),(694,572017632728244265),(706,72242062537131904925425821),(708,1080995317913796767),(710,981897980142665815),(725,72241656596165144261968018),(731,3791545952836661345325568009379911410106728507),(740,8121016402),(741,990912328639176863),(745,140753663516892),(749,75263638950665110362030216),(750,17114734782),(752,64685316704144714168991890),(753,855786745148760218),(757,140203236245679),(761,28991832146),(772,7932955736241568268435),(781,1153058407294771353),(795,153937466810393),(803,14351864145614343290884),(804,124259243802771),(805,1035941177617612999),(806,1058450378654703779),(807,14647012050793696116740),(808,927837191354384408),(810,14794631044877875544068),(811,15089787958356128956422),(812,860289794953273506),(813,970660447901263577446470516742),(814,140204444573927),(815,8053252101),(816,3547457),(817,3547447),(820,3252489),(821,8458029753513230748419772664299524),(822,51509674140279809521450803599419424772),(823,14315015698961427202052),(824,118788325313782835046383620),(825,14610163604140780027908),(826,14794640053176776130566),(828,927841590474686518),(829,14351918195407746891782),(830,1582216129875072045039775274549252),(831,14610172612439680614406),(832,28454961234),(833,28253634642),(834,991237),(835,28723396690),(837,3252503),(841,3449113),(842,2695449),(844,3547417),(845,140753663393979),(848,3514711),(849,927843789497942074),(854,3481897),(856,3219755),(860,3547451),(863,3285297),(866,2531625),(867,3449141),(870,140204444623063),(871,227053312335894),(873,3449143),(876,3449173),(877,22817726493),(878,3416379),(881,27985199186),(882,64987511342129665119862930),(883,106663500726289),(888,3219787),(889,927846539149631651),(890,1071985919098437788),(894,981891382267494490),(896,3481929),(897,139654084345919),(898,175929175818285),(899,873800593164091450),(903,1765455589385273416),(906,9408681751339450286230),(910,20669898793),(911,1153058409375260841),(912,873790697559441448),(913,175925820317728),(916,414375150746861588),(917,3514721),(918,1153058409979240617),(920,7932955736241568293017),(921,1148554810351902895),(922,9445854489602069692568),(925,441403346520670244),(927,8781695141206715383966),(929,66196437188764243395567795),(930,3416427),(932,3481963),(937,900826588974825544),(938,7748194937405214223364851924860934),(940,120411020517574),(941,27716763730),(942,1053948976305422442),(945,59380205051945),(946,963883581633183830),(947,195733740118061),(950,59380205314121),(951,72846340961481333518287016),(958,255040736181485135105280311300),(959,1153061708514533596),(964,8855365003568129261726),(965,1144050657008746559),(966,131404995747998),(967,1148549312122773662),(968,990912328102273171),(969,69823399079017871704514710),(971,21103746045493684438857653879073456132),(972,427445830382106748159853238012572407562246),(973,13691756731),(974,1121523864993988761),(975,70126220951341722899071142),(977,66527030706212),(979,8597038522895112151190),(981,20737482834),(983,131957167775890),(985,9408875406121816080445),(987,175926021455901),(989,1058450378587521197),(991,136901614297225),(993,1035948324979753062),(995,8043600154838470156311),(996,21475344413),(1002,8120918036),(1004,1612358492768493606),(1006,8523224525002509721750),(1008,1085498917339250839),(1010,9408915964910835785879),(1012,71939609649239018890903698),(1014,17047437526),(1016,20670013481),(1018,69823399128553068216696982),(1020,126458199302230),(1022,534850550088384564190698979476),(1024,8523364145386782736542),(1026,1144032517013389438),(1028,118210789040275),(1030,1144027566728003710),(1032,1040449724778561682),(1034,981897980142665818),(1036,1148531167764930743),(1040,106664910282911),(1042,69823399110542519071654035),(1044,13208350698567593484329),(1056,1612349146650714147),(1067,93700237423229859704143944),(1111,66527836299302),(1112,8560329705973257412771),(1113,8120975442),(1114,14462598659850004201478),(1115,1582191371073917402547305542893572),(1117,68312389428000567644946627),(1118,1121523315238387913),(1119,19864559623),(1120,1058466873409683663),(1121,66527366266918),(1123,3383607),(1124,68310876628332994337489059),(1127,1144050660902011100),(1128,4058747620859629420617),(1129,1062978719374139562),(1130,127007687327907),(1131,14499483139698522718212),(1132,170982581846078),(1133,13208949749344904405030),(1134,1117024664688066668),(1135,1607807609510068232),(1137,1080990367828598855),(1138,15705358435),(1139,129208120131762),(1140,279256165936971796),(1141,1396172513494884393),(1142,1396163717401862169),(1143,3481957),(1144,170428262178854),(1146,140203705983135),(1147,3481959),(1148,59380540604457),(1149,8120664084),(1150,484583194241451952464452778213042158616580),(1151,17114734830),(1152,17114734799),(1153,486445390779531337),(1154,855786745283059866),(1155,131957302050973),(1156,1630363545428901930),(1157,441403346520711209),(1158,140204444623086),(1159,16107880575),(1160,17047617750),(1161,1071985917487964323),(1162,1040435979809480854),(1164,1148554810352271576),(1165,195720318345252),(1166,195719647010852),(1167,3383655),(1168,31133455732197361558257684),(1169,17614096474918247351157474233877225490),(1170,9187518998432269516950),(1172,139654084378792),(1173,1044962120432017571),(1174,1612345298024849487),(1175,2523141),(1176,3252519),(1177,9150639029325103300719),(1178,195719982514212),(1180,544996034964373574),(1181,3383679),(1182,3137657),(1183,69827109437502),(1184,2924853),(1185,8855193814000227508292),(1186,3416405),(1187,50583373840409),(1188,50583038296084),(1190,2924885),(1191,1049456924771819717),(1192,3514709),(1193,117660227100730),(1194,13208364209366475923529),(1196,66526628167748),(1197,3547445),(1198,16107880531),(1199,2547833),(1200,140754602614943),(1201,20871340073),(1202,131953878827070),(1203,1058466323385409690),(1204,53881573179412),(1205,11806952137353191014462),(1206,1612349146919657510),(1207,22817726469),(1208,140204444623083),(1209,175930383753241),(1210,170432825581606),(1211,120960977658010),(1212,124258908168355),(1213,210015244378174),(1214,238052790722585),(1215,2629753),(1216,3449209),(1217,1153058409979502793),(1218,3514649),(1220,3416421),(1221,3416373),(1222,2302073),(1223,4161241113),(1224,1153058409979633880),(1225,13758865594),(1226,2531609),(1227,8781695141208057897161),(1228,140754603008207),(1229,77380144830929271837483184),(1230,1148531167496429731),(1231,990912328102305951),(1233,196819964190790),(1235,1148531167496462499),(1236,127007687401635),(1237,120410684645538),(1238,8080529691030267969683),(1239,120410684907682),(1240,990912328437940386),(1241,5050909321196418182810300444950690),(1242,1245189),(1243,23892639749),(1244,8634062628077853696147),(1245,1751954682080706564),(1247,186923151482953),(1248,3383639),(1249,1603468390495232036),(1251,579422134822701694150864380058),(1252,170435509993527),(1253,8523224525002509672598),(1254,8892375605650315206863),(1255,188421),(1256,66525956964372),(1257,6789226075724801400982),(1258,932350138709885086),(1259,9445818460806728736944),(1260,8120926227),(1261,8080642289268631748766),(1262,963872586113998934),(1263,968389382095708310),(1264,14832672962),(1265,186923084300365),(1266,70126220762173494508462216),(1267,12544767857102017863738),(1268,1663173),(1269,93700237486278054523879486),(1270,8523251547150365376681),(1271,20670021657),(1272,628946084140266739667064602770),(1273,186923151450180),(1274,195720318304329),(1275,186923151409177),(1276,186923151450137),(1277,9187446938089251324059),(1278,1616862092395864126),(1279,995400533492850834),(1280,195719647010857),(1281,18790686742),(1282,20670013476),(1283,8670965130570749173946),(1285,113812474093747),(1286,534846016505812990894424621192),(1289,572017629976780838),(1290,71335294313361752313847966),(1291,140754602647735),(1292,7343049350197241128486661276581930),(1293,22817685581),(1296,14832697541),(1297,196819964190758),(1298,2547993),(1299,136905372786872),(1300,7896044216645155479575),(1301,23891632205),(1302,205521017735412419855581757444),(1304,13208332681418425950249),(1305,170428262178838),(1306,1396163717200535577),(1307,4161232921),(1308,1153061708514156719),(1309,74962034928279074995142724),(1310,139650460352638),(1311,59380205240356),(1312,66527702040612),(1314,175926021685273),(1315,1441221703773937689),(1316,140203907711164),(1319,53881573179417),(1320,124259512541362),(1321,855787295843999891),(1322,8781690634857772146851),(1323,8120975447),(1325,8338901217047823794363),(1326,186923151450132),(1328,195720318345257),(1329,66527030747172),(1330,9187302805307043135638),(1332,8707921672961711890605),(1333,8560226109437798056007),(1335,1117024663345266756),(1336,1769960285570908164),(1337,579413671530262612657850040474),(1340,1062978718233108643),(1341,837769594772381754),(1342,124259512279187),(1343,594283460808816673717851799698),(1344,128658297348243),(1345,65591974179868388673921171),(1346,172627486793754),(1347,1612349146650828835),(1348,53880969199657),(1349,3449191),(1350,13909124287743207489562),(1351,495452590436925478),(1352,13208364209366475661353),(1353,1612349146650828841),(1354,20669825049),(1355,131953609662523),(1357,1825605044513912662478014958927876),(1358,140754602025023),(1359,140203505017022),(1360,53881573171241),(1361,591806371287867923778055200927),(1362,1035927978377003071),(1364,851282596168188059),(1365,2523165),(1366,8707921669112951431347),(1367,170434436251703),(1368,117660227461178),(1369,990912328102043799),(1370,8634062628077853401235),(1371,1071985919434211494),(1372,66527836299334),(1373,51509674140279809521464314398301536260),(1374,17181802557),(1375,1067481766225600674),(1376,1612349146651091017),(1377,210015244632123),(1378,139654621479032),(1379,1040450275608510659),(1380,8781695141208057520291),(1381,1035930177400258623),(1382,1144016572148334655),(1383,1053944578661408874),(1385,1062978720179642575),(1386,17114734823),(1387,9445818463007429746864),(1388,18791718937),(1389,131953878958207),(1390,8117553796211801292951),(1392,186923151335444),(1394,140754603040999),(1395,59380809293897),(1396,900822188578897983),(1397,25703497810),(1398,837767947586076827),(1399,1396172513293557801),(1400,421968579764885573702872710316746273325062),(1401,1603340298128564265),(1402,1153058409375260825),(1403,206724830806106),(1404,27649335337),(1405,8154447284909244899501),(1406,20106155578099720460747616279288922116),(1407,3137851),(1408,3791251920622138898109324799368320405936848900),(1409,1148549309102055482),(1410,1153058407294886041),(1411,1153058409308414153),(1412,1035927976698961979),(1413,1387235140342431803),(1415,886435798775245876927977603158),(1416,22817759257),(1417,121510666272957),(1418,7932955736791659724953),(1420,972895731106373785),(1422,1085496718383702214),(1423,32947139636540034250833924),(1424,1144016572147818555),(1426,1751945887061426180),(1429,50583038099481),(1431,1769965783800217604),(1439,20670013469),(1440,28253634647),(1441,141304291860606),(1442,175926021586969),(1444,16107913343),(1445,75264192528649149941842056),(1446,1153058409308299417),(1447,1157555411060670666),(1448,8523309081),(1450,186923151335449),(1451,128657222557782),(1452,227064856494162),(1454,77682265618889182166008010),(1455,136355146301539),(1456,19864559633),(1458,8523364151435908554902),(1459,196825936937063),(1460,8523364151435908800665),(1462,1153058408234410137),(1465,8892402627248079429833),(1466,180324806475784),(1469,22817767443),(1470,1121514518809600153),(1471,1121516718168400025),(1476,25234964487),(1479,14499546182396724600850),(1483,544992183921860649),(1484,186922480205849),(1485,229255355883602),(1486,188022327492615),(1487,59380205240388),(1490,130304812990620),(1491,22884925522),(1492,777516413555769102302796169253),(1494,180333329285137),(1495,8892389116999288766630),(1500,140203236384958),(1501,188188346729172904513915453444),(1502,27985068067),(1503,28253323300),(1504,1342104577746755623),(1506,855786745484386458),(1507,441397847620247574),(1509,8117553796212875288733),(1513,9408897926320587399322),(1515,170849024859902946555495235588),(1517,1121515067961442473),(1520,1153058408301404313),(1521,1153058408234295449),(1523,140754602647711),(1526,1144045709810909342),(1527,140754603090127),(1528,8892389116449197318345),(1533,1612349146651181135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108816 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94081c2c10619 0x262c36e866110e2 0x5c300876b0eea 0x17041ab85570c42) (w 0x163c00081430b86 0x16dc351401784b6 0x18e41a2899d0022 0x17fc3b5898b128a)) (q (w 0x9640ac8922804b 0x27c09c835306aa 0x4e615188fb030a 0x15a416082e705ca) (w 0x262c36e8661004a 0x9143b5877511a6 0x121c2b085ff060a 0x155c2af84ab002e))) (q (q (w 0x50c2e185c106ae 0x8b426984c50002 0xb9a00bc25b0b1e 0x1b742b480258582) (w 0x5bc41086010ed6 0x18ac0588305010e 0x4642b7856b0bf6 0x5c25e80bb0976)) (q (w 0x5e0a183570aae 0x1ec13680311409 0x12cc2c78a790e0e 0x119c23684c504b6) (w 0x17fc3b5898b08de 0x2c658186e28063 0xf9c01e8aa303f5 0x18ac31989930f4e)))) (q (q (q (w 0x5662e185c10c46 0x52c00586330c4d 0x7fc2b584bf024a 0x72092c5c102b2) (w 0x8c409c41598026 0xb0417282a305ce 0x262c2af84ab060a 0x1dd4330876b0dba)) (q (w 0x16140ff41398bfe 0x4940ac81390c56 0x11542fa83570162 0x1dac237846d0bf2) (w 0x5c23380310bfe 0x40a185c10b86 0x59a00bc3570ab2 0xa0c2ff87750cc2))) (q (q (w 0x14440cb818d04aa 0x188412d8a0b0bf6 0x431d831b0c6a 0xc61ab801710e2) (w 0x641fb81310985 0x262c08140b18106 0x21c43ba86610dba 0x18ea081c6010ed6)) (q (w 0x2c40188139868e 0xc626980010106 0x18ea0a1c3450c75 0x23941eb416f86ce) (w 0x23ec23b875a830b 0x636300876911ca 0x29bc12d8103060a 0xc41d4814302de))))) (q (q (q (q (w 0x13141ab80170002 0x18ea018c4d309a2 0x2ad407841038686 0x67e1ea8431093a) (w 0x29bc43883070319 0x204081819f031b 0x155c0008031010a 0x13442628357002e)) (q (w 0x20c4ea403189a6 0xc430e863483f7 0x241c31540318002 0x2cc04381310443) (w 0x8e411040878286 0x12f41ea816f0826 0x1dac36e80248287 0x50c14288710c02))) (q (q (w 0xc425e8119010e 0xd5c00b85570002 0x239452b888a8003 0x1b941d58400804b) (w 0xf5420980ab00d6 0x21e501883a8063 0x32c2ff8773130a 0xf540a1c0e90157)) (q (w 0x5c262818d02df 0x2bb2118c3570aae 0x5bc0e78aa90442 0x12ec21e82ed0b9a) (w 0x15642ab8231097a 0xd5c00b80010b12 0x6342ae819e82df 0x155c26284d109a6)))) (q (q (q (w 0xd5c00b80010b12 0xc4012418d82de 0x63425e84bb087a 0x42c4855702de) (w 0x1da2000c357002e 0x29fa012c5ff16b2 0xc6237846d135e 0x5c00084550049)) (q (w 0x222447688388003 0x2184577884e802f 0x5be21e8400804b 0x23a20c6ca03105d) (w 0xc5a0cfc0d7017e 0xd5c45441cf818a 0x163c53c40018002 0x91a110c25b0966))) (q (q (w 0x8ae0e588c90456 0x8c625d83510985 0xe3211cc55d05d9 0x8e431c42459202) (w 0x255442b42398c6a 0x1a042f988f70cc6 0x124404b8230848f 0x9b61838a8884b3)) (q (w 0x96623382590925 0x220a141c5c10d45 0x9fc06942858712 0x8e431a836706ba) (w 0xb0612c860b0c72 0x18e431a81fb05d9 0x223c4a3883e86a3 0x222c253887e86af)))))) (q (q (q (q (q (w 0x12ec04b89fa86cf 0x2e7a1bfc467097a 0xe2443f43878712 0xb04000439f8a2e) (w 0xd1414142c188ce 0xa0e31c8635066e 0x100403584d115b9 0x4f64cf813c87ab)) (q (w 0xf5e51e80711561 0x220c42983211215 0x103627b8aa087ef 0x210c43384f1105d) (w 0x2e9c23d443180e2 0x45bf8430894f 0x12e62a789288967 0x12ce00083d70966))) (q (q (w 0x1314570897d0e35 0x67430580c30696 0x2444242846704b2 0x21fc00082ad0956) (w 0x15542a888711156 0x20c20cec0010966 0x12ce4338ae9146e 0x41eb85511221)) (q (w 0x214c278883e8a23 0x127c21845179106 0x12e4000851104b2 0x1c0c4b244318002) (w 0x154412c849f0973 0x428884310aaa 0x241c09e419d833a 0x4f631e86390c46)))) (q (q (q (w 0x443a98a890e41 0x23941a28819133a 0x11bc0b784c28863 0x43425245118032) (w 0x1844506410d8c2e 0x5c428880c7021a 0x10c41a3846302da 0x292426884d3060a)) (q (w 0x175448080530efe 0x9fc2a786cd0666 0x6741ce863d0c72 0x11b405844318002) (w 0x28dc32840b193c2 0x9fc18d82830b82 0x2a3a141c639068a 0x130c22a85e10366))) (q (q (w 0x2cc288446393fe 0x118c4c788368a23 0x134428888e5090e 0xc6c176843d027a) (w 0x156c58282830c72 0xe742cb863d0862 0x118c3d98001033a 0x27fc47284870b2e)) (q (w 0x10f409e84d10a22 0x156c582828305da 0x18f431c8431073a 0xf7a231c19d0002) (w 0x11b44f084630c22 0x134428889ff0986 0xbb421e8439027a 0x2c143c6804f0506))))) (q (q (q (q (w 0x10c42ad8639068a 0x674000839d0c7a 0x22744b18024809f 0x13c012c84f10e2) (w 0x15ac25f404f8862 0x10c631e839d0c46 0x802231c389094d 0x1d400880cf049e)) (q (w 0x281c0ff8561142a 0x96c269827f0b82 0x17e41158030819f 0x10f44ff84c30bea) (w 0x96c06782ed0a22 0x15441ce827f09a2 0xb4c31e8639068a 0x4942ca40318002))) (q (q (w 0x11bc236899304a6 0x188c31385f50bf2 0x18f41ce80310696 0x42a885550582) (w 0xe2415a8ac08063 0x131444e888b10fe 0xd441a381710862 0x15542a882c10062)) (q (w 0x18e413f8597009e 0x40ce839d0c7a 0x21a451b88328003 0x13e27b84628063) (w 0x127c067c2d70c31 0x6765a08782824b 0x130a100c3450ec9 0x34c0b88173035a)))) (q (q (q (w 0x20b2069c4670936 0x7ec31d41ad863a 0xa0e14186348457 0x29aa15ac2d70c29) (w 0x3fc245837b0086 0x25144c286a113e6 0x35451a86d10dae 0x34a160c45702fa)) (q (w 0x18d431c8bef0b72 0xd742e180d286a3 0x34e31a82390c72 0x134428883c70801) (w 0x2fbc199834b0986 0xe6c54d8a848473 0x1b0c36f8a1b027e 0x1d6c34187110dd2))) (q (q (w 0x28dc41987fb033e 0x28dc416419f860e 0x2f1c32f819e878f 0xb0c42a419f878e) (w 0x67c218c869105e 0x91c585419f91ca 0x17cc361866313d6 0x219a123c8e50eb6)) (q (w 0x215442181eb0712 0xb5c250824710da 0x5c411c8455033e 0x17f4255834702ae) (w 0x18e413f831b0b2e 0x18f43098615073a 0x55e19986cd0002 0x1d7418384ff12d1))))))) (q (q (q (q (q (q (w 0x1a8c04984570186 0x26743b286510022 0x55c57a8819068a 0x4366833317de) (w 0xe7431e863904fe 0x259416b802482af 0x55c30a86390636 0x2c20cfc0010c7a)) (q (w 0xe7421e813d09a6 0xbb4252843907c2 0x2bd4309815701a6 0x1e3400086150f7e) (w 0x18e41ce819f068a 0x67c57a82830c7a 0x21d2058c63d0002 0x20ca069c86909be))) (q (q (w 0x1a0c15284570186 0xd5c31887830d8e 0x18942f383050b2e 0x134c12d82af051a) (w 0xf8209ec8e5098a 0x275c21d843503fa 0xe4425f8375094a 0x11b40a586150c26)) (q (w 0xd2c31382af0b22 0x1c20abc6430c46 0x2c843218157027a 0x4f6058800101a6) (w 0x67e2f78ad70899 0x134c12d828d055e 0x18541a582d909a2 0x409e84671306)))) (q (q (q (w 0x186c038413d8c86 0x1894125819e8473 0x1344269825b055e 0x21421a824c848f) (w 0x12fc1ba82d702de 0x1644236814b0c2a 0x188c1a58627055e 0x8e4069416f8c86)) (q (w 0x4f40b782471306 0x4f632180b10002 0x1c44348947105d 0x134c1578625060a) (w 0x2bd43968157098a 0x2c43218001027a 0x260c123834a827b 0x190c000813d08ce))) (q (q (w 0x8842878978827b 0xb641ed820303be 0x17bc12786150c26 0x91c12585e70b5e) (w 0x174c2c3862504b6 0x128430941578c86 0x190c2e9824702ae 0x55c39683d682af)) (q (w 0x4f42e982471306 0x4f605880010c86 0x20ec43f84f1109d 0x5be1c4885682af) (w 0x8e6058813d0971 0x2b0c3c1895d0d05 0x2ac4123c14911ca 0x24a416b879d1156))))) (q (q (q (q (w 0x4f405880010472 0x93e19189648473 0xc8c561819d0061 0x22ac0a488e5033b) (w 0x19ac418428381a6 0x1fec3ca87cb1072 0x1e0c3c086c713de 0x52447283071586)) (q (w 0xa0c24d88ab10e2 0x4f400082d30c32 0x8e412d822d098a 0x4f405889290162) (w 0xa0c5bf89108507 0x8e611c80b1027a 0xc62141c4190b29 0xd5e141862b0296))) (q (q (w 0x524558819d1155 0x2c4472813d1156 0x20c24d864a833b 0x104c09884930932) (w 0x12ec059835700d2 0x4f40ce8467097a 0x91c45540b38472 0x22ac558813d0162)) (q (w 0x2a120cec13d0162 0x8e61918ac315fe 0x91e09e80b11221 0x6743ce82d71251) (w 0x4f405880010166 0x2c409e88aa8167 0x67612788708163 0x125c2b980ad14a1)))) (q (q (q (w 0x188430e81ab04aa 0x7f40fc84bd04b6 0x1efc08282d9012a 0xeac1e089e91696) (w 0x124430c86130462 0x2b6233849b0926 0x96424f819d0161 0x4f40598247015a)) (q (w 0x2c7c15040018002 0x1772056ca1b0ece 0x1fcc03140b18636 0x13b407a40b39046) (w 0x1fc40d48b2f0d7a 0x2cc51d83070546 0xa941518aab017e 0x1ba418388230f7a))) (q (q (w 0x223422b875b0d86 0x2ce44f88a509fe 0x3d631f840f0bb9 0x295a059c0010165) (w 0x28ac225413d91ca 0x11dc3b381a10357 0x222427f86e308ea 0x4f4443880f0fbe)) (q (w 0x262c49789451312 0x281415286030ed6 0xc1c301876b1316 0xd1435140b38166) (w 0x240431a85dd0b72 0x70c4b641f98c7e 0x24b4337867b0b3a 0x7f627f8a1b0ece)))))) (q (q (q (q (q (w 0x7e442a8aab01b2 0x23dc46384df10ea 0x1da44c489451316 0x21bc301876b0ee2) (w 0x21cc3eb886912a6 0x2cc3d0880710da 0x84c23940b38002 0xc8405640d989ea)) (q (w 0x1e62056c7f7104e 0x295c4bd80bd0fbe 0x2cfc18383231586 0x7e405688a083f3) (w 0xa9459f80bf01b2 0x1b7449d8661125e 0x26044c489451316 0x180c3b587690eea))) (q (q (w 0x2b142af84ab060e 0x405983330b0e 0x2b6059833301a6 0x16c337870b0055) (w 0x286c3b381a1062e 0x22a2015c0bf08ae 0xb2056c0ad0002 0xb84590402d84a6)) (q (w 0x34e287848c8167 0x295206cc1d90a05 0x281c05d41f98a16 0x6962e181a48427) (w 0x20a2088c7fd0221 0x8408e424789fe 0x4762fb81f28043 0x1e620f9c08f0cb5)))) (q (q (q (w 0xa64304424f8866 0x3ae14c80ea84ab 0x472010c08d0041 0x133c23e411d853a) (w 0x6c14f4259818a 0x2dec15043178032 0x153c250891886af 0x190c2a882b486eb)) (q (w 0x27bc3f8882a856b 0x155438f4391860e 0x54009875287af 0x107c2f343db8022) (w 0x27bc41f43e18bda 0x81413781de881f 0x73c15142058412 0x6fe28681be839f))) (q (q (w 0x134c3cd82af0c49 0x826321869b09a2 0x15f2209c5fd015a 0x88c0d2850d07fa) (w 0xff41b441a58b86 0x12842aa80ce8447 0xa740978bd2819f 0x59431141a5834a)) (q (w 0xd9c30d883a82cb 0x1a6431b436993f2 0x186c38d88611076 0xd9e1b3836907ae) (w 0x91c33884e11169 0x1ee44a1838b125a 0x964427881f0fde 0x1ce448f895112b6))))) (q (q (q (q (w 0x213c530872f0e6e 0xb0a123c45706ce 0x186c430883b095e 0x165c1ce42c387ae) (w 0x213a1b3c87f0996 0xc141b382c311f2 0x228c12384c50c4e 0x222c472863d113a)) (q (w 0xb0e5408a7c848f 0x68c2bf8413048d 0x17f4056863d02ca 0x91c2098910848f) (w 0xd9e14a8a64848f 0x14021b4cb610ffd 0x2f1411443a18742 0x15f44d7832e8453))) (q (q (w 0x19e41b58714865f 0xdae03a801507ce 0x27da1ebc4b705fd 0xf5c5344413974e) (w 0x7fc30e8bca87af 0xa741f783fd155a 0xefa20cc4670536 0x38c097849512ce)) (q (w 0x29440df850f07de 0x2f8430c85550832 0x107e16b849f08ce 0x10d601e803f0595) (w 0xcec4b380770595 0x10d40ea812f01da 0x3ec16981bf0a1e 0xf641034077852a)))) (q (q (q (w 0x29a410d86f507f6 0x62c0d780690b1e 0x183c24d8051040a 0x17ec14d84190c16) (w 0xa4203bc07708ce 0xfbc01f807d0c16 0x1e6c30f823e81f7 0x259c228835b0c42)) (q (w 0x143423380fb025e 0x30424840fb8a1e 0x183c1f7812f12ce 0x119c028838f01f6) (w 0x91c03b850f0a1a 0x1e6c1fa879081f7 0x8161ad81d58c42 0x143c07d849b07de))) (q (q (w 0x91c23380770a1a 0x3ee0d1816480ef 0x1554309407780ee 0x107c03b41a38936) (w 0x143c1e54077848e 0x119c20c8a51037e 0x6fe0ab80fb093e 0x81607d82050f5d)) (q (w 0x17ec0df849b0831 0x1dc23380fb040a 0x3a44e94077848e 0x8161398206837f) (w 0x119c24880970975 0x6c612881b0840f 0xdbc10dc0950985 0x8fe23384910926)))))))) (q (q (q (q (q (q (q (w 0x280a128ca031059 0x52446c438f932a 0xca424980cb0566 0x119c5bf88ab10c2) (w 0x6d21e5c077048e 0x228c44e83d993fa 0xdcc1f780d10636 0x3462338759072a)) (q (w 0xe0614a83390701 0x1dc16980d11155 0x34612384670a6a 0x186431082bd05f5) (w 0xa542ad82070c26 0xa4a103c4670926 0x1bcc14082fb0496 0x64c0cb8207075e))) (q (q (w 0xa543ac837307de 0x91c06884670a6a 0x11e2068c07703a2 0x3c426184bd0106) (w 0x119c249823f012a 0x205c09b8836812b 0x252103c7b10fce 0x1dc12383cb01a2)) (q (w 0x11042688452812b 0x12dc1a540d18976 0x65c14883010c16 0xddc3cd807f0396) (w 0x3bc1f380d107e2 0x127c24d80510932 0xe042338535052a 0x72c03f423f85a6)))) (q (q (q (w 0x123c060837306ce 0x119c29a823f0936 0x9040ef85da8397 0x5cc17f85e30316) (w 0x27ec24c80f10102 0x62e24f849b00a2 0x2274451832907b1 0xe540c541df90c2)) (q (w 0x134412d81df0f36 0x126c233804d06fe 0x2624500418b848e 0x5f402280ff0d22) (w 0x11643f883b109e 0xb3c451831b00c9 0x1fc47b81930f0a 0xe5406083730a46))) (q (q (w 0x239402280cb0932 0xa540a4889d009a 0x72c12384670a6a 0x126c455849f03a2) (w 0x91c233804d012a 0x15b4427404580ee 0x227402288610316 0x13404a88ab0292)) (q (w 0x11603b824708ce 0x1de26184790979 0xa42022c0450001 0x1554092409580ea) (w 0xf8c20d844e8317 0x25c10d419387ca 0x72e23384910926 0x74623389fb0985))))) (q (q (q (q (w 0x1120efc0e30929 0x9cc14740458412 0x294210dc5ef0bca 0x114000423f853e) (w 0x9061a682cc808b 0x1262140c49b17b5 0x1942149c041007a 0xaf61ed807909e2)) (q (w 0xbb43c6843d03a1 0x3ec31c8be7067a 0x114000863d073a 0xd443094001848e) (w 0x11400086410732 0x20c1114001848e 0x1b0c15141d18102 0x2f842ad86128447))) (q (q (w 0xa8e14e89ac848f 0xb3629d843f0a79 0xbb621e843b0a71 0xbfe29e81e90a71) (w 0x721a5c1ff1559 0xf5a1a6c50b0a12 0x96c26981ff043a 0x26ca1a8c4d10f36)) (q (w 0x12dc48283678b9e 0x96c57d835106f2 0x40b1834c86e7 0x13444dc834c86ef) (w 0x173a1a6c50706ee 0xdde29e853904fa 0x220c429800d107d 0x13e40d3823286f3)))) (q (q (q (w 0x5fc25d42338712 0xdfe042808308da 0x16ac1db817f01a1 0x17ec14d829d023a) (w 0x134412d839315f6 0x41a880850106 0xa6c40889fa81a3 0xa4a1c0c5fb0a6a)) (q (w 0xe041c9c5090a16 0xe662338163097a 0x20444e3837306ed 0x26e414d811d0702) (w 0x119c1a8853514a2 0xe4a08ec25b09a2 0x119c08e85071372 0xe4c068411d89a2))) (q (q (w 0x124424c849b14a6 0x13443cd811d0776 0x4488839908ce 0x54009829281a3) (w 0xdce1db88ba823b 0x4b417f836f0081 0x14f217fc4bb097a 0x3421c0c03f0082)) (q (w 0xdbc1bb40d18412 0xbd426984c30696 0xe0423685fb05fe 0xdb6237836c85ff) (w 0xd2c37a807b17d9 0x9ec2a042f385e6 0x27c41b7836704fe 0x12f426184d305e6)))))) (q (q (q (q (q (w 0xbfc2fd853505ea 0x183416542f386da 0xfc03d80fb069e 0x11b44d5803d13e2) (w 0xdb417f82f30bf2 0xa6c5288910807b 0xd3400080d1007a 0x11bc1c0403d8002)) (q (w 0xeb44dc403f88da 0x17ec3a1807e85e7 0x34401e89af06da 0x1e6c10c830085eb) (w 0x86614d84d104b6 0xbfe21e843b03f1 0x18aa10cc219097d 0xbbc25a81990362))) (q (q (w 0x152c17f821905ee 0x20c1a781d7059a 0xa6c2fd803d010a 0x6c606882f50002) (w 0x8661fd85bd1225 0x85c48e81a7109d 0x257423e871711de 0xf7405b83f7042f)) (q (w 0x14fc16281d3016a 0x85c061883a816f 0x183416580e11156 0x2dc2a585490a5e) (w 0x2afc0b2834f1012 0x20c068879b0842 0x141c2fb84f5010a 0x58c4f08417098a)))) (q (q (q (w 0x130c21d843d0782 0x142c284807f025e 0xf40d885f50002 0x4bc1798162807b) (w 0xf6104803c816f 0x34610e858b0aed 0x386139826f0a75 0x1ec14e82290605)) (q (w 0x17141ce41658102 0x826000803d0363 0x4210bc33f0bd5 0x401e82170362) (w 0x82400a801c8453 0x8a4000803d042e 0x8240d880128413 0x6c601e8001042e))) (q (q (w 0x4c1de85c70191 0x16c439f40c98036 0x19043998bef0413 0xf400081b10a86) (w 0x6c431e8be68363 0xac443041b1807a 0xb4c12e89ec8453 0x150c104425d83a6)) (q (w 0x9be585886c8413 0x5c426183cd00ed 0x7a41024273868e 0xbfc2034095812a) (w 0x13e43b1417f82fe 0x5fe0bf8444840b 0x8aa166c29711a9 0xf5411842ef8b8a))))) (q (q (q (q (w 0x14241b9801485e7 0x1424285807a85eb 0x4ae095807685ef 0xeec177880902fd) (w 0x94c141417f810a 0x189c4838ba484a7 0xcfc31d42838c46 0x1424285807c85ff)) (q (w 0xfcc03d8130868f 0xdbc03b413180d6 0xd36261834b8876 0x4ae00c812b0751) (w 0x298a015c02b11f5 0x21bc433846509f2 0xd9e27c8a56869f 0xdb6236836f0889))) (q (q (w 0xdce00c85090a82 0x71c1438b2f1601 0x1aa433480490562 0x2f403988b50cfe) (w 0xd406b80d5027e 0x1dc4356876b128a 0x1dd43308769118e 0xc2446b40d58bfe)) (q (w 0x273c06a8860838f 0x3241ca83c3066a 0xd1c03e85410302 0xc6c29082570102) (w 0x12142e3827b0686 0x60c50240c9810a 0x251402c84cd1602 0x166301876b1316)))) (q (q (q (w 0xc241a9822f05c5 0x35402c866e81ab 0x1a7c08f88710562 0x4fc05e86750cf6) (w 0x2704330896f173a 0x1dd44a286dd118e 0x115c301876b0ed2 0x218402cc4dd09c2)) (q (w 0x95c25580c90136 0x137427083430636 0x85c1b98ad51152 0x171c2f5827b0102) (w 0x3262dc88fe8137 0x13740f286db0cf9 0x7f20c1c89b09c2 0x28ac0c141fd8db6))) (q (q (w 0x21820c1c8171136 0x262c270881f03fa 0x1da44e08b9d0306 0x26244a2896f08ae) (w 0x17fc3b888f70ed6 0x15640c988e283fb 0x3cc0058109020a 0xa5402f82cf0606)) (q (w 0x148c1ca88a303fa 0x7a413c82a30306 0x25bc5ce82ff0b2e 0x26244a288f71382) (w 0x17fc3b587710ed2 0x95c040808511ca 0x69422b84850136 0x2b2005c8a9067e))))))) (q (q (q (q (q (q (w 0x121404d800b027a 0x3ce242856880bf 0xc74336800500b1 0x21c4430800589ba) (w 0x170c081881f113a 0x27044b78b9d00be 0x1dac3b48945118e 0x115c12b84ab0bfe)) (q (w 0x26c242800b015a 0x32444e400b8192 0x324445405f842e 0x254427409b8016) (w 0x155c08381091522 0x124437280f110c2 0x2394291839501b6 0x119c05b82170102))) (q (q (w 0x18ec2cb8085034a 0x1dc447b809b067e 0x17e02f80c90c06 0x222c043c0e9010d) (w 0x32c3018773130a 0xd8414a81e9059e 0x20404280c900be 0x222a02fc33f0016)) (q (w 0xc2c01440958016 0x28ac17382eb0476 0x1dd44c486dd0cc2 0x298c301876b0ed2) (w 0x21c4451887f09f2 0xecc40f87ef0f72 0xbcc03b80db0232 0x171c18d827b06e6)))) (q (q (q (w 0x17c04080850bd6 0xdb2014c09508ce 0xa245a240f18032 0x46424e80d51076) (w 0x1aec0788077077e 0x32c59280db0926 0x198411482b30382 0x1dd436e86e3118e)) (q (w 0x17fc5cb876b0ed2 0x228c4308a9709fe 0x1fbc3dc889d10e2 0xa423382570102) (w 0x356042805f012a 0xe5406d80cb010d 0x227408185970a46 0x1dcc4c2877111ee))) (q (q (w 0x228c2ff889d09fe 0xa604a802901aa 0x1dac36e8a8510e1 0x119c25e85ff0232) (w 0x9dc37a84d31116 0x2c2f585070636 0x32401485c300be 0xefc24e89648017)) (q (w 0xacc06580db0926 0x21842ff8769118e 0x119c31d831b0426 0x170c081800b0136) (w 0x17c04280c90052 0x2c06488a88017 0xa651b883c8017 0x2c00085c70739))))) (q (q (q (q (w 0x17e00a81588017 0xbd2043c3891101 0x1fa04ac37f1442 0x228a04dc09511aa) (w 0x32644588a906ce 0x17e414d809500fd 0xd419a87de812b 0xe9c3ef40d58072)) (q (w 0x1e22078c039006a 0x40e1a2899d1032 0xac2064cad50191 0x4f2082c1c3064a) (w 0x24043b2413d8192 0x28b20c1c63f17ce 0x1d6c1cd81c11456 0x60c434831d11e2))) (q (q (w 0x262c46386611556 0x1dac3b487751312 0x222c44384ff0c06 0x1ea440787df10b2) (w 0x614064800b027a 0x2f9c12241838192 0x2b40c2c8a90c7e 0x2b6064800b0306)) (q (w 0x222c2ee89010401 0x326056800b027a 0x32405680f51151 0x864275832e815b) (w 0x141c1a0808907f6 0xd42064ca9f0b76 0x1ec0b181d506b6 0x3d6096853301f6)))) (q (q (q (w 0x8742bc40fb83a2 0x4f64d883650c3a 0x24c1fd89130f86 0x5aa0b1c8f50192) (w 0x26bc09e416b88ae 0x58a09ec3fb1226 0x17fc3b4863502d6 0x6da0b1c0ad0016)) (q (w 0x1ec0b5c36503aa 0x74409685330f86 0x17451141838126 0x137427086e709ee) (w 0x19e400880150026 0x1761d0894512de 0x14cc03d846f02d5 0x60c02e81d1025a))) (q (q (w 0x5ae00580c90c72 0x5ac1a0805d0125 0x17fc3b5877111ee 0x17042cb800b0192) (w 0x87a02ec0ad02c6 0x7c1b5825b07ea 0xcf414a83970f76 0x3ec3b2401f855a)) (q (w 0x4f431a40c9872e 0xd0406440fb8b82 0x7c07d805d0eca 0x3d200fc0ad0016) (w 0x3ec1c681d10682 0x7e056800b003e 0x1202ec31d01e5 0x231c02e82b10386)))))) (q (q (q (q (q (w 0x1da43b5894512de 0x6e442740058bfe 0x15041de854d00b2 0x23c415981b301ae) (w 0x141c19984ab10e2 0x1663018769118e 0x231c02c89c90a75 0x218428386030ed2)) (q (w 0x7c109831b0666 0x227202cc0ad0c76 0x2f44388005800a 0x1dd433080d50636) (w 0x7c05683330bfe 0x2b419988610956 0x2aea02cc63b00b2 0x21b426e83a100ba))) (q (q (w 0x231c3b888f7100e 0x1202ec5ff0ed2 0x1dd4330831d017a 0x1dac4a2896f00ba) (w 0xdec4ac40058bfe 0x17605d81bb098a 0x165c255800510c1 0x1642dd801f01aa)) (q (w 0x222002c0ad0666 0x2a7c2dd8507068a 0xccc081863a80b3 0xccc44e40898016) (w 0x17202cc00b00b2 0x1dc447b845716ce 0x440ac405d8bfe 0x88455940bb8016)))) (q (q (q (w 0x4cc0cc40c98462 0x143c0c680c90ae2 0xb3c03d80cb01ca 0x165c51181b301d6) (w 0x16402e80bb1042 0x262c00f80890b2e 0x1dcc4c2877111ee 0xccc00285ff0ed6)) (q (w 0x2c1998103015a 0x222a002c0ad000a 0x1600280ad0666 0x122c065811112c9) (w 0x128c2ff87691382 0x2a40a383950762 0x196422a84bf03f2 0x15f45ae81ff0c3a))) (q (q (w 0xccc2838ad309d6 0x7ec31a831b0106 0x170400f83fb0c76 0x2a3202cc0ad000a) (w 0x12fc30283070232 0x15f430e88690416 0xc6c2838ad300b2 0x17041fd863b0c6a)) (q (w 0x16056801f000a 0x13dc36d802b1409 0x12ac44e881f060e 0x26243b983330abe) (w 0x25bc3b888f71316 0x15a42ff876b128a 0xccc002888b01aa 0x11ea002c0ad003e))))) (q (q (q (q (w 0x7e4a2898b039e 0x14015c3331151 0x1e3c06d4005815a 0x39c055405987ce) (w 0x119c261834b01b6 0x17742e68059025a 0x16600580050c76 0xd044d380150525)) (q (w 0x2c05b805900bb 0xa4a02cc00508ce 0x1084469805d0c9a 0xd942c7821d062a) (w 0x4408e405d88ce 0x21c451988608113 0x32c3008769118e 0x173402c83b901b6))) (q (q (w 0x2c002863b0bba 0x21c454b8a848153 0x464301876b0dba 0x16423380a900ee) (w 0x204202cc0050bba 0x14dc06d891504aa 0x17742e680590fca 0x1423380890c76)) (q (w 0xd3406d40598016 0x2a6233817302e2 0x2c233808900b2 0xc344384059800a) (w 0x1dd44c586dd0cc2 0x188430e86030ed6 0x2b9418d85cb04b6 0xccc2338089153e)))) (q (q (q (w 0x2c002805900ba 0x6400d823e8157 0x2c02e80c1077e 0x15ac5a74019800a) (w 0x2ac00c8058815b 0x2de55c886c8033 0x2dc55c8b0912d5 0x32607389de8177)) (q (w 0x18043ba86610175 0x2241ca80190192 0x165c005805d08ce 0x2ac02c80050c76) (w 0x63451982508033 0x1da43b988c7130a 0x36c06580e70c02 0x2c02e80890032))) (q (q (w 0x6602c800508ce 0x464105830705d1 0x30404b84c30af6 0x1dac36e8639015a) (w 0x36c1ca85ff016e 0x119c044801901de 0x174055863b0b2e 0x2b6005800500b2)) (q (w 0x6cc0f0852b040d 0x208416482cf05be 0x2b41e183ab0192 0x25144c588f7130a) (w 0x17fc3b587710ee6 0x6407780db072a 0x2ac00584670112 0x66002863b0b2e))))))))) (q (q (q (q (q (q (q (q (w 0x324199831b12c9 0x84c05580db077e 0x640b9805900ba 0x14233800b0112) (w 0x127404a809a8033 0x124406d808301c6 0x94202cc4670776 0x1dcc46389850566)) (q (w 0xbbc02c86010ed2 0x32c5dc831b0016 0x1400c83bb01b6 0x202416287e880b3) (w 0xeec2e280db00b2 0x16600c80051772 0x41c0848291109d 0x36c2488a910366))) (q (q (w 0x165c21f889d0a4a 0x2394233800b0c76 0x17fc3b888f70aae 0x64002890100b2) (w 0x8b41c481aa80bb 0x96c0e087b910fe 0x2f42948425098a 0x10ec451889d0976)) (q (w 0x24044728467072a 0x2abc06d40898636 0x198402e831b0112 0x26244a288f7118e) (w 0x1dac3b887690eea 0x240402c88610bfe 0x154a02ec019000a 0x64002805d093a)))) (q (q (q (w 0x22625481ca80bb 0x2241d7804d0dc9 0x20c002846700ba 0x4e2026c0590032) (w 0x20c005804d0aba 0x36a026c019000a 0x24041b0843f0286 0x1760268019000a)) (q (w 0x2592044c2c30889 0x22421d80db01d2 0x1742ae863b0636 0x20c2338059009a) (w 0x13600c80051202 0x1dac36e82eb10e1 0xc6c2bc820b0bfe 0xe5c07d81190c3a))) (q (q (w 0xfec1ae89671182 0x2404233804d0b82 0x8aa00cc019000a 0xfc44ed404d8aba) (w 0x20c23383bb02fe 0x17621d808880b3 0x22600c800b0309 0xe3405485dd1151)) (q (w 0x25600c80050016 0x134041846700b9 0x3a4014405980b2 0xc6c026805901b6) (w 0x1404a855d0c76 0xac00c808910e6 0xb0401840058032 0x94c4cf40199076))))) (q (q (q (q (w 0x1314014c6230c4e 0x2b5421883c70032 0xef45a683d30636 0x5c41a6899908da) (w 0x2a41a285310c26 0x41ce85bb0f1e 0x140d8863d0c72 0x2c008805e8033)) (q (w 0x431e899915aa 0x2c139402b800a 0xe742dd89990362 0x18e401583450002) (w 0x191a005c0050c7a 0x4fc337838316f6 0x286c4f9836901e2 0x1ab435086ed12de))) (q (q (w 0x1b5436b86d3128a 0x222c43088f10da2 0x43c308853d0366 0x8b4063810d05b2) (w 0xc6c141825b09a6 0x11542fa816d02e6 0x6c443880530302 0x11b403d80190892)) (q (w 0xd1456a800b08de 0x16ec31e86390056 0xf740028001073a 0x131426889e1089e) (w 0x11bc03d84490052 0x18e456a800b08da 0xe742dd863d1332 0xac00c80050002)))) (q (q (q (w 0x18e42dd802b0152 0x14000863d073a 0x440988400800b 0x2e0088077088a) (w 0x286c26e84e10cf9 0x25144c587670db6 0x115c303876b1312 0x44009875c8033)) (q (w 0x27bc4174029802a 0x5740ad82b28057 0x451388aa809b 0x1665a1861280a7) (w 0x1c9c1e7802109e5 0x8638b89450e02 0x221202ec4591131 0x135202fc45908ae))) (q (q (w 0x152c12e40778846 0x2262a586148107 0x3e4768a25001d 0x11fc06182b5107d) (w 0x26e26c885a812b 0x2a6416897310a9 0x18c43c186d90905 0x18603081008157)) (q (w 0x216a056c0b30561 0x1f1c44240b78652 0x2b340598a7a8177 0x30627c80168167) (w 0x31e190800500bd 0xa3a064c30b038d 0x216a06ac44d00da 0x137c26b8865000a)))))) (q (q (q (q (q (w 0x204c002882681af 0xfac2cd856281b7 0x2dcc07387e081c7 0x76c29e40e596ca) (w 0x1de483807681cf 0x12cc01e84d910f1 0x264443f40eb9106 0x3ac366887e81e7)) (q (w 0x932075c0f3093e 0xa4a06ac3e101aa 0x13643b286fd08ce 0x54009801109be) (w 0x1a410e86f481e7 0x10d414a824080d3 0x3d600a80130022 0x20545b684d70ec9))) (q (q (w 0xb5407a80050c82 0x13fc2e9802881f7 0x1d944a3875b098a 0xc1c4f786cd0d86) (w 0x2054049870708b2 0x14104864106be 0x194400a80130022 0x137c406410381f6)) (q (w 0x249415e41078206 0xf6a084c3e700ea 0x205422c8079005e 0x1d9408480011306) (w 0x3ec32880c3020e 0x190c08180f505a6 0x3d6002858c805f 0x24a07dc49b04e9)))) (q (q (q (w 0x136440682091526 0x165c23d8711123e 0x19e422c80d5098e 0x1e41c483c3005e) (w 0x1c1c27a826c81ab 0x14000803d022e 0x10403c80d50dfa 0x540098011005e)) (q (w 0x14f42fa800a81ab 0x14000803d163a 0x54008804100ea 0x1c445cc400b8026) (w 0x185416b875b0ca2 0x10403a853d09ea 0x116400980150022 0x116426384a68207))) (q (q (w 0xe24081809309ee 0x190c06a800b102a 0xe2401781f68017 0x150c049855100f2) (w 0x3d4406400b8016 0xec07d402f89be 0x4c00a80110082 0x2e00583db0a9e)) (q (w 0x74005802f0ec9 0x2e00980150022 0x1d403384f90051 0x4c00a80110082) (w 0x131c22c8b2a8023 0x24c00888b28027 0x10bc21989388023 0x205422c85c8802b))))) (q (q (q (q (w 0x2034005838d000a 0x205422c801101e6 0xe34079880d000a 0x1b0c1c840118016) (w 0x4200ec0c70eb6 0x186c4274029868a 0x2eba017c87f1076 0x16cc008403b8a0e)) (q (w 0x151c01d40678b6a 0x10143f6407583a6 0xfc26984bc80f3 0x141c035812307fe) (w 0x23c2035c36f0082 0x1bc034887512be 0x6cc03a8865115a 0x63c176801100d6))) (q (q (w 0x15d401d8539039a 0x151c2c385070b52 0x17ec402807880d3 0x1a40368099053a) (w 0xdbc020801100d6 0xec29c82ed039a 0x161c2bb8575031e 0xee2a385a90a0e)) (q (w 0x1ec03f807d0021 0x124c1d984a88083 0x11b402040698932 0x1364441406b88de) (w 0x1ee112823c80f3 0x1ca405584470f2d 0x18942c388930712 0x263c18283130622)))) (q (q (q (w 0xad441a80c302fa 0x204c3d680b7112a 0x68c43c84e50fc6 0x1f4396889480fb) (w 0x131403ec4d90fda 0x2d41c9407f8362 0x14ea049c5f50bee 0xe1204cc2030bae)) (q (w 0x7d40e683e1100a 0x228404989cd0132 0x220c2a886151206 0x5440a6857f0346) (w 0x66c1828625055e 0x32c4558a9513de 0x131441f80511406 0x1c6c4ad86990346))) (q (q (w 0x20fc04ccb110127 0x1fc44c845917c6 0x20ea03fc1b10fda 0x9ac45140ab93ee) (w 0x2ac06ac951113a 0x2ac22c88948157 0x3544fb40ab97c6 0x35602f80d481e7)) (q (w 0xe2443c84d710ed 0x3d602f861b08f6 0x3d441a84d71065 0x2ac02f80f301aa) (w 0x442e289010b82 0x18d431c827f0682 0x1fe0d884c500fe 0x18e41a0833f0021))))))) (q (q (q (q (q (q (w 0x25141ab40ab9332 0x2af400f40d59312 0x251406a8a5d0afe 0x3ce4df887e81ab) (w 0x190c07acb491155 0x1fe0d8807f0c7a 0x1fb207dc29d0c91 0x1fb2029c0530502)) (q (w 0x223c00780b30362 0x219441f849b0186 0x14c16982d700b2 0xce416d400f8aaa) (w 0x122c26b87c680a7 0x11ac234804080b3 0x19cc18f8bd68207 0x16b42d78010820f))) (q (q (w 0xef421b899a8213 0x43e14e8040821b 0xf7a088c54b0249 0x2c4c31240438086) (w 0x258400841178c46 0x14e208ec35d066e 0x1fc18c40e781ce 0x54c036841d0436)) (q (w 0x4ac17b406d8c86 0x11458e80670b6a 0x67c1e98117000a 0x92c2f785e715ae) (w 0x184c036806f0f36 0x188c31281530bea 0x11bc09541238c86 0xae40c8829e824b)))) (q (q (q (w 0x112449582d88257 0x49409585fb007e 0x11458e85b50a7a 0x12841e98117000a) (w 0x17bc2f38ad7033e 0x1b4037879b0496 0x18940a986150c26 0xfe09186430c46)) (q (w 0x1e7c29c827d0095 0x1162fb8317021a 0x12e2fd847101cd 0x17d42858a830081) (w 0x39a025c10d0096 0x6c28485fb06e2 0x16c43f6401b8096 0x39c02083b707c2))) (q (q (w 0x17e402289a9053a 0x127c5a6801b0bee 0x20c200dc6130c2a 0x2cac41a883915ce) (w 0x13e42094045834e 0x116022884d1056 0x164c12d801b05b1 0x185401f82af029a)) (q (w 0xe444f3401b8c86 0x1cdc39c895112b6 0x112025c1a70a32 0x2d4441540458be2) (w 0x114025406d9086 0x3ac022c51700da 0x65c29d404b8936 0xc0453982bb00ce))))) (q (q (q (q (w 0x19e14a82fd0676 0x15fc32186cd0095 0x164c12d8587098a 0x12c56a87ec8097) (w 0x19c57a861304b6 0x53432186150036 0x161c2c9802d055e 0x240c43c401b807e)) (q (w 0x12e1bc84d91122 0xc0429a819714e5 0x219a033c29505fa 0x1b4022887b0146) (w 0x12c22a805d00ce 0x11424d87ec808b 0xb4262857f15ea 0x164c157814d04b6))) (q (q (w 0xfc2c386430c26 0x1cd424f87ec805b 0x184c2c9825b005a 0x11601f801b0c86) (w 0x1b8c25386d102dd 0x239426286390682 0x1b34321862d018e 0xb541f085b90022)) (q (w 0x185401f8587094a 0x2404366801b0c26 0x2c4200dc643008a 0x21ac4178a61129a) (w 0x1772025c01d1086 0x2432033c2d9068a 0x19c036c0110b72 0x114480801b06ea)))) (q (q (q (w 0x2a1200dc6430c2a 0x2ec51485630962 0x18e418d82b3002e 0x1ae43a4895102aa) (w 0x17cc34086870da2 0x165c2d888e50dc6 0x18b436680c70c6a 0xb4c15a84c50afe)) (q (w 0x6c03f86430c2a 0xfc2c3859304b6 0x116321807c802f 0x17414280930129) (w 0x5c3f6849b008a 0x190c309801b056a 0xfc2c9825b098a 0x17404c8378802f))) (q (q (w 0x190c4c18899107e 0x19e26280448037 0xb4412834701c1 0xb64042808104e2) (w 0x5c01f8593051e 0x190c309849f0c2a 0x164c12d801b00ce 0x190c309849f007e)) (q (w 0x20cc5ab84128037 0x96c00d87ec805b 0x175c31a803f0b26 0x5e01f8643002e) (w 0x55402c84890565 0x1a844a88663005a 0xaca00dc5f30d0e 0x6c263885b0176)))))) (q (q (q (q (q (w 0x6b200dc5f30cc6 0x256c015801b13de 0x18d42d888e50be6 0x1b3406380050c86) (w 0x35c42c401b8c5a 0xc142c3801a805b 0x1a6c396803f0c4e 0x6e32182b5002e)) (q (w 0x4da02cc0a910c9 0xd41c388311016 0x25444da80590566 0x1bb434c895b0cc6) (w 0x2cc34185f30d0e 0x19e1e3885480b3 0x1f627c89ef1071 0x231c15980cb02e9))) (q (q (w 0x63c008807d0d86 0x16427a88e5139a 0xc142bf84a500ce 0xad40f0814f0296) (w 0x2cc1a485870c26 0x189c34d872d0036 0xfc1578643002e 0x231c060875a80b3)) (q (w 0x291c26f883280fb 0x1f437486c30056 0x16424d800f00ce 0x161c15a8613060a) (w 0x1a6c396801b0166 0xfc32180170c4e 0x16605a80408057 0x114256898f1069)))) (q (q (q (w 0x52c18284bd00ba 0x1cb400d80b3056a 0x190c00b86270d36 0xac22a803f055e) (w 0xae191886a8037 0x2bd425284d912ee 0x189c0a5869b0166 0x184c01f82af002e)) (q (w 0x2b3a022c62d0c86 0x12f402f406789f2 0x2be4422407d88aa 0x1f41c3875b10ce) (w 0x52c34d857f00ce 0x6c01f8587055e 0x19e32180170c4e 0x19845228391105d))) (q (q (w 0xe2420a873912b6 0x114033849f0966 0xc1434d85870afe 0x6c01f80170c4e) (w 0x145a022c6430c26 0x215a033c4a50d9a 0x1b441378b0f0996 0x1a0437186c311ee)) (q (w 0x165c2d888e50eb6 0x214a03ec6430c6a 0x1f44538875040a 0x19c24f82d5018e) (w 0x1a6c2c3857f008a 0x185400d803f002e 0x72022c6430c26 0x76453887509f2))))) (q (q (q (q (w 0x69c4488013106d 0x2c4442440138146 0x1b2c4a880131056 0x12c43640138722) (w 0x1456a88e50026 0x1a6c2c3857f003a 0x184c02284a10936 0x6c3218017007e)) (q (w 0x4c26f89dc8027 0x6c30980450936 0x4e32180170d36 0x5e00985430001) (w 0x21a4423840d110d 0x2fc35581068037 0x1c7455582a701aa 0x2c7a00ec38b034e))) (q (q (w 0xf1449a403f84b2 0x6f451881a703da 0x1ab4368898909ee 0x20d2022c6d511ee) (w 0x1164424404b88b2 0x1f622c887880cf 0x2a52040c4591121 0x17c40d3891d1282)) (q (w 0x153c03e855100ce 0x17c5b6804b0026 0x25d2042c0170c86 0x216c049c1bd008a) (w 0x1f4040808508b2 0x17c366805d00ce 0x4c2a785430aa2 0x24c44c405d802e)))) (q (q (q (w 0x17e424885b1122 0x6f4022897505e1 0x11426c8852808b 0x11600985510712) (w 0x5c022809b10c9 0x15442a1801700be 0x136445040458026 0x150c00b805f008a)) (q (w 0x1fb2022c0130aa2 0x13641bc405f802e 0x190c022805f16da 0x4c2a7805d0aa2) (w 0x2124006883480cf 0x5c009855100ce 0x11402f8b6d00ba 0x1e443c400d8c86))) (q (q (w 0x4c2a78017001a 0x5c26b8878801b 0x4c2a786cd10ee 0x23441374017801a) (w 0x23943ad801b0d86 0x154448689710b2e 0x1b3402e80130a86 0x18944c981168037)) (q (w 0x5c00d800c808b 0x24041a0806c802f 0x34009801706fa 0x4e31e80aa801b) (w 0x3e0d1863d001d 0x5e14180770089 0x20a00dc0770505 0x2a7202ec5f90bea)))))))) (q (q (q (q (q (q (w 0x22ac47585250c7a 0x13a427f86d10e7a 0x213c4518b9b037a 0xd04008405f801a) (w 0x1b616b808880cf 0x1de002803d1251 0x1e6284850b0081 0x1f600680051221)) (q (w 0x403e811100ed 0x6744554077801a 0x14006803d00fb 0x9240d7403d80ee) (w 0xb3402883c913ca 0x1462a582d30502 0xecc49581031179 0x272c08140778a92))) (q (q (w 0xb540748b7d0bf2 0x119c31e80f48103 0x22ac2338b488107 0x22631e8b06810b) (w 0x2b9439d84f91145 0x21fc0418389098e 0x11540d380850112 0x4444278467112a)) (q (w 0x2b6c5638a5a8107 0xb5c24f80831156 0x21415b8078810b 0x77a042c083093e) (w 0x124203cc0790a5a 0x26a403c80fb1022 0x20c088861915b6 0x1e6042849f1156)))) (q (q (q (w 0x1e4042c49f0329 0x228c18382328113 0x18f40098ae510e2 0x20c45e807910fe) (w 0x1e6044854b109e 0x228c27c81a7147d 0x1444a845f15ca 0x18f4036884f1116)) (q (w 0x1d6c111408380f2 0x2b9445184f9034e 0x20c2bf8625060a 0x222c002889508be) (w 0x1e431e806d109e 0x244203cc0791222 0xfa041c4850c7a 0x1ab44a88a6103ba))) (q (q (w 0x7436486cb11de 0x157c0f584c70716 0x2c1443081bd00be 0x2254041861b005e) (w 0x1ee4242895d0002 0x227407b881f0fde 0x77200ec3c300f2 0x237a017c71d0d8a)) (q (w 0x2c7c334891b0092 0xfe40f87b90ce6 0xe5420e804303d9 0x24843cd86230d5a) (w 0x3142b081ff0d92 0xe2c01f81351556 0x69c27b83c30abe 0x6f401781eb06f6))))) (q (q (q (q (w 0xbc22c805e805f 0x218401281b1112a 0x1e444e80f7160a 0x222c0c5884f0942) (w 0x45a4401d803a 0x18f4017c8ab00f2 0x1444a401d803a 0x7431e8246807f)) (q (w 0x222a00ec02f00f2 0x7424f802f89ae 0x7603c8001112a 0x121426b803f1221) (w 0x10e14d810e807f 0x102024c2990081 0x3b4020405f825e 0x106094804080f3))) (q (q (w 0x14a024c2970091 0x1040b24053852a 0x22614b81be8107 0x2b2049c4ff01c5) (w 0x2cfc1274095855a 0x186030847c8133 0xa9a04dc5f10141 0x127458c40a1817e)) (q (w 0x2a60a084828147 0x2ae219825f0cf5 0x26e0d0809b1779 0x11a056c00d10e1) (w 0x102c24183cf0186 0x2c94332866f0822 0x27d40d381a90342 0x11e1c485f10f46)))) (q (q (q (w 0x12205ac5a317f5 0x22c408140bb8772 0x2b2060c4910bea 0x30c03040d580e2) (w 0x19e033863880c3 0xe9206bc4c701e5 0x10c18040e1885e 0x1fcc3de88b68087)) (q (w 0x39e00688aa81c7 0xda2075c50717e1 0x78430087710d5a 0x3440f40ed9046) (w 0x131c03040ed81da 0x186045808d08b2 0x36a079c98d01fd 0x1fea07ac4d709be))) (q (q (w 0x201c14a87310852 0x57c1ac83070636 0x3d44c28661101e 0x23430187730eea) (w 0x3b43ff808f0116 0xca44bf80bc81f7 0xd6205ec0fb1006 0x2343ba86610162)) (q (w 0x2f4413881f011e 0x3d440740b18c06 0x1b403087fa817b 0x208c41380db0c7a) (w 0x36e07687ff0162 0xd6437686930851 0xb4c3fd88030652 0x23c045808d05ae)))))) (q (q (q (w 0x3b43ff80b11046 0x1a54080408f81b6 0x1fec1c480c3175a 0x23414081111016) (w 0x1ffc05888230116 0x22e04780bd01da 0x2442638021137d 0xe2402a805701da)) (q (w 0x3b414087fe8043 0x202a02ac0b11046 0x440980550042 0x8604580b11046) (w 0x1fec00080611025 0x3b43ff802105ae 0x2f404580b11046 0x225400688968043))) (w 0xdc01c88c280ab 0x378fe6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711991515),(2,2089179),(4,15089733908562725355524),(5,136903023509662),(6,2040049),(7,1121514518205505662),(8,13825851550),(9,140204444541115),(10,66527366496335),(11,1153053461707440314),(12,36573806464460174124957700),(13,9445813959957692498106),(14,16712073369),(15,126033911265062810223247366),(16,17),(18,1080990366889853096),(20,1148531167496429742),(21,981886981871714367),(22,14362787894),(23,16107880539),(24,963872585039921214),(27,16643842055),(29,76775940216086230847529086),(30,2040027),(31,1966167),(32,873801142920011931),(33,873801694353637530),(34,140753327833274),(35,59157542643819236751904653517093126148),(36,13020618931),(37,119856968654872),(38,170427993563167),(39,56631023517769),(40,75264155635162100826185880),(41,1058448729051619482),(42,14630715482),(44,63475763668198435427893396),(45,15089778950057228369924),(46,1121523314969731241),(47,986394983572717723),(49,2545817330752501710854),(50,1720444883825385534),(51,1153061706165346478),(52,9150625510285454278806),(53,14698569890),(54,1153058409308037273),(55,13691617436),(56,17047027771),(57,14942214005766452543494),(58,1085496718316200105),(59,1121523315238314167),(60,968380584794800279),(61,1058449279075770522),(62,139654084378776),(63,136904030249129),(64,1121523315238166681),(65,8633950029289935356063),(66,1148554809748152473),(67,136352864600133),(68,7932928714643200041113),(73,13355929156956256428111),(74,1396255526421454886),(75,126457461932231),(76,6369439220161836494864168287076358),(77,3416099),(80,20669825043),(81,968389382095954073),(83,229255422902340),(84,1531274455404748829),(85,14352066815844717559814),(86,16711630906),(87,1062978718233223331),(89,139650460467263),(90,1612358492500017231),(91,981884782848458815),(92,169328817414163),(93,1040449724778733747),(96,8560329700476840362153),(99,14362329171),(100,14499483149046451929092),(102,1765450090820255760),(103,136902687924377),(104,8892402629447102455981),(105,8892402629444485013660),(106,139654688358568),(107,186933084487771),(108,8523364145387386757278),(110,10256777031044749778962),(111,10256777044239291965458),(112,1468220762355195970),(113,5030334710891531416292169246457872),(114,72846304045475188969119897),(115,17047691390),(117,1085496718316462281),(120,22952984583),(121,544953148775776264),(129,14430134434),(130,170431214968879),(132,132507192090782),(136,1121523315238051993),(137,193521361985568),(138,8781713157805590405283),(141,15121510078609214046209153087049875460),(142,140754603040951),(144,1603468391568973844),(155,6896781920933231622719789766590468),(162,210015244574767),(164,1080992568865448047),(171,131954818482328),(176,2523181),(179,175926021677104),(180,27985199123),(187,195719647174733),(196,15237451980739866558499),(198,1261110160446144534),(199,1085494518957334697),(216,16711901371),(218,1612358492768493638),(226,10846928735012546469922),(228,569483248557709473859642834972),(242,23891632173),(243,175925887361063),(247,24092885028),(248,1697913690542153753),(249,118488824206697214043758598),(252,1071983718196240547),(282,9150553436196930125975),(283,1369127825113989160),(284,69826370822170),(285,175926021562405),(289,1513254010252525640),(300,22817685533),(304,1720477324451766382),(308,170431751839791),(324,1369121227842879528),(325,66527702081572),(336,107598382906308073802039302),(340,169328750395421),(341,20669825053),(366,4685954936511364825120),(380,3449189),(408,968380583385440407),(409,17114734827),(423,8633977048687400919098),(455,20736843798),(461,175942530482221),(462,17114800366),(463,1603413422161887330),(465,20669816852),(488,1053942376886517823),(508,71032730776550515221758147),(516,117572721930475793989894150),(519,1387248333408419900),(531,93700901641122298884218921),(533,180327356686409),(545,1720545490481111087),(549,6896247069180895982161702070304772),(560,170427993677846),(595,53882244448324),(631,495455339551465542),(642,28253708355),(655,195720318099492),(659,14027415752),(666,124258908332215),(690,13355938164155175510058),(694,572017632728244265),(750,17114734782),(761,28991832146),(803,14351864145614343290884),(807,14647012050793696116740),(810,14794631044877875544068),(811,15089787958356128956422),(814,140204444573927),(816,3547457),(823,14315015698961427202052),(826,14794640053176776130566),(829,14351918195407746891782),(831,14610172612439680614406),(832,28454961234),(833,28253634642),(834,991237),(837,3252503),(854,3481897),(856,3219755),(860,3547451),(863,3285297),(867,3449141),(871,227053312335894),(873,3449143),(876,3449173),(878,3416379),(881,27985199186),(888,3219787),(896,3481929),(897,139654084345919),(898,175929175818285),(903,1765455589385273416),(913,175925820317728),(917,3514721),(920,7932955736241568293017),(930,3416427),(932,3481963),(938,7748194937405214223364851924860934),(941,27716763730),(947,195733740118061),(950,59380205314121),(951,72846340961481333518287016),(958,255040736181485135105280311300),(965,1144050657008746559),(969,69823399079017871704514710),(973,13691756731),(981,20737482834),(987,175926021455901),(996,21475344413),(1002,8120918036),(1004,1612358492768493606),(1006,8523224525002509721750),(1014,17047437526),(1016,20670013481),(1018,69823399128553068216696982),(1020,126458199302230),(1024,8523364145386782736542),(1056,1612349146650714147),(1111,66527836299302),(1113,8120975442),(1114,14462598659850004201478),(1119,19864559623),(1123,3383607),(1127,1144050660902011100),(1131,14499483139698522718212),(1133,13208949749344904405030),(1134,1117024664688066668),(1138,15705358435),(1139,129208120131762),(1141,1396172513494884393),(1144,170428262178854),(1147,3481959),(1150,484583194241451952464452778213042158616580),(1151,17114734830),(1152,17114734799),(1153,486445390779531337),(1156,1630363545428901930),(1159,16107880575),(1160,17047617750),(1162,1040435979809480854),(1176,3252519),(1177,9150639029325103300719),(1180,544996034964373574),(1181,3383679),(1182,3137657),(1183,69827109437502),(1186,3416405),(1188,50583038296084),(1191,1049456924771819717),(1196,66526628167748),(1197,3547445),(1201,20871340073),(1206,1612349146919657510),(1210,170432825581606),(1213,210015244378174),(1218,3514649),(1220,3416421),(1221,3416373),(1227,8781695141208057897161),(1233,196819964190790),(1243,23892639749),(1245,1751954682080706564),(1248,3383639),(1249,1603468390495232036),(1256,66525956964372),(1260,8120926227),(1265,186923084300365),(1271,20670021657),(1274,195720318304329),(1275,186923151409177),(1278,1616862092395864126),(1281,18790686742),(1282,20670013476),(1289,572017629976780838),(1291,140754602647735),(1292,7343049350197241128486661276581930),(1293,22817685581),(1297,196819964190758),(1301,23891632205),(1305,170428262178838),(1307,4161232921),(1308,1153061708514156719),(1310,139650460352638),(1312,66527702040612),(1314,175926021685273),(1319,53881573179417),(1328,195720318345257),(1336,1769960285570908164),(1346,172627486793754),(1347,1612349146650828835),(1349,3449191),(1354,20669825049),(1362,1035927978377003071),(1365,2523165),(1368,117660227461178),(1371,1071985919434211494),(1376,1612349146651091017),(1377,210015244632123),(1378,139654621479032),(1380,8781695141208057520291),(1381,1035930177400258623),(1386,17114734823),(1388,18791718937),(1397,25703497810),(1400,421968579764885573702872710316746273325062),(1401,1603340298128564265),(1403,206724830806106),(1406,20106155578099720460747616279288922116),(1411,1153058409308414153),(1418,7932955736791659724953),(1420,972895731106373785),(1423,32947139636540034250833924),(1426,1751945887061426180),(1431,1769965783800217604),(1450,186923151335449),(1451,128657222557782),(1455,136355146301539),(1460,8523364151435908800665),(1466,180324806475784),(1476,25234964487),(1479,14499546182396724600850),(1483,544992183921860649),(1485,229255355883602),(1492,777516413555769102302796169253),(1501,188188346729172904513915453444),(1502,27985068067),(1503,28253323300),(1504,1342104577746755623),(1515,170849024859902946555495235588),(1521,1153058408234295449),(1527,140754603090127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108816 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xdc02bc00d0fdd 0x1861688088806f 0xcc01a817d01e5 0xcc01c8b74806b) (w 0x127406040338fb6 0x22fa01cc54d0766 0x1fcc30087710d5a 0x15c5c4408980ae)) (q (w 0x3c401c80328117 0x1dc43b487011382 0x2243e780370fce 0xd43e540338116) (w 0xce02b87f30066 0x1dbc24a850b0661 0xd624e80e50766 0x185430b849b0ab5))) (q (q (w 0x15e010866e806f 0x16a044c02111ad 0x8432a405b8042 0xcc01080728117) (w 0xcc010867480e7 0xcc0108656811b 0x84019867a811f 0xcc010867e8123)) (q (w 0xcc01088b48163 0x36e0198646817b 0x22072c0330c9d 0x8457840098066) (w 0x8457e40ed8066 0xcc47e40f18066 0xcc04c40f38042 0x8459740998042)))) (q (q (q (w 0x3ee0198b2481eb 0x2eea07fc03314e1 0x8406641018042 0xcc0108062819b) (w 0x41e01981f280c7 0x1022086c0210ef9 0x26ea087c0330042 0x8408d41178066)) (q (w 0xcc3aa411b8066 0xcc22541238042 0x8409b41258042 0xcc15041298066) (w 0x8458f412b8042 0xcc0108018825f 0x84019801e8033 0xcc0108bd6803f))) (q (q (w 0x32601080c88263 0x2ae01080330155 0xce0198021008d 0x15a010c02101c5) (w 0x36c02b40478122 0x38e0bc80dc81b7 0x2b1426b8005112d 0x16643da4133911a)) (q (w 0xa209ac7c10f62 0xafc02c40298686 0x1b0414440598092 0xfc445413780e6) (w 0x32606482e6807f 0x4e605889310389 0x30202ac5fd00a9 0x2bda060c49b0766))))) (q (q (q (q (w 0x1a2c058413d80aa 0x5061da83f8827f 0x135c073800500a9 0x31406d414389be) (w 0x43c02b40db817e 0x11643d589ee828f 0x131c027414b860e 0x52c025c8310096)) (q (w 0x17404080508297 0x17605d849880a3 0x19a05dc54b0181 0xa2a033ca3917de) (w 0x40a060c7050476 0xd52051c0a300c2 0x1da44638327009a 0x2e6a026c7750cc2))) (q (q (w 0x2404014414d88b2 0x53e4b184268053 0x17720a8c00d10c1 0x1afc34640298052) (w 0x2e3a0a9c0dd0512 0x2a1409d8107013e 0xac273835306aa 0x1da449d86dd1132)) (q (w 0x262c15287750cc2 0x27e43583070ed6 0xd4a083c6bb0511 0x2e5c26e839b026e) (w 0x224418e804d020a 0x27c0148ad510b6 0x262c1838055112e 0x1dd43308769118e)))) (q (q (q (w 0x216a04fc86b0ed6 0x1dd433087230052 0x4de02a88970c02 0x78c04e80f902a5) (w 0x28cc1cd835303ce 0x198450282a511e2 0x27c026898b118e 0x4f43b587690eea)) (q (w 0x4dc014885b063a 0x13644a830705c2 0x1dac4c586dd0131 0xac49e8ac3027a) (w 0x15444b804d1132 0x2f2015c30705c2 0x3bc24c404d864e 0xfb437880cc813b))) (q (q (w 0x6d44b6826506c6 0x166431885650ace 0x13fc44c84e31126 0x18fc033409f9126) (w 0x2264015886b112a 0x17c428989d081f3 0x3b400180f0826f 0x1f2427287ad01ee)) (q (w 0x110c26f863112f6 0x1dac4c5839b1276 0x1da446387750cc2 0x3e402a8897027a) (w 0x3d422a89f68007 0x32c001883500d2 0x110c159839b017a 0x1dac4c589450f5a)))))) (q (q (q (q (q (w 0x1dd433084e5118e 0x24ec26f888512f6 0x15407c813d0ed2 0x3c40c081028007) (w 0x32c188825f00d2 0x5f45018a4506b2 0x36209dc7c901ee 0x245408580590082)) (q (w 0xee43c98b15059e 0x3a414a8b190932 0x24543c981f88083 0x16607480410206) (w 0x15444b87ad0275 0xc42d8059106a 0x18c44bd88850b2e 0x2614015886b09be))) (q (q (w 0x13943ba86610ee6 0x3e409e87691276 0x1e43fa82ce8007 0x239c28585090106) (w 0x2e2041c2950a6a 0x280c07a80df0622 0x2e44ec80de8173 0x2f4058868b1406)) (q (w 0x1dac4c587ad09c6 0x4f42728773130a 0xca41958055112e 0x2e624280f90006) (w 0x3a448a81030081 0x21ac18d80b9106a 0x3e400180b70056 0xe07c862d0fda)))) (q (q (q (w 0x7140c380071431 0x1f645e0809e800f 0xac316889303ca 0x23dc3b587451312) (w 0x138c05e86b10ee2 0x1da449d84e5028a 0xc44880f9027a 0xb1c0f082348083)) (q (w 0xca414a8139059e 0xac435831b016e 0x22440a284e309ca 0x24ec02a80f90006) (w 0x1560d9813d0ed2 0xacc3ad80a501d9 0x3cc0bb81c503e2 0x1543e4863100ae))) (q (q (w 0x262c4c487ad0ece 0x1dd433088c70ed6 0x138c05889310122 0x1da449d84e5028a) (w 0xc44884f7027a 0x3e426f862d0fda 0x15609e876b0136 0x2f43ad87ad01fd)) (q (w 0x22440a284f709c6 0x1da449d84e50006 0x45204fc0f9027a 0x1d9c10a40a58a1e) (w 0x15404f81a10312 0x1ac427b80410abe 0x22442718145017a 0x262c49d84e50006))))) (q (q (q (q (w 0x4f43b587691312 0x1c3a001c02b01f2 0x39c456402b8112 0x15605688728083) (w 0xa04fc63d142d 0x136407340b189b2 0x6c405cc003016f 0x2c204fc09f01b3)) (q (w 0x18f406c40b18362 0xd0419f800a81cf 0xe7431e86390b82 0x2e2fe80b10082) (w 0xa009c013016d 0x12a009c013007a 0xc140018459149e 0x18f40078be30c4e))) (q (q (w 0x2c47280d90c5a 0x227403f81b10026 0xda005c00d0026 0x27c00e82d901ce) (w 0x2e006800b0026 0xc005800d005d 0x4e022800b8362 0x2e200ec00b01a9)) (q (w 0x14001402f8002 0x340a1888a807b 0x4c08e801a808b 0x14403b81568037) (w 0x11600680450102 0x2c017863d0035 0x6e0228001001a 0x2c05680bb00e1)))) (q (q (q (w 0x18b40074045805e 0x34012400f808a 0x2c1c012c01b0016 0x3e00780450c7a) (w 0x34005863d002d 0x1f200bc65d000a 0x2c00b8111001a 0x5e00b801c808b)) (q (w 0x76006889d008a 0xbe00e8521005d 0x52a022c63d17c5 0x14840008003001e) (w 0x11400580ad003a 0x21416c4001805e 0x18f400080370ab6 0x3c00d800d005e))) (q (q (w 0x92000c01d0a42 0x34487400f802e 0x15fc3b6400d8002 0x1b400988770ff2) (w 0xc007863d019e 0xc2002c001000a 0x2b400d8151063a 0x140a180010016)) (q (w 0x17f400680410286 0x1630080408003 0x227a005c08f0ead 0x441e400d8002) (w 0x4e000888c801f 0x22a200bc0011101 0x4431401b8002 0x9600088a4803b))))))) (q (q (q (q (q (q (w 0x2142017c0010f79 0x446740318002 0x116000878a806f 0x21a025c00111b9) (w 0x401d40518002 0x1b60008b5e8077 0x1a2010c0010041 0x409940698002)) (q (w 0x1f6000814e80ef 0x4ea03fc0011265 0xb4416540018002 0x130c001408181d2) (w 0x17602e87dc810b 0x172043c4bb0005 0x17607480610206 0xba01dc3330075))) (q (q (w 0xb4402e40618d0a 0x27e286814080bb 0x36a013c0270261 0xe401a40238046) (w 0x7e00f8948806b 0xa056c4670005 0xfd4001406b80d6 0x2de1fe80028163)) (q (w 0xa05cc3fb0005 0x4b400140bb89a2 0x3560938002819f 0xa06cc4d30005) (w 0x12f4001405f80be 0xe260800281b7 0x1da01acb690069 0x32437c40e7890a)))) (q (q (q (w 0x268c54380e10236 0x13c39e83830d72 0xc6c37184a70be6 0x19c2ee801d00aa) (w 0x16c4073800d0052 0x13e401788ff0b2e 0x6c31f85830b02 0xf42638459004a)) (q (w 0x5ec0bc804680cf 0x288c0d98080808f 0x102040cac10026 0x17c06d40c989b2) (w 0x39e35c82ea81c3 0x1b1c24085150551 0xc2079c0c50db2 0x28dc3f8800f00ba))) (q (q (w 0x2240d082a881f3 0x42e01780bd0042 0x159c08c83e90109 0xc3c4a4411185d6) (w 0x3fc07a8089018a 0xbc106820f017a 0xc3c0a34115804a 0x1d1c08a82e50222)) (q (w 0x2b4012802f0dbe 0x141422e810a8223 0x1b1c27c85a10d06 0xaa40d080fe8217) (w 0x1b1c07a808901e6 0x1d243858a1881e7 0xb940d086e10012 0x117427c830f0552))))) (q (q (q (q (w 0x39c3a5400988b6 0x1c2c34f8a19023e 0x116c004805b0116 0x83434184f908ba) (w 0x1b1c08580f3017a 0x139427183230222 0x13e4017807709b2 0x19c02085830b02)) (q (w 0x2b640344009804a 0x151401a405b801e 0x4940d089c2806b 0x5c36c82f9005e) (w 0xe8c07d408b80a2 0x15c363868308ea 0xbc01a808b099e 0x3ec23f408b89f2))) (q (q (w 0x2a541d180570a2a 0x3c073c0c31556 0x1b64363808b01e7 0x2b42c18581005e) (w 0x139408786308117 0x11c3db80568217 0x18c44bd810b0b42 0x262c073410b805e)) (q (w 0x1e0c08540e7928a 0x160c2c0808b0dda 0x6c0338041004a 0x2b404180448117) (w 0x154033808b0636 0x19c06480770012 0x28641b181b48117 0x2f437884f91212)))) (q (q (q (w 0x8440c387d88223 0xcac05e86b10222 0x1cf4341874709b2 0x138c27284f90dc6) (w 0x104012800d00fe 0x13e4341878300ca 0x3400480250b06 0x45603380410116)) (q (w 0xbc08689fd0fb1 0x3401284e309ca 0x45403380410116 0x160401780f28237) (w 0x5a079c0250b06 0x3407980a30102 0x19c020808b00fe 0xa5408a84570026))) (q (q (w 0x2862040c00900aa 0x1c245e08909085a 0x288c4d180e50d66 0x1d1404080311082) (w 0x1e0436c86c71516 0x160c01780650f06 0x22c006807f09b2 0x13e403380410012)) (q (w 0x45422d845d004a 0x288a040c11b003a 0xc40d981a703de 0xc60748731059e) (w 0x3f4271813f01bd 0x5f407380c30d22 0xcb414a8031001e 0xc6c02283290656)))))) (q (q (q (q (q (w 0x117422b80130102 0x22c006807f022a 0x160c2c084f9005e 0x15401280670082) (w 0x25ec05e40098012 0xc631885a109ca 0x1594105879b05f5 0x35400140678806)) (q (w 0x22e05880868103 0x15d406880b100dd 0x143402f830081a3 0x142c56440e58bee) (w 0x2dc286857481cf 0x3cc069805e81e7 0xc94026405f81aa 0x34e26d80bc809b))) (q (q (w 0x42206ac8db1155 0xc02fc05f019e 0x200424c40038162 0x142419c833b00f2) (w 0x14d428585350106 0x33e02e800e8107 0x13cc264808901a5 0x1ac0704089808e)) (q (w 0xe6c555805681a7 0x1ee43818631021e 0x2c2d340e19156 0x3f622c89e28017) (w 0x28428d82ab004d 0x160c27c81a70136 0x262c4c488a3109e 0x26604c8ac2804f)))) (q (q (q (w 0x2861ac823706a9 0x48a084c3b3156d 0x79402b41158886 0xc1c5d48a048237) (w 0xe4094883a823b 0x228c27c839f13ea 0x25144c481e10f72 0x1dcc4c2876b1316)) (q (w 0x15fc01cc04b0c06 0x4a201bc0371222 0x38402e883b16aa 0x9c2c081e109ca) (w 0x262c4a287b91146 0x26143b4893b0ed6 0x180c3ba86610ee6 0x22ac01c8037098a))) (q (q (w 0x1d9c5e040279222 0x139405e81110d62 0x18c413284d9016a 0x239445180d5113a) (w 0x1dc447b87451316 0x24ec561876b1312 0x22ac01381490ed2 0x11431840278bfe)) (q (w 0x9e013801a806f 0xe643089751155 0x21fc21584e50015 0xe40d982670212) (w 0x9c290855f1156 0x231c3b887010b2e 0x8a01cc5ff0ed2 0x13f427d84cd0352))))) (q (q (q (q (w 0x27d428f8121014e 0x12e4a289890712 0x3bc03c809f0021 0x75c0818499129e) (w 0x4244cb83b303b2 0x12447340798a0e 0x2b4025857f01e6 0xe403c80d710fe)) (q (w 0xfc2ff876b128a 0x18c201cc0270b2e 0x2b404e404b8e06 0x16fc2de84d90022) (w 0x14d203cc3b300f2 0x12c03c80d7015a 0xfc2ff876b128a 0x22ac01c8ac310e2))) (q (q (w 0x9e49e80270a0e 0xe602380f509e5 0x26c3e480c101e1 0x16942d184e50c5e) (w 0x1dd4330889d007f 0x18043b58989136e 0x402025c8ab004e 0x3fc3b382591436)) (q (w 0x26c3188145019a 0x24e44c589451312 0x24ec44e807989ee 0x1dac4c489b70ed2) (w 0x22ac013804b0c02 0x2ec04540278036 0x160c11d85188097 0xd541c480a88117)))) (q (q (q (w 0x15c01c80470486 0x1c34515808b01ea 0x251439586610073 0x1dac3b987751312) (w 0xe405e40478c06 0x138c2d0862f021e 0x262426f87a909ca 0x1dcc395876b128a)) (q (w 0x22e30187750cc2 0xa54033816100ad 0xcac1948091005a 0x2b0c3188ab10636) (w 0x1d1449d8aab0116 0x180c3b587691316 0x137c3d484e509c6 0xb626f888916ae))) (q (q (w 0x25144c480610071 0x19843b9872b0ed6 0xc427c86030eea 0x139427185a1021e) (w 0x180c3b4893b0c5e 0x20e402c886e8073 0x110c000816710be 0xe43da800b04be)) (q (w 0x24ec46389850cc2 0x180c3b487730eea 0x139427185970c5e 0x46a000c521005a) (w 0x184555800b9456 0x180c3b5898b1312 0x1a4065818c8073 0x1745b4834e80b3)))))))) (q (q (q (q (q (q (w 0xe202cc08300b2 0x24ec318832b0122 0x18c201cc6030ed2 0x2b0c02c803907a2) (w 0x1da43b9893b130a 0x139427180010c06 0x2f2000c02d015a 0xb62d0810f008e)) (q (w 0xe631784e509c6 0x1c0888af31781 0xfe01f889a800f 0x1dd4330876b0072) (w 0x2a9201cc0610c06 0x239401c893f00f2 0x180c3b4893b0ed6 0xb401f403980c2))) (q (q (w 0x139427181350c5e 0x1dd4330876b11ca 0x5840e4402d8c06 0x2b2c14a8aab00ce) (w 0x180c3b587451316 0x22ba01fc32b0636 0x1adc385803f000e 0xcac039808f0d52)) (q (w 0x1dac3a289890c62 0x2b0c156877111ee 0x1e30187691276 0x1c3da80791135) (w 0x24ec3b588e5005a 0x139401c86030ed2 0x626c800109c6 0x2aac00580fb0dc5)))) (q (q (q (w 0x229c27c87c10136 0x43b5898b1312 0x286c08540018bfe 0x1e0438886c30736) (w 0x114371875b0dd6 0x1b0c07c40078082 0x20c02a83230eb6 0x1b40128041000e)) (q (w 0x1e0008077015a 0x1a434780cb0d9d 0x1b4c230400b80b6 0x1a2401880dd0f06) (w 0x116c01780ff0042 0xda016c45d08ae 0x1cbc49d88c701da 0x14401681a10a3a))) (q (q (w 0x139400580f7006a 0x117422a804109c6 0x7402284570026 0x1c451b80ce8017) (w 0x152016c0410646 0x4c005802d0106 0x24003845508ae 0x40368025004e)) (q (w 0x1045758036800f 0x11fc1c481288017 0x1cbc38886c314c2 0x30c371875b0d22) (w 0x13bc00b4013805e 0x2c6424c849d072a 0x4c016c00f01d2 0x2403b80ad0016))))) (q (q (q (q (w 0x1c03f800d00da 0x1af2005c0010082 0x41405081c101fe 0xbc007817d1426) (w 0x5e40504013803a 0x3fc34486bd01ba 0xacc15881050382 0x1b4c330801301ee)) (q (w 0xdc2b687830f0e 0x1040178045003a 0xe3a009c45d08ae 0x8434683a301be) (w 0x4aa018c0c3011a 0xb743c1831305f2 0xd60be832b00ca 0xd427184e50061))) (q (q (w 0x1dc00982ad005a 0x115422d845708ba 0x3401280090016 0x4020800700fe) (w 0x452000c0010192 0x1da4272893b118e 0x25d2003c85d0bfe 0x138c27288b3021a)) (q (w 0x181c27b8769118e 0x34a005c8550f42 0x3cc05280d101b2 0x9c2c385a90a0e) (w 0x59c42a40138002 0x1394091826904be 0x148400980b304c2 0x231c49d80010abe)))) (q (q (q (w 0x180c3ba86610ed2 0x1e6c10e80e4805b 0x36405d806f01a2 0x165c07980a501a6) (w 0x1b8a018c5870c62 0x2f427b809b01fe 0xc4552832b09c6 0x24ec3b5806109ca)) (q (w 0x9c01686030ed2 0x3fc05e40318002 0x1dac271809b1166 0x47201ac4f70c06) (w 0x169405e800b0d62 0x984272897b000e 0x24ec3b586dd1316 0xc405986030ed2))) (q (q (w 0x1e000855f005a 0x9c01d80131479 0x4a4071400b8002 0xcc09781130d12) (w 0x5a4459812b01fe 0x1cac4c287710e02 0x251455584f70ee6 0x1dac4c4898b0ece)) (q (w 0x23ac15981050032 0x1da446382b10382 0x5402640198c0e 0x26c459801901fe) (w 0x181c3b587c10abe 0x219400588a109ee 0x1ba003c001000e 0x2e02580db01b2)))))) (q (q (q (q (q (w 0x1bc05c80d90101 0x1ac19d821d0022 0x1e6c03d82fd0602 0x1aa008c053052a) (w 0x2ec0588003015e 0xe2c3805f0022 0x472008c07500e1 0x13940a280730d6e)) (q (w 0x2b4558401589c6 0x44079804911ce 0x6600185870b52 0x6443683070131) (w 0x1da44c586dd1276 0x1c00186030ed6 0x3c2016c0270002 0x26c4bd84e5028a))) (q (q (w 0x1dac3d080c10f92 0x1dd433087691276 0x1b7449d80150bfe 0x17fc3b587691316) (w 0x1c001855f005a 0x21b200ac0270002 0xcb43d08019006a 0xc00a83230656)) (q (w 0x560138001000e 0x31c01980a31105 0x2fc095812f1436 0x2aac18382a5081e) (w 0x262c3808a3d02c2 0x1dac3b88989128a 0x21d400885ff1142 0xc2af80150f82)))) (q (q (q (w 0x1e0138001000e 0x1b4c341810d0129 0x1dc056804a802b 0x17a414682268033) (w 0x1c42a3818f01ce 0x15dc2ba80550a4e 0x16a4283801301d6 0x4e01380010b0e)) (q (w 0x21410e80b70085 0x161c02f879b0016 0x8bc05581068017 0xb941a98ac304c6) (w 0x5436f86ed0f06 0x2c02a807d060e 0x2b4009800d09ee 0x1dc27184e50032))) (q (q (w 0x1040178001004e 0x2e003801d008a 0x46001801100a9 0x1b7c01081a1177d) (w 0x2a1422d845d0b4a 0x131408c804f0472 0x3404b8087010a 0xc1c02083230022)) (q (w 0x127400b800300aa 0x2b40748b190932 0x3c03b84e309ca 0xc02a8323146e) (w 0x10401380010016 0x45c5204003800e 0xc441c5812f00ae 0x2fc00f895900c6))))) (q (q (q (w 0x1f54263876b018a 0x13643e0800508b2 0xc00080c90abe 0x8c09b82a68003) (w 0x3f40b08bbd09f6 0x180c3b5898b128a 0x401e84591166 0x31418989488007)) (q (w 0xc56a801a800b 0xc00d40078002 0xf40a6800c8017 0x2c1998025000e) (w 0x222007c0030002 0xe2c04981610056 0x14253874912b6 0x7408286810be6))) (q (w 0x116448184f7005e 0x2a002c00d098e 0x1c9c00280010052 0x24012800f0da2) (w 0xf4003800b0666 0x30002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h25 h26 h28 h32 h42 h44 h47 h48 h50 h52 h56 h58 h59 h61 h64 h90 h114 h122 h123 h125 h126
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u106 := (R u42 Z2117 42)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108816 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3982,(R u1 Z10 1),(R u1 Z10 1)⟩,Z998,(R Z1901 u69 69),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z311 71),Z4110,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1158,(R (R u42 Z2142 42) u58 58),Z3386⟩,⟨(R (R Z553 u28 28) u44 44),(R Z1479 u125 125),(R u57 Z2502 57),Z3656⟩,⟨Z792,(R u42 Z1698 42),(R u50 Z2759 50),Z3882⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4008 u56 56),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1043,(R u70 Z1949 70),(R u126 Z3200 126)⟩,⟨⟨(R u1 Z377 1),Z4157,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u26 Z1286 26),Z2269,Z3477⟩,⟨(R Z604 u5 5),(R u32 Z1537 32),Z2594,Z3722⟩,⟨(R u50 (R u26 Z854 26) 50),Z1760,Z2821,Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4033,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1086 70),(R Z2005 u111 111),Z3295⟩,⟨(R u42 Z434 42),Z1360,(R Z2327 u125 125),Z3550⟩,⟨(R u6 Z650 6),Z1576,(R Z2646 u123 123),Z3789⟩,⟨Z913,Z1798,Z2846,Z3937⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4073 u56 56),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1122 7),(R u57 Z2078 57),Z3339⟩,⟨Z503,Z1428,(R u48 (R u47 Z2389 47) 48),Z3594⟩,⟨(R u7 Z697 7),(R u1 Z1650 1),Z2703,Z3839⟩,⟨Z951,Z1848,Z2902,Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3988,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1003,(R u6 Z1920 6),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z315,Z4127,Z315,Z315⟩,(R Z1186 u56 56),(R u47 Z2188 47),Z3424⟩,⟨Z563,(R u32 Z1483 32),(R u121 Z2528 121),Z3665⟩,⟨(R Z814 u25 25),(R u50 (R u42 Z1707 42) 50),Z2782,Z3896⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4014,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1053 u69 69),(R u47 (R u7 Z1967 7) 47),(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R u65 Z399 65),(R Z4162 u56 56),(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R (R Z2275 u106 106) u112 112),Z3505⟩,⟨Z618,(R u32 Z1541 32),(R (R Z2618 u52 52) u59 59),Z3760⟩,⟨(R u50 (R u26 Z863 26) 50),Z1772,Z2833,Z3919⟩⟩,⟨⟨⟨Z163,Z4039,Z163,Z163⟩,(R u70 Z1095 70),(R Z2034 u56 56),Z3318⟩,⟨(R (R Z473 u90 90) u106 106),(R Z1371 u123 123),(R u48 Z2333 48),Z3568⟩,⟨(R u70 Z664 70),(R Z1582 u96 96),Z2681,Z3806⟩,⟨Z923,(R Z1821 u44 44),Z2853,Z3942⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4080,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1130 7),(R u121 Z2104 121),Z3353⟩,⟨Z510,(R (R Z1453 u25 25) u61 61),(R u47 Z2408 47),Z3614⟩,⟨(R u71 Z714 71),(R u65 Z1670 65),Z2727,Z3858⟩,⟨Z963,Z1852,Z2908,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1025 u5 5),(R u6 Z1925 6),Z3098⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4134,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1213 u96 96),(R (R Z2217 u111 111) u123 123),Z3433⟩,⟨Z576,(R u32 (R u26 Z1492 26) 32),(R Z2537 u114 114),Z3707⟩,⟨(R u65 Z832 65),(R (R Z1744 u106 106) u114 114),(R u126 Z2793 126),Z3901⟩⟩,⟨⟨⟨Z88,Z4020,Z88,Z88⟩,(R u6 Z1063 6),(R u7 Z1977 7),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z411 65),(R (R (R Z1344 u25 25) u28 28) u59 59),(R u47 Z2291 47),Z3519⟩,⟨(R Z627 u69 69),Z1549,Z2626,Z3776⟩,⟨(R (R Z897 u90 90) u114 114),Z1778,Z2837,Z3927⟩⟩,⟨⟨⟨Z189,Z4045,Z189,Z189⟩,(R u70 Z1102 70),(R Z2062 u112 112),Z3322⟩,⟨Z480,Z1409,(R u126 Z2363 126),Z3574⟩,⟨(R u70 Z677 70),(R u32 Z1589 32),Z2691,Z3817⟩,⟨Z931,Z1828,Z2857,Z3946⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4086 u56 56),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1144 71),(R Z2112 u106 106),Z3373⟩,⟨Z521,Z1462,(R u48 Z2450 48),Z3620⟩,⟨(R u71 Z726 71),(R u65 Z1681 65),Z2742,Z3862⟩,⟨(R (R Z977 u28 28) u52 52),Z1880,(R u57 Z2926 57),(R Z3972 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1035,(R u70 Z1941 70),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4139,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1258 121),(R (R Z2222 u111 111) u123 123),Z3439⟩,⟨Z580,(R (R Z1528 u90 90) u96 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3713⟩,⟨Z840,Z1749,Z2817,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4027,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1073 6),(R u71 Z1994 71),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨(R u26 Z424 26),Z1350,Z2320,Z3536⟩,⟨(R u6 Z638 6),Z1571,(R Z2641 u123 123),Z3783⟩,⟨Z903,Z1786,Z2841,(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4067,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1113 7),(R u57 (R u42 Z2070 42) 57),Z3331⟩,⟨Z493,(R (R Z1422 u90 90) u96 96),(R u48 (R u47 Z2385 47) 48),Z3579⟩,⟨(R u7 Z688 7),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2695 u114 114),Z3830⟩,⟨Z942,Z1839,Z2890,Z3952⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4104,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1152 71),(R u42 Z2135 42),Z3380⟩,⟨Z528,Z1471,(R u57 (R u50 Z2493 50) 57),Z3644⟩,⟨(R u48 (R u32 Z749 32) 48),Z1687,(R Z2750 u125 125),Z3868⟩,⟨Z991,Z1890,(R u121 Z2944 121),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3985,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1000,Z1905,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z312 71),Z4112,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3388⟩,⟨Z560,(R Z1480 u125 125),(R u57 Z2503 57),Z3660⟩,⟨(R u1 Z795 1),(R u50 (R u42 Z1701 42) 50),(R u50 Z2760 50),Z3883⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4009,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1045,(R u70 Z1951 70),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z379 1),(R Z4158 u56 56),(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),(R (R Z2270 u106 106) u112 112),Z3498⟩,⟨Z607,(R u32 Z1538 32),(R (R Z2615 u52 52) u59 59),Z3754⟩,⟨(R u26 Z856 26),Z1763,Z2823,Z3912⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,(R u70 Z1089 70),Z2011,(R u126 Z3301 126)⟩,⟨(R u42 (R u26 Z437 26) 42),Z1362,(R (R Z2328 u111 111) u125 125),Z3563⟩,⟨(R u6 Z651 6),Z1578,Z2678,Z3801⟩,⟨Z916,Z1799,Z2847,Z3938⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4074,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1126 7),(R u57 Z2080 57),Z3341⟩,⟨Z504,(R Z1449 u25 25),(R u48 (R u47 Z2390 47) 48),Z3596⟩,⟨(R u47 (R u7 Z701 7) 47),(R u1 Z1653 1),(R Z2721 u61 61),Z3840⟩,⟨Z952,Z1849,Z2903,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3991,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1004,(R u6 Z1921 6),Z3095⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4128 u56 56),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1190,(R (R Z2194 u44 44) u59 59),Z3425⟩,⟨Z569,(R u32 Z1484 32),(R u121 Z2529 121),Z3670⟩,⟨(R u65 Z824 65),(R u50 (R u42 Z1710 42) 50),Z2783,Z3897⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4015,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1054 u69 69),(R u7 Z1968 7),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z405 65),(R Z4164 u56 56),(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),Z2276,Z3509⟩,⟨Z619,(R u32 Z1543 32),(R (R Z2619 u52 52) u59 59),Z3762⟩,⟨Z872,Z1774,Z2834,Z3920⟩⟩,⟨⟨⟨Z164,Z4042,Z164,Z164⟩,(R u70 Z1097 70),Z2043,Z3319⟩,⟨Z474,(R Z1372 u123 123),(R u42 Z2334 42),Z3569⟩,⟨(R u70 Z667 70),(R Z1583 u96 96),Z2682,Z3809⟩,⟨Z926,(R (R Z1823 u44 44) u52 52),Z2854,Z3943⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4081,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1132,(R u121 Z2106 121),Z3355⟩,⟨Z512,(R (R Z1454 u25 25) u61 61),(R u48 (R u47 Z2437 47) 48),Z3615⟩,⟨(R u71 Z717 71),(R u65 Z1673 65),Z2729,Z3859⟩,⟨(R (R Z973 u28 28) u52 52),Z1866,Z2909,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1027 u5 5),(R u70 Z1935 70),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4135,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1215 u96 96),(R (R Z2219 u111 111) u123 123),Z3434⟩,⟨Z577,(R u32 (R u26 Z1493 26) 32),(R u50 Z2551 50),Z3708⟩,⟨(R u65 Z834 65),(R (R Z1745 u106 106) u114 114),(R u126 Z2794 126),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4022,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1065 6),(R u47 (R u7 Z1978 7) 47),Z3246⟩,⟨(R u65 Z412 65),(R (R (R Z1345 u25 25) u28 28) u59 59),Z2307,Z3521⟩,⟨(R Z628 u69 69),Z1550,Z2627,Z3778⟩,⟨Z898,Z1780,Z2838,Z3928⟩⟩,⟨⟨⟨Z190,Z4047,Z190,Z190⟩,(R u70 Z1103 70),(R Z2063 u112 112),Z3323⟩,⟨Z481,Z1410,(R u126 Z2365 126),Z3575⟩,⟨(R u70 Z679 70),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2692,Z3823⟩,⟨Z933,Z1830,Z2858,Z3949⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4087,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1146 71),(R u42 Z2122 42),Z3375⟩,⟨Z522,Z1465,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3623⟩,⟨(R u71 Z729 71),(R u65 Z1682 65),Z2745,Z3863⟩,⟨Z981,Z1883,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4005,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1037,(R u70 Z1944 70),(R Z3103 u123 123)⟩,⟨⟨Z368,Z4153,Z368,Z368⟩,(R u121 Z1260 121),Z2257,Z3443⟩,⟨Z590,Z1534,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3715⟩,⟨Z845,Z1751,Z2818,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4028 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1074 6),(R u71 Z1997 71),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R u42 Z425 42),Z1353,(R (R Z2323 u111 111) u125 125),Z3545⟩,⟨(R u6 Z644 6),Z1572,(R Z2642 u123 123),Z3784⟩,⟨Z905,Z1789,Z2843,(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4068,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1116 7),(R u57 (R u42 Z2072 42) 57),Z3333⟩,⟨Z495,(R (R Z1423 u90 90) u96 96),(R u48 (R u47 Z2386 47) 48),Z3589⟩,⟨(R u7 Z691 7),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2696 u114 114),Z3833⟩,⟨Z945,Z1843,Z2891,Z3955⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4107,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1153 71),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3382⟩,⟨(R Z549 u44 44),(R Z1476 u125 125),(R u57 (R u50 Z2496 50) 57),Z3645⟩,⟨(R u48 (R u32 Z755 32) 48),Z1693,(R Z2751 u125 125),Z3875⟩,⟨Z992,Z1892,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3986,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1001,(R u6 Z1915 6),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z313 71),Z4123,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1168 32),Z2170,Z3390⟩,⟨Z561,Z1481,(R u57 Z2505 57),Z3661⟩,⟨(R u1 Z798 1),(R u42 Z1704 42),(R (R Z2777 u56 56) u62 62),Z3884⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4010,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1048,Z1952,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z383 1),Z4159,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),(R (R Z2271 u106 106) u112 112),Z3500⟩,⟨Z610,(R u32 Z1539 32),(R (R Z2616 u52 52) u59 59),Z3756⟩,⟨(R u50 Z858 50),Z1768,Z2824,Z3915⟩⟩,⟨⟨⟨Z161,Z4036,Z161,Z161⟩,(R u70 Z1091 70),(R u48 Z2016 48),(R (R Z3315 u96 96) u112 112)⟩,⟨(R u42 (R u26 Z440 26) 42),Z1365,Z2329,Z3564⟩,⟨(R u6 Z653 6),Z1579,Z2679,Z3803⟩,⟨Z919,Z1803,Z2849,Z3940⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4076,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1127 7),(R u57 Z2083 57),Z3351⟩,⟨Z506,(R (R Z1450 u25 25) u61 61),(R u48 (R u47 Z2392 47) 48),Z3609⟩,⟨(R u47 (R u7 Z704 7) 47),(R u1 Z1655 1),(R Z2722 u61 61),Z3841⟩,⟨Z954,Z1850,Z2906,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3992,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,(R u6 Z1923 6),Z3096⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4129,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1202,Z2200,Z3427⟩,⟨Z574,(R u26 Z1486 26),(R u121 Z2531 121),Z3689⟩,⟨(R u65 Z828 65),(R Z1742 u114 114),(R u126 Z2787 126),Z3898⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4017,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1057,(R u7 Z1971 7),Z3211⟩,⟨⟨(R u65 Z408 65),Z4166,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1322,(R u47 Z2277 47),Z3512⟩,⟨Z622,(R u32 Z1544 32),Z2623,Z3763⟩,⟨(R (R Z895 u90 90) u114 114),Z1775,Z2835,Z3921⟩⟩,⟨⟨⟨Z187,Z4043,Z187,Z187⟩,(R u70 Z1099 70),(R Z2059 u112 112),Z3320⟩,⟨Z477,(R Z1373 u123 123),(R u48 (R u42 Z2340 42) 48),Z3570⟩,⟨(R u70 Z668 70),(R Z1584 u96 96),Z2683,Z3810⟩,⟨Z928,(R (R Z1824 u44 44) u52 52),Z2855,Z3944⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4084,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),(R u121 Z2107 121),Z3359⟩,⟨Z516,Z1455,(R u48 (R u47 Z2439 47) 48),Z3616⟩,⟨(R u71 Z720 71),(R u65 Z1676 65),Z2732,Z3860⟩,⟨(R (R Z975 u28 28) u52 52),(R Z1874 u5 5),Z2910,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1028 u5 5),(R u70 Z1938 70),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4136 u56 56),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1255 121),(R Z2220 u123 123),Z3436⟩,⟨Z578,(R u126 Z1516 126),(R u50 Z2560 50),Z3710⟩,⟨(R u65 Z835 65),Z1746,(R Z2802 u114 114),Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4023,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1069 6),(R u71 Z1988 71),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨Z417,(R (R (R Z1346 u25 25) u28 28) u59 59),Z2309,Z3522⟩,⟨Z633,Z1552,Z2632,Z3780⟩,⟨Z900,Z1783,Z2839,Z3929⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4063,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1105,Z2064,Z3327⟩,⟨Z484,Z1411,(R (R Z2377 u106 106) u112 112),Z3577⟩,⟨Z682,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2693,Z3824⟩,⟨Z937,Z1833,Z2886,Z3950⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4089,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1148 71),(R u42 Z2124 42),Z3376⟩,⟨Z526,Z1466,Z2488,Z3629⟩,⟨(R Z735 u111 111),(R u65 Z1684 65),(R Z2747 u125 125),Z3864⟩,⟨Z982,Z1886,(R u121 Z2942 121),Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1039,(R u70 Z1946 70),(R u126 Z3198 126)⟩,⟨⟨(R u1 Z370 1),(R Z4154 u56 56),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1261 121),Z2258,Z3445⟩,⟨Z599,(R u32 Z1535 32),(R (R u50 Z2566 50) u58 58),Z3716⟩,⟨(R u26 Z847 26),Z1752,Z2819,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4029,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1076 6),(R u71 Z2000 71),(R u126 Z3291 126)⟩,⟨(R u42 Z428 42),Z1354,(R (R Z2325 u111 111) u125 125),Z3546⟩,⟨(R u6 Z647 6),Z1573,(R Z2644 u123 123),Z3786⟩,⟨Z907,Z1794,Z2844,Z3933⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4071,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1118 7),(R u57 (R u42 Z2074 42) 57),Z3335⟩,⟨Z496,(R (R Z1424 u90 90) u96 96),(R u48 (R u47 Z2387 47) 48),Z3591⟩,⟨(R u7 Z694 7),Z1640,(R Z2697 u114 114),Z3835⟩,⟨Z947,Z1846,Z2894,Z3956⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4108,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1155 71),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3384⟩,⟨(R (R Z550 u28 28) u44 44),(R Z1477 u125 125),(R u57 (R u50 Z2497 50) 57),Z3647⟩,⟨(R u48 (R u32 Z758 32) 48),(R u42 Z1695 42),(R Z2752 u125 125),Z3880⟩,⟨Z994,Z1895,Z3052,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3987,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1002,(R u6 Z1918 6),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4126,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1174 32),(R u47 Z2181 47),Z3410⟩,⟨Z562,(R u32 (R u26 Z1482 26) 32),(R u121 Z2525 121),Z3663⟩,⟨(R u1 Z804 1),(R u50 Z1705 50),(R u126 Z2781 126),Z3886⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4013,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1051 u69 69),Z1958,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨(R Z391 u25 25),Z4161,(R Z391 u25 25),(R Z391 u25 25)⟩,(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),(R (R Z2272 u106 106) u112 112),Z3501⟩,⟨Z616,(R u32 Z1540 32),(R Z2617 u52 52),Z3759⟩,⟨(R u50 (R u26 Z860 26) 50),Z1769,(R Z2829 u56 56),Z3916⟩⟩,⟨⟨⟨Z162,Z4038,Z162,Z162⟩,(R u70 Z1093 70),(R u48 Z2022 48),Z3317⟩,⟨(R (R Z472 u90 90) u106 106),(R Z1370 u123 123),(R u48 (R u42 Z2330 42) 48),Z3566⟩,⟨(R u70 Z661 70),(R Z1581 u96 96),Z2680,Z3805⟩,⟨Z921,(R (R Z1820 u44 44) u52 52),Z2850,Z3941⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4078,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1129 7),(R u121 Z2102 121),Z3352⟩,⟨Z507,(R (R Z1451 u25 25) u61 61),(R u47 Z2401 47),Z3613⟩,⟨(R u47 (R u7 Z706 7) 47),Z1661,(R Z2726 u61 61),Z3854⟩,⟨Z957,Z1851,Z2907,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3995,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,(R u6 Z1924 6),Z3097⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4131,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1210 u96 96),Z2205,Z3432⟩,⟨Z575,(R u26 Z1487 26),(R u121 Z2532 121),Z3690⟩,⟨(R u65 Z830 65),(R (R Z1743 u106 106) u114 114),(R u126 Z2788 126),Z3900⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4018,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1060 6),(R u47 (R u7 Z1976 7) 47),(R u47 Z3231 47)⟩,⟨(R u65 Z409 65),Z1339,(R u47 Z2280 47),Z3515⟩,⟨Z625,Z1547,Z2624,Z3775⟩,⟨(R (R Z896 u90 90) u114 114),Z1777,Z2836,Z3922⟩⟩,⟨⟨⟨Z188,(R Z4044 u56 56),Z188,Z188⟩,(R u70 Z1100 70),(R Z2061 u112 112),Z3321⟩,⟨Z478,(R Z1374 u123 123),(R u48 (R u42 Z2342 42) 48),Z3572⟩,⟨(R u70 Z673 70),(R Z1585 u96 96),Z2690,Z3816⟩,⟨Z929,(R (R Z1825 u44 44) u52 52),Z2856,Z3945⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4085,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1142 71),(R u121 Z2109 121),Z3372⟩,⟨Z519,Z1457,(R u48 (R u47 Z2444 47) 48),Z3619⟩,⟨(R u71 Z723 71),(R u65 Z1679 65),Z2738,Z3861⟩,⟨(R (R Z976 u28 28) u52 52),(R Z1876 u5 5),Z2911,(R Z3971 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R u70 Z1940 70),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4137,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1257 121),(R (R Z2221 u111 111) u123 123),Z3437⟩,⟨Z579,(R u126 Z1517 126),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3712⟩,⟨(R u65 Z837 65),Z1748,Z2806,Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4026,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1071 6),(R u71 Z1991 71),(R (R Z3259 u123 123) u125 125)⟩,⟨Z421,Z1349,Z2311,Z3524⟩,⟨(R u6 Z635 6),Z1560,Z2639,Z3782⟩,⟨Z902,Z1784,Z2840,Z3930⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4065,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1110,(R u57 (R u42 Z2067 42) 57),Z3328⟩,⟨Z490,Z1421,(R u48 (R u47 Z2383 47) 48),Z3578⟩,⟨Z686,(R (R u32 Z1611 32) u64 64),(R Z2694 u114 114),Z3825⟩,⟨Z939,Z1837,Z2889,Z3951⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4103,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1150 71),(R u42 Z2126 42),Z3378⟩,⟨Z527,Z1468,(R u57 (R u50 Z2490 50) 57),Z3642⟩,⟨Z739,(R u65 Z1685 65),(R Z2748 u125 125),Z3866⟩,⟨Z986,Z1889,(R u121 Z2943 121),Z3977⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4007 u56 56),Z35,Z35⟩,Z1041,(R u70 Z1947 70),(R u126 Z3199 126)⟩,⟨⟨(R u1 Z373 1),Z4155,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1263 u90 90),Z2259,Z3446⟩,⟨(R Z602 u5 5),(R u32 Z1536 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3721⟩,⟨(R u50 Z849 50),Z1754,Z2820,Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4031,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1077 6),(R u71 Z2003 71),(R u126 Z3292 126)⟩,⟨(R u42 (R u26 Z431 26) 42),Z1356,(R (R Z2326 u111 111) u125 125),Z3548⟩,⟨(R u6 Z648 6),Z1575,(R Z2645 u123 123),Z3787⟩,⟨Z911,Z1795,Z2845,Z3934⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4072,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1120 7),(R u57 Z2076 57),Z3337⟩,⟨Z500,(R (R Z1427 u90 90) u96 96),(R u48 (R u47 Z2388 47) 48),Z3593⟩,⟨(R u47 (R u7 Z695 7) 47),(R u1 Z1644 1),Z2700,Z3837⟩,⟨Z950,Z1847,Z2896,Z3959⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4109 u56 56),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1156 71),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3385⟩,⟨(R (R Z552 u28 28) u44 44),(R Z1478 u125 125),(R u57 Z2499 57),Z3651⟩,⟨(R (R Z789 u96 96) u112 112),(R u50 Z1696 50),Z2753,Z3881⟩,⟨Z995,(R Z1900 u69 69),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
