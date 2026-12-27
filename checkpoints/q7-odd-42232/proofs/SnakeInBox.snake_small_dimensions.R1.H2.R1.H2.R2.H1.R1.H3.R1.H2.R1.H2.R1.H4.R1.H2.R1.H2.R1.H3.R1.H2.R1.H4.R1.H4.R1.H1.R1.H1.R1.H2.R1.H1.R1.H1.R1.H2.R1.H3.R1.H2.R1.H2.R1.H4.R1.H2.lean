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
private def s2108574 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 14630469637) (lf 286727) (lf 286727)) (lf 127005875364007) (lf 1477224663142137864) (lf 140203773452495)) (node (node (lf 1695889) (lf 128653061865496) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 16040714439) (lf 3350935)) (node (lf 7895918115861830975622) (lf 136351858475160) (lf 1810525) (lf 3506487)) (node (lf 253975) (lf 175926021586976) (lf 1071984270166999238) (lf 3359079))) (node (node (node (lf 73733) (lf 11275395112) (lf 73733) (lf 73733)) (lf 128105521160357) (lf 8560262142083443753096) (lf 811091)) (node (node (lf 1712273) (lf 126456051843126) (lf 1712273) (lf 1712273)) (lf 12819226791) (lf 679955) (lf 3293453)) (node (lf 7969714099905612644488) (lf 105015911211163) (lf 1040463) (lf 3424579)) (node (lf 88521290514576) (lf 14161633475) (lf 13355938164705535475754) (lf 3408241))) (node (node (node (lf 1630343) (lf 16644104312) (lf 1630343) (lf 1630343)) (lf 129204227498147) (lf 1679437) (lf 140754200363224)) (node (node (lf 7748434236364146507923) (lf 139651399532616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 186923151294484) (lf 3490073)) (node (lf 120409073885339) (lf 12685107357) (lf 6913024067) (lf 3195211)) (node (lf 1351717) (lf 1630279) (lf 1071985919098699946) (lf 3449251))) (node (node (node (lf 1417361) (lf 14630920282) (lf 1417361) (lf 1417361)) (lf 7315234853) (lf 15906480325) (lf 141304358887615)) (node (lf 47832447000599) (lf 101717107957911) (lf 136354006221000) (lf 3506473)) (node (lf 6241624093) (lf 105015911309471) (lf 1603340847549022244) (lf 3277151)) (node (lf 56628003282983) (lf 118211393167559) (lf 7449960495) (lf 1106053)))) (node (node (node (node (lf 9518817198302440767492) (lf 15704342533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 119310502125705) (lf 1076488969238724782)) (node (node (lf 1433759) (lf 102265856147496) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 663631) (lf 3514795)) (node (lf 18143619768341) (lf 11584834534455803985946) (lf 761933) (lf 3440955)) (node (lf 12819112095) (lf 5033730115) (lf 1071983720075411622) (lf 3506535))) (node (node (node (lf 1122437) (lf 12483354682) (lf 1122437) (lf 1122437)) (lf 8560081976655523119240) (lf 12175328519692063703115) (lf 1728691)) (node (node (lf 1812127763) (lf 109963645616186) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 14430134467) (lf 3260687)) (node (lf 7969822190145161560200) (lf 855787295844155546) (lf 12913288354633530064926) (lf 3211591)) (node (lf 2885984291) (lf 4899512387) (lf 13355938164155175485482) (lf 3506545))) (node (node (node (lf 79791760533807327459983364) (lf 10201735192) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167055019) (lf 6241787981) (lf 1153058409375531192)) (node (node (lf 1946329107) (lf 136353804124246) (lf 1946329107) (lf 1946329107)) (lf 4093943829) (lf 1540278906820018198) (lf 3244315)) (node (lf 120409073868947) (lf 4228341807) (lf 15772475619) (lf 3391829)) (node (lf 3020234789) (lf 56630151028807) (lf 7315742765) (lf 3187075))) (node (node (node (lf 1679493) (lf 15704662122) (lf 1679493) (lf 1679493)) (lf 12684992683) (lf 5436465227) (lf 17114710206)) (node (lf 84022336846697872777953286) (lf 105015642742935) (lf 1794139) (lf 3309867)) (node (lf 12684861595) (lf 140200551833775) (lf 1612349146651181126) (lf 3408225)) (node (lf 56628540137507) (lf 127007486173379) (lf 8523735119) (lf 10200743941)))) (node (node (node (node (lf 1204359) (lf 17046683653) (lf 1204359) (lf 1204359)) (lf 1333091880732508196) (lf 128107668971721) (lf 7449976881)) (node (node (lf 1187857) (lf 126455112319016) (lf 1187857) (lf 1187857)) (lf 91277957943850287122169894) (lf 663625) (lf 3211529)) (node (lf 1261025489527685128) (lf 1414164371814563866) (lf 121510666272924) (lf 3375425)) (node (lf 855771900802187414) (lf 5570617411) (lf 136904835670185) (lf 3441003))) (node (node (node (lf 1105927) (lf 14362402902) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 129206375243971) (lf 3080313)) (node (node (lf 10134659219) (lf 128655343566906) (lf 10134659219) (lf 10134659219)) (lf 3288703017) (lf 6241804357) (lf 3522835)) (node (lf 50031738724379) (lf 499771) (lf 6241787937) (lf 3342663)) (node (lf 12013838499) (lf 5167980613) (lf 131407411962059) (lf 3424627))) (node (node (node (lf 7379382255801213173892) (lf 12215001142) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064430763) (lf 14027432139) (lf 17181802716)) (node (node (lf 204821) (lf 136354072559706) (lf 204821) (lf 204821)) (lf 169328817504276) (lf 118761685926038) (lf 3391779)) (node (lf 2214830107) (lf 4228309023) (lf 15772442787) (lf 3539285)) (node (lf 95119098552483) (lf 56630687883331) (lf 892973) (lf 3383707))) (node (node (node (lf 918828892453732484) (lf 17046839422) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906250925) (lf 647243) (lf 3187075)) (node (lf 118207768879251) (lf 855785096552431766) (lf 121510733439131) (lf 3424565)) (node (lf 8117414157133615939732) (lf 1144019320927797406) (lf 1612349146650951718) (lf 3514795)) (node (lf 100616656707747) (lf 8486430125394151096454) (lf 69826438291535) (lf 12214255621)))) (node (node (node (node (lf 1597587) (lf 1187975) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 7969930299079227113608) (lf 202317522370608)) (node (node (lf 663569) (lf 102266795671606) (lf 663569) (lf 663569)) (lf 16040468655) (lf 1728595) (lf 3178765)) (node (lf 119307280507017) (lf 103916399648923) (lf 745503) (lf 3506497)) (node (lf 2214830105) (lf 15235326147) (lf 136355079848104) (lf 3211631))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (lf 10994736874783114616866) (lf 129207314800843) (lf 141303956185305)) (node (node (lf 12013723795) (lf 119860189937736) (lf 12013723795) (lf 12013723795)) (lf 97318457409680) (lf 186923151409220) (lf 3375385)) (node (lf 102815008792731) (lf 4094124061) (lf 876643) (lf 3457353)) (node (lf 15235080355) (lf 918844288368394372) (lf 1071986469458690250) (lf 3252619))) (node (node (node (lf 630801) (lf 13422960712) (lf 630801) (lf 630801)) (lf 4094009387) (lf 14027432133) (lf 15839494332)) (node (node (lf 30238247673875) (lf 139653412798566) (lf 30238247673875) (lf 30238247673875)) (lf 170428463505446) (lf 136903762043081) (lf 3375401)) (node (lf 4093911069) (lf 69823216705591) (lf 7315431461) (lf 3473751)) (node (lf 1368103) (lf 98531217821735768159698950) (lf 1957999) (lf 3506559))) (node (node (node (lf 647215) (lf 109961363914776) (lf 647215) (lf 647215)) (lf 8707709976289488486564) (lf 14027448519) (lf 3252619)) (node (lf 100615985488019) (lf 136901614297241) (lf 120960977617050) (lf 3359031)) (node (lf 270367) (lf 4094042145) (lf 131407277777095) (lf 3424613)) (node (lf 127005875314855) (lf 1477224663142154308) (lf 131407411994831) (lf 13422362629))))) (node (node (node (node (node (lf 286739) (lf 14630821978) (lf 286739) (lf 286739)) (lf 6715398561535624495238) (lf 128106595147973) (lf 140203773452463)) (node (node (lf 1302663) (lf 136349643374616) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 1071971074416656582) (lf 3416479)) (node (lf 7896026202252887867526) (lf 136351858360472) (lf 761947) (lf 3522871)) (node (lf 516127) (lf 175925887369248) (lf 1071984270166999206) (lf 3408231))) (node (node (node (lf 172037) (lf 12214255623) (lf 172037) (lf 172037)) (lf 101716705222793) (lf 1663051) (lf 24831082578)) (node (node (lf 1204243) (lf 128655075131446) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 6107619411) (lf 3162383)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 1040415) (lf 3457347)) (node (lf 88521156264080) (lf 15235375299) (lf 109411845445267746617638954) (lf 3441009))) (node (node (node (lf 1122313) (lf 17046683655) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 5167996997) (lf 140754200363192)) (node (node (lf 1220629) (lf 119861129461846) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 1761367) (lf 3522841)) (node (lf 102815008776339) (lf 103916332482716) (lf 6913024035) (lf 3244363)) (node (lf 2751766563) (lf 47833655337027) (lf 1941613) (lf 3473785))) (node (node (node (lf 1679505) (lf 15435874321) (lf 1679505) (lf 1679505)) (lf 7315365933) (lf 15906611405) (lf 17181958382)) (node (lf 30238650327059) (lf 105015777091735) (lf 119311374549144) (lf 3522857)) (node (lf 85837127663781805736280084) (lf 140200551866551) (lf 195720318058532) (lf 3318163)) (node (lf 56628540153895) (lf 127007486189767) (lf 8523735143) (lf 1187845)))) (node (node (node (node (lf 1204357) (lf 15704563818) (lf 1204357) (lf 1204357)) (lf 26940786663461) (lf 128106595147913) (lf 1144045712696787118)) (node (node (lf 1695903) (lf 109962437656616) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 5436448841) (lf 3547567)) (node (lf 10330320810210796666888) (lf 1414164371881812010) (lf 761885) (lf 3473723)) (node (lf 10671579287) (lf 5570601027) (lf 136904835915977) (lf 3539303))) (node (node (node (lf 1220741) (lf 13422362631) (lf 1220741) (lf 1220741)) (lf 8560118005452542083208) (lf 120410416455883) (lf 15168323762)) (node (node (lf 5570224147) (lf 117660227125306) (lf 5570224147) (lf 5570224147)) (lf 3288719401) (lf 14430134419) (lf 3293455)) (node (lf 1269787) (lf 846779546229620890) (lf 761937) (lf 3227975)) (node (lf 2886000675) (lf 4899512387) (lf 131407546245347) (lf 3539313))) (node (node (node (lf 79791760605864921497911300) (lf 11274616849) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167022243) (lf 7315497029) (lf 17248919773)) (node (node (lf 172051) (lf 139652339056726) (lf 172051) (lf 172051)) (lf 20670021668) (lf 119311441748119) (lf 3277083)) (node (lf 837756402579759250) (lf 4228341791) (lf 15504007363) (lf 3424597)) (node (lf 3020234789) (lf 56630687899719) (lf 7315742797) (lf 3219847))) (node (node (node (lf 1417373) (lf 16643981329) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 5436465223) (lf 17249067257)) (node (lf 84023517438318590189256710) (lf 855785096552530086) (lf 6241869851) (lf 3359023)) (node (lf 14832345243) (lf 140200551833759) (lf 1612349146651181094) (lf 3440993)) (node (lf 56628540203047) (lf 127008023044291) (lf 8523735087) (lf 10201636888)))) (node (node (node (node (lf 1335431) (lf 17046741118) (lf 1335431) (lf 1335431)) (lf 1333088032240467976) (lf 128107132035209) (lf 7449747505)) (node (node (lf 139273) (lf 128654135607336) (lf 139273) (lf 139273)) (lf 11879702699) (lf 114912791199888) (lf 3227913)) (node (lf 1261025489527668744) (lf 105016045559987) (lf 745559) (lf 3408193)) (node (lf 1318945) (lf 97322144410151951708749891) (lf 136355080093896) (lf 3457387))) (node (node (node (lf 73735) (lf 14630469639) (lf 73735) (lf 73735)) (lf 58827831894059) (lf 129207314784459) (lf 3080313)) (node (node (lf 10403094675) (lf 136351925076026) (lf 10403094675) (lf 10403094675)) (lf 401453) (lf 6241804309) (lf 3211543)) (node (lf 10404224882845128286226) (lf 4094124077) (lf 193520221159456) (lf 3375433)) (node (lf 15235063971) (lf 5167980613) (lf 131407411962027) (lf 3473779))) (node (node (node (lf 7379454313395251101828) (lf 12482723857) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 13758980293) (lf 17181802684)) (node (node (lf 237589) (lf 139652607492186) (lf 237589) (lf 237589)) (lf 169328817504276) (lf 972895731106496662) (lf 3211559)) (node (lf 1946378261) (lf 8523341879) (lf 1053968771877191842) (lf 3359063)) (node (lf 92370051022980) (lf 56630687948871) (lf 15906726093) (lf 3408255))) (node (node (node (lf 253969) (lf 92369177608216) (lf 253969) (lf 253969)) (lf 12684992677) (lf 647239) (lf 3195139)) (node (lf 100615985504407) (lf 855784546461073558) (lf 121510733373595) (lf 3473717)) (node (lf 1302559) (lf 4228358193) (lf 131407277777123) (lf 3539297)) (node (lf 127004935774371) (lf 8486466157489704943750) (lf 69826438291503) (lf 12214902838)))) (node (node (node (node (lf 1597603) (lf 10200743943) (lf 1597603) (lf 1597603)) (lf 101716168335497) (lf 8560226109437932765320) (lf 1657385143260282928)) (node (node (lf 1187977) (lf 109963377180726) (lf 1187977) (lf 1187977)) (lf 11745452199) (lf 712787) (lf 3195149)) (node (lf 119309428007063) (lf 103916399583387) (lf 712783) (lf 3522881)) (node (lf 2214830105) (lf 13624729795) (lf 1925227) (lf 3285391))) (node (node (node (lf 1122439) (lf 15704342535) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 129207314768067) (lf 141303956185273)) (node (node (lf 14161207443) (lf 126457259802696) (lf 14161207443) (lf 14161207443)) (lf 97318323159184) (lf 186923151409172) (lf 3408153)) (node (lf 120407194837147) (lf 499757) (lf 811075) (lf 3490121)) (node (lf 12013887651) (lf 109964384813188) (lf 1071986469458690218) (lf 3375481))) (node (node (node (lf 368669) (lf 14362001425) (lf 368669) (lf 368669)) (lf 3288703013) (lf 14832771277) (lf 2089087)) (node (node (lf 47830433718291) (lf 136355146301546) (lf 47830433718291) (lf 47830433718291)) (lf 170428463505430) (lf 119311441666201) (lf 3408169)) (node (lf 6241394717) (lf 69823216705583) (lf 195720318304324) (lf 3490135)) (node (lf 30239321546787) (lf 113812943986883) (lf 7449960551) (lf 3539327))) (node (node (node (lf 9961593105864873607174) (lf 117657945423896) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 16040730831) (lf 3260675)) (node (lf 118209782145171) (lf 136901614182553) (lf 120960977551514) (lf 3408183)) (node (lf 2080595991) (lf 175926021685296) (lf 131407277777063) (lf 3457381)) (node (lf 100617059360931) (lf 12101424440460528091144) (lf 131407411994799) (lf 13422862408))))) (node (node (node (node (node (lf 548883) (lf 15435874309) (lf 548883) (lf 548883)) (lf 8486285992611741450374) (lf 119311039013063) (lf 1144045712696983758)) (node (node (lf 1433735) (lf 139648178307096) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 1712209) (lf 3449251)) (node (lf 7896026205551422750854) (lf 1531963) (lf 6241869901) (lf 3359035)) (node (lf 10805829787) (lf 1597507) (lf 1044962122311188646) (lf 3424615))) (node (node (node (lf 303109) (lf 12214919222) (lf 303109) (lf 303109)) (lf 6789194545579406164104) (lf 43435877294147) (lf 1859795)) (node (node (lf 1543675923) (lf 136351656640566) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 5839151171) (lf 3211535)) (node (lf 7969822186296669536392) (lf 855787295844221098) (lf 6107619359) (lf 3490115)) (node (lf 1335331) (lf 8338874188302428700867) (lf 13355938164705535279146) (lf 3457393))) (node (node (node (lf 40134926082057) (lf 17046757502) (lf 40134926082057) (lf 40134926082057)) (lf 102816082649251) (lf 7315497035) (lf 140754200232120)) (node (node (lf 1677893651) (lf 126458199326806) (lf 1677893651) (lf 1677893651)) (lf 12550824083) (lf 5839151175) (lf 3162395)) (node (lf 120407194820755) (lf 1564735) (lf 7181459523) (lf 3391821)) (node (lf 2751766563) (lf 56629748359235) (lf 893035) (lf 3506553))) (node (node (node (lf 1286277) (lf 15436226662) (lf 1286277) (lf 1286277)) (lf 11879686315) (lf 8707854109071898132676) (lf 140754603065534)) (node (lf 47832446984211) (lf 105015642841239) (lf 136354006220952) (lf 3195179)) (node (lf 10805813403) (lf 140200551866543) (lf 1892455) (lf 3342687)) (node (lf 30239724199971) (lf 127008023060679) (lf 7449927759) (lf 1089553)))) (node (node (node (node (lf 1335429) (lf 16643981317) (lf 1335429) (lf 1335429)) (lf 22542605918217) (lf 128107668906181) (lf 1144045712428351662)) (node (node (lf 1695919) (lf 117659019165736) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 5436448841) (lf 3383707)) (node (lf 1261025489527685140) (lf 1414164371881811994) (lf 14832853197) (lf 3522875)) (node (lf 12819095707) (lf 6644342851) (lf 136904835915945) (lf 3359083))) (node (node (node (lf 1351813) (lf 13422878792) (lf 1351813) (lf 1351813)) (lf 8560118009301034123400) (lf 129206509478091) (lf 2039929)) (node (node (lf 5570256915) (lf 119859250413626) (lf 5570256915) (lf 5570256915)) (lf 3288719401) (lf 14698569923) (lf 3326223)) (node (lf 32437673631771) (lf 855786745484361882) (lf 761889) (lf 3260743)) (node (lf 10699552938607316860963) (lf 5167947843) (lf 131407546245323) (lf 3359091))) (node (node (node (lf 110512261243017) (lf 11275477032) (lf 110512261243017) (lf 110512261243017)) (lf 837765199746654370) (lf 7315628109) (lf 17248919741)) (node (node (lf 1946361877) (lf 126458467762266) (lf 1946361877) (lf 1946361877)) (lf 20670021652) (lf 119311441649815) (lf 3391773)) (node (lf 981871590655615122) (lf 8523341883) (lf 15504007331) (lf 3473749)) (node (lf 335909) (lf 47834057990211) (lf 7315742765) (lf 3416479))) (node (node (node (lf 1679517) (lf 16644186232) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 663631) (lf 17249059064)) (node (lf 84023517546408279781031942) (lf 855785096552530070) (lf 12765561280206010400794) (lf 3375413)) (node (lf 10805813397) (lf 860289795624386718) (lf 13208364209366475784230) (lf 3473761)) (node (lf 88858040197222780681601030) (lf 127008023109831) (lf 69826438324327) (lf 11274616837)))) (node (node (node (node (lf 1597575) (lf 1187847) (lf 1597575) (lf 1597575)) (lf 1333091880732508168) (lf 128107668906121) (lf 7315529777)) (node (node (lf 270353) (lf 136350717116456) (lf 270353) (lf 270353)) (lf 11879702695) (lf 114912791167120) (lf 3260681)) (node (lf 119307817394327) (lf 105016045559963) (lf 745551) (lf 3440961)) (node (lf 2214846489) (lf 13356277955) (lf 136355080093864) (lf 3506539))) (node (node (node (lf 188423) (lf 14630838362) (lf 188423) (lf 188423)) (lf 58827831861283) (lf 120410416439491) (lf 3080313)) (node (node (lf 14161191059) (lf 139650460008506) (lf 14161191059) (lf 14161191059)) (lf 401449) (lf 5570600981) (lf 3227927)) (node (lf 10404368998033204142098) (lf 4094124061) (lf 1859683) (lf 3408201)) (node (lf 11476983971) (lf 598085) (lf 131407411765419) (lf 3506547))) (node (node (node (lf 237585) (lf 12483436602) (lf 237585) (lf 237585)) (lf 3288703019) (lf 14832738507) (lf 17181671612)) (node (node (lf 85771907383428) (lf 128658296356966) (lf 85771907383428) (lf 85771907383428)) (lf 1499191) (lf 118761685827734) (lf 3227943)) (node (lf 4093878299) (lf 8523341871) (lf 7315677253) (lf 3408215)) (node (lf 94569074278532) (lf 98530627489893313900199942) (lf 15906726061) (lf 3441023))) (node (node (node (lf 385041) (lf 100065759117336) (lf 385041) (lf 385041)) (lf 15906218149) (lf 909391) (lf 3219847)) (node (lf 118208171548823) (lf 101717107875993) (lf 120410684874907) (lf 3506485)) (node (lf 2214846491) (lf 4228358177) (lf 128108608643271) (lf 3375461)) (node (lf 100617059377319) (lf 1646665) (lf 110621361574202983892762670) (lf 12482723845)))) (node (node (node (node (lf 873787397950718084) (lf 10201653272) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521160359) (lf 8560262138234951729288) (lf 202317522141232)) (node (node (lf 1319057) (lf 117659958689846) (lf 1319057) (lf 1319057)) (lf 12819226795) (lf 745555) (lf 3244301)) (node (lf 119309428007049) (lf 105015911276715) (lf 1040471) (lf 3547567)) (node (lf 270365) (lf 14161600707) (lf 61030211084363) (lf 3342703))) (node (node (node (lf 1237127) (lf 15704580202) (lf 1237127) (lf 1237127)) (lf 129204361732267) (lf 981897982156300482) (lf 141303956054201)) (node (node (lf 12013756563) (lf 128656283091016) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 186922480205844) (lf 3424537)) (node (lf 102814874558611) (lf 499741) (lf 811043) (lf 3539273)) (node (lf 15235113123) (lf 112163408068740) (lf 1071986469458493610) (lf 3408249))) (node (node (node (lf 9887797121271134814212) (lf 14362484822) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094042157) (lf 15906513101) (lf 8523735103)) (node (node (lf 30238650343447) (lf 139653681234026) (lf 30238650343447) (lf 30238650343447)) (lf 170427993604118) (lf 136903762043033) (lf 3424553)) (node (lf 4093878293) (lf 69823216672815) (lf 195720318304292) (lf 3391835)) (node (lf 56627600613411) (lf 118210990497987) (lf 8523735147) (lf 1105925))) (node (node (node (lf 1302673) (lf 119856968712216) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 13893198023) (lf 3293443)) (node (lf 118209782210711) (lf 101717040758936) (lf 990912328639266970) (lf 3424567)) (node (lf 253979) (lf 175926021685280) (lf 128108608413863) (lf 3506533)) (node (lf 127005338427555) (lf 1477220814650114056) (lf 140203773485263) (lf 14362001413))))) (node (node (node (node (node (lf 548899) (lf 15436128358) (lf 548899) (lf 548899)) (lf 8486322024707295297670) (lf 128107668906183) (lf 1144045712696983726)) (node (node (lf 1695879) (lf 100066832859176) (lf 1695879) (lf 1695879)) (lf 4228243499) (lf 5436465225) (lf 3482023)) (node (lf 1253401) (lf 34638710399019) (lf 6241869853) (lf 3391803)) (node (lf 10805829783) (lf 4765294659) (lf 1071984270166769830) (lf 3457383))) (node (node (node (lf 565253) (lf 12482723847) (lf 565253) (lf 565253)) (lf 8560118009301034123428) (lf 12175256455500821782594) (lf 1859763)) (node (node (lf 1812111379) (lf 139650191573046) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 14698602707) (lf 3244303)) (node (lf 7969822190145161576584) (lf 855787295844221082) (lf 8523538463) (lf 3162439)) (node (lf 2617548835) (lf 1613893) (lf 13355929156955920744490) (lf 3482023))) (node (node (node (lf 79790579942186610048679940) (lf 10200743953) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129204361715875) (lf 5436448837) (lf 136904768684216)) (node (node (lf 1677893651) (lf 128657222615126) (lf 1677893651) (lf 1677893651)) (lf 837769598262853778) (lf 5839052823) (lf 3195163)) (node (lf 120409073901723) (lf 4228341815) (lf 7181459491) (lf 3375445)) (node (lf 303139) (lf 47834058006599) (lf 7315742797) (lf 3539321))) (node (node (node (lf 1417349) (lf 15704342545) (lf 1417349) (lf 1417349)) (lf 11611234469) (lf 1695823) (lf 17181958334)) (node (lf 47832447049751) (lf 100617327796375) (lf 136354006106264) (lf 3260715)) (node (lf 10537361557) (lf 140200551866527) (lf 61029808136231) (lf 3375457)) (node (lf 56628003266595) (lf 118211393151171) (lf 7449927727) (lf 1187973)))) (node (node (node (node (lf 1597573) (lf 16644087928) (lf 1597573) (lf 1597573)) (lf 26940786663433) (lf 128106595131529) (lf 7449976913)) (node (node (lf 927837191354318982) (lf 119858042454056) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 663629) (lf 3178761)) (node (lf 1261021641035644936) (lf 1414163272302936090) (lf 14832853149) (lf 3350935)) (node (lf 12819095703) (lf 5033746499) (lf 128108608430249) (lf 3391851))) (node (node (node (lf 1613957) (lf 14362001415) (lf 1613957) (lf 1613957)) (lf 8560118009301034107016) (lf 120410282221763) (lf 3080313)) (node (node (lf 10109185061857406386195) (lf 126456320278586) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 401455) (lf 14698569875) (lf 3391763)) (node (lf 32437539397651) (lf 1548349) (lf 663585) (lf 3293511)) (node (lf 11476967587) (lf 565315) (lf 130307900334283) (lf 3391859))) (node (node (node (lf 6198790635083801870468) (lf 12214255633) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053937981860438178) (lf 100344827939109294114947140) (lf 17248788669)) (node (node (lf 1946361877) (lf 128657491050586) (lf 1946361877) (lf 1946361877)) (lf 20669825044) (lf 118761685926086) (lf 3490077)) (node (lf 1286173) (lf 4228309039) (lf 15772442819) (lf 3490133)) (node (lf 368677) (lf 56630151012419) (lf 893005) (lf 3359103))) (node (node (node (lf 1679533) (lf 17046683665) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 5302214727) (lf 3162371)) (node (lf 100615582834835) (lf 828762948696850582) (lf 121510733439179) (lf 3391797)) (node (lf 14832607389) (lf 1144019321196232862) (lf 1612345298024710182) (lf 3490145)) (node (lf 88859811084653856798556166) (lf 7896134315035445444742) (lf 61030076833839) (lf 11275378728)))) (node (node (node (node (lf 1335443) (lf 1105937) (lf 1335443) (lf 1335443)) (lf 1333091880732491784) (lf 8560262142083443769540) (lf 202317522370640)) (node (node (lf 401425) (lf 139649252048936) (lf 401425) (lf 401425)) (lf 12819243183) (lf 114912656949392) (lf 3326217)) (node (lf 101715094462601) (lf 103916399648939) (lf 1040475) (lf 3473729)) (node (lf 270367) (lf 13624713411) (lf 128108541313192) (lf 3539307))) (node (node (node (lf 319495) (lf 15435874311) (lf 319495) (lf 319495)) (lf 10994520702001000833058) (lf 129206509461699) (lf 3080313)) (node (node (lf 10403111059) (lf 117661166649416) (lf 10403111059) (lf 10403111059)) (lf 97318524526761) (lf 6241689621) (lf 3277079)) (node (lf 10404369013426501156891) (lf 4094124077) (lf 843875) (lf 3424585)) (node (lf 12013854883) (lf 630853) (lf 129207851638955) (lf 3539315))) (node (node (node (lf 368657) (lf 13422362641) (lf 368657) (lf 368657)) (lf 3020251173) (lf 15906480331) (lf 140753327849660)) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 118211594469526) (lf 3309863)) (node (lf 2214830101) (lf 8523341855) (lf 6644342821) (lf 3424599)) (node (lf 94569275629700) (lf 98531217785703672605851654) (lf 130307833036972) (lf 3473791))) (node (node (node (lf 647185) (lf 102264782405656) (lf 647185) (lf 647185)) (lf 15906349229) (lf 14027448523) (lf 3227907)) (node (lf 118209782161559) (lf 136901614297257) (lf 120960977617098) (lf 3522869)) (node (lf 2214846487) (lf 4228259873) (lf 128108608643239) (lf 3391845)) (node (lf 127005338443943) (lf 44535120453701) (lf 140203773485287) (lf 12483338298)))) (node (node (node (node (lf 1089541) (lf 11274616839) (lf 1089541) (lf 1089541)) (lf 101716168319113) (lf 8560262142083443769480) (lf 202317387923504)) (node (node (lf 1450129) (lf 119858981978166) (lf 1450129) (lf 1450129)) (lf 16040452267) (lf 680003) (lf 3260685)) (node (lf 6789122479188201341064) (lf 105015911276699) (lf 712735) (lf 3391811)) (node (lf 270361) (lf 15235342531) (lf 13355938164705535475786) (lf 3375473))) (node (node (node (lf 1368199) (lf 16643981319) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 1053955576194228418) (lf 136904835801273)) (node (node (lf 14161240211) (lf 136352864600136) (lf 14161240211) (lf 14161240211)) (lf 12282388643) (lf 1531274456344330260) (lf 3473689)) (node (lf 120407060603027) (lf 12685107373) (lf 7181492323) (lf 3162443)) (node (lf 8338730055520019054755) (lf 112163609419908) (lf 1062978719843958954) (lf 3424633))) (node (node (node (lf 1286289) (lf 14630469649) (lf 1286289) (lf 1286289)) (lf 4094009381) (lf 14832738501) (lf 210015244632126)) (node (node (lf 47830836387863) (lf 139654620758136) (lf 47830836387863) (lf 47830836387863)) (lf 105015777091763) (lf 136903761928345) (lf 3457321)) (node (lf 6241361941) (lf 105015911309487) (lf 195719646969892) (lf 3211615)) (node (lf 30239724216359) (lf 127007083520195) (lf 7449960527) (lf 1089543))) (node (node (node (lf 1433745) (lf 126454038577176) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 16040714443) (lf 3326211)) (node (lf 6715326495144419672198) (lf 136351858475176) (lf 120410617757850) (lf 3473719)) (node (lf 4228112407) (lf 1441185969645944864) (lf 131407143297191) (lf 3539301)) (node (lf 127005875298467) (lf 1477224663142154248) (lf 140203773485231) (lf 14362386518))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23860a5800b00e1 0x134a471c1f90b09 0x7cc2c248e581ee 0xe641cb85b891cf) (w 0x1eb43e887ba91d3 0x1ea475c6230c62 0x1f2c35248ed8d4a 0x23be004807b0ce6)) (q (w 0xe92478c1e903d6 0xf6e1ed88f3886a 0x197a47ac3e5099d 0x189c47148f786b2) (w 0x23e621c84f691c7 0x23ee2ea85d300e1 0x1a3447ec7bb0c5d 0x24063e886f891ff))) (q (q (w 0x17433787c90d31 0x34c482c0091207 0x153c2a8801c920f 0x153c21d85be9213) (w 0x243633780089217 0x15aa487c6710196 0x19d434d49118bb6 0x2456352891380ba)) (q (w 0x1c248bc66b0ccd 0x16ec2e0827708ae 0xb0c162801c9233 0x24761a088fa9237) (w 0x240a48fc50d00e1 0x22481c009039e 0x152431549218ce6 0x1a0c37782cc9247)))) (q (q (q (w 0x249e07082da924b 0x156c494c6870ef5 0x24b60a484f89257 0x19a2497c0c3059d) (w 0x1e9c3c3493186ce 0x23c249ac6ff1267 0x1ef249bc0e701ca 0x24ee3bb89398f9a)) (q (w 0x13e249ec23b0651 0x194218cc6290632 0x1f4436c493f88ae 0x16a24a0c2110f02) (w 0x153400e49438a72 0x251e152808e928b 0x16123c6c7d10f19 0x16824a4c1f30b1a))) (q (q (w 0x17024a5c5390b8a 0x1204047494d8496 0x12044a3494f8c06 0xdf408482da928f) (w 0x1bb438886fd059a 0x1f3c3ea868d0d0a 0x19cc29d800892a3 0x115449f49538cea)) (q (w 0x255624e8622927f 0x157a4abc5370ab9 0x1f443c04959876a 0x15bc4aec6ed12b7) (w 0x1b9a4afc1e3059e 0x258636586e78f36 0x18d449cc9390ddd 0x1cae3dc872a92c7))))) (q (q (q (q (w 0x1f524b2c3e50b09 0x11d42b449678f82 0x1cea4b5c3d312d3 0x8c167496d8d12) (w 0x1a34382496f804a 0x25c63dc86d48e0b 0x25ce16082bf0039 0x25d639c87a70f85)) (q (w 0x1e8a4bbc5370abd 0x18d24bcc7bf0f82 0x256c3dd497b9276 0x1f443e7497d8ad2) (w 0x197c4c0c7bb12ff 0x26162f189838c6e 0x157c4c3c9290de5 0x262e29b8989859e))) (q (q (w 0x100432f897f0e65 0x1d224c6c4910bc6 0x264639a898f8f9a 0x1d3c4c9c7710de9) (w 0x1d324cbc2cf132b 0x12f44ccc77b0f4e 0x2676344874e9337 0x267e3e686ef059d)) (q (w 0x18ca4d0c6350f7a 0x1ef431949819302 0x26963a489a38d06 0xb2a37bc68b0ded) (w 0x1a0c3c149a792c6 0x26ae48086ec9353 0x84a4d6c7350801 0x26be37c868d0db2)))) (q (q (q (w 0x1eb24d8c43909fd 0x188c4d9c6ed0fa2 0x1b7e34386de936b 0x9c011849b0979) (w 0x8415a8216936f 0x1f2c36349b9804a 0x1ec09a86a50d8f 0x26f619782d29377)) (q (w 0x19524dfc35305b1 0x197a4e0c501065e 0x1efc31849c388ea 0x271e38a89c58d0a) (w 0x1efa362c7c90d89 0x1f4438849c98d0a 0x256c3b349cb8df2 0x259e4b3865e939b))) (q (q (w 0x1dda4e7c7710d81 0x274e39a89d18f9a 0x18ca4eac7cd0ddd 0x275e36086890f8a) (w 0x15a24ecc9d50e25 0x1a143b549db8782 0x1d2c4efc53313bb 0x278e150808e93c3)) (q (w 0xb4c4f2c9d50d75 0x9401180210226 0x27a61f2858093cf 0xc9a4f5c6010cc5) (w 0x160a4f6c2bd06c6 0x178c2b549ef83f2 0x14dc2b749f18a6e 0x27d629b856893e7)))))) (q (q (q (q (q (w 0x944bb49f78bc6 0x129c40049f9804e 0x27f6150836e93f7 0x1b724fdc9fb09a1) (w 0x1a2c37146dd8f82 0x1a343c089f28dc7 0x52419648fd91fa 0x28060cf811293ff)) (q (w 0x27ea501c4a709a1 0x10024fdc4c10a06 0xcbc1934a058922 0x28262988400940f) (w 0x67c089899f0d75 0x282e01280230042 0x263601380211319 0x28363a487cd0ed1))) (q (q (w 0x10024f0c9e10981 0x52427f49d393a6 0x19ac28e8810941f 0x195428084c09423) (w 0x1f443994a13865e 0x1a043564a158f02 0x84502468180f6 0x8c4d046ad804e)) (q (w 0xf2c2b449a1804a 0x256c3ba4a178a7e 0x286e3e887529433 0x27ea3abc7c10ead) (w 0x1a243a780270046 0x9401182cf0dea 0x282c3f484dd01ae 0x1a1c37982ce93f7)))) (q (q (q (w 0x27ec3fe4a1d8ef6 0x27ee4068a11101a 0x26e2508c5c30c35 0xb3c37786830db6) (w 0x9401182fb0fda 0x13743228a0b0fd2 0x26da4dcca0b0fd2 0xb3c37a86890e9e)) (q (w 0x26e43fe80250046 0x191a344c80d13f6 0x76417749b989ba 0x160250fc56f13f7) (w 0x1dec2af4a218a92 0x197a511c74d0d0e 0x263c3de4a2586a6 0xb62513c633136e))) (q (q (w 0xf042c44a2983b2 0x28b60ff82ee9457 0x1ce24d0c9a10d11 0x269425e4a2f8f4e) (w 0x28ce0f882ee9463 0x160251ac62112b1 0x143c48f4a3787c6 0x2dc287814a923f)) (q (w 0x129c27f84f709ae 0x28ee02281129473 0x8b251ec45f0779 0x2e407f4a3f83f2) (w 0xe5c22983bc9483 0x1cfe3e4873e9487 0x12e24d8c4a71361 0xed42ad8a459332))))) (q (q (q (q (w 0x292606882cc948f 0x292e3e2899d0975 0x156a486c6711219 0x13dc4304a4d9336) (w 0x29461da855a949f 0x126c529c0d10975 0x137c42e884914ab 0x294442c4a5789b2)) (q (w 0x296e317886c94b3 0x2562527c517149d 0x1a6402e4a5d839a 0x19bc2e5867114bf) (w 0x71c0e780090ab6 0x128424f84b501a6 0x1ddc31182cd0596 0x1a3434187ad0dde))) (q (q (w 0x14e431a87bb0f7a 0x19c62e28a508cdf 0x2986068819f0219 0xb2a337c3310cdd) (w 0x6c1f94a638662 0x3744784a65840e 0x20543f1809101b2 0x29a60cf811094cf)) (q (w 0x67c535c33106f9 0x29be1b1885514db 0x2162538c66310e1 0x23fc3c04a73876a) (w 0x33606682cc91ff 0xe0253ac3630ccd 0xb6a53bc19706a2 0xf5453cc35101ce)))) (q (q (q (w 0x1b4c394807b03da 0x9fc40a80910d4a 0xb340b084ba94f7 0x2402e80c90942) (w 0x29ec33a86730d36 0xe1c22383f708d6 0x15ac2b486170c32 0x1a1437c87810f46)) (q (w 0x18bc3dd87bf0d1a 0x1bbc40a87e30122 0x29921fbc2090e92 0x8a4117841b05ee) (w 0x1fc40c84d90b22 0x28404f809b0102 0x29961d3856514e6 0x18640d3825b07ed))) (q (q (w 0x1a143c087a30ad6 0x18bc3dd87bf0d1a 0x7042ad8a6510da 0x14e42e285db0eee) (w 0x96c1c143f790d2 0x7644df4a7b84be 0x29fe12d837a94fb 0xdcc1664a8184be)) (q (w 0x2a162ec86689507 0x248248ac91500f5 0x1ec3528675075e 0x21c454286170912) (w 0xd140e38353069e 0x20543f1809105b2 0x39c3df86850f46 0x1a3437c82dd01ca))))))) (q (q (q (q (q (q (w 0x21742ac862f0f76 0x1a9c28f807a8ceb 0x177c0f786d50cf2 0x124430f86170506) (w 0x69c114858f10b2 0x24442e867503b2 0x70440a809f0136 0x1e8c2ac88650412)) (q (w 0x19d631787bf0d0a 0x19e6114858f14b1 0x106a342c19f0705 0x28404d858f07ca) (w 0x19ce3e586728dab 0x2962490c0090da6 0x1ddc29c86750daa 0x19d62ac83a710ca))) (q (q (w 0x19d442881f90cf1 0x14e404f809b0ab2 0x21943bb81c110d2 0x17142ad43f787ee) (w 0x21a43bb86758a72 0x259c37e43f787ee 0xd4c36ac2d90cf3 0x2a1e3bb855a94b3)) (q (w 0x188a544c4d914e5 0x2a2442e8a8b8936 0xfdc43685c5150e 0xfde3d788690a72) (w 0x1ae2543c66b0ca1 0x2a3e37c8a8d8fa2 0x2132548c2db0222 0xfde1fb8a93839a)))) (q (q (q (w 0x14e42e583b70ab5 0x127c25089048b97 0x12f454bc50b152b 0x2a6e1a382da9533) (w 0x17b42b54a9d81c2 0x2a861e5856e953f 0x187a4d1c9a307ed 0x124430b4aa38922)) (q (w 0x16344888864954b 0x26c112822f03b2 0x82c30c4aa7813e 0x28161da8a049553) (w 0xd141a9866710e1 0x8a442881d905b2 0x26c0e6884d05ee 0x18fc31e81c1013e))) (q (q (w 0x2ab655188589557 0xfdc34186fb1555 0x2a4a555c9a310da 0x268c4368aab154e) (w 0x7041fb86830f06 0x21c21fbc8690a72 0x2a9e3358a938a3a 0x1572555c5ed0ad1)) (q (w 0x1a2c38d4aaf8eea 0x29441da899a8d17 0x2ac64bd855c8e37 0x194a559c19f06f9) (w 0x10fc27f4ab58b86 0x2ae629c855c956f 0x144255dc9990981 0x161255ec06300be))))) (q (q (q (q (w 0x7fc2c44abf83fe 0x2b0e24d88ea9583 0x1962562c49b0975 0xbdc1774ac7865e) (w 0x2b2e2ec86629593 0x52a566c3c10835 0xbdc51f4acf895e 0x1942568c09f0136)) (q (w 0x1d3456285010bae 0x17142ae877b0d0e 0x21a429c806300c2 0x1a1e549866b07ee) (w 0x2162569c5010ca1 0x12e41da8a5794ae 0x2b5e24d84b895ab 0x12e256cc5c50ab9))) (q (q (w 0xad430c4adb876a 0x1a343d68a8a95bb 0x1f9c05a80d49517 0x2fc0a640b580be) (w 0x294256fc07d00be 0x14e42e287c31252 0xcc442a4ae18c66 0x2b962e1855c95c7)) (q (w 0xb3a573ca1b0f75 0xad410a4ae9839a 0x27764ee87be842b 0x2512575c41914e5) (w 0x251640c87e70a96 0x1f9c1f983bd0835 0x26c040881900c6 0x1d2452a4aed8142)))) (q (q (q (w 0x642a94aef8d06 0x1eb43114af1802e 0x1dc4380468d8d1a 0x2bce198830c8f5b) (w 0x2bd629b81e90ad5 0x18d257bc5490b71 0x292e06886359496 0x29161da8a450ac5)) (q (w 0x734165898712b1 0x2bee3e0878495f3 0x1f0437e4afd8faa 0x15ac4d487ae8dfb) (w 0x2bfe0f189a98c46 0xb3a580c1e30ad5 0x13643234b0381a2 0x162c26c841e960b))) (q (q (w 0x28404d8b0787ca 0x27764ee862e9613 0x1062585c5c30ab5 0x7344ab4b0d874e) (w 0x2c46578862a961f 0xd14589c5d90cc9 0xd145898618962b 0x2ad61978ab49627)) (q (w 0x21524a6c5511299 0x2c5e48d82db068e 0x2c662ed853f0ad1 0x49a58dc1cd0595) (w 0x27404d80f705f2 0x2c7e3e8879e963b 0x16cc12747cf8f9e 0x251448486088b67)))))) (q (q (q (q (q (w 0x20403f88190fce 0x2c8e2da843e9643 0x10ec485832309fd 0x35c16d43238c52) (w 0xe941ef8858964b 0x13cc33a83a7076a 0x21a4304824f0652 0x1ef434187770646)) (q (w 0x20403f80610c66 0x1f9c48d86290c4e 0x192c28882c31032 0x19a4327806300be) (w 0x2c84315468390da 0x18aa590c4f10292 0x53456f80170b66 0x1a0c19283271642))) (q (q (w 0x1f4030805f0cd2 0x16ce335864f00fe 0x2ada341c41910b1 0x1dba56fc0190292) (w 0x16cc333476f8ee2 0x277e0cf89de964f 0x1244594c19f0a65 0x1e9c3c389f49657)) (q (w 0x25f64be862e965b 0xb62353c6a700f5 0x2ae2597c2db126e 0x268e43485c51346) (w 0x2ae2598c9010e8d 0x21a41fb8b338b8a 0xf2c4fa4b358bee 0x176459a8865166f)))) (q (q (q (w 0x269425c4b358cc6 0x2ce61a6865e934b 0x1d3e3a789930599 0x1e924c9c91b0499) (w 0xfac2674b3b8f4e 0x2cfe0f98582967b 0x2d0606b81211091 0x13425a1cb3b0e2d)) (q (w 0xb1c3154b45964a 0x2d264998758968f 0x2d2e42480d714c1 0xd1c33385b310a9) (w 0x214416d85b3868a 0x134406b8b4b01ee 0x1b043dd87d10df2 0x129c31787c50ee2))) (q (q (w 0x2dc19346c1957a 0x12441da83f89697 0xf945a7c859169b 0x133c1e089f710ca) (w 0x1f0c3d387870e72 0x21c455e84a70c5e 0x2cb43e146c18d82 0x2d461da84c0965b)) (q (w 0x182a5a9c5f70cc5 0xb9c17285890cce 0x2d5603f80810c56 0xafc51c843b0039) (w 0x129c26b80fb057a 0x21a25acc62b16af 0xaf45ab88550cde 0x135c07d89450c56))))) (q (q (q (q (w 0x20643f184e707ca 0x2054048807d0fce 0x2af4360862d094e 0xaf4160814a8cdf) (w 0x25ca5adc07d00be 0xfe24b9c7e71032 0x25d61da862f12ea 0x216426b84910782)) (q (w 0x129c33784db01ee 0xe02337cabd0d82 0x67c2998b5d8c26 0x136c1798849068a) (w 0x15bc2b483f103b2 0x2041e084cd073e 0x189c29a88651032 0x3ec48489a296bf))) (q (q (w 0x1f9c40c8b5f09ae 0x2d864b9862a96bf 0x1f43f3881916b1 0xc1c1664b59894e) (w 0x21c406885a9130a 0x215451c86690846 0x176c31582bd05ca 0x2d6443486090a7e)) (q (w 0x20426b80f71092 0x1e3c377807f00fa 0x1f0438a876b16be 0x1f0c3d387870f7e) (w 0x18bc3de87cd0eee 0x129c360866f10ca 0x25d2183c501157a 0xf742d4c8590922)))) (q (q (q (w 0x2d7c1838b610782 0x1ddc3c387150ed6 0x1efc3e687a70f82 0x19bc31787bd0f86) (w 0x2af436084a70a02 0x19be180822c860f 0x764377c1e3109a 0x214404f809b0ade)) (q (w 0xfc426d84070a6e 0xf0431688190102 0xf745a74b5990ca 0x1e9c39c878716b2) (w 0xc1c360862f0f86 0x2f40a547398782 0x2d6603e805f169f 0xf0439c83e50b51))) (q (q (w 0x1f9c40c8b168b53 0x28e421d89a28e73 0x135c06b807d0e72 0x21c239cc851094e) (w 0xd145938b1786a6 0x1ddc37c873905b6 0x1ef43dd87cd0fa2 0xc1c42886c10c5e)) (q (w 0x2af425384d701ae 0x2af425385a90c56 0x16ce2d98b168b53 0x1774432854910d1) (w 0x2c5e32f87398bc6 0x16c443289db1471 0x2c9c2ec89a30a92 0x1f458b88710cd2)))))))) (q (q (q (q (q (q (q (w 0x1f343bb85b30a6a 0x1f0c3d387870f7a 0x18bc3df87c10faa 0x2af418388510b52) (w 0x193c1954b178d82 0xdb42d885b70cc6 0x1fc03e80b709fe 0x20644848627157a)) (q (w 0x101c3774b278fce 0xf041f8856f09b6 0x26c0408b2709ae 0x18b455e84a7013e) (w 0x21942a7853510a2 0x206403f8549040e 0x1fc03e83710aa2 0x18bc3e187a70f0e))) (q (q (w 0x2c5c36083070b52 0x1ef43e687771346 0x2ada183c6c10c5e 0x18ba2d4c019016e) (w 0xc1c42e46c1965a 0x10ec0dd8992860f 0x1bbe31585b90b76 0xb6a381c71d0e05)) (q (w 0x1cda37cc7d10df2 0xad41c049938f82 0x2c9e2db84fe962f 0x35c16d893513ed) (w 0x2cb642888650782 0xfe416d87ad0e75 0x2c2442c8491076a 0xf041a980d7165a)))) (q (q (q (w 0xc1c43684d1099e 0x214455e885d094e 0x1eb61cd84fe8e77 0x25ca39dc73b10e1) (w 0x1af2596cb5b0f5a 0x2a3408646bd8f82 0x15a40688781033e 0x21a44a288650bda)) (q (w 0x2cb431585351212 0x1cec58e80fb1092 0x35c3f3881910e2 0x21b426783c109a2) (w 0x2af442e84a7060e 0x18242d884fe8e77 0x19042bc86271642 0x204331836d099e))) (q (q (w 0x134432282e300fa 0x2af442e8667094e 0xc1c436873b0cd6 0x1eb448d494580fe) (w 0xdb44a2862b063e 0x19ac333864505c6 0x206426884cf0e76 0x129c03f807d0fce)) (q (w 0xc1c4368abd10ba 0xfe44ef87368e77 0x212428084911512 0x1cec26c885909ba) (w 0x2174183886d0782 0x1d3406884c08e6f 0xfdc2af877b0f4e 0x14d426e88491512))))) (q (q (q (q (w 0xb6c59884c08f5b 0x214454485b301a2 0x2064280890901f6 0x1cec26e88490fce) (w 0x21b439b84d701ae 0x2af442e84a7060e 0x21b439d85010f5a 0x157a2d9c85d060e)) (q (w 0x14fc1fb8a891576 0x1f9c5ab88690a02 0x135c03e8a4101a2 0x16cc31588190e6e) (w 0x1cec26e8849094e 0x2af442e830710da 0x161431c8b548f5b 0xb9c5ab87ad10ca))) (q (q (w 0x135c2d9862b1482 0x21b439d84dd0e6e 0x206442e84a7060e 0xb9e55e807d0fce) (w 0x212426f8a4510b1 0xfdc34385c501a2 0xb9c280849b10d2 0x16ce3e08778860f)) (q (w 0x1cde1738aa70c81 0x18aa39dc2b50d09 0xc1c39b47ad857a 0x1de40e6855c860f) (w 0x26642ad47378f82 0x171424d8a468ef3 0xc1c2c588590a72 0xc1e173850110d2)))) (q (q (q (w 0x2a4c484c66b16a5 0x1d2a183c30705ce 0x2a4c173474b8f82 0x17642f18a709237) (w 0xf041e58682928b 0x187a341c0a10136 0x29062e189df856a 0x295a522c66b0cc5)) (q (w 0xb9c29b85690796 0xc1c43289450a02 0x213252bc91b0cd6 0x18640e082b514ca) (w 0x194c2e1855d0ab6 0x137c4248ab3065e 0x1dec29b8b3510b2 0x1f343d387130f42))) (q (q (w 0xb9c52b87490e9a 0xd141838865128a 0x1dee48d866b0cce 0x1e0c3e6874915a9) (w 0x1404173849b0ef6 0xfe44c884b88ef7 0x12441e5891b876a 0x18ac18f814a9323)) (q (w 0x641cc84ad09fe 0x2d0252bc3bd1486 0x12ec26480c301a2 0x1f343d387490eb2) (w 0x1a0c2b487830f0e 0x19ac333894514ae 0x1f9c031851d10e2 0x27404d807d00be)))))) (q (q (q (q (q (w 0x2af428085370936 0xc1c432877b05ce 0x1d661b182f2860f 0x214427f8b2d0296) (w 0x24dc00c84ad0736 0x13241f981d901ae 0x1d4c20c896b0ade 0x1f4434188590f0e)) (q (w 0xe9c1da83af0f4e 0x18bc4d287c30f76 0x17c40c87e30102 0x28404d809100fa) (w 0x159424d84c3102a 0x35c26446838a6e 0x147434188708ef7 0x251651184b88d07))) (q (q (w 0x1742e882b30c3d 0x2443f1852f033a 0x295e1a286689447 0x172532c25f06fe) (w 0x184c4ab8a6501a6 0x1a6c51185330c1e 0x179c03d86a50f96 0x205404887e30bb2)) (q (w 0x1e943de87cd0eee 0x1dac38a87c30f4e 0x1a6e31787bf0f82 0x1a8c03d828b0701) (w 0x185402e86990f92 0x8940e0855d0ba2 0x27c04d80910fc6 0x1a960ec8537102a)))) (q (q (q (w 0xbd442880cb11e1 0x288e40a80910fc6 0xabc30e852f0d49 0x1a643e486a300f6) (w 0x7042ae85d100ba 0x7640698a23044a 0x165428f869b0ad6 0x205404f80910fc6)) (q (w 0xf441e985370aca 0x1e9c3c387a50eee 0x1efc3e087150f86 0x1d2425d851d10e2) (w 0x106c31787bd0f9a 0xedc04d80a1074e 0x139427083c1134a 0x130c24d886d0d06))) (q (q (w 0x14041738307157a 0x1aa43cd86b68d33 0x29428f807b01d2 0x15bc264828d126e) (w 0x1d4c25d856912d6 0x1e9c3e887490f0e 0x1f0c3dd83af0f9a 0x1a6431789a50f7a)) (q (w 0x14dc34184e5020e 0x205404887e30a02 0x126c261830710da 0x1bba074c2e7157a) (w 0x198c32585b909de 0x20644d185490bee 0x21b403f80610fce 0xb2a341cabd060e))))) (q (q (q (q (w 0x1a6e0e486998676 0x106409083c10ef5 0x30c28e88710d06 0x1ddc3a487530976) (w 0xed43e687d110b2 0x26943de87bb074e 0x27404d85010c5e 0x126c183886d0142)) (q (w 0x2c5a341c86505ce 0x14744388669068a 0x12ec264884d0212 0x1d4c1e085790b1e) (w 0x106421087490e2a 0x1f343e087d110b2 0xe9c1da884909ca 0x1a0c3de87bf0f76))) (q (q (w 0x26c280862f134a 0xb9c24d84c30142 0x3a4183886d10ca 0x15a450c855a81d3) (w 0xb9e1cb843e8213 0x1eca341c9870595 0x1f2435146a59256 0x14dc29c88d48d47)) (q (w 0x13ec1d0843e8ddf 0x1a0c58743a189f2 0xdac3334749839a 0xed435289548ea7) (w 0x1dde4d982cc8d4b 0x1dee0e683b51289 0x21f23c3c49d15b5 0x1ddc31147a581a2)))) (q (q (q (w 0xfc4f1477781a2 0x1ebe3d786228f7f 0x291a495c34705b1 0x1bc1a149558a6e) (w 0x87c21049b380da 0x259c3c2421f8442 0x259e2a68abe8f0b 0x9dc0b4893f00e1)) (q (w 0x1ac2eb49e389ee 0x7fc1794a2380da 0x29960fc82ea948f 0x2c42393c7c90e4d) (w 0x170c30f40bf817e 0x1ec351868e8f93 0xc940b4891894e3 0x14dc2b54919865a))) (q (q (w 0x185c58f8780951b 0x2aee253862a8f03 0xc9255ec2c51695 0x13643244abf8496) (w 0xa6c1964ad58b22 0x2c5e2fb86689623 0x2c7e02684df024d 0x2c860db81b50649)) (q (w 0x752596c04d023d 0x59c06a4b31835e 0x137c3244b358166 0xcbc1924b418b22) (w 0xa0413f82d89697 0x19ce339800896ab 0x18842ad4b578d22 0x1743b186a096bf))))))) (q (q (q (q (q (q (w 0x2d862a485888d43 0x2d8e147828d05b1 0x1ea5b2c26b049d 0x90c19246a38d46) (w 0x1e3e3e6878e96cf 0x4a2378c7c10de1 0x1e9c3c94b69809a 0x2dae25384ce8f27)) (q (w 0x10e42a485f90b71 0x1f3e3e7865e96db 0x29925b7c4390b7d 0x99415c4b71857a) (w 0x290e0178a4284cb 0x2cd2173c45305cd 0xb40e94b358056 0x75601681d483a7))) (q (q (w 0xee21dfc02f077d 0xbc1de43b9805e 0x81601f8204877b 0x682103c03f040d) (w 0xb40eb41a1813a 0xae604f82b883af 0x80a082c03d0209 0xf40814203807e)) (q (w 0x40601e81008207 0x251a07fc03d01fd 0xec02849478082 0x68e04e81a280a3) (w 0xaea027c03b009d 0xac06a42bb813e 0x124e050849281ab 0x14a24bc0a1092d)))) (q (q (q (w 0xbc1dd40538076 0xfc602083f08777 0xfca1f7c04107dd 0x28424a43f38082) (w 0x28f60178a3c892b 0x2c72568c58d15a1 0x27c1324b1d89ba 0x2cc61338b3084cb)) (q (w 0x11a025c0210095 0x8402440478042 0x25262a689488093 0xf621ebc03907ad) (w 0xe41ea43d98072 0x7b601b81ec87ab 0x3b20f7c03703dd 0xd407540ed806a))) (q (q (w 0x253e020894e81d7 0x291a58fc2fb163d 0xbec5a04a47857e 0x285e2ed8a169683) (w 0x16a256fc4af15bd 0x2f405f45a9895e 0x23c601b88f0817f 0x42249bc035126d)) (q (w 0x14e435241098a6e 0x19de33b800896e7 0x2233dc67b0011 0x19fc004467d8cfa) (w 0x19fe34f805c8013 0x1ea02ec69d00b9 0x1aac03d469d8d52 0x1a7e35880ae80f7))))) (q (q (q (q (w 0x58a057c6af015d 0x1b340b146a98d9e 0x6b636881ac82c7 0xe4a148c6eb0521) (w 0x1c841c946ab8e4a 0x1ac638f83928d5f 0x113a1c9c7230725 0x1ecc311444f8e8a)) (q (w 0x1b3e3d886228d9b 0x188a368c7b50c45 0x1e9c1c946238f6e 0x1bae3b8875a8727) (w 0x1aaa354c7710d51 0x1c7436146ab8ee2 0x1c3638e870c8d87 0xa4234fc71d0d3d))) (q (q (w 0x1f3438342918fa2 0x1c763e6875c8e0f 0x58a057c7cd015d 0x1f340d641638f9a) (w 0x1ac63e686b0835b 0x1eba227c7cd089d 0x1f04357471f8f9a 0x1b3e3e086ce8d5f)) (q (w 0x1d02372c7cb0dc9 0x1ee434947218f96 0x1ad63dc86b48d27 0x1a5233bc7b90ced) (w 0x1e6c39646958f36 0x19ee3cd867a8e47 0x1a7233fc79b0cfd 0x1d8c397469d8f36)))) (q (q (q (w 0x19f63b1867c8e4b 0x1a5a03dc76300f5 0x1c3c00446978e1e 0xf601e801c8013) (w 0x72043c0870039 0xc400e470f8fba 0xee01d801c8063 0x7201fc03f0039)) (q (w 0x20c00e40418082 0x216042801c8107 0x72396c8170039 0x20d400e472f9032) (w 0x1d16414801c8e83 0x723adc8210039 0x207400e475d9072 0x1dc6416801c8ec7))) (q (q (w 0x723cdc83d0039 0x210400e47a7908a 0x1ec6412801c8f5f 0x23a00ec8310039) (w 0x4c04740118022 0x5600a808e8027 0x12a047c7e1011d 0xcc023404b8066)) (q (w 0x1260198048808f 0x11a025c0930095 0x24c02440478126 0x14601480508093) (w 0x14a027c029009d 0xa4c13240538052 0xa4e0168b3084cb 0xc2387c01f0e1d)))))) (q (q (q (q (q (w 0xa401d40318fbe 0x1cb63f2872c8077 0x23a397c7e70e5d 0x200c3a0408f8fce) (w 0x1d163fb87448e83 0x1d723adc7ef0eb5 0x1fac3b1475d900e 0x1dc63fd87708ec7)) (q (w 0x1e9a3cdc80b0f35 0x203c3d747a79026 0x1ec63f987b08f5f 0xdea00ec7ff0039) (w 0x78c3d9c2d91396 0x9ac2e047b5868e 0x10ec1d247b78b72 0xafc16087708f73))) (q (q (w 0xd1c1bd47c19136 0x1f362c586468f97 0x1f46020803f0b11 0x16623eec06d0295) (w 0x1f862c18589080e 0xb1a401c0fb05d9 0x14a405c00b001a 0x152c2c040538136)) (q (w 0x206629c855a902f 0x2a7a40ec5db0b3d 0xf426948218a7e 0x7f42c448258082) (w 0xa7c15181be9053 0x123c2448914905b 0x20d612589189063 0x234a41cc23d0b79)))) (q (q (q (w 0x2106465883d8a26 0x210428b851d1185 0x21161988b1a9083 0x231248cc6c711d9) (w 0x14dc38f49cb8a6e 0x19dc3a14a9f8f7a 0x2c6e1db84b88e87 0x243452f8b318a12)) (q (w 0x14f406980cb066e 0x1c7c16782cb0a76 0x2b4a5bac98f13aa 0x243984ad38b86) (w 0x27544224b7787ae 0x188c37b884496f3 0xed40658b7696f7 0x14dc01c84b9158a))) (q (q (w 0x19425bbc53d0a76 0x2b4c2b14b7d8b86 0x2dfe38f87d295a7 0x190a5c0c6b50d4d) (w 0xad43da4b8385f2 0x18cc5ba87bc8f6b 0x223c4688b85839a 0x2e1e400883310be)) (q (w 0x5400880130e81 0x17dc458486190c2 0x2e2629b8539115e 0x2e2e17c84df0c89) (w 0x19025c6c5131155 0xd1c4534b8f8b16 0x2e4e24883fe9723 0x21125cac2f90c89))))) (q (q (q (q (w 0x237c44b896392c6 0x2e662e48912972f 0xfba5cdc2b51545 0xd6416d4b9d8902) (w 0x2e8615a837a973f 0x2e8e06885030975 0x297a0b7c16f0a21 0x124445e4ba58e7e)) (q (w 0x2ea615a861c974f 0xcde19b81c90595 0xb325d5c0f705d9 0x7744774bad8662) (w 0x3dc2684baf83c2 0x221417c88a69763 0x24525d9c6850f96 0x223a5dac863106e))) (q (q (w 0x170c5514bb78a2e 0x2eee19786531773 0x2b6e24e850315b5 0x2ef624f84a11219) (w 0x1f545dfc6f11089 0x3444cb8a529783 0x12cc25889889787 0x27da259c621039a)) (q (w 0x2e3c26788cd0782 0x13041da88b909b2 0x1bcc37a8933133a 0x26260e680d1059e) (w 0xd3416d89ab1089 0x134417c80d7113e 0x262443e84dd0c8a 0x12ce28b84990966)))) (q (q (q (w 0x2dd41a6871314d5 0x217c41988010a5a 0x262625981cd0a2e 0x14f447680a90ce5) (w 0xb6c5b1830d0a76 0x1bb448087050d1a 0x2ce41a688450662 0x137432282f9113e)) (q (w 0x12cc4c48bc310fa 0x20042908523039a 0x12ce28b885f1066 0x1e2a4c4ca2f0d7d) (w 0x12cc46849ab8d86 0x157a259cbc10a2e 0xb3c5e0c621096a 0x18b40e68b87178b))) (q (q (w 0x18cc3de89d513a2 0x142c2848912970f 0x12cc28b8b86978f 0x2e82259c841176e) (w 0xcc45c3c9d50e26 0xbe44538347108a 0x22145e4c4dd0c8a 0x127444b81cd1786)) (q (w 0x2e1446f4bcb8a06 0x225c469849d1796 0x12cc408884310de 0x1c343ed44b39082) (w 0x14162828b1a970b 0x13e258dc8fb0ca5 0x278e32a865113c6 0x158a4ddc2891375))))))))) (q (q (q (q (q (q (q (q (w 0x7344d34bcb839a 0x173c2478616979b 0x2f460228400979f 0xc3c5e9c0a70269) (w 0x2f5636386e50472 0x2f5e00a8011007d 0x29c09a827d1231 0xc3418582cd06f6)) (q (w 0x1f54378834d0662 0x1f6c34587d30e0e 0x2f6e06982cc97b3 0x126c3674bdd8672) (w 0x173c247844e97bf 0x19fc1d78509084a 0x4d436486cb0cee 0xb2c16680a70352))) (q (q (w 0xcc45ec830d0616 0x2f743e98707069a 0xdf2212c7d50de2 0x2f66198844f832e) (w 0xb2c5ec81cf0849 0x207c3f6884b09d2 0x1f543788331069a 0x197a5f0c7db0d16)) (q (w 0x212c274834d084a 0x94c291881f0fda 0x223425389e3123e 0x109642687ef0a3a) (w 0x2f8e2a882410b75 0xe6c21f882511f6 0x3c40a584ff08fa 0x137426884cf01ea)))) (q (q (q (w 0x27641664be5894e 0x2fa60688ab317cf 0x19741988be510e6 0x143418284250bb2) (w 0x129c4f1891f0a1e 0x21343f7851d111a 0x127c2a286ce884b 0x185c156883097cb)) (q (w 0x136421042ad8c32 0x2fb626f8b8e97d7 0x298a5f7c1cd0849 0x2fce3ea8bf18de2) (w 0x2ce25fac539118d 0x8e25f7cbef17e6 0x231a4b0c13512c2 0x13645c74bf38bba))) (q (q (w 0x2fde1da8562971f 0x16ea5fcc6ef0d19 0x2e1c1654bfb8a92 0x2ff61988ba0970f) (w 0x73432e8bf10e2a 0x2172212c42517de 0x2c764288849163a 0xc3418580cb1375)) (q (w 0x27543838bdd059a 0x197c3de85230a42 0xd341988be10c66 0x13a4425881f112a) (w 0x1b9c5f2823897c3 0x20fc36486cb0cee 0x6a4065862f026a 0xc2c16582cd0556))))) (q (q (q (q (w 0xcc45ec837b061a 0x1f4c38389c9069a 0x2f744b787db0d16 0x2f963ea86f1066e) (w 0x1c1c18689bb0615 0x206c31987bd17df 0x3aa5f8c883108e 0x2e0616d8b631702)) (q (w 0x21ac5c08bef0df5 0x2f7416680cb107e 0x2e04054830c97df 0x1bb4480870505b6) (w 0x2fbe41f886b17de 0x2e1c21281cd17c1 0xd34198842517c2 0x2f864e48708884b))) (q (q (w 0xeb624f83ad0971 0x2ffe25080cb0c69 0x27440e68bc516e9 0x2dd631987bd13aa) (w 0x2f1c1d68bff0ced 0x1a8c35388ed14be 0x2f1c1db84c09803 0x300e35188ed14be)) (q (w 0x13045de83b714bd 0x18cc3de898f0c6a 0x1ef44c78c00980b 0xa341084c018c66) (w 0x28d425c42838506 0x14e446d4a35876a 0x24c04b8216980f 0x7fc1f68bd69813)))) (q (q (q (w 0x136c1f284d29817 0x303e1e089f4981b 0x1e9a606c0f71819 0xeb2608c2bf0582) (w 0x1b2c33b867f0a12 0x20445ba46c98d92 0x2e525bac86f1086 0x1c4c39d4b9589ba)) (q (w 0x221406882cd13aa 0xcc41a388a7172a 0x2abe3468aae9827 0x26741da8ad31469) (w 0xb2c37986f51252 0x1d3c5624ad38662 0x23040e68ad2982b 0x2b4e17c864509be))) (q (q (w 0x2dd446f8347114e 0xac452f4c17912e 0x1a1428585090d46 0x26743898ac50a36) (w 0xd2c16686f513aa 0x221406883310692 0x204460988cb182e 0x2dd446f886f1086)) (q (w 0x126c4654c13912e 0xac43648134982f 0xdec07281db02a2 0xb641868bd906fa) (w 0x1c144ce871305b6 0x1bb437a89d51202 0x2b4c45388450662 0x20442748bc91196)))))) (q (q (q (q (q (w 0x2dd446f886f1086 0x2fa20a8cc13112e 0x2b4e44286c98662 0x5462128c1302a2) (w 0x1a4c0ee80490425 0x32c52f805d121a 0x544259421381a6 0x109606b84d082a3)) (q (w 0x932259c6fb1689 0x2f1c1d64b45836a 0x23b4353867714be 0x282451d4b758d46) (w 0x34402283b5146a 0x26743798a2f1252 0x19ca504c6f5139e 0x294c5e4c49f0942))) (q (q (w 0x14f44a94c13978e 0x306639088ec92a7 0x306e52f83ad0ce5 0x18d260ec0cf018e) (w 0x23b45e38c1d1792 0x307e0e58c1d8d46 0x30861da8bc91349 0xebc52f80c90ce5)) (q (w 0x2f2431a84b9076e 0x308e35188ed178e 0x306e3518c1b11d9 0x1b32612c1c71791) (w 0x32c25d4c279266 0x2f4c1664c298942 0x13745d84bd397ba 0x297a616c4a71857)))) (q (q (q (w 0x70c4824c2f8d8a 0x30ce2a485829863 0x43e37a89cf021d 0x235a61ac0f70249) (w 0x18cc41f4c378bda 0x30ee383830c9873 0x1d6a61ec0130f5d 0x146c4764c3f8026)) (q (w 0xf1c1fd4c418306 0xf1c1ff4c43890e 0x2a409a4c45890e 0x2a5425c4c4782f6) (w 0x312e2538c0c9893 0x3136319893917b9 0x20844158c4b106d 0xdc417823907fe))) (q (q (w 0x1a7401c80010066 0x1b2c51789330dce 0x2ffc31881350f86 0x2654614400189d2) (w 0x23b4363813517a6 0xac42978001107e 0xdf4185830d0556 0x148c274833106f6)) (q (w 0x1c54384851d0a42 0x2ffc1988bf08003 0x148c27480011106 0x2fec21f40018a42) (w 0xe6c23e84db07e2 0x134426b864b0a1a 0x129c07b84f909fe 0x220c46482310256))))) (q (q (q (q (w 0xce4626830b061a 0x176428e87090002 0x129c5d84001977e 0x21ac4ee85328557) (w 0x197c0008099012a 0x306a000c151069a 0xc2c0d482570512 0x27543838a6317ba)) (q (w 0x2ffc31987bd131e 0x14841a6865f0662 0x207c3f6884b0a46 0x2ba2000c001112a) (w 0x18cc3de815193aa 0x1b22410c0d10dcf 0xce406649dd869a 0x1ef44ea8bac819b))) (q (q (w 0x219cc63301a2 0xcc45f7400193ba 0x258c452835911ee 0x1474290852309d2) (w 0x22941ac86c893bb 0x2f22410c9dd1042 0x294c47682cf034e 0x2e0416c8b6301a2)) (q (w 0x1eec4c789d51202 0xd6447b8bff0f7a 0x207c44a88870c66 0x1474410884b0fda) (w 0x600085230a42 0xc34382871106f9 0x13e4095834d0662 0x14044b188c9094e)))) (q (q (q (w 0x23b21acc52d0a3a 0xc3412c8289178e 0x271438442598622 0x148c1a6865f04b2) (w 0x207c3f6884b0a42 0x223425384f90256 0x140428e8359112a 0x258c46840018002)) (q (w 0x412cc517111e 0x32c0be89ba8003 0xd66166830d0616 0x20860198b931055) (w 0x275425948f78072 0xcc01b82149377 0x2776118830a938b 0xafc5dfc5510c55))) (q (q (w 0x12342e3861697a7 0x2fc61a68a6c97df 0x2fee25782c10c55 0x2f92626c3eb0f5d) (w 0x44c0889509d2 0x34c562400184b2 0x100c1dc42598a16 0x11e424943b9872a)) (q (w 0x313e29b86ce97cb 0x23d2628c34d17f9 0x192c27b48f589b2 0x2fc262ac5b918a7) (w 0x70c4b04c578e2a 0xc3418580a702a6 0x1c1c19b82cd0596 0x177438a87130de2))))))) (q (q (q (q (q (q (w 0xad432f837b0bd6 0x13a4291834d0662 0x1f3626f87cc98b3 0x316e07b84dd024d) (w 0x31643ed868b18a1 0x217c5ea88ec98a3 0x145c2f585dd1066 0x270c0a981c302fa)) (q (w 0xb2c19b830d0cbe 0x1bc4383897f059a 0xdec38a87130e22 0x31441a68331056a) (w 0x2f562c589e88387 0x2f741ac87db0cbd 0xb6c4ea87070e06 0x134444380d70966))) (q (q (w 0x1b2443984dd185a 0x1474447888d094e 0xd3419885170a42 0x40e1884b103e) (w 0x314650d87328003 0x222a62cc0991061 0x2940754c5d8922 0x2e5e0008b9698bf)) (q (w 0x3186118812b061d 0x318e247844b0c2d 0x2452628cc5107f1 0x122424781970692) (w 0x319e349805c98cb 0x3102634c5cf0ba2 0x173c2e88c6b9226 0x14bc62d861f1196)))) (q (q (q (w 0x229c4428193033a 0x2ecc1bd80430516 0x8443e586850706 0x2cec36f8713042e) (w 0x73442286f313aa 0x20445cb8331056a 0x444b886f1086 0x7160e28c1c972f)) (q (w 0x187a5d9c19f0701 0x173c4894c5b8b9e 0x1962637c8ed18db 0x173c5e54c718b86) (w 0x243c52f4c73876e 0x31d629f871e921f 0x132263bc5dd0cbd 0x302263cc039006a))) (q (q (w 0xed433a4c09839a 0x31f62f5865e98f7 0x25c30e435b86b6 0x24a43664c7f8132) (w 0x320e4ca84bc9903 0x16cc599c1cd1665 0x1bcc4948b32990b 0x2e4e0228b92990f)) (q (w 0x1b42644c2770685 0x1b146234c8b933a 0x25bc08787e8991b 0x43e01180210d12) (w 0x8e2098c1310d51 0xb3211cc1a904ae 0x344344c6331272 0x24c20088569273))))) (q (q (q (q (w 0x5401e4c8f8132 0x14fc4884c918026 0x31606282cc9223 0x324e0fc82f70455) (w 0xf0e25283c30991 0x129616d828b05b9 0x11cc64ac18311d9 0x152c2a6879a992f)) (q (w 0x326e0c580fe9933 0x12ea64ec6010cd1 0x244a64fc2cd132a 0x325a650c16104ba) (w 0x1c7a64bc0391226 0x71c4814ca38a7a 0x3296640855a9207 0xb2a653c3630649))) (q (q (w 0xd443514ca98de2 0x1e82655c2db094a 0x32be56e8cad93a2 0x32c629c85dd0ab6) (w 0x32ce14281ab046d 0x32d630b89790c61 0x32de19382690659 0xb6c492c9250df5)) (q (w 0x32ee38f86fa9973 0x126c068874f0979 0x32fe0a084fc997b 0x23ba660c49d1745) (w 0xffa661c3d107a6 0x2d242b74a15942a 0x73c55c4b498992 0x63c0c4811e9573)))) (q (q (q (w 0x291433382a506da 0x331e0d0811e998b 0x19ac01580291989 0x33260c48666998b) (w 0x204a665c2bd0685 0x14743ff4ccd8a3a 0x334615a875a999f 0xedc669c3af1209)) (q (w 0x73c0e380d319ab 0x265425c4cd79852 0x164432349958596 0x336e23f84fe99b3) (w 0x202c1b5808f11c2 0x1f9c033806500d2 0x19ac33382a50c52 0x336c047480b948a))) (q (q (w 0xa944058367063e 0x1d043358a450cce 0x2c28e85131026 0x202e314800f001a) (w 0x1082470c5f70cc9 0xa4034841d17ca 0x61c0d04be5805e 0x1ffa66dc129024a)) (q (w 0xcc465e480b9016 0x19c0328cca99bb 0x32a438a837a9997 0x33860e68b8699bf) (w 0x24123e5c2b50f95 0x339629d8ce38a7a 0x30d2673c6210979 0x84261ac02b0052)))))) (q (q (q (q (q (w 0xbe43f982b503c6 0x1bdc16780d10fd6 0xad41084ce98dc6 0x1bcc0f186df19d7) (w 0xcbc66582cb0fe6 0x1dfc58785c30ca6 0x1d6c3ae81cd19d2 0x13642c8858b0c8a)) (q (w 0x2c006800f1016 0x140419789949997 0x170c31086510ca6 0x7341da8bcb12b2) (w 0x1e845dd82ca932b 0x26543bf89d10dee 0x3c3ad81cd056a 0x332c3fd800b001a))) (q (q (w 0x2eee17d8644932b 0x284c1664ce989ba 0x1df43bf899d0dee 0xcbc3a784c09427) (w 0x170c32886530a02 0x1d8c0688a130ab6 0x16343ae853719d2 0x2c006800f132a)) (q (w 0x332c3fd880b076a 0xb3c3108c82932b 0x734665c3b512b2 0x1eaa677c7fb19db) (w 0xcbc30b82cd0dee 0x140432886550b86 0x204a3d5c49113c2 0xc4c5f4866506a6)))) (q (q (q (w 0x17642808655065e 0x1fcc24887ab13c2 0x1fbc0cf82f7058e 0x1fec1da8a1319de) (w 0x1d8c32184d901a2 0x3c005800d09ba 0x1eae40589950c82 0x1d6c3ae81cd1315)) (q (w 0x13645f285910b16 0x262e007800d0016 0x18a44e784250219 0xd4c4c784b2884b) (w 0xaf45de87f3097a 0x71c0e7874514be 0x1df438c8ccb17e2 0x1f943ef801f084a))) (q (q (w 0x142c33588130c52 0x1fec24889e10a12 0x1eac068819f1316 0x202c005800d001e) (w 0x8bc14a82b8884b 0x19c014802d0456 0x73450482ce932b 0x18e44ca875b1413)) (q (w 0x262c3fd84250c7a 0x3400787ab01a2 0xed4212c80b0016 0x8440f187f29317) (w 0x1bcc3a286df057a 0x73415a82cf172e 0x16442c5875b0eba 0x3400787ab0cd6))))) (q (q (q (q (w 0x1dc45f280d10016 0x2c006800f1316 0x284e1da87fa9317 0x202c212898b09b2) (w 0x73450e8cee884b 0x26ee31489ba9317 0x287629d853d1219 0x7c6398ce512b1)) (q (w 0x332e0e687e50fbe 0x18740bb85e91701 0x1a2c3d082db0702 0x1dd43bf89d11202) (w 0x26ec165833b1996 0xd4c4c580cb01a6 0x1d6c3f981cd056a 0x1f7c32382fb05f2))) (q (q (w 0x19ac40984c30fca 0xfd421287eb09ba 0x3400787ab0922 0x6820bbc80b0016) (w 0xa4094812501ea 0x1fea4c5c0650056 0x262c31d8be502ee 0x1eac21287eb09ba)) (q (w 0x264c20041779016 0x1eae4e3837c884b 0x306a405c193023d 0xa240be835909d6) (w 0xdec06581a904b6 0xc2c186865f1386 0x1a2c16682cb17ba 0x263c4ea870712fe)))) (q (q (q (w 0x18cc3de87bb0f8e 0x1ebc3f287df003e 0x3c006800b02ee 0xa466d44eb869a) (w 0x199a4ddc0650056 0x332e1be8be5868a 0x199a664ccc90341 0x7345584cdb86ce)) (q (w 0x33ce1f2880699e3 0x5dc67ac62f0f5d 0x33de007800d0016 0x12e20cdc19b0a65) (w 0x15564c7871f0aaa 0x12f267cc4b7059d 0x33ee5de868d0aae 0x13aa34cc1cf0d31))) (q (q (w 0xaf43fb84eb8662 0x196c0bb866c99fb 0x244c0c088ec99ff 0x31642ec8cb49a03) (w 0x1f7c00f81830cd2 0x3400581770f5e 0x2ffa681c345001e 0x2c0bb87af0a02)) (q (w 0x1eba682c00f001a 0x34005817717fe 0xc643a24d07801e 0x32d42e18659068e) (w 0x1ebc281852b0e82 0x3c006800b02ee 0x34261a286690bb2 0x341467f88131a0e)))))))) (q (q (q (q (q (q (q (w 0x33dc3dd890105b6 0x341606582cc99ff 0x176430c80cb1505 0xd141a988130cca) (w 0x275428086510b86 0x33dc3e18b3b0f7a 0x1eec48082db17fe 0x5dc3d78cff19ee)) (q (w 0x2a0e007800d0016 0x12f426884db1425 0x18a467b87bd131e 0x7405280ab01ae) (w 0x2a0c06c87eb01ca 0x2ae007800d0016 0x284e32a832f0599 0x3412541c603011d))) (q (q (w 0x1ec415e87f70662 0x18dc3de89d50156 0x3400581770f5e 0x2d8c30c40ab801e) (w 0xc5c1264cff855e 0x1a34612855c9a0f 0x2ac3ef801f12a6 0x342e0e382ce984b)) (q (w 0x1a3452f8bc901a6 0x30944a985d10b9e 0x2ac3f287df003e 0x201a612c8ed0d46) (w 0x14e429b879b0bee 0x3436007800d0016 0x2cec30e83770a65 0xdde3e2876f0f86)))) (q (q (q (w 0x30963f287df1849 0x33dc1bb85011a11 0x204c1a286690bb2 0x12246124d0986a6) (w 0x27544e887bb1a12 0xd441a78cf70f7a 0xdcc5ed8830984b 0x1f943ef801f0566)) (q (w 0xacc19d837a9a13 0x309467b87c70d16 0x2d8c23a8c6e9a1f 0x1f7c00f861d0c3e) (w 0x24043e18b3b0fca 0x1aca637ccf70f76 0x146c65a80eb18da 0xb2c0d38c1b08ea))) (q (q (w 0x6746378b5506f2 0x7c2998179033e 0x263c05587e50fbe 0xb6c16c87bd13aa) (w 0x343c3dd8901184a 0x1ebc67b87c50ede 0x3c006800b02ee 0xcbc6388cb48157)) (q (w 0x14b4476837d08ea 0x1f1c34587df0302 0x1eec4808c2505b6 0x1f9400f8d0f178e) (w 0x2c0bb87af19ee 0x2ac280800f001a 0x33dc3dd890116aa 0xde62e18ac682ef))))) (q (q (q (q (w 0x14040bb861f06f6 0x1a2c3e18b3b0156 0x2ae6128cf70f8e 0x1fbc403858f0451) (w 0x9ec0ef81eb0572 0x7640338029005a 0x67419e837c82ef 0x33dc3e3868b18db)) (q (w 0x136c2684c6f984a 0x37400e87eb1a23 0x5dc6378c5901ce 0x7c05584910ee2) (w 0x35c16c86290fbe 0x1eec4808c2505b6 0x3c006800b19ee 0x57456240ab9a1e))) (q (q (w 0x55c562415d82c2 0x55e0ae837d02b6 0x56e223844915ad 0x30961578b630c39) (w 0x5661c0815906f5 0xaf43fb80d11759 0x3400580ab0f62 0x33dc3de89d5001e)) (q (w 0x2ac67e87b0975b 0x31be007800d0016 0xabc1598d0306f9 0x2cec30b86190a5e) (w 0x33dc3e3868b0f86 0x1ec415e87f70662 0x34005800f0156 0xdac1728cc699fb)))) (q (q (q (w 0x176433482df198f 0xd0c32c85c319fa 0x19c032802b0052 0x1fdc5ee8bad0fd6) (w 0x3405587b1057a 0x1ef44ea800b001e 0x2eb6637881319ee 0x1940158029198d)) (q (w 0x3c00680ab0f62 0xd2c5ec4c6f8016 0x331e52b8ab297b3 0x2ac3d882df18dd) (w 0x19a4005800f001a 0x1f1c3458cc70fd6 0xaf43fb83310bb2 0x2c67b80ab0f62))) (q (q (w 0x204a16fc00f001a 0xaf43fb82df09d6 0x3400580ab0f62 0x11f404742df801e) (w 0xdec0ce8c6489d7 0x1f7c00f83830c3a 0x1a2c3e18b3b0fca 0xcc416f8cf70f8e)) (q (w 0x2ac3d882bd0fee 0x3196006800b001e 0x1854299819d1891 0x1f943ef801f0ab2) (w 0x14043e2876f131e 0x1f0c59d8bcf175a 0x73c63281c705be 0x275415e87f714c6)))))) (q (q (q (q (q (w 0x2ac3d88cf70f7a 0x2eb6006800b001e 0x7c0ce81971061 0x3422624c7e50fbe) (w 0x185c624837d0696 0x73c63282af175a 0x1f1c34587c31676 0x1fdc531833105be)) (q (w 0x275405587b1057a 0x340058cf70f7a 0xcbc32b40ab801e 0x195e48082dc85bf) (w 0xa425d6c389084d 0x6a41ae8b5516c6 0x7c5de86a3034e 0xa4648087e50fbe))) (q (q (w 0xd763198ae70991 0xece1d9844907f1 0x1622099c0a70265 0x2f2447644498406) (w 0x1d9e480876695cf 0x156a504c0d11411 0x1d3c52a4c4996fa 0xcec64b474f81a2)) (q (w 0x1324284850b18cb 0x295416682db094a 0x263c4ea89011436 0x126c08686bb0d72) (w 0x67c3f2801f01a2 0x204a637c7f301c2 0x325e1a28353122e 0x43435c890105b6)))) (q (q (q (w 0x331e068819f0fe6 0x278264bcc970fe5 0xed42488be91382 0x190417e85910ff6) (w 0x3440cf81070c8a 0x280c3a04cf7992e 0x331c06b8a038a2e 0x7467b866b1026)) (q (w 0x2c007800d18de 0xe044e7871899ef 0x26543ad82b51476 0x3400586390c7a) (w 0xa442b04719801e 0x122c346892914be 0x27843a3874d090e 0x18ac29a83b516a2))) (q (q (w 0x140428885c3094e 0xcf438c86550ca6 0x2fa406e832f0676 0x19400f8069198e) (w 0x67c3f980ab0fca 0x13643fd8c9701a2 0x34637801d19ee 0x135a06ec00b001e)) (q (w 0x199c1b3894701fe 0x195428884a70cc6 0x2fa4364832f0e8a 0x325c06e88130cd6) (w 0x1a40058c6f003a 0x1f9c032800f001a 0x119c59140dd820e 0x129c47684f70cd2))))) (q (q (q (q (w 0xcec3a08913064a 0x1424285801d065e 0x140463789390a06 0x1f943ef801f00d2) (w 0xd1406e87af0156 0xd4c4098351069e 0x3c3f983470e8a 0x14a2148c00b001a)) (q (w 0x263c6378a53093a 0x1a743b083530f7a 0x1f143b7853308da 0x1ebc148819f0c66) (w 0x3c006800b01ba 0xd3c3f287df06a2 0x34408942918fe6 0x8943ad820f090f))) (q (q (w 0xb641c081d90552 0x24044e7868b0522 0x18cc3dd87c50f8e 0xc04014802d033e) (w 0x3743d787f3020e 0x376007800d0016 0x19ca107c53f0da1 0x163432342918786)) (q (w 0x4a40c381048787 0xac014800b024a 0x15861938744830f 0x62c16d818f068e) (w 0x3400580d7020a 0x1fcc26180ab001e 0x23c2fe824e8d3b 0xd1c5354719853e)))) (q (q (q (w 0x29ae0c981208ec3 0x7c16b81a70521 0xcf45ed42918fbe 0x7c0e48c309647) (w 0xcb20e4c7e50fbe 0xdc25edc24906ca 0x1a2c3b04c31854a 0x331e14d85ba98df)) (q (w 0x19a267bc9f70eb9 0xd1c3a283250e32 0x3c006800b068a 0x1c663f980ab00ce) (w 0x3082541c6011505 0x1acc16582d9034e 0x1eec07589d51202 0x1fec3198bff0f7a))) (q (q (w 0x48426e84db0f5e 0x3400f800b01ae 0x1f7c0158029001e 0x65c26180dd0fd6) (w 0x3342610c7f306fa 0x2c26e898b05f6 0xdec67a800f001a 0x1bf438187150f8e)) (q (w 0x3346007800d0016 0x65c5e386b301d5 0xdec610825b014a 0x1a2c16582cd06fa) (w 0x18cc3de87c713aa 0x35c09084dd0f5e 0x7c0058cd105b6 0xac014800f001a))))))) (q (q (q (q (q (w 0x3743f587f30fca 0x11cc2b44cd18986 0xacc600853719fb 0x24cc3f287df003e) (w 0x3162681c6310f86 0x340c30c861d04c2 0x24cc1658af51646 0x1ef43e189d51676)) (q (w 0x1764541875d0c62 0xd4464b86690f5e 0x2c6688345069e 0x1f7c007800d003e) (w 0x325e3f980650342 0xfec0f4847307b1 0xec41d680470ce6 0x244c34a87230916))) (q (q (w 0x3ac35986b7178e 0x14643f287df003e 0x1ef44c7850317fe 0xeb631987c3145e) (w 0x122c1fdcc67008d 0xf041da83f907fa 0xeb43a084a709ae 0x136c17f87fb0412)) (q (w 0xb6406b8121023e 0x1eec517890105b6 0x2c31686330f86 0xa4007800d003e) (w 0x130c3f987e50056 0xcf419d80dd0fd6 0x251c5b58510875b 0x19ac52286670caa)))) (q (q (q (w 0x1c641d6880f09ba 0x1f9c0348c97065e 0x3743f580650342 0x197c4e18b80875b) (w 0x1eec4bf89010a46 0x13743d7863317fe 0x1f7c007800d0016 0x122e26187eb0fca)) (q (w 0x1d740e68bc112bd 0x1c7c2ee879b0a92 0x133c3ad85350782 0x3400582fb0c56) (w 0x204c3f980ab001e 0x274406e87eb1316 0x145c3a084a719ea 0x1c0c3ea87c70cbe))) (q (q (w 0x35c16d86fb0dfa 0x1fac01580290242 0xd4c03281a101ba 0x3c3f983ad1026) (w 0x2f1a34ac00b001a 0xdf447686b78676 0x197c4e1852d16c6 0x25fc480868b0a46)) (q (w 0x1ebc31987bb0f8e 0x2c34a84dd0916 0x1f7c007800d003e 0xd4c06e87eb0fca) (w 0xeb63f983ad1026 0x2f1c34ac33b0599 0x7c5c088ed0196 0xd4c06e87e50fbe))))) (q (q (q (q (w 0x24045b187bd13aa 0x270c24587f30f76 0x130c06e85230cbe 0x1eec4bf87f306a6) (w 0x3c0068a028917 0x1fac1d680f50016 0xcbc2b0471981ba 0x34005837d0ec2)) (q (w 0x15863f980ab001e 0x2c391c66b19e9 0x1c8a3f3c00f001a 0x3c00687151392) (w 0x1c6440986670016 0xa401581210312 0xeb406e87eb01ea 0x24cc4fa875c8e47))) (q (q (w 0x1f9c12787c30bee 0x1c8c3b08745065a 0x204c33386690bb2 0x61426a83c10e32) (w 0x2c09081930312 0xac014800f001a 0x2243f980ab00ce 0x3743f583ad01ea)) (q (w 0x2bd46128d028e33 0x64c3ae84910706 0x19a40c885d90bee 0x2cec26d87fb02e6) (w 0x1eec48087c31266 0x275459187c70d16 0x13743d786330f7a 0x3c006800b0e32)))) (q (q (w 0x1fac1d680f50fe6 0x2f1c359472381ba 0x64c075825b1842 0x7c2b082db06f6) (w 0x24040b984c30fca 0xb2c3e3868b0f76 0x1ef44ea82cd0196 0x1c6426e87af0c66)) (q (w 0x1fcc007800d0016 0x3ae06e87eb075a 0x3ac1a987231025 0xcb4193824f065e) (w 0x1fcc0558067001a 0x75c3ad0112 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139649252057147),(4,15089733908562725355524),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,963876983758012502),(24,106663500726279),(29,106663500726409),(30,873787398286360708),(31,873790147803627652),(32,896322989347455108),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,92369178460297),(40,109961364504713),(41,13423149193),(46,14610163604140780027908),(61,14942214005766452543494),(65,873787398823231620),(66,873794545850138756),(67,932351786366419076),(71,113261375897733),(85,1466501),(87,15384953866938338148371),(90,14161191057),(95,128658296758419),(98,169328817414163),(102,169328750338073),(106,10470203538),(110,12214902809),(116,1810577),(117,7932955738440859861125),(118,10256777044239291965458),(127,819742003801809042),(128,963857191877664914),(129,963870386017198226),(130,963870386419851410),(132,495455339551440964),(135,10201530373),(152,1062180362358285082164988190740),(153,10404224882845128286229),(168,27984732180),(171,1531399801005391901),(172,175926021586973),(173,186922815856717),(174,186922815692829),(177,126033911165968225795260436),(183,121510666272957),(187,905296646316089383),(195,7969957311330068406405),(205,1585317651738239001),(208,10805821596),(209,10805805208),(214,15385025933329542971427),(225,8523309097),(226,3791291393376701726973202429270536171584274436),(228,40199587704545741788905490),(233,11275640994),(234,11544076450),(235,11544101029),(246,10846928735012546469922),(247,10847144907794660253730),(257,819750800968704162),(258,1035923583082487970),(259,1035927981531652258),(263,235302669836370),(265,27038928882457232248535300587749578342955208458244),(266,162730472685576),(271,65289669010055928265121957),(284,1342130966160039973),(300,22817726493),(306,1450155),(321,1333126515751460900),(328,65305262206336788407680674881234837522),(329,1400997),(341,986407080079843481),(342,61146719138570880019747796696910839812),(348,11879694508),(349,11879678120),(367,140753327849533),(371,128656686538949),(387,16711917713),(396,990912327229857971),(401,8707921669112951431347),(411,169328750469161),(412,8120655897),(428,427445830382106748159853238012572407562246),(429,210015244214319),(430,544983389171138582),(443,1697917538832875583),(444,14764843069),(457,128451984265228652957433923),(464,8634067138824441004186),(470,118209715093637),(473,1477231810236194886),(476,128106796474565),(477,13423386818),(478,13691822274),(479,13691846853),(481,1121523315305283753),(490,12027664488512367419458),(491,12027736546106405347394),(492,12027736550504854511682),(493,68312389428000567846273219),(503,963883583378350274),(504,1035941177416278210),(505,1035945575865442498),(507,128657424261157),(509,188180185631259202587132502020),(530,1896059428487593992),(548,589329282504743889796995547298),(551,175926021685279),(579,153933775577096),(581,13909822430905856204927),(585,14027440332),(586,14027440328),(587,14027423944),(594,170427993677846),(601,15348663965057452326967),(629,914340137441411205),(642,186923084300365),(682,229255490011218),(688,96721076151658147108864032),(724,8634062628077853401235),(729,3449189),(741,23891632205),(785,28991832146),(794,66526628167700),(811,227052842434582),(823,614088383898493834126666432648),(824,195720251195465),(825,14499438098204019703812),(826,23891632196),(827,14647012050793696116740),(828,170982581846078),(829,14794586003383372529668),(830,14942159955973048942596),(831,14794631044877875544068),(832,15089787958356128956422),(833,23958356004),(834,175925887369241),(835,9187532510326904512532),(836,8120664084),(837,3547457),(838,27716763730),(841,3252489),(842,20669898772),(843,3350793),(844,2523181),(845,20669898793),(846,11437828102495560310871),(847,15975249677297043800083),(848,14942204997467551956996),(849,14351918195407746891782),(850,59380205314121),(851,14610172612439680614406),(852,129660688624812113319378964),(853,129660910084843282132140099),(854,22012305413),(855,127243058445614023782727747),(856,126034132625999394608021571),(858,3252503),(859,1769965784941068292),(862,3449113),(864,66527836299334),(865,3547417),(866,3186971),(867,3219739),(868,4161232921),(870,28454961234),(871,28253634642),(872,28723396690),(874,572017629976780838),(878,3449129),(879,3481897),(881,3547433),(882,3219755),(883,8120508436),(885,3514711),(887,15705358435),(888,3449141),(891,3547445),(892,227053312335894),(894,3449143),(897,3547447),(898,3383611),(899,3416379),(902,3547451),(903,106663500726277),(908,118761685696645),(909,486442641329299476),(910,3416411),(911,27985199186),(912,3219787),(914,3318087),(915,3187015),(917,3252551),(918,106663500726289),(919,106663500726417),(923,231454446207017),(924,124804301578351),(925,175925887311897),(927,3187019),(928,981891382267494490),(929,12212041833064035303428),(930,873800593164091450),(932,59380540604457),(933,3449173),(935,50583373840409),(937,140754602614943),(939,3449175),(940,9408681751339450286230),(941,873790697559441448),(942,1035934577795940454),(944,175925820317728),(945,873787398353469464),(947,2892087),(951,3514721),(952,900826588974825544),(955,53881573179417),(956,187473981096004),(957,441403346520711209),(960,197369720045648),(962,197370860912702),(963,186923151482953),(966,3383659),(967,3416427),(969,3481963),(973,1053948976305422442),(978,119856968712213),(979,1144020968852832382),(981,66524614721568),(982,124258908332215),(983,1116999371088609400),(984,873798394140835894),(985,279256165937184806),(986,463903750927867945),(987,1071985919098699949),(988,71032730817084561135534275),(991,927846537807249552),(992,900826590115070006),(996,202326044966960),(997,1441184870067265577),(998,1121523314298650777),(999,202868419051582),(1000,71939609680752668994322564),(1006,923340188796805266),(1008,74962182506741867878875302),(1011,206725435089029),(1025,7932955736791659724947),(1029,6789090952341407989793),(1035,1071984270166769859),(1036,195720318378052),(1038,13355929156956256485450),(1040,180333329301511),(1042,65289927305004255789858948),(1044,8781690634857772081315),(1046,8818561578617231671459),(1048,200560190634605774638665482244),(1050,4827795385798881102874204188049540),(1052,8781713157803979694253),(1054,139652607492183),(1056,17047437526),(1058,20670013481),(1072,981897980142665818),(1136,1153061708111863998),(1137,8560329690579088072873),(1138,7969961829224420925593),(1139,8560329705973257412771),(1140,1071986469458452675),(1141,8120975442),(1142,14462598659850004201478),(1143,1582191371073917402547305542893572),(1144,2089281327771555914135819929124868),(1145,68312389428000567644946627),(1146,1121523315238387913),(1147,22013345799),(1148,1058466873409683663),(1149,1067482314773233796),(1150,66527366266918),(1151,2941049),(1152,3383607),(1153,188186834612586615306801168388),(1154,1541626551262151142884897198227460),(1155,1541626551262151111359699806633988),(1156,140204444573927),(1157,1062978719374139562),(1158,14351864145614343290884),(1159,1541626551262151142886546465669124),(1160,196819762864166),(1161,14499483139698522718212),(1162,1582216129875072045039775274549252),(1163,17114800318),(1164,10441208451781321949190),(1165,414376251064131654),(1166,8744815140767158894724),(1167,995415925716025476),(1168,10883876259756947587076),(1169,129208120131762),(1170,20871348244),(1171,1396163717401862169),(1172,3481957),(1173,170428262178854),(1174,990912328639144083),(1175,20670750756),(1176,140203705983135),(1177,3481959),(1178,2941239),(1179,2089303614319446410256819423412228),(1180,8120664089),(1181,3088741),(1182,7010609527555657932954),(1183,17181548747),(1184,1616818657256849444),(1185,1630363545428901930),(1186,441403346520670244),(1187,1076469725167599760),(1188,1121523314097201315),(1189,199018987479082),(1190,1071985917487964323),(1191,9408915964909761839248),(1192,1724912746170343449),(1193,1769969080590188548),(1194,486445390779531337),(1195,195720318345252),(1196,195719647010852),(1197,3383655),(1198,2941237),(1200,17614096474918247351157474233877225490),(1201,8120655913),(1202,8560329705974398525606),(1203,1044962120432017571),(1204,1612345298024783942),(1205,1612345298024849487),(1206,3514697),(1207,2523141),(1208,3252519),(1209,106664910282897),(1210,66525822787654),(1211,195719982514212),(1212,3088753),(1213,2924665),(1214,544996034964373574),(1215,3383679),(1216,3137657),(1217,69827109437502),(1218,69827109380158),(1219,2924853),(1220,2695449),(1222,572013782424338437),(1223,3416405),(1224,463921344993181769),(1225,3449161),(1226,127555698237573),(1227,22884417556),(1228,2924885),(1229,196268329041940),(1230,3514709),(1231,27984691220),(1232,188421),(1233,1603410124768157817),(1234,66526628167748),(1235,8120664100),(1236,495452590436925478),(1237,2941209),(1238,1873541430350741512),(1239,1400642026651025416),(1240,1058466323385409690),(1241,13758865594),(1242,20737441874),(1243,22817726469),(1244,1121523864993988761),(1245,118759605084293),(1246,169337474547732),(1247,170432825581606),(1248,17180631101),(1249,210015244378174),(1250,19864559623),(1251,2629753),(1253,126458199302230),(1254,2941281),(1255,3514649),(1256,3416421),(1257,1607829052335882248),(1258,3416373),(1259,2302073),(1260,2629941),(1261,1612398075388420194),(1262,1414224295399751739),(1263,202317387923497),(1264,414375150746861588),(1265,9445723878067929219204),(1266,2531609),(1267,32987496521733),(1268,8781695141208057897161),(1269,140754603008207),(1270,1148521271623344282),(1271,8781695141208057634985),(1272,196821105041446),(1273,196819494158374),(1274,196819964190790),(1275,196821105041478),(1276,23891599365),(1277,828762948696719399),(1278,1144019321196175518),(1279,8080529691030267969683),(1280,153933305774088),(1282,22012305416),(1283,855786745484230717),(1284,4899282969),(1285,204805),(1286,2892117),(1287,986403780672577683),(1288,1657454962382864432),(1289,169341972348948),(1290,1616836251590639624),(1291,1612347497383649353),(1292,2941285),(1293,3383639),(1294,1751954682080706564),(1295,886420685468344603951462367302),(1296,1071985919501590726),(1297,15906717853),(1298,210015244632119),(1299,8120885253),(1300,170435509993527),(1301,1071983720075149383),(1302,8523224525002509672598),(1303,3481929),(1304,66525956964372),(1305,6789226075724801400982),(1306,1603468390495232036),(1307,8781695141208057831625),(1308,8080642289268631748766),(1309,10330505466592283009044),(1310,14832672962),(1311,70126220762173494508462216),(1312,202326044966953),(1313,1663173),(1314,17114800366),(1315,1040435979809480854),(1316,20670021657),(1317,66526628167705),(1318,486442641329258516),(1319,990907380299604095),(1320,195720318304329),(1321,186923151409177),(1322,186923151450137),(1323,17114710079),(1324,69826370789414),(1325,25234964625),(1326,195719647010857),(1327,14315015698961427202052),(1328,18790686742),(1329,20670013476),(1330,8523251547150365376681),(1331,359033744110604699735278428183),(1332,153933305790472),(1333,7969682573058819293217),(1334,175926021677081),(1335,96723474268936069720817689),(1336,9777125665127778091014),(1337,13422960709),(1338,140754602647735),(1339,175925551824927),(1340,170430141227039),(1341,175924880646176),(1342,170435510526007),(1343,1441185969645920293),(1344,175926021562405),(1345,1148549312122437765),(1346,17114316911),(1347,140204444582108),(1348,1121515618656460869),(1349,27716763735),(1350,196819964190758),(1351,2547993),(1352,2287643980713353723912),(1353,17046839383),(1354,205521017735412419855581757444),(1355,230281935321941010966839869444),(1356,56494076273139503537539089506882338820),(1357,170428262178838),(1358,1396163717200535577),(1359,25300885586),(1360,13208332681419566948390),(1361,202317387866160),(1362,202317522370633),(1363,141303955464279),(1364,13577299093585620426789),(1365,13208440772759500111942),(1366,1657434623766790192),(1367,59380205240356),(1368,66527702040612),(1369,175926021685273),(1370,17180762173),(1371,70730241067229276641181850),(1372,195720318378029),(1373,124259512541362),(1374,855787295843999891),(1375,8670825501939333480611),(1376,8781690634857772146851),(1377,8120975447),(1378,186923151450132),(1379,15839494205),(1380,9187302805307043135638),(1381,17181958255),(1382,8560226109437798056007),(1383,8080624266071344644251),(1384,1121523313090568337),(1385,1143997876692041787),(1386,9445854480257496055977),(1387,186923151450180),(1388,195720251195428),(1389,22817759305),(1390,202317522370601),(1391,8634062628077853696147),(1392,8121049161),(1393,12483436605),(1394,195728975347748),(1395,205521622272109204564518944772),(1396,20669866004),(1397,65289668996545126698385477),(1398,8560325195776761806993),(1399,229254349119513),(1400,128658297348243),(1401,172627486793754),(1402,1612349146650828835),(1403,1071986469458731210),(1404,53880969199657),(1405,3449191),(1406,3137895),(1407,4058747620859293655081),(1408,13208364209366475661353),(1409,20669825049),(1410,1121523864994128056),(1411,9187518998432739565704),(1412,1121523315238314129),(1413,195728975347780),(1414,7969930299079226622021),(1415,195720318345257),(1416,7010605019008228188314),(1417,13577956699949817651248),(1418,140754602025023),(1419,140203505017022),(1420,196819762864198),(1421,9445791415016285667460),(1422,1121476027580071960),(1423,9187383865151929393302),(1424,855787295844130979),(1425,2523165),(1426,170434436251703),(1427,8670992152169519866010),(1428,193520221159449),(1429,193520221102105),(1430,60755311598650549368701076),(1431,51509674140279809521464314398301536260),(1432,22817685581),(1433,23891632169),(1434,1269909),(1435,1612349146651091017),(1436,210015244632123),(1437,3481969),(1438,1040450275608510659),(1439,8781695141208057520291),(1440,1153058407294771353),(1441,3023169),(1442,837765199746654375),(1443,8338874179505261658258),(1444,31133455808773400576704534),(1445,855786745484361789),(1446,22012305478),(1447,837767947586076827),(1448,186923151335444),(1449,140754603040999),(1450,170427993694255),(1451,9777071615334374490116),(1452,102266595139729),(1453,100617327698065),(1454,1441212909090226208),(1455,195720318181444),(1456,1071985919434211494),(1457,170431751839791),(1458,1067481766225600674),(1459,8670825501939333480621),(1460,65289410679062857581273236),(1461,120411020517574),(1462,1062978720179642575),(1463,8707921672962852905130),(1464,8523251548799699968169),(1465,59380809293897),(1466,462796979918535004008360628671263985942532),(1467,841829151022686816818828992516),(1468,27984879657),(1469,53881573171241),(1470,17181671533),(1471,25703497810),(1472,421968579764885573702872710316746273325062),(1473,1153058409375260825),(1474,3137851),(1475,34088887328804),(1476,1148549309102055482),(1477,1153058407294886041),(1478,117660227166266),(1479,1153058409308414153),(1480,1144014369366466619),(1481,1477220814649892889),(1482,1153058408234410137),(1483,17047027771),(1484,118780983649272328546811908),(1485,202317387866153),(1486,1076477972109123778),(1487,1396185707433091094),(1488,175926021685289),(1489,186923084300313),(1490,12212086874558538317828),(1491,128656283091025),(1492,202317522141225),(1493,7932955736791659724953),(1494,12175256455500821782597),(1495,17115392637100354808231985657279463428),(1496,972895731106373785),(1497,175926021586969),(1498,4665206772184756009858194104090628),(1499,119858042757160),(1500,202326044909616),(1501,1153058408301404313),(1502,1751945887061426180),(1503,129206710583459),(1505,50583038099481),(1506,195733739954212),(1507,1769965783800217604),(1508,1769960285570908164),(1509,195720318058537),(1510,8120664105),(1511,24696963149),(1512,12101424440460393652249),(1513,129206710624419),(1514,9187550532427432255689),(1515,62266099929281262238433412),(1516,21475319839),(1517,9408897926320587399322),(1518,20670013469),(1519,28253634647),(1520,3088699),(1521,1071986469458256035),(1522,17181958207),(1523,21542436884),(1524,4161241113),(1525,75264192528649149941842056),(1526,1153058409308299417),(1527,1657385143193149513),(1528,175930383753241),(1529,1053959969072603222),(1530,128657222557782),(1531,195720318099492),(1532,227064856494162),(1533,124259512279187),(1534,175926021677097),(1535,8120926227),(1536,20106155578099720460747616279288922116),(1537,56493771962711792333906370367485689860),(1538,2454399356308519151737917772185604),(1539,136355146301539),(1540,19864559633),(1541,4685768992811240399326955795775620),(1542,8523364151435908800665),(1543,196825936937063),(1544,1144020970262388862),(1545,973123631196442754169301942276),(1546,50583373840404),(1547,139652339056723),(1548,12212095882857438904326),(1549,3791251920622138898109324799368320405936848900),(1550,462804125168054410030650213721834789060612),(1551,3791291393376701719544353157058175450757513220),(1553,56494644185553516849444606166612099076),(1555,24092885074),(1556,22817767443),(1557,1121514518809600153),(1558,1121516718168400025),(1559,10441199443482421362692),(1560,1144045709810909342),(1561,1071985919501590694),(1562,7969961814929762885765),(1563,9150620958301275152491),(1564,25234964487),(1565,1878035133500973082),(1566,614080526323379183558149144696),(1567,510089935508051612032952303656),(1568,14462639201593573113862),(1569,12101455968956655894536),(1570,1477228511835529224),(1571,1270064574820999191),(1572,1603422219597004868),(1573,8523382168583197352089),(1574,74961924180252394809081976),(1575,28253675602),(1576,1544778657552711748),(1577,1157555411060670666),(1578,77682265618889182166008010),(1579,230905965142041),(1580,24482445145825900224364548),(1581,202315508850736),(1582,109962437730344),(1583,10256777031044749778965),(1584,1414224301640876091),(1585,202317522116677),(1586,188188346729240459607837638660),(1587,9777116656828877504516),(1588,1193513826516074500),(1589,1764757821445945662244164150018052),(1590,21475344413),(1591,238048227287072),(1592,14765490285),(1593,23891386409),(1594,229255355883602),(1595,210015244607550),(1596,188022327492615),(1597,23891632201),(1598,210015244238895),(1599,24696963089),(1600,23958667346),(1601,169880049975316),(1602,28253708329),(1603,20737515561),(1604,130304812990620),(1605,22884925522),(1606,1751949734949642263),(1607,180333329285137),(1608,62266099888742817472839812),(1609,75264192600692997936677000),(1610,14462598669196926779398),(1612,1053969321632612458),(1613,819740354534367378),(1614,140203236384958),(1615,50583038296084),(1616,118780393213842136464752644),(1617,27985068067),(1618,59380205240388),(1619,9408686257138436554922),(1620,28253323300),(1621,117579473290159396143366150),(1622,3023205),(1623,196270208417833),(1624,572016533485158441),(1625,1342104577746755623),(1626,66527836340304),(1627,855786745484386458),(1628,279256165936971796),(1629,20871659602),(1630,47833319702553),(1631,8117553796212875288733),(1632,22817759257),(1633,17115575191167699038926681480905146372),(1634,77078208316752015219957893),(1635,8781713157805590306983),(1636,140754602434716),(1637,1441292635360165920),(1638,17046741079),(1639,14362386559),(1640,7932919694797144834108),(1641,1541633978902386855166546592972804),(1642,170849024859902946555495235588),(1643,841827034553727050306499428356),(1644,1121515067961442473),(1645,140754602647711),(1646,47833319694361),(1647,34088887386148),(1648,4161241129),(1649,2008146737596386213003116612206596),(1650,245135098992517561557031370756),(1651,186923621056532),(1652,1153058408234295449),(1653,162730472685604),(1654,195717969027092),(1655,1603391427432488980),(1656,66527702040617),(1657,968384434159001702),(1658,1693489812353597586),(1659,108207347231570615480606790),(1660,169331032367140),(1661,1022656053029634251755664490500),(1662,1612349146651181135),(1663,1657495094422855727),(1664,1582216129875072036029827240738820),(1666,20670021651),(1667,6973675499864565571746),(1669,20669816852),(1670,140203772649571),(1672,968389382095708310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108574,get4 s2108574 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108574 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac1b3848b1025 0x1c6426e87af0c66 0xeb4007800d0016 0x1d02075c0dd0fd6) (w 0x1fec075814715b6 0x18cc3de898f09b6 0x1c6426e87af075a 0x3400580dd0fd6)) (q (w 0x64c66840eb801e 0x1fdc1a383310ec2 0x18cc3e3868b01d6 0x2c38c84dd0f5e) (w 0x1fac3f9800f001a 0x146c60040eb81ba 0xdec12d8b55075b 0x3400f800b0f5e))) (q (q (w 0x1a2c3f287df001e 0x69c53c8b230f8e 0xd1c3dd890105b2 0x275416580eb0ffe) (w 0x122e3f983310f7a 0x77c1068c451835 0x19543ad8501066e 0x2c662866b05f6)) (q (w 0x1f7c007800d003e 0xd0c06e87eb0fca 0x1ffc0338065060a 0xb340658b2301d6) (w 0x1fcc19882cb034e 0xb6424584df0ff6 0x2754517890114f2 0x1ef43e187bb131e)))) (q (q (q (w 0x3ac3ff80dd0fd6 0x160a106c7f3068e 0x201c57c8d0d0a6a 0x18fc17d875b03c6) (w 0x2c16c81d9198a 0xd1c182800f001a 0x137c3fd83310fe6 0x1fac1068633101e)) (q (w 0xea40e4433781ba 0x1d6c2808ad70762 0x331433582fb0caa 0x2c8c16582cd0196) (w 0xcdc37d898f13aa 0x18cc40784df0ff6 0x3c006800b041a 0xd0c19880dd0fd6))) (q (q (w 0x1ffc0338065060a 0x1a7409041c981d6 0x1eac3dd81931202 0x1fac01580290c66) (w 0xd1c07587ff01ba 0xc141a183310fe6 0x3382106c06700ca 0x1d6c19887f3068e)) (q (w 0x61c106880f05f6 0x3743f580eb0392 0x61e007800d0016 0x72619e819d0f55) (w 0x6840c481850ac1 0x32c34f420d8326 0xb3435b8ac4866f 0xb2a1d4c7e5003e))))) (q (q (q (q (w 0x14b45e3833b14f6 0xf5a245c7e5003e 0x122c56b838711e2 0x1a9c09b872b066e) (w 0x144c620851b0d8e 0x1f7c00f82dd0992 0x1a2c50d898f0fca 0x1eec4808a790f8e)) (q (w 0x1ef44ea8b230936 0x1fcc07587ff0c66 0x150c1c6867287af 0xe363ef801f0ade) (w 0x17dc0a3824f0659 0x201c3348a830c06 0x1d042458ad7071a 0x2c28984c71882))) (q (q (w 0x1f7c033800f001a 0x27544c780ab0fca 0x1a2c3e189330f7a 0xe361a286330f8e) (w 0xf5c16bc0e505ae 0x2c3d781870e8a 0x1fcc3ff800f001a 0x150e07584e107ea)) (q (w 0x158619d8a7f0595 0x1f943ef801f0759 0x1a761b28324875b 0x163c11482650572) (w 0x7a41658807065e 0x7642b083ad034e 0xa4016854305b2 0x61c3a280ab00ce)))) (q (q (q (w 0x240453c87c70d16 0x275459184e10f76 0x2c3d786330f7a 0x3ac3ff800f001a) (w 0xb621d6c7ef0fe6 0x24041d6834f02ee 0x2c3d786330f76 0x13843f9800f001a)) (q (w 0xe3416e417781d6 0x300400181db05b2 0x1d143f287df003e 0x2c007800d030e) (w 0x2c8c3dd890114f2 0x18cc3de89d50d36 0xe363f980eb0ffe 0xe341a781df05b1))) (q (q (w 0x1eec48081770a36 0x3400587af0c66 0x1fcc07587ff001e 0xe0406b8a6a82ef) (w 0xa41a78b55094a 0x1fcc06e87eb0056 0x35c1068120871b 0x194015802905b6)) (q (w 0x8363f980dd0fd6 0x5dc106838d05ad 0x1eec48087c70d16 0x1d143d787f30c66) (w 0x2c007800d030e 0xb2a16bc0eb0ffe 0x2b5c14883b118ca 0x31041d4848b0196)))))) (q (q (q (q (q (w 0xb5c16e84c907ae 0x1f7c00f849b1646 0x1ef44ea898f0fca 0x5dc106838d1436) (w 0x1eec48087c70d16 0x1fcc07587ff0c66 0x3c00681870f5e 0x19ac66441778016)) (q (w 0x63c48b420d80ca 0x5dc00580eb020a 0x198c30088068523 0xd9c16c808f03c6) (w 0x1d6c333834506ca 0x48408f863d05f6 0x1fcc01580290522 0x5dc10680dd0fd6))) (q (q (w 0x3c00681870e8a 0x1f9c33342918016 0xb5e14887030f8e 0xad41c6c4910c39) (w 0x1d6c33185d90753 0x137c17d863d0ff6 0xd9c0828121023e 0xa4437f8b3b05ae)) (q (w 0x61c3a28177041a 0xa4007800d0016 0x3ac06e87eb0056 0x37607587ff199a) (w 0x3ae33b83af0971 0x14cc0bbc6150705 0xed46738a50830f 0xa46250871e841b)))) (q (q (q (w 0xb5e145827f06f5 0xbac17980f70605 0xbca1d6c0dd0156 0xd1455943d7840a) (w 0x150e15082048917 0x18561b4836b011d 0xae235bc3630cd1 0x17f43344719852e)) (q (w 0x299438c82248e47 0x126c26447ab83f2 0xf041f687ff0fcf 0x2ac177858901ae) (w 0x202c1bf47f381ba 0xac014834505d2 0x1634649480b81ba 0x374014802d12bf))) (q (q (w 0x27262858a5e9317 0x1ffc24d83cb1691 0xbac06b80f703b2 0x14dc06e80ab05da) (w 0x37426e8c349407 0x6840c482ec94d7 0x3740558065022a 0x4344d589f6822b)) (q (w 0x162c1e080d70eba 0x1364210841909a2 0x12443a08771094e 0x2c2998517090a) (w 0xbc014800f001a 0xf042ba8cf694ff 0x340058647099e 0x2f443ad4bc1801e))))) (q (q (q (q (w 0x18e43fd8995076a 0x28bc4998bc109b2 0x2c0068a6b0ec6 0xd7c2754bc1801e) (w 0x1d1417684d7028e 0x1c5c0868bf101ae 0x13e427b8bc10d7e 0x1d8c0cf80d10a56)) (q (w 0x129c315850114d6 0x3400785030e82 0x29fc05580dd0016 0x29ac3b1819f01a2) (w 0x13ae007800b001a 0xad4403898b0fdd 0xd140ec838113e2 0x43406b82ed05de))) (q (q (w 0x1dcc35e8afb0d16 0x3440cf84eb0ed6 0x3740558a6b0ec6 0x13ae007800d0016) (w 0xcec53fc2af18b1 0x13ae2758cce9783 0x3122610ca6b199d 0xed45a885350a02)) (q (w 0x136426587fb0c56 0x27444c7851d003a 0x2c06b810d0d76 0x344055800f001a) (w 0x270455944cb833e 0x1af44c7871516a2 0x2aca4e0c0d10d76 0x14043458655065e)))) (q (q (q (w 0x12444f889e10f16 0x28ec3f7898b0eba 0x67c06883b51382 0x262e005800f001a) (w 0x1dc42c8858b0a85 0xbbc1a281d91316 0x30843b184cb05da 0x2ac27586450c86)) (q (w 0x34005800f01ba 0xd8c36487f68997 0x204c48b80dd068a 0x3724c5c4cb09d7) (w 0x198a4e0c66b14ea 0x14044aa88071506 0xd0c32986550b86 0x19c032866b1382))) (q (q (w 0x1fec08f80f30936 0x26ec26f81150ffe 0x204c4c587eb14d6 0x37401580290996) (w 0xa401687aa822b 0x132e06e80ab00ce 0xdf43f581931659 0xd8c3fb83311272)) (q (w 0x76417489f11026 0xb41a28719044a 0x374033802b0052 0x1f1c34587c31266) (w 0x2c00684cb0eba 0x19a4409402b801e 0x7642b589f10bb2 0x164c01582eb0a6e))))))) (q (q (q (q (q (q (w 0x37405584cb0eba 0x1ebc31b87c31266 0x3c006800b022a 0x23c2fc87f28057) (w 0x1524175836106be 0x8443cd874503b2 0x73415a8b33108a 0x2ac015875b0b2a)) (q (w 0x1ef44ea89d101ba 0x1eec50d87c30dbe 0x2c08a87af0c6e 0x243a015c00f001a) (w 0x113425e8b230d36 0x2f2c310853d0a76 0x7c1da8959146a 0x132e0e687e50fbe))) (q (q (w 0xb3c34d80d10425 0x7343f287df003e 0x2c8c52f4213875e 0x12f42608bbd089a) (w 0x263c3f287df003e 0x29843b147ab93aa 0x3400580d701ee 0x27ea3f9c0dd001e)) (q (w 0x2ac26488fd01ae 0x202c501490f81ba 0x1eac06882c90fd6 0x29444ac81c7039e) (w 0x8bc3ae82a90a6e 0x132c3f7822b03f2 0x27444c789d50d16 0xed431b87bd0f8e)))) (q (q (q (w 0x1ebc06e8029005a 0x3c006800b022a 0xd7c047480b8056 0x372047c0dd06c2) (w 0xaa41bd46158c2a 0x1f1c3f7868b045e 0xb41a28633179a 0xac08a87af0052)) (q (w 0x34005800f0662 0xf8c176808f0fee 0x27dc264880701ae 0x286c06e80ab0782) (w 0x18dc3e189330f76 0x3400581150f5e 0x201a016c49b001e 0x17642f1879b1442))) (q (q (w 0x121430f8ba90b8a 0x3c006800b0836 0x23e15a802f0052 0xb44fb8cf30039) (w 0x2cec499808f0782 0x26543ad86370f86 0x2c08a87af0056 0x23f2016c00f001a)) (q (w 0x18543ae82eb03b2 0x2c1e083e107ca 0x374055800f001a 0x176452b8bb2811f) (w 0x121426d8ba90ec6 0xa4047841b083a 0x3400582b5005e 0xd8c126408f801e))))) (q (q (q (q (w 0x23423b86690b7a 0x124c06e8067001a 0x170c2e285d90f36 0x106c242861f1752) (w 0xad4017802900d2 0x19e007800d0016 0x201c17683e30c29 0xf04264890f01ae)) (q (w 0x23c3ff849b00ce 0x374055802d1026 0x1f1c34587bb1436 0x1d6c31b87c31676) (w 0x4543d7802b132a 0xae007800d0016 0xae015880b0ff5 0xb61d5853b0abd))) (q (q (w 0x331a033c5ed0cbd 0xbca034c2050546 0x3f41eb408f81fa 0x374055800d0112) (w 0xeb45888204822b 0x8162b280ab001a 0x1d8c0688a0705a5 0x2ac0e6820505f2)) (q (w 0x2c3ad802b01ba 0x1d8a055c00f001a 0x18dc40782f91982 0x1bd44ea899d0f7a) (w 0x1d0401580dd0156 0x4540a6800f001a 0x19600580650aca 0xd8c055c5171025)))) (q (q (q (w 0x343a080dd00ca 0x1a32032c00b001e 0x14dc42286ed093a 0x1d6c3a080650fee) (w 0x196007800d0016 0x132c08ac44b0425 0x263c4ea86df12ee 0x33c43de87c313a2)) (q (w 0x1d6c0e685370c5e 0x536007800d0016 0x28ec3b884d909a1 0x3440a886bb0fe6) (w 0x203c17c8763033e 0x2c3ad802b029a 0x129c06e800f001a 0xf2c5c9406580ca))) (q (q (w 0x11142ce8428829b 0xebc35587210ab6 0x36c0f08baf11da 0x132447e856901be) (w 0x1f143f287df003e 0x286c4b587bd13a2 0x18bc3e189330f76 0x34005875b0a6e)) (q (w 0x1943ff849b001e 0xac40e5821081bf 0x25644ea8114840b 0x33c40e687bd12ee) (w 0x37417c87af0c5e 0x2c3ad85370056 0x54208ac00f001a 0x203c17c876301a2)))))) (q (q (q (q (q (w 0x1b6c36f87c30c6e 0x374007800d0016 0x147427542138056 0xac06e82f90ec6) (w 0x1ffc007800d0016 0x165420e43ab80ca 0xa428980df0782 0x1dc42728565005e)) (q (w 0x274408a8763029a 0x1f0c51782130f7a 0x1ffc1d587af0c5e 0x2c006875b00ca) (w 0xfc426b4065801e 0x12c0cc811281bf 0x12c500411594be 0xedc1da89130d22))) (q (q (w 0x6663f2801f029b 0x71c0cc87ab0ab5 0x1a5459189d10a6e 0x1f144e789d501a2) (w 0x1d8c104862f0f7a 0x19417b87af05ea 0x3c00680dd0056 0x275406882cf0016)) (q (w 0x1ebc3b1862f0f7a 0x2c03282f705ea 0xac06e800f001a 0x12f43d58b5e80cb) (w 0x71c0a6898f13a2 0x7c4ea82cf1646 0x33d20a6c0d10fca 0x2c06e802b05ee)))) (q (q (q (w 0x5320ccc00f001a 0x6643de87c5139e 0x136420e414d8fde 0x162c017802907ca) (w 0x17640ec8c328427 0x2ccc30e82110f36 0x3c006800b056a 0x12140e68065100e)) (q (w 0x1b6c01780290842 0x1bcc494899f0f42 0xed43b8858b059e 0xc0c007800b001a) (w 0x201c01581070412 0x3440a681cd00ca 0x194429e8ae48053 0x67c08680db121a))) (q (q (w 0x142c52f80290c7a 0x84c3ff8a550a02 0x1dc416786f31252 0x2c1db83b5075e) (w 0x1f7c007800d003e 0xc0c03288070fca 0x1aec01581070412 0x3440a681cd133e)) (q (w 0x84c4948cee803f 0x126c167801d0de6 0x734007800d0016 0xed44cd8cec8053) (w 0xa400f84bc805f 0xac08382090606 0x19440380d1029a 0x3440a681cd132e))))) (q (q (q (q (w 0x1d6c1588684803f 0x275438987bd0332 0x2c00f833b0d2a 0x7e068800f001a) (w 0xad456e8b1506f5 0x2ccc58b879a8053 0xd8c4e88065100e 0x1ef44ea8a630e8a)) (q (w 0x73417c87af0c6e 0x7c3f582f50eb6 0x3c00680dd0056 0x1d0405580db8016) (w 0x2ae005800f001a 0x312c3ff80db1999 0x263c4e884cb0ee2 0x1d6c31b87bd13aa))) (q (q (w 0xac17c87af05ea 0x1fac007800b001a 0x19440380dd003e 0x344017400b8156) (w 0x432007c49b001b 0xa0c2b5401f81c2 0x11cc264402b83c2 0xf4421486aa80cb)) (q (w 0xebc48140ab92d6 0x1f443ae40db876e 0x162206ec5d90bc6 0x32520a6c5490bee) (w 0x2c06e419988da 0x84e133824c81bb 0xae2133c1690295 0x9a4683428384de)))) (q (q (q (w 0xeb64bd86748757 0x13fa1ebccd71589 0x1a4402544458c52 0x342c34a81131826) (w 0x1f8c225c0d1033e 0x1a32265c8150122 0x163c43284eb8a6e 0x167631987bb0936)) (q (w 0x23ea30ac00b1239 0x2c03846858016 0x1eae005891e80e3 0x1023e8c00b0fa1) (w 0x2c41240418016 0xfe005803e8fbf 0xf2043c00b010d 0x2c041403d8016))) (q (q (w 0x21600580848107 0x2f5a3f2c00b1069 0x2c60547eb8016 0x1fce00589e28fdf) (w 0x32423fbc00b1635 0x23a41de400b8016 0x8a40ec856b0bb2 0x157c2e181c107ee)) (q (w 0x1f0c4e889330ab6 0x18c29b862f0f7a 0xf0420d83a7013e 0x16023fdc09b0142) (w 0x27444d185490bee 0x1fec43286370f7a 0x295c16c47fb8782 0x160c4f781d910a2)))))))) (q (q (q (q (q (q (q (w 0x24044d185490bee 0x18dc3de87bb13a2 0x170c2dd89a28fff 0xa4c2ec89570366) (w 0x8a42b481c103aa 0x1f0c0ec89d11266 0x14dc31788fd0f7a 0x1843fd87ff10ca)) (q (w 0x21723fdc09f0136 0x132c42484db0b3a 0x27544c7820907ea 0x18dc3e289cf0f7a) (w 0x1ffe28988608b3b 0xa04403c2b31229 0x1964197837d0706 0x202e40a80910fc6))) (q (q (w 0x1a2c407cac706f9 0x3a40cf86370f8e 0x8a431f82249027 0x20d604f809b104b) (w 0x15ac57d87a31549 0x23a62e185370bb2 0x18402f83630685 0x21644748a4491f7)) (q (w 0x7642c688650b22 0xbbc0c7810091d3 0x1d8a481c62905d6 0x212400980150022) (w 0x9c0128562921f 0x4400a87b0923b 0x160a48fc8510026 0x12b43d8497783ee)))) (q (q (q (w 0x25e430c498b895e 0x31f24bcc2b50c62 0xb143d849958502 0x1a043ce47b18586) (w 0x266e12585be8f3b 0x150e177854305d9 0x190a4cfc5c50b3d 0x13dc43049bb85ee)) (q (w 0x49c05881049383 0x2c8410149e38252 0x18c2eb865893f7 0x1842a480e9065e) (w 0xbec5f488489403 0xd141978ce1109a 0x18c2eb85ab0cca 0x1954322865100c2))) (q (q (w 0x32b42ad45ab860e 0x280e24883b50c2e 0xf045878a1913ed 0x21642c88419109a) (w 0x28404d83bd1406 0x1524432854f0a6a 0x1ce403080630bae 0x19442e185ab10e2)) (q (w 0x13f22d5c641060e 0x189452744fd8292 0x154405b872e8e73 0xe7c430843f09f2) (w 0x133c26885170e72 0x204031851d10ba 0x1ce6312807f00fa 0x21c2503c3990779))))) (q (q (q (q (w 0xc1c39c8a198cd6 0x178c50c45ab8b56 0x135a51ac5351406 0x75441a820701f6) (w 0x1842a8854f0e5e 0x20d62d5862500fe 0x175c2e28a350ca1 0x18c432883510d2)) (q (w 0xb4241ac30700c2 0x20d42a48a0107ee 0xfe45e883c1109a 0x12f424d885d0922) (w 0x1df44b6899d01a2 0x16ac1da877f0dee 0x2a4c2eb8a86906b 0xfe41e588650a92))) (q (q (w 0x212426e885d0922 0x25b403083b5106a 0x18c18385ab0efa 0x36c4de8654906b) (w 0x1cbc57680a30c72 0x1a1c2a485510a9e 0x2954068850b097a 0x137c42e88490936)) (q (w 0x1bdc41a885909b2 0x1f8c3be877f133a 0x16ac18388150122 0x21345be8b0e906b) (w 0xc1c57685910c72 0x29424dec8650b56 0x1942500c5350b86 0x21645008307154e)))) (q (q (q (w 0x217441a854f137a 0x21a41fb8ad8937b 0x18f431c822e9403 0x170c0e6884d0ca2) (w 0x754544855b0abe 0x28042a48551137a 0x27c04d8061106a 0x16ae2d583070a6a)) (q (w 0x24b241ac5131381 0x3c406f49bd8c4a 0x2baa4e0c62509b6 0xe9c050809b073e) (w 0x28d60a4832a9403 0x24ee317893b0abd 0xbb251dc1d90451 0xb32527c2f3043a))) (q (q (w 0xf5c06d84b702c2 0x15442a7872f0146 0x1f8c2ad895707ee 0x274429a88150122) (w 0x18bc3de89d5131e 0x29ae2d5886d10ba 0x19dc39f85030155 0x34c065805d14be)) (q (w 0x166c56b84bd089a 0xfdc2ac8261038e 0x14d440a80910fc6 0x1ef44c787c50936) (w 0x21b431787c31266 0x16ac43689a70b56 0x3a42e18659065e 0xfca055c85d14d6)))))) (q (q (q (q (q (w 0x27c4438444d873e 0x81c2ec82e90cd2 0x1fc0ec81b90ad6 0x13e2535c5650a6a) (w 0x2ac20c4a83816e 0x18c50380a10136 0x2ae0408565089a 0xecc0af828d1a01)) (q (w 0x12f42b4856f0992 0xed41e5826115ae 0x2ac42c895914a2 0x28bc4998a1b12d6) (w 0x1f0c3dd89d1131e 0x217424d862f0f7a 0x14d440a80910fc6 0x2132055c5ab10da))) (q (q (w 0x7040d38229183e 0x27c04d80910fc6 0x7642d5886d102a 0x268c2a8872e889b) (w 0xebc53380ed0146 0x1a9c35a844d1276 0x136c23a828d1092 0xfc420385690ade)) (q (w 0x134426b83c1073e 0x24404080d70302 0x15943128535102a 0x263c4e880ab0986) (w 0x18bc3e189330f7a 0x244a076c5ab10da 0x183c2e88bc70336 0x136c42480910fc6)))) (q (q (q (w 0xd14308837a8337 0x66c39c88710cd2 0xcbc40a809111da 0x176407485c30cb2) (w 0x18441bf444d88ea 0x3a42e18659065e 0xa34226818302f2 0xcbc0c1844e82f3)) (q (w 0x42a1bfc0e90cb2 0x2402580c7033e 0xdfc35381e703c2 0x1cac26d86971092) (w 0x11cc1ea84cf0e62 0x1f8c0bc85690782 0x130c31288150122 0x273c3e189330156))) (q (q (w 0x1f1c34587c50ede 0xedc1fa80ed0c5e 0x2ac42e1893b075e 0x2629a85ab10da) (w 0xf54267819b0e51 0x15bc2b583c108e6 0x2ac41db83af0012 0x130c31285351276)) (q (w 0x1dbc3e189330156 0x16ac436862f0f8a 0x140c294400987ea 0x23b41c885f30972) (w 0x1ca43af837f07aa 0x15bc1e084cf0336 0x14d440a809102f2 0x263c05584c30c4a))))) (q (q (q (q (w 0x1dbc3e189330f7a 0x18bc3e3868b0f8a 0x170c1fa85ab10da 0x173c23a80090ab2) (w 0x21440f58c1c818f 0x153c1bf872f01f6 0x136c1fb88490aa2 0x11cc0d384d7099e)) (q (w 0x31c2b4856b0782 0x2443f185c304c2 0x2ac3128535102a 0x1f0c49987bd131e) (w 0x21b431787c70d16 0x1cba063c0090b56 0x19cc2a8854f0146 0x69c267872907ee))) (q (q (w 0x15ac1e0847307aa 0x14d440a87e30ad2 0x42e05584c30c4a 0xdfc43085af09ed) (w 0x15bc14686a70a32 0x19cc33b872907aa 0x15442a7872f0146 0x1f43f1808107ee)) (q (w 0x14d440a809100fe 0x2ac26180e90c4a 0x42c23a87c70d16 0x5e63e1893307ea) (w 0x28c430851911e1 0x21441b6872f137a 0x89443482e30aa2 0x15bc33485950bb6)))) (q (q (q (w 0x28041e0887114d6 0x108420c873909a2 0x1fc03e87e30102 0x28404f809b0122) (w 0x281c07486250a6a 0x2ac2d5856500c6 0x66e23a85d9075e 0x135c07d82dd10a1)) (q (w 0x69c397856f0782 0xfdc0bc85510a9e 0x156c1d7810b0336 0xfd400481c1018e) (w 0x274405586250a6a 0x24043e189330f7a 0x16ac436862f0f76 0x2704397400981da))) (q (q (w 0xfdc27385510a9e 0x2ac2b285ab0102 0x3b61cf83f0818f 0x256407680c7099d) (w 0x1ef44e8800910b2 0x189429a80810c5e 0x2ac2d5886d0aca 0x2ae2e28ab08013)) (q (w 0x21a42d5886d0a6a 0x24432854907ee 0xf945708858818f 0x2184289885d099e) (w 0x189403f807d09ee 0x21a407485ab10da 0x21942a4854b087e 0x31c03180810012))))))) (q (q (q (q (q (q (w 0x31e068871a8013 0xdea085c2b50705 0x12c08941799626 0x79e21d84f68337) (w 0xdfe23684750c2d 0x2f45ac82c30e5d 0x1136257892c87ef 0x16e2227c4ad0c55)) (q (w 0x126c4d245ab8b86 0x1ad615788068d2f 0x4a409380b101a9 0x2c604e809b00be) (w 0x7e442680450429 0xa34476471b83b2 0x1ce600487ac8e63 0x1d7e2c682070449))) (q (q (w 0x132a403c51d10b9 0x1af43a5892d8412 0x2a0c07f49bd8de2 0xed41fc83c109ae) (w 0x1f44c989bd0922 0x26f62538107060e 0x2f1c299833d1061 0xe0412e82af11da)) (q (w 0x26f438a876b06fa 0x1484291851710c2 0x1f43f18081033e 0xd4c40a809100fe) (w 0x2c24dec80710a2 0x26f442482fb09ba 0x9845e340b1900e 0xe440168a510972)))) (q (q (q (w 0xed404887e30a76 0x26f44c283d8937b 0x11c34786910e4e 0x12441da840107f2) (w 0x28bc3de898f13a2 0x261631885210f86 0x178c432858f13d1 0x216432f80090bb2)) (q (w 0x25fc10484c3130a 0x21b440386310f76 0x2894428498586a6 0x254c0d38ab0937b) (w 0xb6c4df80d903de 0x25c44de85e30c22 0xe0415786a711da 0x14844c2819f0a46))) (q (q (w 0x1f1c4bf89010d16 0x2c443686310f76 0xd4c40a80910fc6 0x26f2058c20910a2) (w 0xfc206cc86d1302 0x52412649858736 0x26f603f80610e5e 0x26f400b824b0295)) (q (w 0x26f627c807d00be 0x1cbe25784ad0e5d 0x1f3c56e49c18c56 0x269a500c5dd0f9f) (w 0x3a40e68cf106f2 0xde643680b1109a 0x289632a832f19c1 0x160c3d0858b1559))))) (q (q (q (q (w 0x19342ae89fb13a2 0xad4004807f0b86 0xc5c4e04a67909a 0x299c2dd86590496) (w 0x2e5c0e68855144a 0x196c03e83710012 0x2c4426835300fe 0x177443480e910a2)) (q (w 0x145c43085d906f2 0x219403e807f0102 0xfdc31543178bc6 0x129c27b84f90876) (w 0x14e428e886910ba 0x20428b8861062e 0x3a403f807d0012 0x19642e187ce862f))) (q (q (w 0x21441a9837b065e 0x213415a831701d2 0x2c2442e43798162 0x1874248851d10b2) (w 0xad41bc87171676 0xde618b80b1109a 0x14dc0f187850ad5 0x174452f43f786a6)) (q (w 0x21941bc80d88f0b 0x2c4426831707ee 0x129c3d640b190a2 0x129c28b886081b3) (w 0x1fc03e8081062f 0x1ce45f8885486f3 0x197c3ed868b06f2 0x2c416a84c3163a)))) (q (q (q (w 0xde6403898310da 0x217239cc1d7037d 0x1f4040851d062e 0xaf4004862b00fe) (w 0xde41a688550162 0xde63488048862f 0x81410883570389 0x17a42f582b51766)) (q (w 0x163c42481d9109a 0xf944f484db0b12 0x2440a80910fc6 0x1f0c36f87bd131e) (w 0x176431787c70d16 0x58448941c5862e 0xdf41d98ca082c3 0x19741e088ed0702))) (q (q (w 0x1c6c29985890a46 0x1f8c2f485eb0922 0x176400488150122 0x8160cf80b1062e) (w 0x1dbc3e18a2f0dbe 0x18bc3e3868b0f8a 0x147442e81c510b2 0x17ac18b435790da)) (q (w 0x19dc29186a68e37 0x24ec016853d1386 0xbd442681cd0196 0x2443f180c3023e) (w 0x2c440a809d0136 0x1eec4bf87bd13a2 0x300a016c3b50c5e 0x270c4ac852304c2)))))) (q (q (q (q (q (w 0x130425e850b0c42 0x2443f1802d041a 0x1ef44c789d1102a 0xed431787bb12fe) (w 0x212407b871b0cba 0xc5c0e2885906ae 0x147442e886d0162 0xf941028858805b)) (q (w 0x129c15584cf1092 0x1f4040851710c2 0x1f0c51786df00fe 0x1f1c34587c50ede) (w 0x21b401680b10c5e 0x2192016c51d10ba 0xc5c01681c58bc6 0x81656881c4805b))) (q (q (w 0x67c39e86c3090d 0xb54016851d163a 0x12445e842ab8162 0x216402283b50556) (w 0xc5c2ec800917aa 0xb428e8b1d10ba 0xc5c0e280b105aa 0x107c1ca83bc838b)) (q (w 0x8140e2884c8557 0xb60588317005a 0xb72058cb5f0971 0x14e405541c5935e) (w 0x2ac58b88688157 0x1902102c02d10e2 0x1c7c3aa43178cd6 0xf0443484c90a72)))) (q (q (q (w 0x160c2c2849b0bee 0x21c4584858b10ba 0x7ba1abc009005a 0x1a9c60e89710396) (w 0x1f8c24d80650a3e 0x72e0d388150122 0x21a410585c50c31 0x163c2ec85f7109a)) (q (w 0x21741f285850b12 0x263c59d8a1b0396 0x18dc3de87c30f76 0xd141ab886d040a) (w 0x7642b284a505b6 0x72e004802d10e2 0x2172102c3a70841 0x82e1e083e50992))) (q (q (w 0x21a44d18b0d0759 0x2aa21abc5890bee 0x1f0c2e280ab1676 0x17dc31b884d10d2) (w 0x1624436858f0bb2 0x21741f28b090b0a 0x21c400481d901c2 0x126427b4395805a)) (q (w 0xf7c1058861087e 0x160c2c285130bee 0x21b4584858b10ba 0x1c0c37587c70c66) (w 0x18c1ca81cb0e02 0x3a403f807d0102 0x24016887103b2 0xe5664287a28397))))) (q (q (q (q (w 0x17dc43485c50c32 0x21342c182b50bb2 0xb44388ad10b16 0x1264315471b8012) (w 0x241ef89730416 0x28404d83568417 0xd5e004802d10e2 0x35c179834514dd)) (q (w 0xd5c1ef820b12e6 0x1f1c4e88a1b0d16 0x21b431987bd0f76 0x214401688710e36) (w 0x7b20e5c1d90396 0x2914438420b9242 0x16cc3384357805a 0x14e42e286170f46))) (q (q (w 0x17dc43486718922 0x21c40e588590bb2 0xd5e1ab871b805a 0xd143cc816106f9) (w 0x14cc1bf86690bea 0x2443f1819f0566 0x187c438859b0aca 0x17d63ce85f482c3)) (q (w 0x1d5629e81a70ab9 0xf041ab897510d9 0x764004871b0b12 0x72e0e588590922) (w 0x204c1d981610bad 0x18c0fc85890782 0x1a2c517800900c2 0x277c42685330f8e)))) (q (q (q (w 0x19a41a2861f055e 0x1f0c59d86170bb2 0x1f143b7802d10e2 0x586248819f0c6e) (w 0xd140b082d910a1 0x72c30b85d90cd2 0x1f0c59d802d10e2 0x124431b87bb1202)) (q (w 0x19a41a2880e82c3 0x170c2e288690bee 0x18dc3e3868b02c2 0xb443880e9033e) (w 0x19445a985d682c3 0x21c403080630cd6 0x58443680e9005a 0x72e4bd8b3282c3))) (q (q (w 0x1a1c155c2ab0841 0x18c584858b10ba 0x8121abc0a10136 0x1ef44e8855b1346) (w 0x21342c786330b8a 0x14e41ab886d0396 0x2164050809b10d2 0x10820e5c0d102c2)) (q (w 0x27a41ef84e5077a 0x28404d80630b02 0x1b9c42642058012 0x41c31682050b1e) (w 0x17dc068816110b2 0x58601688710396 0x17dc0b08a4510d9 0x58601688710396))))))))) (q (q (q (q (q (q (q (q (w 0xfcc1ce839b1069 0x1fc03e808110ba 0x26142d58a508397 0x14dc004808110b2) (w 0x6540cd420590ca 0x73c6098c1d0d22 0x2443f18b0f12ae 0x1f144e7898f102a)) (q (w 0x1ef44ea80d11a16 0x6560b088650c5e 0x16e421e84a71379 0xf740ca85c30b76) (w 0x21a40e5820507ea 0x15a414685e50bb6 0x20403183c10ade 0x24cc07485370012))) (q (q (w 0x584432862f0f86 0x106c49685948337 0x171443485b91486 0x24050809b0b86) (w 0x1ef44ea898f0c5a 0x58431787c5139e 0x2c3c26541cb87ea 0x273c4c783f50396)) (q (w 0x1ef44ea819b0f8a 0x66e0b088650c5e 0x2d442e785d11531 0x66c42c8a51076a) (w 0x2443f180d11a16 0x27544c78537102a 0x584432862f0f7a 0x3a456389388337)))) (q (q (q (w 0x122413f81948397 0x14dc52886170c32 0x1f0c4998a8d1676 0x6560b088650c5e) (w 0x17640ca85c30395 0x23a411241958336 0x66e04f809b0c86 0x106c5a483cb10b1)) (q (w 0x126442e83f301c2 0x6dc320862b1512 0x764103821d0036 0x28404d807f0102) (w 0x58443285370012 0x29ca0e5c851074e 0x27c04d82290b22 0x81417b81ca840b))) (q (q (w 0x156c42681c10336 0xb44388b0f12ae 0x170c0b088650a6e 0x654436866b0ca2) (w 0x586016887101d2 0xb4438866b14b5 0x6560b089290f86 0x3a432a832f1995)) (q (w 0x5843bf868b033e 0x5860ca802d10e2 0x65c0cac35106f9 0x11c0658b568337) (w 0x2f2c106853d0a76 0x58440a87e314a2 0x7c417541cb876a 0x142467d8a5e840b))))) (q (q (q (q (w 0x342c34a82cf180a 0x2c8c40a80910fc6 0x71c29d8904841b 0x12dc2b1855b039e) (w 0x205404887e30a12 0x2744058428d8196 0xcec67140b1931e 0xebc06d89a71562)) (q (w 0x32c14680b1076e 0x274440a80910fc6 0x135a1cec20d06af 0x29c402343b3894e) (w 0x21b42ce87fa8997 0x21622b1c02d10e2 0x1a440238563140a 0xd5c2e785d11226))) (q (q (w 0x58404887e3041a 0x1f0c517898f0f76 0x2c8c16a82ff0412 0x21b431787bd13aa) (w 0x72c634804686af 0x1f8c1da84910802 0x263c4e881610122 0x72e3e18a2f0f7a)) (q (w 0x28404d80630555 0xaae1e785688143 0x32ac0f485e50cee 0x32c09080d705ba) (w 0x83402e8a5f0186 0x2443f185cf0ba2 0x212440a809d0136 0x1f0c499898f02c2)))) (q (q (q (w 0x275459187bb1202 0x14dc436862f0f7a 0x8364ed841883d3 0x163c43281e90739) (w 0xd5c0e588590142 0x1eec17f82091646 0x18bc3de89d5131e 0x330a050c2d510da)) (q (w 0x219429b802b03ba 0x147c06586690bee 0x217424d8ae90992 0x76417980d701ee) (w 0xad4599821110d2 0xaf41b1884d039a 0x1f8c050885105ea 0x58442488150122))) (q (q (w 0x1b7c3de89d513a2 0x1eec50d87c31266 0x21b401688710c5e 0xbd4422884c8057) (w 0x2902050c1611092 0xcd453b86591062 0xad40ef832f0666 0x205404887e30f96)) (q (w 0x1f1c34587c31676 0x72c42c41e990a2 0x67406181210ac6 0x21341988761059a) (w 0xb6416d80d703d2 0x21540508851068e 0x212404e809b0056 0x1ef44ea80e902c2)))))) (q (q (q (q (q (w 0x1f1c34587bb1202 0x298a015c86d0c5e 0x76411280a18382 0x27c04d834705b2) (w 0x1eec48087bd13aa 0x72e436802b0c5e 0xb6c06b892f023d 0x584424809d03d3)) (q (w 0x1eec48087bd13aa 0x8940e0886d0c5e 0xd5e04d809f0056 0xa4c4d382c31695) (w 0x7041ab834503aa 0x27c04d8061044a 0x72c42a802b10da 0x20c43e486588397))) (q (q (w 0xb34197833d06e6 0x35c08f80c30d2a 0x26c04887e305ba 0x5844248815013a) (w 0x2cec3de89d501d2 0x18bc3dd89010f86 0x72c0ec886d0056 0x76416c8351069e)) (q (w 0x18bc3dd89010396 0x7340f441cb90da 0x584424809d0136 0x1eec48087bd13aa) (w 0x2134436802b0c5e 0x133408241e98396 0x4a42fb8589157a 0xcbc0618865023e)))) (q (q (q (w 0xb3c43481d903c6 0x7345998211134e 0x2404e809b00fa 0x27544e881611092) (w 0x18bc3e186df0f7a 0xad443682d50056 0x21541a281cb109a 0xb443881e9068e)) (q (w 0xaf457182cc8397 0x7a405a862a83d3 0x1ef44ea80090186 0x21b40e588510c5e) (w 0xabc3e4880a83d3 0x1424285852d0a56 0x1f8c34a8ac51846 0x263c07488150122))) (q (q (w 0x1f0c59d87bd13aa 0x69403287c70d16 0x20428988610e5e 0x126428f807d00fe) (w 0x18bc3dd8a1b01ae 0x47c07b885d10da 0x274015809b03d2 0x58442481cb10a2)) (q (w 0x2ddc1eb855c86a3 0x2443f1828d0162 0x1ef44c789d1102a 0x1eec50d84c900ca) (w 0x217406b886d0c5e 0x72c428811f01ee 0x2124015809d0136 0x3aa146c0d302c2))))) (q (q (q (q (w 0x1744405805d0a5a 0x32c14685c30b9e 0x69428f835101a6 0x1f8c24c872f00ca) (w 0x263c07488150122 0x21843e3868b0f7a 0x214407b885d0a26 0x286c08f80d70396)) (q (w 0x7a4436862f0f76 0x2124015809d0136 0x1f403f808102c2 0x2d6c21d84448123) (w 0x2184048862b12e6 0x3dc4d1885d0a26 0x2040f4811f0252 0x27404d807f00fa))) (q (q (w 0x27440b088490012 0xac436862f0f7a 0x2862015c1cb10a2 0x1954040c02b005a) (w 0x18402f82bd0686 0x8ba048c02b060e 0x26c03f82fb0ebe 0xac0b08849013e)) (q (w 0x219447085d680ff 0x75403f884d0e92 0x18c1a182c30626 0x170c048806100be) (w 0x19ac32a832f0ca2 0xac183802d10e2 0x170c040865080bf 0xbaa030c02b060e)))) (q (q (q (w 0x23a405d810511f6 0x1914321811f09ba 0x27404d807d05f6 0x18ac32a81611092) (w 0xc1c328805f0012 0x18e01688710056 0x32a438a87a30051 0x184031884d039a)) (q (w 0x21c41838655065e 0x18ac05a802b005a 0xac335805f0012 0xbaa004c02d10e2) (w 0x1d42014c2bd06c6 0x4c3f5402b8d86 0x17e00487be805b 0x4400a80130fa1))) (q (q (w 0x18e51b80618012 0x4c00880150eb9 0x152464c407d8012 0x20605b8c9a80ff) (w 0xeaa048c1af0425 0x11f44c2409b8376 0x27e14d8b44813b 0x266a05ac2bd194d)) (q (w 0x153441440bb8aa2 0x3ae04c819881d3 0x267a0b0c53f1555 0x20145da41998a72) (w 0x632d80008377 0x36a0e5c0391985 0x23430340db804a 0xb0440141e98c0a))))))) (q (q (q (q (q (q (w 0xa362e68ab88427 0xb2183c5c51961 0xc4e151802d8012 0x2f0a1a8c04d0459) (w 0x63c4a34357839a 0xeae14b822c873b 0x107420f84590779 0x11164928926879f)) (q (w 0x67c4938a8f0219 0x18222b1c0e101a2 0x17fc332459d854a 0x17362fe86628b57) (w 0x17022d5c3690b55 0x7d417546058462 0x1a1e6138b188c0f 0x2b5c373c3af165d))) (q (q (w 0x11dc22884928e37 0x127c0e3890688a3 0x1cbe29b855a88ef 0x1d2600480110015) (w 0x52a3afcb4d1175 0x5ac0a54799816e 0xdb23cec4ff09ee 0x73444447bf831e)) (q (w 0x1f3e22a843e8f93 0x1f8e1da83cb0211 0xfda3f5c0b10e69 0x136404e45ed8bda) (w 0x200e0cb8c588ff7 0x88e0048223009d 0x4ca403c23104f1 0x1392099c4ed02fa)))) (q (q (q (w 0x33fc35144e5809a 0x25ac59744ed94be 0x203e54f862e9017 0x23b2409c18d09f1) (w 0x62c3cc48158a46 0x20a630186688f33 0x2592418c0fb05e5 0x4bc34f48358b1e)) (q (w 0x32648986730192 0x93a097c58d0b05 0x10f221bc01b086e 0x93221ec47d0736) (w 0x19ce2a8824d853a 0x16f234fc347165d 0x1d12339c5b90ce6 0x240098011002a))) (q (q (w 0x213662884c89093 0x161440b82a30405 0xdcc16542038c4e 0x1b8c37b82d90422) (w 0x157c3ba877f1202 0xdce0f18537039a 0x13dc428c16b0f31 0x215625384ff0766)) (q (w 0xe742c1485988fe 0xe7600482ef0b0a 0x21760048015187d 0x1c43d5843309f5) (w 0x241a0833f062a 0x1eac21784f690cb 0x21a600484ad00e2 0x133c26b84db01fd))))) (q (q (q (q (w 0x2434285ba90db 0x105c26f804e90e3 0x2386004858b0836 0x30f2474c4ab01fd) (w 0x2eaa47dc009002a 0x4b4353490585ea 0x1042c3412d80ba 0xb400880150026)) (q (w 0xf8c2c349078012 0x255c13182ca9243 0x12844784925839e 0x2430a449f893e) (w 0x1a1600486848c2b 0x251a038c00900e1 0x24028492d8012 0x13e004804e80a3))) (q (q (w 0x1eaa497c009129d 0x2400a47ab8012 0x460048010802b 0x1f92009c0090025) (w 0x243f747e58012 0x1fce00487f28fdf 0x2a3fbc0090fed 0xc8412640098012)) (q (w 0x38e0718caa8017 0x251e1a0833f00e1 0xd343188be10615 0x25963018664929f) (w 0x194a4b9c58f07dd 0x91c009426b84d6 0x160c5ce8584848f 0x25ee29b89b492eb)))) (q (q (q (w 0x31624c1c2b51765 0x9a4128499b94ee 0xcc44f688ae84a3 0xcfc5b3499f865e) (w 0xbe417b804e9347 0x12b4257875c934f 0x17043db809e935f 0x10cc03849b58c4a)) (q (w 0x26f627c84f70282 0xd724e0c1f905dd 0x6c4114435d8936 0x12a426b49db836e) (w 0x18043018748940b 0x11e623c83ee9433 0x28962a6854b0079 0x8b4115826d0571))) (q (q (w 0x1a8c347804a946f 0x8043f784d69483 0x44009801c8403 0x4402047ef802a) (w 0x316252dc3eb07da 0x12ac0414a67819e 0x291c2bf8a0509ae 0x135a2bfc0fd06d6)) (q (w 0x85a502c0fb0956 0x1e9a158ca810562 0x23a535c011002a 0x3f450c408f86d6) (w 0x29be1f580409433 0xdac539c0f305e1 0x248630089209507 0x3e61b580f905e5)))))) (q (q (q (q (q (w 0x2a0a490c58f1241 0xf7c4714a8385ea 0x2ff44574a898b1e 0x2a4e15f8082951f) (w 0x2a6659985c5195d 0x28962c48a250765 0xe0254fca430835 0x67c1fd48039006)) (q (w 0x11dc25c43fb833a 0x11de4ac8c290982 0xed44e8898f0b96 0x1a1e29f8686954b) (w 0x79a535c01314d5 0x23fc54641e7895a 0xfe44b686d0954f 0x32921fcc3cb0936))) (q (q (w 0x2aae2e28aa98a72 0x2ab60c580b70209 0x1d7255cc8f105b1 0x3742f185dd00fe) (w 0x2b161a0807081bb 0x2b1e27d83150cb1 0x1942568c675118d 0x15343154ad98cda)) (q (w 0x2b9628e88c895c7 0x2364575c51d1189 0x2c2661b88da95db 0x13ea586c1cd1125) (w 0x100c2674b118296 0x126c4554403881a 0x22bc536887e9627 0x2c6e29f856a962b)))) (q (q (q (w 0x494093816d01a9 0x2a3e547889082db 0x2c762c481b70c55 0x232c46c8aa11181) (w 0x2d165cb88b29543 0xdba0b3c1670295 0x4a1b7c08b011a 0x13ea5a5c36b06d2)) (q (w 0x5c5884b57831a 0xef45218b5700da 0xa742dd4b118036 0x178c5754b59854a) (w 0x290c5634b5b8cbe 0x4a588cb11158f 0x6fa5afc36506ce 0x1144e94b67848a))) (q (q (w 0x12b4257808493a7 0x4040b3812896ef 0x2cc0b34b93816e 0x59e0b487988167) (w 0x290c5888b7709ed 0x443ee83bc973b 0x12bc04347dd802a 0x2ece27b8baf895a)) (q (w 0x2d5c5d987dd09f5 0x1f765888b9d1486 0x1122588c31f0c55 0x2b1c3ee4b9d8b1a) (w 0x22c41d688b28fbb 0x2ed605b8100958f 0x2f561738397010d 0x1fa25ebc08d06d9))))) (q (q (q (q (w 0xc344594a0b9416 0x3016305806097c3 0x135c26784dd0101 0x13f625784fc9817) (w 0x30762268bd509ed 0x19ca57ecafd00cd 0x13e2339c2a51072 0x20e60c68083095e)) (q (w 0x307e0b5818d0295 0x1f0c3178ad71191 0x30863be8929133a 0x12b4612cc1f09fd) (w 0x1f745218a3d0032 0xafc1608086984f 0x30d63cc84fe9867 0x15445b74c3789aa))) (q (q (w 0x26925b7c2410026 0x14fc6454c3d9626 0x232446b849b15ae 0x2e5c45a4c3f91b6) (w 0x6421d8c249883 0xec1124c25895a 0x1f7651e87dc988b 0x1f7a0e9c2c303a5)) (q (w 0x312e31582c50586 0x16fa628c51d118d 0x2c4427f4c658486 0x1a5c33a88da9623) (w 0x21a634cc2115a2 0x12b45884a0f941e 0x309c3ee8399072e 0x178c2ee88d48fbb)))) (q (q (q (w 0x309e008814a9623 0x44004802d05e5 0x31f64d986588013 0x247a642ca3d077a) (w 0x9042df4c9187ee 0x91c2dd4c938aa2 0xd4c44c42478aa2 0x325e3838308992b)) (q (w 0x2ed2173c47f05cd 0x7d417582f305ea 0x2a4a004c00903eb 0x5140414a938582) (w 0x17fc11e85ba976b 0x32660e881be847b 0x326e2dc829f0b7d 0x328603080e90fa1))) (q (q (w 0x57e518815f1349 0x2dda653c0d11461 0xbca416c629105a 0x1c2655c62903f6) (w 0x16d412084fb0276 0x42e085888c9963 0x330e18487050e65 0xb9e33482e709f5)) (q (w 0xbcc0168cab007d 0x5a45a74cab8c52 0x331e28e88aa998b 0x13ea664c165169d) (w 0x2b9446f4ccb8316 0x333e1a688ae999b 0x1ea25c8cb911169 0x2dc01e47a992da)))))))) (q (q (q (q (q (q (w 0x335e00088b099a3 0x13e2655c4af1955 0xd344544ce38f32 0x195e32b874699cf) (w 0x2ce2676c1e31255 0x18a427b4cef8bc6 0x33d624d894499e7 0x224267bc3471141)) (q (w 0x178c1fb4cfb908a 0x223418388c69a07 0x332c08043078a3a 0x34262ee8a989a0f) (w 0x335e5cb8cd71112 0x222445783731131 0x16e464d860c9a1b 0x2d9e5b380129a1f))) (q (q (w 0x2292689c31b05cd 0x17b444e4d1586a6 0x17b6462888d118e 0xcb2173c14705cd) (w 0x15ec3344d178496 0x18a43128d13037e 0x2c8464e8b669a33 0x18a431282e71a32)) (q (w 0x346618d84fa96cf 0x301268dc3531141 0x301604280870106 0x1d6c3cd85d91531) (w 0x1f7458b8b670fa2 0x75c2578625190a 0xef403783bb0b1e 0xeb43cd406f95b2)))) (q (q (q (w 0xeb446a4b678f5e 0x18bc3e189330ad6 0x32f44414d1d8dde 0x2da468e8cbd9192) (w 0x8762ca81d9043a 0x8845b4893b1979 0x176410e81bf0382 0x344c17381a10cd2)) (q (w 0xeec20686250fba 0xcbc1de806d01aa 0x2d9c37785950cb2 0x12bc253806f190a) (w 0xa9a037c3a70c52 0x1bc56c42198432 0x87668c85be80df 0x1964521862500de))) (q (q (w 0x51c27d406f990a 0x24ee2c583ba85cf 0x247a543ca8700dd 0xdcc4534b6786e6) (w 0x2bb41838b69912e 0x4a4080830785da 0xc1a080c0d50342 0x194431d81011996)) (q (w 0x18a43ee83a7150e 0x290c49d84af094e 0x1644207840d00da 0x4061de806f0776) (w 0x26bc3ad82f316cd 0xfc01e80870106 0x164408080bb1936 0x1bc49d83bb1486))))) (q (q (q (q (w 0xe9c3128629095e 0x3012037cc850fba 0x2f3444941018586 0xb14315430791b6) (w 0x2a1e0a3832c9277 0x1c25b3c3531145 0x13dc27c84530282 0xbac11081be88a7)) (q (w 0xb0c68b4bcd83e2 0x2afe1618abe9937 0x321432c833f08a5 0x86413c406f80de) (w 0x298444042198476 0x3216530887e88a7 0x224c463800f1101 0x2f2c449400f917a))) (q (q (w 0xbe46834cbd9032 0x12b41cb84f69a0f 0x8fc196406f80de 0xcfc49e43978586) (w 0x2c365868944927b 0x322a66bccd71881 0xefa689cad70936 0x162c1df4d1788be)) (q (w 0x32dc1628bd49a33 0x13525eac4ff072e 0x1fba68ec041007a 0x182268fc8fb0d2e) (w 0x13c465b4d21810a 0xd345c84d238c52 0x349e6328c689a4b 0x30f434b833910f5)))) (q (q (q (w 0x220c66e88b28673 0x35409083391192 0x349c3cc814b030a 0xee428083a716d6) (w 0xefc207840d140e 0x13fc3d5850f0032 0x1bc22f83bd095a 0x344c2f643399486)) (q (w 0x1eb43778aed16d2 0x281c28083a718ca 0x100c2c88a430f56 0xefc1de84ad0672) (w 0x335a1dcc06f08be 0xee40a5808b1a1e 0x13fc2878019140e 0xef425685911486))) (q (q (w 0xce4037845f077e 0xee63ee8339122e 0x13fa1dec38d1181 0x10362568015028e) (w 0x2f42207cb4313bd 0x346419c45ed8f52 0x1be037845f0772 0x21a19cc4350029)) (q (w 0x1d2406f445f886a 0x27426b40df802a 0x1ea615e87b08d2f 0x23ea3d8c6290659) (w 0xf6c04347dd8022 0x504217807087b7 0x23ee25684f909ee 0x18325b4c3dd0749)))))) (q (q (q (w 0xb1451a4cdd8546 0xa9c0a38012946b 0x4a687c2c3065a 0x13fa689c36106be) (w 0x2eca693c31f086a 0x345446f445f88be 0x34a64ae82cc9a2b 0x13e2695c6c7188d)) (q (w 0x101c268413f827e 0x2bec0b04d2d89ae 0x34be1bf84730f46 0x1f5a2a0c5410ad1) (w 0x2e844434d318f26 0x5ec05488f09743 0x185a054caf31536 0xcf4169417b974e))) (q (w 0xe441ea42d381a6 0x1c7c262c473098a 0xd540c186a70e56 0x25fc0b0806708e6) (w 0x1ef43e187bb1266 0x4738c62 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11275329595),(4,529900603504439915668638515355),(5,860282098304696475),(6,45084876021785),(7,8634040106778765754474),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,963876983758012502),(15,10330568524683647590420),(20,1148520721666203814),(21,2793753),(22,113261375971486),(23,45084876021780),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,13423018121),(41,13423149193),(46,14610163604140780027908),(47,113262516822174),(48,8781690634858308944030),(49,71939646596776409353797790),(50,1540278906820091926),(51,1720444883825385534),(52,71335294362929935181734050),(55,129758010237125),(56,13691617436),(61,14942214005766452543494),(62,1035941175671111782),(63,127008827916394),(64,100065961246871),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,9408807852129016660127),(72,102266259726501),(77,103915862737067),(78,126457461932231),(79,102266125508775),(80,20670881851),(84,427446162526816703371887788096476451831812),(85,8121049124),(87,15384953866938338148371),(88,229255422902340),(89,102265185853589),(90,1148521271623344298),(93,1062978718233223331),(95,128658296758419),(98,169328817414163),(99,486442641329299481),(100,4828646272988808208758231120103620401128587268),(102,169328750338073),(106,10470203538),(108,1017933926738911415),(109,2545817330752501710854),(110,873787397950660719),(111,69521167673662057521463454),(113,963211045192985778154459234310),(116,1071983718196175011),(117,1765455588378394630),(118,1035952722691031239),(124,9408663734191356371091),(127,819742003801809042),(128,628944270640834317690252714130),(129,963870386017198226),(130,963870386419851410),(132,495455339551440964),(133,11806880069859118907424),(135,10201530373),(138,528164761795893291363009640404615000358916),(150,65798368007487139863547262943834980356),(151,9187550532427431878822),(152,1062180362358285082164988190740),(153,7018411948854286449054533474811925),(159,990912328638898323),(166,1148547113099509926),(168,27984732180),(171,1531399801005391901),(172,175926021586973),(173,186922815856717),(174,186922815692829),(175,66525956964381),(176,1612358492768493638),(177,126033911165968225795260436),(179,103916332343447),(182,7969822186296669520008),(183,121510666272957),(187,1441211809578582048),(188,111232982473814757773639728),(189,13577857590521580322922),(195,12987949039701841117216),(202,1441184869798641695),(204,199018987479114),(205,175925887426591),(208,10805821596),(209,10805805208),(214,15385025933329542971427),(221,569483248557709473859642834972),(225,8523309097),(226,2029326516585909895176),(228,8120680477),(229,2089303612203088261587729672962052),(233,102816351060133),(234,11544076450),(235,11544101029),(243,129207382008003),(244,139654017663206),(246,10846928735012546469922),(247,10847144907794660253730),(250,529895767542884520472601673883),(256,69823399128553068216696982),(257,574474001000288147571924598946),(258,7010591510958326489251),(259,1035927981531652258),(261,1338772745269375909803418336673796),(262,7261637491075828389910521844654178),(263,235302669836370),(265,968378385838825619),(266,162730472685576),(268,39549320100205198233345256197312585897),(270,584378731273521082861220241595),(271,65289669010055928265121957),(273,101716705083529),(284,1342130966160039973),(286,9408902456311715061933),(291,8781713157804248031390),(294,860289794953273506),(296,1053946229137195179),(300,22817726493),(306,1450155),(307,851282594758877330),(309,140750106239147),(321,12685025454),(326,23891632173),(328,27985199123),(329,1400997),(341,13208364209366475857987),(342,61146719138570880019747796696910839812),(344,11807249306751695396872),(348,11879694508),(349,11879678120),(361,20669825053),(363,175925887361063),(367,140753327849533),(371,990912328102273183),(387,1117021361723490364),(393,131405465313438),(395,140204444549336),(396,990912327229857971),(401,8707921669112951431347),(411,1950103720373174291),(412,986399931912011934),(424,70125113957525223174881433),(427,50583038140441),(428,427445830382106748159853238012572407562246),(429,210015244214319),(430,66526292525078),(439,139651869827258),(441,56629412683817),(443,1697917538832875583),(444,215509111078921),(447,24696946767),(454,202317522083888),(457,128451984265228652957433923),(458,24764047401),(459,855786745148760218),(462,574474002033287802400930152614),(464,8634067138824441004186),(468,202317522083881),(469,70124745022643199228035208),(470,8121049156),(473,120410953269398),(476,1062977620600905925),(477,13423386818),(478,13577947662515201490992),(479,13691846853),(481,1121523315305283753),(487,8560262138234951712904),(490,12027664488512367419458),(491,841827035217953960944212164612),(492,12027736550504854511682),(493,559615094194180651796669939858),(503,963883583378350274),(504,1035941177416278210),(505,1035945575865442498),(507,572017632728244265),(508,3800470679781775056964),(509,22971214066318568870453252),(513,1049456924771819717),(518,8080601756871784095918),(519,176478864670761),(530,1896059428487593992),(539,7637866384454172639403),(542,119860459299015),(546,3210012724991398977556),(548,589329282504743889796995547298),(549,6896781920933231622719789766590468),(550,120960977428627),(551,124259512377522),(552,1712331),(553,1261136548725604374),(559,990912328437612690),(569,314473343932597088773277351942),(571,484618584673141175993820167881992817393668),(572,963885232645791938),(579,153933775577096),(581,175934678728729),(585,14027440332),(586,14027440328),(587,14027423944),(591,255040736181485135105280311300),(594,170427993677846),(601,15348663965057452326967),(610,179225965953095),(613,193132550251319538200571092998),(626,9150562459340311437449),(629,27716804690),(630,4103759084610776780966226186021081914384891908),(638,990912328102273171),(642,186923084300365),(672,1612349146650951747),(673,69520023853916902279889046),(682,229255490011218),(688,175942530482221),(689,47832917008409),(703,77077839584549566758051999),(718,1076488969238724799),(724,8634062628077853401235),(725,1153061708111470767),(729,3449189),(741,23891632205),(742,140754603040975),(758,13614057454504576884761),(762,2555858464789129534723152861593606),(770,1071985919098699819),(771,7010591510958326538409),(778,130307900022971),(785,28991832146),(794,66526628167700),(811,187470423834646),(823,614088383898493834126666432648),(824,7382851657),(825,8707921659766834151599),(826,23891632196),(827,14647012050793696116740),(828,170982581846078),(829,14794586003383372529668),(830,14942159955973048942596),(831,14794631044877875544068),(832,15089787958356128956422),(833,23958356004),(834,15906726044),(835,58830784970822),(836,8120664084),(837,3547457),(838,27716763730),(841,3252489),(842,20669898772),(843,8486470663288624054422),(844,2523181),(845,20669898793),(846,9408686257138100986026),(847,51509674140279809521450803599419424772),(848,14942204997467551956996),(849,14351918195407746891782),(850,59380205314121),(851,14610172612439680614406),(852,129660688624812113319378964),(853,129660910084843282132140099),(854,22012305413),(855,127243058445614023782727747),(856,126034132625999394608021571),(858,193141617527008043445176549380),(859,140203705983159),(862,3449113),(864,66527836299334),(865,3547417),(866,3186971),(867,3219739),(868,4161232921),(870,28454961234),(871,28253634642),(872,28723396690),(874,572017629976780838),(878,3449129),(879,3481897),(881,3547433),(882,3219755),(883,51509674140279809632144778840558845956),(885,3514711),(887,15705358435),(888,3449141),(891,3547445),(892,227053312335894),(894,3449143),(897,3547447),(898,3383611),(899,3416379),(902,3547451),(903,106663500726277),(908,12819243180),(909,462835528686628972240629600215036732686340),(910,3416411),(911,27985199186),(912,3219787),(913,140203504820414),(914,3318087),(915,3187015),(917,3252551),(918,106663500726289),(919,195720318345284),(920,118478825850720236066701318),(923,231454446207017),(924,68310876623829394643009699),(925,175925887311897),(927,3187019),(928,981891382267494490),(929,12212041833064035303428),(930,873800593164091450),(932,113261375897751),(933,3449173),(935,50583373840409),(937,140754602614943),(938,195720317820963),(939,3449175),(940,9408681751339450286230),(941,873790697559441448),(942,1035934577795940454),(943,1477307135037325382),(944,175925820317728),(945,873787398353469464),(947,2892087),(951,3514721),(952,900826588974825544),(955,53881573179417),(956,187473981096004),(957,441403346520711209),(960,197369720045648),(962,14315164335341316472836),(963,186923151482953),(966,3383659),(967,3416427),(969,3481963),(972,102265051635863),(973,1053948976305422442),(974,8080619771269689360530),(978,119856968712213),(979,1144020968852832382),(980,106665178718262),(981,14832853164),(982,124258908332215),(983,1116999371088609400),(984,950363987530563738),(985,279256165937184806),(986,463903750927867945),(987,1071985919098699949),(988,71032730817084561135534275),(991,860289795624386711),(992,900826590115070006),(996,102265856147493),(997,1441184870067265577),(998,1121523314298650777),(999,1053963822665654466),(1000,8781690634857503539346),(1006,1117005968963780728),(1007,7969961829224152318098),(1008,74962182506741867878875302),(1009,495455339551580233),(1010,71939757254703061325463715),(1011,188022327394326),(1013,180876911280196),(1015,963883581633183830),(1017,140752254099666),(1019,140753260478620),(1021,9187514495933093601479),(1023,981897980142665815),(1025,6490571638195020065915256388501508),(1027,8707709976289488437291),(1029,487335859104951396890021274655653804163076),(1031,8121016402),(1033,990912328639176863),(1034,14462819353825005142022),(1035,1071984270166769859),(1036,195720318378052),(1038,13355929156956256485450),(1040,180333329301511),(1042,75263638950665110362030216),(1044,140203236245679),(1046,8818561601159636050084),(1048,7932955736241568268435),(1050,8523413693780588830886),(1052,8117553787416043864223),(1054,139652607492183),(1056,17047437526),(1058,20670013481),(1060,927843789497942074),(1062,26297162202974379978555414),(1064,121508518387863),(1066,986406529451737274),(1068,8818530073762952954042),(1070,7600842277073078861864),(1072,981897980142665818),(1074,1058466321774649531),(1076,120409610879132),(1078,64987511342129665119862930),(1080,1071985919098437788),(1136,75264155603631956639121576),(1137,8560329690579088072873),(1138,7969961829224420925593),(1139,8560329705973257412771),(1140,7933050311282644942999),(1141,8120975442),(1142,14462598659850004201478),(1143,1582191371073917402547305542893572),(1144,2089281327771555914135819929124868),(1145,68312389428000567644946627),(1146,1121523315238387913),(1147,22013345799),(1148,1058466873409683663),(1149,990912327632511148),(1150,66527366266918),(1151,2941049),(1152,3383607),(1153,64685316704144714168991890),(1154,7932955736241568293017),(1155,8781695141206715383966),(1156,140204444573927),(1157,1062978719374139562),(1158,14351864145614343290884),(1159,927837191354384408),(1160,196819762864166),(1161,14499483139698522718212),(1162,1582216129875072045039775274549252),(1163,17114800318),(1164,10441208451781321949190),(1165,414376251064131654),(1166,23891640325),(1167,927841590474686518),(1168,9408879922918737649830),(1169,129208120131762),(1170,195733740118061),(1171,1396163717401862169),(1172,3481957),(1173,170428262178854),(1174,131404995747998),(1175,1148549312122773662),(1176,140203705983135),(1177,3481959),(1178,2941239),(1179,2089303614319446410256819423412228),(1180,8120664089),(1181,124258908332179),(1182,855786745283059866),(1183,17181548747),(1184,1616818657256849444),(1185,1630363545428901930),(1186,441403346520670244),(1187,13691756731),(1188,1121523314097201315),(1189,199018987479082),(1190,1071985917487964323),(1191,572023677156548650),(1192,1724912746170343449),(1193,1769969080590188548),(1194,486445390779531337),(1195,195720318345252),(1196,195719647010852),(1197,3383655),(1198,2941237),(1199,9187518980837935972488),(1200,17614096474918247351157474233877225490),(1201,8120655913),(1202,1153061707843092655),(1203,1044962120432017571),(1204,1612345298024783942),(1205,1612345298024849487),(1206,3514697),(1207,2523141),(1208,3252519),(1209,70428452352197786550681769),(1210,70126220951341722899071142),(1211,8781695141208057569449),(1212,66527836340265),(1213,20737482834),(1214,544996034964373574),(1215,3383679),(1216,3137657),(1217,175926021529625),(1218,1035941177617612999),(1219,2924853),(1220,2695449),(1221,986404329086009398),(1222,572013782424338437),(1223,3416405),(1224,463921344993181769),(1225,3449161),(1226,210015244132399),(1227,22884417556),(1228,2924885),(1229,6490571636079399881589655332765700),(1230,3514709),(1231,9408875406121816080445),(1232,188421),(1233,1058450378587521197),(1234,66526628167748),(1235,136901614297225),(1236,495452590436925478),(1237,2941209),(1238,1873541430350741512),(1239,1035948324979753062),(1240,1058466323385409690),(1241,13758865594),(1242,8781708641010212880551),(1243,22817726469),(1244,1121523864993988761),(1245,1153058409375260841),(1246,8670960626972128403628),(1247,170432825581606),(1248,8523224525002509721750),(1249,210015244378174),(1250,19864559623),(1251,2629753),(1252,14315092277748352286724),(1253,126458199302230),(1254,2941281),(1255,3514649),(1256,3416421),(1257,13171335596735547645977),(1258,3416373),(1259,2302073),(1260,2629941),(1261,8560095491302897246344),(1262,1414224295399751739),(1263,202317387923497),(1264,414375150746861588),(1265,534854781291855223646099546248),(1266,2531609),(1267,32987496521733),(1268,8781695141208057897161),(1269,140754603008207),(1270,1148521271623344282),(1271,8781695141208057634985),(1272,196821105041446),(1273,196819494158374),(1274,196819964190790),(1275,196821105041478),(1276,23891599365),(1277,57430913249739798144680103),(1278,1144019321196175518),(1279,8080529691030267969683),(1280,572016533485109289),(1281,60480388087881),(1282,118210789040275),(1283,15235383493),(1284,4899282969),(1285,1245189),(1286,2892117),(1287,66196437188768091887591586),(1288,1657454962382864432),(1289,169341972348948),(1290,1616836251590639624),(1291,1612347497383649353),(1292,9408915964910835785879),(1293,3383639),(1294,1751954682080706564),(1295,886420685468344603951462367302),(1296,1071985919501590726),(1297,15906717853),(1298,71939609649239018890903698),(1299,8120885253),(1300,170435509993527),(1301,1071983720075149383),(1302,8523224525002509672598),(1303,3481929),(1304,66525956964372),(1305,6789226075724801400982),(1306,986391685037899923),(1307,8560118008201522495624),(1308,8080642289268631748766),(1309,8560081976655388672039),(1310,14832672962),(1311,70126220762173494508462216),(1312,193140408490553001469529890822),(1313,1663173),(1314,17114800366),(1315,1040435979809480854),(1316,20670021657),(1317,66526628167705),(1318,486442641329258516),(1319,8597038522895112151190),(1320,195720318304329),(1321,186923151409177),(1322,186923151450137),(1323,17114710079),(1324,69826370789414),(1325,8523364145386782736542),(1326,195719647010857),(1327,14315015698961427202052),(1328,18790686742),(1329,20670013476),(1330,8523251547150365376681),(1331,200560190634605772989733584900),(1332,153933305790472),(1333,1144027566728003710),(1334,175926021677081),(1335,1040449724778561682),(1336,9777125665127778091014),(1337,7010591510957521100953),(1338,140754602647735),(1339,175925551824927),(1340,170430141227039),(1341,175924880646176),(1342,170435510526007),(1343,24482555826290342481674244),(1344,175926021562405),(1345,9408663729243554046105),(1346,17114316911),(1347,8080529691030267969695),(1348,8523301092793580413097),(1349,27716763735),(1350,196819964190758),(1351,11806952137354264756286),(1352,2287643980713353723912),(1353,106664910282911),(1354,205521017735412419855581757444),(1355,230281935321941010966839869444),(1356,7382851625),(1357,170428262178838),(1358,1396163717200535577),(1359,8560226110537645736072),(1360,886441843404343959966637113382),(1361,202317387866160),(1362,8458029753513230748419772664299524),(1363,66527836299302),(1364,59380809220164),(1365,7181320260),(1366,117659959255191),(1367,59380205240356),(1368,66527702040612),(1369,175926021685273),(1370,17180762173),(1371,70730241067229276641181850),(1372,51509674117993261889263134031764127748),(1373,124259512541362),(1374,855787295843999891),(1375,1058450378654703779),(1376,8781690634857772146851),(1377,8120975447),(1378,112162871140524),(1379,1117021362931138618),(1380,9187302805307043135638),(1381,17181958255),(1382,8560226109437798056007),(1383,8080624266071344644251),(1384,1603410124566347844),(1385,1143997876692041787),(1386,9445854480257496055977),(1387,186923151450180),(1388,139654621659356),(1389,22817759305),(1390,202317522370601),(1391,8634062628077853696147),(1392,8121049161),(1393,127007687327907),(1394,136353804181624),(1395,205521622272109204564518944772),(1396,20669866004),(1397,126458199531622),(1398,139653413519462),(1399,229254349119513),(1400,128658297348243),(1401,172627486793754),(1402,1612349146650828835),(1403,1071986469458731210),(1404,53880969199657),(1405,3449191),(1406,1616862092395864126),(1407,4058747620859293655081),(1408,13208364209366475661353),(1409,20669825049),(1410,1121523864994128056),(1411,9187518998432739565704),(1412,9150639029325103300719),(1413,195728975347780),(1414,70728359030900015875375172),(1415,195720318345257),(1416,128658296529007),(1417,117660227100730),(1418,11806952137353191014462),(1419,140203505017022),(1420,196819762864198),(1421,1612349146919657510),(1422,8781690634858577576099),(1423,9187383865151929393302),(1424,855787295844130979),(1425,2523165),(1426,170434436251703),(1427,8670992152169519866010),(1428,193520221159449),(1429,193520221102105),(1430,60755311598650549368701076),(1431,51509674140279809521464314398301536260),(1432,22817685581),(1433,23891632169),(1434,1269909),(1435,1612349146651091017),(1436,210015244632123),(1437,3481969),(1438,1040450275608510659),(1439,8781695141208057520291),(1440,1153058407294771353),(1441,3023169),(1442,1144050657277575288),(1443,8338874179505261658258),(1444,31133455808773400576704534),(1445,1148531167496429731),(1446,22012305478),(1447,837767947586076827),(1448,186923151335444),(1449,140754603040999),(1450,170427993694255),(1451,990912328102305951),(1452,1062978719843868847),(1453,1720501515855061054),(1454,1441212909090226208),(1455,1148531167496462499),(1456,1071985919434211494),(1457,170431751839791),(1458,1067481766225600674),(1459,1053942376886517823),(1460,68312241854045229390790851),(1461,120411020517574),(1462,1062978720179642575),(1463,71335294313361752313847966),(1464,8523251548799699968169),(1465,59380809293897),(1466,462796979918535004008360628671263985942532),(1467,120410684645538),(1468,27984879657),(1469,53881573171241),(1470,17181671533),(1471,25703497810),(1472,421968579764885573702872710316746273325062),(1473,1153058409375260825),(1474,3137851),(1475,34088887328804),(1476,1148549309102055482),(1477,1153058407294886041),(1478,117660227166266),(1479,1153058409308414153),(1480,1144016572148334655),(1481,4381530368947414688892457042763912),(1482,1153058408234410137),(1483,17047027771),(1484,118780983649272328546811908),(1485,202317387866153),(1486,5050909321196418182810300444950690),(1487,1396185707433091094),(1488,11806735954669432438838),(1489,186923084300313),(1490,12212086874558538317828),(1491,128656283091025),(1492,202317522141225),(1493,7932955736791659724953),(1494,12175256455500821782597),(1495,120410684907682),(1496,972895731106373785),(1497,990912328437940386),(1498,986394981894971547),(1499,119858042757160),(1500,202326044909616),(1501,1153058408301404313),(1502,1751945887061426180),(1503,129206710583459),(1504,24482998570666109647765508),(1505,50583038099481),(1506,195733739954212),(1507,1769965783800217604),(1508,1769960285570908164),(1509,195720318058537),(1510,576948369626382439260745965731),(1511,24696963149),(1512,12101424440460393652249),(1513,129206710624419),(1514,579422134822701694150864380058),(1515,932350138709885086),(1516,21475319839),(1517,9408897926320587399322),(1518,20670013469),(1519,28253634647),(1520,94909827262544455701856282),(1521,1071986469458256035),(1522,17181958207),(1523,21542436884),(1524,4161241113),(1525,75264192528649149941842056),(1526,1153058409308299417),(1527,1657385143193149513),(1528,175930383753241),(1529,1053959969072603222),(1530,128657222557782),(1531,195720318099492),(1532,227064856494162),(1533,124259512279187),(1534,175926021677097),(1535,8120926227),(1536,20106155578099720460747616279288922116),(1537,56493771962711792333906370367485689860),(1538,76775423662211220420968594),(1539,136355146301539),(1540,19864559633),(1541,9187446938089251324059),(1542,8523364151435908800665),(1543,196825936937063),(1544,1144020970262388862),(1545,973123631196442754169301942276),(1546,50583373840404),(1547,139652339056723),(1548,12212095882857438904326),(1549,3791251920622138898109324799368320405936848900),(1550,70730278001252019260055714),(1551,995400533492850834),(1552,1607921420775161924),(1553,56494644185553516849444606166612099076),(1554,8670965130570749173946),(1555,7600896323567142273179),(1556,22817767443),(1557,1121514518809600153),(1558,1121516718168400025),(1559,10441199443482421362692),(1560,1144045709810909342),(1561,113812474093747),(1562,8080619771269689344151),(1563,542283027134301569062069026972),(1564,25234964487),(1565,1878035133500973082),(1566,7896044199605007056954),(1567,74962034928279074995142724),(1568,139650460352638),(1569,12101455968956655894536),(1570,480376352324444933156156752018),(1571,1270064574820999191),(1572,1603422219597004868),(1573,8338901217047823794363),(1574,74961924180252394809081976),(1575,28253675602),(1576,128657222787178),(1577,1157555411060670666),(1578,77682265618889182166008010),(1579,230905965142041),(1580,24482445145825900224364548),(1581,202315508850736),(1582,109962437730344),(1583,10256777031044749778965),(1584,1414224301640876091),(1585,202317522116677),(1586,8707921672961711890605),(1587,9777116656828877504516),(1588,1117021364810383428),(1589,1764757821445945662244164150018052),(1590,21475344413),(1591,238048227287072),(1592,14765490285),(1593,23891386409),(1594,229255355883602),(1595,210015244607550),(1596,188022327492615),(1597,23891632201),(1598,129757137707194),(1599,24696963089),(1600,23958667346),(1601,169880049975316),(1602,1261134349702316054),(1603,20737515561),(1604,130304812990620),(1605,22884925522),(1606,1751949734949642263),(1607,180333329285137),(1608,510086308730547715104307994665),(1609,1062978718233108643),(1610,837769594772381754),(1611,15384863813639971618842),(1612,68310876628332994337489059),(1613,1058450378587398298),(1614,140203236384958),(1615,50583038296084),(1616,589329282504779927391449628818),(1617,27985068067),(1618,59380205240388),(1619,66525956964377),(1620,28253323300),(1621,542281515644913593256714158230),(1622,3023205),(1623,196270208417833),(1624,591806371287867923778055200927),(1625,1342104577746755623),(1626,66527836340304),(1627,855786745484386458),(1628,279256165936971796),(1629,20871659602),(1630,1603410121479520324),(1631,8117553796212875288733),(1632,22817759257),(1633,12138236856667090534426),(1634,851282596168188059),(1635,117660227461178),(1636,837767947787419803),(1637,990912328102043799),(1638,139654621479032),(1639,1035930177400258623),(1640,106663500800151),(1641,1541633978902386855166546592972804),(1642,170849024859902946555495235588),(1643,139653681725608),(1644,1121515067961442473),(1645,140754602647711),(1646,1144045712428351655),(1647,34088887386148),(1648,4161241129),(1649,8117553796211801292951),(1650,245135098992517561557031370756),(1651,900822188578897983),(1652,1153058408234295449),(1653,162730472685604),(1654,1396172513293557801),(1655,210015244574779),(1656,66527702040617),(1657,120960977551539),(1658,441403346856214564),(1659,1035927976698961979),(1660,169331032367140),(1661,1387235140342431803),(1662,1612349146651181135),(1663,1657495094422855727),(1664,1582216129875072036029827240738820),(1665,69825901027369),(1666,20670021651),(1667,5050864751123136243077158024700050),(1668,8523702313),(1669,20669816852),(1670,8486340043503917629498),(1671,4827755765672994872631162500858019),(1672,968389382095708310),(1673,927846539149631651),(1674,1144050657008746559),(1675,14832697541),(1676,1121524415823708357),(1677,1035927978377003071),(1678,972895730032459922),(1679,614082944617740270585527369796),(1680,72241951834141766272172178),(1681,8154447284909244899501),(1682,1144016572147818555),(1683,66196437188764243395567795),(1684,24092573716),(1685,1769964133459124247),(1686,1049456924771819670),(1687,572016533485445199),(1688,3137899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108574 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x308a699c4711759 0x6742994d358a46 0xee269ccbc71a6f 0x11921dcc3a71616) (w 0x1eac4de4b0b8866 0xe401b856e937b 0x34f612180709a77 0x7860f085f31519)) (q (w 0x34f22f9c54f0f71 0x1ee619383250282 0x1ee63dc89a31589 0x2172562c46b0ad1) (w 0x25c1c0485d8022 0x12410b4d3d812a 0x153c21d8b689a7f 0x154416187e496d3))) (q (q (w 0x33e067810c8fcb 0x197a6a0c1d9154d 0x10cc05d4d439a36 0x347407884d08177) (w 0x351e02384009a8b 0x7460e8824104f1 0x2a52120c087087d 0x2a5626084b901a6)) (q (w 0xed44e8898f08ed 0x216c1e583fe88ef 0x8126a4c0990126 0x4ac5794205857e) (w 0x2542994d4b89f2 0x147445b4d4d8132 0x354624c871e9a9f 0x351a6a9c33106f5)))) (q (q (q (w 0xed46474d478d22 0x355e65380469aab 0x356604a80970705 0x71c23b8a970e3d) (w 0x2a5e578893a88ef 0x27444ea8bc50e3d 0x356e11d8324978b 0x2b3e27b8acf09f5)) (q (w 0x1e0a6aec42309f5 0x1a0c2af4d5f978a 0x358623b855e8d07 0x1a326b1c2c30655) (w 0x33bc43b4d65977a 0x359e591891499df 0x19526b4c29111e1 0x1e3c0cc4d6b8cda))) (q (q (w 0x34d62908d349adb 0x1eac28782730fed 0xcc44a74d6f8cda 0x178c43888af0462) (w 0x11fc3064d718bb2 0x99415b88710b7e 0x7ac69a460d8baa 0x22bc44c8a8d15ea)) (q (w 0x34d663f8b39104e 0x19b46b9c50f0fed 0x1c7c0d48ae69aeb 0x253c29187bd178a) (w 0x201445785350c62 0x17a46b88863106e 0x27c24a7c5e30bd6 0x22ba47fc1d911fe))))) (q (q (q (q (w 0x26044a788ff1672 0x34d247fc04d044a 0x24cc4bf896f129e 0x1eec4c789d51676) (w 0xbd431887bd0f86 0xcbc19f826f11fe 0x143c1298d6f1aea 0x23fe2c985950f56)) (q (w 0x14dc2f183b90419 0xee630b8485041b 0x1f0c4e88b3b1266 0x2ac24a7c5e30f7a) (w 0x23fc6b54ae78a6e 0x2ce44e183589a6b 0x34c4ea870712fe 0x18c434487bd0f76))) (q (q (w 0x218c41b8ccf115e 0x2ce426d8cc69ae3 0x2744499897f041a 0x18c43de87c30f76) (w 0x8926bac5e3009a 0x19426bbc27304de 0x35d247fc66d11fe 0x18bc026894f0822)) (q (w 0x18546b885930b2a 0x34d419788ff0b86 0x2cec1dc48ff89d2 0x1f543eb85b315f6) (w 0x1a1428786548773 0x194269ac66d0ca6 0xb2a6b8c9470a1a 0xa1433e86e90472)))) (q (q (q (w 0x2f8418580ad0356 0x1c1c4f889f70722 0x1f4c3788afb0d9e 0x22cc1a68b390faa) (w 0x178c29b883f101a 0x2b430a8d70815b 0x235c69a832f0cda 0x31420d5c59b11fe)) (q (w 0x136c01b809908e6 0x18cc4a78aa7196a 0x2c44026823987ea 0x1bbc33686530b86) (w 0xe462ca85930356 0x129c26d8bb11a85 0x18c43dd8aeb12fe 0x6ac58885930722))) (q (q (w 0x251c2e288b08723 0x2ce4328850d0472 0x2c4431987bb12fe 0x164c0d586ef009a) (w 0x8e633683910b2a 0x231c23585271845 0xb5c04c89f708e6 0x24cc34584db006e)) (q (w 0x253c5538cb5131e 0x18cc3de87c30f8e 0x940e381cf07ea 0x13411c85c315ce) (w 0x164c0d586ef1622 0x8e61c8832f0b2a 0x136c5d88d1b06f9 0x2bac297868b094e)))))) (q (q (q (q (q (w 0x17143188cb50f8e 0xe44197823911aa 0x8e60d58b110b26 0x19c6668bb11a29) (w 0x164c2ca804d0772 0x236c2e288d71622 0x3332033c2390356 0x19e11c8067094e)) (q (w 0x8e403384db15c9 0x52404340678b26 0x114424984ff186e 0x24cc4fb820d0782) (w 0x129c3de87c313a2 0x66421184f68357 0x194a106c7bd0f1e 0x326211cc50d128e))) (q (q (w 0x18c40d58551057e 0x9a413782250602 0x143c3d5850d1ae6 0x19b42f18d411ade) (w 0x19c03784a716d2 0x2daa0d5c5950b26 0x6ae2c981ab0816 0x34b41708bbf0079)) (q (w 0x194c6bb8301140a 0x129c5b487ab0b2a 0x764336859300de 0x18bc3e1893313e2) (w 0x164c0d58415080e 0x90c51a41ab80ce 0x29545f888aa85c3 0x19b411c8cef131e)))) (q (q (q (w 0x1eec4bf87bd0a02 0x6ac31787c70d16 0x2dc13341ab80ce 0xe4625384f91a5a) (w 0x4520d5c1ab15b1 0x2f245de83b70d22 0x3445258d0b0982 0x218c28087ab04a6)) (q (w 0x45643f8805106e 0x24e4581825f1801 0x148c1ad80cd0a42 0x273c08a8ad8819b) (w 0x1ef43e2898f13aa 0x165410481ab0c62 0x6ae033859307ea 0x13121dcc4731101))) (q (q (w 0x292c6858bc90e52 0x34ec4fb83b901a2 0x1f0c59d893318fe 0x1ef44e889f913aa) (w 0x2c8a20acb110c5e 0xeb43de80db13aa 0x235431980ab17fe 0x140420a8863106e)) (q (w 0x1bbc033859307ea 0x24e41dc446b8356 0x2cec4998c7f1a76 0xb7c3198b110f86) (w 0x83216fc3f50cda 0x235431887bd1aa2 0x1bbc588846b05be 0x6ae03385930356))))) (q (q (q (q (w 0x263c4ea89cf0229 0x105431987bd0f8a 0x14043d585d50dde 0x18546b541158412) (w 0x9fc2918c58841b 0x185c69d89f1039e 0x24cc4fc89570c32 0x1ef43e189d11676)) (q (w 0x53c31785e30a6e 0xb7e0d585c30d0a 0x2cec30b852b0829 0x18bc58885370f86) (w 0x19c0d585c305be 0x22ba16fc59307ea 0x34468580cd041a 0x25fc402883710c6))) (q (q (w 0x18c43de89d50f76 0xfd4033811510fe 0xb7c0d585950b26 0x2eb439080ea819b) (w 0x197c223846d132a 0x156c65a86190332 0x3343778b1111aa 0x27443c78b3b12fe)) (q (w 0x18c43de87c30f76 0x6ac2e182df106e 0xcc405640cd89d2 0x35c405641159166) (w 0x235c3368653065e 0x156a056c59b019a 0x19520d5c95701b6 0x1a14287820d8c2a)))) (q (q (q (w 0x166c336811505bf 0x6ae29b81aa822b 0x33446b81150159 0x30a459180da815b) (w 0x263c4ea80b112ae 0x9fc538411593a2 0x186429081810096 0x1e84530811313e2)) (q (w 0x34408a86bb0f06 0x178c435883f0a02 0x142c06d43b9833e 0x304c0754415818a) (w 0x197c30b81c70516 0x1e844ab828d13e2 0x16cc3a58afb0fae 0x6643c887930f1e))) (q (q (w 0x333425384f70846 0x178c435883f101a 0x8241dc40eb8b8a 0xa2e46d85c511ae) (w 0xa2c46d80eb11ad 0x3340338883015a 0x19e2ca859307ea 0x2a52056c743084d)) (q (w 0x6ac0e380cd8b9e 0x22d45ee8a6301b6 0x1eac11c8bff04a6 0x210c408886f0a02) (w 0x1ef44ea898f13a2 0x3ae32888d90c66 0x1a24145c0cb01b5 0x1cbc0a788b50662))))))) (q (q (q (q (q (q (w 0x170c34282df1562 0x18cc3de89d101d6 0x236429b884310de 0x229c53c88ca81d7) (w 0x89420c82f509b6 0x308c2258885009a 0x204443783f50412 0xaa415783c11086)) (q (w 0x24044e786191632 0x263c4ea8b3b1266 0x73c0ec84850912 0x1f141d381c1038e) (w 0x32d43de87c30f76 0x18cc1d68ab1154e 0x3ac46e85c50bb6 0x237c2c985950cda))) (q (q (w 0x19e03388d90a6e 0x90c170890b0f4d 0x2a3413f861881d7 0xee64998b3b0bce) (w 0x136c68e80f11a59 0x2e00584fe884f 0x28d2223c4ad0be5 0x11ae3128149164e)) (q (w 0x11b61b287e50109 0x63427f8d2d0d2d 0x5455b4473831e 0xe8c5a344c5984e) (w 0x22da293c0190036 0x352442b45f39516 0x2b0c463461590c6 0x24e61b487dc91ff)))) (q (q (q (w 0x1b9a4a7cced1149 0x20fc4068c3f12d6 0x1c7c3c186fb10d6 0x235c29b88c90936) (w 0x265622a84fe8dcf 0x5960c28165184d 0x2ada4a7c94f11ad 0x34b45b5879907ba)) (q (w 0x13e40c58d2c94e3 0x63c0934ab7894e 0x21643a441278312 0x129c2398d2d125a) (w 0x12142414ad9854a 0x2b9630b84230782 0x1eda56ccad90ccd 0x176c1564ae78872))) (q (q (w 0x221c411884f1146 0x207629f881c855b 0x13e2593c3e116d5 0x2dc2d484ff08aa) (w 0x2166240885897c3 0x304e2d6813b09f5 0x308e27f8c931769 0x309e04580890c11)) (q (w 0x120423f83a5010d 0x30fe5d48892986f 0xb9404385511575 0x2da469680fb0e92) (w 0x1c3c1eb4ced8806 0x298c68f872d0062 0xabc6004d0b8fde 0x91c2e181aa9a37))))) (q (q (q (q (w 0x21d434484270196 0x213c3648b230662 0x23416d88a11046 0x11cc06b87bf068a) (w 0x100c5b48d2d0cd2 0x1fdc13488708807 0x34d63f987ab0a1e 0x30a465181c919a5)) (q (w 0x214c61e8b131662 0x7264c787f5104e 0x70418582a9100d 0x201e53183311aa6) (w 0x192c32782530392 0x1c1c4ea85010f56 0x2bcc42441c9868a 0x72427c88f90256))) (q (q (w 0xd141b4836b19da 0x1ef438386630cd2 0x164c31787c70d16 0xb6c44c41c980ce) (w 0x19a420180d7068a 0x14dc56144039a5a 0x334e45788ab187b 0x19a43278345100d)) (q (w 0xd1c48f4ced8cc6 0x228461e889c9a83 0x33b261eccd3068e 0x30f46a587ab0baa) (w 0x27440e4840319a6 0x24043de870713aa 0x18bc3e3868b0f76 0x1eda0e4c0670b26)))) (q (q (q (w 0x100e31287ab09de 0x4ac27a86050611 0x1a240c980c302e2 0x1c1c312833106fa) (w 0x18bc3e3868b0f7a 0x16ec19789dc82e3 0x19340b846058cb2 0x189466986050d0a)) (q (w 0x18bc3de8707068a 0x198c3348403094e 0x21d20b8c0670392 0x30d452741c994a6) (w 0xf5a302c6270b62 0x347c3f7872d0062 0x18bc3de898f002a 0x1d145b48cd28063))) (q (q (w 0x2da401e8d2c93bb 0x242c63084fe96d3 0x940188a930876 0xb0415f833114c6) (w 0x18bc3de870713aa 0xafc16089dd16d2 0x17f42c986050c56 0x1bc28785010bfe)) (q (w 0x19c33087ab0baa 0x2bd406d8a94804b 0x2f145e78c291646 0x22bc4298b891132) (w 0x2cec4c785d9104e 0x27544b787c31266 0x21d24eec6310f7a 0x2a6c411884f0896)))))) (q (q (q (q (q (w 0x35c3a480f512de 0x263c1fa82091a5a 0x1eec48087bd13aa 0x2da631887c5139e) (w 0x2da461acc3d100d 0x2754383868b13ba 0x9431887bd0f8e 0x17fc2fe85930c9e)) (q (w 0x94c280806702e2 0x2122012c7ab0baa 0xdac5a580111a16 0x1ef44ea898f0cce) (w 0x5d44b049dd8c5e 0x5d61bd837d04fa 0x1a240d480a702a6 0xc34185827d8596))) (q (q (w 0x1a2c4ee8cd3187a 0x1f1c48589d50e0e 0x18bc19782690f7a 0x13a40128ad90fee) (w 0x17fc2fe85930b36 0x143c280806702e2 0x963d585d504a6 0x334c134cc3d0619)) (q (w 0x2a4c31887bd0e0e 0x2f41978267156e 0x16c42d6862b0cb2 0x13e40f384f70256) (w 0x960b88593004a 0x1ef43838d4115e5 0xc453140bd8c62 0x324c3a280830e1e)))) (q (q (q (w 0x14043d584ef0baa 0x275425784a7095a 0x1c7a018c62f0f7a 0x32c45e6470f9712) (w 0x26cc5278749007a 0x17f432886590cc2 0x198432a47458bfe 0x13ec09d81690012)) (q (w 0x17f43a286850b5a 0x2a6c6178c468cc3 0x1cb45918bcf0ac2 0x4c6a0891f017a) (w 0x1eec48087c31676 0x27544b787c70d16 0x9f205ec62f0f7a 0xc2c165830d04ae))) (q (q (w 0x166c274832f187a 0x1a2c3de870713aa 0x1a1212bc62f0f8e 0x2f412b86591826) (w 0x1764274870f0cc2 0x12b431484990c4a 0xc431787bd095e 0x17f42ff8025094e)) (q (w 0x962ca806702e2 0x2a9c5ff83af0415 0x1f0c1dc80b1038e 0x18cc2e280ab0f7a) (w 0x209c45788b10bb6 0x176c0cc40318fea 0x1f1c3458d52817b 0x9e4154862f02e3))))) (q (q (q (q (w 0x18ac2a981bd0366 0x198c32787ab1866 0xc40338669068a 0x1654104850105aa) (w 0x52c27f420b804a 0x95e0458019086a 0x22c445583d70155 0x9f6013882710a6)) (q (w 0x1a2c38389d51869 0x1ef44c7827d0f8e 0xdb433444358c62 0x22c12b820b0e1f) (w 0x19a2105c50f00ce 0x2c8c0d5474586d6 0x22c42e28c2912c3 0x277641388af10a6))) (q (q (w 0x23fa553c4730cd1 0x12d434648ff8dde 0x18c43dd86ef0d12 0x1eac21a832f156f) (w 0x1d145538c690a02 0x94033820b098a 0x82e287850d0a02 0x3fa21ac3690cd1)) (q (w 0x34b453884db0b52 0x16a61988ab6898b 0x27444c789d513ba 0x31a428086310f7a) (w 0x2340448435098a 0x942c980670416 0x82e287850d0a02 0x31a2538c08b17ad)))) (q (q (q (w 0x192c3314ab78b52 0x1962105c0670416 0x99c0a58b699446 0x2da2133c745017e) (w 0x34b455387990722 0x17144b0439189f2 0x209c45788531162 0x1ef4383826892c3)) (q (w 0x12dc34442698c62 0x27441348ac713ba 0x18c43de89d5131e 0xb2407280ae84d3) (w 0x22ac58989611562 0x27544e886ef1132 0x170c19886310f7a 0xe44134832f0cb2))) (q (q (w 0x82c27c812b04ce 0x82e012859300ce 0x664134c5db1189 0x1bbc47f8ac312c3) (w 0x277631787bd0f1e 0x1b443683dd087d 0x2b1e6968799016e 0x1f144e780ab08a5)) (q (w 0xa6413c862f0382 0x193c06b8609053e 0x34b442c80f70c96 0xc25c4c7ab15b2) (w 0x14045c48c690b52 0x8242c9802500ce 0xc616a820b0b2a 0x273c2d4c19908a5)))))))) (q (q (q (q (q (q (q (w 0x18bc3de87c50f1e 0x108c69680f701ae 0x2da45a74b8989ee 0x18245c481f5198a) (w 0x13e427b847f0b3a 0x17642ca85930062 0xc6012820b184e 0x9f20fac8590989)) (q (w 0x1ef44c78c69156e 0x143428781f50c5e 0x82c61385930a02 0x277213ec031004a) (w 0x13dc211847f158e 0x164c018827d09f2 0xc6012820b184e 0x82e3178bf90f75))) (q (q (w 0x348213ec6ef0e3d 0x277625784ad175e 0x9401884990415 0xc60cf8880804b) (w 0x82e46389271101 0x21da55bc47f087d 0x2a2c4464ac794c2 0x2d3e5ef88c89517)) (q (w 0x2cb249cc9390cd1 0x13fc17a80ef0166 0x68436484391106 0x22cc3a284350fba) (w 0x24cc480880a8167 0x33d437986ed075e 0x1d1c38d46ed8596 0x1554346851b0df6)))) (q (q (q (w 0x14dc435883f101a 0x109c464849b114a 0xd1445986c91106 0x6aa38dc54f17c6) (w 0x3054069880b9902 0x109c464849b0e36 0x2cc19886c91106 0x19a43d783450146)) (q (w 0x22cc435883f0a9e 0x235c29b85930b2a 0x143c280802500ce 0x2ce3d585d517c6) (w 0x297c54d8c8d0611 0x1d1c2e789010e0a 0xd1c6108ad70ab6 0x36c376471b8662))) (q (q (w 0xcc460a80d30e36 0x28c45288c9068e 0x1f743d78745154e 0x21c411e843b0462) (w 0x2cc69a8c5515ce 0x21ac41f880d09d2 0x19c46b85371166 0x94c2878501004a)) (q (w 0x2ce3d585d517c6 0x1c2a11ec7451271 0xe4e18483d10726 0xc32376cc210355) (w 0xb32385cb4f0e12 0x27542ad89570516 0xb6c0a786fb13a2 0x91c06b87990b86))))) (q (q (q (q (w 0x14dc5538d2d084e 0xcc436488830e16 0x14dc2c9886b107e 0xd1c09581e711ae) (w 0x13e4459823d114a 0x9403380b311f2 0xbd404882248167 0x29c415c85c1136a)) (q (w 0x1894046843915ce 0x19dc09a83928123 0x3940658cb8844b 0x19dc1d782248727) (w 0x53c02e8a5f0d8a 0x8c4211807102e6 0x16e45f182471366 0x17442e786590b76))) (q (q (w 0x69429b84e90b86 0x109e0a7880a844b 0x19645f189b300e2 0x1a12362c3930a6e) (w 0xe4c11286c5084e 0x134048823d114a 0x203419886c91106 0x14dc459886b107e)) (q (w 0x232420184990c4a 0x12b425787af094e 0x19c0598669068a 0x164c2ca802511ae) (w 0x18643c6879e8123 0x9e421182a9103a 0x6cc325864f09fe 0x198c3348c1f037a)))) (q (q (q (w 0x1eac2ed8af10aa6 0x29c41728aba8167 0x20720d9c6691a5a 0x1e443d1868715ca) (w 0x6cc4648b4f0936 0x164c03382570166 0x171446b85db0a6e 0x94048850f11b6)) (q (w 0x1b9c55384c48167 0x2cc11e88a5068e 0x164c280850d0a1e 0x9403388b30122) (w 0x2c641e88b2e8167 0xe4413388c9114a 0x2bec3d086170912 0x20743c8878f0dfa))) (q (q (w 0x2cc27c84f70846 0x164c435883f101a 0x236c2e288d70bb6 0x19c012809114ae) (w 0x6ce069828a8167 0x1dd43a389570976 0x20fc2808c690d1a 0x236c2e2853710d6)) (q (w 0x20740958d5c844b 0x1b34386879315e6 0x129c112823d8c46 0x19c52b80b30932) (w 0x171446b88b30a6e 0x246012809111b6 0x2294059c3470d91 0x34b407a80fd1106)))))) (q (q (q (q (q (w 0x99e2c980251166 0x4843c18aef1105 0x102c3cc81650ad2 0x111c27f83c1080e) (w 0xb0454980d50876 0x17641b586050c56 0x14042ff85fd0fba 0x2a4c52741658a1e)) (q (w 0x2a344ad871085cb 0xe4615781eb06f6 0xe4c0698af502e9 0x1c543c18af30616) (w 0x15541a38c150e12 0x5944528b4f0936 0x176429b84e90a02 0x170c03785d10b36))) (q (q (w 0x164c46488b30662 0x1f7413388d70b2a 0x24403385ff0bfa 0x1c245794407804a) (w 0xb944528b4f068e 0x13e4409812b0316 0x22cc133840703ce 0x1f7446b85370b2a)) (q (w 0x24403385ff0bfa 0x2ed427c4407804a 0x2f7402e442783ce 0xedc3c1867713aa) (w 0x72c0848569075e 0x94c1a383910726 0x6941728071114a 0x109c09d818b0866)))) (q (q (q (w 0x79c27c84f71026 0x14dc435883f101a 0x17f43ee81730bb2 0x13b209dc3310bfe) (w 0xedc4528bdd12d6 0x59437b87030f06 0x188c38f8ca50f46 0x175424d8b4f00de)) (q (w 0x232409d87ab04a6 0x21ac41f880d04ce 0x14dc2ca85931166 0x17f43ee817311ae) (w 0x9404880670bfe 0x1754649413b880e 0x32c20b2c7ab09de 0x170c0df86591366))) (q (q (w 0xb640e081ab03b2 0x275438182cb17ba 0x15a43c1878b13a2 0xd1c1c883930396) (w 0x20341988661114a 0x14dc459886b107e 0x17f43ee81730bb2 0x1ebc0d288c90bfe)) (q (w 0x129c25787af02ca 0x4ec3128629095a 0x2442ca88d700ce 0x1aec5304067804a) (w 0x3dc441813b822a 0x21ac41f8d2d01ae 0x8d4614874284cf 0x252c1e9899d175a))))) (q (q (q (q (w 0xedc34386d1103a 0x31a424d8791075e 0x203413388c9169e 0x235c29b8593107e) (w 0x13a428088db0b8a 0x7d41a386e684cf 0x17642c98267114a 0x14342808091184e)) (q (w 0x9445980670a1e 0xd2c5ee8c5883eb 0x186430b825b15e6 0x1bc438687a112ae) (w 0x1e5c3c7827b0b66 0x11fc40e86090f22 0x13e427b812b0846 0x235c41f880d03ea))) (q (q (w 0x236c2e280910bb2 0x7d601280671166 0x7c464c825104d5 0x129c24c822484a3) (w 0xa345e38c28844b 0x1d1c1e981cb11da 0x1a1c1a4834b0eea 0x171429b823d0d1a)) (q (w 0x23240d28225047b 0x7d424c84a713ba 0x20fc406806711b6 0x9445988d710d6) (w 0x214427f40258122 0x21642ce406789ee 0x23b2048c6630cce 0xf4c0f589370192)))) (q (q (q (w 0xebc2b4856b15ea 0x188c6528933076e 0x32629b849b0d9a 0x1344267809d00cd) (w 0x17f442441f5894e 0x99e1da88c0844b 0x11cc2e682a501bd 0x18e433380910cc6)) (q (w 0x28542b4426b83ea 0x2c442ed88dc85cb 0x198c538859c87a7 0x1d3c44244078cce) (w 0x10fc03344739196 0xf2262c3e107ba 0x2742a884d7140a 0x79c25384f70c56))) (q (q (w 0x13dc04e8c0a89db 0x92277c4a709f2 0x5d2135c4a704d6 0xd1c0544555838e) (w 0x16ac1b582248153 0x3392112c6670cc6 0x147445346058196 0x1b9e4cd89de8d8b)) (q (w 0x2b72385c5c51401 0x1434671471b8b8a 0x2b3a036c43f00da 0x280c460474396ae) (w 0x31045cb8cc68e8b 0x225c60b877a8e9f 0x14dc5bd477b9182 0x1e7e64584b88f1b))))))) (q (q (q (q (q (q (w 0x1b2405cb97115d 0x10415f8abb0aa2 0x19c267839b08fa 0x129c69684d901f6) (w 0x214601285970e9e 0x24de29b8a031a9d 0x1f543e985b31ac1 0x1ff442d882f1672)) (q (w 0x173c1da851d1156 0x178c49b8d4f0ba2 0x12441fc49378a6e 0x24dc46588c1076a) (w 0x21442c88aed0a6e 0x3446774939804a 0x24cc4c787d70982 0x35dc0ec89f10f06))) (q (q (w 0xed450185c30ca6 0x21e2260c5e30a6e 0x22a44cdcce70d92 0x130602884c1136b) (w 0x2806068819f13c1 0x293e1da8a158922 0x1b22553c8c1110a 0x22bc572c87f199e)) (q (w 0x1eac260caa70982 0x7d431c87f30a02 0x164449c84a7185a 0x2146012885105ee) (w 0x246c39e852d18dd 0x229c1e58491169a 0x22d446588c1182e 0x16445768939926e)))) (q (q (q (w 0x2bb642880250e9e 0x230444b8a091109 0x2264681880a965b 0x21446208b971112) (w 0x18e426e84c09017 0x7d428087ab0c7e 0x2bb4405859109de 0x150a260c851004a)) (q (w 0x288c3a1480b81f6 0x1d0e33586670ca2 0x642578ab709fd 0x191408f84e290a3) (w 0x28f42568256823f 0x17f4364890e84af 0xdac1528345044a 0x7644d442258cce))) (q (q (w 0x307c27f84991206 0x214605f88509207 0x26a64468a99118d 0x2b644818be910fd) (w 0x1d0c28688510dde 0x199c1a2859d08fe 0x19ac2cb8b8b044a 0x942608a450bb2)) (q (w 0x2b642ec8903133e 0x14344288c1f0dde 0x8942ce847f0e86 0x199c52285971716) (w 0x240e26080250cd6 0x28f4481863f0831 0x214460f84ff095a 0x11fc23d87430a1a))))) (q (q (q (q (w 0x24b402782250b3a 0x165c333836b1716 0x13040128a450cd6 0x146c4c78c1a8833) (w 0x72e0e589f50f06 0x71c57a895d0595 0xe4460a80d30396 0x221c44689038726)) (q (w 0x33843f6881f1096 0x2a3c4ec8cfa92bb 0x2e1a4aec95d133f 0xcbc4ae88890f92) (w 0x143c3d587f704a6 0x101c1a285d90a02 0x199c152836d02e6 0x1064522859715b2))) (q (q (w 0x257601284c10cd6 0x291432885ad09f5 0x6344ae89d98cd6 0x199c52282a506da) (w 0x13043358419080e 0xed43cf4419804a 0xa0c1398c4492bb 0x1fdc5b7802d0022)) (q (w 0xa942fe8c250d0a 0x2772139c7ab0a1e 0x13fc312862904a2 0x1674428847f183e) (w 0xa9428687ab04e6 0x19ac333836b148a 0x175a128c02505ee 0x12b44d982770cc2)))) (q (q (q (w 0x19543128629095e 0x291412887f30ca2 0x942c8826b0cd6 0x9ce24d899084a3) (w 0x20ac42b89031135 0x359a141c9910ff2 0xe443a883c90dee 0x124425c85cf1236)) (q (w 0x22dc44e83b51406 0xa0c3fe885b105e 0x1cd46a343c98a6e 0x173c0e384771792) (w 0xed450184910d06 0x1ff442d882f116e 0x82429b83c90936 0x138c083832f04a6))) (q (q (w 0x126c43d46618c8a 0x198417d8be90792 0x10021e4c32f04a6 0x47c3a68043145e) (w 0x21fc0618ad705f6 0x158c60a83b50922 0xf2445088c51176 0x143c3d587f7065e)) (q (w 0x6240c689d90a02 0x101c1b687bf02e6 0x10642c8826b04a2 0x199c15283450bb2) (w 0x942608a450cd6 0x22ac364887a804b 0x9ae29b895c84a3 0x13741e4c2fb0c8d)))))) (q (q (q (q (q (w 0x130626f86468833 0x13fa330cbdf0fa9 0x37c0c6818f0d2e 0x1bfa06fc4a709b2) (w 0x29c433446978772 0x214662c85328f7f 0x2462112c2250cc5 0x2f1a481c135055e)) (q (w 0x146c1c188ed0566 0xd2c1a489d50e26 0x3443648a49182a 0x240a1a5c331033e) (w 0x240e60a837b0196 0x13241d380431599 0x273c3758ad70222 0x2a7437d8701131e))) (q (q (w 0x246624d819f01c2 0x1112324c2fb0c91 0xad43d9444581a2 0x17342ff80de8f67) (w 0x24633180910cce 0x226206fc6c910e9 0x246e45588770ac6 0x2bd2203c66b080d)) (q (w 0xe440e581c71abe 0x211c40d80d30a6e 0x11141c98c1510fe 0x94406f81cb821e) (w 0x9440e588988723 0x126c14141cb8722 0xe44670888c8723 0x2c4c1414391933e)))) (q (q (q (w 0x137c1c888af1156 0x94c19781cb05f6 0x140428787ab0fee 0xdb40b9818d13b2) (w 0xd142ec862d080e 0x190c5228667054a 0x9433586410122 0x1d0c28782568397)) (q (w 0x11ec20d8a4508fe 0x1904048859d09c6 0x9432189a71706 0x29140e5836b125a) (w 0x2e0c112866b0cce 0x24633580250396 0x72e455851d1169 0x2d6c25d80d11109))) (q (q (w 0x1c7c34687d30e8e 0x72c69282510936 0x35c21185a8844b 0xf0460584d709fe) (w 0x1e3c3458b1513ee 0x1f4c3ed86bd15f6 0x2446928b390faa 0x280a12bcb11094e)) (q (w 0x22c445482838b8a 0x2a9c58882570723 0x2644460425789b2 0x101e46588d9182e) (w 0x24437782570449 0x133c26281f484af 0x894253825709a2 0x143428080910dde))))) (q (q (q (q (w 0x171428f80c8844b 0x21bc46e88a707a6 0x236445a88111086 0x11c424f40c99196) (w 0x22744b08a8d17b2 0x23143fe885b118e 0x1e3c3ea8afb0936 0x2ce43ed868b0fa6)) (q (w 0x2ce43ea86cf1622 0x331c12bcb110dde 0x335c17d89b90192 0x94c0488025044a) (w 0xd2c44240c98f56 0x232c408884310de 0x2ce43308250844b 0x2c443778471869a))) (q (q (w 0x21e2262c1cb044a 0x1fa440d8881154a 0x1f4c3788a49108e 0x1bbc1988b390faa) (w 0x2a9c58883911622 0xbdc32384c509b2 0x1eac1298501004a 0x335c04886ef0192)) (q (w 0x24dc46243918122 0x16a424d895c8b53 0x191c26f84071a9e 0x1bbc1c88c2d05f2) (w 0x3242808091004a 0x89611288b48193 0xd0a1c8c4570bad 0xd0e1c8865902d2)))) (q (q (q (w 0x2612262c0910989 0x134426b808b09b2 0xd0c03587990296 0x129c27c84f7017e) (w 0x135a05fc0c9098a 0x240a064c4d10ff6 0x55c3b0830d0a5a 0x147c3a387110e1a)) (q (w 0xcc434686230a36 0x305c5c888a70a7e 0x22d4421886f11ba 0x95c0a5c8cb11b2) (w 0x52c66384e90122 0x1f4a0a5c09109d2 0xabc265425784fa 0x147c3d183bd056a))) (q (q (w 0x12441728afb0a36 0x176c29f83cb142e 0x210c43788dd1182 0x2bca13ec8cb11b2) (w 0xb961a68b39170a 0x244083893704f9 0xbe4012864709be 0x95a1a1c0bf0296)) (q (w 0x22bc4628b390936 0x137c13e8b110686 0x52c17c80250c8e 0x52e04880bf020e) (w 0x95e46a82831175 0x52c4dc82fb19ad 0x2fe0488025017e 0x287a0a5c2fb0981))))))))) (q (q (q (q (q (q (q (q (w 0x79c06b895b1822 0x2d34280884d0e66 0x101c49c8537076a 0x23641e582fb182e) (w 0x52c46084911196 0x9405f8c41044a 0x14dc23842258122 0x21fa13eccc70bc6)) (q (w 0x20dc43188c50696 0x89413e88af100a 0x9f40a5874e84fb 0x2baa13ec091004a) (w 0x896112827d126e 0x34742db80b91575 0x193c32581d104f2 0x88c10f84f90f56))) (q (q (w 0x269c08b82fd0102 0xf742288a4317d6 0x133c323864100ce 0x2e625384d909a2) (w 0x2e440f38c1109d9 0x22d45538ad30a02 0x89405c81f509ba 0x2460488025017e)) (q (w 0x256464788f708ed 0x1f543e985b31326 0x17441da865f131a 0x178c29b8a030b9e) (w 0x87e5e3881483a3 0x2444cd834d03a1 0x89405c81f509ba 0x137457280bf004a)))) (q (q (q (w 0x2fc11280b903ea 0x3220e8c091004a 0x13dc27c865902ce 0x280c4f085c30a02) (w 0x12440cf80d1076a 0x21dc45485e30a6e 0x137404881d1115e 0x89425380b903ea)) (q (w 0x2b0a048c025017e 0x7ac58d40b98dde 0x17140d540bf8bde 0x32646b886b107e) (w 0xc61485010479 0x21ac41f880d0192 0x14fc34687470eea 0x1d1c12c849b11ae))) (q (q (w 0x235c46d853f0d1a 0xe04888c90936 0x2bec357896b0851 0x146c214416787a2) (w 0x179447641d18d56 0x15bc2b482d70447 0x1c545ec81d10f12 0x1cfc48683d102ce)) (q (w 0x59e1988a5f1226 0x59c2e785090dd9 0xb2c0e781c70516 0x59e198849b059a) (w 0x7462f382d70ad5 0x2f642e88a5f0d46 0x1c4c0d5896b1662 0x27544948933133a))))) (q (q (q (q (w 0x126c0b386f30dea 0xee460141678662 0x300a112c1cf0ab2 0x8944ab85d103a2) (w 0x1c4c4b584bd17b2 0x27544948933133a 0x32c16686f30dea 0x21ac41f880d02ce)) (q (w 0xcc4464849b11ae 0x30520b3c59b09d2 0x59a112c0d30a16 0xcc400182250a6e) (w 0xe04888d71192 0x297c2f282ab1219 0x6ac0e385cf1802 0x216c3fe81d1124a))) (q (q (w 0x1a2406980cb105e 0x1f0c49989d10662 0x298c3e3868b17b2 0x59e31787bd13aa) (w 0x98453d852f0c3d 0x14bc1c041d184b6 0x6160c28cc8847b 0x10da12dc4431759)) (q (w 0x18944164261811a 0xa2e2218d3284fb 0x2b02155c3051a49 0x30940f342d78a9a) (w 0xef62b283d28687 0xcda1e9c5ff08d9 0x6c10143378942 0x101e2568caa8407)))) (q (q (q (w 0x2c721edcbaf07b5 0x841fd44378a9a 0x11b60c58b9287f7 0x202a080c6270201) (w 0x251c5a344718582 0xf5e01383d688ef 0x2ae21acc47506b1 0x39e16d80e701ca)) (q (w 0x3e2260c2c11061 0x2541fd40f98582 0x406162810087f7 0x22ca00bc01708e1) (w 0x255a001c0910006 0x12ea238c5d1039e 0x244c5e384c581a6 0x12ea265cb3108e2))) (q (q (w 0x109a276c0d30a16 0x15660f387af095e 0x16a600c801b058d 0x21ca2dbcc290355) (w 0x175e1988a49108a 0x1dc22f7c5911375 0x198600880150026 0x2212355c5db0505)) (q (w 0xa5410346af9492 0xb2a117c22f0456 0x153c22746ed8366 0x153c21d85c0889f) (w 0xf4e2ff824907a6 0xf22386c43b0819 0x1cfe26f83c98b22 0xf4c162814917b5)))))) (q (q (q (q (q (w 0x256c659891087a7 0x293414587470b46 0x1b9439080d309da 0x14dc24d88ed18b2) (w 0x147c145c4890bb6 0x186430b82b3055e 0x8e611c86508b47 0x316419e848b0ccd)) (q (w 0x2d04423448b8a3e 0x30a406d86151096 0x12dc509474394aa 0x31e42ae87430a02) (w 0x13b43358b0f0ab6 0x2d0443f47438936 0x31ec44888bb0896 0x20dc43188d51666))) (q (q (w 0x264c3ab89b70e86 0x16cc3a586bd0de2 0x158a3a1c6ef0cd6 0x1764522474f97ca) (w 0xa2a3ccc7e30eaf 0x186430b82b3055e 0x220440d87af8bb6 0x1f8e4db8a55108e)) (q (w 0x1fee2ed828b0c2d 0x14ca405c8471102 0x11c4405819f0916 0x24a41dc8d3b13f2) (w 0x1f8c3a3874d12b6 0x1ebc45e448b8a3e 0x2d043fc882b10ae 0x1ebe139851f0916)))) (q (q (q (w 0x21d43f4819b1015 0x2acc4f38c6a8337 0x66e6ac819b033e 0xe401a80371691) (w 0xacc157819a8fc7 0x66e2f78b4102f2 0x22f42ed852b0c2d 0x1fe615786188fd3)) (q (w 0x1954197819b0fd1 0x1ebc28085090a16 0x66e24d87e30cd6 0xad43f687fb1125) (w 0x35640bc82b3055e 0x185c2ed88928f5f 0xdcc3f647e993be 0x33fa1b9c0270fe2))) (q (q (w 0xdcc1568c590d2e 0x2e2c3d7833b067a 0x126c3f1851f0916 0x14ac3f442ad8fd2) (w 0x22f42ed8a9886e7 0x66c1b982ad1116 0x21fa0cdc66b0f32 0x17bc5a088a10e9e)) (q (w 0x22ec3ab8282855b 0x6ea156c66b055a 0x123c19d833d0a3e 0x277c0bc85e10bbe) (w 0xab444882b51532 0x1e443d1819b11aa 0xc143a187150ed6 0x112a0cdc6ef0cd6))))) (q (q (q (q (w 0xab63a586bd0de2 0x298408981811481 0x67c06881150d76 0x3164197819486e7) (w 0xdcc280850b0caa 0x185c15982af0912 0xab438a87a30c32 0x2d0444e887b033e)) (q (w 0x22dc4d48a990bde 0x231446386ab04d2 0x66c3fe885b105e 0x2fea0cac6ef0cd6) (w 0x13a40ca419b95e2 0x19ac11c82df0b86 0x285a0cac62d0006 0x122e2ed84910f02))) (q (q (w 0x2212247ccaf161d 0x2b2234bc86f055a 0x147434b4743857a 0x1f8c2d989f90e7e) (w 0xfd410485370936 0x23742e285a28f03 0x14dc24d87e31022 0x1e8c1de8c7f0f22)) (q (w 0xabc1b945a38a3a 0xdce30b86190a56 0x44c2958aef0d75 0x1a44157804b0c3a) (w 0x34452f89130d46 0x1e6628f851b033e 0x1e64285833d030d 0x1f8c5e783730ba2)))) (q (q (q (w 0x146c0cf85370936 0x27444c784ca830f 0x12c08986bb0f33 0x179c47686a30d1e) (w 0x67c28d851f030e 0x2044437888501a2 0x82429b849b0fc6 0x1dac3d1873f0a3a)) (q (w 0x6541fa87810e2a 0xf2e1e58b4c830f 0x132c5508731166d 0x1ccc4e8898f12b6) (w 0xf2c28d851f0e6a 0x1f8c408886f1182 0x1474398c5370936 0xde20c3c195030e))) (q (q (w 0x2ba4265821701a2 0x16cc3a586dd0de2 0x1eaa1bcc1cd0936 0xd1432c8abf01d6) (w 0x14bc1c18381065e 0xad4247861d0b86 0x126c6408b0e81d7 0x34dc48947338a6e)) (q (w 0x173c2e8860f178e 0x3ac2f388ed0e66 0x1e8c2d1851b0a3e 0xad41bc87150ed6) (w 0x13a4408886f112e 0x14dc24d87e3060a 0xde6604884a81d7 0x147439883f501d5))))))) (q (q (q (q (q (q (w 0x6543168003030e 0x61e0e3895881d7 0x654075851d11b1 0x1ff4156887a81d7) (w 0x16440a5882f10b6 0x1220a5c8b70412 0xb4c48986911606 0x73415a8c73042e)) (q (w 0x1bc4238814b111a 0x216c3fe85b30dba 0x13f400e414b918a 0x31641aa8380803b) (w 0x187430c852f0ba2 0x20bc42d87fd0d6a 0x148c46285e3179e 0xdca169c8cb0a42))) (q (q (w 0x14cc39f887b02ee 0xb4c0ce850b067a 0x23142f1882f10b6 0x8243d1876b0e2a) (w 0x232c45b814b0a42 0x10cc05d801c82ef 0x764d187b90f56 0x113c00e83450479)) (q (w 0x187444e85c3057a 0x223415a83f7091e 0x1c543d181771352 0x178c31680030296) (w 0x3ac46281951196 0x24340628046803b 0x196452f8691065e 0x2a54280850b178e)))) (q (q (q (w 0x2d3420081c7078a 0x1d2c378899312b2 0xed424885370b66 0x23b469c86b48177) (w 0x187415785230a42 0x2ea0a5c76b0f46 0x17440a585b314ba 0x124450185c30b9e)) (q (w 0x232c29b85e3003a 0x1ff442d882f118a 0xe0200ec19501d6 0x150205dc6b50d16) (w 0x1ad430e40eb87a2 0x4de365813682ef 0xe020bbc49102ed 0x31620cac34f055e))) (q (q (w 0x32dc127423d867a 0x17045d7800a849f 0x247c3d487588017 0xb4e01680150e92) (w 0xcbc2988a110cb1 0xdce280837b0702 0x22121e8c4f30651 0x294a1abc89706ae)) (q (w 0xf4463245319916 0x1a143258cbe87a3 0x1f7c2a0c43b0646 0x168e25382c3058a) (w 0x52426989b107e1 0x113c2a887df01e2 0x191c2c885a31576 0xbec26e84a71776))))) (q (q (q (q (w 0xf401f82ee8c1f 0x26c402f82ee8e63 0x84c0a480fb06c2 0xbdc22785510e62) (w 0x8b2109c2bd01b2 0x1834438843919ba 0x75403585d518ca 0x1364028822f0526)) (q (w 0xb0c2d186390c7a 0x84e10984a70c56 0xfc0428639146d 0x1934585422f8fbe) (w 0x1254235864f128e 0x129c11781491362 0x133a117c5510a9e 0x1f7c0a489b101da))) (q (q (w 0x1441dd822f0c7a 0x84c2a8854f094e 0x10cc27e422f803a 0x11ac27ec64f128e) (w 0x8bc26c87df0c1b 0x129c109854f0aa2 0xb7c11c4213803a 0x1902109c213045f)) (q (w 0x84a16fc4d90b22 0x3512109c01d0c1e 0x168c55d844f0aa2 0x113e11784dd094e) (w 0x1d6c3ae80dd07ed 0x150416282c30f52 0x8bc253862b165a 0xbbc648444f889e)))) (q (q (q (w 0x21404180dd0c7a 0x1e9c3ae8087007a 0x189c3ef803f0eb6 0x129c30685510a9e) (w 0x13642d140dd845e 0x8bc06e862b089e 0x37600e8213094e 0x8b2109c0f71465)) (q (w 0x27427b444f8532 0x75a2a0c4a7099e 0x20427f427584ea 0x133c268839b0b47) (w 0x298443a460d894e 0x18f64f28a608c1f 0x13fc15b831f0431 0x14343d584770c96))) (q (q (w 0xe6c1f380f50e92 0x1f7c26784d10a82 0x237210cc4a70586 0x1bbc46c88c10d56) (w 0x129c10c862a856f 0x26e42c88c2d1776 0xc9210cc01d05f6 0x3d4327808d06e2)) (q (w 0x133c268854107e2 0x171445143e7894e 0x2284355889a88ef 0x154c0de83e68c9b) (w 0x11944a343e78c4e 0xe7c26744658cb2 0x7a4253821907ce 0x26e42c88c2d1776)))))) (q (q (q (q (q (w 0x86606e801d05f6 0xf9e377864d1145 0x35c16d8b110cf1 0x221a326c35309a2) (w 0x193433cc8a31532 0xef454c464d9622 0x193446c889711ba 0x742538219185a)) (q (w 0x3444f0421981ba 0xc44408ba7076a 0x2bf40b0464d917a 0xd1432682570e63) (w 0xe7c28087df040a 0x129c5b585410782 0x181a326cb110dde 0xada303c2bd06be))) (q (q (w 0xbdc32385910c9a 0x129c3d6821901ba 0xb8c192464d803a 0x150432086470c9e) (w 0x129c26882bd0b2e 0xc9413782ba85c7 0xb8c1f08d131a1e 0xe7c3ef81b9037a)) (q (w 0x129c3d682bd16d6 0x10741cc83ce8373 0x7432681b884df 0x1f3a0dcc0dd03d2) (w 0x3fc27f84f90116 0x129c268860d0102 0x218c225887e8577 0xaea171c805106e)))) (q (q (q (w 0x37400e82190372 0x120c28684968373 0x13cc3f9421989ee 0x6f451b832b0c72) (w 0xe8c4a3808703e2 0x3f43a482190856 0x137426c805109ae 0x181c25387ad057a)) (q (w 0x7c404341bd85ee 0x1334076839f0e86 0x129c3d681bd09b2 0x9941038824837b) (w 0x63c19483970526 0x302c26b80ff0112 0x99626e84d900a2 0xc60188ba70a65))) (q (q (w 0x273401883530e61 0x1bbc58882570ad2 0xf04132403187ce 0x14343d58031128e) (w 0x129c54b84ef0a02 0xc600e84d909ba 0x222a12bc6ef04ad 0x9962e286ab15ba)) (q (w 0x2e9c1da85ed0751 0xa4e45e88811126 0xa4c3558a991115 0x2c4412b86ef1622) (w 0xadc26e81e9037a 0x129c54b81b909b2 0x222a0dec0dd003a 0xc41fb82930d56))))) (q (q (q (q (w 0x2c4412b81bd07ce 0x6e426e84d9056e 0x7425386ef152e 0x1f3c27c403181ba) (w 0xc404840dd89fe 0x6e617b8cd88063 0x5b20dec02d146d 0x2e445694017802e)) (q (w 0x1062149c8b503d3 0x116424942b78b22 0x168a15dc41f083a 0x129c26784d1013a) (w 0xe661618bbe872f 0xe7e2538c0b09fd 0x3362163c2c71575 0x28243b143a389b2))) (q (q (w 0x135a1e7c75b0ee2 0x24521fbc041007a 0x1076404883b10ce 0x1674496847f073d) (w 0x8bc3338cdb06c6 0xc4048866b148a 0x22c386401d803a 0x111444240318112)) (q (w 0x8ec47d80848123 0x229a1cfc44d048a 0x107e46580918122 0x11161cf87b109f1) (w 0x11660f185e30da9 0x1de224bc2c513fd 0x14fc2d044cd8a6e 0x164417d835089df)))) (q (q (q (w 0xfbc01f858486a3 0x160c24085848a83 0x348c3d689fa8b47 0x17b628687ab128e) (w 0x181e23f847d0b01 0x16341f789490a81 0x161418985808c1b 0x1c361cd81470c9b)) (q (w 0x183425684f709f2 0xc8a306c58d089a 0x2d3445e43238d0a 0x231c28e88dc8e63) (w 0x280a3acc5c50e67 0x226c451875b8a72 0xa0c6a787448ebb 0x17643ac87330a72))) (q (q (w 0x163420681f70b06 0x24f43054733803a 0x1eac1cd84f30b02 0x150419187330eb3) (w 0x348c31582c3058a 0x1634306850f0f56 0x17741414541803a 0x14d403f87a70ee2)) (q (w 0x1132306c54d0a96 0x15243068adf0a1a 0x2dc22a0c01d0a82 0x175432c473385ee) (w 0xc6631589bd0632 0x174c219821d0cb1 0x87618c86290f72 0x13dc27c870d0201)))))))) (q (q (q (q (q (w 0x1b1444e43198c56 0x1ad438a83828ba7 0x147c28d852d0d2e 0x1474408884310de) (w 0xd4c5f446978a16 0x174c34b88cb10f6 0x14745e1887a8d2f 0xcbc220869708e6)) (q (w 0x32640e0835100e2 0x9f414c8141064a 0x160c3058445073e 0x18a42568c0503e6) (w 0x113410e83190932 0x15041fa858d0412 0xf421a8c01d0e66 0x1eac28786850486))) (q (q (w 0x10321e8c50d128e 0xf7c3ac858503ee 0x348c31583d10202 0x742c683510f56) (w 0x114420d43518a82 0x13dc60e80410076 0xec20d4473889a 0x28f42498adf0082)) (q (w 0x15342a484730a1a 0x15041a886250a96 0x26a21a8c01d0b1a 0x2cb22a0cb2d0a3a) (w 0x15062a0800f0bba 0x2ab431d80d5024a 0x13e418c86390282 0x113400e87ad0fe6)))) (q (q (q (w 0x6d4543412580a6 0x119234bc5891942 0x111413e84f504ea 0xeec60286970c16) (w 0x49431484ad07de 0x8742268351092a 0x2a1c4834125803a 0x7f62c181fd036a)) (q (w 0x9f4192833f03ad 0x30140fe860b073e 0x162c18c8629095a 0x74226821d024a) (w 0x14e43a2412586a2 0x75e4d4851d11ba 0x22f41da87eb1699 0x177429c877a83fb))) (q (q (w 0x9e42e181d703fa 0x7f611d8501052a 0xa6413c85c303ad 0x8ec0fe85830bb2) (w 0x1d64101840d0782 0x74c3d6850d128e 0x348c315810106a2 0x4941e8801d0f56)) (q (w 0x75e3058b9c83a7 0xf441d284f3127a 0x15020fec7ab1a46 0x194c10ec6390242) (w 0x2ab40d082a704e2 0x103427f80890476 0x7f42be85790736 0x1eb402983bf03a6))))) (q (q (q (q (w 0x2b7c1a8894701aa 0x404161850f0a1a 0x743d58d230c56 0x80a0e9c12507a2) (w 0x4040e9858b07be 0xf4469187ad0c56 0xd4400e81250f56 0x10422888e0824b)) (q (w 0x113427b8c1d0c1a 0x15242a6854b0c4a 0x10447041d3803a 0x28f42498adf0c1a) (w 0x15342a481d30a1a 0x741a881250a96 0x1604151860a824b 0x1f94043423b8b0a))) (q (q (w 0x9c622685f903ce 0x225a13cca590cf1 0xa5646e827d9532 0x259c0ec85d904f2) (w 0x252413885a30b02 0x742268125010e 0xbac23f8d068533 0xa8e0ff82d7148e)) (q (w 0x221213cc5dd04f1 0xa9e4608897001a 0x18e4090800f04f2 0x354241845d0ca2) (w 0x251c1a0842b0342 0x12642c481d91642 0xa644a480530c56 0x40404382a3020a)))) (q (q (w 0x22c226801d04e2 0xc6c39c4319824a 0x87432a431b867e 0x50459a81a10636) (w 0xc642bd847f09f6 0x41414c894900a6 0x9c408080870546 0x494045844d003a)) (q (w 0x2d9c6708892843b 0x734341429984f2 0x237444b83b50a72 0x7fc19782991182) (w 0x168c0ec81f31642 0x533 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11275329595),(1,1035948325181276280),(4,529900603504439915668638515355),(5,4827795385799951104115667908264098),(6,45084876021785),(7,8634040106778765754474),(8,113261375897747),(9,113261375938718),(10,113262785314974),(11,4665489063923407512143168527319176),(14,16711991515),(15,10330568524683647590420),(18,128108541468858),(20,1148520721666203814),(21,2793753),(22,113261375971486),(23,45084876021780),(24,1058466322043068575),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,13423018121),(41,13423149193),(46,14610163604140780027908),(47,113262516822174),(48,8781690634858308944030),(49,71939646596776409353797790),(50,1540278906820091926),(51,986403780672569495),(52,71335294362929935181734050),(54,579422134822742233694806163607),(55,129758010237125),(56,13691617436),(61,14942214005766452543494),(62,1035941175671111782),(63,127008827916394),(64,100065961246871),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,9408807852129016660127),(72,76773504844988201302474812),(77,103915862737067),(78,126457461932231),(79,102266125508775),(80,20670881851),(84,52178486636574304610812633008891363332),(85,8121049124),(86,1825610005947136739023415943413764),(87,15384953866938338148371),(88,229255422902340),(89,3959873561),(90,1148521271623344298),(92,128658296479831),(93,71946047487993281953520197660617785348),(94,199018786119754),(95,1612347497383387183),(98,169328817414163),(99,486442641329299481),(100,107603548566656448660209682),(102,6896289163977934963549565339353092),(103,1261025489796145174),(106,10470203538),(108,1017933926738911415),(109,2545817330752501710854),(110,8634062630277011226778),(111,819738699226374198),(113,963211045192985778154459234310),(115,6287802019077125185725624316198916),(116,1071983718196175011),(117,1612349146651091011),(118,1035952722691031239),(124,1148518521434792083),(127,819742003801809042),(128,9371999958763870576819),(129,963870386017198226),(130,963870386419851410),(132,495455339551440964),(133,11806880069859118907424),(135,10201530373),(138,15385071002864545038342),(143,5192913417359302623669843194445960),(146,76775977010483639914840251),(147,7969853728537095381128),(150,65798368007487139863547262943834980356),(151,9187550532427431878822),(152,1062180362358285082164988190740),(153,7018411948854286449054533474811925),(155,14757800614821955338267),(157,32644797573219082974658566),(159,990912328638898323),(165,8518926503552091925399527760117764),(166,1148547113099509926),(168,27984732180),(171,1531399801005391901),(172,175926021586973),(173,186922815856717),(174,186922815692829),(175,66525956964381),(176,1612358492768493638),(177,126033911165968225795260436),(178,1058467423165505699),(179,7895751455734026125371),(182,7969822186296669520008),(183,121510666272957),(184,207262103068720),(186,435579043755315770397467999636953747382290),(187,61146719064304150249773517953772339204),(188,111232982473814757773639728),(189,13577857590521580322922),(194,102266595188891),(195,195719647010851),(202,175925551816736),(204,199018987479114),(205,1053968771340230803),(208,10805821596),(209,10805805208),(213,107598382906308073802039302),(214,15385025933329542971427),(217,310768716663095302),(220,1121515067961434281),(221,569483248557709473859642834972),(222,70125298424964860758704264),(225,8523309097),(226,2029326516585909895176),(228,12544605708823734927414),(229,139652339548218),(232,202331614715941),(233,76775977046515736341078184),(234,11544076450),(235,345768261759703081521935537473726182703266),(240,1612358492499599401),(243,129207382008003),(244,9371783759040902840379),(246,10846928735012546469922),(247,10847144907794660253730),(250,8486488680986473726138),(254,1557201814726176759597004626540398832778696416657000546466),(256,69823399128553068216696982),(257,70126220825230486764150952),(258,855785096552456355),(259,1035927981531652258),(261,93700385060214147364929591),(262,1153051812507123899),(263,235302669836370),(265,64986552030362042941857945),(266,162730472685576),(268,71939166886844455437533382),(270,345768261597411614624480546471747283042491),(271,314464880381691895224568168452),(273,118478825963314075041660934),(274,5838962717),(279,140753260732603),(284,140753327841467),(285,76775423666717570975252678),(286,24482998557163007481266180),(288,8633995072433504403602),(291,8781713157804248031390),(294,860289794953273506),(295,579413369261873683508621492378),(296,963872585039921214),(299,1053968770064564326),(300,22817726493),(301,1486237360290619461),(304,932356736383549611),(306,111228554858840585612877922),(307,139651399532613),(308,1035945569489346646),(309,56631023517769),(311,8560311686077391356040),(312,71032915289033846264676539),(313,56631023558729),(314,15906177189),(316,8633895973995752022054),(318,1144006672785457259),(321,60480320979017),(325,270890425798740933478381124006334184239800222201462788),(326,23891632173),(328,27985199123),(329,1144016572148547710),(330,1144042959487877230),(332,42207735524492335488934946612232806563),(337,2776757234682309789950729334833779019122761874),(339,9371846801739104632914),(341,139650191056955),(342,127242099025744064877215748),(344,11807249306751695396872),(347,1121514518205505689),(348,11879694508),(349,8560262140983932141704),(355,68312389450507019835687058),(361,9408767321931125080118),(363,1071983718196240547),(367,1153058408234557609),(368,8670956106328527184019),(369,841892324333381506139230371880),(370,69826370822170),(371,990912328102273183),(387,1117021361723490364),(393,131405465313438),(395,140204444549336),(397,559606026401852692154071408795),(401,8670956110176817930396),(411,238046012424211),(412,986399931912011934),(417,1058466322043101370),(421,3209999194948445978628),(427,9371702677753190645842),(428,52178446091565764565927266608534913030),(429,210015244214319),(430,66526292525078),(439,139651869827258),(441,13578244850610369708080),(443,1697917538832875583),(444,19865600017),(447,24696946767),(454,202317522083888),(456,130307833028780),(457,391847256468676627),(458,24764047401),(459,69521315274641192764489880),(460,129206710657187),(462,574474002033287802400930152614),(463,990912327095541931),(464,8634067138824441004186),(465,1121514518205628585),(468,202317522083881),(469,70124745022643199228035208),(470,8121049156),(473,120410953269398),(476,233653469503535),(477,13423386818),(478,139653681111143),(479,13691846853),(481,1121523315305283753),(484,1121515067961319577),(485,180326819881033),(487,7379571420181380137106),(488,8670987649670008258747),(489,1148547112294113455),(490,12027664488512367419458),(491,102762089260004145623072774),(492,12027736550504854511682),(493,68312389414486470093455506),(499,1053968770065154102),(503,963883583378350274),(504,1035941177416278210),(505,1035945575865442498),(507,968389381626019986),(508,3800470679781775056964),(509,342297763620593673),(513,1071985918763294931),(515,66196474077746041871122582),(519,176478864670761),(522,762599174271021207958375759878),(524,1121523864993865881),(526,579387977797812130688010534940),(527,76774685571731203803299900),(530,1896059428487593992),(531,8670960626972128198815),(538,140203705950383),(539,1071983719001669795),(542,119860459299015),(547,1058466322244468931),(548,589329282504743889796995547298),(549,6896781920933231622719789766590468),(550,120960977428627),(551,72241877839982844467003528),(552,1712331),(553,1261136548725604374),(556,572013781686083625),(559,990912328437612690),(562,8707854109071696756923),(565,8670992152168043602067),(566,534854781365651207139991150728),(568,23891599405),(569,4746658317931719994226535074062498),(571,128655075156022),(572,963885232645791938),(579,153933775577096),(581,486447590541025353),(583,60480388128809),(585,14027440332),(587,986392784549527699),(591,255040736181485135105280311300),(594,170427993677846),(601,15348663965057452326967),(608,968378385771577491),(610,186923151409181),(613,118790097390198301273489412),(614,187473981136964),(626,9150562459340311437449),(629,27716804690),(630,22817685533),(631,13355938164705535516714),(638,9482684920208349946003),(642,186923084300365),(659,945867535265775798),(664,53882244448281),(672,9371999949418424238232),(673,69520023853916902279889046),(682,435579043755315770397467999638603014823954),(684,74962071776733977738731640),(688,175942530482221),(689,47832917008409),(703,77077839584549566758051999),(718,1076488969238724799),(721,1044962122311262374),(724,107214867447987),(725,1153061708111470767),(729,3449189),(731,881516070650818640470322839558),(741,23891632205),(742,140754603040975),(745,139652339515446),(747,169336066211899),(758,559615698989055283546306183335),(759,1153058407294886057),(761,1860104307270762568),(762,2555858464789129534723152861593606),(770,245135098992517563206298812420),(771,1044962122311262411),(774,1144041314180464786),(775,1261107961422856214),(778,1477307135977652241),(785,28991832146),(794,66526628167700),(798,20736843798),(804,9445854489604351402137),(806,8560329705973794521246),(811,187470423834646),(816,927851486079336520),(823,614088383898493834126666432648),(824,7382851657),(825,8707921659766834151599),(826,23891632196),(827,14647012050793696116740),(828,1053942379638014006),(829,14794586003383372529668),(830,14942159955973048942596),(831,14794631044877875544068),(832,15089787958356128956422),(834,15906726044),(835,58830784970822),(836,8120664084),(837,3547457),(838,27716763730),(841,3252489),(842,20669898772),(844,2523181),(845,20669898793),(846,9408686257138100986026),(847,51509674140279809521450803599419424772),(848,14942204997467551956996),(849,14351918195407746891782),(850,59380205314121),(851,14610172612439680614406),(852,129660688624812113319378964),(853,58830785101897),(854,22012305413),(855,1387248333408419900),(856,126034132625999394608021571),(858,193141617527008043445176549380),(859,140203705983159),(862,3449113),(864,66527836299334),(865,3547417),(867,3219739),(868,4161232921),(870,28454961234),(871,28253634642),(872,28723396690),(874,572017629976780838),(878,3449129),(879,3481897),(881,3547433),(882,3219755),(883,500948815418089239960512506049772910592004),(885,3514711),(886,11363505130766130610182),(887,15705358435),(888,3449141),(891,3547445),(892,227053312335894),(894,3449143),(897,3547447),(898,3383611),(899,3416379),(901,69826169520169),(903,9408911436569982124190),(908,12819243180),(909,202317522362409),(910,3416411),(911,27985199186),(912,3219787),(913,140203504820414),(914,3318087),(915,3187015),(917,3252551),(918,106663500726289),(919,195720318345284),(920,1477309334060613702),(921,9187518984687434784937),(923,231454446207017),(925,175925887311897),(927,136902687924377),(928,981891382267494490),(929,9187320822454331687062),(932,113261375897751),(933,3449173),(935,1153061698178310169),(937,140754602614943),(938,195720317820963),(939,17114800239),(941,60480388161609),(942,8633977046484485242934),(943,1477307135037325382),(944,175925820317728),(947,2892087),(951,3514721),(952,900826588974825544),(955,53881573179417),(957,76774685652804793189285980),(962,14315164335341316472836),(963,186923151482953),(966,56630352240681),(967,3416427),(969,3481963),(972,15386354528757674541060),(973,1053948976305422442),(974,8080619771269689360530),(975,53882244448324),(978,119856968712213),(981,14832853164),(982,124258908332215),(985,279256165937127462),(986,463903750927867945),(987,1071985919098699949),(988,8670956115124821647538),(991,1148548760756240566),(992,900826590115070006),(996,102265856147493),(997,1441184870067265577),(998,1121523314298650777),(1000,8781690634857503539346),(1006,1117005968963780728),(1008,74962182506741867878875302),(1009,463924643528065031),(1011,188022327394326),(1013,180876911280196),(1015,963883581633183830),(1019,140753260478620),(1020,202317522370607),(1023,981897980142665815),(1025,6490571638195020065915256388501508),(1027,792376537183740426608500523067),(1031,8121016402),(1033,990912328639176863),(1035,1071984270166769859),(1036,195720318378052),(1038,1630362445917511754),(1040,180333329301511),(1044,140203236245679),(1050,8523413693780588830886),(1052,8117553787416043864223),(1054,139652607492183),(1056,17047437526),(1058,20670013481),(1060,927843789497942074),(1064,7139635975356886882378418470567940),(1066,986406529451737274),(1068,1076480721894891706),(1070,927837192025522216),(1072,981897980142665818),(1074,1058466321774649531),(1076,120409610879132),(1078,64987511342129665119862930),(1080,1071985919098437788),(1136,75264155603631956639121576),(1137,8560329690579088072873),(1138,7969961829224420925593),(1139,8560329705973257412771),(1140,7933050311282644942999),(1141,8120975442),(1142,14462598659850004201478),(1143,1582191371073917402547305542893572),(1144,2089281327771555914135819929124868),(1145,68312389428000567644946627),(1146,1121523315238387913),(1147,22013345799),(1148,1058466873409683663),(1150,66527366266918),(1151,1053968771004178538),(1152,3383607),(1154,7932955736241568293017),(1155,8781695141206715383966),(1156,140204444573927),(1157,1062978719374139562),(1158,14351864145614343290884),(1159,927837191354384408),(1160,196819762864166),(1161,14499483139698522718212),(1162,1582216129875072045039775274549252),(1163,17114800318),(1164,574467049787041904899951878169),(1165,7896044233144138186810),(1166,23891640325),(1167,927841590474686518),(1168,9408879922918737649830),(1169,129208120131762),(1171,1396163717401862169),(1172,3481957),(1173,170428262178854),(1174,131404995747998),(1175,1148549312122773662),(1176,140203705983135),(1177,3481959),(1178,2941239),(1181,124258908332179),(1183,17181548747),(1184,1616818657256849444),(1185,1630363545428901930),(1186,441403346520670244),(1187,13691756731),(1188,1121523314097201315),(1189,199018987479082),(1190,1071985917487964323),(1191,93700901641122298884218921),(1192,1724912746170343449),(1193,1769969080590188548),(1194,486445390779531337),(1196,195719647010852),(1197,3383655),(1199,9187518980837935972488),(1201,8120655913),(1202,1153061707843092655),(1203,1044962120432017571),(1204,1612345298024783942),(1205,1612345298024849487),(1206,3514697),(1207,2523141),(1208,3252519),(1209,70428452352197786550681769),(1210,70126220951341722899071142),(1211,8781695141208057569449),(1212,66527836340265),(1213,20737482834),(1214,544996034964373574),(1215,3383679),(1216,3137657),(1217,175926021529625),(1219,2924853),(1220,2695449),(1221,986404329086009398),(1223,3416405),(1225,3449161),(1226,995415928266662042),(1227,22884417556),(1228,2924885),(1230,3514709),(1232,188421),(1233,1058450378587521197),(1234,66526628167748),(1236,1053959971824058454),(1237,2941209),(1238,1873541430350741512),(1239,1035948324979753062),(1240,1058466323385409690),(1241,13758865594),(1242,900822190257070152),(1243,22817726469),(1244,1121523864993988761),(1246,1058466323049701548),(1247,170432825581606),(1248,8523224525002509721750),(1249,210015244378174),(1250,19864559623),(1251,2629753),(1252,14315092277748352286724),(1253,126458199302230),(1255,3514649),(1256,3416421),(1257,13171335596735547645977),(1258,3416373),(1259,2302073),(1261,8560095491302897246344),(1263,202317387923497),(1264,414375150746861588),(1265,534854781291855223646099546248),(1268,8781695141208057897161),(1269,140754603008207),(1270,1148521271623344282),(1271,8781695141208057634985),(1272,196821105041446),(1273,196819494158374),(1276,23891599365),(1278,1144019321196175518),(1280,50582904143897),(1281,60480388087881),(1282,118210789040275),(1283,15235383493),(1284,4899282969),(1285,1245189),(1286,2892117),(1287,66196437188768091887591586),(1290,50582434381849),(1292,9408915964910835785879),(1293,3383639),(1294,1751954682080706564),(1296,1071985919501590726),(1297,15906717853),(1298,71939609649239018890903698),(1299,8120885253),(1300,170435509993527),(1301,1071983720075149383),(1302,8523224525002509672598),(1303,3481929),(1304,66525956964372),(1306,986391685037899923),(1307,8560118008201522495624),(1308,8080642289268631748766),(1309,8560081976655388672039),(1310,14832672962),(1311,70126220762173494508462216),(1313,1663173),(1314,17114800366),(1315,1040435979809480854),(1316,20670021657),(1317,66526628167705),(1318,486442641329258516),(1319,6174613529),(1320,195720318304329),(1321,186923151409177),(1322,186923151450137),(1323,17114710079),(1324,69826370789414),(1325,8523364145386782736542),(1327,14315015698961427202052),(1328,18790686742),(1329,20670013476),(1330,8523251547150365376681),(1331,200560190634605772989733584900),(1332,153933305790472),(1333,1144027566728003710),(1334,175926021677081),(1335,1040449724778561682),(1336,113812272791734),(1337,7010591510957521100953),(1338,140754602647735),(1339,175925551824927),(1340,170430141227039),(1341,175924880646176),(1342,170435510526007),(1343,24482555826290342481674244),(1344,175926021562405),(1345,9408663729243554046105),(1346,17114316911),(1348,8523301092793580413097),(1349,1860104305123278888),(1350,196819964190758),(1352,2287643980713353723912),(1353,106664910282911),(1354,6896247069180895982161702070304772),(1355,1053968770736283795),(1356,7382851625),(1357,170428262178838),(1359,8560226110537645736072),(1361,202317387866160),(1363,1144024266716463196),(1364,59380809220164),(1365,7181320260),(1366,117659959255191),(1367,59380205240356),(1368,66527702040612),(1369,175926021685273),(1370,17180762173),(1371,1076488967493869762),(1373,124259512541362),(1374,855787295843999891),(1375,1058450378654703779),(1377,8120975447),(1378,13208364209366475874383),(1379,1261110160446144534),(1380,9187302805307043135638),(1381,17181958255),(1383,8117553791813754798236),(1384,1603410124566347844),(1386,9445854480257496055977),(1387,186923151450180),(1389,22817759305),(1390,202317522370601),(1391,8634062628077853696147),(1392,8121049161),(1393,127007687327907),(1395,8781708649257691111597),(1401,172627486793754),(1402,1612349146650828835),(1403,1071986469458731210),(1404,53880969199657),(1405,3449191),(1407,4058747620859293655081),(1408,13208364209366475661353),(1409,20669825049),(1410,1121523864994128056),(1411,9187518998432739565704),(1412,9150639029325103300719),(1414,70728359030900015875375172),(1417,117660227100730),(1418,11806952137353191014462),(1419,140203505017022),(1420,196819762864198),(1421,1612349146919657510),(1423,9187383865151929393302),(1424,855787295844130979),(1425,2523165),(1426,170434436251703),(1427,986407080080040137),(1428,193520221159449),(1429,193520221102105),(1430,1144024267790418046),(1431,51509674140279809521464314398301536260),(1432,22817685581),(1433,23891632169),(1434,1269909),(1435,1612349146651091017),(1436,210015244632123),(1437,3481969),(1438,1040450275608510659),(1439,8781695141208057520291),(1440,1153058407294771353),(1441,3023169),(1442,1144050657277575288),(1445,1148531167496429731),(1446,22012305478),(1448,186923151335444),(1449,140754603040999),(1450,170427993694255),(1451,990912328102305951),(1452,1062978719843868847),(1453,1720501515855061054),(1454,1441212909090226208),(1455,1148531167496462499),(1456,1071985919434211494),(1457,170431751839791),(1458,1067481766225600674),(1459,1053942376886517823),(1462,1062978720179642575),(1465,59380809293897),(1466,462796979918535004008360628671263985942532),(1467,120410684645538),(1468,27984879657),(1470,17181671533),(1471,25703497810),(1472,421968579764885573702872710316746273325062),(1478,117660227166266),(1479,1153058409308414153),(1480,1144016572148334655),(1482,1153058408234410137),(1483,17047027771),(1484,118780983649272328546811908),(1485,202317387866153),(1487,1396185707433091094),(1488,11806735954669432438838),(1489,186923084300313),(1490,12212086874558538317828),(1492,202317522141225),(1493,7932955736791659724953),(1495,120410684907682),(1496,972895731106373785),(1497,990912328437940386),(1499,119858042757160),(1500,202326044909616),(1502,1751945887061426180),(1504,24482998570666109647765508),(1505,50583038099481),(1506,27985199140),(1507,1769965783800217604),(1508,1769960285570908164),(1509,195720318058537),(1511,24696963149),(1512,12101424440460393652249),(1513,129206710624419),(1514,579422134822701694150864380058),(1516,21475319839),(1518,20670013469),(1520,8634062630277010874515),(1521,1071986469458256035),(1522,17181958207),(1523,21542436884),(1524,4161241113),(1526,1153058409308299417),(1527,1657385143193149513),(1528,175930383753241),(1529,1053959969072603222),(1530,128657222557782),(1531,195720318099492),(1533,124259512279187),(1534,175926021677097),(1535,8120926227),(1536,20106155578099720460747616279288922116),(1538,76775423662211220420968594),(1539,136355146301539),(1540,19864559633),(1541,9187446938089251324059),(1542,8523364151435908800665),(1543,196825936937063),(1547,139652339056723),(1548,12212095882857438904326),(1549,3791251920622138898109324799368320405936848900),(1553,584378731015221620486626975903),(1554,8670965130570749173946),(1556,22817767443),(1557,1121514518809600153),(1560,1144045709810909342),(1563,72241656596165144261968018),(1564,25234964487),(1565,1878035133500973082),(1567,13577857572929394262096),(1568,139650460352638),(1569,12101455968956655894536),(1572,1603422219597004868),(1573,8338901217047823794363),(1574,74961924180252394809081976),(1575,28253675602),(1576,128657222787178),(1577,1157555411060670666),(1579,230905965142041),(1580,24482445145825900224364548),(1581,202315508850736),(1582,109962437730344),(1583,10256777031044749778965),(1585,202317522116677),(1587,9777116656828877504516),(1588,1117021364810383428),(1590,21475344413),(1592,14765490285),(1593,23891386409),(1594,229255355883602),(1595,210015244607550),(1596,188022327492615),(1597,23891632201),(1598,129757137707194),(1599,24696963089),(1601,169880049975316),(1602,1261134349702316054),(1603,20737515561),(1604,130304812990620),(1607,180333329285137),(1610,837769594772381754),(1611,15384863813639971618842),(1613,1058450378587398298),(1614,140203236384958),(1615,50583038296084),(1616,589329282504779927391449628818),(1617,27985068067),(1618,59380205240388),(1619,66525956964377),(1620,28253323300),(1622,3023205),(1625,1342104577746755623),(1626,66527836340304),(1627,855786745484386458),(1629,20871659602),(1630,1603410121479520324),(1632,22817759257),(1633,12138236856667090534426),(1635,117660227461178),(1637,990912328102043799),(1638,139654621479032),(1640,106663500800151),(1641,1035945574522626106),(1642,170849024859902946555495235588),(1643,139653681725608),(1645,140754602647711),(1647,34088887386148),(1648,4161241129),(1650,245135098992517561557031370756),(1652,1153058408234295449),(1653,162730472685604),(1656,66527702040617),(1657,120960977551539),(1659,1035927976698961979),(1660,169331032367140),(1661,1387235140342431803),(1662,1612349146651181135),(1663,1657495094422855727),(1664,1582216129875072036029827240738820),(1666,20670021651),(1668,8523702313),(1670,8486340043503917629498),(1672,968389382095708310),(1673,927846539149631651),(1674,1144050657008746559),(1675,14832697541),(1676,1121524415823708357),(1677,20106155585527360696459897928683667460),(1681,8154447284909244899501),(1683,66196437188764243395567795),(1684,24092573716),(1685,1769964133459124247),(1687,572016533485445199),(1688,3137899),(1693,196819494387719),(1694,21475344401),(1695,89470250856639041773010968),(1702,23623073809),(1703,117661166985288),(1705,175926021677104),(1706,180333329326097),(1707,9740425851558095552521),(1708,21475328017),(1709,7010609527555859275949),(1713,846779545692692634),(1714,15238762559017488269316),(1716,69288098611137740185799565884786868228),(1718,229255557242954)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108574 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e431d81290a81 0x15f4029831b0caa 0x68459a82990b1a 0x119427d808b1446) (w 0xeec10e847908fa 0x9c42268101010e 0x13da094c01d024a 0x23404584ad0672)) (q (w 0x4a60928129043b 0x30dc1f483390431 0x18ac16182c50202 0x14343d583bf1a46) (w 0x741e8808d0116 0x4a609281290433 0x9c65b387b31125 0xa5414cc4770b8a))) (q (q (w 0x19e455482708633 0x23841d38319052a 0xa8c5908949065e 0x13dc08080870932) (w 0x181c1f1844d043a 0x17e42ec85a303b2 0x4a42c5806308f6 0x49400e808d0116)) (q (w 0x228c2b18880852b 0x174a151c8c716ce 0x38432b431994b2 0x232c453888515ae) (w 0x2c7c1ed83a70632 0x18ac27f8aad058a 0x68469187331292 0xf8c28787ab0bda)))) (q (q (q (w 0x17642d181d90c0e 0x22c094858b00c6 0x140400e8125011a 0x32dc3d54129852a) (w 0x15340438149089a 0x49409486270a96 0x29bc6054125803a 0x4a631587ad0586)) (q (w 0xa562a5854d07ed 0x129c22684f90252 0x2f540fe823a8633 0xb0c080812914de) (w 0xf443d68abb15be 0x4063d5850d094e 0x4042a48adf0529 0x862080c50d094e))) (q (q (w 0x135c26c8abd052a 0x251c08083ed099e 0x49418c84a70a1a 0x4c1fb4101803a) (w 0x16342394125802a 0x15342a481d30c1a 0x113400e86250a96 0x74e1f488f28253)) (q (w 0x51c326839b0081 0x16120fec4f709f2 0x64210cc03f0082 0x8ea081c1030346) (w 0x143c27f83230736 0x12b431581fd063e 0x12bc49d41a38432 0x21c40418c3083fb))))) (q (q (q (q (w 0x162211dc31d0646 0xe6c0eb82a50542 0x13fc287823b180a 0x18ac3d6831f09f2) (w 0xbba0ebc1fd0346 0x20c11783710c76 0x2ddc01e8c05007e 0x68c0eb8629095a)) (q (w 0x50434241a383fa 0x59412586590656 0x197a0ebc2c310ca 0x228a11dc59f1a62) (w 0x177411d427184e2 0xa64138823b8a72 0x229c3d9889684e3 0x143427d842304e2))) (q (q (w 0x6d4195832f128e 0x344c1a281d903e6 0x68c1618ae303ae 0x182a138c01d0202) (w 0x51c1384295854a 0x75c14a858300be 0x740d182c315c6 0x9e420f42718202)) (q (w 0x24fc31c8121001e 0x251c06a850d09f6 0x6d4195832f0682 0x51c0c7818903b2) (w 0x14c1f78ca10b12 0xa54138858d0b16 0x344c5718abb03ae 0x7f40d1801b0586)))) (q (q (q (w 0x68e0808345003a 0xec020841b0c19 0x143451e849315be 0x15242a6854b0252) (w 0x2b7a0ebc01d0346 0x1524094860d0a1a 0x740eb858b0346 0x17c49685828253)) (q (w 0x12bc10c41a38c9a 0x265456f41d7895a 0x18ac693808684e3 0x4040948baf03fa) (w 0x251c11f832a83fb 0x9e6161850d0f56 0xa6623f847d05ad 0x196218cc27909f5))) (q (q (w 0xc5427881bf04ea 0x163414c83190642 0x22c1b881ff0b46 0xb0c3158129011a) (w 0x7f608081fd003a 0x9d621c85f91299 0xed465e85c51619 0x12ec3a689291a9e)) (q (w 0x126c5f989a8862b 0x30c3bd8315862a 0xba40fc80c111c2 0x1c2c43940c18b0e) (w 0x2a9c18a80d11102 0x15dc31d82ef01de 0x2814060858d0b16 0x28d45b2823906e2)))))) (q (q (q (q (q (w 0x22c0808345128e 0x15243138535011a 0x113451e84550a02 0x13fc23e847f08a2) (w 0x15342a580870292 0x4a40fe8625003a 0x524138844c8183 0xa6c14f85828187)) (q (w 0x4a6127832c8203 0x4a20fec4611a31 0x8e60448083058a 0x134c3238117009d) (w 0x18941f284d904de 0x18041f48580822f 0x68c4148014849f 0x124a137c219049e))) (q (q (w 0x11cc51e841b08b6 0x161c2ec82830ee2 0x10401f803b010e 0x18942a5854900fe) (w 0x30400e826f0a6a 0x9be3008a44807f 0x4c138c01d0182 0xd94414403f807e)) (q (w 0xa6c13780108537 0x1e6a18ac01d0182 0x17642fb831b8ce2 0x9c400a80610cc2) (w 0xc5400e80c10536 0x9c42b98a4484e3 0x9c600e858b0182 0xfc138826f0025)))) (q (q (q (w 0x30400e829b062a 0x2141ef8816807f 0xa0c03f426f8c06 0x198410c85d90a6a) (w 0x32b44ef407f920e 0x3a2138c5c518f6 0x6c00983ef0c06 0xfc3358cda81d3)) (q (w 0x10ec3ce403f8182 0x7f40374283895a 0xe6c326406f803a 0xe7453241fd8c0e) (w 0x25da18ac1f905ee 0x33ec457431d8bf6 0x13fc29380dc8647 0x27ca1a8c36d031a))) (q (q (w 0xeaa1b8c6ff1266 0x17e538836d00be 0xe760de8313089d 0xeae00880150075) (w 0xa6619c82990481 0x5ec30b8b3318b9 0xa6614c879c8777 0x25921dfc2bf15c5)) (q (w 0x51c08143df86d2 0xfa62a580868207 0x1efa206c66b0cc9 0xe6c40b44458c02) (w 0x63406e84ff089f 0x1b4033445b8cd2 0x1176643884480db 0x1e8c5518cf1117d))))) (q (q (q (q (w 0x117a230c2b50e6e 0x93a22fc6070a9a 0x74c00a424f8a96 0x171465a41d38a96) (w 0x152c1cd844888cb 0xdac06e84ff0036 0xeea224c08b031a 0x1ef43e189d11676)) (q (w 0x11ce54c88948777 0xeec319847991b6 0x152c2a680828777 0x116e045845a892b) (w 0xfb42228a050531 0x122c46b4299811a 0x171445f88c911b6 0x9dc1c8448b91b6))) (q (q (w 0x19545118c8884ef 0x2d7c19243918ca2 0x9161618013048a 0x13fa269c3650cd1) (w 0x15340424145828a 0x13c20d44f18a96 0x115c63e44f38b2a 0x9bc2a685828a4f)) (q (w 0x96a0fbc58f03ee 0x51c65b426f88de 0xe7c34e446f86ce 0x15061b28d5a873f) (w 0x15ce23e839b01b9 0xda40fd82bf05e5 0x8a6026822883f7 0x68a2bbc57309fd)))) (q (q (q (w 0x2240468b170a92 0x15ee63d88b68347 0x9be2d2826f1031 0x2a2a2bec0db0155) (w 0x27443dd85391666 0x14e434645958f7a 0x17b6651890c8ba7 0x2b0a138c49104e1)) (q (w 0x258c446460d8a72 0x1f24675463b9192 0x211444346579112 0x1ef44ea86571256) (w 0x1eec48087c30dbe 0x29dc1998c588caf 0x1a0e2c7863a8ccb 0x1584600853712d1))) (q (q (w 0xc7234bc34717b2 0x106a34ec5490b1a 0xad469f441b8b1e 0xe6c3ce46c58d26) (w 0x192c09f470d895a 0x15242dd813f90e2 0x152c38685888e67 0x2f1c60d47398032)) (q (w 0x12416c81ef0562 0x23b435386d70d26 0x3840ab8d3d00f6 0x1ef44c7803501ca) (w 0x1eec48087c30dbe 0x38631787c70d16 0x2cc40ae83331225 0x22644278ba111da))))))) (q (q (q (q (q (q (w 0x1f1c4c7868b01c2 0x18bc01a89a10f7a 0xf041fa81f706ba 0x2142c481a501d2) (w 0x159413d808909e2 0xa8424d8369068a 0x38604684c30c06 0x244c0e885d11561)) (q (w 0x1ef44c78b3112a6 0x1f1c34587c31676 0xccc1bd41d18c66 0x7be69e86b51226) (w 0xccc1bd82550611 0x34f40e888ec84ab 0x1a2c4db8c7902ae 0x1eec3e3898f1436))) (q (q (w 0x147c24d86330f7a 0x55c0f741d18a36 0x742199cb310563 0xd1413d80e10146) (w 0x7ba070c51b0a3e 0xe040ac852f18b6 0xad45bc87130f42 0x21407481f7112a)) (q (w 0x180c40683450112 0x21ac476808d0986 0x146c28f827b107e 0x7de257873281d3) (w 0x1a343a387110665 0x23b407480a312a6 0x203441f886b1166 0x9ec28f851b01c2)))) (q (q (q (w 0xa6c39c849b068a 0x180c41482a10112 0xe7c2a087aa81c3 0xcce2288a9e81d3) (w 0x146c14682591229 0x23542e588d50a3e 0x1e643de439f90c6 0x132c47645418c5e)) (q (w 0x1f0c59d89d118fe 0x31e43de898f136e 0x126c31787bb1436 0x31e41cf896b0a3e) (w 0x26dc24d87bb1436 0x24cc3de89d1131e 0x1b5e377862f0f86 0x38413d84d30bb2))) (q (q (w 0x2fbc0bb44d387a6 0x2ea42e48c588e23 0x13b44ce87948e67 0x186415986b50516) (w 0x1e643d08bcf0c2e 0x171428f851b11da 0x20fc40683050936 0xa2e46b85db10d6)) (q (w 0x13a41e984d311b6 0xa269c0e104f6 0x130c07084d30172 0xcc41c981d08173) (w 0x1d1645788a1068e 0x263c4db854111d9 0x1eec50d8c790f7a 0x146c28f849b0c5e))))) (q (q (q (q (w 0x213c3b088528a83 0x1a2c3a28541012a 0x23b22a0c62f0f8e 0x334a158c9b70562) (w 0x140e847598986 0x1a7e28d83470d3e 0x2e42ff84350a81 0x130c07084d30006)) (q (w 0x27441cf40b984f6 0x31e43de898f136e 0x126c31787bb1436 0x98c12f8ab081c3) (w 0x263c4db815d14be 0x31620aec62f0f7a 0x36c52f848901c6 0x19d41468465179e))) (q (q (w 0x20dc43188050156 0x97e1ee886c81c7 0x9ec4508b2301c5 0x3dc64240e391aa) (w 0x38c15e82f301ae 0x275459d8901139e 0x1f0c3dd87c513a2 0x18cc2ec83130f7a)) (q (w 0x22404688c50cd2 0xa6c1b283d30172 0x6ac2958bfe81c7 0x1ef44e885c508ca) (w 0x9a4131cb230c66 0xf4c42d882f118e 0x38c31987bd13aa 0x224a1cfc0b90536)))) (q (q (q (w 0x46c580839d04ca 0x3fc1f385930232 0xf041d984cf10da 0xa6c04486ef0ad2) (w 0x2341e984a70186 0x3fe1b286690bb2 0x1f0c59d8933073e 0x2b72132c0e30c66)) (q (w 0x22340ce81970e66 0x20bc46380090216 0x9ec044808d0ffa 0x1b4c5e484ca8013) (w 0x15ac63f820903da 0x14d450583031a76 0x1a2c0048abb01ee 0x27444c78b3b1266))) (q (q (w 0x18cc3de87c30f8e 0xcfc4348085034a 0xbcc24b832f0682 0xa7c074832d0052) (w 0x1adc15e85d90626 0x234071826505aa 0xf4c05c827b0112 0xcd452f400986ca)) (q (w 0x1d540958d65061a 0xedc24c82d901ba 0x1c7c480868b1502 0x2ac1d689d10e0e) (w 0x1ef43dd87c70b8a 0x227439c863317ea 0x180c1a283690542 0x1ff4044808d1052)))))) (q (q (q (q (q (w 0x22ac463882f10b6 0x231429f816681c7 0x2e446388ab01c6 0x31ec45440e38012) (w 0x27443838af301d3 0x1cc409586330f7a 0xf9431787c3145e 0x1b406e83b30782)) (q (w 0x180c1a282a10e72 0x24044808d1052 0x21b2085c0e3094e 0x2c641e083b317c2) (w 0x22404688af01d2 0x24cc3de89d1094e 0x108c0cc42658f86 0xc3658c83c11472))) (q (q (w 0x24cc3de878f19ee 0xebc056439d8f86 0x66416c81a70912 0x2ac23283ad0b96) (w 0x201441b88a10522 0x24043de878f13a2 0xe7418680ad8f76 0x1e3c04484e90bb2)) (q (w 0x1bbc3e189330f7a 0xcd40b1439d84ca 0x19dc52f812d033a 0xebc25a84b1177a) (w 0x1c7c16c8a81034e 0x2ac1d685cb0bbe 0x20dc45080ad0522 0x1ef44e8880510c6)))) (q (q (q (w 0x1f1c34587bb1202 0x2b42ed830c815b 0x9941ce8669068a 0x9ec04484e90dde) (w 0x1f0c49987bd0f1e 0x4b600c870c815b 0x24071810b0159 0x1b2444040ad8c5e)) (q (w 0x4b41f884db02c7 0xb6c06b83b309a2 0x18bc1a387bb1202 0x23405688b11146) (w 0x38c08584a70112 0x35b43de40ad8012 0x13043ce84230bb2 0x2b41b484350626))) (q (q (w 0x22400480e3094e 0x3dc229412d811a 0x15a41e083b301ae 0x235421a85d90dde) (w 0x1f140968933139e 0x2b4085862f0f86 0x19944ef40ad81c6 0x2cec34587cb056a)) (q (w 0x163c3e187c7111a 0x22ac44e83ef0c5e 0x9ec04687fd105e 0x42e5a688a881c7) (w 0x23dc5ec837f1801 0x1c1c0858d3d04aa 0x1a2c3e18a2f1676 0x1ef44ea896f0f8e))))) (q (q (q (q (w 0xf9427c812b0c5e 0x170c0d280e3094e 0x2141e0814f0a1e 0x162443885bb03ee) (w 0xd14150829d0686 0x20a42a481a30cc6 0x10d400480b904f6 0x59a071c0ad0bfe)) (q (w 0xa0c042412d8a6e 0x4fc5ac41678112 0x17fc3348663053a 0x68e2d78c52827f) (w 0x114419984e5082d 0x4b446241f79486 0x2e407182659156 0x102433742838012))) (q (q (w 0x134180429189b6 0x1f2445489db044e 0x2ac4528862b0382 0x2342a882470b86) (w 0x29a443b430d8112 0x108406b80f10086 0x78c444829109a2 0x941e083f10ade)) (q (w 0xcd644c88af094e 0xecc06b80f1158d 0x19cc2288a43066a 0xc340b3813f0346) (w 0x1f144e88933139e 0x18bc29b87bd0f86 0xd0c33184a7115e 0xa0c33482a1052e)))) (q (q (q (w 0x17fc21a80e3004a 0xc360468009015a 0x89c06b811d09a1 0x33ec58a82db13b6) (w 0x1a5a08ec1b11142 0xdc06b83b30782 0x34f413d82d905b6 0xcc468281aa8363)) (q (w 0x274469e81b11046 0x1eec48087c31266 0x27544b787c70d16 0x1a2c08e86310f7a) (w 0x1eec3e389d51202 0x53c31586310f7a 0x154412388710b86 0x10d4044808d034a))) (q (q (w 0xa841a284a7004a 0x17fc334829d052e 0xa4426d85d6823b 0x35c1d984d107e2) (w 0xeca0d5c4a705b6 0x3b40fa84e701e2 0x10c53488748363 0x134421080d701e2)) (q (w 0x89c26d80de844f 0x1ef44ea84a70356 0x1f144e787bb1202 0x290c0d880250c5e) (w 0x4fc0d1867308a2 0x198c253811d02ce 0xd1415082970686 0x10d407182830cd2)))))))) (q (q (q (q (q (q (q (w 0x23400480ad0bfe 0x7ec0424009861a 0x3fa056c08d00da 0x235c4648b3b1266) (w 0x38e14d80090172 0x35c165833701b5 0x424268832f0f16 0x136c09582451632)) (q (w 0x220c06e80850782 0x22fc225825f10da 0x2242e286ab1532 0x30c435883f101a) (w 0x176c29f84a7011a 0xa6c46b83d311b6 0x1d3435f86f31646 0x2405c88c901c6))) (q (q (w 0x206420a855c81c7 0x17144e889d5022a 0x3dc4418a610d76 0x2d4179832f01ae) (w 0xc4c14f80e3057a 0x236c46b86690a7e 0x2341e9829b06ca 0x2324435883f0112)) (q (w 0x1b2071c0090172 0xf9415083b30e72 0x22404688290c06 0xf045a640ff894e) (w 0x1b43be83b312da 0xa8445f873918f6 0x234414860301fe 0x3fe46d84a70112)))) (q (q (q (w 0x220a084c01904bd 0x47626d81158d92 0x22fc084806d09a2 0x14e407f88d70d56) (w 0xd1c2538089011a 0x232445988db114a 0x3fe00480e30172 0x4ac1988c3b0e69)) (q (w 0x143c45f84f9169a 0x53443883c107ca 0xa8445984a70a92 0x4262ff8669053a) (w 0x91c44a85c308c1 0x3c408d803d00be 0xfc427383b30232 0xd0c044808d03ea))) (q (q (w 0x14dc01285ff0cd2 0xd1c07f810911ae 0x232407188b3114a 0x47201ec0090172) (w 0x232445988a5068e 0xf407180090172 0x253c0f1837080bf 0x2a4209fc8d7114a)) (q (w 0x22540268883033e 0x290c2108043027e 0x134406b806708a2 0x9425383c100be) (w 0x22941a380ff0212 0x2e446480e31166 0x133a02fc03d0012 0x129c01e805f023a))))) (q (q (q (q (w 0x38c45988a5068e 0xf605c80091192 0x220c198863d1491 0xe6c1d980d701ee) (w 0xc4c260879d015a 0xf421a83690bfe 0x23242538089011a 0x2407188b30172)) (q (w 0x743018a448013 0xc6c33040098012 0x22da01ec0150026 0x6542488c5904b2) (w 0x1dbc34588f70a66 0x1f143e3898f145e 0x17e31787bd0f86 0x1d72046c3b5117d))) (q (q (w 0xddc59240ad88ee 0x17c0c9852f0322 0x18bc3dd80ad1202 0x31a40138173011a) (w 0x14043d5825300bf 0x2401e814709f2 0x19a430085d90186 0x2174242841a8173)) (q (w 0xeb44bc8cb5074e 0x4c1d5879b0b8a 0x17643ee892f002a 0x17b452f40e38c02) (w 0x318c63c8c2901a6 0x263c59d8a1b18fe 0x18d43de87c30f76 0x11e424d80270c5e)))) (q (q (q (w 0x3fe2c78c691352 0x94c07f81f70405 0x14043d5862b070a 0x13e427f80dd0ae6) (w 0x240718147092a 0x19a430080c30bb2 0xf1c56840b98172 0x1ab41da8b4d02ee)) (q (w 0x250c45e40ff98fe 0x142c02f40ff81fe 0x28bc47b80ff00b6 0x1f0c4e8878f1676) (w 0x16e0b9862f0f7a 0x17e46d8671117d 0x10fc118844100b6 0x8e418c832d0846))) (q (q (w 0x1764004803d028e 0x2e425684af0c52 0x250a02dc6690c02 0x11cc31787bd0f1e) (w 0x4762c78109860e 0x40c08e82290211 0x6bc0da832f0682 0xc9c15c84230462)) (q (w 0x8e42378319065a 0x176400480e3028e 0x12bc25686290cd2 0x1e6a02dc05b0172) (w 0x2d7c00a866115c2 0x345c0e940b986ce 0x2b8c0434103843a 0x2e43ee41098206)))))) (q (q (q (q (q (w 0xd9c0a4831f0212 0x215c0ab857c8173 0x4761da88b7117a 0x263c517868b11ee) (w 0x18bc3de87c30f8e 0x31a4120808d0146 0x9e4280850d0672 0xd9c05c84f909fe)) (q (w 0x59e004805b068a 0x1f0c51780ab0e61 0x158c44141918c5e 0x48c0c888c9114a) (w 0x6840df81c10442 0xc640a08b350642 0x7cc2c483c108fa 0x12bc03081050fa2))) (q (q (w 0x59c3128629095a 0x16c1b383450012 0x168a091c59909c2 0x21c312816783e6) (w 0x241c12781490172 0x15340b340b986ce 0x140408e8c6882cf 0x2ebc04384f90146)) (q (w 0x93c1a280b902ce 0x1ef44c78367120e 0x2e631787c70d16 0x171463d84611115) (w 0x13ea007c00f0a72 0x504287844d08be 0xbfc4f1800e823b 0x28bc47b80b900a6)))) (q (q (q (w 0x18bc3de87c313a2 0x241c08e81a109c2 0x3e004805b06ce 0x142c284852d0175) (w 0x31ec634851f0efe 0x232446d88bf011a 0x3c406883f10d6 0xd141b3890708ce)) (q (w 0x3e091800900b6 0x18a41618103010d 0x2e6008803c811b 0x2400785d90c02) (w 0x283a007c05b06ce 0xf8c0b3862503ee 0x163c4838063049e 0x2ccc3cd41038012))) (q (q (w 0x2d7c008801510ba 0xfa41ed411d86ce 0x221c2b188728247 0x104c4ef816d111a) (w 0xcaa0a0c4850822 0x64627a842b128e 0x10dc0c881410905 0xb0c2a68589036a)) (q (w 0x1f0c59d81050246 0x8c42d3410587c6 0x193c27f832b0846 0x12bc22682c50292) (w 0x153403141418a72 0xe9c0a08123020a 0x1e3c33185c5075a 0x1072031c62f0f7a))))) (q (q (q (q (w 0x29e419d8c7316c6 0xc1c451889302ae 0x4742338063118e 0x263c4e88367068a) (w 0x1a2c3dd89010f7a 0x2431782ff0f8e 0x16c1b3800f0206 0xcec19e86e6820b)) (q (w 0x1cdc67087150f46 0xad4452883f101a 0x178429c85c5112a 0x40c1a2810511b6) (w 0x41602d8367001e 0xb6419d81df18b1 0x9641838893187e 0x47428f8c7900c6))) (q (q (w 0x263c59d89011436 0x1ef43e187bb13a2 0x126c17f862f144e 0x19e400483451352) (w 0x16c1b3800f0206 0x3c0818479020a 0x18e082805b06ce 0x18c300801101c5)) (q (w 0x16c1b38009001e 0x23dc27680fe801f 0x263c3c78b3b145e 0x18dc3de87c313a2) (w 0x112c43d405b80be 0x1324505885b105e 0x263c4ea8a1b139e 0x18cc3de87bb0f8a)))) (q (q (q (w 0xab43c885a480bf 0x21ac46d88830b8a 0xf0402f880d107e 0x16c1fa858f03ee) (w 0x126418182090846 0x110401480d701e6 0x6d4523831909f2 0x4a43d589470462)) (q (w 0x51c23789ed065a 0x176430082d302e6 0xb5435b8363057a 0x1192007c009001e) (w 0x316411a8c010bbe 0x354c19882af0616 0x25bc38389d101d2 0x15843e18a2f11ee))) (q (q (w 0x2c8c3e3868b1a7a 0x16e31987bd13aa 0xf1c59882af0561 0x1cc445e849b1aa6) (w 0x34f402d88c71162 0x1f1c34587bd131e 0x18cc3e18a2f11ee 0x189459f81d680b7)) (q (w 0x22c202fc58f08b6 0x102c09385d70b2a 0x7642c185890fc2 0x18cc3de89d50cae) (w 0x17c224862505fe 0xd141b6817300b6 0x22c202fc0090cd2 0x16c1a3806381d2))))))) (q (q (q (q (q (q (w 0x274405680b902e6 0x1e6a02dc6330f7a 0x54009849b0ba6 0x316205cc7ef0022) (w 0x119414686190502 0xd7441740e38b8a 0x228a074c039006a 0x3a407188b1068e)) (q (w 0x119453f861881ff 0x2cec07481038b8a 0xaa451d41058f86 0x354c16c804d0382) (w 0x22c4451820b14c6 0x2c8c07f8561020a 0x24043e18b3b13a2 0x25bc3e3868b0f76))) (q (q (w 0x47631987bd13aa 0x2c8c07f85610209 0x2cec3de89d513a2 0x18cc3e3868b0f86) (w 0xc1c2c7811c81ff 0x5cc07f88b10662 0x17c2ec805b0172 0x1ef43dd89d512de)) (q (w 0x16e22280090c66 0x244c2f0847511d9 0x2cec4c781570206 0x24742e58d3d0f86) (w 0x2a043de89d10b8a 0x18cc3e3868b0156 0x2d8c23a82b080bf 0x3c02d40ab868e)))) (q (q (q (w 0x8cc28d82b080b7 0x1c0c1a380ab0b42 0x1b444ce86230d16 0x3fe24d86cf0f22) (w 0x1714368899d1662 0x22cc0b9849b0a72 0x1f7446488db114a 0x2402d883f10d6)) (q (w 0x19202dc00f088a 0x196351890d01ca 0x2e631980b90f75 0x22c402fc51f00bd) (w 0x23ba082c8271156 0x29c15785450a8e 0x2bcc6a9868d0d12 0x47669e833117b2))) (q (q (w 0x472091c1f91241 0x263c24d89b718f2 0x1eec50d87bd0e0e 0x119c31987c70d16) (w 0x18ec09185f2823b 0x1eec08e8bf518f6 0x47631987bd13a2 0x2f642b08d1b1aa5)) (q (w 0x231c5318157038e 0x263c08e88091076 0x34f423387bd13aa 0x41431987c70d16) (w 0x3c3008669068a 0x13b435a410580b6 0x172c23286190912 0x209c42988b10b8a))))) (q (q (q (q (w 0x38a08ecb130fea 0x274430687fd1646 0x1f0c59d87bd13aa 0x1f9c41740e38c66) (w 0x38a093c039006a 0x286c09386690bb2 0x2a0a071c6330f76 0xd2c449888103f2)) (q (w 0x231c4338809108a 0x1ef44ea80e30253 0x286c093836b02e6 0x3062071c6330f76) (w 0x252c244825b0466 0x1e3c1d684650332 0x286c09381730f7a 0x1f1c3458d3d0f76))) (q (q (w 0x49c07181290c66 0xdac33485d9023a 0x286c08280b902e6 0x27444c789d51676) (w 0x18cc3de87c30f76 0x16c007800909d2 0x1c1437b83588173 0x19c463d87750efe)) (q (w 0x18040918a57117e 0x38e198886b107e 0x1f74541834b1105 0x20fc40681f901c6) (w 0x2254198822510d6 0x22cc00484e908ba 0x3c05c88c911b6 0x7ac546400f80b6)))) (q (q (q (w 0xa3c2ed80e080b7 0x186415786d68173 0x18cc3e18b3b0b8a 0x286c093805f0172) (w 0x17e00786330f76 0x186430b815b0d69 0x2e6205ccc7f136e 0xd3c47680b90b8e)) (q (w 0x38663f89b70a3e 0x38e15985c90c31 0x2754417885b04c5 0x9a4462862f0f7a) (w 0xb6202fc00f00be 0x23fa082c1eb069e 0x1f7202fc00f00be 0x2ba08ec6091262))) (q (q (w 0x394065867f026e 0x203406484710b96 0x274424d88d710d6 0xc18284e90a3e) (w 0x232424d898f09da 0x2bec3d180e2815f 0x1c07581eb16ea 0x176c07382d9000a)) (q (w 0x13b428f85db01c2 0x244a002c4670936 0x316447686170b8e 0x2c8c2ed80e3017e) (w 0x203400287510dee 0x474233886b107e 0x236c46b851f0012 0x2bc37d87830f42)))))) (q (q (q (q (q (w 0xc46488a511b6 0x200a002c00f00be 0x182435b400782b2 0xbd40ec8028815f) (w 0x112c57d88831222 0x1d3435f86f30f46 0xabc1dc88950c32 0xa2c1fa85c51532)) (q (w 0x21ac41f880d0916 0x13a446b88db1192 0x3c00186b70bb2 0x1292002c05f000a) (w 0x297c33b806501ca 0x2b9c005400f80ba 0xd9c030843904ea 0x2e58b85f70a92))) (q (q (w 0x113427e846b07a1 0x51c64d822f0106 0x16f202fc0310053 0x2ecc4de864b0486) (w 0x10e44a689af00cb 0x2fe498800b00fa 0x192064c49b09d5 0x19621c894d175e)) (q (w 0x1eec33180c9017d 0x2fe00280090c5e 0x3264de84fd05c1 0x51c64d89af0106) (w 0x2a32070c07d0062 0x147c39685371ad2 0x4400a80130a36 0x3ac4c789b7123e)))) (q (q (q (w 0x20c25780c881cf 0x39c01881471936 0x24005866701c2 0xd9c073807c8193) (w 0x1ef43e189330192 0x1764004800b0c5e 0x2e00280bf0bfa 0xb4c3d5843305cd)) (q (w 0xaf439189a30f72 0x1fba05fc2d506c6 0x198a02fc72300be 0x17a032c5fd00ca) (w 0x19400587ef06ce 0x2e0028009017e 0x1f7401883670051 0x24005802980ca))) (q (q (w 0x4d412a400b800a 0x39433d800f0d96 0xf3435a400f85b6 0xebc56b86b106e6) (w 0x2cc4055800f0a76 0x263c0ab87070936 0x218c45788a119ee 0x1d62007c98f136e)) (q (w 0x7ac34f4031868e 0x26dc480803105b2 0x18bc3dd87bd131e 0x2d5c20184fe80bf) (w 0xe04297861c8157 0x3940e88b5516c6 0x24043e18b3b05b6 0x18cc3e3868b0f76))))) (q (q (q (q (w 0x55c35a8d52817f 0x1fc441181730193 0x1a2c598851b109e 0x18bc3de87c7131e) (w 0xdb41a280bf1132 0x126c33480090016 0x3ac0188b2e817f 0x24cc42988af0a36)) (q (w 0x18bc3dd89010f86 0x10a42e88ba48063 0x79400789b70172 0x17c598874500f2) (w 0xd1c4958d3d02ae 0x1a2c48087c31676 0x1eec50d851f0f8e 0x263c4db80310936))) (q (q (w 0x2692007c62f0f7a 0x79c2238501074e 0x17440ce89128063 0x17e15a89790706) (w 0x694041898b0289 0x17c44381ed03ee 0x1a9c351897102ba 0x3a43e3868b11da)) (q (w 0x2cc40b9884f136e 0xc431787bd131e 0x5c202fc0050936 0xf0402f834904fe) (w 0x2a3429b889b0ad2 0x226448f851b166e 0x166c274800f1142 0x1f0c49980250bb2)))) (q (q (q (w 0x2400580e90c5e 0x3e00280bf0bee 0x17dc2a4836b00c1 0x1edc126405f962e) (w 0x1863ce86250b82 0xeac19983cb0cc1 0x18bc3e18a2f00c2 0xdac1f9801100fa)) (q (w 0x9433483431696 0x298a030c00900be 0x79c2808ad707ae 0x2fec041407990c6) (w 0xd2c17a887e8173 0x22bc4318323040a 0x308c3d540b98172 0x15442d881a3084e))) (q (q (w 0x1f403c80b90c4a 0x199c004805f115e 0x126c607803080f3 0xc631787c31266) (w 0xf2c3ce83330f81 0x4c20382f30756 0x243a48011005a 0x59466540b985aa)) (q (w 0x2840df406780ce 0x154456380670b6a 0xbcc04180d701e6 0x176454681d901f2) (w 0xc41f980b91526 0x1842ec802500f2 0x24cc51789d50016 0x3a43e289cf0f86))))))))) (q (q (q (q (q (q (q (q (w 0x18bc3de898f136e 0x14004800f00be 0x2cc45ec80c88063 0xdac63f88490a36) (w 0x3a44db8031068a 0x263c59d868b0936 0x18bc3de87c30f8e 0x3c03085d90012)) (q (w 0xfba007c0050016 0x7642c485830d06 0x17dc2a483431256 0x240413288ab162e) (w 0x2c44e862f0f76 0x22aa018c00f000a 0x17c462800b025a 0x3c00280090062))) (q (q (w 0x28bc188810a801f 0x18bc3de87c30e0e 0x4ac1e083e30063 0x8c412684fb05ae) (w 0x2db457385c10c96 0x29c433183450a92 0x17f400584390cd2 0xc22030c005001e)) (q (w 0x23b40d486c7026a 0x1a2415780cb1802 0x2f646a985611a7a 0x13a412c833114c6) (w 0x1a2c4db870713aa 0x18bc3de898f0f8e 0x119c2fe8669068a 0x18413280e919a6)))) (q (q (q (w 0x3e002800b001e 0x12e202dc5e700b5 0x1864c789d50dda 0x22542c189730b11) (w 0x1c4c4958bfd03b2 0x28ac35840678df6 0x15644868a1d03e6 0x71c0d9850114be)) (q (w 0x211444a8061039e 0x21ac41f880d1662 0xb2c166898f0a92 0x19c1c9833113aa) (w 0x232424d8331044a 0x2ac21188a50a92 0xd0c1a285f71166 0x17c58b87dd031a))) (q (q (w 0x2c00780030012 0x4ac64b4061800a 0x2d3427d87350662 0x8c41a288b30c96) (w 0xf8c45f84390b82 0x170404f85890782 0x18421c8b6d15ce 0x2c5c2fb85490cc6)) (q (w 0x14005800f0006 0x1d2449783b28007 0x273c4a18452800b 0x18c43de87c50f1e) (w 0x3d406b84230bb2 0xca411885730766 0x129c27c84ff0c9e 0x182400281470cce))))) (q (q (q (q (w 0x1600480030cd2 0xd9c5af801507ed 0x2406180050017 0xfda002c003094e) (w 0x28d4485800b157e 0x26f42ea8243067e 0x44092400b894e 0x67c0678102801f)) (q (w 0x282c41388b110ee 0x2a6c0cc88a280c3 0x2cec48089cf00c2 0x1eec3e282530f1e) (w 0x18c43d587bd0f86 0x35c07a818b0742 0x21541d98423085e 0x129c007817307d6))) (q (q (w 0x19a430485d9000a 0x22a2030c0090006 0x2b2033c8b10ce2 0x1c1c0338af3068e) (w 0x4ac1f286330f7a 0x18403680dd0766 0x18242ec8005094e 0x1600480030cd2)) (q (w 0xecc52384c114dd 0x18240028a190afe 0xc253800f0cd2 0x15dc1d940058012) (w 0x186253818f031a 0x24253800f000a 0x201c08540058006 0x27543838a2f0d16)))) (q (q (q (w 0x18cc3de87c30f8e 0x193c32583c107ca 0x63c40983b30f56 0x3c58b8b53068a) (w 0xc002800b094e 0x6c163406d8012 0x2c07683f10032 0x314a03cc0030012)) (q (w 0x1e4002409f8b5a 0x1b04457407980da 0x1b0467b8b148143 0x3d468840ab8142) (w 0x1f1c34580aa8173 0xf0403c80b90c62 0x2400584a7001e 0x1400186690bb2))) (q (q (w 0x2a6c307407980da 0x1f1448089cf158e 0x35c07a86310f76 0x2c00780790766) (w 0x1400184a70012 0x2fe198830e80f3 0x13fc2df812b0462 0x199c04f80ed013a)) (q (w 0x18bc05087bd0e0e 0x1e407e83b30782 0x19a42ec84a7001e 0xc002800b00da) (w 0x15c417140a18012 0xbcc18181d90412 0xf7405c8a9305da 0x24cc4e780a107ea)))))) (q (q (q (q (q (w 0x1f0c3e2898f13aa 0xecc1e0862f0f7a 0x129c007807901fa 0x19a42ec806d0012) (w 0x1d9429440798006 0x353429b8d3b0d02 0x2c5405585e50bce 0x1a2c3b787c31266)) (q (w 0x13a431887c50f8e 0xd140b984c30cb6 0xdac40983c10a02 0x1b41d983f10172) (w 0x63c002800b0686 0x129c004800f00f2 0x23408440058006 0xecc04580f109b6))) (q (q (w 0x2e25383ed099e 0x24044e782db0c1d 0x2c31887bb0f8a 0x32741a28009088a) (w 0x141f683b301ae 0xba4512400f8006 0x18041d9800f140a 0x140018c9d07da)) (q (w 0xeec2e28892801f 0x76408c811b146e 0x15ac1d984cf1602 0x19a42ec848104ae) (w 0x164c37784a70012 0x3c31787c31266 0x1d7a036c0050006 0x1e61e087311632)))) (q (q (q (w 0xd1403c8b250765 0x28bc499890100da 0xf9c31787c30f76 0x2c9a036c003001e) (w 0x14001806d09b6 0x1e6273839680db 0xf84046ca9710d9 0xc253806d00f2)) (q (w 0x1b600780050116 0x2403688590e1d 0x1b600280030116 0x1ca439085c504dd) (w 0x114c171897d07aa 0x1e3c4e783850412 0x13cc4e8898f13aa 0x281c3de87c50aa6))) (q (q (w 0x18bc1fa8231047e 0x3dc27380b501b2 0x1eac286864f01ae 0x11ec27b83b3099e) (w 0x199c2ec847f0902 0x130c27483630d6e 0x140018467094e 0x1e6036800f0dde)) (q (w 0x2c52050c19b0f39 0x273c3458453017a 0x1ef43e287c70f1e 0xecc06b80f70c5e) (w 0xd14050842308fa 0x1b403c88590cd2 0xc04584a7001e 0x8c4018400f800a))))) (q (q (q (q (w 0xd141e083e10b7a 0x19442a812b0c96 0x17344d888f90e46 0x129c00785fd0872) (w 0x1efa002c0050006 0x10ac51c400f90b2 0x22c25383ed0532 0x19623e80a08063)) (q (w 0xfac3ee814701b9 0x22fa036c4a707da 0x235c08e86ab07c2 0xa446d853900da) (w 0x1aec3c785a480db 0x193c1948a610462 0x13fc27c88830846 0x51c66d80f50bb2))) (q (q (w 0x35c25383671262 0x298437c86b880f3 0x327400583451106 0x2e3ee80d7114a) (w 0x235c355808d117d 0x1b41d980790016 0x236c29c84a70b8a 0x1400180090052)) (q (w 0x1b62bf808e8017 0xaf435b87dd015e 0x220c2e2813a80f3 0xecc28080d701ee) (w 0x11fc24088d709ee 0xa446d80790c02 0x1adc435883f094e 0x1400180090016)))) (q (q (q (w 0x14cc0ca8a668017 0x1af43b7868b021a 0x1e443ca879704a6 0x13e40cc85010f56) (w 0x67c06b80810846 0xf9444183b310aa 0x129c33888bf0172 0x22940b9883f101a)) (q (w 0x18242ec88db0016 0x243ee80610cd2 0x3132014c0050006 0x15fc1d98a4701f2) (w 0x19a4304802901fa 0xc00487dd00c2 0x129c0324029800a 0xc6018800f0116))) (q (q (w 0xc41d980f70229 0x21643348345001e 0x2c45980030052 0x1c1c185400f800a) (w 0x8c45a683310e6a 0xf041f28871117e 0x63c40983b30a1e 0x2c5c2fb8549068a)) (q (w 0xa63ee88b3094e 0x10241038301146d 0x192c1f884db17c6 0x204c1a184d10f56) (w 0x129c3348663031e 0x4fc44a80250fba 0x9645980290782 0x2d3445f80b90229))))))) (q (q (q (q (q (q (w 0x17642b4878912da 0x1f742538537004a 0xd1c1e0802911ae 0x220a012c8a51166) (w 0x941d980f50166 0x963ee88b3114a 0x4ac1188707017d 0x2d3427f85bf0e6a)) (q (w 0x22cc45f809d01da 0x27c07e83b30782 0x129c1b586690cce 0x344694856c8053) (w 0x2a4c04781d90662 0xa405c83dd1106 0x235c45984a70a6e 0x176407e83b30782))) (q (q (w 0x9402f836b0cd2 0x1400180090fba 0x2d32012c00f0016 0xcc445f82311986) (w 0x192c1e083e10b7a 0x23e41a288550256 0x17f421c85cd1362 0x129c00780250e46)) (q (w 0x1400588b30006 0x1e7c1db80fe8007 0x206c42385390b8a 0x942002c87b1102) (w 0x2d5a002c0051232 0x2e328865504ee 0x246c06f80050a02 0x2fb42028173068a)))) (q (q (q (w 0x12644f584ad07de 0x15e4320818d0aee 0x17dc497806106d6 0x19ac333801d148a) (w 0x1e72002c003007e 0x162c19985850c4a 0xb400983ab007a 0x27ac01f80090022)) (q (w 0x29142fb85d90cd6 0x3e0028003003a 0x27ac01f800906a1 0xdac00e8a450bee) (w 0xc3358667001e 0xebc614890c8013 0xde4093815714be 0x1c544db8b3115ae))) (q (q (w 0x1bf44c786df0dd6 0x24ac37d86ff0e02 0x16140ec89a90cf2 0x47c17e81210c7e) (w 0x1eac287825301aa 0x6240c783450722 0x14c0d284990c4a 0x144a4803f00ce)) (q (w 0x2425784ad0106 0x199c007836b0bb2 0x7452285f70cd6 0x28f424988e10006) (w 0x252400585010a1a 0x2425684af0106 0x17dc33589eb0cce 0x14001801d148a))))) (q (q (q (q (w 0x17dc0078061001e 0x743358a450cce 0xe6c1f740038006 0x44009879a800b) (w 0x145c4564009802a 0x160c2d684f68017 0x3e0db86290c4e 0x107a012c0031159)) (q (w 0x22d42618331068e 0x18f43574029914e 0xc645a8331110a 0xad417881f9112d) (w 0x67c5f48383068a 0x1abc4ea87130526 0x22d41988885003a 0x2142018c03101ae))) (q (q (w 0x1da4591819514f6 0x263c28c86f70d16 0x140c6608bc30ea2 0x22144218811033e) (w 0x17e0608292807b 0xbec469849d0079 0x17a030c2f7114e 0x17e17b806105f6)) (q (w 0x18602f83c30039 0xbc06580d319c9 0x14ca032c1cd128a 0x28bc3b4840107f6) (w 0x234a033c74d131e 0x25045804079893a 0x126c461408183c6 0x118c288408d893a)))) (q (q (q (w 0x27e303843e813b 0x1524050c58d0629 0x2be2c686428157 0x5b2059c38707a9) (w 0x31c45fb40b981ee 0x12f425c82c90a02 0x2f6197874b0b66 0x1a441978a49008d)) (q (w 0x2a542808bc70cb2 0x210c40885c30b9e 0x2fe378874b10de 0x13b425e8b310c09) (w 0x73c05f855b0c42 0x210c40881cd038e 0x2fe3a585b310de 0x188427686050979))) (q (q (w 0x2fdc4ac85cf0ba2 0x20442488401017e 0x264c3a5886f1086 0x2fe1fa82670b66) (w 0x2874061c5cf0f09 0x33e28b889e8193 0x3561988be70ec1 0xb62015c02b0225)) (q (w 0xd4c44f40d98556 0x2e441558c9481bb 0x305c001808c81bf 0x3962428b0681c3) (w 0x25d2073c6c30221 0x12b4257821903e6 0x21c48340eb8c4a 0x3b62a6849509e2)))))) (q (q (q (q (q (w 0x8541ff85670719 0x1db436e89931676 0x1140cf85330ed6 0xe0a022c2b50922) (w 0x227a078c19d02aa 0x147428988a70006 0x217c001886e81f3 0x260c32e83a881ff)) (q (w 0x1cf44c9868b0f46 0x31ea081c49117a2 0x4261da849113a6 0x22e208aca230139) (w 0x23044da80c10a2e 0x14ca08ec66b0237 0x9740ca8491043e 0x14841a9837d0702))) (q (q (w 0x1d0425383f6823f 0x4428e85170fde 0x21c2090c0150026 0x29aa035c06b0486) (w 0xc3ff41238a3a 0x1043a484d4824b 0x4a600980150022 0x44009801500fd)) (q (w 0x330203fc12909b2 0x14cc095c76b0e96 0x1fc00e88610a06 0x1374487863f033e) (w 0x4a426c86610922 0x4b401d81bc825b 0xee00980150022 0x140c01d804510b9)))) (q (q (q (w 0x1fc03e801d10c2 0x137448784d90cc2 0x114330403b8252 0x1f426e890f09b2) (w 0x4a400e88610a06 0x1fe2e78066808b 0xed44aa84b90ba2 0x218424e8503008a)) (q (w 0x1984248807d003a 0xf3a022c12909b2 0x137401d80450b1a 0x4400a812909b2) (w 0x2cec1d4403b8026 0x4943f740458fae 0xec3f781230076 0x48e55a82ca8077))) (q (q (w 0xb40a685390011 0x4c00a80110082 0x140c24e8bc28013 0x4e34286588023) (w 0x2603e800911d5 0xc430849d101d 0x484535803b0fba 0xc430849d0012)) (q (w 0xec3ee812114d6 0x562e288bc8013 0x22016c3b510f1 0x1634000404186d6) (w 0xdc16e882280fb 0x76436a4121806a 0x2db2092c5d90b0a 0x129c27b816b0d0a))))) (q (q (q (q (w 0x22094c9b10872 0x20e0418087010a 0x2302042c503113d 0x92c6b140878a2e) (w 0x21f41da8a00825b 0x4de45c864509ba 0xcf43b983b10175 0x67c5f48b2913c2)) (q (w 0x4dc17d887d01a2 0x20cc42f88010922 0x148406e82df1172 0x293c43e40bb8a46) (w 0xb7c45c80bb172a 0xfc28085171082 0x140459588848177 0x263c3b482df1182))) (q (q (w 0x234c67488851982 0x2ee01f88410176 0x146463a87a10e21 0x21fc44088471036) (w 0x13b4087887d10f2 0x8f209bc62d14a6 0x2acc299819504ba 0xd40c0889b0702)) (q (w 0x29840cf8b2b1416 0x21fc10788808277 0x1a2c3b4813b027f 0x1d444c7899d0d86) (w 0x1d9c16d4137826e 0x227c43e80d71656 0x126424e84d71172 0x4de16f8ce9026e)))) (q (q (q (w 0x14cc1c0833d1781 0x48450581811566 0x1b0c3458769021a 0x1d444c7819f1202) (w 0x41c0688a530e8e 0x16c5918d00821b 0x95c16d847113f2 0x49c30a8bcf07ce)) (q (w 0x28bc37b813f1682 0x240450d89291676 0x1d343a8899d12b6 0x22da09dc08d0e8e) (w 0x12e41da88b90a26 0x21ea09fc08d1682 0x4ec09f887d0a26 0x17f409b808d021a))) (q (q (w 0x2449684670c02 0x1764152834506ce 0x2ec3318a750cce 0x2205dc03f0a02) (w 0x27ac333836706ca 0x27444c785b6821b 0x4ee22a843c826f 0x2ec09fc66b1081)) (q (w 0x69c4f84141807e 0x51657d8a9512b2 0x25144aa81cf00fd 0x1fe3c384910a6e) (w 0x230446c8267093a 0x16cc0a2414791a6 0x17442e7814b00ce 0x12441da85371406)))))))) (q (q (q (w 0x20cc45c88cd0bc6 0x51c28b880110be 0xbec15b84dd0786 0x2ec33585010412) (w 0x5da0a2c141007e 0xec43788b3b1646 0x2cac4f0876b0eda 0x51e068819f0922)) (q (w 0x21420a4c49f0da9 0x263c3458769032a 0xcec0a484bb0ea2 0x33c06e8be9067a) (w 0x51c45c84d90372 0x200429185210bc6 0x145c0cf883310be 0x39445c414781a2))) (q (q (w 0x44c59585330086 0x1d444c786c30ed2 0x2d4408e4043833e 0x10c529849911ea) (w 0x21f40688147119a 0xe8c08e40438a2e 0x229c3b482f71656 0x1274660803d131e)) (w 0x51402188d3110a 0xfc05d866b0a02 0x3d8282 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,11275329595),(1,2089179),(2,963883583579685063),(3,792306108178103035390045765636),(4,13825851550),(5,119859250716730),(6,45084876021785),(7,586854611573502312442330767523),(8,6107201561),(9,129207381754012),(10,128656283115592),(11,4665489063923407512143168527319176),(14,16711991515),(15,10330568524683647590420),(18,140200215527482),(20,9371783759040902840407),(21,1535745066797269000),(22,109961363890200),(23,45084876021780),(24,76775977010468245275345022),(29,136903023509662),(30,136904030249129),(31,16711901371),(32,1148531167496429742),(34,210563859292201),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,13423018121),(41,13423149193),(45,196819494035503),(46,14610163604140780027908),(47,1144051206966288510),(48,9372067506162687615102),(49,1603410123627642938),(50,15287785297302983351909688584100167684),(51,844302915038301849454167556136),(52,71335294362929935181734050),(53,1071985919098577069),(54,77077839584549566758142111),(55,136904835817669),(56,13691617436),(60,139652607492179),(61,14942214005766452543494),(62,1121524415823077435),(63,31133234465858914773139496),(64,33249260510064489745686564),(65,13020446866),(66,119858982002742),(67,139651399245896),(70,14631485523),(71,9408807852129016660127),(72,76773504844988201302474812),(77,103915862737067),(78,130306960736412),(79,70730720777161780380655810),(80,9187519004478375608489),(84,52178486636574304610812633008891363332),(85,9187537021625664159913),(86,1053952276182188086),(87,1153058409308160169),(88,229255422902340),(89,12027664488512367419461),(90,1148521271623344298),(92,65289927187904617560293512),(94,1896060527999221821),(95,231464244330569),(96,139654688628923),(97,1747456580682645508),(98,169328817414163),(99,486442641329299481),(100,32946881165935925746778116),(102,6896289163977934963549565339353092),(103,119858982281270),(106,32439284269076),(108,11438125340064792109094),(109,2545817330752501710854),(110,981884782848458815),(111,139650460467263),(112,14362329171),(113,202317522362413),(115,1950076232515371016),(116,14362288135),(117,70126220919816526245724329),(118,8781695141208124833938),(120,175925081907227),(124,12214526006),(127,8456454161),(128,1044962122311000235),(129,571997289414205465),(130,170431214968879),(132,58828771368985),(133,1477290641423122490),(134,140754603008187),(135,10201530373),(138,130307833176282),(139,75264192600717190279798952),(141,1144051207972782152),(143,7140200500496618877720178548850692),(144,20805238791),(145,169341971439652),(146,591805464999363104323687399479),(147,22952984583),(148,1058472920723677391),(149,23690174489),(150,1058449279075770522),(151,9187550532427431878822),(152,1062180362358285082164988190740),(153,7018411948854286449054533474811925),(155,126034501655466353759485958),(157,121510666264775),(159,141303956062422),(165,8518926503552091925399527760117764),(168,27984732180),(172,175926021586973),(175,66525956964381),(176,1612358492768493638),(177,1053925882802454587),(179,1044962121035882659),(182,7969822186296669520008),(183,121510666272957),(186,435579043755315770397467999636953747382290),(187,61146719064304150249773517953772339204),(188,111232982473814757773639728),(189,13577857590521580322922),(194,102266595188891),(195,195719647010851),(202,175925551816736),(204,199018987479114),(214,15385025933329542971427),(221,569483248557709473859642834972),(225,8523309097),(226,2029326516585909895176),(228,12544605708823734927414),(229,139652339548218),(233,69823546702512806597869726),(234,11544076450),(235,8560329705974667042978),(240,1612358492499599401),(243,129207382008003),(244,9371783759040902840379),(247,65304815857148778797689179807819022340),(254,8560329705973593170078),(256,69823399128553068216696982),(262,1153051812507123899),(265,64986552030362042941857945),(266,162730472685576),(273,118478825963314075041660934),(274,5838962717),(279,140753260732603),(284,70729318639943150436868250),(285,572016533485207614),(296,963872585039921214),(301,1486237360290619461),(304,932356736383549611),(307,139651399532613),(309,56631023517769),(312,7181246505),(313,56631023558729),(318,1144006672785457259),(326,23891632173),(330,1144045712696787135),(337,8634040096882087157866),(339,9371846801739104632914),(341,139650191056955),(342,127242099025744064877215748),(349,8560262140983932141704),(363,1071983718196240547),(367,1153058408234557609),(370,69826370822170),(393,131405465313438),(395,140204444549336),(398,8671014676765800259753),(417,1058466322043101370),(427,9371702677753190645842),(429,210015244214319),(439,139651869827258),(444,19865600017),(447,24696946767),(454,202317522083888),(456,140753193631930),(458,24764047401),(460,129206710657187),(465,1121514518205628585),(468,202317522083881),(470,8121049156),(473,120410953269398),(476,233653469503535),(478,139653681111143),(479,127007687368867),(481,1121523315305283753),(484,1121515067961319577),(490,12027664488512367419458),(492,12027736550504854511682),(495,1153061707843035311),(503,963883583378350274),(508,3800470679781775056964),(509,342297763620593673),(518,140204444598462),(519,176478864670761),(524,1121523864993865881),(526,579387977797812130688010534940),(530,1896059428487593992),(547,1058466322244468931),(549,6896781920933231622719789766590468),(551,1071984270166810819),(556,572013781686083625),(566,534854781365651207139991150728),(568,23891599405),(579,153933775577096),(583,60480388128809),(601,15348663965057452326967),(610,186923151409181),(614,187473981136964),(630,22817685533),(631,13355938164705535516714),(632,127008828154002),(642,186923084300365),(659,120960038035642),(664,53882244448281),(673,69520023853916902279889046),(682,435579043755315770397467999638603014823954),(688,175942530482221),(701,1603399128510718038),(703,77077839584549566758051999),(718,1076488969238724799),(724,107214867447987),(725,1153061708111470767),(729,3449189),(741,23891632205),(742,140754603040975),(747,169336066211899),(759,1153058407294886057),(762,2555858464789129534723152861593606),(771,1044962122311262411),(785,28991832146),(794,66526628167700),(804,9445854489604351402137),(806,8560329705973794521246),(824,7382851657),(827,14647012050793696116740),(830,14942159955973048942596),(831,14794631044877875544068),(834,15906726044),(835,58830784970822),(837,3547457),(838,27716763730),(841,3252489),(842,20669898772),(844,2523181),(845,20669898793),(846,1121525515335098537),(848,14942204997467551956996),(849,14351918195407746891782),(850,59380205314121),(851,14610172612439680614406),(852,129660688624812113319378964),(858,193141617527008043445176549380),(862,3449113),(865,3547417),(866,14648047899600256008216),(867,3219739),(868,4161232921),(870,28454961234),(871,28253634642),(872,28723396690),(878,3449129),(879,3481897),(881,3547433),(882,3219755),(887,15705358435),(888,3449141),(891,3547445),(894,3449143),(897,3547447),(899,3416379),(901,69826169520169),(908,12819243180),(909,202317522362409),(910,3416411),(911,27985199186),(912,3219787),(914,3318087),(915,3187015),(917,3252551),(919,195720318345284),(925,175925887311897),(927,136902687924377),(929,9187320822454331687062),(933,3449173),(935,1153061698178310169),(937,140754602614943),(939,17114800239),(941,60480388161609),(944,175925820317728),(955,53881573179417),(963,186923151482953),(966,56630352240681),(967,3416427),(969,3481963),(978,119856968712213),(981,14832853164),(982,124258908332215),(986,463903750927867945),(996,102265856147493),(998,1121523314298650777),(1009,463924643528065031),(1013,180876911280196),(1019,140753260478620),(1020,202317522370607),(1036,195720318378052),(1038,1630362445917511754),(1040,180333329301511),(1044,140203236245679),(1050,8523413693780588830886),(1052,8117553787416043864223),(1054,139652607492183),(1056,17047437526),(1058,20670013481),(1060,927843789497942074),(1137,8560329690579088072873),(1138,7969961829224420925593),(1139,8560329705973257412771),(1140,7933050311282644942999),(1141,8120975442),(1142,14462598659850004201478),(1143,1582191371073917402547305542893572),(1144,2089281327771555914135819929124868),(1146,1121523315238387913),(1147,22013345799),(1150,66527366266918),(1152,3383607),(1154,7932955736241568293017),(1156,140204444573927),(1158,14351864145614343290884),(1160,196819762864166),(1161,14499483139698522718212),(1163,17114800318),(1166,23891640325),(1169,129208120131762),(1171,1396163717401862169),(1172,3481957),(1177,3481959),(1178,2941239),(1183,17181548747),(1186,441403346520670244),(1187,13691756731),(1189,199018987479082),(1192,1724912746170343449),(1194,486445390779531337),(1196,195719647010852),(1199,9187518980837935972488),(1203,1044962120432017571),(1206,3514697),(1207,2523141),(1210,70126220951341722899071142),(1213,20737482834),(1215,3383679),(1216,3137657),(1217,175926021529625),(1219,2924853),(1220,2695449),(1223,3416405),(1225,3449161),(1227,22884417556),(1228,2924885),(1230,3514709),(1234,66526628167748),(1236,1053959971824058454),(1237,2941209),(1238,1873541430350741512),(1241,13758865594),(1242,900822190257070152),(1244,1121523864993988761),(1247,170432825581606),(1248,8523224525002509721750),(1249,210015244378174),(1250,19864559623),(1251,2629753),(1252,14315092277748352286724),(1253,126458199302230),(1255,3514649),(1256,3416421),(1258,3416373),(1259,2302073),(1263,202317387923497),(1264,414375150746861588),(1268,8781695141208057897161),(1269,140754603008207),(1270,1148521271623344282),(1271,8781695141208057634985),(1272,196821105041446),(1278,1144019321196175518),(1281,60480388087881),(1284,4899282969),(1286,2892117),(1290,50582434381849),(1292,9408915964910835785879),(1293,3383639),(1294,1751954682080706564),(1296,1071985919501590726),(1297,15906717853),(1300,170435509993527),(1302,8523224525002509672598),(1303,3481929),(1304,66525956964372),(1311,70126220762173494508462216),(1314,17114800366),(1315,1040435979809480854),(1316,20670021657),(1317,66526628167705),(1318,486442641329258516),(1319,6174613529),(1322,186923151450137),(1325,8523364145386782736542),(1327,14315015698961427202052),(1328,18790686742),(1329,20670013476),(1330,8523251547150365376681),(1332,153933305790472),(1334,175926021677081),(1337,7010591510957521100953),(1338,140754602647735),(1339,175925551824927),(1341,175924880646176),(1342,170435510526007),(1346,17114316911),(1348,8523301092793580413097),(1356,7382851625),(1357,170428262178838),(1361,202317387866160),(1365,7181320260),(1367,59380205240356),(1368,66527702040612),(1369,175926021685273),(1371,1076488967493869762),(1375,1058450378654703779),(1378,13208364209366475874383),(1380,9187302805307043135638),(1381,17181958255),(1383,8117553791813754798236),(1386,9445854480257496055977),(1387,186923151450180),(1389,22817759305),(1390,202317522370601),(1401,172627486793754),(1402,1612349146650828835),(1403,1071986469458731210),(1404,53880969199657),(1405,3449191),(1407,4058747620859293655081),(1408,13208364209366475661353),(1409,20669825049),(1410,1121523864994128056),(1412,9150639029325103300719),(1419,140203505017022),(1420,196819762864198),(1421,1612349146919657510),(1425,2523165),(1429,193520221102105),(1430,1144024267790418046),(1431,51509674140279809521464314398301536260),(1432,22817685581),(1436,210015244632123),(1437,3481969),(1438,1040450275608510659),(1440,1153058407294771353),(1441,3023169),(1442,1144050657277575288),(1445,1148531167496429731),(1446,22012305478),(1448,186923151335444),(1449,140754603040999),(1453,1720501515855061054),(1454,1441212909090226208),(1455,1148531167496462499),(1456,1071985919434211494),(1457,170431751839791),(1465,59380809293897),(1470,17181671533),(1471,25703497810),(1472,421968579764885573702872710316746273325062),(1478,117660227166266),(1479,1153058409308414153),(1483,17047027771),(1485,202317387866153),(1487,1396185707433091094),(1489,186923084300313),(1493,7932955736791659724953),(1496,972895731106373785),(1499,119858042757160),(1500,202326044909616),(1502,1751945887061426180),(1505,50583038099481),(1506,27985199140),(1507,1769965783800217604),(1508,1769960285570908164),(1509,195720318058537),(1511,24696963149),(1513,129206710624419),(1516,21475319839),(1518,20670013469),(1522,17181958207),(1524,4161241113),(1526,1153058409308299417),(1528,175930383753241),(1531,195720318099492),(1533,124259512279187),(1536,20106155578099720460747616279288922116),(1539,136355146301539),(1540,19864559633),(1542,8523364151435908800665),(1554,8670965130570749173946),(1556,22817767443),(1557,1121514518809600153),(1564,25234964487),(1568,139650460352638),(1569,12101455968956655894536),(1572,1603422219597004868),(1573,8338901217047823794363),(1575,28253675602),(1576,128657222787178),(1579,230905965142041),(1580,24482445145825900224364548),(1583,10256777031044749778965),(1585,202317522116677),(1587,9777116656828877504516),(1590,21475344413),(1593,23891386409),(1595,210015244607550),(1597,23891632201),(1599,24696963089),(1601,169880049975316),(1607,180333329285137),(1614,140203236384958),(1615,50583038296084),(1616,589329282504779927391449628818),(1617,27985068067),(1618,59380205240388),(1619,66525956964377),(1620,28253323300),(1622,3023205),(1625,1342104577746755623),(1629,20871659602),(1630,1603410121479520324),(1632,22817759257),(1635,117660227461178),(1638,139654621479032),(1640,106663500800151),(1642,170849024859902946555495235588),(1643,139653681725608),(1647,34088887386148),(1652,1153058408234295449),(1653,162730472685604),(1656,66527702040617),(1657,120960977551539),(1660,169331032367140),(1662,1612349146651181135),(1663,1657495094422855727),(1668,8523702313),(1670,8486340043503917629498),(1673,927846539149631651),(1674,1144050657008746559),(1675,14832697541),(1685,1769964133459124247),(1687,572016533485445199),(1693,196819494387719),(1694,21475344401),(1703,117661166985288),(1706,180333329326097),(1707,9740425851558095552521),(1708,21475328017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2108574 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2102021c8e31381 0x1f3401840bb8746 0x17c05d801d0182 0x2ee28188d28063) (w 0x20a072c01d1081 0x230208ec4ab0952 0x32ec16c4141817e 0x17945628616828b)) (q (w 0x52617a8a72828f 0x194a0a6c58d0831 0x23a20aac65102de 0xaec26784d50116) (w 0x16ac3a980088117 0x27432941578b9a 0x40c444409d8caa 0x1634471415b9152))) (q (q (w 0x59628b88ce82bb 0x315a07cc0f91139 0x14e40b2416f8d9e 0x22b20b2c00b02de) (w 0x37c0b2849d0d92 0x223c504887c82cb 0x1e34462416f9172 0x21f20b8c8ab111a)) (q (w 0x12744474181893a 0x63624e88cc8313 0x21f20c7c0cf114d 0x22e2006c88f001a) (w 0x3444cb4087810e 0x5161a381448323 0x64e32989b302a9 0x66e4568cc110ed)))) (q (q (q (w 0x20d20d0c66b0219 0x2e8c46641a383e6 0x330446741ab90fe 0x19ac01841af9102) (w 0x283459541b185be 0x22ec0d585030367 0x63643f88cd031a 0x6ae6608c7b10f1)) (q (w 0x6d61c881150325 0x19ac5a9810d094e 0x2d2c1f682d6821b 0x17f42ff8008836f) (w 0x22a428189548373 0x1a9443c41bd915a 0x6340de86c910fa 0x64c2e1818d0a6e))) (q (q (w 0x126448b866b068a 0x22e20dec10d094e 0x1d1c0d781ab0ce2 0x198c2ec868d0eea) (w 0x19ac0de8b5f0b9a 0x129c24c811d122e 0x6f45af85cd0dde 0x43408e89170cd6)) (q (w 0x45608a8390821b 0x28631486250141 0x6ae46980111109 0x46c15385170019) (w 0x4ae0958b2a801b 0x6be46988850176 0x22b406781f10e85 0x29845f8811f01ae))))) (q (q (q (q (w 0x263c361868b0ed2 0x67c06884bd0ea2 0x2004419885f10fa 0x6bc0068517076a) (w 0x129c08e84990236 0xd4c66f400d821a 0x12ac17c80b881af 0x84c02940b989ba)) (q (w 0x47431482f90172 0x32c06440b9801a 0xbc4a28aa301a6 0x2fc15a81cd0f46) (w 0x2044421886f04ce 0x43605d88971182 0x20cc42f80c91545 0x25143d180230196))) (q (q (w 0xed405e802f0a2e 0x73415a80d7067a 0x21e0678bb7010e 0x2f432c87a31771) (w 0x73415a8cdf065e 0x22e444780dd076a 0x43404385010a06 0x129c33584990172)) (q (w 0x2f6335874e810f 0x7f2057c2fb015d 0x182c55b808909e2 0x3b404f40c988fe) (w 0x335a04fc0c9089e 0x1634064c0030182 0x740018457013e 0x3042c68cd681db)))) (q (q (q (w 0x27a086c003003a 0x3b432c810d1366 0x3b600e80030182 0x4ba044c089159d) (w 0x75c0b381f30c16 0x304679862b0112 0x22600e858d0006 0x4362a5854d0105)) (q (w 0x434076808919ad 0x22600180c1003a 0x288c32c816909f5 0x242044c0ed0112) (w 0x30406f82510a3a 0x8ec15140918006 0xcbc32c85c30052 0x7e406f809104a2))) (q (q (w 0x135c66b858d0b0e 0x10fc23e84f9016e 0x742118527156e 0x30404484af0032) (w 0xbdc1e140198006 0x12bc00c84f68053 0x20e44fe40198112 0x2461da81028113)) (q (w 0x335a05bcc7718a1 0x3b600180c10e7e 0x237407082671555 0x17740228c768207) (w 0x11645888891152 0x37c29c8b7f016d 0x3040818c510237 0x47e00c80ed0006)))))) (q (q (q (q (q (w 0x231c097c49b0af5 0x2dc3ea85b30936 0x30406f8103023e 0x47e00c80ed0006) (w 0x7408f814d0191 0x2e6c460411f8032 0x15d45fd4167912e 0x23944dc805302da)) (q (w 0x129c26e814d01ee 0x11b20b4c2f9003a 0x5b60b684f9030a 0x3040b686390721) (w 0x3b40b482f90006 0x47c5fd862b0032 0x13dc293809e82db 0xc0608bfb02da))) (q (q (w 0xbba04fc11f003a 0x43407782ed0112 0xbe400186270a96 0x3041df809f0113) (w 0x47c00c801d0006 0xfbc14a8ca0813f 0xbbc17580f306de 0x12b4257808303fe)) (q (w 0xc06086250c52 0x47c0b482f9003a 0x13da077c01901da 0x18ac041815d0736) (w 0x27c044805317f6 0x3b408f80ef077e 0x6400e80030182 0x2e5c0228c408033)))) (q (q (q (w 0x46a044c0df008b 0x31dc3ea85b3025e 0x40c0018c5101be 0xc0608089029a) (w 0x353a044c0ed003a 0x314408185dd0ce2 0xc04481690206 0x129c47a408981da)) (q (w 0x2202076c01d013f 0x1c7c345853914da 0x126c05b87d30fb6 0x19c44da40b784a2) (w 0x3b40b180ef8bba 0xc060834d016e 0x3b466340b78112 0x30405b88b101de))) (q (q (w 0x285205bc0890006 0xc4060c8c104ce 0x32405b8003110a 0x6604480190a02) (w 0x257c51f826d03a9 0xe8c1df80510113 0x134205bc58d05ee 0x32625384dd01ea)) (q (w 0x2262c682f70111 0x64094869d0011 0x23d2076c01d0192 0x162c1f28967023a) (w 0x18a4516811c81df 0x3ce17c80f71856 0x162c1f2812513d1 0x43659e8c4a8207))))) (q (q (q (q (w 0x2aba08dc4dd062d 0x14c00b411f839a 0x20a00bc0f705f2 0x2332029cbfb17a6) (w 0x1a9a092c88f08b2 0x57633b812f869e 0x58e1f084db09a9 0x20a051c0a30105)) (q (w 0x3ec04141698582 0x50e0a1808281f7 0x5a2041c13d0105 0x5a6544813d857e) (w 0x74a0b6c5f715ed 0x50c11c4185895a 0x6f615f8212835f 0x182075c4a701d5))) (q (q (w 0xb5406c40618006 0x51e29b814681b3 0x12ea00bc0f3002d 0x30c4ef402b8056) (w 0x29dc0ac80070d46 0x18845e24159856a 0x70606582ce837f 0x197a0e8c4db1761)) (q (w 0x61a0e9c5eb06aa 0xf620c3c8a90a7a 0x1c9c5a685210a3a 0x75629b853b14be) (w 0x10044ac81cd1aad 0x2ef43e18a2f03aa 0xed441381870c5e 0x22d4489869114be)))) (q (q (q (w 0x1fd424888ad0006 0x52a0eac8a910a6 0x2fa42ec8047084a 0x14c04d80df0b76) (w 0x163434e80eb0c56 0x214c41387c9039a 0xc45a83b50fea 0x742a488a90922)) (q (w 0x320c168409b865e 0x157c3108a1d0196 0x19640f3832f0136 0x18c1da87f5104e) (w 0x10ec051409b9152 0x3ac31584f7001e 0x156c4448a1d0b1a 0x209c04d85c31796))) (q (q (w 0x152445483b50fea 0x752007c01d00c6 0x1002031c5cf0ba2 0x1a3c0ea8047091a) (w 0x156c5fb8a1d039e 0x329c06580631796 0x1fd4413815f1462 0x18bc3e18a2f076a)) (q (w 0x142c06140639152 0x18c3108bbd0ab6 0x1fd44298827030e 0x3a031c8a9076a) (w 0x2f1c061800f8d22 0x214c2e785d10a16 0x3a04dc5010fea 0x1fd44298509178e))))))) (q (q (q (q (q (q (w 0x26c5fb81cf0a02 0x73c28489c91152 0x18c459809b17ee 0x22b445487f510a6) (w 0x2c43d08aa2801f 0x18e1da85d10566 0x1454012c0251169 0x6fc651409b8a42)) (q (w 0x14dc08f415f838e 0x64c2e18b411112 0x61e456849d0cd6 0x22b40c385171169) (w 0x2a0c3c8af003a 0x2e320eac8b5003a 0x22b40ea866b19d2 0x5c68641d5803a))) (q (q (w 0x75645483b503aa 0x7520ebc50304e5 0x22bc0eb88ab09ba 0x756454801d115a) (w 0x754281812b10ed 0x75600e88ad1152 0x75e38a8be50701 0x26c0eb83b70d69)) (q (w 0x67c3a58a4d0a32 0x21dc0cd814f01a2 0x64c0c385c30d0a 0x14dc3fa8853104e) (w 0x22b4457849d0cd6 0x19ac0da81d5003a 0x2c45a409b803a 0x5a005c01d0136)))) (q (q (q (w 0x5a4055401789ba 0x22d404f8cc68137 0x61e00580ab8006 0x187c2f586a30185) (w 0x75624886b502ee 0x27443d085230a42 0x22d40c388a9001e 0x142428588ad0006)) (q (w 0x1fd442988270a06 0x61e0f38052801f 0x9628e85130049 0x22aa029c54900a5) (w 0x170c3f54025804a 0x4041e085bb0216 0x4a4424864d0bf6 0xed428b88ad0192))) (q (q (w 0x3c45480450a92 0x22d416a80df029a 0x2c26e86410cd6 0x11408b8102808b) (w 0x190433588b501be 0xb5400584dd029a 0x29f41164045804a 0x260c1c088890552)) (q (w 0x1dac3b986fd0d16 0x136445480511656 0x22d406f819f198e 0x3c32386430cd6) (w 0x326022887705aa 0x21dc0078a4f1151 0x640b24101808a 0x13c10d88350a92))))) (q (q (q (q (w 0xf94335808b116a 0x2c08084d9171e 0x324022887705aa 0x1f242af4025804a) (w 0x162c45483b50b66 0x11600580250b1a 0x1e8c1d485eb02b1 0x114027c3530e2a)) (q (w 0x1fd442988270a42 0x3c031858d1112 0x2c012858b1152 0x171448488b0808b) (w 0x22d400188ad0d4a 0x942c588a9008a 0x13c2fa40458016 0xea453b847516c6))) (q (q (w 0x1d2c4808b3b0d16 0x12e43a3874d0ea2 0x18c02286210a72 0x222445483b5056a) (w 0x209c012858d0b16 0x2c2b287f510a6 0x27ac005400f801e 0x943a98848804b)) (q (w 0x2264005866b07be 0x1160e58025801e 0x114079815b10ed 0x22d4007800b1132) (w 0x9645483b5004a 0x3cc01280a1016d 0x2c0078899008a 0x11617c87cc804b)))) (q (q (q (w 0x191c32184d9027d 0x13a400580250b16 0x1f240c8819a809f 0x11443b84e905ee) (w 0x2c0078899004a 0x2ac456400f809e 0x2e0058025001e 0x33f2007c55719f1)) (q (w 0xfac09e40258be2 0x1894473811c809f 0x2a055c4cf0117 0x34401540c9972e) (w 0xba42a585888203 0x712085c2d701f6 0x16344f74159839a 0x5962f3822282b7))) (q (q (w 0x162c4f4862511e9 0x7162c78a3e8337 0x1bc02983eb088d 0x72e59588c080df) (w 0x2eac2a181631a25 0x236207bc2bd01ee 0x9c444b4163877a 0x162c460858d03af)) (q (w 0x6d20efc8dd02c6 0x23120f2c66b0032 0x77a0f3c8cd0a26 0x233a0efc5d9148a) (w 0x7ae00c85170bba 0x1d5c0b141df83be 0x1d5c46e416383d6 0x75c46041ed83d6)))))) (q (q (q (q (q (w 0x66c17d84dd062e 0x58c0ef85d903d6 0x1e4063419b83da 0x31e2e285391182) (w 0x45e0d8811713d1 0x7b4063c0c71109 0x58c0cd81170032 0x45e2ec81df03d6)) (q (w 0x58c08b81a103c9 0x7ac06388dc822f 0x191c26c801909ba 0x190c335811703be) (w 0x20f2063c1df022e 0x7ac06388cb0032 0xbac1368718818f 0x7e417b8a3f0c4e))) (q (q (w 0x2b2208bc95f02b6 0x45c27186270232 0x45e014815b03f2 0x9f2063c757018d) (w 0x31c33888c10062 0x1b0c534415b91ba 0x1920b1c3fd0e7a 0x173c1e084cf0932)) (q (w 0x2cec5178167169a 0x21bc40888430e9a 0x18c133889709ba 0x3102032cb2d1182) (w 0x12e403c8167807e 0x2ea032c26700ca 0x196032819b82ce 0xfc37b88450015)))) (q (q (q (w 0x144c56b88d30ea2 0x225c03288cb04ce 0x131c5a640658336 0x1d344808a2f1536) (w 0x234a0cdcad70e8e 0x59e465851302ce 0x13520ebc01d0175 0x17e40d5831301ea)) (q (w 0x13644f4809f0b0a 0x162c0e6816707ca 0x56c2a4889700ca 0x1e0c3088b0081eb) (w 0x2f1408f86d90422 0x734453868d03c6 0x210208fc8d90a6e 0x225c08f8c4101ee))) (q (q (w 0xbe403c80bb06ae 0x19408f80bb06ae 0x225c07a801d00f2 0x3d609e862a80cb) (w 0x47e44781c31159 0x4ca09ec6c500b9 0x17436586770712 0x83432841338cfe)) (q (w 0x6ae25b82cc82cf 0x77e2d385e1046d 0x1ba433b83890332 0x66629c86a100ba) (w 0xeb43de89d50355 0x195446e832f0c62 0x6ae46f850102ce 0x77e631844303bd))))) (q (q (q (q (w 0x1ba40ef8b230331 0x2ac40e381cf0cfa 0x1ef43c789d50b8a 0x1a341c587c31676) (w 0xeb429c86310f76 0x2044421868d0942 0x1eec29c830510de 0x4ca0ccc8df0c62)) (q (w 0x2cc431a869902be 0x1ef44c789d50e3a 0x21bc40888430c62 0x1e44d288d3060a) (w 0x12ec06980cb045e 0x237c31787bd131e 0x237411780790356 0x2c2099c66d0332))) (q (q (w 0x3122066c98f019a 0x14042848a5f143a 0x1a640e380db019a 0x274443788111086) (w 0x1ef44ea8bdd14c6 0x32c45a88df0c66 0x18cc3de89d5059a 0x19b445a833111be)) (q (w 0x52427140cd8266 0x345c1f58185184a 0x28404d80f50b0a 0x1842a4831d03f2) (w 0xc032801d007e 0x163400e40f58032 0x3d6001806501ea 0xf042c281d901b1)))) (q (q (q (w 0x1d344808a2f169a 0x99c4608ad70e8e 0x140407684df1196 0x642a480f5114e) (w 0x1634030803f116a 0x4ce0018065003a 0xfc45a80f503d1 0x335207ac1330006)) (q (w 0x263c61489a509da 0x23ba099c62f0f7a 0x72a0a4c83f101a 0x35445a803f0176) (w 0x35644280d1033e 0x2dc00e80bb1655 0x19400680d5114e 0x1daa006c8851182))) (q (q (w 0x2304271800d017e 0x1ad45178c42801b 0xacc28486ff07f6 0xdec112819b01b2) (w 0x25d43b081d917b2 0xaac13385a9114e 0x22d431581870662 0x234c07a803f01d6)) (q (w 0x56c2c685490a26 0x2044421886f01ca 0x232c46080650412 0x3426e81410e2a) (w 0x302006c0650062 0x191a05fc0650b22 0x17e006806500be 0x17c2c681d7017d)))))))) (q (q (q (q (q (q (q (w 0xf0a02fc88500ca 0x19402f82fb001a 0x2304133807e80bf 0x1e402f88d90062) (w 0x82403088d30176 0xde2006c00d00ca 0x82431887c30dbe 0x1b844b68d548063)) (q (w 0x162c42b820906f2 0x21aa02fc03110d6 0x1eac09d40318062 0x1ac32c85810b72) (w 0x214c19785c30bb2 0x21146ac861f18fe 0x1b744ea87170f46 0x2641bc86db0dbe))) (q (q (w 0x17c2a48209012e 0x2642e2861a80bf 0x1cc20e80c7012e 0x1dc02c807500aa) (w 0x1cc20e839500ae 0x1dc02c807500aa 0x17e018805f00ae 0x3022030cb430701)) (q (w 0x19663f87a30dba 0x16402f81bb0bc6 0x1d402b807700aa 0x1d5c032405580e6) (w 0x40202ac05510de 0x24c04a849d0a06 0xc602a803080bf 0x3fa02ac9d70221)))) (q (q (q (w 0x211a032c5130a3a 0x214c15e8905090e 0x35641c08331068a 0x1944e7868b10b6) (w 0x25431987c50f8e 0xc442580970126 0x1ce041807080d7 0x187203ac9c71a79)) (q (w 0x1f0c4378b3b150a 0x1d4318834506a6 0x1ac42780970132 0x196032885a80d7) (w 0x19ac057805f108d 0x1ac435886f01fe 0x121a03ac0311096 0xd4c1c087150d7a))) (q (q (w 0xbec17b8847109e 0x21ac04b8093012a 0x1d4018884b00d6 0x323c4c4811280eb) (w 0x215c42383b501a2 0x24c04a83a3029a 0xc4425806b10d6 0x1e1a03ac07500ca)) (q (w 0xc404c850300ce 0x15e1da805700b2 0x21ac01883a31095 0x15c42b405980d6) (w 0x21ac00e885f00b2 0x217a02bc07500d6 0xbec423801d00be 0x21ac018884b00ae))))) (q (q (q (q (w 0xc6032807500d6 0xc40108c670095 0xbb417a80688043 0x10c4038405785e6) (w 0x92c12181430272 0x47428988c880b3 0xc468854f0c56 0x2afc0a186670cd6)) (q (w 0x4a02fc367064e 0x292c43d40138272 0x19428987a480cb 0x18bc3de898f0976) (w 0x19dc0978b2e80cb 0x230c57a8c290a36 0xb62034c031113e 0x2bd428a88f102ba))) (q (q (w 0x1a4289889d1852 0x19402b803101d2 0x1eec48087c31266 0x1ef44c784b9004e) (w 0x18ac08e84990c5e 0x18ac08e81e7157e 0x176402f80130a02 0xc0b986850b72)) (q (w 0xe1402c818b162e 0x4e455f81430a9e 0x4e1b38325064e 0x210a02bc215103d) (w 0x20cc001805f8a3a 0x19629b87e30946 0x20fc01b803911f9 0xbdc1d1882080d3)))) (q (q (q (w 0x8544df881f1046 0x1e2c4b686e30e06 0x19ac42189f10f12 0x20bc01b80330072) (w 0x6f2035c06900ca 0x67c02a407185ea 0x48202ac033006a 0x2b5447b407585ee)) (q (w 0x1ac032882f00ea 0x1c0c3c4896d00d2 0x1b8c02b8d3b0f16 0xdc0198d3b0f16) (w 0x145c42140578a6e 0x39c39e40658cd6 0xd440d819f11ee 0x194419809f0066))) (q (q (w 0x207a032c057106e 0x534411806982b2 0xcc01a806501e6 0x19602b8837006e) (w 0x208c034858d0c91 0xcc01a80f309ba 0x15c41b8065006e 0x206c1da8162806f)) (q (w 0x1945c7882b006e 0x20dc01980350072 0x144c419403380ae 0x17c019882f0006) (w 0x2aa019c033105e 0xd62c783e509b6 0x18c43e186df1389 0x30e201bc033107e)))))) (q (q (q (q (q (w 0xd447b40398066 0x1eec5178a1b024e 0x207c02b88370f86 0x206a01bc039006e) (w 0xcc41f803700aa 0x191426c85968067 0xc452f40378c86 0x15601889128073)) (q (w 0x1ea02bc03100b9 0x1a8a02ec0330062 0x1a9a02fc0310066 0x23b2032c0330062) (w 0x2432034c0330062 0xc45c0406b8066 0xcc62c40758066 0xcc0188c0080ef))) (q (q (w 0x1ee0188bc680f3 0x2f2203fc0331779 0xc406d40838066 0xc405440938066) (w 0xcc018844a812b 0xcc01886b4812f 0xcc01882ac8133 0xc4019814a813f)) (q (w 0xcc01881768153 0x1e01980068177 0x335205fc03303dd 0x17d2060c0330062) (w 0x4da06ac0310066 0x30a06cc0330062 0xc40ea40c38062 0xc40b240db8066)))) (q (q (q (w 0xc409e40e58066 0xcc018813281cf 0xc601881488067 0x2342074c06b0071) (w 0x232466685130006 0x31c2ee88da81d7 0x3fe0cb809881eb 0x198a020c3690081)) (q (w 0x40648b866b0b3a 0x17642f1840d0019 0x19639580648223 0x48644f80dd0249) (w 0x1f542998b5d0cbd 0x67c06e87150ed6 0x6c41d182f7013e 0x8244008a551186))) (q (q (w 0x31b403b412587ea 0x227c06e81950a66 0xe8c29182f7033e 0x2922093c8010362) (w 0x34400f892706ea 0x227c09f85ee803f 0x1a5409388c3003e 0x1b0c37b868b0ed2)) (q (w 0x1d1c3a8898f1202 0x2d4200fc0d1024a 0x34400f88b90366 0x233413988c2803f) (w 0x1cfc45c80af19d2 0x133a092c01f10fa 0x264c24c8b4d0782 0x173c03380a90972))))) (q (q (q (q (w 0x178c4618a0309ba 0xed4400853704e6 0x2102031c0630922 0x3403188cd029a) (w 0x1cfc45c81250cd6 0x7e00f887d0412 0x33a437b8a4910f9 0xfe439788c30efe)) (q (w 0x194432a85c3065e 0x14dc00f85010922 0x3140354063876a 0x69c1e2804700cf) (w 0x25645a6840113e2 0x1bc44c98afb0d26 0x2a402b832f0b66 0x170c2e880c30cb2))) (q (q (w 0x19ac00685e31406 0x1244285850900c6 0x20042c888b9076a 0x14dc00f85010412) (w 0xf1403340c5919a 0x25645a689f1034e 0x16cc378899315f6 0x21f432c80a9065e)) (q (w 0x10642e185d10186 0x14742f188c31406 0x1244031866b001a 0x233429b85011002) (w 0x7c284850b018a 0x11c429580a880c7 0x20042f18509013e 0x1cfc43e801f0412)))) (q (q (q (w 0x25a033c00d1172 0x1dfc4ce89cf0dee 0x82440080670efa 0x19e45c873f10fa) (w 0x17bc46180bd113d 0x25e32d866b0362 0x22e439f887d00ce 0x36a031c8cd00c6)) (q (w 0x1484291809900c2 0x1424285880101ba 0x21f40cf800d003e 0x18c2c688410832) (w 0x2841df808880c3 0x1064028806100cf 0xfd4031858d1082 0x233c063875a80a3))) (q (q (w 0x144335890916fa 0x7e031801f0a02 0x22e439f809710f9 0xf940554051803e) (w 0x1474461806189b2 0x7c45c80630b1a 0x2f2a00fc051001a 0x21f2028c9df195a)) (q (w 0x223c1fa8a09002e 0x3dc08f4017803e 0x3400f80f305f2 0x5fc19e807680c7) (w 0x1cec4c181e10c3a 0x1e0c3d085d114c2 0x54424786bb0e26 0x2332044c2b50bc6))))))) (q (q (q (q (q (q (w 0x21f43d2808901de 0x200400b88b900c6 0x3400f8841111e 0x47426e810c802f) (w 0x7345e1884110fa 0x37438588cf0a92 0x223c006811f0242 0x277a031c017003e)) (q (w 0x1c4c3d08cff000e 0x4b403181bf0df6 0x274329816b0b86 0x1c2c467880102ce) (w 0x37466f833b065e 0x47c44781cd056a 0x3400b889f003e 0x12cc26e816e800f))) (q (q (w 0x126404681bf0206 0x227c00f888f039a 0xe6408180868113 0x1c04480631082) (w 0x48438588cf0a92 0x227c447811f01ba 0x1e006801f002e 0x14b4295840f0701)) (q (w 0x35c19786590b86 0x223c0e680dd056a 0x1c280801f113e 0x2a62003c00d002e) (w 0x1a200bc8cf018e 0x288c04e40638bd2 0xd1408840878ca6 0x20615a808119be)))) (q (q (q (w 0x26cc0408a75113d 0xcbc00f888f039a 0x24fc0b688cd0a6e 0x206003866b02aa) (w 0x32a438a87a302f1 0x2042e181cd0113 0xad4003866b065e 0x2332040c01f111e)) (q (w 0x277c03b85e716a6 0x1c543d18a7715ba 0x227c19d814f1002 0x224198800b13da) (w 0xad432985c3039a 0x2740b5801f111e 0x1c33580810caa 0x2fdc58180e680ef))) (q (q (w 0x16cc36e86f118e6 0x734044833b00ee 0x7c44782b51002 0x2740a786530b86) (w 0x5c003866b0102 0x8b2003c01f111e 0xf5200bc22b04da 0xc003401f80ca)) (q (w 0x19628e8513001a 0x1944624077918e 0x32c06980e88103 0x2763728068812f) (w 0x2a62ec8a21018d 0xcc424e897b1491 0x604281826a8157 0x2ae05580bd90f2))))) (q (q (q (q (w 0x2e5a062c5030255 0x1b1c03440d781da 0x34443c40db826a 0x28407980b681bb) (w 0x47408584d68143 0x10405bc1b707da 0x23c02784d681d3 0x24523857f023a)) (q (w 0x18043018a190082 0x13c0748668809f 0x1862c68060809f 0x12047c0a505b5) (w 0x1c408e40058c0e 0x2c8c073407183a2 0x1b743788c730d36 0x22440e688050b66))) (q (q (w 0xcbc5f2837a814b 0x19ac56e85c30ca6 0x1c543d18acb056a 0xc5c2cb83f5014a) (w 0x41c67484dd1122 0x2262052c0810cd6 0xc01f88a70002 0x4289889e8003)) (q (w 0xbec32084dd113a 0x617d800081cf 0x48c2ae40e9831e 0x33ac36d89d113aa) (w 0x3b629b81cd03ba 0x27440a88471012d 0x1aa207bc3b7075e 0x15c078819d067a)))) (q (q (q (w 0x1bcc37a892908e2 0x1a4c03581c10196 0x1c4c10b80490d1e 0xebc1db80f70db6) (w 0x152035c1cd056a 0x18645e786910ba2 0x85c2ec80d30092 0x1b8c3d08663097e)) (q (w 0x1df43bf89d1133a 0x14dc076806b0abe 0x1fc41fa8bed1142 0x127404282b5020e) (w 0x3a43358001113e 0x1ae17d8887039a 0x1ac07381a10b2d 0x1ae074866b05f6))) (q (q (w 0xcc404485c30325 0xad40e6806b1132 0x19ac00082fb110e 0x35c07c400181d2) (w 0x33c335803f1132 0x3e2035c66b114e 0x4035864509ba 0x1dac3a581c88003)) (q (w 0x127400088751656 0x1ae00e889f010a 0x226c28b81b101f1 0x1ae00e889f00d6) (w 0x37c364408980c2 0x2784042803f1132 0x22444d8491076a 0x443a819f01a2)))))) (q (q (q (q (q (w 0x31c05640898cb6 0x224453890900c2 0x229a035c0f900d6 0x42404888a31212) (w 0x162c17e8b048113 0x24607c806b0002 0x21d404880891135 0x22603588870002)) (q (w 0x12740e481cd0321 0x21d400e8085113e 0x1ac0008089110e 0x29c0a980da8003) (w 0xc2c579828902fa 0x1c4c3788707059a 0x1ca035c3310e2a 0x164004842d04c2))) (q (q (w 0xbca02cc2490486 0x25c518407399a2 0x2cc4019853b001e 0x57c4ea898f0e3e) (w 0x1284060855a801f 0x1a640af800f0c42 0x1ef44ea8b2313a2 0x1fc06140338c66)) (q (w 0x1a64019815f001e 0x18cc3de89d51646 0x1e00388d11002 0x3e31085571461) (w 0x6bc07d820105e5 0x1eb4491854d0a96 0x17843fc4033857a 0x21600688de80ff)))) (q (q (q (w 0x29d2044c00b1165 0x145c00340918cd6 0x2b628b800c814f 0x35e01f80cf800e) (w 0xfc05340918122 0x36e33580d6814f 0x17f41b383650075 0x214522866b0cce)) (q (w 0x2b201dc62d014e 0x6400340a78342 0x2f2053c03b014e 0xcbc003849d0eee) (w 0x19ac0d88ce90caa 0xec37780d70cb6 0x2f601e803f014e 0x19c445d85170361))) (q (q (w 0xfc00380a7017a 0x5205ec03b018e 0x13741e4817b0f0e 0x1b4444087a1133a) (w 0x2f428185310e3e 0xec377849d018e 0x5601f8007014e 0x2bd440e838f012d)) (q (w 0x1a1c2e28471059a 0x24a449987930dee 0x1b3431187ed1126 0xcbc4a3844115fe) (w 0x35c33580a5010e 0x127406386ef0002 0x29c01d803f000e 0xda043c0150122))))) (q (q (q (q (w 0x24404382fd01b6 0x20400ac015014e 0x27411b4087814e 0x31c28989a88123) (w 0xfc00380150076 0x17429283d4813b 0x244465986e90e4a 0x1e0c1dc894b01c6)) (q (w 0x1b341c387910f46 0x1a1c3678ca50e3e 0x35c080846716e6 0x23405386ef060a) (w 0x31c01f8007002a 0x5403b405d8076 0x194201dc05d0076 0x21c01d85c3027e))) (q (q (w 0x5401f809d007a 0x32201dc193002b 0x67407f403d802a 0x17600e80ce807f) (w 0x231a03bc003000d 0x21e45b888d04e2 0x10e17b858d0085 0x327a04ec6f10bad)) (q (w 0x21ec06880a78662 0x540058065017b 0x140c02284e9011a 0x6404d803c808b) (w 0x11602280070006 0x19ac5a98513010d 0xa401e8003000e 0x21a04dc04509c6)))) (q (q (q (w 0x19ac5a980af00ca 0xa541a18840810f 0x10c178848107de 0xa408b80670232) (w 0x21c01e858d03f2 0x11400a809b05f2 0x19428180bc8053 0x23400380150016)) (q (w 0x5c2021c029003a 0x7404688b70e7e 0x9ac02180150052 0x1c281808d00ca) (w 0xa40408029003a 0xec0ab81148053 0x3741d488728087 0x27464f87a301a2))) (q (q (w 0x127400a800b0662 0x291404240458a06 0x18b402285d90a2e 0xa407980a101de) (w 0x193407e83b2808b 0x1524029812907d6 0x2e402280070032 0x62022c02901de)) (q (w 0x140c053405380de 0x1140298007093a 0xa407780b901a2 0xba022c0150016) (w 0x14f42e785d1012e 0x2be402886210a76 0x21e401683310922 0x18b4087804510e6))))))))) (q (q (q (q (q (q (w 0xa407980a101de 0x10a014c0150016 0x7400a805d0cd6 0x1845cb40298052) (w 0xbe02e80150016 0x10e017865b0361 0x1bec3c181470129 0x5141d787090f46)) (q (w 0x14dc6528c4f0e3e 0xcc43da87ed0312 0x400a800b014a 0x19ac01d85c30052) (w 0x2e3c32282fd0006 0xbc26c80290cd6 0x19ac0da402f8086 0x10e4848003002a))) (q (q (w 0x1faa022c06b1671 0x31b40618b4d0a5a 0x1ac02f83c10ec2 0x2ce44e1835b0152) (w 0x428b80150016 0x32c0ba40518052 0x2c8c2b08af30616 0x1c1c0af868b059a)) (q (w 0x1f543e987db0de2 0x1a74004817300a2 0x1c00c81290b36 0x1b2443c802d0a2e) (w 0x16343168331021e 0x10c00680df029a 0x540058029005e 0x66021803c801b)))) (q (q (q (w 0x294056400d801a 0x3400e818d000e 0x159402e400d805e 0x19ac674402d801a) (w 0x1c01780aa8087 0x2c0068565003a 0x760168043002a 0xdc2cb811b05f9)) (q (w 0xa4016866b003a 0x360068565005e 0x3842b2806502e1 0x5401e800d0cb6) (w 0x740068080803b 0x2c8c69540198032 0x1d462f82e50d66 0xb340478b9f020e))) (q (q (w 0xd1c37e83310de2 0xa400080150016 0x148c290851700ca 0x2acc4a88044803b) (w 0x145c290801d10f6 0xcc41a3800d00ca 0xa400080150016 0x1f3400285c0803b)) (q (w 0x31c05482fb0a92 0x8c443d807d0bb2 0x2fc45ad851d1672 0x1c2438a87d50616) (w 0xd1c00c800d003a 0x400a800b0662 0x170c35240058052 0x2bc01d88b71396))))) (q (q (q (q (w 0x1c00c866b0e7e 0x942001c00d0006 0x2c0148001068e 0xc032800d002a) (w 0x18b4002808500ca 0x235a001c0cd0003 0x444140058002 0x3600088c88017)) (q (w 0x229200ac001117d 0x446d40198002 0xa6000866c803b 0x2252016c0011019) (w 0x45a2402f8002 0xee0008d14806f 0xc201ec001180d 0x407540318002))) (q (q (w 0x60008b088087 0x2992022c38d0029 0x5a40e280170e32 0x5e026858f03f2) (w 0x162026c54d0345 0x9c06040518496 0x8e0118096804f 0x1a029c4a7000d)) (q (w 0x143c00340598a1a 0x20a40368008800f 0x72004cc9d0cd2 0x180405b405d8b8a) (w 0xa1c04840418082 0x26020800880c3 0x152c1f5811d0749 0x17ac031401b8036)))) (q (q (q (w 0xa141c7801e8083 0x942cf84ef0a46 0x429f8b1b02c2 0x17400e8085000a) (w 0x7e030894a8003 0x135a00bc2f5002d 0xd7c1b080fb14b6 0x15343d680330a96)) (q (w 0xaf400440258f5a 0x16c49a81048013 0xdfc0c1801e8067 0x141200fcc770bba) (w 0x30c30c405b893a 0x57c00f40618132 0x1e3c2ee86190566 0x14f401182ce803f))) (q (q (w 0x33c40e68c73075e 0x7c4498cbd0d32 0x27444ea8b3b12fe 0x18cc3de87c30f76) (w 0x74684802e803f 0xedc397401f803e 0x1a402f80550186 0x1961f28b6080c7)) (q (w 0x19e24e85070989 0x13b2036c28d0071 0x57c03480790106 0x263c0e985230a42) (w 0x2474034c9d50d32 0x1eec4bf87bd13a2 0x1a2037c6330006 0x25fc3de85c51012)))))) (q (q (q (q (q (w 0xc03786330f76 0xee01d865e80df 0xf942c7808b0049 0x5402e8305003e) (w 0x3407a803b0ce2 0x1bc001801d0a3a 0x3034364800a804b 0x2241a6851700a6)) (q (w 0x147401d800d004a 0xc07a8671002a 0xc2006c06f003a 0x6c02680a30a46) (w 0xebc0d484690086 0x157403f8617074e 0x168433880151032 0xbc3c7859f0846))) (q (q (w 0x1f5c2d98b3b0e36 0xf400687d50fa6 0x1bc00e80f500ba 0x26ac000400d8006) (w 0x27c06887910226 0x12c038800b033e 0x17c3478d09003e 0xec59c81d30a46)) (q (w 0x1402e8d2f005a 0x7407a8671002a 0x1bc00680430986 0xcf409840018006) (w 0x1ec659825b01a6 0x1ca4372872100aa 0x186407180b3007e 0x2c6448884ef103a)))) (q (q (q (w 0x1e3c59d88190b96 0x1f5c3ec85b315f6 0x130c00087d50fa6 0xb43388d2f0086) (w 0x1400180f500ba 0x6037801d001a 0x25bc31780690f79 0xc31787bd13aa)) (q (w 0x251c3fb400d9302 0x1e0b3800700b2 0xedc00a80b11359 0x184c308852d006a) (w 0xdf40058c6d017e 0x70c035804706f6 0xdc34783310d92 0x1c020805f0112))) (q (q (w 0x10c28b85230cba 0x142f585e9005a 0x401480030bc6 0x1c044401b801a) (w 0x145c0008029069a 0x197c00fc00d0006 0x155200dc01b0006 0x1584165830b0196)) (q (w 0x2241988af3059a 0x166c014800718da 0x1c1c3ea86f10002 0x6c3ed868b0fa6) (w 0x340018517003e 0xe2e5806c8003 0x14ec011800f059d 0x263c02d86991946))))) (q (q (q (q (w 0x1e31987bd13aa 0x23aa006cb6301a9 0x403b849d000e 0x160c2c7802e800f) (w 0x8c40d681d903b6 0x1742fb85490b76 0x9c29e855d0b86 0x27544e880190d32)) (q (w 0x24021400f8126 0x5c01788450112 0x12e40058015001e 0x19c6608adb1852) (w 0x140c24e898f13aa 0x1dd4001400980ee 0xf467f805f0d1a 0x1274016805d003a))) (q (q (w 0x1941a78a288007 0x2ec030801500be 0x166c2fb800d179e 0xb403b865b0006) (w 0x145428c80430aca 0x327a001c01900ee 0xc006c0d3067a 0xe03b8503093a)) (q (w 0x1e84001804f0085 0x400380090df6 0x11c44c386988007 0x18c4cc805a8013) (w 0x145402f80090072 0x64019800d0a32 0x14281849d005a 0x153c0ec8072801f)))) (q (q (q (w 0x8c40dc85b9035a 0x27b405a801300a2 0xcc404482bd06c6 0x17416581a5065e) (w 0x36404980270b86 0x11c40338c290972 0x12744e8898f13aa 0x3c00285370a06)) (q (w 0x403b80070006 0x29ec0e680208027 0x34400880c50056 0x46281849d033e) (w 0x173c1db84cd00b5 0xbc0e68216802b 0x2ec022804900e2 0x154005869301ca))) (q (q (w 0x264004801100ae 0x14640028015005a 0x10c00680770a2a 0x4c36d87130f42) (w 0xc0078503093a 0x8077000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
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
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108574 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3921,(R u1 Z10 1),(R u1 Z10 1)⟩,Z942,(R (R Z1825 u44 44) u52 52),Z2849⟩,⟨⟨(R u71 Z303 71),Z4027,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1118 7),(R u71 Z2003 71),Z3328⟩,⟨Z522,(R (R Z1424 u90 90) u96 96),Z2329,Z3578⟩,⟨(R u47 (R u7 Z704 7) 47),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2641 u123 123),Z3784⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3946,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z992,Z1851,(R u57 Z2926 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4071,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1153 71),(R u57 (R u42 Z2074 42) 57),Z3378⟩,⟨Z575,Z1468,(R u48 (R u47 Z2390 47) 48),Z3625⟩,⟨(R (R Z789 u96 96) u112 112),(R u65 Z1684 65),(R Z2722 u61 61),Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3974,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1037,Z1905,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z417,Z4112,Z417,Z417⟩,(R u121 Z1258 121),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3437⟩,⟨Z616,(R u126 Z1517 126),(R u57 Z2502 57),Z3663⟩,⟨Z845,Z1746,(R Z2752 u125 125),Z3861⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3998,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1076 6),(R u70 Z1950 70),Z3246⟩,⟨Z484,Z1351,(R (R Z2270 u106 106) u112 112),Z3514⟩,⟨(R u6 Z653 6),Z1572,(R (R u50 Z2566 50) u58 58),Z3754⟩,⟨Z905,Z1777,(R u56 Z2810 56),Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3929,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z951,Z1834,(R Z2855 u120 120)⟩,⟨⟨(R u71 Z311 71),Z4034,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1126 7),(R u56 (R u48 Z2019 48) 56),Z3337⟩,⟨Z528,(R Z1449 u25 25),(R u48 (R u42 Z2340 42) 48),Z3593⟩,⟨(R u71 Z720 71),(R u1 Z1647 1),(R Z2646 u123 123),Z3791⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3952,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1000,(R Z1876 u5 5),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z379 1),Z4078,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,(R u121 Z2104 121),Z3386⟩,⟨Z579,(R Z1478 u125 125),(R u47 Z2408 47),Z3644⟩,⟨(R u1 Z798 1),(R u42 Z1695 42),(R Z2726 u61 61),Z3831⟩⟩,⟨⟨⟨Z163,Z3980,Z163,Z163⟩,Z1045,(R u6 Z1920 6),(R Z3103 u123 123)⟩,⟨⟨(R u42 Z428 42),Z4129,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u26 Z1286 26),(R (R Z2194 u44 44) u59 59),Z3445⟩,⟨Z625,(R u32 Z1536 32),(R u121 Z2525 121),Z3708⟩,⟨(R u26 Z856 26),Z1752,(R u56 Z2757 56),Z3866⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4006,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1091 70),(R u7 Z1962 7),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨Z495,Z1365,Z2276,Z3524⟩,⟨(R u70 Z667 70),Z1578,(R (R Z2615 u52 52) u59 59),Z3759⟩,⟨Z913,Z1784,(R u56 Z2814 56),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z973 u28 28) u52 52),Z1842,(R u56 Z2863 56)⟩,⟨⟨Z315,Z4042,Z315,Z315⟩,Z1132,(R u56 (R u48 Z2028 48) 56),Z3352⟩,⟨(R (R Z552 u28 28) u44 44),(R (R Z1454 u25 25) u61 61),(R (R Z2377 u106 106) u112 112),Z3614⟩,⟨(R Z735 u111 111),(R u1 Z1655 1),Z2693,Z3805⟩⟩,⟨⟨⟨Z88,Z3960,Z88,Z88⟩,Z1004,Z1884,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4085,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1174 32),(R u42 Z2122 42),Z3410⟩,⟨Z590,(R u32 (R u26 Z1482 26) 32),(R u48 Z2450 48),Z3651⟩,⟨(R u65 Z826 65),(R u42 Z1704 42),Z2738,Z3837⟩⟩,⟨⟨⟨Z189,Z3986,Z189,Z189⟩,(R Z1054 u69 69),(R u70 Z1935 70),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z4137,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R (R Z2219 u111 111) u123 123),Z3479⟩,⟨(R u6 Z635 6),(R u32 Z1540 32),(R u121 Z2532 121),Z3715⟩,⟨Z872,Z1760,(R u56 (R u50 Z2766 50) 56),Z3881⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4014,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1099 70),(R u47 (R u7 Z1973 7) 47),Z3318⟩,⟨Z504,(R Z1373 u123 123),Z2309,Z3566⟩,⟨Z682,(R Z1585 u96 96),(R (R Z2619 u52 52) u59 59),Z3763⟩,⟨Z926,Z1795,Z2823,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3942,(R u65 Z32 65),(R u65 Z32 65)⟩,Z981,Z1847,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4063,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1146 71),Z2064,Z3372⟩,⟨Z562,Z1460,(R u48 (R u47 Z2386 47) 48),Z3618⟩,⟨(R u32 Z751 32),(R u65 Z1676 65),(R (R Z2699 u114 114) u120 120),Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3968,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1027 u5 5),Z1892,Z3095⟩,⟨⟨(R u65 Z408 65),Z4104,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1213 u96 96) u120 120),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3432⟩,⟨Z609,(R u26 Z1487 26),(R u57 (R u50 Z2493 50) 57),Z3656⟩,⟨(R u65 Z834 65),(R Z1742 u114 114),(R Z2747 u125 125),Z3854⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3992,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1065 6),(R u70 Z1944 70),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z477,Z4157,Z477,Z477⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),Z2257,Z3508⟩,⟨(R u6 Z647 6),Z1547,(R u50 Z2560 50),Z3721⟩,⟨Z898,Z1772,Z2806,Z3885⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4020,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1105,(R u71 Z1991 71),Z3322⟩,⟨Z512,Z1411,(R (R Z2325 u111 111) u125 125),Z3572⟩,⟨(R u47 (R u7 Z695 7) 47),(R u32 Z1601 32),Z2626,Z3778⟩,⟨Z933,(R (R Z1820 u44 44) u52 52),Z2844,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3922,(R u1 Z15 1),(R u1 Z15 1)⟩,Z945,Z1828,Z2850⟩,⟨⟨(R u71 Z308 71),Z4029,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1120 7),(R Z2005 u111 111),Z3331⟩,⟨Z524,(R (R Z1427 u90 90) u96 96),(R u48 (R u42 Z2330 42) 48),Z3579⟩,⟨(R u47 (R u7 Z706 7) 47),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2642 u123 123),Z3786⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3949,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z994,Z1852,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z368,Z4072,Z368,Z368⟩,(R u71 Z1155 71),(R u57 Z2076 57),Z3382⟩,⟨Z576,Z1471,(R u48 (R u47 Z2392 47) 48),Z3627⟩,⟨(R (R Z791 u96 96) u112 112),(R u65 Z1685 65),Z2723,Z3828⟩⟩,⟨⟨⟨Z141,Z3977,Z141,Z141⟩,Z1039,(R u6 Z1912 6),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z421,Z4123,Z421,Z421⟩,(R u121 Z1260 121),Z2170,Z3439⟩,⟨Z618,(R (R Z1528 u90 90) u96 96),(R u57 Z2503 57),Z3665⟩,⟨(R u26 Z847 26),Z1748,Z2753,Z3862⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4003,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1077 6),(R u70 Z1951 70),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨Z486,Z1354,(R (R Z2271 u106 106) u112 112),Z3515⟩,⟨Z656,Z1573,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3756⟩,⟨Z907,Z1778,(R u56 Z2811 56),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,Z952,Z1835,(R Z2856 u120 120)⟩,⟨⟨(R u71 Z312 71),Z4036,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1127 7),(R u48 Z2022 48),Z3339⟩,⟨(R Z549 u44 44),(R (R Z1450 u25 25) u61 61),(R u48 (R u42 Z2342 42) 48),Z3594⟩,⟨(R u71 Z723 71),(R u1 Z1649 1),Z2681,Z3792⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3955,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1001,Z1880,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z383 1),Z4080,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1168 32),(R u121 Z2106 121),Z3388⟩,⟨Z580,(R Z1479 u125 125),(R u48 (R u47 Z2437 47) 48),Z3645⟩,⟨(R u1 Z804 1),(R u50 Z1696 50),Z2727,Z3832⟩⟩,⟨⟨⟨Z164,Z3981,Z164,Z164⟩,Z1048,(R u6 Z1924 6),(R u126 Z3198 126)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z4131,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),Z2200,Z3446⟩,⟨(R Z627 u69 69),(R u32 Z1537 32),(R u121 Z2528 121),Z3710⟩,⟨(R u50 Z858 50),Z1754,(R u50 Z2759 50),Z3868⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4009,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),(R u7 Z1965 7),(R u126 Z3291 126)⟩,⟨Z496,(R Z1370 u123 123),(R u47 Z2280 47),Z3536⟩,⟨(R u70 Z668 70),Z1579,(R (R Z2616 u52 52) u59 59),Z3760⟩,⟨Z916,Z1786,(R u56 Z2815 56),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z975 u28 28) u52 52),Z1844,(R u56 Z2869 56)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4043,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1139 71),(R (R Z2061 u112 112) u120 120),Z3353⟩,⟨(R (R Z553 u28 28) u44 44),Z1455,(R u48 (R u47 Z2383 47) 48),Z3615⟩,⟨Z739,Z1661,(R (R Z2694 u114 114) u120 120),Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1019,Z1886,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z399 65),Z4087,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u56 (R u32 Z1178 32) 56),(R u42 Z2124 42),Z3424⟩,⟨(R Z601 u5 5),(R u32 Z1483 32),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3652⟩,⟨(R u65 Z828 65),(R u50 Z1705 50),Z2739,Z3839⟩⟩,⟨⟨⟨Z190,Z3987,Z190,Z190⟩,Z1057,(R u70 Z1938 70),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z4139,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),(R Z2220 u123 123),Z3500⟩,⟨(R u6 Z638 6),(R u32 Z1541 32),(R Z2537 u114 114),Z3716⟩,⟨(R (R Z895 u90 90) u114 114),Z1763,(R u126 Z2787 126),Z3882⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4015,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1100 70),(R u47 (R u7 Z1976 7) 47),Z3319⟩,⟨Z506,(R Z1374 u123 123),Z2311,Z3568⟩,⟨Z686,(R u32 Z1589 32),Z2621,Z3764⟩,⟨Z928,Z1798,Z2824,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3943,(R u65 Z33 65),(R u65 Z33 65)⟩,Z985,Z1848,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4065,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1148 71),(R u57 (R u42 Z2067 42) 57),Z3373⟩,⟨Z563,Z1462,(R u48 (R u47 Z2387 47) 48),Z3619⟩,⟨(R u48 Z752 48),(R u65 Z1679 65),Z2700,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3969,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,Z1895,Z3096⟩,⟨⟨(R u65 Z409 65),Z4107,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1215 u96 96) u120 120),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3433⟩,⟨Z610,(R u32 (R u26 Z1492 26) 32),(R u57 (R u50 Z2496 50) 57),Z3658⟩,⟨(R u65 Z835 65),(R (R Z1743 u106 106) u114 114),(R Z2748 u125 125),Z3858⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3995,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1069 6),(R u70 Z1946 70),Z3211⟩,⟨⟨Z478,Z4159,Z478,Z478⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),Z2258,Z3509⟩,⟨(R u6 Z648 6),Z1549,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3722⟩,⟨Z900,Z1773,(R u56 Z2807 56),Z3886⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4022,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1110,(R u71 Z1994 71),Z3323⟩,⟨Z516,Z1421,(R (R Z2326 u111 111) u125 125),Z3574⟩,⟨(R u7 Z697 7),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2627,Z3780⟩,⟨Z935,(R Z1821 u44 44),Z2845,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3927,(R u1 Z16 1),(R u1 Z16 1)⟩,Z947,Z1830,(R Z2853 u120 120)⟩,⟨⟨(R u71 Z309 71),Z4031,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1122 7),Z2011,Z3333⟩,⟨Z526,Z1428,(R u42 Z2334 42),Z3589⟩,⟨(R u71 Z714 71),Z1640,(R Z2644 u123 123),Z3787⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3950,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z998,Z1853,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z370 1),Z4074,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),(R u57 Z2078 57),Z3384⟩,⟨Z577,(R Z1476 u125 125),(R u47 Z2395 47),Z3629⟩,⟨Z792,Z1687,(R Z2724 u61 61),Z3829⟩⟩,⟨⟨⟨Z161,Z3978,Z161,Z161⟩,Z1041,(R u6 Z1915 6),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u26 Z424 26),Z4126,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u121 Z1261 121),(R u47 Z2181 47),Z3441⟩,⟨Z619,Z1534,(R u57 Z2505 57),Z3672⟩,⟨(R u50 Z849 50),Z1749,(R u56 (R u50 Z2754 50) 56),Z3863⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4004,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1086 70),Z1952,(R (R Z3259 u123 123) u125 125)⟩,⟨Z490,Z1360,(R (R Z2272 u106 106) u112 112),Z3519⟩,⟨(R u70 Z661 70),Z1575,Z2594,Z3757⟩,⟨Z909,Z1780,(R u56 Z2812 56),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3933,(R u65 Z22 65),(R u65 Z22 65)⟩,Z954,Z1839,(R Z2857 u120 120)⟩,⟨⟨(R u71 Z313 71),Z4038,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1129 7),(R u56 Z2023 56),Z3341⟩,⟨(R (R Z550 u28 28) u44 44),(R (R Z1451 u25 25) u61 61),(R u126 Z2363 126),Z3596⟩,⟨(R u71 Z726 71),(R u1 Z1650 1),Z2682,Z3801⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3956,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1002,Z1881,Z3052⟩,⟨⟨(R u1 Z386 1),Z4081,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u56 Z1170 56),(R u121 Z2107 121),Z3390⟩,⟨Z583,(R Z1480 u125 125),(R u48 (R u47 Z2439 47) 48),Z3647⟩,⟨(R Z814 u25 25),(R u42 Z1698 42),Z2729,Z3833⟩⟩,⟨⟨⟨Z187,Z3982,Z187,Z187⟩,(R Z1051 u69 69),(R u6 Z1925 6),(R u126 Z3199 126)⟩,⟨⟨(R u26 Z433 26),Z4134,(R u26 Z433 26),(R u26 Z433 26)⟩,(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),Z2205,Z3452⟩,⟨(R Z628 u69 69),(R u32 Z1538 32),(R u121 Z2529 121),Z3712⟩,⟨(R u50 (R u26 Z860 26) 50),Z1757,(R u50 Z2760 50),Z3875⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4010,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),(R u47 (R u7 Z1967 7) 47),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨Z500,(R Z1371 u123 123),(R Z2301 u61 61),Z3563⟩,⟨(R u70 Z670 70),(R Z1581 u96 96),(R Z2617 u52 52),Z3761⟩,⟨Z919,Z1789,Z2817,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3940,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z976 u28 28) u52 52),Z1845,(R u56 Z2875 56)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4045,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1142 71),(R (R Z2062 u112 112) u120 120),Z3355⟩,⟨Z560,Z1457,(R u48 (R u47 Z2384 47) 48),Z3616⟩,⟨(R u48 Z746 48),(R u65 Z1670 65),(R (R Z2695 u114 114) u120 120),Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3962,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1022,Z1889,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z403 65),Z4089,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u56 (R u32 Z1181 32) 56),(R u42 Z2126 42),Z3425⟩,⟨(R Z602 u5 5),(R u32 Z1484 32),Z2488,Z3653⟩,⟨(R u65 Z830 65),(R u50 (R u42 Z1707 42) 50),Z2742,Z3840⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3988,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1060 6),(R u70 Z1940 70),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z4153,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1322,(R (R Z2221 u111 111) u123 123),Z3501⟩,⟨(R u6 Z641 6),(R u32 Z1543 32),(R u50 Z2547 50),Z3718⟩,⟨(R (R Z896 u90 90) u114 114),Z1768,(R u126 Z2788 126),Z3883⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4017,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1102 70),(R u47 (R u7 Z1978 7) 47),Z3320⟩,⟨Z507,Z1409,Z2320,Z3569⟩,⟨(R u7 Z688 7),(R u32 Z1590 32),Z2623,Z3775⟩,⟨Z929,Z1799,Z2832,Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z986,Z1849,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4067,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1150 71),(R u57 (R u42 Z2070 42) 57),Z3375⟩,⟨Z573,Z1465,(R u48 (R u47 Z2388 47) 48),Z3620⟩,⟨(R u48 (R u32 Z755 32) 48),(R u65 Z1681 65),Z2703,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3970,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1034,(R Z1900 u69 69),Z3097⟩,⟨⟨(R u65 Z411 65),Z4108,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1255 121),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3434⟩,⟨Z612,(R u32 (R u26 Z1493 26) 32),(R u57 (R u50 Z2497 50) 57),Z3660⟩,⟨(R u65 Z837 65),(R (R Z1744 u106 106) u114 114),(R Z2750 u125 125),Z3859⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3996,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1071 6),(R u70 Z1947 70),(R u47 Z3231 47)⟩,⟨⟨Z480,Z4161,Z480,Z480⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),Z2259,Z3510⟩,⟨(R u6 Z650 6),Z1552,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3735⟩,⟨Z902,Z1774,(R u56 Z2808 56),Z3896⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4023,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1113 7),(R u71 Z1997 71),Z3325⟩,⟨Z519,(R (R Z1422 u90 90) u96 96),(R Z2327 u125 125),Z3575⟩,⟨(R u47 (R u7 Z701 7) 47),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2630,Z3782⟩,⟨Z937,(R (R Z1823 u44 44) u52 52),Z2846,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3928,(R u1 Z17 1),(R u1 Z17 1)⟩,Z950,Z1833,(R Z2854 u120 120)⟩,⟨⟨(R u71 Z310 71),Z4033,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1124 7),(R u48 Z2016 48),Z3335⟩,⟨Z527,Z1430,(R u42 Z2336 42),Z3591⟩,⟨(R u71 Z717 71),(R u1 Z1644 1),(R Z2645 u123 123),Z3789⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3951,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z999,(R Z1874 u5 5),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z373 1),Z4076,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,(R u121 Z2102 121),Z3385⟩,⟨Z578,(R Z1477 u125 125),(R u47 Z2401 47),Z3642⟩,⟨(R u1 Z795 1),Z1693,(R Z2725 u61 61),Z3830⟩⟩,⟨⟨⟨Z162,Z3979,Z162,Z162⟩,Z1043,(R u6 Z1918 6),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u42 Z425 42),Z4127,(R u42 Z425 42),(R u42 Z425 42)⟩,(R Z1263 u90 90),(R u47 Z2188 47),Z3443⟩,⟨Z622,(R u32 Z1535 32),(R u57 Z2506 57),Z3707⟩,⟨(R u50 (R u26 Z854 26) 50),Z1751,(R u56 Z2756 56),Z3864⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4005,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1089 70),Z1958,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨Z493,Z1362,(R (R Z2275 u106 106) u112 112),Z3522⟩,⟨(R u70 Z664 70),Z1576,Z2613,Z3758⟩,⟨Z911,Z1783,(R u56 Z2813 56),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3934,(R u65 Z23 65),(R u65 Z23 65)⟩,Z957,Z1841,(R u56 Z2862 56)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4039,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1130 7),(R u56 (R u48 Z2025 48) 56),Z3351⟩,⟨(R (R Z551 u28 28) u44 44),(R (R Z1453 u25 25) u61 61),(R u126 Z2365 126),Z3613⟩,⟨(R u71 Z729 71),(R u1 Z1653 1),Z2683,Z3803⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3959,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1003,Z1883,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z391 u25 25),Z4084,(R Z391 u25 25),(R Z391 u25 25)⟩,(R u56 (R u32 Z1172 32) 56),(R u121 Z2109 121),Z3403⟩,⟨Z586,Z1481,(R u48 (R u47 Z2444 47) 48),Z3649⟩,⟨(R u65 Z824 65),(R u50 (R u42 Z1701 42) 50),Z2732,Z3835⟩⟩,⟨⟨⟨Z188,Z3985,Z188,Z188⟩,(R Z1053 u69 69),Z1926,(R u126 Z3200 126)⟩,⟨⟨(R u42 Z434 42),Z4135,(R u42 Z434 42),(R u42 Z434 42)⟩,(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),(R (R Z2217 u111 111) u123 123),Z3456⟩,⟨Z633,(R u32 Z1539 32),(R u121 Z2531 121),Z3713⟩,⟨(R u50 (R u26 Z863 26) 50),Z1758,(R u56 (R u50 Z2765 50) 56),Z3880⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4013,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),(R u7 Z1971 7),Z3317⟩,⟨Z503,(R Z1372 u123 123),Z2307,Z3564⟩,⟨(R u70 Z679 70),(R Z1584 u96 96),(R (R Z2618 u52 52) u59 59),Z3762⟩,⟨Z921,Z1794,Z2819,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z977 u28 28) u52 52),Z1846,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4047,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1144 71),(R (R Z2063 u112 112) u120 120),Z3359⟩,⟨Z561,Z1459,(R u48 (R u47 Z2385 47) 48),Z3617⟩,⟨(R u48 (R u32 Z749 32) 48),(R u65 Z1673 65),(R (R Z2696 u114 114) u120 120),Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3967,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1025 u5 5),Z1890,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z405 65),Z4103,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1190,(R u42 Z2135 42),Z3427⟩,⟨(R Z604 u5 5),(R u26 Z1486 26),(R u57 (R u50 Z2490 50) 57),Z3654⟩,⟨(R u65 Z832 65),(R u50 (R u42 Z1710 42) 50),Z2745,Z3841⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3991,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1063 6),(R u70 Z1941 70),(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z474,Z4155,Z474,Z474⟩,Z1339,(R (R Z2222 u111 111) u123 123),Z3505⟩,⟨(R u6 Z644 6),(R u32 Z1544 32),(R u50 Z2551 50),Z3719⟩,⟨(R (R Z897 u90 90) u114 114),Z1769,(R (R Z2802 u114 114) u120 120),Z3884⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4018,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1103 70),(R u71 Z1988 71),Z3321⟩,⟨Z510,Z1410,(R (R Z2323 u111 111) u125 125),Z3570⟩,⟨(R u7 Z691 7),(R u32 Z1595 32),Z2624,Z3776⟩,⟨Z931,Z1800,Z2843,Z3912⟩⟩⟩,⟨⟨⟨⟨Z35,Z3945,Z35,Z35⟩,Z991,Z1850,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4068,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1152 71),(R u57 (R u42 Z2072 42) 57),Z3376⟩,⟨Z574,Z1466,(R u48 (R u47 Z2389 47) 48),Z3623⟩,⟨(R u48 (R u32 Z758 32) 48),(R u65 Z1682 65),(R Z2721 u61 61),Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3973,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1035,(R Z1901 u69 69),Z3098⟩,⟨⟨(R u65 Z412 65),Z4110,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1257 121),(R (R u42 Z2142 42) u58 58),Z3436⟩,⟨Z613,(R u126 Z1516 126),(R u57 Z2499 57),Z3661⟩,⟨Z840,(R (R Z1745 u106 106) u114 114),(R Z2751 u125 125),Z3860⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3997,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1074 6),(R u70 Z1949 70),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z481,Z4166,Z481,Z481⟩,Z1349,Z2269,Z3512⟩,⟨(R u6 Z651 6),Z1571,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3752⟩,⟨Z903,Z1775,(R u56 Z2809 56),Z3897⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4026,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1116 7),(R u71 Z2000 71),Z3327⟩,⟨Z521,(R (R Z1423 u90 90) u96 96),(R (R Z2328 u111 111) u125 125),Z3577⟩,⟨(R u7 Z703 7),(R (R u32 Z1611 32) u64 64),Z2639,Z3783⟩,⟨Z939,(R (R Z1824 u44 44) u52 52),Z2847,Z3920⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
