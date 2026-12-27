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
private def s2108728 : Store4 := (node (node (node (node (node (lf 141841429217284) (lf 797232803100295312) (lf 131407277777095) (lf 3391845)) (node (lf 1695919) (lf 15235326147) (lf 62129856929871) (lf 15436128358)) (node (lf 981871590655615122) (lf 129206509461699) (lf 141303956185273) (lf 126454038577176)) (node (lf 1333091880732491784) (lf 118761685827734) (lf 3522841) (lf 1333091880732491784))) (node (node (lf 1122437) (lf 101717107875993) (lf 136905372803273) (lf 3178861)) (node (lf 945840594210685075) (lf 112163609419908) (lf 132507192090799) (lf 1491079)) (node (lf 4228112407) (lf 15906480331) (lf 8523735103) (lf 13423263816)) (node (lf 102816082649251) (lf 120960977617098) (lf 3309867) (lf 102816082649251))) (node (node (lf 79791760605864921497911300) (lf 499757) (lf 1630363545428901930) (lf 3473785)) (node (lf 118209782161559) (lf 127007486173379) (lf 9372026984762365821102) (lf 16644104312)) (node (lf 88521156264080) (lf 16040730831) (lf 3227907) (lf 117661166649416)) (node (lf 11879686309) (lf 1040475) (lf 3211591) (lf 11879686309))) (node (node (lf 1417373) (lf 860289795624386718) (lf 7315742797) (lf 1187973)) (node (lf 6789122479188201341064) (lf 128106595131529) (lf 141303419314385) (lf 14630920282)) (node (lf 1324083581899038726) (lf 14430134467) (lf 3260685) (lf 136354072559706)) (node (lf 12819243183) (lf 15772442819) (lf 3473749) (lf 12819243183)))) (node (node (node (lf 1204359) (lf 499733) (lf 131407143297191) (lf 3539301)) (node (lf 270353) (lf 14161633475) (lf 62129856897071) (lf 16107217008)) (node (lf 4093878293) (lf 1053955576194228418) (lf 140754200363192) (lf 139648178307096)) (node (lf 101716705222793) (lf 136903762043033) (lf 3391773) (lf 101716705222793))) (node (node (lf 73735) (lf 101717040758936) (lf 1117024664621465800) (lf 3285391)) (node (lf 204821) (lf 56630151028807) (lf 140203907735759) (lf 13422878792)) (node (lf 10671579287) (lf 14832738501) (lf 140754603065534) (lf 15704965226)) (node (lf 837765199746654370) (lf 120410617757850) (lf 3506485) (lf 837765199746654370))) (node (node (lf 7379454313395251101828) (lf 103916332482716) (lf 131407411962059) (lf 3219847)) (node (lf 7895918115861830975622) (lf 8486430125394151096454) (lf 62129856946225) (lf 10201735192)) (node (lf 15235113123) (lf 1071971074416656582) (lf 3416479) (lf 131954818023496)) (node (lf 15906349229) (lf 712735) (lf 3408201) (lf 15906349229))) (node (node (lf 253969) (lf 175926021685280) (lf 13429734148749316948012) (lf 11275378728)) (node (lf 7969822190145161560200) (lf 8560226109437932765320) (lf 9445818464107209818288) (lf 15704662122)) (node (lf 100617059377319) (lf 6241689621) (lf 3211535) (lf 136354877866086)) (node (lf 16040452267) (lf 23891640388) (lf 3424599) (lf 16040452267)))) (node (node (node (lf 1597587) (lf 105015777091735) (lf 1071984270166769830) (lf 3457383)) (node (lf 1319057) (lf 5167947843) (lf 69826438324303) (lf 17046741118)) (node (lf 12684861595) (lf 5436448837) (lf 17248919773) (lf 117659019165736)) (node (lf 8560118009301034123400) (lf 136354006220952) (lf 3227943) (lf 8560118009301034123400))) (node (node (lf 1122439) (lf 103916399583387) (lf 1117024664621220008) (lf 3457393)) (node (lf 1237015) (lf 98530627489893313900199942) (lf 131407411994799) (lf 14630838362)) (node (lf 1318945) (lf 5436465223) (lf 17249067249) (lf 13423296584)) (node (lf 3288703013) (lf 6241869853) (lf 3350935) (lf 3288703013))) (node (node (lf 368669) (lf 1432213954964602910) (lf 1071986469458690218) (lf 3408255)) (node (lf 18143619768341) (lf 1477220814650114056) (lf 1657386792662171696) (lf 1491089)) (node (lf 3020234789) (lf 7583965257) (lf 3547567) (lf 126458199326806)) (node (lf 4228259887) (lf 12913288354633530064926) (lf 3539273) (lf 4228259887))) (node (node (lf 1302673) (lf 1597507) (lf 15906726093) (lf 1523845)) (node (lf 102815008792731) (lf 1663051) (lf 1851602) (lf 16644186232)) (node (lf 127005875364007) (lf 186923151294484) (lf 3326223) (lf 139653681234026)) (node (lf 8781505959783715651750) (lf 1892455) (lf 3318163) (lf 8781505959783715651750)))) (node (node (node (lf 73733) (lf 104465954168982) (lf 132506789404841) (lf 3391851)) (node (lf 14161191059) (lf 598085) (lf 110621361574202983892762670) (lf 10201653272)) (node (lf 1302559) (lf 7315628109) (lf 17181671612) (lf 131952670539816)) (node (lf 102816082665643) (lf 121510733439179) (lf 3457321) (lf 102816082665643))) (node (node (lf 1122313) (lf 855787295844155546) (lf 1630363545496281130) (lf 3375481)) (node (lf 100615582834835) (lf 118211393167559) (lf 140203773452463) (lf 15704580202)) (node (lf 2214830105) (lf 7449731147) (lf 3162371) (lf 15704997994)) (node (lf 7315234853) (lf 14832853149) (lf 3522881) (lf 7315234853))) (node (node (lf 1679505) (lf 140200551866543) (lf 1941613) (lf 1089543)) (node (lf 119307817394327) (lf 119311039013063) (lf 132507192107241) (lf 13422960712)) (node (lf 94569074278532) (lf 1080978823360118928) (lf 3227913) (lf 139652339056726)) (node (lf 4228243495) (lf 193520221159456) (lf 3178833) (lf 4228243495))) (node (node (lf 1433735) (lf 1450199766641705027) (lf 1080994218401956012) (lf 14362386518)) (node (lf 120407194820755) (lf 120410416455883) (lf 3080313) (lf 12215058456)) (node (lf 22542605918217) (lf 119311441649815) (lf 3408153) (lf 22542605918217)) (node (lf 3288703017) (lf 196819494158374) (lf 3490145) (lf 3288703017))))) (node (node (node (node (lf 1204357) (lf 1080961229026328720) (lf 131407277777063) (lf 3424613)) (node (lf 927837191354318982) (lf 13624729795) (lf 62129856929839) (lf 15704342533)) (node (lf 1286173) (lf 129207314800843) (lf 141303956054201) (lf 128653061865496)) (node (lf 128105521160359) (lf 118211594469526) (lf 3195163) (lf 128105521160359))) (node (node (lf 1220741) (lf 136901614297257) (lf 136905372803241) (lf 3309933)) (node (lf 1220629) (lf 1630279) (lf 140203907735783) (lf 1523719)) (node (lf 253975) (lf 14027432133) (lf 210015244632126) (lf 14362787926)) (node (lf 129204361715875) (lf 120960977617050) (lf 3391797) (lf 129204361715875))) (node (node (lf 110512261243017) (lf 499741) (lf 131407546245347) (lf 3506553)) (node (lf 118209782145171) (lf 127008023044291) (lf 9372022478413690945710) (lf 17046683655)) (node (lf 11476967587) (lf 13893198023) (lf 3293443) (lf 119860189937736)) (node (lf 12685025453) (lf 745503) (lf 3227975) (lf 12685025453))) (node (node (lf 1679517) (lf 1144019321196232862) (lf 7315742765) (lf 10200743941)) (node (lf 7969714099905612644488) (lf 128107668971721) (lf 9445818464107210014928) (lf 15435874321)) (node (lf 10847144907794660253702) (lf 14430134419) (lf 3293453) (lf 139652607492186)) (node (lf 16040468655) (lf 15772442787) (lf 3490133) (lf 16040468655)))) (node (node (node (lf 1335431) (lf 303125) (lf 1071984270166999238) (lf 3359079)) (node (lf 401425) (lf 15235375299) (lf 69826572574767) (lf 16643981317)) (node (lf 6241361941) (lf 1679437) (lf 140754200232120) (lf 12215189544)) (node (lf 6789194545579406164104) (lf 136903761928345) (lf 3440925) (lf 6789194545579406164104))) (node (node (lf 188423) (lf 136351858475176) (lf 1117024664621465768) (lf 3375473)) (node (lf 237589) (lf 56630687899719) (lf 140203907735727) (lf 14362001415)) (node (lf 12819095707) (lf 15906611405) (lf 17181958334) (lf 16107618416)) (node (lf 1053937981860438178) (lf 1810525) (lf 3522869) (lf 1053937981860438178))) (node (node (lf 237585) (lf 1564735) (lf 131407411765419) (lf 3416479)) (node (lf 7896026202252887867526) (lf 8486466157489704943750) (lf 62129856716849) (lf 11274616849)) (node (lf 1017906985415508131) (lf 1712209) (lf 3449251) (lf 136352864600136)) (node (lf 8707709976289488486564) (lf 1040463) (lf 3424585) (lf 8707709976289488486564))) (node (node (lf 385041) (lf 1441185969645944864) (lf 16175177963) (lf 1490949)) (node (lf 1269787) (lf 8560262138234951729288) (lf 9445818464106941382832) (lf 16107044881)) (node (lf 127005875314855) (lf 22817767492) (lf 3244303) (lf 139653412798566)) (node (lf 12819226791) (lf 23891640356) (lf 3473751) (lf 12819226791)))) (node (node (node (lf 1597603) (lf 101717107859607) (lf 1071983720075411622) (lf 3506535)) (node (lf 1450129) (lf 5167947843) (lf 69826438324271) (lf 1187847)) (node (lf 14832345243) (lf 6241787981) (lf 17248788669) (lf 119858042454056)) (node (lf 8560118009301034107016) (lf 136354006106264) (lf 3309863) (lf 8560118009301034107016))) (node (node (lf 1237127) (lf 105015911211163) (lf 1925227) (lf 3482023)) (node (lf 47830836387863) (lf 113812943986883) (lf 140203773485263) (lf 15435874311)) (node (lf 2214846489) (lf 663631) (lf 141304358969585) (lf 14362820694)) (node (lf 4094042157) (lf 761933) (lf 3408193) (lf 4094042157))) (node (node (lf 9887797121271134814212) (lf 105015911309487) (lf 1071986469458493610) (lf 3441023)) (node (lf 1261025489527685140) (lf 1477224663142154248) (lf 13577312605488510795824) (lf 1523729)) (node (lf 335909) (lf 101553901283135817486237712) (lf 3383707) (lf 128657222615126)) (node (lf 7449485359) (lf 761937) (lf 3162443) (lf 7449485359))) (node (node (lf 1433745) (lf 4765294659) (lf 15906726061) (lf 13422362629)) (node (lf 120407194837147) (lf 12175256455500821782594) (lf 2039929) (lf 17046683665)) (node (lf 8486285992611741450374) (lf 186923151294484) (lf 3227927) (lf 136355548954736)) (node (lf 1450033) (lf 196819964190790) (lf 3342687) (lf 1450033)))) (node (node (node (lf 172037) (lf 101167352037526) (lf 136904835915977) (lf 3441003)) (node (lf 10403111059) (lf 630853) (lf 132507192090855) (lf 11274616839)) (node (lf 270367) (lf 14027432139) (lf 140753327849660) (lf 136350717116456)) (node (lf 102815948431523) (lf 121510733439131) (lf 3506473) (lf 102815948431523))) (node (node (lf 40134926082057) (lf 103366643761306) (lf 13355938164705535279146) (lf 3408249)) (node (lf 118207768879251) (lf 127007486189767) (lf 9372026984762366017742) (lf 16107044871)) (node (lf 270365) (lf 647239) (lf 3187075) (lf 16107651184)) (node (lf 7315365933) (lf 121510666272924) (lf 3547567) (lf 7315365933))) (node (node (lf 1286277) (lf 140200551866527) (lf 7584194667) (lf 1106053)) (node (lf 101715094462601) (lf 128107668906183) (lf 141303419363561) (lf 14362001425)) (node (lf 94569275629700) (lf 1080978823360086160) (lf 3178765) (lf 126458467762266)) (node (lf 7449468967) (lf 15772475619) (lf 3375445) (lf 7449468967))) (node (node (lf 1695879) (lf 13356277955) (lf 1957999) (lf 14630469637)) (node (lf 120409073901723) (lf 120410282221763) (lf 3080313) (lf 12483493912)) (node (lf 1333091880732508196) (lf 118761685926086) (lf 3424537) (lf 1333091880732508196)) (node (lf 7583703085) (lf 131407277777123) (lf 3514795) (lf 7583703085))))) (node (node (node (node (lf 1335429) (lf 1080961228892078224) (lf 128108608413863) (lf 3457381)) (node (lf 1187857) (lf 14161600707) (lf 69826572574823) (lf 15704563818)) (node (lf 2214830101) (lf 129207314768067) (lf 136904835801273) (lf 131951596797976)) (node (lf 101716168319113) (lf 136903762043081) (lf 3244315) (lf 101716168319113))) (node (node (lf 1351813) (lf 136901614297241) (lf 132506789159081) (lf 3342701)) (node (lf 1946361877) (lf 56629748359235) (lf 132507192058063) (lf 1523847)) (node (lf 516127) (lf 14832771277) (lf 141304358887615) (lf 14631223386)) (node (lf 129205167055019) (lf 120960977551514) (lf 3424565) (lf 129205167055019))) (node (node (lf 6198790635083801870468) (lf 12685107373) (lf 131407546245323) (lf 3539321)) (node (lf 118209782210711) (lf 127008023109831) (lf 1974385) (lf 17046757502)) (node (lf 11476983971) (lf 16040714443) (lf 3326211) (lf 126457259802696)) (node (lf 12684992677) (lf 712783) (lf 3342663) (lf 12684992677))) (node (node (lf 1679533) (lf 1144019320927797406) (lf 7584194637) (lf 10201636888)) (node (lf 7969822186296669536392) (lf 8560262142083443769540) (lf 9445818464107210014896) (lf 15436226662)) (node (lf 100616656707747) (lf 14698569923) (lf 3326221) (lf 128658296356966)) (node (lf 11745452199) (lf 1053968771877191842) (lf 3539285) (lf 11745452199)))) (node (node (node (lf 1597575) (lf 4093943829) (lf 1071984270166999206) (lf 3408231)) (node (lf 663569) (lf 8338874188302428700867) (lf 69826438324327) (lf 16644087928)) (node (lf 6241624093) (lf 5167996997) (lf 136904768684216) (lf 12483625000)) (node (lf 8560081976655523119240) (lf 136354006221000) (lf 3490077) (lf 8560081976655523119240))) (node (node (lf 319495) (lf 136351858360472) (lf 1080992019110232232) (lf 3408241)) (node (lf 85771907383428) (lf 56630687883331) (lf 140203773485287) (lf 14362402902)) (node (lf 12819095703) (lf 8707854109071898132676) (lf 17114710206) (lf 16644489336)) (node (lf 1053944579064430763) (lf 761947) (lf 3244351) (lf 1053944579064430763))) (node (node (lf 368657) (lf 8523341871) (lf 129207851638955) (lf 3359103)) (node (lf 7896026205551422750854) (lf 1646665) (lf 62129722499121) (lf 11275477032)) (node (lf 1351717) (lf 7583965263) (lf 3482023) (lf 139651399532616)) (node (lf 1433647) (lf 1040415) (lf 3457353) (lf 1433647))) (node (node (lf 647185) (lf 175926021586976) (lf 132507057873101) (lf 1491077)) (node (lf 155033153011739) (lf 8560262142083443769480) (lf 9445818463007429755056) (lf 16107315312)) (node (lf 127005338427555) (lf 22817767444) (lf 3260687) (lf 131957099724906)) (node (lf 16040452263) (lf 23891312676) (lf 3391835) (lf 16040452263)))) (node (node (node (lf 873787397950718084) (lf 105015642742935) (lf 136905372803303) (lf 3539303)) (node (lf 1712273) (lf 565315) (lf 69826438291535) (lf 1187975)) (node (lf 10805813397) (lf 7315529805) (lf 17181802716) (lf 126455112319016)) (node (lf 1400875) (lf 1794139) (lf 3408169) (lf 1400875))) (node (node (lf 1368199) (lf 104466222637226) (lf 61030211084363) (lf 3506545)) (node (lf 1252017190694215686) (lf 118210990497987) (lf 140203773485231) (lf 15436144742)) (node (lf 270367) (lf 5302214727) (lf 17249018097) (lf 14631256154)) (node (lf 7315267629) (lf 761885) (lf 3440961) (lf 7315267629))) (node (node (lf 1286289) (lf 105015911309471) (lf 1062978719843958954) (lf 3473791)) (node (lf 1261025489527685128) (lf 1477224663142137864) (lf 1657386792661942320) (lf 1523857)) (node (lf 368677) (lf 132505178595529) (lf 3178761) (lf 131955757547606)) (node (lf 3154468903) (lf 761889) (lf 3195211) (lf 3154468903))) (node (node (lf 1695889) (lf 5033730115) (lf 16175177933) (lf 13422862408)) (node (lf 120409073885339) (lf 12175328513094859710530) (lf 3080313) (lf 17046839422)) (node (lf 8486322024707295297670) (lf 1761367) (lf 3277079) (lf 139654083887216)) (node (lf 62125695688745) (lf 196819964190758) (lf 3408225) (lf 62125695688745)))) (node (node (node (lf 303109) (lf 855785096552431766) (lf 136904835915945) (lf 3457387)) (node (lf 14161207443) (lf 109964384813188) (lf 140203907735787) (lf 11275395112)) (node (lf 4228112411) (lf 13758980293) (lf 15839494332) (lf 139649252048936)) (node (lf 129204227498147) (lf 121510733373595) (lf 3522857) (lf 129204227498147))) (node (node (lf 79790579942186610048679940) (lf 104466155389082) (lf 13355938164705535279146) (lf 3424633)) (node (lf 100615985504407) (lf 127008023060679) (lf 9372026984762366017710) (lf 16107233392)) (node (lf 270361) (lf 909391) (lf 3195139) (lf 16644522104)) (node (lf 12684992683) (lf 745559) (lf 3391811) (lf 12684992683))) (node (node (lf 1417349) (lf 140200551833775) (lf 62129722712141) (lf 1187845)) (node (lf 119309428007063) (lf 128107132035269) (lf 132507192074449) (lf 14362484822)) (node (lf 1368103) (lf 1080978823225868432) (lf 3195149) (lf 128657491050586)) (node (lf 7449600047) (lf 15504007363) (lf 3391829) (lf 7449600047))) (node (node (lf 1433759) (lf 13624713411) (lf 62129856929895) (lf 14630821978)) (node (lf 120409073868947) (lf 129207314784459) (lf 3080313) (lf 117657945423896)) (node (lf 1333088032240467976) (lf 118761685926038) (lf 3473689) (lf 1333088032240467976)) (node (lf 7583703081) (lf 128108608643271) (lf 3539297) (lf 7583703081))))) (node (node (node (node (lf 1597573) (lf 499749) (lf 131407143526599) (lf 3506533)) (node (lf 139273) (lf 15235342531) (lf 62129856897103) (lf 16107044869)) (node (lf 6241394717) (lf 981897982156300482) (lf 140754200363224) (lf 136349643374616)) (node (lf 128105521160357) (lf 119311441666201) (lf 3277083) (lf 128105521160357))) (node (node (lf 1613957) (lf 136901614182553) (lf 136904835670185) (lf 3211631)) (node (lf 1946361877) (lf 47834058006599) (lf 132507192058031) (lf 13422362631)) (node (lf 12819112095) (lf 15906513101) (lf 17181958382) (lf 15436529766)) (node (lf 129205167022243) (lf 990912328639266970) (lf 3473717) (lf 129205167022243))) (node (node (lf 7379382255801213173892) (lf 12685107357) (lf 130307900334283) (lf 3187075)) (node (lf 6715326495144419672198) (lf 7896134315035445444742) (lf 62129856946257) (lf 10200743953)) (node (lf 15235080355) (lf 16040714439) (lf 3350935) (lf 128656283091016)) (node (lf 15906218149) (lf 1040471) (lf 3375433) (lf 15906218149))) (node (node (lf 918828892453732484) (lf 175926021685296) (lf 7584194605) (lf 11274616837)) (node (lf 7969822190145161576584) (lf 7969930299079227113608) (lf 8892402629997261095088) (lf 15704342545)) (node (lf 127004935774371) (lf 14698569875) (lf 3162383) (lf 131956831289446)) (node (lf 12819226795) (lf 7315431461) (lf 3359063) (lf 12819226795)))) (node (node (node (lf 1335443) (lf 169328817504276) (lf 1044962122311188646) (lf 3424615)) (node (lf 1187977) (lf 1613893) (lf 61030076833839) (lf 17046683653)) (node (lf 85837127663781805736280084) (lf 7315497035) (lf 1153058409375531192) (lf 109962437656616)) (node (lf 8560118005452542083208) (lf 119311374549144) (lf 3211559) (lf 8560118005452542083208))) (node (node (lf 581639) (lf 105016045559963) (lf 1117020816129196200) (lf 3441009)) (node (lf 85772108734596) (lf 56630687948871) (lf 131407411994831) (lf 14630469639)) (node (lf 855771900802187414) (lf 1695823) (lf 17249067257) (lf 17047142526)) (node (lf 1417261) (lf 6241869901) (lf 3309887) (lf 1417261))) (node (node (lf 630801) (lf 8523341855) (lf 1071986469458690250) (lf 3383707)) (node (lf 1253401) (lf 1477224663142154308) (lf 1657386792662171728) (lf 1490961)) (node (lf 3020234789) (lf 7583965261) (lf 3514795) (lf 119861129461846)) (node (lf 3288719399) (lf 8523538463) (lf 3490121) (lf 3288719399))) (node (node (lf 9961593105864873607174) (lf 175925887369248) (lf 132507057873069) (lf 1523717)) (node (lf 155037179559963) (lf 8560262142083443753096) (lf 1859795) (lf 16643981329)) (node (lf 127005875298467) (lf 22817570836) (lf 3293455) (lf 136355146301546)) (node (lf 16040583343) (lf 195720318058532) (lf 3211615) (lf 16040583343)))) (node (node (node (lf 1089541) (lf 104465954168998) (lf 132506789404873) (lf 3359083)) (node (lf 10134659219) (lf 5167980613) (lf 69826438291503) (lf 10200743943)) (node (lf 14832607389) (lf 7315497029) (lf 17181802684) (lf 128654135607336)) (node (lf 163830319906859) (lf 1558296054712582170) (lf 3424553) (lf 163830319906859))) (node (node (lf 1630343) (lf 104466222637210) (lf 1630363545496281162) (lf 3252619)) (node (lf 1252047977422446598) (lf 127007083520195) (lf 140203773452495) (lf 15704342535)) (node (lf 2214830105) (lf 647243) (lf 141304291852528) (lf 15436562534)) (node (lf 4094009381) (lf 14832853197) (lf 3473729) (lf 4094009381))) (node (node (lf 1417361) (lf 140200551866551) (lf 1071985919098699946) (lf 3539327)) (node (lf 1261025489527668744) (lf 128106595147973) (lf 1657386792527724592) (lf 13422362641)) (node (lf 95119098552483) (lf 941365585509941392) (lf 3211529) (lf 136353804124246)) (node (lf 4228243499) (lf 663585) (lf 3244363) (lf 4228243499))) (node (node (lf 1302663) (lf 5033746499) (lf 16175177901) (lf 14362001413)) (node (lf 102815008776339) (lf 12175328519692063703115) (lf 3080313) (lf 92369177608216)) (node (lf 1384489) (lf 188022327394326) (lf 3375385) (lf 139654620758136)) (node (lf 7583703087) (lf 1612349146650951718) (lf 3440993) (lf 7583703087)))) (node (node (node (lf 565253) (lf 104465886920854) (lf 128108608430249) (lf 3506539)) (node (lf 14161240211) (lf 112163408068740) (lf 132507192090831) (lf 1490951)) (node (lf 253979) (lf 14832738507) (lf 2089087) (lf 1523894)) (node (lf 129205167038635) (lf 120410684874907) (lf 3195179) (lf 129205167038635))) (node (node (lf 79791760533807327459983364) (lf 1548349) (lf 1630362445917274154) (lf 3449251)) (node (lf 118208171548823) (lf 118211393151171) (lf 8855513644349823500462) (lf 16643981319)) (node (lf 88521290514576) (lf 14027448523) (lf 3219847) (lf 17047175294)) (node (lf 15906218155) (lf 745551) (lf 3490115) (lf 15906218155))) (node (node (lf 1679493) (lf 140200551833759) (lf 62129722712109) (lf 1089553)) (node (lf 119309428007061) (lf 128107668906181) (lf 141303419347177) (lf 14630469649)) (node (lf 56628003282983) (lf 14698602707) (lf 3244301) (lf 131956025983066)) (node (lf 11879702695) (lf 15504007331) (lf 3424597) (lf 11879702695))) (node (node (lf 1695903) (lf 14161584323) (lf 69826572574827) (lf 15435874309)) (node (lf 837756402579759250) (lf 120410416439491) (lf 141303956185305) (lf 119856968712216)) (node (lf 1333091880732508168) (lf 972895731106496662) (lf 3490073) (lf 1333091880732508168)) (node (lf 132503030833321) (lf 128108608643239) (lf 3375461) (lf 132503030833321))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba3bcc167081d 0x19242b4477b8ad2 0x1df6000806f0a7a 0xacc3bfc2ff0519) (w 0x1e0615e837a8567 0x19a3c1c3030741 0x13d23c2c47308e2 0x1e262a987878c72)) (q (w 0x14c29c86470ab5 0x523c6c0010f17 0x11523c7c3e107c6 0x23c8c3e1060a) (w 0x11f41fa45398a72 0x14c29f855c8f27 0x14aa3cbc5690f2b 0xc8403347998a5e))) (q (q (w 0x1e6e22884570392 0x19a3cec2470f09 0x5543c5479f876e 0x154c2ed478b8002) (w 0xf6c27847a186d6 0x1e962a686048f47 0x14b23d3c0fd0745 0x18cc30847a984b6)) (q (w 0x1804325863a8f57 0x1ebe29885268f5b 0x116c21d47b18952 0x96c12c80828f67) (w 0x1ede19085148f6b 0x149a3dcc3df0029 0x7bc04147bb8a66 0x185e32786168f7b)))) (q (q (q (w 0x1efe0b3841d081d 0x115a3e0c45b0871 0xd1c04147c3834e 0xd1c3de47c58972) (w 0x1ede18f87b68f7b 0x182a3e3c29907d9 0x128c27547c98c9e 0x170e31b85c28f97)) (q (w 0x1f36157833d07e5 0x16422e7c54f0b9d 0x18cc32045918c6e 0x18fc31747cf8b9a) (w 0x1eb427d47d18c7a 0xfcc3e486388fa7 0x1f5e327864c8fab 0x192c2ee47d98c72))) (q (q (w 0x17823eec5c90fb7 0xdbc3efc6050c66 0x178e2a785e28fc3 0x13e23ecc7d909f1) (w 0x1f962a487e38c76 0x15442d547e78bba 0x7c00d836e8b57 0x1fae25185288fd3)) (q (w 0x160a2ccc54d0b31 0x8fc10745838c92 0x1fbe1af83a28fdb 0x1fc61d5823f0a31) (w 0x13da3f9c33d0a45 0x16d43fac54b0c7a 0x1fe621085068fef 0x19a3fdc5fb0afd))))) (q (q (q (q (w 0x192c30047fd88ee 0x168a400c5c90fff 0x190c27c45a38c96 0xfca2a7c57f0a9e) (w 0x105428348038546 0xf642a585f6900b 0x7ac04148078bbe 0x83c2d185789013)) (q (w 0x7400d801901ae 0x203615e840a9017 0x8da407c4b70a4d 0x12141fa481184ae) (w 0x205624283f29027 0xfb23fec4750ff9 0x1f1a40bc01f003a 0x17fc1f648198fc2))) (q (q (w 0x206e291864d0aa6 0x16722cbc63f0b2d 0x182c1fc459d8aa2 0x8f23c3c7870aa6) (w 0x4f406b481d81fa 0x20861a882d4903f 0xdba411c23f046d 0x15e4412c5490bba)) (q (w 0x6c00c813d01ae 0x201c1b9401b803e 0x209e40082d4900f 0x171a414c0fd0751) (w 0x15c2415c60b0c9e 0x20822a3c06f0a8e 0xfca2b8c01f0032 0x1f242ff48218556)))) (q (q (q (w 0x20be32785e6905b 0x14322f4c63f0bd1 0x57410d48318712 0x20d61ed840a9067) (w 0x17842a6860507d9 0x1fa43ed863a906f 0x5bc10d483989f2 0x173631985cc9077)) (q (w 0x86a41ec7e706dd 0x105c206483f82ca 0x210e15d840a9083 0x21161a2833f09d5) (w 0x35a3cfc3b90f3d 0xca414f48478076 0x212e0b581909093 0x213613e831d053d))) (q (q (w 0xdaa2e9c6470ba5 0xa641f4884f8fbe 0x214e2f1836c90a3 0x190a42ac4ed0dd9) (w 0x14ec29c485790a6 0x14ee3f083e88a73 0xfa242cc3a10dc1 0x2a41b6485b8532)) (q (w 0x217e1c586c910bb 0x1bc2430c85b0db1 0xf0442c486389ea 0x21960a987c690b3) (w 0x216a433c55b00a5 0x14c43e5486988b6 0x34a3e5c0950126 0xb2a435c0a9027a)))))) (q (q (q (q (q (w 0xe14436c1750026 0x18e427d86f10446 0xa8c1fb860b0aa6 0xba40c9847b02ba) (w 0x1a5421284eb031a 0x24c047807500e6 0x3521fbc3f1012a 0x95c36a486f827a)) (q (w 0x21ce29386f490e3 0xfdc43ac2990db1 0x182a1fbc14d051e 0x21de1fa87898f12) (w 0xfde30083f707d1 0xdaa43cc0a906dd 0x95c295487b8756 0x21fe36886d510fb))) (q (q (w 0xf9c28a85dd10f5 0x1bd21fbc3f708b2 0x182c1fa848d0a62 0x1bc427a86390aa6) (w 0x62c0c9815d09fe 0xbca43dc093011e 0x22062208439061e 0x14fe29f853d0001)) (q (w 0x148c0ec81250ef9 0x109436c82a50552 0xfd41f9815d031a 0x1974049808f010a) (w 0x14c437a848d0d26 0x18e42a9860b0c9a 0x21ec28186f109ea 0xaa60a686e907ee)))) (q (q (q (w 0x73c349858f02c1 0xfcc26882730a7e 0x152c305862f07ea 0x13d431c863d0aa6) (w 0xfde0bb86930cba 0x64c174822310d9 0x1a541c28427031a 0x24c047807500e6)) (q (w 0xa3c1f88875012a 0x152c1fb86f08a97 0x11f4300814d07d2 0x1ba415486ed08b6) (w 0x6340b586d08553 0x6dc0d8826687ef 0x1e5e3cb806e8363 0x296052813901a5))) (q (q (w 0x21b60c6841f10c1 0x14f243dc13d04dd 0x14f6000858f0c92 0xf9c368816b10d9) (w 0x18040a68093011e 0x1bb2436c2a90dca 0x220e20c83e908b6 0xfda442c45b07d1)) (q (w 0x24c047886d1106 0x1b94300814d0dd2 0xe1443a42a98552 0x21b6297851487ef) (w 0x13c243ac5350a29 0x29c3c648838516 0x221e349865d010a 0x24c22c845b10a9))))) (q (q (q (q (w 0x193c2bb4855812a 0x222e0a986cc9113 0xa6c1f442a98552 0x12341fa488d88c2) (w 0x224615583f8911f 0x135a3f2c7e50551 0xd44267489386a2 0x1bb43c986e4912b)) (q (w 0x64c0ae8423083a 0x225e049808f0316 0x1b3444cc2230da1 0x226e3f286f102a6) (w 0x1bc444d88971115 0xaa42a4860d0fca 0x1bd2154c6e9029a 0x225e297888b878e))) (q (q (w 0x13aa44dc48d07e5 0x15442dc489d8986 0x16e632b82690aa3 0x33c02a8661015d) (w 0x216c14c87e0815f 0x227e3e983ea8caf 0x9a2450c5310a29 0xc241d448a3827a)) (q (w 0x16402a83ba914b 0x22a60b7840e914f 0x1472455c16f0825 0x228444548ad847e) (w 0xeac22c845b0dda 0x1774300836d07d6 0x28c27a863b0a92 0x22be37886e90552)))) (q (q (q (w 0x1b64458c7d30f8d 0x1b2445786dd070e 0x22be37882a9015e 0x1b6440cc2991031) (w 0x2bc36488af0716 0x2152057c2a90146 0x88c10d48af8a6a 0xfcc23d85269167)) (q (w 0x22d615585330c16 0x206636c82a91031 0x212a45bc36701fd 0x22e6049808f0446) (w 0x13ac372847b07e5 0xa8c28a84790f96 0xdbc1d5828f05d2 0x153430585e106da))) (q (q (w 0xfac2ff86050aa6 0x23c02c805710aa 0xaa437480950126 0x222c297888b1032) (w 0xdb41d5851490ab 0xfac302854d0bc2 0x1084376847908b6 0x15c40c885509fe)) (q (w 0x206615486e900b2 0xa6442ac85f0db1 0x15342f0885f86d6 0x11e428a83ab0c0a) (w 0x153627f805700b2 0x105436c88b50dc9 0x17fc2a9854d0842 0x10843e386d88a9b))))))) (q (q (q (q (q (q (w 0x15341f5845b0dda 0x153644582a90dd2 0x134245dc29906d5 0x22bc37648bd83fa) (w 0xa0427848af88b6 0x1b64174829f04fe 0x11ec1f982a30556 0x14cc3e584eb0dca)) (q (w 0x24c04780590cc2 0x154c305888b012a 0x153445783eb0bfe 0x13a213fc6e90552) (w 0x24c24e855388d6 0x26405648af812a 0x216a04cc0550cc2 0x13e422d86410f4a))) (q (q (w 0x23064178638917f 0x1ee2461c15307d9 0x1ee634a866107ba 0x1984165829f05d1) (w 0x23c03a869500b2 0x177442e48c5812a 0x441f245498a92 0x215c27d48c7801e)) (q (w 0xfba464c0a910af 0x183a465c299109e 0x2336329860f8c7e 0xbb2467c3850a19) (w 0x23c15e841b070a 0x11641f448d1812a 0x235620a84ea91a7 0x235e04a80930a6a)))) (q (q (q (w 0x24c275851109cd 0xa3c17348d9812a 0x23760a983ea91b7 0x14a246fc8c709e1) (w 0x238e12588e188f6 0x238612588e109a1 0xfca3e1c3e30f85 0x89407348e588fa)) (q (w 0x239e048808f0182 0x1934315c64f0c55 0x1ee43c784be8c9b 0x1d403986950cc2) (w 0x23a61cd80fd09e2 0x1b62475c45b07d5 0x3f445248ed85ce 0x17ec2fc48ef8022))) (q (q (w 0xd4409e83d88bf3 0x23ce30883f291e3 0x1ba3eac7d509e9 0x1f941f5456b8ad6) (w 0x23aa3f2c6e908b6 0x1bb447ac6e90552 0x1b9247bc4a3095a 0x149c23d88f71042)) (q (w 0x1f9e3f3836a91ef 0x1b2247cc6330c61 0x1ba247dc0b101c6 0x235c23586e5091a) (w 0x254049847b09d2 0xb2414384f089d3 0x23f63d585ea91af 0x23fe29884a30a4d))))) (q (q (q (q (w 0x21aa480c0a901a5 0x1b42481c6c90162 0x15fc1be89030182 0xd7c27a86430bf6) (w 0x26c11b4903914e 0xd4414c82ce920b 0x242614c8372920f 0x13c2485c4ad0a4d)) (q (w 0xaf41c180c30f72 0x240c279835f0726 0x1f3c167490d914e 0xd44151829909ea) (w 0xe1c06086d90706 0x229c481835f121a 0xf64265826c8f9f 0x87c364824b027a))) (q (q (w 0xfcc164815d070e 0xa8c1bc828707f2 0x2436372869500ea 0xe0c061878f0fc9) (w 0x24363308695121a 0x13c2487c35f09e1 0x18fc2da85f7121a 0x190431986110c7a)) (q (w 0x13d431d864b0c02 0x229c1af89030f9e 0x1ba23e7c6d10756 0x121423f86e507b6) (w 0x4404d88a49207 0x17ec2bf8900921b 0x1b2427c813d0c86 0x15fe36e80b10182)))) (q (q (q (w 0x2364319847b11e5 0xe4c27c82db0c82 0x1bb437282a309e6 0xe1c46b48f38f9e) (w 0xd7c34a807511e6 0x101c46c48d7914e 0x235c203c4f107fa 0xd7c2bf838306fa)) (q (w 0x229c36e87cf0dda 0x229c1af84068aff 0x15fe2bf86d0880f 0x9b22e5c63f0b95) (w 0x11341d447cf83fa 0x15ee31f857a91af 0x182c09e888901a5 0x1b9424683f30152))) (q (q (w 0x13c43c786e90f72 0x1b4447380c30d92 0x2c433086950dea 0x1bc41bd82a306fa) (w 0x229c36e835f0afe 0x12fc22483a88f73 0xa1c164842111d2 0x9841bd85070802)) (q (w 0x1c403a86950a4e 0xd7c1be850b0422 0x14bc45386dd0a56 0x1cc2bf86f10f72) (w 0x229c36e835f09e2 0x229c48786dc8893 0xb3c40083e88f73 0x1ba41a883f708b6)))))) (q (q (q (q (q (w 0xb2420383db0dda 0x1d415187b9050e 0x11241c286d90d2a 0x101e36e857f0de2) (w 0x18cc2f080a906e5 0xfdc15483ed0c0a 0x1b423dcc3890d92 0x198434a878f0186)) (q (w 0xd7c20383830f1f 0xeac3dc88a70dba 0x1b742bf86f10892 0x229c36e835f09e2) (w 0xe2c46586d8880f 0x206422d80a90d92 0xeac37686e90552 0x1f2c4454449880e))) (q (q (w 0x1126203854d0892 0x141a2a6c63f0c05 0x21ea2bfc407112e 0x11242bf47b983fa) (w 0x18fc30188dc8893 0x1b6422d88508c07 0x112420a841b0dda 0x242a224c3ab0dd2)) (q (w 0x101c44588018a5e 0x18fc2ef44498892 0x222644584068bbf 0x21ce23d848510e5) (w 0x23c15182ab11d9 0x7f426b48cb812a 0xa643d088b491b3 0xeac2bf84210db2)))) (q (q (q (w 0x9fc20384490dca 0x101c29a8889115e 0x1e8629785268aff 0x101c1f982ab10a9) (w 0x112437288730756 0x15fc37688890a5e 0x7f42a586cc90ab 0xfac1f484d1029a)) (q (w 0x228c11f851708b2 0x23dc36c838b0d92 0x18cc2d9862d0c0a 0x21542ee85e10c96) (w 0x11243728873080e 0x2224297852b0496 0x217a2a5c57f0dda 0x152c306864b0bba))) (q (q (w 0x1f741b5454b8756 0xd441558299059e 0x1f761b284f08c0b 0x217e14f88558502) (w 0xddc05180a911f5 0x18cc2ee85eb06da 0xfcc30686110c96 0x14bc439885f1196)) (q (w 0x198402c83c70dea 0x229c1d58091011e 0x1124372854b080e 0x87a224c57f0dda) (w 0xea407f854b84ae 0x441b282830da2 0xddc165815d0162 0x18442f382e707f2))))) (q (q (q (q (w 0x18cc32788cb0db2 0x190431c828f0532 0x1a5403a84f50fce 0x254047807100aa) (w 0xdda2bfc3f106ea 0x15fc37a45eb8162 0x20dc1b5457f878e 0x119c0fd84d6906f)) (q (w 0x19741eb813b00a6 0x92c296485f810a 0x6de0db826b10e7 0xfac0db80ab00a5) (w 0x217c1ec84c70996 0x1bc2b486490aba 0x21432e847b0912 0x18ec32586010d26))) (q (q (w 0x16d432086330c62 0x13d431e863f0bee 0x1bc0ec826c836f 0x14c2ad86470ace) (w 0x5341f58467099a 0x23c042865d0316 0x132e0ae86930126 0x132a2aec2210da1)) (q (w 0x1bc0fb84d507ae 0x14c2ad86470ace 0x62c0a683eb08ce 0xfd40ae80ab0aba) (w 0x1bb421583c9036e 0x1a4c04980850cba 0x18c430082af07e2 0x16d432086330c22)))) (q (q (q (w 0xf1c37a863d0c7e 0x18ec32585dd06da 0x25414782e909ea 0xa8c3f3829b011e) (w 0x1bc42bf8391071a 0x101c22488a706ea 0x14c443f41b78756 0x101c1e386f5036e)) (q (w 0x15b43148574836f 0x76c1e4806f016a 0xfcc3e683f906ee 0x18cc32786110bce) (w 0x6dc27a86410c72 0xeac2bf8391019e 0x11243788693010a 0x2d620388a706ea))) (q (q (w 0x1444227839909e1 0x1f941ed84ad0a4e 0x112437888ff0dda 0xa8c2f541b7914e) (w 0x1bd40db82e701c6 0x179c1b680a3078e 0x193c36c86010bba 0x18e414782990c96)) (q (w 0xeac27a87e70c76 0x1bc404a8091011e 0x6de37284070892 0x132e37a88ff0dd9) (w 0x1bd4296824b0f9d 0x1b3437680d1078e 0x107c20b836d06ee 0x16d42f382a30802)))))))) (q (q (q (q (q (q (q (w 0x1b6417382ef0bba 0xe44325863f0c9e 0x18e414782990d92 0x1f9c0db863b0c7a) (w 0x25404783ab09ea 0x1bc4372840706ea 0xfa205ac0b50892 0xc22068c3f3105a)) (q (w 0x191c2b341b784fa 0xe9414483088803 0x97c29542898746 0x1a9438f80830ab7) (w 0x15a63da852a8acf 0xcc01a854b0d41 0x21fc2b3c5670ad2 0x1b422b4c4a90956))) (q (q (w 0x15a4299852904ae 0x101c28c82490a66 0x14cc1ba805500ae 0x12a42558566880f) (w 0x101e29984070f76 0x54c2b3c299106d 0x15d61c287f88ad3 0x149a2bfc25d0e3d)) (q (w 0x179e28385dd89b2 0x1c7a2f5c0a90dfd 0x108c300c5090446 0x12ac12c85288c23) (w 0x18f601a88088c63 0x141a323c2290a11 0x194124464f8a66 0x61417747b580c6)))) (q (q (q (w 0x9543de4185830e 0x1fe61ef88a88f9f 0x72408887b700cd 0x18423c48098742) (w 0x5bc10f485f80c6 0x22260b5821690ff 0x135a04fc09f11bd 0x10042aa48a788b2)) (q (w 0x4443cd48a980de 0xa323cdc23d046a 0x18ac30543018602 0x69c11a460b899e) (w 0x109c1c2850e8c57 0x232e0f2823c916b 0x8d2473c4ad0a59 0x10c07048e9828a))) (q (q (w 0x109c1c5850e91db 0x23ce0d282348a1f 0x158e02985f10ac5 0x6aa47bc3db0825) (w 0x100403748fb837e 0x24060cf82348803 0x11b6236846f00cd 0x169230cc64b0c31)) (q (w 0x10c07445a58c7e 0x1876319861c8c7f 0x13b2319c35f06f5 0x113a488c4e50682) (w 0x193429149138606 0x245618184548c9b 0x6da426c0271099 0x940ac41b7863a))))) (q (q (q (q (w 0xa8601382a082b3 0x5ca14fc027053d 0xd40ba4173806a 0x4fe048813e82eb) (w 0x80a0adc02502b5 0xcc06642038126 0x32e01980ca819b 0x31a064c0330191)) (q (w 0xdc3de40c78066 0x11e01880468f7b 0x1120a0c0910281 0x24c10240458062) (w 0x8060498200840b 0xd62056c0230159 0x2541ab4359812a 0xd7604a835c86af))) (q (q (w 0xa72024c0310091 0xdc164429d804e 0xb1e01b82c68593 0xd6a165c0370595) (w 0x9c424435b812a 0x22e620e88b89093 0x102457c531115d 0x2341a940418032)) (q (w 0xf600c803c86a7 0x1efa01fc019007d 0xbc15847bf87be 0x58e01681628563) (w 0x2da0b0c02d02c1 0xdc3e240b78056 0x1f3e01b87ce8f8b 0x2082287c2270a1d)))) (q (q (q (w 0xd9c477491788fa 0x24361b3890c91df 0x22a0c5410001 0x151400045438a86) (w 0x15162b080528003 0x14a2afc55f00a5 0x15b403740538aca 0x1be2b7806e8ac3)) (q (w 0x43a2b2c58b021d 0x1624087456d8b1a 0x15be2df8278821f 0x15b213cc5bd04f1) (w 0x17ec2b7456d8bf6 0x16062dd85808adf 0x43a2c4c64b0bd9 0x192c13c410f8c96))) (q (q (w 0x162e324859e84f3 0x15622c6c6490ba9 0x18dc2b945598c6e 0x150631b85408ae7) (w 0x15822a2c6290a89 0x17c42a145618c52 0x1be2f8806e8a87 0x14a000c5b10001)) (q (w 0xcc00a40538b62 0x1ee03d80148067 0x52018c0310029 0xdc00a4035806a) (w 0x1de03b8014806f 0x5203cc0790029 0x1ac400a459f8d2a 0x16ee35280148b63)))))) (q (q (q (q (q (w 0x522dec69d0029 0x1a6400a45bf8d6a 0x17b635480148bab 0x522f8c6b90029) (w 0x1b0400a45fb8d8a 0x18de35080148c53 0x52324c6ad0029 0x2404140158d7a)) (q (w 0x2e00580828013 0x20a006c00d0105 0xa402040838cb6 0xf6014803c8083) (w 0x10201fc029007d 0x21c01e4041810e 0xfe043803e807b 0x112023c021008d))) (q (q (w 0x8402440458042 0xc601080308093 0x20a2cfc6610b3d 0x19f42d840838cc2) (w 0x16ee33885ba8b63 0x16fa2dec6690b79 0x19942ea45bf8d02 0x17b633a85ec8bab)) (q (w 0x17ea2f8c6850be1 0x1a3431445fb8d22 0x18de33686368c53 0x52324c6790c91) (w 0x112443a40158d12 0x196e0a883ea8c97 0x198622781bf08ad 0x104a33ec41b0a19)))) (q (q (q (w 0x3fa342c037006a 0x23c024469580c6 0x136c26f844e8093 0x1a7623e84368d33) (w 0x1a8601b803306fd 0x1a960d3846d08a1 0x52a354c16d0825 0x1e5a356c1e903da)) (q (w 0x1e6a358c34f069a 0xef43b146b5834e 0x1d3a35ec7590d73 0x1af635e83c1078e) (w 0xecc360c29b06d5 0x1e6e22c85148d8b 0x142243ac4630cb5 0x13dc3b04919844a))) (q (q (w 0x2400585b09237 0x142a370c6e1001a 0x1cca48ec2250716 0x106c283491f877a) (w 0x248e1a882d29243 0xb1a492c2250a15 0xeb41b64927868e 0x45c1dd49298152)) (q (w 0x1db41a887469257 0x24be0fe84d4925b 0x1df2498c0c10431 0x3041be493382be) (w 0x1b8c3598796926b 0x11a40298624926f 0x1dec18b879480a7 0xeb445d462587da))))) (q (q (q (q (w 0x24ee2e6857c9273 0x1e5249ec5810c29 0x102a49fc3b50766 0xebc36049418936) (w 0x1b063c28516875f 0x146428a88090745 0x250e0a983ee9013 0x54c46e84970c49)) (q (w 0x251623084388c4b 0x251e232834f099d 0xd24a4c03b05a9 0x9a24a5c00d0012) (w 0x674228494d826a 0x7d4358494f87c6 0xbba0fac4d1099e 0x2a44844951870a))) (q (q (w 0x24861c2892092a7 0x1504148c29106d5 0x15ac3bd8867127e 0x13e431d87db0802) (w 0x74c0ed817a92ab 0x21c045818092af 0x256e14c836e92b3 0x25760b782c51295)) (q (w 0x3041c382bd06fd 0x25861c4892492bf 0x21724b1c0ab0f19 0xa4429f4965927e) (w 0x24fc42b80a710ce 0xb42053c4010ef6 0xa5429f48578532 0x259e3bd893f06d6)))) (q (q (q (w 0xd7c4b4c3891269 0x25b606080e492d7 0x1afa4b7c48d0ed1 0x2c314497189f2) (w 0x25d600585bc92e7 0x25de09283c50ef5 0x1a9a4bcc35f12bd 0xbc491c0291246)) (q (w 0x5f60a9817c92f7 0x13c24bec029005a 0x2ac1b6497f86ce 0x1e024c1c3b51303) (w 0xe2c33e4781870a 0x261620d880c8cfb 0x133a358c08d0d61 0x157a4c3c34f062e))) (q (q (w 0x1e544bb49898ab2 0x262e09e826c92ef 0x250e14d84651285 0xdda4c6c47f0a45) (w 0x25624c7c02f0056 0x122c291495982a6 0x23404584d49323 0x23ae0a988ea9327)) (q (w 0xec42b49958a9a 0x26660e48248932f 0x23404382d50dad 0x267624d840c9337) (w 0x267e005800d0065 0x26860b58223031d 0xcec4d1c1250ef5 0xf741ef85f0934b))))))) (q (q (q (q (q (q (w 0x26a609480c6934f 0x26924d5c4b70a59 0x25024d6c02f0f2a 0x95c11a494187b6) (w 0x26c62a683ea935f 0x22f44d9c7ff0c59 0x26de23f83e9136b 0x13da4dcc1d5032d)) (q (w 0x8f24ddc4cf0fa2 0x1df24dec237037a 0xb4a157c2ad055e 0x23f41fc482b9056) (w 0x5541f548fd86ee 0x27061e38690937f 0x1e324e1c3c70cf1 0x271e14d89c5852a))) (q (q (w 0x14324e4c1550156 0x844b649cb884e 0x89c285496d8046 0x80a4e7c389139b) (w 0x940c7819303be 0x9a20efc05d0042 0x4c407047f78fee 0x2746125852a8263)) (q (w 0x96c29549d384d2 0x275e0a9889e93ab 0x18a24ecc2bd0d01 0x12a429349db89ea) (w 0x4e609c83d88953 0x1dea4eec1a508a1 0x9a24efc7950246 0x278e09d89e18486)))) (q (q (q (w 0x2796086810906d9 0x9a4083810506d9 0xc4c1b5410593ca 0xd0c04141078622) (w 0x27a613a82f293cf 0x230627c88c106ed 0xa5e14b8313059d 0xc4e2aa80a9007d)) (q (w 0xfa24f5c4910801 0x2a406b49ed8f36 0x27c629f89a493df 0x1e324f9c41d0a19) (w 0x96411e414f829e 0x7bc13249f5834a 0x7960f2845093ef 0xfca4fcc8150b7d))) (q (q (w 0x262401e49fb8676 0x27f60d2823c9313 0x1fde121813b0fed 0x13524ffc2590469) (w 0x280e0fe8a0186a2 0x28162a0829506d5 0xf64266c4cd04dd 0x7640e78266940f)) (q (w 0x282e2c781609413 0x87c506c0c10459 0x87a507c66d042e 0x92c4514a1182e6) (w 0x28560f581729427 0x285e12e825f0105 0x14aa50cc2570a59 0x80a50dc52d09b6))))) (q (q (q (q (w 0x12cc29641e183c2 0x22240f0818a943b 0xddc33c4a1f82d6 0x104c05882a3058a) (w 0x9aa510c66d0436 0x8412582150262 0x2682098c66d0046 0x8401289a1883a)) (q (w 0xed44334a238cda 0xc0c24f844e944b 0x19e415588fc944f 0x85c05880c102ba) (w 0x25b2514c66d0432 0x8624b6c66d0712 0x16c06c813f024e 0x14c429540d98cda))) (q (q (w 0x34c49e88149457 0x106c15180b10b7e 0xe1417782e706fa 0xd442d885ed06be) (w 0xc1ec83c10696 0x9c0108007000a 0xa8c1fe89f8945b 0x14001850d06f6)) (q (w 0x25242de49f9800e 0x13fc33a81df0532 0x17343d589f9070a 0x144b685d5002a) (w 0x279a4fcc0070006 0x8641c180fb04a6 0x15f406980b10b76 0xf4c1d183a113f2)))) (q (q (q (w 0x175409e80a90a6a 0xd7c27883ab12da 0x1400383ad0b62 0x54516866d0006) (w 0x175409e80a90a6a 0x1c001800512da 0x1a04511866893cf 0x574136881303fa)) (q (w 0x2c410c821b0496 0x15ec307855101a6 0x4f44f385f70bfa 0x19b44b685d50152) (w 0x140018535002a 0x7dc35845fd800e 0x270a4fcc24113cf 0x25b44e145fd8bfa))) (q (q (w 0x24241d589ec92db 0x19241c286750532 0x15e43ff87db078e 0x1400180b101a6) (w 0x270e09e80a9000e 0x16d448487f11145 0x2a42bc857b0fb6 0x146411f88a28fe3)) (q (w 0x201c30a83ab0aa2 0x16fc00a83511026 0x211c3348a230846 0x4f405482990fe2) (w 0x1fc60018007000a 0x17b4213841b1429 0x86c125815d0fe2 0x25b42ea89c30432)))))) (q (q (q (q (q (w 0x19b42fe850b0a12 0x17f60028003000e 0x19b43f8c2570ce1 0x17f44b6c6910f32) (w 0x840128a1e8bfb 0x1a424e1c66d00ba 0x62c0ae88130fe2 0x174010802503c2)) (q (w 0x16fc32087ab0cda 0xc00284c51386 0x14b434847f1800e 0x5741fa881308f6) (w 0x270c2df87f1042e 0x13f432087ab0cda 0x1400185fd0c52 0x28823f8c4c5000e))) (q (q (w 0x9541298083095e 0x16ec0ae83db042e 0x7f4475817b0be2 0x1fc42de842b02a6) (w 0x18ec3ff866d098a 0x18e441786410b32 0xc2fe862909fa 0x6023f8c007000a)) (q (w 0x5c1898963036a 0xa6c0a9865f0cb2 0x90c2af4963852a 0x15044b1820f0482) (w 0xfb414d82950a72 0x5c0a9886511ba 0xb424e1c65f0cb2 0x155c29c803d054a)))) (q (q (q (w 0x196400b879510ce 0x155401e49ed8cbe 0xc6414882d50a72 0x2a405589ed062a) (w 0xfa43e381b9104a 0x106433a85bf0532 0x1a244e18669084a 0x1ffc32c80170fe2)) (q (w 0x166431d85a30fb6 0x18a427e86410b9a 0x1c00280030bfa 0x30443585d48523) (w 0x1c00280030162 0x2c441943158cda 0x1fc633683770f0e 0x1a4425582530a59))) (q (q (w 0x38405e83c70106 0xbac1aa839101b2 0x9c011802105d2 0x20a011c3750cda) (w 0x86c0b882bb04aa 0x1fc405886810432 0x19b401182a306ee 0x13e431c882f0522)) (q (w 0x1400185fd0c52 0xaac3f84023800e 0x19a40c7816b0b7e 0x20bc011867510ca) (w 0x13e431d86390ffe 0x17f4314866d0042 0xc00380250522 0x4c45144023800a))))) (q (q (q (q (w 0x2094054820d0cca 0x64c2df81f30f8e 0x2194334818f02d6 0x18ec32287ff0aa2) (w 0x84012829909fa 0xc2fe86290cda 0x961488007000a 0x19b412a82530105)) (q (w 0x190c3fd83148107 0x18a433684fd0432 0x1c00280030bfa 0xd5415c82e881b3) (w 0x942f680d90106 0x1400180230c92 0xa440138021000e 0x36650b866c8047))) (q (q (w 0x19c2011c0230ce1 0x2c415d82190106 0xa8c40a83770d02 0x1eac31c882f0cda) (w 0x8c00a84fd0c82 0x1400185fd0c52 0x20d43404083800e 0x116c23d84850be2)) (q (w 0xba41a584d7125e 0x8400380050006 0x1922098c1fd004e 0xa8c041881513b2) (w 0x190447c87ab0262 0x540ef85bd09fa 0x17f431482910046 0x20e00380050006)))) (q (q (q (w 0x16fc10b815d0f0d 0xa8c15c82bd01b2 0x19b400380050006 0x11ec439898a8263) (w 0xd2c1c3892f0baa 0x8409882e905d6 0xc00a81fd004e 0x6a2098c007000a)) (q (w 0xcfc296845304ae 0x19b402e80050102 0x116c23d85f106b2 0xd2c26b892f08b2) (w 0x9c010805f05d2 0x14001801503fa 0xaec06c405d800e 0x1fc405886810432))) (q (q (w 0x19e402e82a306ee 0x19b404186910262 0x19142a88639105e 0x16f427e864111f2) (w 0x18a4148802303be 0x1c00280030bfa 0x8c01286748047 0x196400b85388047)) (q (w 0x1762468522804b 0x17e0b981ed03c9 0x2842041c0c5043d 0x19b4002807d018a) (w 0x283c465817281b3 0x219a098c3f1000a 0xc5c0efc295004a 0x83a0f2c65f002e))))))))) (q (q (q (q (q (q (q (q (w 0x8942ea80a91046 0x8c33681530262 0x1c00280030b7a 0x89449485d48263) (w 0x178c31d84fd0d1a 0x19b409885a90b46 0x1c00285b10046 0x16c1f880d90202)) (q (w 0xf04348405b8006 0x19b402d825701b3 0xc00380050b62 0x90c0f2405b8ce2) (w 0x23741f6820f0376 0x4c60a987ff0b46 0x4c414a802512c5 0x16640f2c3ed10ca))) (q (q (w 0x275c31d86410ffe 0xc2de815309ea 0xdf2106c007000a 0xc5442385ed070a) (w 0x4f405481310af2 0x83434682250baa 0x1400185bd0046 0x16c1af866d000e)) (q (w 0x836155899680b7 0xfa4187843505ed 0x1dec14a856f0b1a 0xfcc059815f1266) (w 0x196400b83770f0e 0x18ec3ff86430cbe 0x1eac31c882f0f9a 0xc2de84f50c82)))) (q (q (q (w 0x16c33c8007000a 0x54c0f2863a8167 0x89431484f513ae 0xc2de80230cda) (w 0x4c20f2c007000a 0x1a3411285d50152 0x16542cc864109fa 0x19b400380050006)) (q (w 0xf1c4b641318046 0x149a148c05b0cf2 0xbac21584e109ba 0x1a4405982a305ce) (w 0x9c01083c7077a 0x8342f6839107e2 0x18ec3ff81e50baa 0x13d432085cd0262))) (q (q (w 0x16c33c82910c52 0x1c00180050b7a 0x9e16483828043 0x16e1208155041d) (w 0x219c020813701ad 0xa6414a80250aaa 0x197c00b836f0536 0x2a402d80b38152)) (q (w 0x190c3ed85a30ff6 0x18a42ea84f50c76 0x840bb82230442 0x19b400380050006) (w 0x1f6c05940218046 0x8c11189da8167 0x1c00280030cda 0x190c3fd80b28263))))) (q (q (q (q (w 0x2ce33481310c76 0xdb209bc29b03bd 0x197c00b8025144a 0x96054829b052a) (w 0x77e14c87e110c9 0x96054802506dd 0x83c121813707d9 0x17842f287a50b56)) (q (w 0x5c0598153004a 0x21ea00bc0a90cbe 0x18ec09885bd03f2 0x90402d85a30b66) (w 0x1c0028003002e 0x238c13340178152 0x17c2012c1fd117a 0x8434088eb11ce))) (q (q (w 0x18ec2dd82570ffe 0x16f4112862909fa 0x8c00b86650442 0xc00380050cda) (w 0x1a2429887ea8167 0x8434082570166 0x1c002866d0b76 0x16c406c80b38006)) (q (w 0x3660018007000a 0x25e433c80b31381 0x18ec3ff88650bda 0x18a411085bd09fa) (w 0xc0028023044a 0x19b400b8665000e 0xe06c80210d02 0x16ea002c0a903bd)))) (q (q (q (w 0xd401986370a96 0x6ec2af40078006 0x83c4f283eb0a82 0x5e1b78153052a) (w 0x860af895707e9 0x1dec0bd81b50f29 0x196c3c640239266 0x36619d83768167)) (q (w 0x53c05980210045 0xab417b856e8047 0xa543c540b38f9a 0xccc4d141318536) (w 0x53e0e18202826f 0xdb20efc7d31109 0x4c410741e59392 0x7e634980850cba))) (q (q (w 0x146c22c813107d5 0x168c1b781f9047e 0x21432e87ff0fb6 0x1020fcc3b50d26) (w 0x16c06b89650aae 0x1974106c0a9027a 0xc3ce4291810a 0xc3e001878485ef)) (q (w 0x1e7a033c00300cd 0xc3fe43158006 0x10d6001846c86ab 0xda236c0030d09) (w 0xc35040378006 0xd6001803489bb 0xca03dc00300f5 0xc03b40338006)))))) (q (q (q (q (q (w 0x1e6001807880ef 0x1a92270c0030d69 0xc4a5456f8006 0x17f6001895c8bab) (w 0x1b0232cc0031011 0xc4cf465f8006 0x147411f826e8007 0x19a60fd87968ccb)) (q (w 0x1bb4134826f03a2 0x197428e88a1047e 0x9a2336c693010a 0x19142a88671915a) (w 0x19d605a813d09fa 0xfd4307862f1129 0x92233cc45908f6 0x1a0602b805504ae))) (q (q (w 0x108c37686790f41 0x107437284270db2 0x4b4064467982ba 0xfba342c2170436) (w 0x18da1f7c01f003a 0x1b440058009001a 0x1a262a683ec8c6f 0x146428a824706a9)) (q (w 0x13dc3e884d08d1b 0x7444c8469183fa 0x1a860d3845483a3 0x1a9610d8a150431) (w 0x142235ac45b086d 0x1e1621186c18446 0x3323c5c3a10dc1 0x25e07480e7012e)))) (q (q (q (w 0x1b723cec09d0199 0x1b423cfc40704fe 0x11e422185290d02 0x145402b84c500b2) (w 0x14523e8c4490a32 0x1f4437685dd8bba 0x1b723e8c5070892 0x34415182ab06f6)) (q (w 0x13bc28a84e908b2 0x141c21086d90892 0x1f4437a88050dca 0x141c21086d90532) (w 0x133c4d983e889d3 0x20523f0c3510532 0x1b3415188dd105a 0x1f8436c842705ce))) (q (q (w 0xf8404a808f053e 0x16423c83db0dca 0x1f4437a890300ae 0x1bb4224851508b2) (w 0xe9a274c50709d2 0x13bc42c47d181fa 0xf8c04d859e8fd7 0xa1c37083090746)) (q (w 0xdec1be83c10fd6 0x1d402c83c70dba 0x1fc6277807300e2 0x1b323fec281053d) (w 0x14bc37a480591ba 0x13a422487f11013 0x181c2f1887889d3 0x11e443648238532))))) (q (q (q (q (w 0xaac37283db1116 0xe2436e8351059e 0x15c14c88230d92 0x13a430385cf098a) (w 0x1462411c0590892 0x231427f81310fda 0xdbc40c83db07c2 0x1b2442e80a9076a)) (q (w 0x1b641c2838b0dba 0x18242f185ab1046 0x1a4c042865d0c0e 0x23723f6c4e90892) (w 0x109c27f86cd0f36 0x208e2748449118a 0x1452412c45910b5 0x1b644128449112e))) (q (q (w 0x1b743f683e11046 0x140c27f81929047 0x11640a986cd0a2a 0x5641fb83e907da) (w 0x23d41ed83e31046 0x24c04780570fda 0xba20c9c4e90892 0x1bd21fbc8c5050e)) (q (w 0x10543e583090fd6 0x1d402c83db07ba 0x1fb60c986ed0892 0x1d429a84071139) (w 0x1bb404a809300e6 0x13b2411c7ed0326 0x25404984430a6a 0x139a221c1930dda)))) (q (q (q (w 0x208c221882d88d6 0x64c37680950126 0x254049882c8887 0x208c24e888a9047) (w 0x13a422186dd04fe 0x1452221c1930dda 0x13a427f844909b2 0x154c0c986ed0886)) (q (w 0x13a427f80950126 0x110e0c986ed0886 0x123421b82f10fd5 0x112422c84070dea) (w 0x1fb437281930dda 0x17fc30b864b0dd2 0xaa413f87c70dba 0x64c37684e90886))) (q (q (w 0xe1421083f68887 0x1643fe84430db2 0x1bb42748095011e 0x1e2a0c9c7ed0326) (w 0x1ffc46143f7877a 0x1e32221c4f50c76 0x136634980850cba 0x13bc1c380bb004d)) (q (w 0x154e07e823a89d3 0x185e27a87ad07d9 0x1e2e10f81830431 0x132428e823f04cd) (w 0x4c41f447ad88b2 0x92c08287ad07d6 0x10940c186ed0432 0x51c1fa817302ea))))))) (q (q (q (q (q (q (w 0x214039865d02ba 0x1ffc1f880b50d26 0x19142a8863b0fb6 0x1bc427a86410f56) (w 0x41409847ad8326 0x92c34980850cba 0x1fb410f86d08fdb 0x1f6c3ff83e907d6)) (q (w 0x13d432285510c76 0x2ca3f6c1930de2 0x219c2a085d3075a 0xdbc18c80ab0abe) (w 0xf9c0dc843306d6 0x1a4c042865d0552 0x1eac31d87db0c86 0x64c37884f50c82))) (q (q (w 0x174e0da82668167 0x150410f855f0496 0xa6c14a86d10156 0x19740598617041e) (w 0x18ec2d18693010a 0x1bc427a86450aa2 0x116428e823f0326 0x1b743d687ed016a)) (q (w 0x1eb614382ca8167 0x1bb429688130de9 0x5d423d8425042a 0x5740a383f502e6) (w 0x222a0b9c3f100e6 0xaa41f541758a62 0x5d428a845908d6 0x13d431d87ff016a)))) (q (q (q (w 0xe8a0bac1930de2 0xf842cf86e10136 0x1bb43f283e3077a 0xba417380b302ea) (w 0x254047807300e2 0x1643fe80b509de 0x1b7427a863b0ffe 0xfc43d681930de2)) (q (w 0x76c4ef40b380ea 0xfe41bb82970216 0x6e41b5836f07e6 0x1f1c42d82990556) (w 0x20bc3e680b30db2 0x1ffc3ed85cd0f56 0x13d431d86410c72 0x1a4c042865d0dba))) (q (q (w 0x1e52059c1930de2 0x131c233893f0272 0x228a09cc0850cba 0x1bb445086f50a42) (w 0x8fc1c386c90272 0x4e605a84590a3a 0x1bb412584c904cd 0x1fc437a88a10a5a)) (q (w 0x1a4c042877b0272 0x2d422c851d047e 0x9aa0bac33d08f6 0x8fc45086ed0992) (w 0x9ae05a84590a3a 0x46c13583cd0de9 0x5d60ed8175024a 0x147411f81251299))))) (q (q (q (q (w 0x42e2426b816a 0x61f9833b0562 0xdd4349865d02ea 0x17e432087ab0166) (w 0x13d432285510c86 0x185c14a829b059a 0x13260c986f1113e 0xac41bd81390b81)) (q (w 0xfe41fa82a30676 0x227c14d82950992 0x2cc1ba84ef0c2e 0x190c2fc86410f56) (w 0x1bc427a86450aa2 0xf42264c2cd0326 0x1dec24b836b075a 0xdec09c85ef04d6))) (q (q (w 0x2140ba83f90546 0x2cc1ba84ef0d26 0x19043d5863b0fb6 0x19142a886430bf2) (w 0x11640c986f109ea 0x4e619e84c907ce 0x1f6c09c831906d5 0x64c37884f50c76)) (q (w 0xaa209cc4c907ce 0xa8c1c1837b0f1e 0x2cc277813907e6 0x1bc427a86410f56) (w 0x209cc4c90326 0x2cc1ba86930cba 0x1b8422383a08003 0x76c2b583c304d6)))) (q (q (q (w 0x15042e082b107f2 0x197403a82a90a7e 0x1a4c042807300e2 0x2cc1ba80b509de) (w 0x419e86450aa2 0x5d632087ab059a 0x10ac0c582110da1 0x5cc293852d0a62)) (q (w 0xbbc3f8837d0dea 0x13bc04a8093011e 0xfc402c87fd016a 0x5d423d80b30326) (w 0x4e41f482950002 0x1ffc16684c9029a 0x13d432087ab0c76 0x167a000c1930de2))) (q (q (w 0xe4c1f183e109d2 0xfc40c980750552 0xa1c16441398166 0x5cc09c837a82e7) (w 0x1ffc00086d90f8e 0x13bc03a84f50c76 0x2cc0c986f107e2 0x2ce22d889e8003)) (q (w 0xaa437481930de2 0x132c00086e507b6 0xf7418480b50fd6 0x1d400086e507b6) (w 0x22fc36c413980b2 0x1bb436e837b057a 0x1bd437088ff077a 0x1cc03887f10742)))))) (q (q (q (q (q (w 0x2d40c986f109de 0xf6c1ee83090dd2 0x16403a80010dca 0x2a432b40018272) (w 0x5d60fe826e8273 0x35a0c9c8e104cd 0xc141d042678082 0xccc19e84ce84d7)) (q (w 0x93424b85228633 0x13261b387a6888f 0x25404984a311a9 0x13a622c844e8997) (w 0x19742f7c1f70cd1 0x1dea32bc693010a 0x4278466983b6 0x1e9e1e386dc8f1f))) (q (q (w 0x14523d6c1770521 0xa0c16447eb88d6 0x167c07e81a88fdb 0x3fa2cfc07300ae) (w 0x1542cf800f034e 0x22f22cfc3a300e2 0x219a326c47f0c9a 0xf0437047f188ce)) (q (w 0x1cc038807506be 0x52a370c7a70f1e 0x155c01f47a782b6 0x43608687949047) (w 0x20b6176827b053d 0x2102419c7ff07d1 0x14bc28348358946 0x211e14782ee9083)))) (q (q (q (w 0xa8c15e83770db9 0x1f9446d81de90b3 0x21ce20984ad0dd2 0x1344445c9950c5d) (w 0x11ec25686e908b6 0x106c366840d03fa 0x1bd441a86ed1172 0x21ca44ac0010dc2)) (q (w 0x20d43768095011e 0x20d600086e10dea 0x21640588871043d 0x18e43ff882f106a) (w 0x225437884f90c76 0x57436886e10dea 0x3241af878e906b 0x8fc11b89050202))) (q (q (w 0x1c402a82690daa 0x1bd4438813d019e 0x49412840558dc2 0x7640b185910b5a) (w 0x1544438821f00aa 0x5741f884fd0c8a 0x58202ac6e10dea 0x14c428c41018a7a)) (q (w 0x9b411f81fd0dda 0x2c410f824b04d2 0x19143fd855101aa 0x2d409e84fd0c86) (w 0xec37086f502ba 0x15641a86d900aa 0x1bc437087a10de9 0x1534434416380aa))))) (q (q (q (q (w 0x7f426a853d8c5e 0x12b437686e906a2 0x1b340b1847b0946 0x1bd402a86f11172) (w 0x15641a86d90dc2 0xd4422d853d099d 0x189c086826882c7 0xc6429684990496)) (q (w 0x197409e81fb07b2 0x1bd421983f1010a 0x154368410d89ae 0x10ce29984ca80ab) (w 0x13ec320859902f9 0x1064366803b00aa 0x128c04a809309d6 0x1b8437a84330de2))) (q (q (w 0x106637086f50a62 0x19d414b810d08f1 0x1640b584130546 0x15442e6800100ae) (w 0x236436683d90c8a 0x14b412584d703ee 0x190447c84cf08f6 0x190c2fc86e10dea)) (q (w 0x1bb41a8813d09fa 0x19c2086c6d10832 0x1ba4256852d0496 0x1544086845908b6) (w 0x2d409e84fd0c8a 0x1b8437a84190dda 0x14544858478821b 0x1bd402b80590a5e)))) (q (q (q (w 0x1bc420c80b50dc2 0x105c2734057821a 0xfac37684590946 0x1bd404a809311d6) (w 0x1b643e981530dc2 0x20b4177410d80ae 0x234420d86dd1032 0xa5e04a808f00b2)) (q (w 0x1ffc1f487e5108d 0x1bb427c845b0c76 0x434366841f0f96 0x23c37482970de2) (w 0x1b6437086f5012a 0xbba086c0a900ae 0x203415b8391053e 0x25404780590816))) (q (q (w 0xed426c42978002 0x5ec14a81b306da 0x16644a183ed041e 0x19043ff87db0b46) (w 0x1bb40a984f90c76 0xa5c20f84170d9a 0x1b6402a80cf09e6 0x43425680a900ae)) (q (w 0x1bc202ac6e10dea 0x43425680550f42 0xfda02ac6e10dea 0x1b7416582850506) (w 0x15e039807100ea 0x1b643f684e910b5 0x99a039c00100ea 0x259405385570266)))))))) (q (q (q (q (q (q (q (w 0x197446e83eb02aa 0x1fec3ed8693010a 0x13d431d80a90c86 0xc1c1af859e814f) (w 0x29c22c8451089e 0x15c03982cd056a 0x76c243847d0dd2 0x16415183f907e6)) (q (w 0x1eac05a800100ea 0x15437284f50c82 0xba43d6842a80af 0x116c374844f109a) (w 0x404a808f08b2 0x168c3ed84f3098a 0x13d432187fb0c76 0xa4202cc2cd00aa))) (q (q (w 0x1f6c166805911ba 0x168c02b86430ff6 0x1b6202bc4f50c76 0x1f6c054805712b6) (w 0x83a02bc4f50c76 0x22b4054887907ce 0x18ec2d187db016a 0x73c053405989ea)) (q (w 0x216c26784d1069a 0x19043d583f511f2 0x1ce02a86e509ea 0x11ec039845900b1) (w 0x19e40c5405780ae 0x2264049808f0a12 0x23741f586cd029a 0x145422c86e10dea)))) (q (q (q (w 0x2d402b86f10a5e 0x218202bc6e10dea 0x1e7c22c864f0842 0x1b8437a88af0c96) (w 0x1ce22c88a080b3 0x1bb437086f510b6 0x1cc37a407580ae 0x221c40f40738dc2)) (q (w 0x1b341fc865b02f2 0xbbc17384250546 0xfa4154828f052a 0x1d436c807307d6) (w 0x1ba44468095011e 0x1fec32087ab115e 0x16437884fb0c86 0x1b8437a80550dca))) (q (q (w 0x15605a80570dda 0x1b8437a852f10c5 0x15e02a87a50c82 0x2d428c823f13a5) (w 0x1543048551027a 0x15602b86e10dea 0x1ffc05a88250a29 0x201202bc4f50c76)) (q (w 0xa3c15482ef084a 0x145422c83e907d6 0x18ec3ff80570db2 0x2d404a808f09ea) (w 0x16637086f5115e 0x195a02bc0570de1 0x1e6c4a384d10fee 0x149c295847b0496))))) (q (q (q (q (w 0x1bd402c86ed016a 0x20bc06c83c90dc2 0x1b74320863911f2 0x3a4058838709fa) (w 0x1b24048808f11da 0x7e41b6405980aa 0x85a039c7db0146 0x1cc3f1407582ca)) (q (w 0xfa202cc0b500b2 0x1f6c1b5407386d2 0x1b242ae80588127 0x11644eb405980aa) (w 0x16436680b50a2a 0x15e37880570db2 0x114202cc35f0705 0x22a401e4095834e))) (q (q (w 0x43640182e6814f 0x12b43728021055d 0x1b741bb83c90a5a 0x57410f80b10182) (w 0x7f4475817b0dd2 0x88412b86cd02a6 0x1a4c042865d0da2 0x14c437680550d92)) (q (w 0x1eac2cc863b0ffe 0x13d431c882f0c82 0x1bc437086f500ae 0x26427841338daa) (w 0x229c33641798002 0xed41ea83d303ee 0x16c1b689670766 0x2d434980850cba)))) (q (q (q (w 0x168c3ed85310dda 0x154432088f90c76 0x2c41e480d90c8a 0x15c27a8639105e) (w 0x1b7437886e10dea 0x23c0bc80e10182 0x1b2436880910266 0x7941f5417b80aa)) (q (w 0x21432e80730126 0x18ec3ed87ff0d26 0x2812039c6f109ea 0x119c336855f07aa) (w 0x2ac039845908ca 0x197406c83c902f6 0x1bb405a8693010a 0x154431d87db0a62))) (q (q (w 0x1b4406086dd0c8a 0x18e441780e10162 0x1b8437a805709ea 0x24404781790de2) (w 0x15e02a86c90266 0x145402b86e11011 0x1ce02b844908b2 0x2740668681042d)) (q (w 0x142407083890cf2 0x23c03882270a16 0x146402a86c90122 0x112428a800109e2) (w 0x21637086f500ae 0x26c42da862f0049 0x1cc04286cd02a6 0x1bd42248519047e)))))) (q (q (q (q (q (w 0x26437680570dc2 0x179a012c00109e2 0x22bc2248515015e 0x15c37086f5004a) (w 0x24943ce80e280e7 0x23c038807304fe 0x13c402a86c90122 0x101c36e88af0002)) (q (w 0x15c37086f5004a 0x1b8437a80570a5e 0x961e982ce8003 0x179202ac257042d) (w 0x2c2ea40578b02 0x1ce000863c80e3 0x24006800b08d9 0x23e42180858002))) (q (q (w 0x2c004800d0b7d 0xf6c4d340918002 0x27604d89a88133 0x1a82057c3430fd9) (w 0xf7c35440b587c6 0x5e601789a48267 0x24da09bc08d026d 0xb4499417b8cfe)) (q (w 0x76e01782ae8367 0x12f2098c01d0261 0x26fa0f2c4bb0102 0x116c4db41f988c6) (w 0x1c6000807084cf 0x4b43de427f83da 0xbb4191829e850b 0x7bc25f429185d6)))) (q (q (q (w 0xaa625a8528852f 0xaa2157c4b30a4d 0x5a410b42a984ba 0xcfc18d8358856f) (w 0x40048002859f 0xbbe04d80fe85cf 0xea41d0811301fd 0xda609682608637)) (q (w 0xc221f3c1530e19 0xaac06843f7863e 0xa6406844198532 0x10ce1c280ae81a3) (w 0x62600081890089 0x3b61cb811f01d9 0xe8a08fc0430721 0x4a417743918256))) (q (q (w 0xe5e25c852c85df 0xc1a224c0c3043d 0x6a2183c3430506 0x342dd449983ce) (w 0x12ee000800b0012 0xe8425ec11305dd 0x132e1af83a900b2 0xa1420644d9868a)) (q (w 0xa16000821b081e 0x139e000800d12e9 0x19c18a82fd0749 0x41238245045e) (w 0xc5417d83a089d3 0x13ae000836500ce 0xdec1c18387018d 0x4187845089f7))))) (q (q (q (q (w 0xb941c580448a7b 0x1576000841b05d2 0x167e000800d12e5 0x10422d6c2211261) (w 0x24006800b006e 0xbda2ddc00100e2 0x418742f78002 0x19e0008066861f)) (q (w 0x11a2eac0010f79 0x402240478002 0x179e00087c4808b 0xd5218ac0010629) (w 0x421a43558002 0x189e00087ce886b 0x22006c0010019 0x400540098002))) (q (q (w 0x138600084e08017 0x17f22b7c0010add 0x432c45fd8002 0x192e000865e8c7b) (w 0x1a32001c0010005 0x6ec2e940018002 0x91c12280668ba7 0x196625c85288caf)) (q (w 0x2a0dfc1bf0a2d 0x249c20741a38346 0x7f44c5465d881a 0x19b622d87528cbf) (w 0xd20d6c1bd0359 0x2402338c68502ca 0x88c0224675848a 0xbf40334679844a)))) (q (q (q (w 0x1a061d183a101ea 0x27aa342c16b0435 0xd841c1468d8926 0xf7c1ee80328d27) (w 0x63c0e082028d43 0x155402046a98322 0x17f41c146c98802 0x13bc1c146cd82e2)) (q (w 0xff62dd808507fa 0x34004800b0c91 0xb1400480368da3 0xd8c03b46d58586) (w 0x21fc20486930706 0xe0a204c0c504be 0x17ea349c0c306c6 0xff236cc009001a))) (q (q (w 0xb14313825304aa 0x20e12f808287fb 0x88412f80bd0439 0x97412f800c843b) (w 0x1b7607d80908c4f 0x1b86475845b1369 0x1a8620986a100b1 0x942372c84d05d1)) (q (w 0x4f44c446e98b5e 0xa6404946ed8276 0x1b6600586d88de3 0x123e0af848f07e9) (w 0x19a135c36504d5 0x8bc28e46f5848e 0x22143a9478f874a 0x14dc28a479d8eaa))))))) (q (q (q (q (q (w 0x1eb61ef84f08f3f 0x1ef638c89d70ee5 0x1d223e2c3c70ead 0x1d423e5c7670556) (w 0xf1c3aa47cf878e 0x110c38e47d38eea 0x110c38a47e38eee 0x25bc3b747e58ed2)) (q (w 0x201640d86171007 0xe92404c1530e2d 0xb5c1bd481981fe 0x21e4382481b85be) (w 0x39c08a80ac903f 0x22443a640e581ca 0x98a073c7590ed6 0x2a08ac07f0102))) (q (q (w 0xe92131c25f04ba 0x3c40c48258256 0xa7c426882500c6 0x79c22848198026) (w 0x21343c741e783de 0x2a40cc8190f1f 0x52a416c25904b6 0xec41348358342)) (q (w 0xb5c13d829c904f 0xb7419182a084f7 0xd941b3807885af 0x210e08882ee85bb) (w 0x213440c82dd0741 0x2434a829e908f 0xd9c03d4695801a 0x21861d0885986ca)))) (q (q (q (w 0x209443086950749 0x1a5640c8847109a 0x1a5240cc0090029 0x26c06446958f1e) (w 0x6dc13e807a8f1f 0x218e0408260908f 0x21200dc01b0cc5 0xe2404e46638982)) (q (w 0x1f42438c38306f6 0x211c1d047d186ce 0x233402e48478992 0x44c09580fe90e7) (w 0x8a2443c3a910f3 0xf8c48a489181c6 0x221a44ac19d0016 0x221e1b28011060a))) (q (q (w 0xb9a44bc0310315 0x8cc1d44899825a 0x1a564248694913b 0x1152453c3c70ea5) (w 0x22143b948ad833e 0x213e42787e70ede 0x1a52414c82900f5 0x12343b6469590aa)) (q (w 0x11fc3b248558ece 0x3fa42ac855090a 0x1c410f48858012 0x1472001c0090006) (w 0x22be424829f0f6a 0x3e4033894f00ed 0x67422a48b981e6 0x68c22848c587c6))))) (q (q (q (q (w 0x213434c48cb87c6 0x6da466c4ef0fd6 0x8843c741b7868a 0xc0b48217043e) (w 0x1e3e0ab814a82d3 0x234622781e908a9 0x4ce042813308d9 0x42e41e810b0fcd)) (q (w 0xb7241ec0a91079 0x3cc03346ad8d5a 0x112e225819d074a 0x5d638881750ea9) (w 0x6de29681b70749 0xe9246ac3c70e65 0x1f143bb48db8252 0x18d62e7863491c3))) (q (q (w 0x92471c2ef0745 0x17343ac87e70556 0x20da012c4f50c82 0x99c3a948ed82a6) (w 0x99e3e983c70e22 0x1b8247ac8db0191 0x1cec386890188fe 0x20d400549038e72)) (q (w 0x245611881b6906b 0x8f20dbc0fb036d 0x100c2964925834e 0x100e27789150296) (w 0x100c47489ab1069 0xe92201c4ef036e 0x1dc33149278462 0x1b82331c07900f6)))) (q (q (q (w 0x542de85f108f6 0x1a54473840308da 0x105c1b384ef115e 0x19414e841f02b6) (w 0xa7420b879f053e 0x540ef85f08807 0x77c3b244178c52 0x1f6c3d5881f07ea)) (q (w 0x1cb427a863b0c82 0x5740c181650c7e 0x185c39641838856 0x52c0a6818700aa) (w 0x4fc296847b0306 0x13bc34a8915036e 0x18c056829d05be 0x105c215851d053e))) (q (q (w 0xa3c1b38403115e 0x249c22a41838f3e 0x21342778183036f 0x16f20c1c8af0a3a) (w 0x202220bc6290886 0x20d40ae8617111e 0x1eac3f2834909de 0x23843f184f50c82)) (w 0x44386be 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,140753663393979),(1,927845989125308574),(2,4899282969),(3,140200752988306),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,7221379711216800929596384078774276),(13,1245189),(16,13209201878893743906852),(17,32705069070835729072779648941968998336743117733892),(18,76774685319512580696907844),(19,69521167673662057521627286),(24,106663500726409),(25,106663500767378),(26,106663836401810),(27,109414427410578),(30,145138219417609),(31,145140366901257),(32,145140367032329),(34,11275534473),(35,13423018121),(36,13423149193),(41,277331515939561721611654660100),(42,1148520721666203814),(43,2793753),(44,120410953269398),(45,20669898772),(46,1720444883825385534),(47,71335294362929935181734050),(51,13691617436),(55,14942214005766452543494),(56,113261375971486),(57,113262516822174),(58,855785096552456355),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,1148536114761744543),(66,8781690634858308944030),(71,71939646596776409353797790),(72,1035941175671111782),(73,27985150020),(74,8781713157805590405283),(75,534854781291855223646099546248),(76,127008827916394),(78,100065961246871),(79,128658296758419),(82,153933574250518),(83,193132550251319538200571092998),(86,10470203538),(87,126457461932231),(89,66528037658660),(90,1062978718233223331),(91,152837887868951),(99,819742003801809042),(100,963857191877664914),(101,963870386017198226),(102,963870386419851410),(104,495455339551465542),(108,188022327468054),(114,7969822186296669520008),(115,108208232837444331050614822),(118,12766416964685570588700),(128,2435177405305369706500),(130,186938452066333),(131,22817677389),(133,8120729629),(134,886430357797342332752749248615),(135,126033911165968225795260436),(138,139651869827258),(143,9150562459340311437449),(152,310768717132857350),(153,589329282504779927391449628818),(155,1765455588378394630),(156,7248355353),(159,10805821596),(160,10805805208),(167,131954080358574),(172,11544076450),(173,11544101029),(176,161631296618535),(177,62129789821001),(180,64685132263725575039074459),(185,1035952722691031239),(186,96722920970188399567142944),(188,1765450090820255760),(189,569483248557709473859642834972),(190,162730472685576),(193,5030631864259691778584668563611842),(194,65289669010055928265121957),(196,101716705083529),(201,911220592425490498433657045040),(209,1058459173606678686),(214,1053946229137195179),(216,175926021562405),(217,255039224581425708654999502852),(219,584378731273521082861220241595),(223,140750106239147),(232,1720444884227596335),(237,31133049908326391034806276),(239,66528037658692),(240,131954214576300),(242,1144046262788374758),(243,1062978719843868847),(250,500914421684394344904658361086213282119684),(252,23891632173),(256,97318457409704),(257,131953275027628),(258,131953275011240),(262,841892324332669875820286836740),(270,9408663729243554046105),(305,1148531167496429731),(307,76775645036644305002815556),(309,129207382008003),(316,1878041731241902147),(317,15637995717),(319,131405465313438),(322,70126220951329077441519782),(324,8634067138824441004186),(328,8560262138234951712904),(331,8855513644349823500479),(334,13423386818),(335,13691822274),(336,13691846853),(340,1153061708111470767),(343,140754603040975),(344,12027664488512367419458),(345,68312389428000567846273219),(347,855785096552505513),(355,963883583378350274),(356,1035941177416278210),(357,1035945575865442498),(359,16107839691),(363,15638077637),(366,120410684645538),(371,113261375897751),(375,102265051635863),(379,130307900022971),(384,71032730776550515221758147),(387,119860459299015),(391,15906726044),(393,213310087798793),(394,14832853164),(396,202317723697231),(397,8080619771269689360530),(425,12396716465226540220488),(426,16175177884),(427,114912791199944),(428,131955422773452),(429,131955422773448),(430,131955422757064),(436,860289795624386711),(456,990912328639176863),(459,140203236245679),(471,22817759309),(499,12483624997),(503,23891640325),(507,1053963822665654466),(510,69823399079017871704514710),(512,14351918195407746891782),(513,5030621959832609343855202651381954),(515,140204444623063),(516,77077839584549566758051999),(523,9150458851257497043012),(524,495455339551580233),(537,9187514495933093601479),(538,132507057873052),(545,12756591139996394818786106291067892713325807335013632594657348),(547,210015244574767),(548,968378385771577491),(549,591806371287867923778055200927),(566,8781690634857503539346),(583,1612347497383321641),(588,860289794953273506),(596,140754603090127),(605,113262181335198),(606,121508518387863),(612,120960977428627),(613,986406529451737274),(614,11806425173860825923616),(620,8818530073762952954042),(622,7969961829224152318098),(624,8781708649255744790691),(627,7600842277073078861864),(628,1058466321774649531),(629,120409610879132),(637,64987511342129665119862930),(647,1153058407294771353),(668,213859440836612),(669,7248314388),(670,1071985919098437788),(671,216058464092164),(672,218257487347716),(673,222655533858820),(674,14794631044877875544068),(675,15089787958356128956422),(676,27985149977),(677,1148520721598955670),(678,3449189),(679,2302073),(680,3547457),(681,986391685037899923),(684,3252489),(685,140754602614943),(686,75264155603631956639121576),(687,14610163604140780027908),(688,14794640053176776130566),(689,14942204997467551956996),(690,126940605530679197676290068),(691,6174613540),(692,6174613545),(693,14610172612439680614406),(694,129660688624812113319378964),(695,72846562340430663319314588),(696,180327490854917),(697,3252503),(698,1153058409979502793),(701,3449113),(703,140200551858351),(704,3547417),(705,3219739),(708,3416411),(709,3219755),(710,3219787),(712,3252519),(715,3449129),(716,3481897),(718,3547433),(719,9150512897751291936888),(721,3416373),(722,3449141),(725,3547445),(726,968378385771602073),(728,981891382267494490),(732,210560637960224),(733,8781695141206715383966),(734,873790697559441448),(735,1035934577795940454),(737,3252551),(741,3449161),(742,3481929),(743,3514697),(745,175929175818285),(746,131404995747998),(750,1153061708514533596),(751,3449173),(753,3514709),(755,1148549312122773662),(756,3449175),(757,119856968712213),(758,900826588974825544),(759,2292105426830165765949484571869188),(760,1053948976305422442),(764,3514721),(765,1144020968852832382),(766,69823399079013472785457310),(768,1153058409375285417),(769,28253716521),(770,508963388916424777),(773,1616854396015837264),(775,3449191),(776,1153058409979265193),(779,8120729636),(780,3416427),(782,3481963),(786,3969705527225974478769626930729194447014248452),(787,1148531167764930743),(788,1116999371088609400),(789,1058450378654703779),(792,1153061708514156719),(793,120411020517574),(794,3023177),(795,113261912899742),(798,140752254099666),(803,9445854489602069692568),(804,963876983758012502),(805,140753260478620),(806,4685981960860928032809),(807,1148554810352271576),(811,13691756731),(812,1153061707843092655),(813,195720317870121),(814,70126220951341722899071142),(815,1441214007326613529),(816,1071985919098699949),(817,628946084140266739667064602770),(818,1441281637894979616),(820,118478825850720236066701318),(822,1053959968133062742),(824,64684689514846208245563538),(826,129205368479917),(828,136901614297225),(830,1121523314298650777),(832,8670960626972128403628),(834,1040432681274646678),(836,28253388836),(838,117572721930475793989894150),(840,544997684701659177),(841,118210789040275),(842,129757070532799),(844,9482711950605160300746),(846,13355951675504417628234),(848,71939609649239018890903698),(850,8486331036854419472534),(852,72544109294885952004866184),(854,8818561601159636050084),(856,279798931323641768027426439172),(858,1630365194897940554),(860,139652607492183),(862,17047437526),(864,1153058409375260841),(866,2785357),(868,193140408490553001469529890822),(870,69823399128553068216696982),(872,963883581633183830),(874,8523364145386782736542),(876,1144027566728003710),(878,69521315229589801582944358),(880,62129789820969),(882,8560226110537645736072),(884,1819523522918465566),(886,22971214066318568870453252),(888,27985150025),(890,112162871140524),(956,8560329705973257412771),(957,14462598659850004201478),(958,23576488659885075174834180),(959,68312389428000567644946627),(960,1121523315238387913),(961,1058466873409683663),(962,1153058409979240617),(963,66527366266918),(964,2941049),(965,1049443179064270998),(966,22972025741069461821112324),(967,8338707537522083545251),(968,1062978719374139562),(969,1612350796187099174),(970,14499483139698522718212),(971,1582216129875072045039775274549252),(972,17114800318),(973,17181671533),(974,13135162773048992120900),(975,1144050660902011100),(976,17114800366),(977,15772475602),(978,3481957),(979,8338703033922389065891),(980,140203705983135),(981,3481959),(982,15503868067),(983,17114734830),(984,17114734799),(985,13355951676603929018410),(986,13758865594),(987,17181548747),(988,1441214007192395801),(989,140204444623086),(990,1117024660258422892),(991,1121523314097201315),(992,1630365194897940522),(993,1071985917487964323),(994,136353804181624),(995,23891353636),(996,3383655),(997,8855473093253559672903),(998,196819494297679),(999,126458199531622),(1000,990912328102273171),(1001,139654084608112),(1002,66527836299334),(1003,3383679),(1004,3137657),(1005,3416405),(1006,15168397507),(1007,2924885),(1008,62129789829193),(1009,1144050656069271620),(1011,8120926276),(1012,2785285),(1013,140753663516892),(1014,1035941177617612999),(1015,120960977658010),(1016,117269973957713831009583108),(1017,210015244378174),(1018,3448953),(1019,8120680477),(1020,1044962120432017571),(1021,3514649),(1022,15235383493),(1023,3416421),(1024,140204444573927),(1025,9150639029325103300719),(1026,74962034928231242749427748),(1027,414375150746861588),(1028,128654135607333),(1029,32987496521733),(1030,8781695141208057897161),(1031,140754603008207),(1032,1148521271623344282),(1033,1612358493171146790),(1034,1612358493171146822),(1035,2916357),(1036,72543150109230114912059504),(1037,1049456924771819717),(1038,986392784549527699),(1040,1612349146651091017),(1041,215509111078921),(1042,990912328102305951),(1043,13171335596735547645977),(1044,66196437188768091887591586),(1045,1616836251590639624),(1046,1148531167496462499),(1047,3383639),(1048,1121523864993988761),(1049,27985281092),(1051,6174572580),(1052,991237),(1053,1040432681274597526),(1054,8120729625),(1055,828762948092846230),(1056,140204444549336),(1057,103916332343447),(1058,9445818460806728736944),(1059,70730278001252019260055714),(1060,14832672962),(1061,70126220762173494508462216),(1062,1663173),(1063,1117024664687444036),(1064,7248511049),(1065,28790456340),(1066,1080992568865448047),(1067,180324806475784),(1068,120410684907682),(1069,23891640393),(1070,22817767449),(1071,131957302050973),(1072,990912328437940386),(1073,932350138709885086),(1074,23891353641),(1075,14315015698961427202052),(1076,195720653922377),(1077,18790686742),(1078,140204444582108),(1079,153933305790472),(1080,9187446938089251324059),(1081,1616862092395864126),(1082,195720250761257),(1083,66527836299302),(1084,995400533492850834),(1085,175925887369241),(1086,140754602647735),(1087,1040435979809480854),(1088,896368328881499156793367478314),(1089,14094524611),(1090,7600896323567142273179),(1091,8670965130570749173946),(1092,1040435979876753577),(1093,202867479502889),(1094,23891632205),(1095,1612358492768493606),(1096,534846016505812990894424621192),(1097,1657386792527667248),(1098,71335294313361752313847966),(1099,480376352324444933156156752018),(1100,113262516879511),(1101,1612358492768493638),(1102,8080619771270025142443),(1103,8121057316),(1104,140203907711196),(1105,175926021685273),(1106,70730241067229276641181850),(1107,128657222787178),(1108,9777125665127778091014),(1109,8781690634857772146851),(1110,8707921672961711890605),(1111,129755594113210),(1112,8120770596),(1113,1121496923871953046),(1114,9445854480257496055977),(1115,8080624266071344644251),(1116,589330793994154389098380648603),(1117,22817767497),(1118,1657386792662171689),(1119,66528037658697),(1120,66526292525078),(1121,23891312681),(1122,1062978718233108643),(1123,128658297348243),(1124,8120926233),(1125,8781713157804248031390),(1126,8892389117548306260165),(1127,1121523864994128056),(1128,1062978719843958959),(1129,23892697156),(1130,14362820735),(1131,8670992152169519866010),(1132,1657386792527724585),(1133,990912328102043799),(1134,23891640361),(1135,128658297208979),(1136,139654621479032),(1137,8117553796211801292951),(1138,1612350796187099206),(1139,140203505017022),(1140,855787295844130979),(1141,195720653922345),(1142,6174572585),(1143,8634062628077853696147),(1144,1585329197415997465),(1145,1058450378654703791),(1146,66499000716590270525923474),(1147,1071985919434211494),(1148,3481969),(1149,1067481766225600674),(1150,463918595072901142),(1151,17114734823),(1152,69826572541993),(1153,1080992565912993919),(1154,855787295843999891),(1155,180327490854982),(1156,186923151335444),(1157,140754603040999),(1158,8634062628077853401235),(1159,15168397527),(1160,9445818463007429746864),(1161,8781713157805590667471),(1163,13208377722364716834889),(1164,1153058409375260825),(1165,206724830806106),(1166,1153058407294886041),(1167,14362820699),(1168,1153058409308414153),(1169,1477290636524175367),(1170,1058450378587398298),(1172,22817759257),(1173,121510666272957),(1174,1080992566852010065),(1175,1657386792661942313),(1176,968378385838825625),(1178,972895731106373785),(1180,22817759305),(1181,2695449),(1182,2941209),(1183,1769965783800217604),(1184,1085496718383702214),(1185,195720653676585),(1186,1630363545428926506),(1187,202317723713613),(1188,12101424440460393652249),(1191,1071986469458256035),(1192,75264192528649149941842056),(1193,186923151335449),(1194,2454364694592251014790606676344836),(1196,19864559633),(1199,8523364151435908800665),(1200,1153058408234410137),(1202,14500672089999947202564),(1203,841822802464839701858942500868),(1204,1121514518809600153),(1205,1121516718168400025),(1208,25234964487),(1211,1764757821445945662244164150018052),(1213,180333329653767),(1214,19864559623),(1215,15168397459),(1216,22817767453),(1217,2785309),(1218,9187550532427432255689),(1219,1657386792661917765),(1222,1720444884228071486),(1223,22951944199),(1225,202317723713553),(1228,130304812990620),(1229,180333329285137),(1230,8892389116999288766630),(1232,9187518980837935972488),(1237,140203236384958),(1238,188188346729172904513915453444),(1239,1148521271623344298),(1240,28253716516),(1241,3023205),(1242,1607847196761096233),(1244,163830185680935),(1245,544997684701659216),(1246,104466155413658),(1247,23891640365),(1250,22972136421533904078422020),(1251,2545848855949759004676),(1253,1121515067961442473),(1254,1153058408301404313),(1255,1153058408234295449),(1256,17181958207),(1258,140754602647711),(1259,8121057321),(1262,8781713157805590405295),(1264,175926021455901),(1265,21475344413),(1267,279798931434322232469683748868),(1268,12175256455500821782597),(1271,153933775577096),(1272,21460868552129463877419012),(1273,1121523315305283753),(1274,1148547110146531482),(1275,1144045709810909342),(1276,279798931877066608236849840132),(1277,196819964190799),(1278,1058450378587496602),(1279,1148521271623278762),(1280,1657386792661884976),(1281,1657386792661884969),(1283,106397278551261228938264608),(1284,175925887361063),(1285,215507366379559),(1286,9150553436196930125975),(1289,175934678728729),(1292,140203705983159),(1293,140203907686590),(1294,140203504820414),(1299,8892393622247847977167),(1301,17114734782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108728,get4 s2108728 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108728 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110c31fc0fb0749 0x109426d815b082e 0x14540c188a1119a 0x213413d80650806) (w 0xa3c14f829d05ae 0x21b40c1c367115e 0x1cac475870a84f7 0x864133872e85af)) (q (w 0x4fc07480c904cf 0x236c13340e9815a 0x9ec28a850101d2 0xd9c1af8695051e) (w 0xb8416f8063109a 0x60c14e84270842 0x87c31b40e9853e 0xd4019807b00ee))) (q (q (w 0x213407480b511a2 0x22bc34a84ef06ce 0x60e07d823c81d3 0xe8c18e80f500cd) (w 0x61c0a542678742 0x18c20c3c165042e 0x914133427b8a66 0x3a607488af0a3a)) (q (w 0x1c02133c86b0e05 0x11fc3f042df90d6 0x1438142e188b6 0x23d218ec7470e2e) (w 0x9f41d04403844a 0x20da074c0e906ca 0x240c39f427d9012 0x110e4768718882f)))) (q (q (q (w 0x12fa150c3290541 0xe6c4de469580f2 0x20260de85168fcb 0x13c240fc8c30e35) (w 0xca414f83650ffa 0x28043ba40e981d2 0x3ec1d443298e9a 0x252241ac365001a)) (q (w 0x226c3b746358c6a 0xafc41a486d8ed2 0x3f40cd8199006e 0x32450c35f0752) (w 0xbfc03d48af85fe 0x3417380269187 0x23360578382804f 0x27720f3c1e711e5))) (q (q (w 0x242cf48d18942 0xace159807a8b3f 0xe8407a82fb00cd 0xa3217dc3650746) (w 0x3ec005428d856a 0x2a0f8c23d03e2 0x218215ac25504a6 0xb6c1be48c39186)) (q (w 0x183c44d42db8706 0x236e18c833b0c5e 0x1db2476c61d0ca9 0x1102479c767111e) (w 0x163413989b905e6 0x5e41f684610b16 0x189624a862491eb 0x25644eb815311e9))))) (q (q (q (q (w 0x23d60fc81d90676 0x240e037859302c1 0xcec01688f50d96 0x1ffc1ca81d9024a) (w 0x226c2cc863b0c32 0x18e43eb805d091a 0x13e432087ab111e 0x1acc371896691eb)) (q (w 0x9341e589158cfe 0x18ec3ed8523024a 0x249e27b86390fae 0x18ec3ed83cd1229) (w 0x1246248849309ee 0x24560558243041d 0x275c2318491124d 0x6ca248c8f50e2a))) (q (q (w 0x1f5c291833b024a 0x1eac1f983f50c72 0xfb414a84f70c82 0x54c27b863b0ffe) (w 0x158c08d89e08367 0x11a431086230802 0x144011411b8ba6 0x146200862108d2)) (q (w 0x1254028824f0235 0x8432285510366 0xc5c32087ab0b32 0x1ffc1f6829513ae) (w 0x1c5c0a984f70c76 0x1b9c35b86830eca 0x240a010c4c50922 0x17419d824d024a)))) (q (q (q (w 0x1eac3eb80519136 0x13dc43b86410c72 0xcdc4f4411b891a 0xcde1e689668367) (w 0x24fc234c13b07b1 0x60443d803e8923 0x5440da81bb0ab2 0x93419b856b0cb6)) (q (w 0x3a20a8c3cd0796 0x1a020dac28f11a6 0xb41fc41bb862a 0x67c03343f9805e) (w 0x57c24b83f48ab3 0x1f6c1e5833682bf 0xfe431d87ff102e 0xcde32087ab02be))) (q (q (w 0x16643ed81510ba5 0xfe440b86450aa2 0x1ffc32d86410f56 0x54616683370c76) (w 0x22c1ec83ab0cc9 0x11ac0a8808d0112 0x19142a886430bf2 0x3ec273415189ee)) (q (w 0xf8c51381e70476 0x9143c885530b7a 0x1c3423581bb033e 0x5441e3871106be) (w 0x79c36e823a82a3 0x154c2df83e3144e 0x6ec0cf82450f22 0x79e1af873708d6)))))) (q (q (q (q (q (w 0x8421781510f9e 0x8d407a85588043 0x19d437a4151846e 0x24273415182a2) (w 0x224045826c866f 0xf84182828c89cf 0x13861f184e0851b 0xc0c24f889d08a5)) (q (w 0x156612a82530b3e 0x156411d80fb13ed 0x154c314862b129e 0x15660dd8245033e) (w 0xd7c074828d0e7a 0x3a6010842f11c2 0x123c02e829513e1 0x1eac3eb881f10da))) (q (q (w 0x15e42be85770ffe 0x2c4060870710d6 0x1cb4470835f05b6 0x1bbc35f868b085e) (w 0x1da4074876f0e36 0x439e40e98042 0x11dc18a84df0042 0x22c42f6402181d2)) (q (w 0x72c2a9814d02ae 0x289c468883481d3 0x2d2146c3e1060a 0x6740e5442f85fa) (w 0x1284465415782ae 0x6761f18a270016 0x223a26fc59102c1 0x18e43d587d700a2)))) (q (q (q (w 0x55c31440518c82 0xdba0abc19f0aa6 0xa9413c45778416 0x1b6c15582d284f3) (w 0x3a2169c08d010e 0x6ec12281ff033e 0x3a6398846b051a 0xeac2dec2990fcd)) (q (w 0x23404483d88b7f 0x16fe2df80e88c43 0x1dec311c93f0b79 0x22c442d899b0372) (w 0x125c1e6865b8532 0x1ffc40b85cd067a 0x19043d583f90c76 0x196a332c4f501d2))) (q (q (w 0xfd409281d90676 0x3a4332852307e6 0x205c31c87d70b9a 0x1eac1fc863b0ffe) (w 0x79c1af84f50c82 0x1a64404845483cf 0xc542df84ef0732 0x188a19dc46b084a)) (q (w 0x764458817902aa 0x148c1f983f505a6 0x1eac2e6866501d2 0x205c31c87d70c82) (w 0x3a627a863b0ffe 0x2352169c3c70e81 0xbf40de8067048e 0x147426d869908a2))))) (q (q (q (q (w 0xcec07484ef0a2a 0x79c3e7846b084a 0x55a074c021084a 0x7fc235828d048a) (w 0xbba0abc3150e7a 0x146c08883830ab2 0xd7c1d1826b08d6 0x18a404d838283cf)) (q (w 0x79c26d88b9033a 0xe8c1d082fd015e 0x10941af815704d6 0x1f14074846b0042) (w 0xa5408540e981d2 0x100443385c50562 0xf3444681d90a8e 0x226c44783c70796))) (q (q (w 0x55e36b874700ba 0x1f5c40b83f90b7a 0x1ffc32087ab0c72 0x1bc43a241e78c76) (w 0x6bc27a863b03ce 0x55a0ffc3ab062a 0xbc421b84630fae 0xe843ff86190f56)) (q (w 0xd7c31d86410c72 0x1d1c24682d309ea 0x14a0abc6730d4e 0x6e40f383b50766) (w 0x205c37388b110b6 0x266a029c63b0ffe 0x14c02881b98532 0x19042e687ab07f2)))) (q (q (q (w 0x5dc262815709ea 0x109407481ff084a 0x20f401e40518042 0x24fc16a8557007b) (w 0x216c23186f107a6 0x18ec32087ff0b9a 0x19fc371829909ea 0x5dc02887650e8a)) (q (w 0x146010842501d2 0x14e044808b04dd 0xe4c1ce88a106f5 0xd7c2d689bd046a) (w 0x195c18a824b0e5a 0x1bc43284157876e 0x55c39e41e780ba 0x1da41d581e70f8a))) (q (q (w 0x18ca0abc76f0e96 0x92c39685ad0726 0x24fc0ea877a83ff 0x18640f3888f0882) (w 0x194c32881550c1e 0x2bc0ff805d100a 0xf341af83a105e2 0x1afc34588e10796)) (q (w 0x1dbc3b4848d0dde 0x1443a581570532 0x86010842501d2 0xe92028c1990469) (w 0x17ea074c3a1116e 0x67c146894f0aa6 0x79e3fa877682af 0x4ac07a84350339))))))) (q (q (q (q (q (q (w 0x17ec0d3862b0476 0x145a0cec4c904d6 0x67418a815709b6 0x24543c6415788d6) (w 0x1f8c0a9819d852a 0x1bc43a684250e3a 0x1ffc2d1888d03ff 0xc540d784f50c76)) (q (w 0x1b0c34786f30756 0xa3601087710eee 0x1b0c34786f303fd 0x1ffc44681f90b46) (w 0x1ddc3b884f70c76 0x1f8c14a854083ff 0x9e219dc6c30d1e 0xd7c1d0853905e2))) (q (q (w 0x10943a68299004a 0xed4433855f0676 0x1a3c379888d03fe 0x18ec3ff81f90d86) (w 0x963b8877709ee 0x843b58157051a 0x55c010873e82af 0x17ec217802482af)) (q (w 0x91427583150992 0x1dac32b8475048e 0x8439f81570042 0xd941b386708043) (w 0x1d9c08d876c804b 0x14620abc6eb0d76 0x186435a41ff8a6e 0xee40e2864a84f3)))) (q (q (q (w 0xa360108537062a 0x8429b83b90c95 0x5743c488128677 0x10c0c5873b0e6e) (w 0x10d4110871e886b 0xa3419d82450386 0x84214842b062a 0x12140da810c851b)) (q (w 0x1eac267834b021b 0x18ec32087ff11f2 0x840ff41b5890a 0xbdc39d433b851a) (w 0xa3401085370a2a 0xe1c46a44358676 0x19043ff87ab021a 0x43602184f70c76))) (q (q (w 0x11560e281c30315 0x8429b828d0a29 0x6d4171810c851b 0x10a421584f50086) (w 0x116417b87370042 0x43619d8435051a 0x145c18783b90a31 0x1452146c0210a6e)) (q (w 0xbdc171c657076e 0x43414685370e7a 0x46c453410d8042 0x26ec1c3802d011a) (w 0xa3627c81b510ee 0x145c22c88550086 0x10a408681570a6e 0xcee010842b02ee))))) (q (q (q (q (w 0xd7c1c389350e4d 0x10a419d84358f9e 0x116c39c433b8042 0x14541db828d0cae) (w 0x5dc021885502ae 0xcec2158429021a 0x259a146c0210a6e 0x46c3a98331079e)) (q (w 0xb4504808d102a 0x1f6c3d58551070e 0x19140da88771376 0x55427c863b0c82) (w 0xa3422c889f003a 0x4340ab88550086 0x8fc21581770852 0x10a421a80210676))) (q (q (w 0x24d4396401d8042 0x2382086c01d11c2 0x43600e810d06be 0x7408683870f89) (w 0x145a00ec0210852 0x154a086c3b70cae 0x152437d41b5833e 0x18ec1d58537021a)) (q (w 0x1e7c00e802109ea 0xeac464428d8042 0x46c38143318e02 0x1eac4c983f91192) (w 0x55c27a864111f2 0xcc408dc17710aa 0xcc61d5831508e6 0x1cec0ffc2f703fd)))) (q (q (q (w 0x10ac00e828d0662 0xf34358433b8042 0xfe44098155039e 0x205c1f584d1099e) (w 0x19043ff88f90f56 0xcec27a84850c76 0xa3422c830f0206 0x133c1e9811a8677)) (q (w 0x13d442a864111f2 0x11640bb833b02ae 0x84215801d051a 0xcc40ff87368237) (w 0x84146842b003a 0x163409b41578236 0xc4419981d113d2 0x26ec26886b50a46))) (q (q (w 0x55c42a876507d2 0x1ffc30c88f90fae 0x13dc31d86410c72 0x116408d86b30ece) (w 0x46e0108395051a 0x14dc28b82e30e79 0xfa20abc0210236 0x14620e8c3eb0262)) (q (w 0xc3c1dc81ff85ee 0x55c29b873d051b 0x22a20abc11b0042 0xf2c0918041039e) (w 0x21ac06b881309a2 0x15242bc860d0c5a 0x1bbc35f83ab0152 0x4c2171c13d090a)))))) (q (q (q (q (q (w 0x259409b42f7876a 0x204c29184cf03b2 0x183c32a862d03f2 0x187430c854d0bbe) (w 0xe8417886b50c36 0x1afc34588e106be 0x4de22d84850dde 0xb8a188c5b900b9)) (q (w 0x1dbc22d876902ee 0x1dbc09b876885c7 0x74383815705c6 0x10a4166811b0ee6) (w 0x1cfa00ec0210856 0x1cfa08dc515021a 0x1cba08dc11b051a 0x1c24021818b0442))) (q (q (w 0x1bcc1668177041a 0x1fec26881f30d1e 0x5743ed85a311f2 0x18ec3208643029a) (w 0x11f427c889f10ee 0x14dc08d877108b6 0x1dd43bb84290856 0x7600e876b0042)) (q (w 0x67c0da87910bf5 0xfd40e784d08043 0x46e3d588f90912 0x7409bc49d0f5d) (w 0x3f446b855282af 0x14c400e418b89de 0x9642708078839f 0xea416d88cc83e7)))) (q (q (q (w 0x14a2171c12d0256 0x9a198c4ab04ba 0x12a450d84ab05c6 0x1cc2199c35f0a4e) (w 0x34452433b8de2 0xeac19d43cf910a 0x73c27a863b0bba 0x12ac44c433b803a)) (q (w 0x149c16d84a91436 0x123c4aa443586be 0x1c3408281190f9a 0x1b4c39c87330976) (w 0x1f6c33786a30e6e 0x154432087ab0c76 0x12ac12584f50c8a 0x6bc21285271436))) (q (q (w 0x10d40ab85dd062a 0x740e787b10676 0xcce21a833282af 0x95c12d84a90c6d) (w 0x73c00e8a1b04b2 0x12a42cf415782ae 0x1cb40e7c25f04ba 0x286c0ab801d0a62)) (q (w 0xc7c1d44157803a 0x109625f852c8677 0x7d221ac3030cc1 0x1a7c367872908fa) (w 0xae431941f58e16 0xea418f83a289b7 0x136204dc09b121a 0x12cc48944d9868e))))) (q (q (q (q (w 0x146e367813089d7 0x1f9c36287f71389 0x1f6c33786a30da6 0x92c1d58315035e) (w 0x15643c184ba8ab3 0x18ec296825d04be 0x156638f801d09ea 0x13bc18a83990cc1)) (q (w 0x68c0de81a88b73 0x68e28e845109d6 0x40c35186d303a1 0x97c0d18459061e) (w 0x18ec3ff84ef04ba 0x14b438f85b909ea 0x1be20d1c01d0ab2 0x97c25d41a990ba))) (q (q (w 0x1bea275c52b037b 0x574106871f043a 0x1cdc36984bb07ea 0x1f6c23d81770cde) (w 0x112c0c3421d8b46 0x1ed43c582e70066 0x12cc28a851d0a4a 0x149428c4187896a)) (q (w 0xe94079811102d2 0x12cc0c3830f088a 0x10a4166821c81e7 0x19043d5863b02ae) (w 0x12d427a86430ff6 0x10ac00e81a30966 0xa54080401d82ae 0x190408d809310ee)))) (q (q (q (w 0x11f427c845b0c76 0x1a8c39b873b0e72 0x11f435a40938cde 0xbfc07f83a88203) (w 0x14b20c3c07f0022 0x87638f81a384ba 0x1d5217fc07f10c5 0x282a214c75108fa)) (q (w 0x7e43c9893f0236 0x1b4c39c809308b6 0x1ffc33787370e76 0x13d432087ab0c76) (w 0x111643587048127 0x1a52049c1770125 0x112e1b3836510b2 0x55c215801d0125))) (q (q (w 0x24e09e8702803b 0x1bea0abc3450611 0x7439e452590d6 0xe6423988c4803b) (w 0x15e44354399862a 0x6fa2dcc5490ab3 0x6b60b2878f035a 0x6fe1d084bd0751)) (q (w 0x149c29584d9052d 0xdec05781be897b 0x12ea26cc35f06fa 0xa643a645bd8966) (w 0xabc0f780268b7f 0x14ac25e852705c6 0xfca171c4d909fe 0x11f43b845c59056)))))))) (q (q (q (q (q (q (q (w 0x21443a4461d90aa 0x18a614c87488c47 0xb8c00e465b87d2 0x97c2de42e386be) (w 0x16f629585270552 0x1932332c3c70e5d 0x116c45e464d88b6 0x18c1db88e28ce3)) (q (w 0x209407440638612 0x1a0646a873e81d3 0x15a63a685690e39 0xeac39883e70acd) (w 0xd7c21685350c7a 0x108439d4567803a 0x159e00e86810ace 0x742b384230e75))) (q (q (w 0x243c1f180628acf 0xdec1418343006e 0xb6c1c280c3037e 0x74216868106be) (w 0x1bea16dc567098a 0x18343ed83730152 0x145c22a815d1026 0x121414c87e108b2)) (q (w 0x201a22ac0470e62 0xa641a880a9027a 0x1a663a687090d2b 0xc5434c84550e6d) (w 0x136427f863d0756 0x159c340835f12d6 0x7416d8223084e 0x30c35242db8e3e)))) (q (q (q (w 0x145442f80e888ab 0xea2074c52f0a56 0x55e008836702ae 0x38628580e1071d) (w 0x2b407085051121 0xda4093812b02ae 0xedc1dc81bd04c2 0x4dc3d880490bba)) (q (w 0x14ac0f78421080e 0x7416d87a10a5e 0x21241b2818681c3 0x55e04f8156830f) (w 0xda638886e10ea5 0x1cec38686e10e71 0x3843d085bd08f6 0x1c7c16d801d0a5e))) (q (q (w 0x53c0e2889681c3 0x192c44a80710012 0x7bc2598887061e 0x112a0a7c3150772) (w 0x21e41d484ef035a 0x53c14b8157068a 0x1e840f783b7062a 0x14bc295825f0846)) (q (w 0x11e20a7c01d0446 0xd943da81c901e6 0x145428c84ef06ce 0x14bc3d0814f0c7a) (w 0x74211842705c6 0x7616d80e10e3e 0xe24070c2270a19 0x53e1c5850c81e7))))) (q (q (q (q (w 0xea20d6c25f0da1 0x9c095812d119a 0x1422013c35f070a 0x12ac01341c5844e) (w 0xb6e293852b0952 0x14ac15784b5004d 0x1c7a013c527097a 0x14ac0f784a9037a)) (q (w 0x61a171c7a10a5e 0x1e841a280e90772 0xa5c1c7834105d2 0x246428382e3004e) (w 0x175400e85090cf2 0x14ac3d0871f04be 0x14bc38f85bd0a5e 0xcfc0c482e8804f))) (q (q (w 0xa241c788450686 0x1424283829f074a 0xd5423a83650222 0x14d428a863d0a32) (w 0x13b4488835681d3 0xd5428b81c3030f 0xa261db83b9062a 0xa7e14485750d01)) (q (w 0x7bc0f680c9043d 0x2444261815700fa 0xd5428b81c309ca 0x3a41db83b9062a) (w 0x14d400e871f1232 0xa2431e40e9804e 0x74074835f0aea 0xa7c3f540e98a6a)))) (q (q (q (w 0x9c00e853501d2 0x1ce40b1873081d3 0xe1434c885502af 0x1dac302874c83db) (w 0x1a643ba42898eb2 0x7b60f6873a853f 0x1a020abc1570e75 0x74111850d03da)) (q (w 0x9c38f83ab01d2 0x7b60748027082e 0xe2c46a82890ee9 0x7b44b582250a1a) (w 0xeac01380e9003a 0xc8423c41ed8e3e 0x147408882488513 0x4ac10c42e38512))) (q (q (w 0xb8c03082ef01fe 0x941d183a1013e 0x3a420b871f0446 0x1fb2012c02703da) (w 0xdf41c1807f070a 0xb8c03082ef01fe 0xd7c1d183a1013e 0x960f680e9004a)) (q (w 0x27e1be84330705 0xca40fe81f7014d 0x183c1e283c90c5e 0xaac48b83510b8a) (w 0x1dc43ba874d08fa 0x1d643b586c30de6 0x3a401380cf11aa 0x89400e850d0716)))))) (q (q (q (q (q (w 0x1d12053c0250e3e 0x3fe3b3876502c6 0x29c4188227082d 0x3a4013801d004a) (w 0x29e113814e804b 0x2354013c0270e7d 0x72c226890e829f 0xe8c18a85130a22)) (q (w 0x8a404e8189030a 0x21344a8867901b6 0x143428381bf059e 0x6161af838506fa) (w 0xe8c28e8843013d 0x201c22c83ab0742 0x4f405482990fc2 0x1bec398848506a2))) (q (q (w 0xe24013873b0e6e 0x53c1af818509b2 0x9600e80e9004a 0x9e29881cf1455) (w 0x3a62448a0907e9 0x25520a7c3d704d9 0xc344f441858792 0x72e27786ac8313)) (q (w 0x15ba0d9c30d0365 0x5c42fe41cf87c6 0xb8e1ef88aa83db 0x1872177c88704d5) (w 0x12d40f9432187e2 0xace42c82b283e7 0x5a00cc0190dd9 0x131419040178fd2)))) (q (q (q (w 0x6604480188643 0x1cf2007c00f08a9 0x119c4df4329804a 0x1e5449f8980867f) (w 0x193a1abc6c5067e 0x712219c4210716 0x1b020e2c5350846 0x2c2f6444b884e)) (q (w 0x58a226c009001a 0xf843ee445588fa 0x195c1aa851688eb 0x14d400083b70772) (w 0x12f6279832908f3 0x7cc1f0830508ad 0x20d20d2c4b5034a 0x109c07041f3860a))) (q (q (w 0x3f44fa40e18716 0x26e43c941a5834a 0x6cc2ed843b0f92 0x163405589830a76) (w 0x11f43bd86b10b16 0x7dc1e481b3869a 0x10ee26884cf03f6 0x14aa086c10d0a29)) (q (w 0xf2435882431426 0x1366225851a8987 0x237426c86cb03a1 0x136436b81d089b3) (w 0xfa44c7829907d6 0x177c2f489830a5e 0x112c39541d18a9a 0x1dea282c62309b3))))) (q (q (q (q (w 0x1f34247853f0792 0x1aec3438443052a 0x17fc3e487190dd6 0x110e282871911ba) (w 0x1064247c47b0f41 0x1c12282c7490833 0x1cac107891d0152 0x54c46e86090b56)) (q (w 0x8fc28284d90e32 0x1db422183ab0a32 0x6ca221c52f0ece 0x134426781fb03ee) (w 0x1c0c34b84d988fa 0x14163f4885d0d8e 0x146e23e81b3099d 0xf622b3c6c70e06))) (q (q (w 0xcfc2b3813d0986 0x1e9408d83f9102e 0x14142ed85e10f92 0x13643a344c38792) (w 0x143c33986a70dae 0x136630283c90986 0x4f4451880b12ed 0x23f2282c0530df2)) (q (w 0x159e017802b005a 0x64c0fd81f70a09 0x133a282c44b0a1e 0x14143a3847d07a6) (w 0xecc1da8519047e 0x159c29784d90756 0x199c28d871689b3 0x64c0fd81f703fa)))) (q (q (q (w 0x11f438b450580a6 0x7d228dc8d9099e 0x141412082430cd6 0x159c1e484c3123a) (w 0x130e1e9851a83eb 0x1c3c3a3847d0dc1 0x106426c84c303ea 0x112c39341f58a5e)) (q (w 0x1d1424781628833 0x5ea20cc52f0832 0xd3c12082430792 0x23640c984830902) (w 0x106438a81fd0dc2 0x18bc22181f50eca 0x7442da85f70c36 0x169410641d18a5e))) (q (q (w 0x1b220fac5df0af6 0x15e443580d70246 0x106609e80a90a92 0x1d041b4844b0e45) (w 0x1d543a984550852 0x74629781d10ea2 0x742214c8c712fd 0xa3422c84bd072a)) (q (w 0x13cc194852f021a 0xd44305891683a3 0x26d446e444388fa 0x74425e87d28903) (w 0x1bcc0fa87088987 0x153440b80e1078e 0x10ea26cc2cd02ee 0x159c347877108b6))))))) (q (q (q (q (q (q (w 0x18bc19089930c36 0x7dc20c443b878e 0x106626784d107a6 0x35c1e985490af1) (w 0x155c0fb804109aa 0x2a443387950802 0x14161e483c5027a 0x14141da8243140d)) (q (w 0x159c4a3841908ce 0xd5a282c3c5027a 0x15e428dc7ff0fb6 0x10042aa804101ae) (w 0xf2428284890ef6 0x1c24054813d078a 0x5dc2b3868f0de6 0x17dc31780e1078e))) (q (q (w 0x74416684d90b6a 0xaac48344d98986 0x39c33488208557 0x1ffc3ed87c906ae) (w 0xf141e485c90b8e 0x1a3c379874d0556 0x13641e380e78ace 0x208a26cc4c303a2)) (q (w 0x5c1ab81810152 0x177c2cb85a51286 0x5e0a985670a9a 0x147431580210629) (w 0x9bc136823f0496 0x120426a845907ae 0x8241b6402183fa 0xf4c1eb85e304de)))) (q (q (q (w 0x7f446e88d90c0e 0x24fc23487948413 0x8242328467098e 0xf2401084890ef6) (w 0x17dc317843b078a 0x1c740fe80170b6a 0x159c1ca868f0de6 0x864ac86ca802f)) (q (w 0xf1c07382cd002d 0x744279832909b2 0xf1c3b540178986 0x1bf200bc1d1002e) (w 0x29c36d867703ea 0x29e3a08177084e 0x54c4a1819d07d9 0x169419f80a70e22))) (q (q (w 0x1aac36d86770a9a 0x1f4432440a78eaa 0x1ac4126826c81cf 0x135426883d708ce) (w 0x1aac36d86770bde 0x1d543a88485128e 0x8263ac83cb079a 0x38437e84cd0831)) (q (w 0x4ec1da824307b2 0x121435586db0412 0x17dc2da87550ea2 0x29c1e581770c5e) (w 0x39a104c7590e82 0x54418a82fd085e 0x92c0a740e78cea 0x135422c847501ce))))) (q (q (q (q (w 0xda438881fd0902 0x29c2da862f0412 0x1d6424284f30652 0x5c3aa875103a2) (w 0xed43c640a7897a 0x172c48382a506d6 0x17ba073c2990bbe 0xf341e5877b0922)) (q (w 0x17dc31784d503ee 0x119423380e7029f 0x121405383510fc2 0x1aac3a887590eaa) (w 0x74400b86770db6 0x15441364017897a 0xab41f940a78bde 0xd442f784d481cf))) (q (q (w 0x6ae4de81aa83a3 0x1c4173854b0c6d 0x22b41ce82388413 0xcc01a821a855b) (w 0x195c17e87d087af 0x10be0c584198a26 0x141a146c28d0219 0x18da21dc385084e)) (q (w 0x1e403b85030436 0x137401a807b0066 0xd7c21783e307c2 0x5c1af84f1051a) (w 0x11a6060883e885f 0xd7c1bd80af0741 0x71e0e3815a88eb 0xa0c248c09d0751)))) (q (q (q (w 0x12f61af837b06fa 0x1dc2261c86b0df1 0x1dac3ba874d08aa 0x13364878016898f) (w 0x144c04082650469 0xdf423a82c9017e 0x1caa164c35f06f6 0x1c8226cc72908b6)) (q (w 0x140e393872b08aa 0xb261f281490591 0xcb628e832d0cad 0x1334164828706f5) (w 0x109c4b589cd06be 0x10bc00b82271062 0x133628187288593 0x1ca439586e10e15))) (q (q (w 0x1b82282c8550a07 0x1dd438e87710642 0xb244b585050ed6 0x201a164c42f002e) (w 0x1c0c49682990152 0x226a049c7470126 0x92c04980ff10e6 0xa1c1d584dd00ea)) (q (w 0xd7c31984750546 0x94c15b407590aa 0x109c03a84c6856f 0xb2421782230a1a) (w 0x1d600b835f09e2 0x143428982110469 0xdf421684750a0e 0x70c102421186be)))))) (q (q (q (q (q (w 0xae415a81f1046a 0x13740a381490422 0xd7c2788633050e 0xbac140829083e3) (w 0x5c03a81f0840b 0xfda03ac42f03ca 0x31c1d483a300fe 0xd7c1be84bd013a)) (q (w 0x1b8c1068700813b 0x1d404e40c78cfe 0x1d621780170592 0xe841a483b706b9) (w 0x13fc1ce863c813b 0x5940a486a90476 0xbe4145865700f6 0xe0c06282e7013a))) (q (q (w 0x13c41c48385008e 0x27611182b706be 0xa1c459816500f5 0x2741c2837902e6) (w 0x1c3a04ec35f09e2 0x52622d8455117a 0x24b414c86351405 0x1db43a387030e2e)) (q (w 0x1154370870e83e3 0x15e43ff88648423 0x1c6409e803b01aa 0x7c410887490e0a) (w 0x92c02e403b90aa 0x51c32a821f0126 0xfcc03d83ab0f56 0xa8c0b982870742)))) (q (q (q (w 0xec0588383013e 0x13c442a80ff11be 0x79404e801706be 0x1d41c284c70712) (w 0x10bc00b835f11be 0x237c03a8385099a 0xee217801706be 0x1d61d483f70745)) (q (w 0x272a01dc03b0049 0x3c07240938446 0x27621380f2801f 0xbb4175832306b1) (w 0xdf40578490813f 0x1e12057c35f06f6 0x21c41d440e58a6a 0x11e401d40ff86be))) (q (q (w 0x138c0f182008077 0xec012414789da 0x5ce1c289ca8077 0x78e01b80330705) (w 0x1a0c35b86e70f2d 0x17541a280fe83cb 0x14ac4ea8257052e 0x9429787a1051a)) (q (w 0x141a012c0170076 0x94299833305b6 0x7ca00bc0170076 0x1e2012c07d00fe) (w 0x13240d0819905f6 0x103a0ccc23d01ff 0x13c20d0c40d068e 0x102a0f8c3150fca))))) (q (q (q (q (w 0x102a0f9c3450686 0x1d1a100c40f04fe 0x1f843904211920e 0x5417085ec8503) (w 0xf7c1ee80990bf6 0xa2e1118888850f 0x11c417e81b70a39 0x199439141b782a2)) (q (w 0xa2e00b828b0523 0xee4187819f0559 0xa5e1db8657062a 0xdc01882cf05d1) (w 0xab626483a1108e 0x104c09981450305 0xe7c0e3832c856f 0xadc26081990396))) (q (q (w 0xd94163829d0cc6 0x1324145835b09e2 0x16ea0ccc017036e 0x10340b681450306) (w 0x8d4122815a82db 0x5b426080ff0396 0x106c27883650cc6 0x5c26481b70332)) (q (w 0x15720adc1f10516 0x211c1438037059e 0xf7427784c90742 0x5b600b83db07be) (w 0x23bc14380370ab9 0x5b41db884906b2 0x56c1ee83df07b6 0x1ea0adc0170516)))) (q (q (q (w 0x1324257826b09c2 0x666370871c8307 0x102c3fc847b0a05 0x56c03d87bf0306) (w 0x100a0dbc0170992 0xb8c43f8217068a 0x11fc28141cb82de 0x1c74002870884d7)) (q (w 0x1f4c135828b8e9a 0x38e27f80e3063a 0x2b41a483270a2a 0x195c12382f9027e) (w 0x1efc024841311d2 0x1ec0e580cd036e 0x1fc26480170306 0x8c43d340cd82b6))) (q (q (w 0xa043e941b7848a 0xd141a0832d08b2 0x72c14e80cd08f6 0x56c264801700f6) (w 0x1f4c1358728819b 0x6840b3816f0e5e 0x140410b82908463 0x107420281b70a32)) (q (w 0x3341a183a50462 0x56c0c184c900f6 0x22bc1d040cd802e 0x60e040807f06ca) (w 0x3360f8815b019a 0x1ec0e587bf0a05 0x11ec15d84c90306 0x33420d808f095e))))))))) (q (q (q (q (q (q (q (q (w 0x56c00b808100fe 0x26f418a40cd83e2 0xf7c03d80fd0992 0x5c0ad80cd07ba) (w 0xf741ef81e2819b 0xd7c26484f102b7 0xf6c477815a836f 0x72e1db835f121e)) (q (w 0xe0c482815b03e1 0xedc32b81cb058a 0x5c06681b706be 0x3400581e2819b) (w 0xa1c20e82ac82b7 0xf741ef83db02da 0x5b6264801709de 0x1db20dbc2c10efd))) (q (q (w 0xdc20741cb8422 0x50409741f1806a 0x11e406640cb8196 0x4be3ee81f0819b) (w 0xa3413285010435 0xcc331803500ee 0x4bc278836505ba 0x3d4187403392fe)) (q (w 0xe640d3851d0476 0x23b4291412f89d2 0x11fc3e94141886e 0x1cbc26c87290282) (w 0x195c1db83a505e2 0xad412581450476 0xcc48787ad025e 0x1302108c017019a)))) (q (q (q (w 0x3ec108423183de 0x4bc118840d00e6 0x33400b80330f5a 0xe9407187b68423) (w 0x91c32b80ad076e 0x4b409381450476 0xb1c099841301f6 0x84420e841b0092)) (q (w 0x1eb4487812f0462 0x25fc0198013056a 0xa1a009c0cd002e 0x23bc018803705d2) (w 0x5b41db884906b2 0x4c1ed83df07ba 0xedc4774033802e 0x4c1ed816d050e))) (q (q (w 0x4e00b80330836 0x80403985d50819 0xd941b381f08067 0x2b619d88ee80e7) (w 0x38e009885909e1 0xc5432b819b0475 0xd0c1714127876e 0x49c1d2412f868a)) (q (w 0x52c0e3851c824f 0x49c119822f0736 0x5bc0d0841d025e 0x4c040807f04ca) (w 0x334071801709e2 0x9f422d871881c7 0x1f1c14c815307d2 0xdb42f087a505a6))))) (q (q (q (q (w 0x15740518569025f 0x104410a816b0142 0x1c0c32686f68147 0xa7c09780a90e0a) (w 0xffc280821b0172 0x1a4c051841d0836 0x154c47d810d04ca 0x1fc066824b0cae)) (q (w 0xc7c1d583db0102 0xd1416784c91092 0x1ec07e83a90686 0x13bc00b83df07ba) (w 0x1322009c01301c6 0x4a051c0fd015a 0x11bc228401388f2 0x6ac11e40ad833e))) (q (q (w 0x112066c07d0173 0x8141bf850d01b6 0x38e27782bd070a 0x43625b82c10815) (w 0x43401983970019 0xc941ac403383e2 0x17b4156884905d2 0x1ec208847b02c6)) (q (w 0x5401b80350062 0x13bc1ee83db0132 0xce00980170066 0x4c01ac4b70f41) (w 0xcc0058037802e 0x26612c83968067 0x4c04c80350011 0x58c2f8412f802e)))) (q (q (q (w 0x113400a847b095a 0x26401b800d010a 0xde09780170026 0x4c01b83fb0f41) (w 0x2a01bc0170836 0x4bc0198037006a 0xce00980170132 0x116c43489b311b1)) (q (w 0x12a425185ba806b 0xcc20a853304f6 0x2752019c013002e 0xce00980330a5e) (w 0x5ac11182851111 0xea44418074806f 0xc2097c2610256 0x1962018c009001a))) (q (q (w 0x3ec065413384ba 0x5b61ee807a8197 0x6fa0d5c4a30f75 0x275c3a5406380c6) (w 0x7f4301862f1126 0x7cc1ef88c2837f 0x4361ee810c838f 0x6de1ee81b70019)) (q (w 0x1c6a0f9c45b1375 0xf7c03b42018dc2 0x3e403a420587ba 0x1dcc221876881f3) (w 0x116c3a587570ede 0xa22108c76f0ee6 0x217c4cc41c98392 0x14b210dc5150a32)))))) (q (q (q (q (q (w 0x114174422f84b2 0xcd40c442318856 0x1cac058821e8313 0x4f432187fb01a6) (w 0x26f2130c70509f2 0x27fa132c25b01f6 0x96402840ff81fe 0xd0c141807480a3)) (q (w 0x636021818c80eb 0xf3a135c0750751 0xfa207cc01101f2 0x2ca0c4c43d0312) (w 0xd4401a41318262 0x1cc41f388b0806b 0x9f620f82e884f7 0x104c1b282830635))) (q (q (w 0x15fa008c01107ba 0xc52141c3970132 0x1b92028c0ff00a2 0x12ac3d740ff859e) (w 0x7e44c18796850b 0x22343b283c9078a 0x1dea143c6e30eca 0x1ffc4c9828986ae)) (q (w 0x1f6c3f4864111f2 0x18e4417898f0c76 0x1f3439583c909ea 0x18e4417898f050e) (w 0x18ec3ff87db0fd2 0xa4627a86410f56 0x1b9c3b683c90511 0x27c0a487ca8513)))) (q (q (q (w 0x5a406e80db0856 0x15410f823d0192 0xfcc15182890522 0x7a440e82870f9a) (w 0x263c117847b04fe 0x23e43d5882f0fd2 0x190431c87ff0fb6 0x1f404084f50c76)) (q (w 0x6941ba8283039a 0x117c35840c984b2 0x178c30f4149925e 0x7ec2f781b31306) (w 0x18b44a384cf09a2 0xf241e2877b0a36 0x1bbc35f868b08b6 0x6ce3b4877308fa))) (q (q (w 0xe540d280c90ede 0x1dea064c283039a 0x1fa40e683c90a36 0x1f344c7863b0fb6) (w 0x264c3d58639105e 0x13d432088f908fa 0xa0c06483290e6e 0x1ffc0e68288845f)) (q (w 0x263c31d87db0fd2 0x1eac31c882f0f9a 0x1cdc11784f50c82 0x1cec14180c90652) (w 0x12d410e422f8192 0x326064822f043b 0x1f6c3f487ff050d 0x18e4417898f0c76))))) (q (q (q (q (w 0xa14064422f89ea 0x2c406082de8193 0x190c3fd8727043e 0x1d4429684f904fe) (w 0x964064807d0102 0x32439142838132 0xa8c27d84cc850f 0x28c04c807d07e6)) (q (w 0x11ec04081a506be 0x1eac14382590a5a 0xa0c14284f90c82 0x4d40a488bc850f) (w 0x5a40ba87110276 0x19dc35587530eaa 0x5260e6807d0102 0x5dc0b083570b1d))) (q (q (w 0x111411683f51326 0x15440a480c10036 0x1f6c47c87ab0ff6 0x190432186450ffe) (w 0x8fc05884f90c76 0x14411e8055043e 0x286423d827f03d2 0x2041428283050e)) (q (w 0x69406481cd00fa 0x324399405184b2 0x21a4398414980a2 0x13e431d87ff02d3) (w 0x13d432085cd0396 0x16415182bd0e76 0x12e40f5801100c6 0x14403e8081072e)))) (q (q (q (w 0x13ea008c14906be 0x239415180590136 0x1f4040873702d2 0x1eac31d87ff06be) (w 0x1440a480110c82 0x1cec028873909ea 0x9e431d417580a2 0x112418d82f108f6)) (q (w 0x5d412e81a304fe 0x1f4028814906be 0x30413341cd8102 0xfcc15180590162) (w 0x1fec3b281a308f6 0x190432181cd0f56 0x5240ba801109ea 0x2c40608444839b))) (q (q (w 0x11ec1f982a300b2 0x19043d587670346 0x73427a86430ff6 0x460a4801102ea) (w 0xb920a4c9070e61 0x213416780ff023e 0xa1410e8010823f 0x146396801180a2)) (q (w 0x15241f482f707d5 0x21ac2bc845b0ffe 0x87c05880c10e0e 0x1dbc296827f00a2) (w 0x1f404081a504b2 0x3243ab86ef0d7e 0x1cf400882850ee6 0x12e43d040118022))))))) (q (q (q (q (q (q (w 0x52008c011002e 0x2c22685f102c6 0xa643a54051801a 0x18a426c828080fb) (w 0xe8c1d58081909e 0x28c008805101f6 0x14b425b847b11fe 0xcdc1a5827c8193)) (q (w 0x77c34889bb051e 0xc42f8801508b6 0x167c2f3800d0016 0x13c200ac4b708f6) (w 0x23fc0088015040a 0x32429684b70146 0x744153879c8193 0x264c2b88299120e))) (q (q (w 0x5d43d9874682eb 0x5d41da808082eb 0x186447c85cd12f6 0x13d431d86410ffe) (w 0x58c3a540818232 0x1cac04081a38ede 0xbc418481950616 0x3ec0668127047a)) (q (w 0x11ec47f801100a2 0x12dc064836506ce 0x18643d940818a5a 0x1ca410084f50c76) (w 0x73620f81a58e56 0x32c0e6818d0349 0x6540a18145048e 0x8f411b820305e2)))) (q (q (q (w 0x3ec0668265024e 0x11ec47f8011002a 0x20406483670a5a 0x113445f85f08103) (w 0x32612d882d001a 0x32e0c182a1036d 0x32e06587ad00f5 0x3f406580c90b3d)) (q (w 0x41409840c984b6 0x4c614c87470dae 0x1f6c2e6855112f6 0x13d431d86410c8a) (w 0xe8c1d5884f00fa 0x23fc040824b0192 0x2cc0e541438022 0x1cb427a86410b9a))) (q (q (w 0x49c119814b029a 0x59c20982a30686 0xd941b3808508da 0x44395814309de) (w 0x23fc218808104b6 0x52e0b381a08287 0x3f4064807b09de 0x32612d85bb021a)) (q (w 0x213a0a5c3df0295 0x21641d183ab0262 0x92c47f80c90296 0x18ec3ed825b0b76) (w 0x32627a86450aa2 0x116c43481bf0e1d 0x71c1d24131863a 0x60e07a83b90992))))) (q (q (q (q (w 0x12411580970261 0x1ffc2e6897b0192 0xe3427a863b0c82 0x96c2dd8183027e) (w 0x29a04bc0110102 0x18241da83b307aa 0x1f4434884f0792 0x1bbc3ab876f0e96)) (q (w 0xcbc04b868b0d7e 0x204125825b0b76 0x23fc395801111fe 0x24028407d8286) (w 0x4403e847b096e 0x1f6040825b11fe 0x52c277811f1051 0x16ec047810d0576))) (q (q (w 0x17c2047c011083e 0x24006833711d6 0xaca04bc25b105a 0x236438540a782da) (w 0x195c11d40c98696 0xd22086c39f05f2 0x5143d6810d0192 0x23e405383df0826)) (q (w 0x10fa053c2bb0c82 0xea411d82f1032a 0xd9c26480fd0a26 0x116c0ef828f014e) (w 0x13d431d86190a4e 0x18ec3ff80970e52 0x1f4047801109ea 0x1cb447f808104b6)))) (q (q (q (w 0x1db43ff82d6812f 0x25c3b984f70c76 0x20412d807d011e 0x2400a408f91fe) (w 0x4403e808f096e 0x56040825b11fe 0x17344bd898302e9 0x1ffc3ed861911f2)) (q (w 0x68c27e863b0c82 0x1b6c10686fc80fb 0x20bc3fd83770036 0x18e432187db0b46) (w 0x10f2040c4f90c76 0x1c1c22d81f50c36 0x20434586ef0ede 0xb3420f811f0546))) (q (q (w 0x1f60bb82f100fa 0x1dcc38280a904c1 0x2c405e822d00fa 0x21fc093830b00aa) (w 0x2e432b8195028a 0x46407d8811047a 0x95c23d84b70412 0x23fc00880151432)) (q (w 0x1f60b48738802b 0xbc01588c10d55 0x7cc4f384d08103 0xcf43bd408f88b6) (w 0x41404787950906 0x139c32088f90fb6 0x1ffc22d83ef111a 0x154405981b10c76)))))) (q (q (q (q (q (w 0x1c7a04bc4f90c8a 0xf2404b40a7802a 0x1a8c3998739012f 0x5425b852d0496) (w 0xd344c185ee8167 0x116c44681f309a2 0x19bc35186d30e72 0xac1bb86aa8173)) (q (w 0x11ec05c40c9805e 0x12ec08c825f0a5a 0x1ffc3ed88f90166 0x4427c863b0c82) (w 0x5439e80a7002a 0x98c3138818814f 0x29c39d40b384be 0x8ba00ac8ff002a))) (q (q (w 0xa42053c1dd08fa 0x131422d84d103ee 0x29c27c864111f2 0x18e441780c9012e) (w 0x17ba04bc01509f2 0x1fa426884cf020e 0x117c26840a79326 0x25c39140b983f6)) (q (w 0x1ec404840978e52 0x4163b3853113aa 0x14c44ea87b10c6d 0x1c7c04b80110e56) (w 0x2e404740978e5a 0x190447c86b30cfe 0x13e431d87db1306 0x286423d87650792)))) (q (q (q (w 0x29c22e878c820f 0x264c31d87db1306 0xfe447c80b901ce 0xf2427a86410f56) (w 0x11ec25f832f1072 0x442628a19020e 0x1e32053c015012e 0x1a0c3ff833f0d8a)) (q (w 0x18ec3ed89830d6e 0x23e44c980a709ea 0x13d432087ab01ce 0x25c50c810708f6) (w 0x8841b440a7802a 0x87c058886b0dfa 0x1fec1fa815d00aa 0x13e432086430f56))) (q (q (w 0x95c23d80a70ea2 0x29e04b80151432 0x11f405c83c9011d 0x1fa4040898311f2) (w 0x13d4320863b0fb6 0x5405387370e72 0x1cda047c0a70e66 0x12fa053c011020a)) (q (w 0x41650c82571456 0x28aa083c0b30849 0x440828107037a 0x37421582ec820f) (w 0x2c4222822101b6 0x1d240ae8055043e 0x1fec12b882107ea 0x13e432086430f56))))) (q (q (q (q (w 0x286423d83470682 0x5408387b1014e 0x1ec439d808f012e 0x5404b808f020e) (w 0x28ac3d881ac814f 0x4404780a70eaa 0x57402a408f812e 0x183c38387930442)) (q (w 0x15f42d3862f041a 0x46c38d84d10bc2 0xb3422d86e103ee 0x1bbc34582110366) (w 0x1dcc3b4876f0eae 0x2864013847b072a 0x23c04b80150652 0x189c00483d6802b))) (q (q (w 0x62c14b402784be 0xa3403b84c90832 0x114a02ac0fb124a 0x21840dd8511033e) (w 0x25e0088636811f 0xc0c3e18859011d 0x542938097011f 0x10640da40978f52)) (q (w 0x249403b83670376 0x14ac31b802501f6 0x96c31b40a78022 0x25c2598011014e) (w 0xbf431f4097802a 0x19d40a88209062a 0x149a053c257143a 0x25a047c4b3011e)))) (q (q (q (w 0x25e00a8011014e 0x167c012825b00a9 0x25c38f4025811e 0xf6c12f808480ab) (w 0x1262042c8e7095a 0xc6c27784570cc2 0x3fc155844c814f 0x19042e680a70062)) (q (w 0xb2c004809109ea 0xbbc059826304be 0x21400e81370a5a 0x21439b401d8022) (w 0x4400140858022 0x2c405e85248007 0x11ec1fa815d043e 0x25c00e80850006))) (q (q (w 0x190c3fd86410f56 0x6f400a805509ea 0xe04b80550022 0xe00180970e65) (w 0x19042e681490e75 0xa8c15d801d89ea 0x10d422b849905c6 0x14b417f813707b6)) (q (w 0xc25980970606 0x12240734055802a 0x260c43381850a72 0x1cdc39d86c5067e) (w 0x1eac3ff80810da6 0x18ec3ed87e90c82 0x1ccc197813709ea 0x5404b800300aa)))))))) (q (q (q (q (q (q (w 0x162001c0970e7a 0x111200ac2e70bce 0x18643fd82670f66 0x11ec27b863b0c86) (w 0x16405f80b105e2 0x144c11c819500ea 0x14ac1af83a30752 0x28ac25f801501f6)) (q (w 0x5600880030a5a 0x96c416800d03c5 0x44051801500ab 0x78a00ac00306be) (w 0x154c3c880550c56 0x6ec239819f048a 0x240ad405586be 0x12fc1ee890e80eb))) (q (q (w 0x44001852d1456 0x16415e81568103 0x541af808100c6 0x14b451584bf08f6) (w 0x16200ac0110006 0xd7c096812b04d6 0x441af8075002a 0xaf400e40158006)) (q (w 0x239c09680590546 0x15409b835f00ea 0x18e0088003002a 0xa8c040c7d50e6d) (w 0x4402a871e810b 0x162048c0150006 0x1d404880c5010a 0x18c296847b06be)))) (q (q (q (w 0x44001801500aa 0x151c2f983d0810b 0x121c244862107f2 0x1eac39d87370102) (w 0x13dc32185f90c82 0x4641ba851f072a 0x4dc1c882a30756 0x5402a806300b2)) (q (w 0x4403a8085025a 0x32a00ac00306be 0x16403f80bb070e 0x1561af82c506f6) (w 0x13dc32187fb0985 0x164058801100aa 0x1560018015058a 0x15434982150d41))) (q (q (w 0x26ac16284b700b2 0x133402ac0150006 0x136a031c0150f62 0x540018063070e) (w 0x1d61c980ae80c7 0x1d415c88df09f5 0x1fc001835f00c6 0x622031c055002a)) (q (w 0xac42e0858d08b6 0x99c22280c70faa 0x18643fd827102ee 0x8c43ff87db0b46) (w 0x1ff431d864307ca 0x13d416681950336 0x3041c989af121e 0xc541db85130162))))) (q (q (q (q (w 0xd041d0805906f6 0x14ac23d8345068e 0xdd41ca82571432 0xc3d8832f06be) (w 0x1d60318055002a 0x1cda040c4290635 0x18643fd82670202 0x13d431d86430e76)) (q (w 0xd0c02c80b10182 0x18c03a808105e2 0x1ec403f835f00aa 0x7202ac0150006) (w 0x23c26582a30572 0xc3d880550606 0x763968015802a 0x41402ac4090105))) (q (q (w 0x1c1a031ca190b3e 0xeac05880c10b72 0xd141a383a100b2 0x28641af802500c6) (w 0x540018011003a 0x2092001c0150e7a 0x5628a85190392 0x1e842f3825f0e3d)) (q (w 0xcc297852b002e 0x13bc18d401d8006 0x14420d80ff081e 0x24038800b0062) (w 0x203c47f80330022 0x1e84256847b0a5e 0x9600e8003002e 0x203c0198011025d)))) (q (q (q (w 0x97c00b87a1095a 0xc297852b004a 0x11ec01981568023 0x5c3d084ad11fe) (w 0x21241ac855d0006 0x1dc3df8015076e 0x23fc008836506ce 0x12b4297880f0a56)) (q (w 0x7400180170f42 0x16840cb4003804a 0x561e087348023 0x1cfa00ec0030e69) (w 0x88c39740258026 0xc44f980168063 0xb5400c83d880a3 0x17843ed85cd0bea))) (q (q (w 0x16619583ba8033 0x1d22031c3ad06d5 0x107401b40719272 0x1fe20e850880eb) (w 0x83c29c824310cd 0x9cc15840818b46 0x5c0318762810b 0x1cba031c5df07e2)) (q (w 0x5340a9871d1342 0xb543b587c70072 0x15342e5835100c6 0xe616685bf0eea) (w 0xdbc05481c50e11 0x23e2a687c680c7 0x23c0a980630e39 0xb342df85df0072)))))) (q (w 0x18e23287f08073 0x1c9201cc03903cd 0x15c06b408f8782 0x7c40b3865c80af) (w 0x246277836506ce 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,140753663393979),(1,2089179),(2,4899282969),(3,140200752988306),(4,113261375897747),(5,113261375938718),(6,113262785314974),(7,4665489063923407512143168527319176),(8,222104436178987),(9,139654688628923),(10,14631256191),(11,16711991515),(12,844302915038301849454167556136),(13,1245189),(14,17114284122),(16,19865600017),(17,32705069070835729072779648941968998336743117733892),(18,139654688628862),(19,77076621919279674402652322),(24,1144051206966288510),(25,16711901371),(26,62129588215849),(27,9187523510829667770537),(28,231464244330569),(29,139654688719067),(30,1189016826643021833),(31,145140366901257),(32,145140367032329),(34,11275534473),(35,13423018121),(36,13423149193),(40,9372067506162687615102),(41,21475328017),(42,9408915964910835785887),(43,1535745066797269000),(44,130306960736412),(45,20669898772),(46,1720444883825385534),(47,71335294362929935181734050),(49,14315182367881767813124),(51,13691617436),(55,14942214005766452543494),(56,1531355828123992155),(57,8560329705974667042978),(58,1121523315976364201),(59,106663500832914),(60,106664373272722),(61,113812473921682),(62,1603410123627642993),(63,1153058409308160169),(64,8457952991557617443848239051751428),(65,1148536114761744543),(66,12027664488512367419461),(71,14631223423),(72,70126220919816526245724329),(73,1121515067961434281),(74,8781713157805590405283),(76,140203236221103),(77,8634062630277010874515),(78,1121514518205505689),(79,72544109439018734414512264),(82,153933574250518),(86,8892402629447102455981),(90,1062978718233223331),(91,152837887868951),(92,1657386792662163501),(100,22952984583),(102,8633932013240480686234),(104,495455339551465542),(108,188022327468054),(112,136902687924377),(113,75264192600717190279798952),(114,136905372393641),(116,13209309970786117189679),(118,12766416964685570588700),(121,1121523864993865881),(124,4746626128467904382927052867862675),(133,8120729629),(135,126033911165968225795260436),(138,139651869827258),(153,1153061707843035311),(156,7248355353),(160,4685968450062046019646),(163,77380144848956864553386152),(167,69787045924535444379950405950675927044),(172,11544076450),(175,1612358492499599401),(176,161631296618535),(177,62129789821001),(185,1121514518205628585),(188,1765450090820255760),(189,569483248557709473859642834972),(190,162730472685576),(195,77380144848956864285180080),(201,911220592425490498433657045040),(204,9371702663458667217003),(206,762594036336215787639985455108),(212,186929191780444),(213,140204444623079),(216,175926021562405),(220,180333329326097),(231,8892402629444485013660),(232,500914421684320078174888386807470143619076),(237,31133049908326391034806276),(239,66528037658692),(240,131954214576300),(241,968389381626019986),(242,579387977797812130688010534940),(246,8523364145387386757278),(250,15532482791228523544580),(252,23891632173),(255,1153051812507123899),(258,127008828022930),(262,841892324332669875820286836740),(269,1153053461707456698),(305,1148531167496429731),(317,109963646402681),(325,1144024267790418046),(326,140753260732603),(340,1153061708111470767),(343,140754603040975),(344,12027664488512367419458),(346,927846539149631651),(368,69826572542025),(369,1071983718196240547),(379,418872700979773446),(384,71032730776550515221758147),(387,119860459299015),(391,15906726044),(392,4685954936511364825120),(393,213310087798793),(394,14832853164),(396,202317723697231),(400,1144042955796766823),(408,1153061708514123951),(415,23891681325),(425,12396716465226540220488),(426,16175177884),(471,22817759309),(499,12483624997),(503,23891640325),(508,24025817095),(510,69823399079017871704514710),(512,14351918195407746891782),(515,140204444623063),(523,1144046262452437160),(537,1148554810352017561),(541,1153058408234557609),(547,210015244574767),(549,1153058407294886057),(554,62129588461641),(564,7932928714643200041113),(576,62129789829161),(583,17114800239),(596,140754603090127),(614,1080992568866046134),(623,218256145448999),(629,9445881496906451312814),(647,1153058407294771353),(658,153944111382550),(668,213859440836612),(669,7248314388),(670,1071985919098437788),(671,216058464092164),(672,218257487347716),(673,222655533858820),(674,14794631044877875544068),(678,3449189),(679,2302073),(680,3547457),(684,27917492246),(685,140754602614943),(687,14610163604140780027908),(688,14794640053176776130566),(689,14942204997467551956996),(690,126940605530679197676290068),(691,6912925703),(692,1144024267790205020),(693,14610172612439680614406),(694,129660688624812113319378964),(697,3252503),(699,22817570853),(704,3547417),(705,3219739),(708,3416411),(709,3219755),(710,3219787),(712,3252519),(715,3449129),(716,3481897),(718,3547433),(721,3416373),(725,3547445),(726,968378385771602073),(728,981891382267494490),(735,139651399532613),(737,3252551),(741,3449161),(742,3481929),(743,3514697),(745,175929175818285),(751,3449173),(753,3514709),(757,119856968712213),(759,2292105426830165765949484571869188),(764,3514721),(768,1153058409375285417),(770,508963388916424777),(775,3449191),(776,1153058409979265193),(779,8120729636),(780,3416427),(786,484583194241451952464452778213042158616580),(789,1058450378654703779),(792,1153061708514156719),(803,9445854489602069692568),(805,140753260478620),(811,13691756731),(813,1603413422161920108),(815,1441214007326613529),(822,1053959968133062742),(824,1657386792662163497),(830,1121523314298650777),(832,17047404730),(834,1040432681274646678),(836,28253388836),(838,117572721930475793989894150),(842,62128581582873),(846,13355951675504417628234),(850,8486331036854419472534),(856,279798931323641768027426439172),(858,1630365194897940554),(860,139652607492183),(862,17047437526),(866,2785357),(870,69823399128553068216696982),(872,963883581633183830),(874,8523364145386782736542),(876,1144027566728003710),(884,1819523522918465566),(956,8560329705973257412771),(957,14462598659850004201478),(958,23576488659885075174834180),(960,1121523315238387913),(962,1153058409979240617),(963,66527366266918),(969,1612350796187099174),(970,14499483139698522718212),(972,17114800318),(973,17181671533),(975,1144050660902011100),(976,17114800366),(977,15772475602),(981,3481959),(982,15503868067),(984,17114734799),(986,13758865594),(988,1441214007192395801),(989,140204444623086),(990,1117024660258422892),(991,1121523314097201315),(992,1630365194897940522),(995,23891353636),(1001,139654084608112),(1002,66527836299334),(1003,3383679),(1004,3137657),(1005,3416405),(1007,2924885),(1008,62129789829193),(1011,8120926276),(1012,2785285),(1015,120960977658010),(1017,210015244378174),(1020,1044962120432017571),(1021,3514649),(1023,3416421),(1024,140204444573927),(1025,9150639029325103300719),(1027,414375150746861588),(1030,8781695141208057897161),(1031,140754603008207),(1032,1148521271623344282),(1033,1612358493171146790),(1035,2916357),(1037,1049456924771819717),(1043,13171335596735547645977),(1046,1148531167496462499),(1047,3383639),(1049,27985281092),(1051,6174572580),(1053,1040432681274597526),(1056,140204444549336),(1061,70126220762173494508462216),(1064,7248511049),(1065,28790456340),(1066,1080992568865448047),(1067,180324806475784),(1069,23891640393),(1070,22817767449),(1071,131957302050973),(1075,14315015698961427202052),(1076,195720653922377),(1077,18790686742),(1079,153933305790472),(1082,195720250761257),(1083,66527836299302),(1086,140754602647735),(1087,1040435979809480854),(1088,896368328881499156793367478314),(1092,1040435979876753577),(1093,202867479502889),(1094,23891632205),(1101,1612358492768493638),(1103,8121057316),(1105,175926021685273),(1113,1121496923871953046),(1114,9445854480257496055977),(1117,22817767497),(1124,8120926233),(1127,1121523864994128056),(1130,14362820735),(1133,4685981960860928368719),(1134,23891640361),(1136,139654621479032),(1138,1612350796187099206),(1139,140203505017022),(1144,1585329197415997465),(1145,108207716346633456886612006),(1147,1071985919434211494),(1148,3481969),(1152,69826572541993),(1155,180327490854982),(1156,186923151335444),(1157,140754603040999),(1159,15168397527),(1160,9445818463007429746864),(1164,1153058409375260825),(1165,206724830806106),(1166,1153058407294886041),(1167,14362820699),(1168,1153058409308414153),(1169,1477290636524175367),(1172,22817759257),(1173,121510666272957),(1176,968378385838825625),(1178,972895731106373785),(1181,2695449),(1182,2941209),(1183,1769965783800217604),(1184,1085496718383702214),(1185,195720653676585),(1186,1630363545428926506),(1187,202317723713613),(1188,12101424440460393652249),(1193,186923151335449),(1194,2454364694592251014790606676344836),(1196,19864559633),(1199,8523364151435908800665),(1200,1153058408234410137),(1204,1121514518809600153),(1208,25234964487),(1214,19864559623),(1216,22817767453),(1217,2785309),(1218,9187550532427432255689),(1219,1657386792661917765),(1222,1720444884228071486),(1225,202317723713553),(1229,180333329285137),(1230,8892389116999288766630),(1232,9187518980837935972488),(1238,188188346729172904513915453444),(1240,28253716516),(1244,163830185680935),(1245,544997684701659216),(1251,2545848855949759004676),(1255,1153058408234295449),(1256,17181958207),(1259,8121057321),(1264,175926021455901),(1265,21475344413),(1271,153933775577096),(1273,1121523315305283753),(1276,279798931877066608236849840132),(1277,196819964190799),(1278,1058450378587496602),(1281,1657386792661884969),(1286,9150553436196930125975),(1292,140203705983159),(1293,140203907686590),(1301,17114734782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108728 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xef439780030e49 0xc3794097878e 0x148450140a38dbe 0x172c2a8862f0cbe) (w 0x29e1a889490ba2 0xa641a8882710d1 0x2ce42f8058815f 0x1cc400983c10e85)) (q (w 0x2fe29780bb8e9a 0x1b442d8835f03c5 0x2c00483c70782 0x67c29e40c7801a) (w 0x24003406180c2 0x24a2003c00d0016 0x62004c5f70bbe 0xdac233800b88ca))) (q (q (w 0x32e187851c801b 0x1e06380070db1 0xf6c4ce40c784be 0x129c252800681b7) (w 0x1ec03c800681bb 0x11fc3b9407780ee 0xdf415e839280f3 0xeb4392407b8706)) (q (w 0xd9c1b2807681cf 0x4061e0874c81ff 0x1bfa082c1a70475 0x1e144b0875f0d2a) (w 0x1af421d8743011e 0x41e01983ab0782 0x1cba086c8f10ee9 0xeac384810d01ca)))) (q (q (q (w 0x1f6c2fa843b0e9a 0x1d8c4e787091252 0x39601986bd020e 0xf64136824313f1) (w 0x1a7c00d81231146 0x15442fa872b01a6 0x17943ed813d0b02 0x34e06780a910ba)) (q (w 0x34c37c850f0999 0x1c25b87b10966 0x14ac0f7824b04b6 0xeac072852710fa) (w 0x96c12c800681a7 0xc1a072c80f0a56 0x14bc35e4107863e 0x47e01980d30237))) (q (q (w 0x20dc42881550015 0x1d342df88bb06a2 0xdaa091c7750017 0x343f040198032) (w 0x3624283510532 0xf043af87430eb6 0x2741c489f30246 0x14d41d58177044e)) (q (w 0x47c01980d30a5e 0xe14049808e813b 0x1bfc1e086950e86 0x2fa049c3c10ebe) (w 0x17d411188f102e6 0x1c2449487db0e5e 0x27404987630eea 0x34c29785350756))))) (q (q (q (q (w 0x1af2049c11f0066 0xc6018802502e6 0x27f204ec3ad0ec5 0xd8403b40bf84a6) (w 0xa5404040d386c6 0x23741f6805b062e 0x2060a987ff0b46 0x16c1078243138d)) (q (w 0x127c250800680b7 0x48e20e80f2823f 0x49e28a892b0a2d 0xabc154855b000d) (w 0x146402c85168257 0x1cc4053870c80b3 0x24c124412d8e76 0x45c0328325028e))) (q (q (w 0x3e410240658a6a 0xec4a080dd094e 0x61c16c81270006 0x70c27684e51222) (w 0x141c03280670cae 0x145428b811709de 0x1fe411440dd8a6a 0xec27880730f7e)) (q (w 0xe2c16c81270006 0x19c0e184ed030e 0x45c284850700ca 0x37429a85150a2e) (w 0xf0442887428077 0xe1435e40658516 0xeac22c891900ca 0x14d42838477062a)))) (q (q (q (w 0xe2435e40658076 0x11dc18a80650c8e 0x19601d85350a0e 0xe3c11288510e41) (w 0x142401d83ab08b2 0x14d403284070a0e 0x23743ef892880e7 0x37638687350df6)) (q (w 0x3e6114825f1455 0x45e00384ab0f75 0x1ec4039843301f2 0x19629a850900ca) (w 0x19404985350c01 0x1ce04b872280cb 0x14d403280010c21 0x25e1e386fc8127))) (q (q (w 0x1cd2050c0a100ed 0x24641c783c10fde 0x146408880010e3e 0x141c01d835500ca) (w 0x89438f40f98a6a 0xe3c203873e8223 0x19400080f90222 0x3e629a85070a12)) (q (w 0x116439f800301b9 0x141c07c838b0002 0x24c29a80650076 0x141c07c838511aa) (w 0x629a80650002 0xee0008415002d 0xec032c08f0e5d 0x37601d86bc8127)))))) (q (q (q (q (q (w 0x3744b083c10515 0x108421185350126 0x1437f40f98002 0x108c07c81118e26) (w 0x3744b0803b0002 0x1d0a049c5350126 0x108401d80930202 0x16ac02d403b8002)) (q (w 0x24e05488370bca 0x286c3d88263004d 0x1ed409340278662 0x89401340dd8a2e) (w 0xec00085350e3e 0x1ec412d8116804f 0xec00080271436 0x142c43e8228804f))) (q (q (w 0x10842118535071e 0x9c01d84070002 0x286c3d880c6804f 0xec00085350662) (w 0x1bea000c0270e3e 0x392013c7351252 0x14bc018403b8a5e 0x2cc06e40f98876)) (q (w 0x6ac1af80b38436 0x396297890b01ca 0x40613182c505c5 0x45e25984b5000d) (w 0x1c7c41682af0999 0x406987990a5e 0x4ac05940e581ca 0x14bc00080e504ae)))) (q (q (q (w 0x1d2072c35f0f32 0xf04088407589de 0x432088c0bb0516 0x1d8c384809d0012) (w 0x23c0b288b28013 0x17942c0886b0162 0xa6437f80a906de 0x2ec00481110782)) (q (w 0x4072835f01a6 0x23e12d80068013 0x105a03fc22700fd 0x2ee00080030026) (w 0x3961ee83df00ed 0x1c7a053c299014d 0x1d52088c0030026 0x4ae3a0875305c2))) (q (q (w 0x26a097c35f0f01 0x3944448685022a 0x1c7c01b822300ea 0xc00980bb083a) (w 0x7040ac4013802e 0x11c01bc9a11096 0x107411181730f5a 0x107411180368137)) (q (w 0x1fe40698780806f 0x34a05dc41b057a 0x89406089691076 0x456001875e81cb) (w 0x3041128049001d 0xef408a87d2801f 0x12bc04f404986ea 0xae41c38380813f))))) (q (q (q (q (w 0x3f607e8076822b 0x1da061c0c300ed 0x336066807781ee 0x142048c35f0121) (w 0x39400740518006 0x15e02b836c801f 0xdca07bc3871269 0x93429141098212)) (q (w 0x54c01e41318916 0x19042e682d50f8e 0x1e542ab829909ea 0x1cc4369866f06a2) (w 0x107404884f0807b 0xfb400b83db07ce 0x1f6398807d0532 0xfa423284670079))) (q (q (w 0xf639882990216 0x1cd401e807d0e79 0xefc00e873e807b 0x247438f401d8796) (w 0xf0439f407d8a5e 0x1f600b873500fa 0x24639f80170029 0x24429789cf123d)) (q (w 0x1c7a048c0170e6a 0x1812048c091001e 0xe24048410b875a 0x1cd439b810b0e66) (w 0x439d8731002e 0xeb434a86fa8123 0x1cc4000873b0122 0x9b2048c0170e6a)))) (q (q (q (w 0x17ba085c5b513a2 0xf0c00e810b0536 0x2a409e85df0a76 0xc3c37d80270206) (w 0x1a8c06e807d08b2 0x1cec297866f0da6 0x24400b87350002 0x5c000852f0166)) (q (w 0x7400a873e803b 0xe240074015802e 0x1cfc09788d4801f 0x1f600a801d8006) (w 0x135c245840100c5 0xf2c1a885ef03a2 0xf43ff862d079a 0x1cec39f807d0e62))) (q (q (w 0xed439a80010006 0x1b4c35183ad0766 0x11404f403d8cde 0x3941c282bd130a) (w 0x203c00a40458836 0x54297813309d6 0x246340807d8e3e 0x244072812d0df5)) (q (w 0x1f439f80150e3e 0x1f639882990002 0x39403e80750135 0x1f600a871f0122) (w 0x46a048c2250cf9 0x106c2868509070a 0x27e1ca801500fa 0x88c1f38093004d))))))) (q (q (q (q (q (q (w 0xf433786d30d46 0x1f404886fb072a 0x9e04f80150e3e 0x1f4013801d0e69) (w 0x12544fd4015802a 0x13bc3bc80d2803b 0x15a01ec37b004f 0xf7420940578152)) (q (w 0x1f617180c3042a 0x1e02047c08f0a55 0x24620d880d09de 0xfb2049c41f1095) (w 0x45415a409f852a 0x37606089310d4a 0x1c72081c3210ed5 0x1d3420e8035806a))) (q (q (w 0x1dc43ba81030836 0x14bc00980b28217 0x11ec3d0810a8167 0x1d7c23f875c8217) (w 0x42c08ac0130782 0x45424787748217 0x4b42478102825b 0x123c3b84103822a)) (q (w 0xd43a6412f822a 0x24411383891082 0x42c23d812d022a 0x1d3201ac12f0206) (w 0x2032048c45b0272 0x1c22071c0f901c6 0x4bc09680918122 0x454081803501c6)))) (q (q (q (w 0x2ca01ac47b0216 0xd608180350076 0x4b408a80910ee1 0x42c28683850712) (w 0xd4284852f006a 0x4c35c40358216 0x123c08a80350eb2 0x1d340188198806b)) (q (w 0x1dc43ba803502c6 0x17442c0886e8123 0x9404e40b385a2 0xcc00a40258ad2) (w 0x38e3ac83bd0ec6 0x9407180450e5d 0x116000809107b6 0xfb44a1833f0339))) (q (q (w 0x1a3c36187ff0b46 0xc4a048c1530de6 0x40e14a805b0a72 0x14e42d4831310a5) (w 0x60441b82950206 0x1bcc34786c303fa 0x2442ca8153059a 0x43ba8017013a)) (q (w 0x9638e8025008a 0x161c2a0827501d9 0x1452022c5450abe 0x120c0cb409183fe) (w 0x150413a86b5087e 0x40e2b1855f0b42 0x116444f82f703bd 0xeac04885150ee2))))) (q (q (q (q (w 0x1ddc3ba86f30d86 0x10e419c806e8217 0x9440ca85af087e 0x7dc075811d047a) (w 0x9a4137856d0496 0x10fa075c45b0276 0xc3424185430022 0x3ac08189870526)) (q (w 0x55422d820b040e 0x191430c88f90aa2 0x227c31d86410c86 0x1a3c36184f703be) (w 0x1ddc3ba845b0de6 0x112008c5370216 0x1f6c2c486c5067e 0x1b0c27b863b0ffe))) (q (q (w 0x1f9c3b186f30d1e 0x1f6c1b680ab051a 0x1ddc3ba84f50c76 0x14dc00887710216) (w 0x1a2c3be40118e7e 0x408640458d7e 0x1cbc04d8017013a 0x1c243a680250012)) (q (w 0x2401c85f68013 0x38a004c74d071e 0x9401880090712 0x274018800a8013) (w 0x24012817700a2 0x82004c0010eea 0x5dc27b86410b32 0x166c2e781b88017)))) (q (q (q (w 0x106c36b81770042 0x1bba012c00b0dde 0x57406d400b8016 0x13dc320859902fe) (w 0x1bbc012808b010e 0xc5408340318002 0x18428e840b089e 0x1b4c11f845908f6)) (q (w 0x18bc02984d71326 0x842cc85970b6e 0xf6c0bb808b011a 0x8601280310dd6) (w 0x22c046845b09a5 0x1a40f284c5006a 0x1b4027806b0096 0x1a40f2888b009a))) (q (q (w 0x1b4027806b0096 0x43758021009a 0x165c4ac40218016 0x1214012c9930c5e) (w 0x840bd80010dd6 0x134036804b009e 0x1baa010c06900d6 0x1bcc2478001004a)) (q (w 0xeb402b40218042 0x2a012c0870112 0x153c06a400b8042 0xef41e380a28043) (w 0x16b44f786c68063 0x154436d826d0496 0x190c32280310ff6 0x22c043808909f2)))))) (q (q (q (q (q (w 0xe6367800b0d96 0x1b6a025c47d1375 0x88c36740318062 0x2c36580390dde) (w 0x266c49d80d680a3 0x1b5c36382990152 0x21c04481730246 0x2c36580390dde)) (q (w 0x62028c0510062 0x13c005808d075a 0x1b2a00cc299009a 0xe4377800b02e6) (w 0x13400c86d6809b 0xe437780170dbe 0x9436f401980a2 0x6411386c7002e))) (q (q (w 0xe4377800b0d96 0x1d82005c03100a2 0x17a00cc75f0002 0x9610f82190442) (w 0x13c406983bd0ead 0x14bc001876107c2 0x8dc31580770a56 0x3c4065403184b6)) (q (w 0x13646486fc8073 0xdb402683bd0bd5 0x13627a863b0fb6 0x9439283bd0e45) (w 0x18ac27880d3009a 0xc3c01880390756 0xf8409488e70006 0x8dc078862b00ee)))) (q (q (q (w 0x5f434d402584b6 0xe61e386c28063 0x1afc016802f0f0d 0x88c0b98922809b) (w 0x16740be869b0d3e 0x204c30986150b9e 0x14bc36180010d76 0x1aac0168029005e)) (q (w 0x11a2027c04d0ace 0x4f401040518442 0x215a010c0290056 0x1a7a029c029005e) (w 0x14c35340578446 0x1aac02b88b500a7 0x173c026804f0ace 0x167401883f90c26))) (q (q (w 0xb401483f90c2a 0x14bc1e086c2805b 0x4c1ed890e8063 0xb435980310d5e) (w 0x1acc072869e8027 0xa640594031805a 0x248435380310d2e 0xa4015802f0026)) (q (w 0x1aba009c02d0d66 0x4c3558003077a 0x4e00986ab0072 0x107c15e83870079) (w 0x19042cc897c8053 0xae00986bf09ee 0x14a017c01312e1 0x173441780c90052))))) (q (q (q (q (w 0xb435986410c72 0xae017802b0d36 0x1afc01580210d2d 0x2c43340138026) (w 0xae00587948043 0xb6009800b00dd 0xbe009800b0ac1 0xc600580130801)) (q (w 0xe6009800b0ad5 0x136009800b0ef5 0x1502027c0130a71 0x4c29f40538026) (w 0x17e00986b080af 0x186009800b12a9 0x1a600580130c49 0x26b2035c00b127d))) (q (q (w 0x2c0ed406d8016 0x21e005817880df 0x8e00580130045 0x226009800b0d19) (w 0x17ba045c00b0419 0x7d2046c0130016 0x4c0a7409b8016 0x2c4e3409d8016)) (q (w 0x4c02d40a38026 0x2c040405b8016 0x2c03140138026 0x2e005804480c7) (w 0x82022c0310041 0xc3b04081809e 0x2ce3ab88e1077a 0x1a0a03cc0790edd)))) (q (q (q (w 0x326347867f091a 0x31a03cc03500f1 0x84c05040c784ba 0x12602487548143) (w 0xe2065c5c30071 0x88c39240d589be 0x46c22540db82e6 0x6206dc0db0e4a)) (q (w 0x24243ed85f511e2 0x2a427980db0e86 0x1d6c302874e81b7 0x13cc00c807f139e) (w 0x36c37f80e10e86 0x1d6c09186bc80ff 0x1fc2978009001a 0x13cc00c80e10e86))) (q (q (w 0x3606d86ff02ee 0x11543ae80910029 0x13cc00c800d0756 0x241c152804e80ff) (w 0x119c031809d0b96 0x14bc00484850fc2 0x1d6c33d835100fe 0x6400683b3076a)) (q (w 0xf4c04e406389e6 0x12141d9809b067e 0x1bfc00681770cf6 0x64004874301c2) (w 0x16ac045407f89e6 0x181c30485e30ff6 0x1bfc0bb867b00fe 0x1c9203fc74301c2)))))))) (q (q (q (q (q (q (q (w 0x1fc04ec52f0896 0x18e3ad80630e86 0x1c9403a87ad006d 0x107435e80f3008e) (w 0x1f8201bc2cd00c6 0x14bc400879b006a 0x400683ab006e 0x36279801900c6)) (q (w 0xd6006809d0e85 0xde1c282bd0079 0x18c20e83c70e9e 0xd4004800d0e86) (w 0x1400786fe801b 0x160068713059a 0x39411280dd0e69 0x90c02f400f801a))) (q (q (w 0x197c0af84d50242 0x18b4233886b0f72 0x12042bc85b30c1a 0xd60fe84850026) (w 0x17ac01a80bb0eb5 0x143a1800f0dfe 0x3435e87130cf6 0x1c9400484f30032)) (q (w 0x1ed443e8724800b 0x3e002852f024e 0x26c42da862f0325 0x8fc007845902a6) (w 0x1c4c0fe80050a5e 0x36000875f001a 0x44c00a88110e49 0x14bc006851900b2)))) (q (q (q (w 0x3648d8005800a 0x3e0c781c10321 0xc0200cc0cb0561 0x2ac0404035857e) (w 0x11e046826e807b 0x16a02cc58b0099 0x2a441b85e50b56 0x34c03e838280bf)) (q (w 0x18e0638101058a 0x12dc25c8055000d 0x1d4031852c80eb 0xde20e803680c7) (w 0x1d631884a9011d 0x175a03ec2f501d9 0x6c444f407f80a6 0x14406940818ba6))) (q (q (w 0x1ec4003405181ee 0x31a047c25b04b2 0xef4392409d8f62 0x2ee1c487230222) (w 0x44403240c78a0e 0x4c19f803c80cb 0x4e14d82950ffe 0x60401f804f0aa9)) (q (w 0x7f414a80130b2a 0x119c015401382a6 0xfc26889470aae 0xdc40c0847b0156) (w 0x178c2ce862d0a4e 0xfb430386090ffe 0x33c33582cd0026 0x14bc08880e703fa))))) (q (q (q (q (w 0x89c385815300ca 0x10b2009c0010e56 0x400980c70076 0x1c7c032852f044e) (w 0xae29780648027 0x4c01580bb0a15 0x17dc2ef81a88027 0x1cac00986f911e2)) (q (w 0xae00b80e70002 0x1c841e080f900e5 0xdc00b87250056 0x201c08880e68057) (w 0xac39083510532 0x4c37c813d0152 0xac000872a8057 0x2004397402b80e6))) (q (q (w 0xde05780a70e52 0x4c20d8229119d 0x1caa01dc0730056 0xec3908001006e) (w 0xac38580130df2 0x6a40a9805e8003 0x1be400b80e70cd6 0xac00980010e16)) (q (w 0x7dc01686e88003 0x5e04e8a2a8027 0x19c2015c0c50705 0x1c4c27e864111f2) (w 0x239c3ae847b02d6 0x2864251875f04ae 0x11a01bc0050ec2 0x1fec2a880d9014a)))) (q (q (q (w 0x18e43218645105e 0x4f432b830b09f2 0x2f440886ff047e 0xdc10f80b10252) (w 0x1d7c08c80550e9e 0x286425b84a3000e 0x1d8433d809904ae 0x14a201bc735000a)) (q (w 0x1d7c24e8531011e 0xf612b87248077 0x9408b403f8e6a 0x1cd411f803f0a5a) (w 0x20c3a740258eba 0xfcc392815d00de 0x45c08c80e907ea 0x1d7433d852d08f6))) (q (q (w 0x19142a886410f56 0x94002876109ee 0x1d8c01d8735007a 0xbca012c75d0e6a) (w 0x1a74472827700fe 0xd3c1a686190f56 0x13dc025863b0c82 0xf629880748077)) (q (w 0x1c943af82571455 0x1d8439a867b0076 0xf439a403b800a 0xf422d875e807b) (w 0x963b180250076 0x943ad80370e49 0x74c03040258ec6 0x4f4451826d0482)))))) (q (q (q (q (q (w 0x1dc0f6403793c6 0x87c43f80df0142 0xe0c16183fd1262 0xb8a01dc0c1126a) (w 0xec069887f07fa 0x19ec01b403d8182 0xf437f80050ec2 0x1fcc3a7847b0e4a)) (q (w 0x154439a83c70a46 0x18e43eb83cd0c8a 0x87a01fc025001a 0xf7406680c30d9a) (w 0x11e27887a307be 0xe42b980b710d5 0xf3432187fb0796 0x9401f824d001a))) (q (q (w 0x34c01d404b86ea 0x12c37f80c110fe 0xfc39287350496 0xee012851f0d7a) (w 0x185c02b827307e5 0xfe04081550a42 0x87c10b81771419 0xf34125872501aa)) (q (w 0xec3ad84470796 0x18e43eb8005004a 0x582025c15d001a 0x12c4f1852300d2) (w 0x18ec3ff867b007e 0x19142a886410f56 0xf2c01c8591009a 0x18e43eb83cd088e)))) (q (q (q (w 0x1d8401d875b001a 0x9428f86bd000a 0x9cc2bb83ec8097 0x1343ed87ff00ae) (w 0x1d6c22387870796 0x18ec3eb83cd0076 0x3431c804b0cf6 0x1601280050ec2)) (q (w 0x1dda006c3e30129 0x5439e40258012 0x12e1ca86bc8077 0x22027c52f10f9) (w 0x13c01980050782 0x1640cb40018002 0x600080148013 0x42001c0030009))) (q (q (w 0x43b440118002 0xce0008706802b 0x1d2a027c0010ead 0x43b940558002) (w 0x166000872c80af 0x14da02fc0010edd 0x434540658002 0x1be000871a80d3)) (q (w 0x1ef2039c0010f3d 0x400540758002 0x1de000807a8017 0x200a03dc0010165) (w 0x78444440018002 0x3e0b58093001e 0x3a03fc3a10009 0x1a12007c043083e))))) (q (q (q (q (w 0xd2021c2210182 0x7c051403587c2 0x7e00f805a811f 0x1202dc35f0009) (w 0xbf4002409381fe 0x2661828004812b 0x1204ec3030009 0x3ec00240a1876e)) (q (w 0x29607a80048147 0x12053c3b90009 0xe8c00240af81fa 0x161d380048167) (w 0x2ee02f845b00ad 0x2ec00bc01700b1 0x4ec09a80448177 0x2f61e08024808b))) (q (q (w 0x148a059c0af0165 0x82063c3cd0112 0x31c249804513c2 0x32e03485230fe6) (w 0x110444082771135 0x3ba066c04d0b1a 0x90c2ef85650782 0x161c03589830156)) (q (w 0xc4017804d0042 0x93c12683cb008a 0x132017c02500d2 0x148c24983cd0fe6) (w 0x3bc08785b2819f 0x1ac06580ab0486 0x1141e080210b06 0x1fcc06380cf0926)))) (q (q (q (w 0x31e0348523079a 0xdb41da808f06dd 0x2ac04786888197 0x194c2ef80cb0416) (w 0x118c230802f018e 0xbe02f80bb004a 0x25140ca86570469 0x75c00440bb8616)) (q (w 0x31e05280048013 0x113c056809500cd 0xf84057823a815b 0x2641f0844e8197) (w 0x2640e780ae8133 0x9dc00c40a5814a 0x10dc21c83cd03aa 0x41fa889b003a))) (q (q (w 0xbc02f8025002a 0x2be47987748033 0x3a004c0090f81 0x28c08f400f8442) (w 0x25400280a3814a 0x30c36a8382800b 0x11c1ee825304aa 0x11e27883df09e2)) (q (w 0x22052c0930165 0x263423f8319024a 0x2ce00680d28013 0x2206ac66d0ea9) (w 0x186423f84d103f6 0x244eb87168013 0x190431c88f90fae 0x1ba004c4f90c76))))))) (q (q (q (q (q (q (w 0x26004805f1202 0x2ac00f406f80ea 0x118c0a983ed011e 0x168c3ff876d0e32) (w 0x1d615e88f6803f 0x82055c3b11301 0xf1c39140d983f2 0xf1c09540db8022)) (q (w 0x6c045809681bb 0x5dc06e82cd001e 0x168c3ed80db00de 0x13e432187fb0c76) (w 0xf1c06a400f8022 0x1c12007c011001e 0x196c42d80290116 0x1f6c3ff81770d0e))) (q (q (w 0x190c3fd863b0b46 0xf2c4c180608053 0xcfc3ed8131079a 0xa41f780978ffe) (w 0x18e43eb863b0ffe 0x4403784f90022 0x1cc00784590053 0x1c144a9808a80e7)) (q (w 0x7c0bb872b0086 0x7e2d187db0d0e 0x7c22d8683012d 0x1fec31c87d70c76) (w 0x1cc1d584f90c86 0x3e00780110052 0x3342c5803f1371 0xf0400e83cd009a)))) (q (q (q (w 0x2bc3b3852303b2 0x19043d586190eda 0x1ffc40b86450aa2 0x215431c87d70c76) (w 0x18e43eb8096803f 0x1ffc40b801f0053 0x13d4008800f0c76 0x107c0138046801f)) (q (w 0x154017806f057a 0x13c03c805902c6 0x15c008805f078e 0x7e007803b001e) (w 0x186c06b893d0031 0xcc09e809b0152 0x2404004804100a2 0x4c41e680310aaa))) (q (q (w 0xbc46d806900b2 0x1e40b18055002a 0x1ec1ba805700be 0x26008800f003e) (w 0x2142e0858b1371 0x23943c984390172 0x183c30c88f907d2 0x194c32886550a9a)) (q (w 0x236c03d83750012 0x1e4017805702c6 0x17c00f80150022 0xd40034009801e) (w 0xe0c40d80c50186 0xaf40b8816f01a6 0x3e1ed8075101a 0xf04003805b0055))))) (q (q (q (q (w 0xaf400784b1095e 0x1c402d84f0801f 0x18ec3ed872b001e 0xf6c008804909ea) (w 0x1ac1ec400f8012 0x25c31d4019808a 0x18ec3ff881709ea 0x1f64007801109ea)) (q (w 0x278c0408060801f 0x125c24a83cd0a42 0x28432b864a803f 0x1d9a013c091014e) (w 0x205c3228551003e 0x3c27b863b0ffe 0x18e43eb80970022 0x13dc31d87ff102e))) (q (q (w 0x1b14036402b8022 0x111c043803f1306 0xd63ea87db0a46 0x1f5c32087ab0ece) (w 0x205c32285510c72 0xfe27b863b0ffe 0x18ec3ff88170051 0x3c015803f09ee)) (q (w 0x9c01d400f8022 0x2403280110782 0x6c41f54009801e 0xa64084400f88c6) (w 0x64022835304d2 0x2234007806b0042 0x17e42a8800f8bb2 0x190c32287ff0fb6)))) (q (q (q (w 0x132008c4f90c76 0x124c2908089001e 0x19dc1e683cb098a 0x18ec3ed87ff078e) (w 0x19142a886430bf2 0xa54419401989f2 0x84013c46300a6 0x93401c80310176)) (q (w 0x6429188d50496 0x1f6c30c87d71306 0x2427c863b0c72 0xf1c33b83cd0796) (w 0x3a00cc3c70ea6 0x1f6c3ff84c50cd6 0x154432185f90c76 0x3a010c4f90c8a))) (q (q (w 0x131401e800f8036 0x17e431d87db0ffe 0x13e432285510c86 0x3e262800e8037) (w 0xa6021895f04f5 0x33c010801b001e 0xf341e584930112 0x1f6c3ff852108f6)) (q (w 0x17e431c87d70c76 0x13e432285510c86 0x1c0c01e8738801f 0x3c34180370e52) (w 0x148427c86450aa2 0xf341e5800908f6 0x362007c01900b6 0x1ffc3358983111a)))))) (q (q (q (q (q (w 0x6e27c863b0fb6 0xa403b80b10a49 0xc400d4021808e 0x18e43eb8523049a) (w 0x1fec010872909f2 0xf2c00784f90c86 0x3e00c805b079a 0x124c04480110099)) (q (w 0x33443a89b88023 0x7c3b2401982c2 0xf2c06485210022 0x13e43228551079a) (w 0x2ec013817a8023 0x1f6c33f87371306 0x92c27c863b0c32 0x21da00dc24d0072))) (q (q (w 0x164c2d0801b0032 0x1ffc291824d005a 0x19043d5863b0c32 0x6627c86390fae) (w 0x6434180350ec9 0x19043d5863b0022 0x19142a886390fae 0x3c1e583cd09f2)) (q (w 0x3e1e08009098a 0x185a008c2950c2d 0x66047836f0416 0x1ffc3b8898303f2) (w 0x3e007863b0fb6 0x1ffc0fc87db0031 0x3e00784f48033 0x16c02c80470075)))) (q (q (q (w 0x23a00dc00f00f6 0x2841b58067035e 0x156200fc3ab014e 0x15cc14a80b71066) (w 0x1fa005c0390016 0xbc412185df003e 0x1740a083110ca6 0xf2c09e800b049a)) (q (w 0x34402a400b879a 0x24d41c183870546 0x16400580330182 0xbc03d837500b6) (w 0x6c000801500be 0x3c05e800f004a 0x195c0cf80ca8003 0x29c0508067015a))) (q (q (w 0x11ec04c800d014a 0x14a005c46b0a46 0x260c03081550022 0x2c12683cb0072) (w 0x18ec3ed866b079a 0x2427c86390fae 0x2e397871f0002 0x19c04e80a7018d)) (q (w 0x24c12a819f000e 0x195c08282370476 0x2d40494007817e 0x1c0508095000a) (w 0x2352002c46b0146 0x1e00287a300b6 0x400580050e6e 0x111c030400d8012))))) (q (q (q (q (w 0x2044f187f3079a 0x154431c87d70cde 0x1400684f50c8a 0x3600480010016) (w 0x1840298155013d 0x18ec3ff801d0072 0x260c27c86410f56 0x1c31d87370fb6)) (q (w 0x934127866f09f2 0x40058005001a 0x2c002873f0012 0x164003c0090002) (w 0x2c002803a8017 0x1600380090002 0x1e00283c10e5d 0x2e24d80b3008d))) (q (q (w 0x1c72006c3c10009 0x2c028876b0046 0x1cfc347804b077e 0x1ffc2df83af052a) (w 0xf0c32087ab0b32 0x1c241d6836b0156 0x13e431d87db1252 0x24000846b001a)) (q (w 0x1405e8007000a 0x1f6c05580188003 0x175c1df807c800b 0x1fa42c480530b0a) (w 0xdac14a83af0156 0x18ec00287db075a 0x16000800309f2 0x1402c806300f5)))) (q (q (w 0x23c1b540078002 0x1ffc3ed833f0156 0xc0028057075a 0x45c01740098002) (w 0x574046808309a2 0x1a423d83f5128e 0xc1df803b1432 0x15c00183c3002a)) (q (w 0x90c009826e8017 0x1ec005813b13c6 0x183431683c3077e 0x16428f80090b66) (w 0xc002800700ae 0x1400080170002 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  intro h25 h26 h28 h32 h42 h44 h47 h48 h50 h52 h58 h59 h61 h64 h90 h114 h122 h123 h125 h126
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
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
  have u89 := (R u25 Z1216 25)
  have u96 := (R u32 Z1587 32)
  have u106 := (R u42 Z2117 42)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u27 := (R u57 (R u26 (R u25 Z1220 25) 26) 57)
  have u29 := (R u57 (R u26 (R u25 Z1223 25) 26) 57)
  have u17 := (R u57 (R u26 (R u25 Z1225 25) 26) 57)
  have u9 := (R u57 (R u26 (R u25 Z1226 25) 26) 57)
  have good : Claims4 f s2108728 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),(R Z1210 u96 96),Z2626,Z3776⟩,⟨(R u71 Z313 71),(R u65 Z1676 65),Z2809,Z3928⟩,⟨(R Z628 u69 69),Z1890,Z3096,Z4026⟩,⟨(R (R Z977 u28 28) u52 52),(R (R Z2221 u111 111) u123 123),Z3439,(R (R Z977 u28 28) u52 52)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1409,Z2690,Z3810⟩,⟨(R Z417 u89 89),(R (R Z1745 u106 106) u114 114),Z2836,(R Z3950 u27 27)⟩,⟨(R u7 Z703 7),(R u70 Z1941 70),(R u47 Z3231 47),(R Z4065 u27 27)⟩,⟨Z1041,(R (R Z2323 u111 111) u125 125),Z3524,Z1041⟩⟩,⟨⟨Z164,(R u32 (R u26 Z1492 26) 32),(R (R Z2726 u49 49) u61 61),Z3862⟩,⟨Z510,Z1784,Z2856,Z3974⟩,⟨(R (R Z791 u96 96) u112 112),(R u71 Z1994 71),Z3321,Z4103⟩,⟨(R u70 Z1095 70),(R u48 (R u47 Z2385 47) 48),Z3644,(R u70 Z1095 70)⟩⟩,⟨⟨(R u70 Z277 70),(R Z1581 u96 96),(R u50 Z2759 50),Z3902⟩,⟨Z574,Z1841,Z2902,Z3998⟩,⟨(R (R Z919 u17 17) u27 27),(R u121 Z2104 121),Z3376,Z4137⟩,⟨(R u71 Z1144 71),(R u121 Z2531 121),Z3712,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u26 (R u25 Z1275 25) 26),Z2639,Z3783⟩,⟨(R u7 (R u6 Z317 6) 7),(R u65 Z1684 65),Z2813,Z3932⟩,⟨(R u6 Z650 6),(R Z1901 u69 69),(R (R Z3100 u122 122) u123 123),Z4031⟩,⟨Z994,Z2259,Z3452,Z994⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1422 u90 90) u96 96),(R Z2694 u114 114),Z3823⟩,⟨(R u42 (R u26 Z437 26) 42),Z1752,Z2840,Z3956⟩,⟨(R u71 Z723 71),(R u70 Z1949 70),(R (R Z3259 u123 123) u125 125),(R Z4072 u27 27)⟩,⟨(R Z1051 u69 69),(R (R Z2328 u111 111) u125 125),Z3569,(R Z1051 u69 69)⟩⟩,⟨⟨Z190,(R (R Z1528 u90 90) u96 96),Z2738,Z3868⟩,⟨Z522,Z1795,Z2863,Z3980⟩,⟨(R u65 Z837 65),(R Z2005 u111 111),Z3331,Z4109⟩,⟨(R u70 Z1103 70),(R u48 (R u47 Z2389 47) 48),Z3653,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 Z285 7),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2777 u62 62),Z3906⟩,⟨Z579,Z1848,Z2909,Z4006⟩,⟨Z929,(R u42 Z2135 42),Z3384,Z4155⟩,⟨(R u71 Z1152 71),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3719,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1354,(R Z2645 u123 123),Z3789⟩,⟨(R u71 (R u70 Z343 70) 71),(R u42 Z1698 42),Z2820,Z3938⟩,⟨(R u70 Z667 70),(R u6 Z1918 6),(R u126 Z3198 126),Z4038⟩,⟨Z1002,(R (R Z2272 u106 106) u112 112),Z3501,Z1002⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1462,(R Z2699 u114 114),Z3829⟩,⟨Z474,Z1768,Z2845,Z3962⟩,⟨Z739,(R u7 Z1965 7),(R u126 Z3292 126),(R Z4078 u29 29)⟩,⟨(R u6 Z1069 6),(R u42 Z2336 42),Z3613,(R u6 Z1069 6)⟩⟩,⟨⟨(R u6 Z261 6),(R (R Z1560 u27 27) u29 29),(R Z2748 u125 125),Z3882⟩,⟨Z528,(R (R Z1823 u44 44) u52 52),(R (R Z2881 u52 52) u64 64),(R Z3986 u27 27)⟩,⟨(R u50 Z858 50),(R u48 Z2028 48),Z3339,Z4126⟩,⟨(R u7 Z1118 7),(R u47 Z2408 47),Z3660,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z301 71),Z1640,(R u126 Z2787 126),(R Z3912 u29 29)⟩,⟨Z609,Z1852,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z4010⟩,⟨Z942,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3390,Z4161⟩,⟨Z1158,Z2594,Z3756,Z1158⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z1371 u89 89) u123 123),Z2680,Z3803⟩,⟨(R u65 Z403 65),(R u50 (R u42 Z1707 42) 50),Z2832,Z3944⟩,⟨Z686,(R u6 Z1925 6),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4044⟩,⟨Z1032,Z2307,Z3512,Z1032⟩⟩,⟨⟨Z141,(R Z1478 u125 125),(R (R Z2722 u49 49) u61 61),Z3858⟩,⟨Z503,Z1777,Z2850,Z3970⟩,⟨(R u48 Z752 48),(R u7 Z1974 7),Z3317,(R Z4085 u29 29)⟩,⟨(R u6 Z1076 6),(R u126 Z2365 126),Z3619,(R u6 Z1076 6)⟩⟩,⟨⟨(R u70 Z273 70),Z1575,Z2753,Z3897⟩,⟨Z560,Z1830,Z2886,Z3992⟩,⟨(R (R Z896 u90 90) u114 114),(R Z2061 u112 112),Z3353,Z4131⟩,⟨(R u7 Z1127 7),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3689,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1661 u41 41) u49 49),(R Z2802 u114 114),Z3920⟩,⟨Z619,Z1880,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4017 u27 27)⟩,⟨Z954,Z2205,Z3433,Z954⟩,⟨(R u32 Z1174 32),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3762,(R u32 Z1174 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1213 u96 96),Z2627,Z3778⟩,⟨(R u71 (R Z314 u69 69) 71),(R u65 Z1679 65),Z2810,Z3929⟩,⟨Z633,Z1892,Z3097,Z4027⟩,⟨Z986,(R (R Z2222 u111 111) u123 123),Z3443,Z986⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1410,Z2691,Z3816⟩,⟨Z421,Z1746,Z2837,(R Z3951 u29 29)⟩,⟨(R u47 (R u7 Z704 7) 47),(R u70 Z1944 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4067 u27 27)⟩,⟨Z1043,(R (R Z2325 u111 111) u125 125),Z3564,Z1043⟩⟩,⟨⟨Z187,(R u32 (R u26 Z1493 26) 32),Z2727,Z3863⟩,⟨Z516,Z1786,Z2858,Z3977⟩,⟨(R u65 Z824 65),(R u71 Z1997 71),Z3325,Z4104⟩,⟨(R u70 Z1097 70),(R u48 (R u47 Z2386 47) 48),Z3645,(R u70 Z1097 70)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1584 u96 96),(R u50 Z2760 50),Z3903⟩,⟨Z575,Z1842,Z2906,Z4003⟩,⟨(R Z923 u27 27),(R u121 Z2106 121),Z3378,Z4139⟩,⟨(R u71 Z1146 71),(R u121 Z2532 121),Z3713,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u26 (R u25 Z1277 25) 26),(R Z2641 u123 123),Z3784⟩,⟨(R u7 (R u6 Z318 6) 7),(R u65 Z1685 65),Z2815,Z3933⟩,⟨(R u6 Z651 6),Z1905,(R (R Z3101 u122 122) u123 123),(R Z4033 u27 27)⟩,⟨Z998,Z2269,Z3454,Z998⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1423 u90 90) u96 96),(R Z2695 u114 114),Z3826⟩,⟨(R u42 (R u26 Z440 26) 42),Z1754,Z2841,Z3959⟩,⟨(R u71 Z726 71),(R u70 Z1951 70),(R (R (R Z3260 u111 111) u123 123) u125 125),(R Z4073 u27 27)⟩,⟨(R Z1053 u69 69),Z2329,Z3570,(R Z1053 u69 69)⟩⟩,⟨⟨(R u6 Z255 6),Z1534,Z2742,Z3875⟩,⟨Z524,Z1798,Z2869,Z3981⟩,⟨(R Z840 u89 89),Z2011,Z3333,Z4110⟩,⟨Z1105,(R u48 (R u47 Z2390 47) 48),Z3654,Z1105⟩⟩,⟨⟨(R u7 Z286 7),(R (R u32 Z1611 32) u64 64),(R u126 Z2781 126),(R Z3909 u27 27)⟩,⟨Z580,Z1849,Z2910,Z4007⟩,⟨Z933,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3385,Z4157⟩,⟨(R u71 Z1153 71),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3721,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1356,(R Z2646 u123 123),Z3791⟩,⟨(R u71 (R u70 Z344 70) 71),(R u50 Z1699 50),Z2821,Z3940⟩,⟨(R u70 Z668 70),(R u6 Z1920 6),(R u126 Z3200 126),Z4039⟩,⟨Z1003,(R (R Z2275 u106 106) u112 112),Z3505,Z1003⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1468,Z2700,Z3830⟩,⟨Z481,Z1773,Z2846,Z3967⟩,⟨(R u48 Z746 48),(R u47 (R u7 Z1967 7) 47),Z3295,(R Z4080 u29 29)⟩,⟨(R u6 Z1071 6),(R u48 (R u42 Z2340 42) 48),Z3615,(R u6 Z1071 6)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1571,(R Z2750 u125 125),Z3883⟩,⟨(R (R Z550 u28 28) u44 44),(R (R Z1824 u44 44) u52 52),(R Z2883 u64 64),(R Z3987 u29 29)⟩,⟨(R u50 (R u26 Z860 26) 50),Z2034,Z3341,Z4127⟩,⟨(R u7 Z1120 7),(R u48 (R u47 Z2437 47) 48),Z3661,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 Z302 71),(R u1 Z1644 1),(R u126 Z2788 126),Z3915⟩,⟨Z610,(R Z1874 u5 5),Z3052,Z4013⟩,⟨Z947,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3425,Z4162⟩,⟨Z1163,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3757,Z1163⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z1372 u89 89) u123 123),Z2681,Z3805⟩,⟨(R u65 Z405 65),(R u50 (R u42 Z1710 42) 50),Z2833,Z3945⟩,⟨(R u47 (R u7 Z695 7) 47),(R u70 Z1935 70),(R u126 (R Z3208 u125 125) 126),Z4045⟩,⟨Z1035,Z2309,Z3514,Z1035⟩⟩,⟨⟨Z161,(R (R Z1479 u89 89) u125 125),(R Z2723 u49 49),Z3859⟩,⟨Z504,Z1778,Z2853,Z3971⟩,⟨(R u48 (R u32 Z755 32) 48),(R u47 (R u7 Z1976 7) 47),Z3318,(R Z4086 u29 29)⟩,⟨(R u6 Z1077 6),(R (R Z2377 u106 106) u112 112),Z3620,(R u6 Z1077 6)⟩⟩,⟨⟨(R u70 Z274 70),Z1576,(R u50 Z2754 50),Z3898⟩,⟨Z561,Z1833,Z2890,Z3995⟩,⟨(R (R Z897 u90 90) u114 114),(R Z2062 u112 112),Z3372,Z4134⟩,⟨(R u7 Z1129 7),(R u121 Z2525 121),Z3707,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 Z310 71),(R u65 Z1670 65),Z2806,Z3921⟩,⟨Z622,Z1883,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4018 u29 29)⟩,⟨(R (R Z973 u28 28) u52 52),(R (R Z2217 u111 111) u123 123),Z3434,(R (R Z973 u28 28) u52 52)⟩,⟨(R u32 Z1178 32),Z2621,Z3763,(R u32 Z1178 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1215 u96 96),Z2630,Z3780⟩,⟨Z315,(R u65 Z1681 65),Z2811,Z3930⟩,⟨(R u6 Z644 6),Z1895,Z3098,Z4028⟩,⟨Z991,Z2257,Z3445,Z991⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1411,Z2692,Z3817⟩,⟨(R u26 Z433 26),Z1749,Z2838,(R Z3952 u29 29)⟩,⟨(R u47 (R u7 Z706 7) 47),(R u70 Z1946 70),Z3246,(R Z4068 u27 27)⟩,⟨Z1045,(R (R Z2326 u111 111) u125 125),Z3566,Z1045⟩⟩,⟨⟨Z188,(R u126 Z1516 126),Z2729,Z3864⟩,⟨Z519,Z1789,Z2859,Z3978⟩,⟨(R u65 Z830 65),(R u71 Z2000 71),Z3327,Z4107⟩,⟨(R u70 Z1100 70),(R u48 (R u47 Z2387 47) 48),Z3651,(R u70 Z1100 70)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1585 u96 96),(R u50 Z2765 50),Z3904⟩,⟨Z577,Z1846,Z2907,Z4004⟩,⟨Z926,(R u121 Z2107 121),Z3380,Z4153⟩,⟨(R u71 Z1148 71),(R Z2537 u114 114),Z3715,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u26 Z1286 26),(R Z2642 u123 123),Z3786⟩,⟨(R u7 (R u6 Z319 6) 7),Z1687,Z2817,Z3934⟩,⟨(R u6 Z653 6),(R u6 Z1912 6),(R (R Z3102 u122 122) u123 123),(R Z4034 u29 29)⟩,⟨Z1000,(R (R Z2270 u106 106) u112 112),Z3456,Z1000⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1427 u90 90) u96 96),(R Z2696 u114 114),Z3827⟩,⟨(R (R Z472 u90 90) u106 106),Z1760,Z2843,Z3960⟩,⟨(R u71 Z729 71),Z1952,(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z4074 u27 27)⟩,⟨(R Z1054 u69 69),(R u48 (R u42 Z2330 42) 48),Z3609,(R Z1054 u69 69)⟩⟩,⟨⟨(R u6 Z256 6),(R u32 Z1543 32),Z2745,Z3880⟩,⟨Z526,Z1799,Z2875,Z3982⟩,⟨Z845,(R u48 Z2019 48),Z3335,Z4112⟩,⟨Z1110,(R u48 (R u47 Z2392 47) 48),Z3656,Z1110⟩⟩,⟨⟨(R u7 Z287 7),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2782,(R Z3910 u27 27)⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z1850,Z2911,Z4008⟩,⟨Z937,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3386,Z4158⟩,⟨(R u71 Z1155 71),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3735,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1365,Z2678,Z3792⟩,⟨(R u71 (R u70 Z345 70) 71),(R u50 (R u42 Z1701 42) 50),Z2823,Z3942⟩,⟨(R u70 Z670 70),(R u6 Z1921 6),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4042⟩,⟨Z1004,Z2276,Z3509,Z1004⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1476 u89 89) u125 125),Z2703,Z3831⟩,⟨(R (R Z495 u9 9) u27 27),Z1774,Z2847,Z3968⟩,⟨(R u48 (R u32 Z749 32) 48),(R u7 Z1971 7),(R u126 Z3301 126),(R Z4081 u29 29)⟩,⟨(R u6 Z1073 6),(R u48 (R u42 Z2342 42) 48),Z3616,(R u6 Z1073 6)⟩⟩,⟨⟨(R u70 Z271 70),Z1572,(R Z2751 u125 125),Z3884⟩,⟨(R (R Z552 u28 28) u44 44),(R (R Z1825 u44 44) u52 52),(R (R Z2884 u52 52) u64 64),(R Z3988 u29 29)⟩,⟨(R u50 (R u26 Z863 26) 50),Z2043,Z3351,Z4128⟩,⟨(R u7 Z1122 7),(R u48 (R u47 Z2439 47) 48),Z3663,(R u7 Z1122 7)⟩⟩,⟨⟨(R u71 Z303 71),(R u1 Z1647 1),(R u126 Z2793 126),Z3916⟩,⟨Z616,(R Z1875 u5 5),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4014⟩,⟨Z950,Z2170,Z3427,Z4164⟩,⟨Z1170,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3759,Z1170⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1373 u123 123),Z2682,Z3806⟩,⟨(R u65 Z409 65),(R (R Z1743 u106 106) u114 114),Z2834,Z3946⟩,⟨(R u7 Z700 7),(R u70 Z1938 70),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4047⟩,⟨Z1037,Z2311,Z3515,Z1037⟩⟩,⟨⟨Z162,(R (R Z1480 u89 89) u125 125),(R Z2724 u61 61),Z3860⟩,⟨Z506,Z1780,Z2854,Z3972⟩,⟨(R u48 (R u32 Z758 32) 48),(R u47 (R u7 Z1978 7) 47),Z3319,(R Z4087 u29 29)⟩,⟨(R u70 Z1091 70),(R u48 (R u47 Z2383 47) 48),Z3623,(R u70 Z1091 70)⟩⟩,⟨⟨(R u70 Z275 70),Z1578,Z2756,Z3900⟩,⟨Z563,Z1837,Z2891,Z3996⟩,⟨Z898,(R Z2063 u112 112),Z3373,Z4135⟩,⟨(R u7 Z1130 7),(R u121 Z2528 121),Z3708,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 Z311 71),(R u65 Z1673 65),Z2807,Z3922⟩,⟨Z625,Z1886,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4022⟩,⟨(R (R Z975 u28 28) u52 52),(R (R Z2219 u111 111) u123 123),Z3436,(R (R Z975 u28 28) u52 52)⟩,⟨(R u32 Z1181 32),Z2623,Z3764,(R u32 Z1181 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u26 (R u25 Z1274 25) 26),Z2632,Z3782⟩,⟨(R u7 (R u6 Z316 6) 7),(R u65 Z1682 65),Z2812,Z3931⟩,⟨(R u6 Z648 6),(R Z1900 u69 69),(R (R Z3099 u122 122) u123 123),Z4029⟩,⟨Z992,Z2258,Z3446,Z992⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1421,Z2693,Z3820⟩,⟨(R u42 Z434 42),Z1751,Z2839,Z3955⟩,⟨(R u71 Z720 71),(R u70 Z1947 70),(R (R (R Z3258 u111 111) u123 123) u125 125),(R Z4071 u27 27)⟩,⟨Z1048,(R Z2327 u125 125),Z3568,Z1048⟩⟩,⟨⟨Z189,(R u126 Z1517 126),Z2732,Z3866⟩,⟨Z521,Z1794,Z2862,Z3979⟩,⟨(R u65 Z834 65),(R u71 Z2003 71),Z3328,Z4108⟩,⟨(R u70 Z1102 70),(R u48 (R u47 Z2388 47) 48),Z3652,(R u70 Z1102 70)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u50 Z2766 50),Z3905⟩,⟨Z578,Z1847,Z2908,Z4005⟩,⟨Z928,(R u121 Z2109 121),Z3382,Z4154⟩,⟨(R u71 Z1150 71),(R u50 Z2560 50),Z3716,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u26 Z1295 26) u28 28) u58 58),(R Z2644 u123 123),Z3787⟩,⟨(R u71 (R u70 Z342 70) 71),Z1693,Z2819,Z3937⟩,⟨Z656,(R u6 Z1915 6),(R Z3103 u123 123),Z4036⟩,⟨Z1001,(R (R Z2271 u106 106) u112 112),Z3500,Z1001⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1457,(R Z2697 u114 114),Z3828⟩,⟨(R (R Z473 u90 90) u106 106),Z1763,Z2844,Z3961⟩,⟨(R Z735 u111 111),Z1958,(R u126 Z3291 126),(R Z4076 u27 27)⟩,⟨Z1057,(R u42 Z2334 42),Z3611,Z1057⟩⟩,⟨⟨(R u6 Z257 6),(R u32 Z1544 32),(R Z2747 u125 125),Z3881⟩,⟨Z527,(R (R Z1820 u44 44) u52 52),(R (R Z2880 u52 52) u64 64),(R Z3985 u27 27)⟩,⟨(R u26 Z856 26),(R u48 Z2025 48),Z3337,Z4123⟩,⟨(R u7 Z1116 7),(R u47 Z2401 47),Z3658,(R u7 Z1116 7)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2783,(R Z3911 u29 29)⟩,⟨(R (R (R Z606 u5 5) u9 9) u29 29),Z1851,(R u121 Z2942 121),Z4009⟩,⟨Z939,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3388,Z4159⟩,⟨(R u71 Z1156 71),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3752,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1370 u89 89) u123 123),Z2679,Z3801⟩,⟨(R u65 Z396 65),(R u50 Z1705 50),Z2824,Z3943⟩,⟨(R u70 Z679 70),(R u6 Z1924 6),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4043⟩,⟨(R (R (R Z1025 u5 5) u17 17) u29 29),(R (R Z2301 u41 41) u61 61),Z3510,(R (R (R Z1025 u5 5) u17 17) u29 29)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1477 u89 89) u125 125),(R (R Z2721 u49 49) u61 61),Z3854⟩,⟨(R (R Z500 u9 9) u27 27),Z1775,Z2849,Z3969⟩,⟨(R u32 Z751 32),(R u47 (R u7 Z1973 7) 47),(R (R Z3315 u96 96) u112 112),(R Z4084 u29 29)⟩,⟨(R u6 Z1074 6),(R u126 Z2363 126),Z3617,(R u6 Z1074 6)⟩⟩,⟨⟨(R u70 Z272 70),Z1573,(R Z2752 u125 125),Z3886⟩,⟨(R (R Z553 u28 28) u44 44),Z1828,(R (R Z2885 u52 52) u64 64),Z3991⟩,⟨Z872,(R Z2059 u112 112),Z3352,Z4129⟩,⟨(R u7 Z1124 7),(R u48 (R u47 Z2444 47) 48),Z3665,(R u7 Z1124 7)⟩⟩,⟨⟨(R u71 Z308 71),(R u1 Z1653 1),(R u126 Z2794 126),Z3919⟩,⟨Z618,(R Z1876 u5 5),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4015⟩,⟨Z951,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3432,Z4166⟩,⟨(R u32 Z1172 32),(R (R Z2617 u49 49) u52 52),Z3760,(R u32 Z1172 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z1374 u89 89) u123 123),Z2683,Z3808⟩,⟨(R u65 Z412 65),(R (R Z1744 u106 106) u114 114),Z2835,(R Z3949 u27 27)⟩,⟨(R u47 (R u7 Z701 7) 47),(R u70 Z1940 70),Z3211,(R (R Z4063 u27 27) u29 29)⟩,⟨Z1039,Z2320,Z3519,Z1039⟩⟩,⟨⟨Z163,Z1481,(R (R Z2725 u49 49) u61 61),Z3861⟩,⟨Z507,Z1783,Z2855,Z3973⟩,⟨(R (R Z789 u96 96) u112 112),(R u71 Z1988 71),Z3320,(R Z4089 u29 29)⟩,⟨(R u70 Z1093 70),(R u48 (R u47 Z2384 47) 48),Z3629,(R u70 Z1093 70)⟩⟩,⟨⟨(R u70 Z276 70),Z1579,Z2757,Z3901⟩,⟨Z569,Z1839,Z2896,Z3997⟩,⟨Z905,(R u121 Z2102 121),Z3375,Z4136⟩,⟨(R u71 Z1142 71),(R u121 Z2529 121),Z3710,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z312 71),(R u65 Z1675 65),Z2808,Z3927⟩,⟨(R Z627 u69 69),Z1889,Z3095,Z4023⟩,⟨(R (R Z976 u28 28) u52 52),(R Z2220 u123 123),Z3437,(R (R Z976 u28 28) u52 52)⟩,⟨Z1202,Z2624,Z3775,Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
