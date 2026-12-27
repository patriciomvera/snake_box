import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126458065109076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611234469) (lf 981902380739608722) (lf 3227925)) (node (lf 1543675923) (lf 3825541145) (lf 140202699579551) (lf 3473749)) (node (lf 120409073901723) (lf 1144019320927797406) (lf 7315742765) (lf 3506559)) (node (lf 56627600613411) (lf 7969930299079227113608) (lf 141303956054201) (lf 13422960712))) (node (node (node (lf 1122437) (lf 136354877866086) (lf 1122437) (lf 1122437)) (lf 11879702699) (lf 188022327394326) (lf 3490077)) (node (lf 10182728842672787832836) (lf 33539064487963) (lf 7315677253) (lf 3440993)) (node (lf 14832345237) (lf 1614019) (lf 69826438291535) (lf 14227767301)) (node (lf 127005875364007) (lf 1053955576194228418) (lf 25636626542) (lf 116558433779736))) (node (node (lf 7379454313395251101828) (lf 3959873587) (lf 136903762026649) (lf 3473719)) (node (lf 84023517546408279781031942) (lf 4094124077) (lf 131407143297191) (lf 3391851)) (node (lf 14966579351) (lf 1630279) (lf 140203773485263) (lf 1187847)) (node (lf 128105521160357) (lf 1695823) (lf 17249050873) (lf 136350717116456))) (node (node (lf 1433735) (lf 11437260579666835947558) (lf 14967070875) (lf 3375433)) (node (lf 119307280507029) (lf 8523341879) (lf 136904835670185) (lf 3252619)) (node (lf 3422904355) (lf 127008023109831) (lf 1153052362330144976) (lf 14630838362)) (node (lf 129205167038635) (lf 5436465225) (lf 3383707) (lf 119859250413626)))) (node (node (node (node (lf 1204359) (lf 139652204838996) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 186922681532436) (lf 3227927)) (node (lf 3422740499) (lf 12416639145) (lf 1144036915261587614) (lf 3408215)) (node (lf 1286173) (lf 11806195463340117327904) (lf 15906726061) (lf 1187845)) (node (lf 56628540137507) (lf 8560262142083443753096) (lf 140754200232120) (lf 15704342545))) (node (node (node (lf 73735) (lf 16913350762) (lf 73735) (lf 73735)) (lf 11745452199) (lf 122610110881991) (lf 3408169)) (node (lf 14295441557) (lf 94902964506261946789871642) (lf 195719646969892) (lf 3375461)) (node (lf 2214846491) (lf 1613893) (lf 16040943847) (lf 14630469637)) (node (lf 8486322024707295297670) (lf 7315497035) (lf 210015244632126) (lf 128653061865496))) (node (node (lf 1679505) (lf 3959840787) (lf 1117012018962530456) (lf 3440955)) (node (lf 118209782161559) (lf 12685107357) (lf 127558852591782) (lf 3342701)) (node (lf 2214846489) (lf 47834057990211) (lf 9372022478413690945710) (lf 11274616839)) (node (lf 8560118009301034123400) (lf 5302214727) (lf 3195139) (lf 109963377180726))) (node (node (lf 1695919) (lf 101717107859607) (lf 139103053766813) (lf 3162443)) (node (lf 7969822186296669536392) (lf 96114251522628260181950494) (lf 13355938164705535475786) (lf 3449251)) (node (lf 93469629776035) (lf 1646665) (lf 1153052362061512880) (lf 16643981319)) (node (lf 129205167022243) (lf 14027448521) (lf 3195149) (lf 16912957498)))) (node (node (node (node (lf 1597587) (lf 16913186902) (lf 1597587) (lf 1597587)) (lf 8707709976289488486564) (lf 14832803989) (lf 3424537)) (node (lf 1220755) (lf 136901614297257) (lf 23622975520) (lf 3539287)) (node (lf 10478020867438799962132) (lf 1441185969377509408) (lf 16980484269) (lf 11274616837)) (node (lf 100616656707747) (lf 58829979607107) (lf 141304224653501) (lf 2064401))) (node (node (node (lf 1122439) (lf 17047715966) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 119311441764553) (lf 3457325)) (node (lf 30238247673875) (lf 105016045559963) (lf 61029808365639) (lf 3539301)) (node (lf 4228112407) (lf 5167980613) (lf 17114718439) (lf 15704342533)) (node (lf 26940786663433) (lf 14832738507) (lf 140754603065566) (lf 100066832859176))) (node (node (lf 1679517) (lf 12617973924) (lf 190221619118106) (lf 3350935)) (node (lf 7896026202252887867526) (lf 16980091053) (lf 15638257865) (lf 3342703)) (node (lf 270365) (lf 98530627489893313900199942) (lf 17248936169) (lf 12482723847)) (node (lf 58827026571307) (lf 13893198023) (lf 3260675) (lf 126456051843126))) (node (node (lf 270353) (lf 104465886920854) (lf 1135028616763637916) (lf 3342667)) (node (lf 50031738724379) (lf 140200551866543) (lf 131407546245323) (lf 3187075)) (node (lf 3020234789) (lf 1477220814650114056) (lf 2039929) (lf 17046683655)) (node (lf 1417261) (lf 1794261) (lf 3326221) (lf 119860189937736)))) (node (node (node (node (lf 73733) (lf 136354072559706) (lf 73733) (lf 73733)) (lf 7449485359) (lf 1761367) (lf 3162395)) (node (lf 1220629) (lf 16711622809) (lf 811075) (lf 3490139)) (node (lf 10805813397) (lf 5033730115) (lf 61030076833871) (lf 12482723845)) (node (lf 127005875314855) (lf 129207314784459) (lf 140754468831420) (lf 92369177608216))) (node (node (lf 40134926082057) (lf 3288703017) (lf 119311441666201) (lf 3277107)) (node (lf 47832447000599) (lf 104466222637210) (lf 13208364209366475784230) (lf 3457383)) (node (lf 10671579287) (lf 117111747322053) (lf 17114718383) (lf 2064389)) (node (lf 10920724719606218145800) (lf 15906513101) (lf 140203706269886) (lf 117659019165736))) (node (node (lf 1302673) (lf 103366442385556) (lf 122610379350219) (lf 3522881)) (node (lf 18143619768329) (lf 4228341815) (lf 128108608430249) (lf 3424627)) (node (lf 1335331) (lf 127007486189767) (lf 15906709713) (lf 14227767303)) (node (lf 10994736874783114616866) (lf 16040714439) (lf 3449251) (lf 139650191573046))) (node (node (lf 1319057) (lf 8120639543) (lf 122610245099679) (lf 3342673)) (node (lf 10404368998033204142098) (lf 860289795624386718) (lf 129758144315562) (lf 3383707)) (node (lf 11611218085) (lf 119311039013063) (lf 25233924152) (lf 11275477032)) (node (lf 4094009381) (lf 1761475) (lf 3260687) (lf 16913072200))))) (node (node (node (node (node (lf 1204357) (lf 128657088397396) (lf 1204357) (lf 1204357)) (lf 12684992683) (lf 1744981) (lf 3277077)) (node (lf 1812111379) (lf 8120639529) (lf 1144036915530088654) (lf 3490133)) (node (lf 120409073868947) (lf 4228325409) (lf 1639370194860736556) (lf 3539327)) (node (lf 30239724216359) (lf 8560226109437932765320) (lf 136904835801273) (lf 14228267092))) (node (node (node (lf 1220741) (lf 16913317990) (lf 1220741) (lf 1220741)) (lf 11879702695) (lf 188022327394326) (lf 3522845)) (node (lf 10268876947) (lf 34638576115755) (lf 7315431461) (lf 3473761)) (node (lf 14832607389) (lf 13624729795) (lf 69826438291503) (lf 14228168788)) (node (lf 6715398561535624495238) (lf 1053962173263995074) (lf 210015244632126) (lf 117657945423896))) (node (node (lf 9887797121271134814212) (lf 3691405347) (lf 136903761928345) (lf 3506487)) (node (lf 100615582834835) (lf 4094124061) (lf 130857454854342) (lf 3457387)) (node (lf 14966841503) (lf 47833655337027) (lf 140203773485231) (lf 1187975)) (node (lf 6789194545579406164104) (lf 5436465227) (lf 141304291885304) (lf 16912810024))) (node (node (lf 1695879) (lf 11437260579666835947542) (lf 999920078253801626) (lf 3408201)) (node (lf 119309428007061) (lf 8523341871) (lf 1117020816129196200) (lf 3375481)) (node (lf 11208532131) (lf 7896134315035445444742) (lf 1153052362330144944) (lf 15435874311)) (node (lf 102816082649251) (lf 5436448841) (lf 3178761) (lf 126456320278586)))) (node (node (node (node (lf 1335431) (lf 126458199326806) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 186922681532436) (lf 3277079)) (node (lf 3422773267) (lf 12416639129) (lf 2883664) (lf 3424599)) (node (lf 1946378261) (lf 1441185969646010416) (lf 139104127639757) (lf 1089553)) (node (lf 56628540203047) (lf 1663051) (lf 136904768684216) (lf 15704662122))) (node (node (node (lf 188423) (lf 139653681234026) (lf 188423) (lf 188423)) (lf 12819226795) (lf 14967038103) (lf 3424553)) (node (lf 14295474325) (lf 11584834534455804051498) (lf 1603340847549022244) (lf 3391845)) (node (lf 4228128799) (lf 4899512387) (lf 17114718443) (lf 14630821978)) (node (lf 1384489) (lf 5436448837) (lf 141304358887615) (lf 136349643374616))) (node (node (lf 1417349) (lf 11289668611578869858322) (lf 1794139) (lf 3522875)) (node (lf 118209782145171) (lf 16980091067) (lf 1071984270166769830) (lf 3211631)) (node (lf 270367) (lf 56630151012419) (lf 16040960233) (lf 11275395112)) (node (lf 8560118009301034107016) (lf 7449731147) (lf 3219847) (lf 116560447045686))) (node (node (lf 927837191354318982) (lf 104465954168998) (lf 139103053717709) (lf 3195211)) (node (lf 7969822190145161576584) (lf 105015911309487) (lf 13355938164705535475754) (lf 3473785)) (node (lf 1351717) (lf 44535120453701) (lf 1153051262549885104) (lf 16644104312)) (node (lf 837765199746654370) (lf 14027432137) (lf 3244301) (lf 139650460008506)))) (node (node (node (node (lf 1597603) (lf 139652339056726) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 14295802005) (lf 3473689)) (node (lf 10403111059) (lf 136901614297241) (lf 23622975520) (lf 3359067)) (node (lf 10537361557) (lf 1441184869865881632) (lf 1135037413930401964) (lf 11275378728)) (node (lf 127004935774371) (lf 12175256455500821782594) (lf 141304224522429) (lf 2064529))) (node (node (lf 1237127) (lf 16040583343) (lf 136903762043093) (lf 3211569)) (node (lf 47830433718291) (lf 103916399583387) (lf 61029808136231) (lf 3359079)) (node (lf 10805829783) (lf 5704851525) (lf 16040911055) (lf 15704563818)) (node (lf 26940786647049) (lf 15906480331) (lf 140754603065534) (lf 102265856147496))) (node (node (lf 1679533) (lf 12617973908) (lf 190221619118106) (lf 3375425)) (node (lf 7896026205551422750854) (lf 16980091037) (lf 15638257833) (lf 3482023)) (node (lf 270361) (lf 98531217785703672605851654) (lf 17248936145) (lf 12483354682)) (node (lf 58827831877675) (lf 14966972619) (lf 3326211) (lf 128655075131446))) (node (node (lf 401425) (lf 1515577) (lf 1135028616360984732) (lf 3178833)) (node (lf 50031738740763) (lf 140200551866527) (lf 130857723322570) (lf 3219847)) (node (lf 10773096719422698307588) (lf 1477224663142154248) (lf 3080313) (lf 17046757502)) (node (lf 3288703019) (lf 1745091) (lf 3162383) (lf 126457259802696)))) (node (node (node (node (lf 172037) (lf 16913219674) (lf 172037) (lf 172037)) (lf 4228243495) (lf 22951944262) (lf 3195163)) (node (lf 46730922074131) (lf 136901614182553) (lf 811043) (lf 3318163)) (node (lf 12684894365) (lf 5033746499) (lf 61030076833839) (lf 12483338298)) (node (lf 100617059360931) (lf 129207314800843) (lf 140754468700348) (lf 100065759117336))) (node (node (lf 79791760533807327459983364) (lf 11215841098488869093392) (lf 136903762043033) (lf 3359031)) (node (lf 47832446984211) (lf 103366643761306) (lf 1612345298024710182) (lf 3506535)) (node (lf 12819095707) (lf 954873085387358340) (lf 140203773485287) (lf 2064517)) (node (lf 10920724719606218129416) (lf 14832738501) (lf 141304359002361) (lf 119858042454056))) (node (node (lf 1433745) (lf 1499191) (lf 14832853195) (lf 3547567)) (node (lf 10330428900450345598996) (lf 4228341807) (lf 16712016073) (lf 3473779)) (node (lf 2617548835) (lf 127008023060679) (lf 17248919761) (lf 14228185172)) (node (lf 129204361732267) (lf 16040845519) (lf 3482023) (lf 109963645616186))) (node (node (lf 1450129) (lf 31339772715033) (lf 140202699612367) (lf 3375445)) (node (lf 102815008792731) (lf 1144019321196298414) (lf 130857655943338) (lf 3408255)) (node (lf 774711505958748292) (lf 128106595147913) (lf 25233924152) (lf 12215001142)) (node (lf 7315234853) (lf 1761427) (lf 3293455) (lf 139651399532616))))) (node (node (node (node (node (lf 1335429) (lf 136353669906516) (lf 1335429) (lf 1335429)) (lf 15906218155) (lf 22817710148) (lf 3326229)) (node (lf 3422724115) (lf 8120639513) (lf 1004422578034032798) (lf 3539285)) (node (lf 837756402579759250) (lf 4228259873) (lf 16980484331) (lf 1089543)) (node (lf 56628003282983) (lf 8560262138234951729288) (lf 140754200363224) (lf 14362484822))) (node (node (node (lf 1351813) (lf 139653412798566) (lf 1351813) (lf 1351813)) (lf 12819243183) (lf 14967054551) (lf 3309861)) (node (lf 14295408787) (lf 34638576115739) (lf 195720318304324) (lf 3490145)) (node (lf 8117414157133615939732) (lf 1630403) (lf 13503516619794991923246) (lf 14362001413)) (node (lf 8486285992611741450374) (lf 1679437) (lf 25636626494) (lf 119856968712216))) (node (node (lf 1286289) (lf 3691405331) (lf 1117012018962530504) (lf 3522871)) (node (lf 100615985504407) (lf 1423171021246398492) (lf 130857454854310) (lf 3178861)) (node (lf 8191210140627843104918) (lf 47834058006599) (lf 140203773452495) (lf 10200743943)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 3162371) (lf 139649252048936))) (node (node (lf 1433759) (lf 11437233557518980268054) (lf 139103053766869) (lf 3457353)) (node (lf 6789122479188201341064) (lf 8523341855) (lf 1925227) (lf 3408249)) (node (lf 11476967587) (lf 8486430125394151096454) (lf 1071986469257216176) (lf 15436144742)) (node (lf 129204361715875) (lf 12396576851988690042896) (lf 3227913) (lf 128655343566906)))) (node (node (node (node (lf 1597575) (lf 128657222615126) (lf 1597575) (lf 1597575)) (lf 15906218149) (lf 14832836821) (lf 3375385)) (node (lf 10134659219) (lf 16711622839) (lf 2883616) (lf 3473751)) (node (lf 2214830101) (lf 1441185969646010400) (lf 139104127639725) (lf 1187973)) (node (lf 88858040197222780681601030) (lf 58829979623499) (lf 1153058409375531192) (lf 16643981329))) (node (node (node (lf 319495) (lf 16913465464) (lf 319495) (lf 319495)) (lf 16040452267) (lf 122609976533143) (lf 3457321)) (node (lf 7822122132367603810436) (lf 11584834534455804051482) (lf 195720318058532) (lf 3424613)) (node (lf 2080595991) (lf 46734412128323) (lf 16040943823) (lf 15435874309)) (node (lf 26940786663461) (lf 7315529805) (lf 141304358756543) (lf 16912678936))) (node (node (lf 1679493) (lf 12685090981) (lf 23220412490) (lf 3277117)) (node (lf 118209782210711) (lf 139100906021037) (lf 130857387475110) (lf 3285391)) (node (lf 2214830105) (lf 56630687883331) (lf 17248936173) (lf 12214255623)) (node (lf 1400875) (lf 7449731143) (lf 3227907) (lf 117659958689846))) (node (node (lf 1187857) (lf 104465954168982) (lf 139103053717661) (lf 3244363)) (node (lf 7969822190145161560200) (lf 105015911309471) (lf 13355929156955920744490) (lf 3506553)) (node (lf 2751766563) (lf 40136939708425) (lf 811059) (lf 2064391)) (node (lf 1053937981860438178) (lf 941365585509941392) (lf 3260685) (lf 116561655005256)))) (node (node (node (node (lf 873787397950718084) (lf 126458467762266) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719403) (lf 121510599237781) (lf 3490073)) (node (lf 1237139) (lf 12416524441) (lf 843875) (lf 3391835)) (node (lf 12684861595) (lf 1597507) (lf 1957999) (lf 12214255621)) (node (lf 100617059377319) (lf 12175328513094859710530) (lf 139104127525053) (lf 17046683665))) (node (node (lf 1368199) (lf 1450033) (lf 119311441764505) (lf 3244337)) (node (lf 30238650343447) (lf 105015911211163) (lf 1612349146651181126) (lf 3408231)) (node (lf 12819112095) (lf 5704884293) (lf 16040911023) (lf 16643981317)) (node (lf 10920724719606218145828) (lf 14027432133) (lf 140754602934462) (lf 109962437656616))) (node (node (lf 918828892453732484) (lf 12349374612) (lf 190221619118106) (lf 3408193)) (node (lf 1253401) (lf 1135011022429847708) (lf 136904835915977) (lf 3359091)) (node (lf 88521290514576) (lf 127007083520195) (lf 17248936113) (lf 13422362631)) (node (lf 58827831894059) (lf 16040714443) (lf 3350935) (lf 136351656640566))) (node (node (lf 663569) (lf 3825655849) (lf 122610245099727) (lf 3211601)) (node (lf 50031738707987) (lf 140200551833775) (lf 130857723322538) (lf 3416479)) (node (lf 11342749859) (lf 1477224663142137864) (lf 25233924152) (lf 10201735192)) (node (lf 3288703013) (lf 1745043) (lf 3211535) (lf 128656283091016)))) (node (node (node (node (lf 303109) (lf 139652607492186) (lf 303109) (lf 303109)) (lf 7449468967) (lf 22951944214) (lf 3244315)) (node (lf 46731190509587) (lf 1116994424628641944) (lf 7181492323) (lf 3375457)) (node (lf 14832378013) (lf 13356277955) (lf 69826438324303) (lf 13422362629)) (node (lf 127005338427555) (lf 129207314768067) (lf 139104060407996) (lf 102264782405656))) (node (node (lf 110512261243017) (lf 11879686313) (lf 136903762026697) (lf 3408183)) (node (lf 47832447049751) (lf 104466155389082) (lf 131407277777063) (lf 3539303)) (node (lf 14966579355) (lf 954875284410613892) (lf 131407411994831) (lf 17046683653)) (node (lf 92919941079177) (lf 15906611405) (lf 17249067261) (lf 126455112319016))) (node (node (lf 1695889) (lf 34638307680279) (lf 14832853147) (lf 3211591)) (node (lf 10330428900450345598984) (lf 4228341791) (lf 16712016041) (lf 3506547)) (node (lf 3422855203) (lf 127007486173379) (lf 17248886993) (lf 14362001415)) (node (lf 102815948431523) (lf 8781650092566125297862) (lf 3514795) (lf 116560715481146))) (node (node (lf 1712273) (lf 66524279136297) (lf 140202699612319) (lf 3391829)) (node (lf 120409073885339) (lf 1144019321196298398) (lf 1941613) (lf 3441023)) (node (lf 1368103) (lf 128107132035269) (lf 25233924152) (lf 12482723857)) (node (lf 7315365933) (lf 1794243) (lf 3326223) (lf 117661971955796))))) (node (node (node (node (node (lf 1597573) (lf 16913170516) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 22817710100) (lf 3162391)) (node (lf 1812127763) (lf 66524279021593) (lf 1144036915530088606) (lf 3359063)) (node (lf 981871590655615122) (lf 4094107681) (lf 15906726093) (lf 1106053)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 140754200363192) (lf 15436226662))) (node (node (node (lf 1613957) (lf 136355146301546) (lf 1613957) (lf 1613957)) (lf 16040468655) (lf 14564384919) (lf 3227943)) (node (lf 10537345173) (lf 32439015923739) (lf 195720318304292) (lf 3514795)) (node (lf 1302559) (lf 1663171) (lf 13503584176538181550126) (lf 14362386518)) (node (lf 8486322024707362447494) (lf 5167996997) (lf 210015244632126) (lf 126454038577176))) (node (node (lf 1417361) (lf 3959840803) (lf 977398781112287384) (lf 3391803)) (node (lf 118208171548823) (lf 12685107373) (lf 1071984270166769830) (lf 3309933)) (node (lf 1318945) (lf 56630687899719) (lf 140203773452463) (lf 10201653272)) (node (lf 8560118005452542083208) (lf 7449747535) (lf 3187075) (lf 102266795671606))) (node (node (lf 1695903) (lf 11437260579666835849238) (lf 139103053766861) (lf 3490121)) (node (lf 7969714099905612644488) (lf 69823216705591) (lf 61030211084363) (lf 3424633)) (node (lf 11476983971) (lf 8486466157489704943750) (lf 1153052362329948336) (lf 15704580202)) (node (lf 129205167055019) (lf 114912858317001) (lf 3178765) (lf 136351925076026)))) (node (node (node (node (lf 1335443) (lf 136353804124246) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 14564368533) (lf 3408153)) (node (lf 10403094675) (lf 101717107875993) (lf 23622975520) (lf 3490135)) (node (lf 4093878293) (lf 1441185969645944864) (lf 16980484301) (lf 10201636888)) (node (lf 88859811084653856798556166) (lf 58829979639883) (lf 141304224653533) (lf 16644186232))) (node (node (node (lf 581639) (lf 139654620758136) (lf 581639) (lf 581639)) (lf 12819226791) (lf 999917878962077846) (lf 3260715)) (node (lf 1237015) (lf 11584834534455803985946) (lf 1892455) (lf 3457381)) (node (lf 4228112411) (lf 5704818755) (lf 16040943791) (lf 15436128358)) (node (lf 22542605918217) (lf 13758980293) (lf 140203773386943) (lf 139648178307096))) (node (node (lf 1417373) (lf 12685090965) (lf 23220412442) (lf 3309887)) (node (lf 7895918115861830975622) (lf 139100906021021) (lf 16712016103) (lf 3309935)) (node (lf 2214830105) (lf 56630687948871) (lf 16040960209) (lf 12214919222)) (node (lf 32438747504683) (lf 14966989007) (lf 3252619) (lf 119858981978166))) (node (node (lf 139273) (lf 101167352037526) (lf 995415378645057692) (lf 3260747)) (node (lf 1269787) (lf 140200551866551) (lf 13355938164155175485482) (lf 3539321)) (node (lf 3020202019) (lf 1477224663142154308) (lf 24831082546) (lf 2064519)) (node (lf 1053944579064430763) (lf 1761493) (lf 3293453) (lf 117661166649416)))) (node (node (node (node (lf 1089541) (lf 128657491050586) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 990910679573102740) (lf 3522841)) (node (lf 1269907) (lf 16711622825) (lf 876643) (lf 3440987)) (node (lf 14832345243) (lf 4765294659) (lf 69826438324327) (lf 12214902838)) (node (lf 127005338443943) (lf 129206375243971) (lf 140754468831452) (lf 17046839422))) (node (node (lf 1630343) (lf 3288719401) (lf 136903762043081) (lf 3227955)) (node (lf 47830836387863) (lf 104466222637226) (lf 1612349146651181094) (lf 3424615)) (node (lf 14966595743) (lf 117111478853827) (lf 17114718415) (lf 16644087928)) (node (lf 10920724715757726105608) (lf 14832771277) (lf 1153061708313116862) (lf 116559507521576))) (node (node (lf 9961593105864873607174) (lf 12617810068) (lf 14967087323) (lf 3440961)) (node (lf 18143619768341) (lf 1564735) (lf 136904835915945) (lf 3391859)) (node (lf 88521156264080) (lf 118211393167559) (lf 17248919785) (lf 13422878792)) (node (lf 58827831861283) (lf 14966972615) (lf 3416479) (lf 16912924726))) (node (node (lf 1187977) (lf 3825655833) (lf 140202699612375) (lf 3244369)) (node (lf 10404224882845128286226) (lf 140200551833759) (lf 1071986469458493610) (lf 3359103)) (node (lf 11611185315) (lf 128106595147973) (lf 25233924152) (lf 11274616849)) (node (lf 7315267629) (lf 1794263) (lf 3244303) (lf 136352864600136)))) (node (node (node (node (lf 565253) (lf 128658296356966) (lf 565253) (lf 565253)) (lf 7449600047) (lf 188022327394326) (lf 3277083)) (node (lf 46731190542357) (lf 1531963) (lf 7181459491) (lf 3408225)) (node (lf 12684861589) (lf 13624713411) (lf 69826438324271) (lf 13422862408)) (node (lf 127005875298467) (lf 981897982156300482) (lf 2089087) (lf 109961363914776))) (node (node (lf 6198790635083801870468) (lf 797232803100295312) (lf 119311307448473) (lf 3424567)) (node (lf 84022336846697872777953286) (lf 1548349) (lf 128108608413863) (lf 3359083)) (node (lf 12819095703) (lf 954875284611965060) (lf 131407411994799) (lf 17046741118)) (node (lf 128104447402121) (lf 8707854109071898132676) (lf 17249067257) (lf 128654135607336))) (node (node (lf 1302663) (lf 30239992635415) (lf 121510733373595) (lf 3342663)) (node (lf 10330428900450345582600) (lf 8523341883) (lf 15638012073) (lf 3539315)) (node (lf 2886000675) (lf 127008023044291) (lf 17248690353) (lf 14362402902)) (node (lf 129204227498147) (lf 1712209) (lf 3547567) (lf 117660227125306))) (node (node (lf 1204243) (lf 66524279136281) (lf 140202699579599) (lf 3424597)) (node (lf 102815008776339) (lf 1144019321196232862) (lf 7315742797) (lf 3473791)) (node (lf 30239321546787) (lf 8560262142083443769540) (lf 141303956185305) (lf 12483436602)) (node (lf 90673421238059478307651620) (lf 1794195) (lf 3195157) (lf 119860995244116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x952419c2830f61 0x9e42bd48358152 0x20de0c984c88af7 0x20e61fc83fb0029) (w 0x15d436a86f90dc5 0x17d402b483b8ade 0x172437985f4907b 0x62c41fc00100ae)) (q (w 0x142c02a48418312 0x1bc4339450b8a1a 0x178437185729087 0x17ca423c687108b) (w 0x1be431d48439086 0x179a425c6e31093 0x402185c50de2 0x213e1ce84f8909b))) (q (q (w 0x17a22e2c5c50001 0x17d42f4c0430b96 0x83c1d980548beb 0x152428c4f509f6) (w 0x178433d485388ce 0x98a42bc68710ab 0x176c35748598172 0xf7242ec4a510b7)) (q (w 0x12042dc485f8682 0x264203486185e6 0x219636986b890c7 0x98425b88678c82) (w 0x2f405d884090d3 0x1aac37a86e490d7 0x21be2de85b090db 0xbc403548718a6e)))) (q (q (q (w 0x78c15e487385e6 0x21de24b84ee90eb 0x1aa43cc5bf0b61 0x1be435f487b8466) (w 0x21f629484fa8d7f 0x21fe0c984d70991 0x21ea440c1e909f5 0x1264000487b87b2)) (q (w 0x129a2e5c5cb0b92 0xccc2544883892a 0x221e1dd8054910b 0x18ba444c6f90d65) (w 0x9ba317c61f0d9a 0x14c42b4488b851a 0x223e1a7841a911b 0x1a2c448c6e90df9))) (q (q (w 0x176c375857c9127 0x199e2ee8666912b 0x2254316489786e2 0x134429884ca912b) (w 0x226e371857c9133 0x1b84313489d8bc2 0x227e24a84a88c4f 0x15e437285d70d56)) (q (w 0x15e2450c01f003a 0x222437148a390da 0x229e37c86f6914b 0xa5c2c548a98dc6) (w 0x22b637a867c9157 0x1b4c34048af8cc6 0x22ce20488b18d5e 0x178445ac6d50add))))) (q (q (q (q (w 0x1a0e2ee8682916f 0x15da45cc28904dd 0x14e403548bb9152 0x1b942bb48bd8902) (w 0x6da45fc67d0bae 0x175c35a4895912a 0x7c00d84089183 0x231629885b29187)) (q (w 0x18b2463c1b70e21 0xa3413648c98bb6 0xd1c0cc872c9197 0xae2466c3710e22) (w 0x1bdc2d248cf8596 0xf342d048d18bc2 0x22a42d248d38836 0x186a46bc57711ab))) (q (q (w 0xfbc390461b8de6 0x19f400f801b0812 0x6406f860f0bae 0x1c5413b81530036) (w 0x1b9c374865691b3 0x1866378861891b7 0x161246ec5d90dcd 0x236439248df89b6)) (q (w 0x238644885a291b3 0x1bb4471c6a70c29 0x152472c57701be 0x1bd435548e78a22) (w 0x23ae45d85a091d3 0x23b62ee86ed0aed 0x138446348ef8c2a 0x1682463c01d0032)))) (q (q (q (w 0xa342c448f1878e 0x23d61a084b491e7 0x123247bc4cf0b09 0x37c30885d90d42) (w 0x1bda47cc01b0032 0x1c842d2840b10aa 0x215600f801b07de 0x23ee39e85bb0e71)) (q (w 0x1764350485590aa 0x1c4426e858691fb 0x1aa47fc2730502 0x215447f4901845e) (w 0x1cd4392815311f2 0x16cc45e85b490ab 0x1684453869c917b 0x23fe16b88ca91f3))) (q (q (w 0x2364057873510aa 0x23660cc88b890ab 0x239600d801911c9 0x168c481c8450ded) (w 0x239614288e4920b 0x2392483c35b0985 0x16c242ac85502a6 0x242e23f89098a8a)) (q (w 0xae247dc5a511f5 0x233438e490d85de 0x5f42c388c7036e 0x7400c888b051a) (w 0x66426248c7803e 0x199447d88c6919b 0x17842ed86f70c5a 0x6406f860d0c26)))))) (q (q (q (q (q (w 0xd1c20d46138036 0x178434e848c8c5b 0x169447dc6f7118f 0x244624a84ba921f) (w 0x1384396871d068e 0x12d2489c17d0332 0x54c4874915892a 0xd1c44b86ba921f)) (q (w 0x1cb4270871d1226 0x1c4444581990b0e 0x9cc00f80190502 0x184c487873d0b7e) (w 0x2e438a8153015e 0x1c5405788ff10aa 0x239a309c8550172 0x7444f47118a1e))) (q (q (w 0x239439a4715803e 0x2212309c1530c26 0x1aa425448559166 0x225e2d186f70bc2) (w 0x227e0a1822f05fd 0x1682315c6e90c55 0x1acc48848b38a42 0x37a44dc89b0bc2)) (q (w 0xa342c548e582a6 0x19f437a869e91cf 0x15c2ea85fc91ff 0x17f628780548bab) (w 0x1274487c3470969 0xb4c16885fc9227 0x168c2ed86fe8bfb 0x222435449178d5e)))) (q (q (q (w 0x246e37c86869233 0x106a345c6e90d15 0x247e2d2891d9126 0xb842d24921868e) (w 0x249629588789247 0x162a48cc9190975 0x1a1c20d49278876 0x9ba495c5e11253)) (q (w 0x1abc254492d82fa 0x161a497c6810bb6 0xa642c449318532 0x24d60be84c49267) (w 0x1b9249bc2e10b45 0x8641884939915a 0x24f617385a49277 0x130a49fc3410999))) (q (q (w 0x1b4c33249418a66 0x250e48185a48ccb 0x25162eb86e50ae5 0x9ba4a3c4090cfa) (w 0x21b42b949498322 0x253628a85a09297 0x130a4a7c4d10989 0x11a4429495186b2)) (q (w 0x204c219880890a7 0x255601c80de92a7 0x12403e85130ad5 0x14d42b44957808e) (w 0xeee1dd833c92b3 0x13124a0c3611281 0x7224adc535033a 0x14a4413495d8332))))) (q (q (q (q (w 0x257e24a84971042 0x166c2cc846d0e21 0x58c134825492c3 0xc7c1d7833c84d3) (w 0xebe3788668863f 0x3d41c8838d1099 0x75c227844d01e2 0x1a6c36741d783a6)) (q (w 0x19a602b85250bf6 0x1294367c8b10809 0x1a0c20349638666 0x171c2e249658dda) (w 0x259e19984a48b8b 0x6643bd49698f02 0x12d43c3496b8392 0x10a4b6c4970a62))) (q (q (w 0x1364261496f8bce 0x1ec2de888c92e3 0x54c06d488d80fa 0x25d62de85b292e7) (w 0x4c1b349778a2a 0x1e3c14884370352 0x1acc2f086e30af2 0x5f41a082730972)) (q (w 0x7141c181cb0a2a 0x16c3a184df0ad2 0x1f403d807700ba 0xa5c0e544b9895e) (w 0x1ec03b84dd12f3 0x25f60a980dc92f7 0xd1c4bfc3ef0f09 0x95a4c1c4b51303)))) (q (q (q (w 0xbe4165859b082a 0x1e5a4c2c05b00b2 0xa244c2851712ee 0x14542b3851302d6) (w 0x1ec02480471306 0x1b8c2f086b300fa 0x1e0c4bd878f0af2 0xca425c87810666)) (q (w 0x25de3c5849702d6 0x10d43ba81530921 0x12ec1a3836b0f0a 0x1a844bb81c302fa) (w 0x1b9c2f085d90d66 0x1ec03b85790dc6 0xccc3c1897b0f1e 0x5ac19484b90f02))) (q (q (w 0x1dd24bbc78b092e 0x260e1398285106a 0x211625b88450d65 0x25ec3c7898312ed) (w 0x12e43c083330f06 0x1e2c24b84a50652 0x1dfa25cc6ab02d6 0xa24165877b0482)) (q (w 0x25de36b84970ade 0x25dc0e1817d1089 0x145426e878f0b32 0x13f42b3856b0f26) (w 0x1f403d80770972 0x12e60b5878b092e 0x1e5c422c5bd0f25 0x1acc25b851712ef))))))) (q (q (q (q (q (q (w 0x1e3c2b986e30bc2 0x70c0e5817d0afe 0x70e24b807b00ee 0x1dec4bb8517126d) (w 0x1b8c2f086f70512 0x70c2c0878f0ae6 0xea41c941c38f16 0x12e21d4c4ef09d6)) (q (w 0x12120e1c16b0386 0x7d418944b988ca 0x144c2b244ef83f2 0x1240238531111a) (w 0x1e5a4bdc07d00f6 0x107a4c1c97b1246 0x1bdc4c149858172 0x1dec2be86e30bc2))) (q (q (w 0x7140e5819904e6 0x1e1c03d807709a6 0x107a4c1c16b0386 0x7d418549878682) (w 0x17d402b498983f2 0x17224c5c1510beb 0xb5c13845c98de6 0x1e041998782931b)) (q (w 0x25e24c7c4370866 0x1e1c4c1878f09ae 0x5ac03d80770386 0x25e62cb87928387) (w 0xb2c17f85bb0b2d 0x15ba4c1c05b00b2 0xb2c3bf89918482 0x26562e085969327)))) (q (q (q (w 0x10724cbc40f04a9 0x37430685e10d0e 0xa343bd80b902a6 0x1dd401c899704e6) (w 0x5ac19987830882 0x263c3c281c30ef2 0x26c04f884c932f 0x26663a0870900da)) (q (w 0x1dd419a832f080e 0x1e0421e84430f06 0x5b40b8867d132e 0x15aa4cbc1c30ef2) (w 0x266e03e807b09fa 0x125c2c08583094a 0x26412a499d8f16 0x9524d0c409133f))) (q (q (w 0x13f43c98995082a 0x268e3c58497094a 0x183631d86f90c19 0x18ee26785c10b0d) (w 0x26744d089a30f05 0x1aac33e816b132e 0xc4c0d980de932f 0x17642ee86570c2a)) (q (w 0x54c2be86e70dda 0xcd4252499d850e 0x26724d1c49709fe 0x9444d2c2bf133e) (w 0xafc4ce49a782d6 0x265c4d3878e933b 0x26824d3c1c30ef2 0x10d43c087830666))))) (q (q (q (q (w 0x5ac4d387750872 0x259c3c149a18cfa 0x269e21c84350f02 0x15f24d4c1870975) (w 0xf8424949ab84e6 0x173c2fb8057135b 0x4c411b80c10c12 0x95c15f830d0626)) (q (w 0x37c06e80990102 0x1d04036825b02a6 0x185414e803904e6 0x17642ee86570d42) (w 0x1e044d586e70dda 0x1e143bc878f0862 0x181c06044318eea 0xb740d985c701ba))) (q (q (w 0x10c18683130bce 0x27c3bf815304b6 0x2674165829d0136 0x195c30a8257057e) (w 0x1b9c37685d90bba 0x1d04384806d1356 0x1e0c4d1877504e6 0x5c43c289a10862)) (q (w 0x1e3c0e1877902d6 0x171e3c586ab132e 0x171c2e7c0910159 0x268421880450e1a) (w 0x5ac0e189970f0a 0x90445a44318f26 0x1e0c25184048b8f 0x1e142188435134e)))) (q (q (q (w 0x1aac33e878b092e 0x95c4c9877a8863 0x1e4c071c0e30516 0x1124203809904aa) (w 0x125c3c1841902d6 0x10c436b867d0f16 0x26943c74431932e 0x10c441a8775132e)) (q (w 0x17760b581c30ef2 0x179e05c82d904c5 0x17760b585dd04a1 0x5ac12b840f0861) (w 0x10c60548256881f 0x125c3c9816b01c5 0x181e25b878681c7 0x16f42d985150a62))) (q (q (w 0xb5c16f81ad0f2e 0x1dfc0a9830d0626 0x1acc24b87930596 0x176432b86e30bc2) (w 0xafc13985790dce 0x177420780e30eea 0x70c3bc89970f1e 0x12da071c78b0dae)) (q (w 0x251407141c38a2e 0x1dc14881ca881f 0x13740e545dd80f6 0x98a30ac07b00ee) (w 0xb2c4ab48358482 0x37c45ac09904ae 0x10dc3c081530072 0x9cc307816b00f6)))))) (q (q (q (q (q (w 0xa5c3bc85830b02 0x103c3c782990eea 0x25ca4a2c0e30bae 0x25143c280b9116a) (w 0x9cc307816b00f6 0xa343bd85830b02 0x38c2eb82990eea 0x132245ac40f0f1e)) (q (w 0x263c3c083710682 0x61c3c28787086e 0x98405c817d035e 0x1dfc16c824104c6) (w 0x1de43bd8775116a 0x160c14b828d0532 0x175c331863d04e6 0x22d6207878f01c6))) (q (q (w 0x37a4a2c16b04a9 0x1dd40a980390502 0x255e21b843b0f02 0xa0406f81b30611) (w 0xafc13682d702a6 0x2bc05c82510ef6 0x1e140b5828112e6 0x1de44a2809912ae)) (q (w 0x145425e86068367 0x5f42c985670b0e 0x222c13682d51306 0x12943bd825109fa) (w 0x176c36a86af1322 0x102433d86810bc2 0x3843c187810666 0x6cc3ba84410886)))) (q (q (q (w 0x1143bf89450132 0x185403e807b008e 0x1e4a070c49702d6 0x22d407082510596) (w 0x195435a840f0f1e 0x5ac07185d70c1e 0x1ab425340e18f16 0x145c25a40e38bb2)) (q (w 0x93e12785868367 0x61c057888b0ef5 0x5f426e87790842 0x1e1a184c3470976) (w 0x136c3c08309099e 0x1aa42f086870d66 0x1e2c24b824f094e 0x93e3c985c101c2))) (q (q (w 0x173a184c5df0cb1 0x13f44ca840f882a 0x1143868793049e 0x10cc2e7424f81aa) (w 0x114386824f0f0a 0xa142bc424f81aa 0x1aac2eb86e50b9f 0x3843c58497094e)) (q (w 0x165a2efc24f0f1e 0x54c18646078b7a 0xa1430ac2df0c1f 0x105420387828cab) (w 0x195c32a87970c0e 0x1b9c2eb85d90cfa 0xb2c3bf85cf0dca 0x1e3c2ef84fd0f26))))) (q (q (q (q (w 0x93e04c82bf049e 0x1e4a2efc5bd0b31 0x195612784fd0b32 0x112232cc2df0b49) (w 0x167420a846f07ee 0x13f43c986550b82 0x93c06a8049008a 0x1e2c24b84a6882b)) (q (w 0x10564a5841501c2 0x105620a85c10f1d 0x166a32ac917094d 0x1054022870d081e) (w 0x1322127c0d5049e 0x67c266440f833e 0x1abe4a584a6882b 0x25aa36ac78b092e))) (q (q (w 0x1ec03b827304fe 0x245e4878786916b 0x161a4a2c1490921 0x93c3c94957852e) (w 0x176433f8406849f 0x25964b2857292d7 0x1dd405480990f06 0x22124b9c78f049e)) (q (w 0xccc42a494b9296 0x1e0c4b984430f02 0x26412787750152 0x93e070878b092e) (w 0x266c42ac5c10f25 0x1e5c4bd891692e7 0x178435986f70b42 0x15a425385150d52)))) (q (q (q (w 0x1ec2c085831336 0x3843c5849700fa 0x24a61a38928922f 0x1ae42ed868d0835) (w 0x13f42b3851512da 0x24a42f086a91106 0x161c2678787068e 0x1e2c03e807b0b7e)) (q (w 0x159a2edc91701c2 0x25cc2bf84cf0a92 0x1ec02e805b09fa 0xb5c2d2457f80fa) (w 0x2bc05c877b04da 0x178434386f7083a 0x1e5c2bf84a70d52 0x1e2c24b89170bb6))) (q (q (w 0x15fe220877501c2 0x1ec03b829112b9 0x245e19984048bb7 0x133c3c089290f0d) (w 0x24a635485e109b6 0x1e04442857f0f05 0x1e2c24b892909b6 0x14542b2457f81c2)) (q (w 0x11c2e085a10a26 0x11e03e807b0092 0x1bdc023894d0ad1 0x25cc25386a90bc2) (w 0x38424b807d00f6 0x11e3cb878b0afe 0x10f41c183210679 0x12d41a083470f02)))))))) (q (q (q (q (q (q (q (w 0x25ec2b487870a2a 0x1dc024870d0b7e 0x1acc023807d00f6 0x25cc25386a90bc2) (w 0x1e2c24b80e10afe 0x14ac28285668a27 0xbe2494c07d00f6 0x16c02c82cb11e6)) (q (w 0x23b6476868e92bb 0x254067496d883a 0x10724b9c0590e86 0xa343bd49838172) (w 0x265e04c82529327 0x1b8a4cdc8bf080d 0x115c237499d9236 0x123222bc049008a))) (q (q (w 0x231c34349a182a6 0x2e40a9841d118f 0x23f647e86e6934b 0x54c4d3c577091a) (w 0x1dd24d7c2851357 0x1dc139828501d6 0xcf41c149b180f2 0x1d0c024870d06ce)) (q (w 0x26ce03e807700ba 0xccc20d88570809 0xafc4cb4857868e 0x26d60c38778932f) (w 0x26de34486f50dad 0x190e34786a70c85 0x26e624a8189096d 0x17862f086f71245)))) (q (q (q (w 0x10124ddc5050a91 0x1ada4dec7010d06 0x1ba431f49bf8dd2 0x1b5a4e0c6fd0c7f) (w 0x12da460c4b71182 0x271624a89c3830e 0x1a724e3c9a10ee9 0x23f42b949c98bc2)) (q (w 0x17862f086e291fb 0x19f448b49cb8ae6 0x1bf42d045d78bae 0x15a22ecc6b70bb2) (w 0x1ec2e089cd899e 0x163c2b249cf80fa 0x163e03e807b0ad2 0x1e3c4e8c9030b41))) (q (q (w 0x14542b585c113a7 0x141403e807b0b1e 0x275e21d893293ab 0xa724ecc3ef08ad) (w 0x38436a49db8152 0x277605480ec8dab 0xa7412a49df8eea 0x278e05480e693c3)) (q (w 0x3244f2c29301d5 0x232a4f3c07900ee 0x27ae16b89e9815e 0x12e24f6c5c30acd) (w 0x276422b805d00b2 0x11423844578f26 0x2bc20e44b98092 0xa6422089dc93b3))))) (q (q (q (q (w 0x1e024f7c07900ee 0xfc423949f18702 0x1142388049008a 0x1a9c35244718092) (w 0xa1c45a87788d4b 0x27ce28b89d0916b 0x15f24fac5150acd 0x9fc2be49f78606)) (q (w 0x27e635089a084ff 0x1a3436986b90969 0x11ba4fdc3470836 0x10360228049081a) (w 0x9822fbc5f700ad 0x1b92435c26310d6 0x10022ebc5730bae 0x98a200c00f0026))) (q (q (w 0x9dc4c182e10c86 0xd1c48a49fd8172 0xccc45f840493ff 0x280616f85a2917f) (w 0x24e62b989390809 0x9aa4dac9b5096d 0xe40db4a0385ae 0x170425c4a05830e)) (q (w 0x168444886d8940f 0x145c3c548918ade 0x159c4e785050f0e 0x282603e807b0a2a) (w 0x26d2505c293138d 0x26ec2b549b589ba 0x1ec02d805d0b1e 0x282c2c4458f80fa)))) (q (q (q (w 0x1a742c789b50ef6 0x1bdc37486f90d6e 0x1e1c24a85a10dfa 0x281c2068a0911ee) (w 0x166237bc4b90b3e 0x16142d8854b12ba 0x281c37b87970b6a 0x12e625c840d08ae)) (q (w 0x1e2a37bc2cb05f1 0x145428b85670a0a 0x1aca4dac07d00f6 0xcdc1b346b3913a) (w 0x1d0c02e83870712 0x1a3219bc07d00ee 0x14c42d8489d90ca 0x278a503c5bd1377))) (q (q (w 0x1a1c3ba841d015e 0x1b8c37486f913f2 0x1e403b85730dce 0x25fc25c878f081a) (w 0x116022804908de 0x16c2206c3330815 0x3243bd44b98a76 0x196c32249e38eea)) (q (w 0x1141fb87848c8b 0x1846374861093f3 0x1a3c35387010b41 0x15fc4bd80469413) (w 0x1ba4356404793f2 0x1ab62e085848aff 0x11e267804708e2 0x19fa4bdc5bb0971)))))) (q (q (q (q (q (w 0x27543cb467f8dd2 0x25ec0238471099e 0x11e023845708e2 0x1dc1a0834713e1) (w 0x136c19b445780fa 0x136c42b8780866f 0x11c3c386ad12f7 0x11c4232878313f2)) (q (w 0x25ec2c746ad808a 0x17044fc80470f0e 0x11423884650f06 0x24a428986ac808f) (w 0x11c44fc85c1008e 0x35e06b8406808f 0xd9a2c7c2ef04e1 0xccc3c0838107fa))) (q (q (w 0x1d0c02e89390652 0x12bc20c807d00ee 0x24bc20246ad8f06 0x1bcc2ff80a0925f) (w 0x1c241f286750bff 0x2040a8836900da 0x35420e848b091a 0x1b9c37486a1069e)) (q (w 0x19f4203878f0ae6 0x24e437283350dea 0x111422487830ae6 0x11c20c878f0d5a) (w 0x211c4fc804508ca 0x182a356c0470f1e 0x15c05f85f90d9a 0x15cc49586e292f7)))) (q (q (q (w 0x27e4023878f0d5a 0xd4c2ff865c8d5b 0x123404083c5021a 0x1c2420d841d0916) (w 0x1a1c20380d50e82 0x1ba437c867d0d42 0x1b8c199832f0dea 0x15cc49c86e50dce)) (q (w 0x11943c180470f1e 0xe222ffc9f9008a 0xccc224878109a2 0x1dc49c85ff0652) (w 0x11943c1841900fa 0x1e3c022878713f2 0x11c4022c6ad008e 0x17fe39185fc88e3))) (q (q (w 0x17fc1f787270bf9 0x106a2fec6070b36 0x1b6a2ffc56f136e 0x1bc42f9467d90ba) (w 0x125424b881e8be7 0x118c19383a08d0f 0xe863b5806a864f 0xa343bc8a050ef5)) (q (w 0x1aac37a8629052e 0x3843ba87810956 0x9cc21d8437131e 0x152c3c385870b0a) (w 0x1e2c24b85bf0a62 0x10944ae44ab89fa 0x16cc20c89f90b36 0x24a430384ab0b62))))) (q (q (q (q (w 0x12ae2df841913f2 0x18a61f683b70b2d 0x19f42b745598ab2 0x1ed43db867d8666) (w 0x143c1f646ab8d0e 0x18a2356c5630ad2 0x10dc46f454f8a9e 0x1b9e23f88708c53)) (q (w 0x1bc629c82f10b65 0x132c42ec0351201 0x133c2d984810852 0x16fc2988a0711ee) (w 0xdc246fc6e70956 0x19f2457c405115e 0x1c7c38d87170482 0x17f427e82d30e22))) (q (q (w 0x1a1c2df86070b36 0x171e37c85c68bfb 0xccc35487db0f92 0x95c0b5892f094e) (w 0x1654287846f0242 0x8fa33ec68709fa 0x19f42ef856b05a2 0x23044c849018b7e)) (q (w 0x1ed43e488c1830e 0x24bc19987f30fb6 0x20e40f7816902d6 0x48c237804d00a6) (w 0x1454480854b0bbe 0x17f40d386870a9e 0x1ac24085b1124a 0x18a446f83f70dce)))) (q (q (q (w 0x13620c84ab0b7e 0xa04120818710d1 0x20043e587a10f6e 0x21cc16b804d0fba) (w 0x16c428a83ef05ee 0xfe41b2842f0876 0x1a1c09f85bf0c52 0x1ac240892511be)) (q (w 0x255a026c6e70956 0x16fc026836589ba 0x153e19987f0809b 0x17f637a86d70add) (w 0xb5c13086d78c7a 0x15642b385050d0e 0x12ac37386290d5a 0x13411285390b7e))) (q (q (w 0x20e613a818711be 0x1aac38882d312c1 0x20e428284fd0e26 0x1ab42ac85670482) (w 0x237c0268539044a 0x16fc25586290dce 0x258433e87dc8d57 0x1c6c38882d30b36)) (q (w 0x15642b385050d56 0x14e411282f50d5a 0x237c1fb8873009a 0x16fc25586290dce) (w 0x258433e87ca8d57 0x1c5c38882d30b36 0x15642b385050d56 0x14e411282f50d5a))))))) (q (q (q (q (q (q (w 0x237c1fb8873009a 0x16fc25586290dce 0x25844b188008cfb 0x1cbc3f9871105a6) (w 0x13f446f86870cfa 0x1ab42ac85670a0a 0x16fc25586e70c52 0x137402682250a72)) (q (w 0x13429c82250d5a 0x1b9c2df86290956 0x1b9c25585bf117a 0x16d42128584809b) (w 0xb6413044258b7e 0x18a613a82410ab3 0x152c2ef82cb0ea6 0x1ae43698641084a))) (q (q (w 0x14ac3b3849d096e 0x1d2c0c385b30a2a 0x222c3a785bf06ca 0x1343b28033006a) (w 0x5ec12b442591be 0x1c4409087070016 0x1bdc2cd85df0a22 0x1c1c4458365084a)) (q (w 0xcc01a805f00c2 0x1362df84ab009a 0xfb2212c49512c5 0x47c05643b98772) (w 0x1612255c25504a2 0x50c17f467d8b7e 0x12441e2841a8d57 0x11b423580548d5b)))) (q (q (q (w 0x1ade47086b68dcf 0x1bde2b9899d0841 0xbee17e806505f5 0xab217ec19f04e1) (w 0x9aa41cc24105ce 0x45442848698332 0x12da428c2bd056e 0x1b4c35c8873892a)) (q (w 0x11dc2dc46b98dd6 0x237e0f482b6917b 0x210e1f2884300ad 0x16e2470c5170b41) (w 0x80415b49018a76 0xf422180ea92af 0x263e0b382b692bb 0x16324c8c03d01c9))) (q (q (w 0xada2c6c4e10886 0x172400049b783ce 0x10c34d85ee8b93 0x27560a384928bdf) (w 0x12424f8c4970a49 0x8140f649f987be 0x17ce2f98056940b 0x152505c1e1056d)) (q (w 0x1b02506c5070a12 0x1b4c36146c18dea 0x5d40bc81ec8d87 0x5f44c384ca941f) (w 0x9c18f498784ce 0x5ee012817a863f 0xcf219fc027067d 0xd40d2433d804e))))) (q (q (q (q (w 0x6a601a81a8834b 0x34a0aac07902a9 0xd40d140d38066 0x69e01a81a68347) (w 0x33a068c03301a1 0xdc43d40cf8066 0x55e03c815690f7 0x8fa01fc031007d)) (q (w 0x8c056423f80f6 0xfb603e83ec815b 0xcea020c0310081 0xdc1b1433b804e) (w 0xd9e01b836686c7 0x176a1ddc0270775 0x16f449445db89ae 0x279e21d89e69253))) (q (q (w 0x2821dcc07d0771 0x1d41f240a18036 0x6600c803a87cb 0xd4201dc02f06a5) (w 0xb40c64351805e 0x63e016818e831b 0x30205fc02b017d 0x740b940c18056)) (q (w 0x8ee039823a82e7 0x16321a9c29b12b9 0x10f419b458d8536 0x21060168840866f) (w 0x22e6c5cd0001 0x174c00045d18ba2 0x174e2f680428003 0x10a2f5c5eb0085)))) (q (q (q (w 0x17e402b40438be2 0x15e2fd80568bdb 0x4422f8c6210221 0x18c40ff41118c46) (w 0x17e631b824a83ff 0x15ba125c6390495 0x1b642b745fb8db6 0x188e36e856e8c43)) (q (w 0x7fa2b7c6df0add 0x1a9c34741ff8da6 0x18de35386988c63 0x185a2f8c6a70be1) (w 0x196c32546178cb6 0x44632d81108c73 0x191a325c6f90d25 0x1bd434a46478dea))) (q (q (w 0x188637486208cb7 0x1792335c6f30cd5 0x1b8430045e58dc2 0x182637086088c03) (w 0x17e22e6c6e10b99 0x1b3433745f98dc2 0x174636685d08cdf 0x17b22e9c6cd0ba5)) (q (w 0x1a6c02b45ed8d9a 0x1816328860480af 0x10a000c6510001 0xcc00a40438ca2) (w 0x18e03180148067 0x52018c0310029 0xdc00a4035806a 0x17e02f8014806f)))))) (q (q (q (q (q (w 0x52030c0610029 0x1d8400a46518e86 0x1a4e3a980148d1f 0x5234ac74b0029) (w 0x1d1c00a46998eca 0x1a9e3ab80148d37 0x52366c7670029 0x1dac00a46d38ee6)) (q (w 0x1b6e3b780148db3 0x5236ec74f0029 0x1d7c00a46df8eb6 0x26004806a802b) (w 0x1aa005c00b00d5 0x1c1c035400d801a 0x1bc014801880d7 0xfe010803e8033))) (q (q (w 0xc2020c0210081 0x1c3432840318042 0x1ae386806a80df 0x1a4a328c72b0d1d) (w 0x1c4c34a468f8e36 0x1a5639786988d27 0x1a9a34cc70f0d35 0x1ccc366469b8e3e)) (q (w 0x1b3639f86d28d4f 0x1b6a369c7370db1 0x1c5c36e46d98e76 0x1b7639186de8db7) (w 0x265200ac7270029 0x5c444146df808e 0x54c14083128dc3 0x13cc10284fa8dd3)))) (q (q (q (w 0x1bd626a858a8de7 0x82c0bd46f9887a 0x1c3612a82530e0f 0x12542fe471f814a) (w 0xdc01a84cc8e57 0x1cee02881048e67 0x1e6a38fc00f0e3d 0x1e623a1c28104ea)) (q (w 0x1d0e3a187b104ee 0x33a020c0770081 0x155c27947478282 0x17c244474b8aa2) (w 0x19c241474f80c6 0x8c12a4483890e 0x1942444487804a 0x1d5e24b84a48ea7))) (q (q (w 0x1d6e32c89230f8d 0xd9a0e1c49d0385 0x1344261475f87ae 0x13ec37981ea8ec3) (w 0x13ca3b2c06907a6 0x283427a4767941a 0x674266476b83d2 0x8b411881688edf)) (q (w 0x21460f488508ee7 0x25761e783d7070d 0x19624cac24104c1 0x1cac3724a11914e) (w 0x284e19a84048e57 0xf2401d80010cbd 0x17f437d403b805e 0x196250ac93d0cbf))))) (q (q (q (q (w 0x14043704a178df6 0x7fe28081fe9433 0x1d603a80710921 0x285a50dc2d90fb1) (w 0x3d44264a1d8bfa 0x2886057826c943f 0x7fa511c2930b11 0x5c4160823903a6)) (q (w 0x2896267858683ff 0x129c41e84ff0bd1 0x28a61ec8362944f 0x224624e85171121) (w 0x1872515c2e704c5 0xf842fa4a2d8c02 0x28c6091846e945f 0x192434b81d70555))) (q (q (w 0x1926352848a83af 0x9b2519c8ff0809 0xf8c2454a358192 0x28e61ef848a946f) (w 0x28ee0c28181107d 0x24f251ec4330b09 0x1b22454c5751152 0x302364c5030086)) (q (w 0x235a060c5f70c12 0x28fe16f86098506 0x130a520c3ab0925 0x142c2cc4a438a52) (w 0x291e19484ac948b 0x289e24b851f144d 0xf8c524c03906e9 0x3400480349497)))) (q (q (q (w 0x293e0a8848c949b 0x13d2528c14b0619 0x125c4064a5383be 0x3e431781d894ab) (w 0x18be19984ac83b3 0x1e121b5c36b0921 0x279e3bd877513ce 0x101252bc8f10915)) (q (w 0x8740da432d865a 0x125c4134a598432 0x211e423841c94b7 0x7aa511c43b1445) (w 0xcb44b74a5d82ce 0xcb62f985f70b9a 0x241a2e5c49b0b95 0xccc1b84a5f89a2))) (q (q (w 0x25bc04e85c894c3 0x266c2028335065e 0x37a04ec5f3107a 0x24744594a63813e) (w 0x29961e6841a923b 0x299e21984410f45 0xab2534c5171041 0x2c3694a6b8c8e)) (q (w 0x29be005869294db 0xdca2c4c4410b11 0x3e2538c3e1068a 0x3b2096c12d010e) (w 0x904515411d823a 0x15d442589949457 0x61c410484b830e 0x29d61e6836e94e7))))))))) (q (q (q (q (q (q (q (q (w 0x13ca53bc19b04d5 0x5f449f4a798716 0x29ee078844e927f 0x279253ec64b0d39) (w 0x1bd24f2c0c90876 0x135448346f58886 0x2a0648d866094ff 0x2652541c3430835)) (q (w 0x54c1884a85830e 0x35c20e4a878502 0x162a06bc68b0cfe 0x13f42ce4a89899e) (w 0x2a3602186789517 0x2a3e017802b083d 0x188a530c03914c1 0x185c34846838d06))) (q (q (w 0x14a42624a9181ba 0x2c00680329527 0x11fc2a285b8952b 0x17bc3128172952f) (w 0x1896146826a82e7 0x281254cc2ef056d 0x281615c82bb0456 0x2a6e15c82030579)) (q (w 0xd9a54ec1170575 0xb4c4434a9f863a 0x221e2cc859705a2 0x2a8616882d300a9) (w 0x2a8e1a6834f107d 0x99a552c4db0711 0x19140dc80dd060a 0x1a3434888c90c2e)))) (q (q (q (w 0x2e41a38039130a 0x227425d4aa7830e 0x2aa615f8256913b 0x552555c0a904a5) (w 0xcbc4264aad826e 0x14ec2d94aaf866a 0x2ace28284f29563 0x3b4074813302a9)) (q (w 0x3a40638154956b 0xf7c4fa40c781da 0xdd425b84fd046a 0x199443284a50372) (w 0x18f432088e91192 0x18f624a8187132a 0x1ae29c853700d5 0xc3432b88dd0b9d))) (q (q (w 0x15dc369464182a6 0x17f4250840493eb 0x14a452f44a1915a 0x2ae61708260956f) (w 0x13d255dc1530d31 0x43c2034abd83ce 0xc340868406821f 0x22dc3714abf821e)) (q (w 0x2b0e05e841c9583 0xe4a562c64504c9 0x174c3264ac78632 0xb5c07782b88c9b) (w 0x17ca564c5a5089e 0x135c2c54acb8a3a 0x4ce09980d2959b 0xc32567c99d0c59))))) (q (q (q (q (w 0xaf246dc57711b6 0xc02568c1e705e2 0x79c15e4ad38466 0x2b5e37e892295ab) (w 0xc340a380e71575 0xc0128257057e 0x8c0108007000a 0x2b6638b8263015e)) (q (w 0xa6415f860f0d31 0x1cde39b825504ae 0x1b6456dc5c111ed 0x1cbc00380050006) (w 0x95414b8693030e 0x1c0028003004a 0x27d438b82610046 0xc56c865711ba))) (q (q (w 0x1cda4fac007000a 0x191432b86ef0aea 0xc01289f50c7e 0x1cde0118007000a) (w 0x1cdc4fac273090d 0x95c16586d88e6f 0x9439b82d90d1e 0x8c00380050006)) (q (w 0xcbc20247378e2e 0x1a6405c826695b3 0x2b7e165825695bb 0x1b64570c023004a) (w 0x904572c68f15c7 0x1400387170e6e 0x13436c47378006 0x1c001800515cf)))) (q (q (q (w 0x2bae16b88c495d3 0x261e31f868b130d 0x95c576c2bf0c1d 0x2bac4c386578cae) (w 0xa6434c80b90b02 0x1c9c0038003000a 0x9542c1853115d2 0x27d439b8023004a)) (q (w 0x18fc32b45838e2e 0xa6434c80b904ce 0xa5c349818713ea 0x1c5c011802504aa) (w 0xc00285830d2a 0x2b9c00a4583800e 0x1c00180050b06 0x7b409e82bc8b07))) (q (q (w 0x1bc42da806b0a56 0xb5c16c868f0b66 0x1c00280030b06 0x9542c087170096) (w 0x12e39b8023004a 0x27d430a88d10ca5 0x95414c8699057e 0xb2c38d871705c2)) (q (w 0xc00280070db2 0x1cfc011802504ae 0xb64572404b8096 0xc00380050e2e) (w 0x16061a383e480d7 0x160e01180251551 0x12c36989f5117d 0x195e00380050006)))))) (q (q (q (q (q (w 0x6c41f78a710e4d 0x17a42f986330476 0x1c2c382801712de 0x18ce0a882170296) (w 0x2124035899515c9 0x1b4c4fa85770dc6 0x1c00280030096 0x18cc36e49878e2e)) (q (w 0xc2c37586650cae 0x15dc3778309061a 0x160c4c389f500d6 0x14001804b0da6) (w 0x3641314633800e 0x1c6c14a82410d32 0x6c4570871304aa 0xcc41d683750db2))) (q (q (w 0x8c01289870c66 0x1b8c42486eb0cca 0x160c18581f7061a 0x1b4c2bb86ef0612) (w 0x1c00280030096 0x3664fa806b0e2e 0x1c4c39784d30389 0x940fa82391106)) (q (w 0x8d437288e90042 0x15dc37783090616 0x261c0be89f500d6 0x12c369858301b2) (w 0x6c600380050006 0x63c11d86270c69 0x12940ad81ad092a 0x6c43198331095a)))) (q (q (q (w 0x23a406c8987042e 0xc242c1830b0dca 0x12c36985770dde 0x1ac00380050006) (w 0x137c0e240d993ea 0x27820c7c021004a 0x1cdc0118025087e 0x14142b241b18096)) (q (w 0x14a426386d906f2 0x1cbc24b84d10d4e 0x1a4c0d68187094e 0x23a44c3817d031e) (w 0x160c18582350dca 0x1cdc2bb86ef0612 0x1ac38b804b0da6 0x1406c869b13ea))) (q (q (w 0x17f20d6c0070006 0x10e400a423b848a 0x98c05880bb0e1e 0xc39b89f5048a) (w 0x1ac38b8007000a 0xc21c8aba86eb 0x131e39b8007000a 0x1732319c9830e2d)) (q (w 0x128c19781b702fe 0x180400c80a10812 0x232438280170bca 0x1c8c0a886330dd6) (w 0x131c39386930362 0x6b406c869b06ea 0x1bbc1848583061a 0x1b8c424891b00d6))))) (q (q (q (q (w 0x27d42bb86e5115a 0xc02586d30e2e 0x122a0d8c007000a 0x5440d885eb075a) (w 0x1bb4352870b002e 0xc3418581ad03ee 0x15dc37783090b06 0x14001804b0da6)) (q (w 0x6b64fa806b000e 0x72c0be829515b9 0x1c9c0d684df031e 0x8d406c869b098e) (w 0xc242c1830b061a 0x15dc37186ef1092 0x1c5c4fa8021004a 0xc02586d300d6))) (q (q (w 0xc2a025c007000a 0x183a035c21b042e 0x69206cc2bf05ae 0xbbc2dc418f845e) (w 0x16e42a885b4835b 0x4ae09585a48363 0x85e1cd852d09e5 0x16ca1bac5bd0b69)) (q (w 0x2bc49644a385de 0x17961ef8382898f 0x8d61ef82350ac9 0x1072319c5170b45) (w 0x2cc55146358d16 0x1c4e06682708caf 0xc003800515c5 0x53404f81108e2f)))) (q (q (q (w 0x9242e685eb01e2 0x5c19a832f116e 0x1b7200bc70b0e0a 0x1a6424a801707de) (w 0x15cc37786e30516 0x121c025828d0da6 0x5e00380050006 0x1b84252816d0b06)) (q (w 0x15cc37288e91106 0x14001828d0da6 0x1254243804b000e 0x5e00b871a8223) (w 0x91c382cac10ae5 0xc14680170da6 0x121c0258007000a 0x1c8a00bc71b092a))) (q (q (w 0xa3436983ef1272 0x1c5c00b84870096 0x1c00280030ca2 0x1bbc18486e8802f) (w 0x1b4c34c81f70ae6 0x12c146828b002e 0x1c5c38d8111090e 0x1400186930ca2)) (q (w 0x5e1fb8583000e 0x6d2088c34714c1 0x12a328c23902e2 0xe02374c4870516) (w 0x1a64224815313f2 0x9c01084030dd2 0x106c1a086ed0d4a 0x5c393862d0d36))))))) (q (q (q (q (q (q (w 0x1b4c2b986e31236 0x1ba60038003000a 0x1400189af0da5 0xf7c4ea470b800e) (w 0x1c3c21f838101ce 0x2bc37486dd0e16 0x18b420e83410d36 0x9c01180210836)) (q (w 0x1b8c48d86ed0d4a 0x5c39386d30ae6 0xa3400380050006 0x12c144804b090e) (w 0x134c4664017890e 0x9e09c80ce8043 0x1c00280030db1 0x14c406c89748dd3))) (q (q (w 0x1bbc18480170e5e 0x12c14686d30afa 0x1c0028003090e 0x8c012825713ea) (w 0xc3416f873f0dd2 0x1b4c2be86ef0612 0x1c0028003051a 0x2b8438d858313ea)) (q (w 0x54c243804b0dd2 0x1629f8abc8007 0x121c001828b0e1d 0x2e406d40038096) (w 0x5e0b6884c800f 0x296425b402382e2 0x7dc2f44025830a 0x12e51d883d036a)))) (q (q (q (w 0x5e44186e1002d 0x8c00b80250095 0xa5c0bd4025892a 0x484025c25304ae) (w 0x6d629d84cc81b3 0x7aa243c117020d 0x45408245838402 0x190614286408dd3)) (q (w 0x106a385c43f01cd 0xc285470f91da 0x15600180548a17 0x1c4238bc00310a5) (w 0xc4b047118006 0x12ae00184aa8e37 0x1b9a391c0031419 0xc39946e78006))) (q (q (w 0xde00180368e4f 0x18a01ac0030069 0xc01940638006 0x17e001805e8067) (w 0x1d3a397c0030ecd 0xc03047338006 0x1cde001885080c3 0x293239fc0030ed5)) (q (w 0xc522474f8006 0x1dae0018a948ecf 0x221a426c0031541 0xc5c20d40038006) (w 0x95404884aa862f 0x9bc09f80ce90a3 0x2434c485384d6 0x1a663ba800b001a))))) (q (q (q (q (w 0x187a04ac0950e8d 0x101a337c3950cde 0x90c2e6474791fe 0x67c01b48878476) (w 0x233626284c306aa 0x12b600f801d0959 0x2c004800d0db5 0x65c26248ed8ef6)) (q (w 0x165c1678710832f 0x87c42148ff8b36 0x169452b848b025e 0x1a9419a8333089e) (w 0x274449c865b114e 0x15cc37286e30dda 0x3dc12385fc925b 0x20f430f85cd0b96))) (q (q (w 0x42c10f85ed0bee 0x16941e5812f0106 0x4be32d844d089e 0x172e1de812300a9) (w 0x17b622786370e01 0x1524b0c20f00a9 0x25824c3c2c70592 0x47e12a8251023e)) (q (w 0x2b24b0c1e909f1 0x63c13649d58022 0xb2c15b418f84de 0x1374148858693c3) (w 0xa2c1fa80d293eb 0x1dc02c80ed01ce 0xbf43bd40d380f2 0x1bc2d2892305ae)))) (q (q (q (w 0x1e1c1fa83f312e6 0xb8c32b40e78832 0x10740ac841b05ca 0xfd41f9806f0b4a) (w 0x39c3a0806d0e12 0x34e20c80d30eea 0x16944e8821f1545 0x1bc05b80b302b2)) (q (w 0xfd41f9841b083a 0x229c3a0806d0e12 0x39e2b986e31236 0x115c190c3210679) (w 0x39c32bc0490836 0x39e2b986e31236 0x1e0405784130e15 0x106c316841d08ae))) (q (q (w 0x1dd432b807900ee 0x15cc371891b01ce 0x9cc45a89de81cf 0xcf4387807900ee) (w 0xe1c1c48341063a 0x1e1c03e80770092 0xfd4037431d81ce 0x115e26887868827)) (q (w 0x1dc03c828b01d5 0x39c22b831c81d7 0x92e2e8824a863b 0x6e404c830501bd) (w 0x1de43ba80d30072 0x5f40cc82730516 0x238c057827104da 0x1e0c2d282d70dda)))))) (q (q (q (q (q (w 0x1bac464891b122e 0x1b943c08847115a 0x15cc37188a7063a 0x248c3bd80e70f0e) (w 0x34e2b986e3114e 0x1e12073c65f0b49 0xf920dcc04d0a26 0x2a341f2431d8cea)) (q (w 0x15ca086c10d08af 0x40c15d4513959e 0x197e1f783668caf 0x1c2e2b9886d0951) (w 0x1232423c1f70615 0x23425541498292 0xb94565486d84aa 0xa144f148b585c6))) (q (q (w 0x2a2a4b9c2791362 0x266420449b18596 0x168a4efc4990936 0x234a4f1c2e30a46) (w 0x1982469c91b114e 0x198608883471256 0x1f403d85311399 0x27e6098841c939b)) (q (w 0xfcc1cf888100dd 0x17402483f107ea 0x234434e8490941b 0x1a2c56b48d182a6) (w 0x1dea522c9831477 0x10ec4e34a4d926e 0x3924e3c4dd1156 0x22ac14b8a43049e)))) (q (q (q (w 0x10743ba8341015e 0x1e403b89830836 0x271c3c2868b09ba 0x72c0e481750352) (w 0x1bf438086a5052e 0x1dec03d807700b6 0x14142cb41a989ba 0xb840d485a28397)) (q (w 0x22ec52641a98ef6 0x6a43c78279049f 0x14142e141a98ef6 0x1f403d85690aca) (w 0x17862f085749157 0x15a245dc9cb0ef5 0x22ec3c784dd10aa 0x1f403d81a90a2a))) (q (q (w 0x2156491877a8353 0x15d43c78515139d 0x9d442a86fd11ba 0x1e4c3bd81a90ef2) (w 0x26d62e089b49177 0x1e3c4da88bb0f0d 0x215437e88dd0aea 0x1dec0d4877904ea)) (q (w 0x125c32a48558f26 0x15ac070878b09fa 0x133c2e08adb0a52 0x195603e807b139e) (w 0x21543c9877b05c2 0x18d631a86fc9177 0x12540c386b7096d 0x93c3c746b785c2))))) (q (q (q (q (w 0x215435b87871176 0x1dec0d4877904ea 0x93e14185748353 0x237412786550f1d) (w 0x5ea32ac5a30dfa 0x19543c9485582c6 0x176c482878e8cab 0x19560d486550ef2)) (q (w 0x279c0a988fb0b45 0x1e3c0d4825b0832 0x2bc44548bb920a 0x5f43c281a9083a) (w 0x1bf434589bf096e 0x24143c788bb0b4e 0x195632a8787092a 0x107245dc9a113cd))) (q (q (w 0x1a2c35288bb13d2 0x96c2d086fd0e02 0x274c32a81a905ae 0x22ac27e86d48cab) (w 0x1e3c03e807b0aca 0x106c0a8836a8dab 0x1c2c2538501144e 0x1e2c07084970a3a)) (q (w 0x19543a0806d0e12 0x1b8c48d86e511d2 0x34c2b986ed0d4a 0x16943bf8a0d05ca) (w 0x15cc37188a70cb2 0x1e0422286550a2a 0x14542cf86d509a2 0x1e3c06984190caa)))) (q (q (q (w 0x195428a8a5e86d7 0x1d0403680c0888b 0x241617285a48183 0x26b406082e31275) (w 0x37c06e8081120a 0x1b5426987790072 0x96c2cf8153050a 0x1a9447186e3114e)) (q (w 0x15cc37783090dda 0x1e040d486550a2a 0x1e3c1b58785088a 0x1b5614582508183) (w 0x1dc04c828b01c9 0x22b420681a900f2 0x9b203cc5730dca 0x1e43c1440d8516))) (q (q (w 0x1dd4064843500f3 0x6a422287810182 0x3061b587850f1e 0x18bc250c56d0941) (w 0x1e02317c8e9110a 0x29d2317c62f14be 0x27c44b3493b87c2 0x17cc368896f03f6)) (q (w 0xccc51b893b0baa 0x293c31784450f02 0x12bc3a0806d0e12 0x1bac33286e511d2) (w 0x14542b986ed0d4a 0x1e0a0fdc2e50caa 0x1e143c781fb07de 0x1b8c45385a506d6)))))))) (q (q (q (q (q (q (q (w 0x3aa0fdc78f0ae6 0x54c3ba84458192 0x7ec17182190622 0xdac3c280c112e6) (w 0x6a42b986ef0612 0x1e02060c78f0caa 0x1e3c21c843500f2 0x32407581a90192)) (q (w 0xeb424940798352 0x7dc0fe831281d7 0x7ee48285f283ef 0x3ac0fb85030d8a) (w 0x148428b874100da 0x1b8c45386550a46 0x54c14286ef0612 0x1bb435280790eea))) (q (q (w 0x1e3c06087870ae6 0x1b8c453890483ef 0x1bb43528a4e86d7 0x25ba21ac78f0ae6) (w 0x1b4384843503f6 0x195429185210e82 0x220c27786e3114e 0x54c37288e903ee)) (q (w 0xc2403c8775050a 0x3043c385730dde 0x7dc2528a410f1e 0x125403c877502a6) (w 0x1bb435286e511d2 0x1e3c06087870ae6 0x7de19a893880f3 0xd1c3c0843f0f06)))) (q (q (q (w 0x12340a987750836 0x1bb435286e31236 0xa0c32841fb8ae6 0xd1c3c084df0ef2) (w 0x17cc4b7841b0966 0x1b438481510296 0x160420d44358e82 0x1d0403685d50cf2)) (q (w 0x10d424888a7120a 0x1b8c48d80d303f6 0x1e2c45586eb1192 0x148c2cf85150a2e) (w 0x1bb435286550a42 0x1e3c06087870ae6 0xe1a03cc0790f0a 0x110c26d8aa5153e))) (q (q (w 0x27bc3c188570f02 0x1f403b805d095e 0x2a22060c0790832 0x273c3c940d38882) (w 0x145406081fb8f0e 0x106a060c65500f2 0x13542618341118e 0x4c067818e886b)) (q (w 0x16426d89b30022 0x195403c8515086a 0x1dd40a984190352 0x26d43c944358182) (w 0x14862ed84b38f0e 0x1e4290828d0869 0x233221ac1a90caa 0x10d419b84d507ea))))) (q (q (q (q (w 0x1e432a85150352 0xfcc1b143378832 0x12cc02e84cf0986 0xcdc20c86550a2a) (w 0x2464253443580f2 0x7240b584fd02fa 0xd1c26e85dd0aca 0x176c1488787092a)) (q (w 0x6a403e807b00ee 0x1e0403c86550a2a 0x19840fd4581866e 0x16043bc84350f06) (w 0x3043ba83370f02 0x30632a80790a2a 0x30433286a31175 0x7ee0d4825b00f2))) (q (q (w 0xdc41a084cf0985 0x1e0401c833303f6 0x1e1432a851514fe 0x96c03c80c113ce) (w 0x1e432a84b30352 0x1e143bc83ef0f06 0x195403c85210182 0x23a425240798352)) (q (w 0x25fa060c6e5092a 0x14c44a741a98172 0xcde20d878483f7 0x10d603c81fb0f2d) (w 0x1e43cb817d03f5 0x36c4cb830c8967 0x1bb437788e30612 0x9ac16b857702a6)))) (q (q (q (w 0x5f445c8289015e 0x166a06dc779050a 0xc3415f87930b7a 0x374057827105ae) (w 0x1bb437788e30612 0x5f423881530afa 0xe403c8797050a 0x36e259878101b6)) (q (w 0x1e3c0be84cf0989 0x1e43cb853101b6 0x1e4298879681b7 0x126c0ad84a688e3) (w 0xcde1f7833682b7 0x1c2405a80b1107d 0xcac4be874100da 0x238c1b9837107c2))) (q (q (w 0x15e437586ed0cca 0x1e3c0bf81830072 0xd0426984cf0ef2 0x5f423884cd098a) (w 0x1dec13b84b30f02 0x16fc4e6406d81b6 0xfc424285b08163 0x1e5c02c805d07de)) (q (w 0x292c4ef40b580f2 0x2d43c189670666 0x232433281b702e2 0x15e437286eb115a) (w 0x1de414380391146 0x15a42b384d309fa 0x14c4036807d00f6 0x1e43cb80b10f1e)))))) (q (q (q (q (q (w 0x36e03c897680db 0x2c43cb406d80da 0x10743c2418380f2 0x9fc371891b07de) (w 0x60c3c7877b0352 0x67c1f984128353 0x1b43c081a9086a 0x112419e83888353)) (q (w 0x124261890706aa 0x354298807d00ee 0x1b43c080790f2e 0x10d213fc1830352) (w 0x1241904373897a 0xfec1fc806e8093 0x58c255406f833e 0x1bc14e81a3001e))) (q (q (w 0x13341c0844900b6 0x126024807d00ee 0xdcc02484bf0869 0x6a40c1827f09b2) (w 0x12606a806d0f02 0x16e02e832506cd 0x161c14084dd0ef1 0x25a2036c5bb04e6)) (q (w 0x6e427e867d09b6 0x1e43cb89290dbe 0x60e27e860680df 0x1243c3849512ce) (w 0x1e0c03c87970f26 0x1e40c187968353 0x6bc4cc88e48307 0x1de425d86e102da)))) (q (q (q (w 0xe241c084df0682 0x12940708329065e 0x6a43c081831106 0x1e2c4d1807d00ee) (w 0x238c37588651252 0x1e3c14285790dda 0x1243c3849500de 0x1e0c03c87970f26)) (q (w 0xe02037c793008a 0x129407083290cbe 0x1f403b805d1106 0x165c27e8787092a) (w 0x1e5c49483f30b7a 0x27ea0c1c04500f2 0x1e1424285b10a2a 0x60c3c083ef07e2))) (q (q (w 0x1e5c02c805d0b7a 0x1243c3849500f2 0x1e3a024c79300de 0x1e43cb85730b7e) (w 0x166024885b0dd6 0x152c16c89930b0d 0xb5c2d982cb0efe 0xafc0368153061a)) (q (w 0x15cc3c785970b36 0x216c37586b10612 0x1e5c02280590092 0xcda024c79300f2) (w 0x13f44b387831302 0x1e2c24b80450b2e 0x1b8c48d86e511d2 0x1e43cb89290ae6))))) (q (q (q (q (w 0x61c222877a80b3 0x16c26f84bb0ef2 0x3841c083890682 0x13f425284a70652) (w 0x219402c87810b2e 0x15cc37286eb11d2 0x1243ba807d00ee 0x24a43c58497008a)) (q (w 0x11625780790f2e 0x23a44b380b50f05 0x1e2c24b824f0dca 0x13f426987791252) (w 0x1ec03e85310ace 0x1e5c44684d10f02 0x1e3c022878700f2 0x16616c8834808b))) (q (q (w 0x107202dc09912c9 0x644135405d933a 0x1be456840480db 0xb12022c0450f25) (w 0x211402240778c9a 0x1672022c0790f2e 0x5940bd407b8596 0x13f406d897880fb)) (q (w 0x1e1a023c045008e 0x110c3c084250162 0x1dd44f789330f06 0x1e43cb80450092) (w 0x1e5c02285bf008e 0x2b1435e404580f2 0x12614a8254808f 0x3c0c740798152)))) (q (q (q (w 0x9ba058c4ab10da 0x169205ac0c90516 0x38621080db9126 0x262a0c1c2ef04d5) (w 0x131c0db41a98296 0x6be308862b01ba 0x1d3a0dcc41d1021 0x11442e427f8016)) (q (w 0x340058726858b 0x9a190c0450012 0x254419040278126 0x240068694866f) (w 0x160a1b9c0450016 0x8a452e438982ca 0x6ce24e81b287c3 0xea209c3db0ec9))) (q (q (w 0xbc551403b8636 0x10d613a8aa68843 0x221a011c01d0045 0x44c02a44458ada) (w 0xa0c4d54471808a 0x9fe022827e8967 0xf40e442318462 0x12f609f887a8393)) (q (w 0xe141c383b50679 0x3400486d8870b 0x106a25fc0450016 0x16343d644c78842) (w 0x21aa290c7c30ff2 0x15bc1a7834d0c8a 0x65413545818bfe 0x16ee24a84a48b07))))))) (q (q (q (q (q (q (w 0x176e02280090ed5 0x11ca2eec0930209 0x4fc17c4473809e 0x18be1ce83628c57) (w 0x113410f83cb0cd1 0x229c32585a50b42 0x195628b86b68c9b 0x16a62fe86fb0b51)) (q (w 0x15820e3c193038d 0x2b0232fc4fd07be 0x16c2330c5790482 0x1cac2b946698a6e) (w 0x1a8e07e82ba8d2b 0x1772358c49512cd 0x151c2dc45dd8272 0x1b1606582708d7b))) (q (q (w 0xc8e1e88323073d 0x119c234884d0ecd 0x8ac0f543d1808a 0xb6413c886a8dbf) (w 0x13cc11681ea8e13 0x11142f5472789f2 0x132425e84c48e57 0x29ba25ec04504de)) (q (w 0x13d23a0c045001a 0x115a3a7c0450a16 0xb5222bc48b149e 0x1144c347658246) (w 0x16cc11882708ed7 0x11ec23e83a08eeb 0x3453643a1808a 0x83412b4779808a)))) (q (q (q (w 0x836022884d0b32 0xca3bdc11b1555 0xfcc1fa825502ea 0x1e0628284f68eff) (w 0x7ec26183590589 0xdc26547838a62 0x9fc004800d0016 0x16944184785808a)) (q (w 0x1e2e1ac84ca8f0f 0xaec15b813b090d 0x142e022850a890f 0x21ea02ac04500a9) (w 0x11401f478f808a 0x1c5e0228716807f 0x1c6a388c0450e21 0x114391471b808a))) (q (q (w 0x1b9e02286e68e47 0x22006c0450019 0x1140054009808a 0x1cbe022872e8017) (w 0x1cfa39bc0450e6d 0x1143b3473f808a 0x1e4e022884c8ecf 0x23fa001c0450005)) (q (w 0x11408f4797808a 0x11602285ca823f 0x17fa2e5c1fd108d 0xa0c3dc4835868e) (w 0x2112423c191108b 0x9bc42980a90efe 0xfd41f98015108e 0x1f32422c27307de))))) (q (q (q (q (w 0x15d41f7884504f2 0x1e5c2ab807a908b 0x131440886e7108f 0x168428a85171016) (w 0x77442286e3114e 0x540f4880d02ce 0x21361f783f507e6 0x214e12889db04ad)) (q (w 0x1b9c42ec5bd0f2d 0xfd41f9801503ba 0x20441f7884d1026 0xe2c22941dd87de) (w 0x1c6c16686e6909b 0xfbc40885bd10ba 0x4e417e880a90d7 0xb3c40681070a2e))) (q (q (w 0x145415b82bd0e6e 0x16942d087cd05ae 0xfd41f980151246 0x20441f7881307e2) (w 0x77442286e3114e 0xc020eec3ef10d6 0xe342fa4845833e 0xb3c166805490d7)) (q (w 0x21ee055825690db 0x221e15d813b020d 0x1e8a446c5470b65 0x9cc14282550152) (w 0x93c3dc81750aee 0xb7c2d286fd11ba 0xfcc00a86071026 0xfbc0ee87df07ea)))) (q (q (q (w 0x5dc16882569127 0x224c208c6e70822 0xfbc1fa83f3002a 0x1ee451f88129127) (w 0x21ec2cd81750b7a 0x143c388846d0f26 0xfd41f980151126 0x7761f781dd0fbe)) (q (w 0x20420f2c1e50015 0x13220eec3ef03ba 0x1e4a449c4c51452 0x166c2cb88a38a1e) (w 0x145c2ec81c29157 0x165c23587928bb3 0x136c33e48bb8b32 0x228c45d48c7887a))) (q (q (w 0x9e43cd48cd8e36 0xb3450548e5850a 0x13ec37983e0859b 0x94c053871091ff) (w 0x2466165807b120f 0x176a2cac595120d 0x241e37885b30a6e 0x962494c51f1595)) (q (w 0x151c2ed493382f6 0x68419b493b8a8a 0xe444a494f898a 0x13c0bd4951850e) (w 0x160a4b2c4ab015a 0x2c00a45838512 0x21a200ac00d0012 0xe7439349698512)))))) (q (q (q (w 0xfe41fd805e92e7 0x25de06682f705fa 0x15a42b08209047d 0x25e60a68a628413) (w 0x25f64c482390375 0x25fe004800d0d99 0x13324c0c2250acd 0xbdc389435f86be)) (q (w 0x24ec1af80328e27 0xd7e38982710d8a 0x1e2a362c0cd1275 0x1e2e26c87138a8a) (w 0x25d20cac19504e1 0x10b43b7493b8a72 0xd7e0d0827106be 0x287a216c5bd1199))) (q (q (w 0x193c174497581e2 0x193e0bc825885d3 0x22da4c3c0f50075 0x5d40e3498b8492) (w 0xb442888598838f 0x25fe005897e9327 0x6144cbc51b096d 0x1ae635c824e9333)) (w 0x188a359c6b310e5 0xdbe1a3836f0cce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(1,140754468831429),(2,1062978720179380399),(3,84628017358724685541613588),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,963883581633183830),(11,484580037162635844347011856612615077806084),(12,145140366901257),(16,130857387352233),(17,188186834760201105790816354310),(18,2194800032385321308686015562851482927395126465505192361988),(19,117658147291287),(24,106663500726409),(25,106663500767378),(26,106663836401810),(27,109414427410578),(29,30830375736082308503060484),(31,11275534473),(32,13423149193),(33,15089778950057228369924),(34,130306960498860),(35,13245014476742516326422),(36,92919739654292),(37,1121499672852316308),(38,140204713124055),(42,13691617436),(43,14942214005766452543494),(44,1396148323836420118),(45,10000212053),(46,25300754454),(47,106663500832914),(48,106664373272722),(49,113812473921682),(53,1441184869865873447),(54,855785096552456355),(55,27985092676),(58,2883601),(59,22971841336687916407193604),(60,117109331099801),(61,139104060407995),(62,94569476980901),(74,122609909039255),(78,3791291394540425290104393029911012724640366596),(80,1243008891927830546),(86,954848893111279762),(88,69521056876091378421235864),(90,118209782268057),(95,10256632915856673923090),(96,207265190436932),(99,65289927187889774153334920),(103,963857191877664914),(104,963870386017198226),(105,1121523315103957145),(107,1896063277583310873),(108,9187473947590642647197),(109,23019380798),(112,572004986129989654),(113,231454446207012),(115,69825565540402),(117,193521361985568),(134,1643068319514160925663707067973636),(135,186922681475101),(136,99135717629538678218235929),(142,66801121355896757796634760),(143,130305819607204),(149,210015244001311),(150,1270064574820999191),(151,69293757475227655840798457187570597892),(153,963870386621178002),(164,23622574105),(170,10805821596),(171,10805805208),(173,195720317820963),(185,188180185631299740482142339076),(189,94569275629730),(193,1148520721666203814),(198,10846928735012546469922),(199,8486331036854419472534),(202,855784546259771542),(203,1071984270166581417),(209,819750800968704162),(210,1035923583082487970),(211,1035927981531660455),(212,193141617416390632146481496068),(214,1148548761762881719),(215,8539350060382232735795873960894472),(216,140203370725566),(217,1612358492768493638),(218,1148547113099509926),(220,188033401536534),(225,1612358492768493606),(227,8560329682881567023240),(228,70125113957525223174881433),(229,140754468823260),(235,69786640221859501770203498516479787012),(236,17614096474918247351157474233877225490),(238,14295179350),(242,1058459173606678686),(251,8120868941),(253,140203236335782),(255,1914088669464338473),(260,9445804950007913496744),(262,1153060606519386260),(267,129758144454863),(280,131405465313438),(282,1071986469256175665),(285,229254751510547),(287,97318457409704),(293,163425616602532670644250787844),(295,25233924137),(308,824250551969702036),(319,113261375971486),(354,113262516822174),(358,1139539911093215405),(372,122106156644342787438133278),(381,139650796044470),(382,1040435979809480854),(388,3547457),(395,188022327386179),(398,1765455589385273416),(399,14228742341),(400,1071983718733037726),(401,119860459299015),(403,70730351792736862132076698),(406,3791242392715865111832347824879312316426928132),(411,8781695141206379839646),(413,116561655931074),(414,116561924366530),(415,116561924391109),(424,12027664488512367419458),(425,9187383865151929393302),(431,631421359645211193615417008303),(433,963883583378350274),(434,17181909161),(435,1035945575865442498),(437,25301082143),(439,31133455808772301266649138),(441,1035941175671111782),(442,140204712902846),(450,70125667485961969869537416),(452,102266259726501),(464,9408956492909703970936),(468,7343049350197241128486661276581930),(471,3187019),(476,130306155331784),(477,121510263562434),(488,1153060608600154331),(496,102266125508775),(498,1513254010252525640),(502,114912791199944),(512,119861130461347),(518,104465886814358),(519,1044962120432017571),(520,139103053717667),(521,1058468521871622306),(522,1071983718196240547),(528,2089303612203088261587729672962052),(530,59380540809289),(534,17114833109),(536,117110606168217),(538,3800421132487614603289),(546,126045163706887432245919748),(555,106388350160476023115874308),(568,112161730027669),(569,1135028616360984749),(577,139652943790294),(579,8154442768665032343698),(592,229255490068565),(593,1153061708312830135),(597,954864287079399570),(598,23891640325),(601,8120508441),(604,1153061708111864030),(606,8560329686730864517286),(607,138552290951326),(611,6936839126392797903538436201119748),(631,1441182670104338464),(645,139104127639708),(649,66527366406217),(656,9445868009739417616408),(679,981894675970039877),(684,11437247068867953836070),(695,28991832114),(701,25233924151),(703,3449189),(704,17115798337292256979481319040230670340),(705,104465886994601),(708,1153058408100200601),(710,1153058407294771353),(711,1148520721598955670),(714,1139541012685193369),(724,572017632392757298),(733,195720318345284),(738,14351864145614343290884),(739,227055728287799),(740,14499438098204019703812),(741,1441211808303480877),(742,14647012050793696116740),(743,25233924121),(744,14794586003383372529668),(745,14794631044877875544068),(746,15089787958356128956422),(747,8120868937),(748,69826169856038),(749,113261375897751),(750,102265051635863),(751,140204713017532),(752,69827108995127),(754,8560194582591139020881),(755,93694961019345754533543961),(756,14499483139698522718212),(757,14610163604140780027908),(758,25703440410),(759,14942204997467551956996),(760,15827576648814569930772),(761,14351918195407746891782),(762,1582216129875072045039775274549252),(763,14610172612439680614406),(764,14646976032994008252434),(765,28454961202),(766,27985199154),(767,53881908805682),(768,3252501),(770,3350805),(771,140204713017564),(772,69827109044265),(774,2547993),(775,1441185969646010393),(776,3449113),(777,1677910021),(778,11806488197316097802265),(779,3547417),(780,3186971),(781,3219739),(784,28253634610),(785,28723396658),(786,136901949841574),(787,3252519),(788,1396148323769196582),(789,860289795624386711),(790,188023401275465),(791,71032472540147332377280711),(792,3514711),(793,1720444883825385534),(794,25703407638),(795,3514715),(796,3547451),(797,139104932913336),(798,42537385134066283817236469635111788552),(799,3449143),(800,66524614721561),(801,2810167),(802,3547447),(803,3416379),(804,3514448),(805,3383643),(806,1022576859755666032361182724102),(807,846777896626626708),(808,1333096279047479334),(810,572015983460802601),(811,986391685037899923),(812,25636626491),(813,3416411),(815,1153052362060701777),(816,544989434941472823),(818,3481929),(820,140754602934479),(821,3219787),(823,10441334570166161858626),(830,140204444549336),(831,3449173),(833,22884925490),(835,15705358435),(837,3449175),(839,873800593164091450),(841,873790697559441448),(842,8121016370),(844,927837191354384408),(845,900826588974825544),(849,986391685037899933),(850,3514721),(851,1053948976305422442),(853,1144036913717919918),(854,1585455091161882656),(855,66527702040612),(856,1603340847884705865),(857,544996034964029478),(859,572017632728244265),(860,544996034963906598),(862,1148544913472209071),(863,3383659),(864,3416427),(865,3481963),(866,9408915964910835785879),(868,32947139636540034250833924),(870,1144020968852832382),(871,23958560836),(873,1116999371088609400),(874,103366375276697),(875,20871659570),(876,138551485546642),(877,873798394140835894),(878,954869784503271508),(879,860289794953273506),(880,1603340847884378153),(883,139103053717676),(884,851282594758877330),(888,140754602647727),(889,130857655943341),(890,1121523314298650777),(891,66526292525078),(892,1121523315104096440),(898,8120975410),(899,103915124465826),(900,3456780219553411529659257746040382752955613188),(901,66527030706212),(902,101166345371796),(903,66526292525112),(904,16980484252),(905,9408884439712907468966),(906,23891599365),(907,139103053766828),(909,140754468643004),(911,117110337765523),(913,15906726044),(915,8707921659766498492578),(917,69287550906843327199519129742262452228),(919,130857655943324),(921,9371950409822120460434),(923,1071985916682657955),(925,923340188796805266),(927,1071985916481134748),(928,7600842277073078861864),(929,100066833662009),(931,23690125332),(933,141303016661194),(935,1139541563380416668),(937,1144036915261587631),(939,195720318378052),(941,210019204644991),(943,1035950524204638402),(944,130857387499718),(946,1135028614817333420),(947,1153060608599883932),(949,13691756731),(951,1071983718196175011),(953,131403384914083),(954,77380661222659848177696918),(956,9150512897751291936888),(957,959367886505484441),(959,959367887042306196),(960,1139541563380678826),(961,9408884439712504733854),(962,8781695141206715383966),(963,210023768621118),(965,9408879922918737649830),(967,131404995747998),(969,16980213949),(971,140754468700347),(1049,819747499278802998),(1050,463924643527991346),(1051,1044962120431902883),(1052,11585127268431583174682),(1053,66527030607922),(1054,14462598659850004201478),(1055,1582191371073917402547305542893572),(1056,2089281327771555914135819929124868),(1057,200569863221943473470368251910),(1058,76775312801574203954585758),(1059,139103859081403),(1060,3383607),(1061,36573806351877332951031849),(1062,190229135450138),(1063,1062978719374139562),(1064,116560581918872),(1065,9150544430646875717796),(1066,94569275646117),(1067,56630687998025),(1068,93694961032856553415655449),(1069,3481957),(1070,140204712886459),(1071,8781650092566125297735),(1072,1148548761293119647),(1073,22818234453),(1074,3481959),(1075,2941239),(1076,1040435979876753577),(1077,145655974592827369775372087065332959723524),(1078,139101912670395),(1079,140204713033950),(1080,140204712902863),(1081,196819964190758),(1082,855786745282977946),(1083,1630363545428901930),(1084,140204444598494),(1085,117110606168221),(1086,129208120066218),(1087,1121523314097201315),(1088,1071985917487964323),(1089,195720318345252),(1090,1603335349118509092),(1091,65893504672012992762839186),(1092,3383655),(1093,136901479940246),(1094,1153061707843092655),(1095,188023401275471),(1096,69826169856050),(1097,8560329699376322068646),(1098,4464364289959383040008),(1099,4685968444561870536740),(1100,1148544912062988454),(1101,544992184458739750),(1102,1544791303614152742),(1103,1144036913717919911),(1104,66527366152197),(1105,16980484285),(1106,3088743),(1107,3383679),(1108,572023677089415223),(1109,17181941980),(1110,3416405),(1111,382846105199083528),(1112,2924885),(1113,210015244574799),(1114,117572721930475796204486662),(1115,27716763698),(1116,100616656699542),(1117,140754468831445),(1118,1148548761561784510),(1119,66526158331960),(1120,4058747620857750151209),(1121,22817710085),(1122,140754603008190),(1123,140204444393673),(1124,3481897),(1125,136901949841558),(1126,17181941973),(1127,139100973129882),(1128,69824357580825),(1129,227057674674255),(1130,25301082174),(1131,69827109044280),(1132,127005875314838),(1133,544969643799281696),(1134,3449209),(1135,1058450378654703779),(1136,210015244607591),(1137,3514649),(1138,100065759666233),(1139,136904768684215),(1140,3416421),(1141,69827109437496),(1142,927841590474686518),(1143,18858582072),(1144,210015244394575),(1145,140754200232119),(1146,1612398075388420194),(1147,140754200355032),(1148,23690469486),(1149,3137568),(1150,2891897),(1151,1071985917487956135),(1152,1148547113099706558),(1153,3137657),(1154,25636626463),(1155,9445881488110425194647),(1156,1153061707843354831),(1157,1153061707843297487),(1158,1148521271623344282),(1159,13208364209366475923529),(1160,196819494158374),(1161,13208364211565834723401),(1162,196819964190790),(1163,22817710153),(1164,1139531664554655897),(1165,3383639),(1166,572013783364001862),(1167,69824827408446),(1168,572013783363952702),(1169,25636626487),(1170,140204444573918),(1171,1121523864993988761),(1172,117572721930475793989894150),(1173,27716673606),(1174,4686017980310621388806),(1175,53881774571556),(1176,140754200363161),(1177,6936804528615503184020),(1178,130857454854183),(1179,210015244632119),(1180,8120868932),(1181,140204712640687),(1182,210015244214327),(1183,130857386434599),(1184,127558852731087),(1185,8523817022),(1186,193519415451673),(1187,66526158290964),(1188,828762948092846230),(1189,544989436686442532),(1190,25637544063),(1191,8781695141206379913374),(1192,4464440851153048338457),(1193,9372067505057135509588),(1194,84627500849882925092773908),(1195,855787295844180133),(1196,9445777927860393476271),(1197,127558852403363),(1198,8560293671679284551816),(1199,136355481845859),(1200,1062978718233223331),(1201,59380205264969),(1202,64079857598088279416283282),(1203,1603340847549161545),(1204,127006345191593),(1205,28253528084),(1206,66526292410390),(1207,14315015698961427202052),(1208,1071983718397690025),(1209,71335294313373298058428578),(1210,15121510078609214046209153087049875460),(1211,1148544913002389663),(1212,10330559518033947336712),(1213,1582161660512826952449269436645382),(1214,96724986320915936273833992),(1215,1144027566728003710),(1216,9445804952206936891567),(1217,188022327271449),(1218,1540278906014588953),(1219,2069031107329636091161573891203076),(1220,1441185969377484837),(1221,227055728287763),(1222,100616455241791),(1223,855787295844130979),(1224,60755311598650549368701076),(1225,17181941933),(1226,11437260581316170539046),(1227,13208350698567593484326),(1228,13208350698567593484329),(1229,66526158192660),(1230,3088727),(1231,12349374485),(1232,2883609),(1233,195720251088973),(1234,5838921753),(1235,8120631328),(1236,13208332681418425950249),(1239,991257),(1240,139102986395757),(1243,1058450378654703791),(1244,1612349146650828835),(1245,140754603008222),(1246,25703391300),(1247,3449191),(1248,3137847),(1249,13208364209366475661353),(1250,1612349146650828841),(1252,23690469431),(1253,8523817015),(1256,8523817070),(1258,954870333856481429),(1259,140754200223897),(1260,22952468567),(1262,7969952807728964640904),(1264,139100973129898),(1265,210015244574767),(1266,9187446923243293974664),(1269,136901479096343),(1270,76776087821565667518841008),(1273,69827109412967),(1274,140754199961769),(1275,206716306710561),(1276,188022327336991),(1277,495452590436966473),(1278,572004985123258393),(1279,1612349146651091017),(1280,210015244632123),(1281,101167352037439),(1282,8744810636617775857818),(1283,140204712976606),(1284,23019380846),(1287,1053937981793312933),(1288,27717001275),(1289,22817710157),(1290,572011032705687602),(1291,27918327867),(1292,1603340298128564265),(1293,1144014369366466619),(1294,69825565515826),(1296,104465954168855),(1297,1153058408234410137),(1298,140754200355000),(1301,11437553315291949621270),(1302,2318613),(1303,13459975101205300746142956716715720708),(1304,995415378645057725),(1305,23690125380),(1306,968378385838825625),(1307,23622950985),(1308,2883793),(1309,23019380791),(1310,1153058409375523029),(1311,69827109019689),(1313,129208187412678),(1314,69824827285529),(1315,195726291075108),(1316,12101424440460393652249),(1319,2883613),(1320,1441185969646010399),(1321,1071986469458256035),(1322,128657222557782),(1325,136355146301539),(1327,130857387614409),(1330,188023938146383),(1331,1121515618521759768),(1332,9150620958301275152491),(1333,15384863813639971684378),(1337,9150620954448621805607),(1339,855785096552505507),(1340,130857723322443),(1341,190221618995229),(1342,2892123),(1344,2810185),(1345,188022327418947),(1346,93695551328668561455898665),(1347,1441185968840581145),(1348,136904701575352),(1351,22951944199),(1352,12654718653737749102600),(1353,129208187412646),(1355,1148544913002586302),(1356,1148521271623344298),(1357,104466155413658),(1358,995398884292640925),(1365,117110606332057),(1366,14966595740),(1367,1724175665335251888982071854546948),(1368,1153061708111863998),(1369,139104194748618),(1370,7969822187946138304648),(1371,129208120172745),(1372,11437553313642615029798),(1375,12545227168736659046429),(1377,188022327271455),(1379,12175256455500821782597),(1380,14094870821151811035227),(1382,1121523315305283753),(1384,1148547110146531482),(1385,1144045709810909342),(1386,1058450378587496602),(1387,28186763319),(1388,22817710147),(1389,139104932913368),(1391,139100771614868),(1398,1441255788768591897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8a333c22f0601 0x141c39186a38ed6 0xe6439749ab89ea 0xb3c02a472f80aa) (w 0xed41bb83dc859f 0xf761f8833d0676 0x26b623182b10b39 0x2b24d9c4970e15)) (q (w 0x26d61288257052a 0x95c056828b0601 0x271e034806704a2 0x20ba4e6c23f13d9) (w 0x14dc1ee49cf8e16 0x3c4e349d388f6 0x5ac44b89ce938f 0xf741588515138e))) (q (q (w 0x258434382d708c6 0xcf4028833b09a2 0x4c18f89d30652 0x1a403d89cc87bb) (w 0x137c4e983dd07b6 0xc7c19d8053076a 0x20821eec013067a 0x24e440448978ae6)) (q (w 0xcea4e7c82f138f 0x4c1ee89d389b6 0x276e534882687bb 0x118a1eec3f107b9) (w 0x41417f89df88f6 0x3c19e831f00a2 0xf7403480670026 0x200c2ec880087bb)))) (q (q (q (w 0x27a624e84b693cf 0x4121eec3f107b9 0xbd400549ed8226 0x4ec23149ef85ee) (w 0x4c19d49f18286 0x8cc2d685669417 0x414231800b044a 0x93c4174a0d801e)) (q (w 0x229c37585a50f8a 0x1a1c25486a910b6 0x1a1c385882c943f 0x28341fb8488944f) (w 0x144007810508c6 0x4c19e831f13e2 0x282e1ee8a0b06fa 0x2836119822b09e9))) (q (q (w 0x1c2a514c24f0f89 0x136c5134a418d0e 0x8cc0b4876f02d6 0x40415a800b058a) (w 0xad64b089ad08c6 0x258450f816b02d1 0x15d250fc4df05ae 0xb1450f4a2791ca)) (q (w 0x50c00582f103c6 0xddc15a84d109b6 0x4c194831f0676 0x2a15aca0b07ba) (w 0x5a21bbc2f105e6 0xfc415a43dd83c6 0x282e0d786fc856b 0xb56028805305a9))))) (q (q (q (q (w 0xcfe1be83b5067d 0xdf61fe83ff00c1 0x165a1dac08f13d9 0xad41be49ed8b5a) (w 0x2439d833c943f 0x277c25f473b801a 0xff41ff80629497 0x293439d8a4a949b)) (q (w 0xc7c4f882ff063e 0x1cec4f684629497 0xbfc18f89f1149a 0x27c415a8a1f1496) (w 0x15d4416473b863e 0x20c42d286fd11ba 0xffc1fe86d893db 0xffc3994a1f856a))) (q (q (w 0x16b415a83fd07ee 0xc7c50f89ad0b2e 0xa5412942b58e76 0x26b628b88228e77) (w 0xfc415a4a1f9052 0x292e03482f8856b 0x1b4a52bca6b0dc9 0xffc52cc6dd1272)) (q (w 0x260c3ce4a5d87fa 0x1dac12b4a618fbe 0x201c49c882c94c7 0xad41fe83ba94d3) (w 0x29ae32087ac856b 0x260215ac3f10569 0x2a143ea49818466 0x15d43f387c11042)))) (q (q (q (w 0x1f0a536c63f11ba 0x1f5c411882d1096 0xa2c12a484b8fd2 0x1f7c05c879c94df) (w 0x484091825694e3 0x94414580ac94eb 0x24e436e4a7f84ae 0x8460bc8210950b)) (q (w 0x1f5c13e82d91095 0x212e3f4882d0f86 0x2a2e23d847d097d 0x252546c4650775) (w 0x66c1388a958516 0x2a2c1be884b14ee 0xcec30384d109be 0xfc41fb81b10776))) (q (q (w 0xb7c3f24a77856a 0x2a7e16f87e89517 0x3b438f813301d1 0x16844d68a8a8267) (w 0x27b42ba86e3114e 0x295a38fc82d04e6 0x1f64514824105b2 0x1f2a4d6c7eb105e)) (q (w 0x15244e642e785ce 0x4142a4c06700ca 0x251c41649ed88c6 0x5f413489e70132) (w 0x1ccc38f826d04d6 0x1444f6884b1062 0x87c210426980a6 0x226c4a386410136)))))) (q (q (q (q (q (w 0x202440987af0d66 0x1e5439e882f104a 0x1c7e54585a48c83 0x70c3de8a3f0fc5) (w 0x1b8c43288a70e3e 0x20820e1c5730dd6 0x70e0e188270bb2 0x5f4139828b0c82)) (q (w 0x1f52320c27104da 0x5ac52087c114e6 0x26b40d381c302d2 0x17c0f781590c82) (w 0x4142ee8065024e 0x2a54135410581de 0x61c3ea41a784e2 0x237444b85730f82))) (q (q (w 0x5f40d3875b0dfa 0x41423189cf0386 0x137c134859d057e 0xc7c028805309a2) (w 0xeec19e833b067e 0x29dc1f883f707fe 0x1fe2082c2b50652 0x70e40888230c5a)) (q (w 0x6c20f7c3b504ad 0x77c27c4269856a 0x7960f284f4876b 0x280416f8a6d0df9) (w 0x1f9c4a387dc8bbb 0x94404c82730bba 0x14416a825714fe 0x14ac0b28515139e)))) (q (q (q (w 0x137c27984f90e4e 0xcec18f805309a2 0xca41f883ff067a 0xb843e342d5820a) (w 0x72c18f874a8bbb 0x41416a8a8d07e2 0xb560bc8250820b 0x1906279822d09f1)) (q (w 0x1f1a046c08d0065 0x9044fe471f94c2 0x226e3c9859c8e4f 0x9042fe48dd8732) (w 0x273e12087d4935b 0x9c24f3c2410bfd 0x2c542419b8336 0x11f413449ed8ef2))) (q (q (w 0x20344c187a884d3 0x28a616f87e293fb 0xca50dca1b0fd5 0x145c51440938126) (w 0x20f2520c5a51516 0x18b43ef41318262 0x196452bc7db0fc6 0x1b8c530c8a71236)) (q (w 0x3142ed4a6d8ae6 0x18a60c3862894e7 0x95c12882990159 0x4164e9810494ef) (w 0x1d4a4e9c1a104d5 0xfc4082475380d2 0x2a1620e880a820b 0x27b2545c52b0e5d))))) (q (q (q (q (w 0x6c423d846110ea 0xf74005446194ba 0x21d617087d487bb 0x1edc40186550f95) (w 0x20b449c86559002 0x1efa52ec26b13db 0x20c23dfc827049e 0x59415b824d14ba)) (q (w 0x1182126c17b10aa 0x41419483ff04d2 0x1ae44114269856a 0x5a40be882d0f86) (w 0x14541ed84630566 0x159a0b4c069139a 0x2c1ee87730446 0x5a453f89ec8447))) (q (q (w 0xca441883ff0446 0x1ec4b085490b86 0x25840298051049a 0xca41ff833d14b2) (w 0xc7c26f826900f6 0x41419f833b056a 0xcec26d833b09a2 0x298a082c3f10776)) (q (w 0x1f420b4c76b12ae 0x10d43d7422385c2 0x1f143fd88130fb2 0xf6c266424d904a) (w 0x40415e426987ae 0xad617087d28567 0x1f4a18fc5bf0de1 0xf6c2b3433b9246)))) (q (q (q (w 0x68c134433d879e 0xcfe13c883284d3 0x7ba1ddca410b41 0x125c41441ef8dd2) (w 0x168428b833a87bb 0x4161fe810488c3 0x1f222a4c9af0f59 0x1f6c3da87f30c52)) (q (w 0x18f601c863c8d73 0x1ba63db81870f95 0x20343e6818713d1 0x286a3b9c7b91016) (w 0x80c2cc483385be 0x20840d988268407 0x255e53a8a7e8367 0x1de2239c05308e5))) (q (q (w 0xbac00547798012 0xd1c40849ed85da 0x11ec3344a418ff2 0x21d643a882e94b3) (w 0xca52ec84f0da5 0xa143cc40338186 0x2bc13740c38506 0x2a3628b88ea8f33)) (q (w 0x1c5c232820112ad 0x40c07e871100f6 0x28a416589e1119e 0x1692514c2d70446) (w 0x182245ac5a1116a 0x27cc3de88231452 0x1ef6100807c8c13 0x233c07e810314fe))))))) (q (q (q (q (q (q (w 0xb2c16b82b513c2 0x1dc528883c94ff 0x29fc4a14a518bd2 0x229c41486590fca) (w 0x1f9253fc5730dc6 0x23342ab865900f6 0x1b8c453882908ca 0x18263048a7f0f7e)) (q (w 0x1efe017802d0975 0x29a253fc1e100a9 0x95a54ac807066a 0xae40f0817b08e2) (w 0x2a7c3b582b711be 0x148c439447185ae 0xeac2dd4873830a 0x23a40a980eb0926))) (q (q (w 0x3ae37686a50dca 0x1692550c5cb094d 0x11c637188a708e2 0xae415b80fd14fd) (w 0x13da552c76b1547 0xfac4e685670442 0x145402985070732 0x93c14188eb08e2)) (q (w 0x88630484e30b86 0x1f0a238c67307c9 0x5b40dd42218442 0x7c41828019013a) (w 0xa0c38b848d0966 0xb3a00cc5f30bc6 0xefa0b6caa3059a 0xb361cc81bb87d6)))) (q (q (q (w 0xda417280191136 0x662d288b30a0a 0xf9419a83ad0949 0x122c09585f30ce6) (w 0x119c1df412b891a 0xb3e282839907d6 0x1c543df80750031 0x232443288a70d4a)) (q (w 0x1bb429188e9115a 0x23ac37286eb0dc6 0x6624a8283049e 0x229c2d282d702d9) (w 0x93c51f86e30fba 0x122a00cc2cf0032 0x7c4086416d878a 0x1c5c203848d0916))) (q (q (w 0x14140828018821b 0x22cc291812a8033 0x1ddc3a484950b42 0xc1600487408257) (w 0x23a445386a50255 0x15cc37286e30dda 0x8841b480190f6e 0x169200cc60909c6)) (q (w 0x15cc37188a71452 0xc4200cc0191046 0x62039c07100e6 0x195c369401987e2) (w 0x8860a5848e8257 0x148e41e831187ca 0x25122e1c3e50915 0x17a433c883d07ca))))) (q (q (q (q (w 0x6441640438086 0x294c427812a8bc7 0x166438b855103c2 0x41416787931136) (w 0x4ae27180190bc6 0x944051820114b9 0x1eaa304c28b04a6 0x1f5430486579342)) (q (w 0x1c5c2a8862914a6 0x226c2cc863f0d4a 0x196437e87010f26 0xb3c3e0812b0fce) (w 0x138c41085e3020a 0x19d4291412b8032 0x122c2f483c5059f 0x1c5c0f883c5949e))) (q (q (w 0x1e343b4873500f6 0x6cc40289a306d2 0x1c042bf89bf0d4a 0x17642d081850dfa) (w 0x145c2f187c109c6 0x64410812b104e 0x148c232807a8a47 0x10c05045238bc6)) (q (w 0x1734197834b0812 0x17ac30188910492 0x1cd40ff8a4f0ba6 0x19fc37f878d0ed2) (w 0x168438086a50dfa 0x20144d188050a2e 0x6040c287e706d2 0x6cc2bf87c10bb2)))) (q (q (q (w 0x145c2d086fd137e 0x148c1f888271042 0x6600c84e30256 0x143c38b87930b35) (w 0x642ab85e30a22 0x8f40f082108033 0x1a8c02a412b858e 0x616028872e8303)) (q (w 0x201a0d9c39912c1 0x84641187f90d62 0x25ca0f2c52f03c9 0x704129434b8026) (w 0x2a0e0c12114ea 0x1fe20f2c21703ca 0x148e40385178bae 0x4aa2e9c1791369))) (q (q (w 0xccc4de412b8a12 0xb5c0c28aa48bb3 0x229c2d085a50a2a 0x6409585730dc6) (w 0x178e4818658830b 0x1b8c4538a9f0b49 0x61641681850ae6 0x20b40c28a1f13a1)) (q (w 0x1d2c10184f8830b 0x80e282871708b6 0x18262cb88dd0e95 0x80e0c285050406) (w 0x1a8e3f985d71001 0x1f7a358c8dd09e5 0x141430446d38cb2 0x5ac04c8ade8c13)))))) (q (q (q (q (q (w 0x1fd42eb88028dff 0x1b8c45386a311c2 0x1fd2351c4650ae6 0x26c44b3471593e6) (w 0x1cbe2b986e511d2 0xfc44f986871006 0x137c10186a30e2a 0x200238ac1850032)) (q (w 0x1c543f983f10e5e 0x61410186a30d0e 0x29b20c2c01909be 0x6426f818507ee) (w 0xfdc42b880e830b 0x61440287f71042 0x661f8801909be 0xae20c2c00f0159))) (q (q (w 0x1c8c0f242038456 0x237c15d813b01fa 0xffc1fe86cd03d2 0x1b3600c88308d47) (w 0x1cf43ca810f00ed 0x14641e284b48e2b 0xb3e2f482ce878b 0xc3404c82d702d1)) (q (w 0xf1416781510be2 0x137c3e282831332 0x1dc439e879506d2 0x1a94375886503e2) (w 0x15cc37783090dda 0x17c42e984e28be3 0x1c5424a80ef0206 0x1b9445688e91346)))) (q (q (q (w 0x20240f8882f0ae6 0x174e00c8825053e 0xaec100886314c5 0x15cc37288ad0ba6) (w 0x11a400c8809105e 0x20ac23284670e2e 0x155c2ce45d38032 0x1a8c2e988468be3)) (q (w 0x255a2e9c6cd0032 0xcbc0b5802300fe 0x1b1c281806f094e 0x210a281c8e90bde) (w 0x293c28145ef85ba 0x5ac04c8a6e8a07 0x3ac385840b0f5e 0x18a43ec8503066a))) (q (q (w 0x1cf43ca84df0f8a 0x1b9445684950ee2 0x1bb435286e31092 0x1fea205c8090ae6) (w 0x209420585038bae 0x20bc40481f10fd6 0xc4633a83108817 0xb0c24985ef0619)) (q (w 0x26641e282cf02a2 0xda426f87c50506 0x21943b8873d0f2a 0xc2437686a50dd6) (w 0x140c167c5730dde 0x1b94474840b1346 0x1c5c40481f10ae6 0x209424a882f08ca))))) (q (q (q (q (w 0x166a1e2c0190fd6 0x174c1e2840b8be2 0x1b3416583c58d9a 0x140e23387928927) (w 0x137c3e281ff059d 0xb3e2b986eb092a 0xb3c3fd8333138d 0x20ac3f5882f1012)) (q (w 0x124c28183a50c12 0x1b343c98019104a 0x6ca00cc3f1078a 0x262c2e241b38a0e) (w 0x46408d8252859f 0x124e0bc8054878b 0x1f1a1e8c3d10395 0x1aba281ca01126e))) (q (q (w 0x11cc54545d3892a 0x13d403e82568bdf 0x14ac2f781210246 0x11ce26f801908e6) (w 0x1a621c0c4490701 0x48c0e045f1935e 0x6423984e30bde 0xf462de83d08383)) (q (w 0x26aa0e0c0190382 0x15400c852b03c2 0x70408284e3059a 0x1541cc84f28383) (w 0x4ac0e042cd8a56 0x1b62095c019059a 0x7a40e0c3ff073a 0x144027818109e6)))) (q (q (q (w 0x641e8852b0256 0xb3603a84568257 0x13ca22bc3ff0db1 0xf442958a530382) (w 0xe020e0c0191516 0x16cc45e875f0aba 0x7aa1c0c0190362 0x212a0f5c04f06fa)) (q (w 0x4ac1e880a714de 0x6429584f500fa 0xe02239c1c1009e 0xfc271804f0dbe) (w 0x6c44f7829c8703 0x3c0f2847d0956 0x41403e84730702 0x4ac0e0804f0696))) (q (q (w 0x6429584f5042e 0x7ac0ba8048820b 0xafc5354049814e 0x22b4203809904ae) (w 0xb5c40385730dca 0x5d40f2847d0362 0x13d4082804903d6 0xf44295812b0382)) (q (w 0x29c14e40498032 0x243403e811f04ae 0x1c8c16480fd0302 0x16c203ec5070a12) (w 0x1b7c2d9410588ee 0x47e22b839d09f6 0x212c2d98a5913dd 0x155c284807d023e)))))))) (q (q (q (q (q (q (q (w 0x641e8852b0092 0x1f426f821080fb 0x15cc37288e909fa 0xfc400c83d10092) (w 0x8f41f685668093 0x18203ec71708ce 0xc4208fc2f10e6e 0x7fc55f809d0bd2)) (q (w 0x137c3e182831332 0x6c416b852306d2 0x204445b888f048e 0x20a440389a307ee) (w 0x1db43c888230fd2 0x246c35283090e72 0x1bbc47488ad10ca 0x1b9437586e30dda))) (q (q (w 0x16f434383f10ae6 0x17aa095c0490032 0xd343e185cd03fe 0x106c26f82470492) (w 0x2a545278523116e 0x1db441187e91052 0x1a9440880750e72 0x1bac37186ed1236)) (q (w 0x4ac23b83f10ae6 0x12434380190b7a 0x60617b84be8257 0x16c40d881c18a72) (w 0x14e417a85b283cb 0x27409384bf03d7 0x26640ff828314b2 0x223c42587c3048e)))) (q (q (q (w 0x204429184df116e 0x1fa4414880707ee 0x1ce43b687911046 0x1b8c45688651236) (w 0xfc42b986e50dd6 0x12409586870032 0x79652c81e4813b 0x8462d8854b0c0d)) (q (w 0x84411ec9930e2d 0x544ff869a8423 0xdcc0058009001a 0x1f2188c5150a72) (w 0x102a03ec7170a22 0x8f41a5c6071146 0x27600c812b013a 0x201c3fc833314d1))) (q (q (w 0x12ec12f88b68257 0x16f41f8812a84bf 0x293c2f543818032 0x19441a6883b088a) (w 0x1f0c13c81870976 0x208c4088a950fae 0x16f439c876d0f22 0x1b9426f8551035a)) (q (w 0x1a9437588651192 0x15cc1fb80190dda 0x124343838107e2 0x4c45284381813a) (w 0x26644478a190bd2 0x1f0c527841d0506 0x1db44118811152a 0x4ac26f88290e72))))) (q (q (q (q (w 0x246c352830900ea 0x1bb437788e910ca 0x15cc37286eb0dc6 0x16f41c0847707e2) (w 0xa7c02486870032 0xc442d84131813a 0x21940d882f314b2 0xfdc04e85730dd6)) (q (w 0x6c21c0c0190262 0x241c3ba445785de 0x8f442e447385de 0x4ac03e8846847b) (w 0xe0423d847d0622 0x1bac2718865013a 0x4c41fb83f10ae6 0x434423407d8032))) (q (q (w 0x20344478a131052 0x207c3c487311006 0x22b41fb809d0092 0x1a94371891b0dca) (w 0xda41f885730dda 0x2afc528412b80fa 0x223c28a85b705ae 0xa0c4cc8a191386)) (q (w 0x201c3e18a950fae 0x1ce43b687911046 0x1b9445688e91022 0x1b8c48d86eb10ca) (w 0xa7c2b986ef0612 0x8f400c845707ee 0x4c404e80490d0e 0x1f426f83f10032)))) (q (q (q (w 0x2f42fa423d8256 0x293c4cc8a19111e 0x1f0c54a87d7083a 0x204439c876d1046) (w 0x1c5c423431180ea 0x11cc18843819326 0x4ac11e847b08fa 0x246c352807d09be)) (q (w 0x1b8c37688e910ca 0x1a1c2b986e50dd6 0xe041f883f70092 0x12600c809d0262) (w 0x1de203ec34d0e55 0xbdc17a809d94b2 0x4c631487d48257 0x20b211ec5390b65))) (q (q (w 0x1c8c10b43118092 0x642de8210842f 0x1e0422c81ca8423 0x4341a543818456) (w 0x19ec1a3834f1346 0x22dc2ff86a10d52 0x16bc1c088270c42 0x1f5412082110742)) (q (w 0x12543c687350256 0xfc440287e71042 0xc442de83f7101e 0xe82086c0490032) (w 0xc4408681b11276 0x272086c0490032 0x16f42da82f105e6 0x4ae178893a813b)))))) (q (q (q (q (q (w 0x434188809d0742 0x26a200cc0190092 0xd1c024c62910ce 0x4360988820813b) (w 0x4c63f485c70fad 0x16d20d8c2410e11 0xe6c37941c18382 0x1c5c22d86f28423)) (q (w 0x85409481d88623 0x16e2094c30b061a 0x19c52541d985ea 0xd2e051805e842b) (w 0x1c5c22d850d0769 0x191448786b88743 0x115e2fd856f10ca 0x1dcc199806f0d69))) (q (q (w 0x11ce28a87ef0ffa 0x115c3f482410fad 0x145423988230d0e 0xfdc26e84db03ca) (w 0x79600c85bf0b62 0x1fe43e1809d0fad 0xfc40f2409d8fd2 0xb9e17387dc83cb)) (q (w 0x204222bc9fb1021 0x26fc4ff847387ee 0x2a7c50f86330dfa 0x136c41888290ff2) (w 0x796411801903ca 0x2a414c84410265 0xfdc49088108267 0x6426d87f9153e)))) (q (q (q (w 0x640f289251062 0x5ac4cf41e59046 0x8c42ed888a89c7 0xccc3fd452385ee) (w 0x228c2cd454b9012 0x264c38b88aa8abb 0x107440645b78b82 0x642db81e48b8f)) (q (w 0x17be341840483cb 0x17ba065c0cb031d 0x1eb22fac4950666 0x20c43eb88110e4e) (w 0x94a304c7e90bff 0xa6c2c5463390c6 0x2b2341c43b0ceb 0x197a056c08f0226))) (q (q (w 0x27fc1b784a50a2a 0x12542fd885b0666 0xabc0e785f686df 0xbfc09682c1024e) (w 0x1734117861f0bd6 0x1f5c465888b0ba2 0x293c057834d069e 0x106c12082470492)) (q (w 0x191c3528a130372 0x1c0433f868b0c42 0x125432c86fd0df6 0x201c4188811153e) (w 0x1fa439c876d0f22 0xbfe41183f70896 0x187e12086d70c51 0xdbc42c86290a41))))) (q (q (q (q (w 0x17ec2b788650c8a 0x70440887d70482 0x1a1c3f48823100e 0x161c13982d7124a) (w 0x296443c81e507ee 0xbfe17f85bf0b6a 0xdfa1b7c16b1109 0x179a290c34107be)) (q (w 0x161a2f3c24104ee 0xe2427c465f851a 0x186407c46418c82 0xbfe2db82fe81f3) (w 0x186637e867f0c65 0x24822f2c3410bc9 0xa6449346a385be 0x146c0c589e88d8f))) (q (q (w 0x1b7e0a5848c8d9b 0x236a263c14b098d 0x112379c2dd0296 0x10ac04a4045841e) (w 0x83e1d38ac6812b 0x7721d3c29f1065 0x150c08f442b8832 0x1c2614f875a823f)) (q (w 0x2662385c4d10f05 0x14c0b44715893a 0x8ce119852282d3 0xd7a106c0530419) (w 0xd3c48e435f8a8e 0x5e25680168a47 0x10a038c071098d 0x6c097404380ea)))) (q (q (q (w 0x12b60398a50825f 0x13ec50683b30645 0xb1426683210456 0x2ac448585b10902) (w 0xd7a082c53b020a 0x3c065435f85ea 0x6e00d82cc8197 0x24006800b0d35)) (q (w 0x50409b8352859b 0xf4270895d0912 0x16fc11e41378886 0x15a41dc8562847b) (w 0xe061c0893a86a7 0x1f5c12082d90b01 0x204439c87910eda 0x16fc26d858704e6))) (q (q (w 0xee404e88108773 0xee617a823c813b 0x131e2ed827f1115 0x11ec1b2809d0772) (w 0x16dc2df82ff08fa 0x20c449087f8813b 0x18a22b1c3a71022 0x1f5c3e186591382)) (q (w 0x17fc2b181371062 0x2a7c06d81b8826f 0x4dc46580af1062 0x2742db87530d56) (w 0x190c2f3409d85fe 0x16dc3f440db9306 0x16dc411409d813a 0x4dc24a809d026f))))))) (q (q (q (q (q (q (w 0x4de1208834813b 0xbfe0a981510141 0x264c38b855d0c0d 0x274416855d8b7a) (w 0x179c30680068ac7 0x1082003c15304ee 0x7cc0e7830f0296 0x1874160812d055e)) (q (w 0x91c2e285cd12de 0x1cd450985fd0492 0x191c40287690f1a 0xc2433f844b069a) (w 0x1c043528a4f0e06 0x1bf4345841b083a 0x208416f86590df6 0x158c24a880f105e))) (q (q (w 0x27604e87e71042 0x4da0e7c2411429 0x136c2c54137892a 0x1232187c443055f) (w 0x2204031407180e2 0x158e1cd852d07fa 0x11a443687110b31 0x15a62e0879708ce)) (q (w 0xe6c2a088811499 0x47c1ce84fa8bff 0x19d208fc54303ce 0x40c568460d89c2) (w 0x53c246411f823e 0x11f417985b4829f 0x1a6e48988288c87 0x23b2355ca9b03d9)))) (q (q (q (w 0x163e13f85db0b1e 0x12fa393c3eb0705 0xff42b1806100be 0x14bc0f389aa8ac7) (w 0x2742db85628e57 0x1adc3eb45638ae2 0x1ade41188310f86 0x1daa2b1c3ff0ac5)) (q (w 0x2c08082bb0366 0x7a439589ab0a5a 0x15c404e85630367 0x1cae12285cc8ac7) (w 0x17e41d781610751 0x2241a685eb12de 0x1a9420e841b149e 0x1bec380868b0d82))) (q (q (w 0x224428084ff0dfa 0x20a450f85230b42 0x1a1c39c88310f22 0xd340b0824a875f) (w 0x107420d84eb0112 0x1bf437d868b0d82 0x20a450f889111c2 0x1a1c39c88310eda)) (q (w 0x27d42df824b875e 0xa7c2b185b704b6 0x17e62258571013a 0x1cbe20e89eb0b49) (w 0x17e62db85f91045 0x1a9420d8a4f00f9 0x1bf437d87010d16 0x248c448850109fe))))) (q (q (q (q (w 0x20c43c8876d1052 0x19b203ec3af0e72 0x13a41a68393088a 0x1a2c3608a130836) (w 0x224437e86fb0cfe 0x1f5c4918a1f0a46 0x1ce4418876d1052 0xa7c225868700fa)) (q (w 0x158c2fc8571013a 0x1f62db88230b6e 0x201a1d7c5bf06c9 0x1f62db83af00fa) (w 0x208c12d844b0495 0x158c2b8809d053e 0x287c35b424b8b6e 0x16dc2b1824b1062))) (q (q (w 0x190c25f407d80fa 0x1f418f85bf14b2 0x1f62db8571013a 0x1f603e85b71021) (w 0x1ef2125c63511c1 0x3244a44445941e 0x1f61fb807c8ac7 0x88e23082230b49)) (q (w 0x88a230c67907c9 0x89c11f4223914e 0x239a113c56b0ac2 0x80c15d456b89b6) (w 0x17e626e86828407 0x1fa43e186290fad 0x1ade4d087ac8d07 0x1eb43e184350fad)))) (q (q (q (w 0x1cc640888230ff2 0x118a3a0c3fd00c1 0x1dac15880450766 0x1d4e24e84ea8563) (w 0x726270829b0391 0xf6626283d90991 0x8c626482310985 0x6740b382b30f09)) (q (w 0xdc264419d898a 0x1f426783fd006a 0xc3c255403587fe 0x3440ab81448567) (w 0x1894159829901a3 0x144091832689c3 0x59c264836309c2 0x40415c82bd02ca))) (q (q (w 0x256c0ce800b0a52 0x1f426780350026 0x28ec20d419d87fe 0x1f2a270c8110fae) (w 0x1384418475f9246 0x18c0cf84e18682 0x14cc1ec84c306ba 0xffc03e84cf033a)) (q (w 0x13120cec3f70ad2 0x8c611882c50f1e 0x17120d9c1b30069 0x8e4256896f0692) (w 0x9d418580bb046e 0x1f0c0dc8a4f0836 0x1ce43c8876d0fae 0x1a2c35283091022)))))) (q (q (q (q (q (w 0x168c37e87010e06 0x1dac1d282399062 0x14540b382bb057e 0xa7c261887f0992) (w 0xaca1a4c159099e 0xace007829702ea 0x29dc0288a75064d 0xc9e00782bb02ca)) (q (w 0x56426285150471 0x13042b24239857e 0xe941f5823f0472 0xc9c3b582c70562) (w 0xfdc1a483630566 0xa7c11889ed0202 0x4c2b4819d05ae 0x1f4267803512b6))) (q (q (w 0x21141ec41b38366 0xd44ad81b300ce 0xd603e84cf033a 0x6760f0850909e9) (w 0xd20d9c6ab0579 0xfdc1ff83fd0e66 0xf5c1ed84c28473 0xace17087d68563)) (q (w 0xbf40b384e10991 0x4040a18141057a 0x8e44ad800b08f2 0x1f426785690562) (w 0x1ef415d4035806a 0xac603281b28473 0xc9e2a2835d0985 0x5521a4c2f10d79)))) (q (q (q (w 0xd54261435d878a 0x1bd21e2c54700c2 0x151c3b744c18532 0x1386009800b06c6) (w 0x29642b2c5310f09 0x1f426785bf063e 0xbcc158431f806a 0x190a2b4c1010563)) (q (w 0xc7e01a831f0b7e 0x1c322d1c53f09f5 0x12f4434464392ca 0xa460cc82910d57) (w 0x15920cbc53f032d 0x11c4d4453f899e 0xd1c0c3827b0172 0x4cc21a8698808f))) (q (q (w 0x15960138270886b 0x21e237ac2f51119 0x16fc51247338a62 0xb1c10082ba8edf) (w 0xf8c51742c794c6 0x1d2c1158ab087c7 0x155c27a47738b46 0x6d416282291562)) (q (w 0x14ec3b9839d06c6 0x30606085728ee7 0x1fe23bac04101c9 0x1dde41188110d36) (w 0x1eaa1d5c3ab0915 0xbd40ca4007800e 0x66e17a819a832b 0x7123c1c4d10031))))) (q (q (q (q (w 0x66438941c5807a 0x1a411889008e27 0x5bc357478580ca 0x98449f841a82df) (w 0xdf23c4c63f0d16 0x11dc23d847d09c2 0x246c20d88108f1f 0xffc1e247bf8dc6)) (q (w 0xf163c7878312b6 0x15cc371891b0385 0x20b42ae8477078a 0x14040b747838aba) (w 0x2f441e84210bd2 0x1eb205ec34f0176 0xa2c0be86510086 0x9b413887c304e6))) (q (q (w 0x268c05e87d7032a 0x20a44118a4f069e 0x1d405786870426 0x230c20d841d151e) (w 0x22b4464891b0d4a 0x1bac37186ed11d2 0x15cc17888070dca 0x4ac3c18369078a)) (q (w 0x4ac23b881107e2 0x1eb2021c12b105a 0x108413680b70516 0x1fa4098824705ea) (w 0x17f404480af0426 0x20a445688c3093a 0x1a94411841d00ea 0x1b8c37687bf1236)))) (q (q (q (w 0x157440385730dca 0x11dc1f88043013a 0x15744084043878a 0x2562021c4770086) (w 0x23dc265835306f2 0x16fc267822f044a 0x14e4021807d047a 0x2652021c47b07e2)) (q (w 0x16f41c040bd84f2 0x1efc2b9412b8a86 0x1fe03f874082df 0x1f5a095c12b0085) (w 0xeac23041958362 0x101436f848b0baa 0x22b4352834f068e 0x15ec37286ed0f7e))) (q (q (w 0x1d443be87e30f8e 0x230c03a81948363 0x1bb445688490d4a 0xd342b986e50dc6) (w 0x208c0b7802f069e 0x201c40882130362 0x6c61f88806832b 0x284c32886c9002d)) (q (w 0x1f0c138828302fa 0x293c05784e50b06 0x1d446182f500fe 0xd3420e80af0336) (w 0x232448d86a5005e 0x1bb43df88e9115a 0x208c37286eb0dc6 0x27409581950362))))))))) (q (q (q (q (q (q (q (q (w 0x11dc021811f078a 0x47c04e857307e2 0xfc423b83c50086 0x1fe23b812b1022) (w 0x6d427d84d50c5d 0x11dc117822b0462 0x1f42a1847d08f6 0xac4bd411f87e2)) (q (w 0x1fc08f823c8257 0x157425f40438086 0x10e021847b08fa 0xe0a03fc8b90609) (w 0xb042f4411f9472 0xc2c0f982a88457 0x14e443742318582 0xf74098423d8086))) (q (q (w 0x7ec3b941318dc6 0x8bc03280690f0a 0x15cc41641fb8d7a 0xd2417a81fb0262) (w 0x8f420c80430d7a 0x7f40fc86ae83f7 0x22b4461810f12de 0x16e20fcc5730dca)) (q (w 0xaa617880430a72 0x652098c1310ae5 0xfc411e853903b2 0x7ec02182a90832) (w 0x4b60968230832b 0x65611e81951059 0x6560ca823d08e5 0xdf426284d509c1)))) (q (q (q (w 0x1f42a3806500d2 0x1f435e822f07e2 0xfdc02183f1032a 0x7ee19987f6832b) (w 0x251a118c19307b1 0x8f6199894b0dfe 0xbc01586f70eb9 0x171405d841c8553)) (q (w 0xde60cc878a869f 0xbc015841f0eb9 0xe06062840c86fb 0xf1650988b11345) (w 0x24e4199870b0ff1 0x10c29885b905e6 0x1574098855d0362 0x1ddc0e287c287b3))) (q (q (w 0x16d428a85551386 0x11140b380d10b72 0x3c15c82bd0592 0x12fc2b4810105e6) (w 0x34634381950086 0x12b40fa85010d5d 0x16e416b8abf0616 0x17cc0fc80d10a6e)) (q (w 0x223c56189a30d9a 0xa7c02187911052 0x219447488230d0e 0x230c37783090dd6) (w 0x246c1be86e5115a 0x1f5c13c85770dc6 0xf642ae80190362 0x1574098855d1022))))) (q (q (q (q (w 0x22b448b87f88033 0x15dc01f86e5070a 0x112440382730512 0xd9c0b383810306) (w 0x15a40808013057a 0x154429885370b1e 0x10c0d682ef0b6a 0x96c1f8855d032a)) (q (w 0x15740d8403f8032 0x4c6268851681a3 0xde44b781ff0f85 0xccc19787f9059e) (w 0xc245098405157e 0x1b8c3778247115a 0x15dc41d86e50dd6 0x1fa43b687390f22))) (q (q (w 0x236411880328363 0xa1414187ad0f86 0x20a41ee81b0838b 0x12fc19381c505ae) (w 0x10c29885b905ee 0xfc00c8131032a 0xdfa098c0d10aba 0x208c24e877711ea)) (q (w 0xca420241b19052 0x21941c084490362 0x79437286eb115a 0x16d42dc85530a2a) (w 0x4c401f84bf05ee 0x15741f8801901a2 0x1eb20d8c043032a 0xbdc0d885cf0702)))) (q (q (q (w 0x157400c8195097e 0x75428d88768033 0x1724338883d041e 0x101436f832f0002) (w 0x91c3b687390f22 0x1b042fe86a50492 0x127437286ed115a 0x641e088291046)) (q (w 0x344098803f0fd2 0x662b9844b0aba 0x20b201fc5310b71 0x25ba00cc55d0032) (w 0xf4400c40d1869e 0x6c629585b88263 0x12fa0e2c0430032 0x714098819505e6))) (q (q (w 0x27c20e2c0190bfe 0xbdc19041e58622 0x277a0fac9010a76 0x59c0d141ef83de) (w 0x155c1b184f5036a 0x68e29d84d109a6 0x1b8c42480bd0fad 0x64c1a58990817b)) (q (w 0x15dc5138273067e 0xd8c0be87e9017a 0x4d40d18a43098a 0x16c416b83fd0c56) (w 0x10c480853b0642 0x4c40e28019032a 0x186c096832c817b 0x62c0c4883d0176)))))) (q (q (q (q (q (w 0x15640398abf04c6 0x223c561824105b2 0xc2446187d706fa 0x22b432388491236) (w 0x15dc37286e30dde 0x1cc13c87d680e7 0x1a52039c8070fd2 0x1cc411412d8482)) (q (w 0x71422580bd1022 0x6c2039c3f10262 0x6403981310302 0x1312039c043032a) (w 0x21f4108874b07c2 0x29d40f740bd8736 0x13ec10b838907fe 0x1cc1cd854100ce))) (q (q (w 0x1ce0e28019032a 0x49404c80a7000d 0x1e4c18886b10a16 0x1f9c40781e50732) (w 0x1de409d81350a76 0x20b40fa87d51202 0xfc4039809d032a 0x2f400c81c50086)) (q (w 0x1cc04e853b0b62 0x10c1f88019038a 0x28b4050400787ee 0x1ce2df80068033) (w 0x26ea04eca7514ed 0x1c03e804300e6 0x24d4130400787e2 0x2400586a68087)))) (q (q (q (w 0x150c0ec4073801a 0x176c13f807e817b 0x49613b87aa80ff 0x1672098c1fb1009) (w 0x3b20c0c71b0a9a 0x2ac14c84410ef6 0x122c19485e481db 0x246c35284050836)) (q (w 0x1b9437186ed115a 0x8dc16d8a868317 0x21a40cc84bc8327 0x68e1de846e832b) (w 0x6c624280070911 0x7162b988a51221 0x10220ecc1410361 0x135c14841e589c6))) (q (q (w 0x7d6225840083df 0x17f20fcc0451175 0xdec02041fb893e 0x84616a8054841f) (w 0x1e8a10bc3a71329 0xb843e742319342 0x9de19987f8846f 0x99e4ca8a7104cd)) (q (w 0xa4650d83a70bb9 0x5f426585150a05 0x188432286fd04ce 0x99e14882410ade) (w 0xb2616b82b70521 0xaec15b813b15a5 0x26145408370859f 0x201c40882770072))))) (q (q (q (q (w 0x1fe43d687c30fae 0x27f424b826685ab 0x169437e868b0e3e 0xd0452187d71062) (w 0x2a24139829105aa 0x99e267844715b6 0x1f5c1ee81cf0fd1 0x1a2c20d83411486)) (q (w 0x204414885a50dfa 0x99c14c863b1062 0x13043044267899e 0x14a43d442d584ce) (w 0x39c37e84970f12 0x1e743d182411246 0xc46148879b0f5e 0x36c3ec88fb0e11))) (q (q (w 0x18fc021432182a6 0x248c52a86fd0a52 0x204c3e68241039e 0x26943e340438642) (w 0xc4414880430fbe 0x130416a863b04e6 0x8e2021c4cf04ce 0x16643888a75022e)) (q (w 0x8e62e087970596 0x1f32133c9a50fad 0x99c40982d59246 0x54c246869d114e) (w 0x201a133c0430472 0x51c0728099080e 0x10420e848d015e 0x1a2c33f82990982)))) (q (q (q (w 0x1eb438086a50dfa 0x99c41887d71246 0x1fba021c0430472 0x1f3426089230bb2) (w 0x10c3fe87a31026 0x23ec491404384ce 0x1f5c418815304cf 0xccc45743118f5a)) (q (w 0x10c36383108643 0x5241f1432d899e 0x29244bc819312fa 0x199430b83090d3e) (w 0x1a0434288ad1192 0x1fec2a58039080a 0x1dc43ca87c50fd6 0xccc3e441498e7a))) (q (q (w 0x19fc45384051246 0x52424686a10d3a 0x20220a4c1530522 0x54c0a487cb04ce) (w 0x99e2ec89228327 0x1e6c3d787a10f3e 0x8e426786c70326 0x2b6c21b863b04e6)) (q (w 0x224a021c043065a 0x2e454841938026 0x20440a989830072 0x1eb43e187d70ff2) (w 0xcb652288308173 0x1d0c05c434b8fae 0x1f344e482308173 0x6bc27180de869f))))))) (q (q (q (q (q (q (w 0x123406fc6a10c22 0x1fec14081530072 0x1cba0d7c7c50f5e 0x1a8434e868b114e) (w 0xd9e0a987ac86c7 0x2e40d783630d6d 0x18ec06986f90866 0x37a0d7ca890ede)) (q (w 0x8c4140803902a6 0x6bc3dc8a670fde 0x34c37c84330172 0x2e60f78a890c76) (w 0x1eb206fc34f1025 0x1dbc06fc0df0696 0x2a2421980d30c76 0xcb43d640b98172))) (q (q (w 0x2364207870681a7 0x2bc1a0825504a6 0x101c0dc841b0132 0x1234350867f0d16) (w 0x1eb43eb880702a6 0x18ec05c80d30832 0x1292069c4cf0ede 0x20a42d0844d09ce)) (q (w 0xc7c521881b07ba 0x196420d87e90682 0x229c48d864b10b6 0x9dc202867b0d02) (w 0x34c26088071062 0x18ec05c84cf0ede 0x54c519848c81a7 0x10dc3d68277035f)))) (q (q (q (w 0x18ec06988110d8e 0x2e440384cf1512 0xb0c11540b98c76 0xfb4029823e81a7) (w 0x8c632487008457 0xc7e1c7851909d1 0x279451a813506b9 0x2a406341358532)) (q (w 0x31e219829901da 0x10e05c828d0085 0x822097c12f0b41 0x1832115c3530456) (w 0xa5c05c432d8882 0x13c0f0874e852f 0xd3e21b83848697 0x25fc29f89c506e5))) (q (q (w 0x19ec45388891246 0x23b41158515080a 0x1b741998369098e 0x340058009060a) (w 0x26f4491435d86ca 0xd742df897f06c7 0x1b7419984c711da 0xd76005800d0012)) (q (w 0x131c476826712fd 0x2c00680090dba 0x12411c868e84cf 0x1b640268015068e) (w 0x137418284c711da 0xd742678373092a 0x99c006800b0012 0x99e09986988093))))) (q (q (q (q (w 0x23b401881ab0869 0x1241f78015098e 0xdcc004800b001a 0xebc349435d8a7e) (w 0x24005800d06ba 0x131c018813286bb 0x2c006804907de 0x137433a43718012)) (q (w 0xdc6024844106e2 0x25fc2638a4511d9 0x541b8869906ba 0x1a62024c04907de) (w 0xf7c170832d11a2 0x10f4463838712fe 0xb3426d84c711da 0x2401b80310092))) (q (q (w 0x25fa196c00b001a 0x131c4768a45075e 0xdc018834e86bb 0x136c005800d0012) (w 0xe1a1a7c049059a 0x110c2c681c90abe 0xd3c00a835d0d32 0xdc018827f065a)) (q (w 0x136c005800d0012 0xe120e4c049059a 0xc402482cd09b6 0x2c0068009006e) (w 0x110c4d28698865b 0x5402482cd065a 0x99a196c4c711da 0x248c37e868b1306)))) (q (q (q (w 0x540e484c711da 0xb3401888c712fe 0x2c004832d0092 0xfbc1a74015801a) (w 0x282420e4015802a 0x542b987788063 0x6d424b80728093 0x34004803704fe)) (q (w 0x1fc36d40738016 0x6d6285859c80ff 0x248c2d2898d0db5 0x2c00485db04fe) (w 0x12437188a7001a 0x106c18d83948093 0x12541b941c9889a 0x113a039c5fd00e6))) (q (q (w 0x1cec2f8426781de 0x266c04c86d90596 0x1de413c800b0012 0x1b9218dc00d002a) (w 0x1de413c857700e6 0x904024897f002a 0x24005831b0d1e 0x2c004807f001a)) (q (w 0x25fa039c1ab001a 0x1cc36e8049085a 0x12fc005800d0012 0x5ec16885de80e7) (w 0x1b7203fc00b00e6 0x2b7c42980991336 0x23b4314868f0596 0x24006800b0506)))))) (q (q (q (q (q (w 0x543bc8073060a 0xa0c57685de8357 0xb5c00a8779060a 0xa2c34c827f04e2) (w 0x2c03985db031e 0x2124257807f0356 0x93c37783090dc6 0x1cc18280150ef2)) (q (w 0x22ac53a871080ff 0x13f4441816b0b7a 0x1fe25f88e900fe 0xc1400a82830ef1) (w 0x1fc37241ab80e6 0x543bc81ab0af2 0x1fc2f0897e80ff 0x1de403983050506))) (q (q (w 0x235c4bf431b802a 0x1cc182828300fe 0x1012039c0150ef2 0x2634039407f8756) (w 0x176c13f831b0db6 0x1ce006800b0012 0x16f446689170db9 0x15e437288ad0db2)) (q (w 0x543bc8899059a 0x1cc1b9827f0356 0x2c0068009006e 0x1662004c04912fe) (w 0x83c217400b85a2 0x4d405a80c9037e 0x1f22006c6c70876 0x1f6c3f7879f01b6)))) (q (q (q (w 0x224c19284c8802b 0x229c3258ac8806f 0x1ce44389e08093 0x1ca06dc4070ffd) (w 0x59402540738596 0x1b9c02a809d0242 0x166c1de8487040a 0x362025c2cb0b32)) (q (w 0x23c106409d809e 0x2743b38055140a 0x16642cd83bd001e 0x119401a40d98596) (w 0x166c06c804b000e 0xc0201ac5c10596 0xf6c2da404b80d2 0x2206cc2150b66))) (q (q (w 0x87c2d241ab85ee 0x1c4c00441bf8b42 0x1692102c2f505ee 0xe44226420d8c6a) (w 0x8562988a5e841f 0x1f3213fc28b1469 0x1e9a166c7df0482 0xb463f187d10bce)) (q (w 0x2217bc3590ec1 0x2a4a182c5350a66 0x130a18dc19909a6 0x184004432589e2) (w 0xff402fc05f00c6 0xc8c192406187fe 0x9a400440638766 0x1f1431487ea84d3))))) (q (q (q (q (w 0xc8e3ad88250fb2 0x22192c4810011 0x19ba196c2f305e2 0x4ec180434f8786) (w 0x2b521aec2bb056e 0x50c004437185d6 0xdce2d885b30de2 0xde61fd83f900bd)) (q (w 0xdee27a83d509f1 0xdf612086d71329 0x32025c0670095 0xa4c51a80b5113e) (w 0x215c26d87fa801b 0x2024412800d1026 0x1fec221858b001b 0xa4c412881310ae))) (q (q (w 0x14bc00443858806 0xa2435543878a5a 0x221e8c19909a6 0x3820a0c3d70282) (w 0xf6c0d840e1815e 0xf66145825287ab 0x28c42cc43db814e 0x50c0d843df8b2e)) (q (w 0x476053811c87c7 0x1662118c2310cb1 0x10720d1c59b0346 0xd9411343ed9442) (w 0x1e4c2e08053076e 0x89e2e085970b32 0xc8a04ec4010139 0x18842b786fd0c8a)))) (q (q (q (w 0x212435c43238d0e 0x129c49786a90666 0x1f621fcc6870caa 0x5ac1fc87eb0482) (w 0x27421b832314ea 0x13404e43238086 0xa3401a83650646 0x1414022871109fa)) (q (w 0x89c28886e70e2e 0x1162e085850b0e 0x240d8853910f1 0x16cc0a185b0813b) (w 0x170402288aa844f 0x5260a4879a808b 0x2332173c2e71011 0x17044eb43238b82))) (q (q (w 0x245c530867a86cb 0xd426d838507f3 0x11426785c113ae 0x209409b87ea870b) (w 0xe141fc88130fb2 0x136c26785c113ae 0xdba09bc035008a 0xa3433180b111d2)) (q (w 0x1ebc1268111092a 0x100c40987c5104a 0x136c26784dd07f2 0x44609b8035008a) (w 0x13743a183630291 0x4dc022833309b6 0x18f20a4c0350806 0x1fac3d787d90e86)))))))) (q (q (q (q (q (q (q (w 0x17040a487c5104a 0xccc02284cf09ba 0x52601a8291026e 0x190c0b184271115) (w 0xa3447980b10196 0x170409b81110292 0x100c02284cf09ba 0x92412380708163)) (q (w 0x26fc31086a510e6 0x1bf438087ef0d16 0x1c743ed865913ae 0x8e43f984950f6a) (w 0x1fec26784dd0b82 0x1c602284db0162 0xd434e8a110fb5 0x1c43cf8153091a))) (q (q (w 0x11426d80b10ff6 0x111c479801480e3 0x8e402284db0b82 0x1c402684dd0806) (w 0x8cc1c04015808a 0xedc2b38537013a 0x7ac2ca823f07be 0x1342db804509ba)) (q (w 0x17044c988ab0532 0x44616c837c8163 0x1f6c058861f0f91 0x1fcc24a8015006a) (w 0x136c26784dd0f6a 0x560388403008a 0x27ec3e882410fc5 0x17bc16683330bde)))) (q (q (q (w 0x145429586870666 0x2c406c809d044e 0x100c02284cf0b82 0x4de00a8071009a) (w 0x14ac27983b107bd 0x170434381cb0a0a 0x5262db8045099e 0x11426e8239026d)) (q (w 0x136c22388f2826f 0x4dc0268403008a 0xb42119c0710b82 0x222442482cd13fe) (w 0x1454202867b0bde 0x52404e82270666 0x4dc01a823301b2 0x1704038804d002a))) (q (q (w 0x562018045099e 0xdf43fe804d05cd 0x125413d8241008e 0x1f2c3d087dd0dd2) (w 0x136c26e87ed0f6e 0x233401a8015008a 0x233440040478b82 0x11426785c1008e)) (q (w 0x4cc1b28047802a 0x11c26e804100e3 0x114267880109b6 0x18c4316409d802a) (w 0x4de1a389a90d76 0x125409b89d70ff9 0x17043f687b70f96 0x5402284db09ba))))) (q (q (q (q (w 0x11c038809d008e 0x11426d84dd0082 0x170446687ec808f 0x1c600a804509b6) (w 0x2761a3889d0c59 0x111c05886a30019 0xc8c40087fd11e6 0x11426d84cf0b82)) (q (w 0x360388047002a 0x170400a88cd0fb9 0x11426e8239001a 0x54c50585a4801b) (w 0x5ac16f80390502 0x1fb43db87dd0f42 0x32c21989530956 0x288c01a828d11e6))) (q (q (w 0x17040068419009a 0x11426d84cf09ba 0x1052006c047002a 0x6c406c841307ae) (w 0x2ac429d84b90286 0xd61c7886a802b 0x1164f783610829 0x11e2a085430011)) (q (w 0x22026c47f0cd1 0xa6c566407185e6 0x110433a40b18882 0x4de21e82ae8197) (w 0x5261ad840f06f1 0x1d9a119c2d304a5 0x162a11cc59b08da 0x2a4537424d8882)))) (q (q (q (w 0x104063813284f7 0x77c1bd839e818f 0x11ac373850d076a 0x804039413387e6) (w 0x4843738465014a 0x2429e833680e7 0xfcc02f40a5832e 0xacc418429b87ea)) (q (w 0x1940d880bc855f 0x10e421740bd80d2 0x25443fc42b386ae 0x3c06742cd8f86) (w 0x3e0078106819f 0x17a008c011020d 0x24402f408f811e 0x25e04b805e8123))) (q (q (w 0x17a081c10300bd 0x3fc02f40a38146 0x3fe1d0806080bf 0x4ca021c2970085) (w 0x127418f40ff81fe 0x4ce12d8216820f 0x72a04ec4950139 0xf8a0fcc23903f2)) (q (w 0x16fc4fa40d981b2 0x33e09f80ce842f 0x3b44ee80c502a9 0x1104054804101d2) (w 0x2c614686f90162 0x52062c00d0fd1 0xeb40d44015820a 0x42082c48b091a)))))) (q (q (q (q (q (w 0x3a049c0930272 0x1582049c0930272 0x1eb209fc4d107d2 0x2ad20aac7c30502) (w 0x3b6054844101da 0x275c0d4c8571021 0x287c22b4239900e 0x8e42df8831026a)) (q (w 0x208c02087f901da 0x20b43eb80b9061e 0xf743e1828304ea 0xde2076c15504e6) (w 0x90c0fd4155906e 0xa5e4e0893c83f7 0x132a05cc28d0171 0x132a168c305058a))) (q (q (w 0xde20ccc4d30332 0xa6412642d385fa 0xa6623f8324849b 0x12d2173c28b1555) (w 0x16d210ec4bb043a 0x61c088407180e2 0x9041d787b0861f 0x1254460431f818a)) (q (w 0xc8e3eb88230f86 0x16c42d982f10531 0xc96199875685e3 0x23a445681e50951) (w 0xd1e102896883cb 0x1a403281b10691 0x2dc059883e8693 0xbb417580088167)))) (q (q (q (w 0xa0406e4357856e 0x34418436182a6 0x122c290841a86cb 0x9b21b7c4050652) (w 0x22da1bdc9d314e6 0x11321bec49b048e 0x20fa1a8c3510792 0x105a1c2c7690e6a)) (q (w 0x343c643a18652 0x1d647e8074875b 0x1e603c81750535 0xeb206ec8ef01b9) (w 0x206203ac79100ea 0xd5c1ae43ad801a 0x1521aec06500ce 0x78402f80fb072e))) (q (q (w 0x14ac279405f83d2 0xadc02f80fb0a16 0x231202fc2f30572 0x3ee2688959044a) (w 0x2a3a1cbc2430e55 0x7121dac579133a 0x7163b4802d005e 0x7141dbc00d0ed9)) (q (w 0xf261478562838b 0xa4015815301b9 0xf7e0f5829881bb 0x1da20aac35b02a9) (w 0xf8e20c83b70552 0xa401783210ea9 0x13640aa402f8eb2 0x1d8c1f1875d005e))))) (q (q (q (q (w 0x22fc3b4402f838a 0x1da20aac759076e 0x1d240aa83b70506 0x5243b14155805e) (w 0x5543aa84d1038a 0xf8c3ae81c50ec6 0x1d4456f876c8293 0x101c13280990482)) (q (w 0x2254456884902d6 0xac2be86e50dc6 0x1d3413e802d0052 0x1da401787490292) (w 0x253a015c759076e 0xa1406e402f860a 0x3743a241498e8a 0x1da406482a881bb))) (q (q (w 0xedc3b48149076e 0x5260e2876311b2 0x23240db816b04f5 0xb401485750dd6) (w 0xa0c01583b70ed2 0xedc3b481490e92 0x5243a4828301ba 0x1da2014c3b70ed2)) (q (w 0x1d72016c3b7076a 0x9e4015802d07de 0xedc3b480290e9a 0xae26c80a48053) (w 0x1f9a016c4df06fd 0x2a740d140a5939e 0x187c3ea40dd8596 0x24ba0a4c7e70f82)))) (q (q (q (w 0x9aa0aac80704ee 0x2082067c26f019e 0x52641084950292 0x6de2b38981047d) (w 0x71637e89bf13fd 0x25ba132c0751081 0x1d42f4426b80ea 0xaa603a85ea84fb)) (q (w 0x15e014807500ad 0xc8601480750ba9 0xdfe03a80290be5 0xed601480750bed) (w 0xede01480751079 0x17321f1c0290b89 0xa40eb43f38052 0xa42e441d780ea))) (q (q (w 0xfe601485d087eb 0x1082000c0290001 0xa400b43fb80ea 0xa4012401780ea) (w 0x1d4011402580ea 0xa449640238052 0x1d403b43fd80ea 0xa403a864c80ef)) (q (w 0x1d4014858087ff 0xa403a89288813 0xa403a8974881b 0x105603a86c88827) (w 0x342095c0750255 0x5ca068c02900ea 0x1d4557417380ea 0x1d409744218052))))))) (q (q (q (w 0x1d4069412f8052 0x1d4014803481a7 0xa403a88b4806b 0xa403a8104884f) (w 0xa403a80b2820b 0x1d603a83848167 0x9aa014c029072d 0xf8c135438586fe)) (q (w 0x10be1f983b4872f 0x107a1b7c6a506dd 0x1bac432825f84be 0x9aa20fc6e31236) (w 0x3e60a8814b01f2 0x63a21ac0a5116d 0x5dc0bc828b0066 0x20bc35988248067))) (q (w 0x10ee4f087e0831f 0x6aa220c43f082d 0x19f418841ab85ea 0x115e33583b6888f) (w 0x11ac28783390375 0xf43bf80e888c3 0x3a60548295087e 0x239c16304a9))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760098308),(1,140754468831429),(2,1062978720179380399),(3,2089179),(4,13825851550),(5,140754468831405),(6,2072825),(7,981874339568910491),(8,981891931754954907),(10,1153061708111863994),(11,881445952768691939758376714258),(12,1274534089319424018),(13,12986859150448733290517),(16,130857387352233),(17,2804202359321729925138),(18,32705069070835729072779648942522450199650622390276),(19,117658147291287),(20,1787965339641208836),(21,1058472919515340958),(22,7969930299079227113641),(23,1044962120633344158),(24,69826371051542),(25,8486376072851028746393),(26,264946674236686412472698241028),(27,1044962121505898662),(29,30830375736082308503060484),(31,140203236507838),(32,13423149193),(33,139654688727252),(34,77077802691061419875950755),(35,140203773485214),(36,1860090012747423835),(37,139651869827254),(38,140754602877135),(42,13691617436),(43,222656339492894),(44,1396148323836420118),(45,10000212053),(46,25300754454),(47,9408979017502830321823),(48,1794210),(49,8744815164409612288203),(53,1441184869865873447),(54,855785096552456355),(55,27985092676),(56,9445881505703886545070),(57,9335047913925221064853),(58,614054530138126393590352691218),(59,2804179850669911670788),(60,14295572633),(61,139104060407995),(62,136904634491092),(63,193536864198733),(70,106663500767381),(71,106663500800149),(72,13020446869),(73,119857237680279),(74,14966522007),(75,13020446875),(78,56630687899686),(80,1243008891927830546),(81,106663500783765),(82,1116994974384062515),(86,116558635663509),(88,1121523315103948953),(89,215425143324316055107249823748),(90,118209782268057),(92,16711999671),(94,1148547111958536367),(95,10256632915856673923090),(96,66527702081604),(97,92369178271801),(98,16711630906),(99,9187437925391364587673),(101,1121523864859648153),(103,7896035226495579611288),(104,6936799508987732731775647410782212),(105,1769956439092584452),(107,1896063277583310873),(108,77380661299234236519628982),(109,1531343734301212692),(110,77380587503252942859231402),(111,1144052858179993752),(112,680113368560353342),(113,231454446207012),(115,69825565540402),(116,117111478624409),(117,207264854679577),(118,138554169950265),(124,27203635044604887640981508),(125,9445881510651823202479),(127,1139539913173803171),(129,986394983572717723),(130,12986998763134948573188),(131,13355929156956256428111),(134,93700901641122298884218921),(135,186922681475101),(136,441385202833874982),(142,8154433759264740941960),(143,12987552773519282045064),(146,1116976278525124663),(148,3568263526443546791099684667418792828747341842),(149,23576045938027306682605586),(150,66527366176823),(151,15386305002356517388309),(152,1117009269243183173),(153,11438125272444625674278),(154,1121514516997415048),(155,136903493492920),(159,9445804952208480526537),(160,122608902586519),(164,9150620990741029388408),(167,23622557721),(170,1135023667752484900),(171,10805805208),(173,195720317820963),(180,104466155413652),(182,23622967367),(183,138552827387974),(185,22971214066320769101824004),(189,94569275629730),(192,1139542112129949884),(193,1148520721666203814),(194,954852741670437013),(197,13909889977200597983317),(198,10846928735012546469922),(199,76775940166486703441641510),(201,8560329699376321839267),(202,1044962119492493481),(203,1058473471284469929),(204,1071983718196240553),(205,1148518522038804630),(206,130857655820461),(209,9445872496306011209884),(210,1035923583082487970),(211,1004420377399976102),(212,1135024760754446409),(213,140201558532279),(214,1148548761762881719),(215,5704810521),(216,122609909481630),(217,8633932013241286017178),(218,1139539913106489500),(219,77380034168479227015692456),(220,188033401536534),(221,8707854107422429356228),(223,25636626479),(224,77380661429852371689259191),(225,1540369626462601416),(226,1724939137335353417),(227,8560329682881567023240),(228,856757882518388721267054854220),(229,140754468823260),(231,69825565515831),(235,1039901975122980799827031769092),(236,122609909481623),(238,14295179350),(242,1878102206260617284),(245,140754602614959),(247,136904701305001),(250,117661972586587),(251,8120868941),(252,140754468823253),(253,229255355490339),(255,1914088669464338473),(257,103366643802266),(258,77077581330124838779936937),(260,9445804950007913496744),(262,69824827342870),(263,190222692999235),(264,918837690426007708),(266,140203236450505),(267,140204444147881),(270,1612345298024710191),(272,23622975519),(273,1860115304400994431),(275,140754603065503),(277,77380034150463729598578856),(280,8523481147),(281,139100570230932),(282,1071986469256175665),(283,981884782848458815),(284,77380550735862282511507529),(285,229254751510547),(286,9334894740954382245961),(287,97318457409704),(293,572015983461064726),(294,136904768659609),(295,25233924137),(303,1022646683928616487438674083895),(306,255039224581488759049782706180),(307,23220936795),(308,69823694150352510267965598),(309,1747438439814627332),(315,138551887568965),(317,117110270623897),(318,1769956437951479812),(319,118210252169369),(328,139650460467263),(331,170982581428279),(332,140202699579566),(333,1745058),(340,1783467236833591300),(343,139654889652287),(344,9408893422719886155930),(345,8191322756459869184150),(346,1053942376886517823),(354,113262516822174),(355,918837139931873428),(356,1144017671660322879),(358,76169706090022382229291033),(359,9372022453122037629098),(360,8560329694978141315230),(361,1040449724174753942),(362,1720492717614555222),(371,117110606323865),(372,122106156644342787438133278),(376,1153061708313059515),(379,130857387548873),(381,139650796044470),(382,1040435979809480854),(383,151734819397650),(386,16040911006),(388,3547457),(391,3800470664387001507881),(392,139654889652376),(395,188022327386179),(397,129208119910569),(398,1765455589385273416),(399,9408960976165882191912),(400,224855362748446),(401,9298194941130742546491),(402,1603340848153141321),(403,1148545463832142019),(406,140201558532283),(411,8781695141206379839646),(413,1720503712730833002),(414,1153051261945897136),(415,100066833408057),(419,9408884439712504668329),(420,1148544912935313583),(421,1139541563380555949),(423,10441334571815429300290),(424,104584111083676332162867266),(425,9445804950007779492016),(427,927844889882189994),(430,1144017671995867295),(431,9408879931715770310831),(432,1261030437330010120),(433,69824693174327),(434,17047691390),(435,16912678945),(437,25301082143),(439,1062255929409264250654676410453),(440,1058448729051619482),(441,1153061708312985787),(442,140204712902846),(443,1148531167496462499),(444,1761442),(445,8523323608043005337753),(446,27716444195),(447,213860246470686),(448,104465886863513),(450,23576857594774246886965252),(451,16040943774),(452,102266259726501),(459,22972025741072761161400324),(464,990910679572709445),(467,139650191056955),(468,7343049350197241128486661276581930),(469,23622950981),(470,139102851629146),(471,17114800297),(474,217708537167902),(475,215509513912350),(476,140204444147887),(477,1720503715952541823),(482,7181344845),(484,968374536541331609),(488,15503646889),(490,131406606549150),(492,103366375186580),(493,103366375219353),(494,16913350755),(495,1153061707306426551),(496,102266125508775),(497,1751936541212688388),(498,1513254010252525640),(502,1540335538514878551),(505,1787965338231652356),(506,1769950939722170372),(508,1805979736741134340),(509,255041944849009797557095907332),(510,69827109281877),(511,15237582620317727809566),(512,119861130461347),(516,255045269985381617836375818244),(517,139103859081404),(518,1751970081485447198),(519,1044962120432017571),(520,139103053717667),(521,225328059175747842285173432324),(522,4021867631413578399748),(527,13909308956220529885239),(528,25692219515670119061798916),(530,59380540809289),(531,213880648228971),(533,14430150777),(534,17114833109),(535,23576488659887275137712132),(536,117110606168217),(538,15238127599858473697378),(541,9335034390480813768762),(544,8117526769666905809044),(546,128654538793125),(547,9298280537014675095704),(555,181974409265182),(560,1139527817472065737),(568,1747441190875791432),(569,101166278271124),(577,139652943790294),(585,112161528783004),(592,229255490068565),(593,1153061708312830135),(601,8120508441),(631,1441182670104338464),(645,139104127639708),(649,66527366406217),(657,69825901289551),(676,16912679033),(677,1144030867007455301),(679,981894675970039877),(690,7896062248093343768728),(693,136903694819511),(695,28991832114),(701,25233924151),(703,3449189),(708,1153058408100200601),(714,1139541012685193369),(721,1058472919582498986),(724,572017632392757298),(733,195720318345284),(737,1585451792022995016),(739,1540359729783324694),(741,1441211808303480877),(745,66527702081572),(747,8120868937),(751,140204713017532),(753,8523817019),(758,25703440410),(759,53881774571570),(762,56630553681970),(764,136903627448473),(765,28454961202),(766,27985199154),(768,3252501),(770,3350805),(771,140204713017564),(775,1441185969646010393),(777,1677910021),(778,11806488197316097802265),(779,3547417),(780,210569094692949),(781,3219739),(784,28253634610),(785,28723396658),(786,136901949841574),(787,3252519),(788,1396172513293557801),(790,188023401275465),(793,186929594695765),(795,3514715),(796,3547451),(799,3449143),(800,1062978718233215141),(803,3416379),(807,846777896626626708),(811,193530690732152),(812,25636626491),(813,3416411),(815,140754200363191),(816,544989434941472823),(819,1144019320927740062),(821,3219787),(830,140204444549336),(831,3449173),(833,11438116335072815939687),(835,15705358435),(837,3449175),(845,108208159068425253607366729),(850,3514721),(854,1585455091161882656),(855,66527702040612),(859,23624384664),(862,1148544913472209071),(863,3383659),(864,3416427),(865,3481963),(866,9408915964910835785879),(867,136904768675993),(870,1612347497383387183),(871,23958560836),(873,1720492717882990678),(874,103366375276697),(879,2883615),(880,1603340847884378153),(883,139103053717676),(888,140754602647727),(889,544968544220545055),(890,1153061707843035311),(891,66526292525078),(898,8120975410),(900,210018935758907),(902,101166345371796),(903,66526292525112),(904,16980484252),(906,1612347497383321641),(913,15906726044),(915,8560212598639050653832),(920,76170813101875828035485848),(921,140204444541150),(923,1071985916682657955),(925,103365435662484),(927,1071985916481134748),(931,23690125332),(935,1139541563380416668),(937,13355938164705535516714),(939,195720318378052),(943,1720491618102927444),(946,1135028614817333420),(947,1153060608599883932),(949,13691756731),(954,60453080139243292447654036),(960,1139541563380678826),(963,210023768621118),(969,16980213949),(971,140754468700347),(972,101167352037399),(990,11476992165),(1052,11585127268431583174682),(1053,66527030607922),(1060,3383607),(1061,9298276032313522831528),(1062,190229135450138),(1064,116560581918872),(1065,9150544430646875717796),(1066,94569275646117),(1067,56630687998025),(1071,8781650092566125297735),(1072,1148548761293119647),(1073,22818234453),(1074,3481959),(1076,1040435979876753577),(1080,140204712902863),(1082,1144050657008746559),(1084,140204444598494),(1085,117110606168221),(1086,129208120066218),(1088,1071985917487964323),(1089,195720318345252),(1092,3383655),(1093,136901479940246),(1095,188023401275471),(1096,69826169856050),(1098,4464364289959383040008),(1099,206724830904422),(1100,1148544912062988454),(1101,139104060408012),(1104,66527366152197),(1107,3383679),(1108,572023677089415223),(1109,17181941980),(1110,3416405),(1112,2924885),(1113,210015244574799),(1115,27716763698),(1121,22817710085),(1122,140754603008190),(1124,3481897),(1125,136901949841558),(1126,17181941973),(1127,139100973129882),(1129,227057674674255),(1130,25301082174),(1131,69827109044280),(1132,127005875314838),(1136,210015244607591),(1137,3514649),(1138,100065759666233),(1139,136904768684215),(1140,3416421),(1141,69827109437496),(1144,210015244394575),(1147,140754200355032),(1148,23690469486),(1149,3137568),(1151,1071985917487956135),(1153,3137657),(1154,25636626463),(1156,1153061707843354831),(1158,1148521271623344282),(1160,196819494158374),(1162,196819964190790),(1163,22817710153),(1164,1139531664554655897),(1165,3383639),(1167,69824827408446),(1168,572013783363952702),(1169,25636626487),(1173,27716673606),(1176,140754200363161),(1177,6936804528615503184020),(1180,8120868932),(1184,127558852731087),(1185,8523817022),(1190,25637544063),(1194,84627500849882925092773908),(1199,136355481845859),(1201,59380205264969),(1203,1603340847549161545),(1204,127006345191593),(1205,28253528084),(1206,66526292410390),(1208,1071983718397690025),(1211,1148544913002389663),(1216,1153051260939133103),(1217,188022327271449),(1219,2069031107329636091161573891203076),(1220,1441185969377484837),(1223,855787295844130979),(1224,60755311598650549368701076),(1225,17181941933),(1227,13208350698567593484326),(1229,66526158192660),(1232,2883609),(1233,195720251088973),(1234,5838921753),(1235,8120631328),(1238,229254751543351),(1239,991257),(1241,66527634685988),(1243,1058450378654703791),(1244,1612349146650828835),(1253,8523817015),(1258,954870333856481429),(1260,22952468567),(1261,9150639029325103300719),(1264,139100973129898),(1265,210015244574767),(1267,441400596936220727),(1273,69827109412967),(1275,206716306710561),(1276,188022327336991),(1280,210015244632123),(1281,101167352037439),(1283,140204712976606),(1288,27717001275),(1289,22817710157),(1291,27918327867),(1292,1603340298128564265),(1294,69825565515826),(1301,11437553315291949621270),(1307,23622950985),(1308,2883793),(1310,1153058409375523029),(1312,1135024767264153671),(1314,69824827285529),(1315,195726291075108),(1319,2883613),(1323,12618608891992795988026),(1325,136355146301539),(1330,188023938146383),(1335,100616321048724),(1338,14832402589),(1340,130857723322443),(1341,190221618995229),(1342,2892123),(1343,1058458075168858268),(1345,188022327418947),(1346,1540357530760036374),(1350,572023680311025720),(1353,129208187412646),(1355,1148544913002586302),(1356,1148521271623344298),(1359,138550948388927),(1360,107606204303296022763118628),(1366,14966595740),(1369,139104194748618),(1370,7969822187946138304648),(1371,129208120172745),(1372,11437553313642615029798),(1375,12545227168736659046429),(1377,188022327271455),(1387,28186763319),(1388,22817710147),(1391,139100771614868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438096 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2432069c0d30559 0x193a23bc2ef0aca 0x196c227447b852a 0x1046208829a88fb) (w 0x2a4373859308f5 0xd616d803488f7 0x82222bc4570729 0x16fc43c822b079e)) (q (w 0x29ec53e814e8457 0x222448d825e890b 0xed4313818c84bf 0x4860908232831b) (w 0x6c603480650361 0x8ce40d85710759 0xdbe33f868b06dd 0x20621b8c11506e1))) (q (q (w 0x8221d6c2330ae6 0x3ee268853101f6 0xfea104c2010dcd 0x45404943b58d9a) (w 0x12262df88c4890f 0x134240842905a1 0x14c447b848910f2 0xc3a168c5bf099e)) (q (w 0x13743e18275092a 0x31411287d706a6 0x16cc17882990356 0x208c2df8879009a) (w 0xc3c3eb422585a2 0x17ba187c273051a 0x1f0c10b8277063e 0x28f42c38807061e)))) (q (q (q (w 0x14ac414849d0b7e 0x3141688823044a 0x85c26e8322842f 0x16d40e082f3018a) (w 0x14dc29c80090532 0x16fc16882250a2a 0xe601c83608383 0xe43d685890471)) (q (w 0x1f5c146888b015e 0x1a440be81870c2e 0x1f0c41181c3013a 0x20442df84dd099e) (w 0x8aa0c3c7f90382 0x85e29887330362 0x1a6a112c5bf1261 0xee411585150a56))) (q (q (w 0x1a3443282250e62 0x204410b88230386 0xebc0c387f90382 0x7061778736830f) (w 0x61a10bc1630349 0x764136422b89b6 0x896115822483b3 0x197a11cc22b0cf9)) (q (w 0x20444d287d70b7e 0x8943d68239086e 0xc440c3c22b030e 0x93426d80c6844b) (w 0x2902058c0b1018f 0x1bf43458423026e 0x204405782d70f0e 0x58c05a888b0c4a))))) (q (q (q (q (w 0xa4c054827b0e1a 0x2c44118187018e 0x2c426e80ca8163 0x31e14b8a2a8163) (w 0x61c223843301bd 0x32e12d84cf0162 0x23c406fc37f08e1 0x32c05c87d6826f)) (q (w 0x8ae206826a8197 0x290211cc0b10d6d 0x8e434e892b0ad6 0x8e620c80cb1046) (w 0x8e421e809d0ff1 0x38204ec0cb1046 0x386445862505ae 0x2904070817d0139))) (q (q (w 0x10f40c388310832 0x27606588230472 0xc4404e83ef1021 0x20c204ec0b1030e) (w 0x274403827706c6 0x201a058c7d7030e 0x5ac0aa40cb922e 0x214404e8823092a)) (q (w 0x2e4058828d013a 0x17e440840b98162 0x1fe404e880710ae 0x2c40f788230172) (w 0x208c09a81a881c3 0x27440381870086 0x38402080b90ff2 0x6fc1db40418162)))) (q (q (q (w 0x42c22740b1920a 0x196c37e867f080e 0xdbc38040b98df6 0xcbc09740e18dfa) (w 0x22b437e8405080e 0x1eb2097c6890d16 0x384246844301ae 0x1bf4020809d100e)) (q (w 0x89206bc7010d4a 0x10dc26d88e70d8e 0x232c15740e18082 0x6e42d280af05ae) (w 0x384408812f01ae 0x8cc02084db1062 0x274403818700fa 0x1060c3809d0086))) (q (q (w 0xe441c681d3072d 0x22dc27484eb048e 0x4640ab40438d7e 0x27609b848e80fb) (w 0x35e041810b01ed 0xde2070c3c906f1 0x6ac1694045808a 0x16e207bc5450d8a)) (q (w 0xa6207bc0f7008a 0xa64038411986be 0x98a038c6f1009a 0xfcc336412f8102) (w 0x172c4c485d2826b 0x55e1c6844c82ab 0x1ef20c3c35b1131 0x165406e8a75052a)))))) (q (q (q (q (q (w 0x1c16585df0346 0xf5c0d540dd9156 0x281c29888c50332 0x6a619e88708347) (w 0xd422641ef8356 0x188431b81d714f6 0x18840eb40358c46 0x89619584a483af)) (q (w 0x1254488821d0319 0x17f41248042831b 0x15e02b82e88087 0x8e61ba88710355) (w 0x6dc26f854f1271 0x1e9414585950ac2 0x264c3ff88ab135e 0x6ac2d783cf085a))) (q (q (w 0x8cc40c85bd0472 0x9364d787a4836f 0xf5411988190702 0x8e414c81b70b66) (w 0xada0dbc5bd03d6 0x90c1304263890e 0x1e43d2415b82b6 0xa36183848c84ef)) (q (w 0xd5c149c4870579 0xb4629881ac852f 0x206a169c5bd1189 0x4f415841b7836e) (w 0xba608a800e8563 0x1b8a179c5bd03f1 0xc3e2ba83079422 0x1e92188c2331032)))) (q (q (q (w 0x9cc14282550152 0x207411988190622 0xbcc0f481650fc2 0x14144a684f483d3) (w 0x229c0f482f3103a 0x1eea0f4c3ad0dc6 0x2064141828504ee 0x7a440d42778466)) (q (w 0x9de13b857683d3 0xb5c11b80af05f9 0x23842d2841d102a 0x9da179c8a71236) (w 0x10b440e82f30dc6 0x20640ee81e9102e 0xa620f4c81b0466 0x9de54c81ad03ce))) (q (q (w 0xa6a179c1350725 0x2a439d41e983d2 0x15141ac84cc8623 0x10ec3708377102a) (w 0x1ef442a87bb02f6 0x1f840f88adf0e76 0x207416081fd10c6 0x22b4474881b057e)) (q (w 0x8cc40c85770dca 0x20620fec1e90ffe 0xc7e3ff82331336 0x20402c81b70f9d) (w 0xaa4300831f0142 0xccc3f881fd00ee 0x35440e872900de 0x15dc37188490dca))))) (q (q (q (q (w 0x7a43ff82331032 0x22b408787fe80df 0x284c03740d58dca 0x15dc37288ad01aa) (w 0x7a43ff82331032 0x1eec02d873a80df 0x1ffc15f806f0506 0x16e119881903d2)) (q (w 0x1be0a589f90619 0x177a06ac4211271 0x43e27e881b0596 0x1f820feca4f01a9) (w 0x6dc3e78241021e 0x15cc372881d0bfa 0x1b9425082331032 0x20640f487ff0ae6))) (q (q (w 0x268c07c410f8466 0x54404381f30252 0xc2c15682ab02b6 0x90416c8059061a) (w 0x6dc40e405984f2 0x1bbc18480590f9e 0x23a432386e31092 0x16c08785730dca)) (q (w 0x8cc40c81e90ffe 0x24c13640598e52 0xa2c17783db121a 0x21e2de80dc80b7) (w 0x207440d80590fc2 0x8cc40c824d03d2 0x32423f82b280b3 0x842064c27f0356)))) (q (q (q (w 0xeb207cc79307b6 0x36a087c059060e 0x2641d686e5115a 0x1f84165825305ce) (w 0x36e40d828b021e 0x15ea087c085025d 0x206402c812f91aa 0x36c3e782370466)) (q (w 0xa144d3405980b2 0x1e940a982331032 0x9f418e405980b2 0xe441c6839681b7) (w 0x7a61b2882e836f 0xefa062c0c50fcd 0x22cc05842118652 0x3600680408163))) (q (q (w 0x1060b38293131d 0x8ce1de83b109ed 0x79c00280630b45 0x8de1f88058800b) (w 0x1152126c00700b1 0x46407b427d8826 0x3d407881b681ef 0x3439a87e7104e)) (q (w 0x101c04f842081eb 0x14c40cc409f880a 0xa4e2a4882c8333 0xc8436842ad801a) (w 0x69414584768567 0x9dc08981e71266 0x79e3b5890d1532 0xba615b82e90579))))))) (q (q (q (q (q (q (w 0x6cc0f6804f0125 0xa2c4ea81688127 0x13e177826d009e 0x45400882b105a1) (w 0x25c02781ed056e 0x1c17e81b30536 0x12dc411404f85de 0x1a1c2ba86eb10ca)) (q (w 0x4f40d68515105a 0x6940b382e9057a 0x9c40be8007009e 0x34177826d04e6) (w 0xbbc144826c809f 0x24c131404f809e 0x3441640938366 0x59e14782ac827b))) (q (q (w 0x93a036c2ef00da 0x10040ee87c300ba 0x6b429b8009019a 0x1b4057828b012a) (w 0x13c04980410306 0x10609e800705de 0xa5c11681b10359 0x104003806905de)) (q (w 0x1c14b81e306f2 0x13e020806905de 0xaf404b81150021 0x9c40cd8229056e) (w 0x1c0208065009e 0x196c226404185de 0x239409287d4809f 0x126c068405d801a)))) (q (q (q (w 0x4b43eb40698932 0xec4279406d9046 0x14ac2cc81cb0f26 0xa62049c5050b7a) (w 0x2560d6827706e2 0x25e14c85ad136d 0x1600289410011 0x33600680931059)) (q (w 0x50c1e9888104d1 0x128c2d883730b66 0x34629584d30aae 0xd04066809302dd) (w 0x14ac1a480d10986 0x9b40b381a481a3 0x456177814104e2 0x79c1c1803d0559))) (q (q (w 0x208c0608a410652 0x155c28485070e46 0x2f408a84a30ab6 0x33429581ad0382) (w 0x24c0b7809309fa 0x9aa05ec0d1019a 0x10741d5825d02aa 0x246c352830907c6)) (q (w 0x1bbc1a6815d048a 0x174c38286e30dda 0x9e424a8573083e 0x20443eb88230182) (w 0x24c06880bd0e72 0x334391810909fa 0x10841f78806817b 0x56c4c485fd048a))))) (q (q (q (q (w 0x1dac04b85b905ae 0x212418484a70b76 0x1b9437186ef11d2 0x9e439c84950aea) (w 0x25c0028822812f 0x13f404980070fae 0x218406681090a0e 0x155c2958723012a)) (q (w 0x195a002c0bd00e2 0x24c1494095801a 0x11cc1bc4097801a 0x2f614580a7016a) (w 0x2f4066c06d0fd1 0x1c8c0498097105a 0x4f204bc00d000a 0x46c12c40bd819a))) (q (q (w 0xa2c05387c31322 0x70c1d580af0046 0x5ac124841d062e 0x174c382891b0d4a) (w 0x30424a86e30dda 0x1fa440888230ae6 0x182a05ec0bd0212 0x2fc1a680cd87f2)) (q (w 0x1c8c05e882c81a3 0x24c27e8005012e 0x25e04982ad001a 0x18c54983e110f9) (w 0x1404b80150aae 0x522002c0070a12 0x1a9435b4015801a 0x18e2b986ed01c2)))) (q (q (q (w 0x113204bca4102dd 0x1b9432d80bd94f2 0x20b400380590ae6 0x14ac0498005001a) (w 0x24140df837e800b 0x4261fb80588127 0x208208ac2791151 0x343d5411b801a)) (q (w 0x4b60068804824b 0x1fda0a4c00d101d 0x343ea415b801a 0x59e006882682bb) (w 0x1cd20b4c00d0891 0x343e04183801a 0x696006829c8337 0x225a0d6c00d12bd))) (q (q (w 0x3442941b1801a 0x706006884a8367 0x4320e1c00d10e9 0x34098410d801a) (w 0x7760068a5a8263 0x29203ac00d00e9 0x3421a40a5801a 0x63e006818e83c7)) (q (w 0xc4a006c00d13b5 0x54c1428491046a 0x7b6231805883cf 0xa6a114c8a10305) (w 0x136410240ff81fe 0x8b629982f6840b 0xd1a09fc533027d 0xa2c07c423589b2)))))) (q (q (q (q (q (w 0x93e2b9813c81f3 0x5ca12cc053058d 0x7c210401d803a 0x2ce30980b2803f) (w 0x16a0b9c28712a9 0xb3409e4007800e 0x6a62de81a880b7 0x4f2036c06d0279)) (q (w 0x25c09e416f82de 0x1860308058812f 0x162131c39900b1 0x11d402c4269873a) (w 0xa1e1cd805884ef 0x162147c47900b1 0x119402c429388ce 0xa6622d8058852f))) (q (q (w 0x16214ec45d00b1 0x3f402c41018202 0xac622f805881fb 0x16215bc46900b1) (w 0x40c02c42bd88b2 0x40e225848280b3 0xe8a163c44b073d 0x112c00842cd8896)) (q (w 0x3e225800e8023 0x68a168c44b08dd 0x15b412f41a38b7a 0x2d4117827e84bf) (w 0x57413a819a845f 0x10c3714275867e 0x1ac4cb40438dca 0xf7c11c406b893a)))) (q (q (q (w 0x1b7c21742e98b7a 0xa9c22942f7865e 0x1b0432d856d09da 0x2044387813c854f) (w 0xfe0d3803e860f 0x225202dc05b0f59 0x1fe40b789b306da 0x4f407688290f86)) (q (w 0x25a4145837b045a 0x16e268805a8627 0x5041368273060d 0xc4c02d84c30682) (w 0x201a02dc96902d6 0xdf413d824901aa 0x196c2a4870514f6 0x3b42ba86e50dc6))) (q (q (w 0x1fa439c83dd0a02 0x16e402d813d1052 0xfc0be81a10a62 0x25a40028041049a) (w 0x1af44bb8008807f 0xfe01f8119152e 0xf8c32d8a7b04d5 0xd0c12482470dca)) (q (w 0x3b40b7883b0ae6 0x20443fc850109fe 0x20a43f4873907ba 0x11409e8021045a) (w 0x93401f81ab0b56 0x32a010c0050082 0x81c37282e7115a 0x1fe411f82ad0ae6))))) (q (q (q (q (w 0x4f42b38199027e 0xf5c1e7854509fa 0x231437a81ab1212 0xfe16980218042) (w 0x16f40d4800b047d 0x6dc13e400b8346 0xdf41248a7b1506 0x1b8c382865b1236)) (q (w 0x11624b85730dca 0xfc0d582f50015 0xbda005c4fd0042 0x1a9412487c30e2a) (w 0x18c49c886506fa 0x1bac37186ed0e0a 0x20a434383c1049e 0x1402087e90e72))) (q (q (w 0x8617488071046 0x840d5827f0a91 0xba409e83ef05d2 0x164c31940218016) (w 0x1e8400d899a807f 0x223c21684ff0a02 0x1e9c3d687a90c5a 0x1a94371891b135e)) (q (w 0xb200dc5730dda 0x5a4001879307ce 0x177c06181ab0f3e 0x9b4316842d0b7a) (w 0x2bc1a087a70f5a 0x9cc20e841b135e 0x15cc371891b0036 0x104c23e400389fa)))) (q (q (q (w 0x1f8c12386e5065e 0x37438285731272 0x16f427f85011002 0x208c396881f085a) (w 0x6f410b401b849a 0x2bc537826f01ca 0x246c203841d0132 0xa2c37286e3115a)) (q (w 0x113c1238412805b 0x15ca02dc65b0bfa 0x2ab42de81eb005a 0x181c2ef82390246) (w 0x29ec0db406389fa 0x91c124865b089a 0x14042b987050dca 0x18c39088030fba))) (q (q (w 0x93421685bd01ba 0x26cc21f83a080c7 0x82c0b58765012e 0x396173827b0152) (w 0x3b6372832f00b5 0x13fc39c85731272 0x1043f488290a02 0x1040728807049a)) (q (w 0xc00d80631052 0x3b43ef40038d0e 0x1ff416585731272 0x13fc280842d0bbe) (w 0xc392880d1022 0xe34384fd049a 0x6e32d820f00b5 0x16e42b888f01b5)))))))) (q (q (q (q (q (q (q (w 0x6c401a800b0149 0x122c36f8a4f00b6 0x6c344869f0dca 0x4b415f82cb018a) (w 0x60c27e842d0b32 0x16f428084ff092e 0x91c07a4035849a 0xd409e405b818a)) (q (w 0x1a7c51c406382ce 0x31417c801b1302 0xba417885b3044e 0x60c27e80350292) (w 0x16f428084ff092e 0x34c32e4035849a 0x24544dc83510826 0x1ad419786390d2e))) (q (q (w 0x17bc2b786210bea 0x31405282d70bfa 0xba4038837502ba 0x46c00481490902) (w 0x14e4298853700c6 0x125c0c180350a2a 0x4f42de850109fe 0x4b201ac24d02ce)) (q (w 0x4f42de8035119a 0x18e32d8a7a806b 0x114407980f10709 0x34e28e851f09ce) (w 0x16e227805b0b51 0x13a069c65b01a5 0x60c32d80d300b6 0x59c28084ff092e)))) (q (q (q (w 0xd40f482df053e 0x13e01a81e9142e 0x169438086a50209 0x233a02dc1e90306) (w 0x1404077805b05ae 0x147409e804f018a 0x59c01a81e90a3e 0x196c34f810480b7)) (q (w 0x147c28e818308a2 0x140402d84e703d2 0x41202dc03502ce 0x59c280818311f2) (w 0x34e02d803503d2 0x1bec32d838f0899 0x7a406981670b42 0x2782069c05b006a))) (q (q (w 0x1ec16584310412 0x12e092812d0096 0x12c072c2cb05cd 0x31409689a1024a) (w 0xb8c2d387010d4a 0x8041ae404b83d2 0x1ec16584310dce 0x2409680c5024a)) (q (w 0x1a9402589a10426 0x34c17185a70e02 0x7a427e804f00b6 0x2382025c13d006a) (w 0x59c08d800d038a 0x4b40258236809f 0x196400d86fa8097 0x67c3cc841c80b7))))) (q (q (q (q (w 0xa2c08480610292 0x1c0434586a5012a 0x60c02d86590dfa 0xa7c05281e9092e) (w 0x293c1a68396812b 0x4240c18149123e 0x1a940f482df0236 0x60c500805b0e02)) (q (w 0x91c1248167092e 0x59c04a81e9001a 0x25650e81e880b7 0x22069c7471341) (w 0x252076c28f04ee 0x140401a805b092e 0x168202dc16709fe 0x1bf44828a4f0456))) (q (q (w 0x125c0c186210d42 0xd40f4850109fe 0xa243de409582ce 0x233c056825304ae) (w 0x314056c2cb13c2 0xa4a078c2d70806 0x3e4032808f0022 0x94c3de844502ca)) (q (w 0x2784467811704a2 0x3c403d82cb0516 0x4606282d70386 0x196032844506b9) (w 0x23e16586190b49 0x3c615d82030889 0x12c008808f03d1 0x31409e84fd006a)))) (q (q (q (w 0x54447d408f80b6 0xc5401482a90b4a 0x5ec02982d100b2 0x57408b84030306) (w 0x416149805481eb 0x3e08b800f02ee 0x3d60f4817901e9 0x15414985ed1245)) (q (w 0x3bc0f4815d01ea 0xa7207ac00f022e 0xa240bd805305a2 0x3c408b800f01ea) (w 0x314165840300ca 0x5744b58ad6801f 0x19656f80990516 0x1944ea81850121))) (q (q (w 0x23c0078adf14ea 0x100c06281e900f6 0x12c02d80950022 0x13fc280813d006a) (w 0x1682007c4fd02ce 0x234c04940118bda 0xadc0824035914e 0x2a0c51b84128097)) (q (w 0x16e0ad81830292 0x1962268a7d0919 0x13ca047c13904e1 0x98c02a4091850e) (w 0x256279819d0127 0x242049c09309e5 0x9a427940918a7a 0x41609d81ec81eb)))))) (q (q (q (q (q (w 0x3f407a873f00b1 0x4c4367832480b3 0x3c0b3815b025a 0x48e152844e8233) (w 0x4c62cf82911285 0x4e602e807904e9 0x1cc46c81b50019 0x94401381130f7a)) (q (w 0x39415c89e104a6 0xb5c16f80c50596 0x9cc20c8031041a 0x1c42013c1e90272) (w 0x522018c59d0156 0x9e013807387de 0xa6c03c8191019d 0x44e0cd80cf87de))) (q (q (w 0x4e2013c42d004d 0x44a09dc273019e 0x9cc09c81250502 0x4fe42a826e8227) (w 0x9ec173820b0276 0x9cc01380af0226 0xce422040278272 0x4ee14187c48227)) (q (w 0x4ec14185e30f65 0x9c09c80e5085a 0x50609c8273019e 0x1eba0b2c2df0419) (w 0x33c06141699286 0x9cc09c80270282 0x74c2098236804f 0x20e41558a8302be)))) (q (q (q (w 0x44c15f8ab902b6 0x167405280c5074a 0x60c013807b1136 0x291409280a905c2) (w 0x191c37e868b0c7e 0xfbc0a489230df6 0x21ea061c16702ba 0x13c14d803702c6)) (q (w 0x291a01bc14902b6 0x10fc218841702d6 0x1c442ab8591006e 0x2a400788ab0186) (w 0x1bf42bf8a45024a 0x5741f781491246 0x2a40778258806f 0x39c092844f014a))) (q (q (w 0x196c1f78149148a 0xa5c37389230df6 0x57417081dd006e 0xdc21681e8806f) (w 0x5745228072806f 0x1ce21681e9024a 0x5440f9805b0251 0xaac186830b02be)) (q (w 0x1a9418482611072 0x2ec31f868b0c8e 0x1bf437d87010e06 0xafc0a48709018e) (w 0xfbc05280c50226 0x57403d889b0b3a 0x21343c0405b8152 0x78412c82cf01de))))) (q (q (q (q (w 0x1d3c10081b28177 0x2ec062810d0a52 0x1bf437d863f0cb6 0x164c23d89230336) (w 0x16c14b86e708da 0x7a40e180730152 0x574013842d0a0a 0xde01b81f909ca)) (q (w 0x16e12981750349 0x31430a8a110ca5 0x247a039c2bf0596 0xb5c166810310be) (w 0xd5c15d89e101fa 0x30e47d86588177 0x1e5c0c0855b0175 0xfbc0a480c3018a))) (q (q (w 0xa240bd87bd0026 0x143c055825704a6 0xdc2ce85110e22 0x10b40f4812502a6) (w 0x9c21681e900e6 0x236409f4013824a 0x7a40278165015e 0x56c0628037085a)) (q (w 0x82c3c981490226 0x39414582e707de 0xdc009827b0152 0x3fc2ce40138822) (w 0x1e62009c0130a0a 0xa2c14d841d02c6 0xc2430a812504f6 0x169437e87030d16)))) (q (q (q (w 0x7a416f83ef0292 0x44a027c42d018a 0xb2c02740738152 0x9c01b8013057e) (w 0xde34386ae8027 0x21ec0b581630326 0x155c27e80130536 0xfbc2ce859b0e22)) (q (w 0x2ae282859c809f 0x260c409404f809e 0xa442d281690fb2 0x13e208804e8177) (w 0x1f12061c7110b39 0xc2063c7af0966 0x16c43d40318822 0x131401b405b8536))) (q (q (w 0x94c0b5828910aa 0x13f4288805b04ae 0x167406181810816 0x20aa018c0310026) (w 0x104401840379366 0xdc16488d68063 0x4c01384170652 0xc443de843f05ce)) (q (w 0x13c218816b0152 0x2ac21684110062 0x17c023834a8063 0xc62088030806f) (w 0x1b8c453891b0175 0xc416583ef0aee 0x11e21680270026 0xedc3ef866b0391))))))) (q (q (q (q (q (q (w 0x13e17282e305be 0x16e3ce86590f5d 0x1bbc45383090c1e 0x27643ef40ab8dc6) (w 0xb5c1dd82df05fa 0x2a0c1a280b28177 0x204c16d841b083a 0x2ec059c7eb0ff6)) (q (w 0x229c0ac80ab00b6 0x1f7a05dc6e31236 0xb7c02783cd0836 0x16c059804f8b42) (w 0x229c372865b0156 0x2ec27286e31236 0xa6c0ac82370aee 0xb2c15f8013004e))) (q (q (w 0x11c0188793074a 0x143c0f3404787de 0x16841dd851509a2 0xe2c15284548167) (w 0x20ac24b8461116e 0x2ce45380b30fd6 0x54c35680df0921 0x1fac40982db0de6)) (q (w 0x16c05984e5009e 0x229c48d86a50612 0x1bb437780ab0cb6 0x9c2bb86e50dc6) (w 0xe9416582bf0026 0x1e4c02383ef06d2 0x11e21682370062 0x18c38281f300d1)))) (q (q (q (w 0x1fac40982410556 0x1694185873d0fb2 0x191c453891b0612 0x13e37286e30dde) (w 0x9c14882370aee 0x10ac1d282cb057e 0x16e01887930026 0x20ac02284971541)) (q (w 0x1cf43f587fb1026 0x23a445383090b4a 0x11637286e30dde 0xb5c1f686d31025) (w 0xb2c11b804500c7 0x9ec0b5828b074a 0x15dc371891b114e 0x11c039842b00b6))) (q (q (w 0x4c018879308d6 0xc6c3ba4045804e 0x18b420e8825015e 0xc343fd8813028e) (w 0xc2402280630b4a 0x1b8c37788a71236 0x9c02d828b0aee 0x1cc05482cb057e)) (q (w 0x11ac00980470856 0x4e21680310f26 0x9e02c8101070d 0x1242018c21b031d) (w 0x54c075814f01b6 0x281a022c6ed0d4a 0x11e2de88c501b2 0x3ea02cc6871075))))) (q (q (q (q (w 0x11c10281ab07d2 0x9fc056405b85a6 0x1a6159852480c7 0x1b52039c50b0125) (w 0x27844b480ad0f7a 0xb5c03182b48127 0x14c44d40ab8026 0x1faa029c50b00e6)) (q (w 0x104c22740af8cc2 0x87c01840b3865e 0x9aa018c9f900ae 0x166201ac501006a) (w 0x1e4c3b340578596 0x2ee0e582b70526 0x12e45589930095 0x30e2808989094d))) (q (q (w 0xb5c049c2cb0125 0x19642d287dd019f 0x272c3e586e3114e 0x27206cc5730026) (w 0xd4095896702a6 0x2762fe8a130112 0x241416a851d083a 0x125c2d081bf1246)) (q (w 0x1b8c48d88a711d2 0x293c37288ad1186 0x229c19d86ed0d4a 0x37e08485730dc6) (w 0x9ac072c171094d 0x1ecc3ef8a13006a 0x125c46189690126 0x168448282d7081a)))) (q (q (q (w 0x196447480130b4a 0x1a9452786e3114e 0xd637288ad0dda 0x6fc48288d300d1) (w 0xd440688a70b42 0x37c08486e3095e 0x200201ac57301b2 0x1b8a06cc80313e6)) (q (w 0x2a1206fc5730446 0x22b4474880b013a 0x24140df8a4f1236 0x168428e88e10e5a) (w 0x169416b8063114e 0x1b8c45386e504b6 0x4aa031c6ed0d4a 0x4dc044849102a6))) (q (q (w 0x1ba04ec9050bfa 0x284c04e406f80ee 0x20342e3888f0c5a 0x246c37288ad04b6) (w 0x207c4f186ed0d4a 0x36406f83bb00c6 0x229c01a80130d0e 0x2ac2d240e78dc6)) (q (w 0x36406f83bb00c6 0x229c01a80130d0e 0xd62b980e70dc6 0x20043ee80930f95) (w 0x19642d282d70026 0x1b8c45388e11246 0x22b448b85c280c7 0x2ae37686a50dca)))))) (q (q (q (q (q (w 0x1474339806302ae 0x1684372865b084e 0x200a031c6e3114e 0xd4009806307fa) (w 0x35c22740358ae6 0x19e2031c65b080e 0xe3c1f280a10c0a 0x37e245808501b3)) (q (w 0x23a424b80c301a9 0x22b43778309157e 0xfc48c40c38dca 0x1404072403f852a) (w 0x134419b40e5892e 0xbb417587fb060a 0x24e4048093047a 0x97c11d81fb0769))) (q (q (w 0x17f437588650dc6 0x1ac1bf40e78dca 0x55455f807704d6 0x2194456873d0062) (w 0xc24371891b0dd6 0x23a441289a30dde 0x19b41d440318dca 0xfec1f981d50a36)) (q (w 0x286404f406b869a 0x1bdc10e818d0256 0x23a4124824700d6 0x1bac43286c1115a) (w 0x246c44786e50bfa 0x1ae24b80e70dc6 0x4ec142803f0f5d 0x1b94456804b0062)))) (q (q (q (w 0x1b8c48d8825111e 0xc63f580131012 0x23a428084ef1105 0xfe37783090dca) (w 0x94405382930925 0xb2c14a873b1232 0x7ec12e80c28097 0x202439e80930fb2)) (q (w 0x125c37285fd0112 0x1f1407280d480ef 0x2bc12387d907a2 0x25b404480770fd6) (w 0x125c39e88130bfa 0x20ac37686a5149e 0x42437288e91012 0xc203bc013006a))) (q (q (w 0x1b8c48d8983016e 0x286403780248063 0xc43d7804b0f8a 0x2194464873d053e) (w 0x293c37783090dd6 0x23a44d186ed0d4a 0x1b8c48d888f0dca 0x1c3c1a6896d0112)) (q (w 0x9641280131012 0xdf40a5803f01a9 0x22401287eb00d6 0x1cf440985fd12da) (w 0x1a9452786e3092e 0x4c40488250dda 0x20ac03b81090dca 0xf43934025806a))))) (q (q (q (q (w 0xca42a5834109be 0x42440981e50836 0x9e43d787d901f2 0x2024139813b050a) (w 0x1b8c48d86e50026 0x20ac24b80250063 0x3642454025806a 0x21452789a1089a)) (q (w 0x245c50985fd080e 0x22b432d86a5004a 0x20ac24b86e50dda 0x15cc00980351012) (w 0x169406780c4804b 0xd6491815d0cb2 0x27841ae86670995 0x13b427481cd0a2a))) (q (q (w 0xc940ad803b09a2 0x57405282430596 0x107404484af0306 0xee1a08013025a) (w 0x56c268840f00c1 0x106c1a0803b064a 0x15fc34586210d82 0x4b401a86fd0df6)) (q (w 0x4240a481e90026 0x94007816703ba 0xfe05182548077 0x13a41a6816105e5) (w 0x1b04509841b0ea6 0x1bf437d867f0d16 0x92c47085230112 0x4240c181491122)))) (q (q (q (w 0x77401d811b001a 0x7a4096800f02ce 0x37a01dc013004a 0x245c203844d1342) (w 0x188432d86a51426 0x1bec38080b90cfe 0x4b40f480350dfa 0x74403a40358026)) (q (w 0x122c19780db02c2 0x101408387530dbe 0x19fc36086a51426 0x1bec38080b90116) (w 0x224421280110dfa 0x60c08d800d11c2 0x774007803502ce 0x4b401d81e902ce))) (q (q (w 0x1f72006c0250026 0x18a008c7cb022a 0x27dc2464025915a 0x186c012869f0dca) (w 0xd62d280b1120a 0x28c046807d0289 0x76c17d82570012 0x1cc04a81df0402)) (q (w 0x226c15b82bd0562 0x3d427a82630f26 0x141429480911566 0xa4c53f403b801a) (w 0xb2c03d82bb056e 0xa2013c505004e 0x9c098402995b2 0x10542e9404b801a))))))))) (q (q (q (q (q (q (q (w 0xb0c186401d803a 0x284c00e406182a2 0x4cc314818900c2 0x9c14887eb02aa) (w 0x2124184803b104a 0x1b9437186ef115a 0x20243ec82790af6 0x1394009804b0e7a)) (q (w 0xa6444d401d801a 0x141429484f304c6 0x226c02880528097 0x8a40fb826a80a3) (w 0xa4c02a81f106fe 0x14540288053856e 0x18e28288b311d6 0x98c1c3808f03d9))) (q (q (w 0x1ae282889b00a2 0x1a94527816d00a5 0x18a037c5730dda 0x229c17282e3149e) (w 0x15cc37686a50dc6 0xb7c013804b0fc6 0x7941f5821080c7 0x424149826314ae)) (q (w 0xa143d9879d01f2 0x246c03182730506 0x12542b986e50dc6 0x1f74282804b0fc6) (w 0x4c4a1802705be 0xe1a031c00d003a 0x1ac0288263020a 0x152a035c5051136)))) (q (q (q (w 0x10542dd83290376 0x139444d83a504c6 0x18ca039c73d0a0a 0x164c4d087af0516) (w 0x1fac030815500e6 0x22b44748825004e 0xc2437686a50dca 0x2ec40485730dde)) (q (w 0x1254018857280e7 0x18c006804b104a 0x14540be818e8063 0x1ae282805100d6) (w 0x69a028c50500a1 0x14bc0c780ed02fa 0x14603580510a2a 0x14c24583c71229))) (q (q (w 0xb6c527805100de 0xc403982d705ba 0x9c3f5804b104a 0x1a943758865003a) (w 0x202400685730dda 0x57200ec0630026 0xec08d8495039e 0x7a40068027018a)) (q (w 0x9a43204031803a 0x49414582510066 0x226c15b89a100aa 0x1c0435285050f26) (w 0x9c06282df0b4a 0x7a400680310096 0x33405f4033803a 0x92412380d08077))))) (q (q (q (q (w 0x524310891f083a 0x1bf4345811b0306 0x88424881530b4a 0xd34000867907ca) (w 0x24842918249048e 0x60c0a48621123e 0x1c0435286fd0236 0xe9408482df0b4a)) (q (w 0x12c08d84950066 0x9c062825b03d2 0x600e800d0062 0x4c48183fd0ebd) (w 0x8cc168401d8002 0x1ef415d82cf022e 0x1ebc04c8adf0e76 0x1f644d782791336))) (q (q (w 0xb2c03d801d1012 0x400685050026 0x1fac09787c6803b 0x6200ec01d0522) (w 0x2e42038025021e 0x1bf431f867f0df6 0x26413982528033 0xc0409384070032)) (q (w 0x268407788cf0406 0x19fc32d86a5089e 0xb2c37e86fb0e02 0x70c0ae80c51246) (w 0x4c00e81e9025a 0x6b405e40198002 0xff4008401d8cb6 0xb040274011853e)))) (q (q (q (w 0x184412801f156e 0xc2419a8495021e 0x1c143fd884906fa 0x266c37186ef1272) (w 0x15ec13c82410bae 0xa7c00888090fb2 0x7437d4011874e 0x7a40ae8659039e)) (q (w 0x141400980190022 0xd2008c001001a 0x233a00cc3ff0cb2 0x196416b87dd04ce) (w 0x229c372865b0b4a 0x241400c801d8dc6 0x4c2bb86e3114e 0x66000800d09ca))) (q (q (w 0x19200ec01d0ae5 0xd418180690796 0x24142d281bf0b42 0xc641a780d6803f) (w 0x113422786df0916 0x1a9403f8407080a 0x1bec380867f0cb6 0x742f1801f0dfa)) (q (w 0x400684e50026 0xc6422b40198032 0x101422681bf1166 0x229c1ff86a500fe) (w 0x1bb41b588ad0cb6 0x31a00ec6e50dc6 0xb2c129828b0512 0x20244cd80990022)))))) (q (q (q (q (q (w 0x4d200fc0130032 0x122c1e183950106 0x1fac1be844d089e 0x1394509832f003e) (w 0x1b8c4cd873d001a 0x101437686a50cb6 0x20242bb86e5115a 0x7e00080130032)) (q (w 0x137c070818b1025 0x175c2b987fb007a 0x7c09d82850f5e 0x4400980191012) (w 0x2641ec81248033 0x19ec34e84071342 0x7a400882cb0092 0x40098019025a))) (q (q (w 0x28430286708023 0xcbc04183c3072a 0x284c227844d1342 0x196c3528407080a) (w 0x1bec38080b90cfe 0x31432c82310dfa 0x7a400684e50022 0x40098019025a)) (q (w 0x123430182fe8003 0x1a94202832f07f2 0x1bb445681fb0476 0x1ff2006c99b0dca) (w 0x37403887a11306 0x4600980010b7a 0x246c00889ad0fb9 0x9e42bb86e50dc6)))) (q (q (q (w 0x4624b80130f96 0x1c4453a811701e1 0x6645582cb00ae 0x1f1c2bd82790019) (w 0x2aa006c4970e32 0x19dc153838f1426 0x1014197824707e6 0x230c24b85fd0492)) (q (w 0x7f200fc24d115a 0x1a9446182490a02 0x22b42fe801f06fa 0x15cc37286e30dda) (w 0x440008497001a 0x1a1c10a8046801b 0x90437287f50bfa 0x1f4c3f285730bae))) (q (q (w 0x64009800d1006 0x2b2006c0010b7a 0x4c16582ef000e 0xe4401d40078002) (w 0x1134124841d0dbe 0x17f448d837d0d4a 0x1b9437186ed0cb6 0x1ff42b989af092e)) (q (w 0x93439088030fba 0x4c00082e904b6 0x484556802c8023 0x1e7400cc28b0ae6) (w 0x1f6c3ef89af00b6 0x22ac2eb823903d6 0x7e00082e90b7a 0x86405082850615))))) (q (q (q (q (w 0x140402183b70c06 0xa841c783f507f2 0x6c197810b01e6 0x113c22681230492) (w 0x284c4618405080e 0x196c2fe837d0612 0x1b9437186ef115a 0x93400f8573092e)) (q (w 0x3400380110002 0x1ea402d80188037 0x20342eb89af0fea 0xba411c81eb0036) (w 0x42de88ab0022 0x5ea006c00d000e 0x14006401183ea 0xdc008400d8002))) (q (q (w 0x17c12680130056 0x2008c2cb0002 0xe040044019800a 0x21a004c1a903de) (w 0x11a00dc0010026 0x215c08d85bd01ba 0x5740a489a5024a 0x340008013025a)) (q (w 0xc9c19689e0803f 0x1cec12880a3088a 0x9e14a82cb0692 0xd0434f8329023d) (w 0x2944f385fd0bde 0x71c0ee8027018a 0x56c01e829509b2 0x5744d28125003e)))) (q (q (q (w 0x5240008013025a 0xecc1634027801a 0x441c488ff09ea 0x25c40338355007e) (w 0x14ec0158197098a 0xa5426c81c7004e 0x49400f815b007a 0x4126815d134a)) (q (w 0x220a008c00d0292 0x2640b584071162 0x4b4165873b04a2 0x3408d82950026) (w 0x1a741468408803f 0x2940f182d903ae 0x3c0b3801f018a 0x5744d281250306))) (q (q (w 0x46c24a8001049a 0x40088005001a 0x492008c00d0292 0x5240ae89a50036) (w 0xcd4059401b801a 0x17bc0bf863703fe 0x29408886230bf6 0x59c0ee801b018a)) (q (w 0x4c096815d0306 0x66c13a8001049a 0x4002800d0022 0x8c07186a08023) (w 0x34c24289a10136 0x16a00dc1af065e 0x4c00c81190b7a 0x3400880070002))))))) (q (q (q (q (q (q (w 0x14dc0d581d88033 0xb4438883eb0ac2 0x8e426f88ab0242 0x412680130b7a) (w 0x215c0ad80110512 0x4b40a480190236 0x2200fc00d0026 0x8fc092828b0b2a)) (q (w 0x7ac00d88ab1326 0x3c0b383c50b7a 0x41268013025a 0x12540088007018a) (w 0x6408d801f0336 0x1e0008005001a 0xb140c3896302b5 0x1341698a070286))) (q (q (w 0x400781dd0b7a 0x340038013025a 0x1c2004c001000a 0x4600080070b7a) (w 0x17404d82650221 0x660ae8183024a 0xf414a811d1569 0x16f445580190872)) (q (w 0x101c36f81070132 0x19ec34e86c3065e 0x540f185fb0bde 0x56c00880c5014a) (w 0x1c0078167084a 0x41268013025a 0x34004811b092a 0x41748001000a)))) (q (q (q (w 0x85c05a4001800e 0x742b94007845e 0x3600087e88013 0x2042007c0010f85) (w 0x43fc40118002 0x5600088308027 0x201a00cc0011045 0x43d6401b8002)) (q (w 0x7e000813c803b 0x20a2013c0010fad 0x439c402b8002 0xc600081b8805b) (w 0x702019c001153d 0x412740358002 0xee0008682806f 0xaba01fc00107b9))) (q (q (w 0x41b340438002 0x12600080ca808f 0x1b2020c0010081 0x404b404b8002) (w 0x600082ac809b 0x168403f84b10139 0xc4491841b0c5a 0xc645988ad0022)) (q (w 0x4400c85130025 0x1e003827a809f 0x146006830f0029 0x6c00a8a8d0011) (w 0x12c07080108013 0x3a401e801b0316 0x10ac024403d89be 0x22b401e8013009a))))) (q (q (q (q (w 0x6400685750dca 0x22401140018002 0x174c02c83170756 0xc20e8a4f0182) (w 0x3c00c80050022 0x1bb435286e31236 0x12400940038aea 0xc00380c90047)) (q (w 0x15d401a86e5115a 0x5a003c00100a2 0x5cc1128081029e 0x8408380450072) (w 0x9340018a1901d6 0x1b04474849d005a 0x1bb435288e30dca 0x3c00c80050056))) (q (q (w 0xdc37188490076 0x4003801d008e 0x1132000c0510032 0xdf420d844f130e) (w 0x196c48d80f70022 0xda42ba86e50dc6 0xe126802d095e 0x13ac10f8a650a4d)) (q (w 0x53418640078546 0x1c4c482a90586 0xfcc13d86cb003a 0x6c124816b07ea) (w 0x20ec25383310656 0xac01f875712ce 0x167c01684af000a 0xdf448d86c10016)))) (q (q (q (w 0x1bbc18480f70022 0x15d437186e511d2 0x20ea001c0030026 0x9c1208005007e) (w 0x3400080510006 0x5401989428003 0x1e141800e8007 0x4005c279004d)) (q (w 0x862698194802f 0x8d4006803d006d 0x22b401140038006 0xc03c85730dca) (w 0xe0008007002e 0xc00082850039 0xe14a80208003 0x229c48d86a50061))) (q (q (w 0x1b9437186ed05c6 0x38400c85731286 0x3a400d80150006 0x3602189428007) (w 0x13a001c0150006 0xb5c021886904fe 0x5414a80031286 0xbc17683808007)) (q (w 0x280c2d2401789a2 0xa2c13d870d02c6 0x15d437188a7002a 0x5400680a9000e) (w 0x278c01840218006 0x5c00c80090212 0x229c37280150002 0x1bb435286e31236)))))) (q (q (q (w 0x6c00180070aea 0x8c00a800d0042 0x15d437288ad0042 0x92001c003000e) (w 0x1c1436f80290c3a 0x22b435283ef0036 0xa7c2ba86e50dda 0x2c126802d0002)) (q (w 0xfc0008041004e 0xe5a003c003000a 0x13440098a83146e 0xb400784c301ca) (w 0x2426984c28013 0xd041da80190a62 0x91420d8ac3149e 0x23a4432891b0d4a))) (q (w 0x1b8c37685fd03f6 0x442bb86e50dd6 0x2c013803f000e 0x14020802d0056) (w 0x72000c0010006 0xf8001135e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  intro h32 h44 h46 h47 h48 h50 h52 h56 h58 h59 h61 h62 h64 h90 h105 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4117,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1089 70),(R u105 Z2112 105),Z3415⟩,⟨(R u1 Z370 1),(R u32 Z1392 32),Z2427,Z3712⟩,⟨Z622,(R Z1585 u96 96),(R u50 Z2760 50),Z3885⟩,⟨Z902,Z1847,Z3097,Z3992⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4155,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1139 71),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3456⟩,⟨(R Z442 u26 26),Z1434,(R u50 Z2547 50),Z3760⟩,⟨(R u70 Z677 70),(R u105 (R u65 Z1675 65) 105),Z2823,Z3917⟩,⟨Z942,(R Z1901 u69 69),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4021⟩⟩,⟨⟨Z190,(R u57 Z1229 57),Z2265,Z3577⟩,⟨Z500,(R u32 Z1483 32),Z2639,Z3803⟩,⟨(R u71 Z730 71),Z1746,Z2846,Z3940⟩,⟨Z992,Z1958,(R u120 Z3301 120),Z4045⟩⟩,⟨⟨(R u71 Z309 71),(R Z1344 u59 59),(R u105 Z2315 105),Z3652⟩,⟨Z557,(R u32 Z1541 32),Z2693,Z3854⟩,⟨(R u1 Z809 1),Z1789,(R u120 Z2906 120),Z3962⟩,⟨Z1039,(R u48 Z2016 48),Z3341,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1099 70),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3425⟩,⟨(R u1 Z382 1),(R u90 Z1403 90),(R Z2433 u112 112),Z3718⟩,⟨Z633,(R u32 Z1608 32),(R u120 Z2783 120),Z3900⟩,⟨Z913,Z1851,(R (R Z3101 u122 122) u123 123),Z4005⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4160 u62 62),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1148 71),Z2201,Z3509⟩,⟨(R u90 Z463 90),Z1449,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3775⟩,⟨(R u7 Z688 7),Z1693,(R u120 Z2833 120),Z3921⟩,⟨Z950,(R u6 Z1915 6),(R (R (R Z3237 u47 47) u59 59) u61 61),Z4027⟩⟩,⟨⟨(R u70 Z273 70),(R u57 Z1235 57),(R Z2272 u112 112),Z3593⟩,⟨Z510,(R u90 Z1513 90),(R (R Z2644 u113 113) u123 123),Z3817⟩,⟨(R u48 Z746 48),Z1757,Z2858,Z3945⟩,⟨Z1002,(R u7 Z1971 7),Z3319,Z4065⟩⟩,⟨⟨(R u71 Z313 71),Z1356,Z2365,Z3661⟩,⟨Z577,Z1560,(R Z2721 u61 61),Z3861⟩,⟨(R (R Z840 u89 89) u113 113),Z1799,(R u120 Z2910 120),Z3973⟩,⟨Z1048,(R u120 Z2043 120),Z3373,(R Z4088 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4130 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,(R u105 Z2150 105),Z3434⟩,⟨(R u105 (R u65 Z403 65) 105),Z1410,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3724⟩,⟨(R Z656 u46 46),(R (R u32 Z1612 32) u64 64),(R u120 Z2794 120),Z3905⟩,⟨Z926,Z1869,Z3199,(R Z4011 u62 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4167 u62 62),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1155 71),Z2251,Z3531⟩,⟨Z477,Z1457,Z2606,Z3783⟩,⟨(R u7 Z703 7),(R u50 Z1705 50),(R u120 Z2837 120),Z3929⟩,⟨Z957,(R u70 Z1940 70),(R (R Z3258 u123 123) u125 125),Z4033⟩⟩,⟨⟨(R u70 Z278 70),(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3613⟩,⟨Z524,(R u90 Z1525 90),(R u120 Z2679 120),Z3825⟩,⟨(R u48 (R u32 Z755 32) 48),Z1768,(R u120 Z2890 120),Z3951⟩,⟨Z1008,(R u71 Z1997 71),Z3323,Z4071⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1374 u89 89) u123 123),(R Z2379 u112 112),Z3670⟩,⟨Z590,Z1575,Z2729,Z3866⟩,⟨(R u50 Z858 50),(R (R Z1823 u44 44) u52 52),Z3052,Z3977⟩,⟨Z1057,(R u121 (R u105 Z2096 105) 121),Z3380,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4137,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1120 7),Z2170,Z3441⟩,⟨Z421,(R u90 Z1417 90),(R u57 (R u50 Z2496 50) 57),Z3739⟩,⟨(R u70 Z670 70),(R u1 Z1647 1),Z2818,Z3911⟩,⟨Z933,Z1886,(R (R Z3206 u122 122) u125 125),Z4015⟩⟩,⟨⟨Z161,(R u32 Z1174 32),Z2258,Z3559⟩,⟨Z484,(R (R Z1477 u89 89) u125 125),(R Z2617 u52 52),Z3789⟩,⟨(R u71 Z723 71),Z1730,(R u120 Z2841 120),(R Z3935 u62 62)⟩,⟨(R Z976 u52 52),(R u70 Z1947 70),(R (R Z3263 u123 123) u125 125),Z4038⟩⟩,⟨⟨(R u71 Z301 71),(R (R u90 Z1321 90) u122 122),Z2304,Z3619⟩,⟨Z532,(R u32 Z1535 32),Z2683,Z3837⟩,⟨Z792,Z1778,(R u120 Z2897 120),Z3957⟩,⟨(R Z1027 u5 5),(R u71 Z2003 71),Z3333,Z4076⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u32 Z1382 32),Z2421,Z3696⟩,⟨(R Z602 u5 5),(R Z1581 u96 96),(R (R Z2751 u113 113) u125 125),Z3881⟩,⟨(R u90 Z882 90),Z1830,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3982⟩,⟨(R u6 Z1074 6),(R u121 (R u105 Z2104 105) 121),Z3386,(R Z4111 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4118,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1091 70),Z2117,Z3417⟩,⟨(R u1 Z373 1),(R u32 Z1393 32),(R Z2429 u112 112),Z3713⟩,⟨Z625,(R u32 Z1593 32),(R (R Z2777 u56 56) u62 62),Z3886⟩,⟨Z903,Z1848,Z3098,Z3994⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4156 u62 62),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1142 71),(R (R (R Z2196 u41 41) u47 47) u59 59),Z3458⟩,⟨(R u90 Z450 90),Z1439,(R u50 Z2560 50),Z3761⟩,⟨(R u70 Z679 70),(R u65 Z1679 65),Z2824,Z3918⟩,⟨Z945,(R Z1903 u69 69),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4022⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z1231 57),Z2269,Z3578⟩,⟨Z503,(R u32 Z1484 32),(R (R Z2641 u113 113) u123 123),Z3806⟩,⟨(R u71 Z732 71),Z1748,Z2847,Z3942⟩,⟨Z998,(R u7 Z1962 7),(R (R Z3313 u96 96) u112 112),(R Z4046 u62 62)⟩⟩,⟨⟨(R u71 Z310 71),(R Z1345 u59 59),(R Z2326 u125 125),Z3653⟩,⟨Z569,(R u32 Z1543 32),(R Z2697 u114 114),Z3858⟩,⟨(R u65 Z821 65),Z1794,(R u120 Z2907 120),Z3967⟩,⟨Z1041,(R u48 Z2022 48),Z3351,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4126,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1100 70),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3427⟩,⟨(R u1 Z385 1),(R u90 Z1404 90),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3719⟩,⟨(R u6 Z638 6),(R (R u32 Z1609 32) u64 64),Z2787,Z3901⟩,⟨Z916,Z1852,(R (R Z3102 u122 122) u123 123),Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4161,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1150 71),(R u105 Z2209 105),Z3510⟩,⟨(R u90 Z466 90),(R Z1450 u61 61),(R (R u50 Z2566 50) u58 58),Z3776⟩,⟨(R u7 Z694 7),(R u50 Z1696 50),(R u120 Z2834 120),Z3922⟩,⟨Z951,(R u6 Z1918 6),Z3246,Z4029⟩⟩,⟨⟨(R u70 Z275 70),(R Z1237 u26 26),Z2276,Z3596⟩,⟨Z516,(R u90 Z1514 90),(R Z2645 u123 123),Z3820⟩,⟨(R u48 (R u32 Z749 32) 48),Z1758,(R u120 Z2886 120),Z3946⟩,⟨Z1003,(R u7 Z1974 7),Z3320,Z4066⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1370 u89 89) u123 123),Z2372,Z3663⟩,⟨Z578,Z1571,(R Z2722 u61 61),Z3862⟩,⟨Z845,Z1800,(R u120 Z2911 120),Z3974⟩,⟨(R Z1051 u69 69),(R u120 Z2049 120),Z3375,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4131,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1110,(R u105 Z2152 105),Z3436⟩,⟨(R u65 Z405 65),Z1411,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3733⟩,⟨(R u70 Z664 70),(R (R u32 Z1613 32) u64 64),(R Z2804 u114 114),Z3906⟩,⟨Z928,(R Z1874 u5 5),Z3200,(R Z4012 u62 62)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1156 71),Z2252,Z3546⟩,⟨Z478,Z1462,Z2613,Z3784⟩,⟨(R u71 Z717 71),(R u50 Z1707 50),(R u120 Z2838 120),Z3930⟩,⟨Z963,(R u70 Z1941 70),(R (R Z3259 u123 123) u125 125),Z4034⟩⟩,⟨⟨(R u70 Z279 70),(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R (R Z2301 u41 41) u46 46) u61 61),Z3614⟩,⟨Z526,(R u90 Z1526 90),(R u120 Z2680 120),Z3830⟩,⟨(R u48 (R u32 Z758 32) 48),Z1769,(R u120 Z2893 120),Z3952⟩,⟨Z1013,(R u71 Z1999 71),Z3327,Z4072⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1375,(R Z2381 u112 112),Z3689⟩,⟨Z596,Z1576,(R (R Z2747 u113 113) u125 125),Z3868⟩,⟨(R Z866 u26 26),(R (R Z1824 u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3978⟩,⟨(R u6 Z1060 6),(R u121 (R u105 Z2098 105) 121),Z3382,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4138 u62 62),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1127 7),(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),Z3443⟩,⟨Z425,Z1421,(R u57 (R u50 Z2497 50) 57),Z3756⟩,⟨(R u70 Z673 70),(R u1 Z1653 1),Z2819,Z3912⟩,⟨Z935,Z1892,(R (R Z3207 u122 122) u125 125),Z4017⟩⟩,⟨⟨Z163,(R Z1186 u56 56),Z2259,Z3572⟩,⟨Z490,(R (R Z1479 u89 89) u125 125),(R (R Z2618 u52 52) u59 59),Z3791⟩,⟨(R u71 Z726 71),(R Z1743 u114 114),Z2843,(R Z3936 u62 62)⟩,⟨(R Z977 u52 52),(R u70 Z1949 70),Z3291,Z4039⟩⟩,⟨⟨(R u71 Z302 71),Z1322,(R u105 Z2307 105),Z3620⟩,⟨(R Z550 u44 44),(R u32 Z1536 32),(R u120 Z2690 120),Z3839⟩,⟨(R u1 Z795 1),Z1780,(R u120 Z2899 120),Z3958⟩,⟨Z1034,(R u71 Z2004 71),Z3335,Z4078⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1383,Z2422,Z3707⟩,⟨Z609,(R Z1582 u96 96),(R (R Z2752 u113 113) u125 125),Z3882⟩,⟨(R Z894 u114 114),Z1835,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3986⟩,⟨(R u6 Z1076 6),(R u121 (R u105 Z2106 105) 121),Z3388,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4120,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1093 70),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3420⟩,⟨(R u1 Z376 1),(R u32 Z1394 32),(R Z2430 u112 112),Z3715⟩,⟨(R Z627 u69 69),(R u32 Z1595 32),(R u120 Z2781 120),Z3897⟩,⟨Z905,Z1849,(R (R Z3099 u122 122) u123 123),Z3996⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4157,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1144 71),(R u105 Z2197 105),Z3495⟩,⟨(R u90 Z457 90),Z1440,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3762⟩,⟨Z682,(R u105 (R u65 Z1681 65) 105),(R Z2829 u56 56),Z3919⟩,⟨Z947,Z1905,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4023⟩⟩,⟨⟨(R u70 Z271 70),(R u57 Z1232 57),(R Z2270 u112 112),Z3579⟩,⟨Z506,(R (R Z1506 u26 26) u62 62),(R (R Z2642 u113 113) u123 123),Z3810⟩,⟨Z735,Z1751,Z2849,Z3943⟩,⟨Z1000,(R u7 Z1965 7),Z3317,Z4047⟩⟩,⟨⟨(R u71 Z311 71),(R Z1346 u59 59),Z2361,Z3656⟩,⟨Z574,(R u32 Z1544 32),Z2700,Z3859⟩,⟨(R u65 Z824 65),Z1795,(R u120 Z2908 120),Z3968⟩,⟨Z1043,(R Z2034 u56 56),Z3353,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4127,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1102 70),(R u105 Z2144 105),Z3432⟩,⟨(R u65 Z396 65),(R u90 Z1405 90),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3721⟩,⟨(R u6 Z644 6),(R (R u32 Z1610 32) u64 64),Z2788,Z3902⟩,⟨Z919,Z1860,(R Z3103 u123 123),Z4009⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4165 u62 62),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1152 71),Z2214,Z3512⟩,⟨Z469,(R Z1451 u61 61),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3778⟩,⟨(R u7 Z697 7),Z1698,(R u120 Z2835 120),Z3927⟩,⟨Z952,(R u6 Z1921 6),Z3247,(R Z4030 u62 62)⟩⟩,⟨⟨(R u70 Z276 70),(R u90 Z1306 90),(R (R (R (R Z2297 u41 41) u46 46) u47 47) u61 61),Z3602⟩,⟨Z519,Z1516,(R (R Z2646 u113 113) u123 123),Z3823⟩,⟨(R u32 Z751 32),Z1760,(R u120 Z2887 120),Z3949⟩,⟨Z1004,(R u7 Z1977 7),Z3321,Z4067⟩⟩,⟨⟨Z315,(R (R Z1371 u89 89) u123 123),Z2374,Z3665⟩,⟨Z579,Z1572,(R Z2725 u61 61),Z3863⟩,⟨(R u50 Z849 50),Z1803,(R u57 Z2927 57),(R Z3975 u62 62)⟩,⟨(R Z1053 u69 69),(R Z2059 u112 112),Z3376,Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4134,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1113 7),Z2156,Z3437⟩,⟨(R u105 (R u65 Z409 65) 105),(R u90 Z1415 90),(R u57 (R u50 Z2490 50) 57),Z3735⟩,⟨(R u70 Z667 70),Z1640,Z2806,Z3909⟩,⟨Z929,(R Z1875 u5 5),Z3204,Z4013⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1163,Z2253,Z3547⟩,⟨Z480,Z1468,(R (R Z2615 u52 52) u59 59),Z3786⟩,⟨(R u71 Z720 71),(R u50 Z1710 50),(R u120 Z2839 120),Z3933⟩,⟨(R Z973 u52 52),(R u70 Z1944 70),(R (R Z3260 u123 123) u125 125),Z4036⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R (R Z2302 u41 41) u47 47) u61 61),Z3615⟩,⟨Z527,(R Z1531 u96 96),Z2681,Z3833⟩,⟨(R (R Z789 u96 96) u112 112),Z1775,(R u120 Z2894 120),Z3955⟩,⟨Z1019,(R u71 Z2000 71),Z3328,Z4074⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1380 32),Z2419,Z3690⟩,⟨Z599,Z1578,(R (R Z2748 u113 113) u125 125),Z3875⟩,⟨(R u90 Z873 90),(R (R Z1825 u44 44) u52 52),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3980⟩,⟨(R u6 Z1069 6),(R u121 (R u105 Z2100 105) 121),Z3384,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4139,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1129 7),(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),Z3445⟩,⟨Z428,(R Z1426 u96 96),(R u57 Z2499 57),Z3758⟩,⟨(R u70 Z674 70),(R u65 Z1670 65),Z2820,Z3915⟩,⟨Z937,Z1895,(R (R Z3209 u122 122) u125 125),Z4018⟩⟩,⟨⟨Z187,(R u120 Z1202 120),Z2263,Z3574⟩,⟨Z493,(R (R Z1480 u89 89) u125 125),Z2627,Z3792⟩,⟨(R u71 Z727 71),(R Z1744 u114 114),Z2844,Z3937⟩,⟨Z980,(R u70 Z1951 70),(R u120 Z3292 120),Z4042⟩⟩,⟨⟨(R u71 Z303 71),Z1334,(R u105 Z2309 105),Z3644⟩,⟨(R Z552 u44 44),(R u32 Z1537 32),(R u120 Z2691 120),Z3840⟩,⟨(R u1 Z800 1),Z1784,(R u120 Z2902 120),Z3959⟩,⟨Z1035,Z2005,Z3337,Z4079⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1384,Z2424,Z3708⟩,⟨Z616,(R Z1583 u96 96),Z2753,Z3883⟩,⟨Z898,Z1837,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3987⟩,⟨(R u6 Z1077 6),(R u121 (R u105 Z2107 105) 121),Z3390,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4121 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1097 70),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3422⟩,⟨(R u1 Z379 1),Z1395,(R Z2431 u112 112),Z3716⟩,⟨(R Z628 u69 69),(R u32 Z1599 32),(R u120 Z2782 120),Z3898⟩,⟨Z907,Z1850,(R (R Z3100 u122 122) u123 123),Z4004⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4159,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1146 71),(R u105 Z2200 105),Z3501⟩,⟨(R u90 Z459 90),Z1445,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3763⟩,⟨Z686,(R u105 (R u65 Z1684 65) 105),(R Z2831 u56 56),Z3920⟩,⟨Z949,(R u6 Z1912 6),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4026⟩⟩,⟨⟨(R u70 Z272 70),(R u57 Z1234 57),(R Z2271 u112 112),Z3591⟩,⟨Z507,(R u90 Z1512 90),(R Z2643 u113 113),Z3816⟩,⟨Z739,Z1754,Z2850,Z3944⟩,⟨Z1001,(R u7 Z1968 7),Z3318,Z4063⟩⟩,⟨⟨(R u71 Z312 71),(R Z1347 u59 59),Z2363,Z3658⟩,⟨Z575,Z1547,Z2703,Z3860⟩,⟨(R u65 Z830 65),Z1798,(R u120 Z2909 120),Z3970⟩,⟨Z1045,Z2038,Z3372,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4129,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1103 70),(R u105 Z2147 105),Z3433⟩,⟨(R u65 Z399 65),Z1409,(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3722⟩,⟨(R u6 Z650 6),(R (R u32 Z1611 32) u64 64),(R u120 Z2793 120),Z3904⟩,⟨Z921,Z1866,Z3198,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4166,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1153 71),(R Z2221 u123 123),Z3522⟩,⟨Z474,(R Z1452 u61 61),Z2594,Z3780⟩,⟨(R u7 Z700 7),(R u50 Z1701 50),(R u120 Z2836 120),Z3928⟩,⟨Z954,(R u70 Z1938 70),Z3257,Z4031⟩⟩,⟨⟨(R u70 Z277 70),(R u90 Z1307 90),(R (R (R (R Z2299 u41 41) u46 46) u47 47) u61 61),Z3611⟩,⟨Z522,Z1517,(R u120 Z2678 120),Z3824⟩,⟨(R u48 Z752 48),Z1763,(R u120 Z2888 120),Z3950⟩,⟨Z1006,(R u71 Z1993 71),Z3322,Z4068⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z1372 u89 89) u123 123),(R Z2377 u112 112),Z3666⟩,⟨Z580,Z1573,(R Z2726 u61 61),Z3864⟩,⟨(R u50 Z852 50),(R (R Z1820 u44 44) u52 52),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R Z3976 u62 62)⟩,⟨(R Z1054 u69 69),(R u121 (R u105 Z2093 105) 121),Z3378,Z4103⟩⟩⟩,⟨⟨⟨⟨Z35,Z4135,Z35,Z35⟩,(R u7 Z1116 7),(R Z2169 u122 122),Z3439⟩,⟨(R u105 (R u65 Z412 65) 105),(R u90 Z1416 90),(R u57 (R u50 Z2493 50) 57),Z3737⟩,⟨(R u70 Z668 70),(R u1 Z1644 1),Z2817,Z3910⟩,⟨Z931,Z1884,(R (R Z3205 u122 122) u125 125),Z4014⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1168 32),Z2257,Z3557⟩,⟨Z481,(R (R Z1476 u89 89) u125 125),(R (R Z2616 u52 52) u59 59),Z3787⟩,⟨(R u71 Z721 71),Z1721,(R u120 Z2840 120),Z3934⟩,⟨(R Z975 u52 52),(R u70 Z1946 70),(R Z3261 u125 125),Z4037⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u105 Z2303 105),Z3616⟩,⟨Z528,Z1534,Z2682,Z3835⟩,⟨(R (R Z791 u96 96) u112 112),Z1777,(R u120 Z2896 120),Z3956⟩,⟨Z1022,(R u71 Z2002 71),Z3331,(R Z4075 u62 62)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u32 Z1381 32),Z2420,Z3691⟩,⟨(R Z601 u5 5),Z1579,(R Z2750 u125 125),Z3880⟩,⟨(R u90 Z876 90),Z1828,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3981⟩,⟨(R u6 Z1073 6),(R u121 (R u105 Z2102 105) 121),Z3385,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4153,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1130 7),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3446⟩,⟨Z434,Z1428,(R u57 Z2506 57),Z3759⟩,⟨(R u70 Z676 70),(R u65 Z1673 65),Z2821,Z3916⟩,⟨Z939,(R Z1900 u69 69),Z3211,Z4020⟩⟩,⟨⟨Z188,(R Z1210 u96 96),Z2264,Z3575⟩,⟨Z495,Z1481,Z2630,Z3801⟩,⟨(R u71 Z729 71),(R Z1745 u114 114),Z2845,Z3938⟩,⟨Z987,Z1952,(R u120 Z3295 120),Z4043⟩⟩,⟨⟨(R u71 Z308 71),Z1336,Z2311,Z3651⟩,⟨(R Z553 u44 44),(R u32 Z1538 32),(R u120 Z2692 120),Z3841⟩,⟨(R u1 Z804 1),Z1786,(R u120 Z2905 120),Z3960⟩,⟨Z1037,Z2011,Z3339,Z4080⟩⟩,⟨⟨Z368,Z1385,Z2425,Z3710⟩,⟨Z618,(R Z1584 u96 96),(R u50 Z2759 50),Z3884⟩,⟨Z900,Z1846,Z3095,Z3988⟩,⟨Z1079,(R u121 (R u105 Z2109 105) 121),Z3413,Z4114⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
