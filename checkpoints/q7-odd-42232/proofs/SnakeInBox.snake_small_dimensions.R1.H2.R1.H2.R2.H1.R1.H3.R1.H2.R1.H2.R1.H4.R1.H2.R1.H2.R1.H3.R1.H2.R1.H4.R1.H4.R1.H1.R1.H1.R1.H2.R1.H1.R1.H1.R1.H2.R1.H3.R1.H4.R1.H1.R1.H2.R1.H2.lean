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
private def s2457314 : Store4 := (node (node (node (node (node (lf 155653) (lf 1053937981860438178) (lf 16040845519) (lf 3424553)) (node (lf 1695919) (lf 11437260579666835947542) (lf 140202699612319) (lf 3424613)) (node (lf 119307280507029) (lf 69823216705567) (lf 7315742765) (lf 14228168788)) (node (lf 1335331) (lf 44535120453701) (lf 25502253116) (lf 102264782405656))) (node (node (lf 172037) (lf 15906250925) (lf 1794243) (lf 3350935)) (node (lf 3422740499) (lf 66524279136281) (lf 7181492323) (lf 3482023)) (node (lf 120409073885339) (lf 4094107681) (lf 13503584176538449985582) (lf 10200743943)) (node (lf 30239321546787) (lf 8560262142083443769480) (lf 17249059064) (lf 128654135607336))) (node (node (lf 40134926082057) (lf 11745452199) (lf 188022327394326) (lf 3244363)) (node (lf 14295408787) (lf 1116994424628641944) (lf 131407277777063) (lf 3219847)) (node (lf 12684894365) (lf 1630403) (lf 9372022478413690945710) (lf 15436144742)) (node (lf 8486285992611741450374) (lf 1679437) (lf 3227913) (lf 126456320278586))) (node (node (lf 1679517) (lf 3959840803) (lf 1117012018962530504) (lf 3473751)) (node (lf 100615582834835) (lf 499757) (lf 15638012073) (lf 1105925)) (node (lf 12819095707) (lf 56630687899719) (lf 3080313) (lf 13422960712)) (node (lf 8560118005452542083208) (lf 8707854109071898132676) (lf 3277077) (lf 139652204838996)))) (node (node (node (lf 1204357) (lf 3288703013) (lf 5436448841) (lf 3260715)) (node (lf 270353) (lf 105015777091735) (lf 1004422578034032798) (lf 3424615)) (node (lf 7969822186296669536392) (lf 140200551866551) (lf 15906726093) (lf 14630821978)) (node (lf 11208532131) (lf 1477224663142137864) (lf 2089087) (lf 119856968712216))) (node (node (lf 1220741) (lf 8707709976289488486564) (lf 22817710148) (lf 3522881)) (node (lf 10403094675) (lf 66524279021593) (lf 7315431461) (lf 3473779)) (node (lf 120409073868947) (lf 1441185969646010400) (lf 16040943791) (lf 12214255623)) (node (lf 56628540137507) (lf 58829979639883) (lf 3219847) (lf 109963377180726))) (node (node (lf 6198790635083801870468) (lf 16040452263) (lf 122610110881991) (lf 3211601)) (node (lf 7822122132367603810436) (lf 11584834534455804051482) (lf 130857454854310) (lf 3441021)) (node (lf 8117414157133615939732) (lf 5167980613) (lf 15906709713) (lf 16644104312)) (node (lf 10920724719606218145828) (lf 5436448837) (lf 3260685) (lf 116561655005256))) (node (node (lf 385041) (lf 12685090965) (lf 23220412490) (lf 3391835)) (node (lf 118209782145171) (lf 103916332482716) (lf 13355938164705535475786) (lf 1187973)) (node (lf 14966841503) (lf 113812943986883) (lf 25233924152) (lf 14362484822)) (node (lf 58827026571307) (lf 7449747535) (lf 3277079) (lf 136353804124246)))) (node (node (node (lf 1335431) (lf 7315234853) (lf 941365585509941392) (lf 3359031)) (node (lf 1319057) (lf 101167352037526) (lf 2883616) (lf 3359083)) (node (lf 50031738724379) (lf 140200551833759) (lf 69826438324327) (lf 15704563818)) (node (lf 1351717) (lf 128107668906183) (lf 210015244632126) (lf 139648178307096))) (node (node (lf 73735) (lf 7449485359) (lf 186922681532436) (lf 3342663)) (node (lf 1269907) (lf 16711622839) (lf 1603340847549022244) (lf 3375481)) (node (lf 2214830107) (lf 1597507) (lf 17114718415) (lf 13422362631)) (node (lf 100617059377319) (lf 129206509478091) (lf 3350935) (lf 126456051843126))) (node (node (lf 368657) (lf 3288703017) (lf 119311441764505) (lf 3375445)) (node (lf 47830836387863) (lf 104466222637226) (lf 16712016103) (lf 3359103)) (node (lf 4228128799) (lf 117111478853827) (lf 1153052362330144944) (lf 10201735192)) (node (lf 10920724719606218129416) (lf 13758980293) (lf 3211535) (lf 128656283091016))) (node (node (lf 1302673) (lf 12617810068) (lf 122610379350219) (lf 3375457)) (node (lf 7896026202252887867526) (lf 8523341883) (lf 130857723322570) (lf 11275378728)) (node (lf 270367) (lf 127008023060679) (lf 141303956054201) (lf 15704342545)) (node (lf 10994736874783114616866) (lf 14027448523) (lf 3490073) (lf 136354072559706)))) (node (node (node (lf 1597603) (lf 12684992683) (lf 1745043) (lf 3522871)) (node (lf 1543675923) (lf 3825655833) (lf 843875) (lf 3244399)) (node (lf 10404368998033204142098) (lf 4228358201) (lf 69826438324271) (lf 17046741118)) (node (lf 11342749859) (lf 128106595131529) (lf 140754603065534) (lf 116559507521576))) (node (node (lf 1122439) (lf 11879702699) (lf 1761367) (lf 3457353)) (node (lf 10182728842672787832836) (lf 12416524441) (lf 1612349146651181126) (lf 3473785)) (node (lf 4093878293) (lf 13356277955) (lf 140203773485263) (lf 14362001415)) (node (lf 127005338427555) (lf 129207314800843) (lf 3514795) (lf 109963645616186))) (node (node (lf 9887797121271134814212) (lf 797232803100295312) (lf 136903762026697) (lf 3490133)) (node (lf 84022336846697872777953286) (lf 1548349) (lf 136904835915945) (lf 3473791)) (node (lf 10805829783) (lf 1630279) (lf 1153051262549885104) (lf 12215001142)) (node (lf 97318121824393) (lf 15906513101) (lf 3326223) (lf 119860995244116))) (node (node (lf 1433735) (lf 31339772698647) (lf 999920078253801626) (lf 3490145)) (node (lf 10330428900450345598996) (lf 8523341871) (lf 130857655943338) (lf 12483338298)) (node (lf 88521357631641) (lf 7896134315035445444742) (lf 140754200232120) (lf 17046683665)) (node (lf 129204361715875) (lf 14966972619) (lf 3277083) (lf 139653412798566))))) (node (node (node (node (lf 286739) (lf 1417261) (lf 8781650092566125297862) (lf 3457321)) (node (lf 927837191354318982) (lf 11437233557518980268054) (lf 140202699579599) (lf 3457381)) (node (lf 6789122479188201341064) (lf 69823216672799) (lf 7315742797) (lf 14362001413)) (node (lf 3422855203) (lf 1477224663142154308) (lf 3113020) (lf 109961363914776))) (node (node (lf 303109) (lf 12684992677) (lf 1794195) (lf 3375425)) (node (lf 3422773267) (lf 3825541145) (lf 6913024067) (lf 3359091)) (node (lf 102815008776339) (lf 4094042145) (lf 16040943847) (lf 10201653272)) (node (lf 56627600613411) (lf 8560262142083443753096) (lf 3162371) (lf 136350717116456))) (node (node (lf 79790579942186610048679940) (lf 12819226795) (lf 188022327394326) (lf 3260747)) (node (lf 10537345173) (lf 1531963) (lf 128108608413863) (lf 3375485)) (node (lf 12684861589) (lf 1663171) (lf 17248936169) (lf 15704342535)) (node (lf 8486322024707295297670) (lf 5436448843) (lf 3178765) (lf 128655343566906))) (node (node (lf 1679533) (lf 3959840787) (lf 977398781112287384) (lf 3490135)) (node (lf 100615985504407) (lf 499741) (lf 136904835670185) (lf 1089543)) (node (lf 14966579355) (lf 56630687883331) (lf 25233924152) (lf 14227767313)) (node (lf 8560118009301034123400) (lf 1695823) (lf 3162391) (lf 119861129461846)))) (node (node (node (lf 1335429) (lf 4094042157) (lf 12396576851988690042896) (lf 3211569)) (node (lf 401425) (lf 101717107859607) (lf 1144036915530088606) (lf 3457383)) (node (lf 7969822190145161576584) (lf 140200551866543) (lf 15906726061) (lf 15435874309)) (node (lf 11476967587) (lf 128106595147973) (lf 25636626542) (lf 126454038577176))) (node (node (lf 1351813) (lf 1433647) (lf 22817710100) (lf 3547567)) (node (lf 1220755) (lf 11511308765289750265880) (lf 195720318304324) (lf 3506547)) (node (lf 837756402579759250) (lf 1441185969645944864) (lf 17114718439) (lf 12214919222)) (node (lf 56628540203047) (lf 58829979607107) (lf 3227907) (lf 116560447045686))) (node (node (lf 7379382255801213173892) (lf 16040583343) (lf 122609976533143) (lf 3244369)) (node (lf 1237015) (lf 105016045559979) (lf 127558852591782) (lf 3473789)) (node (lf 1302559) (lf 5704851525) (lf 17248886993) (lf 17046683655)) (node (lf 10920688686960707141640) (lf 7315529805) (lf 3293453) (lf 117661166649416))) (node (node (lf 647185) (lf 12617973924) (lf 23220412442) (lf 3440987)) (node (lf 118209782210711) (lf 1564735) (lf 13355938164705535475754) (lf 10200743941)) (node (lf 8191210140627843104918) (lf 127007083520195) (lf 25233924152) (lf 14630920282)) (node (lf 58827831877675) (lf 5302214727) (lf 3375385) (lf 139652339056726)))) (node (node (node (lf 1597575) (lf 7315365933) (lf 1761493) (lf 3408183)) (node (lf 1450129) (lf 104465886920854) (lf 23622975520) (lf 3391851)) (node (lf 50031738740763) (lf 860289795624386718) (lf 61030076833871) (lf 16643981317)) (node (lf 2751766563) (lf 128106595147913) (lf 141304358756543) (lf 100066832859176))) (node (node (lf 188423) (lf 4228243495) (lf 14564368533) (lf 3375433)) (node (lf 1220629) (lf 101717107875993) (lf 195720318058532) (lf 3408249)) (node (lf 1946378261) (lf 4765294659) (lf 17114718383) (lf 13422878792)) (node (lf 127005338443943) (lf 129206375243971) (lf 3416479) (lf 128655075131446))) (node (node (lf 630801) (lf 11215841098488869093392) (lf 136903762043081) (lf 3391829)) (node (lf 47832447000599) (lf 104466222637210) (lf 15638257865) (lf 3383707)) (node (lf 2080595991) (lf 954873085387358340) (lf 1071986469257216176) (lf 11274616849)) (node (lf 97318121824421) (lf 14832738507) (lf 3244303) (lf 136352864600136))) (node (node (lf 1433745) (lf 103366442385556) (lf 14967070923) (lf 3408225)) (node (lf 7896026205551422750854) (lf 4228309039) (lf 130857723322538) (lf 12214255621)) (node (lf 2214830105) (lf 127007486173379) (lf 136904835801273) (lf 15704662122)) (node (lf 129204227498147) (lf 14027448519) (lf 3522841) (lf 139652607492186)))) (node (node (node (lf 873787397950718084) (lf 15906218155) (lf 1794263) (lf 3178809)) (node (lf 1812111379) (lf 8120639543) (lf 876643) (lf 3285391)) (node (lf 102815008792731) (lf 4228358177) (lf 69826438291535) (lf 1187847)) (node (lf 11611218085) (lf 7969930299079227113608) (lf 140754602934462) (lf 117659019165736))) (node (node (lf 1237127) (lf 11879702695) (lf 22951944262) (lf 3490121)) (node (lf 10182981046451145187332) (lf 16711622825) (lf 1612349146651181094) (lf 3506553)) (node (lf 10537361557) (lf 13624713411) (lf 140203773485231) (lf 14362402902)) (node (lf 127005875298467) (lf 129207314768067) (lf 3547567) (lf 116560715481146))) (node (node (lf 1417361) (lf 3959873587) (lf 119311307448473) (lf 3359063)) (node (lf 84023517438318590189256710) (lf 499771) (lf 128108608430249) (lf 3506559)) (node (lf 12819112095) (lf 47833655337027) (lf 811059) (lf 12482723857)) (node (lf 128104447402121) (lf 14832738501) (lf 3424531) (lf 126458065109076))) (node (node (lf 1695879) (lf 34638307680295) (lf 121510263619740) (lf 3514795)) (node (lf 10330428896601853558792) (lf 8523341855) (lf 1941613) (lf 13422362629)) (node (lf 88521290514576) (lf 8486466154191170060422) (lf 136904768684216) (lf 17046839422)) (node (lf 129205167055019) (lf 16040714443) (lf 3227941) (lf 136355146301546))))) (node (node (node (node (lf 548883) (lf 3288703019) (lf 1712209) (lf 3506473)) (node (lf 1187857) (lf 11437260579666835849238) (lf 140202699579551) (lf 3359079)) (node (lf 7969714099905612644488) (lf 105015911309487) (lf 893005) (lf 14362386518)) (node (lf 2886000675) (lf 1477220814650114056) (lf 25502253116) (lf 116558433779736))) (node (node (lf 565253) (lf 15906218149) (lf 981902380739608722) (lf 3408193)) (node (lf 10109040946669330530323) (lf 8120639529) (lf 7181459523) (lf 3391859)) (node (lf 120407194820755) (lf 11806195463340117327904) (lf 17114718443) (lf 11274616839)) (node (lf 56628003282983) (lf 1663051) (lf 3187075) (lf 139649252048936))) (node (node (lf 79791760533807327459983364) (lf 16040452267) (lf 14564384967) (lf 3342667)) (node (lf 14295441557) (lf 33539064487963) (lf 131407143297191) (lf 3391869)) (node (lf 14832345237) (lf 1613893) (lf 17248936145) (lf 15704580202)) (node (lf 1384489) (lf 5167996997) (lf 3195149) (lf 136351925076026))) (node (node (lf 918828892453732484) (lf 11289668611578869858322) (lf 1117012018962530456) (lf 3539287)) (node (lf 118208171548823) (lf 12685107373) (lf 1117020816129196200) (lf 1187845)) (node (lf 12819095703) (lf 56630687948871) (lf 25233924152) (lf 14228267092)) (node (lf 8560118009301034107016) (lf 5436465227) (lf 3211543) (lf 126458199326806)))) (node (node (node (lf 1597573) (lf 7315267629) (lf 14027448521) (lf 3309873)) (node (lf 663569) (lf 104465954168998) (lf 1144036915261587614) (lf 3506535)) (node (lf 7969822190145161560200) (lf 140200551866527) (lf 130307833036972) (lf 15436128358)) (node (lf 11476983971) (lf 119311039013063) (lf 210015244632126) (lf 128653061865496))) (node (node (lf 1613957) (lf 3288719403) (lf 186922681532436) (lf 3227973)) (node (lf 10403111059) (lf 12416639145) (lf 195720318304292) (lf 3539315)) (node (lf 981871590655615122) (lf 1441185969377509408) (lf 16040911055) (lf 12482723847)) (node (lf 100616656707747) (lf 12175256455500821782594) (lf 3260675) (lf 117659958689846))) (node (node (lf 7379454313395251101828) (lf 1450033) (lf 999917878962077846) (lf 3260753)) (node (lf 47830433718291) (lf 105016045559963) (lf 1071984270166769830) (lf 3506557)) (node (lf 2214846491) (lf 5704884293) (lf 17248690353) (lf 17046757502)) (node (lf 10920724715757726105608) (lf 7315497029) (lf 3326221) (lf 119860189937736))) (node (node (lf 647199) (lf 12617973908) (lf 190221619118106) (lf 3490139)) (node (lf 6715326495144419672198) (lf 4228341815) (lf 13355929156955920744490) (lf 10201636888)) (node (lf 1318945) (lf 118211393167559) (lf 141303956185305) (lf 15435874321)) (node (lf 58827831861283) (lf 7449731147) (lf 3408153) (lf 126458467762266)))) (node (node (node (lf 1335443) (lf 11879686315) (lf 1794261) (lf 3424567)) (node (lf 1712273) (lf 1515577) (lf 23622975520) (lf 3457387)) (node (lf 50031738707987) (lf 1144019321196232862) (lf 61030076833839) (lf 16644087928)) (node (lf 3020234789) (lf 128107132035269) (lf 140203773386943) (lf 102265856147496))) (node (node (lf 319495) (lf 7449468967) (lf 14295802005) (lf 3408201)) (node (lf 46730922074131) (lf 136901614297257) (lf 1892455) (lf 3424633)) (node (lf 2214830101) (lf 5033730115) (lf 140203773485287) (lf 14227767303)) (node (lf 127005875314855) (lf 129207314784459) (lf 3449251) (lf 136351656640566))) (node (node (lf 237573) (lf 11879702697) (lf 119311441666201) (lf 3424597)) (node (lf 47832446984211) (lf 103366643761306) (lf 15638257833) (lf 3408255)) (node (lf 4228112411) (lf 954875284410613892) (lf 1153052362329948336) (lf 11275477032)) (node (lf 128104447402149) (lf 15906480331) (lf 3260687) (lf 139651399532616))) (node (node (lf 1695889) (lf 1499191) (lf 14967070875) (lf 3440993)) (node (lf 1253401) (lf 4228309023) (lf 1071986469458493610) (lf 12214902838)) (node (lf 270365) (lf 127008023044291) (lf 140754200363224) (lf 16643981329)) (node (lf 129205167038635) (lf 14966989007) (lf 3162395) (lf 128658296356966)))) (node (node (node (lf 1089541) (lf 11879686309) (lf 1761475) (lf 3359035)) (node (lf 3422724115) (lf 31339772715033) (lf 811075) (lf 3309935)) (node (lf 120407194837147) (lf 4228325409) (lf 69826438291503) (lf 1105937)) (node (lf 774711505958748292) (lf 8560226109437932765320) (lf 140203706269886) (lf 119858042454056))) (node (node (lf 1368199) (lf 12819243183) (lf 22951944214) (lf 3162443)) (node (lf 10268876947) (lf 16711622809) (lf 1612345298024710182) (lf 3539321)) (node (lf 12684861595) (lf 1614019) (lf 140203773452495) (lf 14630838362)) (node (lf 127005875364007) (lf 981897982156300482) (lf 3383707) (lf 117660227125306))) (node (node (lf 1679505) (lf 3691405347) (lf 136903762026649) (lf 3408215)) (node (lf 84023517546404981246148614) (lf 4094124077) (lf 16712016073) (lf 3539327)) (node (lf 14966595743) (lf 56629748359235) (lf 24831082546) (lf 12483436602)) (node (lf 128105521160357) (lf 15906480325) (lf 3178773) (lf 128657088397396))) (node (node (lf 1433759) (lf 30239992635415) (lf 140202699612375) (lf 3375461)) (node (lf 10330428900450345598984) (lf 69823216705591) (lf 893035) (lf 13422862408)) (node (lf 88521290481808) (lf 8486466157489704943750) (lf 1153058409375531192) (lf 92369177608216)) (node (lf 129205167022243) (lf 14966972615) (lf 3309861) (lf 139653681234026))))) (node (node (node (node (lf 9518817198302440767492) (lf 7315234859) (lf 5436465225) (lf 3244331)) (node (lf 139273) (lf 105015777091751) (lf 1144036915530088654) (lf 3408231)) (node (lf 7969822190145161576596) (lf 105015911309471) (lf 892973) (lf 14630469637)) (node (lf 3422904355) (lf 1477224663142154248) (lf 25502253116) (lf 117657945423896))) (node (node (lf 1122437) (lf 15906349229) (lf 1744981) (lf 3440961)) (node (lf 10134659219) (lf 8120639513) (lf 7315677253) (lf 3424627)) (node (lf 120409073901723) (lf 1441185969646010416) (lf 16040943823) (lf 11275395112)) (node (lf 56628540153895) (lf 58829979623499) (lf 3195139) (lf 102266795671606))) (node (node (lf 110512261243017) (lf 12819226791) (lf 14564384919) (lf 3178833)) (node (lf 14295474325) (lf 11584834534455804051498) (lf 130857454854342) (lf 3416479)) (node (lf 14832607389) (lf 5704818755) (lf 17248919785) (lf 16643981319)) (node (lf 26940786647049) (lf 7315497035) (lf 3244301) (lf 139650460008506))) (node (node (lf 253969) (lf 12685090981) (lf 1794139) (lf 3359067)) (node (lf 118209782161559) (lf 12685107357) (lf 1925227) (lf 1089553)) (node (lf 14966579351) (lf 98531217785703672605851654) (lf 25233924152) (lf 14362001425)) (node (lf 1400875) (lf 5436465223) (lf 3227927) (lf 128657222615126)))) (node (node (node (lf 1204359) (lf 4094009381) (lf 14027432137) (lf 3277107)) (node (lf 1187977) (lf 104465954168982) (lf 2883664) (lf 3539303)) (node (lf 1269787) (lf 140200551833775) (lf 1957999) (lf 15704342533)) (node (lf 93469629776035) (lf 114912455614601) (lf 25636626494) (lf 136349643374616))) (node (node (lf 1105927) (lf 3288719399) (lf 186922681532436) (lf 3227975)) (node (lf 1237139) (lf 12416639129) (lf 195719646969892) (lf 3252619)) (node (lf 1286173) (lf 1441184869865881632) (lf 16040911023) (lf 12483354682)) (node (lf 127004935774371) (lf 12175328513094859710530) (lf 3326211) (lf 119858981978166))) (node (node (lf 237585) (lf 3288719401) (lf 136903762043093) (lf 3342673)) (node (lf 30238650343447) (lf 105015911211163) (lf 130857387475110) (lf 3539325)) (node (lf 2214846487) (lf 97926090784102505085681668) (lf 1153052362330144976) (lf 10200743953)) (node (lf 10920724719606218145800) (lf 14027432139) (lf 3162383) (lf 126457259802696))) (node (node (lf 9961593105864873607174) (lf 12349374612) (lf 190221619118106) (lf 3318163)) (node (lf 7895918115861830975622) (lf 4228341807) (lf 131407546245323) (lf 11274616837)) (node (lf 2214846489) (lf 127007486189767) (lf 141303956185273) (lf 15436226662)) (node (lf 10994520702001000833058) (lf 7449731143) (lf 3424537) (lf 128657491050586)))) (node (node (node (lf 1597587) (lf 11611234469) (lf 1745091) (lf 3473719)) (node (lf 1204243) (lf 3825655849) (lf 23622975520) (lf 3162479)) (node (lf 10404224882845128286226) (lf 1144019320927797406) (lf 69826438324303) (lf 17046683653)) (node (lf 10773096719422698307588) (lf 128107668906181) (lf 140754603065566) (lf 109962437656616))) (node (node (lf 581639) (lf 7449600047) (lf 990910679573102740) (lf 3424585)) (node (lf 46731190542357) (lf 136901614297241) (lf 61029808136231) (lf 3449251)) (node (lf 4093911069) (lf 5033746499) (lf 131407411994799) (lf 14228185172)) (node (lf 100617059360931) (lf 129206509461699) (lf 3482023) (lf 139650191573046))) (node (node (lf 630813) (lf 11879686313) (lf 136903762043033) (lf 3473749)) (node (lf 47832447049751) (lf 104466155389082) (lf 136904835915977) (lf 3441023)) (node (lf 4228112407) (lf 954875284611965060) (lf 1153052362061512880) (lf 12214255633)) (node (lf 101716705222823) (lf 14027432133) (lf 3293455) (lf 117661971955796))) (node (node (lf 1302663) (lf 31339772796951) (lf 122610245001371) (lf 3473761)) (node (lf 84626873552489231146975240) (lf 8523341879) (lf 129758144315562) (lf 12482723845)) (node (lf 270361) (lf 127008023109831) (lf 140754200363192) (lf 16644186232)) (node (lf 102816082649251) (lf 13893198023) (lf 3195163) (lf 136354877866086)))) (node (node (node (lf 73733) (lf 12685025453) (lf 1761427) (lf 3391803)) (node (lf 1812127763) (lf 66524279136297) (lf 811043) (lf 3342703)) (node (lf 102814874558611) (lf 4228259873) (lf 13503516619794991923246) (lf 1187975)) (node (lf 1368103) (lf 8560262138234951729288) (lf 17249067257) (lf 126455112319016))) (node (node (lf 1630343) (lf 16040468655) (lf 188022327394326) (lf 3195211)) (node (lf 10537312403) (lf 136901614182553) (lf 13208364209366475784230) (lf 3187075)) (node (lf 10805813397) (lf 13624729795) (lf 140203773452463) (lf 15435874311)) (node (lf 6715398561535624495238) (lf 1053955576194228418) (lf 3211529) (lf 119859250413626))) (node (node (lf 1417373) (lf 3691405331) (lf 136903761928345) (lf 3424599)) (node (lf 84023517546408279781031942) (lf 4094124061) (lf 16712016041) (lf 57349)) (node (lf 10671579287) (lf 56630151028807) (lf 2039929) (lf 13422362641)) (node (lf 128104447385737) (lf 15906611405) (lf 3227925) (lf 136353669906516))) (node (node (lf 1695903) (lf 11437260579666835947558) (lf 140202699612367) (lf 3391845)) (node (lf 10330428900450345582600) (lf 69823216705583) (lf 7315742797) (lf 14227767301)) (node (lf 88521156264080) (lf 1646665) (lf 3113068) (lf 100065759117336)) (node (lf 837765199746654370) (lf 16040714439) (lf 3408169) (lf 139654620758136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15a2400c2a50f25 0x66413745698536 0x1064062801b1007 0x6bc2654805882e) (w 0x107420f801a900f 0x202e19d84f09013 0x158c35186d30d61 0x16d4364480d8aba)) (q (w 0x1ba408c57f101f 0x1b042e848138ba2 0x2056003806f0b4e 0x191a40bc1a90356) (w 0x1ac42b048198d7e 0x207632d881b8b7a 0x12b240cc8190b9d 0x1b4c308481f8322))) (q (q (w 0x168c35f85c29043 0x1a411c00700b2 0x16a42e245a38b46 0x17462e885c580b2) (w 0x13e411383d500c9 0x16f4328482589e6 0x16cc329842a904f 0x20ae413865a9053)) (q (w 0x1a0a416c0d30501 0x20c6255882f8b6e 0x20ce18684850b39 0x1a2a41ac0b30855) (w 0x185e30b88378d42 0x205e06b80d5102d 0x20e633f86c70d65 0x165a41dc1f705ad)))) (q (q (q (w 0x92c041483d8b3e 0x1a463698690907f 0x13f427448418d86 0x148c27c48438936) (w 0x6bc26c84ca908b 0x21260fe84f8908f 0x7ba41fc3ff107d 0x127400341ef845a)) (q (w 0x12b2425c5a90b4e 0xd2c257484d8932 0x21463698684909f 0x18262fc869b0c11) (w 0x10ea429c2b10521 0xd841c2485586ca 0x18ba42cc6fb10af 0x1adc36b462f8d5e))) (q (q (w 0x15aa42ec65f10b7 0x18ea42fc5b70d72 0x21861c2863b8b72 0x133242fc85f0c05) (w 0x15aa431c4d30a56 0x1872432c5bd0d62 0x1a8435c48678b7a 0x21ae24c84ae90d3)) (q (w 0x159c35985b30cfe 0x12e2436c0250046 0x2144358486f86be 0x21ce36986d090e3) (w 0xaec2bd48758d62 0x21e6363865290ef 0x1a8432b487b8c6a 0x21fe216887d8d06))))) (q (q (q (q (w 0x1a8e2de86a30ab9 0x9401184af0cfa 0x220e2dc86589103 0x1592442c2ad0521) (w 0x1acc2b2488790ea 0x222e32985b31113 0x732434c8690c05 0x8c00f885f90be)) (q (w 0x2202447c6ef111b 0x8421648818932 0x6d41484891804a 0x225622785789127) (w 0x225e2d986c50b05 0x1acc44cc6c70d89 0x22762b585831137 0x1bba44fc52b0b31))) (q (q (w 0x16dc30148a1839a 0x229616d85829147 0x1c2a453c2b1051d 0xe143778361036a) (w 0x16f4368858e9153 0x10ec1f7858a9157 0x22be43a858e915b 0x1b042fb48b18aca)) (q (w 0xb6c16986f69167 0x104c37f48b585b2 0x194c0128021085a 0x7c07f85ed0b66) (w 0x1bcc14c81770042 0x22e62718876916f 0x22ee2da86b50ac5 0x137c38581a70ddd)))) (q (q (q (w 0x1adc31348bd89a2 0xb6419448bf8d6a 0x17d635f85f49183 0x188a461c5b50d69) (w 0x15d2462c6110da6 0x22dc38148c789ba 0x232642d858c916f 0x1aec465c67b0be1)) (q (w 0x233e2b280ff119b 0x162a468c6c70cfd 0x1aec2b248d3910e 0x17c62f888d58b72) (w 0x8c00f84e31141 0x235e1f4858a9143 0x15d246cc2b10af1 0x209c36848db89a2))) (q (q (w 0x160c2dc86cc904f 0x1bfc21885b98cb2 0x94010841305b6 0x23762da86748cb3) (w 0x1c0a46fc2470105 0x16a42fb81170cb2 0x22dc13a80df0bca 0x1540a980010dbe)) (q (w 0x54e17588a680ab 0x233a2d4c1b51109 0x1b422f2c021003e 0x19662c685f79036) (w 0x131a2f2c2a70bc9 0x5dc2f2481b86e2 0x233e29e8596916f 0x23442ff48e18906)))))) (q (q (q (q (q (w 0xb6c18486f691c7 0x163c38b88b511cb 0xb4a45ac10f0652 0x22a437d48e78612) (w 0x67c2bb88a1039a 0x8c00f88530562 0x6d426448a1804a 0x1b4431388b49153)) (q (w 0x17ac2f785bd0b6a 0x22d6010801f01fe 0x1242474c3610875 0x1b44475c5bd0ce2) (w 0x23be44886fe91db 0x2162478c8ed0b1d 0x126425e485988b2 0x1c2c37d836111e7))) (q (q (w 0x23d60cf81b509c6 0x195247bc17711e1 0x16e444848f9901e 0xd84430868c8b73) (w 0x138c37d886191ea 0x214c0da85770e16 0x9400f82a30dde 0x23dc38b859f052a)) (q (w 0x1bcc0bb80cb116a 0x32c0a9805501a6 0x15602a80d30de6 0x54e012802310d5) (w 0x158435985b30cfe 0x179438948b58e16 0x213a02ac17700aa 0x19f425745e590fe)))) (q (q (q (w 0x23d62c686d10b7a 0x23de0b482470629 0x180247dc8730cf9 0x146c2c546018d6e) (w 0x238e471815291fb 0x1c0a47fc6330709 0x194c21849018826 0x5dc07f85ed0b66)) (q (w 0x240e0128021003e 0x1bfa482c2b10af5 0x1bca480c9011206 0x1bba481c2f7114e) (w 0x7c45e81cd09be 0x240a483c5ff0046 0x6b4404490385d6 0xa8c37986ef10a6))) (q (q (w 0x2026370801d0532 0x242632986c70ce5 0x1c2a485c2950af1 0x2024480490d82a6) (w 0x1c5a404c7030196 0xbac194858f11ca 0x17ac2de86d1114e 0x3fc2f785b50c4e)) (q (w 0x1bcc0bb801f0042 0x180c31c88a091cb 0x34c06588e49143 0x218438548e59012) (w 0x7c45c84d90df6 0xa8c3774861804a 0xa542bd885310c2 0x224442c86fe90c3))))) (q (q (q (q (w 0x1b442de86330ca2 0x7c18487170b1e 0x23fa42cc2eb004a 0x12f247fc025003e) (w 0x187434282c90ab6 0x1bec1b088ff0b7a 0xb6c2dc86ff08b2 0x1c2c17588590dee)) (q (w 0x67c15186ef036a 0x239443088a710a6 0x34c37980550196 0x16c42ec40559012) (w 0x69c44645b180de 0x15445b87128b73 0x17660da88b480ab 0x221230ec3610971))) (q (q (w 0x238c38545d98bb2 0x22f4404c4d1039a 0x137c3778023003e 0x2186268890c90b3) (w 0x7c26f88090ddd 0x214433e48098046 0x214c0cf8808916b 0x15ec06588590de6)) (q (w 0x15437582bd08ae 0x167c38b48098e06 0x2244413858e90b3 0x240c2bd845d0dfe) (w 0x15437582bd0196 0x19f443048b790b2 0x240c2c786d10b7a 0x216642c88b70196)))) (q (q (q (w 0x16dc48388a10de5 0x224432986570b66 0x15dc2bc845d0dfe 0x1bac15e80cb10b2) (w 0x196a404c80900aa 0x20ac21d48598da6 0x197e35b865e9143 0x163c45ec85d0875)) (q (w 0x163a472c36111c7 0x202438948ff85ee 0x2406364857e9013 0x2182481c5251079) (w 0x218632b85b70d06 0x1bbc26c88810e15 0x5ea440c277052e 0x42c084813f02b6))) (q (q (w 0x1b8400e84dd009a 0x15437580cb0dca 0xaac0e289078ada 0x229c2f185a50c36) (w 0x1b7c44086f301ba 0x22dc02a80cb0002 0x63898809052a 0x54c06ec8b50979)) (q (w 0x1c2c37d849906c2 0xa5c37784d91172 0x137c483427984f2 0x32c13c86f3114e) (w 0x414a88b70ada 0x15ea000c8090e26 0x21cc361427988ae 0x15da2f1c57f0557))))))) (q (q (q (q (q (q (w 0x196c21d461b852a 0x218444846df8b7a 0x1bac485845d0dfe 0xa4230dc61b00aa) (w 0x430d4861833e 0x12ba000c7131012 0x186e32b85b70d06 0x15e2341c2bd0aed)) (q (w 0x67c2644579857a 0xbdc2c64809911a 0x143c29587171103 0x1b44483c809116f) (w 0x159438586b10b7a 0x1bbc15786f30b72 0x402a86eb0572 0x16e4483870a9217))) (q (q (w 0x31408480470dde 0x16f436888910dfe 0x1acc2d986530d62 0x1bac06580010aca) (w 0x132487c90b00aa 0x314084890f100a 0x16cc32988910dfe 0x1b8400e85650d66)) (q (w 0x15437580cb0dca 0x2242487c90b0002 0x244e37f89119116 0x5b446049158826) (w 0x1bfc062810704da 0x16d432986271122 0x159435986b50b66 0x243c379828f05d6)))) (q (q (q (w 0x402a86eb0196 0x21e435948c19216 0x245e4888000921f 0x1bfa48cc2310659) (w 0x1bac3818451122e 0x7c42b491780aa 0x13f43874857804a 0x247617e858e9237)) (q (w 0xa440cf81b5111d 0x1322447c0010196 0x23fc0c487170a56 0x106420b826f0036) (w 0x215c385888f0de6 0x1bfc062845b0df6 0x1b4432986391122 0x1ae42de85b30b6e))) (q (q (w 0x245c2b286b10d66 0x15437586e1003a 0x223e460890b0002 0x1bec1c28359099d) (w 0x1c2c0cf854309a6 0x1bcc37785b9111a 0x9400f82af0572 0x16dc31c80550dd6)) (q (w 0x16e600085630d72 0x16e4083816d0921 0x158c35a85b50cea 0x15437580cb018a) (w 0xa422dcc88f0002 0x16e448948c18376 0x242e48b85b98002 0x1bbc446819f099d))))) (q (q (q (q (w 0x1c2c1ac854309aa 0x116c37d8857070a 0x18e448588910dfe 0x1ae42d985b70ca6) (w 0x7c2dc856b0d66 0x402a86eb004a 0x14b426345b9911e 0x223e15286ee911b)) (q (w 0x18e2485c6b90ac1 0x230c2b049138d42 0x247e2fb858e922f 0x16cc490c6b30ac1) (w 0x194e21686531247 0x32c14d85d90de5 0xa422ecc0010b72 0x17644474925835a))) (q (q (w 0x12ca2dcc0010b72 0x20e42b045d989f6 0x15415c86ea911f 0x1b8400e8804924f) (w 0x201649380550dd6 0x8440286530dfd 0x241a402c001004a 0x7340d3870b09a6)) (q (w 0x16f42db86d10c06 0x1bcc2b586b10d72 0x1bac011801f055e 0x201437782a500aa) (w 0x134c26449078002 0x1bbc1528914924f 0x248ac001100a 0x56c147492990da)))) (q (q (q (w 0x14b445b80830de6 0x1b4426988090a5e 0x41c2b586b10b7a 0x244437f845b018a) (w 0x1b8448389290e16 0x15437580cb0dca 0x20143778001054a 0x22dc2ec8554820f)) (q (w 0x15437582af0de6 0x19fc35885bd0da2 0x1c2c12686b30b66 0x18e41c4840510ae) (w 0x16dc30181d1004a 0xa9400f856b0d72 0x1bec48a87030046 0x16e440286ef020e))) (q (q (w 0x22dc26745b98002 0x67c35885bd0da2 0xd6442b870b039a 0x180c0128639070a) (w 0x7c2b586b90b6e 0x245438182a50046 0x41c00086ef0df6 0xa443794107900a)) (q (w 0x67c06585b9020e 0x1ae42db8603039a 0xa9400f80230ad6 0x640286ef0002) (w 0x1f82083c36f098d 0x15622dbc7eb089e 0x16c02e80950a1a 0x176629785568b73)))))) (q (q (q (q (q (w 0x22321edc3db06a9 0x6e4264460386ee 0x6d40f146398a5e 0x624145826e8cff) (w 0xcec1e883548517 0x18f635f863c900b 0x4541d583a71045 0x7b423584690222)) (q (w 0x19bc34e41eb83d6 0x175e037851f0bae 0x12ac404c87d0851 0x248c36248578696) (w 0x1a02446c57f10fb 0x241e25588b79022 0x1b14488c4fd0afd 0x1acc494c5b3122b))) (q (q (w 0x168a496c5611257 0x21fc25545a38b4a 0x21fe1a584aa8b4b 0x6d43ac492f8ec2) (w 0x204435a493183c6 0x24d632e843e9267 0x3e22e1c5c300b1 0x104c3b4493782ee)) (q (w 0x5c417a832c9273 0x245648a87729277 0x8261078209065d 0x1ba49ec0d3087d) (w 0x24fe0ba85d18ba2 0xa4a2d3c6c10b4d 0x143c263494185d6 0x251616c826a9287)))) (q (q (q (w 0x16024a3c25b0ab9 0x2cc137494989fa 0x253627e84aa9297 0x1b4c2f5494f8936) (w 0x69c25e46118c22 0x254e203849692a3 0xa024aac2d90b01 0x12aa4abc0d305da)) (q (w 0x31413843498692 0x256e28884ba92b3 0x792491c9231229 0x2576049808f056a) (w 0x1a024afc2b104d5 0x137c0f2480f901e 0x16e24b0c093011e 0x15cc2b885b98126))) (q (q (w 0x25222b9c9230eee 0xa8c07f4963901e 0x1d843a881770082 0xc924b2c45308ae) (w 0x5dc15180ff038e 0x16120e3c28f05d6 0x1d841a5842d11f2 0xc9622e845f0eca)) (q (w 0x32c06981c70eb1 0xc943a882a3126e 0xb644b2876909fa 0x1d54137826b0166) (w 0x248c3bb857312c2 0x24542d985ed0c4a 0x18a20e3c7730322 0xa9c2b343258b76))))) (q (q (q (q (w 0x15ce0bb8328885b 0x163a2ddc42b0ec9 0x13f43b9462985e2 0x248e0dd84ca922b) (w 0x12b249bc1bb099d 0xa844984961911e 0x24c6049808f052a 0x71c4b2c8b70959)) (q (w 0x15da4b3c7730936 0x24544b349698576 0x259e175858e922b 0x24c04782b50cfd) (w 0x25ae1a584288cff 0x10f446ac8d50cc5 0x1c7c05780ee92db 0x34c21e496f80e2))) (q (q (w 0x25ce059826c92e3 0x1ac24bac88b0855 0x5dc248497790b2 0x196a4bdc67312f3) (w 0x5dc21e865b91d6 0x228421548eb81a6 0x25f616c85829143 0x124435ac8dd0d69)) (q (w 0xa9c0bb88dd8aca 0xa9c085875092ff 0x2606048808f052a 0x1ba41be83550739) (w 0x23c03a871f00ba 0x20ac2144983812a 0x26161a5882b8876 0xb644b9498786c2)))) (q (q (q (w 0x26260d3875492e7 0x262e32e86c70d49 0x23fa4c6c3590dbd 0x10a22dec5bd0da2) (w 0x1a22368c6db1106 0x1adc30a498f8d6e 0x12ea4c8c6d70c2b 0x265624c8993834e)) (q (w 0xe824cbc9790ea1 0x26661b884d708a6 0x15824cdc5bd0ce1 0x16f435846b58d6a) (w 0x162a4cfc561133b 0x1a242da89a18dae 0x268e26885568b6b 0x1ddc4d2c5f70b15))) (q (q (w 0x26a622b8578934f 0x12424d5c0c50581 0x31408649ad8636 0x42a4d8c751135f) (w 0x23c07389b3856e 0x226433949b58122 0x12444dcc583136f 0x26f606588a69377)) (q (w 0x22ec36449bf85d6 0x24ce49985629177 0x162a4e0c5a10aa9 0xaac2c149c38556) (w 0x16cc362857e938b 0x1dcc29285548b67 0xaf422e89ae8d8b 0x161a4d7c091011e)))))))) (q (q (q (q (q (q (q (w 0x210427549c79136 0x27261cd87609083 0x1d5233cc67b0cf1 0x15aa498c2a91262) (w 0x272e248858f063a 0x12e24e6c2a10ad5 0x1ba345c6a10d16 0x205c13f45d38ba6)) (q (w 0x6421249cf8502 0x222c2144425802a 0x16324e8c34b1117 0x243c21449d385e2) (w 0x262425d490f8ac2 0x27561ac843a9313 0x16324ebc2eb0519 0x148c3b949d98a1e))) (q (q (w 0x24c27d84fd0aa6 0x216c35349db812a 0x262242dc55d0b16 0x2194342498989be) (w 0xe8c1a8837c8d0b 0x23c38f80750742 0x20dc3304351812a 0x2776295859690cb)) (q (w 0x165a4efc34b0861 0x39c3ac49e18a6a 0x18ac30c49e38ea2 0x279609b84908c33) (w 0x1b6231bc6b70c6d 0x1adc2f7468b8d16 0x19ec36d858a8bdf 0x1adc34049e78cc6)))) (q (q (q (w 0x10a440886548d03 0x19524f4c34b1023 0xd844e446558d6e 0x272604a808f06b2) (w 0xa4a1a8c4dd06a1 0x186c21449eb8612 0x27b614a826e8c37 0x17a24f7c2d904d9)) (q (w 0x1bc06c85d50d36 0x1a5e35f869693e3 0x27ce2ae898b0875 0x27d625c88b50955) (w 0x27de3f884590f99 0x173a418c8310d51 0x262c4b845cf8d7e 0x126c3fa46bf928e))) (q (q (w 0xd0c1df49478932 0x1d2404143bf88f2 0xc44242859a9317 0x20c6418855c93f3) (w 0x114c46349fb8696 0x14cc1858598918f 0x237e01e88de93fb 0x21ee214887b0709)) (q (w 0x25a24fdc25b13f5 0xe04247496989be 0x1b1c352855c93ff 0x9fa500c6130d4b) (w 0xa5c12d8a0385da 0x281e24c8856940b 0x1f0a504c3d90821 0x50c0644a0b85b6))))) (q (q (q (q (w 0x15d2506c26f04d6 0x5a418a4a0f8b3e 0xfcc1ff85529423 0x23243444a1386f2) (w 0x19d44f285829193 0x25dc2204a158d92 0xd8450cc561142f 0x28760dd82929437)) (q (w 0x1a2635b86890975 0x209250fc1b50519 0x288616b82d1027a 0x3f2511c4990975) (w 0x11f42ce45eb8bd6 0x289e0fe82d0944b 0x2066205881900dd 0x1672514c5110b15))) (q (q (w 0x85c1684a2b8a6a 0x28be0c682d0945b 0x15f2518c0470205 0xb42519c4e308be) (w 0x1abc3164a3585b2 0x169e2d380068c5b 0x160c51bc8990cb9 0x16433785ca9473)) (q (w 0xc0e181858e8b97 0x1ba337c49b0a3d 0x142c03245cf8b9e 0x58c1694a3b8a12) (w 0x1a4e3638692947b 0x1a524e3c9c70ac9 0xee420146958d42 0x201601688048d43)))) (q (q (q (w 0xd5a0cec02b0339 0xb41aa4357805a 0x70601e81c086ab 0x5ea0e1c03d0385) (w 0xec079417b8122 0x6fe01e81be81e7 0x3ba078c03b01e1 0xec07640ef8076)) (q (w 0x20fe01f883e81db 0x12a0f7c20503dd 0x2440bf404b8072 0x12601c804882ff) (w 0x9620bec09102f9 0xa406442058126 0x96604a84108193 0xd4a026c0390099))) (q (q (w 0xfc1bd4353805a 0xde601f837886f7 0xf6a1bec03f06f9 0x136433f402d805a) (w 0x104622b89b487b7 0x2e233fc0951411 0x23420540b98042 0x2ee01080ba8817)) (q (w 0x112021c01f0085 0x941a74045803e 0xd9e01b8366869f 0x37a06cc03301b1) (w 0x8c0cb40df8066 0x94e0458252832f 0x28ca06dc03301b5 0x11641a849b5857e)))))) (q (q (q (q (q (w 0x282601f8a1286a3 0x27d240bc033102d 0x16ac00349f58932 0x16b62d680068b57) (w 0x162003c5af000d 0x171c02c45af8b92 0x1662e680588b8f 0x292037c5d500dd)) (q (w 0x183c13240a58bb6 0x1726354855c84cb 0x15722e6c6a70ab9 0x1ab42ae45d58d56) (w 0x176e33d86628abb 0x17ca307c67b0cd9 0x1b4c33345f38c56 0x187e363861e8c57))) (q (q (w 0x292331c6c70cd1 0x1adc2e640a58d6e 0x18fe360863e8b9b 0x177a2e0c6af0b81) (w 0x1abc2f345df8d5e 0x17ee35785fa8bcf 0x190a2d5c6af0b55 0x1a6c32646438d36)) (q (w 0x16b634d85ac8c9b 0x1ba2d7c69b0b5d 0x1884003406f8d36 0x1663108058800f) (w 0x6a01dc03b0035 0x1b8400d407b80f6 0xbe017801a8c43 0x6a01cc0390035)))) (q (q (q (w 0xfc00d403d807a 0x1de03b801a807f 0x6a03cc0790035 0x1c7c00d46678e3a) (w 0x19b639e801a8cd3 0x6a33dc72f0035 0x1d0400d469b8e4e 0x1aa6391801a8d4f)) (q (w 0x6a355c7330035 0x1d3400d46ad8e8a 0x1ade3a4801a8d5f 0x6a360c72b0035) (w 0x1cec00d46c78e6e 0x3e00780828037 0x20a008c0110105 0xc402140138026))) (q (q (w 0x11601880448087 0x112021c0870085 0x9c0254045810e 0x12601380488097) (w 0x1882026c0270099 0x1b8c017401d803a 0x9e0138038805f 0x19a201cc6e70ccd)) (q (w 0x1c2433640838dd2 0x199e37c867a8c43 0x1a9a334c6f10d35 0x1bb4354466d8e1a) (w 0x1a6e37e86aa8cf7 0x1aba353c7110d59 0x1c5435b46a98e32 0x1ab637a86c08d57))))) (q (q (q (q (w 0x6a357c7010d8d 0x654426401b8e0a 0x1b061de84f08d6f 0x86e278821b09f1) (w 0x1164363c4d70af5 0x9b4111819c8da7 0x1b8e06086e184de 0x1b9e01f803d099d)) (q (w 0x13ca371c0150dc5 0x1c424446e9842a 0x34c3d746ed80ea 0xa5c3bf46f18f12) (w 0xa643be46f58546 0x13237ac6f50f26 0x59c077404d811e 0x150c2a384f08df3))) (q (q (w 0x1ec03b848c8dfb 0x122c03f84868e03 0xac014826e890f 0x1c1603e848c8917) (w 0x1e9a384c49b0955 0x251c4a6470d91fe 0x1c6638487fc8e23 0x1c6438ec4fd0ff9)) (q (w 0x1c36314870c8e33 0xdf238fc4a112b5 0x134c263472387fa 0x13e410d81fe8e4f) (w 0x13c2395c08107f2 0x28ec279472f9476 0x6e4267473383fa 0x914124818e8e6f)))) (q (q (q (w 0x1cf627e87b28e77 0xa86150829f0ef9 0xa843c982a90efd 0x1d060fe8a208543) (w 0x1d1617682db064d 0x1d2624184850025 0x19023a6c25b04fd 0x1f6a4a6c3af0b56)) (q (w 0xd34214495b8932 0xd9c00386309427 0x45a003c03707d6 0x28860a7809f0262) (w 0x18ac34881eb09d5 0x3c008862083d7 0x1252310c76b0026 0x15d2348c08d0112))) (q (q (w 0xbb43db476b89ae 0x28fe08a88229467 0x15da520c0cb051d 0x16b42f04a4389a2) (w 0xc0417f85d0948b 0x204c27f85c485ff 0xffc1bc4301895a 0x1284288885a89ff)) (q (w 0x291e17e828090b7 0x1ac2524c3250db9 0x19e42474a4b931a 0x292e5258564949b) (w 0x1c7a484c9090851 0x39c1474a4f834e 0x1026204848e94a3 0x10142474a538b86))))))) (q (q (q (q (q (q (w 0x1db439f85d094ab 0x2966227857494af 0x21d62b188751239 0x24762e985e701bd) (w 0x296e17882a51161 0x10a252ec3e5075d 0x125a52fc34b0caa 0x148c2634a618792)) (q (w 0x126c28c830094c7 0x4c007803c8603 0x29960ba84908a33 0x13ca533c0d30ef9) (w 0x12942e64a6983e6 0x1dae22f876a894b 0x7c2535c49b0fcd 0x12ca08cc1190c12))) (q (q (w 0xe0424a41f18696 0x1d4420887688c13 0x235c24744118eb2 0x8c411a81c894db) (w 0x29c624d87fa94df 0x29ce043808b03a1 0x29d60dd83770a31 0x7fa53bc81d0879)) (q (w 0x127c4254a79831a 0x29ee269881a9097 0x3fa53ec34b0709 0x22f447e4a7f816e) (w 0x2a061f7843a917b 0x170a541c5f50b85 0x5442484a858a0e 0x27e04f843c950f)))) (q (q (q (w 0x8400f805501f5 0x113c22e878680ab 0x2a2e28887f69513 0x1aaa546c0990879) (w 0x443344a8f8022 0x55c0a880fc9523 0x15ce16d85729527 0x229254ac3cf04b1)) (q (w 0x141c2c04a979132 0xbc42b94a9985ba 0x291e12d8a469537 0xb1a54ec5070d6d) (w 0x81e16e8581040e 0xe0a16ec1e709e5 0x6dc146438387de 0x2a861d284f0953f))) (q (q (w 0x19c2551c11108d5 0x115c4d94aa58c56 0x117c36349b381ce 0x2a9e26b881a8d8f) (w 0x146c1af868b11f9 0xd6e1ad843a8d17 0x204a2e0c5c10b8d 0x2aa62e28171049e)) (q (w 0xcb2555c1a70e99 0x15fa556c2a302ee 0x285452949b7936e 0xb7c2c14a538cea) (w 0x2abe1518a9a85bf 0x193a558c4d10af5 0xcc21f4ab380b2 0xfdc1bc4ab5806e))))) (q (q (q (q (w 0x10453e4ab7867e 0x220e44185d49573 0x2aee361862b08d1 0xea55ec5230991) (w 0x3b255fc0110026 0x17f40cb40ed82be 0xac414645fd8b96 0x2b0e0cf89d69583)) (q (w 0x3ba562c30905a1 0x214c14680a7060e 0x86416b4ac78562 0xce41be4ac985a6) (w 0xd8c1b288149597 0x2b3e26e83a2959b 0x73c07e831f0509 0x199445185f30c32))) (q (q (w 0xd84020893d0cc2 0x12f22f9c1a701a6 0x219621f866590ca 0x1436030805f0a19) (w 0x161a49ec0c504d9 0x1b0a568c50705c2 0xd1c4114ad38d46 0x138c2bd4ad5869a)) (q (w 0x1b3433c897895af 0x2b6e29a859895b3 0x434084815902f5 0x127424f85a295bb) (w 0x424072817a95bf 0x129c21440e5821a 0x15fc253c8790d4a 0xbdc13f4ae19132)))) (q (q (q (w 0x2b960fd84f295c7 0x1602573c87d0b01 0x4e42154ae985b6 0xca409a842a95d7) (w 0xf242144aeb95d6 0x2bbe35186b095db 0x10f2578c4810b35 0x25f41694af381ae)) (q (w 0x2bde43e858295eb 0xcd41d64af985b2 0x2bf627e89c695f7 0x159257fc10f05a5) (w 0x145c2e74a17942e 0x2c0e0df84ce9603 0x16aa44dc89b0ad1 0x5640794b05868e))) (q (q (w 0x7ec18582d682b3 0x2c261258316960f 0x1332021c5c10085 0x1b5c47f41b38366) (w 0x2c2e44b86248b83 0x19ea245c2950915 0x158c38a82bd12f2 0x1b2436688c30cf2)) (q (w 0xa4015826f0916 0x25f4004800d0016 0x26014802b04e2 0x102a005cb0b0651) (w 0x97c352400d86c2 0x8cc11783268053 0x8be44c86248057 0x1672245c2470381)))))) (q (q (q (q (q (w 0x150c2cd47158612 0x5442c74b0d8b3a 0x14e423f859c82a3 0xee429384f0961f) (w 0x2c4e17d85d09623 0x25f258ac35d0709 0x32c4304b179132 0x2c66202839c90c3)) (q (w 0x2c6e202824d0aa5 0x10f258ec5110b19 0x3345664b1f8cbe 0x2c8e07582929643) (w 0x160a592c89915e9 0x2bbc2b04b2785c6 0x2c560208b1495df 0x72255cc3611571))) (q (q (w 0x10f20e4c251032a 0x13544544b2981a2 0x2cae29b8ae49153 0x208a07cc0d301f1) (w 0x2cbe0ca8b2d8326 0x29be0d28a6f0975 0x1ade42686b71659 0x9b413882bb0339)) (q (w 0x2cc629a84ce965b 0x4aa599c21703fd 0xf441de4b35827a 0x2cde22d810487a3) (w 0x1a8a46ac8d50875 0x244124b398932 0x1960048064904b 0x28ea506c0091419)))) (q (q (q (w 0x243734a3b8012 0xfe004803e8dcf 0x1ea01ec0090079 0x2401d407b8012) (w 0x1de00480768077 0x1c02397c0090e5d 0x2403c47018012 0x1d06004874080f3)) (q (w 0x1462399c0090e65 0x2453a45198012 0x260048abe94eb 0x283255fc3330875) (w 0x1ef259dc26f0156 0x1e2a59ec7e51556 0x9fc14081a701a6 0x5940774b3f967a))) (q (q (w 0x19ea5a0c28d0522 0x1d440088013001e 0x2be05786f89687 0x17e233dc4170cf5) (w 0x16aa321c3af0c86 0xfa37cc02904ba 0x13245a2c36b0376 0x2d1e269852314c6)) (q (w 0x2d162648b45098d 0x12ce01280230965 0x4400780130d59 0x4dc2e84b498eb2) (w 0x10242478491080e 0xd262828348826f 0x212c08b82610d49 0x174c40985f90b56))))) (q (q (q (q (w 0x26c099823700de 0x11ac2c783ed02aa 0x192037c66308d2 0x1221efc3df028e) (w 0xd9a425c2bb057a 0x2d2e2c5843b07de 0x1925a6c22700c9 0x9ac5a7c2e505ce)) (q (w 0x9ac0a18b4c96a3 0x7f427b4b4d84de 0x2d5600b80c896a7 0x2d5e148848b051d) (w 0x137c5acc2b50aed 0x2d7616d87a696b7 0x414157841901e5 0x2440478071021a))) (q (q (w 0xbac50e875896bf 0x25bc041858f11fe 0x10e43b78419082e 0xbec17c8b2092df) (w 0x163c21e81810876 0x1b9420c84170106 0x1d444b7871b010a 0x2b324b7c43916be)) (q (w 0x6042c789a5046e 0x10f404180d1019a 0x1b9420c84170876 0x2164439871b010a) (w 0xd52066c5610d62 0x10ec4e480d1867a 0x2164066833d80ba 0x2cda066c5610d62)))) (q (q (q (w 0x27243b080cb086a 0x23c21d88e9087a 0x3343a8833d0122 0x3362b086b110b2) (w 0x23c14a89311361 0xce41aa88d50122 0x1741d083a306b2 0x3343b78095011e)) (q (w 0x10d620c8082867b 0x42a498c4d30edd 0x26c60478091055e 0xcf606689310679) (w 0x3ca498c4fb0aa5 0x3ce086810b014e 0x3fa132c5ad04c9 0x1040e780b3063e))) (q (q (w 0xabc3aa875112de 0xa3c0cf81b5052a 0x1aec46580cb0526 0x25ac3b2858f05d6) (w 0x21e435c88a310b2 0xcf4359876114ee 0x1dbc2b086b110e6 0x21cc47f8759019a)) (q (w 0x1972066c5610d62 0x14943b9431f91a2 0x13ec27e86c4867b 0x2622362c0950126) (w 0x6444a2496f9192 0x26260bb88ec928b 0x102a4e4c6490815 0x14142bf4ab39566))))))))) (q (q (q (q (q (q (q (q (w 0x2cde27e84ac9643 0x12ba5afc41306f9 0xc9a5b0c5611072 0x5bc248420d841a) (w 0x9bc0538a0c82df 0xbe417d8b0096c7 0x2c062c7858b0b86 0xa6c4c082a713c5)) (q (w 0x278e17083269303 0x2d9620f80c904e1 0x2d9e17c851d0b19 0x22b642c88731159) (w 0x2ae41b086df0c65 0x297e52f86c88c67 0x254049852b1345 0x2ae627d84f09347))) (q (q (w 0x2da6234857f074a 0x10f25b5c5b30cb9 0x2dbe2c78b6d82ae 0x105c1de88490105) (w 0x1d402e84150832 0x2dce22c88b896e3 0x5dc45586710929 0x25c432f85c096eb)) (q (w 0x2206440875896ef 0x137c43b8457132d 0x21dc5318914932f 0x197c26f843b06b2) (w 0x6640e189970ed2 0x19e415d81e503c6 0x23c03986d70db6 0xbdc2c684df0126)))) (q (q (q (w 0x221c44041c38eb2 0x1d640e187770536 0x24c2d085568387 0x26742b141e5812a) (w 0x221e4cf87589103 0x13ec2f1c5e311fd 0x1ddc26f8553122b 0x24c0e1850f110e)) (q (w 0x1a220e1c759012a 0x1dbc36b8499034e 0x221e28785230b1a 0x1d622dec5bd0d85) (w 0x178c3ac4915922a 0x13444b7876e932f 0x1d4406785d292df 0x32c1ae810b0b56))) (q (q (w 0xa1425e825d04be 0x1b9430a898f15c6 0x1c6c048808f010a 0x146c28e85c105ee) (w 0x1d8424c81a712de 0x13442b784dd0ede 0x154c2aa85a10ada 0x265c27e8773110e)) (q (w 0x162404a8093122a 0x70c3aa829705ee 0x2c7c36b40cf8eb2 0x69c46484ba8387) (w 0x158a2b7c2f70932 0x6240ce45c1854a 0x25244a284ac910f 0x276a48ac4fd0936))))) (q (q (q (q (w 0x17043bb857f09a2 0x1b5c36a88c31132 0x19643bb49458b1a 0x33c4a2875507b6) (w 0x5dc476858c928b 0x33c13a84390822 0x214a4b7c6590eee 0x1da4067843d0196)) (q (w 0x197c4c784bb033e 0x1ddc4b785910dae 0x25143b784990cb2 0x19664bc84108b23) (w 0x19e432c89bd0879 0x162c36b86db0cbe 0x164406782eb04ea 0x5d43044591934e))) (q (q (w 0x12b428083010876 0x71c24d851716c2 0x1c6c04286e50ee6 0x216435988d10b22) (w 0x158435d86790d62 0x1d745b882fb019a 0x1ac443986290b1e 0x11842c8850f0ac2)) (q (w 0x16240f284d30ec2 0x33421c85910a1e 0x143c53d43018eee 0x21448e45018b22) (w 0xbec2c745178e36 0x145c17c89188c13 0x3f404c860912a6 0x13543aa804101fe)))) (q (q (q (w 0x16240bb82a703ca 0x232c358887304ea 0x1af419286bb0cf2 0x33c2c8850f0ac2) (w 0xc043b485010ec2 0xabc08145178eee 0x33c048808f0166 0x1584359887913be)) (q (w 0x2466157828e8123 0x1144048c0910ec9 0x1d8428b875101ce 0x1da43bb80cf0a02) (w 0x156c25345178602 0x234442781f1094f 0x7c453d876083e3 0xe0e203838283e3))) (q (q (w 0x170c108866f10fd 0xe0c2d885cf0d3e 0x14043b0834b0812 0x2143728a6503e2) (w 0x1acc46884b50e36 0x1aec33c86b91226 0xbec2c8850f0ac2 0x7c4209876483e3)) (q (w 0x7c618087690eee 0x163a105c20b04a5 0x1584358887303e2 0x39c4d841f18eee) (w 0x8c419681770ea2 0x145c4c081f105f2 0x1af419283010ed2 0x1ddc2c880cf0ac2)))))) (q (q (q (q (q (w 0x1144048876083e3 0x33c073877708aa 0x24606780e71362 0x2702180c6090b9d) (w 0x162404a809309f6 0x29921c1c5910a1e 0x1584228c6bb0cf2 0x170a28bc7770a03)) (q (w 0x21437285170602 0x164428e851b0e36 0x213410486b110e6 0x5dc35988d10706) (w 0xc940488751054e 0x7c43b785610d7a 0xe0c2558a610eee 0x1264048875102ee))) (q (q (w 0x1aec33c86b311a2 0x1ddc0f8876f0ac2 0x1d941a6890e8123 0x10ec1b0876108b6) (w 0x216424881770ea2 0x158435d86790d62 0x1d5415281c88413 0x12dc1b0876109c2)) (q (w 0x5c42e785c30876 0x1c6c04286e502ea 0x193c006843a8603 0x182438d80850b62) (w 0x824180849510e6 0x228c3588859019a 0x162428781e50d72 0x19e42c8851b0a3a)))) (q (q (q (w 0x7c43b785610d76 0x3604887690eee 0x13745678acb0741 0x1d944c3876108be) (w 0x23c03a84b5135e 0x2160068439012a 0x2ac2048cb6b0875 0xd6404840cd88ba)) (q (w 0x13442a984c709f6 0x1dbc04a809303cb 0x1644006850f010a 0xd6432d843a810b) (w 0x2d5a0f8c4d7098e 0x260c00b801901de 0x143c0f8807109ba 0x10e40678591001a))) (q (q (w 0x1c6042875102ee 0x154c27d89b70921 0x143c04a809309c6 0x7c4158807083e3) (w 0x5dc0678591001a 0x2d12038c0850ea2 0x1c41a884d70832 0x342c8850f019e)) (q (w 0x105c1bc40718872 0x7c603a84d1098e 0x188c54d8b710eb9 0x14441b087730dbe) (w 0x1d5415181f10ede 0x1d4421c85910a1e 0x340388761010a 0x67c06e84ac83e3))))) (q (q (q (q (w 0x154c0f1819109f6 0x12641b084df12ba 0x23c1ed82b50ede 0x143c06780950126) (w 0x1c43b0800d0b22 0x18cc0f2876e81bb 0x3743aa81f10eca 0x2143a880710ec2)) (q (w 0x3428780950126 0x19dc32c40718b22 0x9d400680711226 0x13442634085819e) (w 0xd2c042838506b2 0x143c55387610082 0x1c420887690b22 0x2160678275001a))) (q (q (w 0x13ec20d841d0d81 0x143c03a805d10ae 0x1dcc24c80710ed2 0x1644042876f0a22) (w 0xe8419c8354810b 0x1d8422984dd159e 0x23c02e8765010a 0x1c43b4800d012a)) (q (w 0x1c43b487550826 0x13ec0c8896480e3 0x126426f855312ba 0x3403883db0ede) (w 0x24c06785910a1e 0x27142c6400d812a 0x16341198a2280e3 0x34c49c40858a3a)))) (q (q (q (w 0x3762958926819f 0x1dea0f2c43b0ed1 0x2b020f8c00d01ba 0x104c0f2420985d6) (w 0x8ce2cf89a283cb 0x24443ae8b710ee5 0x14ac4b58765114a 0x15ac359889910f2)) (q (w 0x1dec1198777054e 0x8cc3bd4301801a 0x10f43b44339801a 0x273435888590826) (w 0xce43bb8759019e 0x6ec20b8434819f 0xc043b080cf03e2 0x11941aa83a2819f))) (q (q (w 0x174263881b06d6 0x3d42958095011e 0xc043b0800d0ef6 0x7c21a8c339019e) (w 0x17406843838982 0x107c20e808280bb 0x62450640838376 0xb040df80d1802a)) (q (w 0xe6c23280730106 0x17404a808f099e 0x17426181f080bb 0xce41a884db0706) (w 0x3d41808761019e 0x1ce4bf877680bb 0x24c2ab85250b71 0x20e006877b012a))))))) (q (q (q (q (q (q (w 0x1b1404184dd125d 0x343bd80730b3e 0x1d9402e876f0932 0xd145af839a8107) (w 0x794494865c819f 0x1dbc209876906c2 0x7963b9808300ba 0x1d8420b80cf0955)) (q (w 0x254047807503ca 0x20c02e876f0932 0x1d60e3877309fa 0x1054376890300e5) (w 0x20c03a80738826 0x12b203ac00d0ef6 0x23e006877b0d8a 0x258427e80730ee5))) (q (q (w 0x1d4047859f0eee 0x1264006877b0106 0x1dda02ec05d0ede 0x343bd85610b3e) (w 0x1ce02e882f0d72 0x1d600686c50ef5 0x1cc03a88b700b9 0x1ce43c842880bb)) (q (w 0x20e3bb80751119 0x154a047c88d0eed 0x24c27d84fd067a 0x23c006877b012a) (w 0x2560fe84f28127 0x64421880b304e5 0x24f43b2884f0696 0x1d8424c858305b2)))) (q (q (q (w 0x135427082b90ede 0x234402e87510126 0x16ea067c89910f2 0x1743a880b3018a) (w 0x67413841c790f2 0x229416c875d03fa 0x151c279805b0b06 0x1acc0e388990a86)) (q (w 0x1dcc04987770ad6 0x33c041808f09fa 0x16e3bb856b0d66 0xa943aa80cf1241) (w 0x67202dc77700b6 0x167c3bd40838316 0x1d603a805b001a 0x1d8450382330edd))) (q (q (w 0x26bc2bc876508be 0x1dec02d805d0ea2 0x16c2cf8075001a 0x9ba006c00d0ef6) (w 0x176062805b8572 0x28345b1801516ad 0x39c157829080eb 0x24e184828c811f)) (q (w 0x24fa067c3430779 0x21840e641c782e2 0x7962f7860101fa 0x237a0f8c0110a31) (w 0x443734233801a 0xc06006800f0026 0x4c3364107820e 0xce60068011001e))))) (q (q (q (q (w 0x2cca076c0ad01d9 0x90453c433d8316 0xe0e200872a86a3 0x295a003c337000d) (w 0xdc56643858e16 0x104614b85f287b7 0x1be221ac023165d 0x139c38844b78ab6)) (q (w 0x145e2098b648983 0x2d2401e803b0525 0x12143a48011001e 0x14943f34519801a) (w 0x340f8455b89fa 0x78a124c24903e3 0x59441f4591808e 0x16ee11e81e28b73))) (q (q (w 0xe7c1d083d706a9 0x17ce1ed843a873f 0x188e24185390b2d 0xad416b818d0381) (w 0x19660d8828c8c67 0x22337c4990955 0x15ca004c00d001e 0x11ea33bc29905da)) (q (w 0x594189447b80be 0x1b16569857e8d83 0xd844fa46e584b6 0xeec1bc46ed8696) (w 0x8dc1f685d68df3 0x18ac2c7858b08d2 0x14442b745d790e6 0x1c6e15586288e23)))) (q (q (q (w 0x270c488472b95d2 0x1d460d781e08e93 0x2ba23aac49b120d 0x812155c9d30556) (w 0x27542634759842a 0x1d861f88a948ebb 0x4e41b285071565 0x15fc2c1848f069a)) (q (w 0x19e4214842b0876 0x1b6c32a865f1132 0x1d964c386d70daa 0x1aca3b4c5310b2d) (w 0x22ec574476f952e 0x1dde023839c8ee7 0xb523bdca450171 0x14fc2ce481b8242))) (q (q (w 0x218600b80ee909b 0x80245dc0e90525 0xef246fc019076e 0x7fa483c3f7067e) (w 0x4c333491d8486 0x24860068011001e 0x13dc278824503fd 0xd7c2038386924f)) (q (w 0x24be0b48a3c880f 0xa4426585b90991 0x4c54845b9801a 0x29945594939801a) (w 0x51c174493f891e 0x345a749458446 0x25763b7856292a7 0x92414949658536)))))) (q (q (q (q (q (w 0x13f4503496f8b32 0x11fc240898a9303 0x4c5474983801a 0x126c59b498b801a) (w 0x26760a0893c932f 0x106413781990075 0xdbc11949a3882e 0x269e29580dd098e)) (q (w 0x4c008803f0999 0x26be00681f1001e 0x134c296836f0999 0x209600688249363) (w 0x20fa032c00d00c9 0x34025483f801a 0x12600680488097 0x4a4dbc00d1475))) (q (q (w 0x340074013801a 0x460068010801f 0x1d02397c00d0e5d 0x343994741801a) (w 0x26f60068a748e67 0x2d324e1c00d16a1 0x3442549cd801a 0x3600683de9097)) (q (w 0xa5c12e81a115c5 0x836109820c8343 0x6b41efc2a50f35 0x3144d183de93b7) (w 0x6c4ed82911682 0xa542098419082e 0xf7c14d87ac87bf 0x276e2b183df8826)))) (q (q (q (w 0x126c4a484fd1081 0x9ac4d582709083 0x7f448887e69357 0x104c20c84170036) (w 0x27d64ed86b31132 0x28ee27984fb0afd 0x28d251ec9110fce 0x156c0088581061a)) (q (w 0x6c51e85310a66 0x22642098419082e 0x156e4fa89db0d66 0x160c16c896705a1) (w 0x1ac443986b31132 0x156c3f589f513b6 0x6ec18b455b8826 0x276e29f859892cf))) (q (q (w 0x1ef24fac1f90021 0x104c1ef855b12ba 0x132427f84ca87bf 0x156e0cc826a89ff) (w 0x28d628885b50e3d 0x24261a58909091d 0x28f622c84dd141d 0x2916153829b0efd)) (q (w 0x138c22c82b50af5 0x21cc33c89ca94af 0x1b2436186cd1186 0xc6419088f09397) (w 0x29864d6858e91e3 0x1ac435d88730cf2 0x272c2c188f10aca 0x272e061826c91e3))))) (q (q (q (q (w 0x27f42cc85310011 0x134230810894eb 0x14f429f800894f3 0x13240de8106951f) (w 0x15ac46680fa9523 0x67207dc2a90082 0x283406488cd80be 0x2b2e4a487d0954f)) (q (w 0x15ca566c2ad0cb1 0x37a567c2db1616 0x4400d40998132 0xfa06fc013001e) (w 0x2b8e1ba8377001e 0x249a585c2ad143d 0x8841024b1f8776 0x1aa2110c5570a9e))) (q (q (w 0x29fa597c41f083a 0x4c354417382e6 0x8f42aa4a7f801e 0x2cde1ba84ce9667) (w 0xea591c3111645 0xa4c45d8a8f166e 0x3ac54748bb9646 0xc3c1888012951f)) (q (w 0x2cde2fa81169647 0xa4c45d844b0e6d 0x91c0df444b837a 0x4460888a3e9177) (w 0x10e0ba81770085 0x28fe24184851691 0x1d425a2c2630d45 0x4453f47518332)))) (q (q (q (w 0x69428a84ba94ff 0x1a163428a22969b 0x2d3e0b2815f05ad 0x26dc40dc9531035) (w 0x1cba5a8c4f30a12 0x100a5afc065076a 0xd541a983d70716 0x10a43f04b65882a)) (q (w 0x2dc615d826a96d7 0xc5a2adc2bb0ab5 0x9ac13880c9055e 0x27025bcc08100fe) (w 0x13043fd49c1840a 0x2dee34088c30ac2 0x2d925becb610ffd 0x2de25bfc47f0a62))) (q (q (w 0x23d45be4b79802a 0xb342878b790322 0x251c175847916ca 0x1841a984d316a6) (w 0x20145bf834506aa 0x2044e048f58032 0x13845bf88f50802 0x20141a9806307ae)) (q (w 0x1f8247ac01906aa 0xd4a5b2c7ff121e 0x6447a8b7989ba 0x2a2e54587fa91eb) (w 0x15845bec8390e31 0x23ec2604b7f8ffe 0x23ee3fd87f7163a 0x23d25c0c94f0ff5)))))))) (q (q (q (q (q (q (q (w 0x11fc23c48f5882a 0x18409583151707 0x6400a8355100a 0xc5647a808100fe) (w 0x23d63ee8a350fb5 0x28d63ee84a10fb5 0xc525c2c4a10975 0x4ec0954315882a)) (q (w 0xc441878010970f 0x5a40b084789713 0x2e3600c83529717 0x8f412585930aa9) (w 0x5409584790022 0x163c2b187fe971f 0x19f441788730d72 0x1e942e087fe9723))) (q (q (w 0x20bc43986b90b1e 0x12be4a384af0cfa 0x2d845c9c8fb0ffd 0x106c2464b95928e) (w 0x540958479171e 0xd544028b8b00c2 0xc545c683950032 0x92c12184f2971b)) (q (w 0x2e5e2e087a4971f 0x1cdc0c884dd1729 0x8cc125830b031e 0x11e409382cf0022) (w 0x2e5a5cacb5305d6 0x6440c74b7d96fa 0x13841758b53095e 0x29165228562895f)))) (q (q (q (w 0xc2c0fb8233095d 0x134c26e81690022 0x20141a9838b172a 0x2e3418a8019068a) (w 0xc2c1868010862b 0x12be0fb818e8717 0x265a18ac4150629 0x29245574b8d8d02)) (q (w 0x2e5622483789493 0x2e66030806305d1 0xd5e1ca83d706ad 0x1f543fc871d140d) (w 0x108c03c43958fc2 0x1b2c57443d78842 0x2e1e0548b869737 0x1ea404c8090981))) (q (q (w 0x2e025cec4210846 0x163c36b88c30ac6 0x1bd25c0cb910e32 0x20e426040f381e6) (w 0x1aac35384d30ac2 0xd14211842106a6 0x137421083529073 0x2c0a41cc3151072)) (q (w 0xae41364b0389b2 0x292652486289723 0xc4a41cc4151071 0x243c3554b9f8102) (w 0x10842118ba18d5e 0x15602a86ea9747 0x2cf63d68b3d0f35 0x1aae355891f0d51))))) (q (q (q (q (w 0x249a5d2c24b09e1 0x2014009835500c6 0x20145c58ba5173a 0x2e9e18a8839082a) (w 0x13da5d4c42300ed 0x1e25d5c479059e 0x1aaa405c24b1016 0x1004009835309ba)) (q (w 0x2eac40584f10b2a 0xbac4028b8b0846 0x10545d38839062a 0x1aae4a98270862b) (w 0x20c2405c4210059 0x202c18a483184b6 0x13f44478708862b 0x4c008800f0d4e))) (q (q (w 0xc5241cc9831017 0x87c1384315882a 0x92c599421d843a 0x1fdc55587b4911f) (w 0x230c2b187c50f46 0xabc1374aab8c2a 0x2e2e48787ba9667 0x1e025d3c24b0b2d)) (q (w 0x9c25d5c7bd01a6 0x3225d6c145028e 0x2ebe138826b055e 0x1a825d8c90f0d5d) (w 0x293a350c47f0a72 0x66c11448b5916a 0xc2c23f80128337 0x160c4888a0a8453)))) (q (q (q (w 0x2e6c2b087c4949f 0x13f4260882f0d72 0x1fec505889c905f 0x540ce482f905e) (w 0x11fc24088389737 0x2be15780ae9073 0x2a7e54f81b70526 0x2a7c417829501e5)) (q (w 0x138441c83d702f6 0x1841cb839909a6 0x2c341aa83530902 0xc541a284150836) (w 0xe5e17887c281e7 0x20be3e282f11725 0x1c263d9873d0e11 0x244241cc94f0f85))) (q (q (w 0x1c663fe8719101e 0x43437181590211 0x1c2417e883882b3 0x1b8e260839685fb) (w 0x1c24260829f0f41 0x1acc46886e28e13 0x20bc14a8b810ac6 0x1acc46882fc8dc7)) (q (w 0x1ffa17ecb810ac6 0x20c43db482f96fa 0x20c64a387c70e3a 0x1c3436b86810e11) (w 0x130217ec83105fa 0x1e8c3da87f7116a 0xbf641882fd0ff6 0x1fc03e85411381)))))) (q (q (q (q (q (w 0x4ae23c812b0a83 0x194c3fd84fd0b49 0x67c14588f50166 0x1c04371828f051a) (w 0x4ac17e8b7f128e 0xa32095c06300c2 0x4aa057c293015e 0xd5c40284d309c2)) (q (w 0x108c016835506a6 0xd1407984150836 0x2e1c138402d862a 0x4ae534807681e7) (w 0x13c217ec3151619 0x4ac03245a58a46 0x13ca08ec11d024a 0x2aac36b412593ea))) (q (q (w 0x1eea095c9d305e2 0xa5409587c50ca6 0x9c45d7826b0166 0x143c5b280611732) (w 0x13dc49385250316 0x18c26984e109e2 0x108c1aa8353100a 0xb60168345082a)) (q (w 0x1f72095c2f70f4d 0xb0437046538852 0x1c26053803a8dc7 0x1eaa418c25b0f69) (w 0x23a43e4483985da 0xa4a45ac7db0fae 0x445d841b7836e 0x23a43d848f59316)))) (q (q (q (w 0xbb459e49278f52 0xbf24e9c7bd0f5a 0x25c43c542fd8902 0x27d40c74a9f8fca) (w 0x2cf617887c09557 0xea519ca330f8d 0x144459e40ad815a 0x1ee21cbc58f072e)) (q (w 0x2abc3c64b6585e2 0x1ef25bec7c30f42 0x2e063dc87c111d2 0x28125c3c0e30011) (w 0x1dbc2b04a05834e 0x1c6e38d88a49727 0x2ebe3cc8a050f55 0x9c413582bd0191))) (q (q (w 0xb65bc802c9763 0xa325bcc6d70e19 0x2043824bb3837a 0xb620a802c8e0b) (w 0x23d25dac52516bd 0x2c3423f84751076 0x12bc00844759746 0x23ec17b87b4895f)) (q (w 0x1f7438887aa9077 0x1eb247dc7db0f32 0x1f943cd87e70e22 0x2e8e04285d08e23) (w 0xa3441d890f11f5 0x1fec2e087a09077 0x99c41d882e976f 0x674443818b05a2))))) (q (q (q (q (w 0x108c17e8474905f 0xbf618a802d068a 0x27042878b7b1341 0x11d65a98b7f0102) (w 0x12bc39d823b0aa9 0x16841a284750022 0x18c4178b530a82 0x108c1aa8ba116a6)) (q (w 0x258c2604475868a 0x138417e8474895f 0xd5c1a98315100a 0x13741a984d3005a) (w 0x1aaa016c41506a6 0xb5a17ec953145a 0x5dc3c5431583fa 0xd5e17b87b086a7))) (q (q (w 0x1eca23ac12705ad 0x167c4fe44c185ee 0x1cee47f87b28a83 0x20161fa84010aa9) (w 0x1f9a400c29b1001 0x1f4440e87f511d2 0x147c34b8a52903b 0xe5e1cb858a8d2f)) (q (w 0x1cea079cb3501e5 0x2b02417c58b0a22 0x1084016483b8382 0xd4e1a98490805b) (w 0x1e5c3e78a050f51 0x2e4c5c549638f72 0x1eb40d38b849343 0x28b63cd87e50fce)))) (q (q (q (w 0x1fd259ac2f11465 0x90c1004b7b9222 0x11ea5bfc2d305aa 0x14a4572447b80c6) (w 0x262e007898a95cb 0x2e1618383050021 0x12e25c5c47f0ed1 0x38401d4ba18946)) (q (w 0xa94153877c81c3 0x234444c89149773 0xd3428284aa9777 0x2c4e5938b12977b) (w 0x125210bc2170105 0x2efe409840b02a2 0x2f0602c85c50c9e 0x19e454e8a151642))) (q (q (w 0x1aec46188d11132 0x1d0c3b8837f0d66 0x162c28e88fd0e1e 0x2edc35888730fea) (w 0x2ede272892d0f42 0x12f2128c25113c5 0x2c824f1c037006a 0x7d40324bc39132)) (q (w 0x69428e8a22978b 0x288e254890e834b 0x2f1e44c8bc31625 0x1ac443988fd0b1e) (w 0x278c35988d102a6 0x1ae441b81a50932 0xb440908bc49793 0x2f2e4a98bc585a6))))))) (q (q (q (q (q (q (w 0x1acc4688a9d1791 0x155411c84f49793 0x2f242e049c19382 0x170435d86790d22) (w 0x191e323840a9793 0x2f0216fc2df05fd 0x15fc04288fd0a0e 0x2f0c41b88730cf2)) (q (w 0x1aec4618a151132 0x158435986b90d62 0x2f2437787250ea6 0xf8217fc4e506fe) (w 0x24e21f0c3b5081e 0xbac5e546ef801e 0x1ac43e088730b1e 0x2f0249cc5c114b6))) (q (q (w 0x163c5368507046e 0x21cc33c857f0b16 0x1aec4618a151132 0xf042b086b30d62) (w 0x1cfc3b6837f1272 0x139417f879f0e16 0x22c19642ff976e 0x203c56849398112)) (q (w 0x22dc5de480f953a 0x5c424948b78a0a 0x262a52dc8130816 0x15bc3da8307060a) (w 0x193c52d83e30a36 0x69459380590b8a 0x1b6c4c788990cf2 0xbac2c786d70daa)))) (q (q (q (w 0x2ede3ba87470e26 0x2c924e0c5a11381 0x162c4c586d5024e 0x270428785270a52) (w 0x2f2c03183b5081e 0x12641bf88b7176e 0x1f124e0c7a3101e 0x27063ef89c10e36)) (q (w 0x1392592c40b091d 0x270617f87f71382 0x2ede28d83650971 0x2c4a4e0c4151381) (w 0x106c3f44bc185f2 0x1fec28887489793 0xbfc4e08bcd8fee 0x2f3e4bc878e9383))) (q (q (w 0xf9c52dc64914b5 0x29945e8c48f0b8a 0x69447e8bbe97a7 0x263c43986790c92) (w 0x1b2436186cd0b8a 0x1f7c2bf88b7101e 0x1dd43a3871306fe 0x1e8c09784fb0932)) (q (w 0x26dc20a84e50fee 0xbfc5e682ff1382 0x95c0fa819a85ff 0x206c032419b85ca) (w 0x27060308b5e9037 0x199a5afc3b516a5 0x22943dc4bbf914a 0x2f5e45287c097ab))))) (q (q (q (q (w 0x2c7a092c5290249 0x7741364b1f8032 0x420eec145175a 0x66a092cb11024a) (w 0xd2c368419b8a16 0x2f1e2838bc697b3 0x143c17589c11795 0x1ac4439858b0b1e)) (q (w 0x270617f819b0ac2 0x1ee45edc5f70c51 0x2f764e082ff09c2 0x234424c8bc710fd) (w 0x2a6416f487f8b1e 0x1a4443f87bb05bf 0x54c04289e30b1e 0x2f0c41b88730cf2))) (q (q (w 0x1ac435d88d11132 0x1a2c2b086b30d72 0x54e4e0849917ba 0x1ac44398b3d0b1d) (w 0x54e4e081530ac2 0x162c2c7851d1625 0x21fe3ba87470e26 0x9cc0bb82b90f1d)) (q (w 0x124421882d90166 0x21fc36d86790b06 0x2ef425581910422 0x234443c8899109e) (w 0x1f4c24c868b0696 0x23a45e4443189c2 0x13843e984310cba 0xbfc0a987f70fbe)))) (q (q (q (w 0xd841c34153882a 0x10c604680870ece 0x21fe52982fb0b9d 0x141c4b0820f0b01) (w 0x230c44c887f12c3 0x1c3c3e885610d66 0x144428e87710e86 0x17dc2c5858f11fa)) (q (w 0x258458045f7928e 0x22644398a150692 0x1acc35888c311a2 0x1c2c3e787f50ac2) (w 0x251c2fb876d0e7e 0x2f340a982ff09c2 0x2d9458e415382a6 0xd2612182d285ff))) (q (q (w 0x17de3ff871d1119 0x1db60a989170ffd 0x58409089b70249 0x1aa40fe8a2705aa) (w 0x17da43fc4230842 0x17de0a9887f02a6 0x1b2443fc8a50f8d 0x17dc48bc1530eda)) (q (w 0x2d4c1da89528bef 0x1ff421084230d52 0x16124b0c2d91292 0xb644b089c189f6) (w 0x1db436485f7122e 0x171452d415382a6 0x1db62848b5e8bef 0x13d248bcb450b45)))))) (q (q (q (q (q (w 0x1e024b0c555152a 0x5041364a99914a 0x215449f413f827e 0x506348886d153a) (w 0x9c2436c47b1769 0x5140a384f30106 0x54c23d852510da 0x11941cd414589c2)) (q (w 0x21b40a381dc88f7 0x5160a9814509ca 0xe2c009800f0d5d 0x7d45a841dd861a) (w 0xf8403281530a4a 0xf860a2802d09ca 0x149403283b509e1 0x21b40cd83e090db))) (q (q (w 0x12dc4e743e182a6 0xd1c56888550b8e 0x22644108859069a 0x1acc358801b11ea) (w 0x1ab42b0841b0536 0x19b4017801d0072 0x108c1dc83bb0d5e 0xbac18684f103fa)) (q (w 0x2f2c40d8b0711ce 0x4bc02f82e70242 0x54c29283e100c2 0xf865c986668037) (w 0x2bac2fb8a6f0f29 0x21545de8939114a 0x19b655a889117ae 0x2efa436c691127d)))) (q (q (q (w 0x29a427883bb0846 0x1acc44c8bb50a4a 0x23d600d81530ac2 0x2894391854b08f5) (w 0x11ee0a98b0d0b32 0x1eea2a5c8a50f79 0x7fa49fc7db175e 0x19b20ffc05f07ae)) (q (w 0x161c25484990a0e 0x21e446889a117ae 0x216435c88371146 0xc9435d86790d62) (w 0x1acc44c854b0d7a 0x1ac4410893f0ac6 0x27b4586856305d6 0x52416c841b1666))) (q (q (w 0x4942408179023a 0x1840a280c303fe 0x13cc041801b163e 0x23d402f81530a4a) (w 0x11ea08ec4e506fe 0x124272805f123a 0x2c345c482c0828b 0x540928481141a)) (q (w 0xb4041811d028a 0x6c47a805f163e 0x54c29284f31622 0x7fc0cc805a805b) (w 0x2be4138405b8186 0x21e4215811d8166 0x1e120a2c5610d66 0xbac0a287bb0ae6))))) (q (q (q (q (w 0x12045068b0d052a 0x7fc00a8199024a 0x158435e832500b6 0x6c47a84f3005a) (w 0xb0200dc1530a4a 0x20c4e682710186 0xb9c090881b11ce 0xb6284850b136e)) (q (w 0x166202dc47d0b2d 0x4961dd84f9123a 0x496092842307c1 0x20c27c84730b2d) (w 0x9cc14a89328107 0x165a041c0c30106 0x124232839b0e46 0xd542c082d90106))) (q (q (w 0x139401681250032 0x142c4db854909f6 0x158435988990a12 0x149400d854700b6) (w 0x23a434d402d82a6 0x8a400780df0672 0xc3402d85971716 0x2f2c40d8b0703fa)) (q (w 0x20e27085250242 0x2472092c1df04e5 0x120423884f913ea 0x14942cc85971716) (w 0x2efa0a2c50b0a8e 0x42205fc0bf0842 0x13e2092c2b9024a 0x4940be814908ee)))) (q (q (q (w 0x2474240843d0196 0x16c2a585990b2e 0x8cc55540bf817e 0x1a842cc85970902) (w 0x2fc00c819906f6 0x20c0a2858105b2 0x13ec01684e108c2 0x142428589b70a92)) (q (w 0x1ac442c86b31132 0x6c2a3805b0ac2 0x6e20a81530a4a 0xb6185874100f1) (w 0x1e343d9817701f1 0x1acc44c8a4e8107 0x1f9a092c561017f 0xd2c32940838106))) (q (q (w 0x9fa0a2c7dd0fa2 0x9f435141498352 0x24440a24179897a 0x158435988791132) (w 0x20720a2c01b082a 0x158435988991222 0x2ef4152814082fb 0x1fd43ee87a10fce)) (q (w 0x216435988d1128e 0x158435d86790d62 0x6a61848b0c8283 0x7fe1848a7512dd) (w 0x105420d801b0281 0x24b40a284e106fe 0x506218875e8037 0xb720a2c50f1325)))))))))) (q (q (q (q (w 0x187c57482c709f6 0x1662114c2db1132 0x297c2c142738a66 0x169c3248b2484fb) (w 0x1a8c42a809d04c2 0x10a4215834b068e 0x19e45de841b0fd2 0x1b3434086550cbe)) (q (w 0x1f7c2c186c90d86 0x12643a38713082a 0x6c3e282db0fee 0xb764db8b1084ff) (w 0xa5c5a68aeb0bed 0x2ef44cb87a3032a 0x263c33c832509c2 0x1b3c3e986810caa))) (q (q (w 0x244450386c90d9a 0x1f7c58887fb09fa 0x1d1c3898547082a 0x1ed43fb84990eea) (w 0x262c1f182eb0352 0x6c13f830b061a 0xc344c58b8b02a6 0x6c0a9827f0616)) (q (w 0x27f20cac153161a 0x1e8a0d4cae50a8e 0x13841ed89970326 0x1f4c050814f0d02) (w 0x10ec24886c50d92 0x1f7c4888987087a 0x1fa424c87750e26 0x1054339865d09fa)))) (q (q (q (w 0x8ac23e87f71252 0x6544c181a90ff6 0x6e00d815304fe 0xd84502861712a1) (w 0x56c0b2810a82a7 0x209410c82e8832b 0x2d2412d8b388353 0x86a13fc9210672)) (q (w 0x1264406421b8772 0x8b40a6811886ab 0x167208cc3270652 0x1fc5cf414d861e) (w 0xdee14d87b2845b 0x1e321cdc0bd00ed 0x28143d0446182ee 0x23ca238c7f50f66))) (q (w 0x13f44fd4473902e 0x11de3ed87cf0f62 0x1f243d581530f31 0x186430e896282a7) (w 0x11ee2e4855d106e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,188421),(3,30830375736082308503060484),(4,113261375897751),(5,34088887451680),(6,130306960498860),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,136355080093915),(14,106663500726277),(19,106663500726409),(20,229254751510547),(21,1441184869865873447),(22,77077802709064273244840082),(23,106663500726279),(28,106663500726289),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,22971214066318568870453252),(34,145140366901257),(36,11275534473),(37,13423018121),(38,13423149193),(42,153941828894725),(44,15089778950057228369924),(45,1153061708313092311),(46,117109331099801),(50,13691617436),(55,69293757475227655840798457187570597892),(56,69826370846780),(57,27985092676),(58,69521056876091378421235864),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,693317152056286612000097107988),(66,1720571878760570927),(71,118209782268057),(72,7248470086),(73,1148520721666203814),(74,1071986469458370723),(76,10256777044239291965461),(79,188022327042067),(82,15532383704339938705427),(86,106663500800151),(87,1004420377399976102),(92,1243008891927830546),(93,1243039678521868309),(95,25301958842),(100,954848893111279762),(102,1121523315103957145),(103,119860593524939),(104,954864287280816280),(108,10256632915856673923090),(109,10256777031044749778962),(110,140203236335782),(111,963883581633183830),(112,873798943896707223),(114,65289927187889774153334920),(118,100065961246871),(119,963857191877664914),(120,963870386017198226),(121,837759701248860306),(124,84628017358724685541613588),(125,4464440851152175808532),(131,8781695141206379839646),(136,15121510078609214046209153087049875460),(140,3568263526443546791099684667418792828747341842),(142,11006844949),(146,15704998009),(149,837769594772381754),(155,7139588938168939702502321270341636),(159,12349350045),(160,1477298338944311313),(162,13208945173718406455337),(164,93695551328666912121307171),(166,1148548761762848943),(168,210015244001311),(169,4300366067002191644385814308880443),(172,4381530377107664070375893198078088),(183,23622574105),(185,10330559518033947336712),(188,124834799207891880714362903),(189,10805821596),(190,1053968771004825721),(191,10805805208),(202,7969853728537095381128),(203,1315075283132653602),(205,129205167038633),(206,94569275629730),(208,1396185707164540963),(210,1612358492499599401),(212,1071985916615540892),(217,8781695141206178521257),(219,855784546259722390),(223,819750800968704162),(224,1035923583082487970),(225,25703407638),(227,193141617416390632146481496068),(228,1333096279047479334),(238,77076843347766401886961748),(242,8539350060382232735795873960894472),(245,68623626614880074489694202843078115332),(247,1342104578082299938),(248,113261375971486),(255,9445881496906518421662),(258,97318457409704),(259,14020939660391073857581),(260,136901479940159),(261,1369127825113989160),(262,1441211808303480877),(267,11476992165),(269,1071985918628978861),(270,11879686292),(272,9445804950007913496744),(276,15385656543381857722418),(278,113812272791734),(279,3121473),(281,113262516822174),(292,131405465313438),(296,1441185969377484841),(297,1369121227842879528),(300,114912791199944),(306,163425616602532670644250787844),(313,140754602672303),(316,1121523864993988761),(318,5704851516),(319,124830077305328158717100190),(325,824250551969702036),(336,819747501359702073),(341,69826371223611),(366,129207314800796),(367,7707630109734470919033465816006660),(382,918838790138994836),(383,115459795308565926865854536),(384,1071983718733037726),(385,210015244181535),(394,1058450378587398298),(399,2924887),(402,3547457),(412,1035941175671111782),(414,102266259726501),(420,846779546028302490),(423,11953868503918762827842),(424,102266125508775),(425,193529482772582),(426,66527366152242),(427,1035927978377003071),(429,188022327418947),(435,12027736546106405347394),(444,963883583378350274),(445,1053942376483864633),(446,1035945575865442498),(449,1058468521871622306),(450,569483248557709473859642834972),(453,1148531167496462499),(458,9371999958215322828926),(459,1720503715952541823),(461,873787398823288981),(463,70125667485961969869537416),(479,70730351792736862132076698),(488,981897982089142466),(491,14698274978),(493,2089303612203088261587729672962052),(495,14295179350),(496,873800593164091513),(515,1477237307928551432),(516,23622950985),(517,1513254010252525640),(520,3800421132487614603289),(530,119861130461347),(534,25233924121),(536,1477298332434505745),(538,188186834760201105790816354310),(549,631421359645211193615417008303),(552,3088413),(560,128653061865505),(568,93700385132288238238384187),(569,59485042114989304906479123748639342596),(570,986392784549527711),(571,569516498519231845246576640059),(573,38219361821305768617624631680086761522),(579,139652943790294),(581,1035932928931324066),(594,231454378844210),(595,229255490068565),(599,126451018399804),(601,23891640325),(603,126045163706887432245919748),(608,1053942376886517823),(639,8560329699376322068646),(640,991261),(646,15906717853),(651,968377284984799384),(652,77077249216676666681966646),(672,140204444180655),(677,208921572098134),(685,136901815509155),(692,25233924151),(695,572017632728244265),(697,1441185969578901529),(700,140754200232089),(712,70125113957525223174881433),(721,14351864145614343290884),(722,129758144553162),(723,14499438098204019703812),(724,127005875314838),(725,14647012050793696116740),(726,14794586003383372529668),(727,14794631044877875544068),(728,15089787958356128956422),(729,3416172),(730,24093122670),(731,9372067505057135509588),(732,8560329686730864517286),(733,70124745022643199228035208),(734,25569517623),(736,25233924137),(737,14315015698961427202052),(738,14499483139698522718212),(739,14610163604140780027908),(741,14942204997467551956996),(742,28253634610),(743,14351918195407746891782),(744,1582216129875072045039775274549252),(745,14610172612439680614406),(746,28723396658),(747,1022576859755666032361182724102),(748,9445777927860393476271),(749,3514711),(751,3252501),(753,8523710519),(754,3615944684552136720404),(755,3252503),(757,15200369335909667225608),(759,3449113),(760,18858582072),(761,6936839126392797903538436201119748),(762,3186971),(765,3252517),(766,188180185631299740482142339076),(768,3449129),(769,127558852731087),(772,25636626463),(775,3514715),(776,2547993),(778,3449143),(780,3547447),(781,53881774571556),(782,13208364209366475923529),(783,3416379),(784,981897980142665818),(785,1153061708111732943),(788,25636626491),(789,3383643),(790,3252549),(791,3252551),(793,5050889501158213557734320394002586),(795,3449161),(796,127558852403363),(797,3514697),(798,3187019),(799,3219787),(801,10441334570166161858626),(803,1747441190875791432),(806,3285329),(809,1531352530394366020),(810,3449173),(812,855785096552505513),(813,2809888),(815,3449175),(817,3416411),(818,1544791303614152742),(819,873800593164091450),(820,873790697559441448),(823,195720318345284),(827,175925820317721),(828,3514721),(829,959355791273508888),(831,130306155331784),(832,3449189),(833,140754200363161),(834,544996034964029478),(836,1896075923175522342),(837,572013784102199369),(840,2883601),(841,3416427),(842,3481963),(843,69786721388648207477788583695388639236),(845,900826588974825544),(849,27716763698),(850,27985199154),(851,1053948976305422442),(852,1144020968852832382),(853,112162736734356),(854,873798394140835894),(855,954869784503271508),(858,2891897),(859,484580037162635844347011856612615077806084),(863,441400596197990425),(864,860289795624386711),(866,7248560178),(867,1121523314298650777),(872,25703391300),(873,1121523315104096440),(879,27716673606),(880,101166345371796),(881,9150404808061968646292),(882,59380205051959),(883,1071983717927633042),(884,1071986469458288813),(886,4058770141606545367113),(887,927837192025522216),(888,8043600154838470156311),(890,100066833662009),(892,71032472540147332377280711),(894,141303016661194),(896,9371950409822120460434),(898,139652943757487),(900,106663500767381),(902,210019204644991),(904,70730646913600100204798038),(906,1148548761762881719),(908,139653681233988),(909,1040443),(910,139653681234029),(911,1612358492768493606),(913,1035950524204638402),(915,130857387499718),(917,8523710523),(919,130857655943324),(921,1071985916481134748),(923,1071983718196175011),(925,1720503712730833002),(926,128655075156022),(928,1071985916682657955),(930,1441184320110125104),(932,8523726955),(934,11437260581316170539046),(936,8560329682881567023240),(938,7248633924),(940,97318457401512),(942,1540361930015563863),(944,14027415752),(946,14130669879057595891716),(948,140754602934479),(949,1153058409308299417),(950,1058466322714157219),(951,3088443),(953,66527701721144),(955,70125372288515545213771929),(957,163418362088262686699541282820),(1024,100066833408057),(1025,101166412488852),(1026,1153051261945897136),(1027,1044962120431902883),(1028,126451018539076),(1029,8634004063687424286788),(1031,6912581673),(1032,7248453700),(1033,14462598659850004201478),(1034,1582191371073917402547305542893572),(1036,200569863221943473470368251910),(1039,195724143591522),(1040,3383607),(1041,1541626551262151142884897198227460),(1042,1071985916615409820),(1043,3137877),(1044,27985092628),(1045,47834460635204),(1046,93694961032856553415655449),(1047,1720503712730832999),(1048,1116992771199557683),(1049,1148548761293119647),(1050,22818234453),(1051,3481959),(1052,954863182198333499),(1053,75264118629069118711857314),(1054,140204444598494),(1055,131404995747998),(1056,60480320667690),(1057,199018987479114),(1058,129208120066218),(1059,1121523314097201315),(1060,1071985917487964323),(1061,16711622793),(1062,1148544913472209071),(1063,1603335349118509092),(1064,3383655),(1065,136901479940246),(1066,188023401275471),(1067,59380205264969),(1068,3383639),(1069,69826169856050),(1070,3137879),(1071,4464364289959383040008),(1072,963877533245440151),(1073,1148544912062988454),(1074,3800470679781103681558),(1075,3383611),(1076,3088681),(1077,195719982514212),(1078,12986859150448733290500),(1079,13208364209366475857993),(1080,3088743),(1081,3383679),(1082,572023677089415223),(1083,136904768684201),(1084,3416405),(1085,382846105199083528),(1086,3121273),(1087,208924256452734),(1088,69827108995127),(1089,22884925490),(1090,100616656699542),(1091,94569275646117),(1092,27918278712),(1093,66526158291000),(1094,991340),(1095,1153051260939133103),(1096,22817710085),(1097,1040432681274646678),(1098,1153058408234655928),(1099,3416124),(1100,3416445),(1101,25569468471),(1102,8120664120),(1103,140754603008190),(1104,47834460635156),(1105,3481897),(1106,3113019),(1107,136901949841558),(1108,130857387352233),(1109,27717001278),(1110,227057674674255),(1111,25301082174),(1112,69827109044280),(1113,3219739),(1114,12618608891993601409108),(1115,6577365069),(1116,136903694819497),(1117,860287595661549730),(1118,572013783364001862),(1119,3088705),(1120,1040432681274597526),(1121,3449209),(1122,2629943),(1123,140754200223945),(1124,197370860912702),(1125,3514649),(1126,92370051023005),(1127,1153061707843354831),(1128,3416421),(1129,69827109437496),(1130,66526292525112),(1131,210015244394575),(1132,140754200232119),(1133,140754200355032),(1134,8120631328),(1135,7637866384454172639403),(1136,1153061707843297487),(1137,69824827408446),(1138,572013783363952702),(1139,1148521271623344282),(1140,188023401275465),(1141,5838921753),(1142,3137568),(1143,22818750469),(1144,1040505),(1145,196819494158374),(1147,1144036913717919911),(1148,3121493),(1149,70730646904592900950057044),(1150,210015244574799),(1151,25636626487),(1152,3440748),(1153,140204444573918),(1154,136904768684215),(1155,119860459299015),(1156,5704908873),(1157,3473529),(1158,23892639749),(1159,8120868932),(1160,3113067),(1161,3481929),(1162,208931101540459),(1163,1022656044101540738214270124036),(1164,104465886814358),(1165,15704367109),(1167,8523817022),(1168,927843789497942074),(1169,1044962120432017571),(1170,828762948092846230),(1171,12618608884295005823030),(1173,3088491),(1174,991339),(1175,122608164495519),(1176,1071984268623085677),(1177,8121057336),(1178,228704257622038),(1179,1071983718196240547),(1180,175926021652497),(1181,1441182670775517215),(1182,117110606332057),(1184,100616455241791),(1185,127558852591727),(1186,121508719968421),(1187,15705358435),(1188,25502244924),(1189,12349374485),(1190,2150128559605563465806571963990020),(1191,23891632196),(1192,13208332681418425950249),(1193,13691756731),(1194,25502916716),(1195,93694961019345754533543961),(1196,117110606168217),(1197,126458065084500),(1198,8120655928),(1199,136901815623844),(1200,633897239908303433150707925162),(1201,93700237423229859704143944),(1202,8120655927),(1203,76775312801574203954585758),(1204,17181909161),(1205,22817710153),(1206,66526292410390),(1208,188022327271449),(1209,12348530709),(1210,66526158192660),(1211,3088727),(1212,2883609),(1213,3407897),(1214,3113149),(1215,991257),(1216,58830784995401),(1217,9408956492909703970936),(1218,47834460659782),(1219,56630687998025),(1220,3137561),(1221,1117005968963780728),(1222,27717591127),(1223,3449191),(1224,3137847),(1225,13208364209366475661353),(1226,1612349146650828841),(1227,23891632164),(1228,9187518998432739565704),(1229,23690469431),(1230,959367886505484441),(1231,8523817015),(1233,959367887042306196),(1234,8523817070),(1235,9408884439712504733854),(1236,140754200223897),(1237,9150544430646875717796),(1238,23622836285),(1239,8781695141206715383966),(1240,127007486189734),(1241,9187446923243293974664),(1242,1153058407294771353),(1243,15906726044),(1244,2891836),(1245,491552),(1246,69823399079013472785457310),(1247,136901479096343),(1248,25503309884),(1249,112162736898212),(1250,3137596),(1251,66527701729336),(1252,1765455589385273416),(1253,103366442328217),(1254,130305819607204),(1256,66526158331960),(1257,767592345487607844760214749240),(1258,22952861783),(1259,101167352037439),(1260,210022760964158),(1261,1153061707843092655),(1262,140754603008222),(1263,186922681573396),(1264,1153061708111864030),(1265,196819494387719),(1266,23622819869),(1267,23019380846),(1268,7248453705),(1269,1148520721598955670),(1271,12349243453),(1272,1582161660512826952449269436645382),(1273,53881908805682),(1274,1058459173606678686),(1275,8043757814362546061384),(1276,1153061706769293471),(1277,3984938119418889068599),(1278,140754602647727),(1279,193518946017349),(1280,20871659570),(1281,11437247068867953836070),(1282,1396172513293557801),(1283,59380540809289),(1284,71335183610393607315931312),(1285,128655343566909),(1286,954864287079399570),(1287,140204444549336),(1288,1144036913717919918),(1289,22817710157),(1290,3440669),(1291,544983388365717526),(1292,66526292525078),(1293,544992185599729686),(1294,1040435979809480854),(1295,1040435979876753577),(1296,1270046982970499095),(1297,66527769042981),(1299,1058450378654703779),(1300,210015244607591),(1301,1148547113099706558),(1302,886435798775245876927977603158),(1303,855787295844130979),(1304,60755311598650549368701076),(1305,1144016572148334655),(1306,1053968770869780564),(1307,3121495),(1308,2809916),(1309,208923183112362),(1310,140204444393673),(1311,9408843898518490169398),(1312,104465954168855),(1313,140754200355000),(1314,206720401080441),(1315,11437553315291949621270),(1316,69822948122649),(1317,109409527849016),(1318,3514448),(1319,25503285434),(1320,968378385838825625),(1321,15497012458706570444804),(1322,2883793),(1323,1121513418693992617),(1324,1153058409375523029),(1325,970651379149898611544163483654),(1326,12175328514744127152194),(1328,210030344265789),(1329,129208187412678),(1330,2883613),(1331,6198790603742216781847),(1333,128657222557782),(1334,210030344265807),(1335,886454532439454422123831173156),(1336,136355146301539),(1337,1333096278779002897),(1339,8120885270),(1340,5030567484122876373856105905963156),(1341,130857387614409),(1342,1477227411921223688),(1343,1144027566728003710),(1344,188023938146383),(1345,10441199443482421362692),(1346,14315164335341316472836),(1347,23622836255),(1348,1121515618521759768),(1349,9150639029325103300719),(1350,188022326992915),(1351,9408915964910835785879),(1352,8781695141206379913374),(1353,10330460438842279403528),(1354,114912791191752),(1355,3416123),(1356,208919692771352),(1357,1441221703706804249),(1358,195719982325801),(1359,12618608891989574074423),(1360,130857723322443),(1361,190221618995229),(1362,2892123),(1363,64079857598088279416283282),(1364,12961514543364230834529014915990077444),(1366,1441185968840581145),(1367,1441221703706681369),(1368,136904701575352),(1369,200569863221943472370722406404),(1370,22951944199),(1371,117661368910023),(1372,130857655943277),(1373,25569222730),(1374,129208187412646),(1375,188022327386179),(1376,136901949841574),(1377,101167351193639),(1378,1148521271623344298),(1379,75263528319747960587092117),(1380,104466155413658),(1381,1711496514683600956),(1382,104465886994601),(1383,34088820342809),(1384,3113005),(1385,25569280050),(1386,1724175665335251888982071854546948),(1387,1121515067961442473),(1388,3121177),(1389,1153061708111863998),(1390,7969822187946138304648),(1391,1751954682080706564),(1392,27985092658),(1393,8523364145386782736542),(1395,8121057340),(1396,25502253115),(1397,12545227168736659046429),(1398,186922681638989),(1399,8120975410),(1400,1153061707037786271),(1401,188022327271455),(1402,208919961493658),(1403,991292),(1404,1548409),(1405,12175256455500821782597),(1406,66527634620472),(1407,104466222637083),(1409,616566079247609626062098907298),(1410,119989023854011543407607812),(1411,1148547110146531482),(1412,1144045709810909342),(1413,127006345191593),(1415,1148547112294277310),(1418,99135717566478937183559705),(1419,3416253),(1420,8560194582591139020881),(1421,1071986469256175665),(1422,1720444883825385534),(1424,3113037),(1425,1148531167764930743),(1427,3112989),(1428,188022327074841),(1429,1062978720179380399),(1430,1121499672852316308),(1431,139652406460542),(1432,1148547113099509926),(1433,100616321048724),(1434,1144016572147818555),(1435,14351828114618972332050),(1437,116560581918872),(1439,51512250320768887432064321741725777961),(1440,7896035226495579521170),(1441,927837191354384408),(1443,1058472919515455634),(1444,927841590474686518),(1445,945889565199456730109604069442),(1446,13208350698567593484329),(1447,102815747006615),(1448,1071985918628815018),(1449,1062978718233223331),(1450,954870333856481429),(1451,8486331036854419472534),(1452,1153058409375260841),(1453,140754199961769),(1454,102266795696182),(1456,66527030706212),(1457,954864287079399575),(1459,210015244574767),(1460,1711558089886228571),(1461,1531363525510807620),(1462,188022327336991),(1463,1720563082667417631),(1464,136901815509156),(1465,136903493492905),(1466,69824357580825),(1467,69824827285529),(1468,230909925572735),(1469,208922914635878),(1470,96722699483158729915883626),(1471,8633923006041897058458),(1472,12618608891992795988026),(1473,9408830389920309264538),(1474,927846539149631651),(1475,927842140230459543),(1476,1148531167496429731),(1477,140754602909903),(1478,28253708324),(1479,129758144225455),(1480,103365435662484),(1481,991291),(1482,8228225251256720482498),(1483,1693493109143355513),(1484,13758865594),(1485,94569275629715),(1486,14698537122),(1488,1612349146650951747),(1489,4259929638372363518329334689455885696635027460),(1490,1062978718233256111),(1491,1153061707239121071),(1492,120409543688351),(1493,7896044216645155479575),(1494,14832402589),(1496,9187433415193459392658),(1497,1040435979876753583),(1499,13208440770560141221967),(1500,92369178271801),(1501,27985903723),(1502,195719647109197),(1503,1711474523512258706),(1504,7707630109734470919025219478798340),(1505,3416141),(1506,8670956115124821655739),(1508,136354139668566),(1509,1058466322647072955),(1511,193530690732152),(1512,58487573455951001722411278455877451780),(1513,7139596369134643764942782209245188),(1514,208920632574024),(1515,208922645839974),(1516,25703391305),(1517,8523817019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457314,get4 s2457314 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457314 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28b41a580730d0d 0x1ce28787cb0fae 0x251c3e084770fe9 0x1ea439e86ec88ef) (w 0x1ee22a4c15304b6 0x15243e187bb1302 0x1cc23b894708f6 0x9f435740738a1e)) (q (w 0x248400782db0d36 0x1cc1888b891646 0x2e2c20d84df09ba 0x167c2cb85330b36) (w 0x1f82039c4150036 0x1f9a23bc7dd0a22 0xa3223dc7eb0a22 0xaaa2a4c865033e))) (q (q (w 0x1f743f0847709fa 0xd2c40442ab8f76 0x161e0c889968abb 0x15762ae8a0b04f9) (w 0x21cc2ae82ff0fa1 0xe541558a4f0d86 0x1ce00d807309ba 0xaae27e834b0ea9)) (q (w 0x1cc3fa87db0f9e 0x822039c01b09ba 0x1b5438f8b1d033e 0x1872104cbbb0d0e) (w 0x105403942ff8b6a 0xe564c387b880e7 0x157638d87bd0f76 0x172600d84dd0836)))) (q (q (q (w 0x17922fbc1890079 0x9b413580b30322 0x264414245e58696 0xaf422e81588c2f) (w 0x23145024159818a 0x172620a85c88c3b 0x1f841a5865516d5 0x19b636488a48c93)) (q (w 0x1374324c7d50c92 0x1cc48185c90f8e 0x1f022e4c4150036 0x240c350c7f90e36) (w 0x1ce2e480730036 0x172621488f917ad 0x1ea2376c1911295 0x1c7e50386c504b6))) (q (q (w 0x152645380cb0a91 0x1f522f2c2d90bc9 0x1b823aac7e10696 0xec42947098e12) (w 0x203632e88e89013 0xd2c40bc8830851 0x9f616d827c9037 0x229424c825b15a5)) (q (w 0x1d9447f481d8f6e 0x23d63e387a71107 0x23e637b875b0f7a 0x206a48ec71b0fc1) (w 0x1d94386481b8932 0x24a637987570f5a 0x207248ec91d0f75 0x23e648e88f90e36))))) (q (q (q (q (w 0x15ea41ac83504d9 0x252e22b893f857e 0x2a6054813b0191 0x15743e3827d0fa9) (w 0x2832064c91d08be 0x108c2108b410bee 0x192e325840a8abb 0x15ec064855d11f1)) (q (w 0x326350841b00e6 0x32435082b111f1 0x15cc3bf40c98836 0x264c3ca455d84b6) (w 0xc94351855d0f4e 0x1b2436186cf131e 0x1b9247cc947149e 0x1f043fa87b109fa))) (q (q (w 0x281247cc94711f2 0x23e24b7c25b1402 0x240c15882bb057a 0x15dc14a82eb0a1e) (w 0x167c2cd883d00e6 0xa644ab40738192 0xac42bb40c984b6 0x255e15e857a91f3)) (q (w 0x1e142b988c50191 0x1e1414c87d70f56 0x11c22b9c8390f56 0x231630a85cd0942) (w 0x2a6a2bec2bf0af9 0x1ee2117c8a5045e 0x2a7c3d849a18696 0x27b61ac8b18939f)))) (q (q (q (w 0x1242505c2bd04f1 0x22c1974a2582e2 0x89c006432f8112 0x89e19d83d0801b) (w 0x237a19dc3c515f5 0xff45ca43d18102 0x28b61618b3491bf 0xf7a4dec1bd1379)) (q (w 0x14ec0164a5f8872 0x269e26989a6805b 0xbf2534c4a11699 0x120c28c42fd80c6) (w 0x112e29f844a8a33 0x22f200fc01f0085 0x12cc35b404386ca 0x4de34881368d6f))) (q (q (w 0x2f4a037c02100dd 0xf5448348bd8d22 0xc0412184f9171e 0x165c2428233099e) (w 0x14d402d8adb11c2 0x112e187844a80b7 0x21b200fc089003d 0xdc45e44cf8042)) (q (w 0x22f61b189f290db 0x283a470c71b0fd5 0x2d6253ac4dd08be 0x443574a9b89c6) (w 0x4c008869a953f 0x167c1394aab801e 0x3c0098a9e84e7 0x155c33f8550953f)))))) (q (q (q (q (q (w 0x15f626f857c8cff 0xc3c2b98a7502a5 0x1f5c2cf827312d2 0x15ce22f88b882a7) (w 0x120423f8153153d 0x23120a9c91d00e6 0xc9413982eb0aba 0x1b2436186cf04fe)) (q (w 0xc942ae427f949e 0x2ba436486cf0b9a 0xc4c11e855109f6 0x9fc292859905d6) (w 0x29d426e8577052a 0x26044b1427f8b3e 0x293c364861508e2 0x258427d871e8abb))) (q (q (w 0x1664189823d0486 0x167c13f855d0a4a 0x1576187827284ff 0x1c7e00481f110a5) (w 0x25a413f88b98aba 0x167c039848108fe 0x173412d892884ff 0x207640e86290dae)) (q (w 0x70457481d31261 0x2d8c32e81891132 0x13742bd845f087a 0xd842a441d38196) (w 0x10f432e889917aa 0x2b0415888e103a6 0xfd420088a70196 0x207445381670012)))) (q (q (q (w 0x1cc13f87051422 0x9fe56c88a483a7 0x2e22a4ca2507b5 0x168c0bb881d8bba) (w 0x98c1308a650922 0x10a42158ab5157e 0x197c2e686791122 0x229436486cd0caa)) (q (w 0x22644be8834918b 0x1974470c879106b 0xaec2718576923b 0x54e0e981529253) (w 0x1e0447a8a750729 0x1eec3ad86f711d6 0x24820e9c7a70f7a 0xe5623f84810aba))) (q (q (w 0x229c065891d0879 0x1eec1ca87051422 0x54c0e982b10f7a 0x23143ed415380e6) (w 0x12640a987c10fca 0x2bb41f384ce82a7 0x123c14b825113fe 0x1e7c176842b0876)) (q (w 0x195432f8679064a 0x1b3436789690f62 0x167c45c85c90d92 0x1a84452847f0902) (w 0x1f943ed87c100e6 0x23143f4407382a6 0x54e03987df0f8a 0xa64064861101f1))))) (q (q (q (q (w 0x12640a941d382ee 0x220a039c0730fee 0x37c5a4801d0072 0xce454f80130022) (w 0x13742bd4153801e 0x1d022e4c45f072b 0x163c2c582eb0a1e 0xa3c31982928c23)) (q (w 0x1084424807a8c67 0x772350c3b90a4e 0x21245ce41dd8616 0x13e2382c3b90a72) (w 0x14ec0fd802d0776 0x220e271893e805b 0xc5445cc4211751 0x4a458348f5824e))) (q (q (w 0xc3447a402d805a 0x7745788a9e923b 0x24c62a0859f1716 0x12044b0c30d0b35) (w 0x167c5c58b4312c7 0xd8c5d04a118a82 0x2b265648200957f 0x7c400489eb1691)) (q (w 0x2b4e47086d493d7 0x108c210803d1011 0x441c588f49013 0x1dc0a94ae5805a) (w 0x108435086a900f2 0x14a40fd8b5082a7 0x1cc40481528d43 0x254a0a9c4230abe)))) (q (q (q (w 0x4409382d50eda 0x7f43508b510a4e 0x1a6c53a8a108d43 0x3c19c898711d6) (w 0x10845c5848113d6 0xb4498859f1206 0x157c03986a102a6 0x29a42a484bc82a7)) (q (w 0x263c33c825f04ba 0x69c36486cd0d8a 0x21b421d45499222 0x1d9432e867316ce) (w 0x1c3c3b888e1130e 0x1c7427e85050a0e 0x2cc40f826e8d37 0x1b2434086550856))) (q (q (w 0x1aa634d89470afe 0x54c15d8b5b0b3e 0x10f44df858e8edb 0x238432e86d5103f) (w 0x167c3b6886d8ff2 0x1aa23b6c2bb16b6 0x178a4dfc1530576 0x1fe43fa87b109fa)) (q (w 0x1db40a989bf1423 0x26fe2cf89688edb 0x1f8423b87490fb9 0x54c4df876d0fb6) (w 0x1b840c082648edb 0x10ac1a380b3013a 0x195455a88910852 0x15fc47086c90cba))))))) (q (q (q (q (q (q (w 0x9d44a3869b0d8a 0xb0c158886d0562 0x54c3b6855f00e6 0x1dc43b2873a84cb) (w 0x1a6e27e871d0e1e 0x1e943c880b70d6d 0xd1c04e882f0ef2 0x10a4509842b156a)) (q (w 0x1a0432a865f10e6 0x1b142bf86c90d86 0x251c35482bd0d36 0x1db40a982651422) (w 0x7427e854884cb 0x27ac37786a70072 0x3c00883390026 0x15042cf8b8b12c6))) (q (q (w 0x251c2af807304ca 0x1b52132c76d02a6 0x152651482b11776 0x1f7449887e111f6) (w 0x54c3b682650fb6 0x20220a9c55f00e6 0x9962af80730d42 0x10bc2e68347096d)) (q (w 0xb642e38b2d0166 0x195444c8583164e 0x141c47f86d70daa 0x2c1234dc4990a0a) (w 0x1734214825f04ba 0x1a6c2f146a98caa 0x1ce43b387030336 0x66e3d687e50fae)))) (q (q (q (w 0x226459386a90b8d 0x22dc47f86d70daa 0x1eb40cd879b101e 0x1cc24c86a104ca) (w 0x1ce43b387030abe 0x54c3f587e50fae 0x229c2e480ee8337 0xb5c3d681270562)) (q (w 0x79c17582f70846 0x21cc3e584eb0b1a 0x1b2c3618a070d2a 0x11ec250891109fa) (w 0x1cc3f5819b0fce 0x54c3f287d70abe 0x2e2c4b180de8337 0x37a132c5410b3e))) (q (q (w 0x11ee3828ae51172 0x1cc0a982650335 0x70c51441538abe 0x163c413842a8337) (w 0xec01e82908387 0x114c27185748077 0x15d6073892484cb 0x19620a9c41b02a5)) (q (w 0xd5c2c74659860a 0x26043c6469b905e 0x193c205476d8f06 0x1a2634486c88c9f) (w 0x81234dc8730d35 0x8fe2ac854f047e 0xb522acc4dd1209 0x137c4a543498692))))) (q (q (q (q (w 0x192632487c69013 0x1c32413c9791531 0x6c40f1482f9322 0x114c56b41b184aa) (w 0x1d0c3b885d083c7 0x11dc3ed45d18e1e 0x85410f82d088ef 0xf5423c486d840a)) (q (w 0xb364a982cd001a 0x196223cc4a109d5 0xafc2c844eb856a 0xffc26544e389c6) (w 0xfdc26343ff8992 0x924263459187f6 0x11d44d742498996 0x6e626481b9031a))) (q (q (w 0x132a23ac33f007d 0x108401ec03d007e 0x1966211815309a2 0x5aa45cc5c91419) (w 0x22e415e80f102fe 0x51c1df40f19582 0x132c1bc80f100c2 0xb4c16b818b031a)) (q (w 0x6e40088523024e 0x134432c80190c72 0x1eaa078c42302a6 0xd2c3e5414791fe) (w 0x21cc0a380910852 0x160c36486c30caa 0x1f541a587188123 0x282427d80910fc2)))) (q (q (q (w 0xb641ac84d110da 0x1d040d781bb145e 0x41c263837300f6 0x1fc040852d07fe) (w 0x108c0a984d101e2 0x20fc26440918836 0x1962078c2490466 0x7bc193416b8d42)) (q (w 0x1b3c35483250c0e 0x160424d88410d92 0x1ff43d2871d052e 0x1f8438b874b0f6e) (w 0x63416a82d900e2 0x131c42384cb0a1e 0x5fe0c084d10586 0x5415d81991171))) (q (q (w 0x1845d683be83df 0x5416a818b1762 0x34c47089348493 0x1f843f587b70f22) (w 0x63c13380710d8e 0x63e16c84c90a1e 0x8140c784c50aa5 0x254c17282cd081e)) (q (w 0xde40f782490596 0x49c20d817f06b2 0x24417580f1170a 0x134432c86390032) (w 0xffa0b5c16b02a6 0x18e40b5807f12ce 0x54c26880910cb2 0x7d428584f28123)))))) (q (q (q (q (q (w 0x5fe56482d682d7 0x108c21087010121 0x1004263418f8836 0x27142c541ef87fa) (w 0x92442087fc8493 0x6e416c81e70a1e 0x5a449782d7062a 0x63c31c8011024e)) (q (w 0x2440a984d103de 0x63e31c80108123 0x13320dcc07d02fd 0xc2c42641ef837a) (w 0x4fe09f817a84cf 0x14fc03c836b098d 0xb2e15e86c682f7 0x441bc853f0e6d))) (q (q (w 0x14ac4d742cd8032 0x167c2a08b8b06e7 0xefe048815309a2 0x49c1ffc30d0371) (w 0xefc2cf8962898b 0x14dc27c40918122 0x14de55386e0877f 0x6d415a85b9143d)) (q (w 0xdce26883728c0f 0x2d0a32cc45d0af1 0x16ea208c1590822 0xc4e11683130466) (w 0x16ee23f84810025 0x20f2350c30f13b5 0x167c52147018a56 0x20fe1bc84c68e6f)))) (q (q (q (w 0x1fea19fc33f098d 0x90c56d484789fa 0x13ca45cc3bf0dfa 0x8cc1208adb0a8e) (w 0x22e41dd83791662 0x128c45e48b98a6a 0x22f648e898a8947 0x3e248ec3c9091d)) (q (w 0x6c207cc1770532 0x6da492c2b3008e 0x134c00d41b7861e 0x2040788a2a9263) (w 0x136c0d9493580fa 0x120416683d68367 0x1f724a5c47d08fe 0x152a4b1c7df15fa))) (q (q (w 0x1ac444c88590876 0x108c0bd49678d66 0x5ee4a589310c72 0x5f2498c92d0fb9) (w 0x4da0bec47d02f6 0x19d42c18a2505c2 0x23a432e865f1132 0x1d1c3f487f70fa6)) (q (w 0x11f4115817d0e26 0x21f42a5413782f6 0x2ef45688bd082fb 0x10ec55a869114ca) (w 0x226442c86791122 0x1ac435d88d110f2 0x24c44a3822b0d66 0x4dc1bf817b0ac2))))) (q (q (q (q (w 0x24b43f3494b882a 0x20624a5c47d1296 0x10ec2478a2506ca 0x195432f86791426) (w 0x1f7c48886c90d9a 0x1dd43fd87e90fee 0x1054115894b0e8e 0x4dc1bf847d02f6)) (q (w 0x1ec4492879e826f 0x10b414d82a50f16 0x19fc1c685d8885b 0x91c11e88db099a) (w 0x54c139859f09a2 0x11fc20a8533026e 0xd1c21a8996826f 0x252e54689f09033))) (q (q (w 0x1d340c2809f0231 0xc9410382c70592 0x226430f882110b2 0x114435986b10d7a) (w 0x20e414d856904b6 0x1f5c3dd87ab05b6 0x16c448e864e8233 0xd842148a25091e)) (q (w 0x259c43c867906ca 0x1e9c2b486b30d76 0x616396875b0f82 0x2f5c103c89b0f61) (w 0x8ac5c981848c3f 0x152c44d87ac830b 0x139c08c81850c9f 0x1cc5c987ba8233)))) (q (q (q (w 0x105423e8137005a 0x2cc0658a78830b 0x159421682af159a 0x230c3c5842b087a) (w 0x1b244bf86550cbe 0x28944a5442d97ae 0x19e41b2842b087a 0x1aec4b3887910b2)) (q (w 0x1d6c39686b30d62 0x1a621b2c56112fe 0x1dbc1b246998b56 0x9d40c2830f085a) (w 0x1cc00d84670232 0x8ac09b802d02f6 0x1cc2b0841508fa 0x11f40bd8137005a))) (q (q (w 0xb4039817d082a 0x105423e817b026e 0x13e426b86f882f7 0x91c12180f11662) (w 0x14ec240847f08fa 0x1892078c41502a6 0xcc4f8417d8452 0x5ec0788272830b)) (q (w 0xd2c40540f1826e 0x7c459888631556 0x442dd800f007e 0x105423f8481153e) (w 0x1bba09bc0f11306 0x29541ce417b910a 0x1aec55583450cf2 0x6c2b08987121e)))))))) (q (q (q (q (q (q (q (w 0x44007803f004e 0x4dc19c8415153e 0x16ec23e80df1306 0x4de240847f01e2) (w 0x3c409b837302a5 0x3c620a847f0902 0x1aca09bca310f45 0x15a412d89630452)) (q (w 0x1eec3d582db0536 0x24d406e88b88487 0x2134123807d0102 0x211c24d86e484e7) (w 0x15843e287fb0f6a 0x99c1878273017e 0x99e21c80f1109a 0xc2c07885330b39))) (q (q (w 0x81e1038b7a84e7 0x4921b2c9650f55 0x119c299814d0232 0x3c41398439082a) (w 0x2bcc2f9411984ce 0x1b2412f825d0cbe 0x1c4c42389110d8a 0x10b63fd84a10eea)) (q (w 0xb4299814d0f6a 0x99c08c87f700e6 0x8ac07884150872 0x14cc0a6864e805b) (w 0x3c4139802d0836 0x4640168bc88233 0x132426b82cc805b 0x14fc03e808107ae)))) (q (q (q (w 0x2134123841502a6 0x3c420a802d02a6 0xd2c3e9402d8836 0xcc50c87388233) (w 0x10fc39c414d806e 0x2462123c0370066 0x24443ee426781c6 0x1acc44c841504e7)) (q (w 0xb3620a87ab0ad2 0xa0441680d50171 0x16bc2e385e1096e 0x21e45098ad1068e) (w 0xf5e57582819132 0xdec329847d8856 0x224449687710f66 0x1af443c8821064a))) (q (q (w 0x15840a686b30d62 0x3c4295859d05d6 0x15a2166c415059a 0xb343d687e71256) (w 0xdee20a8930859b 0x284c568834b099d 0x226442a842912ea 0x1aec33c86b110b2)) (q (w 0xa6c2b286b310f2 0x24b43d94207840e 0x81e166837b040e 0xdee093830d05a5) (w 0x5c449d8b1b092d 0x25fc06d828488ff 0x11fc2e782f30356 0xdec06f83e30a62))))) (q (q (q (q (w 0x140c2e385c30bce 0x15fc16c82e109f6 0x19e41928949164e 0x1af444c80291042) (w 0x128435986b10d76 0x1f9c3f285690536 0x1c0c3b387390f5a 0xb3400d802d040e)) (q (w 0x25ac565401b824a 0x1acc1cf88791132 0xa5415685650092 0x99c04984651262) (w 0xb5c16c837d031a 0x1314093837b0032 0x150c295853113d6 0x3c438a83090b36))) (q (q (w 0x6c13a8415005a 0x3c01d401b817e 0x158201dc3111646 0x211c2bf401b8036) (w 0x14ac2ce40db9132 0x171c0f484ec8357 0x10a45758a130676 0x195434a86410ba6)) (q (w 0x126c36486cb0d52 0x1d1c38988471222 0x1dda0f4c7fb0eea 0xd1408c8359081a) (w 0x9dc26a8429087e 0x1a8c3c787a30caa 0xa6414b86c90d86 0xf8c0f489110936)))) (q (q (q (w 0xc2418687b51316 0x197431287fb08ce 0xb406d8673144a 0x105400d87e90fbe) (w 0x7a607881ab05d6 0x4cc04d81ed0ef5 0x96c16482c7094a 0x1d1c38987b50192)) (q (w 0x269c08c41ed8fd2 0x10ac21481ed0622 0x1b24361865510ce 0x7a43e282db114a) (w 0x1fec3ef81ab05d6 0x105400d80db0c26 0x211c23c41ab81e2 0x1b2c2ce86950a1e))) (q (q (w 0xb5c16c81e71292 0x262c093830d06f6 0x7a63fd802d01e2 0x10a4320833b1085) (w 0x1b2c32a86a90d2a 0x10b448885150d92 0x1fec25087470e26 0x19743fb885508ce)) (q (w 0x6c3ef87e901b6 0x7a206dc4150356 0x36c3da87150a62 0x6c0d587f700e6) (w 0x167200dc0f1082a 0x3c400d80db8a4a 0xbc00e82808357 0x3c00880130072)))))) (q (q (q (q (q (w 0x2bac358882112ea 0xa6c17586bd064a 0x15a435988790852 0x2d24186841503ba) (w 0x1c140d5830d005a 0x23d44f541ab8036 0x77613a8309161e 0xb40ee81ab08f5)) (q (w 0x1c1445e41ab8036 0x6ae00d802d0356 0x28ac29a83110601 0x3ce0798b8283bb) (w 0x13cc598818d037d 0x134c26a854706f2 0xf5c21441e98a6a 0x25d443c8821064a))) (q (q (w 0xa6c35986b10d7a 0x1cb43ad87a70ad2 0xe6c51841ed8dee 0x291414a8801035e) (w 0xde40f6876f0aca 0x193c0f48a630992 0x1084360815b0486 0x14d4180859705d6)) (q (w 0x6c01680f11456 0x1eea103c4150356 0x29942e2424386ca 0x21540f682f31026) (w 0x216433c834d15a2 0x1ac435d890f1132 0x24842b4814b0d66 0x1bdc396875b0f4e)))) (q (q (q (w 0x193c30f82431726 0x10540d5802d040e 0xc4400783e083db 0x6ac06d84211712) (w 0x3c4016801b03da 0x1bf41a884c883db 0x81e1dc88450436 0xcf42118bad01e5)) (q (w 0x14e403f84f905ba 0x6c01681ed0772 0x2cc09b40f38356 0x280c2158295052e) (w 0x67c1bc878f0caa 0x132426380c90d92 0x8a40f48613114a 0x5940ad87b504b6))) (q (q (w 0x1f7c016898b03ba 0x14d42cb87c50fd2 0x1cc515842105d6 0x6ac078841501e6) (w 0x14d42cb82070036 0x6c0d580f300e6 0x6e20d80f1082a 0x54c07889dd0b3e)) (q (w 0x1a9a00dc4150036 0xb6009800f0022 0x772039c3090b35 0x5ea078ca2b061e) (w 0x1542079c00903e2 0x1f7a09bc50b0dd2 0x97400341198232 0x31c1128064800f))))) (q (q (q (q (w 0x125a0bdc26d1386 0x244c3398389003e 0xb4200fc65710f2 0x6ae1028239047a) (w 0xaf422e899d0219 0x4e441141dd818e 0xd144f641e9813a 0x19e4214843b091e)) (q (w 0x1ac435d887910b2 0xbbc55641ed8d66 0x6d42dc4207849e 0x6b40f0421b943e) (w 0x6c24641e18332 0x21c447942298912 0x10ac3ef42438ac2 0x27c40028366849f))) (q (q (w 0x16c4318843d0876 0x9de0ca813e800b 0x404560828b0dc1 0xa0626c86068203) (w 0x77c14682770219 0x117402e857b03aa 0x15da086c2b7018a 0xe4c02641d589b2)) (q (w 0x9b4060803e83bf 0x21da13bc2bb0ab6 0x25e43c3428b89be 0xb2617b87ae858f) (w 0xa12166c4fd0fdd 0x4aa16ec74d1756 0xb44095ca33145a 0x58458442ef85d6)))) (q (q (q (w 0x27ea180c2d505a2 0xcee3d687cb14d6 0x163a1b2c71b0f01 0x22b45098ad11782) (w 0x1bcc3ab87ab0f6e 0x19d432a88eb0e52 0x19c443986731132 0x1eb21b3c1770922)) (q (w 0xd9c3f5837b91fe 0x5dc248867110e6 0x2cc215827286cf 0xd640b68a630206) (w 0x10f421d84910196 0x134415e82cb009a 0x226436b865f0caa 0x40e36d86790daa))) (q (q (w 0x1e1437a847d0851 0x40c390874f0dd6 0x1b7432a8615064a 0x23fc17b86d70daa) (w 0x19444c68a6282db 0xb2c3aa84290e32 0xdf626887e10f22 0x195452986c915a1)) (q (w 0xbec1f484290b9e 0x162c1a58909046e 0xb2c08187a90b1e 0x1bcc3ab87ab0efe) (w 0xd9c1be816d0e52 0x23fc5ec87ca8207 0x1e1c3f587ad0596 0x40e1b381030fae))))))) (q (q (q (q (q (q (w 0x11a40b6c5231541 0xe2620d810286fb 0xe6e0bb88ed11fd 0x11a427d816d0e79) (w 0x19cc44c86630afe 0x5dc1cd87af0922 0x198c1be878c82db 0x178c36a84fb09fa)) (q (w 0x5b43bf878911fe 0x21ea0b6c4d11416 0x10144cc437d8696 0x19e421484970eaa) (w 0x1f8436486cd0caa 0x13cc0fe8b2e8737 0x1f1c27d871d0a46 0x5dc1cd88a50afe))) (q (q (w 0x1241c4816d0f22 0x40e26881031416 0x17aa0b6cbd911fd 0x1bc402088ab02ee) (w 0x1fcc3f187890f3a 0x1e24164829913ee 0x2921c4c7f30f5e 0x2ec12f80d5013e)) (q (w 0xd6c2e385df0b56 0x1c843c181a104a2 0x15434889710efa 0x185432f8679064a) (w 0x1b5c36d86dd0bde 0xe82052c2f711fe 0x8a205dc4c70a8a 0x20f4110830d07ea)))) (q (q (q (w 0x1b8405385368737 0xcfc2c8883e814f 0x23fc0bb877e867f 0x19d436b84910773) (w 0xf864a1858a87af 0x4c40bb80a50efd 0x11ac248848f0786 0x1b6c331867908d2)) (q (w 0x10ec1ac83e10daa 0x29637a83d70cbe 0xf5e3d6899b058d 0x2962138389014a) (w 0x1fac1c4c8eb0f21 0x29605283e98f6e 0x17bc0f286ed01fd 0x10424881e58cea))) (q (q (w 0x1f54151842d82ee 0x207a23dc7a50f22 0x19d4338865f10e6 0x298c4a7846088fb) (w 0x197c21d835913fe 0x163a23fc4910d02 0x1b5c240c5830636 0x5dc3c1847f0d92)) (q (w 0x29423d847d0922 0x334369844f082a 0x157c2688ab10e6e 0x1040bb81e488f7) (w 0x2a243e582c70546 0x1054052847b0f36 0x1cdc06686d3089e 0x2962af84d11562))))) (q (q (q (q (w 0xf5c3f541e58502 0x298c20b82768503 0x24442c184c105b2 0x19c444c88730b1e) (w 0x19ea13bc4d10ce6 0xb640bb826d0182 0xee436a88990b06 0x2943a882770922)) (q (w 0x3340f286d30096 0x25cc2c140a589a2 0x19cc2f7889901f2 0x1e440bb84910cea) (w 0x1cdc14080a50f6e 0x794558844f019a 0x23fc5698784814b 0x29a07cc38916ee))) (q (q (w 0x287c56088a70312 0x163c16c82eb04d6 0x21cc33988990b06 0x181c5cd41e58ce2) (w 0x148c5a3816b04de 0x244421587fd0166 0x22940f287e10f8e 0x19d433986551132)) (q (w 0x29423184d10e6e 0x70a0f2c4391562 0x1b8445380b305d6 0x16e414641c3814e) (w 0x26c400442778376 0x6d444984eb060e 0x1e0413b81c31616 0x5dc3c887850e36)))) (q (q (q (w 0x10e423181e50922 0x134439b8ab1014a 0x70c1b3877e8387 0x1cdc05280f90872) (w 0xd6443983e081f3 0x70e21588a10ca2 0x148c39984750e5d 0x70c13941e594c6)) (q (w 0x2cc06180bd03ca 0x160c16c80f904da 0x1eea0e1c4d1014a 0xd6438d87b9130a) (w 0xb2c0e18a4f14c6 0x70e26880a501f2 0x91c4ff82f70009 0x2a1c21c843b0852))) (q (q (w 0x229c50f8100800b 0x8dc1758005028e 0x29b42c5858f0d22 0x195432f88730cf2) (w 0x70c36486c30d9a 0x29407c80f5096a 0x169438e40059562 0x11a42bf83a509f6)) (q (w 0x19543f9862b0d92 0x192421480910ca2 0x1cdc00287e10eaa 0x1607c82cb014a) (w 0x2cc3398b1704d9 0x1e0c0bb842b0922 0x282c22984290696 0xb1a07cc4d11562)))))) (q (q (q (q (q (w 0x9b416582d91372 0x10ac1a580b30f96 0x3e600280f90852 0x30c05e81e50fcd) (w 0x21e433982c71222 0x298a080c6550d92 0x11820e1c4d1088a 0x40450581c31222)) (q (w 0x1b242c182d904da 0x134455880050caa 0x152c50588268203 0x19cc36484910202) (w 0x1407c88790caa 0x70c13940f989a2 0x5dc24886731132 0x3e43eb8a0b0f0a))) (q (q (w 0x2942688ab1000a 0xd944c4870c800b 0x29600282b1057a 0x162408184170079) (w 0x134400282b10576 0x3e62308490807b 0x28bc16b82e70259 0x922080c18d062e)) (q (w 0x131c287830105b2 0x634080807f06f2 0x642c4841309fe 0x105420c803d0c72) (w 0xaec2c48103014a 0xf626880050562 0xac42c484130205 0x1b9a052c0050576)))) (q (q (q (w 0x143c3a084170832 0x162c386873b05d6 0x79404141018b1e 0x17dc13880b3018e) (w 0x106426480bb06d6 0xaf4158829509a2 0x116446d80051096 0x20c09582dc8107)) (q (w 0x3e429184c9033e 0x1b6c2f786150cf2 0x244416c81010dae 0xa5426885bd0b06) (w 0xaec081803d057a 0x162400282b1014a 0x21cc4888100807b 0x124433986711132))) (q (q (w 0xaf401e877f02ee 0xaec15885890206 0x197c4b8403d800a 0xe6c2cc40838cea) (w 0x1e9c2cf852b0a82 0x226445280830f6e 0x13440bb84910ce6 0xf400282bb0562)) (q (w 0xd0446f40a58872 0x240c531854f071a 0x24442bf878d09f6 0x14ac2688a0f0b3e) (w 0x1415e803d0f22 0x88411d85568177 0x123c1ac8405099a 0x1b3432f86790876))))) (q (q (q (q (w 0x167c29580bb0d92 0xaec26880a50f22 0x29601e8005057a 0x19543c1896b0f09) (w 0x167c36488c714b2 0x13443c887870176 0x2ee01e8005057a 0x293c16a82150355)) (q (w 0x11ac1d2810f09e2 0x198c2c182d908d2 0x153c202848f0ce6 0xaec2bf84fb0aa2) (w 0x2ec56c852b0b3e 0x4062688005014a 0x1f8c02d89110fdd 0x6c2cf8ad90202))) (q (q (w 0x1faa05dc0a50176 0x29405d81030826 0xf400282bb0562 0x9640318204807b) (w 0x2ee04d846a814b 0x178405c809d15c1 0x84c09c83cd0b5e 0x21e42c1857f0852)) (q (w 0x144c274409d9132 0x56c09f41018752 0x4e615e89b314a2 0xaf40ee80c501c9) (w 0xac408140e5889e 0x1bc2c5413f800a 0x294110406f868e 0x117444140a58cfe)))) (q (q (q (w 0x70e15d80048357 0x114c1cf41038206 0xdcc4ca833883cb 0x21cc42888ff14fe) (w 0x29428784290ca2 0xd2c1bf871f1692 0x4400786ef0d5e 0x23fa11dc9690026)) (q (w 0x8ec2cf8a7f0da2 0x1abc1a5871f1692 0x8ee0088013001e 0xd7c1ae894d08d1) (w 0x97c428862b12a2 0x13f428281830ca2 0x281c30d84291036 0x54c37784990c42))) (q (q (w 0x8ec26884df0672 0x7401786af0696 0x2d240098011001e 0x5645a1423b8e3e) (w 0x9c0e28410848f 0x104c06f871f1692 0x3c00880130476 0x19a2124c3730672)) (q (w 0x440098249137e 0x9c0ac4249801e 0x4c11d84130e3e 0x24fa12cc00f0022) (w 0x8ec22e825909be 0x1c7c5bb8b4884b3 0x9645a1824914fe 0x8ee11d841301be))))))))) (q (q (q (q (q (q (q (q (w 0xbdc0d58b751685 0x28f41d08a7f080a 0x137438f8b4908b2 0xfc013823b1556) (w 0x9260088013001e 0x2d245bb89bf14fd 0x9c0f242598e3e 0x44009800f007e)) (q (w 0x79611d8aab09ba 0x26d4271854d0741 0x37c12c8b4308be 0x9c0f8824903ca) (w 0x44009800f007e 0x92611d8aab09ba 0x8ec55584dd073d 0x4c007803f004e))) (q (q (w 0x23ac5a142598022 0x8ec555825908be 0x96638f8b4901be 0x1b5c32f8971048d) (w 0x92438f8b4911fe 0x9c51e8a7f01be 0x3c12c823b1556 0x792013c0130022)) (q (w 0x20d2013c0270826 0x37e33a86730caa 0x262a0f2c9e70879 0x1ab211dc0270ac2) (w 0x250435640f381e6 0x240f888ff0b1e 0x21cc0098011001e 0x133211dc23b0d62)))) (q (q (q (w 0x43c235424793b2 0x2efc124c2d905a6 0x1acc44c86630b06 0x4400782eb0ac2) (w 0x1884013898b0026 0x96611d8a7f0036 0x94c01582310975 0xcd42344253864e)) (q (w 0x2d84352825f0b46 0x12642fd8663032e 0x65c12e8148832f 0x94c16d866713d6) (w 0x182c59883390932 0x171c2e185c5005a 0x7c4282820d09fa 0xfc01c801d005e))) (q (q (w 0x1ae441b86b3038a 0x1af419286b11042 0x114400780110026 0x8ec53f801b0c42) (w 0x964013898b0ac2 0x158435988990afe 0x3ca0a4c0271316 0x4400781490536)) (q (w 0x714013898b0026 0x440078bbe81e7 0x158435988990026 0x16120a4c0271316) (w 0x10a41a384a903d2 0x5220cbc42b177a 0x25f44d5414993d6 0x65c357814904ea))))) (q (q (q (q (w 0x7401781910326 0x2a7444c88790072 0x1a9446880f30dde 0x4400780270932) (w 0x1a6429040398026 0x29bc47983ef0666 0x69c4c9825f04ba 0x21ac0a48499053e)) (q (w 0x228c41b8039132e 0x3cc377801d005e 0x126435288d10b12 0x4400780271316) (w 0x9c4c5890b0026 0x9c152898a803b 0x1aca017c0f30dde 0x262c0178567003a))) (q (q (w 0x220453f401d804e 0x3cc37782a5003a 0x29fa01cc0271316 0x1bbc152801d1162) (w 0x2504013898b01e6 0x240f880390d5a 0x260098011001e 0x226459889110059)) (q (w 0xce401785670d66 0x4c007803f0012 0x7c411d8a7f0022 0x1132007c0271316) (w 0x23c07381db03be 0x4650584570272 0x4e3c688eb0f65 0xc5a00ec2b104d9)))) (q (q (q (w 0x10042cd402d8102 0x3a017c22d0b32 0x8dc2c7403f8622 0x120c01c40f38b16) (w 0x1b0a01cca3f090a 0x14ac53d41498c56 0x65e1578a508327 0x1e2a0edc4d5037d)) (q (w 0x3263e087b10192 0x3a0efc36f0e4d 0x2af20f8c52f0a5a 0x13c211dc1b509aa) (w 0x14242a98253879e 0x30c51842598a46 0xcb40bb87910572 0x9ce175816502b6))) (q (q (w 0xc9413982e705a5 0x3c08d85690d7a 0x153c27883f10ec2 0x1ffc14d8255049a) (w 0x95c032823b0f6e 0x148c26a85a10aa2 0x96c0be874484ab 0x5f63db87c70256)) (q (w 0xa6c0be825304a9 0x1ffc2a78551049a 0x8ec3db84d50a46 0x24cc3ff417d8b42) (w 0x1edc27d87ff0536 0x1eda0bec17d0476 0x13bc263424d8536 0x1ec03c800e84ab)))))) (q (q (q (q (q (w 0x108c210807780ee 0xf54483825480f3 0x896112819c80f7 0xb5212acabb0afd) (w 0x59441d425783fa 0x9ce1588b5700fa 0x197c32a842b1169 0xa06242800e84ef)) (q (w 0xb2e186830b001d 0x190a16eca831441 0x2894247811707ca 0xb440b083168667) (w 0x5a4007433985aa 0xd762cb859913fa 0xd7e20f841d00ed 0x13e21b2c4130151))) (q (q (w 0x188c2b8844d07ee 0x3b400784830a72 0xb4416a833902c2 0x3b40fe835e81db) (w 0xd9416a40ed8562 0x3b4135826d042e 0x13e41ea83bc81db 0x107420d836589e6)) (q (w 0x7ec168824b06cf 0x13da076c0ed0102 0x1d32125c4f307f6 0xb21b7c25b1402) (w 0x23dc008402d80fe 0x4615b8a51011e 0xe262938529001d 0xe361fe8167001d)))) (q (q (q (w 0x8a21cdc2bd1395 0x8142a9439f8802 0xf564fc800e8773 0x10f21ebc4fd0f41) (w 0x28d435f43e19482 0x10463dd87d70f56 0x20f220fc1690b31 0x108600782290a66)) (q (w 0x1e7a178c2f10f7d 0x108e3cb879b11d2 0xea222c2ed06dd 0x176c474403b9712) (w 0x11d61b089510d1a 0x11ee1b0866511d1 0xbc1c183fd126d 0x14d44f081690452))) (q (q (w 0xddc49b43fd95b6 0x14ec007447d9712 0x27d41b3447f8a72 0x120c3b4448986be) (w 0x5cc41485ec891b 0x20e041849482e7 0x75224ac30d001d 0xaec40141d5857e)) (q (w 0x125e227828a857f 0xe52252c45d127d 0x248c1af44b788b2 0x23041af44bb86e2) (w 0x10aa260c2b701ce 0x2aa204ec879013a 0xca419383ef02ea 0xc9454e899311e6))))) (q (q (q (q (w 0x1b243678681131e 0x12640d382970b06 0x131622e857a87df 0x56226bc0c51665) (w 0x4e20acc04d01ca 0x27440644e3809a 0x106420b807689d7 0x1eec56787848833)) (q (w 0x13be1768ace89db 0x10f447480d30f05 0x9a069c9cf124e 0x122201cc03912c2) (w 0x13fe22684850906 0x11361b684550899 0x4b2077c01501dd 0x5c0964015802a))) (q (q (w 0x25e04b8076802f 0x1da055c0ab00ed 0x4a403b40b18162 0x2f605e80768253) (w 0x1da074c0e900ed 0x47c03b41238246 0x1de0608076823f 0x4fa060c53509e1)) (q (w 0x148c397412d8386 0x6e609181b8827f 0x402083c535020d 0x840f441018942) (w 0x34e21c80d28043 0x11ea0b9c0b702e5 0x6ec20c41e98932 0x140e20987bc88f7)))) (q (q (q (w 0x2482289cbc31745 0x17e2293c483090a 0x45c1f2840b0c9a 0x26c0998a25091e) (w 0xd2c1a6846b08d2 0x18ac33c842b0852 0x1b2436186cd0caa 0x1b41d741338f76)) (q (w 0x11ac23480bb022e 0x29d447e87c680db 0x19cc36a8827099e 0x17d431e806d0cc6) (w 0x24445938ad10b86 0x1d6c50983470266 0x10ac213837f0dee 0x84c55940bb8852))) (q (q (w 0x160c2bf83c707ca 0x1b2450a8469091e 0x21e432a862b0ce6 0xf43e080bb0ca2) (w 0x26841bf86f70eb6 0x2e9429340bb8852 0x16642348b81074a 0x216431589030a4a)) (q (w 0x13ec27e86510f86 0xd2c3e08a070852 0x1efc3dd859f0f72 0x2dc2e3413382a6) (w 0x1aa4509842b0392 0x72615186550c02 0x72433a86c9104d 0xac43c087a7034e))))))) (q (q (q (q (q (q (w 0x1bdc3ad872d057a 0x1f0415d87950932 0x13742bb440b8f76 0x4ce099840b0b3e) (w 0x23fc37b875b0ec9 0x1f043dd81330f8e 0x1e9c15b85c88817 0x1ef44c387b90816)) (q (w 0x1e9a205c7c10f76 0x4620581330022 0x282c4b584dd0f71 0x4447f86d70caa) (w 0x4cc3e387bb0816 0x19d432a80ba8023 0x443c081770922 0x463dd81530f7e))) (q (q (w 0xa5c30b40bb8826 0x69c3e3812b0e1a 0x7a2099c7c10f4e 0x12dc3dc88e51586) (w 0x1f1c3e080110562 0x2de4205c0bb0f7a 0xd6c23944cf8f8e 0x133c32f898f0882)) (q (w 0x1bdc3ad83610d16 0x102c3d387c10932 0xd6e05d87bd0f8e 0x1ef40d58b770f01) (w 0xf6c47941ab8f4e 0x4cc0d080d701aa 0x1d6c30a898f034a 0x69c3de87c70dee)))) (q (q (q (w 0x1e5426787c10f4e 0x441ad87b90356 0x2ee20580bb0f8e 0x140c06bc65b11d1) (w 0x1ee43e0878102ee 0x196405d8011147a 0x4605d80110b3e 0x3ba05dc59f16b5)) (q (w 0xa34429813382ca 0x21820d5c2b10376 0xac4146885302ca 0x4601e801086b7) (w 0x21ba02dc05b07f9 0xf2c0e343db8a36 0x5a0e3c48f0922 0x52056c0ad02be))) (q (q (w 0x153a056c0ad02be 0x1e320afc4d3081a 0xf5c15183fd89fa 0x2cc4ef87dc8817) (w 0x1f72220c26f09ae 0x221c111884f127a 0x234443c84410322 0x1f9c1b084bd0d0e)) (q (w 0x251c5608197033e 0x261c3f342238fea 0x23943f344419352 0x11042cf871d0272) (w 0x2b72220c4fd0fea 0x776062845d03ba 0x88c17584410fba 0x142e4804d0fa2))))) (q (q (q (q (w 0xa9414b88470e7a 0xf5c205829509fa 0x102e27e87d08447 0x1f9a220c4fd0fb9) (w 0x141c2e8447389fa 0x1c3c34b44cf89fa 0x55c50d84fd0a0e 0x3cc2c788c3099e)) (q (w 0x159435888730b16 0x1a4450a840914da 0x1aec46188730cf2 0xd7a0abc5650d62) (w 0x63c0744503900e 0x3a61ba837701d6 0x120c7c12d02a5 0xfd41b943758562))) (q (q (w 0x1c0444f854f0622 0x13442cf86a10a56 0x146e27e87f486e7 0x6c40d9838f0aa5) (w 0x59400781f1047a 0x26c42698a1f1126 0x6c627d82ad036a 0x1c720d9c4d30975)) (q (w 0x14ac065847303ca 0x6cc26984c70a1e 0xe3e0658a1683cb 0xd641c78375108d) (w 0x11cc0d8822303ca 0x235442341e58366 0x11cc0d8822306ea 0xe3e1ac840b0366)))) (q (q (q (w 0x8ce0f882330999 0xbac18888b10e39 0x7940d88223051e 0x1c720f2c375108e) (w 0xbac1888287048e 0x91c0dc80be848f 0x7942b586b110e6 0x6c41118375108e)) (q (w 0x3a0dcc4d31246 0xe3c0dc81f103de 0x234a0dcc40b09a6 0x211c28781b10446) (w 0x134c263852b0e3a 0x102c0dc837506d6 0x7962c485a08373 0x85410f8ac5149d))) (q (q (w 0x22640f2871d040a 0x211c11185650d66 0x57c206855306ea 0x6c40dc80810a5a) (w 0x57e27d840b09a6 0x6c629688a90445 0x1c7428789a5108d 0x133a0dcc3750a56)) (q (w 0x6d426641e581e6 0xdd42d041ef89aa 0x120c2c7871c843f 0x24dc1af4247801e) (w 0x2fc2b142878372 0x1344423438f8446 0x1324266c4d5071e 0x6f60dc81bd060a)))))) (q (q (q (q (q (w 0x292293c1b90991 0xdfc29381b5043e 0x3c18881b902be 0x13341438377037a) (w 0xddc0de800f060e 0x28741af41bd850e 0x13360de80eb043f 0x211a09ac135099d)) (q (w 0x3a414a84d11162 0x13344de8293051a 0x4d2266c1bd050e 0x3f454983cb11ae) (w 0x244c43988cb070e 0x3ec35c86b10d76 0x211c1eb80410ac6 0xa5426884d507fa))) (q (q (w 0x8ac06580e901ce 0x26f40078293051a 0xa1c1bb835902be 0xe1a074c4cd037a) (w 0x3ee02081cf1636 0x244c07d819707f9 0x211c2b186b91146 0x67c147829509f6)) (q (w 0x57c1ba80eb0526 0xf5c26183590372 0x3a40758293036a 0x1462074c287037a) (w 0x1c742ce82750896 0x3a60dc81bd01d2 0xa3c11180cb12d9 0x25fc1fe82af1616)))) (q (q (q (w 0xdcc0748473108e 0x6c452540eb89f6 0xdcc423838f03de 0xc441878309001e) (w 0x11cc0dc84fb01d6 0x6e445440eb81d2 0xdd40ab884681f7 0x1c740af80fb0446)) (q (w 0x3a6074847301d6 0x29b4282830303c9 0x230c4398679142a 0x158a075c6b10d76) (w 0xb6457f40fb8446 0x293c2c1846b061a 0x23fc38e801b059a 0x21cc35986631132))) (q (q (w 0x1c7209ac5690d62 0x4d439e40eb81d6 0x2fc2b4413581d2 0x11b205fc0e90e7a) (w 0xd24267810f07ca 0x11a20abc5050456 0xddc201815f874a 0xc6c0ab800f048e)) (q (w 0x123c248840502e2 0x19e435888730cc6 0xb6409a81f10d76 0x1acc44c858305c6) (w 0xb34074873d0ad2 0xb7209ac0bf0036 0x10f4248846b0002 0x84c171813508e6))))) (q (q (q (q (w 0x6c16685830d22 0x1acc33188990a0a 0x1aec33c86b110b2 0xb0c074873d0ad2) (w 0x1cf42b480eb017e 0xaf4262400181d2 0x401e8846817f 0x2cda074c51b0003)) (q (w 0x53c05085c3058a 0x124434886a508d6 0x3ae331843d13ca 0x3aa09ac4830501) (w 0x216433c85830426 0x1acc35886bb1132 0x1320a7c56101d7 0xff422081dd021a))) (q (q (w 0x35c32e817711c2 0xd841bf82b10876 0x26fc38e410d81d2 0x1b5c4a888ff07ae) (w 0x10ec330865f106e 0x3a41b08001128e 0xff2086c10d0e7a 0x88c0268139085a)) (q (w 0xdfc158828b07ae 0x12420abc10d08e6 0xff40bb82b101be 0x11cc22784570882) (w 0x1c7206fc157021a 0x5642cf844102da 0xdfc22b828b0af2 0x37c39e810d08e6)))) (q (q (q (w 0x168c4898b1482af 0x10a412e825f0cae 0x1d0c3b885c302db 0x13f4283834b1036) (w 0x5b60b688168363 0x141422081730361 0x1cf414c80e91236 0xff41eb804101be)) (q (w 0x123401c415782ae 0x55a01cc59f0a82 0x434239828b0826 0x1c7436a88fe8363) (w 0x55c15d89bf11c2 0x11cc0d8844f0882 0x37e06f873d021a 0x12e2086c2af1279))) (q (q (w 0x211a0abc4bd046a 0x11020d8c0df12fe 0x1a440d8809d14be 0x1aec075867908e6) (w 0x246c28285610d66 0x406f8847128e 0x133a0d8c01b059a 0x226428281b9964e)) (q (w 0x1ae441b83db0d66 0x21cc5b38001128e 0x3a40d8871d0d62 0x158435888730c12) (w 0x6c438e80df108e 0x6c6171889c81bf 0x141447e86090371 0x21cc5b386b31132)))))))) (q (q (q (q (q (q (w 0x3a607485610d62 0x110423981ed0ac1 0x11c270845b08aa 0x25fc1fe80df0816) (w 0x3841b483a08373 0x99c007828f081a 0x11c270892503c2 0x92452741bd8572)) (q (w 0x1acc44c86630b06 0x102c0de873d0ad2 0xb344bf83fd01be 0x6e4074871d0036) (w 0x10341b683a0837b 0xc2c075800f08e6 0x141439e83130ad2 0x138400089471236))) (q (q (w 0x37c2058047032a 0x25fc1fe82b90372 0x3a438e801b059a 0xdb421d8472832b) (w 0x1b241d0865f06b2 0xc2401d8a4f081a 0x11c2708195124a 0xff415c80df0816)) (q (w 0x6e4074871d12fe 0x3ac1ef403b837a 0xb344a3891b0a0a 0x3ec074871d0036) (w 0x133a074c0010076 0x1414033806900d6 0x2740748440832b 0xec07d86b31236)))) (q (q (q (w 0xee4bf8501032a 0x231c39e88eb08e5 0x37c20584dd11f2 0x3a601d88470b3e) (w 0x19cc07dc2b111c1 0x5dc5bb84910e7a 0x1c7401d884708e6 0x1a6c338419581d2)) (q (w 0x5dc24881b9920a 0x3a438e800109ba 0xec423819508a6 0x6e2074c0df0816) (w 0xec42384dd0002 0x1c7424880df0816 0xec4238459147a 0x11040bb80df0816))) (q (q (w 0x13744ab400181d2 0x102c0cac45f01d3 0x211c00083fd01be 0x77206fc03b0003) (w 0x15ec2e484df009a 0x5620dcc45d056e 0x6f60dc845d0afa 0xbfc3d6880902b1)) (q (w 0x6f42cf87b70a22 0x1ecc24d80cd0f62 0x65415e81b90f52 0x6e624a859a819b) (w 0x104c3d641bd8a62 0x2ac4668b5483c3 0xdba0f2c6e11676 0x4ec05641ed8932))))) (q (q (q (q (w 0x2cc16c801c83df 0x772111c42b0b06 0x1d4420c41dd857a 0xc14007422b8576) (w 0xef211ac2d1060e 0x91e27984f707f6 0x10640fe882504ad 0xac40d581e48493)) (q (w 0x5b42828a848357 0x5dc15180fc82db 0x3ee07d87e083cb 0x1d54503849902d9) (w 0x1f543bc87170e96 0x4b43fc81730fc2 0x1f843ea80410f6e 0x104c3d287910546))) (q (q (w 0x3ee07d897a82db 0x5b6209879102da 0x109c0b684c10205 0x1b242f2858282e7) (w 0x25ac32a82bd0503 0x5b40b987f90932 0x3943f041738faa 0x396026816d02e6)) (q (w 0x1fe20b6c04d03b9 0x1fac3bc871709d6 0x1f541ba81738fc2 0xa1e0b680f501ca) (w 0x3943ea812d02e5 0x5ce143815901ea 0x1f543f580d70ff1 0x3940b9879102ee)))) (q (q (q (w 0x34405340e5807a 0x23844bd879082e7 0x12dc1ca87e108be 0xfa4143c0e50562) (w 0x3a2162c0e5032a 0xb6407640e988a6 0x1b2448885830ffa 0x1f8422280110392)) (q (w 0x1e443bc87170e96 0x69c14b82c501d2 0x126414387b70f4a 0xb12072c0e50ff2) (w 0x39601e80e50826 0x3a65608173114d 0x69428e82f91191 0x7260cf8ac682e7))) (q (q (w 0xa3a123c019048d 0x1a8a143cbb3170e 0x2942130c49f04c2 0x2052162c08f0916) (w 0xa02166c7470e26 0x1fe44b584990caa 0x39415d87e1025a 0x3ec1f442818faa)) (q (w 0xa04229845f0f22 0x109c06b85b681f7 0x5dc3fc84590faa 0xa0607d845d0f22) (w 0x116422e804b0455 0x39414084d901f6 0x2dc2025c0e50516 0x12b42c0819105b2)))))) (q (q (q (q (w 0x172a072c67d0d86 0x160c2bf82e30a0a 0x277c269875e81f7 0x3fc3a780c50ec6) (w 0x1acc35d88791196 0x2cc04380890ace 0x158c45f832e8457 0xa2e13882d90503)) (q (w 0x228c53981910456 0x1dd2115c5630d72 0x8ae11582dd89a2 0x8ae11582a505b9) (w 0x154409b82390409 0x67c55e413789e6 0x158c35c88a3039e 0x158c4348a728473))) (q (q (w 0x21c115823885bb 0x22c01e8775054a 0x8e607f874e8457 0x271a145c2a50515) (w 0xb6419742ff81be 0x24e413d8aee8607 0xc0c13582af0eae 0xc940e780ff0e9e)) (q (w 0x1aec35e88a31196 0x22424d85610d72 0x8ac2e8808b010e 0x14c034804f00ce) (w 0xa2c059805100d6 0xf43ba427b854a 0x23444cb427b84f6 0x1d3a181c6350517)))) (q (q (w 0xe1c3af86c70546 0x23426583590606 0x64411585d1010e 0x1a4035804f04f6) (w 0xa54028805300ce 0x22c04381cb033e 0x1a420e5c27b0322 0x13440e586050cf2)) (w 0x29cc14585fe8397 0x1a402780670ba2 0x72c028806b00a6 0x72e115827b0322))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15704457325),(2,16711999672),(3,252562438029986282804158283780),(4,113261375897703),(5,34088887451680),(6,15906611389),(7,13825851550),(8,16711630906),(9,1053942378564239447),(10,981874339568910491),(11,981891931754954907),(13,2089179),(14,136901815623828),(15,103063877943512639090294824),(16,1541626556400713137611967782060038),(19,136903023509662),(20,229254751510547),(21,1441184869865873447),(22,139651869827254),(23,1153061706232447158),(28,9408960992109137412199),(29,15704465517),(30,2040039),(31,1148531167496429742),(33,69825901289551),(34,145140366901257),(36,11275534473),(37,17047691390),(38,13423149193),(42,153941828894725),(44,15089778950057228369924),(45,1153061708111863994),(46,117109331099801),(50,13691617436),(54,57495804711097038603153551940879876117),(55,8458710629299513060345821039558662),(56,69826370846780),(57,1153061707239088311),(58,69521056876091378421235864),(59,117111008805013),(60,1794210),(61,8744815164409612288203),(65,391857151737593881),(66,1720571878760570927),(71,118209782268057),(72,136903896236219),(73,1148520721666203814),(74,1071986469458370723),(75,13020446739),(76,10256777044239291965461),(78,1878047775468421124),(79,188022327042067),(82,77380034150463729598578856),(83,7822248241954135670935),(84,116558635663509),(85,13020446869),(86,119857237680279),(87,1004420377399976102),(88,13020446875),(92,1243008891927830546),(93,140204444147881),(94,106663500783765),(95,136904768659609),(96,1148547663124029642),(100,93700237360177263883894871),(102,1121524964371144758),(103,119860593524939),(104,954864287280816280),(105,12618608884295006355543),(107,56630687899680),(108,10256632915856673923090),(109,140203504943294),(110,140203236335782),(111,1917037),(112,873798943896707223),(114,1855619947016585314),(116,75263454546283015527792792),(117,113945280330289665498775556),(118,75264303209102596143120536),(119,963859941059395735),(120,9408897950512796254391),(121,25636626479),(124,193529751208042),(125,1824166759247249412),(128,13355929156956256428111),(129,1144051210053648566),(131,77077692015109374010048670),(134,117110606323865),(136,15121510078609214046209153087049875460),(140,1117009269243183173),(142,11006844949),(143,873801142919995547),(145,873801142920011931),(146,15704998009),(148,986394983572717723),(149,139650460467263),(150,139654688727252),(153,963875334557728919),(154,140202699579566),(155,9445804952208749166760),(156,1121514516997415048),(159,129208120066204),(160,1477298338944311313),(162,13208945173718406455337),(163,1720491618102927444),(164,3121499),(166,14362288135),(167,36574027874953398317580292),(168,210015244001311),(169,136904634491092),(171,1612345298024710191),(172,9187437925391364587673),(175,23221330011),(181,130857655820461),(182,1121513418626760857),(183,23622574105),(185,69825900961833),(188,124834799207891880714362903),(189,8744716069821761413304),(190,9372063011360159899774),(191,8633932013241286017178),(194,193134968324319696343904960528),(199,139654688628948),(201,140203236450505),(202,16711753881),(203,118210252169369),(205,572015983461064726),(206,94569275629730),(208,1396185707164540963),(210,1612358492499599401),(212,1071985916615540892),(213,75264155630659600710434968),(216,8120631325),(217,127008023060663),(219,1148518522038804630),(220,9445881505703886545070),(222,9445881515050809122990),(223,819750800968704162),(224,1035923583082487970),(225,16711999657),(227,871542733763391477445872893956),(228,75263528319747959647543335),(229,136904700141585),(233,391845606865444884),(234,1153058409308037273),(237,8597223169929810075810),(238,136903493099656),(239,130857387548873),(240,117110202875958),(241,1121514518205628585),(242,1261030437330010120),(244,56630687899686),(245,68623626614880074489694202843078115332),(246,3800308534800416170022),(247,119857170538645),(248,16040911006),(255,9445881496906518421662),(258,97318457409704),(259,1441184319506030617),(260,9187307311652630519911),(261,1369127825113989160),(262,1441211808303480877),(267,11476992165),(269,1044962119492493481),(270,11879686292),(271,1040449724174753942),(272,9445804950007913496744),(273,1711554792089116757),(274,130303403532450),(275,119860593516741),(276,122609909481630),(278,113812272791734),(279,69822948245529),(281,8560329694978141315230),(282,927844889882189994),(284,84630415435441622594232328),(285,129208119910569),(287,9445795942808658739368),(289,66527366266918),(291,8707921668563799457955),(292,8781708642108717629594),(293,129758144356522),(294,1144014369366941753),(295,1531360226975875092),(296,1441185969377484841),(297,1071986469458550989),(298,7248502858),(299,1058449279075770522),(300,1058473471284715696),(304,27716444195),(306,1153058408234557609),(307,104465886863513),(313,9187514477238241476767),(315,15533194455639710564372),(316,1121523864993988761),(317,127004599197713),(318,5704851515),(319,483353),(320,66524480471057),(323,8523323608043005337753),(336,819747501359702073),(341,7181344841),(351,136900540391572),(354,69521167556555820678529177),(355,193528409030742),(356,981884782848458815),(357,140201558532283),(358,5030334710891531416292169246457872),(366,544966343989166097),(367,7707630109734470919033465816006660),(375,1144017671660322879),(376,981886981871714367),(382,104466155413652),(383,128650981113912),(384,9372022453122037629098),(394,1058450378587398298),(399,2924887),(402,3547457),(407,175925887434769),(409,7139670646746074371406184942100498),(412,9371792768990950310058),(413,579420623296424695309038952507),(414,102266259726501),(415,8781695141207252492488),(420,103366643802266),(423,11953868503918762827842),(424,102266125508775),(425,193529482772582),(426,66527366152242),(427,1035927978377003071),(429,9187442426242279981208),(430,1153061708312985787),(431,1761442),(434,8781708644858772078762),(435,1071985918360535210),(441,1148554810016719031),(442,16711999671),(444,963883583378350274),(445,1720492717614555222),(446,46734143701000),(449,1058468521871622306),(450,569483248557709473859642834972),(452,16040943774),(453,1148531167496462499),(454,122608902586519),(458,136903694819512),(459,1720503715952541823),(461,136901815410841),(463,131406606549150),(476,71939794175222701240975528),(479,1058472919582498986),(488,932356736383549611),(490,9445881501855595815086),(493,13208440770560141156425),(495,14295179350),(496,1540335538514878551),(503,2089276374802657492504469471019012),(511,9408893422719886155930),(515,1477237307928551432),(516,23622950985),(520,579425459516347138765822263321),(524,1745058),(527,1153061708313125023),(528,1148554808540119198),(529,12618608891992795840552),(530,119861130461347),(536,1477298332434505745),(538,188186834760201105790816354310),(549,9408879931715770310831),(550,8191322756459869184150),(552,3088413),(560,128653061865505),(568,93700385132288238238384187),(570,3800470679781305147433),(571,9371999958215322099796),(572,13355938164705535516714),(573,127007888695463),(574,77077802691061419875950755),(575,140203773485214),(576,210032223313953),(579,139652943790294),(580,1071985918360535198),(582,140754602877135),(587,136903627808937),(593,56630687850546),(594,1121523864859648153),(595,229255490068565),(599,126451018399804),(601,23891640325),(603,136903493492920),(605,1044962121573015735),(610,1121523864859771033),(619,117110270623897),(625,9187446932590686437529),(630,7822257240352062160952),(631,32439351566361),(639,77077802709076369751982230),(641,1044962121572991145),(646,15906717853),(649,4650225384835819051416242140555970131907362820),(651,968377284984799384),(672,140204444180655),(676,1121496921052897383),(684,136903694819511),(686,140204444147887),(692,25233924151),(695,572017632728244265),(697,136902687924377),(698,7932928714643200041113),(707,23892107371),(712,127558852665547),(721,14351864145614343290884),(723,14499438098204019703812),(724,127005875314838),(725,14647012050793696116740),(726,14794586003383372529668),(727,14794631044877875544068),(728,15089787958356128956422),(729,3416172),(730,24093122670),(736,25233924137),(737,14315015698961427202052),(738,14499483139698522718212),(739,14610163604140780027908),(740,136902688047257),(741,14942204997467551956996),(742,28253634610),(743,14351918195407746891782),(745,14610172612439680614406),(746,28723396658),(747,1022576859755666032361182724102),(748,9445777927860393476271),(749,3514711),(751,3252501),(753,8523710519),(755,3252503),(759,3449113),(760,18858582072),(762,3186971),(766,188180185631299740482142339076),(768,3449129),(769,127558852731087),(772,25636626463),(775,3514715),(776,1720504262822486143),(778,3449143),(780,3547447),(782,1445712109194633257),(788,25636626491),(789,3383643),(790,3252549),(791,3252551),(793,616563659809352239834249511062),(795,3449161),(797,3514697),(798,3187019),(799,3219787),(803,1747441190875791432),(805,1783469987894755400),(810,3449173),(812,140754200207513),(815,3449175),(817,3416411),(822,3440699),(823,195720318345284),(827,175925820317721),(828,3514721),(831,9445804950007779492016),(832,3449189),(833,140754200363161),(834,544996034964029478),(836,1715931938080702502),(840,2883601),(841,3416427),(842,3481963),(849,27716763698),(850,27985199154),(852,127254089670633742439333892),(853,112162736734356),(858,2891897),(859,59152836567704570843141095777907113990),(864,860289795624386711),(866,7248560178),(879,27716673606),(880,101166345371796),(881,9150404808061968646292),(882,59380205051959),(890,100066833662009),(894,141303016661194),(896,140204444541150),(900,873799494055248023),(904,70730646913600100204798038),(906,1148548761762881719),(909,1040443),(913,1035950524204638402),(915,130857387499718),(917,8523710523),(921,1071985916481134748),(923,140204444541112),(928,1071985916682657955),(932,8523726955),(934,11437260581316170539046),(940,97318457401512),(942,1540361930015563863),(944,14027415752),(946,14130669879057595891716),(949,1153058409308299417),(950,8633977029991340875800),(953,66527701721144),(1024,100066833408057),(1026,1153051261945897136),(1028,136903627448473),(1030,228705331503177),(1031,6912581673),(1032,7248453700),(1033,14462598659850004201478),(1036,59152816240729125887877446376544665606),(1038,1747412050193326098),(1040,3383607),(1045,47834460635204),(1047,170986541858943),(1048,1116992771199557683),(1049,1148548761293119647),(1051,3481959),(1054,140204444598494),(1056,60480320667690),(1058,129208120066218),(1060,1071985917487964323),(1063,1603335349118509092),(1064,3383655),(1065,136901479940246),(1066,188023401275471),(1067,59380205264969),(1068,3383639),(1069,69826169856050),(1070,3137879),(1071,4464364289959383040008),(1072,963877533245440151),(1074,3800470679781103681558),(1077,195719982514212),(1078,855786745417285800),(1081,3383679),(1082,572023677089415223),(1084,3416405),(1086,3121273),(1087,208924256452734),(1091,94569275646117),(1092,27918278712),(1093,66526158291000),(1094,991340),(1095,1153051260939133103),(1096,22817710085),(1098,1153058408234655928),(1099,3416124),(1100,3416445),(1102,8120664120),(1103,140754603008190),(1104,47834460635156),(1105,3481897),(1106,3113019),(1107,136901949841558),(1109,27717001278),(1110,227057674674255),(1111,25301082174),(1112,69827109044280),(1113,3219739),(1114,12618608891993601409108),(1115,6577365069),(1117,860287595661549730),(1122,53881908928571),(1123,140754200223945),(1125,3514649),(1127,1153061707843354831),(1128,3416421),(1130,66526292525112),(1131,210015244394575),(1132,140754200232119),(1133,140754200355032),(1134,8120631328),(1136,27985903701),(1137,69824827408446),(1138,572013783363952702),(1139,1148521271623344282),(1140,188023401275465),(1141,5838921753),(1143,22818750469),(1144,1040505),(1145,196819494158374),(1148,140754200363191),(1149,70730646904592900950057044),(1150,210015244574799),(1151,25636626487),(1152,3440748),(1153,140204444573918),(1154,136904768684215),(1155,119860459299015),(1158,23892639749),(1159,8120868932),(1160,3113067),(1162,208931101540459),(1163,1022656044101540738214270124036),(1164,104465886814358),(1166,23622950981),(1167,8523817022),(1172,140754200109225),(1175,122608164495519),(1177,8121057336),(1179,1071983718196240547),(1180,175926021652497),(1182,117110606332057),(1186,121508719968421),(1187,15705358435),(1188,25502244924),(1193,13691756731),(1194,25502916716),(1196,117110606168217),(1197,126458065084500),(1198,8120655928),(1199,136901815623844),(1204,17181909161),(1205,22817710153),(1206,66526292410390),(1207,463924641648795689),(1210,66526158192660),(1211,3088727),(1212,2883609),(1213,3407897),(1215,991257),(1219,56630687998025),(1223,3449191),(1231,8523817015),(1233,959367887042306196),(1236,140754200223897),(1237,9150544430646875717796),(1238,23622836285),(1243,15906726044),(1245,491552),(1247,17114800297),(1248,25503309884),(1250,3137596),(1252,1765455589385273416),(1254,130305819607204),(1256,66526158331960),(1257,767592345487607844760214749240),(1258,22952861783),(1259,101167352037439),(1265,196819494387719),(1268,7248453705),(1271,12349243453),(1273,53881908805682),(1278,140754602647727),(1279,193518946017349),(1282,1396172513293557801),(1283,59380540809289),(1285,136904768675993),(1287,140204444549336),(1289,22817710157),(1294,1040435979809480854),(1295,1040435979876753577),(1297,66527769042981),(1298,2883615),(1299,1058450378654703779),(1300,210015244607591),(1301,1148547113099706558),(1303,855787295844130979),(1304,60755311598650549368701076),(1307,3121495),(1308,2809916),(1309,208923183112362),(1310,140204444393673),(1314,206720401080441),(1315,11437553315291949621270),(1316,69822948122649),(1318,3514448),(1323,1121513418693992617),(1325,970651379149898611544163483654),(1326,12175328514744127152194),(1327,14430150777),(1328,210030344265789),(1330,2883613),(1331,6198790603742216781847),(1332,1612347497383321641),(1334,210030344265807),(1335,886454532439454422123831173156),(1336,136355146301539),(1337,1333096278779002897),(1338,140204444295321),(1339,8120885270),(1342,1477227411921223688),(1344,188023938146383),(1349,9150639029325103300719),(1350,188022326992915),(1351,9408915964910835785879),(1352,8781695141206379913374),(1354,114912791191752),(1355,3416123),(1357,1153058407294886057),(1360,130857723322443),(1361,190221618995229),(1362,2892123),(1367,1441221703706681369),(1370,22951944199),(1371,117661368910023),(1372,130857655943277),(1374,129208187412646),(1375,1612349146651091011),(1376,136901949841574),(1378,1148521271623344298),(1383,34088820342809),(1384,3113005),(1386,1724175665335251888982071854546948),(1389,1153061708111863998),(1391,1751954682080706564),(1392,27985092658),(1393,8523364145386782736542),(1395,8121057340),(1396,25502253115),(1397,12545227168736659046429),(1402,208919961493658),(1403,991292),(1404,1548409),(1409,616566079247609626062098907298),(1412,1144045709810909342),(1424,3113037),(1427,3112989),(1428,188022327074841),(1429,1062978720179380399),(1430,1121499672852316308),(1432,1148547113099509926),(1437,116560581918872),(1439,51512250320768887432064321741725777961),(1445,945889565199456730109604069442),(1447,102815747006615),(1449,1062978718233223331),(1450,954870333856481429),(1451,8486331036854419472534),(1454,102266795696182),(1456,66527030706212),(1459,210015244574767),(1460,1711558089886228571),(1462,188022327336991),(1463,1720563082667417631),(1465,136903493492905),(1467,69824827285529),(1470,96722699483158729915883626),(1471,8633923006041897058458),(1474,927846539149631651),(1478,28253708324),(1480,103365435662484),(1483,1693493109143355513),(1484,13758865594),(1491,1153061707239121071),(1499,13208440770560141221967),(1500,92369178271801),(1501,27985903723),(1502,195719647109197),(1504,7707630109734470919025219478798340),(1505,3416141),(1506,8670956115124821655739),(1509,1058466322647072955),(1511,193530690732152),(1515,208922645839974),(1517,8523817019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457314 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ec0c882a505b9 0x5020e5c1cb0eea 0x3dc3a785c9011e 0x214c13780cb0166) (w 0x67c0d387570562 0x22453981cf0322 0x72c1c2808b010e 0x144035804f00a6)) (q (w 0x18042f7806700d2 0x8d207bc6270c6e 0x6240e080810482 0xe7a0a0c95f1582) (w 0x167c2cd8599125e 0x1d5c17b87790072 0xb6c175875b0282 0x3dc197893905b2))) (q (q (w 0x14c0e58385038a 0x1a4028806b009e 0x62404740f780ce 0x1de44728767058a) (w 0x257c3ad81410612 0x71416c831905b6 0x13c02981cb070a 0x19c034805100d6)) (q (w 0x1d5c151874f052a 0x65c2184141852e 0x18dc192832b05d6 0x5042c186c90d9e) (w 0x1d3c3ab85c90ebe 0x3dc14a82a3052e 0x72c1c2808b0112 0x144035804f00a6)))) (q (q (q (w 0x1d5a07bc06700d2 0xabc11c4141834e 0x232c138826b0166 0x158c14086bb05b2) (w 0x1dd415280870112 0xa94539819101ee 0x1702115c0f70eea 0x3dc3ba88a30d72)) (q (w 0x73c11581408473 0x22c04382a50472 0x13c02981cb070a 0x19c034805100d6) (w 0x1a42043c0f70eea 0x66420c408b8d6a 0x17c407e40f780ba 0x47e08f806481fb))) (q (q (w 0x1d4c04581c30ee9 0x7c4b54141810e 0x1440298087011a 0x78c3a9401f8696) (w 0x6660458775010e 0x1d8c0cc801f0ebd 0x21c3a982bb0826 0x1d7a00fc08b0eea)) (q (w 0x1d4c044857301ae 0xe140458775010e 0x1ac02780530282 0x1d9c033806900a2) (w 0x1d8a0ccc74f003e 0x22643af8a570446 0x19d433980d70caa 0x23404184930eae))))) (q (q (q (q (w 0x1dd404387530112 0x14c0a083850116 0x1a4028806b009e 0x66400f876700ce) (w 0x13e32283ae803f 0x1f403f82350671 0x46c1d9806480a3 0x14e0fe81f50246)) (q (w 0x2d5a033c52509e1 0xac40d58069814e 0x176411e889e80d7 0x25dc55a408389a6) (w 0x126443240878ace 0x22601a8033006e 0x1d1c01a80370485 0xdc2da84be8117))) (q (q (w 0xd7a046c499006a 0x46e04487390c22 0x1b6408d88a50e59 0x1d2c34388371132) (w 0x234288874311e6 0x167c3a58035006e 0xacc2ba408d8116 0xcc0bb80fc8237)) (q (w 0x225403a40fd8062 0x1d2a091c9a90562 0x96c00882f70072 0x9d414e8283050a) (w 0x1c8430c80350066 0x22439c808b1352 0x213c3984033811a 0x225422981910e6a)))) (q (q (q (w 0x1ca415888d90246 0x1ce425a87250066 0x2344347808d0112 0xce04589e30d0e) (w 0x1cc444a8a7d0e69 0xdc01982650576 0x1ce4045808d0062 0x278c346863b0112)) (q (w 0xdc428140338932 0xcc01e873e8113 0x22c0a687468117 0xdf4398408d8872) (w 0xde39a8031006e 0x1ce401b84db0111 0xde019873f011a 0x1cd404589d10e8d))) (q (q (w 0x22c15287468113 0x22601b87250112 0x134c01984bb0e7d 0xcc39f80890e62) (w 0x24ca044c08d0e72 0x217c43c84290952 0xd4018856b0d66 0x1c940448729053e)) (q (w 0x1cd40458747006e 0x2260f88a90806f 0x23639082a701f9 0x53207ec0fd0e41) (w 0x234045874701ce 0x1cfc2d4808b0e8e 0x64426b40338066 0x158c35c88a3039a)))))) (q (q (q (q (q (w 0x22c3a380350062 0xcc39282a5006e 0xa9407e808b0e8e 0x22c3a380330e4a) (w 0x22c04387468063 0xcc20987388067 0xc4394829b006e 0x15fa018c08b0e8e)) (q (w 0xfe41b240338076 0x20c43e2403589f2 0x1e8c4b787b4806f 0x215c3d4403b8f8a) (w 0x22e18880ee810f 0xe7a046c8531582 0x3be2cc82d702c6 0x3f614881330519))) (q (q (w 0x22e148808b0519 0x1fdc24c803b0fed 0x155444782048077 0x2d4c1e982468247) (w 0x506400895c8267 0x2f020a6c68110d5 0x11a4283860f0d9a 0xd8c45b83af04aa)) (q (w 0x66600f80310932 0x10ec415806f0cb9 0x16c432281991142 0x163c51480f30c12) (w 0x1be00f80310086 0x170a0cccb770f05 0x7c2e241cb803e 0x73e00f85c6839b)))) (q (q (q (w 0x172a02cc01f00b1 0x7c2d74223803e 0xc400f85b08457 0x7c01885ce8473) (w 0xc400f85d28487 0xc400f8812848f 0x9ee01885a284cb 0x169a140c0310b55)) (q (w 0xc42d642838062 0x7c01886b6850b 0xc400f84348517 0xc400f81ea853b) (w 0xc400f85d683d7 0xb1600f87648567 0x44216ec03115bd 0x296a088c031003e))) (q (q (w 0xb7a181c031003e 0x245a16fc01f0062 0xc435443058062 0x61600f81848623) (w 0xc4e00f80311031 0x2b5218cc01f0bf9 0x82195c031003e 0x272010c031003e)) (q (w 0xc41f7409d803e 0xc4289432f803e 0x7c0e3434b803e 0x7c16640318062) (w 0x7e00f80fa838f 0x72a07dc2430395 0x6643e5427b84f6 0x32606487e48333))))) (q (q (q (q (w 0xb363f688e90f99 0x10fa027c059009d 0xdc351417982f2 0xdbe06f857e86d3) (w 0x1ec201fc30f007d 0x9921b8c78b11d6 0x268c08443778c7e 0x31415c845b008e)) (q (w 0x3c5d3859a8213 0x624137437d8452 0x20429883b8870b 0xdde1bb83ae870f) (w 0x10620b6c5c902d9 0x254c596438f83fa 0xfd411043a19092 0x2962cf883d014a))) (q (q (w 0x9ce03b827310c1 0x1e7a1d9c62f048d 0x3fa1e5c78b1492 0x5dc15181e50132) (w 0x214442c81788133 0x20403e822881ff 0x59c0b1863282f3 0x1664200855d03fe)) (q (w 0x11d43f141ff8612 0x8f611e867e8453 0x442a081bd0b2d 0xaec470897a837b) (w 0xf5c2b9878887af 0x282c4c387e287d3 0xf5c3c483e90f9a 0x70c3f643d789be)))) (q (q (q (w 0x72447943d787ae 0x19d416c898f003a 0x12444dd87af0022 0x5dc47583610e36) (w 0x131402587ed0f12 0x1f8c26f859f0386 0x1f645b987cd0576 0x1f64209896907ae)) (q (w 0xafc20c41c987ae 0xfa6213812c87af 0x1d04482845f00d5 0x1fbc28782eb05e2) (w 0x28a42c5858f09ba 0x1c1c1f487ed058a 0x1f8c213804b0392 0x261c09687ec85e3))) (q (q (w 0x1f8c17887cd084e 0x9e426e84e285e3 0x275a13cc1c9056e 0xb64172800b110e) (w 0x1d410487ef01da 0x1e2415184270fda 0x1415881c90f3a 0x5dc11780110562)) (q (w 0x12c0e4879d0546 0x1617882790f12 0xcac07a80b9085d 0xa407685df0342) (w 0x440e786550c2a 0xb6c17186d70daa 0xcbc3f788ff05b2 0x203c2b788b70a22))))))) (q (q (q (q (q (q (w 0xb2408187ed0932 0x1ebc0e4879d0e0e 0x6860258427000a 0x40c3f682c511fd) (w 0x12c00287af0e0e 0x160d087e3084e 0x1f8c308885d0599 0x1f64081c4130832)) (q (w 0x686025803d000a 0x14442a4856f0f5d 0x1fba104c1c90f3a 0xf43f682090342) (w 0x2ddc3f141a18096 0x12dc15e84130f12 0x143ec87af0342 0x12dc08141a18096))) (q (q (w 0x8243f781a10562 0x143ec803d0fda 0x29243ce41038096 0x12c08180110392) (w 0x1e2415e816c8207 0x143ec81c90206 0x5400b80bc800b 0xb5402880a90276)) (q (w 0x146136826b042e 0x1f8a081c61d0ced 0x40c008803911d6 0x1a0c47c87890f5e) (w 0x142cf81c90f3a 0x1eba01cc03d0fda 0x6f409a81ff0452 0x7243ce82c313fa)))) (q (q (q (w 0x1fb424c80050b3e 0xe426e87cd007a 0x77413e87d8800b 0xe426e804d0f9a) (w 0xe600280110392 0x4401c827f0f11 0x20c1104005800a 0x91a01cc4d30a56)) (q (w 0x88c30640838bce 0x138420783a28207 0xc34298837c82db 0x2620d0c59b0b2e) (w 0x20e02082070106 0xc2447381ef114d 0xb6416d801d0022 0x26609e80ac803b))) (q (q (w 0x227a0dec1790b39 0x112411941c98b3e 0x72441e848d090a 0x167c268852b11b6) (w 0x79602081e483df 0x14ac38081790149 0x86406784f6840f 0x6a417489cd0a72)) (q (w 0x257c13781431732 0x6240e040cf8036 0x6a626e81588287 0x191a104c4df0949) (w 0x1c2210cc8d70486 0x3cc132422386b6 0x5dc04e42298c12 0x19e4448822f8922))))) (q (q (q (q (w 0x1b5c36a86db0caa 0x7d40548b2c8467 0x184417582ef05a6 0xb641b782330b1e) (w 0x2a6213804b0b06 0x2a2028c2bd00a1 0x86424940a9832a 0x45c02b8131032b)) (q (w 0x9942e688b30146 0xd5c1f681550932 0x163c079846908d6 0x21cc31586790b16) (w 0x2a436486c30d9a 0x54c002837f0022 0x1c6c1f4804b084e 0x202402840578096))) (q (q (w 0x25e416287830f96 0x19544b586fb0f9e 0xb6436d86790dae 0x1b5444c84670b06) (w 0x1c6c008812d084e 0x63a054c4270096 0x2a4002412d884e 0x23fc3d440a9825a)) (q (w 0x1b2424084908263 0x25ac43c86550ce6 0x15c054804b0262 0x299404d80b880af) (w 0x19e4215846b12f2 0x1b0c36686550c56 0x160c2ef80a98d92 0x1244536831b048e)))) (q (q (q (w 0x3cc30488e10ce6 0x1415882330b1e 0x15e02b804b025a 0x1ce2cf81ff00e5) (w 0xf5208dc11b06bd 0x167c02b855d091a 0x167c46c412d80ae 0x6c00e413180ae)) (q (w 0x1cc4528010803b 0x15c4b586550d92 0x2a8c182881c82a7 0x9dc3158261151a) (w 0xd8c2c186c90d86 0x126444b865d0876 0x1421380730022 0x1f3c07a80570036))) (q (q (w 0x54c37d812d0f96 0x15c00e813108be 0x118c54d80e8803b 0x4b400e84270262) (w 0x50c045806a81d3 0x4c42318a9b00ea 0xc3c096801d084e 0x167c158805701d2)) (q (w 0xe4231401d80ae 0x167c2688a0f0176 0x123c202801d00ae 0xe621386cd0cf2) (w 0xe42bf84fb06e5 0xd7a01cc01d00ae 0xfc10f406b88fa 0x1672045c53d151e)))))) (q (q (q (q (q (w 0x7401c808b00d6 0x112c09a406b80ae 0x15c01c806b0117 0xfc1434039803a) (w 0xe415b873680d7 0x81a00ec057003a 0x15c2688a0f08ae 0x15c2cf81d50ed6)) (q (w 0x2ee21288ba8073 0x6f42648425037d 0x7bc02b40e98036 0x3a405d84c8825b) (w 0x1df205dc01b0a6a 0x26c48e80130626 0x11ac163897914ca 0x18ac33c842b0852))) (q (q (w 0x1b0c36686810caa 0x1405d836f0d92 0x4b400e80570036 0x13440e18039084e) (w 0x123409a81b88027 0x26e2cf803993fa 0x26ea05dc4ef0ef9 0x743bf8b5d02ee)) (q (w 0x37c372808681d3 0x44009801d128e 0x7b2096c0570136 0x2b3c3c54131834e) (w 0xbac07480bb0262 0x4b429286f50b32 0x7404d89a90022 0x15c4df859f0026)))) (q (q (q (w 0x2ae44f487ce8177 0x18ac2928469074a 0x25ac15586510fea 0x15c00d80050f9e) (w 0x85409140e98026 0x16644df84f5100a 0xfd41fc859f0a4a 0x9dc480412d9206)) (q (w 0x10941c183a10166 0x4b427d850b0a12 0x16640b4842107f2 0x6c21389030a4a) (w 0x2ec02b859f0026 0x1b244aa8b7e825b 0x2cc0558277002e 0x1db2055c01b084e))) (q (q (w 0x1614366867912f2 0x2cb413782d9057a 0x1434055819d01be 0x3a44df80130246) (w 0xfd40b4812d01be 0x167c0d0859506ba 0xdba055c0bb00ae 0x48e21382770d92)) (q (w 0x1aac10e82250aa9 0x2ac03181230166 0xfd409689bf0026 0x167c0d0859506ba) (w 0x109c21280bb00ae 0x2ae05d80570036 0xe7c0b1842502fd 0x6844fe80ab0b32))))) (q (q (q (q (w 0x15c2cf801b084e 0xa2a055c12d0176 0x2ef42158a8d1546 0x19442ed860f0f2e) (w 0x1a8c2ea83610cfa 0xcec12d89f30946 0x2ac008412381be 0x251c06f80870246)) (q (w 0x6c00280e9025a 0x740098057137e 0x103411040878176 0x68426e8421073e) (w 0x2312055c59f13fa 0x11c406489d30942 0x2ee33686f50c2a 0x167c017841f0841))) (q (q (w 0x2ec4818525005f 0x26fc009801d0022 0x167c04388c714ea 0x1c8c1ce401d80ae) (w 0x149410083dd0032 0x1664077840f047e 0x24bc0b4895305ca 0x740d089fd0156)) (q (w 0x29d426e88c70092 0x15c2cf89bf010e 0xe945a940138026 0x13cc3ac8554803b) (w 0x11a41b183768093 0x1b7c0d28bb71652 0x126442888590c56 0x21e140864080af)))) (q (q (q (w 0x1f6a055c1751375 0x1f5a05dc0130cb2 0x198c5b440c9832e 0x28f43d540e99132) (w 0x4c3d540ef8026 0x48a05fc0bf0247 0x2fc09181a90412 0x197c5b980d2817f)) (q (w 0x48c3d684910cea 0x4b605f877f02ee 0x70c09684970245 0x50e3a08418825b) (w 0x2edc590860901f5 0xb8c4c7889910e6 0x26ec33a86730ce2 0x104c3d684990922))) (q (q (w 0x1bcc407817302ee 0x4b43c980bf0efe 0x4b6091803d0f62 0x5dc3d480d703c1) (w 0x48c05f877f01de 0x4b43db803d0f62 0x35e43e836e817f 0x1e22077c8d507bd)) (q (w 0x264168412392fe 0x54e17a8264825b 0x12420aac8fd0695 0x226433c85830642) (w 0x1fc42b086b30d76 0x158c3f84169800a 0x14140e64173800a 0x6861ec8252831f)))))))) (q (q (q (q (q (q (q (w 0x3c1d883d1023d 0x14e0fd81f500a6 0x8d404cc09905ad 0x69606f8ae8823f) (w 0x3020d3c52b0e29 0x13ec0788b3107ee 0x22644a48ae90fde 0x5a416d81730d66)) (q (w 0x1efa078c1a70f7e 0x1fc444481a7152e 0x6d43ce82a5000a 0x3c600287f101e2) (w 0x143f8816912b9 0x32c48c878882e7 0x21643f1843d12fe 0x22c0b485650d62))) (q (q (w 0xc2400287f101e2 0xffa045c1730f7e 0x151c2c840f182c6 0xe2c01a84f3119e) (w 0x643a0884903fa 0x74c1ef41a98a6a 0x143f880c50f12 0x1efc04587af0166)) (q (w 0x21d43f841b58352 0x1fc44b683de8373 0x32c1468295000a 0x1d020deca1d0376) (w 0x6e43df41c38a46 0x6f43d780050386 0x6f43d7829b0fe6 0x1fc20dcc0050fe2)))) (q (q (q (w 0x29da0dec0050536 0x70e14883df0196 0xa540de87af0376 0x1fcc45880050fe2) (w 0x6e417580050fe2 0x1d340d487be8373 0xa7c2b586b11042 0x2cc40cf81af0f3a)) (q (w 0x22c3d780050fe2 0xe4421b41a98372 0xf4c0c684c9036a 0x241c1b28379044e) (w 0x6e429a801907ee 0x1fc40de80ee835f 0xd6404587af000a 0x3be0dc82eb0352))) (q (q (w 0x132409a81af0df9 0xd40c681f91662 0x14d40778a2b15b6 0xd52077c0190372) (w 0x1fb400287f102d2 0xa4c3d7825b01de 0x3bc3f6800902ce 0x6401a818d03f2)) (q (w 0x121a004c7410f7e 0x5a43b941678826 0x13ec3df80050fe2 0x1d0400483f909e2) (w 0x2429281668013 0x59e09e80148013 0x6a6513831502c6 0x163c30882df0f7d))))) (q (q (q (q (w 0x1c1c3f98bc311fa 0x1ac443986b31132 0x3bc3f681690ac6 0x36c077c0050fe2) (w 0x14e451d40098012 0x3bc00481fd0716 0x1efa004c6b31132 0x143f8800912ba)) (q (w 0x1fc40b4856502d2 0x1acc44c836f000a 0x143f881690aca 0x21e04383ac8013) (w 0x2e42004c0090831 0xc8c0e840db818a 0x1164b58491008a 0x1414570802112e9))) (q (q (w 0x10aa010c8990afe 0xd1c01080030172 0x14140e785df10f2 0x15fc170870705c6) (w 0x1fc42b286b31132 0x10a407a8169000a 0x5a42b286b310f2 0xe00287f10fb2)) (q (w 0x2db419440218012 0x8c434240ef82e2 0x2bac0e582430056 0xf82015c327041a) (w 0x2154077802b05d6 0x143f88a130e0e 0x3ea015c08b0fda 0xf8c0b881750462)))) (q (q (q (w 0x1a141948327041a 0x65c0cf82eb007e 0x1fb401587e3011e 0x284c383808b055e) (w 0x243a015c0050fe2 0x9742838a650656 0x1a9401587af0052 0x21e401087f30e0e)) (q (w 0x19e435888590d66 0x158435e83250d76 0x2400287f10fb2 0x158435984a702d2) (w 0x143f880090fb2 0x143f8802115ce 0x8600287f10246 0x1f8a001c0030b05))) (q (q (w 0xbac0cb8a1f059a 0x216400181090b1e 0x1acc358889910e6 0x143f881690aca) (w 0x1fba014c2af0042 0x31448a86e10c22 0x5cc3df80210006 0x1acc44c88d1055e)) (q (w 0x1fc42e086b110e6 0xe014879d000a 0x1fc401088af0ad1 0xc3d782c9000a) (w 0xa9c46e40038042 0x1e240bb80050fe2 0xf9c01840038006 0x2722002c48f0876)))))) (q (q (q (q (q (w 0x3445ab4021839a 0x85c56240298522 0xeac1d3827a8057 0x34602587fe8117) (w 0x322077c0110f89 0xa3c3c280cb087a 0x163c24882eb02ee 0x1b3432f88730cf2)) (q (w 0x8a2064c6c90d86 0x172445a40fb91fa 0x12440bb87851012 0x1b5c36d865f0cf2) (w 0x2b4417181cd01f6 0x12c0648b210b06 0x1bfc15a80730fb6 0x1d22064c3750026))) (q (q (w 0x1f7401e80fb88ee 0x1ca091c0130096 0x48c039c3090392 0xa404a80a68247) (w 0x236427185470a86 0xac40918395120a 0xa2053c0c9007a 0xf40538457088e)) (q (w 0x2732053c0c90562 0x5ac278819d0a12 0x38c07083430712 0x29c21280c916ae) (w 0xf415b80910246 0x29c06481aa81c3 0xac403440e381c2 0x24405384250192)))) (q (q (q (w 0x229a034c0e301c2 0xe3c1258b85023e 0x5ea053c0690832 0x29c064c50912a6) (w 0xd4a053c0690562 0x1b3443986791452 0x3e402589110d86 0x33406f85b30ce6)) (q (w 0xdd40348275014e 0x63404c8a2e814f 0x105403980a68133 0x11fc584406980d2) (w 0x27040af8b5280e7 0x163436a88990cc6 0x143c039830d0096 0x95c16c82e70492))) (q (q (w 0xc17580690832 0xc2c01340a7882a 0x340994027861a 0x240c016400d83fa) (w 0x1a40398365006a 0xb3c20a841702c2 0x1ce0a18035814e 0x10dc13485430af5)) (q (w 0x1fc113800d00e6 0x2d4c513813d002a 0xd420c8315082a 0x132c06982c6801b) (w 0xde415f826f110e 0x117421985710ada 0x197c339800d08b2 0xe94237866b0cc6))))) (q (q (q (q (w 0x43c20b806916a6 0xc5409e801500fe 0xb9420984150012 0x3601a8419144e) (w 0x1604361862b08d5 0x43c16c800d09f6 0x289c20a8009062a 0x11ba006c0350832)) (q (w 0x226433189c1003a 0x166c025858b0daa 0x6a4039850f001a 0xc54513810f05b2) (w 0x105400480350832 0x3658184c68013 0xcca00ac539004d 0x3b200ec335078a))) (q (q (w 0xd6004809100a2 0x2024028c9790f09 0xb6436d8679006a 0x23fc36a88990b06) (w 0x2403480bf0096 0xfac22140358026 0x45c19880d5075e 0x18f4136814b017a)) (q (w 0x72c15e83170bea 0xf1c3c282d30692 0x11ac23488eb021e 0xb8c01a84250fae) (w 0x198c2c182d905c2 0x1b5c36a865f1132 0xb0c02585e311fe 0xc2738069017e)))) (q (q (q (w 0x4c00486ff0122 0x15fc27d8066806b 0x164c4944073806a 0x34201822504ee) (w 0x5403281a109e2 0xb4c1a481f5004e 0x18ac235810f05aa 0xd0c03986c90d86)) (q (w 0x9ac05980bd0682 0xd4001839b04da 0x23ac3c282bd084a 0x24403480bf0fae) (w 0x19a006c0090026 0xe941738035136e 0x160c361862b08d2 0x244001800d05b2))) (q (q (w 0x2601a809b0012 0x7ec595807b077d 0x5606f85b2801b 0x178a013c4150005) (w 0x2fc04d804b01be 0x1f9201ac00900d2 0x5143cd406586e2 0x19d44c789bf014a)) (q (w 0x2fc3f382c70942 0xd42a0800900d2 0x167c05d837080cf 0xd401e87e500d2) (w 0x1fe2f1804a80e7 0x13f403480bf00e6 0x246004803d0fea 0x34a04dc0151019))))))) (q (q (q (q (q (q (w 0x28f42d981590cba 0x2406f803d00d2 0x37c03480bf00fe 0x2dcc0cc407f8012) (w 0x82401a8069017e 0x15fc51b80d2814b 0x157c05280d1147a 0x2406f803d00d2)) (q (w 0x1b0a03fc07f0412 0x1a405f857f01fe 0xf44a3807f06c2 0x1fe00480df0122) (w 0x12c17b88ab01c9 0x1a405f837f00ce 0x37c048803d128e 0x1fc10484df0012))) (q (q (w 0x29451e80d080cf 0xd42af80670f96 0x19cc163406780fe 0x34451e85b302b2) (w 0x37c03f80670e22 0xf400480690abe 0x4c3eb4067806a 0x26c039407f806a)) (q (w 0x1ce033807f0012 0x1fe025801311f5 0xf4004806900e6 0x1a403f407380ce) (w 0x1fe0338009007a 0x1f244758a750f09 0x1cc03f80130fae 0x19c0348035017e)))) (q (q (q (w 0x26fc07d804a806b 0x19c01e87dd006a 0x184a004c0130012 0x240088a05002a) (w 0x1494209802e802b 0x54017c0091206 0x26fc3cd401584ea 0x274a00ac413002a)) (q (w 0x96c59f8a4714ce 0xd60048011017e 0xa43c280cb03c9 0x281405f81390562) (w 0x229436485ef0c2a 0x104c3cc87db0f92 0x4c02680090022 0x101c0b780828053))) (q (q (w 0x2fc27187850082 0x18dc33c8325140a 0x1b3436785ef0c2a 0x1e643e488a50d92) (w 0x4c21c80090022 0x214c04682228083 0x1b841398b5680cf 0x282c26f804080d3)) (q (w 0x1b2432f88e90fae 0x4c3ed87c9114a 0x24008803d0083 0x10da039c2bd0b92) (w 0xe6449e826f128a 0xaf426281dd0012 0x13203fc0c508ba 0x774062807f07ae))))) (q (q (q (q (w 0x20bc01a407380e6 0xac4014812b006b 0x2401e82950576 0x1bd401a407f8096) (w 0xd602580090256 0x23a42118aaf0f05 0x19e436b865f058e 0xf2c36e83250db6)) (q (w 0xf402580090022 0x2400880730c52 0x18a400840838096 0x167c02589c50012) (w 0x236004801105b6 0xf444a82bb0051 0x25a40414091811a 0x33a041c091011a))) (q (q (w 0xac403480670312 0x2404189bf005e 0xbe0488073007a 0xd62098a3d0069) (w 0xf4017807316e6 0xbe01784590ab2 0x2294366867900a1 0x14600980090022)) (q (w 0x2fa017c02f00e6 0x1bd400480110262 0x2fc004801105da 0x1cc01a879880e7) (w 0x10443c24035807a 0xd415d8b7303c6 0xd6017803d0012 0x1ce02884590ab1)))) (q (q (q (w 0x13ba009c013006a 0x1e2c03980bf0532 0xf400480110026 0xc945dd8b7c8027) (w 0x241cb86d50dba 0xbc009804b00fe 0xcd40884035807a 0x12bc1e4846908d6)) (q (w 0x44248848f08c2 0x31c17482030302 0x225c339800904de 0x1a0425986c30c56) (w 0x257c16c85850d92 0xac403480670312 0x6c001802900a2 0xd406f803d0026))) (q (q (w 0x2a5c32e4067805e 0xd4028801501a6 0x19c0048011017e 0x19c032803d0026) (w 0x4e009803d0052 0x4a00ac01b0005 0x37c3954013937e 0x2400880130096)) (q (w 0x3dc0264013805e 0x1724020801303ba 0x4401e8013057a 0x158c06840098012) (w 0x2406d89aa8023 0xa611c869e8027 0xbe279805309e1 0xd6168816705ad)))))) (q (q (q (q (q (w 0x17c056403d969e 0xbf2020c17f0402 0xa3c02f82af16aa 0x3c40d3404b8612) (w 0x804168813d002e 0x5fc20c80b10096 0x12e184801b143a 0x158c35988990065)) (q (w 0x1fdc34489488067 0x1c5428780330ff6 0xd416b82d902c6 0x7044a3818d145e) (w 0xa4c0cf801b0096 0x24184828f052a 0x12e4368552806b 0xd418482ad051d))) (q (q (w 0x5fc020812c806b 0x2442087fa8083 0x18409d86aa809b 0x10401e818b015a) (w 0x14600d8309006a 0xb4c16c829505fd 0x10404c809300a2 0x14e00d8309006a)) (q (w 0x143c38a8135015d 0x79c04c8053009a 0xd400d8041007a 0xc2402882d305b2) (w 0x9140bc8714806b 0x6c0408309023e 0x47c0fb835f006a 0xd404083090036)))) (q (q (q (w 0x2c409e8016807b 0x6dc12082d105ae 0xd403e803d0526 0xa00bc3090036) (w 0xd7a01ac01b08d2 0x198c234403d812a 0x6c00185610d66 0x1360ab85208083)) (q (w 0x123a028c50501d5 0x7425540538042 0xb0c4db812f09ce 0x1b3433c86c90d02) (w 0x18ac23580a3006a 0x1b14001857f0d86 0x3a00ec4fb0036 0x151c006c00d0c06))) (q (q (w 0x12643fb88330072 0x24292801b003a 0x14943ae87e88073 0x1024199405f8012) (w 0x17c26987d3013e 0xe43f4803508d6 0x7424c849d0fee 0x1b3432f862b0cf2)) (q (w 0x139c2bf86c90d86 0x4bc27d801b0006 0x223400482c3136e 0x2b3c3c7401d89f6) (w 0x2f3a01cc0090f8a 0x1acc2b0805f8012 0x19627d85b30ce6 0x30c047838506bd))))) (q (q (q (q (w 0x1b0c1b489b7055e 0x22343fb857f0932 0x2400e84fb00ca 0xdc24c86c480cb) (w 0x19e44680090fee 0x3641b182850bd1 0x5c4131843b087a 0x1b0c2e682610cba)) (q (w 0x12642d989bb0d92 0x1fdc3f4857f05b6 0x3d444687130f8a 0x74032806704ea) (w 0x1e3a032c00909f6 0x19e00487c504fe 0x7427d8065111a 0x2af41a8884480cb))) (q (q (w 0x19402d854700f6 0x7600d850b003a 0x1f1401a81491149 0xe94020805b8012) (w 0x28c2020c01d0182 0x10640b68465017a 0xe340ae81d903ae 0x167412c83cf0096)) (q (w 0xdac1658227120e 0x3742698727020e 0x254060801b03be 0x740208b2b0a4a) (w 0x5242c1404b8012 0x6fc47382d9006a 0xcfc55b84d51662 0x2cac06083a50096)))) (q (q (q (w 0x14940208095005e 0x76c598404b803a 0x4d4571800d0e2a 0x254595804b1066) (w 0x74292801b0082 0x1845cc8516801b 0x8b427f83bd08aa 0x4d42ce801b0d82)) (q (w 0xe408e89748083 0x1134148829509da 0x167401f841305d6 0x39c14480748073) (w 0x63402084130072 0x25427984f1067a 0x74272835f0032 0x149409a859d001a))) (q (q (w 0xfc41c340398012 0xd7c12584f103e6 0x167401f801d0a4a 0x2a542a9404b8a4a) (w 0x7cc27882050082 0x10741b3835f042e 0x167400e804b045a 0xf401c8525026a)) (q (w 0xe1a01cc525003a 0x139427a8553042a 0x14941b683f707e6 0x106004800d003a) (w 0x12e292801d09e1 0x241c03183cf0771 0xe400e801b0096 0xb0459d404b8a4a))))))))) (q (q (q (q (q (q (q (w 0x25d43dd40638012 0x2401d40658282 0x41414a80b300ca 0xd9c10b80630216) (w 0x13941c883930826 0xfc0b2815b0096 0xe402082cb001e 0x3429281350b3a)) (q (w 0x25743c0400f8012 0x122201cc97f1772 0x1494007808100fa 0x74292803c801f) (w 0xda408d8bce8077 0x19e436187f70932 0x243e288a50d9a 0x3e007800d0076))) (q (q (w 0x8bc3dd403b94be 0x1aec33c88a50076 0x1acc4688899121a 0xf4006800f0ac2) (w 0x36a007c01d0a4a 0x243fb803b95f2 0x11ac04f82dc807b 0x198c42c81cb01d6)) (q (w 0x1ac4283850505c6 0x17044998af70d66 0x1e2c01e879f054a 0x1fdc38587e512fe) (w 0x85c279403d8012 0x9c2009c10d0026 0x25403b86e30056 0x2bdc16c80130072)))) (q (q (q (w 0x13455f40138012 0x183c235402b86c6 0x10f4050809f0baa 0xd3c0a686748073) (w 0x73c010862d091e 0xf0c247403f853a 0x14142d982550ce6 0x12e17180aa8083)) (q (w 0xfc435831f10a9 0xa040d181e9069e 0xfe0e7862d053a 0x22942358a25022d) (w 0x197c44c86630cea 0xfc1b1843b0cba 0x203c02581cb0bea 0x3a432e403f8082))) (q (q (w 0x1264389803f0072 0x4c3f487a30012 0x6c001803d084e 0x28e447440138012) (w 0x42406d87d305b2 0xab44f7403f8012 0x2543da89bb00ee 0x1e3c03388eb02ee)) (q (w 0xfe00487e9007e 0x10435980eb0b65 0x1bac24c804d8ac2 0x25fc3c3406392fe) (w 0xf4009803f00c6 0x149400e800f001a 0x4c07b801b0006 0x34007801d0a4a))))) (q (q (q (q (w 0xb2c3668af48027 0xd402d860f005e 0x13c41db83a50032 0x4e20b80128033) (w 0x1acc3318aa108d1 0xf600d80030ac2 0xd1c4bc8aa500d9 0x1f7c12784290172)) (q (w 0x2154029403f8012 0x194443c88590ce6 0x3bc04a8097007e 0x23142fa863d0bbe) (w 0x261c40781cb039e 0x1e8c02084990096 0x1fdc3f480190fbe 0xc273803d0e26))) (q (q (w 0x8200cc0090036 0x1b2442a848f15a2 0x21e432a88590ce6 0x27541ce403d8ca2) (w 0x1e3c04e80470cba 0x1c4c2478979080a 0x13c01a403f8012 0x2264331885515a2)) (q (w 0xfc33a86730cbe 0x138401e8429068e 0x10402589870fa6 0x1c4c3fb87e90fbe) (w 0xfe004801b0006 0x18f448e833514b9 0x18ac2ee842908d2 0x1b2436180a90caa)))) (q (q (q (w 0x123c2b283210b06 0x27433986b30922 0x256c026404792fe 0x1bfa023c0470fae) (w 0x11c026c025121e 0x10a2023c01b0006 0x12c0208345007a 0x1fa43ef803f130e)) (q (w 0x6402387130fee 0x74006800f0026 0x139c00d80030a4a 0x1c4c037400d8012) (w 0x2400680d10466 0x19c44d68582801f 0x163c00782b30d86 0x34427382330c12))) (q (q (w 0xf9c010400f801a 0x10a448e848f0702 0x1b5c36d86550cf2 0x2f2c175858f11c6) (w 0x4e004871305c2 0x2a3447f80f30309 0x21cc456842b087a 0x5dc0b886550cbe)) (q (w 0x160c4dd86c90d86 0x182407982428033 0x1fdc02182c50037 0xf041da81cb027e) (w 0x64170801300c2 0x1c6c077800f0006 0x34438987e90096 0x3e00487df001a)))))) (q (q (q (q (q (w 0x4e00482330fbd 0x13ec16c802f05a5 0x19cc44c857f0b06 0x65c3c7401d94da) (w 0xb84017c9bb02ee 0xbac02587130396 0x2447f87b50b1e 0xbe004802e807b)) (q (w 0xb645e280410005 0x6c01e83c1005e 0x1ed428782eb003a 0x23fc2c5858f0c22) (w 0x34438d80ef0026 0xa009c009001a 0x4c007401d8836 0x4e00484e4801f))) (q (q (w 0x1e3a017c0090fed 0x243ef403d8012 0x11e00487e8807f 0x1682027c0090fa5) (w 0x243da40538012 0x18600487fa80b7 0x1e8a031c0090e25 0x2416040658012)) (q (w 0x1a6004811880cf 0x29c2037c00902f9 0x240e340738012 0xde004803680eb) (w 0x1ba004c0091515 0x14b40ef406f801a 0x1ee5cb80d080ef 0x18a011c0230631)))) (q (q (q (w 0x1e4001404d809a 0x1f61da800280f3 0xa03fc3bb0005 0x4840014081824e) (w 0xe09480028107 0x192046c00d06dd 0x23e400805b052e 0x158c35988990119)) (q (w 0x21cc456801a811b 0x2d2c54083b28037 0x2462c580f316de 0xa03fc07f09e1) (w 0xe041807f0e66 0x54a03ec07d09ed 0x4ac48f407f85e6 0x104c02340938b12))) (q (q (w 0x3dc0d680fc812b 0x25e14a84130832 0x1e5204cc2a50f49 0x26e04c82a517b6) (w 0xe22011c1830045 0x11a2001c0030102 0x2adc4244081866e 0xa6014851e813f)) (q (w 0x28e196820b0651 0x72a024c4d50091 0x22b401440a58036 0x21cc2c580f30c12) (w 0xd8c0c38086814f 0x284c21d847909d2 0x1b5432a865f0d26 0x28a402180a10dae))))) (q (q (q (q (w 0x18c023885b0336 0x27604e86b2810f 0x2d8433782110045 0x28604e85608047) (w 0xe04189b70005 0x11a026c04d0141 0x24200cc0d10032 0x1d8427840818102)) (q (w 0x20421d40838a9e 0x160410784ac8103 0x6c40aa40918a0e 0x114408180a28153) (w 0xc94054815105f6 0x234444c80910d7a 0x2143598bc30932 0x1ac443986b9106e))) (q (q (w 0x28e0e280918ac6 0x63a054c5051265 0x1d8402440ab8a0e 0x148c59584f10106) (w 0x20e29181368093 0x99200cc019007d 0x25743e340ad8156 0x23f4018857e815f)) (q (w 0x21cc35c8837010a 0x141c35d86790d62 0x1acc44c857f010b 0x22644868bd7015e) (w 0x2342b186b311a2 0x2c60508784811b 0x2ce269847b1579 0x8dc3048a6d0051)))) (q (q (q (w 0x1ac4439858f0b16 0x12d4014c6bb0cf2 0x2bc2b184e7011a 0x1e42019c033001a) (w 0xca046c7a50552 0x23bc0424097812e 0x1acc44c857f10f2 0x22645eb887f0ac2)) (q (w 0x26c04b85610d66 0xa9c3c540858066 0xa6c5ae8af6812f 0x86a042c0850066) (w 0x23c404c409b89aa 0xcc14a80850136 0x214049824c810b 0x9405040338066))) (q (q (w 0x1dc0354085921e 0xcc006812480d7 0xbec17c81948067 0x2f0c4398679063a) (w 0x1acc35886bb123e 0x1f843ed85610122 0x267c3d540778dfe 0x142403e40918212)) (q (w 0x1e40fe825712a6 0xdbc001c0330006 0x1e62b086b31132 0xf6c304804b0695) (w 0x1f244ad87db15a2 0x21cc35c88371132 0x1acc468890d0d62 0xae404d407d8ac2))))))) (q (q (q (q (q (q (w 0x24c02680768127 0x4241bf81c501ea 0x3d40428090809b 0x93404e801080ef) (w 0x13403b87170fc2 0x432008c0f50212 0x12403e404d95f2 0x35c04284fb00ef)) (q (w 0x14c07a8033111a 0x1f82008c0110076 0x2bdc04282d9127a 0x4615c80f50022) (w 0x1824407804b02a9 0x1ae441b87990fb6 0x234448686b110e6 0x99a01dc5610d66))) (q (q (w 0x226044807d860e 0xee07a80850075 0xec044c4d30111 0x1201dc033009a) (w 0x8dc1bd857f15a2 0x243420988b10b16 0x226443988590cf2 0x1acc35886bb11a2)) (q (w 0xdea002c8010ac6 0x198c43988590102 0x104c2b286b30d62 0x20041bf8005096a) (w 0xb8c0aa40058076 0x24340508146809b 0x1acc35888d110e6 0x20640080f50ac6)))) (q (q (q (w 0x24cc27d808301bd 0x2004002808109a6 0x14c00880790076 0x16fc5118044800b) (w 0x15fc44e8b270156 0x8201dc7170fc2 0x123c532846907ca 0x19e401d802715a2)) (q (w 0x21e444c86631146 0x1acc35c86bb0152 0x1c5c3d2807b0132 0x4407a837f000a) (w 0x1b840c481c2800b 0xee06282af09ae 0xce4180802d0479 0xb644ac821705a2))) (q (q (w 0x20040298033113a 0x4400280130076 0xdbc27d80488023 0x226400880138afe) (w 0x14c01985610d66 0x1dc3f04011800a 0x223404284fb01be 0xcc02980050022)) (q (w 0x1824026400581ea 0x3406b40118fb6 0x55a002c005005b 0x994316834f06c2) (w 0x114405581cf0046 0x2ca4351869d0056 0x141424c801f10aa 0x28c3f587910a0e))))) (q (q (q (q (w 0x139c21381c5000a 0x2344486889901be 0x1ac442c84130d66 0x7e2b186b9106e) (w 0x8e3f280a70ff1 0x158c3588413003e 0x1e1a00fc0df09ce 0x126415386eb029e)) (q (w 0x7c20980970a0a 0x37c0068027000a 0x25fc058401f911a 0x2344486802b800a) (w 0x7e00f85610d66 0x17e4234833500d9 0xf3402c822b0c8a 0x2264331842b0afe))) (q (q (w 0xb8c170802510f2 0x158457b890f0d66 0x142012c0330586 0x19e449982c70932) (w 0x1acc468890d0d76 0x7c0028bb90ac6 0x1ac420980270046 0x1400f8bb90ac6)) (q (w 0x443f0402389ce 0x24cc44e8213004a 0x20dc439890d003a 0x1acc35c86b111a2) (w 0x7c0028bb90ac6 0x2b2008c02309ce 0x12b45378b2910aa 0x2344451883710b2)))) (q (q (q (w 0x1acc35c86b1053a 0xd341a380b7016a 0x222c4ba856b0932 0x1fe43c8808d0fd6) (w 0x7c3f087a50e2e 0x2f0c02b403b800a 0x1e143ed87990fae 0x158401286b30d62)) (q (w 0x8c00880030076 0x46273801f000a 0x37c0028bb91265 0x24ca008c01f0022) (w 0x8e06f80170542 0xcc011800d0021 0x46008801f000a 0x8ec03780291489))) (q (q (w 0x4427384b5000a 0x20c03380c8803f 0xcc00284d30166 0x8e01980530026) (w 0x104c20c809f126d 0x1acc44c80228053 0x1400f8bb90ac6 0x940a3401f8022)) (q (w 0x139c11d806f0006 0x7c2b086b110e6 0x15401540038022 0x1aec46580031772) (w 0x35c002801f0ac2 0x160318003805a 0x34403080090e91 0x1c6c06840118006)))))) (q (q (q (q (q (w 0x3a00fc00301de 0x4600180110826 0x21a011c003001d 0x24001803f0932) (w 0x9c01180610002 0xc01780d10022 0x72c00d86708013 0x6e00285070062)) (q (w 0x23a45128219091d 0x16cc32e86730daa 0x6e02180410036 0x1b6c17080211499) (w 0x14745b3807111ca 0x10c025801b05f2 0xc00280470082 0x24017800301a2))) (q (q (w 0x1d2004c0030022 0x98408981150a2a 0xd423581eb0756 0x18ac250801701de) (w 0x1b2c34a81010d86 0x5401780610afe 0xc004800d0002 0x29a40324011800a)) (q (w 0x13c14181090606 0xeac12e825f007a 0x1b1447588e9074e 0x16c2098047006a) (w 0x263c32f84a10022 0x19e4361862b0d92 0x1b2c34a81010d9a 0x5401780610afe)))) (q (q (q (w 0xc004800d0002 0xc44325401b800a 0x4402d8a13091e 0x40400d803f140e) (w 0x1b3432a86950cf2 0x42bf86c90d96 0xbc00680610942 0xc0028009002a)) (q (w 0x46001805e8013 0xa43648b8d00c1 0x2240c881f10026 0x14c00484d700fa) (w 0x20a009c003003e 0x13ec000804909a6 0x7c009805b0bc6 0x3dc068800900a6))) (q (q (w 0x161c26b40138006 0x6c01b86c48037 0x1842bf86c90d02 0x4c00680730002) (w 0x27fc21d401b8006 0x13c0c880470962 0x1a04084805d0826 0x1b3433c86c90cbe)) (q (w 0x2a00fc0030afe 0x94404582e302ea 0xea41d5828300fe 0x1b1401a825f04ba) (w 0xc9400f8065011e 0x15fc36186cf0c56 0x1cc00d801700b6 0x5400680610002))))) (q (q (q (q (w 0x2e00180050026 0x10433882e10149 0x12c01380111376 0xf40bb8413008e) (w 0xc00280d10016 0x1b3433c80108027 0x3400b80ef034a 0x3600180130016)) (q (w 0x16c00188eb0129 0xc005803d001a 0x34453080188017 0x19e400e800d8006) (w 0xdbc36188730d9a 0xc0058015001e 0x2c00780008027 0x6cc00440158006))) (q (q (w 0x34157806a802f 0x19e400580090022 0x15fc36186cd10e6 0xfa006c015002e) (w 0xfa008c00313d2 0x5400680691022 0x22006c0030016 0x344008804f0326)) (q (w 0x4006805b0bc6 0x56001800b001e 0xd401c80070875 0x18ac00a80470d8a) (w 0x1b2436180d10cbe 0x1cc2bf80110bc6 0x2425a800f0002 0x3402d800b0026)))) (w 0x3000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457314 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1053 u69 69),(R u71 Z2004 71),Z3510⟩,⟨(R u71 Z313 71),(R Z1345 u59 59),Z2424,Z3778⟩,⟨Z557,Z1550,(R u50 Z2760 50),Z3918⟩,⟨Z792,Z1800,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4018⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u70 Z1099 70),(R u121 (R u105 Z2107 105) 121),Z3613⟩,⟨(R u1 Z382 1),Z1385,(R u57 Z2499 57),Z3830⟩,⟨Z616,(R u32 Z1599 32),(R Z2830 u56 56),Z3943⟩,⟨Z900,Z1850,(R (R (R Z3313 u96 96) u112 112) u126 126),Z4043⟩⟩,⟨⟨Z161,(R u71 Z1148 71),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3665⟩,⟨(R u90 Z457 90),(R Z1426 u96 96),Z2627,Z3868⟩,⟨(R u70 Z673 70),(R u105 (R u65 Z1681 65) 105),Z2858,Z3968⟩,⟨Z947,Z1905,Z3353,Z4084⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1234 57),(R Z2270 u112 112),Z3721⟩,⟨Z503,(R u62 (R u32 Z1496 32) 62),(R u120 Z2692 120),Z3896⟩,⟨(R u71 Z726 71),Z1754,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3992⟩,⟨Z1001,Z1952,Z3417,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u6 Z1069 6),(R u48 Z2022 48),Z3522⟩,⟨(R u7 (R u6 Z317 6) 7),Z1354,(R Z2430 u112 112),Z3787⟩,⟨Z577,Z1573,(R u120 Z2782 120),Z3922⟩,⟨(R u65 Z821 65),(R (R Z1825 u44 44) u52 52),Z3211,Z4023⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1105,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3619⟩,⟨(R u65 Z399 65),Z1395,(R u50 Z2560 50),Z3839⟩,⟨Z625,(R (R u32 Z1610 32) u64 64),(R u120 Z2836 120),Z3949⟩,⟨Z913,Z1866,Z3320,Z4065⟩⟩,⟨⟨Z188,(R u71 Z1155 71),Z2201,Z3690⟩,⟨Z469,(R Z1451 u61 61),(R (R Z2642 u113 113) u123 123),Z3876⟩,⟨Z682,(R u50 Z1705 50),(R u120 Z2897 120),Z3974⟩,⟨(R Z973 u52 52),(R u6 Z1918 6),Z3376,Z4102⟩⟩,⟨⟨(R u7 Z286 7),(R u90 Z1307 90),(R (R (R (R Z2297 u41 41) u46 46) u47 47) u61 61),Z3735⟩,⟨Z516,(R (R Z1531 u96 96) u126 126),(R Z2721 u61 61),Z3902⟩,⟨(R u71 Z732 71),Z1773,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3996⟩,⟨Z1008,(R u7 Z1968 7),Z3427,Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u6 Z1076 6),(R Z2059 u112 112),Z3572⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R Z1372 u89 89) u123 123),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3801⟩,⟨Z590,Z1579,Z2817,Z3930⟩,⟨Z845,Z1833,(R (R (R Z3236 u47 47) u59 59) u64 64),Z4031⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1120 7),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3651⟩,⟨(R u105 (R u65 Z412 65) 105),(R u90 Z1405 90),(R (R u50 Z2566 50) u58 58),Z3858⟩,⟨(R u6 Z635 6),Z1640,(R u120 Z2840 120),Z3955⟩,⟨Z929,Z1881,Z3328,Z4071⟩⟩,⟨⟨(R u6 Z256 6),(R u32 Z1174 32),Z2253,Z3707⟩,⟨Z481,(R (R Z1476 u89 89) u125 125),(R u120 Z2678 120),Z3880⟩,⟨(R u7 Z694 7),Z1721,(R u120 Z2907 120),Z3980⟩,⟨(R Z977 u52 52),(R u70 Z1938 70),Z3384,Z4108⟩⟩,⟨⟨(R u71 Z301 71),(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2304,Z3758⟩,⟨Z524,(R u32 Z1538 32),(R (R Z2747 u113 113) u125 125),Z3906⟩,⟨(R u48 (R u32 Z749 32) 48),Z1780,Z3097,Z4005⟩,⟨(R Z1027 u5 5),(R u71 Z1988 71),Z3437,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1091 70),(R u121 (R u105 Z2100 105) 121),Z3579⟩,⟨(R u1 Z370 1),(R u32 Z1381 32),(R u57 (R u50 Z2490 50) 57),Z3821⟩,⟨(R Z602 u5 5),(R u32 Z1588 32),Z2821,Z3938⟩,⟨(R u90 Z873 90),Z1841,(R (R Z3259 u123 123) u125 125),Z4037⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1139 71),Z2170,Z3656⟩,⟨(R Z442 u26 26),(R u90 Z1415 90),(R (R Z2615 u52 52) u59 59),Z3862⟩,⟨(R u6 Z650 6),(R u65 Z1670 65),Z2846,Z3959⟩,⟨Z937,Z1892,Z3337,Z4078⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1210 u96 96),Z2263,Z3713⟩,⟨Z495,Z1481,Z2682,Z3884⟩,⟨(R u71 Z717 71),Z1746,(R u120 Z2911 120),Z3986⟩,⟨Z983,(R u70 Z1947 70),Z3390,Z4114⟩⟩,⟨⟨(R u71 Z309 71),Z1330,(R Z2326 u125 125),Z3762⟩,⟨(R Z550 u44 44),(R u32 Z1543 32),(R (R Z2752 u113 113) u125 125),Z3912⟩,⟨Z766,Z1794,(R (R Z3101 u122 122) u123 123),Z4013⟩,⟨Z1043,(R u71 Z1999 71),Z3446,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1057,Z2005,Z3512⟩,⟨(R u71 (R Z314 u69 69) 71),(R Z1346 u59 59),Z2425,Z3780⟩,⟨Z574,Z1553,(R u62 Z2761 62),Z3919⟩,⟨(R u1 Z800 1),(R (R Z1820 u44 44) u52 52),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z4020⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u70 Z1100 70),(R u121 (R u105 Z2109 105) 121),Z3614⟩,⟨(R u1 Z385 1),(R u32 Z1392 32),(R u57 Z2502 57),Z3833⟩,⟨Z618,(R u32 Z1601 32),(R u120 Z2833 120),Z3944⟩,⟨Z902,Z1851,Z3317,Z4045⟩⟩,⟨⟨Z162,(R u71 Z1150 71),(R (R (R Z2196 u41 41) u47 47) u59 59),Z3666⟩,⟨(R u90 Z459 90),Z1428,Z2630,Z3873⟩,⟨(R u70 Z676 70),(R u105 (R u65 Z1684 65) 105),(R u120 Z2890 120),Z3969⟩,⟨Z950,(R u6 Z1909 6),Z3372,Z4085⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1235 57),(R Z2271 u112 112),Z3722⟩,⟨Z506,(R u62 (R u32 Z1497 32) 62),Z2693,Z3897⟩,⟨(R u71 Z727 71),Z1760,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3993⟩,⟨Z1002,Z1958,Z3422,Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u6 Z1071 6),(R Z2034 u56 56),Z3546⟩,⟨(R u7 (R u6 Z318 6) 7),Z1356,(R Z2431 u112 112),Z3789⟩,⟨Z578,Z1575,(R u120 Z2783 120),Z3927⟩,⟨(R u65 Z824 65),Z1828,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4026⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1110,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3620⟩,⟨(R u105 (R u65 Z403 65) 105),(R Z1399 u26 26),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3840⟩,⟨(R Z627 u69 69),(R (R u32 Z1611 32) u64 64),(R u120 Z2837 120),Z3950⟩,⟨Z916,Z1869,Z3321,Z4066⟩⟩,⟨⟨Z189,(R u71 Z1156 71),Z2214,Z3691⟩,⟨Z474,Z1456,(R (R Z2644 u113 113) u123 123),Z3877⟩,⟨Z686,(R u50 Z1707 50),(R u120 Z2902 120),Z3977⟩,⟨(R Z974 u52 52),(R u6 Z1921 6),Z3378,Z4103⟩⟩,⟨⟨(R u7 Z287 7),(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R (R (R Z2299 u41 41) u46 46) u47 47) u61 61),Z3737⟩,⟨Z519,Z1534,(R Z2722 u61 61),Z3903⟩,⟨Z735,Z1775,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3998⟩,⟨Z1013,(R u7 Z1971 7),Z3432,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u6 Z1077 6),(R u121 (R u105 Z2093 105) 121),Z3574⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1374 u89 89) u123 123),(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3803⟩,⟨Z596,(R Z1581 u96 96),Z2818,Z3933⟩,⟨(R u50 Z849 50),Z1835,Z3247,Z4033⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1127 7),(R u105 Z2147 105),Z3652⟩,⟨Z421,Z1409,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3859⟩,⟨(R u6 Z638 6),(R u1 Z1644 1),(R u120 Z2841 120),Z3956⟩,⟨Z931,Z1884,Z3331,Z4072⟩⟩,⟨⟨(R u6 Z257 6),(R Z1186 u56 56),Z2257,Z3708⟩,⟨Z484,(R (R Z1477 u89 89) u125 125),(R u120 Z2679 120),Z3881⟩,⟨(R u7 Z697 7),(R Z1743 u114 114),(R u120 Z2908 120),Z3981⟩,⟨Z978,(R u70 Z1940 70),Z3385,Z4110⟩⟩,⟨⟨(R u71 Z302 71),(R (R u90 Z1321 90) u122 122),(R u105 Z2313 105),Z3759⟩,⟨Z526,(R u32 Z1539 32),(R (R Z2748 u113 113) u125 125),Z3909⟩,⟨(R u32 Z751 32),Z1784,Z3098,Z4006⟩,⟨Z1037,(R u71 Z1991 71),Z3439,Z4139⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u70 Z1093 70),(R u121 (R u105 Z2102 105) 121),Z3581⟩,⟨(R u1 Z373 1),(R u32 Z1382 32),(R u57 (R u50 Z2493 50) 57),Z3823⟩,⟨Z609,(R u32 Z1590 32),Z2823,Z3940⟩,⟨(R u90 Z882 90),Z1847,(R (R Z3260 u123 123) u125 125),Z4038⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1142 71),(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),Z3658⟩,⟨(R Z447 u26 26),(R u90 Z1416 90),(R (R Z2616 u52 52) u59 59),Z3863⟩,⟨(R u70 Z664 70),(R u65 Z1673 65),Z2847,Z3960⟩,⟨Z939,Z1895,Z3339,Z4079⟩⟩,⟨⟨(R u70 Z272 70),(R u57 Z1229 57),Z2264,Z3716⟩,⟨Z496,(R u62 (R u32 Z1485 32) 62),Z2683,Z3885⟩,⟨(R u71 Z720 71),Z1748,(R u57 Z2927 57),Z3987⟩,⟨Z987,(R u70 Z1949 70),Z3405,Z4117⟩⟩,⟨⟨(R u71 Z310 71),Z1333,(R (R Z2381 u112 112) u126 126),Z3763⟩,⟨(R Z551 u44 44),(R u32 Z1544 32),Z2753,Z3915⟩,⟨(R (R Z789 u96 96) u112 112),Z1796,(R (R Z3102 u122 122) u123 123),Z4014⟩,⟨Z1045,(R u71 Z2000 71),Z3491,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u6 Z1060 6),Z2011,Z3514⟩,⟨Z315,(R Z1347 u59 59),Z2427,Z3784⟩,⟨Z575,Z1571,(R u62 (R u50 Z2770 50) 62),Z3920⟩,⟨(R u1 Z804 1),(R (R Z1823 u44 44) u52 52),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),Z4021⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u70 Z1102 70),(R u105 Z2112 105),Z3615⟩,⟨(R Z391 u41 41),(R u32 Z1393 32),(R u57 Z2505 57),Z3835⟩,⟨Z619,(R u32 Z1608 32),(R u120 Z2834 120),Z3945⟩,⟨Z905,Z1852,Z3318,Z4047⟩⟩,⟨⟨Z163,(R u71 Z1152 71),(R u105 Z2198 105),Z3670⟩,⟨(R u90 Z463 90),Z1434,Z2639,Z3874⟩,⟨(R u70 Z677 70),Z1693,(R u120 Z2893 120),Z3970⟩,⟨Z951,(R u6 Z1912 6),Z3373,Z4087⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1237 u26 26),(R Z2272 u112 112),Z3724⟩,⟨Z507,(R u90 Z1512 90),(R Z2697 u114 114),Z3900⟩,⟨(R u71 Z729 71),Z1763,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3994⟩,⟨Z1003,(R u7 Z1962 7),Z3424,Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u6 Z1073 6),(R u120 Z2043 120),Z3550⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R Z1370 u89 89) u123 123),(R Z2433 u112 112),Z3791⟩,⟨Z579,Z1576,(R (R Z2804 u114 114) u126 126),Z3928⟩,⟨(R u65 Z830 65),Z1830,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4027⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u7 Z1113 7),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3635⟩,⟨(R u65 Z405 65),(R u90 Z1403 90),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3841⟩,⟨(R Z628 u69 69),(R (R u32 Z1612 32) u64 64),(R u120 Z2838 120),Z3951⟩,⟨Z926,(R Z1874 u5 5),Z3323,Z4067⟩⟩,⟨⟨Z190,Z1163,(R Z2221 u123 123),Z3692⟩,⟨Z478,Z1457,(R Z2645 u123 123),Z3878⟩,⟨(R u7 Z688 7),(R u50 Z1710 50),(R u120 Z2905 120),Z3978⟩,⟨(R Z975 u52 52),(R u6 Z1924 6),Z3380,Z4104⟩⟩,⟨⟨(R u7 Z296 7),(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3739⟩,⟨Z521,(R u32 Z1535 32),(R Z2725 u61 61),Z3904⟩,⟨Z739,Z1777,Z3095,Z4003⟩,⟨Z1022,(R u7 Z1974 7),Z3433,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u70 Z1086 70),(R u121 (R u105 Z2096 105) 121),Z3575⟩,⟨(R u71 (R u70 Z345 70) 71),Z1375,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3806⟩,⟨Z599,(R Z1584 u96 96),Z2819,Z3934⟩,⟨(R u50 Z858 50),Z1837,Z3257,Z4034⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1129 7),(R u105 Z2152 105),Z3653⟩,⟨Z425,Z1410,Z2594,Z3860⟩,⟨(R u6 Z644 6),(R u1 Z1647 1),Z2843,Z3957⟩,⟨Z933,Z1886,Z3333,Z4074⟩⟩,⟨⟨(R u6 Z258 6),(R u120 Z1196 120),Z2258,Z3710⟩,⟨Z490,(R (R Z1479 u89 89) u125 125),(R u120 Z2680 120),Z3882⟩,⟨(R u7 Z700 7),(R Z1744 u114 114),(R u120 Z2909 120),Z3982⟩,⟨Z981,(R u70 Z1941 70),Z3386,Z4112⟩⟩,⟨⟨(R u71 Z303 71),Z1322,(R u105 Z2315 105),Z3760⟩,⟨Z527,(R u32 Z1540 32),(R Z2750 u125 125),Z3910⟩,⟨(R u48 (R u32 Z755 32) 48),Z1786,(R (R Z3099 u122 122) u123 123),Z4009⟩,⟨Z1039,(R u71 Z1993 71),Z3441,Z4153⟩⟩⟩,⟨⟨⟨Z35,(R u70 Z1095 70),(R u121 (R u105 Z2104 105) 121),Z3589⟩,⟨(R u1 Z376 1),Z1383,(R u57 (R u50 Z2496 50) 57),Z3824⟩,⟨Z610,(R u32 Z1593 32),Z2824,Z3941⟩,⟨(R Z894 u114 114),Z1848,(R (R Z3263 u123 123) u125 125),Z4039⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1144 71),(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),Z3661⟩,⟨(R u90 Z450 90),(R u90 Z1417 90),(R (R Z2618 u52 52) u59 59),Z3864⟩,⟨(R u70 Z667 70),(R u105 (R u65 Z1675 65) 105),Z2849,Z3962⟩,⟨Z942,(R Z1900 u69 69),Z3341,Z4080⟩⟩,⟨⟨(R u70 Z273 70),(R u57 Z1231 57),Z2265,Z3718⟩,⟨Z498,(R u62 Z1490 62),(R u120 Z2690 120),Z3886⟩,⟨(R u71 Z721 71),Z1749,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3988⟩,⟨Z992,(R u70 Z1950 70),Z3412,Z4118⟩⟩,⟨⟨(R u71 Z311 71),Z1336,Z2420,Z3775⟩,⟨(R Z552 u44 44),Z1547,(R u62 (R u50 Z2758 50) 62),Z3916⟩,⟨(R (R Z790 u96 96) u112 112),Z1798,(R Z3103 u123 123),Z4015⟩,⟨Z1048,(R u71 Z2002 71),Z3495,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u6 Z1067 6),(R u48 Z2016 48),Z3521⟩,⟨(R u7 (R u6 Z316 6) 7),Z1353,(R Z2429 u112 112),Z3786⟩,⟨Z576,Z1572,(R u62 (R u50 Z2771 50) 62),Z3921⟩,⟨(R u1 Z809 1),(R (R Z1824 u44 44) u52 52),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z4022⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u70 Z1103 70),Z2117,Z3616⟩,⟨(R u65 Z396 65),(R u32 Z1394 32),(R u50 Z2547 50),Z3837⟩,⟨Z622,(R (R u32 Z1609 32) u64 64),(R u120 Z2835 120),Z3946⟩,⟨Z907,Z1860,Z3319,Z4063⟩⟩,⟨⟨Z187,(R u71 Z1153 71),(R u105 Z2200 105),Z3689⟩,⟨(R u90 Z466 90),(R Z1450 u61 61),(R (R Z2641 u113 113) u123 123),Z3875⟩,⟨(R u70 Z679 70),(R u50 Z1701 50),(R u120 Z2896 120),Z3973⟩,⟨Z963,(R u6 Z1915 6),Z3375,Z4089⟩⟩,⟨⟨(R u7 Z285 7),(R u90 Z1306 90),Z2276,Z3733⟩,⟨Z510,(R u90 Z1513 90),Z2700,Z3901⟩,⟨(R u71 Z730 71),Z1769,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3995⟩,⟨Z1004,(R u7 Z1965 7),Z3425,Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u6 Z1074 6),(R u120 Z2049 120),Z3559⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R Z1371 u89 89) u123 123),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3792⟩,⟨Z580,Z1578,Z2806,Z3929⟩,⟨(R (R Z840 u89 89) u113 113),Z1832,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4029⟩⟩,⟨⟨Z88,(R u7 Z1116 7),(R (R (R Z2142 u41 41) u46 46) u58 58),Z3645⟩,⟨(R u105 (R u65 Z409 65) 105),(R u90 Z1404 90),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3854⟩,⟨Z633,(R (R u32 Z1613 32) u64 64),(R u120 Z2839 120),Z3952⟩,⟨Z928,(R Z1875 u5 5),Z3327,Z4068⟩⟩,⟨⟨(R u6 Z255 6),(R u32 Z1168 32),Z2252,Z3696⟩,⟨Z480,Z1468,(R (R Z2646 u113 113) u123 123),Z3879⟩,⟨(R u7 Z691 7),Z1715,(R u120 Z2906 120),Z3979⟩,⟨(R Z976 u52 52),(R u70 Z1935 70),Z3382,Z4107⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R (R Z2302 u41 41) u47 47) u61 61),Z3756⟩,⟨Z522,(R u32 Z1536 32),Z2729,Z3905⟩,⟨(R u48 Z746 48),Z1778,Z3096,Z4004⟩,⟨(R Z1025 u5 5),(R u7 Z1977 7),Z3434,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u70 Z1089 70),(R u121 (R u105 Z2098 105) 121),Z3577⟩,⟨Z368,(R u32 Z1380 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3818⟩,⟨(R Z601 u5 5),(R Z1585 u96 96),Z2820,Z3937⟩,⟨(R Z866 u26 26),Z1839,(R (R Z3258 u123 123) u125 125),Z4036⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1130 7),(R Z2169 u122 122),Z3654⟩,⟨Z434,Z1411,Z2613,Z3861⟩,⟨(R u6 Z647 6),(R u1 Z1653 1),Z2845,Z3958⟩,⟨Z935,Z1890,Z3335,Z4076⟩⟩,⟨⟨(R u6 Z262 6),(R u120 Z1202 120),Z2259,Z3712⟩,⟨Z493,(R (R Z1480 u89 89) u125 125),Z2681,Z3883⟩,⟨(R u7 Z703 7),(R Z1745 u114 114),(R u120 Z2910 120),Z3985⟩,⟨Z982,(R u70 Z1944 70),Z3388,Z4113⟩⟩,⟨⟨(R u71 Z308 71),Z1325,Z2317,Z3761⟩,⟨Z548,(R u32 Z1541 32),(R (R Z2751 u113 113) u125 125),Z3911⟩,⟨(R u48 (R u32 Z758 32) 48),Z1789,(R (R Z3100 u122 122) u123 123),Z4010⟩,⟨Z1041,(R u71 Z1997 71),Z3443,Z4155⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u70 Z1097 70),(R u121 (R u105 Z2106 105) 121),Z3591⟩,⟨(R u1 Z379 1),Z1384,(R u57 (R u50 Z2497 50) 57),Z3825⟩,⟨Z612,(R u32 Z1595 32),(R Z2829 u56 56),Z3942⟩,⟨Z898,Z1849,(R u120 Z3295 120),Z4042⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1146 71),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3663⟩,⟨(R u90 Z453 90),Z1421,(R Z2620 u59 59),Z3866⟩,⟨(R u70 Z670 70),(R u65 Z1679 65),Z2850,Z3967⟩,⟨Z945,(R Z1901 u69 69),Z3352,Z4081⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1232 57),Z2269,Z3719⟩,⟨Z500,(R u62 Z1491 62),(R u120 Z2691 120),Z3895⟩,⟨(R u71 Z723 71),Z1752,Z3052,Z3991⟩,⟨Z993,(R u70 Z1951 70),Z3415,Z4120⟩⟩,⟨⟨(R u71 Z312 71),(R Z1344 u59 59),Z2422,Z3776⟩,⟨(R Z553 u44 44),Z1549,(R u50 Z2759 50),Z3917⟩,⟨(R (R Z791 u96 96) u112 112),Z1799,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z4017⟩,⟨(R Z1051 u69 69),(R u71 Z2003 71),Z3509,Z4166⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
