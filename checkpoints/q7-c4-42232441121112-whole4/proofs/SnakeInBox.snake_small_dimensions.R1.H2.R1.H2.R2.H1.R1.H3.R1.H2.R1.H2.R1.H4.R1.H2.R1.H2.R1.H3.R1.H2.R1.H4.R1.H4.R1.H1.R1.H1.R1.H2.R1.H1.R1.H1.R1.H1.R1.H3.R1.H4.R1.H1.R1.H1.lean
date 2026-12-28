import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2195186 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3375473) (lf 548883) (lf 548883)) (lf 15906349229) (lf 14832738507) (lf 139104127639725)) (node (node (lf 13745439023113) (lf 2064508) (lf 13745439023113) (lf 13745439023113)) (lf 855785096552530086) (lf 136904298930377) (lf 8892402629997261095088)) (node (lf 86441664369572614550798358) (lf 69823216672799) (lf 69825364451359) (lf 3260675)) (node (lf 127005338427555) (lf 56629748359235) (lf 1612349146650951718) (lf 3277117))) (node (node (node (lf 1417373) (lf 3473785) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 7449731147) (lf 69826572574767)) (node (node (lf 50031738724379) (lf 128655343566906) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297241) (lf 121510733373595) (lf 3080313)) (node (lf 10805829785) (lf 140200551833775) (lf 53332690051153) (lf 3211535)) (node (lf 101716168335497) (lf 1477220814650114056) (lf 128108608430249) (lf 3162443))) (node (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (lf 11879702697) (lf 62128917192783) (lf 140203907735727)) (node (node (lf 1286173) (lf 131956025983066) (lf 1286173) (lf 1286173)) (lf 11584834533905444192282) (lf 6510321741) (lf 208915598770268)) (node (lf 12013838499) (lf 104466222547104) (lf 1013431976714698912) (lf 3277083)) (node (lf 102816082665643) (lf 8560262142083443753096) (lf 13355929156955920744490) (lf 3424599))) (node (node (node (lf 1237015) (lf 123156577386536) (lf 1237015) (lf 1237015)) (lf 12282388643) (lf 1080978823360118984) (lf 1657386792662171728)) (node (node (lf 12684894365) (lf 136355146301546) (lf 12684894365) (lf 12684894365)) (lf 1423171021246398492) (lf 1008927827197264028) (lf 210015244632126)) (node (lf 11544101029) (lf 14161633475) (lf 15772442819) (lf 3457325)) (node (lf 3288703013) (lf 129207314768067) (lf 7315742797) (lf 3375461)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (lf 4228259887) (lf 15906513101) (lf 1135039063399415980)) (node (node (lf 10330428900450345582600) (lf 119858981978166) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 855784546461073558) (lf 123159866572952) (lf 811059)) (node (lf 14966595743) (lf 12819325087) (lf 140202833862875) (lf 3449251)) (node (lf 1035923583082487970) (lf 6912794691) (lf 131407143526599) (lf 3350935))) (node (node (node (lf 148439304618014) (lf 3219847) (lf 148439304618014) (lf 148439304618014)) (lf 16040452263) (lf 14027448523) (lf 69826438324271)) (node (node (lf 87421711769747) (lf 139650460008506) (lf 87421711769747) (lf 87421711769747)) (lf 136901614182553) (lf 999920078253867210) (lf 25233924152)) (node (lf 123705863938201) (lf 12819341489) (lf 1585320401323032608) (lf 3326223)) (node (lf 6789194545579406164104) (lf 110514274869385) (lf 136904835670185) (lf 3342667))) (node (node (node (lf 14161207443) (lf 102264782405656) (lf 14161207443) (lf 14161207443)) (lf 132503030833321) (lf 12396716465226540220488) (lf 140203773485263)) (node (node (lf 6241361947) (lf 126458870415456) (lf 6241361947) (lf 6241361947)) (lf 103916399583387) (lf 68725987057693) (lf 139104664527069)) (node (lf 15235080355) (lf 4765294659) (lf 843875) (lf 3178789)) (node (lf 129205167038635) (lf 58829979607107) (lf 130307900334251) (lf 3391835))) (node (node (node (lf 3691175955) (lf 136350717116456) (lf 3691175955) (lf 3691175955)) (lf 837769598262853778) (lf 14698569875) (lf 1657386792527724592)) (node (node (lf 14832607389) (lf 138554572243056) (lf 14832607389) (lf 14832607389)) (lf 12685107357) (lf 1826911) (lf 140203773386943)) (node (lf 56628540153895) (lf 5167947843) (lf 7315677221) (lf 3195187)) (node (lf 7315234853) (lf 5436448843) (lf 8389533805) (lf 3506533)))) (node (node (node (node (lf 110512261243017) (lf 3473779) (lf 110512261243017) (lf 110512261243017)) (lf 7449468971) (lf 8707854109071898132676) (lf 1957999)) (node (node (lf 119309428007061) (lf 131953610063926) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136281) (lf 1558297154291458122) (lf 2007219)) (node (lf 12819095703) (lf 17114325175) (lf 140202699612367) (lf 3227913)) (node (lf 26940786663461) (lf 127007486189767) (lf 1044962122311188646) (lf 3162439))) (node (node (node (lf 13825851550) (lf 3441021) (lf 13825851550) (lf 13825851550)) (lf 26941189365801) (lf 13893198023) (lf 132507192090855)) (node (node (lf 120407060603027) (lf 128656283091016) (lf 120407060603027) (lf 120407060603027)) (lf 33539064487963) (lf 999919527894007962) (lf 136904835801273)) (node (lf 2617548835) (lf 12819243169) (lf 123710025113761) (lf 3227925)) (node (lf 8560118009301034107016) (lf 128107132035269) (lf 1117020816129196200) (lf 3375445))) (node (node (node (lf 1220629) (lf 128653061865496) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 123709085573321) (lf 9372026984762366017742)) (node (node (lf 4093878293) (lf 138553498501216) (lf 4093878293) (lf 4093878293)) (lf 855787295844221098) (lf 123709890977997) (lf 139104597410012)) (node (lf 1351717) (lf 6644392003) (lf 7181492323) (lf 3309863)) (node (lf 129205167022243) (lf 120410416455883) (lf 1071986469458690218) (lf 3342685))) (node (node (node (lf 100615985504407) (lf 1523770) (lf 100615985504407) (lf 100615985504407)) (lf 34638441930775) (lf 22817570836) (lf 132507192074417)) (node (node (lf 4228128799) (lf 139654889193596) (lf 4228128799) (lf 4228128799)) (lf 16980091053) (lf 8523620447) (lf 140203706269886)) (node (lf 10847144912193109418018) (lf 630853) (lf 1603340847549022244) (lf 3424567)) (node (lf 11611234469) (lf 5436448837) (lf 68727060930605) (lf 3457383)))) (node (node (node (node (lf 368669) (lf 3375481) (lf 368669) (lf 368669)) (lf 11879702699) (lf 6376005711) (lf 69826572574823)) (node (node (lf 7969822190145161576584) (lf 109963645616186) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416639129) (lf 122610379350219) (lf 134155586912434)) (node (lf 1318945) (lf 105015911309471) (lf 1144037465621479582) (lf 3260685)) (node (lf 10920724715757726105608) (lf 126457663258823) (lf 132506789404873) (lf 3375433))) (node (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (lf 1369155862660497452) (lf 16040714439) (lf 140203907735783)) (node (node (lf 120409073901723) (lf 139651399532616) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051498) (lf 53332555816989) (lf 1121530463204868280)) (node (lf 3422871587) (lf 12416589985) (lf 123709622460577) (lf 3490073)) (node (lf 58827831894059) (lf 8560262142083443769540) (lf 59930565173323) (lf 3490133))) (node (node (node (lf 1243008891927830546) (lf 1376296) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 3959840803) (lf 132505178579145) (lf 9372026984762097385646)) (node (node (lf 10537361557) (lf 136354877866086) (lf 10537361557) (lf 10537361557)) (lf 855786745484361882) (lf 139103053766813) (lf 1139544861982818492)) (node (lf 95119098552483) (lf 14161584323) (lf 7181459491) (lf 3457321)) (node (lf 1417261) (lf 129207314784459) (lf 1941613) (lf 3440993))) (node (node (node (lf 100066162573463) (lf 1884262) (lf 100066162573463) (lf 100066162573463)) (lf 11437260579666835947542) (lf 22952001558) (lf 132507057660081)) (node (lf 6375596059) (lf 69823216705591) (lf 6376087631) (lf 3187075)) (node (lf 100617059377319) (lf 13691822274) (lf 61029808136231) (lf 3211577)) (node (lf 12685025453) (lf 7315497029) (lf 139104396091627) (lf 3457387))))) (node (node (node (node (node (lf 141841429446674) (lf 3408241) (lf 141841429446674) (lf 141841429446674)) (lf 8707709976289488486564) (lf 15906480331) (lf 139104396091597)) (node (node (lf 31338296188949) (lf 2080894) (lf 31338296188949) (lf 31338296188949)) (lf 855785096552530070) (lf 123709622395033) (lf 1085498367919390896)) (node (lf 10805829787) (lf 11732412989545260630046) (lf 8523604047) (lf 3326211)) (node (lf 127005875298467) (lf 5302198343) (lf 128108608643239) (lf 3309885))) (node (node (node (lf 1679517) (lf 3506553) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 6375989319) (lf 69826438324327)) (node (node (lf 50031738740763) (lf 131953878499386) (lf 50031738740763) (lf 50031738740763)) (lf 12416524441) (lf 122610245066907) (lf 25233924152)) (node (lf 123705863954585) (lf 140200551833759) (lf 1585320401457348688) (lf 3244303)) (node (lf 128104984289445) (lf 1477224663142154248) (lf 136905372803273) (lf 3195211))) (node (node (node (lf 10403094675) (lf 92369177608216) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 62128917192781) (lf 140203773485287)) (node (node (lf 2214830107) (lf 136354072559706) (lf 2214830107) (lf 2214830107)) (lf 105016045559979) (lf 8389402717) (lf 208915598770236)) (node (lf 15235063971) (lf 104465954111648) (lf 1013431976446263456) (lf 3490079)) (node (lf 129204361732267) (lf 1663051) (lf 13355938164155175485482) (lf 3473751))) (node (node (node (lf 1677910035) (lf 126455112319016) (lf 1677910035) (lf 1677910035)) (lf 12282388627) (lf 1080987069898670284) (lf 1657386792662171696)) (node (node (lf 14832378013) (lf 138554169589866) (lf 14832378013) (lf 14832378013)) (lf 1423205656064114732) (lf 1135030266232520860) (lf 210015244501054)) (node (lf 1368103) (lf 8338874188302428700867) (lf 15772442787) (lf 3178801)) (node (lf 4094042157) (lf 981897982156300482) (lf 7315742765) (lf 3391845)))) (node (node (node (node (lf 13020446866) (lf 3359091) (lf 13020446866) (lf 13020446866)) (lf 7449485359) (lf 14832738501) (lf 1080994218401956012)) (node (node (lf 119307817394327) (lf 123157516910646) (lf 119307817394327) (lf 119307817394327)) (lf 1515577) (lf 136354476007576) (lf 24831082546)) (node (lf 10671579287) (lf 17114325179) (lf 123710025195679) (lf 3482023)) (node (lf 1035927981531660455) (lf 6912860231) (lf 131407143297191) (lf 3547567))) (node (node (node (lf 1433759) (lf 3375485) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 14027448519) (lf 69826438291535)) (node (node (lf 102815008792731) (lf 119860189937736) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 999920078253867162) (lf 136905641238745)) (node (lf 15100813469) (lf 12819341473) (lf 123710025212121) (lf 3522835)) (node (lf 8560118009301034123428) (lf 119311039013063) (lf 1117024664621465800) (lf 3178833))) (node (node (node (lf 12013756563) (lf 109961363914776) (lf 12013756563) (lf 12013756563)) (lf 16174686381) (lf 12396716473473078771788) (lf 140203773485231)) (node (node (lf 2214830101) (lf 128657893703776) (lf 2214830101) (lf 2214830101)) (lf 105015911276715) (lf 8389369933) (lf 139104664527037)) (node (lf 12013887651) (lf 5033730115) (lf 876643) (lf 3195173)) (node (lf 102816082649251) (lf 12175256455500821782594) (lf 130307900137643) (lf 3440987))) (node (node (node (lf 3691241495) (lf 138549740404776) (lf 3691241495) (lf 3691241495)) (lf 1499191) (lf 119860928987282) (lf 132507192107241)) (node (node (lf 8117414157133615939732) (lf 139654083887216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16980091067) (lf 6510338139) (lf 17114710238)) (node (lf 56628540137507) (lf 565315) (lf 195720318304324) (lf 3277107)) (node (lf 7315365933) (lf 5167996997) (lf 7584194637) (lf 3359079)))) (node (node (node (node (lf 11275534473) (lf 3506547) (lf 11275534473) (lf 11275534473)) (lf 4228243495) (lf 1695823) (lf 62129856929895)) (node (node (lf 119307817394313) (lf 136351656640566) (lf 119307817394313) (lf 119307817394313)) (lf 66524279021593) (lf 1558297154291458074) (lf 1859795)) (node (lf 14966579351) (lf 17114325167) (lf 140202699612319) (lf 3178765)) (node (lf 31338833174565) (lf 127007486173379) (lf 1071984270166769830) (lf 3211591))) (node (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 14966972619) (lf 140203907735787)) (node (node (lf 120409073885339) (lf 131954818023496) (lf 120409073885339) (lf 120409073885339)) (lf 34638576115755) (lf 1810525) (lf 136905574121688)) (node (lf 2885984291) (lf 12685090993) (lf 123709890961617) (lf 3277077)) (node (lf 1400875) (lf 128107668906181) (lf 1117024664621220008) (lf 3391829))) (node (node (node (lf 1677893651) (lf 131951596797976) (lf 1677893651) (lf 1677893651)) (lf 3959873587) (lf 132505178595529) (lf 9372026984762366017710)) (node (node (lf 6241361941) (lf 139653010145376) (lf 6241361941) (lf 6241361941)) (lf 855787295844221082) (lf 139103322218715) (lf 139104597409980)) (node (lf 2751766563) (lf 11880144576919061954627) (lf 6913024067) (lf 3326247)) (node (lf 837765199746654370) (lf 129206509478091) (lf 1071986469458493610) (lf 3318163))) (node (node (node (lf 100615985488019) (lf 1638472) (lf 100615985488019) (lf 100615985488019)) (lf 34638307680279) (lf 186923151294484) (lf 132507191877809)) (node (lf 6375612447) (lf 16980091037) (lf 6510338079) (lf 140203706269886)) (node (lf 96218610196643) (lf 112713432342723) (lf 195720318058532) (lf 3473719)) (node (lf 12684992683) (lf 6241787981) (lf 8389501005) (lf 3359083)))) (node (node (node (node (lf 630813) (lf 3408249) (lf 630813) (lf 630813)) (lf 11879702695) (lf 7449747535) (lf 62129856897103)) (node (node (lf 7969822190145161560200) (lf 119859250413626) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622839) (lf 122610379350171) (lf 16980582645)) (node (lf 53328528777241) (lf 140200551866551) (lf 1144037465621381278) (lf 3293453)) (node (lf 10920724719606218129416) (lf 126457663250626) (lf 132506789404841) (lf 3408201))) (node (node (node (lf 3422740499) (lf 3408255) (lf 3422740499) (lf 3422740499)) (lf 1369155862660481064) (lf 16040845519) (lf 132507192058063)) (node (node (lf 120409073868947) (lf 123159932829786) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051482) (lf 8389369947) (lf 136904768684216)) (node (lf 3422904355) (lf 855787295642878112) (lf 1013431976714764496) (lf 3522841)) (node (lf 58827831861283) (lf 7969930299079227113608) (lf 61030076801099) (lf 3539285))) (node (node (node (lf 86321931657363) (lf 100066832859176) (lf 86321931657363) (lf 86321931657363)) (lf 3959840787) (lf 132506252353741) (lf 9372022478413690945710)) (node (node (lf 12684861595) (lf 138553901154406) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 139103322218701) (lf 2089087)) (node (lf 94569275629730) (lf 15235326147) (lf 15772475619) (lf 3162411)) (node (lf 3020251173) (lf 120410416439491) (lf 7584194667) (lf 3473761))) (node (node (node (lf 100066162565266) (lf 1917034) (lf 100066162565266) (lf 100066162565266)) (lf 11437233557518980268054) (lf 22951804950) (lf 132506789224625)) (node (lf 4228112407) (lf 69823216705583) (lf 8523604059) (lf 3195139)) (node (lf 127005338443943) (lf 13691846853) (lf 1612349146651181126) (lf 3391803)) (node (lf 15906250925) (lf 7315628109) (lf 132507057873101) (lf 3342701))))) (node (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 14027432133) (lf 139104396091565)) (node (node (lf 10330428896601853558792) (lf 102266795671606) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 828762948696850582) (lf 136904298930329) (lf 1085498367650955440)) (node (lf 10805829783) (lf 12819325111) (lf 8523603999) (lf 3350935)) (node (lf 127005875364007) (lf 56630151028807) (lf 131407277777095) (lf 3277119))) (node (node (node (lf 1679533) (lf 3539321) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 7449731143) (lf 61030076833839)) (node (node (lf 50031738707987) (lf 136351925076026) (lf 50031738707987) (lf 50031738707987)) (lf 16711622825) (lf 122610245001371) (lf 25233924152)) (node (lf 15100813471) (lf 9371806279240076607646) (lf 1585320401457348640) (lf 3260687)) (node (lf 101716705222793) (lf 1477224663142137864) (lf 136905372803241) (lf 3244363))) (node (node (node (lf 10403111059) (lf 1245208) (lf 10403111059) (lf 10403111059)) (lf 16174686383) (lf 62128917192777) (lf 131407411994831)) (node (node (lf 1946378261) (lf 138553095848026) (lf 1946378261) (lf 1946378261)) (lf 105016045559963) (lf 6510321693) (lf 208915598639164)) (node (lf 11476983971) (lf 103366442483872) (lf 1013430876934635680) (lf 3178785)) (node (lf 102815948431523) (lf 58829979623499) (lf 131407546245323) (lf 3490135))) (node (node (node (lf 2080579607) (lf 128654135607336) (lf 2080579607) (lf 2080579607)) (lf 12550824099) (lf 1080987069898670280) (lf 13577312605488510795824)) (node (node (lf 12684861589) (lf 139653681234026) (lf 12684861589) (lf 12684861589)) (lf 1423205656064114716) (lf 1135028616763637916) (lf 1720444884026638398)) (node (lf 56627600613411) (lf 1613893) (lf 1053968771877191842) (lf 3211569)) (node (lf 7315267629) (lf 1053955576194228418) (lf 68726792478797) (lf 3424613)))) (node (node (node (node (lf 40134926082057) (lf 3391859) (lf 40134926082057) (lf 40134926082057)) (lf 3154468903) (lf 15906480325) (lf 1135037413930401964)) (node (node (lf 119307280507017) (lf 126456051843126) (lf 119307280507017) (lf 119307280507017)) (lf 31339772715033) (lf 136354006106264) (lf 2007267)) (node (lf 12819095707) (lf 12819292335) (lf 140202833862863) (lf 3514795)) (node (lf 1035927981531652258) (lf 12027736546106405347394) (lf 1071984270166999238) (lf 3359043))) (node (node (node (lf 1695903) (lf 3391869) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 14966989007) (lf 69826438291503)) (node (node (lf 120407194837147) (lf 123158724870216) (lf 120407194837147) (lf 120407194837147)) (lf 34638710399027) (lf 999920078253801626) (lf 136905641238713)) (node (lf 15100813465) (lf 12819308721) (lf 123710025212065) (lf 3178773)) (node (lf 8560118005452542083208) (lf 114912455614601) (lf 1117024664621465768) (lf 3211601))) (node (node (node (lf 14161240211) (lf 119856968712216) (lf 14161240211) (lf 14161240211)) (lf 16174686377) (lf 114912858317001) (lf 140203773452495)) (node (node (lf 4093911069) (lf 131956428636256) (lf 4093911069) (lf 4093911069)) (lf 105015911276699) (lf 8389369885) (lf 139104664395965)) (node (lf 15235113123) (lf 5033746499) (lf 811075) (lf 3227941)) (node (lf 129204361715875) (lf 12175328513094859710530) (lf 131407411765419) (lf 3490139))) (node (node (node (lf 10256632915856673923090) (lf 139649252048936) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 31339772796951) (lf 22817767492) (lf 132507192107185)) (node (node (lf 1302559) (lf 138555109113976) (lf 1302559) (lf 1302559)) (lf 139100906021037) (lf 69825498701915) (lf 17114710206)) (node (lf 56628540203047) (lf 5167980613) (lf 195720318304292) (lf 3359031)) (node (lf 90673421238059478307651620) (lf 6241755211) (lf 7584194605) (lf 3408231)))) (node (node (node (node (lf 13423018121) (lf 3539315) (lf 13423018121) (lf 13423018121)) (lf 7449468967) (lf 5436465227) (lf 69826572574827)) (node (node (lf 6789122479188201341064) (lf 138550679928886) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1405189058262908952) (lf 1558296054712582170) (lf 1859763)) (node (lf 14966841503) (lf 17114325151) (lf 1144037465621479630) (lf 3195149)) (node (lf 31339370061861) (lf 113263121064130) (lf 1071983720075411622) (lf 3227975))) (node (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 16040714443) (lf 132507192090831)) (node (node (lf 102815008776339) (lf 136352864600136) (lf 102815008776339) (lf 102815008776339)) (lf 34638576115739) (lf 6510321755) (lf 136905574121656)) (node (lf 3422855203) (lf 12685090977) (lf 123709890961569) (lf 3211543)) (node (lf 32438613270563) (lf 128106595131529) (lf 1925227) (lf 3424597))) (node (node (node (lf 1946329107) (lf 138548666662936) (lf 1946329107) (lf 1946329107)) (lf 3691405347) (lf 132506252353743) (lf 8855513644349823500462)) (node (node (lf 6241624093) (lf 128658296356966) (lf 6241624093) (lf 6241624093)) (lf 855787295844155546) (lf 123709890977949) (lf 139104597278908)) (node (lf 3020234789) (lf 13356277955) (lf 6913024035) (lf 3408169)) (node (lf 1053937981860438178) (lf 120410282221763) (lf 1062978719843958954) (lf 3375457))) (node (node (node (lf 86871620378770) (lf 1785946) (lf 86871620378770) (lf 86871620378770)) (lf 30239992635415) (lf 186923151294484) (lf 132507057856721)) (node (lf 2080595991) (lf 1135011022429847708) (lf 69825498701903) (lf 140203706269886)) (node (lf 100616656707747) (lf 112163609419970) (lf 1892455) (lf 3506487)) (node (lf 15906218155) (lf 7315529805) (lf 8389500973) (lf 3391851)))) (node (node (node (node (lf 630829) (lf 3424633) (lf 630829) (lf 630829)) (lf 12819243183) (lf 5302214727) (lf 62129856897071)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 121510733439179) (lf 16913465589)) (node (lf 1297054836638056472) (lf 140200551866543) (lf 1144036915530023070) (lf 3326221)) (node (lf 97318121824421) (lf 1646665) (lf 136904835915977) (lf 3457353))) (node (node (node (lf 3422773267) (lf 3441023) (lf 3422773267) (lf 3422773267)) (lf 11879702701) (lf 8781650092566125297862) (lf 132507192058031)) (node (node (lf 837756402579759250) (lf 126458467762266) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455803985946) (lf 6241869853) (lf 2072701)) (node (lf 11208532131) (lf 104466222612656) (lf 8302034753247350751392) (lf 3162395)) (node (lf 10994520702001000833058) (lf 8560226109437932765320) (lf 13355938164705535475786) (lf 3359063))) (node (node (node (lf 10470203538) (lf 102265856147496) (lf 10470203538) (lf 10470203538)) (lf 11289668611578869858322) (lf 132506252353737) (lf 1974385)) (node (node (lf 14832345243) (lf 139653412798566) (lf 14832345243) (lf 14832345243)) (lf 68723570860077) (lf 139103322218653) (lf 69826438225983)) (node (lf 11275640994) (lf 13624729795) (lf 15504007363) (lf 3195179)) (node (lf 4094009387) (lf 129206509461699) (lf 68727060930667) (lf 3490145))) (node (node (node (lf 1253401) (lf 1966192) (lf 1253401) (lf 1253401)) (lf 11437260579116744491030) (lf 188022797156374) (lf 1085498367919587536)) (node (lf 6375596055) (lf 69823216705567) (lf 6376087583) (lf 3219847)) (node (lf 127005875314855) (lf 1630279) (lf 1612349146651181094) (lf 3440955)) (node (lf 12684992677) (lf 14027432139) (lf 132507057873069) (lf 3285391))))) (node (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 14832771277) (lf 1135039063399416012)) (node (node (lf 10330428900450345598984) (lf 109963377180726) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 855785096552431766) (lf 136903761928345) (lf 1085497268139327664)) (node (lf 12819112095) (lf 12819325103) (lf 123710025195727) (lf 3416479)) (node (lf 819750800968704162) (lf 6912811079) (lf 131407277777063) (lf 3309887))) (node (node (node (lf 13691617436) (lf 3187075) (lf 13691617436) (lf 13691617436)) (lf 12819226791) (lf 7449862223) (lf 69826438324303)) (node (node (lf 10404224882845128286226) (lf 138550948364346) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711622809) (lf 120410684874907) (lf 25233924152)) (node (lf 10805813401) (lf 12819341497) (lf 1585320401457250336) (lf 3293455)) (node (lf 128104984289417) (lf 128106595147973) (lf 132506789159081) (lf 3293515))) (node (node (node (lf 12013723795) (lf 100065759117336) (lf 12013723795) (lf 12013723795)) (lf 11879686313) (lf 12396644407632502292552) (lf 131407411994799)) (node (node (lf 4093878299) (lf 139652607492186) (lf 4093878299) (lf 4093878299)) (lf 103916399648923) (lf 68725987057741) (lf 1711436585126035516)) (node (lf 12013854883) (lf 1597507) (lf 1859683) (lf 3277089)) (node (lf 129204227498147) (lf 58829979639883) (lf 131407546245291) (lf 3359067))) (node (node (node (lf 3691192343) (lf 131952670539816) (lf 3691192343) (lf 3691192343)) (lf 12550824083) (lf 14698569923) (lf 1657386792661942320)) (node (node (lf 14832345237) (lf 136355548954736) (lf 14832345237) (lf 14832345237)) (lf 12685107373) (lf 1135030266232406172) (lf 1720444884026638398)) (node (lf 56628003282983) (lf 4899512387) (lf 7315677253) (lf 3309873)) (node (lf 4094009381) (lf 1679437) (lf 68726792478765) (lf 3457381)))) (node (node (node (node (lf 145138219417609) (lf 3424627) (lf 145138219417609) (lf 145138219417609)) (lf 4228243499) (lf 15906611405) (lf 1135039063399170220)) (node (node (lf 119309428007063) (lf 128655075131446) (lf 119309428007063) (lf 119309428007063)) (lf 66524279136297) (lf 1794139) (lf 2007251)) (node (lf 14966579355) (lf 12819292319) (lf 140202833862815) (lf 3383707)) (node (lf 1384489) (lf 127007083520195) (lf 1071984270166999206) (lf 3490115))) (node (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 16040730831) (lf 110620845065368920025317422)) (node (node (lf 102814874558611) (lf 126457259802696) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487979) (lf 990912328639266970) (lf 136905641107641)) (node (lf 1008894837821505688) (lf 12819308705) (lf 123710025179297) (lf 3195157)) (node (lf 8560118009301034123400) (lf 119310502125705) (lf 1080992019110232232) (lf 3342673))) (node (node (node (lf 7748434236364146507923) (lf 126454038577176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1080961229026328744) (lf 123709085573325) (lf 140203773452463)) (node (node (lf 6241394717) (lf 136354475212896) (lf 6241394717) (lf 6241394717)) (lf 105015911211163) (lf 105181121531399715726917660) (lf 139104127525053)) (node (lf 8338730055520019054755) (lf 6644359235) (lf 811043) (lf 3227943)) (node (lf 129205167055019) (lf 12175328519692063703115) (lf 1071986469458690250) (lf 3195229))) (node (node (node (lf 100615582834835) (lf 1490998) (lf 100615582834835) (lf 100615582834835)) (lf 34638441930791) (lf 22817767444) (lf 132507192074449)) (node (node (lf 2214846487) (lf 139654620758136) (lf 2214846487) (lf 2214846487)) (lf 139100906021021) (lf 6510338127) (lf 17114579134)) (node (lf 10846928735012546469922) (lf 598085) (lf 195719646969892) (lf 3408183)) (node (lf 11879686315) (lf 7315497035) (lf 68727060930637) (lf 3424615)))) (node (node (node (node (lf 13423149193) (lf 3252619) (lf 13423149193) (lf 13423149193)) (lf 7449600047) (lf 5436465223) (lf 62129856929839)) (node (node (lf 7969822190145161576596) (lf 139650191573046) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416639145) (lf 1558297154224209946) (lf 1728691)) (node (lf 8191210140627843104918) (lf 105015911309487) (lf 1008928926708908190) (lf 3244301)) (node (lf 10920724719606218145828) (lf 126457260597442) (lf 136905372803303) (lf 3342663))) (node (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (lf 1369121227842879528) (lf 14966972615) (lf 132507192090799)) (node (node (lf 120407194820755) (lf 138551887888456) (lf 120407194820755) (lf 120407194820755)) (lf 32439015923739) (lf 68725987057755) (lf 136905573990584)) (node (lf 2886000675) (lf 12685025441) (lf 123709890896033) (lf 3277079)) (node (lf 58827831877675) (lf 128107668971721) (lf 61030211084363) (lf 3473749))) (node (node (node (lf 1946361877) (lf 139648178307096) (lf 1946361877) (lf 1946361877)) (lf 3691405331) (lf 123709085556937) (lf 9372026984762365821102)) (node (node (lf 10805813403) (lf 131956831289446) (lf 10805813403) (lf 10805813403)) (lf 846779546229620890) (lf 139103053766861) (lf 139104060407996)) (node (lf 1315075283132653602) (lf 13624713411) (lf 7181459523) (lf 3424553)) (node (lf 1053944579064422562) (lf 129206375243971) (lf 1071985919098699946) (lf 3408225))) (node (node (node (lf 100065759912082) (lf 1835104) (lf 100065759912082) (lf 100065759912082)) (lf 11437260579666835947558) (lf 22952001606) (lf 132507057856689)) (node (lf 4228112411) (lf 1564735) (lf 69825498701855) (lf 3162371)) (node (lf 127004935774371) (lf 13423386818) (lf 61029808365607) (lf 3522871)) (node (lf 11879686309) (lf 6241755205) (lf 110016824881924623630434348) (lf 3441003)))) (node (node (node (node (lf 147339658756124) (lf 3449251) (lf 147339658756124) (lf 147339658756124)) (lf 16040468655) (lf 6375989323) (lf 69826572574799)) (node (node (lf 32437539397651) (lf 126456320278586) (lf 32437539397651) (lf 32437539397651)) (lf 136901614297257) (lf 121510733439131) (lf 2039929)) (node (lf 10805829789) (lf 140200551866527) (lf 1843297) (lf 3162383)) (node (lf 97318121824393) (lf 1477224663142154308) (lf 136904835915945) (lf 3490121))) (node (node (node (lf 10109040946669330530323) (lf 3473791) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 132503030849709) (lf 1712209) (lf 140203907735759)) (node (node (lf 981871590655615122) (lf 128657491050586) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584825526706189451290) (lf 68725718605853) (lf 68726792364093)) (node (lf 11476967587) (lf 104466222612640) (lf 1013431976714764448) (lf 3195163)) (node (lf 10994736874783114616866) (lf 8560262142083443769480) (lf 13355938164705535475754) (lf 3408215))) (node (node (node (lf 10470228117) (lf 109962437656616) (lf 10470228117) (lf 10470228117)) (lf 12550856883) (lf 1008921229322191048) (lf 62129856946257)) (node (node (lf 10805813397) (lf 131957099724906) (lf 10805813397) (lf 10805813397)) (lf 68723570860061) (lf 1135030266232520908) (lf 210015244632158)) (node (lf 11544076450) (lf 14161600707) (lf 15504007331) (lf 3309867)) (node (lf 7315234859) (lf 129207314800843) (lf 8389501035) (lf 3514795))) (node (node (node (lf 18143619768341) (lf 2031736) (lf 18143619768341) (lf 18143619768341)) (lf 105015642841255) (lf 188022797156374) (lf 1085498367919587504)) (node (lf 6375858207) (lf 69823216672815) (lf 69825364451407) (lf 3227907)) (node (lf 100617059360931) (lf 4899528771) (lf 1612345298024710182) (lf 3178813)) (node (lf 15906218149) (lf 13758980293) (lf 139104127639757) (lf 3309935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173a479c17d0b21 0x206247ac35b06ae 0x1a2c351880b1072 0x23e6384883091ef) (w 0x1c8401448fb8d82 0x1bec414872091fb 0x5b447fc0030052 0xf6c1b1490182d6)) (q (w 0x24161b788ac9207 0x23ca483c2f90dc1 0x17fc01348f38d2a 0x1fac2bd49098c02) (w 0x1eaa485c70f070e 0x2064350490d904e 0x243438f490f8e1e 0x1db641c876c921b))) (q (q (w 0x7c37b88270e25 0xf842ea49118006 0x1bdc00149138ac2 0x2456309857c8def) (w 0x7c38ac6fd0e29 0x53a390c721122f 0x100c0134919844e 0x246e2e885d70402)) (q (w 0x9a48ec2ef1211 0x1c3c3d8491f89ae 0x248e37d80029243 0x1ef2492c55b0d31) (w 0x5a413b49219242 0x24a60338278924f 0x15ac495c70b0fcd 0x24be05d84aa925b)))) (q (q (q (w 0x1dcc498c8090fe1 0x1ac03489009267 0x1f8c417881a926b 0x24e631f86ea926f) (w 0x1b4249dc1c105a9 0x1a44168493d8806 0x100c257493f8daa 0x250e30988c89283)) (q (w 0x9a4a2c163029d 0x170a4a3c40303ea 0x8ac01849498a96 0x1fce41c87f29297) (w 0x177c2de494d9056 0x18c42eb494f8a96 0x5dc2cf859092a3 0x152c2ed85be92a7))) (q (q (w 0x255e0e885d692ab 0xa4acc4391295 0x256e37e86fb0a9a 0x1ada49ec4011279) (w 0x15242b6495d890a 0x25861b7856e92bf 0x1aca4b1c8390fd5 0xe2c23b49658b2e)) (q (w 0x205c3ca44f989f2 0x259e40f883c8f2b 0x11dc37389698f82 0x11dc213857a92d7) (w 0x2084354496d8716 0x1c343cf496f8e16 0x25be4b787588f3f 0x1b424b8c29b0d6d))))) (q (q (q (q (w 0xa6c35a49738d22 0x1d3a4bbc69b12eb 0x12dc362474f902e 0x207440f880492f3) (w 0x25f649b86a692f7 0x20644bfc839106d 0x1eca4c1c6e11303 0x261e3cd8985905e)) (q (w 0x26263f388090f6d 0x1c343dc498b88e2 0x263e4c086a4931b 0x1a924c8c2f1004d) (w 0x264e3d987071036 0x6624cac3e10961 0x13b4371496f92de 0x266638387ec932f))) (q (q (w 0x1b124cdc4e90dc5 0x20b24cec707105a 0x18e4376499f905e 0x268e15286b49343) (w 0x1c2c3ac49a58b3e 0x1c3c40086628eb3 0x97c14149a7906e 0x26ae12683429353)) (q (w 0x1b7a4d6c61f0dbd 0xb4a4d7c477084a 0x17a44af49b185d6 0x26c612f89b09367) (w 0x1b8239fc8290e7d 0x1a8a4dac6e3084e 0x1cf24dbc709103a 0x1c2440e473d904e)))) (q (q (q (w 0x259e4b386e09373 0x9a39cc7df0e71 0x20bc3f149bb8c0a 0x26f64c786de8fc7) (w 0x208c35249bf89d2 0x1b7a386c70d1383 0x13d429389c38836 0x271e38487d8938b)) (q (w 0x1f524e4c2270061 0x243c41b49cb92fe 0x273e32686ea939b 0x1b8a4e8c4390d09) (w 0xc6c16949d389e2 0x5f42c749d584be 0x26a618289a893af 0x27662a486190af9))) (q (q (w 0x15ea4edc5490afd 0x277e30c89dd8a92 0x26ea4f0c8f90f69 0x180c34349e38c06) (w 0x1c3c3f0856e93cb 0x27a637089e7906e 0x1d5a4f5c97f0fc1 0x18ac36f4757903e)) (q (w 0x27be05d82d893db 0x1f5a4f8c5e90d81 0x17424f9c7b3105e 0x20e43cc49f58d2a) (w 0x27ac36f49f78fd6 0x27ee222852693f3 0x1ca24fec2f713a5 0xcea382c0290e0a)))))) (q (q (q (q (q (w 0x10644e147298482 0x27fe1c3857a9387 0x113c2084a018aa2 0x1c943fe8784889f) (w 0x1f823c2c0290606 0x271c2914a0392c6 0x1ef2502c4450f6a 0x248423b4a079072)) (q (w 0x282e40f87c09413 0x274a506c96908ed 0x1baa507c70f106e 0x25fc4154a118c66) (w 0x1b9a50ac6c11427 0x186450bc70f106e 0x1f9c2b74a198fc2 0x206a3f3c7b70e16))) (q (q (w 0xbe44e94a1b930a 0x1e76404879c943b 0x1b8a50fc9b90d41 0x288e2788a21939a) (w 0x1c1c512c81b0d41 0x28a623887b3144f 0xcf2515c9370d41 0x103c4dd4a2d849a)) (q (w 0x184436f49bb81c6 0x28c61c8858c945f 0x1bca519c3110ddd 0x1a2a379c3130c82) (w 0x20ac51ac70f1016 0x10d42148684946f 0x247e26c891e9473 0x28ee08281110681)))) (q (q (q (w 0x1b4436982f1123d 0x28fe17986d4947b 0x1814301891f004e 0x18f43424a41947a) (w 0x291620583789487 0x103c01384dd0c19 0x1bbc18a8958948f 0xa5c1404a498dd6)) (q (w 0x18f40c0858e9497 0x26461798990949b 0xa5c527c17d035d 0x294e1ff837894a3) (w 0x209c3d04a5586ae 0xf241e289108f43 0x124c24880a1014a 0x1ffa0ddc1b70376))) (q (q (w 0xa431787270fa6 0x29664c4846c94af 0x20b252dc36f0ad6 0x29763608a27944e) (w 0x297e2b588fb0fc9 0x152c2ef8a6186de 0x29962ef86c094c7 0x1bda533c38708ed)) (q (w 0xdbc2b546f78df2 0x29a62618a5c8df3 0x1a2a535c8fb1039 0x1c4c00f4a6d901a) (w 0x29be51a88188e27 0x29ba538c54b11ed 0xe1c2bf4a738a96 0x29de18886ec94eb))))) (q (q (q (q (w 0x2062487c90f0fd5 0xfbc1e54a799216 0xe7a2e1c5c30b7e 0x19c23d49f793ee) (w 0x1c86390802894f7 0x1bf637e836b1245 0x15aa37dc8290df5 0x29f62a589238bb6)) (q (w 0x1b0a53fc2530d15 0xdc42b54a818bbe 0x15fa2f0c54b0bc2 0x130c3604a8382d2) (w 0x2a1e27484a8950b 0x15f2544c36d0ad5 0x11143304a8b8c46 0x23e647c87e4951b))) (q (q (w 0x198a547c1910cc5 0x13c436f4195832a 0x2a02549c6151523 0x1f942b64a9591f2) (w 0x15ea54bc8310e12 0x1f842b64a998c46 0x1a6254dc8370e1e 0xdbc4c54a9d8aca)) (q (w 0xf94258498b8df2 0x2a862a5856c953f 0x2a6e30a8a9b0dbd 0x1652551c4d30da9) (w 0x28ac2b64aa58306 0x1c243da846e954f 0x2aae51589609553 0x2a6a556c6110dd5)))) (q (q (q (w 0x2f254dc54b0bb6 0x185436f4aaf88d2 0x111427585229563 0x2ad61b7846c9567) (w 0x11e255bc4b30a81 0x1f123dec70f0f7a 0x2ae623c870d8e1a 0x11ba55dc06708f1)) (q (w 0x281c40c4abd9326 0x2826504846e957f 0x11b24e3c9c71039 0xe1c1b784771242) (w 0x1efc417880c9243 0x1592561ca7f1583 0x13a562c005000e 0x1dd2563c091011e))) (q (q (w 0x15f2564c7c50fbe 0x173a565c54902d6 0x26342364acd8ab6 0x2b4640f87ee959f) (w 0x207c3b84ad3907a 0x2b5613b883d0ee3 0x15f4406c9991019 0x2b5e0b489998d16)) (q (w 0x15f256cc4450a45 0x271c3504adb82d2 0x258c3d84add95b2 0x17642b54adf88da) (w 0x1c1c3d98ab495c3 0x1c2441e86de8f67 0x186436f47098fde 0x2b964e686de95c7))))))) (q (q (q (q (q (q (w 0x148a562cac50d31 0x1c2e403870b0fb6 0x15ea3edc56312ad 0x1f5a4abc6130aa2) (w 0x14943628ae7933e 0x2bae30c8ae495d3 0x1b04576ca130dbd 0x2bc650986c495df)) (q (w 0x20dc579c8391001 0x17a453548378cc2 0x1b0257ac6a314d7 0x752383c707105a) (w 0x20ac3604af7828a 0xb4a387c7eb0e1e 0x11e257cc5cf0d2a 0x17a42b54afb80c2))) (q (q (w 0x25364a685be95fb 0x2a7e00380bb153d 0x1f7257fc5dd0d81 0x272c29247dd8fbe) (w 0x1ff43a3811c9397 0x15ea580c0290e4a 0x1f0c3f8c8090fe2 0x2c161c38b0388ee)) (q (w 0x1a82583c38708f5 0x1c8c0144a6b94d6 0x9e449a82768e47 0x1a843d9881a9613) (w 0x14004846a8f67 0x2b26564827888d7 0xe1c585ca0d0dbd 0xe1c4ee4b0d8c32)))) (q (q (q (w 0x264e4c9846c961f 0x286e3508a1b08d9 0x2c461c38445073d 0x11da403c809100d) (w 0xbdc1404b1386fa 0x2c5e30886e0962b 0x1b8a58cc6110b9d 0x16ba58dc9df15a6)) (q (w 0x9a434c4b1d854a 0x2c864c086de963f 0x1baa591c9310f85 0xbdc3704b258c72) (w 0x2ca61b7839e964f 0x2cae2a485e90df1 0x2f2596c6430dd5 0x1e2c3bb4b2f8096))) (q (q (w 0x2cc606685248eef 0x1c3e2f4870f13bd 0x20fa599c35d0961 0x207c3f247f18fe2) (w 0x2a5e54b86c0966b 0x1a6259bc69b0d65 0x1c1c4014b3984be 0x23ec3da4b3b8cc2)) (q (w 0xdbc59ec46d11f7 0x1ed25a0c5e9167f 0x97c14447b5903e 0x2d1624e86989687) (w 0x207c1b287e50ad5 0x2d1e03f846e8fcb 0xe7c4c3c98708d9 0x1f9c2364b4986de))))) (q (q (q (q (w 0x1c943fe87368fcf 0x11da39bc02900da 0x278a5a5c68b1582 0x280c2b54b4d81ca) (w 0xd5c1f24b4f8af6 0x24b6496881096a3 0x15ea38fc8270e3d 0x20361c3868b101a)) (q (w 0x2b0653f8ac11575 0x2d4e2a4854b11a9 0x12ac256836107c9 0x2d5e17586d496ab) (w 0x1a2a5acc4070d05 0x2d6e1b7892d925a 0x1bb24d1c5a51345 0xc743764b5d8626))) (q (q (w 0x1f7c4094b5f8c82 0x1ee623687b90d16 0x202c53f4b6186de 0x20bc536480b9072) (w 0x29fe2a48a5a94db 0xa0a5b1c40908bd 0x19825b2c30f00e2 0x2d9e22286130bba)) (q (w 0x9a5b4c41708ed 0x1fba5b5c4db09ba 0x1fc437047ef92ce 0x2db628286e292cf) (w 0x2cc43624b6f8602 0x2cc641887d90992 0xe1c3508abf08f9 0x36c49e802696e3)))) (q (q (q (w 0x182a5b9c4a90402 0xa225bac0230042 0xbe415d4b778306 0x5f41404b7984a6) (w 0x1e46413879096f7 0x1822562c04d1589 0x246a303c607004a 0x182616c82d101b6)) (q (w 0x1a125bec5490af9 0x16a435d4b7f88ba 0x1fae57987ea9703 0x2552579c2db0d85) (w 0x2e408b4b838366 0x35c0974b85824a 0x7441684b878206 0x2e2e2768ae49713))) (q (q (w 0x2436224890d0051 0x2b925c6c6230dbd 0x20b43614b8f89e2 0x25a455d482d905e) (w 0x2e4625b86c092d3 0x2e4e00884870131 0x2e560a3814505a1 0x1725cbc13f02bd)) (q (w 0x1aea5ccc04301b2 0x11e25cdc5a9090e 0x1b4a3e0c81f0f82 0x27d41684b9d85d6) (w 0x7c38a876493eb 0x12cc2544715846e 0x1bee37d8002973f 0xd0a5d0c12b0681)))))) (q (q (q (q (q (w 0x20dc5484ba38212 0x10243424837888a 0x14e43434ba58cfe 0x2ea62ee86c2974f) (w 0x1c6a5d5c4fb08ed 0x276238dc01f0fa6 0x1652137c6e104de 0x13dc3714bad8ab6)) (q (w 0x1bba5d8c301175f 0x7d40ea4bb38a12 0x1c7e38f8028976b 0x9a5dbc1c905a1) (w 0x1b525dcc5fb0bfa 0x15024ddc6d31376 0x43c1694bbb88b6 0x2efe08182d2977b))) (q (q (w 0x206a5e0c0dd05a5 0x35c19f482d905a 0x1fd641787f49787 0x2f1640c897f1561) (w 0x1fe2416c82d0d49 0xf7c21e47f99012 0x156c32285ce978f 0x1a6c5ce4bc987be)) (q (w 0x19fc21786869797 0x10ec2168684979b 0x2f460938344979f 0x1b4a5e9c3df0b9d) (w 0x4b42464bd58bf2 0x1b8a5ebc5410a76 0x207c41e8bd989f6 0x2a8a40ec6a3103a)))) (q (q (q (w 0x26ec1a24bdb85d6 0x12a25eec2eb1377 0x4404c4bdf87be 0x2f8e12f8b7a97c3) (w 0x2e5a5a8c3ff16a1 0x157c4a94b9783e2 0x25462ad895092a7 0x2d92526c55f1499)) (q (w 0xaa45c94b658532 0x2dde1308b769727 0x28025cdc2a91735 0x1a6c3684a018c26) (w 0x2a7e2348a9e97cb 0x2d3a562c04b1589 0x17a454b4b4f8a92 0x2f9e2a58b5a952f))) (q (q (w 0xa37fc6ff0005 0x1c0c00147018e02 0x1c0e38c801e8007 0x7a38bc717003d) (w 0x1c94014401f8e3a 0xa639380288e33 0x40201fc72b007d 0x1d840f641018e86)) (q (w 0x1c763b4825c83db 0xd4a12ec76b04b9 0x1e3c1a947258f1a 0x1c9e408868a86a7) (w 0x1a2a395c80f0d15 0x205434547439026 0x7b640481ec8d17 0x1f323b0c7df0f89))))) (q (q (q (q (w 0x1f7c08047698fbe 0xd4e3ef83528203 0xfa39dc78b0e75 0x20e43e3403f8f16) (w 0x1c9641c87248ed7 0x1f223bdc82f0ef5 0x207c395478b905e 0x1d6e413875a8e57)) (q (w 0x1d2a397c8290e5d 0x20a43ae474b9052 0x1e3641487a28ebb 0x1c723c7c8290f9d) (w 0x205c388471d9052 0x1cc640b87308e23 0x1bfa3a6c8170e99 0x1ff438046ff902e))) (q (q (w 0x1c0e3fe87028e03 0x1e9a38cc7fd0e31 0x1f4c01447a38fa6 0x1d4e3c487528053) (w 0x7a001c7890005 0xc144d8401f8f12 0x1e9e0aa895e8f13 0x175a0adc1f102b5)) (q (w 0xd8a0f8c5cf03ea 0xa8443747c587c2 0x4fc0ad47c7908a 0x173c0f8860e82b7) (w 0x1f362a48a6c8f93 0x17423e7c0230179 0x93c0fd87d383de 0x213403388888fbf)))) (q (q (q (w 0x20264a188ca8ffb 0x1452407c55d0b19 0x146a28ac519005a 0x10ec32c85198056) (w 0x204e17c86e29023 0x20562f485df11bd 0x15aa40bc54b0ad5 0x209e5a9881f8bbe)) (q (w 0x2f2414c81711c9 0x184c2de482f821e 0x2244558888e9073 0x177c472484d9026) (w 0x22fa414c8291287 0x2a2a4d8c8cb096e 0x204c4234a8b8aa2 0x44c03c4be99092))) (q (q (w 0x2fb62cc858c97d7 0x2fbe2eb81f103a5 0x173a5f8c02f0866 0x6042ca4bf39772) (w 0x894114814e97eb 0x2fe6084812e97ef 0x210a5fdc5df111d 0x211a5fec291051e)) (q (w 0x216e5fe885b0526 0x110622184410e41 0xefa5fec1d10c11 0x230a5ffc42d086e) (w 0x174a600c8cf096e 0x94c13b4c038386 0x234c27588c6980b 0x13c427d88ba980f)))))))) (q (q (q (q (q (q (q (w 0xa3c4374c07980e 0x302e3518c0990b2 0x1cbe47e872f00b1 0x1094065803700fe) (w 0x11bc292849308f2 0x21dc43a84b508ee 0x124c37180a305f6 0x1e2c503897f0fba)) (q (w 0x206c40c8823130a 0x21d425a86a11716 0x1cfc47e4c0d90ee 0x29c20a8217181f) (w 0x1494065803701ea 0x124423c86e30a46 0x25fc3ee846f0926 0x208c4c2878b140e))) (q (q (w 0x1a845c5881b1032 0x303444e889b096a 0x11bc3da87ca81eb 0x47406180cb0926) (w 0x14944e187190e8e 0x21fa061c4b50a46 0x3d64418c0701ea 0x21dc44dc4eb10e9)) (q (w 0x3d637780f4981b 0x11b2608c7cd1035 0x30562608c1386e2 0x10741c680030f2d) (w 0x30663818746982f 0x29b441d4c1b823a 0x9840c44c1d9026 0x122410d859d183f)))) (q (q (q (w 0x1ad435b82870506 0x30c14d807d0686 0x308617989088187 0x21ba611c6d10daa) (w 0x46407782fb0186 0x1494371881300c2 0x1efc3eb883b08f2 0x305a061c877096a)) (q (w 0x1e9a612c5490a9e 0x1e9438b83cd0bc6 0x29b412c86ff182e 0x309e3f1841d184a) (w 0x23f4536854f0df5 0x1b7c17d82b50842 0x11dc3b088410dc6 0x28c05080a5184e))) (q (q (w 0x12441b7837106d6 0x26143c5846d0926 0x21d425a869b0186 0x220c42c88771102) (w 0xa8435a40a3980e 0x30a62f181ec8187 0x21c2607cc0f014d 0x6ec2df40a38146)) (q (w 0x28a615c76b0fe6 0x309a051c0f50dde 0xdc41b580cb006a 0x11e4248852506de) (w 0x1f74236846f08ee 0x21043da8a0b0f16 0x1b8c25a883d1076 0x21d4441885910ee))))) (q (q (q (q (w 0x309c42c40f5980e 0xd41a683eb06de 0x124423685250196 0x11e43c584b508de) (w 0x3d44384c2788ee 0x1f1c565838c81eb 0x1cb435b87910dee 0x211402c8873090e)) (q (w 0x1fc065836f06d6 0x1e46237846d006a 0x152c43c864310f5 0x55461447c78a92) (w 0x1e9438b83cd0462 0xadc37d86ff11fa 0xfa43a182590562 0x124405080a5069a))) (q (q (w 0x1edc4c6876b0926 0x105c07787910f62 0x11dc23c85230a4a 0x12d43df87d70fda) (w 0x94c519886e8463 0x18443e3823114da 0x2164440869b0dd6 0x309a118c87510ee)) (q (w 0x208c4c28a070fba 0x21d4350881b1032 0x3034118887710fe 0xade24386b68463) (w 0xbdc07a823110e1 0x264436940a38146 0x167435940f59212 0xfa608c83428463)))) (q (q (q (w 0xa0a3c8c0a51221 0xa8435b47a580c2 0x30362cb86b48f8f 0x309e17e82fb0e41) (w 0x28e28a82ab0145 0x2242614c42b08bd 0x10e41ca4c2d9576 0x30c617c8278985f)) (q (w 0x1382619c5511609 0x27cc2364c3581d2 0x1e863d0871293e7 0x30de46f84451161) (w 0x1a8261cc1691515 0x59447f4c3b978a 0x4742944c3d82ce 0x155e2ab8a6c987f))) (q (q (w 0x1982620c24b0d05 0x26044094c438c2a 0x7c3fd4c458d46 0x165c4ba45f78bee) (w 0x311e25a8ab48ff7 0x312626284c1122d 0x1632625c615120d 0x155447f4c4d8c62)) (q (w 0x31461b78872989f 0x1b4a629c43316a1 0x136407a4c559212 0x12aa07acc2309ae) (w 0x2dce36a86d116e6 0x315e2f584430cc1 0xd0262cc00d0749 0x71c2e84c5b8212)))))) (q (q (q (q (q (w 0x8cc2204c5d8ac6 0x8c262fc6630cc2 0x136451f4c61890e 0x31961b7857298c7) (w 0x148a633c59d12e9 0xda42364c699386 0x31241b8847486d3 0x31ae38f88fd0e26)) (q (w 0x65a636c171032d 0x15240b8862f046a 0x5c651a854b0a9e 0x1a820cbc36f08e1) (w 0x5140e9423594e6 0x2b8a539c58f0c5f 0x18544654ae389e2 0x28d43f04c6f919a))) (q (q (w 0x31ce31188ca98e3 0x18463ac4f108f1 0x1764550887a98ef 0xa0a550ca3d01ea) (w 0x31de348829918ee 0x1bf24adc54f12b5 0x256c51a856f04b2 0x31e603f84788dfb)) (q (w 0x1bf447e84f5138a 0x281c40d87e300a6 0x208c3ee881912fe 0x96c0b849c58d42) (w 0x31ac37e87510ffe 0x11da0b8c8fd0052 0x13140b88425884a 0x271427886df157a)))) (q (q (q (w 0xbdc5508c77108a 0xbe443782fb05fa 0x1d6440d89850fc6 0x20644bf8a071042) (w 0x23f20b8c8810d42 0x107c1e586fd8f1a 0x17842de8ab106d6 0x21ec2a5861514fa)) (q (w 0x290407a85d910fa 0x1bea3acc48f147a 0x15c029871306d2 0x23f46248abd06d3) (w 0x264436b47ff8e3e 0x17e42e783d9138b 0x189c259887d10f6 0x1b7c29186110c3e))) (q (q (w 0x1ffa63dc4f51386 0xa4c0b8815302aa 0x1a3463b884518f6 0x281c4bf87dd0eb2) (w 0x208c3f189850fea 0x21bc350881b1032 0xbdc17e82f905f6 0xdbc1d041719102)) (q (w 0x21640b88a228eb3 0x13c443b417190ee 0x8bc1f485248fff 0x1f7462f8663098a) (w 0x20fc4208155100e 0x18543ff86df1536 0x3d42ec887d10f6 0x21bc14d8a3d1482))))) (q (q (q (q (w 0x216417b82fd05f2 0x21f21f4c69b10ee 0x2a6e43d84c58c2a 0x317e43e861910f1) (w 0x27644378c6710f1 0xdbc0c88873180a 0x152c30a856b0cc6 0x2a842ec887d10f6)) (q (w 0x1a6c51e8a4101ea 0x31de2a5887a98cf 0x1dc4568880718cd 0x1b8c41e883f166a) (w 0x6545504c6789e2 0x20f441f8b35100e 0x21f443d86150dc2 0x28f452080f50bb2))) (q (q (w 0x21fc34d83e918ce 0x220443b885902e2 0x31a2051c0a31106 0x30408e417189ea) (w 0x1c7c0fc874505ea 0x46420d833f0686 0x13c429286df0a46 0x140c50689ec832b)) (q (w 0x106e28189ae87d3 0x1aea4d7c5a30d75 0x1c9a506c4870b3a 0x283c4154aa19262) (w 0x3fc0788524941f 0x31a601a847898cf 0x131c63dcc1b0a4d 0x23f427a81711386)))) (q (q (q (w 0x1e841e64c7d922e 0x320650986e298ff 0x245a63ccc790a49 0xbf417d88fd0be6) (w 0x1d141fa8c3e9907 0x1d160b8871f18fa 0xb7416f8c8313a5 0x1f7436286c102e2)) (q (w 0x2064411899f12fe 0x21dc26186a51036 0x92c1228a72987f 0x21f42cb855b0ba2) (w 0x189c30f887910f6 0x25fc36f89ed0c22 0x23f427a85250faa 0xcf408c85f3122e))) (q (q (w 0xb7416f85d9067e 0xaac36286c105b6 0xbec17e82f70986 0x1f5617c886f0536) (w 0x15c20cac29b0329 0x14c1b4895b02a6 0x245c38f8c6b06e2 0x23f448b85f311fa)) (q (w 0x130c292811b02e2 0x6d430c8c6c86d3 0x17d455a81ed0892 0x8bc1b4801d02aa) (w 0x46419f834305b6 0x13c429286df0a46 0x1c8c38f874f0f56 0x25fc3ee819502e2))))))) (q (q (q (q (q (q (w 0x20d459a87b50eae 0x1f5441888331056 0xbe417d886f0536 0x1af415582f705fa) (w 0x47200ec4c310b2 0xfe4381874701de 0x1f7423684790a4a 0x20f442087b51416)) (q (w 0x1b0400e84f113a6 0x130c36282df05ba 0x27c455a8448836b 0xc3418780310826) (w 0x149408c829b067e 0x148c1fa89170f5a 0x2d1c13c41ed8986 0x14940f6886f04a6))) (q (q (w 0x21043da87710fba 0x6d43ff86e3107a 0x1b0416d82dd05be 0x21fc00e84c30d8a) (w 0x745078877187e 0x7643b8c3f10fe 0x287c3ec883d0e89 0x1b1436082dd05be)) (q (w 0x289c17d82fd0986 0xda61fe845e836b 0x27342b8c9d310ed 0x216414981b50e8b) (w 0x6520dac01d10ee 0x20ac41a897f0fba 0xbdc17e82fb0faa 0x65626186bd0556)))) (q (q (q (w 0xa542f989170ef1 0x1b1436082dd05be 0x6544e9883b133e 0x65643f84c304d6) (w 0x65414aca1d10dd 0x1d1e00e8877036a 0x14941fc806b1835 0xb7c278846d08f2)) (q (w 0x1f7436286c105ba 0x21043da8a0b133e 0x21bc3a3883d1076 0x7443b84c3032a) (w 0x1f542b84195836a 0x1d1e43b81b510fe 0x13c4292808308dd 0x20d43ee84c30f6a))) (q (q (w 0x65443b87471062 0xb7c0f64083803a 0x1b043ff82db05ba 0x1ed44cf87dd0d8a) (w 0x20c41e883b1082 0x21fc0ca828d10de 0x130c42c801d036a 0x17d4361401d90ee)) (q (w 0xfd4390408385ba 0x1b04291817105ba 0x1b8c17d82fd0d8a 0x6d6350887e832b) (w 0x1e9a0f6c2531861 0xbec47e47478bea 0x77c15c475785fa 0x220a0efc2dd0d86))))) (q (q (q (q (w 0x23f200ec0a3003a 0x43c25740a39892 0x124c1f684968ef3 0x1f56050849287db) (w 0x149a507c2f91251 0x287e2228ad9019e 0x3bc08e84431831 0x1f5208ec5250a46)) (q (w 0x1de425444b98972 0xd541d383748ef3 0x29ce41784ae8fab 0x16321a7c34f0719) (w 0x2c6a589c59d1626 0x281c3cc4b1b86fa 0xe143f889ec9833 0x152446e43858c56))) (q (q (w 0x30c61bf84768fe3 0x11dc60ccc19073d 0xd5c1ff8374987f 0x15540b2857c9893) (w 0x31ae57386c082cb 0x31e42374c6d8a46 0x320e3da8a0b0fba 0x27642f48a8f12bd)) (q (w 0x1ed45a38478951f 0x19c4224b479416 0xb742f886c2990b 0x322616f86c4990f) (w 0x111c645c01f0f5d 0x323e2a88a6c991b 0x66c0cc82070471 0x66e30a86e08333)))) (q (q (q (w 0x315411cc2f116d5 0x176436b4c559846 0xdbc53e4c918966 0x325631086e09927) (w 0x152c3954c9785f6 0x326e02884709933 0x327653e89eb1561 0x315661184dd18a9)) (q (w 0x1b7c558861911a9 0xd742188394993f 0x23f44ad8a349943 0x1d6600687589947) (w 0x1242652c42908c1 0x93a653c82b0ed6 0xe0c5854ca983f2 0x92c1a04cab8c3e))) (q (q (w 0x32be318858e995b 0x2fba658c4ff13d9 0x154448a4bef8d2a 0x5f414f81ac922b) (w 0x9e4109827a835b 0x108c07f88fc84f7 0x32d62af800a9967 0x1fac3314cb78aba)) (q (w 0x17a4109820913b2 0x245c65947eb8c32 0x81c06a87149973 0x1b0c33181e707ee) (w 0x15ac4ec8a8f0d82 0x2b444cf880712be 0x20f441d883f166a 0x2a3e30c85490bd2)))))) (q (q (q (q (q (w 0x108c1f884f1088d 0xfcc29084469977 0x15ac49588330d82 0x198438f87ab1976) (w 0x1fac07f85490bd2 0x1b7c21183870dc2 0x32e265dc619151e 0x32f61fb80d503ce)) (q (w 0x257c2b586c10d86 0x20144018b35133e 0x1b7c2a485e91976 0x186454786e10fd6) (w 0x1ebc1b784468fd7 0x79c00f89c30a42 0x257c361866101aa 0xfdc3f1899f100a))) (q (q (w 0x2d3c38787ed15a2 0x2a3c36f87eb0af6 0x14862f485490c32 0x9a387c55b1899) (w 0x12ac25880e90802 0x1a445ce47eb8d1e 0x270e3f18802900b 0x83610681370379)) (q (w 0x1a8a547c1030a79 0xb625cec66112f6 0x215a626c2d303e6 0x29b43b74cbb80ce) (w 0x20c459a856a997f 0x330e22e85449983 0x23fa662c3550735 0xf02663c3890716)))) (q (q (q (w 0x2c8c2bf4cc98b46 0x843064ccb88f6 0x1d8455d4ccd8046 0x333e03382790eea) (w 0x33461b8836b1221 0x2b62669c6910d69 0xc2c3774c6b98d6 0x335e2ce839499ab)) (q (w 0x1bb266cc58f0b2a 0x17e42e74cdb8c86 0x337e2ce86b499bb 0x33863a1876114f5) (w 0x1502671c8310d85 0x10fc27484b30232 0x15342a786f699cb 0x33a6286893899cf))) (q (q (w 0x33ae08a810f05a9 0xd0a676c4cb1569 0x46c2944cef825a 0x159c236411b8892) (w 0x267c360898514da 0x33c60e785d08acf 0xa1a679ca270d85 0x2eca67ac179061a)) (q (w 0x120c6524cf78616 0x3296096853f0a82 0x32aa67cc2410459 0x13d436f4cab8a06) (w 0x3442374cfb8c3e 0xfcc2364cfd81aa 0xbf45d74cff87e2 0x340610f824e975f))))) (q (q (q (q (w 0x2b5e309855115ad 0xc2c681c2eb05a1 0x341e28786ee9a0b 0x341a684c38714f5) (w 0x173416c4d07862a 0xb82685c0b90962 0x29aa686c7030f02 0x1ac23c4d0f8986)) (q (w 0x2576153895c9a23 0xf2a689ca270d89 0x132c3604d158696 0xbdc04e82d29a2f) (w 0x346627686e30926 0x1a9455fcabf08f5 0x347601b80a69a37 0x1b8a68fc3f70d81))) (q (q (w 0x3486180827901fa 0x348e16d84b30d89 0x163a692c1870b29 0x8842c74d27830e) (w 0x34ae30a89549a53 0x11b2696c0571579 0x13ac55d4d2f8986 0x34ce1b586fe9a63)) (q (w 0x1bb269ac59f0d71 0xe0c23b4d37844a 0x75416b43838a06 0x73c18e82d89a73) (w 0x34f611085d09a77 0x1b1269fc4bb08dd 0xdac2364d418976 0x21c67284789a87)))) (q (q (q (w 0x1ce43b0846d18b2 0x1dcc3ba89850f3a 0x2442043c00d0ede 0x1064224473986ce) (w 0x105c22547738a52 0x339612b8a6c8eeb 0x1b8a6a2c1630511 0x1bd2079c0f101e6)) (q (w 0x173a6a3c6490a22 0x6b26a4c4a90876 0x18d42e741ad8b3e 0x1ad26a6c3df1a97) (w 0x13ac23c4d4f8d36 0x354e18d86ec9aa3 0x2bea6aac44b073d 0x13ec23c4afb89d2))) (q (q (w 0x356621f83bc9aaf 0x1d26adc6230dc1 0x35761408285061e 0x34f60c482291a79) (w 0x15f26afc50313d9 0xe1c3ac4d459a8a 0x358e28486ea9ac3 0x359603284fd08f1)) (q (w 0x2ac26b3c4eb08ed 0x42c03a4d6989f6 0x156c3238cf09ad7 0x35be2d286ba9adb) (w 0x1aca6b8c4810461 0xa1a6b9c5a30902 0xc145f14d75852e 0x54c4884be3852e))))))))) (q (q (q (q (q (q (q (q (w 0x108c23c4d7782aa 0x13c42914d7988f6 0x156c32185949af7 0x35fe071812e9afb) (w 0x2f206fc0df0681 0x29bc3504d8181b6 0x361627d86de9b07 0x361e07480dd05a9)) (q (w 0x11da6c4c70d08ed 0x19c42743498692 0x9de13b827902d2 0x2c0c13cc61310f5) (w 0x362e439887d070e 0x35ea6aec6971ab9 0x29f2221c4430982 0x2d726c6c6a3126e))) (q (q (w 0xc543774d8f8c9e 0xad42dd872a9b23 0x1dac41884930922 0x92c19e4d939056) (w 0xcfc08f80269b2b 0x17cc544411f9b2a 0x36560bd858e9513 0xbbc4f14d978b36)) (q (w 0x303a6ccc6d50da2 0x125c24880f70192 0x278c17686d28193 0x13766cc84dd16d6) (w 0x148c07b82171219 0xdbc24986e302e2 0x1e2c4bf87dd06e2 0x20644118b8b1436)))) (q (q (q (w 0x243627686a11036 0x256c053825914d9 0x1c8c47e87410dfe 0xdc06282170e32) (w 0x124c371842101ee 0x2fa607c78b0922 0x3a40134d9b81ae 0xb432b4d9d881e)) (q (w 0xef26cfc22b064a 0x1c4a6d0c4890026 0x1b0436285ef05be 0x8261048c949b47) (w 0x325613282670015 0x17140ff89190c11 0x7442ea49198ac6 0x369e2ed85bc9b4b))) (q (q (w 0x16946d4c29f0d69 0x36b6126867e9b57 0x1d46014875102dd 0x36be1df8cc50781) (w 0x26c04c804100f5 0x976380825c8083 0x61a6d8c97f1359 0x2fac0274db3972a)) (q (w 0x29b43b7892897d7 0x36de1298aa09b6b 0x15ac6dcc7e30f7d 0x36ee1c3836f08ee) (w 0x2d3a6dec4c314c1 0x270c2b54dbf870e 0x270e222836f0cc2 0x130c401899f15fd))))) (q (q (q (q (w 0x2ec2574b6796ce 0x370e1ad83789b83 0x1b426e2c4c315fd 0x13a45824dc78d1a) (w 0x372e25d86c09b93 0x297a59ec5dd1679 0x322c2244dcd8bd2 0x246048805e9b9f)) (q (w 0x15b26e8c5f30d81 0x2ec16b4dd38bbe 0x1a8449b856e9bab 0x37662fc86d09baf) (w 0x28ba6edc5db154d 0xf842544a2f92fe 0x106421386609bbb 0x24be234892e8833))) (q (q (w 0x106e503897f0835 0x2dea212c4270849 0x141423c4427852e 0xbfc3704ddf80ca) (w 0x111c3344de18c42 0x379623386989bc7 0x173a58bc2f7162d 0x124436083c30bb2)) (q (w 0xa0c60f82869bcf 0x1c1e38387be983f 0x11e26f4c1e718c9 0x299a6f5c6e301f6) (w 0x1f0441e4ded89f6 0x37be41f86e08f83 0x286a6f8c161029d 0x33141df4df386e2)))) (q (q (q (w 0x1c1c23b4cc59992 0x2df2383c4f10986 0x37d631686e10426 0x1efa6edc54b1bb5) (w 0x4c42b64df794da 0xd741ca4df98a9e 0xdbc2618dcc9bf7 0x37fe18586ec9bfb)) (q (w 0x5d41404e018c66 0x38164c2846c9c07 0x1742679c2db19e5 0x15246de4e0783a2) (w 0x38260a381869b7b 0x20d2705c4f513d9 0x28a641c8311906 0x1e7c1cf40a38c3a))) (q (q (w 0x383e17c8c049c1b 0x11da708c253191d 0x1cec3dd4e1389de 0x1eee0228d6a8e77) (w 0x1632518ca310061 0x1a343758597086e 0x385632680309ad7 0x221a70bc3210646)) (q (w 0x8843174e199682 0x33d614b8cf48c5f 0x2fd26d2c5631b49 0x18f46cb4bf58abe) (w 0x2a662a88a989b2f 0x30925f8c43b17e1 0xd3460b435186a2 0x30962a58da6982f)))))) (q (q (q (q (q (w 0x29826d3c6db0039 0x8c2714a618a92 0xbc32944df89be 0x16d441344e38ca2) (w 0x194e04e82d88ca3 0x6c2413c2290061 0x4444ac4e1b8022 0x17642e788149c3b)) (q (w 0x2b7e56f857a9c3f 0xee2710c12d0a85 0x1a6c4404e238b52 0x389e11586549c4b) (w 0x299a714c2a70679 0xdbc2228c199832 0x27dc2bd4e2b870e 0x38b618a803093ef))) (q (q (w 0x1baa717c64b0dd9 0x192c5ae4e318c92 0x38be1908e2e96bb 0x38ce16c81450311) (w 0x10342e74e35853e 0x10b421983b90f92 0x73c3044e37886e 0x255a304c6910d1a)) (q (w 0x102c2734e399542 0x295425884a901ba 0x10a41fe84629c77 0x37420384e688c7) (w 0x118e23184b10952 0x104271ec1cb05a1 0xeb42084e3f86ee 0x12ec45d43a98752)))) (q (q (q (w 0x9e443c43ad8986 0x15242b5427990fa 0x21e459588729c83 0x11405e4e4390fa) (w 0x391e2f488a29c8b 0x2f2724c02109cd 0x392e25884a901ba 0x28dc3604e4d8d1e)) (q (w 0x15ec58c887a946f 0x1a3443c854912ae 0x2c6620083e492af 0x1c1c44184e91491) (w 0xdf434d88810bd2 0xe6c0868b329c9f 0x1bbc31c863f12b2 0x220c43a887d0dd6))) (q (q (w 0x13a427884eb1c9e 0x1d84347837d08ee 0x21c4129886e9667 0xc8c728ca371c9f) (w 0x21ec01885df063e 0x18e4320863f16a6 0x22043758a110dde 0x81c6634e538d36)) (q (w 0x198c09a8e558072 0x26cc2378b7d12ae 0x2cd43da8ad1100e 0x2bfc51b88311066) (w 0x10d4324860710f6 0x21e42a483150062 0x220443e85e90986 0x395e11586110d36))))) (q (q (q (q (w 0x152c4388253146d 0x21bc018887b063e 0x395c70b864d0c86 0x17a437786eb0456) (w 0x22042618e5310fa 0x13cc4418e538d36 0x21d272bc4e909e2 0x18fc7164e598962)) (q (w 0x12041dc4e5b8456 0xcbc2a14e5d8b46 0x398624089af1cbf 0x21cc731c36f1b7d) (w 0x21e443d85df1cc2 0x184431d842f0c6a 0xf0c25d8e589ccb 0x1fe43d8894f08da))) (q (q (w 0x1a3c2a58727146a 0x203272cc69b1102 0x21ec31888790a92 0x2036308836f1cb2) (w 0x2034439845d1cc1 0xc24437887104a6 0x3994018810d061e 0x203634d88810456)) (q (w 0x33241df83551489 0x14ec15382a50026 0x168c22e8481135e 0x39661c38a989993) (w 0x18dc730c87910f6 0x18d47304e658c7a 0x258c73280310c76 0x494259846d0f62)))) (q (q (q (w 0x39861b785430a76 0x21ec1c385df169d 0x18ec31a8e6590f2 0x18dc7324e678c22) (w 0x399c30880310c7a 0x18c443d4e6590e6 0x358436388790bbe 0x1edc3da879d1062)) (q (w 0xb6c126846d10b2 0x150419f83430966 0x1abc4228e65024a 0x21cc1b78e61090a) (w 0x1a6c440880d1992 0x12cc4c38c589cc3 0xa9429f884510b2 0x4941a186af054e))) (q (q (w 0x21cc1b7863d0062 0xe1c4fb49879992 0x19cc4c388790a92 0x20347338e61087e) (w 0xdbc34d88810c22 0xe52406ccc910e6 0x207a4c3c3df07c2 0x2c8c2be481f8a96)) (q (w 0x211442c81691576 0xa6c15382a510de 0x143c320803093ef 0x27dc35d4b238876) (w 0xe1c43984810b46 0x1b7c41e8ad10af6 0x1a6c440852110fa 0x398643c85490c22))))))) (q (q (q (q (q (q (w 0x30ac249865310e1 0x2bfc41586538ed6 0x192c25d85e910f6 0xc443a887d044a) (w 0x143c28486e91646 0x21e42a48e611106 0x13a434d88810d22 0xc2591c43b0c22)) (q (w 0x30ae21d850f0c9e 0x17a443d863110f9 0x21c2730c6c114ca 0x1cac732c2d1055e) (w 0x34ac361854b05b6 0x191c43e881510f6 0xc4112822b0c7a 0x398425d88750a16))) (q (q (w 0x20f441d899f0fea 0x2c8c61588830dbe 0x220434886110876 0xb42591c4e90d36) (w 0x163c283850b1392 0xabc2ce887510e2 0x21cc16d84bb0366 0x324c36186c11a56)) (q (w 0x2cd4395899f0fea 0x152c558883d1076 0x17a427486910d1a 0xcf2615c69b1102) (w 0x8642c78d2b8d5a 0x398634682210446 0x1a443468181029d 0x4b402f8bea9ccf)))) (q (q (q (w 0x1a3c4e481850682 0x399c0058cd90d22 0x183c01081ff03f6 0x174425283d907c2) (w 0x1b0c16d8e610bae 0x220443e85e90d1a 0x141c28580310d36 0x336614d828097d7)) (q (w 0x21c4409886f030a 0x25fc37182f70c12 0x142c0188beb1056 0x2fae27486910a0e) (w 0xf9c3c68d430799 0xf0c07b87c911fa 0x124424982170c3e 0x25fc3b586e30dbe))) (q (q (w 0x1b04418882b0f6a 0x21ec5f588750976 0x1a3443e85e91856 0x1a6c4408b2309d2) (w 0x85c2108a5697d7 0x1dac37186df0922 0x7bc3174a5792fe 0xb6c33f85d105a6)) (q (w 0x20ac3608d410bb2 0x1a4434685b514ae 0x11da615c4bb0cba 0x21ec53288311416) (w 0x3b408a810f1856 0x13a443a851d0976 0x30ae34d88810db6 0x1174439836f187d))))) (q (q (q (q (w 0xc410d8685087e 0xdf421b8c2b0a16 0x2fac2cb858f0b1a 0x2c8c274868d0aea) (w 0xdbc1c38c1897d7 0x306621f845d10e6 0x168c2ec8dbb10e5 0x30ae2a486850d06)) (q (w 0x2204290824510f9 0xb4c4384c3f8d36 0x1b8c2498d9d056a 0x12044bf876b0a8a) (w 0x1b0451b88731056 0x43c43a84bb1242 0x152434881090a16 0x306461581fb0bb2))) (q (q (w 0x1a6c440852110fa 0x13a45918beb10f2 0x20c43f28e5c9b77 0x12ec49086c110e6) (w 0x152421b850710ea 0x13a4290887d1832 0xc408a8dba8fcb 0x30fc33e85d90fca)) (q (w 0x148443e8c191856 0x2fac43c869b1102 0xc23f2c4e91646 0x21d40848dbb8a0e) (w 0x248425984bb0a8a 0x1f9435585a310e6 0x21f460c8c2b187e 0x22045f588790a42)))) (q (q (q (w 0x1f9659184e90d36 0x1bb45f5c3130061 0x1f94441850d0a1e 0x174443d47e59646) (w 0x1b0453285d91647 0x88c371883b133e 0x1a6c440868d05ee 0x30fe695867e9833)) (q (w 0xb6c43e85d10432 0x35042ec85e910f6 0x12ec34686c114ca 0x28da695c69b1102) (w 0x176415a80a512b6 0x1a3430485cf10e2 0x397634d88810976 0x21c42cb8d2905b1))) (q (q (w 0x188c6c9887d10f2 0x23f472e887b0c2a 0x10841e1809d01ee 0x1b8c36f84910926) (w 0x34ac415897f0ed6 0x1a4434684bb1832 0x34a6102869b1102 0xdf4437827308fd)) (q (w 0x165c2c7858d030a 0x2ac4311887d10f2 0x282c4bf86e30dbe 0x299451b88311056) (w 0x2204346854b0bbe 0x38448d4d2b8d36 0x88410d833d0686 0x204c437829b0502)))))) (q (q (q (q (q (w 0x182443886910d1a 0x21f41228c3e8c13 0x1b144f885d905b6 0x182441d899f0d82) (w 0x220460c8d2b10f6 0x2aec4224c198d36 0x30fe14d82a710de 0x36c48d81c3004d)) (q (w 0x8f40134d2b8d1a 0x30fc19f833d0256 0x12ac25483d91a56 0x34a443a8c190966) (w 0x1a3c3f286eb1106 0x2a61fc83d1416 0x2cc05d80271232 0x6fa48cc3e107b2))) (q (q (w 0x94c53682c10a9e 0x1c6c186875f10de 0x1b0c48c887105ba 0xbdc11185d10bb2) (w 0x20ec4cf877b187e 0x132c10286910d1a 0x12a434d8881099a 0x306425984ab013a)) (q (w 0x1bac4418d2910ea 0x30fe2da868f0fca 0x30fc37182f70c11 0x18263f286eb1106) (w 0x30fe43c85970b1d 0x253c30a862310fa 0x2724371883b0fea 0x1a6c440868d05ee)))) (q (q (q (w 0xb6c0d98e649a57 0x267c3fa8a810b82 0x1a4441e883b0e56 0x1a6c44085df0a96) (w 0x86c5d283e49b27 0x165c2c6858f06ba 0x2ac4311887d10f2 0x21ec6958d930dbe)) (q (w 0x12cc25483c30c12 0x1a3469488751832 0x1f9437588830d1e 0x12cc53f4c19805e) (w 0x163405e88790956 0x804003835d05a2 0x18341f28ccd10e6 0x1a145d2867f08ba))) (q (q (w 0x1a3c34682210436 0x13ec43a802f0d22 0x1f9437588831832 0x1a6c440887b0bbe) (w 0x21644a38dac9a53 0x21c43d382d10166 0xb6c15684ab122e 0x2a0425984cb099a)) (q (w 0x2cd439588330d82 0x356c4a787f70ff2 0x34a42c788790c46 0x21d4348868f0d1a) (w 0x140c28288fd09f6 0x1f9437588831832 0x21ec2ef854b040a 0x1e9e1e1869b1102))))) (q (q (q (q (w 0xe1c4a3c623169d 0x21cc43c836f1a53 0x220c3d385a30b2e 0x21ec2ef87e50dd6) (w 0x19923d3c69b1102 0x1334223891703c6 0x324c3608a810996 0x1fd459a88331006)) (q (w 0x18544a787f70ff2 0x23f41e187a710fa 0x814282871f0f56 0x1bac4418c190a06) (w 0x21ec2ef88770fca 0x6f2223c69b1102 0x16fc370813b0566 0x1e9e6a186fa8ccb))) (q (q (w 0x11ba401c25b04b2 0x4d42b64c198072 0x200c59a8c190e3a 0x28dc53288310f6a) (w 0x1a6c440854b0bbe 0x95c12a87a68e3b 0x152c2ef8a370e3a 0x220453288310f6a)) (q (w 0x3ec23f471d8d36 0x23f223fc5050dc6 0x20c4505847f0e3a 0x18a434d888114ca) (w 0x165c2c6837d0c4e 0x21e4346861510fa 0x1f9437588830c46 0x1164240853a8c53)))) (q (q (q (w 0x10c41ae83e5072a 0x12cc25d88750952 0x21e42cb858d0c52 0x1a3430a862310fa) (w 0x21ec34d88810d1e 0x1c763f286eb1106 0xf4400581c5004d 0xb44223803107b6)) (q (w 0x21c405c80b30176 0x20cc54082db055a 0xbdc3fb87f90e56 0x147c34886e1129e) (w 0x152c2da86eb1106 0x21d425483c30956 0x1f9434d88810976 0x16d438e84b30d1e))) (q (q (w 0x9a314c629088f 0x1344332871d83b2 0x23f4254875d09aa 0x14141e1820f10ea) (w 0x253c2df850309f6 0x1fe431486df0dc2 0x111c5328a371066 0x1f9437588830d1e)) (q (w 0x1a6c44085df0a96 0x1c4c3ad81bc888f 0x84409d82af03ba 0x12a41e185c1129e) (w 0x132c25d84cd10ea 0x1fd43608a810966 0x20f441d872b133e 0x1a3c2a585df088e)))))))) (q (q (q (q (q (q (q (w 0x111e34d88810fca 0xb42314c13b037d 0x17441158bf703fa 0x9c00581cd1232) (w 0xf7c1ec83e10062 0x2cc05c86910d1a 0x33e40b046658176 0x1bac44147a7827a)) (q (w 0x246643d86231007 0x1bac43e86151105 0x246443c858d0b2e 0x21da48cc87b0d1a) (w 0x2bfc2618c19888e 0x1a6c44087f91066 0x34ae254887499f3 0x220434784b30976))) (q (q (w 0x2ccc60c4d438d36 0x324c439859d0b1a 0x299441988351256 0x33e44a783c31a86) (w 0x1a6c440868d0c2a 0x2ccc41a4c199006 0x163421b89c899f3 0x364e08a868d0b1e)) (q (w 0x21dc25d850910e9 0x21cc1b78dfd1b9a 0x22043768d930b3a 0x397660c854b0d36) (w 0x37f4730c7e510ed 0x1a6c440859d10e6 0x1c1c43b4e658a96 0x39942c6837d0fca)))) (q (q (q (w 0x1a6c44085df0d1a 0x39744414c199832 0xcc37b4c199832 0xd8c0ab800b0e92) (w 0x6441e181b3029e 0x4d40ed816306fa 0x198c4a7895502a2 0x1fe44d98b7d0af6)) (q (w 0xdac59a8ad1100e 0x28dc418883306ca 0x21dc2618a651b9a 0x1a44347868d0fca) (w 0x197413c85df0a96 0x1a6c44088790b6a 0x148444186eb1832 0x1a6c4408c1910f2))) (q (q (w 0x6ac35783b88067 0x8bc0c888590b52 0x5440b18365087e 0x2df46e686610cc6) (w 0x21e44ab89b306fa 0x16d432e86070bbe 0x2cd42a58dfd10e6 0xf0c403883115a2)) (q (w 0x299441987f9129e 0x220401986110986 0x3b472947498d36 0x1d24327864d0062) (w 0x220a4abc8770066 0x20ac4bf89571526 0x220443b84c314ca 0xd946e649578d36))))) (q (q (q (q (w 0x10d42178d430772 0x1a342c882290cae 0x167434d88810a96 0x197427189570902) (w 0x6f260cc5b50066 0x1d7406d84d10e3a 0x23f416882d90952 0x13ec281887110ea)) (q (w 0x11fc1e1813b0566 0x253c4aa86e10dbe 0x20ac50587f912fe 0x299451b88311066) (w 0x177c2a586910d1e 0x22044ab80330c22 0xff429d447f8d36 0x11fc2598d4307ca))) (q (q (w 0x195c10282250456 0x30641be8439071e 0x197427189570902 0x11fe44185b50066) (w 0x1fcc6a183c3129d 0xdbc64987e11b9a 0x1a6c440847f10e6 0x11fe01986110a96)) (q (w 0x12ac38ec10d0061 0x12ec6a18875086a 0x1a6c440868f0966 0xc7c7274c198456) (w 0x8ac71380311c2e 0xd9471188589c2f 0x2df46e686630322 0x10bc32688791366)))) (q (q (q (w 0x21cc2408e170872 0x2cd456888071926 0x299451b88311066 0x255c23f86ef1832) (w 0x22042ef854b0b6a 0xcc308865d0d36 0x6ec16c887088ff 0x43c4aa88750366)) (q (w 0xc43fc876b0a26 0x299432788331056 0x1f9443b84c30e92 0x1a6c44086910dd2) (w 0x11fc21d84e90c22 0x1f9428d41bb8066 0x10ec0dd86570056 0x16d432e803308fe))) (q (q (w 0x6ee5768a648067 0x1a6c44084c31cc1 0x152c348865288ff 0x13a434d88810bbe) (w 0x20ec373465388fe 0x18440dd474994da 0x11fc274869b1102 0x26ce0c2858e92af)) (q (w 0x13a434d81bb1101 0x33e43604e1788fe 0x22042ef87e510ee 0x165c2c6847f0d36) (w 0x1a344ab803310fa 0x220c70b862310f2 0x33e670687e892af 0x2fb25a7c36f169d)))))) (q (q (q (q (q (w 0x111a599c68d1666 0x21f44ab8883101a 0xdf448c44478066 0x13c40dd87070c22) (w 0x255c22388770986 0x22042ef85b51106 0x396c37744478d36 0xcc43e84470dd6)) (q (w 0x121c1268012901b 0x9c20683b9077a 0x168c33e81fb199a 0x21e44908c2b10e6) (w 0x1a6c21b842d1ad6 0x13a4019887d0b6a 0x2466223880d08fe 0xc45af83211ca1))) (q (q (w 0x152c37681151232 0x21f434d88810bbe 0x111c406847f0066 0x194c0d985be9233) (w 0x152c419882b0ff2 0x184434d88810bbe 0xc428988750dd2 0x10ec019887d0c82)) (q (w 0x21d45c8880d088e 0x10ec32080310a26 0x1a6c44085df1232 0x1f9443b803310fa) (w 0x2112019c447101a 0x21d42438b911906 0x1a345f585111c6e 0x11fc274803310f6)))) (q (q (q (w 0x21f42f486ed022a 0x1f9443b869b1102 0x12440628c7e888f 0x1dac3a3846f0926) (w 0x20ac1b58b350f6a 0x2e441f38dcd1062 0x144421988750f92 0xcc43d868d0826)) (q (w 0x22042f4847f09d2 0x21dc43e85490d36 0x16a442c8beb0fca 0x1bb408a8879088e) (w 0x111c2ce8d92888f 0x27cc56c44478dda 0x21f4223887306de 0x1f9443b847f09d2))) (q (q (w 0x194e2cb8d92888f 0x2482406c5d914fd 0x194c43c847f09d2 0xc2329c4470dda) (w 0x173c2e884330446 0x454019887b0d1a 0xde42438da09233 0xcb412680090d76)) (q (w 0x10dc2168bcf17e2 0x1a3418583130062 0x4543f2803310f6 0x21cc48c85fb0b46) (w 0x21ec22386ed0ca6 0x32c39744478066 0x31a407d807f042e 0x31d454889d30a4a))))) (q (q (q (q (w 0x25fc20d87dd08de 0x20ac41a87b51416 0x1f9443b86c11062 0x111c441847f09d2) (w 0x292a329c69b1102 0x169433f472f82f2 0x73c43887e5003a 0x17a443e84470432)) (q (w 0x17642e8869b1102 0xcc43d868d0ca6 0xf64248887492af 0x20ac3b582e9004e) (w 0xb4c0e482db0d8a 0x220423f84e90d22 0xf0c48c85d10d36 0x10cc4ab8031021e))) (q (q (w 0x21ec32985d90b9e 0x36b248cc68d0066 0x2464438801d0b4a 0x17a443e85d9088e) (w 0x1f9434d88810ca6 0x44c08a8282888f 0x148443e46538d22 0x18dc48cc8791106)) (q (w 0x21c24abc6470c96 0xb4c12689f3803a 0x267c36282db0682 0x18cc44186df1076) (w 0x184423f84e90d22 0x43c08481150fca 0xcc43d89570062 0x111c21d869b1102)))) (q (q (q (w 0x27de2a489f69857 0x20cc11788070cc5 0x21d44fb8b910686 0x220c321851310f2) (w 0x30ac43e85e915de 0xc443b81150212 0x184421d89570fca 0x2204274847f088e)) (q (w 0x111e019887b0d36 0x192423fcd910061 0xcc43d8957088e 0x2bba3f2c69b1102) (w 0x111c34d88811832 0x30ae3f288830c22 0x4944cf8af3067d 0x130c36f88771076))) (q (q (w 0x2bce34d888115de 0x130c43b81250a7d 0x2bcc3578aef0966 0x21e432280311856) (w 0x111c3f288830a42 0x21ec4ab86110bd2 0x1abe34d88810066 0x111c43c85211005)) (q (w 0x1f96357869b1102 0x1632401c6ab0a75 0x1a342308803072a 0x30ae092803095e7) (w 0x2bcc240853f0c12 0x21d41ef83d907c2 0x130c25d8d4310ee 0x1974019887b0966))))))) (q (q (q (q (q (q (w 0x220435784470fca 0x2c4c4394c7f8d36 0x1b044188a0b1682 0x1a3435787e518fe) (w 0x1abe34d88810bd2 0x1f96348868f1a15 0x28dc3318df91ca9 0x3b42a48b7d0af6)) (q (w 0x190c324803110f2 0xcc43d861112ae 0x201c4188ad1166a 0x22042f486c11066) (w 0x2c4e22386eb0d36 0xee4308843f0cc1 0x20cc403868d0b1a 0x16741b285e90d82))) (q (q (w 0x1a6c440852110f2 0x333617c886e98ff 0xa6c1538c8510dd 0xdf423d8c858d76) (w 0x1674505846d18fe 0x2c4c441852110f2 0x120441887b508de 0x17a43608e5710ee)) (q (w 0x21cc357869b1102 0x1abe34d88811682 0x111c3758c190ddd 0x306608185409627) (w 0x200c2c88af3104e 0x12ac346839508c2 0x40c29f48038d1e 0x130c43b89570062)))) (q (q (q (w 0x1a3c25984ab07be 0x12ec43a803310f6 0x111c6a1869b1102 0xbe41298ac895e7) (w 0xa6c437847b1593 0xdf464286bb0516 0x16742408af30b1a 0x220c29088791006)) (q (w 0x12ac33288711626 0x21d41ef83d907c2 0x130c25d8d4310ee 0x1a3c34686af0966) (w 0x1974223803310f6 0x12aa357c69b1102 0x10a41b448038cca 0xf3c1a986fa86d3))) (q (q (w 0x132c3f4825904b6 0x152453f856b125a 0x9a1e7c38706de 0x173c38983d90182) (w 0xf3c2ec85f30bea 0x1a340e781c310e2 0x2844441838707d2 0x21e434d8881088e)) (q (w 0x21ec357887d0c6e 0x21c2214c8750066 0x2ee41e784d51006 0x10a42eb85d10bb2) (w 0x1c1447e871f0f52 0x182427d850510ea 0x1a3c34682050c6e 0x2844441838707d2))))) (q (q (q (q (w 0x21ec22386af10fa 0x21e434d88810066 0x10a61ef8874879f 0x1a6c44084bb1a86) (w 0x1826223803310f6 0x1764401cbd310e9 0x18244908a7f09f6 0x2844441868d0c6a)) (q (w 0x21ec22386af10fa 0x23fa579c8790066 0x11ec09a82150076 0x28d4392857f0af6) (w 0x1f9c3d88963140e 0x259a09ac54908da 0x1c7c43882fb0c5a 0x133425587130cca))) (q (q (w 0x1a3c1e181350966 0x284444183e90a92 0x21ec22386af10fa 0x17d42f988790066) (w 0x2b7a392c69b1102 0x1a342e78d430c22 0xcc43d84470a92 0x259e43c838706de)) (q (w 0x1c9409a84bb10e9 0xdbc2ec89670786 0x2844441838707d2 0x21ec22386af10fa) (w 0x21e434d88810066 0x1e7c3d78d54826b 0x18b426587e90e0a 0x4d45a78a7f0ad6)))) (q (q (q (w 0xf3c579803101da 0x22041b7838707d2 0x220c43c85490d36 0x111c357887d1422) (w 0x4d643b803310f6 0x48c66281a50025 0x1a1c4ab86350062 0x150c0718bb90cfa)) (q (w 0x120422e86bb0a76 0x21dc09a88730b46 0xcc43d869b1102 0x48e357887d088e) (w 0x19fc21f85d918d9 0x17d46e741358d0a 0x35ec1b880d10716 0x11bc23b86c10d8a))) (q (q (w 0x282c4cf87dd08da 0x20f441d88410f6a 0x69626184f11242 0x173c438866505a5) (w 0x176416d82ad10ea 0x1b04362836b181e 0x29b4156c46d08de 0x1a443468985133e)) (q (w 0xbdc27884c30a92 0x694548861113a6 0x48c34d888110f2 0x1abc43e8a111106) (w 0xf3e019887b088e 0x11242f988fb19fd 0x35ec63387050f5e 0x357c31683cf0fae)))))) (q (q (q (w 0x24840d289d31522 0x21e409184c309e2 0x1abc43e8a111106 0x2204019887b088e) (w 0xab42b341238d36 0x261431886910d1a 0xbdc36f87bf133e 0x11dc505883d0dc6)) (q (w 0x48c2cb870f06fa 0x2844441869b1102 0x21ec22386af10fa 0x33241ca41a58066) (w 0x350c304887706ba 0x1a6c44081a50986 0x21f409185970e1e 0xcc43d84470d5e))) (q (q (w 0x176421f867c834b 0xf3e088804e855b 0x12ac3f580e705a6 0xc400580270cca) (w 0x5140f7862f07c6 0x19fc1ae83fd0442 0x1a4434785cf0ba2 0x1a34318858f088e)) (w 0xcc43d870f0856 0x1abc43e81230b2e 0xccb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,224854557343762),(14,139653010489403),(15,224855228514332),(20,222656339492894),(25,16712114283),(31,15975105562108967944211),(32,65288783480752204265234568),(65,208915598368813),(67,770066709206390764203665465366),(72,119309428031637),(81,279808000370456427567348285470),(97,1121530463204597913),(100,7017946483096804039786753329315858),(111,855787295105851541),(121,210015244001311),(122,139104597401819),(128,129660762420795607546544150),(141,58492846981491014014633025383424040985),(142,7139687984254186013067531390222359),(143,8892249482318210072735),(145,16712114406),(154,596759038581902315398909116508),(173,11476992165),(178,1612349146650714147),(184,14094897809208430526543),(202,63478344985927296229721284363619360796),(203,22817611796),(204,752757008528485587979675664392),(205,1720444884228071486),(210,16712114270),(214,9187518980837935972488),(218,3080440),(221,4686036005155968368732),(239,114859537981652103437107245),(246,11437553315291949621270),(248,1071985919098699949),(260,1720444884227596335),(262,1342104577746755623),(280,1121530463137759433),(282,8121049138),(284,139103322218685),(302,2435231456198285082642),(311,945894393560868001294238294071),(315,767592343199653063989620260905),(316,131957100691567),(317,11437233557518980341782),(330,1720475121737277499),(342,1085498367650144337),(347,1121530461124231321),(420,188022797148227),(423,12027736557651680100423),(424,445897599628140562),(425,15827747808692906000451),(436,123159329726664),(449,188025011822665),(450,4685936919366223913033),(468,71334740848004541286244489),(470,123159933067357),(487,63475652987732343903125651),(500,69825901224006),(502,1558297154224234522),(524,1657386792527847503),(525,27717001295),(530,22952140879),(531,1040435979809603753),(532,129206509461594),(544,34155733437280435375947804),(545,1585336895406874701),(547,16712114399),(551,71334925383002021839847620),(561,76171182081805395611500753),(565,14631461027),(575,140202632396974),(604,12765583799854018551837),(610,131949919068267),(622,1139544862318403771),(623,138553499295962),(625,1144046262788374758),(636,188023401308239),(650,139653010940122),(652,1144037465621381295),(656,69827377897575),(683,229255355588658),(691,229256563753010),(696,210021754331198),(737,7343049350197241128486661276581930),(752,23891632205),(763,37480832969676653955743772),(771,138554573168874),(772,136905641025629),(788,10994736877532027912235),(791,102266125508775),(808,1603407919570575428),(809,1103504516601798815),(818,136905641263313),(837,28991832114),(855,16712114289),(889,140203907596463),(891,213859441066002),(892,195720318304329),(893,216058464321554),(894,181974409265182),(895,218257487577106),(896,220456510832658),(897,220457182003228),(898,224855362748446),(899,572025879401340998),(900,197370860912734),(901,1661881595122647120),(902,23019331640),(903,1085496718383702214),(904,3252489),(905,213310356422684),(906,2804125800877313556508),(907,217708402933788),(908,220457316237342),(909,222656205258780),(910,113262516879515),(911,213860246470686),(912,2878034374362090684444),(913,217708537167902),(915,28454961202),(916,7010609525906390458528),(917,28253634610),(919,855784546461147305),(920,3252501),(923,23576045938027306682605586),(924,22972284108085281740259346),(925,2793753),(926,3186971),(927,3219739),(929,28723396658),(930,123153826127934),(931,1603350193733214249),(932,4685968444563615367218),(933,3219749),(934,3252517),(935,3252519),(936,23576045938032805247467550),(937,3350823),(939,1765480878152605755),(940,1477220814649892889),(941,3186987),(942,3219755),(944,3514711),(948,3514715),(949,3383643),(950,3383607),(952,3449143),(953,7140240110045289810226628444880928),(954,12396716473473078755399),(955,3547447),(956,990912328639266975),(957,3416379),(962,2877975834164675854366),(964,139100771770522),(965,3416411),(966,3219787),(967,3219805),(968,225328059175747842285173440539),(970,3252551),(974,3481929),(975,3514697),(976,181974275031068),(977,3318091),(978,855785096552529943),(979,71938096818042949724315811),(985,8120926281),(986,3449173),(988,53882244333618),(989,10403119255),(990,27716730902),(992,25703464982),(994,71032730817084561135534275),(995,1121530462130856089),(996,76171182144862937689981130),(998,27985240114),(999,923340188796805266),(1001,8781713157805590323373),(1002,128106796474565),(1005,1071985917487964323),(1006,3514721),(1007,72544330885527005354639528),(1009,3416421),(1010,606662861238527942963800531103),(1011,53882244333604),(1013,9039904515644164767898),(1015,197370860912702),(1016,139653412798563),(1017,3383659),(1018,3416427),(1020,3481963),(1021,1121530463808970935),(1022,981884784526180375),(1023,15033426015),(1025,8781713157805590569050),(1026,139104060137651),(1027,3481969),(1028,8634112177563251892320),(1029,227055728287799),(1030,130299040858185),(1031,1071984270166769859),(1032,9372026984762097533151),(1033,1720444882952609847),(1034,131957099831405),(1035,195720318378052),(1038,572023679236948024),(1039,195721459228740),(1043,131405465313438),(1044,13135225823437870047300),(1046,563016481123041336),(1047,1004404981955256466),(1051,4685981961960507056201),(1052,109411956125732189210689610),(1062,115461271264294843655635003),(1069,819747501359702073),(1101,14630527071),(1145,8560329690579088072873),(1146,1071986469458452675),(1147,66527030607922),(1148,3121509),(1150,215509513912350),(1151,2877989338365145890834),(1152,31132717844420014532444178),(1153,68312389428000567644946627),(1154,123158724870213),(1155,1720444884026351671),(1156,139104127639708),(1157,1860047126156558409),(1158,4686017991856299409499),(1159,2941049),(1160,2804202360970796040210),(1161,1062978719374139562),(1162,1612350796187099174),(1163,216059135492124),(1164,139654084739197),(1165,8781708649255677542556),(1166,1139541013624758459),(1167,139103053766828),(1168,56631157817417),(1169,1603343596932317252),(1170,1099007517198532786),(1171,93695551328666912121307177),(1172,11437260579666835947545),(1173,3481957),(1174,59380205125682),(1175,999920078253678739),(1176,3481959),(1177,2941239),(1178,3800380596242677555223),(1179,3088741),(1180,140203907596495),(1181,7010609527555657932954),(1182,139104597156043),(1183,9335043397681277264042),(1184,8744747603266966757530),(1185,1144042956669296749),(1186,8338730055519884828711),(1187,4685959442312766996548),(1188,1630363545428901930),(1189,131405465510046),(1190,14056914439506498437162),(1191,1630371791967707210),(1192,1085496718316355754),(1193,1121523314097201315),(1194,1630365194897940522),(1196,131404995747998),(1197,26374594578),(1198,136905574064281),(1199,195720318345252),(1200,195719647010852),(1201,3383655),(1202,1121530463808970968),(1204,210562785402905),(1205,572017632124387390),(1206,1612476690000003151),(1207,4464364289959383040008),(1208,136905573990583),(1209,139104060407987),(1210,136905574121655),(1211,139104932921527),(1212,1711436584387829820),(1213,3088753),(1214,23958855736),(1215,3383679),(1216,3137913),(1217,207266465562686),(1218,3416405),(1219,1058466322580046023),(1220,2924885),(1221,59380205166612),(1222,3514709),(1223,25703686200),(1224,16980213949),(1225,66526628053048),(1226,8670969634171383210138),(1227,1720444883154198590),(1228,495452590436663334),(1229,210021687222334),(1230,229256563753020),(1231,3416445),(1232,140203907670206),(1233,136905574195369),(1234,136905574113449),(1235,1724940787072729136),(1236,102816686727318),(1237,1085471976150343840),(1238,1720444884227965007),(1239,1121528812863561912),(1240,8634085152667758051421),(1241,8781695141208057634991),(1242,210015244378174),(1243,28253823032),(1244,3449209),(1245,9335151512109880639664),(1246,572023680512278584),(1247,1004372544013058104),(1248,28723585080),(1249,4169459615997574783049),(1250,139104060408012),(1251,3088737),(1252,113262516822174),(1253,1724931989905834016),(1254,3137657),(1255,140203236507855),(1256,8892375593004656287920),(1257,210015244525630),(1258,1148521271623344282),(1259,8781695141208057634985),(1260,1612358493171146790),(1261,196819494158374),(1262,196819964190790),(1263,1612358493171146822),(1264,3121493),(1265,139104396091548),(1266,9335137996364538552496),(1267,210563053944868),(1268,4685968444561870536740),(1269,3137893),(1270,1720444883556876367),(1271,8080529691030267969683),(1272,208915598811228),(1273,139653010636968),(1274,71939794188723605458084010),(1275,1121498019423641694),(1276,196271349284958),(1277,12987016787982039982112),(1278,210019539738721),(1279,1612349146651181129),(1280,1612350796187099209),(1281,2941285),(1282,12581188418360430002249),(1283,3383639),(1284,51683221094420),(1285,3449175),(1286,1121523314298650777),(1287,93696436758871651297673241),(1288,140203907703006),(1289,3137917),(1290,210564866211932),(1291,1860056472475123774),(1292,13171547287910615859262),(1293,8120926276),(1294,1720444883153936439),(1295,12987016787982039982109),(1296,69827109306430),(1297,69827109331006),(1298,3407993),(1299,3121273),(1300,8120729620),(1301,2924665),(1302,1085471976418902185),(1303,227065191194718),(1304,71939646596776409353797790),(1305,17114579127),(1306,27716763698),(1307,563009333626634290),(1308,1085495067438309552),(1309,103365905473687),(1310,139104597410011),(1311,139104597278877),(1312,139104597450971),(1313,8892375605649106927791),(1314,14832672962),(1315,1067481769648562348),(1316,17114579143),(1317,855784546461098150),(1318,1085495069048692899),(1319,70126220762173494508462216),(1320,8560329682332281020552),(1321,13624713410),(1322,1663173),(1323,8376949636931952490052127688450078),(1324,23958618180),(1325,59380205322313),(1326,68727597793372),(1327,563009333626634308),(1328,563009333962178633),(1329,68726658138185),(1330,208915598762076),(1331,188023401332809),(1332,68727597793377),(1333,68727597834332),(1334,27985199154),(1335,25300844594),(1336,66527634587698),(1337,552187756521978178479307587730),(1338,1612345298024734758),(1339,17114710199),(1340,1697917539571220553),(1341,188021186420761),(1342,195720653922372),(1343,59380540866633),(1344,208915598762044),(1345,13208332681418425950249),(1346,208915598770273),(1347,990912328639266911),(1348,1603350193397932105),(1349,1612358492768493606),(1350,13577312605488510935113),(1351,68010268698602297355395227),(1352,210015244632161),(1353,1720444884228071521),(1354,196271215042620),(1355,563012082405703716),(1356,1612358492768493638),(1357,131957099847791),(1358,73753109108662251763941538),(1359,70730351788226115544768659),(1360,24092885042),(1361,1139544861244612796),(1362,8781690634857772146851),(1363,66527702040612),(1364,28253585428),(1365,66527030747172),(1366,17114579055),(1367,8080624266071344644251),(1368,1720444884228071518),(1369,12987016787981905911881),(1370,22817767497),(1371,1013431975908999261),(1372,66526762172438),(1373,188022797033497),(1374,66526627954708),(1375,25300615190),(1376,441404444488687641),(1377,188572821315639),(1378,1099006967375159443),(1379,65591974179868388673921171),(1380,12655038424156780027926),(1381,1612349146650828835),(1382,1071986469458731210),(1383,28790456388),(1384,3449191),(1385,3137895),(1386,14130485214428430483494),(1387,4169446102447027535913),(1388,12987016787982040137801),(1389,13208364209366475661353),(1390,4464621025928227291209),(1392,195728975347780),(1393,1720444884228038753),(1394,69827109437534),(1395,3121505),(1396,4612122919274463854624),(1397,572023680713678942),(1398,209465488818270),(1399,4686036005156035477596),(1400,210564866080828),(1402,563016481458847800),(1403,1053937981860438183),(1404,589330793994077820207731531930),(1405,22953058455),(1406,1603350194404737092),(1407,1711436585461702748),(1408,2877899259225504448536),(1409,495452590437023814),(1410,495452590437023817),(1411,188023401160726),(1412,767553957074780194301421215794),(1413,69826371108934),(1414,572019281996005449),(1415,196819964190793),(1416,12101573075742717714500),(1418,828762948696850495),(1419,210022761488511),(1420,1053963822665654466),(1421,7342376160618397548606),(1422,9187559540726466937017),(1423,73752813870671884918734994),(1424,207266465562718),(1425,1071986468854251626),(1426,140203907670238),(1427,210019539738734),(1428,180325276262470),(1429,1603350194404778057),(1430,140203505017054),(1431,837767947586076827),(1432,1891580569482674205),(1433,1062227818379117381014838124641),(1434,3449189),(1435,139104932921560),(1436,1099002567986733239),(1437,4612194985665668808784),(1438,563012083009683524),(1439,68726725247049),(1440,68727060791369),(1441,855786745819873430),(1442,9003029042996780294322),(1443,1896067126343770137),(1444,50582904184902),(1445,53882378567730),(1446,1139543212782231701),(1447,495455339551465542),(1448,128656686538949),(1449,15705358435),(1450,70730351792736862132076698),(1451,139104597278907),(1452,8892402629996522873008),(1453,59380205166642),(1454,17114685615),(1455,140203907309743),(1456,53882244374578),(1457,1067476271016558792),(1458,100617260621977),(1459,4612194984016065863753),(1460,188022797246543),(1461,139103322218668),(1462,210015244238879),(1463,210015244181535),(1464,544992186069491734),(1465,9335151501666667946194),(1466,131957302050973),(1467,1040435979809480854),(1468,11585127268431583174682),(1469,8523251547150365376681),(1470,196819964190758),(1471,8892402627797768020144),(1472,1121515067961442473),(1473,1630397080936497259),(1474,68010268694084402667577494),(1475,123156108107928),(1476,8670825501939333480611),(1477,572023680512303195),(1478,1720444883825385566),(1479,69827109437537),(1480,1711436585126076507),(1481,9187383865151929393302),(1482,855787295844130979),(1483,1400997),(1484,1269909),(1485,136902687924377),(1486,4464621033075992297528),(1487,999919527894007901),(1488,1013414382380908701),(1489,1004407182857732255),(1490,1085498367650930864),(1491,72846488539943021856555169),(1492,1711436585461702716),(1493,188025011920966),(1494,1071985919434211494),(1495,1720444883153936415),(1496,1720444883153903647),(1497,140202833830078),(1498,1067481766225600674),(1499,8670825501939333480621),(1500,132507057873052),(1501,8892344075504718553248),(1502,8228103644170304241823),(1503,7010609527555859161247),(1504,8154316667875466035357),(1505,855787295642722459),(1506,1697926886091219038),(1507,71939757236704607144108230),(1508,1062978720179642575),(1509,139104932954299),(1510,1085497268139319472),(1511,1085495068512084144),(1512,846777896827855001),(1514,1139544862318485692),(1515,9150598492536652300488),(1516,210015244476478),(1517,1139544861244612795),(1518,9335151512109813530800),(1519,8670969634721743126735),(1520,65289410679062857581273238),(1521,127006143865001),(1522,139104932954332),(1523,59380809146418),(1524,115459278781731209726378008),(1525,140201558532254),(1526,8892402627248079315142),(1527,71939757146614470708412578),(1528,8670987650768714547362),(1529,8892402629447102578844),(1530,1071983718196175011),(1531,8818561578617231671459),(1532,1008928922883293336),(1533,1053942376752324662),(1534,71939757254703061325463715),(1535,8560293671679284551816),(1536,9150593986731625611357),(1537,8781713157803979694253),(1538,11437260581316170539046),(1539,139653010899039),(1540,100066833408057),(1541,206720401211513),(1542,1121530463808970936),(1543,8458710629300250970653815149707285),(1544,25300885554),(1545,22817767501),(1546,22817808461),(1547,3763473600595984924690),(1548,8302034753246813479067),(1549,2804103275731411501080),(1550,4685914399166714798130),(1551,69520245219352135603650710),(1552,139104127639741),(1553,139104597401820),(1554,1630365194897940554),(1555,38386272807148185243189276),(1556,1008921229187940551),(1557,123708883976353),(1558,12618653910390977314841),(1559,131405062922434),(1560,188022797180995),(1561,495454789795823689),(1562,1008927827197264061),(1563,8855491107651666583633),(1564,13208440772759499759657),(1565,572023680713711710),(1566,31132717844412317951049746),(1567,9187564047074604662886),(1568,1085498367919390893),(1569,13577375657532561645648),(1570,4686017981958144327735),(1571,186923487027273),(1572,13624737989),(1573,14093884491596361588791),(1574,855786745484386458),(1575,31133492661720353645772818),(1576,1638469),(1577,128657827389637),(1578,139104597401825),(1579,1657386792662081613),(1580,12101424440460393652249),(1581,1004407183126167711),(1582,1071986469458256035),(1583,131956831412335),(1584,1121530463137636505),(1585,139104597270685),(1586,195720318099492),(1588,188022796754963),(1589,37783101313559912447180873),(1591,8855491120847215517792),(1592,23958667314),(1593,8634085102639039438944),(1594,188025011970070),(1595,1917027),(1596,106398090135934631783112725),(1597,7139648369265717935296104966094872),(1598,520009945263184042463282894520155323465752),(1600,209465488687166),(1601,1715924790651093017),(1603,1711436585461309485),(1604,1711436584052023325),(1605,185272809914396),(1606,29017208394613598349262876),(1607,229255355883570),(1608,139100838273117),(1609,195720653922377),(1610,13020651699),(1611,1720444884227678255),(1612,28253708338),(1613,22818234436),(1614,572019282264440900),(1615,14094366441079263076446),(1616,13624737991),(1617,15237361913145902481426),(1618,72543851211630997027774617),(1619,1715923141249425482),(1620,1080967826297438376),(1621,69826572312649),(1622,1085471976418812064),(1623,8892389116999288766630),(1624,1720444883556851791),(1625,1765463285496799278),(1626,127008828309650),(1627,15504007314),(1628,28714792440736857998065692),(1629,1143997876691984407),(1630,235236717609276733838900707365),(1631,20871659570),(1632,209464213651524),(1633,8892344074404938457248),(1635,3800349060048760324114),(1636,1121528813467713737),(1637,463924642386853910),(1638,100064081469499),(1639,3468267139824309649433),(1640,310772565826306066),(1641,136904768422067),(1642,17114579131),(1643,9187528014427953094850),(1644,1121500773102272678),(1645,140203505017022),(1646,9335137999664885547210),(1647,1121530463137636536),(1648,441391250080677913),(1649,230905831325756),(1650,229254751510547),(1651,26106159122),(1652,140203907621071),(1653,1004406083547381919),(1654,186925365960777),(1655,1013414382112473241),(1656,8781713157805590405295),(1657,103912238424172),(1658,100617059377302),(1659,140202833830075),(1660,1607829052335898692),(1661,1720444884227989583),(1662,22817513501),(1663,22817677389),(1664,1080995314088116392),(1665,1139515171880190122),(1666,1148557005751206058),(1667,17114603679),(1668,1540287702308937753),(1670,342307110677479452),(1671,68727597834337),(1672,188022797033503),(1673,68727597662268),(1674,12175256455500821782597),(1675,208915598770253),(1676,7748737179928536990979777939341403),(1677,66525151559702),(1678,10404224882845128286229),(1679,1711436585125912645),(1680,115463853326510728799469599),(1681,208922041884797),(1682,589329282504743889796995547298),(1683,589329584920792334980951113890),(1684,4685959442312767021124),(1685,999920077649821786),(1686,544986136205041689),(1687,186925366124612),(1688,1540284404982013977),(1689,218257688903698),(1690,9187577554024525136041),(1691,140200484659371),(1692,579412764798963876194101248154),(1693,9408897926320587399322),(1694,71335294362929935181734050),(1695,186925366075412),(1696,208915598630972),(1698,886422498857074025895694229602),(1699,1148547112294277310),(1700,584378731273521082861757259978),(1701,8892393622247847878858),(1702,8892393622247847977167),(1703,139104932921528),(1704,188022998654998),(1705,140203705983159),(1707,188025011920918),(1708,8560194582591139020881),(1709,1720444883825385534),(1710,7785354762053322211474),(1711,210015244574799),(1712,1477237307525636121),(1713,140203706294491),(1714,188022595510297),(1715,188022998655046),(1716,1720444884228071515),(1718,1062978720179380399),(1719,1121528812863422633),(1720,1121530463137833161),(1721,1121530463808921801),(1722,855784545857093782),(1723,2804202359321729925138),(1724,22951878678),(1725,1585336894333091920),(1726,1148547113099509926),(1727,1008927823371681944),(1728,851282594758877330),(1729,8120975410),(1730,210015244632155),(1731,995399983804268701),(1732,66526762287160),(1733,8855491107651465265246),(1734,544997684500004920),(1735,17114652847),(1736,17114579103),(1737,9039976580387847266495),(1738,8781695141208057569449),(1739,1085494518957334697),(1740,1139544862318362811),(1741,981873240057274514),(1742,130306960498860),(1743,76775645059173299799933110),(1744,574471886081138652364221513880),(1745,117279824591127131208507436),(1746,1062978718233223331),(1747,123156577640507),(1748,1121530463204597929),(1749,1121530463808577705),(1750,1085498367919587497),(1751,70126184012814281074090120),(1752,1860056472676450383),(1753,57430913249739798144680103),(1754,3615841092413986062361),(1755,197368914337847),(1756,2924887),(1757,1013432526403125406),(1758,563009333962219593),(1759,495455339551465540),(1760,8117553796212875288723),(1761,15235383493),(1762,1711436585461702753),(1763,139104060465372),(1764,1004363196956164169),(1765,208915598770267),(1766,563012082405703748),(1768,208915598639181),(1769,1603350194002083876),(1770,8080520683831013228691),(1771,66527030706212),(1772,1139544862318485724),(1773,66528037658660),(1774,8670969634721743126723),(1775,188025011429401),(1776,1720444884227645487),(1777,7464758664006353824778966415245360),(1778,1099002568590778546),(1779,7708172375834577498917506638381147),(1780,1603340845871243309),(1781,1720563082667474975),(1782,1540300898462031945),(1783,233104988815422),(1784,68310876623829394643009699),(1785,8120926285),(1786,1720571878760570927),(1787,23019143218),(1788,195720317820963),(1789,113263322398919),(1790,563012082405744713),(1791,17114710203),(1792,140203907702971),(1793,7010591510958326489251),(1794,27985150020),(1795,8781713157805590405283),(1796,819753550150434983),(1797,1720444883556900943),(1799,11437553315291949621286),(1800,1878059875398279223),(1801,188022998556742),(1802,1148549312122568862),(1804,7379517353343062868022),(1805,70125113957525223174865049),(1806,131404995747991),(1807,8855509136350269907053),(1808,1013431976446263449),(1810,16712114300),(1811,8855513644349823500479),(1812,1121500773437800601),(1813,508963389252026441),(1814,140201558532270),(1815,140203504623791),(1816,140203504943311),(1817,569509848947590641309227212954),(1818,41376886793488085464959554867162308762),(1820,4169446102449913380914),(1821,9298167941526634250437),(1822,7010609527555859275939),(1823,71334740861516989502914754),(1824,195720318345284),(1825,1603413424175906941),(1826,837756402579759255),(1827,1080966173539803194),(1828,1135030266232406189),(1829,67103463608383188885553298),(1830,74054897792164145543757970),(1831,12483739699),(1836,1612358492768493641),(1839,8302034751047790485689),(1841,60480388128841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2195186,get4 s2195186 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2195186 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21dc5b18b331069 0x220425984d50d82 0x1c3c21586310d36 0x2ee42ec81230b2e) (w 0x1abc43e803310f6 0xc4526800a8e4b 0x1c9425580ad0162 0x111c347835d07c6)) (q (w 0x48c2cb870f0856 0x1abc43e85fb1772 0x21d2392c03310f6 0xc405584b109f6) (w 0x1c944a882210c5e 0x10ac33285fd1772 0x111c50888830d1e 0x21ec318858f0e1e))) (q (q (w 0x21f409185970066 0x19960d2868d0d5e 0x2b425584d50ffd 0x220c34784fb10ea) (w 0x2ee40d284471422 0x18c42cb86650cfa 0x21f4019887b0246 0x2cfc43941a58d5e)) (q (w 0x69401883910c12 0x19f434285d90436 0x1c3c34d88810cca 0xcc43d86310b1e) (w 0x1abc43e81230b2e 0x2dac4e240338d1a 0x19fc33e824b08b6 0x1d8414589c08247)))) (q (q (q (w 0x13a46c98477067e 0xdf4019887f0a82 0x1be20d2c68d0b1a 0x1174439836f19f2) (w 0x21ec2a581a5087e 0x278c364812b0bf2 0xdf409185d90d96 0x264a0d2c68d0b1a)) (q (w 0x12cc29b83450516 0x116c33d89910dae 0x31045b544478cea 0x34c23846098d92) (w 0x261412d8d7708da 0x152c3df874312c2 0x2c43d8479068e 0xc4030806f17e2))) (q (q (w 0xa0c1408183108a 0x1a9c60482930ca6 0x1a4434687e91046 0xdbc019887f10b2) (w 0x252332c4e910e2 0x1d8457d848d1936 0x15042a28665131a 0x264419b833307ce)) (q (w 0x1b5c12282eb0652 0x18242cd80170d06 0x1664439836f088e 0x111e019887f034a) (w 0xd1437c828b12f9 0x19dc43d812b0a96 0x17642fc86cb13c6 0x6942cc8873088e))))) (q (q (q (q (w 0x11b20d2c03310fe 0xa2466644478966 0x44c2c386e70ccb 0x116c2a0868709d2) (w 0xbac4c8832710e2 0x15ac2ec84470dae 0x20643f1898512fe 0x1a4414586a71036)) (q (w 0x18c443d854b0c22 0x18f431d8031024a 0xcc43f836f034a 0x264408a8bba888f) (w 0x4941a283430d9a 0xd0408a85408d5f 0x117434386cb0d92 0x1abc22388730b32))) (q (q (w 0x18f431d8031024a 0x94c5374447834a 0x302447dc6a70e4b 0x194c438895790de) (w 0x1b5c2a082eb0666 0x934336867316d6 0x152c09284470496 0x18c431d887b0062)) (q (w 0xcc43f81a50c7a 0x10441d985b0834b 0xc421d84330246 0x93419989570ca6) (w 0x21fc43c8549048a 0xbac43886cb0066 0x116c36685450a82 0x1abc4a544479322)))) (q (q (q (w 0x58c33249578686 0x281c5be86e715f6 0x208440c893112fe 0x255c14583270d4e) (w 0x111c34186110876 0x21e4348854109d2 0x1b34019887f034a 0x21c44c8845b0d96)) (q (w 0x2604373444785d6 0x21bc14882f90d4e 0x13a421d88270502 0x1844019887f0d22) (w 0x152414888fa8ccb 0x244247dc03310fe 0x11c412c825b01a6 0x7a41a38a6d08da))) (q (q (w 0xecc2b5856f06ee 0x10443f1898506ca 0x209c5be84350fda 0x23ec437828102c6) (w 0x1a0c30886650a76 0xcdc19a88450d0e 0x111c09681250656 0x264443883e708b6)) (q (w 0x1a4417586cd0d96 0xf9e0d288790a92 0x35945be80391879 0x2b44395885908de) (w 0xe242d387b51416 0x1b9c5818873107a 0xc420984fb160a 0x182434386110456)))))) (q (q (q (q (q (w 0x4b429b82f7108a 0x92c1a286af067a 0x12cc2698b6b10ea 0x69443c85490dae) (w 0x19e41a2444787ce 0x278c364812b0a82 0xd12223c3e7088e 0x2dac29686658496)) (q (w 0x2df40c986a68d5f 0x2cd456889b912be 0xbdc42c86e7107a 0x188c1a2833f049a) (w 0x17e44f1887b0256 0x13a435786d70bb2 0x21fc0d28879088e 0x2faa1f3c3e70066))) (q (q (w 0x169c3434447862a 0x23ee01981b48d5f 0x125424880f91a39 0x255e019869c892b) (w 0x5ae0b4816b02ad 0xc4c4b3ce150dd5 0x94c536497d862a 0x21bc4388a251383)) (q (w 0x21fc188830b14df 0x2b7e43c85490066 0x30443504af392fa 0x2c4e188886e95f7) (w 0x2b7c2ca830b0c5d 0x1ba434685d703e2 0x2bcc2238433086e 0x21c4129823495bf)))) (q (q (q (w 0x21ec019887f0616 0x36ea56fcb1315be 0x4342554af3822a 0xa46148886e9627) (w 0x220a599c62310f5 0x20644bf8adf13fa 0xeac2ca49fd91f6 0x43406b89c90a82)) (q (w 0x186427488790956 0x1a3c34686e10dc6 0x21d44fe887709a6 0x2b7c44182f717b2) (w 0x21f447d881912fe 0x150259fc5f91212 0x11744f18bd381ae 0x1854274887d0956))) (q (q (w 0x2cfc43d86e10dc6 0x27f443b84d30d1e 0x220c17b8bd910ea 0x23ec40c897f15be) (w 0x166422e867c967f 0x1b8443c861510fa 0x2bcc5894c119ab6 0x21ec2e882230062)) (q (w 0x1a342698b3f1822 0xbdc5ec88750d1e 0x20644bf8adf1106 0x1a744fe887711f6) (w 0x2c5c4414af38066 0x23ec40c897f15be 0x266a579caf3162f 0x25fc56f888305ee))))) (q (q (q (q (w 0x1a7259fc8fb1032 0xbdc5ec887509a6 0x20644bf8adf1106 0x12aa61ec03311f6) (w 0x2c8a59fc68f167e 0x220c17b868d1822 0x23ec40c897f15be 0x2424621887a9647)) (q (w 0x10fc22e80d710fa 0x266c2ec853b0a7e 0xc4111869d1646 0xcc61e8b3f021a) (w 0x2f6443a8821100e 0x25fc56f888305ee 0x27f443b88fb1032 0x21d2579caf3162e))) (q (q (w 0xbdc5ec4b1797b2 0x20644bf8adf1106 0x4545894b2391f6 0x1a0c21f8b289627) (w 0x21e443e859506fa 0x174443d8d5b1926 0x27241158223043a 0x255c2698b130062)) (q (w 0xbdc347868d0bb2 0x206c3f18adf1106 0x20644bf88210f3a 0x21dc579887311f6) (w 0x2a594cb2310ea 0x1654484835d0162 0x21e459f85d10bae 0x8ac111814f10f6)))) (q (q (q (w 0x27240a8854b0a92 0x2c4c63286f90062 0x1a44347868d09a6 0x21cc47d881b0fc6) (w 0x2c8c43a887715e6 0x27f4019869d1652 0x27f62a486f88163 0x25fc56f8b271105)) (q (w 0x12a2579c8fb1032 0x220c17b868f1336 0x23ec40c897f15be 0xbdc58b89570d92) (w 0x20644bf8adf1106 0x13a45cf499b91f6 0x21cc1b786e31436 0x1a3c346863b17da))) (q (q (w 0x25fc56f888305ee 0x21d405888fb1032 0x2c5e019887f1646 0x21e46ad8d4b10f5) (w 0x220c17b868d162e 0x23ec40c897f15be 0x21ea58bc99b0162 0x2bcc30886150b9e)) (q (w 0x220c3468b1710fa 0x15c24cdc99b15be 0x266c21b84a909a6 0xbdc3478b2310ea) (w 0x20644bf8adf1106 0x15c64ab80b111f6 0x185443b81a510f9 0x356c37089d310f2))))))) (q (q (q (q (q (q (w 0x2f6443a83df10f6 0x25fc56f888305ee 0x15c44ab88fb1032 0x42c72240b18162) (w 0x12d430c890c834b 0x193c37a45719716 0xe54003807491f7 0xfa486c02b005e)) (q (w 0x245c37d8055013e 0x1562cf858e807f 0x9c26a80ad0955 0xf740ea409f87b2) (w 0xd741f1499b8012 0xa946b74af38862 0x24c441f8ae2962f 0x33fc0f5891695c7))) (q (q (w 0x2cc436286c111fa 0x2ec46af862d0a46 0x1f642788a910986 0x88c0e947d9907a) (w 0x2a462e785d30ac6 0x74a591c077022d 0x2c9e2ea85cf044a 0x2ca63728ad316f9)) (q (w 0x141bc802502bd 0x8a40c34b3f800e 0x2ef608a8bbc973f 0x163a5ecc6a11125) (w 0x304614285911c3a 0x4a61ec9090ba1 0x16741de83b9090e 0x319e2618a649887)))) (q (q (q (w 0x14fc2a1840708c1 0x1bb4413828898db 0x3216289803098ff 0x7f40af4c9b8a22) (w 0x33e62a58dd2998b 0x164a67fc5f90ba5 0x166431d8d0b8722 0x350e05980269a3b)) (q (w 0x352e16882d30392 0x7ac6864d558d22 0x359631a80309abf 0x35ae31a86370061) (w 0x16526b7c1c505a1 0x1a4c32686f5086e 0x2a042ef894c9b77 0xbb4013494d8a96))) (q (q (w 0xb9c0134dcf85de 0x193c3764dd385d2 0x7360e680309c1b 0x1fd439582af0b7d) (w 0x164270ac83d1076 0x2a2a617c58f185e 0x2442384c6230e12 0x96412d82df05ba)) (q (w 0x1a62160c2c1057a 0x5d40054e178d36 0xbb45db4d5d9aba 0x38760f8862e976f) (w 0x12a405983d9004d 0x12d455e4e238956 0x38de0be8284957b 0x2d7c376863f0061))))) (q (q (q (q (w 0x2afe55f86a09c8b 0x1bb2619c6231865 0xa644d44e51862a 0x173c0a681d29ca7) (w 0x38c0134e558ba6 0xa9419e833f048e 0x93c2fc81d49caf 0x361c169821904ca)) (q (w 0x103c0fd802701ba 0x99c26980be9cb7 0xb541688b870206 0x38c153802703ea) (w 0x103c72d8341067a 0x27e285809e9cb7 0xe5272ec0170131 0x344b74e618856))) (q (q (w 0x267c5c8496f8526 0xe843ba83a49ccb 0x1d363a68716874b 0x1dd631d863d0061) (w 0x399e32386450061 0x109a734c21d0d05 0xa5c2cd8e6b9822 0xc141694e6d82fa)) (q (w 0x39c614b8e369cdf 0x39ce1918071050d 0x23ca685c64d1a15 0xc2479c5a1071e) (w 0x39d619083238646 0x29a73bc6410dd9 0x984005473d8e7a 0x39ee11381869cf3)))) (q (q (q (w 0x2c023c8c0a10f21 0x96c51a40cb8196 0xd0414c812e9cfb 0x1e2418280b9067a) (w 0x247c17884d909a6 0x9342cd81ae9cff 0x3a0e18683429d03 0x154471c4e858482)) (q (w 0x59c312857c9c73 0x37762338ddc8c4b 0xbd2743c26705b1 0x1d0a17ac023004a) (w 0x1e7e1c3839f0f3e 0x176c744c54b1259 0x42c022807a9d17 0x9c1ec8bf29d1b))) (q (q (w 0x3a4620785ce9d1f 0xddc20283a70879 0x130c59e4e9386f2 0x286c59e88e09d2b) (w 0x1b8c4144b3d8986 0x1ec43db897f1256 0x23c464e88e29d2f 0x1b5c34e4e9991d2)) (q (w 0x3a6e2af82650d32 0x233a74ec54b1bad 0x2f6446c88ef0fb2 0x2cd441088330d42) (w 0xc1474b856b1256 0x99417b814f0a8e 0x52434c4bd9902a 0x13a4132869d17b2)))))) (q (q (q (q (q (w 0x50c34e86988293 0x13a474c82650292 0xb3c1628e9b0dae 0x369425484af0a0e) (w 0x16842c38df08287 0x12b474982cf09c6 0x50c3498da504ca 0x241bb8379004a)) (q (w 0x5261b2830b14aa 0x11b45ecc4c310ed 0x3a6417b8e971d37 0x3a8617586d89d3f) (w 0x52427485071d3e 0x29546d281430d1e 0x20da0a1c30b06ca 0x27ac2b541498c2a))) (q (q (w 0x233a74fc6e3106f 0x138c21e4ea389e2 0x130c50d4ea59b4a 0x3aa647388cd1d4f) (w 0x3aae4708e95119d 0x2022756cd2f11a5 0x25fc75686e113a6 0x1a8440d8819130a)) (q (w 0x2a4a754cea91d56 0x23444c0c6a11302 0x23a447888ed11c6 0x3aac4734ea99d52) (w 0x327e64f8eac9d57 0x53c0c5c3050315 0x3a5c74f8eac9d5f 0x2d4c274881505ee)))) (q (q (q (w 0x15ac4f58a929d2f 0x23c447188d10bb6 0x3a5c5e58eb191d2 0x1674752850716a6) (w 0xddc2028da5074e 0x241b2837914aa 0x22ca0a1c1430616 0x1a6274bc8d7070e)) (q (w 0x13c44664eb38abe 0x13c44644eb591d6 0x23c427888d09d6f 0x237c74b89469d73) (w 0x251e40a88eb11ae 0x26e4350865111c1 0x1b8c41e8ebb966a 0x3af636c88811106))) (q (q (w 0x375c4774ebf85ee 0x1a340c58df09d83 0xb1427485111d7e 0xbc25784a9059e) (w 0x3a4a0c5cda504ca 0x21e26f8c5110c7e 0x220c6f789310afa 0x99417b814f02c6)) (q (w 0x27a47604def96a6 0xb3c3088def02a2 0x2d4c17b84ad1d26 0x169c0c586931b4a) (w 0xde401283770b32 0x50c52a8df106ca 0xb0c75749e98012 0xbc17b8ebd04ca))))) (q (q (q (q (w 0x37c44f4816109d2 0x169c0c586930d1e 0xddc0128da50b32 0x241b2837914aa) (w 0x1a8446c418b8286 0x23c475388d293d3 0x168c1bb4def91de 0x50c004818b1d27)) (q (w 0x1a8449b88288287 0x19420c5c8ef11e2 0x23644768d5b13d6 0xcb43414ea791c2) (w 0x238440f88ec9d5f 0x3afe5108ea69d7b 0xe1c4148db908f9 0x11f645c88f111ba))) (q (q (w 0x225a760c65110f5 0x3b0223ec47d1976 0x20f43714cbb966a 0x11f623e8cbb1d87) (w 0x3a3c5208ebf1bdd 0x141c21d86930d1e 0x37c425684af09d2 0x295417b83650b32)) (q (w 0xde4012802306ee 0x3afe28884ac9be3 0x2a4455286d11d51 0x141c21d86930d1e) (w 0xd946f884ad095e 0xddc1d3802505ee 0x8c05e8ebf064a 0x2954002800906f2)))) (q (q (q (w 0x37c60a1802f005a 0x37c4257868f12e1 0xecc05e8ebf064a 0xde452a83770046) (w 0xbc0168009000a 0x280443941438286 0x238a6f8c87910f6 0x20542b54ea994fa)) (q (w 0x3aa675488e89d8b 0x3b1e3f18ec59d8a 0x29d646e8a751171 0x37c2764c01d114d) (w 0x21dc441887d15c6 0x36405e4ae390f2 0x37c629088a281b3 0x3b2e00e88a9113e))) (q (q (w 0x1a5c0a74ec99d92 0x272405e8223095e 0x12b2766c0050062 0x3b34767c115021a) (w 0x3b4600483769d9b 0x208437186a311dd 0x3b4e3f0892b12fe 0x375c753cea711dd)) (q (w 0x3b5e5a981511dab 0x54417b8b531da9 0x279c3714ed58da2 0x3b542d4816093cf) (w 0x2fac257868f17ea 0xc405e822b0b9e 0x8c7668025000a 0xd941bc8a551d9e)))))))) (q (q (q (q (q (q (q (w 0x50c76883a70012 0x8ac11185d09d9b 0x8c53984a89da3 0x3b34349837914aa) (w 0x2452766c009000a 0x20a40b487e112c6 0x237447288eb112e 0xc276ac86d11e2)) (q (w 0x12b405c8ed9860e 0x239474e88ee9db7 0x3b7616284ae9d3b 0x205447185db11d1) (w 0x20f459a8ec49dbf 0x2d4c76a8ec58dc6 0x3b62771c4e91dc3 0x50c52a8edb022a))) (q (q (w 0x72c0a741439d9a 0x279e4f38e9c9d9b 0xdda74ec30d1da9 0xdea76cc3a706aa) (w 0x1f3a76dc3b1080a 0x1f3e1bb837b000e 0x6a2772c82911e1 0x14844734ee79dae)) (q (w 0x250c6de88d29dd3 0x3bae45c88f111ba 0x23a2776c8150d85 0x3baa777c8e31246) (w 0x1512762cb531d8a 0x11a40054ef1865e 0x1a0a77ac4671de7 0x3bde10e822b1db6)))) (q (q (q (w 0x206a755ceab11d9 0x3b1e75586a11d8e 0x220a77cc25315ad 0xbdc1b285471d3e) (w 0x10e02180d89d3f 0x8ac76c8e9f0b29 0xd9474c8815044e 0x36477385ac81b3)) (q (w 0xbdc1b2851b1de2 0x874113802f1db6 0x1f3c1da83b309d2 0x16a477040d98056) (w 0x364770c59d1d3f 0xd9477b8313061a 0x1f3c25484e905ee 0x29540a18ef5095e))) (q (q (w 0x29f447540d98056 0x28ae4778a2b11ca 0x1a84470892311cd 0x1b8c41e8b351372) (w 0x3b9e5a989239456 0x3bc636b832b0a89 0xecc06c83130a36 0x3bd425784a90f9e)) (q (w 0x29540a1802f0056 0x319c46740d99db6 0x1a8447088ed1def 0x20f441d89b9133e) (w 0x13a4283818b0dc6 0x3bf62a58dfc9df7 0x22e447888eb11a6 0x152c7584eff91ca))))) (q (q (q (q (w 0x3bd42544f0191c6 0x3c160188f038a22 0x3bd42574f0794aa 0x3b2c7804f0994aa) (w 0x3bec2d1859d0b52 0xc477a84a90a0e 0xd947838f090f9e 0x3c1e52a8ecf05ee)) (q (w 0x3c12785c68f0da1 0x1b5a782ca551d9e 0x228a786c6830652 0x7434488a11d16) (w 0x3b9a745c2f71246 0x3a2e17b8e8b0b42 0x13a421d8f0d17ca 0xecc77a8ef10952))) (q (q (w 0x3c1478487cf0062 0x50c1b280d91e0e 0x36652a8ecf1db6 0x20f44dc86a31d79) (w 0x3af67698ee50dc6 0x22e43f089631401 0x23944758ee511ba 0x3b9e18380d89da7)) (q (w 0x2a778c1691229 0x24bc2548f0788ce 0xc2786ca551e13 0xbdc1b28f091df6) (w 0x3c267828a551d9e 0x2e64440809508f9 0xcc41828eaf1d1a 0x12a421d84e90d06)))) (q (q (q (w 0x5c2338031095e 0x168c2d2859706ee 0x3b3c76d82f706ca 0x3b9c7848f0514aa) (w 0x2a23ec14301b2 0x3b841bb4e8d8176 0x3492757c4e906ca 0x3a7c7624d258b3e)) (q (w 0xd6c283843b1a4a 0x13a41828eaf0062 0x3c14784847d1e1a 0x3b640a182f706ca) (w 0x3b9c06c8a551d9e 0x1b5c3478edc88fb 0x295406c847d0da2 0xec4202845e81b3))) (q (q (w 0x22946c688a2880b 0x11403a447d9142 0x3a7e2a588a09b1b 0x23724f3c15113cd) (w 0x23c445c89431b7e 0x34a62ef8d289d5f 0x3272762cb3310f1 0x228444e88a309e2)) (q (w 0x3b86017851a9dbb 0x1b9a773c3570015 0x2aec4244f058c46 0x23942ee88ea9e13) (w 0x3c3e5698a989e1b 0x21fa788ca9b1105 0x3be443c4f139816 0x21c4437887b10b2)))))) (q (q (q (q (q (w 0x2d9c4694ef990fa 0x23c445c88eb11ba 0x30e44354b6791ca 0x3c56471889511b6) (w 0x10cc6e0c4691b81 0x3b9c2544f178062 0x300c5484ee7925e 0x945484f198456)) (q (w 0x12a45f8843b1b86 0x3b3c78c80311dea 0x3ba446c4f1b94aa 0x9a774c8ef11da) (w 0x50c78d4f1d9882 0x2f7c0184f1b81b2 0xb3c2ea4bdf88d2 0x3c7e25484ad0d26))) (q (q (w 0x3c8611588f50015 0x174c34982cf095d 0x10ec0184f238b9e 0x3c7c7908f231e4b) (w 0x50c52a8ecf1b82 0x2f206ccf1b01b2 0x3bba0a1c0dd021a 0x3c6e3f1899f0d82)) (q (w 0x12c408a851117d5 0x2fae003814308ce 0x297a78fca1b11d9 0xcbc35b4a5f96a6) (w 0x3b7c52f432f8a86 0x3c8e23384b09e43 0x295452280070286 0x32045154f2781b2)))) (q (q (q (w 0xbdc3418edf0d82 0x87411584e90966 0x3af40c98dd69903 0x169c46d886b0e12) (w 0x23b474c854b0b32 0xbdc64088e311e2 0x94c496419389d2 0x3bbc50c88da8e13)) (q (w 0x3a745a98f2111d2 0x64c2d185a90b3a 0x286627484b305ee 0x168c2ce8f211e01) (w 0x28640188efb0a0e 0xd945f58f27022a 0x3b6c52a84b305ee 0x364205837b148a))) (q (q (w 0x1b363668b1e9433 0x1b3410181510fcd 0x88c10e859516a6 0x14440188e751392) (w 0x2400384b30dd2 0x1b3608a891f08ce 0xbdc4c889e70405 0x16545a9821d0446)) (q (w 0x247c274822b044e 0x10ec6208e8a8fcf 0x134c48f87e70062 0x1f9e366811509d2) (w 0x146c01789710649 0x45436687e70d36 0x50c50c84d30962 0xdec00384670766))))) (q (q (q (q (w 0x3b6476d8a451b86 0x364205836514aa 0x23b46e688e68d9b 0x4345a884b08fcf) (w 0x3b7c78d49e7805a 0x2c7e3f38a251433 0x2fae2a3859516a5 0x39a2192c02f0649)) (q (w 0x102c1bd4c818456 0x3a2e2788aee9cd3 0x1f9e46c85490fcd 0x370c0048bf10061) (w 0x3c6408a840b148a 0x1b3406c8f270932 0x2fc650d887e8d9b 0x22dc46d8a0111d1))) (q (q (w 0xb41924e9991c6 0x21f457f887a864b 0x3c6626a80269d3b 0x196278dc01d1151) (w 0x3c8624c85cf0876 0x17442ea83df0cb1 0x362793ced10392 0x2d4c58f4f29948a)) (q (w 0x14443248bc6963f 0x3cb6132815c9e57 0x23c24f3c11513cd 0x10f257ec8eb15fa) (w 0xc7c01885110c7e 0x64c0184f2f863a 0x64e08a82f71df6 0x64c7688d6511e9)))) (q (q (q (w 0xdec1ad8365022a 0x3b6c79780d90816 0x1b34794835706aa 0x19c421e80308327) (w 0x30e26b2c2031902 0x3b5c6b24efb9406 0xb3c16280271226 0x38ec25884d50172)) (q (w 0x119c17b83650326 0xd5c1aa8edb1e5e 0xdec2cc86cd1e52 0x35920c9c0d90816) (w 0x10ec0ae84b1059e 0x279c1838c410062 0xd541ab84670012 0xdec2d38edb1e52))) (q (q (w 0x36448f82ed0816 0x17526b2c1930d9a 0x247c6b28ed78392 0xd5c36680d90326) (w 0x239a0c9cf2906b6 0x296450d88e114fa 0x64c25983651acb 0x454792419381b2)) (q (w 0x23d416784b11e5f 0xd5c23385d51da2 0x3ca40c988f586b6 0x97c69c41938d9a) (w 0x8741014d39862e 0x34e4771421d8446 0x9c05980e90962 0x3c5269cc2f7123e))))))) (q (q (q (q (q (q (w 0x2d4c52f8a190fda 0x10f252fced51dbe 0x3b8e0188ed58a0e 0x12cc59c8bcb14bd) (w 0x297a78ac4670616 0x1a6c2738ee3062e 0x138c69c80211e2a 0x168c2d4859d0616)) (q (w 0x12cc1b2837b1db6 0x240c980d90816 0x279c1ad835506ae 0x1b3479488f508ce) (w 0x235c31188de81b3 0x186430a88d48327 0x91434141938326 0xc2366c64106ab))) (q (q (w 0x39dc64d48f58a22 0x3a9a4f3c0d90dde 0x297e452889305f2 0x31241ba840b0951) (w 0x223c5fd88169a73 0x207e40f88a097f7 0x238c44a8623120d 0x14ea753c8a711b6)) (q (w 0x2992771c3b30762 0x23944788ee511f2 0x38ec5228ee291f3 0xbe440f4ee59a72) (w 0xbe444a481f97f6 0x207c3714bfb914e 0x20643f1897f1d4e 0x297c3508ea79036)))) (q (q (q (w 0x3a9c42d86a29e2b 0x169c4f9485b94be 0x3a9e4f3837714bf 0x207a794c1850511) (w 0x1a8c5fd881b0fc6 0x27ac40b4ebd9d7a 0x23b444985df1026 0xc24f5c8a511c2)) (q (w 0xa2c4db4f31848a 0x209c36f8287107a 0xc412286830c22 0x12bc01184e9034a) (w 0x141c4418b5106f2 0x27e24dbca450a16 0x23b446c86510c46 0x220c27489b711c2))) (q (q (w 0x1c2444b49b786ca 0x2d4c45488f11286 0xa2c09680409287 0x216e4a18ebd10b6) (w 0x224c46c8efb0ca1 0x216c470886911da 0x16642d389b71286 0xddc1d983b50762)) (q (w 0x3b942748ea70a16 0x216e4f380d906ca 0xa22434ca550951 0x20ba4dbc6990b06) (w 0x10a4fcc4af158a 0xa3c47b4043821e 0x23bc436889704a6 0xcd414183e71152))))) (q (q (q (q (w 0x3a9c2a286d10dae 0x12bc41781a50096 0x2d4c1bc8a550046 0xecc1d885990b4e) (w 0x216c522886906ee 0x27ca025c9e701b2 0x12b405e81030a7a 0x2c0bf8030851f)) (q (w 0x1d4144485b8502 0x2c018829902fe 0x27cc285850710b6 0x3a9c78a89429d4f) (w 0x2904011828f09d2 0x29541d985990b4e 0x29141bc83771db6 0x12c347869708d2))) (q (q (w 0x12e06c836513ce 0x2b32147cc5d0015 0x250e62485b10c62 0x10e2548043095d) (w 0x2dc14481450015 0xa3c01349e78216 0x1752147c0ad016e 0x74a566c563038e)) (q (w 0x173c2e9856306aa 0xec41bc8a55004a 0x12c6b5804b1286 0x174c77081d29287) (w 0x250c2d383769893 0x250c52a87789287 0x142c7714943948a 0x18cc31a81cd13e6)))) (q (q (q (w 0x169c2e785d5164e 0xde41bb8a55004a 0x12c4a18693148a 0x12a47068c9a8097) (w 0x3642d68a4514aa 0x7476e49438096 0x27ac6048ebc9d4f 0x69459789b70316)) (q (w 0x12a4257877909d2 0x29141bc8a550046 0x2d424dbc5ad06ca 0x250c4db4ee1886a) (w 0x2c7a4a1c04b01b2 0x12cc20583750b42 0x64c41b86de86eb 0x27e425448379456))) (q (q (w 0xddc52a80230b42 0x148444849b786f2 0x250c1ba89b693f3 0x232a1bac04b06ca) (w 0x3aa440b88df167a 0x3aac350881b0fc6 0x295425485091287 0x12a24dbcedf06ca)) (q (w 0x3ca258fc6f51dc2 0x1a741ba4b3d8d22 0xa2414e8d8c86eb 0x21a20bcc1790502) (w 0x5e4018429d948a 0x363640b887a8d3b 0x2f4081853d1285 0x250a755cedf095a)))))) (q (q (q (q (q (w 0x5845fb49439dbe 0x141c0188ef517ea 0x16b475589430a16 0x3aae23486970d26) (w 0x12b429e81030179 0x13a428488368a7b 0x16845a98ec70a7a 0x8c01283b31d56)) (q (w 0xddc76d8a551db2 0xdd42348a4506f2 0xdd602583651dbe 0x17543bc81cd164d) (w 0x29141bc8a55004a 0x16b441bc55b1792 0x39e2755c3750096 0x29ac43e4e7984c6))) (q (q (w 0x3b960ac814e9d8f 0x23b446784c30fcd 0x391c35f82be8fcf 0x1dec3f18ec70ad6) (w 0x220415fc6a11036 0x6cc34e87e71c9e 0x192c59385d30a8e 0x20bc5978031000a)) (q (w 0x8c01284af013a 0xd94522837914aa 0xec479580d90a26 0x12c2d583a71c76) (w 0xe9e1ba8eab106e 0x3aae2e9802f03a5 0x20bc00288111891 0x8c01284af0ef2)))) (q (q (q (w 0x3126522837914aa 0x1b7c3f8c7f115f9 0x206c40c87e312fe 0x227c409888c95fb) (w 0x224440988a29df7 0x25fc3f88efb0c32 0x206c40c8afd0fc6 0xe9c62447f18d42)) (q (w 0xdd402588371c76 0x29142848868874f 0x20de41b837495fb 0x31262e782250ba9) (w 0x1fc277dc03114aa 0xd9452a84af02f2 0xc477d869509d2 0x141c41b85ad1dd2))) (q (q (w 0x2bf452280d9053a 0xa760258375074e 0x12ac1d983b1151d 0x291414e850b1a72) (w 0x10ec256429d874e 0x27ca0e6c0bd039a 0x23221d3c6430b42 0xafc2a483b18986)) (q (w 0x279c72788811d8e 0x1f9c28984ad013a 0x6cc34b83a70cb2 0x142c29e42bf805a) (w 0x312459381cd057e 0x941d985cf0baa 0xddc76d8a550046 0x1a4c2348a4506f2))))) (q (q (q (q (w 0x3641b28375053a 0x363c01841cd8096 0xa7652288690a22 0xddc2d08ea71455) (w 0xa7614e804b06ca 0xafe4478c9d1121 0x6a414588f710fd 0x2d4c12086ed0452)) (q (w 0xc434e8b3f1c9e 0xdd605e8b2f0a22 0x26e415f8d4513d1 0x3b7441e82f915a2) (w 0x28ac49181930dbe 0x2cbc0d2837516a6 0xde452a8023095e 0xa742d585ad076a))) (q (q (w 0x13a402580d906ca 0x11f214eca4510d2 0x2064604897f109a 0x2cf45158f1310fe) (w 0x8c2d081a50da2 0xd941bc83770062 0x3274451437589d2 0x248c15f82f91142)) (q (w 0x2d4c597869d1456 0xde41ba80230b5a 0x14242838b51095e 0xd9443484e9053a) (w 0x734522804b01b2 0x146e38b268097 0x8c01284af017a 0x734522837914aa)))) (q (q (q (w 0x3c24442404b8096 0x225c55d8856853b 0xdd60348cc6857f 0x1de45a883d906f1) (w 0x12e522804b005a 0xe9e0188bf50015 0x286a1dac2531125 0x55a23eca2901a6)) (q (w 0x3c2c025453d8e9a 0x2e1a025c1cd148a 0x73619e83410546 0x3bd206fc0e501bd) (w 0xa2234ec69717ee 0x22320bfc69702fe 0x2f0a3a6c88714ce 0x79433047e781b6))) (q (q (w 0x3a5c53d41e58cce 0x12b23f8c8531122 0x2a41bc6f51dc2 0x21420bfc03102fe) (w 0x2aec42749239576 0x12bc2888b5093cf 0x141c2544a8f8956 0x36c5974afd87be)) (q (w 0x2cf6278889c964f 0x352259fc23d0405 0x2ac44514b5187be 0x142c60c84ac9787) (w 0x327608584ac9833 0x3272477cea311dd 0x130c44e4c9d8226 0x24c453a4d39914e))))))))) (q (q (q (q (q (q (q (q (w 0x3526022800a94eb 0x22820bfc46902fd 0x232a426c84d1786 0x23225e1c8e31a5e) (w 0x2f0c31188db1a5e 0x20644c2897f0dbe 0x30cc45a4d2f9036 0x34bc4f486a111c2)) (q (w 0x29e63118a7893d3 0xd0a619c5070a75 0x29d43934dc78cf6 0x225c12981690aa2) (w 0x22a447288dd10da 0x29d6038803090db 0x23a44688b11116d 0x2fe45194b1191b6))) (q (q (w 0x1de45974bf98532 0x236a597c697095e 0x130c46643b18762 0xa9c0974ea791d2) (w 0x144c680833d0682 0x16a437786ed05ea 0xddc01180250b46 0x3640258bb306f2)) (q (w 0x1a6c52286d085eb 0xdda76ec04b1d8f 0x3b7417a4ee18b3a 0x216456d886e85eb) (w 0xbe456a890695b7 0x21bc0b48619051a 0x21f443c8859108a 0x15242f4870895ab)))) (q (q (q (w 0x23c446e88eb112e 0x11a442d4edd9152 0x69425684af0a0e 0xa6c5978283193a) (w 0x393c56a887090b7 0x4b442d8edd15ab 0xbd406c83650a8a 0x8c52a8edb148a)) (q (w 0x16a42d183b306f2 0x3b2402583770b3a 0xddc2d185a90b3a 0xa0217ac2f50096) (w 0x3aac5624185830a 0x2044417851b000a 0x204625484af0ef2 0xbd242dc02f0a31))) (q (q (w 0x1962025c04b1d8e 0x2a17ac5cf1892 0x142429d4c9d9b4a 0xe9c34e80309d57) (w 0x3b3676680309d8f 0x72c41b8ebf1909 0x142c2564c858592 0x37d43904edd8172)) (q (w 0x3c2625182d89df7 0x296447684c3119d 0x1a0a789c56f1bae 0xc47668bf70436) (w 0x2a5654a86509e2b 0x195c16c81450b29 0x157c016802b0172 0x2e428988369e53))))) (q (q (q (q (w 0xc40b98ecc906f 0x1a842a88a789e57 0x23c446d88e3116e 0x74416c4a7991da) (w 0x3cd61738d6e9e67 0x3cae34b86931e55 0x53c25185870de9 0x1a5c3498c8505b2)) (q (w 0x2e546dd8ecc8deb 0x1a5c34988370dea 0x23a430a88f08deb 0x336c37a800a990b) (w 0x2954234804b01b2 0x941bb85a102c2 0x30cc4a146f586f2 0x1a4c0058f291d8e))) (q (q (w 0x1bd464e84690d2e 0x11a402580d906ca 0xecc76c8a551db6 0xddc2d081610b32) (w 0x12c7508379004a 0x3aac78946f58d1e 0x14443774dbb82a2 0x3bcc5a98dbb1e56)) (q (w 0x11a464e8365106e 0x68c116483794aa 0xc479581cb02e6 0x138c4a18edd1daa) (w 0x16b441b800b193a 0x11a402580d906ca 0xecc76c8a551db6 0x3c520b9c6f506ee)))) (q (q (q (w 0x68e34b86931866 0x3b043f4898d1d35 0x3b740d148379102 0x3b6c1b28ef3106e) (w 0x169c0b083b314aa 0x5cc1bc802506ee 0x12c64e804b0dea 0x12c7508a5508d2)) (q (w 0x2fdc32a41738d1e 0x68e37786ed0a22 0x2e542518ea51d99 0x1bd634b869305a6) (w 0x1a5c34981a30015 0x3b8406c816108d2 0x16a42d18379004a 0x3b8a0d1c17306ee))) (q (q (w 0xc40e582d90946 0x12c06c8edd1daa 0x3b6452a8edb0d2e 0xddc2d1800b09c6) (w 0x68c23481731dc2 0x20c43da8e9a906f 0x1bd2619c2db0d86 0x3c0461982d30172)) (q (w 0xd9476f800b106e 0x11a434b804b01b2 0x168c76c8a551db6 0x941bb85a902c2) (w 0x5cc77081a306f2 0x32740b9804b1796 0x5ce025846914aa 0x53a0d1c2650015)))))) (q (q (q (q (q (w 0x604018414f838a 0x2e5237ac55f1d9a 0x10ec4a1859505d6 0x1bd241bc55f0a0e) (w 0x2c41b86f584ca 0x37043bc84a902c2 0x295476c80250b42 0x3641b2837906ee)) (q (w 0x165241bc1730096 0x269a4a1c4370876 0x2202619cab10c2a 0x206c3f188170bbe) (w 0xdda6ddc87f0d42 0x370241bc8370b32 0x12a2752c00b14aa 0x12a529c17314a6))) (q (q (w 0x2e416c4eab9d4a 0x74476cc0311d8f 0x2f246b68eab04ca 0x20de02580d9106e) (w 0x12a425583ff1a85 0x141c4f48dee87ff 0x350e17586d693d3 0x37be6298dc10015)) (q (w 0x3aae0b9804b1dce 0x3b764708a9511d9 0xc40e58d05136d 0x99406c8b1f0a22) (w 0x5cc54780b91d56 0x36458f4ee38096 0x2a5443d4b1f82e6 0x39dc0184f139102)))) (q (q (q (w 0x2e406c8b1f0a22 0x3b8c0258173151e 0x2c7e79a83fe951f 0x64c36f4ee384ca) (w 0x2cd44bf88291e2b 0x2c82794c8311056 0x28ac0da8f2b8326 0x3641b28ee309d2)) (q (w 0x2a3c0258eab02e6 0x36458f4ee3906e 0x12c755826502e6 0xd9416d8f12963f) (w 0x20c477b88e09e27 0x34bc4408ebb0d42 0x56c0a68ecd0a0e 0x220c78982d1172a))) (q (q (w 0x3aac13280d906ca 0x314c3bc84e9106e 0x2a3c0258173163e 0x239454a88f082b7) (w 0x235453388b0952b 0x281c36185df1a5f 0x1a8440d8819133e 0xd9416d8edd14f2)) (q (w 0x2a3c58f84e9106e 0x3aee771815b0b4e 0xb440e589e90061 0xd940ad85a71d76) (w 0x2a3c755826501b2 0x1de42748ee3106e 0x5cc0258b1f18a6 0x56c6a1804a82b7))))) (q (q (q (q (w 0x20de1328f3282b7 0x20da4f4c2651711 0x2a3e7528da5094a 0x364025815b14a6) (w 0x2c7e34d86d882b7 0x294c06c8a8f0095 0x25fc4c68c9e94a7 0x3a9c76087e10fd2)) (q (w 0x2d4c7588f290d82 0x10ec28385951dbe 0x72c0a68031086e 0x37bc1328b9505a2) (w 0x1de427483651d26 0x38f4018414d98a6 0x534288800b04ca 0x5366298dc10ef2))) (q (q (w 0x3b9c1ff82651add 0x12c06c8b1f029a 0x536529815b02e6 0x3bba1ffce9302b5) (w 0x20ec59a899f1dda 0x2a540c986df107a 0x13a41b283ff16a6 0x53452982db1dc2)) (q (w 0x330477643ff82b6 0x3b7c16d83651102 0x14440188b5316be 0x1de40ad8ee107fe) (w 0x5340b98a5318a6 0x56c0258bcb0096 0xc2025c17310d2 0x119c3bc8b511892)))) (q (q (q (w 0x56e6e98202829b 0x5ce216843b0d05 0x5341b28dbb10f5 0xffe025835706b6) (w 0xb9c434c1c1167d 0x2a3e79682d094a7 0xffc17586d707fd 0x2a5679586a087ff)) (q (w 0x2c7e11082250b29 0x21ea59fc5db0291 0x6d60da887d178a 0xa5c0c58ebd13d5) (w 0x16c4126833b0516 0x141c79883408317 0x62c2cd89f293d7 0xd9427489eb14be))) (q (q (w 0x20bc06b87791b02 0x53423384af000e 0x12c1ff835706b6 0x6d4515418b81b2) (w 0x5340c584e906ca 0x62e025835706b6 0xd5c3bc86cd0061 0x1444202804b08ce)) (q (w 0x26da0dac18b0a12 0x5340c581b508ce 0x62e025835b06ae 0x12bc3bc8d810dad) (w 0x119c00383ff0316 0x238a0c5c04b06ae 0x62c25441b58a96 0x62e025835708ce))))))) (q (q (q (q (q (q (w 0x1aac34c82c713d5 0x142c1ad8edb0a8a 0xffe1ab8467095e 0x1b7c41e8cbb1101) (w 0x91434186111d5e 0x13a41b283ff0a62 0xd6c62485970b46 0x62c1ab80d91766)) (q (w 0x12c28585070062 0x168c3e784ae87ff 0xffc1ab84670a16 0x62c5f2804b0316) (w 0x14445af803087ff 0x188c63388c8880b 0x3b043f4898d1786 0x32ec418883d0dbe))) (q (q (w 0xd9477584e91102 0x5342338779080a 0x168c025835706b6 0x2f941ff818b0b2e) (w 0x8c53943ff8316 0x62c1ff85a306f6 0x12c003846706ae 0x1016122834087ff)) (q (w 0x1aae6e98869004d 0x9441b28e8910f5 0x1b361ad8edf0d32 0x20be16882190679) (w 0x3632366c0330d99 0xffc3664869966a 0xd5c1ad814d0316 0x20c21ffc04b08ce)))) (q (q (q (w 0x130c46546cd90d2 0x22dc0a488d090d3 0x130c44549b791c6 0x16bc1b986aa93d7) (w 0xc2515c00902ba 0x29ce2838a5f8a16 0x22725a8c43b0cad 0x21ec43e88990292)) (q (w 0x52676f8f1b003a 0x3c040a4859d1d95 0x26dc474414986ca 0x340437649b79dbe) (w 0x12a25c4c5a90682 0xd5c0c58be507fe 0xb52025c04b08ce 0xd945f8418b9ba6))) (q (q (w 0x24ea1abc04b0966 0x168c1bd43ff85da 0x12c1ab840b1277 0x3c5450c883a9787) (w 0x31242ce88f916a6 0x29141ad8a7306f6 0x13a420584b306ca 0x2f0c1ab804b0932)) (q (w 0x7546c3814886b7 0x16a42ce80211e42 0x370c1bd84e70012 0x3641ad885b06f2) (w 0x2f0c1ab804b0816 0xd6e34d8a3c8293 0xdea0a4c3570292 0x8407180e91712))))) (q (q (q (q (w 0x2f0c025840b09ce 0x52406c83571766 0xdea0a4c35706b6 0x92c0ad44998b3a) (w 0x23e622a8ed482b7 0xd0250cca1b11c1 0x127c6264b898a6e 0x32b40134bc38d2e)) (q (w 0x28625e2c4d50a6a 0xd9478f8a590ca2 0x13540138ed70966 0xde423381491c76) (w 0x12c2058dc314aa 0x2f408185429433 0xecc76d8a1917e3 0x2954258800706f6))) (q (q (w 0x119c0a48e3b09aa 0x2866025840b06f2 0x138c21e8a2b0061 0x135405c80271dae) (w 0x1f540a48e3b0962 0x119c76d8dc314aa 0x28642d4893b06f2 0x138e025840b06f6)) (q (w 0x38ec25884d517e1 0xecc76d8a550292 0xdec1bc8467000e 0xece271804b0816) (w 0x3641d98bb31c75 0x102c1bc84670292 0xd6c1ab40d98096 0x2e425840d981b2)))) (q (q (q (w 0x12620a4c4670062 0x3641ab804b0816 0x236454c88e08097 0x232c61c888a86af) (w 0x9472443b390c2 0x138e1ed80308933 0x10123eac6231605 0x134478c4405860e)) (q (w 0x28ae31b8cf09433 0x260a52ac69705b1 0x14fa4c1c2f70c22 0xb4a1dbc541076e) (w 0x53a3f5c6910fd6 0x2ea20a7c2e7172a 0x28641db4ba9933e 0x1a4462687ea97e3))) (q (q (w 0x3a420084e68fd7 0x313416984b11432 0x9a624c0bb125e 0x12ac25480b307aa) (w 0x28543704c5388ce 0x319e08a8030942b 0x1a0a64fc2671ba9 0xf6c2584cad8c7e)) (q (w 0x144449c42cd859a 0x330678b892e9977 0x33c645b84c31159 0xb426b7c25f1cdd) (w 0x1b820fac2e703ea 0x172c16b4d878326 0x363671184ad0d2e 0xb5c0d1cc9f0345)))))) (q (q (q (q (q (w 0x37066e98d6e9b77 0x21e44378c3910b1 0x20844988dd590f6 0xfc42254def9816) (w 0x21121d1c3a10746 0x1ebc1d142938526 0x154c2bd43a38e0a 0x38f6037800a8897)) (q (w 0x392626684cb0e25 0x2d56016850b16a9 0x39be44f86231141 0x2ea641d8e151751) (w 0xabc438830505a1 0x16fc0d98a6d04a2 0x267c3fa8a8105b6 0x2d4c51282af8bbe))) (q (q (w 0x2c526f7c6231bde 0x1a8c6ad81630516 0x1fb440d883b1516 0x21ec6f78878962b) (w 0x96c6634def9102 0xa43c38a6d0606 0x108c4bf8d5b01fe 0xa2c35189bd1032)) (q (w 0x58c4378b150502 0x2a643128c3902ca 0x243c42c86231516 0x2d4c52086910162) (w 0x59643d88791bde 0x2a646fa8cbd1ab5 0x33e43288a651502 0x1f8c4cf893112fe)))) (q (q (q (w 0x189640d88211032 0x35420e87a11a29 0x2a044a783f703ce 0x2cd40dd8cf90ca2) (w 0x20ec3fa899f107a 0x107c68a46518dbe 0x189c61382e08f43 0x1c0c3c086df0dc6)) (q (w 0xdc42f9856a921f 0x133467e86c4929f 0x141447e8917162b 0x32f26f7c9b5197b) (w 0x357c3624e158846 0x2a142618b31032a 0x1e1c12c8302832b 0x9cc181c029198e))) (q (q (w 0x23dc07d803b08ee 0x2b8406c478788f2 0x3cc29340d986ca 0x245c3d788fd0892) (w 0x131c6e84527803e 0x1ebe1ec8410898f 0x2642570c4831c41 0x1b5c34784a907b2)) (q (w 0x331e2fc84d31bb2 0x261436e8e150af5 0x20844988df5133e 0x1f8c4a7881912fe) (w 0x32f26e8c5491036 0x24c46fa899f130a 0x26d42a4894f1042 0x206c3f187471ba2))))) (q (q (q (q (w 0x3856440881912fe 0x1f8c2f98d1f1c81 0x13442084d1f933e 0x3a4e2fd83d91d13) (w 0x2fc6013812b17e1 0x11745f885fd1881 0x15aa755c6111d4b 0xdc478f8eaf87f6)) (q (w 0x59c3168b7c9d63 0x385670a86a082cf 0x37ba3e2c5610f89 0x11242944def9ba2) (w 0x31f436287ab019a 0x13d427b84c30e3e 0x7646e886e08a53 0x3a4c7528bf10c22))) (q (q (w 0x20643f1897f01b2 0x11742a484e91036 0x1eac08d40d98d42 0x23f438f8529122e) (w 0x1f745428df50bea 0x267c68f893112fe 0x206c41088191046 0x13d427b86a10986)) (q (w 0x385443580d910c2 0x5942d8839d0cba 0x17ec0258e9281b3 0xd0469185408237) (w 0x1b8401882f7024a 0x184433886350c6e 0x267c22e811b1d4a 0x13a440c897f1036)))) (q (q (q (w 0x36446d86a11d6e 0x1ffa06cc1650b62 0x59406c84e9198e 0x14a63c386e281b3) (w 0x2064503897f13da 0x208449881670a92 0x2ee478e4bf18d46 0x2fc606c8bf098fb)) (q (w 0x20644bf8eab0dbd 0x331e22e811b0d42 0x4ac691cf310685 0x1b8c30882f718fa) (w 0x141c4e6845d0dbe 0x2fc41458cc70a16 0x5942d8845d0236 0x13346444bf181b2))) (q (q (w 0x281c2944c89984e 0x2064315862d12fe 0x21da294c6a3137a 0x267c4dc8d1f032a) (w 0x25fc40d88230fba 0x2fc444081959032 0x348a5f8c6a101b2 0x3a94095850b0a0e)) (q (w 0x1b8c30882f718fa 0xa2c22e811b0dbe 0x14a62a48529139a 0x37d44f685f50a4d) (w 0x24c44bf87dd150a 0x26e4598899f1a3e 0x206c41088191046 0x21ac29488610d42)))))))) (q (q (q (q (q (q (w 0x16c41ce865d17e2 0x2642293c0d902ca 0x134c22e86d70236 0x7444e45298bf2) (w 0x21ae52089911aaa 0x11241b883f50ad5 0x148c079871f0f56 0x12cc4e244498a4a)) (q (w 0x17e432e886b0892 0x1b8c17b89ed0a92 0x116426b84108893 0x1122435c5f907b2) (w 0x206c41187e30fba 0x25fc36f862d0d42 0x21ac1ce86a11032 0x18b620b857a8893))) (q (q (w 0x14a42fc804b0891 0x3640b285b10a4e 0x18a415d40d990f2 0x1d7c47e80f9057a) (w 0x1dec3a3871b122e 0xc2401841658fc6 0x58c14042bb860e 0x11261338c48857b)) (q (w 0x36944f483d91ba5 0x158c1328bfc8a4f 0x36606c887e8a53 0x194436f8ad306ad) (w 0xd5e46c88e10c46 0x2a2d8c45b1d25 0x374c1018c9f02b2 0x72412489130c53)))) (q (q (q (w 0x260c2e8486b8b62 0x1a8400581d1106e 0x24bc71180b30d26 0x21ac50c80271bba) (w 0x12c2d884e901b2 0x724012862890d7 0x18a624c82491bba 0xf846a68a2b0291)) (q (w 0x3a46dd49838ac2 0x3a3425849cd8166 0x36942ea86931457 0x260c4e684e707b2) (w 0xf3c01849cd89d2 0x2c1e7c2671892 0x39c05984b107be 0x139c1ec8a2a81cf))) (q (q (w 0x7440e78ef301ce 0x39e2748983139a 0x129c37082f705b1 0x1a4c2e885d50c22) (w 0x74477949cd8d2e 0x260c0738e23139a 0x1a84314881912fe 0x39e06c84e910d6)) (q (w 0x1502314c3d91b49 0x28646c680e181c2 0x27f445b486b8166 0xb6c6c6498391b6) (w 0x176436086c30966 0x206c3f1899f1306 0x17f45dc80b30d42 0x3642d380e70bb2))))) (q (q (q (q (w 0x1ecc45b40e789d2 0x28ae0968344939b 0x35ac3414ad38546 0x21e25f8c1250a6e) (w 0x2ff672787cd8f9a 0x1b1416d8345052e 0x9245f882490966 0x273451386a11036)) (q (w 0x39c06c85a70966 0x5640e382029893 0x393c2a38a3482b3 0x70e67a81c30ba2) (w 0x69405b80311ad6 0x31f623484ab15fa 0x19bc31b8c2b0a81 0x2c2b18c5d1a9a))) (q (q (w 0x206463e84e91bba 0x364350802109d2 0x3b92624cc4901ce 0x241c4f58e7902ea) (w 0x184416d86c51a72 0x158c0e38c5d02b2 0x70c5ef42498492 0x12ac0d280b71ad6)) (q (w 0x84124800b08d2 0x206c4cf84991bba 0x364350881912fe 0x39c2748c491d72) (w 0x39040f48cbc81cf 0x347c6fa85031bae 0x12320e1c36f0a92 0x92629d85410252)))) (q (q (q (w 0x1f8c43c81c310e5 0x24c440d899f130a 0x169c40c897f1042 0x17da0e1c6a101b2) (w 0x273401383fb0182 0x7a42da865d0b62 0x22dc46d85491556 0x305423e85f68b63)) (q (w 0x16d432e85b111a2 0x260c0f4898506de 0x2aac350881b0fc6 0x16c645b88db0a92) (w 0x12c06c85a70386 0x286412440e781ce 0x130c4fe88c88387 0x267c2d886c119e2))) (q (q (w 0x70c350881b0fc6 0x3642d384e906f6 0x2ee42fe86750bb2 0x32e2073c0e70bf6) (w 0x37ba0e1c21308fa 0x37d455586f903d2 0x267c4c288d51162 0x20644bf88211262)) (q (w 0x92640d87e3129e 0x177c37c8625115d 0x92640d87e30492 0xdbc2f085e30385) (w 0x260c5458a991ab6 0x25fc46d88e3116e 0x206412487e31262 0x169c350881b1042)))))) (q (q (q (q (q (w 0x39e0738b5301b2 0x8342f181db0ad9 0x170c09b816f05f2 0x1c8c3ae878d0e9e) (w 0x108c659838101fe 0x2a2c54c8d5b0426 0x1f8c3fa893112fe 0x3fe40d88211032)) (q (w 0x72464f81590015 0x39e073887e826f 0x30aa08dc45b0235 0x27d41a08455039e) (w 0x17641268dd30d06 0xbdc3f185490df2 0x1b7c37188730c22 0x1a8440d881912fe))) (q (q (w 0x1a820e1c5a70236 0x65644081c3032a 0x1b8c2fa8c8910e1 0x267c68f897f0df2) (w 0x1a8440d88190fc6 0x22044398549070a 0x169c43c819510f2 0x65643f80e701b2)) (q (w 0x380a0e1cdd31a95 0x79c361420d84c2 0xe062fa8aa70493 0x188c36f86511e1d) (w 0x35d444745b19162 0x30c449a816305ee 0x281c54c89db0dc6 0x208440c893112fe)))) (q (q (q (w 0xe1c5b886a100c2 0x16c65a985b1070a 0x299454080d5121d 0x267c4bf8a890702) (w 0x1a8440d88190fc6 0x2d4c2d888af11aa 0x169c073819514f2 0x23b22d8c48f01b2)) (q (w 0x39c0ca85b106ae 0x90c34140e7891e 0x3774308828f0062 0xf7c22f85f90956) (w 0x65627484a907b2 0x1504121c1030061 0x246c3378637051f 0x12ac06d802703e6))) (q (q (w 0x1b5c346868f1a9a 0x17e4269811b1bb2 0x16c63d9887286af 0x21ca2e1c5a70966) (w 0x20844988195161e 0x169c2e18f0b0d42 0x65627483570bf2 0xd5e269811b1389)) (q (w 0x6562fc81951d6e 0x31043468d4d08bd 0x65406c445f9482 0x17e422f419581ce) (w 0x1844269891f09ae 0x6541ab8ea288bf 0x1b7a0cac0e70bf2 0x1a8440c897f08be))))) (q (q (w 0x173c1fe899086af 0x93434686d70d06 0x25fc36f86111482 0x169c1ab86a11032) (w 0x65407380d90bf2 0x169c43940e790fe 0x39c43d419581b2 0x25fc07f8b8c86af)) (w 0x123c35086231032 0x2d4c0c7819506ae 0x21fc43c80e701b2 0x1b3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,224854557343762),(14,139653010489403),(15,224855228514332),(20,222656339492894),(25,2040053),(31,8783256402224077411100783257337878),(32,65288783480752204265234568),(33,8117553796212875280533),(37,129758010237125),(42,9187550532427431878822),(65,208915598368813),(67,770066709206390764203665465366),(72,119309428031637),(79,71032693923596414051778719),(81,279808000370456427567348285470),(88,2007231),(97,1121530463204597913),(100,7017946483096804039786753329315858),(101,2877899259225504415765),(108,76775940216085131269202047),(111,104465417085077),(112,8302034753246813724829),(121,210015244001311),(122,139104597401819),(128,129660762420795607546544150),(141,8892389117548641870029),(142,7139687984254186013067531390222359),(143,8892249482318210072735),(145,9335137999664952705249),(154,596759038581902315398909116508),(155,4787230564476105156161846608502953),(161,995400533492850834),(164,67103463590368790980288686),(166,71335294344912241560207555),(167,68311319413245556464844963),(172,71335294173751263377039523),(173,72846488413821338616414372),(178,38091780363808404781575575200310085578731458732060),(179,1612358492499599401),(181,10773362440047520178213),(184,14094897809208430526543),(185,1085497267535339696),(188,57430728741762815776506011),(191,542281515644913593256714158230),(194,8523251547150365376687),(197,918838790138970266),(201,1080992568865448047),(203,22817611796),(204,752757008528485587979675664392),(205,1720444884228071486),(209,8080547705979137319082),(210,102265051635863),(214,9187518980837935972488),(218,138554169589859),(221,4686036005155968368732),(225,8670956115124821647538),(230,8264997132316985073819),(239,114859537981652103437107245),(242,1657386792661942317),(246,11437553315291949621270),(248,1071985919098699949),(250,1067457577842262189),(260,1720444884227596335),(262,855785096552456355),(270,8707723493685574607012),(280,1121530463137759433),(282,8121049138),(284,139103322218685),(289,113261375922331),(292,1711436585125650469),(302,2435231456198285082642),(311,945894393560868001294238294071),(315,767592343199653063989620260905),(316,131957100691567),(317,11437233557518980341782),(327,68010268698597899174789275),(328,100063678767129),(329,83571004350505),(330,1720475121737277499),(334,12618410716013783662650),(342,1085498367650144337),(343,15385408784932434436194),(347,1121530461124231321),(349,13825990843),(350,855785096552529959),(351,12618716960788445118558),(352,777464126407284140666438107162),(358,549711573879897606298606723251),(378,628946084214071732561583390922),(385,2089281329283008404124826912145426),(401,1148531167496429742),(402,1144028117624897718),(407,75264635295550612832911551),(420,188022797148227),(423,12027736557651680100423),(424,445897599628140562),(425,15827747808692906000451),(426,1085498367919390895),(429,139104932954331),(436,123159329726664),(442,31132459540458438559776791),(448,1711436585998499885),(449,188025011822665),(450,4685936919366223913033),(465,6652907677583645515864133500911624),(466,831994842449487004186045874184),(467,71939609590682877617750162),(468,71334740848004541286244489),(470,123159933067357),(472,1135033564967780445),(473,886435798553740825156054212704),(474,1116992771199557683),(475,8597196170325365694624),(487,41875185104438074080731194292605976723),(499,9335156015711991038079),(500,69825901224006),(502,1558297154224234522),(511,9334908288042316177562),(514,1085470876840091808),(524,1657386792527847503),(525,27717001295),(530,22952140879),(531,1040435979809603753),(532,129206509461594),(544,34155733437280435375947804),(545,1585336895406874701),(547,17114448063),(548,76170517976494144914677907),(549,1612349146650951747),(551,71334925383002021839847620),(561,76171182081805395611500753),(565,14631461027),(574,8120729629),(575,140202632396974),(586,856739739850376759401481732117),(588,138553499295917),(604,12765583799854018551837),(610,131949919068267),(611,208915598680141),(622,1139544862318403771),(623,138553499295962),(625,986399931912011934),(636,188023401308239),(650,139653010940122),(652,1144037465621381295),(656,69827377897575),(659,8707921669112615887011),(660,1071985916682657955),(670,2804103279580172009500),(683,229255355588658),(691,229256563753010),(696,572023680042541147),(728,13422764124),(752,23891632205),(771,138554573168874),(772,76473598080719780161757392),(788,8707921669113622519971),(790,13208364209366475874383),(791,102266125508775),(809,1103504516601798815),(818,1085470876638748832),(837,28991832114),(846,8818561601159636050084),(853,8707782039930974535836),(855,8892393607402762928297),(870,209472669450308),(889,140203907596463),(890,8523323606392395554974),(891,213859441066002),(892,195720318304329),(893,216058464321554),(894,181974409265182),(895,218257487577106),(896,220456510832658),(897,220457182003228),(898,224855362748446),(899,572025879401340998),(900,486442640389660727),(901,1661881595122647120),(902,23019331640),(903,1085496718383702214),(904,3252489),(905,213310356422684),(906,2804125800877313556508),(907,217708402933788),(908,220457316237342),(909,222656205258780),(910,113262516879515),(911,213860246470686),(912,2878034374362090684444),(913,217708537167902),(914,207264518987831),(915,28454961202),(916,7010609525906390458528),(917,28253634610),(919,855784546461147305),(920,3252501),(923,23576045938027306682605586),(924,22972284108085281740259346),(925,2793753),(926,14351828114618972332050),(927,3219739),(929,28723396658),(930,123153826127934),(931,1603350193733214249),(932,4685968444563615367218),(933,3219749),(934,12618608884295005880374),(935,3252519),(936,23576045938032805247467550),(937,3350823),(939,1765480878152605755),(940,1477220814649892889),(941,3186987),(942,3219755),(944,3514711),(948,3514715),(949,3383643),(950,3383607),(952,3449143),(953,7140240110045289810226628444880928),(954,132507192058014),(955,3547447),(956,990912328639266975),(957,3416379),(962,2877975834164675854366),(963,6936883697071834187312884003307566),(964,139100771770522),(965,3416411),(966,3219787),(967,3219805),(968,27505866598602031528951835),(970,3252551),(974,3481929),(975,3800470675933014556722),(976,12175278980096028401733),(977,3318091),(978,855785096552529943),(979,71938096818042949724315811),(983,71335294317890093301997764),(985,8120926281),(986,3449173),(988,53882244333618),(989,10403119255),(990,27716730902),(992,25703464982),(994,8670956118423893475523),(995,1121530462130856089),(996,76171182144862937689981130),(998,27986280498),(999,900828239852978331),(1001,8781713157805590323373),(1002,4685954936513781022790),(1004,1039984493496940816688422330423),(1005,1071985917487964323),(1006,3514721),(1007,72544330885527005354639528),(1009,3416421),(1010,606662861238527942963800531103),(1011,104465953955995),(1013,9039904515644231999642),(1015,197370860912702),(1016,103372013050144052695203952),(1017,3383659),(1018,3416427),(1020,3481963),(1021,1121530463808970935),(1022,981884784526180375),(1023,15033426015),(1025,8781713157805590569050),(1026,139104060137651),(1027,3481969),(1028,8634112177563251892320),(1029,227055728287799),(1030,130299040858185),(1031,1071984270166769859),(1032,23204059510252593697992216496575287926814313644188),(1033,1720444882952609847),(1034,131957099831405),(1035,195720318378052),(1038,572023679236948024),(1039,881484036994646731914408919103),(1043,131405465313438),(1044,13135225823437870047300),(1046,563016481123041336),(1047,7010609527556261953711),(1051,1058450378587398298),(1052,109411956125732189210689610),(1062,115461271264297046370148446),(1069,139653010940079),(1076,1053965466496483421),(1077,4807512975894178713298999415505053),(1078,628944270603823731554139832446),(1101,14630527071),(1143,1144050659827318879),(1145,8523301092793580413097),(1146,1148540515224240286),(1147,66527030607922),(1148,72846562295390820097409222),(1149,1148544913472209071),(1150,215509513912350),(1151,2877989338365145890834),(1152,31132717844420014532444178),(1153,68312389428000567644946627),(1154,123158724870213),(1155,1720444884026351671),(1156,139104127639708),(1157,1860047126156558409),(1158,900829338626359447),(1160,2804202360970796040210),(1161,1062978719374139562),(1162,1612350796187099174),(1163,216059135492124),(1164,139654084739197),(1166,1139541013624758459),(1167,139103053766828),(1168,56631157817417),(1169,12618626872300136022071),(1170,1099007517198532786),(1171,93695551328666912121307177),(1172,11437260579666835947545),(1173,3481957),(1174,59380205125682),(1175,999920078253678739),(1176,3481959),(1177,2941239),(1178,3800380596242677555223),(1179,3088741),(1180,140203907596495),(1181,1121528814004437189),(1182,139104597156043),(1183,9335043397681277264042),(1184,8744747603266966757530),(1185,1040455773703495846),(1186,8338730055519884828711),(1187,628946084140262221769155149892),(1188,1630363545428901930),(1189,131405465510046),(1190,563010433741979690),(1192,1085496718316355754),(1193,1121523314097201315),(1194,1630365194897940522),(1195,2064629),(1196,131404995747998),(1197,26374594578),(1198,136905574064281),(1199,195720318345252),(1200,195719647010852),(1201,3383655),(1202,1121530463808970968),(1203,1148544913472077982),(1204,210562785402905),(1205,572017632124387390),(1206,1612476690000003151),(1207,4464440851153048338457),(1208,136905573990583),(1209,139104060407987),(1210,136905574121655),(1211,139104932921527),(1212,1711436584387829820),(1213,3088753),(1214,140203236507839),(1215,3383679),(1216,572023680713711713),(1218,3416405),(1219,1058466322580046023),(1220,2924885),(1221,59380205166612),(1222,3514709),(1223,25703686200),(1224,16980213949),(1225,66526628053048),(1226,8670969634171383210138),(1227,1720444883154198590),(1228,495452590436663334),(1229,7637866384454172639403),(1230,229256563753020),(1231,3416445),(1232,140203907670206),(1233,136905574195369),(1234,136905574113449),(1235,1724940787072729136),(1236,102816686727318),(1237,1085471976150343840),(1238,1720444884227965007),(1239,1121528812863561912),(1240,8634085152667758051421),(1241,8781695141208057634991),(1242,210015244378174),(1243,76171182126842490121085052),(1244,3449209),(1245,9335151512109880639664),(1246,572023680512278584),(1247,1004372544013058104),(1248,229254751543351),(1249,4169459615997574783049),(1250,139104060408012),(1251,3088737),(1252,113262516822174),(1253,1724931989905834016),(1255,140203236507855),(1256,8892375593004656287920),(1257,210015244525630),(1258,1148521271623344282),(1259,8781695141208057634985),(1260,1612358493171146790),(1262,196819964190790),(1263,1612358493171146822),(1264,3121493),(1265,139104396091548),(1266,9335137996364538552496),(1267,12618608857901358104631),(1268,1058450378654703779),(1269,1008906380478488630),(1270,1720444883556876367),(1271,8080529691030267969683),(1272,208915598811228),(1273,139653010636968),(1275,1121498019423641694),(1276,8855256880340144021558),(1277,12987016787982039982112),(1279,1612349146651181129),(1280,1612350796187099209),(1281,2941285),(1282,12581188418360430002249),(1283,3383639),(1284,51683221094420),(1285,3449175),(1286,1121523314298650777),(1287,93696436758871651297673241),(1288,140203907703006),(1289,3137917),(1290,4686036005156035461182),(1291,1860056472475123774),(1292,123709890977964),(1293,8120926276),(1294,1720444883153936439),(1295,12987016787982039982109),(1296,69827109306430),(1297,69827109331006),(1298,3407993),(1299,3121273),(1300,8120729620),(1301,1013413282600845465),(1302,1085471976418902185),(1303,227065191194718),(1304,71939646596776409353797790),(1305,17114579127),(1306,27716763698),(1307,563009333626634290),(1308,1085495067438309552),(1309,103365905473687),(1310,139104597410011),(1311,139104597278877),(1312,139104597450971),(1313,8892375605649106927791),(1314,14832672962),(1315,1067481769648562348),(1316,17114579143),(1317,855784546461098150),(1318,1085495069048692899),(1319,70126220762173494508462216),(1320,8560329682332281020552),(1321,1062952328142102692),(1322,950363987530563738),(1323,8376949636931952490052127688450078),(1324,23958618180),(1325,59380205322313),(1326,68727597793372),(1327,1013432526403387566),(1328,563009333962178633),(1329,68726658138185),(1330,208915598762076),(1331,188023401332809),(1332,68727597793377),(1333,68727597834332),(1334,27985199154),(1335,102266796187746),(1336,66527634587698),(1337,123710025195694),(1338,927842140230459543),(1339,17114710199),(1341,188021186420761),(1342,195720653922372),(1343,59380540866633),(1345,13208332681418425950249),(1346,208915598770273),(1347,990912328639266911),(1348,1603350193397932105),(1349,1612358492768493606),(1350,13577312605488510935113),(1351,7010609527555322347685),(1352,71939794188730202729169068),(1353,1720444884228071521),(1354,8855491124145750483038),(1355,563012082405703716),(1357,131957099847791),(1358,73753109108662251763941538),(1359,70730351788226115544768659),(1360,24092885042),(1361,1139544861244612796),(1362,8781690634857772146851),(1363,66527702040612),(1364,28253585428),(1366,17114579055),(1367,8080624266071344644251),(1368,1720444884228071518),(1369,12987016787981905911881),(1370,22817767497),(1371,1013431975908999261),(1372,66526762172438),(1373,188022797033497),(1374,544988887333142548),(1375,8120746006),(1376,441404444488687641),(1377,188572821315639),(1378,1099006967375159443),(1379,65591974179868388673921171),(1380,12655038424156780027926),(1381,1612349146650828835),(1382,1062978718233108643),(1383,28790456388),(1384,3449191),(1385,1013413282063917209),(1386,72544035516921254400688255),(1387,4169446102447027535913),(1388,12987016787982040137801),(1389,13208688504274579939426),(1390,4464621025928227291209),(1391,17114767551),(1392,1013431975909335193),(1393,9372026982013318463688),(1394,69827109437534),(1395,3121505),(1396,4612122919274463854624),(1397,572023680713678942),(1398,209465488818270),(1399,4686036005156035477596),(1400,210564866080828),(1401,119860459299015),(1402,563016481458847800),(1403,1053937981860438183),(1404,589330793994077820207731531930),(1405,8121016370),(1406,8670983145520625238223),(1407,1711436585461702748),(1408,2877899259225504448536),(1409,495452590437023814),(1410,495452590437023817),(1411,188023401160726),(1412,767553957074780194301421215794),(1413,69826371108934),(1414,572019281996005449),(1415,196819964190793),(1416,812164836953318288425437069380),(1417,990912328639176863),(1418,208930027315229),(1419,136905372663977),(1420,1053963822665654466),(1421,7342376160618397548606),(1422,9187559540726466937017),(1423,1040455772025512107),(1424,207266465562718),(1425,549702808134476043133176184978),(1426,140203907670238),(1427,851282596168188059),(1428,4685968447312394436646),(1429,1603350194404778057),(1430,140203505017054),(1431,8117553791813754970268),(1432,1891580569482674205),(1433,128651384184935),(1434,3449189),(1435,139104932921560),(1436,1099002567986733239),(1437,4612194985665668808784),(1438,1008908579635978298),(1439,572019282264465481),(1440,68727060791369),(1441,855786745819873430),(1442,9003029042996780294322),(1443,1896067126343770137),(1444,50582904184902),(1445,53882378567730),(1446,1139543212782231701),(1447,495455339551465542),(1448,9372026984762365960366),(1449,15705358435),(1450,70730462473201304254800026),(1451,139104597278907),(1452,8892402629996522873008),(1453,59380205166642),(1454,17114685615),(1455,140203907309743),(1456,53882244374578),(1457,1067476271016558792),(1458,100617260621977),(1459,628949711139100025439022284926),(1460,188022797246543),(1461,139103322218668),(1462,210015244238879),(1463,210015244181535),(1465,9335151501666667946194),(1466,131957302050973),(1467,1040435979809480854),(1468,11585127268431583174682),(1469,8523251547150365376681),(1470,196819964190758),(1471,8892402627797768020144),(1472,1121515067961442473),(1473,1630397080936497259),(1474,68010268694084402667577494),(1475,123156108107928),(1476,8302030243598664433840),(1477,572023680512303195),(1478,1720444883825385566),(1479,69827109437537),(1480,1711436585126076507),(1481,9187383865151929393302),(1482,855787295844130979),(1483,1400997),(1484,1269909),(1485,136902687924377),(1486,4464621033075992297528),(1487,1076460377775333538),(1488,1013414382380908701),(1489,1004407182857732255),(1490,1085498367650930864),(1491,72846488539943021856555169),(1492,948299853193923863732617494587),(1493,188025011920966),(1494,1071985919434211494),(1495,1720444883153936415),(1496,1720444883153903647),(1497,140202833830078),(1498,1067481766225600674),(1499,9335110951675620638893),(1500,132507057873052),(1501,8892344075504718553248),(1502,1004406083547447455),(1503,7010609527555859161247),(1504,8154316667875466035357),(1505,8154447284909244899501),(1506,596755109167353903601174429884),(1507,71939757236704607144108230),(1508,1062978720179642575),(1509,139104932954299),(1510,1085497268139319472),(1511,1085495068512084144),(1512,846777896827855001),(1513,8302034753246813462683),(1514,1139544862318485692),(1515,9150598492536652300488),(1516,15033409629),(1517,1139544861244612795),(1518,9335151512109813530800),(1520,65289410679062857581273238),(1521,127006143865001),(1522,139104932954332),(1523,59380809146418),(1524,115459278781731209726378008),(1525,1071985367463542883),(1526,8892402627248079315142),(1527,71939757146614470708412578),(1528,72846488553453821007102113),(1529,8892402629447102578844),(1530,1071983718196175011),(1531,8818561578617231671459),(1532,9408848385625510125724),(1533,9297996782744386895935),(1534,229263610953910),(1535,8560293671679284551816),(1536,9150593986731625611357),(1537,8781713157803979694253),(1538,11437260581316170539046),(1539,139653010899039),(1540,100066833408057),(1541,206720401211513),(1542,1121530463808970936),(1543,8458710629300250970653815149707285),(1544,574474002033287802400930152614),(1545,22817767501),(1547,3763473600595984924690),(1548,8302025745497803276447),(1549,2804103275731411501080),(1550,4685914399166714798130),(1551,69520245219352135603650710),(1552,139104127639741),(1553,139104597401820),(1554,1630365194897940554),(1555,38386272807148185243189276),(1556,1008921229187940551),(1558,12618653910390977314841),(1559,8560329705973391835302),(1560,188022797180995),(1561,4685981960860928294960),(1562,1008927827197264061),(1563,8855491107651666583633),(1564,13208440772759499759657),(1565,572023680713711710),(1566,9335124487216131555484),(1567,9187564047074604662886),(1568,1085498367919390893),(1569,75264155603631956639121576),(1570,4686017981958144327735),(1571,186923487027273),(1573,14093884491596361588791),(1574,855786745484386458),(1575,31133492661720353645772818),(1576,1638469),(1577,8191345281054673428652),(1578,139104597401825),(1579,1657386792662081613),(1580,12101424440460393652249),(1581,1004407183126167711),(1583,131956831412335),(1584,1121530463137636505),(1585,139104597270685),(1586,195720318099492),(1587,122609372487854),(1588,188022796754963),(1589,37783101313559912447180873),(1590,72543851211628798138712224),(1591,8855491120847215517792),(1592,23958667314),(1593,8634085102639039438944),(1594,188025011970070),(1595,1917027),(1596,106398090135934631783112725),(1597,7139648369265717935296104966094872),(1599,77076621914775524683792534),(1600,1085497266528575663),(1601,1715924790651093017),(1602,9372081028500267327595),(1603,1711436585461309485),(1605,185272809914396),(1606,29017208394613598349262876),(1607,229255355883570),(1608,139100838273117),(1609,195720653922377),(1610,13020651699),(1611,1720444884227678255),(1612,28253708338),(1613,140202699612334),(1614,8707921659767035486354),(1615,986391685037899923),(1616,13624737991),(1617,15237361913145902481426),(1618,72543851211630997027774617),(1619,1715923141249425482),(1620,1080967826297438376),(1621,69826572312649),(1622,9408924974858400030896),(1623,8892389116999288766630),(1624,1720444883556851791),(1625,1765463285496799278),(1626,127008828309650),(1627,15504007314),(1629,140203907571919),(1630,7708157487002355706354641232314412),(1631,20871659570),(1632,8117553783566612283539),(1633,8892344074404938457248),(1634,12684927138),(1636,1121528813467713737),(1637,463924642386853910),(1638,100064081469499),(1639,3468267139824309649433),(1640,310772565826306066),(1641,136904768422067),(1642,17114579131),(1643,9187528014427953094850),(1644,1121500773102272678),(1645,140203505017022),(1646,9335137999664885547210),(1647,1121530463137636536),(1648,441391250080677913),(1649,230905831325756),(1650,229254751510547),(1651,26106159122),(1652,140203907621071),(1653,1004406083547381919),(1654,186925365960777),(1655,1013414382112473241),(1656,1135030264822210632),(1657,103912238424172),(1658,100617059377302),(1659,140202833830075),(1660,195721459228708),(1661,1720444884227989583),(1662,22817513501),(1663,9335137999664885350570),(1664,1080995314088116392),(1665,1139515171880190122),(1666,1148557005751206058),(1667,17114603679),(1668,1540287702308937753),(1669,9408884439712907468966),(1670,342307110677479452),(1671,68727597834337),(1672,188022797033503),(1673,68727597662268),(1674,12175256455500821782597),(1675,208915598770253),(1676,7748737179928536990979777939341403),(1677,66525151559702),(1678,1085494517682479270),(1679,229256563843149),(1680,115463853326510728799469599),(1682,5050909321196418182810300444950690),(1683,589329584920792334980951113890),(1684,4686036003506432319556),(1685,999920077649821786),(1686,544986136205041689),(1687,12618626915187397836894),(1688,1540284404982013977),(1689,218257688903698),(1690,9187577554024525136041),(1691,140200484659371),(1692,1135030263882686522),(1693,9408897926320587399322),(1694,71335294362929935181734050),(1695,186925366075412),(1696,208915598630972),(1697,139104060407995),(1698,886422498857074025895694229602),(1699,1148547112294277310),(1700,106663500800151),(1703,139104932921528),(1704,188022998654998),(1705,140203705983159),(1707,188025011920918),(1708,8560194582591139020881),(1709,1720444883825385534),(1710,63777995150135236364533906),(1711,490934144919355420),(1712,1477237307525636121),(1713,140203706294491),(1714,1117024664687444036),(1715,188022998655046),(1716,1720444884228071515),(1717,132507192090782),(1718,1062978720179380399),(1719,103366643867802),(1720,1121530463137833161),(1721,1121530463808921801),(1722,855784545857093782),(1723,2804202359321729925138),(1724,22951878678),(1725,1585336894333091920),(1726,1148547113099509926),(1727,1008927823371681944),(1728,851282594758877330),(1729,8120975410),(1730,210015244632155),(1731,14094393464882962882622),(1732,66526762287160),(1733,8855491107651465265246),(1735,17114652847),(1736,17114579103),(1737,9039976580387847266495),(1738,8781695141208057569449),(1739,1085494518957334697),(1740,1139544862318362811),(1741,981873240057274514),(1742,130306960498860),(1743,76775645059173299799933110),(1744,574471886081138652364221513880),(1745,117279824591127131208507436),(1747,123156577640507),(1748,1121530463204597929),(1749,1121530463808577705),(1750,1085498367919587497),(1751,70126184012814281074090120),(1752,1860056472676450383),(1753,57430913249739798144680103),(1754,3615841092413986062361),(1755,197368914337847),(1756,2924887),(1758,563009333962219593),(1759,495455339551465540),(1760,112162736890010),(1761,15235383493),(1762,1711436585461702753),(1763,8892380097152898498720),(1764,1004363196956164169),(1765,208915598770267),(1766,563012082405703748),(1767,139101912670395),(1768,113945944534680106588168236),(1769,13691756731),(1770,13208922725544896036991),(1772,1139544862318485724),(1773,66528037658660),(1774,1058467972988494019),(1775,188025011429401),(1776,1720444884227645487),(1777,7464758664006353824778966415245360),(1778,1099002568590778546),(1779,7708172375834577498917506638381147),(1780,1603340845871243309),(1781,1720563082667474975),(1782,1540300898462031945),(1784,8855274894738653503546),(1785,8120926285),(1786,1720571878760570927),(1787,23019143218),(1788,195720317820963),(1789,113263322398919),(1790,563012082405744713),(1791,17114710203),(1792,140203907702971),(1794,27985150020),(1795,8781713157805590405283),(1796,819753550150434983),(1797,1720444883556900943),(1798,140203236245679),(1799,11437553315291949621286),(1800,1878059875398279223),(1801,188022998556742),(1803,1139547610090717362),(1804,7379517353343062868022),(1805,70125113957525223174865049),(1806,71939757254709658328064167),(1807,8855509136350269907053),(1808,1013431976446263449),(1809,71032583247640519694049452),(1810,16712114300),(1811,8855513644349823500479),(1812,1121500773437800601),(1813,508963389252026441),(1814,140201558532270),(1815,140203504623791),(1816,140203504943311),(1817,569509848947590641309227212954),(1818,41376886793488085464959554867162308762),(1819,8523224525002509721750),(1820,508965588677738546),(1821,9298167941526634250437),(1822,873798943896707223),(1823,71334740861516989502914754),(1824,195720318345284),(1825,1603413424175906941),(1826,1148550408882839710),(1827,1080966173539803194),(1828,213313645158444),(1829,67103463608383188885553298),(1830,74054897792164145543757970),(1831,12483739699),(1832,17114710175),(1833,102816619372694),(1834,71939794188730202393526444),(1835,9187473956387943841961),(1836,1612358492768493641),(1837,626472924255425520687281299624),(1838,65289373785574160406356118),(1839,8302034751047790485689),(1840,114912388505794),(1841,60480388128841),(1842,1878069771338784859),(1843,131407411994782),(1844,14832697541),(1845,574474002033256276653447127206),(1846,8892371099299022782633),(1847,8634112156673470488634),(1848,1040432131183288470),(1849,9408668240539762811033),(1850,140201558532279),(1851,140203907334319),(1852,13020618931),(1853,860287595661549730),(1854,227055728287763),(1855,9335047917223756095664),(1856,8892371076208338976904),(1857,828762948562706592),(1858,828762948495548576),(1859,855786744947359891),(1860,71334925378498971968291012),(1861,4686036005156035502172),(1862,986394983572717723),(1863,72846562340430665466871964),(1864,8781708649257825312970),(1866,563012083009724484),(1867,1080990367828803655),(1868,108208159095515029616263292),(1869,186932010131524),(1870,1711499815500619868),(1871,128655343509562),(1872,1139544861982818491),(1875,1135039062526001245),(1876,13135216819544397938756),(1878,12544930007581606256708),(1879,1603335349655412804),(1880,13135216823935062261837),(1881,1099005316765728931),(1882,1144046261780742239),(1883,1035951068121186399),(1884,1144052858850607199),(1887,9408830389920309264538),(1888,1603410125640409156),(1889,230905965428798),(1890,128658296529007),(1891,8080529691030267969695),(1892,76776087785532471647879336),(1895,990912328102305951),(1896,1062978719843868847),(1897,628949711139100025437411065924),(1899,8707921672961711890605),(1900,66196289538246061134823594),(1903,138554573144173),(1904,1121524415823651010),(1906,68310876628332994337489059),(1908,9372081032906099441784),(1910,1711499815500619836),(1912,13208377722364716572713),(1914,14698569890),(1916,8855491124149710405800),(1917,7748766872050261587590893558546460),(1918,563012083009724489),(1919,76776087785534670671249534),(1921,9408830389920309264546),(1922,14093884488297558556734),(1923,120410684539026),(1924,67405695067783848804106410),(1926,9372026982006338330733),(1928,139654084771951),(1930,14094393464882962882654),(1933,1144037463138041982),(1937,999919527357079706),(1938,131406606221470),(1939,42207857228854686786719678552132247725),(1942,102816351060133),(1943,131406606360750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2195186 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39e6e983070681 0x3fe5dc86371805 0x65630282f10dad 0x12b21abc66b0879) (w 0x104222fc4a9155e 0x2eea1abc3d106ae 0x170e1738dd31432 0x17de2698bd30955)) (q (w 0x278a312c22305a5 0x134c36b86750bee 0x194608a8c5a8bef 0x38633a80e113c5) (w 0x17da33ac26505ad 0x220a2fbcaa30d1e 0x39f437b40d981b2 0x278a48dc713121f))) (q (q (w 0x253e36b8345024e 0xbac18381cd05a5 0x18ac1c08cbc839b 0xe046e8462b8a92) (w 0x206c4cf85490dc2 0x37d4315881912fe 0x267c68f893112fe 0x206c4108819130a)) (q (w 0x3ba435080d91dd2 0xec181438181b2 0x1e1c536826d01f6 0x27b42a4847908ee) (w 0x25fc5038df50dc6 0x206c41088191262 0x36477483810d42 0xc0e672890084db)))) (q (q (q (w 0x29b410981390ea1 0x11a46ae42138dc2 0xc0c109438188ce 0x133a315c5050712) (w 0x18aa00fc01f0fa2 0x25fc4ef89d90846 0x206c41088191262 0x18642a485ad031e)) (q (w 0x1a8406c826d11d2 0x5e2315c0d91dd2 0x18645904179861a 0x9b431586a111d2) (w 0x9b643c80d91dd2 0x220a315c5211199 0x115c3d7426d84da 0x1e1e2a48aa68ea3))) (q (q (w 0x1f460fe81f90351 0x5443fa8b830405 0x91c3508ddb1036 0x2ac41e18a869203) (w 0x20643fa897f184a 0x3adc54a49839036 0x247c123833c939b 0x27b60e48c9e93b7)) (q (w 0x84a09bc247026d 0x21dc43884f7120e 0x244c09b42138846 0x84c36f41378392) (w 0x18644ec89df026e 0x24c44bf899110fa 0x1a8440d88211032 0x63c26b891f09a6))))) (q (q (q (q (w 0x152413680d90b5a 0x84e1098ae4826f 0x108e13681371389 0x1a343498ea11021) (w 0x1d443d7844d05ea 0x108c011802507b2 0x9b406c85ab026e 0x21ea09bc8790096)) (q (w 0x64c6e7887d1202 0x277c10989d885eb 0x208440c893112fe 0xbd443e86a11036) (w 0x134c4e68193031e 0x9b42d684d7123e 0x84e06c813716a6 0x276400581b31289))) (q (q (w 0x1a5c233846912aa 0x260c3fa89310d26 0x1a840a8881b1042 0x21f443d85db154e) (w 0x84c43c819305eb 0x4de06c813716a6 0x3454104878d1965 0x277c78a8d5b19f6)) (q (w 0x25fc2f08c250cc6 0x1fd470288071262 0x206c41088190fc6 0x21f443b887b0d42) (w 0x134c30088790326 0x176424784b3123e 0x78420b8c8c8427 0x198c33089df06e2)))) (q (q (q (w 0x1f8c40389311c82 0x1a84553881b1042 0x108e1ce851f0a92 0x27640f08df90a79) (w 0x201c498866318ae 0x2a9c40d88210fc6 0x317c21188770d42 0x2424060854910fa)) (q (w 0x9b409b85d9031e 0x108e06c85ad0b56 0x108c0c9854905e9 0x36413681370426) (w 0x1e8c3b340d990f2 0x36443f41379a2a 0x81c33140d99106 0x24c4403861d16fa))) (q (q (w 0x55e3a58156840f 0x119c3e242138eca 0xc5428986f084db 0x174434a82d885eb) (w 0x173c0a58b448847 0x532226c5630ba2 0x2a0a6c56107c2 0x1ebe18e87518a52)) (q (w 0x13543e2c12b0a81 0xc8437648118a12 0x2c3a480c6410643 0x21a44714913955a) (w 0x15fc13a8a34928b 0x260e18d8e4484eb 0x11fa4e6ce4f14d9 0xc4c73b49df8de6)))))) (q (q (q (q (q (w 0x27f6289803113eb 0x3644efccbb13be 0x2284392888e94f3 0x1c9444a4a818d42) (w 0x32ec0184725914e 0x12c2543c3150626 0xa3c2554a958802 0x11262348448851f)) (q (w 0x21f254cc31f0016 0x103c22f4aab93e2 0x202c44a4aaf8046 0x1d4c3d4480b914e) (w 0x2b96123833a8ea7 0x2c8676f84b314b9 0x22425a2c3d91d21 0xec44f84b719382))) (q (q (w 0x7843314b8391ae 0xfe01f85ed154e 0x2f4e08381110131 0x34e44a28e1113d5) (w 0x2e0c76f86c11466 0x192471649eb933e 0x8ac350881b13d6 0x29e406c86ef0dd6)) (q (w 0x2e0e1ef87c893d7 0x36252ecedf14b9 0x8ac1914bdf8dd6 0xc4440543238dde) (w 0x1a8440c85490de2 0x5bc3a98d149807 0x81c6fc85bd04d6 0x3b7c4718ea91016)))) (q (q (q (w 0x23a424784130c92 0x1524498861116fa 0x13cc01f88fc8ea7 0xe2c1c4893508f2) (w 0x22541298acb02da 0x2df42bd87530646 0x281c601861118ae 0x1f8c3fa88071262)) (q (w 0x206c4108819104a 0x229c46885490d42 0x3644f588e911b6 0xfe53c85ad031e) (w 0x3afc06bc0d708bd 0x267c36084b3076e 0x10d476f86a11036 0x38b21dbc02d0c92))) (q (q (w 0x2f7c1db86ef0456 0x36453c85ab007e 0x1d4c191880a807f 0x20643f187f51d62) (w 0x1bac350881b1042 0x63c01f88db0a92 0xfe53c80d90b5a 0x20e20f8c3df03e1)) (q (w 0x28044a243b78aa2 0x3a747538cf10762 0x27c25443b19d32 0xac32a409f9432) (w 0xd8c00545ab805a 0x21e23a9c439086a 0xfdc757480b8a92 0x3d456f86ee904b))))) (q (q (q (q (w 0x12c241cc03f01b2 0xb400383db017a 0x27ae5a98a80817b 0x6e409bc137046d) (w 0x198c33083eb082a 0x21ec43e85bd0b7e 0x201c40d87f516a6 0x21f220ac6a11042)) (q (w 0x80c0a889eb1bb6 0x10d4726800503ae 0x1b4c3778e270456 0x123c43884150bb2) (w 0x91c0ec85ab0c22 0x12cc48f8d6505e2 0x1bba0ebca33031e 0x105625484351c4e))) (q (q (w 0xfc06c8bdf03ae 0x27ae53c85ad1072 0x117a500c4350959 0x16ac0eb8e27086a) (w 0x1a3c63186eb0dde 0x20e401f80d913d6 0x105201fca790b5a 0x389a0ebc6eb09a6)) (q (w 0x2a8c3778d811402 0x16ac0eb868f08d2 0x21420ebc4d30dd6 0x10d41f244159252) (w 0x27ae2618a369073 0x1a4c24e8b450f91 0x2a062a48a369403 0x364324864b08fd)))) (q (q (q (w 0x78409b4acb97be 0xdc44af8663076e 0x20043fb838b040e 0x38e4393892d0fc2) (w 0x224c1298a350e56 0x63c06c848f1466 0x184446c85490b5a 0x23842ed88a517be)) (q (w 0xfc53c88e71596 0x94c5508a82807f 0xbd62d582f4826f 0x22342ef836f0e11) (w 0x34c00f43b7915e 0x34e3248446803f 0x227c46a83b711b5 0x111c37743b796a6))) (q (q (w 0x22e2384ccbb0b5b 0x220a400c8b10c46 0xdbc414492d9d8a 0x24c43f1883f0dc2) (w 0x257e5a989ff0fda 0x22e437082af1075 0x168c496895f1162 0xfc19282f716a6)) (q (w 0xabe43c87091102 0xe1c4328137111d 0x4de4008e6f0c46 0x30e23f7c7ef13fd) (w 0x22c444c88871b6e 0x4dc3f7895f90be 0xc23f7cb5310da 0xeda53cc30d061e))))))) (q (q (q (q (q (q (w 0xede17b8a790fde 0x7e236801f08e1 0x169438482af076d 0x207a157c03f0b46) (w 0x27fc3f687e306de 0x21b409b895f17f6 0x29b209bcb530fde 0x58c3df828104a2)) (q (w 0x31c21dbcccb08f6 0x1841418ec104a2 0xe1c5a9836f076e 0x4dc44088730536) (w 0x16942d182af10f2 0x3b0209bc709007e 0x261400f42af86de 0x3ab44c48828803f))) (q (q (w 0x1fbe2788920876f 0xedc69488cb128a 0x34e43f743b786de 0x168c00e8899113a) (w 0xfc09b8a110b4a 0x1bc26a805c903f 0x121404c809b0a7e 0x168c2d28017025a)) (q (w 0x1b740b248298536 0x59c53384cd0d7e 0x2a242b5846d161e 0x1f8c4c28963140e) (w 0x15246b0879b0f32 0xfa4422885906de 0x20a40b2c5a5070e 0x1040888dc682cf)))) (q (q (q (w 0x4b424280990a86 0x168c2d28017054e 0x21cc0b381651053 0x21c401f85a30b6a) (w 0x21b61298ce082cf 0x207a3e3c4850f8d 0x220c440813702ce 0x9da09bc1371422)) (q (w 0x213c1468067010e 0x21e2043c89f04a6 0x3ad44904137826e 0x1b6c2908ea71166) (w 0x1bbc06986ea82cf 0x207e2f48dbc81a7 0x15ac58781e90145 0x1e643f1896312c2))) (q (q (w 0x2d2427784f30f36 0xe1c2228e2b1622 0x152447488b706de 0x37c445440a391a2) (w 0x134404f845e83d3 0x27e011802507b2 0x224453d8b710f7d 0x13be4518e9710a6)) (q (w 0x3b4a3ccce631131 0x251a4afc8b906de 0x257c29088b306de 0x17b42f5801e928f) (w 0xdbc5878dbf0fda 0x26261b788b8803f 0x14844598dbd1199 0x1e402749ff96ce))))) (q (q (q (q (w 0xff61fe84609597 0x2b7e0c9861311c9 0x2c4613680bd0731 0x3b225a2c24f0685) (w 0x120435b4b49826e 0x4dc2d7803f1692 0x2df601f829b1693 0x4dc56acad51105)) (q (w 0xfc5a48b7d054e 0x23ac5a088b89693 0x183a5bec0a302ce 0x4dc5be4bdf881e) (w 0x2fee01f85a90966 0x1fb43f18e431101 0x1a6430885470afa 0xc40b1827f178e))) (q (q (w 0x2c4418787d1072e 0xe047428343068a 0x1f1c2998535002a 0x286426a82470d6e) (w 0xa7c2d4813717f6 0x3b922bec03f1692 0x119c0058175038e 0x71e349869708d2)) (q (w 0x22dc4788619003d 0x87c32c4b1191d2 0x51c2ea84350352 0x5060a58141089a) (w 0x22da0a5ce4f1501 0x17640a588e9003e 0x12740058611159a 0x123c23484671402)))) (q (q (q (w 0x52e50c851f0966 0x1f4476881410319 0x541a283430402 0x1a6435b84850a6a) (w 0x16a409b8a19048e 0x89c0c64141807e 0x541a283430fa2 0x158c35b84850a6a)) (q (w 0x16a4123814b0282 0x2fec50c8137007e 0x2d241528b490afa 0x27fc4db4141807e) (w 0x3b220a5cedf16ce 0x4dc01f814b0b52 0x113624089708297 0x2f42b2449d8b5e))) (q (q (w 0x9fc0ba80310d32 0xd141a187d1061e 0x541c085351d0a 0x286412387c712e2) (w 0x12742d4829f09aa 0x9fe0a58137007e 0x28da24ec1371df1 0x12742d48b1116a6)) (q (w 0x52c28f827f1c9e 0x123c25981411dbe 0x234a0a0c137007e 0x33c47538167103e) (w 0x5e20a5cb7d0146 0x2bf4230828f0056 0x1f1c1c0809f0956 0x4dc73c814b053e)))))) (q (q (q (q (q (w 0x59e6ee803f0b52 0x1e7c096843f0a81 0x22cc2a4836f09de 0x17a45ad88b882f3) (w 0x5e413fc5490a42 0x52c28f8b111c9e 0x2d220bcc137091e 0x52a147c03f0066)) (q (w 0xfc14785a9026e 0x5061bd8140893b 0xa3c2d48167013e 0x2d3a04fc49d007e) (w 0x14d629088b31d2e 0x59c04f81c71431 0x2c4204fc49d051e 0x4dc247809f128e))) (q (q (w 0x147c01f828f0b52 0x27e01f8033093a 0x52c0bc84d10281 0xfc14785a9026e) (w 0x27e01f8033013e 0x1fb41d841419466 0x34c3958a6d1062 0x29fc439414b8a92)) (q (w 0x117c0bcc4b302cf 0x11fc21a842f1022 0xc4c0a08e4f0296 0x21f42f486ef062a) (w 0x52e09b809f0dd6 0x28c28f8aad003d 0x123c0a588e9116e 0x2b6a09bc09f026e)))) (q (q (q (w 0x15242d48a6d0fda 0xfc72786eb0c22 0x27e0a0809f026e 0x21bc56d893304ed) (w 0x10209bce4f10b2 0x4b41538c6d005a 0x27c43c4141890a 0x52e63a88ca813f)) (q (w 0x2dca0e3cecf08bd 0x227213bc7c70702 0x3c6c00e88990fde 0x13c47378b02851f) (w 0x226444e8dd9070e 0x3c6c147801d0966 0x27c34d85af0a92 0x3845f2428f807e))) (q (q (w 0x16bc14785f709a6 0x21f2070c09f007e 0x38601f80e10b46 0x1a6c0708a4111ad) (w 0x2d2a070c03f013e 0x9da147ceb51d2e 0x169443e427789a6 0x3d2070c03f01c2)) (q (w 0x11344f943818d36 0xfc04f869b0b5e 0x2b8a1d8c0e10cba 0x113632e869b01ea) (w 0x16a4070803f013e 0xa7c13b803f0762 0xfc04f869b0762 0x235c2a4828e81c3))))) (q (q (q (q (w 0x16a42d28e4f089a 0x38404f803f13e6 0xc9408389c881c3 0x306422f4277868a) (w 0x318c4c8893d0812 0x2f94147caa309a6 0x1a6c07083b189a6 0x71a070c03f013e)) (q (w 0x11363778be516ea 0x1c23488390961 0x1adc04a8488893b 0x15f634d8a408acb) (w 0x4ba2fbc09f007e 0x196635b8345090e 0xeec52284670179 0x196435882a70026))) (q (q (w 0x113448f86cf03f6 0xc547138435085e 0xd6c5248c6301ea 0xfc37786eb0d36) (w 0x17dc2d780e1013e 0x1276562849c817b 0x21e22fbc5db10f5 0x2d84457416782ce)) (q (w 0x24c0d481631332 0x1b3c12381ff068a 0x10d422684b3123e 0x1adc5a98e270912) (w 0xd6c15280f51c9e 0x1bac308869b1466 0x3842d4809f0dde 0x24e01f80bd0b4a)))) (q (q (q (w 0x2f6269828f0da1 0xfc04f869b0126 0x24e5cc8094807f 0xd1204fc4070d0d) (w 0x1ad2070c0e901c6 0x103c04f40f5807e 0x27c07084e6813f 0x3d415289f281c3)) (q (w 0xaa435c40f58066 0xfc01986b48353 0x15ac30882ac851f 0x24ac1b78b0f0f3e) (w 0x9a156c5490e4e 0x118c1e0444d83fa 0x234a32cc68f1c76 0x18ae46888c90c56))) (q (q (w 0x3d23cfccbb08fd 0x121c05147098e12 0x5a442c40a391b6 0x1dc443c886f180a) (w 0x21c443e89f11062 0xa3c14582a517b2 0x1bbc17b8a330e12 0xa9409b428f81ea)) (q (w 0x1ad435980a30516 0xa3c46d8e250a92 0x1bbc37582f70c22 0xfc07a87091466) (w 0x212c55082ac8147 0xe1c43640f58a92 0x4de45c8857112e 0x3d2147ca871765)))))))) (q (q (q (q (q (q (q (w 0x11ea07ac84704a6 0x19c483827d0af2 0x20ec156888705f2 0x29b43bb87610fda) (w 0x9f62a4868b0e86 0x89c34285390685 0x6c409e818d0452 0x9f2113c24d035e)) (q (w 0x152409b80f51c9e 0x1aec2428481051e 0x21a07ac03f0146 0x22bc46e82f906de) (w 0x89c07a8863111a 0xa3c2428481002a 0x21e051803f0d76 0x57c1a281ff174d))) (q (q (w 0x6bc0d8813d198a 0xcc4ba40f5849a 0x21e01f808704fb 0x217403381691995) (w 0x9f444f8227110a 0x212444c8549070e 0x121400a8087113e 0x28c01f86bb0902)) (q (w 0x1fb41568872810f 0x393c43c854914da 0xfc043829b1992 0x10fc1dc40878146) (w 0x1144018422786fa 0x3644189828f9cbe 0xab624086bb1766 0x1aec15282a715aa)))) (q (q (q (w 0x28c043803f0902 0x20440bc81c68773 0xc4c23f8435085e 0x17a409b8bb30dd6) (w 0x152424284ef0a42 0x397c217847e826f 0x9fc5d986eb0626 0x1aec1538e4f09de)) (q (w 0x21c01f83b9026e 0xfc13e85490146 0x121415386ba826f 0x4de09b887882f3) (w 0x1bac15686110f31 0x4dc44f8e4703d2 0x22040518087007e 0x121415486ba810f))) (q (q (w 0x4de483888a8147 0x29120f4c57d010d 0xef424e81431e46 0x2abc00984890daa) (w 0x2924193842f086a 0x16ac1ad82a5054e 0x1bbc37581d71c4e 0xfc35981e90d6a)) (q (w 0x21c1c080870d36 0x9fe2ed89c28287 0xa944ed82770355 0x7ec0ff84d71322) (w 0xfc77c891f06b6 0x50e0a181e9010e 0xe6c15382a51b41 0x1034204845f005a))))) (q (q (q (q (w 0x7a45ba860b127a 0x2f9436a820108ce 0xfc5b986b30d6a 0x50e0a180870d36) (w 0x50a0f4c69b0761 0x1a6c01f81e912ea 0x100c305403f810e 0x7a64f3888c8287)) (q (w 0x7fe4298eb51859 0x2114437806718e9 0xdf46ac427790ee 0xe6e5a98a6c855b) (w 0xfe0438381007d 0x386a043c4f11719 0x8046ce43b18546 0x40e0818d9a8773))) (q (q (w 0x345222fc2c7164d 0xbc4cd447f87d6 0x13be21b8394893b 0x1e822bcc6930d39) (w 0x157c552468b87d6 0x1c263028c408d3b 0x1eba3bbc57515bd 0x8407f47998c96)) (q (w 0x5fe233817e81ff 0x21ba0adc02502b5 0x1b3c72d47a18536 0x1ebe2688bc48d9f) (w 0x20ba0a7c265029d 0x20a40bc47d1860e 0xfa61c583e88fdf 0x1e9a408c5031b61)))) (q (q (q (w 0x8443547a7972e 0x73612081cc903f 0x2bca1e7c0bb079d 0x88c2eb8ed10806) (w 0x4544e485950062 0x14242ad850d0dda 0x1dda111c6430dd6 0x1b3c5e547778cba)) (q (w 0x1e9e3d3815e8d9f 0x2ea2414cc871b45 0x11644f2482f8bba 0x1c004826890af) (w 0x168c24386b284d3 0x218e2d48da890bb 0x146c08981091725 0x121c00885a917fe))) (q (q (w 0xa9c24389ae90d7 0x12bc5628d8090db 0x5842018579110b 0xa944c882f10772) (w 0x1bb410f83430682 0xd6c1c0869b0626 0x1a145b1867e928f 0x146c08a8ba29333)) (q (w 0x266e152824d179e 0x3d615280f5162d 0x174122830d01bd 0x26c04c806f0062) (w 0x21b42d280170082 0x5e409682a7090a 0x2c5c0098dae80bb 0x168c06fc48108ba)))))) (q (q (q (q (q (w 0xa945c049af80ba 0x30942f083ca9387 0x1cb639680588797 0x266a4edc51113f9) (w 0x276e4ed801d0b4a 0x27961288cd91c9d 0x28d4261882b15fd 0x27dc15b49e79102)) (q (w 0x279c6318947025e 0x192c43d8d8b13ca 0xc43768611104e 0xcc2888513088e) (w 0x276c43e887709d2 0x393a15bc03f10e2 0x20ec4f98a6d10c6 0x186458686df10e6))) (q (q (w 0x276c43e82b71106 0xfc274803310e2 0x251e3f68a82856f 0x21fc40582b710f1) (w 0x276e1298c1c856f 0x21bc311816512e9 0x21144398ac1160a 0x15f402e89af1102)) (q (w 0x17640588790066 0x12044e189711df1 0x7c44088730702 0x17443e8c5f0a42) (w 0x13a4019851f091e 0x220c43c85070a16 0x10200fc03f0a12 0x1ac1ba405d890a)))) (q (q (q (w 0xdd64fc889482cb 0x14a24d7c5611bc9 0x1b8c36f82f70c22 0xa0c71a828893cf) (w 0x278c36949f984be 0x366426b84d91b9e 0x27fe24c8bde93fb 0x12645ef82cf0ba5)) (q (w 0x1f6c77a8f030962 0x14446a383df0c92 0x15841f085d6859f 0x1e6632581cf0f32) (w 0x6a2500c3e10291 0x2a620d4c4870b52 0x20dc01585131402 0x2ec69d4a418172))) (q (q (w 0x29023ccc79904ce 0xb3c3cc8031063e 0x144c18f86ee859f 0x2d7c65d80310f33) (w 0xe242254a4190fa 0x2a0612f82808897 0xe32541cc4d03a9 0x128416a43498692)) (q (w 0x248c7788842950f 0x183c5ef89409087 0x13c40c986e48c1f 0x95c12a8d328dcb) (w 0x25063da872b08da 0x122254cc7c11719 0x2a963598aa1854e 0x2202562c4f11e29))))) (q (q (q (q (w 0xb3c1c08acd9232 0xb3e34f82b70702 0x2b5627889cb0dc9 0xcf41a282f70232) (w 0x1a6c5ab84b305d6 0x1e8442181fe95bf 0x20f45058ad1168e 0xa9427886e515aa)) (q (w 0x282c0f441ff854e 0xbdc37281ff107a 0x2b7c15282a70d9e 0x1a6c5ab84b309e2) (w 0x7ec73f82cf1106 0xadc5ab835b123e 0x7fe43b869b0d3e 0x20ac4bf8ac51105))) (q (q (w 0x18ac44084c30d82 0x7fe16781ff1dbe 0x21ca315ce570d9d 0xba40978b05090e) (w 0x2d4c35b833d0686 0x27dc18586ed0c22 0xcc18586ed0c22 0xc2c37784e910f2)) (q (w 0x1bb42888655043e 0x7fc18586ef05ea 0x4be34f82b7059e 0x168c005806f0911) (w 0xa0c4ba8971135e 0x70c2fd86290536 0x1a7c15b825f060a 0x16944cd87e483ff)))) (q (q (q (w 0x1a347478d3d1ad6 0x942fd862903fe 0xa6c54081c30046 0x1a7c15b830504be) (w 0x26144cf87d883ff 0x21bc13b87bf1416 0x2484439886d1106 0x13c444142778986)) (q (w 0x15f413bc88104ee 0x21e443b812f03fe 0x22e42788a9883ff 0x168c66583871162) (w 0x4bc0ff8b5304fa 0xa0c0308a8102c6 0xadc12f83050536 0x216c57b42cf8d3e))) (q (q (w 0x25d43f582d9189a 0x2a0443685a30f76 0x97c182829b0506 0x23441db88ac85d3) (w 0x7fc174857d059e 0x7fe34f82b7025e 0x15f40ff827710ed 0xadc5208879025e)) (q (w 0x4be097865d0d3e 0x3b5a0ffc68f0d69 0x8043074277950e 0xba60fe8160859f) (w 0x22421dbc0e500bd 0x21f2314c88f0bb6 0x2c6425546558bee 0x324c465469f8962))))))) (q (q (q (q (q (q (w 0x2a2a372c8cd115a 0x177c4a247d99406 0x21ea3f2c6c50d86 0xecc46448438bbe) (w 0x189631282d68767 0x2d5a4d7ca130fc9 0x62a367c69b0d9e 0x2c0a481d50802)) (q (w 0x27de016802b0172 0x13c31280e50121 0x24613380bb0062 0x22124d7c9af0dbd) (w 0x221636a82f10286 0x280201fccd5007d 0x2a500c02b005a 0x280405c8449106e))) (q (q (w 0x284e58888da9407 0xdd644b83751119 0x290646e8e631171 0x1f2413687530731) (w 0xf846ee84d106f6 0x388a3a9c00b0ac2 0x14844294a879432 0x2cd47214521909e)) (q (w 0x27a42ec82db19c6 0x4bc28f8a130a4e 0x24bc6ee800b091e 0x21cc73188788a4f) (w 0x32743ed85d90c22 0xc24183803107be 0x24bc6ee800b0a4e 0x1d4a293c12f17b6)))) (q (q (q (w 0x28644f689e91786 0x184450a8a40909f 0xbdc7938b830bb2 0x1a4c2b1875290a7) (w 0xc24183803110a6 0x28646e989ed109e 0x147c50984b309a2 0x4bc5ed8527091e)) (q (w 0x64c76f85348a4f 0x284c293895f10f2 0x4bc247851f17b6 0x4b4242853e8a4f) (w 0x299c6dc8b2a8a6b 0x1d4e46e88b911d6 0xd0c540821b0061 0x25c4182829b0a5e))) (q (q (w 0xa9c096805c909f 0x16bc0d3834280bb 0xa9c09684850082 0x1f8c72141a782f2) (w 0x69c2908abb0f7e 0xdd41838a130ea6 0x147c2478b570062 0x141c285884f09d2)) (q (w 0x39a0d3c12f0a4e 0x134450c8031047a 0x141c28581a70a5a 0x21c20d3c12f0a4e) (w 0x4bc0d3801f803e 0x704629800a834f 0x12aa11ec92f0396 0x314a1bac23d14aa))))) (q (q (q (q (w 0x280c32d45219432 0x207c5dc4527805a 0x1d4e1cb88f88a5b 0x9b6294826d0015) (w 0x9b240fcb35055d 0x2ee41bd80b31d0e 0x2ec13648538bf6 0x46c429893b0846)) (q (w 0x28c00a411b839e 0x19f2051c5a501ea 0x280c01884550a5a 0xf443a940f594e6) (w 0x2864306826d98a6 0x1154342867d0496 0x3d403b8b850062 0x5e44ba8a730892))) (q (q (w 0x38ca07ac12f09ba 0x1f1c4d482810f76 0x172211c25f0536 0x9a306c7ef0a16) (w 0x15041cb812b06ae 0x31040258a1918a6 0x1344136435788aa 0x12cc0b3426d804a)) (q (w 0x374c19e86b10a76 0xd5c2ec867704da 0x1dc5c2803108aa 0x108c3068a730892) (w 0x1374051801701ea 0x1ad207ac1a7025e 0x92c50c85410672 0x170c19a86b482cf)))) (q (q (q (w 0x108e40f887284db 0x1a5c25487af0d65 0x1fdc2df81b305a2 0x1764136887b0846) (w 0x22043088167179a 0x18d45a9843508aa 0x3d453985270062 0x9b60d3812f09ba)) (q (w 0x16fa0adca8f02b5 0x2d4c21187f70bbe 0x21ec0ad81b30847 0x374c1a0812b004e) (w 0x19ac338804b1d12 0x115421a863504da 0x220453985270062 0x137407a86110146))) (q (q (w 0x1aca07ac1a7025e 0x2e9434280e70a72 0x8f40ad426d848a 0x4ac2988537004e) (w 0x1a0c22d8dd301ce 0x398c46a415b848a 0x21e43ec82ae8a4f 0x21e2293c8730a4e)) (q (w 0x6cc11645398c46 0x14e4293842302c6 0x56c2ec888310f6 0xe64122826d0236) (w 0x28c01784dd1102 0x46e0d380f5025e 0x21e4157890b0fc1 0x18dc0adcb5310e6)))))) (q (q (q (q (q (w 0x3d4440811b0c22 0x3d60d3812f09ba 0x92c1988a190a81 0x46e22a85070d0a) (w 0x46a0adc92d02b5 0x56c31a852d06ae 0x22040188a7308aa 0x137407a8309060e)) (q (w 0x4bc00f81a7025e 0x56e13389ee81eb 0x18920d3c50b1405 0x68c312422d876e) (w 0x9b608385428347 0x12044e186cf1599 0xb42157c12f01ea 0x114419742198432))) (q (q (w 0xc2418380310a0e 0x4bc07a8481055e 0x37c2838cc8855f 0x3d4157886d0b46) (w 0x7e097801f025e 0x37e01284d11c45 0x7a07ac801115d 0x142401f401f8066)) (q (w 0x164200fc01f025e 0x163201fc58f0872 0x2a097c4350862 0x1632157c39512a6) (w 0x6ba197c591104e 0x2d2a1abc6b9075e 0x72413b43998a96 0x373c48f84d91212)))) (q (q (q (w 0x514763427789ae 0x3b621dbc595074e 0x108e2c78181028a 0x3492293cc6f11a5) (w 0x24bc65b452d8cae 0x191c0184539803e 0x14a2306c3a70b87 0x104422645298b86)) (q (w 0x15e405984a705a2 0xedc32b8375047a 0x325400583770d32 0x5ec2c8444d803e) (w 0x8a432b45c38b3e 0xc2311c5910b1a 0x1d4231bca031ada 0x1ac649786451bba))) (q (q (w 0x21f44398f1104fd 0x138c254427f90ee 0x138e017802d08ce 0x27fa3a8cc651161) (w 0x23c23a9cbc904ee 0x234c47588e51d2a 0x1f6634d8b568f5f 0x388c17389e90015)) (q (w 0x294a3fbc92f1bba 0x170c1688f2d0c0e 0x1f64629835d05ce 0x1c1c4714801847a) (w 0x3bb4440481f9196 0x207a3fcc7f91066 0x2392429cedf184a 0x21f43fc8853184a))))) (q (q (q (q (w 0x1e9c4a9861106fa 0x1bd401282db02c2 0x325400583e505a2 0x1fdc018823d1002) (w 0x12a425583c30172 0x8f63ec892f003e 0x7c50185291e0d 0x1e9e11e87d9125e)) (q (w 0x24bc23283950899 0x181c11e84670d1e 0x6ba226c7d90f4e 0xea40b08465854a) (w 0xb442538dd305ce 0x87c2bc822506ea 0x188c211858b0cae 0x2c303844d0b3a))) (q (q (w 0x8f434b84670f4e 0x8f63ec892f003e 0x167c6e98db30b29 0x4bc1e884310d3a) (w 0x16321bac02f086a 0x374c208842f0856 0x22c2226c03f172a 0x15e645688b31526)) (q (w 0x20ac366897f06de 0x3b7c16d87e50b17 0x10ac2ca47a7936e 0x7140138411085e) (w 0xddc3d38b9505a2 0x1f643038c951dfe 0x238c4a28e8a8fef 0x1b343f247f99196)))) (q (q (q (w 0xd9416d8edf1102 0x167401f844d172a 0xdd425680b30fee 0x1ac4271800b0c0e) (w 0x24bc3ec8539047a 0x2694367423d803e 0x27fc31b43758d36 0x138e11e801f06ea)) (q (w 0x207c4db858b14c9 0x188c1be838f1dfe 0x162c36045399dbe 0x16742c5ceff136e) (w 0x3b7c259800b0a72 0x7c1ba8449047a 0xcc759453989c6 0x89416c849f0d63))) (q (q (w 0x99400f84230cae 0xb4411286568d9b 0x3bfc1ca87a7076e 0x2413286cd0b3a) (w 0xdd422484e30a72 0x7a271c23d003e 0xe4c4814539996e 0x3bd40058e3b0d9b)) (q (w 0x3bfa3f2c539003e 0xe4462147f78f4e 0x374c20387f71003 0x29141ba8b9502ee) (w 0x38a46bf48538012 0x167412787f70682 0x1f94429803f0b3e 0x138c016802f0ea6))))))))) (q (q (q (q (q (q (q (q (w 0x112429c823d0932 0x27f211ec01f06ea 0x3bd44ca44e38d36 0x18dc5dc800b0166) (w 0xd7400545398892 0x12a425580b9065e 0x91431e89988c6f 0x27dc1978031071e)) (q (w 0x2c23386370932 0x112400f85970a72 0xcd4591453989c6 0xb4c4ba86b5054e) (w 0x293401880b90fd6 0x7c2cb853904ca 0x12a229cc4e30892 0x1a14207833303fe))) (q (q (w 0x2c5ca8dd30cfa 0x4bc2c683930856 0x32dc29c863b007e 0x138c224801f0b2e) (w 0x99c70b41ff847a 0x8ac32b423d88d2 0x27244ac858e8a73 0xaec0ff4753865e)) (q (w 0x214e54a8a9e8fd7 0x8f470b82cd0015 0x2ec3f2423d9dea 0x1fac77a823d0962) (w 0x10c4692423d83fe 0x8f421a812f059b 0xbc0ff801f060a 0x71416b423d8fd6)))) (q (q (q (w 0x135c48f8dcf0fcb 0x10c434e48f984ca 0x127c47c4431886a 0x8f41328e170fb2) (w 0x242e32287da9207 0x1b8437184f10a4d 0x26dc360882b12fe 0x242a49dcedf1dfe)) (q (w 0x3a6c440490b87be 0x1ebc370883d0f6a 0x25142a5827e8f5f 0xd943d7427f9276) (w 0x28c4308842f1886 0xfc0bb827f0722 0x7c485802f005a 0x1ebc2ce827e8f5f))) (q (q (w 0x7c11e89031216 0x1ebe3f581ff05ee 0x373c64f8bb51795 0x24bc200855b005e) (w 0x157400580bb0962 0x1ebc349801f0abe 0x3a464f49038fd6 0x1264074c4e703aa)) (q (w 0x24bc25884011206 0x157c2ad800b0176 0xbc3d786930aba 0x1d4a273c01f0fd6) (w 0x7c2cb87af8612 0x12223f5c4e703fe 0xca435d82d70126 0x1ec3428331065a))))) (q (q (q (q (w 0x60c0a28e61002e 0xfc518858d02ee 0x29343f5802d0c76 0x8f4002800904ca) (w 0x7c273859703fe 0x2ec429892e80f7 0xbc1e880e88127 0x24bc04984b10932)) (q (w 0x157c2ad8cb70176 0x139c271807b0d26 0x1a6c5ed407b803e 0xc432387c881d3) (w 0x11240ffc00b07c2 0xc240d3423d8ea6 0x7c77a80df047a 0x150a11ec07b01d2))) (q (q (w 0xf3c083805f090a 0xac50081a70016 0x69e543802101d2 0x27b401883b91ad9) (w 0x11840d381ff125e 0x1ec07480df150e 0x3bd400f823d0b3a 0x69e501852881bf)) (q (w 0x1ec07480df0f5e 0xc240d341ff803e 0x7c03d80df01d2 0x7fc2ce83950c1a) (w 0x7c06f80050012 0x69e649887281bf 0x294c6e98e5702b9 0x52401587530c0e)))) (q (q (q (w 0x18dc1ae84d11432 0x3bd431180930016 0x37c03d80e9003e 0x70410e82d48293) (w 0x12ac1ae8a190a5a 0x57407486070962 0x3704049800b0b3e 0x294c17380310172)) (q (w 0x5740058521004a 0x524303859f0126 0x1ec07480df003e 0xebc00a41499dea) (w 0x58415281af0d76 0x87c16881fd02f2 0x99431187530846 0xc40c081cb0dea))) (q (q (w 0x7fe004869f0172 0x1f4210eccf90ea1 0x1ab40b0c16103fa 0xc437a81ff0b3e) (w 0x7c759869f0172 0x994004807b01be 0x14e416841ff8292 0x99409e813f0b2a)) (q (w 0x1acc2408394827f 0xeda173c623047b 0x1401583090cae 0x4fa198c2650012) (w 0xe5419886f505d2 0x1a3c4d282e70b3a 0x37c0a4800903fe 0x174206fc07b003e)))))) (q (q (q (q (q (w 0x8f209fc1c90bfa 0x4fc54385210d1e 0x5262cb86310e1e 0xb440ffc6910d65) (w 0x290c0e087530a66 0x7062cb802b047e 0xc41848a3b1709 0x13446e9824b0382)) (q (w 0x24c00586370a42 0x37c0a485971dea 0xb620e0c01f00f6 0x16440a282d7064e) (w 0x1ad43598481072a 0xc405c869f0d1e 0x7040048265149a 0x7c06f85970292))) (q (q (w 0x286425440df80f6 0x19140f88ef50293 0x1ae20e0c90b07be 0x68624083bf0342) (w 0x12041df89c30025 0x1634217837b02f2 0x2ec005839306c6 0x4bc25484b109a2)) (q (w 0xb3211ecef5003e 0x11242588305086a 0x12c366800b0176 0x3a477a823d0c0e) (w 0x1ec06f81c1005e 0x1144400423d803e 0x8f413286b0847f 0x113c01342cd803e)))) (q (q (q (w 0xb4c0e280b3094e 0x113a173c26505a2 0x2864226437b87a2 0xfc09e812f029e) (w 0x2cc1bd8026829f 0xcb410182d71432 0xddc303814f064e 0x1acc09e81450902)) (q (w 0x2400f803f0d6a 0x28620a7c68f04ca 0x374c17343279786 0x1f92173c32706f6) (w 0x134450c849f1ba6 0x54410e432784ca 0x4ac01381c50406 0x198c21f822f0a82))) (q (q (w 0x20fc59a88070cc2 0x3c446e986e1107a 0x3b7c440887d1106 0xbdc193837b0c0e) (w 0x1674770860705ce 0x8f400482cd029e 0x1ec06f81c101d2 0x1a3c0b3414f803e)) (q (w 0x19f40fd8a190952 0x18ec22a812f0d0a 0x7c06f814f0b2e 0x17c56540df80f6) (w 0x291411f80170282 0x1124497830509aa 0x7c016800b0176 0x1334390414181d2))))) (q (q (q (q (w 0x5040498cb6829f 0x1a54349868d134a 0x37c2ad855f0aba 0x11220a0c07b003e) (w 0x46e005863b0236 0x165c08d80930015 0x15742af855b0282 0x1ec07480df0d26)) (q (w 0x8942c7407b803e 0x86c2c740938442 0x2a0c16c40df843e 0xf8416781a281d3) (w 0x191c0e785d7094a 0xe545fa411b9ada 0x1d4c115859d0283 0x54601881cb05b2))) (q (q (w 0x59e21b843b0b19 0xb1c0d1c0330d31 0x7066e984d1095e 0xd04168852f03fd) (w 0x2c28d835d0382 0x24c0ad80df065e 0x1ec0b387530062 0xea415741c1803e)) (q (w 0x181c17482a5035e 0xb4424d84a51ba6 0x99437a818105b2 0x37c19781c10012) (w 0x1d4c018809302b6 0x70600f807b02ce 0x24c0e086971e11 0x7c0b380310ea6)))) (q (q (q (w 0xf540c5409380f6 0xc1c58f8363094a 0x21ec61988828383 0x117c1a0887d045e) (w 0x9c20885310346 0x7041ae84af0166 0x181c0258edf09d2 0x141c01883070126)) (q (w 0x68e50c801f00f6 0x2c1ca8b1f02b5 0xc41838a530346 0x181c2ce807b0a0e) (w 0x7c049859f02ba 0x68e366851a82bb 0x1e9c4a18d6f030d 0x2ec77f851b10b6))) (q (q (w 0x1ec0ae81a30016 0x181c025859d0b3e 0x1bd2025c01f0126 0x576132803102c2) (w 0x1e9c6d982f704fd 0x250c28381831dfe 0x3acc356815d005e 0x167c03d804b04ca)) (q (w 0x12e00f80930b3a 0x141c0a287f705ad 0x128c00581511286 0x12c34b846708d2) (w 0x1ec00f80930b3a 0x10dc69281668097 0x126c0188b5111f2 0xdd43ec8305060e))))))) (q (q (q (q (q (q (w 0x12e03d801f0096 0xe04283811b0061 0x59c28d4093803e 0xa6c164833c82bb) (w 0x175c3ef860f060a 0x10ec5e481f1030e 0x46c2cf89430866 0x57408d80310702)) (q (w 0x1ec02583810126 0x242c0184093803e 0x1ec00f811b0126 0x3bd2049c04b0702) (w 0x1a5c00f850702a2 0x146a08dc4a308ce 0x11a408d800b1216 0x7c025809308ce))) (q (q (w 0x3b7c2c5404b80f6 0xe3c1ae87790966 0xdd4016850b0c46 0x45405c80e9192a) (w 0x1ec025801f0056 0x46e0f781d48127 0x16743fb8ceb0682 0x424285802b0126)) (q (w 0x1ec025811506ea 0x335c2114093803e 0x195c00482650662 0x24a0a8c02b005a) (w 0x7c0a880e90d2e 0x12c08a80b90056 0x27c4440409380f6 0x220c36f883b133e)))) (q (q (q (w 0x184425984e910fa 0x1de424c8bdf0b9e 0x142c00f811506ea 0x24c1f0807b0096) (w 0x22e42f48c6a82a3 0x2c2c46988eb11e2 0xa6c3298b3882bb 0x68e57886de82c3)) (q (w 0x101c621837d1411 0x1de443584b3148a 0x14407283d900be 0x99c0278bbd0386) (w 0x44c27481510016 0x24c41b801f0a16 0x1ec02581150172 0xd8c734877880bf))) (q (q (w 0x281423740e587c2 0x23a445b88d102a3 0x23ac0a888b88383 0x12cc0e081a311a6) (w 0x173402882db0ef2 0x99c0ad804f177a 0x163430880e50016 0x7c1ba811309d2)) (q (w 0x45405c8093106e 0x1ec025850b00be 0x173c308815c82a3 0x1de4259849917be) (w 0x5441be839506ba 0x142c01684e900be 0x24c00f811506ea 0x2d1202fc07b0096))))) (q (q (q (q (w 0x54634c8c4d0d5a 0x161424c8bdf0b9d 0x2c1f080e50ef2 0x167c2ce815104ce) (w 0x424285802b00be 0x24c41b801f06ea 0x1ec02581150172 0x45404988371dea)) (q (w 0x12e03d804b0172 0x290c5d2853101cd 0x59c52f863d048a 0x12c2cb81670a36) (w 0x1ad202fc01f00f6 0x3a434889651542 0x163c2c88631071e 0x24e2cb8009030e))) (q (q (w 0xac005826701d1 0x220c4d7888081cb 0x108c5de861105b6 0x138c27480e504ca) (w 0x266c0b0809302ce 0x142c05c81150b2e 0x12c02f802b00f6 0x20dc6934093803e)) (q (w 0xac0b080930c62 0x165c4cd81150172 0x17c285801f0096 0x253440f409380f6) (w 0x11641be86870bb2 0x122444188810b22 0x374c0d981450c22 0x108c153833305b6)))) (q (q (q (w 0x1ad45de82d9106e 0x1a3c34b8ef512ca 0x142c05c81150126 0x165c271816700be) (w 0x12e03d801f0096 0x1acc03c80910015 0x157434981790d6a 0x141c427801f0abe)) (q (w 0x17e025868d00f6 0x2ec018822d009d 0x5c02e8079196e 0x213c4d2805f0b3a) (w 0x1a4c346807b0a0e 0x13e00f804b0d2a 0x164c02fc9a5030d 0x146c42d84370876))) (q (q (w 0x12c2af868d00f6 0x327a03cc04f003e 0x24ec1ad82eb176a 0x330407484b305ee) (w 0x1ec42d800b0176 0x156c2af855d0d2a 0x1e42ce804f0096 0x2ec0744079803e)) (q (w 0xc1414d81850016 0x157c2ae869500f2 0x1e600f804b0ab6 0x216c24481871a39) (w 0x1ad435982a70a36 0x1a3403d804f1346 0x1e42cb804b0abe 0x1e42cb8975003e)))))) (q (q (q (q (q (w 0x13e025868d003e 0x13c05c811501c9 0x12c2ae855f0ab6 0x23d2025c01f00f6) (w 0x7c1858cd51c1a 0x13e02587990096 0x1e644c8be71141 0x16444ac8cd316f5)) (q (w 0x167c0be829f00aa 0x4bc1ae832e80f7 0x18545a088b08123 0xe4422881a08127) (w 0xa7c73540bb807e 0xe5419740e582fa 0x5463238d9481d3 0x56e188829b183d))) (q (q (w 0xa220aec511139d 0x2b6443941618f76 0x7062c182848343 0x3aca0e1c2611d65) (w 0xd7440741c584ca 0x7c618988fa8397 0x1bc20ffc0b70d3d 0x5aa101c3130c96)) (q (w 0x184c48a866303c2 0xfdc1f8852282d7 0x8b61518be0843b 0x236a11ec2911089) (w 0x299c456423f93ba 0x126c1ff427f9192 0x2d0c4494291923e 0x24540308163126a)))) (q (q (q (w 0xe2c3df87ed08f2 0x184c2a88b030712 0xb2639286a0858f 0xb36077807f1601) (w 0xbac1488d37127d 0x33d44e642918626 0xee41a042cf80c2 0x28f46318bf9110a)) (q (w 0x209c10f8691050e 0x14441908c7f02fe 0x5fe14883130a26 0xa445a982cf1df1) (w 0x206c6c7806102fe 0x1a8440c8a0708f2 0x2dc4451417f89d2 0x22046e28876859f))) (q (q (w 0xb9e350881b133e 0x1fc1c580ef0195 0x11bc23c84770a4a 0x208c4c28a070fba) (w 0x2514350881b1032 0x1fe17388cb11aa 0x25b423c82cd0a49 0x281c3ee8b3108de)) (q (w 0x208c4dc89851262 0x1a8440d88211032 0x3a9c47488d70aa2 0x5fc03f88cd11be) (w 0x39dc6c7820509d2 0x267c163407f8626 0x23b446788e71b8a 0xadc14889df11c2))))) (q (q (q (q (w 0x13a46c7807f11b2 0x363c00f407f8626 0x11e203fcb5d00fe 0x281c2aa847702ca) (w 0x32e40d881914da 0x148c29284170599 0x2cc4237847708f2 0x26e44c28a070fba)) (q (w 0x130c40d88191046 0x1fe03f8c9a82cb 0x5fe233835d1c95 0x6440f08213046d) (w 0x376c2ed81310cc6 0x4c63508821100e 0x1fc0c8c3130ddd 0xa462798d108427))) (q (q (w 0xb1e47185510591 0xfa164c36f1451 0x222a166c55f02ee 0x35e2173c89d1382) (w 0xc8638f86f700d2 0x1fc193c97d0ddd 0x23242a882e6865f 0x176c0b58dda85cf)) (q (w 0xa440b688fd0e96 0x281c498896d122a 0x208440385511032 0xe2c709416b8d42) (w 0x185c27987228663 0x1ea41c683cb08ee 0x1bec00186ff0f26 0x324c12d825906d6)))) (q (q (q (w 0x1f8c46a839b14fa 0xe464889f0fea 0x5ac31482070261 0x1974309891505ce) (w 0x1a8441089311036 0x206c247800310f6 0xc42098819140e 0xbd466a82b70d42)) (q (w 0xcbc03f8a330cba 0xb3c51240038426 0xadc001879f16a6 0x1fc1978a3319aa) (w 0x6d46c140038426 0xc84034827a8263 0x5ae38b87130dfe 0x4c645382530261))) (q (q (w 0x2282109c2c711b5 0x63213dc88f04a6 0x16b209ec3b1027a 0x1fc0018e3100fe) (w 0x1fe0a281868007 0x20a20c6c25315f5 0x28da15bcc871c92 0x642163c2530a96)) (q (w 0x2252167c0030a12 0x33dc00141318262 0x1a3c49e8b5485cf 0x134c589810d1d9e) (w 0xbd600185090dde 0xbd4167815d0061 0x1a3c1628aa28643 0x358c21a84a91d7e)))))))) (q (q (q (q (q (q (w 0xc28486ef09a6 0x75c6748030858b 0xc284832105ce 0x4c217ac2f5059e) (w 0x1bbc0188323063e 0xc284815d0dd6 0xb9c51982128263 0xbd409880030a12)) (q (w 0x1af452e4131859e 0xbd62f78d168427 0xc2190c31b0ddd 0xc16783239a0e) (w 0xcbe1918002859f 0x142475f80d70a81 0x10bc21a802d0006 0x1bac65d8b2101af))) (q (q (w 0x142416781310d7a 0x1baa098c2e70006 0x94c64c40d781ae 0x142416281d686bb) (w 0x35a0ebc15d0006 0x22941298a370966 0x1544001850905ce 0x75c47685dd11b2)) (q (w 0xb3c0ae88e10cba 0x28cc09888930262 0x239a06bc0030a12 0xb3c09880d71976) (w 0x17f43e9867e81af 0x142410183228263 0x142471880d70006 0xcba06bc0d70006)))) (q (q (q (w 0x142400f815d03e2 0x164a001c0d70006 0x185461240d782c6 0x10bc21d854282bb) (w 0x148c1b282ac83af 0x281c3ee846d1ace 0x206c40c8823130a 0xeb425a88c48407)) (q (w 0x12d42758202855b 0x5ec12081ae8407 0xab6156846e858b 0x138206cc00301b1) (w 0xc28d42cf881e 0x4f40d742e78a2e 0x57a09ec2a30022 0xa8c74083b102ee))) (q (q (w 0xd120d7c011049a 0xc409081af03fa 0xa8c162824d0762 0x41c641af8022) (w 0x1e5c23c84770e6e 0x44c17340018e0a 0xcbe09783e483fb 0x3921bacc471165)) (q (w 0x1a4434683778b3e 0xe2e2cf86b486f7 0x2daa1d4c55914d9 0xbb636986d105da) (w 0xeb446284b511a1 0x1b543008b6a875b 0x22639d8088875f 0x10521d8c0df1485))))) (q (q (q (q (w 0x5dc61743b78a96 0x1a4c23384690016 0x12bc21981fc877f 0x68a1e5ce370956) (w 0xe42b343cf85b6 0xfe4381873300b2 0x1b0423681eb01a2 0xe64cf89851a82)) (q (w 0xf46353893719f1 0x1ada1efc4811385 0x2e7c2c843e58d36 0xfde60786de87e3) (w 0x313a1ffc4c311e1 0x24d42c0857f0c3a 0x72461e441180d2 0xc4414344158042))) (q (q (w 0xebe48e83ae882f 0x108e12685a716fd 0xe1c58384fd0821 0x1b62208c4f914ce) (w 0xebc176442f9212 0x87610e846c85db 0x34621d7c5e91721 0x1f52224c97f0ed6)) (q (w 0xc2c367444d89f6 0x111425b8b3a889f 0x118615189aa88bf 0x85e36f82170dc5) (w 0x32224dc5b90921 0x95412b86ff0792 0x127e0f7824e8193 0x32ba251c55b17e5)))) (q (q (q (w 0xe445f644a58ab6 0x250c70e8950894f 0x18ec5968e010866 0x264419f44b18ab6) (w 0x14fc22e848c89c7 0x166c25244e78a82 0x120c11644f982fa 0xc241a0422d825a)) (q (w 0x116c33e44fd9ba6 0x12ec23645098bf6 0x144e4b488128a23 0xcfc0ce8d9f0b1d) (w 0xc943a94517868a 0xfc32b4521820e 0xcf4120819d0b1e 0xb420cec5170a42))) (q (q (w 0x2fdc2c745178612 0x29b20c0c55f0302 0x329c5c845218aa6 0x74433a4529896e) (w 0x15c02987388a5b 0x14be69f846d19da 0x14c66e589e11a7d 0x282c3da82ad04fd)) (q (w 0xab62768aee84ff 0x21ca299cdd30c55 0x1556505854394ce 0x20f449086e31171) (w 0x21e45cd8c070aaa 0xbac72b82f70616 0x1a6c4d28bcb081e 0x211402784b309be)))))) (q (q (q (q (q (w 0x282c55d886e8aab 0x20f437188828ab3 0xbdc18583050ab2 0x2f2c20782eb1cae) (w 0x301c2aa804f09be 0x103c1758e570616 0x137e02784df1796 0x21e22aac46b1d65)) (q (w 0xa9c1f245438a86 0x11ec27587fc87cb 0x100c1f1455988ee 0x17521f1c5d10bae) (w 0x30122c0c5d1086a 0x19822c2c253197e 0x1b022c5c61b0c5a 0x2b9c55945ad994e))) (q (q (w 0xc22e6cb910b73 0x27422e8c4370226 0xc22eac3951cc2 0x10ec17345dd8a1e) (w 0x1bbc37685ab0bdf 0x143628685dc8b57 0x1b4a2eec4ed1561 0xb9a2fecbe5186a)) (q (w 0x51c2aa4601822a 0xa345648aba8aab 0xc441460d80ce 0x1b4a307c89b09e2) (w 0x1632167c6d5059e 0x143451943f187e2 0x186e1228e828c2f 0x5ce36b832902e5)))) (q (q (q (w 0x397230ec2f10cc9 0x2daa314c12d1986 0x864127461d8c3a 0x7bc168421984be) (w 0x86612f833b0432 0x27ea127c5ef0dd9 0x185a315c6a1138e 0x1404345462d9202)) (q (w 0x6f43af87a30052 0x86c33f441f883e 0xccc04f421b8452 0x1b4c4c8869b0d6a) (w 0x3c12280c69b0da2 0x7a4491888305f2 0x1d84436886f053a 0x393c3958743107a))) (q (q (w 0x8a4704463796a6 0x9a42ea8c2f0b1a 0x11ac1f842698d2a 0x2b1c005446b8d32) (w 0x175423586930abe 0x1a641af83f088d7 0xd7e23580090aba 0x45c17b896b1105)) (q (w 0x18e43ba8c070a2a 0xdf41c989990c22 0x71413383f10016 0xd7c34a869704d2) (w 0x1acc35a8c61011e 0x1dc41db886e811f 0x220c3738749107a 0x1dd460383091c9e))))) (q (q (q (w 0x71617b86110c72 0x2fb42c9855f1cf5 0x12240e286850756 0x291c1dc808f0682) (w 0x374302891f0bf2 0x1acc28089e301c6 0x23e34d86b50516 0x23a039c0730015)) (q (w 0x385a047c69b12ea 0x9446e18a4506b2 0x184421c8749077a 0xbdc01884530d0a) (w 0x18dc1a080e709fa 0x121c60388830026 0x247c52383b90c06 0x1acc30289e301c6))) (w 0x2a942fc8b530d36 0x1ad43028a4712ee 0x14042fc808f0d36 0x11f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6936836652629520279874186728685592),(1,2089179),(14,139653010489403),(15,16711991515),(20,222656339492894),(25,2040053),(28,15385147558010829340693),(31,1044962122311262374),(32,65288783480752204265234568),(33,8117553796212875280533),(37,139654688628923),(39,16711901371),(42,9187550532427431878822),(46,9187491958689677648008),(47,75264635322550217545670818),(57,873798943896756375),(60,8633977048683373871154),(61,9187519004478375534750),(63,819750801170038951),(65,208915598368813),(67,1720444883825385569),(68,12580931677442910879752),(71,628950013702627848719789588648),(72,8560329705973593170078),(73,70729539717111170277957724),(79,1085495068377850032),(81,1121528813467533481),(88,2007231),(93,5050924176174658152484787025682601),(94,9335151503316069605562),(97,1121530463204597913),(100,540425889951718565415396725178020435222574),(101,13909308954019358982190),(105,17114685662),(107,1071984270166769703),(108,136355080093915),(111,1044962122311016623),(112,76171219011323439695200432),(114,75264192600716638376313001),(115,918837140133372064),(116,70126220951337324852560030),(121,210015244001311),(122,9371999958214516793416),(127,1085496716369977517),(128,129660762420795607546544150),(129,119857573224594),(141,1053939631262097570),(142,7139687984254186013067531390222359),(143,8892249482318210072735),(145,9335137999664952705249),(151,1044962122311262411),(152,8892402629447505428653),(154,596759038581902315398909116508),(155,115460680734267066616119355),(158,574473698879455158262861996185),(159,8892402629447102455981),(160,71939609590683977129517219),(161,1080994218401947820),(164,8302034752697192235180),(165,12618626911883964006422),(166,1062978719441445059),(167,37782363308677427150290974),(168,8671014676765800259753),(171,1769938845497073698),(172,71335294173751263377039523),(173,77078208514909848531697814),(174,1630372891680661578),(176,7010587004609114628248),(178,1697925785505742894),(179,1044962122311393487),(181,465557787074307038397674949563611961606172),(184,14094897809208430526543),(185,76473450484240945675624639),(188,136904768757913),(191,67103463558839744693780626),(192,8560329679583434801315),(194,8523251547150365376687),(197,918838790138970266),(198,66527366176823),(200,17114579119),(201,1080992568865448047),(202,139104395952301),(203,22817611796),(204,752757008528485587979675664392),(205,1720444884228071486),(206,2832521350170258207633406925691644648774508709),(208,12987408609945915736156),(209,4686036005155095937084),(210,102265051635863),(211,195726492442731),(212,1121530461124108441),(214,9187518980837935972488),(215,72846340961476386118508697),(218,138554169589859),(221,4686036005155968368732),(224,70428452410732486004719766),(225,1099005316765769891),(227,67103500542403733286764700),(229,1071984270166810819),(230,9335061410429848117417),(235,1076484020496883872),(239,114859537981652103437107245),(242,1657386792661942317),(244,12618608874397388030046),(246,11437553315291949621270),(248,140203236507823),(250,1067457577842262189),(254,123160269275287),(255,579423041849166354041235824787),(257,13909889977200598065243),(259,1914091971288031279),(260,1720444884227596335),(262,855785096552456355),(265,1080992561818968156),(267,210015244501039),(268,594268649770232272849839915168),(269,1085497268139057319),(270,12988039105097453240397),(273,140203505017057),(275,8560262138234816569415),(278,1013420428419604630),(280,1121530463137759433),(282,8121049138),(284,139103322218685),(286,100065759666233),(287,13209003790334295916614),(289,113261375922331),(292,1711436585125650469),(295,1148541065248620702),(302,2435231456198285082642),(310,8302034751047790485663),(311,945894393560868001294238294071),(314,124834799207891880714362903),(315,76473229078274965308424379),(316,131957100691567),(317,1053944579600760883),(318,16712007863),(319,1042421683891437113186183790612),(327,557140121031308504007206879390),(328,188022998360095),(329,83571004350505),(330,1720475121737277499),(334,12618410716013783662650),(342,38388006954238242833793115),(343,75264155594624207359910034),(347,1747605571018563643),(349,13825990843),(350,855785096552529959),(351,12618716960788445118558),(352,777464126407284140666438107162),(354,8560329682881969725576),(355,4612172466017190502455),(356,8120770580),(358,1044962121035882659),(359,9335151502766045102236),(371,123160269275294),(372,12684951717),(374,1139544861915750587),(378,208915598811213),(385,1032473126219775381472700325918),(400,140202632241335),(401,140202833723566),(402,1144028117624897718),(403,17114652894),(407,70730720777161780380655810),(408,188023401357391),(420,846849518089057872596246782021),(423,12027736557651680100423),(424,445897599628140562),(425,15827747808692906000451),(426,1085498367919390895),(427,5050924176173551226220632444575910),(429,139104932954331),(430,231454378778679),(436,123159329726664),(442,12544866943991743783003),(443,9187519004478375608489),(445,1121531012893302953),(448,139104932946139),(449,188025011822665),(450,4685936919366223913033),(453,1121530463137497257),(460,58830180892722),(461,229263879749682),(465,6652907677583645515864133500911624),(466,831994842449487004186045874184),(467,71939609590682877617750162),(468,229255355449379),(470,138553499271261),(471,1711436585461620827),(472,8892375605650315149487),(473,886435798775290912924251447392),(474,1116992771199557683),(476,15906611389),(479,8560329702125839384745),(485,38386002182800477526924888859521392794),(487,6973441285741746045020),(488,563016481055899684),(495,136904298799273),(497,71939757254718455763452074),(498,139104932790425),(499,9335156015711991038079),(500,8523669583),(502,1558297154224234522),(504,70126220951332925597876386),(507,1032557449865676730022895304725),(510,1080978823360110792),(511,1144052852273717341),(514,1085470876840091808),(520,886468435455337409074866700343),(522,9335124487216131694765),(523,1148519072331514006),(524,1657386792527847503),(525,27717001295),(527,2576101250941131395784070798860322),(529,1085498367181136041),(530,22952140879),(531,1040435979809603753),(532,129206509461594),(535,9335151508813493272732),(536,1040445327000658083),(544,34155733437280435375947804),(545,1585336895406874701),(547,17114448063),(548,1022595298863129988764430729307),(549,196819964190787),(550,4685954936513780998214),(551,1148557009912029352),(559,37783101322573159217193033),(560,1085471975143637145),(561,76171182081805395611500753),(562,9187523480589272662152),(574,8120729629),(575,1486237360290619461),(586,856739739850376759401481732117),(588,138553499295917),(589,104576105268813084557541467),(590,932356736383549611),(591,1080961229026320552),(593,8892402629447438123164),(594,1085496718383702182),(595,8892402627248079364297),(600,1148550411903099087),(604,12765583799854018551837),(610,131949919068267),(611,208915598680141),(622,1139544862318403771),(623,1121519467350155433),(625,1139522868662960288),(627,74962293160182513549967512),(631,122608969900226),(636,1085496718316200105),(638,918837140133249183),(640,1139547611097563368),(644,8892402629447505420493),(646,140202833862830),(648,186925366075460),(649,572008833682432025),(650,139653010940122),(651,846779546229620895),(652,1144037465621381295),(656,229255087153202),(659,9372026982012914884704),(660,4612172460519766843466),(662,1058449279075770522),(663,841837009040532321356889735193),(664,68726725238804),(665,9335174019113975005371),(666,1121520017173348505),(668,9372026984762365821119),(670,2804103279580172009500),(673,188031925026910),(682,1099005317302509731),(683,229255355588658),(684,12618554831201859543110),(690,5050924173755662625936036380967048),(691,229256563753010),(696,572023680042541147),(700,115461271264317938299035720),(702,139104932995291),(704,1062978719843999914),(706,3615841094063320653862),(709,111234383782268798545707087),(725,9408920470160737566910),(726,4612172458870365184074),(728,13422764124),(732,14056927944257059905609),(737,9187519004479382216873),(742,37783101313559912312954953),(744,122608902586519),(750,14093884491596361900123),(752,23891632205),(759,131406673731742),(763,15704399981),(766,76473745668182069141520588),(768,123160269275327),(771,138554573168874),(772,76473598080719780161757392),(774,4685896365526483279897),(775,794719),(779,140202833535150),(781,1085468677548400800),(782,9335137992517120098464),(785,628946084140271246017618886854),(786,846779546229661850),(788,596755109130446886510515134614),(789,4464621025928227135520),(790,140203907621047),(791,102266125508775),(808,122608164405407),(809,1103504516601798815),(810,16108044397),(812,41875651651859089475385234469284290696),(846,1071983718196240547),(847,70730351788228314702299290),(853,8707782039930974535836),(855,8892393607402762928297),(870,69823804997469932564807875),(871,1139547607674609832),(882,13135162773049664143456),(889,140203907596463),(892,195720318304329),(893,216058464321554),(894,181974409265182),(895,218257487577106),(896,220456510832658),(897,220457182003228),(899,572025879401340998),(900,1139543212849496237),(901,1661881595122647120),(902,23019331640),(903,1085496718383702214),(904,3252489),(905,213310356422684),(906,2804125800877313556508),(907,217708402933788),(908,220457316237342),(909,222656205258780),(910,113262516879515),(911,213860246470686),(912,2878034374362090684444),(913,217708537167902),(915,28454961202),(916,7010609525906390458528),(917,28253634610),(918,1747412050193326098),(919,855784546461147305),(920,3252501),(923,23576045938027306682605586),(925,2793753),(926,14351828114618972332050),(927,3219739),(929,28723396658),(930,123153826127934),(931,1603350193733214249),(932,4685968444563615367218),(934,12618608884295005880374),(935,3252519),(937,8560329705973794463902),(939,1765480878152605755),(940,1477220814649892889),(941,3186987),(942,3219755),(944,3514711),(948,3514715),(949,3383643),(950,3383607),(952,3449143),(953,7140240110045289810226628444880928),(954,132507192058014),(955,1144042955796766823),(956,990912328639266975),(957,3416379),(962,2877975834164675854366),(963,66527702081572),(964,139100771770522),(965,3416411),(966,3219787),(967,3219805),(968,27505866598602031528951835),(970,3252551),(974,3481929),(976,16711622710),(978,855785096552529943),(985,8120926281),(986,3449173),(988,53882244333618),(989,10403119255),(990,27716730902),(992,25703464982),(994,1013431976714698909),(995,1121530462734835865),(998,27986280498),(999,900828239852978331),(1000,846779546632339631),(1004,139104932823227),(1005,1071985917487964323),(1006,3514721),(1007,72544330885527005354639528),(1009,3416421),(1011,104465953955995),(1015,9187564039927510778009),(1016,103372013050144052695203952),(1017,3383659),(1018,3416427),(1020,76170960720824276978860138),(1021,1121530463808970935),(1022,981884784526180375),(1023,15033426015),(1024,75264155603635255375331496),(1025,8781713157805590569050),(1026,139104060137651),(1027,3481969),(1028,8634112177563251892320),(1029,1884259),(1030,130299040858185),(1031,1071984270166769859),(1032,227057674887247),(1033,1720444882952609847),(1034,131957099831405),(1035,195720318378052),(1038,572023679236948024),(1039,76170960720824276844625990),(1042,195719647174733),(1043,131405465313438),(1046,563016481123041336),(1047,115759259423086409079865403),(1052,1076488967493869762),(1057,15704498285),(1062,115461271264297046370148446),(1067,9335137996364337193136),(1070,1121530463808725145),(1073,1121530461124223145),(1076,1053965466496483421),(1077,76775977033006585518301337),(1078,136905372541081),(1143,1144050659827318879),(1145,8523301092793580413097),(1147,66527030607922),(1150,215509513912350),(1151,2877989338365145890834),(1152,140203907276975),(1154,123158724870213),(1155,1720444884026351671),(1156,139104127639708),(1158,900829338626359447),(1159,15238762559019636187170),(1160,2804202360970796040210),(1161,1612428869230190665),(1163,216059135492124),(1164,139654084739197),(1165,1022568093936507034699261296668),(1166,1139541013624758459),(1167,139103053766828),(1168,56631157817417),(1170,1099007517198532786),(1171,93695551328666912121307177),(1172,11437260579666835947545),(1173,3481957),(1174,139653682085999),(1176,3481959),(1177,2941239),(1180,140203907596495),(1182,139104597156043),(1184,1896233702758514743),(1185,1040455773703495846),(1186,1135035763991068765),(1187,15348154993968733937705),(1188,1630363545428901930),(1189,131405465510046),(1191,76473450412164107768037529),(1192,1085496718316355754),(1193,1121523314097201315),(1194,1630365194897940522),(1195,2064629),(1197,26374594578),(1198,136905574064281),(1200,195719647010852),(1201,3383655),(1203,1148544913472077982),(1206,1612476690000003151),(1207,4464440851153048338457),(1208,136905573990583),(1209,139104060407987),(1210,136905574121655),(1211,139104932921527),(1212,1711436584387829820),(1213,3088753),(1215,3383679),(1216,572023680713711713),(1217,1148550408681480350),(1218,3416405),(1219,1058466322580046023),(1220,139651399532613),(1221,59380205166612),(1222,3514709),(1223,25703686200),(1224,16980213949),(1225,66526628053048),(1227,1720444883154198590),(1229,76775977109572728529871017),(1230,229256563753020),(1231,3416445),(1232,140203907670206),(1233,136905574195369),(1234,136905574113449),(1235,1724940787072729136),(1236,102816686727318),(1238,1720444884227965007),(1240,8634085152667758051421),(1241,8781695141208057634991),(1242,210015244378174),(1243,76171182126842490121085052),(1244,3449209),(1245,9335151512109880639664),(1246,572023680512278584),(1247,1004372544013058104),(1248,229254751543351),(1249,136903694819497),(1250,139104060408012),(1253,1724931989905834016),(1254,229260658131042),(1255,140203236507855),(1257,210015244525630),(1258,1148521271623344282),(1259,8781695141208057634985),(1260,1612358493171146790),(1261,572011035054530615),(1265,139104396091548),(1266,1121500773303500851),(1267,14094370921041806483550),(1268,1058450378654703779),(1269,563009333626675250),(1272,208915598811228),(1273,139653010636968),(1274,17114734767),(1276,616563659809352239834249511062),(1277,12987016787982039982112),(1283,3383639),(1285,3449175),(1286,1121523314298650777),(1287,93696436758871651297673241),(1288,140203907703006),(1291,1860056472475123774),(1292,123709890977964),(1293,8120926276),(1294,1720444883153936439),(1295,12987016787982039982109),(1296,69827109306430),(1297,69827109331006),(1299,3121273),(1301,1013413282600845465),(1302,1085471976418902185),(1303,227065191194718),(1304,71939646596776409353797790),(1305,17114579127),(1306,27716763698),(1307,563009333626634290),(1308,1085495067438309552),(1311,139104597278877),(1315,1067481769648562348),(1316,17114579143),(1317,855784546461098150),(1319,70126220762173494508462216),(1320,8560329682332281020552),(1323,8376949636931952490052127688450078),(1324,23958618180),(1325,59380205322313),(1328,563009333962178633),(1329,68726658138185),(1331,188023401332809),(1332,68727597793377),(1333,68727597834332),(1334,27985199154),(1335,102266796187746),(1336,66527634587698),(1337,123710025195694),(1338,927842140230459543),(1339,17114710199),(1340,13825990839),(1341,188021186420761),(1342,195720653922372),(1343,59380540866633),(1344,855786745887121574),(1346,208915598770273),(1348,1603350193397932105),(1350,13577312605488510935113),(1352,71939794188730202729169068),(1355,563012082405703716),(1357,131957099847791),(1358,73753109108662251763941538),(1362,9187577554574817951929),(1363,66527702040612),(1364,28253585428),(1365,208923316428892),(1366,17114579055),(1367,71637046152936537535758494),(1368,1720444884228071518),(1370,22817767497),(1371,1013431975908999261),(1372,66526762172438),(1373,188022797033497),(1374,544988887333142548),(1375,8120746006),(1376,441404444488687641),(1377,188572821315639),(1382,139654890127590),(1383,28790456388),(1385,1013413282063917209),(1387,4169446102447027535913),(1388,12987016787982040137801),(1389,13208688504274579939426),(1390,4464621025928227291209),(1392,1013431975909335193),(1394,7010609525906256240800),(1396,4612122919274463854624),(1397,572023680713678942),(1398,209465488818270),(1402,563016481458847800),(1404,589330793994077820207731531930),(1408,2877899259225504448536),(1412,767553957074780194301421215794),(1415,196819964190793),(1418,208930027315229),(1419,136905372663977),(1421,7342376160618397548606),(1422,9187559540726466937017),(1426,140203907670238),(1428,4685968447312394436646),(1431,8117553791813754970268),(1432,1891580569482674205),(1433,128651384184935),(1434,3449189),(1435,139104932921560),(1436,1099002567986733239),(1438,1008908579635978298),(1439,572019282264465481),(1440,68727060791369),(1445,53882378567730),(1446,1139543212782231701),(1449,15705358435),(1451,139104597278907),(1452,8892402629996522873008),(1453,59380205166642),(1454,17114685615),(1455,140203907309743),(1456,53882244374578),(1458,100617260621977),(1460,188022797246543),(1461,139103322218668),(1462,210015244238879),(1463,210015244181535),(1465,9335151501666667946194),(1466,131957302050973),(1467,1040435979809480854),(1468,11585127268431583174682),(1471,8892402627797768020144),(1475,123156108107928),(1476,8302030243598664433840),(1477,572023680512303195),(1479,69827109437537),(1480,1711436585126076507),(1482,855787295844130979),(1486,4464621033075992297528),(1488,1013414382380908701),(1489,1004407182857732255),(1493,188025011920966),(1494,1071985919434211494),(1495,1720444883153936415),(1496,1720444883153903647),(1499,9335110951675620638893),(1500,132507057873052),(1501,8892344075504718553248),(1502,1004406083547447455),(1503,7010609527555859161247),(1504,8154316667875466035357),(1509,139104932954299),(1510,1085497268139319472),(1511,1085495068512084144),(1512,846777896827855001),(1513,7969853728537095381128),(1514,1139544862318485692),(1515,9150598492536652300488),(1518,9335151512109813530800),(1519,1135039063399309484),(1521,127006143865001),(1523,59380809146418),(1524,115459278781731209726378008),(1525,1071985367463542883),(1526,8892402627248079315142),(1527,71939757146614470708412578),(1528,72846488553453821007102113),(1531,8818561578617231671459),(1534,229263610953910),(1536,9150593986731625611357),(1538,11437260581316170539046),(1539,139653010899039),(1540,100066833408057),(1541,206720401211513),(1542,1121530463808970936),(1544,574474002033287802400930152614),(1545,22817767501),(1547,3763473600595984924690),(1548,8302025745497803276447),(1549,2804103275731411501080),(1551,69520245219352135603650710),(1552,139104127639741),(1553,139104597401820),(1554,1630365194897940554),(1555,38386272807148185243189276),(1556,1008921229187940551),(1559,8560329705973391835302),(1560,188022797180995),(1563,8855491107651666583633),(1564,13208440772759499759657),(1565,572023680713711710),(1566,9335124487216131555484),(1567,9187564047074604662886),(1568,1085498367919390893),(1569,75264155603631956639121576),(1570,4686017981958144327735),(1573,14093884491596361588791),(1576,1638469),(1578,139104597401825),(1580,12101424440460393652249),(1583,131956831412335),(1584,1121530463137636505),(1585,139104597270685),(1586,195720318099492),(1587,122609372487854),(1588,188022796754963),(1590,72543851211628798138712224),(1593,8634085102639039438944),(1594,188025011970070),(1595,1917027),(1596,106398090135934631783112725),(1597,7139648369265717935296104966094872),(1599,77076621914775524683792534),(1600,1085497266528575663),(1601,1715924790651093017),(1602,9372081028500267327595),(1603,1711436585461309485),(1605,185272809914396),(1607,229255355883570),(1608,139100838273117),(1609,195720653922377),(1610,13020651699),(1611,1720444884227678255),(1616,13624737991),(1617,15237361913145902481426),(1618,72543851211630997027774617),(1620,1080967826297438376),(1621,69826572312649),(1622,9408924974858400030896),(1624,1720444883556851791),(1625,1765463285496799278),(1626,127008828309650),(1627,15504007314),(1633,8892344074404938457248),(1634,12684927138),(1638,100064081469499),(1639,3468267139824309649433),(1640,310772565826306066),(1642,17114579131),(1645,140203505017022),(1646,9335137999664885547210),(1647,1121530463137636536),(1650,229254751510547),(1651,26106159122),(1652,140203907621071),(1654,186925365960777),(1655,1013414382112473241),(1657,103912238424172),(1658,100617059377302),(1660,195721459228708),(1661,1720444884227989583),(1662,22817513501),(1663,9335137999664885350570),(1664,1080995314088116392),(1665,1139515171880190122),(1666,1148557005751206058),(1667,17114603679),(1668,1540287702308937753),(1669,9408884439712907468966),(1670,342307110677479452),(1671,68727597834337),(1673,68727597662268),(1677,66525151559702),(1679,229256563843149),(1680,115463853326510728799469599),(1682,5050909321196418182810300444950690),(1685,999920077649821786),(1686,544986136205041689),(1687,12618626915187397836894),(1688,1540284404982013977),(1690,9187577554024525136041),(1692,1135030263882686522),(1694,71335294362929935181734050),(1696,208915598630972),(1697,139104060407995),(1698,886422498857074025895694229602),(1700,106663500800151),(1703,139104932921528),(1704,188022998654998),(1705,140203705983159),(1707,188025011920918),(1711,490934144919355420),(1716,1720444884228071515),(1717,132507192090782),(1718,1062978720179380399),(1719,103366643867802),(1720,1121530463137833161),(1721,1121530463808921801),(1722,855784545857093782),(1723,2804202359321729925138),(1725,1585336894333091920),(1726,1148547113099509926),(1729,8120975410),(1730,210015244632155),(1731,14094393464882962882622),(1732,66526762287160),(1733,8855491107651465265246),(1735,17114652847),(1737,9039976580387847266495),(1739,1085494518957334697),(1747,123156577640507),(1749,1121530463808577705),(1750,1085498367919587497),(1754,3615841092413986062361),(1764,1004363196956164169),(1765,208915598770267),(1766,563012082405703748),(1767,139101912670395),(1769,13691756731),(1770,13208922725544896036991),(1772,1139544862318485724),(1773,66528037658660),(1775,188025011429401),(1776,1720444884227645487),(1777,7464758664006353824778966415245360),(1779,7708172375834577498917506638381147),(1780,1603340845871243309),(1781,1720563082667474975),(1782,1540300898462031945),(1785,8120926285),(1786,1720571878760570927),(1787,23019143218),(1789,113263322398919),(1790,563012082405744713),(1791,17114710203),(1792,140203907702971),(1795,8781713157805590405283),(1797,1720444883556900943),(1798,140203236245679),(1799,11437553315291949621286),(1804,7379517353343062868022),(1807,8855509136350269907053),(1808,1013431976446263449),(1811,8855513644349823500479),(1815,140203504623791),(1821,9298167941526634250437),(1822,873798943896707223),(1823,71334740861516989502914754),(1830,74054897792164145543757970),(1831,12483739699),(1832,17114710175),(1833,102816619372694),(1834,71939794188730202393526444),(1836,1612358492768493641),(1839,8302034751047790485689),(1842,1878069771338784859),(1843,131407411994782),(1844,14832697541),(1845,574474002033256276653447127206),(1846,8892371099299022782633),(1848,1040432131183288470),(1849,9408668240539762811033),(1850,140201558532279),(1852,13020618931),(1853,860287595661549730),(1862,986394983572717723),(1870,1711499815500619868),(1871,128655343509562),(1875,1135039062526001245),(1882,1144046261780742239),(1883,1035951068121186399),(1884,1144052858850607199),(1889,230905965428798),(1899,8707921672961711890605),(1903,138554573144173),(1910,1711499815500619836),(1912,13208377722364716572713),(1914,14698569890),(1917,7748766872050261587590893558546460),(1918,563012083009724489),(1919,76776087785534670671249534),(1926,9372026982006338330733),(1928,139654084771951),(1933,1144037463138041982),(1938,131406606221470),(1942,102816351060133),(1943,131406606360750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2195186 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd020e2cbcf1271 0x278c07183b9062a 0xc417386f284cf 0x291c04781c504ce) (w 0x268c28085f90c0a 0xdf406b408f8d36 0xbe42a583990b0a 0x29b206bc84910a2)) (q (w 0x2aec3df81c598ee 0x1e844418e4f01ae 0xa6c19682a70d9e 0x1a6c606828b180e) (w 0x291c48f808f0cda 0x35e28085f90c0a 0xb4c133c32d0d69 0x3752134c2511c9e))) (q (q (w 0x220c5a98a6d0fda 0x1a6c06b897704d2 0x23c4f180dd0772 0x23c12685010bf2) (w 0x35c13386ec81af 0x140434d808f0cda 0x35e28686ee811f 0x99e4328e5910bd)) (q (w 0x14044f1808f147d 0x1834428408f8d36 0x9a644788a110ca 0x21cc196c4b516c1) (w 0x6521acc87718ee 0x86012802109c2 0x18cc2e784010bf9 0x151c5a98dd90bf2)))) (q (q (q (w 0x15f404785970d36 0x393c1ac8874804b 0x168c7288d070c66 0x23c2d2844f0afa) (w 0x29b43df854286b3 0x168c27485971c9e 0xc46748939004a 0x169422789f506b2)) (q (w 0x18fc0fe4025811e 0x28cc53b862d02b6 0x165c2d289f5004a 0x22c1434025811e) (w 0xd6611582290c36 0xd0c17b87c10dcd 0x2aa21afc0610116 0x1b9c2b2883d00a2))) (q (q (w 0xd7c60f82f70656 0x1b4425983591106 0x184433586710da6 0x165c14d85a5002e) (w 0x12242be8025180e 0x1a6c4b8808f0b46 0x17f41948b588657 0x15f434d86d30da2)) (q (w 0x15945a6834486b3 0x168c2d280170d36 0x49c04786770536 0x23c2d1848913c6) (w 0x307a1afc69b12e2 0x17f41ac840706aa 0x169434d835f0da2 0xa6c2be808f0b2e))))) (q (q (q (q (w 0x27945a543558656 0xdf41cb80090312 0x24f472a843d16a6 0xd0c4c8867b0cee) (w 0x168c2d286cf067e 0x186c04785970d36 0x26441a2435f8536 0xd7c1ac86030cee)) (q (w 0x22c038861b0062 0x1454244832b06aa 0x9404785a3180e 0x8414d869b12e2) (w 0x26444dd40218afa 0x1ee2195c6030cee 0x8e4010435598a2 0x1a6c19586d30da2))) (q (q (w 0xd52010c29b011e 0xeca195c08f0b46 0x1fb425984b51846 0x21d434d8a6d0656) (w 0x9444180210afa 0x16942cb88790a92 0x12cc406432b811e 0x393c3ec8bcb10e6)) (q (w 0x168c2cb88790656 0x18a2195c021011e 0x12143f7861d0226 0x5c09682a700ba) (w 0x8404785a30b4a 0x30e4437405d8656 0x21e413384fb04d2 0x1fb402e888310ea)))) (q (q (q (w 0x137462a8e4f0736 0x1a6c01280210656 0x23c2d185970b4a 0x69c43e40218afa) (w 0x1a5c3498376804b 0x23e0838c6c80bb 0x41e12581f30ca1 0x21ea0d3c62103c9)) (q (w 0x14ca0f9c85915ae 0x2d5c5e5830b081e 0x7c418f803084cf 0xe2a0f8c6ef139e) (w 0x32dc04842698552 0x10d432b88390056 0x72c65a832e8123 0x80436a40918122))) (q (q (w 0x8434d84030c16 0x59c55741cb86b6 0x30644f9432b805a 0xba40c0832b0062) (w 0x1b544c88409134a 0x2cbc34c84670016 0xc025835b16ea 0x7c34d8cb70396)) (q (w 0x2fdc0a041818042 0x119c05e8a730a0e 0x7403c40bd8d32 0x12244b881419c9e) (w 0x2c0c0859d017a 0x2cbc174869908ce 0x26942ec8b750daa 0x1a6c0e58cb706b6)))))) (q (q (q (q (q (w 0x8400f80030096 0x1df45bc886e817b 0xa6c14241818e56 0x72e2a385830302) (w 0xba64008d710a35 0x151c0e589750301 0xa6c0e089748303 0x393c0c080788383)) (q (w 0x269417488830382 0x2cbc04e81a50d32 0x103420484af0ef2 0x2dcc16d8991127a) (w 0xd6c2ec8b750daa 0x7c001804b0d36 0x1e605e84690042 0x2f600f869b18c1))) (q (q (w 0x12c1ad85d90281 0x5060018079017a 0x22444458b3f110d 0x228c59f88988303) (w 0x9ec0c08253113a 0x1a6c1348140834b 0x2cba0a0c079003e 0x1b544c882f3127a)) (q (w 0x1a6c34c80030096 0xa142c18d4e8383 0xa8434a8cb700de 0x50403c801f0382) (w 0xe5429c83a68383 0x250c63181c68397 0xa0403881cb0862 0x11a40058183050a)))) (q (q (q (w 0x1a6c349869708ce 0x8400f80030096 0x1e405e81410542 0x1a6c03c895d0382) (w 0x2f60c0888e80f3 0x2694001804b13e5 0x1e4269869b003e 0x149c09b889c80f3)) (q (w 0x1b0c415897f09e2 0x2b0444a41379d72 0xa7477681b510aa 0x20f441d8a0b133e) (w 0x4de76f8137109a 0x225c47883ff058d 0x4dc47288d31152 0x3ae456041379dbe))) (q (q (w 0xc1ea80908283 0x60600a84648123 0x5dc2c785190cad 0x7c2cf82cd0006) (w 0x71e1ef82ae8383 0x2c1668cb70382 0x71a0e0c01f0b3e 0x7c2cf800b059a)) (q (w 0x195c10f8180838f 0x167c16681770b1e 0x1a7a0e5c003003e 0xcec1ab8b870d1e) (w 0x2ddc09b82db054a 0x7040e381cb00ea 0x195c10f85390056 0xb340bb89530b1e))))) (q (q (q (q (w 0x167c001804b0016 0x5de00f8cb700f2 0x3b7c2a589eb10ed 0x220c3fc88810383) (w 0x203c0be86111c9e 0x7020e3cedf0b22 0xdec69a41c19c9e 0x207c0e081cb853e)) (q (w 0xe3c77f8489136e 0x167c02581c706fa 0x5dc00f8cb71dbe 0x195a0e3c0790006) (w 0x1ec4eb802d0056 0x7c65b859f0006 0x39a43e784ac80f7 0xb43668e4d0176))) (q (q (w 0xc0258a730cae 0x167c0488467196e 0xe3c0c040bb803e 0x2ec2e1817b01be) (w 0x5dc0e38cb70b3e 0x33140ce40bb803e 0x5220c0c59f01bf 0x6040d88149848e)) (q (w 0x29cc152801508ce 0x12c407838f02f6 0x1ec65b80bb00aa 0x24400181c70012) (w 0x2600f859f02ee 0x12ac09780b701d1 0x11a4003859f0292 0x1561238a1907be)))) (q (q (q (w 0x1540b384ef0c45 0x167c003800307be 0xcfa02ac9a50d1a 0x59c28d81150212) (w 0x1c01681fe80f7 0x67c1de409188d2 0x2440188391007e 0xb6c03d8e3b08c6)) (q (w 0xdec02a8489026e 0x1e44d286bb0d1a 0x7c2cf80030096 0x904152800908d2) (w 0x1ee0e0887a80ab 0x229c42a81411129 0x39203dc07b036a 0xf2a048c59f04c6))) (q (q (w 0x6ac3dd815f0932 0x1ec0be82631ce2 0x167c001804b00f2 0x242348005003e) (w 0x6c203dc055054a 0x54346837b01be 0xa942cf83df134a 0xc025805500f6)) (q (w 0x260048005003e 0x6b452781f702bd 0x2c5c051848880ab 0x28e438e834280f7) (w 0x38425584a9170e 0x365c03d83df1336 0xa94126868d0d1e 0x1e400180091346))))))) (q (q (q (q (q (q (w 0x1182004c01f0b3e 0x28e41218031021a 0x1a3425484ab1b2e 0x934070899b077e) (w 0xaa4001886d1346 0x1ee00f859f02f2 0x185405bc82f120d 0x152c51b8ea71a72)) (q (w 0x69405e837d103e 0x26dc76f89d70c46 0xac01686571dfe 0x233405b88ca8177) (w 0x2f44f58527113a 0x5fc61740b7834a 0x167c0be80910b22 0x251404987f88123))) (q (q (w 0x3b7c05b854b11be 0x24205bceff136e 0x5f405d803f0a36 0xc03c804b016e) (w 0x39c2048c01f0b3e 0x24434a8cb700de 0x5e4001804b016e 0x2403d801f0b3e)) (q (w 0x21ac32c404b80f2 0x12c6308011090e 0x5e403c800300f6 0x2600f859f0012) (w 0x12e2cf829f00a9 0x234a02ac7750b25 0x16ba037c8c918e6 0x12d452d407b8012)))) (q (q (q (w 0x2de08a87528123 0x341c00b86170081 0x4b42ce859f1b1e 0x2ee24282a702f2) (w 0x175c2c681451a49 0x156c3218b5d1afa 0x37e25b82ac817b 0x1132070c0031181)) (q (w 0x251a072c3870aa2 0x11ba074c551191e 0x35429240398072 0x25fc10b410d819a) (w 0x3ad209bc81902ca 0x38628f84eb01c2 0xcf407181fb004d 0x2d5c369840f067e))) (q (q (w 0x9dc0a640e385d6 0x2c0ea81030bfe 0x1a344d4820d008a 0x127c0f7802701c6) (w 0x1f4419e833f0fce 0xc14681878905d6 0xc43228a30808b 0x40e5b6871e81c7)) (q (w 0x50664b8233134d 0x14320a4c15101c5 0x53637786ed0c96 0x11e453380671095) (w 0x185a0a8c1e90e9a 0x1403a415f9c5e 0x1600280be80eb 0x2fa03bc00700ed))))) (q (q (q (q (w 0x1240054007800e 0x11e023800a8093 0x2a026c04d0015 0x2d4005405b80b6) (w 0x2a6054800a816b 0x1e2005c0af0015 0x23cc73c40af8702 0x59631884a2817f)) (q (w 0x3620bbc253141d 0x15242c5407b80f6 0x226044846e81b3 0xe20bcccfd1abd) (w 0x3cc2924039930a 0xff402140f389ee 0x141c00b809b0a8a 0x121429a8a0d025a))) (q (q (w 0x3bea021c01f0d1e 0xfe4360409b9a3e 0x206c4cf84cb1326 0x1334696417b8d4a) (w 0x19444a5834082ff 0x291c3e2812b0876 0x1a1c2fc860513c6 0x93422e85a70846)) (q (w 0x17b40aa8c648303 0x1064105871e833b 0x67e2228a8d0cd2 0xd0a0d2c8251be5) (w 0xf920d5c12d0532 0x320c1d741ad890e 0x26b20d8c4eb0976 0x10b428e41c18a06)))) (q (q (q (w 0x151435b80430226 0x4b415380bb0132 0x212021c4850a6a 0x18c02984710e76) (w 0x1d60888074810b 0x26641a87dd1af5 0x304205dc4330c01 0x1a340be8427052e)) (q (w 0x4b423041118d22 0x7a62cd8dac838f 0x7be6a4810b000d 0x7be0f7810b0009) (w 0x37aa0fbc63f0dd9 0x120c66141fb8a0a 0x1bb42f78a3283ff 0x90e3ba86808467))) (q (q (w 0xe2131c2550751 0x2f3432d40398976 0x116c27e42778cfe 0x1baa13dc1250ce6) (w 0x1174357429d8a1a 0xac439e42a5849a 0x124c077803b0e26 0x11e4086852514da)) (q (w 0x1f7436281eb0f16 0x2064411899f140e 0xee27584b71036 0x4365af850d19a9) (w 0x8562bf82150af5 0x28da154c3051501 0xab625b85290b76 0x6741c18ddf029d)))))) (q (q (q (q (q (w 0x21144398b410996 0xcc4b884850902 0x2cd4505897f192e 0x21f442c88311056) (w 0x14c673414f90e2 0x2cd43da856b08e2 0x20f464b8102855f 0xadc6558c27055e)) (q (w 0x211443984cb06de 0x25c416f84850902 0x53c04186c313e2 0x22042f48033003a) (w 0x20e43e88710db6 0x40e24085a90d65 0x35a0a7c4bb14fd 0x210c0a740d79c1a))) (q (q (w 0xc440887510e6 0x21e4240814d0042 0x18446e4414f9342 0x237c2a886ed0dde) (w 0xb1e24088b3029a 0x53c16380d711ad 0xb1e06b8878829f 0x13a443d85511b15)) (q (w 0x19740a684810dde 0x14ba0a6c2c7029e 0x3424447414f8976 0x298a163c8b110a2) (w 0x12ec55a42cd8976 0x2114146886e85d3 0x140268a9c8657 0xb6416880db000e)))) (q (q (q (w 0x136185814c800b 0x22443f885491585 0x2704438432f91ae 0x15aa1aac7bf009a) (w 0xe1c587839f0cbe 0x24c41aa888706de 0x1efc3e187e30f3a 0x27321abc5490902)) (q (w 0x197c4c543598a92 0xe7c1d08b0f0102 0x11ec1ac879b0fda 0x221c423836f070e) (w 0x244c43940818a92 0xd5c0a884e90fda 0x21c42428481065e 0x2041298a6d009a))) (q (q (w 0x21c4197854906ae 0x21e42428481009a 0x284427481508103 0x3a453d800e865f) (w 0x2252007c38704a6 0xe8c388800f059a 0x25b43fe80fd0e46 0x15241c3847b042a)) (q (w 0xa3442f400f82a2 0x94c01989291346 0xb1c007884b110e 0x1fb40a884e91422) (w 0xc3b7879b0f7e 0x221a007c0210cba 0xcbc1cd40e99382 0x3c2a4825306aa))))) (q (q (q (q (w 0x134438808110f2 0x1214240814d05ee 0xba444a40fd8a3e 0x261407480fd1112) (w 0x8443c8549001e 0x1214001851f0102 0x21c40a682f70902 0x3e0a68311009a)) (q (w 0xc4c286831512cd 0x21f2007c00f029a 0x13643c886f03e6 0x40c00786b30b46) (w 0x1bac189850c8103 0x102c1dd40e98dda 0x3884095801309ca 0xc422881d70a76))) (q (q (w 0x1bbc6838a490456 0x3c4e180030d36 0x397c2288e2681fb 0x1adc6b982310dde) (w 0x3a400780d301fa 0x20ac363823e81fb 0xdf43938a351262 0xcd42a283bb0966)) (q (w 0xb5422b837305b6 0x39a081c0070d56 0x3cb408180230256 0x2d4c0028251192a) (w 0x279404040058026 0xc76f8607000a 0x1904374850f0c22 0x192c112821f0452)))) (q (q (q (w 0x25c435b895d1386 0x3f4286864f001e 0x2794026400581d2 0x1ba44b8800504ce) (w 0x192c32782290c82 0x270c07480fd0a1a 0x2c72002c033001e 0x14074850d0c82)) (q (w 0x13600786b70d66 0x1adc35980051639 0x9b40184081801e 0x8ac040863f0cde) (w 0x3c359804d0dde 0xb4047404d81d2 0x136019804c8103 0x35c28680810061))) (q (q (w 0x13431c864f0c9a 0x1600280e9001e 0x31e2007c933124d 0x13fc4de404d89d6) (w 0x13cc0cf40818c3e 0x1c5411b8a1f0ec6 0x198433481e10416 0x20cc41a88070fba)) (q (w 0xdbc40b408f888a 0x39e34d897081af 0x238a07ec69b05d9 0x40e46d88e90c26) (w 0x29da0a6c59d04f1 0x3b7c5ad419f8c22 0x18446ff887104a6 0x64c47588df0aa2)))))))) (q (q (q (q (q (q (q (w 0x224446b814d1166 0x67e0c988eb033e 0x75e45786131161 0x373454b836d011d) (w 0x202425b808f875e 0x75c46e88bd000a 0x26c404741f396a6 0x1ddc45f80051012)) (q (w 0x1ec0c781f30c26 0x64c76f8b530b5e 0x5340cf81d70206 0x23e64988ea80f7) (w 0x1fa44c689890a21 0x53446388b9011e 0x24ac4198dca811f 0x185445988c101ae))) (q (q (w 0x23e76f814d011e 0x22ea081c76b0925 0xeba0cfc0051bfa 0x67e0cf84b70b72) (w 0xeb44828a590dc9 0x140a6887d033e 0x1e44249419f811e 0x22b41b8836b09d6)) (q (w 0x33e40a98155000a 0x20c44158b350ed6 0x22b425b83af1b9a 0x5340cf88b31156) (w 0x23c6ff8871000a 0x21820cfc54b0c22 0x67c433885f1dfa 0x167c0a6808f000a)))) (q (q (q (w 0x244468408f80f6 0x6d445b8c85000a 0x3b7c0a6808f118a 0x26c42e688ca811f) (w 0x24a0cfc8bf000a 0x22c40cf88e50976 0x23c47188df117e 0x1b02047cedf029a)) (q (w 0x21a400188e50132 0x53476f851f186e 0x3b0a04cc08f11c6 0x1c7c1578c270a0a) (w 0x1c4a0cfc2b7190e 0x20c459a82af033a 0x2d0426584cd033e 0x2394432819d86de))) (q (q (w 0x13c43888b10006 0x24c2598042833f 0x232c027819f10a2 0x2394310861f0132) (w 0x167c00b88df11c6 0x23c0018edf029a 0xc44184c500f6 0x29dc4414043811e)) (q (w 0x176c048407b8c22 0x1443b887b0a96 0x10c03c88751106 0x9e42ce887310fa) (w 0x364c37540439536 0x2a9435a40798dda 0x10c13c888300f2 0x11da047ca9b0c22))))) (q (q (q (q (w 0x95c12a8a0b182e 0x2e4415685291062 0x157c02f409189d6 0xb9c01781671a16) (w 0x3c4437586ed022a 0x10c13c8033011e 0x25dc478405f8c22 0x29dc54d805f0086)) (q (w 0xafa02fc61100be 0xcc4388dff18c2 0xab441882531416 0x21ec2758611150a) (w 0x9e454d887510de 0x3c6a049c05f011e 0x2a6c0498003009e 0x205443b8a9b00f6))) (q (q (w 0x1e44d2407b80be 0x149c049c61100f3 0x26603d82790086 0x10c13c809300f5) (w 0x164c1c88a788127 0x5360be80bf084e 0x15d40488009118d 0x3c344728099073a)) (q (w 0x17c03d814d112e 0x18440218279011e 0x220a004c0931536 0x2654d8009000a) (w 0x10e032806311fd 0xb4418c83170061 0x148c113847680bf 0x20ea031c46d06ca)))) (q (q (q (w 0xdc4ad40658ace 0xf3203dcdcd08e6 0x1e3403d83eb06d6 0x85c30f80f711fa) (w 0x20c43da86df0dc6 0x17a4360882b12fe 0x6ec3fc407b8926 0xa0a047ca9b1dbe)) (q (w 0x1252048c18514ea 0x1c5c3a086ff0696 0x247436a40938e06 0x96451a40998da2) (w 0x25ec334414d8a9e 0x2fc735419f8d42 0x6ee2d081b582fa 0x341c6b58b5d0539))) (q (q (w 0x56c32481fc83af 0x59c05b41f38dda 0x5a05bccdb01a6 0x5e04a80970906) (w 0x149204ac247004d 0x82411b40978ee6 0x156c733859482cf 0x8563f381ee8417)) (q (w 0x264210fc00b004d 0x60615281810c06 0x89e22a8bcf0a75 0x304a114c2eb17a9) (w 0x190c03c42318996 0x386444a40798b3e 0x8fe5a0884a846f 0x21fa133c5a71b59)))))) (q (q (q (q (q (w 0xf5c013426d8042 0x7440e480b50156 0xa763078876851b 0x1b8c10b82731945) (w 0x11e4034897f0836 0x177c1e642a5940e 0x7fa157c34b0f1a 0x2ac403d41ff825a)) (q (w 0x1b04415897f0ed6 0x1ee25d85e90b5a 0x13c44e9827308f1 0x16842ad814884e7) (w 0xafe1da88a48293 0x1d614280750501 0x22606680570111 0x11ea031c7dd00c5))) (q (q (w 0x302443f427584ea 0x13ac00188c28503 0x1b02142c8cf11de 0x29e439442c79086) (w 0xc2166c02f052e 0x2a320c8c2e70322 0x3bc2174c4450e16 0x1bf41e6400f801e)) (q (w 0x1d6130807485db 0x245a082c1050505 0x281c13a426185ba 0x2dd4167427592c6) (w 0xbc01582e6862f 0x8418885aa8633 0xc440f9432f800a 0x173a0f9cb5d000a)))) (q (q (q (w 0x27e205dc6ed0176 0x24044c18113021e 0x320c36043558636 0x70c02543578bd2) (w 0x282c031404b80ba 0x187c47e405d8f6a 0xc1410a8d6e80c7 0x5020e1c29b1352)) (q (w 0x32ac0ce81418c42 0x85618b86d2833b 0x6d218bcc5f1b09 0x2c3c46441b5852e) (w 0x1db4584435b915a 0xd7e40d88190a42 0x21d21b8c59d1461 0x183c46543738006))) (q (q (w 0xdee307886086ef 0x7ba1c0c60f1191 0x38446640db81b6 0x7be3ae88fc81c3) (w 0x268a1c1cda710e1 0xe2e00e83878066 0x16aa1cbcca9067d 0x34a1ccc311000a)) (q (w 0x1fa1ccc39903e6 0xe441c783e30442 0x156c321858f0b1a 0xcc4d2407f8006) (w 0x11bc06284928443 0x1e2c41e87b5097a 0x2d4169439b9076 0x20f402e8840816b))))) (q (q (q (q (w 0x11bc1b583f680bb 0x282c4c2883d08da 0xcc6b9439f8f7e 0xc1c184828e8743) (w 0x393c59486cf09d2 0x24441800f02d2 0x1adc1458c5510f2 0x12040028b370b52)) (q (w 0x21bc010869b1ae2 0x120459b85a910b2 0x21f434d8c5510f6 0x3334438400f8042) (w 0x220c00782f70d9e 0x120459b85a9000a 0x220424080e7001f 0x5a634d895c81cf))) (q (q (w 0xf241e281b71221 0x28d42de85bf04b2 0x96c02b81b78fe6 0x945f3898b0fc2) (w 0xa3e43d8c770caa 0x8434d8c550012 0x211443980af10ea 0x2204073887102d2)) (q (w 0x1fa42598ace815f 0x21ec012836f16ae 0x3f434d802110e6 0x2be44080e7015e) (w 0x39e27689cb1025 0x1fa07ec4890395 0x6c4422407980f2 0x21dc43a89a310fa)))) (q (q (q (w 0x224203fc0330352 0x5a6261851306ae 0x211c5f4825300c9 0xa744d184c302d2) (w 0x6a403f804f10e2 0x19644188770066 0x21dc26186bd011d 0x156c0a283e280ff)) (q (w 0x35b42528631030e 0xe3c38385d91086 0xab2047c37d0722 0x21bc43d86df04e6) (w 0x20c44158a0b12fe 0x23c3878843058e 0x74438804f10ea 0x19443b88830986))) (q (q (w 0x145a047c29d0b3a 0x18443228827079e 0x16342c88265028a 0x21f20b4c55b07e2) (w 0x21d441d899f075e 0x1940478383009e 0x61a0d4c8771106 0x18442c783e3039e)) (q (w 0xe3c0d486df13ce 0xe0c02781690722 0xa74047807f0ab6 0x19443b88830986) (w 0x131c6af407f8b3a 0x267c360808f9a82 0x13b4261883b0736 0xb4c03b804682d3))))))) (q (q (q (q (q (q (w 0x9c01880ab022e 0x27a433e845908a6 0x11e36082c70bb2 0x2ec403bc9410e45) (w 0x21e443781710a92 0x85c41888350fba 0x47c01841a989da 0x11c22c84530672)) (q (w 0x35042ec82db0cfa 0x92c12281a90d82 0x1b8c30882f7026a 0x7443881690dbe) (w 0x21d427684c310da 0x19448c85a31106 0x1fc00f851510ee 0x267c1c58aaa808f))) (q (q (w 0x21c443b84c31076 0xe2c4384065809e 0xa74409407f809e 0x2d04448411f9106) (w 0x130c03f811f110e 0x21c4032804710ee 0x2bb41634065809e 0xebc1ba407f8012)) (q (w 0x20f441d87b5133e 0x1ed403d8374823f 0x1ee44184ed1062 0x22443d88bb114ad) (w 0x16d403d83af06ea 0x13b4261811f00fe 0x174a03dc5751106 0x86c1b48187028a)))) (q (q (q (w 0xe1c31884a50cfa 0x165c36082c70bb2 0x61c3ed89f280ff 0x173c2fd8c290762) (w 0xe1c318870f094a 0x221a08fc5970ab6 0x3243954135956a 0x295c21085bb0e46)) (q (w 0x204c06f86e3042e 0x47c42181351762 0x25fc3b584910786 0x1fc418882b0f6a) (w 0x130c2ba807b0cba 0x19443a84ed008e 0x3d203dc8771106 0x382c03b407f956a))) (q (q (w 0x85c55a88af0a92 0x130c4418bb109da 0xb6c57c407790ee 0x1b141e1809d0bb2) (w 0x124424986c10193 0x1fc03b87cb1062 0x184437182f70986 0x13b440988710dbe)) (q (w 0xb1a03bc88310ee 0x124424986c10192 0x1ec43da876b1062 0xbdc308887100ee) (w 0x130c37186df1026 0x1de43b888309da 0x15243c189db05c1 0x7ac55a88af0e36))))) (q (q (q (q (w 0x124424983ef018e 0x267c3c586c10d8a 0x1dc41e883b0f6a 0x21dc44184ed0986) (w 0x124c07b88fc80ef 0x1dac48b86e3042e 0xe142f985f512fe 0x29843d887b51662)) (q (w 0x221c44681350a92 0x21d4276807b00ee 0x21dc44184c300ca 0x3140534047808e) (w 0x13b40d04065806e 0x1de441887510fa 0x156c4158009142d 0xbdc53c803f1556))) (q (q (w 0xc203dc59f02fa 0x3f4038808d058a 0xa1c34a80bf007e 0x5f42cf807b1496) (w 0xfe441829f1a6a 0x1da038c975008d 0x387c5c888350fba 0x167459c804906c2)) (q (w 0x60c4d4804f10ea 0xa6c15485830b0e 0x220c14e803f0106 0x11c35e88770986) (w 0xfe019891900e2 0x124c07b84210f09 0x1dac37182170922 0x35040d1882b12fe)))) (q (q (q (w 0x21d413581c305b6 0x13b400e8871009e 0x268c2cb801f10ea 0x21dc44184c312ea) (w 0xfe019803f008e 0x93a023c3550641 0x25c4024c6ef0ca6 0x972038c3110536)) (q (w 0x1c401f407b8f22 0x218c2d1839880ff 0x2842046c29b0d6a 0x28d46d58b5303e6) (w 0x21c436282b10066 0x124c1d7887d008e 0x1ec43da876b1062 0x21d443b84c3156a))) (q (q (w 0x29e14e803f0006 0x31a425c890f0e59 0x20ac13f876b029a 0x11dc1c486c51062) (w 0x21c42a4899d0f7e 0x130c35e887d008e 0xfc001887510ee 0x29c457807d053a)) (q (w 0x81a023c07f090e 0x1b439b8735055e 0x31a424883eb01de 0x1dac23684790662) (w 0x20ac3da8a0b04fe 0x350457488311066 0x21dc26186bd008e 0x9ac01f800310ea)))))) (q (q (q (q (q (w 0x29c457807d053a 0x21c2023c07f090e 0x1b44ea873504c2 0x14941f580ef013a) (w 0x11e463484910926 0x1dac3ee846d19fa 0x20d43da8a0b04fe 0x130c35e88311056)) (q (w 0xfc001887510ee 0x121c03e829d04d6 0xebc02382db00fe 0xfc001887510ee) (w 0x914045815a80db 0x1b443e833f049a 0x11c16d8311067a 0x11e03f803f0542))) (q (q (w 0xc4414d80490119 0x1fc023848900db 0x337c2444047807e 0xc4414d80710092) (w 0xfa038c03f008e 0x161c739407f9466 0x1ba42f780490186 0x1c403f86ed0542)) (q (w 0xfc188803f008e 0x117c2a588b0808f 0x2f44218009146e 0x8dc21b843304a6) (w 0x21f46ff819110e2 0x21d443b84c30d7a 0x45463080470006 0x3032038c03f0dd2)))) (q (q (q (w 0x22c2038c071054e 0xba411b883106ba 0x34c14e82c71086 0x21c4592887d155a) (w 0x1af4630807103e2 0x11c01f88770986 0x1fe2aa8e7a80e3 0x3402038c03300e1)) (q (w 0xa9c1a1833f03f2 0x9a437785ef0212 0xcc038803f0dda 0xa9c35a408b8cba) (w 0x22c4d0887c811b 0x8fa038c071007e 0x167443e81b10986 0xc43a88770b2e))) (q (q (w 0x1aca045c071007e 0x22c03884890066 0x310c1be8558813b 0x11b42918365087e) (w 0x20d43da8a0b0fba 0x21dc2618a851062 0x884038829d0006 0x11c01f80791086)) (q (w 0x2162038c09d0116 0x21f404989a30e8e 0x29b456083af04aa 0x1c443c80331016) (w 0x15c029899f0fc6 0x261423683eb08de 0x2aec3df878b0922 0xa74422804710de))))) (q (q (q (q (w 0xc43a88770986 0x24844394053807e 0x130c019887910ba 0x21f4038829d10ee) (w 0xa44391405380a6 0x25041038275083a 0x20cc41585291416 0x202c1d785e91062)) (q (w 0xa74029886f10f2 0xc43a88770986 0xfe0388047007e 0x11e02c87010e65) (w 0x140198d711599 0x14e01f86bd0742 0x4c4317898712a1 0x156c31884a50e1e))) (q (q (w 0x25fc483886e80e3 0xbe46da40799056 0x393c4378c77108a 0x3034438828b00e2) (w 0x220c00f804f0b2e 0x1c6029803f000a 0x151c0b18577187d 0x1cac308886f1c1e)) (q (w 0x220c41880790ee2 0x393c438803f000a 0x15a43aa819880f3 0x1c6c3dc85670ece) (w 0xb742f9836f001a 0x21cc422885905be 0x393c03c86c51b96 0x12ec029865d10e2)))) (q (q (q (w 0x224686407990ea 0x211442c85f3001a 0x372c6a081eb10e6 0x1e415588750976) (w 0x14c01f80a300e2 0x25840aa814e80f3 0x954439884510b2 0x1ed459a872b10de)) (q (w 0x348427d8a568113 0x19742a5886f0a92 0x1a244bf80051106 0x20c441587710112) (w 0x14c01f80a300f2 0x1c603888750976 0x28c038832b10b1 0x21c2038c053007e))) (q (q (w 0x12ec43a804f033a 0xfc00288831682 0x21cc43e85e910b2 0x1e6038884500a6) (w 0x1c403c89a51599 0x257401f80050d7a 0xfc3e38071807e 0x1af40258acc80f3)) (q (w 0x54038803f000a 0x21f2025c05300f2 0x21cc43a84bb1682 0x13c041408980a6) (w 0x220c35e804b0112 0x12e038803f000a 0x12c03887fb003d 0xb7c0e188708107))))))))) (q (q (q (q (q (q (q (q (w 0xb6c1d287ad122e 0x372c6a083f50bea 0x1ed43ce883118b2 0xdbc006846d0f6e) (w 0x147c439884510b2 0x36ac32e807900a6 0x12ec0258071007e 0xfe019808310ea)) (q (w 0x2b4a025c12f1bf5 0x1c245b54053849a 0x20644bf80f280e3 0x2f4203cc8230fba) (w 0xa43b340838546 0xca41dc8cac8053 0x22618983150062 0x18cc045c0bb0dd5))) (q (q (w 0xb0c36940938bf2 0x24c219868d0ba6 0xc431f85f91272 0x379a049c31f063a) (w 0x2762a3899f0f16 0x25ba051c03f015d 0x126c01d40a782c6 0x1e2c4cf84b71722)) (q (w 0x193c191403b9036 0x6da05dc0e90c9a 0xc205eca6d04b6 0x5c43c240c3839e) (w 0x31641187dd00f2 0x1c82063c03f1101 0x1a9440c841b02f6 0x11c423e80588193)))) (q (q (q (w 0x10645b48b9c80b3 0x281c4108807084a 0x24e473a40df9032 0x93451540f38dde) (w 0x3de2618d1281eb 0xada07ec14d121d 0x2ee208acc970e3e 0x4ac04a411f8256)) (q (w 0x2564c884e3067a 0xc41e9849d043d 0x4be0e781c9051a 0x1c436b87c513c5) (w 0x271433d8b8880e3 0x2e8209ac45b0246 0x1c409a89e30cf2 0x150419b868280e3))) (q (q (w 0x264426d845b0c06 0x2eec4e2407180e2 0x53e1158f2e826b 0x24614c825f0121) (w 0xb620adc611137d 0x17e12f805f01b6 0xc4420b81130465 0x179c0f3882c81b7)) (q (w 0x5c601a86fa82d3 0x33423a836f012d 0x1eac170801b01a2 0x201200dc1eb0efe) (w 0x17bc5de86510cda 0xbac18586ef0dda 0x3362208c7a812f 0x346126859b179d))))) (q (q (q (q (w 0x24e31980930dd9 0x61e0a6836b121d 0xb5a0ccc5631c0d 0x2e2b085c90016) (w 0xb3a0cecc751191 0x97c49241a19782 0xc7c18e80308347 0x6c66fb84788353)) (q (w 0x242429680dd0fb1 0x2a0dbcbcb123a 0xf742eb400b8d2a 0x325436782cb0576) (w 0x137c0db891d0016 0x70e484869b0132 0x1d220d4c6490351 0x301c44186111016))) (q (q (w 0x191415d41cb809e 0x6a417b82510396 0x37448e85c705aa 0x70c484869b0132) (w 0x21e458d843c8353 0x1dc2918371087e 0x21dc37188410fba 0x145417b887d005a)) (q (w 0x13c15d8883180e 0xb5c2e385cb1bfe 0x13c0d481a10c4a 0x242400584b301ba) (w 0x26401081b7123a 0x28c0638bcb0d36 0x2c17582148017 0x8434d80af009e)))) (q (q (q (w 0x6f2005c03f1102 0x84063404f83de 0x26600589f280ef 0x720d0c9db10dd) (w 0x68443841a9815e 0x7c60388830016 0x3e063800f1016 0x1a6c6b889a50039)) (q (w 0x3c063800b10e2 0x6862d4827c801f 0x21c406386bd0351 0x3e00781a10016) (w 0xddc1938ad70701 0x1427480e106f6 0x2dc40540e18042 0x2114560854718ee))) (q (q (w 0x21c4019829d011a 0x382046c0050016 0x21c412984e901a6 0x202c56040b78016) (w 0x31c0d680b7108a 0x16742d4800b10e2 0x1b2046c00f011a 0xa6c00286b50b3a)) (q (w 0x21bc14d83110092 0x21cc0078005011a 0x1f5c56c887c800b 0x22040108ab5130a) (w 0x13b400284b5007e 0x2d82007c8751106 0x2c1978b531c9e 0x21d425a803f1102)))))) (q (q (q (q (q (w 0x21e2010c00f000a 0x8406984e91242 0x140078875096a 0x7c01f80af10ee) (w 0x1bb42c380da801f 0x7e4bb8311064e 0x2202010c3970685 0x3c14d803f003e)) (q (w 0x8409085ee803f 0x2fac19640218dda 0x2c727887510ee 0x53c00f800300fe) (w 0x8418a8191086e 0x141ce86b70912 0x1dc01989a51b1e 0x10dc6be800f064e))) (q (q (w 0x8418a807f0322 0x141ce86b70912 0xcc4d2800300ee 0x3c1938d8f003e) (w 0x1fc4a181908043 0x156c3218cdb1ca2 0x7c01989a50006 0x211200fc00f064e)) (q (w 0xa9c00f8009051e 0x141ce88710042 0x2c001887500ee 0x144d28098800b) (w 0x16051800f0066 0xf41e483c500f5 0x11bc02b8cd08013 0x325405a400b88da)))) (q (q (q (w 0x31fc112805e801f 0xc6c12f80031aa6 0x124200fc02b005e 0x21d414288ed1802) (w 0x21fa010c0050006 0xd6440d402b800a 0x15342a7816a8067 0x12c472882e6807b)) (q (w 0xfe0eb8633164a 0x2744bc82b114d9 0x22043c58493133e 0xc43a86a11036) (w 0x18cc0018875096e 0x236c0c688948093 0x17c275804880bf 0x18cc53b800310ea))) (q (q (w 0x2cc40474049807e 0x206c4dc899f1cca 0x12445384eb0d42 0x2272024c00310ea) (w 0x124464888b031a 0x75c3198a77007e 0x100454840499c02 0x1a34045405f8dda)) (q (w 0x1b62fc81d70c66 0x1b4c178805f1321 0x24c2fc806d1bb2 0x395202fc1d70c66) (w 0x841e18a110632 0x75c15f87430ed2 0x23642a4863314ee 0x1402f8049007e))))) (q (q (q (q (w 0x174c083803080db 0xf0c22980ff1422 0x1da45338021116a 0x29b43a18c410f7e) (w 0x29dc70082bf00da 0x15240eb82850c66 0x17c024803f11b2 0xafc51b4021800a)) (q (w 0x17646ff80051802 0xfc46c85490042 0xc02488ed14ee 0x1402f81d70c66) (w 0x86025858c8007 0xfe44084b710ed 0x1232024c0050b65 0x14245404b800a))) (q (q (w 0x1b60028bd680bf 0xa0203bc00509cd 0x12b443a4005800a 0x1fe0e8812e80f7) (w 0x6d2045c63b094d 0x29e4048408d8b42 0x2460868096811f 0x6ba049c30d0e5d)) (q (w 0x156c07140978b42 0x11612f80448133 0x8ca04ece7518fd 0xa6410c40a38622) (w 0xf6344803c815f 0x21d205acef510e9 0xf8443a40b787b2 0x34e2688874818f)))) (q (q (q (w 0x21d206dc4d310e9 0x141c43a40e189aa 0x3fe285887481c7 0x21d2083c4d710e9) (w 0x2cc43a40b98172 0x2b605688748167 0x21d2090c4a110e9 0xf6c43a412f89b2)) (q (w 0x5ae7468874829f 0x21d20c6c4ab10e9 0x123c0034191895e 0x686247851c800f) (w 0x4da057c305015d 0x59c11d413789e2 0x6a627d839e82cf 0x206c01d85e51cc9))) (q (q (w 0x6b618881f68077 0x51c12689a10311 0x42414382830686 0xc440d682e703fa) (w 0x33bc11e41098632 0x1aa401541478516 0x2aec3b08823035b 0xd0c09681af908a)) (q (w 0x6d6286831309d2 0x51c0da82a3035d 0xc4c274802b0482 0x3a20d7c86f0a1a) (w 0x6bc43c8adb0c22 0x24c437780bb1016 0xc2c5fe40e99042 0x6be40d80e90176))))))) (q (q (q (q (q (q (w 0xd420dac1c51035 0x2b7423b8a35014a 0x12cc14e84930922 0x1e2c01581b51846) (w 0x21dc40c8a071036 0xc2c4388e4f06e6 0x1f32052c1af0162 0x2940d7c1c519b6)) (q (w 0xc440d741b59036 0x2720d7c81b036a 0x1c8c08080ed00c2 0xacc0dc86ff019e) (w 0x124c438825b017a 0xf1c1e480091a0a 0x15b40d9813b03b6 0xdcc2ed85bf184a))) (q (q (w 0x1e2c3f188231032 0x1a24128881b0fea 0x10ec30884e904d6 0x2651983110dda) (w 0x336c0fe8d4510f1 0x10ec004887b02be 0xc4451986ed0c22 0x1a2412888211262)) (q (w 0x8940878f248013 0xbac16986ed0dde 0x240528e4f1a06 0x2202004c1af04a2) (w 0x206c004899f075e 0xac43b86a106e6 0xc4c1208146813b 0x10ac55b40a5800a)))) (q (q (q (w 0x88c32685951d3a 0x151c4228879025a 0x29b4494835f02c6 0x21c47278413180a) (w 0xc4c18584470a1a 0x267c3b6888105ee 0x206c40c800901d2 0x406437887d035a)) (q (w 0x393a087c0030389 0x6b440d810f021a 0x114457041018202 0x281c4b18410821b) (w 0x1a846c188190aa6 0x111c727810d10e6 0x143411e886f0616 0xdcc080802b014a))) (q (q (w 0x3a607486a0821b 0xc9c43c410f8056 0x294286810f021a 0x29643e802b0202) (w 0x22402980050201 0x4b405284550a82 0x226189850d088e 0xac044823d0201)) (q (w 0x8f40e380048113 0xac04480e8814b 0x222074c62d0113 0x12fc10941019466) (w 0x2444085f7017a 0xac350881b1032 0x21e42a8827910fa 0x3a41b9815f10f6))))) (q (q (q (q (w 0x404286801f10e2 0x211200fc0bb0112 0x12d42378299009a 0x21dc1b98a330212) (w 0x261400f809d10fa 0x1f7440c8a071036 0xa7401d404d9046 0x134350403b90ee)) (q (w 0x155c023404d8056 0x393c25a846f0972 0x98c440809110e2 0x2614001887b0076) (w 0x34c414e881b0f16 0x20645038d5100d2 0x21bc00f887706e6 0x7ac08e403b809a))) (q (q (w 0xfc5c88b310d8a 0xec43e80091102 0xdcc14e8d311aa2 0x134437801f10ee) (w 0x281c40d899f1372 0x1a8441187dd1032 0x4410140098056 0x1b440838990803f)) (q (w 0x73413b403b8da6 0x9a01fc805049a 0x2e5408d4047820e 0xb4415487d1067a) (w 0x40c3d8404d860a 0x2766e786d88113 0x13a023c12f008d 0x2d4695404f841e)))) (q (q (q (w 0x14dc2028030817b 0x48c3438bcd04f6 0xbac36b8b6b0496 0x1154071854081d3) (w 0x35d2081c0310203 0x5cc53c410982fa 0x34c0708026821b 0x386085828881a7)) (q (w 0x2f2085c16b0319 0x22423640bd81b6 0x355a044c4bd0142 0xaec16940a18f4a) (w 0x306c0d38b00821f 0x281c408847901de 0x18ac4108819100e 0x13c43508445143e))) (q (q (w 0xd2402c40ef8886 0x1c8c03487310f2a 0x46e23b84790002 0x223208ec0b30321) (w 0x46c07682910292 0x261430c84250c42 0x25fc558887b1036 0x3bc4398819140e)) (q (w 0x21f435088230fba 0x3b611e800500fa 0x180c4f189910105 0x46e5b585448107) (w 0xbc22982430279 0x2c02017c5a7049a 0x48e67d8baf192e 0xc946408c670269)))))) (q (q (q (q (q (w 0xbac4f1823908b6 0x34aa09dc99105e6 0xa40b3413d816e 0x1b7433381e50412) (w 0x332014c4f709ea 0x199c2f685eb0c42 0x3c419d822f033e 0x2b744fd8119019e)) (q (w 0x208440384450052 0x208c3ee881912fe 0x1c52066c2f70d42 0xbd43318de103c6) (w 0x267c403897f0d86 0x1a8440d88211032 0x1a844bd8a8c81e3 0x91c1008ad2828f))) (q (q (w 0x25fc28281148293 0x288440d8819133e 0x57e44088830d42 0x1d942a781570ae5) (w 0x1c540b38a8906da 0xbe40af415783c6 0xfcc06a88831a1a 0x1f8c30f8de902bf)) (q (w 0x206c4cf86c30d82 0x24441887d1102 0x55c33485d910de 0x25fc36086c301aa) (w 0x20643f1899f100e 0x17640c7881b1042 0x2444186211102 0x21cc350887d000a)))) (q (q (q (w 0x29ac26680f081ab 0x17640c7888101aa 0x14004888310fa 0x82438a40d590de) (w 0x198433181e107e6 0x25fc50d857308fa 0x20641b787e3100e 0x63c350881b1042)) (q (w 0x1400488830bb2 0x3154058809482af 0x55c78885ff012b 0x14004887d0516) (w 0x288a0abc0d510e6 0x51c7888c21019a 0x21f443980d50bb2 0x24441815710ee))) (q (q (w 0xa2c002818f00fa 0x16c0638190819b 0x2cc29680eb016a 0x21e42d0801e80b7) (w 0x7e00488830ae2 0x35600482951105 0x354097805b10e1 0x1a8440c897f003e)) (q (w 0x3084093809510ee 0x1414589090bfe 0x2604441401f819a 0x102408d40958012) (w 0x4b424181490c16 0x7c43d809510ee 0x7e066800510fa 0x14fc1dc8ae517bd))))) (q (q (q (q (w 0x8b40208bd30226 0x256008812d0906 0x288440c82710f79 0x7c04a829d0d42) (w 0xa2c0048883019a 0x7e015886f000a 0xaa04acca51a55 0x93404140cd847a)) (q (w 0x153c0f3853c8107 0x29a206ac56b0ae6 0x7c04188810bb2 0x44e0158005019a) (w 0x44c43b8cf31455 0x934041802b1102 0x1414585d9003e 0x844390401f819a))) (q (q (w 0x77c37089b501f2 0x1dec4bf8b790572 0x1a84510881b1032 0x40415d8e4f10e2) (w 0x1b1425983fb099a 0x220451386c31a82 0x29409682f70276 0x21bc0048883019a)) (q (w 0x29407b8876814b 0x21c417c874481f3 0x29407c888105d6 0x29643780091106) (w 0x2f7401d80e710e1 0xd1425980b10232 0x24441894f145a 0x39e1268a2b10ee)))) (q (q (q (w 0x21dc07380f71101 0xa2c12680a51456 0x14437801f019a 0x106c5b788fc814b) (w 0x17c448b80f792fe 0x267c4bf86c31bc2 0x21f4350881b1032 0x21bc0048883014a)) (q (w 0x3e668984cd0996 0x21ec30881b31879 0x312c48382b90a8e 0x393c4388d8305f2) (w 0x271436b802305d6 0x29443e801f16d6 0x3e444080091106 0x25fc40d877b10de))) (q (q (w 0x3b436f40239032 0x244418877053a 0xbc4123834481db 0xa2c076812d0046) (w 0x220405280cd000a 0x8e40c897f01f2 0x1a82052c0db0dad 0x2dc01340238046)) (q (w 0x1c4c16f801a81db 0x382c5d885f50e3e 0x1f742618a851bea 0x267c68f893112fe) (w 0x20644118881130a 0x1a84073881b1042 0x28ac43b865d003e 0xb6c14580cd049a)))))))) (q (q (q (q (q (q (w 0x21bc00488830046 0x9ba00dc879000a 0x208440c893112fe 0x6c43e8c5f0d42) (w 0x21bc004888310f2 0x1b5c1238b6a8037 0xa2c07340f995a6 0x33400f802305b6)) (q (w 0xb92073c00510de 0x1c6200cc2e30032 0x1e046f08bb119f6 0x220c43b86bd0032) (w 0x25fc073887d143a 0x3e443b86a11032 0x24441801f019a 0x8c16d800510de))) (q (q (w 0x25c016802e8033 0x21dc26185b1005b 0x334145824d1456 0x1400d82db003e) (w 0xbe01180191102 0x21f400c8a6b1101 0x2f4c0204097805e 0x19a2008c0110906)) (q (w 0x187c403871502be 0x1a8407888210c42 0x63c04b84cb0d7e 0xb7400280091106) (w 0x21bc00c888105be 0x106017887d0046 0x21f400c8d0f1101 0x1400d801f005a)))) (q (q (q (w 0x4419f402d819a 0xa2c0168877025a 0x1401182db019a 0xb607685ce8023) (w 0x3c44069855b00b6 0x3c46e581d90c22 0xb6c67e81791a1a 0x267c17a898510e2)) (q (w 0x21f444186a11036 0x6c011801f031e 0x1400480191102 0x334096886f0082) (w 0x33401182db01ea 0x34aa002c28b000a 0x1914401401b89d2 0x2044580401f8ab6))) (q (q (w 0x206426482ff0602 0x1a8456e862b1442 0x21dc14e802f10fa 0x22040088873000a) (w 0x21bc00488830032 0x18a002c0cd00fa 0x374c00740118c42 0x31c05b82bb0062)) (q (w 0x156c0cc85cf0852 0x14015400f9ada 0xaec090818a800b 0xb5a00cc1c91dae) (w 0x8e34a856102d6 0x6601185810031 0x173a011c13b038d 0x34aa017c0c70ac2))))) (q (q (q (q (w 0x5d403a40418852 0x18e037835a80b7 0x25241e483c711fd 0x125a03ac25b0566) (w 0x35a443e4097856a 0x220a066c88310f6 0x39443c40e7862e 0x23da072c87b10e6)) (q (w 0x2d408540ed96a6 0xf241bf835281e3 0x256c6c140f586ce 0x2f63ed80bc81f3) (w 0x3c4085c0b30a59 0x2dc0638dcf004e 0xb205ec0db017a 0x11f4267402d9212))) (q (q (w 0x14140358ab881e3 0x1714347809c80d7 0x2e403d818d016e 0x1ee32386450062) (w 0x156c03d84150179 0x3fc018409d81b6 0x191c322807b016f 0xb240a6817080f7)) (q (w 0x2f65038c3108f2 0x18942eb80c71929 0xc417780b3039e 0x3fc0718415005a) (w 0x156c06d809d00f6 0x276071803080f7 0x25a089c13902dd 0x156c0dd4097869a)))) (q (q (q (w 0x2e407f818c8233 0x37b4443411b81b6 0x189404e818c8243 0x36c4f186cb0166) (w 0x27626e868f0236 0xf2425e8d77154d 0x124c1f680750b6e 0xad43c587f5092e)) (q (w 0x29c440d825904b6 0xbf417d854b0d52 0x15e02b8c8a80eb 0x278c2b580c119a1) (w 0x177443b411b8bb2 0x11fc0ae413990f6 0x4ee3fa87e314fa 0x15b209ec1070279))) (q (q (w 0x194249414782aa 0x51a032c78b08de 0x1920a3c54b0bc6 0x130410e4065930a) (w 0x32c41a582ec8293 0x5242368491042e 0x1e2c4bf8a570fba 0x20644118079130a)) (q (w 0x52625a84ed1036 0xbdc69581f50285 0x50e558819b09d2 0x24220abc4fb0549) (w 0x4f40c689c5015a 0x2ac484415f81fe 0xbac18486d705a6 0x1b5c0a1887a8157)))))) (q (q (q (w 0x2d5c175868f0d22 0x50e352881912fe 0x50c7278c771b05 0x20644bf80cd000a) (w 0x21f444180050d4a 0x4403480f8819b 0x1db4690890703da 0x21bc352881912fe)) (q (w 0x1403d8e4f10e2 0x2064035815680d3 0x21bc0a1c6a501f3 0x33443e800500d2) (w 0x3154347815e80d3 0x1a60348882819b 0x36c43780050285 0x13a034c88300d2))) (q (q (w 0x7ec09982b303b6 0x66c4aa80df009f 0x3c4432a8ddb046a 0x25fc40d87f510f6) (w 0x21f43528819140e 0xdac078899281bf 0x1a2412d81a50df6 0x1e3c352881b0fc6)) (w 0x1e3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6936836652629520279874186728685592),(1,17114734827),(2,1491001),(3,878288799226093659),(4,255),(5,12544200325479750901778),(7,8781713157805925949530),(8,1765480880501809182),(11,68008866511834724789567636),(12,39216992789143035910968403439920627802),(13,990907380299194458),(14,139653010489403),(15,1062978720179544154),(16,8781695141208057798856),(17,5152358509833485207996674331639961),(18,195729177509995),(20,7748791630851416315656706428756008),(21,120),(22,76473339799274549836742746),(23,1071986469458436186),(25,207270425575527),(28,229256563744792),(29,139104597409882),(30,6937351637196946413553491978207260),(31,42208120912559237030344876509653065897),(32,8670969634721139122266),(33,2877989338365145849879),(34,1139542659670933687),(35,139103053381722),(36,131957033337000),(37,14564262040),(38,8633923006042702536882),(39,945889557857431890948568473637),(41,1085491217872265369),(42,8892375605648435757214),(43,1517754858818707477),(44,12545029030144666435602),(45,828762948092846232),(46,115763207490238971651014748),(47,15034163352),(49,108208232855467527264338016),(50,126040921081871612265316382),(52,76776124679021168889872505),(53,572023676888080415),(54,1013431976714698952),(55,9371999958216127406176),(56,9335137999664214425790),(57,873798943896756375),(58,2576165633495503278307218987352105),(59,8892344075504718184600),(60,1697926885017354271),(61,9335110974218159218778),(63,1058457525413044379),(64,4686017992405652463672),(65,1139543212782067865),(66,306275562664648712),(67,1720444883825385569),(68,423388397315776541),(69,1085494518957596873),(70,1040455772226904233),(71,1040444776171102361),(72,140204713058491),(73,100617260753065),(74,594279229125681130950131654746),(75,856682920299871307842349129779),(76,8671014676764122529950),(77,69293758047160790948467864244087668764),(78,76473450488745642599792730),(79,1085495068377850032),(80,103370168168561752763523163),(81,140202766426270),(82,1139540463197847642),(83,6161757496308828241945),(84,873787398823321755),(85,9335110968168295055519),(86,87421711769690),(87,72542485994923212181602457),(88,2007231),(89,102814874558554),(90,14161297498),(91,1013432525530710106),(92,102815008776282),(93,17114652897),(94,15238780586064408551483),(95,1040442027123564713),(97,1058459174680486046),(98,7748813913771533134155704107974702),(99,129206240960602),(100,314474553374713839694651834396),(101,13909308954019358982190),(102,9335110970919288561754),(104,1085494518756270249),(105,123709890592858),(106,107598382784732876981469212),(107,195720318378057),(108,13578415989046484197455),(109,139103322218586),(111,9372026982006405406776),(112,7010587004609114661019),(113,123710025097306),(114,1053968770064703579),(115,1720514711740268635),(116,9335137998565172584635),(118,1053968764762521650),(119,106390158144079773429211160),(120,7971294019938397474480535321862178),(121,140203907596471),(122,15827788354285101195331),(123,1860202158906335278),(124,13909417055256238817335),(126,1860200507692826683),(127,123710024704090),(128,8892344074404334141530),(129,72846082657502163346112602),(130,7010591510958326423711),(131,139103053652058),(132,1040435979809530006),(133,8670816494188712140890),(134,76473450484240945675493559),(135,927844889882149018),(136,1103509467558240425),(137,10846928737761728200743),(138,945901042652929926597817360414),(140,8671010156670679965865),(141,881489781421679431542190129170),(142,8117513259417175564378),(143,1085497818096607393),(144,103370537094405236340777014),(145,945824577578204336759249272856),(151,139103053258842),(152,8892402629447505428653),(154,76473450484242045321576608),(155,207266465685601),(156,14094366437780728193115),(157,126042692117933022031593550),(158,9335110969269350408282),(159,8892402629447102455981),(160,4685981960857706684457),(163,195720250761257),(164,13909417050309443461211),(165,12618626911883964006422),(166,27716444195),(167,113813078171738),(168,12618608884295006355550),(171,1860056471199735838),(172,71335294173751263377039523),(173,1076482915011862584),(174,1630372891680661578),(176,7010587004609114628248),(178,1085496718316355740),(180,4612231012809930285093),(181,873801142919979098),(187,11437553315291949621273),(189,68727597539384),(191,563016477633126425),(192,1139543211977023657),(194,8523251547150365376687),(195,1860200507692851259),(198,999920077649428570),(201,1080992568865448047),(202,139104395952301),(203,22817611796),(205,1720444884228071486),(206,12618608897485454491670),(208,1144036914724323419),(209,9003069580890380656823),(212,188574767743067),(213,1013414382045364377),(216,53882378403862),(224,210015244656719),(230,9335061410429848117417),(235,140203907703009),(244,1085498367919579305),(253,210029673177119),(255,1085491220020011161),(261,1058472919313989790),(262,855785096552456355),(267,210015244501039),(275,72846340934462485942624432),(276,1139544862318485691),(280,22818037837),(282,8121049138),(284,139103322218685),(292,1711436585125650469),(305,229255355490339),(307,1085498367919333545),(310,16980516984),(315,628946386445522133719029514414),(329,83571004350505),(334,1835103),(338,1860056471401062430),(340,102816686727334),(349,13825990843),(350,855785096552529959),(352,777464126407284140666438107162),(355,208922913775708),(356,8120770580),(358,846777347005030560),(385,1032473126219775381472700325918),(403,17114652894),(423,12027736557651680100423),(436,123159329726664),(441,2089050),(466,831994842449487004186045874184),(488,563016481055899684),(499,9335156015711991038079),(500,8523669583),(514,1085470876840091808),(525,27717001295),(527,2576101250941131395784070798860322),(529,1085498367181136041),(531,1040435979809603753),(532,129206509461594),(535,9335151508813493272732),(548,1022595298863129988764430729307),(549,196819964190787),(594,1085496718383702182),(622,1139544862318403771),(636,1085496718316200105),(644,8892402629447505420493),(664,68726725238804),(696,572023680042541147),(700,115461271264317938299035720),(744,122608902586519),(752,23891632205),(768,123160269275327),(772,76473598080719780161757392),(781,1085468677548400800),(782,9335137992517120098464),(789,4464621025928227135520),(790,140203907621047),(810,16108044397),(846,1071983718196240547),(892,195720318304329),(902,23019331640),(905,213310356422684),(907,217708402933788),(911,213860246470686),(913,217708537167902),(918,1747412050193326098),(920,3252501),(927,3219739),(935,3252519),(939,1765480878152605755),(940,1477220814649892889),(941,3186987),(950,3383607),(957,3416379),(962,2877975834164675854366),(963,66527702081572),(964,139100771770522),(965,3416411),(966,3219787),(970,3252551),(974,3481929),(985,8120926281),(989,10403119255),(994,1013431976714698909),(1006,3514721),(1007,72544330885527005354639528),(1009,3416421),(1018,3416427),(1023,15033426015),(1027,3481969),(1029,1884259),(1035,195720318378052),(1038,572023679236948024),(1046,563016481123041336),(1057,15704498285),(1067,9335137996364337193136),(1147,66527030607922),(1150,215509513912350),(1151,2877989338365145890834),(1156,139104127639708),(1158,900829338626359447),(1163,216059135492124),(1165,1022568093936507034699261296668),(1170,1099007517198532786),(1174,139653682085999),(1176,3481959),(1194,1630365194897940522),(1195,2064629),(1200,195719647010852),(1206,1612476690000003151),(1209,139104060407987),(1215,3383679),(1218,3416405),(1222,3514709),(1223,25703686200),(1224,16980213949),(1227,1720444883154198590),(1231,3416445),(1232,140203907670206),(1241,8781695141208057634991),(1245,9335151512109880639664),(1250,139104060408012),(1254,229260658131042),(1257,210015244525630),(1260,1612358493171146790),(1265,139104396091548),(1268,1058450378654703779),(1273,139653010636968),(1283,3383639),(1296,69827109306430),(1302,1085471976418902185),(1303,227065191194718),(1308,1085495067438309552),(1311,139104597278877),(1320,8560329682332281020552),(1333,68727597834332),(1335,102266796187746),(1336,66527634587698),(1338,927842140230459543),(1340,13825990839),(1342,195720653922372),(1368,1720444884228071518),(1372,66526762172438),(1374,544988887333142548),(1375,8120746006),(1382,139654890127590),(1390,4464621025928227291209),(1394,7010609525906256240800),(1397,572023680713678942),(1402,563016481458847800),(1418,208930027315229),(1433,128651384184935),(1438,1008908579635978298),(1449,15705358435),(1458,100617260621977),(1461,139103322218668),(1471,8892402627797768020144),(1475,123156108107928),(1477,572023680512303195),(1479,69827109437537),(1489,1004407182857732255),(1493,188025011920966),(1494,1071985919434211494),(1495,1720444883153936415),(1496,1720444883153903647),(1499,9335110951675620638893),(1500,132507057873052),(1502,1004406083547447455),(1503,7010609527555859161247),(1514,1139544862318485692),(1521,127006143865001),(1523,59380809146418),(1526,8892402627248079315142),(1527,71939757146614470708412578),(1528,72846488553453821007102113),(1541,206720401211513),(1547,3763473600595984924690),(1565,572023680713711710),(1570,4686017981958144327735),(1578,139104597401825),(1583,131956831412335),(1586,195720318099492),(1595,1917027),(1608,139100838273117),(1610,13020651699),(1611,1720444884227678255),(1616,13624737991),(1625,1765463285496799278),(1639,3468267139824309649433),(1646,9335137999664885547210),(1650,229254751510547),(1654,186925365960777),(1658,100617059377302),(1661,1720444884227989583),(1663,9335137999664885350570),(1665,1139515171880190122),(1670,342307110677479452),(1671,68727597834337),(1677,66525151559702),(1687,12618626915187397836894),(1694,71335294362929935181734050),(1697,139104060407995),(1704,188022998654998),(1717,132507192090782),(1723,2804202359321729925138),(1729,8120975410),(1730,210015244632155),(1731,14094393464882962882622),(1732,66526762287160),(1739,1085494518957334697),(1773,66528037658660),(1776,1720444884227645487),(1777,7464758664006353824778966415245360),(1799,11437553315291949621286),(1822,873798943896707223),(1823,71334740861516989502914754),(1831,12483739699),(1833,102816619372694),(1843,131407411994782),(1846,8892371099299022782633),(1848,1040432131183288470),(1852,13020618931),(1871,128655343509562),(1883,1035951068121186399),(1928,139654084771951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2195186 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x12405e80210035 0x4f404a401b90e6 0x362402184e9108a 0x6c1ce838d157e) (w 0x1e540788d830a9a 0x7ec21388fd0e46 0x147c35e80b10836 0x156c503897f0aea)) (q (w 0x33473386910d1e 0x1a9440c814d01b6 0x6e62a807b10e2 0x82c53c85d10081) (w 0x5f473884270126 0x21c464b801a8043 0x20644bf80df00f6 0x6e034887d0d4a))) (q (q (w 0x8d40cd82b312a9 0x1fd443d8f1110e2 0x1a8440c897f1036 0x106145804510fa) (w 0x1f7a021c0690036 0x2c414981ab030a 0x1a44733802110b2 0x31542ad80cd0d1e)) (q (w 0x6c021828b01b6 0x25c47b401b80d2 0x2f43ca834f071a 0x85c00887850e46) (w 0x20740fd8d851756 0x25fc3c5808109f6 0x1a9440d8819140e 0x1a4135857510fa)))) (q (q (q (w 0x1a402080118036 0x1a4405880a08043 0xa2c3508819140e 0x6c008802118aa) (w 0x13a008c88300d2 0x8d40cd895501b2 0x21ec32a88791bb6 0x201c498897f140e)) (q (w 0x206c41088190fea 0x440c9887d0d42 0x1ac181401b9106 0x21bc4ec896d0896) (w 0x24c443c880b18be 0x206c40c8a071042 0x8643e80050d4e 0xa5c0e7818902c1))) (q (q (w 0x11468189e90532 0x10617583050f12 0x202c07380f111ed 0x1a8440c814d12fe) (w 0x281c0e081fb11fa 0x1a8440c897f192e 0x2c415e89d88087 0x10c145869110f2)) (q (w 0x2084498851f0d7a 0x104438887d0d42 0x440108c550d22 0x107a008c8830036) (w 0x4cc10781db0566 0x66c5588955046a 0x18546ed8a7d02ba 0x21643ac88728037))))) (q (q (q (q (w 0x2ac0614021908a 0xaec5db8d0316d6 0x2162020cc550d22 0xaec68140438526) (w 0x31c21485cb192a 0xbac36c842f023a 0x91c0ac8018808b 0x41c48480270392)) (q (w 0x2d200cc2eb025e 0xbac022842f0216 0x4742148030808b 0x1a3c48481cd0156) (w 0x1b5c00c80450d22 0xa9200cc2eb0032 0x21bc022c97f1762 0x44350881910ee))) (q (q (w 0x12400887fe8093 0x13e25a84488093 0x3542034c01110ed 0x24345f7407b81f6) (w 0x165421381091942 0x1b7c371861105ee 0x4642ad8be302fa 0x16e278829700b6)) (q (w 0xbac12f804f0031 0x360c08989d88103 0x1c8c3a788791016 0x33ec4388c97175e) (w 0x63c410893104d6 0x21dc040897f00b6 0x4402486a11032 0x173c21d813c80b7)))) (q (q (q (w 0xc448480270ac2 0x2e4059816b016a 0x73c03f804f0103 0x97c4f48bb71a06) (w 0x21c417583050f12 0x12402d801d10ee 0x13e00886a11032 0x1e3443d81390275)) (q (w 0x325c5d788fd00b7 0x206c5f18cfb10e2 0x256350881912fe 0xb34572820d03a9) (w 0x1e2412f8b871a06 0x25e14b82eb060a 0x206c438805b0ead 0x25404b8d8719f6))) (q (q (w 0x25fc027804910ee 0x16e00886a11032 0x6cc788895510f5 0x21c4182825f1a06) (w 0x1fd4027805b003a 0x4402486a11036 0x73c03f8080809f 0x97c4f48bb71a06)) (q (w 0x16e17583050f12 0x20643c28a0700f5 0x1a84310861f1442 0xaac02d8b8b09da) (w 0x124034887104d6 0x2bac077800080b7 0x325c5d78cfb09e2 0x208c4bf8a070fba)))))) (q (q (q (q (q (w 0x1f413586a11032 0x13c024806900b6 0x228459e8c3a8003 0x2e3c034405b97c6) (w 0x4402d80010326 0x52a02dc0010092 0x2d41b1836514fa 0xe4c0a787e3140e)) (q (w 0x206c40c855d000e 0x1840c186a11c7a 0x394c1548b65024e 0x1e2412f80af011e) (w 0x1e14c801105d6 0x1c03dc193171d 0x13c024805b10e2 0x48a003c0690002))) (q (q (w 0xa43158add019e 0x109c05f8579088a 0x2084403818f05ee 0x274c350881912fe) (w 0x1f4350881912fe 0x44003801d00f6 0x1a4000804f0092 0x1e1828d028003)) (q (w 0x24441800110f9 0x18c42fc81e88003 0x4d405689e28023 0x7609280db031a) (w 0xa617582bb0681 0x18144f18047147d 0xc3c1a140478076 0x11543414049824a)))) (q (q (q (w 0x24c0248d6b0062 0x1a442fc824d052e 0xbac026404f98aa 0x21dc2b88878809b) (w 0x1a9c0a4887680b7 0x2e2c43b4069800a 0x20627d81b080f7 0x220a047c0010055)) (q (w 0xbe466740958012 0x4b40118052812f 0x14e5c788768047 0xac047804f00f5) (w 0xbac1828a2c80f7 0xbc40e940a1852e 0x1a542b18bd50126 0xda466e8cff0d1a))) (q (q (w 0x284126868304ce 0x412027c04f0bf2 0xc3c01d83430d22 0x13c3088d6b00f6) (w 0x23c14b824d0bf2 0x180c04f86d08077 0xaa027c9bb1322 0x39b443c407b80a6)) (q (w 0x27e023868d0d22 0x9342cd8111009d 0x2ccc029404f852e 0x15c40374053813e) (w 0x14c02786db00f6 0x1be047802b0076 0x20c4cb805f00b9 0x33d4516827705ee))))) (q (q (q (q (w 0x169c42b80611322 0x1ecc0d488af033a 0x1bc4648eb7096a 0xac36d824d00a6) (w 0x23c027803b052e 0x1154071806c80a7 0x11c34880930062 0xa5c024818101b6)) (q (w 0x14c0c080e5049a 0xee01d808f009e 0xec01580330d41 0xac32e80690032) (w 0x6604785b50076 0x3341798d6b0059 0x17e406d80a5032a 0x32a016cc550d1a))) (q (q (w 0x21c4707816d09f6 0x20643b680051c9e 0x115431a86088067 0x48401980411a86) (w 0x1a9c40c8a07005a 0xac00c818118aa 0xec04780050bf2 0x46047801110f2)) (q (w 0x18c27880871a5d 0x43a00cc5750db6 0x1b2408e80b31472 0x1a3c126803f13c6) (w 0xb617580470d22 0x273401685a70031 0x2064498897f140e 0x14352881b1042)))) (q (q (q (w 0xac01d86db011e 0x66008857516a6 0x642ba805b0055 0x2064517858c8033) (w 0x13c46c486a506fa 0x166c346800510ee 0xec00c804710f2 0xc200cc08f0056)) (q (w 0xbac01482bb177e 0x223c62288a08053 0x393c00884fb14e2 0xec002802b0032) (w 0x31439f80f6805b 0x206c40c821700ca 0x1a9440e8079131e 0xaac43b84fb096a))) (q (q (w 0xac0028019005a 0x3fc00e40198076 0x166c6cb82270062 0x1a34347804b01da) (w 0x36c02380051c9e 0x8c0c0802b049a 0x23c36d803b0032 0x25c428401d8022)) (q (w 0x1474f854b111e 0x8c0158a6f1c9e 0x23c00c86db0076 0x4600e84fb0022) (w 0x1a44175809d0149 0x1c340a8401d89ba 0x89a016c4fb000a 0x365c07480290d92))))))) (q (q (q (q (q (q (w 0x1a44346824d0b36 0x12c00e802d09ba 0x640c080230022 0x23c36d802b0076) (w 0x6600188828023 0x3cc1888ba30145 0x23c12682971106 0x4444140238022)) (q (w 0x268406886008053 0x24472780ed064e 0x64002802b0052 0x6604780110046) (w 0x64008862d1105 0x75c4414023811e 0x393c076802a8053 0xa444180910176))) (q (q (w 0x23c00c8011000a 0x664f980118046 0x5946b58d3d01c1 0x1fc34680dd19ba) (w 0x1c1148d4313d2 0xbac182878904be 0x4400185f90032 0x2400c4003811e)) (q (w 0x51412581d48047 0x2e1c14484050682 0x1c02682990f76 0xbac182878904be) (w 0xe04780030046 0x98c01b83c911fd 0x314249849100f2 0x206c3c584b5157a)))) (q (q (q (w 0x1b7c3138217132e 0x13b4352881912fe 0x432e8149000a 0x6415580050d4a) (w 0x2444188770006 0x21bc14e80448003 0x21dc00286a51032 0x41b988830006)) (q (w 0x324423640018056 0x261443980d706de 0x10c354881b0fc6 0x682001c2eb0022) (w 0x24b4038808b177a 0x1a4434682eb0c22 0x20644bf8d8509ba 0xc18286db0d52))) (q (q (w 0x21ec43780110086 0xe9402b84708007 0x21cc2f0836f001a 0x1f8c4c2879d028e) (w 0x10c354881b1042 0x1d437140078022 0xf9c19a854109d2 0x1aa440c897f0002)) (q (w 0x2c25986d70da2 0x29c40a6825b0236 0x1f8c4c2814710e2 0x152c354881b1032) (w 0x147c003800108ba 0x44021865d0002 0x21ec42280010006 0x35da001c01110b2))))) (q (q (q (q (w 0x258423680f5097a 0x7fc12d887306de 0xa642f0861d14e2 0x152c096886f10e2) (w 0x206c4c287e31046 0x38fa003c0010d52 0x46c6bb89c5068e 0x152c0a385e10ade)) (q (w 0x11c407e872c8017 0x1f843f4898d01ea 0x11542a084330016 0x96412d8b650062) (w 0x152c096807d04a2 0x2e1b7800103fe 0x25cc09a810d0505 0x2f9c04085d900c2))) (q (q (w 0xdbc27d80890016 0x187443881ff10e6 0x1c14580050c36 0x4001812d0a96) (w 0xa641f3400790f6 0xc00384dd10de 0xe00888590002 0x1400880f91815)) (q (w 0xe04a800304d6 0x116c341815b0269 0x1e4e28333066a 0x246a005c0db014a) (w 0x15b4060836b02a6 0x2c2ec89e3102e 0x20643f181470bc2 0x21c41f386a31036)))) (q (q (q (w 0x152c0238001003a 0xa2c1f3400b90f6 0xc023800b0033 0x4442c80950002) (w 0x1c36b40038056 0x92c5f88340800f 0x2c4003823916d6 0x9b462a85f907ce)) (q (w 0x1e00180950002 0x315400380191105 0x23c000800303ae 0x34340c388168003) (w 0x20640b487e30e26 0x5ec41683d11036 0x211402186a902fe 0x152001c0011102))) (q (q (w 0xa5c21180490b12 0x1664126817d011a 0x21ec4218002800f 0xe000888118ee) (w 0x166c5284007800e 0x1c00a8003049a 0x429888808007 0x3fc19980eb00a2)) (q (w 0xf0408b82830a56 0xde40548073024a 0x2642ec8bb91cf2 0x19f453c838f0306) (w 0x129428489b30d0a 0x166422e808b17da 0x13e400986310ab6 0x2eb46bb80a6800f)))))) (q (q (q (q (q (w 0xdbc1be837f010a 0x84676800d162a 0x10c422887310b2 0x206c4cf89851102) (w 0x435088210f3a 0xc27c8631000e 0x305c2e040038056 0x1fd468686f903ba)) (q (w 0x94c12b82550fc6 0x1a9447b8d1b1036 0x19c0bd817f105a 0x21ec422886f1086) (w 0x4002888118ee 0x3c08f8076800f 0x156c318813f01a6 0x13a43b6817710e2))) (q (q (w 0x1ac55c881902ae 0x211443780670d4a 0xc00380051106 0x40405b40038aea) (w 0x9c069812b0f8a 0x2dfc2848131048a 0x18c42ad859908ba 0xe001802a800f)) (q (w 0x22044218c770df1 0x24001400b8002 0x21cc25981fe8007 0x1f8c4cf800b058e) (w 0x1a8400088811036 0x2d4492400b8006 0xe3c0c18e79001b 0x156c2cc8bed094a)))) (q (q (q (w 0x1a74006400f8c62 0x7c01783951cf2 0x2b41028102801b 0xb6c0aa80eb0192) (w 0x2ee436185730252 0x144259800d0bb2 0x21cc1b782c90f66 0x44408631001e)) (q (w 0x1cc46728058801b 0x464c28717007a 0x442fa81550ae5 0x21bc003887306de) (w 0x1f401c87e3001a 0x7ec4cf8b150eda 0x8c4441897f140e 0x360008881130a))) (q (q (w 0x12cc00b810114e9 0x186c16487b300a2 0x14007812d10e6 0xe442c800d0516) (w 0x36000807d1102 0x442fa80d50d85 0x21bc003887306de 0x340c784f9000a)) (q (w 0x1f8c58a81fb0462 0x220c01c899f130a 0x1db44bf807d1102 0x206c40c8001140e) (w 0x2c00189570d42 0x7ec06440038002 0x1a9440c8a0712fe 0xac0048002800f))))) (q (q (q (q (w 0x17d412487868007 0x281c58a81fb0136 0x26144cf893112fe 0xfa440d88211032) (w 0x21e400088810d42 0xac00480031106 0x2409b88828007 0x21dc35080011102)) (q (w 0x2d2001c02b0006 0x21c418281a313d2 0x21ec20d81fb022a 0x281c4bf88810036) (w 0x12ec4ab800b8002 0x1f8c3fa881915ea 0x206c4cf86c305b6 0xc43e85e90d46))) (q (q (w 0x378a006c0011102 0x1c38f81e30f56 0x2084403806b0836 0x378440d899f0d86) (w 0x21bc351881912fe 0x2bd426584cd001a 0xc43e85e90a3e 0x1e000839d1102)) (q (w 0x1fd436182db0015 0x206c40c87e3133e 0x17a453586a10976 0x1c00280011102) (w 0x4001887d12ae 0x2afc65982c0800b 0xdc01a81bf08f2 0x34346bb875b0282)))) (q (q (w 0x79c06a89170e26 0x3194361854f0a9a 0x281c01286f9032e 0x1f8c4c2899f0ef6) (w 0x206c40c84cb099a 0x21cc350836f14d6 0x220c43e85e9000a 0x40018acd1102)) (w 0x343c43e40058012 0x14000888110ee 0x2b0006 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  intro h26 h32 h42 h43 h44 h50 h52 h58 h59 h61 h64 h90 h96 h107 h114 h123 h125 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2195186 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1103 70),(R u70 Z1940 70),Z2788⟩,⟨⟨Z529,(R (R Z4061 u26 26) u90 90),Z529,Z529⟩,(R Z1370 u123 123),Z2266,Z2908⟩,⟨Z709,Z1553,Z2398,Z3323⟩,⟨Z937,Z1749,(R (R Z2619 u52 52) u59 59),Z3602⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3862,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R u7 Z1974 7),Z2815⟩,⟨⟨Z590,Z4085,Z590,Z590⟩,Z1411,Z2311,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u96 Z771 96),Z1578,Z2437,Z3384⟩,⟨Z985,(R (R Z1823 u44 44) u52 52),Z2683,Z3661⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3885,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u96 Z1194 96),Z2019,Z2841⟩,⟨⟨Z633,Z4136,Z633,Z633⟩,(R Z1454 u61 61),(R u42 Z2340 42),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z826 65),(R (R u96 Z1637 96) u128 128),(R Z2485 u128 128),Z3446⟩,⟨Z1032,Z1851,(R Z2725 u61 61),Z3719⟩⟩,⟨⟨⟨Z474,Z4040,Z474,Z474⟩,(R u121 Z1257 121),(R Z2060 u72 72),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4159,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1502 u26 26) u32 32),(R Z2377 u106 106),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u65 Z1684 65),(R u121 Z2531 121),Z3531⟩,⟨(R u6 Z1069 6),Z1895,(R u50 Z2759 50),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1118 7),(R u70 Z1947 70),(R Z2801 u114 114)⟩,⟨⟨(R Z553 u44 44),Z4068,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1374 u123 123),(R (R Z2271 u106 106) u107 107),(R u57 Z2927 57)⟩,⟨(R u71 Z721 71),(R u96 Z1563 96),Z2411,Z3333⟩,⟨(R Z947 u67 67),(R u43 Z1760 43),Z2632,Z3613⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3868,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1155 71),(R u71 Z1988 71),Z2821⟩,⟨⟨Z607,Z4089,Z607,Z607⟩,Z1421,(R Z2323 u125 125),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨Z778,(R u96 Z1615 96),(R (R Z2461 u44 44) u64 64),Z3390⟩,⟨Z998,Z1829,Z2693,Z3670⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4018,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1202,(R Z2034 u8 8),Z2846⟩,⟨⟨(R u6 Z642 6),Z4141,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1462,Z2345,Z3201⟩,⟨(R u65 Z834 65),(R u1 Z1644 1),(R u57 (R u50 Z2490 50) 57),Z3488⟩,⟨Z1039,Z1869,Z2733,Z3735⟩⟩,⟨⟨⟨(R u43 Z490 43),Z4045,(R u43 Z490 43),(R u43 Z490 43)⟩,(R Z1263 u90 90),(R u121 Z2109 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4163,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1510 96),Z2382,Z3257⟩,⟨Z907,(R u42 Z1698 42),(R u50 Z2548 50),Z3555⟩,⟨(R u6 Z1076 6),(R u6 Z1909 6),(R u50 Z2764 50),Z3782⟩⟩⟩,⟨⟨⟨⟨Z187,Z3839,Z187,Z187⟩,(R u7 Z1126 7),Z1952,Z2806⟩,⟨⟨Z569,Z4073,Z569,Z569⟩,Z1385,(R (R Z2297 u41 41) u61 61),(R u121 Z2934 121)⟩,⟨(R u71 Z729 71),(R u96 Z1567 96),Z2422,Z3353⟩,⟨Z952,Z1778,(R Z2644 u123 123),Z3642⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3876,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1164,(R u71 Z1997 71),Z2833⟩,⟨⟨Z613,Z4108,Z613,Z613⟩,Z1434,(R Z2328 u125 125),Z3098⟩,⟨(R u1 Z795 1),(R u96 Z1621 96),Z2470,Z3415⟩,⟨Z1003,Z1837,(R Z2697 u114 114),Z3707⟩⟩,⟨⟨⟨Z421,Z4027,Z421,Z421⟩,Z1216,Z2042,Z2853⟩,⟨⟨(R u6 Z650 6),Z4145,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1476 u125 125),Z2357,(R (R Z3205 u125 125) u128 128)⟩,⟨Z845,(R u1 Z1659 1),(R u57 Z2499 57),Z3505⟩,⟨Z1048,Z1880,(R Z2748 u125 125),Z3749⟩⟩,⟨⟨⟨Z506,(R (R Z4049 u26 26) u90 90),Z506,Z506⟩,Z1328,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z2892⟩,⟨⟨(R u7 Z694 7),Z4167,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1522 96),(R u43 Z2388 43),(R (R Z3261 u125 125) u128 128)⟩,⟨(R Z924 u3 3),(R u50 (R u42 Z1710 42) 50),(R (R u50 Z2566 50) u58 58),Z3575⟩,⟨(R u70 Z1089 70),(R u6 Z1918 6),Z2768,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3858,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1139 71),(R u7 Z1967 7),Z2811⟩,⟨⟨Z578,Z4078,Z578,Z578⟩,(R u96 Z1407 96),Z2304,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨Z739,Z1572,(R Z2431 u107 107),Z3376⟩,⟨(R Z975 u52 52),(R (R Z1797 u67 67) u107 107),Z2679,Z3652⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3881,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1187 u8 8) u32 32),(R u71 Z2003 71),Z2837⟩,⟨⟨Z622,Z4112,Z622,Z622⟩,(R Z1450 u61 61),Z2333,(R Z3102 u123 123)⟩,⟨(R u1 Z806 1),(R u96 Z1630 96),Z2479,Z3437⟩,⟨Z1019,Z1846,Z2706,Z3713⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),(R (R Z4032 u26 26) u90 90),(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u57 Z1234 57),Z2049,Z2857⟩,⟨⟨(R u70 Z664 70),Z4155,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1480 u125 125),Z2365,(R Z3209 u125 125)⟩,⟨Z872,(R u65 Z1675 65),(R u57 Z2506 57),Z3512⟩,⟨Z1057,Z1886,Z2753,Z3760⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u107 107),(R (R Z4057 u26 26) u90 90),(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R Z1345 u59 59),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z2901⟩,⟨(R u7 Z701 7),Z1547,(R u43 Z2393 43),Z3318⟩,⟨Z929,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2613,Z3582⟩,⟨(R u70 Z1097 70),(R u6 Z1924 6),Z2781,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3827,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1105,(R u70 Z1941 70),Z2793⟩,⟨⟨Z539,(R (R Z4062 u26 26) u90 90),Z539,Z539⟩,(R Z1371 u123 123),Z2267,(R Z2909 u128 128)⟩,⟨(R u71 Z714 71),(R Z1555 u32 32),(R u43 Z2399 43),Z3327⟩,⟨Z939,(R u43 Z1751 43),Z2624,Z3603⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3863,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),(R u7 Z1976 7),Z2817⟩,⟨⟨Z596,Z4086,Z596,Z596⟩,(R u96 Z1418 96),Z2315,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z772,Z1579,(R (R Z2456 u44 44) u64 64),Z3385⟩,⟨Z990,(R (R Z1824 u44 44) u52 52),Z2690,Z3663⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4015,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1196,Z2025,Z2843⟩,⟨⟨(R u6 Z635 6),Z4137,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1456,(R u42 Z2341 42),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z828 65),(R (R u96 Z1638 96) u128 128),(R Z2486 u128 128),Z3465⟩,⟨Z1034,Z1852,(R Z2726 u61 61),Z3721⟩⟩,⟨⟨⟨(R u43 Z478 43),Z4042,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u121 Z1258 121),(R Z2061 u72 72),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4160,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1503 u26 26) u32 32),(R Z2378 u106 106),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z898,Z1687,(R u121 Z2532 121),Z3545⟩,⟨(R u6 Z1071 6),(R Z1900 u69 69),(R u50 Z2760 50),Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3833,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1120 7),(R u70 Z1949 70),(R Z2802 u114 114)⟩,⟨⟨Z560,Z4069,Z560,Z560⟩,Z1375,(R (R Z2272 u106 106) u107 107),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨(R u71 Z723 71),(R u96 Z1564 96),Z2412,Z3335⟩,⟨(R Z949 u67 67),(R u43 Z1763 43),Z2639,Z3620⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3873,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u71 Z1991 71),Z2823⟩,⟨⟨Z609,Z4104,Z609,Z609⟩,Z1428,(R Z2325 u125 125),Z3092⟩,⟨(R u96 Z781 96),(R u96 Z1616 96),Z2462,Z3410⟩,⟨Z999,Z1830,(R Z2694 u114 114),Z3689⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4020,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u96 Z1204 96),(R Z2035 u8 8),Z2847⟩,⟨⟨(R u6 Z644 6),Z4142,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1465,(R u42 Z2346 42),Z3202⟩,⟨(R u65 Z835 65),(R u1 Z1647 1),(R u57 (R u50 Z2493 50) 57),Z3489⟩,⟨Z1041,(R Z1874 u5 5),Z2736,Z3737⟩⟩,⟨⟨⟨(R u43 Z493 43),Z4046,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1322,(R (R Z2112 u106 106) u107 107),Z2886⟩,⟨⟨Z682,Z4164,Z682,Z682⟩,(R u96 Z1511 96),(R u43 Z2383 43),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z913,(R u50 (R u42 Z1701 42) 50),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3559⟩,⟨(R u6 Z1077 6),(R u6 Z1912 6),(R u50 Z2765 50),Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3840,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),Z1958,Z2807⟩,⟨⟨Z571,Z4074,Z571,Z571⟩,Z1395,(R (R Z2299 u41 41) u61 61),(R u121 Z2942 121)⟩,⟨(R u71 Z730 71),(R u96 Z1569 96),Z2424,Z3372⟩,⟨Z953,Z1784,(R Z2645 u123 123),Z3644⟩⟩,⟨⟨⟨Z368,Z3877,Z368,Z368⟩,Z1170,(R u71 Z1999 71),Z2834⟩,⟨⟨Z616,Z4109,Z616,Z616⟩,Z1439,Z2329,(R (R Z3099 u123 123) u128 128)⟩,⟨(R u1 Z798 1),(R u96 Z1624 96),Z2472,Z3417⟩,⟨Z1004,Z1839,(R Z2699 u114 114),Z3708⟩⟩,⟨⟨⟨(R u42 Z425 42),Z4028,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u57 Z1229 57),Z2043,Z2854⟩,⟨⟨(R u6 Z651 6),Z4146,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1477 u125 125),Z2358,(R (R Z3206 u125 125) u128 128)⟩,⟨(R u50 Z849 50),(R Z1661 u41 41),(R u57 Z2502 57),Z3506⟩,⟨(R Z1051 u69 69),Z1881,(R Z2750 u125 125),Z3756⟩⟩,⟨⟨⟨Z512,(R (R Z4051 u26 26) u90 90),Z512,Z512⟩,Z1334,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z2895⟩,⟨(R u7 Z695 7),(R u96 Z1523 96),(R u43 Z2389 43),(R (R Z3262 u123 123) u128 128)⟩,⟨Z925,Z1720,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3577⟩,⟨(R u70 Z1091 70),(R u6 Z1920 6),(R u50 Z2770 50),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3859,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1142 71),(R u7 Z1968 7),Z2812⟩,⟨⟨Z579,Z4081,Z579,Z579⟩,(R u96 Z1408 96),Z2306,(R u121 Z2973 121)⟩,⟨Z752,Z1573,(R Z2433 u107 107),Z3378⟩,⟨(R Z977 u52 52),(R (R Z1798 u67 67) u107 107),Z2680,Z3653⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3882,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1189 u8 8) u32 32),(R u71 Z2004 71),Z2838⟩,⟨⟨Z625,Z4132,Z625,Z625⟩,(R Z1451 u61 61),(R u42 Z2335 42),(R (R Z3103 u123 123) u128 128)⟩,⟨(R u1 Z809 1),(R u96 Z1634 96),(R Z2482 u128 128),Z3439⟩,⟨Z1022,Z1847,Z2712,Z3715⟩⟩,⟨⟨⟨Z448,Z4033,Z448,Z448⟩,(R u57 Z1235 57),Z2051,Z2858⟩,⟨⟨(R u70 Z667 70),Z4156,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,Z2369,Z3211⟩,⟨(R (R Z892 u66 66) u90 90),(R u65 Z1676 65),(R u121 Z2525 121),Z3517⟩,⟨(R u6 Z1063 6),Z1889,(R u50 Z2754 50),Z3761⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u107 107),(R (R Z4058 u26 26) u90 90),(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R Z1346 u59 59),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z2904⟩,⟨(R u7 Z703 7),Z1549,(R u43 Z2394 43),Z3319⟩,⟨Z931,(R (R (R Z1745 u66 66) u106 106) u114 114),(R (R Z2615 u52 52) u59 59),Z3591⟩,⟨(R u70 Z1099 70),(R u6 Z1925 6),Z2782,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1110,(R u70 Z1944 70),Z2794⟩,⟨⟨(R Z551 u44 44),Z4063,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1372 u123 123),Z2268,(R Z2910 u128 128)⟩,⟨(R u71 Z717 71),(R u96 Z1561 96),(R u43 Z2401 43),Z3328⟩,⟨Z942,Z1752,Z2626,Z3610⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3864,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),(R u7 Z1977 7),Z2819⟩,⟨⟨Z599,Z4087,Z599,Z599⟩,(R u96 Z1419 96),Z2317,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u96 Z775 96),Z1586,(R (R Z2458 u44 44) u64 64),Z3386⟩,⟨Z994,(R (R Z1825 u44 44) u52 52),Z2691,Z3665⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4016 u26 26) u90 90),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u96 Z1198 96),Z2028,Z2844⟩,⟨⟨(R u6 Z638 6),Z4138,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1457,(R u42 Z2342 42),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z830 65),(R (R u96 Z1639 96) u128 128),(R Z2487 u128 128),Z3469⟩,⟨Z1035,Z1860,Z2729,Z3722⟩⟩,⟨⟨⟨(R u43 Z481 43),Z4043,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u121 Z1260 121),(R Z2062 u72 72),(R Z2883 u64 64)⟩,⟨⟨(R u70 Z676 70),Z4161,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1504 u26 26) u32 32),(R Z2380 u106 106),(R (R Z3236 u59 59) u64 64)⟩,⟨Z902,Z1693,(R Z2537 u114 114),Z3546⟩,⟨(R u6 Z1073 6),(R Z1901 u69 69),Z2761,Z3778⟩⟩⟩,⟨⟨⟨⟨Z161,Z3835,Z161,Z161⟩,(R u7 Z1122 7),(R u70 Z1950 70),(R Z2804 u114 114)⟩,⟨⟨Z562,Z4071,Z562,Z562⟩,Z1383,(R (R Z2273 u106 106) u107 107),(R u121 Z2932 121)⟩,⟨(R u71 Z726 71),(R u96 Z1565 96),Z2416,Z3337⟩,⟨(R Z950 u67 67),(R Z1769 u3 3),(R Z2641 u123 123),Z3621⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3874,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R u71 Z1993 71),Z2824⟩,⟨⟨Z610,Z4105,Z610,Z610⟩,Z1429,(R Z2326 u125 125),Z3093⟩,⟨(R u96 Z784 96),(R u96 Z1618 96),Z2465,Z3412⟩,⟨Z1001,Z1832,(R Z2695 u114 114),Z3690⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4023,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u96 Z1207 96),Z2038,Z2849⟩,⟨⟨(R u6 Z647 6),Z4143,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1466,(R u42 Z2348 42),Z3203⟩,⟨(R u65 Z837 65),(R u1 Z1653 1),(R u57 (R u50 Z2496 50) 57),Z3491⟩,⟨Z1043,(R Z1875 u5 5),Z2742,Z3739⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4047,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1325,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z2889⟩,⟨⟨Z686,Z4165,Z686,Z686⟩,Z1516,Z2385,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z916,(R u50 Z1705 50),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3572⟩,⟨Z1079,(R u6 Z1914 6),(R u50 Z2766 50),Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3841,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1129 7),(R u7 Z1962 7),Z2808⟩,⟨⟨Z574,Z4075,Z574,Z574⟩,(R (R Z1398 u26 26) u32 32),(R (R Z2301 u41 41) u61 61),(R u121 Z2943 121)⟩,⟨(R u71 Z732 71),(R u96 Z1570 96),(R Z2429 u107 107),Z3373⟩,⟨Z962,(R (R Z1794 u67 67) u107 107),(R Z2646 u123 123),Z3645⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3878,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1176,(R u71 Z2000 71),Z2835⟩,⟨⟨Z618,Z4110,Z618,Z618⟩,Z1440,(R u42 Z2330 42),(R (R Z3100 u123 123) u128 128)⟩,⟨(R u1 Z800 1),(R u96 Z1625 96),Z2474,Z3424⟩,⟨Z1009,Z1841,Z2700,Z3710⟩⟩,⟨⟨⟨(R u42 Z428 42),Z4030,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u57 Z1231 57),Z2045,Z2855⟩,⟨⟨(R u6 Z653 6),Z4153,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1478 u125 125),Z2359,(R (R Z3207 u125 125) u128 128)⟩,⟨(R u50 Z858 50),(R u65 Z1670 65),(R u57 Z2503 57),Z3509⟩,⟨(R Z1053 u69 69),Z1883,(R Z2751 u125 125),Z3758⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u107 107),(R (R Z4054 u26 26) u90 90),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1336,(R (R (R u42 Z2143 42) u44 44) u58 58),Z2897⟩,⟨(R u7 Z697 7),(R Z1532 u90 90),Z2390,(R (R Z3263 u123 123) u125 125)⟩,⟨Z926,(R (R Z1742 u66 66) u114 114),Z2594,Z3578⟩,⟨(R u70 Z1093 70),(R u6 Z1921 6),(R u50 Z2771 50),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3860,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1144 71),(R u7 Z1971 7),Z2813⟩,⟨⟨Z580,Z4082,Z580,Z580⟩,Z1409,Z2307,(R (R (R Z2998 u90 90) u106 106) u114 114)⟩,⟨(R (R Z760 u8 8) u32 32),Z1575,(R Z2434 u107 107),Z3380⟩,⟨Z978,Z1799,Z2681,Z3656⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3883,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u96 Z1191 96),Z2005,Z2839⟩,⟨⟨(R Z627 u69 69),Z4134,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1452 u61 61),(R u42 Z2336 42),Z3158⟩,⟨(R u65 Z821 65),(R (R u96 Z1635 96) u128 128),Z2483,Z3441⟩,⟨(R Z1025 u5 5),Z1848,(R Z2721 u61 61),Z3716⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z4034,(R (R (R Z472 u66 66) u90 90) u106 106),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,(R Z1237 u26 26),Z2054,Z2859⟩,⟨⟨(R u70 Z668 70),Z4157,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1490,Z2371,Z3231⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u65 Z1679 65),(R u121 Z2528 121),Z3519⟩,⟨(R u6 Z1065 6),Z1890,Z2755,Z3762⟩⟩,⟨⟨⟨Z527,(R (R Z4059 u26 26) u90 90),Z527,Z527⟩,(R Z1348 u59 59),(R (R (R u43 Z2195 43) u44 44) u59 59),(R Z2906 u128 128)⟩,⟨(R u7 Z704 7),Z1550,(R u43 Z2395 43),Z3320⟩,⟨Z933,Z1746,(R (R Z2616 u52 52) u59 59),Z3593⟩,⟨(R u70 Z1100 70),(R u70 Z1935 70),Z2783,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1116 7),(R u70 Z1946 70),(R Z2800 u114 114)⟩,⟨⟨(R Z552 u44 44),Z4065,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1373 u123 123),Z2269,(R Z2911 u128 128)⟩,⟨(R u71 Z720 71),(R u96 Z1562 96),Z2410,Z3331⟩,⟨(R Z945 u67 67),(R u43 Z1754 43),Z2627,Z3611⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3866,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1153 71),(R u7 Z1978 7),Z2820⟩,⟨⟨(R Z601 u5 5),Z4088,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1420 96),Z2320,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u96 Z777 96),(R u96 Z1614 96),(R (R Z2460 u44 44) u64 64),Z3388⟩,⟨Z996,Z1828,Z2692,Z3668⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4017,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u96 Z1200 96),(R Z2033 u8 8),Z2845⟩,⟨⟨(R u6 Z641 6),Z4139,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1460,Z2343,(R (R Z3183 u58 58) u61 61)⟩,⟨(R u65 Z832 65),Z1640,Z2488,Z3472⟩,⟨Z1037,Z1866,Z2730,Z3733⟩⟩,⟨⟨⟨(R u43 Z484 43),Z4044,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u121 Z1261 121),(R u121 Z2107 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4162,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1509 96),(R Z2381 u106 106),(R (R Z3237 u59 59) u61 61)⟩,⟨Z905,(R u42 Z1695 42),(R u50 Z2547 50),Z3550⟩,⟨(R u6 Z1074 6),Z1905,Z2762,Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3837,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1124 7),(R u70 Z1951 70),(R Z2805 u114 114)⟩,⟨⟨Z563,Z4072,Z563,Z563⟩,Z1384,Z2276,(R u121 Z2933 121)⟩,⟨(R u71 Z727 71),(R u96 Z1566 96),Z2418,Z3341⟩,⟨Z951,Z1775,(R Z2642 u123 123),Z3629⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3875,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,(R u71 Z1994 71),Z2829⟩,⟨⟨Z612,Z4107,Z612,Z612⟩,Z1433,(R Z2327 u125 125),Z3094⟩,⟨(R Z787 u72 72),(R u96 Z1619 96),Z2468,Z3413⟩,⟨Z1002,Z1834,(R Z2696 u114 114),Z3696⟩⟩,⟨⟨⟨Z417,Z4026,Z417,Z417⟩,(R Z1212 u72 72),Z2039,Z2850⟩,⟨⟨(R u6 Z648 6),Z4144,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1468,Z2353,Z3204⟩,⟨Z840,(R u1 Z1656 1),(R u57 (R u50 Z2497 50) 57),Z3501⟩,⟨Z1045,(R Z1876 u5 5),(R Z2747 u125 125),Z3743⟩⟩,⟨⟨⟨Z503,(R (R Z4048 u26 26) u90 90),Z503,Z503⟩,Z1327,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z2891⟩,⟨⟨(R u7 Z691 7),Z4166,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1517,(R u43 Z2387 43),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R Z919 u3 3),(R u50 (R u42 Z1707 42) 50),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3574⟩,⟨(R u70 Z1086 70),(R u6 Z1915 6),Z2767,Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3854,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1130 7),(R u7 Z1965 7),Z2810⟩,⟨⟨Z576,Z4076,Z576,Z576⟩,(R u96 Z1406 96),(R (R Z2302 u41 41) u61 61),(R u121 Z2944 121)⟩,⟨Z735,Z1571,(R Z2430 u107 107),Z3375⟩,⟨(R Z973 u52 52),(R (R Z1796 u67 67) u107 107),Z2678,Z3651⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3880,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1184 u8 8) u32 32),(R u71 Z2002 71),Z2836⟩,⟨⟨Z619,Z4111,Z619,Z619⟩,Z1445,Z2332,(R (R Z3101 u123 123) u128 128)⟩,⟨(R u1 Z804 1),(R u96 Z1627 96),Z2476,Z3427⟩,⟨Z1013,Z1842,Z2703,Z3712⟩⟩,⟨⟨⟨(R u42 Z434 42),Z4031,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u57 Z1232 57),Z2048,Z2856⟩,⟨⟨(R u70 Z661 70),Z4154,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1479 u125 125),Z2363,(R (R Z3208 u125 125) u128 128)⟩,⟨(R (R Z866 u2 2) u26 26),(R u65 Z1673 65),(R u57 Z2505 57),Z3510⟩,⟨(R Z1056 u69 69),Z1884,(R Z2752 u125 125),Z3759⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u107 107),(R (R Z4055 u26 26) u90 90),(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R Z1344 u59 59),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z2898⟩,⟨(R u7 Z700 7),Z1534,Z2392,Z3317⟩,⟨Z928,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2607,Z3579⟩,⟨(R u70 Z1095 70),(R u6 Z1923 6),Z2777,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3861,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1146 71),(R u7 Z1973 7),Z2814⟩,⟨⟨Z586,Z4084,Z586,Z586⟩,Z1410,Z2309,Z3052⟩,⟨(R u96 Z768 96),Z1576,Z2435,Z3382⟩,⟨Z983,(R (R Z1820 u44 44) u52 52),Z2682,Z3658⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3884,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1193,Z2011,Z2840⟩,⟨⟨(R Z628 u69 69),Z4135,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1453 u61 61),Z2339,Z3178⟩,⟨(R u65 Z824 65),(R (R u96 Z1636 96) u128 128),(R Z2484 u128 128),Z3443⟩,⟨(R Z1027 u5 5),Z1850,(R Z2722 u61 61),Z3718⟩⟩,⟨⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z4036,(R (R (R Z473 u66 66) u90 90) u106 106),(R (R (R Z473 u66 66) u90 90) u106 106)⟩,(R u121 Z1255 121),(R Z2059 u72 72),Z2862⟩,⟨⟨(R u70 Z670 70),Z4158,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1491,(R Z2376 u106 106),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u65 Z1681 65),(R u121 Z2529 121),Z3524⟩,⟨(R u6 Z1067 6),Z1892,(R u50 Z2758 50),Z3763⟩⟩,⟨⟨⟨Z528,(R (R Z4060 u26 26) u90 90),Z528,Z528⟩,Z1359,(R (R u43 (R Z2196 u41 41) 43) u59 59),(R Z2907 u128 128)⟩,⟨(R u7 Z706 7),Z1552,Z2396,Z3321⟩,⟨Z935,(R u43 Z1748 43),(R (R Z2618 u52 52) u59 59),Z3598⟩,⟨(R u70 Z1102 70),(R u70 Z1938 70),Z2787,Z3824⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
