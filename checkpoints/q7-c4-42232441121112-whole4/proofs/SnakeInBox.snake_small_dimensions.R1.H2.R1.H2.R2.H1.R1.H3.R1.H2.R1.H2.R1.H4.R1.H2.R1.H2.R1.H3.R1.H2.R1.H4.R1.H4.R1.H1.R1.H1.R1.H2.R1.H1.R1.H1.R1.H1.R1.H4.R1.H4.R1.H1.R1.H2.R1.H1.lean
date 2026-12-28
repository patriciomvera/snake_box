import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s2456873 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080701492) (lf 155653) (lf 155653)) (lf 56628540153895) (lf 6644392003) (lf 136905372803273)) (node (node (lf 647175) (lf 109962437656616) (lf 647175) (lf 647175)) (lf 7315234859) (lf 129206375243971) (lf 62129789829168)) (node (node (lf 10671546515) (lf 128658296356966) (lf 10671546515) (lf 10671546515)) (lf 252230719546621972) (lf 8855378520966094717072) (lf 3227907)) (node (lf 14832345237) (lf 4094074925) (lf 1008927827197264028) (lf 3178833))) (node (node (node (lf 1597603) (lf 16107233392) (lf 1597603) (lf 1597603)) (lf 6715398561535624495238) (lf 1630279) (lf 486447590205374506)) (node (node (lf 139273) (lf 128654940913716) (lf 139273) (lf 139273)) (lf 8707709976289488486564) (lf 6241755205) (lf 9445818463007429755056)) (node (lf 101715094462613) (lf 101167352037526) (lf 1622166) (lf 3260687)) (node (lf 12819095707) (lf 69823216705567) (lf 53332622934048) (lf 3252619))) (node (node (node (lf 1122439) (lf 13422960712) (lf 1122439) (lf 1122439)) (lf 128104984289447) (lf 8486430125394151096454) (lf 7584194605)) (node (node (lf 3025491222364862709779) (lf 119859250413626) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 855780697969082534) (lf 6376005711) (lf 7315628093)) (node (lf 10404224882845128286226) (lf 101717107974297) (lf 136904298930329) (lf 3227941)) (node (lf 8264866511433774596240) (lf 140200551866551) (lf 811075) (lf 12080685108))) (node (node (node (lf 630829) (lf 17046839422) (lf 630829) (lf 630829)) (lf 10994736881380318609451) (lf 128107668906183) (lf 62129856897071)) (node (node (lf 117110136316053) (lf 15436775526) (lf 117110136316053) (lf 117110136316053)) (lf 3691421747) (lf 62127843418185) (lf 2089150)) (node (lf 4093878299) (lf 279256166205571098) (lf 14698496154) (lf 3162431)) (node (lf 3557105701) (lf 17248526497) (lf 60480052543558) (lf 15704563818)))) (node (node (node (node (lf 286727) (lf 13422362631) (lf 286727) (lf 286727)) (lf 88859811084653856798556166) (lf 111063963566275) (lf 1117024664621465800)) (node (node (lf 9961593105864873607174) (lf 126455112319016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094009381) (lf 129207314800843) (lf 132507057856721)) (node (node (lf 1253401) (lf 131957099724906) (lf 1253401) (lf 1253401)) (lf 12148056213) (lf 6107586579) (lf 3350935)) (node (lf 4228128799) (lf 12685107373) (lf 53332690034719) (lf 3227987))) (node (node (node (lf 172037) (lf 17046757502) (lf 172037) (lf 172037)) (lf 1384489) (lf 12027628456416746422278) (lf 129758144315562)) (node (node (lf 1187977) (lf 102266795671606) (lf 1187977) (lf 1187977)) (lf 7449485359) (lf 13758980293) (lf 6577340466)) (node (lf 88520954912905) (lf 31339772813353) (lf 14564368537) (lf 3277077)) (node (lf 53328528793625) (lf 11732696719070832476190) (lf 123709890961617) (lf 1105925))) (node (node (node (lf 40134926082057) (lf 14630920282) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289445) (lf 44535120453641) (lf 892973)) (node (node (lf 84672462880915) (lf 131953878499386) (lf 84672462880915) (lf 84672462880915)) (lf 91882494582086001678942224) (lf 6375989319) (lf 7248511036)) (node (lf 120407194837147) (lf 101717107875993) (lf 52233044189211) (lf 3309863)) (node (lf 2886000675) (lf 140200551833759) (lf 6913024035) (lf 12483338298))) (node (node (node (lf 1679505) (lf 102264782405656) (lf 1679505) (lf 1679505)) (lf 129204227498147) (lf 8560262142083443769540) (lf 61030076833871)) (node (node (lf 7822230220957885309060) (lf 17047388286) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959873587) (lf 101553901283135817486237712) (lf 141304358904033)) (node (lf 6241394717) (lf 105015911211163) (lf 6241869853) (lf 3350935)) (node (lf 99517145063587) (lf 1153025970829459632) (lf 128108608413863) (lf 16644087928)))) (node (node (node (node (lf 1204357) (lf 14630838362) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 11953832472922519257092) (lf 1117024664621220008)) (node (node (lf 1302663) (lf 139649252048936) (lf 1302663) (lf 1302663)) (lf 11611234469) (lf 1053962173398221003) (lf 141303419314385)) (node (node (lf 18143619751945) (lf 139654083887216) (lf 18143619751945) (lf 18143619751945)) (lf 34638307581975) (lf 14832804037) (lf 3195149)) (node (lf 6375596059) (lf 12685058221) (lf 69825364451359) (lf 3277149))) (node (node (node (lf 1220741) (lf 11275477032) (lf 1220741) (lf 1220741)) (lf 252227970163589156) (lf 127007083520195) (lf 7584194667)) (node (node (lf 1204243) (lf 123157516910646) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 14832771277) (lf 16644735156)) (node (lf 7969822190145161576596) (lf 66524279136281) (lf 16711885001) (lf 3277079)) (node (lf 10805829789) (lf 17114325179) (lf 1153045214430691536) (lf 1187845))) (node (node (node (lf 110512261243017) (lf 15436226662) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123428) (lf 360328107062231048) (lf 131957302050988)) (node (node (lf 10182728842672787832836) (lf 119860189937736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879702697) (lf 14027448519) (lf 8523726942)) (node (lf 102815008776339) (lf 16711622825) (lf 423388948615217178) (lf 3309867)) (node (lf 11476967587) (lf 17248542905) (lf 6644342821) (lf 1736837))) (node (node (node (lf 1417373) (lf 126454038577176) (lf 1417373) (lf 1417373)) (lf 129205167055019) (lf 8560262142083443753096) (lf 69826438291535)) (node (node (lf 30238650327059) (lf 131956025983066) (lf 30238650327059) (lf 30238650327059)) (lf 1482805) (lf 123709085573321) (lf 17249018097)) (node (lf 10805813403) (lf 103366643761306) (lf 123709890978005) (lf 3293509)) (node (lf 810740302977712260) (lf 1153024871049330848) (lf 127558852591782) (lf 1187847)))) (node (node (node (node (lf 1335431) (lf 15436144742) (lf 1335431) (lf 1335431)) (lf 100617059360931) (lf 117111747322053) (lf 59930565173323)) (node (node (lf 1695903) (lf 14228553780) (lf 1695903) (lf 1695903)) (lf 15906250925) (lf 7315497035) (lf 1153054011597586608)) (node (lf 252219172996694024) (lf 101717107859607) (lf 1769670) (lf 3326221)) (node (lf 10805829787) (lf 34638576148527) (lf 53332690051105) (lf 3211631))) (node (node (node (lf 73735) (lf 12215001142) (lf 73735) (lf 73735)) (lf 97318121824421) (lf 13893165251) (lf 7315742797)) (node (node (lf 5570207763) (lf 136351656640566) (lf 5570207763) (lf 5570207763)) (lf 12819243183) (lf 15906611405) (lf 16712016089)) (node (lf 1269787) (lf 66524279021593) (lf 123709622493337) (lf 3178785)) (node (lf 15100813471) (lf 17114325167) (lf 1153045214162190496) (lf 10201636888))) (node (node (node (lf 237585) (lf 16107315312) (lf 237585) (lf 237585)) (lf 8560118009301034107016) (lf 128106595147973) (lf 69826572574827)) (node (node (lf 99516071190675) (lf 136352864600136) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 53331750412361) (lf 17181958334)) (node (lf 837756402579759250) (lf 1531963) (lf 14765744330) (lf 3309873)) (node (lf 29139809902627) (lf 12685090993) (lf 6577225764) (lf 15033475168))) (node (node (node (lf 253969) (lf 139648178307096) (lf 253969) (lf 253969)) (lf 1417261) (lf 113813212455107) (lf 110621361574202983892762670)) (node (node (lf 10268893331) (lf 128657893703776) (lf 10268893331) (lf 10268893331)) (lf 33538930286613) (lf 132505178579145) (lf 3162371)) (node (lf 10805813397) (lf 33539064504349) (lf 121510733455517) (lf 3162443)) (node (lf 30239321546787) (lf 5570601027) (lf 132506789404841) (lf 10201653272))))) (node (node (node (node (node (lf 286725) (lf 12214255623) (lf 286725) (lf 286725)) (lf 56628540137507) (lf 13356277955) (lf 136905372803241)) (node (node (lf 385055) (lf 14228455464) (lf 385055) (lf 385055)) (lf 3288703013) (lf 129207314784459) (lf 62129789599792)) (node (node (lf 12282159251) (lf 131956831289446) (lf 12282159251) (lf 12282159251)) (lf 270245118056103956) (lf 8855446076609906966672) (lf 3252619)) (node (lf 14832607389) (lf 4094074909) (lf 995415378645057692) (lf 3211601))) (node (node (node (lf 873787397950718084) (lf 16643981319) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 56629748359235) (lf 130307900137643)) (node (node (lf 270353) (lf 131953475846196) (lf 270353) (lf 270353)) (lf 1433647) (lf 7315497029) (lf 811091)) (node (lf 119307280507029) (lf 855785096552431766) (lf 15101272277) (lf 3293455)) (node (lf 12819095703) (lf 69823216672815) (lf 436900847076114464) (lf 3187075))) (node (node (node (lf 1237127) (lf 1736721) (lf 1237127) (lf 1237127)) (lf 128105521160359) (lf 1646665) (lf 7584194637)) (node (node (lf 10134659219) (lf 123157785346106) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 7449747535) (lf 884828)) (node (lf 10404368998033204142098) (lf 12416639145) (lf 136903761928345) (lf 3162407)) (node (lf 1335331) (lf 140200551866543) (lf 811043) (lf 12214255621))) (node (node (node (lf 9887797121271134814212) (lf 92369177608216) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 102816082665643) (lf 128107132035269) (lf 69826572574799)) (node (node (lf 6641530511650192507012) (lf 15705210986) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959857203) (lf 62128917192781) (lf 141304358969585)) (node (lf 6241361947) (lf 270248416591036442) (lf 1810525) (lf 3211583)) (node (lf 3557138469) (lf 17248493745) (lf 60480052543526) (lf 16107044869)))) (node (node (node (node (lf 286739) (lf 13422878792) (lf 286739) (lf 286739)) (lf 88859811120685952352403462) (lf 1613893) (lf 1117024664621465768)) (node (node (lf 1302673) (lf 128654135607336) (lf 1302673) (lf 1302673)) (lf 7315234853) (lf 129207314768067) (lf 132507057856689)) (node (node (lf 18143619768341) (lf 136355146301546) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163456660) (lf 1522266157645053970) (lf 3211529)) (node (lf 6375612447) (lf 12685107357) (lf 69825498701903) (lf 3277139))) (node (node (node (lf 303109) (lf 10200743953) (lf 303109) (lf 303109)) (lf 26940786663461) (lf 12027736546106338197510) (lf 129758144315562)) (node (node (lf 1319057) (lf 109963377180726) (lf 1319057) (lf 1319057)) (lf 4228243499) (lf 14832738507) (lf 2040021)) (node (lf 119307817394313) (lf 31339772813337) (lf 15101272265) (lf 3162391)) (node (lf 53328528777241) (lf 12819325111) (lf 141302345474265) (lf 1089543))) (node (node (node (lf 79790579942186610048679940) (lf 15033171985) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128105521160357) (lf 44535120437257) (lf 132507057873101)) (node (node (lf 1220629) (lf 136351925076026) (lf 1220629) (lf 1220629)) (lf 11216124826914795126800) (lf 7449731143) (lf 7248511036)) (node (lf 102814874558611) (lf 12416622761) (lf 51133398278171) (lf 3162411)) (node (lf 3422871587) (lf 9371806279240076607646) (lf 7181459491) (lf 13422362629))) (node (node (node (lf 1286277) (lf 14228324376) (lf 1286277) (lf 1286277)) (lf 129205167038635) (lf 7969930299079227113608) (lf 61030076833839)) (node (node (lf 1237015) (lf 123159932829786) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 101553901350691461298487312) (lf 17249067249)) (node (lf 4093878293) (lf 104466222637226) (lf 6510321741) (lf 3178821)) (node (lf 99517413499043) (lf 1153025970829459616) (lf 15571148998) (lf 17046683653)))) (node (node (node (node (lf 1335429) (lf 15033171975) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 112713432342723) (lf 1925227)) (node (node (lf 1433735) (lf 100067638165556) (lf 1433735) (lf 1433735)) (lf 12684992683) (lf 1053962173263995074) (lf 141303419314353)) (node (node (lf 31338296188937) (lf 139654620758136) (lf 31338296188937) (lf 31338296188937)) (lf 279253966913945638) (lf 121510330671253) (lf 3244301)) (node (lf 4228112407) (lf 12685058205) (lf 12913153249393756454942) (lf 3277151))) (node (node (node (lf 1351813) (lf 12080021521) (lf 1351813) (lf 1351813)) (lf 252224121671548936) (lf 13893181639) (lf 7584194667)) (node (node (lf 1543675923) (lf 126456051843126) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 15906513101) (lf 2039929)) (node (lf 7969822186296669536392) (lf 31339638497305) (lf 14564270233) (lf 3162395)) (node (lf 123705863954589) (lf 12819292335) (lf 1013430876934635680) (lf 1089553))) (node (node (node (lf 6198790635083801870468) (lf 15704342545) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560081976655523119240) (lf 40136872591368) (lf 130307833036972)) (node (node (lf 10182836931262867980292) (lf 123158724870216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132503030849705) (lf 13893198023) (lf 8523726910)) (node (lf 120407194820755) (lf 16711622809) (lf 414381199000682522) (lf 3178801)) (node (lf 11476983971) (lf 12819243169) (lf 7315431461) (lf 14630469637))) (node (node (node (lf 1679517) (lf 128653061865496) (lf 1679517) (lf 1679517)) (lf 129205167022243) (lf 1663051) (lf 69826438291503)) (node (node (lf 10256524826167014998022) (lf 136354072559706) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33538930286643) (lf 132505178595529) (lf 17249018081)) (node (lf 10537361557) (lf 104466155389082) (lf 123709890977997) (lf 3342661)) (node (lf 810742502000967812) (lf 1597507) (lf 15503769766) (lf 1105937)))) (node (node (node (node (lf 1597575) (lf 15704342535) (lf 1597575) (lf 1597575)) (lf 127005338427555) (lf 918844288368394372) (lf 61030076801067)) (node (node (lf 1695919) (lf 119858847760436) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 5436448837) (lf 1085497268139327664)) (node (lf 252219172996677640) (lf 105015642742935) (lf 1769622) (lf 3162383)) (node (lf 10805829783) (lf 34638576148511) (lf 53332689952801) (lf 3285391))) (node (node (node (lf 188423) (lf 12482723857) (lf 188423) (lf 188423)) (lf 101716168335525) (lf 127007486173379) (lf 7315742765)) (node (node (lf 1812127763) (lf 139650191573046) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 8707854109071898132676) (lf 16712016057)) (node (lf 50031738724379) (lf 11511308765289750265880) (lf 119311307448473) (lf 3211553)) (node (lf 10805813401) (lf 17114325151) (lf 9445746396616225063072) (lf 11274616837))) (node (node (node (lf 368657) (lf 16643981329) (lf 368657) (lf 368657)) (lf 1400875) (lf 119311039013063) (lf 62129856929839)) (node (node (lf 117108257235091) (lf 139651399532616) (lf 117108257235091) (lf 117108257235091)) (lf 16174686381) (lf 62127843434569) (lf 17181958334)) (node (lf 981871590655615122) (lf 34638710399019) (lf 14765744282) (lf 3277113)) (node (lf 3557072931) (lf 17248526521) (lf 7248314404) (lf 15435874309))) (node (node (node (lf 385041) (lf 98967321215016) (lf 385041) (lf 385041)) (lf 3288703019) (lf 120410416455883) (lf 1974385)) (node (node (lf 100615985504407) (lf 131956428636256) (lf 100615985504407) (lf 100615985504407)) (lf 33538661720085) (lf 132506252353741) (lf 3187075)) (node (lf 12684894365) (lf 4094124085) (lf 123709890928845) (lf 3195211)) (node (lf 56627600613411) (lf 6644342851) (lf 136904835915977) (lf 11274616839))))) (node (node (node (node (node (lf 548869) (lf 12482723847) (lf 548869) (lf 548869)) (lf 56628540203047) (lf 13624713411) (lf 132506789159081)) (node (node (lf 647199) (lf 119858042454056) (lf 647199) (lf 647199)) (lf 4094042157) (lf 120410416439491) (lf 62129655382064)) (node (node (lf 12282224791) (lf 136354877866086) (lf 12282224791) (lf 12282224791)) (lf 270246767524872212) (lf 8855446076609906933904) (lf 3293443)) (node (lf 8117414157133615939732) (lf 11658617006051033448476) (lf 1008927826794610844) (lf 3342673))) (node (node (node (lf 1089541) (lf 16644104312) (lf 1089541) (lf 1089541)) (lf 8486322024707362447494) (lf 56630151028807) (lf 15839617226)) (node (node (lf 401425) (lf 136351522422836) (lf 401425) (lf 401425)) (lf 3288719399) (lf 7315628109) (lf 811059)) (node (lf 88520954929289) (lf 104465886920854) (lf 14564368585) (lf 3326223)) (node (lf 855771900802187414) (lf 69823216672799) (lf 53332622835744) (lf 3219847))) (node (node (node (lf 1368199) (lf 1736849) (lf 1368199) (lf 1368199)) (lf 128104447402121) (lf 44535120453701) (lf 7584194605)) (node (node (lf 10403094675) (lf 126456320278586) (lf 10403094675) (lf 10403094675)) (lf 62125695672361) (lf 6375989323) (lf 884796)) (node (lf 10404369013426501156891) (lf 12416639129) (lf 9150593986187708924056) (lf 3211559)) (node (lf 2617548835) (lf 140200551866527) (lf 7181492323) (lf 12214902838))) (node (node (node (lf 1286289) (lf 98966247473176) (lf 1286289) (lf 1286289)) (lf 129204361732267) (lf 128107668906181) (lf 69826572574767)) (node (node (lf 7822122132367603810436) (lf 16107864176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187619) (lf 62128917192777) (lf 141304358969569)) (node (lf 2214830101) (lf 279255615845777434) (lf 6510321755) (lf 3277119)) (node (lf 88253503491431971867082756) (lf 17248428193) (lf 56631426072614) (lf 16107217008)))) (node (node (node (node (lf 548899) (lf 1736711) (lf 548899) (lf 548899)) (lf 96218610196643) (lf 4899512387) (lf 1080992019110232232)) (node (node (lf 1433745) (lf 131952670539816) (lf 1433745) (lf 1433745)) (lf 7315365933) (lf 981897982156300482) (lf 141303419347153)) (node (node (lf 13745439023113) (lf 139653681234026) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 14832836821) (lf 3227913)) (node (lf 2080595991) (lf 103916399665325) (lf 69825498701855) (lf 3342675))) (node (node (node (lf 565253) (lf 10201735192) (lf 565253) (lf 565253)) (lf 26940786647049) (lf 113812943986883) (lf 15772237994)) (node (node (lf 1450129) (lf 14228570166) (lf 1450129) (lf 1450129)) (lf 7449468971) (lf 15906480331) (lf 2039989)) (node (lf 6789122479188201341064) (lf 66524279136309) (lf 16711950553) (lf 3211543)) (node (lf 10625473221738958618640) (lf 12819325103) (lf 123709890896033) (lf 1106053))) (node (node (node (lf 79791760533807327459983364) (lf 15033573472) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128105521225897) (lf 43985364631620) (lf 132507057873069)) (node (node (lf 29138736029715) (lf 139650460008506) (lf 29138736029715) (lf 29138736029715)) (lf 11216124826914660876304) (lf 7449862223) (lf 2089087)) (node (lf 120407060603027) (lf 12416622745) (lf 423388948615282762) (lf 3195179)) (node (lf 3615787041520735256611) (lf 12819341489) (lf 7315677253) (lf 13422862408))) (node (node (node (lf 1417349) (lf 119856968712216) (lf 1417349) (lf 1417349)) (lf 102816082649251) (lf 8560262138234951729288) (lf 69826438324303)) (node (node (lf 30238247673875) (lf 126458467762266) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 114912858317001) (lf 17249067233)) (node (lf 6241361941) (lf 104466222637210) (lf 6510321693) (lf 3195205)) (node (lf 99517413531813) (lf 1153025970829394080) (lf 15571148966) (lf 17046741118)))) (node (node (node (node (lf 1597573) (lf 15033491552) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 117111478853827) (lf 61030211084363)) (node (node (lf 1695879) (lf 102266661453876) (lf 1695879) (lf 1695879)) (lf 15906218155) (lf 1679437) (lf 132506789224625)) (node (lf 252219172996694036) (lf 279253966913945622) (lf 990910679573102740) (lf 3260685)) (node (lf 6375596055) (lf 851282596235411612) (lf 1843297) (lf 3318163))) (node (node (node (lf 1613957) (lf 12080783412) (lf 1613957) (lf 1613957)) (lf 252227970163589128) (lf 127007486189767) (lf 893035)) (node (node (lf 1812111379) (lf 128655075131446) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 14832738501) (lf 17249018089)) (node (lf 7969822190145161576584) (lf 66524279119913) (lf 16711884953) (lf 3195163)) (node (lf 10805829785) (lf 12819292319) (lf 1153045214430691488) (lf 1187973))) (node (node (node (lf 7379382255801213173892) (lf 15704662122) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118005452542083208) (lf 43985364631560) (lf 131957301805228)) (node (node (lf 10182836931263069331460) (lf 126457259802696) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 16174686383) (lf 114363102478534) (lf 8523595838)) (node (lf 120409073901723) (lf 136901614182553) (lf 423388398255423514) (lf 3211569)) (node (lf 93469629776035) (lf 17248542897) (lf 7248560196) (lf 14630821978))) (node (node (node (lf 1679533) (lf 131951596797976) (lf 1679533) (lf 1679533)) (lf 837765199746654370) (lf 12175256455500821782594) (lf 110620845065368920025317422)) (node (node (lf 10256632915856606773254) (lf 139652607492186) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 33538661834789) (lf 132506252353743) (lf 17248952545)) (node (lf 12684861595) (lf 1548349) (lf 123709890977949) (lf 3227975)) (node (lf 810742502202318980) (lf 4765294659) (lf 136905372803303) (lf 1187975)))) (node (node (node (node (lf 1335443) (lf 15704580202) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 954875284410613892) (lf 495455339820105802)) (node (node (lf 927837191354318982) (lf 123157382692916) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218149) (lf 6241787981) (lf 1153054011597390000)) (node (lf 88520954929301) (lf 104465954168998) (lf 14497136790) (lf 3211535)) (node (lf 12819112095) (lf 69823216705591) (lf 53332555735073) (lf 3309935))) (node (node (node (lf 319495) (lf 12483436602) (lf 319495) (lf 319495)) (lf 128104447402149) (lf 15503777987) (lf 925805)) (node (node (lf 5570224147) (lf 109963645616186) (lf 5570224147) (lf 5570224147)) (lf 12819226795) (lf 1695823) (lf 141303956185305)) (node (lf 50031738740763) (lf 12416639157) (lf 136904298930377) (lf 3277089)) (node (lf 15100813469) (lf 105015911309487) (lf 843875) (lf 11275378728))) (node (node (node (lf 630801) (lf 16644186232) (lf 630801) (lf 630801)) (lf 10994520702001000833058) (lf 128107132035271) (lf 69826572574823)) (node (node (lf 99516339658901) (lf 14631469146) (lf 99516339658901) (lf 99516339658901)) (lf 16174686377) (lf 62128917192783) (lf 17181958334)) (node (lf 981886983952629915) (lf 279256166205636650) (lf 120960977551514) (lf 3195197)) (node (lf 29140078370853) (lf 12685025441) (lf 1892455) (lf 15436128358))) (node (node (node (lf 647185) (lf 100066832859176) (lf 647185) (lf 647185)) (lf 3020251173) (lf 129206509478091) (lf 62129856716849)) (node (node (lf 10671562903) (lf 136354475212896) (lf 10671562903) (lf 10671562903)) (lf 270246767524986916) (lf 132506252353737) (lf 3195139)) (node (lf 14832378013) (lf 4094124077) (lf 123709890928797) (lf 3293515)) (node (lf 30239724216359) (lf 5570617411) (lf 136904835915945) (lf 11275395112))))) (node (node (node (node (node (lf 155655) (lf 12483354682) (lf 155655) (lf 155655)) (lf 88858040197222780681601030) (lf 13624729795) (lf 136904835670185)) (node (node (lf 647215) (lf 123156577386536) (lf 647215) (lf 647215)) (lf 7315267629) (lf 129206509461699) (lf 141303419347177)) (node (node (lf 6715326495144419672198) (lf 139653412798566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12416622757) (lf 6107586627) (lf 3326211)) (node (lf 1302559) (lf 12685107381) (lf 69825498701915) (lf 3162451))) (node (node (node (lf 73733) (lf 17046683655) (lf 73733) (lf 73733)) (lf 8486322024707295297670) (lf 56630151012419) (lf 15839617194)) (node (node (lf 663569) (lf 139650057355316) (lf 663569) (lf 663569)) (lf 4228259887) (lf 14027432139) (lf 679987)) (node (lf 119307817394327) (lf 1515577) (lf 16711885013) (lf 3227925)) (node (lf 1318945) (lf 11732412989545260630046) (lf 53332488618016) (lf 57349))) (node (node (node (lf 1630343) (lf 14630469649) (lf 1630343) (lf 1630343)) (lf 97318121808009) (lf 40136939708425) (lf 893005)) (node (node (lf 10403111059) (lf 128655343566906) (lf 10403111059) (lf 10403111059)) (lf 11215841098488869093392) (lf 7449731147) (lf 753724)) (node (lf 102815008792731) (lf 16711622839) (lf 1794139) (lf 3227943)) (node (lf 2885984291) (lf 140200551833775) (lf 6913024067) (lf 12482723845))) (node (node (node (lf 1417361) (lf 100065759117336) (lf 1417361) (lf 1417361)) (lf 102815948431523) (lf 128107132035209) (lf 69826438324327)) (node (node (lf 7822230220957683957892) (lf 16644735096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187603) (lf 101553310987325458780586000) (lf 17249067257)) (node (lf 4093911069) (lf 103916399583387) (lf 6241869901) (lf 3309887)) (node (lf 95119098552483) (lf 855787295642878112) (lf 60480052314150) (lf 16643981317)))) (node (node (node (node (lf 9518817198302440767492) (lf 1736839) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100616656707747) (lf 5167980613) (lf 1117020816129196200)) (node (node (lf 1695889) (lf 136350717116456) (lf 1695889) (lf 1695889)) (lf 11879686315) (lf 1053955576194228418) (lf 141303419347121)) (node (node (lf 18143619768329) (lf 136355548954736) (lf 18143619768329) (lf 18143619768329)) (lf 34638441930791) (lf 14564368581) (lf 3178765)) (node (lf 4228112411) (lf 103916399665309) (lf 69825364451407) (lf 3195229))) (node (node (node (lf 1122437) (lf 11274616849) (lf 1122437) (lf 1122437)) (lf 2066251531580122365960) (lf 13490512067) (lf 1941613)) (node (node (lf 1712273) (lf 119858981978166) (lf 1712273) (lf 1712273)) (lf 4228243495) (lf 14027432133) (lf 1745077)) (node (lf 7969714099905612644488) (lf 66524279136297) (lf 15101272217) (lf 3227927)) (node (lf 10625756950164884652048) (lf 12819325087) (lf 141302345441441) (lf 139269))) (node (node (node (lf 79791760605864921497911300) (lf 15435874321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 6789194545579406164104) (lf 360328107062231048) (lf 131957302051020)) (node (node (lf 29139004497941) (lf 14228717640) (lf 29139004497941) (lf 29139004497941)) (lf 11879702701) (lf 14027448523) (lf 69826438225983)) (node (lf 120409073885339) (lf 12416524441) (lf 423388948615282714) (lf 3244331)) (node (lf 11208532131) (lf 17248542909) (lf 7315677221) (lf 1736709))) (node (node (node (lf 1679493) (lf 123155503644696) (lf 1679493) (lf 1679493)) (lf 129204361715875) (lf 8560262142083443769480) (lf 69826438324271)) (node (node (lf 30238650343447) (lf 128657491050586) (lf 30238650343447) (lf 30238650343447)) (lf 3959840787) (lf 123709085573325) (lf 141303956250849)) (node (lf 6241624093) (lf 855787295844155546) (lf 12839366271999406604316) (lf 3227973)) (node (lf 774711505958748292) (lf 1153025970560958624) (lf 127558852591782) (lf 139271)))) (node (node (node (node (lf 1204359) (lf 15435874311) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 117111747289283) (lf 61030211084331)) (node (node (lf 1433759) (lf 109963242962996) (lf 1433759) (lf 1433759)) (lf 12685025453) (lf 5167996997) (lf 1153054011597586640)) (node (lf 252215324504653832) (lf 252231819058266134) (lf 14564253847) (lf 3293453)) (node (lf 6375858207) (lf 1564735) (lf 53332690051153) (lf 3162479))) (node (node (node (lf 1105927) (lf 12214255633) (lf 1105927) (lf 1105927)) (lf 252227970163572744) (lf 15503794375) (lf 7315742765)) (node (node (lf 3422724115) (lf 131953610063926) (lf 3422724115) (lf 3422724115)) (lf 11879702695) (lf 15906480325) (lf 17249018073)) (node (lf 7969822190145161560200) (lf 66524279119897) (lf 123709622493385) (lf 3277083)) (node (lf 123705863954585) (lf 17114325175) (lf 1153045214430625952) (lf 10200743941))) (node (node (node (lf 7379454313395251101828) (lf 16107044881) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123400) (lf 43985364615176) (lf 62129856929895)) (node (node (lf 86321931657363) (lf 128656283091016) (lf 86321931657363) (lf 86321931657363)) (lf 11879686313) (lf 1712209) (lf 2097407)) (node (lf 120409073868947) (lf 9150418326558640242840) (lf 121510733373595) (lf 3244337)) (node (lf 1351717) (lf 17248542881) (lf 7248560164) (lf 15033171973))) (node (node (node (lf 918828892453732484) (lf 136349643374616) (lf 918828892453732484) (lf 918828892453732484)) (lf 1053937981860438178) (lf 12175328513094859710530) (lf 110621361578709332567638062)) (node (node (lf 100615582834835) (lf 126458870415456) (lf 100615582834835) (lf 100615582834835)) (lf 33538930286629) (lf 123709085556937) (lf 1157564758855909600)) (node (lf 14832345243) (lf 33539064504365) (lf 121510733455565) (lf 3342663)) (node (lf 1368103) (lf 5033730115) (lf 132506789404873) (lf 10200743943)))) (node (node (node (node (lf 1597587) (lf 16107044871) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 954875284611965060) (lf 495455339820105770)) (node (node (lf 1187857) (lf 126455917625396) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 7315529805) (lf 1153054011328954544)) (node (lf 84122774184073) (lf 104465954168982) (lf 14497136790) (lf 3244303)) (node (lf 10671579287) (lf 69823216705583) (lf 53332622934096) (lf 3342703))) (node (node (node (lf 581639) (lf 13422362641) (lf 581639) (lf 581639)) (lf 101716705222823) (lf 15503843527) (lf 7584194637)) (node (node (lf 5570256915) (lf 14228602938) (lf 5570256915) (lf 5570256915)) (lf 12819226791) (lf 5436465223) (lf 1153058409375531192)) (node (lf 50031738707987) (lf 101717107974313) (lf 123709622395033) (lf 3195173)) (node (lf 15100813465) (lf 105015911309471) (lf 876643) (lf 12080021509))) (node (node (node (lf 237573) (lf 17046683665) (lf 237573) (lf 237573)) (lf 10994736874783114616866) (lf 114912455614601) (lf 62129856897103)) (node (node (lf 117108525703317) (lf 15034122336) (lf 117108525703317) (lf 117108525703317)) (lf 8855234388183685070992) (lf 53331750395977) (lf 17181958334)) (node (lf 1286173) (lf 279256166205636634) (lf 120960977551514) (lf 3277117)) (node (lf 3020234789) (lf 17248526513) (lf 61029808136231) (lf 15704342533))) (node (node (node (lf 253959) (lf 102265856147496) (lf 253959) (lf 253959)) (lf 4094009387) (lf 120410282221763) (lf 62129789829200)) (node (node (lf 12282175639) (lf 139653010145376) (lf 12282175639) (lf 12282175639)) (lf 270246767524986900) (lf 8265082710607389065360) (lf 3219847)) (node (lf 12684861589) (lf 4094124061) (lf 8265136760400524181660) (lf 3342667)) (node (lf 56628003282983) (lf 5570650179) (lf 128108608430249) (lf 12080021511))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24560ac801100ed 0x189248bc0ff0a39 0x1c740444919880a 0x1c7248ec6ff1237) (w 0x3c04486fd0f4a 0x24861018205123f 0x1462491c4850811 0xe743694925886e)) (q (w 0x24a61c3836c924f 0x23da495c4890ab1 0x1e8c3c0492d8bca 0x1e8c387492f8e36) (w 0x24c600780630df2 0x1c4237cc6f9001d 0x24d603189338dfe 0xafc0ea49378e3a))) (q (q (w 0xa7c25680769273 0xc4a49dc6270c5a 0x108426a493d8402 0x25060ab855a927f) (w 0x17624a1c40b0811 0xa5403b49458816 0x98c04e4947895a 0x55423f848500ee)) (q (w 0x11ec04e4949829e 0x8c133826d00ee 0x53c0ab81551292 0x252e37186d69293) (w 0x25362df86350c39 0x253e2df86310c3d 0x1daa4a8c2730c59 0x146a4a9c7790f46)))) (q (q (q (w 0x170400749558a4e 0x18a37fc6ff0dfa 0x175a4abc6430c8a 0xdec17e49598b7a) (w 0x12fc22b495b85c6 0x12fe016802708a6 0x1bb44aec52b0b71 0x2586292851c92bf)) (q (w 0x17ba4b1c7a10ee9 0x10ac2294965886e 0x22438f87030eea 0xb401380050f4e) (w 0x10dc4b040058f5e 0xac01483008e07 0x1d1a4b4c2e312cf 0x16f42ec47478f42))) (q (q (w 0x25b6016802b12d7 0x1b1a4b7c4250bc1 0xb7412b49718aca 0x15c42ad497386a2) (w 0x25de22987ca92eb 0x1b7a4bcc48b0ac1 0x148421f809d0776 0xfc24bdc7b10f52)) (q (w 0x25843e5497d85ba 0xac013823292c3 0x2606291851a92ff 0x1b524c1c33d063d) (w 0xec449449858b0e 0x262610b8320930f 0x1eea4c5c6ab0f9d 0x12242b0498d8466))))) (q (q (q (q (w 0x8be11787ba931f 0xe9a4c8c2dd07dd 0x25624c9c6d10566 0x1e9439a49958c7a) (w 0x1b5426686d28e6b 0x1cce3d18732932f 0x1b424ccc4370a3d 0x162c2d2899b8986)) (q (w 0x198c3328088933b 0x268615f809c933f 0x268e01480270235 0x1f2a4d2c4370bd5) (w 0xf041b6444f889e 0x26a610b85ec934f 0x178a4d5c3ab063d 0x26be2de89ad8cba))) (q (q (w 0x17824d8c5bd0bc9 0x26d632e89b38b7a 0x1b424dbc96d0fb5 0x139422b49b98ce2) (w 0x26f617083009377 0x11024dfc63d0d85 0xb844b349c18806 0x271627285a49387)) (q (w 0x1c924e3c37b06bd 0x113a384c0890e12 0x146c29085250842 0xb4013859b0f9e) (w 0xd2c16e83e68b37 0x1f1c1c3898d0e4b 0x1b541cb8311073a 0xac2ca86f70b36)))) (q (q (q (w 0xcc408d81a701d6 0x9c014898b0fce 0x1e9c4cf498d8d9a 0x14ac227499f8f5e) (w 0x22428d84c90982 0x267c36986d10746 0x1ce43f186fb0e36 0x26343eb81af0dea)) (q (w 0x17c3d7802d0f4e 0xcc408d80ef01d6 0x9c014898b0fce 0x10dc4bb444f8f7e) (w 0x25de01680270842 0x263601680271375 0x1f2c4cfc5250a35 0x1f5c3f187cf131a))) (q (q (w 0x113c3f586ed0dd6 0xd2c117444f81d6 0xe1c1f683eb0586 0xe5c188839d0f8e) (w 0x1f3a117c02b004e 0x166c188c7d71302 0x46c0d3822f0daa 0x262c3f3833101d6)) (q (w 0x25f2117c0270052 0x113c117497d8696 0x25dc4b0422f8f7e 0x7f40024961931a) (w 0x25ea002c4bf12fe 0xd2c16e83ef0772 0x1c0c3e580050f76 0x69c3ed89610fc6)))))) (q (q (q (q (q (w 0xcc408d87cf12da 0x2642002c0270052 0x1418849618696 0x3bc227822f0fd6) (w 0x3ac4c587e70f7e 0x8be260899a800b 0x6bc39587a30e71 0x46c0ca859b01ea)) (q (w 0x9c00087a70daa 0xe5c02f87af0052 0x1efc4c183b70fd6 0x600287c301d6) (w 0xce43dd8217136d 0x1efc19e83210002 0x1f9c00287c301d6 0xcdc4e140019316))) (q (q (w 0x25fa002c98b0fce 0xd0c19287bb03ee 0x25a43e389ab0756 0x400287c3066e) (w 0x6075898b0fce 0x1d72002c63d0d89 0x1e6c3b2405f8f4a 0xc4604483a70e42)) (q (w 0xc82227c6350fbd 0x7dc2f9459b843a 0x1d762fc869a8e57 0x147a3b2c1bf0269) (w 0x9c22947a78866 0x14743e58421005a 0x25a610783208f5f 0x26da4bbc20d04a9)))) (q (q (q (w 0x3ac299851d086e 0x1eba4bdc0010f6e 0x1f3a3d7c97b01d6 0x43db87af0a52) (w 0x25ee294851c8f5f 0x16e24bfc4350bd5 0xd3c3b2498b8a7e 0x26361db86da8ecb)) (q (w 0xfb236fc3b90dbd 0x14824cdc19b0346 0x46a22dc51b08b6 0x14b42dc49bb8092) (w 0x270e05580af109a 0x17aa4e4c4b50839 0x10fc2f549cb887a 0x273e1a1831c939b))) (q (q (w 0x95a4e8c21b0bd9 0x10724e9c343042e 0x1de24eac4050952 0x1e543ce47798f46) (w 0x275e04486750e46 0x1b4c36a84cd0b1a 0x276e31986c293b3 0x277641c83b707dd)) (q (w 0x1be24efc6350d85 0x247438846f98df6 0x247629188448df7 0x18a4f0c3b107d9) (w 0x17fc2f549e38e1e 0x279e1a5883493cb 0xbfa4f4c0eb0a41 0xcb44ee49eb819e))))) (q (q (q (q (w 0xc524f6c0ad0156 0xb844f349ef85c2 0xdd41f349e7862e 0x24de49b808893e3) (w 0x1bf24f3c32713cd 0xd0c12746fd8f4a 0x16fc31885d493e7 0x27de31a86c493eb)) (q (w 0x1b224fcc2010bc9 0x103c2ea49fb8c6a 0x27fe19e83f093fb 0x93a500c6670bc5) (w 0x280e05680a9042e 0x19fa502c4e50d09 0x199c2f04a0789ca 0x282e24785609413))) (q (q (w 0x17ba506c5bf0bad 0x8742f94a0f843a 0x284e0d485a49423 0x1b4250ac3970da9) (w 0x7841804a178cb2 0x286e210846a9433 0x277250ec3750d8d 0x2b405583270662)) (q (w 0x287e07480c893bb 0x28862de82030bc5 0x20b4511c0ff0269 0x2ac0548327066e) (w 0x3fc1a28134944b 0x28a6272859e944f 0x1a7a515c65d0da1 0x7844ac4a2d8bea)))) (q (q (q (w 0x25ee07f897a945f 0x20f2518c62f145d 0xdec3634a338756 0x28de2b189be946b) (w 0x20b429480e1026d 0xc9c1968331106a 0x27c251cc0ab0152 0x16f44fc49f1872e)) (q (w 0x28f6317869c9477 0x9da51fc62f0d85 0xd1c1f74a4183a6 0x1b9c05680ab076e) (w 0x29162b186c69487 0xc52523c63d0ba9 0x55c5054a4981d6 0xe7436a4a4b803e))) (q (q (w 0x293e33386d0949b 0x1c843cd873d0359 0x14342bf4a518112 0x2222bfc06500d2) (w 0x18c45064a538e3e 0x15fe48e857e94ab 0x247651c8a251071 0x17b2512c0490465)) (q (w 0x18bc34d4a578422 0x216252cc0af015a 0x16e452dc6f5146e 0x1a42c080af0156) (w 0x1aa22bfc57f00ca 0x292428d45818b7a 0x297e210851894bb 0x41c530c0c706d9))))))) (q (q (q (q (q (q (w 0x299604587f514c7 0xf9a533c3970da5 0x7dc4e74a69869e 0x10f4083852094d7) (w 0x18f433f4a6d803e 0x29c637586d694df 0x282a539ca3710b2 0x27a2505c01f018e)) (q (w 0x1abc41a4a758842 0xc5453cc2e114ef 0x1a437a85851472 0x20e451b885900ca) (w 0x16ac286858494f7 0x3ac03280690a36 0x1bd42c245ab94f6 0x1940348a3914f7))) (q (q (w 0x299251cca3710b2 0x10844188521069e 0x20e42f185e10402 0x299605680ab07ce) (w 0x18c53ec1670b41 0x22438e87a50e22 0x191c53286710d9e 0x1fc404f87b10b7a)) (q (w 0x20f41d183a5072e 0xa341ba8839073a 0x1bd442686c30d8e 0x21642b188510b56) (w 0x16ae5398861146e 0x146c17083971491 0x1abc2ab883506da 0x18d442a86250a1a)))) (q (q (q (w 0x2762524c62f0afe 0x249c18982b10c6a 0x1fc404f839d05d2 0x292441e49d98bba) (w 0x1b0c363837513b2 0x15fc2b8884d0ac6 0x29ec5398861146e 0x1940348a390b56)) (q (w 0x16ae41c8a3710b2 0x2b44ecca3d0d85 0x21642b185ab015e 0x158c4ec45ab946e) (w 0x28dc42c80af015a 0x18d4312885493b3 0x20f41d5836d0aae 0x16143578835146a))) (q (q (w 0x15fc032806914b6 0x1b0c31789d90b56 0x16ae2b186c706ea 0x16124ecc5251249) (w 0x217403280690d56 0x1bcc4e14a378b56 0x16ac42e8a370b2a 0x270e37386d68b57)) (q (w 0x291a51bc6e70db5 0xb8c17e4a398b7a 0x1e5e3d187969493 0x1b8252dc5f714b1) (w 0x10142474a658762 0x29ee3d1871a94e7 0x29fe2de85bf1201 0x2a0617182e11151))))) (q (q (q (q (w 0x13fa4d0c0451341 0x3ec18f4a838966 0x18cc33f4a85876a 0x2a262728657150f) (w 0x29f62b68a7d0d8d 0xd7a545c21d0649 0x273a546c2e9073a 0x85c18e4a8f842e)) (q (w 0x176c2e084109523 0xeac4564a938bae 0x1d43284a95865a 0x18bc313464f8c9e) (w 0xdac0ba893a8ca3 0x52c1b64a9786e6 0x121c03b80230716 0x16f42f14a9988fa))) (q (q (w 0x1dc32586249537 0x5c4135809d1532 0x24a41f3836b033e 0x13e434d4a9d870e) (w 0xe2436280770c5e 0x1f441f383750716 0x13f434f4a9f908a 0x18f44724aa18dea)) (q (w 0x2a9624384089547 0x238c16e8a9d0d61 0x238432e866711ca 0x26ac4228213042e) (w 0x1f441a1831d041e 0x23a43598a9b101e 0x7dc10b88e10dc2 0x146254ec343063a)))) (q (q (q (w 0x181c35f4aa78872 0x1bc44d688e49553 0x14c44d6c5bd0d7e 0x26bc4724aab8c0e) (w 0x7024d6c9ad0c06 0x9041f783e902f6 0x19340f946bd8d7a 0x238c16e869904b2)) (q (w 0x1f4432e866711ca 0x1adc35685bd0bc6 0x1544d6852d0d7a 0x23a410781051556) (w 0x238454e88e7146e 0x3fc18e81f7042e 0x21143e883431356 0xdd400246b7901e))) (q (q (w 0x26b61ba86c48d7b 0x2a760dc81550349 0x2aae0cc81710381 0x2ab628c84211369) (w 0x1bc437388e511d2 0x2abe30385310d7e 0x93a558c565137d 0x178c0eb82c303ee)) (q (w 0x2ace2de85d70d02 0x2ab254cca990c49 0x2ad637088e90a66 0x11b255bc65d1565) (w 0x73c011842f128a 0x181412c825703ae 0x3e455a88e505ba 0x203c3e8853300a2)))))) (q (q (q (q (q (w 0x14ac28c49458b7a 0x26d421086f7156b 0x298a55cc8e90cf6 0x2a7a531c19b07c2) (w 0x298c54fc60505ba 0x203c4a28ab911ca 0x2abe35b8aaf0dc2 0x7ca55bc63d156d)) (q (w 0xe1c1c48ab9839e 0x18141f4825904ae 0xfa255dc8e505ba 0x1a0436282c306ea) (w 0x2afe32e8abd8c7a 0x70431784fd0d41 0x66c1ba838b0d8a 0xb743028a9f07d2))) (q (q (w 0x2abc4a28abf11ca 0x251642286e111d2 0x1e843418757058d 0x1044235876f09ae) (w 0x75c2ec840b07ea 0x7dc1028421049e 0x18fc32089af136a 0x16f422182291566)) (q (w 0x239437088e90cba 0x1adc45688430f9e 0x14cc028813507ca 0x89c15d836a8eaf) (w 0x181412b8259039e 0x203c1f283e10eae 0x14409a86b70bba 0x1b8447443e18a66)))) (q (q (q (w 0x1441f08abb156e 0xf9a1f0c9450fa2 0xdaa1f2c36d1556 0x161c368475784e6) (w 0x26d42108520953f 0x24be4978088955f 0x238c46e84830ab1 0x27dc03b85630aca)) (q (w 0xdd41c583890d8e 0x237c42287d107ca 0x239416e88e50dea 0x251437088e9155e) (w 0x2aac1b643e187c2 0x1b1431786a0928b 0xe2c1c4807709f2 0x18141f48aaf86ea))) (q (q (w 0x23a455f88e505ba 0x21143e883e10db6 0x65c1d1892e87c3 0x1b44369822f09ce) (w 0x210c40686f70b2a 0x14cc28c492f91d2 0xf9a55bc4371567 0x27dc4714abb935a)) (q (w 0xc5a560c375157f 0x67c1b64ac383ee 0x2692530ca61020e 0x2b1e4708ac58bfe) (w 0x27a418b43e187c2 0x2b262b286c293d3 0xdaa565c4210bd5 0x130c3424acd83a6))))) (q (q (q (q (w 0x2b460e881f2959f 0x1db2569c94507d5 0x9c41b5476d8f4a 0x1084530852095ab) (w 0x203c37088e9136a 0xf8435b83db069e 0x181447285ff11c2 0xa9c152831294c3)) (q (w 0x2b664d288e095af 0x12744974adb8cba 0x19ec31e867f137e 0x27a40fb85ee925f) (w 0x24ba4f4c8e1086e 0x110c37088e915b6 0xf841a886b7115a 0x1e843b7492f94c2))) (q (q (w 0x18c20887130edf 0x2b762b583f915b7 0x1b0c2ea83830702 0x57c49b4adf8d8a) (w 0x9ac04e8077030e 0x13e4279836b04e2 0x18bc32386490d36 0x199c35488e315be)) (q (w 0x1f442de86710ce6 0x210c3e7880d108a 0x2b6656c8443101e 0x178435483fd0851) (w 0x1e843ba89e90b7a 0xe942c580890e3e 0x2b6436986d10746 0x1bac37a88e911be)))) (q (q (q (w 0x210c406892f11ca 0xf6c1f182e10886 0x1adc456834b1132 0x1c7e53083e1064e) (w 0xb1c03189330ea9 0x3ac210851e8eeb 0xc5c53a85e6925f 0x27a62b185589267)) (q (w 0x1d6420887950ee1 0x1a0433f82c70936 0x1dc64a283ec8937 0x1aa237ec6fd001d) (w 0x237c31785bd15be 0xb743028aa10d32 0x210c3e7865d11ca 0xb8456389458886))) (q (q (w 0x226438f86db11d2 0x1adc45683e10696 0xe041fa849a94c3 0x26d431e86c50baa) (w 0x23a442187cf0b7a 0xb8449982050db6 0xc9c1a588990e3e 0x1adc456844307c2)) (q (w 0x26ca24dca610452 0x6f41f6493394be 0x21143e88aae94eb 0x1dc64228770955f) (w 0x2abc3b8852b1265 0x2b661fe85e0958f 0x239416e8605158d 0xf841a7871f0936)))))))) (q (q (q (q (q (q (q (w 0x8fc2f7449b94c2 0x8fc55a8770847f 0x126c47085ff086e 0xf841a7871f0d7a) (w 0x2abc5508770847f 0x17fc11f88e505ba 0xd3c38f849b11c2 0x1af41b6423f87c2)) (q (w 0x84404e802302a2 0x17b421f843d042a 0x197447085fd0bd6 0x1b9c37888e911ca) (w 0xf8640788450fa2 0xd9c011838b143d 0x2a5c21e821115a6 0x17b429685350a2e))) (q (q (w 0x17f435f86ad0bd6 0x197432c88e111c6 0xd4440788450fa2 0x1da24dc6d911d2) (w 0x1a7c1c583890966 0x180c16e869907d2 0x1f441f0849b11ca 0x29ba1f0c351108a)) (q (w 0x239446f849b89ca 0x8fc46786f10de6 0x1dc636d871f87c2 0x2ab250fc2c30d01) (w 0x238424d88df0a5a 0xf843b888e90bfa 0x237a24dc23f119e 0x126c35f852d140e)))) (q (q (q (w 0xf8411f88cf0c7a 0x9621f0c3510e3e 0x2aac02a837315a2 0x14b429a86ad0712) (w 0xb7435f83e907de 0x1c7c1f088e50c06 0x8fc40788450fa2 0x12cc34f43e186a2)) (q (w 0x159446e449b8d32 0x6fc531851a8e3f 0x1ac22d7c3e70b5e 0x5440114771870e) (w 0x27454b836d04e6 0x9042f9843f087a 0x238c3b885af05a2 0x1f4432e865911c2))) (q (q (w 0x298635b880f108a 0x1adc40786bd0b5d 0xf84370867b0dee 0xb0c31e868094c7) (w 0x19ec37b8a6114c6 0x29861f086e111d2 0x1c5e03187950e2d 0x15642ad8949152d)) (q (w 0x169c2c3856311ba 0x203c42287d10b4a 0x54408081a494c7 0x84404e80230372) (w 0x17b421f843d042a 0x1f4432e88e10bd6 0x16ba556c80f108a 0x1adc50f880f135a))))) (q (q (q (q (w 0x19ec1f086f7155a 0x18f453086e111d2 0x1b4c18789ae8b5f 0x29860b682fe943f) (w 0x24da556c3830d8e 0xd2c3584aaf8746 0x33c1c182fe958f 0xf8456385ae95a7)) (q (w 0x1bee37d89568b5f 0x24a41b589490ab1 0x1b0c2b1856511ba 0x237c40788450fa2) (w 0x2a6404e4949870e 0x9ac1398271036a 0x18d4471836b07ca 0xe1c39289490c5e))) (q (q (w 0xb7440788450fa2 0x25262c686d487cb 0xac41894957874a 0x15ac0314a998566) (w 0x1b1436183830702 0x2b861c186c695bf 0x19240314ae38ada 0x1c4456f8ae58c8e)) (q (w 0x2674044871d0f4a 0x255c42187cf101a 0x2b8c170832d1532 0x132c088845495cf) (w 0x1c6c39e8089035a 0x1c3c38a87a30f36 0x15ac2ce828b00c6 0x1b1436382ff05fa)))) (q (q (q (w 0x2b9c0d383e706ea 0xb841968a9915c6 0x1f3c40683e51132 0x233c4ab82dd1086) (w 0x23a437a88df047e 0x239c2d788e50dd6 0x2ba635b88ad07c2 0x1b04031828b05f9)) (q (w 0x69c2d34aeb8ad6 0x18c1ba849f07ce 0x2b7c57586c70702 0x2264170832d15c6) (w 0x1c743d2871107ca 0x1b441d1858b0112 0x1f3c4068ae90da6 0x237c4ab82dd1086))) (q (q (w 0x239437588e90dea 0x22b41f088e70b5e 0x2b0c2f643e58d6e 0x238422a85f9021e) (w 0x167404486710996 0x255c4068ae71532 0x1e8c38d86c305c2 0x1f3c4218adf0e1e)) (q (w 0xe8c2c5808895d3 0x1c6c57486d30da2 0x203456f870f0f46 0x1c3e4ab88430f9e) (w 0x1c743d2871115c9 0x1f3c406871b8112 0xb8454c8ae31086 0x1b0408882fe95cb)))))) (q (q (q (q (q (w 0x130c265859f08aa 0x255c5738ae50b16 0x162c38d4ae585c2 0x2b9436986d10746) (w 0x255c42187cf101a 0x21ac44c870f15c6 0xf94193834f0696 0x1bac37a88e911be)) (q (w 0x8fc46785af11ca 0x1adc45683e111ce 0x16be47486db07cb 0x27403b847d0c49) (w 0x18bc0cc817111c6 0x1a0c34289290cb2 0xfac16182d105ae 0x21143e8838707d2))) (q (q (w 0x1c3e2d783e5101e 0x1c6e1f781a714c5 0x1bee4ab8ae30df5 0x238c38d82c30d0a) (w 0x203433286630cb2 0x16bc1f288430f9e 0x233c272870f1132 0x1c6e35b88ad047e)) (q (w 0x69c2d2858b0df5 0x1a0c1618ad707de 0xb84196871b0cfe 0x2034272870f1132) (w 0x16bc1f288430f9e 0xf84473823f119e 0x22211fc6b7115a 0x267455746fb94f6)))) (q (q (q (w 0xa2c4ab8ae30da6 0x2b9c17e86c5092a 0x226403b82e1065a 0xe1c1c58389034e) (w 0xb741f483ef06ea 0x21143e8823f11ca 0x22b442187cf101a 0x239c2d783e50d6e)) (q (w 0x10fc26a423f87c2 0x13bc32c88e308fa 0x1dc41f446b791c2 0x272387c3e107ca) (w 0x6f40dc80770d6e 0x1f44362837507d6 0x18f432e880f108a 0xb5c16885af07ca))) (q (q (w 0x16be11f88df0e1e 0x16be2d783e51579 0x1b1235bc16d0d8d 0xe2403b84fb147a) (w 0xb741f483750716 0x8fc46f85af11ca 0x2b1c1f288450fa2 0x9ac1b5423f87c2)) (q (w 0x192c326807687c3 0x16be066811487cb 0x2b7c31d863900c5 0x22438e87a50e22) (w 0xfaa31dcae30cda 0x14409b470f82e2 0x239432e8a668e23 0x238411f83b111d2))))) (q (q (q (q (w 0x263c1b4862c8e37 0x238c38ec8dd0912 0x1b4c36a86670b0e 0xe5c38d86f511be) (w 0x21141d683af013a 0x23841d888e9101e 0x273404e4771847e 0x203c42283ad075e)) (q (w 0x1dc4533c5fd14c7 0x12244f44a7b847e 0x1b542c3871c93d3 0x196438ec8e3072e) (w 0x21141d683af013a 0x8fc1d888e9101e 0x2af62448624955f 0x23a41cb8aaf0da5))) (q (q (w 0x2abe472823f0762 0x1ac2563c49d0cfd 0x14bc08380c30616 0x8f440785190a42) (w 0x2b9621f8adf8be6 0x21141d683af013a 0x29ec1e783ab101e 0x27343b8823f07a2)) (q (w 0xeb41d7809d0ee2 0x237c11f880f108a 0x7dc1894a7b955e 0x298a574c5ed15cf) (w 0x8fc53d87710bf2 0x274333871c8ee3 0x203c42283ad075e 0x238411f83b111d2)))) (q (q (q (w 0x298e0dd83f08e3b 0x23a41cb871d0da5 0x2ae238ec23f0762 0x15412c8257053a) (w 0x1a6435685410a7a 0xb741a886030d7e 0xe2c0de83f094f7 0x1a741f288e29573)) (q (w 0x2bae42287d10cce 0x21ac1c381bf12f9 0x22b454a83311132 0x1b4a54ac23f0756) (w 0x23a41cb8ab915d6 0x27427a82dd0762 0x211411f83ad075e 0x3b44904ab9901e))) (q (q (w 0xc4c18a840d032a 0x18bc2de85d50daa 0x20344a2869d119e 0xb7447088430f9e) (w 0x21ac44c86d305c2 0x2a5455c834f0696 0x237c27a8a7b11ce 0x12f41cb87d10e3a)) (q (w 0x21141d683af013a 0x22b41d888e9101e 0x23843b8823f0756 0x299c11f471b8e36) (w 0x2b7c2f5471d8e36 0xebc04e8387087e 0xeac4078845075a 0x2b924a2c71b047e))))))) (q (q (q (q (q (q (w 0x2ba431e86c506ea 0x251444c82e1065a 0xeb41d7809d072e 0xeac456880f108a) (w 0x251611f88e70e36 0x7dc533c43f0be5 0x2abc4a288de94f7 0x299a38ec8e50e3a)) (q (w 0xb841938ae90486 0xe5c38e834b1132 0x21141d683af013a 0x8fc1d588ad101e) (w 0x13442f5471d8e36 0x1c7416e85f90d3e 0xebc04e87710e36 0x8fc4078845075a))) (q (q (w 0x13b6276846a847f 0x275238dc0510269 0x12a4539471d806a 0x25160558aaa8ee3) (w 0x7ba0f8c03303e1 0xcc0f941ef8066 0x107e01a841e83e7 0x107220dc0350835)) (q (w 0x114111441d806a 0x89e02282268447 0x3a20fac03303e9 0x11411040e98062) (w 0x89602282248443 0x702083c043020d 0x10402a41c18156 0x14e020805280ab)))) (q (q (q (w 0x39a16fc0ad05bd 0xc407240e78062 0x38e01880e281cb 0x140a280c0af0a01) (w 0x2bc27f4503815e 0x15e020805689ff 0x1412220c0470881 0xd44e44505815e)) (q (w 0x270602389c09393 0x2b424eac0af1505 0x9c0274a738522 0x13a605384e8809f) (w 0x352275c0a709d5 0x9c02540d58052 0x136013804c8097 0x1042273c0a709cd))) (q (q (w 0xfc2154411805a 0x10a601f84288857 0x81a105c03d0415 0xf41044207807a) (w 0x3d601d80f48413 0xb1a0f2c02b03c9 0xa406942c7814a 0x34601480d081a7)) (q (w 0x6b20d7c0a3035d 0x29416641ad8146 0xb2605282c8859b 0x3ca165c0a50595) (w 0xc9c4f640f38076 0x1b7e37586de93db 0x29b2541c3451509 0xf44904a6d8036))))) (q (q (q (q (w 0x1c06380800e9243 0x3a382c705001d 0x1c54031400f8e0e 0x1c4e38980628e0f) (w 0x222031c71900c5 0x1c8c04447158e42 0x1c663c4850a8113 0x142a390c78d0a15)) (q (w 0x1e2c28547238f0e 0x1d0e3d187428a17 0x1d823a5c7a30e95 0x1e8c39147618f46) (w 0x1cfe3d2873e8e47 0x1dea3a6c7a50e99 0x1e943c7477b8f4a 0x1c363d0870c8f0f))) (q (q (w 0x1cba393c7a10e4d 0x1e843a0472f8f42 0x1c063d087008e83 0x1c1a38cc7a10e31) (w 0x1e6c38a47078f36 0x1df63ca877c8e2b 0x222382c7950e09 0x1da400740898f2a)) (q (w 0x18e3b48062801f 0x8a021c0430045 0x1ea40114095812a 0xde01b80228ed3) (w 0x8a020c0410045 0x11c0114045808a 0x2460488022808f 0x8a049c0930045)))) (q (q (q (w 0x1fd401147898fe6 0x1e3640880228f17 0x8a3c7c8070045 0x206401147958ffa) (w 0x1e863fc80228f37 0x8a3d1c8010045 0x207401147a59016 0x1fce41480228f53)) (q (w 0x8a3fac8250045 0x203c01147f9902a 0x8e41080228ffb 0x27200bc0170139) (w 0x6c04e40198032 0x2763d6809c8037 0x12a027c039009d 0xe4026404b8072))) (q (q (w 0x13e050804e809b 0x132025c0a10095 0xbc02a404d8142 0x14e017805280ab) (w 0x29ca02bc02f00ad 0x943b447ad8066 0xde3d580368ed3 0x1e22020c02f0081)) (q (w 0x1ed43c547898f66 0x2763da809c8f17 0x1e3a3c6c7d50f19 0x1ef43ca478f8f92) (w 0x1e6e3ee879a8f2b 0x1e8a3d0c7b90f41 0x1f343d247a38f82 0x1ea63f087a88f4b)))))) (q (q (q (q (q (w 0x1fd23eac7ed0fe5 0x1f643fc47e18fd2 0x1fd63e887fc8fe7 0x2562011c7e50045) (w 0xa5431647f983be 0x7844ad47fd8c4a 0x201e0e9831c9003 0x202e31287fd0ca9)) (q (w 0x203e02380450be5 0x204601880350a29 0x17b42f984610c21 0x101420b880a902b) (w 0x1e342b287f2882f 0x207614786269033 0xc7a410c2df0532 0x200445248258206))) (q (q (w 0x15a414c88f1196 0x10542354a738152 0x2a563438624950b 0x22444838a3b1175) (w 0x2abe02484549557 0x2ae631e86351211 0x1752568c5bf0ba9 0x243256fca7f0c6a)) (q (w 0x195c30e4ae595a2 0x2bae31a890c95d3 0x15944774ae595ca 0x17145004aed91f2) (w 0x11c021851c9403 0x2bc62fb85ea95df 0x189a579c3e50c49 0x17ca57ac27307ca)))) (q (q (q (w 0x12411b4af78436 0x18d445a4af98672 0x2bf6202855e95f7 0x2bfe198832f10c5) (w 0x2bfc43e833910cd 0x138c26e893695ff 0x138e1398a9689bb 0x2c0647e856511e5)) (q (w 0x21f2581c2e90625 0x224a582c87b065a 0x2c16582832f066a 0x1cf2583c5bd11c1) (w 0x294a584c1ad0e0e 0x643c6472f8e5e 0x2126424801b002e 0x2c2e05380a30b49))) (q (q (w 0x1152586c0bb0aa9 0x1c9c3894b0f89ca 0x2c4e09f89309623 0x24da58ac0eb063d) (w 0x13fa58bc3a1073e 0xe7418a4b1989a2 0x11dc3bc89e29637 0x2c7e1008a00963b)) (q (w 0x8dc11a81c50415 0xddc0ee82fc9643 0xdde07f831e83bb 0x247a591c4df0b3d) (w 0x169a592c1ff03f6 0x141c3544b27835a 0x2cae07f851a9653 0xb6c34e4b2d8a52))))) (q (q (q (q (w 0x213c40b8936965f 0x10ae1fa842a9663 0x176448d84a31269 0x2cd628487009667) (w 0x2cde07f8345063d 0x77259cc65d124d 0x2cee19a81dd85c6 0x292259ec1e10bb5)) (q (w 0x19cc5994b3f83c2 0x2cce0f085bd145e 0x115a5a0c43d0be5 0x7dc1184b438092) (w 0x6c00b8044968b 0x2d261348626968f 0x167a5a5c4450b49 0x1cbc0794b4d845e))) (q (q (w 0x1aa2397c3151532 0xab449b43fb87f6 0xaa41588230969f 0x2d4e59588b896a3) (w 0x8da5aac5bf1215 0xdda5abc0a1014a 0x10fc5a34b59872e 0x14cc4cc4b5b843a)) (q (w 0x14d4595499981fe 0x2d7e0e9827496bb 0x1bfa07ac0bb01e9 0x10dc2f946ff8b86) (w 0x2d8e21b852096c3 0x246a5b2c5f71349 0x19644514b678ef6 0x197444f4b699142)))) (q (q (q (w 0x16fc4504b6b9146 0x2d362c58b4c96db 0x1afa5b7c25f06c5 0x186c12f4b718c02) (w 0x2dce19a8b3e8c37 0xd725bac64913c5 0x1b4c171837b055a 0x2c006850a855b)) (q (w 0x2d439b814296ef 0xb8c0ee82ff0e0e 0x2d661a28b5896f3 0x21aa5bdc0ff0265) (w 0xe745bec8ad16ba 0x50c07a85ae96ff 0x1cc449a828106c6 0x1c5448d89a30e6e))) (q (q (w 0xe84171858b0b32 0x45a07ac39f073a 0x601480270002 0x8bc2b58b090b49) (w 0x210a2d7c58b169a 0xc9c1bb47318d56 0x268e19a833310ee 0x268a5c0c4d90b49)) (q (w 0xcd41ce88b9072e 0x199c48249a39002 0x2e1616d86a09707 0x16be49a85af1235) (w 0x1aac400833316fd 0xa2c2d74b7f9346 0x2b8c3628a490ad6 0x1eec417837b146a))))))))) (q (q (q (q (q (q (q (q (w 0x76c12f4b878ff6 0x1d2c31d814306c6 0x1c1c4f186d10e6e 0x15ac14580cd01ea) (w 0x2b8c3628a4905fe 0xb8c1bd8b87146a 0x1eec417839f0742 0xddc43140f58ff6)) (q (w 0xe741cb887d170f 0x151c07a8327066e 0x2c8e2b58b229713 0x2e245c5c6ab111d) (w 0x239a5bfcb7f1106 0x3425c4c37b16e6 0xab448d4b119622 0x28d42b581dd126a))) (q (q (w 0x1b54571858b0b1a 0x77640688430f9e 0x774194833316f9 0x2cb443b41dd9712) (w 0x2df635588b9055b 0x2df25c4c0190fc1 0x200419483350666 0xa2c5a741dd83ba)) (q (w 0xb8c524835d0da6 0xdec51a86c50ad6 0x1fec3dd882f169f 0x1b542c5858d15c6) (w 0xcdc596886296fb 0x2df45c58b8d960a 0x7765bf81dd1106 0x2df62b787070f21)))) (q (q (q (w 0x200419a86ab11f9 0x7760ee888711be 0x4625bcc18f16f1 0x23a25bfc1930312) (w 0x1aac4894b8b8d56 0x7744008890971f 0x63405d81429723 0x2e4419a8b8e831b)) (q (w 0x7760ee889111d2 0x1dfc03187ef001d 0x159451a400f88ee 0x237a5c7c8dd0fdf) (w 0x152436a4b918d56 0x1fbc4424b9386be 0x20045cac8870fdf 0x2c0451a4b9783ba))) (q (q (w 0x1aac5cb833503ba 0x23f2580c1dd171e 0xcd45808b8f9722 0x7760ee8b95172e) (w 0x2c0648d86471269 0x127c5934b91873e 0x2d3437d85af0e72 0x6c00c87a28e73)) (q (w 0x13fa593c835002e 0xe7452e4b95894e 0x224c5828a5d85d2 0x1b125cbc529165a) (w 0x2e6e1be8b998c92 0x2d644494b9d926a 0x22945cb889896b3 0x1efc5c84b9790ca))))) (q (q (q (q (w 0x162c2c688330ffe 0x276402488969723 0x19cc158889f046a 0x1b4c5808b9f8552) (w 0x1b0c1be837f1722 0x20cc3ff87bf0d8e 0x162c2c6887b0672 0x2e465ce891a9603)) (q (w 0x20cc3ff87bf073e 0x2e7e19c8b9e973b 0xd741b082ef0285 0x24d41be86c50502) (w 0x1b4c5cf891b0e6a 0x2c042b5856d173a 0x1ffc3df858d0b16 0xd8643d85471066))) (q (q (w 0x2d341be849f126d 0xe8436386c30b3e 0x242580c6d5073e 0x156c545848b02a6) (w 0xb5459381050ab2 0x156a5cfc7c107da 0x189c149839502ea 0x2e7c1ba86c50c5e)) (q (w 0x69c44f88a11146 0x26744dc866d0cc6 0x1b541cb889d097a 0x15ac5c888a70da2) (w 0xe841cf8b010ac6 0x293436a8a7d1126 0x1efc44e8b9706c2 0x229c44c88330ffe)))) (q (q (q (w 0xd860ee88a506b2 0x2c6a5c8c3b3164d 0x19243fc4b1b85d2 0x8bc2658454972f) (w 0x22643558360973f 0xe7c48d436183ba 0xa041ae4ba18742 0x2c02140c37d0d8a)) (q (w 0x1ffc3df86c706fe 0x226c2c385651066 0x7744538361113a 0x2e8e12d862686c3) (w 0x27aa5d2c04b08a9 0x22b24f5c2e306f2 0xde45304ba7949a 0x1c543c9859286f3))) (q (q (w 0xde617183788b27 0xfc01c8b0f1011 0x115421584568f27 0x1634599442b8092) (w 0x31407144578b16 0x86418e4b0f82e6 0x2eae0f082329753 0x17ca5d6c039007a)) (q (w 0x1245cf4baf843e 0x169424e85a09763 0x2ed659986d29767 0x265c2c68ae3169d) (w 0x20bc2a380f50daa 0x20043f787fb0f76 0x3d419a8b8c81eb 0x3d607a83351106)))))) (q (q (q (q (q (w 0xdec07a8b73110d 0x1fbe400888e81eb 0xca445c83330559 0x239c07a888f0fde) (w 0x116420d40f581ea 0x1aac07a42ad8806 0x2d3e29889248fdf 0x2b8c362856b16e9)) (q (w 0x125bac37b146a 0x76412f4b8d86f6 0x29c26e4bb786c6 0x1c5c313885289bb) (w 0x96c332825f0ea2 0x2eee19988009773 0x2ef6014802b0605 0x2efe16286450d01))) (q (q (w 0x256e4ad8b79176d 0x1bc41bd8aa30d89 0x3d607a83610fde 0x256a3f7c2c70d09) (w 0x1c5c3a8837b05c6 0x2de62de890692b7 0x2dca5dbc70d0e25 0x77c5494bc186f6)) (q (w 0x106a5e1c76d126a 0x2c0a5e2c4050952 0xe745ac4bc78402 0x2f262998b2a96b3) (w 0xd141bb83b51721 0x2e4421f85209723 0x2d9444f4b9181fe 0x19c45cd8b169797)))) (q (q (q (w 0x29f4580856b1796 0x227441987ff0f7e 0x2e6c2d74bcb912e 0x2f2e5e586d0979b) (w 0x1b441d08bb11739 0x2c8c5e68a7d1646 0x227443d8bcb14fa 0xe8441987ff0f7e)) (q (w 0x40c3d14b9d873e 0x10dc4e58a0f0a42 0x14944994bcb8bee 0x24ce5e5889f1132) (w 0xa1c5e6c37d0d89 0x2e43544bcf8596 0x2c9407582ef022e 0x178421084230a42))) (q (q (w 0x2c8411a85bd0092 0x24cc44b8049179e 0x1d1c5ac88650672 0x1b3c37d8a530ea6) (w 0xe7c4498b9d0b16 0x227443d83a1073a 0x229441987ff0f7e 0x24ce36a82ef8cf6)) (q (w 0xb541d9826f0581 0x4143d18b270432 0x146c21784330206 0x228444c85250a32) (w 0x2c965e5889f0cce 0x80444f89d91131 0x2c944498b051606 0x2c96452887b0da6))))) (q (q (q (q (w 0x1d4c3a38bcf1641 0x8d25acc6fb14a6 0x1245ac82a90562 0x2e444324b598672) (w 0x20cc3ff889f16b2 0x174c3614b59861a 0x177c22984550b2e 0xce40248af9046a)) (q (w 0x219459688988bbf 0x1bec3a98bcf0bbe 0x20cc3ff8b590ce6 0x1bf22efc58b0b1a) (w 0x1240768453081a 0x2194294889896b3 0x146c290842116b2 0x2a6407581f91236))) (q (q (w 0x2c1417483151606 0x225c36985df1126 0x24cc2c6858b164a 0x229437b867b05de) (w 0x1efc44e887b06c2 0x77445388330ffe 0x177e32286c485df 0x2c8c4f1493386fa)) (q (w 0x15b458b4b2594fa 0x1efc49989bf0ad6 0x228c3ff88330cc6 0x2d660ee88a7113a) (w 0x1b425c8c76f0e25 0x1b540ee88a716b2 0x1b1a5acc1dd114e 0x1b0a5cec56d06fe)))) (q (q (q (w 0x278c5e5c56b0c86 0x1bec5e7c933173a 0x1ffc3df839f17a3 0x2f4e2c5858d1066) (w 0x2f445eac6650da5 0x2d642c6858b17a6 0x1ffc3df889d1146 0x1bc40ee88a71066)) (q (w 0x24921b0c36105de 0x14bc5114b598a56 0x1e12511c1bf068a 0xa941654bd380c6) (w 0x1b4a5ebc2370466 0x2bc2dc4bd98cb2 0x7845ab4bdb8156 0x2f761cf8bd496af))) (q (q (w 0x2f7e05380a50d05 0x24025f0ca2510d5 0x2f8e3688a170cba 0x14025f2c1e114a9) (w 0x1afc258845d09a2 0x6fc1a985b50b72 0x6fc2da445d8de6 0x2fa65e0890e97cf)) (q (w 0x2fae2b38569162d 0x1b4a5f6c9a30da9 0x2dba30bc35d0c2e 0x278c4ad874b0a92) (w 0xdec5de86cf17be 0x1b4a4adc37905c6 0x7644ad835d1772 0xde431786430c66))))))) (q (q (q (q (q (q (w 0x24cc5de82fd17ba 0xb8c19a8a350d8a 0xd64414495b86f6 0x21da414cbe912b6) (w 0x20a4199832916a6 0x239a414cbe912b6 0x2fa4414895b0a46 0x2392414c36117da)) (q (w 0x117428c495b8d56 0x1176400833310ea 0x15045a9cbbb10e9 0xd844148b8d08ba) (w 0x20a65c6888c88bb 0x97a5b7c63d1119 0x20a25dcc1c704fa 0x30c071482988ba))) (q (q (w 0x2fa627d85ba977b 0x16ec09b84fd00ad 0xa5c1ca818302fe 0x15e0df834507de) (w 0x21da5f6c58f0da1 0xc9c19a83eb037e 0xd8437a8bbb167e 0x2cfe1bd83971052)) (q (w 0x26e25f7cb7310ed 0x6fc09b4bf18b1e 0x2eec02b8bee97e7 0xe5c5ed8b731172) (w 0x2cfc37a837b073a 0x15e414836106b2 0x2cfe00c801b0085 0x15c5dd852f17dd)))) (q (q (q (w 0xbfa02bc37b06c2 0xc5a5b9c0cd05ce 0x246a5ddc315055e 0x2fbe2648bdb832e) (w 0x1b6a5fac19f020d 0x3bc4904bf78dda 0x2fe615789ae9243 0x18f433f84450ba9)) (q (w 0x1462222c65d0b7a 0x24d45f74bfb8a46 0x2ff6293851897df 0x175426483f50851) (w 0x18f45ef87090eee 0x1b4c5fc81970b7a 0x1b442648445007e 0xfc5f744458cba))) (q (q (w 0x197422285e08eef 0xb9435444458b7a 0xe045cc4bdf8b86 0x60c25580769733) (w 0x2c725f7c55b0ac2 0x100430c858f0932 0x1006354854f0aa6 0xbf224cc4970821)) (q (w 0x2c762eb86198d4a 0x2f0e2738bc30f05 0xa4e1b6829306e5 0x11c25fcc39706d9) (w 0x1c43294bff8c02 0x78c5064c0180e6 0x30161d88a369807 0x2fca603c4450f35))))) (q (q (q (q (w 0x301c0114bf38a82 0xc40178b7a980f 0x17042e186f896f7 0x302e16e82589813) (w 0x302a606c1e10bad 0xfba605c02f0066 0x7845064c0f837e 0x30460c48936941b)) (q (w 0x189a609c1ab0b4d 0x122404e4c1584e2 0x29f460885a0982f 0x1eac01286cf0566) (w 0x2d3436886d50f66 0xe8c54c86d29823 0x24d460dc91b1833 0x307e311836e983b))) (q (q (w 0x308610983b30645 0x2fda611c37b0d89 0xb441604c258762 0x246a614c215184f) (w 0x162c3684c2b874a 0x14cc28d4c2d8cc6 0x25261d08948985f 0x442b185591031)) (q (w 0xdaa618c0150026 0xeec5fb4c33870e 0x1c1c3af8384986b 0x30e635787d0986f) (w 0x156c40c4c3b8f82 0x245401189bf0ac6 0xec41dd86ed0dd6 0x1ac03786e10dae)))) (q (q (q (w 0x4400a87b500da 0xfdc23a4c3d8026 0x2ee2620c4c7187f 0xbf41ae86d31532) (w 0xcb44fb8b750e96 0x943fa86ab0fc2 0x1f641bd82e90f66 0x4400a8013073a)) (q (w 0x4c0088c390f46 0x1fb43e487c5002a 0x2fcc3f44c43987a 0xc9c195832d0f72) (w 0x1fd2622c031005e 0x12945be4c478d56 0x28d41408b9306f2 0xba43d980250d8a))) (q (q (w 0x1fd2140c37b073a 0x31141404c498a2a 0x30f461d85950fda 0xa063e48c430f8a) (w 0x153c1cb813906d9 0x982621c5870daa 0x80c0e683130556 0x176420686f9188b)) (q (w 0x1eac01280b905f6 0x312e2de874b05c2 0x2f418a8bbb1855 0x9421284230df2) (w 0x174c22687b30f56 0x1aa4625830103b6 0x135c2fc879b0b7a 0x278c49a869d0d32)))))) (q (q (q (q (q (w 0xe0c31786470c6a 0x4436386c31732 0x1ecc00a8013004a 0x8a615c32d05c2) (w 0x540098011137e 0xe043238c1c9897 0x1b0c5718957169a 0x1ecc3d580250d8e)) (q (w 0x2a8260ec32d05c2 0x30ac3d28c4d8c0a 0xb7460e87d90dea 0x5400980111896) (w 0xd6461e87ed0f8a 0x14ac2384c1d8502 0x30ae01a802f09fa 0x1fd4625c5250a29))) (q (q (w 0xc400a80130022 0xc52627c563006a 0x177a628c3a501de 0x4462445df8702) (w 0xd401880150026 0x2eec48d4c498ac6 0x312429187d098a7 0x3340604c49983a)) (q (w 0x2f7c2e086f901da 0xb843d580250d52 0x8242cc89b898ab 0xc5c5dd81151236) (w 0x1754206872301da 0x1ecc3d582ff0d82 0x1a8c3a2856505c2 0x13640868c5298af)))) (q (q (q (w 0xfe41fe844d08a6 0x9462b80b90e02 0x43617087b30f56 0x434005800d0e41) (w 0x24d42b287cd18aa 0x2e64031871313c6 0x1f642b680250ad6 0x14a43dc410d8f66)) (q (w 0x278c3998145021a 0x1fd428a8b9912ae 0x1f642b5856d0aca 0x30742b18c4f1892) (w 0x4c01280110452 0x1ecc01a8031002a 0xa041ac8c3d0fda 0x4ba086c7c5065a))) (q (q (w 0x6fc29c809d033e 0xdb43ec84bd04e2 0xe5c2d7891b06d6 0x24d405983151776) (w 0x1fd425087a90df2 0x2cf42df85c30b82 0x9400886c1181a 0xc401780150026)) (q (w 0xc045cc87b30f56 0xb8417e838306ea 0x5163dc832d03c2 0x10043c685710a29) (w 0x1fd406885390172 0x5400980250022 0x1ee43d980350062 0x2cc5dd87388803))))) (q (q (q (q (w 0x1eac20087d901a2 0x191c38987270602 0xbf41c187b30d86 0xcb45cc802505c2) (w 0x1c8605a81408803 0xd6439981450802 0xb8417e83830602 0x1b0a0a2c32d03c2)) (q (w 0x191c59e84018942 0xc540ca86d4983b 0x2b5c1654c49874a 0x18f41fc841115f2) (w 0x31543518c0d0bb2 0x31240a280cd0282 0x1c4c3aa87330ede 0xe0c60e893513c6))) (q (q (w 0x945cc830105fa 0xcb417083590f66 0x131c2aa414583c2 0x314e33686fa989f) (w 0x1e5262ac3751489 0x4c008810d028a 0x1f1461e87ed002a 0x8842f9410d8502)) (q (w 0xa0632c894e828b 0x2dc2086c10d1875 0x311c3f447c58de2 0x4c0088015021a) (w 0x1b544cb8592821b 0x2dc62918514929f 0x1c0201ac0350062 0x158c2da4c3d8b82)))) (q (q (q (w 0x9c41e1837298af 0x316e15d862698b3 0x12a62ec4c90bc1 0x9c41b9404b976e) (w 0x72c0e282fc976f 0x31861db87ec98bf 0x1b0a631c1b90b65 0x1bac4c64c658ac6)) (q (w 0x31a6111832498cf 0x88a635c1f70649 0xf043704c6d857e 0x31c607f89aa98df) (w 0x62c36a4c73868a 0x26bc6304c758312 0x5400980110046 0xcc12a81f7021a))) (q (q (w 0x2dec0864c61805e 0x1abc3d183370f72 0x1fd435587e1064e 0x14a400880150026) (w 0x1abc3d183370f72 0x443fa86ab0fc2 0x1b6263bc0150026 0x8bc27543c18782)) (q (w 0x31e627a869689d7 0x1ee416f812707cd 0x204418e80cd043e 0x158c1d589ab0df2) (w 0x2e644df878f13c6 0x1eac036802506f6 0x1e8c011810d0f66 0x4c00880150d5e)))))))) (q (q (q (q (q (q (q (w 0xbf4180816b06ea 0x103c3ee86a50b86 0x176c4ac85d7081a 0x1abc3d181e10452) (w 0x4c0088c770fea 0xb9437c4127802a 0x1eac01282e718f7 0x10342e085d898fb)) (q (w 0x8c31e812698ff 0x49e00a80130022 0x320626b82c30d35 0x10840fb844d0462) (w 0x18bc3ee85eb0bda 0x320e0f08b3d12d6 0x1ee45bdc52916f5 0x17b40fb82330092))) (q (q (w 0x31e2642c7cd021a 0x1f2404e82ef0dea 0xeac1d983b5076e 0x8ca177c6b3021a) (w 0xc740fb89b1088e 0x434642879b05de 0x4c3e687f50452 0x1b4a177c011002a)) (q (w 0x18bc17747c98cce 0x1f72177c1e105e2 0x1fd41778959190a 0x4c00881e11906) (w 0x1f340938c77002a 0x1b843f641279876 0x1e6c01189af18c2 0x95410b8c0b03ee)))) (q (q (q (w 0x4401981270f7a 0x43401780150026 0xbbe35587d0824f 0x1ea2093c1270fd2) (w 0xd9c4fb86c50ca2 0x44009801506ea 0x1ac036806f122a 0x2dec086406d8f6a)) (q (w 0x56c2ab862480df 0x18bc31a836d0f52 0x1ac36386c306ea 0x4c00a88110ac6) (w 0xeac4d581050022 0x20442b18a350f1e 0x5435787a3021a 0x1bda3dac0130022))) (q (q (w 0x1a4e1f583e70d26 0x158c40c806d0ab5 0x4434983750d8e 0x70437080150026) (w 0x434035831f020a 0x1b63da852300de 0x1e34037c50d0ab5 0x5643f686d50b0e)) (q (w 0xe5c1d583b5076e 0x1ed429187d900da 0x44177810d00d6 0x1b609380150026) (w 0x1f42093c3b717ed 0x26bc3cd406d80da 0x302c10b81f70046 0x4c008803304aa))))) (q (q (q (q (w 0xbe086802f002a 0x30ea177cc2b0fb1 0x1b4a3dacc771002 0x1d6416582a9054e) (w 0x2e6457182310e2e 0x1ecc01281e1183a 0xcc1c3830a8f7b 0x1ef417747cd8062)) (q (w 0xc740fb87cd0f46 0x443da878f0756 0x31dc08680150026 0x88a177c67b00da) (w 0x13f434e47b598b6 0x1ef415b87d90dea 0xeac18e81f70446 0x2004606878f0c5e))) (q (q (w 0x1e6c2de8c390f46 0x43433d82ef0bee 0x443ca806d18ee 0x1042177c0150026) (w 0x2cf403185c10ee6 0x1e8c5cc8c1d181a 0x1b141ba816f0616 0xc40128033137e)) (q (w 0x18f403684430f66 0x443ca82ef0046 0x8a018c0150026 0x17fc6034033888a) (w 0x44018802f0c0a 0xbe03680150026 0x1fb4018c3b70dc1 0x2ed2017c10d005e)))) (q (q (q (w 0x9402b89eb1676 0x1e543d187b30f56 0x5400980110fc2 0x33c182406d8d9a) (w 0x9459982ef8706 0x1ef63d987ab03c2 0x178c36981ff0621 0x1eac0368b990f7a)) (q (w 0x1e54086830d0f66 0x4c00885bd0f46 0x1bac36c47bd802a 0xedc31e87e50f9b) (w 0x163460847d1821a 0x12f424487bd1862 0xdb41388155013a 0x1bd41ed87d906d6))) (q (q (w 0x7845cc896b0946 0x11143f283450f42 0x18d43d487d10fda 0x1e3c1d585bd181a) (w 0x1e541a38c771002 0xbc19e87a30686 0x43400880150026 0x18bc55e809c8f7b)) (q (w 0x16f460686350f52 0xcf43d183430f2a 0x4400a8013005e 0x116c30747d9821a) (w 0xb0434c869d0632 0xd0c1a3827105aa 0xc9222dc10d0756 0x177411187d9020a)))))) (q (q (q (q (q (w 0x31dc400878f0756 0xcf43d183430f2a 0x4400a8013005e 0x1ea43de845b021a) (w 0x200431a87e50f1e 0x1fb431785dd088a 0x1e542de8c0d0fa2 0x43419e87a30686)) (q (w 0x540098c77005e 0x164436a445b8022 0x1e8c02b806d0f7b 0x5400980110f2a) (w 0x31a202bc7ed17e2 0x4340098097020a 0x206401a87f480db 0xdb41ba86c70ac6))) (q (q (w 0x1e3c1d5806d02b6 0x1f4422d878d00ae 0x1e8c3d08795181a 0xd1c19e83450686) (w 0x1ac00a80130022 0x17740178c77021a 0x15a436340358b7a 0x1ae220852080af)) (q (w 0x1e3421a81550139 0xfdc3d2855315e2 0x4e41388c7d18fe 0x1ea41b6836b13c6) (w 0x18f431a83830fca 0x1e3c25183ab0d82 0x1a9c17185d70bb2 0x1f743d980250d4a)))) (q (q (q (w 0xd0c3ca81e1006a 0x4c008802f021a 0x305a036c375002a 0x11cc2a9878d02aa) (w 0xdac09c82710c4a 0x1b0431a87a906da 0x20043c783750c5e 0x27600880150026)) (q (w 0x170c2e08c1d1261 0x1e3c1d5809d0bae 0x1ecc3d580251002 0x4341a1879503c2) (w 0x540098011005e 0x18f4165409d98ee 0x12457c8233054a 0x1c4c3aa876f0822))) (q (q (w 0x128c1fc845b926a 0x27435185d70bb2 0x1b418080cf019a 0x1e540f087b3004a) (w 0x4341a387e10686 0x540098011005e 0x2d943f2406d98ee 0x31f463f87a50c7a)) (q (w 0x175c2ec84a313c6 0xc1417e80cf0d4a 0xd0c3ca81e100da 0xbc63b87b3004a) (w 0x4c08680350fba 0x26a2008c011002a 0x2e6400840138bf2 0x4419e87c08023))))) (q (q (q (q (w 0x1ee2008c10d005e 0x4340178011068a 0x5630186be8023 0xc02012c3430645) (w 0x2a42017c1db05ca 0x178a01ac3430756 0x822036c1ff16a2 0x2f6a04ec3650392)) (q (w 0xb8417e410d8982 0x12dc20d4323865a 0x1b0c5718adc8f1b 0x4449d47958d52) (w 0x1de00880768f43 0xf923d2c011128d 0x4454b43e58022 0x1eae008880e8f53))) (q (q (w 0x2bba023c011008d 0x4402247b38022 0x2560088094808b 0x242021c0110085) (w 0x4457940918022 0x24e00880928f73 0x2bd2271c01109c5 0x445a347c18022)) (q (w 0x1f660088b5a8fa3 0x2fba3eec011167d 0x195c45040118022 0xe7439583128caf) (w 0x1f962e786188e57 0x1fa6016802b0bb5 0x1fb627e86f50b75 0xe041d3876113c5)))) (q (q (q (w 0x191c4fe480f86f6 0x206610a85ec9023 0x14dc2d849158bf2 0x141c59a493b89fa) (w 0x12e40c18076928f 0x27f60a9855a935f 0x278a54bc5cf0d51 0x1b0c363864306fe)) (q (w 0x2bbe1538bd495bb 0x24e614e89390f51 0x1da579c7090f3d 0x18aa57ac38d071e) (w 0x31b418f4b3584e6 0x18c430e4b3b8642 0x2d1e16e8698967f 0x5c40f7823907cd))) (q (q (w 0xc741b5836d03a6 0x1c41d5833d0616 0x2d6c0b9892896b7 0x1a941804b5b8756) (w 0x13a42d24b7b8bb2 0x2f565668220976b 0xb841718a331071 0xfbc1d883949467)) (q (w 0x2b405589e097b7 0x2bc0568a3c93c3 0x301e3c184e897df 0x7325e9cbd309d1) (w 0x1d2c1728c0b84c2 0x1ec438989e30e02 0xc12608c7f1013e 0x1c0235bc3830d6e))))))) (q (q (q (q (q (w 0x1c4c3f88c1103f6 0x1b0a608c7b1013e 0x18d42eb4c178c8e 0x30c60ab83709857) (w 0x46261cc1a90b41 0x46a61dc0ef0352 0x122c2ac4c5b809e 0x1304266867e98c3)) (q (w 0x31a633986d28983 0x31de33283a30da5 0x28b605780ad1459 0x31f663b85df126d) (w 0x15fe42285710afd 0x24d2641c01d02b1 0x16ca642c5690ace 0x211405780ab0a46))) (q (q (w 0x38441a457f8afe 0x1102643c0cb05fe 0x55c13a4c89880e 0x1e2e04680670f16) (w 0x1e2c00e827302b1 0x7ca3c5c08b00ca 0x322e12c8257039e 0x2a412c81cf04ad)) (q (w 0x15944ef4c8d815a 0x32460fa81d4991f 0x21125c0c58b1701 0x7c0714c938d56) (w 0x325e2de85d4992b 0xc5264cc6af1089 0x4dc0758c8713e2 0x2b405580a9026a)))) (q (q (q (w 0x1b041d2873893e3 0x176c5dd83151732 0x1454097840b01d6 0xc8c18080cb02d6) (w 0x27c41a7883103c2 0x289c48e883905c2 0x2a404f87b10b56 0x15fc42687f10156)) (q (w 0x32645938c9310ba 0x424047808d0116 0xf9a097c8450a52 0x2b405583430756) (w 0x314463b891a8e73 0x1ce41f688391466 0x1b142b58375126a 0x19ec31e89bf0dee))) (q (q (w 0x2b4055809f0f62 0x2e6457186cd0fe2 0x2c9c2bf884d066e 0x23c046808b1932) (w 0x306a48ecc9310ba 0x20e44f8c2e118a2 0xdd42b58739126a 0x27c3d886c50d86)) (q (w 0x213457183370fe2 0x27c4f84a278afe 0x2a6a4f8c3370fe2 0x28ce33986d3055e) (w 0x17642f281db040d 0x2eee5bf844b0892 0x16342d286d509d2 0x1f94519891b0352))))) (q (q (q (q (w 0x1ce4548837510a2 0x27c441c83430756 0x1c5c49a87850e92 0x2474513864700c6) (w 0x8a43f8809f0f62 0x20b419b8b9915c6 0x2c9c2bf884d025e 0x23c046808b1932)) (q (w 0x279a39ccc9310ba 0x21040fb8b9f021e 0xdd44d283e70bda 0x17e41d38a590d8a) (w 0x198c38b88590ece 0x1b441cb856b10a2 0x265c4ce8b4d1372 0x1ce404280870b16))) (q (q (w 0x1ec441e8ae31732 0x213405680ab013e 0x2c9c097882d0afe 0x23c046808b1932) (w 0x274c2fc88588e73 0x1b4442888390cc6 0x2a42c589b9149a 0x1f962bf884d015a)) (q (w 0x70c5ee80cd123d 0x210442c830118fe 0x17fc2fc81d703e6 0x1ec41a189d31406) (w 0x2b4054809f00ce 0x4bc41683370fe2 0x22c64c8b2705c6 0x1f944a4808f011a)))) (q (q (w 0x2134649885d0e72 0x63404e41c38afe 0x246c52987350e8e 0xc5458185871532) (w 0x20e41ce8a4d124e 0x1fc404f88510386 0x27ac4a482e30452 0x22c64c8b27066e)) (w 0x4bc416808f011a 0x324c42e87390fca 0x4ec57f109a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3758301189),(2,925756),(7,17613853160288775911932482322849480708),(8,986392233786949776),(9,132506654793897),(10,9445854494552153850025),(11,927837191354343568),(12,927837191689978000),(13,927848737300267152),(17,1080970574069645424),(18,855784545857093782),(23,30789882634260),(24,2089143),(25,8855310942778535436391),(26,127006143865001),(27,106663500726279),(32,106663500726409),(33,106663500767378),(34,106663836401810),(35,109414427410578),(37,188180185631259202587132502020),(38,145140366901257),(39,145140367032329),(41,92369178460297),(42,109961364504713),(43,6107398173),(47,3219773),(49,15089778950057228369924),(53,1035941177416237206),(54,3800470662737129971748),(55,120411087610010),(59,112161730035856),(68,14942214005766452543494),(72,106663500832914),(73,106664373272722),(74,113812473921682),(78,92918464372838),(104,1243008891927830546),(105,1243022086335799314),(106,1243022086335823893),(113,810733705035423890),(114,954848893111279762),(115,954862087519248530),(116,954862087519273109),(121,1252017190694215698),(122,76775054497614274899697717),(131,819742003801809042),(134,118478235568433871456436230),(147,17114603703),(151,10268844159),(162,8523287574847268651170),(198,1270064574820999191),(214,1297054836638056472),(215,1297089471455674396),(224,1008894837821505688),(238,9371954894728304484405),(242,10773132750418941878306),(247,94569275629730),(248,98967322140834),(249,98967590576290),(250,98967590600869),(259,10846928735012546469922),(260,10847144907794660253730),(261,10847144912193109418018),(272,819750800968704162),(273,1035923583082487970),(274,1035927981531660455),(275,1035927981531652258),(279,8523489359),(287,14228611241),(320,69826572541994),(329,104466155413658),(342,128106796474565),(355,1369121227842879528),(356,11216124826914795126824),(357,1369155862660497452),(358,1369155862660481064),(367,1080961229026328744),(375,252230718607040537),(392,193137688850243785514731831302),(401,544968543952085028),(432,1144037462735388731),(443,104465954168985),(444,418867204697006109),(480,140754602647735),(496,1058450378654703789),(498,1085497818096042128),(509,45084607799346),(512,7248388165),(520,1459208065542299714),(523,1080993117480984771),(525,112163609419970),(526,116561924366530),(527,116561924391109),(532,1468216364308684866),(533,98531217794714170529488921),(544,1035941177416278210),(546,8523751527),(551,15704367109),(555,1416248422593385540852269279136796977997594628),(557,11053821626385578712083214461439447158256337813508),(558,628946082147734598495022522409),(588,1459207515786485826),(589,1153054011328929968),(607,5302198277),(608,62129655504975),(622,2292152470062705267505270049783812),(625,1058450378587398288),(627,12396644407632502292552),(628,12396716465226540220488),(629,12396784036264589008972),(630,65289632134584929007206536),(639,1008921229322191048),(640,1080978823360118984),(641,1080987069898670284),(642,1080987069898670280),(645,1801489334542024722),(703,1843345),(704,6912884786),(713,237713202851774099552966148102),(717,1040432681274597526),(725,1810577),(727,172879560826862665204785412960554242326532),(751,7583735853),(779,38387416644891793995292722),(780,445889352217042980),(781,90069069184355891866329122),(797,21103746045500031631524082702562148356),(807,16108069098),(808,15771975789),(811,8633886936558853742644),(841,628948501954980935788991545504),(859,30789882642461),(862,1548401),(879,17114734767),(892,14351864145614343290884),(893,14351918195407746891782),(894,14499438098204019703812),(895,1769969080590188548),(896,14647012050793696116740),(897,127007888842902),(898,14942159955973048942596),(899,14794631044877875544068),(900,15089787958356128956422),(902,3252489),(903,9445588753034933149851),(904,65289410679062857581273236),(905,14610163604140780027908),(906,14794640053176776130566),(907,14942204997467551956996),(908,1787978535659913234),(909,65289410679062857581273238),(910,14228742341),(911,119860995301469),(912,10404224882845128286229),(913,1751949738640949266),(914,8892186430823445373088),(915,3252501),(917,69822771565387615849340978),(919,151098332143503642042877495923767377002502),(920,2039825),(921,3186971),(922,3219739),(924,92918464372794),(927,3219749),(928,3252517),(929,3186983),(931,3252519),(933,3186987),(934,3219755),(939,1058450378654703779),(942,8892393620047616409769),(944,3187007),(946,8302007703607811686536),(948,106663500726277),(950,3219781),(951,3252549),(952,128656686538949),(954,188181697009966716149051817988),(955,1927017100693637863179502787624964),(956,3187019),(957,3219787),(958,3318091),(963,3219805),(964,106663500726289),(965,8670956109625988178065),(966,130305551278274),(967,873800593164091450),(969,109958746873863),(970,17946565859419652979909179242897866756),(971,3187055),(973,1035934577795940454),(976,1058449827690676368),(977,873797294629208116),(978,1067464723593920656),(979,118761148981398),(980,1058450378587455632),(981,127006613454994),(982,12080996517),(983,188421),(985,118760276246674),(986,8707921675158453280930),(988,1085496716369821840),(990,69825095778335),(992,8892389092255713165456),(994,1121528812863561912),(996,69826169856062),(998,17114734782),(1000,7600842276523591581840),(1002,1144020968852832382),(1004,69822808711140571769716880),(1006,7600842271575050961040),(1008,1116999371088609400),(1010,761188060142100539),(1012,884741),(1014,8892344074404938457248),(1015,91882531741305218944827432),(1017,1008912980031717472),(1018,116561252991122),(1020,59380540481577),(1022,15772237997),(1024,32439351549993),(1027,855785096552472739),(1029,131957167587530),(1031,12628943902806738094766120671671091204),(1032,6577299529),(1034,9150666051478663528614),(1036,127558852403369),(1038,129758144110765),(1040,1080993115064877224),(1042,104465954168979),(1044,76775644793424633605349429),(1060,981897980142665818),(1162,132506654728361),(1163,118760544854169),(1164,129758144274627),(1165,14462598659850004201478),(1167,1582191371073917402547305542893572),(1168,17115392637104586048578121610167451652),(1169,986402131136774339),(1170,15503917257),(1171,69826370822199),(1172,104466155479194),(1173,129207382008015),(1174,8486511134105437519910),(1175,14496096279),(1176,1541626551262151142884897198227460),(1177,7583785005),(1178,14499483139698522718212),(1179,1582216129875072045039775274549252),(1180,586854609913043118387526656144),(1181,9445818456959310536905),(1182,3800308533151081578537),(1183,114363102478407),(1184,120960977428627),(1185,111063963557957),(1186,123156108107928),(1187,14647124667723489001476),(1188,69825498406943),(1189,17114800369),(1190,7382851658),(1191,314465787518850522659967598598),(1192,129206173786275),(1193,2711877),(1194,16711852182),(1195,69825498374175),(1196,7248601124),(1197,16712073328),(1198,1153045213625262240),(1199,1148541613997891744),(1200,9445818437715239444640),(1201,3252551),(1202,127558852616358),(1203,30789882757125),(1204,828762948092846230),(1205,6912770084),(1206,843781),(1207,495452590436900937),(1208,6510305340),(1209,9187564043772244574344),(1210,123709756711066),(1211,70124486727690471777525896),(1212,129207314702490),(1213,117111277412505),(1214,9445818436615727816864),(1215,127558852665545),(1216,15101239446),(1217,104465887043734),(1218,69825498669118),(1219,140200283381914),(1220,1040432681274646678),(1221,9445746390018148270233),(1222,17181958327),(1223,129207314800794),(1224,9445818437715440771232),(1225,96114288555730745097109534),(1226,7584145444),(1227,8523472958),(1228,127007083389081),(1229,1153024870512320663),(1230,69825498570784),(1231,14295834774),(1232,927846537807249552),(1233,9150157052351189786665),(1235,1148521271623344282),(1236,127558852468905),(1237,102816686727318),(1238,1548396),(1239,1067474620406661264),(1240,6912786470),(1241,7382818886),(1242,69826572509254),(1243,1884165),(1244,69825901346895),(1245,2693476858882863341588),(1246,252231819259576340),(1247,925788),(1248,1035941177416278213),(1249,2089209),(1250,508960090515644448),(1251,279255616047169562),(1252,121510263562434),(1253,15571148995),(1254,15571149007),(1255,104465886945446),(1256,127558852403363),(1258,1067476271016558792),(1259,2271904730338006148787891343589382),(1260,15503892681),(1261,7584178268),(1262,9445881463366983557145),(1263,876636),(1264,1153061704957386897),(1265,14315015698961427202052),(1266,127007083511977),(1268,129207314800733),(1270,9445881463366983557173),(1271,279253966913970198),(1273,6752301057431987060872),(1274,7584178244),(1275,876604),(1276,463924642386993193),(1277,7181402172),(1278,120960977199251),(1279,9445579743086698168480),(1280,69826169856038),(1282,508966138030923824),(1283,508967238280945737),(1284,572015983461154886),(1285,8634062628077853401235),(1286,59380808982569),(1287,1044962120432017571),(1288,127006882062499),(1289,436900846270406681),(1290,12818833502),(1291,69826572542046),(1292,252230719546662932),(1293,7969930299079092404295),(1294,1548380),(1295,4685981961960171184183),(1296,60480052191267),(1297,123707340300424),(1298,2693476858883266084889),(1300,508960090515800137),(1301,69826572509278),(1302,1153058409979633809),(1303,59380540547113),(1304,130299040538665),(1305,8523669551),(1306,6174498869),(1307,17114800318),(1308,7584145476),(1309,56629546901545),(1310,1153054009718079597),(1311,1941596),(1312,1053937981860438183),(1313,140204444147857),(1314,1810492),(1315,7584104516),(1316,270248416993779748),(1317,8634062628077853696147),(1318,69825297080375),(1319,69826169856094),(1320,193132549993065123368197554182),(1321,14610172612439680614406),(1322,7584178212),(1323,127558852354211),(1325,1085494517279367277),(1326,972847342460272695),(1327,1769543),(1328,3431364644477501587485),(1329,9445579743636118282393),(1330,2089147),(1331,15503843494),(1332,7010609521507941220505),(1333,104465886945319),(1334,1040438728521400472),(1335,7584202832),(1336,2089201),(1337,13423149193),(1338,9445746380121671336093),(1339,14295375924),(1340,117107719594035),(1341,15503843367),(1342,6510329885),(1343,15705358435),(1344,102266795630643),(1345,12282224793),(1346,65289853509024612403929224),(1347,62129789821008),(1348,508965588677959753),(1349,1040435979809480854),(1350,571990141984759834),(1351,127006345191593),(1352,1040435979876753577),(1353,11953976590309819449348),(1354,1157557611157856458),(1355,59928887050277),(1356,499930348655099951),(1357,7382818854),(1358,8302021225953847664790),(1359,69826371133531),(1360,1085495068646252720),(1361,16107864173),(1362,1058459725174702275),(1363,14497210563),(1364,9445854480807251869865),(1365,9371981917425580884038),(1366,30789882757149),(1367,360328107062009881),(1368,7584096347),(1369,13490503833),(1370,15101141190),(1371,15503794329),(1372,16108044397),(1373,855785096082620524),(1374,129758144454863),(1375,15705210940),(1376,15705211069),(1377,752131927787847702),(1378,15503794345),(1379,508967238280912973),(1380,7248552027),(1381,15571148871),(1382,855787295844130979),(1383,508967788036612144),(1384,7248633924),(1385,252230719546564633),(1386,1058450378654703791),(1387,252231819058356271),(1388,495452590436933699),(1389,188188649182078809048271159300),(1390,117269973881143292569190404),(1391,128658296365124),(1392,6174449693),(1393,6509994013),(1394,139653681233988),(1395,752135226389880882),(1396,4169450608248899780682),(1397,139653681234029),(1398,1053965472737607773),(1399,69826572066863),(1400,132506654941382),(1401,13540261456164526620678),(1402,918838240383246480),(1403,127006881996963),(1404,4464440855001540362265),(1405,128655075156022),(1406,990912327766794394),(1407,819747501359702073),(1408,2576106208444534735195751757955076),(1409,279255616248537126),(1410,819754099503210553),(1411,15436775523),(1412,188180185373013794954013704196),(1413,6510329873),(1414,3468397758508429402131),(1415,98966449619093),(1416,188180185188519328770460614660),(1417,123875410563966681466545386598760192196612),(1418,104465954168855),(1419,21103076649220553042591711637287256068),(1420,1008921229187940551),(1421,571989592027619350),(1422,486421748863377444),(1423,572015983460802601),(1424,727939572774482331711354249224),(1425,53332622811209),(1426,117269383594347829699674116),(1427,927840490963058740),(1428,53882177216562),(1429,14497013913),(1430,14295687321),(1431,1153054011597389997),(1432,4665206772184756009858194104090628),(1433,1416248422593000071080116403602661934895251460),(1434,1062978718233223331),(1435,12752183449),(1436,572019281995718711),(1437,8486331036854419472534),(1438,59378191736873),(1439,508967238213845066),(1440,15503745190),(1441,360328106927792153),(1442,752131927318011940),(1443,1153054011597586601),(1444,129758144077987),(1445,3579091728801565548576),(1446,69825498677327),(1447,16711999689),(1448,499930348118155300),(1449,8855121764100556103721),(1450,136355146301539),(1451,30789882683409),(1452,15503990985),(1453,846779546565255325),(1454,16711606425),(1455,837765199746654375),(1456,15503794342),(1457,15503794326),(1458,16175128777),(1459,12212095882857438904326),(1460,8855491096657959706676),(1461,8855473082259450224692),(1462,128654940856372),(1463,131952670515240),(1464,1013430876733210772),(1465,270246767524782099),(1466,14315110282801616912388),(1467,219908366032931),(1468,139653412798563),(1469,306275564543836180),(1470,237712598388855283939478208516),(1471,283757564930498568),(1472,572010484292198432),(1473,9150620958301275152491),(1474,9445818463007429755053),(1475,7010591510957654343704),(1476,614080526323379183558149144696),(1477,17047691390),(1478,7583785013),(1479,15033368672),(1480,11990725945674023698436),(1481,38386826277023841251713074),(1482,1008921229322182856),(1483,6912581673),(1484,434221),(1485,483373),(1486,6510043165),(1487,572018180873592840),(1488,118479416146543790858043398),(1489,15839617067),(1490,9740241199025705254936),(1491,954863185084268603),(1492,855785096552505507),(1493,252230718942658568),(1494,30789882683399),(1495,127006882062511),(1496,4685972937716472815641),(1497,53332622811168),(1498,831929559901816485899783438368),(1499,1058450378587496602),(1500,1342130966160039973),(1501,26856241207737213196321596279984599580161209524249),(1502,810733705035440277),(1503,62129789313065),(1504,66524413337641),(1505,17946525254988178066505564971363074052),(1506,13624737989),(1507,3800308534800416170025),(1508,13490380953),(1509,7584096333),(1510,7248240685),(1511,14315182361286778421252),(1512,2292152469156490527147413066530820),(1513,2271830445472209030954462866440196),(1514,57430913249739798144680103),(1515,91882494613610099357548552),(1516,69826572542014),(1517,5192928265083397361825749996404892),(1518,69826572148783),(1519,5503361059),(1520,64078676578567315838517284),(1521,1053968765165641822),(1522,62129588052009),(1523,1153045214430691481),(1524,77380144799410672119685280),(1525,21103380922507342615674549332615413764),(1526,69826371084367),(1527,140753662779501),(1528,69825901322319),(1529,9187491959788853690504),(1530,819740354534367378),(1531,17114603710),(1532,103366643630143),(1533,15101239494),(1534,16711852230),(1535,75264524574546076341141640),(1536,15906717853),(1537,59380808982573),(1538,17114800315),(1539,14462751801482010001480),(1540,1751954682080706564),(1541,49515893021059882311932294552961187875),(1542,59380205002793),(1543,9445746380121402900633),(1544,108511565152415330920439503667247054988554546639503378),(1545,436899746758762521),(1546,129758144192687),(1547,753741),(1548,571987942693027887),(1550,5167816745),(1551,71637525696216612669448346),(1552,828762948495548566),(1553,7248240693),(1554,17114603707),(1555,855780147877716134),(1556,1040435979272667305),(1557,7181451300),(1558,69826572460111),(1559,13490135190),(1560,986391685037899923),(1561,104466155479210),(1562,17114603679),(1563,188185324230183448801647394820),(1564,436900847075713049),(1565,3578920582117436104712),(1566,14647160669581399343108),(1567,12175256455500821782597),(1568,12175351037690066329669),(1569,56826413176181623748255826),(1570,405634195730033641538971163176512285605923),(1571,136902218104978),(1572,571987942693027871),(1573,990909029500354708),(1574,1085491218744737961),(1575,4095600572761775923226),(1577,963155738054457713162245505030),(1578,1810621),(1579,1153045214161797213),(1580,1148547110146531482),(1581,79791760677935711219032084),(1582,495452590437032015),(1583,270246767524896803),(1584,129207382008003),(1585,1013430876934635679),(1586,1810540),(1587,17114734775),(1588,69825901084719),(1589,104465886789671),(1590,1035932928931324066),(1591,17114292407),(1592,102816686727321),(1593,12550856857),(1594,8523096095),(1595,69826572116015),(1596,9445818463007429894351),(1597,117570471166459235906142212),(1598,172882219323493333971586247416082400854020),(1599,4899495972),(1600,1085497268138287153),(1601,837759151493054619),(1602,14499559726731785011204),(1604,1035941177617612999),(1605,70124486750212318741995656),(1606,1044936279962443921),(1607,7181443163),(1608,6641602579141110317219),(1609,2039953),(1610,878300893853974677),(1611,7248601156),(1612,1482897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456873,get4 s2456873 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456873 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2745ba8a330df5 0x1ec439c89490fca 0x15fc42687f1013e 0x2340458c99164e) (w 0x18d4608409d811e 0xc0414680cf019a 0x77435383f905fa 0x16f4036857f0d9a)) (q (w 0x128c097882d066e 0x784649885d12d6 0x2c9c04e8831145e 0x23c046808b1932) (w 0x6a42c685a48387 0x17843388b3309d2 0x1be43c283f518fe 0x1aa44f1806305ce))) (q (q (w 0x2b8c5cc844517be 0x21343f8809f0f62 0x16f4097882d0afe 0x28bc0f0896b0946) (w 0x3264593809d1062 0x70c047808d0116 0x1aa40668c3c8387 0x2f7c0f087f10602)) (q (w 0x2744188c1d0e26 0x20b419b8b9915c6 0x2c9c2bf884d025e 0x23c046808b1932) (w 0x1ec404f8c9310ba 0x216452d884083bb 0x3034380863d18fe 0x1c4c0ee86a505ce)))) (q (q (q (w 0x2b8c5cc8c1d17be 0x21343f8809f0f62 0x27441881e10afe 0x2340458c99164e) (w 0x70e0e18851011e 0x128c1fc80cf08b5 0x176417e8301051a 0x70c35186a7181a)) (q (w 0xcdc04e883103c2 0x27c3d8812f105a 0x32645938c9310ba 0x276047808d0116) (w 0x2d82067c0eb0e05 0x1ab442e412f83ee 0x70e1958331106a 0xce441883b71521))) (q (q (w 0xedc4e741dd864e 0x20c40fb809d10c2 0x1bac30885ec88b7 0x128e04e886113c2) (w 0x20f425183db0db1 0x77409786b31002 0xc7419e8b270452 0x7dc04e8861076e)) (q (w 0x116c047808d0116 0x774521885c83bb 0x2a1a0eec09d10c2 0x2abc418445b89ca) (w 0x17cc21085ed0bfa 0x4bc42084e503ee 0x128e42c857f109a 0x130439ccaf30cf1))))) (q (q (q (q (w 0x27c077810f0b4a 0x43e2bf884d0fe2 0x1e6441e8bcd1269 0x5b437086790762) (w 0x16942d381150982 0x1134207809f0f62 0x184c33f82b1021e 0x17cc21081c308aa)) (q (w 0x216427281f710c2 0x4bc42081dd1072 0x2742ee857f109a 0x1fc404f87388fcb) (w 0x170c0e285d68e73 0xa145b98a76923b 0x8243a289350dfa 0xac43f281ab123a))) (q (q (w 0x27c3d8867f0d0a 0x184411485dd0fe2 0x2114207840d0bda 0x20e40e184a3089a) (w 0x7dc2f9842103ba 0x15fc426885909ca 0x156a3f2c12f1082 0x189c203848d0f16)) (q (w 0x1f9431789a58c4a 0x17cc2d5808f00d2 0x1d4c16347e583ee 0xac44e9c2090e86) (w 0x19fc342891d0506 0x1f9442a863114aa 0x139425186110452 0x4bc42085dd10b2)))) (q (q (q (w 0x7dc2f6857f109a 0x2d41b183a88563 0x45c18a828504f6 0x77c07682ed15f2) (w 0x22449a86fd0ece 0x1ec40d481ab1236 0x12404e87f1013e 0x247a13dc57f109a)) (q (w 0x27c3d880ef01da 0x9ec08c40ed8fe2 0x136426f840d01da 0x7f4024845508a6) (w 0x17d4418885d03f2 0x17b421082b10bf2 0x4bc42081f70be6 0x20e40e1857f109a))) (q (q (w 0x1b8c51640ed83ba 0x21140f08a76825f 0x20c419c80490466 0x2bc056869f0bf2) (w 0x2184097885d01da 0x27443086eb013a 0xa0c2b68774825f 0x27c3d88a5513be)) (q (w 0x21520eec57f109a 0x12420781dd134a 0x17ac2108455089a 0x23c33f86850552) (w 0x15fc42684e50b56 0x18f403380690caa 0xc5a13dc12f10b2 0x13942ee810f14f2)))))) (q (q (q (q (q (w 0x70c309857f109a 0x132c61d8738821f 0xac62bf884d08aa 0x70c158810f1089) (w 0x139407685dd013a 0x216431e857f109a 0x1a141548613025e 0x218401888390cfe)) (q (w 0x15fc42684e5013a 0x43e09788590c7a 0x103c32d81dd0d09 0x213427289f50cfe) (w 0x8a442c863d0afe 0x110c097827b0c22 0x43e08788550d66 0x4be40086ad1069))) (q (q (w 0x323412c86ad03e5 0x2a403385fd06a2 0x4bc41e41dd815a 0x290c41c81c30762) (w 0x774418809d10c2 0x2182097c10f10ba 0x2174097809d146e 0x1494542410f821e)) (q (w 0x2a605780a90862 0x8843628375134d 0x189c3c58b5f03a6 0x202c32a863d091a) (w 0x2bc42f985ff10b2 0x19c04780690bd6 0x2a404e8861011a 0x2a6170831680d3)))) (q (q (q (w 0x10dc03440cf819e 0x29da034c10f1082 0x3b441c81c3019e 0x1a6a067c10f1082) (w 0x175c42c862f0bee 0x16fc05780ad17ca 0x20c43578b2703c2 0x21540678b61042e)) (q (w 0x234045808f00d2 0x1a6422810f1082 0xb1a057c0210839 0x24d433f87550cc2) (w 0x1ec440884e5140a 0x15fc42685bd013e 0x81c2f240cf8c7a 0x104408c83f501de))) (q (q (w 0x198432f86fb0352 0x76c2de85d50fe2 0x1dcc4f18743132a 0x24d4385804f00c6) (w 0x2b8c3d8809f1732 0x28bc2bf884d066e 0x13e31e806910a2 0x13c2f083f50821)) (q (w 0x27c3d880630ee6 0x2e642de863d0baa 0x2134034885115c6 0xdd44f0404f8afe) (w 0x12844df409f907a 0x16f42ea80cf009e 0x2b8c31e8a2f1732 0x22c593806910a2))))) (q (q (q (q (w 0x15fc426808f011a 0x211435586af10ba 0xdd437589e0809f 0x33e61186c5107a) (w 0x1bac076c3b10db1 0x4be1c389e0821f 0xe5c4188bc71071 0xfc41f6897d067a)) (q (w 0x2b405586c506ea 0x20f4034885117de 0x13c42c86eb025e 0x21744ee809d10c2) (w 0x218437588450d56 0x1a60278859013a 0x2fbc03480cf164d 0x234045808f0dd6))) (q (q (w 0x13c42c809d10c2 0x1a631e8a2e809f 0x33e31e8bef10b1 0x1b12097c20f0639) (w 0x2744308801013e 0x2f6c1f8409f819e 0x2b4055806700ca 0xd3c04f883080cb)) (q (w 0x27b4027882d00ca 0x23c046808b164e 0xfc2032c09d10c2 0x1941a68067935a) (w 0x20b405680ab019e 0x189a032c85d009e 0x1bac42c409f84e6 0x33e032809d10c2)))) (q (q (q (w 0x33c31e8c231079 0x2340458c99164e 0xec455d41c3811e 0x218405680ab0386) (w 0x276067863d013a 0x102c06585151089 0x16ac59e8301102a 0x20f45178bd510a2)) (q (w 0x20e40f0880105c2 0xd3c1a283db1062 0x2c9c04e832707a2 0x33c33d863d1932) (w 0x20b4046808b011e 0x7ba027c065009e 0x324c027406583a2 0xa241428230809f))) (q (q (w 0x2362c589b88117 0xc82047c9350219 0x167a04ec0ff0682 0x2c0a055c5870aca) (w 0x643e840ad873a 0x70e02789a0819f 0x77644782171209 0x5c00d80190f55)) (q (w 0xac64bf827b809e 0x6400b801b0f35 0x31c5fa42ed809e 0xfd62698c8887b7) (w 0x1262229c2bb16bd 0xd0c61043f787ee 0x436053810c8933 0x2cfa251c5c51411))))))) (q (q (q (q (q (q (w 0x1f6c59844df8b7e 0x16ae0518a508aff 0x20a207ac6cd01e9 0x1b3422e465b85e2) (w 0x197e1c1880e88bb 0x1da371c0a71785 0x300a37ec04f02e6 0x184c56f470b8c6e)) (q (w 0x3d617880f48e73 0x117232dc6cd0cb5 0xba4395445d8452 0x1e2e38f86c28e57) (w 0x146a067c04f019d 0x14412b47b1820a 0x1f9602882588fa3 0x1072372c6e50dad))) (q (q (w 0x1076236846f095e 0x14623f8c1bf0b71 0x9c43d4480f8866 0x84c18e4829809e) (w 0x5dc25a8584905b 0x20c638e85610ab2 0x20d626784a70a05 0x15640bb84b10b09)) (q (w 0x4da41ac8350ac2 0x237a41cc0f901ce 0x195c44f471f8e3e 0x5c3ee46579146) (w 0x31c0ac483d809e 0x211631e88c89083 0x562426c0710b09 0x21462b0855902ee)))) (q (q (q (w 0x231242ac1e110fd 0x2166464887f00d2 0x224a42ec4ab091d 0x2722430c89505d2) (w 0x14c5ff846f0806 0x1f142d8835306a2 0x13c30084fd0a7a 0x25fe10d81d48807)) (q (w 0x153415984c713ad 0x24a4d0c6d50da2 0x53c0ab80771272 0x24e6027848b0906) (w 0x26964f1874b04b9 0x269e35686ab1131 0x17b24eec4731299 0x14b428c49e1843e))) (q (q (w 0x4040a980c893cf 0x27b629883f493d7 0x228a4f8c213139d 0xd8444a4a03888a) (w 0x1ae435a85b09413 0x28b62678b94944f 0x24251bc1a30191 0x2b444504a438202)) (q (w 0x295630286a094a3 0x2b2436189e91135 0x1594495889a93d3 0x6443904a598ac6) (w 0x11320c8c5530a9a 0x2c0a2a6c4e1081e 0x12c22a455394f6 0x139441987bf0a9a))))) (q (q (q (q (w 0x12e2108435112e 0x12c28c85290d61 0x154c197833110ca 0x2c9c44a8b9d1266) (w 0xeec1d883b9113a 0x29c445183970dda 0x224c36b89a7114a 0x228432b84de8097)) (q (w 0x159452c85d5187e 0x26fc2de863d0ad6 0x2f3c3bc84bd113e 0x2c9c3df88331146) (w 0x1bb41dd83b9113a 0x12e02586d714e2 0xedc02583b11129 0x153637a8b468097))) (q (q (w 0x224a2a9c1a10ab5 0x18143e846578662 0x1f4633388a08e43 0x16ca52cc1a30a35) (w 0x145427e83e502f2 0x1b0c20588a30ac6 0x22842de85d5088a 0x12c45383970f92)) (q (w 0x1ac252dc04f0c5e 0x189c52d8a77934e 0x229c1cb87c91142 0x24da52dc2bd0096) (w 0x5bc144856b0b1a 0x1b1436189970daa 0x2274313862f12b2 0x227c3e48a5b1142)))) (q (q (q (w 0xa8c15f82bd16c2 0xe5c41987bf0ffe 0x2c9a52dc04b114e 0x29da52cca5b14b2) (w 0xdc252cca590a4a 0x16442b74a5b829e 0x24d43c8891b0b1a 0x20440b782890e0e)) (q (w 0x18d44ef866f0bae 0x26023c8c5bf13ee 0x1bc28d4a778346 0x29dc44e85871136) (w 0xe5c36a81a30342 0x2252037c04b114e 0x156c49c893506fa 0x16342b5889b1236))) (q (q (w 0x20cc3df87ff0b0e 0x29de2b1816f0546 0x1d443d180b10e09 0x227c0eb825f12fe) (w 0x16f42e185db06ca 0x204420786a50b82 0x4e444a837d16fa 0x226c2ad848b1272)) (q (w 0x29dc2b1816f0546 0x18b431786c50d86 0x1e4445082bd0c4e 0x1ffc3df88330da6) (w 0x229c1cb89970daa 0x101c5fd47058096 0x22743828547091a 0x12b436286c314ee)))))) (q (q (q (q (q (w 0xaf4313862d0c5e 0x1e44450806f164e 0x1ffc36989970daa 0x229c1cb88330f7e) (w 0x1be52c88970096 0x18cc45047059132 0x2bc43c888969273 0x158c2ac84d312ff)) (q (w 0x20cc3df87ff13be 0x227c36a8705097a 0x1b4c32c88a30f92 0x296602588a7072e) (w 0x29de28c85230d61 0x226c2c3889d087e 0x1c143e4889f14b2 0x12c45383970daa))) (q (q (w 0x29dc44e4a59934e 0x1224269889b0b0e 0x1c1452c88a10c4a 0x12c45383970daa) (w 0xf5c2d94a59934e 0x148c28c84d10b62 0x1b0c2b187051132 0x27a444e8a590c5e)) (q (w 0x27a652c862f0e0a 0x20cc3df87ff12fd 0x227c36a8705097a 0x228432c88a30f92) (w 0x229c1cb86d313d2 0x1f2444f843f0096 0x229c1cb89e91142 0x1352025c7050096)))) (q (q (q (w 0x16ca382c43f09ea 0x2102346c5b50d1a 0x17fc4b24841833e 0x25fe0a4855a92cb) (w 0x13c24180770aea 0x84243827693d3 0x134c203848c94b3 0xd44378801494ef)) (q (w 0x29e615e8274802b 0x6400b801b0f1d 0x15dc2af478f809e 0x15ec2be807694f7) (w 0x30c0834a85809e 0x2abe0bb8840950f 0x2aee2b085210ab2 0x14642908533020d))) (q (q (w 0xa7c14e830a95bf 0x2bce0278af495e3 0x16d42dc84b10a01 0x13c00d8b8895eb) (w 0x2cc614d81f2964f 0x1da59fc5bf1855 0x2d7e02785790aee 0x642f8c0470be1)) (q (w 0x13c06780170036 0x256414682fc96c3 0x53c03b4b7583c6 0x13c1b5836d04d6) (w 0x2e561468c369713 0x1da3d0c04f0f41 0x13c02a4077809e 0x14e027805280ab))))) (q (q (q (q (w 0xf923d2c04f0f49 0x13c3d443e5809e 0x6e027801a8f53 0x6200bc04f002d) (w 0x13c3dc4019809e 0x138e02784e28f73 0x1f623e0c04f0f81 0x13c3ee47d9809e)) (q (w 0x4602780108fbb 0x29e2027c04f135d 0x265c4eb49af86d2 0xe2403b4bc38da6) (w 0x1a442da4bc78716 0x9be1378018979b 0x2b725e7c569126d 0x164437d891b190a))) (q (q (w 0x2f7449986d5132e 0x2fac37d8adc97b7 0x2fb2499c3a11266 0x2f6c4998add8cc6) (w 0x2e4c51a493397ba 0xf925edc37b05c6 0x120c03b4bdf8afa 0x156c2ac814f17d7)) (q (w 0xe4c1c8807697db 0xe4e1a289aa8723 0x1da5f7c66f18a5 0xfa41f582d702fa) (w 0xadc16f4bf586a2 0x300e0f7830a97ff 0x2892608ca730269 0x12408b4c1b8672)))) (q (q (q (w 0x14042d94c218672 0x10220bcc07302f2 0x11e623c84d5095e 0x30ae10f87d90a41) (w 0x30ee10e8a670031 0x10f421f8017008d 0xcfe19f8a90987b 0x1c4a628c48b0c49)) (q (w 0x6461e47418e82 0xecc41e832098a7 0x32161da81c3067a 0x1f52643c1030a41) (w 0xdb2644c0170036 0xd0c4c44c8d8756 0xed41d98c529927 0xed41924c53887e))) (q (q (w 0x2d040214c99820a 0x327621e80469937 0x148264fc21712c9 0x93a650c01b0872) (w 0x14944074ca385a2 0x329e18d85f2994b 0x30f413d80951942 0x1b841e383c91876)) (q (w 0xf1c1e48c3c9877 0x30ec00e8c870dc2 0xf2607c80c8878f 0x2c4a61dc2bf0441) (w 0x3f441e4b138276 0x146428d843f1943 0x32ae0f6830a9953 0x10224c5c4fd1315)))))))) (q (q (q (q (q (q (q (w 0xd140e04cad894e 0x95a657c3e907da 0xfba658c2dd0bf2 0x18f42eb4cb38766) (w 0x2fa637a8be8996b 0x178a644c0191911 0xc2a65bc1ff0cd6 0x1bd43f84cb98696)) (q (w 0x1cc03a83949977 0x68c0cf8372997b 0xf945798a5a997f 0x1ee252dc6270c96) (w 0x24ea660c0770906 0x2df2661c5710dea 0x1c742ac4cc5893a 0x2bac60688a6998f))) (q (q (w 0x2e0c4854cc99122 0x332e31a8c0c9707 0x222a666c6f50b61 0x176439c88a103c2) (w 0x119422c8518999f 0x178e2e285e288b3 0x5624e3c2e3138d 0x11144644cd182e6)) (q (w 0x335646688c519a7 0x332c4634cd786c2 0x1a7266cc0f510fe 0x11744524cdb8dea) (w 0x337615e862688bb 0x337e1e183c50031 0x2442670c26d03a9 0xa82671c90d13ea)))) (q (q (q (w 0x12bc20f4ce583d6 0x1114487446388c6 0x33a655c86c499cf 0x22fa668c0c519a1) (w 0x17f40a24ceb86c2 0x33b60f882a0828b 0x11a506c6351419 0x146441e81030872)) (q (w 0xdec4fb4cef8a36 0x22ec19688a699e3 0x1f463e8889e99e7 0x2252677c52319dd) (w 0x33de1b08cf590aa 0x18ce46386331191 0x157267cc0010f6d 0x2da44534cfb9082))) (q (q (w 0x244c22e888e96d3 0x14d41ed445d9196 0x23fa67ec5210a32 0x236c48889071512) (w 0x339c4824a89921a 0xb8c17f4ce79226 0x3406495801699ff 0x340e0bb81a102b1)) (q (w 0x341655c8a7f0ba9 0x341e28f88410ac1 0x1fc2684c09b0795 0x26468447f18dda) (w 0x342e3e488e09a13 0x28d445189db1141 0x238c68588e893b7 0x276c31986c29a17))))) (q (q (q (q (w 0x276e2ba80768c67 0x2292686c3611199 0x2442687c8cb146a 0xae41504a47948e) (w 0x199c4844d11857a 0x19644804d139206 0x562689cd130cba 0x12d42ac4d15802e)) (q (w 0x34665e2841b1a2f 0x346e45a8afb15a1 0xc9268cc4591a31 0xb5466d4d1d843e) (w 0x34861ce88ac9a3f 0xc7402182191079 0x2a044304d23863e 0x1dc5a4809090c3))) (q (q (w 0x18aa540c14902a6 0x9bc313462b84d2 0x349e1bd83629a4b 0x2272694c1b90fd9) (w 0x111445b4d2b9846 0x34be0a980909a5b 0x228a698c2650c4d 0x752699c8c9146a)) (q (w 0x28e40114d3584d2 0x24a011c2ed0032 0x5c0114a399a4a 0x34e619682fe9a6f) (w 0x75269dc8b71146 0x34f61328093041a 0xbb400c80331911 0xbb65bc8a468067)))) (q (q (q (w 0x1c42019c0170065 0x29344594a478376 0x29344644b79918a 0x34fe5bc865d116e) (w 0x219e196833710cd 0x1eaa061c0c30085 0x79257bc27b15ee 0xd3c4a247418e82)) (q (w 0x212a6a0c3e907da 0x9041f34d439616 0x1c3e0ba870e9a8b 0x1da4b3c9670f7d) (w 0xaac12f4d478292 0x19fa6a4c36306be 0x50a143c683050e 0xa5c1ca4d4b831e))) (q (q (w 0x10c02280249a9b 0x353e13781d4804b 0x994167c2cf0541 0x1a4c12683ec84cb) (w 0x1a4e540855a849b 0x10a49cc9391145 0x196c4514d51818e 0x308c44f4d539192)) (q (w 0x4841924d55918a 0x3ec41e4121863a 0x216642c88949aaf 0x224a67dccfb0a35) (w 0x196c451889f1672 0x87c18e485990b2 0x25404880329673 0x338400c4d598126)))))) (q (q (q (q (q (w 0x356e519893699c3 0x24c04a80911a6d 0x357613983729a6f 0x626afc26703a9) (w 0xc8a670cce10436 0x228444588b503c2 0x5541b94d619216 0x12a40a780769ac7)) (q (w 0x1b426b2c5590ab6 0x293c4454d679a26 0x35ae5e382a09ad3 0x223a6b6c28f06d5) (w 0x84c1604d6f83c2 0xb3e13182ce9ae3 0x7844414d738712 0xaec2f94d759132))) (q (q (w 0x35e619788ac9aef 0x16ca6bdc635118d 0xd0c1f34bcd979a 0x10142ac4d7d85ba) (w 0x214c5be44059a32 0x35fe16a83ec9a33 0xb3e5e382cf00ed 0x36061b582b507d1)) (q (w 0x29445688b3d1115 0x360e5e3836e94a3 0x228a6c2c5110809 0x2d4e44688c916a6) (w 0x14626b5c2db1ad5 0x8044564d87855a 0x11946c34d899106 0x101425a8d85083e)))) (q (q (q (w 0x14642978a6c880b 0x6c0aa856088cb 0x98c023843914db 0x99e2b0815704ce) (w 0x21326c2c1bf1799 0x121400d484d80ea 0xb940fd81cc9b0f 0x1d4c16541d983b2)) (q (w 0xe043634d8b8df6 0x35fe1d68d7e9b1b 0x1ae00d883d00d5 0x32ea6c7c3f50a41) (w 0x15cc4ed4cbb8a5e 0x2c9e00b8b2693b7 0x357a6c8c01106d9 0x36426afc389159a))) (q (q (w 0x12ac2c24d918526 0x15845af89db0306 0x55c4a0829306da 0x53c23f80769b27) (w 0x102223fc55b0ab2 0x2d7c2ad4d95885e 0xe2414a836a9b2f 0x157c31183709b33)) (q (w 0x2f1c6464d9b978e 0x21fc19788a89b3b 0x62e0c581189b3f 0x368619a833910c9) (w 0x368e1bd82e306b9 0x156a0c5c1950315 0x12443c4da5829a 0x226419688ac9b4f))))) (q (q (q (q (w 0x225c19688aa9b53 0x28fe2b18a3e9b57 0x118629084610a35 0x231a07bc0f70085) (w 0x1da6d6c8c50cce 0x321418f4daf89f6 0xe4464283e89b63 0xcf427d869509ea)) (q (w 0x10bc02346958dea 0x4626dac1031b67 0x27742ac4db781d6 0x14624eec9df0ac6) (w 0x199c4ee4db98a4a 0x2224506889e9b77 0xeac1b54dbd9b76 0x2224665889e9b7f))) (q (q (w 0x2cce3388b329997 0x14ac59789db0b61 0x238a6e0c6f509fa 0x10846dc4dbd9b7a) (w 0x18c03e8c3e9b87 0xfdc3b587730ef2 0x2534250828902de 0x2cfc4b689df13ee)) (q (w 0x110c2a38667199e 0x1dae53f8ccb14fe 0x2ed23b9cdc30bc1 0x18c63a858d0f0a) (w 0x370447c8ae31666 0x110c33d87730ce2 0x18bc3ef881b10a6 0x222c60686470c92)))) (q (q (q (w 0x36f43b589011142 0x16c23b5ca7f0c1e 0x262a599c4fd0a56 0x2ed637a898b837e) (w 0x1dda665c33d0639 0x1f2414484a102de 0x277c4fb84a31466 0x30fa251cb3f0e72)) (q (w 0x13f46664777898a 0x163447b8ccd8a56 0x1dfc3bb894d17de 0x12840b7806313c6) (w 0x277c4fb82890ac6 0x205c4278b3f0e72 0xe12667c5470fb6 0x1b4436a866d162e))) (q (q (w 0x5bc3afc7070ebe 0x277c4fb81df0942 0x213c1788b3f0e72 0x222466787db102e) (w 0x333e3b5860f1b76 0x333c3b586af11c5 0x19614880648ed7 0x13a4667cc750b49)) (q (w 0x18c49a87851236 0x305e2b58c169b7b 0x37042d8864d13b5 0x370e37a84fd0a56) (w 0x20cc5abc33516ad 0xfc01e85e49b8b 0x191c2008c968bcb 0x371e2b984ba8803))))))) (q (q (q (q (q (q (w 0x17526e4c64b0906 0x19cc54d4dcb894a 0x370c3b54dcd83fe 0x20946914dc38c1e) (w 0xcf4219842f190a 0x1b1c0b385a69b9f 0x1e042b684e91ba3 0x163448d86fb126a)) (q (w 0x25b422188df0b16 0x10046e685bd0bca 0x4526e9c843172e 0x19ec6e94dd581d6) (w 0x375e27485a69ba7 0x220c6e18dd30c1d 0x37662028dc89ba7 0x8c262acc550b6d))) (q (q (w 0x2d4436982a7055e 0x2d466e988e0854f 0x2b52579caf31711 0x2e7458b4ad5978e) (w 0x37344dc8dbc9ba7 0x237c2008a7d172e 0x110c33d880d0f9e 0x350c6e18b510c1e)) (q (w 0x2d464418b511b86 0x23826e1c55706e1 0x370c3144b5196a2 0x370e5e38b5f04d6) (w 0xb6c1358b4919d9 0x2f1c3578dc317da 0x33b61cb8b889693 0x230c5cb8ae308ad)))) (q (q (q (w 0x1abc1b08dc5112a 0x16f42f2896d0da6 0x115c367877288af 0x1dac5a88cc31692) (w 0xd8222bc5bd0c1e 0x2d2443f87738d5e 0x1dac5a88cc308ae 0x1abc67b44578c1e)) (q (w 0x19345af8bed12b2 0x2d4466184570c5e 0x12ea22bc60f0ed6 0x120c27c84190aee) (w 0x2d265a48cf78c96 0x330c5a487731189 0x1dac5a88cf708ae 0x116428a44578c1e))) (q (q (w 0x19345af8d970dfa 0x2d4467b852508ae 0x183a22bc60f0ed6 0xdd41b544599986) (w 0x158c5af86c704d6 0x2d260b683048dfb 0x36f26e1cae3126d 0x2e5c20089b914fa)) (q (w 0x37765e38b889bb7 0x33dc6ee4ddf9186 0x17944b68dda9bc3 0xe5c6ef8dcd0b7a) (w 0x33dc2218dc50daa 0x225267bc3610cf6 0x1abc67b4dc598e6 0x1dac5a8845708b2))))) (q (q (q (q (w 0xe5c6f04cf78c1e 0xeac5c44dcd8daa 0xd846e6887e9713 0x115c22c8cf70d5e) (w 0x33de307876b16a2 0x1abc1b08dcd1189 0x1dac5a8845919ee 0x366a22bc4570c1e)) (q (w 0x122c6ca4459829e 0x2d461348ce48ed7 0x2c9a672cb5f17d9 0x2c9e55e83ad075e) (w 0x284a67bc45711cd 0x24d43c2891b09d2 0x1abc67b4a1380c6 0x1d5c2418bc699ef))) (q (q (w 0x33b436a4d9b966a 0x37043074ced978e 0x1dac6c987e09b83 0xd844658b271b36) (w 0x33dc202860f1b82 0x36ec48547e188ae 0x330c1b04b27920a 0x1f845934cc38d5e)) (q (w 0x276c5f647e188ae 0x239c5af845899ef 0x1f8432683e50c96 0x116622b8b2708ae) (w 0x183c4658cc311cd 0xa8222bc45708b2 0xe3416c826b03da 0x116627d8dc8871b)))) (q (q (q (w 0x115a3f0cc150031 0x79c6b54b27847e 0x366e0a785609987 0x29b26ddc1810615) (w 0x37062458abd182a 0x28de6c98a37002d 0x189a6e4c0430a41 0x37362b88bed04d6)) (q (w 0x10046edcae31ab5 0x1da43c4858b0b1a 0x1e8e3f987a3006e 0x37043d183891861) (w 0x33941c6826b04f2 0x339413580751986 0x30c40f3879a8f47 0x1d436383751ad6))) (q (q (w 0x55424487e08fe7 0x25042ad85590f36 0x9ac3d187f30ac6 0x115c5938dcd19ca) (w 0x120c59a47a39b82 0x1b0c2b18bec8fc3 0x1e8e3d1864d0c5e 0x1fce1a781bf07e1)) (q (w 0x147a2d6c5ad19b5 0x266c2208cdb0b52 0xd0c13283cb1a12 0x18141f683f10496) (w 0x158c37a86c706ea 0x314416c85ad05b2 0x363a125c7a308ae 0x9962ad85591082)))))) (q (q (q (q (q (w 0x1e8c22b80710c0a 0x2134132424b8496 0x1e8c22b86050496 0x34c4680424b80e2) (w 0x3184349815904cb 0x1c403a857112ea 0x20ec6ed88c48d27 0x2272593c895100a)) (q (w 0x2c9a661c8c3146a 0x1ffc6ad4b278f8e 0xdfc44f88330f7e 0x162c2c68b27146a) (w 0x1b1c36186471986 0x9e42b186af1987 0x92e3d1824b0d26 0x1c403a8a8102b1))) (q (q (w 0x992349c55b18c2 0x92c2ad869302a6 0x1bd44be424b8f46 0x276c2ad817502e2) (w 0x996202845900ee 0xdc3c487691ab5 0x60465c40378f36 0x163401b81e91982)) (q (w 0xa341ba88df0b16 0x1b0c45f837f0c8e 0x1b1c22b824b04ca 0x146201bc7a30ac6) (w 0x60406480f90a8a 0x120c1fa855700ee 0x99462880370c4a 0xde22b86050496)))) (q (q (q (w 0x25fc132cabd1a49 0x120c1c887248ed3 0x156c2ac81a10332 0x1c9662887f504ca) (w 0x156c2ac814d17d5 0x115c01b87250f13 0x1da43fa40378496 0x11644ed80771b4a)) (q (w 0x330a22ccc51080a 0x1c9636386c3051a 0x1bec3b4cb9913c5 0x210c3e788991466) (w 0x2e742b588e1101a 0x9940c388df0b16 0x158c45f87890fea 0x314401b84590e4a))) (q (q (w 0x1aa01bc7a30496 0x5240a682650126 0x1564241848900ee 0x11666288b5f1b2e) (w 0x92c22b8605006e 0x16dc0b8855a806f 0x210c6ad424b93b6 0x16342b588e1101a)) (q (w 0x1b0c1be88df0b16 0x92c3f488bf0d8a 0x2e64593424b82be 0x22542c5858d0ad6) (w 0x1bc12647259186 0x1abc36187251846 0x5d40b884890b6e 0x92c5af8d970ab2))))) (q (q (q (q (w 0x1a1c31787a308ae 0xdc1f2864d0d12 0x1be04a848e806f 0x128a0b8c63511c5) (w 0x238447188430f9e 0x1f5c42584a282eb 0x5d2125c8f711f2 0x38c5b84175806e)) (q (w 0x25041c486f50fe6 0x38e16c80710ae2 0x92c2c5858d1b85 0x100451980e30497) (w 0x206c3ef89011142 0x2352071c27910a6 0x19b442788170f22 0x18d44ee87e90cce))) (q (q (w 0x93435780e2849b 0x1bd429185b081c7 0x22845cc824b0d13 0x53c03b84a70d5e) (w 0x38c5af8d970ab2 0x1f7c48084011466 0x38e12688531036 0xd7c4398397181d)) (q (w 0xde40b18327066e 0x16543448b7d0d22 0xdec20087df10a6 0x92c51a856305c6) (w 0x231c45084011466 0x214c40d87df1202 0x92e4638b9b05ba 0x1f2430f835b1075)))) (q (q (q (w 0x1fa44fb86670946 0x92c31a8d550c6a 0x18142a380e30d5e 0xdec46340e3880a) (w 0x29fc071424b9142 0x38e0ba803708ae 0x242a0bac64d0719 0x18140718037049a)) (q (w 0x1cc660403788ae 0x5d436a839715e6 0x3762071c03708ae 0xe441f4417589f6) (w 0x93616e834b0dea 0x115c0ba86d5072e 0x2e6c6e9438d806e 0x350c46f88bf0d13))) (q (q (w 0x10044b685e50daa 0xdc2de89b9071a 0x5d412640e381c6 0x38e07188e0871b) (w 0x35220bac17519d9 0x5b40b1830303b6 0x1b545d08b170e9a 0xdec2008a351736)) (q (w 0x22fc44c872585c6 0x26e440688430f9e 0x38c11f88e10c26 0x36f2071c03708ae) (w 0x20244dc86d10ce6 0x2b8c3e5883f11a6 0x5d446984011732 0xdc33d86af112e))))))))) (q (q (q (q (q (q (q (q (w 0x115c30288d501c6 0x374c2b58b008f13 0xe5c1c688d3173a 0x1f2c5cd89b90daa) (w 0x22f446a883f1012 0x26e4392438d8c0a 0x20fc40487cb0c26 0xe3444b88bd11aa)) (q (w 0xdc22b86050f12 0x15641fa8518871b 0x1e462b885230f13 0x35020bac03702e9) (w 0x12ec31483670d22 0x3774325848314f6 0x1b541cb86fd05ba 0x38c01b8457080a))) (q (q (w 0x18143c8417582ea 0x2272348c0e308ae 0x2eea37ec8c30e4a 0xd0c1bb8869066e) (w 0xe9463a88a90b4a 0x2e645928b270e86 0x100437e8689112a 0x1b5415983970452)) (q (w 0x17944b68d430da2 0x184c35789b90b7a 0xdd467f889e8dfb 0x44c08883e70d5e) (w 0x16bc4ce8b9f034e 0x2e6c1a18b230afe 0x2de447b8949173a 0x1bf440b87db118a)))) (q (q (q (w 0x38c22b8d4305ba 0x1b541598397071a 0x1a440ba80370da2 0x1b54408868881c7) (w 0x26e442d88230fce 0x181446c89050b7a 0x1a4422b803711fa 0x38e07181751196)) (q (w 0x2384368866711c5 0x175c14486c48223 0x361c49f41138c92 0x84c02289b1019e) (w 0x135c4e7812f03ee 0x22d42d28343104a 0x1bec0c383a518ea 0x235c47c8113164a))) (q (q (w 0xe5c429881b0fbe 0x1b544dc86670ce6 0x5d63c88a7f0da2 0x1de412e84750c41) (w 0x19bc33681db0e96 0x1b443af840d164a 0x204439c811313ee 0x23dc31a85d714fa)) (q (w 0x205c3ed88d51202 0x29fc2a38175109e 0x1814088879106b2 0x446071803708ae) (w 0x1bd436286951479 0x22d445088f906fe 0x214c3928689162e 0xb743338dad073a))))) (q (q (q (q (w 0x44c2f286d10daa 0x29fc4dc840112da 0x115c01b80e30222 0x308c1bf875e82eb) (w 0x18d4408811313ee 0x1f6c46a8901118a 0x29fc0ba884f102e 0x181401b80e30222)) (q (w 0x2094012403788ae 0x4461a180e3825e 0x5d61a581ed049d 0xfb21c6c01d01c9) (w 0x361222bcbc7075a 0xaf41b646678a72 0x1a5657586c28d23 0x6840a783e504c9))) (q (q (w 0x1f54139875706e2 0x1f52132c94118c2 0x155e2ab81570c56 0xdc2315c03711d1) (w 0x1abc31545578aae 0x9ac6e085568dfb 0x2d7c34a83890c9a 0x155e01b856311d2)) (q (w 0x2f1c3ea864b0fc1 0x9964a0826518c2 0xe0c4088b7d13bd 0x217c2a385950d8a) (w 0x1c2c48385bd0fd6 0x19ac4d2469591b6 0x76c4ee8ae30c42 0x23fc572840f0bae)))) (q (q (q (w 0xd642de87eb10be 0x236c486870b15d6 0x18142ac84730d2a 0x994575890d1992) (w 0x16f437e88a70aae 0x26c2132c037120e 0x32c5b845578842 0x15c419b840505fe)) (q (w 0x21e234ac2e306f6 0x1abc45386950cce 0x99446689130ae2 0x2332333c62b006e) (w 0x199c31582650ee6 0x34c46444667806e 0x15642ad848902a6 0x2bac2b184590d26))) (q (q (w 0x229c6118a350c5e 0x18ac33386050dfa 0xde01b8265119a 0x342132c6af11d1) (w 0x111447244598172 0x15cc27b85b08c57 0x318469e80328ccf 0x1a5613981d48d27)) (q (w 0x18aa37ec32d13dd 0x364c6ac4743806e 0x4bc023475f89c6 0x1d7c69f8519104a) (w 0x1a4a3b9c52b0ed6 0x1dc09a81e7033e 0x35641a781bf00a2 0x5cc0628b0f0906)))))) (q (q (q (q (q (w 0x14544ba85590d5e 0x2424202892b18c2 0x11143f188570946 0x2c3a0f3c5370ae2) (w 0x16cc3578975037e 0x15c420c84f70a2a 0x1c944648ddd0a6e 0x26e41cb86af1146)) (q (w 0x215c5278d670daa 0x79c222881f0fc6 0xdc304860b0e86 0x128e1068ca283cf) (w 0x23a349c6af11c1 0x1b4c1428aef093a 0x23e0b786810cfe 0x120c4628b891165))) (q (q (w 0x15640ca8c230dfa 0x1b3c3498593113e 0xdd40478d130cca 0x1b0c36284c10ac6) (w 0x205c42785950a8e 0x23e481863d0fb6 0xe5c2ac871d0ee5 0x1b445f186d50ac6)) (q (w 0x240c1a586af0d86 0x31841cb875e8d27 0x2f8c36a8563118a 0x227c48186c31846) (w 0x18f404786930e3b 0x182430581e71206 0x18aa047c03719ce 0x286a0f3c9030d5e)))) (q (q (q (w 0x79c20289b5106a 0x111447d41e78a66 0x1abc0f388e08d27 0x15b460941e780a2) (w 0x1bec3c089e309d2 0x163420081131466 0x23ec43a85bd0b16 0x215c3f1881f1206)) (q (w 0xaa4142857e8e4b 0x15b4342867f0d8a 0x16344df85970ad6 0x111447b863d0b16) (w 0x110c0f387250e87 0x1c9635788e483cf 0x1abc3928a2b11c1 0x2e646ed41e783ce))) (q (q (w 0x215c2c5858d0802 0x2322392c81f0fc6 0x2c5c3b583970ebe 0x2b8c6b386d51372) (w 0x215c20084051732 0x1c94481881f0fc6 0x1c9647d88a31206 0x1d0c222863d0e39)) (q (w 0x182430581e70e4a 0x2df2047c037011e 0x1b0c144816f0942 0x1fac42f85470d8a) (w 0x265417685950c7a 0x23c48380371222 0x1b1417a879483cf 0xc4c1cb87a88e3b))))) (q (q (q (q (w 0x7dc10788bb19e6 0x3392392c27303aa 0x78c38e47438ffa 0x217c22182ed132a) (w 0x994453863d0fd6 0x16f40f388ff0c12 0x23c01b8911120e 0xebc1d68c88806f)) (q (w 0x1f540ab8d93131e 0x140c235408f8ed6 0xaec0e9822683cf 0x140e1358c3085db) (w 0x1d7e44a833710d1 0x198454d82a50d01 0x1dce07c80428cc3 0x24e1e184e30125))) (q (q (w 0x363a1e1c1bd0b6d 0x68c0d0856108c2 0x187c62086208f23 0xdac4f1825b0ef2) (w 0x12841ba816f0512 0x27dc31a8b3f005a 0xda3cac9df0e72 0xf9455e479b94e2)) (q (w 0x1d0e24487428f47 0x2423d4c4ab0ac1 0x15623e5c3c51b26 0x122455e880b0972) (w 0x31942ad47d58f36 0x14cc37083b707b6 0xdc23084330a32 0x1e6c3ea8ab90c12)))) (q (q (q (w 0xee43c8883c8fab 0x1b0a230c4610dc2 0xb5c1f34791908a 0x182423080368fc3) (w 0x1b8201bc7d50f36 0x2ae463244618342 0xd2c0f4830a8c13 0x1fd600c87f48fab)) (q (w 0x20260ce81a30269 0x1ff2469cab90d85 0x171457447fd8912 0x25fe426855a927f) (w 0x15844d2c4ab0ab5 0x227a063c0c71416 0x12846e549b58b7a 0x27be37686d693bb))) (q (q (w 0x282e2ac8aaf0ac1 0x229a50dc3291149 0xfd45054a2b8fa2 0x29ee28d8519147b) (w 0x348445f4aaf8a5a 0xdc3008aae95d3 0x255451e8bfc95e7 0x28f63568cea92ab)) (q (w 0x2bcc01b894b0c06 0x180601b860112aa 0x23324a5c6ad006d 0x18ac544495599a6) (w 0x11c04a81e69513 0x252c3008cd6812b 0x216451a88cc83cf 0x2bce2b18859114e))))))) (q (q (q (q (q (q (w 0x89a593c4b90ca9 0x354c4884b71857e 0x229c19488009713 0x200642c88911176) (w 0x21662908c870085 0x156c2ac83f519f9 0x1f741d98d22973f 0x146c2178103020a)) (q (w 0x14f41a38ab5101e 0xdc300860d03ce 0x79c400895483cf 0x29ea0f3c94b0c02) (w 0xdc0f386070d72 0x1aac47080371386 0x281c47f41e7806e 0x183625886a08c03))) (q (q (w 0x5f60c1817d07e1 0x1612306c4b90c19 0x28f20bec60d02fa 0x33aa0bec17d05ba) (w 0x79c0be86a186a2 0x3920bec6f10d5a 0x1a5a062c0c502e6 0x20f424484cf0ca6)) (q (w 0x1cc038870f0766 0xfd429081051082 0x14c42ad8559173e 0x5f40f386f10d7e) (w 0x23a431586ad0d42 0x1a4c47f40e591c2 0x270c072417d91ee 0x1bbc2018aae81cb)))) (q (q (q (w 0xd4c35f465381ca 0x23a2349c6f30a82 0x2bcc2ad46a18c56 0x1afc1a3835107b6) (w 0x1b9437986930d5a 0x79c329852d0a36 0xd5435f40e581ca 0x146c6da851886ab)) (q (w 0x27b429046538a62 0x29fc35446bf8a36 0x240422d88d48fbb 0x352222dc8f71206) (w 0xd3c3f24801816a 0x13e14f804e8fcb 0x296246ac497187d 0x125c3bb494b8136))) (q (q (w 0x1dde10f87d8892f 0x7623ecc2e31a4d 0xb5c0ba41d98b92 0x17262e28cb682eb) (w 0x5e2201c6f10805 0x6c01941798302 0x27b61d68d808067 0x362a232c43d08c9)) (q (w 0x10404a4a3d814a 0x29663f48a92812b 0x1b8a51bc157146d 0x2c2c50946e38fd2) (w 0x2a4e5858b009427 0x18ea1c7c38f16b5 0xac38e463b8cde 0x19040f189588e3b))))) (q (q (q (q (w 0x5c00d87f4955f 0xd4c2a187c48feb 0x1a7c4ea86988a87 0x27561a88aa88f8b) (w 0x1e8e2448d9b0f45 0x2aa636a839709c5 0x18b2579c84d164d 0x24e13880930916)) (q (w 0x1f2c580c48b14d9 0x1f2e0aa8d5d012e 0x24e049815718b1 0x9da1e2c3c50f95) (w 0x1a8447042938526 0x6466f87ca8d43 0x9cc52d47cb8126 0x2c2e1d58b1494b7))) (q (q (w 0x25a258ac4b7083d 0xf6c2b0496981fe 0x146428d840716b7 0x20b61de882c9743) (w 0x23a45448d1308b5 0x158442e855a88b7 0x2d6a544c3db10bb 0x2d6e28c851b07ea)) (q (w 0x146c5d084331511 0x33f42b04a898a32 0x2f8e082883c9777 0xdc25f5c6351141) (w 0x84c12b46918d22 0x12c426a4bfd85a6 0x15842ac814f0b0a 0x33c01284850872)))) (q (q (q (w 0x209418e882d025e 0xd1c4d581050756 0x12e459a87b4804b 0x377403a848317da) (w 0x203c5d48018825f 0xfaa329c5310ca6 0x251422d86f11582 0x194c18e812f1b22)) (q (w 0xd1c1bb89ab020a 0x10a012c0250756 0x53c2b086bf0916 0x263c035412f8b0a) (w 0x364c0ab83af075a 0x9dc2558d828ca7 0x25c0aa809114da 0x4bc5cf48258132))) (q (q (w 0x2eec6e08046825f 0x4be09784830c96 0x33f411280110d21 0x1e8c0fa844103aa) (w 0x4bc010827314b6 0x4be5cf884d0ca6 0x1a82329c3ad1051 0x4be11f8025025e)) (q (w 0x30c6c983ad146d 0x194c0194a5b8f66 0x10bc52d8273197e 0x14c428c851b0866) (w 0xebc0834b35825e 0xf6c52d8d91003a 0x150c28d880f1742 0x940978531166a)))))) (q (q (q (q (q (w 0x296e0238dc8825f 0x27b222dc12f08b5 0xb5430686bb1582 0x33f42c284390036) (w 0x20946c88a5b029e 0x1bc45cf884d1b26 0x116e097802508b6 0x460ab80111861)) (q (w 0x296c6c384391775 0xeb403582770022 0x2134097845b075e 0x24da008c025173e) (w 0x116e3ef881b10a6 0x151c421879511c5 0x1462306c12f14fe 0x1afc1fa81070a6a))) (q (q (w 0x8940ea83690ac2 0x7430683af075a 0x213435681f50022 0x4611f8025173e) (w 0xeb413689ad06d5 0x31c41e8ab91ab2 0x150c07e8433085e 0x9454485190a36)) (q (w 0x460088531025e 0x9603980710ca9 0x31e44f8a03114d 0x392008c01101c9) (w 0x46008812f980a 0x89604b80991601 0x5546c98d5d0121 0x34b44594531844a)))) (q (q (q (w 0x111443a45439176 0x20841f4460d90e2 0x11fe4ed847e8d7f 0x13523cac29d03e5) (w 0x10b6278842d1b0e 0xca410c11d0b65 0x357c6b98d59085a 0xdaa019c7ad00ee)) (q (w 0x15cc5f6442d856a 0x2a266ee8a0380ea 0x5540a7864f0065 0x36446c98a8906d6) (w 0x68c6c84033978e 0x13442dc41a382aa 0xeb45ad806b037e 0x2f1c133836b0756))) (q (q (w 0x1e241fa857313b6 0xca133c51b0346 0x100c333883d075a 0x68c3798267101e) (w 0x4429689e70a36 0xce09780e50d5a 0x2d82072c4d30bd5 0x17b410d81d31ac6)) (q (w 0x68e32c88e2825f 0x6c00c804715ed 0x99e6c98531182a 0x199e00d801914b5) (w 0x2a266c98531182a 0x1eac418843b1245 0x138c52d48318066 0x364c5448af318c2))))) (q (q (q (q (w 0x146435c85ea9247 0xcc6c98c9d1513 0xdac1ba8ce89583 0x36440aa827b04da) (w 0x248e01989231582 0xcc491843f1511 0x1eac0a789789247 0x99e6c9826707ca)) (q (w 0x15642f58407008d 0x17c602285f092f3 0x6c21882d50f89 0x25e442688250bd6) (w 0xcc2fa82670be2 0x3642133c6f11b26 0x4bc133443182aa 0xcc49185f5139a))) (q (q (w 0x1f160e185ec84cf 0xcc1d783ad04f5 0x1ea4525482584ce 0x122457985588f53) (w 0x10ec2044923957a 0x15840ab88309497 0x134c0a24831904a 0xcc1d5883101ca)) (q (w 0x20c6412809b04ce 0x3242544c4d31421 0x15642b0884d06d2 0x10fc67e43698d5a) (w 0x2b0601980e50ac2 0x17f41b485e909a9 0x134c28c43698066 0x20d456086b906d2)))) (q (q (q (w 0x99c1d58831104a 0xda61d787c484cf 0x99c2fa89cd1049 0x1ea44a042678066) (w 0x122c40547a982ae 0x1f146c985f1104b 0x20c41d785309063 0x20c613380331406)) (q (w 0x3a435a85410b71 0x14c40488a37033a 0x1c43568097044a 0x20943d5409199ee) (w 0x5c0278c14844b 0x24411289410a06 0x99c5018cf70a02 0x24601988310bf6))) (q (q (w 0xcc048836909c5 0x338414e8c14844b 0x1ae457a819d0032 0x17ec2718cf70d6a) (w 0x99c0198091044a 0x2f1c5fa81f08123 0x1f1432786f31ae6 0x15cc4ed8a6d012e)) (q (w 0x1ea40238979080e 0x99c01985eb0d5a 0x34441b742258122 0x101c4ed814504c6) (w 0x7c432785610ab6 0x1ea43d585fd0d5a 0xe2413d81551b3a 0x1eac23f80751ae6)))))))) (q (q (q (q (q (q (q (w 0x17f435687a903e2 0x24401982250c9e 0x1f14097422584ce 0x4be010885d02aa) (w 0x1aec0fa829b13d9 0x338409785fd0d6a 0x1ab442e81550032 0x89401080910066)) (q (w 0x9ac32686268123 0xdaa1b4ccf7044b 0x17d404b82630f8a 0xebc4cd8a9c84c7) (w 0x2f1c16d82630036 0x17c44bc847f0ae6 0xda437785f50f52 0x4bc01982670122))) (q (q (w 0xcc04885f506d2 0x784440409184ce 0x98e21f89e6825f 0x2420d1c1a311c9) (w 0x246133803304c6 0x62133c29306e5 0x25c133429393a2 0xda620385ea84cf)) (q (w 0x325a23fc3f90ba9 0x1cc42045038c5e 0x17c6505848f10ba 0x29a235cc6351215) (w 0x34ac46147a9836a 0x20961dc86e08f57 0xb5c1f3823b0541 0x20940d0827a8477)))) (q (q (q (w 0xa86370892b0ab6 0x1ff441283bb04f5 0xa84418c6e116be 0x14a41ed85208543) (w 0x334413d8515087e 0x156c37081a1076e 0x15645e28a65104a 0x54c42e41a18c12)) (q (w 0xa8453881a084f7 0xfac6a683ee8343 0x96414e869a8543 0xc41ed42d985b2) (w 0x156c3c485210a52 0x1e260d0855907ea 0x1e242b18a7111a5 0x20d629c8be68f13))) (q (q (w 0x1aa42ecd4b06c5 0x6841d885310e86 0x2d4a298c8250f12 0x741138257137e) (w 0x24ac4c785631a06 0xeec1ea83d100d6 0x1e2401886e10dae 0x14a402a81e7104a)) (q (w 0x1ae0d0853114f6 0x1aa0d0c3bb0dc1 0x2a02035ca710d5e 0x156c241814907ca) (w 0x14520f3cc610ab2 0x2352298c0db0a76 0x2521fbc3f712a6 0xd3c38d47898036))))) (q (q (q (q (w 0x11846688c4a8e37 0x1824035855b14ca 0x2206286851a88c3 0x1dc426984050bd5) (w 0x102c682855908c2 0x1186230851108c2 0x21923b8c6af161d 0x28e232bc8670cae)) (q (w 0x1c440586550916 0x1c7464b48d380e6 0x1f2c420851a92a7 0x14c428a809501be) (w 0x120c630892b0a76 0x1ac2ad855908c2 0x2545878c4a812b 0x56204ac06b0ab6))) (q (q (w 0x252049c0970126 0xf143c440958d5e 0x118403587430f96 0x264244885082b3) (w 0x1ecc0d08018878b 0x1ac0ac83c50ed6 0x25428688250aee 0xeec00b415988c2)) (q (w 0x56423086e10ffa 0x25604a8b5f104a 0x154c3e282ad15ed 0x118441886e11256) (w 0x5660358419082a 0xf12156cd471b2d 0x67c28d43c58e86 0x143c412855b0046)))) (q (q (q (w 0x11840ac83c50a22 0x1ac04a84150816 0x40441280168047 0x1ac65285250a36) (w 0x234c04940238046 0x1d943054093812e 0x10402385f308da 0x30d441e80cf0032)) (q (w 0x1aac29b8515161e 0x15c44958c610126 0x1184011897500d6 0x11c2f98d368083) (w 0x16d2023c0cf0032 0x11c0cc80958dda 0x24c29b80410816 0x1ac2b8892b18c2))) (q (q (w 0x1abc230802312ea 0x54c4128d148083 0x24ac020814d1282 0x1184011857112ea) (w 0x1061698d708047 0x8a023c5f70f35 0x464415402394e2 0x24e16d869880d7)) (q (w 0x23e444e8be5110d 0xa7c0bd83948203 0xfa41f78bc70722 0x5662fe881882a7) (w 0x18820bdc73f03c9 0x6843fa419984ba 0x228a0d0c023104a 0x89a169c8b7065a)))))) (q (q (q (q (q (w 0x8821e2c7e5039e 0x114c2f6441583a6 0x122431687fd152a 0x118600b86668833) (w 0x1562286c0fd185d 0x143e0d084d30c12 0x1bc2f582110c21 0x8c2a280f90be6)) (q (w 0x2392037c5190a42 0x27940f74511937e 0x158c42686330616 0xf6c543801d0ab6) (w 0x264037853315be 0x1b841e783d10046 0x121423d85190a42 0x1b5c375850f1576))) (q (q (w 0x2392037c1a114ca 0x1bc47088e3127e 0x2ae42878abb08e6 0x299436b86eb0046) (w 0x1b5c37580231246 0x270c37083b70342 0x3522011c6d70dda 0x207434c406f8286)) (q (w 0x23540cc41a18c9a 0xf3e32c84de8333 0xf464548c231125 0x137e4608c231135) (w 0x714152828313a5 0xa96650851a838b 0x2df2287c0f91935 0xe0c3548713128e)))) (q (q (q (w 0x277c4fb89dd05ea 0x2cfc0ed870b0b7e 0xb9c06683008a63 0x32ac03b453b866e) (w 0x6ec25785538722 0x144388846f08da 0x70c1f344af869e 0x26c04b82d104ae)) (q (w 0xf9c18d82268c13 0x1b1a304c60904ae 0x1bac4be46678e3e 0x85416882568e87) (w 0xe443f080768ecb 0x1dc16b86088ed7 0x182606184130722 0x25dc00c84330839))) (q (q (w 0x11b220ec02103d2 0x10740618609085e 0x14407080dd023a 0x3865628533069e) (w 0x1f940f480f91b65 0x107629984af05a2 0x12bc20e84331079 0x38607e853301c2)) (q (w 0x128c20ec80f1079 0x104c06184af83d2 0x14438880dd0ed6 0x182607e8533069e) (w 0x104c02181e90945 0x6ec407883d0aa6 0xd3c0288609023a 0x182607e80f90a66))))) (q (q (q (q (w 0x1daa257c4af0085 0x1dae1a780dd023a 0x1dac38881bb0aa5 0x11ac6568533069e) (w 0x14430484af085e 0x3f407c8533069e 0x129c26784908c13 0x291a231c4630812)) (q (w 0x89a248c34f01ba 0x1dc0f681751a22 0x118c23584130722 0xdc0288021085e) (w 0x1abc56280e10c0e 0x12bc299849101fe 0x18141a780510c9e 0x14cc07080fd01f2))) (q (q (w 0xee420e41ed8c12 0x10c20984ec883b 0xdc4135827300ee 0x20f41e58433070e) (w 0x104c2408d9488c7 0x5d40f480770086 0x118c16882bf049e 0x3fc1a78051083a)) (q (w 0xdc299849102b6 0x3e456280e10c0e 0x38630481ed01fa 0x7b60f484a30031) (w 0x1eca15fc0e10f4d 0xafc0f6851f085e 0x4cc38d80d9036a 0x386070834f00a2)))) (q (q (q (w 0xd3c02883c504ad 0x38629980e083db 0x32c43f2821103e5 0x14407082dd069e) (w 0x8ec2998808857f 0xafc14e82910536 0x32c43f280cf036a 0x1441a7876505ba)) (q (w 0x95416b81f2819f 0x17f44d4423b84ae 0xa462e586a884ab 0xa6e2118425123d) (w 0x23ba15fc52d0a35 0x8c42f43c58c6a 0x319c4784413908e 0x275220ec023115e))) (q (q (w 0x2482231c6f30a7a 0x1bf418985090a0e 0x10a248c2e10d52 0x10e07e80f90526) (w 0x2c942d78bb10df5 0x11aa07ccb2314fa 0x180c4b944a389fa 0x6c00b8c46895f)) (q (w 0xb7462640178032 0x6e299871a8033 0x1682276c5651b19 0x179a29ecb4d0b56) (w 0x13264dc86710992 0x172e19782010159 0x1b122f3c6390d85 0xd3c4c846078702))))))) (q (q (q (q (q (w 0x1b4415986d48c13 0xf405488028567 0x5ac58846398076 0x76c005802f05fa) (w 0x1d961a083768e37 0x3432147c28f05bd 0x28ec43d476b99b2 0x27a453b47899126)) (q (w 0x2f1c1d783ec8f37 0x84404b82750f4f 0x193424d85ed0366 0x1a641f2891508c2) (w 0x6ce2fc869f09ea 0x1934316879b0bd5 0x13d448a84610366 0x17e434c849b0d3e))) (q (q (w 0x192c27d86968367 0x1bd416e81b28937 0x129e25386248367 0x13fa3cdc64b0d36) (w 0x1a6c2f584d116ca 0x17e416e879b0366 0x327463289fc89a3 0x23fc56488f508c2)) (q (w 0x1ecc3d184188f67 0x17ac1088ac911ea 0x17e447f89150bda 0x10660d984d10c5e) (w 0x23d436185630abd 0x2d9451647a39592 0x2b2447a814f0f46 0x1a7c1f2862f11fe)))) (q (q (q (w 0x10640d985f905ba 0x99445341b389a2 0x18bc0d988cd1846 0x327420441b389a2) (w 0x17e416e825084cb 0x134632c890e8833 0x22ea132c26514b5 0x17b23d1c8790662)) (q (w 0x1f2e1f887b38472 0x6760ce8d090f89 0x1f2c0ce87b307d1 0x9043d484608f67) (w 0xebc23047a9842a 0xaf653c82bd0f97 0x18b2132c7d504c9 0x8f42f942bd857a))) (q (q (w 0x26bc1e4423d8bd6 0x1f541f382650c5a 0x145c09b42658696 0x8e412385ef025a) (w 0x38458a82650492 0x12b41858af10d5e 0x8e61a580250aa6 0x57464e850f0191)) (q (w 0x9c41f486f70046 0xb4410a81590c5a 0x1f541a58461057a 0x154c2568af1087e) (w 0x6d40df834b004a 0xd2c185823d0472 0xfc429786f682bb 0x118440481b50776))))) (w 0x85412082450f52 0xd2c2f585f30bfa 0x473 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3758301189),(2,925756),(7,17613853160288775911932482322849480708),(8,1121522766086627540),(9,132506654793897),(10,136905372663977),(11,136903023509662),(12,132506252288169),(13,905316444572688534),(17,2089179),(18,16108069021),(23,30789882634260),(24,2089143),(25,136904634491092),(26,127006143865001),(27,136355080093915),(32,8892186428074263658665),(33,8560329694977872568471),(34,106663836401810),(35,1117025214377189577),(37,12819267636),(38,145140366901257),(39,15906611389),(41,11275534473),(42,13423018121),(43,6107398173),(47,3219773),(49,15089778950057228369924),(50,11476992165),(51,1153022671489073260),(52,62129319616553),(53,5608062417580499017736),(54,3800470662737129971748),(55,3323194890705046176260710890452920916756365330),(59,13691617436),(68,14942214005766452543494),(69,274750366615412774),(70,69825901371471),(71,628944572429454774687344377982),(72,136903896236219),(73,1153054011597586605),(74,1148541614803320992),(78,100617462005913),(79,129758144192675),(84,252231819259592726),(85,69825498669136),(86,571989592027619366),(87,116561924366499),(97,106663500767381),(98,116558635663509),(99,1144046262183952436),(103,72846340961476386118508697),(104,1243008891927830546),(105,1243022086335799314),(106,1243022086335823893),(112,110513066680473),(113,873802793664045225),(114,127558852665547),(115,954862087519248530),(116,954862087519273109),(118,17181958331),(121,1252017190694215698),(122,1008898684031033397),(123,873798943896707223),(124,1416248421596403642313294070706613243927904260),(128,8634085131779922862176),(131,819742003801809042),(134,14462675240287337824262),(135,17114734779),(136,106665380077737),(137,802861),(144,855784545655660693),(147,17114603703),(151,900812289283104805),(162,75264229494189392565485730),(169,9445800431013915459760),(172,136904701239465),(174,4868365159487937316895407410978964),(184,15705210989),(186,815246651652620424),(188,72543851184601702413344917),(189,14499375053308271304738),(190,1144046262184312928),(197,427872753006354440),(198,1270064574820999191),(200,698225990808482368784529850389),(204,3680028592285670980589248279334514784429506594),(206,76775349875215683592568993),(208,1153054011530477741),(209,1080992567657488495),(214,1297054836638056472),(215,1297089471455674396),(217,9372031486162768306302),(224,1008894837821505688),(225,113262516822174),(226,459394102711345189),(236,463899901496205347),(238,9150409311109021220904),(242,10773132750418941878306),(243,1085496717578297503),(246,574473698879455158262861996185),(247,94569275629730),(248,98967322140834),(249,98967590576290),(250,98967590600869),(259,10846928735012546469922),(260,10847144907794660253730),(261,10847144912193109418018),(272,819750800968704162),(273,1035923583082487970),(274,132506923262125),(275,1035927981531652258),(279,8523489359),(284,594281041924015651247214633113),(285,70124486750208470048587912),(287,14228611241),(293,1053944579466543165),(294,8892344065607100440745),(298,136904701305001),(305,136904701649103),(307,8633932013240480686234),(311,1058459173606678686),(317,8634062628077182378131),(320,69826572541994),(323,62129789599789),(327,1080961229026320552),(328,58829375422499),(329,1044962120968724638),(333,17115291237433247915540746219387142148),(336,77378263055854974652383388),(338,118761081651353),(339,571987942156083236),(342,986405430074114207),(344,1044962120633270430),(345,8523595823),(351,16711950486),(355,1369121227842879528),(356,11216124826914795126824),(357,1369155862660497452),(358,1369155862660481064),(359,8707782039930974535836),(361,8855256909476933795897),(364,72846340857881498182033544),(367,1080961229026328744),(374,126456052408487),(375,252230718607040537),(392,193137688850243785514731831302),(401,544968543952085028),(415,1040435979809628329),(426,9445854489604351402137),(432,1144037462735388731),(436,127558852632771),(443,104465954168985),(444,418867204697006109),(454,954852741670437013),(455,102816619602077),(456,13691756725),(457,102816619372694),(480,140754602647735),(481,1153045214430625949),(482,128657491075162),(483,17114652855),(487,69826572542026),(488,837769598329520182),(493,100065961246871),(496,1058450378654703789),(498,132507057873052),(506,126457461932231),(507,405366852450582597),(509,45084607799346),(512,843853),(513,1121528813467631817),(514,15638159557),(520,1459208065542299714),(521,8456454161),(522,819750801170038951),(523,1080993117480984771),(524,8892371076208338976932),(525,112163609419970),(526,140195249471542),(527,116561924391109),(532,1468216364308684866),(533,98531217794714170529488921),(534,855787295844212911),(536,120409275457695),(544,1035941177416278210),(546,8523751527),(551,15704367109),(553,102266125508775),(555,9445651802879423799456),(556,1243039128766054421),(557,579387977797812130688010534940),(558,76775940211555689762717816),(560,13825851550),(561,136904298799273),(562,1040455222068428958),(572,113813212414147),(575,59380205248579),(584,1349335297131162967486396155920116458098655236),(587,1486240109874995269),(588,100617059377302),(589,9445818462457674080461),(593,72846082639502610794053768),(595,129758144372941),(599,1121528809709158536),(607,5302198277),(608,62129655504975),(612,69825901223974),(616,9150665994297548857451),(622,2292152470062705267505270049783812),(623,981886985428631642),(625,129205368479907),(627,12396644407632502292552),(628,12396716465226540220488),(629,12396784036264589008972),(630,53332421287981),(639,1008921229322191048),(640,1080978823360118984),(641,15905644612),(642,1080987069898670280),(645,1801489334542024722),(646,13490184345),(648,16107864156),(664,3948035606476203540484),(669,544964694386090003),(670,2576106208444534676650056919220230),(673,1144046262183968822),(678,1085497268139466921),(681,7527100343922078220436),(683,13355507750),(703,569483248557709473859642834972),(704,6912884786),(713,237713202851774099552966148102),(717,1040432681274597526),(725,23575750731575332442406918),(726,8892393616749953941665),(727,172879560826862665204785412960554242326532),(740,58830784684073),(741,4686017986905946644521),(751,7583735853),(753,60480321019942),(754,6913015815),(755,7181402189),(760,8634062628077182599319),(768,76775054254389657311477833),(771,7248191533),(772,9445818437714434064537),(774,1080990364607701016),(779,38387416644891793995292722),(780,445889352217042980),(781,90069069184355891866329122),(789,131955623452775),(793,1080992565913092188),(796,100059316658183),(797,2576140874694828080011232594149380),(807,16108069098),(808,15771975789),(809,15772115119),(811,819754098429468729),(813,1080956278068961333),(815,1541619128760588146333754964705284),(816,62129655570479),(819,123159933780028),(836,2576106203608241178958317293191172),(838,8892398120349514530976),(840,103366643802266),(841,136904768757913),(842,1058448727910678691),(848,139654084739284),(859,30789882642461),(860,136355146301549),(862,1548401),(863,633897844334117080437966094504),(879,17114734767),(881,267424065694036752976560070684),(882,17114800353),(892,14351864145614343290884),(893,14351918195407746891782),(894,544969643463712790),(895,1769969080590188548),(896,14647012050793696116740),(897,127007888842902),(898,1085494518890488010),(899,14794631044877875544068),(900,15089787958356128956422),(901,7181082669),(902,3252489),(903,1153025970560802971),(904,65289410679062857581273236),(905,14610163604140780027908),(906,14794640053176776130566),(907,14942204997467551956996),(908,1787978535659913234),(909,1541601795182038897289613988200452),(910,2190742902761188107899069329088528),(911,123159933780061),(912,72845197051658138817970329),(913,1751949738640949266),(914,42207755695471919697598559764458971186),(915,3252501),(917,8523287544602980450359),(919,151098332143503642042877495923767377002502),(920,2039825),(921,3186971),(922,3219739),(924,15435915332),(927,3219749),(928,1541591888941272553707278082113540),(929,9408924948468308713632),(931,3252519),(933,3186987),(934,3219755),(939,1058450378654703779),(942,8892393620047616409769),(943,6862999526923884249145),(944,3187007),(946,104465887043737),(948,14315015703909229527044),(949,628944270382399748975367045173),(950,3219781),(951,3252549),(952,117108391477397),(953,106663500783767),(954,188181697009966716149051817988),(955,1040440927611838622),(956,3187019),(957,3219787),(958,3318091),(963,3219805),(964,6715425583129092997172),(965,119860995391585),(966,130305551278274),(967,927843789497942074),(968,131953878335546),(969,109958746873863),(970,130304208838818),(971,3187055),(973,1085496718383489200),(976,129205301231772),(977,9371765728147974070329),(978,130305752391836),(979,9445651802879423676575),(981,1008908583192854624),(982,12080996517),(983,188421),(984,14497013919),(985,42540448171630636088522243331597869221),(986,8707921675158453280930),(988,132506923384988),(990,69825095778335),(992,1085496715363246236),(994,1044962120968954014),(996,69826169856062),(997,113262516986030),(998,17114734782),(1000,8634112153374935605300),(1002,846776247090700436),(1004,32439150133274),(1006,128658296160306),(1008,7010609525906256240800),(1010,8560194570494699405465),(1012,884741),(1014,8892344074404938457248),(1015,91882531741305218944827432),(1016,1148541614534819993),(1017,9445746379021354344601),(1020,59380540481577),(1024,6044420523312590522178867751460883),(1027,855785096552472739),(1029,131957167587530),(1031,14497210569),(1032,6577299529),(1034,9150666051478663528614),(1036,127558852403369),(1040,68010194893607202270142613),(1042,2089135),(1044,129205368479919),(1046,842274297670394025),(1050,1153045214430666905),(1052,4381525416582647063610353536655496),(1056,102265051635863),(1058,131953878474810),(1060,981897980142665818),(1066,837761893560393765),(1068,108864671768738),(1070,5719862356479637961961729977188370),(1072,102266796671027),(1075,819738703185780789),(1088,14832803990),(1130,1486237360290619461),(1162,132506654728361),(1163,118760544854169),(1164,129758144274627),(1165,14462598659850004201478),(1166,7248076835),(1170,15503917257),(1171,69826370822199),(1172,104466155479194),(1173,129207382008015),(1174,8486511134105437519910),(1175,14496096279),(1176,1541626551262151142884897198227460),(1177,38387564146785137413111812),(1178,14499483139698522718212),(1179,1582216129875072045039775274549252),(1180,1080992565509857332),(1181,9445818456959310536905),(1182,3800308533151081578537),(1185,111063963557957),(1186,123156108107928),(1187,14647124667723489001476),(1188,69825498406943),(1189,932356736383549611),(1190,7382851658),(1191,314465787518850522659967598598),(1192,129206173786275),(1193,2190755282464734767319959973699600),(1194,1144046259230531642),(1195,69825498374175),(1196,7248601124),(1197,16712073328),(1198,1153045213625262240),(1199,1148541613997891744),(1200,9445818437715239444640),(1201,3252551),(1202,127007083274406),(1203,98959805005829),(1204,828762948092846233),(1205,6912770084),(1206,843781),(1207,495452590436900937),(1208,6510305340),(1210,123709756711066),(1213,117111277412505),(1214,9445818436615727816864),(1215,1008926727282729114),(1216,15101239446),(1217,104465887043734),(1218,69825498669118),(1219,140200283381914),(1220,1040432681274646678),(1221,1153054010859135129),(1222,17181958327),(1225,96114288555730745097109534),(1226,7584145444),(1227,8523472958),(1228,127007083389081),(1229,1153024870512320663),(1230,69825498570784),(1231,14295834774),(1232,172882053737965714429857608114666477846534),(1233,9150157052351189786665),(1234,120410282221722),(1235,2039860),(1236,127558852468905),(1237,102816686727318),(1238,1548396),(1240,6912786470),(1241,7382818886),(1242,126455917600820),(1243,1884165),(1244,69825901346895),(1245,2693476858882863341588),(1246,252231819259576340),(1247,925788),(1248,1035941177416278213),(1249,2089209),(1250,508960090515644448),(1251,34088820318234),(1252,121510263562434),(1253,15571148995),(1254,15571149007),(1255,104465886945446),(1256,127558852403363),(1259,2271904730338006148787891343589382),(1260,15503892681),(1261,123709890977964),(1262,6577430605),(1263,876636),(1264,127558852468911),(1265,14315015698961427202052),(1269,120407194763411),(1270,1153024871250722991),(1271,2089185),(1272,104465886994601),(1273,6752301057431987060872),(1274,7584178244),(1275,876604),(1276,463924642386993193),(1277,7181402172),(1279,9445579743086698168480),(1280,69826169856038),(1282,508966138030923824),(1283,508967238280945737),(1284,9371954898027645567028),(1286,7181082665),(1287,1044962120432017571),(1288,127006882062499),(1289,1248973776296091386660318682958286283830509572),(1290,12818833502),(1291,69826572542046),(1292,252230719546662932),(1293,9150395774467387613225),(1294,1548380),(1295,4685981961960171184183),(1296,60480052191267),(1297,123707340300424),(1298,2693476858883266084889),(1299,1121524415421186256),(1300,508960090515800137),(1301,9371999958213174616116),(1302,123159329726664),(1303,59380540547113),(1304,130299040538665),(1305,8523669551),(1306,6174498869),(1309,56629546901545),(1310,33852800861986789043453958),(1311,1941725),(1312,1053937981860438183),(1313,106663500832919),(1314,1810492),(1316,270248416993779748),(1317,1040445326933655747),(1318,69825297080375),(1319,69826169856094),(1320,1053941280126369860),(1321,14610172612439680614406),(1322,77380144848943669944123561),(1323,127558852354211),(1324,1459225657996804132),(1325,13020446866),(1326,972847342460272695),(1327,1769543),(1328,3431364644477501587485),(1329,9445579743636118282393),(1330,2089147),(1331,15503843494),(1333,104465886945319),(1335,7584202832),(1336,2089201),(1337,13423149193),(1338,9445746380121671336093),(1339,119860459299015),(1342,6510329885),(1343,15705358435),(1345,12282224793),(1346,123709890928812),(1348,1040445327000658083),(1349,1040435979809480854),(1350,571990141984759834),(1351,127006345191593),(1352,1040435979876753577),(1353,314466089898014494042450083844),(1355,59928887050277),(1356,499930348655099951),(1357,7382818854),(1359,69826371133531),(1360,1085495068646252720),(1361,16107864173),(1362,1058459725174702275),(1363,14497210563),(1364,1058448727709048926),(1365,9371981917425580884038),(1366,30789882757149),(1367,62129319616557),(1368,7584096347),(1369,13490503833),(1370,15101141190),(1371,15503794329),(1372,16108044397),(1374,129758144454863),(1375,15705210940),(1377,752131927787847702),(1378,15503794345),(1379,508967238280912973),(1380,7248552027),(1381,15571148871),(1382,855787295844130979),(1383,508967788036612144),(1384,7248633924),(1385,252230719546564633),(1386,1058458075370315951),(1387,252231819058356271),(1388,495452590436933699),(1389,188188649182078809048271159300),(1390,69826572410959),(1392,6174449693),(1393,6509994013),(1394,139653681233988),(1395,752135226389880882),(1396,954865387798782015),(1397,139653681234029),(1398,1053965472737607773),(1399,69826572066863),(1400,1067454278904684692),(1402,77380107905920325006196896),(1404,4464440855001540362265),(1405,128655075156022),(1406,990912327766794394),(1407,819747501359702073),(1409,279255616248537126),(1410,819754099503210553),(1411,15436775523),(1412,188180185373013794954013704196),(1413,102816686727191),(1414,3468397758508429402131),(1415,98966449619093),(1417,15121510078609214046209153087049875460),(1418,130306356609221),(1419,21103076649220553042591711637287256068),(1420,1008921229187940551),(1421,571989592027619350),(1422,486421748863377444),(1423,572015983460802601),(1424,727939572774482331711354249224),(1427,131957301944492),(1428,53882177216562),(1429,14497013913),(1430,14295687321),(1431,1153054011597389997),(1432,103915929772194),(1433,1153054010859290825),(1435,12752183449),(1436,1040435979876753583),(1437,8486331036854419472534),(1438,59378191736873),(1439,876580),(1440,15503745190),(1441,360328106927792153),(1442,752131927318011940),(1443,1153054011597586601),(1444,3431364644477501472797),(1445,3579091728801565548576),(1446,69825498677327),(1447,16711999689),(1448,71335294173754012357468323),(1450,136355146301539),(1451,66524010586129),(1452,15503990985),(1454,16711606425),(1457,15503794326),(1458,16175128777),(1459,12212095882857438904326),(1460,9372026982009962094644),(1461,8855473082259450224692),(1462,128654940856372),(1463,131952670515240),(1464,1035932929870848162),(1465,270246767524782099),(1466,463901551501918253),(1467,219908366032931),(1468,8486340043501166444638),(1469,306275564543836180),(1470,237712598388855283939478208516),(1471,283757564930498568),(1472,572010484292198432),(1473,9150639029325103300719),(1474,9445818463007429755053),(1475,7010591510957654343704),(1476,9372026955621683495024),(1477,17047691390),(1478,7583785013),(1479,15033368672),(1480,11990725945674023698436),(1481,38386826277023841251713074),(1482,269893900405549592242462785540),(1483,6912581673),(1484,434221),(1485,483373),(1486,6510043165),(1489,15839617067),(1490,9740241199025705254936),(1491,954863185084268603),(1492,855785096552505507),(1493,252230718942658568),(1494,30789882683399),(1495,127006882062511),(1496,4685972937716472815641),(1497,53332622811168),(1498,132506252288153),(1499,1058450378587496602),(1500,1342130966160039973),(1501,1121516717296107702),(1502,810733705035440277),(1503,62129789313065),(1504,66524413337641),(1505,2576143350272859703850055873200134),(1506,13624737989),(1507,13691756731),(1508,13490380953),(1509,7584096333),(1510,8892380105951005048992),(1511,15454121343415196740905966772840087556),(1512,2292152469156490527147413066530820),(1513,2271830445472209030954462866440196),(1514,57430913249739798144680103),(1515,91882494613610099357548552),(1516,69826572542014),(1517,572007184616349749),(1518,69826572148783),(1519,8892398125847408255189),(1520,64078676578567315838517284),(1521,113261980008599),(1522,62129588052009),(1523,1153045214430691481),(1524,8892344074404938490016),(1525,128654940938292),(1527,117572721930475793989894150),(1528,69825901322319),(1529,9187491959788853690504),(1531,17114603710),(1532,103366643630143),(1533,15101239494),(1534,72846340749794557503545480),(1535,1080961228892078247),(1536,15906717853),(1537,56826302738952798155849876),(1538,17114800315),(1539,14462751801482010001480),(1540,1751954682080706564),(1541,49515893021059882311932294552961187875),(1542,59380205002793),(1543,9445746380121402900633),(1544,65289373785574160406356118),(1546,129758144192687),(1547,794701),(1548,571987942693027887),(1549,4464440851153048338457),(1550,5167816745),(1551,71637525696216612669448346),(1552,4464440851152175808532),(1553,7248240693),(1554,17114603707),(1555,855780147877716134),(1556,1040435979272667305),(1557,1040432130445000854),(1558,69826572460111),(1561,104466155479210),(1563,188185324230183448801647394820),(1564,436900847075713049),(1565,860287595661549730),(1566,1040440927007817886),(1569,56826413176181623748255826),(1570,405634195730033641538971163176512285605923),(1572,571987942693027871),(1573,990909029500354708),(1575,4095600572761775923226),(1577,127006949236919),(1578,1153045213625163936),(1579,1153045214161797213),(1581,79791760677935711219032084),(1582,495452590437032015),(1583,270246767524896803),(1584,129207382008003),(1585,1013430876934635679),(1587,17114734775),(1588,69825901084719),(1589,104465886789671),(1590,1035932928931324066),(1591,17114292407),(1592,102816686727321),(1593,12550856857),(1594,8523096095),(1595,69826572116015),(1596,9445818463007429894351),(1597,117570471166459235906142212),(1598,172882219323493333971586247416082400854020),(1599,4899495972),(1600,1085497268138287153),(1601,837759151493054619),(1602,113262516953269),(1603,13289054355),(1605,70124486750212318741995656),(1606,103366643867802),(1607,7181443163),(1609,127005875314838),(1610,878300893853974677),(1611,7248601156),(1612,12282282143),(1615,127007083389097),(1618,14295883977),(1619,1040440378393026711),(1620,127008089948313),(1623,633893006970622645338836811932),(1625,9445561728687853133984),(1626,7584104484),(1629,132506252345497),(1630,112712626946228),(1631,102815747006615),(1634,237712598388877801937615060996),(1635,120960977633477),(1637,104465887043750),(1638,132506252443849),(1639,572010485298888735),(1641,1080966173673971770),(1642,1144046262184001594),(1645,1085497267669565616),(1646,129758144225455),(1647,1148531167496462499),(1648,8523323606392395554974),(1649,1144046262451945540),(1651,1144050660901961848),(1652,16108044348),(1655,8301994200506920353950),(1656,7181131829),(1657,9371765743541136859193),(1658,837768498012176421),(1660,10201006085),(1661,8117553799511410163868),(1662,136902486704283),(1667,8080646792868259119260),(1669,1144042963649331262),(1671,1116994974249844828),(1675,120410282213573),(1676,4746346319560470550336496443031556),(1677,128655074820150),(1678,1040435979809579158),(1679,1085497267669565615),(1682,1062978718501462174),(1684,8892344074404938457247),(1686,1080963974650716214),(1687,986394981894971547),(1688,129758144094381),(1689,1080966177230815324),(1690,1058441031329284259),(1692,4464382312055480664084),(1693,594266231623147861246057267220),(1698,70426939602078055414423712),(1700,737844302162181460226912567322),(1703,8670897547437199876254),(1704,106663500800151),(1707,927842140230459543),(1709,21103583714416332946942206356913963012),(1710,1058450378587398298),(1712,74962034712087604405026876),(1714,990912327766728876),(1715,1080992568865448030),(1716,8633832901059369746472),(1718,855787295844212909),(1719,1116985074618114085),(1721,1062952328142102692),(1722,116560313516069),(1723,127006881996971),(1724,954863184681312297),(1725,128655343591482),(1726,8892186430823579590816),(1727,9445818436616130519200),(1729,918838790138970266),(1731,986399931912011934),(1732,954863187835805735),(1740,130304880107693),(1742,112162736890010),(1743,6863008542919232012345),(1744,810731503931039785),(1745,34088820318250),(1747,9371630605861944369161),(1748,954863188641259577),(1749,7379517383580169338937),(1751,1085491219281576092),(1752,927842690590482582),(1755,680074332206211080),(1756,14295834822),(1757,8154307658476785270941),(1759,103366643867818),(1762,824257698123431988),(1763,71334925378498971968291012),(1767,905332938790838430),(1768,53332488618013),(1770,680074332206211092),(1771,831929559901807478700528697376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456873 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17cc1088aa50089 0x1abc0708b150472 0x10f4022c15d01b2 0x8f607e851a8473) (w 0x8f4297871f0a21 0x2c9c2ac843f04de 0x7a40ea82950c46 0x11411c8a5b0422)) (q (w 0x116357815d01b2 0x17aa0aec58711bd 0x14620eac4ad14ee 0x9bc1604239887a) (w 0x118210dc4610436 0x2ca2120c3bb0772 0x1bd41e142458b8e 0x22c452688c2848f))) (q (q (w 0x99613983708493 0x1b1c5198649179d 0x2f4215ec4010d8a 0x2f1c1b642c18b1a) (w 0x36640bb80768787 0xef45db43c986da 0x171e1a189aa8a1f 0x1ea62de85c30411)) (q (w 0x46408d80b301a5 0xfc415c82de81a7 0x4ec1af47f587d6 0x1ff616a8cb28277) (w 0x6fc27a852f0b75 0x6fc3f68c109013 0x20c61c98394903b 0x14fc539812d02fe)))) (q (q (q (w 0xfac1f78297103a 0x202423083b501f6 0x20c2404c1bf0ffa 0xfbc0c1881d852e) (w 0x6fc1da80fb07d6 0xfba418c8631012 0x60c43181bf103a 0x20741e68cda903b)) (q (w 0x118427a8809009e 0x218c0df87fd1062 0xeac51a887e879b 0x158c43d83cd07d6) (w 0x3fc43181bf1012 0x196c43f43cd90c6 0x20261db83ab1122 0xfac14b8bff063a))) (q (q (w 0x21ec1e6880907de 0xb7a1e6c863037e 0xb7e1f38d6d085a 0xf3437a8809170d) (w 0x21ec1938b05066e 0x12e402783c8879b 0x10b631a888a8793 0xf7e34d83df0d2d)) (q (w 0xc9c43d8337170d 0x2cda404cb050756 0x202443f8361076e 0x21ec19b8863160a) (w 0xee41f743cd879a 0x6fc37a83f09013 0x2242c88496903b 0x131412e87510efa))))) (q (q (q (q (w 0x20ec4028088892f 0xade15b8698898b 0x296a3bec3bb07d9 0x2ba447440c98192) (w 0x5760ae88dc9063 0x295a41ec21112c9 0x213652d80330bfa 0xcc42685fd1395)) (q (w 0x1ece59887b2909b 0x9ee00f809904f5 0x118461e80e51775 0x18ca13dc01d04f6) (w 0x39467e855d0ac6 0x18ce0198091087e 0xcc2fe825504f5 0x7ca13dc2d1109a))) (q (q (w 0x33f402a825912fe 0x10fc5a78263190e 0x7435680330bfa 0x98e13d8351109a) (w 0x15412a87b304b1 0xd442fe86f308c6 0x1f140e083e688c7 0x7cc03880e913d6)) (q (w 0x1ab401985fd1662 0x152074c351003a 0x98c0748259169e 0x2441a8827b08c6) (w 0x1ab401985fd0046 0x17c2074c84d003a 0x146428d8633087a 0x14d4356801504aa)))) (q (q (q (w 0x3a401985fd0122 0x1e5434c40e98d56 0x240c170858083e7 0x17bc18d8c2a84ab) (w 0xfaa131cc53076a 0x21433a427b8762 0xca45d544638106 0x1e3431245818402)) (q (w 0x16ca20bcbc5082e 0x296a2f7c1bf0a7e 0x2064158414d829a 0x10cc299851e8563) (w 0x41e00e81068c67 0x56a00ec01d02b5 0x7c073415b803e 0x2c60588a5a803f))) (q (q (w 0x296a073c15714b5 0x36c52d40d981b2 0x35e06b8a5a81b7 0x296a081c10314b5) (w 0x52c52d415182a2 0x55e0a882668297 0x23a133c02311d1 0xcb4248408f8046)) (q (w 0x1e362978b2a8923 0x22023d9c58d1871 0xa8c3c781e7020a 0x23345a687b31236) (w 0x2014460841d157a 0x211431788c71152 0x191c3e38ae3126a 0x277c31e883b1732)))))) (q (q (q (q (q (w 0x22fc35788950d86 0xacc32f441d9186 0x21364c285870f66 0x10744268c671199) (w 0x1b0c42286470d8e 0x230c45487c71076 0x107645f86af112a 0x21362c68c750b41)) (q (w 0x21a2428cc750359 0x22a420e8881965a 0x220445f441d917e 0x18bc3da48819152) (w 0x84c43f876b181a 0x23142de88950432 0x31846a781028427 0x1c4011876b03ea))) (q (q (w 0xc941a1855b1082 0x26c04b8213063a 0x23142de88950046 0x231c2c68a4e8427) (w 0x201425e84891236 0x86601188cd1076 0x1e3c0c3808d1235 0x28cc2ac82130432)) (q (w 0x24d44668805118a 0x225401188c31732 0x34ba109c83b0f8e 0x4142908a8b087a) (w 0x10fc54488588433 0x156c10c8d870f1e 0x145c2f942198ab2 0x156c5e28b0f0a2a)))) (q (q (q (w 0x347410f89d90ab2 0x1abc08482130432 0x1e3c24488c68427 0xecc1da85590c76) (w 0xe5c36986d50b1a 0x23343e3883b100a 0x230444082130046 0x158c2b2856b0ada)) (q (w 0x22fc3578895083a 0x22fa109c8c31152 0x87e46582198d56 0x16d220ec4011ab5) (w 0xaa437d45178a46 0x139450386850982 0x1b6e12086da8ed7 0x21660df834507dd))) (q (q (w 0x2102440cb2b1151 0x5bc5c848d3837a 0x21143c886c514b2 0x33d460e87c71076) (w 0x247e44a8b9910fe 0x198c16384c50eb1 0x22fa262c67f0d0a 0x248649285258a4a)) (q (w 0x26fc46486eb0db5 0x8c46088c30aca 0x14964f78525101e 0x6434b8a3110fd) (w 0x22fa36dc4fd0dea 0x1b6c4aa49238d5e 0x23142928923112a 0x1bd430446db9242))))) (q (q (q (q (w 0x248c44a4609837e 0x374249fcb991247 0x13a449f89350ada 0x23448d87090f0a) (w 0x11142008a3312ae 0x84c3e3883b100a 0x149446686db1186 0x1b6e49088c50886)) (q (w 0x1b1236bc6e90dad 0x16f4354899505ea 0x8c42658a3c8dd3 0x2dd454d89b100da) (w 0x201433d8cf50b7a 0x80405481930452 0x22a41788861127a 0x182c10c88cb066a))) (q (q (w 0x1b6c10c82290bba 0x8a42ee860a8997 0x1e3a490c6db0432 0x107421981871a3e) (w 0x21a402982ef0946 0x2e5c35885371656 0x13f43e3883b100a 0x84c36b88cd17e2)) (q (w 0xdc46084cb061a 0x102c517862f0bba 0xbc41148cf50bb2 0x1b6c19a89210b7a) (w 0x334a177c2191196 0x2332265c6db0c0a 0xbbc43f84cb0a4a 0x1abc48f42ef9246)))) (q (q (q (w 0x23142ff85f7117e 0xbbe22186db05de 0x145429d853910d1 0x102c38980cb0e02) (w 0x170459e85df0602 0x78460686a50b86 0x1f1c41d8805066a 0x2202265c2191196)) (q (w 0x14540658301065a 0x1c0429d88690a72 0x102c35285c30e26 0x31fc2ed85d70bbe) (w 0x21143e3883b100a 0x232c17788bd1192 0x149635788950432 0x31dc26284db18f9))) (q (q (w 0x1f1c41d88051892 0x22542ef82ef117a 0x152406044db8d5e 0x2a3c07583970daa) (w 0x233426d88a91926 0x251c3548c0913de 0xbd417d871313c6 0x177c36281db05ee)) (q (w 0x2114265887f0a4a 0x1f1c41d88051192 0x159c2b186af112a 0x132e2b288c30ad2) (w 0x21a426dc5390a29 0x102c180853b0196 0x303459e86a51812 0x86446587c7100a))))))) (q (q (q (q (q (q (w 0xbf405b8c7a8a4b 0x31fc29286c1060a 0x1f1c402887f19ea 0xbbc45e86af112a) (w 0x30242eb40b78ac6 0xc8c18086c10166 0x30244e580b08167 0x2cc0ed89470d52)) (q (w 0x21840fb8211062e 0x17e400985ed1152 0x8644658805016e 0x278c38985651186) (w 0x159c35788951732 0x132c41d85690f8e 0x21fc00988a88167 0x22540598335065a))) (q (q (w 0x132c10c88cb0d5e 0xecc3c740b3917e 0x21fc4548a911506 0xc9c19a875f065a) (w 0x132e44a82191196 0x14961d983b50f1d 0x278c2a4c3831691 0x21fc67a80b7183a)) (q (w 0x22545cc87c71076 0x149454740b78d5e 0x2df425085da8daf 0x1b6e191816f0d82) (w 0xa8c48a84c51191 0x84469a44c58452 0xab4245855b1a5e 0x1274262878f0ab2)))) (q (q (q (w 0x22545cc8495094a 0x1b5c43088a91892 0x158c49584cb016e 0x131601188cd0d5e) (w 0x13145be838314c1 0x22a443086db03ae 0x2e6426580b70dae 0x201429888c71256)) (q (w 0x1abc44a883b0f8e 0x230c45f82191196 0x2de2b180b31182 0x245446381e70f1d) (w 0x30b436888c90cda 0x278c37d84bd0b16 0xcb46248b9915c6 0x23342ca821305c2))) (q (q (w 0x232c35788950046 0x201441d87c70432 0x21fc07c86d0898b 0x306437d84c50b16) (w 0x278c19682e11892 0x1654571856b0426 0x8c4668b99016e 0x20142b180b31182)) (q (w 0x1abc44a87c71076 0x232c17788bd117e 0x173422640b38432 0x2e42f986a90842) (w 0xc0411880d103ee 0x22f443f8cf515f2 0xb2c389872705de 0x8bc38b87590c7a))))) (q (q (q (q (w 0x278c4028c190df6 0x1b0c32386c70706 0x20ec5cc87c70166 0x2254170832d1892) (w 0x86446588bf0d5e 0x1a6c37a8a2c816f 0x13162fc82dd168e 0x132e2f681a108a5)) (q (w 0xb6c43483451039 0x232c0fb84531836 0x9bc08145cd8432 0x101c29283251932) (w 0x84c2e685f309a6 0x21fc67a80b71152 0x231c3138625098a 0x277c3c8862f06ea))) (q (q (w 0xbbc45e86c30d8e 0x2de05988bf0d5e 0x26fc292ca711191 0x2ce05980b7119a) (w 0x28cc624808d0df5 0x23045588524816f 0x278c05b88cd0046 0xb844088b7515c6)) (q (w 0x20144618213065a 0x1abc44a87c71076 0x86446582ef117a 0x22fc05988c50b7a) (w 0x1bf41cb86e0816f 0x1abc44a898101d6 0x2dc45f82191196 0x84c09388a88427)))) (q (q (q (w 0xcb45564127816e 0x19c44b7421385c2 0xcb41708c488a4b 0x21fc16e89f28b9b) (w 0x3440848af900aa 0x86446582fb0172 0x78410346d7917a 0x189a017c301005e)) (q (w 0x247431786d70f5a 0x12438082c918be 0x3442268455081a 0x1c9c519802f0172) (w 0x1c5c3ac87130e8e 0x1114031878509d6 0x165429888c70802 0x17344548955016e))) (q (q (w 0x1f1c5cc8525083a 0x1abc44a88051076 0xbbc45e89b103ee 0x232c09388cd0d52) (w 0x2cc46285bd0432 0xcdc5d2402f917e 0x13ac389870d066a 0x2dc2ca80630f0a)) (q (w 0xbbc45e8401088a 0x1f1c05988c51732 0x225409388cd1076 0x86446588bf0d5e) (w 0x784206896a8593 0xb9417382070e02 0x28cc4d882c9005e 0x173420087130e8e)))))) (q (q (q (q (q (w 0x22f42de8525083a 0x2cc4628b9905de 0x2334402883b0f8e 0x22fc3578895024e) (w 0x1762017c2191196 0x334223870103b6 0x1d7c07581150232 0x148c4bd851d10d2)) (q (w 0x22a401784210846 0x1c4c20e8c750b9a 0x2dc3e3883b100a 0x1abc44a8b990802) (w 0x16f409388cd0a4a 0x22f445f80b3118a 0xbe10c88cb05de 0x3184495844117f5))) (q (q (w 0x1b1c2b185691182 0x14c4463802f0706 0x225405980b70b2a 0x20ec40288bf0d5e) (w 0x34e2017c2ef0f8e 0x86446588a910c2 0x31d40d740b3912a 0x49e5f882bc816f)) (q (w 0x6be4dc867118b9 0x1462164c1b90ef9 0x113629182ef887e 0x13ae6a8819f02b5) (w 0x67e275819f0039 0xfa40de82db00ed 0x13ae37a839107d6 0x1ae236bc63510e5)))) (q (q (q (w 0x10b41998339134e 0x32143b246db8dae 0xecc1da84608efb 0x1e3e31a88d68f0b) (w 0x1ae41948b5d15f5 0x1b6c2168beb066a 0x214c20e89008db7 0x1fb23c8c6350c92)) (q (w 0x18d447c47c78a7e 0x22063578170908b 0x276c12346db8db6 0x371c597824780ee) (w 0x11ec12348cb8dea 0x1bd427a84d5165e 0x18d4324845a848f 0x247e07f898891af))) (q (q (w 0x10e21e843f0085 0x106248fc349123d 0xbac148492183d2 0x41414981028523) (w 0x1a62491c43d087e 0x40a49ec46105aa 0xeec3e6493f9396 0x1bd463c893c9283)) (q (w 0x25563558170927b 0x1a724b9c6351201 0x148c0b849778dd6 0x1f7c34488c692f3) (w 0x18d4323881b10a6 0x24fc381817092f7 0x2ae42fb8437141e 0x78460d497f8f1e))))) (q (q (q (q (w 0x1b5c0fb83470d72 0x2a0c64c831f085a 0x260c5f5897f1926 0x263e15988d69313) (w 0x1b1c0d484a50b32 0x1bac1ba884515d6 0x5941f783e70dea 0x45c08c82c3034e)) (q (w 0x118402484bd046a 0x1b6c0fb83190636 0x4c2f98baf085a 0x3ac08280ff0dae) (w 0x45e4bf8ab90a42 0x4144c441a998a6 0x59446b43198352 0x46424f818b02cb))) (q (q (w 0x308422a89970daa 0x1b5c35c842d0092 0x3fc19385f50bf2 0xc7415180eb1246) (w 0xc643bb8461064a 0x10fc210897f1572 0x5920c5c1a9022e 0x4645bf849f045e)) (q (w 0x10b40248c2108aa 0x17d42fc86d70d72 0x3ac49180ff064e 0x1184192831d0546) (w 0x10844bf8ab90eee 0x62c0d48117087e 0x8d4640845482cb 0x2a0c36b418b8092)))) (q (q (q (w 0xc9c55c862f0316 0x41419281f7063e 0x10b42f4842112fe 0x5940828325042e) (w 0x2baa08bc1170352 0x45e0d481170dc2 0x1b5a0b2c4d30ab1 0x784153418b9376)) (q (w 0x1b4432480f88353 0x1f4040858b097e 0xc6640d8bc281f3 0xb3a25fc7cd1571) (w 0x6f44f68357060e 0x13ec22b8bc7037e 0xb3e16a86f51a3e 0x211453e80f911ad))) (q (q (w 0x29341d2802f059e 0x2bec323862f0daa 0x1e3c21686b3022e 0x12fc57582a30bee) (w 0xba183cab90bf2 0x15a416786c706fe 0x161c2c888d7108a 0x45c323862f0b1e)) (q (w 0xa8c55c85f90d66 0x115e18384bf15d6 0x123c28d85a90ab1 0x13ec16784650be2) (w 0x25e04b809b1a3e 0x35dc136843d01cd 0xbc1c3892906d6 0x235c1098b9d17d6)))))))) (q (q (q (q (q (q (q (w 0x25c422858d01f2 0x2bac1838457078a 0x2bec323862f097e 0x17e421686b3022e) (w 0xa8c55c85f70f1e 0x16431a8318812f 0x2ae433d858d11ae 0x3e64cb86d50c8e)) (q (w 0x1641bf86170631 0x35ec1748c4911ae 0xeb41dc8aeb132e 0x19ec1518097072e) (w 0x45c57d85dd0c8e 0x25e55c85f90db6 0x15442a783ff001d 0xdfc0e480f1032a))) (q (q (w 0xd9458183150d82 0x4f404282e906be 0x61c1e58023078a 0x35ec1cb8afb0c8e) (w 0x4ea007c6490fbe 0x118425e845b06fe 0x191c01183bb078a 0x2baa078c649072e)) (q (w 0x2c0c0fe80f11786 0x18d440d8853001e 0x177433d8d7b05d2 0x1b6c04b811715f6) (w 0xe5c55c85f9085a 0x3c64408bea801f 0x91a09dcc1905c2 0x255c1e28845087e)))) (q (q (q (w 0x2bec55c862f0b22 0x4ec18c413d822e 0x2bec2ee867b10a6 0xe5c36a813d022e) (w 0x43c57583af08c2 0x17e436d8097001e 0x134c465400f9572 0x3a0cac4f5048e)) (q (w 0x25e42d8400f8c6a 0x119438284930956 0x2ae427a8099022e 0x263a0e4cab90dea) (w 0x2baa0fec64712ae 0x29f40fe82478f9a 0x12f4007811715f6 0xb3e0e488451572))) (q (q (w 0x21141678587048d 0xf140078ab90392 0xfac1a6818a8393 0x1b1c1ba816702d6) (w 0x235c109856917d6 0x211437a81b90276 0x1f3457585870b1e 0x1e3c08b8afb0c8e)) (q (w 0x17e421686db0bee 0x61c1e2800f1572 0x62e04b81c908c2 0x185423b881b16cd) (w 0x15442a783ff098e 0x1642b486c702c2 0x1b044a389a0859f 0x2fac6b082e10e36))))) (q (q (q (q (w 0x192438981710d5e 0x2045d8866d0fbe 0x1b4416788d700fa 0x1774323867b0566) (w 0x1e3c359811715f6 0x17e421686db0bee 0x11840c383c51572 0x91c0c580970392)) (q (w 0xdb20c5c00f1572 0x5544948d6106ea 0x29346bd800f0d66 0x45c57d8ab90bf2) (w 0x7260c5802315d6 0x72423084bd13ad 0x177433d881b10a6 0x1b541d286d10276))) (q (q (w 0x2ae42fc86db012e 0x2bec0c5802315d6 0x17ca0e4c635022e 0x10c46bd424797aa) (w 0x19ec0c38319073a 0x2bac09d800f0bba 0x17e436d818b0046 0x214c08b8afb1572)) (q (w 0xe1c12342cf8c6a 0x84c4bd8beb087e 0x65446b8319108a 0xb3c23084bd027a) (w 0x4ec0e4863510a6 0x62c011840515d6 0x17e436d8097001e 0x191c55c867b0c5e)))) (q (q (q (w 0x3e08b8afb0bba 0x272c07389cd0525 0x28b4258855e812f 0xdb45e383df09f2) (w 0x2ae4007893d012e 0x273423040978c5e 0x25e0078097075a 0x3e209ecb651571)) (q (w 0x177436d80f99832 0x35ec174839d108a 0x3e20c5c11715f6 0xba41ce88450bba) (w 0x3e608b8afb1af6 0x65627f84b10ab1 0x131434d85eb087e 0x25c09e818b05ba))) (q (q (w 0x3c49e802315d6 0x2aa04bc62f1572 0xf1416a869b09ae 0x21145388aeb012e) (w 0x2ae4317800f127a 0x118400789cc812f 0x2d340fe4097812e 0x2bec2c3856514fa)) (q (w 0x28b40ca413d822e 0xb7436b869b019e 0x2ae431786db0662 0x264007811715f6) (w 0x5541b64195812e 0x3e41ba81c9875e 0x165404b81950d8e 0x156a07cc13d078a)))))) (q (q (q (q (q (w 0x13142ac419582aa 0x5c40ca89d90316 0x4f41e280f90ac6 0x165404b8ab90c5e) (w 0x3e44a08aea81f3 0xdb207cc0971572 0xe746bd8bc7028e 0x2bac09d8bc3072e)) (q (w 0x1dc40d88531282 0x1b6c27d82db0c6a 0x1bd45a386970d32 0x19ec31780f9108a) (w 0x45c57d85dd1572 0x3e04b8187001e 0x3c04bc9550d71 0x3e635586b8801f))) (q (q (w 0x20d208bc4f512ed 0x2cbc542413b950a 0x18bc3078698827b 0x62e00786b31572) (w 0x158c0c58a1d0fe5 0x262c09d883505b6 0x4ee55c86f502e2 0x12441ba897d17d5)) (q (w 0x1e142c88afb024e 0x206c4298901078a 0x336c31a803709ea 0x18bc36a8997168e) (w 0x1acc0078a7f089e 0x2bac09d86d70dea 0x62e1cb8ab905ba 0x185c145816d1a31)))) (q (q (q (w 0x2f6c363832305fe 0x13ec5e38d7b073a 0x165422786471572 0x6561ba82e115d6) (w 0x2bec0ca8a450b6d 0xdd4193834317d6 0x62c1f683ef12c2 0x62e55c82dd0dea)) (q (w 0xb740cac62f19b5 0x3c4b942479572 0xc1e2b48ae0859f 0x35ec18ac3431059) (w 0xaf41d283a115f6 0xc6657582cf089e 0x75c1a1832315f5 0x18bc15b825304ae))) (q (q (w 0xc643de425785ba 0x95c01b83c5057a 0x1794359844f1572 0x29fc57582cf035e) (w 0x173457d4257801e 0xe0c1f487910686 0x18d4429825706ea 0x11845f585e5035e)) (q (w 0x13f427a824d00aa 0x29fc227824709f6 0x4ec37a82cf001e 0x6e455c82dd15d6) (w 0x92c09342478316 0x70c2c883ad02ea 0x13d41e2807708c2 0x2d1c66d803709f6))))) (q (q (q (q (w 0x179436a87c910a6 0x113c317844300aa 0x1acc167800f14fe 0xb74575813b0dea) (w 0x2952093c3971572 0x49c3c7417589fa 0x6e40de824702ea 0x1bd431782dd0316)) (q (w 0x18bc34c41279572 0x2d0a0c5cab90dea 0x2be434b84d70ba6 0x110c307818b0586) (w 0x2ae437a86b30c5e 0x3c216813b0dae 0x5c4542893a8317 0x62c3c786f50387))) (q (q (w 0x13f45978ab9024e 0x18bc093818b0f1e 0x5d2093cab90dea 0xb220bac6f505ba) (w 0x45c23081b918aa 0x70a0c5c6df0dea 0x18bc27e818b05b6 0x62e0938ab90dea)) (q (w 0x8d4100898d15f5 0xb7421686db0092 0x2ae409386f50586 0x62c09d86d70f1e) (w 0x145c0b8413b859e 0xb241ba86c70ac6 0x4ec08b84610372 0x1bd431781270dbe)))) (q (q (q (w 0x29c455c41179572 0x29f45e985a4824f 0x15b43c08dd68277 0x4ec2c6841d0df6) (w 0x1b1a09dca33011a 0x31d420e856d02ce 0x18d432488530276 0x113c3238ab90cf6)) (q (w 0x2bac167808d0886 0x179408b8845024e 0x49e167800f14fe 0x8c2668aed0b3d) (w 0x109426c8aeb0bc2 0xb3c0078a7f0a4a 0x183c34b413b908a 0x135c076824b0e86))) (q (q (w 0x18bc2d0859f034e 0xdd455c86eb0d66 0x8c0938aed0d8e 0x62e0078117108a) (w 0x2bec19882051605 0x116c36e8397076e 0x16240768d7b173a 0x8c37583c50316)) (q (w 0x4ec32486471572 0x1e3c16788450c6a 0x26ea076c117024e 0x1a6c16e842d0db6) (w 0x1b1c2d3816b09ae 0x1e4401b856d0356 0x18bc2c3858d078a 0x1794359844f1572))))))) (q (q (q (q (q (q (w 0x18d409d800f14fe 0x21143c780ed15d6 0x6ae1678127022e 0xb541f1880704ed) (w 0x1a5c34d836b05b6 0x2bb426b803707be 0x31d43d98afb0b4a 0x1e440fe839712f6)) (q (w 0x2bac0d58a7d0daa 0x18bc31a813b01da 0x1794359844f1572 0x49c08b88450f1e) (w 0x3b60078a7f059e 0x255c1cb8b3715f5 0x1b5c08b88450daa 0x1794227879101da))) (q (q (w 0x29f4575800f14fe 0x14941678117108a 0x1e3c0078a7f15d6 0x62a093c2cf024e) (w 0x1462093c1270c6a 0x1b5c0b8813b8a52 0x235c57180f08317 0x3c65758a330b1a)) (q (w 0xb3c2f084210315 0x3b6076800f14fe 0x45c422864701e1 0x49c07684cd059e) (w 0x5c407c8ab914e2 0x3294286846081db 0x3e61d5831c81e3 0xdd41bd836b0431)))) (q (q (q (w 0xd840488218822f 0x3440058800824f 0xa0c154877482e3 0x269a0c5c67f0d0a) (w 0x24410c88e5171a 0x79c23041ab8e3e 0x3a42fe8159139a 0x1c7c00885630356)) (q (w 0x1c7c35681270023 0x2aa074c52d0a4e 0x37c28a40ab89ca 0x6ae3558266824f) (w 0x23ba0d1c6ab0345 0x28120e1c8f10cb2 0x23a20f3c2c50c8a 0x68e35581a31386))) (q (q (w 0x2b0a0fec6011221 0xef4230423585c2 0x29ca123c36b077e 0x5fc2dd8bf308ce) (w 0x32f414b80770306 0xd4c0df83ef07d6 0x6e43d341838d26 0x1e140b28520849b)) (q (w 0x46a0b2c343063e 0xc7a12bc16702d6 0x254a133cb391aae 0x241c4ca8aaf0b7a) (w 0x229c221885f0e06 0x1c9411d42778c7a 0x17744ca803703ae 0x2764483423b9226))))) (q (q (q (q (w 0x16fc38e423b8476 0xa0e4868ce3167e 0x3ac05481f70476 0x33cc1708b9904ee) (w 0x1441a78c711176 0x2b2447a891310be 0x229c61188cd0886 0xa0a11dc9110c7a)) (q (w 0x9de488863d10be 0x62c386859d18b5 0x1b142b582fb0e26 0xcdc5cc863d137e) (w 0x229c221885f0fd6 0x20f404742838452 0x176c4ac840b120e 0x2b8c5cc82770506))) (q (q (w 0x23d4489823b10f2 0x308c46684431592 0x23e488863d114e 0x15b42b5838115b5) (w 0x176c36186c50b82 0x15b4365423b8bae 0x23c44842778706 0x217c3f5823b03c2)) (q (w 0x244431e88a70886 0x2712047c6af11fe 0x14ec04284c1035a 0x302439e81e10cf2) (w 0x278c38387750f2e 0x16fc4df85df0ad6 0x18f450282a90b7a 0x3034408818a835b)))) (q (q (q (w 0x229c13b81ad196a 0x236c27281fd0d5e 0x217c3f58827011e 0x244431e891311fe) (w 0x10dc01b408f91d2 0x62e299846b08e2 0x224201bc5f9006d 0xdda0d6c8bb065e)) (q (w 0x160a0fec09d18da 0xfea11dc07500e2 0x152c354427787f2 0x211c2bf83630b7a) (w 0x189c01b85f904b6 0x17402c805b168e 0x1bd403e807b00f2 0x59441b42838d66))) (q (q (w 0x1c409c8841151a 0x120c1ac82ad0ab6 0x20da14bc37b0ab2 0xaec1ae89cf073a) (w 0x118466e862704b6 0x211c209892b052e 0x20bc141884b0aca 0x158c076862f1782)) (q (w 0x18f442b837b0d8e 0x96e17188431846 0x210c12d86ab10b5 0x2924199886a84b7) (w 0xe5c6ba88830306 0x152c074835f002a 0xb8c17883590e3e 0x239451a86f106f6)))))) (q (q (q (q (q (w 0x16f435488dd002b 0x238436682e3088a 0x60e38f8a3481d3 0x132c316849b14ed) (w 0x1aa42df88e30bd6 0x2e3400a88e50bea 0x237437982e306b2 0x560c180e90d9a)) (q (w 0x1bc42fa84cb0c4d 0x18bc5c68abf11ca 0xcc1bd83591846 0x6ac00ac6ab002a) (w 0x3a4372818281d3 0x56355801511d2 0x18f447d897111e1 0x368a074c37b1846))) (q (q (w 0x18bc36c83971746 0x3a43758c2301da 0x71c3ec40e98046 0x54a0c1c54b128e) (w 0x3a20d5c3e9197a 0x2ee46d1428393de 0xb8c0c18a96852f 0x60e1bd86c71846)) (q (w 0x1c5c394875102e1 0x96c1718b990e0e 0x5b461184a50052 0xdec181837b0d8e) (w 0xb8c61180ed0c26 0x208c6048768855b 0x1aa41568337019a 0xa4524801504b6)))) (q (q (q (w 0x1b1c0b68c23094a 0xab6171837b0606 0x96c3948b990e0d 0xdec3638c23094a) (w 0x152c2ad88f2856f 0x1f6215ec5630272 0x34419b82bd1746 0x3b415680b9056e)) (q (w 0x18bc0148a49002a 0xc0c363816d1846 0x2162068c2e306f6 0x219a156c2dd0dea) (w 0xf3419688b10c12 0x1a7a15bc2f1066a 0x1545fe42c989ea 0x6ac0dc817508c2))) (q (q (w 0x6ae16e878507de 0x308c167c62f0d2d 0x3b2181c4f50dea 0x15fa18cc62f157a) (w 0x173c2f287fb0bf2 0xe844d18b17073e 0xcdc5698b7d1726 0xac00a825b05c6)) (q (w 0xa2c1bd86c7094a 0x1c4a1cfc0d11846 0x21b41dbc5690306 0xa2c18c839f0fee) (w 0xdec61186c7094a 0x12f4068802b04b6 0x1a7416e888e8633 0x344611862f03c2))))) (q (q (q (q (w 0xc0c2ca8319002a 0x35ba181c6f509ea 0x7840684319806e 0x35242b489fa8773) (w 0x251c589874f0e26 0x9142de86a91022 0x236448281e303b6 0xee444786050bf2)) (q (w 0xb8c411831911e6 0xac00a825b06f6 0x2040c1431981a2 0x2b4c1cf8b7d0e26) (w 0xac12d82e3066e 0xa2c1bd86c7094a 0xeda040c0d11846 0x1b1c252802b04b6))) (q (q (w 0x344611828b06f6 0xe7c01b886c873f 0x5404087f710c6 0x2062ca83191782) (w 0x152c0048cf11a91 0x1d442ca8b7d073e 0x173c354828b0e2e 0xdec3638c23094a)) (q (w 0xb8c12d80d10056 0x219c0d583cc8633 0xede37a82f1064e 0x2f041db83790631) (w 0xc0c1bd83590d8e 0x141c0a143b78102 0x173c39b87010d52 0x191c01587070e26)))) (q (q (q (w 0x1bd43178b468773 0x23ca1dfc88f0777 0x1b2409c856712ea 0x239c45c8a8d077e) (w 0xdec00a8081076e 0x152c2e086a88273 0x4e43898b7d0e02 0x71c13e83bf0d92)) (q (w 0x22e4546839d1b46 0x1654068802b04b6 0x2dcc56988230102 0x5443b837b05c6) (w 0xd0c0d54139876e 0xcac09c41ab8dea 0xd6444781ab1172 0x21dc040830305e2))) (q (q (w 0x3440f08015076e 0x27dc15e8d488103 0x1d442e786a903b6 0xb8c47e8ae30e2e) (w 0x344145802b04b6 0x308c1bd86c7094a 0x50a09cc0150102 0x1d440ed8d491292)) (q (w 0x1c1c38b8b7d0e6e 0x96c171833715a6 0x1294068828b0056 0x6ae611837b0d8e) (w 0x944107810302c9 0xb7406881d70686 0x3b463080f5006e 0x308c1bd86c70ac6))))))))) (q (q (q (q (q (q (q (q (w 0x6aa07ac0150102 0x1d4435481710172 0x1c1c38b85cf0e52 0x3d443382ff06f2) (w 0xa2c015825b05c6 0xdec36384a501a2 0x3b430985470272 0x27dc0d540f59846)) (q (w 0x21b40d5c33716e6 0x204c1cf420f86f6 0x4e407a820f12e2 0x6aa040c37b0102) (w 0x243c40f8875073e 0x2e3400a837b0102 0x34ec07f81648103 0x1ca43a889f702e2))) (q (q (w 0xb8c57187070e2e 0x204084802b04b6 0x12942b180d10516 0x2e24611837b0d8e) (w 0x23c41ac828305e2 0x3d65c6881f073e 0x2df40b68b2d1a75 0xac12d82e311ca)) (q (w 0x1b1c25280d10516 0x2e341788c2306f6 0x2e3440f839f01ea 0x27dc03740f58102) (w 0x1fc004881312e2 0x63c14b4007800e 0x352405f81430106 0x1c1c39b82e313ee)))) (q (q (q (w 0x96c01587170ea2 0xa2c1bd86c7094a 0x50a004c0d11846 0x71c1ae83630742) (w 0x1c1cf80090016 0x1d4418c85cf0d52 0xb8c38387170e6e 0x344145802b04b6)) (q (w 0x308c1bd86c7094a 0xe5c1bb82b6800f 0x58c1bc835f064e 0x1b1c07a80070ada) (w 0x1e040837b05c6 0x1bd40df83970541 0xde447e835f064e 0xd640af856d02c6))) (q (q (w 0x243c1bd82e305e2 0x1aa2037c015171a 0x173c19d82ff08b2 0x424171839d03c2) (w 0x1bc383875b0e52 0xa2c12d8081000e 0x308c1bd86c7094a 0x1aa203fc0d10056)) (q (w 0xb8c2e781830012 0x96c38980151046 0x1294068828b0056 0x71c611837b0d8e) (w 0x1b1c037807f1b46 0x1c04080d106f6 0x1be3bb85ec800f 0x271c0e3854b0011))))) (q (q (q (q (w 0xdec36380d11b46 0xe5c156887880ff 0x23fc1af833719e6 0x1b1c5ce816306f2) (w 0x244c1bd82e305e2 0x2e340038911002a 0x1bd428b40818506 0x14dc3f640838ae2)) (q (w 0x145c0278b46817f 0x13c05f40f58dea 0x204449840bf82ea 0x4e648385bd048a) (w 0x2fc46d80f50bf2 0xac1f6808311ea 0x2dcc37a82dd104e 0x20e304887911d2))) (q (q (w 0x17e447a813911b5 0x209c01580370c0a 0x3d614d89b0817f 0x84410a8c3d0a39) (w 0x2a407580f5120e 0x148c07ac1f7104e 0x94c1a188bb0736 0x75c46d805504b2)) (q (w 0xe5c30482dd0056 0x20c05f80190372 0x182443c8b7311d2 0xe5c0e382ab04fa) (w 0x34412d835f0fb2 0x2e340038911002a 0xdec17180810506 0x1b240dc8c568107)))) (q (q (q (w 0xe641dc852301ea 0x22ec054831301de 0x964129834303ee 0xac084805511d2) (w 0x236c37a82dd104e 0x78c05f81d70032 0xdec17f8083016a 0x2e34488808103b6)) (q (w 0x5414180d1000e 0x22ea077c2e304b6 0xe5c3c281f70626 0xd3c30482c904a2) (w 0x76c05f80ef10f2 0xb74040825b03c6 0xbfc04180b50dea 0x545c6891105c6))) (q (q (w 0x1c1bd80d103ae 0x4fc05f40838506 0xdc0e3827d11ea 0xe5c1648da3138e) (w 0x33cc43c82ad0f0a 0xbc437a8083066e 0x244c068825b05c6 0x244416e8081002a)) (q (w 0xde1418b8d000e 0x2400581c710b9 0x173c39b86a900fe 0x1b1c14584a50e0e) (w 0xb8c47f89711846 0x344015825b06f6 0xdc0408283000e 0x245e088908013)))))) (q (q (q (q (q (w 0x5414180071226 0x9640e781f28013 0x180c25786ad002b 0xde1a886f105ba) (w 0x216a03fcaef058d 0x210a040c73116ae 0x2fe41980838d5e 0x1c3c0cf40818102)) (q (w 0x3be07686c281a3 0x1a72035c0eb00d5 0x2cb442140f58972 0x20ac19688370273) (w 0x4fe0418833066e 0x96c41d8b0b0231 0x28405181391056 0xd0c0418833027e))) (q (q (w 0x1da041c081105e 0xd3c39041398296 0x58e00480be8287 0x210a0a1c2dd0285) (w 0x2840518db7133e 0x20bc0a1882b027e 0x299442f41658102 0x59442b86830cba)) (q (w 0x29405381631076 0x58c4b2884e82c7 0x14820b1c081105e 0x108428c852900d6) (w 0x28c05384551086 0x58c41f813f0142 0x204304882e80d7 0x15ec5f44163872e)))) (q (q (q (w 0x5b627a846082cb 0x29c0b8c63d0d09 0x290c0d240a5814a 0x52c1d781b1014f) (w 0x89403b89cb187a 0x17ac0358211042a 0x20bc2fc82dd0f36 0xe5c3e6414b8102)) (q (w 0x20ec0568b0310be 0x20dc09f814b02eb 0x215c03581f70106 0x20a4113414b814a) (w 0x1ac0a5808309c6 0xdc40b987d48307 0x1f04170838b1066 0x60c1cb8b710626))) (q (q (w 0x215c41b8081105e 0x52c04182ed014a 0x5d409f806b03ee 0x1ac0fb8083106e) (w 0x52e0528857027e 0x210c4c08c8f1095 0x2b418b841301d6 0x20dc09f883b05d2)) (q (w 0x116c03581f70106 0x1e403d807d00b2 0x217a0b9c05b00ba 0x215c0a58173021e) (w 0xbec08d4175814a 0x58c357882b1066 0x28c647884b1086 0x2864fb813f0142))))) (q (q (q (q (w 0xfb434f81b902d9 0x39c2ad40a38dea 0x84405088471396 0x20441785f900d6) (w 0x5cc59f89df0ac6 0x280442780a510ae 0x1640a5845b02ea 0x17403c807b00fa)) (q (w 0x16603581f700b6 0x16418982e1017d 0x7dc09f8083106e 0x1cc442d405980d6) (w 0xe449b405980b2 0x17aa013c059004e 0x2ac467405b8bfa 0x1aac4ad88df11ba))) (q (q (w 0x14b43798af480bb 0x17602e806b8372 0x1aac4d380111469 0x174048806b0432) (w 0x16c21f8461006e 0x270c5c5815900aa 0x32a2008cb4f0d56 0x460ac80110a6a)) (q (w 0x1da01bca771015 0x9ac0a881470902 0xfc4d8405b84e6 0x1bc440f403f807a) (w 0x1ae26b845480bb 0x204a03cc34912d1 0x205c49286f30f26 0x203202ec05d007e)))) (q (q (q (w 0xd5202ec05d0a4e 0xca418b407b8bfa 0x1ffc170807b0ff6 0x2d7429a86ad1006) (w 0x205c02e803d0076 0xccc5d6403b807e 0xec3fb86ad0ffe 0xfc40b80110ff6)) (q (w 0xe419a82328023 0x7840088823007a 0x200c59687f68073 0x44411832d066e) (w 0xd431c4011901a 0x1fec0088009100a 0x4601f88170072 0x443ff86af1019))) (q (q (w 0xe60df87c68023 0xee35780e11105 0x1fd201ec23b0fe9 0x22b201fc3f10532) (w 0xec197805d8d5e 0x13dc2b985b28077 0xd940b0818c80f7 0x29f429e407d86ba)) (q (w 0x9ea040c0110566 0xad41474083870e 0x7406c8c028143 0xfa40da82db02b6) (w 0x261c1d880830e1e 0x1bac011834d070e 0x1abc21b86a08107 0x39a052cab30046))))))) (q (q (q (q (q (q (w 0xeb4348836b04da 0xe1c217843308c2 0x2fe0da8ab30157 0x14cc0948cc708d9) (w 0x1dcc57e846c8237 0x7ac28e81251082 0x161403b811b0616 0x14cc357834d0722)) (q (w 0x49428e411b8376 0x14cc08d84f908de 0x33ea08dc047017e 0x4940c584a9096a) (w 0x6ec29984f90a36 0x1a6a05fc6b3017e 0x7ac3b9813308be 0xe4403b830b15e2))) (q (q (w 0x6ec299834d017e 0xb5421786b3008e 0x2fe0da843308c2 0x46c05f811d0a35) (w 0x2963598533014a 0x2a341b2827f0c35 0x2f405d87510d52 0x3124266872f0112)) (q (w 0x29341ce8b1b1832 0x16400882e9124e 0x231451d887e8177 0x1334005872e817f) (w 0x29341ce80bb1892 0x2aac05f82e9124e 0x345a05fc0590022 0x2fc21084690952)))) (q (q (q (w 0x11c01185330212 0x2fa08dc4f90d66 0x46a092c4690842 0x2d9402e803b01c2) (w 0x11a425a8d648237 0x46c1c381c90156 0x14cc359804709f2 0x21044d2404780ea)) (q (w 0x46e039851f1a0e 0x4a606c87730261 0x46c2108437017d 0x11c37b87f5070e) (w 0x3841a6810900ea 0x8c299805d0076 0x2aa023c0a50d66 0x108421b80bf0392))) (q (q (w 0x17401d80e10212 0x14cc28c80a58046 0x1182023c0470722 0x14642868433104a) (w 0x2bc0f740ab8a66 0xf9c16a86f6815f 0x3f423083ad07d6 0xd3408480bf0a36)) (q (w 0x7ac185411b8d66 0x1dc28d811d0ee6 0x10bc219811b0376 0x3841a68421086e) (w 0x2ac299805d0076 0xeb41b740ab9566 0xdc441280be8237 0x2494210801d08c2))))) (q (q (q (q (w 0x42428c850d101e 0x14cc02e803b01c2 0x7440558073008e 0x1a8c4fc8882823b) (w 0x38408e81ee8263 0x349208ec0ab00ea 0x1f74137862d095a 0xbc47082e90262)) (q (w 0x1cc00e84610d22 0x6d407e81348263 0x146a098c4210262 0x10cc06c8131023e) (w 0xc2c5598437085e 0x3841a680ab023a 0x11c357853300ba 0x2ac1ba86668157))) (q (q (w 0x492023c6af008e 0x38408484b50c16 0x13dc4af86b30a66 0xec02e8047037e) (w 0x6fc29984f70b66 0xf45f340ab808e 0x14cc35780e1069a 0x24bc58d403d837e)) (q (w 0x1bb44748cd5017e 0x4240558391007a 0x14cc02e803b01c2 0x1a8201dc0470d5e) (w 0xe1c01e86ed0d5e 0xee0238bb50076 0x1ec1c880a51569 0x11c0df85330076)))) (q (q (q (w 0x17fc158403b956e 0x11e5bc8906807b 0x2232007c00f0d85 0x18ea02ec889088a) (w 0x278a03dc0590022 0x16449a40a580b2 0x2fe02c87128157 0x1c5a031c05900c5)) (q (w 0x164383411d80b2 0x4402c8088823f 0x4402c87148113 0x4402c8708824b) (w 0x16400886fa8263 0x4402c8a528267 0x4402c891a827f 0x52e00886f8828f))) (q (q (w 0x1cba0acc0110e01 0x2a4a0b0c01100b2 0x4426e41638022 0x5ce00885aa82db) (w 0x5d600880590b5d 0x2c5a0c1c05916f9 0x1bfa0c5c0590022 0x44086418d8022)) (q (w 0x6ae02c865e821b 0x26820d8c011128d 0x2e520e3c01100b2 0x4449941c980b2) (w 0x1645f741d180b2 0x4460441e38022 0x1640088bc283d7 0x164008859283df)))))) (q (q (q (q (q (w 0x83e0088a1283e7 0x30da113c0590e39 0x44344423380b2 0x1643ba425b80b2) (w 0x9be02c874084db 0x9ee02c80110a61 0x9f600880590581 0x125a13fc0590e35)) (q (w 0x1072145c01100b2 0xc42147c0590022 0x1daa14bc01100b2 0x253a14dc01100b2) (w 0x3312008c01100b2 0x16458442a180b2 0xaae09980a480b3 0xd4c0df87f3007d))) (q (q (w 0x9a403b42ad8de6 0x223c50d88b88563 0x134448542b5960a 0xb0654d8906857b) (w 0x242c450832d1169 0xbee0b7818285c7 0x68c15e43038512 0xaf657786808347)) (q (w 0x612188cdd50a35 0x2784230431981be 0x5e45de433b939a 0x40c59d41798a36) (w 0xd4656b826c8693 0x51a1aac6ab11b9 0x15b4155435d8cc6 0xd8e506888486bf)))) (q (q (q (w 0x30741b2c2fb0d85 0xeac0688c8c86e3 0x1182068c3471356 0x336c27a84fb049a) (w 0xb8419482fc849b 0x2cb4457437983c2 0xe662c388dd10da 0xe6e05f81b10d51)) (q (w 0xe7e21a84f308dd 0x2a921dbc3351431 0x18f447d43b98872 0xf1615d8414877f) (w 0x17621e5ca850a29 0xacc0a343df8822 0xfbe0a8836c87c7 0xf021fdc37f0315))) (q (q (w 0x63c14b43c18dce 0x1b54159808d0a9e 0x329c29043ff8b0e 0xdcc15d8a40880b) (w 0xc741c4838b033e 0xd1c1d580d1063e 0x357428782228827 0xc7c18e838b033e)) (q (w 0x3461a383ab01a2 0x67e23084f51975 0x3ee0db80fb0269 0x16e411d81811b5d) (w 0x1a4c0df8137179a 0x15040198a7306a6 0x6de2b585e68067 0xfaa11dcd691111))))) (q (q (q (q (w 0x2ea1a9c3e70d1e 0x1fca20ac0ad03f2 0x1e14275441d85ba 0x109619e84fb09ea) (w 0x1d62216c34f14c5 0x74444d44318112 0x1bd416f4435971a 0xd041c383ab07d6)) (q (w 0x6fc04a42df837e 0x127c0e440958a5e 0x167c36186c702c6 0x1aac456416394fa) (w 0x115620685d4889f 0x2342040c84d0101 0x176463f840b1896 0x158c25280a50296))) (q (q (w 0x1b1c36280cb05ca 0x1f4c30c830505fa 0x89a182c8dd1732 0x115e606826d1022) (w 0x198422b8a05044d 0x23ac1c083830fa6 0x115e2de85d70b7a 0x226c357878b11d5)) (q (w 0xbac189445788ae 0xb7440e42eb923a 0x119e00488c088bf 0xcb4457832718e2) (w 0xd54479833710da 0x175c17b86c488d3 0x11a6234889a88db 0x11be2de81af051d)))) (q (q (q (w 0x2372238c9451af9 0x1246234848f8d5e 0x124e14489dd0305 0x2be224bc1bd07c9) (w 0xfa224fc289050a 0x2cfa254c2dd0696 0x23bc07789f70606 0xc0e2df88110fa6)) (q (w 0xf542db8a8511b9 0xaaa1eac2db07a6 0xb841098c19093a 0x23d44df85df0b9a) (w 0xeac1d884c3115e 0x18f426f86810d0a 0x226c3e983d511e2 0xb0c1aa88f3091e))) (q (q (w 0xb0c0b888f08427 0xebc5e088c082e3 0xb7427a888508c2 0x23cc247889b02e2) (w 0x84c26b82b906aa 0x84e1d687ca82e3 0xb846248a990021 0x137c36983ab115e)) (q (w 0x226c2ca8cdb0c5e 0x23d40b88397091e 0x3124008417193de 0x199445782e10023) (w 0x10d446086d30756 0x123c44d85950fa6 0x23d40b888f1072e 0x13bc405417193de)))))))) (q (q (q (q (q (w 0x1b4c10981c3099e 0x1f4c33d84351182 0x27bc47a8397091e 0x84c23341c382e2) (w 0x5c40e188f109ea 0x123c234848f1136 0x70e25984a682e3 0xaf4055810d0cfd)) (q (w 0x1f4c36886d3158e 0x16543e982fa8573 0xd460e8884857b 0x1d6460e87ee87ab) (w 0xf5445785cd0112 0x199447682bd093a 0x1b0c15c865d0cc6 0x23cc247889b0d8a))) (q (q (w 0x4e46ce408986aa 0x1184457847d1296 0xd5447981870b9a 0x4e215cc27104d6) (w 0x16c230847d1296 0x22202dc27104d6 0x1f4c21a88c10c7a 0xe0c0024089891e)) (q (w 0x4e42ef80888273 0x123c44d89ef11ea 0x2e6435b81828113 0x23045e3849503c2) (w 0xb7444286c71782 0x226c2ca87d30d3a 0x1bd41aa88f3091e 0xdd404488f10922)))) (q (q (q (w 0x4e431786c48273 0x2f1c233413986ea 0x123c44d813909f6 0x336a09cc08911e2) (w 0x1bd416a8d7f092e 0x1dc23e87b8857b 0x6e41f28461165e 0x23c427e86f5037a)) (q (w 0x16c31243d58112 0x8044578c8d086b 0x1a5c1b585f711da 0xd9458e44698eae) (w 0x8c423483658c5e 0xaf41ea83ed0586 0x23044778c1d1732 0x22140f08009141a))) (q (q (w 0x16543e984fd0032 0x1bd40b8848f1136 0x4e404488f10922 0x221460e82fa857b) (w 0x1b0c0de83ed05ba 0x1f4c31783e50d8a 0x4e45cc86f50b2a 0x226c0b8808911e2)) (q (w 0x16c1b64089891e 0x2241b587570c4a 0x5c400488c10272 0x23ba044c48f1136) (w 0xaf446880890606 0x65c14b40898b2a 0x6bc58f87c9149e 0x306209cc5c90b8a))))) (q (q (q (q (w 0xd14133417185c2 0x3a4247889a857b 0xc0e0448c6f1182 0x29429d81eb1969) (w 0x7ba1eacb9903c2 0x16342c58c1904fa 0x22447587d3149a 0x11a6174839d0922)) (q (w 0x125e004833d1135 0x125c253c4e31181 0x129a24bc21d063a 0x22bc2ee861308d2) (w 0x2a62234c8f5092e 0xeac0a388af05c2 0x2b8c60b88c10156 0x1abc44d80071732))) (q (q (w 0x124404488eb0fa6 0x1b4c36a89970b1a 0x23ac47a8469072e 0x134c2f940078112) (w 0xc4c66f895103ee 0x124417080e91182 0x22bc04486af1136 0x1b8400383970606)) (q (w 0x1abc44d4007800e 0xc0e5cd828e81d3 0x2304147858d1551 0x1f4c5cc800915c6) (w 0x3a404488eb011a 0x1e00388ed11ea 0x18f464b84570d89 0xec4370800688af)))) (q (q (w 0xa0c0744469800e 0x1e00384691182 0x31a2074c08908ad 0x29c447842838746) (w 0xabc14b445781d2 0x26c45358884852f 0x21b408c84490092 0x64c2d284e918e6)) (q (w 0x1e0c36a88af072e 0x2ac2c6895718ea 0x23460b8b99051e 0x3a422b88f515c6) (w 0x123c44d88eb0fa6 0x226c23380890922 0xe9891e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3758301189),(2,925756),(3,1058465773495017562),(4,483381),(7,15705366620),(8,314465787518850528159203737646),(9,132506654793897),(10,5192893615758249932035316247748744),(11,136903023509662),(12,132506252288169),(13,905316444572688534),(14,981874339568910491),(15,954870335467126933),(17,2089179),(18,16108069021),(19,23576857594774246886965257),(23,1523770),(24,2089143),(25,5192913425520658895389188076929177),(26,127006143865001),(27,1080993117816586439),(28,1085491220020011161),(29,905323592807555193),(30,127007083274398),(31,77380107959948125895196832),(32,8892186428074263658665),(33,1044962120498880663),(34,594282856382804848253833912473),(35,9371981919625543467102),(37,12819267636),(38,145140366901257),(39,15906611389),(41,11275534473),(42,13423018121),(43,6107398173),(44,22971214034791723016847364),(45,8670884048183659610267),(46,1080990365681442856),(47,3219773),(49,1842014031989407748),(50,11476992165),(51,1153022671489073260),(52,62129319616553),(53,114903864623112),(54,3800470662737129971748),(55,1044962120499126430),(59,13691617436),(60,100616656674969),(61,38387490431887329816985604),(62,85232590976020240381853719),(63,11216192416093779099688),(64,572010485298987032),(65,9408924947918552891545),(68,15101280346),(69,274750366615412774),(70,69825901371471),(71,1144050660901912702),(72,136903896236219),(73,1153054011597586605),(74,140202833838233),(75,15704457325),(78,100617462005913),(79,129758144192675),(80,131953275003048),(81,72846340934445991388905646),(82,1747438439814627332),(83,7158192473599686992026),(84,252231819259592726),(85,1769956437951479812),(86,571989592027619366),(87,7822338329890272903333),(88,13020446739),(89,6863008549512208138260),(91,1297106518113787932),(93,4685738737890257813528),(95,1783467236833591300),(97,106663500767381),(98,116558635663509),(99,1144046262183952436),(100,873787398487720084),(103,72846340961476386118508697),(104,633900564417391373831579820200),(105,83417947822950443213070344),(106,1243022086335823893),(107,873787398689071253),(108,873797844385079445),(109,959373384130699413),(112,110513066680473),(113,873802793664045225),(114,127558852665547),(115,986394983572717723),(116,14630576218),(118,1917037),(119,1917020),(120,117111478665369),(121,1252017190694215698),(122,9445818454759481909424),(123,873798943896707223),(124,102816686727334),(125,68010047175525681025196168),(128,8634085131779922862176),(129,106664910143639),(131,819744752983539863),(134,1765463286167887918),(135,17114734779),(136,106665380077737),(137,802861),(139,1121500772228898869),(141,846779546028294298),(142,1823999633479925764),(143,1805985234970443780),(144,855784545655660693),(146,220457316237342),(147,8117540287062857719961),(148,65289152424652422851592345),(151,900812289283104805),(152,224855362748446),(153,213860246470686),(156,572015983460827177),(157,14295810201),(158,77380144848953017135440080),(159,217708537167902),(161,1085478022457639065),(162,75264229494189392565485730),(163,215509513912350),(165,1751936541212688388),(166,986394981894955163),(168,873801142920011931),(169,9445800431013915459760),(171,8633950029289935356063),(172,1787965338231652356),(173,981891931754954907),(174,1008926177526538335),(176,2251540603391880423469506143387666),(177,4685909895569301995524),(178,8892344072205713907872),(182,279803768318201326599764410372),(184,571987942693052463),(185,2877899259225504448536),(186,2576106203002671378922245099552772),(188,594279228904257146171665088661),(189,14499375053308271304738),(190,1144046262184312928),(193,29017651170514561027768324),(197,314460346836157933512206548996),(198,216060678782980),(200,698225990808482368784529850389),(202,1085491219214499949),(204,3680028592285670980589248279334514784429506594),(206,76775349875215683592568993),(207,1085491216932651161),(208,1153054011530477741),(209,1080992561953177711),(212,571987942558785577),(213,188185928803782732706757197828),(214,9371765736944067092537),(215,69825901379663),(216,1787979085415464964),(217,9372031486162768306302),(219,7181443149),(224,1008894837821505688),(225,15772295373),(226,459394102711345189),(227,2576143350272859847990536810676254),(228,32946032764349315459284996),(232,572019281190412292),(234,1067480670539563211),(236,463899901496205347),(238,9150409311109021220904),(241,1751970081485447198),(242,10773132750418941878306),(243,508960089106128937),(245,213861655527428),(246,574473698879455158262861996185),(247,38387527320874626991898654),(248,98967322140834),(249,3542202753600092225566),(250,98967590600869),(254,69520023853918551547330713),(259,10846928735012546469922),(260,10847144907794660253730),(261,10847144912193109418018),(263,152462619176768968098183432978306431131652),(265,13825990843),(268,16711630906),(269,71032915225967506482290846),(271,12483231802),(272,819750800968704162),(273,1035923583082487970),(274,132506923262125),(275,267424670747215345202523111461),(279,8523489359),(281,22971841336692315527544836),(282,752131927787872278),(284,15503917251),(285,8634112146777865699368),(286,14496817305),(287,14228611241),(288,17114448063),(290,56630956286002),(291,927844889882189994),(292,8264979114616651776094),(293,1053944579466543165),(294,77380144848953014853435566),(298,8855473044873034522677),(299,274750365541539848),(301,38386973792437332555030532),(305,127558852534455),(306,1058449279075770522),(307,8523323608043005337753),(310,22971398560786952654913540),(311,188182603630526434778720468996),(315,4631060530),(317,58830314971140),(318,314470925711986938247729496068),(319,188183812888432482579298582532),(320,69826572541994),(321,69825901027375),(323,62129789599789),(325,2576101250941131395784070798860322),(327,38387195153348622668759044),(328,58829375463459),(329,1044962120968724638),(331,2877975834164675797022),(333,117572205408125438044741662),(336,29017651170517309806837764),(338,118761081651353),(339,571987942156083236),(341,23576857594774246886965252),(342,75264487775642866073075865),(344,1058458074095050908),(345,8523595823),(346,1116992775226982457),(347,72844791214251076483489845),(348,39050494444135679372149254592806690847),(350,1040444776372428953),(351,16711950486),(352,1144040757645918246),(355,1369121227842879528),(356,9445818460807936729264),(357,1369155862660497452),(358,1369155862660481064),(359,1153054011328954477),(361,8855256909476933795897),(364,72846340857881498182033544),(367,8301877106917078532249),(369,9150639002940380889145),(373,486422848375021603),(374,126456052408487),(375,15503917263),(381,29017651170514562168750084),(385,38387195153356869005967364),(386,539769060173228648576202276882),(387,6107340829),(392,972808307985293332),(394,102816619552937),(396,66498779238544706291056793),(401,544968543952085028),(413,127558852468894),(415,1040435979809628329),(420,8486376073401455673506),(424,1541601795786501829619875588571140),(425,8892398101105913299104),(426,16711893082),(430,14462819373070820950046),(431,240188478024704187820832702468),(432,1144037462735388731),(433,981877084924887093),(434,4807168787756623782147358613340164),(436,127558852632771),(440,267424066026001572463403933700),(443,104465954168985),(444,32989040255017),(454,954852741670437013),(455,102816619602077),(456,13691756725),(457,102816619372694),(460,8043352426622730289176),(461,242663753566461070070711025668),(463,72846340961481884079562888),(475,544964695325745172),(476,129206509404355),(477,1085495068645990509),(479,131956428611680),(480,140204444180663),(481,112162938249370),(482,100067035119783),(483,17114652855),(484,130306960507067),(485,8302007727799953358996),(486,810740300024061992),(487,69826572542026),(488,837769598329520182),(490,299615644465609952325743616004),(493,100065961246871),(495,11953931554313545990180),(496,1058450378654703789),(497,1765480879226470430),(498,132507057873052),(503,7158192487895150117023),(506,126457461932231),(507,405366852450582597),(509,314460346836157934612724940804),(511,314467903397424398024279801910),(512,843853),(513,1121528813467631817),(514,127006882128055),(520,1459208065542299714),(521,9445854490703997395127),(522,4685738737890257870872),(523,1080993117481009349),(524,8892371076208338976932),(525,112163609419970),(526,9445818456957162692761),(527,116561924391109),(530,1085491219281666229),(532,1468216364308684866),(533,98531217794714170529488921),(534,9445579739237602009241),(536,167680758104094),(538,8707921651519154569371),(544,1035941177416278210),(546,8523751527),(550,127008694247631),(551,16711598134),(553,102266125508775),(554,59380205166659),(556,1243039128766054421),(557,579387977797812130688010534940),(558,76775940211555689762717816),(559,8892344056810604667033),(560,13825851550),(561,13503521126143666995231),(562,1040455222068428958),(566,59380205035573),(567,4685936889675114577924),(568,596754805792061237091393298584),(572,113813212414147),(575,59380205248579),(583,14631215194),(584,14630469689),(585,242665265351105040194449145860),(588,100617059377302),(589,9445818462457674080461),(591,4464440862148634419225),(593,72846082639502610794053768),(596,9445818437715709305001),(610,8892393620047281062057),(612,69825901223974),(621,8302025742198462685332),(625,129205368479907),(627,12396644407632502292552),(629,8892344065607100465333),(630,53332421287981),(640,1080978823360118984),(641,15905644612),(642,1080987069898670280),(645,1801489334542024722),(647,1058448729051619482),(648,16107864156),(669,544964694386090003),(673,1144046262183968822),(676,418865555228098589),(678,1085497268139466921),(681,7527100343922078220436),(683,13355507750),(703,569483248557709473859642834972),(704,463901001746030600),(717,1040432681274597526),(726,8892393616749953941665),(739,102816619503766),(741,4686017986905946644521),(742,572023676820955167),(751,7583735853),(753,60480321019942),(759,1013430876397707417),(771,7248191533),(772,1085491218006483097),(774,1080990364607701016),(789,131955623452775),(793,113812943610006),(807,16108069098),(808,15771975789),(809,15772115119),(811,819754098429468729),(813,1080956278068961333),(838,8892398120349514530976),(842,1058448727910678691),(848,139654084739284),(862,1548401),(863,633897844334117080437966094504),(881,267424065694036752976560070684),(882,17114800353),(884,508966138433650741),(894,544969643463712790),(901,7181082669),(902,3252489),(904,65289410679062857581273236),(908,1787978535659913234),(911,123159933780061),(913,1751949738640949266),(915,3252501),(917,8523287544602980450359),(921,3186971),(922,3219739),(924,15435915332),(927,3219749),(931,3252519),(933,3186987),(934,3219755),(939,1058450378654703779),(942,8892393620047616409769),(943,6862999526923884249145),(944,3187007),(946,104465887043737),(950,3219781),(951,3252549),(952,117108391477397),(953,106663500783767),(955,1040440927611838622),(956,3187019),(957,3219787),(958,113261980065945),(962,13825990839),(963,3219805),(964,6715425583129092997172),(966,15100993689),(970,130304208838818),(971,3187055),(973,1085496718383489200),(976,129205301231772),(977,9371765728147974070329),(978,130305752391836),(980,1324112719359836199),(981,1008908583192854624),(982,12080996517),(983,188421),(984,14497013919),(985,572010485164269593),(986,8707921675158453280930),(988,132506923384988),(990,69825095778335),(992,1085496715363246236),(994,1044962120968954014),(996,69826169856062),(1000,8634112153374935605300),(1002,846776247090700436),(1008,7010609525906256240800),(1010,8560194570494699405465),(1012,884741),(1016,1148541614534819993),(1017,9445746379021354344601),(1020,59380540481577),(1022,9445818434416838828192),(1028,9445881484811152253088),(1029,131957167587530),(1031,14497210569),(1032,6577299529),(1034,9150666051478663528614),(1036,127558852403369),(1038,8892344056810604724377),(1040,68010194893607202270142613),(1044,129205368479919),(1048,1144030866068389951),(1050,1153045214430666905),(1052,4381525416582647063610353536655496),(1054,127007083274403),(1056,102265051635863),(1060,981897980142665818),(1062,69825498677279),(1064,1297106513885888536),(1066,837761893560393765),(1072,102266796671027),(1129,1013412181545541783),(1130,1486237360290619461),(1162,132506654728361),(1163,118760544854169),(1164,129758144274627),(1167,127005875314841),(1168,72846303856305310170136739),(1171,69826370822199),(1174,8486511134105437519910),(1180,1080992565509857332),(1181,9445818456959310536905),(1182,1085497268139466910),(1183,1044962119425212567),(1185,111063963557957),(1186,123156108107928),(1188,69825498406943),(1190,7382851658),(1192,129206173786275),(1195,69825498374175),(1196,7248601124),(1198,1153045213625262240),(1201,3252551),(1203,98959805005829),(1205,6912770084),(1206,843781),(1207,495452590436900937),(1217,104465887043734),(1218,69825498669118),(1219,140200283381914),(1225,96114288555730745097109534),(1226,7584145444),(1227,8523472958),(1228,127007083389081),(1229,1153024870512320663),(1230,69825498570784),(1235,2039860),(1236,127558852468905),(1238,1548396),(1240,6912786470),(1241,7382818886),(1242,126455917600820),(1243,1884165),(1245,2693476858882863341588),(1246,252231819259576340),(1247,925788),(1248,1035941177416278213),(1250,508960090515644448),(1252,121510263562434),(1253,15571148995),(1254,15571149007),(1255,104465886945446),(1256,127558852403363),(1260,15503892681),(1262,6577430605),(1263,876636),(1271,2089185),(1272,104465886994601),(1274,7584178244),(1275,876604),(1279,9445579743086698168480),(1280,69826169856038),(1283,508967238280945737),(1284,9371954898027645567028),(1286,7181082665),(1288,127006882062499),(1290,12818833502),(1291,69826572542046),(1294,1548380),(1295,4685981961960171184183),(1296,60480052191267),(1297,123707340300424),(1298,2693476858883266084889),(1299,1121524415421186256),(1300,508960090515800137),(1301,9371999958213174616116),(1303,59380540547113),(1305,8523669551),(1306,6174498869),(1311,1941725),(1313,106663500832919),(1314,1810492),(1317,1040445326933655747),(1318,69825297080375),(1319,69826169856094),(1320,1053941280126369860),(1323,127558852354211),(1324,1459225657996804132),(1326,972847342460272695),(1327,1769543),(1330,2089147),(1331,15503843494),(1335,7584202832),(1336,2089201),(1337,13423149193),(1338,9445746380121671336093),(1339,119860459299015),(1342,6510329885),(1343,15705358435),(1345,12282224793),(1346,123709890928812),(1348,1040445327000658083),(1351,127006345191593),(1356,499930348655099951),(1357,7382818854),(1359,69826371133531),(1360,1085495068646252720),(1361,16107864173),(1363,14497210563),(1364,1058448727709048926),(1365,9371981917425580884038),(1366,30789882757149),(1368,7584096347),(1371,15503794329),(1372,16108044397),(1375,15705210940),(1378,15503794345),(1380,7248552027),(1381,15571148871),(1382,855787295844130979),(1383,508967788036612144),(1384,7248633924),(1386,1058458075370315951),(1388,495452590436933699),(1390,69826572410959),(1393,6509994013),(1394,139653681233988),(1395,752135226389880882),(1397,139653681234029),(1399,69826572066863),(1404,4464440855001540362265),(1407,819747501359702073),(1411,15436775523),(1414,3468397758508429402131),(1415,98966449619093),(1418,130306356609221),(1420,1008921229187940551),(1421,571989592027619350),(1424,727939572774482331711354249224),(1427,131957301944492),(1430,14295687321),(1431,1153054011597389997),(1432,103915929772194),(1433,1153054010859290825),(1435,12752183449),(1436,1040435979876753583),(1438,59378191736873),(1439,876580),(1440,15503745190),(1441,360328106927792153),(1442,752131927318011940),(1445,3579091728801565548576),(1446,69825498677327),(1447,16711999689),(1448,71335294173754012357468323),(1450,136355146301539),(1452,15503990985),(1454,16711606425),(1457,15503794326),(1458,16175128777),(1460,9372026982009962094644),(1461,8855473082259450224692),(1462,128654940856372),(1463,131952670515240),(1464,1035932929870848162),(1465,270246767524782099),(1467,219908366032931),(1469,306275564543836180),(1471,283757564930498568),(1472,572010484292198432),(1473,9150639029325103300719),(1474,9445818463007429755053),(1476,9372026955621683495024),(1477,17047691390),(1478,7583785013),(1479,15033368672),(1483,6912581673),(1484,434221),(1485,483373),(1486,6510043165),(1491,954863185084268603),(1492,855785096552505507),(1495,127006882062511),(1497,53332622811168),(1498,132506252288153),(1502,810733705035440277),(1503,62129789313065),(1504,66524413337641),(1506,13624737989),(1507,13691756731),(1508,13490380953),(1509,7584096333),(1510,8892380105951005048992),(1515,91882494613610099357548552),(1516,69826572542014),(1518,69826572148783),(1519,8892398125847408255189),(1520,64078676578567315838517284),(1521,113261980008599),(1522,62129588052009),(1524,8892344074404938490016),(1528,69825901322319),(1531,17114603710),(1532,103366643630143),(1533,15101239494),(1536,15906717853),(1537,56826302738952798155849876),(1538,17114800315),(1539,14462751801482010001480),(1541,49515893021059882311932294552961187875),(1542,59380205002793),(1543,9445746380121402900633),(1546,129758144192687),(1547,794701),(1548,571987942693027887),(1550,5167816745),(1551,71637525696216612669448346),(1553,7248240693),(1554,17114603707),(1555,855780147877716134),(1556,1040435979272667305),(1557,1040432130445000854),(1558,69826572460111),(1561,104466155479210),(1565,860287595661549730),(1566,1040440927007817886),(1569,56826413176181623748255826),(1570,405634195730033641538971163176512285605923),(1572,571987942693027871),(1575,4095600572761775923226),(1577,127006949236919),(1585,1013430876934635679),(1587,17114734775),(1589,104465886789671),(1591,17114292407),(1593,12550856857),(1594,8523096095),(1595,69826572116015),(1599,4899495972),(1601,837759151493054619),(1605,70124486750212318741995656),(1606,103366643867802),(1607,7181443163),(1609,127005875314838),(1610,878300893853974677),(1611,7248601156),(1612,12282282143),(1615,127007083389097),(1619,1040440378393026711),(1623,633893006970622645338836811932),(1629,132506252345497),(1631,102815747006615),(1637,104465887043750),(1638,132506252443849),(1639,572010485298888735),(1642,1144046262184001594),(1645,1085497267669565616),(1648,8523323606392395554974),(1651,1144050660901961848),(1652,16108044348),(1655,8301994200506920353950),(1657,9371765743541136859193),(1660,10201006085),(1669,1144042963649331262),(1671,1116994974249844828),(1677,128655074820150),(1679,1085497267669565615),(1682,1062978718501462174),(1684,8892344074404938457247),(1686,1080963974650716214),(1687,986394981894971547),(1688,129758144094381),(1689,1080966177230815324),(1698,70426939602078055414423712),(1715,1080992568865448030),(1721,1062952328142102692),(1722,116560313516069),(1724,954863184681312297),(1726,8892186430823579590816),(1727,9445818436616130519200),(1729,918838790138970266),(1732,954863187835805735),(1740,130304880107693),(1742,112162736890010),(1743,6863008542919232012345),(1744,810731503931039785),(1747,9371630605861944369161),(1748,954863188641259577),(1749,7379517383580169338937),(1752,927842690590482582),(1756,14295834822),(1757,8154307658476785270941),(1759,103366643867818),(1762,824257698123431988),(1767,905332938790838430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456873 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5c1098ae714cd 0x54413888488233 0x5463ab836d06d6 0x85c5338785151d) (w 0x5b402c85a4842f 0x272c1218d4480b3 0x1b42121c43d0be6 0x30b41f1407b80f6)) (q (w 0xabe04488eb11ea 0x5b4055856b0b3d 0x23ac57187d3055e 0xacc247889b0bbe) (w 0x1320b6c08911ea 0x1c343a38b2107aa 0xd405f867d110a 0x22bc5d985a5138a))) (q (q (w 0xacc0b6895718ea 0x2446087d30da2 0x177c4758ae311ea 0x23cc24880e911da) (w 0x123c44d83550112 0x22141ea886c809b 0x31dc457803518e6 0x23043e980ab028e)) (q (w 0x177c6168ae30012 0x123c44d835511e6 0x13447588f50b1a 0x2f2c07488ed0112) (w 0x23aa026c08911d6 0x22ba0b6c089182e 0x51c02d8c8d02e2 0x189431380ab04e6)))) (q (q (q (w 0x2d34317828d06ea 0x1f4c42686c30d8e 0x29944758ae311ea 0x22424880091182) (w 0xabe0b6848f1136 0x2d9426281a91109 0x134478862511ea 0x23b400488c114ca)) (q (w 0x123c44d849101d2 0x3ac10480a887c7 0xc140d281e103b6 0xe5c1d38849034e) (w 0x7bc25e899d16e6 0x1d9c1f1814702ea 0x2fc08e80ab0e8e 0x5b457186130fa6))) (q (q (w 0x16c60a86c111d6 0x1c7c00386270572 0x1343178625055e 0x244608a6511ea) (w 0x226c044849101d2 0x123c44d8b99091e 0x3ac11a85f2860b 0x5440d381a5080e)) (q (w 0x12f44ce83971092 0xb8460c814703de 0x16c15c8c8d115e 0x184c60a86250c4e) (w 0xabc38f8007009a 0x1b141c080ab06ea 0x299457188f5060a 0x123c44d80091182))))) (q (q (q (q (w 0x23ac24880e911da 0x1e3e9816d0112 0x6962c684630da1 0xe6401a842b1109) (w 0x2d944688171115e 0xabc04382b30b2e 0x1b141c080bf12c6 0x23ac57188f5060a)) (q (w 0x13447887d302da 0x124400488c114ca 0x23b4247889b0112 0x90c1ab408781d2) (w 0xc340a881a706a6 0x12f44ce8109072e 0x51c0ba81ef0356 0x1e7400381a5010e))) (q (q (w 0xdd41c0811d0156 0x23c40b683050d8a 0x299447a8ae3009a 0x230447587d30c26) (w 0x22407488ed0012 0x1e247889b06aa 0x13603d858b028d 0x21e457803506c5)) (q (w 0x24460804d12ae 0x23bc0db870b0156 0x226c0038ae30fa6 0x23ac07488ed091e) (w 0x5c404340898112 0x23b400488c10112 0x123c44d849101d2 0x23d2003c00711de)))) (q (q (q (w 0x24460800714ca 0x562003c48f1136 0x10cc230408785ce 0x2ec00581608113) (w 0x301a074c99705d2 0x2e2c48941518156 0x1bc4068841282c3 0x8fc04883c10d42)) (q (w 0x233c1998a2481a3 0x7dc5ae8b4f10d6 0x35d4068834701f2 0x8fc35689a71106) (w 0x66c0e040d18d56 0x66e5548d6682db 0x70625c84ab0c51 0xdba0a2c1450bd5))) (q (q (w 0x299a11ac3c51876 0x8fc06882131876 0x2a8c56442438d56 0x1aec2fa86be855f) (w 0x9c41e285ed0d6a 0xbf41ba8243022e 0x8fc44183291aea 0x2384356889905c2)) (q (w 0x2aa4068844f0d56 0x2446028b8b02ba 0x29dc31641178d56 0xacc1304243878a) (w 0x2943a5814b039a 0x9143548c170a12 0x5741bc83830702 0x1a4472810f1716)))))) (q (q (q (q (q (w 0x16f444c8d7505c2 0x220c08b8d890d5a 0xd643e788df047e 0x1c30980d1089e) (w 0x1602034c6ab0122 0xcc467886b0092 0x113c35684031132 0x1bbc44180d10bba)) (q (w 0x1b945c586ab0c56 0x90c2f6403380d2 0x1bbc2fa849b0bd6 0x7841568be0822f) (w 0x233c0fb89a70652 0x19542fd85f30532 0x12b40ea8a770f42 0x113c313862d004a))) (q (q (w 0x24401988e1022e 0x1a4355888301a2 0x5c52182be82bb 0x289a00bc47d0902) (w 0x70c00b8625164e 0xf140a285ed006e 0x574139826b04e2 0x1a401988e1022e)) (q (w 0x8fc06886ab0122 0x283447140178d56 0x220c3568899002e 0x1a00bc6ab047e) (w 0x162c13e40238046 0xde11581c48067 0x5c10c8009134d 0x9c41de8040802f)))) (q (q (q (w 0x1a6098879e8083 0x189a048c0d70191 0x303445040d1886a 0x45e53f861f1116) (w 0x1542098c7730a41 0x159444e41418282 0x576082859a828b 0x70e129834f00a9)) (q (w 0x18420e2c0170c1d 0x5c48241cd802e 0x86600b887683ab 0x239a115c0171149) (w 0x5c2a24243802e 0x94e00b88d8848b 0x1bda13ec0170d61 0x5c48742ad802e))) (q (q (w 0xafe00b88b88573 0x1f9a173c0171215 0x5c4474305802e 0xd1e00b88148653) (w 0x11720eec01703b9 0x5c687434f802e 0xd5e00b8ce686ab 0x23a1b1c01716a9)) (q (w 0x5c15a408f802e 0xb8e00b82e2856b 0xd8200bc0171705 0xc7618e833d0686) (w 0xdca048c7730121 0x1a1b9c271142a 0x157400343798ac2 0xef62ac80068733))))) (q (q (q (q (w 0x177c1598c7502e9 0x28a44e2856d0ad6 0xf361e683288783 0x87a1f1ccf302c1) (w 0x36a412144039b3e 0x104e6d58252880f 0x6ca215c75f043d 0x9cc02d41b394e2)) (q (w 0x10d6295880e80b7 0x36c21a5c34b0aa5 0x17dc1cf4449867a 0xaf63c282bc873f) (w 0x9ba227c3b313e1 0x17fc067426f8056 0x7f61a081fc819f 0xfea1a0c3391375))) (q (q (w 0x305c12d43fb86fa 0x5c6196817084b7 0x3d2001c00304fd 0x120c00340f58962) (w 0x115e245800684ff 0x1a22ec47b000d 0x15c400344678912 0x11ee2b9800688d3)) (q (w 0x1a240c575000d 0x53c003415582aa 0x5260a48006829f 0x1a241c579000d) (w 0x121400344898aee 0x5360a68006890b 0x1a073c0e7000d 0x156c003448b9a5e)))) (q (q (q (w 0x12362a3848c800f 0x720adc54702b5 0x151c2c1401d8a8e 0x34604f80d0891f) (w 0xb32001c2e50005 0x11a41de407f80fe 0x10d621a8460859b 0x10aa248c21d0bd9)) (q (w 0x195a24bc2f10012 0x2fda253c327181e 0x2ac401144ab8096 0x195c30482b4895f) (w 0x227425788a28963 0xee2255ca710956 0x19a44b744b99232 0x6c405f44bf8b8a))) (q (q (w 0x130e3c28cae8983 0xdb2265c3330431 0x78c36944cd82aa 0x56c00e80d883c7) (w 0x56e23983bc803b 0x1062268c58702c5 0x8620e1c2dd0386 0x13ec65d432b8656)) (q (w 0x13d42db44d38722 0x13760aa800689b3 0x137e23d848100ed 0x123a274c43d0811) (w 0x1182038c07500e2 0x39c00344ef975e 0x2ce45f1831e89f3 0xbc419a83cc89ff))))))) (q (q (q (q (q (q (w 0x14360a78398866b 0xf8a28bcbb50cad 0x10cc120c2411a5a 0x272228ecab71166) (w 0x11ac0c08513003e 0x7e29f80510bde 0x147400f84f10481 0x6fc09b8ab71166)) (q (w 0x14fc19382b500a2 0x9063f88656803f 0x11ae6968ab71165 0x145c29f824107c6) (w 0x145c23542418cae 0x2f1c1ca446b857e 0x129c1f582d702fe 0x13dc23588bb0dda))) (q (q (w 0x145c1208137003e 0xafc19381bf0a7e 0xb4a00fc2b500a2 0x8c2b282bf137e) (w 0xafc32b801f1162 0x50c3758014803f 0xc9c00f82dd0c0a 0xafc32b82b500a2)) (q (w 0x7e279869a802b 0x22a20bfc60505ba 0x2dc41b582418012 0x73c16c84f3019e) (w 0x14416e860504b2 0x322c59887ad0286 0xb7412c81cf1126 0xc9c302814300a2)))) (q (q (q (w 0x73e15a82bf0cae 0xafc32b8ab70a85 0xb4a00ac1cf002a 0xd9c31441cf800a) (w 0x18bc5e3827f0732 0x1b1445485630aca 0x27dc17180090d8e 0x90216cc3751126)) (q (w 0xadc37a82c90426 0xafc44982d91162 0xafc0e782b505ba 0x14bc5e6424186ea) (w 0xb644588a45037e 0xdd412086bd116e 0x17aa120c2bf0cae 0x22cc61e82b78bf2))) (q (q (w 0xa3c151809f075e 0x3bc0ba88a90c5e 0x305c5cc86c315c6 0xe5c4cb884d0012) (w 0x224c19b87c307ce 0xad416e881d1162 0xafc32b83270482 0xa3c3ae88b28593)) (q (w 0x2e643618ae30c5e 0x16842d3858d09ae 0x158c16481a71702 0x207445888930f86) (w 0xc9c12082b505ba 0xafc00a84130cae 0xa3c26288b28593 0xb663e1858d077a))))) (q (q (q (q (w 0x1dc1b3c27f0779 0x293c171836b04d6 0x135c34d85f91166 0x21445c082d90b4a) (w 0x1f0c5cc80ab0e76 0x22a419b8ae3182e 0x22c444982c90012 0x90415a82dd103a)) (q (w 0x542098657064e 0xbdc59f4395857e 0x18bc1f286c505c6 0xb6450a446b9126) (w 0x1cec4288b81072a 0x305c3e18b990156 0xb24235833715c6 0xb7440e88b11126))) (q (q (w 0x195c1938241056a 0xb6615f80150826 0x2062c385650101 0x22c404081bb05b1) (w 0x90415a82dd103a 0x224c19b8657064e 0x53c18c4395857e 0x2041ca88ad05b2)) (q (w 0xcdc16480091152 0xb7440e88b11126 0x195c1938241056a 0x29c445d42c9857e) (w 0xdec45442c98592 0x1bb41f583b1000a 0xc9c55888b1037e 0xb4c12086571126)))) (q (q (q (w 0xb6601182bf0592 0xa1c577843100fd 0x16342c586cf0d06 0x18fc3328058850f) (w 0xb0c34286830c82 0x69c0b4818907ce 0x13941438a29138a 0xa6c0524059872e)) (q (w 0x305c5cc8ae30b1a 0x22c402c86d50c7a 0x1f0c15a8229064e 0x542098893066e) (w 0xb4c16c83e30482 0x1b1202cc2bf0592 0x1a1427080ab0706 0x1d4c0a3863d00fe))) (q (q (w 0x1b4c33289970266 0x2e643e182b50452 0xf8c44980150826 0xafc16482d305b2) (w 0x10fc109875682d3 0x22a428c851b0ee6 0x61c611852f08ca 0x224c5ec82e302d2)) (q (w 0x1641f182410cae 0xb4c31e82d90a86 0x7aa0b4c2bf0592 0x63c0c986a30182) (w 0xe0c0d585d7014a 0xacc17c82f705e6 0x1f0c34284e1000a 0x113415240058c7a)))))) (q (q (q (q (q (w 0x1436786808183 0xf9c161863d1732 0x1640df8169072e 0xb2416982d907c6) (w 0x224c32b83270482 0x1600a8413057e 0x18a200ac52f0471 0x1662d98501099e)) (q (w 0x137c0b4c4670779 0x6ae23386248313 0xe741f38bc7043d 0xb0c0334241872e) (w 0x13942ca82ad0d0a 0xb5c14f87f280cf 0xa6e2598500850f 0x227214fc0fd0035))) (q (q (w 0x1b12164c0670a5e 0x15b42b5826d050a 0x281c3428665137e 0x5ec2ed42d989ca) (w 0x204420787550b86 0x5ee142826d00fe 0x22740df82c90b65 0xb6419384d70ac6)) (q (w 0xb4c36182290f7e 0x1419684ab114e 0x5ec342862f056a 0x8a436186c502de) (w 0x229c33287bf0c5e 0xad4002832d0956 0x1f82164c41305a6 0x13c59386d3072e)))) (q (q (q (w 0x19545e387e085e7 0xe5c44a85b30966 0xb2417986d3124e 0x104c16c889d037e) (w 0x229c114862f0f7e 0xb4c002832d0956 0x101a164c327056a 0xb6444e82c90a72)) (q (w 0x229c169862f0452 0xcb43df82b50956 0xe62164c413000a 0x9940c280d708ae) (w 0x2adc06340d7829e 0x1419684ab0592 0xbce55b83568593 0x8c17bcab10571))) (q (q (w 0xbe44f78b8e85f3 0x199416342f98592 0xdee004821e8633 0x2410f82131051) (w 0xd5c11e82ef08c2 0x90a11ec22b0c9e 0xb2411e83958a52 0xcac115423d85f2)) (q (w 0x11b2164c0050cae 0xbe61b1822b0c5e 0x1814645829d04b1 0x27343e2425980a2) (w 0x1f240ea429d8bf2 0xe5c1f282e3053a 0xfc41f4842d036a 0xad4164823d05ba))))) (q (q (q (q (w 0x18bc4d6429d864e 0x146a14ec3e3053a 0xef2195c5190086 0xfd417c83e50906) (w 0x2e3c2c3832b0276 0x14a414e868707c6 0x8f416e82590486 0x4ee19382b50592)) (q (w 0x1cc0dd82410da9 0xf941b1846c853b 0x18bc1f1813b053a 0x8f4002822b05ba) (w 0x29c419382b50592 0x1da09dc2c9047a 0xa1c0b2804f024e 0x1bd40df881d0a72))) (q (q (w 0xb7420582430276 0xc9c15a82c9047a 0x13c0df868c824f 0x8f429782dd103a) (w 0x4ee1648327056a 0xb8a143c3950591 0x49e093862f15a2 0x120c1de8bc50a29)) (q (w 0x37c12086d50b0e 0x49c32583e50376 0xc9c16e8259000a 0x4ec1f18287171e) (w 0x101c15a82c9047a 0x49e164823d14e2 0x176c2e1828904dd 0x12c1a9413b8baa)))) (q (q (q (w 0x1c6414842418376 0xa2413780bf0016 0x9041f282e3167e 0x15b41ba813b081a) (w 0x20436186c5182e 0x104c31781090452 0x1efc19382dd04b2 0x12ac45382c9047a)) (q (w 0x49c15a8005065a 0x22744d6881c8017 0xb74093832d0016 0xad4193862f047a) (w 0x5d2005c2c9000a 0x12942b683a30c92 0x1b1436386d312ae 0x22743df82c90212))) (q (q (w 0x1419684ab114e 0x135c53782d2824f 0x29141cb85b30962 0xcb425588a70da6) (w 0x49c29c81bf000a 0xb62093c4070592 0x227409dc7bf0c7a 0x73c02584b0847b)) (q (w 0xb8a025c005065a 0x2adc26289f70c4a 0x73e15a82c90016 0x104c0e7823d05a5) (w 0x229c1648229156e 0xad4002832d0956 0x19241af41cf8096 0x100436286c712ae)))))))) (q (q (q (q (q (q (q (w 0x73c44f86730ce2 0x229c093804b113a 0x1419687bf0956 0x89413f80768097) (w 0x57c1bf88950c4a 0x49e3df8649014a 0x25642b6828902e9 0xc3c36941cf8d86)) (q (w 0x4cc09381ce847b 0x1004519808d12ae 0x1efc00581090102 0xb2416e881d113a) (w 0x229c0258375064e 0xad4002832d0956 0x28ac11e85e2824f 0x229c44f812705c6))) (q (q (w 0x49e002832d0956 0x49c1698b6b143d 0xcb425588a7113e 0xcc5264127800a) (w 0x12ac45387bf18ee 0x73e1698005065a 0x10f407e8d250ee5 0x14e422685190a36)) (q (w 0x73c44e86d316d2 0xe74093800b0592 0x1419684ab114e 0x17e4294832a839f) (w 0x73c16482b5024e 0x33e0bf80ce839f 0xb220bfc1cf080d 0x84a0e7c127156e)))) (q (q (q (w 0xb44060423d889a 0x101c29c823d07ce 0xad41648327037e 0x2254093804b06ea) (w 0x306002832d02fe 0x1a140d386c10b4d 0xb4c15684e507d6 0xdd419382c305ba)) (q (w 0x227415a84ab0096 0x104c002832d0182 0x158c1de423d839e 0x131426b80810b4e) (w 0xab40d385f90d36 0xc9c11e83e907ce 0xdd400582c90212 0x12ac45381270096))) (q (q (w 0xcb4060889d056a 0x1a62025c1cf000a 0x4ec169423d8bf2 0x8a41eb83d3047a) (w 0xad425588a70016 0x73c20980c1113a 0x14196804b024e 0x2040d589388277)) (q (w 0x42419382d300ce 0x12ac453800b0592 0x73c20980c1113a 0x5fc44a804b0426) (w 0xadc09d8005065a 0xad40258213087e 0xcb40bf8895024e 0x198c0b9404b800a))))) (q (q (q (q (w 0x42463b89570da2 0x5ca033cb8f0572 0x19c2c6858b18ee 0x2b8c5c782b90212) (w 0xd743684067971e 0xd72060cc7712ae 0x3045c741278cca 0x177c055413b8572)) (q (w 0x2b8c2d1856b0276 0x94c5c784e5060a 0x308c10f413b8572 0x2ac068864502e7) (w 0x158c2b6856b000e 0x84c1e1417f860a 0x5fc51a821f01a2 0x49c312846704fe))) (q (q (w 0x16342c382b90346 0x11845e383ee82ff 0x119c22b827f0426 0x73e60a809f0c4a) (w 0x190c3228ae30155 0x94c27283050cfe 0x19c09d817f0572 0xf8c5c780050592)) (q (w 0x5fe005804b0456 0x162c0bf8c77028d 0x2e3c033813b0b1a 0xae4002822b0592) (w 0x1b4a033c3e30096 0x2ac63b86d1021a 0x13842ef86c50706 0x19fc31e8253060a)))) (q (q (q (w 0xae4002822b0c7a 0xa92086c3e30096 0x3054152413b8a5e 0xbbc1bd817f8a5e) (w 0x68c32e81d50a5e 0xb241f18067021a 0x12c15c822b0016 0x4361bd822a80cf)) (q (w 0x19c532823d8096 0x14441c801a80cf 0xbcc164401b8a66 0x14602586cd00ce) (w 0x2e3a00dc1810035 0x1440b0802305ee 0xb4440442418096 0x9040df86ed01e2))) (q (q (w 0x19c16482b5064e 0x3c6025805102c2 0x6fc388801b0129 0x6d414f401b8a7e) (w 0x6c5588b8e812b 0x1440b0802301e2 0xad419382b900ce 0xdea00dc04b0592)) (q (w 0x8345b88b3106d6 0x50c0f687e505da 0x2c16480cf0c0a 0x6c16e804b0456) (w 0x17142364051856a 0x75404b82e30456 0x17e42a640678096 0x4ac03a8c8a819f)))))) (q (q (q (q (q (w 0x1a6c2f5832b1632 0x3c606782dd0bf2 0xf9c59882150831 0xb74109829308c2) (w 0x295c0ab412b8bf2 0x272c4e682130256 0x19c11e80f10bf2 0xb24005801b00a2)) (q (w 0x1a6a033c327056a 0x3c62f5879b1632 0x33e16e85f9019e 0x13b44ab82b30555) (w 0xc1c2c38c17011a 0x2464204412b860a 0x108c0a580b108ae 0x50e4d98a210842))) (q (q (w 0x2aa0abc4570c49 0xa0c4ab81471732 0x2e3c0468c1715c6 0xf8c1158305000a) (w 0x14403380cf03aa 0x12c15a800b0036 0x13ec5e3837a800b 0xc9c002845f19b6)) (q (w 0x12c115800b0592 0x29c415a801b05ba 0x1f0407340058036 0xfa2005c14f02ae) (w 0x39a00dc68b0d0e 0x181402a404b9496 0x11d2028c24f04a2 0x156310861f0cda)))) (q (q (q (w 0xb6c32685ad07e1 0x19e23d84df0722 0x1232067cb070bad 0x843e0895100e6) (w 0xe643d2836e83db 0x6fc29c8164841b 0x8f63b8851482cb 0x7760fb8a0103b9)) (q (w 0x90613f800b0731 0x21a0a8c1510b49 0x1a433a408785ca 0x93e0f08b4480d3) (w 0x94627084a50d09 0x12ea0e5c1cb040d 0x65c14b425984fe 0x9be60c81ee832f))) (q (q (w 0xa1e4fa88d5079d 0xa40158b7b0f7d 0x155c2904029805a 0xae04e80ff03ee) (w 0x16fc31b81df0bad 0x77e1018c0a805b 0x113429189d902f1 0x56e0ad83ce82f3)) (q (w 0xa46471883117b1 0x228a149c2390161 0x223212ac8b704aa 0x36841e64297889e) (w 0xa7e1fa83bc853b 0x5a4003815508c1 0xad622b83788557 0x2d8c01e83db1486))))) (q (q (q (q (w 0x281c1fb403d907a 0x27d43188c2d0b0e 0x222c50b8659079e 0x3a449342b7910e) (w 0xd6c5ec40e9873a 0xb4e29989168593 0xb4c04a84990111 0x1e14133408981fe)) (q (w 0x99e3c284fe812b 0xfb2169c14f1b05 0x2f9417342e38426 0x162c33686d085cb) (w 0x2244506890c85db 0xb8e1c582e285df 0x21f2179c45709d1 0x2a0d4c1710352))) (q (q (w 0xbde0a7800b87ca 0x230a17cc3ab043d 0x3232187c86f18e6 0x16442aa432b88e2) (w 0xcb61db8477016a 0x51c093822f14dd 0xb846248c77045f 0x13f42fb869686a7)) (q (w 0x1c9c05b80d286bb 0x2de05580bf0e76 0x1084024806b1a3d 0x1ec4277886508c2) (w 0x225c291844d1446 0x9f4317835d14e6 0x1ae45186f510f6 0xe7c55082d508c1)))) (q (q (q (w 0x14dc01c8d2900a6 0x127c05b40398bee 0x159c51188650092 0x225c0b785950f7e) (w 0x5bc24985d681a7 0x17441508b4286bf 0x11821b1c16f0512 0x14e43fe84d901f6)) (q (w 0xd1637a8345037e 0x2be420782850305 0xd1443283630bb6 0x225c53980d306be) (w 0x1b142b1816f0072 0x9f42ca806b0d86 0x1ae43d88a30f7e 0x3440a28a1d1919))) (q (q (w 0x34e31780ed039e 0xb40a7800b1141 0x15b41ba823306da 0x34c36186c51592) (w 0x22745048c170756 0x1efc43d806b06c2 0x228c00988a3114e 0x8dc22586e28017)) (q (w 0xa2416285db0d0a 0x2ac42b3823300d7 0x1b140b78add03a2 0x1142069c9bf0c7a) (w 0x9442ed822d1596 0x18f417d82a10942 0x1aa116c9bf02de 0x8b40308bbf0cc6))))))) (q (q (q (q (q (q (w 0x16545ac8897039a 0x18f4362816f0cf6 0x1efc43d80d3137e 0x16c25b804a80d7) (w 0x1dc26181cf0eae 0x53c05082791142 0xdac119815b02aa 0x28242b583ab191a)) (q (w 0x1ac1568361113a 0x5bc1ba85630cf6 0x34c4df863d0d8a 0x1efc453800b10f6) (w 0x74401a88948097 0x5ec44b405b8f7e 0x1efc1508685193e 0xdf4114816f0c7a))) (q (q (w 0x1ae01a889517ba 0xcc616825b0da9 0xd444a8bdd00d6 0x16c31e86c50f7e) (w 0x229c00589bf0096 0xce02480b68017 0x35420a817f0165 0x1c9c226803310ca)) (q (w 0x15a401c80bf112e 0x158c36081450aca 0x18bc43d88930f7e 0xcc20a404b9146) (w 0x2192035c1c900b7 0x5ac44a834102fe 0x1134035837f02ce 0x165437a835d112e)))) (q (q (q (w 0x1ae451862f0f7e 0x724059c58714f9 0x1b1c0358361113a 0x3b432486470096) (w 0x224c45387bf04fa 0x8ca025c87b0016 0x36c28a405b80b6 0x1a542058b4110ca)) (q (w 0x225445081f715f2 0x22c14281f50bb6 0x9e41448b9b005a 0xe444b852300b6) (w 0x158c0a285670ad2 0x12c36186c51592 0x224c45387bf04fa 0x12e451887b0016))) (q (q (w 0x16e1ce8c4904dd 0x18d40e7889510c2 0x224c2ee862f01da 0x11840de8d7e80d7) (w 0x89426683e50312 0xe5c1ce8895039e 0x16fc6248c1903de 0x1bd41af86a516da)) (q (w 0x228c3df85dd0b2a 0x22e36283750d86 0xf940a78c1f0a19 0x22840f78397039e) (w 0x8cc144802d054e 0x227444a856b12ae 0xdd40b7808b06c2 0x1ac36186c50ac6))))) (q (q (q (q (w 0x224c45387bf0bba 0x12c451887b0016 0xe7403e8b1a805b 0x15bc030825f070a) (w 0x1cd43a6805f0f0e 0x16fc2e18c49045e 0x5bc31e835f0d4a 0xa240f38a588097)) (q (w 0xd8409f82330ede 0x16542b58c2d12ae 0x229c0698c770096 0x18f4362816f0f7e) (w 0x224c01689bf10f6 0x59c0e4402d8016 0x161c3638a4d0b46 0x135c2a6889d028a))) (q (q (w 0x1efc31786470d36 0x17e40058893114e 0x82202fc02d05ba 0xe740568c1905d6) (w 0x2ac119874505d2 0x13d40de82e280c3 0x22843cd869f00ee 0xa245cd8b3f112a)) (q (w 0x1bd4362806104f2 0x1b0c0a285670ad2 0xb7402f87bf0bba 0x8a40058893114e) (w 0x17e451802d0bf2 0x68403b839714e9 0x312460c879b03de 0xd7c3528b6d0b7e)))) (q (q (q (w 0x1efc2ee85950dea 0x1b141ba86c31146 0xe5c3118d8280fb 0x1dc0f7814f0a1a) (w 0x1a943cd8c19039e 0x2cfc2eb88951142 0x18413c82891736 0x1f444e856b12ae)) (q (w 0x1b0c362856302de 0x224c3df85dd00d6 0x17e411482dd1146 0x2c453805f1146) (w 0x1b3c586405f805a 0x11dc3d48313062e 0x4fc3bd818d0e8e 0x1a942e08c49045e))) (q (q (w 0x2cfc2eb86810d46 0x31dc31e8289050a 0x159c03089bf0ace 0x18f4362816f15ba) (w 0x1db452c406b937e 0x255c030822f0512 0x31dc02582d90ad6 0x26fc31e86c502de)) (q (w 0xb4114805f00d6 0x1efc453800b1126 0x2e14542400b8bba 0x1bd42fb803909fa) (w 0x11f41ec84fe805b 0x18946468d9d049a 0x21fc1d580d1182a 0x2be41ef405f8dea)))))) (q (q (q (q (q (w 0x82c00680030b86 0x78415382cb0462 0x17e02f888c801b 0x161c4c281a51325) (w 0x1dbc006805f110e 0x1d243ac87670f3a 0x191c004811d017e 0xc1c07686350c92)) (q (w 0x18bc00585dd0052 0x163c0e3405f861a 0x7e436081470362 0x3411883230b9a) (w 0x1d24055863503c2 0x1d6416580bf0ede 0x19241838647023a 0x2d040dc80a680d7))) (q (q (w 0x221c2b28b4c80fb 0xe5c25e846100fa 0x3440f781470442 0x21fc2e68c15013e) (w 0x6a4055806b10fa 0x19243238009060e 0x17c01480ed0c6a 0x17e317800b0bba)) (q (w 0x2d42c78c4f0da1 0x7ac2e689bd028e 0x303400682a70d46 0x1d2405280ab03c2) (w 0x2fc3b7811d0eb2 0x15a43f485671732 0x106c28a407d8d86 0x16c421e80c309f6)))) (q (q (q (w 0x11340f685190a36 0x222c37a80390a46 0x1f4443887f111a 0x159400487e904f6) (w 0x17c2ee86c30ac6 0x64202fc00b04fa 0xedc17e81b10d82 0x31fc02480870006)) (q (w 0x1cdc05f8bc103c2 0x30745cc8307023e 0xc5b288da8007 0x4743ac81e117ae) (w 0x30745cc87eb060e 0x2444317862508e6 0xe4488a0d121a 0x22e43c80cb09b5))) (q (q (w 0x102c47f8049076e 0x29645eb86a50ac6 0x303436185db1592 0x2fc3ac876f0006) (w 0xc1c5cc8c1d023a 0x17c3f5889103c2 0x9f2001c00b04fa 0xfbc230405f93b2)) (q (w 0x2b62fc83ba814f 0x28c3ca82150385 0x1b541cb854d14ae 0x1182051c2dd0bf2) (w 0x146c0a3899b0546 0x148c051858f0b22 0xdd400c80ab089a 0x2b436186c50ace))))) (q (q (q (q (w 0x28e13e82dd0dea 0x163c21e8aa91485 0x11840a385190a36 0x18bc3238c150156) (w 0xdb4152823c815b 0xdd45ac84171052 0x2b436186c50ac6 0x7bc1cb844d0a46)) (q (w 0xd445b81710b9a 0x9ec05188c91212 0x242ee827d0052 0x28e2ca8b99060e) (w 0x2b631780f101d9 0x138c25e89cb014d 0x23e40a381191032 0x2ac17081710b9a))) (q (q (w 0x159c1ba88b104f6 0x1b0c3628ac90f56 0x9f401489d9015a 0x17e40518b99060e) (w 0x51a053c2dd0026 0xacc05585cd169a 0x15942c38c17116e 0x1f8c46488fb006a)) (q (w 0x2400180a3014e 0x28e0058b99060e 0x295c61e8a430a35 0x17e411c85eb1032) (w 0x2d62ca827a814f 0x2c0d9890d0fd6 0x2dc56488fe816f 0x28c48881b301da)))) (q (q (q (w 0x305415540038006 0x307448483650147 0x22340f0827b1732 0x165400587e31712) (w 0x2de13e800308d2 0x6f420d8bbd0a29 0x20d42da843d09f6 0x32e28c851b0b62)) (q (w 0x2dc37a80390a46 0x2de13e800308d2 0x35660b8c1d110d 0xaaa06dc04902e9) (w 0x73c01740f18ca6 0x296208cc62f01da 0x19bc4a6412f825e 0xbb402a847504ba))) (q (q (w 0x294444585d1081a 0xeb413882d2827f 0x73c155864b07ca 0x76c42a813f029f) (w 0xaac445413f83c2 0x5d415182a7005e 0x7ac0d28301019a 0x4fc2eb8b3f0d4a)) (q (w 0x1e743b7877f025e 0x18c05281830ea2 0xa406a811d017e 0x1b141c183810bba) (w 0x276408c86c30ac6 0xd84001800b04fa 0x36c52c4119816e 0x6945eb81cf0c5e))))))))) (q (q (q (q (q (q (q (q (w 0x2fc3cb87590ede 0xa9c48480a5023a 0x28345cc80d515c6 0x2e2444688fb03c2) (w 0x177405b81190fc6 0x3b205bc0030016 0x3b206dc62f0146 0x29a08cc62f039e)) (q (w 0x4fe13e80a78a46 0x39c0aac4570c59 0x19543ab820d052a 0x7bc0518397004a) (w 0xdd42ee827b1212 0x1b0c36282fb092a 0x1f8c00488c901b6 0x30642e68b990b2a))) (q (q (w 0x232401a88b705c2 0x4fc13e84690012 0x120c0dd80d681b7 0x73c32583e5178e) (w 0x1eac0a788f881af 0x1f5c361856304f6 0x154337825c827f 0x103446a861d03b6)) (q (w 0x346c2df8b3f05da 0x53c3a58779116a 0x1f0c1e888ab014a 0x2b8c60b8b990012) (w 0x1c8a0a7c6c30ac6 0x2c40f586a908fe 0x259c05289cb14ae 0x305c571814f05c2)))) (q (q (q (w 0x276400985f91732 0x2764056813f04fa 0x36c13e85f905ba 0x240e788c8827f) (w 0x30a20a7c62f01da 0x24241cb82ab04e2 0x255c0b8804d03de 0x2ac2b18035116e)) (q (w 0x305c57186c31192 0x1f8c2ee80091732 0x36c09f88fb029e 0x2de05b80030016) (w 0x18bc44883710d89 0x233448680a30366 0x11a4004827b1732 0xc005827d0b2a))) (q (q (w 0x36e05b87eb1222 0x1d645eb80d71b4d 0xbbc0f08c1d023a 0x2e643f589111122) (w 0x7dc05e80a8827f 0x75c0ed81c30296 0x103417086a9014a 0x22ec2df81b7167e)) (q (w 0x6cc009890d15ca 0x2b8c466813f0bf2 0x17c46d80091732 0x24443f580db11fe) (w 0x2c13e8003016e 0x1a140f083188007 0x1dbc2738a5914de 0x2ac05f87590f06))))) (q (q (q (q (w 0x26fc3f48567023a 0x177c1838add0c7a 0x1be3d8806e80bf 0x146c5218273197d) (w 0x2de11c881908c2 0x189c0bc826b0795 0x118206dc44d02fe 0x84c41483c918c6)) (q (w 0x113420b80db0536 0xcb409940db84fa 0x31fc35186a503d6 0x1fa40f08c0d054e) (w 0x173443e413f8ef2 0x148c28c812700de 0x1d5409f807f0d02 0x159c13d80ab014a))) (q (q (w 0x18f44df805f0fd2 0x177c1838add0b2a 0x190c2b386c280df 0x9f40e6806e829f) (w 0xc33d8b590016 0x231c01a88b480df 0x85c06d88a882f3 0x173413e81790a46)) (q (w 0x1d5403f8681024e 0x18f43f4827b0156 0x177c18380090b2a 0x19ec5ac814f0016) (w 0x1be03782290006 0x221a0bdcab100bd 0x5ec13d80a5027e 0x177c31e87e91562)))) (q (q (q (w 0x5ee56e814f060e 0x2ac01a83531161 0x15a43eb85df0f56 0x18f44df814f0aca) (w 0xc005806f02f6 0xbec2508a5080df 0x2ae467480ef0fd2 0x36620bdc5df0cf6)) (q (w 0x202c32a84670426 0x125460e887f0146 0x26fc3f486c505f6 0x177c33d865b0c7a) (w 0x1654234817b0b2a 0x9f403780030016 0x13942c68cce8147 0x7841538a5908b6))) (q (q (w 0x2b8c2ef82b7050e 0x18c3b7877f185a 0x1fa4571856b017e 0x19ec55c810101de) (w 0x2c00185df00de 0x3c442a41018146 0x5ee06a844314b2 0xf54093858d0781)) (q (w 0x5ec09782d9140e 0xe0c05f80ab0ede 0x1fa4362856305f6 0x1bc31e89bf01aa) (w 0xc2ef867b0cb6 0x28e08080a30016 0x198c03f8c490861 0x29bc34281790cca)))))) (q (q (q (q (q (w 0xbec13d86a5093a 0x1fa42ef8ce906be 0x2ae411489bf0012 0x1bc001800b0cf6) (w 0xf4206ac5950146 0x1184670821b0766 0x7ac0c385cd0162 0x1d4c22b84670266)) (q (w 0xb0c03f81d71016 0x1a142ed86650cc6 0xa8424a84a114de 0x1b141af838305f6) (w 0x18f44df87e90bbe 0x8a4001867b0016 0x1bc06a85950146 0x1fc2e6843081ab))) (q (q (w 0x1a1445886650cc6 0x1eac150803514de 0x4062ef863d0452 0x22ac34285970181) (w 0x22f43ac803500fe 0x305c16c811d0156 0x1b141c189d90202 0x26fc00487e90bbe)) (q (w 0x28c06a82290c7a 0x9f4005800300de 0xedc29d808a80df 0x303420586a503d6) (w 0x22e3f581e1167a 0x2a641368acf0cf1 0x1a02051c11d0f3a 0x28e17080a306a2)))) (q (q (q (w 0x22c44880351176 0x158c31e85dd014a 0x23c2ca827b137e 0x23342ef87eb0cf6) (w 0x64c1d4408b8012 0x1d4c18980a90ec2 0xdc01a82c71176 0x176c44886a50552)) (q (w 0x30744ee8a6f0d0a 0xe0c045849d0942 0x242ef86c5119a 0xc037863d137e) (w 0xe2ee827d0016 0x245388a651191 0x272a005c0030956 0x7ac22180b1039a))) (q (q (w 0x221c0f08c0d14b2 0xd405188b0806f 0xec43ab80370452 0x1dbc4f787ab11f2) (w 0x9ec05f80a506ea 0x177c55883070d8a 0x19ec014863d029e 0x8c36685dd0016)) (q (w 0x1a7a001c0030956 0xe40168a850532 0x2cca005c5f709fa 0x2ccc5ef84fd027a) (w 0x1b4c1ad828a8053 0x325c3fc86c5129a 0x1b4408b81ff03f6 0x228443d87d11536))))) (q (q (q (q (w 0x3b400188a7113e 0x1eec13d888a805b 0xb40768a7f181a 0xa2016c0030b2a) (w 0x24c03b40358dea 0x2194019815f07ca 0x29cc44b849b1446 0xc37a8035038a)) (q (w 0x9f443d87bf0b2a 0x1bd4234893a806f 0xdc52f87888073 0x9f42918003113e) (w 0x227c43d8401172e 0xb400180c7114e 0x1ae035807c806f 0x1ac037c46901e1))) (q (q (w 0x222446281e1054e 0x1ae33d89b70012 0xa3c2da830708d1 0x148c5cc81870372) (w 0x76c17a839a80fb 0x2564362815f0306 0x24f431783e50d86 0x100403e8035038a)) (q (w 0x1bd403585bd035e 0x9f45cc89b70b2a 0x4fc02f40358006 0x15240c180a515ba) (w 0x18f44df81e1183a 0x17e5cc89031112 0xdcc6b98a850479 0x66c63981f119de)))) (q (q (q (w 0x61c2e685910a86 0x2e644db830708de 0x3034317800919aa 0x7844b5840b0b7a) (w 0x9f42918445111a 0x17c0048cd500de 0x184c01b89b7006a 0x9f40018595005a)) (q (w 0x13740e2893c806b 0x2aaa01cc4690072 0x236c49e84470f62 0x148c0148bd7038a) (w 0xe418380ab0eaa 0x23345cc89b70dea 0x18bc4b58c1d0012 0x7844ca8911145e))) (q (q (w 0x9f401a89071122 0xb601b802d0006 0xd6234829f17f5 0x1f6c44f80b51201) (w 0x9ec48640378006 0x2fe41254039914e 0x11bc2c88a4f0daa 0x1074587803906ea)) (q (w 0xbec1ba816f0a2a 0x2774362840b0512 0x158c4db8c9712b2 0x9f429180370d86) (w 0x29fc37a802d0b2a 0x2f1a01bc0ed0006 0xe637a841d02ca 0x17e37a8c150499))))))) (q (q (q (q (q (q (w 0x6f4346406b85ba 0x1f629183e50afa 0x1f4004806b1189 0x227c01b802d04fa) (w 0x62c3de406b8006 0x16f40d78401051e 0xdfc02b408b9736 0x224a049c08b00af)) (q (w 0x1b5412683a50082 0x28e16e86f50b22 0x1b1c0b581670621 0xa3a054c5230ad2) (w 0x219403e80a90146 0x16f40d788950072 0x13ec56a40398126 0xbc03e8cdb049a))) (q (q (w 0xa3c2c886d5072e 0x1bd40498039060e 0x16f408981af05ba 0x9f400c89b7006a) (w 0x1ac01b802d0006 0x233403e805e8033 0xb413e82dd0012 0x6600c88a7006e)) (q (w 0x66c2a1831519dd 0xd60c385910b9a 0x1d6403f8681024e 0x8a40a7811d0156) (w 0x2466a8b99136e 0x18f4362816f120e 0x2c201bc903137e 0x119c0f5821309c6)))) (q (q (q (w 0x1fc405875308ae 0xd7c15084950d0a 0x1b140b780370306 0x241c480863d137e) (w 0x33545cc82291206 0x16544db827b0012 0xc1c01a846e806f 0x2466a8b99136e)) (q (w 0x3354222890900de 0x16544db827b0012 0x130417d4035806e 0x1b144ee81db02de) (w 0x18f44df86e9132a 0x244201cc5bd1732 0x26dc01b8039006a 0x9f40168019018e))) (q (q (w 0x664f785950006 0xb612a863d0dd1 0xee420585031231 0xde15a80b0806b) (w 0x1aa40f580cd02e9 0xa9c4de81a505c2 0x2940f08a0d001a 0x2ac3cc87550e8a)) (q (w 0x2e6457180bf0ede 0x6940e3405f982e 0x1ae2c38c8f0aca 0xfcc1a183ab01c5) (w 0x1f6c17080871166 0x1fe554803680df 0x9fc0b88d9d1165 0x1fc2c583790afe))))) (q (q (q (q (w 0x16fc0f582f7034a 0x1ac03786a914fe 0x2fc3cc805f1112 0x2e6446280ab014a) (w 0x19ec0048c1715c6 0x6444f88f70fb6 0x1b045a6405f8006 0xc8c15381a5004e)) (q (w 0x28340068bd7181a 0x502006c6a303c2 0xacc33a84c708c6 0x2a7c64785090aca) (w 0x1b0417f40278b0e 0x2d344ce85d50216 0x2f4079850b04ee 0x7bc2bf83a7062e))) (q (q (w 0x1cb435386a3009a 0x1dbc00682090ec6 0x2ddc3a28755017e 0x1e640528733004e) (w 0x2b8c08f80090156 0x1365cc87db182e 0x2cfc02a8455044d 0x1340d286350e72)) (q (w 0x1de43a586a304ba 0x294399802716ee 0x47c00480ab0f32 0x2e643ed8c1715c6) (w 0xdd40d38d7c809b 0x142c05c8b73022a 0x21c42e383f301d6 0xd0c1d58c7301c6)))) (q (q (q (w 0x9c02681711166 0x231433d800d1112 0x1d543a2811f0012 0x29439980ab0f32) (w 0x2e6457180bf0ede 0x227c47b87db182e 0x241c02f80030032 0xbdc287400d8006)) (q (w 0x224c2b181450556 0x11bc11989570d8e 0x22545158401113a 0x11bc2c689490da2) (w 0x227445385bd0226 0x84c2338378804f 0x15617b836d009b 0x3bc36383751886))) (q (q (w 0x9c5ce856d112a 0x229c0068003136e 0x142a02fc019113a 0x80418b83fd017a) (w 0x224c353887b0f12 0xfe401b850a80d7 0x2ddc11481e50bb2 0x51c092806b0e7e)) (q (w 0x323413288931892 0x1b1c1ba80b305ee 0x2e742b6889501de 0x28cc02f86a7004e) (w 0x26dc453889d035e 0x16f400c81130006 0x93c4434027801a 0x138c08185c7064a)))))) (q (q (q (q (q (w 0x21c3ac83f30596 0x100433d80bf023a 0x2446183ab1466 0xaaa01bc2e11162) (w 0x1b1c17b85630a1e 0x22c401b8383060e 0x230c2de811305c2 0xfe40a540378012)) (q (w 0x7840ec896b0a76 0x38c01a846080bf 0x221c01ac3430082 0x98418783ab00be) (w 0x61c2e687511162 0x1aa4237811d014a 0x230c47c8037155a 0x242de811304f6))) (q (q (w 0x21a201bca330802 0x215459b8c7f041e 0x1ae05f808710c2 0x8ea037c56507fd) (w 0x90203fc0ed181a 0xbdc1e184890c96 0x19ec035807f0147 0x9f436a8397136e)) (q (w 0x26c4211815080d7 0x1bc03582290396 0x1d1c33d86a9010e 0x163463a8957017e) (w 0x28cc01b8ae308de 0x44c0048401035e 0x6400189b70b7a 0xedc02f845880d7)))) (q (q (q (w 0xe5c051405f8d4e 0x11dc2a8406f8daa 0x10a203fc5070aca 0x26c464b83fd1696) (w 0x2ddc037820701da 0x1ac02f802f00fe 0x1b545278261031e 0x1d1c4b187510efe)) (q (w 0x163463a89570e4e 0x474031811f014a 0xdc571846f017e 0x9f420081af1466) (w 0x44c00189b70032 0x31aa01bc0090b7a 0x19dc27182c10206 0x1ae309867b010a))) (q (q (w 0x7dc19284e30205 0x1ac0a384271362 0xbbc0f0806d07e6 0x1e741f981111122) (w 0x2fc08e80ab010e 0x22ec1d589b70b7a 0x41401a406b85c2 0x143201ac3ab0b8e)) (q (w 0x2c41f284570906 0x10a40d8814b0286 0x138c2f08a2107fa 0x16f433d80850cee) (w 0x28a037c61312c6 0xea418982030362 0x2b640ac406f80de 0x12f410180bd0cee))))) (q (q (q (q (w 0xe5c10983130dfa 0x224401a88bb00de 0x19ec309826100be 0x16f43548727119a) (w 0x76c25f819880bf 0x175c56483f90822 0x17c575890d15ca 0x2fc3b780a50012)) (q (w 0x4743ce87670ea2 0x2b8c60b80630efe 0x17e2de86a90226 0x18e2de81e100d9) (w 0x1b654c82050581 0x24340fb866b1535 0x22ec1d58035139e 0x17c031889100da))) (q (q (w 0x16f408989b700d6 0x305c5718009119a 0x34013803711fe 0x3600c800304fa) (w 0x159402482970555 0x1ecc1078b7f0ac6 0x1b544db8c730c1a 0x17342a1858d1ace)) (q (w 0x2b8c2228cd508de 0x5f420080091732 0x28cc2de81af136e 0x3400180c7011e) (w 0x173445940278032 0xa8c138857f048e 0x56c48082ab0136 0x3354362856306ea)))) (q (q (q (w 0x18f44df8ab1185a 0x305c0048b9915c6 0x5f406380271206 0x64001800d011e) (w 0x2b2413d88f8801b 0x29c4006402781da 0x6c40ed8c44806b 0x31bc01688b70d4e)) (q (w 0x34cc05f811d0ea2 0x242b28c171562 0x8c18385bd0226 0x23ea016c6130956) (w 0x8c013802d0072 0xd44db800d0956 0x77a013c0030032 0x4740d8875103b6))) (q (q (w 0xb617085bd017e 0x15944df8a711205 0x34011802711ee 0x1452006c0030032) (w 0x13d44e08441192a 0x16c441a893b037a 0x1bd42918bfb0b6a 0x1040e2401988d2)) (q (w 0x148c3d88cef127a 0x27c37a802900fa 0xbdc026402780fa 0x12e423040298146) (w 0x88c1928c990206 0xdac4a282711afa 0xeac6398c8d0eae 0x1b1c1ba812b057e)))))))) (q (q (q (q (w 0x2e3c2b281610bba 0x4340148ac90c5e 0x187201acb8f0456 0x277c2b183bd08e6) (w 0xb9c00b8ac90b7a 0x2e3c2ee8035012e 0x17e4056401782c2 0x34086403585ba)) (q (w 0x30f410983ee806f 0x8d42f98a671682 0x34450e8039991a 0x18bc01a809f182a) (w 0x2b245c7856516ca 0x7545c780370052 0xd6006827d002e 0xde00681730455))) (q (q (w 0x8441de836909f1 0xca42fc89d90386 0x158c59f81d703c2 0x8ac13e89df1592) (w 0x25c1738037001a 0x9f400b81d5006a 0x2f8a00bc00d171e 0xae201ac5c7089e)) (q (w 0x9c46134037971a 0xaaa020c215075a 0x1363618ac90ac6 0x10631e8b8f0082) (w 0x68c4ec8a0704a5 0xae431e81610082 0x2e3c1ab8037043e 0x87c329804c8083)))) (q (q (w 0xae431e8b8f006e 0x9f4020832905ca 0x3400b82b90456 0x5a01bca71002f) (w 0xdc15c8b8f095e 0x234c28d4017801a 0x11a401485b5000e 0x1aa201bc6f50a46)) (q (w 0xb84141802d805a 0x2410f8027057e 0x192430983050ad2 0x16f431e82b90c8e) (w 0x4183aa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3758301189),(1,127005673594936),(2,12215287865),(3,14765211738),(4,483381),(5,77380144826435018461618344),(6,12080586808),(7,15705366620),(8,314465787518850528159203737646),(9,132506654793897),(10,127008694100121),(11,15033860152),(12,8892366595151652880474),(13,8892398124745547546808),(14,54709723211336026663592027),(15,8892393620597305319600),(17,2089050),(18,16108069021),(19,72846451637447674914365623),(20,1085496717108273242),(21,100617461899367),(22,9683596969100765503257879748703199424518788710404),(23,1523770),(24,2089143),(25,172879394673430044480011898169587696607236),(26,113262248517801),(27,1085496717913792602),(28,69822402900785348736204954),(29,905323592807555193),(30,71032915203445109829075034),(31,77380107959948125895196832),(32,39050737887528141315075929578826063925),(33,1044962120498880663),(34,594282856382804848253833912473),(35,9371981919625543467102),(37,172882219688618807377048204618100260585476),(39,15906611389),(40,72844569826326987182211224),(41,11275534473),(42,1085496715430551642),(43,6107389981),(44,39881627104113766640356597568703381664),(45,314470623812604942669037625394),(46,1080990365681442856),(48,1416244339038402975336900978286399315922616324),(50,11476992165),(51,633898146565729628224159653978),(52,33854018603831621241389086),(56,121510263365723),(59,13691617436),(60,100616656674969),(61,38387342812897094599426052),(62,1085497818096607445),(64,69825498669080),(65,9408924947918552891545),(68,110513200898201),(69,4685936915515583987716),(70,69825901371471),(71,139654084690046),(72,873787398689079449),(73,572013783632273412),(74,1040444775969775769),(78,100617462005913),(79,129758144192675),(80,131953275003048),(82,1747438439814627332),(83,1085494518890537129),(86,72846340961486281656107117),(87,7822338329890272903333),(91,71032952232059940250280105),(93,4685738737890257813528),(97,106663500767381),(98,116558635663509),(99,1144046262183952436),(100,873787398487720084),(101,5192893615457531290311681417740468),(103,126458065158180),(104,129758144192667),(105,38387564146783490561875972),(107,8892389106550974914650),(108,873797844385079445),(109,594282251772294082146243928244),(112,110513066680473),(113,873802793664045225),(114,127558852665547),(115,873801142919979098),(116,4685738737890257780760),(118,1917037),(119,1917020),(122,1153054010590732464),(123,873798943896707223),(124,102816686727334),(125,68010047175525681025196168),(129,106664910143639),(131,819744752983539863),(135,17114734779),(136,106665380077737),(137,802861),(140,12550250586),(141,846779546028294298),(144,855784545655660693),(148,65289152424652422851592345),(152,108864671596697),(156,572015983460827177),(157,123708883976345),(162,1008905278819360820),(164,87421711769690),(166,873787398689087578),(169,9445800431013915459760),(170,129205703884890),(171,129758144258138),(173,990861744594051162),(174,1040432681274597535),(176,17046683768),(177,4685909895569301995524),(178,1085491219550281881),(180,129207381909594),(182,1008894837687255191),(197,314460346836157933512206548996),(202,1085491219214499949),(203,3505232689414258737191),(206,76775349875215683592568993),(207,1085491216932651161),(213,129758144356442),(214,9371765736944067092537),(215,69825901379663),(224,129207449002154),(226,128108541313192),(230,131957033337000),(231,129758144192602),(232,572019281190412292),(234,15436021862),(238,6752260501942509068328),(241,1751970081216643102),(243,508960089106128937),(245,213861655527428),(246,8892389102702684299355),(249,3542202753600092225566),(254,8486326532155280474265),(265,13825990843),(267,15503646889),(268,10201530392),(271,12483231802),(273,1035923583082487970),(274,132506923262125),(277,12080578612),(281,22971841336692315527544836),(286,8117540287062857703576),(287,14228611241),(289,1736824),(290,1008925627771322520),(292,8264979114616651776094),(294,77380144848953014853435566),(299,274750365541539848),(300,71335294317884045786644570),(301,4685909886771262873604),(305,127558852534455),(307,127007418941623),(317,58830314971140),(318,1736884),(319,129206375243866),(320,69826572541994),(321,69825901027375),(327,38387195153348622668759044),(328,76775423576620836462780529),(329,127008089849875),(334,810740302104961081),(341,1058466871261904986),(342,141304291786976),(343,131955623207003),(344,1058458074095050908),(345,8523595823),(348,16107110512),(350,127007418933401),(351,12214796342),(356,4685981960308085186603),(358,123709353967706),(359,1153054011328954477),(367,8301877106917078532249),(371,15704457322),(373,486422848375021603),(374,69826169806927),(377,1058472919180009562),(380,105015642357818),(381,29017651170514562168750084),(385,38387195153356869005967364),(386,983045),(387,6107340829),(398,9371954900226870132795),(404,11275272232),(405,596754805792061239291356192920),(410,92367097372725),(413,127558852468894),(415,1040435979809628329),(419,1080990918725927078),(420,8486376073401455673506),(421,918833841128571028),(423,9372026955621683495032),(426,102266661961820),(427,139654084739192),(431,32644613123830132347740164),(432,1144037462735388731),(435,129207381893210),(436,127558852632771),(443,104465954168985),(444,13557252186),(454,954852741670437013),(455,102816619602077),(456,13691756725),(457,102816619372694),(460,120959836307546),(478,14765604954),(479,131956428611680),(482,100067035119783),(483,17114652855),(486,98967321255976),(496,1058450378654703789),(498,132507057873052),(506,126457461932231),(509,38386272807148185377529860),(512,843853),(513,837769597523804217),(514,127006882128055),(522,4685738737890257870872),(527,116561924391109),(530,1085491219281666229),(533,837768496938434617),(534,9445579739237602009241),(538,123708548432030),(544,1035941177416278210),(548,113261980065942),(550,127008694247631),(551,12282355881),(553,102266125508775),(555,129206240960602),(558,113813212455002),(559,8892344056810604667033),(560,13825851550),(563,129206509461594),(564,123709890928730),(566,59380205035573),(567,4685936889675114577924),(572,113813212414147),(573,123709890863194),(576,123709890469978),(578,113813078171738),(580,121510330736730),(581,873787398823305306),(583,995412079572910171),(584,127558852468899),(587,102264782397493),(591,4464440862148634419225),(593,72846082639502610794053768),(596,9445818437715709305001),(597,17114234932),(612,69825901223974),(613,684613117883621417),(616,4685909894469723258884),(617,1085491217939472537),(620,9445818456959310487712),(622,120958829715546),(629,8892344065607100465333),(639,1040444776372437175),(640,1080978823360118984),(642,1080987069898670280),(648,16107864156),(741,4686017986905946644521),(771,7248191533),(774,1080990364607701016),(793,113812943610006),(807,16108069098),(808,15771975789),(809,15772115119),(811,819754098429468729),(848,139654084739284),(917,8523287544602980450359),(939,1058450378654703779),(946,104465887043737),(955,1040440927611838622),(958,113261980065945),(962,13825990839),(966,15100993689),(977,9371765728147974070329),(983,188421),(984,14497013919),(986,8707921675158453280930),(988,132506923384988),(990,69825095778335),(994,1044962120968954014),(996,69826169856062),(1002,846776247090700436),(1012,884741),(1022,9445818434416838828192),(1032,6577299529),(1038,8892344056810604724377),(1040,68010194893607202270142613),(1048,1144030866068389951),(1056,102265051635863),(1062,69825498677279),(1162,132506654728361),(1167,127005875314841),(1168,72846303856305310170136739),(1174,8486511134105437519910),(1182,1085497268139466910),(1183,1044962119425212567),(1185,111063963557957),(1188,69825498406943),(1198,1153045213625262240),(1206,843781),(1217,104465887043734),(1218,69825498669118),(1219,140200283381914),(1227,8523472958),(1228,127007083389081),(1236,127558852468905),(1238,1548396),(1242,126455917600820),(1243,1884165),(1247,925788),(1254,15571149007),(1256,127558852403363),(1262,6577430605),(1271,2089185),(1279,9445579743086698168480),(1280,69826169856038),(1288,127006882062499),(1297,123707340300424),(1305,8523669551),(1311,1941725),(1318,69825297080375),(1319,69826169856094),(1320,1053941280126369860),(1326,972847342460272695),(1336,2089201),(1337,13423149193),(1343,15705358435),(1345,12282224793),(1346,123709890928812),(1348,1040445327000658083),(1363,14497210563),(1371,15503794329),(1375,15705210940),(1378,15503794345),(1380,7248552027),(1382,855787295844130979),(1384,7248633924),(1407,819747501359702073),(1418,130306356609221),(1421,571989592027619350),(1430,14295687321),(1431,1153054011597389997),(1433,1153054010859290825),(1446,69825498677327),(1448,71335294173754012357468323),(1452,15503990985),(1458,16175128777),(1463,131952670515240),(1478,7583785013),(1479,15033368672),(1483,6912581673),(1485,483373),(1486,6510043165),(1491,954863185084268603),(1492,855785096552505507),(1506,13624737989),(1507,13691756731),(1508,13490380953),(1521,113261980008599),(1524,8892344074404938490016),(1528,69825901322319),(1533,15101239494),(1536,15906717853),(1537,56826302738952798155849876),(1542,59380205002793),(1546,129758144192687),(1547,794701),(1548,571987942693027887),(1553,7248240693),(1554,17114603707),(1557,1040432130445000854),(1561,104466155479210),(1572,571987942693027871),(1577,127006949236919),(1587,17114734775),(1591,17114292407),(1593,12550856857),(1595,69826572116015),(1601,837759151493054619),(1606,103366643867802),(1609,127005875314838),(1615,127007083389097),(1619,1040440378393026711),(1637,104465887043750),(1638,132506252443849),(1652,16108044348),(1660,10201006085),(1669,1144042963649331262),(1679,1085497267669565615),(1682,1062978718501462174),(1688,129758144094381),(1724,954863184681312297),(1727,9445818436616130519200),(1744,810731503931039785),(1756,14295834822),(1757,8154307658476785270941),(1759,103366643867818),(1762,824257698123431988),(1767,905332938790838430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456873 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa0c17085bd0059 0x184c1828307005b 0x9c15f835903aa 0x1924115804106aa) (w 0x18f415c80370c8e 0x10613e8017001a 0xe454283dd0b69 0x7b40688225049a)) (q (w 0x2410f804d982a 0xdc020844d014e 0x18bc31e82b90dea 0x5c291800d0456) (w 0x15a4016404184fa 0x1b0c30983050ace 0x181c0ea8027057e 0x132013cc23043e))) (q (q (w 0x1f4013844d014e 0x1bd401b8c23043e 0x5c291800d0456 0x8f2013c04104fa) (w 0x2f1428085151042 0x2d6428d800704fe 0x11342918469059a 0x8ac5c6821e805b)) (q (w 0x17fc06d40378572 0x9f42268523016e 0x303414981ea809b 0x148c2b38569014a) (w 0xdd43ab86c3005a 0x84c02683290d8a 0x9c1ab844d006e 0x8ac18280410c0e)))) (q (q (q (w 0x9f400b800d02c2 0xb613d82e6804f 0x148c2348b590195 0xb201bc6f504fa) (w 0x16541158305004e 0x62013c00d002e 0x44200cc27d006e 0x2fec1d580350872)) (q (w 0xde5388026805b 0x1f2452781971401 0xeac639832a8083 0x1a403d8162809b) (w 0xacc4268b4d0002 0x15942c380810da2 0x41469281028003 0xef41fa84570a42))) (q (q (w 0x4e4471405f82d2 0x13f44ae40639106 0x237a035c1b90dea 0x2cb4002406d8aca) (w 0xa4076406f806e 0x21c42de846d092e 0x9f40378037066e 0x2e744a4846e80f7)) (q (w 0x10401488a080fb 0x44c046807d112a 0x229c4da889d113e 0x14186807b0f7e) (w 0x132014c27d006e 0x10624387b90716 0x4440fb8a0110e6 0x125c1d5803501f2))))) (q (q (q (q (w 0xc9c19b887910e2 0x9f4037829d000a 0x514268406f806e 0x1bc3df88a7113a) (w 0x1e1408840298052 0x36e4037c42f0866 0x2f1c24483bc80f7 0xd40268111090a)) (q (w 0x14004821f0756 0xdc10c83330652 0x2417c404d8456 0x15941aa407f8222) (w 0x77402082e6810b 0x1fc042803501f2 0x8641998329009a 0x14193827d165a))) (q (q (w 0x2e3c0b0822b006e 0x125a014c029006b 0xa74020c27d005a 0xdc01480050f1a) (w 0xb4049842a809b 0x1e3414e827d0032 0x229c3df8037000a 0x66014804d113e)) (q (w 0xdc002878d0081 0x8ac10c83330652 0x6401b80050f1a 0x319c00240198052) (w 0x294200cc019006e 0x35c24281191286 0x3dc21d827d0102 0xaf407c8393043a)))) (q (q (q (w 0xc9c1b08895114e 0x22741e68339053a 0x640028013066a 0x4c19a84ab006e) (w 0xd400c8037000a 0x13c40e402994e2 0x13d416d8b2f0b76 0x3ec06f846100ee)) (q (w 0x14e40b28a73026e 0x6fc13e87fd0016 0xa400986f5064e 0x2e01b80050032) (w 0xa66d084cb0455 0x1400983cd0016 0x9f2005c019006e 0x140064013965a))) (q (q (w 0xcdc30640138026 0x2c0478013001a 0x125a00cc00b018e 0x34255801318de) (w 0x195c00640198032 0x2322009c0130032 0x21d4002800918e6 0x2c451800d066e)) (q (w 0x16f431e846c8033 0x660068019005b 0x2c00c84ab018d 0xcdc3c688708033) (w 0x4c0068005113e 0x85c00240138032 0xa7200cc013001a 0x3400283351b8a)))))) (q (q (q (q (q (w 0xa00cc01906c2 0xf1c00c4003800a 0xe00980030026 0x99a00ccac911bd) (w 0x4c001827d089a 0xe0068327000a 0x46a006c3a10f79 0x87a009c03904e2)) (q (w 0x8ac00b8009184a 0xf82004c003004e 0xb411540178712 0x75400580090572) (w 0x31cc1a740278006 0x240028003123e 0xca2005c0270016 0x140058029042e))) (q (q (w 0xe00180270012 0xc00483c70009 0x161788003804e 0xa004c08b11fd) (w 0x1594268400b8d5e 0x23dc2c38046804f 0x172c45840298126 0xb65cd807d110e)) (q (w 0x237a01ac46709a9 0x26dc4708b9b00fa 0x2c474800b117e 0x74c3c2831c806f) (w 0xd24312862708ce 0xe6001833d02ae 0x18bc076806700bd 0x10600186f5067a)))) (q (q (q (w 0x44c36182fb0d89 0x19c59940478b7a 0x3b419e86f50082 0x373c28c40418006) (w 0x136001852b0f62 0x24c02380410d41 0x16540058401005e 0x65201bc9b7006e)) (q (w 0x23a2023c003084a 0x2c470800b006e 0x13e62481f2806f 0x1f4458824905d2) (w 0x44c0d788bf0052 0x2c2de896d1466 0x23a400588e1006e 0xba400840298016))) (q (q (w 0xbc04988ad1062 0xdc00589b71466 0x13a008c0290b2a 0x2382014cc19132e) (w 0x2c474800b0022 0xba40148a4c8023 0x5a43c24029873a 0x9e0028026806f)) (q (w 0x3408480e91159 0x1f0c0e888b6801b 0x13ac26c8784809f 0xcf403981bd0902) (w 0x9a02fc0030dea 0xe62033c8b10f86 0x8ca039c0991906 0x1fe002807d8226))))) (q (q (q (q (w 0x8a042ca710021 0xefc0428011055e 0x44011800b0032 0xabc1df4085810a) (w 0x27bc04240878032 0x2165b280118022 0x2392049c9990021 0x1f3c474809783a2)) (q (w 0x24c01d4099805e 0x6ac13340938006 0xefa04dc003067a 0x2d640478019004e) (w 0x33e404d80850022 0x24e00880930016 0x22fc21b872b1159 0x2d640088085011e))) (q (q (w 0x4400580930147 0x7443d78b1a8127 0xb24140404f809e 0x33a445f88e511c6) (w 0x2c5ac808f014f 0x24e00880850126 0x25e4748097117d 0x252025cc770095)) (q (w 0x256001833d02d2 0xdc01f816d1305 0x327c19e8b59055a 0x1b141ba80950006) (w 0x4431786c30ac6 0x2560428093004a 0x2c04a80a30021 0x25604980850c9e)))) (q (q (q (w 0x18bc3f4800b012d 0x2160428093012a 0x24e00c83c50ca1 0x25601189ef0be6) (w 0x25e07689ef0031 0x8c21b8ac5012a 0x4404280310016 0xf655b803c8063)) (q (w 0xdc00d89cd09fd 0x192c36183910ac6 0xc19e809b0c5e 0x22b41228a5c8037) (w 0x36406e82b0810b 0xc1c8834d0616 0x16e174805a812b 0x177401788ad11d2))) (q (q (w 0x19ec01186130137 0x4400d80110016 0x524692814c8037 0x122c23040a382ae) (w 0x28c03b8d3104d2 0x2d4406c40a382ae 0xe4403b834b05ae 0x52423040a98006)) (q (w 0x6ec06e82d1030a 0x9641c880a9085a 0xc01182ad0a0a 0xd9c05180588157) (w 0x2ac29781bf000e 0x21404740598356 0xd9c0518626810b 0x1442051c1ab000e))))))) (q (q (q (q (q (q (w 0x6c00580a30ac6 0x2ec5b782ea8147 0x4244568415073a 0x216018808f010a) (w 0x8c456802911d1 0x3141a540298b2a 0x94022800706ce 0x158c00586c506ea)) (q (w 0x2ae001862f0d86 0xdc18f84910205 0x2ac0e68085067a 0x2c58a82f3005e) (w 0x28c31786c30ac6 0x6c01880110046 0x210422440378006 0xdc0b480070052))) (q (q (w 0x1b0c2b1800b005e 0x6c051862f004a 0x16c45b401b8006 0xa65cd8032804b) (w 0x1774474800111bd 0xa444140018022 0x159c46788e9117e 0xa600280310ad2)) (q (w 0x9d40ae8a891a49 0x2cbc68f86250c4e 0xcf400086f5084a 0x2c538867b0036) (w 0x4201bc0030022 0xdc309805b8136 0xde33d8a710016 0x27fc1da868b0675)))) (q (q (q (w 0x437a81bd09d6 0x29c433d801b067a 0xe441f2800b0022 0x16c00180370c96) (w 0x29c433d86130016 0x244401288c88003 0x23a2012c0110bba 0x6c3098025009e)) (q (w 0xde4f78086804b 0x85c00588bf004a 0x13e00880010036 0x1244131893f1305) (w 0x9445f405b8006 0x13c0e6805b0016 0x9600880010062 0x27bc35780930bd9))) (q (q (w 0x13c0e6805b004a 0xc400080110036 0x18f43f440018006 0x16fc4ee807e8037) (w 0x3bc362816f118e 0x182012c0ed0fd2 0x23a44678ad1081e 0x1b143f488e3115a)) (q (w 0xdfc1be800501da 0xc42ee80250d8a 0x8a4005800101da 0x442fc89a90022) (w 0x2941fd81e2809f 0xd7c4ee82ed1292 0x1fa447488e30b7e 0x3b4362837d06fe))))) (q (q (q (q (w 0x288c00688e880c3 0x29cc07680610032 0x314c202400d801e 0x94030800e80ff) (w 0x18600880010016 0x1842b2802910d5 0x44005800f001a 0x13c01280ed0fd2)) (q (w 0x1dda006c0010062 0xc844c18521076a 0x23a2007c003067a 0x34000800b014e) (w 0x8c0008096801b 0x78a000c00b001a 0x732006c0a50316 0x22a008c05b042e))) (q (q (w 0x21c443c886f173a 0x1f3c00640258f6e 0x238c2b5837d1292 0x2e7407786c511d2) (w 0xe34061400d81da 0x300425684850696 0xd416e869b09aa 0x41423084f30006)) (q (w 0x1814227807b0a42 0x2b22014c08900de 0x2f8c22440318c5e 0xc400f40358006) (w 0x1814014800b11be 0x7e227803505ba 0x24b2014c1c106cd 0xa4018ca7f001a)))) (q (q (q (w 0x5341a5807508a6 0x108421c80d90192 0x3fc03c81f70a42 0x113c01a84bd013a) (w 0x7a4028404f8006 0x10e407181030636 0x13c12285190a36 0xd416e83270016)) (q (w 0x4017801f089e 0x2447b401f8006 0x9c00588e88013 0x26dc00f80570012) (w 0x18b40184009805e 0x12f4290842107ea 0x7f45e481f703a6 0x2c04e80ff0efa))) (q (q (w 0x7e0018009005e 0x3447484c911c1 0x2ea40fb834902aa 0x1e1401a8ccb0576) (w 0x221c19c886e8063 0xde40bb83e4809f 0x34233803902d2 0xc0058031097a)) (q (w 0x4193801f009e 0x224200fc009005e 0x13c01280270672 0x261446f4025936e) (w 0x1d941cb88e90063 0x7c00180250016 0x2601780010012 0x1ee200fc58b04b5)))))) (q (q (q (q (q (w 0xde40b4802582ee 0x941de403988ce 0xfd4098402586f2 0x1f52027c02508ae) (w 0x146429083910246 0xe4012844104fe 0xec02780030042 0x162c00680030012)) (q (w 0x2c01788e9174e 0x14600588df0012 0x1edc02bc08d0605 0x16e4a48b9d10e2) (w 0xcc445987c300ad 0x15e5ce894900b6 0x15c458833110dd 0x20c401840578f46))) (q (q (w 0x15c028800b11d2 0xc6004802f0002 0xc2c31781d7019d 0x3f409183911a4a) (w 0x9428c852104fe 0xe402780210882 0x7c36940218006 0x162c010800c803f)) (q (w 0x2c01788e9174e 0x457f803b064e 0x8600180310012 0x8447b802d11fd) (w 0xc4004802f136e 0x221c19788b08043 0xbc0408020805f 0xc457f8109035a)))) (q (q (q (w 0x1eea004c0010012 0x8604080270672 0x5a425483971a15 0x1b0c362856306ea) (w 0x2c16e80470dea 0xc6001844f006a 0x15a445f808b11c1 0xc4027c9b70d86)) (q (w 0x2400582dd008e 0x117a018c00b11d2 0x21aa023c00309a6 0x2c028c8ad0662) (w 0xc9c018804700af 0x88a018c0090002 0x1dc665845d00e6 0xb5416d83d3006a))) (q (q (w 0x1b0c2b185b70d3e 0x71402f84250dea 0xd60018041009a 0x106448833910f1) (w 0xe4424780af1b75 0x128c6668071096a 0x2c295806b1b9e 0x136001878d00a6)) (q (w 0x1340e282cf009d 0x2c3c68041006a 0x1bd40008327084a 0xd600180310012) (w 0xfc41c880f517d1 0x4d407e819f05aa 0x14bc0df8a73009b 0xc401a8aff0076))))) (q (q (q (q (w 0x2437a8001064e 0x3fc61540098006 0xc60018a83013a 0x40a01acb650011) (w 0x332c4c18aa7043a 0x1462027c00309fe 0xd4122804f18a6 0x400583270062)) (q (w 0x9c46f40318012 0x40c23c84ea804f 0x10fc508800f00fe 0xc9c018800304ce) (w 0x2732007c0090002 0x6424540318bf2 0x6600180d90192 0x6600c843d0a41))) (q (q (w 0xc400c891508c1 0xb7407085f9015a 0x84449040198006 0x419380190006) (w 0x6402185ea8033 0xc9c023800b0bf2 0x3c02b80090002 0x25431340198002)) (q (w 0x4b406e830907ca 0xa8c23081b501fa 0x94034845704fe 0x3400f86130072) (w 0x842c6858b0f9e 0x177433d800b174e 0x2419381ad0806 0xbc57f803b14e6)))) (q (q (q (w 0xc000800f0032 0x6fc297804c8013 0xec53980090dea 0x4193801915fe) (w 0x1a82004c003001e 0x3e004800d8016 0xcfc6498c53194d 0x29a00cc003001e)) (q (w 0x23c0058099007a 0x7e00c800f0012 0x6040bb87d50121 0x11417980590152) (w 0x860018391083e 0x112012c27f0c49 0x84012862f135a 0x2c0478099014e))) (q (q (w 0xc004801f001e 0x2041988066803f 0x400f8056804b 0x11ec1b3401f8032) (w 0x8600180e10042 0xc6005800911c9 0x6c0e880210521 0x3c00f88bf0062)) (q (w 0x23a4004800b0032 0x6400580510016 0xce402e40198002 0x18cc3be401f8c1a) (w 0x86001803b01fe 0x98c001802b11c1 0x734000832706ee 0x2400580210032)))))))) (q (q (q (q (q (w 0xb6016808e8057 0xa6401f819d02a5 0xa431383910caa 0xb447085ed078a) (w 0xbc01280a70f9e 0xc9c01081cd0056 0xab404780190002 0xc0058009117e)) (q (w 0x21ac19c88828043 0x2c0008021004b 0x274409d40218032 0x4a42978519087e) (w 0x840df852f002a 0x7340008327001e 0x2400c802b0076 0x2d64008400f8006))) (q (q (w 0x3c0208aff003e 0x6400480010042 0x266bc88828003 0x8a007ca710001) (w 0x44f78001010e 0x152000c00f0016 0x4007c003070e 0x4357823e8023)) (q (w 0x5bc03e40158006 0x3bc53f86c513ba 0x26dc000835901da 0x1ed40904019800a) (w 0x5c3ab83e51806 0xeac1c789990032 0x541a683870076 0x8ca00bc0030002)))) (q (q (q (w 0x238c2df81131022 0x2afc3f488cf02de 0x6600280ed01de 0x7e3e7802711d1) (w 0x41ac80190022 0xfac1d7819e8023 0x440df86f51afe 0x1abc1a68387002e)) (q (w 0xc00080150106 0xfa40508dbe8023 0xc1a683870756 0x15b411986c4802f) (w 0x23940f3863d182e 0x220c46788df0a22 0x1400083590f9e 0x1abc15680170076))) (q (q (w 0xc00880150002 0x1b14002804a802f 0x239445689bf0c7a 0x663e788e90012) (w 0x6200dc01b0fc5 0x5c16f86af0b2a 0xc00880150002 0x23a400480d28033)) (q (w 0x239400287cf1106 0x1abc00b82df0032 0xc00880150002 0x3740da801c8013) (w 0x194050830b07ce 0x8c4c383b11866 0x24001834d070e 0x260008011002a))))) (q (q (q (q (w 0xd643f489dd00f9 0x16fc361816f0002 0xa008c8e3000a 0xc2c0014017870e) (w 0xe19e80028033 0x34a00ec0050065 0x72002c883000a 0x1bd459988cf172e)) (q (w 0x9447488e11106 0x159c2b487cf10d6 0x242b1806d0aca 0xa3a010c001001e) (w 0x61c5f8804904ae 0x23a44708883119e 0x714435893d004a 0x54005801f0012))) (q (q (w 0x9c0358434804f 0x1b0c363862f051a 0x3c00f80210ca6 0x26dc00080150016) (w 0x18c470400d801a 0x2c000835911d2 0x29c4006c015001a 0x8e01b80228043)) (q (w 0x36010800d0016 0x5c068809f0025 0x159c24f801c8027 0xf9436286c302be) (w 0x21ac44180130c5e 0x165401288e90f9e 0x3c5b2801f119e 0x34004800b0002)))) (q (q (q (w 0x44362400f802a 0x3e005800f01da 0x194c0e78a3f0555 0x1447240118002) (w 0x44002c02511d2 0x3c004800b0036 0x19400c4011802a 0x32346df8003018a)) (q (w 0x2392001c0090002 0x158c04788e302b6 0x146c56683468027 0xc08380e50f8a) (w 0x734003836901ce 0x4c5ac83bd09ba 0xdd400085630012 0x2c00880ef19d2))) (q (w 0x1400a800d001e 0x3c005801b002a 0x43c00040038012 0x8c00140018006) (w 0x90a000c0010016 0x10016 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h42 h44 h50 h52 h58 h59 h61 h62 h64 h96 h107 h111 h114 h119 h122 h123 h125 h126 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2456873 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3948,(R u1 Z5 1),(R u1 Z5 1)⟩,Z907,(R u1 Z1659 1),Z2690⟩,⟨⟨(R u7 Z294 7),Z4036,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u6 Z1067 6),Z1884,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u107 Z513 107),Z4153,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R Z1293 u58 58) u154 154),Z2060,Z3321⟩,⟨(R u70 Z677 70),(R u62 Z1499 62),(R Z2379 u126 126),Z3689⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3972,(R u65 Z33 65),(R u65 Z33 65)⟩,Z945,Z1746,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4058,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1105,(R u6 Z1923 6),Z2911⟩,⟨Z556,(R (R Z1372 u89 89) u123 123),(R (R (R u107 (R Z2222 u105 105) 107) u111 111) u123 123),Z3386⟩,⟨(R u71 Z726 71),Z1550,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3992,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z984,Z1795,(R u50 Z2766 50)⟩,⟨⟨(R Z391 u137 137),Z4081,(R Z391 u137 137),(R Z391 u137 137)⟩,(R Z1158 u119 119),(R u7 Z1967 7),(R u62 Z3178 62)⟩,⟨(R Z601 u5 5),Z1404,Z2268,Z3491⟩,⟨Z787,Z1573,(R u57 (R u50 Z2496 50) 57),Z3908⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4014,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1028 u5 5),Z1833,Z2813⟩,⟨⟨Z463,(R Z4117 u42 42),Z463,Z463⟩,(R u57 Z1220 57),Z2023,(R (R (R (R Z3263 u111 111) u119 119) u123 123) u125 125)⟩,⟨(R u6 Z641 6),(R (R Z1452 u61 61) u157 157),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3606⟩,⟨(R u50 Z860 50),(R u96 Z1629 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3955,(R u1 Z10 1),(R u1 Z10 1)⟩,Z921,(R (R Z1687 u105 105) u113 113),(R Z2694 u114 114)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z4042,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1074 6),Z1892,Z2897⟩,⟨⟨Z527,Z4158,Z527,Z527⟩,(R u122 Z1315 122),(R u57 Z2083 57),Z3328⟩,⟨(R u7 Z694 7),(R u96 Z1509 96),Z2386,Z3701⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3978,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z951,(R Z1768 u43 43),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4063,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1120 7),(R u70 Z1938 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z564,Z1377,(R u107 Z2253 107),Z3417⟩,⟨Z746,(R Z1558 u32 32),Z2472,Z3896⟩⟩,⟨⟨⟨Z161,Z3998,Z161,Z161⟩,Z990,Z1806,(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4086,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1186,(R u7 Z1976 7),(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨Z610,Z1409,Z2280,Z3505⟩,⟨(R u1 Z804 1),Z1579,(R u57 Z2503 57),Z3912⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4018,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1037,Z1846,Z2818⟩,⟨⟨Z473,(R Z4122 u42 42),Z473,Z473⟩,(R u57 Z1229 57),Z2034,Z3298⟩,⟨(R u6 Z648 6),Z1468,(R u62 Z2339 62),Z3613⟩,⟨Z873,(R u96 Z1635 96),Z2630,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3962,(R u65 Z21 65),(R u65 Z21 65)⟩,Z928,(R Z1715 u42 42),(R Z2699 u114 114)⟩,⟨⟨(R u71 Z308 71),Z4047,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1089 70),(R Z1902 u69 69),Z2902⟩,⟨⟨Z538,Z4164,Z538,Z538⟩,Z1339,(R u122 Z2160 122),Z3373⟩,⟨(R u7 Z701 7),(R u96 Z1518 96),Z2398,Z3746⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3982,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z973 u52 52) u148 148),Z1775,(R u50 Z2754 50)⟩,⟨⟨Z368,Z4069,Z368,Z368⟩,(R u7 Z1129 7),(R u70 Z1946 70),(R (R u122 (R Z2998 u114 114) 122) u126 126)⟩,⟨Z576,Z1385,(R u107 Z2257 107),Z3427⟩,⟨(R u96 Z768 96),(R u96 Z1564 96),(R Z2482 u111 111),Z3900⟩⟩,⟨⟨⟨Z187,Z4004,Z187,Z187⟩,Z999,(R (R Z1822 u52 52) u164 164),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R Z443 u42 42),Z4104,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u96 Z1194 96),(R u71 Z1991 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z618,(R u96 Z1419 96),(R (R Z2300 u61 61) u173 173),Z3524⟩,⟨(R u65 Z824 65),(R u96 Z1620 96),(R u50 Z2551 50),(R Z3918 u42 42)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4026,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1045,Z1851,Z2823⟩,⟨⟨Z486,Z4136,Z486,Z486⟩,Z1269,Z2042,(R u96 Z3308 96)⟩,⟨(R u70 Z661 70),(R (R Z1479 u89 89) u125 125),Z2356,Z3639⟩,⟨(R Z895 u114 114),(R u96 Z1639 96),(R (R Z2645 u119 119) u123 123),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3968,(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,Z1730,Z2706⟩,⟨⟨(R u71 Z312 71),(R Z4052 u42 42),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1099 70),(R u6 Z1915 6),(R Z2907 u119 119)⟩,⟨(R (R Z552 u44 44) u140 140),Z1356,(R (R (R u107 (R Z2217 u105 105) 107) u111 111) u123 123),Z3380⟩,⟨(R u71 Z714 71),Z1545,Z2439,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3986,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z978,(R u107 Z1783 107),(R u62 Z2761 62)⟩,⟨⟨(R u1 Z377 1),Z4074,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1144 71),(R u70 Z1951 70),(R u122 Z3092 122)⟩,⟨Z580,Z1395,Z2262,Z3469⟩,⟨(R u96 Z775 96),(R u96 Z1569 96),(R Z2486 u111 111),Z3904⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4008,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1003,Z1828,Z2808⟩,⟨⟨Z450,Z4110,Z450,Z450⟩,Z1202,Z2016,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨(R Z627 u69 69),Z1428,(R (R (R Z2323 u105 105) u111 111) u125 125),Z3550⟩,⟨Z847,(R u96 Z1624 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3924⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4031,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1057,Z1879,Z2832⟩,⟨⟨(R u107 Z504 107),Z4142,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1281,Z2049,Z3317⟩,⟨(R u70 Z670 70),Z1487,Z2362,Z3661⟩,⟨Z900,(R u1 Z1649 1),Z2680,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3949,(R u1 Z6 1),(R u1 Z6 1)⟩,Z913,(R u65 Z1670 65),Z2691⟩,⟨⟨(R u7 Z295 7),(R Z4037 u42 42),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1069 6),Z1886,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u107 Z516 107),Z4154,(R u107 Z516 107),(R u107 Z516 107)⟩,(R (R Z1294 u58 58) u154 154),Z2061,Z3322⟩,⟨(R u70 Z679 70),(R u62 Z1500 62),(R Z2380 u126 126),Z3690⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3973,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z947,Z1749,Z2736⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4059,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1110,(R u6 Z1924 6),(R u57 Z2926 57)⟩,⟨Z557,(R Z1373 u123 123),(R u107 Z2250 107),Z3388⟩,⟨(R u71 Z729 71),Z1552,(R (R Z2459 u64 64) u176 176),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3993 u42 42),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z986,Z1799,(R u62 Z2767 62)⟩,⟨⟨(R u65 Z396 65),Z4082,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,(R u7 Z1968 7),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R Z602 u5 5),(R u96 Z1406 96),Z2269,Z3498⟩,⟨Z792,Z1575,(R u57 (R u50 Z2497 50) 57),Z3909⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4015,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1032,Z1837,Z2814⟩,⟨⟨Z468,(R Z4118 u42 42),Z468,Z468⟩,(R u57 Z1223 57),Z2025,Z3295⟩,⟨(R u6 Z642 6),(R (R Z1453 u61 61) u157 157),Z2329,Z3608⟩,⟨(R u50 Z863 50),(R u96 Z1631 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3956,(R u1 Z15 1),(R u1 Z15 1)⟩,Z924,Z1693,(R Z2695 u114 114)⟩,⟨⟨(R u71 Z301 71),Z4043,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1076 6),Z1895,Z2898⟩,⟨⟨Z528,Z4159,Z528,Z528⟩,(R Z1316 u89 89),(R (R Z2086 u42 42) u43 43),Z3352⟩,⟨(R u7 Z695 7),(R u96 Z1510 96),Z2390,Z3703⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3979,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z952,(R Z1772 u43 43),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4065,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1124 7),(R u70 Z1940 70),(R u122 (R u121 Z2975 121) 122)⟩,⟨Z571,Z1378,(R u107 Z2254 107),Z3422⟩,⟨Z752,(R u96 Z1561 96),Z2473,Z3897⟩⟩,⟨⟨⟨Z162,Z3999,Z162,Z162⟩,Z992,Z1812,Z2782⟩,⟨⟨Z421,Z4087,Z421,Z421⟩,(R Z1187 u32 32),(R u7 Z1977 7),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z612,(R u96 Z1412 96),Z2283,Z3517⟩,⟨(R u1 Z806 1),Z1586,(R u57 Z2506 57),Z3915⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4021 u42 42),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1039,Z1847,Z2819⟩,⟨⟨Z474,Z4132,Z474,Z474⟩,(R u57 Z1231 57),Z2035,(R u96 Z3299 96)⟩,⟨(R u6 Z650 6),(R (R Z1476 u89 89) u125 125),(R u62 Z2343 62),Z3632⟩,⟨Z876,(R u96 Z1636 96),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3963,(R u65 Z22 65),(R u65 Z22 65)⟩,Z929,Z1720,Z2700⟩,⟨⟨(R u71 Z309 71),Z4048,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1091 70),(R Z1903 u69 69),Z2903⟩,⟨⟨Z544,Z4166,Z544,Z544⟩,(R (R Z1344 u59 59) u155 155),Z2161,Z3375⟩,⟨(R u7 Z703 7),(R u96 Z1519 96),(R Z2404 u43 43),Z3754⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3983,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z975 u52 52) u148 148),(R u107 Z1777 107),(R u62 Z2755 62)⟩,⟨⟨(R u1 Z370 1),Z4071,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),(R u70 Z1947 70),Z3052⟩,⟨Z577,Z1389,(R u107 Z2258 107),Z3441⟩,⟨Z769,(R u96 Z1565 96),(R Z2483 u111 111),Z3901⟩⟩,⟨⟨⟨Z188,Z4005,Z188,Z188⟩,Z1000,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R Z446 u42 42),Z4105,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1196,(R u71 Z1997 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z619,(R u96 Z1420 96),(R (R Z2301 u61 61) u173 173),Z3545⟩,⟨(R u65 Z830 65),(R u96 Z1621 96),(R u50 Z2560 50),Z3921⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4027,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1048,Z1852,Z2824⟩,⟨⟨(R Z496 u43 43),Z4137,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1270,Z2043,(R u96 Z3309 96)⟩,⟨(R u70 Z664 70),(R (R Z1480 u89 89) u125 125),Z2357,Z3641⟩,⟨(R Z896 u114 114),Z1640,(R (R (R Z2646 u113 113) u119 119) u123 123),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3969,(R u65 Z27 65),(R u65 Z27 65)⟩,Z937,(R Z1742 u114 114),Z2713⟩,⟨⟨(R u71 Z313 71),Z4054,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),(R u6 Z1918 6),(R Z2908 u119 119)⟩,⟨(R (R Z553 u44 44) u140 140),Z1365,(R (R (R u107 (R Z2219 u105 105) 107) u111 111) u123 123),Z3382⟩,⟨(R u71 Z717 71),Z1546,Z2444,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3987,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z979,Z1784,(R u62 Z2762 62)⟩,⟨⟨(R u1 Z379 1),Z4076,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1148 71),Z1952,(R u122 Z3093 122)⟩,⟨Z590,(R Z1400 u32 32),Z2264,Z3470⟩,⟨(R u96 Z777 96),(R u96 Z1570 96),Z2487,Z3905⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4009,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1004,Z1830,Z2810⟩,⟨⟨Z451,Z4112,Z451,Z451⟩,(R u96 Z1204 96),Z2017,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨(R Z628 u69 69),Z1430,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3585⟩,⟨(R u50 Z854 50),(R u96 Z1626 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3927⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4032,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1060 6),Z1880,Z2859⟩,⟨⟨Z506,Z4143,Z506,Z506⟩,Z1286,Z2051,Z3318⟩,⟨(R u70 Z673 70),(R u62 Z1488 62),Z2366,Z3663⟩,⟨Z902,(R u1 Z1650 1),Z2681,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3951,(R u1 Z7 1),(R u1 Z7 1)⟩,Z916,(R u65 Z1673 65),Z2692⟩,⟨⟨(R u7 Z296 7),Z4039,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1071 6),Z1889,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u107 Z519 107),Z4155,(R u107 Z519 107),(R u107 Z519 107)⟩,(R (R Z1295 u58 58) u154 154),Z2062,Z3325⟩,⟨Z682,(R Z1502 u32 32),(R Z2381 u126 126),Z3696⟩⟩,⟨⟨⟨Z35,Z3974,Z35,Z35⟩,Z949,Z1752,(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4060,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1116 7),(R u6 Z1925 6),(R u57 Z2927 57)⟩,⟨Z558,(R (R Z1374 u89 89) u123 123),(R u107 Z2251 107),Z3390⟩,⟨(R Z735 u111 111),Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3994 u42 42),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z987,Z1800,(R u62 Z2768 62)⟩,⟨⟨(R u65 Z399 65),Z4084,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1176,(R u7 Z1973 7),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R Z604 u5 5),(R u96 Z1407 96),Z2275,Z3500⟩,⟨(R u1 Z795 1),Z1576,(R u57 Z2499 57),Z3910⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4016,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1034,Z1839,Z2815⟩,⟨⟨Z469,(R Z4119 u42 42),Z469,Z469⟩,(R u57 Z1225 57),Z2028,Z3296⟩,⟨(R u6 Z644 6),(R (R Z1454 u61 61) u157 157),(R u62 Z2332 62),Z3610⟩,⟨Z866,(R u96 Z1633 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3957 u42 42),(R u1 Z17 1),(R u1 Z17 1)⟩,Z925,(R u50 Z1696 50),(R Z2696 u114 114)⟩,⟨⟨(R u71 Z302 71),Z4044,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1077 6),(R Z1900 u69 69),Z2899⟩,⟨⟨Z529,Z4161,Z529,Z529⟩,Z1322,(R u122 Z2155 122),Z3353⟩,⟨(R u7 Z697 7),Z1512,Z2392,Z3706⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3980,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z963,Z1773,(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4066 u42 42),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1126 7),(R u70 Z1941 70),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z574,Z1379,(R u107 Z2255 107),Z3424⟩,⟨(R Z760 u32 32),(R u96 Z1562 96),Z2476,Z3898⟩⟩,⟨⟨⟨Z163,Z4000,Z163,Z163⟩,Z995,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2783⟩,⟨⟨Z424,Z4089,Z424,Z424⟩,(R Z1189 u32 32),(R u7 Z1978 7),Z3211⟩,⟨Z613,(R u96 Z1413 96),(R (R Z2297 u61 61) u173 173),Z3519⟩,⟨(R Z814 u145 145),(R u96 Z1615 96),(R u50 Z2547 50),Z3916⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4023,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1041,Z1849,Z2820⟩,⟨⟨Z477,Z4134,Z477,Z477⟩,(R u57 Z1232 57),Z2038,(R u96 Z3300 96)⟩,⟨(R u6 Z651 6),(R (R Z1477 u89 89) u125 125),(R u62 Z2345 62),Z3633⟩,⟨Z882,(R u96 Z1637 96),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3964,(R u65 Z23 65),(R u65 Z23 65)⟩,Z931,Z1721,Z2703⟩,⟨⟨(R u71 Z310 71),Z4049,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1093 70),Z1905,Z2904⟩,⟨(R (R Z550 u44 44) u140 140),(R (R Z1345 u59 59) u155 155),(R Z2165 u105 105),Z3376⟩,⟨(R u7 Z704 7),(R Z1532 u126 126),Z2435,Z3756⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3984,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z976 u52 52) u148 148),Z1778,(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨(R u1 Z373 1),Z4072,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1139 71),(R u70 Z1949 70),(R u122 Z3089 122)⟩,⟨Z578,Z1390,(R u107 Z2259 107),Z3443⟩,⟨(R u96 Z771 96),(R u96 Z1566 96),(R Z2484 u111 111),Z3902⟩⟩,⟨⟨⟨Z189,Z4006,Z189,Z189⟩,Z1001,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R Z447 u42 42),Z4107,(R Z447 u42 42),(R Z447 u42 42)⟩,(R u96 Z1198 96),(R (R Z2005 u111 111) u119 119),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z622,Z1421,(R (R Z2302 u61 61) u173 173),Z3546⟩,⟨(R (R Z840 u89 89) u113 113),(R u96 Z1622 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3922⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4028,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1051 u69 69),(R Z1874 u5 5),Z2829⟩,⟨⟨(R Z500 u43 43),Z4139,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1274,Z2045,(R u96 Z3310 96)⟩,⟨(R u70 Z667 70),Z1481,Z2359,Z3645⟩,⟨(R Z897 u114 114),(R u1 Z1644 1),Z2678,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3970,(R u65 Z31 65),(R u65 Z31 65)⟩,Z939,(R Z1744 u114 114),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4055,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1102 70),(R u6 Z1920 6),(R Z2909 u119 119)⟩,⟨Z554,(R (R Z1370 u89 89) u123 123),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3384⟩,⟨(R u71 Z720 71),Z1547,Z2450,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3988,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z981,(R u107 Z1786 107),(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R u1 Z383 1),Z4078,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1150 71),Z1958,Z3095⟩,⟨Z596,(R u96 Z1402 96),Z2266,Z3472⟩,⟨(R u96 Z781 96),Z1571,(R u57 (R u50 Z2490 50) 57),Z3906⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4010,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1025 u5 5),Z1831,Z2811⟩,⟨⟨Z459,(R Z4114 u42 42),Z459,Z459⟩,(R u96 Z1207 96),Z2019,(R (R (R Z3261 u111 111) u119 119) u125 125)⟩,⟨(R Z630 u69 69),(R (R Z1450 u61 61) u157 157),(R (R Z2326 u111 111) u125 125),Z3599⟩,⟨Z856,(R u96 Z1627 96),Z2594,Z3928⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4033,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1063 6),Z1881,Z2869⟩,⟨⟨(R u107 Z507 107),Z4144,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R Z1291 u58 58) u154 154),Z2054,Z3319⟩,⟨(R u70 Z674 70),(R u62 Z1490 62),Z2368,Z3668⟩,⟨Z903,(R u1 Z1655 1),Z2682,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3952,(R u1 Z9 1),(R u1 Z9 1)⟩,Z919,(R u65 Z1679 65),Z2693⟩,⟨⟨(R u7 Z297 7),Z4040,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1073 6),Z1890,Z2896⟩,⟨⟨Z521,Z4157,Z521,Z521⟩,(R u122 Z1310 122),(R u57 Z2081 57),Z3327⟩,⟨Z686,(R u96 Z1508 96),Z2385,Z3697⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3977,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z950,Z1758,(R (R (R Z2748 u113 113) u119 119) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4062,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1118 7),(R u70 Z1935 70),(R u57 Z2928 57)⟩,⟨Z560,Z1375,(R u107 Z2252 107),Z3415⟩,⟨Z739,(R Z1555 u32 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3997,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z989,Z1803,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u65 Z405 65),Z4085,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1184 u32 32),(R u7 Z1974 7),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z609,(R u96 Z1408 96),Z2276,Z3501⟩,⟨(R u1 Z798 1),Z1578,(R u57 Z2502 57),Z3911⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4017,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1035,Z1844,Z2817⟩,⟨⟨Z472,(R Z4120 u42 42),Z472,Z472⟩,(R u57 Z1226 57),Z2033,(R u96 Z3297 96)⟩,⟨(R u6 Z647 6),Z1462,(R u62 Z2337 62),Z3611⟩,⟨Z872,(R u96 Z1634 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3958 u42 42),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,(R u50 Z1705 50),(R Z2697 u114 114)⟩,⟨⟨(R u71 Z303 71),Z4045,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1086 70),(R Z1901 u69 69),Z2900⟩,⟨⟨Z532,Z4162,Z532,Z532⟩,Z1327,(R u122 Z2157 122),Z3372⟩,⟨(R u7 Z700 7),Z1513,Z2396,Z3743⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3981,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z972 u148 148),(R u107 Z1774 107),Z2753⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4068,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1127 7),(R u70 Z1944 70),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z575,Z1384,(R u107 Z2256 107),Z3425⟩,⟨(R Z763 u32 32),(R u96 Z1563 96),Z2480,Z3899⟩⟩,⟨⟨⟨Z164,Z4003,Z164,Z164⟩,Z998,(R (R Z1821 u44 44) u164 164),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z433,(R Z4102 u42 42),Z433,Z433⟩,(R u96 Z1191 96),(R u71 Z1988 71),Z3231⟩,⟨Z616,(R u96 Z1418 96),(R (R Z2299 u61 61) u173 173),Z3521⟩,⟨(R u65 Z821 65),(R u96 Z1617 96),(R u50 Z2548 50),(R Z3917 u42 42)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4024,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1043,Z1850,Z2821⟩,⟨⟨Z480,Z4135,Z480,Z480⟩,(R u57 Z1235 57),Z2039,Z3307⟩,⟨(R u6 Z653 6),(R Z1478 u125 125),(R Z2351 u42 42),Z3635⟩,⟨(R Z894 u114 114),(R u96 Z1638 96),(R (R Z2644 u113 113) u123 123),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,Z933,Z1724,Z2704⟩,⟨⟨(R u71 Z311 71),Z4051,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1097 70),(R u6 Z1912 6),(R Z2906 u119 119)⟩,⟨(R (R Z551 u44 44) u140 140),(R (R Z1346 u59 59) u155 155),(R u107 Z2205 107),Z3378⟩,⟨(R u7 Z706 7),Z1534,Z2437,Z3818⟩⟩,⟨⟨⟨Z88,Z3985,Z88,Z88⟩,(R (R Z977 u52 52) u148 148),(R u107 Z1780 107),(R u50 Z2760 50)⟩,⟨⟨(R u1 Z376 1),Z4073,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1142 71),(R u70 Z1950 70),(R u122 Z3090 122)⟩,⟨Z579,Z1391,Z2260,Z3446⟩,⟨Z772,(R u96 Z1567 96),(R Z2485 u111 111),Z3903⟩⟩,⟨⟨⟨Z190,Z4007,Z190,Z190⟩,Z1002,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2807⟩,⟨⟨Z448,Z4108,Z448,Z448⟩,(R u96 Z1200 96),Z2011,(R (R (R (R Z3258 u111 111) u119 119) u123 123) u125 125)⟩,⟨Z625,Z1425,Z2311,Z3547⟩,⟨Z845,(R u96 Z1623 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3923⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4029,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1053 u69 69),(R Z1875 u5 5),Z2830⟩,⟨⟨Z503,Z4141,Z503,Z503⟩,Z1280,Z2048,(R Z3311 u126 126)⟩,⟨(R u70 Z668 70),Z1486,Z2360,Z3651⟩,⟨Z898,(R u1 Z1647 1),Z2679,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3971,(R u65 Z32 65),(R u65 Z32 65)⟩,Z942,(R Z1745 u114 114),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z315,Z4057,Z315,Z315⟩,(R u70 Z1103 70),(R u6 Z1921 6),(R Z2910 u119 119)⟩,⟨Z555,(R (R Z1371 u89 89) u123 123),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3385⟩,⟨(R u71 Z723 71),Z1549,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3991,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z982,(R u107 Z1789 107),(R u50 Z2765 50)⟩,⟨⟨(R u1 Z386 1),(R Z4079 u42 42),(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1153 71),(R u7 Z1965 7),(R Z3103 u123 123)⟩,⟨Z599,Z1403,Z2267,Z3489⟩,⟨(R u96 Z784 96),Z1572,(R u57 (R u50 Z2493 50) 57),Z3907⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4013,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z1027 u5 5),Z1832,Z2812⟩,⟨⟨Z460,(R Z4115 u42 42),Z460,Z460⟩,Z1212,Z2022,(R (R (R Z3262 u111 111) u119 119) u123 123)⟩,⟨Z633,(R (R Z1451 u61 61) u157 157),(R (R Z2327 u105 105) u125 125),Z3602⟩,⟨(R u50 Z858 50),(R u96 Z1628 96),Z2613,Z3929⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4034,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u6 Z1065 6),Z1883,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u107 Z510 107),Z4146,(R u107 Z510 107),(R u107 Z510 107)⟩,(R (R Z1292 u58 58) u154 154),Z2059,Z3320⟩,⟨(R u70 Z676 70),(R u62 Z1491 62),Z2377,Z3670⟩,⟨Z905,(R u1 Z1658 1),Z2683,Z3947⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
