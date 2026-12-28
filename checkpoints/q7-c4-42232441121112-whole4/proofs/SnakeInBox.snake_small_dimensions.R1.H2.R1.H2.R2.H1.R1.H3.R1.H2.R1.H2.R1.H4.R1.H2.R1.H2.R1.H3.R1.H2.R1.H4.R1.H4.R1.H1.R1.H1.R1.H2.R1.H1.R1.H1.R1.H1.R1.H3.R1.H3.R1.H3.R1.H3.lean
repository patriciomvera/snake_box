import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2420326 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16912621692) (lf 286739) (lf 286739)) (lf 0x7482e41520a7) (lf 0x28804c0240114084004) (lf 0x75838c1960ab)) (node (node (lf 1695879) (lf 16912449648) (lf 1695879) (lf 1695879)) (lf 12819226791) (lf 14832738507) (lf 2007267)) (node (lf 0x1b00b8050026412c094) (lf 0x3e01c00dc04c016) (lf 5503500310) (lf 3178785)) (node (lf 2885984291) (lf 0x5e82ec16a0ad) (lf 0x6f03701b00d0) (lf 12214255621))) (node (node (node (lf 303109) (lf 0x6d02a00b4028) (lf 303109) (lf 303109)) (lf 0x7582bc15a0ab) (lf 0xe6067031c184086) (lf 68727060930637)) (node (lf 1812111379) (lf 3691421747) (lf 14027448519) (lf 0x7e83d01d80dc)) (node (lf 0xda04f0270136092) (lf 31339638497305) (lf 0x6f836c19609b) (lf 3277107)) (node (lf 29139809902627) (lf 69823216705567) (lf 15772475619) (lf 17046741118))) (node (node (node (lf 40134926082057) (lf 0x6402d8090036) (lf 40134926082057) (lf 40134926082057)) (lf 4094042157) (lf 0x1d00d80680324188088) (lf 62129856897103)) (node (lf 0x22803400e0054024004) (lf 12282388627) (lf 14027448521) (lf 0x7f83b81bc0be)) (node (lf 0x1b80bc0500274134094) (lf 34638710399019) (lf 16980353243) (lf 3293515)) (node (lf 30239321546787) (lf 0x7f82fc1760b7) (lf 60480052543558) (lf 14630469639))) (node (node (node (lf 1679493) (lf 0x7503200d4048) (lf 1679493) (lf 1679493)) (lf 1433647) (lf 0x75836c1960c3) (lf 0x7783ac1ce0af)) (node (lf 3691175955) (lf 0x1780b805a82c8148094) (lf 14564237461) (lf 3244301)) (node (lf 14966579355) (lf 0xbc05d82c815409a) (lf 69825364451359) (lf 3187075)) (node (lf 0x7382dc14e0a3) (lf 0x5e02e01600a0) (lf 15638249672) (lf 12080783412)))) (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (lf 0x1700b00548298148088) (lf 0xcc0640314184084) (lf 0xec07583881940aa)) (node (lf 0xce0570278120086) (lf 1450033) (lf 15906480325) (lf 1859763)) (node (lf 1269787) (lf 0x5f82dc14e097) (lf 1777817) (lf 3195173)) (node (lf 3422871587) (lf 0x7e82f417609d) (lf 0x6f03601a00a0) (lf 13422862408))) (node (node (node (lf 1351813) (lf 0x7e02a00f8028) (lf 1351813) (lf 1351813)) (lf 0x5d82bc1560a3) (lf 44535120437257) (lf 0x5b00f807003681a809802c)) (node (lf 3422773267) (lf 3959873587) (lf 14966972619) (lf 0xfd07a03b01b80bc)) (node (lf 4093911069) (lf 12416639157) (lf 0xdc06d834819409a) (lf 3309885)) (node (lf 3020234789) (lf 0x27c07e01f80e805c01e) (lf 15772442787) (lf 10200743943))) (node (node (node (lf 0x150098048022410c084) (lf 12214730806) (lf 0x150098048022410c084) (lf 0x150098048022410c084)) (lf 7315365933) (lf 58829979607107) (lf 69826438324327)) (node (lf 12147925139) (lf 31339638579237) (lf 745555) (lf 3195139)) (node (lf 6375612447) (lf 0x3e01e00ec06402a) (lf 1810637) (lf 3178845)) (node (lf 56628540137507) (lf 0x7f82fc16e09f) (lf 0x7783a41ce0e3) (lf 15704342535))) (node (node (node (lf 0xcc0560270120084) (lf 0x7303680cc05a) (lf 0xcc0560270120084) (lf 0xcc0560270120084)) (lf 4228243499) (lf 1679437) (lf 0x7f83bc1ce0af)) (node (lf 0x5b827c132097) (lf 0x1e80bc05a82c8148094) (lf 0xf406e03601a40c4) (lf 3162383)) (node (lf 0x1bc0be050027c134096) (lf 33539064504349) (lf 17114587355) (lf 1089543)) (node (lf 1384489) (lf 5033746499) (lf 1925227) (lf 12483436602)))) (node (node (node (node (lf 1597575) (lf 0x7302600cc018) (lf 1597575) (lf 1597575)) (lf 0x1d00b805802a414c088) (lf 6912811079) (lf 68727060930667)) (node (lf 401425) (lf 0x26007001880b8058010) (lf 5436465223) (lf 16980549813)) (node (lf 0x23405a00f0070036012) (lf 0xbe05c02dc14c096) (lf 52233044189211) (lf 3227943)) (node (lf 11476967587) (lf 16980091053) (lf 876643) (lf 15436128358))) (node (node (node (lf 188423) (lf 0x6402d0090034) (lf 188423) (lf 188423)) (lf 0xba05702b01560a2) (lf 43985364615176) (lf 0x7e03b41d40ac)) (node (lf 10403111059) (lf 3959840787) (lf 16040845519) (lf 8523726910)) (node (lf 6241624093) (lf 12416639129) (lf 68725718605853) (lf 3178821)) (node (lf 99517145063587) (lf 17114325179) (lf 7248560196) (lf 12080021511))) (node (node (node (lf 368657) (lf 0x6d02e80b403a) (lf 368657) (lf 368657)) (lf 15906218155) (lf 0x6783341960c3) (lf 69826438324271)) (node (lf 12147990677) (lf 0x3c01c00d4064014) (lf 6107586579) (lf 3293443)) (node (lf 4228112407) (lf 0x5f82f417609b) (lf 16980353181) (lf 3342685)) (node (lf 0x4980cc036017009c044006) (lf 12685090993) (lf 0x74839c18e0a7) (lf 16912449543))) (node (node (node (lf 253959) (lf 0x7f03680fc05a) (lf 253959) (lf 253959)) (lf 7449600047) (lf 5436448837) (lf 62129789829200)) (node (lf 1253401) (lf 34638441930775) (lf 0xf406e0348188094) (lf 3293455)) (node (lf 10805829785) (lf 68723570810925) (lf 0x7f837c1b60cf) (lf 1089553)) (node (lf 0x700300148098048008) (lf 13624713411) (lf 0x6e03601ac0c404a) (lf 14630920282)))) (node (node (node (node (lf 0xc2051024810c084) (lf 0x7f02600fc018) (lf 0xc2051024810c084) (lf 0xc2051024810c084)) (lf 58827831894059) (lf 0x73832418e0c3) (lf 68726792478765)) (node (lf 1450129) (lf 11879702697) (lf 6375989319) (lf 8389492828)) (node (lf 0x6d827c136093) (lf 3825655861) (lf 0x5e02e016c0a401a) (lf 3309867)) (node (lf 12013854883) (lf 34638576148527) (lf 6913024067) (lf 1089648))) (node (node (node (lf 1237127) (lf 12080513076) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 0x7483641920c5) (lf 62129856929895)) (node (lf 1220629) (lf 12148170915) (lf 0x2a00510270130090010) (lf 0x7f83bc1be0bf)) (node (lf 14832345243) (lf 0x5c82d4152099) (lf 1810651) (lf 3227975)) (node (lf 0xb40540294144084) (lf 17114325167) (lf 7248314404) (lf 12482723847))) (node (node (node (lf 0x21804c0160070020004) (lf 0x7e02e80f803a) (lf 0x21804c0160070020004) (lf 0x21804c0160070020004)) (lf 12684992677) (lf 0x75836c19a0cb) (lf 0x5b80fc07003781a809c02e)) (node (lf 1677910035) (lf 0x5e82d4166095) (lf 14698569923) (lf 3178761)) (node (lf 10805829787) (lf 0x5f82ec15609b) (lf 6376087631) (lf 3285391)) (node (lf 0x7382bc1520a7) (lf 0x5f02f01700b0) (lf 0xe8073838818c0a6) (lf 10201735192))) (node (node (node (lf 1433745) (lf 0x7f03980fc066) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 7315628109) (lf 811091)) (node (lf 0x38010006402c008) (lf 34638307581975) (lf 5570617367) (lf 3277077)) (node (lf 1319069) (lf 12685107381) (lf 14967087265) (lf 11274616837)) (node (lf 0x3801800a4048008) (lf 0x1c40d206503181880c3) (lf 0x7783b41d60cb) (lf 15704662122))))) (node (node (node (node (node (lf 548899) (lf 17046683665) (lf 548899) (lf 548899)) (lf 0x7482c41520a5) (lf 13490495683) (lf 0xee07603ac1c40ca)) (node (node (lf 1433759) (lf 17046683760) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 15906480331) (lf 2007251)) (node (lf 0x1b00b804c8258128088) (lf 0x3e01b80c804c016) (lf 6308806678) (lf 3211553)) (node (lf 3422855203) (lf 0x5e82ec16a09d) (lf 0xde06e03601a00a0) (lf 12214902838))) (node (node (node (lf 565253) (lf 0x7302a00cc028) (lf 565253) (lf 565253)) (lf 0x5d82b41560a3) (lf 1646665) (lf 68727060930605)) (node (lf 5570207763) (lf 3959857203) (lf 14966989007) (lf 0x7e83d01d80bc)) (node (lf 4093878299) (lf 3825639465) (lf 0xde06e036c1a40ca) (lf 3178813)) (node (lf 2751766563) (lf 69823216672815) (lf 15504007363) (lf 1187847))) (node (node (node (lf 0x420050018008002400c004) (lf 0x6d02d80b4036) (lf 0x420050018008002400c004) (lf 0x420050018008002400c004)) (lf 7315267629) (lf 1663051) (lf 62129856897071)) (node (lf 10268876947) (lf 12550824099) (lf 14027432137) (lf 0x7f83b81bc0be)) (node (lf 1302559) (lf 34638710399003) (lf 14832853149) (lf 3178833)) (node (lf 56627600613411) (lf 0x7f82fc1760af) (lf 60480052543526) (lf 14630838362))) (node (node (node (lf 1417373) (lf 13422690376) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 0xda06703301960c2) (lf 0x7f83bc1d60cf)) (node (lf 3691241495) (lf 0x1e80bc05c02d41640a4) (lf 16443482309) (lf 3260685)) (node (lf 12819095703) (lf 0xbe05d82c815409a) (lf 8523604047) (lf 3219847)) (node (lf 0x7382dc15e0a7) (lf 4765294659) (lf 15638249640) (lf 12214255633)))) (node (node (node (node (lf 1597573) (lf 0x5b026006c018) (lf 1597573) (lf 1597573)) (lf 0x1d00b805802a414c0a4) (lf 1630279) (lf 0xee07583881940aa)) (node (lf 1187857) (lf 62125695688745) (lf 15906611405) (lf 1728691)) (node (lf 50031738724379) (lf 0xbe05c02dc1640a6) (lf 14564270233) (lf 3227941)) (node (lf 6644097059) (lf 12685058221) (lf 0x6e03601a00a0) (lf 14630469637))) (node (node (node (lf 1613957) (lf 0x7f02a00fc028) (lf 1613957) (lf 1613957)) (lf 0x7582bc1560a3) (lf 0x500248118088008) (lf 0x7e83b41d60cd)) (node (lf 0xa403200d0058028013) (lf 3691405347) (lf 16040714443) (lf 2089087)) (node (lf 6241394717) (lf 0x5c82dc16a0a9) (lf 0xde06d834819409a) (lf 3162431)) (node (lf 3557105701) (lf 12819325111) (lf 0xea073038c1840a2) (lf 10201653272))) (node (node (node (lf 0x190098048022410c084) (lf 0x7e02d80f8036) (lf 0x190098048022410c084) (lf 0x190098048022410c084)) (lf 11879686315) (lf 0x29405a0270130096042) (lf 61030076833871)) (node (lf 99516339658901) (lf 33538661834789) (lf 680003) (lf 3219847)) (node (lf 2080595991) (lf 0x3e01e00ec06401a) (lf 2072797) (lf 3195229)) (node (lf 56628540203047) (lf 0x1fc0bf05d02d815c09e) (lf 0x74839c1c60a7) (lf 15704580202))) (node (node (node (lf 253969) (lf 0x7503680d405a) (lf 253969) (lf 253969)) (lf 7449468971) (lf 5167996997) (lf 0xef075039819c0ae)) (node (lf 0x5b827c12e093) (lf 0x1e80bc05c02d4148094) (lf 0xdc06c0348188094) (lf 3211535)) (node (lf 1318945) (lf 68723570860085) (lf 14967070879) (lf 1106053)) (node (lf 26940786663461) (lf 6644359235) (lf 61030211084331) (lf 13422362641)))) (node (node (node (node (lf 1335443) (lf 0x7502600d4018) (lf 1335443) (lf 1335443)) (lf 0x1d00b805802a4148088) (lf 6912794691) (lf 8389501035)) (node (lf 663569) (lf 0x26007001880b0050010) (lf 6376005711) (lf 2007221)) (node (lf 0x6d8274136093) (lf 0xbe05b82c814c096) (lf 51133398278219) (lf 3309863)) (node (lf 12013838499) (lf 16980091037) (lf 811075) (lf 15704342533))) (node (node (node (lf 319495) (lf 0x6d02d00b4034) (lf 319495) (lf 319495)) (lf 0xea05702b01560a2) (lf 0x68832418e0c5) (lf 0x7683a81980ac)) (node (lf 14161207443) (lf 0x4c807403601a00cc044012) (lf 1712209) (lf 8523595838)) (node (lf 10805813403) (lf 0x5c82dc152099) (lf 0x15c02e816809801c) (lf 3195205)) (node (lf 99517413499043) (lf 12819292335) (lf 7248560164) (lf 12080701492))) (node (node (node (lf 630801) (lf 0x7302e80cc03a) (lf 630801) (lf 630801)) (lf 11879686309) (lf 0x6d833c19a0cb) (lf 69826438291535)) (node (lf 0x16809c04c0254124084) (lf 0x3801a80c8048014) (lf 1794259) (lf 3318163)) (node (lf 6375596055) (lf 0x5e82ec1660ab) (lf 16980353229) (lf 3318163)) (node (lf 0x5b82a414e0a3) (lf 12685090977) (lf 0x77839c18e0a7) (lf 16912539772))) (node (node (node (lf 647175) (lf 0x7503980d4066) (lf 647175) (lf 647175)) (lf 11879702699) (lf 6241787981) (lf 62129789829168)) (node (lf 0x2000c8058028008) (lf 34638307680295) (lf 0xf406e0360188094) (lf 3326223)) (node (lf 10805829785) (lf 68723570810909) (lf 0x7f837c1b609f) (lf 1187973)) (node (lf 0x3801800a404c024) (lf 15235326147) (lf 0x6e03601ac0c402a) (lf 15435874321)))) (node (node (node (node (lf 1089541) (lf 98967321215016) (lf 1089541) (lf 1089541)) (lf 0x25403a01700b0056022) (lf 0x73833c1920c7) (lf 8389533805)) (node (lf 1712273) (lf 11879686313) (lf 7449731143) (lf 8389492796)) (node (lf 0x6d82ec13e09b) (lf 31339772715033) (lf 0x5e02e016c09401a) (lf 3178801)) (node (lf 15235113123) (lf 34638576148511) (lf 6913024035) (lf 16912449541))) (node (node (node (lf 1368199) (lf 0x7e02d00f8034) (lf 1368199) (lf 1368199)) (lf 3020251173) (lf 0x74832418a089) (lf 69826572574827)) (node (lf 29138736029715) (lf 12148170899) (lf 0x2a00700288138098010) (lf 17114710238)) (node (lf 14832378013) (lf 12416524441) (lf 14832853197) (lf 3162443)) (node (lf 0xb40560294144084) (lf 17114325151) (lf 1892455) (lf 12483354682))) (node (node (node (lf 1679505) (lf 0x7f02e80fc03a) (lf 1679505) (lf 1679505)) (lf 15906218149) (lf 0x6d833c1960c3) (lf 0x5b80fc06f035019809c02e)) (node (lf 30238650343447) (lf 99517816152213) (lf 14698569875) (lf 3227913)) (node (lf 12819112095) (lf 0xbe05e02ec1640aa) (lf 8523604059) (lf 3309935)) (node (lf 0x7382dc1520a7) (lf 0x5f02f01700a0) (lf 0xee074039c18c0a6) (lf 11274616849))) (node (node (node (lf 1695889) (lf 15704391786) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 0xd805c0280134094044) (lf 811059)) (node (lf 0x380100064028008) (lf 0x3e01c00dc064026) (lf 6375923735) (lf 3277079)) (node (lf 1319065) (lf 12685107373) (lf 14967054545) (lf 11275378728)) (node (lf 97318121824421) (lf 1613893) (lf 0x7783b41d60ab) (lf 917521))))) (node (node (node (node (node (lf 0x204042011004800c004) (lf 17046839422) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 0x7482e41520a5) (lf 13758931139) (lf 0xee07603ac1c40aa)) (node (node (lf 1695903) (lf 0x7f03f00fc07c) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 15906513101) (lf 2007219)) (node (lf 0x1b00b8050026412c088) (lf 0x5f82e416e097) (lf 51682550005782) (lf 3277089)) (node (lf 6644080675) (lf 0x7e82f41760b5) (lf 0x6f03701b00a0) (lf 12482723845))) (node (node (node (lf 1122437) (lf 0x7502a00d4028) (lf 1122437) (lf 1122437)) (lf 0x7582b41560a3) (lf 44535120453701) (lf 8389501005)) (node (lf 1812127763) (lf 3557187619) (lf 16040730831) (lf 0x7e83d01b80bc)) (node (lf 6241361947) (lf 3825639449) (lf 0xde06e036c1a409a) (lf 3195197)) (node (lf 3557072931) (lf 69823216672799) (lf 15504007331) (lf 1105937))) (node (node (node (lf 0x420090018008002400c004) (lf 0x7302d80cc036) (lf 0x420090018008002400c004) (lf 0x420090018008002400c004)) (lf 4094009381) (lf 58829979623499) (lf 69826572574799)) (node (lf 99516339626131) (lf 12550824083) (lf 0xd10670330190090) (lf 3162371)) (node (lf 2214846487) (lf 33539064487979) (lf 0x7e83741b60cd) (lf 3211601)) (node (lf 56628003282983) (lf 0x7f82fc17609f) (lf 56631426072614) (lf 15435874311))) (node (node (node (lf 1679517) (lf 0x7e03200f8048) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 0xea06703301960c2) (lf 0x7f83bc1d60af)) (node (lf 0x45806c01e00c005c024006) (lf 0x1e80bc05c02d4164094) (lf 14832672917) (lf 3293453)) (node (lf 14966579351) (lf 1548349) (lf 8523603999) (lf 57349)) (node (lf 0x1cc0ae054029c144086) (lf 5033730115) (lf 0x7483981900a8) (lf 12215001142)))) (node (node (node (node (lf 1204359) (lf 0x5d0260074018) (lf 1204359) (lf 1204359)) (lf 0x1d00b00548298148088) (lf 4899528771) (lf 1941613)) (node (lf 139273) (lf 62125695672361) (lf 0x1d80dc06803341940c4) (lf 0x7a03881a40b2)) (node (lf 50031738707987) (lf 0xbe05c02dc164096) (lf 14564270233) (lf 3162407)) (node (lf 3422904355) (lf 12685058205) (lf 1859683) (lf 14630821978))) (node (node (node (lf 1105927) (lf 0x5b02d006c034) (lf 1105927) (lf 1105927)) (lf 0x7582ec15e0ab) (lf 40136872591368) (lf 0x7e83b41d60ad)) (node (lf 10134659219) (lf 3691405331) (lf 14966972615) (lf 69826438225983)) (node (lf 4093878293) (lf 0x5c82dc16a099) (lf 1810525) (lf 3277119)) (node (lf 3557138469) (lf 12819325103) (lf 7315677221) (lf 11274616839))) (node (node (node (lf 0x1900a8048022410c084) (lf 0x7f02d80fc036) (lf 0x1900a8048022410c084) (lf 0x1900a8048022410c084)) (lf 11611234469) (lf 0x29406a0270130096042) (lf 61030076833839)) (node (lf 10537345173) (lf 33538930286629) (lf 679955) (lf 3227907)) (node (lf 4228112411) (lf 0x3c01d80c805401a) (lf 1810589) (lf 3244381)) (node (lf 0x49806c02e014009c044006) (lf 12819341489) (lf 0x7783a41ce0c7) (lf 917511))) (node (node (node (lf 385041) (lf 14630649946) (lf 385041) (lf 385041)) (lf 4228243495) (lf 6241755211) (lf 0xfe07783a819c0ae)) (node (lf 0x9e04c025c124086) (lf 1499191) (lf 0xf406e03601a4094) (lf 3244303)) (node (lf 0x1200108078038010) (lf 68723570860077) (lf 17114587343) (lf 139269)) (node (lf 22542605918217) (lf 6644392003) (lf 59930565173323) (lf 13422960712)))) (node (node (node (node (lf 1597587) (lf 10201464856) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 6912860231) (lf 7315742765)) (node (lf 1187977) (lf 97318524526761) (lf 7449747535) (lf 2072701)) (node (lf 0x6d82ec13a09b) (lf 1515577) (lf 51133398278171) (lf 3162411)) (node (lf 15235063971) (lf 0x1f80bd05d02d015809c) (lf 811043) (lf 15704563818))) (node (node (node (lf 581639) (lf 0x7302d00cc034) (lf 581639) (lf 581639)) (lf 0xea05d02b81580ab) (lf 0x74832418e0c5) (lf 0x7e03b41980ac)) (node (lf 12013756563) (lf 12282405043) (lf 62127843434569) (lf 69826371108926)) (node (lf 10537361557) (lf 12416622761) (lf 0x15c03e01740b401c) (lf 3227973)) (node (lf 99517413531813) (lf 12819292319) (lf 6577225764) (lf 12214255623))) (node (node (node (lf 237573) (lf 0x7502e80d403a) (lf 237573) (lf 237573)) (lf 12685025453) (lf 0x75833c19a0cb) (lf 69826438291503)) (node (lf 1237015) (lf 0x3c01a80c8048014) (lf 1728707) (lf 3326211)) (node (lf 6375858207) (lf 0x5e82ec15609b) (lf 16980353181) (lf 3195245)) (node (lf 0x7382a414e0a3) (lf 12685025441) (lf 0xee074039c1c40c6) (lf 17046757502))) (node (node (node (lf 0x21c04e0170078020006) (lf 15435956326) (lf 0x21c04e0170078020006) (lf 0x21c04e0170078020006)) (lf 11879702695) (lf 6241755205) (lf 62129789599792)) (node (lf 0x38010006402c014) (lf 34638307680279) (lf 6376022087) (lf 3178773)) (node (lf 1319071) (lf 0x27803d01d00d005801c) (lf 0xfe06f836819c09e) (lf 10200743941)) (node (lf 0x380148098048008) (lf 13624729795) (lf 0x6e03601ac09402a) (lf 15436226662)))) (node (node (node (node (lf 73733) (lf 0x5b02a006c028) (lf 73733) (lf 73733)) (lf 0x25406a01700b0056022) (lf 0x73833c18e0c3) (lf 7584194637)) (node (lf 1204243) (lf 0xb105702b0150090) (lf 7449862223) (lf 8389361724)) (node (lf 0x6d82ec136093) (lf 3825655849) (lf 0x5c02d814809401a) (lf 3211569)) (node (lf 0x1c40b205502981480a3) (lf 69823216705591) (lf 7181459523) (lf 16912523388))) (node (node (node (lf 1630343) (lf 0x7f02d00fc034) (lf 1630343) (lf 1630343)) (lf 7315234859) (lf 0x1b00d00648318188088) (lf 62129856929839)) (node (lf 29139004497941) (lf 12550856883) (lf 0x68833c19a0c9) (lf 17114710206)) (node (lf 12684861589) (lf 0xb905b02d0150098) (lf 16980353243) (lf 3195211)) (node (lf 0xb405602a014a084) (lf 0x5f82ec16e0af) (lf 61029808365639) (lf 13422362631))) (node (node (node (lf 1286277) (lf 0x6d03200b4048) (lf 1286277) (lf 1286277)) (lf 15906349229) (lf 0x75833c1960c3) (lf 0x7f83bc1d60e7)) (node (lf 2080579607) (lf 0x5e82e416a0a5) (lf 16443482329) (lf 3178765)) (node (lf 10671579287) (lf 0xbe05e02ec16409a) (lf 6376087583) (lf 3342703)) (node (lf 0x5b82bc14e0a3) (lf 0x5f02f01600a0) (lf 0xee073838818c0a6) (lf 11275477032))) (node (node (node (lf 1302663) (lf 0x7e03a80f806a) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 14027432139) (lf 679987)) (node (lf 0x1700a004c8258128088) (lf 0x3e01c00dc064016) (lf 6308905030) (lf 3162395)) (node (lf 1335331) (lf 12685107357) (lf 14967054497) (lf 12080021509)) (node (lf 0x7482a414e0a5) (lf 4899512387) (lf 0x7683ac1c60cb) (lf 1187952))))) (node (node (node (node (node (lf 1204357) (lf 92369177608216) (lf 1204357) (lf 1204357)) (lf 0x7482c4152089) (lf 13758963909) (lf 0xee07603ac1940aa)) (node (lf 1695919) (lf 0x1dc0be05802bc1540a6) (lf 14832738501) (lf 1859795)) (node (lf 0x1b00b80500264128088) (lf 0x5f82dc166097) (lf 1777865) (lf 3178789)) (node (lf 2886000675) (lf 0x7e82f41760ad) (lf 0x6f03701a00a0) (lf 12483338298))) (node (node (node (lf 1220741) (lf 11275206696) (lf 1220741) (lf 1220741)) (lf 0x7582ec15a0ab) (lf 40136939708425) (lf 8389500973)) (node (lf 5570224147) (lf 3557187603) (lf 13893198023) (lf 0x7e83b01b80bc)) (node (lf 2214830101) (lf 3825541145) (lf 0xde06e036c19409a) (lf 3277117)) (node (lf 29140078370853) (lf 0x27c03f01d00d805c01e) (lf 15772442819) (lf 1187975))) (node (node (node (lf 0x6482a4132089) (lf 0x7502d80d4036) (lf 0x6482a4132089) (lf 0x6482a4132089)) (lf 7315234853) (lf 58829979639883) (lf 69826572574767)) (node (lf 10537312403) (lf 1482805) (lf 1728595) (lf 3187075)) (node (lf 4228128799) (lf 34638576115755) (lf 0x7e83741b609d) (lf 3342673)) (node (lf 56628540153895) (lf 0x7f82fc16e0af) (lf 60480052314150) (lf 15436144742))) (node (node (node (lf 1679533) (lf 0x7f03200fc048) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 0xea06d03381980cb) (lf 0x7f83bc1ce0cf)) (node (lf 0x5b826412e093) (lf 0x1e80b805a82c8148094) (lf 16443285653) (lf 3326221)) (node (lf 14966841503) (lf 33539064504365) (lf 14967070927) (lf 1105925)) (node (lf 0x1cc0b6057029c144086) (lf 5570601027) (lf 15638003880) (lf 12482723857)))) (node (node (node (node (lf 1335431) (lf 0x6d02600b4018) (lf 1335431) (lf 1335431)) (lf 0x1d00b80548298148088) (lf 5302198343) (lf 7584194667)) (node (lf 270353) (lf 0x26003101700b0050010) (lf 1695823) (lf 2072821)) (node (lf 0x23403a00f0070036012) (lf 0xb805b82c814c096) (lf 1794139) (lf 3211559)) (node (lf 11208532131) (lf 16980091061) (lf 843875) (lf 15435874309))) (node (node (node (lf 73735) (lf 0x5d02d0074034) (lf 73735) (lf 73735)) (lf 0x7582ec1560a3) (lf 43985364631560) (lf 0x7e03b41d40cc)) (node (lf 10403094675) (lf 3959840803) (lf 16040714439) (lf 8523726942)) (node (lf 6241361941) (lf 12416639145) (lf 68725718605901) (lf 3350935)) (node (lf 0x49006802c0140094044004) (lf 12819325087) (lf 7315431461) (lf 11275395112))) (node (node (node (lf 237585) (lf 0x6402e809003a) (lf 237585) (lf 237585)) (lf 12684992683) (lf 0x29406a02d0138096042) (lf 69826438324303)) (node (lf 12147957909) (lf 0x3c01c00d4064024) (lf 6107586627) (lf 3260675)) (node (lf 6375596059) (lf 0x3e01d80c805401a) (lf 16980353229) (lf 3277149)) (node (lf 0x4980cc02e014009c044006) (lf 12819308705) (lf 0x7783a41ce0a7) (lf 1106032))) (node (node (node (lf 647185) (lf 0x7e03680f805a) (lf 647185) (lf 647185)) (lf 7449468967) (lf 7315497035) (lf 0xfe077839819c0ae)) (node (lf 0xb604f025c124086) (lf 34638441930791) (lf 0xf406c0348188094) (lf 3260687)) (node (lf 10805829789) (lf 68723570860061) (lf 17114587295) (lf 1187845)) (node (lf 26940786647049) (lf 13356277955) (lf 59930565173291) (lf 14630469649)))) (node (node (node (node (lf 1597603) (lf 0x7e02600f8018) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 0x5180cc04e024011c084006) (lf 68726792478797)) (node (lf 1319057) (lf 11879702701) (lf 6375989323) (lf 68726792364093)) (node (lf 0x5d827c136093) (lf 31339772813337) (lf 0x5e02e016c0a404a) (lf 3195179)) (node (lf 11476983971) (lf 1564735) (lf 7181492323) (lf 917509))) (node (node (node (lf 1122439) (lf 0x7502d00d4034) (lf 1122439) (lf 1122439)) (lf 0xea05d02b01560a2) (lf 0x7483441920c5) (lf 1957999)) (node (lf 0x1a40b204d0258128093) (lf 12550840499) (lf 62127843418185) (lf 69826371108926)) (node (lf 12684861595) (lf 12416622745) (lf 0x15c03e017409801c) (lf 3342661)) (node (lf 0xac0540294144084) (lf 17114325175) (lf 59380205125668) (lf 12214919222))) (node (node (node (lf 630829) (lf 12483166266) (lf 630829) (lf 630829)) (lf 15906250925) (lf 0x6d83341960c3) (lf 0x5b80e006f035019809c02e)) (node (lf 30238247673875) (lf 0x3c01c00d4048014) (lf 1728659) (lf 3350935)) (node (lf 0xbc03e010007c034016) (lf 0x5f82ec1660ab) (lf 1826911) (lf 3244399)) (node (lf 0x5b82bc1520a7) (lf 0xbe05e02e01600a0) (lf 0xee074039c1c40a6) (lf 10200743953))) (node (node (node (lf 1302673) (lf 0x7e03980f8066) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 7315497029) (lf 62129655382064)) (node (lf 0x3800c8058028008) (lf 30239992635415) (lf 6376022039) (lf 3227925)) (node (lf 10805813401) (lf 0x27807c01e80e805801c) (lf 14967087313) (lf 10201636888)) (node (lf 0x3801800a404c008) (lf 14161600707) (lf 0x6c035818809402a) (lf 15704342545)))) (node (node (node (node (lf 172037) (lf 0x5d02a0074028) (lf 172037) (lf 172037)) (lf 0x5d82bc15a0ab) (lf 0xce064031c184086) (lf 7584194605)) (node (lf 1543675923) (lf 1466419) (lf 14027448523) (lf 68726725247036)) (node (lf 0xba04f0270136092) (lf 3825655833) (lf 0x5e02d814809401a) (lf 3309873)) (node (lf 1351717) (lf 69823216705583) (lf 7181459491) (lf 17046683653))) (node (node (node (lf 1122313) (lf 0x5d02d8074036) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 0x1d00d80648318188088) (lf 69826572574823)) (node (lf 0x22801c00c0054024004) (lf 12282388643) (lf 14027448525) (lf 17114579134)) (node (lf 14832607389) (lf 1531963) (lf 14832853197) (lf 3244363)) (node (lf 1368103) (lf 0x5f82ec16e09f) (lf 56631493189671) (lf 13422878792))) (node (node (node (lf 1417349) (lf 0x7303200cc048) (lf 1417349) (lf 1417349)) (lf 0x1d80bc05802b41540a4) (lf 0x75836c19e0cb) (lf 0x7783ac1ce0cf)) (node (lf 3691192343) (lf 0x5e82e416a095) (lf 16443449541) (lf 3195149)) (node (lf 12819095707) (lf 0xbe05e02ec15409a) (lf 69825364451407) (lf 3252619)) (node (lf 0x7382bc14e0a3) (lf 0x5f02e01600a0) (lf 0x74839c1920a9) (lf 12080021521))) (node (node (node (lf 1433735) (lf 0x7f03a80fc06a) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 13758980293) (lf 6577340466)) (node (lf 0x1b00a004c8258128088) (lf 0x3801b80c804c016) (lf 6308904982) (lf 3195163)) (node (lf 2617548835) (lf 16980091067) (lf 14832771233) (lf 12080685108)) (node (lf 97318121824393) (lf 5167980613) (lf 0x7783ac1c60cb) (lf 16912449553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x221e08f800700d1 0x412444c1db0bb1 0xfc4301488b8666 0x1bac03a488d87e6) (w 0x1b243b186ea911f 0x72c448c00500ea 0x116c1fc48938392 0x225e1ce86b0912b)) (q (w 0xd72444c6891111 0x1aa244cc2b706f2 0x15c4291489b8d1e 0x18ac034489d88be) (w 0x10442e0489f8c5a 0x1ba43b087429143 0x22963b086dc9147 0x229e00280590d8a))) (q (q (w 0x170a454c6c50009 0x1b2c36f48ab8c72 0x1bac456c0590dbf 0x22be3b187028dd7) (w 0x1a2458c2810339 0x1814305825d0906 0x22d62a280689167 0xbf245bc5a10d19)) (q (w 0x47429248b981be 0x38c07088929177 0x22fe24186a0917b 0x2306241825100d1) (w 0x17c2461c2850111 0x17ca462c5910c26 0x182a463c5910c1e 0x12bc46148c9845e)))) (q (q (q (w 0x1cec3b087309187 0x1b242c980048e63 0x120445f48cb8d96 0x23362c785b2917f) (w 0x233e151836b059d 0xca4468c38f07c1 0x235620a84fc91a7 0x1ce22acc4c90ab2)) (q (w 0xb4a39cc6ed0ebe 0xa8c46bc021003e 0x236e14f867e91b3 0x16d2388c75f0e21) (w 0x18fc35848dd8b1e 0xad4195830e91bf 0x238e1c8806891c3 0x1492472c65500e9))) (q (q (w 0x154403448e78a72 0x23ae26988e691d3 0x1acc358849d11c9 0x7d2472c76d0eca) (w 0x1de4476c021003a 0xad4194830c91df 0x23ce1d8889891e3 0x1de247ac5570d65)) (q (w 0x101427448f783ea 0x23ee22f852a91f3 0xc32477c32b11dd 0x7c43bc48fd857a) (w 0xe3c19483da83e3 0x240632286ae91ff 0x240e27e849b0d5d 0x2332482c37f06b9))))) (q (q (q (q (w 0xaf448249078c36 0x1bfe3b186fe920b 0x2426359849d0d61 0x13a237ec7610df9) (w 0x1254357490b880e 0x243e1408088921b 0x1aea488c1db11c1 0x76c2eb49138cce)) (q (w 0x23f61d588fc922b 0x245e2c7863f0b85 0x170248cc58f0b89 0x247631f891b8b1e) (w 0x237248fc3b711e1 0x24863c780230042 0x1a92491c6530d5d 0xa841694925871e))) (q (q (w 0x24a630d8698924f 0x1bca495c6890c09 0xb8a36bc0750dae 0x23ba379c2b706f2) (w 0xe5c189830d037e 0x2432472c2b511ca 0x76c49048ef8926 0x8400f8926921b)) (q (w 0x1de40df88ec924f 0x23f41d5832f0626 0x23641698785053e 0x23b630d869a91b3) (w 0x7c2450c5971141 0x1d43c7826703b6 0x1c0436386e911ca 0x1ac40df856302da)))) (q (q (q (w 0xca41cb830f0d66 0x743b282b511e2 0x15602a876d0042 0x3ec02a88d90ef9) (w 0x156010801f003a 0x1c920f8c8af0e95 0x6fc47b47018ec6 0xa7c1868313065e)) (q (w 0x8400f801d05a6 0x1e7c1db88f10efa 0x1e0406e80d500aa 0x1d64396405581be) (w 0x1d41d387258dde 0x1df448688e0874f 0x15419383250ef2 0x15606a80df0f02))) (q (q (w 0x1772396c1bf061d 0x18dc357476d837e 0x23660bd8104915f 0x249a470c29b0425) (w 0x142408048e58632 0x106c2ea48f7819e 0x249e1c782e4921b 0x1afa46cc33b11b1)) (q (w 0x151c45a492d876e 0x22d602080fa8a8f 0x238a497c32f0615 0x134c29248e38726) (w 0x1cee3b0873a9263 0x24ce297853100b1 0x195c37887530eb5 0x184434c493580ea)))))) (q (q (q (q (q (w 0x24e61db83de926f 0x184c34c493b8fca 0x24fe20884fc927b 0x25061cb836507b9) (w 0x26404b86b30d36 0x22a636388a89287 0x24cc27f86dd01b2 0x20142b487f10992)) (q (w 0xff40d281ad1286 0x184c2d885b30d32 0x1f843ec87ed0b22 0x22c34985090a0e) (w 0x1fe440087a30ede 0x26c04b85870aae 0x9ac10d44dd89ba 0x24ce28387ec84d7))) (q (q (w 0x137236ec6dd00b1 0xcd43f044dd8d1e 0x251619787e49287 0xb424a3c3b70d79) (w 0xc6449d4949817a 0xbf249dc099012e 0x1c74147494b8542 0x10024a6c2630116)) (q (w 0x10944a686cb0e66 0x19c433983e308e2 0x7a43b785c30b82 0x18e42d88673047e) (w 0x1fe42c887fd0c1e 0x1bd637a80c08d97 0x37c17f82a11285 0x250e18a85090fb2)))) (q (q (q (w 0xf942f8826b0bed 0x1b1c3628715000a 0xaa415681af0e0e 0x37c28041838306) (w 0x84c0df894284d7 0x67c04c8095041a 0x73c36987128e2b 0xbf4002826d0da2)) (q (w 0x1e8c3b7867d099a 0x164452870c8da7 0x8fc1338127039e 0x19dc33880f701f2) (w 0x1b4c2808425084e 0x1e8c3b7808b02fe 0x8fc33b442781be 0xa842808183084a))) (q (q (w 0x37c21382ff0cfa 0xff428487d9063e 0x1c542ef87ed07fe 0x7a42c887a30ede) (w 0x1d20c1c5af0fea 0x1d8c36444258dd6 0x76c1978208884f 0x2543fe81830fca)) (q (w 0x1fd40cf87f90132 0x183c2d841838d96 0x1ff4364c5910b5f 0x19fa0c1c1830ff2) (w 0x184c34d46cb8552 0x1f92375c8010da7 0xe3c17447158652 0x14b41fd84f0914b))))) (q (q (q (q (w 0x1bae37587f89287 0x3f415d82b501dd 0x1dc3d380cf05ce 0x1baa07ec097012a) (w 0x1f740d587e1071e 0x1f82375c3650306 0x7b407b494d871e 0x2e43f280df05fe)) (q (w 0xb8c175829f056a 0x3f43ec83270dd6 0x6ac3f0819f09ba 0x24ca07ec1830fba) (w 0x1bae18a80f70082 0x10b24a7c4cb1151 0x16c24a8c3fd081a 0x37c38a495387fe))) (q (q (w 0x6ac3f080b90dd6 0x1c560c187dd01fa 0x3e436381270de9 0x1437581ed0d8a) (w 0x132c26680df05fe 0xa7c15a88db0fca 0x1e8c3b7871505d2 0x67c3fc859109ba)) (q (w 0xc540d587e10346 0x7b60c187dd01fa 0x1f840f683370fb1 0x60c3ee80fd0356) (w 0x1a7c263894283db 0x1fa430986cb0b62 0xe3c1bc87e51002 0x7b41b282df0652)))) (q (q (q (w 0x1f740d587e101fa 0x1fe42c884dd0306 0x60e32485c281fb 0x17020f6c37f0fd1) (w 0x16442d942df8c92 0xb5a362c7f90d3f 0x1b12363c7e1064a 0x3f436346cb81fa)) (q (w 0x20041c783650172 0x1b1e3fc86cb0c26 0x1fe430986a31001 0x137626e86c70c1a) (w 0x1b12363c1e10bb9 0x1f6226ec0fd09ba 0x137626e86c58a12 0x161a375c63b0d5d))) (q (q (w 0x14b42c346f58ad2 0x41406a84fe8e2b 0x255606f84fe9287 0x1a724abc1ab05a5) (w 0x7242e1495986ca 0x25c469495b8b1e 0xc5446848d38132 0x170a468c099012e)) (q (w 0x1ce403a495d838e 0x257e0d588cc8e73 0xd6a4b0c3970d79 0x16a44644963857a) (w 0x259631f86ae9193 0x41a4b3c39707bd 0x24a43fe4969819e 0x25b61b5869c92d7))))))) (q (q (q (q (q (q (w 0x14b42a5896b1001 0x25be264895492d7 0x16c24b8c52d0d39 0x192435749738c36) (w 0x24ec46887e092eb 0x234c3f048d1862a 0x234e18f83250fca 0x1d249dc4110a01)) (q (w 0xbe42e346ed8dda 0x25de307869e85f3 0x19743fe87f901fa 0x25ee208891a92f3) (w 0x180a4bec6370d61 0xe5c358497f8c6e 0x260e32e86ba9303 0xd8a05ac0b5023d))) (q (q (w 0x186c33849858c02 0x262606482e4930f 0x25ca27dc4fb085d 0xf04189498b8b1e) (w 0x263e15182ce931b 0x39437787590df5 0xac278499180ea 0xfc42324993804e)) (q (w 0x1ba63b086e8932b 0x265e2c7859110e5 0x20fa4ccc37f0d49 0x1af24cdc2a30542) (w 0xec487499d8772 0xed4074830c921f 0x26863088670933f 0x23a24d1c49109f9)))) (q (q (q (w 0x159435948e98a9e 0x104428149a5874a 0x4dc45f8068934f 0x26a6498852304ba) (w 0x26ae03280630c65 0x26b6154839d0695 0x10024d7c1db0615 0x26c62d985b90b26)) (q (w 0x18be31780670c61 0xd8c1ad81371165 0x22ce2c785c28c63 0x1a6a4d9c6790a01) (w 0x26cc2e049b586ca 0x26de117835a9367 0xea2451c8a300e9 0x190432180750e4a))) (q (q (w 0x26e626185828e4b 0xd6a4ddc65d0d85 0x102c2ea49bd849a 0x6640cb835a937f) (w 0x125624a86768333 0x1a8a4e0c1910375 0x1d8c39949c386fe 0x271605c82d08e67)) (q (w 0x8b41ad49c786ca 0x99413182fa9393 0x1cd63af87349397 0x1c72495c92b06b5) (w 0x1b7e14780590dbe 0x1a6a213c4270009 0x132427e49cd8c22 0x1d4c37249cf8ab6))))) (q (q (q (q (w 0xbbc48b46e580b2 0x4bc16842ef8d62 0x2f41b982d093a3 0x27562d085dc93a7) (w 0x275e138826f05f5 0x1b024ecc3730d39 0x10444d949db8ada 0x27762ab86be9367)) (q (w 0x1d24efc5690d7d 0x1a4435146e98dd2 0x278e097869c93c3 0xd724f2c22706b5) (w 0x4cc1ed49e782c2 0x27ae023810693d3 0x180a18bc3171171 0x27b622f85a10cbe))) (q (q (w 0x1aca4f7c4730ce1 0x117c29149f18ab6 0x27d6023810493e7 0x26524fbc2bd135d) (w 0xa40dc499588fe 0x6de01481b68373 0x10220ddc0290375 0xec0f244098056)) (q (w 0x79e01d81e683cb 0x3ba0dec0290379 0xe407640ef8072 0x230e01e88c281db) (w 0x122025c0370095 0x26414e4049806e 0x34e01380d2853b 0x132262c09b0989)))) (q (q (q (w 0xf420f404d806e 0x108601e8420883f 0x12ea4e0c24d1381 0x7402144bb8126) (w 0x11600e80448087 0x100225cc0930971 0xd420b44018046 0x74601981d0882f)) (q (w 0x73a0e6c0330399 0xc407241cf8066 0x6be01081ae81cb 0x302147c091051d) (w 0x7c05f40c1803e 0x5b6047816c817f 0xa42149c0910525 0xcc44cf42918122))) (q (q (w 0x24963488924933f 0x224a450c6391141 0xc445e48938066 0x1c9631f8724917b) (w 0x12366c6cd0009 0x1b4400246cf8d9e 0x1636a80048da3 0x16236ac6e300b1)) (q (w 0x1b9c02c46e18dc2 0x1b8e377807480b3 0xaca03ac6f100e9 0x1d8438642b38e42) (w 0x1bbe3b0872a8dcf 0x1c5a378c7630e11 0x1d8c39e47098ec6 0x1c5e3b1874a8e1b)))))) (q (q (q (q (q (w 0x1b6a390c7630ea9 0x1d7c37b46db8ebe 0x1c2e3af870a8def 0x1b3a366c75f0d99) (w 0x1d6436a46cf8eb2 0x1b8e3ac86e28dab 0x1b42395c7530e81 0x1d4c03a46d18ea6)) (q (w 0x16397800480eb 0x6202cc72f00b1 0x20400c40398072 0x1cbe3b380188103) (w 0x62016c02d0031 0xec00c4037806e 0xf601e80188077 0x6203ec07d0031))) (q (q (w 0x1e9400c407f80fe 0x1d063d380188e7b 0x623a5c7c30031 0x1ebc00c47538f76) (w 0x1d663e380188eab 0x623afc7ab0031 0x1efc00c47618f66 0x1d9e3e580188ec7)) (q (w 0x623d2c7d50031 0x1edc00c47a78fa6 0x663e780188f57 0x222006c00d0111) (w 0x44044400f801e 0x2263b580888023 0x112021c02f0085 0x2340214045805e)))) (q (q (q (w 0x11604680448087 0x122025c0250095 0x940264049804a 0x1dae01489c0809b) (w 0xb2397c01b0e5d 0x9401b402d8ed2 0x1cf63b8873c806f 0x2223a0c7730e81)) (q (w 0xeac48240898ee6 0x1d2e3c6874a8f5f 0x1d523a9c7870ea5 0x1e443ac47558ef6) (w 0x1d7e3bb875e8eb3 0x1d8a3b0c77f0ec1 0x1e543b347638f12 0x1e963d087a48ecf))) (q (q (w 0x1eaa3cec79d0f4d 0x1e6400c47a78f06 0x1eae0d488cc8033 0x1ece30182510c15) (w 0x6da3dbc46107f1 0x1eee17382e504b2 0x1efe30187b30c69 0x17143e1c4f905fd)) (q (w 0xec2ee47c78cfe 0xac27547cb807a 0x10143df47cf804e 0x33c08047d387e2) (w 0xaec26b868c8fab 0x203c06f8842920b 0x13604a804c9383 0xb9417582b9036d))))) (q (q (q (q (w 0x27e6201843c812b 0x3b24fdc4070879 0x169c34649fd82ca 0xae434649ff89aa) (w 0x9c1734a018b52 0xe743594a038052 0x186c309887a940b 0x28262c885b0940f)) (q (w 0x21fa505c6130b61 0x58408f4a0d9412 0x21243758846941f 0x184c43f4a11940a) (w 0x165c0c14a0d941a 0x108625684208307 0x284e25684a907f1 0x285630587b30461))) (q (q (w 0x177250bc0870952 0xa0c0ce4a1983be 0x1040fc4a1b84fe 0x184c4234a1d864e) (w 0xc7c18e8806943f 0x2074193880a9443 0x37c2814a219442 0x3441c682e49447)) (q (w 0x8bc3184a258d26 0x28a61108606944f 0x2072515c2a905f5 0x20b2516c81b0632) (w 0x28b6516831d0646 0x19fa517c6ff111d 0xe4c44f4a318b1e 0x43a519c6a10d4a)))) (q (q (q (w 0xa8c33f4a2f945e 0x21a432e886a946b 0x1d2a51bc58f0b22 0x1fc4008800d001e) (w 0x227c47186a29473 0x28ce51985550aa6 0x1abc24d8739082d 0x21fa20bc035073e)) (q (w 0x1ce63d088051466 0x229a51dc0a50a3d 0x164433f410d821a 0x1ce63478738947b) (w 0x109251fc6890619 0x19d2520c3a1073e 0x12bc20f4a438516 0x291e1ce82fc948b))) (q (q (w 0x2926226873b0db9 0x7e40fb817f03a1 0xd9c0d382ce83a3 0x7140e18890834f) (w 0x2936267867e9497 0x1f142124a4f8b3a 0xe843594a518fe6 0x29563478a3294a7)) (q (w 0x16d444784771159 0x296626886cc94af 0xc8c0d3c2a3034d 0x297631d889694b7) (w 0x283a52fc59b1121 0x12a44ca4a61815e 0x299644f86a294c7 0x26a635289a90d41)))))))) (q (q (q (q (q (q (q (w 0x12242948a6109e1 0x26a41c988e3117e 0x299e0d585b894c3 0x295a534c1ab131d) (w 0x6ac2c7895f0caa 0x1a941b28a6894af 0x10c6020843094d7 0x29b6008800d0075)) (q (w 0x7ca537c4c70cfd 0x7e2538c26704de 0x8c2539c08d0122 0xa241ef4a75832e) (w 0x232e2ca88ca94ef 0x20e253cc49b09f9 0x29f641b8a7b8c76 0x29fe41c863f1069))) (q (q (w 0x2982540c591106d 0x150435086a509a6 0x158c4814a618d1e 0x2a0e1918a689207) (w 0x3da542c1870699 0x7600f801d00aa 0x140c27e80a701c9 0x3960078754814f)) (q (w 0x2a1e29986d50e9d 0x442544c26503ed 0x1aca052c14b014a 0x1d82088c34b0a22) (w 0x1f840068011001e 0x1f86313869a8297 0xaa45234a8b86da 0x23bc24d842e948f)))) (q (q (q (w 0xe841cf888e951b 0x290e3238a42951f 0xdb434d823d0691 0xa8c1b48948847b) (w 0x8740c381f49293 0x2a4621787ea830f 0x2742549c8cb0cfd 0x226a54ac2a306d2)) (q (w 0x1dc1b28465113e 0xfc423f82d1010a 0x2e409a80af023e 0x13a427689310a46) (w 0x1a3c26985411326 0x4d405780d2952f 0x164c2de84169533 0x13f220bc67f09fa))) (q (q (w 0x109c265867f07d6 0x6ac0fa43eb81b2 0x14a22dec02f0066 0xe7445c4a9b82c2) (w 0x2a7e2648a30953b 0x102254dca9b0a45 0x22b2550c3ef086a 0xc861908949034e)) (q (w 0x23b2551c4c90cfd 0x188c3394aa586d6 0x132c27e4aa7851a 0x2aae296896c9553) (w 0x21e2556c28f0ced 0x10345544aaf8b1e 0x2a0e1b58a829553 0x2ac62928a9909e1))))) (q (q (q (q (w 0x1ccc45681a91361 0x2ace23f84088e67 0x70c2e14ab587e2 0x188c34d4ab78b36) (w 0x1b8255dc36d1573 0x2ec4654abd8e6a 0x6ac30e82d30b66 0xa8c560c321157f)) (q (w 0xc8c3cd87ff0fa2 0x2a3c55f8a409587 0x1ffc3e882a30ac6 0xc8c4a48a5b0f36) (w 0xd9414483d6951f 0x12cc5348abf8cea 0x156c43785390b06 0x1ab41cb83230aae))) (q (q (w 0x205c198850d02f6 0x29a6547839d1096 0xa8c2b28ac1111d 0xc8c3cd87ff0fa2) (w 0x6ac0c3834e951f 0x11429c89310212 0x223c43786db0e12 0xa8c2b2855b0dda)) (q (w 0x1ffc3e885570846 0x191c5478a5b0646 0x29a448486b10c76 0x29a62838a96830f) (w 0x68433f818b03e9 0x3e421783eb09f2 0x2524190816d096e 0x62e19182a30082)))) (q (q (q (w 0x102c1f5c5e70ba9 0x1bec43e85a1014e 0xe7c3e883a10dc6 0x1c140c588770ffe) (w 0x18fc32286e3111e 0x1bac1d0839f0c6e 0x1f443598a050d5e 0x2194440879b0ffe)) (q (w 0x19c423b8430814f 0x62e3568a41096e 0x5b425b84fb01f1 0x1b8c44787050642) (w 0x158c0c586b10c8e 0x252402081a70aca 0xc86382816c8317 0x1e6c3ff87d10315))) (q (q (w 0x2afc168418b8646 0x41c2c180b90966 0x212c19885090a72 0xa8c1cb839d0d5a) (w 0x21bc40b817b0aae 0x116426244f98ab6 0x14e4291858308be 0x18ec43e850909a6)) (q (w 0x156c43784f90d62 0x5ec2ab83231102 0x2194053818b102e 0x62e530886c814f) (w 0x13e63cc87fd0992 0xa8c19f86af082e 0x1acc21183a10ff6 0x152c53544179102)))))) (q (q (q (q (q (w 0x132451e44fb8d1e 0x13ee19184fa8df7 0x5ec1988a7703a1 0x1c445618817008a) (w 0x1914376888f0db6 0xe841cf884b0c7e 0x1acc50286af072e 0x13ec3e887ff0646)) (q (w 0x62a0e8c423082e 0x1e643fe833f0ab6 0x105e2cb867e8317 0x1a9236dc18b1101) (w 0x1e343f884c311c6 0x141c2a58a690b02 0xc8c151833f0d1e 0x11636c80448f1b))) (q (q (w 0x14023f8c63b0d61 0x1e32534c0350062 0x1a923c6c5570ab6 0x29de3478a6b8a96) (w 0x74436d878d030d 0x16341f58874830f 0x13f433f840b0822 0x18dc431833f09f2)) (q (w 0x22040c582a30d5e 0x26c4b5858a8317 0x152c27941d1812e 0x29ca1f5c0270056) (w 0x191c35844f98356 0x19d23c6c39f0db7 0x29a547c0930122 0x61c026818b09f6)))) (q (q (q (w 0x29543758824814f 0x61e413877b0fba 0xcfc2ad8a611041 0x61c3bd87dd1052) (w 0x25da053c0a71052 0x128c26241878356 0x107a0c5c5850b16 0x161227dc3f5094e)) (q (w 0x14c45204a9782f6 0x2a0c0534abf8a5e 0xd242f586b09507 0x11ee25b847a8bd7) (w 0x872560caa5104d 0x2b02561c1810476 0xf6a053c0a71506 0x2b40694a8382f6))) (q (q (w 0x5ec19881069583 0x2b1e2af86ae958b 0x2b26013802b09e5 0xe2565c17b020d) (w 0x2852566c00f0022 0x165c4554a158d12 0x2ec15382d09157 0xbf413682fe959f)) (q (w 0x2b4e0aa888e95a3 0x16943b34ad58932 0x9b448b4ad78b46 0x2b564568ad495b3) (w 0x16c424c84710971 0x2a3c33886e90e86 0x2b640aa858f0c36 0x126420880350d62))))) (q (q (q (q (w 0x2b5256cc63f0d5e 0x2b642e04ad5806a 0x19fa56cc58f0c7e 0x1f8256dc595054a) (w 0x11bc52447e186e2 0x14741f685ed0abe 0x270a1f6c67f0a32 0x11ac200446f8d0a)) (q (w 0x17b61e0835a8abf 0x29262d9867b059d 0x1cce25c87330e89 0xd8a56ec1590b05) (w 0x224256fc35d049e 0x1b32570c413082a 0x71c2cc82ff01c2 0x2b960d6869e95c7))) (q (q (w 0x62573c4a90a51 0xec435f4ae98c36 0x2bb632e86bc95d7 0x1e82577cad90eb1) (w 0x16544544af1925a 0xc7c17e4af38b26 0x14b44c94af581be 0x9c2a584f09327)) (q (w 0x1a2c3428af78056 0x2bee0d585b295f3 0x264a57ec17b07bd 0x18124c9c68b0d0a) (w 0x275c3584aff845a 0x1c5744b018746 0xc42581c00b0012 0x1a6a582c1d70766)))) (q (q (q (w 0x19a40444b0786d6 0x2c0c4c986989613 0x277e1d889de9327 0x1e72585c299050d) (w 0x2c00480071326 0x5ec28680fe9327 0x1ad2586c027004a 0x264a35ac6450ac6)) (q (w 0x9e414e499395f2 0x14ac264874a95f3 0x131c0058009000e 0x1e1c44382a9082e) (w 0x1e0c3b9805d0762 0x1c3ac84ab0962 0x199c00580090f2a 0x224331806100be))) (q (q (w 0x1861bc835a80bf 0xaa415087530efe 0x264c0058009000e 0x12c402f86be8ee7) (w 0xec43a9405f8112 0x2400382a90ee6 0x280c3bf47738016 0x221e4c983150632)) (q (w 0x280e1d8837f06b5 0x24a429685070f9d 0x25743bd820d0bc2 0x1d6401280290f3a) (w 0x2c00480070032 0x264c263868d0d1e 0x105c3ac47cf8c6e 0x1dcc00580070012))))))) (q (q (q (q (q (q (w 0x1d642cb85ab0f9e 0x19943ca80070012 0x19a413c82830016 0x17e3c1805f04fe) (w 0x16ae1dd856f0d7d 0x1c9c1ba405f80be 0xf3c2c247738daa 0x1f3e02f86ba8f2b)) (q (w 0xee41dd856d0111 0x17e02f86bc961f 0x112a4acc95906b9 0x2c3c02f4b1187ca) (w 0x94565405f8f9e 0x11e454347cf804e 0x25b411e8111152a 0xaa43b8801b0d36))) (q (q (w 0x13aa088c36b073a 0x442564cac90d06 0x872088c7a10632 0x1a6c1a481c10bd6) (w 0xba419a83650eaa 0x24003802905ce 0x8f44c980270016 0x1c6434982a9073a)) (q (w 0xbec4eb815300ea 0x1ac4502890905fa 0xe7415487710ed2 0x70434988868383) (w 0x17c088877f0f42 0x2bd2088c7870f06 0x1e840e0c39d0552 0x1a3c28483ea847b)))) (q (q (q (w 0x1e7411e83eb8eee 0x44400380090016 0x4463c1805f0f0e 0x8f61bb86d50e4d) (w 0x240058a770f39 0x134c27845eb800e 0xac01385410e4f 0xdfc2f548878d1e)) (q (w 0x1c004800b0f3a 0x24a400c45eb8222 0x17ac0058009000e 0x9c26384ea9597) (w 0x2c343bb4af58056 0x1f3a586c0d501be 0x2c342804b0f8676 0x9421f840b15ea))) (q (q (w 0x177c5774af58056 0x1c00c850715ea 0x2bbe296800b0012 0xe8c25a84b70849) (w 0x1abc358867102aa 0x2bd63b887690036 0xe94586c0db05f9 0x1c6c2398aac9627)) (q (w 0x275c44786e9115a 0x186c3f08af50c8a 0x274c3b887690036 0x2bd615083191626) (w 0x2b221b8c3711571 0x2ae6296802b004e 0x14243af8af50f31 0x7a40058009000e))))) (q (q (q (q (w 0x1e0c55c8aef0f12 0x2b2c02f87a10bd6 0x35c05d80aa8bd7 0x19fc56d85931152) (w 0x1e2615087690036 0x1424044815d01fd 0xd74247822d02f6 0x2b441cb888f06b6)) (q (w 0x22a4456809f05fa 0x16542c984750ece 0x1a5c57d8a670b22 0x2c004801b000e) (w 0x1dc43b48027004a 0xd9416987e11326 0x6ac15082cf06e6 0x13aa012c7770632))) (q (q (w 0xfb43a5853909a6 0x1c05f85090146 0x9c00580090036 0xb4c3bb87710056) (w 0x1a6431286e10dee 0xa8416783730ee2 0xae18c87e10036 0xac044c0a1021d)) (q (w 0xb4c19f86fd004a 0x6ac15082cf06e6 0x11d434c40258632 0x28e3128a670057) (w 0xe9417e81530d65 0x28744e5829081ff 0x16d430d83e70802 0x43c3c4867915f6)))) (q (q (q (w 0x1cd407f80250176 0x1b74370871d0dfa 0xb3c1b980a3115a 0x1dc400d87e105a6) (w 0x6ac18c82a1067e 0x1e242638af6804b 0x1bf405d810f0d1e 0xb4c167812d01fe)) (q (w 0xfac18c82a10356 0x1c004800b0f3a 0x54e25385dc821f 0x19dc47784290971) (w 0x2c00480070032 0x90412481f914ce 0xb3c096837700ae 0x6ac18c82a105a6))) (q (q (w 0x9408787430e46 0x193c3744025867e 0x17ac0128754821f 0x1e840058009000e) (w 0x96088878300be 0xba202fc63b118d 0x943bf83790d26 0x4444c980270052)) (q (w 0x158c20784fc804b 0x8b41e183628223 0xfb613d860487d7 0x1a622f5c6671611) (w 0x5ec1eb464f8a5a 0xa0c0f246978662 0x51c0a486b28e87 0x148c25886028f07)))))) (q (q (q (q (q (w 0x242f587428f13 0x1d0e1db89dc8bd7 0x9c014869305cd 0x142458740279326) (w 0xc8c3bd83250eee 0x2418a80270ec2 0x2a1a014c0070016 0xf0435e477b8c4a)) (q (w 0x27762ad84fe8f33 0x19da396c0d50e59 0xd943514ab98852 0x1c004800b0f3a) (w 0xff42c985b49593 0x2bbe32486b09597 0xc2c18783b501d9 0x944c9800715eb))) (q (q (w 0x1a743bd8b0695ef 0x221c3ce87e106d6 0x25243d089f10e96 0xc343c38397076e) (w 0x264c3b8801b11fa 0x9c3b08029004a 0x1dee0058009000e 0x1e724a4c4c913b9)) (q (w 0x1d2c44389311556 0x2c00480071292 0x1d84012878715e2 0x24003800b004e) (w 0x24c42968958804f 0x1afc3d089490e96 0x57401387af0f3a 0x35407689fd0612)))) (q (q (q (w 0x264c3af8af70ef6 0x2c0048007004a 0x9c28487ce804f 0x79414183ec804f) (w 0x1dee39b840087db 0x248a3c3cad90031 0x29c3b047cf8ac6 0x25660058009000e)) (q (w 0x27761b980bd05ad 0x11dc00d8a570c52 0x1c8432481ab11ba 0x1dc43b48655111e) (w 0x1f84443879c8c53 0x1c860058009000e 0xe9a314c63f0c51 0x18a42e186b1038a))) (q (q (w 0x1dc43b489590e42 0x1d5457d802505da 0x24003858f0ec2 0x15943a586298016) (w 0xcc43af85630ab6 0x941948029065e 0x2c0048007004e 0x100405e8abc92b3)) (q (w 0x269c28180f50826 0x18a439080dd0f06 0x237423b87710036 0xa457d87cf12b2) (w 0xcbc3aa81ab0b1e 0xca43b083310ebe 0x240038027004a 0x36457046298016))))) (q (q (q (q (w 0x252456d84fd01ba 0x9c4314874b0992 0x6c4ac86b30d5e 0xcc43af87710ed2) (w 0x9c01283290ec2 0x18a60058009000e 0x2b84189826103c9 0x6c27f84fd01aa)) (q (w 0x264c3b887690012 0x920f2c5bb004a 0x3740f247218e86 0x19fc153872109fe) (w 0xedc2c784c915b6 0x17ac35e41e5804a 0x1c4c980ed0626 0x1afa2f5c025076e))) (q (q (w 0x941db85eb0ae6 0x17ac0f2874a8bd7 0xcc43af86290f42 0x941948761065e) (w 0x2c0048007004e 0x17ae2b086b283cb 0x1aea314c5310d39 0x1a3c35147218ad2)) (q (w 0x2400580070f3a 0x16cc3068b030e87 0xcbc3aa81ab0cf6 0x240038027004a) (w 0x229a3c1c3650016 0x16cc2ca85930146 0x1dc43b4801b1606 0x9419787550356)))) (q (q (q (w 0x2c0048007004e 0x155c4f88af08f43 0x11ac28e85170686 0x1ca4370837708ea) (w 0x16542c986d10d9a 0x1da400d8a670b66 0x1d2c0d580250ee2 0x2c004879d110e)) (q (w 0x18345644343800e 0x1e843ce868f0686 0x9c012832f0eaa 0xd0e0058009000e) (w 0x16843b4c68f0d19 0x61c30d87670f3a 0x28740fa82630522 0x1c7439a84010082))) (q (q (w 0x11dc1f388ad0dc2 0x131c33c85b30b6a 0xb4c05e80bb0686 0x264c3b8801b0f06) (w 0x1d540d581e50f22 0x1c0138025065e 0x6e014800b0012 0x1c3ce837f0e85)) (q (w 0x183458180090016 0x263c33d87530b66 0x1d540d5801b059e 0x940138029065e) (w 0x6e003800b0012 0x3b20f2c55b0dd5 0xa241ee429182ba 0x56418981bf03e6))))))))) (q (q (q (q (q (q (q (q (w 0xdfc3d7812102ba 0x264c02e8007110e 0x1e7202ec0250756 0x296c3a9805d0fc2) (w 0x24003832f0eaa 0x9401380290016 0x1dfa003c01b035a 0x9401380070652)) (q (w 0x16843308afe800f 0x1c19887768013 0xc42003c025004e 0x6e1db800b865e) (w 0xa8c3d3898d0ea5 0xec01c829f0542 0xeac4fb4025800e 0x52407a4027865e))) (q (q (w 0x170a014c0dd09fe 0x13fa02ec1c514e2 0x13c20a4c5010932 0x1504269889b138e) (w 0xf9e0038a328687 0x18dc31f87cb0eb1 0x168432e85dc88ef 0x1dc62498ad28e87)) (q (w 0x1dde18c82a1059d 0x29aa3bfc55b0d5d 0x11da3c1c691071e 0x9341184477800e) (w 0x1e8609b811e8f23 0x1ebe2a586850d41 0x142c443c2d901a5 0x26ac20384e909e2)))) (q (q (q (w 0x97434586850c66 0x1d043528a55114f 0x1c2a587af0d0a 0x264e2ef85d892b3) (w 0x152c276813d0d49 0x1a924e3c68b0d0a 0x10244e3889f114e 0x1a143a084e90912)) (q (w 0x1c2a587af0d16 0x271e2448408914f 0x271c278813d110d 0x229c3d7868b0a12) (w 0x2564342854b0d4a 0x26c04b86f48f5f 0x221e003889e8deb 0x2302034c00700d1))) (q (q (w 0x1c2a3489f800e 0x229e00388e28a8f 0x23a2318c0070c61 0x1c3e548c1800e) (w 0xf6003803c8f97 0x20201dc0070075 0x1c01c4081800e 0x1f6003807c8073)) (q (w 0x289a03fc00700fd 0x1c53048e3800e 0x25660038a6c91d3 0x29524d4c0071351) (w 0x1c53249fd800e 0x1e0038acc944f 0x2bd2519c639106d 0x343af4a558d16))))) (q (q (q (q (w 0x295e3ec800f0022 0x296e2698ae71261 0x298606480d10241 0x225c17d86370ed9) (w 0x842dc476d873a 0x1a4c1724a658046 0x1a141704a6b819e 0x120c31a42e185d6)) (q (w 0xbae15c82b7142a 0x3c00680110f4d 0x19a44ce4a6d8fca 0x254e31289529557) (w 0x28ba55ec1d90bad 0x147c28b814d024a 0x133e2678a58829b 0x28be245813f00d1))) (q (q (w 0x1b7252cc5ad0cfd 0x1a6434e862106de 0x1b6e13286da9593 0x2b3616182c50f4d) (w 0x17e412d88b10c61 0x1b5c3ae48b18b52 0xe041c1806895a7 0x2b9e15b82e30703)) (q (w 0x2aca578c22f0c11 0x19f43e1488d911a 0x2ace30785f08f87 0xf5a57ac393110d) (w 0x65c09981b703f6 0xb84185835b06ba 0x2bde03183ab0652 0xeac57b81351131)))) (q (q (q (w 0x16d433d82d295ef 0x1a4c06784ec95ff 0x41405680ee9607 0x1b3c1594b09820e) (w 0x1b3e06a88f08567 0x1022478c3f3138d 0x4742944b0f87e6 0xfec2c689729627)) (q (w 0x168426e4b158ffa 0x132449f87f509e2 0x141c3f685691472 0x1a0403c807700f6) (w 0x1a0427485570d0e 0x1ff258bcb150d0e 0x2c5c40287f515b2 0x2c6630985b2962f))) (q (q (w 0x16843fcc7f901fa 0x2c5e2c681d1162e 0xb5a3fcc58d0ff1 0x2c3a4f1c37313c6) (w 0x3242788b1b8a0e 0x1d04343868100b6 0x2c763fc85a70b52 0x2012499c4111265)) (q (w 0x6fc2ad83130782 0x1f9449985c509fa 0x1634264867f0542 0x19fc15187e90d12) (w 0x2b44988a390992 0x1a042c684f1015e 0x169c3a08b170d0e 0x16a458a85a10fea)))))) (q (q (q (q (q (w 0x1dc58e814b0ff2 0x13b23f4c07b00f2 0x13a23fcc6870d02 0x1a1c3f48681162a) (w 0xa8c0f647e992d6 0x14a42fe83430d52 0x3240a58325015e 0x1f6403d807900ee)) (q (w 0x16a42d387410186 0x1a1c27884e909ba 0x1a043f488010a96 0xc4c1db880483db) (w 0x9ac0df855b0fca 0x104426485c509fa 0x1a242c685070fda 0x1d0406187d9015a))) (q (q (w 0x16843fa85a90b4e 0x152c27484f109ba 0x1a1c34087e91002 0x1e403d81ed1472) (w 0x74402d8b1b00ee 0x7b634786a080b7 0x24fc3f643438a96 0x161c2ab81d10a0e)) (q (w 0x28e4264809b012e 0x1e403d854b0dea 0x52a26ec7f500ee 0x1f941c782fb0542) (w 0xe5c03c807700f6 0x19744ea81bf076e 0x13f420586cb15da 0x74426e88d10aae)))) (q (q (q (w 0x25c2c383430c1a 0x1bd451c84c90136 0x1dc03c807b0a96 0x137434786a489bb) (w 0xfec23d44dd8a96 0x2f427886e10a6a 0x1d34045876f0172 0xa4323888e817b)) (q (w 0x2f4168867d0d5e 0x1ff439f8901089e 0x6b42f484270d9a 0x22c3b780fd034a) (w 0x2aa430686950f46 0x1f643f68a49159e 0x744284850709a6 0x20141a1860d0aae))) (q (q (w 0x1a3c35283650a1e 0x137403d80770aea 0x26c04b854b0b0e 0x152c34786a5129a) (w 0xa446986c48053 0x1184291402983a2 0x124c24e8670817b 0x113e26d88ba81fb)) (q (w 0x26ba23dc49d14f1 0x90433944dd865e 0x1ac229ac6230d36 0x25f21d1c6470746) (w 0x25e42ee45fd872e 0x1a744a086b28d8b 0x13fa365c099012e 0x1cfe35986f582a2))))) (q (q (q (q (w 0x24fc3fa805b0d89 0x13f420585070fda 0x1e451c84c90aae 0x161c03d80770aea) (w 0x74404d809712d6 0x52c0d0842680b7 0x7dc145891f111e 0x1f74193804103ea)) (q (w 0x103c02d81bf03b6 0x35406e80d90fea 0x24fc27e8aa90fca 0x13243fe895509fe) (w 0x1dbc03d8a390aea 0x1e8c045807900ee 0x25c4b585870aae 0x1fb428487d90136))) (q (q (w 0x1f7202dc1d10a0e 0x3d402080df128a 0x2a1c097812b01f6 0xd9434d86210c46) (w 0x1b2c1ef83dd062a 0x1fb404c808b0ede 0x1acc1cb850f0a0e 0x7442ab85090fb2)) (q (w 0x161c02d8569100a 0x200404d809712d6 0x1812014c7fd0052 0x14bc456405b8cde) (w 0x156c49f40778a62 0x14244b440798992 0x22e0c781b680f7 0x16cc1b2819f05c5)))) (q (q (q (w 0x25e30985910da6 0x2660f081bd0339 0xc5a04dc01501a5 0x67c2d940d38542) (w 0x22ca0e8c5910c1e 0x7de32a86b104da 0x196a145c3b7125d 0x5fc2d9431795a6)) (q (w 0x1c6c147440f8b2a 0xbfa27ec1cf0dce 0xec435e45758542 0x1b1630d895e8c27) (w 0xce428580cf13d5 0x1b9e0e9830a8d97 0x1aa23a0c22f0c09 0x6da1c2c691070a))) (q (q (w 0xfd450a474d8322 0x1e8e1db830a8edf 0x1f66067833905cd 0x28aa3eec015023d) (w 0xca43d147e5873a 0x1fa615482fe8f47 0x243a3f6c00f12b1 0x3c3e547f58052)) (q (w 0x1ff6014800d0022 0x1ff2148c0b10521 0x443ac4801921a 0x2016014800f001a) (w 0x22ee21f84a10881 0x1e42468c5a115ad 0x9ec53a41918322 0x17b615e85ec8f23))))))) (q (q (q (q (q (q (w 0x2c122afc3e50abd 0x16a457848d3865e 0x24163498904921b 0x1dc2487c5a51431) (w 0x165c16f47718126 0x24ce2588a1685bf 0x29424a0c5911565 0xfcc3e949458f1e)) (q (w 0x25360198a4a8fa7 0x29a4acc03515c1 0x24c399496b83d2 0x185630a8ae48e67) (w 0x1fb23b6c2a90ed9 0xa0e14187ed8052 0x1e724bcc1631185 0xa40078011001a))) (q (q (w 0x285e0bd858892fb 0x267250cc6650d79 0xf1c50c499d8cca 0x1a0411686309433) (w 0xc2a525c0290d0a 0x28cc41a4a5183ae 0x163c2d84a339072 0xa4006800694eb)) (q (w 0x29e6058811e800f 0x47a559c61b10ad 0x4e629585230272 0x1192569c1ab103d) (w 0xaa441644818902 0x16445054ad7905e 0x2b861dc814a9417 0x47403488b100fd)))) (q (q (q (w 0xa42308459022a 0x1acc0a885049163 0x9641ad45058aca 0x22c430282851436) (w 0x52c03487610456 0x1a0422f845908c2 0x47408a811b0d0a 0x2c2c0de48b18052)) (q (w 0x148c41941bd831e 0x2b960eb892e9437 0xc0a578cad91071 0x19c2582c39d0552) (w 0xeec5704b158966 0x145c0a7808895c3 0x14b450d40898a3a 0x105c49b85f10a26))) (q (q (w 0x20d42cb86110d06 0x199c25582a9106e 0xec40a5882f0cc6 0x20ec31b82850776) (w 0x53e41686bb1072 0x105e0e381c9035d 0x53e34783b7029d 0x20bc1548a311069)) (q (w 0x15c441984c90762 0x20b2289c14f15c2 0x144e289851d876e 0x144c2ee83b10f21) (w 0x1ae4340860b0f66 0x53c57084a9095a 0x1e461548a3c8a27 0x20cc26483b1105e))))) (q (q (q (q (w 0x20dc0a78ae10ae2 0x20b20a7c51d0a26 0x192441b4513863e 0x53c2fe883c8a3b) (w 0x20f41cb88f49437 0x2c5e3418525029e 0x87456185950b6d 0xecc41682a9069e)) (q (w 0x18bc2f488b1105e 0x4c4299805708ea 0x424306869b0d32 0x1c2434185570a46) (w 0x1acc2b2888f0e2e 0x20ec48487b10fbe 0x57c0a582610d1e 0x27c44198539162e))) (q (q (w 0x9860a7883d072e 0x9f4130860514f9 0x2c5c358815f0296 0x27c44198a1b0a72) (w 0x53c41e83970d02 0x16de34188e684c3 0x27c2458c9f11065 0x239e0a7883d072e)) (q (w 0x20f41cb8a7b0d61 0x117c4584a1b829e 0x1a0450d88370c06 0xe5c358863704c2) (w 0x20ca458c14f107a 0x98434188e713e6 0x14b41cb86b30aae 0x20f4458860d0d32)))) (q (q (q (w 0x1ac453e883b029e 0x1a3c0a7883d072e 0x9860ae8a78829f 0x3b2458c6690d85) (w 0x21c20f88e7802a 0xb0c3b049f38106 0xfd42314a1b858a 0x9f411843f5894e)) (q (w 0x180c30385a914f3 0x34008875294f7 0x8c2561c029001e 0x2c5e304860304fe) (w 0x1a258dc53f0a51 0x2c7601485490a9a 0x13b427885070811 0x279e0b389e6963f))) (q (q (w 0xc3c2ec89790bad 0x4407249798052 0x221c30240e58052 0xcdc04a4b218052) (w 0x96c17040958196 0xa41c040cb84ba 0x122424584f08703 0x1af414183129647)) (q (w 0x2c9e12c81ba964b 0xe258cc5911631 0x135426b82e70362 0x1a2594c6930d16) (w 0x14fe01485430a7e 0xd74113811500d1 0x150e014868506b6 0x1a2443c029110d)))))) (q (q (q (q (q (w 0xa446140698052 0x12e014804a9187 0x227a024c0290091 0xa42a3489f8052) (w 0x229e01488a68a8f 0x2302318c0290c61 0xa400848c18052 0x36014800c8023)) (q (w 0x238a007c029001d 0xa447448e38052 0x26a601489a891d3 0x289a4fec02913f9) (w 0xa41f34a278052 0x2b9e0148ae687cf 0x2bd2517c029145d 0x88c1ad40298052))) (q (q (w 0x1ac4484893495eb 0x298653082e8926b 0x1a2595c4450849 0x1a2596c389070e) (w 0x3a1bec37d06f6 0x1dc564422b8456 0x24242b086e9111e 0x1de3c68abb0d66)) (q (w 0x2aec55f86e91591 0x191456343a18742 0x1e3403b83a1157f 0x175c52285d880ef) (w 0x29160d882e28743 0x5cc1e480e902d1 0x8d6127823482d3 0x93e52a81d30075)))) (q (q (q (w 0x1a252ac38713c9 0x24c4291811508b2 0x1a2564c4d3158f 0xc3a597c38d0716) (w 0x19440874b3183b6 0x180c0cd8230821f 0x9d414e419b8c0e 0x249e34889268ca3)) (q (w 0x2cce2848b1d09d9 0x7d259ac2530539 0x3da59bc3270082 0x276a59cc3270082) (w 0x276e0f187ed0cce 0x26be15a832b135d 0x1a385c70b0dc1 0xc3a59dc6610cbe))) (q (q (w 0xad419483b3000e 0x3a59ec3b50fea 0x2cfe2588167050a 0x2d0600680110f49) (w 0x2d0e0b384b1050a 0xd725a2c97909b9 0xcbc5984b478756 0x2cfe59f8b429663)) (q (w 0x22225a1c0e90621 0x2732444c5df0832 0x42c0864b4986d6 0x4360da82e08217) (w 0x14a24e2c9c509e1 0x2d2e2698a5b132a 0x2d3614c83b307bd 0x2d025a7c61b0b65))))) (q (q (q (q (w 0xe6c4474b41801e 0x136405e4b518732 0x2d4e44982fa817b 0x2a1a5aac473150d) (w 0x1a6425b81310482 0x186c33986710d36 0x18dc39e872f0a1e 0x18ec468875896af)) (q (w 0x148a23bc4770c7e 0x1b2443e4b5989a6 0x25dc43e4b5b9102 0x2d7e3598a0c96bb) (w 0x2d7a5b0c19f0b71 0x148c5ad8557072e 0x134c1d883fb121a 0x2d7e52d83511136))) (q (q (w 0x127c20484390b01 0x296c5af84530a42 0x10444314453802e 0x67c2da4b5f90ea) (w 0x2d96506888496c7 0xb8a5b3c33714d5 0xca41714b698d26 0x165c2e14b6b965e)) (q (w 0x20dc450883096db 0x281c2d84b6f906a 0x47c52d4b7196b6 0x5c009840900ca) (w 0x47a5b9c08508a6 0x6cc0344135826a 0x2dd615f8b6b01a2 0x2625bbcad910ad)))) (q (q (q (w 0x160a04cc2bf0bbe 0x296c08f81330ace 0x10e421b80850026 0x1812229c45316e6) (w 0x3a5b9c28504fa 0x183c4404b79875a 0x3a5bdca0710fa 0x6725bec3c3078a)) (q (w 0x2d8c0ce4b7f8452 0x243c3408685132e 0x102421c843509da 0x2d2c08f813500ca) (w 0x134c00b801307f6 0x9f414082850106 0x2e042d48b729703 0x21fc36488829703))) (q (q (w 0x59c0af89309707 0x21dc4508880970b 0x3a5c3c86510fa 0x2e062298b851702) (w 0x2e042298b8516f1 0x2de6503869a88a7 0x16be43e85af1101 0x4d21e7c3cf0b15)) (q (w 0xca43dd40af815e 0x136426d8080826b 0x249a3ddc5710a46 0x1acc5b24b81856a) (w 0x1d9c36480189713 0x2e36008800d1717 0x1aea5c7c00d0031 0x148c5c8c9950956)))))))) (q (q (q (q (q (q (q (w 0x1b2442b4b9389a6 0x282c3b34b9590aa 0x44006897d172f 0x57c5c985710772) (w 0x2e4e22983fb1696 0x2de25ccc3ef083d 0xcd41728b9b86ca 0x21c4ca8522973b)) (q (w 0x10d45cc4b9f89a6 0x10e455a85229743 0x213418c883c9747 0x2e9e1fd8b88974b) (w 0x160228ec51d1069 0x2e8c5ac8995093e 0xad41734ba389a6 0x2e8c2b38b8c9753))) (q (q (w 0x2e365c283fb0766 0xfec2ab86b31705 0x2e4c5c683cb173e 0x7b45c28453072e) (w 0x26541f88080971b 0xec42ab8ba69727 0xd4444d8b930a46 0x134c5c68b4b023a)) (q (w 0x215a5c6c453072e 0x1dd25cfc8550c22 0x2cbc174401d803a 0x220c5a4883c9747) (w 0x25ac41d4b4990fe 0x29f441e4ba79052 0x2e9e5d3885894fb 0x22125d5c66d0ff9)))) (q (q (q (w 0x2d26359885b1692 0x219c44188a110f1 0x136c5894bad90fe 0x12a600684a91627) (w 0x2e4e2278b930a45 0x29ea5d7c6b30f49 0x29ea514c2851452 0x2d8c1044a7b80ce)) (q (w 0x9dc14083cf0bc6 0x168421c843b086e 0x2dcc514888d0b1a 0xa165c683fb050a) (w 0x2bc1e7c43909d9 0x134c2918525156a 0x223453d84088877 0x3457485b0911b))) (q (q (w 0x15a421d4a298022 0x4241a54a7b970a 0x8541a44b638a4a 0xdac5b186b90c0a) (w 0x1a04349814f004a 0x44006897d14f6 0x134c1cb889d1586 0xa142298b8d170a)) (q (w 0x18c5878b168d73 0x2ad4294811f00ca 0x29ec2018bae94f7 0x2e1435c84d3072e) (w 0x29ee2ab8453171a 0x12c405783cf1119 0x29ec00a800d14b6 0x2e345c284d30876))))) (q (q (q (q (w 0x1e5418743cf850a 0x148c22f87f5000e 0x32446c3cb09a6 0x137c4468a7b1266) (w 0x1ae41e786810d0a 0xa142298b8d170a 0xd64294428583da 0xd6630186070d0e)) (q (w 0x1e921e7c3b10509 0x163451444df8bfa 0x25f41e784df0c0a 0x20411383511136) (w 0x113c564893100fe 0x2e3422983fb017a 0xa121a8cb85050a 0x1adc59f44df875a))) (q (q (w 0xe5c55a83590c6e 0x23d43d243598aae 0xe5c1ac84030bfb 0x137c2548b8d08a6) (w 0xf3c5c2828506a2 0xd461c082e8850b 0xd665bd86990b5d 0x44007800d172d)) (q (w 0x21c1e543cf92fa 0x137e19482e488a7 0x1f22d7cb2f05c9 0xad409a46b79402) (w 0x1ae61968ba8826b 0x20e2446c2b516d5 0x37c406493396de 0x296e1958ba89453)))) (q (q (q (w 0x20da229c08508a5 0x25b453dc839126e 0x2c3c5cf8698961f 0x280415d807c961f) (w 0xadc1a84b3f8d1a 0xd664cb835886a3 0x20ec42580d3102d 0x220c4b9888481a7)) (q (w 0x2d8e113860892e7 0x21ea142c5390509 0x21ca324c8750c92 0x1926324863f0c76) (w 0x148c21d80851329 0x2dbe006811e96d7 0xf3e2b88573079d 0x20ea5c2c54103d9))) (q (q (w 0x121c2914b8d8356 0x28225cbcab50812 0x215250fc847143e 0x10dc2c04a0b9416) (w 0x2e5c29c8b9f8872 0x287c1ce8a0a975f 0x21641ce884a9417 0x2ece0f183129763)) (q (w 0x2e265c48a0b1761 0x172e34685cb0625 0xcac52d81fd0621 0x2ba0fec5cb0bca) (w 0x7740034bb582c2 0x776186830b0072 0x14a24cdc99b15ad 0x1fa56bc523176a)))))) (q (q (q (q (q (w 0x2ede0348231018e 0x2ee62d4822b0c09 0xd325ddc5570d5d 0x15cc0574bbd86d6) (w 0x2efe5b58b4b09da 0x2e0a5e0c4ab1329 0x2ed42764b899712 0x14e45e1cb6b1696)) (q (w 0x2c2a5e2c5e70872 0x764033890f046e 0xf3c20485e10cd2 0x2efc2b88439083e) (w 0xd6211bc3fb16d6 0x14b424384090bbe 0x8de1fd823706b3 0x2d22585c6490d5d))) (q (q (w 0x282e5ad8b9d1416 0x2d925a4cad91091 0x7642ee86370d5e 0x15ac2b38bab1742) (w 0x2ad41fd8b590aae 0x6d45b44b598bc2 0x172c5058b64973b 0x17840328261016a)) (q (w 0x58421c84e10812 0x2dac5a58bc30aae 0x2f141ac823707f6 0x148a11bc28507f6) (w 0x2d6a1acc6c31782 0x97c1b28b7b0d36 0x1fc0dc811300d2 0x1774487827b04ea)))) (q (q (q (w 0xd6434083cf0cd2 0xfec34984071696 0x282e3428bb28373 0xe25b2cb9f0bcd) (w 0x2c413f80630132 0x78c50585dd04c2 0x5842b38b891756 0x1a4c5a58b650aae)) (q (w 0x1a0414283fb0372 0x179c21a85e3046e 0x19a40ec85dc8133 0x10d64cb8b708373) (w 0x15c41e78ba10372 0x138c34083fb06b2 0x2e5c2ef84348373 0x2c2c5c1435987f6))) (q (q (w 0xd642ab8b590bbe 0x1a0427180990372 0x134c14283fb046e 0x19840b08b6e8133) (w 0x2e5c3018b1b00ca 0x27b42d08ab50812 0x88430241b98bbe 0x25b441c42378cca)) (q (w 0x262c00c435990ae 0x10d64be8805001e 0x10d2271cbb900fd 0x1e1c5a04435801a) (w 0x1e1e4be8805001e 0x1e1a4b9caaf12e5 0x1abc4b94787801a 0x5de0bb89ea9317))))) (q (q (q (q (w 0x282e4298a051089 0x18fc4248a0510ad 0x25ce4c589731416 0x282e2768685016d) (w 0x2dbc0348681046d 0x160c0ac81330876 0x149421c843708b2 0x15a444e8b970a46)) (q (w 0xc9440542378a72 0x9ec2ee443b8632 0x2abe2d086610c0a 0x1e9c34982b50b95) (w 0x17f4053839d0ec2 0x1c0078ac31682 0xa140dc8aaf001a 0x8dc5d785671742))) (q (q (w 0x9fc30441b98132 0x8845db45cb8c06 0x172c22c8bb90c0a 0x17f631b898a8443) (w 0x8863c384ed0442 0x24be13d892f12e5 0x1a1449785fd0c09 0x1e1c29c83fb0442)) (q (w 0xa1c0eb89728443 0x17fc3008069052a 0x101c2768ad7018e 0x88434085a900fe) (w 0x17842f187870872 0x2ebc2ab85670372 0x8dc29c828507f6 0x10dc56e40998132)))) (q (q (q (w 0x15ac5cb85250872 0xb9a04cc5390132 0x134c04c40c7866a 0x2b401c4099970a) (w 0x6e6453889a815b 0x8863fe890f0f95 0x27a211bc70b035d 0x22844234295826e)) (q (w 0x10de4208849108a 0xd341a582690439 0x21245af826a8bfb 0x2554408426b902a) (w 0x180654a8a868bff 0x2a385c2550729 0x97a497c0390076 0x117c3c4425f852e))) (q (q (w 0x1e263758856852f 0x149e0b2815d0a4d 0x20da4b9c0b10071 0x20e24c5c855014e) (w 0x18024f4c857014e 0x1e2442a4601803a 0xcd45b447899422 0x1c1884a11965e)) (q (w 0x14245814aaf8fda 0x2c6e4a685c495bb 0x20b25acc0e9000d 0xc2a5b2c81b12ba) (w 0x1f43c341e383c6 0x3b23c3c07f0102 0x67c5b445278a4e 0x172c3374b6b86ca))))))) (q (q (q (q (q (q (w 0x2dfc007466f8c06 0x2dfe0fb842496e3 0x1fc040807d0869 0x1e1c2b48b92970b) (w 0x1a41ad82270446 0xadc2f084070702 0x13b406480d109a6 0x2e2a5cfc69309a6)) (q (w 0x1a41ad82270446 0xadc1fd84070702 0x134c27680c901a2 0x7545b84ba18d26) (w 0x2eae15b85a50362 0x1b243b388d10c05 0x1d8c3ce801916ae 0x2e5c54d85671756))) (q (q (w 0xfec5d08ab50bce 0x1a4c26984ed0192 0xa1404c8385173e 0x1e9c06f89a6870b) (w 0x155c3b1875f0eb2 0x1d7c0d880c68ebf 0x149c0fe8b970bca 0xadc56e8ab51626)) (q (w 0x2641c2843909c2 0x7f614284d30d26 0x1abc3b388d112fd 0x2eac00c87a50d92) (w 0x159c0fe85690bce 0x2ad454d8b1307f6 0x10e404c8b970aae 0x2d9a0fec4d3070a)))) (q (q (q (w 0xd421c2c2b706f2 0x139429f8381137a 0xadc34981fd090e 0xd8a0fec099050a) (w 0xdec57a4351845e 0x299a2f2c0690a4f 0x1e7400c87550c36 0x2e3441447558ec2)) (q (w 0x25fe111819c8ebf 0x16945b881df001d 0xfec5c549bd8586 0x179c20385e495eb) (w 0x17961618b4b022a 0x2d5e25684b10bb9 0x3c1148b9b06b5 0x1a343478b5b16ae))) (q (q (w 0x2e5c0ea85a50586 0x47457a85e50bbe 0xa141fd8b4b0236 0x2bb2114c4d30132) (w 0x113c3aa45e5850a 0x1e9423b86ae8eab 0x139c50544778032 0x474254868d02ca)) (q (w 0x1d542ab8477058a 0x7f41fd85e70872 0x26400485a109a6 0x1e920fec2290bca) (w 0x2c4c3018557115e 0x7f42ef8ab5172e 0x179404c85a109a6 0xe1c44d41fd8452))))) (q (q (q (q (w 0x10e62698099158e 0x1da223bc2c50ed1 0x2640fe84770f5e 0x7f611485a109a6) (w 0x8bc007811b06c5 0x27b400481fd0586 0x7f604c82850452 0x149423f811500d1)) (q (w 0xdfc35342298a46 0x2c4c03f83fb079e 0x2642698b9314c6 0xf3c4ba87a4879f) (w 0x298c58987590ece 0x134c04c8b930aae 0x149c11443cf83fa 0x101c03442298586))) (q (q (w 0x2de41b2835b0446 0x88e16183fb16b6 0x14a408a85e106fe 0x7f41e7822914c6) (w 0x226c04c84d3050a 0x298c29481150446 0xf3c26982850452 0x88e0fe85e10132)) (q (w 0xd6c161807f0869 0x117c08d822706f6 0x148c2928ac70872 0x26414283fb089e) (w 0x8a611181fd09a6 0xb1408e83eb0951 0x59405b43cf8ae6 0xd461618350816f)))) (q (q (q (w 0xd5629483550c11 0xb141a9807f00b5 0x644b287a480b7 0x2dc25443538eb2) (w 0x8b4034813d06a6 0x155c02d8363044e 0xd542908351052e 0x2de16189b680b7)) (q (w 0xd4e34485211309 0x10e6486852106a1 0x226c1ae82c51709 0x8a421c83fb0a42) (w 0x88c0fe82850132 0x2c4c3538b8488ef 0x8a421c83fb08ee 0x7f414280990446))) (q (q (w 0x16c1e78b8488ef 0xd5423f8b2d0872 0x1a8421a405b87f6 0x2c4c54d807f0102) (w 0x11dc02d868106a6 0xa141fd82290872 0x88c0fe84d30132 0xa5c2e5801080b7)) (q (w 0xf6204cc4d91536 0x87c12f41fd840a 0x81210fc37b040b 0xa6c2b3801103fa) (w 0x1a420185e7050a 0x10141be8115080a 0xfc426c85291536 0x1bac4c541fd80b6)))))) (q (q (q (q (q (w 0xcbc5c4420593d2 0x159c008829907ae 0xca417042238aae 0x6dc5c182050f12) (w 0x155c00b83fb0446 0x283c09980630f42 0x2b5c54d8285002a 0x14a40fe83f30132)) (q (w 0x15a402d83f109b2 0x2a6c3d086a68133 0x540fe80990a52 0x26602d83f109b2) (w 0x148a0fec59110f9 0x16c1f884d90132 0x2824533882480b7 0x26450488368133))) (q (q (w 0x16e29c805a8133 0x1d9a102c37d06bd 0x5ec19e4223926e 0x14aa114c3dd07b2) (w 0x97e26c80110236 0x202142c45b0021 0x2dcc4e4429788b6 0xd4e15e8acc867b)) (q (w 0x6661bd819912fd 0x4742278adf0a7d 0xfc6208886486ab 0x2d1a14bc2970f75) (w 0x9441ad43f3857a 0x14e456e443986f6 0x11c425d447789a6 0x2a2223fc42d085e)))) (q (q (q (w 0xc9c40444a9838a 0x1d1c23f44e78646 0xca4557447f8dae 0x2102290c07d00fe) (w 0x26ca293c8310632 0x170217cc41105f2 0x39c01c45e58b32 0x215c44b884881cf)) (q (w 0x1d5659e830c8e8f 0xc2a3acc1ab1631 0x2c423b4c2b50652 0x9343a647a1892e) (w 0x151e2a38ac6849b 0xae312802b14e9 0x16c2312c22700d1 0x169c3db474d88f2))) (q (q (w 0x99413681f28f4b 0x18920f9ca710d62 0x4561ae835b022a 0x17021c0c381056e) (w 0x3407244918922 0x189631b8bba81cb 0x17023dbc53f1591 0xd523ddc653082a)) (q (w 0xb0c4714355858a 0x5ec1f048af8b52 0xadc50848e38676 0x452486c067036a) (w 0x1044217497f86fa 0x1b9a4c2c093011a 0x91434d46e7857e 0x19fa313c6270b66))))) (q (q (q (q (w 0x6d410449b7899a 0x142454b49c9866a 0x283e13e835c9417 0x672508c50b1605) (w 0xc644a54a63845e 0x16dc0bd8a989297 0x2a264b288768b6f 0x20254bc7b30f6d)) (q (w 0x65c0f34a9b823a 0xc94406419784f6 0x13d4357427b905e 0x2b26395871e955f) (w 0x23a6347899911d1 0x190c45982630ce5 0x1e9626c87a4959b 0x2b5e1dd85730d81))) (q (q (w 0x1fa1c0c3b10701 0xf7a1e1c3c3115e 0xf1c35e4adf8676 0x171417b867e95eb) (w 0x1fcc4c287ea85ef 0x71c15487c6930b 0x117c54b47c7863a 0x24c40578726952f)) (q (w 0x1c9c0af80ae9607 0xdac56149319262 0x4cc5b74b138296 0x4ce292858702b2) (w 0xd561e2835500f9 0x2202596c92906b1 0xa6c1eb4b4796ba 0x2d5e0af86c29697)))) (q (q (q (w 0xb822d7c3350b5d 0x2ba25aec3350362 0xa3a574c00d001e 0x58c0824ac99592) (w 0x2dec34c415b82b6 0x2e2622f87b296e3 0xd3a5c5c7e70ee5 0x228442a4b8d8212)) (q (w 0x2e4e4298857109e 0x2e7e04280830cd5 0x1d325d0c58f1069 0x8545c6474d88ea) (w 0x2eae2cc86cc971b 0x26a256bcb9f15ad 0x26a626985410d1e 0x77615a8b3d03b9))) (q (q (w 0x2e3a5bbcb7710b5 0x18e443f4b8f801e 0x122c31a4baf8c92 0x220431f88849767) (w 0x79e14081e6976f 0x20da140c9e91105 0x64430449e98c1e 0x13344a745cb8b96)) (q (w 0x2ee62418632929f 0x19fa2ffc5ff1089 0x2842fe4bbb932e 0x19340e58b6c977f) (w 0x193612e8a2e8397 0x2c4250dc2b71435 0xca45c04a2f88d6 0x1e8623587a09623)))))))))) (q (q (q (q (w 0x2d3257bc2b515ed 0x16943634b4d865e 0x5a62b781688d8f 0x113a5c0c2a31779) (w 0x16ec5d743cf879e 0x272614d89c8889f 0x2dd21e1c6650785 0x2042904b758d26)) (q (w 0x2ba60088ae88a43 0x66204ac0630129 0x1e145c541998586 0x77619481dc9717) (w 0x6f2480c5631201 0x29944d841bd8ed6 0x10d600884348ed7 0x2d4a399ca650e65))) (q (q (w 0x38e17e80e301c2 0x182c5b9848307e9 0x1fd42ee87fd04fa 0x16842b686bd02ce) (w 0x26c632e86bb0ad2 0x2521c1c38315ed 0x6f40dd4095871a 0x166e2cd8ae2837b)) (q (w 0x2b8e30f81ad1199 0x34008800f0ec5 0x2bde5bb88588ec7 0x3b25a9c61b1105) (w 0x2dde1858b738582 0x22ba5a4cb491095 0x1acc35783970c6e 0x169c230860a975f)))) (w 0xf0e332822d0786 0x15cc1aa846104bd 0x97e08d83510106 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,0x332042011004800c004),(3,0x6702b813c097),(4,0xec075839c1760af),(5,0xbe05b82a414c096),(6,0x6702b813c093),(7,0x6702b814609e),(8,0x67030c15c09e),(12,0x610288124070),(13,0xff05b82a414c096),(14,10201006085),(18,0x1fe0c2051024806a033),(19,0x7382ec16e0a9),(20,0x7e83b41d60bd),(21,8389451853),(22,0x610288124007),(27,0x610288124089),(28,0x61028812e092),(29,0x61029c144092),(30,0x638308144092),(33,0x8400a0030009),(34,0xc20120030009),(36,11275534473),(37,13423018121),(38,13423149193),(42,1677910021),(44,0x33204c0160070020004),(45,0x7603a41b60c5),(46,0xce06201c00bc052024),(47,69826572541994),(48,0xbe05d82d41640aa),(52,13691617436),(58,0x32a04e0170078020006),(59,0x3f81f40e205b01d804000c004),(60,69825901322313),(61,0xb805a8280132088),(62,0x61028813e092),(63,0x6102bc144092),(64,0x678308144092),(68,0x8d01700b605202500e8038015),(69,94569275646117),(74,0xf405a82a013a099),(75,0x1e80b805a82c80fa06b),(76,0xea05a02a00d8044),(77,0xc305a0270130095),(81,68724644552745),(82,0x11a02d0070036017),(83,92367500042293),(86,0x61028812e095),(87,0x5d0278136095),(90,0xba059827813809b),(91,0xeb05f02f01760a3),(94,0xeb06f03701b60c3),(95,0x11400e006002a012),(96,0x11401a007002a012),(99,0x1e80b505902a4148094),(101,0xed05c02d415a094),(105,0x1f80b605a02600f803e),(113,0x67027010807c03801b80c8020004),(114,0xce05702a013c028),(115,0xc205b8288132097),(118,86871620378770),(119,0x5b027812e092),(126,62129655504975),(127,0x7f01c00dc06401f),(133,0xb604c02100ec05802200d804000c004),(134,0x1780b805a82b4152094),(135,0x6140fe06f0358078020006),(136,69824491937865),(138,0x3ac1b60cc05f02f01760b2),(153,0x6f03701b60d206803381740ae),(154,0x1e80b705a82a0144094),(156,0x3781b60d206502e813c092),(164,5503574038),(165,0xce05a02b813c034),(166,0x1780b6052027012807e03a0170048020006),(167,0x7a82fc168034),(169,0x1dc0e7071033c1960a6),(173,0x1b00bf05c027c132088),(180,0xff05b827c134099),(182,0x90008403c01c),(187,0x3601920b80548274132094),(193,69826169856038),(195,62129588052009),(197,0xdc06c03301900a0),(200,0x5d02b81560a5),(203,0x7302d81560a7),(204,0x1c40be05d82b41480a3),(205,0x3b81d80eb06502e815c0ac),(211,0x3b01c00d405a029),(215,0x24803401600a004a022),(219,94569275629730),(220,0x7e83b01b80cc),(221,98967590576290),(222,0x1dc0be05a02bc1580a5),(224,69822948237337),(229,58830784749615),(230,0x24c03601700a004e022),(231,0x24c06601700a004e022),(232,11073888363),(238,0x19c0c205b82d413c092),(241,0x1ce0be05c02dc1640af),(242,69826572542043),(243,0xe605f82d814e0a2),(246,16980476124),(248,2859297),(249,0x7f01c00bc052024),(251,8523669551),(254,0x7e03a80f8063),(258,0xcc05f02ec15409a),(271,0xec05d82bc15a0a4),(272,0x77039c1c40ce063030813c092),(273,0x3a81840a204901f40e205c),(276,0x17c0bc05b02d01600a8),(277,0xeb06702ac14609e),(282,0xea05e82e815c0ab),(283,0x4c01a00b00500250110070020004),(286,0x3e013007a03a0160070020004),(294,11476992165),(295,0x34c1840b805b82a4130092),(303,0x3fc1d60db06702f817609f),(304,0x5d0270136097),(309,0x1cc0c805b02600e0052),(317,0xba05a0260074039),(320,0xfe05d02d0150070),(321,0x77833814e09e),(322,0xdb065830c15c09e),(325,0xff05b82c81520a6),(327,0x13001880b8058028),(328,10403119255),(329,0x13003800c4058028),(330,0x5f02e013a09b),(331,0x1fe0dc06d833c144092),(334,97318457409704),(345,0x4201d00d8068033011004800c004),(367,69826169856070),(368,0xbc05c02d4148094),(373,0x7e03b81da0eb05a82cc15c0ac),(375,0xfe071037019c072037),(379,0xce062029011806e017),(380,0x6e033812407e037),(395,0x7e03781a80cc04e0170078020006),(400,0xc8008403c01c),(414,0x3b01d60e205e02ec1640af),(417,2072812),(425,0x6102ec166036),(426,0x3fc1bc0db06102ec14409f),(428,0xba05a01f40e005c),(440,68727060471853),(446,13691756731),(448,0x1fe0eb06d83301760b5),(449,0x5d82dc16a09d),(450,12550840473),(464,0x1d00e707103201840a6),(465,69826572116015),(467,0x2700fc0740360170078020006),(481,0x1fe0eb06d82ec15e092),(487,0x1fe0eb06e036c176093),(499,16980541675),(501,0x1fe0eb05d82c815e09a),(502,0x3b01d60e607102a014e0a2),(504,0xfc06401f00ce047),(505,0x5e02ec16e09a),(506,0x6d03301960c7),(512,0x144026012008a042),(516,0x66032018a0c2),(519,7248076835),(523,0x4900ce03701a00b004e025),(527,0x67032018e0c2),(528,0x73037c18e0c2),(530,0x4e02600b805801e00e004000c004),(531,0x312042011004800c004),(536,0x500248110052019),(538,0x1f80e606702b813c044),(539,0xea073032016c036),(540,0xed05f02ec1640ad),(541,0x5b0260072035),(551,0xfe07501c40de067),(553,0xfe06782fc1740b6),(567,0x7e83b01760b3),(571,14698324121),(573,7449755727),(575,0x70027012408c02e00f0040010006),(576,0xea06e83381960c2),(584,0x6e03381880a204f),(586,0x7103781b009e030),(596,0xce03f01c00bc052008),(604,0x1500288138098048),(605,0x150038014409c04c),(610,0x6883381980c8),(615,0x31a05b029808800c004),(622,0xe705f02dc1640a9),(623,0x1e80bc05b82d4164094),(625,0x7703b01d60ce06102bc13c092),(627,98966247514153),(636,30789882683409),(637,13624737991),(638,0x19806202e01600a004e022),(642,69824491864095),(649,0xb605a00e4068019),(654,0x1d40e605a01fc0de034),(656,0x1840be05b82d4144092),(659,0xc805b02d0090039),(666,68727060938797),(671,14832853164),(673,0x3d41d60db06602f81780bb),(675,0x3f41d60de06d83481760ac),(684,6912958543),(687,0xa2012c090045),(698,0x3801b80d404c016),(717,0x18d033818c07003701900a400c004),(725,2089119),(727,0x1e80cc05a82c8152094),(731,0x1ea0de06d82d0142095),(734,30789882683399),(741,0x1d80eb07103281740a5),(754,60480052314179),(757,69825095778335),(758,0xff05e02ec16e0aa),(766,0x9501a807803b01900b004401a),(767,0x1cc0b604c01980bc052),(768,0x9802e816809803b01c00d4058010),(777,17114710203),(778,7181082669),(786,16040845439),(787,8389410861),(788,68725584134173),(791,16913375466),(792,0x3b81d60e205f02ec1640aa),(804,0x7503980fe06f),(806,15906611389),(807,14832083052),(808,97318323159207),(823,0x3f81d80eb073038819c0ca),(843,0xbe05e02dc160099),(847,7248633892),(858,69826572312638),(859,0x3d01d60d206102d413e092),(860,0x1e80b705a8290132094),(866,0x7d038819c06a029),(867,0xee073831816e0a3),(868,7584178244),(869,0xc905a82a4140099),(870,0x31a042011004800c004),(871,0x5f02dc16a017),(872,0x32a042011004800c004),(873,8389484604),(874,0x32204c0160070020004),(875,0x33204e0170078020006),(877,69826572066863),(878,0x30804c0160070020004),(879,0x2600c405c02c0140070020004),(880,0x31804c0160070020004),(881,0x32204e0170078020006),(882,0x32a04c0160070020004),(883,0xbe05c02dc1520a3),(884,0x30a04e0170078020006),(885,69826572542046),(886,0x31804e0170078020006),(887,3187007),(888,3219749),(889,0xf405d82e016a0a4),(890,51682549948447),(891,3252501),(893,7181393970),(894,3186971),(895,3219739),(896,3219773),(900,3219755),(901,0x1f80bd05d02d016209c),(902,3219787),(904,3252519),(906,0x6f034014005d),(907,3219805),(912,17114710235),(914,0x3881bc0ce03f01d0078020006),(915,0xf406e036c188094),(917,3318091),(918,0xb805b82c804e017),(919,0x610288124005),(920,2711877),(921,0x1b00a204e026012005201c),(922,3252549),(924,0x7f03f40fc06a),(925,3187019),(926,0x610288124011),(927,69825297268767),(928,0x1dc0ec07583881760a3),(929,0xff075839c18c0a6),(931,0xba05b01fc0e006e),(933,0xda061028812405a),(934,6577430605),(937,0xc205d028812403a),(938,0x19c0b805b82d4164096),(940,68726657818665),(943,0xfc05a02a00f8025),(944,0xc205a0288124034),(945,0xce06402b813c048),(947,0xea061028812406a),(948,0x5f02dc16a0a6),(949,0x1440360130090024),(950,0x39c1c40c603f80ec070037),(951,0x7703ac18e0c305d02cc15c0a2),(952,0x31005f02880fc05c006),(953,0x2600f40740340160070020004),(955,32989040255012),(957,0x198026012008a042),(959,8523726939),(961,2072757),(963,0x1fc0fc0730308144092),(964,0xea05d02d80fe05e),(966,69826572148783),(968,58829375496247),(970,0xde06e036017e0b9),(972,0x7f83b81760b7),(974,0xfc061028812407c),(976,0x14a02f8168096045),(977,0xff05b82d41640a6),(978,0xeb06d83181880c3),(979,0xc205b0288124036),(981,59380540481577),(983,0xfd06102cc144092),(985,0xee07583881940ad),(987,0xeb06f036c1760ac),(989,69825901379663),(991,0x1f80ee07583881980ca),(993,0x5302380e006e026),(995,0x6703100ec06e029),(997,0x1dc0e70710308144092),(999,8523669583),(1001,0xfc07703ac18a0c3),(1002,0x1b00b805a8280132096),(1004,0x1e80b505902a4148099),(1006,0xc305d027813809b),(1008,8389042221),(1010,0x7f01d80e006e026),(1012,0x3b01c00dc04c016),(1014,0x6702b814e09e),(1016,69826572542014),(1018,0x6702fc14e09e),(1020,0x7183701b0094),(1022,0x1dc0e7071033815c09e),(1024,0x3b81d00e7071032415c09e),(1026,0xe606702b813c066),(1091,0x7e83b41d609c),(1092,0x1ce0c906182dc1660a9),(1093,0x36016e0a9050026412c088),(1094,0xf406602dc16a0a4),(1095,0x31004e0170078020006),(1096,0x4e02100b804401e009004000c004),(1097,0x67027010806e02700f0048020004),(1098,0x3881b60d206783181880c3),(1099,69826370822199),(1100,0x5f02ec16a09a),(1101,0x7e83b01b80bc),(1102,0x1fe0eb06e036c1a40cf),(1103,0x76832c15609c),(1104,62129588461641),(1105,0x2a204e0170078020006),(1106,0x1fa0f405a82c8148094),(1107,16980213949),(1108,0x30a042011004800c004),(1109,62129588461606),(1110,0x31204c0160070020004),(1111,0xee07582f81760a3),(1112,0xff073837817c0af),(1113,7382818854),(1114,0x920380148080032014),(1115,0xf4075839c1a40b2),(1116,0x3e01c00dc064019),(1117,0x1d00d80678324188088),(1118,0x338138084037013805c020004),(1119,0x7e83d019a0cb),(1120,16980353196),(1121,0x77831c17e09e),(1122,68726859587658),(1123,62129789820970),(1124,0xee07583281760a3),(1125,0x189031804800c004),(1126,7248601124),(1127,0x7d01d80e006a024),(1128,0x73838c12406a),(1129,0x5b82bc152096),(1130,56631157735503),(1131,30789882757125),(1132,0xd8054826412c088),(1133,12013289554),(1134,6912770084),(1135,69826572509246),(1136,0x1d00b805682a4148088),(1137,0x5e02c0152099),(1138,3691421701),(1139,0x618278130097),(1140,16980345051),(1141,14899962010),(1142,8389533756),(1143,8523489359),(1144,0x76838c1900c5),(1145,0x7f82ec16a09a),(1146,14966317118),(1147,0xb805a8280132096),(1148,0x1e80dc06c034819a0c3),(1149,0x1d60de06d834819e09a),(1150,0x5d82e016e096),(1151,0xfd05f02dc16a0a0),(1152,8523751503),(1153,8523497551),(1154,15168086163),(1155,68727060881444),(1156,8523472958),(1157,0x1e80dc06c034819a0c9),(1158,0x5d82d415a0a9),(1159,0xee073831815e0a3),(1160,0xe705b82d4152096),(1161,0x7f839c1bc0cf),(1162,0x1dc0e8073838816e0a9),(1163,69826572509222),(1164,6912786470),(1165,7382818886),(1166,69826572509254),(1167,0x7f82dc16a096),(1168,1884165),(1169,69825901346895),(1170,16980345013),(1171,0xfd05c02d4164094),(1172,8389533788),(1173,0x3b81d80eb05f02f01760aa),(1174,17114579127),(1175,0x1840be05b82a4144092),(1176,0x3d01bc0dc06d831017e0ba),(1177,0xea0730320168034),(1178,0x7f03801a80cc03e0170078020006),(1179,68727060914268),(1180,0xff05c02dc1600a0),(1181,56630352355350),(1182,8389484636),(1183,56631157735497),(1184,62129789821002),(1185,0x3601700a004c82200bc052),(1186,0x73019809c04c01700b003c01c),(1187,17114710199),(1188,8523571222),(1189,34088551882774),(1190,0x67027010805202700f0048020004),(1191,0x185029808800c004),(1192,4899495944),(1193,68726054035529),(1194,51682549882905),(1195,0x3801a80c8052014),(1196,0x33811c05c02200f0048020004),(1197,60480052191267),(1198,0x6e033818806e029),(1199,59380540547113),(1200,17114710079),(1201,0xbe05e02ec16e0aa),(1202,69826572509278),(1203,0x5c02c014003f),(1204,0x1b00b805a8280132088),(1205,69822948220969),(1206,68725651234869),(1207,51683153862681),(1208,14832083004),(1209,0x610288136097),(1210,69826169856094),(1211,7584178212),(1212,0x74039c1c40bf05c02dc1640a6),(1213,7382818889),(1214,0xfc06702b813c07c),(1215,0x1d60db06602f81760b2),(1216,12818833518),(1217,0x7f83ac1ce0de),(1218,15436677137),(1219,68727060938832),(1220,0x1e80bc05c02d4164093),(1221,0x1d40ba05a02a00fe06a),(1222,0x1fe0bb05b82c814c096),(1223,0x3c01d80e006a024),(1224,0x4e01b00b803c01800b8048020006),(1225,0x1ce0e206483181520a6),(1226,0x7503381960c5),(1227,15705358435),(1228,0x7e83d01b80bb),(1229,0x5d02d8168033),(1230,17114685615),(1231,0x5b82c813e099),(1232,0x7d03881b80d6050),(1233,51682550095951),(1234,8523276319),(1235,56631157661718),(1236,16980361435),(1237,15906717853),(1238,0x7f01e00ec06e01a),(1239,0xe705f02dc16a0a9),(1240,17114685671),(1241,60480052338710),(1242,12684599404),(1243,6577078291),(1244,0x1bc0dc06c03341920a0),(1245,0xff075839c1bc0be),(1246,0x1ce0ce05d829014609e),(1247,0xee074039c1c4047),(1248,0xda05b02600b4017),(1249,0x7e83d01d80bb),(1250,0x7a03701a40c401e00e006a032),(1251,0x76832018a0c2),(1252,0xb505682a414c088),(1253,0x3801b80c806202f),(1254,68727060914236),(1255,8523571270),(1256,0xba03c01c00d406401d),(1257,0xfa03801a80c803a019),(1258,0xee075839c18c0a6),(1259,0x6f01c00dc06402f),(1260,68725651185693),(1261,0x1fe0e705f02dc14e09e),(1262,0xfa03801a809003a019),(1263,17114554555),(1264,0x7e83b01780b5),(1265,0x7d01c00d404801d),(1266,0x1d60be05e02ec1640ad),(1267,0xdf05e02ec16409f),(1268,0xea05a01c40da034),(1269,0x3601920b80548280132094),(1270,0xec075839c1b60cf),(1271,0x7103701b00ba04d),(1272,8523571262),(1273,0xc806382bc130097),(1274,0x3601920b80548280132096),(1275,0x1ce0be05d82e016e0a9),(1276,0x1b00d00648318186088),(1277,0x1b00d0066832418c088),(1278,2072811),(1279,0x7a03ac1860b2),(1280,0xf4075834816a0a3),(1281,0xff07e82ec1640aa),(1282,69825297080375),(1283,15704498285),(1284,7248633924),(1285,14899970201),(1286,0xfe07501f80fa044),(1287,0x1780bb05902bc15609a),(1288,0xdc069032416a099),(1289,0x1c40df069033c1880c3),(1290,0x3b81d60ca05d02cc15c0a2),(1291,0x6f03601a0099),(1292,0x7f83ac16e0af),(1293,0x6102ec166034),(1294,0x4901800a4048019),(1295,0xea05b01f4088036),(1296,0x5b02a0130039),(1297,51681744576537),(1298,0x5c02d416409d),(1299,0xfd07a03ac17809c),(1300,0xba04c00e806e017),(1301,0x3e01d80e006e026),(1302,0x5b02d0150039),(1303,0x14a02d0138096045),(1304,6912884786),(1305,0xea07302d00de034),(1306,53881573171253),(1307,0xff07783680c605a),(1308,0xda06702b813c05a),(1309,0xbc05b029012802e013),(1310,7181320242),(1311,0xe305f02e016e096),(1312,0xfe04e02600fc07602c00e004000c004),(1313,0x7f038814005e029),(1314,0x3d01780b805a82c81520a3),(1315,0x7f01d80e006e016),(1316,0x6c01e00e006a024),(1317,0x1ea0ee07582f81760af),(1318,53882177216562),(1319,58829979541554),(1320,0x17c0b805b82c815e0a9),(1321,69825297080351),(1322,0x1fa0eb05f02ec1640ad),(1323,0xce0570278130018),(1324,59928887050277),(1325,0x1e80b705a82a4148094),(1326,0x7f03881ac076037),(1327,0xce063027010805c01e009004000c004),(1328,0x7a03681780b5059029013c09b),(1329,0x3ac1c40bb05902981480a3),(1330,884741),(1331,59378191736873),(1332,671751),(1333,0xbc05c02d4164099),(1334,0xce05b02b813c036),(1335,14160773170),(1336,0x6f01c00bc052024),(1337,30789077336081),(1338,7248601156),(1339,2072764),(1340,0xbf05d02b01560a2),(1341,0xea05a01f40b8034),(1342,0xfe07502d00de034),(1343,0xe605a01fc0de034),(1344,0x7502d00c6034),(1345,0x5f02f0170099),(1346,0x7803b019009c04601a),(1347,0x1740b404c0160070020004),(1348,0x1f80e603f81f00e205e),(1349,8389091373),(1350,0x7f037813c092008),(1351,7584202769),(1352,0xc80280118022008),(1353,0x312052019004800c004),(1354,0x5d01d80e006a01d),(1355,0x3b81d60e206f036c19e0bb),(1356,98966449619093),(1357,0x1b60cf06102ec14409b),(1358,0xfe03b01c00dc064019),(1359,6912958514),(1360,0x74833018e0c5),(1361,6577414194),(1362,68727060521013),(1363,0x7d03881b805a029),(1364,6308831299),(1365,17114652847),(1366,0x4c00e206c02800b8058028),(1367,69826371018823),(1368,0x7a03781b80db0690310168098),(1369,0x5d01f40da03a),(1370,13624737989),(1371,60480052076579),(1372,0xe206c0248114060009),(1373,68727060521005),(1374,0x1dc0e8073838815e0a9),(1375,69826572410959),(1376,0xb404e026012e095),(1377,0xce05d02b813c03a),(1378,0xd805b8264128088),(1379,0x3ac1bc0dc06d83481760ac),(1380,0x14b01880b8058028),(1381,4899495972),(1382,62129655570479),(1383,0x3c01c00d4032013),(1384,0x3801b80c805e016),(1385,0xba05400e806a025),(1386,0x5f026011c07e02e0160070020004),(1387,0xff07503981b609f),(1388,69827377897575),(1389,5503361059),(1390,0x6e034816a099),(1391,0xbe05802a4140099),(1392,0xff06702fc168034),(1393,62129319616557),(1394,0xbe05b82c815e0a9),(1395,0x1e80cc05d82e016a0a4),(1396,0xce05702780fa06d),(1397,17114579131),(1398,0x7f83ac1ce0be),(1399,69826169856062),(1400,0xb403f81f40ce034),(1401,0x185031804800c004),(1402,0x7f83b816e0af),(1403,0xfe07e02e80ce03a),(1404,0x7782c41580a8),(1405,59380205002793),(1406,0x5f02e0160099),(1407,0x4401c00d4048014),(1408,0x7f01c00dc06402f),(1409,0x3d01bc0dc06d831017409e),(1410,0x7f01d80dc04c016),(1411,68726724976693),(1412,0x3601700b60500278132088),(1413,0x7503980fe05e),(1414,0x7c03801b80c803e019),(1415,0xea05d02d00fa05c),(1416,0x7e82dc16a094),(1417,0x3381740b405702780fa03d),(1418,0x6881c40dc06c),(1419,0x3b01d60e206502e81580a2),(1420,8389484580),(1421,0xce062027011808402900f0048020004),(1422,1810604),(1423,0x1e80dc0690330184094),(1424,0x1fa0ee075838815409c),(1425,0xf4076834819a094),(1426,0x3fc19c0be05b82c813c096),(1427,0x5e82d014a0a2),(1428,0x1a60b805a82a412e094),(1429,0x1ac0b604e02580b805801e00e004000c004),(1430,0x5d02d00fa05c),(1431,13691756725),(1432,0xe705b82c8152096),(1433,0xf406902b0132094),(1434,97318457376933),(1435,0x490148098048019),(1436,0x49014806402c014),(1437,0xef075839c13c097),(1438,0x6702fc16e0b5),(1439,0x3d01d60e2069030816a09f),(1440,0xfe06702b813c07e),(1441,0x17c0b805b829813e099),(1442,0x74039c1c40b805b82c81520a6),(1443,0x7e03a80f8024),(1444,0xfc05b01fc0ce036),(1445,0x17c0bc05c02b41520a0),(1446,0x5b82bc1520a0),(1447,68727060840484),(1448,0x62009c03f01d80dc020006),(1449,0x7f01f80fa06d),(1450,0x1740b40510160070020004),(1451,0xff077037813e09b),(1452,0xce05b82b8132097),(1453,0x7e03a80f8044),(1454,0xbc05a82a4146094),(1455,0x7303200e0047),(1456,11073847364),(1457,0x1d80eb07103281760ad),(1458,0x2d81680a8037019c0c4034),(1459,0x5e02d4164099),(1460,0xbc05c02d41640a4),(1461,0xb805a82c807a025),(1462,60480321019942),(1463,0x19c0ba057027813809b),(1464,0x7e03a80fa05c),(1465,0xb70598278130097),(1466,0xcc05b82d4146095),(1467,0x2f81700b70530278130097),(1468,15704498236),(1469,16913350765),(1470,0xff06702fc1760a3),(1471,0xfe067027013005801e00e004000c004),(1472,0x7d01d80d405401a),(1473,0x7f03a80fc044),(1474,0x1f80e60610288124044),(1475,0xfc075039819007c),(1476,0x1dc0eb071036c19e0ad),(1477,0x2e809803d01d00d005801c),(1478,0xab04d80f8076032),(1479,0xce06102b813c070),(1480,0xff07503781960c5),(1481,0xea073032017403a),(1482,0x7502e808803a),(1483,0x1bc0db069032018a0c2),(1484,0x67032018e0c5),(1485,15705022589),(1486,0x1780b805a82c815a0a9),(1487,0x7783a81cc09f),(1488,0x7302d00c6034),(1489,0x1e80cc05a82c8148094),(1490,0xfe05b02d00fc039),(1491,0x1f80ba05a02a00fe07c),(1492,0x1e80b805b82d4148094),(1493,0x6340ce063011004800c004),(1494,0xfe075039819007e),(1495,0xeb05d828c0fe05e),(1496,0x1f80ba05b01fc0f803f),(1497,0x7e03b41ba0ac),(1498,0x6f82e8136095),(1499,0xfe07e01f00de067),(1500,0x7683a81960ac),(1501,0x7503980a4032),(1503,0x12a03500f0076032016008802a013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2420326,get4 s2420326 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2420326 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0c162811d07d5 0xf0e1e2825e86a3 0x104c2f243c592fa 0x179615e830a87d7) (w 0x1c53683531319 0xd524c6c7ed0022 0x2df412f43558ae6 0x212212fc351001e)) (q (w 0x29425bec8470c1e 0x1492528c2bd077a 0xd82240c52b0902 0x1fdc2124a0f941e) (w 0x18d2212c7930f92 0x20ea3c9c06500c6 0x2bc641a883d15e2 0x2d264268b491089))) (q (q (w 0x2ef64088ad91029 0x18c257bcaf710a5 0x2ef440b4631845a 0x9ce139835a9783) (w 0x25fc033853b158d 0x175c25785d8958f 0x12ac25385d4895f 0x176414185d49787)) (q (w 0x107620e8894978b 0x225601d803d0bb1 0x2f143fa88c30bad 0x12ac25386c68feb) (w 0x218c31d8860894f 0x9e413a85d69187 0x107c334890e978b 0x182a487c017001e)))) (q (q (q (w 0x198455e4bc78cc2 0x23ee2b888fa957b 0x182a5e4c5711225 0x23ea478cab511e2) (w 0xd543b0814b023a 0x4401b435586a2 0x169c54d4761801a 0x198c22f8a970a56)) (q (w 0x1a3247dc4d30ae2 0xdf41ad4a978b46 0x18dc462897c9537 0xa5e14b87670f96) (w 0x243c0ea866702a5 0x54e1428443052e 0xa162d1841d0021 0xa5e2b885730ff9))) (q (q (w 0x54a20ec3b91161 0x1afc2e4815f001a 0x10742f38bc90d76 0x134c29185251352) (w 0x1fd20a9c5390ad2 0x1494498815f0d02 0x1a045e1457189a6 0x134c29189310ae2)) (q (w 0x14e42918ab50d7e 0x54c2b489df09a6 0x1684555829682a7 0x1ff214bc1530cba) (w 0x2274292841d02be 0x26ec32e85a109a6 0x10741dd87fc8ae3 0x26ec2d0853f1712))))) (q (q (q (q (w 0x54c14b85710cba 0x20ec57d882882a7 0x107606782e0852f 0x14e42698ab509d5) (w 0x15c65cf8b568a7f 0x23ac0a9853f015e 0x134c2b485390a46 0x91c30b8a868a7f)) (q (w 0x1ddc58388e5152a 0x2614499831906d6 0x15ce5c38b93161e 0x91c3108601161d) (w 0xc641b58777160e 0x15cc3fb887b106e 0x10de5c38b93086e 0x10dc3498b911605))) (q (q (w 0x2b5c575853f0a12 0x148c4d481530a1e 0x15a449684d30a72 0x19941dc86c2886f) (w 0x18b41c386a88a7f 0x2c1a1c3c5410d1e 0x2b0c4be814b15d2 0x15ce2698ab08a83)) (q (w 0x198c22f88c911f5 0x17241c383c48b93 0x15a421b87b706a2 0x2f45cb8b02870f) (w 0xe5c07143c589a6 0xff431b86411256 0x10d44bd825504ae 0x16cc072819f041a)))) (q (q (q (w 0x942c783190d8a 0x2ba439e872f0032 0x1fb440287630ec2 0x97c1aa898d044e) (w 0x1edc1a88387079e 0x2f4269889d1352 0x178421b85690a72 0x19942a0415382a6)) (q (w 0x10dc44e81530e42 0x15a44d484d30a72 0x1a4c1c083c482a7 0x14e4291845902a6) (w 0x54e2698569086e 0x54c1e180830265 0x22742918459098a 0x15a426984370a72))) (q (q (w 0x54e20c83f88267 0x8362af8731145d 0x220441c836b10ad 0x115c03e811e84bf) (w 0xcec4fa435580ca 0x277c2d580ae870f 0x4cc475850709d6 0xf0e26985690a72)) (q (w 0xf0c4ca84c10b01 0x14e42b485070a46 0x20221e1c13309a6 0x138a1e2c43b0a26) (w 0x18c3df863508c2 0x75c145443780ca 0x20c1a8811e898b 0xd4648d8876823f)))))) (q (q (q (q (q (w 0x10da271c6930fb1 0x199408f807f0b52 0x23642f1411f8106 0xdc01e8743087e) (w 0x16ac00387ed001e 0x47c28384eb1532 0x134c29c889d017a 0x15a447581331352)) (q (w 0x1d0c5c244378786 0x144e3f6800f007a 0xfec28981590b09 0x2f408f8507086e) (w 0x26a42698539113a 0xf0c2b488eb0266 0x1adc1c080ae823f 0x2f408f8693163e))) (q (q (w 0x14e4291845911d6 0x2be1e184d30ad2 0xf3c08c853f16dd 0x23ac44e80af0226) (w 0xf0c26985690a72 0x44e3668756815f 0x88a08cc0311321 0x177208fc00d001e)) (q (w 0x1bc40d74133883e 0x47e008811e82b3 0x6be42483191071 0x1192111cb6d10f9) (w 0x120409c800d06aa 0x5c456f4139801a 0xe0634a8b7086ab 0x44006800f0ecd)))) (q (q (q (w 0xf3e1e086be8787 0x10de30b86190dc1 0xf72232c011171d 0x23a2240c25704ba) (w 0x51417e45138a7a 0x18ec4a04147828e 0x20fc583882c8a7f 0x98c11f84fc8a83)) (q (w 0x96c034417f82fe 0xadc1728ae701a2 0x12942588588847f 0x1a84242858a84c7) (w 0x1b842678a8689fb 0x1d3416583730cfe 0x18542c8893d0da6 0xb4a2afcb19034a))) (q (q (w 0x15a619282a70176 0x83a2c4c01501dd 0x1a22e4c1b103a6 0x8422f1cb2f021a) (w 0x16ba300c1d90532 0x284407784870576 0x1a4c594817109de 0x143419d86cb019e)) (q (w 0x16bc2438a108c2f 0x33c3498b2909de 0x185c15a850d0676 0x121c02388d8890f) (w 0x1a2434583f8890f 0x121e28684868b5f 0x844107829b0375 0x1cd400184008c2f))))) (q (q (q (q (w 0x1a2001c6e1046e 0x15244dc465d973a 0x17143218a5e8d53 0x1ade07088bd0b8e) (w 0x18e03182271641 0xbd607082f51525 0x52a361c4c313f5 0xc42362c67f004a)) (q (w 0x247c3d346cb876e 0xe5c49787a68de3 0xfac35885650d6e 0xb431f89651366) (w 0x1f3c208873d0e5e 0x44007800d08ca 0x29b2390c763100a 0x9c4497888f05ea))) (q (q (w 0x1abc4a4839702a2 0x1cbc016890313e2 0x3c008800d0e7a 0x1192398c55b0992) (w 0x234411047578dd6 0xf435787570c6e 0x1d5e006800f0022 0x14cc02b84b71559)) (q (w 0x223c37487170e36 0x4c439e802d0746 0x3c00680191252 0x1d86574869b0022) (w 0x1e9c48880271625 0x34574869b0ec2 0x7a40038011001e 0x1d5c2b285630ec3)))) (q (q (q (w 0x1cc43a5851312fa 0x4400687630e42 0x2b1c3a94721801e 0x12e436d88a28eaf) (w 0x24a4338867308e6 0x1cf4016801915d2 0x158c008800f001a 0x176c31b86af0aca)) (q (w 0x1fb434a87870bbe 0x3c008800d007a 0x1d9e39084230d56 0x1fb42ef866d0bb5) (w 0xf9c39086ab007a 0x4400687670f3a 0x144c3a54721801e 0x201400c89650ab6))) (q (q (w 0x343b3879d0e42 0x29b2390c011001e 0xe5c33f892f05e6 0x60c16f8aef09ea) (w 0x3c00685970dd6 0x225c3ab42df8022 0xe5c3a5892f14da 0x259435885570ab6)) (q (w 0x1a0c008800f001a 0xb7c1e1863f0d0a 0x3c00680190e42 0x264c16fc8050022) (w 0x44006803d0fda 0xbce3908681001e 0x1cc639889a50ec1 0x2404398868f0f39))))))) (q (q (q (q (q (q (w 0x1c5988a6d0032 0x1a140078011001a 0xb7c17987630e42 0x20143a183c285bf) (w 0xbce0cf890712ee 0xf401b87ed0412 0x3c3c1897d066a 0xbca390c00d0022)) (q (w 0x44006803d0fda 0x91411b42f3801e 0x4c429789770556 0xf0c08f8b79147a) (w 0x1cf439787ed0e86 0x2bc51c81e9007a 0x3c00680110032 0x4c41228002823f))) (q (q (w 0x1a6c33b842308e2 0x178421a8929120e 0x6439e872f15d2 0x25f4007800d0022) (w 0xbcc107811f100a 0xcd44be87210512 0x7a401b82c70f06 0x1c3f6801b14da)) (q (w 0x640578a390992 0xe007800d0022 0x104449d855d0d6d 0x6e2ac84c9127e) (w 0x1fb43a185910785 0x3c008800d007a 0x2bc54f8a38806f 0x34001814b004a)))) (q (q (q (w 0xb7c5a08011001e 0x9433f8037100a 0x28e426480030296 0x3416f8b41015e) (w 0x1d4a001c011001e 0x94154814b11e6 0xde008800f001a 0x3401e85a10441)) (q (w 0xc4a08fc011001e 0x1b2c3d342df86a6 0x12a2179c315063a 0x3844ac88a9008a) (w 0x171c55b82f901be 0xbfc17d81510b32 0x71c18e85c30cf6 0x1f1c2cd86ec808b))) (q (q (w 0xe641cd82a90ab2 0xb418e81c71456 0xc072873d0e5e 0x3c3a980af1472) (w 0x52a17cc011001a 0x1d4c003896d123e 0xc4e008800d001e 0x1b840d080bb1755)) (q (w 0x233c1688a570cfe 0x2c4c1988025034e 0xbcc48f86cb0296 0x1cbc01680070fda) (w 0x1d4c00180e50e7a 0x14bc008800d001e 0x2bc51c83130a62 0x3417c87a70992))))) (q (q (q (q (w 0x2bc51c8011001e 0x163c3c186c48343 0x69e008800f001a 0x19fc01286930295) (w 0x44007800d0b1e 0x6864c681a085e7 0x2bc01b837914c1 0x1d4c012814b053e)) (q (w 0x44006800f0552 0x19fc0cf81a1006f 0xbcc2c781a712fa 0xf8c08986588343) (w 0xaac02e89190936 0xc740e3895d055a 0x237448386f10b1e 0xb400381a11632))) (q (q (w 0x1aac00180e50e5e 0x25f433f80250296 0x3c006858f034e 0x2bc51c84c90022) (w 0x2d044b28464804b 0x13d458d405d804a 0x1334265805d0aca 0x3439e872f0f9e)) (q (w 0x945a08011001e 0x17633c800301ca 0x1d4a089c3ab05bd 0x52c08981a192d6) (w 0x2d0400387ed03ba 0x1e9c00180e5004a 0x44e008800d001e 0x248c32984990b8d)))) (q (q (q (w 0x17602e8a30834f 0x71c33d84130b89 0x44c02e800301ca 0xe9406d830083bb) (w 0x295c0ee86cd0dda 0x52c3a98655070a 0xaa415682ab12ba 0x69c02e867b0542)) (q (w 0xb4089831d038e 0x3c006873d0e5e 0x3940128b410022 0x47c40240258006) (w 0x119202ec637004a 0x36e02e83c30c76 0x1e0c0a5818708c9 0x8f2089c00301ca))) (q (q (w 0xb4c167812d0492 0x151c3bf8a38823f 0xf9c341868514aa 0x1ac435783970aae) (w 0x68408983c301b6 0x3c00687830296 0x36e00180e50022 0x3c34385a10271)) (q (w 0x88401288050022 0x18dc2ab855b0e96 0x201401e86b10d66 0x44006800f004a) (w 0x52c29087a68227 0x44c1cb896b073a 0x44007800d0ea6 0x1dca089c00301ca)))))) (q (q (q (q (q (w 0x24f411c81310e9a 0x16841ad82330da6 0x1cbc3fe858d11a2 0x25f401288050e7a) (w 0xde450d833f01b6 0x3c00883970226 0x1dca09cc00d0296 0x1a6c338813108e6)) (q (w 0x1cf43978ae91252 0x44c00c8aa7067e 0x3940078011001a 0x25f409c86370006) (w 0x6a41ba413981b6 0x1b4c49e8b190262 0x1cf4016810f0e46 0x44c19f800301ca))) (q (q (w 0x15940078011001a 0x25f409c86b30d62 0x23443fe410f81b6 0x4e43588637021e) (w 0x43e0128805001a 0x13a209cc0670f6d 0x17e402d85730a12 0x150c34585390a46)) (q (w 0x1d2c09c837d12fe 0x155c1cb82c70efe 0x17435881130d5e 0x1ff43f6803d0bb2) (w 0x4401288050b42 0x16e087800f001a 0x43c02d87590785 0x36c4be800301ca)))) (q (q (q (w 0x61c3c1814a80b7 0x2d043a183c30032 0x9440287ed00b6 0x3c008800d007a) (w 0x29b202ec00301ca 0x1a4c33f891f006e 0x4c43a686e1099e 0x1744be893d0da6)) (q (w 0x52c0cf81a90346 0x164430781870b66 0x1cf4397802d000e 0x1d0c1e1800301ca) (w 0xf401288050fda 0x4400c80af1472 0x16c5a0800f001a 0xe841fb85d88007))) (q (q (w 0x360688886800f 0x3e3528551144d 0x2132008c3c90005 0xe3c1ed40198efe) (w 0x9c43594025866e 0x15d43da402d8d5e 0x223a01bc0310066 0x12d44e58b51161a)) (q (w 0xf615486710ce6 0xf6c1ef82950e15 0xb417a888e80b7 0x13242ad89f11292) (w 0x1a0c279405d934a 0x229c1ed40db89d6 0x5ec286838681cb 0x135c26a87ca821f))))) (q (q (q (q (w 0x122406384f10362 0x1a4c5d9863505d6 0x44e19a80cb0b42 0x1a2c2ee8aa109e1) (w 0x1a4c31588c1124e 0x4ca09cc0cb0b42 0x18d424484f109aa 0x19840ec81391766)) (q (w 0x32c2d08693010e 0x1f2099c5df066a 0x1a2c26a80c70362 0x197c2788003120a) (w 0x2ecc31a81130912 0xcd406585a10d26 0xf5a089c9fd0266 0xa0c0b7814102be))) (q (q (w 0x23c42ec865f03f6 0x644278840307de 0x8fc34582bb0f5e 0x230449382e116ba) (w 0x1a4c44380290c56 0x44c19a80cb0b42 0xcd406586348267 0x31c0d888948273)) (q (w 0x1a4c34584d709aa 0x50624484f0818f 0x2af40998b230271 0x16843498113018e) (w 0x174c025820e818f 0x120c17583f902a6 0x168455e868b00ce 0x1a402588e08227)))) (q (q (q (w 0x1752099c4890806 0x12c20c81530bf2 0x44c034829b0426 0x168419a88950266) (w 0x34444380cf0192 0x31c16d82b90d16 0x210c58288508227 0xc0a09cc9f11382)) (q (w 0x4e440c884d01be 0xa7c0ba83d7072e 0xc2d582b5056e 0xec3d285af08ba) (w 0x27240df81d90ba2 0x33c034804b0536 0xae419a80c701a2 0xee59785df0576))) (q (q (w 0x2bc2338a130d75 0xf6209cc68b0d12 0x144c233414b88a6 0x173c2d781390296) (w 0x33c02589c90ba2 0x18cc3d785e30536 0x2cbc01d862f1356 0xad415b82b9066a)) (q (w 0xbaa01dc5df0576 0x17442e682090532 0xa09cc62f066a 0x2cfc03fc08100fe) (w 0x249431781390b5e 0x13c406782db0096 0xec03384830916 0xae434586890d26)))))))) (q (q (q (q (q (q (q (w 0x272201dc5df0576 0x31c2e780cf0096 0x102431786350fa6 0x31a040c5df0912) (w 0x1394492400d801a 0x20400689ab0bc6 0x3619a803b0912 0x178c12d80cf0265)) (q (w 0xcd424489ab0c66 0x19b405784668077 0x10640a985d51786 0x84c105804b03b2) (w 0x2492040c6330536 0x33c04040c78916 0x31c31985e304b6 0x1a2c19a803b1356))) (q (q (w 0xaec15c8689112a 0x18ba01dc00d0226 0x3601d800d0226 0xcd45128b2f0cb9) (w 0x1a4c26a8a968077 0x1f403f4081801a 0x3240d8808100fb 0x1a4c19a82e516d2)) (q (w 0x1ad402e407f801a 0x212c43788851762 0x1e6c3ff87d11102 0x2cf44d7405d8d36) (w 0x135445b862e8103 0x31e006869300fa 0x1a4c06484d709e1 0xf34576805c8227)))) (q (q (q (w 0x175c2ef804b0412 0x17ec34684d3049e 0x1694271819d0c5e 0x31c00b81d50362) (w 0x183403f836506f2 0x122c0898693066a 0x2494006803b0912 0x36006803b0916)) (q (w 0x176424831f1029 0x1fe26d84d900f9 0x31e40c831f1099 0x44e2eb84af0cd9) (w 0x4ce034829b11c5 0x2c2209cc20307c1 0xebc001414b82c6 0x5be53c827d02bf))) (q (q (w 0x68632f86610005 0x220a0d3c1651611 0x96c0db41dd8e8e 0x80e242863283f7) (w 0x204a110c60f0ce1 0x13b2119c8190c76 0x8f634980d10a9a 0x77c1158661050d)) (q (w 0x166452641df8006 0x19541cf86b0847f 0x93e31f877e8493 0x218c4328ad910bd) (w 0x163c2ca81ce84b7 0x1904248867084fb 0x3ec04f80c0850f 0x16941d0409f81f2))))) (q (q (q (q (w 0xccc5a140c1802e 0xb16162807c852b 0xb3e2b6856f0005 0x1f2062c0c500f9) (w 0x1a9a15cc2b90576 0x14342c542bb871e 0x9e400142d382f6 0x24b42d586bd0ada)) (q (w 0xb3c4964279876e 0x20ac053881e85bf 0x207a175c3b70756 0xbce17580a70bca) (w 0x194417986bd1055 0xf6c175825515f2 0x5ec40d82eb07be 0x9cc14e42eb900e))) (q (q (w 0x92c1ad4273857a 0x9ce15e83d704e6 0xc54516832505d5 0xeec00142eb9036) (w 0x15843d042f38d7e 0x86c38c872b00ea 0x3ac01c42f5892e 0x216c151883c8073)) (q (w 0xbe62238b2a81d7 0xc0e33186650005 0x482189cbc11031 0x17b41b183890162) (w 0x2e7c3358b2504fe 0xf041e786bd0962 0x169403e40b1857a 0xd4e34489890b46)))) (q (q (q (w 0x180a1c3c2a10cfd 0xe2655a87d3138e 0x2cd21ccc0cf0d71 0x95c034439f84ee) (w 0x122c1ed83d90276 0xc2c13a82de8277 0xc32f880084af 0x5ec286858284eb)) (q (w 0xb1616182c48743 0xf6a13acabd04e9 0x1f21cfc3e1073e 0x62a1d2c90513fe) (w 0x11c445418b82f2 0xeee50c82de875f 0x3b2077c01301dd 0x4c09040ed8026))) (q (q (w 0x5600a81208027 0x1f204ec09d00f9 0xb0403e40b38166 0xb0626b807c8243) (w 0x1f208ec11d00f9 0x45c03e40c38186 0x1f6064807c822f 0xb02064c2bf0241)) (q (w 0x2bc51b412189aa 0xf0e44480c88583 0x2a72142c4d90509 0x5842b843c98552) (w 0xa1e2c78286879b 0x2b2058c0af0161 0x2dfa1e7c5a30b4a 0xcbc1ec43e38056)))))) (q (q (q (q (q (w 0x1a441f343f7876e 0x104e2d58ac28813 0x224a21ac2cf1226 0x22ac1f5896f0aba) (w 0x1e143f38bbb055a 0x132442988550c72 0x152c2c2445390a2 0x114c406850902f6)) (q (w 0x104c42b848f015e 0xb7c167883f086a 0x941c3882e8827 0x524229402582f6) (w 0x20fc012880d1452 0xee442a8591125a 0x2bc42884c910ae 0x114a0a4c4131556))) (q (q (w 0x2144264885311aa 0xe1c012880c870f 0x215c1dc88550b22 0x2aac05788510992) (w 0x960a485570826 0xe1e0bd833107bd 0x23fc40f895f105d 0x2ddc3654435969a)) (q (w 0x10d42bc86a507a6 0x9e457a8283070e 0x183c0a48025107e 0xee4041808710aa) (w 0x215c2098aab10a6 0x16fc17f40258d1e 0x280403e41498cf6 0xf4e0b180ec8507)))) (q (q (q (w 0x19fc48382cb0d35 0x131416f44138b1e 0x114e28480da886b 0x11961b989d10d39) (w 0x119e18c82a101fd 0x2e62245c9790615 0x10ce2bb84e90866 0x12464b9815d0029)) (q (w 0x4e248815d0025 0xca41d588fd1132 0xb3c36043838706 0x126615a87548923) (w 0x126e1d983b50005 0xa254c5650e7d 0x4ac07d427784ee 0x12d62848a16895f))) (q (q (w 0x13561cb86cf1291 0x276226bcb1d1415 0x30c08144d98a62 0x1acc0a889a68207) (w 0xcb61968a6a89b7 0x9be2e2826f0b81 0x13242ae80dd09fd 0x13ce15a809689d7)) (q (w 0xa72290c3ab0bc9 0x5d41ed83df0716 0x1aec1dc82ce8a87 0x4822a6c6bd0a8f) (w 0xb122acc687033a 0xae4346455d802a 0x220402f887c8adb 0x2ce43968b3680bf))))) (q (q (q (q (w 0x2fc0008bbe8adf 0x2fe19b87d48003 0x95414e8af915e9 0xcc40bd838707b6) (w 0x1a2c2744255876e 0x27c4441429d8d0a 0x137414583970ae3 0x132449f887503b6)) (q (w 0x1abc441428b90c6 0x177414d86371272 0x10141f780cd00d2 0x76c198829d09da) (w 0x32434586850d12 0xd6444043ef82f6 0x9c1f7852d0a96 0x21d41458509056a))) (q (q (w 0xa2e43184c9127e 0x1340bd85091285 0xa2e19884c90516 0x13fc1b2867d05a1) (w 0x2e41d582730646 0x41c140883901aa 0x5ec2848477020a 0x2bc1988827009a)) (q (w 0x2de21acc28b10da 0x76c357863713aa 0xfbc205850287df 0x269c43a802704be) (w 0x2d7a12fc88110c6 0x544188847f03b6 0xb43598a8d072e 0x35446c803f0d5e)))) (q (q (q (w 0x1424289847704be 0x218c3fd87cd0662 0xa2c43680af1106 0x2edc43b403f86b2) (w 0x220431c887c84bf 0x113c43c428b90ee 0xfbe06f894886b3 0x18ec435444f908e)) (q (w 0x1f4172447790da 0x37406c889089ff 0xefc1de80028ae7 0xb1434643bd86b6) (w 0x15e656c886e8aef 0x2084419896b10a1 0x4a409680fa8b37 0x78c5ac830c8253))) (q (q (w 0x16be53789c4861b 0x16fe2ca82af0cfd 0x170e15a832916d1 0x2d1205fc50b017d) (w 0x177c2e3c1db0786 0x173e00480028b9b 0x19da2e9c9ff00f9 0x24c3fd85d58c36)) (q (w 0x42c1a645e58122 0x8544b08348869b 0x6045c045ed8c0e 0xd3228ac515099e) (w 0x10ca1a6ca4f0bde 0x18641a644338af6 0x145433f434d8b3e 0x17941b582a3069a))))))) (q (q (q (q (q (q (w 0x1a74298843708f2 0x233c2f2836b160e 0x273443687cd0f2e 0x161a1a6c0af06d6) (w 0x124409fc13f094a 0x5a41ca82cf0006 0x16c1ed8b4d0536 0x20541db817b070e)) (q (w 0xc6419288271092 0x27341a683150646 0xdac34a82c7067e 0x24b4505843a80b7) (w 0x286421d41698a5a 0xa641ef817b1026 0x1a740b482cf0772 0xc54191832505d6))) (q (q (w 0x26745bc4169858e 0xdac5bc434d86d6 0x166428885fe886f 0x19fc0c286cd0bfa) (w 0x1b8446780370a2a 0x1c640008acf01e2 0x1b5437c82d10dca 0x235c58384790bca)) (q (w 0xdc434e8a950546 0x1643a8853306d6 0x1a745838479152a 0x235c1b885e506d6) (w 0x16ac00140f18546 0x16ac3318002830b 0x2a7c43a42d18a9a 0x24b44c180f110da)))) (q (q (q (w 0x5a41a682cf086e 0x2bc1b582a300b6 0x3c64ce82d080b7 0x2c1c151851514b1) (w 0x20b4c36b0d3a 0x1b5437286f90e32 0x4bc50387e10bd2 0x2c1c34e832508f2)) (q (w 0xb5400f898f0bca 0x1b82000c2a306d6 0x842f2853102d2 0x91c1b5869d08f2) (w 0x1b420b4c001160e 0x19fc38c84cd0996 0x8436985ad0bfa 0x4945c08181048e))) (q (q (w 0x842f282a3150e 0x1a7423c8001048e 0x2a943e68b0706d6 0x655287cd02d2) (w 0xea0b4c5391415 0x2f429182b908b2 0x2c7448540bd89a6 0xa6c034418180d2)) (q (w 0xde415b8b68848f 0xae401d42d1866a 0xd3615a84de85ab 0xc3a21bc6db051d) (w 0x10ee2d085dd1676 0x137e07d83370fad 0x1ffa277c40309dd 0x244049838f0baa))))) (q (q (q (q (w 0x13e619184f88a23 0x1ffa28ac32314e5 0x167e4fe857b8bca 0xa14001848913d9) (w 0x2dc08a811d0236 0x3e208ac35b045a 0x24c2ea428581be 0x1a4445245ad8122)) (q (w 0x2e6c17445d58ffe 0x17562ea859f0d26 0x1a4418a838f05c5 0xe3c19b82e28bcb) (w 0x23404780fb0fae 0x179434885d50172 0x23c18a84de8bcb 0xd945b480b9011a))) (q (q (w 0x1ffc2ea84250da6 0x1bc027859f0bca 0x144029806b00da 0x13e627c87de89bf) (w 0x2c6421244df89be 0x13c26f819f0b3e 0x14c035806d00de 0x33c58845d580a2)) (q (w 0xc7419387e30fae 0x1ffc26f819f14e6 0x14543ef45d58baa 0x137e26f819f0baa) (w 0xc743ef82b50fc5 0xa1228ac4df0646 0xad43f1808d011e 0xa163eb84df0a2a)))) (q (q (q (w 0x1fea26fc40309d1 0x27842eac60d0cee 0xe3e0488093071e 0x67c36983650839) (w 0x13c035842514e6 0x144037805300da 0x1456142859f0a2a 0xcdc28a838f0ffd)) (q (w 0x1e8a142c4f9050a 0x1a4c1cc438f856a 0x324201829c89f3 0x138c0da8b328a2b) (w 0xad40dac0cf0d26 0x4822cfc2850fb6 0x167c271c4e30362 0x167e14287db056a))) (q (q (w 0x1374373876f0191 0x16840ed85dd004e 0x102c2ef8a908bcb 0x76c2d085dd122a) (w 0x18ec31f87f70fe6 0xa143ed808d0126 0x2d3424845ef8c6e 0x18dc2f78803076e)) (q (w 0x1f6c0bd87fb151e 0x131424845fb850a 0x17bc40145fd876e 0x1f6c15a86370bfa) (w 0x1fea2fec7fb050a 0xc943ef85fd0cea 0x24404985fb0fae 0x183c20487f68bf7)))))) (q (q (q (q (q (w 0x24c2d686770ffe 0x161a2d6c7fb0122 0x16b43ef45fd91ea 0x16b62fd87e30632) (w 0x6d22f7c5ef151d 0x35407c41b589c6 0x144628887fa8bf7 0x67c3ff8b4f0ff5)) (q (w 0x144417282e10d22 0x25142c780fb0172 0x23c02780511222 0x1bc036806b00a6) (w 0x1f6c19585ad011a 0x17ec3eb82b5050a 0x1f5c2d6808d011e 0x10d43ed408f8b3e))) (q (q (w 0x17bc3fd4435850a 0x1fba21ac4351006 0x164451a84c90a26 0x43ff83e7084a) (w 0x10d434282bd0fce 0x1ac029804f00a2 0x23c3ef806f00da 0x10d619d8a82811f)) (q (w 0x58c26b829b06a9 0x5ec0878b0902ca 0x1a8a0b1c0470676 0xd5604880930baa) (w 0x18e440185ed0fed 0x2a3c30686370c7e 0xaa404880930cee 0x22fc3fd808f0fc6)))) (q (q (q (w 0x1a3c1aa8365114e 0x184c40143558af6 0x1fec33a86370c7e 0x24404983550fce) (w 0x1094307867686ab 0x24c02885d70b42 0x1b40358053009e 0x1fcc2ef809100de)) (q (w 0x13e14287db06aa 0x1fec0278637151d 0x17742d087f6809f 0x2a3c33b86370c1e) (w 0x2614217840b0ff6 0x1fac048808d0126 0x1a1c003404f809e 0x16a40f386bc800f))) (q (q (w 0x245c40181970c0a 0x13c0df808f0b76 0x1f9a028ca8f0c6e 0x1af41cb8a2b0762) (w 0x6fc04787e30b5a 0x3144934053809e 0xa8410080690fbe 0xbec22e8bc308aa)) (q (w 0x16b41cb816f06ae 0x7540df808f0fc6 0x168402782850fb6 0x10243ef406b844e) (w 0x13c0df82fb0542 0x1b62d6808f0fc6 0x1fbc28d852d1135 0x1be1ae8109022a))))) (q (q (q (q (w 0x1ab4037868507cd 0x180c221806b00da 0xdfc31b85a10c0a 0x6fc40187e50fce) (w 0x16b404787e3009e 0x1ffc02887f300a6 0x1834307861b0fee 0x24c54786770c6e)) (q (w 0x2c9a027c7fb0122 0x146108821303aa 0x24444bc83cf05c9 0xad40ed89af0656) (w 0xcc01a891880a7 0x1b636a832080d7 0x29a2037c5a512f1 0x32c101408d898e))) (q (q (w 0x27f415d80cf066e 0x152c284817b0b16 0x1ec419185bc811f 0xc9c2de408f811e) (w 0x24449287b08123 0x23e2a5808f0f52 0x1ac3e2800d0575 0x23e04787ad0a96)) (q (w 0x1f044fe86fb0f91 0x23c3d882a30a26 0x1a3c2a589990f72 0x1ea40b580f2811f) (w 0x1c9c0b485870172 0x13242ab87c10a72 0x140428184b307f6 0xc401a842f085a)))) (q (q (q (w 0x274a048c7bd005e 0x22b40b487a9064a 0x155c3a287e10f82 0x11c425d867d0992) (w 0x10bc21685010a06 0xbc0188765006a 0x13c04787d100e6 0x1ef404886930f62)) (q (w 0x1ee4013803680e7 0xfec21640378002 0x1a4c017803509d2 0x36c2db85828123) (w 0x24629c84e90122 0xc944e9806d01f1 0x1c4018876506e2 0x13c04787d1005e))) (q (q (w 0x1ed427987c880db 0x1eb418a831f017a 0x1c9c05c8b3901ee 0x1ea403687b10d26) (w 0x1f0429c80910a12 0x131c33e84c90aae 0x140c1fd84b3096e 0x1cc216842f0a02)) (q (w 0x1f440178031006a 0x1f12036c7bd011e 0x23c3e8806b006e 0x2e435485e2806f) (w 0x3e407b855702d6 0x1ea4046823d0a06 0xdc3d88487066a 0x141c0178031006a))))))))) (q (q (q (q (q (q (q (q (w 0x1d34543403580da 0x19e426481270d32 0x1d9453480f901ee 0x23c3e8802f0062) (w 0xcc0fa81a9009e 0xc601a87ad005e 0xc43d4864f1421 0x1ec4036808f0fa2)) (q (w 0xde01a87ad0b7a 0x23c3e8861b0f99 0x33c19b82e680e3 0xdc018868b0f52) (w 0x7d4349819f00e2 0xcc01785bd0f62 0x185a017c0350f5a 0xf0c0ed84dd00de))) (q (q (w 0x1ed43d485df008e 0xc8c18c83250f5a 0x1b403587c50f62 0x36a018c02f062a) (w 0xcb459784070a92 0xad4036850b019e 0x1b4c3e440338062 0x21420d83650876)) (q (w 0x177c04081db00a6 0xcc3d483270f5a 0x1f4403587c5056a 0xbc18a806d011e) (w 0x1ea2019c0310d26 0xc7418f87ad090e 0xbc01880330f6a 0xbc44f8402f80da)))) (q (q (q (w 0x9dc1ed40319292 0x13ba019c5ab07c2 0x16ac2c44035819e 0x14e2ad8a04806f) (w 0x1a2c342850b0069 0xb6401940358572 0xdc2a6810104c6 0xce0bd82b9066e)) (q (w 0x162459980ef0165 0x2d9c05f838b02ca 0xd40bd8693019e 0x2d9c3548b2e806f) (w 0xd40bd850d006e 0xd601a8b66806f 0xd241a781230149 0x1a6430d81dc80d7))) (q (q (w 0x177c2d0827480db 0xc3c1e9830a80df 0x1ce01782b280e3 0x2364118ad9104d) (w 0x1c92047c04f1125 0x2532048c02f009e 0x13c36e4093809e 0x2ce02788ac814b)) (q (w 0x16205ec04f0dc1 0x13c3724059809e 0x31602786d4817f 0x1d6017804f00e9) (w 0x32e017804f0dc5 0x3be017804f0dad 0x3ce027802f0dd1 0x406017804f0dd9))))) (q (q (q (q (w 0x426017804f111d 0x1b3208ac02f1151 0xbc2134123805e 0x160178004824f) (w 0x29020b4c04f150d 0x232a0b5c04f005e 0x13c56a416f805e 0x6a60278958832f)) (q (w 0x133a0f3c02f0ee1 0x13c0a641f5805e 0xbc03b414d805e 0xbc5794077809e) (w 0xbc027810a8403 0x13c01789348217 0x13c017847e8407 0x98e02787728427))) (q (q (w 0x253a13ac04f0dbd 0x13c08c4277805e 0x38e02780e28233 0x47a11bc04f046d) (w 0xbc2af411f809e 0xbc18b4285809e 0xbc00d42b3809e 0x13c022401b809e)) (q (w 0xbc01e4045805e 0x13c17a403d809e 0xbc1f142bb805e 0x13c1d342d9809e) (w 0xbc17c42e7805e 0x13c2b942f1809e 0x13c5aa402f805e 0x37c18d8300809f)))) (q (q (q (w 0xbe608a80a485eb 0x1402112c22500d1 0xc6442342f785ee 0x4c40b44301906e) (w 0xc5e0d882d08617 0x36a18dc6db0ce5 0xf1c00843218a16 0x4840ea80c08023)) (q (w 0x4840f080068183 0xd263868108800f 0x54a1a7c68b09c5 0x42c1a541538b46) (w 0x168432f860a8697 0xd5e03e84ec86ab 0xcb2086c3390219 0x1cec052432d856a))) (q (q (w 0x1c615f80708673 0x4bc257418f831e 0xe9e33e82f6857f 0xf0e08087110399) (w 0x8141ad83cd0ab9 0x18f41784205815e 0x18615b806085e3 0x2921adc9cb04e9)) (q (w 0x191408443c784ee 0xf4e19989ea879b 0xf8620384bd0881 0x83e10782530421) (w 0x83c0e980e70205 0xf8403488bb0806 0xeba081c0470666 0x39c187420f81d2)))))) (q (q (q (q (q (w 0xcec0bb42118666 0x94e191895682ef 0x1dea187ca130005 0xa9415385b5000a) (w 0xcbc2e340058cf6 0x3360668176854b 0x38a0bbc3370839 0x72c0d440e3847e)) (q (w 0x8fe08a87068397 0x422009c1370025 0x32c38241378e12 0x45c1ae40cb82da) (w 0x111410b82f8822f 0x17c42f982af0892 0x42c03942af8cfe 0x5cc074810480e7))) (q (q (w 0xbe601682e682e7 0x2142199c0750e3d 0x20ca0e0c80f0382 0x20aa1d7caa500ee) (w 0x22da1f0c821015e 0x2e406d43e3856a 0x246413783c28813 0x19a40c2426f8b1e)) (q (w 0xaba0c2c54d0cce 0xd5a157c67f0562 0x25e21abc1210d26 0xb0c53143098612) (w 0x3f44d186708587 0x103c0e743c388f6 0x103c15582fa883b 0xe9634983a4881f)))) (q (q (q (w 0x11dc31f85e510d1 0x1acc31b839710da 0x155c16788710d5e 0x16cc166869a884b) (w 0x21b4213c58f0c36 0x21441d589f710d2 0xc5419188210002 0x83a216c3191086)) (q (w 0x10b4419417182e2 0x48447c8356841f 0x186c436442d8d26 0x23340138868885f) (w 0xc2c122836d10a2 0x11a421786990d36 0xc7c42182b50076 0x83c3c58509101e))) (q (q (w 0x6c44da8b688887 0x110c2a4842d062a 0x83c15a842f0076 0x2ccc1c5810c8363) (w 0x43606781b50d16 0x6c4421831f101e 0xb4a0d8c20f0d26 0x1345978b1d0986)) (q (w 0xe644b4834d04b2 0x210c0bd80cf0a12 0x2084193831d101e 0xc5410786930362) (w 0x36c203804c8363 0x5ec067850912d2 0x83e1c58b1d165e 0x2ea40c7c18f0859))))) (q (q (q (q (w 0xafc0b442598d26 0x287434d869d0486 0x964283885d0082 0x6c43c58ba9033e) (w 0x11a458e86930652 0x7c40b64243901e 0x37434e812b0a66 0x217402080fb01ee)) (q (w 0x5a206ec1b10a0e 0x21b455d869d0256 0x6c43c5804101f6 0x174421041f188d2) (w 0x1b0c220858100e2 0x7c442e84070986 0x5c1bc88510652 0x90c05c80dd085a))) (q (q (w 0x2c741b28469101e 0x83c0248b2f0716 0x63a0f8c3291042 0x1c120c7c5490652) (w 0x9040a2816d018a 0x287407b812901f6 0x141c06e885d0082 0x6c43c58469031e)) (q (w 0x182206ec19f101e 0x354188849b08ba 0x169c0df80fb81ee 0x21744358041166e) (w 0xca40d885071632 0x21ac2d380fa8253 0x10459b8b19037e 0x21b207dc3290362)))) (q (q (q (w 0x100c274852d1252 0x93409480fb10ba 0x2dd4090807d03f6 0x203c05c819f01ba) (w 0x7c4535834d05c6 0xca415a86931042 0x3ee3c1886e81bb 0x4a6122874d02d1)) (q (w 0x2c6449e81458262 0x63e3c589cd0b22 0x1e2c49481450d35 0x21a4483858f0c36) (w 0x3ec0c7886b1362 0x51e0a3816c828b 0x3ec0a28ad910e1 0xe5c4d780dc82db))) (q (q (w 0x19c53c8606831f 0x6d41da845501da 0x20400689110076 0xcfc15a80dd135e) (w 0x63c35884770c6e 0x21c407d816d10d2 0xe0c42840dd828a 0x15c29940dd81ba)) (q (w 0x1a6434d813106ea 0x1c8c3a4861b058e 0xe8c48089a501e6 0x51443880dd1086) (w 0x5ec47b40ed81f6 0x291c0e080d5066e 0x51443881b1067e 0x3b406e884301f6))))))) (q (q (q (q (q (q (w 0x153443840dd90da 0x181412588c081db 0x21bc43486a70b42 0x183430d863f08ee) (w 0xa2443686770cea 0x1fc44fe886a81f7 0xeb40af414590da 0x153c24286a682bf)) (q (w 0x21c41cb814482db 0x1fc443541458a8e 0x1942a786a7110e 0x161c0bc8886831f) (w 0x76c42141b18d4e 0x166c1fa85dd0eda 0x230403187b310a2 0x21ac2ab85a10362))) (q (q (w 0x21a40c787f10d66 0x2702031c0dd11be 0x155c421894b096a 0xebc42886b30756) (w 0xe5c06e88330f16 0x514438886d10de 0x16843df41b18a8e 0x57c23b849f097e)) (q (w 0x21a41d788510d62 0xe5c06e878b11be 0x151c438814510de 0x161a0a2c86d0362) (w 0x4ca0d8c17b084a 0x1544460854f0722 0x76c45088688267 0xc0cd829510d6)))) (q (q (q (w 0x214442e80a70532 0x130c242847d10e2 0x9e41bf8391097e 0x5ec1c383db01ca) (w 0x51406e88330662 0x11dc144867483e3 0xdfc0ba819b07be 0x121423e816d0006)) (q (w 0x12cc0a28067097e 0xf640bc8246841f 0x822072c8a701ca 0x19c14c81d7037a) (w 0x21c20dec32f01ca 0x12c0de8491041e 0x37419780e50986 0x1a20dec1f1028a))) (q (q (w 0xf74435817914aa 0xaf40b680fb030e 0x251c438859b06fe 0x37441981bd1042) (w 0x8a20dec4b3028a 0x5142cd837f01f6 0x297443541d781ba 0x11f41bf88510336)) (q (w 0xf6c14c829b090a 0x5ec19d83df01ca 0x6f40eb8843028a 0xf44107419b8966) (w 0x6f40eb8299114e 0x75e25980fb0966 0x18b443584770441 0x5e42bf80690d4e))))) (q (q (q (q (w 0x5b6259816d07ba 0x75c0b6837f0381 0x210c0a288710336 0x21420b6c54d037a) (w 0x374419805b0c26 0x15e202dc16d10de 0x66e02d887102da 0x12cc0a280fb07b9)) (q (w 0x16c34d836510e2 0xd7a07dc16d10de 0x89c24f8463002a 0x173a0dec0690f66) (w 0x5d40de84bf090a 0x1a6c1b280fb02f2 0x21440a285a10c36 0x21bc06e878b075e))) (q (q (w 0x21a402d887102da 0x11dc4d040fb8336 0x21bc25980fb10d6 0x16e0b6805b10e2) (w 0x112a07dc6bd10e1 0x167423684970672 0x19c20b6c5f30bea 0x27bc0bac0b303ce)) (q (w 0x1bac1b9816d04d2 0xdc44e689370fe2 0x21ac30880ed08ee 0x5b606e88330f16) (w 0x1ac44f7831b02e9 0xc2a0bac78b0d5e 0x28c410419b8f16 0x28c55641bd804e)))) (q (q (q (w 0x210c23380750e3e 0x21a40cd8473037a 0x5d431f86450c8e 0x374419869b0d32) (w 0x1e2c1d788510c36 0x3c40b6419b81ba 0x6f61b988ec82db 0x21c40de83710335)) (q (w 0x5b606e883302da 0x66e0b689fd10dd 0xcbc19d81c11085 0xfec34785ae837b) (w 0x70643585910d92 0xda4249816b031d 0x884357836506ce 0x153c07684770382))) (q (q (w 0x5143c580e508d2 0x66c435816d10de 0x37441988510546 0x3b60a280fb037a) (w 0x20cc07681871041 0x3b60cd886b01ba 0x5ec0998b4d0361 0xc944218821101e)) (q (w 0x20cc18a83190646 0x5b4437805b01ba 0xaea076c0ed01f7 0x18c4a088c704d2) (w 0x1b2435781a5035a 0x183c23b80fb0b66 0xdfc2a688710b22 0x66c43580ed067e)))))) (q (q (q (q (q (w 0x20cc02d816d10de 0x1a6202dc86d01ba 0x18e3068a490616 0x5d2076c15505cd) (w 0x1a641b8869b06e6 0x16c31b80dd1066 0xe5c3f840fb90da 0x2304443848110d6)) (q (w 0x161a099c86d0aa2 0x16c31b8133162a 0x183407d886f10da 0x99419984368267) (w 0x185433980fd02aa 0x21ac0c386eb0fe2 0x20cc0998179110e 0x21b402d863701ba))) (q (q (w 0x4ce30680fb10de 0x19d4358828912cd 0x161c1bf84b3037a 0x21b402d86370d4e) (w 0x26041ee41458266 0x51446083910536 0x57a0a2c05b0c6e 0x21ac52a8b630956)) (q (w 0x1a9c34088c1030e 0x166c1bf89c308de 0x37441981451042 0x516099886d00b6) (w 0x214415189fd0381 0x152c353836506fe 0x5140bd880f064a 0x4cc43680dd1066)))) (q (q (q (w 0xcc415e830c8267 0x21bc30d80fa828b 0x21c207dc86d0266 0x28ba099c0fb030a) (w 0x19cc1438acd1592 0x61c30786c90be2 0x26dc047416d95c6 0x50c1f584150542)) (q (w 0x21ac1dd83031086 0xb04459891b02da 0x18dc06e88330f16 0x21a407d887100b6) (w 0x5b207dc86d0266 0x1994434886b0b2e 0x37441982cf0cd2 0x3ec436805b0c6e))) (q (q (w 0x16c31280fa81bb 0xd8a02dc0dd10e2 0x4e15e83bd0026 0x48434984df06ad) (w 0x3ee158812281bb 0xba41728335036d 0xb9a099c379056e 0x944102416d84da)) (q (w 0x1a8c46085530aaa 0xdfc4fe83b11332 0x244c17941758d1e 0x52428041799556) (w 0x63e1fd8a748293 0x66e0d482a7136d 0xaca0d6c5a90e81 0x2ebc58541b194e2))))) (q (q (q (q (w 0x7062d482c2837b 0x75e25884a50b05 0xe7a09bc1370435 0xb6c2e941398272) (w 0x7c6057805a83cf 0x170a0bfc1eb02fd 0x1ca0f5c365033e 0x1ce0548449088a)) (q (w 0x1964054c0ef0eb9 0x45e162811681df 0x17cc4128afb106d 0x9fc0094205932e) (w 0xaf40578799164a 0x4e04180870782 0x104417b40af85be 0x63e0c784e88413))) (q (q (w 0x16a107ca891101 0x148c02d421b8a56 0x89e2d08bc68443 0x3a114c68106a5) (w 0x193409d400f8d1e 0x90e19585c88277 0xef2123c3290931 0x177c152424b857a)) (q (w 0x33628580cc84b3 0x2b920a2c49b0289 0x8411b42658766 0xbe02a802e846f) (w 0x22d2108c0c90421 0xc1c184426d864e 0x606283818084ff 0x13f2008c0111649)))) (q (q (q (w 0x1940c542958a9e 0x62e251843280cb 0xca152c33f1659 0x142c0814033856a) (w 0xa0e34982828207 0x150a139c33104e5 0x142c0b142b38106 0x95e15a825682c7)) (q (w 0x16a15fc4d300b5 0x116402d407f80fe 0xb0e230805a8583 0x16a169c45f00b5) (w 0x14ec02d42db8a72 0xbce29e805a85c7 0x16a17bc56700b5 0x151402d43038ad6))) (q (q (w 0xc2622b805a860f 0x16a08dc11b00b5 0x47402d431b88b6 0xc76292805a823b) (w 0x5202dc52900b5 0xc1413f40158a1e 0x9ce1d5827284ff 0x95a182c67b074d)) (q (w 0x10dc14942578652 0xcc616d82208527 0xce62d281e10915 0xc9413d8001102d) (w 0x2bf41e2427b858e 0x25544044353862a 0x155c1ef817b06af 0xb3c1dc81f10992)))))))) (q (q (q (q (q (q (w 0xd8c19d835686c7 0x7c426485570532 0x15321abc82d059e 0xd5c41a8b650c6e) (w 0xd5e35f81851742 0x134410b823f082d 0x17cc45588cd12b6 0x27a45198a4f0cfe)) (q (w 0xf9c417899b106e 0x53c1d88ba1106a 0x1df40f88357030a 0x2a045514217905a) (w 0x4211fc1f113fa 0x4040ab814301aa 0xd1c10c81230256 0x146441782b1055e))) (q (q (w 0x111c22480731406 0x16cc10a818d0476 0x7c430785f31282 0x19f433d829f0efa) (w 0x12c431b855705da 0x4649683b70d7a 0x85c00883bb106d 0xa641a94011847e)) (q (w 0x1c52039ca2d0772 0x199c2ee8a7b0942 0x202441a817b1362 0x22e407181bf0b1a) (w 0x266c2478a2b0cfe 0xec457082cf105e 0xd5c41d83970772 0x20b43be88390022)))) (q (q (q (w 0x285a071c1f10992 0x55e26081238a1a 0x19fc00dc5990035 0x2b844cd81571062) (w 0xf14416877d0762 0x13240718073059e 0x5e441a415783e2 0x1cc167835702ae)) (q (w 0x24b4039c83901c6 0xabc298838081c7 0x1df4008883b13d2 0x20d42cb8a331072) (w 0x7c426483bb106e 0x38c1678013105e 0x49a008c18500e6 0x7d405e401381c2))) (q (q (w 0x8845da805a80e7 0x1a8418388a681c7 0x9a409b41578d46 0x5e603f8220826f) (w 0xc0c1ae868b0639 0x76c005418d8236 0x5e617981788017 0x216210bc3591105)) (q (w 0xbaa10cc84b015e 0x236211dc2c70646 0x28b4023817b0296 0x162a0a5c50d062a) (w 0x69c091423f9182 0x11c28688d902f6 0x48e1e28a2d062a 0xa6c09e837d0729))))) (q (q (q (q (w 0x130c072835307b6 0x143409181070296 0x28b4023831502f6 0x23b442540e5878a) (w 0x4140d385848247 0xf1418a854b0a12 0x4f61b281af0246 0x52e4bb89fd0601)) (q (w 0xc5402883d50279 0xf9c0894051945a 0x8d2089c1850d0a 0x67c089819d13fa) (w 0x28b40ea85a50296 0x1762089c37f035e 0xa6014860909f6 0xc045be863b0ce5))) (q (q (w 0xc5410582890052 0x2e940d780e5145a 0xb040bc4029830a 0x1fc44f881670602) (w 0x4f65d283970796 0xa434085090529 0xd4c0ff88a7078a 0x44c0dd8231027a)) (q (w 0x229c1c8837f030a 0x48c0d78051145a 0x1fd2014c1af06ca 0x6541a98083010e) (w 0xa640ec820b164e 0x5ec51683150052 0x22841804029878a 0x2114072852713fa)))) (q (q (q (w 0xd9401481af0246 0x1461b281228053 0x27f450585570f11 0xdfc2a58185174a) (w 0x3942f083c500a2 0x20fa014c8490052 0xf6c1d8812306d6 0x20b418a869502f6)) (q (w 0x1460d78029078a 0x694164834b107d 0xec41ff83fd059a 0x1b244bb8615072e) (w 0xd0c18086a50276 0x144425800f0d1e 0x20b43c0831503e2 0x6bc01480e50a4e))) (q (q (w 0x2cc1b9869a801f 0x186c1498677096e 0x2424079871b0212 0x28b40f486b10c8e) (w 0x149c42587e10f02 0x3c5d2882d01ca 0x3c5d28565035e 0x1460078ba50d66)) (q (w 0x183433b84b30bf9 0xa2414d88c10d4e 0xa4516805111c6 0x5ec0d7800f174a) (w 0xe5c1ed400f878a 0xc54014817b001e 0xbdc110400f878a 0x180a028c2d30053)))))) (q (q (q (q (q (w 0x974471408385a6 0x5642dc40878536 0x254c1ff871d0b2a 0x44e12082750526) (w 0x98c3a780770a65 0x20ec41e877d018a 0xc3a091c4730262 0xa742c180c313ce)) (q (w 0x1424116812101b6 0x120c244860b1192 0x8e455d8069105e 0x16843c984b30246) (w 0x18dc0bd8af10c5e 0x1a6c1b286990a5a 0xc6400881af1076 0x44c33b860d001e))) (q (q (w 0x7a434c869b0262 0x191c41d877d0c1a 0x3c18c8011107a 0x48e29381af145a) (w 0x2ecc35883971695 0xdf45a5413b8c9a 0x20bc2c184850c6a 0x1ac444b8557072e)) (q (w 0x5ec091813b0d5e 0x3c18c8011107a 0x48e2848315145a 0x8fc032848500d1) (w 0x5ec04385091182 0x16a032c123145a 0x33444341238586 0x8fa09dc065145a)))) (q (q (q (w 0x21e0438633090a 0x28b409d817b0a1a 0x2d2c5d9413b80ca 0x56c0b285850c9a) (w 0x5ec286810f1612 0xc54032813b008e 0x21c3174065945a 0x191c147408782f6)) (q (w 0x4f605c84528277 0x52e001822b044d 0x8da032c0650789 0x16c42dc8595048a) (w 0x56e34789c282b3 0x160c2598987035d 0x20ec35789710aae 0x19444b882f02b6))) (q (q (w 0x3c18c8011107a 0x56e1e2850902f6 0x29f44fe88ed1075 0x3c18c8011035e) (w 0x29fc177415b82b6 0x4441e8835035e 0x18120b3c00f0632 0xafc16d831d171a)) (q (w 0x29f42ab85a113e2 0x1943588a050c6e 0x4441e839d02ce 0x19600782a90632) (w 0x1ac411082d314f9 0x155c2ad82bf05b6 0x20f41cb815f0d66 0x12b44e7822082f3))))) (q (q (q (w 0x3042ed840b09f6 0x75c584820703fe 0x6340018509010a 0xf5c14c883d0062) (w 0x3940bc8b4b163a 0x440b38065105e 0xd940bd800f0632 0xc5451683c502b6)) (q (w 0x168432f8082801f 0x19632383cc8063 0x57c001837d022d 0x180c16982c30582) (w 0x20e00485a1035a 0x16c11081610295 0x21601882c1162e 0x1a242d3811d06c1))) (q (q (w 0x396160866e8183 0x45e16185a70c05 0x16c11081610169 0x1a2c5228120816b) (w 0x1a2c56e414b8d26 0x38c170415b96ce 0x169c27f41618b96 0x59e34986890b52)) (w 0x1a4c15c8a4500f9 0x2f3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389091381),(1,13825851550),(2,0x13009004201a80cc048004),(3,0xe8073834c1900b7),(4,0xec075839c1760af),(5,0xe705f02dc152096),(6,0x76839c16a0a9),(7,12215287865),(8,17114234932),(9,0x31204201b808802e004),(10,0xc304f027013605b),(12,0xfe05b01b80b6036),(13,0x1c40ce06302d812406e004),(14,10201006085),(18,0xff07e83a817403a),(19,0x7382ec16e0a9),(20,0xdc069033c19405a),(21,8389451853),(22,8523595823),(23,0x9c0420170088032017),(24,0xec075839c19e05a),(25,0xff06c02d4166099),(26,0x6482f016a099),(27,0x6482d816a099),(28,0xc205b828813e097),(29,0x6602d41640a9),(30,0x18803881b80d804901d80e006e019),(31,0xc805b82640e005e),(33,0x8400a0030009),(34,0x6e03380dc052004),(36,11275534473),(37,13423018121),(38,13423149193),(39,0xba05a02880b0038004),(40,0xeb06e034819e05a),(41,69825095753783),(42,1677910021),(44,0x19902600b0038004),(45,0xdc069032813405a),(46,0x5b02600e0039),(47,0xfc07501fc0f802a),(48,0x5f02ec16a0aa),(49,0xed03e816809803801a80b0048004),(50,0x18803f81c40de01e),(52,13691617436),(53,0x4680b403e01d80c8054017),(54,0x1fc0ba05b01f40dc05c),(55,0xeb073832415209e),(56,0xb805b8298146098),(57,0x16c0a604c0160088038004),(58,0xca813805c01e),(59,0xfe07d038816c076004),(60,69825901322313),(61,0xb805a8280132088),(62,0x6102d4144095),(63,14161297498),(64,0xe706702dc16a0a9),(65,0x1dc0ec075839c17605a),(66,0x1d80eb07383881b80d206682e815805a),(67,0xed0750360152099),(68,0x8d01700b605202500e8038015),(69,94569275646117),(70,0xe605401fc0fa028),(71,0x3381380840370138078024004),(72,0xe206f03380fc07401e),(73,0x3381380840290138078024004),(74,0xf405a82a013a099),(75,0x1e80b805a82c80fa06b),(76,0xea05a02a00d8044),(77,0xc305a0270130095),(78,13020446739),(79,0x4500700340100070032008),(81,68724644552745),(82,0x18402600b0038004),(83,92367500042293),(84,0xb7813805c01e),(86,0x61028812e095),(87,17114292407),(88,0x1fe0fd07503981760b7),(89,0x18902600b0038004),(90,0x3701a40ca05d02cc13805a),(91,0xeb05f02f01760a3),(94,0x18c02600b0038004),(95,0x19502600b0038004),(96,0x3ac1c60bc05d82a814405a),(97,0x610288132095),(98,0x19102600b0038004),(99,0xfe05b02600fc039),(100,13020618931),(101,0x4e017008403c01c),(102,0x6482a413a099),(105,0x1f80b605a02600f803e),(109,0x6e0360188094),(110,0xdc06c032416a0a2),(113,0x1b80d206502e812a05a),(114,0x7f03b01d60e6071033819a05a),(115,0xc205b8288132097),(117,0xfe05d02d00fc033),(118,0xbe04e01f80e806c02e),(119,0x1f80e006f035013805c01e),(120,2089195),(121,0xc2813805c01e),(125,0x31a04201d80cc044004),(126,62129655504975),(127,0x7f01c00dc06401f),(128,0xc6013805c01e),(129,0x3a019e0c905b82a4138099),(132,0xc4013805c01e),(133,0x2d813008403b0160088036004),(134,0x7a02d4152099),(135,0x6482a4132096),(136,69824491937865),(137,0x1fc0fa06c02480f406803101700a0038004),(138,0x1850210088024004),(139,0xee07603ac18605a),(140,0x13806c02e00f006002e012),(141,0x5d827c13605a),(142,0xc205d828813605a),(143,0x7c036813007403801a80c8048004),(144,1728674),(145,0x1d60dc069030c13405a),(147,0x1890210088024004),(148,0x1880ba05a01e8094038004),(153,0x1e80bb05a82b0144094),(154,0x1e80b705a82a0144094),(155,0x13807e03a01600ac04401e),(156,0xe905e02e014a0a0),(157,0x4c00fe07103780c4058028),(158,0x6e0310132015),(159,0x1de0de06782f414009d),(160,0x1e80ed06e034819a094),(162,0xe706702ec16e099),(163,0x24003801b80c804201c),(164,0xce06302900e006e016),(165,0xd305e02e016a0a9),(166,0x5e02d814809c04a01f80e805c012),(167,0x7a82fc168034),(169,0x1ce0d206503241880c3),(171,0x7e83d01d805a),(172,0x1b009804401e80d005001c),(173,0x6e02f016a099),(175,13825990843),(176,0x3b01d60e206e03481940bc05d02e016a05a),(177,0x6482d8152099),(179,0xeb07182f01700b5),(180,0xba05a02600b0038004),(181,0x3f813809803f01d80b0038004),(182,0x9c03f01d00d804e01e),(183,0xc4818c024004),(184,0x1b00c905b82a413e099),(185,0x1b00b805b827c132088),(186,0x7f83f41cc0bb),(187,0x5e02d4148099),(188,0x1840bc05c02d4152095),(191,56078381670437),(192,0xf4069032415809c),(193,69826169856038),(194,2089191),(195,62129588052009),(197,0xf406f83481a20c7),(198,0x1b80be05e02ec13e05a),(199,0x1e80dc06c03480d8067),(200,0x5d02b81560a5),(203,0x2f813008e03f01700b0038004),(204,0x1c40be05d82b41480a3),(205,0x33818808e035017008803c004),(208,0x7783ac1ce09e),(212,0x19c08e02e0110078024004),(216,0x7e03781a80cc04e01c00a404801e),(218,99517749076121),(219,94569275629730),(220,0x7e83b01b80cc),(222,0xe605d828c0fe05e),(224,0xeb05d82981480a3),(229,0x35819c08e0370110078024004),(230,0x24c03601700a004e022),(231,0x24c06601700a004e022),(232,11073888363),(238,0xfe05d02d80e006e),(239,0x3ac1ce0ce05f02c014609e),(241,0x1ce0be05c02dc1640af),(242,69826572542043),(243,0x1e80eb05a8294144095),(245,0x5b82d407a025),(246,16980476124),(248,2089050),(249,0x7f01c00bc052024),(250,0x18d02d814c044004),(251,8523669551),(253,0x7682a014a0a2),(254,0x7e03a80f8063),(256,0xc2818c024004),(257,0x1fc0e006a03300f805c01e),(258,0x3a81cc0b405401b80d802a),(260,0x670310148092037),(262,0x5a027012c090045),(263,0xfc07301fc0f805e),(264,0x1840b70548298144099),(265,0x1c009c04902300b803c008),(267,0xfe07503980fc06f),(268,0xff07e01f0074036),(269,0xde069032813405a),(271,0xec05d82bc15a0a4),(272,0xde06e034819405a),(273,0x1f80ea03e01b80ce026),(274,0xeb06602ac14609c),(275,0xeb073832815e0aa),(276,0xe707182f01700b5),(281,0x1fc0ea04c01c40de018),(285,11274756149),(286,0x6c034816a09d),(287,0xfd06c03401580a0),(289,0x1d00b705a82a4146088),(291,0x6702dc16a096),(292,69825901060143),(293,0xce05e02ec16e0aa),(294,11476992165),(295,69826572509275),(297,29140413915156),(298,0x7f82dc150099),(299,0xff05f02dc16a0b1),(300,0xe7071032416e0a9),(301,0xfc07303200fe048),(303,0xfe07e03980f806f),(304,0x5d0270136097),(305,0x13007a03a01a00b0038004),(306,0x5b82c815e0a9),(309,0x1cc0c805b02600e0052),(310,0x490148080032014),(311,0x19c09c04601b00a004401e),(313,0x1780bb05b82a0140099),(314,0x13006202e01600a0038004),(315,0xc2814c044004),(316,17114259633),(317,0xfc05d0260072035),(318,0x12603180b8050027),(319,0x1d00e707102fc16e097),(320,0xfe05d02d0150070),(321,0xeb069030816a095),(322,68726657818628),(323,62129655570511),(325,0xfc07503980f806f),(327,0x13001880b8058028),(328,10403119255),(329,0x13003f80c4058028),(331,0x1f80b405401f00d8062),(334,0x6e03601880b3),(338,98964435861563),(345,0xbe05c02d415009f),(348,13020602547),(349,0x7f02f812c08a03a01700b0056022),(351,1728602),(352,0x75833419605a),(353,0x75832c18605a),(354,13020651699),(359,17114587310),(360,0x5d82d41520a4),(361,0x75833c19605a),(362,0x66030816a0a9),(364,0x3f81f40ce04e0160078038004),(365,1810522),(367,17114259630),(369,14832738394),(371,0x9c03f01d00d805c01e),(373,98967321255976),(376,0x7103781ac0b604b0160078038004),(378,0x3e01b80a404c019),(379,14966972506),(380,0x1fc0bc04e01f80e806c01e),(385,14966579290),(386,56629546901555),(388,0x66832c18605a),(389,0xba05a02600f4058004),(390,0x39c19c0be05c02dc164099),(393,0xfe07e0398130018),(395,0x5d82d41520a3),(397,0x67832c18605a),(398,0xde06e034813405a),(400,0xdc0648310132094),(406,0x5e02dc16a099),(408,0x6f034819405a),(409,0x98813805c01e),(412,0x1d00e705c02dc1640a3),(414,0x3b01d60e205e02ec1640af),(417,2072812),(420,0xa5813805c01e),(422,0xf405e02dc16a094),(423,0x6982d4152099),(424,0xfc07301f00dc046),(426,0xeb073833c1940aa),(429,0x4c01c00dc06403101600a0038004),(440,68727060471853),(446,13691756731),(448,15704498268),(450,12550840473),(451,0x5f02dc160099),(452,0x1f80ee07583881900c5),(455,0x7f82dc16a0a6),(463,0xbc05c02a014a0a0),(464,0xde06e0340192099),(465,69826572116015),(466,0xeb07102d41640a2),(477,17114685623),(481,62129655398479),(483,0xa604c0160088038004),(484,0x7f01d80e006e019),(487,0x73838c12e095),(489,0x3601920b70548280132094),(496,92367433187368),(497,0x1e80eb073834816e0b5),(501,7382818883),(502,0x3b01d60e607102a014e0a2),(503,69825095720985),(504,0xfc06401f00ce047),(505,0x5e02ec16e09a),(507,0xff05e02dc1600a9),(512,0x144026012008a042),(516,0x6e0360188015),(519,0x6c01f00e006e023),(521,0xfa071036019c0a4035),(523,0x4900ce03701a00b004e025),(526,0x24c06c03300b8050027),(527,0x67032018e0c2),(531,0x7d038819c072035),(534,0xdc06c033416a0a2),(536,0x500248110052019),(538,0x5f02f0152099),(540,0xed05f02ec1640ad),(541,0x75839c18c0b805b82c814c09e),(551,0x1d40b603f81a80b6019),(562,0x7d01c00d406401d),(563,69822679785503),(573,7449755727),(579,0x6482d4152099),(584,0x7f83b817c0ae),(586,0x7103781b009e030),(589,13825990839),(595,0xe7067832c16e0a3),(596,8523497503),(604,0x1500288138098048),(610,0xff05b82c815e0a9),(618,0xb705a81fc0b603f),(619,14899576985),(620,68725584076829),(621,0x7f033817809201f),(622,0xe705f02dc1640a9),(627,98966247514153),(629,6107160601),(636,0x5b82d4148099),(637,13624737991),(642,69824491864095),(650,0xdc06c032416e0b3),(654,0x1d40e605a01fc0de034),(656,0x5d82e016e0a6),(666,68727060938797),(671,69826572542026),(672,0x1740b605a01f40d8036),(684,0xd305902a814c0a4),(692,29139474259987),(694,0xf407103481840b5),(695,0x5c02dc1640490148090032014),(696,0x7f01c00b603e),(698,0x3801b80d404c016),(699,0xf407103481840bb),(725,2089119),(727,0x7a037018806201e00e006a032),(735,5503410211),(737,0x5e02dc16a0a4),(742,0x1ce0e206482e016e0a9),(743,0x1d80eb073833817609e),(757,69825095778335),(768,0x1d00e705c02bc152088),(778,7181082669),(787,8389410861),(788,68725584134173),(791,16913375466),(792,0x3b81d60e205f02ec1640af),(804,0x7503980fe06f),(823,0x3f81d80eb073038819c0ca),(843,0xbe05e02dc160099),(847,7248633892),(867,0xee073831816e0a3),(868,7584178244),(885,69826572542046),(887,3187007),(889,0xf405d82e016a0a4),(890,51682549948447),(891,3252501),(893,7181393970),(894,3186971),(895,3219739),(896,3219773),(900,3219755),(902,3219787),(904,3252519),(907,3219805),(921,0x1b00a204e026012005201c),(922,3252549),(924,0x7f03f40fc06a),(925,3187019),(934,6577430605),(943,0xfc05a02a00f8025),(948,0x5f02dc16a0a6),(949,0x1440360130090024),(950,0x39c1c40c603f80ec070037),(959,8523726939),(961,2072757),(964,0xea05d02d80fe05e),(966,69826572148783),(968,58829375496247),(969,16913375389),(970,0xde06e036017e0b9),(976,0x14a02f8168096045),(981,59380540481577),(989,69825901379663),(991,0x1f80ee07583881980ca),(993,0x5302380e006e026),(1006,0xc305d027813809b),(1008,8389042221),(1010,0x7f01d80e006e026),(1012,0x3b01c00dc04c016),(1016,69826572542014),(1020,0x7183701b0094),(1094,0xf406602dc16a0a4),(1099,69826370822199),(1103,0x76832c15609c),(1107,16980213949),(1109,62129588461606),(1111,0xee07582f81760a3),(1113,7382818854),(1115,0xf4075839c1a40b2),(1116,0x3e01c00dc064019),(1121,0xea06401fc0de048),(1122,68726859587658),(1123,62129789820970),(1129,0x5b82bc152096),(1133,12013289554),(1135,69826572509246),(1139,0x618278130097),(1143,8523489359),(1150,0x5d82e016e096),(1152,8523751503),(1153,8523497551),(1155,68727060881444),(1158,0x5d82d415a0a9),(1160,0xe705b82d4152096),(1164,6912786470),(1166,69826572509254),(1168,1884165),(1172,8389533788),(1180,0xff05c02dc1600a0),(1188,8523571222),(1192,4899495944),(1198,0x6e033818806e029),(1201,0xbe05e02ec16e0aa),(1205,69822948220969),(1207,51683153862681),(1210,69826169856094),(1211,7584178212),(1213,7382818889),(1219,68727060938832),(1221,0x1d40ba05a02a00fe06a),(1227,15705358435),(1228,0x7e83d01b80bb),(1229,0x5d02d8168033),(1231,0x5b82c813e099),(1237,15906717853),(1238,0x7f01e00ec06e01a),(1239,0xe705f02dc16a0a9),(1240,17114685671),(1242,12684599404),(1246,0x1ce0ce05d829014609e),(1247,0xee074039c1c4047),(1255,8523571270),(1258,0xee075839c18c0a6),(1259,0x6f01c00dc06402f),(1261,0x1fe0e705f02dc14e09e),(1262,0xfa03801a809003a019),(1265,0x7d01c00d404801d),(1266,0x1d60be05e02ec1640ad),(1272,8523571262),(1273,0xc806382bc130097),(1276,0x1b00d00648318186088),(1278,2072811),(1279,0x7a03ac1860b2),(1280,0xf4075834816a0a3),(1282,69825297080375),(1283,15704498285),(1284,7248633924),(1286,0xfe07501f80fa044),(1287,0xbc05d82c815e09a),(1289,0x1c40df069033c1880c3),(1290,0x3b81d60ca05d02cc15c0a2),(1294,0x4901800a4048019),(1295,0xea05b01f4088036),(1296,0x5b02a0130039),(1297,51681744576537),(1298,0x5c02d416409d),(1304,6912884786),(1306,53881573171253),(1309,0xbc05b029012802e013),(1310,7181320242),(1311,0xe305f02e016e096),(1313,0x7f038814005e029),(1315,0x7f01d80e006e016),(1316,0x6c01e00e006a024),(1317,0x1ea0ee07582f81760af),(1320,0xbb05c02dc15e0a9),(1321,69825297080351),(1325,0x1e80b705a82a4148094),(1326,0x7f03881ac076037),(1330,884741),(1331,59378191736873),(1335,14160773170),(1338,7248601156),(1339,2072764),(1344,0x7502d00c6034),(1346,0x7803b019009c04601a),(1349,8389091373),(1357,0xcc05f02ec1640aa),(1359,6912958514),(1361,6577414194),(1363,0x7d03881b805a029),(1364,6308831299),(1367,69826371018823),(1369,0x5d01f40da03a),(1370,13624737989),(1372,0xe206c0248114060009),(1373,68727060521005),(1375,69826572410959),(1376,0xb404e026012e095),(1378,0xd805b8264128088),(1381,4899495972),(1382,62129655570479),(1384,0x3801b80c805e016),(1385,0xba05400e806a025),(1388,69827377897575),(1389,5503361059),(1390,0x6e034816a099),(1399,69826169856062),(1400,0xfe07e0398168034),(1403,0xfe07e039817403a),(1405,59380205002793),(1407,0x4401c00d4048014),(1408,0x7f01c00dc06402f),(1413,0x7503980fe05e),(1420,8389484580),(1422,1810604),(1431,13691756725),(1432,0xe705b82c8152096),(1436,0x49014806402c014),(1443,0x7e03a80f8024),(1444,0xfe07e039816c036),(1446,0x5b82bc1520a0),(1449,0x7f01f80fa06d),(1453,0x7e03a80f8044),(1454,0xbc05a82a4146094),(1456,11073847364),(1459,0x5e02d4164099),(1460,0xbc05c02d41640a4),(1461,0xb805a82c807a025),(1465,0xb70598278130097),(1468,15704498236),(1469,16913350765),(1473,0x7f03a80fc044),(1477,0x2e809803d01d00d005801c),(1481,0xea073032017403a),(1482,0x7502e808803a),(1485,15705022589),(1489,0x1e80cc05a82c8148094),(1491,0x1f80ba05a02a00fe07c),(1494,0xfe075039819007e),(1496,0x1f80ba05b01fc0f803f),(1500,0x7683a81960ac),(1502,0xe604c01fc0fa018),(1506,0xe807383881620af)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2420326 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3a0cac2d30441 0x227c1af40c5818a 0x100c0a9419d80b6 0x8fc24281ec834f) (w 0x6b62a9850902f6 0x6be40a86c91025 0x1bd20ddc1e100e1 0x74c03841d582aa)) (q (w 0x74e090834f00e3 0xba20ebc4070641 0x75a0ecc9ff0506 0xc6c01441d7819e) (w 0x7b625383548053 0x216c43f82a90df5 0x4dc46341ff909a 0x20dc0f28838826f))) (q (q (w 0xbc0d74207907a 0x230c23d840d15b6 0x25244e784c9005a 0x6be5c1855b0efe) (w 0x82e41880791069 0x69a0cdcadb0335 0x6942da41a78586 0x3f40aa81368457)) (q (w 0x3f637587f10c76 0x195a09bc16f0cfd 0xc0c00140a98152 0x12dc23c8676846b) (w 0x1a2c09180c8846f 0x2b6c30a80fc8247 0x66e27a819a81fb 0x17320c4c1890399)))) (q (q (q (w 0x5540b641cd8b42 0x46c181831c82db 0xa0e5808202847f 0x7c0108aff0ef9) (w 0x1274077401f8046 0x17cc17885f68043 0x229c07181408047 0x55c53b825d1772)) (q (w 0x152c4cc89fd057e 0x297400c40e38d1e 0x211a00cc1ff0c76 0x28d2077c87f00a6) (w 0x20e42c881418992 0x21520abc87b10ae 0x266c00c81ff8df6 0x266c0ab81ff01de))) (q (q (w 0x152c4cc89fd0f06 0x21ea00cc0e30d1e 0x28f443d40ef9412 0x266442b82a313fa) (w 0x20e4264868f0a96 0x25da0abc78301c6 0x7fe053898b15a6 0x2b0404d80c91661)) (q (w 0xfec038812109e2 0x26e1978207035e 0x26ac04d8509010d 0xe4c0d6809a810f) (w 0x21c35381b90722 0x26644fe820703fe 0x64071868f0a96 0x1bea043c1570f06))))) (q (q (q (q (w 0x2664043873901d6 0x1e0c071868f0a96 0x2cc41e787f8810f 0x81a04dc51504b2) (w 0x61c41e41ad83fe 0x26c0d6882b0e72 0x26640ab80870a0e 0x38c4fe868f0a96)) (q (w 0x2e4a043c7830032 0x26e4cb820b0282 0x265c04d80eb1545 0x3ae324877e8137) (w 0x13a40cf81bf0ab1 0xfec10a869f1156 0x85c30785b10be6 0x1454075873910f2))) (q (q (w 0x265c0ab809b0a0e 0x152c4cc8783010e 0x6407189fd0d1e 0x21e2ad87888033) (w 0x1db42ab84fb0441 0x13dc09b409b940a 0x225c523806501c2 0x3f2071c0ff140a)) (q (w 0x80405240eb8c1e 0x21d41508a3081fb 0xbaa09bc8491072 0xafc0d3414189ce) (w 0xc7408d800282af 0xb0c10d411b832a 0x13ec4f98a14834f 0xe5c2ee84dd0016)))) (q (q (q (w 0x76c35786b30c6e 0x1c40e685a1004e 0x126c18641ad865e 0x2d9c0c981fa835f) (w 0x61400c417782ee 0x265c55181f08327 0x27f40c981751336 0x12242d741758032)) (q (w 0x29dc2a58365114e 0x2dca0dcc68f0686 0x16ac26288d3070e 0x5d41db82df04f2) (w 0xeec0ba41cd8032 0x8ec0dc41fb8032 0x9415181cd132e 0x7ec0c981750162))) (q (q (w 0x663c180190022 0x324363807f116d 0x960188117083e 0x4640d5832313b9) (w 0x6a416c850104de 0x2b6c25482a1054e 0x7dc3dd87e10cfe 0x454200822a8163)) (q (w 0x133402c80a50e6e 0xfa428240598996 0x29416c814d022a 0x42ad84d913e2) (w 0x2b6c0fb87e10056 0x4562b284da8193 0x119436c83250085 0xb6407982130126)))))) (q (q (q (q (q (w 0x133448c867d022a 0x1f8420880b10996 0x9ea049c1f70f76 0x76c2d285a30422) (w 0x3c11d802704b2 0x4fc33541158032 0x2842b0851e8233 0x261a050c253089a)) (q (w 0x4fe084806511de 0x12a408882710151 0x44626489f10efe 0x4a609881290b65) (w 0x19dc0fc84290e65 0x536122828d0b72 0x2afc03b852f04c6 0x24a430d869b0262))) (q (q (w 0x12a406580f882eb 0x7bc34b8809005e 0x290c33b85b90512 0x1df4185804f08ea) (w 0x24a409883650c36 0x32e00c89011076 0x53c06580570299 0x141c28a88b71202)) (q (w 0x19e415f81310a5a 0x24a409485930b2a 0x1df40ba861b0d36 0x10aa065c0191076) (w 0x16e40f78637137e 0x13c23a8237130e 0x24a4098861b0616 0x2a9c322814c81f3)))) (q (q (q (w 0x20c42f380f900ae 0x4a42c68a810196 0x24a430d869b0262 0x20ec3be881b02ea) (w 0x32e41e88390032 0x20ec03b8027105d 0x20c207cc0190efa 0x163433b82590226)) (q (w 0x186c3be8129009e 0x20ec1b681e90262 0x64013882f0f1a 0x6441d861b0d36) (w 0x24a406580f9029f 0x6441e883b1072 0xe7407f82828197 0xe740358a4681f3))) (q (q (w 0x14cc02b821d06ea 0x1bfc38487010e2e 0x16442ca80ff027e 0x4c430d81290cf6) (w 0x20f40ba80578746 0x206c30d869b0efa 0x20e400c883b1252 0x73a035c0cb105a)) (q (w 0xe743f28b01081e 0x2cc131870f0552 0xbfc3568a3a8327 0x1c44226827d05f6) (w 0x4fc080870d02de 0x19e433d859301fe 0x90458c85b30ce6 0x14bc1d1861b048a))))) (q (q (q (q (w 0x2afc29781931252 0x24a430d869b0262 0x186c02b869a827f 0x7a441c813f1252) (w 0x20f4065882d00d6 0x642dd883b0efa 0x316062853680d7 0x32e097813105ad)) (q (w 0x145a0c9c0191101 0x32c06241b98ab6 0xdda062c0190f36 0x1e6c05f872912d6) (w 0x20620e6c019025a 0xb4054413d827a 0x156c3bf89030952 0xa142dd80a98992))) (q (q (w 0x7e0c9806b003e 0x180407481030005 0x334087804702c6 0x7c44140478676) (w 0x684181811a803f 0x18c004c0830012 0xa143f080a310f6 0x1e5c14088270356)) (q (w 0xb6c15f806b1102 0x281a031c019003e 0x182a041c60d0012 0x9440d0811d0586) (w 0x18d40c680b7033a 0x163400483970f26 0xa14094887b0406 0xc2c23483650b76)))) (q (q (q (w 0x215c04186990d36 0x643f087970002 0x21241508b0108ce 0xafc0008857004e) (w 0x7c035819305b6 0xc42e7401f80c6 0x7e00f888280c7 0x142da83e50371)) (q (w 0x47c062867b0cfa 0x1e6c211861d0c3e 0x1bf404440058032 0xddc0e6872308d6) (w 0x36c2968b1d0472 0xfec12980b9025a 0x299c52486790cf6 0x29c2838005052e))) (q (q (w 0x7c03588290ebe 0x6ac09d40058032 0x12e43b589870cee 0x2f438f87450e6a) (w 0x299429780bf0166 0x136455f861b1252 0x1ac002808386e2 0x212a002c423003e)) (q (w 0x11c40b825907de 0x21f42d080050bbe 0x20c00c801f03ca 0x1600f806b0846) (w 0x2524032801305cd 0x27c456d81d5005a 0x4e264855b0efe 0x1d7c56580190f36))))))) (q (q (q (q (q (q (w 0x7c55f806b014e 0xb600c800510ca 0x35419f800b1761 0x2aa44a483970026) (w 0x643cd855b13e2 0xb455f806b00cb 0x6400f800510ca 0x156c5548012800b)) (q (w 0x80405080f28027 0x7cc56586790cf6 0x1cec53281ab15f6 0x20c5328012805b) (w 0x2260008abf0c36 0x286310852f0d31 0x1400f808900d5 0x21540138846800b))) (q (q (w 0xfec20482528113 0x20a414b8a670cf6 0x53407e40c58032 0x219409680bb07fe) (w 0x141c1298903102e 0x31433c867b0a12 0x183414b8a671492 0x61c11f887d00c6)) (q (w 0x1ac414875f174e 0xb6c00f879b057e 0x14fa031c019000a 0x6443e8b5b041a) (w 0x2ec411f806e8177 0xafc12c804701a6 0x642d085df05b6 0x7c43289010176)))) (q (q (q (w 0x11e00c8063000a 0x125c3d081550691 0x14fc37587f104d2 0x6443e8b5b00be) (w 0x940ae81a080bf 0x137400586850246 0x1372012c0310936 0xe5c2848389053a)) (q (w 0x1abc35981ad0c6e 0x2752037c0190b42 0x155c11085f909f6 0xafc0ed802500de) (w 0x49a037c2db00be 0x5bc2d981a512a2 0x15d406f80e10086 0x1b64004860d083a))) (q (q (w 0x42407988590e26 0xe8c07f80e300ea 0x16ec037884b0542 0xb6c02f879b057e) (w 0x240400c842303d2 0x140358063008e 0x11d404c4043803e 0x2de41c08a650616)) (q (w 0x11e00c837116f6 0x18d4169815f0871 0x18dc00482c50f7e 0x11cc0518671103e) (w 0x299434d830b08d2 0xdc4053861b1252 0x1f72004c0190b42 0x180c3058793045a))))) (q (q (q (q (w 0x16c18181a10006 0x2416180290442 0x1ac16d80470b42 0x10c00282bf003e) (w 0x3fc19940098032 0x22432386450526 0x19ec23989870cee 0x2de4094830b050a)) (q (w 0x24a40008a6506e2 0x1ac00c8b7b03d2 0x240218005003e 0x77c1d98540808f) (w 0x119c04e8003137a 0xb4c07982010286 0x67c3df871b0586 0x191c32282890526))) (q (q (w 0x261c33b85b90c6e 0xc2c027846908ea 0xdc434d812906e6 0x1ac30d892914ca) (w 0x240f48043003e 0x6400280470b42 0x94c2b4813c800b 0x2bec1fd867b0402)) (q (w 0x263cf81ab14ce 0x275c13a84950cb5 0x19ca021c0bf0eb6 0x2134150804306b6) (w 0x294004882b004e 0x24a4296861b0b76 0x216c1b8879f050a 0x2600c88850002)))) (q (q (q (w 0x15d437781510751 0xa3c426871b05f6 0x19ec133817f004e 0x261c33b85b91056) (w 0x11cc23a80a30e9a 0x1a6c42d83730012 0x186c494800106e2 0x1ac00f8005110a)) (q (w 0x862002c0190b76 0x6433f8a350542 0x61400240098992 0x257407686ae800b) (w 0x22044b5825f11be 0x20a441d81f70f76 0x1443b858f110a 0xd0415d401f8032))) (q (q (w 0x1eac34d88c50d62 0x8140e281c314ea 0x206c28e88b30d5e 0x1441e8835106e) (w 0xa144124043940e 0x281c4cb8afb0ef2 0x10e00f80050086 0x11e00c800515e1)) (q (w 0x132433f82a70191 0x164058405b8b1e 0x20a02cc58f0126 0x5a40528abf005a) (w 0x24a40d580a30196 0x1f8443a88230c36 0x24844f18058805b 0x6ac0158ad90fc2)))))) (q (q (q (q (q (w 0x24840168ad9104e 0x7c02185e9008e 0x241c441402d800a 0x21e441581ab0087) (w 0x11c00f8005005a 0x1abc0aa819a803f 0x220412f891d11be 0x163c44281f70f36)) (q (w 0x1441d801910ee 0xa14439402d8032 0xb640b585ea808f 0x2a2c2c787bb0056) (w 0x1ae1b7862880c7 0x4c041406380c6 0x21e40008921157e 0x22bc04e406f90ea))) (q (q (w 0xb0c169820102be 0x18dc14987bf0e36 0x11a42c689870cee 0x1bc0b48129009e) (w 0x186c494869b0262 0x7a443a887910e6 0xa140008af70fc2 0x16a037c0191242)) (q (w 0x16e2c787bb1242 0x2b6401587e100b1 0x119433e80b080b3 0x166490858f00b2) (w 0x1ba03ac2c51535 0x1cc185405980b2 0x1a6c3a681a50262 0x186c4948413120e)))) (q (q (q (w 0x220a039c58f0fc2 0x2484037807300b2 0x1400f802d15e2 0x3c4439401f8032) (w 0x6443b878f050a 0x163c00481f0805b 0x7c0028011005a 0x4dc30d84128013)) (q (w 0x19fc1658b7880b3 0x163c5bd85b30022 0x132402c83bb0032 0x14008802d03e2) (w 0x2462002c009003e 0x30c3fc40098f86 0xb615f8330803f 0xb0c160822d00e9))) (q (q (w 0x16616d802d0236 0x20a2037c01910b1 0x6431740738032 0x20e00c839480eb) (w 0x2212044c01910c9 0x6443b40938032 0x27600c88168133 0x212a051c0191075)) (q (w 0x6443e40a78032 0x2ee00c879a8163 0x2ec205fc0190f7d 0x645bd40c58032) (w 0x32e00c8af08193 0x2d1a069c0191691 0x641a840db8032 0x3a600c81fc81c3))))) (q (q (q (q (w 0x96a076c0190445 0x6418940fd8032 0x40e00c838881ff 0x97a084c0190515) (w 0x641f8410f8032 0x49e00c8792823f 0x83a096c01915ed 0xb0c2bb40198032)) (q (w 0x4de1168a4b044e 0x137400582610245 0x96424d8025024e 0xafc16d80510b42) (w 0xc0af81368017 0xb6c11f80510342 0x258a012c5a1057e 0x169c00f41238756))) (q (q (w 0x15602a8774803f 0x60a079c4eb01e5 0x49e577897502da 0x4de4308b391025) (w 0x1209dc23b0009 0x294a09ec09d064a 0x18c400141438aca 0x1abc028801f0c6e)) (q (w 0xb6c15f8b0b037a 0xafc02c887a803f 0x155c2b18079024e 0x215c17683ab007e) (w 0xb3c26b403f90c6 0x1642ab801e824f 0x16c01f82bf02e2 0xeec15e83ab1106)))) (q (q (q (w 0xa14000887b10ae 0x3c3cb88750a12 0x20e40028325102a 0xfe0288002803f) (w 0x7c09d4059847e 0x442d401f9072 0x166528805880b7 0x7a0a6c2db057e)) (q (w 0x32a0a8c005084e 0x214a008c1510022 0x32e00888350002 0xb6c02c878f008d) (w 0x540614047857e 0x21cc1b280b707e6 0x3340b882850d36 0x5ec41a878f07a6))) (q (q (w 0x4a00ac3ab0a12 0x11c00a885f1202 0x7c30d80cb067e 0xc94408878f062a) (w 0x1400788350476 0x46404140158022 0x2d3414d82cf0922 0xedc49c80af086a)) (q (w 0x5ec00a88790776 0x20d411d83251022 0x1418a800f0022 0x5655780e08023) (w 0xa8c08780930cfe 0x7e04c858f0146 0x24e45a6829b024d 0x5ec002800f003e)))))))) (q (q (q (q (q (q (q (w 0x4403780110676 0x2c4127814c803f 0x2bc049833f01d6 0x24c00a833b0132) (w 0x7c00780af021e 0x440c980a3000a 0x4f400880a30276 0x2a8a008c0110146)) (q (w 0x11d4218401b8036 0x7e31084b70d32 0xa3434d82451439 0xfbc42440478c46) (w 0x240c17c4059902a 0x13242ad84eb07de 0x215a041c8150ae2 0xb344bb40c38002))) (q (q (w 0x32e0008b7910aa 0x3360138001109d 0x240c00087850025 0x32c00584c9019a) (w 0x45411d80270186 0x6002800f0022 0x1df403b814f1251 0x44013882f1072)) (q (w 0xbdc26083a08027 0x142416d8515035e 0x123c0b589f08187 0x14c42978515035e) (w 0x142454582a50a5a 0x4418a800f0186 0x101c22881528187 0x7841be812101ce)))) (q (q (q (w 0x23f4290814504e6 0x3c18a80c3105e 0x5040bd877d0022 0x2a045e2803e8187) (w 0x25241b281290d2e 0x9fc494852d0d36 0x41400383cf01aa 0x1342f38173158a)) (q (w 0x3c18a861b0186 0x20e40bd877d0022 0x400981410a12 0x16a000c005001e) (w 0x441e823b004e 0x60088005001e 0x2404032800b00bd 0x45411d80270112))) (q (q (w 0x64c0498005001e 0x61400880010146 0xdec4f240018022 0x1e1db84dc800b) (w 0x63a005c2c70001 0x1a4c494861b0a5a 0xc2c34d400f8002 0x462c786270d32)) (q (w 0xfb448c817d0351 0x155c0ca4013837e 0x9e1cb849b0d66 0x4c33782c10075) (w 0x35406c8311147e 0x1a74097812b01ea 0x3fc0a182d906de 0xb6c56e8051004e))))) (q (q (q (q (w 0x7dc19482b5057e 0x44503860d0f76 0x18c015858f0c4e 0x4e09680011242) (w 0x186c48381eb0d35 0x4e00080131106 0xc2c2e1847516c1 0x24a430d869b06ca)) (q (w 0x43c78a8b10ea 0x1dc04b80a8804f 0x1a4c3c78329056a 0x4c43c80270002) (w 0x141c06e4013825a 0x62454240278002 0x104413685c504de 0x4ac4d6880b1082))) (q (q (w 0x1c4434e812f024a 0x50c16c810106de 0x445038a01004e 0x189c0fb87bb025a) (w 0x4c2c7802b1242 0xafc16d8add0d26 0xf2440840118002 0x2b740088853108a)) (q (w 0x400982bf05b6 0x2484031812c8023 0x14c422402b8022 0x4c008802b10a6) (w 0x1c1c20b80428023 0x189c00481c904ee 0x21342c782a90cfe 0x4443c879f10b6)))) (q (q (q (w 0x82004c00b0026 0x6a42e08a230c96 0x2b441cd81c9011e 0x133426588b90fd2) (w 0x4615480df0cfe 0x5433f85bf01f5 0x40405d810f07d6 0x1eec03782490286)) (q (w 0x2404c80930b1e 0x4e09b88248013 0x563c080771091 0x8600082c302c1) (w 0x2c015c62704c5 0x6fc08480ec807f 0x95c5cd83d88087 0xca41db80518776))) (q (q (w 0x163c008405b8002 0x21d442b8849102a 0xdc49080090d56 0x14c401f40118002) (w 0x2acc2c789290d36 0x7c4050892110a6 0xaa453740638012 0x3e405858f001e)) (q (w 0xd1442384eb0045 0x5f40fa867f0552 0xdbc29680bd004e 0x3244cb8b790702) (w 0xdc490800f01e2 0x2aec0f880a10a0e 0x2402d801100c6 0x2e4055400f8002)))))) (q (q (q (q (q (w 0x804174810b01ae 0x1dac33f819f0b26 0x5f439a82b903ea 0x9c05280bd002e) (w 0x1a6c296853106ca 0x211430d89290552 0x18c55d800f1022 0x108c01b80110142)) (q (w 0x2402d869303e2 0x2a7a007c0011242 0x215c42480118552 0x132011c1f110ea) (w 0x5ec0198107036a 0x428480cf066e 0x46008880a8067 0x14c4032c0f30149))) (q (q (w 0x186c4948287159a 0x7c405089210022 0x16c01180631576 0x46004800f0066) (w 0x1040ac82751571 0x1bdc0a389d7013e 0x2cc05e8703007a 0x24a4154869b0a62)) (q (w 0x2044422885f0c36 0x18c55d80330022 0x248400780230142 0x2c004805b03e2) (w 0x41958070801f 0x6e154801a8023 0x401b848704a9 0xedc12b89388047)))) (q (q (q (w 0xf6000817b066e 0xf4044801b014d 0x64c05d81f10046 0x24007809900de) (w 0xe3c1dd80428037 0x19fa011c0010132 0x37c154803d8292 0x132404c8023014e)) (q (w 0x24037809d03e2 0x1a2004c00f0036 0x3e0008b1d03ae 0xe2c045843b16f1) (w 0x121c01a84f906ca 0xad40d7841b133e 0x2401b8001066e 0x106421f401b8002))) (q (q (w 0x9c09a807d09ca 0x1a4c19482b50672 0x4e2020c0010a0e 0x223420c843d0afe) (w 0x152403e84e50716 0x6ec0138135163a 0xca434985070082 0x242d082590092)) (q (w 0x5940d340418002 0x784001807f0072 0x91c3b481e30522 0xca415a80310936) (w 0x6c02040398002 0x19c17180848083 0x15b2021c2bf0b42 0x168434982bf02ae))))) (q (q (q (q (w 0x212202dc0010012 0x20fa031c8150792 0x65a034c80d07de 0x14c456882fd1576) (w 0x37c154896f0a02 0x213426489290142 0x1e7c42d88831032 0x1dc02a8a4680ff)) (q (w 0x1fc02c8069002a 0x16c020801b00ab 0x16e03b80688083 0x6ec34c852d004d) (w 0x24503801b0652 0x211a034c0010082 0x3bc36488130792 0x13a41fd8b83172a))) (q (q (w 0xafc034850705b6 0x10450386930036 0x26d411440698002 0xca40dd81210d1a) (w 0x2160008693056a 0x1a4042808700fd 0x10400d8009140e 0x215c02b883e8037)) (q (w 0xbc07b40418016 0x4a42dc859303de 0x202c40e86770f1a 0x1043f280631202) (w 0xbe34d8a650d32 0x6e00481850035 0x220a02bc3e30001 0x1a630d80638152)))) (q (q (q (w 0xad401c8031035d 0x3e2018c0010652 0x89403e40398552 0x93415c8ba301a2) (w 0x16840218605022e 0x1b2042c0010d26 0x45c01086370a5a 0x7c42d0833505aa)) (q (w 0x10c59782bf0062 0xc2a021c0010012 0x14d4532869b08e6 0x774494861b130e) (w 0x7c402180850c6e 0x2d2018c0090062 0xae41618021071a 0xe442440218002))) (q (q (w 0x1b615480e28087 0x4018800d0011 0x7c4020885a810b 0x5f40df802e8083) (w 0x13ec05c807d0bb6 0x40c05f84f10586 0x16ec02186710c6e 0x179c29685a10bd2)) (q (w 0x11d42348131009e 0x2994020836d0616 0x2415f869300ae 0x21434d836502ee) (w 0x6c018860d0d32 0x7c40c402f8002 0xbc44188671056 0x15c020836d0616))))))) (q (q (q (q (q (q (w 0x2434982bf02ee 0x1a6c1b2869914ca 0x7c400d80310c1a 0x206200fc001010a) (w 0xbe433882b0ade 0x16ec441804310ad 0x13e400840318012 0x115430381910462)) (q (w 0x99401d865f00ce 0x400682b50102 0x1e1409f883e8083 0x10e00580090b76) (w 0x5602180530029 0x24a41a7852d15b9 0x17a4018801500fe 0x2402081e9003e))) (q (q (w 0x5600489b10002 0x8e41318077005d 0xd945b4819f036e 0x186c34c869b0a62) (w 0x33c00e80630142 0xca419c81350172 0x7c2f485bb056a 0x6c00a85e70012)) (q (w 0x56000800b0d26 0x16a00ec61b14c9 0xd9434c852d02b6 0x400e861b0d36) (w 0xbc0ad807e805f 0x1a6434d852d06ca 0x17a400a80310c36 0x244d88001003e)))) (q (q (q (w 0x7e0888862802b 0x21542c8874d007d 0x29941c0869b0262 0x15bc412402f940e) (w 0x415a88611026 0xd340cf80b91632 0x434983290b86 0xe601c88468063)) (q (w 0xe4021c5910251 0x281c53280090b76 0xcb40184039802a 0xe434c40538002) (w 0xf1a01cc015140e 0x2c643c884750346 0x21fc42683e1141a 0x4c41b680530072))) (q (q (w 0x1a6c34c802f06ca 0x6c00a8a0714ca 0xad404d8a1e8073 0x14b419a803b0452) (w 0x415f8a070d32 0xe40368a1e80b7 0x11d45c1805b00a6 0x1a64004830b08d2)) (q (w 0xdb45038a6506ca 0x5400d8b79005e 0x1f41da88e6805f 0x1c41a689af1662) (w 0x15415a832900a6 0x24349802f02b6 0x1a642968b7906ca 0x400d8015140e))))) (q (q (q (q (w 0x540c28008802b 0xe3c15989da802b 0x220a00dc329076e 0x6c000402f80b2) (w 0x207c0238b8a8037 0x15a01cc00b109e 0x11e0008693057e 0x240c9809300be)) (q (w 0x1b40534053802a 0x24c03780bb00a6 0x27c2029c0150326 0x14c00a809309aa) (w 0x3144f840558002 0x54049805300aa 0xad4003801a80a7 0x26c4074401b8002))) (q (q (w 0xaa40f884c90cfe 0x24029801b014e 0x20fa004c01500de 0x206200ac80d063e) (w 0x211200dc82b064e 0x8d2029c811063e 0xc9c04e405585ee 0x26d4018405780e6)) (q (w 0x272018c0570192 0x3fa02cc0a7063e 0x38202dc0d3063e 0x18e04c810f023e) (w 0x1b600082b50369 0xb402a857d1699 0x415a803b0582 0x1e403b80a8805b)))) (q (q (q (w 0x4a2037c5e9005a 0x3241c08b790efe 0x3f40378649132e 0x12c121842d1242) (w 0x6042f0812d00da 0x28940e9869300ce 0xec2a48009062a 0x192037c001056a)) (q (w 0x2aec321864100d6 0x219c441802d12f6 0x3fc0378879175a 0x90c216892108d2) (w 0x1784096806d0096 0x74c34980670302 0x15240048315144a 0x18c00082b50076))) (q (q (w 0x289401d80670302 0xad418a869303a6 0x432016c0010012 0x16c025c0010d26) (w 0x22016c02d0012 0x1a6c06d4015802a 0xb9452d8365033e 0x1c447380c9015a)) (q (w 0xc54349804b0082 0xed415a8b310012 0x106000802d135e 0x9c5ae801702f1) (w 0x1a6434d852d06ca 0x17430d83150002 0x24020804b00b2 0x44c0108860802f)))))) (q (q (q (q (q (w 0x13c23486770076 0x52c03b81690086 0xdb4532878d0452 0x1a6c296836506de) (w 0x17430d80171252 0x12c0638059002a 0x7a40048315001a 0x40058041005a)) (q (w 0x2541c5800e801b 0x3e0008693006a 0x134000817b00f5 0x340048315001e) (w 0x2ef4193808c801f 0x15fc1cf401580ae 0xe2c446841913f2 0x141c01381810a92))) (q (q (w 0x48415a8a250d26 0xe440640178002 0x1a6c298852f00ee 0x7c30d8929003a) (w 0x5c04b8031008e 0x16ec0dd813500fa 0x6c3498315002a 0x288415a80570092)) (q (w 0x40068009001e 0x3e02a831c801b 0x95c06489b507ed 0x3400083b70776) (w 0x3415a80070046 0x2dac2d940078002 0x236c00ac0010d36 0x340f883150992)))) (q (q (q (w 0x163c30d800900b2 0x12c029805900ba 0x340c280070012 0x95401b8032800f) (w 0x5e0008007001a 0xedc02b831500a1 0x1c00480171442 0xaa003c001001a)) (q (w 0x265c34d874d0262 0x1c19f8a070702 0x1e5a004c00b1242 0xe14003400d803a) (w 0x1a4c00040178002 0x7619580008037 0x200fc3350001 0xb7400040218366))) (q (q (w 0xae1bc80008047 0x2016c2b70001 0xba4000403185ca 0xd637980008067) (w 0x201bca250001 0x24440004039935e 0x11e04b80008083 0x2024c00b04c5)) (q (w 0xec000404b921a 0x13611e80008077 0x2027c2290001 0x170c000405180fa) (w 0x15e168800080a7 0x202dc0610001 0x4cc000405d862e 0x18e216800080c3))))) (q (q (q (q (w 0x2032c1e70001 0x5e40004067874a 0x1b60b3800080d7 0x2037c1d90001) (w 0x2c09f40018296 0x2e005817480e3 0x1a3203bc5a90181 0x1e600d802d057e)) (q (w 0xcf408d84051425 0x1b4171806b01ca 0x17401d804b00c2 0x6c016802b003e) (w 0x281c3068007057e 0x1b40418b5280db 0x1b600b8007067e 0x18600d804b00c1))) (q (q (w 0x2bc000818104d5 0xac00f804b006e 0x6c00b8007005a 0x186c03681f10992) (w 0x1c01680148003 0x15c0328060802b 0xde003801b00ba 0x7c00089970029)) (q (w 0x8b402d4001806e 0x9340294015875a 0x1da01bc02b0246 0xac03c806f049a) (w 0x415f801b005a 0x24417a404b800e 0x20ac43c8045038e 0x248401783ef09d6)))) (q (q (q (w 0x419f803701a6 0x12c00b80ff000e 0x600480f10012 0x204c42380df0025) (w 0x265328043002e 0x16c11083ad00a9 0xcc278824d156a 0xb415f80090172)) (q (w 0x14b400d80070056 0x401280068013 0x42dd80688027 0xb402e80668067) (w 0x1c00080438b42 0x2c038881c808b 0x3401780171442 0x2e00085bb002e))) (q (q (w 0x7b40e080230495 0x19c11781e10376 0x1c01685a1002e 0x9140d885348047) (w 0x1a6c1e184eb0092 0x220c298852f0992 0x1a64415879f1032 0xcc0118a210016)) (q (w 0xcfc2f48013008a 0x42dd8017000e 0xfe40c582208027 0x1ac2708309091a) (w 0x18402782e300c6 0xac00f805d0076 0x1c15f801b005a 0x8e000801300ea))))))))) (q (q (q (q (w 0x1e52019c037000d 0x87c0cc803500aa 0x1342d281810042 0x6c0048507004e) (w 0x1d429682bf000e 0x2de450386990002 0x2600980230066 0x239c02889b50061)) (q (w 0x10401c8011077e 0x5c003802d003a 0x113c43f40118036 0x12429a8233008e) (w 0x341c0802f0a62 0x7c01d84690d36 0x5c003802d067e 0x281c00880090036))) (q (q (w 0xfa006c0010026 0x21fc298852f0b22 0x2c34c8b790f3e 0x281c004800d0066) (w 0x26003833f0026 0x2e0168a0f001d 0x600481850001 0xc1415684eb0395)) (q (w 0x132406f803d0556 0x400b809d0176 0xcc1f780a68013 0x36c00a8002801b) (w 0x15c08e819f0052 0xb6c005823f00ba 0x29a001c02b057e 0xc039803712ba)))) (q (q (w 0x1c04c810f0b1e 0x9402f400383e2 0x1c0f880930006 0x62001c0010326) (w 0x400180930ab6 0x2dc58e80268017 0x8240588089000a 0x29c02c84c90012)) (q (w 0x163c00583b1015e 0x400b802d0132 0x1600180070056 0x10c02b81d10161) (w 0x274049800d000e 0xc0008193002e 0x28185000a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def yy_s2419832 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12483436602) (lf 286725) (lf 286725)) (lf 0x7382dc15e0a7) (lf 13624713411) (lf 61030211084363)) (node (node (lf 1695889) (lf 0x7e03a80f806a) (lf 1695889) (lf 1695889)) (lf 7449468967) (lf 5436448837) (lf 15906709681)) (node (lf 0xc805c02a009) (lf 1499191) (lf 0xf406e0348188094) (lf 3162383)) (node (lf 12819095703) (lf 68723570860077) (lf 17114587343) (lf 1105925))) (node (node (node (lf 73733) (lf 0x5d0260074018) (lf 73733) (lf 73733)) (lf 0x1d00b00548298148088) (lf 56629748359235) (lf 8389501035)) (node (lf 1712273) (lf 11879702701) (lf 0x1d80dc06803341940c4) (lf 1859795)) (node (lf 50031738740763) (lf 1515577) (lf 52233044189259) (lf 3211553)) (node (lf 2885984291) (lf 16980091037) (lf 0x6e03601a00a0) (lf 12483338298))) (node (node (node (lf 1630343) (lf 0x5d02d0074034) (lf 1630343) (lf 1630343)) (lf 0x7582bc1560a3) (lf 43985364631560) (lf 61030076833871)) (node (lf 1220629) (lf 3959840803) (lf 16040714443) (lf 0x7e83d01b80bc)) (node (lf 1946378261) (lf 0x5c82dc152099) (lf 0xdc06d834819409a) (lf 3309885)) (node (lf 3557105701) (lf 12819292319) (lf 7315677221) (lf 1187975))) (node (node (node (lf 1679505) (lf 0x7302e80cc03a) (lf 1679505) (lf 1679505)) (lf 15906218155) (lf 0x6783341960c3) (lf 17114718415)) (node (lf 30238247673875) (lf 0x3c01c00d4064024) (lf 679955) (lf 3162371)) (node (lf 0x1b80bc0500274134094) (lf 0x5f82f417609b) (lf 1810589) (lf 3178845)) (node (lf 56628540153895) (lf 12685025441) (lf 0x7783a41ce0c7) (lf 15436144742)))) (node (node (node (node (lf 0x204042011004800c004) (lf 14630920282) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 1384489) (lf 0x1c40d206503181880c3) (lf 0x6e03601ac0c402a)) (node (lf 1433759) (lf 12819243183) (lf 7315497029) (lf 0x7703b01d00b0)) (node (lf 0x3800c8058028008) (lf 0x3e01c00dc064026) (lf 5570617367) (lf 3293455)) (node (lf 1318945) (lf 0x27803d01d00d005801c) (lf 0xfe06f836819c09e) (lf 1187845))) (node (node (node (lf 1122437) (lf 0x7e02600f8018) (lf 1122437) (lf 1122437)) (lf 1400875) (lf 6912794691) (lf 8389500973)) (node (lf 3422724115) (lf 11879686313) (lf 5302214727) (lf 2072821)) (node (lf 0x5d827c13a09b) (lf 31339772715033) (lf 52232909905947) (lf 3211559)) (node (lf 11208532131) (lf 34638576148511) (lf 811075) (lf 14630821978))) (node (node (node (lf 0x420090018008002400c004) (lf 0x7502d00d4034) (lf 0x420090018008002400c004) (lf 0x420090018008002400c004)) (lf 0xea05702b01560a2) (lf 0x7483441920c5) (lf 69826438291535)) (node (lf 0x22803400e0054024004) (lf 12148170915) (lf 0x1dc0de068033c1940c6) (lf 69826438225983)) (node (lf 4093911069) (lf 12416524441) (lf 68725718605853) (lf 3178821)) (node (lf 99517145063587) (lf 0x5f82ec16e0af) (lf 7248560164) (lf 11275395112))) (node (node (node (lf 1417373) (lf 0x6d03200b4048) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 0x7583341960c3) (lf 0x7783ac1ce0af)) (node (lf 3691192343) (lf 0x3c01c00d4048014) (lf 1728707) (lf 3227907)) (node (lf 6375612447) (lf 0x5f82ec1660ab) (lf 16980353181) (lf 3318163)) (node (lf 0x49806c02e014009c044006) (lf 0x5f02f01600a0) (lf 0xee074039c1c40c6) (lf 16912539772)))) (node (node (node (node (lf 1204359) (lf 15704662122) (lf 1204359) (lf 1204359)) (lf 0x300148098048008) (lf 0x28804c0240114084004) (lf 0x7783ac1c60ab)) (node (lf 1187857) (lf 16040452267) (lf 14832738507) (lf 0x7603a01a00b0)) (node (lf 84122774184073) (lf 0x5f82e416e0b3) (lf 5503500310) (lf 3227925)) (node (lf 10805829785) (lf 12685107357) (lf 14832836769) (lf 10201636888))) (node (node (node (lf 1105927) (lf 0x5d02a0074028) (lf 1105927) (lf 1105927)) (lf 0x25406a01700b0056022) (lf 0x73832418e0c3) (lf 15906726061)) (node (lf 5570224147) (lf 1466419) (lf 7449731143) (lf 68726792364093)) (node (lf 0x6d82ec13a09b) (lf 3825639465) (lf 0x5c02d814809401a) (lf 3195179)) (node (lf 12013854883) (lf 69823216672815) (lf 6913024035) (lf 15704563818))) (node (node (node (lf 0x1900a8048022410c084) (lf 0x6402d8090036) (lf 0x1900a8048022410c084) (lf 0x1900a8048022410c084)) (lf 4094042157) (lf 0x1d00d00648318188088) (lf 0x2dc07e037819809c02e)) (node (lf 99516339626131) (lf 12282388627) (lf 14027448521) (lf 69826371108926)) (node (lf 6241624093) (lf 34638710399019) (lf 14832853197) (lf 3342663)) (node (lf 0xb40540294144084) (lf 0x7f82fc16e0af) (lf 61029808365607) (lf 12214919222))) (node (node (node (lf 253969) (lf 0x7f03200fc048) (lf 253969) (lf 253969)) (lf 1433647) (lf 0x75836c19e0cb) (lf 0x7f83bc1ce0af)) (node (lf 0x45806c01e00c005c024006) (lf 0x5e82d414a095) (lf 16443482329) (lf 3178761)) (node (lf 6375596055) (lf 0xbe05e02ec16409a) (lf 6376087583) (lf 3244399)) (node (lf 0x5b82a414e0a3) (lf 4765294659) (lf 0xee074039c18c0a6) (lf 10201735192)))) (node (node (node (node (lf 1597587) (lf 17046839422) (lf 1597587) (lf 1597587)) (lf 0x7482a414e0a5) (lf 13758963909) (lf 0xee07603ac1940aa)) (node (lf 663569) (lf 0x1dc0be05802bc1540a6) (lf 15906513101) (lf 6577340466)) (node (lf 0x1b00b8050026412c088) (lf 0xbe05c02dc164096) (lf 1777817) (lf 3162395)) (node (lf 1319069) (lf 12685058221) (lf 0xde06e03601a00a0) (lf 12080685108))) (node (node (node (lf 581639) (lf 0x7502a00d4028) (lf 581639) (lf 581639)) (lf 0x5d82b41560a3) (lf 0xe6067031c184086) (lf 16980484269)) (node (lf 10403111059) (lf 3557187603) (lf 14966989007) (lf 68726725247036)) (node (lf 0x6d82ec136093) (lf 0x5c82dc16a0a9) (lf 0x6f836c19609b) (lf 3211569)) (node (lf 2751766563) (lf 12819325103) (lf 15504007331) (lf 17046741118))) (node (node (node (lf 237573) (lf 0x7e02d80f8036) (lf 237573) (lf 237573)) (lf 7315365933) (lf 58829979623499) (lf 16040943791)) (node (lf 12147957909) (lf 1482805) (lf 1712329) (lf 17114579134)) (node (lf 14832345243) (lf 0x3e01e00ec06402a) (lf 16980353243) (lf 3342667)) (node (lf 30239321546787) (lf 12819341473) (lf 0x6e033818808c026) (lf 13422878792))) (node (node (node (lf 647199) (lf 0x7f03680fc05a) (lf 647199) (lf 647199)) (lf 3154468903) (lf 1679437) (lf 16040927441)) (node (lf 0x9e04c025c124086) (lf 0x1e80bc05c02d4164094) (lf 0xf406e03601a40c4) (lf 3244301)) (node (lf 14966595743) (lf 1548349) (lf 8523603999) (lf 3252619)) (node (lf 0x7382dc1520a7) (lf 6644359235) (lf 0x74839c1920a9) (lf 12080783412))))) (node (node (node (node (node (lf 286727) (lf 13422362641) (lf 286727) (lf 286727)) (lf 0x16c0ae054029c144086) (lf 15235326147) (lf 61030211084331)) (node (node (lf 1302663) (lf 0x7f03a80fc06a) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 6241787981) (lf 15906513073)) (node (lf 31337759301641) (lf 34638307680279) (lf 0xf406e0360188094) (lf 3211535)) (node (lf 14966579351) (lf 68723570860061) (lf 17114587295) (lf 1089543))) (node (node (node (lf 172037) (lf 0x6d02600b4018) (lf 172037) (lf 172037)) (lf 0x1d00b80548298148088) (lf 5302198343) (lf 7315742797)) (node (lf 1204243) (lf 11879702697) (lf 1695823) (lf 1859763)) (node (lf 50031738707987) (lf 31339772813353) (lf 52233044189211) (lf 3277089)) (node (lf 2886000675) (lf 0x1f80bd05d02d015809c) (lf 1859683) (lf 13422362629))) (node (node (node (lf 1122313) (lf 0x6402d0090034) (lf 1122313) (lf 1122313)) (lf 0x7582ec15e0ab) (lf 43985364615176) (lf 61030076833839)) (node (lf 29138736029715) (lf 3959840787) (lf 14966972615) (lf 0x7e83b01b80bc)) (node (lf 4093878299) (lf 12416622761) (lf 0xde06d834819409a) (lf 3244351)) (node (lf 3557138469) (lf 17114325175) (lf 6644342821) (lf 10200743943))) (node (node (node (lf 1286277) (lf 0x7502e80d403a) (lf 1286277) (lf 1286277)) (lf 11879686309) (lf 0x6d833c19a0cb) (lf 17114718383)) (node (lf 1677910035) (lf 0x3c01c00d4064014) (lf 6107586627) (lf 3187075)) (node (lf 1302559) (lf 0x5e82ec1660ab) (lf 16980353229) (lf 3195229)) (node (lf 56628003266595) (lf 12416589985) (lf 0x7783a41ce0a7) (lf 15704342535)))) (node (node (node (node (lf 1204357) (lf 15435874321) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 1613893) (lf 0x6c035818809402a)) (node (lf 1695903) (lf 16040468655) (lf 7315628109) (lf 0xee07603a01a00b0)) (node (lf 0x38010006402c008) (lf 0x3e01c00dc064016) (lf 6375923735) (lf 3326223)) (node (lf 0x1200108078038010) (lf 0x27807c01e80e805801c) (lf 14967054545) (lf 1089553))) (node (node (node (lf 1220741) (lf 0x7f02600fc018) (lf 1220741) (lf 1220741)) (lf 58827831894059) (lf 6912860231) (lf 0x2d807c03681a809802c)) (node (lf 5570207763) (lf 11879686313) (lf 6375989323) (lf 16980549813)) (node (lf 0x6d827c13a09b) (lf 3825655849) (lf 0x5e02e016c0a404a) (lf 3227943)) (node (lf 11476967587) (lf 69823216705591) (lf 811043) (lf 15435874309))) (node (node (node (lf 0x6482a4132089) (lf 0x7e02d00f8034) (lf 0x6482a4132089) (lf 0x6482a4132089)) (lf 1417261) (lf 0x7483641920c5) (lf 69826438291503)) (node (lf 86321931657363) (lf 12148170899) (lf 1712209) (lf 8523726942)) (node (lf 6241394717) (lf 0xb905b02d0150098) (lf 0x15c02e816809801c) (lf 3195205)) (node (lf 99517413499043) (lf 0x5f82ec16e09f) (lf 6577225764) (lf 12080021511))) (node (node (node (lf 1679517) (lf 0x7303200cc048) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 0x75836c19a0cb) (lf 0x7f83bc1d60cf)) (node (lf 30238650327059) (lf 0x5e82d4166095) (lf 1728659) (lf 3293443)) (node (lf 4228112411) (lf 0x5f82ec15609b) (lf 1826911) (lf 3195245)) (node (lf 0x4980cc02e014009c044006) (lf 0x5f02e01600a0) (lf 0xee074039c1c40a6) (lf 17046683655)))) (node (node (node (node (lf 1335431) (lf 16912449553) (lf 1335431) (lf 1335431)) (lf 0x380148098048008) (lf 0x66832418a0c3) (lf 0x75838c1960ab)) (node (lf 139273) (lf 12819226791) (lf 15906480331) (lf 811091)) (node (lf 0x1700a004c8258128088) (lf 0x5c82dc14e097) (lf 6308806678) (lf 3277077)) (node (lf 10805829785) (lf 16980091067) (lf 14832771233) (lf 11274616837))) (node (node (node (lf 73735) (lf 0x6402a0090028) (lf 73735) (lf 73735)) (lf 0x25406a01d00b805802b) (lf 0x73833c1920c7) (lf 0x7e83b41d60cd)) (node (lf 0xa403200d0058028013) (lf 3691421747) (lf 7449862223) (lf 8389492828)) (node (lf 0x5d827c136093) (lf 3825639449) (lf 0x5e02d814809401a) (lf 3244331)) (node (lf 0x1c40b205502981480a3) (lf 69823216672799) (lf 7181459491) (lf 16912449541))) (node (node (node (lf 237585) (lf 0x6d02d80b4036) (lf 237585) (lf 237585)) (lf 7315267629) (lf 0x1d00d8068032418c088) (lf 16040943847)) (node (lf 12147925139) (lf 12550824099) (lf 1712335) (lf 0x7f83bc1be0bf)) (node (lf 10805813403) (lf 34638710399003) (lf 16980353243) (lf 3162443)) (node (lf 0xb40560294144084) (lf 0x7f82fc16e09f) (lf 61029808136231) (lf 12482723847))) (node (node (node (lf 385041) (lf 0x7303680cc05a) (lf 385041) (lf 385041)) (lf 3288719399) (lf 0x75836c1960c3) (lf 0x1fc0ef075039819c0ae)) (node (lf 0x5b826412e093) (lf 0x7a82f416a0a5) (lf 16443449541) (lf 3227913)) (node (lf 6375858207) (lf 0xbe05e02ec15409a) (lf 69825364451407) (lf 3285391)) (node (lf 0x7382a414e0a3) (lf 5033730115) (lf 0xee073838818c0a6) (lf 11274616849)))) (node (node (node (node (lf 1597603) (lf 92369177608216) (lf 1597603) (lf 1597603)) (lf 0x7482e41520a5) (lf 0xcc0640314184084) (lf 0xec07583881940aa)) (node (lf 1187977) (lf 1450033) (lf 14832738501) (lf 2007267)) (node (lf 0x1b00b80500264128088) (lf 0xb805b82c814c096) (lf 14564270233) (lf 3195163)) (node (lf 1319065) (lf 12685058205) (lf 0x6f03701b00a0) (lf 12214255621))) (node (node (node (lf 1122439) (lf 0x7e02a00f8028) (lf 1122439) (lf 1122439)) (lf 0x7582b41560a3) (lf 1646665) (lf 0xfc07683a81980ac)) (node (lf 14161207443) (lf 3959873587) (lf 16040730831) (lf 68726725247036)) (node (lf 0xba04f0270136092) (lf 0x5c82dc16a099) (lf 0xde06e036c1a40ca) (lf 3309873)) (node (lf 3557072931) (lf 12819325087) (lf 15772442819) (lf 139271))) (node (node (node (lf 368669) (lf 0x7f02d80fc036) (lf 368669) (lf 368669)) (lf 11879686315) (lf 0x29405a0270130096042) (lf 17114718439)) (node (lf 12147990677) (lf 33538661834789) (lf 1728595) (lf 0x7f83b81bc0be)) (node (lf 12684894365) (lf 0x3e01e00ec06401a) (lf 14832853149) (lf 3178833)) (node (lf 56627600613411) (lf 12819308721) (lf 56631426072614) (lf 14630469639))) (node (node (node (lf 0x21c04e0170078020006) (lf 0x7503980d4066) (lf 0x21c04e0170078020006) (lf 0x21c04e0170078020006)) (lf 4228243499) (lf 5167996997) (lf 16040927409)) (node (lf 0xb604f026012e086) (lf 0x1e80b805a82c8148094) (lf 0xdc06c0348188094) (lf 3260685)) (node (lf 10671579287) (lf 33539064504365) (lf 14967070927) (lf 3187075)) (node (lf 0x5b82bc14e0a3) (lf 5570650179) (lf 15638012073) (lf 12214255633))))) (node (node (node (node (node (lf 286739) (lf 13422960712) (lf 286739) (lf 286739)) (lf 0x1cc0ae054029c144086) (lf 13624729795) (lf 59930565173323)) (node (node (lf 1433735) (lf 0x7f03f00fc07c) (lf 1433735) (lf 1433735)) (lf 11879702699) (lf 7315529805) (lf 15638077617)) (node (lf 0x2000c8058028008) (lf 30239992635415) (lf 6376022087) (lf 3244303)) (node (lf 14966841503) (lf 68723570810925) (lf 0x7f837c1b60cf) (lf 1106053))) (node (node (node (lf 303109) (lf 0x7302600cc018) (lf 303109) (lf 303109)) (lf 0x1d00b805802a414c088) (lf 56630151028807) (lf 7315742765)) (node (lf 1543675923) (lf 11879702697) (lf 6376005711) (lf 1728691)) (node (lf 0x23403a00f0070036012) (lf 31339772813337) (lf 51133398278219) (lf 3178789)) (node (lf 3422871587) (lf 1564735) (lf 843875) (lf 13422862408))) (node (node (node (lf 40134926082057) (lf 0x6d02d00b4034) (lf 40134926082057) (lf 40134926082057)) (lf 0x7582ec1560a3) (lf 0x74832418e0c5) (lf 69826438324303)) (node (lf 29139004497941) (lf 12282405043) (lf 16040714439) (lf 0xfd07a03b01b80bc)) (node (lf 6241361947) (lf 12416622745) (lf 1810525) (lf 3277119)) (node (lf 0x49006802c0140094044004) (lf 17114325167) (lf 7315431461) (lf 10201653272))) (node (node (node (lf 1417349) (lf 0x7e02e80f803a) (lf 1417349) (lf 1417349)) (lf 12685025453) (lf 0x75833c19a0cb) (lf 0x7f83bc1d60e7)) (node (lf 30238650343447) (lf 0x3801a80c8048014) (lf 6107586579) (lf 3195139)) (node (lf 2214846487) (lf 0x5e82ec16609b) (lf 16980353181) (lf 3244381)) (node (lf 56628540137507) (lf 0x5f02f01700b0) (lf 0x74839c18e0a7) (lf 15704580202)))) (node (node (node (node (lf 1335429) (lf 15436226662) (lf 1335429) (lf 1335429)) (lf 0x700300148098048008) (lf 4899512387) (lf 0x6e035818809402a)) (node (lf 1695919) (lf 11745452199) (lf 14027432139) (lf 0x7703b01a00b0)) (node (lf 0x380100064028008) (lf 0x3801b80c804c016) (lf 6308905030) (lf 3178773)) (node (lf 10805829789) (lf 12685107381) (lf 14967054497) (lf 1187973))) (node (node (node (lf 1351813) (lf 98967321215016) (lf 1351813) (lf 1351813)) (lf 58827831861283) (lf 0x5180cc04e024011c084006) (lf 16980484331)) (node (lf 1812127763) (lf 1450157) (lf 7449731147) (lf 2007221)) (node (lf 0x5d8274136093) (lf 3825655833) (lf 0x5e02e016c0a401a) (lf 3309863)) (node (lf 15235063971) (lf 69823216705583) (lf 7181492323) (lf 15436128358))) (node (node (node (lf 0x150098048022410c084) (lf 0x7f02d00fc034) (lf 0x150098048022410c084) (lf 0x150098048022410c084)) (lf 3020251173) (lf 0x1d00d8068032418c0c4) (lf 0x2dc06f035019809c02e)) (node (lf 99516071190675) (lf 12550856883) (lf 0x1500288138098010) (lf 8523726910)) (node (lf 4093878293) (lf 1531963) (lf 0x15c03e017409801c) (lf 3227973)) (node (lf 99517413531813) (lf 0x7f82fc1760b7) (lf 7248314404) (lf 12080701492))) (node (node (node (lf 1679533) (lf 0x7503200d4048) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 0x6d833c1960c3) (lf 0x7f83bc1d60af)) (node (lf 3691175955) (lf 99517816152213) (lf 14698569923) (lf 3326211)) (node (lf 6375596059) (lf 0x5d82cc15609b) (lf 6376087631) (lf 3342701)) (node (lf 0x4980cc036017009c044006) (lf 0x5e02e01600a0) (lf 0x1dc0e8073838818c0a6) (lf 17046757502)))) (node (node (node (node (lf 1597575) (lf 16912621692) (lf 1597575) (lf 1597575)) (lf 0x3801800a404c008) (lf 13490495683) (lf 0xee07603ac1c40ca)) (node (lf 270353) (lf 16040452263) (lf 14027432133) (lf 811059)) (node (lf 0x1b00a004c8258128088) (lf 0x5f82dc14e097) (lf 51682550005782) (lf 3227927)) (node (lf 1319071) (lf 0x5e82ec16a0ad) (lf 14564335777) (lf 11275378728))) (node (node (node (lf 188423) (lf 0x6d02a00b4028) (lf 188423) (lf 188423)) (lf 0x5d82bc15a0ab) (lf 0x73833c18e0c3) (lf 0x7e83b41d60ad)) (node (lf 10134659219) (lf 3959857203) (lf 14027448523) (lf 8389492796)) (node (lf 0x6d827c136093) (lf 3825541145) (lf 0x6e836c19609b) (lf 3309867)) (node (lf 1351717) (lf 0x27c03f01d00d805c01e) (lf 15772475619) (lf 16912523388))) (node (node (node (lf 368657) (lf 0x7302d80cc036) (lf 368657) (lf 368657)) (lf 4094009381) (lf 0x1d00d80680324188088) (lf 17114718443)) (node (lf 99516339658901) (lf 12550824083) (lf 14027432137) (lf 17114710238)) (node (lf 10537361557) (lf 33539064487963) (lf 14832853149) (lf 3195211)) (node (lf 0xb405602a014a084) (lf 0x1fc0bf05d02d815c09e) (lf 60480052543558) (lf 12483354682))) (node (node (node (lf 647185) (lf 0x7503680d405a) (lf 647185) (lf 647185)) (lf 4228259887) (lf 0xda06703301960c2) (lf 16040960209)) (node (lf 0x5b827c132097) (lf 0x1780b805a82c8148094) (lf 14564237461) (lf 3178765)) (node (lf 10805829787) (lf 0xbc05d82c815409a) (lf 69825364451359) (lf 3309935)) (node (lf 0x5b82bc1520a7) (lf 5570601027) (lf 15638257865) (lf 11275477032)))) (node (node (node (node (lf 0xc2051024810c084) (lf 98966247473176) (lf 0xc2051024810c084) (lf 0xc2051024810c084)) (lf 0x1700b00548298148088) (lf 1630279) (lf 0xee07583881940aa)) (node (lf 1319057) (lf 0x26003101700b0050010) (lf 15906480325) (lf 2007251)) (node (lf 1269787) (lf 0xbe05c02dc14c096) (lf 14564270233) (lf 3277083)) (node (lf 1335331) (lf 16980091061) (lf 0x6f03701a00a0) (lf 12214902838))) (node (node (node (lf 1237127) (lf 0x7f02a00fc028) (lf 1237127) (lf 1237127)) (lf 0x7582ec15a0ab) (lf 43985364631620) (lf 1957999)) (node (lf 12013756563) (lf 3691405347) (lf 13893198023) (lf 0x7e83d01d80dc)) (node (lf 0xda04f0270136092) (lf 12416639145) (lf 0xde06e036c1a409a) (lf 3178813)) (node (lf 29140078370853) (lf 17114325179) (lf 15772442787) (lf 1187847))) (node (node (node (lf 0x21804c0160070020004) (lf 0x6402e809003a) (lf 0x21804c0160070020004) (lf 0x21804c0160070020004)) (lf 11611234469) (lf 0x29406a0270130096042) (lf 16040911055)) (node (lf 0x16809c04c0254124084) (lf 33538930286629) (lf 745555) (lf 0x7f83b81bc0be)) (node (lf 12684861589) (lf 0x3c01d80c805401a) (lf 1810637) (lf 3211601)) (node (lf 30239724216359) (lf 12819308705) (lf 60480052314150) (lf 14630838362))) (node (node (node (lf 1302673) (lf 0x7e03980f8066) (lf 1302673) (lf 1302673)) (lf 7449468971) (lf 6241755211) (lf 16040730801)) (node (lf 0xb604f025c124086) (lf 0x1e80bc05a82c8148094) (lf 0xf406e03601a4094) (lf 3293453)) (node (lf 12819095707) (lf 33539064504349) (lf 17114587355) (lf 3219847)) (node (lf 0x7382bc14e0a3) (lf 6644392003) (lf 0x7483981900a8) (lf 12215001142))))) (node (node (node (node (node (lf 548899) (lf 14630469649) (lf 548899) (lf 548899)) (lf 0x1cc0b6057029c144086) (lf 15235342531) (lf 0x6e03601ac0c404a)) (node (lf 1695879) (lf 11879702695) (lf 6241755205) (lf 0x7703b01d00d0)) (node (lf 0x38010006402c014) (lf 34638307581975) (lf 6376022039) (lf 3260687)) (node (lf 0x1bc0be050027c134096) (lf 68723570810909) (lf 0x7f837c1b609f) (lf 139269))) (node (node (node (lf 565253) (lf 0x7502600d4018) (lf 565253) (lf 565253)) (lf 0x1d00b805802a4148088) (lf 6912811079) (lf 8389501005)) (node (lf 1812111379) (lf 1450159) (lf 7449747535) (lf 0x7a03881a40b2)) (node (lf 0x23405a01d007803801b) (lf 3825655861) (lf 51133398278171) (lf 3227941)) (node (lf 0xc40320150098048023) (lf 34638576148527) (lf 876643) (lf 14630469637))) (node (node (node (lf 0x420050018008002400c004) (lf 0x7302d00cc034) (lf 0x420050018008002400c004) (lf 0x420050018008002400c004)) (lf 0xba05702b01560a2) (lf 0x68832418e089) (lf 69826438324271)) (node (lf 0x22801c00c0054024004) (lf 12550840499) (lf 16040845519) (lf 2089087)) (node (lf 2214830101) (lf 0x5c82d4152099) (lf 68725718605901) (lf 3350935)) (node (lf 95119098552483) (lf 17114325151) (lf 7248560196) (lf 11274616839))) (node (node (node (lf 1679493) (lf 0x7f02e80fc03a) (lf 1679493) (lf 1679493)) (lf 15906250925) (lf 0x6d83341960c3) (lf 0x7783ac1ce0cf)) (node (lf 2080579607) (lf 0x3c01a80c8048014) (lf 1794259) (lf 3219847)) (node (lf 4228128799) (lf 0x5e82ec15609b) (lf 16980353229) (lf 3277149)) (node (lf 56628540203047) (lf 0x5f02f01700a0) (lf 0x77839c18e0a7) (lf 16912449543)))) (node (node (node (node (lf 1597573) (lf 15704342545) (lf 1597573) (lf 1597573)) (lf 0x3801800a404c024) (lf 5167980613) (lf 0x7783b41d60cb)) (node (lf 0xce0570278120086) (lf 12819226795) (lf 13758980293) (lf 0x7703a01a00b0)) (node (lf 88520954929301) (lf 0x3e01c00dc04c016) (lf 6308904982) (lf 3195157)) (node (lf 10805829789) (lf 12685107373) (lf 14966988961) (lf 10200743941))) (node (node (node (lf 1613957) (lf 0x5b02a006c028) (lf 1613957) (lf 1613957)) (lf 0x25403a01700b0056022) (lf 0x67832418e0c3) (lf 15906726093)) (node (lf 3422740499) (lf 1450153) (lf 6375989319) (lf 2072701)) (node (lf 0x6d8274136093) (lf 31339638497305) (lf 0x5e02e016c09401a) (lf 3162411)) (node (lf 11476983971) (lf 69823216705567) (lf 6913024067) (lf 15704342533))) (node (node (node (lf 0x190098048022410c084) (lf 0x5d02d8074036) (lf 0x190098048022410c084) (lf 0x190098048022410c084)) (lf 7315234859) (lf 0x1b00d00648318188088) (lf 0x2dc07e03781a809c02e)) (node (lf 10268876947) (lf 12282388643) (lf 14027448525) (lf 8523595838)) (node (lf 6241361941) (lf 34638710399027) (lf 1810651) (lf 3342661)) (node (lf 0xac0540294144084) (lf 0x7f82fc1760af) (lf 1892455) (lf 12214255623))) (node (node (node (lf 0xcc0560270120084) (lf 0x7e03200f8048) (lf 0xcc0560270120084) (lf 0xcc0560270120084)) (lf 0x1d80bc05802b41540a4) (lf 0x75833c1960c3) (lf 0x7f83bc1ce0cf)) (node (lf 3691241495) (lf 0x5e82e416a095) (lf 14698569875) (lf 3350935)) (node (lf 4228112407) (lf 0xbe05e02ec1640aa) (lf 8523604059) (lf 3162479)) (node (lf 96218610196643) (lf 1597507) (lf 0xe8073838818c0a6) (lf 10200743953)))) (node (node (node (node (lf 1335443) (lf 17046683665) (lf 1335443) (lf 1335443)) (lf 0x3801800a4048008) (lf 13758931139) (lf 0xee07603ac1c40aa)) (node (lf 401425) (lf 16040583343) (lf 14832771277) (lf 679987)) (node (lf 0x1b00b8050026412c094) (lf 0xbe05c02dc1640a6) (lf 1777865) (lf 3277079)) (node (lf 10805813401) (lf 0x5e82ec16a09d) (lf 0x6f03701b00d0) (lf 12080021509))) (node (node (node (lf 319495) (lf 0x7302a00cc028) (lf 319495) (lf 319495)) (lf 0x7582bc15a0ab) (lf 0xce064031c184086) (lf 16980484301)) (node (lf 10403094675) (lf 3557187619) (lf 14027448519) (lf 8389361724)) (node (lf 0x6d82ec13e09b) (lf 12416639157) (lf 0x6f836c1a609b) (lf 3178801)) (node (lf 29139809902627) (lf 12819325111) (lf 15504007363) (lf 17046683653))) (node (node (node (lf 630801) (lf 0x7502d80d4036) (lf 630801) (lf 630801)) (lf 7315234853) (lf 1663051) (lf 16040943823)) (node (lf 10537345173) (lf 0x1740b605a02cc144092) (lf 1712333) (lf 17114710206)) (node (lf 12684861595) (lf 34638576115739) (lf 14832853197) (lf 3293515)) (node (lf 1368103) (lf 12819341489) (lf 60480052543526) (lf 13422362631))) (node (node (node (lf 647175) (lf 0x7e03680f805a) (lf 647175) (lf 647175)) (lf 7449485359) (lf 0xea06703301960c2) (lf 16040960177)) (node (lf 0x5b827c12e093) (lf 0x1e80bc05c02d41640a4) (lf 14832672917) (lf 3195149)) (node (lf 12819112095) (lf 0xbe05d82c815409a) (lf 8523604047) (lf 3342703)) (node (lf 0x7382bc1520a7) (lf 5033746499) (lf 15638257833) (lf 12080021521)))) (node (node (node (node (lf 1089541) (lf 0x5b026006c018) (lf 1089541) (lf 1089541)) (lf 0x1d00b805802a414c0a4) (lf 4899528771) (lf 1941613)) (node (lf 1450129) (lf 0x13001880b8058010) (lf 15906611405) (lf 2007219)) (node (lf 50031738724379) (lf 0xbe05b82c814c096) (lf 1794139) (lf 3178785)) (node (lf 2617548835) (lf 16980091053) (lf 0x6f03601a00a0) (lf 12482723845))) (node (node (node (lf 1368199) (lf 0x5b02d006c034) (lf 1368199) (lf 1368199)) (lf 0x5d82bc1560a3) (lf 40136872591368) (lf 69826438324327)) (node (lf 0x1a40b204d0258128093) (lf 3691405331) (lf 14966972619) (lf 0x7e83d01d80bc)) (node (lf 1286173) (lf 12416639129) (lf 0xde06e036c19409a) (lf 3277117)) (node (lf 3020234789) (lf 12819292335) (lf 7315677253) (lf 1105937))) (node (node (node (lf 1417361) (lf 0x6d02e80b403a) (lf 1417361) (lf 1417361)) (lf 12684992683) (lf 0x29406a02d013809804b) (lf 16040911023)) (node (lf 1237015) (lf 33538661720085) (lf 680003) (lf 0x7f83b81bc0be)) (node (lf 14832607389) (lf 0x3e01d80c805401a) (lf 2072797) (lf 3342673)) (node (lf 56628003282983) (lf 12819243169) (lf 0x74839c1c60a7) (lf 15435874311))) (node (node (node (lf 1433745) (lf 0x7f03980fc066) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 7315497035) (lf 15906709713)) (node (lf 1253401) (lf 0x1e80bc05c02d4148094) (lf 0xf406c0348188094) (lf 3326221)) (node (lf 14966579355) (lf 68723570860085) (lf 14967070879) (lf 57349)) (node (lf 0x7382dc14e0a3) (lf 0xc40520250118088043) (lf 1925227) (lf 12482723857))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221e09d800b00dd 0x1852444c1f90bdd 0x1ea445c4030802 0x1df4381488d8e06) (w 0x223e004807b0dca 0x1b320f3c1e503ce 0x1a8c44448918756 0xb1c1c683709113)) (q (w 0x1b1635486c49127 0x225623885850a75 0x18ce31a863300dd 0x1bd231ac4270ba9) (w 0x2402e86e10ef6 0x22663708008912f 0x1bde02e86e70ded 0x1df439047038e06))) (q (q (w 0x227614981b29137 0x1874136849300dd 0x16d4353489f8c2e 0x228e0f083089143) (w 0x14f2452c0e90615 0x3b40f348a78272 0x102c2e548a981de 0x22b624986bc9157)) (q (w 0x181a457c297011d 0x1872303c5a70c42 0x91430e48b18ca6 0x22be26288ae9167) (w 0x1b9c37285a90011 0x22b624888ac8dcf 0xb8245ac5a50b91 0xfb245bc2b506fe)))) (q (q (q (w 0x22ee19b88b9873a 0x13742b6842b0a19 0x143425985d4917b 0x8c17248bf8856) (w 0x230e15a88c1804a 0x17d4462c65b0be1 0x23261588698918f 0x172a395c7790e55)) (q (w 0x10942ea48cb8b4a 0xb1419c831a919b 0xe7e1cf806e919f 0x14f2468c64b00f5) (w 0x159403748d38a9e 0x235e27388d291ab 0x234246cc2af07d9 0x1dfc36786cd0966))) (q (q (w 0x8410948d18f0e 0x23763c988db804a 0x237e16283370631 0x1b3a470c3bd1125) (w 0x159c35e48e38ad6 0x239e32d86d691cb 0x13e2474c2130f25 0xce446e48eb882e)) (q (w 0x23b6166831891bb 0xfaa106c20d0f25 0x12c436548ef855e 0xe4c1b848f18a1a) (w 0x1df438d48f3859a 0x1b3c25986cc8e37 0x1c663bd871891eb 0x1ba47bc41909f1))))) (q (q (q (q (w 0x129c36548f98c72 0x23ee149808e894f 0xdc247ec1f9119d 0x17aa47fc2cd079a) (w 0xedc476490183f2 0x240e2d285da91db 0x16942ea4905884e 0x24261e188de920f)) (q (w 0x232a47cc63711f1 0x1eac485c027004a 0x243e32486ca921b 0xb92488c39d0d81) (w 0x1a8c30b49138566 0x245e1bf835a922b 0x1bbe03d86ef0e15 0x23ba385c34311b1))) (q (q (w 0x75c46e48d98686 0x23441d2831f0632 0x129425348d1858a 0x129e0fc890c894b) (w 0xc7c3c981d711b5 0xac447683b7067a 0x230e46182e50f3e 0x83246dc5ad0c69)) (q (w 0x1ec3d5827703f2 0x1c7c371870111a2 0x1b340eb85770316 0xcdc1d2831b0d9e) (w 0x843bf82c511be 0x16602c8787004a 0x43402c88c30f2d 0x16601280230042)))) (q (q (q (w 0x23a2106c89b0ec5 0xc6418f833d03ae 0x8c01082e50562 0xf0c46f8797004a) (w 0x39c06f80590f6e 0x1d1202cc0e90f36 0x1ec1da87070ee6 0x1e5c25388ce8e8b)) (q (w 0x16419a83330f26 0x16606f80e90f36 0xc6a253c6550da9 0x18843d7476383ae) (w 0x226e31e86ca8f37 0x89a461c19b0231 0x10cc2f448cf8552 0x23761ce82f891a3))) (q (q (w 0x230a474c51d0b3d 0xf0c36c48c38692 0xf1433186dc9233 0x246e022810c8dbb) (w 0x197c347432f865e 0x247e19e8316923b 0x8921cfc3a1073d 0x23e2490c33d03f2)) (q (w 0x1aa436086bf0ad2 0xe7c31b88e49247 0x14f2472c6a91246 0xc4c17d492389ce) (w 0x1dec3a943138352 0x151c2a4805c924b 0x1c243b48774924f 0x1aca494c07b0c9a)))))) (q (q (q (q (q (w 0x109c286492b8c42 0xe941bc83e8925b 0x27436786b5125f 0x1b8c44c4931813e) (w 0x143c37a80e31133 0x15f440484dd124e 0x6ec0e189311032 0x171c2e486b3081a)) (q (w 0x1fc440285a70c42 0x1ab428c85170ff2 0x20543de87890122 0x2742ce856b1022) (w 0x2012278c4f10142 0x1bd402e49278a2e 0x13c635484f09263 0x1762499c63d0dad))) (q (q (w 0x114431e81d7083a 0x26c2fd868f0442 0x79a2ecc0a1013e 0x1e2404880e101ca) (w 0xd0c3fc49358f7a 0x18fc4998818926f 0xacc49a830a9273 0xd0c1a487f90fe2)) (q (w 0xcf43fe8939074a 0x109c2ed49358c82 0x103431a89351273 0x6d420585d9100a) (w 0x24e249ac8110b4e 0x26c49a821d03ae 0x102c2ec8805013e 0x176640885a7036a)))) (q (q (q (w 0x1fe249ac3c30dad 0x24d43fe83271172 0x18fc34688190c76 0x274030805f0c7a) (w 0xc8440880a1013e 0xc8410e81d70bae 0x27c04d85c70bb2 0x17e0da88110b4e)) (q (w 0x2012030c0c505c5 0x1a4431e85fb11b6 0x27c02f861f0d1a 0x116a02fc8110142) (w 0x1766306860908fe 0xc32306c2b30615 0x1c3406448b981d2 0xc3415989368193))) (q (q (w 0xc8428c87f101d2 0x24de07485108e1b 0x75c0fc870d0ff9 0x26c2fb8221044e) (w 0x6d402f880d013e 0x1c0e381807a80bf 0x872372c77d0dc9 0xaec34c470d867a)) (q (w 0x24f631086b49277 0xcdc3fe493f902a 0x250e0f085da9283 0x14024a2c39d05f9) (w 0x20424a3c5450816 0xb1407e493f927e 0x36417d81130596 0x27404d807d0f82))))) (q (q (q (q (w 0x1fe41ce893e9293 0xde402f87f50382 0x252e1ce87f8927f 0x3a4186820b0211) (w 0xac416280c10ffa 0xcd449f82f705fe 0x6d427889490fe2 0x17c3fa81c10ff2)) (q (w 0x4240228926927f 0x137c44c49278642 0x253620785c69293 0x30449380e91281) (w 0x1fd449f81c10ff2 0x51c064494180be 0x82c370810b0dc6 0x3a41868009124e))) (q (q (w 0x23243fe84df09c2 0x250417e82b1058a 0x169c27887bd0f12 0x1fe40dc81b51022) (w 0x1fd449f83210382 0xd143f840c980be 0x24fc0e087f90192 0x251a064c05f0fea)) (q (w 0x24ec2e386bb09b6 0x1ff440a88010c42 0xbbc19b839d071a 0x1fe449f80c906f2) (w 0x13c402f87f50382 0xfb202fc8110b4e 0x18fc2eb40c9866e 0x1b8e15d830a89e3)))) (q (q (q (w 0x17223fac63f0ba9 0x7fc2f748c98b4e 0x24ee0ff85f2924f 0x175249fc5190fe1) (w 0x15142ce49418c7a 0x253e074850e928f 0xba24a8c1c105c9 0xde435b49538382)) (q (w 0x16940f285d692ab 0x27c04e88ba92af 0x25662da86149177 0x171a4adc1e10bad) (w 0x70445a495d8c3e 0x250620e894092bf 0xdba4b0c3a50dad 0x16f44594963859a))) (q (q (w 0x259630f895e9167 0x1a324b3c0d90235 0x1b2c359863d0c3e 0x16224b4c0a1013e) (w 0x25ae040807d0a9e 0x195440685ad1021 0x25541f448118cb6 0x27c04e83c312db)) (q (w 0x2744b6496f902a 0x1aea4b6c815013e 0x1a34400861f06fe 0x1fe44b686d3077a) (w 0x25b640a80a1013e 0xe941de86e31001 0x3a435b837907d2 0x27419083450fe2))))))) (q (q (q (q (q (q (w 0x187c35c46e3813e 0xfb436983790d1a 0x1ff44b686e307d6 0x28404f809d12de) (w 0x187c35946b9902a 0x1ae24b6c68d0dc7 0x1ae62af896b0a8a 0x253a4b5c37f0d6d)) (q (w 0x37c289496f89ba 0x25ce2a286b692e3 0x1a324bac63f0d95 0x16cc34c49778c7a) (w 0x1d4c1aa800908ba 0x23fc3bd88010dc2 0x253c02e87fd0dea 0x12a41fb811d015a))) (q (q (w 0x11fc1bc814304b2 0x1adc295852d0fe2 0x151440a85190d66 0x14343de80910f12) (w 0x157c40484dd0a1e 0x1ff445d87f8815b 0x20521aac32d0666 0x2b440c855f12d2)) (q (w 0x18d440640ad8a8a 0x12a631e865b1022 0x25b22d9c4270a21 0x2014050809f0952) (w 0x151428b855f102a 0x2024056856f1032 0x12a6382807a815b 0x241a370c3070bb9)))) (q (q (q (w 0x137449646f5884e 0x1d4e31e86cc8e0b 0x1e26050809d0b3d 0x1b32056c0ad0d72) (w 0x18f430b47bd874a 0x204633286d49003 0xdda05ec0bd0275 0x24bc36648bb8c26)) (q (w 0x24be285844091ff 0xc7a056c54f0159 0xad41704969879a 0x1c1c3b9871692db) (w 0x1dba38bc07b01e2 0x196c36a476f8ef6 0xac017850092f3 0x25f6200847692f7))) (q (q (w 0x21ea380c77b0e01 0x1b024bfc5a50b4e 0xacc42749818726 0xbc27f4983856a) (w 0xf1436b49858056 0xa94331868e930f 0x198c1e786d69313 0x23ee01f88fa879f)) (q (w 0x262e1e080f50631 0x1a2a46ac56311a9 0x263621b84b7098a 0x1b3a493c5b9124d) (w 0x144a4c7c3b30af2 0x22b40374991884e 0x248c29d826d02ae 0xaec1d5835a9327))))) (q (q (q (q (w 0x265e0fc8316932b 0x17242e685a90821 0xdbc0ab889e9333 0x16942eb499b86ee) (w 0x267e26c868e933b 0x14424d0c2af0bf6 0xde435a49a38d26 0x268e4d185d4934b)) (q (w 0xdba4d3c1d70439 0x13542cc49a9848a 0xdcc16982489357 0x9741b749ad86e2) (w 0x26c6124836e935f 0x26ce0d881af06dd 0x269a4dac1ab03a5 0x1df43a549a7836a))) (q (q (w 0x26de06082e28e97 0x26e613a82730611 0xdba3a6c7790e99 0x1b940044915922a) (w 0x26ee0cc83e88dcb 0x126634484990d1d 0x26f62b784dd0a19 0x1bf602e87690df9)) (q (w 0x26fe4a786970619 0xb8a4e0c14f05c5 0xc224e1c0c5070e 0x1ada4e2c2830502) (w 0x109c4d149c7870e 0x27262b586d89347 0x1ea4e5c4650c29 0x1aac35f47018e02)))) (q (q (q (w 0x273e0a786b6939b 0x1ba4e8c23d06dd 0x1a324e9c62f0c62 0x16724eac61f09ae) (w 0x5fc1b849d789ae 0x276e025811a93b3 0x1852192c3251149 0x277623885b50cce)) (q (w 0x277e34484bb0d21 0x278626384b90d1d 0xfb24f1c62d0d7d 0x15bc36749e58332) (w 0x27a6238853a93cf 0x25f24f5c2cd132d 0xb40e8497d891e 0x73e01681ce83a3))) (q (q (w 0x106a0e9c02d03a5 0xfc102441b805e 0x81e01f8206840b 0x3f20eac02d03a9) (w 0xfc10140fd807a 0x3ee01e80fa8407 0x22ba07cc03d01f1 0xec02748af8082)) (q (w 0x13601d804c809f 0x14206ec02b01b9 0x10421b40518076 0x10e60208438886f) (w 0x13324dac25d1369 0x8402344cd8132 0x860108048808f 0x10b2024c0270821)))))) (q (q (q (q (q (w 0xdc0f644118072 0x7a601b81e883db 0x3c20f5c03703d5 0x940e240f1806a) (w 0x31e01180c6838b 0xa720c5c0950315 0x16d4458429d812e 0xa7e04b829e885b)) (q (w 0x2442458c33f1315 0xb3c18949118d56 0x262e020898c8627 0x22a20f3c03703cd) (w 0x1ba400448a9806a 0x1bae37580088dd3 0x172004c6ed0011 0x1be402e46ed8df6))) (q (q (w 0x17637f805c8df3 0x1ea37dc70700f5 0x1dec397407b8e12 0x1c1e3be870e8dff) (w 0x1d52384c77d0e61 0x1df43b5470f8efa 0x1bce3bc86f28e5f 0x1c52388c7790e21)) (q (w 0x1de439347158ef2 0x1ba63bc86e88e4f 0x1bea376c7730dd9 0x1da43ab46fb8ee6) (w 0x1bae3b486ea8e63 0x2203dc76900f5 0x1d1c02e40098e8e 0xf601e801c80bb)))) (q (q (q (w 0x72043c0870039 0xc400e47478f02 0xee01d801c8063 0x7201fc03f0039) (w 0x20c00e40418082 0x216042801c8107 0x723aac7bf0039 0x1f7400e47578f82)) (q (w 0x1dae3ea801c8ed3 0x723b9c7c90039 0x1f1400e47798fc2 0x1df63e6801c8ef7) (w 0x723c0c7d90039 0x1fb400e47bf8fca 0x1f163f4801c8f83 0x23a00ec7d10039))) (q (q (w 0x4c04740118022 0x5600a808e8027 0x11a047c785011d 0xcc01040478066) (w 0x11e04980468043 0x13a010c0930041 0xa4026404f8052 0x1460148050809b)) (q (w 0x1d1a3c2c02d1369 0x1e0c0184747803e 0xee014803a8063 0x1d5a3aac78b0ea9) (w 0x1e3404747578f1a 0x1f261db88f2811f 0x1daa3b4c7a90ed1 0x1e543b9476b8f42))))) (q (q (q (q (w 0x1de63d687788ee7 0x1df23bdc7910ef5 0x1e943c0477d8f32 0x1ea63d887be8f03) (w 0x1f123dfc7b90f81 0x1e7400e47b58f6a 0x1f060df88b4803b 0x98630a82610c39)) (q (w 0xbec17c8269039d 0x1f360e088b68f8b 0x176c284c5090619 0x16940f087d18d32) (w 0x10401f85f28fab 0xb401582fe8fb3 0x1f8606c81168fbb 0x214a3f2c25b0c2d))) (q (q (w 0xb5a3f4c82301d2 0x14216bc00b001a 0xb240e740518136 0xbda04dc2f905fe) (w 0x1fb616486a7035a 0x113a479c5b70bd1 0x1064227498d882a 0x27b60c180f8936b)) (q (w 0x27be27485bb0d4d 0x27c62de82c90d4d 0x27ce016802b05f5 0x171a4fac3ab0d9d) (w 0x27e63d489f78b4e 0x25fc4fdc6210b8d 0x27fe4fb888293fb 0x220a500c17f0275)))) (q (q (q (w 0x27fe4ff8a038c42 0x10e2278c5ad09e1 0x60c07d4a058986 0x281e2fa85e881f7) (w 0x282630e8261048d 0x1852505c08d097e 0x274c30b4a0d93a6 0x7f42f94a0f848a)) (q (w 0xcd402282169423 0x285631088569427 0x285e196832b1035 0x285c4178335103d) (w 0x28660748512942f 0x1ab406d839b05f1 0x2876122899a9437 0xc2250fc2370c31))) (q (q (w 0xc9c4174a218576 0xcc441f4a23905a 0x2232511ca230656 0x169434c471b8e36) (w 0x10440048750944b 0x1b041d086328823 0x1c6c09247518d7a 0x289e15a86988e37)) (q (w 0x5400880130ed1 0xe7c35f48099012 0x1d442b485670c66 0x15a638886f88acf) (w 0x1c0a3a8c5a70d31 0x1bda514c3af075a 0x28ae2e4888d0c46 0xc2a262c4c5086d)))))))) (q (q (q (q (q (q (q (w 0x24944984a2d8756 0x7842784a2f88ba 0x8540cf81ec9463 0x6f41704a33842e) (w 0x76c44741bd86f6 0x138c34c4a3583be 0x28e6156868c946f 0x28ee40587df0e05)) (q (w 0x159a51ec3af0d9d 0x1743b64a3f8d52 0x122437b4a418c56 0x243c521c5cb111a) (w 0x29160e085a512be 0x6f2523c4e50dd1 0x292619881bd856a 0x2802525c6530bd1))) (q (q (w 0x12fc4be4a4d816e 0x1b044c986bc949f 0x150452685009327 0xe841cf88ad093a) (w 0x7042e648ad9326 0x29360e0896c9327 0x28ae2d386471455 0x16944af864b1485)) (q (w 0xde45264a438382 0x294e022844294a3 0x295600a8011007d 0x185a0bcc17907d1) (w 0x83a52bc5bd0476 0x85a52cc2770502 0x91a52dc093012e 0x16ac3734a5d835e)))) (q (q (q (w 0x297e258850c8dcf 0x2122530c70f1119 0x139c4564a638b4e 0x1aa42ac86bd0d82) (w 0x23c62bb88f0915b 0x143a532c3311499 0xd72533c0ab014a 0x2c40784a698346)) (q (w 0x31a078c5130a1a 0x4c3b945698ad2 0x152c376876694d7 0x29be13a821494db) (w 0x22538c0450215 0x11743ac805d0f76 0xd6c29186ce94e7 0x54009877c8a47))) (q (q (w 0x1ad23fcc7f90022 0x29de1c08a758c52 0x1f02516c2bb1459 0x12c42204a798c52) (w 0xeb44464a7b894a 0x93c1ac4a7d875e 0x1102127c3810d6a 0xdf40304a7f808e)) (q (w 0x6dc1724061856a 0x107422088029503 0x2a1637386989507 0x28aa543c37d1381) (w 0xad45434a2b8382 0x55405b80dc950f 0x1a641fc850c9513 0xfe607186e509be))))) (q (q (q (q (w 0xcc01b81c10425 0x2a3610085f29517 0x150253dc04514f5 0x19145154a8f82fe) (w 0x14b423e85329457 0x2a4652186cc88fb 0x2892452c3ab1149 0x2a3c29d4a9389ba)) (q (w 0x2a5615a8950951f 0x143254bc4dd0d31 0x15144b54a9989be 0x2a6620f8a989537) (w 0x140254ec37f14c9 0x106a544c53d1512 0x2a862008a9f891e 0x2a8e2d881db0bad))) (q (q (w 0x2a9613b82810429 0x1ada553c74d0df1 0x1a4c2864aa98706 0x12245294aab8baa) (w 0x24be497810a955b 0x2abe25284af0881 0x1a62558c4dd0ea1 0x9cc14f4ab38b5a)) (q (w 0x2ad610b82738426 0x8255bc4811451 0xd428840218de2 0x157c3604ab98072) (w 0x168255ec6a91577 0x1ae604e80a10d72 0xac017855f0a05 0x1ae635c8788957f)))) (q (q (q (w 0x1e260cd833f07cd 0x10da560c1c114b5 0x13f2561c405097a 0x166a562c4e70a9e) (w 0x180c3664ac78336 0x153c43b460386b2 0x22ac27d4ac98abe 0xb940608ac91597)) (q (w 0x136c34983310382 0x2b3636584b10a1a 0xb9408381b707f1 0x28d426f869887f3) (w 0x19322e8c20f0ba2 0x299c16f85d11456 0x1cec0c5829f07f2 0x1bec03d87770e46))) (q (q (w 0xad45668a7d0dde 0xdf419883ad075e 0x2b2a1fcc6cb06f6 0x83a2e8c4db0d26) (w 0x1ca439c81ed053e 0x174434c86e70b56 0xcc454a46fb9592 0x30416f8aca952b)) (q (w 0x136c3498545152a 0xd4c25685330a5e 0x122c2974a958d96 0x28d432684590c16) (w 0x138c37281b7034e 0x1ddc23e869309ca 0x2a5453e8a290dde 0xeb41d782b507f2)))))) (q (q (q (q (q (w 0xd441a9837b06fa 0x29428a43f98d96 0xb9406086fb0ba2 0xad41988ac90382) (w 0xeac32484b106f6 0x193222cc6cb075a 0x1bbc3bb86cb148a 0xebc1be86cb1456)) (q (w 0x116622c837b075a 0x70417280c11595 0x14bc26d86930a8a 0x174619884ad0a66) (w 0x138c0638a810dc9 0x28a4383847d09ca 0xad422c85d114fa 0xd4c1bd837d0662))) (q (q (w 0x1f9a1fcc3f90d96 0xcc44604459957a 0xde422c83f908fb 0x1e2441443f9856a) (w 0xfe452645d190b2 0x239440943f98662 0xfe4048c78b0122 0x2b142b7887687f3)) (q (w 0x1bee15a82e50182 0x13642058a5310dd 0x1c1e2cb84fb0996 0x1b9c2e484890b95) (w 0x2b242b98a7d1452 0x30c37d869d0e0e 0x296c0608abd0ba2 0x116423e81c105ca)))) (q (q (q (w 0xad41bc837d06f6 0x15ac19883ab074a 0xdee1fc8331149a 0xfe60cd833f0235) (w 0x294222cc4d70b41 0x129455b447d8662 0x28ca37dc441087e 0x1ec395873b053e)) (q (w 0x1bec21384230952 0xebc28b886f008a 0x204c3f383ad0756 0xcc452480610f66) (w 0xeac1d28abd0ba2 0x24c22188028ba3 0x11f42e844438132 0xbc281437b86f6))) (q (q (w 0x2a741bd447d8056 0x174632985ea86f7 0x46a37dc573121d 0x5401e47078336) (w 0x1a8c50447898026 0x30c15c82e29183 0x137c20f85109413 0xc2c13f830c883f)) (q (w 0x12bc0b9888c9457 0x16dc2dc87a8948b 0x2a0607281e694a3 0x2a5601c86f71489) (w 0x2ade2d582b70d31 0x292a1c2c38514e9 0x11fc5174a4b8b6a 0x14c41fe86050ae6))))) (q (q (q (q (w 0x1221fec6990a5a 0x1a54170460588f6 0x8ba53ac5c9145f 0xdda13cc2790346) (w 0xdd212fc37104be 0x13642294ac582b2 0x2b2e09885409593 0x2b36214842b111d)) (q (w 0x2b3e03580690c75 0x16bc18680ed0dd1 0x12bc2084ad183c2 0x143c15c82b707e2) (w 0x2322208c6990a22 0x12fc2a048c98386 0x176c0738a3495a7 0x2b5e1de86d895ab))) (q (q (w 0x226256cc9190f71 0x80a56dc5a90b56 0x2b762f485ef0cbe 0x2b7e074832d0615) (w 0x15144bd4ae18562 0x2b8e352869f0d6e 0x1ed2572c2af044d 0x1f741bc839d15c6)) (q (w 0x3c006800b0d3e 0xac2af85008fbb 0x1a9434f8ae3805e 0x2ba60e085c895cf) (w 0x2b96014802d15c9 0x239a575c19b07d5 0xf0c16b4aed8786 0x2a5c3b442d7877a)))) (q (q (q (w 0x1ec42d68aef8b0e 0x198432a8779011e 0x1b5c36c865b0cc6 0x2c007800d0562) (w 0xf9a578c7dd05ae 0x200436645918b22 0x1ea42c883a506d2 0x187c1bc876b0c42)) (q (w 0x1ed435986b712d6 0x151457887b915ce 0x1f743be89850a02 0x1a7c351802f0056) (w 0x3c006800b0d4a 0x153c2b7876886d3 0x3400586cf0b23 0x137429547dd801e))) (q (q (w 0x34005854f0ed2 0x185422b8545001e 0x2006351863d0d92 0x1f7440085910d95) (w 0x1acc30f86210f52 0x1514007800d0016 0x16442af87b48b23 0x25ec007800d0016)) (q (w 0x1dea2c8c6a50d3e 0xb5c3ce834515c2 0x2c36b83a50622 0x1b6216bc00f001a) (w 0x1ec42d683c715de 0x198432a8779011e 0x1ee416b865b0cc6 0x3400582b10b22))))))) (q (q (q (q (q (q (w 0x185a16bc369001e 0x11c404743118486 0xec454a890686d3 0x194c36686cb0ef2) (w 0x3400f800b0c7a 0x1b322c8c78b001e 0xc723eec3b1138a 0x1ad2400c1f5077e)) (q (w 0x19c4047497b86fe 0x2b860748106930b 0x1da2573c3b31119 0x34005854309ba) (w 0xaec55984db001e 0x18c1de87a1110e 0x1304263879d0f1a 0x343d8800b0ef2))) (q (q (w 0x19c032866f001e 0xdba032c08f0cd6 0x19436c466b871a 0x1e62032c08f098e) (w 0xb5c190832713e6 0x19633180648f1b 0x1b623d8c3c70db1 0x194443c3c70b06)) (q (w 0x27ce2c3853a80cb 0x2ace376873f0711 0x1b521eec3dd0b35 0x16040474aef80ca) (w 0x1b5a578c3c5078e 0x25541b8406580ca 0x2bd61f9845a95e7 0x1965778af100c9)))) (q (q (q (w 0x1c1e01580290e0d 0x2a1c577c48b14d9 0x1ad44b5824f0a46 0xeac15d878b003e) (w 0x1a7427d4af186fe 0xc9c578447d88fa 0x180c1184af18f72 0x1dcc35a835903b2)) (q (w 0xbec17e834306f2 0x3c006800b005a 0xeac12782d70056 0x1ec39a86ad0576) (w 0xc2c18489c502e2 0x1e0c36689f511ea 0x93e1d582bb0f16 0x1ee412786ad0f19))) (q (q (w 0x1e740328af10f32 0xaec56f424f8f42 0x2b7e3dc878d8756 0x1e443548519157d) (w 0x3c3da8adf157f 0x1e84127800b001a 0x1cfa127c79d00ca 0x1ed256fc38b0dda)) (q (w 0x2c006800f157a 0x2bde273850095e3 0x1aa4017802b0ab2 0x1ed41c98af095f3) (w 0x93c005800d001e 0xc2413d823295e3 0x103444c81e5034e 0x7c05582df0b96))))) (q (q (q (q (w 0x169437f82b30f06 0xc2c5158ae6834f 0x109421088990162 0x10f43c58783003e) (w 0x69c17281bb0b8a 0x17dc3bc85a50d32 0x164434686890996 0x188449886f70f52)) (q (w 0xe141c3861f0c4e 0x7c00586b70d66 0xacc3c5800f001a 0x179c10340b1864e) (w 0x8844cf8451052a 0x2c43c085fb09b2 0x34005802d055e 0x1e740178029001e))) (q (q (w 0x93c1a680650f72 0x22e43bd40b195e2 0x2b94110834903ae 0x2c01682af0bf6) (w 0xacc014800f001a 0xd2438341a7864e 0xbc015847c8467 0x1b242ea44258a8a)) (q (w 0x1de42d284271322 0x75c15782210bee 0x1dec074830d0616 0x34005802d0a32) (w 0xc9c1598029001e 0x1e7421281a70f4a 0x2c605880650f72 0x226407080c30165)))) (q (q (q (w 0x7c34c8ab70b52 0x4520d3c2b30f06 0x66c28c808f02f6 0xdbc1b884a30486) (w 0xc2c51583a5111a 0x1ea444c86f7014a 0x169c2d585a9090e 0x2c3588ae91326)) (q (w 0xa4007800d003e 0xb5c3c587830056 0xe1c1bc82e5070a 0xc9c0e082b305c2) (w 0x139c27d40298f22 0x2ac1fe87690a9e 0x7c00580c70a32 0xbc015800f001a))) (q (q (w 0x1c4417287910f16 0x1e2c35986270df2 0x7c15982e1070e 0x492017c327070a) (w 0xa401783fd814e 0xe1c172834d0e32 0xc9c0e082b305c2 0xbe24386b28053)) (q (w 0x1b3a212c6271326 0x11461d9830b02e2 0x12450989b9053d 0x69c34985cb07ea) (w 0x114401480c3024a 0x1be439c87190e9a 0xe1c21286f71262 0x7c1c282e505c2)))))) (q (q (q (q (q (w 0xc9c159834d0f16 0x136c57140298382 0x30c09286a9034e 0xb840a684510e32) (w 0xc9c15981c105ca 0x69e2568532824b 0x3c3da8125157d 0x17ca092c00b001a)) (q (w 0x18542a98475097a 0x19c31686530d86 0x168c3d687a9001e 0x2ba44af88c903ae) (w 0xe2c1288259041e 0xacc17282e1029a 0x3c3da81c1064e 0x49439e800b001a))) (q (q (w 0x2c01487b50726 0xa61a6800f001a 0x25ca033c6450e01 0xa43b9412586f2) (w 0x3c006800b0162 0x93c3ce80650f72 0x19635682fc8053 0xb40148799071a)) (q (w 0xa612782d70056 0x2c62bb84230a19 0x17c2127c66f1309 0x67c170447d83ee) (w 0x15143594591834a 0x1e7614a82048dff 0x59e0b381690d9d 0x5a629d84c70c29)))) (q (q (q (w 0x1e9623886570c29 0x93e006824f0f39 0xbea3cec3c31391 0xb5c015802d0d5a) (w 0x1e4428c82328057 0x1df419887950666 0x3c00683210056 0x189c536402d8016)) (q (w 0x1e561e686d68467 0x133245cc6f1008d 0x134c3434985894a 0x27262b7850e9373) (w 0x1afa3b1c0df0ec5 0x3400787b506f2 0xadc44c4abf8016 0x1e0c00f82b915c7))) (q (q (w 0x10342d485ca95cb 0x2bc631f86cc95cf 0x3e257dc65d1371 0x2c18b831b0782) (w 0x25ea57ec02905ae 0xe141bf86b70466 0x279c3b48af90f6a 0xe941e180610f72)) (q (w 0x7c47683190f42 0xb401482d70f16 0x34005802b0efa 0x13744e44233801e) (w 0x248c54d87b49393 0x2c4e4876915f2 0x1e8456c800f001a 0x3c015877d0052))))) (q (q (q (q (w 0x2bca015c00d0016 0x27243b489230a8a 0x1f243da86d90f72 0x27b418a817b0056) (w 0x2bf411980df01f2 0x2c01482d70ef6 0x1c1a015c00f001a 0x14f2015c02b0a32)) (q (w 0x1d3c02442338276 0x1c1e2bb890e862b 0xdec0308a491521 0x1df43c58783003e) (w 0x3c006800b0ee6 0xe1c06282e88f43 0x7c521862b13db 0x18fc0e088cb0912))) (q (q (w 0x1e0c325888d0e5e 0x2be43da472f8f16 0x3c006800b070a 0x1b340ef87449487) (w 0x1e84521872f0bae 0xa4180878b0f06 0x16943be877315d2 0x1cbe007800d0016)) (q (w 0x15dc2b785790ed2 0xb419e833f0ef6 0x2c0158029066e 0x2a9a3d0c00f001a) (w 0x41c2148049018a 0x39c0b389910a26 0x1e2c00f872f1486 0x1c1c3d088cb0912)))) (q (q (q (w 0x7042d2802d15d2 0xcfc3bd833d0ee6 0xac01483370efa 0x41e007800d0016) (w 0x143407380e31599 0x1da426e89c9156e 0x1b3c3658283020e 0x1e2c3c1801f0f42)) (q (w 0xcdc3be833f0ef6 0x34005802b0052 0x9c41024107801e 0x143406f8acd063e) (w 0x1e0c006801f0a1e 0x173c01482d70f16 0x1e763ce80288e5f 0x1e7428780e70e5d))) (q (q (w 0x137455b86990572 0x1cbe01483c30b4a 0x3e418f824f0dad 0xa41e1800b05ae) (w 0x93c2c386d8849f 0x1da2127c0290786 0x41c3dc824f0e5e 0x1df419e833f0ef6)) (q (w 0x2c0158029066e 0x1b5a083c00f001a 0x15d4367424f8caa 0x1e762a486b68e5f) (w 0x2c3da86a90d7d 0x23a3d0c00d001e 0x281c3b48433026e 0x2b9c1f987810a62))))))))) (q (q (q (q (q (q (q (q (w 0x16d408e824315ca 0xdc41b789310ca6 0x1ac431083870f52 0x187c24483b70f42) (w 0xad42e485cb0ed6 0x1e2c00f86950d2e 0x70408387ad05ae 0xac014833d0ee6)) (q (w 0xde4007800d0016 0x1da409b8368811f 0x90c30a84570a62 0xdbc32985b5023a) (w 0x1ac431087a906e2 0x1dac1bc82d70c3e 0x2c007800d0f9a 0x16a4212889686d3))) (q (q (w 0xedc1b485c90b56 0x1e0c00f87cd0ed6 0x70408387ad0f16 0xac014833d0ee6) (w 0xb4007800d0016 0x15ac4f38ad886d3 0x11ec298852b06a6 0x1d0437c838b090e)) (q (w 0x16ac2d486eb0dd2 0x1e0c00f89930b92 0x1da40e080290f16 0x3c00687b515f2) (w 0x187c55f43538016 0xda43da86a906a6 0xac014833d0ee6 0xd4e007800d0016)))) (q (q (q (w 0x284a1b4c6a90d4d 0x1d34024804504e6 0xfd437b86f90e72 0x1a4c2e485cb0912) (w 0xb9406280c306a6 0x7043c5801f011e 0xac014833d0ee6 0xb4007800d0016)) (q (w 0x1ed41c987a0811f 0x9ce006800f0016 0x75c20881010425 0x16d432985f50bd6) (w 0x1e04139893d0f52 0x12244988ae515ce 0x1dac2e485cb0c3e 0x25b406286950d2e))) (q (q (w 0x70404782e905c2 0x1e0c00f833d0ee6 0x1eb4015802d0f16 0x3c0068029020e) (w 0x17dc480401f8016 0x40633a859c811f 0xfa2083c17b01f1 0xc7c0eb820f0536)) (q (w 0x1f2409e817b02ea 0x18c0058af90726 0x18e01483b705ae 0x1dac03183850f69) (w 0x2c19e87731492 0xac016800f001a 0x2e00f81c30052 0xac00583370f31))))) (q (q (q (q (w 0x19a4188400b8052 0xcfc3c8400d8b6a 0x2e014802b0016 0xf0c007c33d0639) (w 0x6ec15b82e4803f 0x744b4876a8053 0xf415882b3056a 0x27aa015c00b007e)) (q (w 0x225a016c33d076e 0x29642eb40638372 0x1f04031427383be 0x194c2f64063916a) (w 0x2c2b342d78b6a 0xb1419b831a86a7 0x16d433285f287eb 0xc9c15982e08823))) (q (q (w 0x2c3ab88d48acf 0x17b6355839d0d82 0xe742f686390d7d 0x15bc36545ed8d56) (w 0x1aac1ce8aba8d7f 0x1e0e12e82468eaf 0x11d23c5c1570275 0x127420d4791891e)) (q (w 0x57c0ac83728f33 0x18ce00586328f43 0x1ba3d6c00b113d 0x2c1cf406f8016) (w 0x1ee600588e4873f 0x274a3e4c00b11f1 0x2c4cd489f8016 0x235600588d491cb)))) (q (q (q (w 0x1023ecc00b0fb1 0x2c01f40418016 0x21e0058086807f 0x20a01ec00b0079) (w 0x2c50640838016 0x216005808491f3 0x283a4cdc00b1439 0x2c45649d38016)) (q (w 0x27ae0058a54915b 0x1e22506c00b147d 0x443bd400b8016 0x1e263f88013002a) (w 0x283e2738ad31245 0x287606980db0279 0x1732517c5c1145d 0x168251fc027004a))) (q (q (w 0x1ab417c4a4389b2 0x1a7c17a4a5581b2 0x17dc10142f585fe 0x230420285e90be6) (w 0xb243ec82c5058e 0x1a4217fc2cb0b6a 0x5400e48c1855e 0x2a463fe80130022)) (q (w 0x17aa4a6c6271299 0x2a9e2fb8a9b83ee 0x2aee26c85170b2d 0x14ac0b581450e35) (w 0x138c523416b8a66 0x127c0af806e8a67 0x1c6e2e0869882bf 0x1a4c26f84e115a9)))))) (q (q (q (q (q (w 0x2aac28685130c92 0xb4c16a801c948f 0x9ac44e88e4957f 0x1ba44ec5bd0c1e) (w 0x186a569c395072e 0x222c54f4ad5848a 0x142634b85089117 0x185254fc2af0d11)) (q (w 0x2b6621c8407080a 0x2b962e5869505c9 0x2bce35680d909f9 0x46c08c80b501f9) (w 0x2bf606f88de95f3 0x1e6257fc9b30405 0x100c20d47998806 0x2c0e09c85409603))) (q (q (w 0xba2582c6210b91 0xdd24e7c387139e 0xd0c10e4b078272 0x2c2e35486bc9613) (w 0x18b402f4b0d8abe 0x2c3430f86b914ea 0x157c35486c106f2 0x157c35486c11296)) (q (w 0x17c1aa893e80bf 0x11cc29d405f8d72 0x1b0627788a686ab 0x265a259c4b314bd) (w 0x15e428748a7867a 0xec4366493f81ce 0x297e1d287529297 0x2c36367816f0a1d)))) (q (q (q (w 0x24b43fe8aed1019 0x14643f8856b129e 0x16742c48517100a 0x1374050809d015a) (w 0x1f403f80811012 0x187c4d2407d8d72 0x18f41d2868d07d2 0x15f440c86cb0d9e)) (q (w 0x2742ce856b00fa 0x17c40a80a1013e 0x15bc496405f815a 0x6a40e7407d89ba) (w 0xde40da82f680ff 0x18842d3893d0b92 0x27615983248103 0x267204fc1b50b91))) (q (q (w 0x28632586cd04fe 0x1722056c3c3123d 0xc320cfc5ab033e 0x1ae607483258566) (w 0x19543f8c3bd0dad 0x146c06c89da8ffb 0x7c418b4805868e 0x20561228616901b)) (q (w 0xc5a40cc1ab039d 0x6c4101491f8786 0x3641a382fa8363 0x2c3e1d58a2093b7) (w 0x27aa588c337123d 0x17c47d49eb8026 0x2c4e06780be91f7 0x4400a80130fb1))))) (q (q (q (q (w 0x2e40834b1580be 0x23464688b14820f 0x4c00880150ef1 0x16d45284b1780be) (w 0x1e0e0d5878294a3 0x181252ec28d14b9 0xcf440043f387e6 0x20062de8ad48c0b)) (q (w 0x2912508c5b91421 0x197c5534a458072 0x1fd62d687f4954f 0x28ea505c4c71415) (w 0xdc51a4a3b8f56 0x2b3601c8acc946b 0x2b5602f815500dd 0x27f2464c6251191))) (q (q (w 0x17c4f549fd8bfe 0x89258cc29513d7 0x6044574b1b8096 0x5400887b4963b) (w 0x167a58fc05f0026 0x19b436b4b218336 0x19b633689869647 0x23924c3c3d11645)) (q (w 0x17c34f869b0486 0x2c8e0fa831691cb 0x2a592c5a50b8d 0x4ea005c05f0022) (w 0x56409d4b278172 0x1a740acc5430a76 0x2cae0e088309653 0x20fa596c49108ed)))) (q (q (q (w 0x1fe2597c8410576 0x27ea598c661078e 0x7f40d949fb8b4e 0x24a2599c69f0d36) (w 0x1b2c2958283095a 0xf143fc4b358d9e 0x1bc44e8084966f 0x11cc23581310272)) (q (w 0x5bc28a489d80be 0x181a28ac5790d9e 0x227c3464b3988ae 0x2cee02f858f0332) (w 0x1a7c0c181850631 0x23541cf86c2967b 0x1a2434382ad09ae 0xf1c59b4b3f80be))) (q (q (w 0x2d062fd8690966f 0x14c4295816d07f9 0x1b5414b8b3082db 0x7840f281c487fb) (w 0xaec5128846838b 0x211426e83bd1082 0x14c61fe8b370b0a 0x14c4598c3c3107d)) (q (w 0x17cc1de8a5c8a63 0x1a6c30e82610a62 0x2cdc25f84c30da6 0xaec3a8453187fa) (w 0x13741de88410ea3 0xff459b8585108a 0xff659885311092 0x2c6a298c32d107d))))))) (q (q (q (q (q (q (w 0x18fc4244b1b8bf6 0x2cde0a9859c9663 0x2d0e2fa84d90d0d 0x2aea5a2c3a511c5) (w 0x153c3678b478ad6 0x21341d289e7108a 0x15d42a54b4987fa 0x1bb437b8767111a)) (q (w 0x17244a6815104aa 0x24f4310892b0c8e 0x1a744694b4b8b4e 0x2d364f3884491a7) (w 0xe94367856b11a6 0x2d3e0be83fd109a 0x1cd43be80a30dd5 0x211c0da82311666))) (q (q (w 0x16942d585cd06be 0x253420786950b52 0x474420838114da 0x211429e8473113a) (w 0x9c42b5869f0d3a 0x1ad4359854502a2 0x18f430b861d0c3e 0x2d2c424828f0d36)) (q (w 0x1f2c3cb87f70d9a 0x21341d288f50d9e 0x2d3c3fc89e707fa 0x21341d286a91096) (w 0x1bae5a4884307fa 0x213444ec3a513cd 0x2d2c4214b3387fa 0x14ec25e8b49940e)))) (q (q (q (w 0x1a7434d892b0a8a 0x128c3fb87970f96 0x1b3c2b5863d0dd6 0x212c3668af1108e) (w 0x2d341fe884d074a 0x2d3e1fe884d074a 0x212430a84711699 0x18f4375869b169e)) (q (w 0xff442683a50d9a 0x2ccc4f48844969f 0x1b3c2b586eb0d3a 0x187c3598545074a) (w 0x212c1fe884d169e 0x1f2c34d8b489667 0x1bac25187f70f2e 0x2bc4423863d0d9e))) (q (q (w 0x212c3668b331092 0x2cce1fe884d074a 0x2ccc25e853b1699 0x2d3c30f86b30a8a) (w 0x1a7442586cf0ad6 0x1bac1fe884d074a 0x5ec59343fd8d52 0x2cce00c80f8964f)) (q (w 0x2d2616a82d30ef9 0x1bc2aa812b0a79 0x9225a6c05f08d6 0x11d25a7c01b08de) (w 0x91a5a8c4bd080a 0x18642de8b53851e 0x543b54b558c2a 0x2d5e02f80130022))))) (q (q (q (q (w 0x186c30a8291048d 0x2d6e2ab854096b3 0x17c2ae856100dd 0x140428b841a96bb) (w 0x6144ec4b5f89fa 0x17bc58e85ea93b3 0x29aa58ec05f0636 0x14ea535c05f002a)) (q (w 0x18cc30b4b6188ce 0xd1404d4b6380be 0x17c569409b81aa 0x250c34a830c95a7) (w 0x127424f850096cb 0x1b5c58c831e96cf 0x2dae13481d296d3 0xf2582c5a71609))) (q (q (w 0x13a427582fb0392 0x1ba5b6c6ad0d4a 0x2dbe02f855b0aae 0x17d432e84330be1) (w 0x22d412c82e096e3 0x4c40374b738386 0x1a7c1b78371047a 0x17c3194b7580be)) (q (w 0x1eb602f87ac8c67 0x22ba037c05f00dd 0x17c02748af80be 0x13602f804c809f) (w 0x1ee21cfc05f073d 0x17c3e447b980be 0x227e02f889e8f93 0x5246ac05f11a9)))) (q (q (q (w 0x17c008401580be 0x4e02f80128023 0x266a47cc05f11f1 0x17c4e9499b80be) (w 0x22b602f88ac93a7 0xd4a506c05f1419 0x17c0af435380be 0xa4432b8a6a80bf)) (q (w 0x1dca0afc6150c36 0x57e0af85bb0b7a 0x2dde32b86590021 0x24a25bcc23906dd) (w 0xbf25bdc6cd11ea 0xe3c0374a1d943a 0xf140094b7d8722 0x1b5436b81850b02))) (q (q (w 0x906120801296ff 0x198c33088870025 0x15243814b7f96fe 0xad4291896a9703) (w 0x13142f74b8386fe 0x72417b44c58bd6 0x2e1e2b0889e970b 0x1ba130c26114b9)) (q (w 0x248c29d813108d6 0x1ba5c5c4e71713 0xc6a5c6c39b0732 0x19840054b8f83f2) (w 0x1b5a5c8c3cf0dae 0x17dc4604b93878e 0x2e5619f88ec9183 0x45a033c64700cd)))))) (q (q (q (q (q (w 0x2d325cbc3490336 0x14408c4b4d8afe 0x237635588dc9733 0x2e6e28c8b5d09f9) (w 0x84a5cec4b7086d 0x4225cfc335008a 0xf25d0c335008a 0x265a5d1c5b90b6e)) (q (w 0x2d625d2c2c50672 0x196c36d4ba788e6 0x197432f800a9753 0x19a4333800a9757) (w 0xefc005831a975b 0xf0447d82c5066e 0x61414b8012975f 0x543df4bb1898e))) (q (q (w 0x131c14b8bb38022 0xedc1b84bb5830a 0x2ee619e8b8e976f 0xc725d8cbb11769) (w 0x10c44444bb581ea 0x198c36b48898bf2 0x2ef60e682f49777 0x2a474c4d911d1)) (q (w 0x14025dfc6570cb2 0x25f42a049b7936e 0x8925e0c4e7141e 0xfaa5e1c2af0bee) (w 0x4c5d94bc5877e 0xd5627683549767 0x2f1e035806d0745 0x2f26037846b11f1)))) (q (q (q (w 0x2aea5e5c1e70611 0x120c5364bcd8a9e 0x2f3e273853a8907 0x21325e8c5a70b95) (w 0x2f4e41e8a0315d2 0x2f3a5eac1c10b95 0x2f4c4424bcf8b0a 0x2f5e0da85ca97a7)) (q (w 0x22125ecc97f0b95 0x6d45ec4bdb93fe 0x1bc20582ad04de 0x2f763108ae897b3) (w 0x11c420d85f517b1 0x139c00d853b08c6 0x283c1b0813106d6 0x2f7e1a28a5497b3))) (q (q (w 0xbda5f0c3db0d19 0xe943674be38d5a 0xef45a28bda97cb 0x2f6425f88010816) (w 0x2f6650783610d8a 0x27f442481c11071 0xcdc17b4be78b96 0x175a5f5cb8d17d3)) (q (w 0xad448b4bed8b5a 0x21fc49c8870922f 0x1ac09d8a0e9273 0x2f6400d80170836) (w 0x55409d4bef8116 0x36c0e5806e97e3 0x16625f9c2cf17d6 0x283c09d81530af6))))) (q (q (q (q (w 0x112c224808b002e 0x185a2cccbd917de 0x4a5ecc297051e 0x8fc0d94bef8772) (w 0x25fc5eb81b297eb 0x13f4508869b0d3e 0x1ac20d844b088a 0x102c5e0813b17e2)) (q (w 0x224273801b002e 0x11161478293052e 0x111622285bd17b1 0x248a5ebc19900dd) (w 0x4a5fbc18502fa 0x11162cc8bf7088a 0x11142cc8bf717dd 0x166624a868c888b))) (q (q (w 0x1f1205bc0b717e1 0x15ec29d4bef866e 0x237616288dc97f3 0x9ba5fdc6cf17b5) (w 0x130436a4bfd83a2 0x2ffe273853b12fa 0x2c7c600c9fb0f51 0x16141e280150022)) (q (w 0x102c5e0817d17fe 0x18fc43e4bff888a 0x25f429d4c039102 0x1a32602c4e7011a) (w 0x2a8429d458b8b16 0x2eca603c4e71576 0x301c2b5857b0d9e 0x2ffc5fb83a5077e)))) (q (q (q (w 0x216c193884c980f 0x302e2058bfa9813 0xf54602856b074a 0x2ffe5fb8bff180e) (w 0x2102598cb31108d 0xb1417d4b2b9656 0x301e20b806e980b 0x21a5ffcb0b17fd)) (q (w 0x302a606c97d0802 0x303429d83bd0ad6 0x2f0409c83610d8a 0x11141d284e717fe) (w 0x2f065c682fc86c3 0x216443e8a311075 0x180c4bd4bff9102 0x2bc443082b506fe))) (q (q (w 0x2c0e2778b029817 0x14ea607c011097e 0x1efa606c6c1181a 0x287c5aa4c118d9e) (w 0x1b45aa4a1f852e 0xa2414b868c96ab 0x287c44584491827 0x13f250fc361052e)) (q (w 0x2a8405b8c158896 0x305e273853b0a7a 0x222e4458b550835 0x36c5aaca3900dd) (w 0x17ec3b981c10ff2 0x306600a80110b96 0x306e5fb857d182d 0x47629e811d06b5)))))))) (q (q (q (q (q (q (q (w 0x1b4c30b822906b1 0xff4015837f023a 0x2c7c60d869b0d5a 0x22545ab80150022) (w 0xd845fb84e7074a 0x2d6208eca1f088a 0x4ec03580691602 0x30421fecaa10a82)) (q (w 0x139c1d283fd082a 0x11141b08bf7023a 0x305444546d38ad6 0x4450784c7016e) (w 0x139c60b86d30032 0x222e50f836117ee 0x23ec00583dd0635 0xf54273853b08e2))) (q (q (w 0x1b4c505801087bb 0x1a6c34f84f307ba 0xd845fb811d1116 0x4765858a1f088a) (w 0xf7627789e90021 0x1864350836b0a81 0xef408e436b8c2a 0x222e52f87be8da7)) (q (w 0x168c34d8c1909f9 0x1124369888b0c2e 0x1b411e8aa10896 0x2e2c29d8085010e) (w 0x111420583550d82 0x2fdc273811d06c2 0x22561dc811c9117 0xdac31e86d11761)))) (q (q (q (w 0xdae2b583a51542 0x1054368c8e30f7d 0xd8422283a506d6 0x4744458895181e) (w 0xbf208ec6d317ee 0x17cc4bf436195a6 0x44600436b8b46 0x111658f80150026)) (q (w 0xbe2369c08d07a9 0x2e3417c488b866e 0x27a61628bee912b 0x2faa505c33b1809) (w 0x3a44104a0f858a 0x2c0619c8c04943f 0xd82369c08b0da5 0x1b345d94361858e))) (q (q (w 0x186c30b84710c7a 0x2fae16981d09763 0xea5f7c5fb0835 0xb1c5f54b139626) (w 0x13262bd84c897d7 0x2f4208ec54f0239 0x20ec4258bd18382 0x198c152868c97ef)) (q (w 0x2f3c4f9813b0022 0x1ac24a849b16b6 0x239c550841b0bfa 0x4409d49f3823a) (w 0x16142c3844496b7 0x161e153868c888b 0x1b642228bcf8cc6 0x27cc224811d0816))))) (q (q (q (q (w 0x27cc2ac8b0a93e7 0x27ce0e0884a8ab3 0x14ea2acc4e70ab1 0x2c2e550841b0936) (w 0x300642b8a1513ed 0x165a4fdc9fb10c5 0x153c608c44b0892 0xeac4fd4c159616)) (q (w 0xeac42c49fb9802 0x80418f4c0190ca 0x150459380bd16b6 0x2c9c3028b5a817b) (w 0x15fc05e85fd0a82 0x300205ec57b12fa 0x161a4fdcbfb13f6 0x27ec5ed4b278cbe))) (q (q (w 0x106c03580bd0ad6 0x30542a7811d0816 0x226c51c40bd8ab2 0x1064521819900de) (w 0x102c2a78bdb0ad6 0x305405e844b0892 0x177c18f40bd8ab2 0x86418e45598d4e)) (q (w 0x15642fe83391602 0x2f63dc80bc8bbf 0x2a4fdc17f016d 0xc6418b803d03f6) (w 0x2f627380bc83f7 0x21ba4c1c983165d 0x20a580c87d125a 0x47436b4a5794ae)))) (q (q (q (w 0x2562597c0bd0caa 0x256655085fd0ca6 0x2d6e29d89fb0a81 0x4ac09a8a5700dd) (w 0x16f411d861a94af 0x16f4120861697f7 0x290c51c8bd6982b 0x1124225841917af)) (q (w 0x1b2a60cc0bd12b2 0x2ecc60b8c1b8ad6 0x306431e86590cae 0xd7260bcb2f017a) (w 0x2ddc2c54c1986fe 0x15045ad8a0109fa 0xabc035848f1616 0x2f460b8bef0bf6))) (q (q (w 0x13cc2248bd696b7 0x2f430a846b1542 0x1b4460844f38d36 0xc7c1fe801d0756) (w 0x2efc0098bb316ae 0x19645bb86571632 0x4745ad869f09e6 0x290a05ecb2f017a)) (q (w 0x2a8422583fd832a 0x139c2a780bd151e 0x13ce260897c817b 0x14ea368c1cd17c5) (w 0x20a36fc6df09e6 0x8ec0d94135826a 0x21844fa88548367 0xc9c199881e965f)))))) (q (q (q (q (q (w 0x1854148861a96b7 0x2f5e1a182fa977f 0x1b1205ac0b50079 0x28443ec46c5873e) (w 0x65c08a47d9962a 0x4bc0428246822b 0x24b442a419780d2 0x195436d4a1190a2)) (q (w 0x305e095806e9823 0xd741ad827b0461 0x15042c2897c84f7 0x11c45fc497d8a7a) (w 0xf401f800e97f3 0x5a62388168983b 0x167260fc9f5107d 0x248c52b81750cf2))) (q (q (w 0x163c1f441758afe 0x60c0bd853e8cf3 0x2e605c803c9843 0x2f8a611c0c105f9) (w 0x211a612cb8d0686 0xc72613c86112f6 0x2bca614c9eb0016 0x18fc31a4c2b8a32)) (q (w 0x30be51a85da985b 0x3e2618c201062d 0x6d45f14c219842 0x19545e44c3386f2) (w 0x30de2be8596986b 0x1c0a5facbf50025 0x14dc3534c398142 0x2fd41bb836f05e6)))) (q (q (q (w 0x16e400981fd047e 0x16b461642f3858e 0x21f4440886f0a6f 0x15ac4ba4c2d910a) (w 0x1ea460687790f7e 0x1bc1b7823d0472 0x112420c8c3715a6 0x13f406980db058e)) (q (w 0x872224c6ad09ce 0x7bc152836f05de 0xb1c0e48013047e 0x7419c8c2883df) (w 0x1dec3bc899101d2 0x15ec0f78781010a 0x13c5858a8f0ad6 0x2bcc2248aa10bfa))) (q (q (w 0x1ab427384fd01a6 0x8fe2bd82f283df 0x1dcc00e80e91741 0x156411f87810ef6) (w 0x2a845858a8f1842 0x4740f785f50bee 0x30457980bd058e 0x1ab427384fd01a6)) (q (w 0x8fe074899083df 0x1e043bd8779003a 0x7245eb42ef8ad6 0x177c58585fd05de) (w 0x30ac5508b031842 0x7bc22584f5058e 0x47427386ad017a 0x15ec593801285df))))) (q (q (q (q (w 0x73c1c682fc85e7 0xb1c17785f705e6 0x1b45508a8f0d5a 0x13d4585841b092a) (w 0x139c0f7844b017a 0xbbe36587be83df 0xbce163838d17bd 0x2dbc56989af06c1)) (q (w 0x1ab40f7849b09ee 0x7be05e811d058e 0x2de21b0c24506ed 0x27cc41d4449871e) (w 0x1dcc5e887a889eb 0x7f400945598efa 0x17ca0fec5b917ea 0x15622efc4c3098e))) (q (q (w 0x24f45fb45598816 0x215c0e085668ef7 0x1dec4d7c8491072 0x177c49d89b306f2) (w 0x197426185b90816 0x1b40ea82d303fa 0x2c0c08e85590836 0x2a8454781ef0bee)) (q (w 0x139c05e85f51616 0x156416985b906d2 0x17d42fb8aa11606 0x75627380bd03de) (w 0x25620fec89b0f7d 0x7560ea85f50bee 0x14f4247813100dd 0xe4c36143698a76)))) (q (q (q (w 0x21420584450837 0x139c6068a4f1606 0x25d43df4445817a 0x2c0c3bc87a9088a) (w 0x2f4606856b149e 0x1b7a222c1d509ce 0x4a2acc4e7023a 0x4742ac85851776)) (q (w 0x139c4be8137088a 0x11241b44559817a 0x112620c806e86d3 0xda211cc36f0472) (w 0x111416984e7023a 0xe3c2244369817a 0x8e452785410262 0x1114169811d0bfa))) (q (q (w 0x293c2a0813103aa 0x8e605e84e706d2 0x111644189fd1109 0x1114224c89b0d19) (w 0x15ac0ea840b055e 0x2fbc24a855906d2 0x106c05e42398472 0x19ec13742398472)) (q (w 0xe3c1b7891517d6 0x139c5c4823d023a 0x123c5f78239017a 0xd821b4c4e70a76) (w 0xd9c30d436185a6 0x226c30b441b8a82 0xd8e16a83630f7e 0x7f658181fd0c29))))))) (q (q (q (q (q (q (w 0x8f403781991485 0x7f4247853906e6 0x2f408e824f0ad6 0x17f422583690472) (w 0x2f543be41d583aa 0x2764309813902be 0x168c351836f06e2 0x7bc08e840b03aa)) (q (w 0x57e1b48239017a 0x2eca0eac2d31351 0x7f661a8bc91136 0xdbc30882af0d19) (w 0x21404381fd0d46 0x123c24a8b03151e 0x57c5f7806b00da 0x139c05e811d03aa))) (q (q (w 0x57e1b4856b0472 0x7f611e839100dd 0x14e42b5836306ee 0x7f430b424f8836) (w 0x106c247824f0caa 0x1a8c29c88ba83fb 0x7042b3801c849f 0xfc01e8773063e)) (q (w 0x1a8c1278b030efa 0xd820fec37903fa 0x7f2127c8010a72 0xda412784e703de) (w 0x57c08e80bd0472 0x18f432a82ee83df 0x2c0c2a083670c32 0x57c0f78bef091e)))) (q (q (q (w 0xda4127856b09ce 0x2f608e80bd0472 0x2a3c0b48bbf0029 0x86c1f2415f89da) (w 0x7f624a844883df 0x2f6c0f7826f00de 0xa94205836506da 0x166403741ef8bfa)) (q (w 0x2df211cc2350522 0xdbc2228449092a 0x17f415281ef0472 0x1504098811d0816) (w 0x1004201815f09da 0x2df413741ef817a 0x74411a82a1049f 0x7bc20985fb00de))) (q (q (w 0x15ac00d857b002a 0x13b42a08a8f0262 0x1a320f7c0bd0802 0x1ba177c4b9098e) (w 0xbbc20b83618556 0x2b4c0fe844486c7 0x54152823906de 0x47420585fd06c6)) (q (w 0x520fec2c70ad6 0xdbc11a825b05de 0x7f4209806f15a6 0x4c408e81ef058e) (w 0x1504547840302be 0x7be05e840109da 0xdbc16681b10bbd 0x6c600a82ef04b6))))) (q (q (q (q (w 0x6c4150823904dd 0x6c0e88c070806 0xbbc1328c0683a3 0x4745be81d083fb) (w 0x2a3c2a081310bee 0x7bc05e84ed0802 0x8d424a8586846b 0x7440fe80150cbe)) (q (w 0x15045478131023a 0x17dc05e840109da 0x6c412441d183de 0xa1411c41b18036) (w 0xe34201836f0362 0x7bc2fb81d1058e 0x15040988a8f023a 0x1004201815f09da))) (q (q (w 0x1b0c0d8c57d017a 0x520d8c1b10726 0x1e2c2bd83e9054e 0x645008153151e) (w 0x6c420084ed0a82 0x218a08ec11d017a 0x169c44041b18c42 0x13b408e853a83a3)) (q (w 0x29b205ec0bd0802 0xab4177411d901e 0x7f615383e883df 0x8d64fb89931071) (w 0x8d611a89f71091 0x8e62bd857f0029 0xdca05ec54f0179 0x24ac424425b96fa)))) (q (q (q (w 0x93e156824e850b 0x150a150c59307d1 0xd8e2768015026e 0xa7a1b2c46d0029) (w 0x13e21b3c7010e6e 0xee40fe43698a9e 0xc4632c831086db 0x1ba201c2cd157d)) (q (w 0x14f429d813108ce 0x105e5b785008827 0x1a3220dc2d5160d 0x109c43744458cc2) (w 0x112e5b789228893 0x2df4236c2cd176d 0x139c2a78c2a892b 0x110424084cc8973))) (q (q (w 0x77c5374559887e 0xcc419a881c8b0b 0xdfc15a83588b0f 0x1bbc3af855886b3) (w 0x139c06d84168ab3 0x21419b8c28882f 0xc9c42845998106 0x1b844d146119086)) (q (w 0x16bc2ea4655884e 0x35606a82f48cf7 0x285a36fc0f30079 0x2bda06ac32101aa) (w 0x2ebc18c46e181a6 0x2e345d783e48e6f 0xcdc26b868509a6 0x151459c853a8ee7)))))) (q (q (q (q (q (w 0x704582477b9256 0x20dc5ee88468efb 0x5cc1bd87448f17 0x2bd245dcaf1095e) (w 0x1d3c492805d00ea 0x9540a883f30e92 0x24ac49e8607090e 0x18fc5f38b051216)) (q (w 0x1e2c4bf843b0a3e 0x1d2c02443f392fe 0x17543668a4507e2 0x303c06e47498d96) (w 0x13ec0cc819b054e 0xff4521868d1576 0x139c26c85170a9e 0x9cc43187490c7a))) (q (q (w 0x189c05e8be70f9a 0x2ba40e083310c3e 0x203c43d88491072 0x25fc2fe843b07e6) (w 0x78445d87f487e7 0x212c365899d03be 0x21f4440883b1806 0x1ee41f987e71026)) (q (w 0x1d260cd88e887e7 0x1d2e1628337062d 0x95424381511529 0x24f43fa80a115e2) (w 0x1d3e58289fd1256 0xe223c5c4ab15e9 0x1b2c36786451452 0x206239fc6ed0e7e)))) (q (q (q (w 0x257405e481984ba 0x145c1b448bb8816 0x1ab445d836989ce 0xfce2fe897f07e6) (w 0x23a601c80370bb5 0xbe313802f1649 0x11ac492c5510941 0x8f403749598c5e)) (q (w 0x25f624585c692bb 0x26a631780bd12b1 0x83a092c1250b39 0x2964366827504fe) (w 0xdbc098895c84eb 0x2cec1f4495d86e2 0x26ce32c82a70772 0x29aa4ecc89f16a9))) (q (q (w 0x295c5f849f38022 0x248c1aa86e115ee 0x44458949fd8d5a 0x113c2398539009a) (w 0x139c56c8c150c2a 0x44431e8c1a8223 0x13ec2bf869b0d3e 0x153c5e6836917f2)) (q (w 0x139c2fe84d90a2e 0x53c1744111817a 0x44608883f28a73 0x2dbc28b81990b41) (w 0x444318867f113e 0x2e2a088c5fd07e6 0x10ac2ea43f396de 0xb4c4cd442b8c92))))) (q (q (q (q (w 0x734137499b8b7a 0xe561ca82ab047a 0x4a4acc4d712b1 0xd8a500c5bd0622) (w 0x16ec23987a50622 0x2d7c34d8bb0949f 0xf940cd83a501ba 0xe3c127821b07da)) (q (w 0xaac11e80bd12b2 0x2fe45008085072a 0x4c409b854f09ce 0x153c46b86c11712) (w 0x444273856b149e 0x86e235880081bb 0x15ac06e863107e5 0x20060ca870a81bb))) (q (q (w 0xd244acc19b07d9 0x2d7c34d86169403 0x2ddc1ee80b7046e 0x235c1aa81750276) (w 0x139c034806d0a9e 0x10244a088f882eb 0x5d21eec5bb08e6 0x30520bac0dd0ad6)) (q (w 0x16ec5d349418cb2 0x25040094a598036 0x18d23d2c5bd0f4a 0x169430b89418c7a) (w 0x1a6c3bc8781032e 0x4ac0978af70f4a 0x14ec235806f15aa 0x29642738b6f0896)))) (q (q (q (w 0x3742b581110bf6 0x112a06ec175017a 0x15ac097cb6f166e 0x37444f86310cfe) (w 0x7341638c2481bb 0x16440f4417580da 0x1cac498809d070e 0x12a438086c91206)) (q (w 0x15dc2bc86f5084e 0xe3c50088270666 0x203c155824b0412 0x28442487af0fc6) (w 0x65e43d886d005e 0x202c3ef8b4b10d5 0x1dec51f863f0c8a 0x19fe273856b0c42))) (q (w 0x1de633f8175032d 0x4c15289410d19 0x1ea4037848d08c6 0x14ec2098131026e) (w 0x1de45b7844b0d82 0x15ac33f887b10da 0x41389ce 0x0)))))))))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(4,0x332042011004800c004),(5,0x6702b813c097),(6,0xec075839c1760af),(7,0xbe05b82a414c096),(8,0x6702b813c093),(9,0x6702b814609e),(10,0x67030c15c09e),(14,0xc205b0288124036),(15,0xff05b82a414c096),(16,0xc20120030009),(20,30789882634260),(21,0x1fe0c2051024806a033),(22,0x7382ec16e0a9),(23,8389451853),(24,0x610288124007),(29,0x610288124089),(30,0x61028812e092),(31,0x61029c144092),(32,0x638308144092),(35,0x8400a0030009),(36,0x144026012008a042),(38,11275534473),(39,13423018121),(40,13423149193),(44,1677910021),(46,0x33204c0160070020004),(47,0x76837417a0ac),(48,0x3b01c00d403a019),(49,0xd8067026010805201c009004000c004),(50,0xbc05a82c8148094),(51,0x6140fe06f0358078020006),(55,13691617436),(61,0x32a04e0170078020006),(62,69825901322313),(63,94569275646117),(64,0x1e80b805a82c80fa06b),(65,0x61028813e092),(66,0x6102bc144092),(67,0x678308144092),(71,0xee073838816e0a9),(72,1015825),(77,0x3d01780b505602a013a099),(78,34088551882777),(79,11073847394),(80,8523669551),(86,0xff05b82c81520a6),(88,69824491937865),(90,0x61028812e095),(91,0x5d0278136095),(92,0x610288136097),(94,0x7603a41b60c5),(99,0x11400e006002a012),(100,0xbc05b82d41600a0),(106,0x2f016c0b5054029013a039),(110,0x3f81d60e9073036c0fe05f),(120,0x22c05e02300d803c018),(124,86871620378770),(125,0x6f82d8130097),(126,0x5b027812e092),(128,0xef07683781b80a0),(131,10403119255),(136,0xe9073036c15007f),(138,0x1b009d04c8258128088),(142,0x7501a80ba05a02600b0038004),(146,0xde06802f414007d),(151,0xde06d834015809d),(154,0xdb061028813e09b),(172,0x3781b60d206502e813c092),(175,0x3b01d60e206e036c1940c3),(179,8523096095),(180,0x3b01d60e206e036c1a40cf),(181,0x1780b6052027012807e03a0170048020006),(182,0x8d01700b605202500e8038015),(186,0x5d82d415a0a9),(188,0xdf05f02f016009f),(197,0x90008403c01c),(203,0x3a81cc0c805d82d015a0a903f81f40d405f),(207,7248076835),(211,0xde05e02d814809e01a),(216,0xea05d01f40da03a),(217,0x3ac1c40b205682981480a3),(222,0x3b01c00d405a029),(226,0x4900ce03701a00b004e025),(231,94569275629730),(232,0x7e03a80f8063),(233,98967590576290),(234,0xeb05f02f01760a3),(243,0x67027010806e02700f0048020004),(244,0x24c03601700a004e022),(245,0x24c06601700a004e022),(246,0x24c06601b00b804e022),(247,0x76037c19e0ad),(253,0x67030817c0b805b82c813c092),(254,0x5f02f015e0a0),(257,0xb605702a014e0a2),(258,0xe605702a014e0a2),(259,0xe605b02b814e0a2),(262,2859297),(269,0x1d80eb06d83341760a3),(281,0x6f03701b60d205d0278138092),(282,0xea05a02a00d8044),(284,0x6f836c1860ae),(287,0x6702f012406e019),(288,0xeb06702ac14609e),(295,0x1d80cc05d82b41540a4),(301,0xcc05f02ec15409a),(303,0xbe05d82c815a09a),(304,0x3b81d60e206502e81560a7),(313,0xce06201c00bc052024),(314,0x7f01c00bc052024),(316,0x12a01d00b0056027),(317,0x9501a807803b01900b004401a),(322,0xea05a01f40b8034),(334,0x13001880b8058028),(335,0x9800c405c02c),(336,0xdd06882f81780b0),(363,0xeb074039c18c0a6),(375,0x76037c19e0b0),(377,12550840473),(378,0xbc05c02d4148094),(383,0x1dc0eb07382d41660ae),(392,0xec07583881760af),(393,0x3d016e0b5053828c12e094),(394,0x198026012008a042),(402,0x3801b80d404c016),(407,0x920350148080032014),(425,16980541675),(426,0xeb06f03701b60c3),(428,0x7d01f00ec06a02a),(432,0x6602c415209c),(433,0x3781b60ce065030c1760ae),(434,0xdb065830c15c09e),(435,0x13806202e0160078020006),(436,0x7a036c1920c4),(437,0xee075031814c063),(438,0x5e02ec15e0a0),(445,0x7f01f80ec06a029),(450,8389042221),(458,0x1d80eb05d82d415a0a9),(463,16980213949),(487,17114292399),(494,0x75836c1a40c406182700ce062),(505,0xeb06f036c1760ac),(506,0x5b82d414c096),(508,0xd805b8264128088),(510,0x6e036019209f),(513,0x6102ec166036),(520,0xff075839c18c0a6),(521,0x3b01d40e606d83201760a903f81f40c405f),(523,0x1e80db06202d415809d),(525,0xdb05e02ec154093),(527,4899495958),(530,68724644552745),(533,69825901379663),(534,0x75839c1940aa),(539,0x67032018e0c2),(540,0x73033818e0c2),(545,13422329873),(546,0xff076034019e0b0),(548,0xfc06401f00ce047),(549,0x6f036c15809a),(552,0x7f01c00dc06401f),(556,0x6e036019a0a0),(566,0x5e02ec16e09a),(574,0x1dc0e8073831815e0a9),(577,0x1740b40510160070020004),(586,0x6602ec16e09a),(588,0x7703a019a0b0),(594,8523489359),(595,17114685662),(596,0x31804e0170078020006),(601,7449755727),(604,14698324121),(610,0x1d00e707103201840a6),(612,0x1dc0db068033c1940c6),(614,0xa8014409c04c),(632,69826169856038),(633,0x7783a81960c5),(634,0xfc05a02a00f8025),(644,0x5302380e006e026),(650,69824491864095),(657,0x1fc0ba05b01f00f0076032),(664,0xb605a00e4068019),(665,0x31a05b029808800c004),(667,69826169856073),(668,0xba03c01c00d404801d),(684,0x27012408c02e00f0040010006),(691,32989040255012),(692,0x2600b003801800a8048020004),(706,0xce03f01c00bc052008),(707,98966247514153),(709,0xee076037c1b20b0),(712,0x3c01c00d404e023),(716,0x3381840be05b82d4144092),(729,56630352355350),(744,0xeb074039c1c40a6),(748,0xa501b80d606202d013808402a),(751,0xe7071037c19e0a6),(758,0xfd06102d4144092),(769,0x1fc0da06b01f00f0076032),(770,0x5b82bc152096),(771,68726859587658),(774,0x3e01c00dc06a016),(776,0xc805b02d0090039),(793,0x7e83b41d609c),(794,60480052543561),(810,0x6e033812407e037),(821,0xbe05d82d41640aa),(822,17114685615),(828,0xdf06882f81780b0),(829,60480052314179),(831,0x3981b60c803f81f40d605f),(860,0x3801b80d404c019),(863,8523726939),(864,0xde06e036c176093),(866,0x7e83b01b80cc),(872,0x1780b805a82c815a0a9),(873,0xfe06782fc1740b6),(878,17114579119),(879,0xc205b8288132097),(880,0x1e80dc06d831016a093),(881,15905824860),(882,0x312042011004800c004),(883,0x189031804800c004),(884,0x31a042011004800c004),(885,0xf506702fc168034),(886,0x32204c0160070020004),(887,0x33204e0170078020006),(889,3252489),(890,7382818889),(891,0x31204c0160070020004),(892,0x31804c0160070020004),(893,69825901322319),(894,0x32a04c0160070020004),(895,14832083052),(896,0x30a04e0170078020006),(897,0x4e02600b805801e00e004000c004),(898,56631157809225),(899,8523669583),(900,3219755),(901,0x5e02d41520a0),(902,0x16e0b00548298148088),(903,3219787),(904,3252501),(906,3252503),(907,0x4e01b00b803c01800b8048020006),(908,3186971),(909,59928887050277),(915,3252517),(917,3252519),(919,69825095778335),(920,3318091),(923,0x19c0b805b82d4164096),(927,0x1fc0d605e02600f406802c00e004000c004),(930,0x2700fc0740360170078020006),(931,0x610288124005),(932,14899814553),(933,0x5f02dc16a0a6),(934,3252549),(935,0x7301fc0fa06b033817c020004),(936,58829375496247),(937,16040058942),(938,0x610288124011),(939,2072757),(945,0xb805b82c804e017),(948,0xda061028812405a),(949,0xc205d028812403a),(951,3187055),(953,0x74834416e0b5),(957,0x1bc0db06901f40dc06b),(958,68726657818665),(960,0xc80610288124048),(961,0x5d02b81560a5),(962,12080996517),(964,0xce0570278130018),(965,0x29405f02d0130096045),(966,69822948237337),(968,0xda067032c18a0c2),(970,0x7f83b81760b7),(972,0x76838c1900c5),(973,0x7501f40da005),(974,68725584134173),(976,0xdd05f02ec15409d),(978,0xec075836c14609e),(980,0xea061028812406a),(982,0x1dc0eb07102f415409c),(984,17114579103),(986,0xfc061028812407c),(988,253),(990,12818833518),(991,0xfe061028812407e),(992,59380540481577),(994,0x3d01700b505902a0144094),(996,16980484252),(998,0x7d01d80e006a029),(1000,0xce06201c00dc064026),(1002,0x6701c00dc064029),(1004,0x77039c1c40ce063030813c092),(1006,0x7f01c00dc06402f),(1008,0x1b00b805a8280132096),(1010,0x1dc0ec07583881620ad),(1012,0xda05b02600b4017),(1014,0x1e80d205e02e016a0a3),(1016,17114710203),(1018,69826169856070),(1020,0xce05a02b813c034),(1022,17114685627),(1024,0x5e02d415209f),(1026,0xc905a82a4140099),(1028,0xda06702b813c05a),(1030,0x17c0b805b82c81520a3),(1032,0x7f83ac1ce0de),(1034,0x1dc0ec07583881760a3),(1036,11476992165),(1091,2089119),(1092,0x1ce0c906182dc1660a9),(1093,0x1e80bc05b82d4164094),(1094,0x31004e0170078020006),(1095,0x4e02100b804401e009004000c004),(1096,69826370822199),(1097,0x5f02ec16a09a),(1098,0x1e80cc05c02d4164094),(1099,0x4c02100b004401c009004000c004),(1100,0x30a042011004800c004),(1101,16040058974),(1102,12818833499),(1103,15906726044),(1104,0xf4075839c1a40b2),(1105,0xce03e01c00dc064029),(1106,0xfe03b01c00dc064019),(1107,0xe705f02dc1640a9),(1108,0x338138084037013805c020004),(1109,13221249060),(1110,16980336826),(1111,0x77831c17e09e),(1112,0x5b82c813e099),(1113,0xee07583281760a3),(1114,7248601124),(1115,0x7d01d80e006a024),(1116,0xc200a0030009),(1117,0x74836c18a062),(1118,6912958543),(1119,56631426170959),(1120,0x76039c1a00a9),(1121,0xd8054826412c088),(1122,0xff074039c18c0a6),(1123,0xff073832418c0a6),(1124,7181082669),(1125,6912770084),(1126,0x6e033818809e049),(1127,0x1d00b805682a4148088),(1128,0x3b81d00e7071032415c09e),(1129,0x7a83781b609a),(1130,16980353196),(1131,14899962010),(1132,0x5f02d41520a0),(1133,60480321019977),(1134,0xfd05c02dc16a094),(1135,0x5f02dc16a096),(1136,0x7f82ec16a09a),(1137,14966317118),(1138,0x1ea0ee07582f81760af),(1139,17114652862),(1140,6913015815),(1141,0x1e80dc06c034819a0c3),(1142,0x5d82e016e096),(1143,0x5f02e01520a0),(1144,8523497551),(1145,0xee074039c18c0c3),(1146,8523472958),(1147,0x1e80dc06c034819a0c9),(1148,0xee075838819409c),(1149,0x6702fc14e09e),(1150,0xe705b82d4152096),(1151,0xb005001fc0dc03d),(1152,0x1dc0e8073838816e0a9),(1153,6912786470),(1154,6912811046),(1155,7382818886),(1156,0x7f82dc16a096),(1157,843781),(1158,1884165),(1159,69825901346895),(1160,16980345013),(1161,0x3801b80d4048014),(1162,0x3b81d80eb05f02f01760aa),(1163,0x7d01f00ec06a01a),(1164,17114579127),(1165,0x920380148080032014),(1166,0xe807383401600af),(1167,0xff05c02dc1640a6),(1168,0x1d00e705b82c0152088),(1169,0x6f03701b609a),(1170,0x1d80db06803341940c4),(1171,0xe8073831816e0a3),(1172,0x3781a80cc04e0170078020006),(1173,8389484636),(1174,56631157735497),(1175,0x17c0a004901c0080032008),(1176,0x30804c0160070020004),(1177,17114316911),(1178,17114710199),(1179,45084674809881),(1180,0x1fc0e606401f80c4026),(1181,0x1dc0e7071031816e0a3),(1182,8389484604),(1183,69824491544601),(1184,0x77819c0c4049),(1185,0x67031011806e029),(1186,0x1fa0f405a82c8148094),(1187,0x6f034014005d),(1188,0x30a053011004800c004),(1189,69826370789423),(1190,68726054035529),(1191,51682549882905),(1192,0x3801a80c8052014),(1193,0x3c01c00d4052014),(1194,12684599388),(1195,60480052191267),(1196,0x5e02e0160099),(1197,0x6e033818806e029),(1198,0x3ac1b60cc05f02f01760b2),(1199,59380540547113),(1200,17114710079),(1201,0xbe05e02ec16e0aa),(1202,0x76819c06a029),(1203,0x1b00b805a8280132088),(1204,0x1fe0bb05b82c814c096),(1205,68725651234869),(1206,0x3c01d80e006a024),(1207,51683153862681),(1208,10134208582),(1209,14832083004),(1210,69826169856094),(1211,0x76034016006f),(1212,17114652894),(1213,68726724976693),(1214,53882311516228),(1215,15705358435),(1216,0x7e83d01b80bb),(1217,0x5d02d8168033),(1218,0xa801fc0a204c),(1219,0x7f83ac16e0af),(1220,0xff074034015e0a9),(1221,0x1d80e8064031c1840b0),(1222,0x1b00d00648318186088),(1223,8523276319),(1224,56631157661718),(1225,59378191736873),(1226,0x7f01e00ec06e01a),(1227,0x1ce0be05c02dc1640a9),(1228,0x28806c0260120048004),(1229,0xee07582f81760a3),(1230,7382818854),(1231,0x7703a01920b0),(1232,15973556393),(1233,60480052338710),(1234,12684599404),(1235,0x1700b0054822004e025),(1236,0xeb074836c1a00cd),(1237,0x1bc0dc06c03341920a0),(1238,0x3a817c0bc05d82b815809a),(1239,0x1d40b605a02a00d403c),(1240,0x7502f81780bb05902b81580a2),(1241,0xeb06f82f01760af),(1242,0x1b00d0066832418c088),(1243,0x7a03701a40c401e00e006a032),(1244,0x7703b01d00cf),(1245,0x5f02f016009d),(1246,8523571270),(1247,0xbc03801b8098032016),(1248,0xba03c01c00d406401d),(1249,0xfa03801a80c803a019),(1250,0x6f01c00dc06402f),(1251,68725651185693),(1252,8523571222),(1253,0x1dc0ec075838819e0cd),(1254,0x7e83b01780b5),(1255,0x7d01c00d404801d),(1256,0x1d60be05e02ec1640ad),(1257,0x1dc0eb07102ec14609c),(1258,0x77033416006d),(1259,0x6f037019a0a0),(1260,0xee075834019809c),(1261,0x1e80b505902a4148099),(1262,0xec075839c1b60cf),(1263,0x7603a019e0b0),(1264,0x74037c19e0b0),(1265,0x7e83d01d60bc),(1266,0x5e02e016009d),(1267,8523571262),(1268,0x1e80b705a82a0144094),(1269,0x6702b814e09e),(1270,0xfa03801a809003a019),(1271,0x7a03ac1860b2),(1272,0xf4075834816a0a3),(1273,0xce05702a013c028),(1274,69825297080375),(1275,7248633924),(1276,0x1d40c205102480d8044),(1277,0x6f82e8136095),(1278,0x1dc0ec07583781b80db06603101740b5),(1279,0xfe07501f80fa044),(1280,0x5e02c0152099),(1281,0xfe07501f80fa06d),(1282,0x73037c18e0c2),(1283,0xee07383881920c6),(1284,0x3c01c00d4032013),(1285,0x1e80b705a8290132094),(1286,2072811),(1287,0xf406602dc16a0a4),(1288,0x1cc0c805b01780a4036),(1289,0x4901800a4048019),(1290,0xea05b01f40da036),(1291,0x5b02a0130039),(1292,51681744576537),(1293,0x5c02d416409d),(1294,0x7a03681780b5059029013c09b),(1295,0xba04c00e806e017),(1296,0x3e01d80e006e026),(1297,0x5b02d0150039),(1298,6912884786),(1299,53881573171253),(1300,0xfe04e02600fc07602c00e004000c004),(1301,0x3801b80c805e016),(1302,0x7f01d80e006e016),(1303,0x6d03180f0070035),(1304,0x7f035819c06e029),(1305,0x93019807003601800b8052008),(1306,0x67027010805202700f0048020004),(1307,53882177216562),(1308,0x7703b01a00ad),(1309,0x73019809c04c01700b003c01c),(1310,69825297080351),(1311,884741),(1312,0x3e01b40d404c0160070020004),(1313,0x6e03601920a0),(1314,0x31005f02380fc05c010),(1315,0x7f033817808c02900c804000c004),(1316,32439150157865),(1317,0x7583a01ce0c6),(1318,0x3c01d80e006a029),(1319,0x1d80eb06f036c1860bb),(1320,0x73838c12406a),(1321,0x500248110052019),(1322,0xbc05c02d4164099),(1323,0x7703b01d60db066030813e09b),(1325,30789077336081),(1326,0x5d02b01560a7),(1327,16040583295),(1328,0x29604e0170078020006),(1329,0x7502d00c6034),(1330,32989308690473),(1331,6308405267),(1332,0x7803b019009c04601a),(1334,0x1740b404c0160070020004),(1336,0x920380148080032016),(1337,0xd404e026012c08402c0110070024004),(1338,0x6c01e00e006a024),(1339,8389091373),(1340,68726389317673),(1341,0xfe06f0278124052019),(1342,0x6200fe04e01f80ec020006),(1343,0x2100500248118050018),(1344,0xce04e02100dc04e01900b8048020004),(1345,0xc80638140022008),(1346,0x312052019004800c004),(1347,0x5d01d80e006a01d),(1348,0x7a03781b80db0690310168098),(1349,30789882683399),(1350,0x1dc0e7071031816e0af),(1351,0xdc06d834819409f),(1352,0xce05b02b813c036),(1353,6912958514),(1355,6577414194),(1356,6308831299),(1357,0x1dc0e8073838815e0a9),(1358,68723436593193),(1359,0x7703b01d00a9),(1360,13624737989),(1361,60480052076579),(1362,0x6f01c00bc052008),(1363,0x73838815e0a9),(1364,68725651234845),(1365,60480052510790),(1366,0xda0500268124052019),(1367,0x7f02f813c092008),(1368,7181393970),(1369,0x2600f40740340160070020004),(1370,0x26003801600a4048008),(1371,5503361059),(1372,671751),(1373,14899970249),(1374,2072764),(1376,30789882683409),(1377,13624737991),(1378,0x1ba0bc05d82c815409d),(1379,0x6f03701b0099),(1380,0xe806c032418c088),(1381,0x1b80db069032817609d),(1382,0x33811c05c02200f0048020004),(1383,0x7e03b41d409d),(1384,0x31a06703180e006e032014808800c004),(1385,0x6602f41760b5),(1386,0x6602b0136095),(1387,17114579131),(1389,0x185031804800c004),(1390,0x3a01ce0e206302d81500a2),(1391,0x3e013007a03a0160070020004),(1392,0x3801b8080032014),(1393,0x614084035019804800c004),(1394,0x4401c00d4048014),(1395,4899495972),(1396,59380205002793),(1397,0x5f02e0160099),(1398,17114652855),(1399,0x1b40ba05a0160070020004),(1400,69826169856062),(1401,0xdc06c034816a099),(1403,0xf406e036c188094),(1404,0x3601700b60500278132088),(1405,0x7603a01ce0cf),(1406,0x5f02dc16a017),(1407,0x2f81780bb05b02b81500a7),(1408,0x1f80e606401f00bc052),(1410,8389484580),(1412,0x16a0b00548298148088),(1413,0x1bc0db069032018a0c2),(1414,69825297268767),(1415,0x7f01d80e006e026),(1416,0xff05b82d41640a6),(1418,0x1dc0e7071033815c09e),(1419,0xe606702b813c066),(1420,0x77833814e09e),(1421,0x1920b805802a414c099),(1422,0x74039c1c40bf05c02dc1640a6),(1423,0xfc06702b813c07c),(1424,0x6f03601a0099),(1425,0x17c0b805b82c815e0a9),(1426,7248601156),(1427,0x76039c1a00af),(1428,0x3d41bc0db06502e813c092),(1429,0xba05a02a0074025),(1430,0xea06e83381960c2),(1431,0x1cc0ba05b01fc0cc05e),(1432,0x1d40e605a01fc0de034),(1433,0x618278130097),(1434,0xfe06a03301780b805b0290078020006),(1437,0xee075837c1600a1),(1438,0xf506f82e016e09f),(1439,0x7e83b81d80e8),(1440,0xec06803241600a9),(1441,0x7703b01ce0c9),(1442,14966841471),(1443,14765596767),(1444,0xc205d82d0166034),(1446,0x1d60db069032c15809f),(1447,0x19e0cb06182b81580ab),(1448,0x6d03301960c7),(1449,0xbf05d02b01560a2),(1450,0xee076034019809c),(1451,0xce05d02b813c03a),(1452,0x3b01d60e206502e81580a2),(1453,0x5b0260072035),(1454,1810604),(1455,0x1e80dc0690330184094),(1456,0x1bc0dc06d834819a0c3),(1457,0x1fa0ee075838815409c),(1458,0x19c08c03801b80a404c016),(1459,0xf4076834819a094),(1460,0x3fc19c0be05b82c813c096),(1461,0x5e82d014a0a2),(1462,0x1a60b805a82a412e094),(1463,14832853164),(1464,0x73833c1920a6),(1465,0x6701c00d406402d),(1466,0x3d41d60db06602f81780bb),(1469,0x3f81a80cc03e0170078020006),(1470,13691756731),(1471,2089123),(1472,0x1f40ba05b027013005c02c00f004000c004),(1473,0xfe07d02d80f8076035),(1474,0x3d01780b805a82c81520a3),(1475,15906726109),(1478,13691756725),(1479,0x1ce0b805b82c8152096),(1480,0xff05f02ec13c097),(1481,17114710175),(1482,0x5d82dc132096),(1483,0xd8054826412c094),(1484,0x3601900b80540280132096),(1485,0xf406902b0132094),(1486,0x68832018e0c2),(1487,0x490148098048019),(1488,0x49014806402c014),(1489,0x73838c12e092),(1490,0xe705f02dc16a0a9),(1492,0x7f839c1bc0be),(1493,0x77839c13c097),(1494,0xef075839c13c097),(1495,0x6702fc16e0b5),(1497,0xfe06702b813c07e),(1498,0x17c0b805b829813e099),(1500,0xe705b82c8152096),(1502,0x1780b805a82b4152094),(1503,0xec07583881940af),(1504,0x1e80cc05a82c8148094),(1505,0xe705c02a414c088),(1506,0xb805b82c015e0a0),(1507,0xfc06682f41740b4),(1508,0x1dc0eb071036c15809c),(1509,0x19c09c04201f00e006e03200f0048020004),(1510,14899962057),(1511,0x7f83b01a00af),(1513,0x3f81f80ea05a02a00fc062),(1515,0x1e80b505902a4148094),(1516,0xec075838817e0af),(1519,0x5e02d4164099),(1520,0xee076034017e0b9),(1521,0xbc05c02d41640a4),(1522,12818833502),(1524,0x1e80bc05b82d41640a4),(1525,0x5d82cc1500a5),(1526,60480321019942),(1529,0x1e80cc05b82d4146095),(1532,0xeb06e036c1a40cf),(1533,0xec075832815a0a3),(1534,0x7602f01680b005682a81500a2),(1535,0x3f01d40e605b02a00fe07c),(1536,0x1f80ba05b01fc0f803f),(1537,0x1f80ea07301fc0f806f),(1538,0x1e80b805b82d4148094),(1540,0xfe05b02d00fc039),(1541,0x39817407f03e81ac07c035),(1544,0x7f83ac1bc0be),(1545,0x76034017e0af),(1547,0xdb06602b013e09b),(1548,0xfa03b01a80c805401a),(1549,14966317166),(1550,0x1840be05b82a4144092),(1551,0x16c0b403f8178076034),(1553,0x1e80bc05a82c8148015),(1555,0x1cc0ba05a01f40d8066),(1557,0x6e034816a099),(1558,0x1fc0fc075039819007c),(1559,0xce062027011808402900f0048020004),(1560,0x1ce0be05c02dc1640af),(1561,0xb805a82c807a025),(1564,0xfe067027013005801e00e004000c004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2419832,get4 yy_s2419832 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2419832 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109c48181d71611 0x21b443d84b9009e 0x29660e6867f0ef3 0xd6c41383a515d5) (w 0x2a1c0a283210666 0xbc3d7880f14da 0x21244b582b506fe 0x302a535c87b10c6)) (q (w 0x8a43048b310d92 0x24f40da837904de 0x29645358621160a 0x104c28f824b0556) (w 0x2d843d4426f8bf6 0x15ac2fd87790392 0xabc35686e109ce 0x1ab420b806f0cfe))) (q (q (w 0x29aa20bcb6f0bf6 0x1de64318a77055e 0x2bc430483510ffd 0x28fc49e863f0e9e) (w 0x1de43108c270c42 0x147c209826f082e 0x218a137c8bb0bf6 0x65c209c84906fe)) (q (w 0x187c35a8a590cfe 0x18ec249853a832f 0x1a043598545032e 0x15ac2fd826f0c3e) (w 0x37408884e712fe 0x189412685c8832f 0x68c0f483ab04f2 0x1c24387872b0bb2)))) (q (q (q (w 0x291421081730952 0x1fd4578827f095e 0x22044378c0309e2 0x65c3f3881310fa) (w 0x4442fd82090a3e 0xe5206ec0dd12fe 0x135c4d441978c62 0xd0c5c683e484df)) (q (w 0x1b3c1d28279855e 0x6ec13d427f84de 0x1c240a7814505ce 0x29dc3678a7d1452) (w 0xad41bf802f12d6 0x8740fa89ea872b 0x2764027826909a6 0x6640ca819b00de))) (q (q (w 0x17ec13783eb07ca 0x2dd220bc33d055e 0x108627384f916fa 0xfa42ca819913b1) (w 0xe9421082af16fa 0x108636586cf0c7a 0x2df44ae45958a9e 0x9bc45d85948c77)) (q (w 0x3742fd886b0b4a 0x243c1ca45958222 0x200c3eb87a30bfe 0x9fc421885d10d6) (w 0x4442fd886f0b2a 0x2b2c44f427f81ba 0x11022cac0bd1542 0x18fe04c8093084e))))) (q (q (q (q (w 0x153c2ca826f0841 0x37408885fb09ce 0x4c42ad85408843 0xf76273847307ba) (w 0x1bc4fe82ab0b15 0x13e457b80db113e 0x16562a784e70d5a 0x240a33fcc1f1081)) (q (w 0x213c2138991060e 0x165420b867f072a 0x23a431f890f1176 0x18f42ff85a51216) (w 0x9bc36783a50d96 0xe9420b8b2e84df 0x9bc20b8c00860f 0x18f413f8111060e))) (q (q (w 0x37436783a50d96 0xb3c406426f8842 0x172412a86b484ff 0x25d443643078c52) (w 0xe940078856872b 0x1b3c54c88a903ae 0x242c31f87f51206 0x243c213899101be)) (q (w 0x138434c4395872a 0x6ec16d8899082f 0x2a640a8873f1262 0x2534183892b127a) (w 0x21ac43d86210b92 0xe5440587df0f56 0x3741378c2d12fe 0x3763dc81110bf6)))) (q (q (q (w 0x4461a181cd0439 0x9be5be83b907d1 0x2cea1cac519158d 0x1282210c2a70cb2) (w 0xa3c1b84595817a 0x5e60c281788cff 0x1aca340c2d306e9 0x227c3d247099406)) (q (w 0x7541ba817d0262 0xd543df824505a6 0x2fec3df473f8d82 0xdd429ac5350272) (w 0x220c1ee889f047a 0x156c5b788bb1256 0xf7643f85a50a8a 0x17f41a1809f17c5))) (q (q (w 0x280c5e6887f0b4a 0xb1c1c683dd0e7e 0xdd204fc0dd110a 0x14d43df81c717d6) (w 0x8f4527841b049e 0x155c384838f0c62 0x374442854516de 0x1efc317821a838f)) (q (w 0x1b0439f835516fa 0x2534536892a8437 0x205c28f86b5070e 0x232443f85a50f6e) (w 0x220c5e985fb10e2 0x21340e3821b1406 0x221443f85a5013e 0x4ec46b409f81ba)))))) (q (q (q (q (q (w 0x169445d86e1038f 0x664356854f10fe 0x24e210dc8010e16 0x21fc2d285c9134e) (w 0x6458586e0849f 0x135c2ce8195038e 0x1ab410d8b8d0736 0x71e5e6854f09ce)) (q (w 0x22dc49881bb1291 0x25345b98a0900c2 0x1edc40b83330d32 0xdfc43f85a50fd6) (w 0xe544154061856a 0x21c40e3884d00c2 0x22142a78bcd0bfa 0x27e06e809f10ce))) (q (q (w 0x27a0e3c51b15e5 0x1964346409f8f72 0x86e153861f1406 0x257c1b486ad1099) (w 0x13645d9821b1176 0x21fc2d2857b0afe 0x221404f85fd107a 0xce4127421b81ba)) (q (w 0x162c074861f10b6 0x30ac27c882b009e 0x1904454424f8d5a 0x3c121885b1106) (w 0x18f40eb80df0532 0x2aac49c8a990a26 0x21fc21387b7102e 0x21fc2d283b910e2)))) (q (q (q (w 0x2ecc15285fb0ad6 0x37404f857b0afe 0x14645cb400f8436 0x184171882b0182) (w 0x18144268c0906fe 0x18f434b80df049e 0x2aac45d892d0a26 0x21fc213856b0b4a)) (q (w 0x2ecc15285fb10e2 0x153c273857b0afe 0x221404f800f10ce 0x31a007c0dd0436) (w 0x1ee400740618156 0x27e193860c801f 0x37613482650439 0x86e14681af040d))) (q (q (w 0x93e42083331041 0x9a635489811159 0x57a14cc6970fa9 0x16720afc5bb08e6) (w 0xf4436b43698332 0x1bd43c043d18cc6 0x2c5c0098011002a 0x1a621eec63d0cc6)) (q (w 0x2dba182c5db060a 0x2bdc3e282fb0396 0x18fc401441b8d5a 0xaec3e845359016) (w 0x2bda2abc32b03c2 0x2d5a05bc923016e 0x22522adc7f906fe 0x72417a458b8686))))) (q (q (q (q (w 0x1694423460d8686 0x1b86243897c8d83 0x1ba2384c4c108ed 0x2cc4426473f8b5e) (w 0xb145d781fa8e9f 0xa4e149820683f7 0x125e24f84970d21 0x1c2403584910465)) (q (w 0x1a7400880151652 0x1a3c31886728467 0x1e0c30d44918d22 0x13844a44709977e) (w 0x1e0e4bf86988ef3 0x17a3d1c0a704f5 0x10043c8405f84da 0x1e961638b488f23))) (q (q (w 0x2d3a375c6ad0dd5 0xcdc46e47bf811a 0x1e2e23d878a8fa3 0x24ea3eac5bd13a5) (w 0xad460c47f58b72 0x18e631c8a389003 0x2fca088c2a90221 0x21c2cc480d8d5a)) (q (w 0x35606a8a228b33 0x2d9204dc0690135 0x25c1b3489583c2 0x7ee19b81fa86cf) (w 0x18a454ca3f1331 0x3b45e54063947e 0x2d42456c30b01de 0xa3c30e8bd90926)))) (q (q (q (w 0x61447d85f3162a 0x15f42da85810dae 0x26a332c6650daa 0x16c4568409b8736) (w 0x5400987808737 0x19b45ab47818022 0x227c34648bb90c6 0x242e076832491bb)) (q (w 0x92233dc4290cf5 0x100c4b4425f84be 0x27ac00a800b1522 0xb341e48b22925b) (w 0x150c596853c9273 0x252631088489277 0xc7a33fc67f06e9 0x7d4112495d8d46))) (q (q (w 0x203c3814969854a 0x89a381c7af0fc6 0x9ac0e9497d809e 0x130425e85e89333) (w 0x17bc58c85e8934f 0x13b41b2853a9353 0x17ba1b2c08d0116 0x17aa01fc03f0082)) (q (w 0x274e4d488fb115e 0x276627684ef007d 0x27f611e86310c2d 0xa2e14582870bd5) (w 0xb5412fc25f06ed 0x17c2527c0890106 0x19a430e4a598402 0x269c20289a894d7))))))) (q (q (q (q (q (q (w 0x19a63348a9a934f 0x186455087990c39 0x16dc35347999542 0x25e62be89789353) (w 0x20ea05bc233016d 0x1a2a119c84b15d2 0x29be155822704d6 0xf7254ac0d905e9)) (q (w 0x73411343dd8cc2 0xf7436d42ab8556 0x2da1eec3bd026e 0x1b5433084f30f62) (w 0x235c4bc86dd07ba 0x139c2be854f0a76 0xf7619d8318816f 0x295a279c4e71511))) (q (q (w 0x14f4235812b113e 0x2172095c3550a76 0x241443743558dea 0x15f425380b68f63) (w 0x129e2fc821e816f 0x4ea482c4310811 0x4ee03584670106 0x14c65ad85311039)) (q (w 0x1ae2056c1f50159 0x20a442588590666 0x25e6483887c8d73 0x276a225cc170895) (w 0x2b043f949db8d5a 0x15f45e64a578fee 0x17e423e40b7816e 0x9b40ad83a288fb)))) (q (q (q (w 0xf941f58b7d171a 0x1dc637487708afb 0xf7238bc0350e2d 0x9221eec2c501ea) (w 0x78410a425d84ba 0x6be0d782029513 0x564008813b08ed 0x1ea209dc0111276)) (q (w 0x56600a80110026 0x80e31887e50d11 0x20fa134c55304d1 0x211223bc84f12f6) (w 0x167a3d4c85f12f6 0x172a3f2c4bb098e 0x2a660da87090b46 0x1a6437c853314d9))) (q (q (w 0x24f437082db070e 0x6ec46485a71256 0x30c1724a9b960a 0x3f255fc3330572) (w 0x2ef40374ac78032 0x2dc0074acb971a 0x126c165858a95a3 0x64427f81c701fa)) (q (w 0x201406c86ad16da 0x71a0c8c51d0692 0x2db427f858b0936 0x14741a480d90d5a) (w 0x10be217844e8937 0x6460c882c50935 0x230a24dc11100dd 0x64628e81910096))))) (q (q (q (q (w 0x74a402c3c1115d 0x22be11282230552 0x2472368c6d100dd 0x188443a428b8516) (w 0x280c442491d90ee 0x288450f830e9407 0x285650a885895b3 0x205a579c61f0d69)) (q (w 0x2a0257ac807016e 0x27c18484e509c6 0x26aa271c2b30d32 0xc0c54249ab8aba) (w 0x1364227430381da 0x2a0626a89b4889f 0x1fe208ac0d70229 0xc72542c6990056))) (q (q (w 0x242400e4b038786 0xac41db831e960f 0x2c2651386990ed6 0x3a404e86c91345) (w 0x1fe454887891432 0x8941a1833d0692 0xec4f5800f055e 0x1b1c00a80130022)) (q (w 0x268e3c08b17084e 0x2c5c4d1807d1011 0xc0c54849a38f02 0x5bc1418c1d111a) (w 0x279c36589c9074a 0x1d543a3803111e2 0x137400980150022 0x17dc16b43038ade)))) (q (q (q (w 0x56454d87f885af 0x27ac5e182d70686 0x1d5401d87470062 0x4c00a80110082) (w 0xc0c3b48269163e 0x4c00a80111346 0x12441a181d285af 0x13642fd82250442)) (q (w 0x2f32248c03b055e 0x1da431e86cb0ad6 0x124418185f90be2 0x54008804113d6) (w 0xb5e16b86c70026 0x1a42181c5f70bdd 0x2c5a248c4d91332 0x12443c085b3118a))) (q (q (w 0xd0c1a4878901d2 0x10401d82250442 0x2a4400980150022 0x137400589eb003e) (w 0xb5c5d980b71012 0xac34c4491855e 0x2ecc05b880909ba 0x4c00885a505ae)) (q (w 0x12442fb8b17002a 0x280417881128b67 0x1e22178c3430336 0xd0c10e82f1126e) (w 0x2c5c21385b30ff2 0x12442fd85f70f02 0x4c008803b055e 0x27ac00f8a91002a)))))) (q (q (q (q (q (w 0x2dc40484dd0016 0x1daa00fc2d71766 0xac15d87f911c2 0xb5e00a80130022) (w 0x4402085b50fb1 0xc7a178c0150026 0xe5c4d844038806 0x1e9412f813d00d2)) (q (w 0x5400980110ff2 0xcac581801c80d3 0x842c2425f8642 0x3a40768acd1132) (w 0x16bc2ee8aa30caa 0x1a54186830902de 0x860f0832b0bae 0x22f42ab839b0951))) (q (q (w 0x28841d383a90576 0x1d1c018832b03c2 0x202400f89f30eaa 0x44009876b016e) (w 0x24243fc4397802a 0x4c3b5800b12d6 0x1cfa1d3c0150022 0x1a6437c81b70186)) (q (w 0x6f445b82e30f12 0x1fe42ad833f0056 0x27ac12f89091606 0x1d543a380310016) (w 0x4c3b5801f13e6 0x15242a380150022 0x137405b8809074e 0x4c0088397003a)))) (q (q (q (w 0x30e05b8809002a 0x442d287571509 0x1fe20dbc0150026 0x169434c802b0d5a) (w 0xe5e00a80130022 0x2872061c92d0185 0xac405b82d7071a 0xaec3b5802b0ff2)) (q (w 0x30c00a80110026 0x6dc58f8699036a 0x193a061c3970b4a 0x240c25883f10ee2) (w 0x256c15f82bd04e6 0x2c1c2d2832b03c2 0x2c0618b051196 0x7c4f987470062))) (q (q (w 0x1a6401587f90d8e 0x442d281b7163e 0x97a061c0150026 0x5400989eb0022) (w 0x6de00f89f30016 0x2dc40484dd0185 0x176c0b78a348187 0x2b2212fc4271322)) (q (w 0x97c3c082b18a2e 0x1d5401d87470d9e 0x27cc38386930082 0x137c2708bb3003e) (w 0x5426e8769001e 0x173c06180110026 0x15e42828c2e801f 0x1c1c27084df001e))))) (q (q (q (q (w 0x4c00887550e8e 0x27cc0618bb3002a 0x100a007c693003e 0x504577403b876e) (w 0x6f44b5897b05c6 0x156c1bd8b83122e 0x2c2434a803b0ed6 0x27ac0fd87f90662)) (q (w 0x2ecc3aa87470016 0x3c00f89f30186 0x540088013003a 0x12a432585d68283) (w 0xadc15c86e9146a 0x12bc2ee41bd8d2a 0x28920fdc90f0c92 0x10a42ed400f801e))) (q (q (w 0x7c4f981e10d2a 0xc3a12fc141001e 0x1ba425483b301ca 0x192c179878904be) (w 0xaf44ad87f90ed6 0x1a5415982bb057e 0xcac0f081fb001e 0x1d543a380310282)) (q (w 0x2ecc00a80130022 0x3e00f89f30186 0x2c4f5803b0039 0x2e00a80130022) (w 0xee19581e1161d 0xdec0618af11765 0x30c5d98a0d02b2 0x3c3da87570ff2)))) (q (q (q (w 0x27cc00880150026 0x28c400540e5803e 0x27cc0618bb302b2 0x4c072876b003e) (w 0x1ed2005c0150022 0x54009800f141a 0x1562005c00b0022 0xbc458b400f808a)) (q (w 0x2b7a061c63d0016 0xb94170814d04b2 0x1a842da813a81cb 0x2c58b80150026) (w 0x15ac2b787690fb2 0x10436686cf0c7a 0x44009800b162e 0x166400e413b802a))) (q (q (w 0xe941bd83ab0ff2 0x4c008876b0276 0x7600f89f3002a 0x92c0a886e11565) (w 0xdbc124893d1256 0x2c542d18a510b6a 0x2c58b87550e8e 0x1e941a687b9163e)) (q (w 0x541d2801d071a 0x4ee00887f90026 0x564350877b00d1 0x5440df8ab280d3) (w 0x24ac58285a7129a 0x2b742fa8781127a 0x1d543a3815900d2 0x2c5c00f89f30082)))))))) (q (q (q (q (q (q (q (w 0x542cc834d0016 0x18f400887f90026 0xe94365856b0ca6 0x18f40058b17003a) (w 0x1a63dc8b1f0276 0x2c140a881bf0711 0x19c39e893d1256 0x7c4f987550062)) (q (w 0x54008801d069a 0x1b3c36685790026 0x4ee3dc8b1f00d2 0x18f409d8a511629) (w 0x2c5c00880690d9a 0x1b41f940698016 0x13cc28c84f88277 0x153c29d860f017a))) (q (q (w 0x2df431d8b750d4a 0xb6435f87690276 0x74365856b074a 0x1042f780c30d9a) (w 0x2c5c2da8b1513d6 0x4c00880150016 0x1df40ac401d80d2 0x7c4f98069003a)) (q (w 0x2e8200ec7b9163e 0x30434c8789015e 0xbf444c85331856 0xde449886f9081a) (w 0x6d40df81b913f2 0x24f43fc854502a2 0x24ac5828621129a 0x1d543a380310efa)))) (q (q (q (w 0xdac05b880902b2 0x1a8c350869b0822 0x231c3c0865b162a 0x44020800b162e) (w 0x745d98013002a 0xc600f89f313d6 0x70417083791579 0x17b43fc402b8056)) (q (w 0x27cc01887b50056 0x5400881b7003e 0x4600e8bb30026 0x13e2009c4dd0a59) (w 0x15bc2864015893a 0xae1a488ee803f 0xc636582830d9d 0xd401b83250f9d))) (q (q (w 0xb840a685688083 0x1a60dd80050052 0x2be4fa85071459 0x281a061c5b50ba1) (w 0x984216413b8866 0x20443fe84bf0bbe 0x140a0a0c5b50cba 0xf9a0acc4fb0d3a)) (q (w 0x78448141fb873e 0x42124c83f105a 0x30a12fc65f0cba 0xb5e0fc82618bee) (w 0xfa2178cb4d16a1 0xbc21b5cb7d0776 0xbc62da8b5113b2 0xe5e044836b048d))))) (q (q (q (q (w 0xe5a1d3c5b5154d 0x16d42f5818f03e6 0xe9c00886310932 0x1a3c2698689113e) (w 0x292a0c7c5f70ca6 0x194c2da861d05e2 0x63c13081f30c62 0x1a3c26983a70022)) (q (w 0x17dc32986890932 0x18bc26b8686831f 0x63e157818e84c3 0x18bc345848d0c29) (w 0xbfa178c6530b6a 0xfa1cbc58b0ca6 0x13ac2748bd70392 0xe5a1d3c6ad0d4a))) (q (q (w 0x17dc1d3866916ce 0x88a1cbc5b50d5a 0x102448285e7009e 0x19a4352849305fe) (w 0x13c46742ff8b6a 0xe9e24e841500de 0x10c4482860f0bd1 0x1bc1548227009e)) (q (w 0xd0c01f83a705fe 0x36c06c80d30b6a 0xe5c17682c90d4a 0xfb40bb857c85ff) (w 0x21c0428010872f 0x24141cb89a6810b 0x1bc06c82ab009e 0x1a941a18b8d1596)))) (q (q (q (w 0xb2c16486a3007e 0x17dc17f82af159e 0xbb44be40878f72 0x127c482850101b2) (w 0xd0c15780870926 0x1a8c01f86a50d5a 0x21e2fb82cb0592 0x2b2c06c82ed074d)) (q (w 0x1ee4043849d159e 0xb2c2fb803f05fe 0xfe1a186a30592 0xd0c50d8b8d0da1) (w 0xaae38f818a810f 0xfc35684e91351 0x20e041808485ff 0x2ebc5d2408585fe))) (q (q (w 0x34c275850085ff 0xabc10f43978d5a 0x7cc0e483a78bee 0x127c1cb8343010a) (w 0xfe01f8087093a 0x21627784ed0105 0xe5e415832d10b5 0x421d4c18115f1)) (q (w 0x2d4c14783f38776 0x100e1dd836e851f 0x73a204c18315f1 0x158427e426b84d6) (w 0x1132208c6ad01b6 0x2a214c431082a 0x28da005c3c7078a 0x914340442d8b5e)))))) (q (q (q (q (q (w 0x2843148b80889b 0x123601786b50d6e 0x402248c1850021 0xb1c1ba410180be) (w 0x195c32c80108927 0x6c2dc84c4893b 0xd061a08bb4895f 0x129c22389990d15)) (q (w 0x2dc400882a512d2 0xa960fc85f70be2 0x13c53781d30445 0x17c407982a5173a) (w 0x2c745d58ba30b72 0x17dc4cb8b8f0302 0xb5404140f383f2 0x16042c1801083a7))) (q (q (w 0x34606880828447 0xa9616482cb0105 0x1b0a08fc11f06b5 0x6942ed42c9873a) (w 0xb22165c5b10d32 0x26c15687c911aa 0x1aac1ce870b07da 0x246216ac19b068a)) (q (w 0xa9c5e244a78446 0x167459e86bc898b 0x7ec2b184d70c6e 0x1682276c19b0782) (w 0x44277c4d30a32 0x13b60cd84c509da 0x2e62277c19b09dd 0xe8a279c19b1486)))) (q (q (q (w 0x144089815d172a 0xfac13284f30a3a 0x441e080f507ce 0x66c26284ed09de) (w 0x134c177859e8227 0xfac02f83c10022 0x14645ae82ad07da 0x206c0cd84c50226)) (q (w 0x20b41908a230666 0x99631088388227 0xfaa276c09b0f91 0x129a277c2a7078a) (w 0x15d43c544f387a2 0x8bc39a873100f6 0xa1c344422f8956 0x3dc01e4295852a))) (q (q (w 0x3de1e383e8807b 0x214a05fc0bf0105 0x60c5c844ab89ba 0x140e582888289f7) (w 0x1a62282c4af115d 0x37c4e445078566 0x156e06c8a0a8a1b 0xe6c25989c50951)) (q (w 0x250c07786930d2a 0x3be1958021112a 0xa1e18b8287094d 0x11320e9c2d303a5) (w 0x129a0a9c15b02a6 0x2e84437415b930e 0x21ba169c8291076 0x3f21cdc83b173e))))) (q (q (q (q (w 0x5c07c40fd802e 0x5e00b813c81f3 0x20a00cc0190279 0x2ec04140a38146) (w 0x4f616880828177 0x20a168c4eb0105 0x33404141398272 0x33e0678082819b)) (q (w 0x20a065c0cb0105 0x4b404141338266 0x20e0698082825b 0xb42069c2cf0279) (w 0x2224069413d89d2 0x13a60998a4e85a3 0x138a275c2bb1149 0x6542ce44e3864e))) (q (q (w 0x16dc2dc80b48ac3 0x160635488648ad3 0x1b541e9866116ad 0x213c1e882230db2) (w 0x16160178c3887a3 0xfaa2ccc6ab06a5 0x20a2d7c19b067e 0x60407c45b193e2)) (q (w 0xa2c12f88d08b67 0x167a145c69b09b2 0x2d741fe45d18ad6 0x218c14586530406) (w 0x1e7c3ff87d31536 0x219435688410d36 0x20c2145c5170d52 0x13644d0868712ca)))) (q (q (q (w 0x17ae0cd802a8bd3 0x129a2f6c6ad1081 0x141c1e840ad815a 0x21842d286ad1082) (w 0x2dc42f84dd0516 0x1b2c0ca85d08a0f 0x17a4431863d093a 0x1e7c3ff87d31536)) (q (w 0x218428384d910ce 0x17b42c085170516 0x83c25883668517 0x2dcc4ce890304e6) (w 0x8243e98b2b0b4a 0x228c0f0832502de 0xcc442782d91306 0x185422b816a8963))) (q (q (w 0x279c34c863d0572 0x1a6c26e86bf0ade 0x1ffc3e9877d10c6 0xf4443386fb04e6) (w 0x2b4442f84b10602 0x2cac4af861f0b9e 0xcc42d282d90412 0x20c2258c5810516)) (q (w 0x17b414584b10bf6 0x12c42fa88608963 0x14640ac428b8516 0x2afc06088210963) (w 0x1a5456d840b05ca 0x1e7c3e98ae91326 0xb840548ae28a0f 0x2b9c28386b105d2))))))) (q (q (q (q (q (q (w 0x1e7c3e988311656 0x1ab442086a910ca 0x2a62a2828b10ba 0x1ac40528adb0b91) (w 0x2b6a052c56705ca 0x6ec299869901da 0x260c0eb830d014a 0x17dc16b80c3109e)) (q (w 0x24c437c87d30152 0x151c3568841070a 0x1aa443285490f3e 0xb5c42740a58ffe) (w 0x29419883271062 0x1ffc3e98a9b10c6 0x219435688410f3e 0xefc5ab40a58d52))) (q (q (w 0x20c442789971162 0xc84198824f064e 0x2d5a076c8410d3e 0x14e2283c3bf0782) (w 0x2a42128931070e 0x1e7c3ff88311656 0x21943568841070a 0x141c45340a98d52)) (q (w 0x29b424385cc8a0f 0x14e62b381510d62 0x6ca2c0c69b154d 0x11cc491813503e6) (w 0x2d5c547857f0896 0x2a434d84790b02 0x151434e8bf901da 0x27020d9c6ad0d3e)))) (q (q (q (w 0x6d40d98a6d070e 0x141c42789830a72 0xe1434f80ed0152 0x1f4c54d886317f2) (w 0x1ab442087ff0f3e 0x217c34e86a910ca 0x10f2052c545014a 0x17cc34c841d0b7e)) (q (w 0x83c06381d70156 0x20c45958a1305ca 0x1a6c329828b10ba 0x1be4388892b10c6) (w 0x129437e873b053e 0x24c43e987dd0e02 0x1acc31386b7070e 0x1ffc1c2879f014a))) (q (q (w 0x2104159832708a2 0x2a635488650d5a 0x2562076c5f7153d 0x2e7c1568821067e) (w 0x17ca0d9c1d714ba 0x2a442781b31586 0x185407688311656 0xde443186530c2e)) (q (w 0x1acc35b892b0c3e 0x1ab4145885d0d36 0x2a605286a910ca 0x2e4c43181411175) (w 0x2a4433865b1256 0x2963548865014a 0x2104054c2b3152d 0x29443085a50d5a))))) (q (q (q (q (w 0x3b61e880b710be 0x5061c389c10d6d 0x23320d9c2b3064e 0xacc22843d18c92) (w 0xabc386444b864e 0x3fc509804f1062 0x217416f80ab018e 0xa40e081e885bf)) (q (w 0x1e1430b402985ca 0x16440cf861f05be 0x103402286e9053a 0x2ac063843d0882) (w 0x1c44050869b0052 0x1bf439d86f90e56 0xbc02e875f130a 0x2a6c4318163093a))) (q (q (w 0xf442c2844b109e 0x1f4c3ff879f070a 0x240c0eb86ad1082 0x219c34c828b10ba) (w 0x1694354886501da 0x29fa014c0a510c2 0x1be437983310666 0xbc02e875f130a)) (q (w 0x21841c2828b10ba 0x21943ff879f014a 0x1ab442080ed10ce 0x1034465405d8d52) (w 0xae40f486e90382 0x240c02e8029056e 0xbc37c872b0142 0x16941e885850896)))) (q (q (q (w 0x21841c2828b10ba 0x1f4c3ff879f014a 0x2104076886710ca 0x218421386a90d5a) (w 0xa6145885d014a 0x8dc5ab857f0255 0xd5431e86171792 0x15142a4885f02d2)) (q (w 0x4fc1c3889f0d6e 0x218454d88630052 0x1ab44328841014a 0x1e7c3ff87d30d52) (w 0xa6145869d0d36 0x123202ec1670315 0x2f3c11140a58df6 0x3b60ca80f68157))) (q (q (w 0x6605c817b0031 0x6600c817b002d 0x1a1a07bc65b0fe1 0x1b6a095c5f509a2) (w 0xab403741678446 0x2e341f383e50332 0x5ee310882682d3 0x8de41d83351051)) (q (w 0x8dc0bd833504c9 0x7c48f8884846f 0x102c20d891d09ba 0x6d41cc807f1196) (w 0x1ab42ad8a5501b2 0x8dc43782c5084e 0xbd200fc87d0642 0xf5c52a428b80fe)))))) (q (q (q (q (q (w 0x2ebc269868d053b 0xb14458825f0642 0x1ab406c87c485bf 0x187c16f831703fe) (w 0x8dc190801f058a 0x13bc2c78bce803f 0xbd658c8b1f0db6 0xbd41e8c6610dad)) (q (w 0x187c1e188b1062e 0xbd61908237058a 0x187c09584f110f9 0x131c3a4441b9102) (w 0x75c14e83168a0f 0x187c283868d0836 0x13445018321058a 0x7e00f82f5046e))) (q (q (w 0x4214ec2c50e6d 0x131217ac3bf0782 0xa7407a8b1f0336 0x7e1908237003e) (w 0x20ec00f832b1429 0x7c198884a803f 0x1884436401f9076 0x9941988948877f)) (q (w 0x15e4586441b803e 0x203c2c2887a8a0f 0x290a29cc6210c52 0x22ac28045818a3a) (w 0x3644bf86b70a8a 0xc6c286891c8b23 0xe642c8807f09ce 0x156c52a81b506f2)))) (q (q (q (w 0xcac50a82c50d5a 0xc8411b841b04ca 0xa2a286c01f1406 0xf9c1f2810f055a) (w 0x13141e881b6821f 0x22c428683c30336 0x285420d82c50642 0x8dc00f82650656)) (q (w 0xcac16f8a14836f 0x6dc11b801f04ca 0x2472145c61f0836 0x1adc4e485450b2a) (w 0x239c50142df8c3e 0x2e34267846105be 0x23cc06f810f06f2 0xc5c0ff86df086a))) (q (q (w 0x30c4008825f11be 0xb140db88b10642 0x285411b841b0516 0x7e00f82650656) (w 0x28e4087c12f00dd 0x118c087412f924a 0x134c264857b1472 0x18843148702821f)) (q (w 0x441538688836f 0xf1c5d4428b84be 0x97c4dc828a85bf 0xf461568b5c8517) (w 0x19ca20dc62110f5 0x235a21ac68913be 0x111c3454461826e 0x97c144896908fa))))) (q (q (q (q (w 0x265c5c781810022 0x7e45b882d10bea 0x420c0c61f067a 0x97c2f882010256) (w 0xac2223c5f50c3e 0x111c07a804d0bea 0x272448e44478302 0x2ea41568a0316de)) (q (w 0x6540c1859d0d22 0x187c17a828b09b2 0x10cc06f86af0bea 0x1ef418f4447888e) (w 0x18f432d85e71406 0x187c34384470d5e 0xefc26c80d30bea 0x2474042893a88fb))) (q (q (w 0xf4c0be8a0313ce 0x111c18c83a5030a 0x1abc2fa892701a6 0xf2c274417d866e) (w 0x218a18cc5f5124e 0x7c13286210f9a 0x252418c86af0302 0x2964008417d82fa)) (q (w 0x17d423e817d04be 0x134158417d877e 0x10c42fa818101fe 0x136428e84288303) (w 0x5f40c0817b0bea 0xefc2fa8afb077e 0x26f448e417d8c3e 0x5ec0228a328303)))) (q (q (q (w 0xdec4a4836707ba 0x58c1808265003e 0xac61d683a50d5e 0x2e9419e804f0a09) (w 0xac42fb81f90682 0x218c1d684a90e56 0x24742b5857708c2 0x1b3435f86cb074a)) (q (w 0x188431487e3101e 0x18f40be843b0b9e 0x196c501825f02c6 0x257454642b18d5e) (w 0x7e42f843198402 0xa2400843418bee 0xf76158893487a7 0x110402284b902f5))) (q (q (w 0x5ea214c423094a 0x10a40c044319236 0x24ba0c0c6af0846 0x261425c817b008a) (w 0x1bdc390875d0316 0x1cc31387af0c52 0x1abc018856f123a 0x16dc4c544298c42)) (q (w 0x17dc04782af0682 0x111e0e08274811f 0x5ea214c4291292 0x52c0a78395065e) (w 0x11861c386b70a8a 0x1adc23ec14b0219 0x2f8c60283790182 0x12e602282c50d5a))))))))) (q (q (q (q (q (q (q (q (w 0x134c25e80bd025d 0x22c4008828b021e 0xb1419b84b902f6 0x6d448e84611292) (w 0xc413a856b0ade 0xf7450182710852 0xac4047801f04ca 0x1abc30f817d0876)) (q (w 0x132628c8b208853 0x24741d28afd1391 0x13242b5857b0d9e 0xa2c26287730022) (w 0xf7450188b10336 0xcdc162861f0d5e 0x84c01b83668993 0x11425c81b51426))) (q (q (w 0x6dc02d84c902f6 0x10a431383370302 0x1abc1ee8a03003e 0x10ec158808f04ca) (w 0xcba02dc61f02fa 0xe1c06286b70296 0x108c25284408303 0x189c0228181036e)) (q (w 0xed438a8742865f 0x15dc47a80f106f6 0x1d1436743b58846 0x118435b856b150e) (w 0xcbc1da81b7070e 0x16c4a48a571516 0xf7450183010c4e 0xac4047801f04ca)))) (q (q (q (w 0x1abc30f817d0876 0x15a457b405b8852 0x4454683190d36 0x10742a780bd021e) (w 0x5bc26e8513123a 0xa2c3678507074a 0x280c02d81630af2 0x187c35782b107ba)) (q (w 0x5ec0748a7080b7 0x5a41f483450312 0x6cc03789490732 0x66c137417d827e) (w 0x29ec322817b10c6 0x15dc15389f50d96 0x2c9c26b817d036e 0x2854313861f131e))) (q (q (w 0x17d41df826500b6 0x17dc00f82a704e2 0x1f8c5bd417d8d5e 0x260c51786988563) (w 0x13741bc8b8d1292 0x24742c784d707d2 0x2dc5d480f7179e 0x17dc00f805b0c3e)) (q (w 0x280a18cc2a70d5e 0x5f6357831902fa 0x14c1c186030561 0x6c415d8451036e) (w 0xee41e28a0311ea 0x189c138817d074a 0x7c02d8a150b9e 0x29ca0bec6af0bee))))) (q (q (q (q (w 0x5c4297852d07f6 0x1ac41c181a301d6 0xd6c1af8a210616 0x247409080790576) (w 0x189c0b183d5016e 0x6c41d286af142a 0x47a03cc6290f5e 0x4425187030706)) (q (w 0x1abc05b83c7123a 0x3ae31483a50c4e 0x7740758b7b1405 0x1f8c40780791442) (w 0x173c0d882bb0c42 0x7c0be805b142a 0xe942fb82650d5e 0x114179817a80f3))) (q (q (w 0x9dc15982151292 0x3ae1df87dd03ba 0x1abc02d898f1429 0x203c07582b0823f) (w 0x1b3402d8a150b9e 0x3dc50183a5023e 0x1abc00f85f500f2 0x4ba03cc5f704ca)) (q (w 0x43e269810f097a 0x247203cc62100f1 0x4a08fc6af0ade 0x6dc2a486b70286) (w 0x47c01886cf0766 0x285431381671406 0x247403c817d00b6 0x4e32e84a30d5e)))) (q (q (q (w 0xaec36680eb0361 0x10c2075c7dd0762 0x5240a683e7068a 0x15244a486b706f2) (w 0x65407581b70366 0x15ac5d48a030ae6 0xefc02d8a150c4e 0x17dc132801f0bea)) (q (w 0x58c357891d00f2 0x47e0be80130022 0x180422e87e314c1 0x14bc29683fb095a) (w 0x14c2a486b70286 0x1ac42998b348243 0x25244d782b300d2 0x1ebc31486f905e6))) (q (q (w 0x1dc53d864502f6 0x6c409081b700ea 0x189c01886cb13ea 0xefc02d8a150b9e) (w 0x17dc132801f0bea 0x440b186af123a 0x4e08f817d0026 0x4c501865b02cd)) (q (w 0x4e03c86af02fa 0x17cc202823906c5 0xdc457f86a303a6 0x4dc44989af06f2) (w 0x1b2c31e80790116 0x17dc0be89f50362 0x2dc501805b142a 0x24a208fc0130d5e)))))) (q (q (q (q (q (w 0x203c08f80110946 0x1b2c07585cf0fc6 0x17d40be86cf0766 0x280c2fb8265003e) (w 0x16c50a8013016e 0x224a08fc6210d5e 0x15dc0db4121826e 0x4844a489af070e)) (q (w 0x58c15883ab0362 0x3ac03c85cf0c4e 0x7c00980b71406 0x28542fa85f704ca) (w 0x203c08f86af00b6 0x43c00840798c42 0x47c2b5807904be 0x187c0be8013017a))) (q (q (w 0x4c30f828a8027 0x2f62c182de80f3 0x6c45be81291359 0x3ac5bd83a50756) (w 0x1f8c40780bd1406 0x135c156862100de 0x1a24132801f09b2 0x173c30f8a9f0d0e)) (q (w 0x4c357805b142a 0x3ae03c81630112 0x65433e84d706d5 0x47e1e88690821f) (w 0x6c42b5810f0b3a 0x18f430f88910d96 0x4c02d8a15032a 0x3ac32d8a0300f2)))) (q (q (q (w 0x88c36a40138d5e 0x1e6269844480b7 0x198c26c85fd0d11 0x2d741ca40eb979e) (w 0x15ac5f2802a8243 0x4be3578a030336 0x1bc00881830229 0x14434482ad054e)) (q (w 0x135c26c84d30bfa 0x28e45ae41158a32 0x1b2c31e81150b42 0x14643578a03025e) (w 0x187c009819b0ad6 0xf1401580ea822b 0x187c08a8223054e 0x3b2075c19b0026))) (q (q (w 0xab436e801112aa 0x2c8426985450242 0x45607583950a32 0x10d41bc829707d1) (w 0x187c2fe86b70d12 0x2554500412f8026 0xab42a28115025e 0x3ac3a48121072a)) (q (w 0x1c2c4a440eb8336 0x285405284e306f2 0x21ec48e82f50aea 0x2b4426987e3101e) (w 0x18f454f868d0c42 0x187c36786cd11ea 0x5ec009897f0f36 0xabc3578a0301d6))))) (q (q (q (q (w 0x53c08e4115874a 0x159c171860304ae 0x6c41d58b830d6e 0x1e6c31384d716fa) (w 0xde415986af1406 0x4744b9859c823b 0xc8419e8949142a 0xfa41f588d906f2)) (q (w 0x45615786af022a 0x18f456886bf1239 0x4c30f868d0d22 0x48615786af1406) (w 0x271a097c0130835 0xcf449c41638a92 0xecc1d78a150362 0x280c097879b091a))) (q (q (w 0x159c50a41718d5e 0x88411281b5067a 0x5f6157861f052a 0x247424681710e5d) (w 0x23a43cd817d15a2 0x1abc501812f0856 0x28520b8c01312fe 0xf9429c833d0896)) (q (w 0x203c0b88379070e 0x2524474842b0c42 0x134c13c804f0022 0x1e6c09084d709b2) (w 0x3ac097801312fe 0x65415786af1406 0x104c0524121822a 0x23ec2ba83b90222)))) (q (q (q (w 0x134c48e806f0022 0x2a7c3468ad109ae 0x1b3c578863d101e 0x10ec02788e90d9a) (w 0x4c4bf879b0c3e 0x1abc50180eb025e 0x2d02052c3a5055e 0x2941df411189b2)) (q (w 0x6540cc81210222 0x29630f82af022a 0x6044a4833702d1 0x256c0b98a15036e) (w 0x9c414b86cb0d9a 0x1a2421a84d70c7a 0x10ac313861f0d22 0x25fc3578a03025e))) (q (q (w 0x456075817b0026 0x48626585c514a5 0x284c09089410d0d 0x10ec2fe81150536) (w 0x994075817b0c3e 0x456009897f025e 0x14e2090cb5d1575 0x25fc09788e90f36)) (q (w 0x2b4434341718026 0x15d4366891d0c7a 0xefa0bec61f02e6 0x60605281150242) (w 0x14c2a48aa90e89 0x24740be81df02e2 0x1b2c36685d712b6 0x28e4348863d15a2))))))) (q (q (q (q (q (q (w 0xefc26c8181055a 0x994474842b022a 0x187c3578a03014a 0x296097801312fe) (w 0x3b2088c2af0221 0x1e40088195024a 0xab409041258dba 0x29430f84d9024a)) (q (w 0x7842798a14824b 0x99400f8045042a 0xefc052829b055e 0x49435780eb02f6) (w 0x250436d4171825e 0xefc0b880790016 0x25fc30f80a5024a 0x2472052c12f0026))) (q (q (w 0x4bc35780b70e0a 0x47450a41258ad6 0xfac4a48321067a 0x135c2c7827907d2) (w 0x18f408a861f0d1a 0x280c36783a50d96 0x15ac1df86af024a 0x49408a82af014a)) (q (w 0x26d208ac0a5077e 0x664008806f0986 0x2d7428b85a107fa 0x18f43468a39054e) (w 0x2942b58a030d96 0x1abc08880eb009a 0x2ac30f811509b2 0x187c052811509b2)))) (q (q (q (w 0x1b3c0b78990814b 0xf3c1118ad68157 0x45619d8a5481d7 0x4762ed82810ba9) (w 0x13742b880e70a1d 0x4be0ca8010824b 0x5be36a83c50445 0x1d8c5cf41718dae)) (q (w 0x143d1417b9742 0xd143f04005818e 0x60607489c882fb 0x6c6476810708d9) (w 0x223a0d9c08305f1 0x21fa071c0e701c6 0xf2400841b7964a 0x11d20eec36f0796))) (q (q (w 0x89630b861b0982 0x89211cc19506d5 0x13fa112c01b0b7a 0x5340864265819e) (w 0xcdc5f141498292 0x146c0be4277858a 0xa062fb8ad082fb 0x20a137c26f0021)) (q (w 0x121c35d429593de 0xf0c2d742b18912 0x1fcc3fd87ef055e 0xb7e19883270666) (w 0x2bdc20585170885 0x139c35b854509fa 0x17044bd42f386fe 0x201c15a88b7152e))))) (q (q (q (q (w 0xb5c407430b85e6 0x1a642d285a71016 0xc2c19387fb09ba 0x1fcc15a82f3100e) (w 0x19b402d42d7953a 0x1a62179c887093a 0x28ec1ae85a50a4e 0xa042fb8229100e)) (q (w 0x14c02a8a9f0c2e 0x1d4039807100ae 0x4d40ce87788453 0x57c2bf876111a6) (w 0x1a6454b88070a96 0x12743298a3b0b4a 0x1e1c02980550452 0x1d4039807100ae))) (q (q (w 0x1fcc2a2869b0f76 0x1adc052861f153a 0x67615a897b06fe 0xa0406781f1043d) (w 0x1ccc13d40cf82be 0x33c40385270a66 0x17042a28699055e 0x1adc49e861f014a)) (q (w 0x1fcc3dd878712f6 0x6ec0da8321153a 0xc9c3fd805505ce 0x30417183330fde) (w 0xdfc15a819d05ae 0x57e2ff80a4819f 0x149c29981a11001 0x209c1e1802a833b)))) (q (q (q (w 0xc9c199811310ae 0x209a015c2d90662 0xae01583330336 0x1e0c2fb80bd0515) (w 0x15240e186f9033a 0x1aec45b88390a8e 0x1f8c3d7802b153a 0xad417980a510ea)) (q (w 0xae05b80cf06fe 0x15f2114cb7f0279 0x25ea145c3e5178e 0x57c01542d782be) (w 0x42015c97b0c3e 0x67438d415f910e 0xdfc35b897b056a 0x1c4c39a8004833b))) (q (q (w 0xe142ff86ed0dfa 0xccc245814f014a 0x25b4067897b0d6e 0xad41bf82e70046) (w 0xb9e15785ae800b 0xcc408985eb16b5 0x2784080430b85b2 0x40626989df0d1e)) (q (w 0x44400e804f12d1 0xbd41f5828b032a 0x4044ac401d855e 0x195c052428b8336) (w 0x134c4bd861f0d0e 0x2b444ee80a48633 0x17dc51d432f8c3e 0xeb42e088e90f8e)))))) (q (q (q (q (q (w 0x148c1d7837b1452 0xad419989c314da 0x1adc2458025019e 0x144bd825706fe) (w 0x15240ce86f88677 0xcec3e1882306bb 0x1adc2458257065e 0x94067837f12f6)) (q (w 0xc6618c84a3000a 0x29b437c80770339 0xad419989c30676 0x1adc2458025019e) (w 0x144bd825706fe 0x94067835c833b 0x95c1bf86b70916 0x208a197c00512f6))) (q (q (w 0x1f0c40d832f0502 0x9ea0ceca9d033a 0xcbc293800305ae 0x95c37e873514da) (w 0x25ec24585c10d32 0x14012837f0d6e 0x44a001c2b5019e 0xb641908b5b003a)) (q (w 0x745438002803b 0x1abc1a686b7153a 0x760ce831906fe 0xe9415785af0615) (w 0x2a1c54e835b0226 0xb6435b8003028a 0xe00e837f056a 0x20aa00ec54f0729)))) (q (q (q (w 0xccc60483a505ce 0x1adc0a28a8706b6 0xc1bf82b505b2 0x75c192419d8056) (w 0x3a40da804f0442 0x145c52142579056 0xa042a7825705af 0x17c16b4319855e)) (q (w 0xabc12b43258222 0x253444b432f864a 0xcee43f85a5085a 0xc94438832f0bee) (w 0xcf442d831910f2 0x1fac01283eb07d2 0x17ac4158a09055e 0x21e419d88708633))) (q (q (w 0x9414085fb0bee 0x95c42d43258fd6 0x95e0278227067a 0xe942f582af036a) (w 0x2c942058158865f 0x97c35d887f0a8a 0x4444d085170c3e 0xc640ca8325065e)) (q (w 0x9342f5882b1412 0xd6c40083a50342 0xac0018005019e 0xad417180c1033a) (w 0x97c0db431986fe 0x145c0ac83fd0816 0x268430f86bb0a8a 0x95a0dbc0c10222))))) (q (q (q (q (w 0x6d40db82af01fe 0xc6405381c3064a 0x6740dd837f05c6 0x33c01580050006) (w 0xc2442d41b7856a 0x87c1d282f503ae 0x20ac1a485eb0516 0x70c0dd8325036e)) (q (w 0x29c157819d019e 0x6d415a82e30632 0xac001837f000a 0x21e40918324836f) (w 0x245c14081a1049a 0xbd41d2828b06b2 0xccc604882b05ce 0xad416c81b70642))) (q (q (w 0xabc0ce8005019e 0x20f2002c02b0006 0xac0018005153a 0x1bc5ae88f6800b) (w 0x11ac5be83748057 0x16f409c86a30c26 0xb1c5f140cf8b76 0x42091c343071a)) (q (w 0x33e23880cf0622 0x1a320cec34512b1 0x6542c981a1893a 0x936162888a836f) (w 0x95e280840b1531 0xb8e4428c0312f1 0x334008846f0c29 0x16d42f181ff0402)))) (q (q (q (w 0x17cc5d6831a819b 0xd143f742018b6a 0x105427f4311821a 0x17d454185f28633) (w 0x16d404980990ca6 0x25c049821503ae 0x1ad41bc8114864b 0x3342ef432f858a)) (q (w 0x144590801107f2 0x187c2fa8773098a 0x22c40cd85b5065e 0x1fec3fb8519058a) (w 0xcd419583310fde 0x204c19283210412 0x8042f08b62865f 0x18cc4588819019a))) (q (q (w 0x1f4404d82c505ee 0x1fbc3fd87f7073a 0x82419a832b0662 0xcbc19283210b6a) (w 0x3361988ac08137 0x26c06686ad0fed 0xc961988a5a8137 0x842197c09b0185)) (q (w 0x75c0e080970126 0x42a197c7f7065e 0xbd41f3433b81d2 0xc8406a88030276) (w 0x854220807f0332 0x10741018b8d00de 0x30c525826103ae 0x25c04980990ca6)))))))) (q (q (q (q (q (q (w 0xcbc2da809b0412 0x204c355894480ff 0x35605286b48137 0x1fc35682fd06f2) (w 0xe7417b409b8136 0xbda09dc6ab0642 0x4343f7839d068a 0x26c0608093012a)) (q (w 0xc4209dc13b0d56 0x30404980950642 0x1c0c49e837917c6 0x1fc09d88130136) (w 0x1c4039807500a6 0x1fda04dc05500ae 0x26e04d80cd819a 0x6d403f8b050e05))) (q (q (w 0x1cc03a80530136 0x4ee02a805700e2 0x1fec3f780d90fa1 0x6d452d832b066a) (w 0x4ee09d88130136 0x6d409d83250fed 0xb143fd409b8136 0x26c198832b0fee)) (q (w 0x24c04a833a8277 0x4ec16287fb0623 0x13e2192c7ef0136 0x1a7c276432f882a) (w 0x2a5219dc39d139a 0x296c0da893d06f2 0x1cc02980710e06 0x4ec02a807500ae)))) (q (q (q (w 0x204a03fc32500fe 0x26c104807f0676 0x1fe0668325068a 0x25c04983231511) (w 0x14c02b807f1476 0x1c4039805500ea 0x3363ab80cc8137 0xb3418f84fb15ad)) (q (w 0x1ffc3fd81d7079a 0xcc454e809b042a 0x26e40b80970126 0x1fec09dc2c51621) (w 0x24c10a81d703c2 0x15c03f8a3b012e 0x1cc02a807500a6 0x26c3fb881700e2))) (q (q (w 0x6d4356855a8647 0x1fbc09d81d70422 0xc8c19583350ff6 0x25c049809b0fee) (w 0x334409409b902e 0x82452b409b8136 0x1aac1ce8be8819b 0x142c483413b858a)) (q (w 0x1b2c04980950216 0x15c03f8a3b0136 0x1cc02a807500a6 0x1d2429a421180e2) (w 0x15ac10887ef0647 0x84603f809b0d96 0x1b2419f89710639 0x7843fd81d7074a))))) (q (q (q (q (w 0x26c10a82110ba6 0x1fc51d80970126 0x15403a805300ae 0xc8a108c07100e6) (w 0x844191c6cf0ad6 0x332108c09b00fe 0x25408580df07ea 0x8540f087fb03ae)) (q (w 0x1fc51d80970126 0x15403a805300ae 0x8443f7807100e6 0x3362b58748812f) (w 0x1fbc04d807f0645 0xf9a108c097066a 0xc8410883a512aa 0x14740cd8a430a8a))) (q (q (w 0x1fdc2cc88130a6a 0xcd43f7807f0662 0x3344ba4211812e 0x14c02b807f1476) (w 0x1c4039805500ea 0x25c19a87ef0136 0x84438185371006 0x15c03f8a3b0136)) (q (w 0x1cc02a807500a6 0x7345cd407f80e2 0x25e06c86ad13b6 0x26e03f87f3058a) (w 0x3364ed81c90279 0x1fc3f982c50136 0xd6c29486ce8137 0x28ec40385a5144e)))) (q (q (q (w 0xa2c15a85f70502 0xbd41bc88170ffe 0x256416f83a5076e 0x14c02a82af0bd6) (w 0x1d4039807100ae 0x26c3fb807f0fe6 0x1f24164409b8642 0x73406488d50332)) (q (w 0x326157813b073a 0x110420e83410a69 0x268440180930132 0x4ee03f87f30c7a) (w 0x135c1bc8af30d19 0x1b341d2816907ca 0x32440982af0276 0x1fc3f984f3102e))) (q (q (w 0xde424e80d4839b 0xe9446c83e5032a 0xbfa06ac2af0d9a 0x3540e642118cba) (w 0x13cc06488171026 0x32609d807f0fe6 0x26c3f783330fee 0x127c222409b8642)) (q (w 0xf1c11180110b3a 0x1b3209dc4d709de 0x16720e6c49f12ee 0x4ec40b81cd11c6) (w 0x6741d28b8d09ae 0x1fbc0cd82af0bd6 0x1fec193832d0fee 0xc8403f87f30136)))))) (w 0x25e06680968137 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def yy_delta1 : List (Nat × Nat) := [(1,69827377455157),(2,8389091381),(4,0x332042011004800c004),(5,0x7f833817e067),(6,0xec075839c1760af),(7,0x4e024811805c02900f0064020006),(8,13825851550),(9,0x75039c0fa06d),(10,0x1e80ed06e03601a40cd),(11,0xda051827813809b),(12,0x6d0270136097),(14,14899962009),(15,0xfc07502a00da039),(16,0x1b80ce037014804000c004),(20,16443195450),(21,0x1e80d8069032415809c),(22,0x7382ec16e0a9),(23,8389451853),(24,8523595823),(29,0x7f03380ec06e029),(30,0xc205b828813e097),(31,0x76839c16a0a9),(32,0x5b00e006a007),(35,0x8400a0030009),(36,0x144026012008a042),(38,11275534473),(39,13423018121),(40,13423149193),(44,1677910021),(45,17114710190),(46,0x9001fc04201c),(47,15906611389),(48,0x1140298070030015),(49,0x6c033813008402900e0048020006),(50,0xbc05a82c8148094),(51,0x6140fe06f0358078020006),(52,0x4c01c00d406402c0118060020004),(55,13691617436),(60,0x7f83b019e0b0),(61,0x32a04e0170078020006),(62,69825901322313),(63,335889),(64,0x1e80b805a82c80fa06b),(65,0x6102d4144095),(66,14698569890),(67,0x6602d41640a9),(71,0x1dc0ec073832016e0a9),(72,1015825),(75,99517749076121),(77,466961),(78,34088551882777),(79,34088551882774),(80,8523669551),(81,13020446739),(82,15704498285),(84,53882177118261),(85,0x7f033817809201f),(86,0x7f82dc1640a9),(87,0x7f02980ec070037),(88,69824491937865),(90,0x61028812e095),(91,2089179),(92,0x610288136097),(93,0x698308144097),(94,17114652831),(95,0x3481840b2051026812c094),(97,0x7583a01ce0a6),(99,0x11400e006002a012),(100,0x5c02dc16a011),(101,0xc20510274132095),(102,0xd305a82c8152099),(103,0x1d80eb06d832c17609e),(104,0xc205a828813a095),(105,13020618931),(106,0x3bc1700b505481fc0fa06e),(110,0x17a0b805682a414c088),(113,0x4e02100b804401900b804000c004),(114,0xf806d02600e80700350190090020004),(117,2089147),(118,0x7f82f016009f),(119,0x19c08c037014804000c004),(120,0x22c05e02300d803c018),(121,0x39c1840b805b82d01640a9),(123,17114652859),(124,89620802109591),(125,0x6f82d8130097),(126,0x5b028c13c097),(128,0xe806782f41600a0),(131,10403119255),(135,0x77834417609f),(136,15839338665),(137,98967321255976),(138,0xbc05b82d4164099),(142,56631426072623),(143,0x7603a01ba0d0),(144,14899814572),(145,0x5d82d41520a4),(146,6107160601),(149,0xee076039c19e0c9),(150,0xc205d828813a09b),(151,13825851553),(153,0xc205d828813e09b),(154,0xdb061028813e09b),(156,0xdb06102ec14409b),(158,1728674),(160,0x7d01c00d406401d),(164,0x3d01c0074032008),(169,0xeb05d828c14209d),(172,0x6e0360188094),(173,17114685623),(175,17114448046),(177,68725584076829),(179,0x7f83b817c0ae),(180,0x6602f81700b5),(181,0x1780b6052027012807e03a0170048020006),(182,0x8d01700b605202500e8038015),(183,17114710207),(184,2089198),(186,0x5d82d415a0a9),(188,0x6f82f016009f),(189,0x5c02dc1640490148090032014),(190,0xc905a8280132096),(192,69825095720985),(197,0x90008403c01c),(199,15772475561),(200,0x6482d4152099),(203,0xeb05d82d415a0a9),(206,0x5e02d4160099),(207,7248076835),(208,0xec075834016009e),(211,0xde05e02d814809e01a),(215,0xb605702ac1500a7),(216,0xbc05d82e016e098),(217,0x3d01840bc05c02d41640a2),(219,0xec07583741600a1),(222,0x1fc0ce04e02100d406602900f004000c004),(226,0x4900ce03701a00b004e025),(227,0xdc069032416a099),(231,94569275629730),(232,0x7e03a80f8063),(233,13020651699),(234,0xeb05f02f01760a3),(238,0x19c0bc05d82dc1640aa),(243,0x67027010806e02700f0048020004),(244,0x24c03601700a004e022),(245,0x24c06601700a004e022),(246,0x24c06601b00b804e022),(247,0x76037c19e0ad),(253,0xfd06602f81700a0),(254,0x5f02f015e0a0),(256,0x75839c18c0b805b82c814c09e),(257,0xee07583a01c40ad),(258,0xe605702a014e0a2),(259,0xe605b02b814e0a2),(262,2859297),(264,0xef07382dc16a0a9),(269,0x7302d81560a7),(273,17114587310),(274,0x1d80eb06d03301540a3),(276,2089171),(279,0x1fc0be04b02280e805c02c0158088020006),(281,0x1f80b405401f00d8062),(282,0xea05a02a00d8044),(283,0x1f80ea05402600da039),(284,0x6602ec16009f),(287,0x6702f012406e019),(288,0xeb06702ac14609e),(292,0x16c0b4054019c08c034),(294,0xf405e02dc16a094),(295,0xba05a0260074039),(299,0xf407603ac1b80d206502e814a094),(301,0xcc05f02ec15409a),(302,0xea05702ac14a0a2),(303,16040911006),(304,0x7703ac1d00cd),(306,0x3d01b00d20620308144099),(308,2072795),(309,0x7682a014a0a2),(311,0x19c0cc05d82c014009e),(313,0xce06201c00bc052024),(314,0x7f01c00bc052024),(315,0x5e02dc16a0a4),(316,0x6602f816a0a9),(317,0x9501a807803b01900b004401a),(319,0xbe05c02dc1520a3),(322,0xea05a01f40b8034),(323,0x1fe0be05c02dc1640b1),(327,0xce05f82b01560a2),(329,0xe605f82d814e0a2),(330,0x1e80eb05a82c8144095),(332,0x6702980e006e029),(334,0xce05c02dc16a096),(335,0x9800c405c02c),(336,0xdd06882f81780b0),(338,13020602547),(341,0xc2008403c01c),(344,68724644683836),(356,0x7e83b01b80b5),(357,56630352330787),(360,0xe706482dc1660a9),(361,0x3f01900a804c01f002c014),(362,16980025497),(363,14765596832),(369,0x1fc0fc07503980f8046),(371,0x5f02dc152099),(375,0x76037c19e0b0),(376,0xeb074039c19a0b0),(377,2089195),(378,13825990839),(383,0xe706702dc16a0a9),(385,0xe707103181520a6),(386,0xce062029011806e017),(387,8389410861),(389,0x5f02d8072035),(392,30790016770065),(393,0x3d016e0b5053828c12e094),(394,0x198026012008a042),(396,0x1e80d80690324186094),(407,0x1e80dc06c03481920c3),(416,0xee073831816e0a9),(425,16980541675),(426,0xc805d01b80ce03a),(432,0x6602c415209c),(433,0x3781b60ce065030c1760ae),(434,0xde06e036c19e0c3),(435,0x9c03101700b003c006),(436,0x6f03701a009d),(437,0xcc05d82c014009f),(438,0x5e02ec15e0a0),(445,0x7f01f80ec06a029),(450,8389042221),(458,14899970201),(459,0xfe05b02600fc039),(461,0x3f01900a803e0098048019),(463,16980213949),(467,0xe705c02a414c0a4),(468,0x6c02fc1700b6050026412e088),(488,1810609),(489,0x6702fc16209e),(505,0x6702fc1760ae),(508,0xd805b8264128088),(510,0x6e036019209f),(513,0xbc05d82c815409f),(516,0x6f83601700b6050026412e088),(520,0x6c034816a09d),(523,6577078291),(527,4899495958),(528,0x75837c15e0a1),(530,68724644552745),(533,69825901379663),(534,56630956286002),(535,0x3601a00cf0648310186088),(539,0x67032018e0c2),(540,0x73033818e0c2),(545,13422329873),(546,0xff076034019e0b0),(547,0x7f01c00d405e029),(548,0xfc06401f00ce047),(549,69822679785503),(550,0xeb05e02ec14609a),(551,0xd80648318188088),(552,0x7f01c00dc06401f),(556,0x6e036019a0a0),(566,0x5e02ec16e09a),(571,0x1740b605a01f40d8036),(574,0xba03800e8064028008),(577,0x1740b40510160070020004),(584,0x6f833817e0ae),(585,0xbc05d82d415409a),(586,0x6602ec16e09a),(587,0x74037419a0b0),(588,0x7703a019a0b0),(589,0x1980b50548298138088),(590,16040943774),(595,17114259630),(596,0x31804e0170078020006),(597,0x6d02d80a6036),(599,0xe8073832014c0a3),(600,0x6e0310132094),(601,7449755727),(610,0x5c02dc15e0a0),(614,0xa8014409c04c),(628,0x1d40c205f02ec14409f),(629,0x7f01d80e006e019),(632,69826169856038),(633,2089143),(634,0xfc05a02a00f8025),(641,0xfe07501f80fa024),(643,8523497503),(644,0x5302380e006e026),(650,69824491864095),(664,0x5b02d0130039),(665,0x31a05b029808800c004),(666,15436677137),(683,0x6703100ec06e029),(684,0x27012408c02e00f0040010006),(688,0x6f03701a009f),(691,32989040255012),(692,0x73838c12e095),(704,0x6e0324140099),(706,0xfe07d033813805801e00e004000c004),(707,98966247514153),(709,0x1e80cc05a82c8152094),(727,0x5f02dc160099),(728,0x1e80eb069030816a095),(729,0x5f828c130097),(748,0xa501b80d606202d013808402a),(757,12752068761),(770,0x5b82bc152096),(771,68726859587658),(774,0xbc05a82a4146094),(776,0xc805b02d0090039),(794,60480052543561),(796,0x7e83b81a00ad),(799,6912811025),(818,17114685671),(821,0xbe05d82d41640aa),(828,0xdf06882f81780b0),(829,7382818883),(831,0xbc05d82c815e09a),(860,0x1f80b605a02600f8026),(863,8523726939),(864,0x7302d00c6034),(866,0x7e83b01b80cc),(873,0xfe06782fc1740b6),(878,17114579119),(879,0xc205b8288132097),(880,6577430605),(881,15905824860),(882,0x312042011004800c004),(883,0x189031804800c004),(884,0x31a042011004800c004),(885,0x7a833817e034),(886,0x32204c0160070020004),(887,0x33204e0170078020006),(890,7382818889),(891,0x31204c0160070020004),(892,0x31804c0160070020004),(894,0x32a04c0160070020004),(895,14832083052),(896,0x30a04e0170078020006),(897,0x7501a809c04c01700b003c01c),(900,0x1d80eb07103281740a5),(901,0x5e02d41520a0),(903,3219787),(904,3252501),(906,3252503),(907,0x2700d805c01e00c005c024010),(908,3186971),(915,3252517),(917,3252519),(919,69825095778335),(930,0x2700fc0740360170078020006),(932,14899814553),(933,0x5f02dc16a0a6),(934,3252549),(935,0x1fc0ea07302d00de034),(936,58829375496247),(937,16040058942),(939,2072757),(951,3187055),(956,0x185029808800c004),(958,68726657818665),(961,0x7503980a4032),(966,69822948237337),(968,0x6d03381960c5),(970,0x7f83b81760b7),(972,0xee075832018a0aa),(974,68725584134173),(976,0xdd05f02ec15409d),(980,0x1b40ba05a01f40d805a),(982,0x1dc0eb07102f415409c),(984,0xfc06401f00ce026),(988,253),(991,0xcf065830c1580ab),(992,59380540481577),(994,0x3d01700b505902a0144094),(996,16980484252),(1002,0xee07582ec14609c),(1006,0x7f01c00dc06402f),(1010,0x77836019e0a0),(1012,0xda05b02600b4017),(1014,0x1e80d205e02e016a0a3),(1018,0xee073831816e0a3),(1026,0x77831c17e0b7),(1030,0xcc05b82d4146095),(1032,0x7f83ac1ce0de),(1034,0x1dc0ec07583881760a3),(1036,11476992165),(1091,2089119),(1094,0x31004e0170078020006),(1096,69826370822199),(1097,0x5f02ec16a09a),(1100,0x30a042011004800c004),(1101,16040058974),(1102,12818833499),(1103,15906726044),(1104,0xf4075839c1a40b2),(1107,0xe705f02dc1640a9),(1108,0x1440360130090024),(1110,0x67027010807c03801b80c8020004),(1111,0x3a01700b40548298144088),(1113,0xee07583281760a3),(1114,7248601124),(1116,0xc200a0030009),(1118,6912958543),(1119,56631426170959),(1120,0x76039c1a00a9),(1121,0xd8054826412c088),(1124,7181082669),(1125,6912770084),(1130,16980353196),(1133,60480321019977),(1134,0xee075834016009c),(1135,0x5f02dc16a096),(1137,14966317118),(1138,0x1ea0ee07582f81760af),(1139,17114652862),(1141,0x1e80dc06c034819a0c3),(1144,8523497551),(1146,8523472958),(1148,0xee075838819409c),(1149,0x6702fc14e09e),(1150,0xe705b82d4152096),(1151,0xb005001fc0dc03d),(1152,0x1dc0e8073838816e0a9),(1153,6912786470),(1157,0x3801b80d404c013),(1158,1884165),(1160,16980345013),(1161,0x3801b80d4048014),(1162,0x3b81d80eb05f02f01760aa),(1165,0x920380148080032014),(1168,0x1d00e705b82c0152088),(1173,8389484636),(1176,0x30804c0160070020004),(1177,17114316911),(1182,8389484604),(1183,69824491544601),(1184,0x77819c0c4049),(1187,0x6f034014005d),(1189,69826370789423),(1190,68726054035529),(1191,51682549882905),(1192,0x3801a80c8052014),(1193,0x3c01c00d4052014),(1195,60480052191267),(1196,0x5e02e0160099),(1197,0x6e033818806e029),(1199,59380540547113),(1200,17114710079),(1201,0xbe05e02ec16e0aa),(1203,0x1b00b805a8280132088),(1206,0x3c01d80e006a024),(1207,51683153862681),(1209,14832083004),(1210,69826169856094),(1212,0xfc07301f00dc046),(1215,15705358435),(1216,0x7e83d01b80bb),(1217,0x5d02d8168033),(1220,0xff074034015e0a9),(1222,0x1b00d00648318186088),(1223,8523276319),(1224,56631157661718),(1225,59378191736873),(1226,0x7f01e00ec06e01a),(1229,0xee07582f81760a3),(1230,7382818854),(1231,0x7703a01920b0),(1232,15973556393),(1234,12684599404),(1237,0xde06c03341920a0),(1241,0xeb06f82f01760af),(1243,0x7a03701a40c401e00e006a032),(1245,0x5f02f016009d),(1246,8523571270),(1247,0xbc03801b8098032016),(1249,0xfa03801a80c803a019),(1252,8523571222),(1253,0x1dc0ec075838819e0cd),(1255,0x7d01c00d404801d),(1256,0x1d60be05e02ec1640ad),(1257,0x1d00e7071033817e09e),(1258,0x77033416006d),(1259,0x6f037019a0a0),(1264,0x74037c19e0b0),(1265,0x7e83d01d60bc),(1266,0x5e02e016009d),(1267,8523571262),(1268,0x1e80b705a82a0144094),(1270,0xfa03801a809003a019),(1271,0x7a03ac1860b2),(1272,0xf4075834816a0a3),(1274,69825297080375),(1275,7248633924),(1277,0x6f82e8136095),(1278,0xee07583881760ad),(1279,0xfe07501f80fa044),(1280,0x5e02c0152099),(1282,0x73037c18e0c2),(1286,2072811),(1287,0xf406602dc16a0a4),(1288,0x1cc0c805b01780a4036),(1289,0x4901800a4048019),(1291,0x5b02a0130039),(1292,51681744576537),(1293,0x5c02d416409d),(1295,0xba04c00e806e017),(1296,0x3e01d80e006e026),(1297,0x5b02d0150039),(1299,53881573171253),(1300,0xfe04e02600fc07602c00e004000c004),(1301,0x3801b80c805e016),(1304,0x7f035819c06e029),(1306,0x67027010805202700f0048020004),(1308,0x7703b01a00ad),(1309,0x73019809c04c01700b003c01c),(1310,69825297080351),(1311,884741),(1312,0x3e01b40d404c0160070020004),(1314,0x31005f02380fc05c010),(1315,0x7f033817808c02900c804000c004),(1316,32439150157865),(1318,0x3c01d80e006a029),(1321,0x500248110052019),(1322,0xbc05c02d4164099),(1327,16040583295),(1329,0x7502d00c6034),(1330,32989308690473),(1331,6308405267),(1332,0x7803b019009c04601a),(1333,0x1d60e7071032815e0aa),(1334,0x1740b404c0160070020004),(1338,0x6c01e00e006a024),(1339,8389091373),(1340,68726389317673),(1342,0x6200fe04e01f80ec020006),(1344,0xd8066832418c088),(1349,30789882683399),(1350,0x1dc0e7071031816e0af),(1353,6912958514),(1354,0xbc05c02d4148099),(1355,6577414194),(1356,0x1d80eb06502e814a044),(1357,0xfa06b01a804000c004),(1358,68723436593193),(1359,0x7703b01d00a9),(1360,13624737989),(1362,0x6f01c00bc052008),(1365,60480052510790),(1366,0xda0500268124052019),(1367,0x7f02f813c092008),(1368,7181393970),(1369,0x2600f40740340160070020004),(1370,0x26003801600a4048008),(1371,5503361059),(1372,671751),(1373,14899970249),(1375,29139474259987),(1378,0x1ba0bc05d82c815409d),(1379,0x6182d813c097),(1381,0x1980b805a82a4138094),(1382,0x33811c05c02200f0048020004),(1383,0x7e03b41d409d),(1385,0x6602f41760b5),(1386,0x6602b0136095),(1388,0x17409801f00e006e026),(1389,0x185031804800c004),(1392,0x3801b8080032014),(1394,0x4401c00d4048014),(1395,4899495972),(1396,59380205002793),(1397,0x5f02e0160099),(1398,17114652855),(1400,69826169856062),(1402,8456454161),(1403,0xf406e036c188094),(1408,0x1f80e606401f00bc052),(1410,8389484580),(1415,0x7f01d80e006e026),(1421,0x1920b805802a414c099),(1422,0x74039c1c40bf05c02dc1640a6),(1424,0x6f03601a0099),(1426,7248601156),(1427,0x76039c1a00af),(1432,0x1d40e605a01fc0de034),(1433,0x618278130097),(1434,0xfe06a03301780b805b0290078020006),(1437,0xee075837c1600a1),(1439,0x7e83b81d80e8),(1441,0x7703b01ce0c9),(1442,14966841471),(1443,14765596767),(1450,0xee076034019809c),(1452,0x3b01d60e206502e81580a2),(1454,1810604),(1455,0x1e80dc0690330184094),(1460,0x3fc19c0be05b82c813c096),(1461,0x5e82d014a0a2),(1464,0x73833c1920a6),(1465,0x6701c00d406402d),(1469,0x3f81a80cc03e0170078020006),(1470,13691756731),(1474,0x3d01780b805a82c81520a3),(1475,15906726109),(1478,13691756725),(1485,0xf406902b0132094),(1487,0x490148098048019),(1488,0x49014806402c014),(1490,0xe705f02dc16a0a9),(1500,0xe705b82c8152096),(1502,0x1780b805a82b4152094),(1504,0x1e80cc05a82c8148094),(1505,0xe705c02a414c088),(1511,0x7f83b01a00af),(1519,0x5e02d4164099),(1520,0xee076034017e0b9),(1522,12818833502),(1526,60480321019942),(1534,0x7602f01680b005682a81500a2),(1535,0x3f01d40e605b02a00fe07c),(1536,0x1f80ba05b01fc0f803f),(1537,0x1f80ea07301fc0f806f),(1538,0x1e80b805b82d4148094),(1540,0xfe05b02d00fc039),(1544,0x7f83ac1bc0be),(1545,0x76034017e0af),(1549,14966317166),(1553,0x1e80bc05a82c8148015),(1557,0x6e034816a099),(1561,0xb805a82c807a025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : fits4 (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).1 yy_delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank1 : Store4 := carry4 6 yy_s2419832 yy_delta1
set_option maxRecDepth 65536 in
private def yy_prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc3f983390191 0x1fc05687f28193 0x187c0d080a4815b 0x65435a84d70277) (w 0xf941f5837916fa 0x1fcc00187ff055e 0x1fdc3dc881300fe 0x1fc3f9833d0192)) (q (w 0x1fcc08885348007 0xe7c4f241cd80fe 0xabc0e686370f92 0x1fc3f9833d0b9e) (w 0xedc3ff80051026 0x1fd20e6c0c90fee 0x167436f84bb096e 0x201c2a9857b06ca))) (q (q (w 0x42c3f7819b1392 0x7344058bb901be 0xbd43ff80051026 0x24c04a8003076e) (w 0x1fdc04d807f0fe6 0xe05688170192 0x289c26e8269100d 0x204c1a987030b4e)) (q (w 0x1a7c16687ff000a 0x15c02980550006 0x1fdc03a807300e2 0x26c18840038192) (w 0x1ba04ac0030ff6 0xd2458d40ad825a 0x2543f740c9855e 0x32603f87f30192)))) (q (q (q (w 0x654076805f0b39 0x44415786610022 0x13644c482231342 0x16dc13240ed8bf6) (w 0x17dc25785ef0d36 0x102c20e87ef0a32 0x110c29a8441012a 0x1fc3f980930132)) (q (w 0xc0a04ac0c91006 0x1a8403f87f3083a 0x24c04c8441012a 0x28ea049c0c91006) (w 0x14c02a80930c7e 0x1d4039807100ae 0x1162049c0c91006 0x134c00840958aba))) (q (q (w 0x134c4f085968133 0x4b647f86b48193 0x664347836b0131 0x24c0fb89fd00de) (w 0xabc17886530b6a 0x73603f87f30bee 0x288440b83a511cd 0x26c0e687ff161e)) (q (w 0x24c0eb80030ff6 0x2b543d08500839b 0x227c318861d0802 0x1a8c35281d30c5e) (w 0x86c1b9836f122a 0xc4cd820711ca 0x73451d899d0c7a 0x1d4029809303ae))))) (q (q (q (q (w 0x15402b807100e6 0xacc3c889b684cb 0x1a842a28619019e 0x1eb435b862f0fee) (w 0xde45be8391071a 0x23410d87fb04ca 0x266c10388e50112 0x28ec4ce863d0006)) (q (w 0x26c04981d7039a 0x1c4039807500a6 0x278a067c05500ae 0x33c40942658726) (w 0x266c10388e504ca 0x28ec4ce863d0006 0x14c04981d7039a 0x15c038807300ea))) (q (q (w 0x55430640cf80aa 0xacc1c887f70926 0xe9414983090faa 0x1fec03f87f3019e) (w 0x267431e80030436 0x24c0eb81cd1476 0x1cc03a80530136 0x33e02a805700e2)) (q (w 0x2c3c5108961102d 0x267431e80cf0ffe 0xc3fd81cd1476 0x1d4029809303ae) (w 0x15402b807100e6 0x137457a40cf8136 0x1ffc15d8b0f0d32 0x75c00187fb0136)))) (q (q (q (w 0x14c38185a70126 0x15c038807300ea 0x24cc4ce415580aa 0x75c07b83bd1476) (w 0x1cc03a80530126 0x205c02a805700e2 0x2620e6c0cf02aa 0xabc1f4868f032a)) (q (w 0x1fcc2fb809303ee 0x26649e837900fe 0x115c2908363100d 0x1b2c30384e90ad6) (w 0x26431e865d04be 0x7cc0fb81551256 0x1c0c0e684f11016 0x1cc03a8053019e))) (q (q (w 0x75c02a805700e2 0x244049807f0fe6 0x3a40ce87ee80a7 0xc3c15987f7071a) (w 0x1fec02983a50612 0x33c15781550006 0x1fc3f981d70136 0x11a403740038126)) (q (w 0x91411e81330252 0x2c742b482f880a7 0x7e45d2833911fa 0xe44814055858a) (w 0x16e458e4057806e 0x1ce26d8ab880e3 0xb543e583311515 0x1fe19a8a8a80eb)))))) (q (q (q (q (q (w 0x1f0c03f89110f95 0xb2203ac55f00ea 0x157c02b87df007e 0x1f8a03ac0750f8e) (w 0x9a43ed8a0d1562 0x1f4c03a87cb056a 0x1d6354855f1302 0x3043e181890209)) (q (w 0x153c57b801d0b3a 0x102c26e856b0fb6 0x10fc28885130996 0xcc01a80390882) (w 0xccc4e1407f8fae 0x1f6c37b801d0f86 0x13742b5875d070a 0x144c24084cd0d2e))) (q (q (w 0xe4220843f0a22 0x1dc01980350efe 0x1f2c00180750fce 0x763eb807f0d5a) (w 0x143e9802d0081 0x1d43f380570fbe 0x1060bc859e805b 0x62406089ab1595)) (q (w 0x144c08581090ad6 0xd0c3e180730822 0xe401687cb0322 0x7428b8033006a) (w 0x1acc3708a6c805b 0x42434984dd028e 0xd43bf8ab90216 0xc03a87e70066)))) (q (q (q (w 0xcc01b8213037e 0x71a01ac02d0f8e 0x1f9c01a87c30dfe 0x2a2c3e5801d00ea) (w 0x267a01cc02d0f8e 0x1f7c05285f50ca6 0x7403a87e700ae 0x3641a282fa80e7)) (q (w 0xe401a86a50f86 0x1ab40da829b00e6 0x2a2c3e58213042a 0xb43e380370066) (w 0x229c03888ae805b 0x17e402582d103f2 0xccc3e387cf0f86 0x1f7c3e58331064e))) (q (q (w 0xb4190801d00ae 0x10642ae81588067 0x146c06c8115171a 0xd601982c5003a) (w 0xde4100893d0fc5 0x7e402a808b0866 0xcd43e385f905fe 0x1f7c16280350f86)) (q (w 0x7403a87e700ae 0xcc356802d0642 0x1f1c0c887c2806b 0xd43e7832b065a) (w 0x7600e802d0066 0xf9a016c19b0b01 0xce44383ed07a6 0x2b1a01ac0d90631))))) (q (q (q (q (w 0x15bc4fa4037910e 0x1a7c28d80348073 0x215a01ac2a50d4a 0xbac0194055960a) (w 0xdc0b881170fca 0xce0cd82a5068a 0x2b1c5cd80fd0175 0x2f7c0be83990306)) (q (w 0xd40cd86ad01b2 0x2f7c4d58b8c806f 0xd40cd851d006e 0xd601a8bde806f) (w 0x15e18d85b3062d 0x100a009c0130d65 0x131c2c44071871a 0x1d600181e680e7))) (q (q (w 0x24c203bc0031469 0xc37b407f8006 0x24600186f88117 0x1bb2049c0030df9) (w 0xc03d40998006 0xc377407b803a 0x74380409b803a 0xc25440bb8006)) (q (w 0xc44640cf803a 0x7444c40fd803a 0x45e00e86e8820b 0x220aac01d0dc9) (w 0xc5364009803a 0xc00e8a2882f3 0x740018a7c82fb 0x64600e86e68307)))) (q (q (q (w 0x29120e3c0031599 0x7403141cd8006 0x7452340638006 0x7429941e78006) (w 0x74001816a83e7 0x740018b3482d7 0x7400180668403 0x84e00e8ada80cf)) (q (w 0x856001801d16f5 0x996001801d0ab1 0x2aca134c01d06cd 0xc52042818006) (w 0xad600e87788517 0x22b2164c0030e2d 0xc00742d18006 0xc072400f803a))) (q (q (w 0xc00e8a9a81cb 0xc00e81bc85ab 0x740018020837b 0x1a600180688043) (w 0x8be00e8003045d 0x3be00e800301dd 0xb7e001801d0b09 0xbae00e80030e89)) (q (w 0x7600e800301c5 0xc3a001c0030905 0x1442071c0e90652 0xec415e82bf038e) (w 0xca4071830d0766 0x1ba071c1e101d2 0xc14288423b8476 0xc1605286b28607))))))) (q (q (q (q (q (q (w 0x954186c15102f1 0xc460e48122861f 0xc6616382c51801 0x8ae115822d0039) (w 0x332116c7110121 0x20c27e40cd8d4a 0xc8e1a38bbc8637 0x15a08ac2c50229)) (q (w 0x6a60d48057859e 0x42c05d81470555 0xb3e0a7847c8557 0x7a2192c6970605) (w 0x19aa194c0cf0e56 0xad403f4339858e 0x8f41128bfc8677 0x42112c06d055a))) (q (q (w 0x1a3426984d70472 0x30e06188728473 0xd1e21984d108a5 0x185a1a9c715019d) (w 0x81e103821b0cb2 0xc5210dc33112a1 0xadc15c85cb0012 0xd1454a40098d2a)) (q (w 0x660ab8018862b 0x172a0abc28d035d 0x4cc1b840498092 0x64c07a81188267) (w 0x46657381bc81eb 0x280203ac4e100e9 0x18e446a4193855e 0x134c17a8168835f)))) (q (q (q (w 0x420dec33709ae 0x167c156819500f2 0x145c5e782230242 0x17c222407989b2) (w 0xf141e3801107ae 0x208c3c6885e8243 0x66447d849a851b 0x9e45c6870b02ee)) (q (w 0x20f21acc4d309ae 0x171a1adc835016e 0x1994508435d881a 0x3a1b1c0b70956) (w 0x21542d28427023a 0xd8c2b5856d1022 0x214405b8853024a 0xd8c28c881e86c7))) (q (q (w 0x47419443638a2e 0xb2c08ec5a51206 0x22f43328855084e 0x12ac40f8853024a) (w 0x21443328855016e 0xb2e28c83630a2e 0x5c4337867102bd 0x214446d885502bf)) (q (w 0x9920b8c2cb10ae 0x3c19441038206 0x109c2ed8699034a 0x12cc03d87750ca2) (w 0xd8c138805a86c7 0x5c431e81250b4e 0x214428c881f0956 0x214c16588570d8e))))) (q (q (q (q (w 0x97a02dc517016e 0xf943858a9f02ee 0x1ab418d4171855e 0xaf41844271827a) (w 0xabc4ac42cb833e 0xd8e002885e8637 0xb762e482dd0d69 0x1442f83b70bd5)) (q (w 0xcc441a83331046 0xd96422832710a6 0xd9e2d2842b05bd 0x25a06ac63d01a9) (w 0x208c41a85190066 0x13cc429832d0656 0x1c2c01a80508657 0x146404a8967171a))) (q (q (w 0x4f400a40358336 0xbdc17a81c905de 0x21c15786ad07ca 0x23ac1384015858a) (w 0x9fc0e4c6ad027a 0x11642cb801507b2 0xb14043855d037a 0x1a343178874802b)) (q (w 0xabc04380d50102 0x214c41a82c5037a 0xd4411832d066a 0x1ab4190832b10f2) (w 0xe64191427f86ca 0x36404b86a51736 0x56420c805085df 0x66c06c851912ce)))) (q (q (q (w 0x5661cc8b5d171a 0x30140d4c1a90391 0xb3c0bc43238d5a 0x284c35a86b704a6) (w 0xc8c28b8869008a 0x9fc3d38c05036a 0x11e45ae86ad066e 0x8340c542cf9046)) (q (w 0x39c35b814b0a96 0x21a4022810d0212 0x252073c27f0a2e 0x9fc022810d0312) (w 0x2812106c47901ce 0x11542cb80570bca 0x21a420c84d51502 0x72400d8337041a))) (q (q (w 0x208c16780c101ce 0xe645ae837908f2 0x20d40ac804d171a 0xcdc0d44159866e) (w 0x26439141a98aba 0x43412881650316 0x11450981090292 0x6a428b80e710d2)) (q (w 0x208c13f87a708f2 0x11bc30d40e7836a 0x42406f831d05ea 0x2e7c2dd81d70213) (w 0x2c144348875008a 0x43619b827f0a2e 0x75c43a85bb0211 0x9fc0228b9f160a)))))) (q (q (q (q (q (w 0x20140b44109866e 0x10540de868d089e 0x98c086810910d2 0x1bc041826b1032) (w 0x3040da80e7101a 0x93417b8823009a 0x1ab441a815914aa 0x39e19b82c51436)) (q (w 0x5e2084c75710ed 0x227a086c2550dc2 0x66416b41598332 0xa040df8b0482cb) (w 0x1bc44f847910ea 0x1ad42a2815102ca 0xb643d3861f0d66 0xabc41a82ad0212))) (q (q (w 0x21cc14c80e282cb 0x1e9c0b286870bea 0x208c26c82af106a 0xc0401b828d069a) (w 0x192071c10904fe 0x2e84163838d0182 0x284c074828d036a 0xd1401a406581fe)) (q (w 0x21a40328823006b 0xa6c157883501c6 0x2e344ea86b481c7 0x944509416586f2) (w 0xa0443488350317 0x21cc24385f50bee 0x5443d388b50b9a 0x38461180b28353)))) (q (q (q (w 0x1c6408286ad024e 0x1a4c34a85ab0b52 0xa041c486e10e7a 0x1e9c0d481b504aa) (w 0x21d2059c15105b2 0x1ad2070c8731462 0x1a3430f86b30166 0xb1c1a688230d1e)) (q (w 0x4240b2819d051a 0xa0412a818a8167 0x1acc35a848702a2 0x6243f4810a824f) (w 0x49c30f823906da 0xd6441a804514a6 0x132c26c8869009e 0x208c146834d0166))) (q (q (w 0x1e9c0718165033a 0xc04084827f05b2 0x94c13440b3931e 0x1960228aaf00ca) (w 0x38624e825f01c1 0x3840ca85170b3d 0x263c032886909b2 0x1b341d886cb0ad6)) (q (w 0x352032c0b30c7a 0xd141f340d58686 0x38403281951046 0x1b341d280d5106a) (w 0x224442f838d0212 0xf92032c0b30c7a 0x251a071c2af0686 0x3843598195021e))))) (q (q (q (q (w 0x20d4365856b00ca 0x224442f838d01c6 0x2cc31e86cd074a 0x39c42940658212) (w 0x21d2059c10900ca 0xe940cc8af1113e 0x17dc071870b10e6 0x354346868f02ca)) (q (w 0x214c0de80b3055e 0x21e2032c10900ca 0x2c12059c06505e6 0x21d4182893d061e) (w 0x2cc06ac94d0f4e 0x3b443481090b4a 0x21ca059c06510f2 0x19443c80b302be))) (q (q (w 0xf1415386788167 0x135c0088b8d0dba 0x169c06a40e189a6 0x1a3c2fa886901ab) (w 0x199443a865b0212 0x19443c80bd01c2 0x16742a2801281cf 0xa9c111816707be)) (q (w 0x196c05e80e101ce 0x19443c81090cca 0xef4510885e8027 0x2fb443a40e7874a) (w 0x49e36d8c110c7a 0x67441187e9137d 0x88c33182a702ca 0x78407381270ad6)))) (q (q (q (w 0x2cc41a801310e6 0x19443c84f310a6 0x1672009c10904fe 0x19615683df16ba) (w 0x15ac11186cf10f1 0x19614483a500ca 0xeec43b8a9d10bd 0x1a0c41a8011167e)) (q (w 0x211415784d30d0a 0x19603282890026 0x1fa2059c3b907e5 0x214c2ce809f0336) (w 0x1ea436783b70ad6 0x1a3430f86b30a8a 0x1941d28013108a 0x5bc43c87b910ee))) (q (q (w 0x134c059836280cb 0x21143dc887700ca 0x6641b040658026 0x27e1cf81fb07ca) (w 0x4423287bf0159 0x14e121823d00a6 0x6bc36183690f91 0x1b1434282a0815b)) (q (w 0x26ea073c4d7167e 0x2b407387c90d06 0x16741f0868c815b 0xe7c2b184d70c6e) (w 0x299441a40ad815a 0x135c31b868d055e 0xde41c9839f10be 0x20d2084c013108a)))))))) (q (q (q (q (q (q (q (w 0x169c1f482af15d2 0x18b43e488750332 0x21140d786c30c3e 0x49e08480650026) (w 0x39c2c7868307d1 0x1940568109024e 0xe144e78178815b 0x217c5be84790382)) (q (w 0xabc41a86b7153a 0x4c42287a70d1a 0xde4056887704fe 0x2b435a887681cf) (w 0x39e1bc80e70c3e 0x39c26b8b7d06c5 0x2b443b8013108a 0x1b6c4d9816681cf))) (q (q (w 0xdb40ac868c8213 0x1a8c18b4127854e 0x119422588f910a6 0xf8c037820501fa) (w 0x28e409584a30116 0x227c00889ed0d1a 0x66c0cc81951046 0x19400988450f4e)) (q (w 0x21dc4d084d904fe 0x2e418f412b815a 0x11b402986150b76 0x21cc0f08853059a) (w 0x75434389150bea 0xc3435940b983ae 0x83c05c861f14ea 0x49c09583e90536)))) (q (q (q (w 0x21e413a8425070a 0x217c43a81d50212 0x20d40e080050efa 0x21143d384d91342) (w 0x21dc13f80650026 0xc3205cc0e7015a 0xabc41a8109884a 0x1ad4359819907d2)) (q (w 0xe143d3861f113e 0x194056887701ce 0x17ca093c013108a 0x14c1b881d3080a) (w 0x83c2da81d70c2a 0xabc41a85fd0382 0x754343868d0536 0x784061412b922a))) (q (q (w 0x704107885302ae 0x1a14094883508da 0x44037829b055e 0x8f426984d70472) (w 0x49c48a812b0486 0x1442f80e704fe 0x2b443b80650172 0x21d2032c013108a)) (q (w 0x21a403280c381aa 0x19605688770172 0x30a056c2b30fb9 0x18f437a88730ca6) (w 0x275c36240b980ca 0x230452688348187 0xde41c984d710be 0x21142af86c30d8a))))) (q (q (q (q (w 0x2e605c88770026 0x20d441183c105cd 0xc9c198833310a6 0x4c422825f0172) (w 0x250403240b980ca 0x2e605c88730b4a 0xb5c55d819500e5 0x2e4434806500f2)) (q (w 0x1acc11280a480e7 0x1442f8b5d071e 0x21a40888013108a 0x15143dc88770172) (w 0x1e6371807380e6 0xa5c0c284c70021 0x15940cc83e90b3a 0x19dc31b87c9073e))) (q (q (w 0x226c03240b98cea 0x21e4331822281ab 0x356032856b01aa 0x21cc01788c90619) (w 0x227c12f88750d6a 0x3542ce8369032a 0x2e443b80790a8a 0x1e9c039861f0cea)) (q (w 0x4e0328013108a 0xb340ee801906ed 0x1ab419782708033 0x12145564065827a) (w 0x2ec45c826480e7 0xbe41a181ce80f3 0x2e61c682c705fa 0x176206ac2b9022d)))) (q (q (q (w 0x39e0f481a3000e 0x49e0e382b9082d 0x1ba094c5bd1029 0x123c280412b9396) (w 0x5665be891482af 0xa520b2c1ab04b9 0x2dc009416785da 0x62e04d877682df)) (q (w 0x14e30b80530c29 0x2122099c1d30265 0x25fc304883915d2 0x2da414880188347) (w 0xf3416680b70f2a 0x662538089011a 0x13a05bc4270605 0x73a0d4c2210692))) (q (q (w 0x1bc0688bc10b16 0x101c35180f281a3 0x3ce2fb83411202 0x3c4324864b06a5) (w 0x4a078c4271556 0x14fc00941ab8a86 0x72629d8012835f 0x29aa079c25f01e5)) (q (w 0x145c54041cf8b6a 0x7ee19b829c83bb 0xd1a038c2c700e1 0x16400e42058bea) (w 0x83619a891a803b 0xca015c5170055 0x1641154033858a 0x561a1801480b3)))))) (q (q (q (q (q (w 0x342110c6ad0b61 0xd0c0b840d1854a 0x2b619380ac82e3 0xa1a000c00100d1) (w 0x139c0094069858a 0x2160428012844b 0x4a115c46b0025 0x118c009425d88e6)) (q (w 0x9a6238801284c7 0x4a135c54f0025 0x155400942718aa2 0xa1e2bd801284ff) (w 0x4a144c57f0025 0x4dc009428d88ce 0x4c60988012826f 0x4a09cc1390025))) (q (q (w 0x14f40094135826a 0x4e2a080128523 0x5a14ac51f08e9 0x147c2c440178a3e) (w 0x14e09480528533 0xc92077c42701dd 0x17dc0b8429b8d2a 0x615b800082e3)) (q (w 0x722034c33700d1 0x14414429d84d6 0x93e16c8333049e 0xa861908aeb0a61) (w 0xa82166ca63152d 0xb3e51183c50546 0xb360b782f30599 0x3ae16680eb1305)))) (q (q (q (w 0x288a166c51d1641 0x3aa173c5310bd6 0xe6c41440eb89e6 0x7244fd801285db) (w 0x2240b2840285ef 0x124c33f81648607 0x10ac0f180e682cb 0x39e2d684f112ae)) (q (w 0x6a615781a9074d 0xa420f1c3a50bd5 0x4dc14483710d4a 0x134c143859c861f) (w 0xc7e0ca825e862f 0xc8e138827f00dd 0xc96008825f1519 0xdc2195c1390521))) (q (q (w 0x64432432f8166 0xcc4089434190b2 0xea4461434785b2 0xc84511804b0336) (w 0x102416643498a3a 0x12c28e88c30336 0xb362988a230642 0xaa40ae8b7d0745)) (q (w 0x135404f82a107ce 0x1474166811b0692 0x288c02583210336 0x1d4c344404b8a62) (w 0x614604839500be 0x4041d28011017a 0x14c451182e7055e 0x22404689d2813f))))) (q (q (q (q (w 0x87c5b581ad0542 0xc8404f82a303ee 0x27e298819b1446 0x4040598005109d) (w 0x14c442c830b0336 0x2f651182af107e 0x2f41cf89410931 0x12c3088a23055e)) (q (w 0x12e04f88550b4a 0x2c26981210b39 0x14c40cd82cf0446 0x304c24880c28017) (w 0x1f242af84d70da6 0x27e1cf83a10726 0x25cc5f2856b0729 0x2c604809f10b2))) (q (q (w 0x17dc42a830b0336 0x14c451183790096 0xc6c511400b907e 0x2e29883210016) (w 0x12e13482870391 0x72204fc323010a 0x9a430a40bd84c6 0x32c12e80128187)) (q (w 0x4c42268161010a 0x40606084b08197 0x4860088241039d 0x166a0aec4230a25) (w 0x1b3c4f3856b04d6 0x66c28c82e7074a 0xc9c075884d0a62 0x199c061400b8016)))) (q (q (q (w 0x2df409940c38b6a 0x97411580b30022 0x16d4094861504d2 0x9a40594161801a) (w 0x7240bf8120830b 0x30c1158b590026 0x9742dd86148243 0x5fc3ea813882ff)) (q (w 0x14c44941398262 0x6b6115861a80a7 0x1ab43528b850279 0x16f42dd81b2839f) (w 0x13a0d9c6ad0d46 0x87610e821f0bf6 0x182c304864508b5 0x18c40db83ec843f))) (q (q (w 0x9c41918b8d055a 0x6641ef88dc836f 0x22cc03582948483 0x1672035c01b0faa) (w 0x54c1c884bf158a 0x74c3ea88b3048a 0x7220a9c4d30036 0x2643b3426384d2)) (q (w 0x1a5c1ab852c852b 0xa8e0ff80568543 0xaa601683d10b5d 0x2541568ad50929) (w 0x66c2d7851907f2 0x146404a42cd876e 0x15dc0ae40958336 0x3340f8805682bb))))))) (q (q (q (q (q (q (w 0x88417e4057827a 0xaec55840cd93de 0x216c433888303e3 0x4e409b849c859f) (w 0xb9e11580130273 0x352185c0c10435 0x21419540d5856e 0x62e0c5864c856f)) (q (w 0x42099c2450265 0x354170431b8512 0x6960d281e8864f 0x7a609b82890521) (w 0x210a195c7dd0429 0xd26423874f0c6a 0x1e5a1a9c74f0d7d 0x9c011802515ca))) (q (q (w 0x18940df85c88047 0x161c08940258b4e 0x6460c885c6804f 0x4205fc0fb017d) (w 0x3ee1318291026e 0x5ba09bc12505d5 0x145c22a41bf952e 0xd8605983e886af)) (q (w 0xd8e0ca83c107d5 0xd9600884d30d19 0x103c1be822d00c1 0x942e5896d05ca) (w 0xf9a030c1c10b4e 0x8b60598011032a 0xda615785f71241 0xabc19e836301e5)))) (q (q (q (w 0xd861c8836081e7 0x34c3fa80851141 0x216061817f086e 0x34e0568447105d) (w 0x18f424e818d0259 0xabc4d0861f113e 0x7d41b2412d8222 0xcf41b1821d093a)) (q (w 0x227c09c418d855e 0xcc44f641f58262 0x144408e82c90382 0xacc15c81c705be) (w 0xe1434c8ab70a0e 0x1452164c0a10856 0xb7c0b5810507ee 0x15bc0b189e700fe))) (q (q (w 0x2841c2802f000a 0x15e4055416b956e 0x1bc419980468157 0x2ec13280770282) (w 0x240c34b80ab05be 0x109c16484df09c2 0x11e050842b070a 0x141c05882830315)) (q (w 0x1de26e89e70d7e 0xf41448135030d 0x10dc3fa8325032a 0x2140bf80c30dd6) (w 0x194c5a1884300ee 0x187c05286210b6a 0xf63dc884b0b9e 0x267c058c2a70021))))) (q (q (q (q (w 0xff4026825f040a 0x4d62fa8517005a 0x94322817d0501 0x9603b89e70d7e) (w 0x5443cb884b0a8e 0x17220a0c7b91086 0x294a086c151021a 0x54412a85c30006)) (q (w 0xc5c07a80108007 0xcfc0cd8519098a 0x103c1288178830f 0x207400185cd1426) (w 0x1440a0810d030e 0x15140a881351086 0x173c01e86b30d6a 0x1ee441687971096))) (q (q (w 0x1afa001c0f3109a 0x1dc421403d80ce 0x194c30f85cf1686 0x213442580a50c42) (w 0x9442141418f72 0x15142a38549026a 0x173c0a086b30d6a 0x20b442687971096)) (q (w 0x114419540258f72 0x21044c181418756 0x294310865302c2 0x20fc42585cf0c3e) (w 0x6641b642058f72 0xc3c44f809f0022 0x21040b089fd03aa 0x194c10a83a50756)))) (q (q (q (w 0x298c2d384510fba 0x173c08685a30d2a 0xde435985450f2e 0x8143dc884b0d6a) (w 0x94001883f109a 0x2943298a9e804b 0x17dc425809f8c3e 0x7aa0eac7b9004a)) (q (w 0xeac58787dd0596 0x22c14087290576 0x134c0cc83608507 0x194c178868f00de) (w 0x29dc58288411092 0x1ad4141824b04aa 0x173c35985470a92 0xa0e3dc87971096))) (q (q (w 0xb2616b831f1341 0x213415781d50505 0x17dc1048003107e 0xe944dd41d5804a) (w 0xbc410a820300de 0x169c22887dd0ca6 0x4342d1869514c6 0xde435987970b9e)) (q (w 0x8143dc884b0d6a 0x7542fb82af107e 0xe0128003109a 0xba2012c2950a99) (w 0xc9a0eac14f02a2 0x1534012876504b2 0x151409a886f15ce 0x8c3dc81d50916)))))) (q (q (q (q (q (w 0xd5a012c7b909ea 0x1a620eac5f509b2 0x11406a80e500c2 0x10c0ea886f15ce) (w 0x1cec2e58ab50816 0xa2c04980910b4e 0x15bc29540618f72 0x11fc2e586930407)) (q (w 0x136408f42058912 0xfe208fc5f5026a 0x30406288290a32 0x15bc29640c58f72) (w 0xba417281430d2e 0x189403b4143818a 0x21bc028814300c2 0x187c2e78205023e))) (q (q (w 0x13d401287b91076 0x20ca012c7b90046 0x8162e7814380ee 0x42d58a130091) (w 0xa7c10781ed000e 0x812003c1c104ea 0x1d340038049823e 0x24c048872d0e76)) (q (w 0x58c31086290c4e 0xc2e78023004a 0x1da012c3010c3e 0x47c030886f0c46) (w 0x96441d861f0b9e 0x21644898567029a 0x1ee401184f50f72 0x7cc2b9820083db)))) (q (q (q (w 0x112c0ec86b101fa 0x704003820f0ace 0x1d34396808b0c42 0x24c39d829f0122) (w 0x76631481630c4e 0x7b431080d30092 0xc2e780250046 0x9f411840258c3e)) (q (w 0x29c1bd835f0d9a 0x1cd43a081050716 0x5343d9809300fe 0x1dc43740498f72) (w 0x10c3dc85cf03aa 0x1ee441d8251042e 0x121c23d820281a7 0x20ec069804883ab))) (q (q (w 0x86c53a81d50f72 0x169c2d585a90816 0x8cc2e686930d2a 0x94001883b09ea) (w 0x69c36540498f72 0x244c07e80a70ae6 0x9d434982130896 0x22c0e08ae9000e)) (q (w 0x24c39d872d00fe 0x151c1c280910e9a 0x1e3598549147e 0x1c2e781350285) (w 0x1acc2a28a3f05aa 0xc01280490b9e 0x7cc358816c804b 0x354000821b05c2))))) (q (q (q (q (w 0x2a740e08ae7008a 0x58c04c871d0122 0x21c2000c425070a 0x70455a8001023e) (w 0x1edc0b180930e76 0x185422b8425070a 0x220c2da86530c3e 0x1ee4442883d0efa)) (q (w 0x86c080882a8003 0x1a542a2840b008a 0x1acc2e688a9156a 0x1cec3a6800115d2) (w 0xe1421280930122 0x1edc41e81c102c6 0x1ee40018025110a 0x43c44888648003))) (q (q (w 0x2a7c348863d04be 0x963dc82af0bee 0xb244378ab100ed 0x2a5a024c7b90b9e) (w 0x1245ae863103a2 0xc3dc82b3004a 0x1ee400080f310b2 0x24e2fb809e8093)) (q (w 0x23c428380310315 0x26626e856f0d7e 0x8c16a809f8b9e 0x2212024c0490006) (w 0x63c44187b705aa 0x402487b90006 0x254c02281488003 0x9ac0c380c51052)))) (q (q (q (w 0x53448940498f72 0x1ee402488590ace 0x94c03980608093 0xdb443240619426) (w 0x159c4fa801106f2 0xc5c42c856b0512 0x9ac0cd8187072a 0x94404840738f72)) (q (w 0x264c53a8117081e 0x284c55f8061033e 0x124039882905da 0x20ec27a886f15ce) (w 0x8c135813500a2 0x5e437140498f72 0x109432989cf02c2 0x20cc436885d0382))) (q (q (w 0x1861c2800505aa 0x21428089830615 0x58455080291062 0x2942da86530c2a) (w 0x8b2039c2250c3e 0x32c1b6846d0696 0x1bc0cc8131062e 0x8d4418865313fa)) (q (w 0x168c23c840f084a 0x1ad40868379061a 0xe14002802300c2 0x12400280730d66) (w 0x4001826b026a 0x1acc1c2830c8047 0x78c18440498d6a 0x1863dc88590d72))))))))) (q (q (q (q (q (q (q (q (w 0x55403d857714cd 0x1ca43968ae705ca 0x67c0d481eb036a 0x8242e7806103ae) (w 0x216415985f70f66 0x2b422587b910de 0xb2442c80250c3e 0x963dc826b01e6)) (q (w 0x3f4175890b0321 0x28fc28388f1042a 0x215c2b580fa80c3 0x184056803108ee) (w 0x6d40d481d703ee 0xc3434984870b9a 0xe1435a82d5021a 0x173c3598005147e))) (q (q (w 0x9ac16485f7044a 0xc01280f30126 0xada011c0230002 0x5fc00681290636) (w 0x1aca006c6530186 0x187c41e86b50212 0x219c441800d031e 0x9ac00282d5070a)) (q (w 0x1edc44280010006 0x2992000c7b90046 0xacc1a0400386fa 0x13743dc8699144e) (w 0x60af8000801b 0x1a3c12f81950081 0x47c5ae826d04ce 0x145c2fa84d9026a)))) (q (q (q (w 0x5cc1bd82ea8047 0x300c36586cd12b6 0x1694442842b0142 0xa2a012c7b910fa) (w 0x1ee43d980031492 0x89413582628007 0x113c4de8439140a 0x2402683ef07e2)) (q (w 0x1ecc21d85170552 0x1ee415988590816 0x21bc28a81188063 0x232c3d980310892) (w 0x21f42d2842b1076 0x21641db87b90d2e 0x21943d980e50566 0x232c24485ff0006))) (q (q (w 0x212c41d887d09ea 0x212c11980250f72 0x21f42d288851076 0x22001c7b90002) (w 0x262d286350cf6 0x2d7417a863103dd 0x963a4802d0552 0x181c3668351045d)) (q (w 0x76c59287c10d6a 0x267436581a303be 0x211c424882d1662 0xc60528001109a) (w 0x2ba43c982d51071 0x401880a512fe 0x117c1ff40318006 0x3f44de875902aa))))) (q (q (q (q (w 0xb0c28381c70136 0x60c47140418d2e 0x138413581551576 0xaa2030c4dd09be) (w 0x1ad2039c749168a 0x10416f85c50706 0x1a64039881d127e 0x284017879700c2)) (q (w 0x2ac10582648083 0x10442184271206 0x10ac0508a790372 0x2d1a020c03b107e) (w 0x10744de81e704d6 0x1cc40e804d089e 0xec41f87970a2e 0x61c40e4061905a))) (q (q (w 0x1f4055826b001e 0x1840288843084e 0x28402088cb0816 0x20b401d883f0856) (w 0x213436080310bfe 0xee0018001108e 0x42020c13713cd 0x2aec16b82870842)) (q (w 0x186112826b03d2 0xaa417581251039 0x71a039c3a50602 0x9244c782bf057a) (w 0x137434c8073107e 0x21043cb806113ce 0xb34007881c80e7 0x3bc213883f0156)))) (q (q (q (w 0x1e5c03980511086 0x284420842b105a 0x1b04423803b109a 0x1a01dc0310002) (w 0x284c063400783b2 0x5fc14f821b0146 0x1ce438880d50252 0x12404580910c3e)) (q (w 0x12744358ae7139e 0x89413581e900c2 0x7042128275000e 0xe14002883710c2) (w 0x1a6415c816a800f 0x13e2024c5a509ba 0x89428b80610052 0x11c42e407384d6))) (q (q (w 0xa1c058407b8b4a 0x4e424e82910d12 0x1cc2fe807b03d2 0x14024822504d6) (w 0x102c4af861f121a 0x169421581c11196 0x20ca039c90d000e 0x20c40248061008e)) (q (w 0x1c2d2842b00e6 0x2c2003c90d000a 0x1274343868909a6 0xec0008006808f) (w 0x193a003c0030062 0x1fc004876f117a 0xe1426e81630d32 0x7042d28273084a)))))) (q (q (q (q (q (w 0x7a42fe80468013 0x24112826b00c2 0x14433890d0bfe 0x21fc41e895f0c3e) (w 0xc40018001000e 0x39c09340038076 0x10ac067872b0d7e 0x1b340b981cd0e1e)) (q (w 0x300c44082e30d96 0x1ee443e88850f66 0x18f44d08b00800f 0x1ee42b786bf09ba) (w 0x26841fe849c8013 0x1b2404e40318a2e 0x2dcc315403b9432 0x6ec0cf85cb0912))) (q (q (w 0x1cac01d8329034a 0x26c06780790eda 0x112443789790156 0x2413580310f62) (w 0x169421580a10412 0x1c3dc85ff10fa 0x21f42d288850142 0x212c00187b90412)) (q (w 0x21ea003c7b90002 0x43d5884705aa 0x1241a94009800e 0xb54441403b8856) (w 0x954186803b109a 0x243445a86e10d6a 0x44bf80090d66 0x2df2004c007014a)))) (q (q (q (w 0x21aa01dc193012a 0xc2ff812d00ee 0x1c000887f0012 0xa1c115826e80c3) (w 0x1ce14880131676 0x1de0f481f5093a 0x184430822504d6 0x1c0008847000a)) (q (w 0x1860048003055e 0xbc16f817d0e5d 0x1e653b85a50856 0x1e603c83830f39) (w 0x216096807d1085 0x8e426b824302b1 0x124042408b8d1a 0xf92024c5a50856))) (q (q (w 0x21619e82f501ba 0x21441f8075016d 0x103426b84d300de 0x133444f843d0d1a) (w 0x9943ad813f0086 0x18f40eb80bb06ce 0x109c37a89030156 0xbc09682af1086)) (q (w 0x1694183842b0142 0x1403b807a8087 0x124112826b0086 0x1c000812d121a) (w 0x1840048003055e 0x21c424e89a08087 0x47419e842706c6 0x22fc09282b310b6))))) (q (q (q (q (w 0x82426e8699156e 0xec41585a5055e 0xc003800510ce 0x10c42680610012) (w 0x7d431e80728077 0x1443386f503d2 0x894135803110e2 0x184021884d0076)) (q (w 0x1c00182af0012 0xb54179887a8007 0x1e3dc887d0f56 0x1c2d2800d02dd) (w 0x26001800101d6 0x20c400c80a9105d 0x16940b7800512be 0x3617980a5000e))) (q (q (w 0xd7442e801910a1 0xac42a4807f020a 0xacc15c82db0d76 0x70c17980a502de) (w 0x22d45928a970376 0x16940b78005121a 0x3b417980a5000e 0x40758009001a)) (q (w 0x142448140018006 0x9c431782e68007 0x97413f8012800b 0xdc411e81d300de) (w 0x140fa8b7d04b6 0x1c0c28012800f 0xc2003c22503ea 0xa72004c111170e)))) (q (q (q (w 0x1ee4432400d844a 0xc63dc883a8027 0x221201dc7b910dd 0x1ee443e40438f72) (w 0x1863dc88288093 0x2162039c7b91095 0x1ee444040758f72 0x1ee3dc87b280ef)) (q (w 0x3002042c7b9159d 0x1ee45ff40938f72 0x28e3dc8c02813b 0xb4a053c7b903a1) (w 0x1ee411b40a98f72 0x7e3dc801e815b 0x93a058c7b90631 0x252c05d40b78f72))) (q (q (w 0x7745aa406780ce 0x28140cc849d009a 0x136416b83fd005a 0x258a05dc5171576) (w 0x3e45b540c3876e 0x87418e83e506c6 0xabc19e82f50b5e 0x227c4c680ba818b)) (q (w 0x66402682990986 0xb5c1fe802d1576 0x4aa05dc51709b2 0x74c19740c793fa) (w 0x7d40d5825d04d2 0xc5c17a83ea8197 0x28c46d807681a7 0x209a06ac0490076))))))) (q (q (q (q (q (q (w 0x217206ec86d1742 0xea072c86100fa 0x3ae02480e780fa 0x1140ef8aa50bb9) (w 0x3ac021400f801e 0x3e213800e81db 0x1a32077c0ab01e1 0x14643f285a100be)) (q (w 0x64c0cd82f509a6 0xabc000800b0bd6 0x187c24e808a81e3 0xb5416e83b7104e) (w 0xd1c1578363016e 0xccc3c780610642 0xd1c078800b0b4a 0xd1c07888250002))) (q (q (w 0xa12045c0010666 0x210c01680250a8a 0x1cc005830101de 0x211c00080ff109a) (w 0x9ac1ca40258116 0x2134012856b0ade 0x40c4c840258116 0x2442184270156)) (q (w 0xb600089751092 0x11c0c682190189 0x4fc1a4889f0096 0x89413582df1576) (w 0xb42b5856f0af2 0x1b0418380a10856 0x213403988470f2e 0xabc1b1808b103a)))) (q (q (q (w 0xc84012800b004e 0x13cc00540258002 0x2562012c0250002 0xab451c85a100be) (w 0x97c008806f09a6 0x14408d80f501ae 0x13140118519012a 0x9407983210336)) (q (w 0x44c2c380010016 0x94000800b01e6 0x2e2bc8a3c8003 0x2742012c3af0e5d) (w 0xb640004027871e 0x1c2418a821c805b 0x27c4152820704ba 0x6cc15786ad0d4e))) (q (q (w 0x1ad202fc0010686 0x169418386b3061a 0xcdc1b1813a80e7 0x4ea045c001037a) (w 0xabc1ac81b70ac2 0x25600080a50686 0xbdc2058a9905f5 0xbd40b4822b0942)) (q (w 0x104112826b0096 0x286c44f80351042 0xa419b82c50602 0x2842158001037a) (w 0xa42d2808110c6 0xcdc162886110ce 0x15ac13140298002 0x1061d282f50d9e))))) (q (q (q (q (w 0x8ac00882890019 0xcdc0458169054e 0x294112826b0096 0x89413580410002) (w 0x1e40178073014a 0xbea014c029121a 0x9c411582f704ae 0x5a400082250d5a)) (q (w 0xcdc1628a1b113e 0x894135804b05ea 0x20444180418002 0x416283370d5a) (w 0x2ec00788708157 0xabc156883d16ba 0x3e00080351056 0x22f400783630341))) (q (q (w 0xd444f882b024a 0xcdc1628a1b037a 0x20444180ab0002 0xa419b82c50d5a) (w 0x10443d400f8002 0x1ab419b82c50102 0x20404c40298002 0x1ab419b82c50103)) (q (w 0x3c43f80290002 0xa628b8014801f 0x196000851700c9 0x107c364829b05a1) (w 0x21741aa823f084e 0x6240608ae08133 0x26428b82d709fa 0x1ab44278821143e)))) (q (q (q (w 0x29a204cc0011856 0x8342ed811d034a 0x265440f8851084e 0x1adc0a781450296) (w 0xb7c06783830e56 0x2944f880650016 0x284215809900e6 0x1694017890d060e)) (q (w 0x9ac61586ad001e 0x2092017c001044a 0xbc430885509d6 0x3c112826b1856) (w 0x25bc410402f8002 0x1e442780350ade 0x4007802f121a 0x218401c885480e7))) (q (q (w 0xbe007802f00e6 0xde435b814504f5 0x294313805f00fe 0x71445a8b050c3e) (w 0xad408b87250e66 0x137426f800303ca 0x20f418384db09c2 0x169415d85570d32)) (q (w 0x21fc3db886710b6 0xe016800f005e 0x28c06a8b470d95 0xc021826b0082) (w 0xa842a280ba801f 0x145c34c80a3002a 0x13742b789e70d7e 0x10c009800f01d6)))))) (q (q (q (q (q (w 0x400180490b4a 0xaec0578698801f 0x10c2d2800f00ea 0xe00180490026) (w 0x974115822116bd 0x1ab4112826b001a 0x37441c400d8002 0xbe1838280801f)) (q (w 0x71445a4039805a 0x88c2cb805b15b2 0x244393819301c2 0xe941e280390702) (w 0xde438583e502ee 0x151c2a4890d0d6a 0x2940b786b30a8a 0xc27982f312fe))) (q (q (w 0x401682af0686 0x182c031883880bf 0x1a6421684e50a4a 0x2b62031c34f06a2) (w 0x102c27c805b038a 0x8a401a8b25116a 0xe04048872700c6 0x152448686b50072)) (q (w 0x17c35985450a8e 0x25fc052816f09e6 0xb4356800305e6 0x7c442a405b8002) (w 0x21ec430816f09e6 0x16e00182f300b6 0xbcc03b85ad037d 0x4c27980750576)))) (q (q (q (w 0xe02d80490006 0x1ab406c831313d1 0xaec549405b8002 0x46c04b805080bf) (w 0x3641a2819b0066 0x442019c0010a32 0x8e0008023007e 0x22414c40518006)) (q (w 0x9c40904063811a 0x1b611285b500da 0x20a039c2bb0281 0xa945e080db0476) (w 0x1b430b817f1032 0x1b600086ad0b6a 0x6c123828f03f9 0x14045af81990f32))) (q (q (w 0x2e3406d827f0096 0x1b4317889f0c62 0x194c3568225031e 0x12e02880030002) (w 0x1bc04184690c31 0x2c9c51c89e9048e 0x194c01a81bd0546 0xcdc1628a1b0d5a)) (q (w 0xc0c7806d8002 0x22604f800280df 0x15b45d08a2b0555 0x253c0748125008a) (w 0x216c41584dd0576 0x2244338871107a 0xbcc02585ff006a 0x40288003031e))))) (q (q (q (q (w 0x12a037c06f0097 0x227c35680db049a 0x4037862f171a 0x1be58288628097) (w 0x12c0378b0f00a9 0x89c0eb81b50a06 0x17dc15783691786 0x13c02580030686)) (q (w 0xe202ac00100a2 0x54443185a70dc2 0x29451f83050d6a 0x209c0bd88388073) (w 0x2c1400082c510da 0x9dc12681b50182 0x1be00086ad066e 0x432039c07310ad))) (q (q (w 0x173c03980898b4e 0x12c0528a3f0006 0x4108808e811b 0x401a8054811f) (w 0x408a806e80ab 0x29404686b28123 0x6e419d408d8096 0x27fc5828751090e)) (q (w 0x234441885b06b6 0xde40a883810122 0x28fc35a86b30072 0x154028804b014a) (w 0x9401e8072811b 0xe04048807f059e 0x28fc01c86b506f2 0x173c35985490a8e)))) (q (q (q (w 0x23402580a50006 0xa012c05100aa 0x7ea012c02502be 0x83406f8189062e) (w 0xc43e280c10152 0xb1419b808f0546 0x184135803b0d5a 0x1d201cc001006a)) (q (w 0xd4030803909d6 0x14402180130006 0xe6000861f004a 0x16c3e280c10151) (w 0x1d2c46f81ff01be 0x24c05888a7066e 0xf600086ad074a 0xda410f80590151))) (q (q (w 0x13ac04d80750eb2 0x103428080c10016 0x27dc323840b081e 0x1840278077014e) (w 0xe401a826b001a 0x23d42b589e7044a 0xec01e86cf0d9a 0x4c00186ad00a2)) (q (w 0x2e00080250086 0x137434c8665014d 0x2bb403a82bb02de 0x9400980030016) (w 0x1a3c52f83e48007 0x20f419a882a8017 0x95445a8860801b 0x1acc35a830d0702)))))))) (q (q (q (q (q (q (w 0xb140438479121a 0x4e00082af0116 0x2e35a83790015 0x38a012c0350001) (w 0x22c35a8379113a 0x144201cc001055e 0x1a641ae82c1003a 0x190432184270b4a)) (q (w 0x18f4346889f1106 0x21fc41584dd055e 0x286c28b88710dea 0x6f41628321002a) (w 0xe4433800110fe 0xc0458013004a 0xa2409d4013855e 0x4440278359012a))) (q (q (w 0x7600082af0c3e 0x9040da897f0b91 0xf5447d8297043a 0x1c2c07181950da6) (w 0x13c1ac86b506f2 0xc00982af0642 0xe60008025003a 0x1c2c3698297025d)) (q (w 0xf60008b8d04f2 0x12e412832d10a9 0xe426c85fb0015 0xc840128397003a) (w 0x2e00982af0006 0x21fc433805f10b5 0x4c2f583a513ce 0x18c339401d8016)))) (q (q (q (w 0xf424b80c90b2e 0x26842fd85170012 0x1e2004c2af09b2 0x2401cc0e5121a) (w 0x2c00e83970096 0xc6a004c0030026 0xab40ce400b850e 0x16741388323171a)) (q (w 0x6f40cd84c50016 0x43435a40138002 0x104056897f060a 0xc48683210026) (w 0x9450b40138012 0x4e00480030026 0x7745c6880d0499 0x2aec032801b140a))) (q (q (w 0x20a00dc0010d5a 0xbd40e584f7085e 0xe640b48a0f049a 0x145c00d8b5d0aba) (w 0x6e00081bd0d5a 0x24012804d0642 0xe4040401d8006 0xb1400983210d5a)) (q (w 0x2400e8003001a 0x285a006c001004a 0x240068013806a 0x2004c0010006) (w 0xc419680750052 0xc0128061066a 0x55c0d7400d8012 0x3e40838b33016a))))) (q (q (q (q (w 0x4200ec0010d5a 0x163400e8605017a 0x15c157836301a6 0xb14043855d002a) (w 0x3401d807d0002 0xcd4196803100ea 0x124021802500c2 0x2600183210012)) (q (w 0x36000803f011d 0x56018833500c1 0x7e417f8b710019 0x2694037400d8002) (w 0x1b200ec015003e 0xd450d801d113e 0xc8400682c50046 0x3600080090006))) (q (q (w 0x7603a832d00c1 0x13c1ac803f0d21 0x17dc15780250046 0xc00980010012) (w 0xbba004c001001a 0x22006c0010d5a 0x30cc2e4401389e6 0xa4a014c0010d6a)) (q (w 0x1a94071821d0fda 0x17240148379036a 0x415786ad0d6a 0x25fc006801d014a) (w 0x24001832105e6 0x36004815f0026 0x2427980370065 0x26941f240138002)))) (q (q (q (w 0xc840ad8069003e 0x4c50b83c3002a 0x4004800d0006 0x1b840a8802e8007) (w 0x294182897f0d6a 0xb44868003069a 0x2b4c31781ac8013 0x7d4122844d0b7a)) (q (w 0x1ab4000400d8002 0x761a180008027 0x200fc38d0001 0xbe4000402f858e) (w 0xd617e80008067 0x201bc0db0001 0x1f140004039866e 0x10650d8000807b))) (q (q (w 0xa02025c1970001 0x5d4000402d805a 0x1460438000809f 0x201fc03f0001) (w 0x20c00040558926 0x166038800080af 0x202dc2770001 0xce4000405f8246)) (q (w 0x196188800080c7 0x2034c1710001 0x884000406d8172 0x1c6071800080df) (w 0x2039c1670001 0x14c000407981a2 0x1f6066800080a7 0x203fc1650001)))))) (q (q (w 0x140284001839e 0x2061128003005e 0x19402f807300d9 0x12e001804b0026) (w 0xbc014405f814a 0x7402f897f0006 0x90c03140298096 0x206402d405f8772)) (w 0x2dc01f0186 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def yy_delta2 : List (Nat × Nat) := [(0,0x6982f01700a9),(1,186),(2,0xeb069033417605a),(3,0x75837017605a),(4,15705358461),(5,14966702170),(6,0x7582ec14605a),(7,0x3a81900a804c01a802c014),(8,13825851550),(9,245),(10,92369178296377),(11,0xa304f027013605b),(12,17114292407),(13,0xe606482e016e088),(14,1515689),(15,1548475),(16,0x6e03380dc052004),(17,1892553),(18,153),(19,0xeb05f02ec1640ad),(20,15436423293),(21,0xf4069032415809c),(22,0x9803d01d00b0038004),(23,1532083),(24,11275305000),(25,0xf405e02e0164094),(26,0xf405e02c8148094),(27,1286293),(28,1515703),(29,13422788680),(30,0x1e80b805902a0144094),(31,15906693289),(32,12349489309),(33,17046683772),(35,0x7603ac1d009e),(36,15436054630),(37,1925289),(38,11275534473),(39,12550774953),(40,13691666601),(41,0x1dc0ec075838817c0bb),(42,0x5e02ec15409a),(43,13020446869),(44,12550750367),(45,12550856872),(46,0x9001fc04201c),(47,15772115119),(48,10201563160),(49,12752216234),(50,12550742179),(51,0x30a07f035813806e01e),(52,0x76039c1780a9),(53,0x1dc0eb06702ec14605b),(54,0xf405d82b0144094),(55,0x758348184095),(56,12752224425),(58,12214829110),(59,15704490090),(60,0xf406603081580a2),(61,1015813),(62,0x1e80eb06902f01640a4),(63,0x1d40bc05d82c814a09a),(64,15771967578),(66,15906717853),(68,0xd806b02e816807a004),(72,0x1d40c805e02dc15007d),(78,0x1d40e605b02a00fe07c),(81,0xea07301fc0f806f),(82,15704498285),(84,0x1900a804c01f002c014),(89,13825990843),(93,0x3f81d60e606e032415005b),(95,0xdf069030816c0b20510268130094),(99,0x3b81d80eb071033c17609c),(101,0x1d60de06902f017605a),(115,0xc803f81f00ce05b),(118,0xfe07303200f805b),(123,17114652859),(146,6107160601),(148,0xee07603ac1760a3),(153,0x3ac1840be05e02ec15609f),(158,1728674),(169,0xee075833c1760a3),(174,69824290562070),(183,2089050),(192,69825095720985),(216,0xbc05d82e016e098),(227,0x19c08e02e0110078024004),(228,0xde06e034819405a),(250,0x7582ec13605a),(274,1728602),(284,0xee07602ec1600ae),(303,16040911006),(304,0x7703ac1d00cd),(312,14832738394),(326,0x66832c18605a),(377,2089195),(385,0x1d40bc05d82c814a09f),(386,15704498268),(590,16040943774),(961,0x7503980a4032),(1036,11476992165),(1103,15906726044),(1223,8523276319),(1230,7382818854),(1271,0x7a03ac1860b2),(1278,0xee07583881760ad),(1311,884741),(1360,13624737989),(1410,8389484580),(1470,13691756731),(1520,0xee076034017e0b9),(1549,14966317166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready2 : fits4 (runProg 6 (evenMask 217) (yy_bank1,get4 yy_bank1 0) yy_prog2).1 yy_delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank2 : Store4 := carry4 6 yy_s2419832 yy_delta2
set_option maxRecDepth 65536 in
private def yy_prog3 : Prog := (q (q (q (q (q (w 0x34065806f017d 0x7c012822503ea 0x4c001802f13de 0x1641dd8132801b) (w 0x18c403c4059803e 0x17f4023815304c2 0x127400685450176 0x16c4f780590022)) (q (w 0xc02f8013005e 0x186425a8be0801b 0xf40368819004e 0x4a409e805700fa) (w 0x4400686b30c3e 0xbc4f78059093a 0xc02f801f0026 0x206403e400d8052))) (q (q (w 0x140fa8b7d00aa 0x16009802f044a 0x24179800d0011 0x1b401b80c68013) (w 0x4c02981290166 0x54c035400d93fa 0xdc2a2806d000e 0x3430f889f0d66)) (q (w 0x242da865313fa 0x1a2003c0130006 0x36001801f007e 0x209c42b80e9001d) (w 0x28fc044800f804a 0x7241dc800a8023 0x140440c8aa100c6 0x89400880c1006a)))) (q (q (q (w 0x4c001801f005e 0x2c14007400b8a8a 0x5442a3802d04aa 0xc1a68a3f060a) (w 0x8e2007c0a50d6a 0x5c1dc83db010a 0x1fc181806304be 0x1b440c801f005e)) (q (w 0x3c06080350066 0x2c2a3802d0496 0x28fc048830502a2 0x29400680230d6a) (w 0xbc1a68013000e 0x1e001801f0012 0x1600180810009 0x6c2004c05b0005))) (q (q (w 0xc00f80250072 0x10c0c080608017 0x1d4012800505e6 0x1c025800300b6) (w 0xa3460d81c8800b 0x144019827100ae 0x4c017801d00ca 0x5bc02180a3044a)) (q (w 0xc00f8007000a 0x26740f08074801f 0x124007803100b6 0x5bc02180a30006) (w 0x39a007c007000a 0x13c02080010056 0x7c009802f003a 0x6c07640018006))))) (q (q (q (w 0x10c000804d0072 0x404e80250092 0x1c02480050086 0x4940e34001801e) (w 0x144415e82bf0c86 0x137407487830042 0xef403a80710062 0xc00f80010032)) (q (w 0x1dc012806100f6 0x3c0038049000a 0x51c38f805c8003 0x1140ae810b00ce) (w 0x263c011803b0152 0x3a40b7804300ee 0x54018800b00ea 0x1840008005001a))) (w 0x1d2002c007004a 0x3402180090302 0x94030800301ee 0x28001000e)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready3 : (runProg 6 (evenMask 217) (yy_bank2,get4 yy_bank2 0) yy_prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  intro h32 h42 h43 h44 h50 h52 h58 h59 h60 h61 h64 h96 h106 h107 h112 h114 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h120 : occ 120
  · have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
    have u56 := (R u120 Z2859 120)
    have u145 := (R Z3477 u205 205)
    have u161 := (R Z3621 u205 205)
    have good : Claims4 f yy_s2419832 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3988,(R u1 Z6 1),(R u1 Z6 1)⟩,Z942,(R u65 Z1673 65),Z2703⟩,⟨⟨(R u71 Z303 71),Z4160,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1129 7),(R u6 Z1918 6),(R u120 Z2898 120)⟩,⟨Z529,Z1322,(R u106 Z2168 106),Z3382⟩,⟨(R u71 Z729 71),Z1490,(R u112 Z2416 112),Z3896⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4018,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1000,Z1749,(R u50 Z2758 50)⟩,⟨(R u71 (R u70 Z345 70) 71),(R u120 Z1193 120),Z1952,(R u121 Z2942 121)⟩,⟨Z596,Z1375,Z2278,Z3470⟩,⟨(R u1 Z798 1),(R u96 Z1523 96),(R (R u112 Z2487 112) u128 128),Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4049,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1043,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2818⟩,⟨Z421,(R u57 Z1234 57),(R u71 Z2000 71),(R (R Z3207 u125 125) u128 128)⟩,⟨(R u6 Z638 6),Z1409,(R Z2327 u125 125),Z3603⟩,⟨(R u50 Z860 50),(R u96 Z1566 96),(R u50 Z2548 50),Z3942⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4084,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1093 70),Z1879,(R u120 Z2840 120)⟩,⟨Z477,(R (R Z1291 u58 58) u154 154),(R u57 (R u43 Z2080 43) 57),Z3317⟩,⟨Z682,Z1457,(R u112 (R u106 Z2368 106) 112),Z3742⟩,⟨Z907,(R u96 Z1627 96),Z2626,Z3968⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3998,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z951,Z1687,(R (R Z2722 u61 61) u181 181)⟩,⟨(R u71 Z311 71),(R u71 Z1144 71),(R u6 Z1924 6),(R (R u120 Z2907 120) u128 128)⟩,⟨(R (R Z551 u44 44) u140 140),(R (R Z1344 u59 59) u155 155),(R u43 Z2185 43),Z3388⟩,⟨Z739,(R Z1502 u32 32),(R Z2434 u107 107),Z3900⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4030,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1004,(R u43 Z1760 43),(R u50 Z2771 50)⟩,⟨(R u1 Z376 1),(R u96 Z1200 96),(R u7 Z1971 7),(R u121 (R u106 Z2978 106) 121)⟩,⟨Z609,Z1383,Z2289,Z3500⟩,⟨(R u65 Z821 65),Z1546,(R u57 (R u50 Z2496 50) 57),Z3922⟩⟩,⟨⟨⟨Z163,Z4058,Z163,Z163⟩,(R Z1053 u69 69),Z1837,Z2823⟩,⟨(R Z446 u42 42),(R u121 Z1251 121),Z2005,Z3231⟩,⟨(R u6 Z647 6),(R u96 Z1418 96),Z2339,Z3632⟩,⟨Z873,Z1571,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3946⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4104,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),Z1884,Z2845⟩,⟨(R u43 Z484 43),(R (R Z1295 u58 58) u154 154),(R u121 (R u106 Z2098 106) 121),Z3321⟩,⟨(R u7 Z695 7),Z1465,(R u106 Z2374 106),Z3756⟩,⟨Z919,(R (R u96 Z1637 96) u128 128),(R Z2641 u123 123),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z974 u52 52) u148 148),(R Z1715 u42 42),Z2739⟩,⟨Z315,(R u71 Z1152 71),(R u70 Z1940 70),(R (R u120 Z2911 120) u128 128)⟩,⟨Z555,Z1349,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3415⟩,⟨(R u96 Z771 96),(R u96 Z1510 96),(R u112 Z2474 112),Z3904⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,(R Z1027 u5 5),Z1775,(R u120 Z2783 120)⟩,⟨(R u1 Z383 1),Z1216,(R u7 Z1977 7),Z3178⟩,⟨Z616,(R u60 Z1390 60),(R (R Z2301 u61 61) u173 173),Z3519⟩,⟨(R u65 Z832 65),Z1552,(R u57 Z2503 57),Z3930⟩⟩,⟨⟨⟨Z190,Z4065,Z190,Z190⟩,(R u6 Z1071 6),Z1848,(R Z2831 u56 56)⟩,⟨Z453,(R u121 Z1258 121),(R u120 Z2043 120),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u6 Z653 6),Z1430,(R u112 Z2357 112),Z3651⟩,⟨(R Z895 u114 114),Z1578,Z2607,Z3950⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4112,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1110,Z1892,Z2850⟩,⟨Z495,Z1312,(R u106 Z2155 106),Z3351⟩,⟨(R u7 Z704 7),(R Z1477 u125 125),(R u43 Z2395 43),Z3821⟩,⟨Z926,(R u1 Z1644 1),(R Z2645 u123 123),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,Z981,(R u106 Z1730 106),(R Z2750 u125 125)⟩,⟨(R u7 (R u6 Z319 6) 7),Z1158,(R u70 Z1947 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z578,(R Z1371 u123 123),(R u112 (R u106 Z2262 106) 112),Z3441⟩,⟨(R u112 (R u96 Z781 96) 112),(R u96 Z1518 96),(R u112 Z2483 112),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4043,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1035,(R Z1798 u107 107),(R u120 Z2794 120)⟩,⟨(R u65 Z405 65),(R u57 Z1226 57),(R u71 Z1993 71),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨Z625,Z1403,Z2317,Z3546⟩,⟨(R u50 Z849 50),(R u96 Z1562 96),(R u121 Z2529 121),Z3938⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4075,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1077 6),Z1860,(R u120 Z2836 120)⟩,⟨(R u106 Z463 106),Z1269,(R u120 (R u112 Z2054 112) 120),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z668 70),(R (R Z1450 u61 61) u157 157),(R u106 Z2361 106),Z3670⟩,⟨Z900,(R u96 Z1616 96),(R (R Z2617 u52 52) u179 179),Z3956⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4139,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1122 7),Z1905,(R u120 Z2891 120)⟩,⟨(R Z522 u107 107),Z1318,(R u106 Z2164 106),Z3375⟩,⟨(R u71 Z721 71),Z1481,(R u43 Z2401 43),Z3854⟩,⟨Z933,(R u1 Z1656 1),Z2683,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3991,(R u1 Z10 1),(R u1 Z10 1)⟩,Z945,(R u65 Z1676 65),Z2704⟩,⟨⟨(R u71 Z308 71),Z4161,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1130 7),(R u6 Z1920 6),(R u120 Z2901 120)⟩,⟨Z535,Z1334,(R u106 Z2169 106),Z3384⟩,⟨(R u71 Z730 71),Z1491,(R u112 Z2418 112),Z3897⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4023,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1001,(R u43 Z1751 43),(R u50 Z2759 50)⟩,⟨Z368,(R u96 Z1194 96),Z1958,(R u121 Z2943 121)⟩,⟨Z599,Z1377,Z2280,Z3472⟩,⟨(R u1 Z804 1),Z1532,Z2488,Z3915⟩⟩,⟨⟨⟨Z141,Z4051,Z141,Z141⟩,Z1045,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2819⟩,⟨Z424,(R u57 Z1235 57),(R u71 Z2002 71),(R (R Z3208 u125 125) u128 128)⟩,⟨(R u6 Z641 6),(R u96 Z1412 96),(R Z2328 u125 125),Z3609⟩,⟨(R u50 Z863 50),(R u96 Z1567 96),(R u50 Z2551 50),Z3943⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4085,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1095 70),Z1880,(R u120 Z2841 120)⟩,⟨(R u43 Z478 43),(R (R Z1292 u58 58) u154 154),(R u57 Z2081 57),Z3318⟩,⟨Z686,Z1459,(R u112 Z2369 112),Z3743⟩,⟨Z911,(R u96 Z1630 96),Z2627,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4003,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,Z1693,(R (R Z2725 u61 61) u181 181)⟩,⟨(R u71 Z312 71),(R u71 Z1146 71),(R u6 Z1925 6),(R u120 Z2908 120)⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1345 u59 59) u155 155),(R u43 Z2188 43),Z3390⟩,⟨(R (R Z763 u32 32) u48 48),(R Z1505 u32 32),(R u112 Z2466 112),Z3901⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4031,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1019,(R u43 Z1763 43),(R Z2777 u56 56)⟩,⟨(R u1 Z377 1),(R u120 Z1202 120),(R u7 Z1973 7),(R u121 Z2979 121)⟩,⟨Z610,(R u60 Z1384 60),(R (R Z2297 u61 61) u173 173),Z3501⟩,⟨(R u65 Z824 65),Z1547,(R u57 (R u50 Z2497 50) 57),Z3927⟩⟩,⟨⟨⟨Z187,Z4061,Z187,Z187⟩,Z1057,Z1839,Z2824⟩,⟨Z448,(R u121 Z1252 121),Z2011,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u6 Z648 6),(R Z1425 u124 124),(R (R Z2351 u42 42) u48 48),Z3633⟩,⟨Z876,Z1572,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3947⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4107,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),Z1886,Z2846⟩,⟨Z486,Z1301,(R u121 (R u106 Z2100 106) 121),Z3325⟩,⟨(R u7 Z700 7),Z1468,Z2382,Z3811⟩,⟨Z921,(R (R u96 Z1638 96) u128 128),(R Z2642 u123 123),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z975 u52 52) u148 148),Z1720,Z2745⟩,⟨(R u7 (R u6 Z316 6) 7),(R u71 Z1153 71),(R u70 Z1941 70),(R u57 Z2926 57)⟩,⟨Z574,Z1356,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3417⟩,⟨(R u112 Z772 112),(R u96 Z1511 96),(R u112 Z2476 112),Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4036,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1028 u5 5),Z1778,Z2787⟩,⟨(R Z391 u137 137),(R u57 Z1220 57),(R u7 Z1978 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z618,(R u60 Z1391 60),(R (R Z2302 u61 61) u173 173),Z3521⟩,⟨Z840,Z1553,(R u57 Z2506 57),Z3935⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4068,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1073 6),Z1850,(R u120 Z2833 120)⟩,⟨(R u106 Z457 106),(R u121 Z1260 121),(R u120 (R u112 Z2045 112) 120),Z3257⟩,⟨(R u70 Z661 70),Z1431,(R u112 Z2358 112),Z3661⟩,⟨(R Z896 u114 114),Z1579,Z2613,Z3951⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4134,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1116 7),Z1895,Z2858⟩,⟨Z503,Z1313,(R u106 Z2157 106),Z3353⟩,⟨(R u7 Z706 7),(R Z1478 u125 125),Z2396,Z3823⟩,⟨Z928,(R u1 Z1647 1),(R Z2646 u123 123),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4015,(R u65 Z33 65),(R u65 Z33 65)⟩,Z992,(R Z1742 u114 114),(R Z2751 u125 125)⟩,⟨(R u71 (R u70 Z342 70) 71),Z1163,(R u70 Z1949 70),(R u121 Z2932 121)⟩,⟨Z579,(R Z1372 u123 123),(R u106 Z2264 106),Z3443⟩,⟨(R u112 (R u96 Z784 96) 112),(R u96 Z1519 96),(R (R u112 Z2484 112) u128 128),Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4046,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1037,Z1799,(R Z2804 u114 114)⟩,⟨(R u65 Z409 65),(R u57 Z1229 57),(R u71 Z1994 71),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R Z627 u69 69),Z1404,(R Z2323 u125 125),Z3550⟩,⟨(R u50 Z854 50),(R u96 Z1563 96),(R u121 Z2531 121),Z3939⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4076,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1086 70),(R Z1874 u5 5),(R u120 Z2837 120)⟩,⟨(R u106 Z466 106),Z1274,Z2064,(R (R Z3261 u125 125) u128 128)⟩,⟨(R u70 Z673 70),(R (R Z1451 u61 61) u157 157),(R u106 Z2362 106),Z3689⟩,⟨Z902,(R u96 Z1618 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3961⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4153,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1124 7),(R u6 Z1912 6),(R u120 Z2892 120)⟩,⟨(R Z525 u107 107),Z1319,(R u106 Z2165 106),Z3376⟩,⟨(R u71 Z723 71),Z1486,(R u112 Z2410 112),Z3866⟩,⟨Z935,(R u1 Z1658 1),(R u120 Z2692 120),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3992,(R u1 Z15 1),(R u1 Z15 1)⟩,Z947,(R u65 Z1679 65),Z2706⟩,⟨⟨(R u71 Z309 71),Z4167,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1139 71),(R u6 Z1921 6),(R u120 Z2904 120)⟩,⟨(R (R Z549 u44 44) u140 140),Z1336,(R u43 Z2181 43),Z3385⟩,⟨(R u71 Z732 71),Z1499,Z2422,Z3898⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4026,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1002,Z1752,(R u50 Z2760 50)⟩,⟨(R u1 Z370 1),(R u120 Z1196 120),(R u7 Z1967 7),(R u121 Z2944 121)⟩,⟨(R Z601 u5 5),Z1378,Z2281,Z3488⟩,⟨(R u1 Z806 1),Z1534,(R u57 (R u50 Z2490 50) 57),Z3916⟩⟩,⟨⟨⟨Z161,Z4054,Z161,Z161⟩,Z1048,Z1828,Z2820⟩,⟨Z433,(R u121 Z1246 121),(R u71 Z2003 71),(R Z3209 u125 125)⟩,⟨(R u6 Z642 6),(R u96 Z1413 96),Z2329,Z3610⟩,⟨Z866,(R u96 Z1569 96),(R u50 Z2560 50),Z3944⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4088,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1097 70),Z1881,Z2843⟩,⟨Z480,(R (R Z1293 u58 58) u154 154),(R u57 Z2083 57),Z3319⟩,⟨(R u7 Z691 7),Z1460,(R u112 Z2371 112),Z3745⟩,⟨Z913,(R (R u96 Z1635 96) u128 128),Z2630,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z972 u148 148),(R u50 Z1696 50),(R (R Z2726 u61 61) u181 181)⟩,⟨(R u71 Z313 71),(R u71 Z1148 71),(R u70 Z1935 70),(R (R u120 Z2909 120) u128 128)⟩,⟨(R (R Z553 u44 44) u140 140),(R (R Z1346 u59 59) u155 155),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3412⟩,⟨(R u96 Z768 96),(R u96 Z1508 96),(R u112 Z2468 112),Z3902⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4032,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1022,Z1769,(R u120 Z2781 120)⟩,⟨(R u1 Z379 1),(R u120 (R u96 Z1204 96) 120),(R u7 Z1974 7),(R u121 (R u106 Z2982 106) 121)⟩,⟨Z612,(R u60 Z1385 60),(R (R Z2299 u61 61) u173 173),Z3505⟩,⟨(R u65 Z828 65),Z1549,(R u57 Z2499 57),Z3928⟩⟩,⟨⟨⟨Z188,Z4062,Z188,Z188⟩,(R u6 Z1063 6),Z1846,(R Z2829 u56 56)⟩,⟨Z450,(R u121 Z1255 121),(R (R Z2035 u48 48) u56 56),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u6 Z650 6),Z1428,(R (R Z2355 u42 42) u48 48),Z3635⟩,⟨Z882,Z1573,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3948⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4108,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),Z1889,Z2847⟩,⟨(R u43 Z490 43),Z1303,(R u121 Z2107 121),Z3327⟩,⟨(R u7 Z701 7),Z1471,(R u43 Z2393 43),Z3817⟩,⟨Z924,(R (R u96 Z1639 96) u128 128),Z2643,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z976 u52 52) u148 148),(R u106 Z1721 106),(R Z2747 u125 125)⟩,⟨(R u7 (R u6 Z317 6) 7),(R u71 Z1155 71),(R u70 Z1944 70),(R u57 Z2927 57)⟩,⟨Z575,Z1365,(R (R (R u43 Z2196 43) u59 59) u171 171),Z3425⟩,⟨(R u112 (R u96 Z775 96) 112),Z1512,(R u112 Z2479 112),Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4039,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,Z1784,Z2788⟩,⟨(R u65 Z396 65),(R u57 Z1223 57),(R u71 Z1988 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z619,(R u60 Z1395 60),Z2311,Z3524⟩,⟨Z845,(R Z1555 u32 32),(R u121 Z2525 121),Z3936⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4071,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1074 6),Z1851,(R u120 Z2834 120)⟩,⟨Z459,(R u121 Z1261 121),(R u112 Z2048 112),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z664 70),Z1434,(R u112 Z2359 112),Z3663⟩,⟨(R Z897 u114 114),Z1586,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3952⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4135,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1118 7),(R Z1900 u69 69),(R u120 Z2888 120)⟩,⟨Z506,Z1316,(R u106 Z2158 106),Z3372⟩,⟨(R u71 Z714 71),(R Z1479 u125 125),Z2398,Z3824⟩,⟨Z929,(R u1 Z1649 1),(R u120 Z2679 120),Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4016,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z998,Z1746,(R Z2752 u125 125)⟩,⟨(R u71 (R u70 Z343 70) 71),(R Z1186 u56 56),(R u70 Z1950 70),(R u121 Z2933 121)⟩,⟨Z580,(R Z1373 u123 123),(R u112 Z2267 112),Z3446⟩,⟨Z792,(R u96 Z1520 96),(R (R u112 Z2485 112) u128 128),Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4047,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1039,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2806⟩,⟨(R u65 Z411 65),(R u57 Z1231 57),(R u71 Z1997 71),(R (R Z3205 u125 125) u128 128)⟩,⟨(R Z628 u69 69),(R u96 Z1406 96),(R Z2325 u125 125),Z3598⟩,⟨Z856,(R u96 Z1564 96),(R u121 Z2532 121),Z3940⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4078,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1089 70),(R Z1875 u5 5),(R u120 Z2838 120)⟩,⟨Z468,Z1280,(R u57 (R u43 Z2076 43) 57),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u70 Z676 70),(R (R Z1453 u61 61) u157 157),(R u112 (R u106 Z2366 106) 112),Z3690⟩,⟨Z903,(R u96 Z1619 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3962⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4156,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1126 7),(R u6 Z1914 6),(R u120 Z2895 120)⟩,⟨(R Z526 u107 107),Z1320,(R u106 Z2166 106),Z3378⟩,⟨(R u71 Z726 71),Z1487,(R u112 Z2411 112),Z3868⟩,⟨Z937,(R u1 Z1659 1),(R (R Z2697 u114 114) u124 124),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3997,(R u1 Z17 1),(R u1 Z17 1)⟩,Z950,(R u65 Z1682 65),(R (R Z2721 u61 61) u181 181)⟩,⟨(R u71 Z310 71),(R u71 Z1142 71),(R u6 Z1923 6),(R (R u120 Z2906 120) u128 128)⟩,⟨(R (R Z550 u44 44) u140 140),Z1339,(R u43 Z2183 43),Z3386⟩,⟨Z735,Z1500,Z2424,Z3899⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4027,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1003,(R u43 Z1754 43),(R u50 Z2770 50)⟩,⟨(R u1 Z373 1),(R u120 (R u96 Z1198 96) 120),(R u7 Z1968 7),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨(R Z604 u5 5),(R u60 Z1379 60),Z2283,Z3491⟩,⟨(R Z814 u145 145),Z1545,(R u57 (R u50 Z2493 50) 57),Z3921⟩⟩,⟨⟨⟨Z162,Z4057,Z162,Z162⟩,(R Z1051 u69 69),Z1832,Z2821⟩,⟨(R Z443 u42 42),(R u121 Z1249 121),(R u71 Z2004 71),Z3211⟩,⟨(R u6 Z644 6),Z1415,Z2337,Z3613⟩,⟨Z872,(R u96 Z1570 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3945⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4089,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1099 70),Z1883,Z2844⟩,⟨(R u43 Z481 43),(R (R Z1294 u58 58) u154 154),(R u121 (R u106 Z2096 106) 121),Z3320⟩,⟨(R u7 Z694 7),Z1462,(R u106 Z2372 106),Z3746⟩,⟨Z916,(R (R u96 Z1636 96) u128 128),Z2639,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4005,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z973 u52 52) u148 148),(R u50 Z1705 50),Z2729⟩,⟨(R u71 (R Z314 u69 69) 71),(R u71 Z1150 71),(R u70 Z1938 70),(R (R u120 Z2910 120) u128 128)⟩,⟨Z554,(R (R Z1347 u59 59) u155 155),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3413⟩,⟨(R u112 Z769 112),(R u96 Z1509 96),(R u112 Z2470 112),Z3903⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4033,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1025 u5 5),Z1773,(R u120 Z2782 120)⟩,⟨(R u1 Z382 1),(R u120 (R u96 Z1207 96) 120),(R u7 Z1976 7),Z3158⟩,⟨Z613,Z1389,(R (R Z2300 u61 61) u173 173),Z3517⟩,⟨(R u65 Z830 65),Z1550,(R u57 Z2502 57),Z3929⟩⟩,⟨⟨⟨Z189,Z4063,Z189,Z189⟩,(R u6 Z1067 6),Z1847,(R Z2830 u56 56)⟩,⟨(R u106 Z451 106),(R u121 Z1257 121),(R u120 Z2040 120),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u6 Z651 6),Z1429,(R u112 (R u106 Z2356 106) 112),Z3641⟩,⟨(R Z894 u114 114),Z1575,Z2594,Z3949⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4111,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1105,Z1890,Z2849⟩,⟨(R u43 Z493 43),Z1307,(R u121 Z2109 121),Z3328⟩,⟨(R u7 Z703 7),(R Z1476 u125 125),(R u43 Z2394 43),Z3818⟩,⟨Z925,Z1640,(R Z2644 u123 123),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z977 u52 52) u148 148),(R u106 Z1724 106),(R Z2748 u125 125)⟩,⟨(R u7 (R u6 Z318 6) 7),(R u71 Z1156 71),(R u70 Z1946 70),(R u57 Z2928 57)⟩,⟨Z576,(R Z1370 u123 123),(R u112 (R u106 Z2260 106) 112),Z3427⟩,⟨(R u96 Z777 96),Z1513,(R (R u112 Z2482 112) u128 128),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4042,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1034,(R Z1794 u107 107),(R u120 Z2793 120)⟩,⟨(R u65 Z399 65),(R u57 Z1225 57),(R u71 Z1991 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z622,(R u96 Z1402 96),Z2315,Z3545⟩,⟨Z847,(R u96 Z1561 96),(R u121 Z2528 121),Z3937⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4072,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1076 6),Z1852,(R u120 Z2835 120)⟩,⟨(R u106 Z460 106),Z1263,(R u120 (R u112 Z2051 112) 120),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z667 70),Z1440,(R u106 Z2360 106),Z3668⟩,⟨Z898,(R u96 Z1615 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3955⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4138,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1120 7),(R Z1901 u69 69),(R u120 Z2889 120)⟩,⟨Z512,Z1317,(R u106 Z2161 106),Z3373⟩,⟨(R u71 Z720 71),(R Z1480 u125 125),(R u43 Z2399 43),Z3825⟩,⟨Z931,(R u1 Z1653 1),(R u120 Z2680 120),Z3983⟩⟩⟩,⟨⟨⟨⟨Z35,Z4017,Z35,Z35⟩,Z999,(R u43 Z1748 43),Z2753⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1187 u32 32) u56 56),(R u70 Z1951 70),(R u121 Z2934 121)⟩,⟨Z590,(R Z1374 u123 123),Z2276,Z3469⟩,⟨(R u1 Z795 1),(R u96 Z1522 96),(R (R u112 Z2486 112) u128 128),Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4048,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1041,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2817⟩,⟨Z417,(R u57 Z1232 57),(R u71 Z1999 71),(R (R Z3206 u125 125) u128 128)⟩,⟨Z633,(R u96 Z1407 96),(R Z2326 u125 125),Z3602⟩,⟨(R u50 Z858 50),(R u96 Z1565 96),(R u50 Z2547 50),Z3941⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4081,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1091 70),(R Z1876 u5 5),(R u120 Z2839 120)⟩,⟨Z474,Z1286,(R u57 (R u43 Z2078 43) 57),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u70 Z679 70),(R (R Z1454 u61 61) u157 157),(R u112 (R u106 Z2367 106) 112),Z3696⟩,⟨Z905,(R u96 Z1621 96),Z2624,Z3967⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4157,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1127 7),(R u6 Z1915 6),(R u120 Z2897 120)⟩,⟨Z527,Z1321,(R u106 Z2167 106),Z3380⟩,⟨(R u71 Z727 71),Z1488,(R u112 Z2412 112),Z3895⟩,⟨Z939,(R Z1661 u161 161),Z2700,Z3987⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    have checked1 : Good4 f yy_bank1 := spliceBase (depth:=6) (n:=217) (p:=yy_prog1) (a:=yy_delta1) baseGood checked0 yy_ready1
    have checked2 : Good4 f yy_bank2 := spliceBase (depth:=6) (n:=217) (p:=yy_prog2) (a:=yy_delta2) baseGood checked1 yy_ready2
    exact refute (finish_target 6 217 checked2 yy_prog3 yy_ready3)
  · have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
    have u143 := (R Z3460 u205 205)
    have u166 := (R Z3672 u207 207)
    have u184 := (R Z3828 u210 210)
    have good : Claims4 f s2420326 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4012,(R u1 Z15 1),(R u1 Z15 1)⟩,Z986,(R Z1715 u42 42),Z2745⟩,⟨⟨(R u71 Z310 71),(R Z4163 u120 120),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1153 71),(R u70 Z1940 70),(R u121 Z2932 121)⟩,⟨Z576,(R (R Z1347 u59 59) u155 155),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3469⟩,⟨(R u1 Z798 1),Z1512,(R (R u112 Z2482 112) u128 128),Z3909⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4039,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1034,(R Z1798 u107 107),Z2767⟩,⟨(R u1 Z373 1),(R u57 Z1220 57),(R u71 Z1991 71),(R (R Z3205 u125 125) u128 128)⟩,⟨(R Z628 u69 69),Z1389,Z2317,Z3559⟩,⟨Z847,Z1550,(R u121 Z2525 121),Z3938⟩⟩,⟨⟨⟨Z161,Z4065,Z161,Z161⟩,(R u6 Z1071 6),Z1851,Z2812⟩,⟨(R Z446 u42 42),(R u121 Z1258 121),(R u112 Z2042 112),(R (R Z3261 u125 125) u128 128)⟩,⟨Z682,Z1430,(R u106 Z2361 106),Z3668⟩,⟨Z900,Z1573,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3961⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4108,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1110,Z1895,Z2845⟩,⟨(R u43 Z490 43),Z1316,(R u106 Z2158 106),Z3375⟩,⟨(R u71 Z727 71),(R Z1479 u125 125),Z2398,Z3866⟩,⟨Z939,(R (R u96 Z1639 96) u128 128),(R (R (R Z2694 u114 114) u120 120) u124 124),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4016,(R u65 Z22 65),(R u65 Z22 65)⟩,Z998,(R Z1742 u114 114),(R Z2751 u125 125)⟩,⟨(R u71 (R Z314 u69 69) 71),Z1163,(R u70 Z1950 70),(R u121 Z2943 121)⟩,⟨Z580,Z1365,(R u112 (R u106 Z2262 106) 112),Z3489⟩,⟨(R u1 Z806 1),Z1517,(R (R u112 Z2486 112) u128 128),Z3916⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4046,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1041,Z1812,Z2777⟩,⟨(R u1 Z385 1),(R u57 Z1229 57),(R u71 Z1999 71),(R Z3209 u125 125)⟩,⟨(R u6 Z647 6),(R u96 Z1402 96),(R Z2327 u125 125),Z3603⟩,⟨(R u50 Z858 50),(R Z1558 u32 32),(R u121 Z2532 121),Z3943⟩⟩,⟨⟨⟨Z188,(R Z4073 u120 120),Z188,Z188⟩,(R u6 Z1077 6),Z1869,Z2817⟩,⟨(R u106 Z457 106),Z1271,(R u57 (R u43 Z2076 43) 57),Z3319⟩,⟨(R u7 Z695 7),(R (R Z1450 u61 61) u157 157),(R u112 (R u106 Z2366 106) 112),Z3742⟩,⟨Z913,Z1579,Z2621,Z3969⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4134,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1124 7),Z1905,Z2850⟩,⟨Z506,Z1320,(R u106 Z2164 106),Z3382⟩,⟨Z735,Z1487,(R u112 Z2411 112),Z3897⟩,⟨Z951,(R u1 Z1653 1),Z2700,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1002,(R u43 Z1754 43),Z2755⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1187 u32 32),(R u7 Z1965 7),(R u121 Z2979 121)⟩,⟨(R Z602 u5 5),(R Z1373 u123 123),Z2280,Z3501⟩,⟨(R u65 Z824 65),(R u96 Z1522 96),(R u57 (R u50 Z2493 50) 57),Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4051,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1051 u69 69),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2801 u114 114) u120 120)⟩,⟨(R u65 Z405 65),(R u57 Z1235 57),(R u71 Z2004 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u6 Z653 6),(R u96 Z1407 96),Z2339,Z3632⟩,⟨Z873,(R u96 Z1564 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3947⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4081,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),Z1879,Z2821⟩,⟨(R u106 Z466 106),(R (R Z1292 u58 58) u154 154),(R u57 Z2083 57),Z3325⟩,⟨(R u7 Z703 7),Z1457,(R u112 Z2371 112),Z3749⟩,⟨Z924,(R u96 Z1624 96),Z2630,Z3975⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4139,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1130 7),(R u6 Z1918 6),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z527,Z1328,(R u106 Z2168 106),Z3388⟩,⟨(R u96 Z771 96),Z1499,Z2422,Z3901⟩,⟨(R Z972 u148 148),(R u65 Z1673 65),(R (R Z2721 u61 61) u181 181),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4031,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1019,Z1775,Z2762⟩,⟨(R u71 (R u70 Z344 70) 71),(R u96 Z1194 96),(R u7 Z1976 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z619,(R u60 Z1379 60),(R (R Z2299 u61 61) u173 173),Z3524⟩,⟨(R u65 Z832 65),Z1545,(R u57 Z2502 57),(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4059 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1057,Z1839,Z2807⟩,⟨Z421,(R u121 Z1251 121),(R Z2033 u48 48),Z3257⟩,⟨(R u70 Z668 70),Z1415,(R u112 (R u106 Z2356 106) 112),Z3645⟩,⟨(R Z895 u114 114),(R u96 Z1569 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3951⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4088,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1100 70),Z1886,Z2830⟩,⟨(R u43 Z478 43),Z1301,(R u121 Z2107 121),Z3351⟩,⟨(R u71 Z714 71),Z1468,(R u43 Z2393 43),Z3823⟩,⟨Z931,(R (R u96 Z1635 96) u128 128),(R Z2644 u123 123),Z3980⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4157,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1146 71),(R u6 Z1925 6),(R u57 Z2926 57)⟩,⟨(R (R Z552 u44 44) u140 140),Z1339,(R u43 Z2185 43),Z3417⟩,⟨(R u112 (R u96 Z781 96) 112),(R u96 Z1508 96),(R u112 Z2465 112),Z3905⟩,⟨(R (R Z977 u52 52) u148 148),Z1687,Z2729,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4013,(R u1 Z17 1),(R u1 Z17 1)⟩,Z990,(R u106 Z1721 106),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z311 71),(R Z4164 u120 120),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),(R u70 Z1941 70),(R u121 Z2933 121)⟩,⟨Z577,(R (R Z1348 u59 59) u155 155),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3470⟩,⟨(R u1 Z800 1),Z1513,(R u112 Z2483 112),Z3910⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4042,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1035,Z1799,Z2768⟩,⟨(R u1 Z377 1),(R u57 Z1223 57),(R u71 Z1993 71),(R (R Z3206 u125 125) u128 128)⟩,⟨(R u6 Z641 6),(R u60 Z1390 60),(R Z2323 u125 125),Z3598⟩,⟨(R u50 Z849 50),Z1552,(R u121 Z2528 121),Z3940⟩⟩,⟨⟨⟨Z162,Z4068,Z162,Z162⟩,(R u6 Z1073 6),Z1852,Z2813⟩,⟨(R u106 Z451 106),(R u121 Z1260 121),(R u112 Z2048 112),(R (R Z3263 u123 123) u125 125)⟩,⟨Z686,Z1431,(R u106 Z2362 106),Z3689⟩,⟨Z902,Z1575,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3962⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4109 u120 120),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),(R Z1900 u69 69),Z2846⟩,⟨(R u43 Z493 43),Z1317,(R u106 Z2160 106),Z3376⟩,⟨(R u71 Z729 71),(R Z1480 u125 125),(R u43 Z2399 43),Z3868⟩,⟨Z942,(R u1 Z1644 1),(R (R (R Z2695 u114 114) u120 120) u124 124),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4017,(R u65 Z23 65),(R u65 Z23 65)⟩,Z999,Z1746,(R Z2752 u125 125)⟩,⟨Z315,Z1170,(R u70 Z1951 70),(R u121 Z2944 121)⟩,⟨Z590,(R Z1370 u123 123),(R u106 Z2264 106),Z3491⟩,⟨(R u1 Z808 1),(R u96 Z1518 96),(R (R u112 Z2487 112) u128 128),Z3921⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4047,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1043,(R (R Z1822 u52 52) u164 164),Z2787⟩,⟨(R Z391 u137 137),(R u57 Z1231 57),(R u71 Z2000 71),Z3211⟩,⟨(R u6 Z648 6),Z1403,(R Z2328 u125 125),Z3606⟩,⟨(R u50 Z860 50),(R u96 Z1561 96),(R Z2537 u114 114),Z3944⟩⟩,⟨⟨⟨Z189,Z4075,Z189,Z189⟩,(R u70 Z1086 70),(R Z1874 u5 5),Z2818⟩,⟨Z459,Z1274,(R u57 (R u43 Z2078 43) 57),Z3320⟩,⟨(R u7 Z697 7),(R (R Z1451 u61 61) u157 157),(R u112 (R u106 Z2367 106) 112),Z3743⟩,⟨Z916,Z1586,Z2624,Z3970⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4135,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1126 7),(R u6 Z1912 6),(R Z2855 u120 120)⟩,⟨Z512,Z1321,(R u106 Z2165 106),Z3384⟩,⟨Z739,Z1488,(R u112 Z2412 112),Z3898⟩,⟨Z952,(R u1 Z1656 1),Z2704,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,(R u43 Z1760 43),(R u50 Z2758 50)⟩,⟨(R u7 (R u6 Z319 6) 7),(R Z1189 u32 32),(R u7 Z1967 7),(R u121 (R u106 Z2982 106) 121)⟩,⟨Z613,(R Z1374 u123 123),Z2281,Z3505⟩,⟨(R u65 Z826 65),(R u96 Z1523 96),(R u57 (R u50 Z2496 50) 57),Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4054,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1053 u69 69),Z1826,(R (R Z2802 u114 114) u120 120)⟩,⟨(R u65 Z409 65),Z1237,Z2011,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u70 Z661 70),Z1409,(R (R Z2351 u42 42) u48 48),Z3633⟩,⟨Z876,(R u96 Z1565 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3948⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4084,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1095 70),Z1880,Z2823⟩,⟨Z468,(R (R Z1293 u58 58) u154 154),(R u121 (R u106 Z2096 106) 121),Z3326⟩,⟨(R u7 Z704 7),Z1459,(R u106 Z2372 106),Z3756⟩,⟨Z926,(R u96 Z1625 96),Z2639,Z3976⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4153,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1139 71),(R u6 Z1920 6),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R (R Z549 u44 44) u140 140),Z1333,(R u106 Z2169 106),Z3390⟩,⟨(R u112 Z772 112),Z1500,Z2424,Z3902⟩,⟨(R (R Z973 u52 52) u148 148),(R u65 Z1676 65),(R (R Z2722 u61 61) u181 181),Z4003⟩⟩⟩,⟨⟨⟨⟨Z35,Z4032,Z35,Z35⟩,(R Z1025 u5 5),Z1778,(R u50 Z2764 50)⟩,⟨(R u71 (R u70 Z345 70) 71),(R u96 Z1200 96),(R u7 Z1977 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z622,Z1383,(R (R Z2300 u61 61) u173 173),Z3545⟩,⟨(R u65 Z837 65),Z1546,(R u57 Z2503 57),Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4061,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1063 6),Z1841,Z2808⟩,⟨Z424,(R u121 Z1252 121),(R Z2035 u48 48),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z674 70),(R u96 Z1418 96),(R u112 Z2357 112),Z3661⟩,⟨(R Z896 u114 114),(R u96 Z1570 96),Z2594,Z3952⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4089,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1102 70),Z1889,Z2832⟩,⟨Z480,Z1303,(R u121 Z2109 121),Z3353⟩,⟨(R u71 Z720 71),(R Z1476 u125 125),(R u43 Z2394 43),Z3824⟩,⟨Z933,(R (R u96 Z1636 96) u128 128),(R Z2645 u123 123),Z3981⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4158 u120 120),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1148 71),(R Z1926 u166 166),(R u57 Z2927 57)⟩,⟨(R (R Z553 u44 44) u140 140),(R (R Z1344 u59 59) u155 155),(R u43 Z2188 43),Z3427⟩,⟨(R u112 (R u96 Z784 96) 112),(R u96 Z1509 96),(R u112 Z2466 112),Z3906⟩,⟨Z978,Z1693,Z2730,(R Z4007 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4014,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,(R u106 Z1724 106),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z312 71),Z4167,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),(R u70 Z1947 70),(R u121 Z2934 121)⟩,⟨Z578,Z1354,(R (R (R u43 Z2196 43) u59 59) u171 171),Z3472⟩,⟨(R u1 Z802 1),Z1514,(R (R u112 Z2484 112) u128 128),Z3911⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4043,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1037,Z1800,(R u50 Z2770 50)⟩,⟨(R u1 Z379 1),(R u57 Z1225 57),(R u71 Z1994 71),(R (R Z3207 u125 125) u128 128)⟩,⟨(R u6 Z642 6),(R u60 Z1391 60),(R Z2325 u125 125),Z3599⟩,⟨(R u50 Z854 50),Z1553,(R u121 Z2529 121),Z3941⟩⟩,⟨⟨⟨Z163,Z4071,Z163,Z163⟩,(R u6 Z1074 6),Z1860,Z2814⟩,⟨Z453,(R u121 Z1261 121),(R Z2060 u120 120),Z3317⟩,⟨(R u7 Z691 7),Z1433,Z2363,Z3690⟩,⟨Z905,Z1576,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3967⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4111,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),(R Z1901 u69 69),Z2847⟩,⟨Z495,Z1318,(R u106 Z2161 106),Z3378⟩,⟨(R u71 Z730 71),Z1481,(R u43 Z2401 43),Z3895⟩,⟨Z947,(R u1 Z1647 1),(R (R Z2697 u114 114) u124 124),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1000,(R u43 Z1748 43),Z2753⟩,⟨(R u7 (R u6 Z316 6) 7),Z1176,Z1952,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨Z599,(R Z1371 u123 123),(R u112 Z2267 112),Z3498⟩,⟨(R u1 Z809 1),(R u96 Z1519 96),Z2488,Z3922⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,Z1045,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2788⟩,⟨(R u65 Z396 65),(R u57 Z1232 57),(R u71 Z2002 71),Z3231⟩,⟨(R u6 Z650 6),Z1404,Z2329,Z3610⟩,⟨(R u50 Z863 50),(R u96 Z1562 96),(R u50 Z2548 50),Z3945⟩⟩,⟨⟨⟨Z190,Z4076,Z190,Z190⟩,(R u70 Z1089 70),(R Z1875 u5 5),Z2819⟩,⟨(R u106 Z460 106),Z1280,(R u57 (R u43 Z2080 43) 57),Z3321⟩,⟨(R u7 Z700 7),(R (R Z1453 u61 61) u157 157),(R u112 (R u106 Z2368 106) 112),Z3745⟩,⟨Z919,(R u96 Z1615 96),Z2626,(R Z3971 u120 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4136 u120 120),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1127 7),(R u6 Z1914 6),(R Z2856 u120 120)⟩,⟨(R Z522 u107 107),Z1322,(R u106 Z2166 106),Z3385⟩,⟨(R (R Z763 u32 32) u48 48),Z1490,(R u112 Z2416 112),Z3899⟩,⟨Z954,(R u1 Z1659 1),Z2706,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4028 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,(R u43 Z1763 43),(R u50 Z2760 50)⟩,⟨(R u71 (R u70 Z342 70) 71),Z1190,(R u7 Z1968 7),Z3158⟩,⟨Z616,Z1375,Z2283,Z3517⟩,⟨(R u65 Z828 65),Z1532,(R u57 (R u50 Z2497 50) 57),Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4057,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1054 u69 69),Z1828,(R (R Z2805 u114 114) u120 120)⟩,⟨(R u65 Z411 65),(R u121 Z1246 121),Z2017,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u70 Z664 70),(R u96 Z1412 96),(R (R Z2352 u42 42) u48 48),Z3635⟩,⟨Z882,(R u96 Z1566 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3949⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4085,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1097 70),Z1881,Z2824⟩,⟨Z474,(R (R Z1294 u58 58) u154 154),(R u121 (R u106 Z2098 106) 121),Z3327⟩,⟨(R u7 Z706 7),Z1462,(R u106 Z2374 106),Z3811⟩,⟨Z928,(R u96 Z1627 96),(R Z2641 u123 123),Z3978⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4154 u120 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1142 71),(R u6 Z1923 6),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R (R Z550 u44 44) u140 140),Z1334,(R u43 Z2181 43),Z3412⟩,⟨(R u112 (R u96 Z775 96) 112),(R Z1502 u32 32),(R Z2434 u107 107),Z3903⟩,⟨(R (R Z975 u52 52) u148 148),(R u65 Z1679 65),(R (R Z2724 u61 61) u181 181),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4033,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1027 u5 5),Z1784,(R u50 Z2765 50)⟩,⟨Z368,(R Z1212 u120 120),(R u7 Z1978 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z625,(R u60 Z1384 60),(R (R Z2301 u61 61) u173 173),Z3546⟩,⟨Z840,Z1547,(R u57 Z2505 57),Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4062,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1067 6),Z1847,Z2810⟩,⟨Z433,(R u121 Z1255 121),Z2038,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z676 70),(R Z1425 u124 124),(R u112 Z2358 112),Z3663⟩,⟨(R Z897 u114 114),Z1571,Z2606,Z3955⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4104,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1103 70),Z1890,Z2843⟩,⟨(R u43 Z481 43),Z1306,(R u106 Z2155 106),Z3372⟩,⟨(R u71 Z723 71),(R Z1477 u125 125),(R u43 Z2395 43),Z3825⟩,⟨Z935,(R (R u96 Z1637 96) u128 128),(R Z2646 u123 123),Z3982⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4160,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1150 71),(R u70 Z1935 70),(R u57 Z2928 57)⟩,⟨Z574,(R (R Z1345 u59 59) u155 155),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3441⟩,⟨Z792,(R u96 Z1510 96),(R u112 Z2468 112),Z3907⟩,⟨Z981,(R u50 Z1696 50),Z2732,(R Z4008 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4015,(R u65 Z21 65),(R u65 Z21 65)⟩,Z996,(R u106 Z1730 106),(R Z2750 u125 125)⟩,⟨(R u71 Z313 71),Z1158,(R u70 Z1949 70),(R u121 Z2942 121)⟩,⟨Z579,Z1360,(R u112 (R u106 Z2260 106) 112),Z3488⟩,⟨(R u1 Z804 1),Z1516,(R (R u112 Z2485 112) u128 128),Z3912⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4044 u120 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1039,Z1803,(R u50 Z2771 50)⟩,⟨(R u1 Z383 1),(R u57 Z1226 57),(R u71 Z1997 71),(R (R Z3208 u125 125) u128 128)⟩,⟨(R u6 Z644 6),(R u60 Z1395 60),(R Z2326 u125 125),Z3602⟩,⟨Z856,(R Z1555 u32 32),(R u121 Z2531 121),Z3942⟩⟩,⟨⟨⟨Z187,Z4072,Z187,Z187⟩,(R u6 Z1076 6),Z1866,Z2815⟩,⟨(R u106 Z454 106),Z1269,Z2064,Z3318⟩,⟨(R u7 Z694 7),Z1439,Z2365,Z3696⟩,⟨Z907,Z1578,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3968⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4112,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),(R Z1902 u69 69),Z2849⟩,⟨Z503,Z1319,(R u106 Z2163 106),Z3380⟩,⟨(R u71 Z732 71),Z1486,(R u112 Z2410 112),Z3896⟩,⟨Z950,(R u1 Z1649 1),(R (R (R Z2699 u114 114) u120 120) u124 124),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4023,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,(R u43 Z1751 43),(R u50 Z2754 50)⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1184 u32 32),Z1958,(R u121 (R u106 Z2978 106) 121)⟩,⟨(R Z601 u5 5),(R Z1372 u123 123),Z2276,Z3500⟩,⟨(R u65 Z821 65),(R u96 Z1520 96),(R u57 (R u50 Z2490 50) 57),Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4049,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1048,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2800 u114 114) u120 120)⟩,⟨(R u65 Z399 65),(R u57 Z1234 57),(R u71 Z2003 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u6 Z651 6),(R u96 Z1406 96),Z2337,Z3613⟩,⟨Z866,(R u96 Z1563 96),(R u50 Z2560 50),Z3946⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4078,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1091 70),(R Z1878 u5 5),Z2820⟩,⟨(R u106 Z463 106),(R (R Z1291 u58 58) u154 154),(R u57 Z2081 57),Z3323⟩,⟨(R u7 Z701 7),(R (R Z1454 u61 61) u157 157),(R u112 Z2369 112),Z3746⟩,⟨Z921,(R u96 Z1619 96),Z2627,(R Z3972 u120 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4138,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1129 7),(R u6 Z1915 6),(R Z2857 u120 120)⟩,⟨(R Z526 u107 107),Z1327,(R u106 Z2167 106),Z3386⟩,⟨(R u96 Z768 96),Z1491,(R u112 Z2418 112),Z3900⟩,⟨Z963,(R u65 Z1670 65),Z2707,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4030,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1013,Z1769,Z2761⟩,⟨(R u71 (R u70 Z343 70) 71),(R u96 Z1191 96),(R u7 Z1973 7),Z3178⟩,⟨Z618,Z1378,(R (R Z2297 u61 61) u173 173),Z3519⟩,⟨(R u65 Z830 65),Z1534,(R u57 Z2499 57),(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4058,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1055 u69 69),Z1837,Z2806⟩,⟨Z417,(R u121 Z1249 121),Z2023,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u70 Z667 70),(R u96 Z1413 96),(R (R Z2355 u42 42) u48 48),Z3641⟩,⟨(R Z894 u114 114),(R u96 Z1567 96),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3950⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4086 u120 120),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1099 70),Z1883,Z2829⟩,⟨Z477,(R (R Z1295 u58 58) u154 154),(R u121 (R u106 Z2100 106) 121),Z3328⟩,⟨(R Z709 u143 143),Z1465,Z2382,Z3821⟩,⟨Z929,(R u96 Z1634 96),(R Z2642 u123 123),Z3979⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4156,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1144 71),(R u6 Z1924 6),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R (R Z551 u44 44) u140 140),Z1336,(R u43 Z2183 43),Z3415⟩,⟨(R u96 Z777 96),(R Z1505 u32 32),(R u112 Z2463 112),Z3904⟩,⟨(R (R Z976 u52 52) u148 148),(R u65 Z1681 65),(R (R Z2725 u61 61) u181 181),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4034,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1032,(R Z1794 u107 107),(R u50 Z2766 50)⟩,⟨(R u1 Z370 1),Z1216,(R u71 Z1988 71),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R Z627 u69 69),(R u60 Z1385 60),(R (R Z2302 u61 61) u173 173),Z3550⟩,⟨Z845,Z1549,(R u57 Z2506 57),Z3937⟩⟩,⟨⟨⟨Z141,Z4063,Z141,Z141⟩,(R u6 Z1069 6),Z1849,Z2811⟩,⟨(R Z443 u42 42),(R u121 Z1257 121),(R u112 Z2039 112),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z679 70),Z1428,(R u106 Z2360 106),Z3665⟩,⟨Z898,Z1572,Z2610,Z3956⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4107,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1105,Z1892,Z2844⟩,⟨(R u43 Z484 43),Z1307,(R u106 Z2157 106),Z3373⟩,⟨(R u71 Z726 71),(R Z1478 u125 125),Z2396,Z3854⟩,⟨Z937,(R (R u96 Z1638 96) u128 128),Z2683,Z3983⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4161,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1152 71),(R u70 Z1938 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z575,(R (R Z1346 u59 59) u155 155),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3443⟩,⟨(R u1 Z795 1),(R u96 Z1511 96),(R u112 Z2476 112),Z3908⟩,⟨Z983,(R u50 Z1705 50),Z2738,Z4011⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
    exact refute (finish_target 6 217 checked1 prog2 ready2)
