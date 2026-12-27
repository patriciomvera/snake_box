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
private def s2455997 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473779) (lf 286739) (lf 286739)) (lf 15906218149) (lf 128107132035271) (lf 8389500973)) (node (node (lf 87421443301523) (lf 131953610063926) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608667668) (lf 16040730831) (lf 1085498367919587504)) (node (lf 10805829787) (lf 34638576115739) (lf 990912328639266970) (lf 3227907)) (node (lf 127005875298467) (lf 140200551866543) (lf 195719646969892) (lf 3522871))) (node (node (node (lf 630829) (lf 3473789) (lf 630829) (lf 630829)) (lf 16040468655) (lf 58829979607107) (lf 69826572574823)) (node (node (lf 88520954912905) (lf 138551887888456) (lf 88520954912905) (lf 88520954912905)) (lf 11437260579666835947558) (lf 16174948559) (lf 16980582645)) (node (lf 1319071) (lf 1548349) (lf 8523604059) (lf 3326221)) (node (lf 101716705222823) (lf 104466222612640) (lf 1044962122311188646) (lf 3342661))) (node (node (node (lf 1812127763) (lf 131951596797976) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 6241755211) (lf 132507192090799)) (node (node (lf 120409073885339) (lf 138553901154406) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136297) (lf 5570617367) (lf 136904768684216)) (node (lf 15235113123) (lf 139100906021045) (lf 14967054497) (lf 3195163)) (node (lf 58827831894059) (lf 14161633475) (lf 1117020816129196200) (lf 3359067))) (node (node (node (lf 1243008891927830546) (lf 102266661453876) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 12550840499) (lf 15906611405) (lf 9372026984762365821102)) (node (lf 12684861595) (lf 136901614297241) (lf 12765570287955625000986) (lf 69826438225983)) (node (lf 1368103) (lf 69823216672815) (lf 811043) (lf 3178801)) (node (lf 1053944579064422562) (lf 6912811079) (lf 1071986469458493610) (lf 3457383)))) (node (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (lf 3288719403) (lf 128107668906181) (lf 139104127639757)) (node (node (lf 86871620378770) (lf 109963645616186) (lf 86871620378770) (lf 86871620378770)) (lf 134702322458773) (lf 14966972615) (lf 1085497268139327664)) (node (lf 10671579287) (lf 11584834533905444192282) (lf 68725718605853) (lf 3416479)) (node (lf 1035927981531660455) (lf 9371806279240076607646) (lf 56631493189671) (lf 3440955))) (node (node (node (lf 1679533) (lf 3441023) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 120410416455883) (lf 69826572574767)) (node (node (lf 7969714099905612644488) (lf 1917034) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437260579116744491030) (lf 1080978823360118984) (lf 2039929)) (node (lf 1319065) (lf 68723570860077) (lf 8523604047) (lf 3260687)) (node (lf 97318121808009) (lf 4765294659) (lf 132506789404873) (lf 3244363))) (node (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (lf 16174686381) (lf 6241755205) (lf 140203907735759)) (node (node (lf 120409073868947) (lf 138554169589866) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119897) (lf 188022797156374) (lf 208915598639164)) (node (lf 3557072931) (lf 12685058205) (lf 14832771233) (lf 3359011)) (node (lf 102816082665643) (lf 5167980613) (lf 61030076801067) (lf 3277149))) (node (node (node (lf 85772108734610) (lf 126455917625396) (lf 85772108734610) (lf 85772108734610)) (lf 12282388643) (lf 5436465223) (lf 1657386792662171728)) (node (lf 14832378013) (lf 101716973658265) (lf 122610379350219) (lf 1720444884026638398)) (node (lf 56628540137507) (lf 12819325111) (lf 7181459523) (lf 3326257)) (node (lf 4094042157) (lf 127007083520195) (lf 7584194667) (lf 3441003)))) (node (node (node (node (lf 145138219417609) (lf 3473785) (lf 145138219417609) (lf 145138219417609)) (lf 3154468903) (lf 7969930299079227113608) (lf 1135039063399416012)) (node (node (lf 13745439023113) (lf 131953878499386) (lf 13745439023113) (lf 13745439023113)) (lf 9002839869819446395028) (lf 62127843434569) (lf 203416228479026)) (node (lf 14966579351) (lf 103916399583387) (lf 14832853149) (lf 3547567)) (node (lf 31338833174565) (lf 12819308705) (lf 1612349146650951718) (lf 3277117))) (node (node (node (lf 1433759) (lf 92369177608216) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 129207314784459) (lf 69826438324303)) (node (node (lf 1269787) (lf 2080894) (lf 1269787) (lf 1269787)) (lf 828762948696850582) (lf 679955) (lf 25233924152)) (node (lf 6644097059) (lf 11658617006051033448476) (lf 14967070879) (lf 3178773)) (node (lf 128104984289417) (lf 6644359235) (lf 128108608430249) (lf 3211601))) (node (node (node (lf 14161207443) (lf 119858042454056) (lf 14161207443) (lf 14161207443)) (lf 3691421747) (lf 13758980293) (lf 131407411994799)) (node (node (lf 4093878299) (lf 139654083887216) (lf 4093878299) (lf 4093878299)) (lf 101717107974313) (lf 136903761928345) (lf 139104664527037)) (node (lf 3557138469) (lf 139100905971885) (lf 122060556402848) (lf 3375401)) (node (lf 129205167038635) (lf 13423386818) (lf 13355929156955920744490) (lf 3375461))) (node (node (node (lf 30238247673875) (lf 138550545711156) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 6375989323) (lf 132507192074449)) (node (lf 8117414157133615939732) (lf 16711622825) (lf 121510733373595) (lf 17114710206)) (node (lf 10847144912193109418018) (lf 12819292335) (lf 15504007331) (lf 3473717)) (node (lf 11879686315) (lf 126457663250626) (lf 7315742765) (lf 3375473)))) (node (node (node (node (lf 13423018121) (lf 3375485) (lf 13423018121) (lf 13423018121)) (lf 7449600047) (lf 8560262142083443753096) (lf 1135039063399170220)) (node (node (lf 10330428900450345598984) (lf 1638472) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 34638441930803) (lf 114912858317001) (lf 1859795)) (node (lf 158331889238044) (lf 855787295844221082) (lf 16980353181) (lf 3195149)) (node (lf 10920724715757726105608) (lf 12685025441) (lf 131407143297191) (lf 3547567))) (node (node (node (lf 1543675923) (lf 1245208) (lf 1543675923) (lf 1543675923)) (lf 1369155862660481064) (lf 129207314768067) (lf 110620845065368920025317422)) (node (node (lf 10404368998033204142098) (lf 138553095848026) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813353) (lf 14698569875) (lf 136905574121688)) (node (lf 11476967587) (lf 12685107357) (lf 140202699612319) (lf 3227927)) (node (lf 8560118005452542083208) (lf 15235326147) (lf 136904835670185) (lf 3424599))) (node (node (node (lf 1220629) (lf 136350717116456) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 14832771277) (lf 140203773452463)) (node (lf 6241361941) (lf 12416639129) (lf 52233044189211) (lf 139104597278908)) (node (lf 94569275629730) (lf 34638576148511) (lf 1859683) (lf 3522857)) (node (lf 129205167022243) (lf 4899528771) (lf 130307900137643) (lf 3539301))) (node (node (node (lf 3691192343) (lf 1490998) (lf 3691192343) (lf 3691192343)) (lf 11363464596172608782372) (lf 7449862223) (lf 132507057856689)) (node (lf 6375596059) (lf 1531963) (lf 120410684874907) (lf 3162371)) (node (lf 127005338443943) (lf 17114325151) (lf 7315677221) (lf 3408183)) (node (lf 11879686309) (lf 44535120437257) (lf 7584194637) (lf 3482023))))) (node (node (node (node (node (lf 141841429446674) (lf 3506547) (lf 141841429446674) (lf 141841429446674)) (lf 15906349229) (lf 114912455614601) (lf 139104396091627)) (node (node (lf 100615582834835) (lf 136351656640566) (lf 100615582834835) (lf 100615582834835)) (lf 103915996995733) (lf 13893198023) (lf 8892402629997261095088)) (node (lf 10805829783) (lf 11584834534455804051498) (lf 999919527894007962) (lf 3293443)) (node (lf 127005875364007) (lf 140200551866527) (lf 195720318058532) (lf 3178809))) (node (node (node (lf 147339658756124) (lf 3359103) (lf 147339658756124) (lf 147339658756124)) (lf 11745452199) (lf 12175256455500821782594) (lf 62129856897103)) (node (node (lf 119307280490633) (lf 139651399532616) (lf 119307280490633) (lf 119307280490633)) (lf 11437260579666835947542) (lf 14027432137) (lf 16712114357)) (node (lf 10805813401) (lf 33539064504365) (lf 6376087583) (lf 3162383)) (node (lf 128104984289447) (lf 104466222547104) (lf 1071984270166769830) (lf 3457353))) (node (node (node (lf 5570224147) (lf 136349643374616) (lf 5570224147) (lf 5570224147)) (lf 16174686383) (lf 7315497035) (lf 140203907735783)) (node (node (lf 102815008776339) (lf 139653412798566) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136281) (lf 188022797254726) (lf 2072701)) (node (lf 8338730055520019054755) (lf 139100906021037) (lf 14966988961) (lf 3244315)) (node (lf 58827831861283) (lf 8338874188302428700867) (lf 1117024664621220008) (lf 3391835))) (node (node (node (lf 99516071190675) (lf 109963242962996) (lf 99516071190675) (lf 99516071190675)) (lf 12148170915) (lf 8707854109071898132676) (lf 9372022478413690945710)) (node (lf 14832345243) (lf 12416622761) (lf 12765570287955624935450) (lf 210015244632158)) (node (lf 56627600613411) (lf 69823216672799) (lf 7181492323) (lf 3211569)) (node (lf 1417261) (lf 6912794691) (lf 1062978719843958954) (lf 3539303)))) (node (node (node (node (lf 13020446866) (lf 3408249) (lf 13020446866) (lf 13020446866)) (lf 3288719399) (lf 128106595131529) (lf 139104127639725)) (node (node (lf 100066162573463) (lf 1523770) (lf 100066162573463) (lf 100066162573463)) (lf 6936804533563976614036) (lf 16040714439) (lf 811091)) (node (lf 12819095707) (lf 105016045559979) (lf 1567303803656044572) (lf 3449251)) (node (lf 1035927981531652258) (lf 12819341497) (lf 1612349146651181126) (lf 3522875))) (node (node (node (lf 13691617436) (lf 3473791) (lf 13691617436) (lf 13691617436)) (lf 16040452263) (lf 129206509478091) (lf 69826438324327)) (node (node (lf 7969822190145161576596) (lf 1966192) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642742935) (lf 1728595) (lf 3080313)) (node (lf 2885984291) (lf 68723570860061) (lf 8523603999) (lf 3293455)) (node (lf 128104984289445) (lf 5033730115) (lf 132506789404841) (lf 3293515))) (node (node (node (lf 12013707411) (lf 100066832859176) (lf 12013707411) (lf 12013707411)) (lf 16174686377) (lf 7315497029) (lf 140203907735727)) (node (node (lf 837756402579759250) (lf 139653681234026) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 16711885001) (lf 1711436585126035516)) (node (lf 29140078370853) (lf 16980091061) (lf 14564335777) (lf 3522851)) (node (lf 129204361732267) (lf 1459208065542299714) (lf 13355938164705535475786) (lf 3342685))) (node (node (node (lf 98966516703378) (lf 128654940913716) (lf 98966516703378) (lf 98966516703378)) (lf 12282388627) (lf 6376005711) (lf 1657386792662171696)) (node (lf 12684861589) (lf 136901614280873) (lf 122610379350171) (lf 1720444884026638398)) (node (lf 56628540203047) (lf 12819325103) (lf 7181459491) (lf 3375413)) (node (lf 4094009381) (lf 127007486189767) (lf 68727060930667) (lf 3285391)))) (node (node (node (node (lf 145140367032329) (lf 3506553) (lf 145140367032329) (lf 145140367032329)) (lf 4228243499) (lf 8560226109437932765320) (lf 1135039063399415980)) (node (node (lf 31337759301653) (lf 136351925076026) (lf 31337759301653) (lf 31337759301653)) (lf 9002857884217955877012) (lf 62127843418185) (lf 2007267)) (node (lf 14966841503) (lf 105015911276715) (lf 139103053766861) (lf 3383707)) (node (lf 31339370061861) (lf 12819243169) (lf 128108608643239) (lf 3277119))) (node (node (node (lf 1695903) (lf 98966247473176) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 120410416439491) (lf 69826438324271)) (node (node (lf 50031738724379) (lf 128657491050586) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552431766) (lf 6107586627) (lf 25233924152)) (node (lf 6644129827) (lf 11658900734477227884572) (lf 17114587343) (lf 3195157)) (node (lf 6789194545579406164104) (lf 97322144410151951708749891) (lf 136905372803273) (lf 3342673))) (node (node (node (lf 12013756563) (lf 126455112319016) (lf 12013756563) (lf 12013756563)) (lf 3959857203) (lf 14832738507) (lf 140203773485263)) (node (node (lf 6241361947) (lf 138555109113976) (lf 6241361947) (lf 6241361947)) (lf 101717107974297) (lf 136354006106264) (lf 139104127525053)) (node (lf 10773132750418941878306) (lf 139100905971869) (lf 122060556337312) (lf 3408169)) (node (lf 102816082649251) (lf 13691822274) (lf 13355938164155175485482) (lf 3391845))) (node (node (node (lf 1677910035) (lf 139650057355316) (lf 1677910035) (lf 1677910035)) (lf 33538661834789) (lf 7449731147) (lf 132507192074417)) (node (lf 1302559) (lf 16711622809) (lf 122610245066955) (lf 17114579134)) (node (lf 100616656707747) (lf 12819292319) (lf 15772442819) (lf 3506485)) (node (lf 11611234469) (lf 1646665) (lf 68726792478797) (lf 3408241)))) (node (node (node (node (lf 13423149193) (lf 3391869) (lf 13423149193) (lf 13423149193)) (lf 11879702699) (lf 1663051) (lf 1957999)) (node (node (lf 88520954929301) (lf 126457259802696) (lf 88520954929301) (lf 88520954929301)) (lf 34638441930791) (lf 14027448525) (lf 1859763)) (node (lf 10805829789) (lf 855787295844155546) (lf 1135028616763637916) (lf 3244301)) (node (lf 10920724719606218129416) (lf 12416589985) (lf 1071984270166999238) (lf 3457347))) (node (node (node (lf 1812111379) (lf 119856968712216) (lf 1812111379) (lf 1812111379)) (lf 11879702701) (lf 981897982156300482) (lf 132507192090855)) (node (node (lf 102815008792731) (lf 128658296356966) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813337) (lf 119860928987282) (lf 136905574121656)) (node (lf 15235063971) (lf 16980091067) (lf 1144036915530023070) (lf 3277079)) (node (lf 8560118009301034123400) (lf 13624729795) (lf 1117024664621465800) (lf 3473751))) (node (node (node (lf 29138736029715) (lf 138549740404776) (lf 29138736029715) (lf 29138736029715)) (lf 3691405347) (lf 15906513101) (lf 9372026984762366017742)) (node (lf 6241624093) (lf 16711622839) (lf 51133398278171) (lf 139104060407996)) (node (lf 98967322140834) (lf 69823216705591) (lf 843875) (lf 3195179)) (node (lf 837765199746654370) (lf 56629748359235) (lf 129207851638955) (lf 3359079))) (node (node (node (lf 3691175955) (lf 119858981978166) (lf 3691175955) (lf 3691175955)) (lf 11363464596172608782356) (lf 14027448523) (lf 132507057660081)) (node (lf 4228112407) (lf 34638710399019) (lf 999920078253867210) (lf 3187075)) (node (lf 127005875314855) (lf 105015911309487) (lf 7315431461) (lf 3424567)) (node (lf 12685025453) (lf 1477220814650114056) (lf 68727060930637) (lf 3359091))))) (node (node (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 119310502125705) (lf 132507057873101)) (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 99517816152213) (lf 14966972619) (lf 1085498367919390896)) (node (lf 12819112095) (lf 11584834534455804051482) (lf 1810525) (lf 3326211)) (node (lf 819750800968704162) (lf 140200551833775) (lf 1892455) (lf 3359035))) (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 12175328513094859710530) (lf 62129856897071)) (node (node (lf 119309428007061) (lf 1785946) (lf 119309428007061) (lf 119309428007061)) (lf 11437233557518980268054) (lf 16174948557) (lf 16980549813)) (node (lf 10805813401) (lf 33539064504349) (lf 69825364451407) (lf 3211535)) (node (lf 101716168335497) (lf 104465954111648) (lf 1071983720075411622) (lf 3162443))) (node (node (node (lf 82814444134824463330082835) (lf 138548666662936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686313) (lf 5436448837) (lf 132507192058063)) (node (node (lf 120407194820755) (lf 131957099724906) (lf 120407194820755) (lf 120407194820755)) (lf 31339638497305) (lf 188022797254678) (lf 208915598770268)) (node (lf 1351717) (lf 139100906021021) (lf 14832836817) (lf 3277083)) (node (lf 10994520702001000833058) (lf 1613893) (lf 1925227) (lf 3440987))) (node (node (node (lf 99516339626131) (lf 1474612) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 1695823) (lf 1974385)) (node (lf 10805813397) (lf 12416622745) (lf 12765561280206010400794) (lf 210015244632126)) (node (lf 56628003282983) (lf 11732412989545260630046) (lf 6913024067) (lf 3244337)) (node (lf 3020251173) (lf 6912860231) (lf 1071985919098699946) (lf 3359083)))) (node (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 128107668971721) (lf 139104396091597)) (node (node (lf 100066162565266) (lf 126456320278586) (lf 100066162565266) (lf 100066162565266)) (lf 9002857885867424759972) (lf 16040845519) (lf 811059)) (node (lf 14966579355) (lf 105016045559963) (lf 14832853197) (lf 3482023)) (node (lf 1384489) (lf 12819341473) (lf 1612349146651181094) (lf 3178813))) (node (node (node (lf 385055) (lf 3506559) (lf 385055) (lf 385055)) (lf 16040583343) (lf 120410282221763) (lf 61030076833871)) (node (node (lf 7969822190145161576584) (lf 2031736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552530086) (lf 745555) (lf 25233924152)) (node (lf 6644080675) (lf 68723570810925) (lf 14967070927) (lf 3326223)) (node (lf 128105521160357) (lf 5033746499) (lf 136904835915977) (lf 3342667))) (node (node (node (lf 14161191059) (lf 102265856147496) (lf 14161191059) (lf 14161191059)) (lf 1080961229026328744) (lf 7315628109) (lf 140203773485287)) (node (node (lf 981871590655615122) (lf 136355548954736) (lf 981871590655615122) (lf 981871590655615122)) (lf 11511025036863824265240) (lf 14564270233) (lf 1711436585126035516)) (node (lf 3020234789) (lf 16980091053) (lf 122060556402896) (lf 3195173)) (node (lf 102815948431523) (lf 112713432342723) (lf 13355938164705535475754) (lf 3318163))) (node (node (node (lf 98966516727957) (lf 131953475846196) (lf 98966516727957) (lf 98966516727957)) (lf 12550824099) (lf 7449747535) (lf 1657386792661942320)) (node (lf 14832345237) (lf 136901614280857) (lf 121510733439179) (lf 140203773386943)) (node (lf 10846928735012546469922) (lf 12819325087) (lf 15772475619) (lf 3391797)) (node (lf 7315234853) (lf 127007486173379) (lf 8389501035) (lf 3309935)))) (node (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 8560262138234951729288) (lf 1080994218401956012)) (node (node (lf 10330428900450345598996) (lf 138550948364346) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 9002857885867424645268) (lf 1513254010252525640) (lf 2007251)) (node (lf 8191210140627843104918) (lf 105015911211163) (lf 139103053766813) (lf 3178761)) (node (lf 10920724719606218145828) (lf 12685090993) (lf 131407277777095) (lf 3309887))) (node (node (node (lf 1695919) (lf 100065759117336) (lf 1695919) (lf 1695919)) (lf 1369121227842879528) (lf 129206509461699) (lf 69826438291535)) (node (node (lf 50031738740763) (lf 131956025983066) (lf 50031738740763) (lf 50031738740763)) (lf 855784546461073558) (lf 6107586579) (lf 136905641238745)) (node (lf 87650737709102135901454371) (lf 12685107381) (lf 17114587295) (lf 3227925)) (node (lf 8560118009301034123428) (lf 13356277955) (lf 136905372803241) (lf 3359063))) (node (node (node (lf 14161240211) (lf 128654135607336) (lf 14161240211) (lf 14161240211)) (lf 3557187619) (lf 15906480331) (lf 140203773485231)) (node (node (lf 6241394717) (lf 139654620758136) (lf 6241394717) (lf 6241394717)) (lf 136901614297269) (lf 1794139) (lf 139104597410012)) (node (lf 99517145063587) (lf 9298010295745849426076) (lf 122060287901856) (lf 3424553)) (node (lf 129204361715875) (lf 13691846853) (lf 131407546245323) (lf 3424613))) (node (node (node (lf 30238650343447) (lf 102266795671606) (lf 30238650343447) (lf 30238650343447)) (lf 33538930286629) (lf 6375989319) (lf 132507191877809)) (node (lf 4228128799) (lf 136901614182553) (lf 122610245066907) (lf 140203706269886)) (node (lf 127004935774371) (lf 17114325175) (lf 15772442787) (lf 3522869)) (node (lf 12684992683) (lf 44535120453701) (lf 68726792478765) (lf 3441009)))) (node (node (node (node (lf 368669) (lf 3416479) (lf 368669) (lf 368669)) (lf 11879702695) (lf 58829979623499) (lf 62129856929895)) (node (node (lf 101715094462613) (lf 128656283091016) (lf 101715094462613) (lf 101715094462613)) (lf 31339772698647) (lf 14027448521) (lf 1728691)) (node (lf 10805829785) (lf 846779546229620890) (lf 1826911) (lf 3260685)) (node (lf 97318121824421) (lf 855787295642878112) (lf 1071984270166999206) (lf 3195205))) (node (node (node (lf 3422724115) (lf 126454038577176) (lf 3422724115) (lf 3422724115)) (lf 132503030849709) (lf 1053955576194228418) (lf 140203907735787)) (node (node (lf 120407194837147) (lf 131956831289446) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136309) (lf 6376022087) (lf 136905573990584)) (node (lf 11476983971) (lf 103916399665325) (lf 14967087313) (lf 3490073)) (node (lf 8560118009301034107016) (lf 14161600707) (lf 1117024664621465768) (lf 3490135))) (node (node (node (lf 29139004465171) (lf 139649252048936) (lf 29139004465171) (lf 29139004465171)) (lf 3959840787) (lf 14832738501) (lf 9372026984762366017710)) (node (lf 10805813403) (lf 101717107875993) (lf 52232909905995) (lf 1139544861982818492)) (node (lf 98967590576290) (lf 69823216705583) (lf 876643) (lf 3244331)) (node (lf 1053937981860438178) (lf 5302198343) (lf 1071986469458690250) (lf 3408231))) (node (node (node (lf 3691241495) (lf 126456051843126) (lf 3691241495) (lf 3691241495)) (lf 11363446580124630417428) (lf 14027448519) (lf 132506789224625)) (node (lf 6375596055) (lf 34638710399003) (lf 999920078253867162) (lf 3195139)) (node (lf 100617059360931) (lf 105015911309471) (lf 195720318304324) (lf 3473719)) (node (lf 15906250925) (lf 1477224663142154248) (lf 68727060930605) (lf 3391859))))) (node (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 128107132035269) (lf 132507057873069)) (node (node (lf 100615985488019) (lf 139650191573046) (lf 100615985488019) (lf 100615985488019)) (lf 103915996881045) (lf 16040714443) (lf 1085498367650955440)) (node (lf 14966595743) (lf 11584825526706189451290) (lf 68725718605901) (lf 3350935)) (node (lf 1035923583082487970) (lf 140200551833759) (lf 61029808365607) (lf 3391803))) (node (node (node (lf 1679517) (lf 3408255) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 12175328519692063703115) (lf 69826572574799)) (node (node (lf 6789122479188201341064) (lf 1884262) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437260579666835849238) (lf 16174948553) (lf 138555110105268)) (node (lf 1319069) (lf 68723570860085) (lf 69825364451359) (lf 3244303)) (node (lf 128105521160359) (lf 103366442483872) (lf 136905372803303) (lf 3195211))) (node (node (node (lf 10134659219) (lf 139648178307096) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 6241787981) (lf 132507192058031)) (node (node (lf 120409073901723) (lf 136355146301546) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119913) (lf 188021991850006) (lf 208915598770236)) (node (lf 29139809902627) (lf 12685058221) (lf 14832836769) (lf 3277089)) (node (lf 10994736874783114616866) (lf 4899512387) (lf 59930565173291) (lf 3195229))) (node (node (node (lf 99516339658901) (lf 119858847760436) (lf 99516339658901) (lf 99516339658901)) (lf 12550856883) (lf 5436465227) (lf 62129856946257)) (node (lf 12684894365) (lf 16711622837) (lf 12765570287405265141786) (lf 210015244501054)) (node (lf 56628540153895) (lf 11732696719070832476190) (lf 6913024035) (lf 3309873)) (node (lf 3288703013) (lf 113812943986883) (lf 1941613) (lf 3391851)))) (node (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 8560262142083443769540) (lf 139104396091565)) (node (node (lf 1253401) (lf 128655343566906) (lf 1253401) (lf 1253401)) (lf 9002857885867424759956) (lf 8781650092566125297862) (lf 679987)) (node (lf 12819095703) (lf 103916399648923) (lf 16980353243) (lf 3514795)) (node (lf 26940786663461) (lf 12819308721) (lf 1612345298024710182) (lf 3195197))) (node (node (node (lf 148439304618014) (lf 3539327) (lf 148439304618014) (lf 148439304618014)) (lf 8781505959783715651750) (lf 129206375243971) (lf 61030076833839)) (node (node (lf 7969822190145161560200) (lf 2064508) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552530070) (lf 680003) (lf 25233924152)) (node (lf 2886000675) (lf 68723570810909) (lf 17114587355) (lf 3490067)) (node (lf 128105521225897) (lf 5570617411) (lf 136904835915945) (lf 3178833))) (node (node (node (lf 10403111059) (lf 1376296) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 14027432139) (lf 131407411994831)) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (lf 12416639157) (lf 16711884953) (lf 139104664527069)) (node (lf 3557105701) (lf 16980091037) (lf 999920078052524192) (lf 3227943)) (node (lf 129204227498147) (lf 112163609419970) (lf 13355938164705535279146) (lf 3514795))) (node (node (node (lf 1237015) (lf 136351522422836) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 5302214727) (lf 1657386792527724592)) (node (lf 14832607389) (lf 12416524441) (lf 121510733439131) (lf 17114710238)) (node (lf 10847144907794660253730) (lf 17114325179) (lf 15504007363) (lf 3424565)) (node (lf 7315365933) (lf 113263121064130) (lf 7315742797) (lf 3342703)))) (node (node (node (node (lf 11275534473) (lf 3219847) (lf 11275534473) (lf 11275534473)) (lf 7449468967) (lf 8560262142083443769480) (lf 1135037413930401964)) (node (node (lf 10330428896601853558792) (lf 139650460008506) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1499191) (lf 1513271052884099148) (lf 2007219)) (node (lf 1318945) (lf 855787295844221098) (lf 16980353229) (lf 3178765)) (node (lf 10920688686960707141640) (lf 12685090977) (lf 131407143526599) (lf 3350935))) (node (node (node (lf 13825851550) (lf 109961363914776) (lf 13825851550) (lf 13825851550)) (lf 1369155862660497452) (lf 129207314800843) (lf 69826438291503)) (node (node (lf 50031738707987) (lf 136354072559706) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 14698569923) (lf 136905641238713)) (node (lf 11208532131) (lf 12685107373) (lf 140202699612367) (lf 3277077)) (node (lf 8560081976655523119240) (lf 13624713411) (lf 132506789159081) (lf 3408215))) (node (node (node (lf 7748434236364146507923) (lf 131952670539816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187603) (lf 14027432133) (lf 140203773452495)) (node (node (lf 4093878293) (lf 139654889193596) (lf 4093878293) (lf 4093878293)) (lf 12416639145) (lf 52233044189267) (lf 139104597409980)) (node (lf 99517413531813) (lf 1564735) (lf 120960776274080) (lf 3457321)) (node (lf 129205167055019) (lf 1630279) (lf 131407546245291) (lf 3457381))) (node (node (node (lf 2080579607) (lf 109963377180726) (lf 2080579607) (lf 2080579607)) (lf 33538661720085) (lf 7449731143) (lf 132507057856721)) (node (lf 2080595991) (lf 9150418326558640242840) (lf 122610245001371) (lf 140203706269886)) (node (lf 100617059377319) (lf 17114325167) (lf 1053968771877191842) (lf 3359031)) (node (lf 15906218155) (lf 40136939708425) (lf 8389533805) (lf 3457393)))) (node (node (node (node (lf 630813) (lf 3441021) (lf 630813) (lf 630813)) (lf 12819243183) (lf 58829979639883) (lf 69826572574827)) (node (node (lf 119307817394327) (lf 136352864600136) (lf 119307817394327) (lf 119307817394327)) (lf 34638307581975) (lf 132505178595529) (lf 134155586912434)) (node (lf 10805829785) (lf 855786745484361882) (lf 6376087631) (lf 3293453)) (node (lf 128104447402149) (lf 104466222612656) (lf 8781695141208057757862) (lf 3227973))) (node (node (node (lf 5570207763) (lf 128653061865496) (lf 5570207763) (lf 5570207763)) (lf 11879702697) (lf 5167996997) (lf 132507192090831)) (node (node (lf 120407060603027) (lf 136354877866086) (lf 120407060603027) (lf 120407060603027)) (lf 31339772715033) (lf 6376022039) (lf 1121530463204868280)) (node (lf 12013854883) (lf 103916399665309) (lf 14967087265) (lf 3522841)) (node (lf 1400875) (lf 15235342531) (lf 1080992019110232232) (lf 3539287))) (node (node (node (lf 29139004497941) (lf 100067638165556) (lf 29139004497941) (lf 29139004497941)) (lf 12282405043) (lf 15906480325) (lf 8855513644349823500462)) (node (lf 10537361557) (lf 136901614297257) (lf 12765570287955625001034) (lf 2089087)) (node (lf 98967590600869) (lf 69823216705567) (lf 811075) (lf 3309867)) (node (lf 1053944579064430763) (lf 56630151028807) (lf 1071986469458690218) (lf 3424615))) (node (node (node (lf 10256632915856673923090) (lf 128655075131446) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11363464594523139899412) (lf 14966989007) (lf 1085498367919587536)) (node (lf 6375858207) (lf 34638576115755) (lf 999920078253801626) (lf 3219847)) (node (lf 127005338427555) (lf 140200551866551) (lf 195720318304292) (lf 3506487)) (node (lf 12684992677) (lf 128106595147973) (lf 8389501005) (lf 3424627))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177246cc17b0b41 0x202246dc3b9076e 0x1a4435687fb104a 0x237e385881e91bb) (w 0x1c9401748e18d8a 0x1bf440b872491c7 0x5ac472c003005e 0x10cc1e148e782d2)) (q (w 0x23a61ad86e48867 0xc6246cc69b11b1 0xaa475c261066a 0x162a476c60b0c12) (w 0x23be38983e10fb6 0x23c638988090d55 0x5142bf48f38f6a 0x23de412877691eb))) (q (q (w 0x1ac415088f99012 0x1be440a871691f7 0x178a47ec0030046 0xa47fc5730872) (w 0x18742c649018df2 0x8be0bc822e9207 0x8c482c6ff0e31 0xda484c725120f)) (q (w 0x243632a890b8ca6 0x179410184550055 0xd14476490f8bbe 0x244e289802a9223) (w 0x12e448ac4b70015 0x24662b6869e922f 0x14e448dc537006d 0x247e0b382a0923b)))) (q (q (q (w 0x1f5a490c0790545 0xdb418c47d78e1a 0x249606484fc9247 0x1df4493c7f90fc1) (w 0x1f403d88e69253 0x24b640e880a9257 0x1924377492f8fa6 0x1a7418784fc9263)) (q (w 0x24d622a86d49267 0x50a49bc4550a01 0x15742e9493982c2 0x24f611680369277) (w 0x172a49fc8250fc9 0x1a7a4a0c55d0bda 0x191401b49438d46 0x5d42d785a0928b))) (q (q (w 0x15742f485cc928f 0x252e0ec85e49293 0xa4a6c48b1279 0x1bfe37f86fd0abe) (w 0x8a49ac4531269 0x1af24a7c5fb0bfa 0x156c2bf4951899e 0x255641287da92a7)) (q (w 0x255e129832704f1 0x2566352834b0dad 0xac24adc5a70d71 0x1db24aec25f05aa) (w 0x130a496c6b1125a 0x257e256851f07ca 0x1aea4b0c5630d21 0x203c414496385ce))))) (q (q (q (q (w 0x1aca4b3c7b912cb 0x25a63ab870d1022 0x1aca4b5c2db0d79 0x25be389896d9012) (w 0x1aea3c2c7130f09 0x201c3a7497185b6 0x25d63fc881092e7 0x25de406880f0fe9)) (q (w 0x20244bcc8251045 0x25f635986e512f7 0x1afa4bfc7d70ee1 0xac24c0c6a305d6) (w 0x1aba4c1c25f05a2 0xd34015498592f6 0x262640586ae930f 0xaa3bac7110ee9))) (q (q (w 0x10e4281498b8a32 0x263e4968278931b 0x1d5a4c8c24b074d 0x25a40cc497592ea) (w 0x97c16782ae92d3 0x265638487dc9327 0x1daa4cbc36f11d5 0x1d440cc499991ee)) (q (w 0x206a4cdc7770e26 0x1b24405899d903a 0x190c378499f8d66 0x268e17886ba9343) (w 0x1c343ab49a58b5e 0x97c16a82ae8e1b 0x2044493858c8eaf 0x1c4c3f8866a934f)))) (q (q (q (w 0x99c15749a99046 0x26b612583a49357 0x26be26184770dc5 0x254a4d8c33b0631) (w 0x99c4d849b38bee 0x1d0640b87409363 0x1b924dac2610631 0x1ab24dbc6e708f2)) (q (w 0x20324dcc70b101a 0x259437249bb8e16 0x26fe3e7873c937b 0x1f4a4e0c60f0055) (w 0x261437149c3903a 0x271640e876c930b 0x1c3e38788130d5d 0x271e35182e70d79))) (q (q (w 0x1b8a3c6c78d0665 0x8a401b446d88da 0x260e0bd89829393 0x1b94478c8f11045) (w 0x273632b86ee9397 0x26aa4e7c17b0b39 0x18842c649ab86d2 0x156c2c749d18ab6)) (q (w 0x27562ad858a93a7 0x237c3b749d78c42 0x276e30689c093b3 0x208c38987d10b01) (w 0x25e43e849dd8dca 0x1d56407875493bf 0x1d624f0c6350dc5 0xd2c36c47118e22)))))) (q (q (q (q (q (w 0x278e064831e8eb3 0x1b8a4f2c69b0bbd 0xc9c18249e793be 0xbc383872c93d3) (w 0x98419a828c8e0f 0x264617189908e5b 0x1b1a236c46b08d9 0xf842c549eb8bee)) (q (w 0x1e3a4f7c56313db 0x126c231478f902e 0x1ca43f587928937 0x27c601783650f27) (w 0x1ed24f9c9550fa1 0x203c3dc49f5904a 0x27de4fa87508f73 0x206231ec63d0ddd))) (q (q (w 0x27ee36289f992f2 0x188438988230dd5 0x15b42cd49fd8fa2 0x1a8c17686ba93ff) (w 0x1a8c17686bc9403 0xa3c07688ec9407 0x1692502c6d90dae 0x4a40564a0782c2)) (q (w 0x1e8e3fc87a29413 0x1b9a505c9bb0d55 0x202c3554a0d91e2 0x1aaa508c709141f) (w 0x11844e04a13925e 0x191c4a249c181d2 0x28561f5859a928b 0x155250bc34b051d)))) (q (q (q (w 0xbbc5044a19899a 0x286e1ba86f29413 0x1fec2e584dd0d21 0x244a26ec7130fca) (w 0x43c1d147e58a2a 0xd343f249138206 0x1b6250ec6d50dae 0x1f940158a1f869e)) (q (w 0x288650e860f0c1a 0xf4a511c6470d0d 0x146430b4a2588ba 0x2532513c4610056) (w 0x28a637786f306f2 0x28ae09385190aa1 0x1672516c2d70559 0x261a517c64702fe))) (q (q (w 0x5ec0dd4987869e 0x11441e94a3185ae 0x20543d24a33876e 0x1cac3e687ec8f4b) (w 0x206a3f6c02f0c72 0x28d63628a119422 0x28de2be88e10fa9 0x1b1251cc3750749)) (q (w 0xf842614a3b8bda 0x1bee37d8900947b 0x1aba470c8e11019 0x1c5c01149018592) (w 0x29062d8859a947f 0x9ea521c61b0de1 0x23bc4044a4580be 0x1734221842291df))))) (q (q (q (q (w 0x1e426344438ba6 0x2426484802e8ba7 0x15f237ec8170df9 0x29262ae8a478bd2) (w 0x292e15089bd0ef5 0x163a526c5ed0d8d 0x17b43654a4f82ce 0x294e28e84fa94a3)) (q (w 0x15f252ac4af0df5 0xb3c1d34a578792 0x296e315858c94b3 0x19aa46fc8df0fa9) (w 0x237c526418f831e 0x297e315858a94bb 0x1a7a530c7d10afd 0x10f428145778aee))) (q (q (w 0x29962ae857e94c7 0x202c38487d30afd 0x143c36c47098d5e 0x29a60c085a494cf) (w 0x1aea535ca130afd 0x186c3774a6d85d6 0x29c625c80ca94df 0x1a7a539c61f0dc5)) (q (w 0xc8413c4a758276 0x1c3e38787bc94ef 0x202253cc0790989 0x53c13e4a7b93ea) (w 0x29fe19086c894fb 0x2a063db881d0ff9 0x1fee38987fb0d21 0x2a0e3de87cf0efd)))) (q (q (q (w 0x2a162ad81690b19 0x1f7a543c56d0bb9 0x2a2e4148a89901e 0x20a4546c80f0ef5) (w 0x26543fe4a8f8542 0x26560b386910b1a 0x15f2548c1670b19 0x20a43714a938bce)) (q (w 0x1b8a385c7df0e16 0x53c4a94a9591e2 0x2a662ba894a952f 0x2a6e30e85630b15) (w 0x1b8a54ec8e10d59 0x27e43644a9f93f2 0x2a8e41287f09543 0x2382552c9551031))) (q (q (w 0x2a9e35688e18bee 0x1b12554c13d03b9 0x1c4e3ed87131032 0x15f2555c3270d91) (w 0x3245314aad8bee 0x18ac54a4a63800e 0x2ac630d8684955f 0x2ace3fc87e10b15)) (q (w 0x131a55ac4c30f76 0x23843554ab787c2 0x2ae6393802e91c3 0x12ee00280090975) (w 0x299255dca830545 0xf844ea4abd8bd2 0x2b063fc87f6957f 0x1b92561c3570559))))))) (q (q (q (q (q (q (w 0x25943ff4ac58c36 0x16fa4b2c6910dc6 0x25ec3714ac785e2 0x25be4b787da9593) (w 0xe72565c9270f75 0x186c2ef4acd85de 0x2b4632686ee959f 0xc7a569c0530195)) (q (w 0x17dc33445db8bb6 0x2b5e3cc878095ab 0x1c4e2fb871313ad 0x1b8a559cab31055) (w 0x20b63de87cf105a 0x1a7a56cc80f0fa9 0x179c3624adb84ce 0x2b7e40f86ca95bb))) (q (q (w 0x9e2570c9290541 0x1fac39d4ae384a6 0x1cee017807f0e52 0x2a063488a810985) (w 0x2b962c589f30af9 0x9e2573c3b70879 0x20543914ae992fe 0x156c2ae88ba95d7)) (q (w 0x13fc1e0843c95db 0x2ba454b4aef89fa 0xcec36c4ae9829e 0x94c128887495e3) (w 0x268e2da89a295e7 0x1bc257ac3770de1 0x1a4257bc64b0702 0x16d45364af98ffa)))) (q (q (q (w 0x2bf6325803695f7 0x2bfe1b98085055d 0xa4414680eb00d1 0x262e28b898a9603) (w 0x1b9a4dec9bd0fbd 0x1322581c3630a56 0x29ee1f086ab14f6 0x2c1607089350055)) (q (w 0x1852583c4fb0406 0xc12584c027004a 0xab2585c25906b6 0x157c1e54b0d82f6) (w 0x21e2587c57f0b06 0x184a588c2bd06d2 0x243a308c6110052 0x184e18f831701c2))) (q (q (w 0x19ac363899d0fe5 0x2c562ad858c9627 0x1aac40887f90fc2 0x229c13382ad02c2) (w 0xb5c13382ad02f6 0x2c662538686962f 0x22ac58dc24b0b6e 0x5ec4538b1d8c42)) (q (w 0xb5c1568b170c36 0x1a2c2634b1784ce 0x2c5c44c83e10b1e 0x1fe441287e10f6a) (w 0x1bc35588111012 0x5ec45381611356 0x2c5e16b8267055a 0x131458fc4ad1149))))) (q (q (q (q (w 0x22a2590c51d0a6e 0x186c486858d0ac6 0x2c8601b8b210dee 0x1ed459081110de5) (w 0x20243fc88250fc2 0x26ac03786ab1022 0x5ec453817702c2 0x22c416b8267055a)) (q (w 0x44401b4b17962e 0x1bc4379848d1643 0xcd419c806a9647 0x2c9e2dc86c0964b) (w 0x2c4a551caa30fb5 0xcec31088af0bee 0x8c412583211156 0x5ec45383a50742))) (q (q (w 0xab40bb8b231162 0x2ca613382d71356 0x2cae16b89ab0206 0xc8419d89eb115d) (w 0x99c15681a3073e 0xc843634b2d85ae 0x13c2fb8319165f 0x27c3508089115e)) (q (w 0x206c59686c10d76 0x2cac4e887dd103a 0x22b40bb8b231162 0x5840bd88a7162e) (w 0x99c16b89ab055a 0x640de4b239652 0x1a8c19b815d0996 0x1b0435d839f013e)))) (q (q (q (w 0x2c8c45585b50496 0x22b415681731652 0x99c16b89ab162e 0x4a426680ac813f) (w 0x31c08a4b17802a 0x5840d94b238242 0x2cae09b815c9653 0x8c4596c321073d)) (q (w 0x2cc62fb866b0d8e 0x51413c4b338c42 0x2cde12588aa966b 0xda59cc261062d) (w 0x76418b4b3b891a 0x2cfe31586e2967b 0x179c5a0c98b0db5 0xe7c11882450cd6))) (q (q (w 0x1fdc59888af0676 0x204440e87f91036 0xb0c31086ad1016 0x2d0e41c809f10f2) (w 0x1894017879306cd 0x58415243678c46 0x187c4ff88a88c47 0x17dc45747938c36)) (q (w 0x2d16128886493ff 0x203c0b0877b0549 0x2c960238b24968f 0x2d2640e881b0d8d) (w 0x2625a5c9f90d8d 0x5441c80790586 0x1e441c400d801a 0x9e44cc82a4969b)))))) (q (q (q (q (q (w 0x6f40dd814502c2 0x1a8c396499984a2 0x4fc09e8316969f 0x2d4e09c815c96a3) (w 0x167e26483d70b3d 0x2d5602480df00d5 0x167e30d86e10b3d 0x4a40578b250741)) (q (w 0x22a2592c015099a 0x19343358b578bd2 0x2c5a5acc6f10c36 0x132c3604b17964a) (w 0x5145944b258b72 0x1cf413c82a5001a 0x20943e7876d0eee 0x202c4048813103a))) (q (q (w 0xaec59288ad0d62 0xcd408b886504a2 0x1e41cf83a50642 0x27c43c8b171072) (w 0x1bcc29a8b3a801b 0x2d0c4588b298de2 0x1a3c2634b5b915a 0x166c0b083d7054a)) (q (w 0x187c454856d0b3a 0xcec5a04b5d8c36 0x19ac45785e71683 0x2d644588b5d1662) (w 0x1ed45ad88a70b62 0x209440d87f70eee 0x2044404881d0ff2 0x22b416186b11016)))) (q (q (q (w 0x8fc12288ab164a 0x1e400682310496 0x27c43c8b171072 0x2c5e19d86d6801b) (w 0x2d662f385f7115e 0x5ba3cec8170f39 0x1c9c12d88070e9e 0x1b8401782a70546)) (q (w 0xc8459a416f8a56 0xa8212dc39f037a 0x1e7a393c20d0416 0x279418b474f900e) (w 0x8c482876293cb 0x4a59ac235120b 0x3d440a80990e2a 0xf9400188e70df2))) (q (q (w 0x247432c88a7150a 0x12bc25884ad114a 0x1bcc28e8a790992 0xa37cc0790de2) (w 0x1be415146fd8dfa 0x1ddc3da873d054a 0x1fe441287cf0fc2 0x1ac440888091026)) (q (w 0x1be61288a4300f2 0xe8a542c61b1639 0xcec4ed8b1d824e 0x16c42b6859e96b7) (w 0x2a1430f88a71152 0x26402f81188b3f 0x1d1c38a8013012e 0x1ca439187eb102a))))) (q (q (q (q (w 0x2a52009c529005e 0x186c58c40978b3e 0x25c45585b70496 0x1cf41b083630026) (w 0xa940b088130f9e 0x20943da87770546 0x22c403c86b11012 0x6341f982b70df2)) (q (w 0x219404f887904a2 0x22b4177883905c6 0x4c564800d05e2 0x1cf4151836106c6) (w 0x204c41287cf0eee 0x22c403c86b11012 0x20e443282510df2 0xbc417782e3115a))) (q (q (w 0x6341f9800d056e 0x2c4a006c09f10f2 0xe941d082310642 0x25e074802a8027) (w 0xe7c1d081fd08c2 0xcec36b86d90b3f 0x13225aec6a10df3 0x1e415d82a51506)) (q (w 0x14bc58f4a8384a2 0x186c28e83e1156a 0x2d7e2ad86f10de6 0x209440d87f11665) (w 0x275c3ee87db103a 0x22ac1f08b5f1162 0x22642d785b5114e 0xbc45ae88af001a)))) (q (q (q (w 0xdc08380128fb7 0x2d7c2fb88a70cb2 0x123430d8b5d115e 0xe92009c6f10de6) (w 0x22ac1258afd020e 0x1bc4379848d0026 0x4e178800d1132 0xcbc19684930045)) (q (w 0x205c363866f0e32 0x1fe4392881b0fee 0x1de43be802f103a 0x6f4152852b0462) (w 0x6403c82bb1506 0x7440ae84cf1072 0x184c1eb816102ea 0x229c454859b0b3a))) (q (q (w 0x18a431086270c3e 0x22c400688990c36 0x1a5c34986c10026 0x9445ae88af0bee) (w 0xbc435d86a310ca 0x1df604f88790fb6 0x2d4c3fa8b470371 0xc5c11882450cd6)) (q (w 0x8c44cc4a83873e 0xaec54183211626 0x133c41c801900f2 0x17dc43282510efa) (w 0x1b0435d86970d46 0x1f6c04f8879001a 0x1df61788b5d115e 0x19ac363832d0469)))))))) (q (q (q (q (q (q (q (w 0x1a0422d86869333 0x2bf62a586889507 0x152c27d84550d11 0x147429088a50a8e) (w 0x2cce541861b0dc6 0x206c36385e715f9 0x1a545998827103a 0x92c17886c10d76)) (q (w 0xc8419c83370056 0x22ac125839f074a 0x1f6c00988b10efa 0x4e1788b5d115e) (w 0x27aa3bec5eb0d8d 0x15f23edc81d1036 0x132426283f70d16 0x1e4161809902de))) (q (q (w 0xfde25684c282df 0x7a411a4b338a42 0x1c7a5a3c6c70cd6 0x241238fc0230f9a) (w 0x2664197832d0926 0x2292249c6c70cd2 0xa6c4e8499989f6 0x203441186ad0dca)) (q (w 0x1fc440788250fbe 0x36413d429b8fea 0x208e19786c90fe3 0x2d4e02f832f04f5) (w 0xbc11a84910cd9 0x205440b87230ec6 0x2d4c4a787170e32 0xd841b184930bfa)))) (q (q (q (w 0x4640b744938dca 0x1ca43f587470bee 0x6343108627005e 0xa8238bc36306c2) (w 0x1bca5aec219042e 0x40411f80370a66 0xcd4475839f0742 0x1e431181b296bf)) (q (w 0x9e441c8019028a 0xe7c1d283210252 0x2d04457462384a2 0x19ac2f385f71683) (w 0x8c41228b371486 0x1db43fb87770c46 0x202440e87f9104a 0xaf4356880b1022))) (q (q (w 0x22b40068b5f10ca 0x290e04f88790026 0x29e459bc51d0de5 0x2d8629786f296bf) (w 0x1ed45af84ad114a 0x21944808809104a 0x290c17782e31072 0x27c43c8013115a)) (q (w 0x7dc0ee4a439162 0x15b421585dc96bf 0x229c45480370056 0x187c2f3810101ba) (w 0x19bc475861b0c42 0x8c411f82450cda 0x290c19a839f0742 0x2bae575802e96c7))))) (q (q (q (q (w 0x1194314866702dd 0x199e35286d682df 0x19ac59885e7115e 0x1ed439e8b6302de) (w 0x1f4c40d87f70eee 0x20743fc88250f9e 0x202c40888091026 0xdc41c8b430d56)) (q (w 0x8fc08b81210252 0xcd41cf83a10462 0x21e40068899031a 0x4c4568a43013e) (w 0x1db400686229687 0x20943bb880b103a 0x22b415e86ad1012 0x188e04f88790026))) (q (q (w 0x4a401b816f1071 0xc841d081170242 0x17dc310866f0d8e 0x1f4c0068899031a) (w 0x1fdc405881d1036 0x1ed43bb88110ff2 0x1f3c39e8809104a 0x22b415e86ad1026)) (q (w 0x290c04f88790026 0x2194311823f0462 0x49c476416f9686 0xcec4c583a10db6) (w 0x188c122816f115e 0x2194521861f1152 0x2cc4457416f9686 0x207440d839f0676)))) (q (q (q (w 0x20443fc87f71016 0x2d0c43282bd0d5a 0x27c43c8013115a 0x364364462382de) (w 0x1c64411894e9663 0xd8c0178725102e 0xaf412886e506c2 0x19ac24885e71682)) (q (w 0x188c11882450cda 0x1db43fb882902de 0x20743fc880f1036 0x1ab44058811101a) (w 0x22645a18865057a 0x290c04f8879001a 0x16320b7c013115a 0x229c30d81610af2))) (q (q (w 0x5142d586850366 0x1b1c13c825b0bce 0x1fe440d876d0fc2 0x12944058811103a) (w 0x6412882bd0d5a 0x4a443288af0056 0xcd419d8339066e 0x92c1cf83a50642)) (q (w 0x22b4006816f1156 0x5be04f88790026 0x2d4c03c87170545 0x1db43e98251056e) (w 0x1ed43bb880b103a 0x1f3c39e8809104a 0x27c43c89011026 0xbbc41c82e310ca)))))) (q (q (q (q (q (w 0x22b4006889902de 0x262a12dca430026 0x23b42ef86db03a2 0x188e19d83a3024e) (w 0x188c0d781a10b39 0x22a42b6825b115e 0x186c310861f114e 0x124a0d0c16f1486)) (q (w 0x20743b6881b04a2 0x20443fc87f71016 0x2404406880f1052 0x96e0e88316835f) (w 0x1b5c36d86971316 0x79c13c449391da 0x20543b0823503d2 0x1c9c248802f0e46))) (q (q (w 0x17a4128866b0cd2 0x124653986e501fe 0x1b6c11885e70cd5 0x124c09385190746) (w 0x22bc19d84911152 0x290c0c681a1035e 0x202c40e876d056e 0x20a440887f90fee)) (q (w 0x20943bb880d101e 0x27c43c89011012 0xbbc41c82e310ca 0x22b4006889902de) (w 0x181c01541a18026 0x74401541af8c0a 0x6bc34289e5094a 0xdc0fb822e8923)))) (q (q (q (w 0x2a0c34084a10056 0x22a2117c5ab0d0e 0x8bc453862b0922 0x290c1d181270242) (w 0x186c0d088ab0496 0x179c25286848927 0xce419b86c70056 0x207440d84930642)) (q (w 0xb8c43289011016 0x22b40b782ef1072 0x684455824b0026 0x270436c44938c36) (w 0x152436d46238dae 0xcec1d18b5b0d0a 0x92c30d8493115e 0x812249c1a11156))) (q (q (w 0x6b401580370392 0x1a1434084a50942 0x19b631f8036835b 0x106c4cc47178c82) (w 0x172c25584d70e47 0x141428e856312c2 0x239c02d809489af 0x162c1d7829f07be)) (q (w 0x229c2b189610b1a 0x94438b88a9128a 0x124426b88a8853f 0x6b445385e70d8a) (w 0x49c090829f045e 0x206c12883a3022e 0x202c40e87fd0fce 0x1cf440887f90fc2))))) (q (q (q (q (w 0xd8c37188130f9e 0x203440788290dca 0x22ac12584931202 0x20e417188650342) (w 0x290c0b782b705de 0x3444c8013115a 0x154a117c09f10f2 0xac28283af894a)) (q (w 0xce41cb83370d92 0x1b8c28e822f0642 0x202c40e881b1486 0x2404406880f1052) (w 0xbbc41c82e310ca 0x22ac00988ad02de 0xa7a117c4930342 0x4840d686e506c6))) (q (q (w 0xe8c08b8b5b024e 0x124c11788af0676 0x1cf40d088ab0496 0x1f3c3fe87e11052) (w 0x204c40e87f9101e 0x24044058811101a 0xbbc171883910ca 0x3444c816f056e)) (q (w 0x27c43c8013115a 0x43418c400d9486 0x27e08083188027 0xe820b7cb491015) (w 0x20743f341a181ba 0x8be29088a4835b 0x29ca14fc80f0edd 0x124e404849192f2)))) (q (q (q (w 0x153a26bc015015d 0x5bc35747258a3a 0x1cf615d892082df 0x2c3c12882750e4d) (w 0x1d8c3cf8331168e 0x1fac40b88070f22 0x8c38e87190e36 0x1b1c06d866b03d2)) (q (w 0x13ea13ac5f70d8a 0x29e441c4719922e 0x15b432785dc8e4f 0x111c334476d886e) (w 0x206c3fb86c504ea 0x20743fc87d50ef6 0x20a4413882b101e 0xfac2d887930dca))) (q (q (w 0x9d62fb818d07e6 0x148445284370e31 0x14742b685a502ea 0x16740b088fa8edf) (w 0x1a8458b477b8c36 0x1ed62f389ff0f3f 0x15f44eb83f50cd1 0x1fe43ea87df0fee)) (q (w 0x1b94414882b101e 0xdbc458862106ae 0xfd63da855b001a 0xbc41fa8b251131) (w 0xe9c118866a87eb 0x20e419a81290bee 0x1ab458882c310ca 0xa6c414880f101a))))))) (q (q (q (q (q (q (w 0xda443c83570dca 0x341b788b10c42 0x2d6447a872c8537 0x1ab458888650d4a) (w 0x20a440787d5101a 0xa6c457855b0dca 0x22c4455862106ae 0xa6e453800d06de)) (q (w 0x22b414d82b712f9 0x22ac310835707ea 0x229c006836f1162 0x1a0424086888537) (w 0x123423f868687eb 0x1f7e30186d68fab 0x6f40dd82011655 0x1a8c26784cb0032))) (q (q (w 0x16d435d86c107ea 0xe9a3f0c24b05e2 0x22a23f3c339024e 0x186c3158685035e) (w 0xcd409489908fef 0x2c4416188651072 0x1ff6006836910f2 0xd5c3f387f712f9)) (q (w 0x1284125836f1162 0x341b5836d006e 0x1c447347e78ffa 0xa8415183c701fa) (w 0x20a43bb857d0dce 0x203c412855b0fa6 0x202c4068809103a 0x1a1435688990bce)))) (q (q (q (w 0x92c453861b150a 0x20e4432897d04a2 0x1ff43f382ef05c6 0xd5c25087e1115a) (w 0xdac1b6803708ca 0xda443c836f1162 0x1c614d88a7001a 0x147429084831331)) (q (w 0x1b9437385050f26 0x1e6440d882f0d8a 0xa8c3bc8781103a 0x133c41c82bb00f2) (w 0x22bc43287b504a2 0x1a5435086a30d82 0xdc1ab89a50b5e 0xdbc458836b06da))) (q (q (w 0x1c4006836910f2 0x1454280429b9156 0x252c4768315122e 0x1dde21b85dd0bca) (w 0x1e0613086a51409 0x2c2423081570055 0x1e0436b86d90e5a 0x134a3c0c33b0d4a)) (q (w 0x1e4e2a9854d0252 0x141428e876f08fa 0x206c41486c50dce 0x202c406881d101e) (w 0xbe42fb82750d56 0xdac1b6803706ae 0x22bc456836910f2 0x22c430f88a90c36))))) (q (q (q (q (w 0x272c038800d06de 0x341b788b106ae 0x14843734275915a 0x203440788290edf) (w 0x22943e9c6ad0f6b 0x187c454856d0eee 0xaf44be83570c36 0x22b413a878110ca)) (q (w 0xdb401b83570536 0x21e41b788b106d6 0x22ac038800d06d2 0x1224269855484eb) (w 0x16c40d385a508fa 0x187c454856d0ef6 0x25f445682b70c36 0xb8c456886504a2))) (q (q (w 0xadc17882ef0722 0xdb401b835704ea 0x21e41b788b106d6 0x22ac038800d06d2) (w 0x16ac250868684eb 0x1c413a824b128a 0x341b5836d006e 0x1c619d8a66801b)) (q (w 0x178a13ac4990821 0x10dc27d429b886e 0x1dee1338b0c8eef 0x2d3a3c0c45115cd) (w 0x15c44a347e185ce 0x1fde2b88a2e8fcf 0x2bfa3fec6a315f5 0x1a943ac480d85b2)))) (q (q (q (w 0x206e30e89ee902b 0x2b92411c4b914c5 0x18841b348f58ab6 0x1c06380800286cf) (w 0xa381c7030005 0x1c7401140038e0a 0x1c6e38d80228e0b 0xba011c7210045)) (q (w 0x1cac017471d8e52 0x1163978044805f 0x4d2390c7490269 0x1e6c1d941358e96) (w 0x1ca640086908767 0x1a42395c7ff0d21 0x2014348472f9006 0xece3fc83b28d23))) (q (q (w 0x1123a4c7cf0f79 0x1e6439f40458f9e 0x1d2e3cc878a8e7f 0x1f0209ac7990269) (w 0x2094390478b904a 0x1e1e40e87868e43 0x2be23ccc81d0f85 0x203c395479b903a)) (q (w 0x1cce40b87328e57 0x1d6a3a6c8170e99 0x205c3d3475b902e 0x1ef640b87c68f4f) (w 0x1ce239ac8070e69 0x201c3804739900e 0x1c163f587048e03 0x1eaa38ec7eb0e39)))))) (q (q (q (q (q (w 0x1f3438147ab8f9a 0xbe3e6802e8e07 0xa3b4c7970ed1 0x1e5c01140038f2e) (w 0x1e5e1b489b08047 0x17923e0c14d12a5 0xf0a3e1c5dd03ee 0x16b435f47c78872)) (q (w 0xa3c0ff81588f9b 0x53c4ab47cf8522 0x17743e186188fd7 0x130626082a48ff3) (w 0x1b1a3ffc0270195 0xc9c2fb87eb13b2 0x200e0f885de9003 0xa3c14a826302b1))) (q (q (w 0x1a7c09d828c900b 0x15bc2cd480784c6 0x15d4131869e901f 0x20761ad86e6902f) (w 0x20962fb85ed1189 0x15f247dc55d0af9 0x251e57689018bda 0x32a4a5c8fb1195)) (q (w 0x29cc43f494f821a 0x232a4b0c81d1102 0x252e4a5897d8bda 0xfc24d8c56314b5) (w 0x16a42cd49c18912 0x17943e181da9397 0x27fe01a848513cb 0x28160ec81af0bbd)))) (q (q (q (w 0x50a517c17f0b49 0x66a521c2270456 0x21fa52dc2cb001e 0xb044184a638bda) (w 0xb2c41a4a858586 0x184a542ca851096 0x122420b4ae583b2 0x72c2f04ae788fe)) (q (w 0x2bee12c82a095f3 0x2bfe42482bd1095 0x2bfc16082c710bd 0x2392588c6ad15ff) (w 0xb1c4324b258ac2 0x157c5924b2b909e 0x2d062ad879a964b 0x229a3d4c7010f51))) (q (q (w 0x2d1e3cd8b438ab6 0x2d2640e879b104d 0x1b5436c834f11d9 0x2d66129879a969f) (w 0x2d6e47689870dad 0x1c6a5b1c5ad0d71 0x2dc47e47358e6a 0x2d9603782ae91fb)) (q (w 0x1aea5b3c2e10d79 0xb1c3564b698b4e 0xd7c1ae890896d7 0x238c2f7890696db) (w 0x122c1f74b6f8afe 0x158c315896496e3 0x2dce1ad82a292cb 0x2dd64548a731155))))) (q (q (q (q (w 0x26c25bbc7a5147d 0x52c13c4b7982ce 0x18ac4c2414b8646 0x5940b188e496f7) (w 0x2dfe259879a96fb 0x14142714b818ad2 0x2e1612486849707 0x20725c3c35f0dcd)) (q (w 0x241a4bdc6ad12f6 0x2e262c088e30896 0x1c025c1c41b1705 0x2e0c36d4b8b896a) (w 0x94c0a54b838bba 0x166a5c6c2c70297 0x159c4724b8f8c76 0x2e4e24287809723))) (q (q (w 0x2d6a5cac8ed0dad 0x2d6e5a785130a2a 0x13f25cbca651151 0x2c1e36c86d5160e) (w 0x160a5ccc14f15c5 0x24b45714b9b829e 0x244c02b4b9d829e 0x72c0e7800b006e)) (q (w 0x13c421b843903e2 0x1b3c3f285dd0bbe 0x2e7e34b86950d26 0x2dbe2ae863316dd) (w 0x156c54b86371711 0x5fc01b4b89829e 0x57c00581431743 0x2fc21b85d90872)))) (q (q (q (w 0x13ec30588ed017a 0x229c5cf86db09fa 0x186c5b788a91712 0x53c34b86950d26) (w 0xc845ce4b9f909e 0xc1c01d80b89747 0x2e963a0875b038e 0x177a5d3c1070745)) (q (w 0x2e625d4c575039e 0x145450f4b998642 0x83c10b81949757 0x29863fd8a60841f) (w 0x1bfa5d6c13d03b5 0x187c43646ff8ac2 0x14a44d74baf90d6 0x2ec62d986c0935f))) (q (q (w 0x71a5d9c9270e51 0xb1c5ce4bb58b92 0xfc01c84c4976f 0x1cac2e483069773) (w 0x2e94030803f0076 0x172638e88e30e6e 0x172439b800100c1 0x10c03f45c98e3a)) (q (w 0x182021c4c90986 0x1c143e4407f8e6a 0x10405c47358a16 0x1884455404181ee) (w 0x27e437340f7914e 0xc1426c86e68f93 0x202c404878712f2 0x11cc592872a93f3))))))))) (q (q (q (q (q (q (q (q (w 0x138426f80b70602 0xc0640f88190f16 0xca4239c6010d8d 0x2c9612c8b7289bf) (w 0x238a3e0c6010f81 0x29f25b9c35f06ba 0x291253ec80b138a 0x1fc2522c253064a)) (q (w 0x29f45b547f1864a 0x2dbe0a78b6e94fb 0x130a3f8c2530fe1 0x1bf4257879b0762) (w 0x53c0cc43b180e6 0x2eee0868500974b 0x139a5b7c63116dd 0x11042734bbd884a))) (q (q (w 0x15d434f44e189c2 0xd6c4904bbf84d2 0x2d062568b409783 0x13ea5e1c8f11159) (w 0xffc1e74bbb9776 0x253c2804bc5876a 0x1f3626887cc978f 0x130a4f5c32713d5)) (q (w 0x2acc4f04bc9895e 0x2aaa1efc63507be 0x1f6c41349d993b2 0x1d3c1e547db8dce) (w 0x2ace2ad88c28e9f 0x2eda1ecc3d91791 0x5345874bb7864e 0xf3a587c79d120e)))) (q (q (q (w 0x16325e4c3b708a2 0x254a0b1c56702c6 0x63e4e885f7031e 0xca42b3c5fd0d8d) (w 0x162c34584c28bfb 0x15fc02d86fe9797 0x2db40a785f904fa 0x4841d145f996e6)) (q (w 0x94c0a585f8979b 0x1b8c31382c5148a 0x270c4e289790dce 0xb14356880b1012) (w 0xc841d045f9915a 0x21e409482d9173a 0x20741ab82c71072 0x1ab440489790dce))) (q (q (w 0x8c3d94bcf858e 0x2f3c4564bd1892a 0x1e6a2fcc8ab0bf2 0x82c11b4bcf8ac6) (w 0x2db25e9c19b0332 0x1b945cd8669088a 0x1b6436d8b9f0bce 0x9f4190832500b2)) (q (w 0x2294287814f173a 0x25e44088ac11386 0x27145c682531012 0x2e3616386ad1016) (w 0x2e325cfc61f0dc9 0x147429585290a42 0x2f561a6898a971b 0x22ba5ebcb4f172a))))) (q (q (q (q (w 0x17e445588ad171a 0x4a416c83a08bf3 0x2f6631486e4971b 0x1f5c3944bdb86ba) (w 0x2f7e4ef8a7297bb 0x14645eb4be19492 0x17e44274b4f969e 0x2f5e3508b4e8bf3)) (q (w 0x22a455ec14f1579 0x2f5c5ba882915b2 0x2dd62fc88ab115e 0x2f5e1dd848307dd) (w 0x1b642a6845b130d 0x21ee43d850f143a 0x2f8e5a78a671165 0x12fc03d86ff0ff5))) (q (q (w 0x1dac47b82a311c6 0x53c5f1832115c6 0x94c5ed88e90c3e 0xd6c29085290a56) (w 0x15745cc8be297cb 0x2a3415184bf0e56 0xd6c5f28829053e 0x1474129852110f6)) (q (w 0x2af426e87d09733 0x21fc30f855d0bd2 0x137628e887b169e 0xae4350896b1731) (w 0x1a84129896b09ba 0x21ee5a788a889bb 0x1f4417d893f1291 0x53c55e8ae3127f)))) (q (q (q (w 0x2af25ccc61f0dca 0x2e645f1c82915b2 0x1dc43eb8abc9733 0x20e243dc87b1732) (w 0x133c350887b058a 0x2dd445788ab09ba 0x18226ec84f0bf2 0x2db22fcc0b70166)) (q (w 0x22b243dc5070a12 0x20bc5ed4b75976e 0xc14483874b11c6 0x17f426c85070a12) (w 0x149419382531556 0xfe40cb474b8a4e 0x8411983cb0cde 0x25cc02e81710b92))) (q (q (w 0x238c55c879d0dfe 0xa7c129827f0eaa 0x15fc2af85611736 0x2ef20b8cad9029e) (w 0x1e9c18085f90892 0x2b0447181710e66 0x20643c587851042 0x2e6c14f825304fe)) (q (w 0x53c2bf855f0d16 0xc9c2fb881f15b2 0xb141ae835b06be 0x189c3108a731002) (w 0x27ac40c89790dc6 0xc9c45587db1156 0x26439f87be82e3 0x241c02e86fe8133)))))) (q (q (q (q (q (w 0x19a4236844516e6 0x25e42bf8b9b04fe 0x8cc56c829f1582 0x2c4c40f88211032) (w 0x94c0a785f70d8e 0x22ac0b886e1064e 0x17ec069873480bb 0x1b1c2fe874b060a)) (q (w 0x94c4ce87871556 0xec4724197864e 0xc14099855f01f2 0x1e142bf827f0606) (w 0x207c40c8ad9053e 0x26dc0a785f70d8e 0x94c0cb882717b6 0x5c4455805d064e))) (q (q (w 0x7940e3405d89ba 0x17442741338256 0x143c30186da82e3 0x18c445788a51152) (w 0x51c1d841978dc6 0x202c4e2827d012a 0x204c4df880913ea 0xec6257879a8603)) (q (w 0x202c0ca858716fa 0x18e226ec8110e1a 0x2ee413b84dd16de 0x1d9c08c82370602) (w 0x1c7401787ef0e8e 0x94c0cb8b730e0e 0xb1c1ae835f0cca 0x1b8c19183250642)))) (q (q (q (w 0x20244fa880b1386 0x180c2b68b828233 0x18c445788a71152 0x1f1417e83210c6a) (w 0x65e41486e30c36 0x10742e8844d09c5 0x51c3908b7d0c72 0x1a2c25a84b30dfa)) (q (w 0x2db438387ef09c2 0x202408c819716e6 0xd741af866504a6 0xbec17e8323064a) (w 0x20a437187e90f8a 0x21e208cc2c70d5a 0x4640a3c839171a 0x26e41ab835b0642))) (q (q (w 0xb1c0b88b9d058e 0x15fc22585808233 0x14945b98b6d0dfe 0x16c36d850f114a) (w 0x202c4e189c504fa 0xc8c0a3814f0d5a 0xd5c1298321064a 0x2e7445782c706b6)) (q (w 0x14744578a2b13b6 0x22b40b882c70232 0x51e25285568233 0x262a0cbc2c71745) (w 0x9de2a383a30492 0xbf62f38603172d 0x53c17e82770db5 0x2dac40589c306ae))))) (q (q (q (q (w 0x1b8a13bc8af115a 0x65c45642fd8a4a 0x4660b8811904ee 0x14842568965114d) (w 0x2d3c45285a71152 0x1a8443c8a2112e2 0x464457835b04a6 0x12bc37e411982e2)) (q (w 0x9de31d859c832f 0x462180c129015d 0x1a6c4f2411996ea 0xd762b189028647) (w 0x107602d825704f5 0x137623a80ff11c5 0x15bc270c5710015 0x161e172872c89c7))) (q (q (w 0x8344e88aa30cd5 0x172631085f7042a 0x2cd22e8c90709b9 0x7ac224820b01b6) (w 0x63c36286c70cd6 0x2b044a9857d13a2 0x20ac56c8a89133a 0x156c2fb8829104e)) (q (w 0x111424a418f8c42 0x111c24a45f988ea 0x15f43eb88210d8a 0x19a457587af0bf2) (w 0x172407f855b0bee 0x1b8c23a83e10dca 0xab22fcc621031e 0x7ac2e8463985aa)))) (q (q (q (w 0x1b1c2e8c44901b6 0x26744a9857d0d8a 0x17e43fa87f315b2 0x1724371855b0bee) (w 0x17e6310818f0dca 0x7ac51f846d15d5 0x254c363866901b6 0x11244e1899d0fea)) (q (w 0x23d438987dd1512 0x3fc2e485f90b16 0x18840c786e50dc6 0x1e6a0c7c5f70ab6) (w 0x11ca2e4c56104aa 0x15b45c74473865a 0x3bc229802a8bf3 0x1c4e34a84fd0a06))) (q (q (w 0xc5a390cbdd0af9 0x1a3413c472d86fe 0xa7e56c829f0afe 0x1cce24a8b0f0f61) (w 0x1cfe2ae8bdd1579 0x26d418e822516bd 0x84409781c48e8f 0x1d2e080854e8423)) (q (w 0x1d5633489770d59 0xa9415080fb06cd 0x1f444aa88f70b1a 0x9442ad8a9702ce) (w 0xc640fa831e86cf 0x1e2e3ee858c8f0b 0x15f23d7c079108d 0xfc23d8c81f15b2))))))) (q (q (q (q (q (q (w 0xd4c01547c5876a 0xf9447247db86a2 0x16cc20c47ef87c6 0x131c565858e8fe7) (w 0x9c01286168feb 0x20060a88a648c2f 0x2df2191c64f0645 0x1bca409c58f00ee)) (q (w 0x16b41f7482f86de 0xc06267830091cb 0x1bea481c81f0d8d 0x29a4b2c55f0ac2) (w 0x14cc49849e5821e 0x44c086831a9457 0x2c3e0a787089547 0x177a5b5c4ad11b9))) (q (q (w 0x2d743724b6f83ae 0x28443634b5d86c2 0x5dc1b882b296eb 0x2e36193816e9707) (w 0x9325c7c36f16c1 0x158c4ca4b978442 0xcd418b4b998c3a 0x2e8e19d8316973b)) (q (w 0x269c3564bb786de 0x20224d3c1670582 0xde43794bb98ff6 0x179c19086da977b) (w 0x270c4e2857f04f2 0x2f9629a86f297bb 0x2f925f3c3e10ba5 0x1e441984be586f2)))) (q (q (q (w 0xbcc4a84be98e0a 0x1e455d8a7892a3 0x2fb62ae88dc97d7 0x108a5f7cad70549) (w 0x1cac56f4bf18756 0x2fce1c5829295bf 0x14843bf874914f1 0xccc382879097eb)) (q (w 0xd8c03a82a28667 0x159e196856697ef 0x2e6c5fcc4490d89 0x3f43734b9b8bfe) (w 0x2baa07ec3630546 0x14143644bfb8c62 0x6142d24bfd8642 0x300630f894897ff))) (q (q (w 0x130a3c5c1670f15 0x177a294c52907ba 0x11d42c54c038446 0x301e0eb831e980b) (w 0x1772604c229030d 0x1772605c4fb091a 0x1bc2606c4370c7e 0x128433f4c0f86fe)) (q (w 0x304e29084c49823 0x30561e3855f0b01 0x22260bc62b0dc9 0x306615682b106e6) (w 0x300a609c4ad1825 0x8741d24c038456 0x300e60181869837 0xa0260ec7a10795))))) (q (q (q (q (w 0x1b9a60fc32f00be 0x14243644c218a4e 0x30962908a729847 0x2dba613c1090111) (w 0x255a5b7c56d0ca2 0x16d436049d993b2 0x30ae2658b629853 0x30b62d984cb0d71)) (q (w 0x9f2617c2d70565 0x1dea618c14904aa 0x16323bdc2d706d2 0x104a619c165041e) (w 0x56261ac4a70b52 0x30de147829305d6 0x30e615e8251131d 0x33261dc1590519))) (q (q (w 0x3941d14c3d81c6 0x2b262908ac8987f 0x1aaa620c0e10195 0x310e2ae8bb99772) (w 0xd9a622c5210dc5 0x38c18d43678572 0x1345804c4781de 0x1a7460c4c498522)) (q (w 0xa8430d8a069833 0x2922503c35b11d2 0x155a625c6ad125e 0x1a5c1454c4d894e) (w 0x196457a428b852a 0x295e2ff8a56852b 0x16ac627c1790b39 0x1b541a289da98a3)))) (q (q (q (w 0xd0c36b4c538db2 0x314c28c898b13b6 0x315e06e80cc98ab 0xaa5c5c4b31715) (w 0x198262cc46101de 0x316e11683890066 0x5a62ec5790f35 0x2f2a62fc2eb05da)) (q (w 0x204a5e5c95513ea 0x18d434584af0962 0x27d45e584c30992 0xcac51f44c392aa) (w 0x204e36286c90bf6 0x2a5ecc20d17b1 0x318e1368c6184de 0xcf619e833f0055))) (q (q (w 0x1a2632c1d90bc5 0x30241574c67800e 0x1a3c2604c098562 0x31a62f485ca8983) (w 0x1a02635c3411671 0x6741ce4c6d8496 0xc6409e80dd02b2 0xb3c14582ad062e)) (q (w 0x23aa637c02506d2 0x31be1b48c6f01be 0x1f1620b87c50831 0x232638c2610d3d) (w 0x31ce05780ad008e 0x31d63cd87791241 0x2ba263bc9c30f6d 0xf8447a4c798572)))))) (q (q (q (q (q (w 0x31ee064850091eb 0x1b3263ec3b907a5 0x2cc414046cd954a 0xa064e2899d065e) (w 0x1b2552c5070d89 0x17b42bf40a5814a 0x31fe064831c9663 0x3206355892f0b01)) (q (w 0x320e15a81a7055d 0x2c02642c3bf07e1 0x29aa643c291008e 0x69c2e14c898bd2) (w 0x1b520d3c5a50b36 0x10e427d4c8b8d42 0x11ac23c8668991b 0x249625c892488f3))) (q (q (w 0x26be4fa8979135d 0x1b92647c2d71619 0x2b12648c62906c2 0x3ec2624ac586ae) (w 0x32a64ac6e71927 0x141c4834c97800a 0x148451e4c998a12 0x180c36a4c9b895a)) (q (w 0x327e41586e4993b 0x15fc19081450519 0x32862f6855d149a 0x1b92651c25f0c71) (w 0x94439e4ca59542 0x266e4cd82a48e7b 0x18dc37282151629 0x32262ae8c88994f)))) (q (q (q (w 0xfba654c3751459 0x9441524cab8776 0x32be09b8b00995b 0x32ba3b4c7690469) (w 0x17dc1b34caf800a 0x32c6002806a86cf 0x2dd2659c1730559 0x7642ef4cb58642)) (q (w 0x1a941a086dc996f 0x32ee09c81589973 0x1f8a65ec3750559 0x4fc0c24cbf97de) (w 0x330619386c6827f 0x3022661c2e90521 0x97c5808c87000a 0x99c1bf82ac998b))) (q (q (w 0x2bee1ad8afa998f 0x32f2664c259179d 0x13c6134cbd859e 0x285650a8036984f) (w 0x1cb25d6c2231759 0xb5c5c1472d84ce 0x31962ba8c649707 0x3142517c571145d)) (q (w 0x1a8c4b14c518c8e 0x297e2b18a5e92c7 0x31a24ffc48d13fd 0xb1c5874c698aba) (w 0x30de3518c369997 0x4620b8c27102e1 0xd432e4119831a 0x17c4400465b8cb6))))) (q (q (q (q (w 0x20062e289468cbb 0x46202ec18d00b9 0x964503411984e2 0x281e1158036928f) (w 0x2532666c0150379 0x115c1e94ccf821e 0xfc4668c415082e 0x3356094855499a7)) (q (w 0x197a66bc6a1115d 0x19543784cd9845a 0x337632986ee99b7 0x336a57ac65515e9) (w 0x4f40c34cdb870a 0x5dc1564cdf863e 0x2a6e5d98a9a99c3 0x32a5d9c55b0af9))) (q (q (w 0x17dc4484ce3809e 0x13ec07180ca99cb 0x2132673c6950a06 0xd9c43a4ce9829e) (w 0xd9e448884d111a 0x217a43ac4530879 0xda675c86104b2 0xed45124ced86f2)) (q (w 0xbc400b87f3082e 0x132c5d8854d05e6 0x24023f9c5b3094e 0x1a8c43249018aba) (w 0x2396472859c99df 0xda678c2db0559 0x12244e44cf386ee 0x44c349859d0b36)))) (q (q (q (w 0x33de20d894099eb 0x1baa54fca9f1475 0x6e267cc79b104e 0x5dc5164cfb82ea) (w 0x33fe0d7868499fb 0x2aea680c6b50a99 0x15a55dc35b04b2 0x261c36d4d03821e)) (q (w 0x924252898b1a0b 0x262a683c6810cfe 0xe9a684c6cf170a 0x16dc3444d0b8492) (w 0x343e08584fc9a1b 0x19fa688c62b10d5 0x1dba689c5a9094e 0x44c6874d1586ae))) (q (q (w 0x338e0848ce29a1f 0x22268bc6590ded 0x9b40054d19800e 0x34762d7859c9a37) (w 0xac28880bd09f9 0x144427e4d1f8862 0xeec21d4d218d2a 0x2b2c264443b8906)) (q (w 0x348e1f0881b1597 0x76a614c2f11851 0x17842ba8d25844a 0x89c0ed4d278bba) (w 0x2c52694c5e30bba 0x1f3a374c6e91516 0x144ae82d5008e 0x2bac3c64d2b84d6)))))))) (q (q (q (q (q (q (q (w 0x11dc07d81e901ae 0x30cc0ca827904fa 0x2c542c782a1054a 0x255447b87110eea) (w 0x53c2c087d10fb2 0xa8615c81670ab6 0x1672009c1130025 0x11de15885a1199e)) (q (w 0x5a3c6c8ed0bbd 0x16b4209840f09a2 0x80c100828a9867 0x155422c84a8999f) (w 0x281c15a4d2d8aa2 0x8041494d2f8de2 0x34ce3ed86d71a63 0x2cc269ac1ff02b9))) (q (q (w 0xfac2d14b318aba 0xaa69bc5a90c8a 0x42c61e4d398182 0xc5a61ec31d062e) (w 0x26dc3f64d3b839a 0xf845404d3d8dca 0xd141a1802a9503 0xce419b802a9a7f)) (q (w 0x350e32c86f09a83 0x204a0eac1d5006d 0x149c57588e31932 0x26742fe86e7136e) (w 0x20244bc8bdb1016 0x21ec57588129933 0xbf2409c35f0bfa 0x2f6c64c88130c4e)))) (q (q (q (w 0x202c404899d12f2 0x16745b885a085fb 0x1f6e30687da9027 0xa3243dc6d90daa) (w 0x1c2c4d84b7182aa 0x21408a470b8c56 0x77a08ac11f070e 0x25fc3f5411f83ea)) (q (w 0xd0c12d41df957a 0x280c26885be92ff 0x10c40154a019402 0x326627e84fb0182) (w 0x35161a483470055 0xa3a6a3c17b0561 0x18cc5fd4d4980ce 0x17740a081da97f7))) (q (q (w 0x91404b41418bc2 0x25e178839f0742 0x9b4126860303b9 0x38c62383190436) (w 0x311e23081fd0056 0x404137850f0199 0xac0fb831b062e 0x118462383a301d2)) (q (w 0x994131800a988f 0x347e2988d1e9a97 0x21e4453877b109d 0x564145477b9116) (w 0x285e3528a169a9b 0x9326a7c47d07dd 0x60c50a41f983f2 0x3c4b44d518b3a))))) (q (q (q (q (w 0x25d40ca49698596 0x354e012815892eb 0x3382580cb0100d2 0x1a2670c25f05a2) (w 0xb445864d5581da 0x10e46944d5784be 0x356e32186f49ab3 0x3576328864f006d)) (q (w 0x357e1b98371006d 0x323a6b0c21f0d09 0xda418c4d6388ee 0x359e16b8d469acb) (w 0x23662d883e911b1 0x23f26b4c64b0de1 0x55c14548fd8166 0x28662538a189ad7))) (q (q (w 0x352267dc15519f5 0x9ea6a4c02b1a8a 0x183c333492d925a 0x16ac0dd4d6d86a2) (w 0xdc41d24d6f8496 0x2a6a6b9c23f1ae3 0x11742ab4a9b8ac6 0x18bc2c64d7588ae)) (q (w 0x12dc6464d7782ca 0x35e64b78b14991b 0x35ee013802906a9 0x35f6084804f0119) (w 0x1cd26bfc4470e69 0xffc2474d8183d2 0x360e1e983d108ae 0x13fc34a830d0db9)))) (q (q (q (w 0x10a41e94d8589f6 0x2af44274d859b0a 0x22a45f088aa9b0f 0x2f844644d899162) (w 0x32026c5c8cf11ae 0xba40344d8d8aba 0x3622174c28d0526 0x115c2a64d8f8a3a)) (q (w 0x241e883d30812 0x364e19d86dc9b23 0x28cc6328d8f1b21 0x15f26c8c36f078a) (w 0x6226cac6e713be 0x365e0a1818986d2 0xa826ccc5710d3d 0x216c442887104a2))) (q (q (w 0xbac5b842a19182 0xa4c2c3806896e3 0x25f466588729b37 0x231a6cec8d510ba) (w 0x2b644dd86ab1002 0x36746cfc6e71052 0x366a6d0caed0542 0x1b741b48da114ea)) (q (w 0x9b417c800506ae 0x368e64088d494eb 0x368c6cf8c8111a5 0x50c0a2815f1972) (w 0x14dc53a86930312 0x13ec18a830d0a3a 0x9b401a83570a02 0x360a0c4cc6515da)))))) (q (q (q (q (q (w 0x235a53ac5370c92 0x16344534d9d9b3a 0x5846ce8c9f124e 0x141ab8d9b0286) (w 0x368a64fcaed04da 0x186c64f814513ba 0x13fc6c18315061a 0x319457683571b0a)) (q (w 0x16dc0c486950d32 0x9c01483d10b52 0x28cc53a83c507a6 0x365a4eec0091b22) (w 0x3682185c26d0616 0xc2c36e8d9b06d2 0xbe401a800506ae 0xc72185c51d04da))) (q (q (w 0xc2c0af8139066a 0x1a5453a89dd09ea 0x16a42db81890d32 0xf44013802918ca) (w 0x241e283d31466 0x22b20c4cd9104da 0x2f0c373430b8d56 0x327e2d983d093bb)) (q (w 0x6266c880090312 0x235c355892f1295 0x277c400492f91aa 0x231c45f88d3182e) (w 0x36161c786849b07 0x3646463890111a5 0xf844a58c770991 0x31de45188d71186)))) (q (q (q (w 0x2004435814f10a9 0x221a6cbcaed0b02 0x365a3d7cc770f5e 0x20a43734c7795b2) (w 0x13fa3d7c7af18ee 0x14b427f4d9f8a6e 0x241e980270196 0x6240198a33000a)) (q (w 0x3686167828c8313 0x158c2c64da39a8a 0x369652488c88b1b 0x15f24f4c25313d1) (w 0x36944674da7904a 0x369e4e18da59b4e 0x22426d4c0df0195 0x1a740a14dab831e))) (q (q (w 0x272406582250a02 0x13fa6d6c005006e 0x36b46d7c1130216 0x36c600483d09b5b) (w 0x204437386ad11a9 0x36ce3e887d712f2 0x32046c1cd8311a9 0x36de57681451b6b)) (q (w 0x5141ab8aed1b69 0x271c0af4db58daa 0x1a545178db50b72 0x8b42ee8cf30a02) (w 0xa400280370196 0x28cc6d780271b5a 0x102400483c507a6 0x36b60c48db107fe))))) (q (q (q (q (w 0x177a02ec05d10dd 0x13ea6d8c22d044a 0xf4c5198027178e 0x240028dad0d32) (w 0x1f444aa835c978f 0x2344443894b02ce 0x217446b88c31196 0x36d61b580369b5b)) (q (w 0x14026dcc4ff018e 0x17a44674dbb861a 0x36926dec8251192 0x3696373882915b2) (w 0x36d26dfcaed1b5a 0x6245198db90226 0x74c0a14189978e 0x221c15e8c4a978f))) (q (q (w 0x36b26dac8cb11a2 0x1e46914db986e2 0xffc1da83d09a47 0x370628e8a0c87ff) (w 0xf526e1c4570d09 0x1ffa6e2c40708ae 0x1ffe1e883d5000e 0x6ca4a5c94b11ad)) (q (w 0x63c4664dc79b6e 0x372e41286c69b93 0x37364648a47119d 0x36965768da51161) (w 0x1a126e7c3910aad 0x374610f822d1b8a 0x22b43558da71015 0x36566ca8d9c9b4f)))) (q (q (q (w 0x5646ca8bf30f9d 0x31f400580290092 0x1564349869b0ade 0x36a25f9c357078a) (w 0x36d44394d958092 0x2fcc2d24da991aa 0x2094114822d07fe 0x1ffc2d883c51b16)) (q (w 0x371c2de48258062 0xd5c1e28dcf104a 0x147410f82291b8a 0xc43ff840b0812) (w 0x16b42dc8dbe904b 0xddc1b8882517e7 0x14741ab83c51ba2 0x245c28087ff09f6))) (q (q (w 0x20960188a330312 0x284c4658a4911a1 0x291c4664a1391aa 0x2b644dd86ab118e) (w 0x291e50986e71052 0x209436d838d0aad 0x245c28087ff0812 0x371451981890062)) (q (w 0x20964ee892e871b 0x14dc38c49dd8a3a 0x14b427d4719806e 0x36bc01b89171b6b) (w 0xe360c4838d1466 0x20a44dd86ad1b21 0x36466d9894b0dce 0xd726d9c36b0719))))))) (q (q (q (q (q (q (w 0x36bc38c4dbf82ce 0x245427d47199466 0x371e5198915924a 0xd5c1e289dd1229) (w 0x1eba48ac7191466 0x35f45aa82a1014e 0xe4c1b487e11b0a 0x12340ac851d0d0a)) (q (w 0xdc014850109f6 0xf441ea801b096e 0xf142d985b50b4e 0x28cc6d78dc506ae) (w 0x36cc48a871905f2 0x2a3d7c189071a 0x2fcc1e84d858192 0x2ffa5f9c51d078a))) (q (q (w 0x12346d28bff8b5e 0xda45f980370772 0x24543d78dc70a3a 0x6241ab83c50e32) (w 0xe345198daf07fe 0x1a546dd47199b66 0x28cc38c86d50db6 0x312c448438d871a)) (q (w 0x22238cc88f1126 0x157444747af809e 0x25f447a88c2922b 0x21a247ac8d71146) (w 0x33a44304bf39a22 0xa4612f829099d3 0x1baa688c3b70015 0x348c4554da58c56)))) (q (q (q (w 0x21e444c88a71072 0x2a2c52f4d239152 0x21bc12983049b67 0x2ebc4394dbb9126) (w 0x235402e8858975f 0x2c46588805d9126 0x22144608b7910b5 0x12e463d4dc79192)) (q (w 0x249468884fa98f7 0x8b457c8d269a23 0x31f40148d2695f3 0x245c27d89ff091a) (w 0x28cc6d78af9006e 0x234c6e488be9a4f 0x2e140154dc991aa 0xe340c48d269b9f))) (q (q (w 0x12e43bb80369a4f 0x1a6418a85e28eef 0x2a6e8c4fb09fe 0x14026e9c22d11b6) (w 0x17742f08699062a 0x31ec6e88dd31676 0xe340c48a331b5e 0x42c06541899a4e)) (q (w 0x1b146e6438d81c6 0x33ca693c9c3133a 0x12dc28181130a6e 0x28da679c007071a) (w 0x37466de8a3795da 0x1c1c684b70a05 0x374e0c48a33144a 0x36f436287c91425))))) (q (q (q (q (w 0x147428283570d0a 0x32023e4c21f045a 0x216c3858d910322 0x15742d485b71182) (w 0x232446b88d31b16 0x64628e83570f92 0x233c6e689fd1181 0x16b46dc8aed1ba2)) (q (w 0xd5c0c885b30b72 0xda0c8c51d0a0a 0x44c0c8870b8a5a 0x28cc1e28cf31ba6) (w 0x11741ea8a251b8a 0x204418541918312 0x27f62c087c98fae 0x6460c4850f0321))) (q (q (w 0xcc08587810a05 0xe361c6850299e7 0xe22693cdbd1a4d 0x8b46b04d8b806a) (w 0xdc2ba829a9ac3 0x27fc01b429b839e 0x11745128c7d0012 0x374c2748af90226)) (q (w 0x2a0c8c1910312 0x97c6d14af98286 0xe461c885549b47 0xa4a6c5c0331b15) (w 0x23526dcc0ed01de 0x26ec4bc86ab0dca 0x1a26e8c81f1032 0x374e149828d05a6)))) (q (q (q (w 0x222c458817110c9 0x375e288802a9bab 0xe3600384390719 0x1a7c40b82650015) (w 0xe3625b838c9bb3 0xa34145826500d1 0x377651281889bb7 0x21c4442873d1089)) (q (w 0x3786136815a9bbf 0xf3a679c11319e5 0x2ab446b4de38b6e 0x19242474aad91a2) (w 0xe041c180370a6e 0x27761ab89dc9bcb 0x27746d8866d11b5 0x37941dc83c50226))) (q (q (w 0x37741db83b51b8a 0x123c01b466d8322 0x27761028d610ce6 0x27724f9c9f316f1) (w 0xc3401588ff1b6e 0x140c28880c7062a 0x12dc1ab83c50cda 0xedc1da8dc51bca)) (q (w 0xf542d481911bba 0x2772186c18908ba 0x12340ad8503062a 0x28845c280370d4a) (w 0x12dc0048cf306d6 0x37146ee83b5076e 0xd0c22e83d50b6e 0xc340c881890fca)))))) (q (q (q (q (q (w 0x19b60e885e28687 0x62418687e50686 0x37741dc83b70322 0x22ac52488a8861b) (w 0xc341e283438f92 0x140c0898b3a861b 0x178c6d888db062a 0xc561dc83b7096e)) (q (w 0xc360c88ddd061a 0x2776112821f0409 0x371a524c2611bc1 0x2bb451b8d270fba) (w 0x123a51bcdad1b7a 0x349e01b8b3b8a5a 0x141456d879f146d 0x28da6d6c4b706de))) (q (q (w 0x36b43508d2706f6 0x16e42d6836f0cb6 0xf141ea8dc50b66 0xc340c4845d0a0a) (w 0x33cc1dc83b5076e 0x6446ee8315096e 0x646173828e8313 0xc3645e862b1189)) (q (w 0xc34310861f1175 0xc561218684861b 0x624379891d0c96 0x247251bc3d1080e) (w 0x21c248ec6f31ad2 0xd6c6c14cf3829e 0x13ea693c8931106 0xf3e5e483cf08ba)))) (q (q (q (w 0x223c674855d0b01 0x21fc53188fa99d3 0x2406480888e94c7 0x2324442862b11d1) (w 0x15326c1c8951182 0x28ea6d6c409080e 0x232c46b894b11be 0xf3c5128dac91bf)) (q (w 0x298c1ad89009b6f 0x22541ad88849203 0x360c48086e694c7 0x202c40489c312f2) (w 0x371e69386ab1b07 0x360c6eeca850d59 0x60c15a4d279a4e 0x202c4e189009b07))) (q (q (w 0x24066c886ad14c6 0x17b440e89df11f5 0x224c46388d31106 0xb3c1218b2c93bf) (w 0x235c4658d9d149a 0xdc4a587d71042 0x90c01b482195da 0x20a415b89b8965b)) (q (w 0x186c50386e30566 0x338c01b82430d0a 0xf4c28080270a3a 0x14c429688210f02) (w 0x279a159c3c5144a 0x234c45f88010c56 0x208428e82b3118e 0xace1e285310a5a))))) (q (q (q (q (w 0x255447b84c10b1d 0x1f440b382c10e42 0x230c42e888704b2 0x235446b894b12fa) (w 0x31ca260caed112e 0x349c15b88218252 0x20024a5c4c11202 0x234c44188bf13e6)) (q (w 0x13044a588c710b2 0x101c2d485b70566 0x14c41e884090816 0x6241e28db70a3a) (w 0x28cc27d42b3946e 0x4360868d949297 0x2b8c585814f1095 0x270c4e2878719d2))) (q (q (w 0x26e61ad887892fb 0x22b457f897d1311 0xe5c15788b110ca 0x1b5436d86a50642) (w 0x338c05880530aae 0x28cc0138501129e 0x102420385b707a6 0xacc512894b07a2)) (q (w 0x14e51b8189078a 0xace27f874b0195 0xab4005817d006d 0x5f404482b492fb) (w 0x25f4005803705b2 0x13020bec5310a5a 0xacc28e817d1b8e 0x16a42db8a21004e)))) (w 0xf446e28a330812 0x1a7425c8a2507a6 0xf1451b80530d2a 0x538312)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,224854557343762),(6,1532073),(9,1004406083547447455),(17,224855228514332),(23,222656339492894),(32,1270064574820999191),(33,103373414390132628451999768),(34,129660319644891343849947155),(41,5030634340139807301380159997231290),(46,76775940211555689762717816),(56,139104597270715),(63,2804103272982229721106),(75,9187473956387943841961),(76,12654718653737749102600),(79,7010609527555859161247),(82,977382836045840533),(123,131956831412335),(126,115463853326510728799469599),(134,122608030015637),(138,9408839377325133086873),(140,9150157052351189786665),(143,1053946229137195179),(153,1342130966160039973),(154,130869835760325128897200163),(159,819753550150434983),(160,71939794188730202393526444),(163,1085488470972539040),(165,11363460092572981370921),(177,1612349146650714147),(183,563016481123041336),(184,1080956278068961333),(196,1062977619862528191),(199,69827377897575),(200,9187577530382676279444),(203,216059605172242),(208,855787295642722459),(211,614090803816416128958354473145),(214,3416427),(215,132507057873052),(234,1058459173606678686),(239,37783101309035419548426281),(252,1080961229026295973),(263,10920972421984172711972),(264,1342104577746755623),(279,14630772831),(301,8670825501939333480621),(314,65289632134584929007206536),(315,8892389116999288766630),(320,15385147538217070002205),(325,846777897163456660),(328,9002839870919159349396),(330,17114652847),(333,71335294313361752313847966),(335,15532644931812305838116),(336,623991299749885082857206480954),(345,4503239691824614955637820892610706),(372,604171565363310550058253123730),(382,13909417057456738754619),(384,1121497472553877640),(389,3080440),(390,1080992568865448047),(394,1085498367919390895),(401,581901641568073349944506171554),(409,4575134837390646280220),(414,112162871140533),(417,136355549888580),(430,1612350796187099174),(435,594280738954618916048625680437),(454,71032583252144118314819770),(456,999917878492258489),(471,1085489570752602272),(472,229254751608882),(473,128451984265228652957433923),(487,8191340772507579359426),(492,188022797180995),(495,4685936919366223913033),(506,1085497268139319472),(507,188022797328454),(511,15637995717),(526,11363464596172608577555),(537,68312389428000567644946627),(541,119860459299015),(545,7343049350197241128486661276581930),(566,210015244394575),(569,208915598319661),(571,574474002033287802400930152614),(572,1657386792527847503),(584,1860056472676556894),(585,1697926886091219038),(589,8707854108522142318788),(605,14631461027),(609,124826276812127627878146073),(619,65289410679062857581273236),(622,1765463285496799278),(623,208915598368813),(624,127008828309650),(625,15504007314),(660,1540300897052647497),(691,1711436585461260333),(699,73753109108662251763941538),(707,1098981125563646105),(710,1612349146919657510),(719,1067474620473901240),(740,229253677752355),(744,235236717609276733838900707365),(745,1540276157235519513),(749,71032767638504118662086810),(764,1085496718383702214),(766,1711436585461309485),(776,138554573168874),(777,71939757254703061325463722),(779,138554371817629),(785,1139544862318100641),(796,9187334333254019203238),(798,140203907703006),(813,1144046262788374758),(814,195720250826797),(819,139104060145845),(822,8707921672961711890605),(840,237501088940082),(870,1616860992951255100),(884,4685968447312394436646),(892,1139544858895540408),(893,213859441066002),(894,216058464321554),(895,26374594578),(896,218257487577106),(897,222655534088210),(898,220457182003228),(899,224855362748446),(900,544994935116857380),(901,122610244763806),(902,3481897),(903,23019331640),(904,3547433),(905,9039904515644164767898),(907,132507192090782),(908,74962256307206961366515768),(909,217708402933788),(910,220457316237342),(911,222656205258780),(912,486442641329258546),(913,999920077648904267),(914,990910679237263455),(915,1540314641753325623),(916,233103042428978),(917,231453774987314),(918,1148521271623344298),(919,235302065684530),(921,881445951957044213214049804316),(922,418884248469340188),(924,3252503),(925,23576045938027306682605586),(926,1396149973036736537),(927,4169446090902021226537),(928,3219739),(931,586854307718535750471763902618),(932,3514711),(933,8191345279406278172827),(934,3219749),(935,1787970838340345922),(938,4464621033075992297528),(939,1121500773102297238),(940,139104597278901),(941,3219755),(948,1841999188716781608),(950,1062978720179642575),(951,210015244476478),(954,3547445),(955,71032583247640517277892755),(957,56078985773096),(958,1711436585461702716),(960,128656686538949),(962,855786745484386458),(963,3416379),(965,15348186521916783648809),(966,9335124487216131555484),(967,3219773),(969,1117014768144220360),(971,139100771770522),(972,3416411),(973,229254751731762),(974,3219781),(975,139104932954299),(977,3481929),(978,3187019),(979,3219787),(980,181973603860498),(981,3318091),(983,86871821713559),(984,209464213651524),(986,207266465407038),(988,3449175),(990,3219805),(992,1603350193733214249),(993,1071985919098699949),(994,70126184012814281074090120),(995,71032730817084561135534275),(996,2924792),(998,9187577554023518503065),(999,73751264213560905136619668),(1001,572023679236948024),(1002,1085495068512084144),(1003,3481957),(1005,1139543212782231733),(1007,1139544862318485692),(1008,136901748498596),(1010,139103053766828),(1011,1121523314097201315),(1013,11363757331797856657449),(1014,33854018603831621241389086),(1015,3800349060048760324114),(1016,11363613216609780801565),(1017,136905372713161),(1018,3800470677032324612118),(1019,1085495069048692899),(1020,76171182144862937689981130),(1021,227055728476210),(1022,136905372377257),(1023,900828239852978331),(1024,1603407919570575428),(1025,8781713157805590323373),(1026,73751411801025943231070356),(1027,9002956967258451517603),(1030,100617260621977),(1031,1071984270166769859),(1033,8560329705973391835302),(1034,16980345013),(1035,1099007515789009059),(1037,1612350796187099209),(1038,1720444882952609847),(1040,7969822202240125051016),(1041,70730351788226115544768659),(1042,76776087821563458964979774),(1046,188574767890526),(1047,17114579131),(1082,1053963822665654466),(1085,1139544862318362805),(1132,8523301092793580413097),(1133,1071986469458452675),(1134,544989436484976690),(1135,9372081025201866506308),(1136,68727597834332),(1137,215509513912350),(1138,616566079173800136168311373990),(1139,31132717844420014532444178),(1140,1720444884026351671),(1141,104466155479194),(1142,139104127639708),(1143,1697917539571220553),(1144,3137657),(1145,2809977),(1146,628949710917721065656746360900),(1147,3383607),(1148,3088695),(1149,195720318378052),(1150,27505866598602031528951835),(1151,1062978719374139562),(1152,345768760504157697594550693127412781711416),(1153,230905831325756),(1154,167680623869980),(1155,216059135492124),(1156,2878034374362090684444),(1157,1148549312391004318),(1158,140203773485214),(1159,8781708649255677542556),(1160,1139541013624758459),(1161,103365905473687),(1162,128655343509562),(1163,14698569890),(1164,1099007517198532786),(1165,1148540515224240286),(1166,140203907571902),(1167,93695551328666912121307177),(1168,11437260579666835947545),(1169,846779546229530778),(1170,999920078253678739),(1171,3481959),(1172,2941239),(1173,3800380596242677555223),(1174,4464382312605236477972),(1175,9372081032905695936580),(1176,140203907596495),(1177,8191345281054270775475),(1178,139104597156043),(1179,8744747603266966757530),(1180,8338730055519884828711),(1181,1630363545428901930),(1182,131405465510046),(1183,107900798860221099312390203),(1184,1630371791967707210),(1185,1121520566123536562),(1186,132507192058014),(1187,7748648061243099940566988172492855),(1188,1630365194897940522),(1189,999920078253867205),(1190,131404995747998),(1191,1004404981955256466),(1192,16712106137),(1193,195720318345252),(1194,3383655),(1195,11363757331797856657444),(1196,16980476085),(1197,1121530463808970968),(1198,1121496924677259414),(1199,188023401308239),(1200,115461271264294843655635003),(1201,16712007861),(1202,26106159122),(1203,3137879),(1204,4464440851153048338457),(1205,136905573990583),(1206,27649843256),(1207,24093073464),(1208,136905574121655),(1209,3252519),(1210,13909097259547165507620),(1211,3088753),(1212,3383679),(1213,4686017981958144327735),(1214,510089936098419493731738828946),(1215,9335110951675620638893),(1216,1121523865061073065),(1217,1040432131384615062),(1218,572023680512278584),(1219,16980213949),(1221,16980353196),(1222,8670969634171383210138),(1223,4464382312605236477988),(1224,1085470876437389472),(1225,104465887043734),(1226,33249260510079333622497321),(1227,140200283381914),(1228,999920077649821786),(1229,138665908974841367788668502024),(1230,3416445),(1231,563016480049299512),(1232,140203907670206),(1233,136905574195369),(1234,136905574113449),(1235,4464607518428148195369),(1236,1724940787072729136),(1237,102816686727318),(1238,1085471976150343840),(1239,227057674633295),(1240,1612358492768493606),(1241,1603350194404778020),(1242,855787295844245658),(1243,210015244378174),(1244,100064081469499),(1245,3449209),(1246,197370860912702),(1247,3514649),(1248,126458804101314),(1249,3416421),(1250,3416373),(1251,16711876789),(1252,113262516822174),(1253,8892402627248079315142),(1254,140203236507855),(1255,8781695141208057634985),(1256,1612358493171146790),(1257,196819494158374),(1258,196819964190790),(1259,1612358493171146822),(1260,4612100382032457539620),(1261,139104396091548),(1262,8707723493685574607012),(1263,5111781309108729951427243186831428),(1264,1720444883556876367),(1265,8080529691030267969683),(1266,57732997009081030029770888),(1268,11585118262331840045082),(1269,1711436585461309493),(1270,1612349146651181129),(1271,1612349146919657545),(1272,2877975834164675854366),(1274,3383639),(1275,2810153),(1276,933445176447453751115191377970),(1277,210564866211932),(1278,136346019069988),(1279,8670987650768714547362),(1280,9187559539073910898841),(1281,136903694655641),(1282,72846562340430663319314588),(1283,131405465313438),(1284,972870438513459336),(1285,3448953),(1286,69827109306430),(1287,3407993),(1288,3121273),(1289,9372063014109139943492),(1290,71939646596776409353797790),(1291,1139511872942653588),(1292,1085489569477165209),(1293,17114579127),(1294,139104597410011),(1295,139104597278877),(1296,139104597450971),(1297,8892375605649106927791),(1298,14832672962),(1299,130307833176236),(1300,17114579143),(1301,17114734799),(1302,855784546461098150),(1303,1071983718196175011),(1304,8560329682332281020552),(1305,1663173),(1306,68727597793372),(1308,1148519072331595936),(1309,208915598762076),(1310,1540287703718445129),(1311,213310356422684),(1312,8781690634857973596329),(1313,8818561578617231671459),(1314,11363460092572981239833),(1315,628948502213280338233354911806),(1316,102816351060133),(1317,38387453335714659312222246),(1318,208915598762044),(1319,13208332681418425950249),(1320,1711436585058926652),(1321,990912328639266911),(1322,213860581916690),(1323,1603350193397932105),(1324,846777347407741088),(1325,89464975092337560468619289),(1326,196271215042620),(1327,1612358492768493638),(1328,486442641329111076),(1329,9297996782744386895935),(1330,195720318378020),(1331,139104597270716),(1332,8781690634857772146851),(1333,66527702040612),(1334,1121530463204581545),(1335,17114579055),(1336,8080624266071344644251),(1337,1720444884228071518),(1338,631422266413344862086385672386),(1339,11364045560524539576356),(1340,1540282755110592537),(1341,544992186069491734),(1342,4464364296557258154004),(1343,208919893876828),(1344,3800470683630199971890),(1345,1085498367650930864),(1346,819747501359702073),(1347,1071986469458731210),(1348,3449191),(1349,3137895),(1350,3449143),(1351,14130485214428430483494),(1352,13208364209366475661353),(1353,195728975347780),(1354,69827109437534),(1355,1603340847884443689),(1356,1071985917487964323),(1357,4169446102448839639090),(1358,563016481123303480),(1359,4686036005155968368732),(1360,210564866080828),(1361,1004406083547381919),(1362,1711436585126027341),(1363,563016481458847800),(1364,1053937981860438183),(1365,1711436584052023349),(1366,107603770026730496950288452),(1367,572023680311025758),(1368,1085497266528452719),(1369,139653412798563),(1370,4058747620860099182662),(1371,1540287702913064982),(1372,217708537167902),(1373,12655038424156780027926),(1374,1603343596931948585),(1375,196819964190793),(1376,3481969),(1377,828762948696850495),(1378,210022761488511),(1379,9187559540726466937017),(1380,207266465562715),(1381,197368645992470),(1382,7010609521507941220505),(1383,1062978719843696751),(1384,140203505017054),(1385,837767947586076827),(1386,1657393389933281360),(1387,3547447),(1388,3449189),(1389,1099002567986733239),(1390,208923115102300),(1391,37782916801080429493321778),(1392,13245041498890372005926),(1393,11363464597822077575204),(1394,71939757254703061325463715),(1395,8560293671679284551816),(1396,32644797429120939409686569),(1397,213860246470686),(1398,15705358435),(1399,70730351792736862132076698),(1400,139104597278907),(1401,102266795630643),(1402,17114685615),(1403,140203907309743),(1404,68311466946661350978650258),(1405,11437553315291949621286),(1406,8892393620597976203425),(1407,819754099503210553),(1408,4949363559935925738530310989193362),(1409,210015244181535),(1410,9335151491219226722459),(1411,9335151501666667946194),(1412,131957302050973),(1413,11585127268431583174682),(1414,8523251547150365376681),(1415,4464598508477295796265),(1416,931007685482817522414038450344),(1417,4612194985665668546608),(1418,196819964190758),(1419,139104597409979),(1420,1085498367650898096),(1421,132507124703401),(1422,104466222547101),(1423,1785939),(1424,122609372348567),(1425,8191340761511590355094),(1426,11437553315291949621270),(1427,1121515067961442473),(1428,17114316974),(1429,98967321780281),(1430,132504977023134),(1431,208919893876844),(1432,195721459228708),(1433,188025011920966),(1434,2804125800877313556508),(1435,17114316895),(1436,855787295844245674),(1437,8781636581767243186374),(1438,8670825501939333480611),(1439,1720444883825385566),(1440,229255087349810),(1441,1884259),(1442,12080046131),(1443,229263610101810),(1444,38387010757986372278476850),(1445,210564866211900),(1446,10200997911),(1447,16980541675),(1448,855787295844130979),(1449,93091900048575593386844185),(1450,12080865429),(1451,15704399981),(1452,1878054926186668085),(1453,139104597401819),(1454,115463853326510728799469615),(1455,1067481766225600674),(1456,17114554558),(1457,1121530463137759433),(1458,855785096552529943),(1459,1121530462130856089),(1460,1121530463808970936),(1461,544989437088956466),(1462,38386272807148185243189276),(1463,1062978720179380399),(1464,75264635128894884081377443),(1465,1765480878152605755),(1466,68727597793340),(1467,181974275031068),(1468,13208440772759499759657),(1469,4686017989107923009592),(1470,31132717844412317951049746),(1471,1878054926790713394),(1472,1878059874593038386),(1473,100617059377302),(1474,1085498367919390893),(1475,1720444882952609823),(1476,59153221953302241545503543683191128092),(1477,218259165700130),(1478,4612231013359887515701),(1479,17114554555),(1480,31133492661720353645772818),(1481,128657827389637),(1482,1139544861915447452),(1483,1080995314088116392),(1484,34156102471260893316792361),(1485,14021128846211247677481),(1486,855786745685754026),(1487,1720444884228071486),(1488,1040444774828761246),(1489,1139515171880190122),(1490,10920724722354997215240),(1491,1004407183126167711),(1492,1071986469458256035),(1493,139104597270685),(1494,102266125508775),(1495,9372026982009962094644),(1496,1121528812863561912),(1497,195720318345284),(1498,90069069184355891866329122),(1499,1148557005751206058),(1500,66527030820914),(1501,990912328639266975),(1502,17114579103),(1503,1099007515789025443),(1504,93696436758871651297673241),(1505,3137784),(1506,128106796474565),(1507,68311208692247067823997091),(1508,13624737989),(1509,1860047126156525638),(1510,104466222547103),(1511,1878059875398467634),(1512,2988723862498156314652),(1513,752757008528485587979675664392),(1514,16980353213),(1515,13624737991),(1516,1720444884227596335),(1517,1720444884227678255),(1518,1032518465439106550546737545252),(1519,1607854893543809118),(1520,572019282264440900),(1521,1724940786870951977),(1522,2089119),(1523,12618036862263828602905),(1524,2804179850670448672796),(1525,28412782306225840886005785),(1526,544994384287301682),(1527,15975132599651529965590),(1528,12175256455500821782597),(1529,8634112153374935605300),(1530,11474446821033299599385),(1531,93696436745360302324047897),(1532,1711436585125912645),(1533,1751970081485447198),(1534,208922041884797),(1535,5050909321196418182810300444950690),(1536,1630372891680661546),(1537,71335294362929935181734050),(1538,13208364209366475989071),(1539,8670825501388973662362),(1540,69520023853916902279889046),(1541,584378731273521082861757259978),(1542,8892393622247847977167),(1543,140203705983159),(1544,1085498367919587535),(1545,188025011920918),(1546,195717969240100),(1547,1720444883825385534),(1548,7785354762053322211474),(1549,855785096015569056),(1550,1837510434241421378),(1551,93091900048575592447320089),(1552,1720444882751307807),(1553,1711436583984922653),(1554,1720444884228071515),(1555,10403119255),(1556,136905372663977),(1557,136905574113481),(1558,136905574195401),(1559,855784545857093782),(1560,1387139475112747028),(1561,75264155603631956639121576),(1562,8892371085556134215816),(1563,75262569062031781549850772),(1564,544968543952085028),(1565,604171565474004530247731839138),(1566,66801195160903945496641682),(1567,855787295105851541),(1568,851282594758877330),(1569,66527634800690),(1570,210015244632155),(1571,76473302842716217499148456),(1572,73752260351253334273065112),(1573,544997684500004920),(1574,1085488470972506272),(1575,8781695141208057569449),(1576,1085494518957334697),(1577,1139544862318362811),(1578,139104597450939),(1579,981873240057274514),(1580,130306960498860),(1581,76775645059173299799933110),(1582,1878060973500547109),(1583,136901614280841),(1584,106665178718370),(1585,13020651699),(1586,1062978718233223331),(1587,107212853936277),(1588,1630365194897940554),(1589,1139515171880214698),(1590,1085498367919587497),(1591,6936818045462571794589),(1592,1099002567986733237),(1593,65288783480752204265234568),(1594,29621708125840470060711961),(1595,127248076626593098325008452),(1596,32644797429120389653872681),(1597,990912328102273171),(1598,15235383493),(1599,8080520683831013228691),(1600,66527030706212),(1601,8597038522895112151190),(1602,126459072594119),(1603,73751264213560904868102295),(1604,66528037658660),(1605,139104932954332),(1606,1058467972988494019),(1607,1040435979809603753),(1608,1720444884227645487),(1609,1540282755110658079),(1610,14094852773211955413023),(1611,837759151493054619),(1612,71032583247640519694049452),(1613,1540300898462031945),(1614,1139544862318485724),(1615,1121528814004379842),(1616,940942033257674580739329335403),(1617,1121500773102297254),(1618,4686036005154961473596),(1619,1720571878760570927),(1620,1148518522240180390),(1621,113263322398919),(1622,11437233557519181594646),(1623,73751264213560905069519000),(1624,98966986522773),(1625,7010591510958326489251),(1626,103912238424172),(1627,8781713157805590405283),(1628,1139540462862295221),(1629,94569476980901),(1630,1148518522441580710),(1631,13245014476742516326422),(1632,1711436585125765173),(1633,73751153519580715926364308),(1634,604184259195119492702319968408),(1635,1148520721666203814),(1636,15385066499264246931511),(1637,544994935116832809),(1638,70125113957525223174865049),(1639,1067454278904684692),(1640,8560262138234951712904),(1641,70126184012813181226860680),(1642,122060287901849),(1643,16712114300),(1644,8855513644349823500479),(1645,140203504623791),(1646,140203504943311),(1647,569509848947590641309227212954),(1648,855784546662473897),(1649,102265051635863),(1650,1080966173539803194),(1651,74054897792164145543757970),(1653,837769598329061427),(1654,140201558532270),(1655,16712114228),(1656,1121500773102272678),(1657,1135006070465699877),(1658,9039976580387847266495),(1659,1630414673927848043),(1660,38387453497865138430525490),(1661,70126220762172394527023240),(1662,855784546461147305),(1663,8892402629445894406300),(1664,9187582058724067082448),(1665,63475652987732343903125651),(1666,139104060408012),(1667,1139543212849725672),(1668,9335156015712863756496),(1669,1085470876638748832),(1670,8892393607402762928297),(1671,990912328639176863),(1672,67103500542408131735937186),(1673,1085498367919579337),(1674,210019539738715),(1675,1148544913472209071),(1676,107212988154007),(1677,106665178718354),(1678,9187550532427431878822),(1679,8670956118424228823199),(1680,1103503969194582170),(1681,72544183289042124225577054),(1682,860289794953273506),(1684,71335294344902343740719266),(1685,75264635106376885273411731),(1686,8855437073258942890144),(1687,77076621914775524683792534),(1688,73753219599959565679304852),(1689,76473561020567107294044308),(1690,103915929772194),(1691,1085494517682479270),(1692,986400481130938523),(1693,7010609527555859259555),(1694,945824577541351404649922805790),(1695,139101912670395),(1696,13691756731),(1697,140203236245679),(1698,13691756725),(1699,8523224525002509721750),(1700,73752002096836302339408025),(1701,13020602547),(1702,56826302738952798155849876),(1703,114912388505794),(1704,71939646596776409353871518),(1705,92370051023005),(1706,121506236637330),(1707,1040435979809628329),(1708,584378731273516566066379456674),(1709,1148550411634589886),(1710,131407411994782),(1711,13825990839),(1712,1085497266528575663),(1713,574474002033256276653447127206),(1714,846779546565230746),(1715,1040432131183288470),(1716,140203907334319),(1717,6936804533563641110676),(1718,139104395632813),(1719,8892371076208338976904),(1720,828762948562706592),(1721,828762948495548576),(1722,118761014730912),(1723,13208350698567593484329),(1724,544996034964029478),(1725,1135019818724311220),(1726,12215083159),(1727,418884248804884508),(1728,3431499763461975842844),(1729,8523251546600273993878),(1730,986394983572717723),(1731,1603373833904807989),(1732,1144046262451683396),(1733,1144028117624897718),(1734,66527634685988),(1735,1144046262452740164),(1737,1139544861982818491),(1739,107603032057855374236033092),(1740,1099005316765728931),(1741,604171565584684994689452179602),(1742,628949711434247903126825713762),(1743,9408830389920309264538),(1744,9002857885317668946084),(1745,1098990471546839204),(1746,14093884488297558556734),(1747,9298276037814301507652),(1748,628948502213280384418615115844),(1749,8855274894738653503546),(1750,1049460773733605573),(1751,990912328102305951),(1752,1062978719843868847),(1753,1724948483452756038),(1754,990912328639307978),(1755,8597182657876545020098),(1756,9003006503005659103389),(1757,777501304935034428973220593690),(1758,138554573144173),(1759,13208377722364716572713),(1760,122604070314046),(1761,8892402629995449065648),(1762,15638077637),(1764,9372081032906099441784),(1765,1711499815500619836),(1766,107603696185707707914534980),(1767,8892402629995650449564),(1768,1716011112648785982),(1769,604171565437111042099775766674),(1770,1144046259231162536),(1771,121510733381804),(1772,9003069578141601644725),(1773,73751411801025942694101144),(1774,1693453526724968569),(1775,93701048998901009083236414),(1777,8892380094404589273257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2455997,get4 s2455997 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2455997 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a0becaf319d5 0x62437944c19752 0x170431d8a869313 0x43428049e79792) (w 0x130401549f389f6 0x76a260c0bd018a 0x17742f08575062a 0x17861e98a330052)) (q (w 0x28de2ba81d50bbd 0x14c4f384070bc1 0xc1a2f0c0530e2e 0x16dc1e84a87864e) (w 0x48462645e18bc2 0x2eec5e4840915e7 0x36b22f0ca250bc2 0x34a431f81d50a62))) (q (q (w 0x28cc01485dd0bc6 0x1a6451283d307a2 0x1e02029c0530bc2 0x23ec45445e1890e) (w 0x22b4355880b1386 0x33a66de83c51793 0x178637b85e109f5 0x33a237bc6971b05)) (q (w 0xb743d74ceb80a6 0xb760bb82ad056a 0x36f45e447af806e 0x349e5768da69793) (w 0x178c5dd81d51a51 0x28941e98a330052 0x2ab26c1c56d0eda 0x25e43718aad9566)))) (q (q (q (w 0x2ace40588091386 0x3646446881d10f9 0x1884440881d1121 0x270c4bc8aad1b22) (w 0x1aac40588091566 0x2894297894a9567 0xaf416488349b23 0x360e6c18cea906b)) (q (w 0x36562ee82270bc5 0x2aca6d3c0371466 0xf14519850105ba 0xdc6d3869b0a3a) (w 0x14b46c185bd1b92 0x364451281891b6e 0x1d2a16ec05319d6 0xf3c27e8409080e))) (q (q (w 0xb7651282dd0a62 0x32c0ea848d09fd 0xf3c29882b2879f 0x10242ee85e31a52) (w 0x371451980270052 0x12e451283d307a2 0xace67582dd0d32 0xb7643f8be11101)) (q (w 0x2bfc4bc89610e31 0x284c588805d1012 0x338c36a86a50dee 0xf4401b80270b62) (w 0xf3e28e83c507a6 0xd6c4478be11121 0x1ebc5098a4705ba 0x9c2de8aed15a6))))) (q (q (q (q (w 0x1e0428083d3079e 0x252c28e852f0a5a 0x28940298189078a 0x11c00540538566) (w 0x34a43498b4e85bb 0xa428080cb000a 0x28941e98a33004e 0xf4a029c0530566)) (q (w 0xcc5dd87810862 0x2a029ca2500a6 0x1e6a1e7c037145e 0x1a5436a440784b2) (w 0x14e1598053144a 0x30fa054c1230151 0x28f443e42b381d6 0x3840d046f790ee))) (q (q (w 0x1c6629c89888343 0xc1c1828213038d 0x1ebe53c883c8e97 0x13f428085370f01) (w 0x177c5038af88f03 0x291e21b8db49313 0x1cd2559c0e115a5 0x7ec1aa4af98fe2)) (q (w 0x26260ea898895ff 0x72c11dc23b0409 0x302e21b8c0a9623 0x154a61fc0dd15a5) (w 0x29cc4484ceb8202 0x14c467584fe9b07 0x44408484fe99d7 0x176355805c9b23)))) (q (q (q (w 0x21aa6d3c04f0015 0x21b26dac88f02e2 0x223a448c89102e2 0x19aa6c1c9611b06) (w 0x18ac45345eb8bd6 0x20244bc86e31152 0x18ac477430b8616 0xab404e82b491df)) (q (w 0x36de33e83a4813b 0x2b4a6e3c085006d 0x2b4e34e85011776 0xa4c14682ed00d1) (w 0x37860c48b6085db 0xa4434f813b0f9d 0x218209dc25f05aa 0x133c4e3429186ce))) (q (q (w 0xd6c54788e886cf 0x217c0b38621057e 0x21b443488491066 0xae4547486182e2) (w 0x298c0b3862111d2 0x233c42d8871110a 0x21c60be88951182 0x14c1e88409138d)) (q (w 0x14b425c897c951f 0x364467184ff0a02 0x25f616d8ad3055e 0x5f443888610521) (w 0x155c094897d1162 0x37145128de10312 0x10241e980271466 0xf442d685b90b66)))))) (q (q (q (q (q (w 0xab2148ca8f00a6 0x2b6447d41838306 0x1a8451286d490c3 0x2a029c0530522) (w 0xcd46cd429198ca 0x2f1c01b487184c2 0x31c29884fe92fb 0x2f1e6538908951f)) (q (w 0x9840ac81391739 0x2c6328d269b23 0x32e45198c7b078a 0x74c5ce4d2780a6) (w 0x98453a8719006e 0x28cc63d8d270016 0xc2a38cc18900a6 0x21c434a84fb0a3a))) (q (q (w 0xa4013892f1b22 0x31ec1e9800b18ca 0x2002438ccb9078a 0x1c644384a5d94ba) (w 0x6245198d270b6e 0x22a238cc05307a2 0x31945e448718aba 0x1c642d48a758016)) (q (w 0x28cc63d8cb9078a 0x372a38cc3d100a6 0x4e41764cb9933a 0xcd43518261062e) (w 0xf4c01387190016 0x14c0c48a3318f6 0x1aac2b188ee8e33 0x235c46088c91142)))) (q (q (q (w 0x289438c48ef91a6 0x349e0ec831e8e33 0x29d26c8c3371a75 0x28cc25c8053078a) (w 0x364c1e885a914eb 0x216a6cdc69500a6 0x9cc52e4cf399e6 0x1f443fd88a910ca)) (q (w 0x2bb44fe8cf31b2e 0xf442db84ab078a 0xa446cd8a750e32 0x364c51984b900a6) (w 0xf4253ac69500a6 0x290c32f4d938b5a 0x365e37986f10a6e 0x12e434e86990016))) (q (q (w 0x364c38c818902be 0x16e42d983d30052 0x36b26cdca7507a2 0xdc0e9831f09ea) (w 0x14c0c48a8f1676 0xffc5198dc50d3a 0xf442d9800b0cb6 0x366c25c8a751b26)) (q (w 0x14c25c8a330522 0x29d60e681428523 0x25f62b88ba112f9 0x2f242d2833b16a1) (w 0x25f2547c571091a 0x2c547897d84da 0x31ec5dd84fb02be 0x28cc1ff80290b62))))) (q (q (q (q (w 0x6241e283d307a2 0xffe14880530e32 0x2a3e244848d0b49 0x26a6539861f1351) (w 0xae400780791335 0x21fc0a78c389677 0x2e86463886b10aa 0x363447d85ed19e5)) (q (w 0x2f26355880b1386 0x1c8447184b1032d 0xd8c1b085ed0aba 0x21bc44188d304a2) (w 0x16a41e841979792 0x2494005436187fe 0x2c5198c7a87ff 0x279a61cc0530e43))) (q (q (w 0xc7a4f3c5a90b56 0x366e01b8d8d818e 0x2dbc61c826d03b2 0x14c0c483610eda) (w 0x13f42288d3886c3 0xc2c4584c3989f6 0xcec36d4d398a3a 0x31ee63d800a9b5b)) (q (w 0xa446888de19726 0x29744694de580a6 0x2edc6744de7918e 0x178429b803703a6) (w 0x31c6f2826d0312 0x2ede02982910f02 0x178614881890bc1 0x178429b8d69006d)))) (q (q (q (w 0xa443c080c70312 0x30e22f0cbb700a6 0x363c13687819b22 0x37941488189078a) (w 0x1e025dbc5e100a6 0x379413682910312 0xc2c6ce478180a6 0x1e0428e836115da)) (q (w 0x235a185c5e10e32 0x2a5252ec8cb14ba 0x379c52e86850c36 0xd841e283210496) (w 0x115c2f087810a3a 0xc2e5db830b1bc6 0xd8618b81d30e15 0x379413681890616))) (q (q (w 0x14c3c08b931776 0x36b4029430b8522 0x318c18b430b8616 0x62464c81d1066e) (w 0x1786185829100a6 0x178a385c26d1a4d 0x2cf2188c5010622 0xce4015478184da)) (q (w 0x13dc630831f03a2 0xc4618884510622 0x31ec34d84f70bb5 0x13dc38543118622) (w 0x318418c445198ca 0x178422885db89ee 0x31ec185818900a6 0x14c18585e108a2))))))) (q (q (q (q (q (q (w 0x178422883110312 0xc2c14880530312 0x1e042ed8c7a8617 0x1e041ff818900a6) (w 0x1c82188c0530312 0xffe0c4805308a2 0x10dc00585751311 0x326449980c703fe)) (q (w 0xffc49284fb09fa 0xc4614880530622 0x2eec6f0826d06c1 0x9b469d43619726) (w 0x6241b08d111872 0xd86188829100a6 0x37321ffcc9f0615 0x209c56c899d1b96))) (q (q (w 0x297418686e31052 0x14741e283ff15da 0xd8418883211b26 0x16e40af43ff8616) (w 0x364c6cb81ff07a2 0xa843d88dca88a3 0xf4420485b912d6 0x36f419082f9078a)) (q (w 0x11443498aed15ee 0xffc29b803715ee 0x1c640c48de11b26 0x14041878bbb0616) (w 0xd8414883111726 0xc2c029879f00a6 0xda148c2911296 0x12dc5dd8c0b1b2a)))) (q (q (q (w 0x89c6e1802a8543 0x1234342430b8392 0xa8469c431188fe 0xd8614883b70772) (w 0xc5c133813f151d 0x4fe01b831103e2 0x4fc11e830b0409 0x61454743118772)) (q (w 0x114600483ff806e 0x191c342821d0b49 0x115c3538adb08a2 0xee41da83110056) (w 0x27f2188c00902b6 0x65c2ae886f0292 0x1a9c56d8ba11792 0xf14232892f104a))) (q (q (w 0xc8428e83b9096e 0x6246a08310832f 0x2eec28080c10b56 0xd8414884b7076e) (w 0xed422b8314876b 0xc440cb80370c8e 0xee415080c10312 0xedc25b85011776)) (q (w 0x65e1b085ab0522 0x4fe004813f03b9 0xc5c09f821b0615 0x65c13083350772) (w 0x2eec0c483610b56 0xa8425b85010182 0x4fe14883b70772 0x8ea0cbc14f10b1))))) (q (q (q (q (w 0xc2e19b823b8392 0x231c4668bdf11f5 0x4fc1e28d8e8623 0xa441db83b90542) (w 0xcec36d813f8a5e 0x17a4188413f827e 0x213a188c8c7119a 0xd864328315829e)) (q (w 0xed611182270b49 0x20a405489bb1bb9 0x36d2054cd831afa 0x17602e88910926) (w 0xe8a228c90113bd 0x310423fc52d165a 0x1c4a780dd1776 0x4fc1db84b70a02))) (q (q (w 0x36a2249c1890522 0xadc17182d708a2 0x14b401b823f073a 0xb3c14544518a3a) (w 0x284c188805d0152 0x170c0ac84090816 0x147400483c508a2 0x253c06e80251882)) (q (w 0x2eec0c48493000e 0x4fc1dc82a113e6 0xa441db84b70a02 0xb0443c405d8a5e) (w 0x2eec62086da8153 0x1c09f805d0a02 0x13ec14883b7096e 0x17614883b7096e)))) (q (q (q (w 0x1ad434f830f08fd 0x14c41dc8dc50aae 0x4fe1db84b70a02 0x1b8c4148c77115d) (w 0x1f84342861b11ea 0xf5401481590486 0x241e2813f0a86 0x169c2da85b30a3a)) (q (w 0x6245b083b91b2a 0x14b401b805d076e 0x140209fc2910a62 0x12dc29885b30ffe) (w 0xa4402e813f076e 0xe8a09fc05d1916 0x8ec01543118486 0x1244455423b9a82))) (q (q (w 0xf1445488fb0fa2 0xe7a205cdbd0a3a 0x22c2228c3170436 0x6245b0813f0816) (w 0xa441db83b90542 0xcd41738450827f 0xf3411d440b84c2 0x124e004815b0b7e)) (q (w 0x14b42edc531006d 0x1a9e24686608bc3 0x174645813f09f5 0x17614884b7076e) (w 0x36542f0413f944a 0x4fc02e84e90772 0x22c45e186e2827f 0x13a66a0831a8523)))))) (q (q (q (q (q (w 0x2674364832108fd 0x22bc46f86e3104e 0x186c29785310a3a 0x6241e2823d0d0a) (w 0x14f42f0813f0a0a 0x1174288802b0a7e 0xf142978d8900ba 0x288209fc13f0a3a)) (q (w 0x97c6e9447f8d4a 0x174287813e8e33 0x1c863508a1c827f 0x1ec64f783e11595) (w 0xf52412c45d07a9 0x16b41ea486f8b66 0x213c0b388789123 0x23d62a483a291bf))) (q (q (w 0x13be34e84ef0f09 0x22bc3e488011151 0x1444015866d078a 0x17422e8c7d1466) (w 0x32c08085548f93 0x10246e287c911f7 0x28cc281800707aa 0xf4c25b813f0a22)) (q (w 0x124a3e4c05d08ba 0x196c24780370816 0x1444063802b0cda 0x2f1409f81890a06) (w 0x12dc6e28c7d1466 0x1f242dc886f07a6 0x123e02e845d07aa 0x4fc281851111f5)))) (q (q (q (w 0x1c2048dc51466 0x11741ea83d3096e 0x6245b0848f00ba 0x21e21e9c05d0a1e) (w 0x20244bc88f7128e 0x207a204c88b0d5a 0x22a46de86c510c2 0x22bc288802b0cda)) (q (w 0x28cc63e83d50b52 0x11741e98505078a 0x16a41a1448f80ba 0x124e22e83c507aa) (w 0x224c362835b1ba1 0x22ac20485f71106 0x264c1ce82b71162 0xf5445785b11baa))) (q (q (w 0x186c0fa81f1178a 0x124c46d88ff13ce 0x338c065802b0202 0xedc1dc850301c6) (w 0x123c0298007096e 0x17422e85050312 0x17428783d3027e 0xdc063850280a7)) (q (w 0x1bcc02940cb896e 0x2242029c189027e 0xf4c029805d08ba 0x22fc52f88c680a7) (w 0x38e3158ab480bb 0x4fe5758761046d 0x25e4371862b1151 0xc461b583108313))))) (q (q (q (q (w 0x35221dbc50d1bad 0x10342a8440985ca 0x1c4c18c440d8aa6 0x2d4453a448f8d2e) (w 0xedc2064493866e 0x1a5c3c2848e8cb7 0x24943c283b6891f 0x106c27d47138192)) (q (w 0x304216802a8ec3 0x1f2625b84fd09f6 0x31fa430c9fb0dc9 0x14dc498486f84de) (w 0x224e1338d649123 0x236e19b81f7062d 0x224a47dc5d90639 0x111424b48ff9a82))) (q (q (w 0x20ca1fdc3fb07fa 0xc0a1fec2c70596 0x2b3a24bc32704a6 0x20a418186e5037e) (w 0x1ecc1fd48338f12 0x2fc27e43fb8e0e 0x219415e8878817f 0x33042f388329203)) (q (w 0x202c4ce89bb064e 0x24be2828adc9067 0x2a499c5650b15 0x14c4577494b8106) (w 0x1294015494f8066 0x264e6af82ae9313 0x28ec2828cf709f5 0x24ea4ddc1ad133a)))) (q (q (q (w 0x1e9c1d482110846 0x13742c085ef0eb6 0x279e0a78b3093bf 0x283c4e183611661) (w 0x58415b8ac293df 0x209c4d886ad182e 0x2e224fdc7dd1016 0x27bc45449fd8c6a)) (q (w 0xea43ce83ca93df 0x26142c586e509ba 0x20244bc8811124e 0x53c4ef43a98d5a) (w 0x85423a81191996 0x25e452f8c170cba 0x20244e181ad124e 0x26146bc880b1022))) (q (q (w 0x213c31582c70d5a 0x229c576886509aa 0x4a450c41199152 0x2df41d6893a8f3b) (w 0xab217fc25d05fe 0x1e6a1d6c25f059e 0x1e541b284bd05fe 0x6b40b38165005e)) (q (w 0x305c31580ff08ea 0x141434a876085ff 0x6b451d8ca11282 0x297a49dc9c3133a) (w 0x249c4bc89b105fe 0x2bb435588111012 0x305a17fcaaf141e 0x293452f8ca70ba2)))))))) (q (q (q (q (q (q (q (w 0x25e459888011476 0x20244e1899d124e 0x26ea2e8c80b1022 0x1aaa49dc93b0d3a) (w 0x26ee23f885b0ba2 0x36c2378b7717e1 0x29344a0844903d6 0x2b6454f8b311002)) (q (w 0x209c0d6899d1052 0x26ec54a446f8dc6 0xbfe08c862b05fe 0x2fea4ddc47117e1) (w 0x1eb44dd89410a56 0x112406d8023147e 0x200451d8a4d03d6 0x270c4ce81ad1662))) (q (q (w 0x26ee23f88c09283 0x1354355880b1282 0x18c45b683309283 0x1c143c886e30dce) (w 0x112406d88f10f23 0x200451d8a4d029a 0x9c44e1899d1662 0x214c4a08a0f1376)) (q (w 0x32ea08cc11905fe 0x2a4c1e941f383e6 0x46445442ff878a 0xf4e21884628233) (w 0x10c44c348018056 0x327436d869509f6 0x237a4a0c6030a1e 0x4a41cd81611832)))) (q (q (q (w 0x196c0ca8c99124a 0x1a145c28231076e 0x179c44583a90c36 0x332c3f58b9b0b02) (w 0xfcc4328361058e 0x2674253855b0a3a 0x202c4e1870d138a 0x25e44088927194e)) (q (w 0x2eca1d4c8af1012 0x26744e185ff17f2 0x1e6c12e83649377 0xbc3f784bd0f2a) (w 0x2a440b1858b08ea 0x249c40586e101fe 0x20021b2c55b1022 0x33c0d78b85076e))) (q (q (w 0x129c29588e3120e 0x25e4372861b136e 0x270c3e083651012 0x25e44088927194e) (w 0xd9640589bb1012 0x1814218850d08c5 0xac093865a897b 0x196c3038b848cb7)) (q (w 0x1b8630d865b894e 0x2c522bec44d0af9 0x29620b2c1650c6e 0x2a4401b88850242) (w 0x186c339863f0c82 0x12f41b28d450cb6 0x270c49382ff0752 0x147408c880b1022))))) (q (q (q (q (w 0x1aac2e084a70ab6 0xd962b987c685ff 0x12f217fc2ff109d 0x154a1d4c60500a6) (w 0xd5c09083a317fa 0x18fc32086e5006e 0xea432d861b0ce6 0x25e4405899d094e)) (q (w 0x65232dc51d1012 0x83c372820d042a 0x230432d86aa841b 0x83e08c85c105fe) (w 0x464107851d1281 0xbfe0d78dce841f 0x3041b188ff10f1 0x2db4483888b11c6))) (q (q (w 0x26ec3e082ff019e 0x2784373861b115e 0x249c4bc8165130a 0x202c40888091386) (w 0x129c1d4820f0d5a 0x1b8a1b1c1190b82 0x1aac40489790dc2 0xe9232dc4a70752)) (q (w 0xd5c17f8127165a 0x129c37186e70c36 0x196c298852d11e2 0x129c1d48363056e) (w 0x213c10781190b82 0x1b6c1d48986841f 0x83c301850f094e 0x22b445381190b82)))) (q (q (q (w 0x18d41f2858a8233 0xbfe1378712841f 0xd8e2ba826d15c9 0x11bc3718a8b00b9) (w 0x17645f88c70c56 0x314c060869509f9 0x12f625284bc87cb 0x13b634c84ed0cd9)) (q (w 0x30322e0c00d0231 0x340c01b465b8d26 0xda370c26f0e26 0x12406282930cb6) (w 0x4844c8429384ca 0x10dc389c0370cb7 0x2c25c82930a06 0x29fc10281cf0396))) (q (q (w 0x73e0ab82470a3a 0x15cc0e58c0d0e25 0x91c53f81cf040a 0x284408c88af02ae) (w 0xa4e09483a6839f 0x2aac432471385de 0x284428287959116 0x170428281cf115e)) (q (w 0xa2c3bb8068839f 0x351432d87131622 0x91c012802905c6 0xda32dc51d02ae) (w 0x19042a987778242 0x15d45d48c0d0ce2 0x1f0628e8c8d0016 0x112c432890115f1)))))) (q (q (q (q (q (w 0x2c440a285810afe 0x2c2c43c444b83c6 0x2e0c445844b0642 0x1c5c0e585df0ab2) (w 0x2c467180c5006e 0x1f0425c84fd148e 0x270c4e287870f2a 0x9428e84d51016)) (q (w 0x170408c86ab0cb6 0x72e4578a11039e 0x330a0e7c641146d 0x154469084d300ce) (w 0x16dc51b811b0982 0x5546468053097a 0x112e2ba8c0d04c6 0x15342a9812509a5))) (q (q (w 0x2c2258671024b 0x14c25e802b0b6e 0x112e28e83b7191a 0x112c05fc4b9017d) (w 0x147425e83b70056 0x15cc6ac444b80a6 0x72c22544c18012 0x73c01b444b8232)) (q (w 0x21f20e7c575181a 0x20cc2ad835b101a 0x134c43282530ff6 0x154427e84ab0d3a) (w 0x15d40e7811b017a 0x202428e888b0016 0x12f41db802b017e 0x2fe26080530a3a)))) (q (q (q (w 0x2fa0e7c473147d 0x72c08c85b70896 0x2fe45786ab0b82 0x16dc28e83b70249) (w 0x6bc30386770232 0x174445440bf817e 0x2fc35588af114e 0x17c40f2857e817f)) (q (w 0x4bc0b6835b0422 0x1d6c3d389730886 0x13741ed80ff1572 0x297c60b821508ea) (w 0x6b449389791362 0x202c40888091386 0x2fe05f88ac824b 0xe7a097c4a50751))) (q (q (w 0x72e12582e31a8a 0x4bc47886e706ae 0x1d2a108c0bf0232 0x364069827f0292) (w 0x1b9c5b98b6d0eb6 0x26ec4bc8aab09be 0x20244ce89c50f0e 0x1aac12983271016)) (q (w 0x22641ef888b10ca 0x229c457855b0b8a 0x4642db8211001a 0x32ca108c8ad017e) (w 0x7ac363421584d2 0x36ca1d4c60114d6 0x227431586e308de 0xd5c617887e87b7))))) (q (q (q (q (w 0x1b9c1ec892b02c2 0x25e44fa8a5f13a6 0x1bc4088809124e 0xf7c1f08a7b0d56) (w 0x1fea1edcaed07b6 0x52413986fb0962 0xf6406d8791147e 0x295c1d48a3b149a)) (q (w 0x270c4ce897913ea 0x1aac535880b1012 0xf6c44d88bb0bda 0x2fc10888ef15da) (w 0xea626a81190b6e 0x8441d4805d11a5 0xda02ec4d5017e 0x19c432085530202))) (q (q (w 0x38401581f5121e 0x1a4c34a8c0d09fa 0x143c0978c9d0db6 0x226205fc51d0c06) (w 0x2fc02e41f5957e 0x17742278986817f 0x92c34986db0d0a 0x25e4371861b1442)) (q (w 0x180c28786ab1012 0x22b405f805d0232 0xf944ed8dac817f 0x28b2108c05d0a1e) (w 0x5841ab88770d2e 0x26c460b88e9160e 0x1e6c49389790956 0x222440588111012)))) (q (q (q (w 0x218c12986ab0c56 0x2274576888908fe 0x4642db805d0a1e 0x22a202ec0bf0422) (w 0x49459f4211817e 0x1aac315880912f2 0x63402e821109aa 0x229c05f811915da)) (q (w 0x14740c4880880bb 0x2fc02e86ab114e 0x55c0d9405d915a 0x1403440bf85c6) (w 0x35041b583a28233 0x183c1a686da824b 0x13ec53884fe8313 0xea612987fa8423))) (q (q (w 0x2e9a1ecc2250631 0x9b418e43db8226 0x17602e88b087cb 0x1b6c1d3812313b5) (w 0x22ac0c788ae8887 0x1434251854c8897 0x229c02e844a88df 0x36c224873488ff)) (q (w 0x267436386c503d6 0x26cc55685f709aa 0x174468880b1386 0x1aac23f88d71186) (w 0xf4a23fc05d1b92 0x1d8463443d38946 0x14540ab8dda897b 0xb8c1a586a50fca))))))) (q (q (q (q (q (q (w 0x62c114839e8983 0x2fc6d1828d04c6 0x144c3f28157048a 0x1376171834b0d4a) (w 0x11fc352834b14cd 0x31cc6b980368b83 0x1334206852d0a62 0xbbc00a850f0252)) (q (w 0x29cc20d8a52881b 0x20240d6897918d2 0x103423f45d19016 0x103602e85bd0b76) (w 0x11fa32dc1d110dd 0x11fc68286778a1e 0x1742dd867707a6 0x6fc49c43d380a6))) (q (q (w 0x12e44a489d10016 0x249c34c869d096e 0x202c40885d1035a 0x17a453586ab028a) (w 0x20d23b0c86d10d6 0x31a435681ad13f6 0x1a5434b88a90ba2 0x128c231841b143a)) (q (w 0x1d8445586db130e 0x95c3d4441b861a 0x31a43cd8bf10756 0x11ac0a481ad0956) (w 0x261440585d1088a 0x1ab462587550e12 0x20f445d82c90bd2 0x19dc20d88bd10d2)))) (q (q (q (w 0x14c1e98aed061a 0x11fc02e85bb09aa 0x2f421d5c40d0b82 0x275c0a8844508d2) (w 0x249c4a98bb30cd2 0x202c40889c31582 0x22ac35583d38c42 0x23b4067886507e6)) (q (w 0x11fc2e083ab0bce 0x1d82206c05d0b76 0x1da43d9441b8ab6 0x27441058469092a) (w 0x7c335866913ae 0xf4c5608927003a 0x63445586ab1022 0x1034186841b0bce))) (q (q (w 0x16f41f983ab0a1e 0x1742dd847f0b82 0x1d9a00ec8ad114e 0x1765f8801f8f56) (w 0xd9200ec01d1161 0x10e41504365896e 0x49c2a942a18ae6 0xf4e29785110757)) (q (w 0x192c1c2c3850de1 0x106e5378abe881b 0x1faa0fac1f5114d 0x224401b4445858e) (w 0x9641938c7888d3 0xde41bb846888d7 0x11a600e891d003a 0x84223fc4530a05))))) (q (q (q (q (w 0xe7224ac02708c2 0x141451a45bb848a 0x55414545c19b7a 0x12f445445d185c6) (w 0x207c36285051156 0x12f66de8a0b0fd2 0x2b200fc01f0469 0x320a33bc105021e)) (q (w 0x1c2601b808504be 0x22a443c84ab1991 0x229c50d84bd1116 0x1d563298cec897b) (w 0x8b4355880b097a 0x7437986ef0c36 0x10dc3fc44bd88d2 0x37606e82108ec3))) (q (q (w 0x1f0a25ec4bd115d 0x347c27d4769886e 0xc432f4791876e 0x11242be47958066) (w 0x15f6377801c8893 0x19543d3cced0de5 0x1ea600e857d0ca6 0x119c0e0805d0469)) (q (w 0x17343358669087e 0x2bb445488ab0b96 0x2044560880b035a 0x3224455405d8d56) (w 0x78410281451152 0x8b42438ce7000a 0x179c36b86f319b2 0x186c26a888b00ba)))) (q (q (q (w 0xd3412281e30f2a 0x1760c687e50686 0x13ec2438cd90de5 0x742be805d03c3) (w 0x11a42de87a9097a 0x15f624384fe8687 0x17466c84870421 0x2eac37786f30f2a)) (q (w 0x12f400e83430d2a 0x17623485bd0f52 0x786377850f03c1 0x1bcc620857d19b1) (w 0x78434a84b914ce 0x78628786ef0f2a 0x24821a1c4870879 0x1744564469951a))) (q (q (w 0x12f61298a9a80bb 0x1e9a2bec4a51a89 0x16f6377864b1122 0x18ae454862b1161) (w 0x1ca23d4cbf310e5 0x237c12c82a9097e 0x27b2154c88b10f2 0x22c43158899137a)) (q (w 0x26e444547ab95da 0x1eac3e0c8b10f67 0x33bc1b38cc48f57 0x2cc454b814506c2) (w 0xb6c454884f0bda 0x18ac4f687dd1386 0x1eac457889915da 0x1742da85b3114e)))))) (q (q (q (q (q (w 0x17b423547ab8b7a 0x22a443c884f10ca 0x24ec3ee47c79116 0x15cc16e47eb93da) (w 0x97c09d869f1812 0x4ee16a86a3102e 0x1e6c400c25910f1 0x306409b800a902f)) (q (w 0x368c1b384b9096e 0x4ee17386a30276 0x2b5c41582a91039 0x1ecc52787e3124e) (w 0x156c1f0884f10f2 0x31cc08783a08553 0x1f8e09484cf015a 0x4ee09d82a91131))) (q (q (w 0x1544041851100d5 0x4a426780ad015e 0xb6c2d985b50036 0x35425f80948553) (w 0x130c3fd89bf00be 0x17fc3b587730e6a 0x2ba457189d90c02 0x20e41298327058a)) (q (w 0x156c427886506c2 0xaa42da805f87c2 0x43c6db409589aa 0x133c056855518e6) (w 0x16d400d82f30252 0x2cec41c40d58b66 0x21e446f886506c2 0x3542da84c3909e)))) (q (q (q (w 0x4ec44c809502fa 0x1742d9812f0b6a 0x133c5b340959116 0x25604a87aa825f) (w 0x22ba09dc2a901a9 0x1eac31e88b1012a 0xaa62258095914e 0x18f61548a1b1161)) (q (w 0x1bcc37783770ea9 0x1eae12c88768eab 0x207e15487551161 0x213c43c893b0f15) (w 0x286c377861b1152 0x22c440f8aed05ce 0x22623c5c05d0552 0x1bbc30d88a90fd6))) (q (q (w 0xaa4458881f15da 0x1743c585b905d6 0x132c4e342a9915e 0x1fae6d588968f17) (w 0x10c428687910421 0x22c23c8c0270052 0x22c240fc8ab031e 0x22c02b48338896)) (q (w 0xdcc0c3863890c7 0x186231cc25f0062 0x254419487788c2 0x7d419386cc9137) (w 0x84428281f590ca 0x1e9c243848107a6 0x17dc379837906ee 0x226c377861b1156))))) (q (q (q (q (w 0x22bc44580950552 0x213c23588788d9b 0x22ac2fb888b10ca 0x1b34457805d0b72) (w 0x256154863d012a 0xbcc696803318e5 0x229a154c4cf0252 0x12c0344095812a)) (q (w 0x322c3ed86d88097 0x11ae3508d6d0fca 0x804667804b0519 0x20543f28a010097) (w 0x1c841738bab0696 0x842235c46b0d42 0x28c667463d9b5e 0x130426e87e51406))) (q (q (w 0x13061758721102a 0x84226ec6a116b5 0x261c49a845b19d6 0x1b36533850f1756) (w 0x1f6e350850f1916 0x288202ec05d012a 0x116434440958d42 0x37c034489b88c2)) (q (w 0x152c1d240698092 0x62c11582290d0e 0x92c0dd81bd026e 0xe9c1008afc81bf) (w 0x6f409b8d3502ba 0x22c2114c24b0376 0x258c02fc89900be 0x13544b18229114e)))) (q (q (q (w 0x16f426784cb0032 0x152e445805d0d82 0x5f4261c4c31131 0x1fcc17382f105e6) (w 0x152e2a588a705b6 0x16f635182d50d75 0x23461c8849d006d 0x1b045b08bbd06ee)) (q (w 0x152c02e881f0996 0x14144b181f4903f 0x121c24083d30c7a 0x1bbc1bb861b0f4e) (w 0x63c2fb88b116c2 0x152c40f805d1156 0x133c17986c080bb 0x222c02e88a683eb))) (q (q (w 0xbd4360405d915e 0x12c452a42f5899e 0x1763ed805c87a7 0x21f22a5c4550c29) (w 0x2bb43cd463d8f5e 0x1ebe01d874a8f4f 0x31623edc2ef1999 0x40462b481f8406)) (q (w 0x4060808c3e91a7 0x2fc2187c30f1565 0x12241f7443f887e 0x23c62ba8a0491df) (w 0x35ca48ec25f18dd 0x15c4534492185ae 0x45629a81149273 0x323249dc26316e1))))))))) (q (q (q (q (q (q (q (q (w 0x94c543438d871a 0x254e3078b849283 0x34aa05fc245017d 0x158c6bb49b18d46) (w 0x102e1b5840a9367 0x34ca3a3c2610e8d 0x1b4c62349b98052 0xbb635182ec8da7)) (q (w 0x1142249c26d0925 0x3540fa445186d6 0x26f6352886481ab 0x10ea370c0c90dc1) (w 0x8942f28db108aa 0x44c4e485a5006e 0x14bc2b685330de2 0x21ea4dfc64d0dde))) (q (q (w 0x21ee3528d6d1316 0x24ea19fc33f1239 0x1a944dc491d8d46 0x1b4e369879e9277) (w 0x22b2384cce10e11 0x1b3450e49b980ba 0xbcc2688bb08d9b 0x1fae3f5889493af)) (q (w 0x30a432082db0f8d 0x16cc2658b190d82 0x8a461446418486 0x17c2da822985e2) (w 0xdc4639405f8032 0x133c2da83a50036 0x17c0fa812905e6 0x112c26a82430c82)))) (q (q (q (w 0x17e01b88af1162 0x1ac12183710565 0x2bc0568083006e 0x275c2da801b18e6) (w 0x7d409482f3099e 0x190600b87c48567 0x1f1e26584a71852 0x17a4ecc2b30b66)) (q (w 0x14bc296853104e2 0xaec234405f9372 0x4a437588391052 0x25ac2ab88790f66) (w 0xb6c1b88b6488d3 0x133c44c8d230f62 0x18ac45484690996 0x116c56988b1006e))) (q (q (w 0x2545d589870a96 0x322c36c820309ba 0x94c02f86a10a1e 0x14bc29685310a3a) (w 0x17e453888b1372 0x222234c2f1164d 0x33c40be47b184d6 0x96454049b9849e)) (q (w 0x11ae260846a93bf 0x8740c544c19066 0x2d224f6c1bd0372 0x317c3e249fb84b2) (w 0x16cc26584a70d82 0x274c49584c89403 0x20a425787b91512 0x156c40e89fb07be))))) (q (q (q (q (w 0x31ca1efc87907c2 0x14741ef44c9899e 0xe921efc8991162 0xf7c4b58d5f0a82) (w 0x280417380370486 0x150460d803687bf 0x25ac12f8d5f055a 0x14bc1ef49fb85ce)) (q (w 0x229c02e85310a5a 0xf7c26088a687bf 0x32a1efc05d0a5e 0xf8c49944c18872) (w 0x24ce13382ac87c7 0xc6a3c2c78503b9 0x21dc49b44f189e2 0x20cc45349378c32))) (q (q (w 0x5640ff886e9067 0x20402b4a0383e6 0x25c3694a0580c6 0x13c6278866c9417) (w 0x24da508c45f07a9 0x7fc0af49378406 0x2876075806c9427 0x288643f85e91101)) (q (w 0xee620a83b919a1 0x21d6281887509f9 0x1b1c516c5ed1151 0xf661ec831c9467) (w 0x90451ac1770375 0x1a843698af0946f 0xf6407580a4948f 0x9bc064803700ae)))) (q (q (q (w 0x3ae31588a6814b 0x18ae01380250c31 0x1302529c82f00b9 0x2a260c0310066) (w 0x130406382ff0e16 0x29661db8c9894ab 0x297641e818f1081 0xda52fc0711065)) (q (w 0x15041d28933043a 0x29a64b5836905b6 0xe9a3f1c2f30fc5 0x4a42644a6b81ca) (w 0x6c41d244c985e6 0x1fac44641b18b7e 0x21941ef846b0fd7 0x29be3548a5f00be))) (q (q (w 0x5723e4c3b70f91 0x309c18f4a718402 0x29fe5a586e694eb 0x37e17880df1851) (w 0x16d411482f50031 0xab46138cde8453 0x99c16d812f1356 0x35429884c885eb)) (q (w 0x130e26188a681ab 0xedc2a9839b0d75 0x944261439b8492 0x354261c87910ca) (w 0x8a400d82f501ab 0xbfc04442f594de 0x130c16d8a691356 0xd401882b30452)))))) (q (q (q (q (q (w 0x154a17aca6f05ea 0x1a1c1248393076e 0x352540c4a10a5a 0xbd41b482290036) (w 0x4a403442f594de 0x2a1e19a88eb0742 0x7d43f185b50035 0x7cc2da80de8fc7)) (q (w 0x1f8c00c8069063a 0xb9c1478a8706d2 0xbd413087e1066a 0xf7c44540df94de) (w 0x1aa406f805f10ca 0xbd613789e281bf 0xf623f1c53114a9 0x21bc68d49e3943a))) (q (q (w 0x59c525486f87b2 0x4142aa4a1d84a2 0x11a40fa86409497 0x1a418e46418996) (w 0x1f1c29687f294df 0x37c52f89d70b66 0x28041ef87ea8f8f 0x174432852d08d6)) (q (w 0x1aa406f87c700be 0xa42868c9880bb 0x123c61382ae81bf 0x6c405743df8d2e) (w 0x7d409484cf0276 0x1a8c24783df16aa 0x309a057c2db06d2 0x87418f83a50252)))) (q (q (q (w 0xe8209dc6970446 0x4a4266846f1a82 0xb6c1b483df015e 0x26ac499813b0bc2) (w 0x20ca057c36905b6 0x6c06a805d0d42 0x17405786a3001a 0x3543f9883281ab)) (q (w 0x130a06ac05d0d42 0x1a8441982290566 0x2764419413b8d46 0x35429685310276) (w 0x17435186a1015e 0x1aa402e8cef00be 0x1742978a5280bb 0x167424585a080bb))) (q (q (w 0x121c241859a80bf 0xfbc3f3800a815f 0x1684503859a81ab 0x23b40e884f08277) (w 0x144c69f87e50a2a 0xf3c09e8d8c8363 0x4f46cd42b38b4a 0x22a21efc59d02fe)) (q (w 0x19845ff446b8c3e 0xd8c328803688df 0x16bc0bc85a086c7 0x166c1158660891f) (w 0x1a8457844c38b42 0x1f1e17881ba89e3 0x118c240847d0b35 0x11f602f8b511a82))))) (q (q (q (q (w 0x1f9e35089a5148d 0x10ca3f5c2611285 0xfac619443387da 0x4ec1dd800a93b3) (w 0x280627d84fd018e 0x1672529c22d0cc1 0x297e09d89c9129a 0x2ffa23fc47f1045)) (q (w 0x73418e48238906 0x144c3f28d3f150f 0x120c49c47e584da 0x193c54c4483890e) (w 0xdb452f4939886e 0x32423f89249513 0x1c6350807088ff 0x10e401b86510ff1))) (q (q (w 0x297c17f8a8b8016 0x2a3c1b687e2951f 0x1c402e891701be 0x1b42678554951f) (w 0x1f8c00586e1020a 0x943f580310982 0x207c5b744c194b2 0x2a2c492865b006e)) (q (w 0x37c52c84a90982 0x17454785ad00e2 0x29541b140df922e 0x17406f8a8906c7) (w 0x37c1b683628983 0x19441e7436380ba 0x16b41f78363006e 0x37c00280090982)))) (q (q (q (w 0x25c0ad40df80ba 0x297c308830b1a82 0x14341db80cb0062 0x11fc0058a010776) (w 0x17448b84c30fd6 0xc6a04bc0df00e2 0xedc23781c913ba 0x184428184fd0776)) (q (w 0x16bc3f5815b00e2 0x31c47f847f0016 0xa41858337006e 0x11fc0ad800b0f92) (w 0x25c30885af0fd6 0x245c03880df00ba 0x1b042028018812f 0x7d40af82f10376))) (q (q (w 0xf7c110831703fe 0x9b43f584c314be 0xdc0bf81d312fa 0x32e0048875018e) (w 0x57e0af81ff08a1 0x25f406585af0d6e 0x366443a80c7006e 0x2406f805d0fd6)) (q (w 0xc5a065c09704da 0x4dc09c85a514a6 0x132c1f741ff84da 0xf3e26183638d72) (w 0xc41b686610565 0xace1368009000a 0x25f42058a1303fd 0x16b41f782b3006e))))))) (q (q (q (q (q (q (w 0x32c34a89a5079e 0x17406f80970012 0x74430385de812f 0x1f2434a83628197) (w 0x18ec2fc80cb14b2 0x1a5c35c40df8b4e 0x297c2a2831703ff 0xc411e8a230392)) (q (w 0x244c59141c98b4e 0x9240e4803706da 0x28043e4850d1a82 0x169c48b847f0016) (w 0x72602e809701be 0x4f418e838b063d 0x1ae426583ef0b42 0x31c43a86950d76))) (q (q (w 0x2413687f7006e 0x25c2d380df0392 0xedc27d409780ba 0x193c3b4891701bf) (w 0x1afa0e4c939086e 0x6962658417034a 0x132c20b8469002d 0x12041ea823d83ea)) (q (w 0x2c1f683c30b36 0x13ec281850d0192 0xace48b805d015e 0x140c1b484871045) (w 0x10cc00580c905fe 0x245c159861100a6 0x25c0e4803500e2 0x12744ec42b380ba)))) (q (q (q (w 0x13ec23d8d0086c7 0xf5623588aa879f 0xd5c45788b110c2 0x14141db849307bf) (w 0x17c057813709f6 0x1c40e482b31b7a 0xc5a202c05d012e 0xedc6a081cd07be)) (q (w 0x9b46de85050a1a 0x25c0e480710566 0x366420283cf00ba 0xacc136809700ba) (w 0x13e424d802a879f 0xc5c18c81cd0182 0x10a424d43df84da 0x124c1db847c880b))) (q (q (w 0x102e02f8137015e 0xedc06084050055 0xe2c1c78205063a 0x132c1e886110816) (w 0x1aec35c8137027a 0x9b4004805d00be 0x13bc1db42058d2a 0x10146a083de8717)) (q (w 0x111c6c0438b8716 0x372c334866b01b6 0x209c415899d1582 0x22c423588610dca) (w 0xd5c6de88af1156 0x8146c986110716 0x13541598009079e 0x17404b81c900e2))))) (q (q (q (q (w 0x13ec34a839a8393 0x1a1c33f81fd076e 0x169c32284a1015e 0x25e02e80970392) (w 0x6c154806d10c5 0x144451287e106c6 0xbfc4928a0306d2 0x174019800b0192)) (q (w 0x81623f800a8393 0x1a6434989a50392 0x15b42b8856f0d36 0xbfa0e4c05d012e) (w 0x81400586451502 0x15c42b681c90b4e 0x17404b86990ade 0x88c113859c812f))) (q (q (w 0x88410e859c8393 0xaa63c2831e840b 0x13dc21c893710dd 0x2dbc32881d70bca) (w 0xbfe1f78a2e8567 0xc7c52f822d0b5a 0x166a0e9c03703a6 0x22a21b1c489091a)) (q (w 0x22bc6e588190922 0x147419088b11156 0x15040ff438b812e 0x8141c583a3062e) (w 0xd8c52f80370392 0x13a20e4c05d012e 0xed41e184f7085a 0xf5458941ff86d6)))) (q (q (q (w 0x22bc19082311162 0x1adc4558451074a 0xdac0e48dbd0d3e 0xe2e04b852d006e) (w 0x8c445489a91161 0xe2c18783a31156 0x30401584630a86 0x14740ff83bb0a02)) (q (w 0x72430880531b7a 0x25c296803706d6 0xbd2029c3b700ba 0x14c00583ef076a) (w 0x14b401b836b0616 0x56c30885ad012e 0x1740e485af0fd6 0xdc0af897c80a7))) (q (q (w 0x366435b852d04da 0x25c3f5805304da 0x14e02e81c90b5e 0x13d4005852d03a5) (w 0x14c34e84b70972 0xd8a029c09700ba 0x1a9c3f2848917fe 0xda41b584eb006e)) (q (w 0x17402987e709e2 0xacc01b4053812e 0x14c02e84dd0a5a 0x74c48b4053812e) (w 0x12dc34e805d0a5a 0x14e04b805309ea 0x14a0adc1f103b9 0x1b8a029c0970a62)))))) (q (q (q (q (q (w 0x150c092415f9542 0x191c1218a231506 0x14c2d383630bb6 0xaa2029c05d012e) (w 0x726018800b04de 0x258c04580a50015 0x1a640fa86bb0d72 0x29a402e85710ade)) (q (w 0x14c34980970a5a 0x15c3f089e2814b 0x138c0648a03006e 0x16b400d84c90116) (w 0x14b453489a5014a 0x1a6c34c8693012e 0x15e02e80530ae2 0x15c06381130391))) (q (q (w 0x14c2b785710ada 0x350a029c05d012e 0x350c48d40578702 0x14c02e836f105e) (w 0x22c29c882e8117 0x19442f2408b80a6 0x29658087ce812f 0x253458686970d75)) (q (w 0x5ec16f8d1d0b42 0xeec09d40c98b5e 0x12740d241c9815e 0x1ae20d2c05f07d6) (w 0xb7c6b141d38d42 0x1a8c53641ff82f6 0x4ee1f7813a84df 0x2ef2154c651189d)))) (q (q (q (w 0x32fc52742b38a72 0xf840b382bf00f2 0xf8434585d285bf 0x14dc4e642df85be) (w 0xad661382b485eb 0x203a185c2691b31 0x474566430f8776 0xe2e1bb8d168703)) (q (w 0x91c0de82010d05 0xe3e00c81b6848f 0x32a21cdc5b10369 0x275446043b582ee) (w 0xf4640f8d30879f 0x22ac44c881b114d 0x80c073835487bf 0xe7c1d28d411a8a))) (q (q (w 0x15b42d782a881cf 0x54e3a681528553 0x10162b8817500bd 0xda1f1c3e311cd) (w 0x22ac3798931070e 0x1a4c2b887ce870f 0x111e2c688c88817 0x22aa09ec13d0309)) (q (w 0x131a0c2c8af11c2 0x36e4176446b8e92 0x1ab465c880a85db 0x14bc1bb86f288df) (w 0x1a5449a894e88f7 0x143c687810b1b5e 0xda23ec52f0de6 0x11fe23e847b05ea))))) (q (q (q (q (w 0x784248ca2b006d 0x11ec297847f171e 0x1bca0f0c8af08fa 0x17d438d447d86fe) (w 0x2f9401b447f8be6 0x154a23dc47b0927 0xcc2978d9f01ba 0x22442e08481090e)) (q (w 0x11ec0f086c30dde 0x3764568b8f0a5e 0x78606e8af50925 0x11ee30388030d01) (w 0x3742978cdd03c1 0xe2c159803681bb 0x374297805d05ea 0x10fc104801e81bb))) (q (q (w 0x19a40c981e708ce 0x2b042bf8c691292 0x20ac4d48ad9035a 0x17a44c28829104e) (w 0x187c5398be10aba 0x78606e88b0803f 0x78426a801f1151 0x7e45688ab0a3a)) (q (w 0x15520f0c61f18d1 0x1cd20f3c481091a 0xcbc3cd871b1716 0x28ec526844904e6) (w 0x52432e899d0aba 0x232104c9c31662 0x6e2139c3f1000e 0x5ce046815502e6)))) (q (q (q (w 0xc413942b38016 0xaa139c18b006a 0x115c17acd451ad6 0x135c20b84150246) (w 0xe7221fc2ef002a 0xc411f81bb1392 0xaac0c54467806a 0xaae23381bb073a)) (q (w 0x104e1f584990825 0x6ea233c19d0b41 0xaa24cc179047e 0x115c24dcd450b76) (w 0xfa40338417082a 0x43c08e800b09ae 0x5467d84cd0102 0x232040c5b105de))) (q (q (w 0x18c24083b9139e 0xdc1f5843f082e 0x542d884990102 0xaaa040c4cd05de) (w 0xf346a2802b048a 0x8fc51a42ab85ba 0x10541f38037011a 0x26c0b982dd0556)) (q (w 0xbbc00a806300ce 0x9ca046c081099a 0x1f6c0dd815502ee 0x2041778015047e) (w 0x20ca0b9c4cd087e 0x6ec12583930dea 0x9940418a170316 0xf9c24582b3000a)))))))) (q (q (q (q (q (q (w 0x10fc0b9803715ce 0xbbc00a808d09ae 0xaa046c081099a 0x1f144f681570946) (w 0x20404280150066 0x23408e84d700ce 0x334a0b9c4cd05de 0x23401981730012)) (q (w 0x23604084cd002a 0x98c1a586a505d1 0x28942a7417382aa 0x44400484a30822) (w 0x10420bbc10f0936 0x5dc16e83cd0946 0x33520bbc10f0936 0x135c03381770802))) (q (q (w 0xbbc00a811d0222 0x720bbc08d099a 0x5dc410401d81ba 0x5de26682ef002a) (w 0x1334177812909ad 0x357c1f382748317 0x6ac015839d079a 0x5cc38c82dd02ae)) (q (w 0x1c220abc34b0d4a 0x20cc66a83750a66 0x26c0ab85b70102 0x5dc041818b00ce) (w 0x5417784cd011a 0xdc1b8849a8103 0x26c040849d0946 0x5dc042818b00ce)))) (q (q (q (w 0x2fc015408185de 0x20400a8a08810b 0x1a6c34e83c2802b 0x5626680148103) (w 0x6ec0dc824502b9 0x26e057843c811b 0x1a5c34985af03fd 0x664048827c817f)) (q (w 0x23dc3888775195a 0x24612887d10fb2 0x55e36c860b1315 0x288a0b9c26d150d) (w 0x169c4b14177840a 0x6ee06e8b1e8317 0x11c05241ff9162 0x1d5c09b80478f9e))) (q (q (w 0x9ce14f890284db 0x172a13ac4cb08d1 0x1af214fc41f0c5a 0x18945c842ab8d42) (w 0x1ec49585910b1e 0xba625f86ea8567 0xee601281d10f19 0x20b21f3c51d1039)) (q (w 0x1dca200cc130a42 0x1cc02d841d008a 0x11612984ad016e 0x326a039c91102ad) (w 0x148c15940b791e6 0x12b451e83e1156e 0x1cc58b415792be 0xace1d4896c80e7))))) (q (q (q (q (w 0x278431a84750b21 0x35c0f78332882b 0x199a0f7c27d04f2 0x4e461b433386a2) (w 0x7dc01582ed01da 0x1b642308261187a 0x4e61a086670d42 0xbb601280ed186d)) (q (w 0xac3a380491275 0x98400282ed172a 0x199c35086d908c2 0x22c09c42ed8682) (w 0x7cc537413985da 0xb9c15542ed851e 0x107e6228886882f 0x26b2071c52101c5))) (q (q (w 0x16bc0b842ef85de 0x864373443d8b4e 0x35c03f443f8dc6 0x5240008c3104f2) (w 0x1dbc4b38c1280ff 0x207425f8b2481af 0x93222bc97911ee 0x68457f447583e2)) (q (w 0x9da245c3a1074a 0xfac4e542778ada 0x154425384d28933 0x16ac13b449b8aa6) (w 0x10ea26bc17b0983 0xdb41d144e99a3e 0x245c27444eb9a82 0x13ac0ed44e98876)))) (q (q (q (w 0x15b462844ef8062 0x46c0ba84ee89e3 0x181c541856d0b3a 0x1a040d784f1006e) (w 0x16ac31d86870942 0x179427485f88237 0x5d4303863b0ada 0x13c401b811b0982)) (q (w 0x1a0454186870942 0x19fa08dc5ab0c76 0x46a260c605094a 0x113c2ee411b8496) (w 0x13a62ea859a889f 0x355a277c4611029 0x72419144f19abe 0x221a191c56d006e))) (q (q (w 0xaa27ac8470586 0xa34032820109de 0x2052032c265142e 0x262c40a44ef9aaa) (w 0x13be17184ef199e 0xe840ce8c5b0b39 0x362c52f44f7874e 0x17c33044fb820a)) (q (w 0xe7c11f819d0b3a 0x13ba27bc4f709f6 0x1a941a582e300ca 0xac122871280cb) (w 0xd2c40a84611612 0x100445b44ef80ca 0xe0401b44fb91aa 0x6ca0d1c1790346)))))) (q (q (q (q (q (w 0x110a050c39d0142 0x92c4ed899101d2 0xc8a074c34b05c6 0x8fc0d581a913ca) (w 0x99400583a70742 0x102414585d104c2 0x23b4305812300ce 0x19407484ef0c12)) (q (w 0x196171834b0d4a 0x3a64588bc30dc9 0x1654326812383ea 0x20469285e50c36) (w 0x2c1ab856d04c2 0xe061b680368647 0x3a2112cd25044a 0x8942f2861b0c9a))) (q (q (w 0x30dc34a83c307da 0x15b40058323051e 0xb8c1ce83570ba2 0x9940858a048647) (w 0x89404b80368813 0x67c2d244438ada 0x3469244ef8b36 0x1024221864f0bca)) (q (w 0xc8c132828f0d2a 0xb8c2e8856d073a 0xc043e080e884cb 0xdc08781090636) (w 0x186c32685d709e2 0x6a42ce805f014e 0x99411f81ab033a 0x333c00a8a110ada)))) (q (q (q (w 0x18ac17a84550516 0x17e09482e300ca 0x119a0cec36d062d 0x16bc07441a98356) (w 0xe741ab812306ae 0x4742b682e30352 0x2c0ba814281d3 0x48e14686950786)) (q (w 0x1a5c34e80811bb1 0x15b417180e90246 0x19442eb803700c6 0x284430d85d50c9a) (w 0x1aaa074c05f002a 0x22b4452888b05fa 0x48e45788b11156 0xdc1b2836d06f2))) (q (q (w 0x5e40ba800b0346 0x3a42cd85a50b5e 0x540328a110ada 0xa32074c05f00c6) (w 0x10d41e180810d2a 0x13bc2d281750016 0x15b417180e90c9e 0x17c03180151422)) (q (w 0x1f0c0068bac8103 0x2041dd856d0bca 0x8fc00681da81d3 0x17943e182250142) (w 0x2402f856d01d2 0xb8c04083ed0776 0x116c39282908143 0x9144c0861910ee))))) (q (q (q (q (w 0x6e40da811d0146 0x19442ca8599006e 0xb8c050861b0c9a 0x2041f6805f00ca) (w 0xa2414289188143 0x20402f83bd0142 0x122456881228143 0x1a5443b89f307de)) (q (w 0xa340fb85d903b2 0x5d413181550286 0x204050800b123a 0x15b4171805f00c6) (w 0x13a202fc065002a 0x1962b684550876 0x20634a869d1891 0x1672050c20102b1))) (q (q (w 0x28e2b8817f1486 0xf92074c56516fd 0x12dc4c6412383b2 0x68e6a08a0a82ff) (w 0xcca0d4cb090dad 0x262c28c83510096 0xbac26786a1102a 0x76e17982aa8357)) (q (w 0xda112c37b180d 0x121c2f142638226 0x98418e42658bbe 0xa2668f8bba850b) (w 0xa4600485711025 0x35bc27883eb0031 0x251427185a30106 0x260c6ab810f08ee)))) (q (q (w 0xaae0bd85ab05a2 0xe6c2018a710d05 0x34dc01b8241146e 0x9060bd85ab0b46) (w 0x64123815d0371 0x168c04182411a9e 0x11dc4a284e30ae2 0x16ac5868d47021e)) (q (w 0x11ac397408382f6 0x6e62448b2082bb 0x932120c535006d 0x91e1d083a7043e) (w 0x14d41c340e581ca 0x1994515840d006e 0x5a3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,224854557343762),(6,1532073),(9,1004406083547447455),(10,110513066680473),(14,136355080093915),(15,1117024664688517339),(17,224855228514332),(23,222656339492894),(32,1270064574820999191),(33,103373414390132628451999768),(34,27505276271264826768171027),(35,604170356437490934879188353175),(37,604186374962882274493014966424),(41,139654688628923),(43,140203236221103),(46,16711991515),(47,594282856382804848253833912473),(50,8744815164409612288203),(52,10403119253),(56,139104932815035),(57,139104597401787),(63,762594035856640981818644127768),(64,950360688592978072),(65,596756921559801500884354351273),(66,7527086826525925015688),(69,16711901371),(70,70124486750208470048587912),(72,883906115040616682517260697625),(74,139104932995291),(75,8671010170415783207082),(76,12654718653737749102600),(77,70730720777161780380655810),(78,7010587004609114611861),(79,7010609527555859161247),(80,130303403532450),(81,8560329679583434801315),(82,604170356437490934879188353170),(84,100063678767145),(87,1044962122311262411),(91,572023680042491977),(95,1121531012893302953),(100,9187519004478375534750),(101,8892402629447102455981),(106,75264155594624207359910034),(107,69825095778326),(110,2089179),(111,999919527894007980),(113,38387342839920893937467462),(114,72542485981406365985513621),(115,9298226478424239046832),(116,1878057675569782834),(117,139653682085999),(123,131956831412335),(126,115463853326510728799469599),(128,102266595188891),(134,122608030015637),(138,1148518520964989081),(140,89620667891861),(141,132506923622569),(143,1053946229137195179),(145,1058449279075770522),(146,918837140133372064),(151,136905573720217),(153,1342130966160039973),(154,130869835760325128897200163),(156,139104932552885),(157,70126220951337324852560030),(158,819750801170038951),(159,4132421980222996709406),(160,71939794188730202393526444),(163,1085488470972539040),(165,11363460092572981370921),(169,14499375053308271304738),(171,886468435455337409074866700343),(173,1053939631262097570),(174,441397848157077526),(175,4686036005155095937084),(177,1612349146650714147),(178,1612358492499599401),(183,563016481123041336),(184,1080956278068961333),(185,846779545894019226),(187,8892375605650315149487),(190,102266796671027),(191,1058467972921188506),(193,8523251547150365376687),(194,138554572218460),(196,139104395952301),(197,136905372786869),(199,69827377897575),(200,9187577530382676279444),(203,1116985074618114085),(206,846779546229620895),(208,104465953955995),(209,9335174019113975005371),(210,616567892599445575253282594985),(211,614090803816416128958354473145),(212,9335151511563211866269),(213,1139547609486500009),(214,3416427),(215,132507057873052),(216,76473229078274965308424379),(220,122608902586519),(221,2089043),(228,8560329705973593170078),(229,1085479673134489769),(231,14316384837781590286364),(233,139104932921560),(234,1058459173606678686),(237,139104932790425),(239,37783101309035419548426281),(240,1630372891680661578),(243,131406136729760),(247,6247289200000490015721345511735332),(249,11476992165),(250,16712007833),(252,1080961229026295973),(255,1032275),(258,1044962122311016623),(260,229256563875893),(262,115463336817676664395079716),(263,1612358492500017231),(264,67103500542403732950991004),(266,855785096552456355),(274,8670811988391068295322),(276,1121528811789648041),(279,14630772831),(285,8707782039930974535836),(286,1121523864524366022),(288,140202699505838),(291,8855283933277144285344),(301,8670825501939333480621),(305,122609372487854),(306,1062978719843999914),(310,338961782761239591486953846065591768883352),(311,136904768397481),(313,4612172440176251281444),(314,16711753897),(315,1085496718383702182),(320,15385147538217070002205),(322,846779546430947482),(324,8670960626972128280735),(325,846777897163456660),(328,1044962120566096035),(329,103366442483865),(330,17114652847),(333,71335294313361752313847966),(335,109411771653785653128945743),(336,1062978719441445059),(340,1121525515335098537),(341,8892371075659388567721),(345,4464553463685130420277),(346,7010587004609114628248),(360,17114734775),(366,106663500767381),(367,103366957935122991328600089),(372,14093884489945483558935),(374,4949373465269850170478930781577368),(375,1085471975143637145),(378,7527100343922078220436),(382,13909417057456738754619),(383,71939609590683977129517219),(384,1121497472553877640),(389,1099005316765769891),(390,1080992568865448047),(391,1071984270166810819),(392,1085470876840091808),(394,11274723365),(409,139104060088493),(414,112162871140533),(415,102816619602077),(417,1076488967493869762),(430,1612350796187099174),(432,12080971813),(433,1044962122311393487),(435,16711590041),(448,113262516986030),(450,140203705950383),(453,140203236507823),(454,8670969634170376544442),(455,70125077028004430244774040),(456,999917878492258489),(468,1860040527677186101),(469,122060556337309),(470,104465887043750),(471,1085489570752602272),(472,229254751608882),(473,128451984265228652957433923),(474,1148518522240229545),(475,14832853164),(476,9335124487216131694765),(487,13209003790334295916614),(488,73753219748578353382531220),(489,26106028066),(490,131957099847791),(492,846779546229661850),(493,122608164405407),(495,1612420623430647915),(497,886398317388752269324367151122),(499,1720497661725335607),(506,1085497268139319472),(507,188022797328454),(509,812122518572179546708199587848),(510,810731503931039785),(511,571996610686721521227194974366),(512,69826371084310),(514,1044962121035882659),(515,1878054926186668087),(517,69823841733316148160954516),(521,70126220865768382243831944),(522,14094924830806597296166),(523,139104932790453),(525,1612428869230190665),(526,11363464596172608577555),(527,14094456486682390388790),(537,69823804997469932564807875),(541,119860459299015),(542,9187528014422650347573),(543,210015244501039),(546,11363757365882918445097),(547,108208159068432950658654246),(548,195719647174733),(549,138554572267623),(551,8781713157805590585549),(552,846779546632339631),(555,15237582607670458122295),(564,136903694819497),(566,210015244394575),(567,8855491066420986871864),(569,208915598319661),(570,1080961229026320552),(571,574474002033287802400930152614),(572,1657386792527847503),(573,8892402629447505428653),(574,140202632241335),(575,1783494179231195164),(577,1040445327000658083),(581,76169337236240345477677211),(583,9187519004479382216873),(584,140203907203230),(585,17114448046),(586,71637046152936537535758494),(587,11585118262331840045098),(588,8892402627248079364297),(589,9150670550130689835160),(605,14631461027),(606,34156102471260894323499061),(608,1085498367852478669),(609,628946084140271246017618886854),(612,1121496373377835144),(619,1085496718316200105),(622,139104932946139),(623,208915598368813),(624,127008828309650),(625,15504007314),(629,918837140133249183),(630,71335294322393693130547373),(632,1040444775902650537),(634,9371765728147974070329),(635,2832521350170258207633406925691644648774508709),(637,9372063002006861496342),(660,1540300897052647497),(677,1080994218401947820),(691,1711436585461260333),(699,73753109108662251763941538),(702,132505178448053),(707,1098981125563646105),(710,1612349146919657510),(719,1067474620473901240),(734,136904768413877),(740,229253677752355),(744,846776247090700436),(745,1540276157235519513),(752,14967070894),(757,13577366650333441122352),(764,1085496718383702214),(766,1711436585461309485),(776,138554573168874),(777,71939757254703061325463722),(779,138554371817629),(785,1139544862318100641),(789,138554573168797),(796,75264118597542821405933727),(798,103371643899063402742136914),(800,9187523510278704185545),(814,195720250826797),(819,139104060145845),(822,8707921672961711890605),(827,7969853728537095381128),(840,237501088940082),(870,1139544861043286202),(873,9335174019113035456680),(884,4685968447312394436646),(891,103371643980144688172253238),(892,1139544858895540408),(893,213859441066002),(894,216058464321554),(895,26374594578),(896,218257487577106),(897,222655534088210),(898,220457182003228),(899,224855362748446),(901,1058450378587398298),(902,3481897),(903,23019331640),(905,103365905555609),(907,132507192090782),(909,217708402933788),(910,220457316237342),(911,222656205258780),(912,139104932954331),(913,999920077648904267),(915,1540314641753325623),(916,233103042428978),(917,231453774987314),(918,1148521271623344298),(919,235302065684530),(921,881445951957044213214049804316),(922,418884248469340188),(924,3252503),(925,23576045938027306682605586),(926,1396149973036736537),(927,4169446090902021226537),(928,3219739),(931,71637488735172821102379162),(932,3514711),(933,6369414459848786694579663816376346),(935,1787970838340345922),(938,17114685662),(939,1121500773102297238),(940,139104597278901),(941,3219755),(944,623994324130717185557332091084),(950,1062978720179642575),(951,210015244476478),(955,13825851553),(957,56078985773096),(958,1711436585461702716),(960,1058450378654703779),(963,3416379),(965,16711753909),(967,3219773),(968,8670969634171383292090),(969,1117014768144220360),(970,1080995317913796767),(971,139100771770522),(972,3416411),(973,229254751731762),(974,132506050961561),(975,139104932954299),(977,3481929),(978,3187019),(979,1878129702909657138),(980,9371999958213174616116),(981,900819985864548403),(983,52178243255081260601996605983754985491),(984,824257148703932567),(985,102266796236863),(986,207266465407038),(988,3449175),(990,3219805),(992,139650460467263),(995,9187523480589272662152),(998,9187577554023518503065),(999,73751264213560905136619668),(1001,572023679236948024),(1002,1085495068512084144),(1003,3481957),(1007,1139544862318485692),(1008,136901748498596),(1013,1121520566123585717),(1014,33854018603831621241389086),(1015,3800349060048760324114),(1016,11363613216609780801565),(1017,136905372713161),(1018,3800470677032324612118),(1020,76171182144862937689981130),(1021,227055728476210),(1022,136905372377257),(1023,900828239852978331),(1024,12214296627),(1026,73751411801025943231070356),(1027,9002956967258451517603),(1030,100617260621977),(1031,1071984270166769859),(1034,16980345013),(1035,1878101106748964923),(1037,1612350796187099209),(1038,1720444882952609847),(1039,15906611389),(1042,14832697541),(1047,17114579131),(1049,139654890127590),(1050,819738703185780789),(1072,4686036005156035461182),(1080,1917027),(1083,1135039063399309484),(1085,16980517045),(1097,103366643867802),(1101,1085495068377850032),(1128,67103352887380302600978590),(1129,119857573224594),(1132,8523301092793580413097),(1133,1067457577842262189),(1134,544989436484976690),(1135,100066833260583),(1136,68727597834332),(1137,215509513912350),(1138,616566079173800136168311373990),(1140,1720444884026351671),(1141,104466155479194),(1142,139104127639708),(1143,122608969900226),(1144,8892402629444485013660),(1146,995410429366206640),(1147,3383607),(1148,3088695),(1149,71637525696215513090637978),(1150,27505866598602031528951835),(1152,100067638714425),(1153,230905831325756),(1154,167680623869980),(1155,216059135492124),(1156,2878034374362090684444),(1157,1148549312391004318),(1158,140203773485214),(1159,8781708649255677542556),(1162,128655343509562),(1163,14698569890),(1164,1099007517198532786),(1167,93695551328666912121307177),(1168,100617059377312),(1169,846779546229530778),(1171,3481959),(1172,2941239),(1174,4464382312605236477972),(1175,208923115888765),(1177,855786745887121574),(1178,139104597156043),(1182,131405465510046),(1183,107900798860221099312390203),(1184,11585118260682169860122),(1185,1121520566123536562),(1186,132507192058014),(1187,7748648061243099940566988172492855),(1188,1630365194897940522),(1189,873798943896707223),(1192,16712106137),(1193,1139543212849496237),(1194,3383655),(1195,11363757331797856657444),(1196,16980476085),(1197,1121530463808970968),(1198,1121496924677259414),(1200,115461271264294843655635003),(1201,16712007861),(1202,26106159122),(1204,4464440851153048338457),(1205,136905573990583),(1207,24093073464),(1208,136905574121655),(1209,3252519),(1210,13909097259547165507620),(1211,3088753),(1212,3383679),(1213,4686017981958144327735),(1215,9335110951675620638893),(1218,572023680512278584),(1219,16980213949),(1220,132505178308764),(1221,16980353196),(1223,4464382312605236477988),(1224,1085470876437389472),(1225,927842690590458006),(1226,33249260510079333622497321),(1227,140200283381914),(1228,999920077649821786),(1229,138665908974841367788668502024),(1230,3416445),(1231,563016480049299512),(1232,140203907670206),(1233,136905574195369),(1234,136905574113449),(1235,4464607518428148195369),(1237,102816686727318),(1239,227057674633295),(1240,9187302806956243468435),(1241,1612347497383321641),(1242,855787295844245658),(1243,210015244378174),(1244,9187334334903219437619),(1245,229256563843149),(1246,16980549684),(1247,17114685671),(1248,126458804101314),(1249,3416421),(1250,3416373),(1251,16711876789),(1252,113262516822174),(1254,140203236507855),(1255,8781695141208057634985),(1256,1612358493171146790),(1257,196819494158374),(1259,136905372541081),(1261,139104396091548),(1262,8707723493685574607012),(1263,31133455840298598169796663),(1264,1720444883556876367),(1267,1603350194001715241),(1268,11585118262331840045082),(1269,1711436585461309493),(1271,1053941280126509177),(1272,2877975834164675854366),(1274,3383639),(1275,2810153),(1276,933445176447453751115191377970),(1277,75264635286534615270334622),(1278,7220852289221464919815161859260444),(1279,8670987650768714547362),(1283,131405465313438),(1286,69827109306430),(1287,3407993),(1289,103915929796773),(1290,71939646596776409353797790),(1292,1085489569477165209),(1293,17114579127),(1294,314470019238834525277763575849),(1295,139104597278877),(1296,1080992565644075062),(1298,14832672962),(1299,130307833176236),(1300,17114579143),(1302,15704498285),(1304,8560329682332281020552),(1305,208922913775676),(1307,72846340749794557503545480),(1308,1148519072331595936),(1310,1540287703718445129),(1311,213310356422684),(1312,8781690634857973596329),(1313,8818561578617231671459),(1314,11363460092572981239833),(1315,1139547607674609832),(1316,102816351060133),(1317,999917878492258463),(1318,208915598762044),(1319,13208332681418425950249),(1320,1711436585058926652),(1323,1603350193397932105),(1325,89464975092337560468619289),(1326,8855473066866287550488),(1328,486442641329111076),(1329,9297996782744386895935),(1330,195720318378020),(1331,139104597270716),(1333,846777896827854997),(1337,1720444884228071518),(1338,7010605019007892521111),(1339,11364045560524539576356),(1340,1540282755110592537),(1341,544992186069491734),(1342,4464364296557258154004),(1343,4686036004055584063548),(1345,1085498367650930864),(1346,819747501359702073),(1350,3449143),(1355,1603340847884443689),(1356,1071985917487964323),(1358,563016481123303480),(1361,1004406083547381919),(1362,1711436585126027341),(1363,563016481458847800),(1364,1053937981860438183),(1368,1085497266528452719),(1372,217708537167902),(1373,12655038424156780027926),(1374,1603343596931948585),(1376,3481969),(1378,210022761488511),(1379,9187559540726466937017),(1380,207266465562715),(1384,140203505017054),(1385,8117553791813754970268),(1386,1657393389933281360),(1388,3449189),(1391,37782916801080429493321778),(1392,13245041498890372005926),(1393,11363464597822077575204),(1396,32644797429120939409686569),(1397,213860246470686),(1398,15705358435),(1400,139104597278907),(1401,1085488470972506271),(1402,17114685615),(1403,140203907309743),(1405,11437553315291949621286),(1409,210015244181535),(1410,9335151491219226722459),(1411,9335151501666667946194),(1412,131957302050973),(1413,11585127268431583174682),(1415,4464598508477295796265),(1418,196819964190758),(1420,1085498367650898096),(1421,132507124703401),(1422,104466222547101),(1423,1785939),(1426,11437553315291949621270),(1428,17114316974),(1429,98967321780281),(1431,208919893876844),(1432,195721459228708),(1433,188025011920966),(1434,2804125800877313556508),(1435,17114316895),(1436,855787295844245674),(1439,1720444883825385566),(1440,229255087349810),(1441,1884259),(1442,12080046131),(1443,229263610101810),(1446,10200997911),(1447,16980541675),(1448,855787295844130979),(1449,93091900048575593386844185),(1451,15704399981),(1452,1878054926186668085),(1454,115463853326510728799469615),(1455,1067481766225600674),(1457,1121530463137759433),(1460,1121530463808970936),(1461,544989437088956466),(1462,38386272807148185243189276),(1463,1062978720179380399),(1466,68727597793340),(1467,181974275031068),(1468,13208440772759499759657),(1469,4686017989107923009592),(1470,31132717844412317951049746),(1472,1878059874593038386),(1473,100617059377302),(1475,1720444882952609823),(1477,218259165700130),(1478,4612231013359887515701),(1483,1080995314088116392),(1484,34156102471260893316792361),(1485,14021128846211247677481),(1486,855786745685754026),(1487,1720444884228071486),(1489,1139515171880190122),(1490,10920724722354997215240),(1494,102266125508775),(1495,9372026982009962094644),(1498,90069069184355891866329122),(1500,66527030820914),(1503,1099007515789025443),(1504,93696436758871651297673241),(1507,7748766872050261587590893558546460),(1509,1860047126156525638),(1510,104466222547103),(1511,1878059875398467634),(1513,752757008528485587979675664392),(1514,16980353213),(1515,13624737991),(1516,1720444884227596335),(1517,1720444884227678255),(1518,1032518465439106550546737545252),(1521,1724940786870951977),(1522,2089119),(1523,12618036862263828602905),(1524,2804179850670448672796),(1525,28412782306225840886005785),(1526,544994384287301682),(1527,15975132599651529965590),(1530,11474446821033299599385),(1531,93696436745360302324047897),(1533,1751970081485447198),(1535,5050909321196418182810300444950690),(1536,1630372891680661546),(1537,71335294362929935181734050),(1538,13208364209366475989071),(1540,69520023853916902279889046),(1543,140203705983159),(1544,1085498367919587535),(1545,188025011920918),(1546,195717969240100),(1547,1720444883825385534),(1550,1837510434241421378),(1551,93091900048575592447320089),(1552,1720444882751307807),(1553,1711436583984922653),(1554,1720444884228071515),(1555,10403119255),(1557,136905574113481),(1558,136905574195401),(1562,8892371085556134215816),(1565,604171565474004530247731839138),(1569,66527634800690),(1570,210015244632155),(1574,1085488470972506272),(1576,1085494518957334697),(1577,1139544862318362811),(1578,139104597450939),(1582,1878060973500547109),(1585,13020651699),(1587,107212853936277),(1589,1139515171880214698),(1590,1085498367919587497),(1592,1099002567986733237),(1594,29621708125840470060711961),(1600,66527030706212),(1602,126459072594119),(1603,73751264213560904868102295),(1607,1040435979809603753),(1608,1720444884227645487),(1609,1540282755110658079),(1610,14094852773211955413023),(1611,837759151493054619),(1613,1540300898462031945),(1617,1121500773102297254),(1618,4686036005154961473596),(1619,1720571878760570927),(1621,113263322398919),(1622,11437233557519181594646),(1623,73751264213560905069519000),(1624,98966986522773),(1626,103912238424172),(1627,8781713157805590405283),(1630,1148518522441580710),(1632,1711436585125765173),(1634,604184259195119492702319968408),(1635,1148520721666203814),(1637,544994935116832809),(1642,122060287901849),(1643,16712114300),(1644,8855513644349823500479),(1645,140203504623791),(1649,102265051635863),(1650,1080966173539803194),(1651,74054897792164145543757970),(1653,990912328505049247),(1655,16712114228),(1657,1135006073419169829),(1658,9039976580387847266495),(1660,38387453497865138430525490),(1662,855784546461147305),(1663,8892402629445894406300),(1664,9187582058724067082448),(1666,139104060408012),(1667,1139543212849725672),(1668,9335156015712863756496),(1669,1085470876638748832),(1670,8892393607402762928297),(1673,1085498367919579337),(1674,210019539738715),(1676,107212988154007),(1678,9187550532427431878822),(1681,72544183289042124225577054),(1684,71335294344902343740719266),(1686,8855437073258942890144),(1687,77076621914775524683792534),(1690,103915929772194),(1694,945824577541351404649922805790),(1695,139101912670395),(1696,13691756731),(1697,140203236245679),(1698,13691756725),(1699,8523224525002509721750),(1701,13020602547),(1702,56826302738952798155849876),(1704,71939646596776409353871518),(1705,92370051023005),(1707,1040435979809628329),(1709,1148550411634589886),(1710,131407411994782),(1711,13825990839),(1712,1085497266528575663),(1713,574474002033256276653447127206),(1715,1040432131183288470),(1720,828762948562706592),(1722,118761014730912),(1725,1135019818724311220),(1726,12215083159),(1727,418884248804884508),(1729,115461271264297046370148446),(1730,986394983572717723),(1731,1603373833904807989),(1733,1144028117624897718),(1744,9002857885317668946084),(1746,14093884488297558556734),(1747,106663500800151),(1750,139104060407995),(1751,990912328102305951),(1757,777501304935034428973220593690),(1758,138554573144173),(1759,13208377722364716572713),(1760,122604070314046),(1763,927842140230459543),(1765,1711499815500619836),(1770,1144046259231162536),(1775,93701048998901009083236414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2455997 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2012120c5330481 0x276c307867914d6 0x2aec53c42eb8696 0x6a2191c079057e) (w 0xd2c36d41a986a6 0x4a4266855686a3 0x14cc110803686cb 0xdd450d8be50de2)) (q (w 0xe6e1208a1a870f 0x342a1ddc2431ae1 0xe921a6c98b069a 0x226a1f2c24306ee) (w 0x261c35086bb072a 0xe5635086d50dae 0x2a1f5c35b1b49 0x183c5134087810e))) (q (q (w 0x198a201c3950c06 0x287a204c0330062 0x1a841ca89db0806 0x2154191883e872b) (w 0x199a191c87f111e 0xbae173834b05d6 0xe9a04ac095163d 0x1a8417544038c46)) (q (w 0x229a175c3950b6a 0x1e9a206c3950b4e 0x31545a7887b02fa 0x156c1f08a4f0fba) (w 0x1a8444c884f10f2 0xe542d985a70b6a 0x314a206c40d012a 0x16d435083690da6)))) (q (q (q (w 0x241221ac40d072a 0x52c52282370792 0x1dac0cd81650b02 0x1fec3a987dd0fa2) (w 0x3c129855b16b2 0xb44458414b858a 0x199441c814b0887 0x16cc44c840d012a)) (q (w 0x21942d388a7109e 0xbac1ca85b506c2 0x1a8409784351116 0x2e6443c4095881a) (w 0x22ac42788a9114e 0xbae0828d2c8297 0xe564248b9910d5 0xc7c1a2804f0199))) (q (q (w 0x197c69782270e5a 0x11f4378848d0f2a 0x68a206c26706fe 0x2bc43cf836f08c2) (w 0xe2c1c180368347 0x7221c5c6f3139a 0x19841a1803109c6 0x138404d41c9890e)) (q (w 0x1b6204dc1c9061e 0x1a8422a86150406 0x12520e4c721012a 0xda187c03306c6) (w 0x284c051830f19d6 0x261c22d89a5102a 0x1a7c25b800b0db2 0x14c3908b0915a6))))) (q (q (q (q (w 0x1a8427181c901ba 0xbfa051c09500ba 0x1b342f0852d1486 0x28c2d6869f096e) (w 0x284c34f84b70016 0x2c2436c881515a6 0x7242718721134a 0x17406e80530d42)) (q (w 0x53c5d740a3812a 0x2b6441386eb0afe 0xd6c58587890f0e 0xac20e4c879109e) (w 0x15642c981c905b6 0xbfc4b881c885ff 0x22c44458559134a 0x2c4671869f0a3a))) (q (q (w 0x261c49a850115a6 0x1b6440a8b070642 0x1a8439085e71612 0x25402e80dd00a6) (w 0x222a051c0a30972 0x28a0e4c87904b2 0x164c4d840a38a1e 0x97c18580a50d3e)) (q (w 0x16bc13740a585aa 0x10b404d426f80ba 0x643e3409b81ba 0x101413a80d485ff) (w 0x35602e85af0016 0x273c01980310cc1 0x138c2d780dd0192 0x1ffc27f40c980ba)))) (q (q (q (w 0x10cc67381a5104a 0x14c2f086610066 0x26c25b84e301ba 0xbfa0d2c05d0b5e) (w 0x123c0bc820507d2 0x35427185af034a 0x34d427b41a580ba 0x37a17fc5af040b)) (q (w 0xbfc0de80df848a 0x17841788019096e 0x14c40783e902f2 0x32427181a51a3a) (w 0x35404d80dd0012 0x26e137805d0b5e 0x13f405780c50275 0x12e400385af01be))) (q (q (w 0x31612283b704ea 0x3141b188ef0985 0x16bc00380dd04ea 0x26c02e89a50d26) (w 0x2fc10281bc818b 0x9d44d280190d26 0x14c06282f10b5e 0x14137805d01ba)) (q (w 0x9d411440538136 0x7d413780530137 0x168a029c05d0b5e 0xa4404640c5928a) (w 0x3261b783a0811b 0x356128814f14c1 0x1bc429a8533140d 0x37e663837f0de6)))))) (q (q (q (q (q (w 0x2e9205ac0b51211 0x4fa09dc1670572 0x65407e8165082a 0x1d4c3bc87dd104e) (w 0x158c071413f82ce 0x7e2071c3e1095a 0x11843334165843e 0x8741cd4195902a)) (q (w 0x6c415041a5855a 0x2c0ee88d30c12 0x1a4c4d58215009e 0x11d40f8802b0df2) (w 0x11441cf83a10342 0xda45d187970676 0x4a4266854e809f 0xdc0ea80968363))) (q (q (w 0x7561db8288812f 0x5961d381650741 0x1bcc37886550481 0x28f403c883683bb) (w 0x7c631e86f7098a 0x22146ef8bf51089 0xe6a0fccb1f1172 0x14044420599b6)) (q (w 0x1600280cc8113 0x1aa066c0070199 0x1440054007800e 0x1ae135800a80a3) (w 0x2a024c0490015 0x154005404d809a 0x18e031800a80ab 0x1aa005c0c30015)))) (q (q (q (w 0x1374051406b84d2 0x30e46c806a8147 0xa7a10ac2670449 0x9645e0421d8ac6) (w 0x24615f8090843f 0x154a112c0dd0819 0x3fc6dd426b8242 0x8ac15640f981f2)) (q (w 0xb6c1cd8375070a 0x26ec5e3426f8d2e 0xf6c49e83a28513 0x289c1d58127091a) (w 0x1a24301860f13b6 0x92c25385b71636 0xdd416b839e8523 0xbfe3528b4e853f))) (q (q (w 0xc2e12089cd0925 0xc3e09482d90749 0xa9634685890549 0x2220edc4d103b5) (w 0xab44ae8089821e 0xd0e16a825f0302 0x132c1b1c2db0d81 0x323c16b847687b7)) (q (w 0x101634b869302f6 0x129c0bb89451429 0xa5418541778d26 0xc2e09482ee852b) (w 0x31b2206c7b50d55 0x11ec5d644158b56 0x18ec349842d84ee 0xaf412880fc8867))))) (q (q (q (q (w 0x119e23b82ac886b 0x11ae4f086351809 0x11de6d381090199 0x42623b81090009) (w 0xb3c1b489ab11d6 0x127c33f4477867e 0x12b45f6447b8b52 0x123e12086f4890f)) (q (w 0xe7c09382490055 0x3022249cd450742 0x97c4c94495808e 0x12de51688ae893f) (w 0x313225cc52b1929 0x90c34044c3899a 0x356a268c945006e 0xb6c4d544dd86f2))) (q (q (w 0x251460884d089c3 0x138e56486b289a3 0x13a62d5817b0b45 0x13aa26ec53509b9) (w 0x13ae0908675094a 0x3432277c2410ddd 0x29ea27bc24b094e 0x20244bc86e701f6)) (q (w 0x90441740fb8d56 0x85c2c5452f95ee 0x1dc26242178b1e 0x24ca03bc4ad0a46) (w 0x16e435c44c586d2 0x15c12045238996 0x350c59440578716 0x14de57b8b288717)))) (q (q (q (w 0x147437a861b0b19 0x1ca43a4892703e2 0x21e40b382590e5e 0x161444586df03fe) (w 0x2cdc0f845398ac6 0x150e2c2872f0e92 0x5f412c87fd1095 0x7fc29c85431116)) (q (w 0x9b229cc5630dbe 0x9b66628ca304be 0x213c2da8a371651 0x132c267801905b6) (w 0x156613786ba8a87 0xea445787d113cd 0x9b443245898ac6 0x7fc2ac86b50b12))) (q (q (w 0x63404a888b0dbe 0x133c26585390a86 0x133c29c82db0b0a 0x2684453426d8996) (w 0x22ac0ee88a904da 0x14e61c588a684db 0xd411589fb0de9 0x67c09b8639030e)) (q (w 0xb5412f8757190e 0x1a8c2678ca30b7a 0x1eac5e741378b0a 0x1eec49388a91036) (w 0x20045e7419f8f6e 0x20fc5f3887e8a87 0x206c44c4559913a 0x67c2ac85430fba))))))) (q (q (q (q (q (q (w 0x7fc26584cf026e 0x9b444581dd0dbe 0xe941a3824c826f 0x14e20cfc1210742) (w 0x12f44324137826e 0x229c44c83e11152 0x222c13681370716 0x77436f81ff0996)) (q (w 0x99c53a8d2e826f 0x1bcc28e8d2284db 0x1402a8576897b 0xc7c18b80e1019a) (w 0x89c13684bc8a73 0x1bcc3ca82410a66 0x4dc02b86f10a6e 0x15e26584cf03ba))) (q (q (w 0x15a09bc3df1151 0x7fc20341dd86de 0x1edc0ee888b0dbe 0x22621efc55b10f2) (w 0x7c428e87dd0836 0x132c36f81ff07be 0x21e412c879b099e 0x7fc0ee888b0ab6)) (q (w 0x15c1ba88a70dbe 0xf7e4e6803683bb 0x2040268d5318cd 0x13635189430f9e) (w 0xddc120837907bd 0x9b202bc1dd00ae 0x14d41208533044e 0x37c23e86f105c2)))) (q (q (q (w 0xde424840df86fe 0x77c45941dd86ee 0x77e42888b9116a 0x217c43684ad0729) (w 0xf8a136c86910ce 0xd7410e804506b2 0x21541938c750c3a 0x214c418884b10ae)) (q (w 0x249c2bf814f19e6 0x1cac39487d10fd2 0x36f457684ad0ff6 0x3744a8826d03be) (w 0x16cc35e82b71116 0x11629180570d72 0x1bc437783770481 0x146c22e841083bf))) (q (q (w 0x153466a8127002e 0x8b401b849d03ce 0x1a843798be51452 0x9b602b846901ba) (w 0x1bcc1c8849d19b1 0x9b435e8c2d16c6 0x9b60ef80570eaa 0x249c40c86cb079d)) (q (w 0xf5c0ff87290ff6 0xe5c2ab84110a0a 0xc6c25183cd0642 0x49211dc0cd0476) (w 0x292411d8027024e 0x2bb429c824f18c6 0x26e40224125802e 0x1b7c6de8611024a))))) (q (q (q (q (w 0x1bb429a861b01ba 0x89c110822b0c96 0x254423489c70caa 0x196402b896b0d7a) (w 0x1160ef826d0482 0x68c0dd89b90295 0x192c376896b008a 0x90432a86590456)) (q (w 0x11a44e381df04da 0xc5c445404580ae 0x21e2092c321064e 0x7fc6de884f01aa) (w 0x1143508cef04de 0x192c02b86df08d2 0x90432a865915da 0x2b1a022c1df04da))) (q (q (w 0x1140ef82410c96 0x52e02b86bd0d72 0x1af435c8045158d 0x292c01b41a380ae) (w 0x8b40d186490ce2 0x15c35c814b0de6 0xcc175414b83be 0x5f41938ade8347)) (q (w 0x14144178a1b1116 0x12045768a2d0a9a 0x7740d180370ca6 0x77c02b86f3045a) (w 0x7fc66b8cef008a 0x21e20ddc6df0296 0x94c128888b01be 0x240c36f81ff0e56)))) (q (q (q (w 0x89c5768a2d024a 0x6ec12086ed0caa 0x52c34b8cef19ae 0x68c01b412583be) (w 0x196432b838b0482 0x77c02b81250c86 0x11602b89c7008a 0x261202bc929123d)) (q (w 0x1eba092c6270a4a 0xe12000c0610002 0xe840fd824d172e 0xdd416c8129061e) (w 0x357c0c180368297 0x6ee350896a8347 0x2322039c6a100e5 0x77646088cf0c3a))) (q (q (w 0x114458861f1155 0x88603c8c1283f7 0x304a0fdc1fb1151 0x33d437740998132) (w 0xda115c9a50de2 0x8ee18b837d06f6 0xfa420c8a2515e5 0x256c11e801702ee)) (q (w 0x16b426584a713ae 0x42e085800482ef 0xb5412f83430099 0x93e631869e809b) (w 0xaba136c9171285 0x19ba137c1831b8e 0xaba170c6ab12ee 0x30c6b1406b80d6)))))) (q (q (q (q (q (w 0x16ac00e40c382f6 0xc6e063892285d7 0xd6644382c110b9 0x1b4003894b00d5) (w 0xa4012851a800f 0xe9440f8d6080d7 0x1b612181290526 0xc3a1aec509133d)) (q (w 0x13ba1bec24b06ea 0xe165f2871715ea 0x28b21c5c99d13d5 0x2c7c3cd43918b8a) (w 0xe5645382530ab6 0x10cc2f284c10875 0x1574454863b0bf2 0x169c5b486930f36))) (q (q (w 0xbe44f58b1f1156 0xe564ce839504a6 0xbc418ac31512ad 0xe564e28395056e) (w 0x20e418a82c5109d 0x169c21685de862b 0x28cc455856d0c76 0xbe466085e713d6)) (q (w 0xe5402e899d064e 0xc1e47e8306872b 0x136c5c5812b1281 0x2e042e38306872f) (w 0x12b45e743078f0e 0x2cc05a43cf917e 0x1e1c24b89e90382 0x20fc1ba82ee8167)))) (q (q (q (w 0xaf4164884f10fe 0x20fa05ac8c7058e 0x231c05a82c90252 0x16ac26e84d0816b) (w 0x54438d83970f4e 0x255c42a85070a12 0x22cc05a84450d96 0x94c1c288c7145a)) (q (w 0x1e1c4e2899d064e 0x22da05ac0dd072a 0x35ec07341c1879e 0x17d418340e7873e) (w 0xf9412042ef8ad6 0xbbc1cb879a860f 0x11343c3832704a6 0x179c1c880b485df))) (q (q (w 0x11fa05ac99d1982 0x3304364850905de 0x27144ab899d064e 0xc9c4ce877d116a) (w 0x154a177c0dd016a 0xdc24780ef0902 0x91408a83550482 0xc3c24583a11242)) (q (w 0x220442083750252 0xb1c15e82c910ae 0xbe43be82ef056e 0x267419386c304e2) (w 0x286c48040ef816a 0x336c41a411584e2 0x8fc1d28129107e 0x213c08a824106ee))))) (q (q (q (q (w 0x45615b82c70592 0x267405a8af51b95 0x2d46e5423f864e 0x18f2177c327133a) (w 0x1c043a5856509b2 0x27d41cb879b025a 0x1c6c4ab86af1012 0x1d7c000841d011e)) (q (w 0x1c1439b827b0e3e 0x1e1c1298cc1089a 0x26742b386c90fe2 0x1f2c2858327138a) (w 0x330422687f10046 0x26742b383270d92 0x2f94485412d938a 0x2d0445e41df83be))) (q (q (w 0x286c568812d116a 0x45411f824105de 0x2d406e825301de 0x3be57a81de816b) (w 0xa5407781c1118d 0x3741ca8253016a 0x94c1cb8c5c816b 0xc9c3648cc10f0e)) (q (w 0x1d7c0004115933a 0x6382871f0e6e 0x36451684730b8a 0x330436482c9089a) (w 0xe543c3899d119a 0xc9c13f8ae30716 0x2096c9c504a6 0x11343c3825308e6)))) (q (q (q (w 0xc9c36480d91982 0x2714193827f133a 0x26746608a2d0b8a 0x25940e7400184a6) (w 0x11343cd800100b6 0x267436480d91982 0x2714129832704fe 0x1cdc23987048003)) (q (w 0xc9c3648cc1089a 0x136c39a41c1933a 0x1cd426a84fa839f 0x73c1828b6d0c6a) (w 0x216423984d7117e 0x24c16288d51106 0x70403082c90576 0x1e1c5168001007e))) (q (q (w 0x4b457180b5072a 0x1b2406c8cc1089a 0x94c193827f133a 0x6451b4001938a) (w 0x39c09084f7006e 0xfe1258d5f074a 0x179c33f863f1459 0x24e250899d1982)) (q (w 0x179c00e876d1459 0x1cd45b689f8803b 0x94c1648b530d5a 0xc9c364844d138a) (w 0x44ce8cc103da 0x39e08a871a816b 0x2d441d81158a12 0x1b2422681ed003a)))))))) (q (q (q (q (q (q (q (w 0xe544ce83271982 0x216205ac4650002 0x1c5c0a786850496 0x14245b680b3118e) (w 0x11340f6801d116e 0xc9c66086c90bce 0x11940198001133a 0x128404980b5072a)) (q (w 0x24e1758196803b 0x2942059c14f0001 0x1d7438d874b0a12 0x1e6c52b8b8b11fa) (w 0x5440a480e90ab6 0x16dc2d5889f117e 0x24c45b80b310b2 0x26744e1832704a6))) (q (q (w 0x24e00083950f0e 0xb245a980e70e69 0x1b2422689c504a6 0x267466081ed064e) (w 0x113408a40b38002 0x33040f683270d92 0x20ea05ac001133a 0x2cc41880b505d6)) (q (w 0x27140498445072a 0x39e4e284448127 0x11340f680b50e69 0x267419386c91982) (w 0xfc42740e98002 0x45613882b7106a 0x39c08a87f101d1 0xc9c36182f90d92)))) (q (q (q (w 0x24c00e89c5133a 0x1e6c25980b881cf 0x1c6c2bc87450e02 0x281c07985ff0e0a) (w 0x31b427b8019036e 0x216412581450bce 0x1c042af83b081d3 0x2c640bc838e822b)) (q (w 0x1bac1f5861b117e 0xdc0998a8d1052 0x3cc01680f917ee 0x4543a1875d0172) (w 0x51413882f90a0e 0x3a436588590496 0xd6c24b812b03ca 0x10743c388831616))) (q (q (w 0x39c4e2884316a6 0xe54000801d0126 0xb64ce832704a6 0x1c0426d855f0f35) (w 0x1b2c016871b0e6a 0x125c09581e501d2 0x26744418b0b06b6 0x24c00e80010f0e)) (q (w 0xc9c129841d16a6 0x39c1ca8843138a 0xfe16b803e805b 0xfc44182bb0059) (w 0x1b0c13882f910b2 0x39c4218093003a 0x76000814f072a 0x7446680b31081))))) (q (q (q (q (w 0x1c0a00ec38b072a 0x1e6c3af84b1095e 0x267452685790e96 0x250409581ed0f0e) (w 0x1e1c129873501a6 0x1b24226800103da 0x2d44ce8cc1064e 0xa8433683b68003)) (q (w 0x283a016c5730872 0xb94149403f8002 0x2ce38b86848127 0x8d205ac1210a92) (w 0x35742d240b997b2 0x68408440e78ada 0x3e612f8cbc81d3 0x97c352834b1b41))) (q (q (w 0x11845588ca4822b 0x2cc516412b8a0a 0x18344c340b38bce 0x1532096c4f70522) (w 0x8aa099c4a10faa 0x1fe20a8c5af0c9a 0x15b42cd87611956 0xe9c69a81bc82f3)) (q (w 0xdc09081d5048a 0x5d43c881790c9e 0x298c0fc408d811a 0x21e43d9873c82eb) (w 0x5d400e87791072 0x1784046401d9116 0x22c4154800d003a 0x1a843518cef0d2a)))) (q (q (q (w 0x7d400c8151017e 0x1a8c11485af05e2 0x23621d87f8803b 0x22b200ec2750039) (w 0x13424a40bf812a 0xb5434e86950d32 0x52e168814a809b 0x20340a8c9451aa1)) (q (w 0x5e609484c282eb 0x14ea0cbc015109d 0xe841208d8b0226 0x4a46268cd500da) (w 0x7f412341b7899a 0x21ec36b81bd874e 0x65e05481968383 0x73e09483070f39))) (q (q (w 0x756251850d0a9d 0x5417281290381 0x31320e0c34b0d4a 0x133409484a700da) (w 0x2ce410d839c80db 0x79644581df86d6 0xc8419a8ce50d8d 0x26744bc881d03ca)) (q (w 0x22c4356880b1012 0x4a428e8879032e 0x14b4298803700da 0x75c59c41e585ca) (w 0x25ec44a833506d6 0x79400f82ff11ae 0x14b4298803700da 0x65c17286a90a3a)))))) (q (q (q (q (q (w 0x344020401f90f2 0x2ed4020c3030612 0x1fec015813103c6 0x115c03387450ebe) (w 0x26dc055871d005e 0x23a407e802f80de 0x9645928afb06b6 0x202c3c384d51116)) (q (w 0x1ab440488f712f2 0xb946a281df040e 0x4a426681d51162 0x4c63528a6681a3) (w 0x7c43c819701a1 0x2bec01788e881a3 0x22c45928b5d06b6 0x1e1c26a82e504b2))) (q (q (w 0x202c44588f712f2 0xc6a017c6ad1012 0x3514079802f04c2 0x13b46c2850283bf) (w 0x28b421b829b005a 0x141401b86c50bce 0x35f418e402d876e 0x98414580ab03e6)) (q (w 0x267401688ae83cb 0x12742a786ad1016 0x351409881df006e 0x3440cb887903aa) (w 0xb6094801f099a 0xb40178b031161 0x65c356880912f2 0x4a400f81d510f2)))) (q (q (q (w 0x1dbc452401f899a 0x20244bc88b10f82 0xe740eb8474805b 0x186c1ab856d0c26) (w 0x309437186e71152 0x22ac11788a51066 0x22c4356880912f2 0xb94356802d04c2)) (q (w 0x19c0f2402f9a8a 0x129c62681b70a36 0x65c00a82e5005e 0x13346a2801f0252) (w 0x56425d8806805f 0x34619a82e50b0e 0x22c44538b7b1151 0x177434980d08263))) (q (q (w 0xdc246847b0262 0x5419a83a106da 0x1184014801f032e 0x155428e836508a6) (w 0xbc2518129099a 0x346172806d0382 0x1c5c33981130749 0x65c2d481310282)) (q (w 0x147422984610052 0xd9409484cd0aaa 0x1b40e0802f0946 0x18a098c0d105ca) (w 0xfa42cb85990286 0xa0c143811f0812 0x27040048d28823f 0x2ac08f863b190a))))) (q (q (q (q (w 0x103c0f381b90a76 0x155401481310cfe 0x118426681291aea 0x6dc036836508a6) (w 0x70401784a301a2 0xb2036c2e5003e 0x1b412386ad066a 0x4a40cb801505ca)) (q (w 0x7040178029003e 0xb619a80c8803f 0x1ac4ee82410aa1 0x91c0b281bd0742) (w 0x1b24457402f81ba 0x267425183650a0a 0xbc40583211a8a 0x4a426681cf0d5a))) (q (q (w 0x11d2017c01505ca 0x18c6a6406d8436 0x47412480cd000a 0xdbc01681a1073e) (w 0x3741728335132e 0x65c017801e805b 0x6f4199401f8382 0x222017c34b048e)) (q (w 0x1a8c4ae8ca3025e 0xac404482ac8157 0x32659888ae8113 0x215a068ca2d1539) (w 0xa9a08fc853031e 0x1c02098c079057e 0x2e6c13e871b00b6 0x53c4e1899d138a)))) (q (q (q (w 0x1efc3468bee80b7 0x1e415f85d30fea 0x20e444c83e102ce 0x1c4c0de4143909e) (w 0x28fa0acc2f30252 0x1b120cbc5f50be6 0x36c39a41b7945a 0x70619e83d8837b)) (q (w 0x73e2b6864f0bc9 0x22202bc0571b7d 0xeec01b408984d2 0x2ae44b9816c83ab) (w 0x3b41a9828e82db 0x9845ce41df8d4a 0x79e31388e283cb 0xb14346856100b5))) (q (q (w 0x1f841b382ec80b7 0x98435182e7066a 0xda4074889283db 0x4fa074c2db1356) (w 0x9e457489c50c02 0x4fe0a782510572 0x29f20fcc7391571 0xc60e4207858e)) (q (w 0x1a3412a82570b02 0x30e16b80c28007 0x5743ee829d13a5 0x86e28281b682bb) (w 0x238a070c0e10211 0x4041d042298eb6 0x4066a5838d02fe 0xc6209ec2230279))))))) (q (q (q (q (q (q (w 0x9d40bb400b8016 0xdac1b688d082ff 0x5f43748a470a3a 0x7ec458805702ce) (w 0xadc20b8b4f114e 0x1140e985b90d7a 0x2543508c2b0996 0x25e429086ea80af)) (q (w 0x15c42f8abd0fa2 0x2d3c0fd88a51162 0x132c02e8045082e 0x15e04a86a11856) (w 0x11445285211161 0x8ae3508c2b00ba 0x1bf45fb821d11c5 0x5ac0b48a8d035a))) (q (q (w 0x20a441384b3096a 0x8ac3758cf90dd2 0x212441882510bd2 0x229445880571096) (w 0x2d3c45381fb15da 0x16e435e82b7082e 0x132c02e804503a6 0x15e04a86a11856)) (q (w 0x215443f8a1d10d5 0x229c0fd88b100ae 0x1af415b8417169e 0x132c02281d30b72) (w 0x15e04a86a11856 0x2de40b3825115c1 0x231442b888110da 0x2d3c45388b100ae)))) (q (q (q (w 0x16e435e82b7082e 0x30ac265804503a6 0x2ba202bc0950d42 0x217c4258a97127e) (w 0xd6c440887f1442 0xd5c523888b02fa 0x2d3c0fd88a700ae 0x30ac4588095082e)) (q (w 0xadc0e985b9008a 0x15e35084cb0d7a 0xbcc45784cb0376 0x22bc35084cb0d7a) (w 0x6ee350895082d7 0x213c3ee89a5026d 0x254455873f0f36 0x1a845a788a90aba))) (q (q (w 0x21941298b1f026f 0x33e20e9c0a31116 0x6ac191855d0f66 0x7ec45881bb0a42) (w 0xd420fdc045012a 0xbc1a185470142 0x25408a81ab0b7e 0x258c4e382e70376)) (q (w 0x6ac40081fa8357 0x222c0e989c7163e 0x28c45286a1169e 0x2192051c8af02d6) (w 0x1c458f8139026e 0x4de09c8879168a 0x1c6038833b01d1 0x22bc0b580a3026e))))) (q (q (q (q (w 0x14c427980968147 0x25e48b856d0a5a 0x396633802501c9 0xc7209bc06f09c1) (w 0x88c554410b8216 0xcdc19c8109063e 0xda407482af055a 0x61a09cc69705b6)) (q (w 0xce4084870b042a 0xda407482af055a 0x1224320410985b6 0x129c0bf87f3047a) (w 0x16b4084416b8b66 0x25ac13383630272 0x14a0bfc2750996 0x252a029c05d003a))) (q (q (w 0x209407683c31962 0x33542ab84850912 0xc0401984a10992 0x133c09482f3015a) (w 0x4a40ea84c88357 0x19f466a41bb85e6 0x6ec33b8111074a 0x4a417980ad0356)) (q (w 0x3112056c4cf03ea 0xa8a0d5c81912f2 0x3946a540398072 0x67a072c28b051a) (w 0x25c10880311b5e 0xedc2188ad30d3e 0x25e1a38d450692 0x4040c8811904d9)))) (q (q (q (w 0x3940b281270a82 0x271c1b382e7012e 0x1a8c02e89a50116 0x15bc031840a812f) (w 0x2bc65540e58ae2 0x1a4c34a80ac815f 0x133c00d82f30d7a 0xd0c02680a4815b)) (q (w 0x2961258712809b 0x124a080c9531315 0xb3c25284a11abe 0x6461288bec82cb) (w 0xb4c19a83690741 0x2724042419f8252 0x35144c88105024e 0x21625084a50396))) (q (q (w 0x5b2082c56d18e1 0x5b62ad89d3042e 0x1fba0ddc1d7006d 0x92c14941d380f6) (w 0x7ee25c8aea83ab 0x25643ac8201144d 0x1cd2100c2ff0d4a 0xe7a108c1eb0892)) (q (w 0xe0210bc24b05c6 0x116c227421d86d6 0x11c45bb84228447 0x17342e785690882) (w 0x1b6c1d589da8457 0x19f447a42358202 0x8f62528d071a0a 0x8f44ed867b1639)))))) (q (q (q (q (q (w 0xe64342423d846a 0x145c252860d0aa6 0x27c211ec23d130e 0x2de460b8b3f01fe) (w 0x8fe4d9856308d6 0xc7a120c3af1a09 0x386133823b01c2 0x8ee1a586a50fbd)) (q (w 0x131a123c2570e01 0xf401c4269854a 0xf62ba8cb68073 0x2efa085c10b062d) (w 0x3d44f8426d8976 0x100406b86330c62 0x3c16281370132 0x30b409788991072))) (q (q (w 0x34427829705f2 0x309206bc08b114a 0x213c06b88ab17c6 0x229400688b11152) (w 0x11dc43240d78116 0x35e06f808b01ae 0x1b468c81030749 0x61c48c8b6900a2)) (q (w 0x99c6138215063e 0x22c06b826d001a 0xb6c4d584c506d2 0x18ac003830081eb) (w 0x1f346ae801b0bba 0xda423b800d16d2 0x15cc34f83c1101a 0x26ac07a894b04ce)))) (q (q (q (w 0x35c136807105b6 0x3413381090116 0x4e2038c08b01ae 0x3404582670212) (w 0x27dc0cc40d780e2 0x20e4162800f1826 0x3a419c80070602 0x1bc0bf801b1132)) (q (w 0x26ac45881610302 0xb6c1b480df098a 0x33bc427836101ae 0x229400680710d46) (w 0x2ffc2cd40078116 0x35e47283f080e3 0x37e09e843b0bc9 0x1d44aa89fd1629))) (q (q (w 0x24409d899b0ea2 0x20e4197832d001e 0x226412882b9027e 0x5ac43280ad06c2) (w 0x1c46f887903da 0x22c4225818f109e 0x1d60518073008a 0x13042cd80df0b39)) (q (w 0x2b62b6863b0b4e 0xa1408583c100a9 0x21946778261020a 0x16c3a940558116) (w 0x2440cc8c150afe 0x5641978839001e 0x15415c814f04e6 0x78c0fe889902c2))))) (q (q (q (q (w 0x243c30c85ad0b4a 0x18ac22a80650876 0x21e403985df0bca 0x2b445585f70ada) (w 0x1c0458075114e 0x35a02ac0a3109e 0xffa02dc42b085e 0x1ad46808557020e)) (q (w 0xc4c5e6803680cb 0xc84127869f07da 0x21941b082b904e6 0x17dc2b688790fd6) (w 0x75c051884f1156 0x1c04580ad00da 0xafc00780988123 0x45c2678839169a))) (q (q (w 0xfbc24485530a9a 0x21dc0328091077a 0x88c44c805b0bba 0x1c42ce808d0b5a) (w 0x7640e881d7027a 0x1cc452887900aa 0x15b442780451162 0x22c03a88a7015a)) (q (w 0x2cbc1d14055800e 0x209c10e8121133a 0x11445888a5188a 0xdc30d88ab0bee) (w 0x1b402a86510c9e 0x28c03a88a7015a 0x154a02dc0070116 0x30ac014806b0952)))) (q (q (q (w 0x2a8c1d18697049a 0xc8410e8121033a 0x21941b082b904e6 0x22ac2fb807310f2) (w 0x213c003808b015a 0x16c0f680370146 0x229c02a864f0ca2 0x22ba02ac00d00ea)) (q (w 0x3544558a2d012a 0x2194128855d0e7e 0x3442780551152 0x1c43c808b163e) (w 0xd9c3dc872680b7 0x22ac1178a731052 0x16c022818b1162 0x22c58f80551152))) (q (q (w 0x71202dc00710f2 0x1e2c0a140658452 0x22c0068b1f114e 0x219402d800710f2) (w 0x213a035ccef12a2 0x2bb407588a7132a 0x154045800d163e 0x114003887904a2)) (q (w 0x392003c06b00b6 0x1342de40558d36 0x374452404d8d46 0x20cc0ed805680b7) (w 0x1e2c6ea405782d6 0x1c02b827502ee 0x1ae2d683da80af 0x16cc41986c30145))))))))) (q (q (q (q (q (q (q (q (w 0x11402b83db00d6 0x1edc64d80579132 0x1c44580a30002 0x229c45280451162) (w 0x22a202ec05d10ca 0x5843eb82770192 0xd8418a81990ee2 0x1c44580010ea6)) (q (w 0x213c0078865058a 0x7d441c80570136 0x254457805d0b4e 0x1014117896080d7) (w 0x10f44d28053003a 0x22c4035805d1baa 0x21940008827008a 0x76003888b0146))) (q (q (w 0x1a8c2d789a31065 0x1b0c00e8963008a 0x32bc05540538146 0x97c1b382e70d46) (w 0x1a8c24a405d803a 0x97c029836705ce 0xd9c026805d003a 0x25a026c053003a)) (q (w 0x22ac5cf88a90ada 0x304c45388a50316 0x2a343a4882905be 0x2d3415f82a30efe) (w 0x13443c87c104b2 0x22c441c8053109e 0x1c445804506ce 0x2a003c01d00ae)))) (q (q (q (w 0x164078400b98c6 0x34bc11380e0803b 0xdfc13380dd181e 0x1161cd8031006a) (w 0x2dac1f0879b02b9 0x166a026c55b095a 0x1c2e14053815e 0x16600388ac80af)) (q (w 0xbda02ec00709a5 0x1c0d3406b800e 0x1ce003879280e3 0x20a003c0070935) (w 0x13a44e783bf0d36 0x18dc0fc40758b56 0x27d45e580430c6a 0x10e35583e11012))) (q (q (w 0x2292041c5031149 0x251403a408b89fe 0x236480805880eb 0x1262048c2e305e9) (w 0x207c2cf40958c8a 0x2661a58194812f 0x127a04dc64508f5 0x16c406140a3859e)) (q (w 0x2b61b88cfc8157 0x162027c267009d 0x80c02540af830a 0x30e35281a88097) (w 0x74a064c5a902e9 0x97c0d2407d80fa 0x37622c812a81af 0x229206fc9171149))))) (q (q (q (q (w 0x10e445240e18862 0x3a621488a481cb 0x2292078c4371149 0x143c45240f58a1a) (w 0x41628888a48207 0x2292083c52d1149 0x144c45241098a62 0x45e27c88a48217)) (q (w 0x2292063c0c71149 0x2f445240c18182 0x4ae28a88a4817b 0x2292097cd851149) (w 0x1404452413789fa 0x33626a80cc8273 0x146a002c4d50009 0x135429d413b89aa))) (q (q (w 0x12e012804a827f 0x35a03fc25500fd 0x2e411c40d7859e 0x15c40c084668173) (w 0x27d44aa81568287 0x277a0abc8090aca 0x351c02a41598ac6 0x15bc12f82d31296)) (q (w 0x14415840558ae2 0x2d5c45540518112 0x2664086813882bb 0x5240b48134821b) (w 0x261a09ac55d0386 0x5a636b86d50216 0x5ae066800500c5 0x56a0bac10b0055)))) (q (q (q (w 0x1314228839f16a2 0x1b720adc369062e 0x4ac0ba41779a7e 0x19610980648257) (w 0x26620bac1bf03c9 0xc4401b417f81be 0x1a241fa84eb0a92 0x1b6c4c582491a0e)) (q (w 0x41c2a941858676 0x484003418b8942 0x334024418f8212 0x307c4828bd28093) (w 0x12346af83a2832b 0x14fc29e81010492 0x2512080c6db1316 0x41401541998242))) (q (q (w 0x9409d41a581ea 0x4bc09b40258052 0x5fe081817e8053 0x213a0d3c21d0631) (w 0x30409c41a9858e 0x70e30d8140837f 0x362c6b082630481 0xcec4ed8bd5094a)) (q (w 0x26620e2c987069e 0x37042a941d181c2 0x3c4083899883a7 0x78e074899883b7) (w 0x1c4a0f6c0f10bb9 0x160a0fac2450406 0xf243b1856102a6 0x7a459a80b914ae)))))) (q (q (q (q (q (w 0x54e08186da8173 0x7a62ee80e10055 0x7b20fcc51d1331 0x79a0f6c56d0c9e) (w 0x350400541e78c52 0x394070821d006e 0x15b401e85dd01e2 0x714185400b96de)) (q (w 0x3942b985dc807b 0x714478812e838b 0x31c4da412f8182 0x7b45b7821d006e) (w 0x3842f141c5866a 0x6d42db801883fb 0x2d41d341b38366 0x6946a282490c0e))) (q (q (w 0xe4c67f41b581ea 0x15d461d4213824e 0x3c44cc42158d26 0x266458281368447) (w 0x80e36a86d90406 0x324a044c1810111 0x2d7c0ce422781fe 0x243a380cd0062)) (q (w 0xc634784e48013 0x7340b9819d0009 0x5ce24181ce819b 0x228c1ee851f07ed) (w 0x1acc40489f5024a 0x73638b8140833b 0x1c5a032c0651291 0x3202097c12f018e)))) (q (q (q (w 0x2bb446e41498292 0x8be12a82468453 0x1d1a014c0df0051 0x22aa08cc11900d2) (w 0x19211cc8a9184a 0x2e7c30f847901fe 0x1bfc5dc406594e6 0x5fe54c817e81ff)) (q (w 0xac01480c10245 0x5fc07080e51a7e 0xdec30940298206 0x424083803703ae) (w 0x5fe1dc82670052 0x5da0f4c8ed03d1 0x4dc07085d50d2a 0x193c01b80c70116))) (q (q (w 0xee401441778ca2 0xa6081856d02ee 0xf5c0378071055d 0x15b40bf8b331826) (w 0x222c43c88a704ce 0x27d41ab861b0c42 0xda037c6ab1012 0x193c0bb80718212)) (q (w 0x39463141778ca2 0x3040eb83d90bca 0xee40f48037068a 0xa40bb8109020e) (w 0x462014c56d0206 0xf44066800900c6 0x984352898b0206 0x197403240098682))))) (q (q (q (q (w 0x6b42e48ac112f2 0x202c40888091386 0x196083803680c7 0x4da066c52112f5) (w 0x40c063c0c70212 0x5de5ae8d3c8233 0x3041ec8065026d 0x46408189db0da2)) (q (w 0xc2032cc550d2a 0x38c44c40318842 0x199a071c8a9114e 0x23ec0df41198682) (w 0x42e08581d082ff 0x15742f8814d0afd 0xe0c0028048829b 0x7dc1e88c6b050a))) (q (q (w 0xd0413086d91316 0x30c4ac86a500b6 0x12b4159400590f6 0x30e56486aa8093) (w 0x146417f80090231 0x25e42908d828013 0x2445886ab1012 0x2617f88150206)) (q (w 0x2600482010229 0xd5c4cc88db0a95 0x22a45398b9f0a3a 0xcec34a86970db6) (w 0x1ac4404897915e2 0x6fe62188a88233 0x251a0e8c2030956 0x1a54445899917ae)))) (q (q (q (w 0x21e428e81d10d26 0x25e408c817d1b06 0x1ac4455880911ee 0x25e411c8009011a) (w 0x2404686b11012 0x2f5c4cc41d19162 0x21e44bd89470a3a 0x23dc4bc80291116)) (q (w 0x15b404686b11012 0x304a0fbcb4f0d2a 0x2ee4101c6ff00f6 0x3f447184ad13ea) (w 0x23dc4bc8c91168a 0x1f4a122c6b11012 0x20244bc841f00de 0x67417c82450d62))) (q (q (w 0x33443c406f811a 0x7dc037888b011a 0x22c40e880091156 0x341405e88ec80df) (w 0x336084810b026e 0x1b6c18c80bb11d9 0x222a05dc33b06da 0x4640be81bf08ae)) (q (w 0x8e404686af1012 0x1abc404897910f2 0x644439410b811a 0x42c465888703fe) (w 0x42e4558009011a 0x79c03d84bf01fd 0x3f44bd88e9164a 0x1abc404897911ee))))))) (q (q (q (q (q (q (w 0x5f4445887900f7 0x238a07fc08d0052 0x94421a8bb90406 0x27d447b897910ca) (w 0x25e464886af1012 0x12b409286af1012 0xf5c52081708233 0x2ccc30d862913e2)) (q (w 0x217c20f84b90fa6 0x3fc09284ad0232 0x20244fa89790ada 0x1bc004808d0d5e) (w 0x1b6a037c10b1156 0x3fe2f3857b14ee 0x3365a786950199 0x2312037c06f1161))) (q (q (w 0x23408c886d0322 0x464455410b895a 0x40c0048879011a 0x18a037c8b100de) (w 0x574432855d0752 0x18a08cc8091152 0x46435740638bd2 0x147439141918012)) (q (w 0x6764548a7303c2 0x40c0c881bf8956 0x20244bc880b035a 0x88a0e8c8ab0d5e) (w 0x2b40738d5f0372 0x39e0bd8d67191e 0x33434a86971baa 0x240e88b4f0052)))) (q (q (q (w 0x1aaa014c10300de 0x25e40df81198232 0x1aac4058809035a 0x6e608180091156) (w 0x1a5434b80e71655 0x6e40818b4f019a 0xa603780090052 0xa425681911155)) (q (w 0x27c464781708323 0x12e43b7843f06ae 0x27d443282970a42 0x1abc092880912f2) (w 0x2d3c34b84ad1156 0xa403780090322 0xa425681188323 0x323a08cc0091156))) (q (q (w 0x25e443281a91a2a 0x2d3c34b86ab1012 0x2401481910232 0x1d62004c8b100de) (w 0x138a014c6a50206 0xa64372406f861a 0x2ee44048979083e 0xa4256806f0d56)) (q (w 0x1be004830d15da 0x21e40df82510451 0x20244bc880b035a 0x42c081808d0d62) (w 0x1bc455886510f2 0x30c014406f8012 0xad2014c009061a 0x99c027816105b2))))) (q (q (q (q (w 0x223c4e883690f2e 0x202c5ac80631176 0x672031c811124e 0x18c2558c450206) (w 0x25e440581ad061a 0x1aac4328aed1012 0x2403780291156 0x3442740299162)) (q (w 0x3dc5ac89a71116 0x21945a18879114e 0xbfc04686b11016 0x23b4060817e80c7) (w 0x40c445833b02a6 0x1a3c43c84ad00f6 0x2d3c34b869500c6 0x18e17f88ab011a))) (q (q (w 0xb5c0eb81870569 0x13c5d1878105b2 0x13e19d83690f2e 0x2d3c34a810303b5) (w 0x21945a18b5880df 0xda061c6ab1016 0x3340378171015a 0xbfc25688650206)) (q (w 0x30a037cb4f0d2e 0x13c445806f05fe 0x240318b4f0d2e 0x361a004c8b10052) (w 0xa64548865001a 0x2e8c4c580bb0375 0x2d3c34b821d12fe 0xb94094802e809f)))) (q (q (q (w 0x18e1fe884e805f 0x27c2037c0e50105 0x5d44a4407780ee 0x2ee5cf861f06ae) (w 0x2192061c2fb173d 0x28207bc8390592 0x15b40f9826502e6 0x4666af826e8217)) (q (w 0xa54004410b8216 0x5ce0be8b4682e3 0x202c0ff89c30052 0x3bc04686df0d62) (w 0x2372014c1710012 0xa4455417583fe 0x2e0c18787b08053 0xe6c1c38be5076a))) (q (q (w 0x5fe004802906ea 0x61e00482050051 0x894445825302e9 0xa40b8818715da) (w 0x219436f817f0352 0x243437740298012 0x1a6c2e88b0913fe 0xdbc1a581df01da)) (q (w 0x25c1bb8379006e 0xa440a895905c6 0x7d402540ed8012 0x1a9417180ed0056) (w 0x12e014809912b2 0x2a1435888171015 0x45444581ff005e 0x80417f800515da)))))) (q (q (q (q (q (w 0x1b7c014804b052a 0x180c20a40058012 0x2f44ed40098c76 0x48408181370482) (w 0xcec10e83a28053 0x276c0958a1e805f 0xe92025c1690c1e 0x1a1204cc12106e6)) (q (w 0x26438b80370942 0x180c12582d7015a 0x16205ecb4f0d2e 0xd6c5f540ed800a) (w 0x4a401e80a4822b 0x29605e80ec807b 0x261c306889b0da9 0x92c2d584050806))) (q (q (w 0x41c03940bd85ae 0x1a5c05680370942 0x26409681030096 0x4b4071824b05ae) (w 0x29607680a5017a 0x3341a7871703d1 0x180c08181530312 0x202a056cb4f0d26)) (q (w 0x342205ec4ad02e6 0x13c6d684a10c7e 0x2d3c35880ad017a 0x234004860300b2) (w 0x2605280ed0476 0xbc10e809f006d 0x3ac174402f8676 0x23dc43c8b2506b6)))) (q (q (q (w 0x202c404879b12f2 0x27e36f8aed0d62 0x4cc01b81090051 0x17404f85ab18a2) (w 0x5f434986951116 0x21ec081804b011a 0xf409680590496 0x2407686df014a)) (q (w 0x5f40468b6a8053 0x21fc08a883e813f 0x5f404689150aba 0x29401e8059013e) (w 0x12b400480ed0dbe 0x3b443d80290a42 0xcec03281528013 0x7c2014cc550d2e))) (q (q (w 0x196290808d0e1e 0x61401786cf0265 0x1a4c12585ab18a2 0x192017cc550d2e) (w 0x174014802f095a 0x4b401e887b0012 0x3b436f8059014a 0xbe07684430013)) (q (w 0xf6004805b1161 0x162032c3851161 0x14bc14a817d0452 0xf425680651162) (w 0xbc0768009011a 0x2f4a004c0ed10f6 0xbe38f800f0ece 0x8dc0f7822f0ec9))))) (q (q (q (q (w 0x296c1e483c70416 0x160444c857f12d2 0x27142ae86c3029e 0x270c0a688110e1a) (w 0x219401ec6b31016 0x19617c800900c6 0x7bc28280310005 0x15fc2f385ef0db6)) (q (w 0xcec17c86c3029e 0x1e644e289c30aba 0x4fa001c6b31016 0x1ea411e80950026) (w 0x1a5c349833b0c36 0x25e40018c4518aa 0xda436f86b31012 0x1941f987970162))) (q (q (w 0x21e400480630cca 0xba001c8a91072 0x160444c8a450792 0x27142ae814f007a) (w 0x270c0a688110e1a 0x18c43286b31016 0x1d3c38d40138012 0x17bc1298a451702)) (q (w 0x53c2c0857f1116 0x270c0a689c50aba 0xfcc43286b31016 0x2403186650026) (w 0x213c45488390006 0xd3407f40038012 0x21e444582d904a6 0x21940a785810afe)))) (q (q (q (w 0x1acc40589c3138a 0x24595855d0252 0x56a009c8a90006 0x315434b887905b2) (w 0x213c00180130676 0x23424340038012 0xc454829702fa 0x17bc3b581ee8027)) (q (w 0x1b0c2ae80d50ff6 0x12b44548251029e 0x23400982f910ca 0xe82001c003052e) (w 0xc42740138242 0xb4443c40038012 0x18bc03e402f9162 0x1de43ee8cad0b1e))) (q (q (w 0x1a440b38135132a 0x7fc44588a7168e 0x1574458852f052a 0x22a412880090352) (w 0x213c0018865005e 0x94c5ee40038012 0x242ae886506c2 0x202c014888b0206)) (q (w 0x26f2014c8a90d66 0xa4017c0090352 0xe02c80030096 0x357a014c9bd169d) (w 0xc608085550942 0x13c4c5863f0771 0x2d3c34986031b5a 0x1b6c190898e807b)))))))) (q (q (q (q (q (q (w 0x94c0a780bf0c06 0x8d2025c03d1116 0x4041b985450e2e 0x180c05a83a30062) (w 0xc64c5824917aa 0x184398896516b1 0x2b8c13e83250072 0x202c40489c511ee)) (q (w 0x23c25686b304a6 0xd5c018887900d6 0x92405a83a70746 0x53c0258bd51316) (w 0x2b430180090052 0xc05f803d1116 0xc5a780bf005e 0xe0768009109e))) (q (q (w 0x164001887b0009 0x2642cb80c48007 0x5ec05582d71636 0x2c3a002c5a90496) (w 0x22a443888af0bda 0x140318865109e 0x16ac51840098006 0x27bc45740298496)) (q (w 0xc00480190052 0x53c4ba86b28013 0x5841188865109e 0x16a425382770d0e) (w 0xa626b80630c76 0x11cc5cd800f0329 0x213c41c83611132 0x26744e2870d10ca)))) (q (q (q (w 0x1aac40588111386 0x135c0318029115e 0x2600186650012 0x92c16b809900e9) (w 0x260048058801f 0x213c5c6800d1115 0x21c445785ed161e 0x23443280299152)) (q (w 0x49c00e402f8006 0x6bc0d082071a82 0x1ac42781a50c0a 0x34065800b06ae) (w 0x27d4445873d1826 0x202c404800111ee 0x21e403c82510d5e 0x21944588839115e))) (q (q (w 0x234017856d0c76 0x2602c80030012 0x3dc005c0030051 0x164004838510ca) (w 0x23400781a88013 0x5e4497867e801f 0x18ec45785a9094e 0x14a40fd401d8006)) (q (w 0x83403f8a3f07a6 0x213c1b08b9b0502 0x267423989c51386 0x226400188af10ca) (w 0x1c344ce808f003a 0x20244fa89791022 0x202c000888b001a 0x2194457800f0d5e))))) (q (q (q (q (w 0x3c004800b0006 0x222a004c8b110ca 0x14bc00788710092 0x2402d8865070a) (w 0x207c27b400980b2 0xadc0d481d502f2 0x3040d7812e801f 0x53c1638c1e803b)) (q (w 0xa24263816d0e76 0x12e412882570fde 0x27d44e28bb90b92 0x11ac405899d08e6) (w 0x249c4048979194e 0x522014c6ab1022 0x28fc3d086fb0796 0x36449640238046))) (q (q (w 0x3da017c32f133e 0x22ba007c865001e 0x8a018c0030052 0x1a3c01784af0962) (w 0x26744dd84730062 0x22bc1f986ab1016 0xe1400540238006 0x219400780231162)) (q (w 0x3e00488a71686 0x42011c52b01f5 0x2df401787150592 0x8c1448aeb07f6) (w 0x12bc25889d30d1e 0x11cc3d183e10052 0x329c235880b133a 0x2044493880912f2)))) (q (q (q (w 0x22bc45388990d56 0x46001866510ca 0x2340d4837d01ed 0x22c41c2800b10ca) (w 0x21945a1800f0022 0x222a004c0590012 0x139a005c00d007e 0x81c212803b0a4e)) (q (w 0x259409288e30f4a 0x28fc345868d0abe 0x332c1068735120e 0x213c1b088b11736) (w 0x22a4197800d137e 0x25e423986c71116 0x1e6400082090e1a 0x204440489c3133a))) (q (q (w 0x17dc55386ad1016 0x600188af10ca 0xb1c15e803f0ef5 0x2445585850002) (w 0x600188af10ca 0x2d0c665800b109d 0x22bc45585f70002 0x6001800910ca)) (q (w 0x238c0f3846d15a9 0x600080588013 0x12e429482190fd9 0x25e4256876f188a) (w 0x8442bf400b93ea 0x2fec622400f81b6 0xa64bc800b0023 0x19bc0cd83f90e65)))))) (q (q (q (q (w 0x270c0f582330b06 0x20443868ac11016 0xbf42838be90d5a 0x267436380db024a) (w 0x2a9c2fb86ad1016 0xd6c07e8176805f 0xd6c0208b248063 0x142c01081c70662)) (q (w 0x1d043ad878f0f7a 0x15742b080fd0012 0x36c2fb800f0d1a 0x28b431d8c6c8013) (w 0x89c3b740218bce 0x27d44bc84ad0052 0x862d580208073 0x26bc25c843f0fd9))) (q (q (w 0x25e42568521188a 0x141c54e403b93ea 0x109c1d9403d8bf6 0x238c59987ad0dfa) (w 0x97425c87ef0e0e 0x1dc3b7403f8d1e 0xa245b68c208083 0x137c2ad846b1376)) (q (w 0xcac1ae4049933a 0x2044493880b0092 0x12e356880912f2 0x180436381eb0afd) (w 0x1860018894809f 0x1842031c00310b5 0xc45040658006 0x1d600188c080d7)))) (q (q (w 0x22ba03bc003119d 0xc422407d8006 0x236001888480ff 0x20ca04fc0030c2d) (w 0xc05740a58006 0x2be0018446815b 0x12da058c00303b9 0xc31540b58006)) (q (w 0x2fe001813a817b 0x8fa001c0030049 0x2044404892712f2 0x3c463181a6804b) (w 0x30600e808301ca 0x3160cb8aa5147d 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,180),(1,14832476251),(2,1085494517279678633),(3,1085489570752233624),(4,2341928589257490584555788772810105389707122662754962800686),(5,124826276852666623742140489),(6,1532073),(7,13134568223123268386877),(8,14353287334229856444446),(9,104466222612639),(10,110513066680473),(14,1085496715363180634),(15,905323592807555193),(16,1085494515131719789),(17,572023680042344479),(18,13909417047560462745641),(20,1022656045171659083715608911902),(22,9408924947918552891545),(23,314474553374970569613229064233),(24,63476924660177488761593153445322743858),(28,124835943014118540492628041),(29,15237582623616531218523),(30,4612231016110814240824),(31,318057653448396060313786601515627500915176044776243234),(32,7748727257968561733554432823902233),(33,314473343784982590041851412504),(34,17114292407),(35,604170356437490934879188353175),(36,8458710699116307488826644457021468),(37,38388007003775089552875576),(38,4464575986632009113650),(39,1711563579859943469),(40,63777995150135236968628376),(41,8781695141208057798856),(42,1040456320774742169),(43,131957033337000),(44,120),(45,2089050),(46,14564262040),(47,594282856382804848253833912473),(48,12483264570),(49,11275305000),(50,16108069098),(52,10403119253),(53,13422788680),(54,131953275003048),(55,8670969629222573916250),(56,122609372348506),(57,122060556337352),(58,15436054630),(59,16107143280),(61,38387859393769511252844594),(62,124),(63,10201563160),(64,950360688592978072),(65,999914579554418778),(66,1085482421309481096),(67,873798943896756375),(68,1040432681274597528),(69,999920077112557658),(70,12214829110),(72,918833841128571028),(73,103366241157273),(74,1085494518957596873),(75,130306960507064),(76,101167352119455),(77,1085497268072210633),(78,7010587004609114611861),(79,15906717853),(80,130303403532450),(81,113261980065942),(82,17047617766),(84,100063678767145),(85,1040455772226904233),(86,1966172),(87,13208922667265947394086),(88,1080992568865423471),(89,8892267489018124410989),(90,1917037),(91,572023680042491977),(92,4259926916113874438108403609254847848896593948),(93,115465772058179096544157803),(94,16108069021),(95,121509726355547),(96,72846451601410629880471642),(97,115457101755157394269626411),(98,117279824591123832606392348),(99,990907379293085786),(100,72846304045467490575597721),(101,8892402629447102455981),(104,1053911040402358328),(107,1148522370866520241),(110,596753899651044774345991241788),(111,14161297498),(112,129206375243866),(115,4766938251654960930886769754488922),(116,113813212455002),(119,2089195),(120,129206509461594),(122,14832738394),(124,140200014946470),(130,14832345178),(131,14966972506),(132,14966579290),(133,581901640719437549762161975449),(134,8117513259417108389978),(139,116012101099610),(140,8523323604744403304601),(141,132506923622569),(143,8855473075662380572712),(145,1058449279075770522),(152,11437260579116140511257),(155,999920077649428570),(156,990907380299677786),(158,100067035119783),(160,71939794188730202393526444),(161,8560329682882506670243),(163,1085488470972539040),(165,140200014839961),(168,72846340961487381234901150),(171,113945427926764651626962999),(172,32342566127353964440018999),(174,16108044397),(175,4686036005155095937084),(177,1612349146650714147),(178,132505178398901),(181,54709723211336026663592027),(183,563016481123041336),(188,132505916743833),(193,8523251547150365376687),(197,1085488470368190554),(199,1085488467146899546),(204,132507192058017),(207,102816619602073),(209,8523323604744403304606),(210,14832468058),(213,209465488818267),(214,3416427),(215,132507057873052),(216,999920077515595929),(217,72844569826326987182211224),(218,8892389110948820328538),(219,208922913775708),(222,418884248469479468),(224,7527113854721564467354),(225,71335294236807155785498735),(226,8707921675709484277850),(228,12483739699),(229,1085479673134489769),(230,596758434229790099657163374750),(231,1058472919918264490),(233,8117504229124149813310),(234,1085470876638716057),(237,1058466872805679194),(241,8191345276107676557402),(242,104466155479210),(246,1062978720179544154),(249,11476992165),(252,990907380299194458),(254,8707921672961913077850),(255,1032275),(258,17114685623),(263,1612358492500017231),(265,8892402629445894529185),(266,581900431941196392972229640360),(267,1085471976418877609),(269,208922914562173),(270,13825990843),(271,11437553315291949621273),(272,1540300897656430617),(277,60149798141751235689260992635097923612),(301,8670825501939333480621),(306,1062978719843999914),(308,846844682422695422423053295638),(309,122060556337311),(324,69293758047160790948467864244087668764),(325,846777897163456660),(329,103366442483865),(330,2089191),(335,1148521271354851497),(341,8892371075659388567721),(360,17114734775),(366,106663500767381),(368,544997684567212080),(382,13909417057456738754619),(389,132503903215769),(414,112162871140533),(415,102816619602077),(428,9371765736944067092537),(450,17114734827),(470,104465887043750),(477,1085468677548400800),(490,131957099847791),(499,1720497661725335607),(518,69827109281854),(521,70126220865768382243831944),(548,195719647174733),(565,14094924830806597451855),(567,8855491066420986871864),(585,1085479673134514357),(616,1085497268139516062),(623,208915598368813),(632,1040444775902650537),(634,9371765728147974070329),(635,132506990485673),(702,132505178448053),(757,13577366650333441122352),(764,1085496718383702214),(766,1711436585461309485),(933,6369414459848786694579663816376346),(941,3219755),(951,210015244476478),(955,13825851553),(960,1058450378654703779),(963,3416379),(973,229254751731762),(1021,227055728476210),(1072,4686036005156035461182),(1097,103366643867802),(1101,1085495068377850032),(1136,68727597834332),(1137,215509513912350),(1141,104466155479194),(1147,3383607),(1148,3088695),(1171,3481959),(1186,132507192058014),(1207,24093073464),(1212,3383679),(1220,132505178308764),(1224,1085470876437389472),(1227,140200283381914),(1230,3416445),(1231,563016480049299512),(1245,229256563843149),(1247,17114685671),(1249,3416421),(1252,113262516822174),(1274,3383639),(1286,69827109306430),(1292,1085489569477165209),(1302,15704498285),(1308,1148519072331595936),(1311,213310356422684),(1326,8855473066866287550488),(1330,195720318378020),(1337,1720444884228071518),(1343,4686036004055584063548),(1345,1085498367650930864),(1346,819747501359702073),(1358,563016481123303480),(1363,563016481458847800),(1376,3481969),(1378,210022761488511),(1397,213860246470686),(1398,15705358435),(1413,11585127268431583174682),(1420,1085498367650898096),(1421,132507124703401),(1441,1884259),(1443,229263610101810),(1461,544989437088956466),(1466,68727597793340),(1475,1720444882952609823),(1487,1720444884228071486),(1515,13624737991),(1517,1720444884227678255),(1524,2804179850670448672796),(1536,1630372891680661546),(1537,71335294362929935181734050),(1552,1720444882751307807),(1553,1711436583984922653),(1555,10403119255),(1562,8892371085556134215816),(1587,107212853936277),(1607,1040435979809603753),(1608,1720444884227645487),(1611,837759151493054619),(1613,1540300898462031945),(1619,1720571878760570927),(1626,103912238424172),(1650,1080966173539803194),(1673,1085498367919579337),(1674,210019539738715),(1676,107212988154007),(1698,13691756725),(1702,56826302738952798155849876),(1707,1040435979809628329),(1711,13825990839),(1712,1085497266528575663),(1715,1040432131183288470),(1727,418884248804884508),(1733,1144028117624897718),(1765,1711499815500619836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2455997 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3360c58d5f0749 0x213c45480250d59 0x223405b8888804b 0x3561958c22816f) (w 0x8c02140d98092 0x10e2958b868047 0x31e06381db006d 0x38e5b581570d61)) (q (w 0x6c2072c35f1841 0x2182075c107093a 0xcdc12d40ed86ae 0x3ee1ba8c8e81ef) (w 0x3f65ed804315d5 0x2c2a07fc2710001 0x6f4363410181a6 0x156c4ce804f153a))) (q (q (w 0x40e356880b1386 0x59416780990165 0x9ac05940998002 0xb8c1258085036a) (w 0x1d2a08ac001145a 0xf1430d8163007e 0x38406984630282 0xcac3ad802b133e)) (q (w 0x10c14488e3019e 0x329c4fa8787109e 0x40c2f685e708d6 0x26740278811124e) (w 0x20244bc89c30ab6 0x12c356880b1376 0x92c1218249036a 0x28b4167809902ca)))) (q (q (q (w 0x202c4dd804b0206 0x222c05280010d5a 0x87a01fc8a71162 0x21e2025c6b311f2) (w 0xa2419586c90202 0x13c235888b0086 0x26743c3892712f2 0x202c40888091386)) (q (w 0x229c01f855b0d5a 0x4da01fc07d1162 0x62c6af404380d2 0x9c09381050926) (w 0x22a013c001059e 0x33e0198107192e 0x3fc027c04f17d1 0x12b40e487fa81a7))) (q (q (w 0xb44576805b1012 0x406358803f070a 0x40e0b080b1015d 0x35c1cf832108dd) (w 0x41678375040a 0x1b1c28480d2824b 0x2234672855b154e 0x1ab440589c3133a)) (q (w 0x40401f805b007a 0x13612c804c807b 0x52a071c25901c5 0x4ae000801f002a) (w 0x28e2096c1011155 0x4a4172837501ae 0x9645a3412f8002 0xf40ff813390f2))))) (q (q (q (q (w 0x494358812d1016 0xf6080803f0dbe 0x49647b89f504d1 0x4bc03580e30119) (w 0x18403b805b0256 0xfc080803d00ea 0x2c44b780ae80d7 0x1d407c820502c2)) (q (w 0x4943cd40778002 0x964358880b1012 0x1d403b808d00f2 0x1de03f805b095a) (w 0x1d407c82050205 0x1dc03040758002 0xf4035803f0202 0x97c02a80c8807b))) (q (q (w 0x21c051403f8002 0x17e404a815107d2 0x97c16781430ada 0x26a02ac0010b52) (w 0x11c14680a30142 0x97c1678143007e 0x4a023c0010b52 0x11c349815106e6)) (q (w 0x16a4516816f0642 0x400282cf00aa 0xf9c43c4005807a 0x141400388b11116) (w 0x179c0d786c5024e 0x2642009c63b1a26 0x11e0008b1b0332 0xac01b845f0825)))) (q (q (q (w 0x2c6404f82430492 0x1862d4894509a2 0x22a451f80111161 0x184079818f0a0e) (w 0x11c00b888b0652 0x5bc28280db0642 0x25e40098a2d036e 0x1abc405899d1012)) (q (w 0x401e8005003e 0x222a002c03d052a 0x4645588b105fa 0xf400286ad03da) (w 0x2a7428280ea8027 0xb9412f8119145a 0x1ae000801f007a 0x1ac03bc0110d59))) (q (q (w 0xb9412f81190026 0x4002803d003e 0x21c088806e8027 0x309c0c0803701be) (w 0x357c05183ad0306 0x4167825f03da 0x1ac002807680d7 0x202037c03d0026)) (q (w 0x1e600080df02aa 0x22c443c804b1071 0x4c037804b9116 0x22a40618c008027) (w 0x1be6e5888b1156 0x29cc5cf82fb0455 0x202c0d688a90c3e 0x36c357880912f2)))))) (q (q (q (q (q (w 0x222c45588b10652 0x267451681b71b96 0x1400986af1016 0x4e00286af0022) (w 0x432004cc910011 0xa3414580f10d2a 0xb3c12f810b0232 0x3c405140818002)) (q (w 0xa2c633810d05ba 0x20404480a101be 0x14144ce86c70642 0x2ac3568a9d1016) (w 0xf42b685e7059e 0x40028013017a 0x20400f804a8103 0x4c00280650002))) (q (q (w 0xf414a800500ee 0x1ac0f68118800b 0x4e00082cf04be 0xf2018c2590061) (w 0x4f42d2404b8236 0x17742ef801317ae 0xf4025863b0ada 0x9c0d7404b800a)) (q (w 0x21e4018888a80cb 0x23dc4bc803d0b0a 0x22c435886651012 0x16c2e2804b00ca) (w 0x1ae03480908097 0x1ea018c0311101 0x25e4018887904b2 0xc644588b111ee)))) (q (q (q (w 0x171401e85850026 0x16c02586ad1012 0x355c1b980e680ef 0x1e4018800104be) (w 0xf42c282e300be 0x1b1c19088090b8a 0x1dc2f386c50a0a 0x12c356880b133a)) (q (w 0x14a02fc00100b6 0x284145810d0baa 0x97c167814301be 0x15c01880010ada) (w 0x1b14190850500be 0x161403b85e70d8e 0x202c4ce85c5007a 0x12c00286ad1012))) (q (q (w 0x2c458403180b6 0xec458400b9132 0x1ac400588088077 0xf42c28665070a) (w 0x12e01885c5000a 0x12c35680110061 0x34a018c03d137e 0x36c447855d0892)) (q (w 0x12e51681b70d8e 0x270c454855d001d 0x1ab4405899d0d8e 0x41c0d14053945a) (w 0xb3c0b280730212 0x262202fc00104be 0x424053807300ce 0x62c1d08037021e))))) (q (q (q (q (w 0x24c09482430492 0x34203bc00105ca 0x28fa029c03100a6 0x141c07288990052) (w 0xcac19488b100a6 0x26744bc804b0d8e 0x1ab440588091386 0x1401e858501a2)) (q (w 0x163328031145a 0x25e40d6806f1161 0x1ab4405899d1012 0xf2002c0050062) (w 0x1603e8005052a 0x14244458049114d 0x267449389790d8a 0x1aac40588111012))) (q (q (w 0x402180908053 0xf601381e30063 0x10e43c82c31071 0xe7a007cb43001d) (w 0x211a024c687158a 0x3512025c85d0596 0x4a40ea80cd01ea 0x357a029c0010496)) (q (w 0x72c018806f820e 0x122018c001004e 0x26744bc86c70642 0x1b8a024c80b1012) (w 0x1b1c40c897903f2 0x1ee02980790642 0x85c6af81070079 0x1e4018845500f6)))) (q (q (q (w 0x2c6c30d84f700a6 0x3b404b40318002 0x13dc30d80310a0a 0x1bc10b40319636) (w 0x1b1c282832100e6 0x1aac405899d0d8a 0x92c04c81650062 0x22c40008005056e)) (q (w 0xc8468a82168063 0x20244ce89790d8e 0x92c04c86ab1016 0xc601888b10002) (w 0x228c0ff81591195 0x29fc4618897110e 0xe240598d61035e 0x1294039851d0212))) (q (q (w 0xc841a48d4501ea 0x7c18581d506ae 0xc41258005056e 0x424059403d8002) (w 0x13dc00c8085022a 0x14e000824b0bce 0x84c0a28aed0afd 0xe244e4822d0366)) (q (w 0x264410b81211b16 0x270c4ce86c70642 0x6435580851016 0x14018824b056e) (w 0x1be000803d00a6 0x26446c5822d0eed 0x1e60008d450396 0x1ee41e82c310f9))))))) (q (q (q (q (q (q (w 0x129c2db80490d55 0xf427a805300de 0xc41258005056e 0x221c02688a2807b) (w 0xd5c20688c3112e 0xf4018801f0616 0x25e406c40498002 0x2044404899d124e)) (q (w 0x13605b86ab1016 0x13427b85e70051 0xf402484f500f6 0x1c2018c0050062) (w 0x924049403d820e 0x154c07a81a51a8a 0x59409483bb007a 0x3c36340498002))) (q (q (w 0x270c4ce80990d8a 0x3532007c6ab1016 0x3a404580cf00d2 0x1c0c78399006e) (w 0x92401e81a50056 0x402480270486 0x1401882b7001e 0x1dc2be8072800f)) (q (w 0x90c124803d034a 0x12940e9400f8002 0xc846a2835701ba 0x9e0078293074a) (w 0xd6400f81290036 0x1415b8007150a 0xa2a003c0010062 0x357c033826503e6)))) (q (q (q (w 0x351424980bf042a 0xae000800304be 0xde19081c302bd 0xdc1d083730399) (w 0x179c05a802b08a6 0x141415b81290776 0x147400280290006 0x22c40bc81291432)) (q (w 0x8a001c0070062 0x22c445388990a42 0x229c64d88988047 0xa6355880913ea) (w 0x1c04780030045 0x3644264003852e 0x25e441c82cb10a6 0x2044404899d124e))) (q (q (w 0x12c00386ab1016 0xe00280310006 0x2a141ac801f0051 0x1401880070006) (w 0x1fa001c07d0002 0xaaa003c0630596 0x4a011c00104be 0x137c062402980ca)) (q (w 0x35444c800b0072 0x1aac4058809133a 0xc2c286651116 0xfc024807d0017) (w 0xae0018005056e 0x21c1e683e91869 0xcc1b980a30926 0xc6000805500c2))))) (q (q (q (q (w 0xa602f80290435 0xa2019c2cb109d 0x1aac405899d0016 0x22400b80070062) (w 0x1415b80230056 0x1fa00bc8b10006 0x232011c08d0586 0x1ca014c0630582)) (q (w 0x2a0c44d89450226 0xc2c0ea8d45094a 0x412585ab002a 0x1b1c0d5818e8057) (w 0x3514230861b128a 0x11c27b8b1b0642 0x51a010c0010042 0x1e4230812100ba))) (q (q (w 0x2143438689128a 0x13d401180210032 0xadc2d5824b0056 0x400b8003000a) (w 0xadc00580268007 0x4a400d83590052 0x140018a85003e 0x20a001c001002e)) (q (w 0x3c408280f500d6 0x292005c00103b6 0x3f445540178006 0x22c4355880912f2) (w 0xb343c180031116 0xa5c0c68005011e 0x3fc00b84f108ca 0x2c1ea40198002)))) (q (q (q (w 0x1b9428e88ab05fa 0x222c1ab84f1141a 0x359c68c817b00a2 0x25e46ab837304be) (w 0x5c00186ab1012 0x400c8005056e 0xb82005c07d1162 0x2dd419580b91afe)) (q (w 0x270c05688990bee 0x2f6c405899d0bfa 0x1aac17e880912f2 0x22c400cc8ab01fe) (w 0x5403e80031116 0x2c0218001031a 0xb2c08f400b800a 0x20e200ac00714ba))) (q (q (w 0x179c00940218066 0x153c28281b70d8a 0x64c5324013807a 0x17dc45483d50bd6) (w 0x12740094023909e 0x4e01a8129099a 0x2b4011850503b5 0x2b0440589c31156)) (q (w 0x37c011c6ab1022 0x46400980570286 0x5c00282b704be 0x2c355880b133a) (w 0x1aac00880010006 0x4e458807d0006 0xa400f80a90031 0x14009888b06b2)))))) (q (q (q (q (q (w 0x4e00080030016 0x4600180110d55 0x5e42082cb10ad 0x60c613803d026d) (w 0x14140118d5f0146 0x22406f801711c2 0x2a1400a825f0022 0xadc009804b000e)) (q (w 0x40058003000a 0x2e054884e8007 0x35c0ae8cb5053d 0x41688375040a) (w 0x249c03a40118006 0x3ec00886ab1022 0x400182d104be 0x12b4099880a8023))) (q (q (w 0xc02d888b0d56 0x4600182950022 0xc002814b0015 0x32d41cf40138022) (w 0xadc10280d7016a 0x4c5428375000e 0x40018011000a 0x13a002c00d0007)) (q (w 0x2bb40b7844901b6 0xc17c8a2d036e 0x1ab440589c3133a 0x300c04e400781fe) (w 0x1e040d782151a9a 0xcfc01f800701ee 0xcd4130801f06d2 0x4001800505ca)))) (q (q (q (w 0x3c3b788b0801b 0x4a404983a106ae 0x6c358880912f2 0xb41728335001a) (w 0x1f40008003000a 0x340cf800a801b 0x360008003000a 0x23dc36380ff0011)) (q (w 0x26743c38ac112f2 0x202c40888091386 0x21e43568aa70bee 0x67c458800b1156) (w 0x400680050006 0x22c4005802e8013 0x2445580ff109e 0x340028003033e))) (q (q (w 0x4740b540098002 0x1b4145839d00ce 0x265c1b781e503e6 0x4172833500b6) (w 0x2c004807c8017 0x26001800d000a 0x15d419e860503f9 0x400e81d90246)) (q (w 0x31c07081c08017 0x13a006c0df0272 0x36c00182f90892 0x22a407f855d0d8a) (w 0x3e40589c3133a 0x98400e800b0019 0x2006c1a50002 0x23ac0004011866a))))) (q (q (q (q (w 0x560f280008027 0x200bc1c50001 0x3fc01740018176 0x75c00a4019909e) (w 0x59c098401586d6 0x2174461884711ee 0x1ab4506880910f2 0x4c28e8a8506ae)) (q (w 0x1400880c11126 0x2c06f801d0012 0x884020400b8006 0x25e44fa820f194e) (w 0x22c45a188a7124e 0x1aac40888091072 0x2c004800305f2 0x2a14003400b814a))) (q (q (w 0x22c401288a6800f 0x2400182f90042 0x1a005c0050016 0x24001800b008a) (w 0x3bc0054007800a 0xec0064007800e 0x17142b6863b0196 0x202433285850006)) (q (w 0x1aaa005c0070d56 0x2c5168b75001e 0x45c0e7821c8017 0x37c0ec81230f02) (w 0x1b1428280c70022 0x267400a80170bce 0xc00386ab1016 0x22c400c88aa801b)))) (q (q (w 0x2c004800d0042 0x44554005800a 0x6b400588b11152 0x1aac40489791016) (w 0x1a000c003000a 0x16403e8001052a 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h42 h43 h44 h50 h52 h58 h59 h61 h64 h96 h106 h107 h112 h114 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have good : Claims4 f s2455997 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3839,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1102 70),Z1831,(R u50 Z2771 50)⟩,⟨⟨Z501,Z4073,Z501,Z501⟩,(R Z1295 u58 58),(R u71 Z1994 71),(R Z2907 u128 128)⟩,⟨(R u71 Z714 71),Z1440,(R Z2327 u125 125),Z3321⟩,⟨Z939,Z1575,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3579⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3877,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1146 71),Z1869,Z2811⟩,⟨⟨Z564,Z4111,Z564,Z564⟩,(R Z1344 u59 59),(R u112 Z2045 112),(R u121 Z2973 121)⟩,⟨(R u112 (R u96 Z775 96) 112),Z1481,(R u43 Z2394 43),Z3380⟩,⟨Z982,(R (R u96 Z1636 96) u128 128),(R Z2644 u123 123),Z3641⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4028,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1196,(R u6 Z1914 6),Z2836⟩,⟨⟨Z616,Z4156,Z616,Z616⟩,Z1384,(R u43 Z2185 43),(R (R Z3103 u123 123) u128 128)⟩,⟨(R u65 Z837 65),Z1514,(R u112 Z2468 112),Z3443⟩,⟨Z1019,(R u65 Z1684 65),(R Z2697 u114 114),Z3733⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z4049,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u121 Z1249 121),(R u70 Z1951 70),Z2856⟩,⟨(R u70 Z667 70),Z1411,(R Z2299 u61 61),Z3231⟩,⟨Z898,Z1552,(R u57 (R u50 Z2497 50) 57),Z3545⟩,⟨(R Z1056 u69 69),(R u43 Z1754 43),(R Z2750 u125 125),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1113 7),Z1839,Z2787⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4078,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1315,(R u71 Z2002 71),(R Z2911 u128 128)⟩,⟨(R u71 Z723 71),(R Z1454 u61 61),Z2339,Z3331⟩,⟨(R Z949 u67 67),Z1586,Z2610,Z3593⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3883,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),Z1880,Z2815⟩,⟨⟨Z575,(R (R Z4118 u42 42) u106 106),Z575,Z575⟩,(R Z1348 u59 59),(R Z2060 u72 72),Z3052⟩,⟨(R u112 (R u96 Z784 96) 112),Z1490,(R u43 Z2399 43),Z3386⟩,⟨Z989,(R u1 Z1644 1),Z2679,Z3665⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4032,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 Z1204 96),(R u6 Z1923 6),Z2840⟩,⟨⟨Z625,Z4160,Z625,Z625⟩,Z1391,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u50 Z854 50),(R u96 Z1519 96),(R u112 Z2476 112),Z3477⟩,⟨Z1032,(R u50 Z1705 50),Z2713,Z3746⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z4057,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R u121 Z1257 121),(R u7 Z1965 7),(R (R Z2880 u52 52) u64 64)⟩,⟨(R u70 Z674 70),Z1415,Z2304,(R (R Z3236 u59 59) u64 64)⟩,⟨Z913,(R u96 Z1561 96),(R u57 Z2505 57),Z3551⟩,⟨(R u6 Z1071 6),Z1775,(R u50 Z2754 50),Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3862,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1122 7),Z1847,(R Z2800 u114 114)⟩,⟨⟨Z529,Z4086,Z529,Z529⟩,Z1319,Z2017,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u71 Z730 71),Z1462,(R u112 Z2359 112),Z3339⟩,⟨Z953,(R u96 Z1619 96),(R (R Z2619 u52 52) u59 59),Z3602⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4015,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1163,Z1886,Z2820⟩,⟨⟨Z580,(R (R Z4122 u42 42) u106 106),Z580,Z580⟩,(R Z1372 u123 123),(R u57 (R u43 Z2080 43) 57),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u1 Z808 1),(R Z1502 u32 32),(R u112 Z2412 112),Z3412⟩,⟨Z996,(R u1 Z1656 1),Z2683,Z3690⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4039,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1220 57),(R u70 Z1938 70),Z2845⟩,⟨⟨(R u6 Z641 6),Z4164,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1403,Z2269,Z3202⟩,⟨(R u50 Z863 50),Z1525,(R (R u112 Z2484 112) u128 128),Z3508⟩,⟨Z1039,(R (R (R Z1743 u66 66) u106 106) u114 114),(R Z2725 u61 61),Z3775⟩⟩,⟨⟨⟨Z477,Z4061,Z477,Z477⟩,Z1269,(R u7 Z1973 7),Z2891⟩,⟨Z682,(R u96 Z1419 96),Z2311,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R Z924 u3 3),(R u96 Z1565 96),(R u121 Z2529 121),Z3568⟩,⟨(R u70 Z1086 70),(R (R Z1798 u67 67) u107 107),(R u50 Z2760 50),Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3873,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1130 7),Z1851,(R Z2805 u114 114)⟩,⟨⟨(R Z552 u44 44),(R (R Z4102 u42 42) u106 106),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1323,Z2038,(R u121 Z2942 121)⟩,⟨(R (R (R Z763 u8 8) u32 32) u48 48),(R Z1477 u125 125),(R u112 Z2371 112),Z3373⟩,⟨(R Z975 u52 52),(R u96 Z1627 96),Z2639,Z3620⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4021 u42 42) u106 106),(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1189 u8 8) u32 32),Z1895,Z2829⟩,⟨⟨(R Z602 u5 5),Z4138,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1377,(R u121 Z2109 121),(R (R Z3099 u123 123) u128 128)⟩,⟨(R u65 Z824 65),(R u96 Z1510 96),Z2424,Z3425⟩,⟨Z1001,(R u65 Z1676 65),Z2693,Z3719⟩⟩,⟨⟨⟨Z421,Z4045,Z421,Z421⟩,(R u57 Z1229 57),(R u70 Z1946 70),Z2850⟩,⟨(R u6 Z651 6),(R u96 Z1407 96),Z2280,(R (R Z3207 u125 125) u128 128)⟩,⟨(R (R Z894 u66 66) u114 114),Z1546,Z2488,Z3515⟩,⟨Z1048,(R u43 Z1748 43),Z2736,Z3783⟩⟩,⟨⟨⟨(R u43 Z484 43),(R (R Z4066 u42 42) u106 106),(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1291 u58 58),(R u7 Z1978 7),Z2898⟩,⟨(R u7 Z701 7),Z1428,Z2320,Z3317⟩,⟨Z931,(R u96 Z1570 96),(R u50 Z2548 50),Z3574⟩,⟨(R u70 Z1095 70),Z1812,(R u50 Z2765 50),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3840,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1103 70),Z1832,Z2781⟩,⟨⟨Z503,Z4074,Z503,Z503⟩,Z1301,(R u71 Z1997 71),Z2908⟩,⟨(R u71 Z717 71),(R Z1450 u61 61),(R Z2328 u125 125),Z3325⟩,⟨Z942,Z1576,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3581⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3880,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1148 71),(R Z1874 u5 5),Z2812⟩,⟨⟨Z568,Z4112,Z568,Z568⟩,(R Z1345 u59 59),(R u112 Z2048 112),(R u121 Z2976 121)⟩,⟨(R u96 Z777 96),Z1486,(R u43 Z2395 43),Z3382⟩,⟨Z984,(R (R u96 Z1637 96) u128 128),(R Z2645 u123 123),Z3656⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4029,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u96 Z1198 96),(R u6 Z1915 6),Z2837⟩,⟨⟨Z618,Z4157,Z618,Z618⟩,Z1385,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3158⟩,⟨Z840,Z1516,(R u112 Z2470 112),Z3445⟩,⟨Z1022,Z1687,(R Z2699 u114 114),Z3735⟩⟩,⟨⟨⟨Z450,Z4051,Z450,Z450⟩,(R u121 Z1251 121),Z1952,Z2858⟩,⟨(R u70 Z668 70),(R u96 Z1412 96),(R Z2300 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z902,Z1553,(R u57 Z2499 57),Z3546⟩,⟨Z1057,(R u43 Z1760 43),(R Z2751 u125 125),Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3859,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1116 7),Z1841,Z2788⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R (R Z4079 u42 42) u106 106),(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1316,(R u71 Z2003 71),(R u57 Z2926 57)⟩,⟨(R u71 Z726 71),Z1456,(R (R Z2351 u42 42) u48 48),Z3333⟩,⟨(R Z950 u67 67),(R u96 Z1614 96),(R (R Z2615 u52 52) u59 59),Z3596⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3884,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1155 71),Z1881,Z2817⟩,⟨⟨Z576,(R (R Z4119 u42 42) u106 106),Z576,Z576⟩,Z1365,Z2064,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u1 Z798 1),Z1491,(R u43 Z2401 43),Z3388⟩,⟨Z990,(R u1 Z1647 1),Z2680,Z3668⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4033,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u96 Z1207 96),(R u6 Z1924 6),Z2841⟩,⟨⟨(R Z627 u69 69),Z4161,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,(R u112 Z2266 112),(R (R Z3183 u58 58) u61 61)⟩,⟨Z856,(R u96 Z1520 96),(R u112 Z2479 112),Z3486⟩,⟨Z1034,(R (R Z1715 u2 2) u42 42),(R Z2721 u61 61),Z3749⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z4058,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R u121 Z1258 121),(R u7 Z1967 7),(R (R Z2881 u52 52) u64 64)⟩,⟨(R u70 Z676 70),Z1416,Z2306,(R (R Z3237 u59 59) u61 61)⟩,⟨Z916,(R u96 Z1562 96),(R u57 Z2506 57),Z3563⟩,⟨(R u6 Z1074 6),Z1778,Z2755,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3863,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1124 7),Z1848,(R Z2801 u114 114)⟩,⟨⟨Z530,Z4087,Z530,Z530⟩,Z1320,Z2023,(R u121 Z2932 121)⟩,⟨(R u71 Z732 71),Z1465,Z2363,Z3341⟩,⟨Z962,(R u96 Z1621 96),Z2624,Z3610⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4016,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1176,Z1889,Z2821⟩,⟨⟨Z590,Z4135,Z590,Z590⟩,(R Z1373 u123 123),(R u57 Z2081 57),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u1 Z811 1),(R Z1505 u32 32),(R u112 Z2416 112),Z3413⟩,⟨Z998,Z1661,Z2690,Z3696⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4042,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1223 57),(R u70 Z1940 70),Z2846⟩,⟨⟨(R u6 Z642 6),Z4165,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1404,(R (R Z2273 u106 106) u107 107),Z3204⟩,⟨(R Z866 u2 2),Z1526,(R (R u112 Z2485 112) u128 128),Z3509⟩,⟨Z1041,(R (R (R Z1744 u66 66) u106 106) u114 114),(R Z2726 u61 61),Z3776⟩⟩,⟨⟨⟨(R u43 Z478 43),Z4062,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1274,(R u7 Z1974 7),Z2892⟩,⟨Z686,(R u96 Z1420 96),Z2313,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z926,(R u96 Z1566 96),(R u121 Z2531 121),Z3569⟩,⟨(R u70 Z1089 70),Z1799,Z2761,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3874,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1139 71),Z1852,Z2806⟩,⟨⟨Z554,Z4107,Z554,Z554⟩,Z1327,(R u112 Z2039 112),(R u121 Z2943 121)⟩,⟨(R u112 Z769 112),(R Z1478 u125 125),(R Z2380 u106 106),Z3375⟩,⟨(R Z977 u52 52),(R u96 Z1630 96),(R Z2641 u123 123),Z3627⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4023,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u96 Z1191 96),(R Z1900 u69 69),Z2833⟩,⟨⟨Z609,Z4153,Z609,Z609⟩,Z1378,(R (R Z2112 u106 106) u107 107),(R (R Z3100 u123 123) u128 128)⟩,⟨(R u65 Z828 65),(R u96 Z1511 96),(R Z2434 u107 107),Z3427⟩,⟨Z1002,(R u65 Z1679 65),(R Z2694 u114 114),Z3721⟩⟩,⟨⟨⟨Z424,Z4046,Z424,Z424⟩,(R u57 Z1231 57),(R u70 Z1947 70),Z2853⟩,⟨(R u6 Z653 6),(R u96 Z1408 96),Z2283,(R (R Z3208 u125 125) u128 128)⟩,⟨(R (R Z895 u66 66) u114 114),Z1547,(R u57 (R u50 Z2490 50) 57),Z3519⟩,⟨(R Z1051 u69 69),Z1749,Z2745,Z3784⟩⟩,⟨⟨⟨(R u43 Z490 43),Z4068,(R u43 Z490 43),(R u43 Z490 43)⟩,(R Z1292 u58 58),(R u71 Z1988 71),Z2901⟩,⟨(R u7 Z703 7),Z1430,(R Z2323 u125 125),Z3318⟩,⟨Z933,Z1571,(R u50 Z2560 50),Z3575⟩,⟨(R u70 Z1097 70),(R (R Z1823 u44 44) u52 52),Z2767,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1105,Z1834,Z2782⟩,⟨⟨Z506,Z4075,Z506,Z506⟩,Z1303,(R u71 Z1999 71),(R Z2909 u128 128)⟩,⟨(R u71 Z720 71),(R Z1451 u61 61),Z2329,Z3327⟩,⟨(R Z945 u67 67),Z1578,Z2594,Z3589⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3881,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),(R Z1875 u5 5),Z2813⟩,⟨⟨Z569,(R (R Z4114 u42 42) u106 106),Z569,Z569⟩,(R Z1346 u59 59),(R u112 Z2051 112),(R u121 Z2979 121)⟩,⟨(R u112 Z778 112),Z1487,Z2396,Z3384⟩,⟨Z985,(R (R u96 Z1638 96) u128 128),(R Z2646 u123 123),Z3661⟩⟩,⟨⟨⟨Z391,Z4030,Z391,Z391⟩,(R u96 Z1200 96),(R u6 Z1918 6),Z2838⟩,⟨⟨Z619,Z4158,Z619,Z619⟩,Z1389,(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z845,Z1517,(R u112 Z2472 112),Z3446⟩,⟨(R Z1025 u5 5),Z1693,Z2700,Z3737⟩⟩,⟨⟨⟨Z453,(R (R Z4052 u42 42) u106 106),Z453,Z453⟩,(R u121 Z1252 121),Z1958,Z2859⟩,⟨(R u70 Z670 70),(R u96 Z1413 96),(R Z2301 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z905,(R Z1555 u32 32),(R u57 Z2502 57),Z3547⟩,⟨(R u6 Z1063 6),(R u43 Z1763 43),(R Z2752 u125 125),Z3801⟩⟩⟩,⟨⟨⟨⟨Z141,Z3860,Z141,Z141⟩,(R u7 Z1118 7),Z1842,Z2793⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4084,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1317,(R u71 Z2004 71),(R u57 Z2927 57)⟩,⟨(R u71 Z727 71),Z1457,(R u112 Z2357 112),Z3335⟩,⟨Z951,(R u96 Z1616 96),(R (R Z2616 u52 52) u59 59),Z3598⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3885,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1156 71),Z1883,Z2818⟩,⟨⟨Z578,(R (R Z4120 u42 42) u106 106),Z578,Z578⟩,(R Z1370 u123 123),(R u57 (R u43 Z2076 43) 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u1 Z802 1),Z1499,(R u112 Z2410 112),Z3390⟩,⟨Z992,(R u1 Z1653 1),Z2681,Z3670⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4034,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1212 u72 72),(R u6 Z1925 6),Z2843⟩,⟨⟨(R Z628 u69 69),Z4162,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1396 u32 32),(R u112 Z2267 112),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u50 Z858 50),(R u96 Z1522 96),(R (R u112 Z2482 112) u128 128),Z3489⟩,⟨Z1035,Z1720,(R Z2722 u61 61),Z3756⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z4059,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,(R u121 Z1260 121),(R u7 Z1968 7),(R (R Z2884 u52 52) u64 64)⟩,⟨(R u70 Z677 70),Z1417,Z2307,Z3257⟩,⟨(R Z919 u3 3),(R u96 Z1563 96),(R u121 Z2525 121),Z3564⟩,⟨(R u6 Z1076 6),Z1784,(R u50 Z2758 50),Z3824⟩⟩⟩,⟨⟨⟨⟨Z187,Z3866,Z187,Z187⟩,(R u7 Z1127 7),Z1849,(R Z2802 u114 114)⟩,⟨⟨(R Z550 u44 44),Z4088,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1321,(R (R Z2033 u8 8) u48 48),(R u121 Z2933 121)⟩,⟨Z735,Z1468,Z2365,Z3351⟩,⟨(R Z973 u52 52),(R u96 Z1624 96),Z2626,Z3611⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4017,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1184 u8 8) u32 32),Z1890,Z2823⟩,⟨⟨Z596,Z4136,Z596,Z596⟩,(R Z1374 u123 123),(R u57 Z2083 57),Z3092⟩,⟨Z814,(R u96 Z1508 96),(R u112 Z2418 112),Z3415⟩,⟨Z999,(R u65 Z1670 65),Z2691,Z3716⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4043,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1225 57),(R u70 Z1941 70),Z2847⟩,⟨⟨(R u6 Z648 6),Z4166,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1405,Z2276,(R (R Z3205 u125 125) u128 128)⟩,⟨Z873,Z1532,(R (R u112 Z2486 112) u128 128),Z3510⟩,⟨Z1043,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2729,Z3778⟩⟩,⟨⟨⟨Z480,Z4063,Z480,Z480⟩,Z1280,(R u7 Z1976 7),Z2895⟩,⟨(R u7 Z694 7),Z1421,Z2315,(R (R Z3261 u125 125) u128 128)⟩,⟨Z928,(R u96 Z1567 96),(R u121 Z2532 121),Z3570⟩,⟨(R u70 Z1091 70),Z1800,Z2762,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3875,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1142 71),Z1860,Z2807⟩,⟨⟨Z556,Z4108,Z556,Z556⟩,Z1330,(R u112 Z2042 112),(R u121 Z2944 121)⟩,⟨(R u96 Z771 96),(R Z1479 u125 125),Z2382,Z3376⟩,⟨Z978,(R u96 Z1634 96),(R Z2642 u123 123),Z3633⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4026,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1193,(R Z1901 u69 69),Z2834⟩,⟨⟨Z610,Z4154,Z610,Z610⟩,Z1379,(R u43 Z2181 43),(R (R Z3101 u123 123) u128 128)⟩,⟨(R u65 Z830 65),Z1512,(R u112 Z2463 112),Z3437⟩,⟨Z1003,(R u65 Z1681 65),(R Z2695 u114 114),Z3722⟩⟩,⟨⟨⟨Z427,Z4047,Z427,Z427⟩,(R u57 Z1235 57),(R u70 Z1949 70),Z2854⟩,⟨(R u70 Z661 70),Z1409,Z2287,(R Z3209 u125 125)⟩,⟨(R (R Z896 u66 66) u114 114),Z1549,(R u57 (R u50 Z2493 50) 57),Z3521⟩,⟨(R Z1053 u69 69),(R u43 Z1751 43),(R Z2747 u125 125),Z3786⟩⟩,⟨⟨⟨(R u43 Z493 43),Z4071,(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1293 u58 58),(R u71 Z1991 71),Z2904⟩,⟨(R u7 Z704 7),Z1431,(R Z2325 u125 125),Z3319⟩,⟨Z935,Z1572,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3577⟩,⟨(R u70 Z1099 70),(R (R Z1824 u44 44) u52 52),Z2768,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1110,Z1837,Z2783⟩,⟨⟨Z512,Z4076,Z512,Z512⟩,Z1312,(R u71 Z2000 71),(R Z2910 u128 128)⟩,⟨(R u71 Z721 71),(R Z1453 u61 61),Z2337,Z3328⟩,⟨(R Z947 u67 67),Z1579,Z2607,Z3591⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3882,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),(R Z1876 u5 5),Z2814⟩,⟨⟨Z574,(R (R Z4117 u42 42) u106 106),Z574,Z574⟩,(R Z1347 u59 59),(R u112 Z2054 112),(R (R Z2998 u106 106) u114 114)⟩,⟨(R u112 (R u96 Z781 96) 112),Z1488,Z2398,Z3385⟩,⟨Z986,(R (R u96 Z1639 96) u128 128),Z2678,Z3663⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4031,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1202,(R u6 Z1920 6),Z2839⟩,⟨⟨Z622,Z4159,Z622,Z622⟩,Z1390,(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z847,(R u96 Z1518 96),(R u112 Z2474 112),Z3472⟩,⟨(R Z1027 u5 5),(R u50 Z1696 50),Z2707,Z3743⟩⟩,⟨⟨⟨Z459,Z4054,Z459,Z459⟩,(R u121 Z1255 121),(R u7 Z1962 7),Z2862⟩,⟨(R u70 Z673 70),(R u96 Z1414 96),(R Z2302 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z907,(R Z1558 u32 32),(R u57 Z2503 57),Z3550⟩,⟨(R u6 Z1069 6),Z1773,Z2753,Z3803⟩⟩⟩,⟨⟨⟨⟨Z161,Z3861,Z161,Z161⟩,(R u7 Z1120 7),Z1846,Z2794⟩,⟨⟨Z527,Z4085,Z527,Z527⟩,Z1318,Z2005,(R u57 Z2928 57)⟩,⟨(R u71 Z729 71),Z1460,(R u112 Z2358 112),Z3337⟩,⟨Z952,(R u96 Z1618 96),(R (R Z2618 u52 52) u59 59),Z3599⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3886,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1158,Z1884,Z2819⟩,⟨⟨Z579,(R (R Z4121 u42 42) u106 106),Z579,Z579⟩,(R Z1371 u123 123),(R u57 (R u43 Z2078 43) 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u1 Z804 1),Z1500,(R u112 Z2411 112),Z3408⟩,⟨Z995,(R u1 Z1655 1),Z2682,Z3689⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4037 u42 42) u106 106),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1216,(R u70 Z1935 70),Z2844⟩,⟨⟨Z633,Z4163,Z633,Z633⟩,(R u96 Z1402 96),(R u112 Z2268 112),Z3201⟩,⟨(R u50 Z860 50),(R u96 Z1523 96),(R u112 Z2483 112),Z3501⟩,⟨Z1037,(R (R Z1742 u66 66) u114 114),(R Z2724 u61 61),Z3763⟩⟩,⟨⟨⟨Z474,Z4060,Z474,Z474⟩,(R u121 Z1261 121),(R u7 Z1971 7),(R (R Z2885 u52 52) u64 64)⟩,⟨(R u70 Z679 70),(R u96 Z1418 96),Z2309,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R Z921 u3 3),(R u96 Z1564 96),(R u121 Z2528 121),Z3566⟩,⟨(R u6 Z1077 6),(R (R Z1794 u67 67) u107 107),(R u50 Z2759 50),Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3868,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1129 7),Z1850,(R Z2804 u114 114)⟩,⟨⟨(R Z551 u44 44),Z4089,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1322,(R (R Z2035 u8 8) u48 48),(R u121 Z2934 121)⟩,⟨Z739,(R Z1476 u125 125),(R u112 Z2369 112),Z3372⟩,⟨(R Z974 u52 52),(R u96 Z1625 96),Z2632,Z3613⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4020,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1187 u8 8) u32 32),Z1892,Z2824⟩,⟨⟨Z599,Z4137,Z599,Z599⟩,Z1375,(R u121 Z2107 121),Z3093⟩,⟨(R u65 Z821 65),(R u96 Z1509 96),Z2422,Z3417⟩,⟨Z1000,(R u65 Z1673 65),Z2692,Z3718⟩⟩,⟨⟨⟨Z417,Z4044,Z417,Z417⟩,(R u57 Z1226 57),(R u70 Z1944 70),Z2849⟩,⟨⟨(R u6 Z650 6),Z4167,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1406 96),Z2277,(R (R Z3206 u125 125) u128 128)⟩,⟨Z882,Z1534,(R (R u112 Z2487 112) u128 128),Z3512⟩,⟨Z1045,Z1746,Z2730,Z3780⟩⟩,⟨⟨⟨(R u43 Z481 43),Z4065,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1286,(R u7 Z1977 7),Z2897⟩,⟨(R u7 Z697 7),Z1425,Z2317,(R (R Z3263 u123 123) u125 125)⟩,⟨Z929,(R u96 Z1569 96),(R Z2537 u114 114),Z3572⟩,⟨(R u70 Z1093 70),Z1803,(R u50 Z2764 50),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3876,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1144 71),Z1866,Z2808⟩,⟨⟨Z560,Z4110,Z560,Z560⟩,Z1339,Z2043,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨(R u112 Z772 112),(R Z1480 u125 125),(R u43 Z2393 43),Z3378⟩,⟨Z981,(R (R u96 Z1635 96) u128 128),Z2643,Z3635⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4027,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u96 Z1194 96),(R u6 Z1912 6),Z2835⟩,⟨⟨Z613,Z4155,Z613,Z613⟩,Z1383,(R u43 Z2183 43),(R Z3102 u123 123)⟩,⟨(R u65 Z832 65),Z1513,(R u112 Z2465 112),Z3439⟩,⟨Z1004,(R u65 Z1682 65),(R Z2696 u114 114),Z3724⟩⟩,⟨⟨⟨Z433,Z4048,Z433,Z433⟩,(R u121 Z1246 121),(R u70 Z1950 70),Z2855⟩,⟨(R u70 Z664 70),Z1410,(R Z2297 u61 61),Z3211⟩,⟨(R (R Z897 u66 66) u114 114),Z1550,(R u57 (R u50 Z2496 50) 57),Z3524⟩,⟨(R Z1054 u69 69),Z1752,(R Z2748 u125 125),Z3787⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4072,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1294 u58 58),(R u71 Z1993 71),(R Z2906 u128 128)⟩,⟨(R u7 Z706 7),Z1439,(R Z2326 u125 125),Z3320⟩,⟨Z937,Z1573,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3578⟩,⟨(R u70 Z1100 70),Z1828,(R u50 Z2770 50),Z3837⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
