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
private def s2474094 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178813) (lf 155653) (lf 155653)) (lf 128104984289447) (lf 1597507) (lf 1612345298024710182)) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 120410282221763) (lf 1135039063399416012)) (node (node (lf 7969822190145161560200) (lf 13422878792) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437260579666835947542) (lf 745555) (lf 203416228479026)) (node (node (lf 2885984291) (lf 109963242962996) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 14832853149) (lf 3244301))) (node (node (node (lf 873787397950718084) (lf 3195211) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736881380318609451) (lf 11953832472922519257092) (lf 136904835915977)) (node (node (lf 5570207763) (lf 3539327) (lf 5570207763) (lf 5570207763)) (lf 132503030833321) (lf 7315497029) (lf 69826438324303)) (node (node (lf 120409073868947) (lf 11274616849) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974313) (lf 990910679371776148) (lf 136905574121688)) (node (node (lf 3557072931) (lf 139650191573046) (lf 3557072931) (lf 3557072931)) (lf 12685058205) (lf 6376087583) (lf 3408153))) (node (node (node (lf 1237127) (lf 3277149) (lf 1237127) (lf 1237127)) (lf 7315234859) (lf 127007486173379) (lf 13355929156955920744490)) (node (node (lf 10268876947) (lf 12214902838) (lf 10268876947) (lf 10268876947)) (lf 12148170899) (lf 7449747535) (lf 131407411994799)) (node (node (lf 14832378013) (lf 16107315312) (lf 14832378013) (lf 14832378013)) (lf 16711622825) (lf 16711885001) (lf 139104597278908)) (node (node (lf 56627600613411) (lf 126458467762266) (lf 56627600613411) (lf 56627600613411)) (lf 11732696719070832476190) (lf 14967054497) (lf 3408169))) (node (node (node (lf 9887797121271134814212) (lf 3391851) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8707709976289488486564) (lf 128107668906181) (lf 8389501035)) (node (node (lf 711652314142883974) (lf 16912523388) (lf 711652314142883974) (lf 711652314142883974)) (lf 103915996995733) (lf 16040845519) (lf 1657386792527724592)) (node (node (lf 12819095707) (lf 16644243480) (lf 12819095707) (lf 12819095707)) (lf 103916399648939) (lf 122610379350219) (lf 3195139)) (node (node (lf 127005875298467) (lf 138554572243056) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833759) (lf 6913024067) (lf 3424565)))) (node (node (node (node (lf 548883) (lf 3277119) (lf 548883) (lf 548883)) (lf 6789194545579406164104) (lf 6644392003) (lf 131407277777095)) (node (node (lf 1695919) (lf 3375485) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 129206509461699) (lf 1135039063399170220)) (node (node (lf 50031738740763) (lf 15436144742) (lf 50031738740763) (lf 50031738740763)) (lf 855785096552530086) (lf 6107586579) (lf 1859795)) (node (node (lf 87650737709102135901454371) (lf 131953475846196) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11658617006051033448476) (lf 139103053766861) (lf 3162383))) (node (node (node (lf 303109) (lf 3342673) (lf 303109) (lf 303109)) (lf 129204227498147) (lf 13758963909) (lf 136905372803241)) (node (node (lf 10403094675) (lf 1106053) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 15906480331) (lf 110620845065368920025317422)) (node (node (lf 1946378261) (lf 12214255633) (lf 1946378261) (lf 1946378261)) (lf 12416639129) (lf 1098999269854576788) (lf 136904768684216)) (node (node (lf 3557138469) (lf 128655343566906) (lf 3557138469) (lf 3557138469)) (lf 139100905971885) (lf 8523603999) (lf 3522841))) (node (node (node (lf 79790579942186610048679940) (lf 3391845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094009381) (lf 1646665) (lf 130307900137643)) (node (node (lf 12147957909) (lf 13422862408) (lf 12147957909) (lf 12147957909)) (lf 12550824099) (lf 7449731143) (lf 140203773452463)) (node (node (lf 8117414157133615939732) (lf 16912621692) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 14564270233) (lf 210015244632158)) (node (node (lf 56628540137507) (lf 138553095848026) (lf 56628540137507) (lf 56628540137507)) (lf 17114325179) (lf 122060556402896) (lf 3522857))) (node (node (node (lf 1417373) (lf 3342703) (lf 1417373) (lf 1417373)) (lf 3154468903) (lf 8560262142083443769480) (lf 7584194605)) (node (node (lf 13745439023113) (lf 1105937) (lf 13745439023113) (lf 13745439023113)) (lf 134702859460773) (lf 62127843418185) (lf 132507192074449)) (node (node (lf 14966841503) (lf 100066832859176) (lf 14966841503) (lf 14966841503)) (lf 105015911276699) (lf 999920078253867210) (lf 3260675)) (node (node (lf 8486322024707362447494) (lf 139654889193596) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12819341473) (lf 15772442819) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 13624729795) (lf 1071984270166999238)) (node (node (lf 401425) (lf 3473789) (lf 401425) (lf 401425)) (lf 11216124826914795126800) (lf 1053955576194228418) (lf 69826572574823)) (node (node (lf 102815008792731) (lf 2031623) (lf 102815008792731) (lf 102815008792731)) (lf 855784546461073558) (lf 14698569923) (lf 16980582645)) (node (node (lf 11476983971) (lf 102266795671606) (lf 11476983971) (lf 11476983971)) (lf 12685107357) (lf 1810589) (lf 3293455))) (node (node (node (lf 1351813) (lf 3473751) (lf 1351813) (lf 1351813)) (lf 129205167055019) (lf 5302198343) (lf 1117024664621465768)) (node (node (lf 14161240211) (lf 1187973) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 14832738501) (lf 132507192090799)) (node (node (lf 6241361941) (lf 13422362641) (lf 6241361941) (lf 6241361941)) (lf 136901614297241) (lf 188022797254726) (lf 208915598770236)) (node (node (lf 99517413499043) (lf 139650460008506) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148527) (lf 17114587343) (lf 3277083))) (node (node (node (lf 7379454313395251101828) (lf 3539301) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992683) (lf 12101424440460528091144) (lf 1071986469458690218)) (node (node (lf 1677910035) (lf 15436128358) (lf 1677910035) (lf 1677910035)) (lf 33538930286629) (lf 14027448519) (lf 1974385)) (node (node (lf 6375596059) (lf 98966247473176) (lf 6375596059) (lf 6375596059)) (lf 33539064422427) (lf 52233044189211) (lf 140203773386943)) (node (node (lf 88859811120685952352403462) (lf 16644882534) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 17114325167) (lf 122060287901856) (lf 3260715))) (node (node (node (lf 253969) (lf 3457393) (lf 253969) (lf 253969)) (lf 7449600047) (lf 58829979623499) (lf 8389500973)) (node (node (lf 10330428900450345598984) (lf 11274616839) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 9002839869819446395028) (lf 14027448521) (lf 1085498367919587504)) (node (node (lf 10805829789) (lf 126455112319016) (lf 10805829789) (lf 10805829789)) (lf 855787295844221082) (lf 999919527894007962) (lf 3449251)) (node (lf 31339370061861) (lf 12685090993) (lf 7315431461) (lf 3506487)))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 1597575) (lf 1597575)) (lf 58827831894059) (lf 1613893) (lf 1071983720075411622)) (node (node (lf 1450129) (lf 3408255) (lf 1450129) (lf 1450129)) (lf 11879702697) (lf 6241755211) (lf 69826572574767)) (node (node (lf 120409073885339) (lf 17046683655) (lf 120409073885339) (lf 120409073885339)) (lf 31339772715033) (lf 16443482309) (lf 16980549813)) (node (node (lf 8338730055520019054755) (lf 128655075131446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021045) (lf 16980353181) (lf 3195157))) (node (node (node (lf 188423) (lf 3391835) (lf 188423) (lf 188423)) (lf 1053944578930204834) (lf 6912860231) (lf 1925227)) (node (node (lf 29139004465171) (lf 11275378728) (lf 29139004465171) (lf 29139004465171)) (lf 3959840787) (lf 1695823) (lf 140203907735759)) (node (node (lf 12684861595) (lf 15435874321) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 1540282755110715414) (lf 1711436585126035516)) (node (node (lf 810742502000967812) (lf 131954818023496) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823216705567) (lf 1144036915530023070) (lf 3227941))) (node (node (node (lf 237573) (lf 3457383) (lf 237573) (lf 237573)) (lf 15906250925) (lf 114912455614661) (lf 1941613)) (node (node (lf 3691175955) (lf 16107217008) (lf 3691175955) (lf 3691175955)) (lf 11363464596172608782356) (lf 14966972619) (lf 1657386792662171696)) (node (node (lf 10805829787) (lf 119856968712216) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051482) (lf 12765570287955625001034) (lf 140203706269886)) (node (node (lf 100617059377319) (lf 16644915306) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866551) (lf 876643) (lf 3211569))) (node (node (node (lf 9961593105864873607174) (lf 3424627) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 12175328513094859710530) (lf 139104127639757)) (node (node (lf 7969714099905612644488) (lf 12214255623) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638441930775) (lf 16174948557) (lf 1085497268139327664)) (node (node (lf 1319069) (lf 138549740404776) (lf 1319069) (lf 1319069)) (lf 1548349) (lf 1567303803656044572) (lf 3383707)) (node (lf 10920724715757726105608) (lf 104466222612640) (lf 195720318058532) (lf 3359035))))) (node (node (node (node (node (lf 286725) (lf 3244349) (lf 286725) (lf 286725)) (lf 128105521160359) (lf 5033730115) (lf 1612349146650951718)) (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (lf 16040452263) (lf 129206375243971) (lf 1135039063399415980)) (node (node (lf 1269787) (lf 14630469639) (lf 1269787) (lf 1269787)) (lf 11437233557518980268054) (lf 680003) (lf 2007267)) (node (node (lf 2886000675) (lf 119858847760436) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 14832853197) (lf 3260685))) (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (lf 102816082665643) (lf 112713432342723) (lf 136904835915945)) (node (node (lf 5570256915) (lf 57349) (lf 5570256915) (lf 5570256915)) (lf 16174686381) (lf 7315628109) (lf 69826438324271)) (node (node (lf 837756402579759250) (lf 11275477032) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974297) (lf 1098999269854691476) (lf 136905574121656)) (node (node (lf 29140078370853) (lf 109963645616186) (lf 29140078370853) (lf 29140078370853)) (lf 16980091061) (lf 69825364451407) (lf 3424537))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (lf 3288703013) (lf 927851487757353094) (lf 131407546245323)) (node (node (lf 10537312403) (lf 12482723845) (lf 10537312403) (lf 10537312403)) (lf 12550856883) (lf 5302214727) (lf 140203773485263)) (node (node (lf 12684861589) (lf 2031633) (lf 12684861589) (lf 12684861589)) (lf 16711622809) (lf 14564270233) (lf 139104060407996)) (node (node (lf 30239724216359) (lf 128657491050586) (lf 30239724216359) (lf 30239724216359)) (lf 12819325111) (lf 14966988961) (lf 3424553))) (node (node (node (lf 1286289) (lf 3441003) (lf 1286289) (lf 1286289)) (lf 3288719399) (lf 128106595131529) (lf 7315742765)) (node (node (lf 819742003801809030) (lf 17046683653) (lf 819742003801809030) (lf 819742003801809030)) (lf 99517816152213) (lf 8781650092566125297862) (lf 132507192107241)) (node (node (lf 14966579355) (lf 138548666662936) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 121510733373595) (lf 3219847)) (node (node (lf 127005875364007) (lf 139654083887216) (lf 127005875364007) (lf 127005875364007)) (lf 9371806279240076607646) (lf 15772475619) (lf 3473717)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (lf 8560118009301034123428) (lf 13356277955) (lf 131407277777063)) (node (node (lf 927837191354318982) (lf 3391869) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695688745) (lf 129207314800843) (lf 1957999)) (node (node (lf 50031738707987) (lf 15704342535) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552530070) (lf 1794259) (lf 1859763)) (node (node (lf 11208532131) (lf 16644472884) (lf 11208532131) (lf 11208532131)) (lf 11658900734477227884572) (lf 139103053766813) (lf 3211535))) (node (node (node (lf 565253) (lf 3359063) (lf 565253) (lf 565253)) (lf 129205167038635) (lf 918844288368394372) (lf 132506789159081)) (node (node (lf 14161191059) (lf 139269) (lf 14161191059) (lf 14161191059)) (lf 3691421747) (lf 14027432133) (lf 132507192090855)) (node (node (lf 6241361947) (lf 12215001142) (lf 6241361947) (lf 6241361947)) (lf 16711622839) (lf 6376022087) (lf 2072701)) (node (node (lf 88253503491431971867082756) (lf 131953878499386) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971869) (lf 14967070927) (lf 3162395))) (node (node (node (lf 110512261243017) (lf 3424613) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 44535120453701) (lf 131407411962027)) (node (node (lf 12147990677) (lf 14630469637) (lf 12147990677) (lf 12147990677)) (lf 12550824083) (lf 7449862223) (lf 8855513644349823500462)) (node (node (lf 1302559) (lf 17046683665) (lf 1302559) (lf 1302559)) (lf 34638710399003) (lf 16711884953) (lf 210015244632126)) (node (node (lf 56628540203047) (lf 139652607492186) (lf 56628540203047) (lf 56628540203047)) (lf 12819292335) (lf 999920078052524192) (lf 3162411))) (node (node (node (lf 1679517) (lf 3375473) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 8560262142083443753096) (lf 68727060930637)) (node (node (lf 31337759301653) (lf 1187975) (lf 31337759301653) (lf 31337759301653)) (lf 6936804533563976614036) (lf 12396576851988690042896) (lf 132507192074417)) (node (node (lf 1318945) (lf 102265856147496) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 999920078253867162) (lf 3285391)) (node (lf 8486322024707295297670) (lf 12819308721) (lf 15772442787) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 14161600707) (lf 1071984270166999206)) (node (node (lf 663569) (lf 3539325) (lf 663569) (lf 663569)) (lf 11216124826914660876304) (lf 1053962173398221003) (lf 62129856897103)) (node (node (lf 120407194837147) (lf 2031751) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 14698569875) (lf 2040053)) (node (node (lf 12013854883) (lf 109963377180726) (lf 12013854883) (lf 12013854883)) (lf 16980091067) (lf 16980353229) (lf 3326223))) (node (node (node (lf 1613957) (lf 3490135) (lf 1613957) (lf 1613957)) (lf 129205167022243) (lf 56630151028807) (lf 1080992019110232232)) (node (node (lf 7748434236364146507923) (lf 10200743941) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 15906480325) (lf 140203907735783)) (node (node (lf 6241624093) (lf 13422960712) (lf 6241624093) (lf 6241624093)) (lf 12416622761) (lf 188022797254678) (lf 208915598639164)) (node (node (lf 99517413531813) (lf 119860189937736) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148511) (lf 17114587295) (lf 3178785))) (node (node (node (lf 237585) (lf 3359079) (lf 237585) (lf 237585)) (lf 15906218155) (lf 1477220814650114056) (lf 1071986469458493610)) (node (node (lf 30238650343447) (lf 15704342533) (lf 30238650343447) (lf 30238650343447)) (lf 33538930286613) (lf 14966989007) (lf 62129856716849)) (node (node (lf 4228112407) (lf 100065759117336) (lf 4228112407) (lf 4228112407)) (lf 34638576115739) (lf 51133398278219) (lf 17114710238)) (node (node (lf 96218610196643) (lf 138553901154406) (lf 96218610196643) (lf 96218610196643)) (lf 17114325151) (lf 120960776274080) (lf 3309867))) (node (node (node (lf 385041) (lf 3482023) (lf 385041) (lf 385041)) (lf 11879702699) (lf 58829979639883) (lf 139104396091627)) (node (node (lf 10330428900450345582600) (lf 11275395112) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 9002857884217955877012) (lf 132505178595529) (lf 8892402629997261095088)) (node (node (lf 10805829785) (lf 128654135607336) (lf 10805829785) (lf 10805829785)) (lf 855787295844155546) (lf 1810525) (lf 3482023)) (node (lf 89462576903014139050622984) (lf 12685090977) (lf 195720318304324) (lf 3522871)))) (node (node (node (node (lf 1335443) (lf 3490121) (lf 1335443) (lf 1335443)) (lf 58827831861283) (lf 42336097181763) (lf 136905372803303)) (node (node (lf 1712273) (lf 3441023) (lf 1712273) (lf 1712273)) (lf 132503030849705) (lf 5436448837) (lf 69826438324327)) (node (node (lf 102815008776339) (lf 17046757502) (lf 102815008776339) (lf 102815008776339)) (lf 31339638497305) (lf 14832672917) (lf 2007221)) (node (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 1826911) (lf 3227925))) (node (node (node (lf 319495) (lf 3440987) (lf 319495) (lf 319495)) (lf 1417261) (lf 113812943986883) (lf 61030076801067)) (node (node (lf 29139004497941) (lf 12080021509) (lf 29139004497941) (lf 29139004497941)) (lf 12282405043) (lf 5436465227) (lf 140203907735727)) (node (node (lf 14832345243) (lf 15436226662) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 1777865) (lf 139104664527069)) (node (node (lf 810742502202318980) (lf 16644636744) (lf 810742502202318980) (lf 810742502202318980)) (lf 69823216672815) (lf 14967087313) (lf 3211559))) (node (node (node (lf 368645) (lf 3506535) (lf 368645) (lf 368645)) (lf 12684992677) (lf 128106595147973) (lf 7584194667)) (node (node (lf 3691241495) (lf 2031621) (lf 3691241495) (lf 3691241495)) (lf 11363446580124630417428) (lf 16040714443) (lf 13577312605488510795824)) (node (node (lf 12819112095) (lf 126454038577176) (lf 12819112095) (lf 12819112095)) (lf 11584825526706189451290) (lf 12765570287955625000986) (lf 140203706269886)) (node (node (lf 127005338443943) (lf 138554169589866) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866543) (lf 811075) (lf 3309873))) (node (node (node (lf 1302673) (lf 3473779) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 113813212455107) (lf 139104127639725)) (node (node (lf 7969822190145161576596) (lf 12214919222) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772698647) (lf 16174948553) (lf 811091)) (node (node (lf 1319065) (lf 139649252048936) (lf 1319065) (lf 1319065)) (lf 33539064504365) (lf 1810651) (lf 3178761)) (node (lf 10920724719606218145800) (lf 104466222547104) (lf 1892455) (lf 3391803))))) (node (node (node (node (node (lf 155655) (lf 3277117) (lf 155655) (lf 155655)) (lf 128104984289445) (lf 5033746499) (lf 131407277777123)) (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 129207314784459) (lf 1080994218401956012)) (node (node (lf 32437673631771) (lf 14630838362) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579666835849238) (lf 679955) (lf 2007251)) (node (node (lf 3422871587) (lf 126455917625396) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 16980353243) (lf 3293453))) (node (node (node (lf 73733) (lf 3440975) (lf 73733) (lf 73733)) (lf 129204361732267) (lf 13490495683) (lf 128108608430249)) (node (node (lf 82814444134824463330082835) (lf 1105925) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16174686377) (lf 13758980293) (lf 69826438291535)) (node (node (lf 981871590655615122) (lf 12080021521) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297269) (lf 1098997070428668052) (lf 136905573990584)) (node (node (lf 3020234789) (lf 119859250413626) (lf 3020234789) (lf 3020234789)) (lf 16980091053) (lf 69825364451359) (lf 3473689))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (lf 4094042157) (lf 1035937878814244998) (lf 131407546245291)) (node (node (lf 12147925139) (lf 12483338298) (lf 12147925139) (lf 12147925139)) (lf 12282388643) (lf 7449731147) (lf 140203773485231)) (node (node (lf 14832345237) (lf 2031761) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 16711884953) (lf 1139544861982818492)) (node (node (lf 56628003282983) (lf 131956025983066) (lf 56628003282983) (lf 56628003282983)) (lf 12819325103) (lf 14832771233) (lf 3457321))) (node (node (node (lf 1417361) (lf 3457387) (lf 1417361) (lf 1417361)) (lf 4228259887) (lf 128107668971721) (lf 8389533805)) (node (node (lf 819742003734659206) (lf 17046741118) (lf 819742003734659206) (lf 819742003734659206)) (lf 103916265447573) (lf 1712209) (lf 132507192107217)) (node (node (lf 12819095703) (lf 139648178307096) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 122610245066907) (lf 3227907)) (node (node (lf 6715398561535624495238) (lf 16913465468) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12819341497) (lf 15504007363) (lf 3506485)))) (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 13624713411) (lf 128108608413863)) (node (node (lf 139273) (lf 3416479) (lf 139273) (lf 139273)) (lf 62125695672361) (lf 129207314768067) (lf 62129856929895)) (node (node (lf 10404224882845128286226) (lf 15704580202) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 828762948696850582) (lf 1728707) (lf 1728691)) (node (node (lf 11476967587) (lf 138550545711156) (lf 11476967587) (lf 11476967587)) (lf 12685107381) (lf 1810637) (lf 3244303))) (node (node (node (lf 1122437) (lf 3408215) (lf 1122437) (lf 1122437)) (lf 102816082649251) (lf 1630279) (lf 136904835670185)) (node (node (lf 10403111059) (lf 1187845) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 14832771277) (lf 140203907735787)) (node (node (lf 6241394717) (lf 12482723857) (lf 6241394717) (lf 6241394717)) (lf 101717107875993) (lf 6376022039) (lf 68726792364093)) (node (node (lf 95119098552483) (lf 16644522042) (lf 95119098552483) (lf 95119098552483)) (lf 9298010295745849426076) (lf 17114587355) (lf 3195163))) (node (node (node (lf 6198790635083801870468) (lf 3457381) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686315) (lf 44535120437257) (lf 129207851638955)) (node (node (lf 6641530511650192507012) (lf 14630821978) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 100949364644900102929465414) (lf 9372026984762365821102)) (node (node (lf 2080595991) (lf 17046839422) (lf 2080595991) (lf 2080595991)) (lf 33539064487979) (lf 136903761928345) (lf 210015244501054)) (node (node (lf 88858040197222780681601030) (lf 128658296356966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819292319) (lf 122060556402848) (lf 3195179))) (node (node (node (lf 1679533) (lf 3408241) (lf 1679533) (lf 1679533)) (lf 4228243495) (lf 1663051) (lf 68727060930605)) (node (node (lf 31338296188951) (lf 10200743943) (lf 31338296188951) (lf 31338296188951)) (lf 9002857885867424759972) (lf 12396716465226540220432) (lf 132507057856689)) (node (node (lf 1297054836638056464) (lf 109962437656616) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 102816351084699) (lf 999920078253801626) (lf 3350935)) (node (lf 1384489) (lf 12819308705) (lf 1053968771877191842) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 15235342531) (lf 1044962122311188646)) (node (node (lf 1187977) (lf 3359103) (lf 1187977) (lf 1187977)) (lf 11879702701) (lf 1679437) (lf 62129856897071)) (node (node (lf 102814874558611) (lf 16912449543) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813353) (lf 16443449541) (lf 16712114357)) (node (node (lf 15235080355) (lf 119858981978166) (lf 15235080355) (lf 15235080355)) (lf 103916399665325) (lf 16980353181) (lf 3473683))) (node (node (node (lf 1105927) (lf 3539287) (lf 1105927) (lf 1105927)) (lf 837765199746654370) (lf 6912811079) (lf 1117020816129196200)) (node (node (lf 1220629) (lf 10201636888) (lf 1220629) (lf 1220629)) (lf 3691405347) (lf 15906611405) (lf 132507192058063)) (node (node (lf 10805813403) (lf 14630469649) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 188021991850006) (lf 1711436585126035516)) (node (node (lf 774711505958748292) (lf 126457259802696) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823216705591) (lf 140202699612367) (lf 3277089))) (node (node (node (lf 368657) (lf 3408231) (lf 368657) (lf 368657)) (lf 11879686309) (lf 1477224663142154248) (lf 1062978719843958954)) (node (node (lf 2080579607) (lf 15704563818) (lf 2080579607) (lf 2080579607)) (lf 93089501971846011145191444) (lf 16040730831) (lf 62129722499121)) (node (node (lf 6375596055) (lf 102264782405656) (lf 6375596055) (lf 6375596055)) (lf 32439015923739) (lf 51133398278171) (lf 17114710206)) (node (node (lf 100616656707747) (lf 139653412798566) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309487) (lf 1859683) (lf 3326251))) (node (node (node (lf 647185) (lf 3359091) (lf 647185) (lf 647185)) (lf 11879702695) (lf 58829979607107) (lf 132507057873101)) (node (node (lf 101715094462613) (lf 12080021511) (lf 101715094462613) (lf 101715094462613)) (lf 9002857885867424645268) (lf 16174948559) (lf 1085498367919390896)) (node (node (lf 10805829785) (lf 131952670539816) (lf 10805829785) (lf 10805829785)) (lf 846779546229620890) (lf 68725718605901) (lf 3514795)) (node (lf 10920724719606218145828) (lf 855787295642878112) (lf 195720318304292) (lf 3178809)))) (node (node (node (node (lf 1597587) (lf 3539273) (lf 1597587) (lf 1597587)) (lf 10994520702001000833058) (lf 4899512387) (lf 132506789404873)) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (lf 16174686383) (lf 6241787981) (lf 61030076833871)) (node (node (lf 120407194820755) (lf 10200743953) (lf 120407194820755) (lf 120407194820755)) (lf 1405154423445192728) (lf 16443285653) (lf 136905641238713)) (node (node (lf 29139809902627) (lf 16644489270) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021021) (lf 6376087631) (lf 3277077))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (lf 3288703019) (lf 127007083520195) (lf 13355938164705535475786)) (node (node (lf 10182728842672787832836) (lf 12080685108) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12550840499) (lf 5436465223) (lf 140203773485287)) (node (node (lf 10805813397) (lf 15704342545) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 2040025) (lf 139104597410012)) (node (node (lf 1368103) (lf 138551887888456) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 14967087265) (lf 3227943))) (node (node (node (lf 368669) (lf 3539303) (lf 368669) (lf 368669)) (lf 15906218149) (lf 114912455614601) (lf 68727060930667)) (node (node (lf 100615582834835) (lf 2031749) (lf 100615582834835) (lf 100615582834835)) (lf 11363464594523139899412) (lf 14966972615) (lf 13577312605488510795824)) (node (node (lf 14966595743) (lf 128653061865496) (lf 14966595743) (lf 14966595743)) (lf 11584834533905444192282) (lf 12765561280206010400794) (lf 3162371)) (node (node (lf 127005875314855) (lf 139653681234026) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866527) (lf 811043) (lf 3375413))) (node (node (node (lf 1695889) (lf 3506547) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 120410416455883) (lf 139104396091597)) (node (node (lf 7969822186296669536392) (lf 12482723847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307680295) (lf 8855378520966094717072) (lf 811059)) (node (node (lf 1335331) (lf 100067638165556) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 14832853197) (lf 3178765)) (node (lf 10920724719606218129416) (lf 104465954111648) (lf 1612349146651181126) (lf 3440955))))) (node (node (node (node (node (lf 286739) (lf 3309885) (lf 286739) (lf 286739)) (lf 128105521160357) (lf 5570650179) (lf 128108608643239)) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 120410416439491) (lf 1135037413930401964)) (node (node (lf 50031738724379) (lf 15435874311) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579116744491030) (lf 6107586627) (lf 2007219)) (node (node (lf 6644129827) (lf 128654940913716) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 14832853149) (lf 3326221))) (node (node (node (lf 172037) (lf 3178833) (lf 172037) (lf 172037)) (lf 102815948431523) (lf 13758931139) (lf 136905372803273)) (node (node (lf 10134659219) (lf 1089543) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 14832738507) (lf 69826438291503)) (node (node (lf 1286173) (lf 12080783412) (lf 1286173) (lf 1286173)) (lf 12416639145) (lf 1098999269451923604) (lf 1121530463204868280)) (node (node (lf 3557105701) (lf 126456320278586) (lf 3557105701) (lf 3557105701)) (lf 16980091037) (lf 8523604047) (lf 3490073))) (node (node (node (lf 40134926082057) (lf 3375461) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 1035941177349128326) (lf 130307900334251)) (node (node (lf 10537345173) (lf 13422362629) (lf 10537345173) (lf 10537345173)) (lf 12282388627) (lf 6375989319) (lf 140203773452495)) (node (node (lf 14832607389) (lf 16912449553) (lf 14832607389) (lf 14832607389)) (lf 9150418326558640242840) (lf 16711885001) (lf 69826438225983)) (node (node (lf 56628540153895) (lf 16644784218) (lf 56628540153895) (lf 56628540153895)) (lf 12819325087) (lf 14564335777) (lf 3506473))) (node (node (node (lf 1286277) (lf 3285391) (lf 1286277) (lf 1286277)) (lf 7449485359) (lf 7969930299079227113608) (lf 7584194637)) (node (node (lf 1253401) (lf 139271) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 62127843434569) (lf 132507192107185)) (node (node (lf 14966579351) (lf 98967321215016) (lf 14966579351) (lf 14966579351)) (lf 105015911276715) (lf 122610245001371) (lf 3252619)) (node (node (lf 8486285992611741450374) (lf 17047683198) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819341489) (lf 15504007331) (lf 3522869)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 15235326147) (lf 131407143297191)) (node (node (lf 270353) (lf 3441021) (lf 270353) (lf 270353)) (lf 11215841098488869093392) (lf 981897982156300482) (lf 69826572574827)) (node (node (lf 10404368998033204142098) (lf 16107233392) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552431766) (lf 1728659) (lf 134155586912434)) (node (node (lf 15235063971) (lf 139650057355316) (lf 15235063971) (lf 15235063971)) (lf 12685107373) (lf 2072797) (lf 3260687))) (node (node (node (lf 1220741) (lf 3424599) (lf 1220741) (lf 1220741)) (lf 129204361715875) (lf 4899528771) (lf 1117024664621465800)) (node (node (lf 12013756563) (lf 1089553) (lf 12013756563) (lf 12013756563)) (lf 3557187619) (lf 15906513101) (lf 132507192090831)) (node (node (lf 4093878293) (lf 12483436602) (lf 4093878293) (lf 4093878293)) (lf 136901614297257) (lf 6375923735) (lf 208915598770268)) (node (node (lf 99517145063587) (lf 138550948364346) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 14967070879) (lf 3244315))) (node (node (node (lf 7379382255801213173892) (lf 3506533) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611234469) (lf 1477224663142154308) (lf 1071986469458690250)) (node (node (lf 1237015) (lf 15435874309) (lf 1237015) (lf 1237015)) (lf 33538661834789) (lf 14027448523) (lf 9372026984762097385646)) (node (node (lf 4228112411) (lf 92369177608216) (lf 4228112411) (lf 4228112411)) (lf 33539064487963) (lf 1794139) (lf 1720444884026638398)) (node (node (lf 88859811084653856798556166) (lf 131956831289446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17114325175) (lf 122060556337312) (lf 3244331))) (node (node (node (lf 918828892453732484) (lf 3441009) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468967) (lf 50032947060803) (lf 8389501005)) (node (node (lf 10330428896601853558792) (lf 10201653272) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 9002857885867424759956) (lf 132505178595533) (lf 1085498367919587536)) (node (node (lf 10805829789) (lf 119858042454056) (lf 10805829789) (lf 10805829789)) (lf 855787295844221098) (lf 990912328639266970) (lf 3416479)) (node (lf 26940786663461) (lf 12819243169) (lf 7315677221) (lf 3473719)))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 8338874188302428700867) (lf 1071984270166769830)) (node (node (lf 1319057) (lf 3383707) (lf 1319057) (lf 1319057)) (lf 132503030849709) (lf 5167996997) (lf 69826572574799)) (node (node (lf 120407060603027) (lf 16912539772) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813337) (lf 14564237461) (lf 2072821)) (node (node (lf 15235113123) (lf 126456051843126) (lf 15235113123) (lf 15235113123)) (lf 103916399665309) (lf 16980353229) (lf 3490067))) (node (node (node (lf 73735) (lf 3359067) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 6912794691) (lf 1117024664621220008)) (node (node (lf 29138736029715) (lf 11274616837) (lf 29138736029715) (lf 29138736029715)) (lf 3959840803) (lf 8707854109071898132676) (lf 132507192058031)) (node (node (lf 10537361557) (lf 14630920282) (lf 10537361557) (lf 10537361557)) (lf 16711622837) (lf 188022797156374) (lf 1711436585126035516)) (node (node (lf 810740302977712260) (lf 128656283091016) (lf 810740302977712260) (lf 810740302977712260)) (lf 69823216705583) (lf 140202699612319) (lf 3391779))) (node (node (node (lf 630801) (lf 3424615) (lf 630801) (lf 630801)) (lf 12685025453) (lf 1477224663142137864) (lf 1071985919098699946)) (node (node (lf 3691192343) (lf 16107044869) (lf 3691192343) (lf 3691192343)) (lf 11363464596172608782372) (lf 13893198023) (lf 1657386792662171728)) (node (node (lf 6375858207) (lf 109961363914776) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051498) (lf 52232909905995) (lf 17114579134)) (node (node (lf 127004935774371) (lf 131957099724906) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309471) (lf 843875) (lf 3178801))) (node (node (node (lf 385055) (lf 3391859) (lf 385055) (lf 385055)) (lf 12819243183) (lf 12175256455500821782594) (lf 132507057873069)) (node (node (lf 119307280507029) (lf 12080701492) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 14027432137) (lf 1085498367650955440)) (node (node (lf 1319071) (lf 16644374568) (lf 1319071) (lf 1319071)) (lf 855786745484361882) (lf 68725718605853) (lf 3547567)) (node (lf 10920688686960707141640) (lf 104466222612656) (lf 195719646969892) (lf 3277113)))) (node (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 5167980613) (lf 132506789404841)) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (lf 11879686313) (lf 6241755205) (lf 61030076833839)) (node (node (lf 120409073901723) (lf 10201735192) (lf 120409073901723) (lf 120409073901723)) (lf 12416639157) (lf 1098999269854691524) (lf 136904835801273)) (node (node (lf 2751766563) (lf 138550679928886) (lf 2751766563) (lf 2751766563)) (lf 12685058221) (lf 8523604059) (lf 3375385))) (node (node (node (lf 1122439) (lf 3178845) (lf 1122439) (lf 1122439)) (lf 3020251173) (lf 127007486189767) (lf 13355938164705535475754)) (node (node (lf 10182836931262867980292) (lf 12214255621) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12148170915) (lf 6376005711) (lf 131407411994831)) (node (node (lf 12684894365) (lf 16107044881) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 1777817) (lf 139104597409980)) (node (node (lf 30239321546787) (lf 139651399532616) (lf 30239321546787) (lf 30239321546787)) (lf 11732412989545260630046) (lf 14967054545) (lf 3375401))) (node (node (node (lf 630829) (lf 3359083) (lf 630829) (lf 630829)) (lf 15906349229) (lf 128107132035269) (lf 62129722712141)) (node (node (lf 100615985504407) (lf 16912449541) (lf 100615985504407) (lf 100615985504407)) (lf 11363464596172608667668) (lf 16040714439) (lf 1657386792661942320)) (node (node (lf 10671579287) (lf 131951596797976) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 12765570287405265141786) (lf 3187075)) (node (node (lf 127005338427555) (lf 16644964464) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833775) (lf 7181492323) (lf 3391797))) (node (node (node (lf 1302663) (lf 3539315) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 129206509478091) (lf 139104396091565)) (node (node (lf 7969822190145161576584) (lf 12483354682) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437260579666835947558) (lf 1728595) (lf 679987)) (node (node (lf 2617548835) (lf 102266661453876) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 16980353243) (lf 3195149)) (node (lf 97318121824421) (lf 103366442483872) (lf 1612349146651181094) (lf 3522875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x193a4f5c1dd0c29 0x223a4f6c40f081a 0x27c639789ef8ee2 0x1e2a4f9c78b00f1) (w 0x3403c8761110e 0x27de0e481cb13eb 0x27aa4fcc3b50e95 0xe341b849eb8e16)) (q (w 0x1c5c3a249fb857a 0x122c2da856893fb 0x19ec33c806e93ff 0x280e44b87e89403) (w 0x1df2502c8850eb9 0x34030875d110a 0x1d763ae800c940f 0x1dfa504c68d0bfd))) (q (q (w 0x282e030877f8ec6 0x12a40374a0d8f16 0x283e328865704be 0x1ba508c39d1401) (w 0x178c3874a138b12 0x285e0e382fe942b 0x213250cc0d70601 0x4842b54a1b8ee6)) (q (w 0x287e4398858943b 0x1fbe17f85ff0fde 0x288606d80d913ed 0x15aa511c6b90ea5) (w 0x1cf2512c70d06c6 0xa140454a278952 0x28ae44b885e9453 0x198431e4a2d9112)))) (q (q (q (w 0x1aac32b4a2f8bb2 0x176432d863e9463 0x28d611986569467 0x32514c4df1451) (w 0x28de3b187610bb6 0x17d2513c4a7144d 0x225c4294a398bae 0xab41bf82d69477)) (q (w 0x1ec443387d0947b 0xc000810d043a 0x17f251fc05b00b2 0x74421c85df0d3a) (w 0x115a520c0031146 0x290225ec453097a 0x1f743bc885301ae 0x3b4014802705aa))) (q (q (w 0x290e30d87209483 0x291615d83250619 0x35c45f8a4791b6 0x1e410f8a411176) (w 0x1dac3c587bb0fa2 0x228c3d687b10ec6 0x33c02d88ab0006 0x12f23b5c269037a)) (q (w 0x12f6463802b004a 0x10b430a85d50e01 0x205425e86210a62 0x1de43b7882b10ea) (w 0x22ec16a87dd0fbe 0x1e42ce88db148a 0x7443de87670f1a 0x9c00188a3119e))))) (q (q (q (q (w 0x9a40de88ab0052 0x22ea25ec501117e 0x9c3ee82d5148e 0x10e429842d58052) (w 0x114a2cec5010b3a 0x1c023e8c8c7086a 0x1d8c3e6821f0bbe 0x21d42ce80790f16)) (q (w 0x12f416a87791056 0x43c06b88bf0a02 0xc00088a30ed6 0x33c02d80591156) (w 0xd441aa81bd01da 0x16e0a68269147e 0x226a1a8c3370e45 0x12f641783559106))) (q (q (w 0x22ea3b5c7751035 0x290619b8a3f85b6 0x1f1a523c8490bed 0xffa524c4530ed6) (w 0xa240b583790656 0xebc195830e9497 0x293e1958724949b 0x2946014802705b5)) (q (w 0xf540454a53855a 0x295645688a507ae 0xc3c1e683cb0115 0x12e445688a50656) (w 0xb0c52a831094af 0x29663bc87f894ab 0x292c16a8a5b86ae 0x1d8c3d6810d055a)))) (q (q (q (w 0x228c52b80790f16 0x22ec02c88ab0002 0x22fc5268263148a 0xab416d42d5837a) (w 0x291452988ba949b 0x1e4137874a94a7 0xebc1ec878b11c6 0x1eb418884b90ec6)) (q (w 0x230c08682c314aa 0x1dbc44a87df14a6 0x7f43df87c10ef2 0x35c45f88db05aa) (w 0xa401280011146 0x53406780591156 0x16e02d81bd01da 0x1ef216ac32b0e45))) (q (q (w 0xb140104a539102 0x29564528023058e 0x17f252bc5d70bed 0x220c4374a5d8866) (w 0x298633288d694bf 0x1f8a531c8971129 0xcec3934a659436 0x1dbc5234a678e2a)) (q (w 0x29a61d2806e948f 0x29ae1a082a50421 0x15aa3f3c7770fcd 0x167403c4a6d8af6) (w 0x1d9c3d6878d021e 0x7343dd87bd0ec6 0x1fe4415835704d2 0x228c16f87dd0ef2)))))) (q (q (q (q (q (w 0xa401380030002 0x1ba001c0591156 0x12d414f87678b2a 0x237c39f874107fe) (w 0x22b4011837906fe 0x10f422988c68f7b 0x9431189eb085a 0x233a456ca550056)) (q (w 0x1dbc40a88ad0006 0x230c3de82df0fbe 0xaa438382c3075e 0x2914186830f1176) (w 0xa401388db065e 0x22fc45b81bd02d6 0x1ef62858a6c8007 0x33c02d80d70005))) (q (q (w 0xffa001c0ed029a 0xc7c185405b854a 0x1dbc42a48ad8576 0x29b650187dc94ab) (w 0x1fa43bc87bf03f1 0x29c62cd874c94df 0x1cf2539c88d1115 0x1acc3aa4a758b2e)) (q (w 0x29e61a0872294ef 0x7e445b4a7b8c46 0x29fe213851e94fb 0xc2a540c7730f89) (w 0x233a541c2bb064a 0x114c45b843503ba 0x2a1e29e8724950b 0x22543bc886b0db1)))) (q (q (q (w 0xc9438a8a869513 0x1c941978a7c9517 0x1dbc3e087130a7a 0x2a3601480250fbe) (w 0x22da547c2c30615 0xa941fe4a9183e6 0x1de444a874c9527 0x2a5e34b8748952b)) (q (w 0x2a6629884c90e91 0x9540c581ff0369 0xc7c1ff82ed061a 0x8c1d182bb0e32) (w 0xab454682da9537 0xa40138a9b1176 0x2a2c51e88ba9537 0x2a6c46f8029151a))) (q (q (w 0x1d7c3d5810d11b6 0x22ac000816d0f66 0x2a2e45f816b00b2 0x2a42546c39306e1) (w 0x199451c4a918402 0x10d453d88ce9537 0x7e446388b708a6 0x9438987250a82)) (q (w 0x2a3254ec02b0052 0x35c5454a8d8586 0x53406780ed0006 0x3b644387ac8007) (w 0x2a2e03c810f0f16 0x1d2a54fc2bd06e1 0x1eaa550c74d0996 0x10a428f47ab910a))))) (q (q (q (q (w 0x2a9631387209547 0x1e9a1aac3550e95 0x19fc03747a7908a 0x21264468848954f) (w 0x1c5451f4aa9902a 0x1c9251fc029004e 0x28fc01480271482 0x2aae44687de9483)) (q (w 0x2ab638a83370e49 0xa4012862d14f9 0x2abe400838a94fb 0x1c92260c4c10e91) (w 0x22a558c3250e2a 0x2aac3d04ab38502 0x9407982df156b 0x22ea55bc029004e))) (q (q (w 0x1b1c3a94a4d949a 0x2aee42487c09573 0x169c2cf82671515 0x4451874d0e96) (w 0xdc2545c0591156 0x231a55ec2c307b2 0x1c8c53e81f9150a 0x29141928715037a)) (q (w 0x29f60158029004a 0x178c542c1dd0c25 0x235c46988b70c36 0x1a6435181f3119e) (w 0x1e2c03c826f0d4e 0x1a2c08787ad0ec6 0x2a2c3a585a70b3e 0x9400088a30e9a)))) (q (q (q (w 0x602c88ab0052 0x202cc3c3151d 0x1f143cf8779112a 0x9c07987a50ee6) (w 0x2a443914001804a 0xc3c51f8289037a 0xcac1e7834f07ee 0x44718abd1186)) (q (w 0x29f445d8ab706f2 0x1dcc3ef87c51032 0x3cc3d087a50ede 0x40c0148027004a) (w 0x175c34885fe8003 0x18b43e888ce83e7 0xd3e015802514f6 0xac01285410fa1))) (q (q (w 0x115c36a85f88ec7 0x188430d88c711ae 0x22dc0fb8763119e 0x2ac40de8723069e) (w 0xa40128a450e2a 0x211c40987bf0056 0xd3e1a787228dab 0x22ec18d88b70e26)) (q (w 0x1e2e18988130daa 0x10d43d6c5d70c01 0x18b446788c70fa3 0x7da451c1bd03ba) (w 0x206c3ba87c71516 0x6f401480250ec6 0x29240fb4a3f916e 0x943a68a8b0a5e))))))) (q (q (q (q (q (q (w 0x231c0a6802b0052 0x22dc51f88cf0c42 0x2ac40de87231146 0x5340678a450e2a) (w 0x29262eb85fc947f 0x235c21a8a8b8d22 0x18b431488cf118e 0x1c4c547c72314f6)) (q (w 0x28fc45d831b116e 0x1e2c3bc8853112a 0x35c45f80010626 0x28fe067814d0006) (w 0xc6c39188a3116d 0x1de445d870710a6 0x1e2c541830b061e 0xc4c51f88e3079e))) (q (q (w 0xc0a680cf0002 0x1f82000c0d7117e 0x214c451414d93de 0xc6c3c588b70ef2) (w 0x1c1c1a58723156e 0x164185830f1186 0xebc54188bb0656 0x35c45f80cf0002)) (q (w 0x19f455340018006 0xac0148a568007 0x600088da8697 0x22543bc88470bed) (w 0x28fe0a687329147 0x2a0e3df81bd03f1 0x1f0a548ca63108d 0x1a943a447c39106)))) (q (q (q (w 0x1dde3bb87c8954f 0x115a3e4c3a30e81 0xd2c4674ab79552 0x2b063858650957f) (w 0x206c3a6852f08a5 0x1f1c3bc8775112a 0x14be01580250f7e 0xcac561c7130e49)) (q (w 0x2932563c8bf158b 0x1f7c3e2881914fa 0x1e843d2876f0ee6 0x231a3d0c029004e) (w 0x1d8c46786210a5e 0x7e43e387751036 0x238c4298a8f116e 0xebc1e781bd0ef2))) (q (q (w 0xa44568a450daa 0x2b1c1958723004a 0x14be06b88bf019e 0x2a741d781bd061d) (w 0x1fe43e0881506b2 0x1f743ef87790ede 0xa4013837f05b6 0xcac02c88c3055a)) (q (w 0xebc52583588dab 0x6f445b830f03fa 0x1f0440a8a9d069e 0x1f7c3bc876f0ff2) (w 0x9c01282db0fba 0x16446182ad0052 0x3cc29788bb0656 0xcac02c88c30f42))))) (q (q (q (q (w 0x33c06b88bf0002 0x237a1a7c025004e 0x1c5438888bb0daa 0x22fc00080cf069e) (w 0x225c409434f81ae 0x2a443a4452f90a6 0x1d8e1bf83588dab 0xab418588df075e)) (q (w 0x1c9445d87070e22 0x1de43fc853d1562 0xc4c02c88c30f16 0x406b88bf069e) (w 0x1db43c94001819e 0xe34176434f80f2 0xccc02d476d857a 0x130625f84c080b7))) (q (q (w 0x17f23bac6650e61 0x1e4e2ef878b886a 0x1e863c788671011 0x236a1dfc079077e) (w 0x186c55f40018002 0x1f1651d88468f4b 0x22ca3fcc8971055 0x7e2404c0010a8a)) (q (w 0x20245564819838e 0x206e441882e9013 0x211a415c4bd0a61 0x22343e0482f912e) (w 0x1e9453085f8916f 0x230c02c88be8f4b 0x1ca2463ca3d0556 0x292e00088b30a8a)))) (q (q (q (w 0x237c01580290f49 0x231c52047a58e22 0x1e9442687730fc6 0xa4392871111be) (w 0xd0c0678a4b0a8a 0x445988091176 0x1de442986008ee7 0x1dce3b988da8f4b)) (q (w 0x1cbc404ca631111 0x15141898ac2909b 0x236c3b980011166 0x22ee14f82128ee7) (w 0x1f7a463c68b0e91 0xe8c17747df916e 0x29062a485d0916f 0x1c02525c3cf0ead))) (q (q (w 0x217c43a863d0aae 0x162c50945578ef2 0x1cf439f83a510bf 0x284e1938308874b) (w 0x842526c3a714d1 0xffa530c32703ba 0xb6c16e831306f2 0x1cfc2cc800294d3)) (q (w 0x29d253ec7170e82 0x1c5c53e8a4d0cfa 0x29f6285856a94eb 0x281a40fc885103d) (w 0x41c085847508e2 0x85c10d855b0ab2 0x27c64f8884a951f 0x19843974a9d8be6)))))) (q (q (q (q (q (w 0x2afe21a85309563 0x2b1e1d7837907f5 0x1823aec75f0eb9 0x2ec16c475f8efa) (w 0x2b2606b85348efb 0x1d82506ca0d00f1 0x196c2f94761910e 0xd543f64acb8bb2)) (q (w 0x297c3d1435585fe 0x2b36159870094bf 0x1e7a567c6610e61 0x3c43cfc7e9112e) (w 0x2b4e0e3860095a3 0x1d7256ac6610e6d 0x107c2f94ad78a06 0x2b6e18f83fe95b3))) (q (q (w 0x212a56ec69b0bfd 0x7bc36c49ef93de 0x2b7e06b891e83df 0x17d2570c9ef159d) (w 0x17f2571c7711096 0x211c2fa4ae58d36 0x2ba644a877915cf 0x17d2575c5ed0e1d)) (q (w 0x15fc3a04aed8bb2 0x2bc60f0861895df 0x1d22579c5130245 0x29b41804af58d1e) (w 0x63e0c7870e94db 0xb6a57bc0d70a65 0x69c52b4af9834e 0x69c16f4afb8832)))) (q (q (q (w 0x20b4446887695fb 0x1de443a870095ff 0x20cc42287f090eb 0x2c062f1864e8fe3) (w 0x226c581c88310ad 0x1fb644187ec960b 0x2c2617f8b079136 0x17fc52aca5510ed)) (q (w 0x17fa585c1c70e02 0x19642f94b0d838e 0x1dc444d8748961f 0x192c1bb485790ae) (w 0x20be41787e89623 0xbca589c1a71471 0xb0c1b74b15818a 0x28d62f58a34962f))) (q (q (w 0x2c6634685df0bf9 0x1bd449d86591625 0x26c04c87210c36 0x2c7640487489637) (w 0x3240804b1f8e5e 0x2c8e44b886a9643 0x2c9636b8895912a 0x224c593c7e705ad)) (q (w 0x175c5694b29834e 0x1ec2bd85b89657 0x28143d9407b80fa 0x222c397407d801a) (w 0xcac4a2476f8ede 0x26404b83cf07fa 0x24ec0e38302940b 0x248c48f86b301ae))))) (q (q (q (q (w 0x1fa41a083430eaa 0x1ccc4448779128a 0xff41fd831306f2 0xaac4a48099012e) (w 0x2cb6502892b124e 0xd0438f8b1b1245 0x1dc44a2884b0e26 0xdfc1ff8737111e)) (q (w 0x1bd449783ad0cb2 0x2cb43a883c90dee 0x25c0328063124e 0x18e4a4809b0132) (w 0x1f42032c3371289 0x24ec4918933038e 0x251430d86290c4e 0x1cd4444877910a6))) (q (q (w 0xde437b86f50cb2 0x1941fe83ff0ea2 0x25c502892b00c6 0x18e4a4809b0132) (w 0x214c3bc88890e5d 0x1ec2b9806280cb 0xdfc39940638b1e 0x26404b83fe8e6b)) (q (w 0xf3c19583fc8ee3 0x1ce23e8c099012e 0x163c4a485730cca 0x2ca41bc80631282) (w 0xde449389230556 0xfec18983370682 0x24ac04c809707fa 0x18e03d89450fa2)))) (q (q (q (w 0xc4c1a18adf0601 0x22243bc87e9150e 0xcdc3b847398e26 0x1cd4399892706f2) (w 0xf2449782b30e72 0x25242b98063075e 0x25143e8892b0b1e 0x28fc16b406380f6)) (q (w 0x1ce62808af680f7 0x1c3a3b8c65d0e5d 0x21642fe47798576 0x14c441887d190e6) (w 0x1e242cc4350fd3 0x1fc4180478d8f1a 0x20ae4158748925f 0x2bb2499c691086a))) (q (q (w 0x10d4524493b8cb6 0x21c643988709293 0x281604d80970ba1 0x20c251fc3410c65) (w 0xebc3a54831943e 0x2be05781229493 0x1b5a56fc64d06ed 0x20343f94b1b8cca)) (q (w 0x2ca606282ee8fe7 0x223c40bc883102d 0x19940328a8a965b 0x1f463e8889c80cb) (w 0x1d223d1c8830f45 0x227e4198845113e 0x1c3a425c8831095 0x1dbc4364a8b8586)))))))) (q (q (q (q (q (q (q (w 0xf64188476f8dae 0x2cc615682d6965f 0x149a599c6b30ea5 0x14c259ac02f0066) (w 0x17ca59bc70115fe 0x12423e2c5fd0f8a 0x299416b4491881a 0x1e2644287889673)) (q (w 0x10d43808a550bf9 0x2b3457f8af694ab 0x2bfe09c856e959b 0x2cee2eb85d91399) (w 0x2c4a59ec9130115 0x1d0259cc1a71672 0xaac4c84b3f8726 0x18a453c4b41855a))) (q (q (w 0xbc019852494f3 0x2d161e887549687 0x2d1e14d86bb0ded 0x2d2635d83db0ea9) (w 0x114a559c0431565 0x71c3f74aa99552 0x21de43b87008fdf 0x1bca2c9c5930ecd)) (q (w 0x1d9e22184d109be 0x1d325a5cb2513f1 0x1ba5a6c3bd0b52 0x15a412f8139144e) (w 0x16143a08b4f94fa 0x1a43424b518a16 0x7841884b5380d6 0xacc1da835896ab)))) (q (q (q (w 0x2d660ee830896af 0x17d42fc85db0841 0x1a04036868296b7 0xdbc09c8a0e8d03) (w 0x29cc436468386ee 0x2d7e36c8b5d8e62 0x1bda5b0c5d70bfd 0xa943158b6389f6)) (q (w 0x2d9e316872896cb 0xdba429cb2310a5 0x1a6c3a44b238466 0x1e43d083c096d3) (w 0xdba1e0c6930d2a 0x202439847a1849e 0x2dae25e8af69013 0xdba3b6c7150ed9))) (q (q (w 0x1cfa5b6c1930322 0x221c4074b6f8726 0x99413182fe901f 0x2b06560836e96e3) (w 0x1dfe030877f0fb1 0x1d840064b73851e 0x2d765ae86d68ec3 0x14da5baca731059)) (q (w 0x35c18b83030fe2 0x12bc37b4b778556 0x19743984b798de2 0x2234445877496f7) (w 0x167c28085309117 0x184421878496fb 0x2dfe09882d88f0b 0x2e0605d838705b1))))) (q (q (q (q (w 0x1cca5c1c5e30c31 0x16b43ab4b85870e 0x2e2623f864e970f 0x1cfa3c4c78900f1) (w 0x8ac1b74b8b8e32 0x19d433b806e971b 0x2e4627c85ce971f 0x21825c9c13507f1)) (q (w 0x220c3f04861911a 0x2e562cd85ca8fc3 0x2862432c87310c9 0x1afc3274873862e) (w 0x2dba5cbc48b0bc6 0x135437c4b998e22 0x134c37b4b9b8de2 0x167c3a64b9d89c2))) (q (q (w 0x2e861c98aee973f 0x3fa5d1c48b0ad1 0xb0c5ac4ba58096 0x12462528490974f) (w 0x6d20dbc031036d 0xc40dc41b58062 0x10ae019842a8373 0x7aa0f3c04303cd)) (q (w 0xc40dd41eb8086 0x39602080e48377 0x7a20f2c04303c9 0x10407141e98086) (w 0x38602080e081c7 0x13a514c0451451 0xfc026404f807e 0x26604c82a6809b)))) (q (q (q (w 0x13f2066c02f0199 0xfc02842a78136 0x1116022844480a3 0x111a221c0450885) (w 0xcdc3b64447808a 0x13b604984ec89fb 0x13aa012c0250091 0xac21040498126)) (q (w 0x74601d81d08843 0x73a0e6c03b0399 0xa40d541cf8076 0xa3e048828e8357) (w 0x2f205fc027017d 0x23c0b640bd804e 0xa4e048829282db 0xa42275c5e31461))) (q (q (w 0xb145aa42918122 0x1f2638c87c88edb 0x1d9a518c68d0f25 0xec4fb4767808a) (w 0x288601c8a2093ef 0xf023e2c5d70f89 0x1d9400643c18d22 0x363b4800c8ecb)) (q (w 0x1823b4c78300c1 0x1e1c03047818f02 0x1e0e3c7807880c3 0x29203cc79100f1) (w 0x1e5c05247878f2a 0x6263db8188814b 0x1c02266c8250999 0x21e4380478f90f6)))))) (q (q (q (q (q (w 0x1e5643e87008f23 0x20ca380c87f0e01 0x211441e4797908a 0x29642280a48f6f) (w 0x1ffa3d4c80d0f51 0x225c41b47ff901a 0x1fee44687fa901b 0x622412c88d1071)) (q (w 0x223443b4189911a 0x1e4644187909067 0x1e623e5c8850f95 0x221c3e64799910e) (w 0x208644388208f9b 0x1ee23cdc8810f35 0x22043b247b99102 0x36433800c8ecb))) (q (q (w 0x1e0a3b4c8670ed1 0x210c03c478390ce 0x1f5640587d480f3 0x82030c80b00c1) (w 0x20c01040418082 0x202e45280208107 0x8201ac0350041 0x10c010403f807e)) (q (w 0x11602280208087 0x8203fc07f0041 0x23a401040818102 0x20e64758020906f) (w 0x8241ec9050041 0x23cc010484391fe 0x219e4848020908b 0x8243bc8ef0041)))) (q (q (q (w 0x2404010487991ee 0x21f6486802090f7 0x8243fc91b0041 0x245c01048819226) (w 0x221647d80209107 0x22a010c90f0041 0x5c0454015802a 0x6600c808a802f)) (q (w 0x92045c8a90115 0x13a012c08d006e 0xb4026404f805a 0x1460168050809b) (w 0xd2405c0231015 0xb401f4035914e 0x20de4578836807f 0x22a41cc8b11071))) (q (q (w 0xf0c546408b9162 0x20f6466883c910f 0x2112421c8c51085 0x234443348459172) (w 0x21de45a887690cf 0x21ea43cc8bd10f1 0x235443e487b9192 0x21fe472887e90fb)) (q (w 0x220a440c8dd1101 0x2304442488391c2 0x8646c8020910b 0x195a446c1a51471) (w 0x105a44bc64f04a6 0x188439348a5891a 0x1584215851e9153 0x1586285848d090a))))) (q (q (q (q (w 0xbc4177825b0369 0x28f2458c0c5115f 0x225c34448d1834e 0x10c30c48e18c9e) (w 0x53439848e9808a 0x23ae1bf866511a2 0x23be01780330a41 0x1c6c00d82c11161)) (q (w 0x103421388e09163 0x23de126865091e7 0x23ee160850f0e1d 0x23fe29281450a3d) (w 0x24064ac80d71329 0x25dc4d688eb1315 0x25604a8050920b 0x119a484c42508cd))) (q (q (w 0x17a4387490d8852 0xafc387490f8a1a 0x2cac4d049138bd6 0x1d3248bc97b13aa) (w 0x19844eb491b876a 0x17642f94a8d8cca 0x17ca5aac87d1657 0x2eae59d8ba98cc2)) (q (w 0x48a5d6cb2b13b9 0x1a3431e4baf82c6 0x266c57a89989763 0x19844ee4bb39236) (w 0x177c56e4bad975a 0x111e26e844695bb 0x2ed626e84d9082d 0x2ede32b88970469)))) (q (q (q (w 0x193a5dcc08909b2 0x2e3c3284bbb971e 0x77c30c4bbd8466 0x2f063308998977f) (w 0xbba5e1c0d70a6d 0x2f1638d80cb0742 0x194a5e3c2330d05 0xacc17f4bc9844a)) (q (w 0x2f3628085329797 0x27ca5e7c5dd13e9 0x176c5e74bd181da 0x2f4e4198898979f) (w 0xb140f34bd59236 0x1d041d38a0097af 0x2f440864bd98e7a 0x2f6e1a1872497a3))) (q (q (w 0x20f25eec2ad1065 0x24dc00c8015002e 0x2f7e1898724926f 0x165c5008a4d0e7d) (w 0x1c825eccbd90b32 0x2f8e2a08be18c42 0x23944a68bd913b9 0x2f962a28bda929b)) (q (w 0x42c5034be78e26 0x1514198872497d3 0x1dfe3bf82908663 0x20ca006c00d0f39) (w 0x2f644ec4beb8bb2 0x2fb638b88dd128a 0x28324a6c7171299 0x110a5f7c3b9076e))))))) (q (q (q (q (q (q (w 0x22643a44bf189be 0x2fd61da830097e7 0x1ff441d8a8f06ad 0x2a3e40f875e9077) (w 0xb5a5fbc1c715b9 0x27d21bdc37b0346 0x20ca5fcc1c50382 0xa8c37a4bfb8a0e)) (q (w 0x24e44838a0c97fb 0x30061dc874c97ff 0x1d92601c71717b1 0xab41bd45098a12) (w 0x301634789f886f7 0x2bfa603c6ab0c21 0x12cc215806f081a 0x2cd429185270a82))) (q (q (w 0x97c28587110b0a 0x30260548bae95ff 0x50c0378a270ade 0x142c59a8b5115fe) (w 0x16143a0873d04be 0x13642484aff8e22 0x2d46500873e966b 0x2d3e3a08b4f0e79)) (q (w 0x12cc2b78c090a4d 0x2d3c1d38a4d144e 0x30260d38b30944f 0x115a605c1a70bf1) (w 0x27c0874c0d808e 0x3b43e6821f06b6 0x6400a804281db 0x30460ae83fa981f)))) (q (q (q (w 0x304e2f582290ca1 0x7d2604c3791811 0x2762133c26704de 0x2440fe4c158bb2) (w 0x1a3c4ec4c17811a 0x2b9e43a8ae69833 0x28da60dc1910469 0x142c5134a378bba)) (q (w 0x1c5c2c2873d0e82 0x30763f088d0944f 0x308639a8c1f911e 0x1ca254cc5a71531) (w 0x287c3c74c238c4e 0x90452d87dc984b 0x1e9c077424186f6 0x18ec1ad4a5b8fca))) (q (q (w 0x2f4050809f0f22 0x1e0c4f9879d01da 0x18ee5f388ec81db 0x2f2476c69b13a1) (w 0x1e0c076879d000e 0x309e0d382dc81db 0x902614c9ef0e61 0x29b445f4241855a)) (q (w 0x22023b9c77314a2 0x5c4224a6d802e 0x91c3ef81fc9857 0x21020d1c1a306f6) (w 0x3ca3efc5790ed2 0x4b40988b81156a 0x1cc425181a30fbe 0x4b6156837f0e6a))))) (q (q (q (q (w 0xd6416c87e10ff9 0x9043ef812b0262 0xdfc39a87310946 0x1c4c19841a3855a) (w 0x6400b88788483 0x1e42493c927002a 0x42c1a984c5179e 0x2224406855b0ab2)) (q (w 0x19c43984353911e 0x2fd25e7c381156b 0x19c44464bf58566 0xee41db89f2985b) (w 0x2be605a8af8985f 0x1df6156837d0ef9 0x2dfa1aec21f06b9 0x149a5bfc2ad06fa))) (q (q (w 0x2a40664c31826e 0x69c0fc4c33826e 0x15ba61ac0370076 0x11c2294c3782c6) (w 0x30ee23c855e9873 0xb1461ec5eb0e1d 0x13a432f86d6987f 0x31061da8a188cbf)) (q (w 0x15a257dcafb0a3d 0x116c2154c37986e 0xdec5054c438816 0x22a21bdc31b0efa) (w 0xdfc3ba477d8a9a 0x311605a8c269153 0x311e013802905b9 0x2a9a624c5030a61)))) (q (q (q (w 0x10ce35284330fa2 0x1f4618d85731841 0x22620a6c14d0e69 0x30861bf888b9116) (w 0x1d32625c4a50add 0x10bc6244c4d9116 0x3126252842a885f 0x71c5e54c4f881a)) (q (w 0x91c1c0873098a3 0x7bc51c42478522 0x1cc20f7c1f30cca 0x314e1c0866d8cda) (w 0x31562fe86fb0a61 0x271262bc183043d 0x23644a08501144e 0x316e0bb83fa98b3))) (q (q (w 0x2faa62ec68f17d9 0x2fb451389c70a02 0x1d2444c894511ba 0x2794156834918ba) (w 0x177c4194beb93be 0x7e4131829098bb 0x1a3c3a54c5f83fa 0x318e2c7874098c3)) (q (w 0x289c4e34c658e2e 0x27944a288dd0b3e 0x174a5f5c34917d6 0x18e04b809b00c6) (w 0xbc019858f0a51 0x18e0318a04812f 0x26e0bd832907f1 0x1d2a502c1a7182d)))))) (q (q (q (q (q (w 0x31a61db8c678d32 0x31ae04980910dbd 0x2bd2636ca1b0f1d 0x2b2e5658c6f9522) (w 0x2ece5d9832b150d 0x31642ec88331132 0x2f644eb82ad0692 0x278446c89410e22)) (q (w 0x14f4388809698e3 0x31d629e806298e7 0x31de3888c7317b2 0x1c9406b834312b9) (w 0x26641da83150602 0x24ea63cca4f055a 0x1c4463c893b834e 0x212c3f6853d18ee))) (q (q (w 0x1c4463b8bb31136 0xd0c06b89629767 0x226c3f683010e4a 0x267c1da83151236) (w 0x14f438982ad149e 0x2ece5f58c711766 0x17342e984d3054d 0x104426b844298e3)) (q (w 0x2cc41bc8c6298f3 0x1f7462c887498f7 0x1c44156834918f6 0x266c18a81a70bb2) (w 0x25045ec89d7149e 0x236629e88d90e22 0x1d042e484af1499 0x23044ca857f074a)))) (q (q (q (w 0x15fc46643a580c6 0x270a466cbd90e82 0x21d2466c8cd15de 0x27cc29680d9146e) (w 0x305c61a83011283 0x1f8c3ee8a811406 0x69c46683791662 0xab463489f90d1e)) (q (w 0xed42cf85a70b52 0x176460488cc95df 0x1fb4180852d0f22 0x1dcc577889b0fc2) (w 0xab42cf83a5076a 0x211a3b9c0630b36 0x176432d893b0aae 0xe945ec89990d1e))) (q (q (w 0xe96031859b1182 0xc543888a4f0ee5 0x1c441568a4f074a 0x155e425893a874b) (w 0xe9646c853d0749 0x1dce285857b0a45 0x69c15682db016a 0xc046348940919b)) (q (w 0x23343ee8a0314c6 0x293c4cf83b5062a 0x237c4a38915055a 0x27242d385a90a7a) (w 0xe944f087130b3e 0x253a1d2cbeb1766 0x293c4b480d717b6 0x2f7c18048cd8e22))))) (q (q (q (q (w 0x226c3f688cd11b3 0x248c5ec897315ea 0x1c4452789691172 0xab45278969076a) (w 0xa9a466c53d0e22 0x134c255872108be 0x163c29485d30b9a 0x23344ba49418e22)) (q (w 0x2bbe0bd85cc919b 0x35c4b7894f0afe 0x293c4b4859b0b3e 0x226c3f688d90e22) (w 0x25a434783b50e96 0xab45ec8a4f12e6 0x14f438888b91246 0xe944bc8975119a))) (q (q (w 0x41c05e43a597d6 0x1ffc44948cd8216 0x2224406855891b3 0x2ece62287729247) (w 0x2f6e2ba857717dd 0x2f7e1bf82ad184d 0x29cc39a8c5317b5 0x3ec0678533105a)) (q (w 0x1d2434b8bdf016a 0x271c44580fb8a02 0xc4c1bf82ad1766 0x25844a1891111b6) (w 0x1dd2445c8eb0636 0xdfc44587e71126 0xc6c4b0817b189a 0xe944ef837f11d6)))) (q (q (q (w 0x2d42bd85209117 0x3ec16e8419138e 0x212c3f08a631816 0x1994398888f1112) (w 0x1c141bf82ad034e 0x25844a1891111b6 0xc4c18d896102f6 0x222c4ef8c4d11d6)) (q (w 0x303207dc3a506fe 0x13a420d8731165a 0x2dc1bd87650cd6 0x14ec29f89bb12c2) (w 0x250c48888db06fe 0x2444617837b8f1a 0x106e1db83b91286 0xc6c445c53f12c1))) (q (q (w 0x3ec4ef88eb165b 0xd2448240fb874a 0x139458d490593be 0x166c4e3857b0b96) (w 0x2244438817b0e8e 0x277c18d89611152 0x31a2482c9050b3e 0x282c3ff89f31142)) (q (w 0x15442ba857706b2 0xdfc156873518a6 0x1ef22d1c5a50b46 0x222452c83590206) (w 0xdfc15689c71152 0x24142cf89df0b36 0x2584023812c8fff 0x236c29d853f1376))))))))) (q (q (q (q (q (q (q (q (w 0x169c20d412d9286 0x1f8451e82d9033a 0xdfc156812d111e 0x68a096c59f165a) (w 0x106e096894311b6 0x6740a8837b13e5 0xb641ac8c691542 0x1f8452c8a63147a)) (q (w 0xab420d888f1112 0x4b44a1891106fe 0x277c3ff859f165a 0x266a07dc3a501f6) (w 0x266a096c3b5158a 0xc6c18a895f0482 0x1d3444d8c1d033b 0x60c0fa437b825a))) (q (q (w 0x1b8422681f68837 0x3b402f828d0842 0x28dc52980b903a2 0x1f0c4f9878d101e) (w 0x1f8415682dd188e 0x17d42ed85dd1816 0x30ea02fc84b034e 0x20841a988cd093e)) (q (w 0x21c44f9805f0f32 0x22244068a591122 0x1f8415682dd188e 0x17d42ed86fb1816) (w 0x17e447884b034e 0x17c04980910dc1 0xee41bf86650c76 0x23ac18d83b7076a)))) (q (q (q (w 0x1a4457a889110e2 0x222453187490d2e 0x1b8202fc37b1152 0x24c04880ed8cca) (w 0xdec02f8c4c83a3 0x1ea441a405f86fe 0x17a1bdc0f106a7 0x14f4096405f8a7a)) (q (w 0x235c2cf81a2825b 0x4b40ce8c1f127e 0x676475812d80be 0x30bc50580b9146d) (w 0xb7436b84c10936 0x298c2fa8c0b188e 0xa3442587e110e2 0x2d7c44788911112))) (q (q (w 0xab40d386650e62 0xc6c31d874706fe 0x247412089288347 0x67418d81a3089b) (w 0x6761da812d00be 0xd64335812b0fbd 0x1cd43988c530b46 0xdfc1568a730ff6)) (q (w 0x54404f89f48347 0xd5c1ac81870bb6 0x1f8452c85f505ba 0x1cc444788891096) (w 0x31a455081a70cca 0xdfc15681a31132 0x90445f41878c76 0x2f9c48e41a39166))))) (q (q (q (q (w 0xc6c18a81a3030e 0x17c096819d11d6 0x20aa02fc3a501f6 0x2b1207dc6970862) (w 0x25a44bb812d8a7a 0x1ef44b74187876a 0x29641ac81030b3e 0x1d342cd88a91112)) (q (w 0x6761bf82ad1842 0x68e0c0823f043d 0x17c4ba81870339 0x140c4194187874a) (w 0x251453a89e4833b 0x402120c18711ba 0x174a1d2c17b0652 0x13ec02845a389f2))) (q (q (w 0x51c0a185d30202 0xca41fe8257075a 0x115c498405182f6 0x29d222bc093011a) (w 0x14f4388809700c6 0x25c096899e812f 0x25e1da81870482 0x90601780330a51)) (q (w 0x26e4ce809b12c1 0x111a335c31b11a1 0x1bc57d890d0a1a 0x1bd430e82a313a2) (w 0x1cc434586590dde 0x286c53188930e92 0x19ac3f187dd0fce 0x17242e9859b02f2)))) (q (q (q (w 0x13ec031837f0482 0x1e6618d8c1c8cd7 0xd6a335c7d10cd5 0x1f2c505812b18ae) (w 0x7f412387d70fb2 0x69c567867103f2 0x236c4a189bb008e 0x224c39a87310946)) (q (w 0x1f743f38a8114b2 0xc6c1bf82ad0fc6 0x134335824791a2 0xedc36880e70636) (w 0x19ae0c38063012e 0x1f461da83af0136 0x148426e80150199 0xa8c0378429121a))) (q (q (w 0x1d2434586f5053a 0x23bc2cd817902ee 0x15cc32c85c90ba6 0x223c44d87350e62) (w 0x18c1bf84fb0f32 0xc6c026824701ce 0x18c1db86d101ce 0x1f44382809b0f33)) (q (w 0x25c1da83af030e 0x1f4635586128137 0xedc18d853b048d 0x1b4404d888b048f) (w 0x40204dc097030e 0x1c143cc43b782f6 0x14602889608f33 0x25c0c387990cd5)))))) (q (q (q (q (q (w 0xebc031899d00a2 0x25c395809b076a 0x102028c1870692 0x91a031c0170032) (w 0x61c028888b0da2 0x1c2c5db4051812e 0x26e2ef8a08812f 0x91e05b82b105b1)) (q (w 0x131c335c15713e5 0x17942f3887c8f33 0x7cc42986d88fff 0x1a44332826d04ca) (w 0x1e6650587989057 0x127c131813316e5 0x1cc463586d90492 0xd2c0f981ef0e5e))) (q (q (w 0x29cc4388a390be6 0x226444e884b1606 0x1a442eb86651136 0x131c24d804883df) (w 0x1cbc24e804890a7 0x214c2f98a1b1122 0x31ac36b8789104e 0x20ac0ab85d70cca)) (q (w 0x131c21a803d0e96 0x12634881ef0e92 0xc223ccc03d0f31 0x24a44928827864a) (w 0x250c15482fd059e 0x9243cc852b0f22 0x1cc40de849f0266 0x17cc1a581f30e5e)))) (q (q (q (w 0x212c5818a731472 0x1994024886f10da 0x20ac1d787490bae 0x12634881ef0e96) (w 0x2fc077863b1221 0xe401b8b1303e2 0x1e6c3c4828f000a 0x1e043af84c10fb6)) (q (w 0x1b6409982490f0a 0x28e43988c6b0dae 0x212453987a710de 0x216c581802b093e) (w 0x17f43e2806510aa 0x1d240ab882b0092 0x175c34881ef0e96 0xe1455a40058cca))) (q (q (w 0xe62f18c06806f 0x1262ee82af0f21 0x1082032cc6d0be5 0x50c4a041ef892e) (w 0xfcc2e941f1827e 0x97c0f8806f095e 0x163c389873d0e82 0x15ac2b0856e83e3)) (q (w 0x142c3b9857b1866 0xd2e37e82d685fb 0x108642587e10bea 0x15862ec8c6d1275) (w 0x9a613481830439 0x14a23ccc1590b95 0x54c1e0479b8e26 0x280c2ff830305fe))))) (q (q (q (q (w 0x2c4c0e388471476 0xdda1e0c2ab0bae 0xdd2415c37104a2 0x35c4b248538276) (w 0x224e42585f29117 0x13ec23448a1911e 0x233608c856e9167 0xe6c1ce84b300dd)) (q (w 0x2bfc2c287410e7a 0xea41d5806e91af 0xeae313846a8753 0x14d4418c8310c01) (w 0x1ac034868691df 0x25060d48aec920b 0x2222504c4d90add 0x18b43934a8190ea))) (q (q (w 0x180406a8bf8956b 0x2bb61e48756958b 0x219a57dc6bd0ea9 0x152c1db4b2d800a) (w 0x1c1c29e8b4296e7 0x296c16d4b438e1a 0x2ece447873094b7 0x281a1a9c35301dd)) (q (w 0x825dbc5db0bba 0x17743ae4b2d965a 0xa941094bdb8bb6 0x3c5a1888097bf) (w 0x19425a1c0130022 0xf2c1874beb8462 0xf245c34bf983b2 0x302614c8286980f)))) (q (q (q (w 0x169c07d4c1d83b6 0x1a342ef8b0a81f7 0x15c4280883c983f 0x13fc0098011001e) (w 0x309e1c6836e9843 0xacc1558843117a 0x2d0c0098011001e 0xa2422586da986b)) (q (w 0x83c31682091192 0x21bc42a83410bfa 0x1e4441980651172 0x177c0168031183e) (w 0x231415988b98cb6 0x48a61dc7570792 0x30ec3ab8c210792 0x1a2c460806711ba))) (q (q (w 0x1ae401084db09c2 0x7ac009800f10ce 0x1b0c46a80110d8e 0xf2442140678116) (w 0x4400782b3186a 0xcdc1784c218026 0x30ee1c9836e986b 0x13fc38787131101)) (q (w 0x4c00780111686 0x230445c88dc988b 0x3c00888670042 0x3114610868b0026) (w 0x1b1446a80110bda 0x9fc36482830026 0x19e46080670d76 0x2d0c01780311869))))))) (q (q (q (q (q (q (w 0xf4c2d987569173 0x15a2033c06711ab 0x20141c44b438b6e 0xfb42e643898ed2) (w 0x30860338752900b 0xf441e985b10115 0x31163f983028117 0x11da033c0670ea9)) (q (w 0x22c0334c478806 0x2dcc46e40679842 0xb41898317116a 0xb41db408b805e) (w 0x2aac468402d805e 0x35c18083b78fd6 0x3c422808b0566 0xd0c43b80130022))) (q (q (w 0x4c008800f0682 0x14f447283b51586 0x4c008800f1102 0x237438a88b8916b) (w 0x19c46088b5117a 0xd0c01648b5918a 0x3f40b980e4805b 0x22f62eb8b369173)) (q (w 0x22d4462cc731105 0x22d600780110026 0x4c008800f1101 0x142c29348b5916a) (w 0xef4069830096e7 0x19b61c2866c81a7 0x1cba086c09f0219 0x30863378c0b093e)))) (q (q (q (w 0xef418081550e99 0x313626b861882ab 0x2b1a629c6a10f11 0x2cb20b5c16b0512) (w 0x4400786270c42 0x6fc03e4ac78026 0xc0c204809f02da 0x156407780f101a6)) (q (w 0x1ea43f98b810ab6 0x20d455588251066 0x23240238af7105a 0xd0406b8845158e) (w 0x20f439287210b3e 0x1dcc43b84ff0ae6 0x14f401685250482 0x44011800f0116))) (q (q (w 0x229c019802f0026 0x19c47287130556 0x237427e88791182 0x3c0098031116a) (w 0x3c46e88c50022 0x14c2011c0130022 0xdda016c5a70862 0x73a017c23107b6)) (q (w 0x131c2fe403194a6 0x19e11883768067 0xfd203ec157077d 0x79a045c32902f6) (w 0x138432742418502 0x1abc32744098ad2 0x4b401148258916 0x3c00980111102))))) (q (q (q (q (w 0x463898a86801f 0x92009c3d90ea9 0x167c29940238ef6 0x10742ed85f6804b) (w 0x229e34d874a8ef7 0xc2418683cd01c1 0x962808024916b 0x2a9a460c0050041)) (q (w 0x2ec16f48c58b4e 0x1ab43aa42df870e 0x23762bb87329193 0x2a12472c5ad0ea5) (w 0x1b942e74ac78c3e 0x315e2cf8af4965b 0x2faa62cc15f01c1 0x28f2636c5e30d82))) (q (q (w 0x18a4394414d829a 0x189c2a3872098e7 0x31f6193830e98f7 0xab44428b2f1085) (w 0x10c02082a90556 0xf0c5d34b2f801e 0x67c5034ba7864e 0x71413385fe98ff)) (q (w 0x28e44468c7e9903 0x28e60078bd8911b 0x1a2c34888e910cd 0x178c35e861897b3) (w 0x19ae25f866a98ff 0x318a641c13d07f5 0x2f62631c7190746 0x93c11a4bd9801e)))) (q (q (q (w 0x321e09c8122990b 0x32262c787070e79 0x150c645c2e10199 0x2d4c214851f0a4e) (w 0x97c38687070d0a 0x323e2cf8748991b 0x163c29181430e81 0x1d02648c70d0e0e)) (q (w 0x32440018a01191a 0x20e428f84b30856 0x163c644870d0e0e 0x12cc2154839801e) (w 0x149c0a18c8a991b 0x3224386853f191a 0x1c1c2c787411072 0x32242a088809913))) (q (q (w 0xc541e048399072 0x51c09d83728783 0x28460078a109913 0x283a500c00f1401) (w 0x3c0374a0f801e 0x217e007885e80df 0x29d2526c00f1499 0x3c0014a75801e)) (q (w 0x2e3e0078b8e8007 0x164a341c00f0d05 0x3c4744593801e 0x116007804491d3) (w 0x20a021c00f0085 0x3c0204083801e 0x1fe007807e8083 0x2025ddc00f1775)))))) (q (q (q (q (q (w 0x3c5e34081801e 0x2ef60078bbc978f 0x303a513c00f144d 0x3c5a74c0f801e) (w 0x7c600781f0969f 0x2d42601c00f1805 0x3c0314b51801e 0xea600783a880c7)) (q (w 0x332007c00f11ad 0x1c3445a48d78286 0x22f615588bc916b 0x5c00c801510ed) (w 0x282453e4877923e 0xa42fc491f8a16 0x13ec2e94a098056 0x32438d82ee9917))) (q (q (w 0xbd438382ea9923 0xbd630f868885d7 0x1044308861903ca 0xaec15e80970952) (w 0xb042f182bf11d2 0x5400c88849927 0x2d12495c92b002e 0x19bc56c4c958d92)) (q (w 0x325e0ed861295b3 0x14ec2e44c998c3e 0xd2c2fb4c9b89f6 0xa1a5c84b0fc2) (w 0x32763a0873d073a 0x15640a7812b17a1 0x4d4092455f8abe 0x1426283850897a3)))) (q (q (q (w 0x327e25a814700dd 0x3152650c5ef1065 0x2b1262aca3b0ff2 0x1a9437d85030a0a) (w 0x1fe462a85310a6e 0x99463345319476 0xb24165888484cb 0xe541cb806e958b)) (q (w 0x315615e82ed072f 0xc2a633c2330ca9 0x3122120c30d0482 0x196c31e4c4993da) (w 0x32961d38a009947 0x148a653c2a50de1 0x1c3a654c71b0192 0x29c0724cab857a))) (q (q (w 0x792656c10101fe 0x2f4c5cf4caf96da 0x32ce1558cb18a02 0x20cc65ac7eb1431) (w 0xab418d8b38996f 0x32ee2078c8c9973 0x2ce265ec8491059 0x103c2154cbf862a)) (q (w 0x330e21a87c49983 0x2a72662c1210add 0x19842fa4a9d8cca 0x1c243818522998f) (w 0x332e09083749993 0x80e18882030615 0x163c666c7170e79 0x3346388873c999f))))) (q (q (q (q (w 0x15a24a2cc751289 0x132c36b4c75891a 0x144c50e44bf897e 0x1fe45318a988997) (w 0x2a661938b58943b 0x1a64669c3bb0e95 0x335e288870e99ab 0x2f5e1858bd7061d)) (q (w 0x33663a681530a65 0x2afa66dc6cf0ca1 0x2c8266ec5010b3e 0x62c0dc4cdf8a7e) (w 0x1c3a0c5c2130422 0x19a43af4ce186da 0xde40cd82ec8cd3 0x19842ec8acf0bea))) (q (q (w 0x209e15d882699c7 0x33960f081bb0331 0x332673c01d0199 0x21ca674cbe7155a) (w 0x29bc18148738556 0x148c286842a94df 0x2d82675c7130f36 0x9b6353874b04da)) (q (w 0x284a676c8331059 0x7c2214cef879e 0x17740bf85f499e3 0x33ce208844282ff) (w 0x1d5267ac2ab0605 0x19941e04cf78792 0x33e60ea83088783 0x1d1267dc2330ca1)))) (q (q (q (w 0x6d21ccc7190732 0x29945984cfd831a 0x33fe18a81a71816 0x2172680c3cf0611) (w 0x34161558d03988a 0x1cc20c9c19303c9 0xce41784d0786fe 0xed45e54d098192)) (q (w 0x340618f8d009797 0x2aca607c017181d 0x5c4744ab3928a 0x342e4a280150032) (w 0x219a62cc0ad18b1 0x251400b80150032 0x1ffe2f187fe9a1b 0x306a0c6c18d1909))) (q (q (w 0x100c0f74c1b84f6 0x2fe61938bf883df 0x23ea633c5eb18cd 0x179c5df48fb8e36) (w 0x19ae049866a977f 0xd42642c6b71931 0x177c57243518e2a 0x2ee62708bb895cb)) (q (w 0x2ffa64cc5d91945 0x103c47948cf919e 0x61e166818691e7 0x1ba028c1ed00a1) (w 0x25025ffc945026e 0x18e45d549418cc6 0x17e0f6805e9757 0x303a028c2cd00a1)))))))) (q (q (q (q (q (q (q (w 0x328e1418c0f928a 0x220a687c1651451 0x251400b8019002a 0x344e14286ca9a23) (w 0x1d5268ac34307f1 0x1b145a24d178d8a 0x345e1ef8d16968b 0x1c1c38182310d05)) (q (w 0x309458c4683928a 0x30962eb85f29633 0x18e4a2801500c5 0x26aa68cc0ad0245) (w 0x4ec0914d1b8cca 0x347638285710ad2 0xf0268fc1a712d5 0x269c496899111fa))) (q (q (w 0x1cba690c9ab12d6 0xacc4be4a819502 0x10d45724d2392fe 0x2ea62ec8ba89a4b) (w 0x1f12693c32b0611 0x14e2694c4350d36 0x34ae2d4874d02a6 0x2ac2696c46d145d)) (q (w 0x22643a74d2f963a 0x34ce1da8d319066 0x262269ac1d91425 0xacc1834d37800a) (w 0xacc4974d39876a 0x18ac37c492f876a 0x34f6389898a9a77 0x15742ac81510219)))) (q (q (q (w 0x157634d8986821b 0x21044f985a50af1 0x4cc12487691416 0x2ac435185f515b2) (w 0x21062ec8acf0cc2 0x1d6a68cc15f1a31 0x740704d3f8d92 0x350e31186129a83)) (q (w 0x1bc2c081130ad5 0x8da6a2c945090a 0x123a6a3c01f0912 0x31ca6a4c4d70822) (w 0xd043924c738682 0x9f411a4d4b8e26 0x193c32985eb1a9b 0x5400c88429a9f))) (q (q (w 0x8d2421c945002e 0x354632a864f04fe 0x2d826a9c5830add 0x16440374d55960a) (w 0x10aa6abc9450b1a 0x356629185270a76 0x2aba6adc28303c9 0x54c122812f0f12)) (q (w 0x7d416b82db0992 0x180417f83031902 0x280c3bb87e716c2 0x17dc42388511476) (w 0xc540e385d7034e 0x1854687861282a7 0x30aa557c945061a 0xbaa615c9450032))))) (q (q (q (q (w 0xe5a640c25f04ba 0x12b41534397928a 0xc0a256c5cd0ba2 0x28ec5018ad30dfa) (w 0x12cc25a85269a1f 0x1d5465183109abb 0x16d42db8b3c9abf 0x645364b3d928a)) (q (w 0x96c0dc4a6d928a 0x331e2ec8cc69ac3 0x4163c081050f19 0x25142c3858300dd) (w 0x1ad421f86168b0f 0x4640374d638c3a 0x1c1c1b783710456 0x25145084d65928a))) (q (q (w 0x28064a28a009423 0x1ba507c945141d 0x2514514406f928a 0x13e4a2804e9453) (w 0x217a026c9450099 0x2514526485f928a 0x29d64a28a74949b 0x2e3a001c9450005)) (q (w 0x25142c94b8f928a 0x664a280188b27 0x5a00ac9450029 0x25145dd4017928a) (w 0x2f1e4a28bc69777 0x289a5dec9451779 0x251457f4a27928a 0x2d3e4a28b4e95ff)))) (q (q (q (w 0x300a0f8c94503e1 0x25145a84c03928a 0xea64a283a896a3 0x28e2007c945001d) (w 0x251464e4a39928a 0x31564a28c54993b 0x329264fc945193d 0x1ac400a4945928a)) (q (w 0x89c1b74ca58d5e 0xe741cd806e9acf 0xe441c7806e9ad3 0x35b636487549ad7) (w 0x5a42d883d1002d 0x5a6b7c7530eaa 0x235400b4d71845e 0x35be6b786bb0d72))) (q (q (w 0x21843c8834d0c7d 0x18521a6c89b1132 0xbb25f8c61317e2 0x16445c74d73835e) (w 0x1a6c42b8adc9aeb 0x35de19b801090af 0x299649d8a6511a1 0x22d645a81d50085)) (q (w 0x15a408c848500dd 0x35ee2858d7994fa 0x35f61d0839f00dd 0x314a6bfc1dd0619) (w 0x9d404c4c538d46 0x35162d78d449b03 0x148a45bc719116d 0x110a6c1c53f1aae)))))) (q (q (q (q (q (w 0x95404c44d189a2 0x179c2f2804084ab 0xaec1908b589b0b 0x1ee63dc87809b0f) (w 0x362635a86b700c5 0x362e36086bf00c5 0xc7c1e580630619 0x36361e68ab30576)) (q (w 0x13840b48285002d 0x5400c887e9b1f 0x5a427082851b23 0x365613b86f49b27) (w 0xdc26cbcaaf1531 0xc9c6bf4d998786 0x364e6c78d929b37 0x27aa6cec0df061d))) (q (q (w 0x147a4f5c625087a 0xdfc5bd4d9f8ae6 0x368e35d87549b43 0xdfc68388d906b1) (w 0x2fa60838be89b4b 0x29026d3c1b305d5 0x12442b74a4189f6 0xff26d4c50b123e)) (q (w 0x177c58c4dab8796 0x12ac25885d29633 0x364600b8d909b5b 0x36be0e2869f0bfd) (w 0x27ca6d8c86110a9 0x31d21d8c3b10766 0x1b41d64c758a22 0x57c1bb4db380d6)))) (q (q (q (w 0x12145dd4db582ca 0x27dc17f4bbb80de 0x36e62bd8c9a9b6f 0x1f7a6ddc49d0fbd) (w 0x1cbc2748133048a 0x91636c86d70e62 0x219a6dec08314d9 0x2f64348868f0ffe)) (q (w 0x2f6628585688fff 0x1fac4ce887312c1 0x27a456589da9b7f 0x2a342fc4dc193c2) (w 0x276463089e69b87 0x370c6e2c84714c6 0x6640cd89e513be 0x18bc31b85e703ae))) (q (q (w 0x371e54885f29b87 0x275c2ec8dc98e9a 0x306436c4dcb93c6 0x2eb43a6889d10e2) (w 0x306613082891b8a 0x30640cd8dc50bf1 0x372c546859b075e 0x37041d7859b151a)) (q (w 0x166c6e1842900de 0xebc20c8c670ad2 0xdac28583c90592 0x247c1af89fd0232) (w 0x10ac23085c89833 0x306423e8567099e 0x66260cc01f123e 0x179c38741e983d2))))) (q (q (q (q (w 0x13f465680cc9b87 0x9841f583ef0786 0xf044d043eb810e 0x24644bd89d5131e) (w 0xaac0a943ef9296 0x274c4bc899f131a 0xfaa0a9c915128e 0x11842318523031e)) (q (w 0x15a423e842b00de 0x4641b5801f0036 0x142c389891f06be 0x215a1f5c2c91832) (w 0x16ac1f54915838e 0x212c5d589d887d7 0x37162da8bd89833 0x291e0cd8a471b7d))) (q (q (w 0x2eaa476c8ed13b1 0x27444f288a71522 0xebc20c89e713b2 0x10ac30e89fd1b7f) (w 0x7c2b4847d0916 0x247c1af83c90a16 0xcd46484dcb87d6 0x373e38d82ec9b9b)) (q (w 0x2ea64ec8ba913c9 0x212c4fe841918ce 0x166c1d7874d1136 0x372c26c83c913ce) (w 0x14da6e5c91f06be 0x275421a8bad197a 0x25ca5d6c9bf13d2 0x17dc5d58987034e)))) (q (q (q (w 0x222c4d04cbd9676 0x212c65e488b975a 0x2eb444d874c975b 0x13f40a98be71116) (w 0x27f41a483af0786 0x18a4313891f06be 0x15a430d859b18ce 0x343c423488b8a16)) (q (w 0x2eac0e380d70632 0x27544d08965086a 0x26fc4bd89dd13d2 0x37140c7888a9a1f) (w 0x189c389842b094a 0xb2400f84191b96 0xbb20c7c50b07d6 0x1d121f5cd7d063e))) (q (q (w 0x177c2ff488b949a 0x372e1bf8cfe8bff 0x247a6e8c2ad0ec5 0x6c215806b0246) (w 0x374e043818f003e 0x1ba6eac1370245 0xb141f580cb0362 0xb143128ce49baf)) (q (w 0x4d42d585ca99cb 0x21c00d891f0246 0x63c6e9846108be 0xf841ef8016831f) (w 0x298c3a689e687c3 0x228c3a64dd3908e 0x376602f898a9147 0x376e142827d0ca1))))))) (q (q (q (q (q (q (w 0x27826eec3c5002d 0x377e54689db0cb6 0x6626f0c22d0331 0x1c4c69e8b3b148e) (w 0x2efc38187070e36 0x118c22d852301f2 0x1ac072842b08c2 0x36a40918dd5026a)) (q (w 0x7c00d83af0832 0xa0414280850a16 0xf860c783e104fa 0xf84231c5eb1bb5) (w 0x291e0238ab687c3 0x10ac03581231b51 0x2ade042801f0036 0x378e2918dd51b51))) (q (q (w 0xa1455b845b177d 0x34746ea85229bcb 0x66268ec50b0ada 0x375429187030e0e) (w 0x379e285801b1b52 0x166c59d88a313cd 0x37a60bc806e9147 0xf841d784191145)) (q (w 0x63c2488d1d1bca 0x11846f3819b0036 0x214140827d156e 0xf843898de287c3) (w 0x142c00d8ab708c2 0x29f21f0c463010a 0x5a231c16902c2 0xf860c7846307c2)))) (q (q (q (w 0x189c37a84ab0855 0x63c2318ddc9147 0x12ac37a418f87c2 0x2ade00289de87c3) (w 0x174a68eca8d0e61 0x378e3928ddd87da 0x174a6f2c0a91ba9 0xc7c4574de787d2)) (q (w 0x144428980829bd7 0x37be2da85691bdb 0x2ea26f8c5ab0ad1 0x2b2c0104ba99ba6) (w 0x364400c801510fa 0x1c7402082409ba7 0xb0c2b7870f0242 0x37ce0db82608483))) (q (q (w 0x15a424884db0ea5 0x2cbc3b14df58a16 0x1184291871b1a7a 0x1ac423842b14b2) (w 0x48c33085d90be6 0x544218d1110fa 0x37d42da83d10032 0x36a408181611bca)) (q (w 0x142c0c783af0832 0x2cbe20584429087 0x142c04484910ad1 0x37d66f28da89a7b) (w 0x148a6fbc5bf0de9 0x116c5974df59bea 0x1c4c29e8df49bf3 0x37ee62785689beb))))) (q (q (q (q (w 0x330c4ea4dfd88c2 0x142c64d8dfa9bff 0x17643308dc89bf7 0x6400a8d1110fa) (w 0x37ec2cd85ab1b22 0x63c1d784190796 0x18626e4c84308c6 0x2c1c3a74dfb9bf2)) (q (w 0x274c4b1869b10e6 0x38064ed899f131a 0x26ec4e886611a51 0x36fa694c9d913ca) (w 0x117c2558cc11bf6 0xa1414082770dea 0x210c6e483e30112 0x15744c24dbf88c6))) (q (q (w 0xb641bf8d1e8abb 0x1f9c2ae8b4114d2 0x226c3a78cbd10a2 0x343c1898e01175a) (w 0x2d45f38aad0e4a 0x36fc389862919d6 0x12ac2e18cc11bf6 0x1bd46fb859b08be)) (q (w 0xa1414082771a7a 0x10646e483e30112 0xa064218463075e 0x27944ef8da11315) (w 0x17222aec9ad13b2 0x37f45ec8491099e 0x347c4bf45c38a16 0x2eb615d82f094d3)))) (q (q (q (w 0x170c2cd85ab1ba5 0x170e23184190796 0x2ea265ec42700dd 0x37d45d4c4190b36) (w 0xa042e183e31a7a 0x142c0c783af1086 0x20a140cccd08c6 0x1c3a2e1c491081a)) (q (w 0x1a6c3a748438e26 0x14f4674852299d7 0xf245d48ce98e26 0x4644fe85c30ad2) (w 0xa046d4812106be 0xa060c783af0a16 0x26b44c582ad06b1 0x343e6be82f29753))) (q (q (w 0x27a44bc805f1319 0x37644bb4d1f935e 0x342a69ec9ad13ce 0xb0458a4da18d9a) (w 0x144c6624b159afa 0x36fe00a84d9198b 0x170e26585c30ad1 0x2f261428bc91a9d)) (q (w 0x27426a7c06d1a9d 0x2ade4f389e5156e 0x222c13b82850dea 0x6dc6f382609117) (w 0x1bc1e8888b0c5a 0x117c29180c50186 0x178c242808108c2 0x2f244f68c490e06)))))) (q (q (q (q (q (w 0xa1413e82771bb6 0x222e0c782810a16 0x37945e4c4610a45 0x142c2b4856b189e) (w 0x31246a7842a9b93 0x353e5fe806e9893 0x374e23185ad1b91 0x546e9871314d9)) (q (w 0xa04231850b13fe 0x33046a84dd39116 0x15bc091806b00d2 0x4b45364dd9989e) (w 0x142c6ec84250106 0xa042318dd307c6 0x31226ecc88b031e 0x247c2708de51792))) (q (q (w 0x37246ec801d002a 0x222c14084630a16 0x18c402830c9793 0x142c2b4848b1566) (w 0x2ee400a4c4987c6 0x1c1c28a8c491bb2 0x118c6e98bc90e06 0x222e445818f0502)) (q (w 0x58403f85130ad5 0x144c5d180149773 0x1c241b5856e9747 0x1b3a5e4c64f0ca6) (w 0x222a624c6270c42 0x31245364dd38792 0x29b26ecc0810106 0x343400280210c4e)))) (q (q (q (w 0x21fc6ec86510bc6 0x313c4fe8d111ba6 0x204041822b06be 0x132c6bd8a7d0ad2) (w 0x222c140818f18ea 0x278a6ecc4630a16 0xf1444543ef87de 0x226c581878a9bcf)) (q (w 0x17542f18d0d0e9e 0xdac00c865510f6 0x15bc34584e11b26 0x142c1d78c4f1792) (w 0x2f262318dbf0b36 0x188401080051a19 0x21fc4418dbd0c4e 0x63c5e484250106))) (q (q (w 0x37646f38dbf0502 0x63e6e984631116 0xe741af8c4b00dd 0x142c0c789fd0736) (w 0xe5c179418f9116 0x17441f687248503 0x279454e89de873b 0x222e04483e288c7)) (q (w 0x365254ec31f05dd 0x35f41774bc9850a 0x2744628899c9897 0x31463f689ad12ee) (w 0x2eb26c9c2bb1bd5 0x6640404bad8646 0xfae15d83ea9b2b 0x25521f6c3ed0ba1))))) (q (q (q (q (w 0x21c4454dbd81ae 0x244c160807e9117 0x1cd44c54dd38e1e 0xaf41404735935a) (w 0x118e59d84628503 0x26344cf887312c5 0x379e16481b69bb3 0x19526f5c62b0855)) (q (w 0x9dc1304df58456 0x189c2154dfb84fa 0x379e15e8de69bfb 0xbba450cb3b1141) (w 0x15ec0c74e01866e 0x273c34d89d6831f 0x1a4434789cc939f 0xa6c37a49cf939e))) (q (q (w 0x2d0c09180150d76 0x12ac2588d531b8a 0x313c215863500d6 0x124253bc18f14ee) (w 0x2d0e2b48dc9010e 0x1bd26a9c0150245 0x380e35d8dc5853a 0x117c0c78757167a)) (q (w 0x16146664a7794ee 0x381e0d3898c9c0b 0x15a253bc50b14ed 0x3826627842b0962) (w 0x382e230845f0b91 0x22c608088b11171 0x22e6704857b1c15 0x38364d783b5133d)))) (q (q (q (w 0x354c707c1e30621 0x38462b78d19015e 0x15bc68c8bf91aa5 0x12442d78e110c6a) (w 0x2a445954e118b56 0x27944ce86611236 0x3712548c9ad13b2 0x2a444f34e138d6e)) (q (w 0x1ac708859b1523 0x15ec0c784190856 0x1b52708ca771172 0x27944e88bab0d36) (w 0x10644f3859b13b2 0x29dc45c8e110c3a 0x29de38b8b428dab 0x181e38786070621))) (q (q (w 0x379236aca750da9 0x142c36a4e1182c6 0x2d065a08d228dab 0x2c02609cc1300fd) (w 0x2c0662786350d56 0x348e2b48e110add 0x44c08e8c1300dd 0x17ac6b886509827)) (q (w 0x322c5fe8de89c2b 0x117c23084291bd3 0x220270bc6d51602 0x32943578e19802e) (w 0x1b5470b8e1b8d62 0x38761bf835a9c2f 0x2ebc2918ca51bed 0x1294704856f1a46)))))))))) (q (q (q (q (w 0x37ac31582a500d6 0x37a270bc6d51c2e 0x1214627851508be 0x386c38186d50c9e) (w 0x322a36ac6d51c2e 0x313c2308de982ee 0x1b562bd86d5186e 0x1b52628cc511135)) (q (w 0x16dc6f246d58a16 0x385e5a18da90a46 0x148a70dc4db0921 0x387e5a18da91c22) (w 0x1b5431b84610af6 0x2efc11c8c089c43 0x18bc36481db00da 0x11842218b3d0856))) (q (q (w 0x8e65a18e170b6a 0x12c4215862508c5 0x106411c84638ae6 0x273c6e387488473) (w 0x371e002899a9813 0x2f642cd8a991521 0x2f663178c4f0832 0x2a4270bc1b31b9d)) (q (w 0x1ac68c80af0c0e 0x58c230842b0c5e 0x2d0c6d48e1f0b36 0x388423182390832) (w 0x8e636a818f0832 0x118e3ad8e1b0ad1 0x25dc4ce8cff1315 0x1bc1308379135a)))) (q (q (w 0x78c04081b7022e 0x18645df827b04ea 0x1c0c6ef8b3d0d92 0x1c6c2148da908c6) (w 0x1c1c70746078832 0x33fe70586369687 0x9fc0348ce50081 0x2d0c30c8d19015a)) (q (w 0x16ac5488da103c6 0x36a467f859b02c6 0x63c20c86070e36 0x116c31882390e06) (w 0x22dc6d50c6e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(1,139104396091548),(2,69827377897575),(6,10219793473103403728900),(7,1139547611298750661),(8,2039992),(9,140203705983159),(10,113261375897747),(11,113261375938718),(12,113262785314974),(16,1080970574069645424),(17,213307940339721),(18,188025011920918),(22,1540300897052647497),(23,9408897926320587399322),(24,14647174186978827886626),(25,13208364209366475989071),(26,106663500726279),(27,208915598319661),(28,1085496718383702214),(31,106663500726409),(32,106663500767378),(33,106663836401810),(34,109414427410578),(36,231452701007907),(38,11275534473),(39,13423018121),(40,9150157052351189786665),(44,102816686727318),(45,1085470876437389472),(47,8855247873136459685929),(48,15089778950057228369924),(49,113261375897751),(50,486442641329258546),(51,8670825501388973662362),(55,13691617436),(60,14942214005766452543494),(61,37782326334113491792052260),(62,235232183842255729255432454150),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,855787295575769241),(74,13423149193),(75,71939757146614470708412578),(76,1080961229026328744),(77,1612350796187099174),(82,129660319644891343849947155),(87,837767947586076827),(94,1243008891927830546),(95,1243022086335799314),(102,810733705035423890),(105,93696436745360302324047897),(112,86871620378770),(113,100066162573463),(114,100066162565266),(118,1657393389933035568),(125,572019280586596425),(130,65798368007487139863547262943834980356),(134,7018411948854286449054533474811925),(150,2039991),(166,4612100382032457539620),(169,623991299749885082857206480954),(170,115463853326510728799469599),(181,34638710317089),(182,158331889238044),(191,195720317820963),(195,1080956278068961333),(196,126034132481866612198375459),(197,70124486750212318741995656),(198,102266259726501),(199,1062977619862528191),(201,819753550150434983),(206,229254751608882),(209,1342130966160039973),(213,10773132750418941878306),(218,94569275629730),(219,98967322140834),(220,98967590576290),(221,98967590600869),(230,10846928735012546469922),(231,10847144907794660253730),(232,202318529044497),(242,819750800968704162),(243,1035923583082487970),(244,4665513812750333806467795175899299),(245,1035927981531652258),(247,178125917454405),(248,1139547611030290617),(249,1612358493171146790),(257,8597038522895112151190),(284,343045836873667625283449521840908456706234),(288,22747217580875138202957538396673467417946330824866),(290,63145794036036813812166164409535823876),(291,11363464596172608577555),(298,1080961229026295973),(306,1720444884227596335),(307,10920972421984172711972),(308,1342104577746755623),(310,1720571878760570927),(320,9002929945110730014868),(327,1369121227842879528),(328,1369155862660497452),(329,1369155862660481064),(339,1080978823360118984),(362,136905574121655),(367,93091900048575592447320089),(373,846777897163456660),(378,76171071441878296795906217),(382,73753145952614102219522200),(408,136905573720217),(421,15532464787827211018276),(422,948295319537619351837998555195),(423,15089787958356128956422),(424,16712007861),(425,12654718649889257062408),(426,38387453335714659312222246),(430,52178243255081865064906414398525161498),(445,12654718653737749102600),(452,188185324230183448801647394820),(459,112162871140533),(460,1139540462862295221),(462,9187577549076723007679),(466,972878135094837384),(468,139101912670389),(469,75264524574546076341141640),(472,118477608298068373619736582),(475,11474437796240113967145),(479,193137688850243785514731831302),(480,2535581006037317224051904484605958),(496,8892402629995449065648),(501,1098990471546839204),(502,999917878492258489),(503,5152326320066331323638861588832314),(516,584378731273521082861757259978),(525,89462576903015238763577379),(528,15532644931812305838116),(533,112163609419970),(535,188022797180995),(537,4685936919366223913033),(545,113263121064130),(546,126457260597442),(547,126458804101314),(550,136892821733393),(555,180333329285137),(557,2810231494339816623238086219191559027938508968),(561,631420150387336677060953809086),(584,128656686538949),(598,8855437073258942890144),(606,3137879),(607,1657386792527847503),(608,210015244394575),(613,999920078253678739),(614,126941269766614630185648198),(616,114912388505794),(629,1085496718316355754),(630,1513271052884099148),(638,136901748498596),(644,14647124667723489001476),(663,2941257),(664,68623971403460006133080992851739852804),(683,1896077572711030825),(686,114857251139427585899315380),(687,3858156880637391879129872562009310750438457350),(688,4169446090902021226537),(707,14832853164),(713,16980353196),(718,188023401308239),(721,1085488470972539040),(737,579423041886100376784526074018),(767,1612349146919657510),(797,16710303751),(815,13577312605488443662409),(820,117269973957713831009583108),(821,14462675240287337824262),(822,1711436585461260333),(832,138554573168874),(833,9039976582034362949807),(874,614091105974093059671572627642),(896,237501088940082),(922,14020642490993509113948),(924,1540282755714572313),(942,14351864145614343290884),(943,14315015698961427202052),(944,14499438098204019703812),(945,94905288805022433649508378),(946,14647012050793696116740),(947,72846488539929276753395888),(948,14794631044877875544068),(949,3514697),(950,1040435979809480854),(951,4612194985665668808784),(952,1711436585461702748),(953,134155117199508),(954,208915598811196),(955,3547433),(956,1099002567986700469),(957,195717969240100),(958,9187577554023518503065),(959,277321540198485968529253335044),(960,14610163604140780027908),(961,14794640053176776130566),(962,14942204997467551956996),(963,128149162370373057381564435),(964,14351918195407746891782),(965,1612349146651181129),(966,14610172612439680614406),(967,233103042428978),(968,231453774987314),(969,1612349146919657545),(970,235302065684530),(971,3514711),(972,8191345279406278172827),(973,1121517267991429268),(975,2547993),(976,7010609527555859259557),(977,3449113),(978,1860043277530087462),(979,3514649),(980,3547417),(981,3186971),(982,196819494158374),(987,3514715),(988,10810134324956612395012),(990,14899962010),(993,3449129),(994,495455339551440964),(996,16980345013),(997,3186987),(998,3219755),(1000,8892389116999288766630),(1002,3350827),(1007,28110846062271158846357508),(1008,3449141),(1011,3547445),(1012,4058747620860099182662),(1014,3449143),(1015,272377942098479829593042075689),(1016,2810167),(1017,3547447),(1020,3383639),(1021,3416379),(1023,7158066364011812626543),(1026,999920078052384953),(1028,210564866211900),(1029,106663500726277),(1030,3383643),(1031,3219781),(1035,3449161),(1036,89464310932993561550159880),(1037,3449175),(1039,3187019),(1040,3219787),(1042,8892393622247847977167),(1043,1121500773102297254),(1045,855786745484386458),(1047,2924855),(1048,1544791303614152742),(1049,229254751731762),(1051,106663500726289),(1052,1139517370366443666),(1053,38365611197765780921311502653806152128594427559940),(1054,981891382267494490),(1056,4237626170915343822404785250656909279457492996),(1057,136904365981874),(1058,873790697559441448),(1060,3416421),(1061,3449189),(1062,210564866211932),(1065,8154307660125851435165),(1067,572015983461122086),(1068,4058747620860099182665),(1071,139103053766828),(1072,3416427),(1074,3481963),(1075,1035934577795940454),(1080,3481969),(1081,1396149973036736537),(1082,227055728476210),(1083,927837191354384408),(1084,873797294629208116),(1085,900826588974825544),(1086,1053948976305422442),(1087,1144020968852832382),(1088,136352462291090),(1089,1135013769598091388),(1090,873798394140835894),(1091,139100771770522),(1093,1144028117624897718),(1094,484580037162635844347011856612615077806084),(1097,231454446207044),(1098,3137905),(1099,1071985919098699949),(1103,188574767890526),(1104,1716000116324532292),(1105,616566986126464315011672588464),(1106,71032730817084561135534275),(1107,1720444883825385534),(1108,1711436585461309493),(1110,104465887043734),(1111,73751264213560905136619668),(1112,534845714274416638430534598792),(1113,8892375597402300137608),(1114,63777995150135236364533906),(1115,1139511872942653588),(1116,8597182657876545020098),(1117,8560118007651766665352),(1118,3800452662633815269429),(1120,72542707243241762295095399),(1122,210015244574799),(1123,210022760964190),(1124,140203907702974),(1126,8117553796212875288733),(1127,569483248557709473859642834972),(1128,11363757331797856657449),(1130,2089119),(1131,851279295821291666),(1132,3121467),(1134,1711436583984922653),(1136,76171182144862937689981130),(1138,17114710235),(1140,8781690634857503539346),(1141,4612194957624632320041),(1142,1117021365884412015),(1143,3800470677032324612118),(1145,9298240007917838835907),(1147,8781713157805590323373),(1149,15168086163),(1151,1098997070428668061),(1152,981884784526180375),(1154,138554371817629),(1156,7969930299079227105416),(1158,7969930301278451712136),(1159,134156190769330),(1161,1099007515789009059),(1162,4685954936513512267817),(1163,108208232837426736717086790),(1165,1720444882952609847),(1167,120960977592474),(1169,14056842373115293614154),(1171,927840490963058740),(1173,927841590474686518),(1175,12655038424156780027926),(1177,4685981958111276712009),(1179,981897980142665818),(1181,1603343596931948585),(1184,195720250826797),(1186,139104127639741),(1188,196819964190793),(1190,139654956302442),(1255,1080992568865448047),(1269,8523301092793580413097),(1270,1071986469458452675),(1271,3121509),(1272,196271215050844),(1273,14462598659850004201478),(1274,1582191371073917402547305542893572),(1275,2089281327771555914135819929124868),(1276,1720444884026351671),(1277,104466155479194),(1278,139104060407996),(1279,9408897944465281007823),(1280,139104127639708),(1281,3383607),(1282,1333096279584350225),(1283,1541626551262151142884897198227460),(1284,23891640325),(1285,14499483139698522718212),(1286,1582216129875072045039775274549252),(1287,8781708649255677542556),(1288,1139541013624758459),(1289,855784546461098150),(1290,1099007517198532786),(1291,93695551328666912121307177),(1292,11437260579666835947545),(1293,3481957),(1294,227057674633295),(1295,3481959),(1296,255039224581488759049312927748),(1297,140203907596495),(1298,8191345281054270775475),(1299,16980336826),(1300,131404995747998),(1301,3383659),(1302,3121515),(1303,1630371791967707210),(1304,1612350796187099209),(1305,1630365194897940522),(1306,1071985917487964323),(1307,1769969080590188548),(1308,16980541675),(1309,3383655),(1310,11363757331797856657444),(1311,9187559540726466937017),(1312,1085489569477165209),(1313,1121530463808970968),(1314,1121496924677259414),(1315,13171335596735547645977),(1316,210019539738734),(1317,17114579127),(1318,16980213949),(1319,136905573990583),(1320,1387139475112869893),(1321,3252519),(1322,4058747620859293802546),(1323,195719982514212),(1324,3383611),(1325,138665304511909035328179175432),(1326,13208364209366475857993),(1327,3023129),(1328,8560329682332281020552),(1329,3383679),(1330,37783101309035419548426281),(1331,1121523865061073065),(1332,837768498012176421),(1333,9187564043772244574344),(1334,1117005968963780754),(1335,138665908974841367788668502024),(1336,210021687222334),(1337,3416445),(1338,2072817),(1339,5132029056090378513060512472277178),(1340,136905574195369),(1341,136905574113449),(1342,122060556427418),(1343,9003002018649633038531),(1344,4612172461069388365874),(1345,15200869248663518740488),(1346,8781695141208057634985),(1347,16712106168),(1348,1724940787072729136),(1349,1099002567986733239),(1350,131957099831405),(1351,12212086874558538317828),(1353,1085471976150343840),(1354,227057674731582),(1355,1720444884227965007),(1356,1040435979809603753),(1357,1603350194404778020),(1358,9002857885317668946068),(1359,855787295844245658),(1360,210015244378174),(1361,9003002018649633038537),(1362,1121530463808848073),(1363,1720444883556876367),(1364,1607825203843858440),(1365,3416373),(1366,16711876789),(1367,574474002033287802400930152614),(1368,208915598762076),(1369,113262516822174),(1370,9187577545777181294761),(1371,1144052860462170342),(1372,140203236507855),(1373,2924841),(1374,1148521271623344282),(1375,1540287703718445129),(1376,71939794188723605458084010),(1377,16711876792),(1378,873801144262352950),(1379,8892402627248079167657),(1380,1540276157235519513),(1381,572019282264440900),(1382,3615985221895981555737),(1383,208915598762044),(1384,11474127033020337799176),(1385,13208332681418425950249),(1386,1711436585058926652),(1387,14351940706808008589316),(1388,1603350193397932105),(1389,846777347407741088),(1390,1612358492768493606),(1391,71032767638504118662086810),(1392,196271215042620),(1393,231454446207012),(1394,1612358492768493638),(1395,486442641329111076),(1396,210563725279268),(1397,73753109108662251763941538),(1398,17114579131),(1399,122060556402841),(1400,8781690634857772146851),(1401,8080624266071344644251),(1402,1720444884228071518),(1403,1540282755110592537),(1404,11363865416539444756521),(1405,140203505017022),(1406,11363464596172608708628),(1407,139104932815034),(1408,614091105974102074567610114216),(1409,3449191),(1410,3137895),(1411,3137847),(1412,14130485214428430483494),(1413,33249260510079333622497321),(1414,13208364209366475661353),(1415,195728975347780),(1416,72241988714110318246510746),(1417,1603340847884443689),(1418,1098990471412482195),(1419,855787295844262058),(1420,4169446102448839639090),(1421,1657393389933281360),(1422,209465488818270),(1423,4686036005156035477596),(1424,7969822201690503454856),(1425,8670825501939333480611),(1426,1724940787072729168),(1427,15975150614599996686372),(1428,9002857885867424759955),(1429,195720318378052),(1430,8892407134145973289120),(1431,113263121064133),(1432,11363464597822077575204),(1433,140203907670238),(1434,128657827389637),(1435,441404446032314418),(1436,32644797429120939409686569),(1437,15705358435),(1438,1148554259388391598),(1439,139104597278907),(1440,102266796671027),(1442,17114685615),(1443,9408924972659376513193),(1444,140203907309743),(1445,38387564232380472663433271),(1446,210015244181535),(1447,9335151501666667946194),(1448,1139544861915447452),(1449,131957302050973),(1450,107603031895715890569510980),(1451,11585127268431583174682),(1452,8523251547150365376681),(1453,107606351922292306368299012),(1454,4612194985665668710460),(1455,4612194985665668546608),(1456,196819964190758),(1457,1085498367650898096),(1458,132507124703401),(1459,1121515067961442473),(1460,1720444883825385566),(1461,1724930339832782873),(1462,855787295844130979),(1463,139104597409979),(1464,11437233557518980358191),(1465,1098999270055903380),(1466,3121495),(1467,3468303168071438483481),(1468,1085498367650930864),(1469,1711436585461702716),(1470,188025011920966),(1471,11363613216609780801565),(1472,93091900048575593386844185),(1473,1071985919434211494),(1474,1711436584051974173),(1475,17114554558),(1476,8781713157805590569165),(1477,139104060145845),(1478,8670825501939333480621),(1479,132507057873052),(1480,1085489570752602272),(1481,855787295642722459),(1482,990910679237263455),(1483,1062978720179642575),(1484,139104932954299),(1485,1085497268139319472),(1486,1085495068512084144),(1487,210015244476478),(1488,139104597270715),(1489,71032583247640517277892755),(1490,65289410679062857581273238),(1491,127006143865001),(1492,94909827262577441050689562),(1493,1603407919570575428),(1494,9002835366218879410324),(1495,1004404981955256466),(1496,109411956125732189210689610),(1497,230905831325756),(1498,8338932739496235008195),(1499,245135098992517561557031370756),(1500,67103500542399335240056991),(1501,72846562340430665466871964),(1502,72846562340430663319314588),(1503,1071983718196175011),(1504,1053942376752324662),(1505,1540282754305286169),(1506,101167217918109),(1507,71939757254703061325463715),(1508,1085497266528575663),(1509,11437553315291949621286),(1510,188022797328406),(1511,208915598368813),(1512,981873240057274514),(1513,210563054059570),(1514,38387010757986372278476850),(1515,69520245219352135603650710),(1516,190088386348016339002201106542809836450606822691586217),(1517,1751954682080706564),(1518,1878054926186668085),(1519,8892375579807966331016),(1520,1121530463137759433),(1521,136905574113481),(1522,16712106137),(1523,2039961),(1524,15121510078609214046209153087049875460),(1525,8781713157805590405295),(1526,16980574314),(1527,21103076649220553042591711637287256068),(1528,8560329705973391835302),(1529,228706942304350),(1530,11437553315291949621270),(1531,13208440772759499759657),(1532,100617059377302),(1533,1878054926790713394),(1534,1085498367919390893),(1535,112161730027669),(1536,1720444882952609823),(1537,2072811),(1538,14093884491596361588791),(1539,17114554555),(1540,594281949503504278197575073860),(1541,1603340845535633449),(1542,12101424440460393652249),(1543,113261375971486),(1544,1004407183126167711),(1545,589330793994154389098380648603),(1546,16644915299),(1547,1333096278779002897),(1548,15533275531429326856260),(1549,102266125508775),(1550,8781690615065019236521),(1551,34156102471260893316792361),(1552,14021128846211247677481),(1553,1121528812863561912),(1554,195720318345284),(1555,855786745685754026),(1556,196271215050812),(1557,7600842277073078861864),(1558,1603350193733214249),(1559,118479416146543790858043398),(1560,9003002015350158237851),(1561,98966449619093),(1562,9187577526534184140948),(1563,990912328639266975),(1564,12101392913613734617113),(1565,1139515171880190122),(1566,1099007515788984483),(1567,1099007515789025443),(1568,93696436758871651297673241),(1569,128106796474565),(1570,15975132599651529965590),(1571,12175256455500821782597),(1572,76775977100566077822804142),(1573,9002929943461462687892),(1574,8781690634858376290470),(1575,13624737989),(1576,948337031979757441085478518840),(1577,117572721930475793989894150),(1578,9002929945110931480740),(1579,1720444884228071515),(1580,10403119255),(1581,104466222547103),(1582,1878059875398467634),(1583,752757008528485587979675664392),(1584,1720444884228071486),(1585,2072757),(1586,2072764),(1587,1062978718233223331),(1588,1720444884227678255),(1589,202317723713553),(1590,1062978720179380399),(1591,1607854893543809118),(1592,8855428066059553931424),(1593,136905372663977),(1594,1058467972988494019),(1595,16980582635),(1596,13624737991),(1597,136905574195401),(1598,855784545857093782),(1599,1148547113099509926),(1600,1067454278904684692),(1601,855787295105851541),(1602,1085494518957334697),(1603,851282594758877330),(1604,995399983804268701),(1605,1085488470972506272),(1606,130305551278274),(1607,210015244632155),(1608,846777897163571353),(1609,5111756551216446610158013136617644),(1610,17114652847),(1611,8781695141208057569449),(1612,1630365194897940554),(1613,132506051117257),(1614,1139544862318362811),(1615,130306960498860),(1616,1878060973500547109),(1617,131405465313438),(1618,1085498917607686291),(1619,1085498367919587497),(1620,990910679371653273),(1621,1099002567986733237),(1622,65288783480752204265234568),(1623,57430913249739798144680103),(1624,572011034853228594),(1625,4685914397517648683061),(1626,15347970323293260890137),(1627,29621708125840470060711961),(1628,32644797429122588677054489),(1629,130307363242181),(1630,108314982973596),(1631,32644797429120389653872681),(1632,124808261599429),(1633,495455339551465540),(1634,990912328102273171),(1635,195721459228708),(1636,124809335472276),(1637,8080520683831013228691),(1638,16980476124),(1639,2072812),(1640,139104932954332),(1641,1720444884026318895),(1642,1720444884227645487),(1643,1099002568590778546),(1644,14094852773211955413023),(1645,5152326321881675633144491138203818),(1646,1540300898462031945),(1647,828761847977156744),(1648,9003029036947318595739),(1649,940942033257674580739329335403),(1651,878300893853974677),(1652,1121517267588448402),(1653,14093884488297558556734),(1654,188572821504050),(1655,1148518522240180390),(1656,113263121064099),(1657,113263322398919),(1658,11437233557519181594646),(1659,17114710203),(1660,7010591510958326489251),(1661,8781713157805590405283),(1662,94569476980901),(1664,1148518522441580710),(1665,13245014476742516326422),(1666,13245014476742717653014),(1667,1711436585125765173),(1668,9002826357370692862105),(1669,8781690634858308944030),(1670,1035941175671111782),(1671,9002929941811993804948),(1672,1135020367473262716),(1673,8855513644349823500479),(1674,1121500773437669529),(1675,140203504623791),(1676,102265051635863),(1677,1080966173539803194),(1678,1711499815500619836),(1679,76776087785508279439130748),(1680,594280738954618916048625680437),(1681,8117553796212875280533),(1682,1612358492768493641),(1683,1121500773102272678),(1684,76171477274750968008794180),(1685,14094852773211150008351),(1686,1630414673927848043),(1687,4686036005155968368732),(1688,38387453497865138430525490),(1689,314470019054511214022663528498),(1690,855784546461147305),(1691,8855247873140889280564),(1692,11437553315291882373142),(1693,8892393607402762928297),(1694,9372063014105919160488),(1695,1148544913472209071),(1696,107212988154007),(1697,9187550532427431878822),(1698,8670956118424228823199),(1699,7637866384454172639403),(1700,119860459299015),(1701,16711876777),(1702,860289794953273506),(1703,8892402629995650449564),(1704,71335294344902343740719266),(1705,7600896323567142273179),(1706,210563859537958),(1707,1810604),(1708,9003002015350695411860),(1709,1076460377775333538),(1710,1099008615300833428),(1711,77076621914775524683792534),(1712,103915929772194),(1713,1085494517682479270),(1714,74055377407511161772409019),(1715,7010609527555859259555),(1716,139101912670395),(1717,13691756731),(1718,140203236245679),(1719,17114734755),(1720,1058459173606678686),(1721,73751411801025943633731747),(1722,132507057873117),(1723,2039989),(1724,71032583247640519694049452),(1725,8670969634721742938284),(1726,13691756725),(1727,8523224525002509721750),(1728,1080961228892078247),(1729,1098993769343295636),(1730,127008827957394),(1731,1040435979809628329),(1732,1085498917339250839),(1733,1076489519061254295),(1734,113262516953269),(1735,131406606360739),(1736,1144027566728003710),(1737,9002835366219147919508),(1738,559607537227072307414397386898),(1739,574474002033256276653447127206),(1740,846779546565230746),(1741,1040432131183288470),(1742,7010591510957521100953),(1743,1098997070428667997),(1745,140203907334319),(1746,37782916638932699019886618),(1747,6936804533563641110676),(1748,1053963273782206618),(1749,828762948562706592),(1750,118761014730912),(1751,13208350698567593484329),(1752,2974055),(1753,1135019818724311220),(1754,842270998262964375),(1755,3456755715068729765043245875887660757487321092),(1756,132506051109065),(1757,28110846084789156983209988),(1758,837753097467387927),(1759,67405731997299143102152851),(1760,76776087785534663959494724),(1761,1099005316765728931),(1762,1085498367919390895),(1763,8855256880340144021558),(1764,604185167291603407355006894238),(1765,37782916665954296918351913),(1766,103366241173657),(1767,846777897163571364),(1768,11585118262331840045082),(1769,73753145984136000673587359),(1770,837756402512601234),(1771,9002929942911706751125),(1772,93701048998901009083236414),(1773,1062978719843868847),(1774,990910679237517497),(1775,138554573144173),(1776,68311208692247067823997091),(1777,9187577547977211379903),(1778,102265185853589),(1779,102816351060133),(1780,1085488470972506271),(1781,8892380094404589273257),(1782,120410684907682),(1783,9408830389920309264546),(1784,990912328639307978),(1785,584364524697841972512619298978),(1786,8707921672961711890605),(1787,8892402629996657189040),(1788,128106930692293),(1789,8707723493685574607012),(1790,9187564044324349452482),(1791,76775275615316892424151108),(1792,9187577530382676279444),(1793,1148550411970019503),(1794,16980476123),(1795,1135006070465699877),(1796,8191340772507579359426),(1797,1049460773733605573),(1798,9297996782744386895935),(1800,122608030015637),(1801,1085497268072218799),(1802,8781713157804248031390),(1803,6936804533563976687785),(1804,9150512908747482054802),(1806,94905288791508336031121434),(1807,4949487369657439687763443477684410)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474094,get4 s2474094 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474094 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181e36481db0c31 0x27942ae8c19111d 0x2cf46fc86070abb 0x1064231871b0b6a) (w 0x1572303c5190e06 0x106470486250e36 0x2cec60489e68abb 0x15742cd8bd90c4a)) (q (w 0x1c1c28c845b0c0e 0x377c0c784190472 0x194211cc50b0daa 0x304a22dc6c5044a) (w 0x20228cc0850d9e 0x23046c8455d9c2a 0x546888d0d002e 0x148c38380b28c0f))) (q (q (w 0x1bc381845a8c63 0x56409a8dc91aa6 0x118422f84850b96 0x27fc70485690ad6) (w 0x186222dc57b0b5a 0x178c360865104f6 0x230400a8e189183 0x8e445c85ab1bf2)) (q (w 0x193c13f86549173 0x116c45c8ab69183 0x1e6211cc6d50472 0x38242b5846108be) (w 0x8e62bd82390b5e 0x8e222dc33305e1 0x10211cce050a16 0x29344fe40a7814e)))) (q (q (q (w 0x342c5df88e88dab 0x22e6159899c8f33 0x320a0d5c7b90355 0x2afc4cb47b98286) (w 0x10d45694a919326 0x2e4e09c8b929687 0xd6c1ac826b043d 0xd6e57b895a843f)) (q (w 0x19446518d950d9d 0x2f662458df08d9f 0x2f642d785190ad5 0x302612b83ac8a33) (w 0x306615d832105d9 0x982367cd710d9d 0x122c2044295852a 0x56437485ce8813))) (q (q (w 0x320e2d78a7d1826 0x2622672c0ad0081 0x373a67fc9ab030e 0x1b62688cd7d0666) (w 0x14fc6544d958cba 0xc2407a83109b43 0x372606f806281eb 0x2c5468782bf1101)) (q (w 0x37c60c78b86962b 0x25fa6e5c6651b95 0x21c6f24d219a42 0x142c6918da90922) (w 0xed458489f89c0b 0x25f40e386910632 0x26244c2896712a2 0xc545844e0f830e))))) (q (q (q (q (w 0x38340e3869113f2 0x27844bc898d133e 0x2c265a089af13a6 0x2d045848e0f1a41) (w 0x244c04086069613 0x37c4702851917b2 0x314285857b0852 0x8e4389853d0ee6)) (q (w 0x263c6e589a08a33 0x26c44f489e312f6 0x4b42e9817b1612 0x106422f862d0a32) (w 0x8e429e857b1be2 0x14666278d2288bf 0x1dcc2bd850b08be 0x117e11c87130a7a))) (q (q (w 0x142c22f86270a31 0x1c4c29e87730af6 0x78c184445f8472 0x117c310851883c7) (w 0x142c2bd853d0ee6 0x181a22fc2390e26 0x1466040808300fe 0x181e2858d230a45)) (q (w 0x117c38885850e79 0x1ab45dd42398472 0x2c266f0801688bf 0x1c3a570cae11755) (w 0xddc1b782e90aca 0x5c0ef822d1612 0x170a174c2bd0bce 0x8ac11385190b5a)))) (q (q (q (w 0x10a41cb806f06de 0x32c28582bd0c5e 0x89c4404565818a 0x10a41cb806f06de) (w 0x148c06280cb057a 0x822691c71b0a16 0x74c14d836f05ca 0xaf40d78017045a)) (q (w 0x382461b85ab1102 0x348c6278635009e 0x148c0628ca90aca 0x279a172c71b0a16) (w 0x842cd85ad1596 0x8ac113887d0b86 0x10a41cb806f06de 0x31406582bd0832))) (q (q (w 0x159638d850b0a46 0x179c0d781d71611 0x16ac654c881057a 0x313c31b8e09186e) (w 0x142c29180c50aca 0x8e41cc82e50e36 0x16ac1744565831e 0x313c7048c371102)) (q (w 0x63c17285650c3a 0x148c06282390732 0x116a172c71b0a16 0x331431a8881035e) (w 0x118428b82bd189e 0xba638d823905ca 0x5a1cccca90c6d 0xbca2b2c5ab1c26)))))) (q (q (q (q (q (w 0x187c2b281b5071a 0xaf42d582e90732 0x313c61b8cc50e36 0x382421584ab00da) (w 0xb9423082390a2e 0xe346e642e58a16 0x35dc17242e9857a 0xe5c3d0828085cb)) (q (w 0xb94258851b0b0e 0x8e40c782bd0e36 0xb9611983768503 0x1bc1ccc38f1acd) (w 0x278434789e88acb 0x32a670389788f43 0x21fa113c2270331 0x2b2e010887d1596))) (q (q (w 0x179c58481df002d 0x1e62584c2c903bf 0x22042f380170d92 0x118e23185b51bf2) (w 0x10642e1859b1595 0x18dc21485648f33 0x15961648da90232 0x1862565cb1d1a39)) (q (w 0x2b2a58ec4dd09c2 0xdbc14383790d16 0x5c0ef822d040a 0x1c5c4f38dc1163a) (w 0x75c2f382c90e1e 0x15943128e090b36 0x47c09084630f32 0x8e40c784191b52)))) (q (q (q (w 0x35c53742058a16 0xaac0d38315008e 0x262c4bb89bb12c2 0xfcc07c4463933a) (w 0x1474072846301fa 0x2bc40de8b6d0a2a 0x331404a8b1d0e1e 0x179c1648c4f186e)) (q (w 0xb240ef86b509ba 0x2204215806d0376 0xa0430f8cc5031e 0x18747048c4f186e) (w 0x3962858239040a 0x220207cc18f15f5 0x147431840fd8996 0x4846df870f02ce))) (q (q (w 0x118407e88810596 0x31b42f1850b0c6e 0x220207ec0e50472 0x189462781bb998a) (w 0x27f207ec23901fa 0x142c11c8d790736 0x187430f8b00840b 0x5c08f837688c7)) (q (w 0x118c07e82c90466 0x63c0728b9718da 0x46403740e58472 0x3f62b4856b094a) (w 0x6ea231c3930e85 0x142c11c85c3166a 0x276457089e48a2b 0x15961bc84190a3b))))) (q (q (q (q (w 0x1d221ccc39901f9 0x63c1cc4631939e 0x8e428a82c90a16 0x14761bc851c8733) (w 0x5a2b2c0e50ac9 0x8b61b7822d0b56 0x1454164818f0aca 0x8e41cc8b35186e)) (q (w 0x118c11c43998a16 0x74c14343998732 0xa1e164888083a7 0x35e4115838f06de) (w 0x142c11c818f0996 0xbc6df44638732 0x14562db82cb0242 0xb922b2c1670165))) (q (q (w 0xd9432a42e58592 0xb2c44047998ade 0xd840408cda93fb 0x15946df4acb8596) (w 0x8c403781431102 0x102456583770456 0x15963cc856705ca 0x8ac03781791915)) (q (w 0x6ec252856706e6 0x118c1cc8239031e 0x2b86072863508c2 0x3642580c2c91645) (w 0x117e22f8bbb118e 0x2b846f584a50375 0xe6411c818f1602 0x8ac1c8806e918f)))) (q (q (q (w 0x1e642b389fd06ee 0x2b7a570c799094a 0x6ec56fc70b0ace 0xb92570cae11647) (w 0x2b825ddcc670ace 0xe642318bbb0a16 0x231e463818f0472 0x2eec2b389fd06e1)) (q (w 0xe640c7823908c6 0xe642318bbb0376 0x22020ddc18f0472 0x12945dd85650a2a) (w 0x231c0dd8b230f32 0x8e40c784631776 0x3961cc80e50a16 0xc540fa82891145))) (q (q (w 0x1a2c1888885038e 0x21fc22f87490e16 0x37f4036806b031e 0x142c704859b186e) (w 0x20c04080410086 0x21443bb884714c6 0xa0443c81a714ae 0x211430d88670832)) (q (w 0x189c6278cc50c52 0x23240ddc0e50472 0xe660c782391602 0xdc431082cb0a31) (w 0x195222fc567189e 0x178c389846399c2 0x117c662856f0a32 0x8e458080e50a16))))))) (q (q (q (q (q (q (w 0x211222fc399031e 0x2af43168ac50782 0xd242b38c4f06e2 0x1d5201ac837006a) (w 0x118c385836f0c96 0x220c38980350ade 0x1454433802110f2 0x142c140845f01f2)) (q (w 0x63c11c8b0101ca 0x1c443a240358732 0xf066248c4e8733 0x20c1158ac115da) (w 0x132c2b48d790102 0x63c5808399006a 0xd6072850b0472 0xd9432986ad0375))) (q (q (w 0x8e43138c4f0ade 0x6ee01a80e50a16 0x1c4c3108acb0e1d 0x142c26c8adf189e) (w 0x63c11c8bbb01ca 0x118e2f1851888bf 0x142c22f8cc50f32 0x117e0c782391776)) (q (w 0x175c3328c290be5 0x145443380211106 0xde420c845f01f2 0x8e45dd81bb006a) (w 0x3e60728cd1031e 0x2041e084630ca1 0x6ee2528dfd0916 0x6ec2f581df0d9d)))) (q (q (q (w 0x12946fe848b0472 0x47c1b2825b0eae 0x15ac6bc8205144a 0xd407c84cb0ad2) (w 0x3942858239031e 0x90448a8884806b 0x21f443f8867108a 0x186c3148cc50bda)) (q (w 0xdbc0cb870e81f3 0x166c38980f90592 0x21b412240f9966a 0x286c424887b1122) (w 0x197428c8b550c42 0x220c010887f0d1e 0x153c43e880b106e 0x65e59a8cc50832))) (q (q (w 0x3e40cb82c90459 0x3e65c38b35186e 0x170c07e82c91acd 0x8e40c7839901f2) (w 0x3e601a80e50a16 0x2f9c066853d0a45 0x2a2c0f440cd8e26 0x46466280cc832f)) (q (w 0x142c0728b350ade 0x33601a82390502 0x34720ddc7131b85 0x65407a81531142) (w 0x1c4c291819711ae 0x38246ef84610c5a 0xe6c12d8dfd0112 0x129424883650376))))) (q (q (q (q (w 0x15ac2e180fd144a 0xde406684cb0ad2 0x63c20c803501f2 0x142c11c83490502) (w 0x230400c403581ca 0x3362888c370812 0x279a072c20707ed 0x1ba07ac4191a52)) (q (w 0x3e6111827f07c2 0x3f607c851d06dd 0x103420780cd01e9 0x35ac13040f5806a) (w 0x1bc0db8223052e 0x6407a84230c56 0x30dc08c801f0b56 0xd420685110ade))) (q (q (w 0x134c27086f481eb 0x109c150806e832b 0xa6c07e4197832a 0x106431a81970032) (w 0x6207ec2bd031e 0xdbc111824d032a 0x3f4211806f072e 0x4640c780f5057a)) (q (w 0x15bc61b840f019a 0x3d601a840d0a22 0xdbc16181931639 0x3f600c8195049a) (w 0x3f414b80f904c1 0x7c0db8cbd081e 0x65412b8cbc8327 0x63c6b58192832f)))) (q (q (q (w 0x30dc2b781190c3e 0x3d401a8511081a 0x6dc2558dc4836f 0x64c0cb80190d6e) (w 0x15bc61b8119031e 0x187c01a840d0a22 0x3f411b419381ea 0x9cc07c40fd803e)) (q (w 0xe34207836f01fa 0x3d430f8193057a 0x15bc08c8c37031e 0x103420780cd0a22) (w 0x69c4bb40f5806a 0x3f6111829481f3 0xa7c2d5801901ca 0x277c6378b2a81cb))) (q (q (w 0x63c072419393b2 0x109c03784250c6e 0x3d42138d6b0232 0x1034288856f186e) (w 0x1d0c072c5ad006a 0x64a072c0e50726 0x3d64ec89df0cb6 0x16ac1fd829d0031)) (q (w 0x2ebc09a8c37190e 0x1034288856f003a 0x3960c7803501ca 0x166c20c80f513cd) (w 0x103420780cd01ca 0x276a072c5ad006a 0x3942b440f58bb2 0x39601a840d0a22)))))) (q (q (q (q (q (w 0xfea0c9c2a30329 0x746744197853a 0x35ac07e806e836f 0xdbc13983f681fb) (w 0x2cac60589728377 0x77c595898683bf 0x15bc08c81b683bf 0xd4288840d01ca)) (q (w 0x16ac2d78018836f 0x2ebc38f8b9283d3 0x74389856f1c3e 0x3940c7840d0a22) (w 0xd4206840f019a 0x14f42e640e5836e 0x10340728568831f 0xd62bd80350a22))) (q (q (w 0x1952072cd6b06e5 0x47c2b841b784a2 0x2762102c5110032 0x20a103c9d115ca) (w 0x1a6c3f4422d890e 0x1e243eb82908473 0x9162bd851e8483 0x2faa12bc3c5032d)) (q (w 0x5453642818d62 0x173c23285cc8523 0xe3c5b68226852b 0xa5e5398b7a844f) (w 0x161a1b2c5870529 0xe5e09084cb1056 0x1d2a1ccc5870a4d 0xb2c665439b909a)))) (q (q (q (w 0xf5c1ea80168783 0x102635c86f487c3 0x288a207c4351379 0x8b46f7445f8b6a) (w 0x11862c38a7c845b 0x2202231c2c31b31 0x1c3428883750466 0xa1a232ccc50ade)) (q (w 0x192424683750782 0x118a143cd6b08ca 0x16a43a744659ad6 0x115424d84ec8957) (w 0xab41ab445388a6 0x20a4229435786fe 0x32c1cc4453869e 0x17842fe43998a16))) (q (q (w 0x10606e804089db 0x2dca28ec8651139 0xd3414b4565818a 0x34b42b442979132) (w 0x21845398ab10ae6 0x159e0d38cc6869b 0x29022f6c59b1b71 0x2a3c623464982f6)) (q (w 0x127c12481330986 0x331c5d58acf145e 0x29cc44d884b1a5e 0x1b3e3a4889910c2) (w 0xd2127c24f19f9 0x9123a1c419161e 0x12da122c50b0a76 0x1d1633a84850afa))))) (q (q (q (q (w 0xd923ccc22b00dd 0x2ff21b2c06f02f2 0xd9627d83650cee 0x2d823f4c4a30be5) (w 0x2292405c1c50d4e 0xd43a248298bd2 0x4643cc47458cea 0x353a3ccc37106de)) (q (w 0x546154837971e 0x2dcc6098dd4908b 0x1c6c53e8c750aca 0xe661cc806e8acb) (w 0x35ea143c119050d 0xf54148484d8b0e 0x10e42fe486787ae 0x1c6c12248798d4a))) (q (q (w 0xe5a450c0350c6a 0x7a44fe43978596 0xd945dd8799053a 0x1d3434583af0dea) (w 0x13ec3a28d6b0e92 0x7a402889ac83d3 0xb245e341e98e9a 0xa0414847998bd6)) (q (w 0x9145ec85af0e06 0x142c01a857b1b72 0x1f8416e48a38c6a 0x7a4290889b016a) (w 0xdfc156853b0af6 0x142c2f688a3135a 0x18d4450898b034e 0x7a64f2803512ee)))) (q (q (q (w 0x36bc45384c700f9 0x244442a8899040e 0x1f64ec89d11286 0x1b3c3a48b05040d) (w 0x276434d894311b6 0x2fdc03e420793a2 0x175c1a4834d10aa 0x166c4e889d90d36)) (q (w 0x81a03ec54f040e 0x27940f485ed8bda 0x9120f4c6350a9e 0x29d40f442458e2e) (w 0x19d42c3828683d3 0xa1e0f48677171e 0x25dc143850b00f9 0x166c1b2407d93ca))) (q (q (w 0xebc628891a850f 0xffc1fd899d0626 0xd964d683a115b6 0xd944c5837f1971) (w 0x5e4645854912c2 0x26b44bb89d10b0e 0x19dc5c78675050e 0x1b8c37686590c6a)) (q (w 0x17b403e89e503d2 0x1f631a854f13ca 0x327408c87050ad5 0x9142858a76850f) (w 0x19cc31a859b050e 0x7a433f885f0006 0xea43a0428780fa 0x212c589898b0e32)))))))) (q (q (q (q (q (q (q (w 0x1a6c14387491136 0x19fc33e89d910be 0x7a432c807d0ce6 0x98203ec9d112ee) (w 0xe54150822b0366 0x2094140820483d3 0xffa140c5e9091a 0xd9619f828782f6)) (q (w 0x6b60d6822904c1 0x8946ac87030ca1 0x48c6528ba31bca 0x15ec3de8c751906) (w 0x896285806900da 0x209400b86b11c29 0xdc3af42618bd6 0x6cc15e8d10872b))) (q (q (w 0x21044da43a980da 0x1a6c3508939120e 0x166c330834d1412 0xd3653988490a16) (w 0x8ac1e081ad1101 0x7a633b81e8835b 0x21320d6c38f0359 0x19dc11243c183d2)) (q (w 0x1f42cd83c1044b 0x382424283988783 0xf042c38c750ad2 0x166c03e862b0e36) (w 0xa040d643998a16 0x166c42686770542 0x8962cd8224835b 0x9841d786591b49)))) (q (q (q (w 0x1ac414d822f03a6 0x44c08b82911102 0x40c242848b00de 0x161c2308c750ad2) (w 0x6b44d682ad044a 0x1f428583991316 0x1e4a089c9e50b36 0x27944dd834d10aa)) (q (w 0xda0d6c9d10d36 0x27620e9c94113de 0x1f43158113035a 0x6b627c87448227) (w 0xa941998d7d07ed 0x8240ec8c0e844b 0x20dc027825b09ea 0x5e40bb817b00de))) (q (q (w 0x18ac0d683fd07ee 0x3592117c327054a 0x986285851f1ad6 0xfec2e38179106d) (w 0xebc13082a51ad6 0x15ec3a4874d0d16 0x313c4668b8e84c3 0x10d45e14281806a)) (q (w 0x23421a8454869b 0xa846fb43998126 0x32c5c7806f0aca 0x142c38d851f16e6) (w 0x219c10143c18af6 0x33c510899d0586 0x2c0c3d6842f0a6e 0xa04130889b1036))))) (q (q (q (q (w 0x175c219894311b6 0x142c5ec81ad0226 0x26ec4e884350af6 0x2672101c07d0c56) (w 0x246c34583af045e 0xc3a117c7490e9a 0x4ac1898763075e 0x28843ef899d16fe)) (q (w 0x262c39a86ff019e 0xf0455f842f0a6e 0x1e2c0de868b179e 0x1fec3a18ad90f5a) (w 0x1f8440d8b0314e6 0x8bc44d88991096 0x6b421a8203135a 0x10cc4a188db0a9e))) (q (q (w 0x44c4f289d10bae 0x1f603e862b1376 0x27920d6c2c519f1 0x153c089807d040e) (w 0x6cc104407d94ea 0xf141fd41138666 0x28ac42342039ad6 0x8be29f8aee840f)) (q (w 0x15b2111c22306dd 0xdc2130c56915e6 0x5a4608428184fa 0x10ce16483748783) (w 0x2f203ec07d13cd 0xf0c18744618142 0x1f455b4565864e 0x17b644b884c8b8f)))) (q (q (q (w 0x2fca33fc1210105 0x6440f546cf97ba 0x300c2e3471984f6 0x1d8e6198da88e8b) (w 0x1dcc1228b3f1c09 0x15fc3a287170a76 0x1f603e862f0b8e 0x91638b8b3f144d)) (q (w 0x3322e3c5111051 0x202066c5e9091a 0xff21edc3db0f32 0x5e42e74745867e) (w 0x1aec1ef8754904b 0x20a60d3892087bf 0x20de49c83991261 0x2cf2420c45f0521))) (q (q (w 0x32fa426c7571b46 0x2102433c2b306fe 0x1f4420c3d307a2 0x17b2426c07d109a) (w 0x5846f245ed8916 0x3792440ca7d16e6 0x4d46a948a182b2 0x228e2b585cf02b2)) (q (w 0xe5e1ee839700fd 0x1ef429d8de50a41 0xfd2452c50b0af6 0x5843ad48a7853e) (w 0x23261998c4a918f 0x233619981af05d5 0x235e0ad816501fd 0x382c14a81591149)))))) (q (q (q (q (q (w 0x2134317857b0f7a 0x18be2458896852b 0x15a2426c5df1761 0x1b2a44bc5871a8a) (w 0x3062365c087010a 0x127c3f448a58366 0xf441e982908fd3 0x35c18c8302920f)) (q (w 0x24e618a898a922b 0x142c2c28717169d 0x63c45085228b0b 0x15ec3de87130a7a) (w 0x29cc67148a18a16 0x151445849fd9092 0xa52458c0c9067a 0x19943b742959142))) (q (q (w 0x15f444b82609143 0x986035806d090a 0x142c2bd853d0a3d 0x273c34689dc912f) (w 0x288e33288669443 0x27a2512c4b50d11 0x138a513c9e10d22 0xc6c4a94445888a)) (q (w 0xd0c39444e3862a 0x63432a4a418a96 0x141456b48c19182 0x29de254868494db) (w 0x87a1adc35b132d 0x72c2ff409f813e 0x1a4c4f945ff8d3e 0x1a7e12f8c9e8d27)))) (q (q (q (w 0x311a53ec15917a1 0x2246a34a8f892e 0x2b163898c7a957b 0x2ef244bc713112d) (w 0x179c5784acb8bd6 0x2b6e1568e1c95af 0x288228ac5150995 0xa7c0894a218bf6)) (q (w 0xf6e36283da8227 0x2ee2570c71b1bad 0xb3402f4aef82d2 0x89e164822680bf) (w 0x9020ddc3c50375 0x14f40f842418122 0x2bc638d8b1483e3 0x2232579ca0916b5))) (q (q (w 0x3646db488d9412 0x3522587c30101b6 0x9f432b8ddb0952 0x5a455986191a16) (w 0x16b42f185b10eaa 0x288235ec6bd0ea6 0x1c440074a218da2 0xa5e32e8296801f)) (q (w 0x21ea58ac8650f1d 0x21ee00a8019002e 0x15361a1854d1845 0x38258ec34116cd) (w 0x349c5a04b23858e 0x21043ab42a98552 0x2cf44838da29083 0x2f5222fc84108be))))) (q (q (q (q (w 0x152c65648418566 0x2cf65c786f48a97 0x335a5a7cdc7133d 0x123432b4b558bd2) (w 0x1b1411883db0bd2 0xe5c246820487b7 0x47c17280850b6e 0xb2c090802e840b)) (q (w 0xf74102402f87b6 0xe5e21b84ec840b 0x8da1edc2c30611 0x158c1b943dd9056) (w 0x158e662887e89db 0x16de2458ded0add 0x30f2276c4ed1be9 0x19844c3482b8592))) (q (q (w 0xa06140837490ff 0x84614d81d90421 0x234c485893d1419 0x1ac034868891a7) (w 0x263c69b898c9217 0x2d3c4cb493d930a 0x144af4b5b9342 0x36c431e495b92b6)) (q (w 0x2db6027821296cf 0x152e1a1817b0a95 0x6e25b9c6290e41 0x20243a64ba384ba) (w 0x2eae1558bd29013 0x17425d7c5df0c7d 0x256c4b14bb182b6 0x2ee6139836e92b7)))) (q (q (q (w 0x22f25ddcd6b07f1 0x137c30a48bd886a 0x135c30844df8c26 0x328c3084bbd89b6) (w 0x8ac2764bc38c2a 0x35a442f858b1402 0xa0c36644ed8b12 0x18522c5c6150c22)) (q (w 0x1d2a42fc043008a 0x196c2ec863d0a3a 0x28a4309451d8d1e 0x217a514cbc31566) (w 0x105a559c5110a26 0x135c56b44418882 0x1c445d044d789b6 0x8ac33b86509743))) (q (q (w 0x9ec13f8612978f 0x9e413a861297a3 0xf761ee837684eb 0x2efa19ec33d0ef9) (w 0x7c00b84430d92 0x185c2f186cc977f 0x114021808110be 0x2f56360865697a7)) (q (w 0x2f0e5de84111785 0x325a5f5c7110e41 0x340c5694bf38d82 0x10d40e3831901ae) (w 0xf3c1958bd695a7 0x10d437d8ac897af 0x20140084c1195a6 0x15ec29e85ad170e))))))) (q (q (q (q (q (q (w 0x2e1e2da8ab8900b 0x304e6278cbb0cad 0x181a60ccc4f0ca6 0x19fa611c51f189e) (w 0x122c2f685710bd2 0x16d628585b50d86 0x1c3a2f6c2c91b85 0x3c340467f8bca)) (q (w 0x19844f2400f806a 0x8b41484c2b93b2 0x75c3638c4c845b 0x34fa116c22d177e) (w 0x541164bbf87a2 0x1d4c3ab860502c2 0x15ac5df8637170e 0x20142d6850b0ad2))) (q (q (w 0x8b62d68b330af6 0x22040b087031451 0x2ef2302c50b0ad6 0x15a444086050e06) (w 0x15a462787570a16 0x16b4603850b0af6 0x30241fe422d845a 0x2d0c4b9460587f2)) (q (w 0x1bca440c9cd136e 0x28a6150821304ba 0x832599c0c905d5 0x6cc1094b43809e) (w 0x1b2c46342a18542 0x19745b38a308d97 0x277a32ec5df0d1a 0x27444f2865d08be)))) (q (q (q (w 0x8b440289bb13b2 0x15ec2b4846d0b0a 0x1d6a116c50b0b5a 0x16d232ec6c507a2) (w 0x16d6361848b146a 0xa423adc0851145 0x201401785b5040a 0x1b144724205845a)) (q (w 0x15ec4ff88050522 0xa9c3ad822d0a16 0x814130857b13fe 0x117c2d6822d0a16) (w 0x18941054205900a 0x98621e8416845b 0x347222fc7d51021 0x2e922dac63d145a))) (q (q (w 0x23546f2475b867e 0x1ef429d8521180e 0x142c2d6857b040a 0x124427885c88fab) (w 0x16b429d85690faa 0x1246102850b0af6 0x2384344848d0ab9 0x33ba2aec06b00d2)) (q (w 0xbc09147d583b2 0x1c6c684402f810a 0x2042f5855c8247 0xbe04286c5005e) (w 0x14ec70c81590b99 0x27fc63a802f100a 0x8142c2850b0af6 0xbe24885ad0f7a))))) (q (q (q (q (w 0x145408e865d1aa5 0x1ef44ff802f022e 0x124428585ad0af6 0x24945028920805f) (w 0xbc2d68db8822f 0x2b344b0402f840a 0x97c09f83ac823b 0xfdc1fe8d6b1afa)) (q (w 0xeb62218618840b 0x22ba248c39713ed 0x7ea28ac7030bce 0x6440f2455d838e) (w 0x16b63cb85348b0b 0x21f20b9c1730e89 0x197600c8015002e 0x1bc23a2c215175d))) (q (q (w 0x912402c67711ee 0x1a3c64c42458afe 0x228e253806e90fb 0x3154065825d00dd) (w 0x1742463c2bd05de 0x17da472c4d509c2 0x23de0cd88c10baa 0x20cc3c085090fbd)) (q (w 0x2b3c3f482cf070e 0x250453985d91562 0x27fe4248cc70342 0x28b66be8da700dd) (w 0x119a03ec02f00f9 0x26c4ec4acd8876 0x105a5b3c9df13a2 0x27a25c3c70b0e1a)))) (q (q (q (w 0x69c49d8a9b129a 0x7e407482da974b 0x280c3bb87e719ea 0x2efe155884710a2) (w 0x19ee3a0867b0b25 0x2752333c6670cd1 0x26fc52180471032 0x107c5db4669954a)) (q (w 0x19944df8c0b0bea 0x27544f48be1070a 0x24644718ba5129a 0x24ec38981a71296) (w 0x4bc389866913c6 0x69c16b82db016e 0x1f0c425897b068e 0xaac17b82cd0fc2))) (q (q (w 0x1ba097c965062e 0x2f044cf43479c2e 0x206630d83508cd3 0x1dca471c2bf1b85) (w 0x10845d9494d8a7a 0x1cbc4f78c0a8843 0x158e066856293df 0x12c420681b700dd)) (q (w 0x51e34f81470bd2 0x18f20dbc5471639 0x1852258c4730d3a 0x1c4c53c4aa59ab6) (w 0x2ece27d8466974b 0x22ca27bc4f71219 0x14042b048b38c4e 0x22ce2a388b2921b)))))) (q (q (q (q (q (w 0x290c68685d715a5 0x21dc562887b0a7a 0x4b449582ab17ce 0x33d25dbc713108a) (w 0xaac06b8c110fe2 0x29aa5e0c1c7062a 0xd444934a6b8c52 0x5401f8a6b176e)) (q (w 0x301e6078019002e 0x21dc56986ff1591 0x1eb442d879717ce 0x34342eb81c7086a) (w 0x2064603862710f6 0x4b44958bb7124e 0x5401f8a6b108a 0x21ee6078019002e))) (q (q (w 0x29ae56482ab19d9 0x14665e98beb0a31 0x2ede19583cf061d 0x31fc49b890d0cb9) (w 0x21ec0108c0f005e 0x6400b8015008a 0x167c49940458556 0x34145b049338a02)) (q (w 0x24de5f08d0d038e 0x227e012859f113d 0x20f444b82fd001d 0x21dc06b8937113e) (w 0xcac1a188451256 0x249c189871d0682 0x8455687ff1586 0x5c00a801910f6)))) (q (q (q (w 0x21ec28c8d910a7a 0x14f400b80150032 0x14663898720801f 0x18cc38ec3410021) (w 0x19723ffc51910f6 0x24ec44187131472 0x71c43b8bbf1536 0x69c495854b062a)) (q (w 0x1ffc0db884517ae 0x21ec010803f00c6 0x249c00b80150032 0x2212010cd0d155a) (w 0x188c4228045176e 0x2ab449385190042 0x303c00a853d001e 0x3e0318019002e))) (q (q (w 0x91c00ac0a50fc9 0x140408580d1016e 0x284433d4017855a 0x8600782908033) (w 0x180a00cc01916dd 0xfe55386a5098e 0x1165f884130c29 0x147a031c0cb1401)) (q (w 0x16545a840a58966 0xcdc39442918e82 0x131e64789a08827 0x87a11cc59f0471) (w 0xcfc549410b8216 0x1d24138874c8b2b 0x2e7c25e802484e3 0x246c2968bf4897b))))) (q (q (q (q (w 0x262296ca631406 0x178c3e84603849a 0x148438285288cbb 0x30bc25589f28a43) (w 0x1adc35a80208957 0x19ee30f865c8a53 0x15243ad46b783ba 0x35146a4470582f6)) (q (w 0x35ac1e383fa8e83 0x352455987408eb7 0x1d6c11a47418bc6 0x178c64247d1810a) (w 0x5c40eb87d08fcb 0x19dc5bc85e30c26 0x1bc45c787e50042 0x187c35586f709ea))) (q (q (w 0x195c3a0803882e3 0x75c33b86ab0bc6 0x1f9401081710cf6 0x1bc45bc86f709ea) (w 0x1bba0b8c61f0d56 0x5c233dc67509f2 0x14344744171854a 0x116c29381af0a1e)) (q (w 0x28943448c930966 0xccc64085e30e36 0x310c29347418c3e 0x164c45b870d0c32) (w 0x32042f1871b0cf2 0x149c28683ac8fa3 0x1f4451286890966 0x1c6c04486c103b6)))) (q (q (q (w 0x187c1998c810bc6 0x6bc03f43ad8c4a 0x23ec386850d08b6 0x12cc35f85270042) (w 0x1c6c51286890e82 0x187c1998c810bc6 0xfd21d6cc03075a 0x328c0b7814902c2)) (q (w 0x304c30a86bf03fe 0x63429384250816 0x231c38682c11072 0x164c45b82eb119a) (w 0x1c6c50089450cf2 0xeb41998c810bc6 0x1a243558c928293 0x5be1998c811192))) (q (q (w 0x143422d81af10bd 0x7fe38d870d0a1e 0x1a7c22dc4b30a4d 0x1c6c19982ef1192) (w 0x5246ae816e8c2b 0x1c6c1d681ff17e6 0x13c10741498bc6 0x324c20b82610c1e)) (q (w 0x2fcc386806d0952 0x13c45d416f8bc6 0x7fe259842500de 0x9841d6c6430c21) (w 0xa7c109804f087a 0x217c0ff816f00de 0x32406285e30666 0xafc38680cb1402))))))))) (q (q (q (q (q (q (q (q (w 0x246a0b7c14905c6 0x26b42cf850116d6 0x279c4b089c7133a 0x190e15d82bd0c1f) (w 0x1d061ff815b0409 0x122401088d50c85 0x183402185c7170e 0x1bc027811303b6)) (q (w 0xafc0a480cb0192 0x10e31186250582 0xbc2498bb50ea5 0xfda2e3c70d0e16) (w 0x91424946439116 0x182c5c385c70c86 0x32402781130c1a 0x1a1441c8a2d053e))) (q (q (w 0x35f4021868116a6 0xaec15e82bf0666 0x10e312861f0582 0x182410482991925) (w 0x187c34083330c1a 0x20c0408020848b 0x9145c38dd30103 0xb8c02787c90d02)) (q (w 0x12a425a85270192 0x1c2c38d804300da 0x187c16082bf0e1a 0x13c08940438c4a) (w 0x23cc0a4860b0192 0x10ac30f868105ea 0x522041c6250966 0x146c3e4406380c6)))) (q (q (q (w 0x20c0318b53145a 0xccc30f80430966 0x97406481fe8087 0x12cc5a98685145a) (w 0xbc24940638666 0x9843088bbd0d9a 0x82c02781db087a 0x20e342829f0426)) (q (w 0x20a0a4c4b50f91 0x1a14516825d0192 0x29d40318b530292 0x1c2c42f870d0666) (w 0x10c0b782c1057e 0x9843a08bc280c7 0x1bc06482a1009e 0x1c341998d7d145a))) (q (q (w 0xb0415f870b10be 0x5bc34082a5120a 0x2db2041c0630086 0x98429380c905c6) (w 0xa9404184a9096a 0x1c3438d83330d02 0xb0415f870b10be 0x20e031804302de)) (q (w 0x28b406482e303fd 0x18c04184b3120a 0xb04021885f02de 0x10e199870b057e) (w 0xccc5e28d7d068d 0x20e3d9816c80c7 0x10c38d850d0cfd 0x1fe03f80808293))))) (q (q (q (q (w 0x373c06281af0292 0x10c38d833305de 0x5266c68d868103 0x2f7a0b7ca150d01) (w 0xb9c027816f0c3e 0x143413086150192 0x1c6c199807f0bca 0x10c03184b30952)) (q (w 0x143c293416f8102 0x82a0ffc71b018a 0x183a122c61f054a 0x13c10483e715f6) (w 0x142c45a86130c4a 0x1a043228d430e1e 0x179c0918199048a 0x5bc00f81d7035e))) (q (q (w 0x1c6c1998081071a 0x18c25984b503fe 0x1a3c4ef40818086 0x12d43e4808082df) (w 0x1fa021c04300c6 0x271a040c5130a22 0x820ccc9e7113e 0x353413e81d7878e)) (q (w 0x1afc360802083ff 0xa861e3836e8533 0xeb2173c1671959 0xbd62f184a91a92) (w 0x32c1a3c5910a45 0xf4401043ad8e36 0x17845fd442b87a6 0x10ce11984328927)))) (q (q (q (w 0x132e63a84cb00fd 0x323a061c0c300fd 0x144da45118d22 0x19a289c9b9137a) (w 0x5a4010406787aa 0x195c254848e8b8f 0x136c32a44a98ca2 0x279a2f0c7090ca2)) (q (w 0x18264448a630e96 0x5a4306c69f1659 0x15cc596460f82b6 0xebc1cd815b02d2) (w 0x2ce230ac68b0cb2 0x1854010464386fe 0x75a30ac6b10d5e 0x341a33fc6b10d5e))) (q (q (w 0x219c4bd83410c12 0x26844ea83af131e 0x1fbc4bd46099362 0x26c4159860900b6) (w 0x175c1ff83130cfe 0xebc30a89d51342 0x56c373868b0cb2 0x1abc010860f079a)) (q (w 0x182635686ab0d62 0x18561ff833713c9 0xaac589882f142d 0x25e41a089e48cff) (w 0xebc1ff83130cfe 0x26344cf89d302b6 0x183c1e686090c2a 0x1aac373802102b6)))))) (q (q (q (q (q (w 0x19cc32c86b10d5e 0x183e18a867e8c13 0x1cba30ac0d70979 0x1ac401046739246) (w 0x5742e4467f8d5e 0x2fa0aec6e90ba6 0x2fe07880f3013a 0x1ab6389853d0e41)) (q (w 0x1bca196c32d1b39 0x844116845d1746 0x185c6b180210536 0x83a116c1dd0c3e) (w 0x13440278a290372 0x179c30b80dd045a 0x5945578d891b0a 0x77430f8b591afe))) (q (q (w 0x6e62d6879481bb 0x82107c2cb00fd 0x1fa116c5b10b66 0x2bda14dc2bf0582) (w 0xafe06b8319125e 0x82160caa50c21 0x23543aa85b104f2 0x292a165c3cf1496)) (q (w 0xa746d5445d845a 0xb0c5dc809889a3 0x264126836e8133 0x25ca04cc2c307ea) (w 0xf441fe45ad8cc2 0xf7c22e45b1853a 0x1d5c1e9802087bf 0x1b9e571886e8d9b)))) (q (q (q (w 0x33aa379c59f1381 0xab44c74741876a 0xf4c1fd47b39362 0x1f4611687568f93) (w 0x25b2059c0b300fd 0x22f23f2c9731a4a 0x14044e547ef8a02 0x20be28089948fff)) (q (w 0x20e64b7859f12f5 0x20c621a8831157d 0x1c4429e81f10e49 0x256c4b241f194ea) (w 0x21160ad84ac907b 0x217e4b38c1f130d 0x1fa433cba115fd 0x1d8a43bc5e50bce))) (q (q (w 0x21da3b1c8970af6 0x17e243bc70b1652 0x14f4393487b9852 0x225a441c3410e26) (w 0x1a044418885806a 0x2b9a441cba510ce 0x281a45ac2ab034e 0x156c2ac81290806)) (q (w 0x4260848a0c8253 0x554405803f0481 0x1fac42a889903ea 0x193a01fc1c70f82) (w 0x100e62788f3191a 0x22c2405c0c91759 0x177c11c48b1812a 0x95211cc4350a02))))) (q (q (q (q (w 0x10c5c5425584ee 0x96403742778746 0x12d41fc83f70282 0xe4c59f873f0283) (w 0x19e427680cc916f 0x2b403f823714fa 0x22dc3818059035a 0x2e4c301824d00de)) (q (w 0xe4c0dd83f707f2 0x2b61e18c3b110e 0x2a22066c2c9041d 0xfe2107cc690516) (w 0xc0a11bc3ff04aa 0x1f0c18c81f901d2 0x243c03f40e98fda 0x35c4ab424d91f6))) (q (q (w 0xd6c5488533157e 0x1b0c1e9800e84ab 0xb265a287530eae 0x257a181c17918e1) (w 0x4d4219435b97ce 0x24cc4de4135827e 0x27844f489d31392 0x13b668b845c827f)) (q (w 0x492070c01b01c1 0x74092401b8036 0x496163807e803b 0x1fa054c0a900fd) (w 0x2ac03f42c78a1e 0x2c6058807e8157 0x1fa090c12100fd 0x46c03f40c18182)))) (q (q (q (w 0x45608a807e8237 0x49203fc0c500fd 0x143416340c5858a 0xb1e4f580c4824b) (w 0x170a033c2c300cd 0x177c258450d8102 0xace1598c408963 0x158a287c1630d95)) (q (w 0x18e42da4563805e 0x4a601381288b6b 0x1c3a2e1c5d71061 0x23641ab4679824a) (w 0x355c28f46cb9a0e 0x5440ab8ba8910f 0x17942f380a682a3 0x5ec19483fc916f))) (q (q (w 0x2f0463d89a29177 0x114a45ec71312aa 0x20b429a859d01aa 0x14d621a8501102a) (w 0x26444bf88bd1a41 0x7c44d7812d155a 0x269c4b5853d17ce 0x169c54b459d8e3a)) (q (w 0x231e2a38412917b 0x339a464c71317c5 0x1fcc06948cd8a8a 0x9407d883513e6) (w 0x282c3af87df14da 0x12745238c0a91b3 0x6fc0e188d9093e 0x25546de804714de))))))) (q (q (q (q (q (q (w 0x10841c2813317ce 0x230c49688fd1a36 0x2f8c4d18a431356 0x188c4b587250626) (w 0x167429e87130e42 0x158451c89a8893b 0x26bc57f89a50a02 0x264452189ab093a)) (q (w 0x188c5348b4112d6 0x16744bf87130e42 0x24344d4449d8a7a 0x26c401786bd134a) (w 0x25ac52189ab093a 0x14f438987210c46 0x2ab45a0897f0b3a 0x244c03f449d8a7a))) (q (q (w 0x1276096849c8ac3 0x184a46cc16501c1 0x1dbc4d1868b0c42 0x6f43af849b083e) (w 0x175405b80e917b6 0x1f842fc85f505b6 0x223c1c283871096 0x24b447e872f00f6)) (q (w 0x199424e859d1186 0x35dc4bf831b135e 0x26445a08be712aa 0x35dc4b58a69025a) (w 0x3a6389859d14f6 0x26a433089f10acd 0x36f453781bd0cba 0xc4c4c88b41008e)))) (q (q (q (w 0xb544d1896b14d2 0x186c5628a790e46 0x12742ce80e91356 0x26bc5f389550e26) (w 0x432074cd7712fe 0x1d743c2850908de 0x200440388030f56 0xb6c05d80b70716)) (q (w 0x26445a081bf05ae 0xc6c461892d11fa 0x7f4146812d12fe 0x20343bb87e703f2) (w 0x29a449d884710a2 0x268c4b580470636 0x232453d89a51352 0x29d44338c031356))) (q (q (w 0x12742ce80e90e56 0x25546bb897f0e26 0x14f452140e997ce 0xcac394410d8e26) (w 0xa360bd859483f3 0x20cc54d82cf0e61 0xb3e2eb884914e6 0x329a1c5c53f0a41)) (q (w 0x1a9452e446f8c3e 0x2a9c35280328937 0x199c0d485f88067 0x5dc3e4449d8ebe) (w 0x147c22c8b2e8b2b 0x57c00e44598b76 0x57c00d459d99ca 0xa8c037459d8b3a))))) (q (q (q (q (w 0x35f41fc83f702f2 0x199e330895c8b77 0x1ca61e583cd0041 0x33623b7c661136d) (w 0x152464547ab8b52 0x20061518d568f93 0x185a401c10d1855 0x1d9a403c61f03ba)) (q (w 0x2b1c15288070bca 0x200437c47678c3e 0x23a611687529187 0x200e546872b1005) (w 0x35dc3b78bc110fd 0x19844e68667158a 0x1cac09686691006 0x2a3429e8c730b5a))) (q (q (w 0x199e27a84088b5b 0x2e12117cd57045d 0x13ec69d46698aee 0x200e6ab8c9a8edf) (w 0x30aa3b7c2a50edd 0x30aa43fc72b17ce 0x16b643f872b0b5a 0x2d2443fc22d15d9)) (q (w 0xc8e1918c9091f7 0x17f6300826f0bf9 0x14042d080d50a65 0x10b445989928b43) (w 0x1e4e34d8ae50f26 0x2d044be83130c85 0x33744ca464381d2 0x216c20c8797112e)))) (q (q (q (w 0x265c34d87931986 0x14f4639804d021a 0x23ec32180108f27 0x25a408689971aee) (w 0x1f12008c53d18e6 0x22cc1d5842d0832 0x1a6c3c9899309f6 0x31cc02680111342)) (q (w 0x2664086853d132e 0xf6a008cbe70b5a 0x225464743ab8786 0x846da876c8c87) (w 0x319c11984d707c2 0xb0c5458c6d024a 0x1c821f0c5e30e26 0x1f4226bc5470c5a))) (q (q (w 0xc644be469b9ada 0x2baa3b6c4e312a2 0x4e400e801b0162 0x32da058c37706de) (w 0x5dc01047938632 0x271453289c28f2f 0x217a3e8c96f1392 0x260c4be89890a02)) (q (w 0xecc248485f930a 0x1a3404d84b1002e 0x25d44b9837f196e 0x32a44b8894f12d2) (w 0xac2fa8117034e 0x211c3df8863143e 0x21d43c8878f00ca 0x1f446ef8b3b0a02)))))) (q (q (q (q (q (w 0x3a40178be510be 0x1c8431387250626 0x8b200bc4d70a7a 0xae3aa875307a2) (w 0x1d5c1f684f11a25 0x1c4c3928c7b17c2 0xb26015853d0592 0x339c07e84230a49)) (q (w 0x1ac0bc820281fb 0x1c340668de701fa 0xaa400b40b18162 0x16cc01786810162) (w 0x9e414186bb0ea2 0x2c7455686c504fe 0x1b2429e8a4f17ca 0x7c401582c9045a))) (q (q (w 0xdfc1b780e8802f 0x1c4c00b40b186f2 0x3f600e80cc802f 0xac11686bb147d) (w 0x14f43928721002e 0x1c8400b8a3e8407 0x8213cc53d0e4a 0x9e435c86e91762)) (q (w 0x1c841018757050a 0x2112101c02b0a7a 0x1c4c1014279810e 0x8b413c80208407) (w 0x1acc36486c70d36 0x5c015853d0406 0x80e34a8692802f 0xcf213cc14306e5)))) (q (q (q (w 0x142c42142838e2a 0x144458281f28553 0x2f4003809e8593 0x1c1c386851e800f) (w 0x663888018813f 0x247c0108aef15bd 0x132c09080670ade 0x1c4c2858a8b187e)) (q (w 0xcf651389d280cf 0x1c4c1618b5500cd 0xece340888480cf 0x278a211c01713a9) (w 0x2882248c9cf002e 0x12444e78423002e 0x1ffc45a898e8847 0x12464d0853d155a))) (q (q (w 0x188c096897b0bb2 0x2622265c4231bbe 0x262226bc5671aee 0x14f44cd8aad10e6) (w 0x1ce22d9c35b025a 0x4b42d9899b0e8e 0x135c4238a030ff2 0x1a3c1ad8975138a)) (q (w 0x5c21186230996 0xd6c00b87a086b7 0x26641de861486b7 0x132e2ba88d3025a) (w 0x4b44cc80d70049 0x132c397888f1036 0x1a5c2108387070a 0x3a467b89dd0d32))))) (q (q (q (q (w 0x261c0d3831b11d6 0x275c4e1868b1aee 0x132c5f3895c8997 0x188c1ad89db12e6) (w 0xd6e1d984231bbe 0x32da1d9c19b09f9 0x108e28083170556 0xafa1bdc37b0049)) (q (w 0x7c41ad44cb8b3e 0x17942f3807e86b7 0xd6e1ad86ac89af 0x179c2f2807f0a29) (w 0x24544d044fd8e16 0x16ce03f82ee8a2b 0x27d2349caad131d 0x25ea34ac0d501a2))) (q (q (w 0x221439283410922 0x14f4389812d0e42 0x27742ec89e30cb6 0x82248c1f10d02) (w 0xf561b783d707aa 0x123a1ebc6430dbd 0x190e328865509b6 0x1ecc07483b70a29)) (q (w 0x268418a81c7059a 0x7c44f443b792f6 0x6424843b7876e 0xb341f7401994ea) (w 0x6456286b393d2 0x25942fd83b70692 0x104c52081f9131e 0x6646489d50a8e)))) (q (q (q (w 0x25ec4f48a230d65 0x26844f188c913aa 0x189c2488c77025a 0x283c21940198032) (w 0xede15e824d0466 0xedc0b0c1610035 0xede15e824d0f32 0x662a380190d25)) (q (w 0x306434586c11bfd 0x104e20c89bf0462 0x9642a3c1770eb5 0x195401084b30d12) (w 0x330c4ea85e30d7e 0x10644df8c190d16 0x642488413189e 0xd8462d80208967))) (q (q (w 0x100c38786bf06ce 0x180c00c87130bc6 0xd862488233024a 0x211c51d81f9122d) (w 0x27543198c25086a 0x14f420984b306c2 0x644df86650e56 0xd8620c86d10922)) (q (w 0xb9439781251b3d 0x12b40978163111e 0xf1c0bb87251342 0x124400c8a4f17ce) (w 0x14f4349853d0e26 0x841b086d10cca 0x12b636884910d7e 0xb3c54d83b3131d)))))))) (q (q (q (q (q (q (q (w 0x1ffc4a488551092 0x1a2c25689d5112e 0xd8400c89bf0cca 0xd440fc83ee859f) (w 0x6436886330a7a 0x10cc09241f98692 0x15cc3cd851f1866 0x223c398872f06f2)) (q (w 0x2f9c39289a1025e 0x1c4c248898f149e 0x1a24321412f8a7a 0x243c03580690466) (w 0x4bc15e83b7049a 0x12443958713112e 0x4bc36082ce825f 0x12441b081f90bc6))) (q (q (w 0x23aa097c6d10cca 0x293c5f3898f09c6 0x4bc074897b155a 0x27a2097c53d0e26) (w 0x1b44248812f18ee 0x1bf43f98514825f 0x71c56488ef106a 0x7e64d080d7086a)) (q (w 0x2ab44b28bc1131d 0x2b4a167c53d17ce 0x7e437d83618dfe 0xb3c4df41f99342) (w 0x2aa452b42cf9342 0x287c2fe85348767 0xede21a87e31556 0x4344ea812d03f1)))) (q (q (q (w 0xcc416741f993c6 0x275438981f912ca 0x25ec09789e3021a 0x1dfa00cc019137e) (w 0x4be131866f0ce2 0x27220fcc0cd0e1d 0x98e379859f000a 0xb3e00f85eb0c85)) (q (w 0x25bc4c1805f1349 0x78c6e4830a8663 0xaec18f8dce83c7 0xdf61be821e8617) (w 0xfbe0ee82c71b2d 0x187c03e44918c4a 0x143459a856e895b 0x243c03f44b38102))) (q (q (w 0x14d65688cf48a2b 0x18ce2128ce70a49 0x1cda349c5411569 0x23a224fc4a1093e) (w 0x128646a867f168a 0x24a45f383171239 0x144a546b3825a 0x1b0653988a88d77)) (q (w 0x15045b646c5927e 0x18a41a082a50a8a 0x28f40cd882918e6 0x250c55586c50d66) (w 0x25a418b894e8d67 0x1cda362c2cd0eda 0x6045f485750cde 0xed42498357047e))))) (q (q (q (q (w 0x23c44b8896f16ae 0x1acc3fd8a7312d2 0xab43628a3d14a2 0x1dcc4688aab06fe) (w 0x2f9c36282d9016a 0xdfc156812d18e6 0x43429e87131556 0x1c941a081868dbf)) (q (w 0x1b7e36f853d0e26 0x341c3328ba513c5 0x5c36f8a730032 0x14240c08ada8dbf) (w 0x140462e46e98aaa 0x41c08446f393a2 0x1fec1ab8dd10432 0x1b7c46d89110d66))) (q (q (w 0x9d467881e4820f 0x184c30884f509f6 0x27d2084c6ef0de2 0x271a13ac91111b6) (w 0x16fc22c46138de6 0x16fe6b7812488b3 0x1bce1fb8db30409 0x8237fc8d50041)) (q (w 0x1b0e01588d50d86 0x1a6c01586c7120d 0x1b0e5a286c28d37 0x1a6c361861313b1) (w 0x184e01786df055a 0x328234dc1a306ad 0x341c3fd82ad0dd2 0x1ba6539837f0e66)))) (q (q (q (w 0x1e143ce87d3000d 0x1b7c4ef40078ed2 0xdc00347118d82 0x9c35987fb055a) (w 0x1ccc0988d070946 0xdfc16e8a7306fe 0x341c2d686391556 0xe52003c2ad14e6)) (q (w 0x1c05b891117b6 0x9c36f86b31066 0x1ccc0988d070946 0xab41bf82dd14e6) (w 0xdc3b440079556 0x341c25186b30f3a 0xe56539837f0e66 0x66239cc5550fbd))) (q (q (w 0x2fbc35287df0a9e 0x1adc4e8873906b2 0x279c4ce8977006e 0xc5c075831b1222) (w 0x1c0508395017a 0x1b7c35987fb0b5a 0x1c440138b310c26 0x1ccc0988d070946)) (q (w 0xab41bf82dd14e6 0x2e7430640079556 0x9e27a8b9b0dee 0x1dbc010804f0421) (w 0x1ca41fe86f302ee 0x9c14340a1854a 0x1abc2d6402782f6 0x29cc68386590dde)))))) (q (q (q (q (q (w 0x2e5c2d640bd89ea 0x25da03ec65900fa 0x19fc0d386f5054a 0x15dc5f7810713b2) (w 0x128c125807d138e 0xdfc68387330cb2 0x1c01486b314e6 0x1b7c48884b9010e)) (q (w 0x3e203ec4f5017a 0x69c0034087895a 0x87c2bb8ad4817b 0x14245f487cf0f02) (w 0x124c2eb883315b2 0x26ec4e881a90342 0x2f44bb862b0c3e 0xab44888087138e))) (q (q (w 0x1fec539884906fe 0x1c01486df0d66 0x20cc283810e810f 0x1e042f787b10eca) (w 0x52c33780290ed2 0x1dbc027820d1946 0x24440cd8659194e 0x67205ec977054a)) (q (w 0x244401487650bb6 0x2d8c0ed8b4281d7 0x1d3c3a0868b13a2 0x840d187ed1136) (w 0x52c03b815101a6 0x3ac3d787cf021e 0x66c16683490aea 0x2f439b8977054a)))) (q (q (q (w 0xed41ab8181047e 0x91c3fd899d16ae 0x21c55589611702 0x1acc36f800700fa) (w 0x3ae539837f055a 0x1d942aa85db1065 0x1cdc07587810fbe 0xd5c0c0823f017a)) (q (w 0x29cc4ce8b57076a 0x1c01486b30ff6 0x2e04488808700fa 0x2aac1bf82ad048e) (w 0x28205ec6df12c2 0xc5c05e40a1864e 0xd244bb80a1133a 0x21c03e872b059a))) (q (q (w 0x1c0d386df12c2 0x1f636086df13be 0x43c03b814f0d35 0xab4567821f0146) (w 0x1f4c3b487b10ff6 0x128c35980290f0a 0x341c125837f0e66 0x181203bc00714e6)) (q (w 0xd64189817b075e 0xd24093812b16fe 0xdfc39582ad059a 0x20ca043c7fb1556) (w 0x17bc18e82d908c2 0x2aac15683b5034e 0x1da43fb879d01ce 0x92c359807d010e))))) (q (q (q (q (w 0x341c1bf87330946 0x286003802914e6 0x17bc37480771065 0x1e0436f8911055a) (w 0x1c12580290d66 0x341c1bf87330946 0x2841ab818114e6 0x29cc1bf8733010e)) (q (w 0x1e03e80070ff6 0x279a03bc53b1915 0x1f636f8613000e 0x104c32c8c670ac5) (w 0x2f643038c37001e 0x1c4c00c8883189e 0x225c285857b0a7a 0x259453589a0801f))) (q (q (w 0x10d400c8345065e 0x263c4ea85d70ffe 0x1c94390833b0c46 0x14f438989bf0032) (w 0x3e00c81b7001e 0x660378d571545 0xccc1c682bd1b9d 0x171433f86f4810f)) (q (w 0xa6c03140a182ee 0x2f615d8a9c8147 0x3ae293841911ed 0x240a07cc265051d) (w 0x323c49a4107991e 0x55c2d3810713e6 0xc32083c74b0e92 0x43e2f186191b16)))) (q (q (q (w 0x4c607980c91239 0x293a0a5c4250a49 0x1ea4078891d01ee 0x43c2168455103a) (w 0x29140b282f1019e 0x24c15d8827064a 0x4c207bc08d011e 0x234047881d0f52)) (q (w 0x297c079410f816a 0x22c4345891d0db6 0x11542f8842d0c32 0x24c05a810f08ae) (w 0x178c048808d011e 0x43e498819b01ee 0x66c30d893f186a 0x1dd44a341318c42))) (q (q (w 0xde440a8a730746 0x66629e852482a3 0xb840a884570832 0x186c49f81310e1a) (w 0x1a2c5a541318c42 0x10b430c8c7f001e 0x24c22b84550be2 0x24b449885e3011a)) (q (w 0xa444a34151857a 0x54440b886f03a2 0x546310861b127e 0x5440cd810f05e5) (w 0x66c07b89290262 0x186c49f81ed182e 0x3de4a186211262 0x10b430c868b18d5))))))) (q (q (q (w 0x1f0c3b5886f08aa 0x23404980f70f8e 0x24c430d893f0bc6 0x251a07bc9430c42) (w 0x1f0c4378c0301da 0x24c07b81bd03f6 0x186c49f8091011a 0x300c4a340ed9286)) (q (w 0x45c3e1886f03a2 0x186c49f81ed01da 0xc4c54340ed9286 0x3b64a180ed01ef) (w 0x3b607687131285 0x1972087c1bd0cb9 0x2340fb411781da 0xbd2098c1a70122))) (q (q (w 0x13ac3288b8f0232 0x1f04359892d06ea 0x178c08b81bd0262 0x1aac4928c03128e) (w 0x1f43e0411781da 0x6f40668131125a 0xe432e84eb0822 0x5460768c03128e)) (q (w 0x1acc4968391141d 0x43c098419d8f82 0x178c0a88117033a 0x2494601894701da) (w 0x10f8d56 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(1,139104396091548),(2,69827377897575),(3,1878070871990951989),(6,10219793473103403728900),(7,17047691390),(8,9187564044872628281398),(9,140203705983159),(10,93392545056452468608761875),(11,2089209),(12,9002984000951984423068),(13,981874339568910491),(14,981891931754954907),(16,13825851550),(17,213307940339721),(18,188025011920918),(19,8892375592453356781721),(21,2089198),(22,1540300897052647497),(23,2089179),(24,14647174186978827886626),(25,14094924830806597451855),(26,129758010237125),(27,208915598319661),(28,1085496718383702214),(31,566250962322759596926608412179355490615302),(32,873798943896707223),(33,130307631521961),(34,8560329705974130081958),(36,231452701007907),(38,11275534473),(39,13423018121),(40,9150157052351189786665),(44,102816686727318),(45,1085470876437389472),(47,1080933733517140009),(48,15089778950057228369924),(49,112162334195881),(50,486442641329258546),(51,9187537015580766199991),(55,13691617436),(59,132505916743840),(60,14942214005766452543494),(61,37782326334113491792052260),(62,229256563482677),(63,106664775925909),(64,14698569890),(65,213307470626844),(67,102816485286052),(69,855787295575769241),(74,13423149193),(75,71939757146614470708412578),(76,594268649770232272849839915168),(77,1612350796187099174),(79,120960776175795),(80,8892393622247512080545),(81,112163206635689),(82,9003078582042724286669),(83,106663500767381),(84,106663500800149),(85,116011497177237),(86,9335133468024288764082),(87,837767947586076827),(88,75262642835492876304490549),(89,63475763668198435427893396),(94,1098981675453816980),(95,693329839947635904386722635784),(96,106663500783765),(97,106663500816533),(98,13020618931),(102,13020651699),(105,93696436745360302324047897),(110,596756921559801500884354351273),(112,89620802109591),(113,100066162573463),(114,918838790138970266),(116,16711630906),(117,59155595304750778403917965945298264212),(118,1058474021039185937),(122,138554169589859),(123,16712106041),(124,115463631965613179963539496),(125,572019280586596425),(126,8043622687684577951899),(130,65798368007487139863547262943834980356),(131,14463967848701235150894),(132,596759038729728527850492313768),(133,52178243255090629814032643203130474515),(134,16712081639),(135,72846451641926532643233809),(137,815246651652620424),(138,873801142919995547),(141,873801142920011931),(142,74959009067709862567698487),(144,986394983572717723),(145,815249400431673497),(146,1728674),(148,31606021167544139204145519899826778643484100395014),(150,2039991),(151,309518863765905184234452156420),(152,1333094629511577617),(154,1058448727709327517),(159,76776087785532471245340796),(160,1067474620473901240),(163,1058467421688979645),(164,1040444775902650537),(165,9002984000951984611476),(166,4612100382032457539620),(169,623991299749885082857206480954),(170,115463853326510728799469599),(174,8892407131946815783071),(176,981889733067243675),(181,34638710317089),(182,158331889238044),(183,1117024657506951275),(184,132506923622569),(185,855780697566339225),(191,195720317820963),(195,1080956278068961333),(196,126034132481866612198375459),(197,70124486750212318741995656),(198,102266259726501),(199,136904097628320),(201,1085497267535339693),(202,1085497267535339696),(203,1085471976418828448),(204,1121530461728309396),(213,1541591888941272553707278082113540),(214,855785096552456355),(218,94569275629730),(219,16711753897),(220,441397848157077526),(221,846779546632339631),(230,10846928735012546469922),(231,10847144907794660253730),(233,68726657818669),(235,113262516986030),(239,13135135721761327120452),(241,69823066997088299727077529),(242,819750800968704162),(243,1035923583082487970),(244,8892389092256921264297),(245,1035927981531652258),(247,178125917454405),(248,2072825),(249,1612358493171146790),(252,1099002567986790587),(255,927846538142900386),(257,118478899786350502980222982),(258,9298226478424239046832),(259,2974053),(263,38387564232380471254048809),(271,6369414459848786694579663816376346),(273,7010609527555859275949),(274,1085479673134489769),(275,8338784108061866098851),(278,17114587310),(279,14899576985),(283,8855283933276875825312),(284,572015983461097545),(288,33852800861986789043453958),(290,8892371076208338976932),(294,9003069578139655356578),(295,11476992165),(298,103371643980144692064665682),(299,1085470876840091808),(304,69823804956933137469309123),(305,9298194960919200407647),(306,1720444884227596335),(307,10920972421984172711972),(308,1342104577746755623),(310,1720571878760570927),(312,210015244501039),(314,614041835974208503625103327248),(315,139103724544169),(316,7010605014608973611157),(320,846779546229661850),(321,1121523314298626201),(323,103366442483865),(326,132503903215769),(327,1369121227842879528),(329,1369155862660481064),(330,1049465171914481850),(331,948299853193923863182257569851),(332,131407411994782),(333,13020602547),(336,846779546229620895),(339,1080978823360118984),(340,136904366055602),(345,11437553315291949621273),(351,38386863129977942421348377),(352,70126220951332925597876386),(355,1040442027123564713),(356,572019281995980838),(357,17114259633),(359,8707921668563799457955),(362,136905574121655),(367,93091900048575592447320089),(370,1058450378587398298),(371,552186546304760354808939077768),(372,12550840473),(373,846777897163456660),(382,73753145952614102219522200),(385,8855428066059553931421),(389,103366375415972),(401,846777347407757465),(406,7010586999661312336025),(408,72543592795062385859616858),(414,9372081028507380973679),(419,1098997070428348564),(421,15532464787827211018276),(422,12618036868860898369561),(423,15089787958356128956422),(424,16712007861),(425,12654718649889257062408),(426,38387453335714659312222246),(427,11585118262331840045098),(429,136905305702511),(430,52178243255081865064906414398525161498),(432,31133455790754053258289177),(434,103365905555609),(445,38386752332405064432009224),(446,52178243255080958149180773441946755098),(452,188185324230183448801647394820),(453,120959433646228),(459,196819964190787),(460,180326819766289),(461,4686036005156035461182),(462,9187577549076723007679),(466,972878135094837384),(468,102816485318825),(469,102816686727334),(470,118761350144157),(472,118477608298068373619736582),(473,3800358080444436348936),(475,51343703222113254711002122772377829382),(479,193137688850243785514731831302),(480,122608164405407),(490,7600905337914900496554),(491,4685981961959366066224),(493,855786745887121574),(494,70729171052474814881349786),(495,17114734775),(496,9187541527427536085175),(501,1098990471546839204),(502,999917878492258489),(503,70126220951334574999658665),(513,76171182144862937689948357),(516,9408924974858400030896),(519,1135017065582485575),(525,89462576903015238763577379),(528,4612172440176251281444),(529,3615971700101714714649),(533,17114448063),(535,188022797180995),(537,1058449279075770522),(544,69823804956935886315487427),(545,113263121064130),(546,589328980125760083292073820354),(547,126458804101314),(550,136892821733393),(553,54500619650197871383622213826284421126),(556,9003015526149913166023),(557,9003078582042321592468),(558,17114259630),(559,2662699),(561,103366643867802),(562,112162736890010),(567,1085498367919579305),(584,8523413686082866700457),(589,13208440770560141156425),(590,7870456373679777930733653311225860),(591,1711436583045472316),(592,17114734827),(596,71939757254718455763452074),(597,7951650389208922244491247448358918),(600,13355929156956256428111),(601,70730278001244871763181722),(606,69825095778326),(607,1657386792527847503),(608,210015244394575),(611,14094456486682390388790),(613,38386752449513500164038681),(614,126941269766614630185648198),(616,1085468677548400800),(619,127008828203157),(623,1044962122311262374),(625,819738698890780713),(629,1085496718316355754),(630,17114685623),(635,972890232944377992),(638,1040456320841851048),(644,14647124667723489001476),(646,70730351792736861527957666),(647,9408920470160737034395),(648,1720444884228038747),(649,9298240003517442941000),(650,9003069553400442273941),(652,16712007896),(654,572019282264277054),(656,120960776175764),(660,132507192058014),(662,15237582607670458122295),(663,2941257),(664,68623971403460006133080992851739852804),(666,138665909085508318132770619400),(675,112162736832671),(677,1121496373377835144),(678,136905372541081),(683,1896077572711030825),(686,89464310932993562019962888),(687,3858156880637391879129872562009310750438457350),(688,9003069569344434774165),(690,842273746974982294),(691,1603350194001715241),(706,819750801170038951),(707,14832853164),(709,628946084140271246017618886854),(713,16980353196),(714,140200350449823),(718,119857237680279),(720,188022595510297),(721,1085488470972539040),(726,15704498285),(728,1148550408480088224),(729,73751633179970876126675106),(730,594249001847615632919595925564),(731,8670960626971926872218),(733,1085479673134514357),(735,17114734803),(737,463922444169191462),(739,122609372487854),(752,1062978718837366954),(758,1099005316765802659),(766,1612345298024710191),(767,1612347497383387183),(769,1080961229026320552),(772,1085498917742534847),(775,3984960624771434192937),(778,572007184616316953),(791,8781708649257691111597),(792,14094393464882962882654),(793,604180028914062605823784485016),(797,16710303751),(801,71335294344911141041881258),(804,132506050961561),(814,1085496718383702182),(815,13577312605488443662409),(819,1148550411970011312),(820,1711436583984865309),(821,14462675240287337824262),(822,1711436585461260333),(825,37782916783066031587999818),(828,134155586650274),(829,1085498367852478669),(831,132507192090782),(832,138554573168874),(833,9039976582034362949807),(841,1121530461124231337),(842,1582191371073917380032056185110532),(847,15906611389),(854,2040040),(857,1878069768050090001),(861,1143983032412987409),(862,17114685671),(865,2089195),(866,819747501359177781),(869,4612172441275964235818),(870,140202632396974),(871,38387453497865138430500917),(874,139104060408012),(883,202867143884836),(895,17114448046),(896,237501088940082),(898,110512261243030),(908,126456052408487),(910,2039977),(916,13825990839),(922,14020642490993509113948),(928,115457101728133599696740407),(929,1603409575146987618),(930,13356212885382383886439),(942,14351864145614343290884),(943,14315015698961427202052),(944,14499438098204019703812),(945,9187532511428765483157),(946,14647012050793696116740),(947,72846562344937012598333609),(949,3514697),(950,819754098428944425),(951,132506990485673),(952,1711436585461702748),(953,134155117199508),(955,3547433),(956,1099002567986700469),(957,195717969240100),(958,9187577554023518503065),(960,14610163604140780027908),(961,14794640053176776130566),(962,14942204997467551956996),(963,128149162370373057381564435),(964,14351918195407746891782),(965,1612349146651181129),(966,14610172612439680614406),(967,233103042428978),(968,231453774987314),(969,29621708125839919969280025),(970,235302065684530),(971,13825851553),(972,1071985916682657955),(975,2547993),(977,3449113),(978,1860043277530087462),(979,3514649),(980,3547417),(981,1720563082667376671),(982,196819494158374),(987,3514715),(988,104465417085077),(990,14899962010),(993,3449129),(994,495455339551440964),(996,1085488469965537433),(997,3186987),(998,3219755),(1002,1148518522240229545),(1007,28110846062271158846357508),(1008,3449141),(1010,108207494832548100180860968),(1011,3547445),(1012,195719647174733),(1014,3449143),(1015,3800452667581818921013),(1016,2810167),(1017,3547447),(1020,3383639),(1021,3416379),(1024,16175046833),(1025,132506050961580),(1026,8892402629447505428653),(1027,8892402627246200119465),(1028,4686036004055584063548),(1029,1098978926540390553),(1030,3383643),(1031,3219781),(1036,136905372786869),(1037,3449175),(1039,3187019),(1040,3219787),(1042,122060556337309),(1043,1121500773102297254),(1045,1099007515789058211),(1047,119858981920822),(1048,3800470683630199971878),(1049,229254751731762),(1051,180335343632401),(1052,1144034163394601000),(1053,38365611197765780921311502653806152128594427559940),(1054,9372081028507381202968),(1056,4685914399168258334775),(1060,3416421),(1061,3449189),(1062,13355951675504417628234),(1065,8154307660125851435165),(1067,572015983461122086),(1068,4058747620860099182665),(1072,3416427),(1074,3481963),(1075,16980582619),(1080,3481969),(1081,1396149973036736537),(1082,227055728476210),(1083,9003051564291371499701),(1084,1612358492500017231),(1085,563009331613106212),(1086,1630372891680661578),(1087,17114292398),(1088,886435798775182818832452173879),(1091,1098997070428668076),(1093,1144028117624897718),(1094,59152836567704570843141095777907113990),(1097,231454446207044),(1099,16711901380),(1103,69826371084310),(1104,563012083211010128),(1105,121509659377820),(1106,9002857885317668905129),(1107,7010609525906256240800),(1108,1711436585461309493),(1110,104465887043734),(1111,73751264213560905136619668),(1112,9187379368700537012377),(1114,3984938117768413618217),(1115,127008827957397),(1116,136351656140851),(1117,104465887002777),(1118,210015244656719),(1120,8707921672961711882405),(1121,1085497268139434192),(1122,210015244574799),(1123,136904768561333),(1126,9187455937040960684181),(1127,569483248557709473859642834972),(1128,11363757331797856657449),(1129,579387977797812130688010534940),(1130,2089119),(1131,7969853728537095381128),(1132,105014300442775),(1134,1711436583984922653),(1136,76171182144862937689981130),(1137,1099005316765753507),(1138,131406136729760),(1141,4612194957624632320041),(1142,1117021365884412015),(1143,3800470677032324612118),(1145,9298240007917838835907),(1151,1098997070428668061),(1152,981884784526180375),(1156,7969930299079227105416),(1157,138554573168797),(1158,4169446095849823551529),(1159,134156190769330),(1161,1099007515789009059),(1162,11437229051169969848345),(1165,1720444882952609847),(1180,1116991667460038697),(1181,1603343596931948585),(1182,9372081028507381432372),(1184,195720250826797),(1188,196819964190793),(1190,136905574015124),(1270,1071986469458452675),(1271,4612172457769242632233),(1273,14462598659850004201478),(1275,2089281327771555914135819929124868),(1276,1720444884026351671),(1277,104466155479194),(1278,126039519534694910909194347),(1279,126035128862757817111592964),(1281,3383607),(1282,1333096279584350225),(1284,23891640325),(1285,14499483139698522718212),(1287,8781708649255677542556),(1289,855784546461098150),(1290,1099007517198532786),(1292,11437260579666835947545),(1293,3481957),(1294,227057674633295),(1295,3481959),(1298,1135039063399309484),(1301,3383659),(1302,7527100343922078220436),(1303,1630371791967707210),(1304,1612350796187099209),(1305,1630365194897940522),(1306,1071985917487964323),(1307,1769969080590188548),(1308,16980541675),(1309,3383655),(1312,16712007833),(1314,1121496924677259414),(1316,210019539738734),(1318,16980213949),(1321,3252519),(1322,4058747620859293802546),(1323,195719982514212),(1324,3383611),(1325,138665304511909035328179175432),(1326,13208364209366475857993),(1328,8560329682332281020552),(1329,3383679),(1331,1121523865061073065),(1334,1751945887061426180),(1335,138665908974841367788668502024),(1336,210021687222334),(1337,3416445),(1338,2072817),(1339,1080994218401947820),(1340,136905574195369),(1343,9003002018649633038531),(1344,4612172461069388365874),(1345,15200869248663518740488),(1346,8781695141208057634985),(1347,16712106168),(1350,131957099831405),(1351,1486237360290619461),(1354,227057674731582),(1356,1040435979809603753),(1359,855787295844245658),(1360,210015244378174),(1365,3416373),(1368,208915598762076),(1371,1144052860462170342),(1372,140203236507855),(1373,2924841),(1374,932356736383549611),(1376,71939794188723605458084010),(1378,16712081609),(1380,1540276157235519513),(1381,8892402629444485013660),(1382,65289669037080275546824840),(1383,208915598762044),(1385,31133455745708161044389913),(1387,1071983718196240547),(1389,11585118260682169860122),(1390,1612358492768493606),(1392,918834941445562517),(1395,486442641329111076),(1396,210563725279268),(1400,9150503901548697125012),(1401,13135541006139197554724),(1402,1720444884228071518),(1403,1540282755110592537),(1404,11363865416539444756521),(1406,11363464596172608708628),(1408,1058450378654703779),(1409,3449191),(1411,3137847),(1412,8523323606392395554974),(1413,33249260510079333622497321),(1414,13208364209366475661353),(1415,51509674117993261889267651377434329092),(1416,72241988714110318246510746),(1417,1603340847884443689),(1418,199567937781810),(1419,855787295844262058),(1420,4169446102448839639090),(1421,1657393389933281360),(1423,4686036005156035477596),(1424,7969822201690503454856),(1425,824257148703932567),(1426,1724940787072729168),(1427,15975150614599996686372),(1429,195720318378052),(1433,846777897163456665),(1435,441404446032314418),(1436,32644797429120939409686569),(1437,15705358435),(1438,8892402629445894406300),(1439,139104597278907),(1440,102266796671027),(1443,9408924972659376513193),(1445,38387564232380472663433271),(1446,210015244181535),(1447,9298239977124264730678),(1451,11585127268431583174682),(1452,8523251547150365376681),(1453,9372081028507381448758),(1454,4612194985665668710460),(1455,4612194985665668546608),(1457,1085498367650898096),(1458,132507124703401),(1459,13208985781440727531558),(1460,1720444883825385566),(1464,11437233557518980358191),(1465,1121530463808848041),(1466,3121495),(1467,3468303168071438483481),(1468,1085498367650930864),(1469,1711436585461702716),(1470,188025011920966),(1471,11363613216609780801565),(1473,1071985919434211494),(1476,8781713157805590569165),(1478,8670825501939333480621),(1479,132507057873052),(1480,1085489570752602272),(1481,104465953955995),(1482,990910679237263455),(1484,139104932954299),(1486,1085495068512084144),(1487,210015244476478),(1490,16712081577),(1491,127006143865001),(1492,94909827262577441050689562),(1493,1724932538856038453),(1495,13355938164705535516714),(1497,8892303531561723658376),(1501,918838790139084960),(1502,1044962122311262411),(1506,101167217918109),(1507,8892402629447102455981),(1508,1085497266528575663),(1509,11437553315291949621286),(1510,188022797328406),(1511,208915598368813),(1512,1044962122311000235),(1514,8671010170415783207082),(1517,1751954682080706564),(1518,1878054926186668085),(1521,136905574113481),(1522,16712106137),(1523,2039961),(1524,15121510078609214046209153087049875460),(1526,16980574314),(1527,21103076649220553042591711637287256068),(1531,13208440772759499759657),(1532,100617059377302),(1534,1085498367919390893),(1535,112161730027669),(1536,1720444882952609823),(1537,2072811),(1538,14093884491596361588791),(1541,1603340845535633449),(1542,12101424440460393652249),(1546,16644915299),(1547,1333096278779002897),(1548,1071985917353828522),(1549,102266125508775),(1550,8781690615065019236521),(1551,34156102471260893316792361),(1552,14021128846211247677481),(1553,73752592550291891604226234),(1555,855786745685754026),(1557,138555110015085),(1558,1603350193733214249),(1559,118479416146543790858043398),(1560,9003002015350158237851),(1561,98966449619093),(1562,9187577526534184140948),(1564,12101392913613734617113),(1567,1099007515789025443),(1570,15975132599651529965590),(1577,117572721930475793989894150),(1579,1720444884228071515),(1580,10403119255),(1582,1878059875398467634),(1583,752757008528485587979675664392),(1584,1720444884228071486),(1585,2072757),(1586,2072764),(1587,1062978718233223331),(1588,1720444884227678255),(1589,202317723713553),(1590,1062978720179380399),(1593,136905372663977),(1596,13624737991),(1597,136905574195401),(1598,855784545857093782),(1604,995399983804268701),(1607,210015244632155),(1610,17114652847),(1612,1630365194897940554),(1613,132506051117257),(1617,131405465313438),(1619,1085498367919587497),(1620,1135006073419169829),(1621,1099002567986733237),(1622,65288783480752204265234568),(1623,57430913249739798144680103),(1624,572011034853228594),(1625,4685914397517648683061),(1626,15347970323293260890137),(1632,124808261599429),(1633,495455339551465540),(1635,195721459228708),(1636,124809335472276),(1638,16980476124),(1639,2072812),(1641,1720444884026318895),(1642,1720444884227645487),(1646,1540300898462031945),(1647,828761847977156744),(1651,878300893853974677),(1654,188572821504050),(1655,1148518522240180390),(1657,113263322398919),(1661,8781713157805590405283),(1663,8855274923878597517424),(1664,1148518522441580710),(1667,1711436585125765173),(1671,9002929941811993804948),(1674,1121500773437669529),(1676,102265051635863),(1678,1711499815500619836),(1679,76776087785508279439130748),(1685,14094852773211150008351),(1688,38387453497865138430525490),(1689,314470019054511214022663528498),(1690,855784546461147305),(1692,11437553315291882373142),(1694,9372063014105919160488),(1696,107212988154007),(1701,16711876777),(1703,8892402629995650449564),(1704,71335294344902343740719266),(1706,210563859537958),(1707,1810604),(1708,9003002015350695411860),(1711,77076621914775524683792534),(1712,103915929772194),(1713,1085494517682479270),(1717,13691756731),(1720,1058459173606678686),(1721,73751411801025943633731747),(1722,132507057873117),(1723,2039989),(1726,13691756725),(1728,1080961228892078247),(1729,1098993769343295636),(1731,1040435979809628329),(1735,131406606360739),(1737,9002835366219147919508),(1738,13577366650333441122352),(1741,1040432131183288470),(1744,120960373399705),(1747,6936804533563641110676),(1750,118761014730912),(1753,1135019818724311220),(1757,28110846084789156983209988),(1766,103366241173657),(1767,846777897163571364),(1772,93701048998901009083236414),(1774,990910679237517497),(1775,138554573144173),(1777,9187577547977211379903),(1780,1085488470972506271),(1785,584364524697841972512619298978),(1786,8707921672961711890605),(1789,8707723493685574607012),(1792,9187577530382676279444),(1793,1148550411970019503),(1799,4868347812307238553694265598763058),(1800,122608030015637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474094 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250c398865907c1 0x6f409887c114e6 0x300c4a383790cba 0x306c0c881e501da) (w 0x178c0f6865d17a2 0x43c492825101da 0x5465c9859c822f 0x250c154832b00b2)) (q (w 0xb0c2f183c308c6 0x4c43e086b3125a 0x251c076865d037a 0x2f440c881e51806) (w 0x3b42f181ed0cba 0x43e08b810f124a 0x24a426f872907b5 0x24b41898315037a))) (q (q (w 0x1f0c3598a0503ee 0x244046886f10da 0x24940d380ed0bc6 0x19943708c03128e) (w 0x244049810f127e 0x250a087cc03128e 0x3b608780ed06a2 0x24c087c65b0db9)) (q (w 0x2b3c4a341178122 0xc4c17683790746 0x21b43d18a7301e6 0x234c046808f10de) (w 0x1cc029807101da 0x1c5402a807500ae 0x32448e80b51286 0x1b441ad81168323)))) (q (q (q (w 0x1cc029807111a6 0x45e02a807500ae 0x45c0cec819127d 0x30d44a180ed0322) (w 0x11320c8c9430e2a 0x21ba0d1c3150636 0xd6c36e81d18aae 0x244049810d127e)) (q (w 0x1c407688d30cc2 0x1d402b807300a6 0x6440edc92500aa 0x234c0e8811683cb) (w 0x15c039805300e2 0x644492805500ea 0x251c53a893f01da 0x2aec49d411783ca))) (q (q (w 0x250a0c8c93f140a 0xc4c3914117822e 0x196c37386da83a3 0x74430d893f06b6) (w 0x45c0cd80910126 0x1c407688d30bb2 0x1d402b807300a6 0xd6c08741d180aa)) (q (w 0x331c4a38a75127e 0x1f043e1884910de 0x234c0488093182e 0x15c039805300e2) (w 0x744087c05500ea 0x1c4c07681170336 0x68c4a141179286 0x7b43be88b08347))))) (q (q (q (q (w 0xaec4a183130e0e 0x74608b81a3124a 0x24a40e883191239 0x45c0d189250576) (w 0x2fc04e800c8347 0x21bc3d180f301e2 0x196c08786db033e 0x23404788ab0126)) (q (w 0x1c446988e70122 0x1d402b807300a6 0x100416681a300aa 0x1b441ad81170536) (w 0x250c0ce891d01da 0x276212851e801b 0x344a182831161 0x3608b81ed0576))) (q (q (w 0x3453a81db128d 0x1c407688d30322 0x1d402b807300a6 0x3449281a300aa) (w 0x1e94409400d9286 0x6f405fc399086a 0xb543138931104e 0x15c00688cf0bae)) (q (w 0x1cc02a807500a6 0x166c14a40ed80e2 0x2df406789350a6e 0x204c0de87f9148a) (w 0x252c1cc80bf086a 0x175c07683c3079e 0x233c16a86271262 0x1d40298057001a)))) (q (q (q (w 0x3b6038807300aa 0x24a40e380bf1261 0x3446785d701da 0x15403a805300ae) (w 0x231a05fc07100e6 0x14d205fc0bf0c4e 0x138c49480d7038e 0x189c2a682d5123a)) (q (w 0x34467808d011e 0x15403a805300ae 0x1572076c07100e6 0x233c048808d062a) (w 0x1d40298057001a 0x43e038807300aa 0xf0c1ed81bd0261 0x24b408789290656))) (q (q (w 0x205440e807d0eee 0x3b441b80bf124a 0x1c4c00680bf124a 0x233c00b86ba817f) (w 0x1d40298057001a 0x24fc038807300aa 0x24c1eb40bf817e 0x209a048c6910122)) (q (w 0x19645cc40ed9492 0x61c589892d021f 0x6f449480ed124a 0x7b42eb81f3161a) (w 0x298c4378b031096 0x24fc3488c6b10d6 0x233c05f894714ea 0x1d40298057001a)))))) (q (q (q (q (q (w 0x252c038807300aa 0xaec680400d802e 0x3b638d880a817f 0x27a006c00d1285) (w 0x360a04fc0c5084a 0x32438d81230366 0x48c0d78124822f 0x4c635a81488247)) (q (w 0x842e784b50811 0x13e42d883d3045a 0x45e09181168323 0x1ba0cec8ff0c65) (w 0x19f452641a3822a 0x8bc14f81728367 0x1c14656816702ca 0x596025833f02f6))) (q (q (w 0x5dc2ca869f0b9d 0x1dbc15286b90042 0x13ec5a3822d16ca 0x1c2402241738c56) (w 0x7462c685a2808b 0x17220edc4f50041 0x76a0f2c4f5173a 0x76e1fd86f702ee)) (q (w 0x250c0f9c6230d59 0x24fa0fbc00d1242 0x233a0fdcc73000a 0x14c02b81f70122) (w 0x1c4039805500ea 0x84653a8091927e 0x84411fc0171295 0x219c49a42119286)))) (q (q (q (w 0x233a108c9430422 0x14c02b81f703f6 0x1c4039805500ea 0x344908211128e) (w 0x250c11f89430a8a 0x18a404841fb923a 0x14644a1800d1242 0x2464a180171296)) (q (w 0x242108c5191285 0x1d0a048c9430a7a 0x3cc18987270bae 0x205440e88490f52) (w 0x23c049843508a2 0x14c02b88cf011a 0x1c4039805500ea 0x253405a853d03f6))) (q (q (w 0x7dc44b84190e26 0x14e04889351286 0x14c498862d0421 0x3449089430a7a) (w 0x14e3898678801b 0x1ba02aca751389 0x8ac08d81110906 0x4b447c40578466)) (q (w 0xee01e803b16ee 0xee01d8d7711e9 0x25346bb8c330ad5 0x167c481857b0a16) (w 0x1c4c073803b0b36 0xee31d80171232 0x244201ec3c10ba1 0x5ec3e4403b8076))))) (q (q (q (q (w 0x1ce34589f880e3 0x1d601282f9173d 0x1c1c2a180c90295 0x2366e6829b0e1a) (w 0x12a2047c2730c05 0x26b2048c65709b2 0x140426540939172 0xc3446c830881e7)) (q (w 0x319c25382ce8297 0x7ee1c682a083ef 0x1efc446812f03f9 0x107c20e82b1108e) (w 0x170c59b853105be 0x254c02383b70766 0x25a40d388bf0d8a 0xec2cf84350bae))) (q (q (w 0x2c0c4a4412f801a 0x8fe00689f68423 0x282a123c00d0ebd 0x343c0424b801a) (w 0x186006806084a3 0x1e2139c00d0f09 0x1e0a03cc03b001a 0xd3a141c03b001a)) (q (w 0x1e22148c03b001a 0x1e3214ac00d0076 0x27ca150c03b001a 0x1d72154c03b001a) (w 0xec3b242df8076 0x3401d883a85c3 0xc2601d876085eb 0x2fba186c00d0fbd)))) (q (q (q (w 0x30ba192c00d0076 0x28da197c03b001a 0xec335433b8076 0x3401d8530868b) (w 0xe5601d8508869f 0xe6601d800d0abd 0x416006803b0209 0xece01d800d18a5)) (q (w 0x2fa21dbc03b17b5 0xec21e0c03b001a 0x114a1d8c00d0076 0x9021e9c00d0076) (w 0x341c442418076 0xf5e01d8a6c8713 0x6aa1edc00d161d 0xec4ff41ab801a))) (q (q (w 0xec25543e1801a 0x340944409801a 0x341df41298076 0xec01f43bf8076) (w 0xec0068202807f 0x1046006849c8407 0xee01d800d0d29 0x9d2209c00d1b75)) (q (w 0xc64182400d801a 0x98c4e2427581ae 0x35ac1fb42638b3e 0x10b606b889e860b) (w 0xb6c12880b705c1 0x21245398aab1842 0x1bf4622444d834e 0xc6456488ef106a))))))) (q (q (q (q (q (q (w 0x114621a81c701ae 0xd321a9c3530049 0x253c4b688730fe2 0x91a1a6c83912ce) (w 0x14044c1445385be 0x118606c83b688af 0x2672114c22900dd 0x21d2241c9771272)) (q (w 0x2b3c4f244938126 0x5be0b789d8893b 0xc32251c5ad0e5d 0x6bc04344a98266) (w 0x5be1ad816e8957 0x1482256c1210965 0x86c01d44b38a86 0x14bc61c44b98432))) (q (q (w 0x132e4de840f0f16 0x115626184bb08a9 0x11609281e10089 0x48a261c8210551) (w 0x179413041238e1a 0x88e6fd822284c3 0x369a26fc07f0a45 0xaec19143398672)) (q (w 0x11e626184788647 0x30120a5c2c50295 0xb1618c82b3160e 0x130e1508a530399) (w 0x3941b7850f01f9 0xaf461340fd805e 0x14266aa874a89c7 0x1132287c6970551)))) (q (q (q (w 0x146618d86fd0bba 0x207c10e800b08ed 0xa2c25d82470f96 0x365458d8499070e) (w 0x28cc43e877116f6 0x2124515889110da 0x24ec0e988471436 0x1c744b788cb0d1e)) (q (w 0x7c44e48349001e 0x6f419583aa8017 0x27045fb8add132a 0x211c51d800f021a) (w 0x25bc00589c50ace 0x270c0f889c90e3a 0x2c6bb89828017 0x17d42ed85188017))) (q (q (w 0x69c43987eb1092 0x2541e3854a8517 0x5ec1a1862107f2 0x232c14589591482) (w 0xe141c380051382 0x19944ca83150842 0x25bc0d3800f138a 0x27246bb89830e3a)) (q (w 0x5ec68a428b83e2 0x100c345810687f3 0x113429283091132 0x296c0df80b5016e) (w 0x7e4480840114de 0x11c389853d024a 0x27042f188cb1366 0xe1c155800b000a))))) (q (q (q (q (w 0x265418a8421070a 0x69c00789c50cca 0x35dc4c1871d12de 0x41e4ac81f11392) (w 0x10f45e8811b0041 0xb040588371087e 0x41c5f186210e0e 0xebc1dd8b0107f2)) (q (w 0x265418a84210516 0x27042f18665034e 0x2714005800f000a 0x7c44e48d771306) (w 0x118a058c71d12de 0xcac02c83c302a2 0x37ca058c0b1020f 0x1b4151822b059e))) (q (q (w 0x13e42a3802082a3 0x221a145c6f509ea 0x13fc20c87130a7a 0x1f04424883314ae) (w 0x69c2eb81c703ea 0x41c4ca83150556 0x35dc4c1871d12de 0x186c2f181088583)) (q (w 0xa2c14482c11382 0x35dc058810702a2 0xb02084c71d0016 0x5dc4e083fb0512) (w 0x2c33f86ab078e 0x8c456042cf8162 0x5441678109078a 0x35dc058800b0e3a)))) (q (q (q (w 0xb0432e89c08213 0x32bc1fd82890dda 0x5e412b86770e3a 0x2c40058109171e) (w 0x4344e04257820e 0x196412b83af0c1e 0x2c408389950212 0x35dc4c1871d12de)) (q (w 0xf9c33f828a8163 0x35ac33a83c7078a 0xff438f81d0820f 0x1bd437c867f02ee) (w 0x1ab2084c67509f2 0x19c401f42578dd6 0xc5416b8b391556 0x2652160c1a70556))) (q (q (w 0xb0414e81e70756 0x19ec565861b1382 0x41c08483f104ae 0x3c38e896f0da2) (w 0x260c00581f11392 0xe446b583791aee 0x360445d400b8162 0x25644ca83ab0786)) (q (w 0x1084189831b062a 0xe3c00589c50cca 0x260c0d381f11392 0xde438e896f1aee) (w 0x1a64107400b8162 0x3c38e83308163 0x41e3688d770016 0x260c4ca837f0581)))))) (q (q (q (q (q (w 0x4346bb812d1382 0x3a4007871d12de 0x1544e489c50016 0x271c00b800b820e) (w 0x10fc279846880ab 0x1c643588650820f 0xc9c1f7410983d6 0x7ae20f824683cf)) (q (w 0x1672107c3351665 0x1f3415442578272 0x9ee13d8584859f 0xbf218acd570a41) (w 0x19646ef803514ce 0x1f1444b853d0e26 0x103c20c84cb12f2 0x2f9c4b18449112e))) (q (q (w 0x274c2eb8017067a 0x61c03381528663 0x142c2b0898d1a3e 0x10642bd8713129a) (w 0x144c0db8897084a 0x19e00b89e90662 0x19c34080350d59 0x1c4c3494067912e)) (q (w 0x5c0338341027e 0xe5c01d889e827f 0x7140e08b0310f2 0x25e428882c91136) (w 0x175c033800b027e 0x27a446f89d3067a 0x27845f38963002e 0x1ed209fc1f300cf)))) (q (q (q (w 0x3ec1de816d0506 0x2c28084bd06f6 0x2d405d81c3129a 0x35c1558a5b14de) (w 0x2634654876d008e 0x4b46bb89bd133e 0x27a409f897917c6 0x2f9c4b18713002e)) (q (w 0x3762005c06713c2 0x3c40fe82d702d6 0x1ea43bb87e70fe6 0xaac166831905ee) (w 0x7aa033c96301ae 0x1c042fb894107ae 0x276c07a806710a2 0x6f40df80bb0cba))) (q (q (w 0x11c06b8a6f14b6 0x186c46f8ac5137a 0x2f9c4b183190016 0xd444c681a70556) (w 0x267a033c00b0c36 0x186c389806705aa 0x2e9400540678016 0x2ec03389788177)) (q (w 0x25e41b0845080cf 0x175c5f389630176 0x4b44cf806713a6 0x2b140054067937a) (w 0x70c1aa400b80ce 0x46c1b840678d32 0x11c410b84528177 0x1e7c07740f588ea))))) (q (q (q (q (w 0x7c400540fb8602 0x14042cf8d308237 0x54e1c18324827f 0xefa0b5c10308c5) (w 0x15642ad814f098a 0x20343a6874904e2 0x61c007414f94c6 0x37c07f416d81d2)) (q (w 0x2ef467940df82ea 0x61e152836482eb 0x13e427a87290b75 0x199c01041b7863e) (w 0x200c2e882a302ee 0x13ec29d8e03045a 0x70603c87da837f 0x32aa0e1c79105e9))) (q (q (w 0xaec50a41c58bc6 0x2dcc3958b5a83d7 0x1c4c08d80170a7a 0x53c444428383e6) (w 0x2b140ba84ea829f 0x197413d80390bc6 0x29d44cf80110c36 0x53c39740398506)) (q (w 0x265441785730b3e 0x14f438988970a3e 0x131a0a7c0171342 0x7f439784130da6) (w 0x1dac3bb8891181a 0x213c4288a1b14c6 0x11c45f8c0b108e 0xe1c1c28be712a6)))) (q (q (q (w 0x69c33280170842 0x296a0fec28312d2 0x9ee15880d1016e 0x5f413d841d05bd) (w 0x107c0a78247024a 0xe141c381fd0832 0x19940d388eb0842 0x35dc4be876d0236)) (q (w 0x254c45f8993008e 0x266c141896917ce 0xe63898be30072 0xbf44ca882f025d) (w 0xa0c5f38d7712fa 0x264c29e8011000a 0x265c3958b4f18f6 0x4608d87130072))) (q (q (w 0x4600880171341 0x1bfa01cc71b0389 0xae01586c70d92 0x16c653815b0a51) (w 0x137a097c2a507ee 0x1ba0a7c1250e36 0x147c29184290186 0x5fc0e7415b824a)) (q (w 0x5fc15a82fe82fb 0xc601882a082ff 0xa1a0e2c71b0499 0xb4439841fd854a) (w 0x25213dc5f5049b 0x2c846be805b011a 0x2360bd853f03a2 0x6bc0ca81250149)))))))) (q (q (q (q (q (q (q (w 0x1c6c1fb82ed0e52 0x65615d8063054a 0x1c6c0928a7f029d 0x6541f481ad035f) (w 0x16340db85a30b92 0xc320cac2bb00c6 0x92a141c2490fd2 0xcd404642c98cde)) (q (w 0xa9419983f6811b 0x75e1e281d685ab 0x68a0d9c1b3030d 0x15c010847f157a) (w 0x1b5202bc2310456 0x138401041a39722 0x78a16bc28502d2 0xdda0f1c3290586))) (q (q (w 0x95e16183d504ae 0x49438d809d029d 0x49404e815a829f 0xf4a0adcd57013b) (w 0x6a011c2950046 0x2c0417281630272 0xbd60ac83fa85bf 0xbcc17783330369)) (q (w 0x3f2177c38d057a 0x164c2cb859904a6 0x300c1e48b3f0e7e 0x3f653a87170726) (w 0xcc664a8ab90d99 0x33ea19ac2b105c1 0x11c4229433d8bd6 0x3c4f3435188ea)))) (q (q (q (w 0xd8607489ac86ab 0x18ba1bdcb8900dd 0x8ac16b83750e16 0x160c2c385711ad6) (w 0x142c0eb85b70916 0xe5e389850b1056 0x172a1e2c4a50a4d 0x2ac2b043d38a7a)) (q (w 0x243c1c68e010866 0x1112055c713057a 0x20f21eacac509de 0xf561ea893d0846) (w 0x1c4c25b85171bc5 0x1bc1ea84d31aae 0x1541d780c30182 0x2cc5f380e28183))) (q (q (w 0x191c326864b0182 0xdd42ea85e30456 0x2ac38980cd03f2 0x300c1e381d7024a) (w 0x4b400883c9072e 0x135429e839c8157 0x12241b3865705ae 0x75c389890f0bd2)) (q (w 0x2ac1f28a868167 0x7da055c7130166 0x242a059c2330d3e 0x363c2e740c18c12) (w 0x35ac1f48a0f095e 0x2cc11985eb0722 0x30e1cb80ab0866 0x8cc06185e103ad))))) (q (q (q (q (w 0x2ae38980ab1056 0x28d404884cf07a5 0x4d42f5890f06d6 0x5841b481d70276) (w 0x1c4c415850b0156 0x1ac3218c030182 0x20ac2f5850b02c2 0x2ac1b4890f06d6)) (q (w 0x14045d540918e26 0x1abc131893d0e9e 0x3c02a83af0d16 0x32cc49e40c19806) (w 0x228c29340c3801e 0x2e3c60c81510ca6 0x3040618ac514f2 0x300c0eb83c91c02))) (q (q (w 0xd7c1d7812d0022 0x49408a80a906d6 0x1c4c487812100aa 0x24402985e30baa) (w 0x3062048c0ab06d2 0x1c4c29185270a82 0x2ae0488799024a 0x3345c788f30a49)) (q (w 0x35ac1b78ac10a7a 0x1e6409287131806 0x30604880ab1912 0x30e25a84a70ca5) (w 0x2b02055c0ab0182 0x2f9c61940c19ad6 0x97c1b78373057a 0x3224061806f0182)))) (q (q (q (w 0x9e2061c0ab0122 0x147c2a28ce71866 0xaf40668657081a 0x1e6409287130e16) (w 0x30e06180ab0122 0x30c48780a906ed 0x2443cc87130156 0x30e29e8cc88157)) (q (w 0x14c389890f0152 0x8ac6ab80910f32 0xfcc39240e38156 0x14046768532822b) (w 0x2ac1158d568277 0x330408a8dac82a3 0x54429e851f013a 0x49402980e306e2))) (q (q (w 0x2443cc80ab0456 0x1bb43dc40538e26 0x148c67388f313da 0x355c3568be70a3e) (w 0x49460187130a7a 0xaf404887990456 0x14e0558053019a 0x37d204ec4b50149)) (q (w 0x29638580cd081a 0x2ae0668b1103f1 0x38e29e8713068d 0x456389853d11fd) (w 0x54627084d50b95 0x174a0aec15d0d59 0x544010815d054e 0x8c408a84250a2e)))))) (q (q (q (q (q (w 0x50c0a2813d06e6 0x14c055806b01c6 0x339a071c7130122 0x4f615e811597ce) (w 0x14c05580e3121e 0x1ba0a2c7130122 0x5140cc8427014a 0x14c055890f01c6)) (q (w 0x2332052c7130122 0x1c4c293851f0286 0x38c21380e481c7 0x29432283730d3e) (w 0x244055890f057a 0x1a22052c71300a6 0x1a4088867f1806 0x148a034c053014a))) (q (q (w 0x109c034853d022a 0x1a6389890f057a 0x149c28f81371199 0x243c15e80a500d2) (w 0x322409e40698e26 0x1c4c487836d00d2 0x72055c091014a 0x2ac389894d05ea)) (q (w 0x322425a806f04b2 0xd8c1b6809100d2 0x760528713121e 0xaf429e81150a49) (w 0x17a400e8655081a 0x294389890f06da 0x1a46448c3080d3 0xdb400e8655081a)))) (q (q (q (w 0x244389890f0bd2 0x30c0fc401d814a 0x20ac00e80a50152 0xe3c6ab40698e26) (w 0x7e4325836f00d2 0x244389801d019a 0xb7c0c7401d80a6 0x4e400d81590166)) (q (w 0x494172850b1602 0x162a00dc091003a 0x16ac2f2840b006a 0x17b428684ad0d02) (w 0x6c285857b112e 0x4340f880170e26 0x25cc57c8520803b 0x15cc0ef83e10832))) (q (q (w 0x1f845398a090e5e 0xaac44d88991096 0x254201ac055191e 0xd602a8035085a) (w 0x4b40088be70d8a 0x46c29e8d7703e6 0x4341ad8017001e 0xd2029c01d0036)) (q (w 0x4402989670eda 0x5c007811b0a7a 0x7400d810d06b6 0x4b40f98d7717ce) (w 0x16b4087800a803b 0x87200ec01b003a 0x30cc3de4035859e 0x166c2cf80550ee6))))) (q (q (q (q (w 0x352c4b381c710ae 0x35dc4c389850a7a 0x6c096801117ca 0x5c0078713003a) (w 0x1cac131863080a7 0x22045fb87e480d3 0x226c50f8069158a 0x6c59d87910f1e)) (q (w 0x3c09680110556 0x7408d8053002e 0x22d2034c0550a02 0x25c42808b3b0b5a) (w 0x6c008805500d2 0x7408d8053025a 0x743b18772803b 0xb3400d87130a7a))) (q (q (w 0x6e38e8be700a6 0x15200ec2e30a29 0x383c0074053805e 0x2d041a1834101d2) (w 0x1c94195801b066e 0x5c3898ac50a82 0x32d2034c71317c6 0x26041da831300fa)) (q (w 0x4439289571682 0x2f9c6bb853d001e 0x1a400b811b025a 0x1a6389801b01d2) (w 0x167c5f3812d04a9 0x3a403e882d0a02 0x15403484490036 0x24600b800f0236)))) (q (q (q (w 0x352c1da82bf0699 0x4b429e89510022 0x261422b8be50b3e 0x5c00780910e26) (w 0x1a4224801b01d2 0x6c611409180aa 0x1c4c28580690892 0x24429e857b0122)) (q (w 0x12f417e80548123 0xed416280d7130e 0x2f9c007801112a2 0x6c0748017025a) (w 0x23ac38980690892 0x7c400d80e90016 0x259c00b816c8017 0x3dc29e801b0016))) (q (q (w 0x5c1aa400b8e26 0x43400d800b19fe 0x35dc04881f30122 0x3e5c786ee8017) (w 0x193a008c29110d1 0x2ea00bc65100ae 0x9fc12b401b819a 0xb0c01780131abe)) (q (w 0x1174042808907b2 0x26ec3f7898a8027 0x4744d6402f8016 0x1842034c00b133a) (w 0xcfc027408582ea 0x2c31a4089841a 0x29600586368123 0x2582054c00b13a1))))))) (q (q (q (q (q (q (w 0x2c4c540ab8016 0x2ee00589ba8167 0x277a061c00b13c9 0x2c4ce40e38016) (w 0x3de00589d881d3 0x25da086c00b11b5 0x2c5f6410f8016 0x1460058050822b)) (q (w 0x1cd208dc00b1a79 0x2c5d4411d8016 0x4de0058ab6825b 0x30aa09cc00b15e1) (w 0x2c5b3413d8016 0x5160058c148287 0x24a006c00b0019 0x2c24940938016))) (q (q (w 0x566005849c82a3 0x23b20aec00b0905 0x1c44c400b8016 0x1c2c06e40079236) (w 0x187c4038a85082a 0x5862b6805481bb 0x3720b6c56900a9 0x8cc02b40dd8a52)) (q (w 0x5d62f18bd480af 0x28b20c7c53b09ed 0x1c0c43b41998666 0x50634f814083bf) (w 0x79a0f8c2bd03f5 0x187408341e78c4a 0x78e39481e2820f 0x6aa0f9c3cb1a69)))) (q (q (q (w 0xb0c05640298052 0xee000803a815b 0xc0a00cc53b0031 0x134c22c41ab80d6) (w 0x600084b883ef 0x54a0cac3330329 0xca404c41538702 0x5962a181648133)) (q (w 0x4ba033c3bb00cd 0x14160412f8666 0x836285805483f7 0x152040c08100a9) (w 0x123402a421d890a 0x95e23e805484ab 0x152131c48b00a9 0x15f402a42798af6))) (q (q (w 0xa462bf805484ff 0x152153c58100a9 0x16bc02a42bf8b56 0xb162c480548583) (w 0x152167c48100a9 0x46402a411f823e 0xb5e24380548233 0x152090c12100a9)) (q (w 0x15bc02a42df8ad6 0xb962a7848e80ab 0x5a17ac54f0b71 0xf0c04c4017867a) (w 0x4be30f812e8133 0x297207cc0f90525 0x38a149c5df0d3a 0x4f217ec0f70cb6))))) (q (q (q (q (w 0x15209ec2fd14ea 0x34ca17ec16d1c22 0xc6c05543038126 0x1cf41628a4c8657) (w 0x11b40b642c58e7e 0xd8400980e8866f 0x9ac01a433f8556 0x9ae10a84e2806b)) (q (w 0x9121a0c1c71229 0x5b2044c2a50112 0x10d40dc42458102 0xc5c05541b98bbe) (w 0x13d415f85ce862f 0xd1e0ee8c7c8687 0xd3613f82a700dd 0x1332122c2910489))) (q (q (w 0x10c4273802d1036 0x174a016c59f08e6 0xb9c2e642918b26 0x171c0d140ff81fe) (w 0x163c27c888b1792 0x29341d383930006 0x68e15f816c8007 0x95c0b642e784c6)) (q (w 0xd6e131864e84af 0xed41fa8d6b06c1 0x97c1b2435f875e 0x12bc0374363853e) (w 0x14fc2c982910356 0x6ae0ae817b06c6 0xa421b3c25500a9 0xa461b18685095e)))) (q (q (q (w 0x173434f88a71449 0x1c1465688d702ce 0x59e025817b0a92 0x9ee4248a7304f5) (w 0xa460bd82910d01 0x5ec51c873b01fd 0xc4c2a4829102ce 0x2f3207fc15d0096)) (q (w 0xcc41ac859b05f2 0x28c40d080a90782 0x20b41b089410bea 0x211c50f841f083a) (w 0x20cc1bc83930ffa 0x1e4443a878f00ca 0x300c08a814518ca 0xaac071810d0cb2))) (q (q (w 0x3fc05d80e90166 0x1a020b3c0530a02 0x11e20b3c1670d86 0x298c4708b4d092a) (w 0x1a6434b85db08da 0x2a0433988890d16 0x30c071872f163e 0xcc62cf85010c72)) (q (w 0x1d653187f900e9 0x1a5c15483bd0979 0xd66125889f0d32 0xb441ac84610be9) (w 0x222401b8731048e 0x15d42bb8075108e 0xaac071810d0662 0x107c25440758186)))))) (q (q (q (q (q (w 0x1cbc39882d10bf2 0xde4238889006e 0x289416e80b50715 0x223c3f0823b070a) (w 0xd6632c80c30e5e 0xa5400680b9048d 0xb742ee80b9821a 0x223c42587e10bea)) (q (w 0x43412383870e62 0x15e41ac4369852a 0x107c20e836900ba 0x30c05d86590832) (w 0x1b821acc295107e 0x3e4125886d09d2 0x17e41c283871092 0x43432c835910f6))) (q (q (w 0x1f5c15480c30176 0xd6607188bd052a 0x36418387470a65 0x32183c6fb0676) (w 0xc1c3c885030a0a 0x73c07c888f16be 0xb440d081a90e62 0xaa43eb8a5306b2)) (q (w 0x22f466a82950542 0x298c50187f9169a 0x142f18075006e 0x19640618681026e) (w 0x2ec15580e3021a 0xdc07f81aa806f 0x7b407480b301fe 0xde0b3835502ba)))) (q (q (q (w 0x139c34b8b251179 0x36c06c800c81ff 0x846b8817481b7 0x29cc12685f882cf) (w 0x226c44c884b0357 0x6ae42481aa839f 0x93607483170165 0x18ac0c5825d0425)) (q (w 0x10c429b404b8096 0x148413e8c188317 0x1b9406384a107c6 0x1bc3438d6b02d2) (w 0x14fc0e8822f0ba6 0xa1c1b1869f02f6 0xc4c152804b051a 0x57412680370366))) (q (q (w 0x178c35f835a806f 0x5a634c850e8097 0x75c0108d6b0035 0x193c1318255043a) (w 0x6ce63685e3067a 0x8be06188a101c5 0x106405a853f0629 0xe14121841105ba)) (q (w 0x1f6c147805d0476 0x21c403c82950db2 0xeec1de884b0fc2 0x1cbc1cd888f1122) (w 0x8bc27384e90cca 0x434126815d03da 0x38c07480b30556 0x1761aa80c30176))))) (q (q (q (q (w 0x298c3a4853f1729 0x1e6061866d1112 0x1d2c07c83bd0381 0x2d7c4448a6319aa) (w 0xd143a541c18e62 0x104a117ccd50e92 0x73c40d844b16fa 0xe1c125822f1136)) (q (w 0x139c27480790382 0x15cc05d810d09ca 0xb8203cc0c30cca 0x9442a882f90f0e) (w 0x17743a4874b0952 0x298c3bd841f0df6 0x21c442581ab04f6 0xe1c437886d10d6))) (q (q (w 0x1b5c16982d1070a 0x7b4332807916ba 0x2cc155810d02ba 0x30c05d80e301d2) (w 0x174126817b06aa 0x193c2f1808480bb 0x85436540798bc6 0x804328836106be)) (q (w 0x1d430c81b3043a 0x1994327831318f2 0x1e406185e301c6 0x1a2c0b786910152) (w 0x5741aa817b00ba 0x3a40598037049a 0x28c4054405d81c6 0x9ec42a80758056)))) (q (q (q (w 0x2ec05980f7028a 0x30c071866500ba 0x75a02ec05d0d86 0x58c0b3407984c6) (w 0x8746a8805502da 0x333c02e40858096 0x5940ae405d806e 0x142202ec05d049a)) (q (w 0x5961dd86a70396 0x59e12a85e90c9d 0xa94333842b0519 0xd542cf80068357) (w 0x3a4059805d0356 0x6ce0ae824d006e 0xd543b7859f005d 0x93401b805d0356))) (q (q (w 0x75a0d5c0e902ba 0x2a430f828d004e 0x17415283130356 0x6cc1b0815d049a) (w 0x29340c88002804f 0x30c0bd81fd051a 0xa941268313004e 0x75a013c15d00ba)) (q (w 0x64613f8db30686 0x1d3c2cd853f0b99 0x22641d783550d16 0x6446b5836100fa) (w 0xa3400180c30166 0x7f40bd802700a6 0x174189815d049a 0x8c2d485368357))))))))) (q (q (q (q (q (q (q (q (w 0x175c2fe82fb0936 0x11bc05484350f5a 0x39c07481ed0356 0x1dbc05d83550da2) (w 0x21544168815006e 0x6446b5836100fa 0xa3400180c30166 0x7f40bd802700a6)) (q (w 0x174189815d049a 0x482001c02704f2 0x8e08c81671596 0x75c010811f153d) (w 0x9e1c6804b18da 0x2ba00bc01713f5 0xde02a816d02c6 0x1c6c3868d730249))) (q (q (w 0x230417e82ea80bb 0x17ac2f485b2815f 0x1fa0aec71b0e16 0x58e38d829b1ae6) (w 0x824105862b009d 0x28d403582e48323 0x173a035c01f1596 0x4d41c884d910a6)) (q (w 0x3345658a350466 0x98209ac4f5003e 0xc0c1b041ab884a 0x3d431f41b381d2) (w 0x18e409e810d0c7a 0x7060f0814a81eb 0x72e03888011175 0x7441518bff08c9)))) (q (q (q (w 0x5ec45d853f074a 0x14fc0e841cf8786 0x252405441d182f6 0x169c0c541fd8016) (w 0x52e0ea814a8317 0x12ca100c1250246 0x106459542098852 0x324104420b8a4e)) (q (w 0x68e16b81a28413 0x19fa117c0351465 0x154011c023023e 0x10141cc423b843a) (w 0x9540d540098012 0x1f3c1be82508357 0x90e15683950782 0x8ba126c2af0669))) (q (q (w 0x318434784bf02ae 0x44354415795ea 0x6e119801a8023 0x312117c2c10041) (w 0x732119c70d06ce 0x178c2484185830a 0x47c16082de839b 0x198c0d285f4823f)) (q (w 0x8840c441a58bb2 0x2c5431f41898392 0x293417e845a8393 0xb14632825f14ee) (w 0x163c59f8c03041a 0x22dc66442218e2e 0x27e04f81e71b36 0x2bd443e859b066d))))) (q (q (q (q (w 0x163c1488ccc84c3 0x6ae10681aa84c7 0x28ca0abc19f02ad 0x318434783af04d6) (w 0x2fe445d8b22833f 0x117416588d50faa 0x75c1fd426b879e 0x5dc1e683fc84f7)) (q (w 0x8842cf813a8523 0xac1aa8c03028a 0xa8605580d70556 0x14042cf8b3f0365) (w 0x2ca0d9c2210b1e 0xa8607482770542 0x98e601853f04c5 0x107400042a18542))) (q (q (w 0x19401681c90276 0x5bc11085010b3e 0x300c09e80f7028a 0xac1aa80e30156) (w 0xc9c0568361055a 0x2ec13b80b30542 0x4fc122400184c6 0x10fc30b84db09c2)) (q (w 0x5bc50983af0e52 0x73416385d50bce 0xab4000862503ce 0xc9c05681dd06c2) (w 0xac05983550542 0x175c0d9400184ee 0x3dc38b80e30d1a 0xb600080a91806)))) (q (q (q (w 0x32641d8880f03dd 0x1fac432836107b6 0x19407e8439086e 0x2c6452a88330f1e) (w 0x318c05980030556 0xb41aa80530a02 0x300c09e80f70d1a 0x175c08680e301d2)) (q (w 0x50a016c0010152 0x86c10c83b90986 0x72469888550872 0x1a441568bdd1632) (w 0x3dc09e80e30152 0x8e400c80ba81fb 0xaec4528bc50277 0x3f405983a30402))) (q (q (w 0x14042cf80ad06c2 0x2a42eb81ed0442 0xb419382f70002 0x660180f70e2e) (w 0xb4000826b06a9 0x81c0cf400194ea 0xfea016cae90bea 0x243411040a18142)) (q (w 0xd841568a7501c6 0x2cfc08780b3022a 0x318c00087170b1e 0xa9430f8a608003) (w 0xc9c14880dc815b 0xd0c11740fd854a 0x1bc1a68179104a 0x2d8c33d8805053a)))))) (q (q (q (q (q (w 0x1aac2f1861d09f6 0x4fe1c8827a822b 0x28520cfc0fd021d 0x110c0628ad70102) (w 0x8a040c04b02ce 0x1082011c119171e 0xcfa08cc3850352 0x79465141b3855a)) (q (w 0xc9c50981410522 0xf0c3b78b65054a 0x3741e6832c839b 0xc9c056804f03ba) (w 0x5a42608b1a815b 0xa7401040dd8552 0x14a40838b63040f 0x14ec0388de9009a))) (q (q (w 0xa0c2fa41078c3a 0x1aac65342218266 0x4fa122c6590b5a 0x4209fc4f502f2) (w 0x13ec46142638992 0x912135c61d020e 0x9c400842458c3e 0x167c6478a1d0f56)) (q (w 0x463fc8a630a02 0xc213bc2550cad 0xed45e58aa102fe 0x2040af82988063) (w 0x2a641a387070466 0xf2025c04b0e52 0x96437b852902ee 0x41c1358d5704be)))) (q (q (q (w 0xf629d861d09f6 0x355c39486770325 0x20632480710396 0xc2464d832f14e1) (w 0x1404281850504f2 0x57e2cd8c9a820f 0x1bbc37884f5040d 0x37a433f41778cfe)) (q (w 0x35aa0bfc53b16ca 0x3020c9c18703a2 0x1bd414584f90462 0x81e28382428183) (w 0x8ee13f86750475 0xe543e981a10311 0xaac2eb825104e6 0x95415380548313))) (q (q (w 0xdc411580cd00de 0x8ec0118d6b01ca 0x33403c8054819b 0x5fa011c20d0046) (w 0xb2203cc76f1aea 0x434040cd8ce2 0x5fe000868681cb 0x2382061c0010185)) (q (w 0x409b423b8002 0x8160008204826f 0x562121c0010805 0x448541598002) (w 0x6000833084bf 0x9ce07481bd1795 0x9ee1d98cd30529 0x1a0c0ba825503f1))))) (q (q (q (q (w 0xef417f41758462 0x5f634c816902fa 0x5f436c8b71051d 0xcc14a417d8fb2) (w 0x287c019c89901a6 0x1c043c788330fe6 0x1e4452c820681a7 0x53444788890342)) (q (w 0x4341b0811d055a 0xca08ec0b30186 0x34c0c487eb10aa 0x91c0b282ab0bae) (w 0x169413382a88067 0x1d343a58aa1019a 0x1443e088990aee 0x34e0d3807d029a))) (q (q (w 0x14140c183b90019 0x21d456d812d0a06 0x2dfc09587dd14b2 0xdfc156810d061a) (w 0x4ae06180b306c2 0x4ac0a685f1089d 0x1a2c30086f509ca 0x1dbc05d8949086a)) (q (w 0x19bc3388659054a 0x9b42eb8879102a 0xd8403e88551132 0x30c05982790046) (w 0x21d42958600825b 0x5343ee874d0256 0x43c0d388d100a2 0x226443c826d025a)))) (q (q (q (w 0xd84156807d10aa 0x175c05982790046 0x4ae061866f0ce2 0x15dc65886a50649) (w 0xd8408e82ad0d9e 0x175c05980c3021a 0x2cda08ec5010b3e 0x10d442c826f030a)) (q (w 0x2ac05d80331062 0x4340f681930ede 0xd24280859f0bae 0x1340c78d4e825b) (w 0x1c422381790cfe 0x326c27d80771bd2 0xd3c055414d8a76 0x2543bd81cf108e))) (q (q (w 0x100421b814d0176 0x59608780a9021a 0x5941268b270e01 0x43c0d381fb01d2) (w 0x33412887bb025a 0x4342b9872d0aee 0x196405485d70c72 0x167c061866f0ce2)) (q (w 0xf0c06040cd8a02 0x2164017868b01d2 0x175c152876f0176 0xe3c050402f8a02) (w 0x2bf2050cd570546 0x1f841a5880d0252 0xe1c334888f1112 0x2840b2824d04a2))))))) (q (q (q (q (q (q (w 0xabc15880e90786 0x167c061810d0556 0x28608781a70a02 0x3a41bc816b0ab5) (w 0x20cc01f807b0f6e 0x43c0d380a10f2a 0x140408e80cd005e 0x19c4337812b0b3e)) (q (w 0x18e405980c30cb2 0xfe05485d70da2 0xb843e78105043d 0x140c28280bb083e) (w 0x1e4452c81070be6 0x21e413681a11096 0x2264210888f1112 0x1f41bf8d0710aa))) (q (q (w 0x4642eb810d055a 0x9e4011407b8186 0xffc19380e88047 0x49c0bc83910066) (w 0xa9401780ab171e 0x30c08c810d0326 0x1ec1b080230b3e 0x2cc31c80a9007e)) (q (w 0xefc21b8d2a805f 0x2e7c462826d049a 0x28ec3fc887504a2 0x1084423838714c6) (w 0x43c0d38b13116a 0x4642eb810d005e 0xd8401185010186 0x18e4054803f00f6)))) (q (q (q (w 0x125c449402f8166 0x15d43978673111e 0x8c2cf8501005e 0x175c01f807b06c2) (w 0x18e405980c30152 0x1f7452c8356805f 0x43c10a88d100a2 0x30c32c82450ca2)) (q (w 0x222019c6ab0bc6 0x43c30f80fd04e6 0xcc210819b034e 0xd8403e837f0fd6) (w 0x2cc06181150046 0x7d400887be8067 0x1b4431c8b83037a 0x31e414486ab0bf6))) (q (q (w 0xd84636864f0516 0x9ac08781a701a6 0x30c0868659048a 0x67a01fc6ab0bc6) (w 0x1c40480e900a2 0x1e05980c306fe 0x11bc37b813f171d 0x14635582a50c3e)) (q (w 0x11c0088a830621 0x73c23180ab18b2 0x17ec36883c30586 0x98c29c40118176) (w 0x1fe46478271169a 0x1ee280859f14c6 0x11c05a838b0155 0x302c62f82db0832))))) (q (q (q (q (w 0x1ec42387bf0fba 0x91c3ec83b701b2 0xe1c08c810d0496 0xaac06181a70842) (w 0x27ba03dc501116a 0x3a403d8575083e 0x2ec21083790022 0x43c01e8095034e)) (q (w 0xd845e38d5700a2 0xcc2cf803f000e 0xbc2fd85e30d56 0x18e405980c30da2) (w 0xd1c68c82328023 0x1ca4025825f1532 0xc2017c5e303ce 0xb9c017403182aa))) (q (q (w 0x42a017c20d04f2 0x1e44197833b0f9a 0x3a40178501173e 0x22f463481a10062) (w 0x2264210884b14b2 0x17c44788890fd6 0xab4454807d06fe 0x18e408683610236)) (q (w 0x199408c8005026e 0x2cc1aa801101c6 0x75c0ba40318186 0x47c17382990042) (w 0xce2f1820d04f2 0xfe6478b4d02d1 0x212c3f6887102f9 0x1eec01f889b113a)))) (q (q (q (w 0x42ba85770496 0x7b45d380e90556 0x4642f18005021a 0x1606180e30cca) (w 0x9c406e80091a55 0x203443688bd173e 0x211c4248a630ff2 0x199437e824d0bea)) (q (w 0xb6a004c5010b3e 0xedc06880b7002a 0x91c128800915ce 0xe1c28081190496) (w 0xa62004c6650842 0x125411d806f0222 0x15c04580ab0012 0xdbc081822b011e))) (q (q (w 0x4341e182c308c6 0x10841bc83490bc6 0x1994002810f034e 0x2e2004c0c301c6) (w 0xb6c18080ff077a 0x212c3f087ed15e6 0xedc408889b01b2 0x92c1238061007e)) (q (w 0x42ee85db0aea 0x3a41558067116a 0x69c21083870012 0xcc2808005021e) (w 0x19942f181190062 0x43400880e3026e 0x161aa80b30186 0x7f45b4815f0175)))))) (q (q (q (q (q (w 0x3a2004c0f70152 0x326c087852d015a 0x22242cd81a70f22 0x341c0038421111e) (w 0x2cc06182ad06fe 0xebc60e81da8023 0x5fc4398d6b04a6 0x11bc0558b7901d2)) (q (w 0x64c152861f01fa 0xf0c58b40158166 0x90420d800c8063 0x22d45a685030a0a) (w 0x1a8410a803101d2 0x126431e86410d46 0x28ac4488ab10952 0x10844238a1b06f2))) (q (q (w 0x5408781a70ace 0x441b0811f0a52 0x51410682790012 0x1fac3e0813d0232) (w 0x3dc1f0889910aa 0x1b44059810d0186 0x20341a883988013 0x211c1c382af0562)) (q (w 0x69c2b3842115ce 0x1c1b08015021e 0x9c4345800b0d42 0x167c2808b9f191e) (w 0x4f408c81450012 0x3dc1f088990fd6 0x1e059810d0186 0x24ec4238a2b04c1)))) (q (q (q (w 0x99414a87d701f2 0x1b6410682790b52 0x5bc62b8af5117a 0x21b444c800701c6) (w 0x4f407b811907c2 0x2cc061810d000a 0x3846b0400586aa 0xc3c1fb8291000f)) (q (w 0xc9c39488bb0322 0x68c0904009854a 0x7640ea802107ba 0x642006c2c3023e) (w 0xfdc0068565000e 0x47c15283c3064e 0x1e0c98279041a 0x13745c789090299))) (q (q (w 0x326c0bc804d05ea 0x13ec03b8de900e2 0xca45dd400d8a76 0x461e1817b03a2) (w 0x73200acbc706f5 0x2201fc2c30a76 0xebc658404b9946 0x2d642ea8279055a)) (q (w 0x79c163809f06c2 0x14629d8ba7064e 0x6cc02985010f21 0x1425080b3028a) (w 0x2ac2d0829480af 0xde42ba8365048e 0x223c33487310e5e 0xf7c07485ff00ae))))) (q (q (q (q (w 0xf8441688550526 0x5cc15280bb03a6 0x14c059810d0186 0x14250813d01ee) (w 0x69c2808ae680af 0x43a02fc1b300a6 0x514059805f00ae 0x15e00284a1027a)) (q (w 0x1402b802b0151 0xd0c39483fc80af 0x19e5ba802480bf 0x1bd2038c38311b9) (w 0x14fc47285d30d3e 0x61c0bd872909ea 0xa9402b8003051a 0x1ee1e1830480ef))) (q (q (w 0xebc2cd800b0e9d 0x2060e586490102 0x4040bb80c7171d 0x25404881fd01be) (w 0x215444c80810176 0x14fc008836100fa 0x30c02b80030626 0x5ec03b83550166)) (q (w 0xa94148804a8023 0x12e02b83130006 0x14042cf83af0385 0x7942b982790282) (w 0xd84156837f0096 0x14ec315803f01ee 0xc4c03c8b650ede 0xa9408680c30006)))) (q (q (q (w 0x15c055831b021e 0xb9c004403f8166 0x1eb41068279037a 0xc416885519ba) (w 0x302004c43500ae 0xd841e1807b0cea 0x30c33f800900fa 0xc15282910166)) (q (w 0xd82004c0570626 0x8e442a800700fa 0x2ec00480f703fa 0x30c00185d7007e) (w 0xc6c08780a906aa 0x2cc02b80110156 0x15c1ef8002800f 0x1a7c1434007800e))) (q (q (w 0x13d41518bfd0ba6 0x31c294802100de 0x74404a810101be 0x5ec268803d0a7e) (w 0xc00380fd0626 0xcac059400980ae 0x3f408780090023 0x1e00380570006)) (q (w 0x2aa004c5a91801 0x80c4a4403f8b42 0x14ec29f80bb007e 0x2dfc05a824b0a42) (w 0x1f9c39b82d90ae6 0x6a44478419093e 0x2b9c3c880650e02 0xdfc41688550a02)))))))) (q (q (q (q (q (q (w 0x14c08682ad00fa 0xfe06186650bae 0x7ba025c6c30009 0x724426826908be) (w 0x3dc0a180750d1a 0x21540d488650096 0x20cc573878f00ca 0x4c07482ab0a02)) (q (w 0x175c332803f06c2 0x1c07180b30186 0xfe054800500a6 0xfa025c38f1719) (w 0x2d7a002c0050056 0xf3c33288bb0512 0x2a427680f70d1a 0x4c1b0837f01c6))) (q (q (w 0x140018007026e 0x31201fc0c30166 0x33bc20c8707033a 0x26c28081bd00ca) (w 0x199405485d70a76 0x6cc07b805301c6 0xd8403e885509da 0x49406180b30026)) (q (w 0xfc008810f035a 0x1c09b83cf0626 0x2ea01fc0050006 0x1f442a803f1462) (w 0x13b400980f706c2 0x38c05980c3026e 0x2a40028003000e 0x31a40048294807f)))) (q (q (q (w 0x1fd403e80ff1132 0x14418e83610176 0xbdc05981ed174e 0xd5401f80050006) (w 0x30c00380e30cca 0x4942f2844080af 0x784020842708f6 0x78c1d580591ad6)) (q (w 0x5ec02b811b0132 0xc01f831301ce 0x2d7a020c007000a 0x3dc0b781d301f2) (w 0x2414a87d706fe 0x199402880bb01fe 0x2cc03e889918d2 0x2e9c1b083550186))) (q (q (w 0xc0208011021e 0x1c071803f000a 0x10bc024803a8013 0xbc2cf8501004a) (w 0x22644478c690012 0x1f445480ff105a 0x2e9c02883610176 0x1040558011021e)) (q (w 0x38c05980c30cca 0xd5401f80050006 0xe01f802b000e 0x1fc6c94005859a) (w 0xaec38d8c3f121e 0x83c0c840078006 0xa6c08482551182 0xa9438d870f1226))))) (q (q (q (q (w 0x26001833302ba 0x87417e80eb05e1 0xc106871b04fe 0x9629d81948023) (w 0xbe001853b029d 0xee0018255015d 0x1d6201fc3830e6d 0x147c23585bd0dc6)) (q (w 0xfec00184fb0e36 0x641cf81bf04b2 0xc2df83ad0e36 0xfb414d8dce8083) (w 0xf44215822d0876 0x97427d8bb30082 0x1c6c00c839f037e 0x10600185bf075a))) (q (q (w 0x12600183210295 0xc01e80430edd 0x355c104806e807b 0x83400340518006) (w 0x1b413f8084800f 0xa02bc20d0bc6 0x8a403f405983d6 0x93c14d8d0f0196)) (q (w 0x178c02b865102ce 0x65a03ac0030e36 0x306400f823503fe 0xb9c2938d5902f2) (w 0x19dc6be80cb054e 0x5c403a8675171e 0xc355871b041a 0xec1d0803680ef)))) (q (q (q (w 0xde001829b04aa 0x63411a80ed0091 0x1afc036847f0ca6 0xaec0a481f300c6) (w 0x88201dc0030086 0x4c43b340498bb2 0x1de400140798006 0xfe2bb803e80f7)) (q (w 0x1c6c18f84fd00f5 0x704092407b8006 0x83402c407b80f6 0x81202cc0030e36) (w 0x9dc327827d0cea 0x95438582a5012e 0xa03ec0030536 0x7c0514081811a))) (q (q (w 0x14ec3b7802f013a 0x9e410680030e36 0x222c1428796810b 0xc6be822500b6) (w 0x22e15f822e8113 0x147c291842915c1 0x9e4106853b005e 0x2f2046c0030e36)) (q (w 0x111c0c78d7d15c2 0x1c6c64d802f003e 0x2b3403f401f8006 0x2f439481b10a36) (w 0x16341cf85bb07d6 0x1c6c29d801f1aae 0xa00fc003036e 0xf140b04025804a)))))) (q (q (q (w 0x38462c8d41014e 0x82047c0030e36 0x17040478bf904ae 0x804152829100be) (w 0xaec031858d032a 0x19fc59e40218006 0xc021807880bf 0xc0ee81491ac6)) (q (w 0x6ac02b80a280f3 0xda047c0030086 0x15c0318199054e 0x25e00180430bc6) (w 0x26600180c90246 0x1cbc03885750495 0x5ec66f4071979e 0x171411b409b8006))) (w 0xe7c1f5843d1212 0x14ec01780190b1a 0x49415d8bc50e36 0x9f8006)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4868360205003859798137156892287026),(1,180),(2,53),(3,129204898562138),(4,40047780603588391912683099577136783450),(5,128658296529007),(6,628946386408610624574084939867),(7,8892402629447505281180),(8,881484643265441073683515195482),(9,17114292407),(10,596759038729742035899320328348),(11,71939794188743396801601717),(12,1098993771289608348),(13,71031550094847359164178591),(14,9003069553399569858709),(15,8892366581955567214728),(16,8892159406476096634970),(17,132506923262042),(18,132504641527977),(19,8707921675709484277850),(20,22971509232241996432949276),(21,2089191),(22,463044283272051745643356241956),(23,14765596834),(24,103366643867818),(25,129208119943258),(26,23576378033471526839533598),(27,4787230566592684670257923144179802),(28,1058472920119468213),(29,1058472918508822697),(30,16175128777),(31,14020088505352415830045),(32,9408924963862813900936),(33,130307631521961),(34,1044962121304572087),(36,107598382924358211271630852),(37,1058450378587521197),(38,11275534473),(39,13423018121),(40,110512462594201),(41,2089050),(42,990907380299677786),(43,8707921675710692278362),(44,129208119910490),(45,1085470876437389472),(46,950362887817699497),(47,8892389103801457688732),(48,1842014031989407748),(49,112162334195881),(50,486442641329258546),(51,209465488662550),(52,6863008534121595781202),(53,72846562340419668203036763),(55,13691617436),(56,118790981865642668830711812),(57,1720506457818357815),(58,71939794188746145312079962),(59,8892389116447452250202),(60,132506654793897),(61,1040432681274638488),(62,4888650044970007333097772579831898),(63,106664775925909),(64,1974425),(65,213307470626844),(66,132504641413210),(67,102816485286052),(68,76775681952644954209042601),(69,14966702170),(70,13490380890),(71,8671010156670814068826),(72,128108541313192),(73,12483739699),(74,13423149193),(75,581901641678681755692542623834),(76,71032915135892214930153562),(77,12349284488),(78,1099008615703527629),(79,4868350293930268242021154483880072),(81,112163206635689),(82,131957033337000),(84,1884262),(85,1245208),(88,4685981960857706684457),(93,1638472),(95,140200014946470),(97,124),(109,2877989343313753554967),(113,1966192),(114,16108069098),(116,1490998),(118,100617461989529),(121,4685882854727601168409),(122,7342504655672929123519164234039314),(123,1917034),(125,153521491862228800730728398856),(127,572019282331426889),(134,5),(135,1376296),(137,815246651652620424),(139,99517749076121),(143,990907379293085786),(144,873801142919979098),(145,116010624819353),(146,1728674),(151,8892393620046274273449),(154,8892402629445827387555),(155,17047617766),(156,918840988759523476),(157,604178214123177934906570104923),(158,1917037),(161,1612420623699329062),(162,1917027),(163,1058467421688979645),(168,1860088912900014162),(169,314474551788383930695167729668),(171,520012608485546825750212538089488433618981),(172,25502244924),(173,1098997069824491682),(177,7158183478496469524629),(179,1071986469458436186),(182,999920077649821786),(183,131957099847791),(185,140203907424425),(197,1540300896851271702),(209,990907380635557978),(210,195720250761257),(213,1058472919515553882),(215,990910679036108962),(218,94569275629730),(219,132505178398901),(220,3948067147620339302422),(221,846779546632339631),(223,140203907711177),(224,1040432681274597528),(226,1058470169394167970),(228,33249445018061265269309482),(235,13825990843),(239,1040456321110311093),(244,8892389092256921264297),(248,102816485294239),(251,1099000918719471815),(254,1612417324895166537),(261,107603400947717343485460587),(262,1728602),(264,231454580465737),(270,129206375243866),(273,71333560175305834697695396),(275,8338784108061866098851),(284,572015983461097545),(287,255039224581488759049782706180),(289,8855509141299683459269),(291,1747438439814627332),(295,11476992165),(314,11437260579116140511257),(316,1810522),(317,117582129842010983120691230),(319,14832738394),(320,846779546229661850),(328,101167352119455),(331,948299853193923863182257569851),(333,13020602547),(340,215509513912350),(345,11437553315291949621273),(359,112713566543962),(362,1085471976418877609),(367,999920077649428570),(372,12550840473),(375,9002853380617925836948),(389,103366375415972),(401,103366375415961),(407,1765480878152605755),(412,6936791018366443921556),(414,1071986469458370723),(416,11437445226701466705945),(425,38386752332401215939969032),(426,2080894),(430,52178243255081865064906414398525161498),(432,1523770),(452,22971841336692315527544836),(461,4686036005156035461182),(468,102816485318825),(470,118761350144157),(480,225328059175747842285173432324),(495,17114734775),(502,999917878492258489),(516,118488824206723604269195310),(552,3800398614489477750809),(554,1477224113520582664),(592,17114734827),(593,208922913775708),(597,102816485286051),(600,13355929156956256428111),(606,69825095778326),(619,127008828203157),(625,104466155479210),(654,572019282264277054),(730,594249001847615632919595925564),(735,17114734803),(778,572007184616316953),(815,13577312605488443662409),(862,17114685671),(865,2089195),(928,115457101728133599696740407),(930,13356212885382383886439),(949,3514697),(968,231453774987314),(969,29621708125839919969280025),(977,3449113),(979,3514649),(980,3547417),(997,3186987),(1014,3449143),(1017,3547447),(1020,3383639),(1021,3416379),(1028,4686036004055584063548),(1037,3449175),(1040,3219787),(1056,4685914399168258334775),(1060,3416421),(1061,3449189),(1062,13355951675504417628234),(1068,4058747620860099182665),(1072,3416427),(1074,3481963),(1080,3481969),(1087,17114292398),(1110,104465887043734),(1111,73751264213560905136619668),(1137,1099005316765753507),(1159,134156190769330),(1161,1099007515789009059),(1165,1720444882952609847),(1278,126039519534694910909194347),(1290,1099007517198532786),(1292,11437260579666835947545),(1293,3481957),(1295,3481959),(1303,1630371791967707210),(1305,1630365194897940522),(1324,3383611),(1329,3383679),(1337,3416445),(1350,131957099831405),(1351,1486237360290619461),(1354,227057674731582),(1368,208915598762076),(1385,31133455745708161044389913),(1395,486442641329111076),(1396,210563725279268),(1403,1540282755110592537),(1408,1058450378654703779),(1412,8523323606392395554974),(1413,33249260510079333622497321),(1414,13208364209366475661353),(1421,1657393389933281360),(1429,195720318378052),(1445,38387564232380472663433271),(1446,210015244181535),(1451,11585127268431583174682),(1479,132507057873052),(1487,210015244476478),(1491,127006143865001),(1495,13355938164705535516714),(1506,101167217918109),(1507,8892402629447102455981),(1510,188022797328406),(1511,208915598368813),(1531,13208440772759499759657),(1538,14093884491596361588791),(1551,34156102471260893316792361),(1558,1603350193733214249),(1579,1720444884228071515),(1582,1878059875398467634),(1584,1720444884228071486),(1613,132506051117257),(1619,1085498367919587497),(1624,572011034853228594),(1633,495455339551465540),(1635,195721459228708),(1678,1711499815500619836),(1692,11437553315291882373142),(1707,1810604),(1708,9003002015350695411860),(1726,13691756725),(1729,1098993769343295636),(1731,1040435979809628329),(1738,13577366650333441122352),(1744,120960373399705),(1767,846777897163571364),(1774,990910679237517497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474094 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3682050c08b05bd 0x29e0018279041a 0xa056c71b0005 0xe3400140af8666) (w 0x2de15e80028167 0xa05cc2f30005 0xaec00140bd85da 0x31617180028183)) (q (w 0xa063c0c90005 0xc7c00140c98196 0x33645680028197 0xa02dc05b0005) (w 0x244c00140d1915e 0x3665e2800281a7 0xa06ecd870005 0x373c00140df9afa))) (q (q (w 0x39e6d0800281c3 0xa075c2e90005 0x7a400140f98272 0x4064fe800281fb) (w 0xe22082c1130005 0x140144107800a 0xa61d48002800b 0xa031c0630005)) (q (w 0xeb400140438086 0x42e0ef80028213 0xa088c29b0005 0x1fc00140ed81da) (w 0x44e191800280ff 0xa08ac1230005 0xc2c001411983e2 0x21e04380028237)))) (q (q (q (w 0xa08bc1170005 0x2fc00140a38146 0x4762718002817f 0xa091c3390005) (w 0x135c001412791c6 0x4ae25580028253 0xa096c1b70005 0xbbc001412f825e)) (q (w 0x4e616a80028263 0xa09fc1af0005 0xe4001401d803a 0x5060e280028073) (w 0xa0a4c1630005 0x9c0014017802e 0x17602e8002804f 0x1c3a001c02d0005))) (q (q (w 0xb605680b7041a 0x52e2d283bd0e99 0x4ac043801d0261 0x4c200ec0fd015a) (w 0x46a043c0ad0052 0xc60598031049e 0x2cc08c83c70035 0x146c6ee811c8037)) (q (w 0x47412780b881fb 0x4c406480148233 0x2b400b833d03ae 0x4d40354015978e) (w 0x1ae021812e802f 0x502013c043004d 0x4be2f180b70256 0x12dc20b81f702d9))))) (q (q (q (q (w 0x4fc0a48517059e 0x18c043810b04fe 0x2dc05980af0256 0x282043c20d015a) (w 0x2e3a050c0b70502 0x2b400a81310192 0x68c0eb4015978e 0x28409581390242)) (q (w 0x42e059820d04f2 0x4ac031858d027d 0x2d405c412b816e 0x4862f281208263) (w 0xde44238a5916ad 0x15400480110206 0x18c13f821d0cea 0x2bc10680e906c2))) (q (q (w 0x20401080068013 0x227420440078196 0x86422a8a8f1042 0x21843b58baf145e) (w 0x330c42a885b143e 0x3dc09e800b03fa 0x43c05d8047000e 0x2a40658021011a)) (q (w 0x30c1b080810156 0xdc33a8088800f 0x2bc004870b00fa 0xbc05d8ad3021e) (w 0x2b405485d701a6 0x2040558279041a 0xd54003809301d2 0x1fcc11f8d388013)))) (q (q (q (w 0x6e442e85030a0a 0x16a464d80bb03fa 0xd54054859b0b4e 0x43407b80ab01ae) (w 0x2ec042810e8023 0x226c3f682110682 0x3dc00580110e82 0x1c07480930012)) (q (w 0x9e41aa80a906c2 0x472003c0810156 0x2ebc13a8215075e 0x215442e88610fe6) (w 0xc407481c717ee 0x3dc09e800b021e 0x2ac00380230216 0x1e1aa80a90102))) (q (q (w 0x2ec02f823901ed 0x4b4148802501b2 0x1a415280af0182 0x140404080a90bae) (w 0x2600383550b3e 0x2164345800f0015 0x36400f80bb0122 0x175c06080cb025a)) (q (w 0x3e0548081009a 0x3a404983b50f25 0x167c004810f001e 0xd5404080ab0a02) (w 0xd8400380a90bae 0xa402e813a8013 0x5e405780b3015a 0x2a400e805b01ee)))))) (q (q (q (q (q (w 0x17a008c0b306aa 0x355c2c8801b0546 0x2b405b800d121e 0xef401a400d89f6) (w 0x30b431f84b104ea 0xad442488610fe6 0x2fdc585885510ba 0x3407b813d0016)) (q (w 0x3a40e384510176 0x2ac280859f001e 0xd242eb83550102 0x1c0048011021e) (w 0x48a003c0c30152 0x360c0888525028e 0x45408b853f01ce 0x4e2004c0ad018e))) (q (q (w 0x6e404980b30792 0x3dc05481730176 0x35c02985010942 0x1c1ef80e90156) (w 0x2f407e80928017 0x974032811101f2 0x106421280df04a6 0x424020809d0032)) (q (w 0x2ec29d84fb037e 0x2c087804d08a2 0x2b42df80810156 0x128407b85df027a) (w 0x3a402985010152 0x1d2003c00707be 0x1c32c813d0d56 0x1c065807a8017)))) (q (q (q (w 0x13e4044400d8102 0x1e40218ca70df2 0x3e003861f054a 0x82c07b400d801a) (w 0x9e403b80b51092 0x3ec3f5820d0016 0xc6406b8a1901e6 0x340748093076a)) (q (w 0x1c01e80bb008e 0xd5404080ab015a 0x2e007810f06c2 0x20a006c043010d) (w 0x2d340c580f104f6 0x213c53187f90f4e 0x5640998049108e 0x35c07b80bb0946))) (q (q (w 0x4c2007c0c3021a 0x1e8c66380ef0336 0x482008c0c31096 0x834056802d024e) (w 0x2cc10682790142 0x6d200dc0070016 0x46c0e083f70546 0x1c03c80cb0786)) (q (w 0x1a00ec0b30102 0x5c00a401f80d6 0x331c07b85e30d56 0x3bc05a80b90336) (w 0x7c0878319008e 0x20b441a88490f52 0x7407480d715ee 0x2ec00d859f0a02))))) (q (q (q (q (w 0x2b4003803d0166 0x2dc1aa80810156 0x562005c0c30016 0x286c05c889106f2) (w 0x10640368b2b036a 0x49405685271ab2 0xac003401580fe 0x1bf42f940078016)) (q (w 0x5e00380e28017 0x1b0c00dc007026d 0xae415b80f4803b 0x29cc4308c5d007e) (w 0xd840de814310aa 0x177c5468013017e 0x2a400e80f70d1a 0x30c00d80530a02))) (q (q (w 0x12009c017000e 0x85c01f884d08e2 0x2b9c44488630436 0x24c0a887910392) (w 0x1a342ef8a8d06c2 0x1404054801d01ee 0x5c009801b00a6 0x21fa002c0070186)) (q (w 0x1405b80b30376 0x1600d81ed015e 0xf2408e88610e89 0x307c586809310aa) (w 0x5c074868d0bbe 0x7c002810e803f 0x6c02985010026 0x2a400e80f7151a)))) (q (q (q (w 0x30a002c0c3000e 0x12009c0170cca 0x6e002800d011e 0xa7c082860b0425) (w 0x28c03780c502ce 0x13c02b80c900c6 0x2bc04c8043012e 0x9c00d8005041a)) (q (w 0xec002401b800a 0x2430a80aa803b 0xd5400e80e9076a 0x1409783610036) (w 0x2852004c0050d7a 0x6ac08880ad041a 0x96c028401b800a 0x1fa00ec0ed0226))) (q (q (w 0x70402680d1013e 0x30406580d9003a 0x1400380ad0012 0xf043e5835c803b) (w 0x17741c082470ff6 0x15dc2ba88990bb6 0x45cf8cb11012 0x24c1da80b10b3e)) (q (w 0x178c31c801d01d2 0xd543328009021e 0x30c086801b06c2 0x60028017000e) (w 0x149c44d80730485 0x3ec15980b50fda 0x2ac02380d70632 0x43c2f18279014e))))))) (q (q (q (q (q (w 0xed410680bb015a 0x1c004805901d2 0xd5402c8093000a 0x6e002800106c2) (w 0x33403880cf00cd 0xd5433283af065e 0x5c061810d06c2 0x29cc03882a8803b)) (q (w 0x2e7c25e889901aa 0x32c04d80ab003a 0x434332836106aa 0x2f3200ec0170186) (w 0x176c2ee881b01b6 0x3a448d88411136 0x140407f80b1003a 0xd54332810f0b3e))) (q (q (w 0x404a80bb06c2 0x5c061801b0012 0x6e00280330003 0x2dc0258b0102b5) (w 0x76059853b015a 0x1fb420c800b1431 0x13c444d884708ce 0x75c5cf8a95087e)) (q (w 0x3a418c801d075e 0x3ac01880ab009a 0x14ec3328009021e 0xd5400d80010b3e) (w 0x2e0618017000a 0x400280450071 0x1c004800b014a 0x2d41d78118803b)))) (q (q (q (w 0x35c18c8353097a 0x2cc07580ab008e 0x2ec1aa8009021e 0x74074801b0016) (w 0x1af400080b7015a 0x2607b8001800a 0x16d400a840108ed 0xcbc0a980dd1042)) (q (w 0x70432f8c61075e 0x9e4053886d1132 0x23405d80ff0202 0x3041aa816f0196) (w 0x2400980ad028a 0x43400280c3000e 0x2e1b08001002e 0x5bc62b8501052d))) (q (q (w 0x2400b814506aa 0x2c00380010186 0x2e9c018400b86c2 0x2d2a005c00b000a) (w 0x18441184770976 0x126468e8bcf0706 0xe6c28e8a73080e 0x30141da8899052e)) (q (w 0x2c074835502de 0x5c0048007028a 0x4061810d0026 0x22c27883ec802b) (w 0xbc1118b09044e 0x4a4070853b0032 0x2dc05980b90192 0x83413c811f015a))))) (q (q (q (q (w 0x444474019800a 0x6405d8047001e 0x43c18c80030336 0x3ac055800d01ae) (w 0x2c0748355015a 0x2cc05b814501ca 0x4004801506c2 0x1400380170026)) (q (w 0xe6c2a9851c8007 0x5bc60283b5052e 0xc00580e906aa 0x30c0048017028a) (w 0x3600380010026 0x41c1248ae918ad 0x2ac468e85770aea 0x341aa8003028a))) (q (q (w 0x43400b80130012 0x3e00080070186 0x298c0d28157198d 0x2224425887110ca) (w 0x43c007888f1122 0xd841aa853b0256 0x4c00b8009001a 0x8f401a40118186)) (q (w 0x52c3a5818109ce 0x331c58d8d951466 0x212c438886514c6 0x3c44788911112) (w 0xd540b780110176 0x34001800b01d2 0x1c0618009002e 0xac00240018002)))) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h42 h43 h44 h50 h52 h58 h59 h60 h61 h64 h96 h106 h107 h112 h114 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474094 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3598,(R u1 Z5 1),(R u1 Z5 1)⟩,Z984,Z1640,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z309 71),Z3854,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1153 71),Z1883,(R Z2800 u114 114)⟩,⟨⟨Z579,Z3956,Z579,Z579⟩,(R Z1345 u59 59),(R u57 (R u43 Z2076 43) 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z798 1),Z4051,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,(R u112 Z2359 112),Z3375⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3663,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1028 u5 5),(R Z1715 u42 42),Z2681⟩,⟨⟨(R u1 Z377 1),Z3886,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1202,(R u6 Z1924 6),Z2820⟩,⟨⟨Z625,Z3981,Z625,Z625⟩,Z1403,(R u106 Z2165 106),(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u50 Z854 50),Z4076,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u96 Z1519 96),(R u43 Z2395 43),Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3746,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1067 6),Z1784,(R Z2725 u61 61)⟩,⟨⟨(R u106 Z451 106),Z3910,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u121 Z1252 121),(R u7 Z1968 7),Z2845⟩,⟨⟨(R u70 Z674 70),Z4008,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1419 96),(R u106 Z2263 106),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z902,Z4134,Z902,Z902⟩,(R Z1558 u32 32),(R u112 Z2468 112),Z3509⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3803,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1105,Z1839,(R u50 Z2758 50)⟩,⟨⟨(R Z522 u107 107),Z3936,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1301,(R u71 Z2004 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z726 71),(R Z4029 u60 60),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1459,Z2304,Z3319⟩,⟨⟨Z939,Z4163,Z939,Z939⟩,Z1579,(R u57 Z2502 57),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3610,(R u1 Z16 1),(R u1 Z16 1)⟩,Z998,(R u1 Z1659 1),Z2626⟩,⟨⟨(R u71 Z313 71),Z3873,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,Z1890,(R Z2805 u114 114)⟩,⟨⟨Z596,Z3968,Z596,Z596⟩,(R Z1370 u123 123),(R u57 Z2083 57),(R u121 Z2942 121)⟩,⟨⟨Z814,Z4059,Z814,Z814⟩,(R Z1502 u32 32),Z2363,Z3382⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3696,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1037,(R u106 Z1730 106),Z2691⟩,⟨⟨(R u65 Z399 65),Z3898,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1216,(R u70 Z1941 70),Z2829⟩,⟨⟨(R u6 Z638 6),Z3985,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1407 96),(R u106 Z2169 106),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u50 Z863 50),Z4085,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1525,(R u43 Z2401 43),Z3439⟩⟩,⟨⟨⟨Z162,Z3776,Z162,Z162⟩,(R u6 Z1074 6),Z1799,Z2736⟩,⟨⟨(R u106 Z463 106),Z3916,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u121 Z1260 121),(R u7 Z1977 7),Z2850⟩,⟨⟨Z682,Z4012,Z682,Z682⟩,Z1428,(R u112 Z2267 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z913,Z4138,Z913,Z913⟩,(R u96 Z1564 96),(R (R u112 Z2482 112) u128 128),Z3515⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3825,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1122 7),Z1850,(R u50 Z2766 50)⟩,⟨⟨Z529,Z3941,Z529,Z529⟩,Z1313,Z2023,Z2891⟩,⟨⟨(R u71 Z732 71),Z4033,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1466,(R Z2323 u125 125),Z3323⟩,⟨⟨Z949,Z4167,Z949,Z949⟩,(R u96 Z1616 96),(R u121 Z2531 121),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1002,(R u65 Z1679 65),(R Z2641 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3877,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1187 u32 32),(R Z1901 u69 69),Z2811⟩,⟨⟨Z609,(R Z3973 u60 60),Z609,Z609⟩,(R Z1374 u123 123),(R u121 Z2107 121),(R u121 Z2973 121)⟩,⟨⟨(R u65 Z830 65),Z4063,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1510 96),(R u112 (R u106 Z2368 106) 112),Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3721,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1045,(R u43 Z1751 43),(R Z2695 u114 114)⟩,⟨⟨(R u65 Z412 65),Z3902,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1226 57),(R u70 Z1949 70),Z2836⟩,⟨⟨(R u6 Z651 6),Z3991,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1411,(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z876,Z4089,Z876,Z876⟩,Z1545,(R u112 Z2416 112),Z3446⟩⟩,⟨⟨⟨Z190,Z3783,Z190,Z190⟩,(R u70 Z1091 70),(R Z1821 u44 44),(R Z2748 u125 125)⟩,⟨⟨(R u43 Z478 43),Z3928,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1280,(R u71 Z1991 71),Z2859⟩,⟨⟨(R u7 Z701 7),Z4016,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1436,Z2280,Z3257⟩,⟨⟨Z924,(R Z4155 u60 60),Z924,Z924⟩,(R u96 Z1569 96),(R (R u112 Z2486 112) u128 128),Z3522⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3829,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1130 7),Z1860,(R u50 Z2771 50)⟩,⟨⟨(R Z552 u44 44),Z3945,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1319,(R u112 Z2042 112),(R Z2907 u128 128)⟩,⟨⟨(R u112 Z769 112),Z4042,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1477 u125 125),(R Z2328 u125 125),Z3333⟩,⟨Z962,(R u96 Z1624 96),(R u50 Z2560 50),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1019,Z1693,(R Z2646 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3882,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1194 96),(R u6 Z1914 6),Z2815⟩,⟨⟨Z616,Z3977,Z616,Z616⟩,Z1383,(R u106 Z2160 106),(R u121 Z2979 121)⟩,⟨⟨Z840,Z4072,Z840,Z840⟩,Z1514,(R u106 Z2374 106),Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1055 u69 69),(R u43 Z1763 43),Z2700⟩,⟨⟨Z427,Z3906,Z427,Z427⟩,(R u57 Z1235 57),Z1958,Z2840⟩,⟨⟨(R u70 Z667 70),Z4003,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,(R (R u43 Z2196 43) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z896 u114 114),Z4109,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1550,(R Z2434 u107 107),Z3491⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3789,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1099 70),Z1826,Z2753⟩,⟨⟨(R u43 Z490 43),Z3932,(R u43 Z490 43),(R u43 Z490 43)⟩,(R Z1292 u58 58),(R u71 Z1999 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4023,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1451 u61 61),(R Z2297 u61 61),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z929,(R Z4159 u60 60),Z929,Z929⟩,Z1573,(R u57 (R u50 Z2493 50) 57),Z3546⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3837,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1146 71),(R Z1875 u5 5),Z2787⟩,⟨⟨Z575,Z3949,Z575,Z575⟩,Z1328,(R u112 Z2051 112),(R Z2911 u128 128)⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z4046,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,Z1481,(R (R Z2351 u42 42) u48 48),Z3341⟩,⟨(R Z975 u52 52),(R (R u96 Z1636 96) u128 128),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3601,(R u1 Z6 1),(R u1 Z6 1)⟩,Z986,(R u1 Z1647 1),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z310 71),Z3861,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1155 71),Z1884,(R Z2801 u114 114)⟩,⟨⟨Z580,Z3961,Z580,Z580⟩,(R Z1346 u59 59),(R u57 (R u43 Z2078 43) 57),(R u121 Z2932 121)⟩,⟨⟨(R u1 Z804 1),Z4054,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,(R u106 Z2360 106),Z3376⟩⟩,⟨⟨⟨Z35,Z3670,Z35,Z35⟩,Z1032,Z1720,Z2682⟩,⟨⟨(R u1 Z386 1),Z3895,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u96 Z1204 96),(R u6 Z1925 6),Z2821⟩,⟨⟨(R Z627 u69 69),Z3982,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1404,(R u106 Z2166 106),(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z856,Z4078,Z856,Z856⟩,(R u96 Z1520 96),Z2396,Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1069 6),(R Z1794 u107 107),Z2729⟩,⟨⟨(R u106 Z454 106),Z3911,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u121 Z1255 121),(R u7 Z1971 7),Z2846⟩,⟨⟨(R u70 Z676 70),(R Z4009 u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1420 96),(R u106 Z2264 106),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z903,Z4135,Z903,Z903⟩,(R u96 Z1561 96),(R u112 Z2470 112),Z3510⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3805,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1116 7),Z1841,(R u50 Z2760 50)⟩,⟨⟨(R Z525 u107 107),Z3937,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1303,Z2005,Z2886⟩,⟨⟨(R u71 Z727 71),Z4030,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,Z2311,Z3320⟩,⟨⟨Z942,Z4164,Z942,Z942⟩,Z1586,(R u121 Z2525 121),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R u1 Z17 1),(R u1 Z17 1)⟩,Z999,(R u65 Z1670 65),Z2627⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3874,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1170,Z1892,Z2806⟩,⟨⟨Z599,Z3969,Z599,Z599⟩,(R Z1371 u123 123),(R u121 (R u106 Z2096 106) 121),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z821 65),(R Z4060 u60 60),(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1505 u32 32),Z2365,Z3384⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3716,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1039,(R Z1742 u114 114),Z2692⟩,⟨⟨(R u65 Z403 65),Z3899,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1220 57),(R u70 Z1944 70),Z2833⟩,⟨⟨(R u6 Z642 6),Z3986,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1408 96),(R u43 Z2181 43),Z3158⟩,⟨⟨Z866,Z4086,Z866,Z866⟩,Z1526,(R u112 Z2410 112),Z3441⟩⟩,⟨⟨⟨Z187,Z3778,Z187,Z187⟩,(R u6 Z1076 6),Z1800,Z2739⟩,⟨⟨(R u106 Z466 106),Z3921,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u121 Z1261 121),(R u7 Z1978 7),Z2855⟩,⟨⟨Z686,Z4013,Z686,Z686⟩,Z1431,(R u112 Z2268 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z916,Z4139,Z916,Z916⟩,(R u96 Z1565 96),(R u112 Z2483 112),Z3517⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3826,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),Z1851,Z2767⟩,⟨⟨Z530,Z3942,Z530,Z530⟩,Z1316,(R Z2033 u48 48),Z2892⟩,⟨⟨Z739,Z4034,Z739,Z739⟩,Z1468,(R Z2325 u125 125),Z3324⟩,⟨Z950,(R u96 Z1618 96),(R u121 Z2532 121),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1003,(R u65 Z1681 65),(R Z2642 u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3879,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1189 u32 32),(R Z1902 u69 69),Z2812⟩,⟨⟨Z610,(R Z3974 u60 60),Z610,Z610⟩,Z1375,(R u121 Z2109 121),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u65 Z832 65),Z4065,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1511 96),(R u112 Z2369 112),Z3390⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3722,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1048,Z1752,(R Z2696 u114 114)⟩,⟨⟨Z417,Z3903,Z417,Z417⟩,(R u57 Z1229 57),(R u70 Z1950 70),Z2837⟩,⟨⟨(R u6 Z653 6),Z3992,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1412 96),(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z882,Z4104,Z882,Z882⟩,Z1546,(R u112 Z2418 112),Z3469⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3784,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1093 70),(R (R Z1823 u44 44) u52 52),(R Z2750 u125 125)⟩,⟨⟨Z480,Z3929,Z480,Z480⟩,Z1281,(R u71 Z1993 71),Z2869⟩,⟨⟨(R u7 Z703 7),Z4017,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1440,Z2281,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z925,Z4156,Z925,Z925⟩,(R u96 Z1570 96),(R (R u112 Z2487 112) u128 128),Z3524⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3830,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1139 71),Z1866,Z2781⟩,⟨⟨(R Z553 u44 44),Z3946,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1320,Z2043,Z2908⟩,⟨⟨(R u96 Z771 96),Z4043,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1478 u125 125),Z2329,Z3335⟩,⟨Z972,(R u96 Z1625 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3658,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,Z1694,Z2678⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3883,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1196,(R u6 Z1918 6),Z2817⟩,⟨⟨Z618,Z3978,Z618,Z618⟩,Z1389,(R u106 Z2161 106),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z845,Z4073,Z845,Z845⟩,Z1516,Z2382,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1057,Z1773,Z2713⟩,⟨⟨Z433,Z3907,Z433,Z433⟩,(R u121 Z1246 121),(R u7 Z1962 7),Z2841⟩,⟨⟨(R u70 Z668 70),Z4004,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,(R u112 (R u106 Z2260 106) 112),Z3201⟩,⟨⟨(R Z897 u114 114),(R Z4110 u60 60),(R Z897 u114 114),(R Z897 u114 114)⟩,Z1552,(R u112 Z2463 112),Z3500⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3791,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1100 70),Z1828,(R u50 Z2754 50)⟩,⟨⟨(R u43 Z493 43),(R Z3933 u60 60),(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1293 u58 58),(R u71 Z2000 71),(R Z2882 u52 52)⟩,⟨⟨(R u71 Z720 71),Z4026,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1453 u61 61),(R Z2299 u61 61),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z931,Z4160,Z931,Z931⟩,Z1575,(R u57 (R u50 Z2496 50) 57),Z3550⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3839,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1148 71),Z1879,Z2788⟩,⟨⟨Z576,Z3950,Z576,Z576⟩,Z1330,(R u112 Z2054 112),(R u57 Z2926 57)⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z4047,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,Z1486,(R u112 (R u106 Z2356 106) 112),Z3351⟩,⟨(R Z976 u52 52),(R (R u96 Z1637 96) u128 128),Z2594,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3602,(R u1 Z9 1),(R u1 Z9 1)⟩,Z990,(R u1 Z1653 1),Z2621⟩,⟨⟨(R u71 Z311 71),Z3866,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),Z1886,(R Z2802 u114 114)⟩,⟨⟨Z583,Z3962,Z583,Z583⟩,(R Z1347 u59 59),(R u57 (R u43 Z2080 43) 57),(R u121 Z2933 121)⟩,⟨⟨(R u1 Z806 1),Z4057,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,(R u106 Z2361 106),Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3683,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1034,(R u106 Z1721 106),Z2683⟩,⟨⟨Z391,Z3896,Z391,Z391⟩,(R u96 Z1207 96),(R u70 Z1938 70),Z2823⟩,⟨⟨(R Z628 u69 69),Z3983,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1405,(R u106 Z2167 106),(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u50 Z858 50),Z4081,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u96 Z1522 96),Z2398,Z3436⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1071 6),(R Z1796 u107 107),Z2730⟩,⟨⟨(R u106 Z457 106),Z3912,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u121 Z1257 121),(R u7 Z1974 7),Z2847⟩,⟨⟨(R u70 Z677 70),(R Z4010 u60 60),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,(R u106 Z2265 106),(R Z3209 u125 125)⟩,⟨⟨Z905,Z4136,Z905,Z905⟩,(R u96 Z1562 96),(R u112 Z2476 112),Z3512⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3806,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1118 7),Z1842,(R u50 Z2764 50)⟩,⟨⟨(R Z526 u107 107),Z3938,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1307,Z2011,Z2888⟩,⟨⟨(R u71 Z729 71),Z4031,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,Z2315,Z3321⟩,⟨⟨Z945,(R Z4165 u60 60),Z945,Z945⟩,(R u96 Z1614 96),(R u121 Z2528 121),Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3620,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1000,(R u65 Z1673 65),Z2630⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3875,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1176,Z1895,Z2807⟩,⟨⟨(R Z601 u5 5),Z3970,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1372 u123 123),(R u121 (R u106 Z2098 106) 121),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z824 65),Z4061,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1508 96),(R u112 (R u106 Z2366 106) 112),Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3718,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1041,Z1746,Z2693⟩,⟨⟨(R u65 Z405 65),Z3900,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1223 57),(R u70 Z1946 70),Z2834⟩,⟨⟨(R u6 Z648 6),Z3987,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1409,(R u43 Z2183 43),Z3178⟩,⟨⟨Z872,(R Z4087 u60 60),Z872,Z872⟩,Z1532,(R u112 Z2411 112),Z3443⟩⟩,⟨⟨⟨Z188,Z3780,Z188,Z188⟩,(R u70 Z1086 70),Z1812,Z2745⟩,⟨⟨Z468,Z3922,Z468,Z468⟩,Z1269,Z1979,Z2856⟩,⟨⟨(R u7 Z697 7),Z4014,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1433,Z2269,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z919,Z4153,Z919,Z919⟩,(R u96 Z1566 96),(R (R u112 Z2484 112) u128 128),Z3519⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3827,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1127 7),Z1852,Z2768⟩,⟨⟨Z533,Z3943,Z533,Z533⟩,Z1317,(R Z2035 u48 48),Z2898⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z4036,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1471,(R Z2326 u125 125),Z3328⟩,⟨Z951,(R u96 Z1619 96),(R Z2537 u114 114),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1004,(R u65 Z1682 65),(R Z2644 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3880,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u96 Z1191 96),Z1905,Z2813⟩,⟨⟨Z612,Z3975,Z612,Z612⟩,Z1377,(R u106 Z2157 106),(R u121 Z2976 121)⟩,⟨⟨(R u65 Z834 65),Z4068,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1512,(R u112 Z2371 112),Z3407⟩⟩,⟨⟨⟨Z88,Z3724,Z88,Z88⟩,(R Z1051 u69 69),(R u43 Z1754 43),(R Z2697 u114 114)⟩,⟨⟨Z421,Z3904,Z421,Z421⟩,(R u57 Z1231 57),(R u70 Z1951 70),Z2838⟩,⟨⟨(R u70 Z661 70),Z3997,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1413 96),(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z894 u114 114),Z4107,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1547,Z2422,Z3472⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3786,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),(R (R Z1824 u44 44) u52 52),(R Z2751 u125 125)⟩,⟨⟨(R u43 Z481 43),Z3930,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1290,(R u71 Z1994 71),Z2875⟩,⟨⟨(R u7 Z704 7),Z4018,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1445,Z2283,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z926,Z4157,Z926,Z926⟩,Z1571,Z2488,Z3525⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3833,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1142 71),Z1869,Z2782⟩,⟨⟨Z556,Z3947,Z556,Z556⟩,Z1321,(R u112 Z2045 112),(R Z2909 u128 128)⟩,⟨⟨(R u112 Z772 112),Z4044,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1479 u125 125),Z2337,Z3337⟩,⟨(R Z973 u52 52),(R u96 Z1634 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3660,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1025 u5 5),(R u50 Z1696 50),Z2679⟩,⟨⟨(R u1 Z370 1),Z3884,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u96 Z1198 96),(R u6 Z1920 6),Z2818⟩,⟨⟨Z619,Z3979,Z619,Z619⟩,(R (R Z1400 u32 32) u60 60),(R u106 Z2163 106),Z3093⟩,⟨⟨Z847,(R Z4074 u60 60),Z847,Z847⟩,Z1517,(R u43 Z2393 43),Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1060 6),Z1775,(R Z2721 u61 61)⟩,⟨⟨(R Z443 u42 42),Z3908,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u121 Z1249 121),(R u7 Z1965 7),Z2843⟩,⟨⟨(R u70 Z670 70),Z4005,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,(R u112 (R u106 Z2261 106) 112),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z898,Z4111,Z898,Z898⟩,Z1553,(R u112 Z2465 112),Z3501⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3792,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),Z1832,Z2755⟩,⟨⟨Z503,(R Z3934 u60 60),Z503,Z503⟩,(R Z1294 u58 58),(R u71 Z2002 71),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z721 71),Z4027,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1454 u61 61),(R Z2301 u61 61),Z3317⟩,⟨⟨Z933,Z4161,Z933,Z933⟩,Z1576,(R u57 (R u50 Z2497 50) 57),Z3563⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3840,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1150 71),Z1880,Z2793⟩,⟨⟨Z577,Z3951,Z577,Z577⟩,Z1333,Z2060,(R u57 Z2927 57)⟩,⟨⟨Z792,Z4048,Z792,Z792⟩,Z1487,(R u112 Z2357 112),Z3372⟩,⟨(R Z977 u52 52),(R (R u96 Z1638 96) u128 128),(R (R Z2615 u52 52) u59 59),Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3603,(R u1 Z15 1),(R u1 Z15 1)⟩,Z992,(R u1 Z1658 1),Z2624⟩,⟨⟨(R u71 Z312 71),Z3868,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,Z1889,(R Z2804 u114 114)⟩,⟨⟨Z590,Z3967,Z590,Z590⟩,(R Z1348 u59 59),(R u57 Z2081 57),(R u121 Z2934 121)⟩,⟨⟨(R u1 Z811 1),Z4058,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,(R u106 Z2362 106),Z3380⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3689,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1035,(R u106 Z1724 106),Z2690⟩,⟨⟨(R u65 Z396 65),Z3897,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1212,(R u70 Z1940 70),Z2824⟩,⟨⟨Z633,Z3984,Z633,Z633⟩,(R u96 Z1406 96),(R u106 Z2168 106),(R Z3102 u123 123)⟩,⟨⟨(R u50 Z860 50),Z4084,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1523 96),(R u43 Z2399 43),Z3437⟩⟩,⟨⟨⟨Z161,Z3775,Z161,Z161⟩,(R u6 Z1073 6),(R Z1798 u107 107),Z2733⟩,⟨⟨(R u106 Z460 106),Z3915,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u121 Z1258 121),(R u7 Z1976 7),Z2849⟩,⟨⟨(R u70 Z679 70),Z4011,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1425,(R u112 Z2266 112),Z3231⟩,⟨⟨Z907,(R Z4137 u60 60),Z907,Z907⟩,(R u96 Z1563 96),(R u112 Z2479 112),Z3514⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3823,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1120 7),Z1847,(R u50 Z2765 50)⟩,⟨⟨Z527,Z3939,Z527,Z527⟩,Z1312,Z2017,Z2889⟩,⟨⟨(R u71 Z730 71),Z4032,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1465,Z2317,Z3322⟩,⟨⟨Z947,(R Z4166 u60 60),Z947,Z947⟩,(R u96 Z1615 96),(R u121 Z2529 121),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,(R u65 Z1676 65),Z2639⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3876,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1184 u32 32),(R Z1900 u69 69),Z2808⟩,⟨⟨(R Z602 u5 5),Z3972,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1373 u123 123),(R u121 (R u106 Z2100 106) 121),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R u65 Z828 65),Z4062,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1509 96),(R u112 (R u106 Z2367 106) 112),Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3719,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1043,(R u43 Z1748 43),(R Z2694 u114 114)⟩,⟨⟨(R u65 Z411 65),Z3901,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1225 57),(R u70 Z1947 70),Z2835⟩,⟨⟨(R u6 Z650 6),Z3988,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1410,(R u43 Z2188 43),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z873,Z4088,Z873,Z873⟩,Z1534,(R u112 Z2412 112),Z3445⟩⟩,⟨⟨⟨Z189,Z3782,Z189,Z189⟩,(R u70 Z1089 70),(R (R Z1820 u44 44) u52 52),(R Z2747 u125 125)⟩,⟨⟨Z474,Z3927,Z474,Z474⟩,Z1274,(R u71 Z1988 71),Z2857⟩,⟨⟨(R u7 Z700 7),Z4015,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1434,Z2276,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z921,Z4154,Z921,Z921⟩,(R u96 Z1567 96),(R (R u112 Z2485 112) u128 128),Z3521⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3828,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1129 7),Z1857,(R u50 Z2770 50)⟩,⟨⟨(R Z551 u44 44),Z3944,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1318,Z2040,(R Z2906 u128 128)⟩,⟨⟨(R u96 Z768 96),Z4039,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1476 u125 125),(R Z2327 u125 125),Z3331⟩,⟨Z952,(R u96 Z1621 96),(R u50 Z2548 50),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1013,Z1687,(R Z2645 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3881,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1193,(R u6 Z1912 6),Z2814⟩,⟨⟨Z613,Z3976,Z613,Z613⟩,Z1378,(R u106 Z2158 106),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u65 Z837 65),Z4071,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1513,(R u106 Z2372 106),Z3408⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3733,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1053 u69 69),(R u43 Z1760 43),(R Z2699 u114 114)⟩,⟨⟨Z424,Z3905,Z424,Z424⟩,(R u57 Z1234 57),Z1952,Z2839⟩,⟨⟨(R u70 Z664 70),Z3998,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1414 96),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z895 u114 114),Z4108,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1549,Z2424,Z3479⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3787,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),(R (R Z1825 u44 44) u52 52),(R Z2752 u125 125)⟩,⟨⟨(R u43 Z484 43),Z3931,(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1291 u58 58),(R u71 Z1997 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4020,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1450 u61 61),Z2287,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z928,Z4158,Z928,Z928⟩,Z1572,(R u57 (R u50 Z2490 50) 57),Z3545⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3835,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1144 71),(R Z1874 u5 5),Z2783⟩,⟨⟨Z557,Z3948,Z557,Z557⟩,Z1322,(R u112 Z2048 112),(R Z2910 u128 128)⟩,⟨⟨(R u112 (R u96 Z775 96) 112),(R Z4045 u60 60),(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,(R Z1480 u125 125),Z2339,Z3339⟩,⟨(R Z974 u52 52),(R (R u96 Z1635 96) u128 128),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1027 u5 5),(R u50 Z1705 50),Z2680⟩,⟨⟨(R u1 Z373 1),Z3885,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u96 Z1200 96),(R u6 Z1923 6),Z2819⟩,⟨⟨Z622,Z3980,Z622,Z622⟩,(R u96 Z1402 96),(R u106 Z2164 106),Z3098⟩,⟨⟨(R u50 Z849 50),Z4075,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u96 Z1518 96),(R u43 Z2394 43),Z3432⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3742,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1063 6),Z1778,(R Z2722 u61 61)⟩,⟨⟨(R Z446 u42 42),Z3909,(R Z446 u42 42),(R Z446 u42 42)⟩,(R u121 Z1251 121),(R u7 Z1967 7),Z2844⟩,⟨⟨(R u70 Z673 70),Z4007,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1418 96),(R u112 (R u106 Z2262 106) 112),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z900,Z4112,Z900,Z900⟩,(R Z1555 u32 32),(R u112 Z2466 112),Z3508⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3801,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1103 70),Z1837,Z2756⟩,⟨⟨Z506,Z3935,Z506,Z506⟩,(R Z1295 u58 58),(R u71 Z2003 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4028,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,(R Z2302 u61 61),Z3318⟩,⟨⟨Z937,(R Z4162 u60 60),Z937,Z937⟩,Z1578,(R u57 Z2499 57),Z3564⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3841,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1152 71),Z1881,Z2794⟩,⟨⟨Z578,Z3952,Z578,Z578⟩,(R Z1344 u59 59),Z2064,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z795 1),Z4049,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,(R u112 Z2358 112),Z3373⟩,⟨Z978,(R (R u96 Z1639 96) u128 128),(R (R Z2616 u52 52) u59 59),Z3596⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
