import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2471972 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15436128358) (lf 286725) (lf 286725)) (lf 127005875314855) (lf 936859236700815496) (lf 1153054011597586608)) (node (node (lf 1302663) (lf 92369177608216) (lf 1302663) (lf 1302663)) (lf 15906250925) (lf 6107619411) (lf 3326221)) (node (node (lf 6715326495144419672198) (lf 128657491050586) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107957927) (lf 14832804045) (lf 3195197)) (node (lf 14832607389) (lf 4765294659) (lf 1080992019110232232) (lf 3408231))) (node (node (node (lf 73733) (lf 12214255623) (lf 73733) (lf 73733)) (lf 1333091880732508168) (lf 120410416439491) (lf 3080313)) (node (node (lf 1543675923) (lf 117659019165736) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 14765695124) (lf 3473689)) (node (lf 88520954912905) (lf 16711622809) (lf 17181671584) (lf 3211591)) (node (lf 2214846489) (lf 5167947843) (lf 1941613) (lf 3457393))) (node (node (node (lf 1630343) (lf 16107044871) (lf 1630343) (lf 1630343)) (lf 10994520702001000833058) (lf 100344827939109294114947140) (lf 140754468831452)) (node (node (lf 46731190509587) (lf 138550679928886) (lf 46731190509587) (lf 46731190509587)) (lf 3959873587) (lf 6241869907) (lf 3309861)) (node (lf 10404369013426501156891) (lf 846779546229620890) (lf 7315677253) (lf 3277139)) (node (lf 11208532131) (lf 56629748359235) (lf 139104396091627) (lf 3187075))) (node (node (node (lf 1417361) (lf 14227767313) (lf 1417361) (lf 1417361)) (lf 3020251173) (lf 62127843418185) (lf 3293443)) (node (node (lf 30238650343447) (lf 136352864600136) (lf 30238650343447) (lf 30238650343447)) (lf 12416606357) (lf 68725718605901) (lf 3211569)) (node (lf 2214830101) (lf 16980091053) (lf 1044962122311188646) (lf 3195229)) (node (lf 1368103) (lf 8486430125394151096454) (lf 876647) (lf 10201636888)))) (node (node (node (node (lf 9518817198302440767492) (lf 16107217008) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 1044949476249731208) (lf 811091)) (node (node (lf 1695903) (lf 116558433779736) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 102157552558725185994768402) (lf 3260687)) (node (node (lf 18143619768341) (lf 128658296356966) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552530070) (lf 16980353181) (lf 3408193)) (node (lf 270367) (lf 97322144410151951708749891) (lf 7315742795) (lf 3539303))) (node (node (node (lf 1122437) (lf 13422362631) (lf 1122437) (lf 1122437)) (lf 128104984289445) (lf 981897982156300482) (lf 17181909176)) (node (node (lf 3422740499) (lf 131952670539816) (lf 3422740499) (lf 3422740499)) (lf 62125695672361) (lf 1761367) (lf 3195163)) (node (lf 720660063086346376) (lf 1414163272303001642) (lf 1859683) (lf 3408201)) (node (lf 10805829789) (lf 5704851525) (lf 7315742797) (lf 3424627))) (node (node (node (lf 79791760605864921497911300) (lf 16912449543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204361732267) (lf 15906480331) (lf 139104060407996)) (node (node (lf 10268876947) (lf 119859250413626) (lf 10268876947) (lf 10268876947)) (lf 3959840787) (lf 6107586587) (lf 3309863)) (node (lf 120407060603027) (lf 4094124061) (lf 195720318304292) (lf 3473749)) (node (lf 12013854883) (lf 12027736542807803314182) (lf 139104127639725) (lf 3416479))) (node (node (node (lf 1417373) (lf 14630469649) (lf 1417373) (lf 1417373)) (lf 4094042157) (lf 14027448521) (lf 3482023)) (node (node (lf 47832447049751) (lf 126458065109076) (lf 47832447049751) (lf 47832447049751)) (lf 12684927125) (lf 12839352759550854397980) (lf 3277107)) (node (lf 6241361941) (lf 105015911309471) (lf 136905372803303) (lf 3211615)) (node (lf 56628003282983) (lf 44535120437257) (lf 1974385) (lf 12214902838)))) (node (node (node (node (lf 1204359) (lf 16912523388) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 1486246156249423938) (lf 1859763)) (node (node (lf 139273) (lf 128653061865496) (lf 139273) (lf 139273)) (lf 385067) (lf 1531274456545771588) (lf 3178773)) (node (node (lf 10330320810210796666888) (lf 131957099724906) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12416639145) (lf 745559) (lf 3391811)) (node (lf 10805829787) (lf 13624729795) (lf 130307900334283) (lf 3309933))) (node (node (node (lf 1105927) (lf 14362001415) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 5167996997) (lf 68726792364093)) (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 1540278906820018198) (lf 3178785)) (node (lf 828750302635262088) (lf 105016045559979) (lf 811043) (lf 3539273)) (node (lf 1335331) (lf 117111478853827) (lf 8389533805) (lf 3252619))) (node (node (node (lf 7379454313395251101828) (lf 11274616849) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102816082649251) (lf 15906480325) (lf 17249018097)) (node (node (lf 10537345173) (lf 136351925076026) (lf 10537345173) (lf 10537345173)) (lf 1466531) (lf 14765744282) (lf 3457321)) (node (lf 120409073901723) (lf 8389107757) (lf 1892455) (lf 3408215)) (node (lf 1351717) (lf 118211393167559) (lf 1135039063399415980) (lf 3539325))) (node (node (node (lf 253969) (lf 15704342545) (lf 253969) (lf 253969)) (lf 7315365933) (lf 132505178579145) (lf 3178761)) (node (node (lf 100615582834835) (lf 138552693194836) (lf 100615582834835) (lf 100615582834835)) (lf 103366039732372) (lf 14832853197) (lf 3424567)) (node (lf 10537361557) (lf 105015575691422) (lf 136904835915945) (lf 3514795)) (node (lf 88858040197222780681601030) (lf 1477224663142137864) (lf 1657386792527724592) (lf 13422862408)))) (node (node (node (node (lf 1597587) (lf 10200743943) (lf 1597587) (lf 1597587)) (lf 26940786663433) (lf 129206509478091) (lf 3080313)) (node (node (lf 1187977) (lf 100066832859176) (lf 1187977) (lf 1187977)) (lf 11745452199) (lf 1531274456545656852) (lf 3227927)) (node (node (lf 1261025489527668744) (lf 138554572243056) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614297257) (lf 192420575363102) (lf 3195205)) (node (lf 12819095707) (lf 1613893) (lf 129758144512170) (lf 3309935))) (node (node (node (lf 581639) (lf 15435874311) (lf 581639) (lf 581639)) (lf 8560118009301034123400) (lf 7315529805) (lf 1711436585126035516)) (node (node (lf 801725406134829203) (lf 126456051843126) (lf 801725406134829203) (lf 801725406134829203)) (lf 1080961229026328720) (lf 14430027926) (lf 3457315)) (node (lf 50031738740763) (lf 7010609527555859234970) (lf 15504007363) (lf 3457357)) (node (lf 2886000675) (lf 954875284410613892) (lf 68727060930605) (lf 3449251))) (node (node (node (lf 368669) (lf 12482723857) (lf 368669) (lf 368669)) (lf 837765199746654370) (lf 14027448519) (lf 3195139)) (node (node (lf 7822122132367603810436) (lf 119860189937736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282388627) (lf 1810525) (lf 3195179)) (node (lf 1286173) (lf 12685107357) (lf 128108608643239) (lf 3539287)) (node (lf 11342749859) (lf 127007486173379) (lf 925803) (lf 1187845))) (node (node (node (lf 1215997190170869766) (lf 16643981329) (lf 1215997190170869766) (lf 1215997190170869766)) (lf 12684992683) (lf 5839167571) (lf 3195149)) (node (node (lf 118209782161559) (lf 131955757547606) (lf 118209782161559) (lf 118209782161559)) (lf 170427993702422) (lf 139103053766869) (lf 3359035)) (node (lf 12684894365) (lf 175925887369248) (lf 132506789159081) (lf 3457381)) (node (lf 100616656707747) (lf 114912455614601) (lf 141303419314385) (lf 14362386518))))) (node (node (node (node (node (lf 286739) (lf 15704342533) (lf 286739) (lf 286739)) (lf 127005338427555) (lf 8560226109437932765320) (lf 1085497268139327664)) (node (node (lf 1433735) (lf 100065759117336) (lf 1433735) (lf 1433735)) (lf 12684992677) (lf 5839151171) (lf 3162383)) (node (node (lf 7895918115861830975622) (lf 131956025983066) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015777091751) (lf 16980353237) (lf 3277117)) (node (lf 8117414157133615939732) (lf 5033730115) (lf 1117020816129196200) (lf 3424615))) (node (node (node (lf 172037) (lf 12214919222) (lf 172037) (lf 172037)) (lf 1333091880732491784) (lf 129206509461699) (lf 141303956185273)) (node (node (lf 1812111379) (lf 119858042454056) (lf 1812111379) (lf 1812111379)) (lf 3288719401) (lf 14295793812) (lf 3490073)) (node (lf 101715631349909) (lf 136901614182553) (lf 140752254009504) (lf 3227975)) (node (lf 2214830105) (lf 5704818755) (lf 7584194667) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 16107233392) (lf 40134926082057) (lf 40134926082057)) (lf 10994736874783114616866) (lf 14027432139) (lf 140754468831420)) (node (node (lf 46731190542357) (lf 109963645616186) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 6241869851) (lf 3162407)) (node (lf 102815008792731) (lf 855786745484361882) (lf 6644342821) (lf 3375445)) (node (lf 11476967587) (lf 56630687899719) (lf 132507057873101) (lf 3219847))) (node (node (node (lf 1679505) (lf 14228267092) (lf 1679505) (lf 1679505)) (lf 4094009387) (lf 1513254010118275088) (lf 3350935)) (node (node (lf 47830836387863) (lf 138551887888456) (lf 47830836387863) (lf 47830836387863)) (lf 12685041813) (lf 68725718605853) (lf 3309873)) (node (lf 4093911069) (lf 16980091037) (lf 1044962122311188646) (lf 3277149)) (node (lf 30239321546787) (lf 8486466157489772093574) (lf 876591) (lf 11274616837)))) (node (node (node (node (lf 1204357) (lf 16643981317) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 1663051) (lf 811059)) (node (node (lf 1695919) (lf 117657945423896) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 1744981) (lf 3293455)) (node (node (lf 13745439023113) (lf 131956831289446) (lf 13745439023113) (lf 13745439023113)) (lf 828762948696850582) (lf 139103053717709) (lf 3440961)) (node (lf 2080595991) (lf 13356277955) (lf 7315742763) (lf 3391851))) (node (node (node (lf 1220741) (lf 13422878792) (lf 1220741) (lf 1220741)) (lf 128104447385737) (lf 1053955576194228418) (lf 16712007864)) (node (node (lf 5570224147) (lf 136350717116456) (lf 5570224147) (lf 5570224147)) (lf 7583703085) (lf 5839151175) (lf 3277083)) (node (lf 828750302635278484) (lf 1414163272303001626) (lf 843875) (lf 3424585)) (node (lf 10805829785) (lf 5704884293) (lf 7315742765) (lf 3473779))) (node (node (node (lf 110512261243017) (lf 16912539772) (lf 110512261243017) (lf 110512261243017)) (lf 102815948431523) (lf 14027432133) (lf 1153060608667254972)) (node (node (lf 117108257235091) (lf 126456320278586) (lf 117108257235091) (lf 117108257235091)) (lf 11289668611578869858322) (lf 12765561280206010400794) (lf 3375401)) (node (lf 120409073885339) (lf 8389107771) (lf 195719646969892) (lf 3490133)) (node (lf 15235080355) (lf 12027736550504384708614) (lf 139104396091597) (lf 3441021))) (node (node (node (lf 1679517) (lf 14630920282) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 132505178595529) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 128657088397396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366442500260) (lf 12839492372788973043740) (lf 3309875)) (node (lf 6241624093) (lf 105015844192430) (lf 132506789404873) (lf 3244383)) (node (lf 56628540153895) (lf 1477224663142154308) (lf 7584194641) (lf 12482723845)))) (node (node (node (node (lf 1335431) (lf 1187847) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 1486246157188956235) (lf 1851570)) (node (node (lf 270353) (lf 131951596797976) (lf 270353) (lf 270353)) (lf 385063) (lf 1531274456545771540) (lf 3227925)) (node (node (lf 1261025489527685140) (lf 136355146301546) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12416639129) (lf 6107619359) (lf 3424579)) (node (lf 10805829783) (lf 15235342531) (lf 130307900137643) (lf 3342701))) (node (node (node (lf 73735) (lf 14362402902) (lf 73735) (lf 73735)) (lf 8560118009301034123428) (lf 7315497035) (lf 208915598770268)) (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 1761478) (lf 3211553)) (node (lf 1269787) (lf 105016045559963) (lf 7181492323) (lf 3162443)) (node (lf 2617548835) (lf 117111747289283) (lf 7584194637) (lf 3375481))) (node (node (node (lf 237585) (lf 11275477032) (lf 237585) (lf 237585)) (lf 129204361715875) (lf 15906611405) (lf 141304157634800)) (node (node (lf 117108525703317) (lf 138550948364346) (lf 117108525703317) (lf 117108525703317)) (lf 1466515) (lf 120960977551514) (lf 3506473)) (node (lf 120409073868947) (lf 8389107741) (lf 6913024039) (lf 3424599)) (node (lf 2751766563) (lf 127007486189767) (lf 1080994218401956012) (lf 3383707))) (node (node (node (lf 385041) (lf 15704662122) (lf 385041) (lf 385041)) (lf 90673421238059478307651620) (lf 16174948557) (lf 3211529)) (node (node (lf 118207768879251) (lf 119861129461846) (lf 118207768879251) (lf 118207768879251)) (lf 103366442385556) (lf 16980353243) (lf 3473719)) (node (lf 12684861595) (lf 4094042145) (lf 128108608430249) (lf 3375461)) (node (lf 88859811084653856798556166) (lf 114912455614661) (lf 141303419347177) (lf 14227767301)))) (node (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (lf 26940786647049) (lf 120410282221763) (lf 3080313)) (node (node (lf 1319057) (lf 102265856147496) (lf 1319057) (lf 1319057)) (lf 12819226795) (lf 121510330671253) (lf 3277079)) (node (node (lf 88520954929301) (lf 138555109113976) (lf 88520954929301) (lf 88520954929301)) (lf 136901614297241) (lf 17248788641) (lf 3227973)) (node (lf 12819095703) (lf 46734143692867) (lf 129758144315562) (lf 3342703))) (node (node (node (lf 1122439) (lf 15436144742) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 6241755205) (lf 141304224653533)) (node (node (lf 1220629) (lf 128655075131446) (lf 1220629) (lf 1220629)) (lf 1080961229026295952) (lf 14430027926) (lf 3178789)) (node (lf 50031738707987) (lf 855787295844221098) (lf 15504007331) (lf 3178833)) (node (lf 3422871587) (lf 954875284611965060) (lf 8389501005) (lf 3473785))) (node (node (node (lf 630829) (lf 12483436602) (lf 630829) (lf 630829)) (lf 1053937981860438178) (lf 13893198023) (lf 3219847)) (node (node (lf 1237015) (lf 126457259802696) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 51133398294605) (lf 3309867)) (node (lf 2214830107) (lf 16980091067) (lf 128108608413863) (lf 3359067)) (node (lf 11611185315) (lf 127008023044291) (lf 7584178223) (lf 1089553))) (node (node (node (lf 1302673) (lf 16644186232) (lf 1302673) (lf 1302673)) (lf 15906218155) (lf 6107603027) (lf 3244301)) (node (node (lf 118208171532435) (lf 136353804124246) (lf 118208171532435) (lf 118208171532435)) (lf 1396146124410372118) (lf 121510733455517) (lf 3391803)) (node (lf 14832378013) (lf 21475229728) (lf 136904835670185) (lf 3506533)) (node (lf 127004935774371) (lf 128106595147913) (lf 141303419314353) (lf 14630469637))))) (node (node (node (node (node (lf 548883) (lf 15704563818) (lf 548883) (lf 548883)) (lf 127005875298467) (lf 1044945627757707400) (lf 1153054011597390000)) (node (node (lf 1695879) (lf 102264782405656) (lf 1695879) (lf 1695879)) (lf 15906218149) (lf 6107586627) (lf 3211535)) (node (node (lf 7896026205551422750854) (lf 136354072559706) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642742935) (lf 14832803997) (lf 3350935)) (node (lf 1302559) (lf 5570601027) (lf 1117024664621220008) (lf 3457383))) (node (node (node (lf 303109) (lf 12482723847) (lf 303109) (lf 303109)) (lf 128104447402149) (lf 129207314800843) (lf 17181909224)) (node (node (lf 3422724115) (lf 126455112319016) (lf 3422724115) (lf 3422724115)) (lf 7583703087) (lf 120960574849172) (lf 3522841)) (node (lf 101715631349897) (lf 1116994424628641944) (lf 17181573280) (lf 3342663)) (node (lf 10625473221738958618640) (lf 46734412161093) (lf 68727060930667) (lf 3359091))) (node (node (node (lf 79790579942186610048679940) (lf 16643981319) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 10994736881380318609451) (lf 13758980293) (lf 140754468700348)) (node (node (lf 10182728842672787832836) (lf 116560715481146) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3691405331) (lf 51133398278219) (lf 3211559)) (node (lf 120407194837147) (lf 1548349) (lf 7315431461) (lf 3391829)) (node (lf 15235063971) (lf 56630687883331) (lf 132507057873069) (lf 3375485))) (node (node (node (lf 1286277) (lf 14362001425) (lf 1286277) (lf 1286277)) (lf 7315234859) (lf 1513271052884082704) (lf 3416479)) (node (node (lf 47832447000599) (lf 117661971955796) (lf 47832447000599) (lf 47832447000599)) (lf 12685090965) (lf 68725718556749) (lf 3162419)) (node (lf 6241394717) (lf 1135011022429847708) (lf 127558852591782) (lf 3342685)) (node (lf 56627600613411) (lf 8486466157489704943750) (lf 843823) (lf 11275378728)))) (node (node (node (node (lf 1335429) (lf 16644087928) (lf 1335429) (lf 1335429)) (lf 8486322021408760414342) (lf 58829979607107) (lf 679987)) (node (node (lf 927837191354318982) (lf 119856968712216) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 51132995625029) (lf 3326223)) (node (node (lf 18143619768329) (lf 136354877866086) (lf 18143619768329) (lf 18143619768329)) (lf 855785096552431766) (lf 139103053717661) (lf 3522881)) (node (lf 253979) (lf 13624713411) (lf 7181459499) (lf 3178861))) (node (node (node (lf 1351813) (lf 14227767303) (lf 1351813) (lf 1351813)) (lf 101716705222793) (lf 1679437) (lf 140754200363192)) (node (node (lf 3422773267) (lf 138549740404776) (lf 3422773267) (lf 3422773267)) (lf 7583703081) (lf 5839151127) (lf 3490077)) (node (lf 828746454143238280) (lf 1414163272302936090) (lf 876643) (lf 3457353)) (node (lf 10805813401) (lf 97926090784102505085681668) (lf 68726792478797) (lf 3506547))) (node (node (node (lf 6198790635083801870468) (lf 10200743953) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204227498147) (lf 15906513101) (lf 17249050873)) (node (node (lf 10537312403) (lf 128655343566906) (lf 10537312403) (lf 10537312403)) (lf 1499315) (lf 121510733373595) (lf 3408169)) (node (lf 102815008776339) (lf 68723570860077) (lf 1603340847549022244) (lf 3539285)) (node (lf 12013887651) (lf 118210990497987) (lf 139104396091565) (lf 3473789))) (node (node (node (lf 1679533) (lf 15435874321) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 16174948559) (lf 3547567)) (node (node (lf 84023517438318590189256710) (lf 131955623329876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366442500244) (lf 12839492372788972978204) (lf 3359031)) (node (lf 85837127663781805736280084) (lf 105015844192414) (lf 132506789404841) (lf 3318163)) (node (lf 56628540137507) (lf 1477220814650114056) (lf 7584194609) (lf 12483338298)))) (node (node (node (node (lf 1597575) (lf 1105937) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 1486246157188948034) (lf 2039929)) (node (node (lf 401425) (lf 136349643374616) (lf 401425) (lf 401425)) (lf 11879702699) (lf 1531270608053633044) (lf 3277077)) (node (node (lf 1261021641035644936) (lf 138554169589866) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16711622839) (lf 745503) (lf 3457347)) (node (lf 12819112095) (lf 15235375299) (lf 129207851638955) (lf 3211631))) (node (node (node (lf 188423) (lf 14630469639) (lf 188423) (lf 188423)) (lf 8560081976655523119240) (lf 5436448837) (lf 208915598770236)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 14430027926) (lf 3277089)) (node (lf 50029725442067) (lf 105015911276699) (lf 6913024067) (lf 3195211)) (node (lf 2885984291) (lf 117111747322053) (lf 7584194605) (lf 3408249))) (node (node (node (lf 368657) (lf 12214255633) (lf 368657) (lf 368657)) (lf 129205167055019) (lf 8707854109071898132676) (lf 3162371)) (node (node (lf 14295441557) (lf 116561655005256) (lf 14295441557) (lf 14295441557)) (lf 12550856883) (lf 120960977551514) (lf 3522857)) (node (lf 837756402579759250) (lf 11658900734477227884572) (lf 1612345298024710182) (lf 3473751)) (node (lf 3020234789) (lf 127008023060679) (lf 1135037413930401964) (lf 1105925))) (node (node (node (lf 385031) (lf 16107044881) (lf 385031) (lf 385031)) (lf 11879686315) (lf 16174948553) (lf 3227913)) (node (node (lf 100615985504407) (lf 126458199326806) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 14832853149) (lf 3506487)) (node (lf 14832345243) (lf 21475328048) (lf 136905372803273) (lf 3391845)) (node (lf 88859811120685952352403462) (lf 128106595147973) (lf 132507057856721) (lf 14228168788)))) (node (node (node (node (lf 873787397950718084) (lf 11274616839) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333091880732508196) (lf 129206375243971) (lf 3080313)) (node (node (lf 1450129) (lf 109962437656616) (lf 1450129) (lf 1450129)) (lf 12819226791) (lf 14765695172) (lf 3408153)) (node (lf 101715094462613) (lf 12416524441) (lf 17181671632) (lf 3342661)) (node (lf 855771900802187414) (lf 4899512387) (lf 1062978719843958954) (lf 3375473))) (node (node (node (lf 1237127) (lf 15704342535) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 7315497029) (lf 141304224653501)) (node (node (lf 15944596496403) (lf 131953610063926) (lf 15944596496403) (lf 15944596496403)) (lf 1080961228892078224) (lf 14430027926) (lf 3195173)) (node (lf 10404224882845128286226) (lf 855787295844221082) (lf 15772442819) (lf 3211601)) (node (lf 3422904355) (lf 1630279) (lf 8389500973) (lf 3506553))) (node (node (node (lf 9887797121271134814212) (lf 13422362641) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1417261) (lf 114363102478534) (lf 3227907)) (node (node (lf 30238247673875) (lf 128656283091016) (lf 30238247673875) (lf 30238247673875)) (lf 12550824083) (lf 68725718605909) (lf 3457325)) (node (lf 4093878299) (lf 139100906021037) (lf 127558852821190) (lf 3391835)) (node (lf 11611218085) (lf 127008023109831) (lf 925799) (lf 1187973))) (node (node (node (lf 1433745) (lf 16912449553) (lf 1433745) (lf 1433745)) (lf 11879686309) (lf 5704933443) (lf 3260685)) (node (node (lf 118209782145171) (lf 138552827412566) (lf 118209782145171) (lf 118209782145171)) (lf 170427993604118) (lf 139103053766861) (lf 3440955)) (node (lf 12684861589) (lf 175925887369248) (lf 1117024664621465800) (lf 3539301)) (node (lf 100617059377319) (lf 128107132035269) (lf 132506789224625) (lf 14630821978))))) (node (node (node (node (node (lf 548899) (lf 16107044869) (lf 548899) (lf 548899)) (lf 127005875364007) (lf 1044949476249747592) (lf 1153054011328954544)) (node (node (lf 1433759) (lf 109961363914776) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 6107586579) (lf 3244303)) (node (node (lf 1253401) (lf 138553095848026) (lf 1253401) (lf 1253401)) (lf 855785096552530086) (lf 16980353229) (lf 3375425)) (node (lf 2214846491) (lf 6644342851) (lf 1925227) (lf 3506535))) (node (node (node (lf 565253) (lf 12483354682) (lf 565253) (lf 565253)) (lf 128105521160359) (lf 129207314768067) (lf 140754200363192)) (node (node (lf 1812127763) (lf 128654135607336) (lf 1812127763) (lf 1812127763)) (lf 3288703017) (lf 120960574849172) (lf 3162395)) (node (lf 6789122479188201341064) (lf 1531963) (lf 140752254009504) (lf 3375433)) (node (lf 88521357631641) (lf 5167980613) (lf 8389501035) (lf 3391859))) (node (node (node (lf 79791760533807327459983364) (lf 16644104312) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082665643) (lf 14832738507) (lf 1153060608667254972)) (node (node (lf 10182981046450943836164) (lf 117660227125306) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3959840803) (lf 51133398278171) (lf 3227943)) (node (lf 102814874558611) (lf 4094124077) (lf 195720318304324) (lf 3424597)) (node (lf 11476983971) (lf 12027664485213765386246) (lf 139104127639757) (lf 3391869))) (node (node (node (lf 1417349) (lf 14362484822) (lf 1417349) (lf 1417349)) (lf 3288703013) (lf 14027448525) (lf 3449251)) (node (node (lf 47832446984211) (lf 119860995244116) (lf 47832446984211) (lf 47832446984211)) (lf 12416491669) (lf 68725718556701) (lf 3227955)) (node (lf 4093878293) (lf 105015911309487) (lf 127008761233574) (lf 3162463)) (node (lf 30239724216359) (lf 1646665) (lf 1648379043383132206) (lf 12214255621)))) (node (node (node (node (lf 1597573) (lf 16912449541) (lf 1597573) (lf 1597573)) (lf 8486322024707362447494) (lf 1486237360156401730) (lf 203416228479026)) (node (node (lf 1187857) (lf 126454038577176) (lf 1187857) (lf 1187857)) (lf 401455) (lf 51132995510293) (lf 3490067)) (node (node (lf 18143619751945) (lf 138553901154406) (lf 18143619751945) (lf 18143619751945)) (lf 855784546461073558) (lf 9298154428528259072156) (lf 3547567)) (node (lf 253975) (lf 15235326147) (lf 13355929156955920744490) (lf 3195245))) (node (node (node (lf 1613957) (lf 14228185172) (lf 1613957) (lf 1613957)) (lf 128105521225897) (lf 5436448843) (lf 2072701)) (node (node (lf 82814444134824463330082835) (lf 102266795671606) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 91882494582086001678942224) (lf 5839052823) (lf 3522845)) (node (lf 828750302635278472) (lf 1414162721943142426) (lf 811075) (lf 3490121)) (node (lf 725166411895472272) (lf 112713432342723) (lf 68726792478765) (lf 3539315))) (node (node (node (lf 7379382255801213173892) (lf 10201735192) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167038635) (lf 14832738501) (lf 17249050865)) (node (node (lf 14295408787) (lf 131953878499386) (lf 14295408787) (lf 14295408787)) (lf 1532083) (lf 14765744330) (lf 3424553)) (node (lf 120407194820755) (lf 68723570860061) (lf 195720318058532) (lf 3359063)) (node (lf 8338730055520019054755) (lf 127007083520195) (lf 1135039063399416012) (lf 3506557))) (node (node (node (lf 918828892453732484) (lf 15436226662) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315234853) (lf 14027432137) (lf 3383707)) (node (node (lf 87421443301523) (lf 136353669906516) (lf 87421443301523) (lf 87421443301523)) (lf 101167016476820) (lf 14832853205) (lf 3408183)) (node (lf 10805813403) (lf 105015844126878) (lf 136904835915977) (lf 3342687)) (node (lf 56628540203047) (lf 1477224663142154248) (lf 7583965233) (lf 13422362629)))) (node (node (node (node (lf 1335443) (lf 1187975) (lf 1335443) (lf 1335443)) (lf 22542605918217) (lf 120410416455883) (lf 3080313)) (node (node (lf 663569) (lf 138548666662936) (lf 663569) (lf 663569)) (lf 12819243183) (lf 12544200348022960848916) (lf 3162391)) (node (node (lf 1261025489527685128) (lf 136355548954736) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101717107875993) (lf 712735) (lf 3490115)) (node (lf 10671579287) (lf 1017924579749298371) (lf 129758144512202) (lf 3285391))) (node (node (node (lf 319495) (lf 14630838362) (lf 319495) (lf 319495)) (lf 8560118005452542083208) (lf 6241787981) (lf 208915598639164)) (node (node (lf 12013723795) (lf 119858981978166) (lf 12013723795) (lf 12013723795)) (lf 797232803100295312) (lf 1761430) (lf 3326241)) (node (lf 50031738724379) (lf 105015911211163) (lf 15772475619) (lf 3342667)) (node (lf 3422855203) (lf 918844288368394372) (lf 68727060930637) (lf 3424633))) (node (node (node (lf 630801) (lf 12215001142) (lf 630801) (lf 630801)) (lf 129205167022243) (lf 14027448523) (lf 3187075)) (node (node (lf 14295474325) (lf 117661166649416) (lf 14295474325) (lf 14295474325)) (lf 12282388643) (lf 14698496154) (lf 3162411)) (node (lf 981871590655615122) (lf 12685107373) (lf 128108608643271) (lf 3490135)) (node (lf 10773096719422698307588) (lf 118211393151171) (lf 1135039063399170220) (lf 1089543))) (node (node (node (lf 385055) (lf 16107315312) (lf 385055) (lf 385055)) (lf 11611234469) (lf 8855378520966094717072) (lf 3178765)) (node (node (lf 118208171548823) (lf 128657222615126) (lf 118208171548823) (lf 118208171548823)) (lf 170427993702438) (lf 121510733455565) (lf 3522871)) (node (lf 10805813397) (lf 21475328032) (lf 136905372803241) (lf 3424613)) (node (lf 96218610196643) (lf 128107132035271) (lf 132507057856689) (lf 14362001413)))) (node (node (node (node (lf 1089541) (lf 11275395112) (lf 1089541) (lf 1089541)) (lf 1333088032240467976) (lf 129207314784459) (lf 3080313)) (node (node (lf 1712273) (lf 116559507521576) (lf 1712273) (lf 1712273)) (lf 855780697969082534) (lf 120960574849172) (lf 3424537)) (node (lf 101715631349911) (lf 16711622825) (lf 14765654176) (lf 3162439)) (node (lf 1318945) (lf 46734412128323) (lf 129207784521898) (lf 3441009))) (node (node (node (lf 1368199) (lf 15704580202) (lf 1368199) (lf 1368199)) (lf 58827831877675) (lf 7315628109) (lf 141304224522429)) (node (node (lf 46730922074131) (lf 136351656640566) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 1794139) (lf 3227941)) (node (lf 10404368998033204142098) (lf 855787295844155546) (lf 15772442787) (lf 3342673)) (node (lf 87650737709102135901454371) (lf 47833655337027) (lf 110016824881924623630434348) (lf 3539321))) (node (node (node (lf 1286289) (lf 13422960712) (lf 1286289) (lf 1286289)) (lf 3288703019) (lf 1712209) (lf 3260675)) (node (node (lf 47830433718291) (lf 131954818023496) (lf 47830433718291) (lf 47830433718291)) (lf 12685090995) (lf 51133398294557) (lf 3178801)) (node (lf 6241361947) (lf 139100906021021) (lf 127558852821158) (lf 3178845)) (node (lf 774711505958748292) (lf 7896134315035445444742) (lf 925743) (lf 10200743941))) (node (node (node (lf 1695889) (lf 16912621692) (lf 1695889) (lf 1695889)) (lf 12685025453) (lf 5704933395) (lf 3293453)) (node (node (lf 118209782210711) (lf 126458467762266) (lf 118209782210711) (lf 118209782210711)) (lf 1396146124410372118) (lf 139103053766813) (lf 3522875)) (node (lf 14832345237) (lf 1597507) (lf 1117024664621465768) (lf 3359079)) (node (lf 127005338443943) (lf 1044949476249747652) (lf 1153054011597586640) (lf 15435874309))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbba48ec0d50945 0x33c251491f83b2 0x248e10085629243 0x24961c7838d0b2d) (w 0x18643d287d30f65 0x199c3e549278c1e 0x1e2495c6331253 0x1f0c342492d8d0a)) (q (w 0x24be00480790cb2 0x12ca0f7c1ed03de 0x1844491493187aa 0x17242e3806e9247) (w 0x24d63e0873a9267 0x19bc49bc7b30c2d 0x24d649a86829273 0x1ecc49dc7d30dd9))) (q (q (w 0x19543e08676927b 0x7249fc00900ba 0x16724a0c53d0a7e 0x224a1c53d084e) (w 0x196c33c46558caa 0x251e342894580ba 0x69433c87c30d65 0xa740e7467980ba)) (q (w 0xa1c224806e9293 0x724a5c5990b3e 0x24ca4a6c2db05ba 0x19bc3a1494f86be) (w 0x19943a2849292a3 0x255632c800892a7 0xbda4abc5370c25 0x39417c495983d6)))) (q (q (q (w 0x2576334877892b7 0x54c268495f8a8e 0x1e163d1878492c3 0x1f243da49638de6) (w 0x112432049658eea 0x112413d806e92cf 0x109c12b801c92d3 0x25b629d801c92d7)) (q (w 0x224b7c2570b3d 0x25c632d86590a5e 0x183a4b3c44712cd 0x14ac2a4497388f6) (w 0x25de1d4854a92eb 0x12e24bcc7d30efd 0x1944312497b87aa 0xc2a4bfc56912fb))) (q (q (w 0x12524c0c2cd062a 0x1ec4391498388f6 0x26161ea85628e47 0x19a44c3c7bb0c41) (w 0x1cbe335872e9313 0x2624368498b8da6 0x1be633786f89313 0x152a363c7b10d8d)) (q (w 0x1ee43cf498d8a56 0x259430e498f8f6e 0x944c9c54b1323 0xef425c4995804e) (w 0x26562948994932f 0x1d124ccc31f0c55 0x2676394899b8f92 0x267e3bc87a30e91))))) (q (q (q (q (w 0x193431449a1892a 0x19ae335874a9347 0x1d2e16683110615 0x19944d2c7b50c35) (w 0x1e24d4c745134f 0x1342342c6850bca 0x24e437649ab89de 0x26b64c4821e9273)) (q (w 0x26624d7c2010e95 0x177440349b18ae2 0x8c4c149b38ca2 0x1f243e34983804e) (w 0x18dc4dbc7b5136b 0xf6c25e49b98c42 0x26f61d9849c9377 0x18da368c6690da1))) (q (q (w 0xc5418449bf8696 0x11e424a49c1859a 0x271618a86289387 0x270e01380231385) (w 0x26ce10089b30ffd 0xcf2354c7c30d51 0x15ec4cc49c7859e 0x1edc3dc870a9393)) (q (w 0x1a9e3e086a69397 0x1272333c6670f6d 0x15d431247b7876a 0x1a8e3b886a2939b) (w 0x173403749cf8f7a 0x274e3e4877493a3 0x2324eac5690c49 0xf542ae49d7853a)))) (q (q (q (w 0x276e4e986cc93b3 0x153a4eec2010abd 0x14ac2aa49df8b62 0x278e494874693c3) (w 0x26324e8c5cb13a1 0x25da4f2c027004a 0x1ee436749e79342 0x1b5633686d48d9f)) (q (w 0x24dc337877f13c1 0x27a606d84b68eff 0xc5431549eb8fee 0x27be20584ca93db) (w 0xf824f8c5b10c65 0x27943ff49f38716 0x27de308859893eb 0x1b34332877513bd))) (q (q (w 0x7844d987e3043e 0x9c01280211302 0x1944403864d101e 0x27143f347758fce) (w 0x27ac07280db0eea 0x1e4331868c8eeb 0x1d9a346c76f0cc7 0x265430947678f82)) (q (w 0x27ac07287e7059a 0x18d23bac7751016 0x26ce1a589958b62 0x27d2380c7c30e01) (w 0x25e43b949df8ad2 0x27e6156822293d7 0x18a24fdc3210c55 0x1f4c3a749fd8642)))))) (q (q (q (q (q (w 0x1d4e3dc87528e9f 0x1fda4ffc2ad06e9 0x266c24c4a019386 0x281629b855c9407) (w 0x1d2433487790a95 0x1de60f0855e8cd3 0xa3c1bd4a078a52 0x282e2d388029413)) (q (w 0x12ea506c1e10acd 0x1e8c3964a0f87a2 0x28464d484948e5b 0x8da509c9a91385) (w 0x284c3f94a1583ee 0x285e1e9855c9427 0xee250cc0430231 0xf6c2ae4a1b889e))) (q (q (w 0x287e1ee855c943b 0x8e2510c2030abd 0x2dc0804a238402 0xe3422283b8816f) (w 0x1cce3e08732944b 0x179c345876d0f31 0x267c248479980f2 0x1f1a513c3a90a8e)) (q (w 0x28a631989a7934e 0x151c515c92b0eed 0x1ef43358492945b 0x28c62d38632945f) (w 0x151a32ac6570ca9 0xa4412046579342 0x28d64c885469467 0x17251bc3a90a8d)))) (q (q (q (w 0x28cc2c74a398cee 0x28f607284b09477 0xdd251fc3bd0961 0x1e2133c26d04ce) (w 0xe8c4aa4947928e 0x1f0c32c465b8cb6 0x25562d185468cb3 0x30c49f4a418a5a)) (q (w 0x204c3ec808f017e 0x29162d386349487 0x151a521c47d1485 0x14b42d48a478756) (w 0x292e49e82f89493 0x1922526c1eb0aa9 0x193c3254a4f89b2 0x294632786408c97))) (q (q (w 0x294e1ce83bf07d9 0x16a452ac3a70a8d 0x296610a837494af 0x1e92494c9290eed) (w 0x11ec4b9849512a2 0x296e4948a4492a3 0x2682336c66d0e19 0x1522386ca370752)) (q (w 0x10ac26b49a19322 0x297e279864494bb 0x159a2b1c2050ac5 0x11e44934a61840a) (w 0x299623c849294c7 0x25da533c31f0c4d 0x11e42484a699322 0x29b61d4849094d7))))) (q (q (q (q (w 0x1eca537c9a914c9 0xab41104a718e9e 0x29d61a2863694e7 0x205c3ee853912d9) (w 0x19bc3d2860e92db 0x1e9629b85968cdf 0x17742ec886f10e6 0x28be517861c94ef)) (q (w 0x1bc23c1c7b90f05 0x15bc20346f18f72 0x27c04c8a7987aa 0x29f62d0854694f7) (w 0x1996332874514d9 0x29fe309839307c1 0xc92540c3990945 0x33c1784a8381aa))) (q (q (w 0x2a1e06d8996950b 0x21ba4b7c53f12dd 0x269c4f84a8992ae 0x2a2e06a813093e3) (w 0x1892546c52b1499 0x16c431c4a8f8aee 0x2a461de8a4c8c73 0x297600c815314b9)) (q (w 0x184a549c5a50c65 0x1a1c03c4a95859a 0x185c33287b48d0f 0x26a64d484908ccb) (w 0x184a54bc47b0cc9 0x253412c4a9985a6 0x1e863d187a09537 0x2a2254ec3db0965)))) (q (q (q (w 0x1a0c28a80790bca 0x21cc16786770f82 0x169c1a9885b00ba 0x18dc4df85bd0b76) (w 0x1ed43e487c70c66 0x204c04787d90c32 0x23e43f84d910d6 0x128c058896d0c25)) (q (w 0x29ec1ed83b7129a 0x19de3ee881700c6 0x15c43ecc1fb0abd 0x25b400e82ad10a6) (w 0x128c1a580b106ea 0xf6c33b83b710b6 0x1c242ee886f14f6 0x16c431987c70f92))) (q (q (w 0x194425b88770966 0x205c26c808f10f6 0x18c292887f0fba 0x219a047c09f0136) (w 0x23e435808f0a22 0x27c04e85a10c05 0x204e3c287548cef 0x10a2047c503011d)) (q (w 0x177453b886f153a 0x1444433807f00c6 0x1494327863b10ee 0x18c435808f0a1e) (w 0x17e04f809b00be 0x2d419e408f89e6 0x1ec40b8101016e 0x25361d483ea8c77))))))) (q (q (q (q (q (q (w 0x136404789f110fd 0x21bc29b887292db 0x2a6a53bc5dd0bb2 0x165c2cc8427039a) (w 0x1c3c37b41cd8c26 0x29ee06782ec8def 0xb043e586f105f1 0xd144dc4a89937e)) (q (w 0x8e42bc8a7e9537 0x7840f58853063a 0x27404c881700fe 0x24e417e485390de) (w 0x18ec167885314ff 0x2a2442d8637068a 0x12dc25989a710ae 0x1f403d84d906e2))) (q (q (w 0x27a443f896d10ee 0x18ee277805e80f7 0x1bb417c860d14d9 0x1ecc3e487d30e8a) (w 0xf5442f861b0f6a 0x218c25b84b301b6 0x215c26c807b0c76 0x165c4b5859880f7)) (q (w 0x205c2f088731282 0x126231dc86f0fba 0xea42dd89a91486 0xf5400e885f0362) (w 0x213c42d863b07b6 0x12cc07e80f9137e 0x205c2778863096e 0x16843a2805f0fba)))) (q (q (q (w 0x1f1c319863704e2 0x1ec26c87b50f92 0x219c047861b10fe 0x18ee3dc872a80f7) (w 0x29dc43985d70399 0x1f7440b80630bb2 0x194443b807d00c2 0x17c04f809b0a4a)) (q (w 0xdea03dc07b10f6 0x165426b407d855a 0x1a7e3dc869e839b 0x1ee02f84f300f5) (w 0x21da376c7b90eed 0x218a395c8730bb2 0xb54309474589de 0x1894328872a90a7))) (q (q (w 0x151c1d487448e57 0x18cc3e587b90eee 0x14b443f805f09b2 0x11e451347458b46) (w 0x168c3a284f910c6 0x15bc43b885f0a5a 0x1364439872b0ad2 0x1d1a395c07b00be)) (q (w 0x1d161d484911256 0x16c4277886308f2 0x21dc42f808f10fe 0x1ec26c85690ade) (w 0x1944303477780be 0xf7c21385970bae 0x1d1a42dc5370aba 0x16c43a247478f72))))) (q (q (q (q (w 0x18c1f3885a8e8b 0x274030881700fe 0x13cc3bb84a9013e 0x18603d872b00be) (w 0x101c20483cf0771 0x18c277806110be 0x17c04f80990fba 0x177443b40618eee)) (q (w 0x1494030886f0ca2 0x26fa030c09f0136 0xab42f8406389b2 0x1dde2da85488e57) (w 0x1a6a334c6690921 0x1e407586890f2e 0x21dc2b5867681d7 0x217c3e386330b62))) (q (q (w 0x26a43da83a90f92 0x13bc43184790c2e 0x21ec03d805f09b2 0x21bc047887f00c2) (w 0xac01784a48cef 0x205e1c6842a8fbb 0x1a0a42dc95f0f55 0x276c10f46838f82)) (q (w 0x14ac296890890cf 0xea442d897290df 0x19a61d4866890b7 0x128a43bc47b14d9) (w 0x275a495c02b005e 0x26741f64941807e 0x1e9e3d3860e92bf 0x289a4b5c2c105ed)))) (q (q (q (w 0xd2c466496d8a56 0xbac0be80d892e7 0x1424037499d85de 0x142c03749d78a0e) (w 0x116430149db8a1a 0x14ec2b14a2787be 0xdb4043836a8ac7 0xdb60cd84b686d7)) (q (w 0xa1c0b9896700dd 0x174a4b3c4d1099e 0xcaa521c06b00d2 0x8041834a778582) (w 0x153c29783ac9513 0x1f0438f4a9f8a92 0x173c03685d08e3f 0xcec0b9894a8b9f))) (q (q (w 0x120447345d18686 0x2a8e2d888ec9543 0xcea552c3cd0965 0x95c19d4aa7859e) (w 0x24d649a80789553 0x18d2555c2770675 0xcea556c7c90f8e 0x23aa0e4c1c9038e)) (q (w 0x1f0c38c4aaf8b46 0x2ac612a833a8e33 0x1c6a559c3d51409 0x27dc19d471b8f62) (w 0x196632c800893ef 0x2ad6300844d0c0d 0x1f1e3e487c71329 0x18242a34ab78f6a)))))) (q (q (q (q (q (w 0x1743b6867e9573 0x2aee29b85668cff 0x96a55ec29305ed 0x1a0c03c4abf84f6) (w 0x170c2e2806e8d07 0x2b0e24088e49583 0xa7a562caad0f69 0x1f243c54ac7848e)) (q (w 0x2b2602581308f17 0x101a562cac50c35 0xf742b34acb8096 0x2b3e16a8a88959b) (w 0x1522568c2750571 0x2b4e30582c303ae 0x7843068a3f0ac9 0x289251fc2fd05f2))) (q (q (w 0x111440b4a25805e 0x77e01681de902f 0xeda1ddc02f0775 0xbc1dc43b7805e) (w 0x82e01f820a8773 0x832108c03f0421 0x27415c420d807e 0x41601e81048573)) (q (w 0x83a104c03f0411 0xf4081420f807e 0x40601e81008207 0x132027c03b009d) (w 0x26c0d7404d8076 0xaf604e82bc835f 0xada15dc09d0575 0xac06c42b7813a)))) (q (q (q (w 0x11de04f847681b3 0xf82028c03b00a1 0x1041f143e18082 0xf7e02083de87c7) (w 0x2da1f2c04107c9 0xbc50d40b7807a 0x27ce02089f29437 0x31204ec09d15a1)) (q (w 0x8402440c58046 0x119604b84648093 0x11a022c0210089 0x25c23140478042) (w 0xeb601383ac88c7 0xf2a1e4c0390791 0xe41e343cb8072 0x7d601b81f4878f))) (q (q (w 0x7ca0f8c03703e1 0x940eb41f3806e 0x31e01180c683af 0xaba0d2c0930349) (w 0x14dc2cf42af812a 0x3b601a80ec95a3 0x289a510c53b1441 0xdc0f74a278082)) (q (w 0x197632e800883df 0x2232fc65f0011 0x19f402e40098cc2 0x19ee33d805c8cc3) (w 0x1e202ec68100b9 0x1a2c03c467d8d12 0x2be34780ae80f3 0x5b2340c6ad02d9))))) (q (q (q (q (w 0x1ae40df416d8d5e 0x9ce36e8272837f 0xb2a344c6eb0595 0x1b94165468b8dce) (w 0xb2e37482ca8d1f 0xe22356c7170711 0x1c441c446af8e26 0xe2638a83888d73)) (q (w 0x1222220c7390881 0x1eac30744898e82 0x1b963d4860e8dbb 0x183a373c7ad0c1d) (w 0x1e8c0df460f8f5e 0x9ce3d18272837f 0x11021c4c7a30711 0x1dc43ab44418f46))) (q (q (w 0x2be3b880ae8dd3 0x1ab2340c7710d01 0x1c3c35246ad8ee2 0x1bae38786fe8d4b) (w 0x1d6a0b6c70f02d9 0x1f2437d46ff8fa6 0x1c3e3e4875c8df7 0x1e9a35cc7c90d71)) (q (w 0x1ee435747118f92 0x1b963dc86e48d5f 0x1b0a34bc7c10d2d 0x1f0436b46c38f82) (w 0x1a3e3e0868e8daf 0x1b6235ec7c30d79 0x1f0c39a46d98f86 0x1c563e187608e27)))) (q (q (q (w 0x19d238bc7c30f1d 0x1ec434946758f62 0x1a663d886988d27 0x197235fc7b10d7d) (w 0x1ec4345465d8f62 0x197e3cb865e8d17 0x19f2330c7970cc1 0x1db4004467d8f2e)) (q (w 0x1e63b680788013 0x17235bc7050d6d 0xf400e405d8e0a 0x216042801c807b) (w 0x72382c7d50039 0xec00e40318062 0xfe01f801c8077 0x72020c0410039))) (q (q (w 0x20c00e40818102 0x1cd640a801c8107 0x7239cc8370039 0x207c00e4741904e) (w 0x1d6e41d801c8eaf 0x723aec81b0039 0x20fc00e47619056 0x1dc6423801c8edb)) (q (w 0x723c7c84b0039 0x20bc00e47979046 0x1e9e419801c8f47 0x23200ec8430039) (w 0x4c04640118022 0x5600a808c8027 0x112024c0330091 0xcc02340458066)))))))) (q (q (q (q (q (q (q (w 0x1260488048808f 0x11a022c0910089 0xa402740478122 0x136014804c809f) (w 0x272028c02900a1 0x7c382408d852a 0xc63eb8030813b 0x1cd201dc0290075)) (q (w 0x1ff439c47058fb6 0x1ce63f687408e6b 0x1d6a3a0c7e50ead 0x1f843ae47579002) (w 0x1d763f887608eb7 0x1dc23b0c8050ed9 0x20443c7476d901a 0x1e3e3f487968ee3))) (q (q (w 0x1e9a3cbc7f50f45 0x202400e47a38ff2 0x1e9e29c8a1c803b 0x167a3d4c1d512e9) (w 0xe5a3d5c59704f6 0x15bc31547ad884e 0xbb414181de8f5f 0x1ee606787b185de)) (q (w 0x1f062cb87ab0bad 0x1f0e020803f0acd 0x1f26016802b05e5 0x1ee600b82d30f71) (w 0x1f4e1c683b30f81 0x723eac0fd0611 0x22da3fec53d0a7e 0x142402c88d01ca)))) (q (q (q (w 0xb440ef40518132 0x1572408c2ed05e6 0x14f430948158a72 0x14fc16886129037) (w 0xb401582ee903f 0x16c42d389109047 0x20ae2968546904f 0x20be43785a70a8d)) (q (w 0x20ce020803d0971 0x165a41bc56b0ab9 0x2b042cc483b9582 0x80c2b3483f84ae) (w 0x211e02182229087 0x1742425c5a71175 0xd2c1ba4a1d84ae 0x2b5e124859a95ab))) (q (q (w 0x124256cc52b11d1 0x7841104adb8756 0x1a6634c868695bb 0xf22139c5ab04e5) (w 0x4c39a4adf8746 0x21ae43580150022 0x9ca570c56f0c49 0x7541a382a7047e)) (q (w 0x8840d981f4847f 0x3e418442738446 0x7a40f2892e95c7 0x2b9e07c84b695cb) (w 0x2ba64368839128d 0x1e4e2df805d0f25 0x1952575c4870cb9 0x1a82576c47d08fe))))) (q (q (q (q (w 0x136c56d4aef8e5a 0x2bce499864295e3 0x259e32289670c81 0x88257ac04307e1) (w 0x4401f4af78086 0x11e43724af9802a 0x2bf6072888095f7 0x14fc57fc24d0b31)) (q (w 0x2c0e1d4854e9603 0xbe455e869901d9 0x11f41cf84908d33 0xe1e1c38710873f) (w 0x2c1614782930439 0x88a583c52d1225 0x2be2584c091012a 0xbe2585c20507ba))) (q (q (w 0x2c3e3778b0d93d2 0x1962588c1c704b1 0x25c2589c47d08fe 0xe7c32c49718a62) (w 0x14ac4bb439f9472 0x27662b589d8962b 0x46258bc3a907d9 0xeac4a34b198186)) (q (w 0x1a0c1cf892c9637 0x2c762b7862c873f 0x12222c6c58d0485 0x2512244c003000e) (w 0x1aac09f4b1f8b7a 0x2c8e29b855e9643 0x8c01087750229 0x2c9605d84a08eeb)))) (q (q (q (w 0x18d2593c5e11219 0x4c3b64b299252 0x2cb600987409657 0x2cbe27486610ec5) (w 0x62e0c580a7027d 0x23a4598c5dd11d9 0x2cd61608b0e9667 0x18d259bc9b5137d)) (q (w 0x4fa59cc34d0b7a 0x4fe194832d0592 0x1ea259dc2c105f1 0x62c53b4b3d8b7a) (w 0x18d41328328967f 0x8f42cc4265869a 0xef41f7885c9683 0x14bc21f893e9687))) (q (q (w 0x24f44b54b458a62 0x1c225a3c1eb0c32 0x81c2b34b498df6 0x2d3633e86b49697) (w 0x184a5a7c04307d9 0x2d4e16b8b518a7e 0xeda5aac6d70485 0xcba5abc38b07ea)) (q (w 0xe6c1e54b598146 0x2d6e0218af507de 0x6925aec9b50ddd 0x2840764b4d969a) (w 0x2d8623d849096bf 0xfaa5b1c6750cf5 0x75454f4b658786 0xeda38cc719128a)))))) (q (q (q (q (q (w 0x127454fc38d088a 0x2da60f5896a96cf 0x2dae14782930441 0xd345b6c5b90c69) (w 0x2dc61a7863696df 0x118c5b9c05d0e7d 0x14ce299871096eb 0x2dde01c80350961)) (q (w 0x12825bcc52d0cdd 0xe941f54b7b8a06 0x2dfe1d48a4096fb 0x12525c0c95d0db9) (w 0x116c1ef4b838176 0x1a3428c4b858722 0x2bbe5778af48d1b 0x2c5a5c3c4ef0941))) (q (q (w 0x140c2904b898086 0x19ac3734b8b8c9a 0x1bae37587d0971b 0x2545c7c5b10be1) (w 0x9841214b91812e 0x13bc4834261836a 0xfc442e4b938a06 0x12725cac0970122)) (q (w 0x5401e4b978732 0xefc2584b998026 0x14ec3b044838906 0x65c0804b9b8a72) (w 0x37407081ee973b 0x19bc17c82f70a6a 0x1b040eb45359276 0xc541834b9f8cfe)))) (q (q (q (w 0x2e065c085469743 0x14725c5c1791715 0x2e2c0378ba3889a 0x140c3208645050e) (w 0xd4421b8b749717 0x2dd631a863306a6 0x2e961a981a306f9 0x1c6623187190e79)) (q (w 0x2e9e2948b970a8d 0x271c1a0829b157d 0xcf413c8342957f 0x2eae38886ee9753) (w 0x2eb63e586ed0a8d 0x101a5d7c38b07c9 0x24ec17c4bb188ea 0xd841b1806e9767))) (q (q (w 0x2ede1e2892e976b 0xbf25dcc5750811 0x28f43ac8bbb8dee 0x1d660f580e50786) (w 0x204e25888130aa9 0x2ef603580690ba9 0xc845dfc0d505d9 0x2f0e16787389783)) (q (w 0x24fa5e2c66f0f89 0x1f225e3c3ab0746 0x194167832106ca 0xb343c74bc980ce) (w 0x13cc28887349797 0x1fe4005800f001a 0x2f3416f8644979b 0x2f3632686290c9a))))) (q (q (q (q (w 0x2f3e37386e91479 0x1dca5e8c52b0786 0x24fa5d9c0e51766 0x29ac06180bf09ca) (w 0x2ecc2a781d5092a 0x16c45c0852f0a62 0x15c42b48741003a 0x2c1d48bd11002)) (q (w 0x1f5c007800d003e 0x20025d9c4790fb6 0x2ecc295875d0ade 0x1894007800d0016) (w 0x2f343b884790c1e 0x1bdc007800d0016 0x39417c86ef1336 0xafc3fc82cd0fd2))) (q (q (w 0x1d0438589fe8c1f 0x1f2417c831f0de2 0x19441b2801d0696 0x19c03280e50c1e) (w 0x3c5e68771057e 0x24ac3fa800b001a 0xb343f482cf0fda 0x2f243f0460f8ff2)) (q (w 0x147a307cbcd0c1e 0x14c449f4bb3833e 0x182424a4bc98a5e 0x2dc04483e0979b) (w 0x18a205bc4b70966 0x14c432a4bd18646 0x2ab45874bd38a5e 0x1dc400e834b0b62)))) (q (q (q (w 0x2c312864d0ca2 0x183c15f800f001a 0xb343f482cf0fda 0x2b543e3870897ab) (w 0x2da3e3c34b055a 0x183c00789cd0ad2 0x2a1c1f640b7859a 0x1d2449d872d05f2)) (q (w 0x1cd423d84910e86 0x1dc432284d909e6 0x1fc402183a90f8e 0x742ee88010ade) (w 0x24ac3fa82bf016e 0xc843ad82df0c1e 0x34005831f0e82 0x1fa416787ed001e))) (q (q (w 0x2de5ea8623059a 0x1684150845f0c09 0x1cb42a3822107e2 0x1bbc37989d30da2) (w 0xb7e29581eb12d6 0x183e57686bb03ad 0x19c03289a306c9 0x2de05b87c9059e)) (q (w 0xac4d1c5030949 0x136c0c54bd5805e 0x24b44a2839f0d52 0x6e4053815b04be) (w 0xddc1ba818d0522 0x29dc194896b05f2 0x266c37d893b0cda 0x186c3da87b30f7e))))))) (q (q (q (q (q (q (w 0xafc3ed87d7003e 0x3400580b70eda 0xd945ea87f5001e 0x1f243f687e9068a) (w 0x19c03282cf059a 0xe7e30b876c80cf 0x3c006800b016e 0x1c442a08490816f)) (q (w 0x1f264da86331336 0x78418082f70fd1 0x12dc3d14301857e 0x2f663ad80e517af) (w 0xac0148bdb8252 0x36c007800d0016 0x8d4150837b033e 0xbe417b81eb0fca))) (q (q (w 0x19b415f8029005a 0xc042af87570f7e 0x19c05b87b31276 0x3c005800d0c22) (w 0x3c006800b1796 0x7b458985348603 0x15b418e87570eb6 0x3c006801f0016)) (q (w 0x2de229ac7db0fae 0x7ac0f185e71626 0x7c00585350e82 0x17a43eb800f001a) (w 0x14d649d8abd05ee 0x2f5426c89bf0ee1 0x1e6c29a8797094a 0x63c55e892d0cc6)))) (q (q (q (w 0x1fa417c82cf0fda 0xbc0158301059a 0x26d415f87db0fae 0x2dc3d9893b0f6a) (w 0x19c007800d0016 0xc0612a859880cf 0x1dc229ac92b0f2d 0xafc5254bd58c9e)) (q (w 0x27a43d14a4b816e 0x2c007800d01ce 0x340058bcb1496 0xd2c31a4a4b801e) (w 0x2c1a38bc297bb 0xaac1ba800f001a 0x1efc3368067003a 0x3c006800b016e))) (q (q (w 0x2c0748bd69787 0x2f7e06d800f001a 0x2f860b5816714c9 0xddc0b2816114c9) (w 0x10dc5354be397c2 0x7c4a34be5886a 0x2f7c5e187db0fae 0x1ecc49d8abd05f2)) (q (w 0x725e1c2bf016e 0x3400580670b66 0x25c45234067801e 0x19c52587d7003e) (w 0x274c3ed87d7125a 0x2f7c49587f50f6a 0x1ecc49d8abd05f2 0xdd2033c2bf016e))))) (q (q (q (q (w 0x2f5a523c37b02c6 0x1fd40338bc317c6 0x19b43da899b1256 0x24ec17c80db0f7e) (w 0x3400580b70f66 0x345e582bf001e 0xbea033c00b001e 0xe0c20740b78dee)) (q (w 0x2f0e27286329497 0x19843814bcb8b76 0x2f5e23a84088e07 0x2f7e30d8a710961) (w 0x4f25f3c0e105f1 0x10ec3194be98146 0x2fb60c782f897d7 0x127a5f7c64d0c89))) (q (q (w 0x1f5c3464bf189de 0xe8c32e4bf38fb6 0x2fde2b8862a97eb 0x152a5fcc1930209) (w 0x7c535854f168a 0xdda5a2c7db0fae 0x7ca5fdc61b1396 0x9541a14bfd8d8e)) (q (w 0x30060ff856497ff 0xab4400897f1011 0xd143a0837503d6 0xb417782f1063e) (w 0xac007800d0016 0x124a601c7e900ce 0x2f6a602c47b09ba 0xbc41a28377033e)))) (q (q (q (w 0x3c006800b005a 0x36c033802b0052 0x18da5edc7e905f2 0xc845ec4c0789ba) (w 0x34005802d05de 0x36c033802b001e 0x199c1cf87e905f2 0x340058bdb0e16)) (q (w 0x2c4c248439f801e 0x26342a381d3087e 0x7c49689450756 0x14d4589c7db0fae) (w 0x19444ea87570a56 0xa9c0d081a31012 0xddc1ba82a3055a 0xc841a287410eb6))) (q (q (w 0x203417782f1063e 0x266c38587bf0c32 0x1bbc37886f713a6 0x34005802d073e) (w 0xe7e033802b001e 0xbc25ecc3a30921 0x39417e4bdb868a 0x302e1ad82f09813)) (q (w 0x3036033802b005a 0xa3c0c4826b128d 0x19b431a837706ea 0x18643da87bf136a) (w 0x139c3ed87d7003e 0x13643ee87f509ca 0xb0439c8c0d0ee2 0x3400787e9073e)))))) (q (q (q (q (q (w 0x5442684c0f8016 0x19429081af1823 0x343f482c10e72 0xc84328800f0016) (w 0x137439a8c0f101a 0x1dc426c87dd0fea 0xe7c1608739181a 0x1fa4005800d001e)) (q (w 0xb4178834505de 0x1fc2032c0670056 0x196423a85550782 0x300c49685250eae) (w 0x6240cf865113aa 0xddc1ba880d051e 0x1e0c333866d0c32 0x19431b87cb0fa2))) (q (q (w 0x182c3ed87d7003e 0x30343b882c3058a 0x3c1cf82c10e72 0xd143f4800b001a) (w 0x19c015802d05e2 0xab418f87e480cb 0x19b430c8375101a 0x26543e587d10cce)) (q (w 0xbc41a28065003a 0x19c015802d05de 0xb0439c8c0d0ee2 0x3400787e9073e) (w 0x1d4c51f40658016 0x67c291439f8de2 0x2bd408b84d908be 0x266c39686a314d6)))) (q (q (q (w 0x10c37786f30dea 0xea45e68a368deb 0xe6e1cd893e8fcb 0x19c015802d17b5) (w 0x203623283f08fd3 0x2656162847f0e21 0x1c22146c28d06e9 0xdd431a8a3f936a)) (q (w 0x300e14e820a979b 0x12c2607c2970571 0x19343204c1388f2 0x208e0338822982b) (w 0xfb260bc4250b2d 0xa841ba4c198782 0x1fc41d48b649837 0x152a3f8c45f08ea))) (q (q (w 0x180a5b2c39d0a5e 0x177400e4c1d8542 0x38c06f8bb6983f 0xd4c21d89449843) (w 0x2b143d485470c66 0x274c29587db003e 0x308e30b87b5136a 0x30961a984e30c6d)) (q (w 0x308c2de85bb1472 0x14542f2892d0d06 0x1dc430b87b5136a 0x2c18a8c0d0eda) (w 0x1f5c007800d003e 0x1d0441180650fb6 0x2c007800d0e6a 0x68c061816c981b))))) (q (q (q (q (w 0x197433d84df026e 0xeac1d1866f0592 0x1f6c3eb801f08f6 0x4dc4d18796826f) (w 0xbc0158ac50ee2 0x1ecc189875b0a56 0xc543b686170f7e 0x34005882300ca)) (q (w 0x151c0e987e9001e 0x1ed44e989750f52 0x2c18a876d0c2e 0x208c032800f001a) (w 0x4dc29a416d8a56 0x1d6c30b87b30f7e 0x2c18a83130eda 0x14ac411800f001a))) (q (q (w 0x14d209bc7ed00ca 0x185c3da871108f6 0xc5409b876d058e 0x194007800d0016) (w 0x4de3f6852b1046 0x1dfa29ac0431831 0x11d42bf49a394b2 0x268c1de8401080a)) (q (w 0x28e432a85350eba 0x26a406180bf087e 0x24ac3fa847b092a 0x1cb4336898d03a6) (w 0x1eec3df89d31336 0x1db43ad86170f6a 0xa400f83150626 0x1943ed87d7005e)))) (q (q (q (w 0x1fb40b685511046 0x1d0439a8c0d026e 0xa6007800d0016 0x185c3df866d06e9) (w 0xc54014876d04d6 0x1fb40b6882300ca 0x2c3a08735181a 0xa63f4800f001a)) (q (w 0xddc2f281a117e5 0x185c3df866d0fd2 0xc54189876d0eb6 0x3c006800b1046) (w 0xa425f80650952 0xbe27787dc8053 0x2c4a09bc3c31711 0x87c11081d50546))) (q (q (w 0x38c06f81a315ca 0x1f5c00f81150232 0x12541d1852b0fb6 0x1624209416d88f2) (w 0x1ab438985470866 0x7a4572892d0746 0x12c43bf80e301be 0x1ef43ed87d7003e)) (q (w 0x1ecc3a787b513a6 0x2c3a0852b0c2e 0x1fe423c800f001a 0x7c61045898052) (w 0x25d23eec7db0fae 0x85c0d184ed163e 0x12540b681130756 0x2edc38a80bf14ca))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c3eb801f125a 0x7a40f287dd08f2 0x45c10c837a82db 0x7943ee816d0342) (w 0x1ed44cd89d303d2 0x19b43de86a30da2 0x1d0430b87bb0f7e 0x1fe4007800d0016)) (q (w 0x2d120b6c5890052 0xa9c151821b1636 0x7a63ed87d7003e 0x45c06180bf06f6) (w 0x3400587410226 0x1fb601487f9001e 0x24ae15381d50439 0x1fb40d185e51625))) (q (q (w 0x1ed44cd89d30a2e 0x1efc33687bd0d46 0x24ac01487f90a56 0x1b4425f875b02da) (w 0xc543b686170f76 0x2c3a0882300ca 0x18123f6c00f001a 0x202427387f117aa)) (q (w 0xa8415681e914ca 0x87c10e85a10216 0x17943ee81d312ea 0x5b43f680e301be) (w 0x266c368872d0b12 0x185c3da87bb13a6 0x1943ad83150eda 0x3400587411046)))) (q (q (q (w 0xa43fc84bf001e 0x19401787f50626 0x14443fc402f9046 0x2c01787350052) (w 0x1db2014c00f001a 0xc44014402f97f6 0x1892014c82300ca 0x15b44ee40e38c9a)) (q (w 0x5b60cb81028217 0x1efc33687e906e9 0xa9c18a876d0c42 0x19441183110e82) (w 0x7a6007800d0016 0x16f42c4c3510c69 0x14dc03386128fbb 0x1ed44da8a450ec2))) (q (q (w 0x19418a876d0c42 0x3400587711046 0x1fb60148801001e 0x1cf43f8c46515e9) (w 0xb45ed87ec8feb 0xba016c0670056 0x3c006800b062a 0xbe41180650fd2)) (q (w 0x2c0158b7b0f2d 0x2924016800f001a 0x24b43cd85e7128a 0xdd41478663055a) (w 0xa43ed87d7003e 0x1efc33687b513a6 0x1db418887410c42 0x3c006800b062a))))) (q (q (q (q (w 0x68c0d087e903d2 0x2e4118065005e 0xc02006c1e11255 0xc4c3f0400f8a6e) (w 0x2e03288230016 0x24fa00fc0ff0611 0xae0ea802983a6 0xa2016c1890225)) (q (w 0x100a014c9750f52 0x1582017c4750ad6 0x2aec3ab40658a6e 0xc7c0ef40678bba) (w 0x1d5a0f4c2ed05e2 0x19a2b0c5dd0f86 0x170400e803f0082 0x5d40ab40678016))) (q (q (w 0x158600585608e83 0x10a212cc27704b1 0x35c25047d7888a 0x29023f0c5030fb7) (w 0x11441db47e99322 0x6040ba833e8fdb 0x1fe6005894e867f 0x252a400c00b1265)) (q (w 0x2c03748098016 0x208e005896880df 0x2672499c00b13a1 0x2c560494b8016) (w 0x174600585d0929f 0x276a4b4c00b13ad 0x2c3e149758016 0x10600580408f87)))) (q (q (q (w 0xfa419c00b1065 0x2c042403f8016 0xf6005803c810b 0x20ea040c00b0101) (w 0x2c041483b8016 0x26760058a1c8107 0x2be241fc00b107d 0x2c58549a38016)) (q (w 0x259e005896693a3 0x2bca4ebc00b1715 0x2c5cc49db8016 0x2e0058bb4943b) (w 0x231a52cc2ab128d 0x223a560c8f516d2 0xbdc17c81eb01ca 0x443ad4af39582))) (q (q (w 0x1d6e4278013002a 0x153a427ca0d05ed 0x24b2506c027004a 0x1e3a57cc189051e) (w 0x215c0098011002a 0x215e2dd8a548f1f 0x15b4585c1ff0abd 0x2c6e23a851c9627)) (q (w 0x2c7e40083630c89 0x1914320835f1265 0x24cc1ae8642968b 0x2d165a2850912d2) (w 0x2baa5c4c16f02a9 0x6040374485890a 0xc840264aeb88a6 0xd3c51c4b8b863e)))))) (q (q (q (q (q (w 0x2e6631986370b6e 0x14fc14289490ba1 0x2526143806e8ba3 0x2ed61ab835900dd) (w 0x25225eac2cf05d6 0x252617782eb02fa 0xca25edc2570b39 0x2d2616083751692)) (q (w 0xc225f9c01901b1 0x22ba5fdc30b1806 0x23c28f4c0d8696 0x165a047c09f0136) (w 0xf961f283930722 0x30662038baf0811 0x26e04f809b0a3d 0xea442f83e50801))) (q (q (w 0x21cc23c84910732 0x13bc2d085a710c6 0x1fc26c805f0c66 0x1544254809f0132) (w 0x26c3da89b51336 0x17e30b808f10fe 0x26a03fc0d50941 0x184a02fc05f0cee)) (q (w 0x197c165408f859e 0x1c44377895a8133 0xf961c787ec813f 0x135233bc38f076d) (w 0xe3c1dc485f82a6 0x186030809a90c7 0x18ca439ca3f06ed 0x16c4516487f89ba)))) (q (q (q (w 0x30862708632945b 0xd02611c5a70a91 0x6841bb4c2782a6 0x29462e08a509853) (w 0x17b4324834506e9 0x9ac1ba4c2b8b42 0x30be1c983e0985b 0x2c44a54c318966)) (q (w 0x168c4d04c3385de 0x30de29881d6986b 0x159c2ae82270b09 0x30ee21384ce9873) (w 0x2d8261ec35106e9 0x1ec04d4c3f89ba 0x26e02189f880f7 0x2b1202fc05f00f5))) (q (q (w 0x26a203dc3510b72 0x6240d249f988f2 0xa961528a589883 0xdea52cc35116d9) (w 0x310e35a8b6d834a 0x17e030805f10f5 0x18627283a50921 0x18da43dc1a51411)) (q (w 0x2512504c35309ce 0xdda622c4e309c2 0x17043204c4782ca 0x312e1c883e09893) (w 0xbaa626c5b51471 0x29142a4834503a2 0x2e82627c5a70a5a 0x9a41574ba1859a))))) (q (q (q (q (w 0x314e1d589a898a3 0x2ebe5dc8baf080d 0x151a55ccab90921 0x1ed42958c5593a6) (w 0x30d62968c3498af 0x316629881b30a91 0x316e18e80d51591 0x2ae262ec1f9060d)) (q (w 0xbc255cc99b13a6 0x39c17d4c5f81aa 0x318612b859885f7 0xd52631c0bb05e5) (w 0xd6c32447038e06 0x319e0e181de98cb 0xd2c5ee8a3f13fd 0x31ae3d0872a98d3))) (q (q (w 0x1e22636c4790e89 0x9a410e40b7816e 0xc74177421d84da 0xd2c4ff426981aa) (w 0x30cc00b8bfa98df 0xc2a638c2cd1296 0x31ce16680f90626 0x268a352c6a50e99)) (q (w 0x17c4a049a38026 0x5400987c29283 0x5b263ac05f0022 0x285c63a416d816a) (w 0x4400a8756942f 0x2e6a63bc05f0026 0x2d45ce4b9b8a6e 0x9660e18258973b)))) (q (q (q (w 0x2c42625c45b1895 0x14fc5ed4b118532 0x210e29d884297b7 0x1f4a574c7ff15d1) (w 0xdc57247d3871e 0x2ede01c8bb695cb 0x1c62015c0250055 0x5c40374719812e)) (q (w 0xb643ea4c7980be 0x20be2c3882e8fab 0x268a427c2c1109d 0x3fc25b49a380be) (w 0x16842cb882698f7 0x101c22583b898fb 0x443b84405880a 0x31fe02f8013002a))) (q (q (w 0x28b2640c1fd060d 0x14ac2a34c838752 0x17c0088a1c990b 0x322605a8154990f) (w 0x10aa645c5b1119d 0x26d45ee4c8d888e 0x32465a0832c991f 0x157a649c1bd0485)) (q (w 0x7ec11b4c95840e 0x32663a38b60992f 0x4f24afc04312bd 0x9d415b40ad815a) (w 0x65c05a8b889937 0x3be07780809713 0x327651686090e89 0xb0417f4c9f8752))))))) (q (q (q (q (q (q (w 0x196e164865a85ff 0x2ebc02f822d0099 0x168422f85fe845b 0x1f2c3a38a6a975f) (w 0x328e07d80809943 0x2fa6265818d17d1 0x28e414681b916a9 0xca421f815f0b4a)) (q (w 0x2f745b7896b0656 0x26d41a582c1137e 0x1ecc49d87b50df6 0x2af2146c7bf0cda) (w 0x19ec34186bf15a6 0xe9c1f545a59472 0xaac1ba4b5588c2 0xf442594ca586a2))) (q (q (w 0x32a60a58340994f 0x1d8c496851509d1 0x5ac1368661128a 0x28c42f1854910ae) (w 0x13a62968a450b4e 0x28da655c177035d 0x65c6444cad8a56 0x32be00c81029913)) (q (w 0x21c0458cb187be 0x26162b989849967 0x1bc27a814509a1 0x96a65ac05f083e) (w 0x10a265bc01b0846 0x190265cc45b0722 0x1ec258fc05f163e 0x5c4c083150162)))) (q (q (q (w 0x14140374cbb85b2 0x263265ec05f0a02 0x2c4080486790ce 0x322265fc4b7131b) (w 0x545964cc182ea 0x20042cc4b2d80be 0x28fc5ee4cc380be 0xa1c14282f2947f)) (q (w 0xa0c0c08364998b 0x2ed602f8bb4998f 0x1862664c6511399 0x114c252428d851a) (w 0x545954ccb88a2 0xa141784b2b80be 0x17c0058643199b 0x308e2968c22999f))) (q (q (w 0x334606a817b0941 0x17c27d84f700dd 0x4c020856499a7 0x17c4d18011002a) (w 0x335e288890699ab 0x33662b583d30ac9 0x7be23e847f03dd 0xd0419d81990e81)) (q (w 0x1fe602f87f88e83 0x2022400c05f1001 0x17c037480980be 0x13e02f804e80df) (w 0x208a026c05f0099 0x17c499482380be 0x253e02f894e9267 0x25d24b4c05f12d1))))) (q (q (q (q (w 0x17c00a497580be 0x4602f8010802b 0x20ea009c05f0025 0x17c4ce483b80be) (w 0x20fe02f883e933b 0x259a4e8c05f13a1 0x17c4eb496780be 0x276e02f89da93af)) (q (w 0x2a50ec05f1439 0x17c5a2400b80be 0x2f5602f8bd4968b 0x2e2a4a4c05f1291) (w 0x17c5754b8b80be 0x17e02f85d095d7 0x78e16181e305ed 0x2d122e8c2711859))) (q (q (w 0x2a0c1784b458c9e 0xd740374a8385d6 0x17e4290435f86be 0x94e12980128bf3) (w 0x2e62616c60b0651 0x1454341892d188a 0x177c3da89b516de 0x17444a28af8988b)) (q (w 0xddc1ba84e109c6 0x336e1a589bf17ba 0x191432085cb0015 0x337e0ec82ea99bb) (w 0x23d2670c5a311ed 0x339647c8ce38bba 0xb241a7834d127d 0x339e197832d058e)))) (q (q (q (w 0x190c320850b0015 0xc44166894899d3 0xc6618c862a99d7 0x133c0a5841f00dd) (w 0x17cc1444ced89a2 0x173c14445fb8bf6 0x55c21285fb0576 0xaee045808900de)) (q (w 0xc2a677c4dd0995 0x3441764cf18402 0x33d623c8bde99e7 0x1a0a5becbe516f9) (w 0xacc3014cf78bc6 0x26de4db89be99f3 0x285a67dccbd0941 0x26b250bc55f040e))) (q (q (w 0x273c08a49ad8086 0x77a4e7c0430c42 0x252e4a580d900d2 0x33f629d85390079) (w 0x5e40c084770a3d 0x320267fc36500d6 0x12f2680c2cd0622 0x12f2681c20713a2)) (q (w 0x335666a8c750aae 0x5400880130f45 0xf7400880408f47 0x6844a34d0587b6) (w 0xb341888a889a0f 0x342e21385969a13 0x2c62686c0fd0979 0xa9c1114b198346)))))) (q (q (q (q (q (w 0xa5c3024d0f84ce 0x25ec07e8cfc9a23 0x344e1ed856699fb 0x248a68ac3db0081) (w 0xcaa491c573079e 0x77417946eb8dd6 0xb4c1688d149a2f 0x346e30882ee9a33)) (q (w 0x149268ec4b31169 0x76464b4d1f88ea 0x124423d88f2992f 0xb3c6054d2194d6) (w 0xd842e686429817 0xfac39786e68b9b 0x23fa691c3c308f2 0xdc2692c90f09ba))) (q (q (w 0x2ed46544d27853a 0x16642e1894f1953 0x114c2cb4d29859e 0x2e1c655851e9a57) (w 0xd02696c4ef08ea 0x2cba0bec14b02fa 0x2e6c3ab4d2f886e 0x15862b085dd0bb2)) (q (w 0x15ec30981c50575 0xccc0a586490ca6 0xb6c00b84d1066e 0xff428e4d31882e) (w 0x23e452088f69a67 0x34de29689929a6b 0xbac178831d01b1 0x34ee329851c9a73)))) (q (q (q (w 0x147269ec53b0c25 0x105c22b83b71a62 0x237a698c01b099e 0x133a69fc90b0786) (w 0x2c9c4894d41944a 0x2c9c4378992964f 0x15e428e82bb03a2 0x109422b83b70ad6)) (q (w 0x5c1cc84cf082e 0x19240a583370036 0xaee69884d10666 0xedc20bc445099d) (w 0x34c400d82bb0aea 0xfd61fa84b28577 0x34c646384791189 0x350e476847911f1))) (q (q (w 0x233a6a2c17102a9 0x22c1b74d478bba 0xaee15d8d498112 0x243a6a5c29b0b31) (w 0x24626a6c9150bc2 0x353e41389150b46 0xa74128c251039d 0x14fc6a54d5185b6)) (q (w 0x35560cc84d09aa7 0x355e15d8817099d 0x355a6acc1db0511 0xaec6aa80131aa6) (w 0x1ac03683648577 0xff422583ba9aa7 0x356e2ee89169aaf 0x24626aec8270c69))))) (q (q (q (q (w 0x2f724aac91512aa 0x2e044ae8d310f9a 0x2cc6a24d5f8a8e 0x3586008801c9a8b) (w 0x40a6b1c31d05d9 0xe2c1ef4d65816a 0x13446a28b869acf 0x35ae6a08d551ad3)) (q (w 0x1026b6c5d912e5 0x12cc64380fd07ae 0x2a7c26743d7896e 0x35c616682ee9adf) (w 0x133c40b838d0109 0xaec6b9c4d102a6 0x1dd43ef4d6b9ad6 0x22d456088a08fbf))) (q (q (w 0x2a161698a849583 0x12826adcd5b1219 0x35044928083019e 0x12826bac2bb1ad6) (w 0x35541b74d779a8a 0x17ec00e4d759aea 0x2e9c2a585b103a2 0x15d45958b1b1322)) (q (w 0x14dc63b85dd003a 0x192463f85990a52 0x2141278333153e 0x33b426884cf0106) (w 0xaec1cc8c3b12c2 0x35046aa8d751ad6 0x17ee5da82f08577 0x2e9e0ba819902a9)))) (q (q (q (w 0x274c4da863312a9 0x23f44fc891a92ab 0x2e9c26b4d6b91e2 0xaec5128a1b0032) (w 0x23bc53588fa974f 0x257433587bb0c2e 0x353c4aa4d758ef6 0x159c4374955934a)) (q (w 0x26444154d798a52 0x12ec64484d69323 0xaec2778ba69af7 0x20416c80b8974f) (w 0x35c26bec19b0332 0x34c44d44d7f8626 0x3944424d81918a 0x361617c8d83918e))) (q (q (w 0xbc26c3c3111ae1 0x20ca6c4c17f0302 0x23f26c5c2d105a6 0x1ba6c6c8f108f2) (w 0x93c2cc4d8f89ea 0x364e50d82ba9b23 0x364a2fdc2cf0bf5 0x20ca15dc2bb09de)) (q (w 0x364e30982dd05b6 0x526cac579076d 0x93c2ce4d9788ba 0x244c52089169b33) (w 0x34d66ba8d3513f2 0x34d44768a4111d5 0xa5c1444a419aea 0x13bc1dc4d358536)))))))) (q (q (q (q (q (q (q (w 0xe3c0474d75889e 0x244215dcba70576 0x2e9e485838f8bc2 0x2e9c2ee85d91211) (w 0x18dc5188972974f 0x367604488169b37 0x286a6cfc4cf1ad2 0x113c2674da189f2)) (q (w 0x34b26d1ca9f076e 0x34b603f84cf1b3a 0x28926cec34b14ed 0x35d46cfc4cf1b3e) (w 0x1ee45fc812c9b4b 0x36846cf4bf98262 0x369e58080809b3f 0x13446b48c790166))) (q (q (w 0x2a7c3d285829b53 0xed46d484a08f4b 0x36966d287a51a82 0x5140a78da700dd) (w 0x369420b8d949b4f 0x94c2cc44179aea 0xbc26d2c53f1b2b 0xb4469e4da984f2)) (q (w 0x36b623c8b809b57 0xbaa6d7c5dd1179 0x194c6994db183ba 0x36d60a780809b67) (w 0x307a0fbc1f7039d 0x307e0088c770026 0x105c6ba8db31b45 0x36ce19287b0882f)))) (q (q (q (w 0xf26cfcd9f082d 0x107c0054db78162 0x36846cf8649099e 0x210c3e14417882e) (w 0xb0438847c398ea 0x31d616088be9087 0x367e50881691351 0x13426d0c425099d)) (q (w 0xc441754da79b4e 0x2d401e4db9859a 0x36ee6558520816b 0xc326dec0bb05e1) (w 0xdf26dfc9a3190e 0x3d46434dc182ca 0x26de4db86169b87 0xbc4175832101b1))) (q (q (w 0x184c0e287b09b8b 0x71616683151ae2 0x205c6e3c0891a89 0x35026e4c4cf09a2) (w 0x20c60f4d419436 0x37246d38da1103e 0x2e1c0678d75076a 0x37266ba8d6f1a82)) (q (w 0x35d46e485751add 0x81c1834dc9882e 0x3736376882a9b97 0x35d46e4856f1add) (w 0x177448c4417882e 0x307a6e7c90f1b93 0x374604180850102 0x134a128c2510025))))) (q (q (q (q (w 0x17844754dd382a2 0x178447b4dd591d2 0x17944a34dd791ea 0x296e52d882e9bb3) (w 0x35726edc1d10a9d 0x92c6b94ddd936a 0x2ed4037833b049e 0x128406b82cf076a)) (q (w 0x36fe1888dbe9bbf 0x105c6a08ddf1b45 0x2aac2fd4ddf8576 0x113c24d8cd3176a) (w 0xaec1678d411bbe 0x176448c4aab882e 0x377e12581ce9a83 0x14ec12882030025))) (q (q (w 0x15b43d24de185b6 0x178445347a58ad6 0xb6c5544de3914a 0x37965da833a9553) (w 0x379e31b843f0c69 0x24522fcc5f90a3d 0x21bc2a34de98a5a 0x2aac1c684ce9bd7)) (q (w 0x366a6f6c4ef1557 0x2da44584def936a 0x37c6461889d11b6 0xeea6f9c2790b39) (w 0x15bc1dd4df58aea 0xb3c13b8de49bef 0x7741774de58bf6 0x17f41588d969bf3)))) (q (q (q (w 0x365e236845c8bfb 0x37ee48989f911d5 0x17f46cb8ac70029 0x22ca2fec4d702a2) (w 0x3712563c89f03d6 0x23da6cbcbb5059e 0x26dc6c04dfb9bf6 0x8342fe4d819ad6)) (q (w 0x356a2fec01b0af2 0xe6442985fd12aa 0xeec5ab84d90576 0x13d40378d9910de) (w 0x37b44318a250772 0x2c9a15dcaab089e 0xaec6bd85971b02 0x218c5ab84d90732))) (q (q (w 0x113c6f684f5144a 0x165c5d342bb9556 0xaec6fa8863144a 0xaee6f68aab089e) (w 0xee647489f911e9 0xaee55584f30575 0x353c3198dcd0f95 0x13d40378d991bf6)) (q (w 0xeec2b584b31ad6 0x13641cc8a2510c6 0x2aac2278b570576 0x15ac52045fd9bda) (w 0x136427783990776 0x135c0ba8c89097a 0x218e2278b57071a 0x13bc6ab86530a49)))))) (q (q (q (q (q (w 0x5540c888630f4a 0x641c684d702ea 0xaec55585fd082e 0x37da20bcaab09e6) (w 0x105c555844f09de 0xa6c12d44178576 0x12722fec9c70682 0x13c46c747a589de)) (q (w 0x25566a58ab090c7 0x218a555c0111655 0x2ac60a989611752 0x322626c840b099d) (w 0x133c0a5841b00dd 0xf341cb441b89a2 0x35ee66984a49aaf 0x4a613c2dd184d))) (q (q (w 0x13426c0c36906ce 0x164c26a4d8f99a6 0x13bc03f44d58682 0x37b60d189469b33) (w 0xfb41f7843508c9 0x63c0c481169beb 0x1bf45a083289bf7 0x198c39f8df49bfb)) (q (w 0x37fe0a484d09beb 0x37f26bdc0d71af5 0x3441794dfd8b42 0x380e078803c9c03) (w 0x381627384e51471 0x127a703c0cf0949 0x105c0d784010242 0x17e42f9819102de)))) (q (q (q (w 0x26ac23a84ef1636 0x3826431851c8243 0x6ba705c4ef1635 0x1272706c19102de) (w 0x26d46274d2d9a5a 0xd2c1204c4f93a6 0x1cdc525858f0bc6 0x5ac33f805d0db6)) (q (w 0x291413681d30876 0x1e2c611882f1462 0x1ffc43689d3136a 0x193c66e482f8b4e) (w 0x20bc4878e0f89e6 0x21bc25f86170f6a 0x1a32417c5e1114a 0x155417e84af031e))) (q (q (w 0x29408944af83d6 0xd2c57382cb1122 0x6240c7871106ee 0x251451c892d15da) (w 0x200c41e88710cc2 0xb2e45d89b51412 0x38461d585bb0a8d 0x1c0f283c70aa9)) (q (w 0x145c47b82cb1c27 0x2514392892d095e 0x21c425f8a0900ba 0x2cf44da8803107a) (w 0x1ef435187b31276 0x1e142f287bf0cda 0x274c4758e110f76 0x139c5f086368597))))) (q (q (q (q (w 0x145c49689451c2b 0xb2e1f382ca9c2f 0x7ac2aa8a8705f9 0x1ecc49d87bb0f0a) (w 0xb2c2778d2c9c33 0x185c3da8915114e 0x34b62e887a88597 0x21bc2c18e0f0595)) (q (w 0x319a165c82f1212 0x29f415d482f84ee 0x8646fd4a7d8732 0x30f61538c3c98cf) (w 0x294270dc41f08a9 0x385c3464a5189e6 0xe401b85549c3b 0x16ec5f58c849c3f))) (q (q (w 0x2aa25f5c9b513a6 0x3f401e8a1d06ce 0x12dc1e883cd118a 0xddc25983450696) (w 0x38640c281891166 0x19b425f84a90d1a 0x1eec3c28e1f0f7e 0x311c31b4a1d90c2)) (q (w 0x19b43da89b506a6 0x24b44a28e218f7e 0x387c50e88e50a2e 0x14ac43087bb0f0a) (w 0x17944e98b3d13ca 0x115250ec7b517d6 0x388e2e1841f09e2 0x8542a486310925)))) (q (q (q (w 0x29400283c70aaa 0x384c57687110d1e 0x251451c834b0e42 0xf9c504837b06ee) (w 0x387c4f289b51336 0x384e4e98b3d0a56 0x384a712c24f00dd 0x1ecc49d84bf095e)) (q (w 0x1e1470f87bf0cda 0x6243da852b0f76 0x266c25f8e171c3a 0x14ac70f89e5136a) (w 0x1e142f289d3167a 0x12be3da8beb0f76 0x384e04a809306f5 0xdea257c4af1439))) (q (q (w 0xef40c4855518ce 0x2b9c259868d112e 0x287670f84bf0952 0x35ac633c43f0a8d) (w 0x34b26b5c8f10756 0x1efc33687b513a6 0x145c5f189469a5b 0x35ae47888fd1ad6)) (q (w 0x35ac50e8e191181 0x1ef4351899b1a5a 0x274c4f287bf0cda 0x1eec3c28e1f0f6a) (w 0x384c25785e50a56 0x160c16587bf0cda 0x369441944af8c2e 0xf441e68a1d81fa))))))) (q (q (q (q (q (q (w 0x1eb2696c4b3096e 0x17cc70447ad8a7a 0x3fc69685c51ad7 0xdea70cc475096e) (w 0x38a61578e278312 0x19fc4a286e3125a 0x2fac4da8a090fba 0x17943df866d0f6a)) (q (w 0x1f8c2f48e2b8c32 0x22b444f8851103a 0x13941dc44af895e 0x33d21dcc8e90756) (w 0x43c0868a1115be 0x69414982210fc7 0x1acc39082a306f6 0x11e41dc89451c2e))) (q (q (w 0x20e443688f50a2e 0x1eec368899b0ffe 0x23a450487bf0cda 0xee63da89b50fba) (w 0x182c56fce111289 0x1a342f38bed0f2a 0x1ecc49d87b513a6 0x182c56f87688f2b)) (q (w 0x1e5403b8abd0a32 0xee42548e191172 0x17a425f8a090fba 0x20e4436858707ce) (w 0x26d44e988e90ffe 0xee63d9893b0f6a 0x1da62e184171c45 0x229448783b90c2d)))) (q (q (q (w 0xee61658583095e 0x251436f82af148d 0x12be2f2892d0d06 0xee61658a510771) (w 0xcf419d814b1c49 0x2dc23cacbb5059e 0x2c3244a5189ce 0x2cb60088b2c95bf)) (q (w 0x102238c4710ed1 0x6bc6d2849f0196 0x5bc0c884170242 0x17e46d08c3b0be6) (w 0x48627789ab1636 0x88a24fc4170f49 0x35ec0374769808e 0x38b624f83b896e3))) (q (q (w 0x334c2938177170d 0x17142f985f5129e 0x5de16583b91c5a 0xb2e29e84271aad) (w 0x33b21dcc24d1ab1 0x13345ed452799a6 0x250c61383410eda 0x2caa2f9c863049e)) (q (w 0x95c180834102a2 0x133c3b684250a7e 0xb3c2f989611876 0xe8c35745f3976a) (w 0xb1c2098659176e 0x24b433787130592 0x386447d851708f2 0x1bc47088b69117e))))) (q (q (q (q (w 0x1f2c3e285e50dda 0x211440584bf0c6e 0xd2c2c3852b10f2 0x324c19546af91a2) (w 0x1b6c496818d065a 0x1bec59e867f128a 0x24a43ee494393a6 0x386445f4929967a)) (q (w 0x1bbc28b8b6911f6 0x202c2f28943125a 0xd2c2c38879108a 0x139c4a1c4e5128a) (w 0x202c2f988d10d5e 0x246c477892910f2 0xd9c555447188e2 0x11c445545f386d2))) (q (q (w 0x1e940bb890d0b06 0xb745584471882e 0x14fc16d899c9563 0x2cae0618112933b) (w 0x383c0bb8471164d 0x324e4318cec88e3 0x218c1678bb509a9 0x17144a785c30296)) (q (w 0x13560bb8b2708e2 0x202c49489430d5d 0x246c47788d110f2 0x253c0ac88ab0242) (w 0x1354238890d0b06 0x383c0bb8b2702ee 0x93c0ee82888243 0xfc3a5837082ef)))) (q (q (q (w 0x95c14d8d55007a 0x52c61d89610682 0x2ed40bb806f10c6 0x5da01fc2cf0f2a) (w 0x2f520bbc357056a 0xfe01f8229045e 0xfc114c4731c45 0x1ba01fc121082e)) (q (w 0x23c2117c2cf1952 0x11c648788e3195a 0x168431984d919d9 0x1ed44e989b508e2) (w 0x16842e285270c2e 0xfe0908579007e 0xbc226ac9bf0e71 0x230a2c1c2d30166))) (q (q (w 0x2e5470e46af937e 0x266c31985bb0752 0x1ed44e989e50e5a 0x1e142958e1f0bca) (w 0x2312357c6af0f76 0x232a357c6af137e 0x1abc30b4943937e 0x44357c1851286)) (q (w 0x13542c184d7084a 0x29d4144824d0492 0x77415a825d097e 0x160e0c6868c89ab) (w 0x183c0da85e5065e 0x26a43da860d0df6 0xea4534861713f2 0x238c47888d30a56)))))) (q (q (q (q (q (w 0x203c424887d121e 0x305c35780149953 0x1354144853d0492 0x32a40ee82b514ea) (w 0x84c2bc803f04ba 0x13644d384bf0242 0x1c1404e8e2a89ab 0x84c3ab87970062)) (q (w 0x89c1b5829e8d5f 0x9242cc8d1b1b0e 0x3684059814f0022 0x53e0ee82b509a2) (w 0x17a40a78b010d5d 0x135401f81211876 0x53c58087708493 0x48426a82491876))) (q (q (w 0x369c6bb4249807e 0x1b427789ab1876 0x92601f824909ab 0x75c0d88dff0e71) (w 0x3214137867f0d82 0xea42958beb1326 0x23143f588591196 0x5643da89d31186)) (q (w 0x1c1404e867e8d5f 0x6f41218da50db6 0x16ec196832b0522 0x4cc5ee834b0fba) (w 0x133c6d084d1196a 0x1ed437d89b50b0e 0x6f60ac88631876 0x305c6d281a90bf1)))) (q (q (q (w 0x6f403741a98a7e 0x1abc6ff84170452 0x8a4431806f1876 0x6f620b85790426) (w 0x318a357c53d1a15 0x6f4090477183a2 0x6f630b8249007e 0x133c20f8c790949)) (q (w 0x1e4a53accd31b1e 0x32a4037843f02b2 0x161c2f484bf0452 0x29a4137887d101e) (w 0x23c4471890f0a56 0x19f40ae8b20982f 0x6d42f2832f0652 0x2c86306847f0c1e))) (q (q (w 0x1ed44e98c1708e1 0x84c53a81bd0c2e 0x105c01f81210af2 0x17d46b5403f8492) (w 0xfe01f81bd8b8a 0x200c4848e2b11d5 0x26d45188871107a 0x13644b08d388493)) (q (w 0x77430b87b50492 0x1a410982cf06ae 0xb1c19444719a9a 0x1b5c35f826103ae) (w 0x28e433d85e512ee 0x200c48488dd119a 0x1bec2d3863110e2 0x139c3da89d31c22))))) (q (q (q (q (w 0x236c2f088dc94eb 0x29d4631ca37182f 0x375453ac7b513a6 0x21bc10987b51bde) (w 0x353412e86171953 0x1d82238c5e908e2 0x1afc0eb81b10836 0x29a451b826f0cf6)) (q (w 0x2584438880311ba 0x1ed44e98e1110c6 0x28dc2f088da995b 0x9242738cad0b4e) (w 0x35346ea87b513a6 0x15e410985e90c2e 0x92601f886f0242 0x29a451b826f1951))) (q (q (w 0x274c6ea886f11ba 0x9b453a4ca98f6a 0x32a46118a451462 0x274c6ea886f0426) (w 0x185c6a687b5136a 0x4842bc84710492 0x63c0164249807e 0x24244488beb095e)) (q (w 0x1ed4438883d1006 0x1efc33687bd0d46 0x28c4644858e805b 0x35411e802d0b4e) (w 0x7742fd82890176 0x1e2c4da821306ae 0xa26036825d0f6a 0x21b441c84e911b5)))) (q (q (q (w 0x122c2d38a0d0bc2 0xa22238c9b513a6 0xb2144c5e9056a 0x129405d80d50fba) (w 0x334c3da89b50426 0x1ed42f484710512 0x129405d802c8513 0xb61098d9909de)) (q (w 0x12be12e87b508e2 0x233459c85e90059 0x15e423887b5136a 0x29f42bc82890f6a) (w 0x12ba016c7b513a6 0x112426742898bd2 0x18cc26c82890baa 0x26d453e802d0b42))) (q (q (w 0x21bc2bc87b513a6 0x92401f81210c2e 0x1db2016c03f1a9a 0x8a403781a91bfe) (w 0x5de2e28176807f 0x1db20d4c1211926 0x18c61d814f1602 0x634590406391a2)) (q (w 0x183c23e81b519ce 0x139c1638b9e829f 0x25dc0a784910dca 0x1bb43a386f910ae) (w 0x12fc03187cb0f8a 0x21e4422880b0426 0x23bc1d4890d0a56 0x2344090857911c2)))))))))) (q (q (q (q (w 0xb40d4891b04ba 0x105c431803e80c7 0x6f401680630d5e 0x18e0bb8526807f) (w 0xfc03185c509a9 0x107c5b840638242 0x334c61d84cf1b46 0xfc090857900c6)) (q (w 0x8a2016c02d164e 0x18201fc5c3082e 0xfba031c8570c12 0x25c04888650786) (w 0x53e16b8c5c8243 0x6a6049809506f9 0x1ed2016ce0f0059 0x5c06c41bd9406))) (q (q (w 0x9264a78ad68453 0xd02144c29b0679 0xb6c6ef447185b6 0xaee66282ba895f) (w 0x7741278c271a71 0x13d42788863176a 0x354455444d5859e 0xd5c0ee8c1f0a7e)) (q (w 0x33b46d08dd10322 0x13544b0852109a2 0x177447c44d58596 0x13c4237851c89d3) (w 0x106c4b08dd08a4f 0x1db60ee81d910c6 0x36f226ac4d5174d 0x218c5328bb503ba)))) (q (q (q (w 0x280e16784d909e2 0x95c69c817d05e1 0xb3c61d8dd103b2 0x34ea0becba712c2) (w 0x280c0be8bb508de 0x266c59884d509d2 0x185c3da89d314fa 0x356c2bf857d0ca6)) (q (w 0x362a0bec52b005a 0x2e2426844d5954a 0x148428e83f7096a 0x136470b84e9096b) (w 0x21d44678b39137e 0x37242ee8beb0bca 0x26d43c289e51c3e 0x1ed43dd89d31336))) (q (w 0x15f459886170a56 0x5f401686531ab6 0x52c5da8d3882fb 0xb3c3b684d10a4e) (w 0x4e992c2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048942596),(5,16980213949),(6,162738928459817),(7,1062978720179380399),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,7932955736791659724959),(20,484580037162635844347011856612615077806084),(21,188186834760201105790816354310),(22,1117025214377279707),(23,8892371085556134215816),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,1085496718450712781),(32,109414427410578),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(46,15089778950057228369924),(47,586854609913056630286121779363),(48,12544348966810664149065),(49,13135613073079688339529),(50,1058473471284658342),(51,9335119983614356635794),(55,13691617436),(60,1823983139865886726),(61,68727597834285),(62,175929444081696),(63,14765695129),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,16107577515),(71,1851579),(76,163425616602532670644250787844),(77,10920981438528873594905),(78,106663500726277),(79,3615953696698321485849),(86,10404224894390134603803),(87,129660319644891343849947155),(90,106663500800151),(91,1616822506151526422),(98,1243008891927830546),(99,1243039678521843730),(108,954848893111279762),(113,16980582632),(117,133711427996659381383836336134),(118,10256777031044749778962),(119,873787398823288983),(128,819742003801809042),(129,963857191877664914),(130,963870386419851410),(133,1085494518957400233),(144,1477298332434505745),(155,99135717629538678218235929),(159,777511577262185825677240156188),(167,855785096552456355),(182,117658147291287),(187,1085496715363328169),(190,76171477270247369657188455),(197,1270064574820999191),(210,1297054836638056472),(212,21475328017),(215,88521290514584),(222,1697907642758365204),(223,128451984121095870547787811),(226,136901479956628),(228,855787295844130979),(230,1058470721700061338),(235,1315075283132653602),(239,94569275629730),(241,170427993628707),(244,9187325323305381281940),(247,255041340828862383156963180548),(248,10846928735012546469922),(249,10847144907794660253730),(250,10847144912193109418018),(251,68310876637340193592213667),(260,819750800968704162),(261,1035923583082487970),(262,1035927981128999074),(263,1035927981531660455),(264,1035927981531652258),(270,1333099027826548774),(276,954852741670437013),(278,338961285152716275350657272241308573245592),(279,986400481130938538),(287,1914088669464338473),(292,8892389100502855819420),(296,559611164336586053228418064542),(297,1058459173606678686),(300,102266259726501),(304,1342130966160039973),(306,14020939695025690132525),(307,21475205157),(308,959364588507529369),(313,732949363068065809792615391240),(324,6936818042713390014618),(326,37783396483962196598063108),(338,279797420276984662688115245060),(343,11216124826914795126824),(347,97318457409704),(348,131953275027628),(349,70428415481222688459301012),(350,131953275011240),(357,8670956121172873871555),(367,5192893576766296567811674495852552),(381,11437373169107428753427),(383,1396148323769171990),(384,1062978719843836079),(396,136904768413865),(415,995399983804268701),(431,139101912670395),(437,12819316918),(438,14429970591),(451,1878046129221296178),(452,128451984265228652957433923),(455,131957099724903),(461,115708633899865784369771796588578694283268),(463,15533203472176424345622),(470,11953868503918762827842),(475,112163609419970),(476,8707921652069246017699),(477,116561924391109),(483,1468220762355195970),(484,1468229558448218178),(485,1468229559387742274),(491,968374536876867742),(495,963883583378350274),(496,1035941177416278210),(497,1035945575865450695),(498,130307363242181),(506,128107534688453),(514,8560244123836442230920),(523,129758010237125),(525,990912327632511148),(544,128452353245149422426865732),(561,184723389907016),(562,184725470322764),(568,846779545692692634),(571,1080978823360118984),(577,1540278906216013846),(578,14647124667723489001476),(580,14757800630218742456355),(591,129758010237141),(599,8338770589565932830883),(602,77379849628986944807051450),(618,14430052531),(628,5192891139275036792700937774260393),(665,1878059875398467634),(666,99135717566478937183559705),(688,106663500726385),(689,1044962120432017571),(705,3320801268126252662790),(708,208915598770221),(710,10994705349585723023394),(722,3969954613419552425300998229480479485176365060),(742,140754468872365),(743,138554573168874),(744,21475729453),(761,9150512907099087233144),(764,132506789314720),(765,112162736734356),(766,70729097265498519908925594),(775,210474893512765293103008497668),(796,1711436585461579836),(797,3449161),(805,1139543212715376828),(810,14351864145614343290884),(811,3984938119419493122068),(812,14499438098204019703812),(813,973046563097892129530435387396),(814,14647012050793696116740),(815,14794586003383372529668),(816,14794631044877875544068),(817,1841997538375368710),(818,544986138151632969),(819,3449209),(820,3615976216347537907748),(821,3514709),(822,3547457),(823,227055728476210),(826,3252489),(827,124808261599429),(828,188180185373013794954013704196),(829,14610163604140780027908),(830,1805968741356404742),(831,14942204997467551956996),(832,129660688624812113319378964),(833,1751925545827958790),(834,1765467680791461894),(835,1783450743219552262),(836,14905230450025941975058),(837,14646976032994008252434),(838,3320801268126453989382),(839,14351828127814655426578),(841,3252501),(843,3186967),(844,6287759919443349746060636824141830),(847,3449113),(849,3514649),(850,2793753),(851,3186971),(852,3219739),(854,129660910084843282132140099),(855,129758144454851),(859,3350817),(860,126034132625999394608021571),(862,3219749),(863,3252517),(865,3186983),(867,3252519),(871,3449129),(872,3481897),(874,3547433),(875,3186987),(876,3219755),(878,233103042428978),(882,231453774987314),(883,235302065684530),(884,3514711),(885,1715904447336824858),(886,3449189),(888,3449143),(890,6308463238333056468459217620246550),(891,3547447),(892,3383611),(893,3416379),(895,3383643),(896,3219773),(897,307032101584110996091390001156),(898,106663500726289),(902,3984938119419493163028),(903,3416411),(904,229254751731762),(905,3219787),(906,3219805),(907,3219821),(908,7220805239338911239824910135296004),(909,3252549),(911,3187015),(913,3252551),(917,1657386792527724585),(918,3481929),(919,3514697),(921,3187019),(922,981891382267494490),(924,873800593164091450),(928,66801195160903945496641682),(930,4612194975768520573001),(931,3449173),(933,100616656699542),(935,3383639),(937,3449175),(939,1035934577795940454),(940,31133049957880832020783129),(941,927837191354384408),(942,900826588974825544),(944,1053948976305422442),(947,3187039),(948,89470250856639041773010968),(952,103366441345045),(954,18790686725),(955,1603343596327903268),(956,127558852821031),(959,66527366266918),(961,3449191),(962,3481959),(965,3416427),(967,927841590474686518),(969,2515296122368746694291070814126084),(970,1058466322647072955),(971,954869784503271508),(972,33853834118345696089341958),(976,3481969),(977,963883581633183830),(978,14698586308),(979,127558852731075),(980,1603340847884378153),(981,129207784521901),(982,1058466322244468931),(983,136904701452472),(984,828760199246659732),(987,120960574922953),(988,117110337765523),(992,9298240006267967471818),(993,69823804938916539466498194),(995,68727060521001),(996,15385147558010427162674),(1001,9298240006267094999235),(1002,968378385838825619),(1003,981897982089142466),(1004,1044962122310951075),(1005,14765695133),(1006,25502392365),(1007,18791727109),(1008,16980287645),(1009,54168495252363428960061456872502403081),(1010,13135613063733839470612),(1012,66528037658692),(1014,130305551278274),(1016,831994842449396930543895257113),(1018,970644126849359521332597170201),(1020,1139541013624758459),(1022,1080993118420090992),(1024,139104127639708),(1026,8043600154838470156311),(1028,1058470169930973340),(1030,101561870416186148748034056),(1032,846777896559509652),(1033,31133455808773400576704534),(1034,127558852591811),(1035,128656686538949),(1037,15772180658),(1039,1925283),(1041,130305752391836),(1043,131957099831405),(1045,195720318378052),(1047,11476992165),(1049,118210520432786),(1051,1085494518957547718),(1053,1085496717980811420),(1055,8892389113697800577180),(1057,1878054926186668087),(1059,10920801280799883427865),(1061,1053942376752324662),(1063,11438021781471946563639),(1065,15168135351),(1067,1603350193397932105),(1069,3984938122718229372978),(1071,990912328102273171),(1073,14832853164),(1075,3800335546501367627784),(1077,981897980142665818),(1079,15705358435),(1081,25568968736),(1083,1531274456948449353),(1085,11807213269707332485144),(1087,1711436585126027349),(1166,14295793817),(1167,828760199313776788),(1168,14295793811),(1169,8523301092793580413097),(1170,129758144274627),(1171,66527030820914),(1172,68726389317673),(1173,162730741145638),(1174,1765436344710070278),(1175,163421989087109479419942584324),(1176,15503909065),(1177,139104396091548),(1178,1517738365204692998),(1179,3375225),(1180,2547833),(1181,3383607),(1182,3088695),(1183,1541626551262151142884897198227460),(1184,113262516822174),(1185,14020561426196525269084),(1186,14499483139698522718212),(1187,188180790241751971889674240004),(1188,1067465274222330020),(1189,524942193812501093547907391634),(1190,1477227412391010374),(1191,132507057873052),(1192,3615971712746970824724),(1193,1878051627853299732),(1194,71335294344894647226482863),(1195,15772475570),(1196,1396172513025081385),(1197,1396163716932059161),(1198,3481957),(1199,12581008259530182959129),(1200,120960977428627),(1201,2941239),(1202,3088741),(1203,140754468700379),(1204,16980353196),(1205,170428262178854),(1206,3984960641266122113097),(1207,129206173786275),(1208,1769969080590188548),(1209,1053944575775555645),(1210,139103053717676),(1211,1603335349118509092),(1212,3383655),(1213,127008023060630),(1214,16712081640),(1215,16712081639),(1216,136901479940246),(1217,186923084324869),(1218,8523413693780588830886),(1219,3473529),(1220,2433145),(1221,2695465),(1222,819742003801809045),(1223,3088753),(1224,66527702114372),(1225,66527030706212),(1226,1878054926387961875),(1227,14429634631),(1228,16712007849),(1229,3416405),(1230,129205368479907),(1231,2924885),(1232,66527702040612),(1233,113261375971486),(1234,3407993),(1235,3121273),(1236,544986138151632964),(1237,14698586266),(1238,4464440851153048338457),(1239,127005875314838),(1240,16711999657),(1241,208915598811195),(1242,3416445),(1243,68727597662267),(1244,68727597662268),(1245,127008023011478),(1246,120960574922947),(1247,208915598639163),(1248,136901949841558),(1249,186922815889413),(1250,17181909175),(1251,104466222637210),(1252,16711753897),(1253,3088705),(1254,140754200436937),(1255,4464440851152175808532),(1256,69823399079013472785457310),(1257,3416421),(1258,140754200436967),(1259,140754468937941),(1260,1085494518957662409),(1261,1153060608599883932),(1262,1044962122311065769),(1263,1603418372716699653),(1264,196819494158374),(1265,3121493),(1267,29621818896386251586568212),(1268,1761303),(1269,2941285),(1270,16712007863),(1271,12766061180315008385050),(1272,68727597834332),(1273,1035941177416278213),(1274,23892639749),(1275,8707921653169563066538),(1276,544986138285875268),(1277,16712007833),(1278,17181909145),(1279,175929444237353),(1280,186931338715141),(1282,129208187412678),(1283,127558851780647),(1284,208915598581789),(1285,128651249950725),(1286,23891640325),(1287,118211393167510),(1288,544982289659494420),(1289,116556353429509),(1290,70124486727690471777525896),(1291,8560329705973458854046),(1292,10330505466592283009044),(1293,121510263562434),(1294,584378730867629649099656249495),(1295,1044962122311327951),(1296,127558852403363),(1297,70126220762173494508462216),(1298,14228742341),(1299,596758434119163686108693807280),(1300,68727597793372),(1301,196271215050844),(1302,563012082405703748),(1303,544986138151632916),(1305,1342104577746755618),(1306,66527702040644),(1307,1603340847549161545),(1308,14315015698961427202052),(1309,7342970121430263954332955709898786),(1310,12617964804669589348377),(1311,176480005750843),(1312,74962256307222364193259588),(1313,131957302050973),(1314,208915598762044),(1315,21475229725),(1316,195720251088973),(1317,1486237360156401733),(1318,13208332681418425950249),(1319,139104060145757),(1320,1711436583582261277),(1321,1477228511432826888),(1322,1603340847549096009),(1323,1603340297793282121),(1324,208915598811181),(1325,1035896640953155644),(1326,8634062628077853696147),(1327,140754468692156),(1328,1040455772025577635),(1329,544989436820758578),(1330,1531274456680013844),(1331,140754200363177),(1332,544989436686442532),(1333,1531274456680013892),(1334,1531274456545771593),(1335,544986138285875220),(1336,3088727),(1337,1333127614860410888),(1339,1414163272303042586),(1340,9187518998432739565704),(1341,959370087072415891),(1343,66524144779286),(1344,14295400517),(1345,74961259975859206551306404),(1346,117110606168211),(1347,14428987415),(1348,8523251547150365376681),(1349,959367886438342792),(1350,1612345296145539113),(1351,140754200436905),(1352,13208765029733311635497),(1353,1711436585461702748),(1354,1851575),(1355,544986138554310729),(1356,1851539),(1357,103912238424156),(1358,15503909059),(1359,13624737989),(1360,981901272838471763),(1361,1080980467190964308),(1362,14430052547),(1363,104466222637226),(1365,1117005968963780728),(1366,229256563884092),(1367,1053958868621434964),(1368,120409275457683),(1369,1058473471284797641),(1370,1153054011328929968),(1371,207266331369532),(1372,1878060424416108612),(1373,129208120033446),(1374,170427993702447),(1375,71637488735172820901052570),(1376,93700237486280254487330902),(1377,963886874597425235),(1378,68727597793340),(1379,7822239234750920949799),(1380,7416419872882147139732),(1381,8560226109437932544153),(1382,1040455773166624934),(1383,8523251548799699968169),(1384,129208120066218),(1385,881501563540767069599198150660),(1386,175930249535536),(1388,126458065084500),(1389,1531274456545771597),(1390,1333157302144147464),(1391,139104060408012),(1392,140754200355017),(1393,7932955736791659724953),(1394,255035596881620648934135431172),(1395,14429905049),(1396,69516998105931077694767132),(1397,130306960498860),(1398,14351949740946371952644),(1399,10367430497531695800345),(1400,1531273906789957709),(1401,767592345487607828259956736041),(1402,12101424440460393652249),(1403,10920801280799883444249),(1404,1765437994178838534),(1405,1896069325031907378),(1406,6198790603742216781847),(1407,1062978719843721379),(1409,1603340846676647972),(1410,162730875363364),(1411,136355146301539),(1412,162730472669201),(1413,1044962122311000233),(1414,170438731161650),(1415,228712847433778),(1416,102266125508775),(1417,1085494518957334697),(1418,1603338097897578532),(1419,1477227411921223688),(1420,1261054626854281224),(1421,140753663393993),(1422,1153058409308299448),(1423,140754468823260),(1425,129208187412646),(1426,14765694997),(1427,136355147202680),(1428,196271215050812),(1429,10330559504839807803414),(1430,927837192025522216),(1431,230284051237417362433687814148),(1432,131955623256148),(1433,131956832108628),(1434,228712847466551),(1435,229256563753019),(1436,208915598368813),(1437,170428262178838),(1438,1603350193733214249),(1439,777511577262185825678112555031),(1440,129758144512043),(1441,12101964941685715771400),(1442,16980517051),(1443,544992183720534057),(1444,270248416926629930),(1445,1040455772025577647),(1446,13903864545800483934175238),(1447,12101392913613734617113),(1448,15772041379),(1449,15772082339),(1450,1477242805352472646),(1451,128106796474565),(1452,11584821018158222712851),(1453,6653437517734143589997608339578905),(1454,3121463),(1455,10256777031044749778965),(1456,1531274456948449348),(1457,9777116656828877504516),(1458,195717969240100),(1459,120960574906568),(1460,1396172513293557801),(1461,162730875363336),(1462,11807213270257088299032),(1463,1711436585461309485),(1465,12433447803443052937220),(1466,114852565035841493793898500),(1467,188022327492615),(1468,227056332455986),(1469,16980287636),(1470,102770796123215735309279302),(1471,1603343596932210761),(1472,486442641329258546),(1473,1531305792627163204),(1474,117661368910023),(1475,14698586260),(1477,16711622793),(1478,187473309876274),(1479,1657393389933035568),(1480,202318529044497),(1481,121510330073178),(1482,180333329285137),(1483,14765695045),(1484,7870515798429806254981881165643780),(1485,127008827916394),(1486,100065961246871),(1487,188180185631299740482142339076),(1488,136901949841574),(1489,140753394958541),(1490,1441220603456757785),(1491,16108044518),(1492,855786745484386458),(1493,170980635459634),(1494,209464213651524),(1495,1153054011328143441),(1496,1085495067035615368),(1497,14765654049),(1498,13691756731),(1499,2089303612203088261587729672962052),(1500,9187564030580252770440),(1501,238047958712342),(1502,138554371817629),(1503,959370087072415897),(1504,1121513417821536409),(1505,1711436585125978189),(1506,209463542431794),(1507,1724175665335251888982071854546948),(1508,245135098992517561557031370756),(1509,208915598581837),(1510,68726724984880),(1511,29621892683360896285032473),(1512,140754199847065),(1513,1751954682080706564),(1514,112162736898212),(1515,1085495067035598984),(1516,1531274456545771587),(1517,1062978718233223331),(1518,208915598770235),(1519,544983389171138582),(1520,1531271707766530077),(1521,1531399801005580317),(1522,1531271707766693965),(1523,1396146124410314777),(1524,7018411948854286449054533474811925),(1525,229256563843149),(1526,170427993702431),(1527,139104932823228),(1528,120410819035284),(1529,954870333856481429),(1530,119989023854011543407607812),(1531,136904701313193),(1532,529902718903258803286920298632),(1533,69520023853916902279889046),(1534,14647174186978827886626),(1535,8670825501388973662362),(1536,1044962120431952041),(1537,1035932928931324066),(1538,1531292598890307604),(1539,1711436583985127484),(1540,1396163716931960857),(1541,139100771614868),(1542,837769594638147638),(1543,131954214576300),(1544,120960977428639),(1545,1540278907021344790),(1546,139104932954332),(1547,128658297126984),(1548,70126184003807081819349128),(1549,21476286524),(1550,1085497268139327537),(1552,1711436585126027341),(1553,195721459228708),(1554,208915598630941),(1555,986391685037899923),(1556,175925887229977),(1557,1441290983744348269),(1558,1414184712846925866),(1559,1035952722691031239),(1560,1035952723295060168),(1561,7822248247451828027543),(1562,66528037658660),(1563,1315105519970877477),(1564,74962256293718161576476857),(1565,129207382008003),(1566,175930249420841),(1567,1531292598890307652),(1568,158331889221656),(1569,14758836437238692413464),(1570,933444572722413705096765423620),(1571,175928102060061),(1572,1153060609002922204),(1573,126457461932231),(1574,117269973957713831009583108),(1575,1878102211629654123),(1576,11216124833512066236456),(1577,544986138151632973),(1578,229255422951492),(1579,207265190436932),(1580,195720317820963),(1581,959377232891216025),(1583,959370086669648025),(1584,1062978719843836067),(1585,107603032057866365325557845),(1586,139104060407995),(1587,1603335349655412804),(1588,563012083076522025),(1589,1914091971287842857),(1590,4612194975768654815305),(1591,1441220607819079721),(1592,69521056876091378421235864),(1593,118209782268057),(1594,1116992771199557683),(1595,1035941175671111782),(1596,112161730027669),(1597,14429905055),(1598,1080988168939872365),(1599,1135020367473262716),(1600,7010591510958326538409),(1601,4612194979067525242953),(1602,195720318345284),(1603,113261375897751),(1605,1080966173539803194),(1606,1053963822665654466),(1607,229256563884091),(1608,94909384761421342395818010),(1609,129207314636972),(1610,1044962122311065775),(1611,8560329682881567023240),(1612,1896066026765459524),(1613,97318457401512),(1614,4612194975768520499268),(1615,563012082002993225),(1616,1715922041402204228),(1617,968380583385489559),(1618,175930249977901),(1619,14430101705),(1621,88521290481813),(1623,963877533245440151),(1624,64685132308770366667554967),(1625,7896107292886314451095),(1627,7637866384454172639403),(1628,119860459299015),(1629,1121496923804844179),(1630,14832804012),(1631,968373986047230101),(1632,121508518387863),(1633,1139539913508995228),(1634,130304477339796),(1635,1135028614817333413),(1636,16712081609),(1637,130306423758996),(1638,1067456477726613652),(1639,9445872488607147991188),(1640,117108794171545),(1641,121510733455532),(1642,8523364149235073400982),(1643,138553095848023),(1644,1085494517682479270),(1645,940931148534554057687456333828),(1646,140754468872412),(1647,846777896962171043),(1648,1053959968133062742),(1649,126458199416918),(1650,131956832125014),(1652,140754468831445),(1653,1067465274155147428),(1655,104576695492558151838416922),(1656,8523224525002509721750),(1657,846777896962072729),(1658,544983389372465174),(1659,1751959080932605958),(1660,8892393620597372215465),(1661,14295597204),(1662,1040456322922389687),(1663,76171182000728505677463724),(1664,104465886994601),(1665,8523364136590219919510),(1666,8523364145386782736542),(1667,1541577033660542834189602104852484),(1668,127006345191593),(1670,118210789040275),(1671,1441314611499704328),(1672,9445818463005819003055),(1673,1040455773166526630),(1674,1040449724778561682),(1675,846777896626626708),(1676,127008023044275),(1677,124806919127188),(1678,108863865667638),(1679,140753663238304),(1680,12544767872495180750916),(1681,255045269985485213823152980018),(1682,9298194960917522522197),(1683,105015575634078),(1684,8892389113699948257450),(1685,1058470172078743754),(1686,8707921666914330796190),(1687,230284051237439880431824666628),(1688,963886880972759098),(1689,1153049612477079749),(1690,8707723493685574607012),(1691,66527634685988),(1694,15503605923),(1695,8855473093253559672903),(1696,138554572243051),(1697,1080981572541087827),(1698,102265185853589),(1699,131953878425658),(1700,13893099706),(1701,1062978719843868847),(1702,138554170458236),(1703,138554573144173),(1705,138552223965370),(1706,120960977461407),(1709,136355549855864),(1710,1711499815500619836),(1711,529902416745334137756664234034),(1712,72543150109230114912059504),(1713,846774597823176852),(1714,963857192078999703),(1715,963883583378350277),(1716,990912328840462494),(1718,1053944575775612989),(1719,120960977535173),(1720,101167352021140),(1721,8634067138823836885154),(1722,121510733324482),(1724,128656149364835),(1725,986405429537243293),(1726,7158196988744320671892),(1727,100616321048724),(1728,927846539149631651),(1729,7896044216645155479575),(1730,93699647064350406195208242),(1731,100616656683156),(1732,121507981590685),(1734,1135024768069632083),(1736,1062978719843836077),(1737,124259243933883),(1738,8707921672961980129438),(1739,75263454609335058303254674),(1740,14698586265),(1741,1711496513744511068),(1742,1414199006430945306),(1743,544982289659494429),(1745,120409946628290),(1746,1062978718501462174),(1748,801735852904710292),(1749,1892515),(1750,3984938120519206076466),(1751,131953609990198),(1752,846777896962203817),(1753,74960116232682942630133908),(1754,986394981894971547),(1755,106663500767381),(1756,103366375317668),(1757,1153042461490348181),(1759,7600914342914527928478),(1760,1441203012076175389),(1761,927842140230459543),(1762,75263454537272516463001746),(1763,113811936993429),(1764,138554572243047),(1765,8523251547150365376687),(1766,231454446280772),(1767,138554573111420),(1768,1080990367426560146),(1769,990912328102273183),(1770,128658297225300),(1771,128658297241686),(1772,255038619306809616453037244420),(1773,195724143591492),(1774,1878133001713328188),(1776,8523323606392395554974),(1777,128658296864808),(1778,918838790138994836),(1779,208915598516284),(1780,138554169589859),(1781,1603410125640269892),(1782,1541577033660542843196801359593476),(1784,93700237423229859704143944),(1785,8707921672961711906989),(1786,6652907670632026783555654208520198),(1787,9187528014428355788997),(1788,828760199582261396),(1789,153933708468232),(1790,126945882047124150029869106),(1792,846777896022548633),(1793,873798943896707223),(1794,117270416607518954876960772),(1795,120960574849171),(1796,140752186900652),(1797,1153054010456580297),(1798,10805797016),(1799,16980517083),(1800,1603350193397997645),(1801,2621457),(1802,14021056788617881100317),(1803,517285692445163951104700053357435457421316),(1805,71335294317890093301997764),(1807,196819494387719),(1808,25301065757),(1810,1058458075168858268),(1811,21475229727),(1812,96725281693995599369928735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471972,get4 s2471972 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471972 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26d43ee85df1c2d 0x185c47a87b51336 0x23a43ff883910da 0x149c27484b48a4f) (w 0x23a44f884d909ca 0x15fc0be890b121e 0xb43298d5b0afa 0x13bc699849c82fb)) (q (w 0xb4329857d02fa 0x12d629f81ce82fb 0x13b2274c257039d 0x334a293c05d0eca) (w 0x1fc06a891d0576 0x1d966628cd28577 0x2c31e846f1c35 0x2b223b6c4f3163e))) (q (q (w 0x279618e80d1035a 0x200420b876d0c91 0x164c0e7476d89e6 0x5c403384d30a7e) (w 0xbac1788227019a 0x30ec0358adf06c6 0xb4c1688066819b 0x1ac56f8c3b019a)) (q (w 0x13440a48066819b 0x2b7c06681d91876 0x5f4279876d00d6 0x2e9c016857f0afa) (w 0x2004324402d805a 0x33629589a080cf 0x5f6141827f0461 0x73e27e835f0c85)))) (q (q (q (w 0x1912113c24f184d 0x13f640084ff0ff2 0x231a27fc0f30079 0x24ec17e457d937e) (w 0x164e0348d7a8aff 0x7360a981cd184d 0x1db66fd8043055d 0x21b4501c12110b9)) (q (w 0xca42d08b409463 0xd2c4da86fb17ba 0x29f65b488be94eb 0x2314563896b1165) (w 0x2b1e22384d69553 0x2b264658d9d1171 0x293256bc1911a89 0xf0c4b1cb6912c6))) (q (q (w 0x29f653e890c9603 0x34aa590cc8b0c65 0x210c45e4b41883e 0xd2c6454b719a86) (w 0x4ba5c4c6330c6e 0xd9260fc1950336 0x1f0262ec80904f2 0x218c2684c89884a)) (q (w 0x32b60ee8db89953 0x20ca633c43b18cd 0x3ec64342cb8596 0x135a07dc4b70596) (w 0x22400c842102aa 0x23dc4ad889082ab 0x22f45b488a88597 0x2bec47d44219216))))) (q (q (q (q (w 0xd2c3758bdc95f7 0x330426b46eb8582 0x2c0444f4cb5899e 0x2302660c8d51166) (w 0x234c47188ad1602 0x12cc6258cb49603 0xafc3884ce7896e 0x12c40f08751060e)) (q (w 0x2b5c25047519026 0x2b5e27789ab0bf2 0xb7a080c0190201 0x74461142df8086) (w 0x2fec29e8db699db 0x207c16681c50c26 0x293442a8946838b 0xc540e24d0b9c3e))) (q (q (w 0xf0c4328946838b 0x14ac70f85e51a16 0x34ae23c8cc09a17 0xbac05d81d113cd) (w 0x12524f3c3a905da 0x1dcc3a189770ee2 0xea44f382bf0cde 0x279e4b188828ee3)) (q (w 0x215c5f185171a15 0x266c4bc866d1252 0x1c9c39887e713a6 0x279c09b82df0e52) (w 0x4de1d483c30a56 0x226444082c1179d 0x330469589fd026e 0x4de29586510786)))) (q (q (q (w 0x26544bb8a090055 0x1bbc2dd89d3136a 0x258c5b48d5f0782 0x239445a83a90582) (w 0x4dc45088651062 0x210c37741378a56 0x235c6f888b108f2 0x2714295813711aa)) (q (w 0x15dc328857519ce 0x266c5c14137805a 0x1e04190812d05bf 0x204c2aa888501b6) (w 0x7ac3ac83c30752 0x226c4628d311186 0x271409b88af118e 0x339c328857700a2))) (q (q (w 0x4de016852b0aea 0x204e06a832117f1 0x2c0209bcad7026d 0x194467388fd138a) (w 0xb429585750aee 0x1bd45794137826e 0xb0447a888f01ca 0x1b946fe46f59196)) (q (w 0x27f437a48439702 0x194467389c51172 0x23a41d48577114a 0xb409b857511b6) (w 0x17741c7413795ae 0x1bd605d8d70871f 0x1bbc5b4486583a2 0x279e45488bd16e2)))))) (q (q (q (q (q (w 0x1bb4372865b0a8d 0x179428b87cb125a 0x210443a88ed17ba 0x196e29588f9100e) (w 0x7144f3c5dd13cd 0xb409b8d470a56 0x270406d875095af 0x5f46b28ca88ea3)) (q (w 0xc7c1b781fd1302 0x29944f18b889603 0x35f46aa80bb09b2 0x207c309853d1602) (w 0x33fa580c2cd009e 0x354c2cc8c8904f2 0x260411282ee84f3 0xb3418f80f10192))) (q (q (w 0x196c2d0827881e3 0x3c43fe8843058e 0x1dc41a587511602 0x350c46f8d3f0752) (w 0x15ec29588f911da 0x351c0168ad7063e 0x179449a40f1826e 0x348c28b85bb08ca)) (q (w 0xea445e82c11702 0x23b46a188df01e2 0x177447c884110ea 0x15ec29581371a8e) (w 0xe3a078c02d15ae 0x3c60788279826e 0x3c607881371b91 0xe3e13e827f05e1)))) (q (q (q (w 0x16541b5829f057a 0x32d407d820d1b6e 0xfd40e2881f0c26 0xf341e884d5096e) (w 0x3ee2c0802d0966 0x9e6078813704f2 0x2241128d451b0d 0x312c1f0898109ae)) (q (w 0x14f46e88d0d01fa 0x15ec09b82cd0c26 0x3c215ec02d103e 0xb413c857b19ce) (w 0x9e66db87b081e3 0x196e22b844308ed 0x127a3a8c0131ac1 0x207c6e848438b9e))) (q (q (w 0xa1c1428a85126b 0x105c1da83b10bae 0x2e9c09b85810f4a 0xf8a542c0f1026e) (w 0x334a0aac7ad02aa 0x381c16980cf1bf2 0x4dc2c98155126a 0xb42bd8ce7063e)) (q (w 0x175c24d8cc482ab 0x368c20b84cf0766 0x15ec09b8155153e 0x4dc421802d063e) (w 0x12ca078ca8501e2 0xea45c041559896 0x23b41d488de8b27 0x6446b447ad8a8e))))) (q (q (q (q (w 0x1e941fe851f1356 0xaf407d419189de 0x117c5d940fb826e 0xff60e2802c857b) (w 0x1f44574866d1949 0x139c27285df0a2e 0x15ec46d8c6d17ba 0x16c407d88f507fa)) (q (w 0x23a4465890b005a 0x3ee09b80f1121e 0x242c2d88c691149 0x28c24a43fd921e) (w 0x1f2c34387470cba 0x1bac5ee85df031a 0x11e45c0852f0a62 0xb0443688390ffe))) (q (q (w 0x236c1d4890b0b62 0x3ec45c83fd0af6 0xb409b88cb121e 0x23d207dc0f111d2) (w 0xff42bd80fb19ce 0x3c44658137005a 0x35ba078c137174e 0x3c427787a50322)) (q (w 0x1934279896681e3 0x1242078c0f1005a 0x4de1d480fb971a 0x4da0c8c72d07e1) (w 0xc8c31541378a56 0x2cc0b880d88647 0x348c5d7854681b3 0x14ac36e895d0752)))) (q (q (q (w 0xb0404f43fd88f2 0xb045d58b68926b 0x2a1623c893492cf 0x2b5e32880f10c49) (w 0x6bc044822d0c0d 0x11d4292851d02f6 0xe2c6ba422d8ca2 0x14740928bb9080e)) (q (w 0x49632884751a3e 0x5ec303c193035d 0x2c0609285250a3a 0x2b5c078899913cd) (w 0x279e07889ed0a56 0x7125b4c2c112b5 0x2da445c8ba71332 0xd2c31a87cb0de2))) (q (q (w 0x242c47a888f0b62 0x2dc656b80f113ce 0x19b463783231149 0x242c2d88bdd0fa2) (w 0x2b5c0788b7113ce 0x189e18a862693cf 0x279c5b8cd471195 0x1e1454649e795ae)) (q (w 0x2cec4e486f31152 0x3c44f685dd117a 0x12dc06d83bd15ae 0x160a546c9e70966) (w 0x21b441c8ac90bbe 0x207c5d345839216 0x1be42c180fd0eae 0x242c2d88bdd0f8a))))))) (q (q (q (q (q (q (w 0x2b5c25f83cd151a 0x279c25b84b30952 0x2b5c5b889e719ce 0x18b4092822c8b07) (w 0x189c46041258ca2 0x49447183fd0582 0x373c47e890f0ca2 0x160c47888d301e2)) (q (w 0x11d4580862c824b 0x3c46e48ce70ca2 0x160c09284b7121e 0x8b622485d2824b) (w 0x49607880e30249 0x1f5a1fec28715d5 0x10c45254583871a 0x189e0458cb68863))) (q (q (w 0x2742316c53f107d 0x14ec5304757840e 0x92603482488faf 0x3792128c2db04a1) (w 0xb3c55f483f80da 0x17e12b805e93a3 0x33524f3c06d199d 0xb3c2fe4a4b990e)) (q (w 0x183e012860e8bfb 0x2be2530ca0d15a5 0x25c5ba4a8d812a 0x1c665068718957f) (w 0x1692014ca0d0051 0x25a466e45a5941a 0x33ba2e6c64f0b9a 0xb6c02f4ac988f6)))) (q (q (q (w 0x275e32689d680bf 0x2b2a569cb6f1731 0x30ac2a34acb88ea 0x54009875c95af) (w 0x11d42ff475d8022 0x1a4634880c48bff 0xeb2575c5750c55 0x15ec19143c5878a)) (q (w 0x73e0e786408af7 0x2ed257ccba904b5 0x9546944b01883e 0x73458084d696eb) (w 0x95c69441cd82a6 0x17644754b018a7e 0xb1432e4b8391da 0xb141618bf4971b))) (q (q (w 0x2e663a386e50922 0xeea27ec4fd039d 0x2e7426b43bb88a2 0xb541b38c809757) (w 0x135c64684d0975f 0x26044a089c09773 0x108621088ce9383 0x12cc25b8c4b1755)) (q (w 0x2d4616d8b509757 0x12e25e7c2b30471 0xa241a04bf581e6 0x2c5658a890e8513) (w 0xace15981fd0471 0x200c41e8871128d 0x73c5d1835e97f3 0x73e32684f314be))))) (q (q (q (q (w 0xdda52fcdaf1171 0x13c43e04ba38312 0x374429e84271876 0xb740e6861298d3) (w 0x73c5d38b5118d2 0x223c2ee8892839f 0x13f632684fc98d3 0x2f465e885810c49)) (q (w 0x2a3a0e7c1cf0249 0x32360e78c818ca2 0xcea654c6ef05ed 0x32d615b827504fe) (w 0x374a65bc1950a49 0x18141ac88631046 0x32d44e38ba90686 0x194465b8151059e))) (q (q (w 0x32de1428d969753 0x181427884f510c6 0xdc45588cb50a3a 0x2ea616786511752) (w 0x20bc1278a5d1b89 0x30441a084f510c6 0x30465da82cf02a2 0x31dc3ca85e10ec1)) (q (w 0xdc400880150026 0x2ea4239846d1822 0x73c3288c8d138a 0xcec16a820c8f2b) (w 0x181414f83fd0392 0x147443182470562 0x20bc6e241c98ca2 0x271c19d814b02a6)))) (q (q (q (w 0x11cc0e442b1859e 0x32da0e4c2b1176a 0x2ed41178c2700d2 0x20a431cab50c02) (w 0xfc29e8bb5184e 0x134a01fcb751602 0x2ed419983fd0892 0x37141428e08956b)) (q (w 0xa6c1678ab5184e 0x218c01f8d11177a 0x19440e4829b052e 0x73c5a28795191a) (w 0x28c40308946956b 0x145c5048b771386 0x1cbc3e68dd708f2 0x1dec4ae874f0cd6))) (q (q (w 0x305c6ea89770ee6 0x34d40e88d4d10de 0x17d45da822f04ba 0x218c01f8ab508e6) (w 0x2d140e482970536 0x194464687950516 0x324a01fc125039e 0x272401f41c99b22)) (q (w 0x8be2ec8914839f 0x7145d345f59232 0x26746e84795839e 0x13c420f885f0836) (w 0xac45da8357174e 0x7346e841cf839e 0x72429f853d039b 0x374429e859e8393)))))) (q (q (q (q (q (w 0x217c1b8896f0536 0xac6278841f1ba6 0x175c0348227196d 0x13f40e482b1176a) (w 0x33243ca81cf174e 0x149201fc125007e 0x2b9c6178e0d08da 0x312c26b865110a6)) (q (w 0x23a0e4c4b31992 0x47c292846d185e 0x332431481c91756 0x47e25b84b30ca2) (w 0xb3c309881f0399 0xb3c3098393174e 0xfc09284b3023e 0x47e22d855c807f))) (q (q (w 0x49600d8c3b1ae5 0x23720e4c3cf1029 0x4c41941cd9606 0x2b1c52e41cf802a) (w 0xac61258340844f 0x89e0a9822712c1 0xe4e46f85d911b9 0x16620e6cc230399)) (q (w 0x12ca20dc24f0b8a 0xc0c31544fd87ba 0x156465d47958aca 0xdc422d87950ae2) (w 0x2140a98ab109ae 0x14ec29c80890116 0x722acc03f011e 0x156411385618ac2)))) (q (q (q (w 0x23c29b853b0a72 0x89e01f897f007e 0xd0a2acc2990abd 0x11446fb479595f2) (w 0x218e510801290bf 0x21c04082dd0f29 0x81e10385648f2b 0x22f24b7c3210f5d)) (q (w 0x1ec24e1c8cf12d6 0x217c20b494b9296 0x15c418c485f807e 0x28c61c8855c8633) (w 0x176447b8c6d11b9 0x39405b8a4c94bb 0x105a05bc3c303d6 0x18343ac4ab187ca))) (q (q (w 0xf942cf4759816e 0x2ad654f859b153e 0x2ab61a58aad0ddd 0xc8448e84170c55) (w 0x1fc06a83210eca 0x32e06584a2882f 0x34f23b2c52b0eb1 0x9dc1a04ac785ae)) (q (w 0x2be616785fb06ae 0x2c0648985a71235 0x12f25bac9ff1139 0x315c30b4ba9973a) (w 0xad40ee823a9757 0x304618983088477 0x23da12cc2591b51 0xf3c1cb4c278b1e))))) (q (q (q (q (w 0x2b7c0058ccc98af 0x116c1c88bb8991b 0x32de0e885fa996b 0x135a65dc3fd1999) (w 0xa542cc4cb5996a 0x330651b88de852b 0x3002667c3bd0ac9 0x14b45314c018ae6)) (q (w 0x3ae01a80ea99a7 0x25123a5c74b1659 0xd1c1ba4cd5868e 0x337670982a5128a) (w 0x2842673c3a911c1 0x2ec6054cef8752 0x29a45088cff83a2 0x342e46f852d0752))) (q (q (w 0xe401a8cf51061 0xd460988309a1b 0x3d46084c138072 0x9dc12d4c11859a) (w 0x9de05d8d6284b7 0xbe2688c53b0f61 0x347e33d865d01ce 0x2b4a0e3c1c70411)) (q (w 0x73a104cb6f1c0a 0x1ba425841cf8022 0x2dbe1c883de95a7 0x299a691cd891b89) (w 0x37743da4a678ae2 0x281c17b4d298c32 0x2d341bd4a078e22 0x1caa695c2ad03ce)))) (q (q (q (w 0x16dc5e14abf957e 0x4400987609787 0x117c3954761802a 0x61c0ad8b4c9a67) (w 0x34d626c8b36830f 0x1d2e64389a30e95 0x238a3a8c0150ea1 0x15bc6a78de90b26)) (q (w 0x339c477459391e2 0x34ee0f085649a73 0x1ba58dc64f1635 0xbb45ea80d7050a) (w 0x3dc0e74bd5859e 0x141c0054d3f896e 0x354632686430c82 0x35c1908cd10261))) (q (q (w 0x2940b3893e99a3 0x355600c8104927f 0x355e0ec81f9046d 0x10126acc03d020a) (w 0x28540098d5907a2 0x23ca1e8c01b03b2 0xe5a202c47b08f2 0xa8c6f64a158c22)) (q (w 0x12526acc37506ee 0x266c581886590ca 0x27726afc3a913a6 0x129a6b0c5370ae2) (w 0xff46744d65876a 0x19041ae896899d3 0xfec028435d8c86 0x19142e4896887f7)))))))) (q (q (q (q (q (q (q (w 0x19062d98c4c8b93 0xac2626c31f0c51 0x136424e42b185b6 0x1c2c3788b0c9ad3) (w 0x2ed41da891c961b 0x27cc044898c9ad7 0x344093498d896e 0x2a82093c0f5034e)) (q (w 0xea447141a7880a 0x2a86602849513e7 0x24026b9c80511e5 0xbf26bac9070b4e) (w 0x23026bbc96b1b06 0x1014472484b9096 0x303446041a7834e 0x35ee0538698981b))) (q (q (w 0x2c63d880b11295 0x33524a5ccd9190d 0x26d459a4cd58692 0x362622784a09b0f) (w 0x1a5406280a50f91 0x9c40b3843d0cc2 0x11ec60386330922 0x1ba0b3c9b51336)) (q (w 0x14f4227838d1be6 0x2e7a6c5c3fd0302 0xbe416182fd03ce 0x14940bd81ae9b1f) (w 0x28fc56a417b8a3a 0x3cc431803c947f 0xf44020403d81ee 0x12c18e80f701e6)))) (q (q (q (w 0x24ce3f0893287a3 0x2b56034824f1985 0x2ec2200c4750801 0x140c6244cc38aea) (w 0x3646661875c9893 0x321e64389a31301 0x31da6cbc65113f9 0x3204596876512fe)) (q (w 0x20cc3d18d970eb6 0x1e3c0088013002a 0x10401d8d91190e 0x158400980150022) (w 0x20ce0098011002a 0x1722643c5dd18ed 0x185c55545c98ff2 0x2e6c3e147f99066))) (q (q (w 0x1962b680649737 0x364623a8579080d 0x1044d1856d0ac9 0x367600980150022) (w 0x4402085370f85 0x306a3e1c0150026 0xb43238601068a 0x1e8a323c64f09e6)) (q (w 0x21ac2888c1b839e 0x17843b085c10c8e 0x19b44198d9d18ee 0x321a2e0c7f90f7e) (w 0x268c2ec87611576 0x542e0801d0082 0x31da00ec0130022 0x17642f087511b3a))))) (q (q (q (q (w 0xb0c5db84b08b83 0x256c072860d058a 0x1cd2323c74f1276 0x5dc60d85111926) (w 0x4c00885c10ec2 0x191c0c345c1802a 0x2fb41bb832b0d1a 0x1ce4160834b19b6)) (q (w 0xc46df878f0b82 0x4c0088705013a 0x1ed437d89b5002a 0x1ecc3df866d1276) (w 0x367463b85e50ff2 0xdc200ec01d18fe 0x1584109801d0e96 0x7600980150022))) (q (q (w 0xae21aec5c906b9 0x38417e42818502 0x15860218df48573 0x69451c82a706f5) (w 0x1ed44cd8be316fa 0x1efc33687bb0e5a 0x36643cb45c18c42 0x2742b0875b0b82)) (q (w 0x1cd434187bb0e5a 0x145c33e86b50a22 0x1c142ee81cf0f46 0x5400980110062) (w 0x7459686210bca 0x30622e0c8331556 0xec2e0875d08ea 0x144439a802d0ea2)))) (q (q (q (w 0x542ee81cf0f46 0x154441980110026 0xf0c5d8875c8b83 0x144439a802d0b82) (w 0x17743a881cf0f46 0x20cc2a880410076 0xee00a80110026 0x1e8c2888e0f0e69)) (q (w 0x1d842ec87511496 0x4c00a803b18ee 0x1f0c63b41cf8022 0x25120e7c1cf0076) (w 0x16b431945c19786 0x14b442b45c989ca 0x1d4451c856b0eba 0x27401885d919ee))) (q (q (w 0x30f43da89d30e0a 0x2cb471087bf0cda 0x145c0208565003a 0xec63b8a4b0f46) (w 0x444d18013002a 0x2aac0e78c7f0c2e 0x440208b9b1066 0xec63b8013002a)) (q (w 0xa241b889c68023 0x7a2009c2cf02ae 0x1bc691817f0386 0xb3c3a0827b12ea) (w 0xd6c321864508a6 0x1a40bf81e8803b 0x274405989e68063 0x5c01889db00de)))))) (q (q (q (q (q (w 0x190c3228453059e 0x13e4113403186b6 0xd6c3228031003a 0xc60458428803b) (w 0x23da00ec64d0039 0xea4443403b8bb2 0x27604583708083 0x5fe322850913b5)) (q (w 0x73e32c813b0655 0x154c0f684850cdd 0x9ee160893b05fe 0x2dea1e8c3cd07a1) (w 0x12c6c844f981aa 0x24ec2568b3a8a13 0x190e06b806e8aa7 0x22d2323c31315c5))) (q (q (w 0x1caa382c8c70582 0x179c3198735886e 0x25143cd85bb17d6 0x1ce64da892d0cc6) (w 0x2c8a3a0c3d3106d 0x25aa3a5c2010ada 0x13745144751955a 0x1d7666b88fc8eb7)) (q (w 0x1d863da89b50c66 0x20e04280830021 0x1d3c28888050961 0x2060408082810b) (w 0x20e4808c351205 0x159a3c7c5d9122d 0x22423cbc55d044a 0x141425047a38bb2)))) (q (q (q (w 0x2ed419c47c381ae 0x20219cc06d0496 0xa7a3fcc3b71242 0x21ae008820304a6) (w 0x24861e783b107fd 0xe6a238c25708e1 0x124403080c3017e 0x30121cdc47b180a)) (q (w 0xd924d1c87f13c6 0x35fc17687b103b6 0x258404049e3859a 0x73c49649619876) (w 0x73e2ef832b031a 0xd0419d819906e1 0x237c2ee88da86e3 0x19342ee890e93cf))) (q (q (w 0x6042504a4b97ee 0xd9c5ff40d381a6 0x128422784a28303 0x32fa172cbb505ca) (w 0x36dc25b41c5838a 0x95c17886130a7a 0xb3c18a8371105e 0xd040cc81c49557)) (q (w 0xbac176882f0676 0x12da0e2c2cf1556 0x95419d8367173a 0x712555c2cf0512) (w 0x7161678aab12ae 0x2512555c2cf0681 0x2721d0c6590742 0x144447c409d8112))))) (q (q (q (q (w 0x329450485c0965b 0x7ca2e0c70b0f96 0xc3a5bec52b0a62 0x31a0cac1950326) (w 0x31e08b81190142 0x1b9a5cdc53b0abd 0xb7404046e795a6 0x2b4e2b8832285bb)) (q (w 0xbb25ffc32119e5 0x20260cc0d10626 0x354260dc2d105a6 0xff658f817f07fa) (w 0x192a61ac31d1c01 0x104444464b8a06 0x31de2ee88a48083 0x23fa63fc5a7114d))) (q (q (w 0x34ea643c8f50a22 0x2e40404c93877a 0x28c629c8a308173 0x223445b80b711fd) (w 0x182424088d91146 0x11ec47440b78c1a 0x2dbc2cf4cdb91fe 0xa6e29b829b1696)) (q (w 0x33ce1698d150ab9 0xf8422c808902f5 0x137c4a9869c9a2b 0x19442c0469d9632) (w 0x14542ef8b4c92a7 0x1f44336837b148e 0x34ee0f0896a9a47 0x2fba107c29d041d)))) (q (q (q (w 0x173422485d3050e 0xc7c48f4bef982a 0x2fbe5f784ce923f 0x30560358a4315bd) (w 0x364629c853b0101 0x224c45e8d431269 0x27f26cec8cf11f2 0x13cc5f74da18c9a)) (q (w 0x33ce1688cf297df 0x29ee3088a7b1b21 0x12ca594cb290a9d 0x155c5fa4da3877a) (w 0x29d46ae4bf59b22 0xb041a58b0f136a 0x2b9c45e808f119e 0x2fd64fd891917ea))) (q (q (w 0xc8403f851b1515 0x27f43268bf49b4f 0x5c16987b097eb 0x6b40d589e3020a) (w 0x240c098812d044e 0x29ac24a84dd0176 0x23e44768d430752 0x193448c88df17ea)) (q (w 0xc845fb805113fa 0x31f4594410592de 0x129c1a28399153e 0x35fc28d8bc103a2) (w 0x204c5458d91059a 0x14408280d50f72 0xc843268bf71232 0x4164fe8bf512de))))))) (q (q (q (q (q (q (w 0x105c098c5111205 0xde2169cbf511f2 0x1a0c35982a3034a 0x139428b8a39128a) (w 0x201c4678b890696 0x1d3433688751082 0x1d1c3e587dd1412 0x105c1138130882f)) (q (w 0xb4c47689b11152 0x23e4083864d1232 0x41608289fd17ea 0xb4e322850d13b5) (w 0xdda20bcda11231 0x1bec385832b030e 0xb0437786f10bca 0x21d442088bd0842))) (q (q (w 0x307a195c8cf1216 0x283c4e084bb07f6 0xcac07c82cd0612 0xd2c082810713f6) (w 0x2cb420b88cf0642 0xaee15d803e87f7 0x4144f683fb1206 0x414083832b0642)) (q (w 0xcae20b88cf0696 0x191c5fd8a0f1b01 0xfee16a831b01f2 0xc6c4f682bb0261) (w 0x41419583fb11f2 0xb3c6b58bbe8263 0x1f2c5cc868687f7 0x137423d86370a2a)))) (q (q (q (w 0x4c04383708843 0xbac5ff80c9105e 0x2cc4210834505da 0x18ac15d890307f6) (w 0x14ac2f282cf0642 0xcac43a8841100e 0x105c082890b117a 0x165a009c57b0262)) (q (w 0x4c654f87d30fda 0x27f215dc0d51afd 0x1fe2195c0511b4e 0x64065807f089e) (w 0x34c03740cb802e 0x247c0ee80810766 0x3541908269177e 0x8ac668806e81a7))) (q (q (w 0x296c488422b83ba 0xd1431f8d8b1232 0x204227822b05e6 0xb44314807f1332) (w 0xc84082839901a6 0x4c19580cb01aa 0x23e2065c0d50946 0xfc481851115ce)) (q (w 0x1f12069c1050196 0x1a1a115c9bf04f6 0x23c467822b0bca 0x12dc06d80f30ffa) (w 0x21d442088070a2a 0x2e9c485851111f2 0x246426e80d3117a 0x32c476803f1206))))) (q (q (q (q (w 0x4c5e840cb820a 0x4e065864d020a 0x184418581cb17f5 0x18cc24685468197) (w 0xb6c16e40d38c12 0x4160a4808081e7 0x5263ea814f0101 0x23a20e5cb2d1205)) (q (w 0x206c040422b9a4a 0x36c096427b9532 0x4c44942d18176 0x5e40b7847085bb) (w 0x136c21a89a882df 0xe944d4417988f6 0x238a1d2c47b09b6 0xfee48c88ad0136))) (q (q (w 0x55a081c0170205 0x640ab4017802e 0x55e16c80808033 0x202059c0b30101) (w 0x324040415382a6 0x3f607e80808193 0x2020a6c14d0101 0x33c0404147828e)) (q (w 0x33e16b81568103 0xb3432341579246 0x60616a818085b3 0x306220bc5031635) (w 0xb6c19c4421859a 0x12360a687948673 0x24fa13ccc1b04f1 0x30c34e44bb8046)))) (q (q (q (w 0x11dc22c84b28a1b 0x15ee2ab8c2e8a37 0x191629c853b1b6d 0x3012323c6c903e5) (w 0x251a0b3c99b02ce 0x376234ec5df0a2e 0x1e56623874d97d6 0x28e23dcce0b1191)) (q (w 0x1f4e50485c919ee 0x13944fc843d0c65 0x1f5630d87b5136a 0x139c3fcc0c3145d) (w 0xea466488c28ffb 0x11ec3e587470922 0x2c0a409c8c509ba 0x1a0a2dac5b503aa))) (q (q (w 0x319c629491f851e 0x1dec3358a6a9247 0x11dc0448dba927f 0x251428a868493b7) (w 0x18cc50487dd0b76 0x173446984dd1026 0x1fac42c88251a8e 0x232c01f88c9118a)) (q (w 0x204e32889c48d0b 0x1e224f1c9e905f9 0xef406d89e11776 0x232c0f584b3096e) (w 0x2dc4640889b115e 0x1ee252dcb711026 0x1a1452d88c70a22 0x35ba3dccb710ca2)))))) (q (q (q (q (q (w 0x232454cc7a509de 0x1a1452d88c70a22 0x33a458f46858f72 0x1a9408a42d385a6) (w 0x37c05f86a5892a 0x2bd4230802a8f73 0x1b44396809b14a6 0x2c7c5f74a5b8086)) (q (w 0x139426d88d31192 0x120c0154af589b2 0x2c6e4638859104a 0x274c2da8bc90a95) (w 0x1d5458d809b0d9a 0x2094352816914b6 0x25fc46787eb10b2 0x27f444280430f72))) (q (q (w 0x122c69883a90d0a 0x1b3204dcaf5118e 0x81411087b105be 0xc54166898103c2) (w 0x26c06d80e5115e 0x34c44fe88850086 0x226c15688c70916 0xea4342897f119e)) (q (w 0x1f343ee869c8137 0x25742da869c85bf 0x234c27384e505be 0x2164412809b0c9a) (w 0x1a144bf88cf0fd6 0x26e461889b118e 0x26a16fcc1b0c25 0x233204dc6851362)))) (q (q (q (w 0x2a7460d85d912ae 0x26c342897f119e 0x24b41cf85c08137 0x216441285170bbe) (w 0xe7e45786850fd6 0x22bc49888c71b06 0x25bc07189ed11a6 0x25fc467809b0ade)) (q (w 0x112c28d409b8d0a 0x45228dc49d0a3a 0x147405d845f15de 0x1a761cc80430942) (w 0x1a8422f8c8b18d5 0x275c08a851d11a6 0x360c34e84a70176 0xcac44280430a36))) (q (q (w 0x189446185711136 0x25fc46784d915c2 0x22bc342809b118a 0x1a8640f80808a37) (w 0x14444648c3b170e 0x136446385d9119a 0x26c462897f119e 0x25fc09846a58d0a)) (q (w 0x17644668537093a 0x24c428d864d119e 0x23144bf86a509b2 0x255a04dc6850136) (w 0x17644668131859a 0x1a1428dc97f119e 0x66c081409b8136 0x184c29c80808d4b))))) (q (q (q (q (w 0x128c3aac2cd158e 0x36241db4a5b8d0a 0x1ebc4d881df0036 0x35c416682ed0506) (w 0x1d543428a5b062a 0x118468341df8d0a 0x343c395837b148e 0x1f4436787a10cda)) (q (w 0x2c842ef87cb0f9a 0xab402188d31916 0x26c4314889b0c9a 0x26c3f58859104a) (w 0x230c4bf88cf110a 0xdea52dc6850f5e 0x182c6c24ac78342 0x10d44618a2d14f2))) (q (q (w 0x117c04d868508c2 0x24b40f38a72886b 0x10d438c89450086 0x1cac5d28ac7187a) (w 0x1b3c37887a10cda 0x1f2c3e687d10dda 0x21644128c8b1712 0x22bc245809b0fd6)) (q (w 0x226c46782ad110a 0xc7c5c581df11a6 0x275c342897f14b6 0x79e4b7832a83bf) (w 0x77e34281df15a6 0x233a21ac97f0d09 0x10d407188d3073e 0x27ec4638d8305ea)))) (q (q (q (w 0x230a1cfc1df118a 0x26c3428931193e 0x10d446781df118a 0x38e07188d3073e) (w 0x230c1d4809b1939 0x38c0ef88c50ade 0xe7e21a88cf0d0a 0x1d1c04d86090921)) (q (w 0x5fc1a283750e16 0x23341cf88d30c9a 0x15bc46183a90bb2 0x233c15681df118a) (w 0x38c2b8889b086a 0x16846a8409b8d0a 0x1c2c376809b0a8e 0x19340bf834506ea))) (q (q (w 0x1764466839f11a6 0x23142b788c30752 0x15c444d82ad03be 0x10d4467868501c6) (w 0x26c28d88ae8137 0x13744f8409b8d0a 0x77e3278c4881c7 0x1efc33687950f69)) (q (w 0x10d622783b6873f 0x146e475887f1201 0x193e05a81970031 0x65e3278197002d) (w 0x2372327c5a71121 0x169c47546858b4e 0x20962d388f68f2b 0x16f4438874d1211))))))))) (q (q (q (q (q (q (q (q (w 0x16f45fc496f8b4e 0xf7401e4a5b8b4e 0x218c07e403d87b6 0x29e61ed83dd01fe) (w 0x59a577c7a701f9 0x169c484416789ba 0x2a5e26e8a9695eb 0xacc60083f90c05)) (q (w 0x33c40cd8011052e 0x33640ab856b1512 0x209c18883f98402 0x2bbc4bd4b1b8b42) (w 0x2bbe2b583d50ac6 0x1345d84b21904e 0x158c58d88151c06 0x2e1a5c5c8270ad6))) (q (q (w 0x147c0c988631b6e 0x12043ca8d7509de 0x11d42b5862f08f2 0x2ec606d8bdf104e) (w 0xf3c5d8897f1601 0x209c5c583bd07a6 0x2e2e59088250c5e 0xdd40848631145d)) (q (w 0x19b423c8bdf06f6 0x147a084c6210f7e 0xdec6ba819f09de 0x19b408487950a22) (w 0x180c15086210f7e 0x15ac2d0897f1602 0xef459088250c5e 0x1a1441384750c9e)))) (q (q (q (w 0x194418d8b1c8213 0x6ac064812a8637 0xc2418582051282 0x42418980cf1716) (w 0x25042b241098d0a 0x14445dc8d74963b 0x2c8441283090332 0x2e2e31780cf1716)) (q (w 0x296a181c3030ac9 0x19b471083750546 0x366c21f86310f7e 0x31fc5d8c7b5136a) (w 0xc0c24681851636 0x25fc5808b8b0c42 0x209c2b585630c5e 0xc0c10380108607))) (q (q (w 0x209c342856b0212 0xf3c2b588148213 0xc6c0264207904e 0x81c08443039986) (w 0x2c6c18141098d0a 0x209c084868507a6 0x54c2888d74840f 0xadc13f82750682)) (q (w 0x9d45d8862084eb 0x18bc3088c7f0a2e 0x205430182071602 0x1d041e9846b0fae) (w 0x2c8441281090116 0x18bc342856b1636 0x35d2084c8270b42 0x26bc05a8511196a))))) (q (q (q (q (w 0x14ec31782010aca 0x9d45d842078a72 0x14ec29c820718fe 0x2c0430d808b0c22) (w 0x33c13a42078c5e 0x31fc10283d91762 0x81c085855f0aba 0x209c045861b0a2e)) (q (w 0x209a103c62f1602 0x8042b2427592fe 0xf5a181c56d04ff 0x3fc07e85391696) (w 0x159a18dc4bd0fae 0x1f5c07e83050a72 0x12da40ac4b90e83 0x2e8c52d4b1b94f2))) (q (q (w 0x19b46cd8631087e 0x1ed43df8e21136a 0x15a45804b218c32 0x2c6c413862f1642) (w 0x2c6e18d828b06ce 0xf7458d8c7b0021 0x58452d4b1b8636 0xfbc08b84391bf6)) (q (w 0x1eec3de872d0d46 0x31fc0218619139e 0x15a42b6864f1602 0xa2c06d8a7901f2) (w 0x31ec3ab8011061e 0xef408488270c5e 0xc6c1ed80cf07ba 0x25fc103431b9636)))) (q (q (q (w 0xc0c29c8a2707be 0x209c2d0856d0216 0xc6c412810907ce 0x10fc2718a5a840f) (w 0x366450c864e8eaf 0x28240b281690f2a 0x10fc3ab8d7514b6 0x1a8c3da89b50c5e)) (q (w 0x1d5e30c85170f7a 0x1d5c52d83531371 0x19e23abc5170b76 0x178c11088030086) (w 0xdec7108c3d0526 0x145c3ab80730546 0x1eec3df86d10cda 0x31fc13a8b010c32))) (q (q (w 0x18bc08485bb040e 0xfc2084c31b104a 0x119410c83ef0702 0x1b0c32a873d03e6) (w 0x81e01b8a39128a 0xb0c10389310d09 0x20941bd82fd058a 0x145c0c4818f17da)) (q (w 0x16ec41385e914b6 0x1eec39685511416 0x1efc33687b31276 0x18bc084884b0c3e) (w 0x1a141c183f0840f 0x209428c897b0996 0x18c40d2810d01ca 0xdec32a813d01b6)))))) (q (q (q (q (q (w 0xb1416182fd06ea 0xa4c147860d0582 0x81c03b8075157a 0x1c3c396893b0cda) (w 0x1ed43dd87b30f7e 0x18bc084884b0c3e 0x1acc51c87670d4e 0x282c4a2873d08ca)) (q (w 0x1d62dd88270bd2 0x1d43df866d0ba1 0x1cc52d40758c3e 0x1d62dd807500e2) (w 0x1d603a8e210c3d 0x18bc03a82751601 0x25ba084caf500eb 0x21bc0848e1f1416))) (q (q (w 0x204c413413d80ea 0x1d454c803e840f 0xf9c31785111aea 0xfc24f897c84eb) (w 0xc6e03a88270b42 0xe06239844f0a39 0x14d2227cd97104d 0xb143a486550e5a)) (q (w 0x21c451c84910586 0x16f41d48137107a 0x11ec26e850d0b4e 0x35d450585bb0f2a) (w 0x81c42581090636 0x193c63f80430c5e 0x14545fc4465889e 0x169c2de85e50cf3)))) (q (q (q (w 0x42418d8d750b76 0x2634259431b8c5e 0x13643abc4a1093a 0x21cc31b496f80ea) (w 0xd4c513c1a310e7 0x25bc327831b14f3 0x2094103844f08ca 0x209c64083e704ea)) (q (w 0x6843b6837a840f 0x25143a685e50dc2 0x16ec41385e910e2 0x1ef435187b51416) (w 0x1e1470f87bf0cda 0x2c0443786210f76 0x42403a862f040e 0xc6e1898bbe84eb))) (q (q (w 0x2af471085d117f1 0x4242dd85e117da 0x19b43d9893b0c1a 0x2c04425861f0f7e) (w 0x18da227c62f040e 0x16f43a68353073e 0x1e140908e1f0a2e 0x1ed43dd89b50e5a)) (q (w 0x21bc50588250c2e 0x18bc1038b010212 0x2e8c346412180ea 0x1efc33684a90352) (w 0x130431885e51c3e 0x48430b87bb0f0a 0x2c04084807510de 0x193a1cfc62f040e))))) (q (q (q (q (w 0xd4c2f0827515ce 0x113c1cf863704e2 0x48430b87b5136a 0x42431782071602) (w 0x113e1498554873f 0xd4c31b84e30d19 0x12a42dd8a5b00a6 0x387c3da89b50242)) (q (w 0x1d443787bb0f0a 0x9d2090c1090bca 0x16f408485e11c42 0x9d631884908213) (w 0x36643ca83770752 0x14546ba81090c9e 0x266c33681210312 0x2c0430b87b50f7e))) (q (q (w 0x426317839f040e 0xe2c0648e030259 0x355c23a8acb0812 0x30741be41218096) (w 0x16841a9863702ca 0x1efc33687b5136a 0x1a1441384750c2e 0x30741bd42078212)) (q (w 0x1684103813d0312 0x19b43dd87850f6a 0x209c23a86170f7e 0x4f2103c1090d0a) (w 0xb46ba8515184a 0x1eec4da8785040e 0x1d431786170f6a 0x138c4dc402d8c2a)))) (q (q (q (w 0x168432885fe827b 0x18bc0168b010aea 0x4260848685104e 0x35a2103c5e11171) (w 0x26d42a386330732 0x25fc103439f93a6 0x14e407e42079176 0x125405f8bd288cb)) (q (w 0x130637687470a8e 0x20aa2ffc34506e1 0xea42d38d21133e 0xe6e26e839a8c9f) (w 0x23fc47484dd137d 0x40608083e08d0b 0x364a3b2c7651121 0x2fb46bd476d8a6e))) (q (q (w 0x23041608b3b14ee 0x1bec4d9884910fa 0x1c2c38486f1136a 0x27a459d479586ea) (w 0x177c0c48b4c904b 0x2094378870b06f6 0x30341a4884910fa 0x41c25487950696)) (q (w 0x22646c389b28f2b 0x4c3ca82ad115a 0x2b9c2b8809b0c9a 0x320a3cac9fb13fa) (w 0x73a412c5dd0456 0x14c429787c50df2 0x1ffc43688ff0d0a 0xd2c41285dd1072))))))) (q (q (q (q (q (q (w 0xfc00989e71496 0x2b9c52f82c11666 0x193419089fb0b02 0x73e04d879513fa) (w 0x8ac5168529011d 0x89c00985dd0752 0x160459989e71496 0x27f432683210026)) (q (w 0x23a115c1cf13f6 0xab469146858a6e 0x229c4808871107a 0x89c31985d90d0a) (w 0x1a1448047958b62 0x89c3ca84dd0bb2 0x1e543428b828f2b 0x15c40e78013020e))) (q (q (w 0x1a142fa822b13f6 0x27f432681cf0456 0x14045ab84b2839f 0x27ec0e7807f123a) (w 0x12dc303851e839f 0x2d5c280844b0f86 0xf6c16f422b839e 0xa04046859a8c0f)) (q (w 0x6c1088231174e 0x181c2c083e103ba 0x32fc04480870af6 0x32e465e8623009e) (w 0xf5a046c7a50a02 0x5f4108c1fd03f2 0x16020bec2cd1b62 0x23463d817d0eaa)))) (q (q (q (w 0x8ac251849d197a 0x2360e7804f0c46 0x128c0becd3d0101 0x2a7460d8501076e) (w 0x8ac0be84a08457 0x12820beca9d1836 0x2c3a115c49d131a 0x26c6e782c1166e)) (q (w 0x2ed40e2428194be 0x14041408ba707af 0x26640be822b09b2 0x19340e7808d13da) (w 0x155c303408d8966 0x18a418f85810966 0x26a046c08d0c4a 0x2b742b3422b844e))) (q (q (w 0x326c30142818bde 0x49405943e18ab2 0x13bc3d289ab1a7a 0x4961678227170e) (w 0x1a0a2abc57313b9 0x15cc51145598a2a 0xf6c42f8a148af7 0x184c60d8cf3084e)) (q (w 0xea441547558a6e 0xd76326835c8f2b 0x129a412cb5312c1 0x15bc5d343f387e6) (w 0x212604688f6904f 0x23741d488eb0a22 0x104409a84ca9097 0x198c496873712e2))))) (q (q (q (q (w 0x200c41e851517f2 0x217e297860910e2 0x75442f84e30cf1 0x118442585470a9e) (w 0x1bb43d086ff0e56 0x23743e587cd0f8a 0x145c47b484b9222 0x138c270808d17f2)) (q (w 0x212c31987dd0a36 0x245445389010bbe 0x176428dcd4f1222 0x212e5d388270ae2) (w 0x138c27085591471 0x201c42086330fba 0x2f4340485f90ea 0xd4c27181a3026a))) (q (q (w 0xe743438a390cba 0x14542ac81d303aa 0x1bb4611882b10ae 0x178c42f87cb0f9e) (w 0xb7446f88a91206 0x212c420880710ea 0x15c428d852d1a9e 0x146c6a08ba7104e)) (q (w 0x2f65d38571104e 0x4d610485170d05 0x1bb426085b51471 0x139427381350f96) (w 0x4d61d48c6d08f2 0xef41f68c8f0e51 0x10c09a88f70966 0x229c4388803107a)))) (q (q (q (w 0x89c04d88dd0752 0x145c0ea8bf8826b 0x139427389731652 0x22440e788f714ba) (w 0x2e0c11383a9026a 0x237445385df093e 0x209c2b88911122a 0x2e9c05e8d4f0b9e)) (q (w 0x18d459c84ba826b 0x1cbc3e6806114a6 0x1dec4ae82c70cd6 0xea432b882b1702) (w 0x21042968b831a86 0x127c25485d910ea 0x2f46a08d4f0b9e 0x2e9c2b888a90086))) (q (q (w 0x176416e882711be 0x127c11344bb826a 0x2f42e784bb119e 0x2c5a25dc1350bb2) (w 0x127c2598b83077a 0x237c16e80430b9e 0x2e9c2b888a9104e 0x4d42ec84bb11f2)) (q (w 0x12ee3bd872f017a 0x20ac1d4849f11d9 0x209c2ec88df0976 0x2f409a85cf1a9e) (w 0x2dca09acda1017b 0x16a407d880d09be 0x10c1d487290b56 0x22a446f871110b6)))))) (q (q (q (q (q (w 0x201c43a82dd1206 0x2f45f785d90a5a 0x2e0c5d3856f0ae2 0x216c2948280893f) (w 0xfc41f685eb077a 0x240448886cd0e52 0x10c1d480bd17de 0x15bc46e81351122)) (q (w 0xa065d38571114e 0x124406184db0cf5 0x14bc29880bf0cba 0x266c38885b5092a) (w 0x22441d4828113a6 0x21c448088a711ba 0x127c488883d1006 0x15c405e8bef026a))) (q (q (w 0xa065c18ba70ade 0x18ec6af85eb07e1 0xab41ba870b0e12 0x22ec18a8771068a) (w 0x10c00e809b0582 0x229c488860b017a 0x15bc46e83a90ae2 0x21942a5449f974e)) (q (w 0x24aa25dc9d31336 0x1cfc02e86c303ea 0x1b34394880d0e76 0x2c216850d0976) (w 0x22f402183150ee2 0x21d416e89031152 0x2fbc2ec85e3100e 0xe4c1d485710aa2)))) (q (q (q (w 0xb043058ba70ade 0x2f400e809b058e 0x224200ecb830502 0xa0409a801d093e) (w 0x1764480401d9706 0x23e20fac903026b 0x2e9c2b785d9011a 0x7d423d8b830902)) (q (w 0x2e0c42480bd17de 0x2e9c2b7847b0902 0xa0605e8bef03ea 0x2f224fc51111ed) (w 0x76140801d13ae 0x20205ec64d0c4a 0x2e1c140c5390a76 0xb3c48084c18c26))) (q (q (w 0x2b1c5fc897309c2 0x146e6528375174a 0x18d4480812512e5 0x2cba092c5b709c2) (w 0x173e43888030cf2 0x173a32bc3531ab9 0x26d4092865714b2 0x229c156851b0e12)) (q (w 0x2f448a85df063e 0x1764315848b0f46 0xdea092c01d174e 0x19b453982fd021a) (w 0x1f2c3e886cf0de2 0x157c0f08d4f0c66 0x4943d180bd122a 0x229c15683151176))))) (q (q (q (q (w 0x2e9c2ec862b063e 0x2a04516451b803a 0x14a429c853b0102 0x176405e89150a36) (w 0x24b2092c125174e 0xab438585c1158e 0x237449888f68a37 0x89c0fa839b0a22)) (q (w 0x1d1c6378ca50136 0x2e0c28d86f103c6 0x2f448a87a3024a 0x177c41e880310e2) (w 0x173e5d385d91176 0x3844808b3b0455 0x29645fc40e18a2a 0x26d45048bc301c2))) (q (q (w 0x146c37885cf0e12 0x200c41e85df1176 0x2e0c05e891510e2 0x27b42ec87a3024a) (w 0x26c445340e1803a 0x3862ec8ba701c2 0x386070801d13f5 0xb84092c2810c25)) (q (w 0x2e9c00e862b170e 0x146e28881f48457 0x24c4046422b8456 0x2e9c11588f90b9f) (w 0x744f6422b81c2 0x1cbc6d183ec803b 0x22a402185470ef6 0x2444296862f1a9e)))) (q (q (q (w 0x24c41c983a905ba 0x8ac5c180e1174e 0x367232bcba71362 0x19ae488852d0026) (w 0x8ac33582270a35 0x38400e865711f2 0x7405e8918803b 0x262c53940bd81c2)) (q (w 0x8ae21a84a281c3 0x14ec29c80811a21 0x20417644358c22 0x10d621a86128a37) (w 0x2e232bc315059a 0x1d1447240b98192 0x42335c8d711fa 0x19e619d836906ce))) (q (q (w 0xcec1b8829d0abd 0xb9404082f08d03 0x12da361c2cf0a7e 0xf842cc411d823a) (w 0xb9617281c487c3 0x184a394c1c91835 0x1f4450477181e6 0x22f45b488f880fb)) (q (w 0x28c4b847a39126 0x18ca051ca2d092e 0x1f3e2ee85b11a4a 0x28a406c5dd190d) (w 0xeac2178ac919b6 0x1a0c496873b08c6 0x1e8437f872b0bbe 0x1f2c3e687c50e8e)))))))) (q (q (q (q (q (q (w 0x20e428a85b10f9e 0x229447f87ff10da 0xf9c6e785dd1a4a 0x3842051cb33007e) (w 0x28e2217c5bb1456 0x10bc2f2868314f2 0x24a4295851509ba 0xb7448189191216)) (q (w 0x210440388751152 0x28e599803f0146 0x15bc39489570179 0x370c18440a38146) (w 0xe0c5f443099b96 0x198433d86ab0cba 0x14c4163866e8f9f 0x185c4c785f0904f))) (q (q (w 0x37c1e48bde907b 0x2e7c51c802b0e3e 0x123c2a7484984da 0x2ec0de861a9097) (w 0x420dec00b05e2 0x300c571485f801e 0x143a432c2cd18e6 0xe1a287c06d00d2)) (q (w 0x202c4974385870a 0x2d425e4387908a 0x1bc65e87b690db 0x16462c8861290e3) (w 0x2782495c53713b1 0x1262497c1e5078e 0x16c4430887d149e 0x15ac426887501aa)))) (q (q (q (w 0x1cb43518b950232 0x1ed43dd87bd1336 0x24c2d085450c3a 0x21d224cc0bb0122) (w 0x1f9442e856b0e56 0x46442680d510c2 0x274c4cd87a10d46 0x18743da87bb0f7a)) (q (w 0x2ec0488093012e 0x20f443a44998932 0x25c3f2885d0ad6 0x1abc4344961812a) (w 0x16842a2849508f6 0x213406a886112c2 0x274c4cd86a30232 0x24c30e87b50f7a))) (q (q (w 0x255c60d80bb0122 0xec425146af9612 0x18644e581a890d3 0x15ac5a1856692c3) (w 0x25be29b8091012e 0x306c42c83cf109d 0x258242cc537059e 0x2164178898b868a)) (q (w 0x1cb449d896f0b0a 0x1abc30e87bb0f66 0x88458481e103a2 0x185410980950122) (w 0x262c24c82f08c2b 0x18540e88855059a 0x18643dd86d11612 0x1cc433681a88933))))) (q (q (q (q (w 0x128c43041a9868a 0x6a45ca83990752 0x15bc42e895705c6 0xfbc1de85668353) (w 0x217429b8091012e 0x5fe326817e8c2b 0x18ec3cf8b9110fa 0x15bc2b488750c2a)) (q (w 0x6a624c88790352 0x21f2169c64d05a5 0xea443082d3171e 0x1b3c397879f172a) (w 0x6a40f082210da6 0x21d404a8091012e 0x21e42b7885d0ad2 0x78459140978932))) (q (q (w 0x1b3c3bc82208353 0x14dc04a80910e16 0x213204bce13012e 0x42456242d38232) (w 0x1efc3368e128933 0xec424e45698c2e 0x1abe4bf80bc8c2b 0x25e04b856910f2)) (q (w 0x21345758c731405 0xbbc06d80bb0222 0x215416683151302 0x8840e881e103d6) (w 0x25404880931612 0x14c02b809715d2 0x1a7c038807300aa 0x384c385863b0d9e)))) (q (q (q (w 0xbbe0f588548223 0x15c04b85dd15d1 0x1c4039805500a6 0x21d2088c11110ea) (w 0xc4c169469f8bba 0x1a8c17882eb0176 0x18644b087bd068a 0x44443c80910126)) (q (w 0x24e58481d1059a 0x446088898910f1 0x444110809305dd 0x25c57480950122) (w 0x1cc02a805300ae 0x77467d409180e2 0x1812049c0d504d2 0x51c037409588a6))) (q (q (w 0x44606b85fa812f 0x21e404889b110a1 0x18a443c42218ad2 0x194434f42698ad2) (w 0x14c02b822115d2 0x21e4038807300aa 0x214418f82690ad2 0x14e2b488790122)) (q (w 0x14c0108033128d 0x845b1804880ab 0x27244f3405780a6 0x1ce2728ada80e3) (w 0x15746448b6f0f81 0x173448140918a6e 0x22433c83708443 0x10740374269810e)))))) (q (q (q (q (q (w 0x95c127814d0286 0x157c32282ec8287 0xb341008311135e 0x352414d836e85a7) (w 0xbbe1618b8c8537 0x15a630e8a7116ed 0x306c1668d550259 0x24c025831d0356)) (q (w 0x304a34fc0d518b6 0xe43bf46cf8952 0x3172369c845006e 0x21023bcc80904ae) (w 0x1e7e36986510bba 0x1f0601b803505f9 0x271441046f78dee 0x387c3c4879f0dee))) (q (q (w 0x1b2a369c52b0da6 0x27b44108a730afe 0x15fe01b8033006a 0x1bde36989b11071) (w 0x20b41d480e107d9 0x15fc2b7808d1052 0x194442086f7103a 0x20e401b80330072)) (q (w 0x20e453380e18da6 0x2754046457f8da6 0x1b4c41c80e115c2 0x1e264bf88408def) (w 0xfb439886d514e6 0x207437b882d0752 0x38457088290afe 0x20e401b80330072)))) (q (q (q (w 0x1d3c36740e18da6 0xe41d483ed0e4e 0x384418882d0066 0x1b4c3c488388aff) (w 0x26c4539881c8d9f 0x1b4c41c80370066 0x1cc436a86cf8d9e 0x20d43d2839907da)) (q (w 0x20c401980390a22 0x1b3a070c57f01c2 0xbf4410457f8d96 0x15bc01b803513da) (w 0x1b4c41c80e11052 0x20a2070c57f1276 0x20b401c8931162e 0x1eec39686d31072))) (q (q (w 0x38442286190066 0x20b407088451a1a 0x26142b184648aff 0x15cc100897b07aa) (w 0x9fa232c6d31072 0x9fe36988390ae6 0x2ec0cf83f30a3d 0x1a8c2778115022e)) (q (w 0x186c28887bd106a 0xd467883171032 0x384422857f0066 0x20c4369883902ae) (w 0x2ec5c343f388ca 0x14442b1c115106a 0xd430d87bd0d46 0x384422857f0066))))) (q (q (q (q (w 0x2e6c70146cb9062 0xf3c1f986cb1032 0x8042b9846504fe 0x129a13fc6d31072) (w 0x20d4277851f0236 0xfbc288839908be 0x185c3dd872d07da 0xcc01c80f91062)) (q (w 0x46e2bf80e1108a 0x20c42888bf11069 0x2c4c32943f38afe 0x3f40bd80110a76) (w 0xf6c1ee80ff16f6 0xe6422f80bb07e6 0x1a8c1f683ef022a 0x18843dd87bd0e5a))) (q (q (w 0xd401c811b1032 0x1b4c41c857f0066 0x384422827f1052 0x4563698839135e) (w 0x14441cc87a51069 0x185c3dd872d07da 0x20a42bf80330072 0x46e070884504fe)) (q (w 0x20c44d787411a11 0x1b4c41c81150236 0x87c0e882ba822b 0xcc30c87bb0da2) (w 0x15fc0708845006e 0x1a8c2408562806f 0x188440c87bd0ad2 0x15fc0198035006e)))) (q (q (w 0x3844228115103a 0xde01b881c8237 0x9fe36989311071 0x1eec3968a8107d9) (w 0x20a44e786210176 0x20c401b881904fe 0xe408a881d0236 0x3844228033006a)) (w 0x338afe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14942159955973048942596),(5,16980213949),(6,162738928459817),(7,1062978720179380399),(8,13825851550),(9,136905305038960),(10,113262785314974),(11,981874339568910491),(12,981891931754954907),(14,136905305702525),(15,7932955736791659724959),(20,59152836567704570843141095777907113990),(21,188186834760201105790816354310),(22,128651250049133),(23,8892371085556134215816),(24,981896882577490095),(25,1499143),(29,128657222672470),(30,8560329699926010437783),(31,136904634491092),(32,954873082366435352),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(41,17),(42,2804112288977980194825),(43,2804229382568962916361),(46,15089778950057228369924),(47,8744815139666842198179),(48,12544348966810664149065),(49,13135613073079688339529),(50,8892389116447317893286),(51,1139539913106489500),(55,13691617436),(56,1121528264047009864),(57,1531292598487629901),(58,128658363621485),(60,1823983139865886726),(61,68727597834285),(62,11806880069860931059744),(63,14765695129),(64,117111008805013),(65,8855491117548277809188),(66,124829634475365300557201478),(70,1121528263040737480),(71,1851579),(72,5111761502372030161428248958435528),(73,117109935120537),(74,9445818454759481909424),(75,7527145383217088184475),(76,163425616602532670644250787844),(77,16711630906),(78,13893099702),(79,3615953696698321485849),(81,9298280541412453327016),(86,10404224894390134603803),(87,129660319644891343849947155),(88,64079857643127574895984791),(89,106663500800149),(90,106663500800151),(91,569518311907961300728798699603),(92,7158138430403755843734),(94,16712073450),(98,1243008891927830546),(99,84634990354072692666343432),(100,106663500783765),(101,8486524692189158899862),(102,66527702081572),(103,13020618931),(105,14021128846213328314451),(108,116558635663509),(112,2039815),(113,563016481458839637),(117,16322195800373459641581584),(118,10256777031044749778962),(119,873787398823288983),(120,128108541468858),(121,13020651699),(125,3615976216347537866802),(126,968380584794800279),(128,569514685130579025731924459671),(129,963859941059395735),(130,986394981894955163),(132,15704498285),(133,1085494518957400233),(136,959378883366650013),(142,118209916379285),(143,1044962122311262411),(144,72846340826356301461528729),(146,127007888654485),(147,6789226065278635548808),(152,15772475575),(154,128657491107930),(155,3800443657084633423922),(158,563016479982190621),(159,777511577262185825677240156188),(161,8670884048183659585691),(163,873801142919995547),(164,7932973754488771240105),(166,873801142920011931),(167,855785096552456355),(169,986394983572717723),(170,126458267263176),(171,1040442027123564713),(179,126035128790717815796662276),(182,117658147291287),(183,1058448727709327517),(187,1085496715363328169),(188,544985588395810893),(189,140751448293528),(190,127008023158984),(191,139104932946108),(192,1058448729051619482),(195,1697249088413999693830),(197,1270064574820999191),(200,1914073826997075976),(202,824256599485063327),(203,119857237680279),(210,1297054836638056472),(211,119861130461267),(212,129208187412519),(215,88521290514584),(222,626459321662982312292984201284),(223,128451984121095870547787811),(226,75264303209102596143120536),(227,819750801170038951),(228,127558852616387),(229,131956026818672),(230,107603031922717144818294820),(231,1121528263040630937),(235,1315075283132653602),(239,139104396075221),(241,170427993628707),(243,1121523315103826073),(244,9187325323305381281940),(247,255041340828862383156963180548),(248,10846928735012546469922),(249,10847144907794660253730),(250,131957100593242),(251,68310876637340193592213667),(259,1121528814071365686),(260,960756323050513455011801989124),(261,1035923583082487970),(262,1035927981128999074),(263,1035932929870856359),(264,968374536541364382),(270,1333099027826548774),(272,139102851563610),(275,136903896236219),(276,954852741670437013),(277,995412629060599956),(278,1080994218401947820),(279,138554169589873),(285,8892375579808234807432),(287,1914088669464338473),(292,1085496716369977517),(296,68311909709049317496742046),(297,1058459173606678686),(300,6862990531822748000404),(301,1053937981793280162),(304,1342130966160039973),(306,14020939695025690132525),(307,21475205157),(308,846779546229620895),(313,732949363068065809792615391240),(314,102763306844201001368977469),(315,846774597823176725),(316,873799494055248023),(317,129207784325282),(320,127008828465301),(324,846779546229661850),(326,37783396483962196598063108),(330,1062978719843754159),(333,581901641826318762526434058398),(338,279797420276984662688115245060),(343,11216124826914795126824),(344,846779545894019226),(345,72846340749794557503545480),(347,97318457409704),(348,1396146123605008409),(349,117110270623897),(350,14764613665),(357,93700385060214147364872242),(360,828746453202690069),(361,1044962119760928937),(364,118210252169369),(366,136905304703000),(367,1851586),(370,616565171889081057596268675224),(375,14647012062340782800900),(381,11437373169107428753427),(383,1396148323769171990),(384,1062978719843836079),(385,1085494517078352041),(388,69823066997088299727077529),(396,136904701305001),(397,959370087005307033),(401,136904768299161),(405,1121513418626760857),(412,855786745148760218),(415,995399983804268701),(430,139104932946107),(431,139101912670395),(437,12819316918),(438,14429970591),(440,6936818044912614621354),(448,140753663271109),(450,229252805451826),(451,614054529695314457231437742096),(452,128451984265228652957433923),(455,97868414558356),(457,131957100445768),(461,462804790045820195424203785900055544774660),(463,1878118150991347810),(464,7971157823259966379557825250639876),(466,544985588395778121),(470,11953868503918762827842),(475,112163609419970),(476,8707921652069246017699),(477,130306356609221),(482,802216278506893307816316559429),(483,1468220762355195970),(484,1468229558448218178),(485,1468229559387742274),(488,574469165813545554062035067031),(491,75264303209111392236142744),(495,963883583378350274),(496,596758434229925232388486070440),(497,1035945575865450695),(498,130307363242181),(506,128107534688453),(508,72846488535426225875116201),(509,732936674438918812051645431833),(510,140754468937963),(512,1085478024404041864),(514,119861129420883),(523,139104395894985),(525,1085496717980688557),(528,103366375219353),(535,563003835665784909),(536,181425458995269),(538,1040448624260432040),(544,128452353245149422426865732),(551,1612345298024710191),(561,184723389907016),(568,1058449279075770522),(571,1080978823360118984),(577,1540278906216013846),(578,14647124667723489001476),(580,14757800630218742456355),(582,8633950029289935356063),(588,128651250049084),(591,128657222615131),(599,8338770589565932830883),(602,8670771448846790983843),(605,126037305920856830161600580),(608,127008291594418),(618,14430052531),(628,71032730672951778725888163),(636,16980287641),(638,15503909071),(639,968380583385440407),(644,1085478024403820697),(646,3357690272465387986952),(647,1135028616763703469),(653,7859186777094421364898),(659,307037240588836579333829165060),(665,1878059875398467634),(666,99135717566478937183559705),(681,1860034480430342199),(683,1040455772226904233),(684,1751950285913325574),(688,54500619637817563410937466569820864518),(701,69822882502625414641688712),(702,14020489368602487259222),(705,119860593516741),(708,208915598770221),(710,10994705349585723023394),(712,130307900137650),(713,41875732781498108877058659441829363762),(722,484613600270941458166625760434628843405318),(730,13134590733973237112873),(736,126951710763390080584384516),(740,1711436585058869325),(742,2072817),(743,1121528264114495701),(744,21475729453),(761,9150512907099087233144),(762,138554573144188),(764,132506789314720),(765,112162736734356),(766,8633923006041897058458),(767,6899902036567766941757),(771,127008761372871),(775,25692736024507482068238342),(778,120960574890179),(787,932356736383549611),(790,1085496715363246236),(796,1711436585461579836),(797,3449161),(800,14315182367881767813124),(801,117111679975573),(802,127008827957397),(803,14905428604010761609250),(805,1139543212715319484),(807,65894352938469621177688137),(810,14351864145614343290884),(811,1121523315103948968),(812,14499438098204019703812),(813,131955422748872),(814,14647012050793696116740),(815,14794586003383372529668),(816,14794631044877875544068),(817,1841997538375368710),(818,544986138151632969),(819,3449209),(820,3615976216347537907748),(821,623986465153501310516911063122),(822,3547457),(823,227055728476210),(826,3252489),(827,124808261599429),(828,7600905337914900496554),(829,14610163604140780027908),(830,1805968741356404742),(831,14942204997467551956996),(832,574474002033274293251248373930),(833,1751925545827958790),(834,15772475579),(835,1783450743219552262),(836,14905230450025941975058),(837,14646976032994008252434),(838,3320801268126453989382),(839,14351828127814655426578),(840,1747412050193326098),(841,3252501),(843,3186967),(844,6287759919443349746060636824141830),(846,633891798893393730014747500566),(847,963887431735910553),(848,129206912041109),(849,3514649),(850,963875334557728919),(851,3186971),(852,3219739),(854,129660910084843282132140099),(855,16712024295),(859,3350817),(860,126034132625999394608021571),(862,3219749),(863,3252517),(865,71032767683542313959104676),(867,3252519),(872,3481897),(874,3547433),(875,3186987),(876,3219755),(878,233103042428978),(882,231453774987314),(883,3615953696699328118806),(884,3514711),(885,563009331009085466),(886,3449189),(888,3449143),(890,101167352021013),(892,3383611),(893,3416379),(895,3383643),(896,3219773),(897,307032101584110996091390001156),(898,963872587053187123),(902,3984938119419493163028),(903,3416411),(904,229254751731762),(905,3219787),(906,3219805),(907,3219821),(908,881445952067738188455189225500),(909,3252549),(911,3187015),(913,3252551),(916,127558852616371),(917,1657386792527724585),(918,3481929),(919,3514697),(921,3187019),(922,13577312604387992510505),(924,4650206290309080029889496249495130301203005444),(928,8523364144838167945367),(930,4612194975768520573001),(931,3449173),(933,1085496718316200105),(934,8458074320864031215533299314245636),(935,3383639),(936,563009331009085478),(937,3449175),(938,9187537021628080382164),(939,69521352163624641044594840),(940,31133455808768451767771161),(941,563016481123295317),(942,138553096585340),(944,13909980058544228892764),(946,579401881477876986783128281129),(947,3187039),(948,89470250856639041773010968),(950,1058472920455069883),(952,15168192699),(954,18790686725),(955,1603343596327903268),(956,9298217483319544930460),(959,66527366266918),(961,3449191),(962,3481959),(965,3416427),(967,136355548954731),(969,2515296122368746694291070814126084),(970,1603340848153141321),(971,1040455772025462949),(972,33853834118345696089341958),(976,3481969),(977,93700606421159527641382971),(978,14698586308),(979,127558852731075),(980,1603340847884378153),(981,129207784521901),(982,107603253337730456816025698),(983,136904701452472),(984,828760199246659732),(987,120960574922953),(988,26297272892443269691236360),(992,20804198407),(993,1745053),(995,68727060521001),(996,15385147558010427162674),(999,2121042679444720011148966766696292432872984101512196177924),(1001,7707625166739357925527418669416452),(1002,563016479713960013),(1003,127006882062499),(1004,1044962122310951075),(1005,14765695133),(1006,25502392365),(1007,18791727109),(1008,16980287645),(1009,54168495252363428960061456872502403081),(1010,13135613063733839470612),(1012,66528037658692),(1014,130305551278274),(1016,831994842449396930543895257113),(1018,970644126849359521332597170201),(1020,4464526443738176921625),(1022,4612231000717047078937),(1024,139104127639708),(1026,8043600154838470156311),(1028,1058470169930973340),(1030,126458468679793),(1032,846777896559509652),(1033,16712081591),(1034,1040449724711690423),(1035,128656686538949),(1037,15772180658),(1039,1925283),(1041,130305752391836),(1042,1058466873409495223),(1043,227054654545955),(1045,195720318378052),(1047,11476992165),(1049,136903023509662),(1051,1085494518957547718),(1053,1085496717980811420),(1054,544997684567212080),(1055,104466155413652),(1057,9298240005718681542869),(1059,10920801280799883427865),(1060,741804175188427763517168538376223507723271192481854701572),(1061,13134568220373952004117),(1063,11438021781471946563639),(1065,15168135351),(1067,1603350193397932105),(1069,3984938122718229372978),(1071,8707921675710759395486),(1073,1044962120968724638),(1074,69521167556555820678529177),(1075,3800335546501367627784),(1076,117111478837396),(1077,71032915225967506482290846),(1078,968382784556253339),(1079,15705358435),(1080,117111478648988),(1081,68725651243040),(1083,1531274456948449353),(1085,11807213269707332485144),(1087,1711436585126027349),(1166,14295793817),(1167,1751927195095400454),(1168,8560329698827103183043),(1169,13134626769917887266893),(1170,129758144274627),(1171,66527030820914),(1172,68726389317673),(1173,1085496718316462281),(1174,1765436344710070278),(1175,886463599383047497444481114147),(1176,15503909065),(1177,139104396091605),(1178,3615953696698589962265),(1179,3375225),(1180,2547833),(1181,3383607),(1182,3088695),(1183,1607835650345312324),(1184,113262516822174),(1185,14020561426196525269084),(1186,14499483139698522718212),(1188,1067465274222330020),(1189,72846303932862655343345815),(1190,1477227412391010374),(1191,132507057873052),(1192,3615971712746970824724),(1193,9482747978302466097320),(1194,71335294344894647226482863),(1195,15772475570),(1196,1396172513025081385),(1197,1396163716932059161),(1198,3481957),(1199,12581008259530182959129),(1201,3800470670434516787241),(1202,3088741),(1203,3800470677031586553897),(1204,16980353196),(1205,170428262178854),(1206,3984960641266122113097),(1208,1769969080590188548),(1209,1053944575775555645),(1210,139103053717676),(1211,1603335349118509092),(1212,3383655),(1213,127008023060630),(1214,16712081640),(1215,16712081639),(1217,186923084324869),(1219,3473529),(1222,569517405213673166895515369621),(1224,66527702114372),(1225,66527030706212),(1226,1878054926387961875),(1227,14429634631),(1229,3416405),(1230,129205368479907),(1232,66527702040612),(1233,563009333156814868),(1234,3407993),(1235,3121273),(1236,544986138151632964),(1238,4464440851153048338457),(1239,127005875314838),(1240,16711999657),(1241,208915598811195),(1242,3416445),(1243,68727597662267),(1244,68727597662268),(1245,127008023011478),(1246,120960574922947),(1247,208915598639163),(1248,1121509569195131030),(1249,11438062291877287034918),(1250,17181909175),(1251,104466222637210),(1252,16711753897),(1254,140754200436937),(1256,8744810636617775857818),(1257,3416421),(1260,1085494518957662409),(1261,633897843780800335416766169237),(1263,1603418372716699653),(1264,196819494158374),(1265,170438731161638),(1266,110512261275801),(1267,131956832010312),(1269,2941285),(1270,16712007863),(1271,12766061180315008385050),(1272,68727597834332),(1273,1135017065582338117),(1274,23892639749),(1275,8707921653169563066538),(1276,544986138285875268),(1277,16712007833),(1278,17181909145),(1279,175929444237353),(1280,186931338715141),(1282,129208187412678),(1283,126041954721112904031461426),(1284,208915598581789),(1286,23891640325),(1287,118211393167510),(1288,544982289659494420),(1289,116556353429509),(1291,8560329705973458854046),(1292,10330505466592283009044),(1293,121510263562434),(1294,584378730867629649099656249495),(1295,1044962122311327951),(1296,127558852403363),(1298,14228742341),(1299,563000534982959129),(1300,68727597793372),(1302,563012082405703748),(1303,544986138151632916),(1304,127558852632771),(1305,1342104577746755618),(1306,66527702040644),(1307,1603340847549161545),(1308,14315015698961427202052),(1309,7342970121430263954332955709898786),(1310,12617964804669589348377),(1311,68726724976688),(1312,74962256307222364193259588),(1313,131957302050973),(1314,208915598762044),(1315,21475229725),(1316,195720251088973),(1318,13208332681418425950249),(1320,1711436583582261277),(1321,1477228511432826888),(1322,1603340847549096009),(1323,1603340297793282121),(1327,131956831862838),(1328,107605171330660042675683368),(1329,544989436820758578),(1330,1531274456680013844),(1332,544989436686442532),(1333,1531274456680013892),(1334,1531274456545771593),(1335,544986138285875220),(1338,15385643027639401144370),(1339,1414163272303042586),(1340,68725650989081),(1341,1040456322788065464),(1342,93700901641122298884218921),(1343,66524144779286),(1345,74961259975859206551306404),(1346,3615953698347857403929),(1347,14428987415),(1348,8523251547150365376681),(1349,959367886438342792),(1350,215507567648774),(1351,140754200436905),(1352,13208765029733311635497),(1353,1711436585461702748),(1354,1851575),(1355,563016479982395465),(1356,14698586312),(1357,103912238424156),(1358,15503909059),(1359,13624737989),(1360,102767992727026588422127636),(1361,1080980467190964308),(1362,14430052547),(1363,104466222637226),(1364,93699573277390611413786708),(1365,103366643761306),(1366,170982447611963),(1367,1053958868621434964),(1368,1049463522445557957),(1369,1058473471284797641),(1370,129206039650474),(1371,207266331369532),(1372,1878060424416108612),(1373,129208120033446),(1374,170427993702447),(1375,940945655644488539371148222468),(1376,93700237486280254487330902),(1377,963886874597425235),(1378,68727597793340),(1379,175925081923609),(1382,1040455773166624934),(1383,8523251548799699968169),(1384,129208120066218),(1385,136904701190297),(1386,1139539913509134509),(1387,107606205001440830249779268),(1388,126458065084500),(1391,139104060408012),(1393,7932955736791659724953),(1394,255035596881620648934135431172),(1395,14429905049),(1398,14351949740946371952644),(1399,1085494518219350199),(1400,1531273906789957709),(1401,767592345487607828259956736041),(1403,10920801280799883444249),(1404,918837139931873428),(1405,127248593063336578107744306),(1406,6198790603742216781847),(1407,1062978719843721379),(1408,1135043461243666541),(1409,1603340846676647972),(1410,162730875363364),(1411,136355146301539),(1413,1044962122311000233),(1414,176486045114418),(1415,228712847433778),(1416,102266125508775),(1418,107603696140611235883851812),(1420,1261054626854281224),(1422,8560329694978141315230),(1423,140754468823260),(1425,129208187412646),(1426,14765694997),(1427,136355147202680),(1428,563009331613106212),(1429,10330559504839807803414),(1430,131955757547611),(1431,230284051237417362433687814148),(1432,131955623256148),(1433,131956832108628),(1434,228712847466551),(1436,208915598368813),(1437,170428262178838),(1438,1603350193733214249),(1439,777511577262185825678112555031),(1440,1058470172078858445),(1442,16980517051),(1443,544992183720534057),(1444,270248416926629930),(1445,1040455772025577647),(1447,12101392913613734617113),(1448,15772115107),(1449,15772082339),(1450,1477242805352472646),(1452,11584821018158222712851),(1453,6653437517734143589997608339578905),(1454,3121463),(1455,10256777031044749778965),(1456,1531274456948449348),(1458,195717969240100),(1459,120960574906568),(1460,1396163717200535577),(1461,162730875363336),(1462,11807213270257088299032),(1463,963883583579685063),(1464,131956831895610),(1466,11806817019466147758140),(1468,227056332455986),(1469,16980287636),(1470,1324112719359836199),(1471,1603343596932210761),(1472,486442641329258546),(1473,131957100544084),(1474,117661368910023),(1475,14698586260),(1476,1711499812279394396),(1481,121510330073178),(1483,14765695045),(1484,8539877397150623004739092028112900),(1485,127558852329635),(1486,100065961246871),(1487,188180185631299740482142339076),(1488,136901949841574),(1489,21475328031),(1490,1441220603456757785),(1491,16108044518),(1492,968382783750889624),(1493,66527702081604),(1494,209464213651524),(1495,842274297670394025),(1497,14765654049),(1498,13691756731),(1499,2089303612203088261587729672962052),(1502,138554371817629),(1505,1711436585461522509),(1506,209463542431794),(1507,1724175665335251888982071854546948),(1509,208915598581837),(1510,68726724984880),(1511,72846340749790159054356616),(1513,1751954682080706564),(1514,8744716069821761413304),(1515,1085495067035598984),(1516,1531274456545771587),(1517,1062978718233223331),(1518,208915598770235),(1520,1531271707766530077),(1521,1531399801005580317),(1522,1531271707766693965),(1523,1396146124410314777),(1524,7018411948854286449054533474811925),(1525,229256563843149),(1526,170427993702431),(1527,139104932937947),(1529,954870333856481429),(1531,136904701313193),(1534,14647174186978827886626),(1538,1531292598890307604),(1539,1711436583985127484),(1540,1396163716931960857),(1541,139100771614868),(1542,1135009372893061174),(1543,131954214576300),(1544,104465886863513),(1546,1139542662825345181),(1547,128658297126984),(1549,1589427),(1551,860288694569083016),(1552,1711436585126027341),(1553,195721459228708),(1555,896339318498755681022972084266),(1556,175925887229977),(1557,1441290983744348269),(1558,1414184712846925866),(1560,1035952723295060168),(1561,7822248247451828027543),(1562,846769649685340313),(1563,1315105519970877477),(1564,74962256293718161576476857),(1565,129207382008003),(1566,175930249420841),(1567,1531292598890307652),(1568,158331889221656),(1569,14758836437238692413464),(1570,933444572722413705096765423620),(1571,175928102060061),(1573,126457461932231),(1574,17181909161),(1575,1878102211629654123),(1576,11216124833512066236456),(1578,229255422951492),(1579,8523413686633763471555),(1580,195720317820963),(1583,959370086669648025),(1584,1062978719843836067),(1585,107603032057866365325557845),(1586,139104060407995),(1587,195719647174733),(1588,131956831617048),(1590,4612194975768654815305),(1591,1441220607819079721),(1592,69521056876091378421235864),(1593,118209782268057),(1594,1116992771199557683),(1595,126455112409128),(1596,112161730027669),(1597,14429905055),(1600,16712081577),(1602,195720318345284),(1603,126458468679782),(1605,1080966173539803194),(1606,9335043405377187455124),(1608,94909384761421342395818010),(1609,127558851551271),(1610,1044962122311065775),(1611,8560329682881567023240),(1612,1896066026765459524),(1613,97318457401512),(1616,1715922041402204228),(1617,968380583385489559),(1618,175930249977901),(1619,14430101705),(1620,228702109974566),(1621,88521290481813),(1622,103366375350441),(1623,963877533245440151),(1624,64685132308770366667554967),(1625,7896107292886314451095),(1627,112162736603173),(1629,1067474619668471956),(1630,14832804012),(1631,968373986047230101),(1632,107603253283638882507440213),(1634,130304477339796),(1635,1135028614817333413),(1636,16712081609),(1637,130306423758996),(1638,1067456477726613652),(1639,127558852329543),(1641,544994384623083570),(1642,14499483149046451929092),(1643,138553095848023),(1644,1085494517682479270),(1646,7971779290015207694928555800576004),(1647,846777896962171043),(1648,1053959968133062742),(1649,126458199416918),(1650,131956832125014),(1651,1117002666804420677),(1653,1067465274155147428),(1654,195724143730795),(1655,544982289659535380),(1656,8523224525002509721750),(1658,544983389372465174),(1659,1751959080932605958),(1660,8892393620597372215465),(1661,14295597204),(1662,1040456322922389687),(1663,139100770574357),(1664,104465886994601),(1665,8523364136590219919510),(1666,8523364145386782736542),(1668,127006345191593),(1669,5132043901395920207802767006933074),(1672,8523418180336242458772),(1673,1040455773166526630),(1674,9445768903618104672408),(1675,846777896626626708),(1676,127008023044275),(1677,124806919127188),(1678,108863865667638),(1679,3456733936664939808702380907061659251607912452),(1680,12544767872495180750916),(1683,105015575634078),(1684,1080992561818968124),(1685,53171411879867644804934229771493179398),(1686,8707921666914330796190),(1687,230284051237439880431824666628),(1689,1657439569421631529),(1690,229263006474299),(1691,66527634685988),(1692,1117009269243183173),(1693,170435509968951),(1695,118211325837465),(1696,138554572243051),(1697,1080981572541087827),(1698,102265185853589),(1700,13893099706),(1701,1062978719843868847),(1702,138554170458236),(1703,138554573144173),(1705,138552223965370),(1707,8560118013149324796040),(1708,53170661443092616854134032089101680644),(1709,136355549855864),(1710,1711499815500619836),(1712,1121525515335164073),(1713,846774597823176852),(1714,990909029768831124),(1715,963883583378350277),(1718,1053944575775612989),(1720,101167352021140),(1721,8043744286523381202967),(1723,11437945198284961669158),(1724,128656149364835),(1726,7158196988744320671892),(1733,1058467421688979645),(1734,1135024768069632083),(1735,51509126435982978425227172775960117252),(1737,124259243933883),(1738,8707921672961980129438),(1739,16712081561),(1742,594275904210589171461726797922),(1743,544982289659494429),(1745,1761351),(1746,1062978718501462174),(1749,1892515),(1750,3984938120519206076466),(1751,131953609990198),(1753,74960116232682942630133908),(1754,986394981894971547),(1755,106663500767381),(1756,103366375317668),(1760,1441203012076175389),(1763,113811936993429),(1764,138554572243047),(1766,231454446280772),(1767,138554573111420),(1770,128658297225300),(1771,128658297241686),(1773,195724143591492),(1776,8523323606392395554974),(1777,128658296864808),(1779,208915598516284),(1780,138554169589859),(1781,1603410125640269892),(1784,93700237423229859704143944),(1789,153933708468232),(1793,873798943896707223),(1798,10805797016),(1802,14021056788617881100317),(1808,25301065757),(1810,1058458075168858268),(1811,21475229727),(1812,96725281693995599369928735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471972 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24e401987c11041 0x21a2019c0e1108a 0x62a01acc1b01aa 0xde194832f02ba) (w 0x23c201cc70517d9 0x1632070c8fd14de 0x1c4453b832f04c6 0x1e405580a70db6)) (q (w 0x2cec55e8bed0d32 0x14c01986fb0582 0x12e429d84fe814f 0x2ae4ec83d50f4e) (w 0x22fa08acc7511a1 0x46e46888ab12ce 0xfc3d28381076d 0x32f432184a082bb))) (q (q (w 0xc2c35283068317 0xa7e2fb829e84ff 0x2434295811b1219 0x37a44f9854a8237) (w 0x28a21c0cc2311e2 0xcc04c407580ea 0xede14289488133 0x28e21eac05315c9)) (q (w 0x14c4a243ef80a6 0x1196029867a87e7 0x19fa02ec05300b9 0x14c33044b980a6) (w 0xcc02980788ac7 0xcc029867c80f3 0xcc02986628ad3 0x14c01986828aff)))) (q (q (q (w 0xcc02986868b1b 0xcc029892c8c87 0x195601986548cc3 0x196232ec0330cb9) (w 0xcc32f46598066 0x2601980088cbf 0x198e01980530d31 0x25c233dc053165d)) (q (w 0xcc576467d8066 0x1a0e0298bb68cff 0xa602980330051 0xae01980530055) (w 0x1212343c0331519 0x14c38144858066 0x7be02981ee8d33 0x169602980330b49))) (q (q (w 0x1a9602980331889 0x33da146c0530519 0x2f4a365c03300a6 0xcc3cc46cf8066) (w 0xcc34646d380a6 0xcc307468d80a6 0x149e02985268c1f 0xa9601980530549)) (q (w 0x1e4a37bc0331731 0x14c075470380a6 0x826029820881d7 0x1c1602980331a55) (w 0x347a398c03319b9 0x2e7a3c4c03300a6 0x14c0c3479380a6 0x14c2b041878066))))) (q (q (q (q (w 0x14c6ac45618066 0x14c5e347998066 0x14c6c7479f8066 0xcc029839a8f83) (w 0xcc02987388737 0x170602985c08e73 0xe8602980330741 0x3352320c0530c81)) (q (w 0x14c3e9481980a6 0xcc3a647d38066 0xcc48f474d80a6 0x14c2ac481d80a6) (w 0x14c0b345598066 0x20860298d2e82cf 0x1f3e01980530f9d 0x20a601980531091))) (q (q (w 0xbba029c053070d 0x203448140338066 0x2232177cce50a22 0x1e1c3748a3d0a22) (w 0x14ac05b83c3149a 0xe1e2c683ee816f 0x9bc3c946e989ca 0x1e1e1d489770a8e)) (q (w 0xfba406c65d0c85 0xfba416c7dd1412 0x19ba2d6c5af0b5a 0x95c25a45af822a) (w 0x1e3e3c78912896b 0x19ea418c1090c65 0x20e6136883582d6 0xa22420c43b1069)))) (q (q (q (w 0x17844014845976a 0x2f43c748498ffe 0x213629f859c8f1f 0x214650f8c950021) (w 0xaba42ac18706ed 0x315a42cc0790dc6 0x1cc4330485d8a72 0x21a604084a090c3)) (q (w 0xc6a43ac31d1a2d 0x18fc43a4879859a 0x2d2231fc0d512ea 0xb5c13f487d8696) (w 0xb5e1fd889684ff 0xfba1fdc9330c95 0x3bc094491f903a 0x1b1c0f841298356))) (q (q (w 0x2fc015492d8c86 0x24e62ef868c9267 0x240c2ee89b111fd 0x4d24a2cc4d0ca2) (w 0x23fa09ac22106ba 0xd7648085e10d5e 0x5c400b80190191 0x20bc555826901b2)) (q (w 0x5c616782ed05d6 0x240c2ee868511fd 0xd7431486510d5f 0x1abe357835c928f) (w 0x332447f80b711b1 0x22dc4a288a312fe 0xb9435780b791e6 0xc54190894506ba)))))) (q (q (q (q (q (w 0xab45e646af928e 0x9542cd49618b62 0x147404a8447056e 0x240c328894f08e6) (w 0xd5c1ac8bb512c2 0x4d448388a3068a 0x31b204ac94506ba 0xd441a985df0dd2)) (q (w 0x28c28b896111b2 0x71447980b71206 0xc5435788e7012a 0x228c3fd89470642) (w 0xd7409a8907128a 0x204c4b08902812b 0x4d648389451146 0x173432683fd0179))) (q (q (w 0x4d61a2813506bb 0x14ac1fecda312c5 0x25fc4fe88ff016e 0x241c4b089030ca2) (w 0x22dc04a809b068a 0xd744a288a3026a 0x5fc3e38906826b 0x251445185d91202)) (q (w 0x4d609a80950136 0x204c45b83fd016d 0x27f44bf88ff0a56 0x194404a809b1146) (w 0x2564a281351206 0x1de205bcca1137d 0x195c2c041358a7e 0x25430b890482ff)))) (q (q (q (w 0x4862bc812087fb 0x18cc46c843916b5 0x1740d284e51262 0x1c8c47f8c3d06f6) (w 0x1dac15185e50d6e 0x1fec28c868d0ede 0x19b43dd872d11e6 0x1ed44da8a090f7e)) (q (w 0x193604a89050c36 0x186c3da89b51795 0x312357c095120a 0x8641628a2f022e) (w 0x78c17e82f90cfe 0x1ef435187b31276 0x186c3df866d06f6 0x155449888fe8d6f))) (q (q (w 0x6dc4d688d9078e 0x1a2406280070376 0x254482860b014a 0x1ed451787c911e6) (w 0x241430d87bb0f0a 0xfcc39084b9012a 0x1ba63fd85630d2a 0x8640df858b0489)) (q (w 0x2b9c4468dfb0436 0x1ba4304860d0cfe 0x1eec31986b7116e 0xdec03b87bd0d46) (w 0x158c34a83ef0dae 0x6241bb834b0d5e 0x26d450488f3031e 0x19b461e87fb0f6a))))) (q (q (q (q (w 0x254482861b0f7e 0x5c61898170837f 0x37ec089821b1095 0x84c45b8171111a) (w 0x1ef435189d30916 0xd141bd818f0c62 0x6241bb834b1192 0x19b43da8517037e)) (q (w 0x254482861b0f7e 0x85430589a082e3 0x63c0b882fd05f2 0x6fc1bd83770c62) (w 0x1ecc49d85170312 0x241430d87bf0cda 0x6fe3268171812a 0x8de11b827d0471))) (q (q (w 0x8e61e9846b080d 0x153a122c4b90dc5 0x74413ec61912ca 0xc5c701830a880f) (w 0x2d0420f84ce88d7 0x2600486468c9b 0x1bac3e584c90dc9 0x136441846b797ba)) (q (w 0x65e0b981968dd3 0x71a0e0c1c10415 0x257c24a41c78532 0xcac2ba8dce8417) (w 0x184a3b5c1e713f6 0x15dc6e743e587ca 0xc8e3b58ad30646 0x1cfa038c3e700e1)))) (q (q (q (w 0x1dbe231876b80ba 0x2e1c61d8dab0101 0x17d42888cd71726 0x1ad23bcc8fd1b9e) (w 0x173c6e7484b8ad2 0x1de64bf85cf8ef2 0x173a4a2c6cb07dd 0x32042e749479026)) (q (w 0x257c3ac88ac92bf 0x14ac191889711fa 0x251c4608779121e 0x12cc3c28a908eb3) (w 0x1d6429582f70de6 0x1de448781eb11c6 0x35324afc9471182 0x257c16088d305ca))) (q (q (w 0x194431488c1115a 0xc8c4a385cf0ef2 0x25f42bb88e30eb2 0x33242e742e58b9e) (w 0x254404a42e585ca 0x23c4487803f0a56 0x19f4330432385ca 0x145c3dc85cf8bbe)) (q (w 0x26c47e8d8d126a 0x27cc40782270eaa 0x25fc2fa891911e2 0x22b402188c105ca) (w 0x82a3acc89711c6 0x14bc33e83cb017e 0x190c320872310b6 0x145423d86610b1a))))))) (q (q (q (q (q (q (w 0x143416085110bbe 0x234a3bcc47b0086 0x1d6404a8779011e 0x24642fa88ad0a6e) (w 0x203c2a8897f1362 0x238c17288f113e6 0x1e1a3acc8c1112e 0x1dcc17b895903da)) (q (w 0x19bc06186ef09b6 0x203c1918711026e 0x25423d890f0a56 0x23c44f988e3007e) (w 0x32046e7432385ca 0x1d6449ac8ad10b7 0x1c9c4bc8a4c928f 0x6421e0c5350782))) (q (q (w 0x12444b687490872 0xf04286802b09b6 0x251c02181eb10ce 0x25423d8323058a) (w 0x1d64487803f0a56 0x23c44f988e3112e 0x18aa0c8c8c105ca 0x84c19089fd12a6)) (q (w 0x1d72191c9350322 0xc8c4bf83c1839e 0x2cea21cc4bf0322 0x1d1c378849505a2) (w 0x14d642581a485a3 0x1c9e1bd8a470a2e 0xab42ef82d10e16 0x27cc2c9875511fa)))) (q (q (q (w 0x84c028810711e2 0xb044bf89190642 0xb4617282270136 0x241c16881cf1b19) (w 0xc844bf862b0872 0xc8c0c888c105ca 0xb4456988ac85a3 0x17d20c8c1910646)) (q (w 0xb9401f897f12ae 0x17d2168c191059a 0xc8e0c889c50ca2 0x7444e2865105ad) (w 0x14ac25d86cd18e2 0x64418a89f308f6 0x25417288f1121e 0x1d7221cc85b05a2))) (q (q (w 0x2ec10583bd097a 0x11ec4f98d711866 0x25418a88f1112e 0x22b417288e305a2) (w 0xb3419184391ac2 0x2fc32a420b8322 0x2d9424a85310c82 0x274c4cd84bb1606)) (q (w 0x74416b850d0d9a 0x246445680430416 0xc5421c897f1ac2 0x11ec0c889f3101e) (w 0x225c19182d1012a 0x64647182e511e2 0x642105c1f90969 0xb440c883c11b2e))))) (q (q (q (q (w 0xe8c29785468323 0x5360a6833c85a3 0x64405189c90321 0x33240c842d785ca) (w 0xb5e1ae819185ae 0x276a172c2a506e9 0x2982191c51d0896 0x1bdc321433d8556)) (q (w 0x10e64df809a8783 0x125a225c41117d1 0x1a5225ac0270046 0x28a25dc0c50cbe) (w 0x2672051c9c91992 0x28a106c20d041e 0x1982107c62f0916 0x1d1c2e085df0a2a))) (q (q (w 0x6ac07a812e8b27 0x166464d86048beb 0x25b432789088cab 0x236a327c109182e) (w 0x2fc061889d0052 0x1041d183ab0752 0x1f2c37687470922 0x11ec245887f1346)) (q (w 0xa54300402989ba 0x83c32780290b42 0x11ec32889fd151e 0x25fc01f809509ba) (w 0xb0c3cf42958916 0x2fc06186e51162 0x1042a083a90b7a 0x1d1c4ef84930922)))) (q (q (q (w 0x11ec107848b0dda 0x235a020c09509ba 0x145402a46018a22 0x1d2439683f11412) (w 0x16ec30083a91a42 0x1043e58c0704e2 0xfc04a84dd13fa 0x25fc10786510916)) (q (w 0x10422f817a8083 0x21c04a8a8f0052 0x122c4bf803f0516 0x156107865113fa) (w 0xc544e081030161 0x122c14a8055059a 0x22c32889fd151e 0x40425b4103810e))) (q (q (w 0x83c08189c50966 0x22c4bf865113fa 0x64c25b4087810e 0x1952080c17b0a4a) (w 0x40432780290b42 0x11ec4fe8a8f041e 0x122c01f809509ba 0x40e043897f0ca2)) (q (w 0xa402085e5190d 0x19444fe8a8f041e 0x25fc245803f012a 0x7141a5809a8083) (w 0x1f2c6038831068a 0x137432889fd151e 0x25fc245803f012a 0x303429586f68327)))))) (q (q (q (q (q (w 0x18bc6038345038a 0x11ec32889fd151e 0x122c01f809509ba 0xb04441429592fe) (w 0x16f4295839b0dca 0x83c04d8df1104e 0x122c01f809508f6 0xa52292c6f10e8e)) (q (w 0x1e6c2f385250f8a 0x25fc2f486430afe 0x64c32889fd151e 0x22e214ac1090b0e) (w 0x1794147829110fa 0xf5c04d897f052a 0x19444fe8a8f0212 0x209c59e839a852b))) (q (q (w 0x11ec44188991172 0x83c04d8df1166a 0x1bc43a389fd151e 0xa5443f89b50f8a) (w 0x1040c986ed13be 0x440c2862508be 0x40c239808708da 0xfc04a8651138a)) (q (w 0x318a1cdc48b12fe 0xa541cd83d710de 0x1040c986ed13be 0x11cc2368011030a) (w 0x18944e2810308be 0x1944547897f13fa 0x193a043c087041e 0x25426e847b0a7e)))) (q (q (q (w 0x83c245897f007e 0xadc287851c8207 0x10402a845f0c0a 0x18bc01485a10c4a) (w 0x25fc01f8095151e 0x83c32889fd0916 0xc5405880ca8053 0x25fc24581030052)) (q (w 0x184432889fd151e 0x11b46184029810e 0x27f410786510202 0x25fc3288029010e) (w 0x1062888ce28053 0x29d448840558396 0x2cec160852d0dde 0x89c072809b1b3a))) (q (q (w 0x224c45e81cb11f2 0x21e014848b0026 0x2462b8864d0121 0x244440895b1141) (w 0x29d4377870918de 0x21c014820f0c5e 0x89c04d82c1007e 0x19b417240918916)) (q (w 0x145c3e884e709ca 0x22d460689b318da 0x18bc04887e71162 0x89c04d820f010e) (w 0x246014801d0916 0x69c26e85110cd5 0x18bc2458091012a 0x252048c087041e))))) (q (q (q (q (w 0x28417c40b18a22 0x190c32e84970143 0x14c429785930de2 0x1f2c2ef85150c16) (w 0x16c41d4887f145a 0x2c445a88d70fee 0x122c04a81a709ba 0x1f1c45040b1841e)) (q (w 0x97c0eb8b028197 0x31bc1bc8b750d76 0x209c336858d0652 0x177c0c386ed0df2) (w 0x1f2c3e287d10a2e 0x11e41a589b30dd6 0xe1a081c5b10582 0x61e594851703aa))) (q (q (w 0x26c065820f0205 0x61a081c48b044e 0x31b42ef84e709ca 0x303444c85b10752) (w 0x32c08187e71162 0xfc1138bf70136 0x24408383210162 0x83c317848b010e)) (q (w 0x23c5c44087952a 0x279a048c4dd0052 0x137443b410394da 0x1cf465283f2830f) (w 0x2e9461f83ab08c6 0x22742d882ad0e56 0x12d40c3888711be 0x11ec26e81031362)))) (q (q (q (w 0x1e84336820f0052 0x1f2c3e687d10e8e 0xa404381cf0122 0x1d5400e4091841e) (w 0x21c0488095007e 0x3392043c0290916 0xbb46db8511096e 0x20c41a2853f0a7a)) (q (w 0x13740438611180e 0xa4245803f012a 0x1f2c3a381028123 0x25426e847b041e) (w 0x40e014848b007e 0xc7c5c481c500a9 0x301c4188091068a 0x25426e80290206))) (q (q (w 0x7202ac48b007e 0x15429b801d8052 0x3246884055810e 0x11aa048c53b0a72) (w 0x160468d80b1044a 0x14f429b80c9007e 0x73c315801d0a7e 0x184402a83210026)) (q (w 0x83c2458029010e 0xa608f8b6e803b 0x1562e882670199 0xdd2043c3a91321) (w 0x145c5358631103a 0x1efc33687b51336 0x2f9c34640b18c3a 0x22344648b690582)))))))) (q (q (q (q (q (q (q (w 0xd441f74103916e 0x47e2f586350b1a 0x69408f829315ed 0x1b443da89b5055a) (w 0x61e0c486190f76 0x8601080250445 0x37020c9c5b70e69 0x61c23141a786a6)) (q (w 0xfcc39586b30e7a 0xdd4652837b0c62 0x19b40108193034e 0x1eec3df87a10da2) (w 0x29fa010c619055a 0x1acc5b6418783d6 0x64e1f783f3103a 0xfca0e2c7bf0cda))) (q (q (w 0x72e3fd88e709ca 0x138426e87f307e5 0x7416b41cb8396 0x2302112c8b3041f) (w 0x136431f8399145a 0x22e4295807f0946 0x188c2bb8bf7117a 0x89406a89fd13f6)) (q (w 0xcac2ba8a5e852b 0x27ec112829503ce 0x26c46408a5e83cf 0x14442608094852b) (w 0x15bc49888b50e52 0xb9616b801d1166 0x2a6445a8511116d 0xb9416b801d1166)))) (q (q (q (w 0x7445982e5011a 0x3472172c97f05ae 0x57445b85111a2a 0x36bc0f38651139a) (w 0x1e6218fc2e51172 0x624376866d10ae 0x26fc43987cb0fa2 0x14f404788af181a)) (q (w 0x220c3f38929063e 0xa5444c852b03ce 0x19444e688b1040e 0xb9445c862f1b5e) (w 0xcae28b8386863f 0x1f9c45b84e109c6 0xa5444c85e51252 0xc7c26c8757116a))) (q (q (w 0x19444e681e7044a 0x79e17288b91b5e 0x2e1c0ae82e11035 0x194431489cd03ce) (w 0xb9445c8daf040e 0x24b20aec2d7044a 0x79e29589e1089e 0x157a103cc1b04f5)) (q (w 0xb6c2744225860a 0xa563ea838684f7 0xb8624a8d9f0189 0x18e2172c0e905f1) (w 0xb92182c4e717c2 0x12e42d286c114c2 0x1ed44da8588863f 0xde604a89050c2e))))) (q (q (q (q (w 0xfbc2ef85170b19 0x1cc3fd83790737 0x26d44cd8305080a 0x16c447986170f6a) (w 0x1e4a182c095120a 0x12446cf85310042 0x18d41d48a3704da 0x34c4cd87fb00c2)) (q (w 0x25448289d3136a 0xcc33740218b62 0x9d2030c3a30a86 0x151456242758a8a) (w 0xfbc0588095120a 0x2414562826f0ff6 0x9d40df80b1812a 0x1ed44cd87930cfe))) (q (q (w 0xfbc04a89050c36 0x20d2137c7fb04de 0x151c3cf837998ce 0x182c0db82c513e2) (w 0x274c13685b10ff6 0x25448286190f6a 0x7ce62c81f288bf 0x10c42c781b50481)) (q (w 0x10ec1f786d70e66 0x308c415852d0bb6 0xbda120c5b11526 0x190a25acc590586) (w 0xbdc5f6873917fa 0x182c22f85488983 0x9042ef84b50982 0x16c455b835306a2)))) (q (q (q (w 0x26d44e987fb051a 0x1eec3d087b50f16 0x241430f87b31276 0xa362ee8241812a) (w 0x117e04a89871209 0x16c401089d31605 0x163410440218f6a 0x8430b42098bbe)) (q (w 0x13064de88688043 0x20e2287c1d91145 0x16ec1f94525946e 0x9d416888288adf) (w 0x24143fd80b103a6 0x17942b040b1812a 0x149461142758786 0x24040848831148a))) (q (q (w 0x274c42b89b50ff6 0x25448286190f6a 0x1064313809685a3 0x95412781430022) (w 0x50e7128598812f 0xb5433c81970685 0x106629b8852832f 0x21a2292c10917b9)) (q (w 0x282414a45718c2a 0x25448288f30ff6 0x78466780848aef 0x35cc4ad82fd0c1a) (w 0x1ecc49d869f111a 0x22dc49888f307fa 0x147c2d08d32810b 0xdec1a2819f0c92)))))) (q (q (q (q (q (w 0x19b4156850313fe 0x18643dd87bf0f42 0x25448284171206 0x10ec6ed8a828b03) (w 0x1d8431a8835068a 0x26d43ee89d311ce 0x241c30c87fb0f6a 0x1f022c4c095120a)) (q (w 0x2dac1bd81a5021a 0x1b4c15086b5160a 0x16ec2d386030ac6 0x388460d85890b42) (w 0x19b449085170fba 0x11d44da86d11276 0x1ed43dd87b30f7e 0x241c14686191206))) (q (q (w 0x1fec04288a30b02 0x239c49888f30aa2 0x21604a8905116e 0x228c1208581120d) (w 0x2142b585731206 0x2164738551116e 0x2afc0ca850f04a1 0x14ec10284691192)) (q (w 0x15c4290851d1366 0x1ed426c89b5059a 0x117c30c89f10f42 0x1fec48386530b62) (w 0x254482890307ce 0x9061ad82d2821b 0x15c2128cb2303e9 0x140c2b982011736)))) (q (q (q (w 0x117e10285708543 0x67c2b383f70a3d 0x9442b8853b06f6 0xab43df866d08be) (w 0x140c15088a30c32 0x2544828903021a 0x20aa086c08511ce 0xb44188a451082)) (q (w 0x25448287fb1202 0x2f743b888c8805b 0x241430c87b5136a 0x16841f04251812a) (w 0x1f74016853704a2 0x18643da89d3136a 0x11d44908095120a 0x239c20b89070ad6))) (q (q (w 0x1f740164251821a 0x18643da89d3136a 0xb4a016c095120a 0x24044d38a45068a) (w 0x15ac48382510e96 0x2414042810d082e 0x20e2042c8e7012a 0x20c46118a4518ce)) (q (w 0x26d44e987fb1202 0x25448286190f6a 0xed43618142821b 0x2b1c39c41438762) (w 0xef42aa844f042a 0x13406b81430802 0xbac6dc82f11146 0x1ed429587fb03a2))))) (q (q (q (q (w 0x19b43dd87850f42 0x105c48386190f7e 0x22342c38095120a 0xe120a1c2d50636) (w 0xeb400280070d1e 0x17438e81430a96 0x28a42d085bb07de 0xd4c1a888c906f2)) (q (w 0xf9c3fd83450696 0x18643da89d305ea 0x21447f852b021a 0x239c20b8907120a) (w 0x388433d4005812a 0x18d44dc85bd0b76 0x18643da89b5000a 0x241c04a89050ff6))) (q (q (w 0x240a002c8e7082e 0x21447f80050bba 0x23240b7862c800b 0x147c0cf83770696) (w 0x105c48384750ae2 0x166c29e8030821b 0xb3c127841b06e2 0x26fc2e283451192)) (q (w 0x13642808cbd0c6e 0x19b42f08901021a 0xff43da87bf136a 0x17744818417120e) (w 0x239c04288ff000a 0x22c2ff89b8800b 0x166c308853d0852 0x1714036824f0836)))) (q (q (q (w 0x24144db88c88063 0x26e44824085812a 0xc4016410d812a 0x25448282f5010a) (w 0x166429488568063 0x1ed42e2824f13a6 0x1fec41a8619005a 0x254482800511b2)) (q (w 0x19ea0a1c03104ba 0x1ed471089b51bce 0x24143fd861902df 0xc6018825d012a) (w 0xc41a581431191 0x26d437d82648063 0xd2c30c87b502de 0x1fec46480850582))) (q (q (w 0x18d2042c095120a 0x5bc4da866d0ba2 0x4340a1c7b50f7e 0x376c178410d8ff6) (w 0x10b421d806f01ae 0x239c3fd8631106a 0x11520b7c351068a 0x11cc040841d124a)) (q (w 0x32f406b806f0c5a 0x18cc2d0802d0942 0x274c167810d02de 0x2141fe87b5136a) (w 0x239c4818031197a 0x2162e689068063 0x239a018c9030062 0xc414689070fc2))))))) (q (q (q (q (q (q (w 0x2fb40ad82a4821b 0xddc1ba8a770582 0x2b7c1a288c9085a 0x434400806718ca) (w 0x24ec33685d91202 0x1efc4838b930df6 0x186414687b50f66 0x241447387fb0062)) (q (w 0x1445454031812a 0x68c44683130126 0x141a48377033e 0xc445b82cd11ce) (w 0xfcc2968a56821b 0xab413a82a70da6 0x1eec39687b513a6 0xefc20a415b8c32))) (q (q (w 0x17b45aa84eb0882 0xabc3f489b30bde 0x1ed44da805b074e 0xa3c30c87bb0e5a) (w 0x97c616854882df 0x5bc1f782670ba2 0x1ac436f81a502b6 0x163434687130e2a)) (q (w 0xdd40c48687051e 0x1ed437d89d306ee 0x56e30c87bf0cda 0x177c48081df1205) (w 0x44a0b7c58d0d96 0x9460c4818f164a 0x77c2d0882b1201 0x1cac61b41df8c96)))) (q (q (q (w 0x190423085470a9e 0xfbc1d381df1206 0x2234128816f0d76 0xd1c18d89071726) (w 0x4340ad83450696 0x274c3d086a30cda 0x1ed43dd87bd0f7e 0x239c3fd82cd0c32)) (q (w 0x2544828031116e 0x20a086c00511b2 0x36e45ea81d10b8e 0xd6c04a89050622) (w 0x19c2e381108107 0xab442381f503a2 0x223436880831146 0x319430c831b0f76))) (q (q (w 0x236404a890506b6 0xc445b82d5000a 0x241c5a289031726 0x20e08688c911ce) (w 0x22da088c1430c6d 0x20c01680310832 0x31a016c10d1192 0xdec44682af0086)) (q (w 0x62434986e30636 0xd4c3a684650972 0x1ef435188e70ff6 0x26d43ee87bf0cda) (w 0x18642f287b517d6 0x4442ee8095120a 0xc445b82d50ff6 0x1ed44da810d1192))))) (q (q (q (q (w 0x241400288d90c32 0x1604188ff012a 0x1fec00283450221 0x241430c87b5136a) (w 0x160168083012a 0x18dc2e881cb0d0d 0xb61bb863506ea 0x1b8428c80771c51)) (q (w 0x1abc1f783f30ece 0xb41a887fb037e 0x26d43df866d1412 0x14245861b0f6a) (w 0x3022018c095120a 0x1f542bb81c50526 0xd4401884a90a2e 0x122c3fd8a09005a))) (q (q (w 0x1ecc49d87b5136a 0x1430d87bf0cda 0x240c0428095120a 0xc61108906805b) (w 0x1de0168ae7116d 0x29a451b81b304dd 0x241430d87b513a6 0x15c6fd4083812a)) (q (w 0x20b402bc58d037e 0x1dfc22780830fba 0x1a8c3dd87850ff6 0x1ed44da8a090f7a) (w 0xc400286af0c36 0x24144798077111a 0x15a041c52b012a 0xf9c3ee882d0bca)))) (q (q (q (w 0x28243de86a30ff6 0x1abc30d87b5136a 0x1dc4468031000a 0x15e04a890511e6) (w 0x108c00a8d4b1a01 0x3fc07e853d0b2e 0x6c40e988a3097a 0x29a451b85a104de)) (q (w 0xef402b88d905a2 0x28244e9852b0106 0x241430d87b5136a 0x1abc01688b7012a) (w 0x564798031000a 0x9bc3a581d31145 0x274c5348a3705a2 0x186c3da89b51412))) (q (q (w 0x236401880050d5e 0x23cc00a88ff15de 0x241401688b71206 0x1fd44514057812a) (w 0x240405f874b0cfa 0x15c304852d1422 0x23fc57788d90752 0x1abc03b888d002a)) (q (w 0x1eec39687fb11e6 0x22dc01880050c36 0x2544828903005a 0x2c1405881c4802b) (w 0x15440b887dd0aee 0x1eec36889d30ff6 0x1cc25489b51412 0x1ed44cd801508f2)))))) (q (q (q (q (q (w 0x228c01880050c36 0x1d3202bc095120a 0x2bdc02b40778a2e 0x20740e2874b1146) (w 0x1f4c47f82931202 0x20b428b80770aee 0x12a423c80730fba 0x26d43688a09002a)) (q (w 0x186c3da87bb1336 0x22dc48280050ff6 0x240c0188095005a 0xb60028305002b) (w 0xd84018c0bb10e9 0x15e26c896914ca 0x23242ef851710c1 0xb448387fb18ca))) (q (q (w 0x19b43da899b17c6 0x23cc00a86170f7e 0x20e04a8905000a 0x22dc4028b3b1191) (w 0x15c0ee8db90bf6 0xd8428387b31276 0x2ec016890712d2 0x1447984d914ca)) (q (w 0x88a02bc7b51336 0x310405f810f0056 0x15c45182ad06f6 0x9741d183f30d66) (w 0x13644b489f914ca 0x241c3fd8be30106 0x1b443da899b005a 0x185c3df866d0f76)))) (q (q (q (w 0x241400288f3002a 0xb2432e4057812a 0x20e41387110c86 0xc7c30582670eed) (w 0xc7445b888d12b6 0x274c3fd82130622 0x266c5f187b31276 0x16843df866d0f6a)) (q (w 0x23cc00a861700ae 0x21604a8905000a 0x152451b82670edd 0x37c0a080ae8163) (w 0x1cc4057c1a5017e 0x198435586b50cba 0x177c28b85690c86 0x2c430585310a5e))) (q (q (w 0x1fec156872b06f6 0x1eec3d089d30f7a 0x19b43da899b17c6 0x101402b85a10f7e) (w 0x1447980150c2e 0xdea058c095120a 0x1ad432e8731015e 0x190c33082a50d56)) (q (w 0x14bc2ef85170ad2 0x1ef43fd860b0a62 0x19b43da899b17c6 0x5430b84050f7e) (w 0x254482800511e6 0x299437a88b6815f 0x7441338527063e 0x228c04280af0a92))))) (q (q (q (q (w 0xb43fd8be30162 0x24ec3da899b13a6 0x185c3df866d0f66 0x254482800511e6) (w 0xbe202bc0570b42 0x36e461a88b7100a 0x240430581d100ce 0x29242a3854f1146)) (q (w 0x274c3d0893b0e56 0x1eec3d984d9086e 0xeac30b89f90f6a 0x1447980150b66) (w 0x10b40058095120a 0xb6016890700ae 0x30d46758c0b0205 0x1f940e880bb0bbe))) (q (q (w 0x20042e3863d1606 0x1ecc49d899b0b42 0x1ed44e98b7f1202 0x5404a89050c2e) (w 0x6346484057800a 0x192446483451272 0x12a458f805718ca 0x2dfc48086fb005a)) (q (w 0x241430b87b513a6 0x15e0028015012a 0x7740de8d190965 0x15c26c89690a0e) (w 0xea45bf89010a6e 0x236430b87b513a6 0x2414002802d1262 0x1202bc015012a)))) (q (q (q (w 0x5404a89050042 0x24c446c8057120e 0x93c4b44005805a 0x23fc2ee80148043) (w 0x389c49c4005800a 0xab401684a900af 0x5430c87bf0cda 0x144518095120a)) (q (w 0x561ee8564800b 0x165422d886d1555 0x13fa016c53f0a7a 0x1a4c1704085954a) (w 0x284204ac4650f3e 0xf2a057c6090a86 0xc33140b18a5e 0x4fa063c2c1014e))) (q (q (w 0xdcc35483f304be 0xa4c17e40df8d0e 0x40e34b858d16be 0xc3a050c0a50141) (w 0x14e424680fd1a06 0xb5442989570a76 0x43e29f8c60821b 0x2e0a088c09b11a1)) (q (w 0xd740c88813003a 0x204c59982d512ae 0x4fe1ae8191003a 0x2e844e08299032d) (w 0x234653883306ce 0x506409813f18f6 0x50e18c8c8105dd 0x195c0a0881305dd))))))))) (q (q (q (q (q (q (q (q (w 0x50609f81410286 0x18aa0a1c53f04f5 0xb5430987a51562 0x210a0adc13f0282) (w 0x4fc0ad862b0aea 0x56e18a814117de 0x5040ad84ef1049 0x1114252413f827e)) (q (w 0x16545558bb5088e 0x166c6658bb48283 0xcc40f4415b9556 0x1a840a0815b049e) (w 0xb3c40d8b51011e 0x160c22384a48283 0x3334037415b8852 0xccc0ad859b1996))) (q (q (w 0x2d440a980b3028e 0x50419b83351036 0x1ba0a0c13f013a 0x128419f8141107e) (w 0x111c2cd41478282 0x12840a3815b88a6 0x5be5da89f6828f 0x1bc0b78287154d)) (q (w 0x56e0a0833f02b6 0x3cc2cf838d0939 0xd0a0adc15b0c22 0x51c0ad881b0166) (w 0x32f2059c141133a 0x206c43480b3049e 0x2ce1678141133a 0x19820a0c0e70cf9)))) (q (q (q (w 0x11cc08041478742 0x27f428888e507ae 0x89c0028b310ca2 0x40616b801d0166) (w 0x2cc080868511d1 0x26c4080c2d7003a 0x5be6408b3282b7 0x74059810102b6)) (q (w 0x2f605e80b385ae 0xaf41bd410192fe 0x5be107816e82b7 0x1c404641718202) (w 0x1c60b881011902 0x2cc16b801d1ba9 0x1bbc4f141718202 0x21bc0ae81eb073e))) (q (q (w 0x17340c88109027e 0x2f40808de302e2 0x51a0cbc0710166 0x8541bd8a470312) (w 0x1ba0a3c5490a8e 0xed42b8836d0672 0x35c4c68cbf173a 0x1364250849d00fe)) (q (w 0x51c4ae87cd0c66 0x12dc25980db05fa 0x2c3c0f18c3d058a 0x21bc1cf86ef0e12) (w 0x21240c881710212 0x65c48485e30b9a 0x4046f1813f02ba 0x1c603880b3017a))))) (q (q (q (q (w 0x1e920a3c03308c9 0x144400284ef0d3a 0x27f460b888f01ca 0x194464089cd114a) (w 0x23d4059813f02ba 0x4045d380710202 0x27f43b241918166 0x305c6eb85e1114e)) (q (w 0x5743288c811992 0x1c408080b3027e 0x1c60b880bd0322 0x1d5a059c1c304b5) (w 0x10e205ec4a1023a 0x2f44da84d900e2 0xb5c17a82c1161e 0x33244bf80710136))) (q (q (w 0x26ca05ec6510c52 0x25844408b6916ba 0x2c346378c768203 0x57416082d71262) (w 0x476038809b062a 0xb5c08e81010195 0xc540ae83210136 0x59406f40cb80e2)) (q (w 0xddc28b8511087e 0x1c2c5ee8b8906ea 0x1bbc37889b50df6 0xd2c40388f90f46) (w 0x37e038809b05ae 0x2f745c4843f0f31 0xddc61e89b50342 0xd2c06f8b0d161e)))) (q (q (q (w 0xb5c16e88071152 0xc540ae82c10642 0x32a080c0710136 0x26c16b81010696) (w 0x25242cc40cb80e2 0x32f428081db049a 0xf3413c849d0a7e 0x12cc25b84d507ea)) (q (w 0x18ac5d380f105de 0x32e03880cb0f5e 0x4c06f817f13d9 0x2a62009c0cb011a) (w 0x258445040df8196 0xd2c06f80050a22 0x234038809b05ae 0x12009c0130196))) (q (q (w 0x272454c80cb8a22 0x23467240df8026 0x4c06f89b11392 0x2cec57e8ac08027) (w 0x26c0ae82c115e6 0xd2c3cc408d80e2 0x1fdc46b888b10ae 0x145459c852b1142)) (q (w 0x3c40028c870a22 0x1bc44e989b50e16 0x57405e808d0dde 0x18a44e688130642) (w 0x25fc3288c810c4a 0x1c404d82d70026 0x2364b088ec8027 0x74472803f0195)))))) (q (q (q (q (q (w 0x23205ec01305ae 0x26c1a580bd12fe 0x74009889f00e2 0x365c0e740bd85ae) (w 0x16ec28a87988197 0x24a437887510e16 0x5740028aa903d6 0x25fc409803f11d2)) (q (w 0x1c404d834b0fe6 0x18bc05180cb1112 0xb5c00e889f017a 0x26c1a5808d0026) (w 0xb5c00e889f00e2 0x26c40b7401d8026 0x14d2009c013003a 0x1c2c523837b0a2a))) (q (q (w 0xfe3088090803b 0xc8a038cb670b35 0x1e7a046c0130ca6 0x24624884930186) (w 0x25e2cc80970b2d 0x315204dc0f30299 0x11bc20140a38732 0x14bc2988788817b)) (q (w 0xa6014855c8187 0x21a2065c0130235 0x2b206fc0810456 0x1fda056c4cb031a) (w 0x3c601387f313f2 0x232a079c1d903ed 0x4c2c241018efe 0x476009890c8237)))) (q (q (q (w 0x23ba09fc0131129 0x4c47d414d8026 0x5be00988e082bb 0x245a0b8c0131235) (w 0x4c45f417f8026 0x65e00989128323 0x22aa0d9c0131015 0x4c32941bd8026)) (q (w 0x70e0098324837f 0x2a0a0e2c0131871 0x4c6ad41cb8026 0x77e0098a40839f) (w 0x29f20f4c01315f5 0x4c2f941f58026 0x83e0098b0083ef 0x34e2110c01319cd))) (q (q (w 0x4c58342278026 0x14e00980528457 0x36ca08ac0130229 0x4c2d7424d8026) (w 0x4e0098b2684a3 0x15ec11b8c0f1511 0xc3212dc20102ae 0x135c002425f83f2)) (q (w 0x184468980ce84cb 0x252a137c20119e2 0x15cc678825b0566 0x134c002415782ae) (w 0x9ee267800484eb 0x96e025857304b5 0x55a137c0f904dd 0x12c2fa82010096))))) (q (q (q (q (w 0xa3650981b282af 0x2c2a137c31704dd 0x14dc56642998a6e 0xa9e1888d568543) (w 0x344a15ec2d50cf1 0x15ac11c42d18a72 0x82e16d820a8473 0x57216ac61702e1)) (q (w 0x1b457c42d78c32 0xb76012879285b7 0x2192090c3130241 0x33c23542e18626) (w 0x3c607881b285df 0x5c2182c47f0f71 0x40408840e181c2 0xc3623d850c8203))) (q (q (w 0x1f3a187c007125d 0x182c06140238046 0xc5620f80048187 0x1218cc4270009) (w 0x13bc002431b884a 0xc862788004863f 0x12191c4f30009 0x544002432589ea)) (q (w 0x52e0a5800482a3 0x120a2c1450009 0x13ec0024331899a 0xcd627b80048667) (w 0x12082c1050009 0x36d4002415382a6 0x162688004866f 0x6219cc4bf0851)))) (q (q (q (w 0x12fc00b4019897e 0x49e1898126802f 0x323204bc10f012d 0x11ec550433f80da) (w 0x2b630680ac8687 0x9ea1a3c5870701 0xc0754349863e 0xe2aa844f125a)) (q (w 0x3ae0d683250a3d 0xa76639829d05b1 0x521aecca70021 0xb4a00ac56d0402) (w 0x331403785d506c6 0xdb6188874b07f2 0x266c5f281790d19 0x157a0bcc6170f6a))) (q (q (w 0x354a1b9c53b040a 0xd9c1fc836d0b96 0x1914008827905da 0x3364112819b0a72) (w 0xb341b9830b060e 0x2f1460342798ad6 0x33c401f430788f6 0x14e416683131c06)) (q (w 0x2abc476403f8a76 0x65c2d1817e86db 0xe0629d8d9286f3 0xe1640b8dc70009) (w 0x3fc43182d101f9 0x26bc2b682011a92 0x15ac055438d9a12 0x2aac14480b28157))))))) (q (q (q (q (q (q (w 0x21604284b68167 0x31921cfc15304e9 0x54400243a18646 0xc84192806e875b) (w 0x14e41ed8396877f 0x83e2e6820e8797 0x121ebcb4b0021 0xc8c13d43f582a6)) (q (w 0x83e107837887ef 0x9ea1bcc31504f5 0xff61df83f98636 0xa43d583bf04f5) (w 0x1bc0a580048053 0x100e18d85968803 0x3a607480e700a5 0x1016259803d096d))) (q (q (w 0x153c298826d05b9 0x19f437244158a8e 0x1984346813b0992 0xc540374417831a) (w 0x14dc20144198b2e 0x107e2ef86608807 0x165a212c00f1a7d 0x54c1a04427862a)) (q (w 0x1f62214c6110a7a 0x14f42cb44378a76 0x18b40a944398632 0x1672220c14b0872) (w 0x14f428d4445862a 0x202223c6110a7e 0x13a227cc1b19be 0x8ce11882330af2)))) (q (q (q (w 0x1e52207c40f0b1d 0x5bc0a68227127e 0x2172229c20f032e 0x25b40b744558762) (w 0x68c152445b829a 0x66c14b836e88bf 0x7e40a7830b0462 0x7e60fc827e829f)) (q (w 0x53e16681d9029d 0x65c2e685d902fd 0x206c35082f084ff 0x11ae40f84c0852f) (w 0x2dec06b80670016 0x1ba13fc27f0a06 0x1f6c033446f8982 0x206c07e84b688e7))) (q (q (w 0x3546b2448d859a 0x1fb41c584b2897f 0x23e2265c49d0c92 0x256a266c8f70bb2) (w 0x133e44988bd0066 0x134645d80330595 0x190c1bf84cf0bb2 0xdc4045828b0856)) (q (w 0x133e2668517059e 0x190a269c7a3119d 0x134c2ec85df09a2 0x3514044842b06fe) (w 0x208c22484a5099e 0x144413d8005153e 0x24ec50684cd0a2e 0x18843da87b313a6))))) (q (q (q (q (w 0x173460a84f90b42 0x9fe265827f0c92 0x1734265c5110999 0x19241f2849c899f) (w 0x9fe239827f059a 0x76c17881dd0499 0x140c13f43e585e2 0x22c215827a84ff)) (q (w 0xac41348371002e 0x6c60d806d0496 0x9fc2b880d710e2 0x11a428f40178a06) (w 0x92c15882bd1c1a 0x15c406b801710e2 0x127200bc27f0a06 0x5c267827b070a))) (q (q (w 0x24c45d340178a06 0x5c1fd827f0117 0x5e23984f916f6 0x5a125c4d50c25) (w 0xb8c09240178a06 0x17345d3801716f6 0x2c285846a84ff 0x117a005c01704fe)) (q (w 0x144444540178342 0xdd400b837684ff 0xac6147868c802f 0x12171c2c90cb1) (w 0x2a7c13d417382e6 0x19dc2ce4385893a 0x10459643fb953e 0x6761b4819c8083)))) (q (q (q (w 0x10ae2528a9f04e9 0x159212dc31704b5 0x9d222fc56d03f6 0x12f2234c3150882) (w 0xd9c1b480fd1a0a 0x436429810d0a72 0x12dc1ed838109fd 0x14ec08643818966)) (q (w 0xc6422a410d90a6 0x11ae2d98a5488ab 0xfd2239c86f124d 0xfda267cbf30452) (w 0x147c226847708ae 0x192400584cf0246 0x2742091cc1506b6 0x21a114c22901b2))) (q (q (w 0x244446f83a10b42 0x2442043c00b11da 0x23b4043847b1a16 0x48c17540878016) (w 0x11242e9833f050a 0xd6c19183a104f6 0x17640434123859e 0x16840e88b02810f)) (q (w 0x136405d8c651816 0x48c23d866519de 0x237430b87b513a6 0x1e3c005808711d6) (w 0x77c6cf8526810f 0x201c0bf84cb1a86 0xafc178412391da 0x3514196832f068a)))))) (q (q (q (q (q (w 0x1a340028185031a 0xfba0efc4a90646 0x77c23d85591b3e 0x16ac2c585e30246) (w 0x1bec0e887ad1492 0x14b43da8d3713a6 0x233c47686170752 0x18bc0bf880711be)) (q (w 0x77e2ec80870016 0x192215fc4df0ff1 0x2d6433e432d8646 0x28dc130833f8c16) (w 0x163432086db1606 0x367c50880790cc2 0xea42ef84790a2e 0x112633e892684c3))) (q (q (w 0x1a3433080dd08f6 0x2cec1608bed018e 0x3760cb88031176 0x11ec1d28d9f0e61) (w 0x11362ef868d0cc2 0x253451b83bd1af1 0x6241bd85ef0bda 0x65c4018201089a)) (q (w 0x389c22644778752 0x37423b88a7055a 0x274c40183a904c2 0x1eec39687b50df6) (w 0x177c3df866d1276 0x3760cb86170f66 0x2e9a226c819002d 0x244446688eb01ba)))) (q (q (q (w 0x2c04381df11ba 0xb0c6338786810f 0x2af436940dd8c16 0x1c0a172c2e503bf) (w 0x29a46608c6704ce 0xb9223bc8df100e 0x27e423b860b0a56 0x266c4e988f917c6)) (q (w 0x19b43d9893b0f6a 0x23b41d4861b0f7e 0xe9434644cf91be 0x1e4464280550b7e) (w 0x1ed44e980790da6 0xea430d87bf0cda 0x183423b866489a3 0xa3c55e8a470c16))) (q (q (w 0xd7c03344d791be 0xfdc00283150296 0x13be28a84eb8646 0x161c31784d709a2) (w 0x1ecc49d87b513a6 0x237c30d87bf0cda 0x161c31784cf0952 0x13c600588bd11da)) (q (w 0xc645c287d707e9 0x11dc295890b07ee 0x2cb45f189f90646 0xea42c3862f11f2) (w 0x95c04d44f391be 0xb4400882bd06d2 0x2bdc45482010542 0xdd457383451126))))) (q (q (q (q (w 0x179414782931216 0x19b43dd86d10516 0x12a427784d10f7e 0x274c2c3862f09e6) (w 0x1efc33687b51336 0x13c4476861711be 0x134204dc00b010e 0x133c26b818f0952)) (q (w 0x1ed44e988bd1676 0x1ecc3df866d1276 0xa8646f88ed0c2e 0xd14099818300cd) (w 0xdec1ba832f033e 0x14ac369828f0522 0xc8c23b80bb0c16 0x2f8c4fc851719de))) (q (q (w 0x18bc47c8d43165a 0x266c4e983a90b0e 0x1efc33687b50df6 0x67e46f88ed0c2e) (w 0x11de2f281311215 0xc6456f80cf0b21 0x145419183f7062a 0x67c254847709a2)) (q (w 0x233c15088df11da 0x2c04385870136 0x52c238409b8c5e 0xc641af806f07ea) (w 0x67e19183f7062a 0xd7e29b82a195aa 0x145c38880e70b9d 0x23141608b3b0aa6)))) (q (q (q (w 0x1fcc472851106be 0x11de49d85dd11d2 0x281c5be82130235 0x2b5a267c2f70e22) (w 0x1fcc3058033073a 0x19040b1837a89a3 0x198c25a80170bda 0x1824243848508d6)) (q (w 0x1b1c0cf84d1099e 0x13bc4b486430b1a 0x23543f985df15aa 0x23a425489d30a6e) (w 0x2d5422641638bba 0x2fb41de841f018e 0x58c46282c1109e 0x24ec33684770952))) (q (q (w 0x1eec3d987bf0e5a 0x23543f9861f0f6a 0x31e2ee88e90a6e 0x22ca0b1c8010831) (w 0x177447480c70262 0x28433e8a36818f 0x11e45f18cef0c82 0x16d420a4419851a)) (q (w 0xa941f9864106ea 0x1a3423d83a51b3e 0x11361d4858d0fee 0x2ec581842d196d) (w 0x1444677864109da 0xa3423c8be313f2 0x1c542c6862f089a 0x14441af442d8752)))))))) (q (q (q (q (q (q (w 0x10b446b88db08d7 0x274c2ef85dd083e 0x1efc33687b51336 0xd7c47a442d8c2e) (w 0x177421685150a2e 0x106413088ae885b 0x9862c6844d051a 0x298c5f1870516f9)) (q (w 0x22c41608b6912d6 0x1b1c13088c311ae 0x274c2ef841f0c86 0x24ec3da86fb1336) (w 0x185c3df866d0f66 0xe628b803884c3 0x106601c85171169 0x2c2c3842d04c2))) (q (q (w 0x98630b87b31276 0x14a429b8a3711b5 0x14445f182a10c82 0x113446b442d851a) (w 0x266c4e9842d089b 0x185c3df866d0f6a 0x75a216c00b0b1a 0x99c23084778e56)) (q (w 0x28dc58184ed0a62 0x1e843da89d30cca 0x1af43df866d0f76 0xcfc2a344878e2a) (w 0x16c1d582431422 0x121c46188270e62 0x11e42888be30c82 0x1bec4cd89d3051a)))) (q (q (q (w 0x1efc33687b30f6a 0x113436c858d0c2e 0x1efc33687b513a6 0x66c14d433f8c2e) (w 0xcfa226cd09135e 0x161c317841f085a 0xcfe00585df0bba 0xcfc28b813111e9)) (q (w 0x2c06382610bba 0x2c0a130c0870136 0x367c1f9864104ce 0x1a3423d8983074a) (w 0x1ed44cd89d30752 0xcfe30c87bf0cda 0x182c01983a315ad 0x25a40cf847b099e))) (q (q (w 0x236c458853715aa 0x24ec336833f0fde 0x1ed43d987bf13a6 0x107c25485dd0c32) (w 0x177c32186c70b1a 0x1a3423d84ce833f 0x236c458893b0582 0xcfc3da87b31186)) (q (w 0x17740cf84a90c32 0x190c363841f0b1a 0xa942f8419f8bbe 0x11ec57842a588c6) (w 0x118e32082a4885b 0x5c231816b0ff1 0x11ec5738887085a 0x1e8433685370542))))) (q (q (q (q (w 0x1efc3f788db1336 0x186419f87b50f76 0x15fc39f858d0952 0x137c0b08a2e8543) (w 0x10b440c873106ee 0x1efc33687b51336 0x1a340b0c47b0c32 0xcfc3f788c3090f)) (q (w 0x67c150858d0952 0x67e2ef841f0bba 0x1f9402280bf0cf9 0x17b415683f1146e) (w 0x274c71383a90bde 0x1eec39687b51336 0x11633887bf0cda 0x1f9c3ba80a70fd5))) (q (q (w 0x28da000c4a90002 0x17bc2f6894d0162 0x1c8438f8044814f 0x41bd8045814e) (w 0x1ed44e984a90bba 0x1a8c49d87bb0e5a 0x6243df866d0f7a 0x2cec45840018f66)) (q (w 0x24ec0c780011186 0x112000c7b309de 0x1cb43da89d30bba 0x255c46d40458f76) (w 0xdec3ef8044814f 0x1efc33687bd0d46 0x457380cf014e 0x14541fb83190312)))) (q (q (q (w 0x12a42ee8617033e 0x21c00580c704c2 0x60400840018136 0xfdc18a8ade808b) (w 0x10fc2f8409b8646 0x145c20f40a788c2 0x2c610981d70d7a 0x3a43638b7d05fd)) (q (w 0x24ec28b85df0c86 0x31e29785310222 0x1c1c58182670161 0x2e0429880c70ee6) (w 0x84c23c81150322 0x29c27640b18262 0x1bcc38a8ab90f42 0x145c59d841f0dde))) (q (q (w 0x2e04298852f01d2 0xab423c81150322 0x4c408881bd0bbe 0x19c2d081590162) (w 0x574235862f065a 0x5bc0bf814d0442 0x58a033c3230016 0x14dc033836306c2)) (q (w 0x5742888001010e 0x177408e40678002 0x40bf8067014f 0x2c62ef801c80cf) (w 0x67e0fb83dd1029 0x2002130c685010d 0x36ac0028319020a 0x26e19183f70136)))))) (q (q (q (w 0x2ec24a899b1951 0x159c0e281e105e6 0x255c60d83db0f2e 0x34ec2af41c58a6e) (w 0x177c3bc801d0de2 0x71408d81bd055a 0x5bc0d981150322 0x14dc2a8822102fe)) (q (w 0xd8c098847b0222 0x2c000814d1002 0x21c033809b04c2 0x1eac09d89ee80cf) (w 0x1bfc2ef851500a6 0x3ec3a185310a5e 0x11ec26c89690922 0xfac2f7837481f7))) (q (q (w 0x1bec1de863b0e12 0x2c4419485670dfa 0xd8429b8599047a 0x45407d8649068a) (w 0x44429b800b029a 0x21c03381310136 0x534110817f02de 0x73c13080010016)) (w 0x18002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980508872),(1,7261357683376656168054851421536279),(2,14765211738),(4,252559716987521837669936152580),(5,2072789),(6,162738928459817),(7,1062978720179380399),(8,13825851550),(9,15705358456),(10,8892371093253319483561),(11,11806425155717474492420),(12,878288799226093659),(14,1891561874496274456),(15,7932955736791659724959),(16,1139539913173590187),(17,3858154158378456506668893356065914181950545938),(20,71032952232065438345396314),(21,2804202359321729925138),(22,71032767692556661113192635),(23,8892371085556134215816),(24,846771849044107285),(25,1787965339641208836),(26,117111478706329),(27,94911081208762367813697559),(28,11437945198286974935071),(29,128657222672470),(30,8560329699926010437783),(31,127008828219545),(32,131956832125019),(34,8670897558983346995354),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(41,4427515840556748226578),(42,175929981460525),(43,1441214009206030384),(46,1842014031989407748),(47,8744815139666842198179),(48,1022658461473636684649176801284),(49,13135613073079688339529),(50,8892389116447317893286),(55,13691617436),(56,8707921669663915311274),(57,1531292598487629901),(58,1053969314787303516),(59,126035128844762112179011588),(60,27179466782),(61,68727597834285),(62,11806880069860931059744),(63,14765695129),(64,117111008805013),(65,8458787372816904434749587696369668),(66,118210990194841),(69,131957100568777),(70,76171182063778900997243029),(71,1851579),(72,6896247071901495585128682184916996),(73,117109935120537),(74,462804125310120418610815963883814187581444),(75,1062978719843836059),(76,19949416089176351397003268),(78,13893099702),(79,3615953696698321485849),(80,170427993464851),(81,229261395722338),(83,15436021873),(85,1085494518219350169),(86,856739739850376759401481920540),(87,544989986441961492),(88,1891573972009877528),(89,8633923006042299736218),(90,106663500800151),(91,4612100397427566608443),(92,7158138430403755843734),(94,8560212598639050653832),(97,767552748481047005146195918852),(98,1243008891927830546),(99,1022594691928063726203150196776),(100,106663500783765),(101,8486340043503918055506),(102,66527702081572),(103,13020618931),(105,14021128846213328314451),(108,116558635663509),(110,7220768101439668890828003988439044),(111,117111411720354),(112,9298122900026426097684),(113,563016481458839637),(116,36270984619175515766669335),(117,114359746633818),(118,10256777031044749778962),(119,873787398823288983),(120,117661972004869),(121,8338730058269066600611),(126,968380584794800279),(128,1035930173574692902),(129,117579473326188193699266581),(130,873787398689087578),(132,15704498285),(133,1085494518957400233),(134,127008022945975),(135,129758144192675),(136,12483231802),(138,102266796179507),(141,131957033337000),(142,15436021862),(143,7707625168552599225120757863645188),(144,1085478023397187737),(145,4868357725500139787093838341373996),(146,127007888654485),(147,824246153520554120),(148,7158066371160383324296),(152,15772475575),(154,1135036311398539420),(155,3800443657084633423922),(158,563016479982190621),(159,10201530392),(160,14499586746131264233476),(161,1058448727910678691),(162,87421711769690),(163,22972025790621703985135620),(164,7932973754488771240105),(165,102814874558554),(166,14228062292),(167,6863017558368046047368),(168,102815008776282),(169,873801142919979098),(170,126458267263176),(171,8523301086746266378393),(173,175936625057840),(174,14362280022),(176,973057445053726273560899731460),(177,9335110971465823125594),(179,15385147557460670873604),(182,117658147291287),(183,13422755912),(184,16912449656),(185,120958963916890),(187,1085496715363328169),(188,4464494916341426667550),(189,140751448293528),(190,127008023158984),(191,16107110512),(192,1058448729051619482),(195,544992183451983894),(197,14295859372),(200,12214796342),(201,96716869672444415986302980),(202,824256599485063327),(203,15704457322),(206,6899906530270782898326),(207,8523364140989608812664),(210,1297054836638056472),(211,1441220606476812317),(212,129208187412519),(215,88521290514584),(217,983045),(222,11275272232),(223,17249042672),(224,1035923583082487973),(225,101717040758936),(227,100067035119783),(228,127558852616387),(229,7859159752197719523492),(230,107603031922717144818294820),(231,16108011640),(235,1315075283132653602),(239,93695883568243911264976926),(241,170427993628707),(243,108202661200070158718353438),(244,15533122346360974778418),(247,31132976175398240131465220),(248,10846928735012546469922),(249,107605245117662175701565479),(250,11438017253677828890665),(251,927846539149631608),(252,7896035226495780937880),(259,129207784456354),(260,114852565058361690081705988),(261,8670811988390464225443),(262,8671005645374336860327),(263,15704457325),(264,968374536541364382),(270,1333099027826548774),(274,8560329705972787765399),(275,116561655300165),(276,586854308603983972906508157077),(277,15704457315),(278,1080994218401947820),(279,138554169589873),(281,72844569826326987182211224),(283,8560118007651766681736),(284,1085494517682479240),(285,8892375579808234807432),(287,1914088669464338473),(288,9335097463416726937769),(290,1373639670742876164),(292,1085496716369977517),(293,15168364745),(294,6715416575933798350996),(296,15237848374478392541266),(297,1058459173606678686),(300,6862990531822748000404),(301,8855477597407708258457),(303,7010591510957722460310),(306,13557252186),(307,21475205157),(308,846779546229620895),(311,1040449723704877209),(313,732949363068065809792615391240),(314,120959836307546),(315,846774597823176725),(316,8892371085555194585254),(317,14765604954),(318,66527701794852),(319,117657945464856),(320,127008828465301),(324,846779546229661850),(326,14227791877),(330,2535600808243238595320421300797444),(331,1058463023038349476),(332,1058473471284469929),(333,581901641826318762526434058398),(334,118209782341785),(335,72846525437915524630921382),(338,7464758664006353734703672245583876),(339,1044935730206630024),(343,11216124826914795126824),(344,49483795013662),(345,72846340749794557503545480),(347,97318457409704),(348,1396146123605008409),(349,117110270623897),(350,927844889882189994),(351,4464521940138549551129),(357,93700385060214147364872242),(360,127008023011494),(361,1044962119760928937),(362,25234997372),(363,25234686038),(364,118210252169369),(365,102815948292244),(366,2804103279580172009500),(367,1851586),(368,8486470648442867957913),(369,14499438111950129872900),(370,93695883568243913412501554),(375,7158160952250988773529),(381,11437373169107428753427),(383,1396148323769171990),(384,1062978719843836079),(385,1085494517078352041),(386,3210116312178861694984),(387,4612127421224354021426),(388,69823066997088299727077529),(390,409874297281257480),(391,108210888596563415215185955),(394,129206375243866),(396,129206240960602),(397,129206509461594),(399,14832803930),(400,14832738394),(401,16980353114),(402,14832345178),(405,3210075767688862597124),(408,121509659238490),(409,121510330343514),(410,121510330736730),(411,873787398823305306),(412,927853687049044059),(414,881501563725473203316037394472),(417,12544920987185862844436),(419,13135216804148953309220),(420,14295842906),(430,118210990293150),(431,1139539913844678746),(437,12819316918),(438,1080992567657341012),(440,6936818044912614621354),(441,127558852468899),(444,129207381893210),(448,127008022945945),(450,120960574881882),(451,2804112288977980194820),(452,128451984265228652957433923),(454,8892371093251910197417),(455,97868414558356),(457,131957100445768),(461,4169356015610334773252),(463,8117477226222110130266),(464,139104060137562),(466,544985588395778121),(470,120958829715546),(475,1067465274222330029),(476,8707921652069246017699),(477,130306356609221),(479,14832468058),(480,8539137107193483349970083763175428),(482,802216278506893307816316559429),(483,1468220762355195970),(484,1468229558448218178),(485,1040449724980166851),(488,574469165813545554062035067031),(490,31132275009963458121842692),(491,8523413688832585293982),(495,963883583378350274),(496,596758434229925232388486070440),(497,1035945575865450695),(498,6936795524715118788756),(503,1747438439814627332),(505,1769956437951479812),(506,990898583200088154),(507,16980197466),(508,129207381909594),(509,8707921660866949849258),(510,129206509207642),(512,990904080758308954),(513,1062978720179544154),(514,127558852731033),(515,90717830348868),(519,7343049349592778218679346555011114),(522,107598382784732876981469212),(523,127242615620160267573485572),(524,1396233544712765471),(525,1085496717980688557),(527,26307600414),(528,103366375219353),(530,71335294367427490045452441),(531,1062978719843983450),(532,71032767570948473843105882),(533,8117526769114331381850),(534,186923084324941),(535,563003835665784909),(536,181425458995269),(538,1040448624260432040),(539,127558852354211),(540,129758144258138),(544,8892393622245230207066),(546,8707921672961913077850),(547,1058470721297547448),(548,14499685822573951729668),(549,3858478138927570456902195829088655101078503445),(550,71032915262001801730646185),(551,7859186777094421291157),(553,8634031099576289296471),(554,8671010163268890681434),(557,64080447677696165905399890),(559,1085494517078237347),(561,7870486151639700318476524400640004),(562,1783467236833591300),(564,72846488553451071154380890),(565,1139539913844678743),(567,990909027553919132),(568,1058449279075770522),(569,1053968764762734642),(571,911212124668322343657041862690),(577,1540278906216013846),(578,1787979085415464964),(579,7971286589879941165570154578558980),(580,14757800630218742456355),(582,129207046168738),(588,128651250049084),(591,128657222615131),(599,8338770589565932830883),(602,1603451898894409763),(604,1823999633479925764),(605,19948530528352378747502596),(607,990909029768831129),(608,120960574922914),(613,131957100560475),(614,131957100560470),(615,69292297555247159065219373119134122030),(617,93700606421161728678232176),(618,14430052531),(628,71032730672951778725888163),(629,139103993028698),(631,139103993028639),(638,15503909071),(639,968380583385440407),(644,1085478024403820697),(658,208922913775675),(659,37480131907816965250711556),(665,1878059875398467634),(681,1860034480430342199),(683,1040455772226904233),(684,26106093614),(688,812122518387698581977746882585),(689,1805985234970443780),(692,26911031326),(695,14499703851815465615364),(696,120960574890146),(702,14020489368602487259222),(703,27447902238),(710,26105724958),(726,14315236411082597957636),(736,15497035005296640696324),(740,1711436585058869325),(742,2072817),(743,508961185731854340),(744,21475729453),(764,132506789314720),(765,112162736734356),(766,8633923006041897058458),(771,127008761372871),(775,3136320315491635994658),(790,1085496715363246236),(800,1747458785141817348),(801,26575487006),(803,14905428604010761609250),(812,1769950939722170372),(813,131955422748872),(814,1787965338231652356),(816,26307051550),(817,93694924107839908392140818),(818,544986138151632969),(819,3449209),(820,3615976216347537907748),(822,3547457),(823,227055728476210),(826,3252489),(827,124808261599429),(829,28110846098317549125206020),(830,216060678782980),(831,1751946989861617668),(832,574474002033274293251248373930),(833,255041944849009797557095907332),(834,15772475579),(835,26307076129),(836,14905230450025941975058),(837,14646976032994008252434),(838,49483794989086),(840,1747412050193326098),(844,37479504587904174327562244),(848,129206912041109),(849,3514649),(850,13909408043658937589764),(851,3186971),(854,129660910084843282132140099),(859,37782916801079878193963058),(860,126034132625999394608021571),(862,3219749),(863,3252517),(867,3252519),(869,26106224670),(871,213861655527428),(872,3481897),(873,504461439227248670),(874,3547433),(875,3186987),(876,3219755),(878,233103042428978),(882,231453774987314),(883,3615953696699328118806),(884,208922914562173),(885,563009331009085466),(886,3449189),(888,3449143),(891,1042465502581863159758189944836),(892,3383611),(893,3416379),(895,3383643),(896,3219773),(897,307042983687591149205452980228),(902,3984938119419493163028),(903,3416411),(904,229254751731762),(905,3219787),(907,3219821),(908,881445952067738188455189225500),(909,3252549),(911,3187015),(913,3252551),(915,1441199712735969304),(916,127558852616371),(917,1657386792527724585),(918,3481929),(919,3514697),(920,973117589113184533072333471748),(921,3187019),(928,8523364144838167945367),(930,4612194975768520573001),(931,3449173),(933,1085496718316200105),(934,126035128844738471739490308),(935,3383639),(937,3449175),(941,563016481123295317),(948,89470250856639041773010968),(949,1517754858818732036),(950,1058472920455069883),(959,66527366266918),(961,3449191),(962,3481959),(963,7220780480840172506153940813053956),(965,3416427),(967,16108044408),(970,1603340848153141321),(972,792304596947023523660511256580),(976,3481969),(979,127558852731075),(980,1603340847884378153),(981,129207784521901),(984,828760199246659732),(987,120960574922953),(993,1745053),(995,68727060521001),(996,15385147558010427162674),(1001,114852565031340091310850052),(1002,563016479713960013),(1006,25502392365),(1007,18791727109),(1009,54168495252363428960061456872502403081),(1010,13135613063733839470612),(1012,66528037658692),(1014,130305551278274),(1016,831994842449396930543895257113),(1018,970644126849359521332597170201),(1022,4612231000717047078937),(1024,139104127639708),(1028,1058470169930973340),(1030,2435177402006230941700),(1032,846777896559509652),(1036,1769956439092584452),(1037,15772180658),(1039,1925283),(1040,28110846098320297904275460),(1043,227054654545955),(1045,195720318378052),(1047,11476992165),(1048,208922913775708),(1050,28110846098317550266187780),(1051,1085494518957547718),(1053,1085496717980811420),(1054,544997684567212080),(1058,918837140267589786),(1062,1062978718233084067),(1064,8560329705974398378142),(1065,15168135351),(1066,1441184869194620952),(1068,4132291374184401272862),(1070,1040442578087477443),(1071,8707921675710759395486),(1073,1044962120968724638),(1077,71032915225967506482290846),(1079,15705358435),(1080,117111478648988),(1081,68725651243040),(1082,846771849044107412),(1084,117110606323865),(1085,11807213269707332485144),(1087,1711436585126027349),(1166,14295793817),(1167,2804125799776862306308),(1168,8560329698827103183043),(1169,13134626769917887266893),(1171,66527030820914),(1172,68726389317673),(1173,1085496718316462281),(1176,15503909065),(1177,210472778704242210344397905941),(1179,3375225),(1181,3383607),(1182,3088695),(1184,113262516822174),(1185,14020561426196525269084),(1186,3947945529536793509892),(1191,132507057873052),(1194,71335294344894647226482863),(1195,15772475570),(1197,1396163716932059161),(1198,3481957),(1205,170428262178854),(1209,1053944575775555645),(1211,1603335349118509092),(1213,127008023060630),(1224,66527702114372),(1225,66527030706212),(1226,1878054926387961875),(1227,14429634631),(1229,3416405),(1232,66527702040612),(1234,3407993),(1236,544986138151632964),(1239,127005875314838),(1241,208915598811195),(1242,3416445),(1243,68727597662267),(1244,68727597662268),(1245,127008023011478),(1247,208915598639163),(1249,11438062291877287034918),(1251,104466222637210),(1257,3416421),(1264,196819494158374),(1266,110512261275801),(1269,2941285),(1272,68727597834332),(1273,1135017065582338117),(1274,23892639749),(1275,8707921653169563066538),(1280,186931338715141),(1282,129208187412678),(1284,208915598581789),(1286,23891640325),(1287,118211393167510),(1288,544982289659494420),(1291,8560329705973458854046),(1292,10330505466592283009044),(1293,121510263562434),(1294,584378730867629649099656249495),(1296,127558852403363),(1298,14228742341),(1299,563000534982959129),(1300,68727597793372),(1303,544986138151632916),(1304,127558852632771),(1305,1342104577746755618),(1306,66527702040644),(1307,1603340847549161545),(1309,7342970121430263954332955709898786),(1311,68726724976688),(1313,131957302050973),(1315,21475229725),(1316,195720251088973),(1320,1711436583582261277),(1321,1477228511432826888),(1327,131956831862838),(1328,107605171330660042675683368),(1329,544989436820758578),(1332,544989436686442532),(1333,1531274456680013892),(1339,1414163272303042586),(1340,68725650989081),(1341,1040456322788065464),(1346,3615953698347857403929),(1347,14428987415),(1354,1851575),(1355,563016479982395465),(1357,103912238424156),(1358,15503909059),(1359,13624737989),(1361,1080980467190964308),(1365,103366643761306),(1366,170982447611963),(1369,1058473471284797641),(1370,129206039650474),(1373,129208120033446),(1374,170427993702447),(1377,963886874597425235),(1378,68727597793340),(1383,8523251548799699968169),(1384,129208120066218),(1388,126458065084500),(1391,139104060408012),(1393,7932955736791659724953),(1395,14429905049),(1399,1085494518219350199),(1407,1062978719843721379),(1409,1603340846676647972),(1410,162730875363364),(1415,228712847433778),(1416,102266125508775),(1418,107603696140611235883851812),(1420,1261054626854281224),(1422,8560329694978141315230),(1425,129208187412646),(1428,563009331613106212),(1429,10330559504839807803414),(1430,131955757547611),(1433,131956832108628),(1436,208915598368813),(1437,170428262178838),(1438,1603350193733214249),(1439,777511577262185825678112555031),(1443,544992183720534057),(1444,270248416926629930),(1447,12101392913613734617113),(1448,15772115107),(1449,15772082339),(1456,1531274456948449348),(1460,1396163717200535577),(1461,162730875363336),(1464,131956831895610),(1468,227056332455986),(1470,1324112719359836199),(1472,486442641329258546),(1473,131957100544084),(1474,117661368910023),(1476,1711499812279394396),(1483,14765695045),(1486,100065961246871),(1489,21475328031),(1491,16108044518),(1492,968382783750889624),(1493,66527702081604),(1494,209464213651524),(1495,842274297670394025),(1497,14765654049),(1498,13691756731),(1502,138554371817629),(1505,1711436585461522509),(1506,209463542431794),(1511,72846340749790159054356616),(1515,1085495067035598984),(1516,1531274456545771587),(1517,1062978718233223331),(1518,208915598770235),(1520,1531271707766530077),(1521,1531399801005580317),(1522,1531271707766693965),(1524,7018411948854286449054533474811925),(1525,229256563843149),(1526,170427993702431),(1534,14647174186978827886626),(1538,1531292598890307604),(1539,1711436583985127484),(1541,139100771614868),(1542,1135009372893061174),(1544,104465886863513),(1549,1589427),(1551,860288694569083016),(1552,1711436585126027341),(1555,896339318498755681022972084266),(1556,175925887229977),(1557,1441290983744348269),(1563,1315105519970877477),(1566,175930249420841),(1569,14758836437238692413464),(1571,175928102060061),(1573,126457461932231),(1575,1878102211629654123),(1576,11216124833512066236456),(1580,195720317820963),(1583,959370086669648025),(1585,107603032057866365325557845),(1586,139104060407995),(1587,195719647174733),(1588,131956831617048),(1593,118209782268057),(1596,112161730027669),(1597,14429905055),(1602,195720318345284),(1605,1080966173539803194),(1609,127558851551271),(1611,8560329682881567023240),(1612,1896066026765459524),(1617,968380583385489559),(1621,88521290481813),(1622,103366375350441),(1623,963877533245440151),(1624,64685132308770366667554967),(1625,7896107292886314451095),(1629,1067474619668471956),(1630,14832804012),(1635,1135028614817333413),(1641,544994384623083570),(1648,1053959968133062742),(1650,131956832125014),(1654,195724143730795),(1655,544982289659535380),(1658,544983389372465174),(1660,8892393620597372215465),(1661,14295597204),(1662,1040456322922389687),(1663,139100770574357),(1665,8523364136590219919510),(1666,8523364145386782736542),(1668,127006345191593),(1683,105015575634078),(1684,1080992561818968124),(1686,8707921666914330796190),(1690,229263006474299),(1695,118211325837465),(1696,138554572243051),(1697,1080981572541087827),(1698,102265185853589),(1700,13893099706),(1702,138554170458236),(1703,138554573144173),(1710,1711499815500619836),(1713,846774597823176852),(1715,963883583378350277),(1718,1053944575775612989),(1723,11437945198284961669158),(1726,7158196988744320671892),(1733,1058467421688979645),(1734,1135024768069632083),(1738,8707921672961980129438),(1743,544982289659494429),(1746,1062978718501462174),(1749,1892515),(1750,3984938120519206076466),(1755,106663500767381),(1756,103366375317668),(1764,138554572243047),(1766,231454446280772),(1767,138554573111420),(1770,128658297225300),(1771,128658297241686),(1773,195724143591492),(1776,8523323606392395554974),(1780,138554169589859),(1781,1603410125640269892),(1789,153933708468232),(1798,10805797016),(1802,14021056788617881100317),(1808,25301065757),(1810,1058458075168858268),(1811,21475229727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471972 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19e191842715bd 0x8663280210b31 0xe8c2a6826703ad 0x1b2c33086bb0cb2) (w 0x1efc4e9866d0bc6 0x145c16182c50f6a 0x90445e861b14c6 0x14b440382130ae6)) (q (w 0x2512043c00b11da 0x266c3368a4917c6 0x1efc28b81d513a6 0x22a430b89a10f6a) (w 0x23b447c852d010e 0x21e00588071222 0x31e41e783af0179 0x325c05982850192))) (q (q (w 0xc746b1804b05d6 0x217204dc573059e 0x1334288815308a2 0x2cc0ec806f045a) (w 0x26c1148c0b07ca 0xb3c00585730482 0x118a04dca4306b6 0x2f942c680bd8e76)) (q (w 0x229c28b872b0bbe 0x1e8433685d917c6 0x1ed43dd87bf1336 0xec14686191706) (w 0xf9c00580870136 0xee3c785a10002 0x2e9c01d84cb0741 0x21e28885268077)))) (q (q (q (w 0xea04dcce111f1 0x203201dc0010116 0x151c07dc3a30bc6 0x145c16382c913a6) (w 0x14b430b89270f6a 0x23b447c8d43119e 0xec00588071222 0x2f9423b827c838b)) (q (w 0x2f8c398805b0756 0x145c2ef86610d7a 0x266c3d088270cda 0x1ed43dd87b30f7e) (w 0x23dc466861708f2 0x7142ec880311d6 0x20320e2c03b0016 0x3ec09142218746))) (q (q (w 0x249c28b82c70592 0x14b4467880708f2 0x24442d585a91222 0x2c1b6803b0c5e) (w 0x190201dc1c50136 0x177c28b858d17c6 0x1ed43df899b0cda 0x2c1b6828d0c2e)) (q (w 0x1e3c0e2803b0136 0x1cac15581d68077 0x22c01d409b907a 0x2cb41af403b8002) (w 0x1846dc88bc81f7 0x201c4d0854703a2 0x71659683a08247 0xeac45487a907e5))))) (q (q (q (q (w 0x20042a3812302b2 0x198432181c50b42 0x3ec48585e50a56 0x274c1ad88070a2e) (w 0x23e430b87b30f6a 0x2c6a188ed0076 0x48e28888e481f7 0x71601d84eb0016)) (q (w 0x136c13e8cff092d 0x1e8450680bd0756 0x1ed43dd89d31336 0x1634114c47b0c32) (w 0x20040ac85df0a2a 0x144447a422d8b42 0x8b401085370483 0xec275800107ce))) (q (q (w 0x8607d85dd038a 0x47207dc1bb03e1 0x5740bf85dd08d6 0x104a010c03b0042) (w 0x145c0ae41c58866 0x25ac09888bc83e3 0x1b4c3d982931276 0x15442c388cf0c2e)) (q (w 0x504388422d8a2e 0x24ec16085531676 0xab40ad872a8283 0x5044598557113e) (w 0x1efc3d0866d1856 0x18643da87bb0f66 0x2314191828d0a6e 0x50628b841f0016)))) (q (q (q (w 0x9f42a385310135 0x26e15283ab02f2 0x2c1468be31856 0x163439d841f0d7a) (w 0x1ed44cd89d30bbe 0x1efc33687bb0f42 0xc8c00083e70c2e 0xec11681410a2e)) (q (w 0x1b456f41418002 0x26a036c80102c6 0x26e2c6873b0c82 0x1f20a0c5110281) (w 0x1f620c81890aae 0x1f40adc487083d 0x1ecc3df893b0cda 0x231c2ef87f70c32))) (q (q (w 0x14dc0a088f911ca 0x8401d80010016 0x1ae40e28baa80fb 0xb2434186590746) (w 0x14ac33087110e26 0x233c48588270bca 0x2f8c04d414188f2 0x1e843da899b13a6)) (q (w 0x185c3df866d0f76 0x50420f86bd0bbe 0x161c1f385170a22 0x185c3da87b3051a) (w 0x1f4672800b1666 0x1f6010803b0002 0x64408a80c70cdd 0x151c61b854e818f)))))) (q (q (q (q (q (w 0x1904398805b0756 0x1d0c38386bd17c6 0x11e40d980c70ee6 0x14bc074405b8222) (w 0x209c33782f9018f 0x64408a81111276 0x2f45f2872a8283 0x16840a087430f3a)) (q (w 0x16c036806702b2 0x11e40d9800107ce 0x47429b800b029a 0x1444191841f0bba) (w 0x5fc2ef85170b1a 0xec098811c80b7 0x5fc2ee803b00b6 0xbe429880c680b7))) (q (q (w 0x1bc408a81910dca 0x574010805a80cf 0x14dc2ab402180fa 0x1b60f7871080b7) (w 0xabc1ba8a4706a9 0x198403c87010dc6 0x24c448585e500aa 0x1efc33683270426)) (q (w 0x1a1401d407d8c32 0x36c4cb89e0818f 0xdda0a0c18703d6 0x22a20b1c37b18a2) (w 0x31c485814100fa 0x18643dd878509de 0x4010803b0c5e 0x1541f9407d917a)))) (q (q (q (w 0x274c47688071246 0x18643df866d0f6a 0x224c58c81418a56 0x11ec1098ae70092) (w 0x1ef435188ed09d6 0x19720bcc6750c32 0x137c1d18a2f0182 0x22a418781411b3e)) (q (w 0x11ec40384a902f2 0x1eec3c288ed09d6 0x198432187230c32 0x13bc063890b0bca) (w 0xec00083e700fa 0x1b203ec00b0042 0x22f44e182c117da 0x16fa036c8cf100e))) (q (q (w 0x32142e880c1885a 0x1c4416486590746 0x198423d8717104e 0x23b4403862f0d1a) (w 0x19b43da899b13a6 0x18643d985e50f7e 0x207c07e41418a56 0x5e61fb84b70632)) (q (w 0x14ac03681410a2a 0x1ecc49d89311216 0x12a42c386190f6a 0x1f4467800b11da) (w 0x1b6000803b0042 0x2c645178277111d 0x1ed44e9809b09be 0x1ef435187bb0f42))))) (q (q (q (q (w 0x11ec33086bd0c32 0x190c33a82130092 0x1262ee85df0a2a 0xab452386410451) (w 0xb3c1ad8049114a 0x14542c687bf0cda 0x1ed44e989f50bbe 0x2c59985dd0c32)) (q (w 0x403683e7018e 0x107a024c03b09d6 0x2fb40ad407d82c2 0x27d459988b90582) (w 0x274c25489311196 0x1ecc2ef893b0f6a 0x1f204dc5dd0c32 0x27d459981790a2a))) (q (q (w 0x274c2ee89311196 0x26c00586190f6a 0xec010800b00da 0x29a005c0490002) (w 0x5fc00080211262 0x12000c5cd0016 0x14b4475400b9c1a 0xee1d487f08043)) (q (w 0x367c415826b07dd 0x197440c83a306ea 0x249c32186610592 0x274c29685e30d96) (w 0x209c3df866d0f6a 0x10b4024c61d0f66 0x187428a87b51336 0x99c2a4406d88f6)))) (q (q (q (w 0x7542a4407d8b56 0xdda04dc52d0b56 0x25dc18740a78d32 0xfbc015871f0cfe) (w 0x1eec3c287b513a6 0x1a32063c47f08fa 0x2f64019414197da 0x74c534415b8c1a)) (q (w 0xeac2df4161861e 0x183c3c680cd1326 0x3320bcc52b0cfe 0x3b2066c2dd0e06) (w 0xb6c2fe40ed8d36 0x24420e2cb9d1b6e 0x12b422441d59322 0x2cec346841f01ce))) (q (q (w 0x1ecc2ef893b17da 0x11ec56140e78c36 0x8a633e854683df 0x8b63218c5917f9) (w 0x9864628a371185 0x42133c5731565 0x5461fc800502a2 0x70614e81c118e5)) (q (w 0x9ae32184850d19 0x9de0a682271b59 0xf2a13ec511118d 0xc641fa429d8632) (w 0x1f743e942a184f6 0xc5c0ab42a58a2e 0xc3e0b387b4855f 0xf3c067c0cf12ad))))))) (q (q (q (q (q (q (w 0x33a18bc537106e 0x145c14a40cf8872 0xc3e18786168647 0x11d4005c00b0a3d) (w 0x52c4a78440865b 0x1374078830e867f 0xd56272842e81e3 0x19ea1adc0011b9d)) (q (w 0x5ac2a48c6704da 0x11d42b583e086bf 0x8f415e43618a6e 0x88c1f4871886c7) (w 0x9b4154854f0be2 0x1b443d087b513a6 0x1562111c6190f76 0x138411183ef0bbe))) (q (q (w 0x1ed44da863502d6 0x88e4f885b10c32 0xaa63ee88210e55 0x77a1b6c515070d) (w 0x5ac15441df97da 0x2df417b42a98c6a 0x182c5f686430d8e 0x24ec2d8826d1342)) (q (w 0xdb430c87b30bbe 0x18d40b585df09c2 0x16c430c87b5136a 0x15ac5eb43a193e2) (w 0x203c4a287028757 0x1b2a1d7c0010a2a 0x328c25b43cb8a2a 0x281414c84371a0a)))) (q (q (q (w 0x167a14cc56d153a 0x2e141cf43e18632 0x42c18184370a72 0xc7c005439f8ada) (w 0xf9629b80288017 0x28a21f4c40310bd 0x8ba1f5c5b709c2 0x46a6422f8002)) (q (w 0x1964209838887e3 0x15fc33085110e6e 0x183416485170d06 0x100e1a9813c87ef) (w 0x1d3220cc55907de 0x26d459c84278a2a 0x10bc1a7813c885f 0x152209ec6190f6a))) (q (q (w 0xd3e2de863504da 0x1d341a98c471371 0x38841228162885f 0x1efc336842f0312) (w 0x14ac4e989b5069e 0x18642f287b517d6 0x91618d82648313 0x10ce19a85c308d1)) (q (w 0x234a21fc5bd0add 0x445644418002 0x118600085d68893 0xd92231c0010ba9) (w 0x447e43658002 0x11ae00088e288d3 0x246223bc001121d 0x4478447d8002))))) (q (q (q (q (w 0x121e000889688ff 0x23020b8c00102e1 0x448a44978002 0x6fe00081be895b) (w 0x2ef2265c001101d 0x46a744cd8002 0xb5600082d489a3 0x2c5226bc0011b91)) (q (w 0x46f444db8002 0x13be0008c0c89d7 0x27ca278c0011b19 0x41a144f38002) (w 0x13d60008d408687 0xd1a27bc001198d 0x407043478002 0x4d6000813481c3))) (q (q (w 0xbda000c0010119 0x112046c5df03e6 0x1161d6833f07f2 0x2aea27cc53d0671) (w 0x1ba1ecc01107b2 0xfba27dc333066a 0x2872281c5ad1842 0x312c18c84bd01fe)) (q (w 0x67207fc3f904f6 0x60400881ab01ea 0x141e5d1868c833b 0x7a285c1ff179d) (w 0x1444234401f86d2 0x143e12783be8a1b 0x10021c3c3eb070d 0x542200c3bf06f2)))) (q (q (q (w 0x177c19142898512 0x1fac2f481888a33 0xaea28dcb711196 0xcd43db45278382) (w 0x31ec6a280048a6b 0x15360848dea8a87 0xd2c5d182b106e9 0x18643df866d0952)) (q (w 0x146a2a9c2130a36 0xfcc34345578426 0xddc27184e10ba2 0x26fc1bbcbdd06ea) (w 0x19b43da89b50696 0x1ed44e989f50f7e 0x154e2ab85530c32 0x7740ec8cbd08dd))) (q (q (w 0xdd412e885888df 0xd141b28ba30bba 0x1f0c23782131b72 0x18642f287bf0cda) (w 0x1c440f6826a84bb 0x125c160896b17da 0x1ecc49d85e504ba 0x132c25486190f6a)) (q (w 0x154c23b852b0882 0xc7c2a184a083db 0x179459e841884bb 0x27d4465889b17d6) (w 0x26da135c7b513a6 0x26d4135834b06ee 0x274c4fa87bf0cda 0x9740f686190f6a)))))) (q (q (q (q (q (w 0x4d40ed81ca86ef 0x2a7c0c5857109aa 0xe642a6834906f2 0xde63e1831f093a) (w 0x250c1a584c314ed 0xde4135813d1172 0x274c4fa86fb136a 0xddc0f686190f6a)) (q (w 0x14fc57f887084d7 0xddc2b0846a86ef 0xb241ea837f01fa 0x15540f284850e22) (w 0x12cc25b894f077a 0x190c1ad85e907e2 0x1cb43c285e50a2a 0x1f0c30c87b50f76))) (q (q (w 0x121c23b852b0996 0x1124220852704ba 0x7945a3849683cb 0x9ac23b84410892) (w 0x29434441e583da 0x1c8c388811302c2 0x31c44281a1031e 0x2b9c34684650972)) (q (w 0x231428d84191412 0x2fac17a81e50952 0xd3c4fa87bd0d46 0x17943da89d3136a) (w 0x14ac30c87bb0f0a 0x7b663d8d2c818f 0x4f4135c34b0a0d 0x19b44fa85e5018e)))) (q (q (q (w 0x18643da87bf13a6 0x247c1ba40c78952 0x26d43368b391746 0x1ed43df8e2109ca) (w 0xdde1a58619136e 0x1ffc465837991d2 0xcba063c1e5018e 0x10c3068179036a)) (q (w 0x136408b84db0cca 0x6840c6818f08d6 0x1a340f680ff090e 0x11fc26584a915ce) (w 0x1a8c3da86fb13a6 0x19b42e885a10f7a 0x45e23b86190f7e 0x45c2ac878d0181))) (q (q (w 0x1ed44cd847f0ba2 0x17742f287bf0cda 0x11dc30c83f10bc2 0x45e192894e8183) (w 0x5e657381ed065a 0x5e423d85150105 0x30464283a309e6 0x274c2f284d707e2)) (q (w 0x132c30c87b50f66 0x14ac0f2847f0882 0x502041c0c708ee 0x502060c8b30582) (w 0x31e160893b157a 0x1ed43d9871108f6 0x125c29582c10c32 0x12a423b844108fe))))) (q (q (q (q (w 0x1d320a0c08303ca 0x61c3da8e21031e 0x22bc28d86191252 0x3020f6c8cb0fd6) (w 0x27d42f2813d06ee 0x1ed43d989d31276 0x7b40f284a90c32 0xde2060c0830282)) (q (w 0x7940f680c10ffe 0x2da2041c0830282 0xfda060c621127a 0x248c2f285e10442) (w 0x209c29582c90a2e 0x152c1e281008283 0x46450c821b0432 0x69c0b2807f110a))) (q (q (w 0xd4c4dc84d902d2 0x145c321874d0e36 0x2fac04188c70a36 0x1efc33687bd0d46) (w 0x274c4da834f13ea 0x186429585e50f6a 0x38843a641018916 0x46609e826b0a2e)) (q (w 0x27d43df866d0202 0x1ed44e989b5069e 0x40630c852b0bca 0x231c4628a090645) (w 0xd3c2f281010232 0x274c4da866d13ea 0x14ac30c87b50f7e 0x16ec33d41018106)))) (q (q (q (w 0x26d459c8bdd0a22 0x26dc1bb87b51c42 0x232c47a81198c32 0x40604181010ffe) (w 0xd2418c86a10941 0x504531413d863e 0xfc409e847f09e2 0x1eec3d989d30a1a)) (q (w 0x11a429586190f6a 0x40426584770882 0x36400240838106 0x406064812c81b3) (w 0x25020a0ca010fe5 0x1e544614165941e 0x313c46641a7918a 0x7b6187888883cb))) (q (q (w 0x866403830f11d9 0x1ec20fcc31103f1 0xabc06a831306e6 0x9e210dc2cd0ad6) (w 0x147a110c2010622 0x15c41028863032a 0x65616684750ad6 0x9ae1c78cbb0c05)) (q (w 0x8e40ca8cbd0936 0x15ac10d804d0756 0x65611082cd08ea 0x231a10dc4dd0245) (w 0x26d45ee88c5054a 0x186c3da899b0282 0x2b14152c97304f3 0x2bbc18b82af8212)))))))) (q (q (q (q (q (q (q (w 0x32f21a4c083032a 0x10dc2b8808104d6 0x11d42b589211836 0x306c049800a84d7) (w 0xdde23a856b1242 0x20a1bcccf90021 0x253c1b0437f84d6 0x1fc00543c58f86)) (q (w 0x15c2005c475063e 0xe3c65e82b71442 0x11d42b589211836 0x11d42b5860301aa) (w 0xadc0e18434856f 0x11d42b589211836 0xade041834906fe 0xfde65e84bf00dd))) (q (q (w 0xfdc142828718bd 0xed41db8462850b 0xa1402681c30756 0xdfc1e282b7099a) (w 0x20c2b589211836 0x2c8a142c34908ea 0xad429b85991622 0x86c2be42878c06)) (q (w 0x15ac14342b78a22 0x4a21bfc4750106 0x8e41e783790192 0xc740258509192e) (w 0x9e2094c4750ad6 0x25cc04182851262 0xdfc0848239958a 0xa4c01c86d284f3)))) (q (q (q (w 0x1ecc277893b1aee 0x253c4f2861b158a 0x20c2a885871256 0x9e42d083490bd2) (w 0x102422884628073 0x11d418e804b0476 0x168401c823886f3 0x86c514403984f2)) (q (w 0xa1405582ae8473 0x9e6041803906c2 0x26d40848bdd03c9 0x70c30d87b503cb) (w 0x1ca41a4836104f2 0x9e6041856b0072 0x8e41bfc0eb129d 0x9e405582af0b42))) (q (q (w 0x8e623a82850106 0x15ac49581a91aed 0x24ec1a48ac509de 0x20c11c861b0f66) (w 0x1ed40f282790b42 0x1ca411c81c30c36 0x20c2b583490072 0x6a635288ec8073)) (q (w 0x20c29b845505bd 0x8e6352827c83cb 0x9e61668cfd0c25 0xd920d4c1a91189) (w 0x1fa40ea417382e6 0x34a44b9849d0732 0x2e2426c81310212 0x20c30c87b5136a))))) (q (q (q (q (w 0x24c404141d58072 0xe408c88f8850b 0x266c0a085b10233 0x754645861b0f6a) (w 0x233a157c039050a 0x146208cc0390232 0x2f7446288c700f6 0x26d4514863502d6)) (q (w 0x283408c86190f6a 0x1ee30c87b513a6 0x7560ea8285055e 0x92e04185370495) (w 0x2cb428887f70471 0x79412580390c32 0x794142807a83cb 0x1ec2d8811880f7))) (q (q (w 0x18643da899b0282 0x22a03dc1e5050a 0x134a045c07b0072 0x26d449d8d5d1ada) (w 0x46630c87b50f66 0x25cc4e98ced18bd 0x186469487b5068a 0x1ec0458119006a)) (q (w 0x357201ac03903aa 0x18643da89b5054a 0x1ec084808b006a 0x71c56840358072) (w 0xb443d383190ada 0x14dc098881f040e 0x1ee16081de8073 0x2c42045c1c70acd)))) (q (q (q (w 0x19404081ff04b2 0x10e45c28c1b08be 0xe429b85970b32 0xe2c58880648073) (w 0xccc25287ed156a 0xe44a785c501ae 0x1962b683e48073 0xd42b682990051)) (q (w 0x35f2014c0830a6e 0x31cc10289410192 0x10e416f411985b2 0xb7a0eac0830a6e) (w 0x14dc0ea83bb053a 0x7560418035027a 0x2e1404580cf0105 0xd429b85970b32))) (q (q (w 0x22e0ea80830052 0x2c0c29789331109 0x226c21080630fca 0xd2c46188c504c2) (w 0x15920efc34502b2 0x414101886b0bee 0x253c0a2801107be 0x51418c827a828b)) (q (w 0xfe40d680d10306 0x2042068c94f064a 0x171406881c301b2 0x77c1b58345064a) (w 0x22c2d0894f0c6a 0x4f404189b503aa 0x18643da89d31336 0x39a014c0350052)))))) (q (q (q (q (q (w 0xea420a408b8582 0x9ec32d851c81a3 0x26d45c484d9037e 0xa401a86190f6a) (w 0x81c0e382d08053 0x14dc6d581310b32 0x39e03d88b481b3 0x1e620a2c5b11419)) (q (w 0x365406f41838fba 0x31ec4a783d707b6 0x75629b84fd0f86 0xa643e1894f01b1) (w 0x2a5c46240d98106 0xa3c36941df9186 0x26fc28a863106ea 0x17a42c380830aa2))) (q (q (w 0x77c5ee87bf0cda 0x18643da89b501b2 0x231a06cc029006a 0x154449d851101ce) (w 0x20c3a589370106 0x60a073c5e90b0e 0x1f7c28888a10696 0x1364270807f04fe)) (q (w 0x26d413e89b70a2a 0x19b43de86a30f6a 0x36407386190f7e 0x26d415b40e78052) (w 0x364073861b0f6a 0x424e40d98052 0x6a2000c07f0942 0x136426e80010fe6)))) (q (q (q (w 0x1ed44da80291712 0xa606c80350c32 0xd7a06cca9d01bd 0x283431a89730a5a) (w 0x28a43da89d3136a 0x122c01481090c32 0xf2c1a8850281cf 0x26d4506863512e6)) (q (w 0x28a43da84e313a6 0x39c01481090c32 0x25cc1a581a681cf 0x4244e989b50c6a) (w 0xa401a80e7134a 0xe4c03180d08053 0xe1a01ac1091706 0x26d452840d18a2a))) (q (q (w 0x125c06080c681cf 0x13ac49180488183 0x132c18b8049895a 0x186c28b87b513a6) (w 0x1ea0c1c93108d2 0x60c24b82c116f2 0x13c430d87b31276 0x1544005847f1262)) (q (w 0xa42f484410106 0x69e13583c48307 0xa404189310a19 0x5ca0c1c1830353) (w 0x15b416983110476 0x209c171892682e7 0x10c2b08a530956 0x145c33081730892))))) (q (q (q (q (w 0x132c041825d08d2 0x178c3dd872d0bd2 0x110430c87b3095a 0xa418f807f090e) (w 0x1fc243804f0182 0x1ecc09e831f09d6 0xa4220846b0c32 0x3040be850c8183)) (q (w 0x30601481830106 0x10c6fd8b6b0d19 0xa9c0cd8d0482e7 0xc0c68489af0a16) (w 0x5cc224856d0622 0x12a45738487009e 0xc4c17941df88d6 0x7440218345090e))) (q (q (w 0xa8c5828b6b06ea 0x161c22686d30892 0x145c23580830aa2 0x2ec024802908d2) (w 0x11a4278851719de 0x274c2f484cb03be 0x1a8c3dd86d10f6a 0x18643df866d0f7a)) (q (w 0x60c23580c108fe 0x12604180290882 0xb0403d8cd3018d 0x17a42a88049092e) (w 0x11fc30c87b31276 0x20c01484410182 0x182c1d78a368093 0xdd41978449043a)))) (q (q (q (w 0xa4c14782910216 0x1b4c2618537092e 0x19946cf84ad00f6 0xe9428a847b00da) (w 0x30423f84f30092 0x1bec368893b0cda 0x1eec3d987bf13a6 0x60c23586190f6a)) (q (w 0x110426580830aa2 0x20a024c5e90052 0x12423e822f0262 0x22c24b406d8052) (w 0x11f422084cb00da 0x1ee0d480290092 0xb44027814f01f9 0xc4410089af04de))) (q (q (w 0x98c02c8b3e8117 0xb0401b81b90486 0x12140dc832e806f 0x1b6c01b84cf0992) (w 0x1e432186ab0d92 0x25ac59d8bed0ad2 0x1b424b82c10bb2 0x1ecc37d893b0bbe)) (q (w 0x132c04186190f6a 0x12423e807b0882 0x5d441d40298052 0xd7a01bc26504f6) (w 0x48a024c9f515b2 0x844119405981e2 0x11bc1758365056a 0xb340498c7b0f86))))))) (q (q (q (q (q (q (w 0xe3c2800280db 0x21e415d828319f5 0x26ec08c407b81aa 0x20e5718d4901f2) (w 0x66c58e803f1961 0x34244d78d490abe 0x3062b682210402 0x4aa01bc31b006d)) (q (w 0xde2063c0c901de 0x15b44f28129129e 0x42e18d87aa81e3 0xaec43c84f70939) (w 0x20e16680828233 0x4a64d48027061d 0x227a0a2c145100d 0x60e3f981758446))) (q (q (w 0x271c1b482450021 0x11120d4c029067e 0x11c429f8bb50b86 0x76410541b984ae) (w 0x6e619f81b883bf 0x5dc19f83fd0339 0x236c0db8532833b 0x28dc06982dd11ba)) (q (w 0x1241aa89a1069e 0x20c40b589d310de 0x2b1430b87b5136a 0xfc11240498212) (w 0xc742b68acf135e 0x84c090819d0092 0x12601482cf0126 0xc74025823b0801)))) (q (q (q (w 0xe6451a419d8af2 0x15e402584750812 0x67408480f110de 0xc54422419d8052) (w 0xefc0f2c27502a2 0x7fe1678177067e 0xd7a101c56d0809 0x249a103ca0d0042)) (q (w 0x2bc13688b1028e 0x7341d483a3091e 0x2b140b5841501a6 0x51e10380af89ca) (w 0x274c4da8a0d1062 0x84c56286170f6a 0x7fc08482cf0126 0x126024819d0052))) (q (q (w 0x67607885e108ed 0x11a43328d9f010d 0x178423b820309e2 0x274c52485470b56) (w 0x11ac27986170f6a 0x11fc25684eb033a 0x124265809303fe 0x4a2024c029059e)) (q (w 0x1f74217412988f6 0x27d40b388e90a2a 0x1efc4e989b50cda 0x82e08386170f6a) (w 0x24c288840511c9 0x8462b68029059e 0x82c10884dd0251 0xa41678093020e))))) (q (q (q (q (w 0xf44080420b8092 0x1434512845117b6 0x1024037838b095a 0x2794284819d0476) (w 0xc74025857908ea 0xb3c049820b0092 0x2b9c28641018052 0x28406e8662833b)) (q (w 0x14540ce84970a22 0x1ed43d989d31276 0x19946cf8a110c2e 0x11ec080846b09e6) (w 0x82c265809308fe 0xa416782130092 0x54c16d4049820e 0xec403785fb03b6))) (q (q (w 0x1fc2518333066a 0xda4608410181aa 0x28ea108ca170417 0x1cdc36d8431096a) (w 0x319c1a7805d0972 0xa41938a0d1056 0x876296863302d6 0x8462b5803f0421)) (q (w 0x1262111c3530e99 0x21e43d883450372 0x35401482cf0626 0x8ce2878aaa844b) (w 0x4220f2c33f03c9 0x28a411cc5a106c2 0x33d43a683c88477 0x2640548dd70a2e)))) (q (q (q (w 0xe8c23281b70e46 0x34c2a3834f08e6 0x26d401483271342 0x185c3da89d313ea) (w 0x81c272810910de 0x1140848ac502d6 0x274c17a802909b2 0x6a204cc6170f6a)) (q (w 0x20c41a2833f0302 0xa404c81819372 0x84430b87b5136a 0xa408083e715ce) (w 0x6a616781e48133 0x18445c85e11175 0x151c1a784e708ca 0x37540698c671342))) (q (q (w 0x13640d4810910de 0x27d43d989b50052 0x18630d87b513a6 0xd1419f82330351) (w 0x1840f2c9b91062 0x186c3da89b50052 0x8ce28b87d280c3 0x179a122c8bb116a)) (q (w 0x91410e88a716d6 0x17433a879b008e 0x24ec08387dd08ca 0x5ac084820709ca) (w 0x13640d48109158a 0x26d44e985e90052 0x1ecc3dd86d10f16 0x266c0a080610aa2)))))) (q (q (q (q (q (w 0xd82125c61b0f6a 0x92c31988310b42 0x4041f380610156 0x186c3da89b50052) (w 0xfda04cc0490132 0xaec43c828306b2 0x24a42f2841884b3 0x13843f9889f11d2)) (q (w 0x7c0b2425d89ba 0xb3c6398ae301f2 0x41c02c41658626 0xa412c816500b3) (w 0x6419c42618132 0x9a41a0809d0492 0xd5c127833b06e2 0x32f428285011062))) (q (q (w 0x1ed44da84a109b2 0x35401482cf0c32 0x2daa00cc2610132 0x19cc45286d3008e) (w 0x14541a9843f0e9a 0x161c4dc8271020e 0x274c368810913ea 0x9743da87bb1452)) (q (w 0x86c11d42618c32 0xf9c2f482610156 0x6602480990032 0x1ed44da81810051) (w 0x8cc46e40998c2e 0xbcc05d87e511ae 0xd140e681d104da 0x1140848635040e)))) (q (q (q (w 0x274c014809909b2 0x1ed44cd8141136a 0x6457382250c2e 0x2ca204cc3130092) (w 0x2a7c228884d0212 0x2ed465e84a70732 0x7444178283068a 0x35415d88790f62)) (q (w 0x6061898029059e 0x31cc07c801f1a05 0xb3c26e825d0246 0x48e0c083130052) (w 0x1640e08a9b05d5 0x6041898029059e 0x164342807480b3 0x12404c80290246))) (q (q (w 0xc7c03f40598032 0x37c1ca824880eb 0x93c1dc83710b32 0x20c41ab8cbb071e) (w 0x1fc16784d9197a 0x1ed44da802901aa 0x26600c80590c32 0xe441ee8de10169)) (q (w 0x12cc00283ad096e 0x2843f240b584f6 0x25405a824b048a 0x7343ee81d103a6) (w 0x266c08380d3015e 0x5ac50687b31276 0x18d4103806109ca 0x13640d48109136a))))) (q (q (q (q (w 0x18643da89d30052 0x1ed44da802903ca 0x14540c940618c32 0x138c27087f30fba) (w 0x88a057c10709ba 0x48e47480b58a2a 0x274c4fa81070252 0x109409488e48327)) (q (w 0x25c4e3809d0a22 0x168413881930a6e 0x26e45148831068a 0x41c0148061015e) (w 0x1efc33687b5136a 0x12400c80590c32 0x18b404240198132 0x11a449887c307e2))) (q (q (w 0x6401481010a22 0x4b407c850c80b3 0x13ac2a540618626 0x17ec33b81d10836) (w 0x247467d85010732 0xa406a80590942 0x6430c87b513a6 0x136402283f080b3)) (q (w 0x6dc10f40458052 0x2941d183d50d16 0x11fc26580e114d6 0x1444022408588d2) (w 0x1c443388047010a 0x14ac28b858d0c86 0x11dc27884690bca 0xc9c17a821102ca)))) (q (q (q (w 0x1ed44cd81070052 0xf9c30c87bb0da2 0x10e406d80b8808b 0x61c0dc894f067e) (w 0xa4167847707e2 0x21a042c4970892 0x6a42568a490136 0x21e265802909b2)) (q (w 0x29ac05083a30975 0x11a45f1808701c2 0x41c07580850156 0x1ed44cd89d30996) (w 0x11d423f87bf0cda 0x24ec022849703c6 0x26622486190f66 0x61c2b4899501d9))) (q (q (w 0x2ac23b85e50a56 0x26428a850d0a22 0x1ed40838045092e 0x11fc02484490c32) (w 0x21a022c01900b2 0x13c423486651b3e 0x26623f8ae7010f 0x2641a180bb00c1)) (q (w 0x18623f846b09e6 0xfc404280690801 0xd1c25640698052 0xfb417e81b9042e) (w 0xef41ed80db09fe 0xa403484b3096e 0x1eec39687b513a6 0x1ecc24b846b1276))))))))) (q (q (q (q (q (q (q (q (w 0x274c04384490c32 0x11ac22486190f6a 0x40c348406988fe 0xd0c2888d9f0142) (w 0x125c034851508f6 0x11402884f300c2 0x266c49d805908fe 0x18643da87b313a6)) (q (w 0x41c02480190892 0x11629f84288033 0x1342024cbdb0191 0x10aa02cc5a107d2) (w 0x1ba2030c2db09f6 0x1a606a84a10d0a 0x16642cd802d0671 0x28a426883fb0762))) (q (q (w 0xd5c65d85fb105e 0x128c67d84d90a02 0x35404980750942 0xb600c8029059e) (w 0x93c1ab80450b31 0x2162d084d10802 0xa84043c1db0285 0x91c19d8d27174e)) (q (w 0x115c5da806f0022 0x148428e81ad0886 0xb3c26c827b075a 0x6457381bf0052) (w 0xa400c80851452 0x86204cc0290702 0x26400c81070b62 0xe8445940a1805a)))) (q (q (q (w 0x2b9c26e87f3015f 0xb400c82190426 0x28451481070132 0x13740c188ec81b7) (w 0x26405080db1452 0x1d32016c019005a 0xa5204cc90b0b7a 0x145c04c85b90bbe)) (q (w 0x185c3da89b51412 0x1d46728b33051a 0x102050c02d0032 0x2860508019005a) (w 0x36e01482590301 0x38600c81070431 0x1ed41a8835300ed 0x242c47c8617158a))) (q (q (w 0x2840168019100e 0x177c1a8829480ef 0x1ed44cd8be10a2e 0x284075cac50c2e) (w 0x4060db82dc81db 0x6401680ed19c9 0x1dc6728b33051a 0xd142038c5e80ef)) (q (w 0x1ed41cc89b50c6a 0x28a426c8619094e 0x28401482cf01db 0x6403b40a181aa) (w 0x23a203bc0a1005a 0x54401a40a18bba 0x26d431984d902d6 0x1ed456289d31336))))) (q (q (q (q (w 0xd9c1b4861700b2 0x1d400c81571a12 0x1dc014831d0426 0x1acc336887a806b) (w 0x16f421f87bf052a 0x201c47c86171c42 0x1d4551802d020e 0x6403b8059030a)) (q (w 0xca081c5b10052 0x1f4c17281298746 0x26d449d8465082a 0x1ed43d9835113a6) (w 0x145c71087d5158a 0x201c45e88f90c2e 0x1544016801911da 0xd403b821300ea))) (q (q (w 0x75c2a741578206 0x20d420f843b0d7a 0x12d431a87dd0a2e 0x1ecc4e989b51276) (w 0x22cc30f8a290f6a 0x1d401687f311ca 0x55c08180350426 0x1194094808c8303)) (q (w 0x18d43ee86c5082a 0x274c4da893b0b82 0x1ed43d9866709ca 0x22d430f8a291c42) (w 0x1dc2a8802d0fee 0x3ae14680ea811b 0x40c0ab8181011a 0xd601a821300ea)))) (q (q (q (w 0x158c28b82a31885 0x139c1a8866d0646 0x28a43ea8ac50f7e 0x22a440388f90c2e) (w 0xb400c810711da 0xaa2046c03500ea 0x1ed43dd89b50f42 0x1fcc44f86191452)) (q (w 0x40e046803500ea 0x1cac2ef8e27023d 0x139c4da87a10cda 0x1ed43dd87bf09ca) (w 0xb5c45089f1055a 0x1d4075802d0fee 0x3ae081808d006a 0x1dc105801900b2))) (q (q (w 0x265404a40778052 0x174450481e30186 0x23e46a1808d0faa 0x41c47688a9117a) (w 0x19b43d9893b136a 0x1ed44cd81410f7e 0x6401a80770c32 0x3aa01ac02d00ea)) (q (w 0x36a01ac0350b62 0x1de01482cf0126 0xd401680191659 0x38c472408d8b62) (w 0xd403b80e1005a 0x239203bc0350a22 0x23401a802d0eb6 0xb3c06a80ec812b)))))) (q (q (q (q (q (w 0xbea061c08d0052 0x249c55e86cf16fa 0x1ecc49d89d314c2 0x1ed44da863506a2) (w 0x144c0d240db8c3e 0x41c06d82ad06f6 0x1efc336802d03de 0x119436386bf07de)) (q (w 0x18d41a885630d6a 0xfac30f87b5136a 0x28a4271828d01c2 0x2543ad80771166) (w 0xb601a808d0186 0xd601482cf0125 0xd6401a81350f61 0xc4c16780d510f2))) (q (q (w 0x4341ad40358052 0x1de01680190052 0x367c279825b06b5 0x145c2ef858d0c82) (w 0x132c03b846909e2 0x134401a847f08fa 0x1da2046c02d0032 0x19046cf83a90a8a)) (q (w 0x145c321858d0cea 0x177c03b846909e2 0x186415687bb0da2 0x132c083808d0892) (w 0x134401a847f08fa 0xd6a01ac02d0032 0xbba046c02d0032 0x8041058baf07b2)))) (q (q (q (w 0xc4c01481df011a 0x1f940b484ec811b 0x2f9413980470cca 0x1124156872b09ae) (w 0x19d43638763011a 0x177c28b86430ad2 0x266c3d086d1045e 0xb543da87bb13a6)) (q (w 0x11a403a847f09e2 0x6423e810700ee 0x674016803505ea 0x3bc05c4035805a) (w 0x16421c810f012e 0x11e29b82cf0b42 0x10043f283570061 0x99c049846b08fe))) (q (q (w 0x11dc023899b059e 0x11f44e9822f0bba 0x6401686190f6a 0xcf41bd40318052) (w 0x2f8c0f981a505ee 0x11fc35f86c70d6a 0x145c04986430ad2 0x11dc023803108d2)) (q (w 0xb3c2ef822f0bba 0x125c23e81070052 0x24ec3da899b13a6 0x18643df866d0f66) (w 0x84c00c802d006a 0x177c2f6801c8063 0xb400c847d020e 0x11e01886190cce))))) (q (q (q (q (w 0x1b244988a61099d 0x1e423b82ab0d82 0x14542ef85dd003a 0x199c24b847d020e) (w 0x1ecc49d87b513a6 0x84c00c80350c32 0x24c23f847b008e 0xc40168029059e)) (q (w 0x7601680310a1a 0x41c25480b100ad 0xb400c847d055a 0x11a42ef87268063) (w 0x7422482ad0062 0x18643df86670cda 0xb400c847d020e 0x760ff80288033))) (q (q (w 0xb648588070311 0xa416782e7052d 0xc667d846f05d6 0x130424e8a9f17b5) (w 0x4242d084d910e2 0xd14018403580d6 0x62c03580351372 0xa40848177059e)) (q (w 0xb62d88213005a 0x1c42018cb970829 0xb742b18489036e 0x274c2a4834f18ce) (w 0xd64da863502d6 0x13643da80a30939 0x11e4378a290c32 0x14a402bc0f30541)))) (q (q (q (w 0xb3c0a8803504aa 0x136401484a90426 0xd42708030806b 0x274c4fa848b0426) (w 0x1ed44da863502d6 0xb451484d90c32 0x622018c02d008e 0x1ed44e9824113ea)) (q (w 0x84c2f4801d0c32 0x54c14440358062 0xa4167881b16a2 0x119c6558522808f) (w 0x10741cb83e30112 0x35c227806f0766 0x32b417684470ae2 0xa4167831103be))) (q (q (w 0x36c52f40598032 0xfbc35f86c700b2 0x1204270835108ca 0xd144e989f5008e) (w 0x2b1426c816b0f6a 0x33940df8a290c32 0xc40168213006a 0xd7c2408dd6806b)) (q (w 0x152416e81b70cde 0x18d40b58c67069e 0x1ecc4e989b513ea 0x122c30c8a290f6a) (w 0xb4109803510de 0x1314613402d8062 0x6dc0da866f0902 0x13842a4834f05ba))))))) (q (q (q (q (q (q (w 0x1044056403189c6 0x11e0c488e8806b 0x301c05d834505d9 0x26d44fa8047180a) (w 0x185c3da89d31336 0x84c01482cf0622 0x16600e85e9005a 0xb0c1e385551171)) (q (w 0x15041d181bb0e46 0x24423286650f92 0x2d8450480bf087a 0x18cc1388167180a) (w 0x11c26e847b180e 0x266c4da878513ea 0x18643da87bb13a6 0x84c2f4801d00b2))) (q (q (w 0xa202cc4a9005a 0x11402b406b810a 0xd1426c815104aa 0xb3c0358ac50c66) (w 0x18643da89b50052 0x112a035c05900af 0x8c39b86ab000e 0xd4421e805d0ac6)) (q (w 0x18cc5b087fd017e 0x137423d8c05180e 0x26d438789f500d6 0x18643da89d31336) (w 0xc9c02c8c691666 0x161c01680190052 0x1cdc355803480b3 0x1742b180070f92)))) (q (q (q (w 0x18cc05f843d0046 0x7b450483510922 0x7bc26e8c05180e 0x26d44cd8029064e) (w 0x1ed44e989f50e1e 0x11c0ff80190c2e 0x161c10980290bd2 0x185c3da89d313ea)) (q (w 0xa82003c02d00b2 0xa40ef802389b2 0xc8c2ef8098806b 0x18cc4dc82710a2e) (w 0x266c70a89d313ea 0x2ccc30b87b5136a 0x145c00b809880d7 0x5e00c8c690c62))) (q (q (w 0x119435f8a6105f1 0x39400b8ac506a2 0x1374272803514be 0x33945998e1500d6) (w 0x19b44fa800718d2 0x274c4cd89b51276 0x185c3da87b30f7e 0xb4109801900b2)) (q (w 0x26840808926800f 0x5ac0698073069e 0x26d44fa8635008e 0x28a43da89d31336) (w 0x42401682130c32 0x19ba00bc00710de 0x274c4da81b701a6 0x1ed43d984e505ba))))) (q (q (q (q (w 0x28a44d0835306a2 0x17a405086191a52 0x1c084886f002e 0x1042003c02d0426) (w 0x1cdc3558be90706 0x18cc21e805d0ac6 0x266c4da870f180a 0x1ed41a98351004e)) (q (w 0xc9c30b89b91352 0x5e23d84dd0052 0x9e08480311061 0x15c4037824f07f5) (w 0x20bc0e5402d8982 0xd14223895506e2 0xb3c51489b90b42 0x1c00c81c30052))) (q (q (w 0xd65a9848c8063 0x95c18082e906e1 0x1274016853f0286 0x83401884d90942) (w 0xb3c3e1894f006a 0xa5a023c029000e 0xcfc5da8aab105e 0x106202cc2cf0866)) (q (w 0x26d427085e50fba 0x9043da89d313ea 0x11c00380590c32 0x9c405a405d8052) (w 0x27d402e8a291372 0x186412087b513a6 0xa4023800700b2 0xd5c1278aaa808f)))) (q (q (q (w 0xa402ec33f0802 0x9c400b812280d7 0x1ac12e8a291372 0x18643da89d313ea) (w 0x11e0238587000e 0x16640a8805f0541 0x93c514804509b2 0xa4200808506ae)) (q (w 0x21c4384045808e 0xc426c80010ae2 0xa43e18035041a 0x11c0208047000e) (w 0x5c5994007808a 0x161c0238045000e 0xc61968384800f 0x1ed44e989f506bd))) (q (q (w 0x122c30e8a29158a 0x106003886f0212 0x21bc1968c63040d 0x274c51484d9158a) (w 0x10400c861d0f6a 0x2422020c0070212 0x941f784270796 0x1ed427084e306a2)) (q (w 0x18745148ac51342 0x104003886f0212 0x2a8a003c007174e 0x54c0304025802e) (w 0x23c0928dab0a72 0x7402c4041859e 0x255c003401d8052 0x102022c029059e)))))) (q (q (q (q (q (w 0x11e003802906ee 0xbc425780d710e1 0x7640fd853b068a 0x13644da85710c6a) (w 0xb3c30c8a290f6a 0x10dc06f40598052 0x1862b68a9d00bf 0xd441f783cb093d)) (q (w 0x20c427184e100d7 0x2b144e989b5141a 0x184037c6170f6a 0x424003804700b2) (w 0x14e41fa4047808a 0xbb202cca951b56 0xb3c02c81c3024a 0x28a426c80070052))) (q (q (w 0x1ed44da8635068a 0x42400c80470c32 0x6bc2fc4077808a 0x1f0c00c8c7b10a2) (w 0x72a042c4a10502 0x12741cc80851bb6 0x13640038029059e 0x26d431a834513a6)) (q (w 0x11c51486190f6a 0x138403580450212 0x283431a816b00ee 0x28a43da89d3136a) (w 0x11e02281090c32 0x6410e8a610595 0x1ecc49d878b048a 0x13941a884650d7e)))) (q (q (q (w 0x20c40b589d3141a 0x2b1430b87b5136a 0x10dc1fa406b8212 0x1de2b6827b1462) (w 0x26d441884d90052 0x11400386170f6a 0x229c01d88dc810b 0x6d4519403b9122)) (q (w 0x73401d852d0b1e 0x21e00c8029064e 0x17a4498827b0816 0x13643dd872d0f16) (w 0xfbc36b83f30e7a 0x13940b5808506a2 0x26d44188ac5040e 0x185c3da89d3141a))) (q (q (w 0x1140848007008e 0xdec3f18b6a8113 0x229c47b83230546 0xd8a046c0191122) (w 0x914017840f07a6 0x20ac10e83990746 0x1544069808d0a5a 0x134014893b068a)) (q (w 0x1ccc1f987210032 0xf9c562835107de 0x1eec368878b000e 0x28343df866d0f66) (w 0x20c4272816b13a6 0x2b1430b87b5136a 0x2b1410380850212 0x1ed44e989b51062))))) (q (q (q (q (w 0x11408480470c2e 0x10c4415402f8112 0xbc00c803b010e 0xfbc39e86d70e66) (w 0x81c272835107e6 0x1cb43c585e9010a 0x5ac4e98a0d0f76 0x185c3da89b51062)) (q (w 0x1140848047158a 0x23ac1e583ee805f 0xbc27084dd06a2 0x26d4506883102d6) (w 0x185c56287b513a6 0xbe0228109008e 0x34201dc6850051 0x712023c3510bbe))) (q (q (w 0x25ec29a8539176a 0x1046d5808f04f2 0x2ed2020c0290032 0x1644298a7b066a) (w 0x3834290404d8622 0x42451484d9000a 0x11401781bf0032 0x13644988000810b)) (q (w 0x42401780071452 0x4240374001808a 0x60008085008a 0x7c00883dd0e81) (w 0xc444d78d09175e 0x1be0038029059e 0x15c00b80af11d9 0x1ed44e981450b0e)))) (q (q (q (w 0x84c01780010c2e 0x24c40a3401780de 0x357408489d3028a 0x1ed44da8831005e) (w 0x15e00380010c2e 0x20c402b84dd1705 0x26d4017806f002e 0x84c00086170f6a)) (q (w 0x2aec22c817a802f 0x34241b48baf0022 0x80401480190622 0xd1405982f280af) (w 0x32bc6db80571aba 0x34240fc816d06d2 0xa41678311135e 0x7ec27440578032))) (q (q (w 0x1be29b82cf03b2 0xa82043c4d902a1 0xd141b8824f077e 0x168400780871372) (w 0x5c0df8057059e 0xbc30b87b5136a 0x3e014800700de 0x26d400780230c65)) (q (w 0x1c03786170f6a 0x100c023400f8052 0x3c0128b2d158a 0x5c4e981450b0e) (w 0xbc00086170f6a 0x274c0358206801f 0x6fc02b81090426 0x3c6ae8831002e)))))))) (q (q (q (q (w 0x185c3da89b5005e 0x82003c0070002 0x20c4003802709ba 0x1ecc1098017001e) (w 0x1ed43c589b513a6 0x23b2003c0010c2e 0x20c404284dd02ea 0x26d40a28007008a)) (q (w 0x430b87b513a6 0x43c0164001805e 0x32f424e87c3129e 0xa4007c177000f) (w 0x61c543877e802f 0x143401a849703d6 0x423b80170892 0xa41678957003a))) (q (q (w 0x5c2f084ac802f 0x2200ec00108ee 0xb0c162846b0906 0x256c17e83770bc6) (w 0x84c026849701ca 0x154425684cb0052 0x185c3d9874f1276 0x7400b804108d2)) (q (w 0x2600c8001090e 0x178c16284831019 0x3940f1895b08d6 0xc7c02c84970016) (w 0x1d3c28b80090892 0x11a430b87b31276 0x121c26580290082 0x400b84ad0032)))) (q (q (q (w 0x24c402f4009803a 0x15b428884690f4e 0x12cc1de85608017 0x17a4498846b0bc6) (w 0x112428a87bb0e5a 0x121c30c801d0016 0x5c25680090032 0x4004850d0002)) (q (w 0x24000835a8013 0x2423e822f0076 0x190411440098002 0x13cc1a18d9f017e) (w 0x1ed44cd89d30996 0x11ec00c84870c2e 0x2e000800908fe 0x12f422e842301f9))) (w 0x1dfc00883bd08da 0x2ebc0ef80fb003e 0xa416782f50622 0x178426)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1024121),(1,8620279126821318086459317257699351),(2,14765211738),(3,1085496717108273324),(4,1745017),(5,14500888348550411198555),(6,162738928459817),(7,1085496717108273321),(8,13825851550),(9,15705358456),(10,8892371093253319483561),(11,48854017487706943360989602115679051822),(12,1253497),(20,1523833),(21,2804202359321729925138),(24,1085488470770778202),(25,1787965339641208836),(26,15772344503),(27,1085496717980852314),(28,596758131850810790703481036890),(30,8560329699926010437783),(31,127008828219545),(36,71335294236811554704269461),(39,13423018121),(40,13423149193),(41,4427515840556748226578),(42,175929981460525),(45,1058472919515455657),(46,132506923262042),(48,8892371093253722276009),(49,13135613073079688339529),(50,72846451641945226355220570),(51,127246305522956249309265966),(52,14020565944643720781949),(54,72845713691102090444071081),(55,1058472918575816867),(56,8707921669663915311274),(57,1531292598487629901),(58,14295441498),(59,8892371096000756260954),(60,27179466782),(61,14295687321),(62,1603457396385792045),(63,14765695129),(64,117111008805013),(65,8523364138240628416665),(69,8523364145937344028841),(73,117109935120537),(77,195720250761257),(78,13893099702),(79,3615953696698321485849),(83,792319104647217761613498253316),(85,1085494518219350169),(86,856739739850376759401481920540),(91,4612100397427566608443),(94,960752695830166113020264284164),(96,8892371092702154383529),(98,1243008891927830546),(99,7158165452001922769049),(100,106663500783765),(101,8486340043503918055506),(102,168800160838114074760371021824595750780932),(103,1062978720179347546),(108,1040449725718397090),(110,7220768101439668890828003988439044),(115,1878069769794969629),(116,36270984619175515766669335),(120,1085494517279563929),(127,584378731421095033251739131994),(130,873787398689087578),(133,1058470171138957402),(136,12483231802),(138,102266796179507),(139,1085497818096574554),(140,959374485253185689),(141,131957033337000),(142,15436021862),(144,1085478023397187737),(146,127007888654485),(147,824246153520554120),(152,15772475575),(154,129205301174428),(155,3800443657084633423922),(158,15772328026),(159,10201530392),(164,7932973754488771240105),(165,102814874558554),(166,14228062292),(167,6863017558368046047368),(169,873801142919979098),(170,126458267263176),(173,119998431797099966738358276),(174,14362280022),(176,7261909811586718593734115078774819),(177,11807285363036572155936),(178,968384433354104985),(182,117658147291287),(183,13422755912),(184,1015928),(185,89470841233535086639783961),(188,8892389107651426312282),(190,127008023158984),(191,16107110512),(200,12214796342),(202,1085494518085132471),(203,15704457322),(207,8523364140989608812664),(211,1085496718316445897),(217,983045),(222,11275272232),(224,8486470648442867982489),(225,101717040758936),(227,100067035119783),(228,127558852616387),(231,16108011640),(234,72846451641945776983703735),(235,1315075283132653602),(243,108202661200070158718353438),(244,15533122346360974778418),(248,14362279967),(250,11438017253677828890665),(251,927846539149631608),(257,1085494518219088025),(260,114852565058361690081705988),(263,15704457325),(272,1085494517279678633),(275,116561655300165),(277,15704457315),(278,107598382901814371255902238),(283,8560118007651766681736),(284,8892371085554120368237),(287,1914088669464338473),(294,6715416575933798350996),(296,15237848374478392541266),(297,1058459173606678686),(303,7010591510957722460310),(315,64080447677696165569814578),(317,14765604954),(323,596758434229925232387277930665),(332,1085496718316462249),(333,581901641826318762526434058398),(335,72846525437915524630921382),(336,1058466871261806682),(344,49483795013662),(345,72846340749794557503545480),(348,1396146123605008409),(350,927844889882189994),(351,4464521940138549551129),(364,118210252169369),(365,102815948292244),(366,2804103279580172009500),(368,8486470648442867957913),(383,1396148323769171990),(386,3210116312178861694984),(387,4612127421224354021426),(388,69823066997088299727077529),(390,409874297281257480),(394,129206375243866),(395,1085496718316347575),(396,129206240960602),(399,14832803930),(400,14832738394),(405,3210075767688862597124),(406,1085488469965471834),(408,121509659238490),(411,873787398823305306),(417,1531333830576349204),(426,68726054101069),(429,16108011644),(430,118210990293150),(432,8892393622248183373992),(437,12819316918),(438,3357649720278539010052),(441,127558852468899),(447,8892398125846266847322),(452,128451984265228652957433923),(454,8892371093251910197417),(461,4169356015610334773252),(463,4888632709277018603949185345855578),(470,120958829715546),(479,14832468058),(480,8539137107193483349970083763175428),(488,574469165813545554062035067031),(496,1058470170333626458),(503,1747438439814627332),(504,15705358460),(505,1769956437951479812),(506,990898583200088154),(508,129207381909594),(512,129205167030362),(523,127242615620160267573485572),(525,1085496717980688557),(527,26307600414),(534,186923084324941),(540,129758144258138),(543,1769983380348436484),(548,11275305000),(550,71032915262001801730646185),(553,8634031099576289296471),(554,8671010163268890681434),(557,64080447677696165905399890),(560,131957301805228),(562,1783467236833591300),(564,14362312790),(565,13422788680),(571,15436054630),(574,16107143280),(575,14228095060),(579,10201563160),(587,12214829110),(598,15704490090),(613,1015813),(629,15704490083),(632,117661972267091),(633,109959484973125),(634,16107143275),(636,8670992145022291894363),(637,121510330466394),(639,968380583385440407),(644,1085478024403820697),(658,208922913775675),(659,8486470664936549056665),(684,26106093614),(689,1805985234970443780),(703,27447902238),(710,26105724958),(740,1711436585058869325),(743,508961185731854340),(764,132506789314720),(765,112162736734356),(771,127008761372871),(790,1085496715363246236),(800,1747458785141817348),(801,26575487006),(803,14905428604010761609250),(814,1787965338231652356),(816,26307051550),(818,544986138151632969),(820,3615976216347537907748),(822,3547457),(829,28110846098317549125206020),(832,574474002033274293251248373930),(833,255041944849009797557095907332),(834,15772475579),(838,49483794989086),(840,1747412050193326098),(849,3514649),(851,3186971),(854,129660910084843282132140099),(859,37782916801079878193963058),(863,3252517),(869,26106224670),(871,213861655527428),(872,3481897),(873,504461439227248670),(874,3547433),(876,3219755),(878,233103042428978),(882,231453774987314),(883,3615953696699328118806),(885,563009331009085466),(886,3449189),(888,3449143),(891,1042465502581863159758189944836),(892,3383611),(893,3416379),(895,3383643),(902,3984938119419493163028),(917,1657386792527724585),(918,3481929),(919,3514697),(930,4612194975768520573001),(931,3449173),(933,1085496718316200105),(937,3449175),(949,1517754858818732036),(950,1058472920455069883),(961,3449191),(962,3481959),(963,7220780480840172506153940813053956),(967,16108044408),(970,1603340848153141321),(972,792304596947023523660511256580),(976,3481969),(981,129207784521901),(993,1745053),(995,68727060521001),(1006,25502392365),(1016,831994842449396930543895257113),(1018,970644126849359521332597170201),(1028,1058470169930973340),(1043,227054654545955),(1045,195720318378052),(1047,11476992165),(1048,208922913775708),(1066,1441184869194620952),(1081,68725651243040),(1082,846771849044107412),(1087,1711436585126027349),(1166,14295793817),(1171,66527030820914),(1172,68726389317673),(1173,1085496718316462281),(1176,15503909065),(1181,3383607),(1191,132507057873052),(1197,1396163716932059161),(1198,3481957),(1211,1603335349118509092),(1229,3416405),(1239,127005875314838),(1241,208915598811195),(1242,3416445),(1247,208915598639163),(1251,104466222637210),(1257,3416421),(1266,110512261275801),(1269,2941285),(1275,8707921653169563066538),(1284,208915598581789),(1291,8560329705973458854046),(1293,121510263562434),(1298,14228742341),(1299,563000534982959129),(1311,68726724976688),(1316,195720251088973),(1339,1414163272303042586),(1340,68725650989081),(1346,3615953698347857403929),(1365,103366643761306),(1366,170982447611963),(1373,129208120033446),(1374,170427993702447),(1395,14429905049),(1399,1085494518219350199),(1415,228712847433778),(1420,1261054626854281224),(1428,563009331613106212),(1429,10330559504839807803414),(1444,270248416926629930),(1447,12101392913613734617113),(1456,1531274456948449348),(1460,1396163717200535577),(1472,486442641329258546),(1486,100065961246871),(1492,968382783750889624),(1494,209464213651524),(1495,842274297670394025),(1497,14765654049),(1498,13691756731),(1505,1711436585461522509),(1506,209463542431794),(1516,1531274456545771587),(1518,208915598770235),(1520,1531271707766530077),(1521,1531399801005580317),(1522,1531271707766693965),(1539,1711436583985127484),(1549,1589427),(1551,860288694569083016),(1556,175925887229977),(1566,175930249420841),(1573,126457461932231),(1575,1878102211629654123),(1597,14429905055),(1602,195720318345284),(1609,127558851551271),(1611,8560329682881567023240),(1612,1896066026765459524),(1625,7896107292886314451095),(1629,1067474619668471956),(1661,14295597204),(1668,127006345191593),(1683,105015575634078),(1690,229263006474299),(1695,118211325837465),(1700,13893099706),(1715,963883583378350277),(1733,1058467421688979645),(1743,544982289659494429),(1746,1062978718501462174),(1766,231454446280772),(1798,10805797016),(1810,1058458075168858268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2471972 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x56c02a84df0199 0x19b426584970586 0x1ed44cd842d0f7e 0x161c10980170c3a) (w 0x5e014805d0bd2 0x44c26c84751765 0x29405484930686 0x16fc642401d88f6)) (q (w 0x7432e83a300aa 0x11a400b844902c2 0x1e3436487250a22 0x1e42bf8643124e) (w 0x132c29585e50ab2 0x1a8c3dd878513a6 0x161c3df866d0f7a 0x10b423d85150bd2))) (q (q (w 0x1ed44cd802900ba 0x11fc00c84870c3a 0x2af200bc0010012 0x1d2c369849701ba) (w 0x1ed44e984cb0426 0x11ac33285151276 0x11a449584f31b3e 0x18743d985e90a22)) (q (w 0x11ec00b84770b0e 0x2423f802900ba 0x341f9401d8002 0x1fc41de873d0ace) (w 0x367c00e8449169e 0x14dc495846b09e6 0x5c288847708d2 0x17a402e847b085a)))) (q (q (q (w 0x1ed44cd84cb0052 0x18743dd872d0da2 0x2423f8019090e 0xcc4555400d8002) (w 0xefc1ab824f0f56 0x14dc014806f0542 0x42c15e8680802f 0x100408d8357049e)) (q (w 0x7629b82cf1262 0x7e0d18be106f9 0x2f9427686650179 0x1d7c00f86410e56) (w 0x11a427885170b1a 0x5c22482ad003a 0x1efc336899b0996 0x341ad847d0bbe))) (q (q (w 0x18743da87bb0f42 0x64243800908fe 0x2f200bc0290002 0x198400583e7057e) (w 0x145423d842d0b1a 0x3423e85df002e 0x1e843da899b0996 0x64243861d0f76)) (q (w 0x2e000800908fe 0x29a006c00107e2 0x132c0d0818f1656 0xfbc0d18162802f) (w 0x1f400b858d0dbe 0x132c01483270426 0x1efc33687bd0d46 0x1ed44e98a4909d6))))) (q (q (q (q (w 0x187400584ad0bc6 0x2423f8019090e 0x24c423540178002 0x145428b846902e6) (w 0x1ef435187bb0da2 0x3400c84870c3a 0x7600080170892 0x11ac4988be308d1)) (q (w 0x1ed44cd8b190086 0x1efc33687bd0d46 0x2423f84870c3a 0x5c0008449001a) (w 0x12b2006c0190bd2 0x74000800b0d96 0x341f740198bd2 0x5c224809b0032))) (q (q (w 0x12b452484cb0bd2 0x18743da89d30016 0x13d4000800908fe 0x6000800b095a) (w 0x271c19d814b1c49 0x191a004cbb5059e 0x145c365400b8586 0x5e0008170801b)) (q (w 0x5ba00cc0010365 0x76000814d026e 0x4a00fc00108b5 0x362c43a40218002) (w 0x1fc67d8c1b0946 0xc2011c0d50126 0x4f40104025863e 0xa6188806c804f)))) (q (q (q (w 0x289a016c2b50c05 0x1454330843f09c6 0x64408a85e50d6e 0xd2c08e852b0052) (w 0x4440108023027e 0x400c8017004e 0xa6288815c8047 0x8e00080270046)) (q (w 0xe2c5128a1b04f5 0x15e4284804b0812 0x55413d402788ea 0x1be40c68a76805f) (w 0x13644df87c50d1a 0xc1c01385e5005e 0x12a45738191022a 0x4441a5811d0a56))) (q (q (w 0x400b8023029a 0x1e1c4f581e6804f 0x1b9a017c0190a56 0xe29586dd0006) (w 0x79c01780e70f01 0xd5428b8003058e 0xbd4090816f0786 0x11e408382130a56)) (q (w 0x1982001c001002e 0x2824194843f0522 0x1f1428b86fd17ba 0xc08a825103d2) (w 0x14ac013815d08f2 0x534088834b023a 0x400b80190046 0x1d1c5ec80528007)))))) (q (q (q (q (q (w 0xb1c3e585e50a2a 0x137423d8c070592 0x4441a5852b060e 0x9e00b8001029a) (w 0x1418c8105129d 0xbe0bc827b01fe 0x7f40a4818506dd 0x179411884390d1a)) (q (w 0xefc2e281dd056a 0x5e4027814f005e 0x47401380210952 0x418880030046) (w 0x66412f8336805f 0x7f418540318622 0xc640b680310022 0xb341fc827b000a))) (q (q (w 0x1714016403b8622 0x15e401d802d877e 0xacc008403b88ea 0x38340b685f90062) (w 0xfe413d80050632 0x136405b40318622 0xec113804f0062 0x444010802f02ba)) (q (w 0x8c0018027029a 0xbe0008017023a 0x11d419685790059 0x146258ba8805b) (w 0x684346403184f6 0xc401dc4d910e6 0xd2c254802d0bca 0x474011813f004e)))) (q (q (q (w 0xc01781110042 0x572013c001002e 0xbc0c88027150a 0x8c0a68003027e) (w 0x4088811d0a56 0x1c2c42a8a768007 0x7d437786f10df6 0x6f42f2834b0322)) (q (w 0x8e00b8001023a 0x179449484e70655 0x474295835502ba 0x9e00080170032) (w 0x14c20983a30711 0x209c39b82c90d06 0x1f343e2857f03d2 0x9c4df85170f96))) (q (q (w 0x179408880210b0e 0x11e408e852b06aa 0x5c00c800102ba 0x1ec0a68511004f) (w 0x41c0118ae702ba 0x400181bd0222 0x138c270836c8047 0x6400b85e51252)) (q (w 0x152410a8554805b 0x19b421f83bd06ea 0x12cc33086ed0f06 0x14543e587d10346) (w 0x9401689bf10e6 0x1794088834b0a56 0x400b8019027e 0x5c5d68bdc805b))))) (q (q (q (q (w 0x168401d80fe805f 0x14ac0bc8227005e 0x12a409f85e50696 0xc0de8023005a) (w 0x5c08e81110042 0x19b43cc40318002 0x301c3e885150077 0xb40a683550062)) (q (w 0x24a4088834b0a56 0x4fc08e8003037a 0x400b80190046 0x30a4263868c805b) (w 0x1bec38589bf14ee 0x32c37786f1136a 0x12a4016819103ea 0x4742f281110696))) (q (q (w 0xc0de8023027e 0x532011c001002e 0x6f40108027027a 0x144400080230006) (w 0xe000802302ba 0x86000805d0025 0x253c51280490259 0x279420483d1079a)) (q (w 0x11d42bc85090096 0x8e18e82cf0126 0x1bb416181d712ed 0x28241a987cb060e) (w 0x6400b85bd087e 0x9c5d6887e804f 0x179432186610d7e 0x534295816f044e)))) (q (q (q (w 0x65a013c001002e 0x9c011802d8bc2 0x2b9c0c880210a2a 0xb3c08e82130126) (w 0x13e2011c0010006 0x27dc2cc859b013a 0x32ec2fd882f0026 0x149c67d850106ae)) (q (w 0xb3c03a80d500fe 0x8400140278002 0x6b409a802c8043 0x704028812f05d6) (w 0x59418980f905c2 0xb600082cf023a 0x2824018c6f70f95 0x1454321866107e6))) (q (q (w 0x137423d852b06aa 0xb40c880170032 0x1794013814d0042 0x47401181bd1252) (w 0x8e00080170006 0x6dc3e58a0905b9 0x19a42de85bb0e8e 0x89c00f801d16c2)) (q (w 0x137423d852b02de 0x760008017029a 0xc4463d8baf06b9 0x9e53c8016803f) (w 0x198421f803110fd 0x1374013847b0c86 0x14542f280170032 0x53400e801f0322))))))) (q (q (q (q (q (q (w 0x4109813f0a56 0x740078012803b 0x840118003023a 0xd4009400f8002) (w 0x14f420d401d8002 0x18b4003824d0102 0xb3c3e1801d0026 0x400780230006)) (q (w 0x24a4013836c8007 0x14ac26e83550bca 0xc0a68019002e 0x4fc010800f037a) (w 0xe000811d0046 0x6427284e707e5 0x14440104007802e 0xe000800302ba))) (q (q (w 0x5c03f8d35161d 0x1ec0c881150052 0x3e00080750222 0x1f2c0cb820f1b99) (w 0x247403486850732 0x5c000800f0006 0xc1c680c0801f 0xc49880608027)) (q (w 0x14440d38038803b 0x2da437789b50a4a 0x4c0c8801d02ba 0x444007813f0006) (w 0x128a00fc001002e 0x8ac0178399024a 0xb3408881d5041e 0x860008003032a)))) (q (q (q (w 0x145c1d3823f0075 0x149401787cd0fa2 0xd2c0cb820f0456 0x4c400080170032) (w 0x6540b7802102ba 0x6f4007813f0006 0x7e0008111003e 0x168426c823d00e1)) (q (w 0x2f7429289bf0652 0x24c458789b50df6 0x5c0c8834b0006 0x57c33d40218002) (w 0x26fc53b85110b76 0x26d437d8bdd0fba 0x840ae8b690dde 0xd2c00f8191022a))) (q (q (w 0x3c09f848b0222 0x7e00080170032 0xa2010c00f0049 0x4010800315de) (w 0x8c0be80028047 0x8e00080210052 0xa4001893101b1 0x1dea012c0010042)) (q (w 0xe741de882b0d5a 0x178c02984b3081a 0x2c3c28a860d058a 0x65c107822b189e) (w 0x743b6816f0386 0x7c16780031262 0x8c00781910042 0x401281b10036))))) (q (q (q (q (w 0x40108029002e 0x1408b8598801f 0x12f42b38b9d038e 0x1fc200dc0030a6e) (w 0x266c396873b00c6 0x1bbc37986cf13a6 0x44408a8b69013e 0x10c18284790bd2)) (q (w 0x5c007814d0322 0xa7a00ec0010032 0x1746d2825306d6 0x9ec20586ac803f) (w 0x183423284d90066 0x2c3c61e8a091062 0x25744e9866d0f9a 0x20ac1aa877b0efa))) (q (q (w 0x7c0cb820f0456 0xf427f8d3f0ab6 0xef41ee83db01ee 0x6440de84b3096e) (w 0x2ac5738203044e 0x64007814d0006 0x31a00fc001002e 0xdcc50b81ab0392)) (q (w 0xc2b58313007e 0x11d41bf83608043 0x1492011c00301e2 0x8ac0888115178a) (w 0x1982012c001002e 0x145c61e85e3000e 0x5c0ae877d0cda 0x5342a380078002)))) (q (q (q (w 0x2f143ee40278002 0x3432183ef0066 0x6400b81910a2e 0xf4c008828b0002) (w 0xeb41cc83a307fe 0x136427284e7004e 0x3c0a6815d08f2 0x6f423a80030ad6)) (q (w 0xf02008c001002e 0x20c43e585e30a2e 0x8ac0cb814d08f2 0x9e00080170032) (w 0x65c11580250022 0x8e401081910046 0x57423c800301e2 0x4007814d003e))) (q (q (w 0x10e40644011802e 0x4ac185894f040a 0xa6c07a81ab024e 0x17401b80510612) (w 0xfc18982cd0e96 0x1f742b140218006 0x29406287cd0d2a 0xd5438684e712ba)) (q (w 0x8ac22987951702 0x41c0108197041e 0x440b7822708f2 0x7c0ae800f029a) (w 0x8600080170032 0xfba011c0650005 0x1a42012c019001a 0x1b9424a82c5001a)))))) (q (q (q (q (q (w 0x943ee87cb0e8e 0x8ac01384e509ce 0x6440a68479032e 0x1bf2012c001002e) (w 0x2d2419482a300ce 0x4441a581150322 0x1b4a016c0170002 0x1684375818d0522)) (q (w 0x6f4016823d0b32 0x14dc02e80230222 0x840c880250b0e 0x57423c8011044e) (w 0x15442f48107003e 0x5c007814d0006 0x4c400140118002 0xe3400a81f6803f))) (q (q (w 0x5600080031a12 0x2c643f887dd0ed5 0x2574351872f0f9a 0x10c3ca83550ef6) (w 0x83c1158015037a 0x5342f4801f032e 0x89c0b78011027e 0x6400780031262)) (q (w 0xa00ac001002e 0x634158401f8532 0x8600b86eb147e 0x1bc434681e10571) (w 0xad43e585e3046a 0x13641df883103ba 0x83c010811100ee 0x4fc2b6801f032e)))) (q (q (q (w 0xc498804f0952 0x5c00880150322 0x181c00d401f8002 0x5ca00dc0030a6e) (w 0x1dec3be86a30daa 0x6c0cb820f0f2a 0x5bc00a801f037a 0x4fc0a684a91262)) (q (w 0x400780030022 0x8dc1df839e802b 0x8040098311009e 0x4e001856d0442) (w 0xaa00dc0cf0005 0x14bc376874700c6 0xbc59481590f96 0x6c2d0894f17ba))) (q (q (w 0x89c1a58043060a 0x17418b811102de 0x5740078003029a 0x4fc00a8013037a) (w 0x6e00080170022 0x1f7450485c907dd 0xfba00fc0170032 0x19b45f18073187a)) (q (w 0x7c3e587d10e8e 0x6f400d81970d96 0x53423c85170026 0x3c008801502ba) (w 0x4e00080170032 0x83c11c805d050d 0x11d4001856b0b42 0x2da200dc001002e))))) (q (q (q (q (w 0x7a010c017155a 0x40a6800d801a 0xbf464984b0803f 0x6443e586f10ea6) (w 0x65c00680258002 0x6c010811100ba 0xc0a684790ad6 0x4c0c880e5001e)) (q (w 0x540ae8011027e 0x740de400d8002 0x5bc0ae805d0046 0x9400f401b8002) (w 0x53423c80030ada 0x1e5200ec001001e 0x9c00e81bd000e 0x89c00d8197041e))) (q (q (w 0x644072800d02de 0x4fc00a815d0026 0x4007814d0022 0x361138b60800f) (w 0xc4c16c819f0105 0x1cb43fa40118002 0x2d841868749087e 0x13742f4813f0086)) (q (w 0x3c2dd814d000e 0x4e00080170032 0x89c00980110051 0x1d2c0de823902de) (w 0x3c0038003041e 0xa008c0170002 0x4014401395de 0x1f2a009c0070026)))) (q (q (q (w 0x53426e86331932 0x1c0088013044e 0x4600b8001001e 0x165c20580ad1579) (w 0x282436983ef0d4e 0x24ec37f87cb137e 0x14545b087430e8e 0x16ec29b892b044e)) (q (w 0x168410785a70b7a 0x1c26e85510bd2 0x440c8800f029a 0x5c00080190006) (w 0x24c43a3800c8023 0xc00886330f96 0x3c0a6800709ba 0x1c01480170002))) (q (q (w 0x40bf40038002 0x40e740078006 0x3e2a8800d8006 0x4600385b1002d) (w 0x643e585170411 0x1182009c007002e 0x325c18a80c910ea 0x167c1f088090b32)) (q (w 0x8f4025831d13ca 0x1be44ad8329027e 0xd2c3e587c50de2 0x14dc08881151366) (w 0x24c40ae81910ae6 0x4006800300b6 0x13ea00ac007002e 0x2040a983f505b6)))))))) (q (q (q (q (w 0xe6a00dc00d08aa 0x1f2c50487dd1786 0x7600b8019000e 0x2411b8c1f1a4d) (w 0xc741508321077e 0x16c03785730096 0x2c17e4009801a 0x4fc03c80e512b6)) (q (w 0x74378800903e2 0x5740c882130bbe 0x1bc00d814d1262 0x4007805b002a) (w 0x1132004c00d000e 0x2e00680090116 0x1bac099831f0009 0x40c881110022))) (q (q (w 0x145c1164005802e 0x1bb437880e905fe 0x9dc009852f0a62 0x177c0a680110426) (w 0x3e0038001001e 0x3c375818d0d19 0x64408a80050bbe 0x2400881110016)) (q (w 0x1a140038001002e 0x4646594005801a 0x35241b7808b1ace 0x3424100819b1576) (w 0x26006805b135e 0x4e409d85cf0d6d 0x5c00380190dd6 0x440048191022a)))) (q (q (w 0x260008111000a 0x53402d874502dd 0x1c00b8001001a 0xcbc1a682428017) (w 0x107c20b86d914ee 0x14442ef88270a2a 0x1be40058191022a 0x137443f87cb0f8a)) (q (w 0x444004814d08f6 0x5c00280110b0e 0x1a1400080070032 0x1f1c0de4005801a) (w 0x5c0008111000a 0x1e3c0068685000e 0x30002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h90 h105 h108 h112 h114 h122 h123 h125 h191
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u55 := (R (R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u47 := (R (R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u5 := Z3893
  have u69 := Z3894
  have u39 := (R u55 (R u47 (R u7 Z1978 7) 47) 55)
  have u111 := (R u47 Z2382 47)
  have u119 := (R u55 Z2806 55)
  have good : Claims4 f s2471972 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3928,(R u1 Z6 1),(R u1 Z6 1)⟩,Z933,(R Z1847 u108 108),(R Z2907 u119 119)⟩,⟨⟨(R u71 Z308 71),Z4015,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1099 70),(R u57 Z2076 57),Z3380⟩,⟨⟨Z521,Z4135,Z521,Z521⟩,Z1350,(R u112 Z2366 112),Z3599⟩,⟨(R u70 Z679 70),(R u1 Z1644 1),(R Z2696 u114 114),Z3786⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3949,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z976 u28 28) u52 52),Z1889,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z370 1),Z4038,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3436⟩,⟨Z564,(R u90 Z1417 90),(R u112 (R (R Z2484 u108 108) u111 111) 112),Z3644⟩,⟨(R u32 Z745 32),(R u50 Z1699 50),Z2753,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3971,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1025 u5 5),Z1926,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z428,Z4075,Z428,Z428⟩,(R u57 Z1229 57),(R u47 Z2277 47),Z3495⟩,⟨(R Z604 u5 5),(R Z1479 u125 125),(R u50 Z2547 50),Z3703⟩,⟨(R u65 Z821 65),Z1749,Z2781,Z3866⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3993,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1063 6),Z2023,Z3325⟩,⟨⟨Z480,Z4110,Z480,Z480⟩,(R u90 Z1298 90),Z2337,Z3546⟩,⟨(R u6 Z644 6),(R u90 Z1525 90),(R Z2643 u119 119),Z3743⟩,⟨Z898,Z1795,(R u63 (R u55 Z2817 55) 63),Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3932,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z945,(R Z1851 u108 108),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z312 71),Z4021,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,Z2086,Z3386⟩,⟨⟨Z528,Z4153,Z528,Z528⟩,(R Z1371 u123 123),(R u112 Z2371 112),Z3615⟩,⟨(R u47 (R u7 Z695 7) 47),Z1661,(R u55 Z2703 55),Z3792⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3955,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z990,(R Z1900 u69 69),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z382 1),Z4044,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1176,Z2170,Z3443⟩,⟨(R Z575 u108 108),(R (R Z1450 u31 31) u61 61),Z2488,Z3653⟩,⟨(R u112 Z769 112),(R u50 Z1707 50),(R u50 Z2759 50),Z3837⟩⟩,⟨⟨⟨Z164,Z3975,Z164,Z164⟩,Z1034,(R u70 Z1941 70),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u90 Z450 90),Z4081,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u57 Z1235 57),(R u47 Z2289 47),Z3505⟩,⟨Z613,(R u32 Z1484 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3712⟩,⟨(R u65 Z832 65),(R Z1769 u39 39),Z2788,Z3875⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3997,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1071 6),(R u112 Z2042 112),Z3335⟩,⟨⟨Z493,Z4117,Z493,Z493⟩,(R u90 Z1312 90),(R Z2351 u48 48),Z3559⟩,⟨(R u6 Z651 6),Z1572,Z2678,Z3752⟩,⟨Z905,Z1812,Z2859,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,(R (R Z1875 u5 5) u39 39),(R u121 Z2943 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4027,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u55 (R u7 Z1126 7) 55),(R (R Z2138 u44 44) u58 58),Z3412⟩,⟨⟨(R Z548 u28 28),Z4158,(R Z548 u28 28),(R Z548 u28 28)⟩,(R u90 Z1403 90),(R u63 (R u47 Z2394 47) 63),Z3623⟩,⟨(R u71 Z714 71),(R u65 Z1679 65),Z2732,Z3816⟩⟩,⟨⟨⟨Z88,Z3959,Z88,Z88⟩,Z998,(R u6 Z1912 6),Z3178⟩,⟨⟨(R u65 Z396 65),Z4065,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1193,(R (R Z2194 u44 44) u59 59),Z3469⟩,⟨(R Z579 u108 108),Z1456,(R u57 (R u50 Z2497 50) 57),Z3660⟩,⟨Z792,Z1721,(R u50 Z2764 50),Z3854⟩⟩,⟨⟨⟨Z190,Z3981,Z190,Z190⟩,Z1041,(R u70 Z1950 70),(R u112 Z3307 112)⟩,⟨⟨(R u90 Z459 90),Z4087,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u121 (R u90 Z1251 90) 121),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3512⟩,⟨Z622,(R u32 Z1496 32),Z2594,Z3718⟩,⟨Z845,Z1777,(R Z2801 u114 114),Z3879⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4005,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1077 6),Z2049,Z3351⟩,⟨⟨Z503,Z4121,Z503,Z503⟩,(R (R u90 Z1320 90) u122 122),(R u112 Z2357 112),Z3575⟩,⟨(R u70 Z664 70),(R (R Z1585 u96 96) u127 127),Z2682,Z3763⟩,⟨Z919,(R (R Z1825 u44 44) u52 52),(R (R Z2885 u52 52) u64 64),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3943,(R u65 Z32 65),(R u65 Z32 65)⟩,Z957,Z1881,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4033,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1148 71),(R (R Z2143 u44 44) u58 58),Z3425⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4163,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1410,(R (R u47 (R Z2404 u39 39) 47) u48 48),Z3633⟩,⟨(R u71 Z726 71),Z1693,(R (R Z2748 u119 119) u125 125),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3967,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1002,(R u6 Z1921 6),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z417 u105 105),Z4071,(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1213 u96 96),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3483⟩,⟨Z596,Z1475,(R u121 Z2528 121),Z3675⟩,⟨(R u1 Z804 1),(R Z1744 u114 114),Z2768,Z3861⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3987,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1051 u69 69),(R u71 Z1991 71),Z3319⟩,⟨⟨Z469,Z4104,Z469,Z469⟩,(R u121 Z1258 121),Z2329,Z3519⟩,⟨Z633,(R u90 Z1513 90),Z2624,Z3724⟩,⟨(R u90 Z873 90),Z1784,(R u63 (R u55 Z2808 55) 63),Z3900⟩⟩,⟨⟨⟨(R (R u7 (R Z298 u5 5) 7) u39 39),Z4009,(R (R u7 (R Z298 u5 5) 7) u39 39),(R (R u7 (R Z298 u5 5) 7) u39 39)⟩,(R u70 Z1091 70),(R u57 Z2067 57),Z3373⟩,⟨⟨Z510,Z4128,Z510,Z510⟩,(R (R (R Z1345 u28 28) u31 31) u59 59),Z2361,Z3589⟩,⟨(R u70 Z673 70),(R (R u32 (R Z1611 u31 31) 32) u64 64),Z2692,Z3780⟩,⟨Z926,Z1832,Z2902,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3929,(R u1 Z15 1),(R u1 Z15 1)⟩,Z937,Z1848,(R Z2908 u119 119)⟩,⟨⟨(R u71 Z309 71),Z4017,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1100 70),(R u57 Z2078 57),Z3382⟩,⟨⟨Z522,Z4136,Z522,Z522⟩,Z1353,(R u112 Z2367 112),Z3602⟩,⟨Z682,(R u1 Z1647 1),(R Z2697 u114 114),Z3787⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3950,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z977 u28 28) u52 52),Z1890,Z3096⟩,⟨⟨(R u1 Z373 1),Z4039,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1168 32),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3437⟩,⟨Z565,Z1421,(R u112 (R Z2485 u111 111) 112),Z3645⟩,⟨(R u32 Z751 32),(R u50 Z1701 50),(R u50 Z2754 50),Z3830⟩⟩,⟨⟨⟨Z161,Z3972,Z161,Z161⟩,(R Z1027 u5 5),(R u70 Z1935 70),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z434,Z4078,Z434,Z434⟩,(R u57 Z1231 57),(R u47 Z2280 47),Z3498⟩,⟨Z609,(R Z1480 u125 125),(R u50 Z2551 50),Z3707⟩,⟨(R u65 Z824 65),Z1754,Z2782,Z3868⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3994,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1065 6),(R (R Z2033 u39 39) u48 48),Z3328⟩,⟨⟨Z481,Z4111,Z481,Z481⟩,(R u90 Z1301 90),Z2339,Z3550⟩,⟨(R u6 Z647 6),(R u90 Z1526 90),(R Z2644 u123 123),Z3746⟩,⟨Z900,Z1797,(R u63 (R u55 Z2821 55) 63),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3933,(R u65 Z21 65),(R u65 Z21 65)⟩,Z947,Z1852,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z313 71),Z4022,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,Z2117,Z3388⟩,⟨⟨Z529,Z4154,Z529,Z529⟩,(R Z1372 u123 123),Z2372,Z3616⟩,⟨(R u7 Z697 7),(R u65 Z1670 65),(R u55 Z2704 55),Z3803⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3956,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z993,(R Z1901 u69 69),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z383 1),Z4045,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1178 32),(R u47 Z2181 47),Z3446⟩,⟨(R Z576 u108 108),(R (R Z1451 u31 31) u61 61),(R u57 (R u50 Z2490 50) 57),Z3654⟩,⟨(R u112 Z772 112),(R u50 Z1710 50),(R u50 Z2760 50),Z3839⟩⟩,⟨⟨⟨Z187,Z3976,Z187,Z187⟩,Z1035,(R u70 Z1944 70),(R Z3210 u122 122)⟩,⟨⟨Z451,Z4084,Z451,Z451⟩,(R Z1237 u26 26),(R Z2301 u61 61),Z3508⟩,⟨Z616,(R u32 Z1485 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3713⟩,⟨(R u65 Z834 65),(R Z1772 u39 39),Z2793,Z3876⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3998,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),Z2043,Z3337⟩,⟨⟨Z495,Z4118,Z495,Z495⟩,(R (R u90 Z1317 90) u122 122),(R Z2352 u48 48),Z3560⟩,⟨(R u6 Z653 6),(R (R Z1582 u96 96) u127 127),Z2679,Z3753⟩,⟨Z907,(R (R Z1820 u44 44) u52 52),(R u55 Z2862 55),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3940,(R u65 Z26 65),(R u65 Z26 65)⟩,Z951,(R (R Z1876 u5 5) u39 39),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4028,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u55 (R u7 Z1129 7) 55),(R (R Z2140 u44 44) u58 58),Z3415⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4159,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u90 Z1404 90),(R u47 Z2395 47),Z3625⟩,⟨(R u71 Z717 71),(R u65 Z1682 65),Z2736,Z3817⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3960,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z999,(R u6 Z1915 6),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z399 65),Z4066,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1196,(R (R (R (R Z2217 u105 105) u108 108) u111 111) u123 123),Z3470⟩,⟨Z580,Z1457,(R u57 Z2499 57),Z3661⟩,⟨(R u1 Z795 1),Z1724,(R u50 Z2765 50),Z3858⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3982,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1043,(R u70 Z1951 70),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z460,Z4088,Z460,Z460⟩,(R u121 (R u90 Z1252 90) 121),(R (R Z2326 u111 111) u125 125),Z3514⟩,⟨Z625,(R u32 Z1497 32),(R u55 Z2607 55),Z3719⟩,⟨(R u50 Z849 50),Z1778,(R Z2802 u114 114),Z3881⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4006,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1079,(R u112 Z2051 112),Z3352⟩,⟨⟨Z504,Z4123,Z504,Z504⟩,(R (R u90 Z1321 90) u122 122),(R u112 Z2358 112),Z3577⟩,⟨(R u70 Z667 70),(R u32 Z1601 32),Z2683,Z3775⟩,⟨Z921,Z1826,Z2896,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3944,(R u65 Z33 65),(R u65 Z33 65)⟩,Z963,Z1883,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4034,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1150 71),Z2161,Z3427⟩,⟨⟨Z554,Z4165,Z554,Z554⟩,Z1411,(R u112 Z2477 112),Z3635⟩,⟨(R u71 Z729 71),Z1695,(R (R Z2750 u119 119) u125 125),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3968,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1003,(R u6 Z1923 6),Z3198⟩,⟨⟨Z421,Z4072,Z421,Z421⟩,(R Z1214 u96 96),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3488⟩,⟨Z599,(R Z1476 u125 125),(R u121 Z2529 121),Z3689⟩,⟨(R u1 Z806 1),(R Z1745 u114 114),(R u50 Z2770 50),Z3862⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3988,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1053 u69 69),(R u71 Z1997 71),Z3320⟩,⟨⟨Z474,Z4107,Z474,Z474⟩,(R u121 Z1260 121),Z2334,Z3524⟩,⟨(R u6 Z635 6),(R u90 Z1514 90),Z2630,Z3733⟩,⟨(R u90 Z876 90),Z1786,(R u55 Z2810 55),Z3901⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4010,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1093 70),(R u57 Z2070 57),Z3375⟩,⟨⟨Z513,Z4129,Z513,Z513⟩,(R (R Z1346 u28 28) u59 59),Z2362,Z3591⟩,⟨(R u70 Z674 70),(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),Z2693,Z3782⟩,⟨Z928,Z1835,Z2903,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3930,(R u1 Z16 1),(R u1 Z16 1)⟩,Z939,(R Z1849 u108 108),(R Z2909 u119 119)⟩,⟨⟨(R u71 Z310 71),Z4018,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1102 70),(R u57 Z2081 57),Z3384⟩,⟨⟨Z526,Z4137,Z526,Z526⟩,Z1365,(R u112 Z2368 112),Z3613⟩,⟨Z686,(R u1 Z1649 1),(R Z2699 u114 114),Z3789⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3951,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z981,Z1892,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z376 1),Z4042,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1172 32),(R (R Z2168 u105 105) u122 122),Z3439⟩,⟨Z570,(R Z1426 u96 96),(R u112 (R (R Z2486 u108 108) u111 111) 112),Z3651⟩,⟨(R Z761 u48 48),Z1704,Z2755,Z3833⟩⟩,⟨⟨⟨Z162,Z3973,Z162,Z162⟩,(R Z1028 u5 5),(R u70 Z1938 70),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z442 u26 26),Z4079,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u57 Z1232 57),Z2281,Z3500⟩,⟨Z610,Z1481,(R u50 Z2560 50),Z3708⟩,⟨(R u65 Z828 65),Z1760,Z2783,Z3873⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3995,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1067 6),(R (R Z2035 u39 39) u48 48),Z3331⟩,⟨⟨Z484,Z4113,Z484,Z484⟩,(R u90 Z1307 90),Z2346,Z3553⟩,⟨(R u6 Z648 6),(R Z1531 u96 96),(R (R Z2645 u119 119) u123 123),Z3749⟩,⟨Z902,Z1798,(R u63 (R u55 Z2824 55) 63),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3934,(R u65 Z22 65),(R u65 Z22 65)⟩,Z948,Z1869,(R u57 Z2928 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4023,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),Z2122,Z3390⟩,⟨⟨Z532,Z4155,Z532,Z532⟩,(R Z1373 u123 123),Z2374,Z3619⟩,⟨(R u47 (R u7 Z701 7) 47),(R u65 Z1673 65),(R u55 Z2713 55),Z3810⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3957,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z994,Z1905,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u1 Z385 1),Z4046,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u32 Z1181 32),(R u47 Z2183 47),Z3456⟩,⟨(R Z577 u108 108),(R (R Z1452 u31 31) u61 61),(R u57 (R u50 Z2493 50) 57),Z3656⟩,⟨(R u112 Z778 112),Z1715,Z2761,Z3840⟩⟩,⟨⟨⟨Z188,Z3979,Z188,Z188⟩,Z1037,(R u70 Z1947 70),(R u112 Z3302 112)⟩,⟨⟨(R u90 Z453 90),Z4085,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u121 (R u90 Z1246 90) 121),Z2311,Z3509⟩,⟨Z618,Z1490,(R (R u50 Z2566 50) u58 58),Z3715⟩,⟨(R u65 Z835 65),Z1774,Z2794,Z3877⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4003,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),(R u112 Z2045 112),Z3339⟩,⟨⟨Z496,Z4119,Z496,Z496⟩,(R (R u90 Z1318 90) u122 122),(R Z2353 u48 48),Z3572⟩,⟨Z656,(R (R Z1583 u96 96) u127 127),Z2680,Z3756⟩,⟨Z913,(R (R Z1823 u44 44) u52 52),(R u55 Z2863 55),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3941,(R u65 Z27 65),(R u65 Z27 65)⟩,Z952,(R (R Z1878 u5 5) u39 39),Z3052⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4029,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1139 71),(R (R Z2141 u44 44) u58 58),Z3417⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4160,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u90 Z1405 90),(R u63 (R u47 Z2398 47) 63),Z3627⟩,⟨(R u71 Z720 71),(R u65 Z1685 65),Z2745,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3961,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1000,(R u6 Z1918 6),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z405 65),Z4067,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1202,(R (R (R Z2218 u105 105) u108 108) u111 111),Z3472⟩,⟨Z587,Z1466,(R u57 Z2502 57),Z3663⟩,⟨(R u1 Z798 1),Z1730,(R u50 Z2766 50),Z3859⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3985,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1045,Z1952,Z3317⟩,⟨⟨(R u90 Z463 90),Z4102,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u121 Z1255 121),(R (R Z2327 u105 105) u125 125),Z3515⟩,⟨(R Z627 u69 69),(R Z1506 u26 26),(R (R Z2618 u52 52) u59 59),Z3721⟩,⟨(R u50 Z858 50),Z1780,(R Z2804 u114 114),Z3896⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4007,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1086 70),(R u112 Z2054 112),Z3353⟩,⟨⟨Z506,Z4126,Z506,Z506⟩,Z1322,(R u112 Z2359 112),Z3578⟩,⟨(R u70 Z668 70),(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),Z2690,Z3776⟩,⟨Z924,Z1828,Z2897,Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3945,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z973 u28 28) u52 52),Z1884,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4036,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1153 71),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3433⟩,⟨Z556,(R u90 Z1415 90),(R u112 (R (R Z2482 u108 108) u111 111) 112),Z3641⟩,⟨(R Z735 u111 111),(R u50 Z1696 50),(R Z2751 u125 125),Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3969,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1004,(R u6 Z1924 6),Z3199⟩,⟨⟨Z422,Z4073,Z422,Z422⟩,(R Z1215 u96 96),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3489⟩,⟨(R Z601 u5 5),(R Z1477 u125 125),(R u121 Z2531 121),Z3690⟩,⟨(R u1 Z809 1),Z1746,(R u50 Z2771 50),Z3863⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3991,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1057,(R (R Z2005 u111 111) u119 119),Z3321⟩,⟨⟨Z477,Z4108,Z477,Z477⟩,(R u121 Z1261 121),Z2335,Z3531⟩,⟨(R u6 Z641 6),Z1516,(R (R Z2641 u119 119) u123 123),Z3735⟩,⟨(R u90 Z882 90),Z1789,(R u63 (R u55 Z2811 55) 63),Z3902⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4011,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1095 70),(R u57 Z2072 57),Z3376⟩,⟨⟨Z516,Z4130,Z516,Z516⟩,(R (R (R Z1347 u28 28) u31 31) u59 59),Z2363,Z3593⟩,⟨(R u70 Z676 70),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2694 u114 114),Z3783⟩,⟨Z929,Z1837,Z2904,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3931,(R u1 Z17 1),(R u1 Z17 1)⟩,Z942,(R Z1850 u108 108),(R Z2910 u119 119)⟩,⟨⟨(R u71 Z311 71),Z4020,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),(R u57 Z2083 57),Z3385⟩,⟨⟨Z527,Z4138,Z527,Z527⟩,(R Z1370 u123 123),(R u112 Z2369 112),Z3614⟩,⟨(R u7 Z688 7),(R u1 Z1650 1),Z2700,Z3791⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3952,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z986,Z1895,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z379 1),Z4043,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1174 32),(R (R Z2169 u108 108) u122 122),Z3441⟩,⟨Z574,Z1428,(R u112 (R Z2487 u108 108) 112),Z3652⟩,⟨Z766,(R u50 Z1705 50),(R u50 Z2758 50),Z3835⟩⟩,⟨⟨⟨Z163,Z3974,Z163,Z163⟩,Z1032,(R u70 Z1940 70),(R Z3208 u125 125)⟩,⟨⟨(R Z446 u26 26),Z4080,(R Z446 u26 26),(R Z446 u26 26)⟩,(R u57 Z1234 57),Z2283,Z3501⟩,⟨Z612,(R u32 Z1483 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3710⟩,⟨(R u65 Z830 65),(R Z1768 u39 39),Z2787,Z3874⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3996,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1069 6),(R u112 Z2039 112),Z3333⟩,⟨⟨Z490,Z4114,Z490,Z490⟩,(R u90 Z1309 90),Z2348,Z3557⟩,⟨(R u6 Z650 6),Z1571,(R (R Z2646 u119 119) u123 123),Z3750⟩,⟨Z903,Z1799,(R u55 (R Z2829 u39 39) 55),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3935,(R u65 Z23 65),(R u65 Z23 65)⟩,Z949,(R (R Z1874 u5 5) u39 39),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z315,Z4026,Z315,Z315⟩,(R u55 (R u7 Z1120 7) 55),Z2135,Z3408⟩,⟨⟨Z538,Z4156,Z538,Z538⟩,(R Z1374 u123 123),Z2380,Z3620⟩,⟨(R u47 (R u7 Z704 7) 47),(R u65 Z1676 65),(R Z2725 u61 61),Z3811⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3958,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z995,(R u6 Z1909 6),Z3158⟩,⟨⟨Z391,Z4063,Z391,Z391⟩,Z1186,(R u47 Z2188 47),Z3458⟩,⟨(R Z578 u108 108),(R (R Z1454 u31 31) u61 61),(R u57 (R u50 Z2496 50) 57),Z3658⟩,⟨(R Z786 u96 96),Z1720,Z2762,Z3841⟩⟩,⟨⟨⟨Z189,Z3980,Z189,Z189⟩,Z1039,(R u70 Z1949 70),(R u112 Z3304 112)⟩,⟨⟨(R u90 Z457 90),Z4086,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u121 (R u90 Z1249 90) 121),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3510⟩,⟨Z619,Z1491,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3716⟩,⟨Z840,Z1775,(R Z2800 u114 114),Z3878⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4004,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1076 6),(R u112 Z2048 112),Z3341⟩,⟨⟨Z501,Z4120,Z501,Z501⟩,(R (R u90 Z1319 90) u122 122),(R u112 Z2356 112),Z3574⟩,⟨(R u70 Z661 70),(R (R Z1584 u96 96) u127 127),Z2681,Z3757⟩,⟨Z916,(R (R Z1824 u44 44) u52 52),(R u55 Z2869 55),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3942,(R u65 Z31 65),(R u65 Z31 65)⟩,Z954,Z1880,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4030,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1144 71),(R Z2142 u58 58),Z3422⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4162,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1409,(R u63 (R u47 Z2401 47) 63),Z3629⟩,⟨(R u71 Z723 71),(R Z1687 u105 105),(R (R Z2747 u119 119) u125 125),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3962,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1001,(R u6 Z1920 6),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z408 65),Z4068,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1210 u96 96),(R (R (R (R Z2219 u105 105) u108 108) u111 111) u123 123),Z3475⟩,⟨Z590,Z1468,(R u121 Z2525 121),Z3670⟩,⟨(R u1 Z800 1),(R Z1742 u114 114),Z2767,Z3860⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3986,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1048,(R u71 Z1988 71),Z3318⟩,⟨⟨(R u90 Z466 90),Z4103,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u121 Z1257 121),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3517⟩,⟨(R Z628 u69 69),(R u90 Z1512 90),Z2623,Z3722⟩,⟨(R Z866 u26 26),Z1783,(R Z2805 u114 114),Z3897⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4008,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1089 70),Z2060,Z3372⟩,⟨⟨Z507,Z4127,Z507,Z507⟩,(R (R (R Z1344 u28 28) u31 31) u59 59),Z2360,Z3579⟩,⟨(R u70 Z670 70),(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),Z2691,Z3778⟩,⟨Z925,Z1831,Z2898,Z3919⟩⟩⟩,⟨⟨⟨⟨Z35,Z3946,Z35,Z35⟩,(R (R Z975 u28 28) u52 52),Z1886,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4037,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1158 u119 119),(R (R Z2165 u105 105) u108 108),Z3434⟩,⟨Z559,(R u90 Z1416 90),(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3642⟩,⟨Z739,Z1698,(R (R Z2752 u119 119) u125 125),Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3970,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1013,(R u6 Z1925 6),Z3200⟩,⟨⟨Z425,Z4074,Z425,Z425⟩,Z1216,Z2276,Z3491⟩,⟨(R Z602 u5 5),(R Z1478 u125 125),(R u121 Z2532 121),Z3696⟩,⟨Z814,Z1748,Z2777,Z3864⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3992,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1060 6),Z2011,Z3323⟩,⟨⟨Z478,Z4109,Z478,Z478⟩,(R u90 Z1296 90),Z2336,Z3545⟩,⟨(R u6 Z642 6),Z1517,(R (R Z2642 u119 119) u123 123),Z3742⟩,⟨(R Z894 u114 114),Z1794,(R u63 (R u55 Z2815 55) 63),Z3903⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4012,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1097 70),(R u57 Z2074 57),Z3378⟩,⟨⟨Z519,Z4134,Z519,Z519⟩,(R (R Z1348 u31 31) u59 59),Z2365,Z3596⟩,⟨(R u70 Z677 70),Z1640,(R Z2695 u114 114),Z3784⟩,⟨Z931,(R Z1846 u108 108),(R Z2906 u119 119),Z3927⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
