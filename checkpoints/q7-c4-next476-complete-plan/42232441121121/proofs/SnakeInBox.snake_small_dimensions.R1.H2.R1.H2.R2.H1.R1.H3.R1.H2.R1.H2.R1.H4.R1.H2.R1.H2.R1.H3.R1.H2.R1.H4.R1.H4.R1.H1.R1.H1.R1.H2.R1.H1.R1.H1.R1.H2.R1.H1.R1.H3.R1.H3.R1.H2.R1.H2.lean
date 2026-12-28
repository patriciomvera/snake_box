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
private def s2473764 : Store4 := (node (node (node (node (node (lf 286739) (lf 58827831877675) (lf 14966972619) (lf 1859763)) (node (lf 1450129) (lf 3959840787) (lf 1810525) (lf 3350935)) (node (lf 828750302635278472) (lf 68723570860077) (lf 15772442819) (lf 16912449543)) (node (lf 2617548835) (lf 127007486189767) (lf 8389500973) (lf 126457259802696))) (node (node (lf 565253) (lf 3288703019) (lf 16174948553) (lf 140754468831420)) (node (lf 10182728842672787832836) (lf 103366442500260) (lf 139103053766861) (lf 3187075)) (node (lf 120409073901723) (lf 105015844192414) (lf 131407277777095) (lf 16107315312)) (node (lf 3020234789) (lf 128107132035269) (lf 7584211047) (lf 16644751446))) (node (node (lf 6198790635083801870468) (lf 3288719399) (lf 121510330671253) (lf 3211529)) (node (lf 47832447000599) (lf 855785096552431766) (lf 6376054815) (lf 14362386518)) (node (lf 12684861595) (lf 13624729795) (lf 136904835670185) (lf 100066832859176)) (node (lf 88859811084653856798556166) (lf 120410416439491) (lf 131407411994799) (lf 16913465468))) (node (node (lf 9961593105864873607174) (lf 7583703087) (lf 122060220711062) (lf 3195163)) (node (lf 7895918115861830975622) (lf 32989308665882) (lf 140752388325536) (lf 11275395112)) (node (lf 10671579287) (lf 954875284410613892) (lf 1071986469458493610) (lf 126456051843126)) (node (lf 26940786663461) (lf 15906480331) (lf 132507191877809) (lf 26940786663461)))) (node (node (node (lf 1335429) (lf 102816082665643) (lf 16040845519) (lf 140754200363192)) (node (lf 1812111379) (lf 1466531) (lf 68725718605901) (lf 3162443)) (node (lf 50031738724379) (lf 11658900734477227884572) (lf 7315677221) (lf 12215001142)) (node (lf 3422871587) (lf 127008023109831) (lf 139104127639757) (lf 138551887888456))) (node (node (lf 1613957) (lf 11879686315) (lf 5704933395) (lf 17249050873)) (node (lf 10537312403) (lf 103366442385556) (lf 14832803997) (lf 10201636888)) (node (lf 981886983952629915) (lf 491552) (lf 1044962122311188646) (lf 16912621692)) (node (lf 11611185315) (lf 1044949476249747592) (lf 7584210991) (lf 131956025983066))) (node (node (lf 368669) (lf 11879702695) (lf 120960574849172) (lf 3260685)) (node (lf 84022336846697872777953286) (lf 16711622839) (lf 14967038159) (lf 15436128358)) (node (lf 12684861589) (lf 1613893) (lf 1117020816129196200) (lf 117659019165736)) (node (lf 127004935774371) (lf 1053955576194228418) (lf 1080995317645164718) (lf 127004935774371))) (node (node (lf 1433735) (lf 132503030849709) (lf 423388948615282714) (lf 3195173)) (node (lf 13745371906056) (lf 103916399648923) (lf 1859683) (lf 13422878792)) (node (lf 14966579351) (lf 56629748359235) (lf 7584194667) (lf 138550679928886)) (node (lf 128104447402149) (lf 15906480325) (lf 141303419314385) (lf 128104447402149)))) (node (node (node (lf 1597575) (lf 129205167038635) (lf 62127843418185) (lf 2072701)) (node (lf 10403094675) (lf 12282388627) (lf 12839352759550854397980) (lf 3342667)) (node (lf 10404224882845128286226) (lf 139100906021037) (lf 59380205125668) (lf 14228267092)) (node (lf 11476967587) (lf 8486466157489704943750) (lf 1135039063399416012) (lf 128657088397396))) (node (node (lf 581639) (lf 11879686309) (lf 6107586627) (lf 3162371)) (node (lf 14295441557) (lf 3691298838) (lf 139103053717661) (lf 12214902838)) (node (lf 2214830101) (lf 4765294659) (lf 132506789404873) (lf 109961363914776)) (node (lf 56627600613411) (lf 50033081278531) (lf 7449927759) (lf 131956831289446))) (node (node (lf 1679505) (lf 12819226795) (lf 51682885648406) (lf 3211535)) (node (lf 100615985504407) (lf 12416524441) (lf 1004422578034032798) (lf 16107217008)) (node (lf 2214846487) (lf 5704851525) (lf 495455339820105770) (lf 131952670539816)) (node (lf 100617059360931) (lf 5436448837) (lf 62129789829168) (lf 100617059360931))) (node (node (lf 1695919) (lf 1080961229026328720) (lf 122610379350171) (lf 3309863)) (node (lf 101715094462613) (lf 855787295844221082) (lf 811043) (lf 15435874311)) (node (lf 2214830105) (lf 56630151012419) (lf 7315742797) (lf 119859250413626)) (node (lf 6789194545579406164104) (lf 5436465223) (lf 8892402629997261095088) (lf 6789194545579406164104)))) (node (node (node (lf 873787397950718084) (lf 129205167022243) (lf 132505178595529) (lf 141304224653533)) (node (lf 801725406134829203) (lf 12416606357) (lf 14832853149) (lf 3277149)) (node (lf 120407060603027) (lf 1135011022429847708) (lf 60480052543526) (lf 15436226662)) (node (lf 15235080355) (lf 43985364631560) (lf 1135039063399170220) (lf 119861129461846))) (node (node (lf 1630343) (lf 15906349229) (lf 50583239802948) (lf 3227907)) (node (lf 30238247673875) (lf 105015642742935) (lf 52232909938719) (lf 13422862408)) (node (lf 6241361941) (lf 3615931174303144902723) (lf 128108608430249) (lf 128653061865496)) (node (lf 56628003266595) (lf 12175328519692063703115) (lf 132507192090799) (lf 16644915306))) (node (node (lf 1679517) (lf 16040583343) (lf 14899929286) (lf 3227925)) (node (lf 118208171532435) (lf 1116994424628641944) (lf 17248805025) (lf 16912523388)) (node (lf 10805829787) (lf 117111747289283) (lf 131407411962027) (lf 109963377180726)) (node (lf 6715398561535624495238) (lf 7315497029) (lf 132507192107241) (lf 6715398561535624495238))) (node (node (lf 401425) (lf 3959873587) (lf 122060556427418) (lf 3162419)) (node (lf 6789122479188201341064) (lf 1548349) (lf 7181459491) (lf 16107044871)) (node (lf 10805829785) (lf 113812943986883) (lf 7584194637) (lf 16644522042)) (node (lf 8560118009301034123400) (lf 14027448523) (lf 811091) (lf 8560118009301034123400))))) (node (node (node (node (lf 548899) (lf 58827831861283) (lf 16040714443) (lf 1851570)) (node (lf 1712273) (lf 11289668611578869858322) (lf 51133398294605) (lf 3162439)) (node (lf 828750302635262088) (lf 68723570860061) (lf 15772442787) (lf 16912539772)) (node (lf 2885984291) (lf 127008023060679) (lf 139104396091627) (lf 128656283091016))) (node (node (lf 1122437) (lf 3288703013) (lf 8855378520966094717072) (lf 140754468700348)) (node (lf 10182981046450943836164) (lf 103366442500244) (lf 139103053766813) (lf 3219847)) (node (lf 120409073868947) (lf 105015844126878) (lf 128108608413863) (lf 2031633)) (node (lf 10773096719422698307588) (lf 128106595131529) (lf 62129856897103) (lf 138552827412566))) (node (node (lf 7379382255801213173892) (lf 3154468903) (lf 14765695172) (lf 3178765)) (node (lf 47830836371475) (lf 855784546461073558) (lf 14967070935) (lf 14630469637)) (node (lf 14832345243) (lf 15235342531) (lf 1117024664621465800) (lf 102265856147496)) (node (lf 88859811120685952352403462) (lf 129207314800843) (lf 1080995317913796814) (lf 88859811120685952352403462))) (node (node (lf 1302673) (lf 3288703017) (lf 1794139) (lf 3277083)) (node (lf 7896026205551489900678) (lf 32989308600346) (lf 1153043565163184288) (lf 12214919222)) (node (lf 12819095707) (lf 954875284611965060) (lf 1062978719843958954) (lf 128655075131446)) (node (lf 22542538801160) (lf 14027432133) (lf 141303419347177) (lf 22542538801160)))) (node (node (node (lf 1597573) (lf 129204361732267) (lf 8781650092566125297862) (lf 17181909176)) (node (lf 3422724115) (lf 1466515) (lf 68725718605853) (lf 3195211)) (node (lf 50029859659795) (lf 12685107373) (lf 7248560196) (lf 12482723857)) (node (lf 6644097059) (lf 7896134315035445444742) (lf 139104127639725) (lf 117661971955796))) (node (node (lf 73735) (lf 11611234469) (lf 6107619411) (lf 17249050865)) (node (lf 14295408787) (lf 1499191) (lf 16980353229) (lf 11274616837)) (node (lf 1286173) (lf 4026925088) (lf 1071984270166769830) (lf 92369177608216)) (node (lf 11611218085) (lf 1044949476249731208) (lf 7449960551) (lf 16644784218))) (node (node (lf 630829) (lf 12819243183) (lf 120960574849172) (lf 3293453)) (node (lf 87421443301523) (lf 101717107875993) (lf 14967038111) (lf 15704342533)) (node (lf 14832345237) (lf 4899512387) (lf 1117024664621220008) (lf 119858042454056)) (node (lf 100617059377319) (lf 1053962173398221003) (lf 1076488969238724782) (lf 100617059377319))) (node (node (lf 1695879) (lf 132503030849705) (lf 414381199000682522) (lf 3309861)) (node (lf 17593863946248) (lf 105015911276699) (lf 843875) (lf 14228185172)) (node (lf 14966841503) (lf 47834058006599) (lf 68727060930667) (lf 109963645616186)) (node (lf 128105521160359) (lf 15906611405) (lf 141303419314353) (lf 128105521160359)))) (node (node (node (lf 1335443) (lf 102816082649251) (lf 12396576851988690042896) (lf 8389492828)) (node (lf 10403111059) (lf 12550824099) (lf 14832853205) (lf 3178833)) (node (lf 87421711769747) (lf 139100906021021) (lf 7248314404) (lf 14362484822)) (node (lf 15235063971) (lf 1646665) (lf 1135039063399415980) (lf 131955623329876))) (node (node (lf 1122439) (lf 12685025453) (lf 6107586579) (lf 3187075)) (node (lf 14295474325) (lf 105015777091751) (lf 9298154428528259072156) (lf 12482723845)) (node (lf 4093911069) (lf 5033730115) (lf 132506789404841) (lf 116558433779736)) (node (lf 30239724216359) (lf 58829979607107) (lf 7449927727) (lf 16644882534))) (node (node (lf 1286277) (lf 16040452267) (lf 47834259308566) (lf 3244303)) (node (lf 118208171548823) (lf 16711622825) (lf 14967087313) (lf 2031621)) (node (lf 2080595991) (lf 5704884293) (lf 131407546245323) (lf 16644374568)) (node (lf 127005338427555) (lf 6241787981) (lf 508967238280806448) (lf 127005338427555))) (node (node (lf 927837191354318982) (lf 1080961229026295952) (lf 121510733373595) (lf 3162411)) (node (lf 101715631349911) (lf 855787295844155546) (lf 7181492323) (lf 15436144742)) (node (lf 10625473221738958618640) (lf 56630687883331) (lf 68726792478797) (lf 126456320278586)) (node (lf 8560118009301034123428) (lf 7449747535) (lf 9445818464107209818288) (lf 8560118009301034123428)))) (node (node (node (lf 73733) (lf 837765199746654370) (lf 16174948559) (lf 141304224653501)) (node (lf 1220629) (lf 12685090965) (lf 121510733455565) (lf 3318163)) (node (lf 120409073885339) (lf 105015911309487) (lf 56631426072614) (lf 15704342545)) (node (lf 8338730055520019054755) (lf 43985364615176) (lf 1957999) (lf 126458199326806))) (node (node (lf 40134926082057) (lf 8707709976289488486564) (lf 50583239802900) (lf 3260675)) (node (lf 47830433718291) (lf 855785096552530086) (lf 6376087631) (lf 14227767301)) (node (lf 6241624093) (lf 13356277955) (lf 136905372803273) (lf 131951596797976)) (node (lf 56628540137507) (lf 120410416455883) (lf 132507192058063) (lf 138554169589866))) (node (node (lf 1679533) (lf 8781505959783715651750) (lf 14899929238) (lf 3277077)) (node (lf 118209782145171) (lf 1531963) (lf 17248788641) (lf 1187975)) (node (lf 10805829783) (lf 117111747322053) (lf 129207851638955) (lf 116560447045686)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 141303419363561) (lf 8486285992611741450374))) (node (node (lf 663569) (lf 3691405347) (lf 999920078253801626) (lf 3227955)) (node (lf 720660063086346376) (lf 4094124077) (lf 15772475619) (lf 16107233392)) (node (lf 10805813401) (lf 118210990497987) (lf 7584194605) (lf 138550948364346)) (node (lf 8560118009301034107016) (lf 14027448519) (lf 811059) (lf 8560118009301034107016))))) (node (node (node (node (lf 9518817198302440767492) (lf 10994520702001000833058) (lf 14966972615) (lf 141303956185273)) (node (lf 1204243) (lf 1499315) (lf 68725718605909) (lf 3211591)) (node (lf 1269787) (lf 8389107757) (lf 1053968771877191842) (lf 10201735192)) (node (lf 3422855203) (lf 118211393151171) (lf 132507057873101) (lf 131954818023496))) (node (node (lf 1220741) (lf 4094009381) (lf 5839167571) (lf 139104060407996)) (node (lf 10268876947) (lf 101167016476820) (lf 14832804045) (lf 1187973)) (node (lf 837756402579759250) (lf 105015575691422) (lf 1071984270166999238) (lf 2031761)) (node (lf 95119098552483) (lf 1044949476249747652) (lf 62129856897071) (lf 126458467762266))) (node (node (lf 7379454313395251101828) (lf 7449468967) (lf 14765695124) (lf 3195149)) (node (lf 47832446984211) (lf 12416639145) (lf 14967070927) (lf 14630821978)) (node (lf 12684894365) (lf 15235375299) (lf 1117024664621465768) (lf 109962437656616)) (node (lf 96218610196643) (lf 129207314768067) (lf 1080995317913796782) (lf 96218610196643))) (node (node (lf 1695889) (lf 7583703085) (lf 51133398278219) (lf 3211553)) (node (lf 7896026205551422750854) (lf 105016045559979) (lf 140752388227232) (lf 12482723847)) (node (lf 14966579355) (lf 1630279) (lf 1071985919098699946) (lf 131953610063926)) (node (lf 26391030841352) (lf 15906513101) (lf 132507057856721) (lf 26391030841352)))) (node (node (node (lf 1204359) (lf 102815948431523) (lf 1712209) (lf 16712007864)) (node (lf 3422773267) (lf 12550856883) (lf 68725718556749) (lf 3244363)) (node (lf 50031738740763) (lf 12685107357) (lf 7248560164) (lf 12483436602)) (node (lf 6644129827) (lf 8486430125394151096454) (lf 139104396091597) (lf 119860995244116))) (node (node (lf 188423) (lf 12684992683) (lf 5839151171) (lf 17249018097)) (node (lf 10537345173) (lf 3691397158) (lf 16980353181) (lf 11275378728)) (node (lf 1946378261) (lf 393248) (lf 1071983720075411622) (lf 100065759117336)) (node (lf 774711505958748292) (lf 1663051) (lf 7449960527) (lf 138553095848026))) (node (node (lf 9887797121271134814212) (lf 16040468655) (lf 1761367) (lf 3326221)) (node (lf 100615582834835) (lf 136901614297257) (lf 122610245099727) (lf 15704563818)) (node (lf 14832607389) (lf 5704818755) (lf 1925227) (lf 126455112319016)) (node (lf 127005338443943) (lf 5436448843) (lf 1974385) (lf 127005338443943))) (node (node (lf 1433759) (lf 132503030833321) (lf 423388398255423514) (lf 3326245)) (node (lf 17593863929864) (lf 105015911211163) (lf 876643) (lf 14362402902)) (node (lf 1318945) (lf 56630151028807) (lf 62129722712109) (lf 116560715481146)) (node (lf 128104447385737) (lf 8707854109071898132676) (lf 9445818464107210014928) (lf 128104447385737)))) (node (node (node (lf 1597587) (lf 129204361715875) (lf 12396716465226540220432) (lf 8389492796)) (node (lf 12013723795) (lf 12550824083) (lf 14832853197) (lf 3211601)) (node (lf 120407194837147) (lf 16980091053) (lf 1892455) (lf 14630920282)) (node (lf 11476983971) (lf 43985364631620) (lf 1080994218401956012) (lf 16644735060))) (node (node (lf 1237127) (lf 12684992677) (lf 1744981) (lf 3195139)) (node (lf 7822122132367603810436) (lf 105015777091735) (lf 1826911) (lf 12483338298)) (node (lf 6241394717) (lf 5033746499) (lf 136904835915977) (lf 119856968712216)) (node (lf 56628003282983) (lf 12175256455500821782594) (lf 132507192090855) (lf 138553901154406))) (node (node (lf 1417349) (lf 12819226791) (lf 423386199232135190) (lf 3260687)) (node (lf 118209782161559) (lf 16711622809) (lf 17248805085) (lf 2031749)) (node (lf 6375596059) (lf 112713432342723) (lf 130307900137643) (lf 138549740404776)) (node (lf 127005875298467) (lf 7315529805) (lf 62129789599792) (lf 127005875298467))) (node (node (lf 139273) (lf 1080961228892078224) (lf 122610245001371) (lf 3244331)) (node (lf 101715631349909) (lf 846779546229620890) (lf 6913024067) (lf 15704342535)) (node (lf 88521357631641) (lf 56630687948871) (lf 68726792478765) (lf 128655343566906)) (node (lf 8560081976655523119240) (lf 5302214727) (lf 9445818464106941382832) (lf 8560081976655523119240)))) (node (node (node (lf 172037) (lf 1053937981860438178) (lf 14027432137) (lf 141304224522429)) (node (lf 46730922074131) (lf 12416491669) (lf 139103053766869) (lf 3285391)) (node (lf 102815008776339) (lf 105015911309471) (lf 128108608643271) (lf 15704662122)) (node (lf 1351717) (lf 128106595147973) (lf 62129856929895) (lf 128657222615126))) (node (node (lf 79791760533807327459983364) (lf 1433647) (lf 46734747664404) (lf 3293443)) (node (lf 30238650343447) (lf 855785096552530070) (lf 6376087583) (lf 14228168788)) (node (lf 10805813403) (lf 13624713411) (lf 136905372803241) (lf 16644243480)) (node (lf 56628540203047) (lf 120410282221763) (lf 132507192058031) (lf 16644964464))) (node (node (lf 918828892453732484) (lf 1450033) (lf 14430027926) (lf 3277079)) (node (lf 118209782210711) (lf 33539064487979) (lf 140752388325584) (lf 10201653272)) (node (lf 12819112095) (lf 918844288368394372) (lf 1071986469458690250) (lf 117659958689846)) (node (lf 8486322021408760414342) (lf 13758980293) (lf 132507192074449) (lf 8486322021408760414342))) (node (node (lf 1187977) (lf 3691405331) (lf 120960977551514) (lf 3277107)) (node (lf 828750302635278484) (lf 4094124061) (lf 15504007363) (lf 2031623)) (node (lf 725166411895472272) (lf 127007083520195) (lf 68727060930637) (lf 116561655005256)) (node (lf 1400875) (lf 14966989007) (lf 679987) (lf 1400875))))) (node (node (node (node (lf 1204357) (lf 10994736874783114616866) (lf 16040714439) (lf 17181909224)) (node (lf 1543675923) (lf 1532083) (lf 51133398294557) (lf 3342663)) (node (lf 50029859676187) (lf 8389107741) (lf 7315677253) (lf 11275477032)) (node (lf 2886000675) (lf 127008023044291) (lf 132507057873069) (lf 16644636744))) (node (node (lf 1351813) (lf 7315365933) (lf 6107603027) (lf 141304224751857)) (node (lf 117108257235091) (lf 103366039732372) (lf 16980353237) (lf 10200743941)) (node (lf 981871590655615122) (lf 491568) (lf 1071984270166999206) (lf 16912449553)) (node (lf 11342749859) (lf 936859236700815496) (lf 7584211023) (lf 128657491050586))) (node (node (lf 368645) (lf 11879702699) (lf 14295793812) (lf 3244301)) (node (lf 47832447049751) (lf 12416639129) (lf 14967070879) (lf 15435874309)) (node (lf 14832378013) (lf 1017924579749298371) (lf 1080992019110232232) (lf 116559507521576)) (node (lf 100616656707747) (lf 981897982156300482) (lf 1080995317913600174) (lf 100616656707747))) (node (node (lf 1302663) (lf 7583703081) (lf 423388948615282762) (lf 3178789)) (node (lf 1253401) (lf 105016045559963) (lf 140752254009504) (lf 12483354682)) (node (lf 12819095703) (lf 47833655337027) (lf 1941613) (lf 16644489270)) (node (lf 26391030824968) (lf 14832738501) (lf 132507057856689) (lf 26391030824968)))) (node (node (node (lf 1335431) (lf 129204227498147) (lf 62127843434569) (lf 140754200363192)) (node (lf 10134659219) (lf 12282388643) (lf 68725718556701) (lf 3293515)) (node (lf 50031738707987) (lf 16980091067) (lf 6577225764) (lf 13422960712)) (node (lf 11208532131) (lf 8486466157489772093574) (lf 139104396091565) (lf 126458065109076))) (node (node (lf 319495) (lf 15906218155) (lf 5839151123) (lf 141304157634800)) (node (lf 117108525703317) (lf 3691397142) (lf 139103053717709) (lf 12214255621)) (node (lf 6241361947) (lf 4026925088) (lf 136905372803303) (lf 102264782405656)) (node (lf 1368103) (lf 58829979623499) (lf 7449960495) (lf 128658296356966))) (node (node (lf 1286289) (lf 11745452199) (lf 51682885648454) (lf 3162383)) (node (lf 118207768879251) (lf 136901614297241) (lf 122610245099679) (lf 16107044869)) (node (lf 1302559) (lf 5167980613) (lf 495455339820105802) (lf 128654135607336)) (node (lf 127005875314855) (lf 6241755211) (lf 62129789829200) (lf 127005875314855))) (node (node (lf 1695903) (lf 797232803100295312) (lf 122610379350219) (lf 3227943)) (node (lf 88520954929301) (lf 855787295844221098) (lf 811075) (lf 14630838362)) (node (lf 2214846489) (lf 56630687899719) (lf 8389501035) (lf 117660227125306)) (node (lf 101716705222793) (lf 5436465227) (lf 9445818464107210014896) (lf 101716705222793)))) (node (node (node (lf 1597603) (lf 129205167055019) (lf 14027448521) (lf 8389361724)) (node (lf 12013756563) (lf 12685090995) (lf 16980353243) (lf 3342673)) (node (lf 102814874558611) (lf 16980091037) (lf 60480052543558) (lf 15435874321)) (node (lf 12013854883) (lf 40136872591368) (lf 1135037413930401964) (lf 138552693194836))) (node (node (lf 1368199) (lf 15906218149) (lf 51132995510293) (lf 3219847)) (node (lf 1237015) (lf 105015642841239) (lf 6376087639) (lf 13422362629)) (node (lf 4093878293) (lf 5570650179) (lf 136904835915945) (lf 126454038577176)) (node (lf 56628540153895) (lf 12175328513094859710530) (lf 132507192090831) (lf 131957099724906))) (node (node (lf 1417373) (lf 16040452263) (lf 122609976533143) (lf 3326223)) (node (lf 100615985488019) (lf 136901614182553) (lf 17248805073) (lf 16912449541)) (node (lf 423355959239458838) (lf 117111478853827) (lf 131407411962059) (lf 102266795671606)) (node (lf 127005875364007) (lf 6241755205) (lf 62129655382064) (lf 127005875364007))) (node (node (lf 270353) (lf 1466419) (lf 122060556427466) (lf 3309867)) (node (lf 101715631349897) (lf 855786745484361882) (lf 6913024035) (lf 15704580202)) (node (lf 10805829789) (lf 98530627489893313900199942) (lf 8389533805) (lf 131953878499386)) (node (lf 8560118005452542083208) (lf 6375989319) (lf 9445818463007429755056) (lf 8560118005452542083208)))) (node (node (node (lf 303109) (lf 1417261) (lf 16174948557) (lf 140754468831452)) (node (lf 46731190542357) (lf 12684927125) (lf 121510733455517) (lf 3252619)) (node (lf 120407194820755) (lf 105015844192430) (lf 128108608643239) (lf 16107044881)) (node (lf 2751766563) (lf 114912455614601) (lf 7584211051) (lf 131955757547606))) (node (node (lf 110512261243017) (lf 3288719403) (lf 414377900465750036) (lf 3350935)) (node (lf 47830836387863) (lf 828762948696850582) (lf 6376054863) (lf 14362001413)) (node (lf 10537361557) (lf 15235326147) (lf 132506789159081) (lf 138548666662936)) (node (lf 88858040197222780681601030) (lf 129207314784459) (lf 131407411994831) (lf 138554572243056))) (node (node (lf 647215) (lf 3288719401) (lf 122060220711062) (lf 3162395)) (node (lf 6715326495144419672198) (lf 32989308665898) (lf 122060556337312) (lf 11274616839)) (node (lf 14966595743) (lf 954873085387358340) (lf 1071986469458690218) (lf 119858981978166)) (node (lf 1384489) (lf 14832738507) (lf 141303419363505) (lf 1384489))) (node (node (lf 1319057) (lf 3959840803) (lf 122060489179290) (lf 3277117)) (node (lf 828746454143238280) (lf 8389107771) (lf 15504007331) (lf 2031751)) (node (lf 1335331) (lf 118211393167559) (lf 8389501005) (lf 119860189937736)) (node (lf 32438747504683) (lf 13893198023) (lf 6577340466) (lf 32438747504683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa923e1c0b1088d 0x2ac22347c5834e 0x1f260e785288f8f 0x15723e5c0d508b9) (w 0x1823e6c33f067a 0x1a8c32847cf8ca2 0x1f4600280610c6a 0x11623e9c1bb037a)) (q (w 0x18043e447d58706 0x162c2c4805c8f93 0x18c435086428b13 0x158a3ebc005009a) (w 0x123ecc501078a 0x167428c46318c62 0x13431b86448fb7 0x172328c6510c8b))) (q (q (w 0x157c2b2823907c2 0x1f7e18985888fbb 0x180a3f0c4a100b9 0x6dc15647e389f6) (w 0x1f9e06082ae8fcb 0x10ea3f4c12308f1 0xf8430f47eb8136 0xf84117805c8fdb)) (q (w 0x1fc627f80188fdf 0x153a3f9c25900e5 0x15423fac4ed0ade 0x15923fbc4ed0ad2) (w 0x101c3f947f98432 0x8fe11f82048fe7 0x18dc31a84ef0009 0x1fb61ef87ec8c6f)))) (q (q (q (w 0x14323fdc4270bfd 0xd4428747fd89d6 0x20061c1845c8fff 0x14bc401c62d0c0d) (w 0xa1416482be900b 0x20262408466900f 0x19ba405c3830a51 0x13ac287466f8d3e)) (q (w 0xdb61b68516901b 0x182a407c2d30c19 0xb1415f48118c52 0x124c23c4813850a) (w 0x204e0e78812902b 0x116a40bc537101d 0xd6422148198996 0x207617f86169037))) (q (q (w 0x207e14282c90579 0x18a4410c2c90c15 0x2096275851a9047 0x150436386b706de) (w 0xc3c1784827839e 0x20ae16986aa9053 0xbc2330c6a30cc1 0x5ac192482d850e)) (q (w 0x20c62a0880e905f 0x110a32fc6a10cbd 0xe0c22f483386b6 0x6c0f1882a906b) (w 0x14ec303482b803e 0x20ae415860a906f 0x17241cc3970d6d 0x130c22d483b8b1e))))) (q (q (q (q (w 0x20fe2978606907b 0x1492420c25500e5 0x99c0f348438706 0x211e35586cf108b) (w 0x182c30382cd0a76 0x149a424c01f0036 0x168428c484b839e 0x145a427c4eb109b)) (q (w 0x214e2d0885189d6 0x203241dc58d1075 0xbda42ac021003e 0x15dc28848578246) (w 0x18b436b86cf09d6 0x7c1c186c70c52 0x6c1cb48598042 0xd9442c86b70042))) (q (q (w 0x1ade35f80b708ba 0x184a42cc2c90c19 0x6dc415485b8aee 0x212436386ab0d5e) (w 0x20e430385350a82 0xe32415c0210036 0xd9441548398676 0x2dc35f86b708ba)) (q (w 0x1afe42a86c68d6f 0x1aaa415c6010abd 0x18340d7882703c6 0x7c00d88070592) (w 0x1adc06080b70d5e 0x18431f865683c7 0x78e0f186d28c7f 0xbfc32bc5770c29)))) (q (q (q (w 0x209e1b785168d6f 0x1afa424c5370d7d 0xb5430646bf8a5e 0x217e0f186a710bb) (w 0x6c3168849108d 0x182a423c85f003e 0x78c353884985aa 0x99c19341e3908e)) (q (w 0x78e0f186d28d4f 0x1822423c4fb0a49 0x1364080485f85aa 0x13241bf845e90c3) (w 0x21960e382be90c7 0x9362fb824d0bd9 0x1f82433c3810a49 0xf9c1b047e18946))) (q (q (w 0x14a42de81d890d3 0x21ae00b83870a4a 0x21b62de81d30a4d 0x37a437c1cf03f1) (w 0xf741b04095812a 0x1a843444871867a 0xecc1d787d68d13 0x11a42338109021e)) (q (w 0x142a100c2010406 0x15bc309420386a2 0x21d61b7844e90e7 0x132318c6330c61) (w 0x16ac28c46338c86 0x21de06084528c87 0x21e61128223064d 0x18d2328c65100c1)))))) (q (q (q (q (q (w 0x15a428546358d46 0x185243ec4ed10f7 0xd4c285487f8ade 0x146a2b8c4ed0ae2) (w 0x18ac30f4881836e 0xd2c1b383969107 0xd3e1a7850a8697 0x145a442c1e10ba1)) (q (w 0x18ac2f948878b56 0x222e1e4847e9113 0x10ea446c4970c45 0xb4c304488f884a) (w 0x224e0c986029123 0x174244ac4250871 0x304228489784ce 0x226e13381e49133))) (q (q (w 0xb5438488990e09 0x12d426a84251042 0x185a382c7130e22 0x1c14305471385f2) (w 0x1fc2382c72509aa 0x1fc636d86a509fa 0x141244ec42510e9 0x146244fc013002a)) (q (w 0x1572450c4eb0376 0xd4421c48a389f6 0x14d4453c70f114b 0x229a454c4270c0e) (w 0x13ac42687210a76 0x1c2438381b7084e 0x22a438c882105a6 0x1c54392860b0c0e)))) (q (q (q (w 0x1c4424084d50986 0x6dc28c47058e0a 0xe0c29a83a88e2b 0x229e2b3850a909b) (w 0x180a2acc55905ed 0x2c416c48a9913e 0x22b605582a69157 0x54047835d088d)) (q (w 0x1b6c02886a501be 0x140c3fc48af80c6 0x22c625387048ff3 0x1c9416484d50c15) (w 0x22d605881029167 0x14ec45bc85b0e41 0x22e442488ae9173 0x13ac44048af8c0e))) (q (q (w 0x14f429787070e32 0xd9430985770e42 0x1c2430388af08ba 0x1ca438284810e4a) (w 0x22be26a88b31162 0x194031849309a1 0x181a031c8af0e0a 0x48c44540658a7a)) (q (w 0xa143014705802a 0x194e32980609117 0x180a457c36f10a1 0x18a427248b18516) (w 0x22e62d085169167 0x22da45dc1c90a4d 0x120439288b78c5a 0x20c03f84e50e52))))) (q (q (q (q (w 0x15041d448bd80c6 0x13ac2ff47078e0e 0x22f625388bc917f 0x22f425988b30e49) (w 0x20c03f804f00a2 0x1c62027c49700c6 0x12ce27487f11172 0xbda459c0970249)) (q (w 0x22dc27248b98ab6 0x22de041807f0902 0x180a45ec55b08fd 0x109445248c1851a) (w 0x23161b788529187 0x22de3948063116d 0x22da463c4811039 0x2dc229404f809e))) (q (q (w 0x195434e865c916f 0x1122064c0610192 0xf2232ac0250052 0x1a8432743c9867a) (w 0x13ac27687ae8c9f 0x23260b384608cbb 0x232e0128029088d 0xab2420c0371081)) (q (w 0xbfc3ba48cd84f2 0xa840a480b4919f 0x12b402e48d1854a 0x12bc02e48d38956) (w 0xc743f944af8962 0x23562fd85168963 0xc7e190806d063d 0x172190c16b08b5)))) (q (q (q (w 0x11dc11c81410fda 0x127431188d788f2 0x16402b859491b3 0x23760ea82c291b7) (w 0xaea46fc27905c1 0x1a8434148e1839e 0x164402d85928d07 0xbbc0a087dc8b23)) (q (w 0x13ac28c459385ee 0x239620683a891c7 0x1852473c42b0f19 0x6bc0f848e985f2) (w 0x174428c819d04ba 0xdec22c48eb8a1a 0x23be14382ee91db 0xbba478c5410c1d))) (q (q (w 0xfc1d548f38456 0x65c0ca82ee91eb 0x23de2fe8898832f 0xbba47cc21705dd) (w 0x18d4002482b9056 0x17bc1f285f48c6b 0x23f62b5861491f7 0x192a47fc5f90a15)) (q (w 0x14b2325c04d0d36 0x8bc10e490189f6 0x18632780609207 0x193e2c2858700b9) (w 0x40a482c16505e1 0xfc1d44907807e 0x13ec2df855c9213 0xa4438490b8786))))))) (q (q (q (q (q (q (w 0xf261ee83c890e3 0xd8a0d6c0270359 0xa41ae43638052 0xd86014836086bb) (w 0x7720edc03703b5 0x20413841dd806e 0x39601a80e484e3 0x38a0ecc03703b1)) (q (w 0xd407040e3806a 0x37e01a80de81c3 0x8fa3f9c0390fe5 0xcc02142218442) (w 0x10601980408087 0x9d20bec07f02f9 0x204139423f8102 0x206040826e84e7))) (q (q (w 0x108a05ac0250169 0xcc022426f8106 0x9d6014835e808b 0xe3a1afc0390719) (w 0xe41c5438d8072 0xe3e01c83908717 0x21a204ac0350129 0xe441c40298052)) (q (w 0x28600e80a08723 0xf220ac07b0829 0x1ec209401b8036 0xdde0188376807b) (w 0x6fa0e1c02f0385 0xbc0e041bf805e 0x68e00f81a28383 0x5ca00ec01d0145)))) (q (q (q (w 0x13fc43640a380ee 0x104e143882882e7 0x12c2211c28f11b9 0xb5c47844b18072) (w 0x20e604b88a89053 0x21aa3e9c02f0fa5 0x13b43fd48698022 0x18e631c800490d7)) (q (w 0x1231dc63b0009 0x192402640058c7a 0x191e323804c8c7b 0xa0a026c64d0099) (w 0x19e414146498cf6 0xa0e33e82828c9b 0x1932339c6a10ce5 0x1a8c334464d8d42))) (q (q (w 0x19e6351868a8cd3 0x18e232cc69f0cb1 0x1a7c32446398d3e 0x18ee34e863a8c93) (w 0x1a3a31ec69d0c79 0x1a6c002467b8d36 0x19b6340866c800b 0x62026c6810099)) (q (w 0x1ac00c4035806a 0xce019801880d7 0x6201bc0370031 0x19c00c40398072) (w 0x1a6034801880cf 0x6233ec6db0031 0x1b9c00c46818dde 0x1a3e37080188d17))))) (q (q (q (q (w 0x6234dc6f30031 0x1ba400c469d8dba 0x1a8637b80188d3f 0x62351c6ff0031) (w 0x1b8c00c46db8e06 0x1b8637580188dbb 0x62371c6ed0031 0x3403940198df6)) (q (w 0x3e0078072801b 0x6a008c01100e5 0x10a00dc0750056 0x8c02040438046) (w 0x11601180448083 0x19f2011c0230065 0x1b1434040338d4a 0x1d635a868a80e7))) (q (q (w 0x1a6a33ec6ad0d1d 0x1aa434e46818d92 0x1a3e35c869e8d17 0x1a8a34dc6cd0d41) (w 0x1b6436d469d8daa 0x1a8635886dc8d3f 0x1b8a351c6bd0dc1 0x1b4400c46a58d82)) (q (w 0x1ab627e88688033 0x1592362c1a10ff9 0xd1a366c55d045e 0x14d430646d9878a) (w 0xa8c11a81ac8db7 0x1b342cc46dd854a 0xdc29646e18aba 0x9415446e38072)))) (q (q (q (w 0x16409246e7804e 0x1bae06d82bc8dd3 0x1bb628085030031 0x1bbe39a80c10ebd) (w 0x6b2022c07d0089 0x1bce15182a90512 0xa2430181930541 0x1bee27e85248def)) (q (w 0x180a37fc357074d 0x178c2ae47038a02 0xa2430148698bb6 0x94152486d8a06) (w 0x15bc3db48a9804e 0x13b428548dd8aee 0x24362b7850a91e3 0x594092490f8cba))) (q (q (w 0x101406f845c9223 0x13cc321491380de 0x38e0b480e28c87 0x245601c803508b9) (w 0x10042b286cd0435 0x193c2ae46cd80e2 0x864327855e922f 0x246e2b787629233)) (q (w 0xc9a2c9c2190b25 0xd0c22e491d85fe 0x82c2b0491f922a 0x248e1a984389243) (w 0x181a492c2cf0c15 0x43c3eb49278a6a 0x24a613c85fe821f 0x190a495c6890c65)))))) (q (q (q (q (q (w 0x6040e1492d836e 0xaf20e1c1e703ca 0x10c42ff41e581aa 0x24c606a845a925f) (w 0x248a499c4330c71 0x127422249238906 0x11f40488910926b 0x24d40a4805d0fda)) (q (w 0x187c11c865511b2 0xf2246cc49d0c46 0x162431049378802 0x188c46b861e9273) (w 0xe6e01d839a91af 0x24ee008800d006d 0x1caa49ec4250bfd 0x1094228493f8182))) (q (q (w 0x140c107855e9283 0x25161a885129287 0x1ee24a3c4ed0f71 0x35440049498b3e) (w 0x25360ca821a9297 0x210a31bc4f10c6d 0xd441cb494f8a62 0x254e04f80ec92a3)) (q (w 0x1eca4aac4bf089d 0x10bc22849578b56 0x3c34e442f810e 0x256e007867c92b3) (w 0x2576248863d0d31 0xc0618085810c29 0x1b124afc279055d 0x7f42af46c58b02)))) (q (q (q (w 0x258e0e882ba92c3 0x11f24b2c1d70a59 0xec1cb496782ca 0x11a41e7846c92d3) (w 0x25b6281860292d7 0x259c23b496f851e 0xcec1ce835c92cf 0x25ce212844e92e3)) (q (w 0x113a4bac0b71281 0x16c41b6442d885a 0x25e61ee847c92ef 0x10e2216c3670859) (w 0xf741ae497b884e 0x25fe221897d867a 0x6c627b81b10a31 0x1ff24c0c1b71199))) (q (q (w 0x22164278577110a 0x1a5a4b1c28f12c5 0x188a4c1c03d009a 0x20c2724985894e) (w 0x129c222498780fe 0x20c03184e69313 0x21f2031c98700fe 0x1e42ea407f86a2)) (q (w 0x132449d407b80f6 0xffc1c549878996 0x124c222498b8682 0x254601d8950931b) (w 0xf8c30383a104dd 0x112c27384e107fa 0xc9a4c7c629094e 0xdac227499184c2))))) (q (q (q (q (w 0x264e213846886d7 0x265622e84050721 0xd24cbc5b50a4d 0x1f6a4ccc00f0022) (w 0x13fc34d47db89e6 0x58406f499b89fa 0x192c33581a2933b 0x6041eb813b133f)) (q (w 0x184c30a807b044a 0x142c42a884f110a 0x168427585770ffa 0x221616482ba90ab) (w 0xaec047831d01c1 0x263a4d0c2c9100e 0x5f24c7c1450292 0x57e26e84e702be))) (q (q (w 0x8e44c7805d07ca 0x263e253861f0c46 0xc1c18283d31305 0x225a4c1c6150c26) (w 0xfce2bb898307e6 0xcbe1838171065d 0x15dc13383f30bad 0xbd4128890287e7)) (q (w 0x61c1024903905a 0x56426f41878486 0xbc411682f68487 0xe3e19d838e9307) (w 0x1724d1c4210751 0x187c188831307d2 0x269646c849d0c46 0x12bc02e83e90c3d)))) (q (q (q (w 0x1724d3c3110626 0x1f424d4c315062e 0xeaa4d5c37306ea 0x2c415149ad8a76) (w 0x11f24d8c2d5135f 0x15dc00c49b38802 0xd4c1a687d6936b 0xb5418c86e6936f)) (q (w 0x26e602a8053050e 0x26ee21282770bfd 0x1b0425388c30d79 0x6dc42748c38902) (w 0x1a0427589ba937b 0x1af4461868f124e 0x2c0048007094e 0x188a461c6290d82))) (q (q (w 0x182c31488c3052e 0x1f9c35848c38c52 0x26ee13b86c1050a 0x230c4dd89b90d51) (w 0x230e0b684de8d53 0x132c1af809508b9 0x244e00580071226 0x116404a806f06bd)) (q (w 0x182a04ac91308b6 0x13c4318491385ae 0x1adc00c49b989de 0x181c314862d0d3e) (w 0x1ad40058009000e 0x99c48e49bb850e 0x20dc2978094923b 0x25614286a90016)))))))) (q (q (q (q (q (q (q (w 0xa1435882770fc9 0x2400382d30cfa 0x25ec03946a98016 0x1a7c3118481092e) (w 0x14d435c8351123a 0x25400c86a90d92 0xb5414b88cb0d7a 0x2400382d30cfa)) (q (w 0x181414386b50016 0x204418c40959376 0x1b9c143805500a6 0x5941794055812a) (w 0x1c02a869c812b 0x10e202ac00b0012 0x253a14bc5ff0a0e 0xa5c30946a98b6a))) (q (q (w 0x1ad610b855e852f 0xdaa35cc2ff0c29 0x4dc447436b897e 0x4c444746e78276) (w 0x4c63738329026a 0x4d61e883d31129 0x4ce1968133064d 0x184a199c3330769)) (q (w 0x18f433f43d3891a 0x1b9e2d680608cff 0x188a408c59f0fed 0xd3431c48cb8c52) (w 0x26fe29b860c9377 0xbda4e0c2590649 0x73429549c3842e 0x1b2440286d0938b)))) (q (q (q (w 0x19f419381b704ce 0xa9415382d305f2 0x2c0048007004e 0x1b263588055004a) (w 0x1b4621384850875 0x1ac415686c90da9 0x271e24286168d93 0xa9a4e4c0c10561)) (q (w 0x9401389cb861e 0x48423c49cd80aa 0x1d402984e102fa 0x1c00486b104f2) (w 0x272436040538016 0x1a040db80530986 0x18b441f867d0d16 0x1cc36a82d305aa))) (q (q (w 0x120432a86bd090a 0x9e403a89cd0d3e 0x1c004800b0d92 0x9401382a50d62) (w 0x273434f861700aa 0x2c364827900ea 0xbe435880070012 0x1540128027054e)) (q (w 0x14c32b801880a7 0x9401382a705f2 0x1d44e6869f00aa 0x2c35886c904f2) (w 0x2502012c0070012 0x10a42ff40278182 0x904193405384fa 0x1d612a81da80e7))))) (q (q (q (q (w 0x1572214c24b04e1 0x187a32ac4770812 0x154454468b8c52 0xf0c2db855c80ab) (w 0x1af625b84508d63 0x1af2360c369072d 0x215400c46bd8856 0x1b0601d86c08d93)) (q (w 0x250236ac36f12a1 0x4340ab483f8972 0x20fe05f883e9153 0x212a4a0c6290c0d) (w 0x58407049518a66 0x154164869c939b 0x2c0048007004a 0x16041828614800f))) (q (q (w 0xb3429e860e8013 0x9606e82bc8017 0x1560d0819f0fad 0x1f5e22983f708a1) (w 0xc5c31488d30c45 0x1c2c580330b12 0xa9c16981ac939f 0x1b8c34049d18546)) (q (w 0x1a724e9c59b0b42 0x50c09349cf939e 0x274e00389d293ab 0xf1a4ebc1410249) (w 0x2cc22249d987ba 0x27761f4835c93b7 0x277e0a6814305e5 0x16223efc0070fbd)))) (q (q (q (w 0x1c3ee4589800e 0x176003805c8fbb 0x1f823f7c0070fdd 0x1c41d47e1800e) (w 0x234600388d09077 0x234a327c0070c9d 0x1c25748d3800e 0x247e003891e895f)) (q (w 0xe2371c0070dc5 0x1c48a4039800e 0xde0038036922b 0xd2035c00700d5) (w 0x1c0334035800e 0x245e003891680cf 0x164a034c00700d1 0x1c48c4593800e))) (q (q (w 0x24ee003893a9233 0x263a46bc00711ad 0x1c49c498f800e 0x266600389989273) (w 0x26a24c3c007130d 0x1c4d349a9800e 0x1e00389a4934f 0x1dba4d2c2650ca1)) (q (w 0x1cda4f0c79b1302 0xab415781b70182 0x26cc23c49e393c2 0x2ac05981269367) (w 0x14c13d863893cb 0x8400f851293cf 0x3400886a093d3 0xd3a350c709001e)))))) (q (q (q (q (q (w 0x73429347098afe 0xc5c31149eb8a66 0xc4c41d49ed8b12 0x18824f7c6230c3e) (w 0x12b4469883b0622 0x10c4499483b93de 0xfac0a6805c9267 0xb4c16a804093df)) (q (w 0x27ce11c805c93e3 0x27d6185830d00b9 0x27ca4fbc2870542 0x52615282a10292) (w 0xaf24f9c2190ac5 0x153a4fcc2bf00ea 0xc3c47749fb8ad2 0x1826166860893fb))) (q (q (w 0x6fa4ffc2ff0ead 0xe3c1d54a018ce2 0x2c42224a038752 0x281e1438602940b) (w 0x40c080808f01c9 0xa0e31d82829413 0x277231dc42b0bfd 0xcfc1ae49dd867e)) (q (w 0x2836091847c9417 0x18c2bb86290e51 0xd944298718941f 0x1f41d583a70a3a) (w 0xcfc1b043a78106 0x14421a83a71423 0x1c3c2748202874f 0x1c82101ca0f074e)))) (q (q (q (w 0x80e03182030c5a 0x1c1a1d3c62d00c5 0x1f4259889706ca 0x110c19f835d0106) (w 0x14402782030e22 0xe9c390859d0ad2 0x14638c871d113e 0x14428180ab0065)) (q (w 0x1c44221833f088a 0x1fc2019c04f0406 0x1c4422280330156 0x184a019c04f0406) (w 0x15dc285404f890a 0x1f6244861280a3 0xbd2041c56f0a19 0xcc39242038246))) (q (q (w 0xe9e0b783288067 0xd7a259c5831105 0x23c46845838686 0x13c40d14707854a) (w 0x14940f5854a8e1f 0xf1423b47118a5a 0x18c31487248e33 0x1fc618283268e3b)) (q (w 0x1142422c03b1089 0x1c3244fc0bf0982 0x1c8432b82ff140e 0x1ca401987250c5a) (w 0x1572019c0630e3a 0x119c30983ad0ace 0x1c3613089a480c7 0x185a38ec2cf0c19))))) (q (q (q (q (w 0xd7a390c307091e 0x167c44b435f8682 0x1c5627587148e4b 0x6b2394c57b0c65) (w 0x67415049a5831e 0x13b443f850d05f2 0xa144424a0f8ade 0x26b41c783a8910b)) (q (w 0x23fe47f8438871f 0x284e27881810a19 0xaa250ac2190abd 0x19fc1844a178136) (w 0x19fe18786248613 0xa9250cc1910359 0x28760588a1b85a2 0x2344383801313f1))) (q (q (w 0xb1c15f48d1850a 0x24ea50fc28501aa 0xcc420493b801e 0x4400786e29083) (w 0x2732371c033001a 0x219c37149cd8126 0x3400886808dc7 0x266a433c033001e)) (q (w 0x24c4ce499b89f6 0xd7e1ff835e933b 0x27ca4a6c24f1299 0x16f44f549f38a06) (w 0x221e279888693d7 0x27ea366c4090d99 0xa344d049fb89da 0x26ae01889aa9343)))) (q (q (q (w 0x279a02ac01f00a9 0x1c42e249e78bf6 0x4fc02e45c38b86 0xa4437545c58066) (w 0x243e2a6890e8dd7 0x95c49dc0331275 0x288e0b387f29443 0x3c008800d0d3d)) (q (w 0x72c15d4a258066 0x28a6275850a944f 0x28ae019800d1331 0x1dda516c0930249) (w 0x13b44864a2f8aee 0x28c61d687f4921b 0x442519c1c903ed 0x8a40404a35811a))) (q (q (w 0x32e0658066946f 0x28e602885f91149 0x7bc0204a3b86a2 0xe3e1c781ef8066) (w 0x28f62b3840d0bd9 0xc9a51fc0d900cd 0x1162520c30504ca 0x46c17a4a4386fe)) (q (w 0x1f3c25e8490948b 0x89431e86450d32 0x16bc28687090276 0x13b443f856f10e6) (w 0x1a660b08a2c8923 0x1c261c5801501c1 0x187a405c5391015 0x86a4f6c03313da))))))) (q (q (q (q (q (q (w 0x15742b0850304a2 0x1574129821a945b 0x23c36e421b8ac6 0xa4400988070592) (w 0x1294254805c948f 0x95c0ec4a498066 0x180429486fb04af 0x24160b589049497)) (q (w 0x116c526c08f01bd 0x29460a18698949f 0xafc2948a230a4d 0x444ad4a238066) (w 0x16242af495b8066 0x13fc33e4a538066 0x8dc1544a5589fa 0xcc4fa4a578472))) (q (q (w 0x2966316883693eb 0x1122071c45701c5 0x256252dc3e907d6 0xa9a4acc0330022) (w 0x26a43108a5d846e 0x13b40414a5f8066 0x2c40a384448107 0x127c24d805c94c3)) (q (w 0xe42954a638066 0x24ec0068011001e 0xe042954a658066 0x2752533c5310b76) (w 0x275617a82ef02c6 0x16223efc0330fbd 0xcc3ee45898066 0x176019805c8fbb)))) (q (q (q (w 0x10a3f9c0330fe5 0xcc02040438066 0x1fbe01987ee8083 0x193a3f0c0330fc1) (w 0xcc469464f8066 0x12c601984b091a7 0x42257c033095d 0xcc00640118066)) (q (w 0x3e019800e801b 0x164a48bc033122d 0xcc48c45938066 0x236601988d89233) (w 0x263a46bc03311ad 0xcc49c498f8066 0x266601989989273 0x26a24c3c033130d))) (q (q (w 0xcc4d349a98066 0x1e0198006934f 0x27da41dc0331075 0xcc0a449f78066) (w 0x27c601989f08293 0x32019c03313dd 0x21d24f7c5b70b72 0x18ac41d4a69896e)) (q (w 0xa8445582a69077 0x29ae188805c9157 0x17a42704a6d8626 0x85610a800e89c3) (w 0xb762ff82dd0aa1 0x188c30f858d1351 0x29be0d382a08bd3 0x1504538c2cd0c19))))) (q (q (q (q (w 0x46c1df805c94e7 0x8ea53ac47908ee 0x8ea53bc5eb0bc6 0xf0c53b82730b22) (w 0x1c4037805d024e 0x29e60e782be94ef 0x1b9a53dc0ad0545 0x9ac2f846e78b5e)) (q (w 0x111253fc5b914fb 0x75c3714a819492 0x13f401a46e38a4e 0x9bc26f4a8389fe) (w 0xc6402c8145029a 0xa141628a26828b 0x7dc1188270950b 0x3c352427183f2))) (q (q (w 0xe2352c011001a 0x2a1e1c38389001a 0x2a2614282c511c1 0x28aa545c3c50435) (w 0x28aa546c5bb0b7a 0x254a547c5c10b7e 0x92c2f9495382e2 0x2a4e1c3852c9523)) (q (w 0x14b42dd85bd001d 0xe1c01c4a9589fe 0x2a6626a8442952f 0x1f2629c837d0f91) (w 0xaa2087c109021d 0x18041524a9b8356 0x2a7e21084e4953b 0x28aa519c1a71465)))) (q (q (q (w 0x11f2550c5b70b72 0x272a551c9b30792 0x163c31049cb850e 0xa5417b4315862a) (w 0xe561b783948b1f 0x2a963da84850f49 0x193c522c9f51489 0x2a9e143855f0b0a)) (q (w 0x1a02554c06b12b1 0x274c2d0859f1336 0x180c0c98a768d03 0x46c312862f0a82) (w 0x4c23c82ed05ce 0x13724e9c3bb0526 0xb9c3124a778742 0x29b43124aab88f6))) (q (q (w 0x2abe55583bb155b 0x2ac63df887d0f75 0x144a559c4c508ed 0x18bc26e4ab591ba) (w 0x5c1b083e3155e 0x2ad43e04aaf898a 0x13fc0e4819b033a 0x1eda55ac5430a96)) (q (w 0x13fc3014ab791e2 0x9744a485d09573 0x67428949498476 0x237455b88dd1292) (w 0x2ad41ad805d1562 0xbb4149834913e6 0x26cc17386250236 0x274c26e4949955e)))))) (q (q (q (q (q (w 0xeec23a83f906ba 0xfe600b89b31292 0x1e124a4c87d0f5d 0x113c4e9c7b106de) (w 0x9cc11d4aaf8f3e 0x1742a0889300e2 0x5c23b83bb06ba 0x26cc173811b05da)) (q (w 0x221a139c29307f2 0x1ec43db879f13a6 0x2ad616982a087f3 0x9ca537c2d314dd) (w 0x21c423b4273898a 0x255e4ab87b8956f 0x2aee3dc890f0f81 0xeec1e1835d0a62))) (q (q (w 0x189400b834908ee 0xeee13989b305ce 0x2af63dc890d0f81 0x1004312834913e6) (w 0xeee4d982e70776 0x2042f986050541 0xb9c149853d00e2 0x224c23b84091366)) (q (w 0xd7402d83dd07c6 0xa4c00b83bb0a76 0xe7422c427384e6 0x1dbc212876c8777) (w 0x1e4c212879e9127 0x2b062798518957f 0x2ac4561c8dd0a15 0x2b1e09f8124958b)))) (q (q (q (w 0xc8a564c8550eed 0x9cc565c06f00e2 0x4c092847c84e7 0x5ac0b1847a959b) (w 0x21c402c8acd159f 0x157a566c01706c2 0x1ec2568c25904a2 0x21f43dc49499292)) (q (w 0x14c429a8ad38f7a 0x19fc4f98aba95ab 0x1eec2b487be95af 0x19745624ad991ba) (w 0x2b5c29d867f158b 0x21c413a89f315aa 0x2b3656680170692 0x111256ac2130335))) (q (q (w 0x2b340098aa3158e 0x140c5684ad780da 0x11e256bcad715b7 0x2b7e0b58add82c6) (w 0x9cc56f8ad7001d 0x2b861498ab895af 0x18941a48abb15ae 0x2b8e56b8aa305ce)) (q (w 0xd7237bc6050ded 0x2b9629d85f307c6 0x174573c1a90475 0x2b94537854706b6) (w 0x2b8c55c80170dee 0xa4c125825104b2 0x3c55182e70236 0x2b5c1398acd15be))))) (q (q (q (q (w 0x9cc56f800f15b6 0xe7419d827484e7 0x16402d83188def 0xe841f1836294df) (w 0xd8c00a86e8959b 0x21543de4ad784ea 0x2b8e46e861495b7 0x2b963dd887b0f7d)) (q (w 0xd24298853b1575 0x180a574c06d15ae 0x13a45614aeb867e 0x3fc16585450a5a) (w 0x5f409286990122 0x18bc55884e7027a 0xe8c56686f70692 0xc7c438847d15ae))) (q (q (w 0x2b1629a8ac49563 0x95412c83491562 0x21c423e806d15ae 0x2b1e0488ac69563) (w 0x21c423e8ae91561 0x2ba61a48ad29563 0x19743dc887b0f79 0x2b344448ae890f7)) (q (w 0x2226558824b04b2 0x20e4576c9d70c49 0x1b456b88890a6a 0x2226438847d1562) (w 0x4400686e906c1 0x21c456783228dd3 0x2bac03448899112 0x11f409182eb1563)))) (q (q (q (w 0x2bae444887104e6 0x2af23edc1b70fb5 0x21f400c4aef8692 0x34579c69b15e3) (w 0x180a57ac4c50022 0x9d419f847d05d6 0x222457788710a76 0xd24562827495ef)) (q (w 0x2be4262801095f3 0x2b3c5778af7156e 0x220c55bcaeb10e2 0x2aac5678af49107) (w 0x2bac13983491106 0x220e4448871156e 0x382444c2d10545 0xcec1c540e18126))) (q (q (w 0x2a8c563898c9557 0x2aaa441c88315be 0xe1401c439d873a 0x116c22c8a2b01b6) (w 0x2894486869a870b 0x2aae14282a4921b 0x2ade1e4833d00d5 0xc6c26280111219)) (q (w 0x2ac4192490d8692 0x18941758adf121a 0x48c55b847705ce 0x220e44182731546) (w 0x221a486c4f30bfd 0x1e843d98ab186de 0x25a255bc7b90f0e 0x27843a4496986de))))))))) (q (q (q (q (q (q (q (q (w 0x24b43aa49e18eba 0x2bae3dd87690f6a 0x1ebc3ce89690e71 0x22b24b4c7830e9e) (w 0x100450648ad8516 0x24845164af5801a 0x1ba423e4af784b2 0x16c51646e990e2)) (q (w 0x11dc36684091422 0x21c45678af70dd2 0x1f0456d87b28dd3 0x1a40558444945b) (w 0x220c37482590f9a 0x2b1c22246e984e6 0xc8a57cc47915b7 0x1a2374c6e915be))) (q (q (w 0x11f23e6c2590f9a 0x172257dc56105da 0x1a7457ec53b0a6a 0x1024008827500d6) (w 0x283423b87cd15f6 0x220c1398871159e 0x2bf44ac4acf8dd2 0x256257ec06900d6)) (q (w 0x219c42a80190a76 0x289457e855f09f6 0x844173897d0c4a 0x11e423b806900d6) (w 0x9cc38c87e914ea 0x2bf656f86e91106 0x48c1df89f505e9 0x2b443e68afb0c02)))) (q (q (q (w 0x220c139825904a2 0x245435247cd8dd2 0x13a427d8867104e 0xbb400885630d1e) (w 0x2bec23e859b0812 0x2bee56f8af512fa 0x14d400c885510cd 0x1ac34f8aa90a76)) (q (w 0x220c1398afb06ae 0x1ba457e87cd15ea 0x172139cacf15be 0xc4418982e712f2) (w 0x9ce37482730c4a 0x492189c9f5054d 0x2b92374c14302c6 0x197428547cd8c26))) (q (q (w 0x54374847e9107 0x2b12374c8710052 0xd8c1a48abd0a76 0x9cc24b827307ce) (w 0x1f0402887bc92f3 0x1f3656c87cc957b 0x25e2548c2591521 0x2624bcc2730926)) (q (w 0x59c0b180670522 0x9cc24986e8959f 0x5c36680108dd3 0x124c1f380291422) (w 0x1ba42378af702d6 0x2aaa366c97904e6 0x30439746e9858e 0xb1455549798ede))))) (q (q (q (q (w 0x52c0a682a695cb 0xa24145891495ef 0x1e5c21287a295f7 0x2bfe24c805c95fb) (w 0x180c436828b00cd 0x2c0e0b38a2a9603 0x157c2b183c30b91 0x9ca582cad10422)) (q (w 0xa1c1894b078052 0x9cc2498b068627 0xa54149891484e7 0x14fc1ae4b078c06) (w 0x2c2e10885629613 0x2af63dc84ed1579 0x2c36128824b0475 0x2c3e1f3849306c1))) (q (q (w 0x281a205c4c50815 0x1b341398b11867e 0x1ec42d587b684e7 0x16842cf87ae8d9b) (w 0x21cc46746cd8d9a 0x1bc1e44b138c2e 0xa258ac47715f2 0xf9c23b4b17893a)) (q (w 0x21c258cc97d06ba 0xb0a58dc477162a 0x266600689991276 0x2c76301851f0585) (w 0xb1457281e90581 0x1d9a58fcb1d0a92 0x25c58f877911be 0x244434c82f90122)))) (q (q (q (w 0x11f402c8625020a 0x2c6c139897d06ba 0x2b1a04bcaef162e 0x2a8c49a8b1f82ca) (w 0x24442988838926b 0xd84438847d00b2 0x2c5c58d8097126a 0x90c092409795de)) (q (w 0x744515491188f6 0x74615e82bb006a 0x11f40d68ac7054d 0xd84438805b14de) (w 0x2c8e4a180669643 0x11e457c85c50122 0x15242da88a295f3 0x2c7c23e48a392fa))) (q (q (w 0x140c01a4b2588ee 0x2c9e22e860301b6 0x2ac02e89430d39 0x131c57c49438166) (w 0x22cc2818b2095f3 0x21c402c847d0aba 0x250c2224b2186c2 0x25c4518b2106b6)) (q (w 0x27bc2db89589287 0x250e04b89430b72 0x1112590c87112cd 0x228c590835b15f2) (w 0x2c0257cc943012e 0x250c57c89670aae 0x2c8c02e4943812e 0x11e208ac115023e)))))) (q (q (q (q (q (w 0x2c942224af9898e 0x14fc1ee82751603 0x250e58789431612 0x140c584c2150abd) (w 0x250c58b84b29643 0x2c7c2224097812e 0x2ae2259cb151546 0x21543b249438512)) (q (w 0x2c7e0d582a0962b 0x38253bc62f14ed 0x72c15d82c30596 0x85410d49999332) (w 0x21c402d856312ce 0x13ec485802906c2 0x242e08f80668437 0x2c8e03685c90229))) (q (q (w 0x1b22594c1a50335 0x345128867001e 0x2c3c53b8b188d93 0x93c2964a25812e) (w 0x29de27d85c10abe 0x29dc006800f1551 0x289426184c5073a 0x94c2b1439d95de)) (q (w 0xe745164a258aba 0xe84121439d812e 0xe742638b1908f2 0x131c488439d961e) (w 0x2aa616c86dc94ef 0x187c58e84d901f6 0x22cc09286990026 0x9d402c83a30a72)))) (q (q (q (w 0x2c9449a887b06c2 0x2c6c26283c908fa 0x2c5c04b82730692 0x23c01a487b873a) (w 0x1d9c013873c811f 0x3ec013c7a10f2a 0x130c30f899909b2 0x22cc34c84b5098a)) (q (w 0x11dc23e8b250a8a 0x21c410d80590746 0x25c139836104ea 0x25e43d839d162e) (w 0x263459283bf1351 0x2c5c43d80970c4a 0x90c23c4097873a 0x259c4be83a1098e))) (q (q (w 0x25e1ce8b17012e 0x1d8210dc2790ecd 0x1cda121c75910ea 0x2aca1cec79b1132) (w 0x2c8c23c43a18786 0xa8243dc3a1098e 0x195249ac285058a 0x177427146558786)) (q (w 0x11e408a81590bb6 0x24c01a4115898e 0x138e26184768127 0x22ca4ccc0d11455) (w 0x2d2459c47d12ce 0x2ace15382a105aa 0x2aac30181930db9 0xa9a58dc2850592))))) (q (q (q (q (w 0x2b1a58ec8b3164a 0x2c9455183c900de 0x131412d86c88793 0x158c53b89110b86) (w 0x6b40c8818f0026 0x164537823f163a 0xa4438836100b6 0x2c740c981ac9223)) (q (w 0xa41398a6f1222 0x16c02c8871159a 0x14d42a0853b06c2 0x1b22488c09704ea) (w 0x21ec1d0886d00d2 0x2ac587835b0792 0x2c921e4c911131a 0x2c3c1e4887b92fa))) (q (q (w 0x21ea1e4c911131a 0x263458783c90a76 0xaea1e4c0971222 0x14d443d4a7783ae) (w 0x2444587898d0792 0x26f43b443c9812e 0x24463da87bf0eaa 0x1a403580670d91)) (q (w 0xf2458b868a9547 0x28942e44097812e 0x2b5400743c98aba 0x484263847a8b93) (w 0x2c5e4f9869c95ab 0x1d1c3c8892d0eb5 0x24b43ae4b1d8f1e 0x2c8e3cd87490f3a)))) (q (q (q (w 0x19fc5068b171575 0x2cae1a4809710e2 0x25c4388a0d162d 0xd245708af2962f) (w 0x21c45068b170a62 0x2bce13a8b2b012e 0x252412d81af0a31 0x1b24109823f0d9a)) (q (w 0x27cc32e85c30816 0x283433f8ad51546 0x2bcc29d85410a6a 0x9d456686f700b6) (w 0x9cc438834906c2 0x2a8a37bc029012e 0x27d402e82ef041a 0xa1c2a1835b1293))) (q (q (w 0x1a72579c0ab0166 0x27d402e82ef041a 0x2ac059828706b6 0xa6c0f84b17888a) (w 0x84c0e2826b05de 0x1a7414381a7001e 0x10c58c8967098a 0x2bcc58b897d0a92)) (q (w 0x71622280ab140a 0x9cc0e28ae10d39 0x111405580970cfe 0x14ec4a441c58dee) (w 0x17424a4c28706b6 0x7c41fc825d0d9a 0x180c2a38ad90332 0xa7c14d815f0c5a))))))) (q (q (q (q (q (q (w 0x27cc007821305de 0x84e021867f050e 0x84c551862d02bd 0x259c27183e3098a) (w 0x25244be835d1632 0x9cc50280970cfe 0x7144c680ab0166 0x2bc44cd42138dee)) (q (w 0x84c29786031572 0xa1c1a4898d0156 0x71604b86f7038a 0x298c4fa88f30625) (w 0x1bdc0e283e70882 0x71604b8273050e 0x1efa109c21905ed 0x74c00743f98b3e))) (q (q (w 0x74e14984ff0b92 0x1892297c59f0ba1 0x14cc45145c98622 0xa4c10946f78a62) (w 0x180423a88b88427 0x1954512801088eb 0xcfc577865592ce 0x17ca451c1c5067a)) (q (w 0x14b21fec3fd0812 0x9262de85f30492 0x924008808107f9 0xff64fa82ee8493) (w 0x46c45185c900b9 0x17260e2833d08fa 0x17241aa84c3156d 0x71419e833f0caa)))) (q (q (q (w 0x18941ac8a6a9173 0x14cc315824891e7 0xcfc4b3833b1172 0x46c45188f3159a) (w 0x172402d833d08fa 0xcf432a8ae9038a 0x2bb2124c1c5067e 0x924451847d12ce)) (q (w 0x9260e2833d002a 0x1eea270c4e109bd 0x92423b45c989da 0x712124c1c5067a) (w 0x2b5c23e48a39622 0x131c29d8b011173 0x71412488a3067a 0x1314263801091e7))) (q (q (w 0x29ae20485c69293 0xd24562806d1171 0x9242598949067a 0x71419e833f0caa) (w 0x275a124c8a311e6 0x11f44b3860305d2 0x92423b42e98c4a 0x5419e833f05d2)) (q (w 0x28944a44249838a 0x71419f824908de 0x12ce249824885d3 0x11c4139830b05e5) (w 0x17413485f304a6 0x252426a84d30932 0x71612483e7038a 0x12040e28b130f81))))) (q (q (q (q (w 0xd2455e824905d2 0x716124849705d2 0x1d143c089810eb1 0x124c1b142e98ed6) (w 0x71412483e70a76 0xd8c5128ac485e7 0x2c3c249833f1292 0x92423783e70692)) (q (w 0x92424b82f3038a 0xbce1168562838b 0xd8a19fc53b06c5 0xd422f446f8a6a) (w 0x8ac1fe44d38072 0xa921fec313050e 0x6dc3ad48a38356 0xa1c55948b98e8e))) (q (q (w 0x6dc56048f393ea 0x1d243cd879d0eba 0x2c2c1a48aba9293 0x2844438849900ba) (w 0x259e259824907ce 0x139455d88690791 0x259c092806f02b2 0x545668a110692)) (q (w 0x71424c887108fe 0x9241f384b306c2 0x2c2c32e87cc90d3 0x12041a4849900ba) (w 0x21a419f8a1110e2 0x1f36259824907ce 0x18141608b1315d5 0x5641e481db09ca)))) (q (q (q (w 0x1a64092806f00da 0x1204139847f0932 0x2b345088871038a 0xcfc1b08017002a) (w 0xf9c1b188690a82 0x125c3e684b30492 0x2b6430942738492 0x126402e8b0b06c3)) (q (w 0x28441b185310f82 0xf9c139848110e2 0x2b4a1e4c4b30492 0x124c1a483630a62) (w 0x18bc27244b387ce 0x12cc37b8493159a 0x11fc0a1812502b2 0xf2404b8015067a))) (q (q (w 0x125c13981c50492 0x48423f40978492 0x124c23741c58022 0x9cc04b824907ce) (w 0x1ecc44387b8812f 0xbd4128821c8493 0xf0400843c9905a 0x18be24984428967)) (q (w 0x23e234cc49515fd 0x16e435a46f795a2 0x1f3600689588d6b 0x48c3f489830d31) (w 0x46c1de805c90d3 0xd1a47cc47908ee 0x298c224496786f6 0x2b440b587cc9423)))))) (q (q (q (q (q (w 0x80e14a8202956f 0x2af618e831b001d 0x2b063c4836f0f45 0x11f2562caf50fd1) (w 0x2812566c2f50aaa 0x5c43284ad38926 0xe641e8841495af 0xe5e31f8697072e)) (q (w 0x28421ccc11908f1 0x13d428b44158166 0x2b8605682a89423 0x1122574c0cd0069) (w 0x1ae43bb4aeb8156 0xb7447e4aed8f7e 0x1204518847685bb 0x1a6426e48fd90e6))) (q (q (w 0x56409e817c9463 0xfd44958332827b 0x1fd41eb82250276 0x21cc041890f10fe) (w 0x125c31585e8844b 0xd4c2bf850a87af 0x28661158a189257 0x229e1a488a704e5)) (q (w 0xfb2131c2630fe1 0xbc28d47f1877e 0x12541f640318062 0x2bbe2c283bf07db) (w 0xcb2578c21100b9 0x238a03bc07900ee 0x134a03cc1b50b66 0xdfc1bd80db1642)))) (q (q (q (w 0x1b620dac45908b6 0x178c51846d98a02 0x37455081b50b0e 0x2bba0dac421107a) (w 0x2bc2550c585012e 0xa1c17882ef0236 0x26a43124af193ea 0x256e006895a95e7)) (q (w 0x17257ac0970c5d 0x298c4ed4aff882a 0x14041e2896693b7 0x83e1078ae692cf) (w 0x27ca573ca6314e9 0x80c17a869d08e6 0x11ce34c82110fb2 0x1ad417a812112b1))) (q (q (w 0x1a741e185030432 0x11cc3f4871908ee 0x1de2239c9f5050e 0x80c34e46b5903a) (w 0x2adc10b85030a02 0x11cc26384c50f9a 0x108455089f515e2 0xd341b9833888e7)) (q (w 0x17fc140827f0c72 0x6d23ecc4eb084a 0x16c428b41b58986 0x1e843ec83b907ea) (w 0x26043488767036a 0x15fc247804d0c8e 0x11cc3bc86b9103a 0x1bf436984630d8a))))) (q (q (q (q (w 0x1f0427587530e46 0x1ecc2a487950a9a 0x16c41ba8516836b 0x25c31781b48773) (w 0x11ce14a8868836b 0x152628182930b25 0x9222c9c5ab11f9 0x16ac39186d3044a)) (q (w 0x6d4112c7b30f72 0x6d61eb84630f82 0x2b323ecc69914e9 0x46c34c828713ea) (w 0x6d42c3864f0b0a 0x21a63e08463044a 0x6d44acc5670d71 0xf5c43487790f82))) (q (q (w 0x8440d5823a836b 0x2bba11dc30b04da 0x291402e4869883e 0xefc4f94a45850e) (w 0x7ac18f825a9543 0x82c2af8a9d15ca 0x24408f800d13de 0x6ac13684790742)) (q (w 0x1c6408a8ada823f 0x45602d8493102a 0x1382105c5b91641 0x140c3588b2102ee) (w 0x176c2ee84dc82ef 0x1404545417782ee 0x67450b43a1802e 0x82e105800e93df)))) (q (q (q (w 0x1e02358c5030d62 0x16b438b86f10922 0x15bc47e89e90b56 0xa82248c435096a) (w 0x285e18581ab050e 0x1740bb83990d39 0x161c11d417790d2 0x6d425a87d90477)) (q (w 0x17942c38a308733 0x68c28745e38bc6 0x192c0bf866b1463 0x1ae4390869d0afe) (w 0x77c4638719023e 0x1e541a887230da6 0x87c3bc853f0f0e 0x1ecc27584b5023f))) (q (q (w 0x1a761cc87c1036a 0xe8404b869902ed 0xe6425a869d02ef 0x2b9a1ccc4b50bc6) (w 0x161c08a43a18476 0x6d425a83990742 0x2c641df8afe822b 0x454531871908ee)) (q (w 0xe6425a81b50a7e 0xe661a88aba822b 0xe643ca84910f71 0x14fc3c387c1022a) (w 0x25c4344115836a 0x130c3ec43998b0a 0x14fc3c3889d0f42 0x47c0bb43a18476)))))))) (q (q (q (q (q (q (q (w 0x159c44e87a10986 0x14fc3c383510a16 0x1e541d0879509d6 0x4540da87b30f82) (w 0x454453862e822b 0x1f0208ac7b309d6 0xf5c2318115044a 0x47e24e8442822b)) (q (w 0xbd20bbc25105e1 0x161455041b58526 0x9ce52b8272844b 0xe863cf88550f45) (w 0xf5e3c988550f2d 0x28b2248c8ed15f5 0x140c0cd45e3822a 0x1c8e10c819a8d3b))) (q (q (w 0x2c43e1827314c5 0x295c5314273940a 0xa9c0d384d28fb3 0x162c2c485c50232) (w 0x259c1df89a915e6 0x124424b847909c6 0x2b42c445c58986 0x1fc2434c6251112)) (q (w 0x27b44d4861b083a 0x5ec4834889892e 0x1892476c2d1015a 0x125c2c480971112) (w 0x140c2aa819a9113 0x2a409f89cf08f6 0xc5c15082a703d6 0x2a638c805915e6)))) (q (q (q (w 0x2a41458289139d 0x24d401384b50e32 0x9e02c8af3062e 0x1432054c8ed1111) (w 0x7ae3d984eb033a 0x2a43dc856911d5 0x1ef42d084eb0bc6 0x151401f82d10f66)) (q (w 0x9a054c1150a86 0x229c28685c5033a 0x15c57989db0ace 0x151424b888900b2) (w 0x45427585e30a86 0xcca013c0a90f66 0x18e42e783f10d1a 0x924450854f0662))) (q (q (w 0x1d9c47f80530ae2 0x1e544d481ab126a 0x120424e84a10fc2 0x13ac37e86d308c6) (w 0x1ee42b487b30b42 0x1ee42b481ea8153 0x19aa0f5c1150f7a 0xfc40d183330cf6)) (q (w 0x153c2e783d110f2 0x142c28682491142 0x1ecc2d084eb0ece 0x24d2124c7b90ad2) (w 0x7ae08a854503d6 0x6741d68b251555 0x7ac187850d0a9e 0x15a43d985a109d6))))) (q (q (q (q (w 0xb142f180a90f72 0x77c3de80270492 0x9e08a854508c6 0x7c2054c5890c49) (w 0x188208ac2350466 0x80a0f5c4a114da 0x1f7c31142498422 0x28a198c5890946)) (q (w 0x9042e840a382a2 0xd20a8c5a511c6 0x15c20a4241819e 0x157c30082f68667) (w 0x48c45e820287a3 0x14041e28654882b 0x128e06389aa8943 0x1ae416f856712c1))) (q (q (w 0x26043b3454385fe 0x22e4466875a8aab 0x11fa2f1c76d0b8b 0x564563465587be) (w 0x15562aa87b282b3 0x19ae55f89290ec9 0x19ee006800f1369 0x184c30b82ff145d)) (q (w 0x1f7411683189113 0x22f61e186e0914f 0x1aa475c69908f1 0x23fe2038403068e) (w 0x28aa483c96709a5 0x36622d890701b2 0x541e0812508fd 0x16743cf412580de)))) (q (q (q (w 0x26043a7459d8f36 0x1d42483c7af0ec6 0x1ec449ac7651302 0x1ddc44b874292c3) (w 0x24f649e87a092cf 0x26d623b8a5108fd 0x1dec3aa89810ed1 0x29462d5879093b7)) (q (w 0x209a545c5ab0f05 0xd7c4da4a9d8cba 0x111255bc83d08b2 0x124c40a84e102b2) (w 0x138600a80de82b3 0x1db43c8856f0d71 0x140404748158f2e 0xa1458d860313f2))) (q (q (w 0x171255dc2c910da 0x63c01b4ac7884a 0x1ffc4f7843c806f 0x260439649ef86a2) (w 0x21dc39546d58daa 0x2b1c42486d50e82 0x1716316836f0b8a 0x1b563a489810eb9)) (q (w 0x2adc41082e90b8a 0x9c29e862d0a76 0x6dc1b7851a85d3 0x1d0c563c76b0b8b) (w 0x208417487570ede 0x14ec55b862d0a7a 0x5660ac802709d6 0x21243b9827913c5)))))) (q (q (q (q (q (w 0x18b455b88210ec2 0x56429d853d0e9a 0x164c3db4159804e 0x26c55542e990aa) (w 0x21543354593833a 0x2b242758abb159b 0x207a56dc02702b2 0x38447548b7916e)) (q (w 0xc8c0e58807022a 0x120444740e185a6 0x3845678add0136 0x10c43686030a02) (w 0x8b40a240e1850a 0x516537855f117a 0x29440381e90549 0x8b614282d3019a))) (q (q (w 0x166c57685670289 0x8b437685ff11aa 0x274c4f788b701c2 0x1e7c3c98abf0f0a) (w 0x2b6c169854109d6 0x21543358159004e 0x38627581591592 0x3840a2c15905d1)) (q (w 0x9c55d891081c3 0x1c943dd422d82b2 0x15043aa822d15b2 0x9c2d088af0f12) (w 0x3843d181590f7e 0x8c411982a681c3 0xc7c12d823f045b 0x77404785570ab6)))) (q (q (q (w 0x21b430189b501b2 0x124422d83bb1576 0x9c22c837b06fe 0x3840ac81450a8e) (w 0x150455b80e081b3 0x1b7206cc02701b2 0xd944284145811e 0x1efc07085a108b2)) (q (w 0x1d9206cc0d902b2 0x3863db8751125a 0x2ac53181ab1555 0x150458c8aa315d6) (w 0xb244368abb0e06 0x164457a423f850a 0x3640ac823f05d3 0x21b4551423f804e))) (q (q (w 0x8e411b88ad0777 0x25c1ad83570b32 0x12460ac85470c5e 0x1244488885501c1) (w 0x38606c8159047e 0x49636c81250719 0xa2c05588a314c5 0xccc09283bb15d6)) (q (w 0x150455b82d302b2 0x110452b4125804e 0x25c23b83590b32 0x564092897d1632) (w 0xba401382d30a82 0x36607080d902b2 0x22bc070c5a10f7d 0x1162092c7890f46))))) (q (q (q (q (w 0x230a11fc47706be 0x1adc3d84333881a 0x3643da87730777 0x1f842f440d982b2) (w 0x1c920acc627062a 0x15a444b44418ad2 0x18a424b88d68923 0x189e22087ae8aaf)) (q (w 0x9e06c8557004d 0x9dc2fe87eb0545 0x155e4af874081b3 0x2d216bc2d70c19) (w 0x28f205ac091027e 0x22bc1ca850b0b36 0x24421cac4eb06a2 0x24a23f0c2c905a6))) (q (q (w 0x9c30347eb884a 0x161c2e5488f8c5a 0x1b41c785f70bea 0x51c34c817d00de) (w 0x18b421084e509ba 0xea419d8b0e871f 0x2a7c26e80f7135a 0x5f207bc62d0842)) (q (w 0x13740a388a382b6 0x1e3a456c0f709ca 0x223c56648b787ae 0x22f6013885909d6) (w 0xeea461c2790fcd 0x1dca45ec88f117a 0x223c45e88d59592 0x21544af8764917b)))) (q (q (q (w 0x2dc447802710b2 0x223c1dd88bd08b6 0xe3a1ddc88f11aa 0x3de316860f01ee) (w 0x18b407b83950f11 0x183207bc7a30f6a 0x1e5c01380f70fc2 0x22b430740f78776)) (q (w 0x1efa1c7c62d0842 0xe3c55b439590a6 0x116c3da8027072a 0xeec07b845906ca) (w 0xe3e1f0859481ef 0x1e2c39988c30eb5 0xe761ce87608777 0x3da1a2c3450a09))) (q (q (w 0x1462013c0271282 0x1462039c5a500e6 0xca07bc5a50372 0xcf44ec40338472) (w 0x141628189188373 0xff22d2c0171495 0x4433d43fd80b6 0x3de27b80f68cf7)) (q (w 0x297a27bc2871205 0x4436447e180b6 0x223e24984768d93 0x25521e4c2870791) (w 0x234c2f448ad86ea 0x263a18ac62b062a 0x15ac16e45e98c52 0x18ae210890885bb))))))) (q (q (q (q (q (q (w 0x182245ec53d0bdd 0x3c35146098a82 0x44007868e8d47 0x44351468f801a) (w 0x20e44eb46a3801a 0x9ac45e483988fa 0x14ec210824c917b 0x18241dd424d8c5a)) (q (w 0x182644e876a8777 0x36246ac89d0f11 0x1d8206cc5ff0e26 0x51246bc7731252) (w 0xa1415e89630e06 0x20842f148eb950a 0x18b42dc8567117a 0x1e5c40a83d70d72))) (q (q (w 0x9c26384c50d46 0x1df441483ba902b 0x214c44b836f0e8e 0x187c3c985670b42) (w 0x20540ac84970c52 0x9343ac41598f16 0x1da435c889d0ace 0x208421289290d42)) (q (w 0x131426384b50c5a 0x1da21ddc159004e 0x2056335892910aa 0x23ac12a8975100d) (w 0xb2436482ff15c6 0x17542bc803c9053 0x1d5434a8267112e 0xdd41b988310c6a)))) (q (q (q (w 0x1e243df80e1072a 0x9fc41486d70e02 0x20542ff889d0502 0x131426384b50776) (w 0x13ac0ac8425004e 0x22f441086d482b3 0x15bc316879d0b72 0x1a9435c83a10ace)) (q (w 0x131426381590f46 0x131c41c4159804e 0x26a43f689ed004e 0xdd631484970c46) (w 0x26e446b415982b2 0x12840348821010a 0x1ec43d7862d0d62 0x15dc2b785810c66))) (q (q (w 0x1204246848f0ace 0x1b1c378881d0d72 0x131c26288670e2e 0x1e3c013879b084a) (w 0xeec1ba87b48777 0x27c4501415982b2 0x14ec31684210c1e 0x1dbc3bd8ac90c12)) (q (w 0x131425a83750ee6 0x5660ac80270eda 0x1da21bac4eb1251 0x2a743be43bb962a) (w 0x18263c5878f14a2 0xb5a0e2c3c50389 0x7ac30f46b18a82 0x1b561b98a1083d7))))) (q (q (q (q (w 0x87238bc2610659 0xefc4fa421d9306 0x16e410b8aa6902b 0x105440a847e9053) (w 0x8944fa44158246 0x16dc007812105ea 0x140c10c8829154e 0x11043a34225850e)) (q (w 0x22f63c987911073 0x18e214fc29f05e9 0x9ec4dd48d784fa 0x23ae2ff843904fa) (w 0x1172481ca1905dd 0x35446084cd0b06 0x210415f49099262 0xcc619881ea9233))) (q (q (w 0x7942668abd13f1 0xa3449880d5059e 0x25561f48362925b 0x1b22432c0d510c9) (w 0x11fa4b1c31b063a 0x1c943a04975933a 0x1d3a392c7630eca 0x1d324c7c7af0e2a)) (q (w 0x289a248c7b10922 0x1eba4d6c28d0636 0x26d636688510922 0x207a138c93b04e1) (w 0x1d5a40fc8071082 0x1dda4ddc7430e2a 0xd7c4ba496192c2 0x25b24bac45908b6)))) (q (q (q (w 0x9ac0fc496d8526 0x2766067845c93af 0x2c6c50c80b5053d 0xa1c49682c911a2) (w 0x1d1438a8758853f 0x1582468c7811516 0x5dc17a4815902a 0x3404c829b02ef)) (q (w 0x48c20a84cf01c6 0xa1c301896d0072 0x24b629e82d681c7 0x27e613581cb03f1) (w 0x354167891903c9 0x1bd438d86509233 0xf9426e46518d96 0x125c44681eb14da))) (q (q (w 0x65444241eb8c52 0x11cc34c88f900ce 0xa3418e82f71306 0x1bc0e2488d8242) (w 0x84c03341c580da 0x7160e2812108e6 0x1d82092c1250f69 0x23fc1c642138776)) (q (w 0x12541b186e10db2 0x2a8c28083c50e32 0xa5420a86028dc3 0xd12370c96d0dc2) (w 0x46c55986030326 0xa1c3f4847908ee 0x2b8c30982f90902 0x7ac09286e115b2)))))) (q (q (q (q (q (w 0x1e2455887ba8327 0x1cea1a2c7a30f6a 0x1e6a370c73710aa 0x23543da43a18742) (w 0x185439bc7a30f2e 0x1ebc44e878291ab 0x18a419848f98f22 0x140c5068aa28663)) (q (w 0xcc44b188c108ea 0xa340c984c50e06 0x2846187862291ff 0x283c47c4a278c52) (w 0x289c1d081250592 0x64c25a828d11fe 0x1fc42b388d491ff 0x7b455a89f705f2))) (q (q (w 0x13643068a090a8e 0x1c0c13a884909ae 0x1b8416a8287098e 0xe8421282131132) (w 0x23fc19888b7024a 0x181a13ac193096a 0x283a26cc9130a8e 0x226447c86e105aa)) (q (w 0xd141d08425050e 0x9d451388b70426 0x9d60c984b511fe 0x185c17c828702ed) (w 0x11c424b86c9024a 0x131c26282750902 0x192092c1590326 0x9d609281938c5a)))) (q (q (q (w 0x1a3c351889d10cd 0x7142e544718d4a 0x8cc17741c580de 0x492040c0810452) (w 0x131c23846a39006 0x2be2238c4b5098a 0x57427246e18242 0x1a643f78ad48fe3)) (q (w 0x260c17b85f3061a 0x4841438081105a 0x23ca3f7c62d0fe2 0x126434c87f1846e) (w 0x20426e85f3092a 0x18b43f7832508e6 0x1c145594081850e 0x126434c8a190422))) (q (q (w 0xa1c09086e105ea 0x2ac434d46e193ea 0x1a94347886715e2 0xc940068011001e) (w 0x20420f841b0dc2 0x18b413a882108e2 0x92434c4081824a 0x1b6426f89f500ce)) (q (w 0x172c0ae82250732 0x177403781c5071a 0x23ca0e2c5d9012e 0x125424c89f51206) (w 0x714192847309ba 0xa1c41080810bba 0x49431684710d46 0x1b64034408184ea))))) (q (q (q (q (w 0xa340ee41c58a92 0x96c019819705de 0x1a6410482690be6 0x7120cbc62d09ba) (w 0x193c1b1811b0b1e 0x48c0e241dd8b0a 0xe640ee833f07a2 0x243c4b441c5842e)) (q (w 0xd14468860906a2 0x17d42f6824703ba 0x776038838d0c5a 0x46c0918a191565) (w 0x826143882d05de 0x107c316885f03b9 0x23e20eec20913ea 0x18241a88b23121e))) (q (q (w 0x714134c73711a2 0x107c0cb84b503ba 0x1c41c6820913ea 0x80c02b87f0832f) (w 0x23ec2f789f5148a 0x27d41018068838b 0x20a411283990a02 0x18241a8888283bb)) (q (w 0x774548856711a2 0x65c128824b038a 0x20413a862d1042 0x1822101c1251076) (w 0x67432e88d10ffe 0x17944fa8a45161a 0x7140ee8203083e 0x20ec0cb824b04a2)))) (q (q (q (w 0x18b413a88210102 0x12d41344197824a 0x27d420f849509ba 0x16e4129825905de) (w 0x2041438821032e 0x49441d862d04ea 0xa5442b408182b2 0x65e263888c824b)) (q (w 0xbdc091896d00d1 0x71614682170e06 0x105c1bc84b30815 0x1a642638a7483bb) (w 0x80e5688b05064a 0xfb2112c8310101 0x7141aa83bd0b22 0x137c26286c903a2))) (q (q (w 0x1c1c15280cd01de 0xc2c24a841d134a 0xaec15e820913ea 0x2041648823050e) (w 0x1d5422087ba819b 0x3bc40341c58f7e 0x2b1426f80371342 0xbe424082a10546)) (q (w 0xb241438ae30c26 0x170c56c81dd038a 0x258c26284171576 0x208c0cb80cd0636) (w 0x1eea01bc2250102 0x1efc3aa87690fb6 0x128455140cd8f6a 0x3be1df8a0d1542)))))))))) (q (q (q (q (w 0x244407785670c29 0x27d44888ae3092a 0x89410482f9061e 0x20540bb40ef806e) (w 0x131c36489c104a2 0x2a8c0918415098a 0xa1c10185030a02 0x2a8c2808564832f)) (q (w 0x270419287f904a2 0x12541df8ad5141a 0x15c12487f083a3 0x65c0e889f50b32) (w 0x125c50841978662 0x1c543a841d18c52 0x263c24881dd90aa 0x74406682130d9a))) (q (q (w 0x89401b80ef032e 0xde0ac808114b2 0x160c09e841b09c9 0x11fc31688c11212) (w 0x130c22c8a5906be 0x106c2c18a068103 0x2044ba80f309ca 0x11643168a590c16)) (q (w 0xe2040c4c308b6 0x27d40918ab30352 0x125424c869908fe 0xa1c22c823f06be) (w 0x2a8a066c4c3004e 0xa1c301886d082a 0x1b3447e898e81df 0xa7c109891101de)))) (q (q (q (w 0x180c1a180cd1062 0x11640f58081050e 0x9e01b84c3004e 0xde29384070a51) (w 0x20620183ff0a49 0x3362948a210a49 0x1692077c59f0f21 0x25143c140f386fa)) (q (w 0x4400784d282b3 0x80e2cf89fa832f 0x149a104c2590b8d 0x89606688410fe6) (w 0xbd211fc6550e09 0x167c2a74249841a 0x8fc3f4426989da 0x2ae4013423f8246))) (q (q (w 0x1e142cf878284eb 0x20e0418158853f 0x56610885870abd 0x1e4a152c38908b1) (w 0xacc30640ef81de 0x147c52342b38a56 0x100c1ff82b30a6e 0x48c239847f064a)) (q (w 0x13f4037807100d6 0xace0138a0709fe 0x6434f868111f9 0x13f4159823f1336) (w 0x281c27d81eb09fe 0x7ae0138805004e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(3,1153060607526346949),(4,1024045),(5,1153058409979240617),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,145140366901257),(14,1243039678521843730),(17,106663500726409),(18,7932955736791659724959),(19,136904634491092),(20,121510263562434),(24,6913015815),(25,15906611389),(26,106663500767378),(27,1044962122311262374),(28,109414427410578),(30,1513254010252525640),(32,11275534473),(33,13423018121),(34,13423149193),(38,15089778950057228369924),(39,68726725238869),(40,68727060840516),(41,53881774465043),(42,188186834760201105790816354310),(46,13691617436),(48,14351918195407746891782),(49,589330491430234693269357027410),(50,140754200436905),(51,106663500832914),(52,106664373272722),(53,113812473921682),(57,508963389318856751),(58,1035932928931324066),(59,17),(60,6912598057),(61,7584202769),(62,68726725238861),(63,62129588314185),(64,1044962122311262411),(65,8633977015148269445156),(71,106663500767381),(73,106663500800151),(74,8228103644170304176287),(75,129758010237125),(80,1243008891927830546),(81,1297054836503805975),(84,1139539913106489500),(90,116558635663509),(100,1582161660512826952449269436645382),(101,873787398823288983),(102,8560329705973794521246),(108,6788964822960780779602),(111,819742003801809042),(112,1135039055815106663),(113,39050514756261587397473790933752791192),(114,963870386419851410),(119,1080992567657357396),(121,70126220838741285646262440),(123,62129319567395),(135,15121510078609214046209153087049875460),(138,6973698017312745242760),(143,139102919499972),(146,986392784549527699),(152,5839167517),(153,393245),(154,47834460725325),(158,10805797016),(162,7158165460798552686743),(164,1067465274222330020),(168,62129655570479),(172,8892402629447102455981),(175,1153042464845824152),(185,1085495069048692899),(187,846779546229661850),(190,88521290514584),(195,1342104577746755623),(201,16712081577),(203,8191322755908301471890),(209,1315075283132653602),(214,94569275629730),(216,60480052076579),(218,846779545692692634),(220,119860593516741),(223,10846928735012546469922),(224,10847144907794660253730),(225,88859811120687052333850632),(226,1135039063197548668),(232,139104932815035),(233,8523323606392395554974),(236,819750800968704162),(237,1035923583082487970),(238,8855193828844842573879),(241,188421),(242,7932955736791659724953),(245,1121518367704514747),(247,101716705083529),(256,17780331217934466373546237974989029380),(257,7584178250),(260,1080995317913600191),(261,8892393622246505341086),(263,8707921652069246017699),(265,1135039062929227830),(266,1058459173606678686),(269,136351656140851),(270,579413369261873683508621492378),(272,1342104578082299938),(274,8560329705973794463902),(278,97868414558356),(285,1085496715363328169),(288,968380583385440407),(289,69520614145177476433330230),(292,6936818042713255731354),(294,1121528814205739183),(299,1076460377775333538),(305,8388976681),(308,62129655603274),(311,1080978823360118984),(312,594281344155407496812338331784),(313,8597218686673765204121),(314,1121516717967032483),(321,163425616602532670644250787844),(331,563000536661114930),(335,1080992566852051016),(338,127008492937423),(363,136904768299161),(366,37783101322572609528414267),(372,9298240005718681542869),(377,8707921672961711906989),(384,8389091373),(388,307032101584110996091390001156),(393,112162736734356),(394,2072817),(399,12819316918),(400,118210319081622),(407,68722698199065),(409,122060555296801),(421,47833655304200),(423,59380205199433),(430,112163609419970),(431,126457461932231),(432,1135039063197196380),(437,47834259382345),(438,495452590436900937),(442,56630352240695),(443,12027664488512367419458),(450,8191322743263917785246),(453,963883583378350274),(455,1080994218401947820),(456,1035941177416278213),(458,1135039055815041094),(459,2271823016320594566124354790293510),(461,360328106927792153),(462,69521130654043427144712274),(464,1135039062929490006),(467,4026785817),(476,56631426211919),(477,1135039059707355190),(484,8633923006041897058458),(489,68726725189709),(491,1135039061720621140),(505,4612194964770450964484),(508,1135039055815106667),(510,104466155413652),(521,139100973129882),(529,1040435979809480854),(532,131954214576300),(534,51682885574723),(535,51682885148691),(544,7584178217),(567,9187528014428355788997),(570,71032767728592055201939643),(584,8855473075661239574630),(593,17115575191170419564760689313000325124),(599,139103053717676),(600,1076469725167837367),(620,9445854494003337691289),(624,878301993499820183),(625,120960977658058),(635,8744810636617775857818),(642,8892402629444485013660),(663,62129655603248),(673,8781708649251381665842),(676,1071985916682657955),(682,1117019163639373865),(683,819747495117914134),(684,72241988714110318246510746),(696,7181344845),(705,1035952722691031239),(708,139104127639708),(712,138554573168874),(713,101167350980629),(718,8855473100950074122326),(738,3800470679781305147433),(740,138554169589859),(753,7822257256850374058068),(756,1139547611030266008),(787,1053968764226027561),(789,8892375589155761365145),(791,14698586308),(792,14351864145614343290884),(793,14315015698961427202052),(794,14499438098204019703812),(795,1769969080590188548),(796,14647012050793696116740),(797,53882177380402),(798,14794631044877875544068),(799,15089787958356128956422),(801,7181492262),(802,14499483139698522718212),(803,14610163604140780027908),(804,14646976032994008252434),(805,14942204997467551956996),(806,14351828127814655426578),(807,132507057873052),(808,579387977797812130688010534940),(809,14610172612439680614406),(811,8389533756),(812,3252501),(814,15705358435),(815,3186971),(816,3219739),(820,3219749),(821,72543445338204482248130619),(822,3350821),(823,3252519),(825,3186987),(828,3219787),(829,8855364992571938938989),(830,873790697559441448),(831,139104060407995),(832,873787397950546031),(833,3187015),(836,3187019),(837,139104932954332),(839,927851486079336520),(845,1053948976305422442),(846,8670771448846790983843),(847,1135013769598091388),(848,927841590474686518),(850,963883581633183830),(851,7583793193),(852,8892389116449197318345),(854,72846340961481333518287016),(856,136902687924377),(858,136351925117020),(859,8389533755),(860,8389492795),(862,6107619350),(863,136905372803077),(864,3800358079344857653273),(866,68726389317673),(870,131957100691567),(872,68725584338964),(874,60480052453443),(877,136904701452472),(878,828760199246659732),(881,71939646596776409353871518),(883,14352066847730554765318),(884,100616321048724),(885,968378385838825619),(886,1080993118420090992),(887,8043600154838470156311),(889,846777896559509652),(891,71335294344894647226482863),(893,1071984270166769859),(895,7859249834636969795720),(897,15772180658),(899,7822248247451828027543),(900,64685132308770366667554967),(902,2292105426830165765949484571869188),(903,1315105519970877477),(904,614090803816416128958354473145),(905,12684599388),(906,60480052191273),(907,7583686688),(908,1058467972988494019),(910,136904768413849),(912,8389304349),(913,71032730672951778725888163),(914,8855491097760222773302),(916,117269973957713831009583108),(993,14295793817),(994,828760199313776788),(995,14295793811),(996,8523301092793580413097),(997,118210789040281),(998,136353267695774),(999,14462598659850004201478),(1000,1582191371073917402547305542893572),(1001,2089281327771555914135819929124868),(1002,127008492937417),(1003,47834259382294),(1004,8744752106866795282580),(1006,8781708649255677542556),(1007,1139541013624758459),(1008,1153060604774555796),(1009,15772475570),(1010,56628540227625),(1011,47832447205401),(1012,999920078253678739),(1013,441400597942853687),(1014,140754468577483),(1017,131404995747998),(1018,68726859587658),(1019,62129789820970),(1021,53882177364018),(1022,7248601124),(1023,53881774612516),(1024,127008023060630),(1025,16712081640),(1026,16712081639),(1027,136901479940246),(1028,995347200802963530),(1029,8523413693780588830886),(1030,6912770084),(1031,16712007849),(1032,7584178218),(1033,127005875314838),(1035,16711999657),(1036,14429708438),(1037,120960574922947),(1038,8389361723),(1039,1121509569195131030),(1040,17181909175),(1041,16980582583),(1042,6912786470),(1043,495452590436966473),(1045,71939794188723605458084010),(1046,104466222637210),(1047,122608365781166),(1048,16711753897),(1049,120960574922953),(1050,1040453574143320214),(1051,140754200436937),(1052,954855487563456596),(1054,14698602646),(1055,409875400551030809),(1056,113262516822174),(1057,8781695141208057897161),(1058,508946892819038233),(1059,1071985919501590726),(1060,17181909145),(1061,8781695141208057634985),(1062,9187518998432739565704),(1063,7584145446),(1064,7382818886),(1065,7584145478),(1066,8389533799),(1068,16712007863),(1069,8389533788),(1070,16712007833),(1072,9482630857768951791752),(1073,118211393167510),(1074,64986552030362042941857945),(1075,1035941175671111782),(1076,76473229051235222850707609),(1077,58829979689010),(1078,1925283),(1079,70126220762173494508462216),(1080,14228742341),(1081,8389484636),(1082,463922444504809545),(1083,391858252256043033),(1084,368677),(1085,8117553790714981597333),(1086,7584178244),(1087,8389484604),(1088,463924642386993193),(1090,136901949841574),(1091,7181492294),(1092,131953878605916),(1093,1851575),(1095,122060489269450),(1096,140754200363177),(1097,963886880972759098),(1098,50583374045252),(1099,62129789829161),(1101,62125158744072),(1102,463922444504834121),(1103,47834258989081),(1104,60480052191267),(1105,88521156264087),(1106,50583239802953),(1107,76171108344370893684162716),(1108,3468397745861227175958),(1109,74961259975859206551306404),(1110,56630687973455),(1111,60480052453449),(1112,1851539),(1113,8117553791813754970268),(1114,959367886438342792),(1115,1135039062929473620),(1116,7822239234750920949799),(1117,8781695141208057520291),(1118,1080992567657824340),(1119,6912884786),(1120,15168135351),(1121,47832715681817),(1122,62129319895113),(1123,14832083003),(1124,999917328065355935),(1125,139104932823228),(1126,3959873574),(1127,1053944575775555645),(1129,16980353196),(1131,119988322814695694584037380),(1132,1153060607526346938),(1133,131957302050973),(1134,131957099831405),(1135,32989308706842),(1136,8523251547150365376681),(1137,7382818854),(1138,1044945627757215825),(1139,981901272838471763),(1140,12684599404),(1141,982954013269756257299236700164),(1142,110512261275801),(1143,104466222637226),(1144,7248633924),(1146,8560226109437798326425),(1147,423386197420040217),(1152,1071985919434211494),(1154,1004406083547447455),(1155,8634112154477198655547),(1157,986394981894971547),(1158,58830784970802),(1159,126452226678852),(1160,9298240003516235317372),(1161,140754199847065),(1162,118210520432786),(1163,8892402629447102578844),(1164,75263565298804501731590297),(1165,1053942376752324662),(1166,68727060521001),(1167,1022435323785953426),(1168,8781713157803979694253),(1169,50033483989069),(1170,140754199961753),(1171,140754200355017),(1172,53881573171255),(1173,68726054101069),(1174,136905372278937),(1175,53882177216562),(1176,122060220588185),(1177,14647124667723489001476),(1178,8855256902879259975739),(1179,128657827389637),(1180,1153060608599883932),(1181,113261375971486),(1182,1117010361909420082),(1183,6198790603742216781847),(1184,16980582632),(1185,1892515),(1186,59379332751396),(1187,16644915299),(1188,70730646913600100204658774),(1189,1040449724912951449),(1190,102266125508775),(1191,8892402627248079429833),(1192,8892402627248079167657),(1193,46731190542344),(1194,130306356609221),(1195,136355147202671),(1196,15905824827),(1197,927837192025522216),(1198,230284051237417362433687814148),(1199,3959873558),(1200,8855473085561676562544),(1202,8781690634857772146863),(1203,8855274917277635280954),(1205,423388398255448090),(1206,15772115107),(1207,15772082339),(1208,128106796474565),(1209,51682885673030),(1211,56631426146377),(1212,7896044216645155479575),(1213,50583642480708),(1214,13624737989),(1215,120960574906568),(1216,56628808704041),(1218,140754468643004),(1219,1004420926081917090),(1220,16980287636),(1221,117661368910023),(1222,14698586260),(1224,7583793199),(1225,423388948615307290),(1226,8486506694834220736662),(1227,8892389116999288766630),(1228,927842140230459543),(1229,127008827916394),(1230,100065961246871),(1231,188180185631299740482142339076),(1232,75263528319747960587092117),(1233,1085495067035615368),(1235,9445872493556225515707),(1236,16980213949),(1237,2089303612203088261587729672962052),(1238,842274297670394025),(1239,959370087072415897),(1240,1121513417821536409),(1241,120960977592474),(1242,1080992568865783878),(1243,1724175665335251888982071854546948),(1244,1751954682080706564),(1245,6863008542918494183482),(1246,62129319632937),(1247,136904701313193),(1248,131404458803358),(1249,8670825501388973662362),(1250,8781695141206178521257),(1251,68725584339004),(1252,47832447107097),(1253,139100771614868),(1254,117658147291287),(1255,9335119983614356635794),(1256,9187325323305381281940),(1257,8855473093253559672903),(1258,66801195160903945496641682),(1259,72846340749790159054356616),(1260,118210788794515),(1261,9297996782747138359399),(1262,130307363242181),(1263,995399983804268701),(1264,8486466146493447602262),(1265,69521130672057822499717161),(1266,981901827359596693),(1267,119989023840512291612180484),(1268,884741),(1269,1085494518957334697),(1270,140754468823260),(1271,6936804487928002265161),(1272,16711622793),(1273,1062978718233223331),(1274,13691756731),(1275,112162736898212),(1276,72846340749794557503545480),(1278,139100973129898),(1279,837769594638147638),(1280,14905212431228647825442),(1281,70126184003807081819349128),(1282,14765695129),(1283,1851579),(1284,64684320570944889677881480),(1285,124808261599429),(1286,990912328102273171),(1287,101167016157291),(1289,7248076835),(1290,8781713157805590405283),(1291,102816686645417),(1292,11476992165),(1293,801733653411602580),(1294,959364588507529369),(1295,118209782268057),(1297,574474002033287802400930152614),(1298,1062978719843958959),(1300,7248601156),(1301,113261375897751),(1302,138555110064358),(1303,1080966173539803194),(1304,10773339929196208914466),(1305,8560329682881567023240),(1306,10404224894390134603803),(1307,97318457401512),(1308,4612194975768520499268),(1309,563012082002993225),(1311,968380583385489559),(1312,8389533741),(1313,122060220784841),(1316,14832804012),(1318,819742003801809045),(1319,8191322742713088147605),(1321,9335124487216131555484),(1322,1040456319767822376),(1323,130304477339796),(1324,16712081609),(1325,130306423758996),(1326,1067456477726613652),(1328,117108794171545),(1329,121510733455532),(1330,8781695141206715383966),(1331,1085494517682479270),(1332,463920795237367881),(1333,1080995317913739438),(1334,139101912670395),(1335,138552223965370),(1336,136904768413865),(1337,136902688039081),(1339,8523251547150365376687),(1340,8523224525002509721750),(1341,846777896962072729),(1342,72846562344937562890952873),(1343,72846488553457668425375913),(1344,14295597204),(1345,127008827957394),(1346,104465886994601),(1347,8523364145386782736542),(1348,127006345191593),(1350,1085498917339250839),(1351,1076489519061254295),(1353,8781690634858913095846),(1354,8892371083904719020190),(1355,1040449724778561682),(1356,141302211190980),(1357,846777896626626708),(1361,9298240003517040574610),(1362,9298194960917522522197),(1364,74960116232682942630133908),(1365,101167352021140),(1366,1139540462862434491),(1367,72544035643031935813140562),(1369,75263454537272516463001746),(1370,1121499673255026852),(1372,15503605923),(1373,1121525515268055208),(1374,927846539149631651),(1375,1080981572541087827),(1376,9298122893429356421191),(1377,1080992561818779716),(1379,495232234565234869996572041257),(1380,1080966173539754042),(1381,13893099706),(1385,14698586265),(1387,12961514535936590303655315639092953092),(1388,138554573144173),(1391,120960977461407),(1392,846777896022548633),(1393,131957099831356),(1396,873798943896707223),(1401,139104060408012),(1402,129758010237141),(1403,121507981590685),(1406,1135024768069632083),(1408,990912328840593594),(1409,113262516879511),(1411,124259243933883),(1412,71939794188743397875146910),(1421,136901479956628),(1422,8634112170970813104212),(1423,846777896962203817),(1424,8781713157804248031390),(1426,990912328102264981),(1427,8670938097428045684914),(1428,68310876628332994337489059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473764,get4 s2473764 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473764 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149a11fc4d50c0d 0x181a159c24f04a6 0x87417b433189ae 0xcfe30a81c4843b) (w 0x14921a1c3e908dd 0x3a1a2c4050812 0xa5410e435582e6 0x283210ec06d00ce)) (q (w 0xea41d2802310e2 0x24dc4f883aa86c7 0x18341b18039141a 0x8fc27d84ff09fa) (w 0x9c0f58a070662 0x94c0928068847f 0x93c092425394d6 0x94c532852b00d2))) (q (q (w 0x2104104852a824b 0x131411f838b024a 0x13fc27e81eb0986 0x4960138a0709f6) (w 0x266c52a84410031 0x2832104c4ff09fa 0x18a424b8a6d0fda 0x8fc56c833e847f)) (q (w 0x9c50384fb05f2 0x824091800d02ee 0x49429b8a070c02 0x4960f584c5004e) (w 0x4960928805004d 0x494090816b0439 0x281c27e84ff09f6 0x1b6a092c02703d6)))) (q (q (q (w 0x17042b241eb85aa 0x9c1a180968413 0x8fe29b8a70843b 0x20604083410199) (w 0x73c1668a2311c1 0x1e003811e84a7 0x285a08fc9dd012d 0x25c306433185a6)) (q (w 0xb543ec82d50f86 0x111a04bca050162 0x13ac2e240a7814e 0xd0e1478ab8867f) (w 0xbd21b1c4fd0c05 0xa1c189830b0456 0x1ee42b787c08457 0xe364d3862286f3))) (q (q (w 0x7ee13681ab03f5 0xb821ccc2c70579 0x21443da43bd8bfa 0xfb60198a5c87a3) (w 0x27121ffc03f1405 0xb4064440b8a72 0x191417d8326805b 0x1daa064c0770e1a)) (q (w 0xd443c342fb80fe 0xbee17d8774882b 0xe6614280d10731 0x106e132856d0ba1) (w 0x76220ec4ff0db9 0x340cb4195832a 0x7661a0838a832f 0x22421a0caf71565))))) (q (q (q (q (w 0x15f41e9438b8a6e 0x34007869a87a7 0x15d4323446f8022 0x105c47a44718ae6) (w 0x11ce20a8794882f 0xf40d1866d0d2d 0x12ce0d7852a8943 0x65e22d80d3032d)) (q (w 0x188430f84ab1351 0x298408144ab8c52 0x139a269c0b305aa 0x7da1f2c61f07ca) (w 0x1e62273c1a7038e 0xd1a28fc427084a 0x97c56b456d8c02 0x10f212fc3270652))) (q (q (w 0x14dc12945758b26 0xd6c225425389f6 0x2c430e89a90afb 0x13e42ff45879362) (w 0x187c18888d289f3 0x7844cf43118c42 0x1ff42e88a130446 0x188c2c588d283c3)) (q (w 0x163e2bc87288447 0x182a2c9c99508b5 0xa4c124459985a6 0x169624084428493) (w 0x1f0a2e1c1691499 0xe322ecc9f506b6 0x1bc526438d894e 0x3e21c8c5930722)))) (q (q (q (w 0x3e60688175015a 0x1e220bac51f11cd 0x1bbc3cc45dd86a2 0x1eb42b787a68bcb) (w 0x23344bc82b08beb 0x195648d87688c13 0x5d60ba851f0f15 0x1f9a28fc9ff0ed1)) (q (w 0x22c14b466d91ee 0xf6431e865b0142 0x184c21c8227026e 0x17209bc427138e) (w 0x14041f3833d05e6 0x267a113c033029a 0xabc13d82b10366 0xbce20383a8852f))) (q (q (w 0x1374272814702f9 0x253c0698a8c828f 0x95c29443d99002 0x115c0b480cc84af) (w 0x33c1aa80348d33 0x25ec3d6469b81a6 0x84452946a38bba 0x14ec4d146c980ae)) (q (w 0x24ec403468f8d1e 0x18b442446d99456 0xcfc40288668dc3 0x2454352819312b6) (w 0x1a84006800f0022 0xe4011868f0db2 0xe60078011001a 0x2a8a347c42b14d1)))))) (q (q (q (q (q (w 0x8c16982710a6e 0xe4008800f001a 0x19ec34088968047 0x3400880390032) (w 0x1844011895b001e 0x1c542cc867c8047 0xe400c88670b42 0x18a4515881f0d42)) (q (w 0x3c00680230d3e 0x273c25542718022 0xe2c4ad844108de 0x8c34f862904e2) (w 0x3400880390032 0x1f7c111400d801e 0x108429f83a8801f 0x6611481f48023))) (q (q (w 0xe5a007c00f0621 0x343e640238076 0x12342b986128073 0x8a603f87628447) (w 0x140406981270791 0x9c61438603123e 0x49c0bb83251059 0x6444e84311850e)) (q (w 0x12bc02e83410296 0xfac14389d5045e 0x64618786210c46 0x52e02b814b13a1) (w 0x17427b80910fc1 0xa1c009814b1272 0xc3c310862307d6 0x64424e81248297)))) (q (q (q (w 0x18a418786230296 0x64616482a28297 0xc921a0c3510e61 0x12b449c439780e2) (w 0x109c53443c98c46 0x113e25b844e88df 0x792008c03f0021 0x13ec4cb449d858e)) (q (w 0x15ce25b87ac89ef 0x16f62de85bb0071 0x18860e7853309ed 0x19c03580690071) (w 0x1a6215844e80cf 0x2322035c59f0f79 0xdc2e3444f82d6 0x113c42040378a4e))) (q (q (w 0x14b2227ca970a5a 0x3320f4c52503d2 0x8dc0d640cd868a 0x171e2cf8738846f) (w 0x12a605984a90889 0x116233dc15b09bd 0x19a33ec45d0d32 0x19f2340c35d0f8e)) (q (w 0x13f41c384590992 0x1a8635a87c08d3f 0x1a961be83570749 0x660d280191651) (w 0x6d20d2c4f5125d 0x6a418c41b58432 0xa1437482a30dba 0x1c643f4806689eb))))) (q (q (q (q (w 0xbbc0b183248d6b 0x21543c046d985ea 0x286a377c7850f12 0x143c21f819d0136) (w 0x9de2ff827706a2 0x15e413b8487133d 0x142c28781850af6 0x1cfc3da84eb0bfe)) (q (w 0x77c31486d70e4e 0x6164df842706a2 0x143a0f0c57b03c1 0x121c0f089b7133e) (w 0x9de0c484eb0906 0x14bc3fb82010441 0x19d434683b70ad2 0x1ec04683f50c72))) (q (q (w 0xc40c4899308ce 0x213c2d088530bfe 0xd341a98021084e 0x2c407f407b89d6) (w 0x534222420185aa 0xc6c4e140af815e 0x11141f38446829b 0x293a14dc9f50536)) (q (w 0x4fc09384cd1576 0x1bc192452f8122 0x1a3419080388d1b 0x19c047809105e2) (w 0x86415386030a02 0xa1c16486d91432 0x58c297803885e3 0xa8c50c82ef05ea)))) (q (q (q (w 0xbc614382f10542 0x24409f883d0621 0xbbc18d899d00da 0x4fe1438177042e) (w 0x38c02d83c71241 0x11740d682370a02 0x1c4143896d0c06 0x267409f82a70546)) (q (w 0x5dc177831b04b2 0xbc2071c287042e 0x38e14380e30fc6 0xe5a09fc28705e9) (w 0x195c3d441ad80de 0x1af210bc617090a 0x1d943cf82378182 0xa5c28842f18e76))) (q (q (w 0x9f432289b70f9e 0xf4c00485fb04f6 0x1f9c3eb889f0e42 0x56c16142978aee) (w 0x18a4492415d82ba 0x16dc2dc80388643 0x3b4043801c872f 0x18b4005401d81d6)) (q (w 0x3ae14a80668017 0x29ea076c53705ad 0xb1c151429585aa 0x1204234452f815a) (w 0xa24145806688d3 0xf2401984aa8b6f 0xb44570403393da 0x95e12b85248957))))))) (q (q (q (q (q (q (w 0x1d321a0c3410e65 0x15bc3a7452590aa 0x1f54204867c8b73 0x1e92204c5350706) (w 0xd232bc79b096e 0xd94259403581ae 0x26604c806681af 0x1e92040c4fd0101)) (q (w 0x1d2c3b8875f1302 0x1d74215875e8967 0x1dfc213877c8cfb 0x17a618a85e88d1b) (w 0x9444b281d90411 0x2a5c12b41d989f6 0x202a104c2850516 0x18b42a342518392))) (q (q (w 0x1c160d788cc84af 0x236238cc6291225 0x1bea0e8c1d10c52 0x8e446546fb870e) (w 0x1a2c18a83e10b2a 0x165616987c487c3 0x74409288b304e9 0xd8c033427587c2)) (q (w 0x9c09288b304ea 0x2bca13ac3e103a2 0xc5413a805911b6 0x13f427f806684eb) (w 0xf86335877686c7 0x22f439288df05f5 0x159c17c84e307c2 0x11f40828b1b09d2)))) (q (q (q (w 0x8e41c78b251162 0x4941c5861f0c46 0xc540e8802704ea 0x7460e88027124e) (w 0x8a63b282290eb1 0x74213ac4410e89 0x18a442441d18c52 0x74624b81d085f7)) (q (w 0x9a104c2890411 0x1024421438f902e 0x138e2de852a8813 0x203a30fc36508b1) (w 0xe3c0e8859115ea 0x5ac11246238326 0x2a5c22b8422844b 0xa3c148844e88af))) (q (q (w 0x24c40b589190fe6 0x115a227c7cb0712 0x180448c44578dd6 0xe2422b816b089e) (w 0x5ae16789310f96 0xd8e1b1851d13b1 0x1efc227ca071111 0xbfc2a18ae288af)) (q (w 0x11643bb852104f2 0x12143d484c3140e 0x5ac3b2879308ae 0xd8e42e87bf06c6) (w 0xb5450284db1169 0x115c314836288af 0xd8e4248817008a 0x1024290c0cf1505))))) (q (q (q (q (w 0xd8e1b185351002 0x1b72204c3170de5 0x13d407280130516 0x3fc092817b02f2) (w 0x121404d87a90206 0x2afc1a88895087a 0x1e141b1879f0f26 0x11442486290f7e)) (q (w 0x3960f582d5137e 0x1ea4081c0b70d79 0x11407280970402 0x1e7c0f582d5137e) (w 0xbec3df40e586c6 0x112c1d184d28403 0x12143c980b109ea 0x216416a881d0902))) (q (q (w 0xa2e10086110eee 0x1ea4139c273004d 0xb5407288590516 0x1eda145c0e512c2) (w 0xa341b1ca0f1576 0x394100828b059e 0xac4251882489eb 0x13ac31d827b04fa)) (q (w 0xa1c2ec89ae8947 0xc4403686d88a87 0xa8414a80a51432 0xf5c4e382f90546) (w 0x183413987a90a86 0x1ec4145828705aa 0x13d4100861101ca 0x2c437442018d62)))) (q (q (q (w 0x11422b884884e7 0x28141f386808517 0x29e0098015014e 0x19c1ac80af00b9) (w 0x28744d785950356 0x172057c0b105aa 0x6ac0f6831189a6 0x1efc48787b683db)) (q (w 0x7b4154861d044e 0x2814407806707ce 0xd2405782890c16 0x29c05882d501ca) (w 0x2c422382010516 0x24642648930814f 0x121440e8777063a 0x1ea4237879f093a))) (q (q (w 0x1e140538793004e 0xa1407287b10402 0x279c23840af8f7e 0x185c3098369060e) (w 0x1b3c3db8887121a 0x7b63d8871f0df2 0x1bb4503881d0eed 0x1e7c25a845b019e)) (q (w 0x1d940f687b108de 0x109c3df8485015e 0x29c3c980270f52 0x33e07282010f0a) (w 0x6d4108827100cd 0xa5408280a5027e 0x1ddc14389930546 0x33c30b881d05f2)))))) (q (q (q (q (q (w 0x1e7c057876503da 0x1e143d882d508de 0x1efc24284270402 0x29c01387a90f26) (w 0x80426c40a781ca 0x29e053862901ca 0x2be236896b076d 0x19a067c29301d5)) (q (w 0xbc43d440e58232 0x4664ed87b481d7 0x1d543a3804f0e95 0x30439841ed912e) (w 0xe74121845110ea 0x26c05b80fe8403 0x9c63f287a48487 0x29c39d42898e96))) (q (q (w 0x1e2434787a2852b 0x1d1a178c7b50f5a 0x1e221cec74b090a 0x115e3df8755108a) (w 0x49a06fc01301bd 0x5409340138026 0x2160428066802b 0x19a093c29100cd)) (q (w 0x48c03340918122 0x29605280668247 0x19a06dc0db00cd 0x44c033411d823a) (w 0x45e08b80668227 0x49a033c0ab00cd 0x49e3e480ab851e 0x532148c2850939)))) (q (q (q (w 0xa14297414d851a 0xa3e147886488db 0x2c9a0a2c5b70289 0x113410044718156) (w 0x78602581e08403 0x9bc1fd84c908b1 0xd4089809884df 0x44e261888e806b)) (q (w 0x23a1fdc51d0b05 0x70224ec4fd09fe 0x4dc36841c18ce2 0xe0c26b8458826f) (w 0x104269c927109a 0x72c4c344d99062 0x251227aca1f1262 0x2b220d0c57b0342))) (q (q (w 0x1c643bd452f925a 0x2492297c7730a5e 0xc843bd8ac90c5a 0x1dda2a1c7730eae) (w 0x14bc3a189bd0dc2 0x26da2a1c5430ee6 0x10ec21c809f03c2 0x14c42788a104ee)) (q (w 0x1ddc2d089bd0bfe 0x13ac359870b0dca 0x1656397876d084e 0x242bf88eb0c8d) (w 0x1dec24286130e42 0x1c2c3728595062a 0x1db421384eb0d66 0x1dcc01387710a86))))) (q (q (q (q (w 0x1656411877a8a87 0x18b441045d99592 0x17663b985d90cd7 0x26ea2a1c5430eae) (w 0x17a43b983210a5e 0x1dcc3bb85a10a86 0xc863b98ac90ef6 0x1dcc3ab81b70561)) (q (w 0x11741b288248a5f 0x1d5c0db852f016e 0xc840c987430ee6 0x21ea297c3210cd6) (w 0x150e4c6862f0926 0x14bc3b784eb158d 0x19c63b985d90eae 0x14ec30782d50c11))) (q (q (w 0x1dcc3a181b70ce2 0x18b42ec87570a5e 0xc8431680650642 0xe0c261845880cb) (w 0x14be04e843c8643 0xd2c1cd841100a9 0x10f409c803b108a 0x20143bb870b0dca)) (q (w 0x194424872f0a5e 0x1dbc21a889306a2 0x30c22841398e86 0x16a43e789b90982) (w 0x142c4b386450c66 0x1234517836b0342 0x4e4314877b091e 0x1acc38586e506a2)))) (q (q (q (w 0x224c03288050eee 0x1dac3a1876f086a 0xd2e2db86028273 0x4e603288170271) (w 0x16dc43e87e30ee9 0x19440287770d3e 0x27b443e87748737 0x19440287770c52)) (q (w 0xe1c1fd834a88a3 0x1dc426182a508b2 0xe6c228877b090a 0x4e43b5848106a2) (w 0x25e414b413980ca 0x1dc4190876f1126 0x1cbc3bd8757090a 0x14d40f5894110b2))) (q (q (w 0x1b9440287770272 0x10d403286b30e16 0x57c1f1826e8273 0x3a2137c4430952) (w 0xec22280e98136 0xa2c397826f12f2 0x181c3b585370e86 0x1db44028481124e)) (q (w 0xc863ab80650272 0x1af43b880e91319 0xa2c39789790076 0x1db440b87430ed6) (w 0x1dbc3ab80650272 0xe6e436806681d3 0xe4c1f94451931a 0x1ddc359870b01d2)))))))) (q (q (q (q (q (q (q (w 0xc84314877b100a 0x3a603288170e86 0x13bc02a80b9055d 0x122428585130bf6) (w 0x25f408987710916 0x1dec38586e5145e 0x1d5c19087430c52 0x136439784430692)) (q (w 0x20140748481140a 0x19409c876d102e 0x3a614287e28173 0x110c1a4887d0eea) (w 0x19440287770902 0x2e609c876d0172 0xd0c30184fd00cd 0x5bc1964113850a))) (q (q (w 0x1dec05c88888273 0xc862f48065100a 0x3b41a1c1eb0515 0x249a190c0650642) (w 0x201403245d98c52 0x1c2c37282968c13 0x25043bd87770d66 0x1dbc4bc88930c12)) (q (w 0xc843b6885d0e5e 0x136451d876a8ce3 0xc843b680b900ca 0x1dec33886090eee) (w 0x28e2338c85d1282 0x14d43b583510172 0x19433883210eda 0xc9a340c6090eee)))) (q (q (q (w 0x1dec31483c905f2 0xd4443e87750d02 0xc843b685350ed6 0x19c429b874304ce) (w 0x19c6304877700ca 0xd442fc80b90871 0x17e6190876d0ed6 0x17e4340c53510b1)) (q (w 0x17e6338875700ca 0x1d5c2fc80510b29 0xc843b683510ce2 0x1a043b586090eee) (w 0x19603286710eae 0xd72190ca230575 0x13c3d3459587ce 0x58400a45f98f22))) (q (q (w 0x58400940158126 0x15bc39c4015802a 0x18262b7878282c3 0x1e72338c56f0f21) (w 0x16f42f846818ade 0xe1c1c4869a8d17 0x34c29080cc8d1f 0x13e2066c45d08b2)) (q (w 0x121409b44f984f6 0x14862b787ae826f 0x27e4205839f0be1 0x59c01c85bd0496) (w 0x49c29888e114f2 0x14aa1cfc1cf14ce 0x237234dc5bd1082 0x73c29546b3900a))))) (q (q (q (q (w 0x132c01c46d18a66 0x37440c46e58992 0x184435983788dd3 0x2372290c5210d67) (w 0x21dc0b046eb8cd6 0x14841b788dd125a 0x10ac30886eb0caa 0x1bb419f85b88ddb)) (q (w 0x184437586550a42 0x220431185b88ddb 0x1bac32a86ed0bea 0x1acc32e861106de) (w 0x2bd440146ed8a42 0x1acc46e8567004e 0x107c1f3815e8de7 0x1b8446e405980b2))) (q (q (w 0x109c24288a487cf 0x184437985f50ce2 0x1bce05e82b08ce3 0x1c542d985b10ca2) (w 0x5842bf856f0b02 0x14842dc81b707ce 0x148630886eb0caa 0xe442c985c308b1)) (q (w 0x12042b7c4450886 0xc1c30b45b98d66 0x19c42dc85210b87 0x1bb434086eb07ce) (w 0x148646e81930726 0xde22dcc2c7135d 0x145a290c6110a42 0x290a122c51b048a)))) (q (q (q (w 0x2ba407f46558992 0x18ac1d5833b014a 0x3fe01f84e70842 0x17b40f782f30b95) (w 0x1084126860f0bee 0x14ec35985670c5a 0x182446e861106f2 0x5820f7c0e70a42)) (q (w 0x18441bc81ef07ce 0x184c1a485a482c3 0x58427681ef8a16 0xa14507424d8ec6) (w 0xf9e494875885e7 0xf92273c4851039 0x3d6536844b01ea 0x25221f2c2591605))) (q (q (w 0x116a290c79d0b3a 0x13ec583459d90c2 0x257c05b859c8b4b 0x1d5228fc3270a3e) (w 0x29c28f82670d6e 0x5ac29b80650c52 0x212416a8537008a 0xbfc10b416b90ba)) (q (w 0x18a40c287ac842f 0x39c3778217030b 0x151c45b8027014e 0x212431482d510ba) (w 0x281a0b5c06502d6 0x29c1a8805109d2 0x151c45b86ef030a 0x18a416a80a701ce)))))) (q (q (q (q (q (w 0x5ac092885d1092 0x85e27d8a06830b 0xe7424284410f4e 0x22f21cec12510b6) (w 0x5ac053839d042e 0x7140c2885d0a6e 0x5ac0c28537042e 0x5ae42e88490c52)) (q (w 0x1354252897108b1 0x21740b58a050f86 0x228c26f416b9092 0x180a0c2c4a908b6) (w 0x16dc0c284c907f6 0x25c419d84a507c6 0xe1c1a5418582d6 0x1944af82128697))) (q (q (w 0xfec1a585470662 0x29243148a4f00de 0xe121cec45b016e 0x2c7c08a81cb038e) (w 0x44c2a34115850a 0x29241ce86e9022a 0x61454c84470886 0x44e0b580430c0a)) (q (w 0x111c08acab900cd 0x1a7c2db84a506ba 0x61408a8444830b 0x456089869f0b6e) (w 0x61622183910889 0x466032881d0231 0x2b6432e81ef0389 0x38a1c8c629101e)))) (q (q (q (w 0x4641c8839d93ea 0x4540c28481094a 0x5ac0898859101e 0xd6406d41138c52) (w 0x7c40d581a700ba 0x4560e58a850496 0x29dc24e83e50a59 0x216408a854703ae)) (q (w 0x111452682c9050a 0x132c26a8a990072 0x44c22c845d0992 0x44e254816b0086) (w 0x2934270835d088d 0x45622c845d0996 0x151c08a851d0695 0x9bc41082d3094a))) (q (q (w 0x5ac08986070c16 0x6dc03c84a28227 0x61609280648233 0x17c20c8c2850321) (w 0x212a0ebc2b3146e 0x29c2f4424b8a72 0xd6629c886e8567 0xf141c3821d0ad9)) (q (w 0x13ec30185b70412 0x8761a888f08413 0x11d21c8c629001d 0x11f44d9803915be) (w 0x25bc35a8123029a 0x3843da414d9182 0x2c041e2806681c3 0x5321f1c98d12de))))) (q (q (q (q (w 0xf8a0a6c28d0e06 0xc2c17a43e38926 0x1c0c53181230422 0x25bc1f1828d029a) (w 0xbce16482f285eb 0x1b321f1caf50c19 0x44c3ce43fb8a6a 0x26c409c85c688eb)) (q (w 0x2e417c8651050e 0x242fc848b0912 0x16a430986b70c2a 0x1d3c3d382670b4e) (w 0x2e656c87b70f76 0x147636685370b3e 0x196c3e7816f0039 0x122c244863d0c8a))) (q (q (w 0x1be43098009009e 0x16b414a871f0d9e 0x1d443d4803b0b5e 0x2b6428e82950f0a) (w 0x1b341fd85370172 0x1b3429b80b907f2 0x49435c8064803b 0x2b642c887bb15ea)) (q (w 0x2bd43c940b9803a 0x167c3c288f106a2 0x2e42c88ad907f6 0x2fc454401d803a) (w 0xfe617d801c8173 0x191a1fdc4ed0bfd 0x18e421c809f0906 0x10f427784f1013a)))) (q (q (q (w 0x1ce41a885ff0342 0x1c6c3d3874f0f06 0xfec3db86f50d96 0x14dc00e81d107f2) (w 0xfe607786cd0a6a 0xb244f782f90d4d 0x52c03282790ec6 0x1d3c3db85fb003a)) (q (w 0x1b3429a87830a6e 0x14762ba850e87f7 0xd442cf87650592 0x17ec3668535053e) (w 0x740a5806504f2 0xfe41fd80ef07f2 0x167c3d343f981de 0x44c3cf43fb8f52))) (q (q (w 0x10ac36685350b3e 0x7441fd842701de 0x10ac0778475003a 0xfec3668535084e) (w 0x17a223ac01d03a2 0x129c1c6898501ea 0x1d8a07ac6290c16 0xb5441087391186)) (q (w 0x182c3ce80f500ca 0x7429a86290226 0x3d6366847507f2 0x7407a859f0565) (w 0x181c00ec47507f2 0x13fc03340f58c52 0x180c4c682b389fa 0x122414387a7071b))))))) (q (q (q (q (q (q (w 0xcbc09c8651119e 0x1d3c1338a41064e 0x1eec2d385a905a6 0x167c30685c701ea) (w 0x1eea1fcc01d0d9a 0x167c1fc80f506c2 0x29041e9865086c3 0x3bc1338139065e)) (q (w 0x3d43dd85c706c2 0x4e62cf85a90b4e 0x1b3409c88170e9d 0x7442e41398b3e) (w 0xacc30141398272 0x18344c6829906c3 0xfe6366801d07a7 0x12dc15880d708a9))) (q (q (w 0x3041fc83fb0856 0x1d9436682950b36 0x35e09c801d10b2 0x35c3cf84d90225) (w 0x35e09c80a70d9a 0x2b0a00ec01d10b1 0xa7c1a887b709da 0x4e405386cd09b2)) (q (w 0xf8214fc0d701de 0xfea158c7b709da 0x35c15881250d7a 0x1d9414f879f0182) (w 0x7609c8295003a 0x4e400e80f50f7d 0x35e2ca8446803b 0x13fc27e80670839)))) (q (q (q (w 0xb2414286030c02 0x2fc05d87d081eb 0x1c403684d08273 0xa7e0bb803880e3) (w 0xac618e831b0071 0x1c01342ef85de 0x3c60788592800f 0x38a0ebc1d70abd)) (q (w 0x3cc2db43e18536 0x33c30140f3850a 0x1d94461879e87f3 0x2a9430943fb8e76) (w 0x134642a84758aee 0x195c25b88550f59 0x187c1ca451f8742 0x9c28f84d10f6a))) (q (q (w 0x18ca1cac4b5116e 0x24ac03c80610b86 0x13ac25e84bb090a 0x1ea43df87b10d8a) (w 0x1be4367871f0ea2 0xe5645b8027072a 0x38c47181af1341 0x84c17c87b70322)) (q (w 0x29c38a861710e6 0x207403287b10ea2 0x2aec07541918f7e 0x38a25dc027014e) (w 0x64400e84bb0e26 0x1efc242881d00ca 0x22dc01380a70f52 0x3842d084748323))))) (q (q (q (q (w 0x41c4c94475916e 0x1a540308645090e 0x15ec1f8803d0d26 0x225c03c85d50af2) (w 0x1eb43da83d104ce 0x1b5c38087270eaa 0xe540c8847509a2 0x6461c98027116e)) (q (w 0x1af43d688c30309 0x1cfc3b487a30182 0x49435b8064830b 0x7b21e8c185072b) (w 0x21640c283d10aee 0x6440f584d90a6a 0x7b43f1801c83db 0x3ce0c8853501e6))) (q (q (w 0x4940f6c3fb00c9 0x136407983d181d6 0x64429a81eb10b2 0x29dc4cc82bc81e7) (w 0xfd41fb84668323 0x20040b480de83d7 0x1d40f240df8faa 0x89203ac285143e)) (q (w 0x1b4c3e84225868a 0xbe455a43f18dfa 0xfde2868615033a 0xfee02e8a491065) (w 0x184c183857f0c95 0x122432544758c2e 0x1aa223ac4750916 0xd5c22344bb89f6)))) (q (q (q (w 0x15b606e8a8e89a3 0x110a1e4c6290791 0x6ac540457586ae 0x185a2c9c0b1143a) (w 0x20c437745958902 0x15ce2b987a28b3b 0x1b622cfc3150f51 0x1b6036806f05de)) (q (w 0x204c511849d0545 0xa140e78a89058a 0xc8c12c81d88b5b 0x21cc1db41d99596) (w 0xc8e13d88d684b3 0x229a003c629000d 0xa3a2d7c7dd0432 0x13ac018428f8596))) (q (q (w 0x1bc440286f88063 0x226c36f45c78062 0x1bc4017802b102e 0x332015c5c70062) (w 0x1b8a017c5390706 0xac37e40318b7a 0x16dc05884d08057 0x117427f8240819b)) (q (w 0xf661ec83830d5a 0x1de43d983750ecd 0x86e10d877886eb 0x134614a82370f51) (w 0x2b4c317805906b9 0x179c12d4059804e 0xa0e015828284b7 0x18ca1aec0770fa5)))))) (q (q (q (q (q (w 0x1dc32245c780ee 0x179e03b86468b97 0x192a026c0770099 0x1dc31e45ed80ee) (w 0xac03b863e8bef 0x1dc01580608bf3 0xac03b865280c3 0xac03b87ce8c13)) (q (w 0x187e01586308c1f 0x18d2315c02b0c71 0xac00246318056 0x18ce03b895c800b) (w 0xfca31ac02b0c6d 0x1dc4d543f380ee 0xac03b80548c6f 0x18e6015893280ab))) (q (q (w 0x1b9a184c0770611 0x26e231ec02b00ee 0x1dc087463f8056 0x1dc386410f8056) (w 0x1dc01646458056 0x32601580c8805b 0x8a323c077133d 0x97a011c02b00ee)) (q (w 0x26da12fc02b00ee 0x163a325c02b00ee 0x1dc13b458f80ee 0xac14b42778056) (w 0x1dc0f0429780ee 0x128e03b84a283c3 0x4e208cc0770231 0x4da09cc02b00ee)))) (q (q (q (w 0x1dc1f8413780ee 0x1de03b847487e3 0x1ea2015c02b0645 0xc8e1d084b70a3e) (w 0x1d1a23ac5fb0a31 0x14663a5874508de 0x2dc080816d0659 0x14664de85188a3f)) (q (w 0x168428c87150e91 0x194603085c68a33 0x171a329c277109d 0x19bc30446578c3e) (w 0x86610c869c8cb7 0x184a035c06b0f71 0x4ec319467182c2 0x1a064fa81768277))) (q (q (w 0x1112035c01d00d5 0xb4454d469d80ce 0x16e614285b88d53 0x41c0b780bf02ad) (w 0x1a0c03085cb06ee 0xf3401e86930d2a 0x17440a885cf04ca 0x2fe19a83f50b42)) (q (w 0x2c4257861d0d51 0x2124066858682a3 0xd6c1d18310819b 0x1cfa132c2d50c1a) (w 0x196c0e1431188ae 0x14c42dd86988387 0xe8e4a787d51002 0x32e0bc80cb01f5))))) (q (q (q (q (w 0x3ee304866f037d 0x1d7c0db84750511 0x6fe3d285a10e96 0x1eb442a88170f49) (w 0x166431686290f52 0x1d2c22087a68513 0x169c30743cd8512 0xbcc38a875e87eb)) (q (w 0xbce144874b0b56 0xf362cf83910799 0x20143d4801d112d 0xa243a582f30f4a) (w 0x1e9c1e685f50f5a 0x215410b87a485e7 0x1eb4305862d0f52 0x6fa22bc2f3079a))) (q (q (w 0xbcc16487a9042e 0x1dfa0dfc4570512 0x201452c87a5067e 0x1e643af82890e96) (w 0xbcc1f081bf067f 0x115c16482d50512 0x107c2ca815e837f 0x27d435387a90c5a)) (q (w 0x1eb43a582f9061a 0x115c14482d5079a 0xcfc14b87a888eb 0x38c3cc81750bca) (w 0x1d7c0df878d08ea 0x115c16a82c90e6a 0xf343d682890d86 0x1a9c3d441bf85e6)))) (q (q (q (w 0xbe4144874b0cd6 0x1ea44028270852f 0x19413c82f90d4e 0x1d2c14b875f037e) (w 0x24743d642718512 0x1d2c22087a70792 0x9c40df80650512 0x6fc41084b284e3)) (q (w 0x1ea4402862d0512 0x140c2d741bf84e2 0xa2607a854684e3 0x3fa14bc1bf0f55) (w 0x8c40fc40ff8a7e 0x10641d441f783ee 0xacc22341f98702 0x14d40928603023e))) (q (q (w 0x140e04231850e 0xbce24086708383 0x76a00ac1410029 0x93c0ca4141831e) (w 0xa2c29d8910832b 0xa2a0edc34310ba 0xcfe0ed871d0a6a 0x2b041328a490895)) (q (w 0x15cc05b842b08aa 0x63c50f88070f46 0x9cc0df86dd0352 0xb3c04b82850162) (w 0x25e19f87b503b6 0x1e240b588af0f45 0xb5c29e80e10d62 0x25e04b80ed0f6a))))))))) (q (q (q (q (q (q (q (q (w 0xe4c0898ac110a1 0x11420c7c7b501c2 0x63c377862f06ae 0xf8c164891083b7) (w 0x1bbc41881db0b22 0x44c178418f831e 0x1672132c18f03b7 0x1a5a132c2650726)) (q (w 0x11c216bc03d009a 0x175456c840d0dfe 0x1040708365112e 0x1d543df82671222) (w 0xbc6377809704ca 0xee436a81390d79 0x21440d882f10f46 0x38404b873f0dae))) (q (q (w 0x63c03c81bf09d6 0x4e613287550f6a 0x63c09c839303b5 0x1920c7c8170273) (w 0x1da404b873f1186 0x4e40e284fb140e 0x4e407a818f0f46 0x134c089418f831e)) (q (w 0x63c09c80970082 0x23c26a844483b7 0x44c06f87d51002 0x14dc11f86070d3e) (w 0x25c09c818f03b6 0x23a09cc805011f 0x64c047418f8cd6 0x76c2e2875483b7)))) (q (q (q (w 0x4e43da84eb0f46 0x1d520edc18f0ed2 0x1ed43b484eb1102 0x15bc252811506ca) (w 0x76c04b818f0272 0x23c401853d0f12 0x25c52c808e812f 0x13ac3fd81be811f)) (q (w 0x23c3cb87b5004e 0x7141048184812f 0x18d208ac08f100a 0x109c30787fb0a5e) (w 0x6160d982ac8273 0x24a442285090b9d 0x22a20c7c5a7081e 0x4e425e816f017a))) (q (q (w 0x109c13c8185031e 0x4e4503877a8273 0x1d5427d8115037e 0x201440b87bf038a) (w 0x23c3cb85dd0dae 0x4563b4873f0f12 0x17fc02986530d45 0x1da436b87bf01c2)) (q (w 0x6fc21387b509d6 0x64c0478797004e 0x61608a80e18eaa 0x254c02a84830871) (w 0x61401d880d0d82 0x6fc213809704fa 0x1cfc08a87b5004e 0x23c3cb85dd0f12))))) (q (q (q (q (w 0x95c30640978ed2 0x25c0ef82d51092 0x147c35e40e181c2 0x1140b587a304ce) (w 0x20143df82d503be 0x257a08ac09701c2 0x1e5c2ee843d0486 0x19416a81df008a)) (q (w 0x2bf20c2c08f024a 0x4543d6818502d6 0x25c3b4808f100a 0x3b43aa411581c2) (w 0x25e04b80e1022a 0x9c40287e30389 0xe3c04b8285011e 0x18b40e240e1811e))) (q (q (w 0x3b60ef80971042 0x6fc21385dd0a39 0x3842e4808f0f2e 0x25c0768755059a) (w 0x109c275851c81db 0x1ed404b82c90bba 0x3840df808f0f2e 0x61604d843c822b)) (q (w 0x1e5c21385dd1556 0x23c07081bf0592 0x674188418f812e 0x4544028253031e) (w 0x4560768097050a 0x4520c7c1c70431 0x5ac3d141c5925a 0x94c3da81c508de)))) (q (q (q (w 0x6fc3c4808f0f2e 0x25c08a80ed01c2 0x716370811481db 0x147421e842f0c7d) (w 0x225424184870b8e 0x5ac3d185730342 0x3b43aa81c50f7e 0x109c08a82cf050a)) (q (w 0x177404b80e1037e 0x23c3cb86d70f12 0x25c0798831012f 0x296404b408f811e) (w 0x24a43a0408f811e 0x25844838569112e 0x1caa04bc65d0856 0x15a422089e9017e))) (q (q (w 0x241c24889b50406 0x2dc2ab40bf92c2 0x241c1b2844108be 0x1ec2070c93510a6) (w 0x12d4070874d0c4e 0x7404b8521017e 0xc540a5803300ca 0x150400381bf0726)) (q (w 0x208c2ec86291282 0x23c3148849011e 0x25e0a5808e800f 0x20843cf84d10ec9) (w 0xc5417d84a704de 0x2fe314803303a2 0x20843b2827910d5 0x1edc0df80bf0f26)))))) (q (q (q (q (q (w 0x18a418a803303a2 0x25c0328007011e 0x1ce403f8732817f 0x3b603f883881c3) (w 0x1e443a783510271 0x257c0f180e101da 0x7440df806505f6 0x38616986290066)) (q (w 0x3843b184410e81 0x182c314803305a6 0x9d2070c8230c52 0x18a401987830716) (w 0x13cc41083e681db 0x1e0c34680ed0f02 0x18a4070803303a2 0x25c05f85e900ca))) (q (q (w 0x1e047800705f6 0x442019c3b30055 0x192044c089025a 0x29640794097903a) (w 0x2fe30884351062 0x17fc3ac827b0c95 0xd442c0809d013e 0x10ec21c83410a0e)) (q (w 0x109c05f84350d7e 0x51a04ec1bf090a 0x116a04fc0390992 0x27c26584e502b6) (w 0x212404e804e813f 0x181c21a8027037e 0x276402862d1042 0x117422d84c90b05)))) (q (q (q (w 0x3b625b820081c3 0x3b43cd85190eb9 0x3ae213843501d6 0x27421a80a707a1) (w 0x3ce0b086b881db 0x13a08ac087055d 0x1d22096c1bf0aee 0x10d41ca4139923a)) (q (w 0x3b644580ed025a 0x51e242809d089d 0x1c1c164895f0451 0x2fc21a8083033a) (w 0x16dc0b080b7013a 0x19422c8209070e 0x49441e84c3102e 0x5ac0a381bf004e))) (q (q (w 0x27405f843501da 0x15dc45287848107 0x121421a8175009e 0x20c27480d881db) (w 0x6fc06cc427090a 0x3aa0a3c435004e 0xbe4169888901c6 0x2fc4e38671028e)) (q (w 0x9c0df8485013a 0xb2406c40eb886a 0x3ac21a8027037e 0x13ec0b0804e81b3) (w 0x3ca075c08301b2 0x10d4092806509f6 0x20c06c80eb037e 0x5ac07681be81b3))))) (q (q (q (q (w 0x2fe06c80bf013a 0x13fc27e80a50839 0x2fc013862301d7 0xb540418601086a) (w 0x9c09640bf81b2 0x36405380bf09f6 0x9e21a809d0106 0x2763ad8083800e)) (q (w 0x5441a480510ed1 0x1d842758a05088e 0x181429e89bf0eca 0x274058884910ba) (w 0x14ec066821280a3 0x27402883430516 0x1844109405190ba 0x2fe40b80070326))) (q (q (w 0x1abc066c39307e5 0x1c3b280bf0e82 0x9c1e9875a81b3 0x15dc03e40ed800e) (w 0x10b419780bb00aa 0x1d7c25b88450d7a 0x2fc3a0826701da 0x144396875d000e)) (q (w 0x227c2d481c280fb 0x145433e889706d6 0x2fc3a0803b04ce 0xee028872d0eba) (w 0x124c4c6823110f5 0x1f42bb803b0c5e 0x1c013875b0eca 0x36408980d90eb2)))) (q (q (q (w 0x201400380270eb6 0xdbc44f80228077 0x1941f0875d0cfa 0x13ac3968977103a) (w 0x1d64305824d10aa 0x14404e862d106e 0x1d8403c86110776 0x16405f87410076)) (q (w 0x18441dd862d106e 0x1d5a011c03b0ec2 0x8c2808a07103a 0x1942011c09d049a) (w 0x122424588ad113e 0x1b14357875f0cfa 0x1d7405f874100f2 0x27401184810ade))) (q (q (w 0x18b441b80510e5a 0xec3b086110776 0x16414c87028047 0x182c41b8023131a) (w 0x18441dd824d0c5a 0x1c04e803b0ec2 0xee0b4867a8047 0x288a028c5b50be1)) (q (w 0xa4c39140598572 0x27640d869c80fb 0xbda05dc57f0b95 0x5614682ef002a) (w 0x2fe2f784d70be1 0x234a06cc5750d39 0x2dc4af40ed8422 0x4560458114825b))))))) (q (q (q (q (q (q (w 0xbba0a3c5031429 0x158c2af86d90806 0xebc32b41518dee 0x1943bc415b8766) (w 0x884015867482d3 0x11941d981830bfe 0x13b413487f70a1a 0x9c11f88b68057)) (q (w 0x1a005c00b011e 0x2e005816b8c22 0x1e4c077856b112d 0x1d1c33580270f22) (w 0x2c0b5808f004e 0x19ac45b828d0fc6 0x2e0b5808f004e 0x221440f824f0029))) (q (q (w 0x44c32a800d0636 0x36335800b0dd2 0x151a00ac0f50015 0x14943638859019a) (w 0x5642a85cd002a 0x1c0c34e81a7031d 0x19741fb40cd851a 0x8fc1988a49019a)) (q (w 0x2c1468577002a 0xe842158aae802b 0x29cc11f81930646 0x19ac1b140cd852e) (w 0x54066828d0592 0x33407a800d0c22 0x2c308800d002a 0x56281807c801b)))) (q (q (q (w 0x1832006c00d000d 0xa34301862f023e 0xba203ec00b001a 0x2c03e860d0a76) (w 0x1f6164800d03a2 0x3403e84930299 0xf74224400b8016 0x156c09f89f507be)) (q (w 0x158452d89f4801b 0xb944e8407d827e 0x344e0807d0422 0x281c1cd809902ce) (w 0xa1c381800b12da 0x6e41ef8448801b 0x297402e407d878e 0xb9c03e856114b6))) (q (q (w 0x24408b81631382 0xbac381896d0246 0x6b4005800d05da 0xff402e400d8016) (w 0x3422289df001a 0xfac1ef856080fb 0x1f6222807d019b 0x23ba077c9f51055)) (q (w 0x33402e80ef0472 0x110a077c00d13be 0x18040678565067a 0x24417b40ef81de) (w 0x152403e80ef0e06 0x244222407d801a 0x1f41088a4881df 0x342a487030d3a))))) (q (q (q (q (w 0x15641fc407d850e 0xa1c38140cf819e 0x3403e80cf01eb 0x1f407a80ee80fb) (w 0xff452440cf92da 0x1f407a8091019e 0x332006c00d12da 0x57c2f9809f048e)) (q (w 0xe741868585083e 0x128c2cd878b01c6 0x18b438a80791092 0xe4414b88b907ae) (w 0x1aec0058023024a 0x1c013800d0e8e 0x1f410b878e80fb 0x1f60038027001a))) (q (q (w 0x64c45b4091902e 0x3403e8091013f 0x3600380270722 0x15ac40b88970e8d) (w 0x343c8801d0f26 0x1f60418007100a 0x24603e88050225 0x2443a488970f3d)) (q (w 0x2014006801d102e 0x1d24220879e8123 0x12dc04884d90f3a 0x201440b8343001a) (w 0xccc19640cd80fa 0x19dc11040cf8ba6 0x1aac3a7881100ee 0x7416d80cf04ce)))) (q (q (q (w 0x19c424080d902fe 0x201440b8615060a 0x52c047800d00fa 0x1f9c01987f481c7) (w 0x1b3c3cf82950bce 0x7418280e30f6e 0x19c424584890c2a 0x3440b834309b2)) (q (w 0x1f4402800b0046 0x252019c14b011e 0xd1401b8039032a 0x13fc0198071044a) (w 0x185424082f901b2 0x23c26c85350ce2 0x2c23188170686 0x340a5807d100a))) (q (q (w 0x5944f284448067 0x44c038882f105a 0x23a4005807d100a 0x1d3a01bc14b011e) (w 0xdc06788970056 0xcc4f484630902 0x23c402801d0c26 0xb6c00688170296)) (q (w 0xa5200ec00b0046 0x334048801d0cda 0xcc402800b0046 0x741c68296803b) (w 0x52c143808f02c2 0x27a00ec07d001a 0xae04180070c22 0x2c00380271639)))))) (q (q (q (q (q (w 0x7ba005c01d001a 0x3432e800702c2 0x774003400d803a 0x64c006800a8067) (w 0x5ac006801d116e 0x3c42b7400b8106 0x25a006c4450886 0xaac00684810016)) (q (w 0x182c52c8805000e 0x230c395400d8c5a 0x2474292401d8d4e 0x27c400384d3006f) (w 0x4e2038c00b00ca 0x1940038071003a 0x2c164802305aa 0x1c600581ec803b))) (q (q (w 0x22242d883db04bd 0x98c019816f0d72 0x1c426987b10652 0xa54367875105fe) (w 0x8c4f882d5000e 0xce00580650592 0x1c01982ff0039 0x43a00ec00b00ca)) (q (w 0x81c28b82e306e2 0x97c33b817f0b62 0x12040b7807701b2 0xca417a829707b6) (w 0x21fc57186b91112 0x1b3c14a82ff126a 0x1ec4362807909d6 0x2c03280370ea2)))) (q (q (q (w 0x76003801d0db6 0x29c038828910b1 0x1a00ec01d0226 0x7400580650d6e) (w 0x1a435b89d2803b 0x7440b8831052e 0x150c0058065000e 0xce00e800b1062)) (q (w 0x205c41881130741 0x7401980070c22 0x257c49f89e0803b 0x194011827913c6) (w 0xb54011800d0016 0x18b40c9860b0cd6 0x1e4a006c01d100a 0x178c3c7401d8d4e))) (q (q (w 0x9c00588050cd6 0xbfc00e800d000e 0x9c3a3800b00ca 0xaa003c00d000e) (w 0x1e0068007102e 0x18cc09783bd10e9 0x1822005c57f0b02 0x634315810f03fe)) (q (w 0x3613c88df05be 0x102200ec60101d5 0x1582011c057015a 0x2af4161402792fe) (w 0xbba015c28d0332 0xaf4161824f0536 0x26408e80390636 0xae460828d0056))))) (q (q (q (q (w 0x1a72019c53f07fd 0x28d201bc06701ae 0x15e233846b02aa 0x152a032c0070a89) (w 0x1c3d94071800e 0x20e003873c80fb 0x1e82047c0070f29 0x1c3c34091800e)) (q (w 0x25e00387c0812b 0x1d9a04fc0070f79 0x1c3dc40a7800e 0x33e00386d2819b) (w 0xb6206bc0070ea5 0x1c38840e3800e 0x3be00388aa81d7 0x24f2078c0071459))) (q (q (w 0x1c2aa40f5800e 0x45e00383788227 0x11ca08ec0070829 0x1c350411f800e) (w 0x4be0038946824b 0xfc209cc00706e9 0x1c10d414b800e 0x5560038aa8829b)) (q (w 0x1172003c00712ad 0x10a4470416b8482 0x73c093835903ee 0x5d60e382c0824f) (w 0xa5a0bfc47f052d 0x11dc14b418d88f6 0xfc29c81268327 0x160028a00824f)))) (q (q (q (w 0x13d20ccc4ff04a1 0x13f454941a1851e 0x6fe29881f88373 0xe120c7c293031d) (w 0x16c11541c38dca 0x7e00f864680b7 0x3fa010c0210c95 0xb1c03a40ff858e)) (q (w 0xd6055803480eb 0xf6202cc2b700b1 0x12e405c402f805e 0x11e02381e08173) (w 0xa5a0e2c3bf052d 0x133414b41d1878a 0x7761e1829683b7 0xa5a0f0c493052d))) (q (q (w 0x125c14b41e3892a 0x7be24c829683db 0xa5a0fcc4c3052d 0x131c14b41ff898a) (w 0x81e26782968403 0xa5a090c121052d 0x127c14b411b8236 0x84e24d82968413)) (q (w 0xa5a10cc3c1052d 0x48c14b40e581ca 0x86e48582968247 0xa5a110c479052d) (w 0x118c094422988fa 0x8ae23183c68253 0x4a118c4630795 0x1324152401388c6)))))))) (q (q (q (q (q (q (q (w 0x3e616380f88473 0xba02cc2b500b1 0x5bc05c402f9296 0x15e2fe80568173) (w 0x64a023c049008d 0x4016404983c2 0x628d824501f6 0xb650f82550521)) (q (w 0x8fe3728a430071 0x1742cb83170b59 0xb14310839f14ae 0x17441ea85d48487) (w 0x13fc0ea8320848b 0x90c2c68a6e848f 0x514151831b073e 0x59c27e849d0072))) (q (q (w 0xafc15d8a6700b2 0x1662988285048e 0x18e242842700c5 0x1a1c31880f70bf1) (w 0x7207bc3770d0a 0xa141638ae914f2 0x27a00ec4ff09fa 0x4a20a2c0cd0ad2)) (q (w 0x76c01c412982ca 0x6e406d4165840e 0x2b2c06e83e506aa 0x2a244098533039e) (w 0xbe298802e8373 0xa8c15382c51431 0xc3c4fe8413016a 0x76e1d68192816b)))) (q (q (q (w 0x882103c1230451 0x7b433f4243820a 0x4841008220848f 0x78c0f7805c849b) (w 0x13f41c3834683c7 0x45e18a8116849f 0x2592128c42d0129 0x882129c0390b7a)) (q (w 0x7b40c942558246 0x98e243843884af 0x512132c3730c3d 0x187c2c74117822e) (w 0x9a60ff8192828b 0x7742ae426f83ba 0x31c062814a84eb 0x90e12188de8297))) (q (q (w 0x9d20cbc6e5032d 0xfd213ac4fb0b7e 0x13fc45d42898b52 0x16cc0de88e28517) (w 0x744280855c837b 0xa342828122851b 0x7142b1428f8236 0x7cc29f80428527)) (q (w 0x6cc0a541f183e2 0x24a427788cd12be 0x25410e808e8367 0xa5608b80cd03e7) (w 0xdb20b8c1710c89 0x23c214bc4eb0b46 0x45c06684430692 0x21b404e4299894e))))) (q (q (q (q (w 0x262405980a91352 0x172059c299094e 0x110406b4299813a 0x264094845a8537) (w 0x11c406d837f0056 0xae14287030736 0x9a204cc0b10af9 0x100422c41298432)) (q (w 0x86612783870462 0x4a118c5fd08d5 0x4e106824900da 0x882036c2b30745) (w 0x5c2106c229126e 0x5c6193832902de 0x64a106c20d0891 0x158a124c1f912fe))) (q (q (w 0x49a134c97d1416 0x72429541278596 0x4841cb42a38a66 0x15e41a7428f851e) (w 0xdc41d88338854b 0xade44f8082856b 0x4a05ac2910169 0x4e31288d3095a)) (q (w 0xae62b3819d1289 0x33408b80b303e5 0xaee0fc825683e7 0x2a215ec1ed0c49) (w 0x8840e2811b14da 0xb060fc81ed0576 0x17412a811b0369 0x95c0e281d114da)))) (q (q (q (w 0x19142eb41b583da 0x109c491403d807a 0xf62c7803c84af 0x6340e285531559) (w 0x17042df80390242 0x48436481b48243 0x1752090c1ed09f6 0x80401c42c385ae)) (q (w 0xaec0e28af28593 0x46c14f42cb83da 0x484054820103fe 0x486187828703da) (w 0x26c31282b9054d 0xc3c44a843d0902 0xa2204dc425050e 0x19a404185cf113e))) (q (q (w 0x7c0d184ab0822 0x21e40ef812b033a 0x109428584f1128a 0x142c27881b28347) (w 0x35c212836b014e 0x159c0d180e902d2 0x24404d82bd0152 0x25404f808f023a)) (q (w 0xb8a0d1c1ed0166 0xe4100818d020a 0x7141498a2503fa 0xbe430d89a904ea) (w 0x5a427d89ed0346 0x23c08e80910136 0x7cc0f680b3012a 0x15443c801e8347)))))) (q (q (q (q (q (w 0x159c285894509e2 0x18ec063800c8367 0x5a4067814d014e 0x9d635380d6801b) (w 0x189417c800d1026 0x1a41b380b70366 0x21c44a848104ae 0x23c35e8425087a)) (q (w 0xdac0d182630122 0x109408e809f0136 0x2cc04780950122 0x34462807c801b) (w 0x3604a8091013e 0x1622043c21703e5 0x250c11081d101ca 0x7b415d81f90596))) (q (q (w 0x3ac0c282a88137 0xe1c127855303d2 0x39627d87e30b6e 0x225c2cd87050a4d) (w 0x29c072807101ae 0x5a427d811d013e 0xc5c0748567084e 0x2cc047858912aa)) (q (w 0x7cc006809b010e 0x109c240843880e3 0x264408a81c081cb 0x17fc21e84f109de) (w 0x109c0ef8515055a 0x39431282f904ea 0x23c067814d014e 0x1c4074809b0166)))) (q (q (q (w 0x23c08e809f03e6 0x1c6043800d0166 0x382043c5671451 0x4fc0a885010126) (w 0x19fc00988d30422 0xa1c1878087048e 0x179c17e81708027 0xa0450f862b0106)) (q (w 0xb2c21385ff029a 0x15ec0c081af06d2 0x238c42982970ace 0x5a451487ff054a) (w 0x25406781f30026 0x34059808f023a 0x1f4275809f0b42 0x3b40a8400d80e2))) (q (q (w 0x4e143830f0cfe 0x2d201ec6930079 0xa040024071850e 0x60c250400584fe) (w 0x1fdc2e7841b07de 0x24e37287d4810f 0x143204dc3830816 0x80c2208571010e)) (q (w 0x27c06681170726 0x34097806b011e 0x7fc01c40878166 0x46c0da8177120a) (w 0x7b412380a90b16 0x10fa05ac30f050e 0xd4c241896b0112 0xa240308661007a))))) (q (q (q (q (w 0x1432044c5a90b4e 0x31c0ce82af0bf6 0x11b405680a71396 0xb6c044883f0106) (w 0xc3c25b8425019e 0x19b405340898256 0x159c04440ad8106 0xe4c18780130152)) (q (w 0x1b2446980b3011e 0x168403e812109f6 0x21c048859b013e 0x16b40564089801a) (w 0x225c06b88690a72 0x13ec00985670c32 0xc3c143809f001a 0x24405a84b7001e))) (q (q (w 0x23433c80ae8027 0xc22056c6370c1e 0x9840398133048a 0xfc26d8a0880e7) (w 0x46406b886905a2 0x2be04880cf0556 0x11b404684690151 0x20c05780a70506)) (q (w 0x1cc056814f107e 0x2144067854d0c22 0x62427583b90daa 0x24425b8425117e) (w 0x1f44278047109e 0xc3c05a800f0026 0xb6c043800d050e 0x224059808f013e)))) (q (q (q (w 0x4e12282c2801f 0x98409985d10af6 0x24421282b680e7 0x1c3c2894089811e) (w 0x32402583530a16 0x12e33481310b1e 0xabc27884ef0295 0x2a60a680a70bfe)) (q (w 0xf42c781350bad 0x2864529403d80c2 0x22416380230542 0xc9c09982f9007a) (w 0x92c06b828504ce 0x27c06783930152 0x244059808f084a 0x169c2d4807d09f6))) (q (q (w 0x21c006859b0b42 0x28a011c09f001e 0xf613087170266 0x99c44b850903cd) (w 0x199400d803d0382 0x13bc06286350c82 0xabc3f3818b09d6 0x53405382ad0bfe)) (q (w 0x184025401b819e 0xd944b984bf0c1e 0x73c09385290112 0x27c06784fb0a72) (w 0xf60ef8091011e 0x213c36a80050bfd 0x77c01e807d09d6 0x2440478425019e))))))) (q (q (q (q (w 0x2022002c2ab013e 0xaf431284bf07de 0x159c2bd82f90026 0x225c2ea83270266) (w 0x27c06780d704ce 0x1402f8072807b 0x341c9801b007a 0x23c21280cf010e)) (q (w 0x5a401180910166 0x21a002c09f001e 0x2594049400f842e 0xc6c11f401b8706) (w 0x6a011c071063a 0x15b441a401b89f6 0xe0c480403d8036 0x17e2e086e48097))) (q (q (w 0xf2025c8350096 0x116200dc01b00be 0x424118403d83f2 0x3dc13083350026) (w 0x4e140827f01f6 0x4c25e810d1325 0x85c03e401383d6 0xd34518405f8b42)) (q (w 0x13ac03080f70cce 0x41c0a2850a80c3 0x119c4c9807b066a 0x11c0f58061097a) (w 0x22842ff805304ee 0x26f40de8853109e 0x17c007807d09d6 0x11341c982c1084e)))) (q (q (w 0x33c0068087000a 0x29c059808f013e 0x6bc096804a801f 0x5340b480a7055a) (w 0xd940fc845e8097 0x257c4298427016e 0x12c03e84eb0bfe 0x29c0078169029a)) (w 0x27c0068005010e 0x7c0b3011e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2089330849000458258072407478829079),(2,16980508886),(3,15705358447),(4,1024045),(5,1393944955135858698033638892159601405824819204),(6,16980508872),(7,16980508854),(8,1085478024403820697),(9,46491028225308224693070709469313580732209379074544160634720018436),(10,1058448727910678691),(12,574472489105044779997573963912),(13,1058472920455127223),(14,127008828219545),(15,2804103279580172009500),(16,3136257265096450080786),(17,9335020891778640732343),(18,7932955736791659724959),(19,71939794188740099810328746),(20,121510263562434),(21,581896806086151315062286155867),(22,118209782341785),(23,1085494518219350169),(24,72846340961487381234901150),(25,596756620066324459212292563097),(26,7158160948402228273300),(27,117111411720354),(28,13825851550),(29,120960239001751),(30,14430027866),(32,11275534473),(33,13423018121),(34,13423149193),(35,508967237944975399),(36,122060086526042),(38,1842014031989407748),(39,68726725238869),(40,72846488553457669969150128),(41,53881774465043),(42,2804202359321729925138),(43,85232664893609171287957532),(44,8892371085555194585254),(45,102815948292244),(46,13691617436),(49,71939757254667320955723861),(50,131957033582760),(51,117111008805013),(52,6107619398),(53,16108044399),(54,8892371093253722284181),(58,8486470648442867957913),(59,1824026574669053956),(60,6912598057),(62,1884262),(63,62129588314185),(64,1044962120767660190),(65,1245208),(66,13020446739),(67,16980508906),(68,117661972496415),(71,1736788),(72,1753174),(74,1638472),(75,2064508),(76,990909029768831129),(77,1071983719337238697),(78,120960574922914),(79,1966192),(80,1243008891927830546),(82,106663500783765),(83,1490998),(85,13020618931),(86,79328026326271982433802633603734702107358569422897156),(89,2072789),(92,409875398806200345),(93,14499703851815465615364),(95,8892402629997261217968),(101,7158066371160383324296),(102,1917034),(103,5),(107,1376296),(108,120960574890146),(109,968380584794800279),(111,8523364146486831243416),(113,101717040758936),(116,15772475575),(119,7859159752197719523492),(120,16913400038),(121,15704498235),(122,117654321537074),(124,824246153520554120),(127,1085478023397187737),(129,10134184023),(135,225328059175747842285173432324),(137,126456051490857),(139,1917037),(141,102814874558554),(142,13422469189),(143,14228717637),(145,873801142919979098),(146,16912957532),(147,8855477597407708258457),(148,120960172187738),(151,1917027),(155,562999986904825860),(156,126456320933970),(157,28110846098317550266187780),(158,10805797016),(159,103366643761306),(160,1035923583082487973),(163,1071986469458370723),(164,1067465274222330020),(166,12483739699),(168,71335294344894647226482858),(170,6715416575933798350996),(172,8892402629447102455981),(173,264946674236677399775751061508),(174,824256599485063327),(175,1153042464845824152),(176,15704498285),(178,122609976328282),(180,1523770),(181,968382784556253337),(185,1085495069048692899),(186,7010591510957722460310),(187,846779546229661850),(190,88521290514584),(191,122059347935322),(195,1342104577746755623),(198,999920077112557658),(199,8670811988390464225443),(200,69823066997088299727077529),(201,122060556288090),(202,100067035119783),(203,118211325837465),(204,1040449724912836771),(208,118209782292633),(210,56630956286002),(214,13893099702),(216,60480052076579),(220,8892371093251910197417),(223,1085494517682479240),(225,968374536876867742),(226,129206375243866),(232,129206240960602),(233,8523323606392395554974),(235,4888650045274046785122026651254952),(236,581901641826318762526434058398),(237,122060555370571),(238,129206509461594),(240,14832803930),(241,14832468058),(242,7932955736791659724953),(245,414381199000723527),(247,14832345178),(248,72844569826326987182211224),(251,8560118007651766681736),(252,14967038042),(253,8892375579808234807432),(255,14966972506),(256,14966579290),(257,7584178250),(259,8117477226222110130266),(260,121510330343514),(261,8892393622246505341086),(262,8634067135522416001114),(263,8707921652069246017699),(265,121510330736730),(266,1058459173606678686),(267,15772475579),(268,70730683811603943758782555),(269,873787398823305306),(270,59380809244745),(272,122060555894874),(273,68726658080845),(274,1044962122311393471),(275,1058467421688979645),(276,120959836307546),(277,927853687049044059),(278,97868414558356),(283,50033617985561),(284,15503909071),(285,1085496715363328169),(287,118210990293150),(288,968380583385440407),(289,8191345210127112691767),(292,990910129817321562),(294,120958829715546),(296,109957471723587),(297,72846304045470240361341086),(298,8191345267310241005658),(300,99740992218599386073620546),(301,596759038766626497054127767718),(303,193141617932899470609335132164),(306,117571836378654073933676548),(308,8707921660866949849258),(311,129207381909594),(312,9298230999066229366940),(313,117110270623897),(315,153825908822524701608325456734854400065540),(321,19949416089176351397003268),(325,1071984270166532259),(326,1071986469458436186),(327,8892393622245230207066),(328,118210252169369),(330,15705211080),(332,990909027553919132),(333,11275214955),(337,8892402627246200004771),(344,113262516986039),(345,127008828465301),(346,31133455826787799690412099),(356,122609372348506),(366,37783101322572609528414267),(377,15705284733),(384,8389091373),(393,112162736734356),(394,2072817),(399,12819316918),(421,127008761372871),(426,8892375605648972603550),(430,255039224581488759049782706180),(431,126457461932231),(432,127007888654485),(459,132507192090782),(460,104465886863513),(461,129206912041109),(467,4026785817),(476,56631426211919),(502,1067474619668471956),(509,117111478648988),(510,104466155413652),(523,8560221605838170955929),(529,1040435979809480854),(596,1745053),(600,1076469725167837367),(605,1085496718316462281),(624,878301993499820183),(625,8892375605648435757214),(627,68725584339003),(635,1085496718383702182),(636,58829375463459),(642,8892402629444485013660),(713,117109935120537),(722,1058472920455069883),(731,1589427),(732,117110606323865),(734,132507192058014),(737,8389361693),(739,1747438439814627332),(741,1769956437951479812),(755,1783467236833591300),(758,1823999633479925764),(763,1805985234970443780),(775,215509513912350),(783,1751936541212688388),(784,1085496718316200105),(796,1787979085415464964),(797,53882177380402),(798,213862461562910),(801,7181492262),(804,14646976032994008252434),(806,14351828127814655426578),(807,132507057873052),(812,3252501),(815,3186971),(824,15704498268),(825,3186987),(832,918837140267589786),(836,3187019),(837,72846488539946319787458718),(839,72846340961481333786484887),(845,72846340961476385917362334),(847,127558852731075),(850,8560329698827103183043),(852,846771849044107412),(859,8389533755),(860,8389492795),(862,6107619350),(866,68726389317673),(872,8892402627246200119465),(874,60480052453443),(876,6936818044912614621354),(882,14967038126),(884,14429905055),(889,30239120154649),(893,1071984270166909123),(897,15772180658),(900,64685132308770366667554967),(906,60480052191273),(912,8389304349),(1002,127008492937417),(1009,15772475570),(1013,441400597942853687),(1019,62129789820970),(1024,127008023060630),(1030,6912770084),(1033,127005875314838),(1038,8389361723),(1043,495452590436966473),(1045,71939794188723605458084010),(1046,104466222637210),(1047,122608365781166),(1056,113262516822174),(1059,1071985919501590726),(1063,7584145446),(1065,7584145478),(1073,118211393167510),(1078,1925283),(1081,8389484636),(1086,7584178244),(1091,7181492294),(1093,1851575),(1102,463922444504834121),(1103,47834258989081),(1106,50583239802953),(1107,76171108344370893684162716),(1110,56630687973455),(1111,60480052453449),(1120,15168135351),(1121,47832715681817),(1123,14832083003),(1126,3959873574),(1138,1044945627757215825),(1140,12684599404),(1142,110512261275801),(1144,7248633924),(1163,8892402629447102578844),(1173,68726054101069),(1176,122060220588185),(1185,1892515),(1190,102266125508775),(1192,8892402627248079167657),(1196,15905824827),(1207,15772082339),(1209,51682885673030),(1211,56631426146377),(1213,50583642480708),(1221,117661368910023),(1225,423388948615307290),(1230,100065961246871),(1238,842274297670394025),(1251,68725584339004),(1252,47832447107097),(1254,117658147291287),(1259,72846340749790159054356616),(1269,1085494518957334697),(1273,1062978718233223331),(1275,112162736898212),(1281,70126184003807081819349128),(1282,14765695129),(1283,1851579),(1284,64684320570944889677881480),(1285,124808261599429),(1287,101167016157291),(1291,102816686645417),(1292,11476992165),(1295,118209782268057),(1297,574474002033287802400930152614),(1305,8560329682881567023240),(1311,968380583385489559),(1316,14832804012),(1342,72846562344937562890952873),(1343,72846488553457668425375913),(1344,14295597204),(1347,8523364145386782736542),(1348,127006345191593),(1354,8892371083904719020190),(1381,13893099706),(1393,131957099831356),(1412,71939794188743397875146910),(1424,8781713157804248031390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473764 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x213c42982770025 0x4e14084270b42 0x19402088e50ba9 0x287c00981df04ce) (w 0x11c01e84270bfe 0x214c4278365035e 0x1684275802302d2 0x3c155801b00fa)) (q (w 0x21c002844d0726 0x23c04f80cf001a 0x882002c3150166 0xd940b5400d827a) (w 0x50450f400f8a02 0x123c0104013805a 0x8e0fc87d48037 0x116a023c3550245))) (q (q (w 0x2ac3f1404b83f2 0x3426f405f851a 0x1860fc8421001b 0x19608d864f051d) (w 0x6e288801b0875 0x13ec210853103ad 0x28fc2de40718b6a 0x1a940cc809b1002)) (q (w 0x116a039c5330842 0x262c103407b947e 0x2544368828b09fa 0x78400640878a66) (w 0x24e2c080ba801b 0x26e32181870aa1 0xc62051c0050b2d 0x1404b40a9800a)))) (q (q (q (w 0x2ae00280f0812f 0x492057c005114d 0x1413840b3800a 0x2d6280822a800b) (w 0x118406e820b01b5 0x9bc0c9835f03a2 0x31624080bb83f2 0x76a019c4210065)) (q (w 0x31e309854f0902 0x92064c1cd13ad 0x9bc01c4025863a 0x7e449840dd849a) (w 0x122408782e081c3 0x3ae009827281cb 0x6ac0d38a490531 0xdec59080da81db))) (q (q (w 0xf4025839706fe 0x7bc32740db8dd2 0x38406d806101e3 0x3de09d861481b7) (w 0x57c50185db015d 0x10841fd8503041e 0x187a057ca0501b2 0xe6c22240fb8502)) (q (w 0x1260f0804903a2 0xd72083c8631081 0x9e446682af017a 0x193c1168050817b) (w 0x36403380351492 0x13ec27b803103aa 0x108429886a5050a 0x73c1628058806b))))) (q (q (q (q (w 0x137c112842280b3 0x7541aa815d0076 0x108429880d909fe 0x8bc05f403b850a) (w 0x7242de819b04da 0x80415980ed07f6 0x3422284a901b2 0x1a942db859303c2)) (q (w 0xe205fc4210a62 0x1a2a084c5bd14fa 0x3bc0a482010466 0x6a4071800d06b6) (w 0x364502844307f6 0x1a942db81e10952 0x172006c4210a62 0x13da04cca490132))) (q (q (w 0x16d427d855f129a 0x32a028c05104da 0x6fc1be8109014a 0xb4401f80111466) (w 0x28a065c4210a62 0xfc0fd83ab07d2 0x1ea051c42105a2 0x27ac1458a8702ca)) (q (w 0x16d427d88470df6 0x16d402f407b8a66 0xe1c584803680bf 0x12a4374864f04a6) (w 0x3be2da84fb0472 0x12242e380fb01c9 0x129410c40e58916 0x3ee4a18443006e)))) (q (q (q (w 0x552006c0bf0019 0x1b4039802f01be 0x14c421086a50b6e 0x64c0a1891680db) (w 0x7fc16440bf82fe 0x71c0e581c281bf 0xa84054826d03e2 0x164c37484a901da)) (q (w 0x9b40f840a9850a 0x12a40e381a707f6 0x426142859301b2 0xb406a86e508b5) (w 0x9cc11a8a80821b 0x1c22087c0b10b72 0x288c0b3869b003a 0x73c54488131596))) (q (q (w 0x456142853300b2 0x2fe0ff81dd017d 0x23b4065864f0145 0x69c0c740cb8a66) (w 0x9342de80868233 0x46e0fc8192810f 0x8a406e81c50d01 0x48620f84de81bb)) (q (w 0x74018831d0731 0x19406e40318a62 0x159c038816081bb 0x37614380dc80e3) (w 0x16e411a830d0131 0x94083409984e6 0xa1c50f81e501aa 0x7845024107858e)))))) (q (q (q (q (q (w 0x111410b82f2824b 0xbe4150412b8162 0x1741088268825b 0xda04ec09d01b2) (w 0xa1c4b7802b0e06 0xc2c108813e8057 0x19603280dd03c6 0x1372030c0610491)) (q (w 0x1b9452485df0bc2 0xa2c0b9801903ea 0xdc07681c909fe 0x66299869f0952) (w 0xacc27e81230419 0x95206ec88b1286 0x93404085bd0516 0x20629981f90236))) (q (q (w 0x26b401282390071 0x1112012c287058a 0x20bc110411b86c2 0x4c61438177105a) (w 0x252099c671012d 0x25a09ac08f114a 0x89c354413b81e6 0x281454085b7088e)) (q (w 0x18209ec0b10b26 0x2c40e406183c2 0x25c06782ff0d72 0x2c25a80488017) (w 0x1840488435012a 0x2c43680d88017 0x4ec09e807d03c2 0xb14054404982d2)))) (q (q (q (w 0x6ec0d280e48153 0xfec10f80b3055a 0x534053816905fe 0x2f209fc0cf012e) (w 0x4e44bb84330862 0x1f4053816909d6 0x2a409f8095019e 0x4f4041807d0952)) (q (w 0x2a602481690276 0xb14084825101c9 0x4e413f85810902 0x12dc31d86b9103a) (w 0x12405480910856 0x5a417f807d09d6 0x90a024c0cf012e 0x5a417f881d0902))) (q (q (w 0x2ca054c097014e 0x7e405440bd8902 0xbfc0d089c70153 0x25c024808f02d2) (w 0x13ac00084528213 0xdbc456889d0982 0x77c15580ff012a 0x109409c842501ce)) (q (w 0x23c03e81090122 0x139c0b440018092 0x312084c097011e 0x36c35c881d0ace) (w 0x12408481690276 0x9fc13240c5812e 0x3d42e389730502 0x20742c0857f091e))))) (q (q (q (q (w 0x24403e84eb0d72 0x86a09cc097019e 0x4f6162816302ea 0x4f401c81cb057d) (w 0x64c11081d1139a 0x2f4162828504de 0x4ec0628139096a 0x4084808f02d2)) (q (w 0x42405440018092 0x242054c0010092 0x405380a90fd6 0x1f42758049011e) (w 0x44c06b400182d2 0x130425f860e8093 0x1b1424785cb0272 0x13ac495809100f2))) (q (q (w 0x2cc04b80cf00fa 0x43c04780a982d2 0x35c0b48049021a 0xad407240498002) (w 0xe9c0cf825f0c72 0x110c2f38349101a 0x13ac240848b0912 0x33c04b86c505fe)) (q (w 0x20c0b480610166 0x31635c80968167 0x3142b380bd0175 0x271c0b4813b01b6) (w 0x5a417f80b3011e 0x12403e800101ae 0x35c0b48113012e 0x17ac05740b38002)))) (q (q (q (w 0x280c254864f02be 0x784005826f0842 0x4ec03e80a9011e 0x12402080d702d2) (w 0x183a005c0b30002 0x122c05c85cb0772 0x2c35c881d0afe 0x12404180b30122)) (q (w 0x406b86c500f2 0x33c03e84eb02d2 0x1c0634001812e 0x7e403280cd022e) (w 0x84287400b812e 0x14c13d8721003e 0x184c2c0857f0bfe 0x68405381df09d6))) (q (q (w 0x25c0478485084e 0x1f427585930016 0x2d200fc001050e 0x544024c561035a) (w 0x28642cd80071056 0xc2c1f683130e2a 0x3ac54084a5014e 0x1f409280b1140a)) (q (w 0x2a054c0d7050e 0x2e000807d09d6 0xd9400288870199 0x117c25882a102f6) (w 0x4c02286e50202 0xb406a829100ea 0xa1c03e8107058e 0x51c007851a800b))))))) (q (q (q (q (q (q (w 0x1214309856700c6 0x1c842e5400f812e 0x24ac00784bd0c1e 0x16c404b80cf09d6) (w 0x6dc38a859b000e 0x23c0058005014e 0x35c36280790152 0x25c000807d003e)) (q (w 0xf744f9809c800b 0x12a4221864f00ba 0x109c09a400f9492 0x25c04784850027) (w 0x1ba44d6823e803f 0x844bd402d858a 0x17fc029827b0e42 0x121421386130b02))) (q (q (w 0x170c04b4021812e 0xb401080a680c7 0x7e275808f003e 0x5f452486e50241) (w 0x1ba450b89ad13ee 0x8625480ed058a 0x56a016c23b001d 0x17fc27c827d0012)) (q (w 0x153c03ac48b08ca 0x33408b80070c26 0x7c01080a7005a 0x14000807d09d6) (w 0x7e04b80cf0016 0x862e386730135 0x25c067848b0912 0x33408b80070266)))) (q (q (q (w 0xb6c03e84eb0056 0x19c28081588057 0x1c282800f02aa 0xac05387150b36) (w 0x1400082870952 0x7c06b86c50016 0x145a007c09700fa 0x962015c5b103d6)) (q (w 0x15c04686490006 0x1a2425e85ff1326 0x171c2f3860f0cbe 0x1e436280630b96) (w 0x109c242802b1256 0xe067809709d6 0x18c2e586f30c1d 0x24ac0158003036e))) (q (q (w 0x3c0478427090a 0x7c06b86c500f2 0x13ac00280830016 0x33c00082db00fa) (w 0x2407b4003812e 0x1c309854f079e 0x13ac03280cd022e 0x33c21a800100fa)) (q (w 0x4b41954005812e 0x95412e816d034e 0xcec01485f11412 0x28c03781ff080e) (w 0xcc008803f082e 0x108414382d101fe 0x1c45780950a7e 0x1403280030122))))) (q (q (q (q (w 0x31a005c07d0002 0x3e04b823d01be 0x172a008c009012d 0x25c067848d091e) (w 0x25c04780110ce2 0x44007860e8023 0x2c041889f115a 0x244047842509d6)) (q (w 0x1940668117000e 0x1f400180050002 0x3e33b809a8017 0x25c067848f0041) (w 0x35c362892b0266 0x33408b80070016 0x13ac002808f00ca 0x25c00082db00fa))) (q (q (w 0x2e44f860e800b 0x33c04180910126 0x10ac0054011812e 0x12242e580830122) (w 0x2e04b80cf0916 0x184c30b83070021 0x10ac2d885b30016 0x2e04b80090122)) (q (w 0x5405381af1391 0x25406c8119034e 0x2924041800b115e 0x244143823b0b26) (w 0xff42dc80488023 0xc2c1f681590422 0x2c45028a49094a 0x2e2cd800b050e)))) (q (q (q (w 0x30c041816f02ad 0xa0c05680990216 0x1b5428b83b9012a 0x29c2ff88270362) (w 0x35c03c800b0e2a 0xb6c275854d0022 0x33c04884b70856 0x2403b800e8017)) (q (w 0x2c0668117000e 0x416d807d09d6 0x25c0678003000a 0x22407f8324800f) (w 0x2344168111029e 0x29fc3318993020a 0x159c2bf85f701ea 0x13c17c8305060e))) (q (q (w 0xb6c275853f138e 0x227404a84210002 0x23c242813300fa 0xc0488005096e) (w 0x604b80cf000e 0x54c1db837308a9 0x24c026860f0d22 0x13c390899308ce)) (q (w 0x1b1403c892b0056 0x4cc2a6800101ae 0x12dc003808f090a 0xc04880050856) (w 0x25c067807d09d6 0x25c4638a048003 0x4ac000400382d2 0x452001c0970006)))))) (q (q (q (q (q (w 0x1600082c50372 0x1a7c02185b70031 0x4299800300e6 0x2e4618090800f) (w 0x5a400080e90275 0x12040fe8026801f 0x207416f85670b6a 0x403686b901e6)) (q (w 0x534005809705fe 0x20c0b4800f014e 0x16c02e400b8006 0x13f410982090246) (w 0x281c4a180dd0566 0x1294505400f81d2 0x4607d811b0c06 0x561c384e108b9))) (q (q (w 0x112200cc8e9012d 0x7d4271829d0676 0xe413581cd0192 0x429981e10252) (w 0x640918130803f 0x262c20281928033 0x640d382a303a6 0x16f40328117003e)) (q (w 0x3c00681e1049a 0x38c50740198002 0x33400680430032 0x4032800f00c2) (w 0x25c00582870006 0xec2408872801b 0xd402081bf019a 0x25c001800100b2)))) (q (q (q (w 0xa1c07780108033 0x64000800d0016 0x6427e80368023 0x6600588c10002) (w 0xc7403483651529 0x108a00fc00103aa 0x24400c801f0206 0x3400580010022)) (q (w 0x5426584588023 0x40368037070e 0x24200ac0110006 0x20c00a8019846e) (w 0x44053800d0006 0x38c50780cc802b 0xa1c00080070b4a 0x5c00880030016))) (q (q (w 0x29c00c8097002a 0xc041800d0022 0x884078855e8007 0x1184296899d032a) (w 0x42da84fb03f2 0x29c4618168800f 0x85418f825a8017 0x42de80651642)) (q (w 0x33408b88f0801b 0x9040cb8523001a 0xe241c380d30d1e 0x38408f803d0096) (w 0x360018001005e 0xc4008c6b902d1 0x4200ac0970002 0x5a2008c09700ca))))) (q (q (q (q (w 0x21200bc09701e6 0x660ce805503a6 0x14c27c80090035 0xe941c0837d0032) (w 0x10dc1268349069a 0x1204246848f0a16 0xc0478091084a 0x35c21080010a62)) (q (w 0x5c0998097014e 0x5400880cd025e 0x3400080cb00e2 0xa340524011812e) (w 0x3f415f864f03aa 0x764068817901f2 0x19405f80450322 0xb1c14285b50c42))) (q (q (w 0x4414a8001003a 0x10f200ac00d0006 0x179c32c80530142 0x33c053808f084a) (w 0x4cc246848f0012 0x5e04b808f025e 0x5a417f814d05bd 0x25642af4019812e)) (q (w 0x1940b4801903fa 0x5400b84fb0b6a 0x340488011023e 0x25c001800101ce) (w 0x460748000801b 0x5606681170439 0x8c04a808f0022 0x2008c0030002)))) (q (q (q (w 0xbcc040401780f6 0x5c08b80c502d2 0x1a00bc0970002 0x5400084fb0696) (w 0x8c04a8011002e 0xc000800d011e 0x7dc0f18086800f 0x73c00282c50086)) (q (w 0x16000853300b2 0x5a44ac805f0001 0x1932008c09700ca 0x144421e808b033e) (w 0x171a00bc08f0bfe 0x33c00487210446 0xaac00b8019812e 0x4ec0978117019a))) (q (q (w 0x109400280d70022 0x340038091011e 0x93402340058006 0x19c417c8481105a) (w 0xac41be81170c2a 0x141a483a50702 0x4ec0b484210a62 0xa5404b80010022)) (q (w 0x142002c0030022 0x159c08b807100ca 0x25c21080010a62 0x153c19a84528023) (w 0x9ec00c863d0c3e 0x33409785ff04fa 0x44461816900ca 0xc0478425113e)))))))) (q (q (q (q (w 0x20c00280a70182 0x33c0038091001a 0x244032800a8023 0x140088095002a) (w 0x23c0068083000e 0x12144bd40058006 0x25c001808f000a 0x45c3108071023e)) (q (w 0x1e04b80030002 0x25c001804f011d 0x4a003c007000a 0x1424281170976) (w 0x25c0008003011e 0x23c00284850c26 0x4da000c0970006 0x404886bd0182))) (q (q (w 0x29c0028003011e 0x604b80cf000e 0x40554003813e 0xc2bb8096800b) (w 0x25c35b8168800f 0x1410b800b8006 0x141588a88801b 0x4e00680cc8023)) (q (w 0x4c43e80230239 0x3c04780050006 0x25200ac0050016 0x6344e6807f024e) (w 0x184c1018481075a 0x23c409801103fe 0x140058015001e 0x25c00180130002)))) (q (q (q (w 0x4c001829b000e 0x460128004801f 0x56009829b0005 0x2c00886bd0121) (w 0x3c00a8813016e 0xfbc2e74005800a 0xc0c0268691076a 0xcdc1e78ae30602)) (q (w 0x1ac16e86130406 0xc0098001025e 0x3404b80cf000e 0x8140c1850c8017) (w 0x17b436c8677047a 0x1fdc17c830703fa 0x80c1e7800915c6 0x2c0b482870c26))) (q (q (w 0xc002806b025e 0x25c0678013000e 0x80a000c00d0002 0x29c097861300ea) (w 0x33c0098001000a 0x340038003012e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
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
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u148 := (R Z3508 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2473764 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1013,(R u71 Z1999 71),(R u121 Z2943 121)⟩,⟨(R u71 (R u70 Z344 70) 71),(R u57 Z1235 57),Z2329,Z3613⟩,⟨(R Z578 u108 108),Z1490,(R u121 Z2531 121),Z3975⟩,⟨(R u1 Z795 1),Z1778,(R u50 Z2771 50),Z4107⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u6 Z1060 6),(R u112 Z2054 112),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z442 u26 26),(R (R u90 Z1317 90) u122 122),Z2363,Z3866⟩,⟨Z622,(R (R Z1583 u96 96) u127 127),Z2626,Z4008⟩,⟨(R u50 Z858 50),Z1837,(R u63 Z2811 63),(R Z4129 u60 60)⟩⟩,⟨⟨Z188,(R u7 Z1116 7),Z2161,Z3352⟩,⟨Z484,(R Z1373 u123 123),(R u63 Z2401 63),Z3920⟩,⟨(R u70 Z667 70),(R u65 Z1679 65),Z2693,Z4033⟩,⟨Z921,Z1889,Z2845,(R Z4165 u60 60)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u32 Z1172 32),(R (R Z2222 u105 105) u123 123),Z3443⟩,⟨Z522,(R (R (R Z1451 u31 31) u61 61) u157 157),(R u112 (R Z2484 u108 108) 112),Z3946⟩,⟨(R u71 Z723 71),(R Z1744 u114 114),(R Z2750 u125 125),Z4071⟩,⟨Z952,(R u70 Z1941 70),Z2895,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1032,(R u71 Z2004 71),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u1 Z373 1),(R u121 (R u90 Z1251 90) 121),Z2337,Z3661⟩,⟨Z590,(R Z1506 u26 26),(R u50 Z2548 50),Z3986⟩,⟨(R u1 Z806 1),Z1789,Z2787,Z4111⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u70 Z1086 70),(R u57 Z2074 57),(R u112 Z3302 112)⟩,⟨(R u90 Z453 90),(R (R u90 Z1321 90) u122 122),(R u112 Z2368 112),Z3904⟩,⟨(R Z630 u69 69),(R (R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64) u160 160),(R Z2644 u123 123),Z4012⟩,⟨(R u90 Z876 90),(R Z1850 u108 108),(R u63 Z2815 63),Z4136⟩⟩,⟨⟨(R u6 Z261 6),(R u71 Z1142 71),(R (R Z2168 u105 105) u122 122),Z3376⟩,⟨Z495,(R u90 Z1405 90),(R u112 Z2413 112),Z3928⟩,⟨(R u70 Z676 70),Z1693,(R Z2697 u114 114),Z4038⟩,⟨Z928,(R Z1901 u69 69),(R Z2857 u127 127),Z928⟩⟩,⟨⟨(R u71 Z309 71),Z1193,(R (R Z2299 u61 61) u173 173),Z3489⟩,⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z1460,Z2488,Z3956⟩,⟨(R u71 Z730 71),Z1749,(R u50 Z2754 50),Z4075⟩,⟨Z981,(R u70 Z1950 70),Z2902,Z981⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1039,Z2023,Z3158⟩,⟨(R u65 Z399 65),(R u121 Z1258 121),(R Z2351 u48 48),Z3670⟩,⟨(R Z601 u5 5),Z1516,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3994⟩,⟨(R u65 Z824 65),Z1798,(R Z2800 u114 114),Z4118⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u70 Z1095 70),(R u57 Z2081 57),Z3317⟩,⟨(R u90 Z463 90),(R (R (R (R Z1347 u28 28) u31 31) u59 59) u155 155),Z2374,Z3910⟩,⟨(R u6 Z644 6),(R u1 Z1644 1),Z2679,Z4020⟩,⟨Z902,Z1863,(R u63 Z2823 63),Z4154⟩⟩,⟨⟨(R u70 Z273 70),(R u71 Z1150 71),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3384⟩,⟨Z506,(R u90 Z1415 90),(R Z2434 u127 127),Z3932⟩,⟨(R u7 Z691 7),(R u50 Z1707 50),(R (R Z2722 u61 61) u181 181),Z4044⟩,⟨Z935,(R u6 Z1918 6),(R (R (R Z2881 u52 52) u64 64) u184 184),Z935⟩⟩,⟨⟨(R u71 Z313 71),(R Z1213 u96 96),Z2306,Z3505⟩,⟨Z556,(R Z1477 u125 125),(R u57 (R u50 Z2497 50) 57),Z3967⟩,⟨(R u32 Z751 32),Z1758,(R u50 Z2759 50),Z4081⟩,⟨Z998,(R u7 Z1965 7),Z2908,Z998⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1048,Z2043,Z3198⟩,⟨(R Z417 u105 105),(R u90 Z1298 90),(R u112 Z2359 112),Z3746⟩,⟨Z613,(R Z1531 u96 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4004⟩,⟨(R u65 Z834 65),(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2805 u114 114),Z4123⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u70 Z1103 70),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3321⟩,⟨Z477,Z1365,Z2395,Z3916⟩,⟨(R u6 Z651 6),(R Z1661 u161 161),Z2683,Z4027⟩,⟨Z911,(R Z1876 u5 5),Z2836,(R Z4159 u60 60)⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1156 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3415⟩,⟨Z513,(R Z1426 u96 96),(R u112 Z2471 112),Z3936⟩,⟨(R u71 Z714 71),Z1724,Z2739,Z4065⟩,⟨Z945,(R u6 Z1924 6),Z2886,Z945⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z1229 57),(R (R Z2325 u105 105) u125 125),Z3553⟩,⟨Z574,Z1481,(R u57 Z2506 57),Z3971⟩,⟨(R u112 Z772 112),Z1773,(R u50 Z2765 50),(R Z4087 u60 60)⟩,⟨Z1002,(R u71 Z1988 71),(R u57 Z2926 57),Z1002⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1022,(R u71 Z2000 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1237 u26 26),Z2334,Z3642⟩,⟨(R Z579 u108 108),Z1491,(R u121 Z2532 121),Z3976⟩,⟨(R u1 Z798 1),Z1780,Z2781,Z4108⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u6 Z1069 6),Z2060,(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z446 u26 26),(R (R u90 Z1318 90) u122 122),Z2365,Z3868⟩,⟨Z625,(R (R Z1584 u96 96) u127 127),Z2630,(R Z4009 u60 60)⟩,⟨(R Z866 u26 26),Z1841,Z2812,Z4130⟩⟩,⟨⟨Z189,(R u7 Z1122 7),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3372⟩,⟨Z487,(R Z1374 u123 123),(R u112 Z2409 112),Z3921⟩,⟨(R u70 Z668 70),(R u65 Z1682 65),(R Z2694 u114 114),Z4034⟩,⟨Z924,Z1892,(R Z2853 u127 127),Z924⟩⟩,⟨⟨(R u71 Z301 71),(R u32 Z1174 32),Z2276,Z3446⟩,⟨Z525,(R (R (R Z1452 u31 31) u61 61) u157 157),(R u112 Z2485 112),Z3950⟩,⟨(R u71 Z726 71),(R Z1745 u114 114),(R Z2751 u125 125),Z4072⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R u70 Z1944 70),Z2896,(R (R (R Z975 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1034,Z2005,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u1 Z376 1),(R u121 (R u90 Z1252 90) 121),Z2339,Z3663⟩,⟨Z593,(R u90 Z1512 90),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3987⟩,⟨(R u1 Z808 1),Z1794,Z2788,Z4113⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u70 Z1089 70),(R u57 Z2076 57),(R u112 Z3304 112)⟩,⟨(R u90 Z457 90),Z1322,(R u112 Z2369 112),Z3905⟩,⟨Z633,(R (R (R u32 (R Z1611 u31 31) 32) u64 64) u160 160),(R Z2645 u123 123),Z4015⟩,⟨(R u90 Z882 90),(R Z1851 u108 108),(R u63 Z2817 63),(R Z4137 u60 60)⟩⟩,⟨⟨(R u6 Z263 6),(R u71 Z1144 71),(R (R Z2169 u108 108) u122 122),Z3378⟩,⟨Z501,Z1409,(R u112 Z2415 112),Z3929⟩,⟨(R u70 Z677 70),(R u50 Z1696 50),(R Z2699 u114 114),Z4039⟩,⟨Z929,(R Z1902 u69 69),(R Z2858 u127 127),Z929⟩⟩,⟨⟨(R u71 Z310 71),Z1196,(R (R Z2301 u61 61) u173 173),Z3495⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z1466,(R u57 (R u50 Z2490 50) 57),Z3958⟩,⟨(R u71 Z732 71),Z1751,Z2755,Z4078⟩,⟨Z986,(R u70 Z1951 70),Z2903,Z986⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1041,(R Z2033 u48 48),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u65 Z405 65),(R u121 Z1260 121),(R u112 Z2356 112),Z3689⟩,⟨Z607,Z1517,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3996⟩,⟨(R u65 Z828 65),Z1799,(R Z2801 u114 114),Z4119⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u70 Z1097 70),(R u57 Z2083 57),Z3318⟩,⟨(R u90 Z466 90),Z1353,Z2380,Z3911⟩,⟨(R u6 Z647 6),(R u1 Z1647 1),Z2680,Z4021⟩,⟨Z903,Z1869,(R u63 Z2824 63),(R Z4155 u60 60)⟩⟩,⟨⟨(R u70 Z274 70),(R u71 Z1152 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3385⟩,⟨Z507,(R u90 Z1416 90),(R u112 Z2463 112),(R Z3933 u60 60)⟩,⟨(R u7 Z697 7),(R u50 Z1710 50),Z2729,(R Z4045 u60 60)⟩,⟨Z937,(R u6 Z1920 6),(R (R Z2883 u64 64) u184 184),Z937⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1214 u96 96),Z2311,Z3517⟩,⟨Z559,(R Z1478 u125 125),(R u57 Z2499 57),Z3968⟩,⟨(R Z761 u48 48),Z1760,Z2761,Z4084⟩,⟨Z999,(R u7 Z1968 7),Z2909,Z999⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1051 u69 69),(R u112 Z2045 112),Z3199⟩,⟨Z421,(R u90 Z1307 90),Z2360,Z3756⟩,⟨Z616,Z1571,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4005⟩,⟨Z840,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2806,Z4126⟩⟩,⟨⟨Z161,Z1105,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3323⟩,⟨Z478,(R Z1370 u123 123),(R u63 Z2396 63),Z3917⟩,⟨(R u6 Z653 6),(R u65 Z1670 65),Z2690,Z4028⟩,⟨Z913,Z1880,Z2838,Z4160⟩⟩,⟨⟨(R u70 Z279 70),Z1158,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3417⟩,⟨Z516,Z1428,(R u112 Z2477 112),Z3942⟩,⟨(R u71 Z717 71),Z1730,Z2745,Z4066⟩,⟨Z947,(R u6 Z1925 6),Z2890,Z947⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z1231 57),(R Z2326 u125 125),Z3557⟩,⟨(R Z575 u108 108),(R u32 Z1483 32),(R u121 Z2525 121),Z3972⟩,⟨(R u112 Z778 112),Z1774,(R u50 Z2766 50),Z4088⟩,⟨Z1003,(R u71 Z1991 71),(R u57 Z2927 57),Z1003⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1025 u5 5),(R u71 Z2002 71),Z3096⟩,⟨Z368,(R u121 (R u90 Z1246 90) 121),Z2335,Z3644⟩,⟨Z580,(R u32 Z1496 32),(R Z2537 u114 114),Z3980⟩,⟨(R u1 Z800 1),Z1783,Z2782,Z4109⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u6 Z1074 6),(R u57 Z2067 57),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u90 Z450 90),(R (R u90 Z1319 90) u122 122),(R u112 Z2366 112),Z3902⟩,⟨(R Z627 u69 69),(R (R Z1585 u96 96) u127 127),(R Z2641 u123 123),(R Z4010 u60 60)⟩,⟨Z872,(R Z1846 u108 108),Z2813,Z4134⟩⟩,⟨⟨Z190,(R u7 Z1129 7),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3373⟩,⟨Z490,(R u90 Z1403 90),(R u112 Z2410 112),Z3922⟩,⟨(R u70 Z673 70),(R u65 Z1685 65),(R Z2695 u114 114),Z4036⟩,⟨Z925,Z1895,(R Z2854 u127 127),Z925⟩⟩,⟨⟨(R u71 Z303 71),(R u32 Z1178 32),Z2281,Z3470⟩,⟨Z526,Z1456,(R u112 (R Z2486 u108 108) 112),Z3951⟩,⟨(R u71 Z727 71),Z1746,(R Z2752 u125 125),Z4073⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),(R u70 Z1947 70),Z2897,(R (R (R Z976 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1035,Z2011,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u1 Z385 1),(R u121 Z1255 121),Z2346,Z3665⟩,⟨Z596,(R u90 Z1513 90),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3988⟩,⟨(R u1 Z811 1),Z1795,Z2793,Z4114⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u70 Z1091 70),(R u57 Z2078 57),(R u112 Z3307 112)⟩,⟨(R u90 Z459 90),(R (R (R (R Z1344 u28 28) u31 31) u59 59) u155 155),(R u112 Z2371 112),Z3906⟩,⟨(R u6 Z638 6),(R (R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64) u160 160),(R Z2646 u123 123),Z4017⟩,⟨(R Z894 u114 114),Z1852,(R u63 Z2820 63),Z4138⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u71 Z1146 71),Z2170,Z3380⟩,⟨Z503,Z1410,Z2419,Z3930⟩,⟨(R u70 Z679 70),(R u50 Z1701 50),Z2700,Z4042⟩,⟨Z931,(R u6 Z1909 6),Z2859,Z931⟩⟩,⟨⟨(R u71 Z311 71),Z1202,(R (R Z2302 u61 61) u173 173),Z3496⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z1468,(R u57 (R u50 Z2493 50) 57),Z3960⟩,⟨Z739,Z1752,Z2757,Z4079⟩,⟨Z993,Z1952,Z2906,Z993⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1043,(R Z2035 u48 48),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u65 Z408 65),(R u121 Z1261 121),(R u112 Z2357 112),Z3690⟩,⟨Z610,(R u90 Z1525 90),Z2594,Z3998⟩,⟨(R u65 Z830 65),(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2802 u114 114),(R Z4120 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u70 Z1100 70),Z2117,Z3319⟩,⟨Z469,Z1354,Z2382,Z3912⟩,⟨(R u6 Z648 6),(R u1 Z1653 1),Z2681,Z4023⟩,⟨Z905,(R Z1874 u5 5),Z2833,Z4156⟩⟩,⟨⟨(R u70 Z275 70),(R u71 Z1153 71),(R (R Z2196 u59 59) u171 171),Z3386⟩,⟨Z510,(R u90 Z1417 90),(R u112 Z2464 112),(R Z3934 u60 60)⟩,⟨(R u7 Z701 7),Z1720,Z2736,Z4046⟩,⟨Z939,(R u6 Z1921 6),(R (R (R Z2884 u52 52) u64 64) u184 184),Z939⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1215 u96 96),Z2317,Z3521⟩,⟨Z565,(R Z1479 u125 125),(R u57 Z2502 57),Z3969⟩,⟨Z766,Z1763,Z2762,Z4085⟩,⟨Z1000,(R u7 Z1971 7),Z2910,Z1000⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1053 u69 69),(R u112 Z2048 112),Z3200⟩,⟨Z425,(R u90 Z1309 90),Z2361,Z3823⟩,⟨Z618,Z1572,Z2623,Z4006⟩,⟨Z845,Z1828,Z2807,Z4127⟩⟩,⟨⟨Z163,Z1110,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3325⟩,⟨Z480,(R Z1371 u123 123),(R u63 Z2398 63),Z3918⟩,⟨(R u70 Z661 70),(R u65 Z1673 65),Z2691,(R Z4029 u60 60)⟩,⟨Z916,Z1883,Z2839,(R Z4162 u60 60)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1163,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3427⟩,⟨Z519,Z1433,(R u112 (R Z2482 u108 108) 112),Z3944⟩,⟨(R u71 Z720 71),(R Z1742 u114 114),(R Z2747 u125 125),Z4067⟩,⟨Z948,(R u70 Z1938 70),Z2891,Z948⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z1232 57),(R (R Z2327 u105 105) u125 125),Z3559⟩,⟨(R Z576 u108 108),(R u32 Z1484 32),(R u121 Z2528 121),(R Z3973 u60 60)⟩,⟨(R Z786 u96 96),Z1775,Z2767,Z4102⟩,⟨Z1004,(R u71 Z1993 71),(R u57 Z2928 57),Z1004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1027 u5 5),(R u71 Z2003 71),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u1 Z370 1),(R u121 (R u90 Z1249 90) 121),Z2336,Z3651⟩,⟨Z584,(R u32 Z1497 32),(R u50 Z2547 50),Z3982⟩,⟨(R u1 Z804 1),Z1786,Z2783,(R Z4110 u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u6 Z1077 6),(R u57 Z2070 57),Z3301⟩,⟨Z451,(R (R u90 Z1320 90) u122 122),(R u112 Z2367 112),Z3903⟩,⟨(R Z628 u69 69),(R (R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64) u160 160),(R Z2642 u123 123),Z4011⟩,⟨(R u90 Z873 90),(R Z1847 u108 108),(R u63 Z2814 63),Z4135⟩⟩,⟨⟨(R u6 Z259 6),(R u71 Z1139 71),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3375⟩,⟨Z493,(R u90 Z1404 90),(R u112 Z2412 112),Z3927⟩,⟨(R u70 Z674 70),(R Z1687 u105 105),(R Z2696 u114 114),Z4037⟩,⟨Z926,(R Z1900 u69 69),(R Z2856 u127 127),Z926⟩⟩,⟨⟨(R u71 Z308 71),(R u32 Z1181 32),(R (R Z2297 u61 61) u173 173),Z3488⟩,⟨Z527,Z1457,(R u112 (R Z2487 u108 108) 112),Z3952⟩,⟨(R u71 Z729 71),Z1748,Z2753,(R Z4074 u60 60)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R u70 Z1949 70),Z2898,(R (R (R Z977 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1037,Z2017,(R (R Z3103 u108 108) u123 123)⟩,⟨(R u65 Z396 65),(R u121 Z1257 121),Z2348,Z3668⟩,⟨Z599,(R u90 Z1514 90),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3992⟩,⟨(R u65 Z821 65),Z1797,Z2794,Z4117⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u70 Z1093 70),(R u57 Z2080 57),(R (R Z3312 u96 96) u127 127)⟩,⟨Z460,(R (R (R (R Z1345 u28 28) u31 31) u59 59) u155 155),Z2372,Z3909⟩,⟨(R u6 Z642 6),(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2678,Z4018⟩,⟨Z898,Z1860,(R u63 Z2821 63),Z4153⟩⟩,⟨⟨(R u70 Z271 70),(R u71 Z1148 71),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3382⟩,⟨Z504,Z1411,Z2421,Z3931⟩,⟨Z686,(R u50 Z1705 50),(R (R Z2721 u61 61) u181 181),Z4043⟩,⟨Z933,(R u6 Z1914 6),(R (R (R Z2880 u52 52) u64 64) u184 184),Z933⟩⟩,⟨⟨(R u71 Z312 71),(R Z1210 u96 96),Z2304,Z3501⟩,⟨Z554,(R Z1476 u125 125),(R u57 (R u50 Z2496 50) 57),Z3962⟩,⟨(R u32 Z745 32),Z1754,(R u50 Z2758 50),Z4080⟩,⟨Z994,(R u7 Z1962 7),Z2907,Z994⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1045,(R u112 Z2042 112),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u65 Z411 65),(R u90 Z1296 90),(R u112 Z2358 112),Z3696⟩,⟨Z612,(R u90 Z1526 90),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4003⟩,⟨(R u65 Z832 65),(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2804 u114 114),Z4121⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u70 Z1102 70),Z2135,Z3320⟩,⟨Z474,Z1360,(R u63 Z2394 63),Z3915⟩,⟨(R u6 Z650 6),(R u1 Z1658 1),Z2682,Z4026⟩,⟨Z907,(R Z1875 u5 5),Z2835,Z4158⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1155 71),Z2214,Z3390⟩,⟨Z512,Z1421,(R u112 Z2469 112),Z3935⟩,⟨(R (R Z709 u31 31) u143 143),Z1721,Z2738,Z4063⟩,⟨Z942,(R u6 Z1923 6),(R (R (R Z2885 u52 52) u64 64) u184 184),Z942⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1216,(R (R Z2323 u105 105) u125 125),Z3524⟩,⟨Z570,(R Z1480 u125 125),(R u57 Z2503 57),Z3970⟩,⟨(R u112 Z769 112),Z1768,(R u50 Z2764 50),Z4086⟩,⟨Z1001,(R u7 Z1976 7),Z2911,Z1001⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1057,(R u112 Z2051 112),(R (R Z3205 u122 122) u125 125)⟩,⟨Z434,(R u90 Z1312 90),Z2362,Z3854⟩,⟨Z619,(R (R Z1582 u96 96) u127 127),Z2624,Z4007⟩,⟨(R u50 Z849 50),Z1832,(R u63 Z2808 63),Z4128⟩⟩,⟨⟨Z187,(R u7 Z1113 7),(R (R Z2142 u58 58) u170 170),Z3328⟩,⟨Z481,(R Z1372 u123 123),(R u63 Z2399 63),Z3919⟩,⟨(R u70 Z664 70),(R u65 Z1676 65),Z2692,Z4030⟩,⟨Z919,Z1886,Z2844,Z4163⟩⟩,⟨⟨(R u7 Z297 7),(R u32 Z1168 32),(R (R Z2221 u108 108) u123 123),Z3441⟩,⟨Z521,(R (R (R Z1450 u31 31) u61 61) u157 157),(R u112 (R Z2483 u108 108) 112),Z3945⟩,⟨(R u71 Z721 71),(R Z1743 u114 114),(R Z2748 u125 125),Z4068⟩,⟨Z951,(R u70 Z1940 70),Z2894,Z951⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z1234 57),(R (R Z2328 u105 105) u125 125),Z3602⟩,⟨(R Z577 u108 108),(R u32 Z1485 32),(R u121 Z2529 121),(R Z3974 u60 60)⟩,⟨Z792,Z1777,(R u50 Z2770 50),Z4104⟩,⟨Z1006,(R u71 Z1997 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z1006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
