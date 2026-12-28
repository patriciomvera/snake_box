import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2451806 : Store4 := (node (node (node (node (node (lf 286739) (lf 8120639529) (lf 69825364451407) (lf 3195205)) (node (lf 10330428900450345598984) (lf 5033746499) (lf 7315742797) (lf 3424633)) (node (lf 10805821596) (lf 7315497035) (lf 141303419363561) (lf 131955623329876)) (node (lf 1053937981860438178) (lf 120960776315028) (lf 3187075) (lf 1053937981860438178))) (node (node (lf 147339658756124) (lf 104466222637226) (lf 193520355377184) (lf 3342673)) (node (lf 120407060603027) (lf 56630687948871) (lf 139104396091565) (lf 3408255)) (node (lf 3020234789) (lf 5436465227) (lf 25233924152) (lf 128658296356966)) (node (lf 12684992677) (lf 136903762043093) (lf 3227913) (lf 12684992677))) (node (node (lf 3422740499) (lf 139100906021037) (lf 196819964190758) (lf 3408225)) (node (lf 10537361557) (lf 15638143175) (lf 69826438324303) (lf 1376296)) (node (lf 26940786663461) (lf 16040714443) (lf 208915598770236) (lf 26940786663461)) (node (lf 11745452199) (lf 122610379350171) (lf 3227925) (lf 11745452199))) (node (node (lf 14295441557) (lf 1144019321196232862) (lf 1630363545496281162) (lf 3195245)) (node (lf 6375858207) (lf 58829979639883) (lf 140203773452463) (lf 1966192)) (node (lf 8560118009301034123400) (lf 5704933395) (lf 141304358887647) (lf 8560118009301034123400)) (node (lf 131953275027628) (lf 995415378645057692) (lf 3309863) (lf 131953275027628)))) (node (node (node (lf 1335443) (lf 16711622825) (lf 140202699612375) (lf 3162439)) (node (lf 119309428007061) (lf 1614019) (lf 7584194605) (lf 3539321)) (node (lf 2617548835) (lf 14027432139) (lf 141303419314385) (lf 119861129461846)) (node (lf 3288703013) (lf 1761367) (lf 3260675) (lf 3288703013))) (node (node (lf 13691617436) (lf 104466155389082) (lf 1892547) (lf 3473749)) (node (lf 120409073901723) (lf 15503777987) (lf 1135039063399170220) (lf 3539327)) (node (lf 11611218085) (lf 5302214727) (lf 141303956185305) (lf 139653412798566)) (node (lf 1433647) (lf 136903762043033) (lf 3195149) (lf 1433647))) (node (node (lf 10403111059) (lf 1135011022429847708) (lf 1071984270166769830) (lf 3539297)) (node (lf 12684894365) (lf 14027366537) (lf 110620845065368920025317422) (lf 119858042454056)) (node (lf 10920724719606218145800) (lf 8781650092566125297862) (lf 141304224522429) (lf 10920724719606218145800)) (node (lf 16040583343) (lf 122060556427418) (lf 3490073) (lf 16040583343))) (node (node (lf 47830836387863) (lf 4228358177) (lf 1630363545428901930) (lf 3408241)) (node (lf 14966595743) (lf 120410416455883) (lf 9372026984762365821102) (lf 116560715481146)) (node (lf 58827831877675) (lf 6107586627) (lf 140754603065534) (lf 58827831877675)) (node (lf 3959840787) (lf 1826911) (lf 3178801) (lf 3959840787)))) (node (node (node (lf 1122313) (lf 1531963) (lf 140202699579599) (lf 3162443)) (node (lf 7969822186296669536392) (lf 5704818755) (lf 8389500973) (lf 3391869)) (node (lf 3422871587) (lf 14027432133) (lf 8892402629997261095088) (lf 136353804124246)) (node (lf 7315365933) (lf 122610110881991) (lf 3416479) (lf 7315365933))) (node (node (lf 1695903) (lf 8389107771) (lf 128658297077922) (lf 3424599)) (node (lf 981886983818403986) (lf 118211393151171) (lf 62129856929871) (lf 116558433779736)) (node (lf 56628003282983) (lf 7449731143) (lf 140754200363224) (lf 139653681234026)) (node (lf 7449485359) (lf 16711884953) (lf 3326221) (lf 7449485359))) (node (node (lf 46731190509587) (lf 8523341883) (lf 136904835915945) (lf 3457381)) (node (lf 14832607389) (lf 1044953874766020804) (lf 140203907735783) (lf 138549740404776)) (node (lf 101716705222821) (lf 1513271052884099148) (lf 139104060407996) (lf 101716705222821)) (node (lf 7583703087) (lf 121510733455565) (lf 3277083) (lf 7583703087))) (node (node (lf 118207768879251) (lf 1441185969646010416) (lf 130307900137643) (lf 3506545)) (node (lf 12819095703) (lf 120410416439491) (lf 62129856946257) (lf 131953878499386)) (node (lf 102816082665643) (lf 186922681647124) (lf 141304359002353) (lf 102816082665643)) (node (lf 12684927125) (lf 6376087583) (lf 3391803) (lf 12684927125)))) (node (node (node (lf 11275534473) (lf 11584834534455804051482) (lf 1144036915261587614) (lf 3342667)) (node (lf 50031738724379) (lf 14295867589) (lf 132507057873069) (lf 3506557)) (node (lf 1368227) (lf 15906480325) (lf 679987) (lf 131956025983066)) (node (lf 15906218155) (lf 118761685827734) (lf 3547567) (lf 15906218155))) (node (node (lf 1543675923) (lf 8389107741) (lf 23891312676) (lf 3440987)) (node (lf 2214830101) (lf 14027382981) (lf 62129856897071) (lf 131951596797976)) (node (lf 127005338443943) (lf 14966989007) (lf 2072701) (lf 138555109113976)) (node (lf 7449600047) (lf 1558297154224275482) (lf 3260687) (lf 7449600047))) (node (node (lf 117108257235091) (lf 140200551866527) (lf 16175145129) (lf 3457383)) (node (lf 4228128799) (lf 1044953874766020744) (lf 140203773485287) (lf 1753174)) (node (lf 128105521160329) (lf 131955422773452) (lf 210015244632126) (lf 128105521160329)) (node (lf 97318524526761) (lf 139103053766813) (lf 3309861) (lf 97318524526761))) (node (node (lf 117657945956498) (lf 1441184869865881632) (lf 1941613) (lf 3424627)) (node (lf 2214846489) (lf 1053955576194228418) (lf 1657386792662171696) (lf 117661971955796)) (node (lf 102816082649251) (lf 121510599237781) (lf 141304291885296) (lf 102816082649251)) (node (lf 12617810068) (lf 8523604047) (lf 3473729) (lf 12617810068))))) (node (node (node (node (lf 548883) (lf 8120639513) (lf 69825364451359) (lf 3227973)) (node (lf 10330428900450345582600) (lf 5570617411) (lf 7315742765) (lf 3449251)) (node (lf 10805821592) (lf 5436448837) (lf 141303419363537) (lf 136353669906516)) (node (lf 1417261) (lf 118761551593620) (lf 3195139) (lf 1417261))) (node (node (lf 1417373) (lf 104466222637210) (lf 193520355377184) (lf 3375445)) (node (lf 120409073885339) (lf 1468220762757849154) (lf 1135039063399416012) (lf 3441023)) (node (lf 1315075283132653602) (lf 5436465223) (lf 25233924152) (lf 131956831289446)) (node (lf 15906218149) (lf 119311441764505) (lf 3293449) (lf 15906218149))) (node (node (lf 3422773267) (lf 139100906021021) (lf 1612349146650951718) (lf 3440993)) (node (lf 12684861595) (lf 14564253833) (lf 69826438324271) (lf 102265856147496)) (node (lf 31338833174565) (lf 14966972615) (lf 208915598770236) (lf 31338833174565)) (node (lf 12819226795) (lf 121510733373595) (lf 3277077) (lf 12819226795))) (node (node (lf 14295474325) (lf 139650795946142) (lf 1630363545496281130) (lf 3285391)) (node (lf 10805829787) (lf 58829979607107) (lf 9372026984762366017742) (lf 2031736)) (node (lf 8560118009301034107016) (lf 6107619411) (lf 141304358756543) (lf 8560118009301034107016)) (node (lf 131953275027624) (lf 1135028616763703452) (lf 3457321) (lf 131953275027624)))) (node (node (node (lf 1597587) (lf 16711622809) (lf 122610245099679) (lf 3211591)) (node (lf 6789122479188201341064) (lf 13624729795) (lf 68727060930637) (lf 3187075)) (node (lf 2885984291) (lf 13758980293) (lf 141303419314353) (lf 126458199326806)) (node (lf 4094042157) (lf 52232641470535) (lf 3293443) (lf 4094042157))) (node (node (lf 647199) (lf 1548349) (lf 1892515) (lf 3490133)) (node (lf 120409073868947) (lf 14430101703) (lf 1957999) (lf 92369177608216)) (node (lf 94569275629730) (lf 6375989323) (lf 141303956185273) (lf 131957099724906)) (node (lf 3288719403) (lf 16711885013) (lf 3244301) (lf 3288719403))) (node (node (lf 84672462880915) (lf 1564735) (lf 136905372803303) (lf 3375461)) (node (lf 14832378013) (lf 15638143173) (lf 140203907735787) (lf 126455112319016)) (node (lf 10920724719606218129416) (lf 1712209) (lf 140754468831452) (lf 10920724719606218129416)) (node (lf 8781505959783715651750) (lf 999920078253801626) (lf 3162395) (lf 8781505959783715651750))) (node (node (lf 47830836371475) (lf 4228325409) (lf 131407546245323) (lf 3441009)) (node (lf 10671579287) (lf 129206509478091) (lf 9372026984762097385646) (lf 117660227125306)) (node (lf 58827831861283) (lf 6107586579) (lf 140754602934462) (lf 58827831861283)) (node (lf 1378133375235407890) (lf 6376087639) (lf 3309873) (lf 1378133375235407890)))) (node (node (node (lf 17716936713) (lf 34638710399003) (lf 140202699579551) (lf 3195211)) (node (lf 7969822190145161576584) (lf 5704884293) (lf 110016824881924623630434348) (lf 3416479)) (node (lf 3422904355) (lf 14832771277) (lf 9445818464107209818288) (lf 138552827412566)) (node (lf 11879686315) (lf 122609976533143) (lf 3449251) (lf 11879686315))) (node (node (lf 1695919) (lf 68723570860077) (lf 7315431461) (lf 3473751)) (node (lf 2214830107) (lf 127008023044291) (lf 62129856929839) (lf 117657945423896)) (node (lf 56628003266595) (lf 7449862223) (lf 140754200363192) (lf 136355548954736)) (node (lf 3154468903) (lf 1117012018962530456) (lf 3162383) (lf 3154468903))) (node (node (lf 46731190542357) (lf 8523341871) (lf 15638257833) (lf 3359079)) (node (lf 8117414157133615939732) (lf 972891882010476680) (lf 132507192058031) (lf 139649252048936)) (node (lf 97318121808009) (lf 132505178595533) (lf 2089087) (lf 97318121808009)) (node (lf 7583703085) (lf 139103053766869) (lf 3490077) (lf 7583703085))) (node (node (lf 118208171548823) (lf 1441185969646010400) (lf 16040943819) (lf 3539313)) (node (lf 14966579351) (lf 129207314800843) (lf 62129856716849) (lf 136351925076026)) (node (lf 129204361732267) (lf 1531270608053633044) (lf 141304358969585) (lf 129204361732267)) (node (lf 12617973924) (lf 6376054863) (lf 3350935) (lf 12617973924)))) (node (node (node (lf 368669) (lf 105016045559979) (lf 6376005665) (lf 3178833)) (node (lf 50031738707987) (lf 116561924366530) (lf 139104127639757) (lf 3539325)) (node (lf 1400995) (lf 15906611405) (lf 24830951474) (lf 136354072559706)) (node (lf 11879686309) (lf 999917878962077846) (lf 3383707) (lf 11879686309))) (node (node (lf 1812111379) (lf 12685107373) (lf 195720318058532) (lf 3490139)) (node (lf 4093911069) (lf 14564253893) (lf 69826572574799) (lf 136349643374616)) (node (lf 95668787273890) (lf 16040730831) (lf 25502392428) (lf 139654620758136)) (node (lf 11879702699) (lf 1558297154224209946) (lf 3293455) (lf 11879702699))) (node (node (lf 10537312403) (lf 105015844126878) (lf 16712016041) (lf 3359083)) (node (lf 6375612447) (lf 1044953874766004360) (lf 140203773485263) (lf 1785946)) (node (lf 6789194545579406164104) (lf 5839167571) (lf 210015244501054) (lf 6789194545579406164104)) (node (lf 132503030849709) (lf 139103053717709) (lf 3326245) (lf 132503030849709))) (node (node (lf 117658348617879) (lf 1597507) (lf 7584194667) (lf 3252619)) (node (lf 270367) (lf 1679437) (lf 1657386792661942320) (lf 119860995244116)) (node (lf 129205167055019) (lf 121510330671253) (lf 141304291852528) (lf 129205167055019)) (node (lf 103366442385556) (lf 8523603999) (lf 3506497) (lf 103366442385556))))) (node (node (node (node (lf 548899) (lf 66524279021593) (lf 69825364418639) (lf 3293509)) (node (lf 101715094462601) (lf 13356277955) (lf 8389533805) (lf 3473785)) (node (lf 10805805208) (lf 7315529805) (lf 141303419347177) (lf 138552693194836)) (node (lf 3288703019) (lf 120960574849172) (lf 3219847) (lf 3288703019))) (node (node (lf 1679517) (lf 855787295844155546) (lf 23622975520) (lf 3391829)) (node (lf 102815008776339) (lf 1468229558850871362) (lf 1135039063399415980) (lf 3473791)) (node (lf 11342749859) (lf 6376005711) (lf 25233924152) (lf 136354877866086)) (node (lf 15906349229) (lf 16711885015) (lf 3326217) (lf 15906349229))) (node (node (lf 10134659219) (lf 16980091053) (lf 196819494158374) (lf 3490145)) (node (lf 14832345243) (lf 14564335813) (lf 69826438291535) (lf 116559507521576)) (node (lf 26940786647049) (lf 16040714439) (lf 208915598770236) (lf 26940786647049)) (node (lf 16040452267) (lf 122610245001371) (lf 3326229) (lf 16040452267))) (node (node (lf 954848893111279762) (lf 4228358201) (lf 13355938164705535279146) (lf 3309935)) (node (lf 10805829783) (lf 12175256455500821782594) (lf 9372026984762366017710) (lf 2064508)) (node (lf 1400875) (lf 5839151171) (lf 140203773386943) (lf 1400875)) (node (lf 131953275011240) (lf 1135028616763637916) (lf 3195179) (lf 131953275011240)))) (node (node (node (lf 1597603) (lf 136901614182553) (lf 140202699612367) (lf 3227975)) (node (lf 7969714099905612644488) (lf 1630403) (lf 68727060930605) (lf 3219847)) (node (lf 3422855203) (lf 14832738507) (lf 9445818464107210014928) (lf 128657222615126)) (node (lf 7315267629) (lf 1540282755446358086) (lf 3326211) (lf 7315267629))) (node (node (lf 148439304618014) (lf 4094124077) (lf 1925315) (lf 3359063)) (node (lf 837756402579759250) (lf 15503843527) (lf 62129856929895) (lf 1245208)) (node (lf 1368103) (lf 7449731147) (lf 141303956054201) (lf 136355146301546)) (node (lf 3288719399) (lf 14564368537) (lf 3260685) (lf 3288719399))) (node (node (lf 1220629) (lf 4228341807) (lf 16175145191) (lf 3391845)) (node (lf 12684861589) (lf 15637979273) (lf 132507192090831) (lf 128654135607336)) (node (lf 101716168335525) (lf 7583965263) (lf 140754468831420) (lf 101716168335525)) (node (lf 1450033) (lf 120960977551514) (lf 3195163) (lf 1450033))) (node (node (lf 1252017190694215698) (lf 4228259873) (lf 15906726091) (lf 3457393)) (node (lf 12819095707) (lf 120410282221763) (lf 9372022478413690945710) (lf 126456320278586)) (node (lf 10994520702001000833058) (lf 1744981) (lf 140203706269886) (lf 10994520702001000833058)) (node (lf 12685090965) (lf 6376087631) (lf 3195187) (lf 12685090965)))) (node (node (node (lf 17717067785) (lf 33539064487963) (lf 1004422578034032798) (lf 3244363)) (node (lf 7969822190145161560200) (lf 1459212463857246274) (lf 139104396091627) (lf 3441021)) (node (lf 11476967587) (lf 15906513101) (lf 9445818464106941382832) (lf 139652339056726)) (node (lf 11611234469) (lf 122060287959238) (lf 3482023) (lf 11611234469))) (node (node (lf 13825851550) (lf 68723570860061) (lf 23891640388) (lf 3359067)) (node (lf 1946378261) (lf 127008023109831) (lf 69826572574823) (lf 126454038577176)) (node (lf 1324083581899038754) (lf 14027448523) (lf 140754200232120) (lf 138554572243056)) (node (lf 4228243495) (lf 1794139) (lf 3211535) (lf 4228243495))) (node (node (lf 1243008891927830546) (lf 8523341855) (lf 16712081641) (lf 3408231)) (node (lf 1302559) (lf 1044949476048404616) (lf 140203907735759) (lf 1523770)) (node (lf 128105521160357) (lf 16174948559) (lf 69826438225983) (lf 128105521160357)) (node (lf 7583703081) (lf 121510733455517) (lf 3178789) (lf 7583703081))) (node (node (lf 118208171532435) (lf 1441185969645944864) (lf 15772246187) (lf 3359091)) (node (lf 14966841503) (lf 129207314768067) (lf 62129722499121) (lf 138550948364346)) (node (lf 102815948431523) (lf 186922681532436) (lf 141304224751857) (lf 102815948431523)) (node (lf 12617973908) (lf 8523604055) (lf 3408193) (lf 12617973908)))) (node (node (node (lf 630813) (lf 105016045559963) (lf 23623090256) (lf 3211601)) (node (lf 10404224882845128286226) (lf 1630279) (lf 139104127639725) (lf 3359103)) (node (lf 1351717) (lf 8707854109071898132676) (lf 2039929) (lf 138553095848026)) (node (lf 12685025453) (lf 122060220711062) (lf 3178761) (lf 12685025453))) (node (node (lf 3422724115) (lf 12685107357) (lf 1892455) (lf 3318163)) (node (lf 4093878293) (lf 15637995717) (lf 69826572574767) (lf 138548666662936)) (node (lf 126455112851618) (lf 13893198023) (lf 208915598770236) (lf 139654889193596)) (node (lf 12819243183) (lf 1558295504352788506) (lf 3326223) (lf 12819243183))) (node (node (lf 14295408787) (lf 139650796044462) (lf 1117024664621465768) (lf 3391851)) (node (lf 4228112411) (lf 1663051) (lf 140203773485231) (lf 1884262)) (node (lf 8560118009301034123428) (lf 6107603027) (lf 1720444884026638398) (lf 8560118009301034123428)) (node (lf 132503030833321) (lf 139103053717661) (lf 3162407) (lf 132503030833321))) (node (node (lf 117658348609682) (lf 4765294659) (lf 68727060930667) (lf 3375481)) (node (lf 270365) (lf 5436448843) (lf 1657386792527724592) (lf 126458065109076)) (node (lf 129205167022243) (lf 120960776315076) (lf 141304157634800) (lf 129205167022243)) (node (lf 1515577) (lf 52232909938767) (lf 3522881) (lf 1515577))))) (node (node (node (node (lf 141841429446674) (lf 12416524441) (lf 122610245099727) (lf 3342661)) (node (lf 101715094446217) (lf 13624713411) (lf 7584194637) (lf 3506553)) (node (lf 1335331) (lf 7315497029) (lf 132507057856721) (lf 139652204838996)) (node (lf 3020251173) (lf 990910679573102740) (lf 3227907) (lf 3020251173))) (node (node (lf 1679533) (lf 103366643761306) (lf 1925351) (lf 3424597)) (node (lf 120407194820755) (lf 14430036163) (lf 1080994218401956012) (lf 3506559)) (node (lf 11611185315) (lf 7449747535) (lf 25233924152) (lf 138553901154406)) (node (lf 8707709976289488486564) (lf 14564384921) (lf 3178765) (lf 8707709976289488486564))) (node (node (lf 10403094675) (lf 16980091037) (lf 16040911047) (lf 3514795)) (node (lf 10805813397) (lf 15638077637) (lf 69826438291503) (lf 117659019165736)) (node (lf 10920724719606218145828) (lf 16040845519) (lf 141304224653533) (lf 10920724719606218145828)) (node (lf 12819226791) (lf 122060556427466) (lf 3277079) (lf 12819226791))) (node (node (lf 1237015) (lf 4228358193) (lf 1630362445917274154) (lf 3375473)) (node (lf 12819112095) (lf 12175328513094859710530) (lf 8855513644349823500462) (lf 2080894)) (node (lf 58826892337187) (lf 5839151123) (lf 140754603065566) (lf 58826892337187)) (node (lf 3959840803) (lf 1135028616360984732) (lf 3244331) (lf 3959840803)))) (node (node (node (lf 13020446866) (lf 136351858360472) (lf 140202699612319) (lf 3342663)) (node (lf 7969822190145161576596) (lf 1613893) (lf 8389501005) (lf 3375485)) (node (lf 2886000675) (lf 15906480331) (lf 9445818464107210014896) (lf 131955757547606)) (node (lf 4094009381) (lf 1540282755446358038) (lf 3350935) (lf 4094009381))) (node (node (lf 1433759) (lf 4094124061) (lf 1925283) (lf 3408215)) (node (lf 981871590655615122) (lf 15503909063) (lf 69826572574827) (lf 102264782405656)) (node (lf 56627600613411) (lf 6375989319) (lf 136904835801273) (lf 138554169589866)) (node (lf 4228259887) (lf 136903762026649) (lf 3293453) (lf 4228259887))) (node (node (lf 46730922074131) (lf 4228341791) (lf 16712016103) (lf 3424613)) (node (lf 14832345237) (lf 15638077577) (lf 132507192090799) (lf 136350717116456)) (node (lf 101716168335497) (lf 7583965261) (lf 140754468700348) (lf 101716168335497)) (node (lf 3288719401) (lf 122060489179290) (lf 3244315) (lf 3288719401))) (node (node (lf 87421443301523) (lf 4094107681) (lf 15906726059) (lf 3482023)) (node (lf 14966579355) (lf 129207314784459) (lf 1974385) (lf 128655343566906)) (node (lf 96218878664867) (lf 186922681647172) (lf 141304359002361) (lf 96218878664867)) (node (lf 12416491669) (lf 8523604059) (lf 3227955) (lf 12416491669)))) (node (node (node (lf 11342651529) (lf 32439015923739) (lf 1144036915530023070) (lf 3260747)) (node (lf 1269787) (lf 14295802051) (lf 132507057873101) (lf 3473789)) (node (lf 1351843) (lf 14832738501) (lf 9445818463007429755056) (lf 126458467762266)) (node (lf 12684992683) (lf 122060287959190) (lf 3514795) (lf 12684992683))) (node (node (lf 1204243) (lf 8389107757) (lf 23891640356) (lf 3391835)) (node (lf 4093878299) (lf 1035945575865442498) (lf 62129856897103) (lf 128653061865496)) (node (lf 96218610196643) (lf 14027448519) (lf 136904768684216) (lf 139654083887216)) (node (lf 7449468967) (lf 1558297154224275530) (lf 3244303) (lf 7449468967))) (node (node (lf 10268876947) (lf 140200551866543) (lf 136905372803241) (lf 3424615)) (node (lf 2214846487) (lf 1044953874094915720) (lf 140203907735727) (lf 1736788)) (node (lf 128105521225897) (lf 16174948557) (lf 210015244632158) (lf 128105521225897)) (node (lf 11216124826914795126824) (lf 139103053766861) (lf 3227941) (lf 11216124826914795126824))) (node (node (lf 86871620378770) (lf 1441185969377509408) (lf 1071986469458493610) (lf 3391859)) (node (lf 8191210140627843104918) (lf 981897982156300482) (lf 1657386792662171728) (lf 139650460008506)) (node (lf 129205167038635) (lf 121510599237829) (lf 141304291885304) (lf 129205167038635)) (node (lf 12349374612) (lf 6376054815) (lf 3440961) (lf 12349374612)))) (node (node (node (lf 630829) (lf 105015911211163) (lf 23623090208) (lf 3244369)) (node (lf 120407194837147) (lf 56630687883331) (lf 139104396091597) (lf 3383707)) (node (lf 2751766563) (lf 1695823) (lf 3080313) (lf 139652607492186)) (node (lf 15906250925) (lf 14564384981) (lf 3211529) (lf 15906250925))) (node (node (lf 1812127763) (lf 16980091067) (lf 196819964190790) (lf 3375457)) (node (lf 10478020867438799962132) (lf 14564335815) (lf 69826438324327) (lf 139648178307096)) (node (lf 1384489) (lf 14966972619) (lf 25502392380) (lf 1384489)) (node (lf 16040468655) (lf 122610379350219) (lf 3178773) (lf 16040468655))) (node (node (lf 10537345173) (lf 139650796044446) (lf 1925227) (lf 3457387)) (node (lf 6375596059) (lf 58829979623499) (lf 140203773452495) (lf 1917034)) (node (lf 8560118005452542083208) (lf 5704933443) (lf 1720444884026638398) (lf 8560118005452542083208)) (node (lf 97318457409704) (lf 1135028616763703500) (lf 3227943) (lf 97318457409704))) (node (node (lf 1253401) (lf 5033730115) (lf 8389501035) (lf 3408249)) (node (lf 270361) (lf 5167996997) (lf 141303419363565) (lf 128657088397396)) (node (lf 837765199746654370) (lf 990910679573102740) (lf 3162371) (lf 837765199746654370)) (node (lf 3825541145) (lf 69825364451415) (lf 3178821) (lf 3825541145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b0239fc1fd03e5 0x1841c147418402 0x19d434f867c8e87 0x1a523a2c51b0a42) (w 0x1d2629d87478b26 0x16d23a5c5b50059 0x1c01685830d1a 0x1d3e15783948e9b)) (q (w 0xbcc3a8c40d078d 0x127424d80288ea7 0x1d5e345861a8eab 0x1d662cd867d0a3d) (w 0x10da3abc7570b65 0x1a2c2d3475b823a 0x1d7600380210afe 0x11022bfc57f000d))) (q (q (w 0x16142d4475f895a 0x16a62da85858042 0xa22dac2430ea9 0x166c311476187ae) (w 0x19423b2c62d0ec7 0x1a1421a86518b2a 0x1da605583c88ecf 0x1dae12c84130ad9)) (q (w 0x19623b6c04d06e1 0x1a4c33f476f8cde 0x15c42b347718c9a 0x8923bac4d50ee7) (w 0xc3c2a5477782e2 0x1dee18783cc8ef3 0xd23bec5730acd 0x1a7c32d477f8392)))) (q (q (q (w 0x11823c0c68f0cb7 0x11ec231478388fe 0x1dfe1a2877e8f0b 0x1e1e308868b0bfd) (w 0xe5a3c4c1ab02d9 0xc343bc478b8742 0x1e3602e83808ef3 0xe623c7c69f0ca5)) (q (w 0xa841c64791873e 0xff61b183fd0f27 0x1a8a306c67b0c19 0x1e5e31887958d06) (w 0xa841c68333087d 0x166c33e85268f33 0x177e33d85de8f37 0x19fc2c8864d0871))) (q (q (w 0xe723cfc5250f3b 0x1a0c33547a18812 0x1e3c33e47a38d02 0x1a7c34e47a5887e) (w 0x14da3d4c67d0f4f 0x1a4c31247ab8412 0x165e2cb862a8f5b 0x148a315c7a90a45)) (q (w 0x102c1ce47af8cfe 0x1ece1f7855a8f63 0x1a423dac3e90ab5 0x14fc33f87b78d26) (w 0xbcc1e747b98a4e 0x16542f147bb880e 0x178e118853e8b2b 0x1a742cd866709f1))))) (q (q (q (q (w 0x1efe11f82228f7b 0x1f062cd869d0ab5 0x1f0e1c683310aad 0x1ea629187a90ab5) (w 0x17323e2c485086d 0xccc2ac45cd8d1a 0x3d413143338ab6 0x1f2622d87aa8f8f)) (q (w 0x17dc2c986810a41 0x1a0434185f68f97 0x172e34585ca8f9b 0x15623e7c5930d01) (w 0xe843e447d18f2a 0x172632385c88fa7 0x19323eac4a10051 0x18ac2ab464d8d26))) (q (q (w 0xc9e19385568faf 0x1a723ecc44b0a61 0x164c32147638ec6 0x1f6e0e380348b27) (w 0x1a723eec7a70c7d 0x1f7e2ac87598eb2 0x11023f0c3f50ab5 0x12d421f47e3896a)) (q (w 0x1f9e1f5841e8fcb 0x14ca3f4c7470c4d 0x127c3ea47eb88b6 0x1fb63d3864a8fab) (w 0x8a23f7c4c50aad 0x3fc04147f18156 0x164431283748107 0x1fd6242853a8fe7)))) (q (q (q (w 0x189631286930c81 0xee23fbc0ab079d 0x16f23fcc36307d6 0x7e22c7c02d0b1e) (w 0xc9419345bd86f6 0x8c4242853c864f 0x82c1d885368ff7 0x1ffe1d885348ffb)) (q (w 0xe32316c69f0c59 0x1a0c31847658eca 0x20063cb838c8c63 0x14da401c4cb0ef9) (w 0x1e9c34748058752 0x20261058534900f 0x19fa405c7ad0cfd 0x147a3f9c5230fe6))) (q (q (w 0x1d642ad480d8f9e 0x204633f851e901f 0x1dc428f48138b22 0x205e1578398902b) (w 0xe723b0c3d90ec1 0x2b240cc397057e 0xf1c1ce804907b2 0x134c28a481b879e)) (q (w 0x207e18b829a903b 0x1534410c3dd0fa9 0xc2c14d48238a9e 0x1a2c3084825850e) (w 0x1576128855c8c23 0x26c17182df0eb9 0x5ac1dc83b70132 0x18f4332416b82d2)))))) (q (q (q (q (q (w 0x132601684c90b76 0x14ec332c8130d21 0x10d43a4864e9027 0x1a1c2cb8370904f) (w 0x20a623f853a8b2f 0x19fc415c5910d22 0x16042bf482d8a3e 0x160640a84348aff)) (q (w 0x82417c7490d01 0x3fc04045a78b4e 0x20ce07f84229063 0x11a4231830105c9) (w 0x63c0c48270906b 0x16a62d4802c906f 0x1a342c1483981fa 0x20ee23d84348b07))) (q (q (w 0x14f241ec22b03e5 0x15d4299483f88fe 0xa4c21a48418896 0x1d1c32748438902) (w 0x150a422c83f0e8f 0x150e1ad83710fd2 0x12bc3f4c3f50aad 0x212625f843e908f)) (q (w 0x1a742cd864b086d 0x16662cc85fc9097 0x17f6004800b0861 0x9ca426c5710a95) (w 0x2146128884f81fe 0xf3a429c2510f65 0xd6c3a2485585f2 0x215e40a84368e8b)))) (q (q (q (w 0x14ca42cc35b06e1 0x12ac2b3485b8412 0x217e257855690bb 0xdba430c3eb0839) (w 0x75427c486386b6 0x219e07f841e90cb 0x14fa3b2c76510b1 0x164c34048698456)) (q (w 0x164e07f8523083e 0x19d428d46818406 0x165c29246758b36 0x21ae34186568a4b) (w 0xe9429b486d8d46 0x113c1d282d890df 0x11e421a4871855e 0x11541d2853090e7))) (q (q (w 0x21de3ac855690eb 0x107a43cc061041d 0x1740fc426984d2 0x21f6256843e90f7) (w 0x21fe2c886910fe9 0x14fc440c7b70c81 0x1482442c41f1107 0x15dc2894887905e)) (q (w 0x222e40385569113 0x1a3c3fa488d8a76 0x199a2cdc69d0b36 0x1a7634e86678d3e) (w 0x1484447c485105d 0x1644348853a9123 0x147c23c882e8b23 0x20261d588088d23))))) (q (q (q (q (w 0x118a417c4850869 0x2ac42a47818f02 0x11f429d48938016 0x19163238644912b) (w 0x149a3eec7dd083d 0x9ae20f87e104d6 0x10fa44bc0ff0849 0xe34319866f0cb2)) (q (w 0x19663d2851e8c67 0xb23d2c88f0a3d 0x9442ac45b78b6e 0x147c405836e911f) (w 0x19b6337866c9017 0x156a44cc44f0a6d 0x14c244dc7e510da 0x1e5433c489d889e))) (q (q (w 0x12d43cac51b0aae 0x17e633685f8913f 0x159a3cdc79b0ca5 0x2152450c57109a2) (w 0x107a451c00b0092 0xe7c3a748a58176 0x229e23a83ce8e9f 0x19a2327c6830c9d)) (q (w 0x189a454c4f70b22 0x189a3a4c36f0e92 0x75427e46278d06 0x22b623c853a9157) (w 0x10da457c56f0acd 0x198c2e348b18912 0x1b6016806d0b72 0x1f522dcc57d0acd)))) (q (q (q (w 0xa1c17c45c7819a 0x16ce34585b29167 0x22d626b82570ad1 0x146a45bc45710b5) (w 0x8c437746778cee 0x22ee2b985309173 0xfcc21183230719 0xf741ed8028917b)) (q (w 0x195e3e88656917f 0x1a5432188a50a7d 0x97c017825c8fa3 0x3c407a878a84bb) (w 0x30c3bc802884bf 0xf241e381a51183 0x23161e9854f1187 0x231e0128023094d))) (q (q (w 0x1292304c68b0c11 0x19a2251c4a3004e 0x13e429e84a58f6e 0x232e1b186fa9193) (w 0x2322329c6670ca5 0x10242b64667890a 0x233e0be8220919b 0xb243bc3ef10ed)) (q (w 0x155a3abc3510eae 0x13642b648d1897e 0x23560ca822091a7 0x235e00b83b10125) (w 0x1802045c0170115 0x5ec11046018d1a 0x180e33d860291b3 0x1a302c63d0c09))))))) (q (q (q (q (q (q (w 0x18f42d745838b06 0xfa42b545af8042 0x23760cc818091b7 0x8822d9c5b30059) (w 0x126401448df82ee 0x3bc11148e1892e 0x1976349865c91c7 0x197a238c4710799)) (q (w 0x1a742ac465f8cde 0x239617983c68cdf 0x602473c3ef0f51 0x22ca474c1250252) (w 0x6143c448b38616 0x1e2610688d6830b 0x1a2c3c587000d 0x162c00345898b12))) (q (q (w 0x1e2c680068b17 0x822c6c5ad0041 0x16c401045ab8b56 0xb62dd802c8043) (w 0x7aa05fc5d3017d 0x17b40f545ad8bde 0x146e33c851a83d7 0x2fa2d8c6470c75)) (q (w 0x1a7c31a40bf8c8e 0x174e34985f08b77 0x19da2f6c6930c6d 0x1a0c28d45ef8d26) (w 0x177634585dc8a37 0x184a2f2c68d0bc9 0x1a3433045f18d1a 0x7ae34681ea8c27)))) (q (q (q (w 0x17022d0c67b0b41 0x19ec2eb45c18cf6 0x161e33d85868baf 0x185a2d6c67b0b59) (w 0x198c2c446178cc6 0x1636331858c8b13 0x162a2d1c63d0b45 0x18f4016458b8c7a)) (q (w 0x17162f985c4805b 0x176a2d2c5f30b49 0x17cc00345db8be6 0x862f98020800f) (w 0x9e22f9c121086d 0x226231ac0ff03fe 0x68409546378756 0x17431dc1f703ea))) (q (q (w 0x184047463d8012 0x198605683cc8c8f 0x198e36081ff0d59 0x1f233bc11703e5) (w 0xa5c169467981e6 0x1a0e01784188cf7 0x1caa275c34709d6 0x10d2345c48508fe)) (q (w 0x3bc056468d88fe 0x1a7e25684608d27 0x235e370885f0dbd 0x10d4475c47f0e61) (w 0x23be128855a91db 0xd0c15b48f18daa 0x23d6079807a91e7 0x1ab247bc47f0dbd))))) (q (q (q (q (w 0x1442102c6c1040a 0x16a2162c2c50596 0xb6247cc34f069a 0x11da47dc3390686) (w 0xfac38f417382e6 0xfd4384471f8e2a 0x1be238fc71f07de 0xdba37dc6fb07d6)) (q (w 0x1c30748fd8526 0x27247fc329054a 0x240606b803f0166 0x16ec32d816b08c5) (w 0x24161d5889c9207 0x1612483c44b0a65 0x242621b874b0902 0x1aa23cac4bf0f29))) (q (q (w 0x191420e490b8b32 0x243e0ea8634921b 0x17fa488c6090bfd 0x1d3207cc0f90b66) (w 0x21923a6c131025e 0xe842984913895a 0x94410087a8922b 0xd7c1b0857e8f53)) (q (w 0x246619082e6922f 0x246e1e983ab0701 0x1de41e680470d25 0x231448d80cd0052) (w 0xf4c2a7854b034a 0x247619f88b2918b 0x152a48fc7550a99 0x2422461c54f1186)))) (q (q (q (w 0x120423149098986 0x121c1a784f69243 0x249607e841e9247 0xb6a493c35b071d) (w 0xe9444e4929874a 0x24ae193841c913b 0x6c60d881b7028d 0x205a496c4af0e59)) (q (w 0xd6c38a4817874e 0xd7c1b08582925f 0xd861fa892686bf 0x160a498c5f10e95) (w 0xa4c14885a700a2 0x1d2c1af852506de 0xfe449549338b66 0x101440087ee9257))) (q (q (w 0x101620287c29003 0x1f0e1b3803f071d 0xe601c8367071d 0xd9e34c8645083d) (w 0x24d607083f30e95 0x24de17380210c31 0x24e637e84b50e01 0x213a065c0cb0129)) (q (w 0x1edc2f1484f8462 0x24f6128884e9277 0xf3249fc4910be5 0x3bc025494181de) (w 0x26604c83b89287 0x18fa4a0c941078d 0x151c1e349458b76 0x22661d88898928f)))))) (q (q (q (q (q (w 0xe324a4c35b0719 0x1664427436586ca 0xf4c1c0494b8d36 0x253e1d18380929b) (w 0x10924a8c39f06f9 0x11024a9c41d01b6 0x3fc13b4955825e 0x14ea0ffc1ff12af)) (q (w 0x112c29b49598916 0x2576010862092b7 0x13da4afc4af0ab1 0x1fb442f49618cda) (w 0x12d439049639076 0xeda4b2c55710be 0xee24b3c68f0b76 0x10042ab496986ba))) (q (q (w 0x254614c895092d7 0x25b619780e10e95 0x10a44b7c42b001d 0x25ce075807692e3) (w 0x6bc3f1865309f1 0x6be25a8485036a 0x48a329c3a10729 0xa8a4bac5af0bb2)) (q (w 0x209c197827d07ea 0x384242858f0c1e 0x155c1978559035e 0x13e20d7c4b50b36) (w 0x1edc335853d04ce 0x6bc21f865510d6 0x121425a859b0ab2 0x99e17f8294835f)))) (q (q (q (w 0x15762ae869d10c9 0x10d4432864d0cd1 0x70c46e459b895e 0x5b234ec223044e) (w 0x8a2087c1b3021e 0xada0d9c223032e 0xc642a54285850a 0x914123802892ef)) (q (w 0x25ee22a82da92f3 0x82c4bec06103e9 0x124411b854492ff 0x260e1fa88f09303) (w 0x4024c2c20b0ffd 0x3b412d498781d2 0x262e19f83cc9313 0x1d724c6c6750d1d))) (q (q (w 0x14da4c7c2930522 0x1914433499188b6 0x189420f49938d32 0x24407281008c4b) (w 0xf4c1c240e5812a 0x265e118853c932b 0x155a4ccc0fb083d 0xe5a4cdc4bb07f2)) (q (w 0x2f442c499d874e 0x9cc05c8858933f 0xc0c43140b9933e 0x9dc05d82709343) (w 0x268e33a867c8177 0x14fa4d2c40f0ad5 0x26a611589a78cca 0x14ea4d5c27f05c9))))) (q (q (q (q (w 0xec04e49ad891e 0x26c626085b2935f 0x1f3629187cd04e5 0x26ce0bd82570451) (w 0x10fa4dac1c904c5 0x132c2be49b7865e 0x26ee09c84489373 0x1f624dec35d06e1)) (q (w 0x8fc0fc49bf8aea 0x13d627a82789383 0xc96212832506a1 0x15aa4e1c7b70be9) (w 0x156a4e2c56d0a02 0x15b206cc0d901b6 0xe3a06dc4db081a 0x15aa4e3c36307d6))) (q (q (w 0xffc2ad49c98ae2 0x273612a85a89397 0x15624e7c34b05a9 0x8e429f49d1897e) (w 0xd8c1f5838c93a7 0x275e2b8856893ab 0x4844ecc11f0eb9 0x4c40d8844093b7)) (q (w 0x51c0c6858493bb 0x27620a3c74d0e96 0x51a4ecc4370be6 0x51e4ed89d913ba) (w 0xb4a4efc3f50839 0x82409549e186b2 0x2ba4f1c1f503f2 0x6540bf49e5818a)))) (q (q (q (w 0x27a606180ac93cf 0x2324f5c19d03c1 0x268c28f49ed875a 0x27be03183809347) (w 0x8924b0c9610d09 0xd92112c0d1018a 0x74c2d4436584fa 0xb9c30b85d093e3)) (q (w 0x262e4c583c88c2f 0x27ce29087711075 0x91e3aa82470a9d 0x153c2a582430fa9) (w 0x3740dc875693eb 0x25a42ad892b083a 0x17b43d386450526 0x19f434388771016))) (q (q (w 0x27de1f7851f0cfe 0x27e618d80d10051 0x75429087a309f1 0x27ee2d886a68f47) (w 0x27f6104820b0031 0xa24ffc1a50051 0x7cc500c23b047a 0x7cc06689fe9407)) (q (w 0x11ec23049ff83ee 0x281e11f8220940b 0xada504c2310da9 0x1841c04a0b851a) (w 0x3641a88422941b 0x842c286210e96 0x24c022807c8c43 0x19343174093812a)))))))) (q (q (q (q (q (q (q (w 0x284605583cc941f 0x20f2509c2890535 0x105c1cb483d823a 0x11f623e8748882f) (w 0xe123a4c485104d 0x18741a84a1580ba 0x25764ae8350942f 0x89a50cc47f086d)) (q (w 0x1e7428f4a1b8156 0x28760c682708f3b 0x215a27ac4f50845 0xbd41e34a1f88f6) (w 0x288e257888e9443 0x289612984c70ab1 0x101631687a70809 0x27c2513c35b1015))) (q (q (w 0x13429249f183a2 0x28ae1d587c89453 0x1eae22d83a50f55 0x152a516c3a90f91) (w 0x19bc4324a2f892a 0x12242d3466f895e 0x28ce10085209463 0x11fc41f883d086d)) (q (w 0x28d61f78556907b 0xfec51bc2550ab5 0x62e0c581d69473 0x10920ebc2370b09) (w 0xa4c4054a3b860a 0x28fe12a87e0947b 0x11ec520c11d10ad 0x15640da84409487)))) (q (q (q (w 0x42421b41b5898e 0x1fae10487ea948b 0x7e2523c4551175 0xeb41c04a4980c2) (w 0x293611f85509497 0x7da527c1150255 0x20e2528c061040e 0x1244b9483981f6)) (q (w 0x279e08a89e692e7 0x23fa133c27f04cd 0x941f148ff8502 0xcc27243df87be) (w 0x30401443e389c6 0x1396100859289c7 0x1dfa2c9c47b0b35 0x6f40b0459b81e2))) (q (q (w 0xb64188829a94a7 0x7242734a5585ae 0x104426d856694af 0x31418b83e694b3) (w 0x296e41283cf078e 0x297619a830906b1 0xf1c062831307cd 0x57252fca5d079e)) (q (w 0x57608e812d039a 0x166e2b5859b0acd 0x1bc2530c0490159 0x8c1f34a63890a) (w 0xf1c06280ac94cb 0x3c412d4a67879e 0x26364c6853a94d3 0xc3417c4a6b86b6))))) (q (q (q (q (w 0x6e419684c894db 0x16ec2ad8557076e 0x201c4774a6f8f4e 0x8d420d80be900f) (w 0xb9404d80510132 0x17c41af8583030a 0x6ac47c874b0bca 0xa440858187069a)) (q (w 0x210c21b84f709f2 0x193c34c847f0e92 0x1a3c2dd866d0d2a 0x1a5c32f87850f06) (w 0x75c3a5409b9052 0x61e4458828817f 0x25720d5c0430139 0xa4c05e82a10922))) (q (q (w 0xe3429d853f13be 0x1edc322886310b2 0x1a8435386270c62 0x75e1fa835b0d46) (w 0x159a11ac0f10095 0x37c4d7488b89aa 0xeca4d7c3bd076e 0xb4416a89df802e)) (q (w 0x24ee49d867e94e3 0xf223fdc7b70ff5 0xaac1ca4a7381da 0x29de1fd85a894eb) (w 0x29ca53cc0a3044d 0x3ac5304a7381ea 0xd7425a89f694c3 0x13842b649f790ee)))) (q (q (q (w 0xcf414582f694f7 0x250e079894294fb 0x247a123c2470a95 0xf5c1ec8a7f92f2) (w 0x2a0e0e1817e9503 0x11dc2b48a85885e 0x2a1423b4a878996 0x157c4368440950b)) (q (w 0x238e07a88e290db 0x95c11081c50ad9 0x2a2e02280769513 0x147c3714a8d872e) (w 0x2a460628a60951f 0x2a4e1e787a1078e 0xe9c03b4a958682 0x6254bc395073a))) (q (q (w 0x113c16a82d10762 0x1074492895c9533 0x6940d181fa9537 0x2a7e0688248953b) (w 0x25f40fb8aa18342 0x2a9649d85209547 0xe12553c39311e9 0xd2554c3190636)) (q (w 0x2ab62068aab881e 0x1534557c1a303f1 0x10a40074ab192f2 0x2ad60308aa29567) (w 0xa255bc3a30705 0x11da55cc3d507a2 0xab42244abb892a 0x88407689e4957b)))))) (q (q (q (q (q (w 0x16452549e5844e 0x1334267803480b3 0x292e10f8a82899b 0x3b412081750441) (w 0x2872541c0af0052 0xccc2644a1d8322 0x11fc3c044c98ab2 0x21e40fc447f907e)) (q (w 0x15c44fa478183e6 0x2b063fa870e957f 0x2b0e12182410051 0x2b1611380ed015d) (w 0x1aca563c4e10ad1 0x25e2564c6c7121e 0x153c2a5849f893e 0x2b3609281f29597))) (q (q (w 0x25e2567c1d503fd 0x2b462a6854b07b6 0x2b42523c3ab148d 0x1ab2569c823093e) (w 0x90446f4ad58406 0x28c177802891bf 0x149256bc3c9078e 0x14140d3452586ba)) (q (w 0x128c0d34ad98a16 0x2bc1798ad903c6 0x2b6601980310052 0x1f3c3d3864504d5) (w 0xfd434a868f0d32 0x9bc3ee87e084d7 0x1f8256dc3f504ca 0x1a1c3d3864504d2)))) (q (q (q (w 0x14fc56d85230cfa 0x26c2134c3f504d6 0x46c0bf426b8986 0x66c0f049b188ee) (w 0x2b3a0f0c16102be 0x15f42b547cb8f96 0x2b7611788f895b7 0x77a464c1d51191)) (q (w 0x67e28a850d033e 0x144a28ac62506e1 0x18342d54625837a 0x2af626f8abc95bf) (w 0x29d246ec11b11b9 0x135c4eb4a75873e 0x2b8e2e5809c95c3 0xb52569c57115a5))) (q (q (w 0x18455b4ae5904a 0x25e409481fa956f 0x1841c08317117e 0x2832573c3a3156e) (w 0xd7438443a38746 0xf32574c86306de 0x1532575c98b1166 0x1102250c2450942)) (q (w 0x12403e479b8f36 0x280453c407d81d6 0x90e121802881d7 0x280c0148157034d) (w 0x262c14c821f0146 0x159a0abc12514b6 0x15f420683c70682 0xf2c10e855094f3))))) (q (q (q (q (w 0xba4561855095db 0x20941e34aed95da 0x159c22d8ad895df 0xf1c1748341022e) (w 0x262c10f821d0146 0x10345768a790012 0x1c3c41d870c94f3 0x19442ad88ec95b3)) (q (w 0x18a631186290f4e 0x1cd439e89630e5d 0x7e4103806495db 0x45c0048af183e6) (w 0xf3410e842b08ba 0x3414d8825004a 0x1cb44af873a95e7 0x19443d386850a3e))) (q (q (w 0x1fb421a4af58c96 0x2be639b8af78ab6 0x19b428f892d09f1 0x156c35186a50f9e) (w 0x69c0e68af511da 0x47457a843a925b 0x1a2c1f4824b125a 0x92c1f4868b15f2)) (q (w 0xfa414c802915da 0x29e4147842f078e 0x8742a880a3043e 0x1c42496caf31316) (w 0x55c22e4aed87ea 0x24b41e285510856 0xd220abc98b043a 0x1c0a1f1c42f07c6)))) (q (q (q (w 0x1c1a496c72d08fa 0x24b43994af390c6 0x2bdc5798714925b 0xfa4345824b0c52) (w 0x10d43f688468c53 0x1cf4389872f08f6 0x101c3148a4d0e6a 0x10bc15e844f07c6)) (q (w 0xa3c14d88250622 0xf8e0ab8a79001a 0x69a314c90b159d 0x1c3a485c03303c6) (w 0x1c2a53cc73707ea 0xfd43894af387ea 0x45c4854af58e7a 0x2bde10481f29217))) (q (q (w 0xa2566c2091599 0x87c22d82991216 0xf8c4c5821d0146 0x77c444415782ae) (w 0xd1c0198a4d07c7 0xc4422c875115de 0x3414d8825004e 0x22260ab845502ae)) (q (w 0xe0443c81271405 0xba416584590052 0x242e4c580a30ea2 0x147c476c77111d9) (w 0x1ada577c73b0e7a 0x2bcc2ad495792ae 0x1e9c2cc895713a2 0x1a324abc67d0d12))))))) (q (q (q (q (q (q (w 0x1c9439c89d10fda 0x255c29347ed8e5a 0x1fb40308a0303fa 0x144c0e6819b15de) (w 0x154412583810aee 0x1134014828f14ea 0xbcc1a083350596 0x242c05183c705d2)) (q (w 0x55c444898b043a 0x1cb43468738866b 0xa3c21789578a3e 0x1a8c32787cf0aa2) (w 0x2bbc1f4824b0ab6 0x10bc14781571216 0x262c10e8551066a 0x55e0ab84551112))) (q (q (w 0x2b4130840d0795 0x2414d8825004a 0x55c0198031001a 0xb2c15e8394866b) (w 0x1bac1ad86e89113 0x1c041ad870e9217 0x2bee41d872e95f3 0x1cd257ec68b0869)) (q (w 0x2bf657e8afb95f6 0xb2c1c04aff8c9a 0x2c0e05680c11603 0x55c01880091316) (w 0x4743ce4157866a 0x262e06080ac866b 0x1982582c1af0de1 0x3b41e546618012)))) (q (q (q (w 0x198633083cb81ea 0x156c3698a330e75 0x192c32887a70d0a 0x1cea325c3e90872) (w 0x8c433347ed8fda 0x1cdc583c1d5095a 0x1cf439486f70e62 0x943304b098da6)) (q (w 0x1986006829b104a 0x1cf44768a330da5 0x1f3c39f852091db 0x874476855b0d46) (w 0xfa4325811d079a 0x192e125842f0fda 0x14840fe833502b5 0x1b9c2ad86a30f9e))) (q (q (w 0xfa412587ed0c96 0x2b54290415b885e 0x1f6c526815a866b 0x3d401a81bd04ae) (w 0x1cbc23d873482b7 0x193c57e464b8d16 0xfa4373855b0d46 0x10ac0ad8455149a)) (q (w 0xf1c07a803504ae 0xa3c412842f059a 0x56e33081570496 0x95c330c2590069) (w 0x245818aea95fb 0x2c0e217802f02b6 0x1b5436f8b070d81 0x29cc5818034960f))))) (q (q (q (q (w 0x14ac33b4b0382ae 0xa409381a69617 0x28c0de81c30532 0x29cc01a8aeb043a) (w 0x10bc581815702b6 0x94013824882af 0x2c0e0d7873282b7 0x14f2586c3990831)) (q (w 0x158c2bb468b8d16 0x724163851308aa 0xd6c4964b0f837a 0x24b638187390e22) (w 0x2c4628f8aff0cfd 0x3a496c28f125a 0x113c2fe8b138512 0x2c4a58ac409125a))) (q (q (w 0xf3415e83990092 0xf1c20c82cb104a 0x2c540178033104a 0x262a58ac825078e) (w 0x2c3c58a498b808e 0x2c3e4128157078e 0x154258ac5630a95 0x10641cc8a610186)) (q (w 0x2c541658033057a 0x20941e68b0f078e 0x1d4401a4b0f805e 0x20941e58261104a) (w 0x2ac5894b0f961e 0x20940ab83cd162b 0x144a587cb0f162f 0x262c5804b1983be)))) (q (q (q (w 0x2c3c57580ed1637 0x2c7610381f4961f 0x2c7e39784bf0e4d 0x3a590c05d001d) (w 0x2c545754287850e 0x96a587cb0f02ae 0x12d43784b158066 0xcfc5084b238dda)) (q (w 0xa1c1e34b25806a 0x5cc54242878ed2 0x9c5424b278392 0xd41e383471426) (w 0xf2e41283cb164e 0x1cec39c8b030e49 0x3c165878c9607 0x55c58783cb0512))) (q (q (w 0x1e3658d83c88797 0xd258dc7530069 0x87c1e648e591ca 0x2c5c1e54b2988ee) (w 0x1da4510800e962f 0x2c3e0ab8b0f0796 0x1062595c769001d 0x1641c08a8b0f22)) (q (w 0x95c58982cb057a 0x29cc1e581570066 0xd23c8cb0f162e 0xa5c0074b13881a) (w 0x1e445928157165b 0x2c5c53983cb161e 0xf2e50081f882af 0x1e4606280ed0159)))))) (q (q (q (q (q (w 0x1ce2413c64b104d 0x289e3828713144e 0x2c3c8c791079d 0x284a587c825103e) (w 0x1cca58bc157062e 0x15f2597c7390e92 0x159c2fe844f089a 0x72445983cf015a)) (q (w 0xf4c1ea8033005e 0xf3a598c157162e 0x2cce01880ed1166 0x96a597cb11165d) (w 0x1b92598cb331662 0x6f4289828f104e 0x159420682c7006a 0xf4c59880f50ac6))) (q (q (w 0x209e12e8157162e 0x1a8c32787cf12ad 0x7e24abc4ab0ab2 0x144c0cdc19b033a) (w 0x18924abc957033b 0x148437146258392 0x178c3794b178f9e 0x10e432886850a42)) (q (w 0x14fc11581f9023a 0x7f458b86950dca 0x1164217800f0c7a 0x18f631e800e9663) (w 0x1df45984b35841e 0xa6c1bd83d30996 0x209c18b828f0512 0x12c0074b3182ae)))) (q (q (q (w 0x2ce6217800e966f 0x96c0768473079d 0x15f42b38b3b8392 0x14ac31e4b3d87a6) (w 0x116c59d842f0ace 0x2c3c14b8b31167a 0x223231ec157104e 0x18f412e488d87ea)) (q (w 0x98407a8b128c7b 0x18f41df8b2701ea 0x1f2a130c82702ae 0x242c405463d8406) (w 0x7242b347cb8dd2 0x33c06881f8904f 0x2c17a8790961f 0x1fa63f486ea8f23))) (q (q (w 0xe52598c81f02ad 0x1d9c2904b3b8812 0x2cf6055800e8ecf 0xf2c0ca8127044e) (w 0x2d0655c8b3f9402 0x9825a1c42f166d 0xc5c598837b1682 0x3d4599415782ae)) (q (w 0x1cdc417873c84c3 0x55e1448156905f 0x69a598c129034d 0x3a599c1c3037a) (w 0x12fc39547f78fee 0x12bc3904b418e46 0x22e25a0cb41096a 0x72a5a2c53f1052))))) (q (q (q (q (w 0x46426b85690a16 0x466218811b006a 0x11344e2840f081a 0xc4459411b82ae) (w 0x207a285c3c70f1a 0x9443774b4787a6 0x1bcc12887ec9693 0x2d2e12886f48fdb)) (q (w 0x255c33f87b7168a 0x142c1bd8ab90a3e 0x15dc1478aef0fda 0x113452d82c70236) (w 0x1b9447b84348237 0x14823f6c67f0c9a 0x255e37187ed040a 0x1064019834707c5))) (q (q (w 0x11c0fe809095df 0x1fb43498a610a42 0x209401283cd0dc6 0xa3c4ab881f0536) (w 0x1840fe8aa28123 0x1b8c3f68521141a 0xb3422c89570122 0x24608d828f0596)) (q (w 0x209208dc8ed0e75 0x1a4a3f6c3c70a16 0x255e1e688ed8bfa 0x2534551c0ef1315) (w 0x11342fe4b4d95d6 0x20941e680250d26 0x1fb41658b4d0536 0xf8a048c091168e)))) (q (q (q (w 0x13b6018802f09da 0x1fb63868b490fc1 0x4ac5a6c98b03f1 0x2094013815b079a) (w 0x2c841c04b4f8536 0x2d3e165842f169e 0x2444e2840f08b2 0x11c59c4b5182ae)) (q (w 0x55c4e24b538792 0x65e0cb81f896ab 0x2d541df8477032a 0x132c40f8ab906f6) (w 0xf325a8c09116a2 0x2ce25abc3c71546 0x2d6e1c08b5980ba 0xf8a5a7cb4f0121))) (q (q (w 0x2d6c017829b004e 0x24416382cb16a2 0x11cc4a04b5b969e 0x2d3e0488b4f16b6) (w 0x2d3a5adc0a71671 0x13340ce4b4f88b2 0x15dc0ce4b5d8aee 0xf3c079804a833b)) (q (w 0x11cc217800f014e 0x2ae41638b5d033a 0x2445a7881f06f6 0x114007419d96a2) (w 0x275e26589d6969f 0x1a4c02480331619 0xf1c1e689411362 0xa6c4128025004e))))))))) (q (q (q (q (q (q (q (q (w 0xa644bc49b1968e 0x154428089b1161b 0x6745a389d7145e 0x24415e82cb02ae) (w 0x6762be85688123 0xe02280c3411165 0x142e2858aeb1546 0x26c6048828f165d)) (q (w 0x5560fa815503f1 0x7ca4ebc1af0dc1 0x14041e34aa38252 0x109c22e4b2f8ada) (w 0x2b6a5a8c9b10122 0x3a5aec09102ae 0x14fc3724b5f814e 0x2d8e33f87b716c3))) (q (q (w 0x7dc1158207066a 0xe025b2c12903f2 0x2d9455c4b5396a6 0x296c1658b5306f6) (w 0x2d442298b5d1606 0x5ca5a9c0911362 0x13740ce4b5d89ba 0x2444d88157155a)) (q (w 0xcc0bf49b196a6 0xe64275841908ee 0x250453086930012 0x20940128027079a) (w 0x20ba0bfc81f0536 0x19f432687a70aae 0x12d437044eb8cfe 0x19344178b658dba)))) (q (q (q (w 0x2c0c28f867f09d6 0x114c5a983e91362 0x13ae048828f16a2 0x20be36f89630dc1) (w 0x13d24b1c20f0c75 0x1b84356843501fe 0x191433f864d15aa 0x147c34386890b32)) (q (w 0x8ac080808d0dc6 0x2d5c53083e90aa2 0x209401283c7079a 0x2365a3828f0536) (w 0xb340468b0d0aa1 0x13ac5a380910596 0x24633e8334811b 0xbbc27ac9790aa1))) (q (q (w 0x2344a080311166 0x2d52046c4eb168e 0x27c01444eb881e 0x1ac448786c4813f) (w 0x2c361fa86ea9363 0x155a3f4c88f0fd1 0x24bc3834b5196ca 0x2bb6576873a925f)) (q (w 0xf225a9c2510dd9 0x1340fc4b5594c2 0x12fc5a94b658456 0x1cba5a4c55b1692) (w 0x2d9429f4b678f72 0x19fc3d687b706ea 0xdd639e87070a3e 0x178a49dc93b0a3d))))) (q (q (q (q (w 0x82c0324807900e 0x278a5b2c1f903e6 0x1d243704b69822e 0x2db63728b6b851e) (w 0x152a5b7c08d08aa 0x2342b788c5103e 0xc44c54b7196de 0x2dce5ab8aeb1166)) (q (w 0xf1c1e6817f11d9 0xaf4412881f16e2 0x1154165829b004a 0xe020bfc08d089e) (w 0xcc34148ed96ae 0x5fc5ab894c8d07 0x14a42a889790616 0x2345b78b470a96))) (q (q (w 0x5fe10087d6811b 0x16a21bac3750e75 0x2cec4964b47836a 0xfa44178374925b) (w 0x10bc092892d078e 0x2844147845d001e 0x23452682bd104a 0x1d442758118857b)) (q (w 0x284415e800f085e 0x4660ab808d104a 0x29342768aef078d 0xa6c0078027085e) (w 0x8045b343759422 0x5fa275c72d0d9a 0x1ce43688727097e 0x13b6422868c82ff)))) (q (q (q (w 0x8ac08d84eb02fe 0x101c01a81790442 0xdd41e3894107d2 0x1164007842f0232) (w 0x2094508828f057a 0x23452682c702ae 0x2344128a1112de 0x88408a8b648233)) (q (w 0x1cd4489872e8237 0x19a434586d10e4e 0x10d4328864d0d2e 0x10bc08d822b0c96) (w 0x115422d844f001e 0xa3c14d80250232 0x55c4128a11149a 0x46640f82cb011a))) (q (q (w 0xa41108175001d 0x18c02e82991402 0x23408c81570702 0x23541e5411b8596) (w 0xdec55c817f9402 0x55c08c811b062e 0x5f4114408d811a 0x217c25787bc8233)) (q (w 0xc2c05180288237 0x72a0abc3c70792 0x15cc45a4137826e 0xb1e5a48556857b) (w 0x1b7a165c9e91699 0x13a2185c557097e 0x21943684375868e 0x236144808c89d7)))))) (q (q (q (q (q (w 0x19a61e081b31571 0x2d14346c6810d79 0x1b3628f867f0f6e 0x1b7a3bbc2410eed) (w 0x28045b247bd88f6 0x289c49d87ca905f 0x211612886e68f97 0xf3a42fc3f50df1)) (q (w 0x60246ac0350152 0x244e11182270386 0x24b61e7830d1402 0xd249dc02714c9) (w 0xc341f34a2785e2 0x88c1e78ab901a2 0x299605587690366 0x2bbe397887d0e69))) (q (q (w 0xf1c05182ed0051 0x2d3c1c142ed8792 0x2ac49687689693 0x2d3655c8384925b) (w 0x1da25b3c40d1115 0x2ae41e44b25964a 0x2dc65a0855896df 0x2d325bac42d001d)) (q (w 0xb041cb4b4d80c6 0xeb43a142c1873a 0x2de632f86a496ef 0xe525bdc88f0da9) (w 0xa741f48b7d873e 0x43a5bfc7d7087e 0xb9423084690906 0x17c42f281eb0006)))) (q (q (q (w 0xe2c14182a2821f 0x5b449041eb865e 0x7ac2f7810f003e 0x16dc2f2860d111e) (w 0x4bc09884bf12da 0x2744070832f0cba 0x19f43b787a71092 0x1e6c3eb867f0d0a)) (q (w 0x43e25f83b50a42 0x5b632687b71079 0x17ba087c201021d 0x183409a81eb0222) (w 0x38401685b70bc2 0x21244e8832f04a6 0x1a1433e876f0f4e 0x12fc290879b0cfe))) (q (q (w 0x38608786c0805b 0x24ca087c32b1355 0x3f421241eb87f6 0x38607086dc8507) (w 0x10d2197c9d314ed 0x11121c5c293091e 0x1786002812f0546 0x16840a586350025)) (q (w 0x17cc090818d0322 0x94c4aa81eb0b6e 0x8041fd83f90aaa 0x168650e85f2831b) (w 0x16dc30685e11266 0xfd40c68559098e 0x179610083fb07f2 0x2732070c0e10dbd))))) (q (q (q (q (w 0x654527463593a6 0xa3c439808c8f37 0x178630685e0907b 0x2b5a439c2ef0639) (w 0x1edc4d649218ec2 0x19fc3db89d292db 0x27462178b74939b 0x16824e9c1770051)) (q (w 0x1a242cc867f0c9a 0x4ac27181f88b43 0x884467822302ee 0x29de1258b4b1402) (w 0x2d2e09884c70881 0x1edc197c3f9065d 0x25b4342876f1696 0x2e0633f864d127e))) (q (q (w 0x1eb45c085e50e09 0x166433e87a70b2a 0x1dbc33f864d0d12 0x17842db45e58d0a) (w 0xfd41fc83fb03d6 0x1dbc5a5867f0f5a 0xd4421241eb8d0a 0x17962f2851e8bc3)) (q (w 0x14ec0da8491065d 0x1edc4b6876f0f4e 0x2e0633f86850cfa 0x17945c1c6d10a3e) (w 0x63450e45e58dba 0x1a242cc85950f5a 0x19342f986850ede 0x9da0c6c1eb0cfe)))) (q (q (q (w 0x10fc22285550282 0x10dc07e829504fa 0x16642498585086a 0x180433f864d0d12) (w 0x2d2c1fc874b0c26 0x7ae1fd86850ede 0x28ec21283030869 0x191433f864d01fe)) (q (w 0x237c49044938d0e 0x14840c686d68c03 0x286c59c418d8402 0x5dc1208613885a) (w 0x63436042419242 0x245c51e8584831b 0x524009859d0b3e 0x6dc05d81ff023e))) (q (q (w 0x13242ac81cf0362 0x18045a941cf87f6 0x4840d841ff8496 0x7fc44781cf0992) (w 0x1bb41fd83e908be 0x16543d385990482 0x804342867d0d12 0x63436586fd0a3e)) (q (w 0x38427783e90bca 0x1edc4b68634831b 0x1fbc2ad8a770363 0x2d2c33f867d0f4e) (w 0x274a0e7c6850ede 0x7fe11182210146 0x24fc53b42419402 0x19f43d3855b039e))))))) (q (q (q (q (q (q (w 0x11da0e7c67f0c9a 0xd5c1f185130376 0x12ac013849705de 0x28cc10087d7039e) (w 0x73e0c680e10aee 0x6d43f784910c41 0x1dbc3d386450a76 0x1f3c3e887b712da)) (q (w 0x19fc342867d0d0e 0x13bc0e786d10a3e 0x47c0a541cf831a 0x60c13680131266) (w 0x8043b0841f09ca 0x90a009c5b30b3a 0xc7208fc1ff11be 0x13d40a5c2ef06ae))) (q (q (w 0x1fbc24a82550026 0xc1421a40138ab6 0x16cc30d83510526 0x7fe20f841d01b2) (w 0xbbc1ab83d70639 0x19140094243892a 0x131c3d685950f4e 0x19fc342867d0d0e)) (q (w 0x4e1008a330fae 0x1e9c2ad824b023d 0x28cc3d4867d0dd2 0x9b61e18226823f) (w 0x2341218013023d 0x131c0ff4013892a 0x1e9c32285570fde 0x19fc33e86870c9a)))) (q (q (q (w 0x13bc00986c50a3e 0x4e0c680e1039e 0x1b7208fc24b0481 0x9b423b40138026) (w 0x27420c6cab902ee 0xfa4500818d0ed2 0x38400985590956 0xfa45be8af4831b)) (q (w 0x7fe4b6832e839f 0x10fc14e81cf127e 0x1edc009818d0aaa 0x1dbc5a5867f0c9a) (w 0x1edc0ff41cf8d0a 0x1af424981ea83ff 0x1dbc5a5867f03fe 0x117c5bb82010d0a))) (q (q (w 0x7ae10085a106da 0x7ac2aa8b7f0fd1 0x4c2778201039e 0x1a143b7808d01c2) (w 0x73e5c187590a3e 0x138c40a883d0709 0x73c24c8ab916de 0x73e070801307d2)) (q (w 0xd5c14c83d10639 0x6320f5c49705de 0x147c33e87a7023e 0x47e070801303d6) (w 0x80408f8aa50dd9 0x7ac0e787270d96 0xdfa08fc0e10026 0x2ae45b784e31112))))) (q (q (q (q (w 0x2bcc1cf811f0932 0x4c0f583e9039e 0x1a04357411f81c2 0x156c12582410f52) (w 0x2ddc28f867d0f4e 0x1a045bb86aa831b 0x7ac08f808d031a 0x2c0208fc0e10026)) (q (w 0x63655c8b4d00c6 0x47c0e7c49911c2 0x13d208fc0e10026 0x7ac08f83d3092a) (w 0x2602009c0e10026 0x1082070c93f0e8e 0x47e3a5835101f6 0x1b8a0ffc3510839))) (q (q (w 0x2d641c140138026 0xa8421f4243885a 0x94c31a426d898a 0x102c0bd8034865f) (w 0x2ac53287bb0452 0xf8e0bb861286ff 0x1614191861d023d 0x1326492811f883a)) (q (w 0x8ec0ee81771661 0x3ae075802883bb 0xa450080cf03f5 0x299411a803483f7) (w 0x139608e81f8846b 0x1bb2289c0cf0051 0x8ec55145778bc6 0x77624c81dc8b3b)))) (q (q (q (w 0x14f22cfc0d9083d 0x16862488857031e 0x4a2f2c2911015 0x24032401388b2) (w 0x238426781728c03 0x184e1ad86d6899f 0x171c0618aeb0709 0x208c517854b0faa)) (q (w 0x5c411045c787a6 0x18d60e182228c43 0x2802272c4e510ad 0x4c373474785de) (w 0x1ea628285508027 0x16cc30e80fb0bc1 0x153a2f0c5a70b0a 0x45c09547a98f52))) (q (q (w 0x20561d68a0c8fd3 0x1c4a41ec8670d7d 0x1c12444c70f035e 0x1af246fc701035e) (w 0x7d248bc6af0bc6 0x6c2064c0c70192 0x12d426387350b42 0x1fbc3db85570ab6)) (q (w 0x19fc33e8b810f4e 0x1c9a0d8c6e50a3e 0x2c0c0d887230f4a 0x2a7455c41b18026) (w 0x1cdc3d28b028b43 0x6c60d8873d0026 0x2a8a3d2ca81048d 0x81c1eb876112f2)))))) (q (q (q (q (q (w 0x1de45ab8094927f 0x231c11f89790202 0x230c2a5854f0816 0x5c1d3893f0f4a) (w 0x4c2bd845d040e 0xb43eb40958362 0x1c8c35c872b0406 0x92c503402d9682)) (q (w 0x19f43d38b7116f6 0x25e42a68199066a 0x1e945a083d70ec2 0x25e43bc8956927f) (w 0x152c2a788c7047e 0x2543d2893f1186 0x2560d880130af6 0x154458e805f0ea9))) (q (q (w 0x19f43d38b7a8ef3 0x1d84094851f1406 0x223c586495787ae 0x19f43d382c71477) (w 0x255c2a7823f0a3e 0x25924abc7a5040e 0x24fc2a7823f1476 0xb428f867d0f4e)) (q (w 0x15ec3d28b4112ae 0x4c22e813f012a 0x11c4075402d8362 0xb437140958146) (w 0x11c63d38b50805b 0x24fe1eb8ac30a99 0x153a4abc1771435 0x16d63aa83d90b6a)))) (q (q (q (w 0xc641878b570709 0x153c2a5823f12f2 0x177409a496587a6 0x74c08481230baa) (w 0x1dbc27c875f03a2 0x147c3428a1f0cda 0x1cc4256847b0e76 0x4fc2bd87a50e6e)) (q (w 0x1ca400981b108ba 0x254c3a54013805a 0x13e2016c4b909e2 0x19b425c8441035a) (w 0x1c416041098ede 0xf3a0d6c409001e 0x27120d8c5631496 0x5ec0d880db1556))) (q (q (w 0xf9c21782ef08ee 0x1fa400984cb161e 0x2c622eac4591276 0x132c1f38357116a) (w 0x17542eecb0f1276 0x4c22c893b0fd2 0x1cee02b800e8bab 0x924217812b03f2)) (q (w 0x2c3a4a9c93b085a 0x254c51dc42f0256 0x175622c85d51276 0x23cc4a9c3b305a5) (w 0x11dc0d889c5119a 0xf9c217842d05de 0x24ec04680130996 0x6c628484590032))))) (q (q (q (q (w 0x6c4012820f03f5 0x24ec00987e90bba 0xbbc54341fb88b2 0x24ec00983e70362) (w 0x11642ea81fb1476 0x1c400741b19276 0x17562b887a483f7 0x2dd20d8c0130362)) (q (w 0xa4217823b12ae 0x17760d8808d0296 0x3a51ec20f03e9 0x5f45928a4b85ea) (w 0x3ac4d982591652 0x9401180a30482 0x6c400984cb0bba 0x17844ee86c28bbb))) (q (q (w 0x1e641c585e30172 0x1b0a2f0c35b0aee 0x10cc2f180b913b2 0x1f2c2f0838b0522) (w 0x19143db864d0dca 0xe2c54d44338f5a 0x27142bb83e90f32 0xd6c21986e50496)) (q (w 0x15c31d81fd0db2 0x10b40d6800f006e 0x19fc3db864d09de 0x18b4342876f0b2a) (w 0x166434386450cfa 0x4c2ea851f0d12 0xa421781830bba 0x1b5c04681b10296)))) (q (q (q (w 0x10b439d81f68297 0x17862178129040e 0x9241778b571639 0x17540a585e10052) (w 0x52e2ee81b10026 0x2334479850912a5 0x92600989c50ad2 0x102436c84330dad)) (q (w 0x1dbc31680470792 0x1a1c31d85f70b2a 0x83c58b86850cfa 0x3c01b8205066a) (w 0x13bc21682490496 0x19fc2ee81b1011a 0x10bc0c185d50a3e 0x116400c80130996))) (q (q (w 0x1424543414b8296 0x52c01482ef10e6 0x17740d8808d0026 0x1b6449386d68297) (w 0x19f41f480670c5a 0x30c28f83c90096 0x17c0d681f9001e 0x6b6011812b0026)) (q (w 0x6b4007805b12c5 0x10b40d8842f08b2 0x178c375414b8296 0x17c10741ad8e26) (w 0x3ac52789ff03f2 0x125c24c88e1047a 0xe3c4cb890a8363 0x1c41f481ad0dca)))))))) (q (q (q (q (q (q (q (w 0x28402583c900ce 0x19f43db862d001e 0x159a11ec05f0cfe 0x10b411e42498812) (w 0xb4c3a982b6847b 0x641d9842d0536 0x10bc124851f047a 0x141c23c81b11476)) (q (w 0x141424b849911c2 0x4c2ea84cb0296 0x28041f1414b88b2 0x158c3c88b348363) (w 0xd211ecb770026 0x92620783bf16ba 0x23411e80db138a 0x2d5a11ec013085e))) (q (q (w 0xece1c28a151496 0x8f42b38b670491 0x132c21781b10766 0x4c0a5808d03d6) (w 0x6c40c680288363 0x2d320c6c14b03d6 0x11640c641b18046 0x286a0a5c14b039e)) (q (w 0x159a0c6c0ab114e 0x262c1c241cf8996 0x1edc5a286e4847b 0xece28f82498cfe) (w 0xf8e0a580130ae2 0x10ce20480f10581 0x147c33f87b71689 0x1d8224bc6e50296)))) (q (q (q (w 0x127c3d444998942 0xf8c24b8499109a 0x24ec49643e38026 0x20ac37244978ed2) (w 0x4c33f85710a0b 0x141e0a5851f0dbe 0x1b7a24cc499157d 0x141433f414b8296)) (q (w 0x141c1f184990a3e 0x52e371814b0026 0x15a21f1cb670069 0x15c40e7449989ae) (w 0x2aec1df8a2e839f 0x95c57045058386 0x8f611e83c88a0f 0xf241c280ed1315))) (q (q (w 0x175618683ce8a13 0x3a071c0e30069 0x8f22eec25914ca 0x3b42b645e18f1a) (w 0x298415388548f1b 0x298a3e5c2c11676 0x215629d853f0462 0x229e33f88738f6e)) (q (w 0x10cc3bf8a950069 0x229c28f490b8392 0x15aa453c6e50296 0xd1454a490b9216) (w 0xc401784e6938b 0x27fe0ad82f893bb 0xf242f08a2116b5 0x4a459945e187a6))))) (q (q (q (q (w 0xf3c23687610a92 0x29a400780490792 0x10b416088cd085e 0x2ccc12d4a2f8f4a) (w 0x292e094856d1477 0x7cc02b815912a5 0x282c216800f03f2 0x10bc525803106b2)) (q (w 0x151c2a48129011a 0x1e94009876107ae 0xbbc23684f492a7 0x254e5178953078e) (w 0x1d1636b87450db1 0x229c2f0814b12a5 0x1d401a45e18026 0x1b5a4a9c2c116ea))) (q (q (w 0x1d1428c81f91452 0x10bc4a987458e7e 0xf4c3b082450252 0x178426e84db114e) (w 0x11ac27a4a2f8026 0x229c51783c705de 0x30c014446b8bc2 0x11ac22e40c38342)) (q (w 0x12b4502446b8296 0xbc405683ce8bc3 0x2332056c0310016 0x228c03b42f18866) (w 0x10ce16087cb074e 0x15423e5c0311629 0x151c51d48a3918e 0x1d842b388cd05e2)))) (q (q (q (w 0x4a41e980130e8a 0x11744538761048a 0x12b438742f18296 0x1c3c5028a2f8e16) (w 0x1b842f086dc9477 0x147c33f865d0dbe 0xbc42f0c3c705ba 0x1bc2178c14b08d6)) (q (w 0x27142194a4b943e 0x91409487448867 0x1d841eb83d90866 0x1174453801307a6) (w 0x52c23582f113ba 0x4e0a5846b0bc2 0x1ada178c3d30479 0xd0417c443381fe))) (q (q (w 0x74425c866688d7 0x4e00986e28bc3 0xf222edc5db0245 0xf3a333ca2116be) (w 0x230a35bc3c71522 0x12fc383474587a6 0x2bcc40348a78dfe 0x298e22a8012949f)) (q (w 0x249407e893504e9 0x1b044ec858303aa 0xd6c28d81e903ce 0x1b6432784350522) (w 0x19142cc82758716 0x1a5434c869b0c9e 0x121411889970bc2 0x1b5453186d70dc2)))))) (q (q (q (q (q (w 0x1c022f0c01308b6 0x1b922a1c70f0a86 0x2c1437b45e18bc2 0x72c0cd81e4926b) (w 0x2d3c239847504ba 0x10bc35b8953027a 0xe5415382ab0582 0x2c2209ec013074a)) (q (w 0x1784531813d13ae 0x18ea0cdc01308b6 0x27fc58541cb969e 0x166c29581cb085e) (w 0xe5435b82ab054e 0x116c00983a50582 0x17840cd81cb8026 0x1744e8419b8dca))) (q (q (w 0x90e1d5824283cb 0x21ec59c425d8026 0xa5c25481a50346 0x298c12e808d0532) (w 0x2d04256873084bb 0x254e4eb86e48bc3 0x66c531825d1612 0x275e02e8b7484bb)) (q (w 0x68c4ffc87b001d 0xa6414b84a9034a 0x90e2178243011a 0xca4133878705c9) (w 0x1a7c256892304fe 0x1b7c370874910fa 0x1a5c435866d0cbe 0x192c37285410d2a)))) (q (q (q (w 0xd6450582d28a83 0x1f2c52b4749815a 0x2c2c3c3c56b0ace 0x15041158749001e) (w 0xe0c00c83d100ba 0x2340d88b7706fa 0x9740e582430946 0x4c53183b50756)) (q (w 0x4c22d819b06da 0x72e18d84a88337 0x153a0cdc19b0db9 0x1d845654243893e) (w 0x1d7212ec5750942 0x19141b08041124a 0x4bc14f86310a36 0x21b431986a30d4e))) (q (q (w 0x94444783f506b6 0x121c37386d7096a 0x157224fc6d90912 0x1b9c36c84b507ea) (w 0x127e36a86c1093e 0x66c12e813d0dc2 0x11ec337413d8026 0x157623d88648a83)) (q (w 0xbe401283d716a9 0x1adc1ca828b067a 0x1b8424f82c1074a 0x4c0cd825d027a) (w 0x4f6009845b0dba 0x1d844bc81a30a99 0x1e943c3449f87ae 0x4f42b7825d0cdf))))) (q (q (q (q (w 0xb4a09ec19b0026 0x1d545b9452f8a5e 0xf241be80c1011a 0x23141e985290702) (w 0x4e009819b027a 0x1ca209ec3f5100d 0x66e3768727149e 0x1c14383813d0df1)) (q (w 0x1b640eb89828e93 0x15da436c6e70dca 0x1ca45a986b51296 0x1ba2376c6ed0e4e) (w 0x13bc3a4c86d0e92 0x14643b681f490db 0x252e1d2886c8edb 0xf9c0678b69161d))) (q (q (w 0xa9c40f897b0626 0xe5449d8a9f13fa 0x21b4009894b0a6e 0x7f410586ec9297) (w 0x25ee1d285370ddb 0x66a106c20d0a6d 0x252e4a5801312f6 0x25ee02380c100c9)) (q (w 0x30a527c01310dd 0x25ec0fa81f702b6 0x21b6527886c8187 0x1e9c3f08a4f0e15) (w 0x1ca45a985770d1e 0x66a436c86d0e4e 0x1ab20cdc4ef0e92 0x178c34d8599127a)))) (q (q (q (w 0x25cc1cb47498dce 0x252c10583c9074a 0x14ca0cdc19b10da 0x21b60cd85790026) (w 0x24d40fe820b0e91 0x66c43686ed0dca 0x1bb642786ac8337 0x2d1434d85990daa)) (q (w 0x7f412588030416 0x15cc2b580130a66 0x1b620cdc6e50336 0x215434a851b06b6) (w 0xf223a4c19b0dae 0x7dc436c1a1153e 0x1db40618371009a 0x1a5431387490a32))) (q (q (w 0x21bc0cd86d710aa 0x4c29b83b10026 0x166408482748e93 0x1a6c242864f0c8a) (w 0x8c434a86970d32 0x1b5c118c8550dc2 0x297c49442758daa 0x27f4009827514b6)) (q (w 0x1b740cd87490412 0x237c383419b8dca 0x1d263e5856c84eb 0xb6416d8285068a) (w 0x178c4e1893c91bf 0x24f612e819a926b 0x66e0cd856f0cde 0xfd420f80ff0d59))))))) (q (q (q (q (q (q (w 0x19be44786a70c8a 0x273a447c30f094d 0x82c402494b853a 0x270e0cd86e6900b) (w 0x22f414f8583142d 0xe340f381e90846 0x18c428d864511fa 0x23bc35186a70c4e)) (q (w 0x1c3c35c8a7901fe 0x1bc4391870115f2 0x1b6425a866e8847 0x108c36a86dd0cdf) (w 0x1ff44e1819b127a 0x209416d419b8026 0x14dc35b89fd14ba 0x24f40cd83a5072e))) (q (q (w 0xfd4468419b8026 0x94c263855e8847 0x24f625b874a917b 0x4ce25c81330881) (w 0x1f324e1c3f71331 0x9da3e6c24f01f6 0x9340e884fb0836 0xe41fb802d1266)) (q (w 0x1a14336867f0f5a 0x1a1c322867d0c5a 0x428f86890b32 0x4cc2bf40018912) (w 0x24ce2c285a70e96 0x26aa4e7c1a513f1 0xbfc08749ab85fe 0xbfe1e9837c821f)))) (q (q (q (w 0x17823c8c7911441 0x8c26745e1887a 0x260e1088982899f 0x2dca4fcc4091525) (w 0x9c0bf4a1786f6 0x293e0138ab082ff 0x2c2400c2a11001 0x2ac11a40b19506)) (q (w 0x25604a8028846b 0x2422285c50b06f9 0x13bc2f049098982 0x296e1ae83bc8bc3) (w 0x2d0a52fc20715cd 0x8043d14a63885a 0x2c600480b08f47 0x22ea53bc31506b1))) (q (q (w 0x1e2245dc4550762 0x23ec20c80f301d2 0x3a61d8801708b6 0x34a079c5730931) (w 0x141457040d38142 0x281442182e48933 0x2a061d887c88a0b 0x1664079824b0dd9)) (q (w 0x1b945a2869b006a 0x1a6c2cc86ec9507 0x143c23c86e5132e 0x15a4125825b037a) (w 0x14cc0fe8a830996 0x10342b988bb08aa 0x143e12e819b081e 0xfa437288070dcd))))) (q (q (q (q (w 0x143e0cd850f04ba 0xec435689930bc5 0x8c637282310f92 0x15fc07f85bf00a9) (w 0x7a40f38925083e 0x1914431885906ca 0x1a6431386310a36 0x1bb61ad85e30d2a)) (q (w 0x1edc2f788690ed9 0xfa41184a838f5a 0x276a118c19b0a1e 0x210c21b81e9124a) (w 0x19c4327851b0c8a 0x18cc432829f0cd6 0x1b0423d84ad06b6 0x1e943f586e10dbe))) (q (q (w 0x8c41f4856f0db2 0x1b9a118c50f0336 0x1b8407486338cde 0x66c36b850f0462) (w 0x1b9c2a086de8cd7 0x10b439d863a8cdf 0x19bc319820b085e 0x8c442286e10d82)) (q (w 0x1b5433586d70a1e 0x90c42642318dba 0x90e2b884a10ec2 0x1b8a287c42f0ccd) (w 0x24c428242318462 0x12b4328865f0212 0x151c5ae463388f6 0x14da335c3bf0ec2)))) (q (q (q (w 0x1532337c3b108aa 0xf5c1ec8ac30faa 0xa52426c57513ea 0x24c621f8923053e) (w 0x24ec0e5821f08ed 0xbcc26d8751079e 0x2352543c40d01b6 0x116c10648d585ea)) (q (w 0x103c46a85dc841b 0x2a408c85dd805e 0x274405589b29523 0x2a5612c8a909527) (w 0x13e249fc93f0a95 0xa0c2c24a9b83a2 0x2bf44d280348507 0x269615e857316ce))) (q (q (w 0x17e627c85f904f1 0x2a7620782590ad5 0x60254fc29f087d 0x75408d4ab18366) (w 0xa405189129577 0x7b40254abf9402 0x24b405588f51226 0x293424d8094925b)) (q (w 0x144c0fa40958ec2 0x29941e7821b05de 0x1dea24dc0ab15ae 0x1bf20e5c4a90396) (w 0x255c007427584ea 0x286a04ac23f012a 0x6863cd812b0342 0xfa43d38b510dcd)))))) (q (q (q (q (q (w 0xbbc42c83cf0c46 0x144e0fb8a03009a 0xbbc02588f5079d 0x1dee0558a0103da) (w 0x88c34188e304c5 0x684289877b031a 0x9d405587eb130a 0x10bc04a8579001e)) (q (w 0x9d628e8231085a 0xd2289c56f0f49 0x144c5438a93152a 0x9d628e823104ea) (w 0x1be02b806f0095 0x2ac02588f50469 0x286c471849a8a27 0xc4037851303e2))) (q (q (w 0x1a545b041f18156 0x1d9224dc8590c4e 0x126c36b476586b6 0x2bdc3bdc04d0456) (w 0xc403781f10a26 0x2dd4055820903ba 0x1474118827504ba 0x54e0a982d483e3)) (q (w 0x54c0fb804d0935 0x23cc11585110dae 0x88c40f89cf06a6 0xd4592824114ca) (w 0x10b40f884cd04c6 0x2dd4055820908ae 0x1474118827504ba 0xf3c17780ea82a7)))) (q (q (q (w 0x2ac0a9868302f6 0x147411881dd16ea 0x1d1c1e740eb84ea 0x250a0a9c0ab031a) (w 0x7c60a988e30ef6 0x273c0ef84550a21 0x2c940d982230672 0x54c0558263006a)) (q (w 0x3ac5ba81f1099a 0x9d428e823104ba 0x8c45ba81530d06 0x2d9c55540eb8a3a) (w 0x3ac54985731006 0x14741188275085e 0x8c3cd882e81d7 0x7c64898227004e))) (q (q (w 0x25ea120cb410abd 0x1d8448982ed01d2 0x82457b81f50252 0x10c428e8231047e) (w 0x150436240e981d6 0x9d638087070dfe 0x27f4296852b05b1 0x9061fa824085db)) (q (w 0x216431187a70dce 0xd64176863b009a 0x153413a82630066 0x281c01381a30496) (w 0x28c5b2879b0256 0xa3407481f10152 0x8c411f85fd0862 0x2d42074c0eb0a3a))))) (q (q (q (q (w 0x15e43f5427587ea 0x1e9c13a86e685db 0x192c372853b0d1e 0x902074c0eb01d2) (w 0x454503824b1096 0x11e44638b65023a 0x8fc0758009149a 0x906074851d0462)) (q (w 0xf643b0812716c9 0x90437342758012 0x1474118823f04ea 0x13ac39a40e981d2) (w 0x1a943db866d0a76 0x2d041fa85570d42 0x129443242418c96 0x1b4c2f082759052))) (q (q (w 0x1ca439b873d0e62 0x3a432582ed0482 0x286c5b240e981d6 0x231c3b0849f0332) (w 0x8fc2b7854d0a9e 0x11040ae84f88483 0x193c435866d0f8a 0x1b942a286950d2e)) (q (w 0xbb625686de82bb 0x1b74104845b02ba 0x904325822b0dc2 0x147411880eb01d2) (w 0x25ec080878882bb 0x244c01280a900fa 0x2bdc0fa8129157e 0x3ac28e823102ba)))) (q (q (q (w 0x574566407d8412 0x150c39a407d80fa 0x18cc32289c282bb 0x1a5c34c8291069a) (w 0x12b444a847d1152 0x1b74372835b0dbe 0x3a4120864b076a 0x1b84075851d0462)) (q (w 0x115e256827486a7 0x1c0437f87050d8a 0x192c03e83530dfa 0x147411880e90482) (w 0x44c41a407d81d6 0x16ac2d385ad0c22 0xe344928041053e 0x18c432e864506c2))) (q (q (w 0x120435186a10d4e 0x20042ab87950906 0x1cf457a872f163e 0x13241c640e986b6) (w 0x75c3178641117a 0x123c24883f51506 0x3a61ad80e911d6 0x134089c75b03ed)) (q (w 0x1a54327862710b2 0x43c3c941d78a76 0x75c372410f85ca 0x8441da80e981d2) (w 0x824277851d0462 0x1b7403e825d01d6 0x9062b988b683af 0x1bfc38283f5030d)))))))))) (q (q (w 0x75c37e8707114e 0x1f412e80eb0482 0xb9621186de83af 0x1b4c35f805313b1) (w 0x2164148803d05ca 0x189c3d3886311fa 0x14ec34a868f0c9e 0x3a410588f714d6)) (q (w 0xed436e86e506b6 0x3ac28e82310422 0x75c03e825d09de 0x1f428e8231134a) (w 0x29c6d90dae 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4371110774355148348107997157254321362515959827),(3,224854557343762),(9,1049465171914481850),(16,224855228514332),(22,118487717339029338749460558),(28,1540282755445858323),(41,1121522765751042260),(44,120960574496915),(54,2877899257575834312722),(55,87421510426771),(65,1261038683667202056),(69,6789163015433339715732),(70,129758010237125),(72,27650097273),(73,65289890294403826093072520),(74,9335110967619009077410),(76,12765570287405265018909),(77,4612194985665601642526),(79,986400480124199067),(86,8191340770857976283292),(88,9335034398176925941915),(92,102770500975310554949681181),(93,1441185969377509405),(95,37781809897339770271678492),(97,9298113878537547243672),(100,12349350045),(101,66801121355896757796634760),(105,66499000599473590805627027),(108,210015244001311),(109,1148547112294277310),(112,8388976681),(113,113261375922331),(114,7969822187946138304648),(121,1148554810351927471),(124,1463712762936172569),(132,1914091971288031279),(135,56831190270017210751710125986941542466),(137,195725418987628),(140,1058450378587398298),(141,4685981960860928294960),(143,871543641048187121610701242396),(153,1612350795918204963),(155,71938096822548198619160739),(158,69827377684539),(163,3992318001811002084079546990054010034137038866),(165,1117025214377279707),(169,1058467972921122963),(170,128105722486932),(171,8191345281054807646380),(173,138552223965370),(174,623994323245169824548231020564),(181,104576031423285595711430699),(182,229260523446379),(185,8781713157803979694253),(191,104466155413652),(194,1342104578082299938),(195,572025879535640670),(197,11216124833512066236456),(198,8670969634169906749587),(203,95119232762004),(205,9187514498682141180090),(206,9408974521053518610622),(207,77380144857964063808143528),(208,8080516169785152913555),(213,10404224894390134603803),(214,1711506411228708950),(215,69827377897575),(216,120410819035293),(217,104466155413658),(218,1720571878760570927),(229,9298240007367009075354),(231,1148557009375551710),(238,1085496715363328169),(240,72544109294885952004866184),(242,15772328085),(245,1085496717511139533),(248,5050899411327656751144079579103378),(253,968380583385440407),(255,12988021098945280852044),(258,92369178271801),(262,136903694557337),(274,995399983804268701),(280,8486488679886760657016),(282,623988883263422019092392083603),(286,67103500542409780936261790),(288,140204444623017),(289,140204713058523),(291,140754468823260),(292,207274855186618),(302,139104932995291),(303,1121514519010992287),(304,1053962722549948575),(307,178126521458757),(308,69827377963095),(309,1751970081485447198),(310,1612358492499927119),(314,4612194985665668931625),(321,1770108172972425260),(322,1035945575865442501),(323,8191345281054807646370),(350,1148554810351902895),(352,128108004565142),(354,8892402629996254372016),(355,14094366441083222614110),(357,837759701248860306),(374,128650444660839),(376,76472749431399451878441118),(383,1139531116745236676),(389,1720503709039648862),(402,12988021098945347944480),(403,210015244394575),(407,114852638899377333298782252),(409,210015244378174),(410,25234178169),(431,216059739791394),(432,1540300897388240918),(434,1540282755446251587),(435,25569247264),(442,9372026984762365960366),(447,76170997591842810142089363),(453,195721459048525),(465,120960709206169),(473,138554170097785),(485,112162736734356),(495,138553297944788),(497,9445881516150119317662),(510,1540287703517159503),(514,1860056470931521615),(523,76774833298840820796080278),(529,1720444883825385559),(537,128653061865505),(555,4612194984566090162217),(565,1076488967493869762),(568,1860118602935427166),(575,563010433741979690),(585,25300672537),(587,623992510151619887962097205395),(588,5192928284428313665725437084131503),(592,140754468872365),(593,138554573168874),(615,1085496716369977517),(625,112161730027669),(626,103364026114156),(630,68726657941564),(634,139104060408012),(640,131407344656581),(642,60154788164160925385088920266708992066),(643,1148557009375158447),(644,67103500542409780936302778),(645,70730757621106484413374650),(647,1058467972988493983),(650,423385099720196116),(653,28253503538),(658,544985588395606036),(663,75264229390606602075578504),(672,572019282264178729),(686,1657386792662163497),(699,1711494314721255526),(703,213859441066002),(704,8121057348),(705,216058464321554),(706,216059135492124),(707,218257487577106),(708,220456510832658),(709,222655534088210),(710,220457182003228),(711,224855362748446),(712,27985420396),(713,572019282264227881),(714,3481897),(715,207263646760980),(716,3547457),(717,1153061707239186583),(718,102816686645417),(719,1720568580225613855),(720,8744752106866795282580),(721,3318025),(722,3350793),(723,213310356422684),(724,2878034374362090684444),(725,217708402933788),(727,222656205258780),(728,3514715),(729,213860246470686),(730,9445872506752915431611),(731,217708537167902),(732,9408974521053518610654),(733,3383643),(734,995412628859224228),(736,3252501),(738,3350805),(739,1153060609002791125),(740,3514649),(741,3186971),(742,3219739),(745,3416379),(746,999920628009640090),(747,3252517),(749,1841996439535001634),(750,631425591033135778060691587231),(751,3252519),(753,25502392379),(754,66526158405699),(758,3416411),(759,27985068082),(760,3219787),(761,195720317870121),(764,34156213174231239150141472),(766,15705358483),(768,954852741670437013),(769,3252549),(770,3318085),(772,3187015),(774,3252551),(776,3187019),(777,14227791955),(779,10441334570166161858626),(784,855787295844196525),(786,9445818463005819003055),(787,3449173),(788,1724940783850954777),(789,25703686200),(790,3383639),(792,3449175),(794,846779546028302490),(795,136904701550776),(797,101166345371796),(798,544997681479884825),(802,3514721),(803,7969952807728964640918),(805,138554573144173),(806,3416421),(807,3449189),(808,3481957),(809,1121518367436087494),(811,197370860912702),(812,66527836299334),(813,3383659),(814,3416427),(815,3481963),(816,1148531167496462510),(817,11275534393),(818,3121273),(819,8670969634721742733471),(820,8228243272802927886523),(821,636378258548796863727881904303),(822,3481969),(823,136905372401817),(826,27716632626),(827,12617973923),(828,122609909031058),(829,7969952820925654655112),(832,8120942617),(833,139652943757487),(837,1711499815500619836),(838,1134990677303566430),(840,15905824889),(841,1004404981955256466),(846,8744810636617775857818),(847,13355951675504417628234),(859,999919527357005975),(870,9298212957727201632350),(886,563001636306985019),(893,981902380738797652),(911,139652608213087),(925,106663500783765),(927,12617809977),(928,11275280441),(929,118761551593625),(930,1153060607727722709),(932,1148548761763045562),(933,215509513912350),(934,31132717844412317951049746),(935,127008492937429),(936,1148538865957069002),(937,1148547112361484495),(938,139104127639708),(939,4132435506966810705950),(940,3137657),(942,2804202360970796040210),(943,1612350796187099174),(944,139103053766828),(945,3137877),(946,423386199433461780),(947,66527701794872),(948,999920078253678739),(949,1148548761293119647),(950,1531327239747706931),(951,3481959),(952,3088741),(953,1148557009375576286),(954,1148557009375445199),(955,9334908288042316177562),(956,9335110968168362090649),(958,1148554810352320734),(959,131404995747998),(960,1117009818194084004),(961,1630371791967707210),(962,1630365194897940522),(963,77380661375806427918745786),(965,1121518367436087446),(966,1148548761762652315),(967,3383655),(968,8670969634170376544442),(971,3137879),(972,13209409044479287640143),(973,11476992165),(974,8120729636),(975,66525017341988),(976,1148538315932745878),(977,544997684701659177),(978,140754468823259),(979,3383679),(980,1139543212514050236),(981,16711868585),(982,3416405),(983,27918278712),(984,986406529182982294),(985,210015244476478),(986,210021687222334),(987,3416445),(988,68727597400120),(989,1058466323385409690),(990,15704399981),(991,139100973129882),(992,227057674731582),(993,1540282755445907475),(994,195721459277860),(995,139652943569070),(996,16711876777),(997,13893099706),(998,544968544220545055),(999,3449209),(1000,230905831211037),(1001,136903627808937),(1002,139104396091548),(1003,572023680512278584),(1004,1153058409979633880),(1005,113262516822174),(1006,25703464992),(1007,69827109437502),(1008,210015244443710),(1009,1612358493171146790),(1010,1612358493171146822),(1011,193520154107936),(1012,11544101029),(1013,17181909161),(1014,14094366432287129591914),(1015,1720444883556876367),(1016,986392784549527699),(1017,544982288719872020),(1018,25502392433),(1019,8191340768109130113186),(1020,190221619224602),(1021,229256563925051),(1022,16712007833),(1023,140754199969945),(1026,136904768675993),(1027,69827377741883),(1028,140754200207513),(1029,66526158405700),(1030,3448953),(1031,69827109306430),(1032,3407993),(1033,8389599340),(1034,14765695129),(1035,127008022667414),(1036,122060220801174),(1037,626464763342033320286784798878),(1038,77380144830941916288123055),(1040,1139543212782493909),(1041,1153060609002741948),(1042,14228742341),(1043,1153061707239121071),(1044,25502392427),(1045,27985420395),(1046,8389599339),(1048,1261038683667218440),(1049,193520355377177),(1050,896368328881499156793367478314),(1051,1441185969377484837),(1052,351322555464122401),(1053,195720653922372),(1054,1585406717012721758),(1055,208915598762044),(1056,1139547611097522360),(1057,195720251088973),(1058,17046167611),(1059,1720444884228071511),(1060,1612358492768493638),(1062,1139547611097424059),(1063,11806479191216354689049),(1064,11806488197316097802265),(1065,210015244476475),(1066,208923316928637),(1067,8121057316),(1068,186922815889428),(1069,140754200363177),(1070,140754602934383),(1071,963886877013434452),(1072,193520154107984),(1073,186922815889476),(1074,1657386792662171689),(1075,23623090201),(1076,25502916733),(1077,3449191),(1078,76170517976482599773970586),(1079,136904768676024),(1080,1121523315238371464),(1081,229264282042493),(1082,140754200436951),(1083,69827109437531),(1084,1117009817992757397),(1085,117110606168211),(1086,1612350796187099206),(1087,27985420401),(1088,3121505),(1089,23690453052),(1090,68725785460768),(1091,68727597793336),(1092,9298239994716450775126),(1093,1153061708514443471),(1094,572025879535648855),(1095,1080994218401947820),(1096,68727597834296),(1097,70730351788226115544768659),(1098,208915598811243),(1099,23622975513),(1100,136904701313177),(1101,4685981958111276613694),(1102,140754200355031),(1103,4685981958111276711986),(1104,1148557009375518942),(1105,9335133493865227976861),(1106,193520355221533),(1109,1657386792527724585),(1110,25503309949),(1111,1148557009912447198),(1112,195720653414436),(1113,128656686538949),(1114,1153061708514156719),(1115,140754200436905),(1116,1053944575775555645),(1117,140204444623001),(1119,139103053717676),(1120,9445872488058130366619),(1121,1153060607727730907),(1122,9445872513348911407290),(1123,131957302050973),(1124,4612194985665668546601),(1125,981901272838471763),(1126,1148548761561784510),(1127,1058450378654703779),(1128,1720444883825385566),(1129,1148547113099706558),(1130,71032583243129772234465454),(1131,1720507014755377246),(1132,1058450378654703791),(1133,140754602672223),(1134,130307832791211),(1135,5172588922630830329659188074463368),(1136,132507057873052),(1137,122608164495519),(1138,8670969634721742831774),(1139,572023679236948024),(1140,1053937981793312933),(1141,1144042956669296749),(1142,8117553799512148492474),(1143,210015244501051),(1144,210019204194398),(1145,1035950524204638402),(1146,122609909039255),(1147,15704498285),(1148,4169328977519896150044),(1149,1044957723593662600),(1150,186922681647181),(1151,459408398442840082),(1152,1270046982970499095),(1153,1022571721894742166133526904891),(1154,140754200355029),(1155,1153058409979633848),(1156,881451695461622613919794446364),(1157,633902377953708261365071405242),(1158,28790472784),(1159,1441214007192395801),(1160,2679109),(1161,8633923006041897058458),(1162,1153058409375523029),(1163,1711506409349382168),(1164,12175328514744127152194),(1165,1139547609620979860),(1166,128657827389637),(1167,1153060608599883932),(1168,9335110969269954240684),(1169,202317723713613),(1170,23623090205),(1171,1540282755446382614),(1172,9187523502032366895240),(1173,210030344265807),(1174,4746626129676129140690790772834451),(1175,1144031967324389459),(1176,7464813197139103896687627454808133),(1177,59485244978699422901676454855594704914),(1178,572025876112670745),(1179,32039412254177979615510556),(1180,8855473099851636269140),(1181,138553297895597),(1182,14462756321575989264414),(1183,1153060608667246779),(1184,120960977551519),(1186,2892123),(1187,9482765994899462119626),(1188,1540282755446382662),(1189,1044942874816946247),(1190,1139531116745236628),(1191,990910129816936596),(1192,120960709206221),(1193,138554572267623),(1194,1612349146650714147),(1196,208915598811213),(1197,1121528813870317752),(1198,4132435506966810689564),(1199,1720444884228071486),(1200,1697919189308506192),(1201,1116985077437497492),(1202,140754468692181),(1203,1715923141182242890),(1204,1558297154224300058),(1205,1720444884026613839),(1206,27985420365),(1207,15503736978),(1208,1892498),(1209,10403119255),(1210,2804103279580172009500),(1211,1153060607593390277),(1212,16980213949),(1213,116558635663509),(1214,117110606332057),(1215,136903493386393),(1216,25502392365),(1217,210015244443707),(1218,17181909145),(1219,14966595740),(1220,105015844126875),(1221,102265185853589),(1222,68726725165106),(1223,3136257265096450080786),(1224,136903694680233),(1225,25569247257),(1226,1139531116543770772),(1227,208915598770235),(1228,23623090207),(1229,210015244656719),(1230,122060220342422),(1231,1531271707766530077),(1232,1531271707766693965),(1233,8120844338),(1235,8389599292),(1236,12684599417),(1237,1486237360290619461),(1238,25502392397),(1239,856739739813442738857416294421),(1240,96721887745345894692323388),(1241,1148547110146531482),(1242,139654017310878),(1243,1612349146651156559),(1244,9482775010346799063275),(1245,8781695141206178521257),(1246,186923084324884),(1247,1139547611097522392),(1248,139100771614868),(1249,23623032863),(1250,77077839544019371282784442),(1251,188022595969046),(1252,1148557009375445182),(1253,1720444882751512638),(1254,25301065757),(1255,15906611389),(1256,1925266),(1257,1058458075168858268),(1258,188022595969094),(1259,129206911778965),(1261,2804202359321729925138),(1262,1080995317913796767),(1263,9150562459341049634953),(1264,72543519098171279722184840),(1265,1121499672852316308),(1266,8154442768665032343698),(1267,102266259726501),(1268,851282594758877330),(1269,131954080358574),(1270,7859033635463355334792),(1271,120960776315037),(1272,4169315483214023999516),(1273,544997684500004920),(1274,1153060609002799291),(1275,572023680042491989),(1276,9408825884121323061434),(1277,3137883),(1278,16711622793),(1279,959373385875620002),(1280,13691756731),(1281,112162736898212),(1282,1630365194897940554),(1283,139100973129898),(1284,12483272765),(1285,126458200178887),(1286,120960776315033),(1287,2924887),(1288,990912328102273171),(1289,14228750533),(1290,120960574849171),(1291,8634062631925674623125),(1292,195721459228708),(1293,986391685037899923),(1294,1441211808303480877),(1295,66528037658660),(1296,1058467972988494019),(1297,1720444884228071483),(1298,210015244574767),(1299,986399931912011934),(1300,671102870636609592),(1301,16711852201),(1302,136903627448473),(1303,8855473100950074122326),(1304,1747458785142210588),(1305,25233924137),(1306,210015244632155),(1307,210015244501023),(1308,25636626463),(1309,109416642148224890116423754),(1310,1116996072956428436),(1311,210015244443679),(1312,11073953900),(1313,90717830389867),(1314,195720317820963),(1315,140204444623061),(1316,117110606168217),(1317,8855274891438910292004),(1318,139104060407995),(1319,140754468315284),(1320,117109331099801),(1321,70124745022643199228035208),(1322,8560262144282265665672),(1323,8855513644349823500479),(1324,1153061708111732943),(1325,1558295504554115098),(1326,16107839691),(1327,1139528917520294041),(1328,102265051635863),(1329,129202952257684),(1330,9298158932676165722259),(1331,8191340768108593004690),(1332,105015844126871),(1334,1053963822665654466),(1335,8376949636931952490052127621267486),(1336,614088385079247605873287659689),(1337,120960977461407),(1338,122060220833999),(1339,131957301846222),(1340,1144046261109653599),(1341,1148544913472209071),(1342,119860459299015),(1343,1153060608600015004),(1344,16711491737),(1346,71939794188730202729169068),(1348,1148539963388158127),(1349,86871620378773),(1350,8191327264454657376405),(1351,3080440),(1352,631425591033135778060893118623),(1353,1148547112294113455),(1355,999917328065085586),(1356,9187518994583777738920),(1357,1657386792662171695),(1358,1153061707037761695),(1359,1612349146651091011),(1360,1135028614817333413),(1361,103366442459305),(1362,68727597391928),(1363,122608902406295),(1364,130306423758996),(1366,140202699612334),(1367,130304745775252),(1368,70729171052472615656767642),(1369,15503474834),(1370,9298154425777735008409),(1371,118211795779737),(1372,121510733455532),(1373,4685981960860928294953),(1374,1148545463832141990),(1376,1711499814158442582),(1377,139101912670395),(1378,65893504672012992762839186),(1379,1153061707843092655),(1380,96721961532322189530546236),(1381,140754468872412),(1383,1441214007326613529),(1384,140754468831445),(1385,140204713058517),(1386,10201538617),(1388,13135162773048992120900),(1389,9408974521053518479550),(1390,34155143051405231082799134),(1391,179775251775516),(1393,14351828114618972332050),(1394,8560244127685068505224),(1396,1531343734435389508),(1397,1053963273782206618),(1398,1144050659156230239),(1399,108208159095515022501929030),(1400,7822266256902535217298),(1402,1144052858179518559),(1403,136901815509156),(1405,13135216819544397938756),(1406,140201558532283),(1407,1878139599186640964),(1411,8633913988394127335527),(1415,14832402589),(1416,1135039063197163588),(1417,1148540515224240286),(1419,28254863416),(1421,9408897944465280712862),(1422,103365435662484),(1424,117111008805013),(1425,8855473085557985108026),(1427,8707921659766834151599),(1429,8191345281054606319778),(1430,117111210131602),(1431,77077655076579184211435710),(1432,8707709976289488486569),(1433,8707723493685574607012),(1434,9150544433944471027864),(1435,873787398487720084),(1436,15772172434),(1437,1148538315999994054),(1438,986394983572717723),(1439,8080592745273945858196),(1440,1080992568865448047),(1442,208922914275453),(1443,7748766872050261587590893558546460),(1444,7969952814328316182679),(1445,1612358492499599401),(1447,106663500767381),(1448,1720507014486941790),(1449,1035930177400258623),(1451,990912328102264981),(1453,1058466321975730331),(1454,9408902456310104449197),(1457,25302106172),(1458,9187433415193459392658),(1459,1153061708514418895),(1461,16107741309),(1462,16913400005),(1463,999919528095088794),(1466,15771910290),(1467,14295793817),(1468,3137899),(1469,210019204194414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6a03ec76310b1 0xbbc50840e991d2 0x24fa075c5491586 0x116c29841d78b6a) (w 0x14ec238868e85cb 0xbbc0e5847686a7 0x5ec50d8a010476 0x1eec2058035136a)) (q (w 0x3c1bf80ab02a6 0x14c217842d012a 0xa2c4b983ce8397 0x1b021bfc395072e) (w 0x11c636f86e11576 0x1b82185c30b0db9 0x14a23ec6df08f6 0x8fc33b4481945a))) (q (q (w 0xa9c007820b0937 0x1574365449f872a 0x68c52644a58e46 0x7cc0f8812b0782) (w 0x127c105823f0936 0x7c60e580530902 0x120616b828914a9 0xf3c1e4803114d9)) (q (w 0xe5c1bf897300ee 0x10fc25287208937 0x1a8c352886b0cda 0x127e3738b410616) (w 0x1dc1cc829d0f92 0x7c424d83e90816 0x17f41d281cb00a6 0xf220f8c1cb00a6)))) (q (q (q (w 0x25cc24dc3cf14da 0xaac1538985094b 0x1b9a264c395072e 0x1b9426483e906a6) (w 0x15e40e580530c96 0x72e02983a503e2 0xa741cc807116e9 0xd4e3d5805283e3)) (q (w 0x7c621781f10fc9 0x7c436f847b08e1 0x2d44351886b0dba 0x72c0cd83e90dc2) (w 0x1b9c02983a906a6 0x1b2c56786b483e3 0xc441ac447196a6 0x1e9216cc2d905ae))) (q (q (w 0x2431d85fd0a56 0xe6416c80771516 0x226c372829d074a 0x11c436a8251035e) (w 0x2d4435485990dc2 0x66c205840707d2 0x7c400c80530396 0x12920d7c6e706a6)) (q (w 0xe541cb837f0556 0x1a3c3d3830a8397 0x6fc0ef41f18a7e 0x89a0dfc5170a1a) (w 0x12c0f683118c6a 0x54c2058aa7006a 0xd4e217800f0156 0xdfe5b280a30621))))) (q (q (q (q (w 0xa3c0f884ed0e61 0x8ac50083571252 0x102c01a811706fe 0x17f4372843107d2) (w 0xaac15383530396 0x14dc4fe820b0902 0x115402983a5109a 0x219c48b41cb835e)) (q (w 0x1a9c32286a10f6e 0x7c640286e711e2 0x7c21bfc5770e4d 0x6bc029825d08aa) (w 0x6be0e5819b07d2 0x27720e5c3a51321 0xc43b582591522 0x1b8446486c083e3))) (q (q (w 0x151437244718dca 0x129621f86550f6e 0x1b2c39382750e41 0x1dc51684a50e46) (w 0x12ac544864b0456 0x95c54988cd14ca 0x15bc2b981f1006a 0xe5c14e82ab0b36)) (q (w 0x10240cd83a51676 0x2352029c053035e 0x3a0cdc02f0062 0x66c0548a650232) (w 0x1b9c4a986dc835f 0x9d6444870a83e3 0x58a252c6130db1 0x95c01a416393d6)))) (q (q (q (w 0x14dc16181608993 0x10ac2148b2a82c3 0x6cc3b044cd80a6 0x3c0558a650ed2) (w 0x13ae02984290856 0x13b6386888d0e5d 0x2a62286c97100a5 0x2de42ac4513855a)) (q (w 0x724274451788c2 0x14762ea889289d3 0x109c28684cd0156 0x5d411344cd80a6) (w 0x145e25785168a87 0xcc018826309d5 0x34450d44cd899a 0x34649d83e70302))) (q (q (w 0x13ae055851d0ed1 0xe3228ecab10451 0x89a2a2c6d9094a 0xbc28e455d8f36) (w 0x7143f8800e8abf 0x7043f8437586ea 0xd4224800f0aef 0x13a4224437586ea)) (q (w 0x14721bac3750fb6 0x3c05584e984c6 0x10a426683750066 0xdd602984270856) (w 0x147602581ed0a6d 0x2ac1c983910622 0xd0c00780350832 0x10ac21484cd06ea)))))) (q (q (q (q (q (w 0xdd6029844f00a6 0xe6429b80850031 0x21615783a50902 0xe461c983910a39) (w 0xe4422487db0aed 0xcc26986830622 0x13344b880ab09d2 0x14c22584270856)) (q (w 0x3d42af437586ea 0x10ac21383750152 0xd621bac053099a 0x2acc02943918626) (w 0x13364d887008727 0x29ea269c42b00a5 0x22bc06844e984ae 0xf3c26f82f305d2))) (q (q (w 0x240558769006a 0x346029837509d2 0x1432064c0c90201 0x8240b040d181a2) (w 0x166442c8ac882c3 0x20fc34a869b0c4e 0x14763b2870c8a1b 0x57428e850d0dc9)) (q (w 0x2ac03d804b009a 0x82c44c415d8c96 0x13340b685f48a1b 0x24b40ae86ff0e0a) (w 0x112414e81610a1a 0x6cc2b781bb0382 0x2a4c563822b0fe2 0xd418884e104ae)))) (q (q (q (w 0x14c21583930156 0x344206840907d2 0x346029844f06ea 0x3442b982bd07c5) (w 0x9642af40d186ea 0x234c215815d8152 0xdd4068840f04b2 0x31405640d180a6)) (q (w 0x299a056c3cf078e 0x128c046416d85ea 0x7061d582e48367 0x234169839106f9) (w 0x6425183ab05b2 0x15ac20481c11416 0xe0a15ec1c912ca 0x6ce298894d0366))) (q (q (w 0x2ae215ec8090579 0x142c0f681ef1666 0xeac29885350366 0x15a412b88c50946) (w 0x96a0d9ca47057a 0x159c2b4840f15fa 0x6ce0d98a4709ce 0x6cc2068b670f0d)) (q (w 0x641d5867a83df 0x69c08b8431130a 0x69e3a284a303c6 0x69c0f1c2090b39) (w 0x2ae40f7821d043e 0xcec1a083c7079e 0x2d9c2b585670efe 0x6cc0188033081a))))) (q (q (q (q (w 0x6ce50a800e834f 0x68c2de41ef885a 0x11dc50582d3139e 0x2ae41e883bf06b2) (w 0xe041448b20843f 0x70c10f828986fa 0x4c207856504b6 0x291c3e583ab0a62)) (q (w 0xd210fc1a7085e 0x36c20782bd89ba 0x159a172c56b0ad2 0xd0648a84091216) (w 0x87c4fe87ff0031 0x87e1a081a705ca 0x159a172c4db15f9 0x2a4c54e82e51626))) (q (q (w 0xd0606d803485cb 0x87c5498a9d05ca 0x1b720d3c7eb034e 0x87e37286e1160e) (w 0x265a172c4850dc1 0x1b5435680ff06ce 0x15cc2b786e505ca 0x14da172c1a707d2)) (q (w 0xebc1058743011a 0x2834030820b0b42 0xb961728391875e 0x1f2c12d87db14a5) (w 0xd643e580da8727 0x237c52e83c707a2 0x15cc2b78019043e 0xeac1728013034e)))) (q (q (q (w 0x2dac49440db9456 0x1b945158a5d0032 0x15bc06d878b0d6e 0xb9400981a70ae6) (w 0x54c00740db8722 0xc42ee4153881a 0xf3c2168b3c843f 0x1b7a172c40d05e6)) (q (w 0x1f121c8c6c108ae 0xe4436e43af8c9e 0xe463258a2b0dc2 0x2a4c21681530069) (w 0xe440a9c42f043e 0x69c2b780db0ae6 0x36e0d3856f0dca 0x1aba0d3c28505b1))) (q (q (w 0x13443be421f81fe 0xe462b98906850b 0x126a1f1c4df0e91 0x115e2b680ed0852) (w 0xf2c11d8195044d 0x142e21380da899b 0xbe424d802514c1 0x2bac1be42f98d6e)) (q (w 0x158c55980ab0cd2 0x10ac1d5844f0a62 0xb4228ec50b01b6 0xf4400783590552) (w 0xaa62758b2d06fa 0x1ec16b837b0095 0x3c106814f0156 0x2af4214813b1656))))))) (q (q (q (q (q (q (w 0x13a41548031055a 0x18dc215850b0a3a 0xeac06d844f148e 0xd644fe82da8553) (w 0xb5e1d5837d07a2 0xf04025850d11e9 0x18dc16b8a170702 0xa5c4b783ab089e)) (q (w 0xaa431b840d05ae 0x13ae06d844f148e 0x291c31b8b6d05ad 0xeac22785310ade) (w 0x36c27583e301b6 0xaa606d84270552 0x36c15484090e9d 0xaa61e9857c81b7))) (q (q (w 0x147a16bc05d0999 0x171a275c47b12c2 0x14242b6450b8ae2 0x1cd4502872e8a13) (w 0x1a2c3c188b88a3b 0x157e3db865d0a3a 0x15f22b2c4e10b71 0x115a2bbc56701b6)) (q (w 0x13442be44578062 0x36c15444d18ad6 0x21ea2cec4d90ace 0x1a4a2d0c1a3034a) (w 0x16b62fe89e91146 0xd40bc8afd0441 0x16f605480348b6b 0x14422e3c9dd0f19)))) (q (q (q (w 0x1c9a2eac4770326 0x10bc17245dd8a76 0x178605383ce85cb 0x11dc02e89e7032d) (w 0xcc17980ad001e 0x20c35640ad885e 0x181c2d28015802a 0x19fc3268435052a)) (q (w 0x2b5429386870b92 0x47409f87808107 0x2aa402688570106 0xa400782fb04f6) (w 0x1efc0b881790156 0x231c40a8a07047e 0x36c1b684790946 0x6720bcca4d04ae))) (q (q (w 0x5e606d817904ae 0x65e372882b0dbd 0x103c20681790069 0x117400c82d482f3) (w 0xc0e181841c833b 0x193421a83650106 0x191433e862d0cfe 0x20e56a85270d0e)) (q (w 0x4fc0ce828b11e5 0x25c451d847d0106 0x149c33f865d0dbe 0xb7402683e906da) (w 0x2d5c40a8ad514ba 0x36c0bc8409070a 0x3c21585ac8107 0x103c041829715d6))))) (q (q (q (q (w 0x27a4272436582f2 0x103c0418a1715d6 0x20e0bc83650c96 0x5e627a8979155d) (w 0x2bac05080291622 0x285402e828f0532 0xaa42b440838106 0x2bba154c0db04ae)) (q (w 0x1a143db876f0a76 0x14ec34643658cfe 0x2ddc28f867f0f6e 0x20c1e9864b07d2) (w 0x1edc29d8afa89cb 0x7f4290867f0c9a 0x285c007812703ee 0x2ae4272828f052e))) (q (q (w 0x20c1e982a90c96 0x7f457f87ae89cb 0x23d45bb8ab5051e 0xaa4272805d0096) (w 0x20c1e983c10812 0x20e207840d006a 0x24c420f82a101f1 0xd9439a87130d7a)) (q (w 0x19142ee853b15fe 0x1a1c3db866d0ede 0x2ddc28f867f0d0a 0x12ac20483e906da) (w 0x6a42b089650c96 0x16d207cc08309c2 0xa3c58842a99402 0x15844b280f906cb)))) (q (q (q (w 0x103c20680350106 0x3e606d86e28107 0x5e425340838106 0xf4c0d944e589ea) (w 0x169626f80348367 0x48c2ec85a30029 0x289c0d98857020e 0x1a1c12b813f0b92)) (q (w 0x149c0c182210f02 0x223c0cc81a3009a 0xf1c0548ad508f2 0xf2411f8a4d132a) (w 0x36c0418b7707a6 0x6ce23585b8802b 0x147c0cbc1970cfd 0x1d9a00ac01508d7))) (q (q (w 0x55c23c81a30e7e 0xa3c04183d3149a 0x168e00a82991402 0xa5c06d81b3078d) (w 0x29041e541b38532 0x168c32581b306f6 0x3e404180150532 0x197429d851c802b)) (q (w 0x3e6408864b0f6e 0x6ce19e828b0935 0x171c1e98a1512e1 0x20c1e983c905e2) (w 0xb741e7428b802a 0x15ac33f80ed0abe 0x12ac5bb857d066a 0x542bb84df006a)))))) (q (q (q (q (q (w 0x36c14580830aca 0x299c16e80f885e3 0x15dc25589dd0bfa 0xbc414580150106) (w 0x285c1e984e48107 0x2cbc130825a81f3 0xbc605389708517 0x5414c80f906c9)) (q (w 0x5606d86e30106 0x103400a8a930069 0x109c00a4083881e 0xd9659c801481f3) (w 0x28541c28b5705ea 0xd92041c083002a 0x273c0d1842d10f6 0x541df8ab916ba))) (q (q (w 0x10342078083006a 0x288450a8b388107 0x16e21b2c083002a 0x5226fc0db09ba) (w 0xb9411a44e593a2 0x273c55742359526 0x8ac5b18a8e85cb 0x67228ec12910f6)) (q (w 0x2b20cec359056e 0xb9428e819d09b6 0x1741c1839f046a 0x16745bb84e50016) (w 0xd9455c83d107a6 0x20e00a80db0106 0x1d5204fc09f16dd 0x25e402c810301a6)))) (q (q (q (w 0x34e02e83d309ea 0x2ae41df82e502e5 0xa42d081728207 0x23d402583c50142) (w 0xd426e810300b2 0x103420784e500ba 0x20c14c80150812 0x7d4092820e80b3)) (q (w 0xf4c33380d28207 0x168425440d38012 0x16406984de833b 0x20c14c84e5002a) (w 0x136c0568ab8846b 0x62056c03511ca 0xddc03a81a70a3a 0x27c1e4806f0096))) (q (q (w 0x8d40568031014e 0x34c0a98013033a 0x16407c84e500ba 0x5406d80830532) (w 0x1b8c0cb8334802b 0x1b8c124833480b3 0x54285805880df 0x19a202ccb7701b6)) (q (w 0x1b34371407584ae 0x27e48686868107 0x1ce420e88811689 0x27e1a5809f0a46) (w 0x20544f481030595 0xaa450b80db15d6 0x103c14c8297001e 0x27b404140a7881a))))) (q (q (q (q (w 0x14444c386790592 0x2ae40ed82e5011a 0xaa450b80a707aa 0x142c06d84d7001e) (w 0x103420483e9002a 0x16414c8297081e 0x236207840d006a 0xf04053c8f50095)) (q (w 0x102450a805d16ee 0x11340a540ad811a 0x14440fe809e81a7 0x1d40ed82e5156a) (w 0xfa406988151572 0x1034207803509ae 0x17406d80150a16 0x1684162409f811a))) (q (q (w 0x23b4050802903b6 0x3e614c8aeb1422 0xfa4285809f0105 0x135c48e80f900ea) (w 0x10342078035015a 0x1d606d8015011a 0xf3a041c2590ad9 0x13242b6408d8366)) (q (w 0x148a04fc3c90152 0x2b60fe86e3032e 0xa450080191546 0xd54174833d05aa) (w 0x54069850b013e 0x6c440a83c701b6 0x27e03a850900ea 0x135c26a85bd00dd)))) (q (q (q (w 0x36c00a850b013e 0x27e40a80750792 0x280409380ad03e5 0x142c14c828702ae) (w 0x36c03a809f002a 0x22cc019828a815b 0x1d404f80ad078e 0x76c1648510813f)) (q (w 0x40401a89ed05ca 0xbe41bd8ab907aa 0x9842b640ad852e 0x36c00a80d3015a) (w 0x16414b837b167e 0x1d404f8ab907a2 0xa5c1bd8b3f0e92 0x27c55c83d100b2))) (q (q (w 0x2c5c34a40ad80ea 0x191c0fe86e5168a 0x13541e786b701c6 0xddc056850109ae) (w 0x2cfc06d80150a16 0xf4402c829706f6 0x1bc03a809f1572 0x2cfc06d80150a16)) (q (w 0xf4402c829706f6 0x133a02cc09f1572 0x7ba037cab9077e 0x76c1624075885e) (w 0x29a04fc8e10052 0x1741c0809f0142 0x10bc03a8297001e 0x16400a81eb0996)))))))) (q (q (q (q (q (q (q (w 0x5403788150812 0x2ce2037caad00b2 0x8f41c0809f0142 0x7ac51083c91316) (w 0x1642658a93005e 0x2d2203ac06f002a 0xe7c1ca83970572 0x474434887a813f)) (q (w 0x19fc32687b70872 0x1b940fe86e30a42 0x1ec5bb8ab5051e 0x3c04f805d0096) (w 0x76c21783c30a22 0x2ae4470842d099e 0xbc549807507aa 0x34c02c84cb0a16))) (q (q (w 0x1d603780db002a 0x164037850f1636 0xd5417985d480f7 0x27c03a8034813f) (w 0x1ec55c83d511c2 0x16426580db01a6 0x3c42b64075802a 0x2d6c02e804b00f7)) (q (w 0x10b40378075001e 0x5402c84cb085e 0x1d841e08776802b 0x16614889da8097) (w 0x25c2037c4531375 0x15a42be87bf0156 0x1b5a03ac4e104ae 0x1ac47c409f802a)))) (q (q (q (w 0x1b0c4ed88ab0242 0x20ec421829100de 0x2860d48a4b08f6 0xa440f489db0d81) (w 0x287c41d88430bde 0x1bc28f867f0c9a 0x193427089250142 0x1a1c32286850cda)) (q (w 0x252414e835b0cfe 0x147c33e862d124e 0x1d404f83e90143 0x1b7c37084090db2) (w 0x10d4492805880eb 0x1b8a02cc843086e 0x74c2ed407580ea 0x219427c8a450c0e))) (q (q (w 0x20ec256875f1262 0x1c0437e847b143e 0x19b433f864d0dfe 0x29e28f86850ede) (w 0x2240438a7705a5 0x7cc2a880a300ca 0x1efc02589c10bfa 0x95c2068015047e)) (q (w 0x12e03a882b0dca 0x1b7430c810f0d3d 0x17bc0f481e7000e 0x12c003c65d0daa) (w 0x20ec08e828f0522 0xed4421847b143e 0xa7433f835b0c9a 0x18b41f480a71292))))) (q (q (q (q (w 0x1d400a851f0cfa 0x2b7a025c6df0dc2 0xd3427c82a303a6 0x13ac491847b0522) (w 0x28bc56c892510fa 0x1c2c37c870d0e1e 0x19b43b786450096 0x19fc34286870c9a)) (q (w 0x1d400a83e90a3e 0x1b92025c6e30812 0x194434b86d5132e 0x15bc08e864b086e) (w 0x4e403782c302be 0x3443e4820910b6 0x54029844f09c2 0x191402c40758096))) (q (q (w 0x17dc2fd80370c9e 0x11ec1258acf12e2 0x1b941b38b4480b3 0x3fc02c8ac70ade) (w 0x143403a86c10d5a 0x14c068809f07d2 0x1b8436f804b002a 0x273c1878a108097)) (q (w 0x6ec50083570a22 0x95c05587f10446 0x25240d6405989ae 0x19fc33e87b70c5a) (w 0x1ce437686f280eb 0x16436b83b30e22 0x90c069842b1566 0x54204804b07d2)))) (q (q (q (w 0x1bfc416870480b3 0xe2c4c0811e810f 0x19144a486e5124a 0x1a1c32687b70c5a) (w 0x21c0d4867f0cfa 0x141c27783e90a3e 0x1c4a043c0150096 0x1024043870d105a)) (q (w 0x1d5a043c04b0a0e 0x252420e89c30542 0x189c318864511fa 0xd6c41486950d32) (w 0x1c4439287030e72 0xfa428380870e5a 0x12c00a84ef0352 0x12a043c40900b2))) (q (q (w 0x270c05f40898486 0x218c41f8303124a 0x1eb43db81a90dca 0x1bb439740ad8542) (w 0x19141bf80ad0dde 0x19fc34380750f6e 0xfa404486d70a3e 0x102400a80870462)) (q (w 0x16620486d900b2 0x1f6422482bf1039 0x15cc22581c7037a 0x135c02c805301e6) (w 0x2862025c0150096 0x12a02cc29113b6 0x15c424c4075884e 0x18b42a2408789ba)))))) (q (q (q (q (q (w 0x2a4c118851f0cfa 0x541f484090096 0x2b6340806c8113 0x1ab40ea87790d81) (w 0x1f3403482770456 0x1a605680fb049e 0x32436080570115 0x1a40fe820115aa)) (q (w 0x19ac36e82a10dc2 0x103c49380670f4a 0x2a4c11886d5006e 0xfa420481a90096) (w 0x166404486d9002a 0x147c33e862d0d12 0x10240258a930462 0x10bc216800f002a))) (q (q (w 0x21c0258075013e 0x178c37240698096 0x147c33f87b7010f 0x8c403480898daa) (w 0x10240258a9300ea 0x1b7a025caad002a 0x1b8c37084270142 0x27c02588a109d2)) (q (w 0x1614116827080d3 0x28605c807593e2 0x109c0fb8a430dbd 0x2840fe8ad500ae) (w 0x1a243d6859911fa 0x1b543a5851f0cfe 0x92c0d489710dc2 0x2b61f983f706b6)))) (q (q (q (w 0x1eb42cc88fd0141 0x2fe1ad867f0d12 0x228403480ad0dc5 0x12c53d84e9013e) (w 0x2b652e8ae480d3 0x15b2069c4d70ee5 0x38e12b80db8096 0x95c07181c5140d)) (q (w 0x10d4421800681c7 0x18b4326835b08fa 0x21f414f867f0cfa 0x1b7428f86850ede) (w 0x1a40718231076a 0x1b7c04f80150712 0x2843a540078dc2 0x1b041a58a708143))) (q (q (w 0x10d42f984fd051e 0x1d2c4f885850912 0xa7415088fd1386 0x1934009838d124a) (w 0x1a1c32286850cda 0x19f4316867f0f5a 0x8c4025835b0a3e 0x541c48069013e)) (q (w 0x5c1c940f38352 0x7f41008ad50d82 0x23f42b6824b0142 0x3cc1fb83f30daa) (w 0x1eb43448599005e 0x1b741ad851f0cfe 0x4c118800709ba 0x1a404f80e30096))))) (q (q (q (q (w 0x1b840d480150712 0x2b6a003c04b01a6 0x1c034c04b04ae 0x6440c7885681e7) (w 0x19fc3d6899f0b4e 0x135c2b640f98a3e 0x3cc12b804b01f7 0x1edc2f186d481e7)) (q (w 0x222080c51f0cfe 0x1e37180f3000e 0x95c07d80e300d1 0x1c36c40698096) (w 0xbe415787a081c7 0x1a4019804b0852 0xb7450240f381c6 0x12b443e829d1036))) (q (q (w 0x1974025802f0dba 0x3cc342876f0cfe 0x1b7c28f806901c6 0x34c21380f38dc2) (w 0x5b400740fb8096 0x11b44a34103805e 0x2b44ef82d0821f 0x1ab208fc82514ba)) (q (w 0x19c03880111062 0x1d82090c39705b6 0x4e64bc84f51662 0xe9c356863d0d82) (w 0x147c34385c90242 0x48409c87408243 0x2094090c04b0026 0x43c5938a5d05de)))) (q (q (q (w 0x159c00a842f0206 0x233412581bd0386 0x3cc26e80fb01c6 0x1b84025806901a6) (w 0xeca069c04b01a6 0x16e2071c0d300d2 0x12c07184dd01a6 0x1094038821e81e7)) (q (w 0x1444081834b1032 0x1bd445681bd085e 0x137446684270026 0x191433f87b70096) (w 0x1c36c80870d0e 0x1a406980e301e6 0x1b8c28f867f0f6e 0x5840fe863a800f))) (q (q (w 0x1a6c3568599109e 0x113c28686e5168a 0x113c224842b0daa 0x6f4125849b1316) (w 0xbc0688429115e 0x13840258a7b038e 0xcc00a800700a6 0x540038053084e)) (q (w 0x169405487be800f 0x1a6025856d000e 0xab4215811f0fed 0x5422980350852) (w 0x25c2069c0070096 0x15c10740e380ae 0x10ac0d089c103e6 0x964069823f12e2))))))) (q (q (q (q (q (q (w 0x1a602588a100d2 0x13aa069c83710ad 0x115c01a40f38962 0x3ee003804b07c6) (w 0x48c4d5810b08c9 0x16dc2c785d70c32 0x21941a6818903a2 0x287c4f984eb09f2)) (q (w 0x19b433f865d08f6 0x3ec25585230d0a 0xf8c01a80d5076a 0x58a07dc0070096) (w 0x4740f9801708a6 0x7f456a8741143e 0x228436f800701f6 0x2522034c0690096))) (q (q (w 0x1a437140fb87e6 0x1a602588a10dc2 0x27c203ac0bb00e9 0x2ee27c84f71342) (w 0x287c08e8a291381 0x11f4520410386b6 0x29c11f81030e7e 0x1b64034801509de)) (q (w 0x161c30a8504814f 0x1b542f781e903ce 0x1b742568a9f0f32 0x193432e876f0c5a) (w 0x147c33f86850cfa 0x29c36c86d706b6 0x1a60348015076a 0x1b7a053c2a101f5)))) (q (q (q (w 0x90c370406980d2 0x782034c6e300d2 0x1a423540fb802e 0x2a4006849a80d3) (w 0x13442b6410382ba 0x1a603486e28217 0x3ae00780eb0319 0x4e6054811903ae)) (q (w 0x24842a3817708ed 0xd20a9c2f30ea2 0x159c0a98157800e 0x20e025808300d2) (w 0x66c054811901d5 0x12c003856b006a 0x20c26d80070cc2 0x54c2b3408380d2))) (q (q (w 0x1c1a040eb89b6 0x20c0258069035e 0x20c12c81568107 0x46605589d08107) (w 0x12c04182f3079e 0x96409c408380d2 0x1a209cc0350336 0x4c40a44153884e)) (q (w 0x1b0400880a103aa 0x23f408f80ad0e82 0x1b7437086d5014e 0x1eb42ca862d0b32) (w 0x19fc342867d0d12 0x92c0e780150a3e 0x96c4c483cf01aa 0x4c1ad8069000e))))) (q (q (q (q (w 0x54c15b80830096 0x12c06d8791013e 0x1612050c08300d2 0x1e8c13c848901fa) (w 0x178400740db83aa 0x4d408f81070293 0x36a08fc0150d82 0x177c07c811f0402)) (q (w 0x16643a585b70b66 0x23f406a86e10d12 0x10b428f867f0f5a 0x36e025806906b6) (w 0x2e4499800110b1 0x19f431680a7017e 0x23f4342876f153e 0x12241ad867f0f5a))) (q (q (w 0x2b52000c6890b32 0x1b0400081fd01f6 0x36c12681090262 0x354096843f053a) (w 0x1b5401a80a70882 0x4c25586dd0dc2 0x19f431686850ede 0x1c041809f0a3e)) (q (w 0x12c0e780a109b2 0x7e2000c6d900d2 0x11dc2a4898b13ce 0xc40878753079e) (w 0x27e26d82f30ace 0x1c03480830002 0x20c04440018096 0x26e42b540018002)))) (q (q (q (w 0x109c11840898ada 0x5403480830002 0x12c08180348003 0x28143704069800e) (w 0xcd433f865d0dbe 0x27e43d882dd00e6 0x12ac03480350566 0x233402589c909ce)) (q (w 0x1e82041c0070002 0x1a404182f9088e 0x233402589c909ce 0x1e82041c0070002) (w 0x23607880ed011a 0xd404680830215 0x2860258001000e 0x12ac14e86590db9))) (q (q (w 0xd404688cd0142 0x29e0258001000e 0x1edc2e48831122d 0xb5433f86870022) (w 0x19c0398ad5066a 0x29c4fc87b10a02 0x140c03480130106 0x23342b580a109ce)) (q (w 0x12c0038035011a 0x4e21380118002 0x522034c0731339 0xa9c039c42f08e6) (w 0x44668007006a 0x1ca041c0110096 0xd404189f905ea 0x446680070272)))))) (q (q (q (q (q (w 0x1b72039c0110096 0x124c03a40838026 0x4843a581cd0d5a 0xaec15f83d7096e) (w 0xf3c23a86890b32 0x1a143b78445036e 0x92c14e86d50106 0x1274217800f01da)) (q (w 0x29cc06a8ad50ec2 0x4c3d08069066a 0xe5c00881390f22 0x1c01a807301e2) (w 0x73c37080010096 0x20a009c04b0022 0x1dbc14e8013087e 0x1e8403483350d0a))) (q (q (w 0x1c01a807301e2 0x298a009c0010096 0xf9c06780ed01e2 0x3b41e483cf05de) (w 0x440098089002a 0x460258007006a 0xad4009c3a70729 0x1d841eb84cc80e7)) (q (w 0x1dc4b98a8b0ed2 0x1e8401883e300e6 0x40258011056a 0x1d62fe8a9680e7) (w 0xc4000804b0556 0x27a039c0730022 0x12c003807301d6 0x1f2c46640738022)))) (q (q (q (w 0x125c0074077938a 0x10ac041c04b002a 0x2bc2046c0730852 0xc6c28881df022e) (w 0x2ac10e808307ce 0xf3c0a5893b0146 0xcdc46685b9078e 0x12c1a2833d0562)) (q (w 0x1cc0088001000e 0x1d2039c08d002a 0x1cc04680110062 0x1eea039c0010096) (w 0x4400080730232 0x12c000801100ee 0x16942b640018dc6 0x5402980070096))) (q (q (w 0x33c4f140118002 0x344003825a80e7 0x1e0088001002a 0x126a008cb0f16c9) (w 0xc4029842905e2 0x40258015000e 0x12e228885a800f 0x40298427000d)) (q (w 0x1d641854001802a 0x562578a04800f 0x1d641184ff0aa1 0x280c03181a30051) (w 0xa3c4a5407783ea 0x191443189d5083a 0x19f434387ad0c5a 0x9d438a40838cfe))))) (q (q (q (q (w 0x20e1f58082811b 0x27e1ae835b0e11 0x10441ca40a186e2 0x10540008418814f) (w 0x2e605087028157 0x15244bc8299070d 0x2b4205fc97f00c2 0x5044ba40d5939e)) (q (w 0x10dc27c8a450312 0x3ae2438a3081b7 0x1b5207cc3ef0db5 0x1b9c37286ad126a) (w 0x40e43386b281f7 0x1cf2085c09f1195 0x23dc372410f91d6 0x47e42286d48233))) (q (q (w 0x27e085809f0df1 0x47a085c13b0891 0x26d2090c24b0442 0x4b6113822101da) (w 0x27a098ca090dc9 0x252209ac92f0002 0x4e61fa87e10f2e 0x1c5437586631269)) (q (w 0x21c36a41418e26 0x1b9c3f086a10f6e 0x1af2043c11f0282 0x1afc35786b3027a) (w 0x260a043c50d010e 0x3fc09ec6e70fba 0x1ab436a871f0db2 0x21e286808704ba)))) (q (q (q (w 0x1f5458780c50ab9 0x15d44fa823f0a9a 0x260419787e08283 0x1b9c372840511fa) (w 0x1edc32186270dae 0x107c31f87a70c82 0x1c7c0a4c6d901fe 0x21c0688141013e)) (q (w 0x50641486fe810f 0x21e043850d0d59 0x2014068866301f5 0x21c207dc44b010e) (w 0x109c08c414b8696 0x107c32087b70a76 0x201435680ff01f2 0x52c21241198896))) (q (q (w 0x43a0a5c6990c8a 0x3fc0a5853b084e 0x3ec37281190d7e 0x112c04388050032) (w 0x3ec1d289be81f7 0x5243564087810e 0x210431b8389094a 0x1c4a087c50d0722)) (q (w 0xe944ad4119874a 0x52e40386ea8293 0x143411588830205 0x344050804d03ea) (w 0x43c08c81490296 0x2864ad88410c6e 0x1eb432080e30205 0x109c414843281c7))))))))) (q (q (q (q (q (q (q (q (w 0x8ac0fa80e3100a 0x46431386950a7e 0x112c4ad8841021e 0x2843d68641083e) (w 0x2841d287148143 0x2864ad8391021e 0x19043db84270281 0x201435880ff083e)) (q (w 0x43c05087050df2 0x28642086370896 0x344071c3a50e3d 0x28431b839112b6) (w 0x30c43681f4821f 0xfa442c804d03ee 0x210431b80a1021e 0x1bdc2f186950c4e))) (q (q (w 0x2bd408786d907ea 0x143442083910142 0x30c42f87068187 0xe941c886370142) (w 0xe4405080e312b6 0x68443d40a192b6 0x38e21386de8187 0x38a087c02307c9)) (q (w 0x107c32087b71052 0x28410586ad01fe 0x30c11d892c81c7 0x10ac2138429001e) (w 0x1c2435989350dd6 0xfa41f783f50e9e 0x38c105820903fa 0x284104855301f6)))) (q (q (q (w 0xa1437340c38a72 0x30e06180e307d2 0x1b7437384b51469 0x3f405b827881c7) (w 0x46600086da81f7 0x5061fa83eb0dce 0x25a40a4c32b05cd 0xe001803b14b6)) (q (w 0x170c02a803d0bdd 0x64405e83070b1a 0xd7429f853b06de 0xf8201ec7b70f5a) (w 0xc5c0fc8b0f06f6 0xc4423788dc817b 0x28041e584e3044e 0x28610480a08297))) (q (q (w 0xb620a9c7550aa1 0x2b14503415791f6 0x98c111415d847e 0x6020afc0af0622) (w 0x15bc0af802f085a 0x57408a800f032a 0x7cc4be80d100be 0x8fc10581f500ae)) (q (w 0x153418d854e805f 0x5740ca8029005e 0x7d4068805f00ae 0x8fc105897d03e6) (w 0x33c08a89e2805f 0x66445f80290022 0x15342a7831b13ca 0x8c0394057847e))))) (q (q (q (q (w 0x1a740238a4e80e7 0x24039891f0052 0x8fc2a6854f0636 0x58e1e9837482c3) (w 0x153c0b080570002 0x1944f14057847e 0x4408a819500e6 0xc414689e08023)) (q (w 0x2f4007852d02be 0x6540ba801903e6 0x22fc1ee81e307b6 0x8fc0b189e50022) (w 0x15c2ba856f005e 0xa741f4849e8023 0x25c40d382d90f16 0x25cc17f82630066))) (q (q (w 0x64295852d0152 0x1dc503822702ba 0x8c24e819903c6 0x15bc017823f004e) (w 0x4452680570aea 0x2a61d582fe80ef 0x1d5205ec0630ea9 0xc641be411593de)) (q (w 0x29342ba8115094e 0x1dc00883ab00ae 0x4560d187e880ef 0x2d9401280230295) (w 0x293411f8209022a 0x272a012c0770022 0x1b9c36b86db00fa 0x231c237822680fb)))) (q (q (q (w 0x940fa806512f6 0x8fc0088a4d00ee 0x4602b8575005e 0xa042e7860d0549) (w 0xee41db8323013a 0xe3449288611386 0x1a9c31885ed0c8a 0x964e586a30d42)) (q (w 0x150436483630771 0x1b8442386a10bda 0xcc17b84770dbe 0x4b404b80a504c6) (w 0x9c0d18195099a 0x21ec0fa89e30412 0x196005800900ba 0x19404f80250db5))) (q (q (w 0x9638f80370422 0x1efc023817f13c5 0x1960088009047e 0x284450a80951239) (w 0x15bc1ba81630ed2 0x44005800900ae 0x92c01286e680ef 0x442ba823f00ca)) (q (w 0x9602b856f00ee 0x1c7c08187c10c7d 0x150436340958e2a 0x1941258094813f) (w 0x15c2b7802f004a 0x12420b402580ee 0x1e6c13182270066 0x21ec1d087d304be)))))) (q (q (q (q (q (w 0x1dc02b856f047e 0x5e2024c0650022 0x278c013802307c2 0x1dc0088009047e) (w 0x6641f08a4c822b 0xfbc28a412d804e 0x1bf438b80ff06ba 0x244c21386b50e52)) (q (w 0x25ec02d8227025a 0x8fc0248115009a 0x2402b856f005e 0x96012801100ee) (w 0xe5a03ec07d0129 0x98c4718095874a 0x25ec022831100fa 0xbc11f8115009a))) (q (q (w 0x15c03b80110ade 0x98a017c0650496 0xb5c05281a70066 0x14ac29680270706) (w 0x1240fa89e313fa 0x10f4032802f00ba 0x15d40088009004a 0x4611f80570ade)) (q (w 0x1f2c2b483470ad5 0x155c0dc855a804b 0x1162dd868e805f 0x104c157806f0069) (w 0xabc1ce40498822 0x1960d1812a80af 0x14ea037c29705a1 0x5f4113407d92ce)))) (q (q (q (w 0x34400883de822b 0x52e2098034825b 0x107404e83210c2d 0x3b4131415f9386) (w 0x36a0b0c2270442 0x5ac0c240db8912 0xb9c23d811b0f0a 0xca42c385e70c2a)) (q (w 0x19744b483b70086 0x155c08886a10bda 0x1f8c25a87e50a36 0xa44149886b06ba) (w 0x46e22780848223 0x7b41c083170705 0x101c54641639402 0x3044bd80af0742))) (q (q (w 0x14b41cb40af808e 0xd4060c41114b2 0x89c0b080ed12e6 0x30413141618442) (w 0x3d404a40318062 0x11c1118031006a 0x7e4216800f169e 0xc60b0879b02fa)) (q (w 0x89c07680af0069 0x7cc0fa879b0442 0x11c4e840318062 0xbdc0b940958622) (w 0x1942168353004e 0xcc21783990256 0x5cc06882f6815f 0x19421683a1004e))))) (q (q (q (q (w 0x7d421780af0256 0x7244b9809503f2 0xcc0bd83110442 0xd1c05540318062) (w 0x15ac2b489dd00cb 0x16c00740958ade 0x2be0ef851080b7 0xe52060c9fb0771)) (q (w 0x17c06540ed82ae 0x93c1168adc80bf 0x22dc0df40cb849a 0x25e42ba80270626) (w 0x55e2ba854b0a9a 0x1ca0b0c20903e9 0x273c3ea8b0f022e 0x135c3be407382ae))) (q (q (w 0x159a08bc0350156 0x2b2a0abc56901ea 0x1b6a039c57500e6 0x1ca0b6c6d906c6) (w 0x136c15e407388aa 0x5d6208888a82e7 0x2a403b8a171235 0x14c55984d300ef)) (q (w 0x144c20c40a980ee 0x250418c8315113a 0x444784a70096 0x230c039807700a6) (w 0x5e62a5854f034a 0x27a0bec5170dbd 0x1b9c04fc6df0272 0x5fe14e86d70dc2)))) (q (q (q (w 0x14c22780850902 0x1dc1ba811f00e6 0x2b20c2c0190002 0x6408f808502fe) (w 0x14a4296863b16ae 0x40048375030a 0x1cc02980a902f2 0x257c3f6400980ee)) (q (w 0x47c3de817c810b 0x1b5c09c86d882f3 0x79c47f85168273 0x1b5410c847d0dbe) (w 0x21435085d30272 0xf3416e8178810b 0xdd403986e70dc2 0x58209cc00100ee))) (q (q (w 0x25c02380850456 0x1b9c0e586e10272 0xdc08f80090412 0x10f400083750152) (w 0x26039807700a6 0x21603b811b00a5 0x2403b850d00a5 0x2a607f86b88013)) (q (w 0xd6419d80330215 0x1b9c04f829d1532 0x10ac08f86e10dae 0x41ba80851426) (w 0xf5c03b807300a6 0x1dc029844f0012 0x1dc0948af680ef 0x260048761048a))))))) (q (q (q (q (q (q (w 0x194a03bc1410db1 0x234442483e9053a 0x27e03080e4810b 0x1c640b807112e1) (w 0x1bc2072c56f0a61 0xf7448f410b91de 0x438c411b8a9e 0x4e61c483eb14f2)) (q (w 0xf4c02e819502b9 0x2c8a02ec0cf117e 0x1c4a067c55711de 0x1e20a0c71d07d6) (w 0xdc007400b8016 0x11e023800e806f 0x21a007c0a5001d 0x1cc04a40798142))) (q (q (w 0x7e00f80da810f 0x2d3a04ac56f0ad1 0x26f2052c4290856 0x167a01ec7ad007a) (w 0x94c2ac40db87f6 0x25b45a3415d897a 0x27401582e682c3 0xd741dc83b70006)) (q (w 0x113c15780ec8007 0xae1d287c90032 0x91a067c3ef019d 0x194a06ac11b01aa) (w 0x1f74067411b8b36 0x10a459040cf87de 0xa744ea41798856 0x5fe2018a3682fb)))) (q (q (q (w 0x6163f784c5136d 0x12dc27882830059 0x107c1828838805b 0xa3c3ce4189883a) (w 0x169c10a8ae2831b 0x17bc1dc80d70082 0xd8c1c788a5083e 0x10440a540d78bda)) (q (w 0x14fc0c880d68297 0x1a1c3db862d0c8a 0x35e1f5867f0cfa 0x1ba0cac59b0729) (w 0x8e43dc406f854e 0x27e103809e832f 0x52c53a80690069 0x666105866e80d3))) (q (q (w 0x1b620cdc6610ad5 0x1a8432a80850846 0x1b7452386e70b22 0x21636f88f70186) (w 0x52a0cec4b91279 0x6862b3856904ae 0x69e25d84010fad 0x5fc2d9826b12d5)) (q (w 0x6b643f86408353 0x6be36e82ed0dc1 0x12bc36f41b1889e 0x6c43fe41b38dc2) (w 0x82c01581ae836f 0x1b9a0ddc1b110de 0x25dc14d41c38366 0x53c01282d5025a))))) (q (q (q (q (w 0x10a419c842b0276 0x2ac0198343157a 0x15bc1d580f50a66 0x70c45780e5012a) (w 0x6c40d781bb0dca 0x264c44a40958956 0x6ec36f80770d5a 0x2560db86e1012a)) (q (w 0x39607f81ad083d 0x4b6217816313fd 0xc209dc3af0d29 0x4ec3fa403182c6) (w 0x131c12986568277 0x1fec350414f9696 0x1b9406886d516f6 0x109c0d940d18dce))) (q (q (w 0x1b9c02986e101a2 0x192c0c384ec81a3 0x1b9c37284270366 0x3460f880d10e3e) (w 0x15e4068889d03e1 0x3ce1a680f281a3 0x26620b1c1e70ce9 0x244414a418787e2)) (q (w 0xfb420e41ad854a 0x1343f941af869a 0x25e40f981f903fa 0x6ce192841e8363) (w 0x4bc22283310545 0x23dc443412f92aa 0x147c1ae8596836f 0x233c216800e8387)))) (q (q (q (w 0x1b82007c2590446 0x18740d941c59122 0x1cec0fd808e838f 0x72e22c82d0811f) (w 0x15a411480ef00c9 0x7363a08aa481df 0x25320e7c64f0871 0x2f61e984f5017a)) (q (w 0x2bb41f580010e35 0x23dc29d41d18e22 0x75e1d6838683a7 0x1ae2d9806b0afd) (w 0x2ac01a88270ad5 0x76e59986208157 0x43a09cc1390e1d 0x104453a410f804e))) (q (q (w 0x1bc0ac867a83bf 0x1e2a0f0c39f051a 0x295c0ab411b8236 0x21c2b780730156) (w 0xeac05f8984810f 0x55e2bc8904817f 0x7ca0f1c17713c5 0x8ac21b811d025a)) (q (w 0x2b04389412d885a 0x7b62d785ea83d7 0x5c103805f013d 0x14843b8843a80bf) (w 0x2c42a1409f823a 0xf6c45f83d31586 0xa5403585fe8163 0x1a142c081090606)))))) (q (q (q (q (q (w 0x1ae28f86870c8a 0x159c12c84d50155 0xc341f240ab8ad6 0x95c0bd822508ee) (w 0x10b404741ef8002 0x23e3b580c9085e 0x1d2a104c3270ead 0x218a10ac17f005e)) (q (w 0x5a43ae42198526 0x118c0f382e305be 0x5a632d867508c2 0x1e2063c0c70209) (w 0x14e41b680d106da 0xdb429c80d080f3 0x107c07f803c81a3 0x41635086a70c8a))) (q (q (w 0x88c0bb897b13c5 0x156c217824b0242 0x8ac0e983ef020a 0x14c36d86e70a7e) (w 0x3440cc836d00f2 0x4861048420820b 0x10c04e801d0166 0x3743a5851b0b9a)) (q (w 0xbc1db83b9065a 0x16ec32285570ab6 0x1a5434786990f4e 0xfbc1ae86d5020a) (w 0x1b9c1b680530db6 0x201c03c80d109de 0x1e402986db07de 0x27200ec6e706da)))) (q (q (q (w 0x152021c03b016a 0xee443389250076 0x189c2dd864506e2 0xd7434a868f0d32) (w 0xabc2b980ec80f3 0x64227889d074a 0x122059c01d0a1a 0xe9415783950ac2)) (q (w 0x2ce00e80b3113a 0x1e142bf81670b19 0xec36f85bf0b86 0x1b84181827f00f2) (w 0xdc41b783b9124a 0x189c32f85bb0c8a 0x1a5434b868f0d32 0x28404a81d300fa))) (q (q (w 0x436d835d11ee 0x7421380b300ee 0x1b7c02c86aa81a3 0x219c492803b0606) (w 0x19141b8836f0772 0x1a6432786270b76 0x109c0e986950d1e 0x7400086db06ba)) (q (w 0x34428680b300ee 0x5d40a5819a8077 0xd540cf4059916a 0x2ac22a811700ca) (w 0x1b62032c573116a 0x1dc059c6d50dda 0x34600e857310ea 0xc6400688f305a9))))) (q (q (q (q (w 0xd5c0df84cb0302 0x280411d856901de 0x22d403288e301ea 0x21d400c80d10156) (w 0x15cc12088bb08aa 0x10ca006c03b003a 0x1a54370841f112a 0x1dc3d686270c82)) (q (w 0x2ec0814019801a 0x1b840c381af124a 0x1a5c34c866d0c8a 0x436d81d311ee) (w 0x640068077003a 0x28043b640198956 0xb7416682cf063a 0x263403e80930c4e))) (q (q (w 0x23dc29b80c90d2a 0xec410584a303a6 0xdb41ef89dd0032 0x1dc00086db06ba) (w 0x3429c801d0076 0x25643e1815e8033 0x1f441db83b903d6 0x18b42dd86410d2a)) (q (w 0xdc431187ad0c4e 0x1dc00086db06ba 0x3429c801d0422 0x18ec026873b04f6) (w 0xec4370820b041a 0xee217845f001a 0x25ec07b800b169d 0x9fc0af400b818e)))) (q (q (q (w 0xee408189250072 0x19141b8836f076e 0x1a6431386310b76 0x14fc17d86950d1e) (w 0x8441ae822b1402 0x88400581e280cb 0x1b6c01d806511c6 0x4217845f00ee)) (q (w 0x136c01a825906da 0x2e00e801909ba 0x189c34a87f50dc1 0x14bc0564019801a) (w 0x68c23b8a5d14fa 0x7e44fe802702ee 0x13414781f513c6 0x19400c837106de))) (q (q (w 0xdb422f842f0076 0x1dc00086db06ba 0x2e005800d003a 0x19140c3809b0dbd) (w 0x1b6c37081d30d32 0x3404a801d0002 0x2e03b80b30016 0x215200cc8730c81)) (q (w 0x171403c403b801a 0xb9c0b5847e80cb 0x9fc11980650c32 0xedc34a862706de) (w 0x24e1ae868f0b76 0x169c308890305cd 0xdbc13f80990126 0x16ec1db86950c4e)))))))) (q (q (q (q (q (q (w 0x1862049c35d0d1e 0x6ec22f82e700ca 0xedc13f84850126 0x1a3c31385bb06de) (w 0x6bc1a7803b0d2a 0x1b6c1ae8019083a 0x2c006801d0002 0x23c0dd40198daa)) (q (w 0xee10583a90956 0x83401d88650d81 0x1fd424286970cda 0x2c006801d0752) (w 0x6607286ad0032 0x7f420d81b904ed 0x7d42d984fd09f2 0x23f402685a713e2))) (q (q (w 0x19b42cc848506e2 0x1a5434b869b0c4e 0x8ac11c82370fea 0x1b6c1f883ed06ba) (w 0xee00c801d0002 0x19624288ab0d81 0x14e413c84f308e1 0x194242869b0b32)) (q (w 0x23e29f86970cda 0x106c04781fd0225 0x19b4327848500ca 0x13429f86950d2e) (w 0x643e4800d06e2 0x1a54313800b074a 0x1b6c1ae803b0a7e 0x170a005c01d0002)))) (q (q (q (w 0x1b8200cc0550b12 0x2212005c00d0016 0x2874069400d81fa 0x19f43d380da803b) (w 0xeda01dc6870c8a 0x13740a5406585be 0x10e2e68042811f 0xcfc23b821b0a99)) (q (w 0xd426a84950eea 0x4c2049c25904ae 0x21944878095025a 0x193c24283ab0a72) (w 0x166434b866d0d2a 0x291c37087f50d36 0x1b0204cc00b0dae 0x1b5c35680991456))) (q (q (w 0x3ec49b409b8016 0x12240a183230502 0xee41db892309f6 0x10d421c87e30fca) (w 0x19b42cc81d50b26 0x193c43581110bda 0x1a8435286a90d82 0xd740718a810d46)) (q (w 0x14c25a86db01f2 0x15bc373850d0dba 0x2c37280730dc2 0x2ae10587ff0dae) (w 0x7dc372811d0275 0x18422a80bf0dc2 0x26143fe852b0156 0x15bc06786e68157))))) (q (q (q (q (w 0x1b94039885b0022 0x116c05586ad01fe 0x1b5c02986db0016 0x26c2bc40ad9456) (w 0x1b5c29c80ab0382 0x1b52059c4ef0016 0x12c008856f027a 0x3fc3d586d900ee)) (q (w 0x1ab405680b30dca 0x284370404b8156 0x1b92025c0ad0096 0x55a050c0730186) (w 0x1b5c29c80ab0136 0x284370409b8016 0x2b4277809a815b 0x47c31488f08167))) (q (q (w 0x2ac35680110177 0x2b403b804b0d82 0x2ce05986e50dce 0x1b0405580bb0d59) (w 0x2ee00886e70096 0xee45678213121d 0x442f685990daa 0x1ab443386410c92)) (q (w 0x1b6c02586c10156 0x5b404d86e5017f 0x2b427780b30002 0x284055802b00ee) (w 0xa44027874c8057 0x21ac1b783710886 0xe6c2fb829d0c4e 0x92c0e48a69159e)))) (q (q (q (w 0xfb446d856710ba 0x2fc2b783e907e2 0x3fc00880cf0dce 0x1ab402986db06ba) (w 0x1b9403986e10156 0x12c36086d70016 0x13e1d2802b0dba 0xd740278077017d)) (q (w 0x1b8401580530db6 0x1b5c00586e500e6 0x26b451f85a88017 0x21ac3db87a704da) (w 0x190c320863f0472 0x1b6403b841f110a 0x3fc49a86d50062 0x14dc33180e1029e))) (q (q (w 0x2ac35683ab08aa 0x254c042804b0d82 0x2c01586dd0a72 0xbfc14c80bc8063) (w 0x1b9400580090756 0x3e405d40098062 0x1cc37085530012 0x21a004c0310dca)) (q (w 0x15bc00880d5004a 0x24373800b0056 0x20cc0658ace804b 0x19c433986450b32) (w 0x25423e88650bf2 0x3fc00880d50daa 0x9408d83e903aa 0x1b841d5853503fa)))))) (q (w 0x2ac35680730ade 0x1b9c02586c10016 0x264356400b8012 0x1b9402586c10156) (w 0x2600486e70016 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2089179),(1,3858478138927570461853956096910640642932310037),(3,1053968765165707358),(4,249),(6,68725785460765),(7,1148547110213738655),(9,122060220711065),(10,1630372891680661578),(12,2435123355511764983826),(14,1441218405373247533),(15,111234309995293599326330908),(16,224855228514332),(22,106389641590207514667483180),(23,210015244501039),(27,13020446739),(28,1540282755445858323),(29,25301082143),(30,1878069770197835800),(33,1769946541407297557),(34,3121499),(35,106663500800149),(36,9408911461311745548457),(43,127008492937366),(44,1153061708514386107),(45,106663500816533),(46,9335047913925221064853),(47,995414279200252057),(50,12765628835850292445261),(52,1148536116775075993),(53,164715443125929959508418143152499782336535),(54,2877899257575834312722),(55,8560262145932539855043),(56,15503909017),(58,9335138000213634621628),(59,1753183),(60,1716023196941770837),(61,1148548761762652311),(62,4612172458870298001482),(65,13909889941463450181717),(68,9408974521053182935230),(69,6789163015433339715732),(70,9372081028507381710934),(71,1148549312391405783),(72,27650097273),(73,77380661434357071700549819),(79,743160466217926712),(82,15503384725),(83,1148536666665377990),(84,131951596797985),(87,596759038729728515202618851496),(88,9335047913925221048476),(92,102767845234206420526628884),(96,1724930340436983834),(106,140754468823253),(107,13909408041459914563660),(108,210015244001311),(112,8388976681),(116,128654538793125),(117,213312839983132),(121,66528037658703),(128,12483272825),(132,1914091971288031279),(133,14094393438487771480158),(135,138553297944749),(136,1042383900642491039044491452485),(138,1058449279075770522),(140,2089050),(143,17047175231),(144,7748752016770122276478515713146910),(151,108210888596563414812532771),(153,1612350795918204963),(154,117661972283475),(155,71938096822548198619160739),(156,131955757547615),(160,1135026967227105375),(163,3992318001811002084079546990054010034137038866),(164,12175328522440708546626),(165,140202699579566),(169,1139539913106489500),(170,128105722486932),(173,138552223965370),(174,210015244656687),(176,69293758047160790948467864244087668764),(177,227054654545955),(180,8376907545761727811450104176672786),(182,14631485523),(185,140203773485214),(188,15503892629),(190,188029843759191),(191,210015244476447),(194,1720571878760570959),(195,23623065631),(196,12986998771933189095468),(197,11216124833512066236456),(198,13221437476),(202,9445881505704557863063),(203,68727597367325),(206,1765473183786131486),(208,1153061708313059515),(211,4686017992405652463672),(212,14353287334229856444462),(213,10404224894390134603803),(214,30830707804499984301727810),(215,193521630535759),(216,9334971325789091045444),(217,1585451794304696352),(218,1720571878760570927),(219,128651250049080),(225,66526561083412),(226,131949784932408),(227,1765604575492538400),(229,8892303535410014355625),(230,92367366332475),(231,28253388836),(232,136353804124255),(233,25503285373),(235,990909029164458132),(237,8707709982336936681636),(238,1085496715363328169),(239,140202162692303),(240,7933059332778034143401),(242,15772328085),(245,1711506412973768790),(246,167680623869980),(247,631425591143892819641814704303),(248,139654890127590),(253,968380583385440407),(255,12988021098945280852044),(258,92369178271801),(266,14463967798671241338958),(268,186922815889485),(291,140754468823260),(307,178126521458757),(308,69827377963095),(309,1751970081485447198),(324,120960776315042),(352,128108004565142),(355,14094366441083222614110),(370,130306960367764),(385,193520355352645),(392,103366643802266),(409,210015244378174),(410,25234178169),(431,216059739791394),(432,1540300897388240918),(465,120960709206169),(485,112162736734356),(495,138553297944788),(510,1540287703517159503),(574,16108044397),(585,25300672537),(592,140754468872365),(594,14363033683),(614,918837139931873428),(634,139104060408012),(658,544985588395606036),(705,216058464321554),(706,216059135492124),(707,218257487577106),(709,222655534088210),(710,220457182003228),(711,224855362748446),(712,27985420396),(714,3481897),(716,3547457),(723,213310356422684),(724,2878034374362090684444),(725,217708402933788),(728,3514715),(729,213860246470686),(731,217708537167902),(733,3383643),(736,3252501),(740,3514649),(741,3186971),(753,25502392379),(754,66526158405699),(758,3416411),(759,27985068082),(760,3219787),(768,954852741670437013),(769,3252549),(770,3318085),(772,3187015),(776,3187019),(786,9445818463005819003055),(787,3449173),(789,25703686200),(790,3383639),(792,3449175),(802,3514721),(806,3416421),(807,3449189),(812,66527836299334),(814,3416427),(818,3121273),(822,3481969),(826,27716632626),(827,12617973923),(829,7969952820925654655112),(832,8120942617),(838,1134990677303566430),(840,15905824889),(846,8744810636617775857818),(886,563001636306985019),(893,981902380738797652),(925,106663500783765),(927,12617809977),(928,11275280441),(933,215509513912350),(935,127008492937429),(940,3137657),(949,1148548761293119647),(951,3481959),(960,1117009818194084004),(967,3383655),(972,13209409044479287640143),(973,11476992165),(975,66525017341988),(979,3383679),(980,1139543212514050236),(982,3416405),(985,210015244476478),(986,210021687222334),(987,3416445),(988,68727597400120),(993,1540282755445907475),(995,139652943569070),(999,3449209),(1002,139104396091548),(1003,572023680512278584),(1007,69827109437502),(1009,1612358493171146790),(1010,1612358493171146822),(1011,193520154107936),(1014,14094366432287129591914),(1020,190221619224602),(1029,66526158405700),(1030,3448953),(1031,69827109306430),(1033,8389599340),(1034,14765695129),(1036,122060220801174),(1040,1139543212782493909),(1050,896368328881499156793367478314),(1051,1441185969377484837),(1052,351322555464122401),(1053,195720653922372),(1054,1585406717012721758),(1057,195720251088973),(1059,1720444884228071511),(1060,1612358492768493638),(1064,11806488197316097802265),(1065,210015244476475),(1067,8121057316),(1073,186922815889476),(1075,23623090201),(1077,3449191),(1083,69827109437531),(1084,1117009817992757397),(1091,68727597793336),(1099,23622975513),(1103,4685981958111276711986),(1112,195720653414436),(1119,139103053717676),(1120,9445872488058130366619),(1123,131957302050973),(1131,1720507014755377246),(1132,1058450378654703791),(1137,122608164495519),(1139,572023679236948024),(1144,210019204194398),(1147,15704498285),(1150,186922681647181),(1152,1270046982970499095),(1156,881451695461622613919794446364),(1164,12175328514744127152194),(1169,202317723713613),(1170,23623090205),(1173,210030344265807),(1177,59485244978699422901676454855594704914),(1179,32039412254177979615510556),(1180,8855473099851636269140),(1186,2892123),(1191,990910129816936596),(1192,120960709206221),(1198,4132435506966810689564),(1201,1116985077437497492),(1204,1558297154224300058),(1206,27985420365),(1212,16980213949),(1213,116558635663509),(1216,25502392365),(1223,3136257265096450080786),(1229,210015244656719),(1233,8120844338),(1235,8389599292),(1236,12684599417),(1237,1486237360290619461),(1239,856739739813442738857416294421),(1241,1148547110146531482),(1246,186923084324884),(1248,139100771614868),(1249,23623032863),(1251,188022595969046),(1254,25301065757),(1257,1058458075168858268),(1258,188022595969094),(1259,129206911778965),(1261,2804202359321729925138),(1262,1080995317913796767),(1275,572023680042491989),(1280,13691756731),(1283,139100973129898),(1287,2924887),(1295,66528037658660),(1297,1720444884228071483),(1298,210015244574767),(1305,25233924137),(1306,210015244632155),(1308,25636626463),(1310,1116996072956428436),(1316,117110606168217),(1318,139104060407995),(1320,117109331099801),(1324,1153061708111732943),(1327,1139528917520294041),(1335,8376949636931952490052127621267486),(1342,119860459299015),(1343,1153060608600015004),(1346,71939794188730202729169068),(1348,1148539963388158127),(1350,8191327264454657376405),(1357,1657386792662171695),(1360,1135028614817333413),(1371,118211795779737),(1381,140754468872412),(1384,140754468831445),(1385,140204713058517),(1386,10201538617),(1396,1531343734435389508),(1406,140201558532283),(1415,14832402589),(1422,103365435662484),(1424,117111008805013),(1427,8707921659766834151599),(1434,9150544433944471027864),(1435,873787398487720084),(1438,986394983572717723),(1440,1080992568865448047),(1447,106663500767381),(1454,9408902456310104449197),(1469,210019204194414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x14ea005c0770d01 0x4633f87b701ae 0x74a012cad30dc9 0x7a40b4402b8cca) (w 0x4428f40318bde 0x5b41db82df0097 0x436d85bb00ee 0x9436c80090dc6)) (q (w 0xc0c03581ac804b 0x1934322883b04fa 0x147c086867f0d0e 0x19d423e8a1f01e6) (w 0x27544e386df06da 0x1b8c00086db0c5a 0x5b436c86e10012 0x1dc36f80250002))) (q (q (w 0xeb402f8814804b 0x14e0c28160809f 0x2c202fc48f0b09 0x24c2b4406b87ba) (w 0x2c72039c4cb0ae2 0x3fc0d9408580c2 0x24e4c7880a810f 0x10741c683230311)) (q (w 0x2662598a9a812b 0x294452f8a011541 0x26e55b8317010a 0x28611d8171044d) (w 0x1af400081410d01 0x1c12055c0090e72 0x2b600086db12d2 0xeda058c0090af9)))) (q (q (q (w 0x1b6c388836303a2 0x1b8a059c0090002 0x35a05dc00915aa 0x257420e40bd891e) (w 0x26e04d83a2817f 0x25e42b4830d1509 0x132c250854d048e 0x1ce24a857100e6)) (q (w 0x30e0a5856311b1 0x1b9400486910dc5 0x2437140c780e6 0x32e0a0868c8193) (w 0x1092045c73b0115 0x7ec4b140cf92ba 0x10bc1ce842d169e 0x1442068c0090296))) (q (q (w 0x11dc54281931032 0x132c2b68afd018e 0x9c18480ae81a7 0x31c00080d314fa) (w 0x344155803501e2 0xb04265814b0ada 0x344155803501e2 0x2be265814b0ada)) (q (w 0xb040fd8b4f1479 0xc2431285110ac6 0x2c9c21682f702b6 0x1cc0008257037a) (w 0xcc06384cb085e 0x1b52068c009015e 0x1cc37280c9039a 0x148429f873881a7))))) (q (q (q (q (w 0x18e42d887cf0d32 0x4ac0fb81fd0776 0x26cc0138097008e 0x8ac21682dd05ee) (w 0x34c0bd822108ee 0x10bc068856d07d2 0x436d80af0066 0x2406380730996)) (q (w 0xb7402283ba8067 0x8ac23b80970a7e 0x52c061817b1366 0x4a022c0010db6) (w 0x275c0fa40138556 0x2be0278032808f 0x191405780870d5d 0x161430e85e30d0e))) (q (q (w 0x123c29f82390922 0x147c33f87b70a76 0xf2057c0c909de 0x187405786e9010e) (w 0x123c2f182390b0a 0x191429d853f0922 0x147c33f87b70d0e 0x32427780010db6)) (q (w 0x2bc03986e4815f 0xa240f78034815f 0x1dac217839f03be 0x2bc26580c700e6) (w 0xc7415d834881a3 0x54428840d385d6 0x28041e581f502aa 0x10bc069802900b6)))) (q (q (q (w 0x2bc0ee84cb018e 0x403983df0066 0xaac05340338822 0x18e2019c3550066) (w 0x25c02280ad101a 0xd42b689b307d2 0xca022c76b15fa 0x3240398045085a)) (q (w 0x132c06380af00b2 0x26a4042403381a2 0x221a022c0090e4a 0x1b2c1008a33017a) (w 0xfac34086b5008a 0x2439287270e16 0x4ac0878814808b 0x2cd202cca49085e))) (q (q (w 0x269c1158059085e 0x51a02cc0090002 0xee414f803f05fa 0x107410080fd076e) (w 0x27543cc89c71386 0x504368841f06c6 0x1b6c02280590e26 0x1dbc2ca85ed0002)) (q (w 0x191433e862d0d0a 0x147c33f864d0d0e 0xa540e78642807f 0x16ac4ae8603083a) (w 0xbf420e405993b6 0x123c2c8807d0c82 0x3611c800c80b7 0x16421c8a0f07f9)))))) (q (q (q (q (q (w 0x16ac30189db052a 0xee44e1809c80b3 0x1edc2f686430bc6 0xa7c4ea862f0c62) (w 0x342d385cb00b2 0x1661b1805b01c2 0x1b3c02c842f006d 0xfc39c871103a2)) (q (w 0x436d804506da 0x16c008403f8012 0xd8c1f580458a3e 0x8dc32280ce80b3) (w 0x1a1c24983ed0472 0x147c07f8681134e 0x16606580590d66 0x1cc01984ef0192))) (q (q (w 0xfc02780010db6 0x1cc213803309de 0x37c0d5403f885a 0x16203ec3b7077a) (w 0x10b43cd81f90e76 0x1f416e8477085e 0x123c2d389a30b96 0x178c29d85ed026a)) (q (w 0x8ac28f867f0f6e 0x1664d382370472 0x1f0c100829f028d 0x27541fe8219124a) (w 0x1c1405686d1030e 0x16438981410e4e 0x16543b7862d0c8a 0x1a1c32687ad0bda)))) (q (q (q (w 0x147c33f86850cfa 0x16600086db0aa6 0xa4443389450005 0x74405c8ae900aa) (w 0x2fa02ac0090e06 0x1e3c31686410f32 0xdc02a86230f5a 0x172c30885c1085e)) (q (w 0x3842d385ab0dda 0x1c0c367805b001a 0x1c9438881d1085a 0x1b6c22f80590e72) (w 0x242a981350002 0x10744c0895c806f 0x18b4320869507fa 0x15631187ad0c4e))) (q (q (w 0x5c317817d05a9 0x219c1a586bb007a 0x2ca02cc009083a 0x17b41fe8981126e) (w 0x190c32086310f6e 0x154574829100b2 0x1c0c02d800d08b2 0x1ce4392871103a2)) (q (w 0x4d400086db09de 0x246202cc0090aa6 0xedc308830304fe 0x189c2dd85bf15d2) (w 0x14fc34a868f00f2 0x107c20e852304de 0x1a0401e86410cfe 0x19144ae889680f3))))) (q (q (q (q (w 0x8e411b8293007a 0x269c405867f0d0e 0x1e603c83ed0a3e 0x1e437d80450df1) (w 0x116400b8082808b 0x1c4c38280ab0a3e 0x436d84ef008a 0x218a00bc553026a)) (q (w 0x3402d828f00aa 0x1c440e8870300b2 0xdc00b87390e4a 0x109c019803f026a) (w 0x1b6c2658073018e 0x117c27785530002 0x2422e40018012 0xce0048724802f))) (q (q (w 0x1cca01bc0090e05 0x242bd403f8012 0x156004820e808b 0x1e0202cc00910f1) (w 0x24044405b8012 0x26004896280e7 0x1b6a03cc3cf0db5 0xf6c4a8407d878e)) (q (w 0x1be1cf806e8107 0x1332009c4110025 0xd740324027804e 0x16002812e80cb) (w 0x1b6a044c2ef0db5 0x101c36d409d85ea 0x2ae20586da814f 0x1b6a056c3d70db5)))) (q (q (q (w 0x28c36d40af87a6 0x2ce1ec86da8147 0x1b6a05ccb3d0db5 0xed417b40bd8792) (w 0x31e1da83e4817f 0x32200dc01b003d 0xc433e401f8e82 0x4cc2c740318cfe)) (q (w 0xa8c305860f0b06 0x163c07581088197 0x32c307860900a2 0x202c14881870546) (w 0x1914342876f0a4a 0xef2028c5210d0e 0x17b428c8467042e 0x29c01a40cf8cba))) (q (q (w 0x9ac2ac40a78156 0x29c02b40ab9472 0x2e401380a1014a 0x2cc05684290052) (w 0x2122013ca4d0856 0x17c423488350502 0xccc3a540578e96 0xc4407440a19472)) (q (w 0x3042ab40a5844e 0x1f2053c51907de 0x10bc05c40898112 0x10bc02340b9885a) (w 0x1f446080bc808f 0x1ed42a5854f034a 0x1ecc0578553008a 0xe04066855080fb))))))) (q (q (q (q (q (q (w 0x10c205ec029117e 0x158c2b081370092 0x5bc21840c18296 0x52c0ec80490182) (w 0x49c02d40498ac2 0xa9c5a7808312f2 0x3061cf8397072a 0x13c54689dd00f5)) (q (w 0xe7c3a783970182 0x5640f9407b8ae2 0x4a403782a70cf6 0x20c1cf804912f2) (w 0x2c844bc86768093 0x12400b805900de 0x5e0ef808306b2 0x1ea024c4a70179))) (q (q (w 0x4a40fc8017802e 0xe7c041804912f2 0x1661f787d68093 0x7e05d804f003d) (w 0x18c03dc7d50089 0x153a05ec54f0aa2 0xa640eb40c1808a 0x1ee03d854e819b)) (q (w 0xe7c144842b0091 0x15433b404995a6 0x153c1cf82890092 0x3460ca83968093) (w 0x235a066c0610199 0x1baa069c6d907fe 0xfbc16340d79446 0x3763d986e681b7)))) (q (q (q (w 0x148c33e87a7023e 0xfac1f7871481bf 0x26094800881c3 0x240fc40e38796) (w 0x22fc03580e28013 0x49c00440e387b6 0x1ecc41e400983f2 0x1ee03d8a4c81cb)) (q (w 0x1a1c32280e10839 0x1f603e86e681d3 0x47c03e87d50aa1 0x19f43d3806300f6) (w 0x34e06986e680fb 0xa340e5834b01d1 0x1ac02e8b2100b6 0x2bc069837906f6))) (q (q (w 0x34e03e867d0f4e 0x34c08f80e101c9 0x1e9c322807d015e 0x32419a867d0d0e) (w 0x5e45a0805880fb 0x166064801f0dce 0xd5401a88e30729 0x2c8422c82a700de)) (q (w 0x1ac02e81db00b6 0x18c0418029073e 0x18ac06d405d9042 0x7c02e86e702f2) (w 0x2f405780590192 0x1124218405980fa 0x7d402a8125029a 0xe1414b82bb03f2))))) (q (q (q (q (w 0x30403a87a90702 0x38c06f405d80b2 0x16405780c9003e 0x281c08f405980ba) (w 0xa3c3cf405d8496 0xeb4524811d0706 0x32400f805900c2 0x324012809080b3)) (q (w 0x164024802580b2 0xdac1b4858a8093 0x17643028267076e 0x41c21b84350246) (w 0x19fc590864d0bda 0x7cc290813f03c2 0xfa423c81a300b6 0x5c1ac80d115a2))) (q (q (w 0x60c0bc802503be 0x12445f83db06f2 0x464064801f06da 0x129a00bc05915a6) (w 0x15441c282990012 0x9400488be804b 0x5e00b805915a6 0x292408e818d0705)) (q (w 0x32400b8061075a 0xa3c04f81f8802f 0x11e4064801f070a 0x5c0a980630aa2) (w 0x240f28016804b 0x372004c025117e 0x2bc293867d0f4e 0x32400f805d004a)))) (q (q (q (w 0x21403081f90f36 0x25c3fc40498012 0x1b644e38067166e 0x19fc33e85ed0c5a) (w 0x2d7202cc1190a4e 0x1640098069017e 0x151c0938383052e 0x46401288bf07b6)) (q (w 0x1841d681f90092 0x7c00b80d50012 0x2c35640098192 0x244bc80c90106) (w 0x1cdc12886f08017 0xf6c066800a8027 0x1092004c00912f2 0x25ec34e400b9072))) (q (q (w 0xd7447e40178c02 0x9dc0c58272803f 0x100419483b6804b 0x16611f807a8093) (w 0x1cea02dc23f0a99 0xb9421580170852 0x8fc02c831b0052 0x11402d8009118e)) (q (w 0x16609c810a802f 0x1fb402c884701ad 0x242202cc7590dce 0x204117822d028a) (w 0x80c4288277004a 0xe9c03386b90152 0x16641578395073a 0x1a1c344864d0b92)))))) (q (q (q (q (q (w 0xfa42f484c30cfe 0x28e42ad85590156 0x1bc428f867d0f4e 0x1b9c02c872b0026) (w 0x564d580148027 0x1b9c36f84af16f5 0x4e3ac80170026 0x197432680151075)) (q (w 0x5744cd874b0be2 0x19f43d3867f1472 0x2d0437088770dbe 0x32428f86e70026) (w 0x29fa00ac4270027 0x5e12380b3015a 0x70c4b480430429 0x5c51c885307de))) (q (q (w 0x24ac28f867f0bda 0x19f434387a70c8a 0x24e443b40438a3e 0x1b9c00480170086) (w 0x10e00a8013008a 0xfc25a84270065 0x16600980430dce 0x5a031c0ad0111)) (q (w 0x4c02286e707de 0x4c022801680cf 0x2d41408936802f 0xedc491801b0092) (w 0x19b43f187e506e6 0x189c43581110bda 0x1a8435280a70c9e 0xd742ab889f0d46)))) (q (q (q (w 0x117c3738067002e 0x2401b803f0026 0x10c00a803300b2 0x1f54051869c8027) (w 0x562158027047e 0x5e2418837086d 0x210c00b83510015 0x193432285990c36)) (q (w 0x148c33f86870d12 0x2400986d709de 0x2ea005c4c304d6 0x155436f800b00e2) (w 0x2e03b83fb07f2 0x4c00a875916f5 0x1b72005c0770016 0x15a00bc6df097e))) (q (q (w 0x19fc342865d0ede 0x1b7402e851f02ca 0x5c3ef86df04a6 0xfbc1fc83fb0016) (w 0x5e00486d68017 0x10403680ff0241 0x12941b085ef11fa 0xbc51c86d90982)) (q (w 0x19f431687a70aae 0x1a1c322867f0f5a 0x13bc004851f0dbe 0x54478401b8026) (w 0x19f43d3801b0026 0x1c00580170a3e 0x19140ff40078016 0x5c03280158d0e))))) (q (q (q (q (w 0x13bc0d484c10c36 0x155c33f85ed0026 0x6e33e87a7005e 0x1bfc1ae89f714dd) (w 0x4c27780090036 0x1e9c003817f0016 0x324373851f0cfa 0x274a005c427000f)) (q (w 0x293411380b3015a 0x6e24a80b9047e 0x7a40f385e50b05 0xa4c41c40278a32) (w 0x4fc09480250362 0x1b04094873f0306 0x1a243b78599000a 0xa428f835f0d0a))) (q (q (w 0x18c4bc84f50166 0x183c2d985e90bde 0x9c1fc83fb0b1e 0xfa41fa8a250142) (w 0x47c36e86d5092a 0x2c003801b0dae 0x23c4004801309de 0x147c33f867d0f4e)) (q (w 0x1b9c00980070036 0x27dc36e40058192 0x1400484270dae 0x1606486e7000e) (w 0x270439f804d0a49 0x5c50f811d047e 0x1e00281190dc2 0x2e04c81870b6d)))) (q (q (q (w 0x1e36f80070da9 0x268c0f485870015 0x202c14881af08f6 0x1c0b186df06ba) (w 0x1a14336801706ba 0x147c34386450cfa 0x1e00281190dc2 0x1f5458780c50149)) (q (w 0x2e565823f00b6 0x159c07e84ab0061 0x5432283e90366 0x33c170801f0d0e) (w 0xa440f385870c3e 0x1eb42f781e906de 0x71a009c11906ba 0xa44049858301fa))) (q (q (w 0x7c1b781e90906 0x17bc00981630c8a 0x19fc33e86870f5a 0x15c427786d50a3e) (w 0x5c002811906ba 0x1c2b8800b0dbe 0x22c44994007800a 0x1b740d789250072)) (q (w 0x109c37080770db2 0xa4402689c1023a 0x7c1b78371030e 0x1eb43b7862d0c8a) (w 0x1a1433e86870c9a 0x4641ae851f0cfe 0x5c00280070002 0x7401686588017)))))))) (q (q (q (q (q (w 0x1b8436e805110ae 0x27040fa811d03fa 0x19142cc8371009a 0x1a1c34482930f5a) (w 0x147c405831f0cfe 0x2a242b680350496 0xe240d080c3084e 0x8fc00781730016)) (q (w 0x1c000811906ba 0x62005c017000a 0x1b6434089250072 0x67421f400f80ee) (w 0x17bc0f485830196 0x3c1c484270dba 0x1b8436a81af02c6 0xdbc1b881870522))) (q (q (w 0x1eb43b7862d0c8a 0x19fc342867d0d0e 0x408c835d0a3e 0x1c00486d7000a) (w 0x19fa002c0c90016 0x221a003c51f007a 0x63c21b40098916 0x14a005c4910a7a)) (q (w 0x7b4012400f832e 0x3c06c8255139a 0x1edc00586890b32 0x6d433f896d0c9a) (w 0x19f43d386850ede 0x124402f400b8a42 0x4e00280b0801f 0x7c200ac0050dc9)))) (q (q (q (w 0x140394017800a 0x6e002808c8033 0x31a00ec00503d5 0x23c00c4005800a) (w 0x6652c81a115fa 0x1fe44e389010fcd 0x69c00485a8803f 0xe0a480028013)) (q (w 0x1c02012c0130031 0x40400a4027800e 0xb602786d68053 0x1e4078809d0115) (w 0x88c3e3826301ce 0x2e410389a90622 0x1edc0e9842f0052 0x1e2017c51f0cfe))) (q (q (w 0xc4411187c708ea 0xa405c89a9044e 0xbe01780148063 0xbc03f80070059) (w 0xc40db402d802a 0xc6016802f8e82 0x8c06281150255 0x74c50080050796)) (q (w 0x1844a78ab70532 0xd8c4c08094800b 0x6e42aa86d90a76 0x191400288e7146a) (w 0x1a1c3db87a70c5a 0xa4290867f0cfa 0x8e402940058e82 0x1fc00386d68047))))) (q (q (q (q (w 0x1b9c0168031000a 0x1bf40bf8022800b 0x160028014800f 0x5400280010055) (w 0x26c3a081c4800b 0x46400b4023800a 0x12340044017800a 0xec409825304ca)) (q (w 0x203c0068027134e 0x1fc37383ef0a3e 0x640154009800a 0xa401180170012) (w 0x1632004c0050026 0x17440c883b70602 0x14fc1f58363016e 0x7429d87f9003e))) (q (q (w 0x3600280290422 0x1b9c00482690035 0x32009c119000a 0x1edc2f6862d0c8a) (w 0x147c33f867d0d0e 0x11f2004c0130012 0x19fc3db853b084e 0x5400480050a3e)) (q (w 0x3c30e8086800b 0x1afc24787b90472 0x191409f80050016 0x2636e85210d0e) (w 0x2600480050175 0x2e01480010049 0x123c005804b0e1d 0x23dc00481190002)))) (q (q (q (w 0xa004c813090a 0x18642e889af04fe 0x14ec18380210b1a 0x1eb43db85ed137a) (w 0x202c33f8239046e 0xa4108851f134e 0x8ac023400386ba 0x1402a82050f72)) (q (w 0x24017400d8012 0xc0038706801f 0x3c44387b90322 0x1a1433e876f0f4e) (w 0x1410285210cfe 0xe006845f0012 0x14003c205110d 0xe00188f70012))) (q (q (w 0x4003c8f7000d 0x60018009000a 0x123c24280110e1d 0x2c28f80010232) (w 0x1410288870006 0x2400280070012 0x19fc3db81d3084e 0x6480150a3e)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h27 h32 h44 h46 h48 h50 h52 h58 h59 h61 h64 h89 h90 h91 h100 h105 h114 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u32 Z1393 32),Z2396,Z3633⟩,⟨(R Z552 u44 44),(R u1 Z1653 1),(R u50 Z2759 50),Z3860⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u6 Z1915 6),Z2890,Z4119⟩,⟨(R Z1053 u69 69),(R (R Z2166 u105 105) u122 122),Z3318,(R Z1053 u69 69)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1476 u89 89) u125 125),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3696⟩,⟨Z613,Z1763,Z2794,Z3882⟩,⟨(R u50 Z858 50),(R u7 Z1962 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4153⟩,⟨(R u70 Z1100 70),Z2252,Z3353,(R u70 Z1100 70)⟩⟩,⟨⟨(R u1 Z382 1),Z1516,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3759⟩,⟨(R u70 Z664 70),(R u100 Z1833 100),Z2820,(R (R Z4033 u27 27) u91 91)⟩,⟨Z952,(R u71 Z2000 71),(R (R (R Z3182 u46 46) u61 61) u64 64),Z952⟩,⟨(R u71 Z1148 71),Z2306,Z3415,(R u71 Z1148 71)⟩⟩,⟨⟨(R u90 Z463 90),(R Z1584 u96 96),(R (R Z2721 u49 49) u61 61),Z3811⟩,⟨(R u7 Z706 7),Z1866,Z2850,(R (R Z4073 u27 27) u91 91)⟩,⟨Z1002,(R u57 Z2074 57),Z3245,Z1002⟩,⟨(R (R Z1213 u72 72) u96 96),(R Z2377 u112 112),Z3505,(R (R Z1213 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u90 Z1416 90),Z2420,Z3642⟩,⟨Z569,(R u113 (R u65 Z1676 65) 113),(R u50 Z2766 50),Z3864⟩,⟨(R u1 Z795 1),(R u70 Z1935 70),Z2902,Z4123⟩,⟨(R u6 Z1069 6),Z2170,Z3323,(R u6 Z1069 6)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1480 u89 89) u125 125),(R u121 (R u113 Z2528 113) 121),Z3712⟩,⟨Z622,(R u100 Z1775 100),(R Z2805 u114 114),Z3886⟩,⟨(R u90 Z882 90),(R u7 Z1971 7),Z3095,Z4157⟩,⟨Z1110,Z2259,Z3373,Z1110⟩⟩,⟨⟨(R u65 Z405 65),(R Z1531 u96 96),(R Z2645 u123 123),Z3764⟩,⟨(R u70 Z673 70),(R u100 Z1838 100),Z2829,Z4039⟩,⟨(R Z976 u52 52),Z2005,Z3200,(R Z976 u52 52)⟩,⟨(R u71 Z1156 71),(R (R Z2325 u105 105) u125 125),Z3437,(R u71 Z1156 71)⟩⟩,⟨⟨Z481,(R u32 Z1590 32),(R (R Z2726 u49 49) u61 61),Z3827⟩,⟨(R u71 Z721 71),Z1880,Z2856,Z4079⟩,⟨Z1013,(R u57 Z2081 57),(R (R Z3259 u123 123) u125 125),Z1013⟩,⟨(R u57 Z1235 57),Z2382,Z3545,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨Z141,Z1428,Z2425,Z3661⟩,⟨Z577,(R u50 Z1701 50),(R u50 Z2771 50),Z3874⟩,⟨(R u1 Z806 1),(R u70 Z1944 70),Z2908,Z4129⟩,⟨(R u6 Z1077 6),Z2201,Z3331,(R u6 Z1077 6)⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1485 32),(R (R u113 Z2537 113) u114 114),Z3719⟩,⟨(R Z631 u69 69),Z1783,Z2809,Z4021⟩,⟨Z905,(R u7 Z1977 7),(R (R Z3099 u122 122) u123 123),Z4161⟩,⟨(R u7 Z1120 7),(R u100 Z2269 100),Z3380,(R u7 Z1120 7)⟩⟩,⟨⟨Z428,(R u32 Z1538 32),Z2682,Z3780⟩,⟨(R u70 Z679 70),(R u100 Z1846 100),Z2837,Z4046⟩,⟨Z988,(R (R Z2034 u8 8) u36 36),(R (R Z3209 u122 122) u125 125),Z988⟩,⟨(R u32 Z1172 32),Z2360,Z3446,(R u32 Z1172 32)⟩⟩,⟨⟨Z504,(R (R u32 Z1609 32) u64 64),Z2736,Z3831⟩,⟨(R u71 Z729 71),Z1889,Z2862,Z4086⟩,⟨Z1032,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3292,Z1032⟩,⟨(R u90 Z1312 90),(R u48 Z2386 48),Z3591,(R u90 Z1312 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1451 u61 61),(R Z2433 u112 112),Z3670⟩,⟨Z590,(R u100 Z1730 100),Z2783,Z3878⟩,⟨(R u113 (R u65 Z834 65) 113),(R u70 Z1950 70),(R u57 Z2928 57),Z4136⟩,⟨(R u70 Z1093 70),(R (R Z2220 u105 105) u123 123),Z3339,(R u70 Z1093 70)⟩⟩,⟨⟨(R u1 Z370 1),(R u32 Z1497 32),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3737⟩,⟨(R u6 Z644 6),(R u100 Z1826 100),Z2813,Z4028⟩,⟨Z931,(R u71 Z1993 71),Z3158,Z4165⟩,⟨(R u7 Z1130 7),(R (R Z2299 u46 46) u61 61),Z3386,(R u7 Z1130 7)⟩⟩,⟨⟨Z451,Z1576,(R u100 Z2692 100),Z3789⟩,⟨(R u7 Z694 7),(R u100 Z1850 100),Z2843,(R (R Z4067 u27 27) u91 91)⟩,⟨Z997,(R (R Z2061 u72 72) u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64),Z997⟩,⟨Z1190,Z2365,Z3495,Z1190⟩⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R (R u32 Z1613 32) u64 64),Z2753,Z3837⟩,⟨(R u48 Z746 48),(R Z1901 u69 69),(R (R Z2881 u52 52) u64 64),Z4113⟩,⟨Z1041,Z2156,(R (R Z3314 u96 96) u112 112),Z1041⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u48 Z2390 48),Z3617,(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u32 Z1394 32),Z2398,Z3635⟩,⟨(R Z553 u44 44),(R u1 Z1655 1),(R u50 Z2760 50),Z3861⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u6 Z1918 6),Z2893,Z4120⟩,⟨Z1057,(R (R Z2167 u105 105) u122 122),Z3319,Z1057⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1477 u89 89) u125 125),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3707⟩,⟨Z616,(R (R Z1768 u3 3) u36 36),(R Z2800 u114 114),Z3883⟩,⟨(R (R Z866 u2 2) u26 26),(R u7 Z1965 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4154⟩,⟨(R u70 Z1102 70),Z2253,Z3357,(R u70 Z1102 70)⟩⟩,⟨⟨(R u1 Z385 1),Z1517,(R (R Z2617 u49 49) u52 52),Z3760⟩,⟨(R u70 Z667 70),(R u100 Z1834 100),Z2821,Z4034⟩,⟨Z953,(R u71 Z2002 71),(R (R (R Z3183 u46 46) u58 58) u61 61),Z953⟩,⟨(R u71 Z1150 71),Z2311,Z3417,(R u71 Z1150 71)⟩⟩,⟨⟨(R u90 Z466 90),(R (R Z1585 u91 91) u96 96),(R (R Z2722 u49 49) u61 61),Z3823⟩,⟨(R u71 Z714 71),Z1869,Z2853,(R (R Z4074 u27 27) u91 91)⟩,⟨Z1003,(R u57 Z2076 57),Z3247,Z1003⟩,⟨(R (R Z1214 u72 72) u96 96),(R Z2378 u112 112),Z3512,(R (R Z1214 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u90 Z1417 90),Z2421,Z3644⟩,⟨Z574,(R u65 Z1679 65),Z2767,Z3866⟩,⟨(R u1 Z798 1),(R u70 Z1938 70),Z2903,Z4126⟩,⟨(R u6 Z1071 6),Z2181,Z3325,(R u6 Z1071 6)⟩⟩,⟨⟨(R u7 Z296 7),Z1481,(R u121 (R u113 Z2529 113) 121),Z3713⟩,⟨Z625,(R u100 Z1777 100),Z2806,Z4015⟩,⟨(R (R Z894 u66 66) u114 114),(R u7 Z1973 7),Z3096,Z4158⟩,⟨(R u7 Z1113 7),(R u100 Z2263 100),Z3375,(R u7 Z1113 7)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1534,Z2678,Z3775⟩,⟨(R u70 Z674 70),(R u100 Z1839 100),Z2834,Z4042⟩,⟨(R Z977 u52 52),Z2011,(R (R Z3205 u122 122) u125 125),(R Z977 u52 52)⟩,⟨Z1158,(R Z2326 u125 125),Z3441,Z1158⟩⟩,⟨⟨Z487,(R u32 Z1593 32),Z2729,Z3828⟩,⟨(R u71 Z723 71),Z1881,Z2857,Z4080⟩,⟨Z1022,(R u57 Z2083 57),(R (R Z3260 u123 123) u125 125),Z1022⟩,⟨(R (R Z1237 u26 26) u27 27),(R u48 Z2383 48),Z3550,(R (R Z1237 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z1431,Z2427,Z3663⟩,⟨Z578,(R u50 Z1710 50),Z2777,Z3875⟩,⟨(R u1 Z809 1),(R u70 Z1946 70),Z2909,Z4130⟩,⟨(R u70 Z1086 70),Z2214,Z3333,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1490,(R u50 Z2560 50),Z3721⟩,⟨(R u6 Z635 6),Z1786,Z2810,Z4022⟩,⟨Z911,(R u7 Z1978 7),(R (R Z3100 u122 122) u123 123),Z4162⟩,⟨(R u7 Z1122 7),(R Z2272 u112 112),Z3382,(R u7 Z1122 7)⟩⟩,⟨⟨Z434,(R u32 Z1543 32),(R u100 Z2683 100),Z3784⟩,⟨Z682,(R u100 Z1847 100),Z2839,Z4047⟩,⟨Z989,Z2040,Z3211,Z989⟩,⟨(R u32 Z1178 32),Z2361,Z3456,(R u32 Z1178 32)⟩⟩,⟨⟨Z507,(R (R u32 Z1610 32) u64 64),(R u113 Z2738 113),Z3832⟩,⟨(R u71 Z730 71),Z1892,Z2869,Z4087⟩,⟨Z1034,(R (R Z2142 u46 46) u58 58),Z3295,Z1034⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u48 Z2387 48),Z3613,(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1456,(R u48 Z2444 48),Z3689⟩,⟨Z599,(R (R Z1744 u66 66) u114 114),Z2787,Z3879⟩,⟨(R u113 (R u65 Z837 65) 113),(R u70 Z1951 70),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4137⟩,⟨(R u70 Z1095 70),(R Z2221 u123 123),Z3341,(R u70 Z1095 70)⟩⟩,⟨⟨(R u1 Z373 1),(R u90 Z1512 90),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3739⟩,⟨(R u6 Z647 6),(R u100 Z1827 100),Z2814,Z4029⟩,⟨(R (R Z945 u67 67) u91 91),(R u71 Z1994 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4166⟩,⟨(R u71 Z1139 71),(R (R Z2300 u46 46) u61 61),Z3388,(R u71 Z1139 71)⟩⟩,⟨⟨(R u90 Z453 90),(R (R Z1581 u91 91) u96 96),(R u100 Z2693 100),Z3801⟩,⟨(R u7 Z695 7),(R u100 Z1851 100),Z2846,(R (R Z4068 u27 27) u91 91)⟩,⟨Z998,(R u57 Z2067 57),(R (R (R Z3234 u59 59) u61 61) u64 64),Z998⟩,⟨Z1193,Z2372,Z3496,Z1193⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z1640,(R u50 Z2754 50),Z3854⟩,⟨(R u48 (R u32 Z749 32) 48),Z1905,(R (R Z2884 u52 52) u64 64),Z4114⟩,⟨Z1045,Z2161,(R (R Z3315 u96 96) u112 112),Z1045⟩,⟨(R (R u90 Z1321 90) u122 122),(R u48 Z2392 48),Z3618,(R (R u90 Z1321 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1395,Z2399,Z3639⟩,⟨Z561,(R u65 Z1670 65),(R u50 Z2764 50),Z3862⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R u6 Z1921 6),Z2896,Z4121⟩,⟨(R u6 Z1060 6),(R (R Z2168 u105 105) u122 122),Z3320,(R u6 Z1060 6)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1478 u125 125),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3708⟩,⟨Z618,(R (R Z1769 u3 3) u36 36),(R Z2801 u114 114),Z3884⟩,⟨(R u90 Z873 90),(R u7 Z1967 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4155⟩,⟨(R u70 Z1103 70),(R u100 Z2257 100),Z3359,(R u70 Z1103 70)⟩⟩,⟨⟨(R u65 Z396 65),(R u90 Z1525 90),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3762⟩,⟨(R u70 Z668 70),(R u100 Z1836 100),Z2823,Z4037⟩,⟨Z963,(R u71 Z2003 71),(R (R (R Z3184 u46 46) u58 58) u64 64),Z963⟩,⟨(R u71 Z1152 71),Z2317,Z3420,(R u71 Z1152 71)⟩⟩,⟨⟨(R Z469 u66 66),(R u32 Z1588 32),(R Z2724 u61 61),Z3824⟩,⟨(R u71 Z717 71),(R Z1874 u5 5),Z2854,(R (R Z4075 u27 27) u91 91)⟩,⟨Z1004,(R u57 Z2078 57),Z3257,Z1004⟩,⟨(R (R Z1215 u72 72) u96 96),(R Z2379 u112 112),Z3519,(R (R Z1215 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1421,Z2422,Z3645⟩,⟨Z575,(R u113 (R u65 Z1682 65) 113),Z2768,Z3868⟩,⟨(R u1 Z800 1),(R u70 Z1940 70),Z2906,Z4127⟩,⟨(R u6 Z1073 6),(R (R Z2191 u44 44) u59 59),Z3327,(R u6 Z1073 6)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u32 Z1483 32),(R u121 (R u113 Z2531 113) 121),Z3716⟩,⟨(R Z627 u69 69),(R u100 Z1778 100),Z2807,(R (R Z4017 u27 27) u91 91)⟩,⟨Z898,(R u7 Z1974 7),Z3097,Z4159⟩,⟨(R u7 Z1116 7),(R u100 Z2264 100),Z3376,(R u7 Z1116 7)⟩⟩,⟨⟨Z421,(R u32 Z1536 32),(R u100 Z2679 100),Z3776⟩,⟨(R u70 Z676 70),(R u100 Z1841 100),Z2835,Z4043⟩,⟨Z979,(R u48 Z2019 48),(R (R Z3206 u122 122) u125 125),Z979⟩,⟨Z1163,(R (R Z2327 u105 105) u125 125),Z3443,Z1163⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u32 Z1595 32),(R u113 Z2732 113),Z3829⟩,⟨(R u71 Z726 71),Z1883,Z2858,Z4084⟩,⟨(R Z1025 u5 5),Z2117,(R (R Z3263 u123 123) u125 125),(R Z1025 u5 5)⟩,⟨(R u90 Z1307 90),(R u48 Z2384 48),Z3555,(R u90 Z1307 90)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z1434,(R Z2430 u112 112),Z3665⟩,⟨Z579,(R (R Z1715 u2 2) u36 36),Z2781,Z3876⟩,⟨(R u65 Z824 65),(R u70 Z1947 70),Z2910,Z4131⟩,⟨(R u70 Z1089 70),(R (R Z2217 u105 105) u123 123),Z3335,(R u70 Z1089 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1491,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3733⟩,⟨(R u6 Z638 6),Z1789,Z2811,Z4026⟩,⟨(R (R Z919 u3 3) u27 27),(R u71 Z1988 71),(R (R Z3101 u122 122) u123 123),Z4163⟩,⟨(R u7 Z1127 7),Z2276,Z3384,(R u7 Z1127 7)⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),(R u32 Z1544 32),(R u100 Z2690 100),Z3786⟩,⟨Z686,(R u100 Z1848 100),Z2840,(R (R Z4063 u27 27) u91 91)⟩,⟨Z992,(R u100 Z2043 100),Z3231,Z992⟩,⟨(R u32 Z1181 32),Z2362,Z3488,(R u32 Z1181 32)⟩⟩,⟨⟨Z513,(R (R u32 Z1611 32) u64 64),(R u113 Z2745 113),Z3833⟩,⟨(R u71 Z732 71),Z1895,Z2875,Z4088⟩,⟨Z1035,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3301,Z1035⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u48 Z2388 48),Z3615,(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1457,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3690⟩,⟨(R Z601 u5 5),Z1746,Z2788,Z3880⟩,⟨Z845,Z1952,Z3052,Z4138⟩,⟨(R u70 Z1097 70),(R (R Z2222 u105 105) u123 123),Z3351,(R u70 Z1097 70)⟩⟩,⟨⟨(R u1 Z376 1),(R u90 Z1513 90),Z2594,Z3756⟩,⟨(R u6 Z650 6),(R u100 Z1828 100),Z2815,Z4030⟩,⟨(R (R Z948 u67 67) u91 91),(R u71 Z1997 71),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4167⟩,⟨(R u71 Z1144 71),(R (R Z2301 u46 46) u61 61),Z3390,(R u71 Z1144 71)⟩⟩,⟨⟨(R u90 Z457 90),(R (R Z1582 u91 91) u96 96),(R Z2695 u114 114),Z3803⟩,⟨(R u7 Z700 7),Z1852,Z2847,(R (R Z4071 u27 27) u91 91)⟩,⟨Z999,(R u57 Z2070 57),(R (R Z3235 u61 61) u64 64),Z999⟩,⟨Z1202,Z2374,Z3498,Z1202⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u1 Z1644 1),Z2755,Z3858⟩,⟨(R u48 (R u32 Z755 32) 48),(R u6 Z1909 6),(R (R Z2885 u52 52) u64 64),Z4117⟩,⟨Z1048,(R (R Z2164 u105 105) u122 122),(R (R Z3316 u96 96) u112 112),Z1048⟩,⟨Z1375,Z2393,Z3619,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u90 Z1415 90),Z2419,Z3641⟩,⟨Z567,(R u65 Z1673 65),(R u50 Z2765 50),Z3863⟩,⟨Z792,(R u6 Z1924 6),Z2897,Z4122⟩,⟨(R u6 Z1063 6),(R Z2169 u122 122),Z3321,(R u6 Z1063 6)⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1479 u89 89) u125 125),(R u121 (R u113 Z2525 113) 121),Z3710⟩,⟨Z619,(R u100 Z1774 100),(R Z2802 u114 114),Z3885⟩,⟨(R u90 Z876 90),(R u7 Z1968 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4156⟩,⟨Z1105,(R u100 Z2258 100),Z3372,Z1105⟩⟩,⟨⟨(R u65 Z399 65),(R u90 Z1526 90),(R u113 Z2632 113),Z3763⟩,⟨(R u70 Z670 70),(R u100 Z1837 100),Z2824,Z4038⟩,⟨(R Z973 u52 52),(R u71 Z2004 71),Z3198,(R Z973 u52 52)⟩,⟨(R u71 Z1153 71),(R (R Z2323 u105 105) u125 125),Z3427,(R u71 Z1153 71)⟩⟩,⟨⟨Z474,(R u32 Z1589 32),(R (R Z2725 u49 49) u61 61),Z3826⟩,⟨(R u71 Z720 71),(R Z1875 u5 5),Z2855,(R (R Z4076 u27 27) u91 91)⟩,⟨Z1011,(R u57 Z2080 57),(R (R Z3258 u123 123) u125 125),Z1011⟩,⟨(R u57 Z1234 57),(R Z2381 u112 112),Z3521,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1426 u91 91) u96 96),Z2424,Z3651⟩,⟨Z576,Z1693,(R u50 Z2770 50),Z3873⟩,⟨(R u1 Z804 1),(R u70 Z1941 70),Z2907,Z4128⟩,⟨(R u6 Z1074 6),(R (R Z2193 u44 44) u59 59),Z3328,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1484 32),(R u121 (R u113 Z2532 113) 121),Z3718⟩,⟨(R Z628 u69 69),(R u100 Z1780 100),Z2808,Z4018⟩,⟨Z902,(R u7 Z1976 7),Z3098,Z4160⟩,⟨(R u7 Z1118 7),Z2265,Z3378,(R u7 Z1118 7)⟩⟩,⟨⟨Z425,(R u32 Z1537 32),(R u100 Z2681 100),Z3778⟩,⟨(R u70 Z677 70),(R u100 Z1844 100),Z2836,Z4045⟩,⟨Z985,(R u48 Z2025 48),(R (R Z3207 u122 122) u125 125),Z985⟩,⟨(R u32 Z1168 32),(R (R Z2328 u105 105) u125 125),Z3445,(R u32 Z1168 32)⟩⟩,⟨⟨Z501,(R u32 Z1599 32),(R u113 Z2733 113),Z3830⟩,⟨(R u71 Z727 71),Z1886,Z2859,Z4085⟩,⟨Z1031,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3291,Z1031⟩,⟨(R u90 Z1309 90),(R u48 Z2385 48),Z3557,(R u90 Z1309 90)⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z1445,(R Z2432 u112 112),Z3666⟩,⟨Z580,(R u100 Z1721 100),Z2782,Z3877⟩,⟨(R u113 (R u65 Z828 65) 113),(R u70 Z1949 70),Z2911,Z4134⟩,⟨(R u70 Z1091 70),(R (R Z2219 u105 105) u123 123),Z3337,(R u70 Z1091 70)⟩⟩,⟨⟨Z368,(R u32 Z1496 32),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3735⟩,⟨(R u6 Z641 6),(R Z1798 u67 67),Z2812,Z4027⟩,⟨Z925,(R u71 Z1991 71),(R (R Z3102 u122 122) u123 123),Z4164⟩,⟨(R u7 Z1129 7),(R (R Z2297 u46 46) u61 61),Z3385,(R u7 Z1129 7)⟩⟩,⟨⟨(R u90 Z450 90),Z1575,Z2691,Z3787⟩,⟨(R u7 Z691 7),(R u100 Z1849 100),Z2841,(R (R Z4066 u27 27) u91 91)⟩,⟨Z995,(R u100 Z2049 100),(R (R (R Z3232 u59 59) u61 61) u64 64),Z995⟩,⟨(R Z1186 u8 8),Z2363,Z3491,(R Z1186 u8 8)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R (R u32 Z1612 32) u64 64),(R Z2750 u125 125),Z3835⟩,⟨Z735,(R Z1900 u69 69),(R (R Z2880 u52 52) u64 64),Z4089⟩,⟨Z1039,Z2154,(R (R Z3313 u96 96) u112 112),Z1039⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u48 Z2389 48),Z3616,(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1468,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3691⟩,⟨Z610,Z1760,Z2793,Z3881⟩,⟨(R u50 Z849 50),Z1958,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4139⟩,⟨(R u70 Z1099 70),(R u100 Z2251 100),Z3352,(R u70 Z1099 70)⟩⟩,⟨⟨(R u1 Z379 1),(R u90 Z1514 90),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3758⟩,⟨(R Z656 u46 46),(R u100 Z1830 100),Z2817,Z4031⟩,⟨Z951,(R u71 Z1999 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z951⟩,⟨(R u71 Z1146 71),Z2304,Z3412,(R u71 Z1146 71)⟩⟩,⟨⟨(R u90 Z459 90),(R (R Z1583 u91 91) u96 96),Z2700,Z3806⟩,⟨(R u7 Z701 7),Z1860,Z2849,(R (R Z4072 u27 27) u91 91)⟩,⟨Z1001,(R u57 Z2072 57),(R (R Z3236 u59 59) u64 64),Z1001⟩,⟨(R (R Z1210 u72 72) u96 96),(R Z2376 u112 112),Z3501,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨Z527,(R u1 Z1647 1),(R u50 Z2758 50),Z3859⟩,⟨(R u48 (R u32 Z758 32) 48),(R u6 Z1912 6),Z2887,Z4118⟩,⟨(R Z1051 u69 69),(R Z2165 u105 105),Z3317,(R Z1051 u69 69)⟩,⟨(R u32 Z1392 32),Z2394,Z3632,(R u32 Z1392 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
