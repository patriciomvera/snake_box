import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s1666827 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 122060556427466) (lf 141841429446674) (lf 141841429446674)) (node (lf 270365) (lf 1941613) (lf 270365) (lf 270365)) (node (lf 3557187619) (lf 139104060407996) (lf 3557187619) (lf 3557187619)) (node (lf 1441185969646010416) (lf 3482023) (lf 1441185969646010416) (lf 1441185969646010416))) (node (node (lf 1695919) (lf 8523604047) (lf 1695919) (lf 1695919)) (node (lf 95668787273890) (lf 62129856929895) (lf 95668787273890) (lf 95668787273890)) (node (lf 846776247694688404) (lf 3195139) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 126457663250626) (lf 3539327) (lf 126457663250626) (lf 126457663250626))) (node (node (lf 101165808386184) (lf 876643) (lf 101165808386184) (lf 101165808386184)) (node (lf 837765199746654370) (lf 140203773452463) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 105015911276699) (lf 3195163) (lf 105015911276699) (lf 105015911276699)) (node (lf 14027432133) (lf 139650057355316) (lf 14027432133) (lf 14027432133))) (node (node (lf 10805813397) (lf 128108608643271) (lf 10805813397) (lf 10805813397)) (node (lf 12819243183) (lf 1859763) (lf 12819243183) (lf 12819243183)) (node (lf 139100906021037) (lf 3359067) (lf 139100906021037) (lf 139100906021037)) (node (lf 6107586579) (lf 128658296356966) (lf 6107586579) (lf 6107586579)))) (node (node (node (lf 13020446866) (lf 1810525) (lf 13020446866) (lf 13020446866)) (node (lf 2885984291) (lf 8389533805) (lf 2885984291) (lf 2885984291)) (node (lf 12148170899) (lf 210015244501054) (lf 12148170899) (lf 12148170899)) (node (lf 13624713411) (lf 3187075) (lf 13624713411) (lf 13624713411))) (node (node (lf 10403111059) (lf 17114587355) (lf 10403111059) (lf 10403111059)) (node (lf 128104447402149) (lf 69826438324327) (lf 128104447402149) (lf 128104447402149)) (node (lf 12416622761) (lf 3449251) (lf 12416622761) (lf 12416622761)) (node (lf 58829979623499) (lf 119858042454056) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 10404368998033204142098) (lf 15772475619) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11611234469) (lf 1974385) (lf 11611234469) (lf 11611234469)) (node (lf 855787295844155546) (lf 3457321) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15906611405) (lf 1917034) (lf 15906611405) (lf 15906611405))) (node (node (lf 14832607389) (lf 1071984270166769830) (lf 14832607389) (lf 14832607389)) (node (lf 16040452267) (lf 2097336) (lf 16040452267) (lf 16040452267)) (node (lf 851282596235411612) (lf 3473761) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1605780) (lf 131957099724906) (lf 1605780) (lf 1605780)))) (node (node (node (lf 1417373) (lf 14832853197) (lf 1417373) (lf 1417373)) (node (lf 29140078370853) (lf 139104127639725) (lf 29140078370853) (lf 29140078370853)) (node (lf 1482805) (lf 140203706269886) (lf 1482805) (lf 1482805)) (node (lf 1613893) (lf 3416479) (lf 1613893) (lf 1613893))) (node (node (lf 1286293) (lf 17114587343) (lf 1286293) (lf 1286293)) (node (lf 102816082665643) (lf 132507192090831) (lf 102816082665643) (lf 102816082665643)) (node (lf 1531963) (lf 3178765) (lf 1531963) (lf 1531963)) (node (lf 129207314800843) (lf 139649252048936) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 837756402579759250) (lf 15772442787) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 15906349229) (lf 1657386792661942320) (lf 15906349229) (lf 15906349229)) (node (lf 4094124085) (lf 3391797) (lf 4094124085) (lf 4094124085)) (node (lf 14966972619) (lf 119859250413626) (lf 14966972619) (lf 14966972619))) (node (node (lf 14966595743) (lf 16175145129) (lf 14966595743) (lf 14966595743)) (node (lf 8781505959783715651750) (lf 208915598770236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8523341855) (lf 3457381) (lf 8523341855) (lf 8523341855)) (node (lf 1622166) (lf 139654083887216) (lf 1622166) (lf 1622166)))) (node (node (node (lf 385055) (lf 16980353181) (lf 385055) (lf 385055)) (node (lf 99517413531813) (lf 1135039063399415980) (lf 99517413531813) (lf 99517413531813)) (node (lf 11363464594523139899412) (lf 17249050865) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 13691822274) (lf 3383707) (lf 13691822274) (lf 13691822274))) (node (node (lf 1302679) (lf 6376104017) (lf 1302679) (lf 1302679)) (node (lf 129205167038635) (lf 140203773485287) (lf 129205167038635) (lf 129205167038635)) (node (lf 105016045559963) (lf 3211535) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241755205) (lf 126455917625396) (lf 6241755205) (lf 6241755205))) (node (node (lf 6241624093) (lf 195720318058532) (lf 6241624093) (lf 6241624093)) (node (lf 7449468971) (lf 9445818464107209818288) (lf 7449468971) (lf 7449468971)) (node (lf 68723570810909) (lf 3391803) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040845519) (lf 128657491050586) (lf 16040845519) (lf 16040845519))) (node (node (lf 12819095703) (lf 1071986469458690218) (lf 12819095703) (lf 12819095703)) (node (lf 97318524526761) (lf 139104127525053) (lf 97318524526761) (lf 97318524526761)) (node (lf 139650796044462) (lf 3375473) (lf 139650796044462) (lf 139650796044462)) (lf 12765570287955625000986)))) (node (node (node (node (lf 1335443) (lf 122060556427418) (lf 1335443) (lf 1335443)) (node (lf 10805821596) (lf 7584194667) (lf 10805821596) (lf 10805821596)) (node (lf 3557187603) (lf 2089087) (lf 3557187603) (lf 3557187603)) (node (lf 1441185969646010400) (lf 3391859) (lf 1441185969646010400) (lf 1441185969646010400))) (node (node (lf 13825851550) (lf 8523603999) (lf 13825851550) (lf 13825851550)) (node (lf 1384489) (lf 69826572574827) (lf 1384489) (lf 1384489)) (node (lf 846777897163456660) (lf 3219847) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5436399685) (lf 98967321215016) (lf 5436399685) (lf 5436399685))) (node (node (lf 50031738724379) (lf 811075) (lf 50031738724379) (lf 50031738724379)) (node (lf 1417261) (lf 9372026984762366017742) (lf 1417261) (lf 1417261)) (node (lf 105015911211163) (lf 3244315) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832771277) (lf 1523770) (lf 14832771277) (lf 14832771277))) (node (node (lf 14832378013) (lf 1071984270166999238) (lf 14832378013) (lf 14832378013)) (node (lf 16040468655) (lf 1851570) (lf 16040468655) (lf 16040468655)) (node (lf 139100906021021) (lf 3391835) (lf 139100906021021) (lf 139100906021021)) (node (lf 14832672917) (lf 131956831289446) (lf 14832672917) (lf 14832672917)))) (node (node (node (lf 1122313) (lf 8389369947) (lf 1122313) (lf 1122313)) (node (lf 15235063971) (lf 8389501005) (lf 15235063971) (lf 15235063971)) (node (lf 12550824099) (lf 140754603065566) (lf 12550824099) (lf 12550824099)) (node (lf 15235326147) (lf 3219847) (lf 15235326147) (lf 15235326147))) (node (node (lf 1220629) (lf 14967070879) (lf 1220629) (lf 1220629)) (node (lf 128105521160357) (lf 69826438291535) (lf 128105521160357) (lf 128105521160357)) (node (lf 12416622761) (lf 3482023) (lf 12416622761) (lf 12416622761)) (node (lf 58829979639883) (lf 126455112319016) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 120409073885339) (lf 15504007363) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992683) (lf 62129856946225) (lf 12684992683) (lf 12684992683)) (node (lf 846779546229620890) (lf 3162411) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7449731147) (lf 1966192) (lf 7449731147) (lf 7449731147))) (node (node (lf 2214846491) (lf 1071983720075411622) (lf 2214846491) (lf 2214846491)) (node (lf 12819226791) (lf 1900728) (lf 12819226791) (lf 12819226791)) (node (lf 1135011022027194524) (lf 3375461) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 14966907031) (lf 138554169589866) (lf 14966907031) (lf 14966907031)))) (node (node (node (lf 1679517) (lf 16980353243) (lf 1679517) (lf 1679517)) (node (lf 3557105701) (lf 139104396091597) (lf 3557105701) (lf 3557105701)) (node (lf 11363464596172608782372) (lf 17249067261) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 565315) (lf 3441021) (lf 565315) (lf 565315))) (node (node (lf 1482901) (lf 17114587295) (lf 1482901) (lf 1482901)) (node (lf 129204361732267) (lf 132507192090799) (lf 129204361732267) (lf 129204361732267)) (node (lf 11584834534455804051498) (lf 3195149) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 129207314768067) (lf 1474612) (lf 129207314768067) (lf 129207314768067))) (node (node (lf 981871590655615122) (lf 195720318304324) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8707709976289488486564) (lf 1657386792527724592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 33539064504365) (lf 3424565) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040714443) (lf 126456320278586) (lf 16040714443) (lf 16040714443))) (node (node (lf 10671579287) (lf 131957033582760) (lf 10671579287) (lf 10671579287)) (node (lf 1450033) (lf 208915598639164) (lf 1450033) (lf 1450033)) (node (lf 140200551866543) (lf 3359079) (lf 140200551866543) (lf 140200551866543)) (node (lf 14899789974) (lf 139654889193596) (lf 14899789974) (lf 14899789974)))) (node (node (node (lf 148439304618014) (lf 1135028616763637916) (lf 148439304618014) (lf 148439304618014)) (node (lf 98967322140834) (lf 1080994218401956012) (lf 98967322140834) (lf 98967322140834)) (node (lf 11363464596172608667668) (lf 141304291885296) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1630279) (lf 3408255) (lf 1630279) (lf 1630279))) (node (node (lf 12416376981) (lf 1585318752055590944) (lf 12416376981) (lf 12416376981)) (node (lf 102816082649251) (lf 131407411994799) (lf 102816082649251) (lf 102816082649251)) (node (lf 103916399648923) (lf 3244303) (lf 103916399648923) (lf 103916399648923)) (node (lf 13758980293) (lf 128654940913716) (lf 13758980293) (lf 13758980293))) (node (node (lf 10537361557) (lf 1892455) (lf 10537361557) (lf 10537361557)) (node (lf 4228243495) (lf 811059) (lf 4228243495) (lf 4228243495)) (node (lf 103916399665325) (lf 3408193) (lf 103916399665325) (lf 103916399665325)) (node (lf 925777) (lf 131956025983066) (lf 925777) (lf 925777))) (node (node (lf 14966579351) (lf 1071986469458493610) (lf 14966579351) (lf 14966579351)) (node (lf 132503030849709) (lf 140754468831452) (lf 132503030849709) (lf 132503030849709)) (node (lf 139650796044446) (lf 3408241) (lf 139650796044446) (lf 139650796044446)) (lf 122610379350219)))) (node (node (node (node (lf 1597587) (lf 120960977551514) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 68727060930667) (lf 1335331) (lf 1335331)) (node (lf 12550840499) (lf 210015244632158) (lf 12550840499) (lf 12550840499)) (node (lf 5033730115) (lf 3252619) (lf 5033730115) (lf 5033730115))) (node (node (lf 1812111379) (lf 69825364451359) (lf 1812111379) (lf 1812111379)) (node (lf 26940786663461) (lf 62129856929871) (lf 26940786663461) (lf 26940786663461)) (node (lf 1515577) (lf 3227907) (lf 1515577) (lf 1515577)) (node (lf 581701) (lf 1376296) (lf 581701) (lf 581701))) (node (node (lf 50031738707987) (lf 7181492323) (lf 50031738707987) (lf 50031738707987)) (node (lf 3020251173) (lf 9372026984762366017710) (lf 3020251173) (lf 3020251173)) (node (lf 855787295844221098) (lf 3277083) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832738501) (lf 1785946) (lf 14832738501) (lf 14832738501))) (node (node (lf 12684861589) (lf 1071984270166999206) (lf 12684861589) (lf 12684861589)) (node (lf 11745452199) (lf 17248886969) (lf 11745452199) (lf 11745452199)) (node (lf 139100905971885) (lf 3318163) (lf 139100905971885) (lf 139100905971885)) (node (lf 1802436) (lf 138553901154406) (lf 1802436) (lf 1802436)))) (node (node (node (lf 1376393) (lf 8389369933) (lf 1376393) (lf 1376393)) (node (lf 15235080355) (lf 8389500973) (lf 15235080355) (lf 15235080355)) (node (lf 12550824083) (lf 140754603065534) (lf 12550824083) (lf 12550824083)) (node (lf 13624729795) (lf 3375485) (lf 13624729795) (lf 13624729795))) (node (node (lf 151734483853330) (lf 140202699612367) (lf 151734483853330) (lf 151734483853330)) (node (lf 1400875) (lf 69826438291503) (lf 1400875) (lf 1400875)) (node (lf 1515701) (lf 3547567) (lf 1515701) (lf 1515701)) (node (lf 129207314784459) (lf 128654135607336) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 120409073901723) (lf 15504007331) (lf 120409073901723) (lf 120409073901723)) (node (lf 15906218155) (lf 1657386792662171728) (lf 15906218155) (lf 15906218155)) (node (lf 855786745484361882) (lf 3309867) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6375989319) (lf 2064508) (lf 6375989319) (lf 6375989319))) (node (node (lf 6375858207) (lf 16175145191) (lf 6375858207) (lf 6375858207)) (node (lf 16040452263) (lf 2072701) (lf 16040452263) (lf 16040452263)) (node (lf 1564735) (lf 3391845) (lf 1564735) (lf 1564735)) (node (lf 1818822) (lf 139653681234026) (lf 1818822) (lf 1818822)))) (node (node (node (lf 1679533) (lf 14832853149) (lf 1679533) (lf 1679533)) (node (lf 10773132750418941878306) (lf 139104396091565) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 11363464596172608782356) (lf 141304359002353) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 630853) (lf 3473789) (lf 630853) (lf 630853))) (node (node (lf 12147990677) (lf 1144036915530023070) (lf 12147990677) (lf 12147990677)) (node (lf 102815948431523) (lf 140203907735759) (lf 102815948431523) (lf 102815948431523)) (node (lf 11584834534455804051482) (lf 3260685) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 981897982156300482) (lf 102266661453876) (lf 981897982156300482) (lf 981897982156300482))) (node (node (lf 2214830107) (lf 195720318304292) (lf 2214830107) (lf 2214830107)) (node (lf 1433647) (lf 141303419363561) (lf 1433647) (lf 1433647)) (node (lf 68723570860085) (lf 3473717) (lf 68723570860085) (lf 68723570860085)) (node (lf 14966972615) (lf 128655343566906) (lf 14966972615) (lf 14966972615))) (node (node (lf 12819095707) (lf 1925227) (lf 12819095707) (lf 12819095707)) (node (lf 3288719401) (lf 141304224653533) (lf 3288719401) (lf 3288719401)) (node (lf 140200551866527) (lf 3424615) (lf 140200551866527) (lf 140200551866527)) (lf 1794139))) (node (node (node (lf 1433759) (lf 1826911) (lf 1433759) (lf 1433759)) (node (lf 56627600613411) (lf 1135039063399170220) (lf 56627600613411) (lf 56627600613411)) (node (lf 846777897163571364) (lf 3162371) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15503777987) (lf 3441023) (lf 15503777987) (lf 15503777987))) (node (node (lf 87970997764232) (lf 1859683) (lf 87970997764232) (lf 87970997764232)) (node (lf 129205167055019) (lf 140203773485263) (lf 129205167055019) (lf 129205167055019)) (node (lf 103916399583387) (lf 3178773) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832738507) (lf 131953475846196) (lf 14832738507) (lf 14832738507))) (node (node (lf 12684861595) (lf 1612349146651181126) (lf 12684861595) (lf 12684861595)) (node (lf 7449600047) (lf 679987) (lf 7449600047) (lf 7449600047)) (node (lf 103916399665309) (lf 3440961) (lf 103916399665309) (lf 103916399665309)) (node (lf 14027440332) (lf 138553095848026) (lf 14027440332) (lf 14027440332))) (node (node (lf 14966841503) (lf 1062978719843958954) (lf 14966841503) (lf 14966841503)) (node (lf 1466419) (lf 140754468831420) (lf 1466419) (lf 1466419)) (node (lf 139650795946142) (lf 3441009) (lf 139650795946142) (lf 139650795946142)) (lf 122610379350171)))) (node (node (node (node (lf 1597603) (lf 122060489179290) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 8389501035) (lf 2617548835) (lf 2617548835)) (node (lf 12148170915) (lf 210015244632126) (lf 12148170915) (lf 12148170915)) (node (lf 13356277955) (lf 3449251) (lf 13356277955) (lf 13356277955))) (node (node (lf 10403094675) (lf 14967070927) (lf 10403094675) (lf 10403094675)) (node (lf 10920724719606218129416) (lf 69826572574823) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 3825639465) (lf 3416479) (lf 3825639465) (lf 3825639465)) (node (lf 663623) (lf 102265856147496) (lf 663623) (lf 663623))) (node (node (lf 10404224882845128286226) (lf 7181459523) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4094009381) (lf 8855513644349823500462) (lf 4094009381) (lf 4094009381)) (node (lf 855787295844221082) (lf 3309861) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15906480325) (lf 1884262) (lf 15906480325) (lf 15906480325))) (node (node (lf 14832345237) (lf 1044962122311188646) (lf 14832345237) (lf 14832345237)) (node (lf 12819226795) (lf 2097384) (lf 12819226795) (lf 12819226795)) (node (lf 139100905971869) (lf 3375457) (lf 139100905971869) (lf 139100905971869)) (node (lf 1802388) (lf 139653412798566) (lf 1802388) (lf 1802388)))) (node (node (node (lf 147339658756124) (lf 8389369885) (lf 147339658756124) (lf 147339658756124)) (node (lf 29139809902627) (lf 139104127639757) (lf 29139809902627) (lf 29139809902627)) (node (lf 837768498751226002) (lf 140754602934462) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15235342531) (lf 3391869) (lf 15235342531) (lf 15235342531))) (node (node (lf 1220755) (lf 140202699612319) (lf 1220755) (lf 1220755)) (node (lf 10994736874783114616866) (lf 140203907735787) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1515689) (lf 3383707) (lf 1515689) (lf 1515689)) (node (lf 129206509461699) (lf 138549740404776) (lf 129206509461699) (lf 129206509461699))) (node (node (lf 120409073868947) (lf 15772442819) (lf 120409073868947) (lf 120409073868947)) (node (lf 15906218149) (lf 1657386792662171696) (lf 15906218149) (lf 15906218149)) (node (lf 1548349) (lf 3375413) (lf 1548349) (lf 1548349)) (node (lf 13893198023) (lf 2080894) (lf 13893198023) (lf 13893198023))) (node (node (lf 10805829783) (lf 15638257833) (lf 10805829783) (lf 10805829783)) (node (lf 16040583343) (lf 208915598770268) (lf 16040583343) (lf 16040583343)) (node (lf 8523341883) (lf 3424613) (lf 8523341883) (lf 8523341883)) (node (lf 1818774) (lf 138554572243056) (lf 1818774) (lf 1818774)))) (node (node (node (lf 13691617436) (lf 16980353229) (lf 13691617436) (lf 13691617436)) (node (lf 99517145063587) (lf 1135039063399416012) (lf 99517145063587) (lf 99517145063587)) (node (lf 11363446580124630417428) (lf 17249067249) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 13758931139) (lf 3359103) (lf 13758931139) (lf 13758931139))) (node (node (lf 1237139) (lf 778333) (lf 1237139) (lf 1237139)) (node (lf 129204227498147) (lf 140203907735727) (lf 129204227498147) (lf 129204227498147)) (node (lf 105016045559987) (lf 3293453) (lf 105016045559987) (lf 105016045559987)) (node (lf 1053955576194228418) (lf 119858847760436) (lf 1053955576194228418) (lf 1053955576194228418))) (node (node (lf 1946378261) (lf 195719646969892) (lf 1946378261) (lf 1946378261)) (node (lf 4228259887) (lf 132507057856721) (lf 4228259887) (lf 4228259887)) (node (lf 8389107765) (lf 3359035) (lf 8389107765) (lf 8389107765)) (node (lf 16040714439) (lf 126458467762266) (lf 16040714439) (lf 16040714439))) (node (node (lf 14966579355) (lf 1071986469458690250) (lf 14966579355) (lf 14966579355)) (node (lf 7583703081) (lf 141304224522429) (lf 7583703081) (lf 7583703081)) (node (lf 105015844126878) (lf 3285391) (lf 105015844126878) (lf 105015844126878)) (lf 12765570287955625001034))) (node (node (node (lf 1695903) (lf 8523604059) (lf 1695903) (lf 1695903)) (node (lf 56628003282983) (lf 1957999) (lf 56628003282983) (lf 56628003282983)) (node (lf 846777897163571348) (lf 3187075) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15503843527) (lf 3473791) (lf 15503843527) (lf 15503843527))) (node (node (lf 101165137297544) (lf 843875) (lf 101165137297544) (lf 101165137297544)) (node (lf 129205167022243) (lf 140203773485231) (lf 129205167022243) (lf 129205167022243)) (node (lf 105015911276715) (lf 3227925) (lf 105015911276715) (lf 105015911276715)) (node (lf 15906480331) (lf 138550545711156) (lf 15906480331) (lf 15906480331))) (node (node (lf 14832345243) (lf 1612349146651181094) (lf 14832345243) (lf 14832345243)) (node (lf 11879702695) (lf 203416228479026) (lf 11879702695) (lf 11879702695)) (node (lf 139100906021045) (lf 3522881) (lf 139100906021045) (lf 139100906021045)) (node (lf 6107586627) (lf 139652607492186) (lf 6107586627) (lf 6107586627))) (node (node (lf 270367) (lf 1071985919098699946) (lf 270367) (lf 270367)) (node (lf 3959857203) (lf 140754468700348) (lf 3959857203) (lf 3959857203)) (node (lf 4228259873) (lf 3457393) (lf 4228259873) (lf 4228259873)) (lf 122610245001371)))))
set_option maxRecDepth 65536 in
private def p1666827 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a21fac05b002d 0x62413b43f78066 0xca41c943f98316 0x6a1fec2ef07f7) (w 0xe2c19c43ff8672 0xc86000801b0642 0xa24200c15705e1 0xa4414780168807)) (q (w 0xc741c48330851f 0x9f2198c001001e 0x2202c24f0366 0xc8c199431d863a) (w 0xcce19c8323801e 0x5a0d6c1ad002d 0x9e413f80d1037e 0x10260b1828e880f))) (q (q (w 0xdc2205c24905c5 0x13c10143718656 0x5d41198310881b 0xad418a830a881f) (w 0x5d40b98022862b 0x6fe0df82fa8823 0x75e0eb80ef0045 0x9520dfc1bd037d)) (q (w 0x5540894413847e 0xcbc1ab441581fe 0x7ce11481f286af 0x8a20bc399072d) (w 0xe441c74419856e 0xcae19583488837 0xe5c1978379059d 0xcbc1cb83088693)))) (q (q (q (w 0xe2c1a04397869e 0x6c02483390683 0xa5614a80168673 0xd421b6c39106d9) (w 0xd6e1ad83518722 0xd9a1c5c0eb0045 0x97a1b3c305082e 0x97220ec23f054e)) (q (w 0xd4a20fc2a7047e 0xa4c14a442187f6 0xa5621082f28527 0xc121b5c41706d5) (w 0x61c0d044238556 0x109e09682ea884b 0xe32214c12d05d1 0x494174442b882e))) (q (q (w 0xbf410c8292885b 0xff41b7442f85fe 0x55c17943fd84a6 0x10ce14382ee8863) (w 0x6a18ec31f0639 0xa0c129431f8666 0xbc221ac2410667 0xa041804437850e)) (q (w 0x10ee0ed82d28873 0xdba21ec1db0599 0x29416743fb87f6 0x10fe1fd8436814b) (w 0xe4c194836f04a9 0x1106154825c8653 0x81a196c32d06bd 0x90412a435f836e))))) (q (q (q (q (w 0x111615183048887 0x102223c0f7059d 0x54409a4449825a 0xdd61c383748897) (w 0x1136015819103d1 0x113e150824504b9 0xbca228c0930225 0xe641bc44538856)) (q (w 0xc9c1c782ee88ab 0xcbc1c682ee864f 0x554179432f86e6 0xa5614a8112871f) (w 0xd7e002804f06bd 0x6a22bc28505dd 0xa0c221401b8676 0x110e0b783068677))) (q (q (w 0xb4422cc38106fd 0xcbc20f445b873e 0xe1c1b7432f8512 0xca619482ee86df) (w 0xc9e166832706f5 0xc2a22ec0f705a5 0x3fc089445f8626 0x118e032829288c3)) (q (w 0xf82232c189036d 0xc3a233c23f0482 0x104601184110466 0xb5c0ee81c305f5) (w 0x77607f83c28387 0xb6417c846303cd 0x8cc0e1817701c2 0xc5c186830b0462)))) (q (q (q (w 0x7ba0bbc31705ce 0x8cc18781c380f2 0x5dc15a82b70046 0x5de18b842f062e) (w 0xc3216bc2310629 0x104415bc2b702e6 0x5de16b831702ee 0xb9a16bc38305bd)) (q (w 0xa1416642df862e 0x5a217cc1db0542 0x5a18ac013002a 0x5e21c1c219042e) (w 0x7ba0bcc17b003a 0x5a0bdc07900fa 0x804068805d037e 0x118e10982ff0406))) (q (q (w 0xa6e00980110535 0xa5e14b80150531 0x5340a2805d080d 0x101e20d837a8533) (w 0x11541b9446985e2 0x7b222ac2cd06e7 0xaa4182446b843a 0x326064814488db)) (q (w 0xb32237c20b05dd 0xe041b4446988d2 0xd9419b436986fe 0x5641794337801e) (w 0xe1c1a94159841e 0xbce13782ea841f 0x5aa0d1c1a30599 0x6ec232416b802a)))))) (q (q (q (q (q (w 0xca6144832886a7 0x3a000c3250001 0xe641b0400f866a 0xcd61c88358864b) (w 0xb5a1acc39106c5 0xe241a542d78722 0xcfe1c2833e8697 0x3a000c3850001)) (q (w 0xda4169400f86ee 0x33413f42d38476 0x49c22840cd84ee 0x24c20a436181fe) (w 0x9dc066829c86c7 0x7921b2c189032e 0x792033c1e900ce 0x472033c0670436))) (q (q (w 0x22e08382e30116 0xb8a10dc24b04c5 0xa1c1f44369849e 0x90412943778512) (w 0x119c143825286ff 0xe161bf83ec8703 0xfb21c3c07700a1 0xf7a1c2c385050e)) (q (w 0x1dc02943898416 0xa1e14383c880a7 0x8a14cc0bf0531 0x9ea119c2310466) (w 0x5441b040b38166 0xe460b7839706c3 0x10ea022c0450661 0xcfc1a1439781ee)))) (q (q (q (w 0x1ac19fc049005a 0x4d40c18055004a 0x49c0c04055822a 0xcb41d0406b81ee) (w 0xe660ed83e88687 0x2460a980910225 0x4520a9c0f70301 0x27419043df82a2)) (q (w 0x77c16b409d813e 0x113408b409f848e 0x45e1b6835104ae 0xe44123c21f0789) (w 0x216bc3cf074a 0xb5c1d941e183c2 0x24607f809085af 0xe1a190c21303cd))) (q (q (w 0x5c0df8205004e 0x344231832100ca 0x6fe10982ff05f6 0xbf21a8c1d106a5) (w 0x9419f4387851e 0x36606c8338867f 0x15219cc131037d 0x83c07f816f02a2)) (q (w 0xcb41cd8335073a 0xce41e640558742 0xac0f342d785ae 0x113610781150673) (w 0x4d212cc09304b1 0x9e2228c11500ae 0x118e1478251016e 0xe72232c35b0229))))) (q (q (q (q (w 0xa8c1de444d889a 0x83c1b144718776 0x11d61c784738726 0xce604983390231) (w 0xe34107835708a1 0xe3a0acc1590726 0x5540ac4451846e 0x1134184415981fe)) (q (w 0x5541c7820908a2 0x11ce239844d81fe 0x4cc183802501b1 0xd5c20b8115026a) (w 0x11441c9838d041e 0x3fc0aa82230442 0x6405740d982b2 0xd341a28049086e))) (q (q (w 0x941068337001e 0x4d409980c50112 0xcd42308115071e 0xe741cd820f0836) (w 0x5540ac80d90612 0xb5c0b7842d01fe 0xc22007c3cf03ea 0x82c10f838f0856)) (q (w 0xb5c0b784728033 0xea40b780188093 0x10b400782d70092 0xec41c484748033) (w 0x3c00c83b1024e 0x812007c3b305ae 0x53c21c401980ee 0x944171404984b2)))) (q (q (q (w 0x15609380548113 0x66200cc0190401 0x118c1a940c5830e 0xfd4028801f0012) (w 0x6ec0c48031005e 0x80410181e703ca 0x1541098309043a 0x1560fa8131053e)) (q (w 0x64404980490231 0x83c0f381e50056 0x154183839d06de 0xf340b780ff0426) (w 0x5bc12383088093 0xc7404f80ae80ab 0x23c016833d0696 0x24404080f5004a))) (q (q (w 0x45423081350266 0x49c016c1830302 0x3fc1ed816f02a2 0x544035408f866a) (w 0x23c048c16f00d7 0xe6c1d0820f065a 0x3c18c8055073a 0xcd4196802c801f)) (q (w 0xe741cd83a1041e 0x5bc0a881270612 0x12400783dd043e 0x142007c3a501fe) (w 0x82419c402d8062 0xe6c107841b071e 0x3fc0b78309073a 0xcfc09a404982aa))))))) (q (q (q (q (q (q (w 0xe341078357022a 0x49c0ac844d0726 0x12410f822302de 0x3e007815501fe) (w 0xe92024c421071d 0x662007c3cf001e 0x23e0c480558376 0x104a007c00f0765)) (q (w 0x27e20e8289014a 0xc22052c15102a5 0x2960b780a50686 0x2be21a836b0889) (w 0xc1422282a707c1 0x3d6049833a81b3 0x3d2052c1270149 0x5a208cc35506e2))) (q (q (w 0x754212413181a2 0x1b41ff413583e2 0xdcc167406d839a 0xa2406d80d7083a) (w 0xc8c03640d7854e 0x31c0ca805901ae 0x94c17782f1060e 0xdbc20d84170826)) (q (w 0xa241be837b06f2 0xb32036c2a7047e 0xa9c144806d034e 0x11640d1825280db) (w 0xc141ce839f06de 0xa9c11f828900da 0xd1c200809480db 0x21c0dc8059066e)))) (q (q (q (w 0x27c17782f1018e 0x11642098253083a 0xe7c1b783750836 0x8fc144839d0736) (w 0x8e41664059854e 0x974197837506fa 0xa9c02c830500da 0x44a02cc289047e)) (q (w 0x83c12a806d85b6 0xdb41bd408786de 0x21a04fc447012b 0x31e0ab81270126) (w 0x35e0a380cb0299 0x58c06dc1c7002d 0x84c17f82fb02c2 0x59c00b4147837e))) (q (q (w 0xcc08f415382ca 0x1c60388082823f 0x20a0acc1d10409 0xfe020803f00de) (w 0xba2037c39305e1 0x1dc0a44165825e 0x2f413c416780fa 0x83c1c984308307)) (q (w 0x5cc0a64115822a 0x73412e41a3817a 0xc4416a830e834f 0x8040ec82768373) (w 0x64c1218256837f 0x7d611581ee839b 0x60e12482bb0305 0x142024c0490829))))) (q (q (q (q (w 0x71c0cc405d80ba 0x88615083ba841b 0x220acc1590405 0x95a083c1070212) (w 0x1b61b7820f00da 0xbfc17d81630525 0x47e082811e8213 0x5a0efc1df03c1)) (q (w 0x5a0f0c1c900d2 0x9f20adc15b02ba 0xfe402a415d817e 0x88e01981e680ab) (w 0x66211cc18b0419 0x25412942438316 0xa4e027820484ab 0xaee1b883950805))) (q (q (w 0x802167c28907f9 0x31c1c942d58366 0x6340d042d78802 0xc7610f83048343) (w 0xbc2191c1710611 0x73c0d0432d82aa 0x576128815c8343 0xd92122c2450881)) (q (w 0x84162432f8316 0x9d41c042c38586 0x1e603c81d684eb 0x8861de82210771) (w 0xc2a162c23f04a5 0x14203cc30f00f2 0x49c1d243358052 0xce604983a6866f)))) (q (q (q (w 0xc2a19dc1bd036d 0x1cc19a42b5856a 0xb06160831080e7 0x6d2132c26f04c9) (w 0x3020c6c1cf031a 0x9dc13d825101ce 0x3b607680a08183 0x80419ac05f00e5)) (q (w 0x7ce0e9820703e6 0x33e06880cf0245 0xcc031c06303cd 0x8541088016867b) (w 0x2d605a81448423 0x5a0d4c1a9063d 0x11ba0b1c16302c2 0x25c08e431f8512))) (q (q (w 0x6041ad8112812f 0x80402581ac823b 0x19406d41ad8406 0x8ea032c1e703ca) (w 0xa0c04f40db86ce 0x92c004409f81ea 0x10c022423b849a 0x11601c80228087)) (q (w 0x54c04cc0990245 0xcc0f381c50706 0xae4188412387ee 0x5641a9820482a7) (w 0xf2417c83c68497 0x89c10043118796 0x94e1b58252867f 0x93417143438612)))))) (q (q (q (q (q (w 0x73c0ff81ec868b 0xb8a0acc159067e 0x25417c41cf8216 0xbe61f683e7070a) (w 0x73a04bc12b012d 0x24c1d6412b849a 0x119c12b82750776 0xe7418441cf86de)) (q (w 0x16c0f341cf839e 0x39c13c405b80a2 0xa0c1f7433f81de 0x92a1a3c37707d6) (w 0xe00e800300b6 0xc02dc251067d 0x1f403a82028007 0xd2c00180228697))) (q (q (w 0xb94045400382b2 0xb640e081988117 0x70404b82728383 0x22e1a280070116) (w 0x25e1e681cf079d 0xf041f882bb0709 0x94a0e0c3770686 0xfac1f783090506)) (q (w 0x25c13881c107e6 0xd14045809788ce 0x384077816d0322 0xd4c100821d0216) (w 0x5cc12581390602 0xc0ac834b0046 0x5641a5802300b6 0x16e1c283f28007)))) (q (q (q (w 0xfba045c37705e1 0xb20acc3eb0666 0x5041714027804e 0x7060278008805b) (w 0x89c01141cf840a 0xaee01381e684a7 0xf9216cc24b00ea 0xed2178c3eb0552)) (q (w 0xbe41f843338672 0x62400442f987e6 0xb8c0c580088673 0xc125804f0282) (w 0x3fc225414185b2 0xd0e23883c085b3 0xce620683390401 0x15407780b30181))) (q (q (w 0x80a02ac14101de 0xd2c12940b38576 0x1561a580b300aa 0x30613d81430409) (w 0xc16a840d0011 0x302001c0550282 0x1540a080ef011e 0xb560ec80228577)) (q (w 0x5041a5808f0182 0xe02a80030576 0x14202ac15b0241 0x562028c05f00ea) (w 0x17e1b6841b05de 0x81a028c051040d 0x30600f807506a6 0x66202fc34700bd))))) (q (q (q (q (w 0x5060018121838a 0x504002818900a1 0x1460bc82290006 0x5e60e280c503d9) (w 0x4de09f813701a5 0x7b202ac10500a9 0x75c185413f8452 0x7b209fc229027e)) (q (w 0x42c04d42bb84a6 0x43408580088697 0x3021adc2e3069b 0x2e413e40c180fa) (w 0xb6016820686cb 0xd9e0b9822d0045 0x50c103807d05a9 0x62413e833f07f2))) (q (q (w 0x38406941438316 0x4141a540e781ce 0xb61b3802c85ab 0x38417182d5026d) (w 0x3040c382bb04e2 0x1440a0818b0286 0x81a070c0030422 0x39c04b8139043a)) (q (w 0xba204bc16d00aa 0xc6c13980970156 0xaec07780eb04d6 0x84c10880e1005a) (w 0xc0e2819103c6 0x3040c581870312 0xe02881410286 0xb61f182a907d1)))) (q (q (q (w 0xb415382a307c1 0x2cc00f8352805b 0x5bc1ea40518402 0x6640e28200812f) (w 0x90412b40ab811e 0x10ca059c3d50666 0xfb41f9805b07f6 0x1de03b802680b7)) (q (w 0x812060c1dd0765 0x79c070c20100ee 0x4e60cc81bb026f 0x50612880b704f9) (w 0x79a090c1210271 0x146028824b00ee 0x9f202cc0590795 0x6fa03bc27701d2))) (q (q (w 0xc40f340e98362 0x50e0b783d28273 0x50a014c0290011 0x25e18480970552) (w 0x92c1a9801f004d 0x23c09b402781c2 0x4de21f827481c3 0x8440ad80c900a9)) (q (w 0x41411181c503c6 0x53202ac1210006 0x2a407840bf817e 0x7540ec826a8153) (w 0x111415183488193 0x6ec0258016820b 0xc120a1c2010406 0x2ec129415b805a)))))))) (q (q (q (q (q (q (q (w 0x4dc1f940bb828a 0x42c05f41bb87da 0x5760ae81ff017f 0x4840ae808f039d) (w 0x23c100415d8006 0x42c05d415d82ba 0x2ee1a88019039e 0xce40a1810b0169)) (q (w 0x57409080030176 0x12c0b58198816b 0x15405a8351040a 0x56202ac15d0242) (w 0xe6c1b7841b0116 0x6ec0168305073a 0xc5c15b408b88ce 0xb422d83048177))) (q (q (w 0x50e1f6839907d2 0x50c1e582830209 0xa8412a82d082b3 0xf9c1f881db0506) (w 0x3c4079814302b2 0x23416182270046 0xb8c11e8009068a 0x15417d83130632)) (q (w 0x81400c813b027a 0x64410e83510526 0x2d40ae81210006 0x1dc01140558156) (w 0x322055c01901d2 0x37c13540a18142 0x2c405480d2816b 0xf2422283ca8153)))) (q (q (q (w 0x25e04b83048193 0x6240c580ab00a1 0x4ec16a80d281bf 0xaec17180fb0162) (w 0x62c00c8271030e 0x8140258197002e 0x2ac02880550312 0x14602a81890316)) (q (w 0x8b411784190619 0xe741b780b281d3 0xeb204bc097001e 0x2d2059c37f04b2) (w 0x4ec16a80d301c6 0x2d6058827305c6 0xb0c054814f0115 0x5c05a826f01f2))) (q (q (w 0x62c0c38191032e 0x2cc1bf83ba8117 0xd1c1ce836f0153 0x62400c82528167) (w 0x2ce05980c8816b 0x2ac001808b0169 0x12c028821d0316 0x8a402a8189040a)) (q (w 0x14611582ba8097 0x12e02580df00a9 0x64171813b00b9 0x80200cc301040a) (w 0x6240c580190096 0x3a200cc055000a 0x4dc1e4404b862e 0x2c41e68149029e))))) (q (q (q (q (w 0x17604b805a80ab 0x15402e80710891 0x12c11582bb00ee 0x8540f182110426) (w 0x9b40628243001a 0x824001819104e2 0x7f40fd821d038a 0x17c1cd40038032)) (q (w 0xbe4233821d02b6 0x4b4059805a8097 0x12c137831b05d2 0x314121805100ee) (w 0x8740e282090322 0x84c114800303f6 0xe00c81790032 0x81a00cc16f079d))) (q (q (w 0x842025c023009a 0x146027840d01ae 0x1560aa80ff0265 0x16e1f483990599) (w 0x79202ec19b08d5 0x8440d6405f8006 0x146086805080e3 0x22e128810b0531)) (q (w 0x52a04bc21303c9 0x58405c836505c2 0x2c605881448167 0x1c205ac0cf0421) (w 0x84c02f40c9819a 0x33e114830a819b 0x2ae12781b30155 0x22e0b9808b0011)))) (q (q (q (w 0x4fc069c2290385 0x32206bc2290372 0x6f410340c98362 0x5d4028800881bf) (w 0x11602281ee80a3 0x34c0eb81f30045 0x34e187830b01de 0x38e00f801d058d)) (q (w 0x3a61008335040d 0x3c60f781ed0342 0x3ce01682a107d9 0xeea07cc1c90539) (w 0x4bc17540fb8506 0x48618982e681ff 0x782099c31905cd 0x344032413781a2))) (q (q (w 0x34612d80f280cb 0x9a045c2bf0115 0x4dc032402783c6 0x34616480d080cb) (w 0x2ca079c1290245 0x1c08740b38522 0x9c40994123800a 0x16602c83cc826f)) (q (w 0x22c12781b304fd 0x12a045c2bf017a 0x7411780510366 0x12e02680bf003b) (w 0x22c086804f0345 0x8bc0ba830e809b 0xf2414183ca80a3 0x2fe11582528117)))))) (q (q (q (q (q (w 0x436103833b0405 0x22209dc4310765 0xdc0f840898216 0x4f613880fe8217) (w 0x103c0ba804b01c5 0x35c173404b803e 0xf3c02c83c681af 0x38e18d82e680b3)) (q (w 0x13c20680df06bd 0x37e2298304809f 0xb0209fc40708b9 0x254166414382e6) (w 0x556114830e8293 0x5520a3c147012d 0x33a077c0cf01de 0x33e07780d7058e))) (q (q (w 0xc3c18581d70575 0x33c00f8021045a 0x23c11c827e8043 0x34a067c08f04f6) (w 0xaf401140d38452 0x13402882290616 0xbaa010c0d30042 0x2d409683f70006)) (q (w 0x1461118033025a 0xda205ac02f03d1 0x160028007021e 0x1172069c22901e1) (w 0x76c14480c706fa 0x35e1d983a5018f 0x72077c2a108d1 0x184031401d803e)))) (q (q (q (w 0x93c0e040618106 0xaf40d880c9040e 0x55c0774063845a 0xf1c1d983c903b6) (w 0x8a041c3470796 0x134044806380c6 0x32402880828193 0x8418983170096)) (q (w 0x74031404b81a6 0xb3200ec04d0112 0x113c1ba837d068e 0xf941f582a103b6) (w 0x8a40f6819b07de 0xc4c069804b003a 0x22010c021062e 0x67c095801d009e))) (q (q (w 0x8411481ed033a 0x4340098072803b 0xf2a009c0e9036e 0xe2c13283cd01ae) (w 0x102c0a9810702f6 0x7400982490572 0x67403c8313062e 0x8a40f781ed033e)) (q (w 0x4641b040138042 0x8614d8130803b 0x12e0ed82a10599 0x9aa013c0270641) (w 0xbea026c38b018a 0x10ea010c2ff0042 0x87c1e8404f812a 0xcb41d940638426))))) (q (q (q (q (w 0xcf402040738786 0x7b201ac035025a 0x7e00f807b084a 0x2203cc13503dd) (w 0x18a041c0050282 0xf1a031c3050886 0x18c1ce837504ba 0xf3c041802d08ce)) (q (w 0xbd40d0819b0626 0x18e00a80c503ca 0x76c082817f01b5 0xf241e2808b043e) (w 0xa0c16640958796 0x9741f183e103b6 0xe741cf837508b2 0x25604a83068193))) (q (q (w 0x326233802d0192 0x5041b2818f0011 0x974141845481a7 0xf9c1f681db01a2) (w 0x34c23380c907e2 0x25c10482f500c6 0x68406280b503ca 0x18e00a83130336)) (q (w 0xdd41bf81a504b9 0xa0c166837d06de 0x8fc0ed83ed01a2 0x7440598082816b) (w 0x441478053046a 0x46008828f019a 0x14e1f880b507cd 0xf2c041c08b0879)))) (q (q (q (w 0xb40ad839f08b2 0xe410e801100a6 0x18c0f881ed006e 0x8dc04a40118626) (w 0x20c1bc841702b6 0xc0201bc3cb005a 0xb12029c089062a 0x76c06882830292)) (q (w 0xdc1f883e707da 0x65c001800900a6 0xc40178017038e 0xe0c0f281e70322) (w 0x9bc07983130022 0x4607f8165026e 0xf0a00bc2870799 0x21c03740198032))) (q (q (w 0xf3c153831c806f 0x3b41334053878e 0xd4019803e80c7 0xab412f4035825a) (w 0x40c000809d0036 0x47a000c2db0202 0xc9a01fc15f025a 0xc22037c1db0416)) (q (w 0x8a041c30501ba 0x4bc17940878142 0x51403a817c8117 0x85c08440758296) (w 0x8a04ac1630632 0x98a04ec2b10566 0x1f4185406380c6 0xe441e7407d861a))))))) (q (q (q (q (q (q (w 0x10ba050c3b3074a 0xf0a04ac319012a 0x4cc13880950142 0x85c062409582ee) (w 0x7b401d81e703d2 0xba404a821d03de 0xb6201dc3190852 0x6ac0d440438086)) (q (w 0xaf415f8022812b 0x2ce11882b48143 0x3dc141804f01e9 0x4405ac3b1009f) (w 0xfe01f80130782 0x23c100821d015d 0xfc10981e50322 0xfc01d83ca807f))) (q (q (w 0x9e04b80270792 0x7d201fc19d0435 0xdf421e40398072 0x7b40cd841f06ea) (w 0x4c1f982f1043a 0x2be01383ef07ca 0x3641cf84590879 0xfcc05783ef05e2)) (q (w 0x9c1a380270026 0x9c00980e2815f 0x11b402e8244818b 0xb402d843d07c6) (w 0x12c1f3402d868e 0x105c01683ed07e2 0xe541c6837508b2 0x79410482ef0726)))) (q (q (q (w 0x4c0138347015e 0x9c14b80c50006 0x12e139802d8116 0x16e11d82610215) (w 0x17617f8219070d 0x584204838305f5 0x61419840af80ba 0x3160fc81f700ae)) (q (w 0x23c197820d04ed 0xd60068034811f 0x7b2064c4070875 0xe5c1d240cd8466) (w 0x26017800881a7 0x25a017c3130619 0xc8a04bc21301c2 0xaac0d340d9844a))) (q (q (w 0x2cc20840db8846 0x71412140b38176 0xe9416b83b28177 0x376143813d006a) (w 0xfcc1f880c70761 0x31c1d640e18782 0xc340b9823281c7 0x1441a140e98616)) (q (w 0xfcc10483290126 0x90401683b1004e 0xb600983f107da 0xb4013829700bd) (w 0xfbc15083ea805b 0x1164188405187ca 0xd1c1eb846f072a 0xa841e4405f80a2))))) (q (q (q (q (w 0xf2c025805f01db 0x17e06883e68097 0xc7c068c1db027d 0x12c137803481df) (w 0x326064845681e3 0x324079c04f077d 0x13c1db40c981ee 0x32606480f30416)) (q (w 0x11bc1ca845901a5 0x3c406483af0752 0x12c1a3826f0796 0xeb407783d88193) (w 0x9bc06483e907d6 0xf2a025c04b068e 0xb4064c3c90546 0x13c1e0402d8096))) (q (q (w 0x17c13783b1006a 0x472025c3ed07e2 0x2401e40d382a2 0x654021403d80c2) (w 0xdc41ab80a90326 0xb2c1ef8355069e 0x119403581810752 0xbc0b6802702a2)) (q (w 0xe0c06183c3053e 0x10e01683130042 0x25400d81df03ed 0xdec040807f06b2) (w 0x3dc0ed845d05a6 0xe8c1db80fb054a 0xac04280430776 0x6740f581e9007a)))) (q (q (q (w 0x49402d826b009a 0xe0c10b82e90186 0x30401082090796 0x3410e807d004e) (w 0xc4c074823104de 0x117c11980eb01aa 0xb414f804b005e 0xb402583130852)) (q (w 0x3b400e83aa8043 0x59421482210792 0xc4c07483c30796 0x84025802d053e) (w 0x86175801d8192 0x7414f803f06b5 0x22c006803c805b 0x50c0f5802d049a))) (q (q (w 0x103c01f819f0046 0x7c2011c29f003a 0x5cc072814d0052 0x98c04680cd069a) (w 0x7401f802304d2 0x31c1e54023853e 0x882016c3ab0053 0x82017c01d084e)) (q (w 0xb6017802d025e 0x38a017c01d084d 0xbc11082eb025e 0xb41e582a1003a) (w 0x14400e8120805b 0x3241e5805f005a 0xe940688072805b 0xbc011802c805f)))))) (q (q (q (q (q (w 0xf2c142812d025e 0x13c1d740238792 0xf241e58023077e 0x324070812f025a) (w 0xf02011c12d025e 0x4b40118121016a 0x741e580c9025e 0x2ec0f4401d8792)) (q (w 0x74010402383ce 0x9f40e981b4803b 0xc4147402184f2 0x18404380410306) (w 0x7c4031807b05ca 0xd6c044819d03da 0x82016c249015e 0x7a2003c00704a2))) (q (q (w 0xc6067802f8012 0x15405680cf03c9 0xc5c157830d02da 0xfe07380b0807b) (w 0x10617a8139051d 0xe0c17b81290131 0x59c11a40438066 0x7e00f80788097)) (q (w 0x5a406580050041 0xbec17e8069062a 0x8241ab803c800b 0x24c1b18049069e) (w 0x2dc003403d824e 0x1e10b83830426 0x6340d7804b03d9 0x8605c83650042)))) (q (q (q (w 0x1dc15e82330089 0x540de80f904ee 0x56009806703ca 0x54047801f0141) (w 0x93c1288008802b 0xffa00ac0150046 0x11a00fc0d90106 0x2011c02500ae)) (q (w 0x73408980db01b2 0xdbc1078375082e 0x49c11f8393071a 0x55c21883a50126) (w 0x45408180468003 0xd040ef81f90046 0x20c0ab801f0036 0xe34192830902e2))) (q (q (w 0xd406b401b8862 0x5400e401f8116 0x16400983c500de 0xbb41648289003e) (w 0x2e405f8070802b 0x1014018401f817a 0xe4044809d003e 0xa0406e800f0786)) (q (w 0x4f41d28093006e 0x49409683b302ae 0xec1e682df05d6 0xc94062811a8047) (w 0x404081820f00da 0xa541c9838d05ba 0xf14123820b0276 0xdc146828b0046))))) (q (q (q (q (w 0x49409e83a50126 0xecc0ab82df079e 0xec1e682eb025a 0x15c0e5801a8047) (w 0x4040fc81f701be 0xa54024811b05ba 0x105c192809302ae 0x4ec1c9838d041e)) (q (w 0xf3c1d982470416 0xbac16f8125025a 0xf3409e83a5078a 0x2c016401b8076) (w 0x28c07a80a70792 0x3dc1e2830300a6 0xf3a005c03b0796 0x109c09083b3014a))) (q (q (w 0x25a012c03b0796 0x10405580090112 0xc6a004c1e7004e 0x7404f40238046) (w 0xba00ec3cb0792 0xb8c01081230332 0x85c1c181210492 0x1d2010c301000e)) (q (w 0x45c05c80fd007e 0x9411f839b0786 0x26c01083c700a6 0x4941808383000e) (w 0xec00e83cb0126 0x4b41d9812f074a 0x4841e78247078a 0x24400583c2800f)))) (q (q (q (w 0xd741ce83710656 0x64408d806d06aa 0x4940f381e50056 0xecc0498121079e) (w 0xf2c09783a5025a 0xb9c17b814f0076 0xe9400e8041000e 0xec09683b3025e)) (q (w 0x84c004400785ce 0xa2003c2e7000e 0xe9409683b30036 0x2600383cd025e) (w 0x1c00480130045 0x304069400785ce 0x261d983c30032 0xe94173826d0051))) (q (q (w 0x2e21483b302ca 0xba000c20b0001 0xf14001801f080a 0x3c1e180890002) (w 0x3741e383030003 0xb5c140800b04e6 0x10a41d98165074a 0x2cc1e1400385ce)) (q (w 0x37400183cf007a 0xecc0b283a504e6 0xe00582e70852 0x12005c03b04e5) (w 0x2bc124805d00ca 0xf2c005804f0792 0xc1e6803b028e 0xecc0b283a505ce))))))))) (q (q (q (w 0xb413940038852 0xc4c0498009001a 0x44419b83cb01ee 0xe94001803b003a) (w 0x1e00382ea800b 0x9b41e78001078d 0xa0400b83cb062e 0x141e682d7018e)) (q (w 0xe9408880070006 0x5400883cc8003 0x1c00082710796 0x64416783cc8003) (w 0x88c0f482090086 0xbcc1e583c7047e 0xc00382e504e2 0xeca001c0350066))) (w 0x30002 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1666827 : (runProg 5 (evenMask 217) (s1666827,get4 s1666827 0) p1666827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  intro h27 h32 h44 h48 h50 h52 h58 h59 h61 h64 h91 h96 h100 h105 h107 h112 h114 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have u42 := (R u48 (R u44 (R u36 Z2234 36) 44) 48)
  have u60 := (R u48 (R u44 (R u36 Z2240 36) 44) 48)
  have u12 := (R u48 (R u44 (R u36 Z2241 36) 44) 48)
  have u76 := (R (R (R Z4017 u12 12) u27 27) u91 91)
  have u106 := (R (R (R Z4066 u27 27) u42 42) u91 91)
  have u124 := (R (R (R Z4074 u27 27) u60 60) u91 91)
  have good : Claims4 f s1666827 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z2323 u105 105) u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u48 (R u32 Z755 32) 48),Z2753,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,⟨(R u57 Z1225 57),(R (R Z3209 u122 122) u125 125),(R u57 Z1225 57),(R u57 Z1225 57)⟩,⟨(R (R u32 Z1609 32) u64 64),Z3830,(R (R u32 Z1609 32) u64 64),(R (R u32 Z1609 32) u64 64)⟩⟩,⟨⟨(R u71 Z313 71),(R u48 Z2390 48),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z945 u67 67) u91 91),Z2807,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,⟨(R Z1320 u122 122),Z3319,(R Z1320 u122 122),(R Z1320 u122 122)⟩,⟨(R (R Z1795 u67 67) u100 100),Z3886,(R (R Z1795 u67 67) u100 100),(R (R Z1795 u67 67) u100 100)⟩⟩,⟨⟨(R (R u76 Z579 76) u108 108),(R u57 (R u50 Z2493 50) 57),(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨(R Z1051 u69 69),Z2850,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1466,Z3443,Z1466,Z1466⟩,⟨(R u70 Z1944 70),Z4062,(R u70 Z1944 70),(R u70 Z1944 70)⟩⟩,⟨⟨(R u70 Z670 70),Z2623,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u71 Z1144 71),(R u121 Z2943 121),(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨Z1516,Z3733,Z1516,Z1516⟩,⟨(R u57 Z2083 57),Z4153,(R u57 Z2083 57),(R u57 Z2083 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2329,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u1 Z798 1),(R u50 Z2764 50),(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u121 Z1252 121),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u121 Z1252 121),(R u121 Z1252 121)⟩,⟨(R u65 Z1673 65),Z3866,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩,⟨⟨(R u65 Z405 65),(R u107 Z2420 107),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z981,Z2817,Z981,Z981⟩,⟨(R u76 Z1415 76),Z3333,(R u76 Z1415 76),(R u76 Z1415 76)⟩,⟨Z1860,Z4039,Z1860,Z1860⟩⟩,⟨⟨(R Z602 u5 5),(R u121 Z2525 121),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u70 Z1089 70),Z2859,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R Z1478 u125 125),Z3512,(R Z1478 u125 125),(R Z1478 u125 125)⟩,⟨(R u70 Z1951 70),(R (R Z4072 u27 27) u91 91),(R u70 Z1951 70),(R u70 Z1951 70)⟩⟩,⟨⟨(R u70 Z679 70),(R Z2645 u123 123),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u71 Z1152 71),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R Z1528 u96 96),Z3761,(R Z1528 u96 96),(R Z1528 u96 96)⟩,⟨(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z4158,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u106 Z2360 106),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z856,Z2788,Z856,Z856⟩,⟨Z1269,(R (R Z3263 u123 123) u125 125),Z1269,Z1269⟩,⟨Z1693,Z3875,Z1693,Z1693⟩⟩,⟨⟨(R u106 (R u76 Z460 76) 106),(R u107 Z2425 107),(R u106 (R u76 Z460 76) 106),(R u106 (R u76 Z460 76) 106)⟩,⟨Z1032,Z2835,Z1032,Z1032⟩,⟨Z1428,Z3372,Z1428,Z1428⟩,⟨Z1892,Z4047,Z1892,Z1892⟩⟩,⟨⟨(R Z627 u69 69),(R u121 Z2532 121),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u70 Z1103 70),(R (R Z2884 u52 52) u64 64),(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R u32 Z1482 32),Z3564,(R u32 Z1482 32),(R u32 Z1482 32)⟩,⟨(R u71 Z1999 71),Z4081,(R u71 Z1999 71),(R u71 Z1999 71)⟩⟩,⟨⟨(R u71 Z721 71),(R u124 Z2691 124),(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1158,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1158,Z1158⟩,⟨(R u32 Z1544 32),Z3780,(R u32 Z1544 32),(R u32 Z1544 32)⟩,⟨(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z4164,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u106 Z2374 106),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z882,(R Z2801 u114 114),Z882,Z882⟩,⟨(R Z1294 u58 58),(R u124 Z3301 124),(R Z1294 u58 58),(R Z1294 u58 58)⟩,⟨(R (R (R Z1742 u66 66) u100 100) u114 114),Z3881,(R (R (R Z1742 u66 66) u100 100) u114 114),(R (R (R Z1742 u66 66) u100 100) u114 114)⟩⟩,⟨⟨(R u107 (R u76 Z507 76) 107),(R u48 Z2437 48),(R u107 (R u76 Z507 76) 107),(R u107 (R u76 Z507 76) 107)⟩,⟨Z1039,Z2843,Z1039,Z1039⟩,⟨Z1457,Z3384,Z1457,Z1457⟩,⟨(R u6 Z1923 6),Z4057,(R u6 Z1923 6),(R u6 Z1923 6)⟩⟩,⟨⟨(R u6 Z653 6),(R (R (R u50 Z2567 50) u52 52) u58 58),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u7 Z1126 7),Z2909,(R u7 Z1126 7),(R u7 Z1126 7)⟩,⟨Z1500,Z3591,Z1500,Z1500⟩,⟨(R u71 Z2004 71),Z4135,(R u71 Z2004 71),(R u71 Z2004 71)⟩⟩,⟨⟨(R u71 Z729 71),(R Z2748 u125 125),(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1190,Z3204,Z1190,Z1190⟩,⟨(R (R Z1582 u91 91) u96 96),Z3826,(R (R Z1582 u91 91) u96 96),(R (R Z1582 u91 91) u96 96)⟩,(R Z2299 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2325 u105 105) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u50 Z2754 50),(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R u57 Z1226 57),Z3211,(R u57 Z1226 57),(R u57 Z1226 57)⟩,⟨(R (R u32 Z1610 32) u64 64),Z3835,(R (R u32 Z1610 32) u64 64),(R (R u32 Z1610 32) u64 64)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u48 Z2392 48),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z951,Z2808,Z951,Z951⟩,⟨(R Z1321 u122 122),Z3320,(R Z1321 u122 122),(R Z1321 u122 122)⟩,⟨(R u36 Z1800 36),Z4032,(R u36 Z1800 36),(R u36 Z1800 36)⟩⟩,⟨⟨Z590,(R u57 (R u50 Z2496 50) 57),Z590,Z590⟩,⟨Z1057,Z2853,Z1057,Z1057⟩,⟨Z1468,Z3445,Z1468,Z1468⟩,⟨(R u70 Z1946 70),(R (R Z4063 u27 27) u91 91),(R u70 Z1946 70),(R u70 Z1946 70)⟩⟩,⟨⟨(R u70 Z674 70),(R Z2641 u123 123),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u71 Z1146 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨Z1517,Z3735,Z1517,Z1517⟩,⟨(R u106 Z2161 106),Z4154,(R u106 Z2161 106),(R u106 Z2161 106)⟩⟩⟩,⟨⟨⟨Z141,(R u48 Z2332 48),Z141,Z141⟩,⟨(R u65 Z828 65),(R u50 Z2770 50),(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u121 Z1260 121),(R (R Z3258 u123 123) u125 125),(R u121 Z1260 121),(R u121 Z1260 121)⟩,⟨(R u65 Z1676 65),Z3868,(R u65 Z1676 65),(R u65 Z1676 65)⟩⟩,⟨⟨Z421,(R u107 Z2421 107),Z421,Z421⟩,⟨Z992,Z2823,Z992,Z992⟩,⟨(R u124 Z1416 124),Z3335,(R u124 Z1416 124),(R u124 Z1416 124)⟩,⟨Z1866,Z4042,Z1866,Z1866⟩⟩,⟨⟨Z616,(R u121 Z2528 121),Z616,Z616⟩,⟨(R u70 Z1091 70),Z2863,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨(R Z1479 u125 125),Z3517,(R Z1479 u125 125),(R Z1479 u125 125)⟩,⟨(R u7 Z1974 7),(R (R Z4073 u27 27) u91 91),(R u7 Z1974 7),(R u7 Z1974 7)⟩⟩,⟨⟨(R u7 Z688 7),(R Z2646 u123 123),(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u71 Z1153 71),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R Z1533 u96 96),Z3775,(R Z1533 u96 96),(R Z1533 u96 96)⟩,⟨(R u107 Z2214 107),Z4160,(R u107 Z2214 107),(R u107 Z2214 107)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u106 Z2361 106),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u50 Z860 50),Z2793,(R u50 Z860 50),(R u50 Z860 50)⟩,⟨(R Z1291 u58 58),(R u124 Z3291 124),(R Z1291 u58 58),(R Z1291 u58 58)⟩,⟨(R u50 (R u36 Z1696 36) 50),Z3876,(R u50 (R u36 Z1696 36) 50),(R u50 (R u36 Z1696 36) 50)⟩⟩,⟨⟨(R u106 (R u76 Z463 76) 106),(R u107 Z2427 107),(R u106 (R u76 Z463 76) 106),(R u106 (R u76 Z463 76) 106)⟩,⟨Z1034,Z2836,Z1034,Z1034⟩,⟨(R Z1450 u61 61),Z3373,(R Z1450 u61 61),(R Z1450 u61 61)⟩,⟨Z1895,(R (R Z4048 u27 27) u91 91),Z1895,Z1895⟩⟩,⟨⟨(R Z628 u69 69),(R (R (R u50 Z2562 50) u52 52) u58 58),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1105,(R (R Z2885 u52 52) u64 64),Z1105,Z1105⟩,⟨Z1486,Z3566,Z1486,Z1486⟩,⟨(R u71 Z2000 71),Z4084,(R u71 Z2000 71),(R u71 Z2000 71)⟩⟩,⟨⟨(R u71 Z723 71),(R (R Z2696 u100 100) u114 114),(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1163,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1163,Z1163⟩,⟨Z1575,Z3784,Z1575,Z1575⟩,⟨(R (R u107 (R Z2222 u105 105) 107) u123 123),Z4167,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R u107 (R Z2222 u105 105) 107) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z2379 u112 112),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R (R Z895 u66 66) u114 114),(R Z2802 u114 114),(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,⟨(R Z1295 u58 58),(R (R Z3314 u96 96) u112 112),(R Z1295 u58 58),(R Z1295 u58 58)⟩,⟨Z1746,Z3882,Z1746,Z1746⟩⟩,⟨⟨(R u76 Z556 76),(R (R u48 Z2459 48) u64 64),(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1041,Z2845,Z1041,Z1041⟩,⟨Z1460,Z3385,Z1460,Z1460⟩,⟨(R u70 Z1938 70),Z4058,(R u70 Z1938 70),(R u70 Z1938 70)⟩⟩,⟨⟨(R u70 Z664 70),Z2594,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u7 Z1127 7),(R u57 Z2927 57),(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨Z1512,Z3615,Z1512,Z1512⟩,⟨(R u48 (R u36 Z2028 36) 48),Z4136,(R u48 (R u36 Z2028 36) 48),(R u48 (R u36 Z2028 36) 48)⟩⟩,⟨⟨(R u71 Z730 71),(R Z2750 u125 125),(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1193,(R (R Z3205 u122 122) u125 125),Z1193,Z1193⟩,⟨(R (R Z1583 u91 91) u96 96),Z3827,(R (R Z1583 u91 91) u96 96),(R (R Z1583 u91 91) u96 96)⟩,Z2304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2327 u105 105) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z792,Z2755,Z792,Z792⟩,⟨(R u121 Z1249 121),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u121 Z1249 121),(R u121 Z1249 121)⟩,⟨(R u1 Z1647 1),Z3854,(R u1 Z1647 1),(R u1 Z1647 1)⟩⟩,⟨⟨(R u1 Z373 1),Z2398,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z952,Z2809,Z952,Z952⟩,⟨Z1375,Z3321,Z1375,Z1375⟩,⟨(R u44 (R u36 Z1801 36) 44),(R (R Z4033 u27 27) u91 91),(R u44 (R u36 Z1801 36) 44),(R u44 (R u36 Z1801 36) 44)⟩⟩,⟨⟨Z599,(R u57 Z2499 57),Z599,Z599⟩,⟨(R u6 Z1063 6),Z2854,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R Z1476 u125 125),Z3446,(R Z1476 u125 125),(R Z1476 u125 125)⟩,⟨(R u70 Z1949 70),(R (R Z4068 u27 27) u91 91),(R u70 Z1949 70),(R u70 Z1949 70)⟩⟩,⟨⟨(R u70 Z676 70),(R Z2642 u123 123),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u71 Z1148 71),(R u124 Z3096 124),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨Z1525,Z3756,Z1525,Z1525⟩,⟨(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z4156,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u48 Z2343 48),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u65 Z834 65),(R u50 Z2771 50),(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R u121 Z1261 121),(R (R Z3259 u123 123) u125 125),(R u121 Z1261 121),(R u121 Z1261 121)⟩,⟨(R u65 Z1679 65),Z3873,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩,⟨⟨(R (R (R Z443 u2 2) u12 12) u42 42),Z2422,(R (R (R Z443 u2 2) u12 12) u42 42),(R (R (R Z443 u2 2) u12 12) u42 42)⟩,⟨Z1004,Z2824,Z1004,Z1004⟩,⟨(R u124 (R u76 Z1417 76) 124),Z3339,(R u124 (R u76 Z1417 76) 124),(R u124 (R u76 Z1417 76) 124)⟩,⟨Z1886,Z4043,Z1886,Z1886⟩⟩,⟨⟨Z622,(R u121 Z2529 121),Z622,Z622⟩,⟨(R u70 Z1093 70),(R (R Z2880 u52 52) u64 64),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R Z1480 u125 125),Z3524,(R Z1480 u125 125),(R Z1480 u125 125)⟩,⟨(R u7 Z1976 7),(R (R Z4075 u27 27) u91 91),(R u7 Z1976 7),(R u7 Z1976 7)⟩⟩,⟨⟨(R u7 Z706 7),(R u124 Z2678 124),(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u71 Z1155 71),Z3158,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1534,Z3776,Z1534,Z1534⟩,⟨(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z4161,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u106 Z2362 106),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z866 u2 2),Z2794,(R Z866 u2 2),(R Z866 u2 2)⟩,⟨(R Z1292 u58 58),Z3292,(R Z1292 u58 58),(R Z1292 u58 58)⟩,⟨(R u50 (R u36 Z1705 36) 50),Z3877,(R u50 (R u36 Z1705 36) 50),(R u50 (R u36 Z1705 36) 50)⟩⟩,⟨⟨(R u106 Z466 106),(R Z2432 u112 112),(R u106 Z466 106),(R u106 Z466 106)⟩,⟨Z1035,Z2840,Z1035,Z1035⟩,⟨(R Z1451 u61 61),Z3376,(R Z1451 u61 61),(R Z1451 u61 61)⟩,⟨(R Z1900 u69 69),Z4049,(R Z1900 u69 69),(R Z1900 u69 69)⟩⟩,⟨⟨(R u6 Z635 6),(R (R (R u50 Z2563 50) u52 52) u58 58),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1110,Z2890,Z1110,Z1110⟩,⟨Z1488,Z3568,Z1488,Z1488⟩,⟨(R u71 Z2002 71),Z4085,(R u71 Z2002 71),(R u71 Z2002 71)⟩⟩,⟨⟨(R u71 Z726 71),Z2700,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u32 Z1168 32),Z3198,(R u32 Z1168 32),(R u32 Z1168 32)⟩,⟨Z1576,Z3787,Z1576,Z1576⟩,Z2276⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2382,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z902,(R Z2805 u114 114),Z902,Z902⟩,⟨(R Z1317 u122 122),Z3317,(R Z1317 u122 122),(R Z1317 u122 122)⟩,⟨(R u107 Z1786 107),Z3883,(R u107 Z1786 107),(R u107 Z1786 107)⟩⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z2488,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,⟨Z1045,Z2846,Z1045,Z1045⟩,⟨Z1462,Z3412,Z1462,Z1462⟩,⟨(R u70 Z1940 70),Z4059,(R u70 Z1940 70),(R u70 Z1940 70)⟩⟩,⟨⟨(R u70 Z667 70),(R (R Z2615 u52 52) u59 59),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u7 Z1130 7),(R u57 Z2928 57),(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨Z1513,Z3616,Z1513,Z1513⟩,⟨(R (R (R Z2059 u72 72) u100 100) u112 112),Z4138,(R (R (R Z2059 u72 72) u100 100) u112 112),(R (R (R Z2059 u72 72) u100 100) u112 112)⟩⟩,⟨⟨(R u71 Z732 71),(R Z2751 u125 125),(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1216,(R (R Z3206 u122 122) u125 125),Z1216,Z1216⟩,⟨(R (R Z1585 u91 91) u96 96),Z3828,(R (R Z1585 u91 91) u96 96),(R (R Z1585 u91 91) u96 96)⟩,Z2306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2328 u105 105) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z795 1),(R u50 Z2758 50),(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u121 Z1251 121),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u121 Z1251 121),(R u121 Z1251 121)⟩,⟨(R u65 Z1670 65),Z3861,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩,⟨⟨(R u65 Z399 65),(R u107 Z2419 107),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z977 u52 52),Z2811,(R Z977 u52 52),(R Z977 u52 52)⟩,⟨(R u32 Z1386 32),Z3331,(R u32 Z1386 32),(R u32 Z1386 32)⟩,⟨(R u44 (R u36 Z1804 36) 44),Z4034,(R u44 (R u36 Z1804 36) 44),(R u44 (R u36 Z1804 36) 44)⟩⟩,⟨⟨(R Z601 u5 5),(R u57 Z2505 57),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u6 Z1074 6),Z2855,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨(R Z1477 u125 125),Z3495,(R Z1477 u125 125),(R Z1477 u125 125)⟩,⟨(R u70 Z1950 70),(R (R Z4071 u27 27) u91 91),(R u70 Z1950 70),(R u70 Z1950 70)⟩⟩,⟨⟨(R u70 Z677 70),(R Z2644 u123 123),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u71 Z1150 71),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1526,Z3758,Z1526,Z1526⟩,⟨(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z4157,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u48 Z2345 48),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z847,Z2787,Z847,Z847⟩,⟨(R Z1263 u91 91),(R (R Z3260 u123 123) u125 125),(R Z1263 u91 91),(R Z1263 u91 91)⟩,⟨(R u65 Z1682 65),Z3874,(R u65 Z1682 65),(R u65 Z1682 65)⟩⟩,⟨⟨(R u106 (R u76 Z451 76) 106),Z2424,(R u106 (R u76 Z451 76) 106),(R u106 (R u76 Z451 76) 106)⟩,⟨(R Z1027 u5 5),Z2834,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R u124 (R u76 Z1421 76) 124),Z3341,(R u124 (R u76 Z1421 76) 124),(R u124 (R u76 Z1421 76) 124)⟩,⟨Z1890,Z4046,Z1890,Z1890⟩⟩,⟨⟨Z625,(R u121 Z2531 121),Z625,Z625⟩,⟨(R u70 Z1102 70),(R (R Z2881 u52 52) u64 64),(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1481,Z3563,Z1481,Z1481⟩,⟨(R u71 Z1997 71),(R (R Z4076 u27 27) u91 91),(R u71 Z1997 71),(R u71 Z1997 71)⟩⟩,⟨⟨(R u71 Z717 71),(R u124 Z2682 124),(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u71 Z1156 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R u32 Z1538 32),Z3778,(R u32 Z1538 32),(R u32 Z1538 32)⟩,⟨(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z4163,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u106 Z2372 106),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z873,(R Z2800 u114 114),Z873,Z873⟩,⟨(R Z1293 u58 58),(R u124 Z3295 124),(R Z1293 u58 58),(R Z1293 u58 58)⟩,⟨(R u106 Z1724 106),Z3880,(R u106 Z1724 106),(R u106 Z1724 106)⟩⟩,⟨⟨(R u107 (R u76 Z504 76) 107),(R u48 (R u44 Z2436 44) 48),(R u107 (R u76 Z504 76) 107),(R u107 (R u76 Z504 76) 107)⟩,⟨Z1037,Z2841,Z1037,Z1037⟩,⟨Z1455,Z3378,Z1455,Z1455⟩,⟨(R Z1901 u69 69),Z4054,(R Z1901 u69 69),(R Z1901 u69 69)⟩⟩,⟨⟨(R u6 Z638 6),(R (R (R u50 Z2565 50) u52 52) u58 58),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u7 Z1118 7),Z2897,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨(R u32 Z1494 32),Z3589,(R u32 Z1494 32),(R u32 Z1494 32)⟩,⟨(R u71 Z2003 71),Z4134,(R u71 Z2003 71),(R u71 Z2003 71)⟩⟩,⟨⟨(R u71 Z727 71),(R Z2747 u125 125),(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u32 Z1181 32),Z3200,(R u32 Z1181 32),(R u32 Z1181 32)⟩,⟨(R (R Z1581 u91 91) u96 96),Z3823,(R (R Z1581 u91 91) u96 96),(R (R Z1581 u91 91) u96 96)⟩,(R Z2297 u61 61)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u48 Z2385 48),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z905,Z2806,Z905,Z905⟩,⟨(R Z1318 u122 122),Z3318,(R Z1318 u122 122),(R Z1318 u122 122)⟩,⟨(R u107 Z1789 107),Z3884,(R u107 Z1789 107),(R u107 Z1789 107)⟩⟩,⟨⟨(R (R u76 Z577 76) u108 108),(R u57 (R u50 Z2490 50) 57),(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨Z1048,Z2847,Z1048,Z1048⟩,⟨Z1465,Z3415,Z1465,Z1465⟩,⟨(R u70 Z1941 70),Z4061,(R u70 Z1941 70),(R u70 Z1941 70)⟩⟩,⟨⟨(R u70 Z668 70),(R (R Z2616 u52 52) u59 59),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u71 Z1142 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨Z1514,Z3619,Z1514,Z1514⟩,⟨(R u57 Z2081 57),Z4139,(R u57 Z2081 57),(R u57 Z2081 57)⟩⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z2752 u125 125),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,⟨(R u57 Z1223 57),(R (R Z3207 u122 122) u125 125),(R u57 Z1223 57),(R u57 Z1223 57)⟩,⟨(R u32 Z1595 32),Z3829,(R u32 Z1595 32),(R u32 Z1595 32)⟩,Z2317⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1666827 ok1666827)
