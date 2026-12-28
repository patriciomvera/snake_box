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
private def s2073062 : Store4 := (node (node (node (node (node (lf 286725) (lf 4228243495) (lf 696393) (lf 3195157)) (node (lf 1450129) (lf 466985) (lf 7181459523) (lf 3490145)) (node (lf 981886983818403986) (lf 8523341871) (lf 132507057873101) (lf 15436128358)) (node (lf 56627600613411) (lf 120410282221763) (lf 1859763) (lf 126454038577176))) (node (node (lf 1351813) (lf 7583703081) (lf 12765570287955624935450) (lf 3457321)) (node (lf 801725406134829203) (lf 101716906541208) (lf 1612349146651181094) (lf 3178861)) (node (lf 2214846491) (lf 1441184869865881632) (lf 69826572574767) (lf 12482723847)) (node (lf 101716168335525) (lf 15906480331) (lf 17181671612) (lf 12080185396))) (node (node (lf 630801) (lf 12550840499) (lf 121510733455565) (lf 3359031)) (node (lf 6641530511650192507012) (lf 105015911276699) (lf 136905372803241) (lf 3449251)) (node (lf 270361) (lf 5167947843) (lf 131407411994831) (lf 17046683655)) (node (lf 129204361732267) (lf 14966972619) (lf 17249067249) (lf 14227767368))) (node (node (lf 1302673) (lf 846777897163571364) (lf 17114587355) (lf 3424579)) (node (lf 828750302635278472) (lf 103916399665325) (lf 130307900137643) (lf 1187973)) (node (lf 15235113123) (lf 127007486173379) (lf 13577312605488510795824) (lf 15435874321)) (node (lf 11879686315) (lf 6107586627) (lf 3547567) (lf 136354072559706)))) (node (node (node (lf 1335431) (lf 12819243183) (lf 5704851481) (lf 3211543)) (node (lf 1812111379) (lf 8120639529) (lf 15772442819) (lf 3391845)) (node (lf 4093911069) (lf 140200551866543) (lf 16175177933) (lf 16107217008)) (node (lf 6912598055) (lf 129206509461699) (lf 141303956185273) (lf 139648178307096))) (node (node (lf 319495) (lf 132503030833321) (lf 121510733373595) (lf 3244331)) (node (lf 29139004497941) (lf 11584834534455804051498) (lf 131407277777095) (lf 3441009)) (node (lf 10805829787) (lf 5570617411) (lf 69826438324303) (lf 14227767303)) (node (lf 128104984289417) (lf 15906480325) (lf 210015244632158) (lf 128654940913716))) (node (node (lf 1679505) (lf 12550824083) (lf 14832853149) (lf 3522871)) (node (lf 1237015) (lf 855787295844221082) (lf 136355549880488) (lf 3187075)) (node (lf 2885984291) (lf 5704884293) (lf 140203773452495) (lf 11274616849)) (node (lf 102816082649251) (lf 16040845519) (lf 3162371) (lf 16107044936))) (node (node (lf 1433735) (lf 846777897163456660) (lf 17114587343) (lf 3342667)) (node (lf 50031738724379) (lf 12685107357) (lf 1071986469458690218) (lf 11275378728)) (node (lf 3557072931) (lf 4899528773) (lf 141303419363561) (lf 16107044881)) (node (lf 12685025453) (lf 5704818709) (lf 3195149) (lf 136354877866086)))) (node (node (node (lf 1597603) (lf 12819226791) (lf 8120770585) (lf 3244315)) (node (lf 5570224147) (lf 31339638497305) (lf 6644342821) (lf 3359079)) (node (lf 14832345243) (lf 139650796044446) (lf 62129856929895) (lf 17046741118)) (node (lf 127005338427555) (lf 1053955576194228418) (lf 16712007864) (lf 116559507521576))) (node (node (lf 1368199) (lf 1466419) (lf 999920078253801626) (lf 3244337)) (node (lf 99516071190675) (lf 11584834533905444192282) (lf 1071984270166999238) (lf 3359091)) (node (lf 12819095707) (lf 13624713411) (lf 140203907735787) (lf 15435874311)) (node (lf 8560118009301034107016) (lf 5436465223) (lf 1720444884026638398) (lf 12482838586))) (node (node (lf 1679533) (lf 11363464596172608782356) (lf 1826911) (lf 3522875)) (node (lf 10671562903) (lf 1548349) (lf 59930564976683) (lf 3383707)) (node (lf 6644129827) (lf 116561454579844) (lf 9372026984762365821102) (lf 12482723857)) (node (lf 1053937981860438178) (lf 7583965261) (lf 3227907) (lf 126458065109076))) (node (node (lf 1695919) (lf 1396146674166186006) (lf 1585318752055590944) (lf 3342673)) (node (lf 10404368998033204142098) (lf 1564735) (lf 1941613) (lf 12483338298)) (node (lf 88253503491431971867082756) (lf 4899512329) (lf 8892402629997261095088) (lf 17046683665)) (node (lf 15906349229) (lf 14765695124) (lf 3326221) (lf 139653681234026)))) (node (node (node (lf 303109) (lf 1450033) (lf 52232909905947) (lf 3309863)) (node (lf 12013707411) (lf 101716973658265) (lf 1603340847549022244) (lf 3539303)) (node (lf 14832345237) (lf 1441185969646010416) (lf 69826572574823) (lf 11274616839)) (node (lf 10920724719606218145828) (lf 7315497029) (lf 17248788669) (lf 131952670539816))) (node (node (lf 684626317392527492) (lf 3557187603) (lf 6241869909) (lf 3391797)) (node (lf 99516339658901) (lf 103916399648939) (lf 1071983720075411622) (lf 3252619)) (node (lf 14966841503) (lf 15235375299) (lf 132507192058031) (lf 16107044871)) (node (lf 58827831861283) (lf 14027448519) (lf 140754603065534) (lf 128655343566906))) (node (node (lf 647185) (lf 103916265447603) (lf 8523604047) (lf 3440961)) (node (lf 101715094462613) (lf 33539064504365) (lf 13355938164155175485482) (lf 3506559)) (node (lf 11476983971) (lf 43435608825923) (lf 62129856946225) (lf 14227767313)) (node (lf 3020251173) (lf 131955422773392) (lf 3350935) (lf 139652204838996))) (node (node (lf 401425) (lf 466997) (lf 811075) (lf 3391835)) (node (lf 120409073901723) (lf 8523341883) (lf 7584194637) (lf 14228168788)) (node (lf 810742502000967812) (lf 58829979639883) (lf 811091) (lf 102264782405656)) (node (lf 3288719399) (lf 1818822) (lf 3260687) (lf 3288719399))))) (node (node (node (node (lf 286739) (lf 7449468967) (lf 991317) (lf 3227925)) (node (lf 1712273) (lf 466969) (lf 15772475619) (lf 3514795)) (node (lf 1286173) (lf 8523341855) (lf 132507057873069) (lf 15704342533)) (node (lf 3154452519) (lf 129206375243971) (lf 1851570) (lf 128653061865496))) (node (node (lf 1613957) (lf 91882494582086001678942224) (lf 12765570287405265141786) (lf 3522857)) (node (lf 1220629) (lf 1531963) (lf 1612345298024710182) (lf 3285391)) (node (lf 2080595991) (lf 1597507) (lf 69826438324327) (lf 12483354682)) (node (lf 128104447402149) (lf 14832771277) (lf 15839494332) (lf 116560312827956))) (node (node (lf 9887797121271134814212) (lf 12148170915) (lf 14832853205) (lf 3408183)) (node (lf 7822122132367603810436) (lf 105015911211163) (lf 136355549880550) (lf 3473785)) (node (lf 88521290514576) (lf 5704818755) (lf 131407411994799) (lf 17046757502)) (node (lf 102815948431523) (lf 16040714443) (lf 141304358969585) (lf 14630469704))) (node (node (lf 1433745) (lf 846777897163571348) (lf 14967070879) (lf 3178821)) (node (lf 828750302635262088) (lf 103916399665309) (lf 131407411962027) (lf 10200743941)) (node (lf 8338730055520019054755) (lf 15503777987) (lf 1657386792661942320) (lf 15436226662)) (node (lf 11611234469) (lf 6107586579) (lf 3383707) (lf 139652607492186)))) (node (node (node (lf 1597575) (lf 11745452199) (lf 991305) (lf 3227927)) (node (lf 3422724115) (lf 3825639465) (lf 15772442787) (lf 3424613)) (node (lf 4093878293) (lf 140200551866527) (lf 16175177901) (lf 16643981317)) (node (lf 88859811084653856798556166) (lf 129207314800843) (lf 17181909224) (lf 98967321215016))) (node (node (lf 581639) (lf 1080961229026328720) (lf 122610245001371) (lf 3260715)) (node (lf 46732801155093) (lf 11584834534455804051482) (lf 128108608413863) (lf 3457393)) (node (lf 10805829783) (lf 6644392003) (lf 69826438324271) (lf 14228185172)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 210015244632126) (lf 131953475846196))) (node (node (lf 1417349) (lf 837768498751226002) (lf 14832804045) (lf 3359035)) (node (lf 1677910035) (lf 855787295844155546) (lf 1925227) (lf 3219847)) (node (lf 2886000675) (lf 97926090784102505085681668) (lf 140203773452463) (lf 11275477032)) (node (lf 129205167055019) (lf 5436465225) (lf 3187075) (lf 16643981384))) (node (node (lf 1695879) (lf 4228177943) (lf 17114587295) (lf 3391821)) (node (lf 50031738740763) (lf 12685058221) (lf 1071986469458493610) (lf 12080021509)) (node (lf 29140078370853) (lf 40136939708425) (lf 132507057856721) (lf 16107315312)) (node (lf 15906250925) (lf 12544200348022960848916) (lf 3244301) (lf 139653412798566)))) (node (node (node (lf 873787397950718084) (lf 16040452263) (lf 1794139) (lf 3277083)) (node (lf 5570256915) (lf 66524279119913) (lf 195720318304324) (lf 3408231)) (node (lf 10805813397) (lf 139650795946142) (lf 69826572574827) (lf 1187975)) (node (lf 783718705347707014) (lf 1053962173398221003) (lf 140754200363192) (lf 119858042454056))) (node (node (lf 1630343) (lf 434227) (lf 120960977551514) (lf 3260721)) (node (lf 117108257235091) (lf 105016045559987) (lf 1071984270166999206) (lf 3391859)) (node (lf 14966579355) (lf 15235326147) (lf 132507192090831) (lf 15436144742)) (node (lf 1400875) (lf 5302214727) (lf 1720444884026638398) (lf 116560715481146))) (node (node (lf 918828892453732484) (lf 11363446580124630417428) (lf 6376087631) (lf 3350935)) (node (lf 711652314142883974) (lf 4094124085) (lf 13355938164705535475786) (lf 3408255)) (node (lf 11476967587) (lf 954875284410613892) (lf 9372026984762097385646) (lf 12483436602)) (node (lf 1053944579064422562) (lf 7583965257) (lf 3260675) (lf 128657088397396))) (node (node (lf 927837191354318982) (lf 1396149973103722518) (lf 1859683) (lf 3342675)) (node (lf 120407194837147) (lf 516155) (lf 7584194667) (lf 589829)) (node (lf 99517413531813) (lf 1663051) (lf 9445818464107209818288) (lf 17046839422)) (node (lf 8707709976289488486564) (lf 14295793812) (lf 3162383) (lf 136355548954736)))) (node (node (node (lf 565253) (lf 3288719401) (lf 50033349713947) (lf 3375401)) (node (lf 10403111059) (lf 136901614280873) (lf 195720318058532) (lf 3359083)) (node (lf 14832607389) (lf 1441185969646010400) (lf 62129856897103) (lf 11275395112)) (node (lf 10920724715757726105608) (lf 100344827939109294114947140) (lf 15906611389) (lf 136350717116456))) (node (node (lf 756683911430455428) (lf 483379) (lf 6241869901) (lf 3424565)) (node (lf 117108525703317) (lf 103916399648923) (lf 136905372803303) (lf 3375481)) (node (lf 1318945) (lf 1017924579749298371) (lf 140203907735759) (lf 16107233392)) (node (lf 10994520702001000833058) (lf 14966989007) (lf 140754602934462) (lf 131953878499386))) (node (node (lf 647199) (lf 101716973740181) (lf 8523603999) (lf 3473729)) (node (lf 720660063086346376) (lf 33539064504349) (lf 131407546245323) (lf 3539327)) (node (lf 12013854883) (lf 56630151028807) (lf 1657386792662171728) (lf 14228267092)) (node (lf 3288703013) (lf 6107603027) (lf 3416479) (lf 126458467762266))) (node (node (lf 663569) (lf 3825639465) (lf 811043) (lf 3318163)) (node (lf 120409073868947) (lf 516143) (lf 7584194605) (lf 14630469637)) (node (lf 810742502202318980) (lf 58829979607107) (lf 811059) (lf 10201137176)) (node (lf 4228259887) (lf 1818774) (lf 3293455) (lf 4228259887))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449600047) (lf 696345) (lf 3277077)) (node (lf 1204243) (lf 991289) (lf 15504007363) (lf 3539297)) (node (lf 2214830107) (lf 8523341883) (lf 15906726093) (lf 15704563818)) (node (lf 6912548903) (lf 129207314784459) (lf 2039929) (lf 131951596797976))) (node (node (lf 73735) (lf 97318524526761) (lf 122610379350219) (lf 3162411)) (node (lf 29138736029715) (lf 33539064422427) (lf 131407277777123) (lf 3375473)) (node (lf 6375596059) (lf 5033730115) (lf 61030076833871) (lf 589831)) (node (lf 128104447402121) (lf 15906513101) (lf 2089087) (lf 119858847760436))) (node (node (lf 1286289) (lf 12148170899) (lf 121510733455517) (lf 3424567)) (node (lf 7822230220957683957892) (lf 102816351084699) (lf 131957033582760) (lf 3506553)) (node (lf 1335331) (lf 5167980613) (lf 140203773485263) (lf 10200743953)) (node (lf 129204227498147) (lf 14966972615) (lf 17249018097) (lf 15435874376))) (node (node (lf 1695889) (lf 828761849185206420) (lf 140202699612367) (lf 3342661)) (node (lf 1269787) (lf 12685107381) (lf 129207851638955) (lf 10201636888)) (node (lf 1351717) (lf 15503843527) (lf 1657386792527724592) (lf 15704342545)) (node (lf 12684992683) (lf 12470404363979179180050) (lf 3227913) (lf 128658296356966)))) (node (node (node (lf 1335443) (lf 12819226795) (lf 598041) (lf 3162395)) (node (lf 5570207763) (lf 3825639449) (lf 1053968771877191842) (lf 3457381)) (node (lf 10537361557) (lf 105015844126878) (lf 1080994218401956012) (lf 16644087928)) (node (lf 96218610196643) (lf 129207314768067) (lf 140754200363192) (lf 102265856147496))) (node (node (lf 1122439) (lf 1080961229026295952) (lf 122060556427466) (lf 3309867)) (node (lf 46732801187861) (lf 11584834534455803985946) (lf 131407143526599) (lf 3482023)) (node (lf 14966595743) (lf 97322144410151951708749891) (lf 69826438291535) (lf 14630469639)) (node (lf 8560081976655523119240) (lf 8707854109071898132676) (lf 210015244501054) (lf 136351522422836))) (node (node (lf 1417373) (lf 1482805) (lf 14832803997) (lf 3391803)) (node (lf 10256524826167014998022) (lf 846779546229620890) (lf 61030211084363) (lf 3416479)) (node (lf 6644097059) (lf 117111747289283) (lf 9372026984762366017742) (lf 12080021521)) (node (lf 129205167022243) (lf 7583965263) (lf 3195139) (lf 17046683720))) (node (node (lf 1433759) (lf 1396149973103820838) (lf 1144036915530023070) (lf 3457357)) (node (lf 50031738707987) (lf 12685058205) (lf 1062978719843958954) (lf 12080685108)) (node (lf 3557105701) (lf 5436416071) (lf 141303419314353) (lf 16643981329)) (node (lf 12684992677) (lf 121510330671253) (lf 3260685) (lf 131957099724906)))) (node (node (node (lf 73733) (lf 16040583343) (lf 51133398278171) (lf 3522847)) (node (lf 10134659219) (lf 3825541145) (lf 195720318304292) (lf 3424615)) (node (lf 14832378013) (lf 4228358193) (lf 62129856929871) (lf 10200743943)) (node (lf 1035923583015338118) (lf 1679437) (lf 17248919773) (lf 126455112319016))) (node (node (lf 40134926082057) (lf 3959857203) (lf 122060489179290) (lf 3309873)) (node (lf 117108525670547) (lf 105016045559979) (lf 1044962122311188646) (lf 3424627)) (node (lf 12819095703) (lf 13624729795) (lf 132507192090799) (lf 15704342535)) (node (lf 58827831877675) (lf 7449862223) (lf 141304358756543) (lf 119859250413626))) (node (node (lf 253969) (lf 11363464594523139899412) (lf 8523604059) (lf 3375425)) (node (lf 1253401) (lf 4094124077) (lf 13355938164705535475754) (lf 3441023)) (node (lf 12013838499) (lf 116561924366468) (lf 9372022478413690945710) (lf 589841)) (node (lf 1417261) (lf 101553901283135817486237712) (lf 3293443) (lf 131955623329876))) (node (node (lf 139273) (lf 1396149972701069334) (lf 843875) (lf 3424597)) (node (lf 102814874558611) (lf 4228341807) (lf 7315742797) (lf 1089608)) (node (lf 774711505958748292) (lf 43435877294147) (lf 9445818464106941382832) (lf 92369177608216)) (node (lf 1433647) (lf 120960574849172) (lf 3211535) (lf 139654083887216)))) (node (node (node (lf 1122437) (lf 7583703087) (lf 12765570287955625001034) (lf 3408169)) (node (lf 12013723795) (lf 136901614280857) (lf 1892455) (lf 3391851)) (node (lf 8117414157133615939732) (lf 1441185969645944864) (lf 62129856897071) (lf 12080021511)) (node (lf 10920724719606218145800) (lf 13758980293) (lf 17181802716) (lf 139649252048936))) (node (node (lf 237585) (lf 417827) (lf 6241869853) (lf 3473717)) (node (lf 117110136316053) (lf 103916399583387) (lf 132506789404841) (lf 3408249)) (node (lf 270367) (lf 1613893) (lf 140203907735727) (lf 16643981319)) (node (lf 10994736874783114616866) (lf 16040730831) (lf 140203706269886) (lf 136351925076026))) (node (node (lf 647215) (lf 103916265447573) (lf 69825364451359) (lf 3522881)) (node (lf 828750302635278484) (lf 4094074925) (lf 131407546245291) (lf 1106053)) (node (lf 15235080355) (lf 12027628456416746422278) (lf 1657386792662171696) (lf 14630469649)) (node (lf 7315267629) (lf 5704933443) (lf 3449251) (lf 128657491050586))) (node (node (lf 1187977) (lf 3825639449) (lf 7181492323) (lf 3375457)) (node (lf 837756402579759250) (lf 516127) (lf 13429734148749316948012) (lf 14630821978)) (node (lf 1368103) (lf 12175256455500821782594) (lf 679987) (lf 116558433779736)) (node (lf 3154468903) (lf 1622166) (lf 3326223) (lf 3154468903))))) (node (node (node (node (lf 1204359) (lf 11879702699) (lf 8120868937) (lf 3293461)) (node (lf 1543675923) (lf 3825541145) (lf 15504007331) (lf 3375461)) (node (lf 1946378261) (lf 8523341855) (lf 15906726061) (lf 16107044869)) (node (lf 6912532515) (lf 120410416439491) (lf 25233924152) (lf 136349643374616))) (node (node (lf 188423) (lf 132503030849705) (lf 122610379350171) (lf 3195179)) (node (lf 46732801122323) (lf 32439015923739) (lf 128108608643271) (lf 3408241)) (node (lf 86441664369572614550798358) (lf 5033746499) (lf 61030076833839) (lf 1105992)) (node (lf 128104447385737) (lf 14832738501) (lf 69826438225983) (lf 126455917625396))) (node (node (lf 1417361) (lf 12550824099) (lf 14832853197) (lf 3473719)) (node (lf 7822230220957885309060) (lf 855787295844221098) (lf 136355080093864) (lf 3539321)) (node (lf 2617548835) (lf 5704851525) (lf 140203773485231) (lf 10201735192)) (node (lf 129205167038635) (lf 16040714439) (lf 141304291852528) (lf 15704342600))) (node (node (lf 1302663) (lf 846776247694688404) (lf 140202699612319) (lf 3342663)) (node (lf 50029859676187) (lf 12685107373) (lf 1071986469458690250) (lf 11274616837)) (node (lf 29139809902627) (lf 1035941177349128326) (lf 132507192107241) (lf 15704662122)) (node (lf 15906218155) (lf 1744981) (lf 3178765) (lf 131956831289446)))) (node (node (node (lf 1597587) (lf 16040452267) (lf 991257) (lf 3195163)) (node (lf 1812127763) (lf 8120639541) (lf 7315677221) (lf 3539301)) (node (lf 12684861595) (lf 139650796044462) (lf 1957999) (lf 17046683653)) (node (lf 127005338443943) (lf 981897982156300482) (lf 17181909176) (lf 11274879016))) (node (node (lf 1237127) (lf 1080961228892078224) (lf 122060556427418) (lf 3326251)) (node (lf 83418980732527781374738436) (lf 11584825526706189451290) (lf 127008828350631) (lf 3539313)) (node (lf 10671579287) (lf 13356277955) (lf 132507192090855) (lf 14630838362)) (node (lf 8560118009301034123400) (lf 5436465227) (lf 1720444884026638398) (lf 139650057355316))) (node (node (lf 1679517) (lf 11363464596172608782372) (lf 995415378645057692) (lf 3440955)) (node (lf 10268893331) (lf 855786745484361882) (lf 61030211084331) (lf 3359103)) (node (lf 3422904355) (lf 112163408068740) (lf 9372026984762366017710) (lf 12080783412)) (node (lf 837765199746654370) (lf 5436448841) (lf 3219847) (lf 119860995244116))) (node (node (lf 1695903) (lf 1396149973103820822) (lf 778273) (lf 3211601)) (node (lf 10404224882845128286226) (lf 851282596235411612) (lf 1071985919098699946) (lf 12482723845)) (node (lf 3557138469) (lf 5436416069) (lf 9445818464107210014896) (lf 16644186232)) (node (lf 15906218149) (lf 14765695172) (lf 3293453) (lf 136355146301546)))) (node (node (node (lf 172037) (lf 8781505959783715651750) (lf 51133398212635) (lf 3178789)) (node (lf 10403094675) (lf 8120639529) (lf 195719646969892) (lf 3457383)) (node (lf 12684861589) (lf 4228325425) (lf 62129856929839) (lf 10201653272)) (node (lf 1384489) (lf 5167996997) (lf 17248919741) (lf 128654135607336))) (node (node (lf 79791760533807327459983364) (lf 3557187619) (lf 1810525) (lf 3375413)) (node (lf 117110136283283) (lf 105016045559963) (lf 1071984270166769830) (lf 3473779)) (node (lf 14966579351) (lf 15235342531) (lf 140203907735783) (lf 15704580202)) (node (lf 58827831894059) (lf 14027448523) (lf 140754603065566) (lf 126456320278586))) (node (node (lf 385041) (lf 11363464596172608667668) (lf 6376087583) (lf 3408193)) (node (lf 18143619768341) (lf 4094124061) (lf 13355929156955920744490) (lf 3473791)) (node (lf 15235063971) (lf 1630279) (lf 1974385) (lf 1187912)) (node (lf 3288703019) (lf 114912791199888) (lf 3326211) (lf 136353669906516))) (node (node (lf 270353) (lf 1515577) (lf 876643) (lf 3359067)) (node (lf 120409073885339) (lf 4228341791) (lf 7315742765) (lf 14227767301)) (node (lf 810740302977712260) (lf 58829979623499) (lf 9445818463007429755056) (lf 98966247473176)) (node (lf 3288719403) (lf 14966907031) (lf 3244303) (lf 139654620758136)))) (node (node (node (lf 1220741) (lf 7583703085) (lf 12765570287955625000986) (lf 3424553)) (node (lf 12013756563) (lf 136901614182553) (lf 1612349146651181126) (lf 3457387)) (node (lf 1302559) (lf 1441185969377509408) (lf 69826572574799) (lf 12080701492)) (node (lf 10920724719606218129416) (lf 14832738507) (lf 17181802684) (lf 102266661453876))) (node (node (lf 368657) (lf 3959840803) (lf 6241820749) (lf 3522869)) (node (lf 117110136348821) (lf 105015911276715) (lf 136904835915945) (lf 3424633)) (node (lf 270365) (lf 4899512387) (lf 140203773485287) (lf 16644104312)) (node (lf 102816082665643) (lf 13893198023) (lf 17249067257) (lf 139650460008506))) (node (node (lf 9961593105864873607174) (lf 103915996881045) (lf 14967070927) (lf 3547567)) (node (lf 828746454143238280) (lf 4094074909) (lf 130307900334251) (lf 1187845)) (node (lf 12013887651) (lf 13893165251) (lf 13577312605488510795824) (lf 14630920282)) (node (lf 4094009381) (lf 5704933395) (lf 3482023) (lf 131956025983066))) (node (node (lf 1319057) (lf 8120639541) (lf 6913024067) (lf 3473761)) (node (lf 981871590655615122) (lf 1040447) (lf 16175177963) (lf 15435874309)) (node (lf 2751782947) (lf 12175328513094859710530) (lf 203416228479026) (lf 119856968712216)) (node (lf 7449468971) (lf 14899789974) (lf 3178773) (lf 7449468971))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x43407e806100a5 0xfca3fcc01f012e 0xcc427347fb817a 0x17d402f47fd8666) (w 0x173436585f48fff 0x624400c00500be 0xe1c19d4803830e 0x201e18285aa900b)) (q (w 0xe2c404c4650859 0x141c28280529017 0x203e3688640901b 0x10c2e486c90bcd) (w 0xe342764811800a 0x172400248138912 0x205628884a08b93 0x17a602185cf0bd1))) (q (q (w 0xe8402948178bea 0x206627484ef03e2 0x14a40dc2e91019 0x120c2c1481d888e) (w 0x20860c2826c903f 0x124c411c5df0d19 0x209e07d842e904b 0x16f2414c0a304a5)) (q (w 0x1a5a415c30b08d6 0x20be323882d8d5a 0x1af2418c26d0942 0x20d634488338d9a) (w 0x20de29d85c10b6d 0x20e6185830900e5 0x167241dc1bf0595 0x1b4430d483d8742)))) (q (q (q (w 0x21060cc8691107f 0x1ca421c5c30b6d 0x1b4434d4845842a 0x11dc27984d48d37) (w 0x152c1e38072908f 0x21161e388449093 0x9ba425c1f70375 0x1914128831b01ae)) (q (w 0x178c2ee86370caa 0x35e11986cf0daa 0x173c2e684790009 0x20f61cf883c8b9f) (w 0x1252426c3db0afd 0xd1c24b484f88ea 0x18ae351862a90a3 0xf6c37b48538c26))) (q (q (w 0x20ce419863890ab 0xff242bc6c10da9 0x5c129485986ae 0x178c325485b8032) (w 0x217635686c28c97 0xffa42fc475092d 0x1b44367486188c2 0x18f2432c6bb10c7)) (q (w 0xa6c2c848679046 0x1b3431c825290d3 0x11ac29e807290d7 0x18fe2f0863e90db) (w 0x16b242ec85d0c41 0x176c349486f88aa 0x66a438c6890942 0x21ce32085e30c36))))) (q (q (q (q (w 0x16e243ac83f0d9d 0x1b4435848778a6e 0x188243cc57f0c6e 0x1a942ae487b8bbe) (w 0xb2243ec6cf0bc6 0x1b3c2d6487f85ca 0x1c1a440c6370bc6 0x67c37f82210976)) (q (w 0x220e00c8015030a 0x17d4307c6cb0c1d 0x16aa2fac05f01e2 0x19621dac5ad076a) (w 0x161a442c6bf0d82 0x1b3c2f188878d76 0x1836364860c9113 0x1afa445c8890b59))) (q (q (w 0x103437946bf8bba 0x19043688654911b 0x215e42b85aa911f 0x14a448c80f0c35) (w 0x1b3434448938a16 0x225e44485a8912b 0x195c44cc6cd0c71 0x227625d858a9137)) (q (w 0x16ea44fc21100e5 0x19f2436c5b910da 0x16da33ec5a910c6 0x228e23488a18a92) (w 0x1282452c8950c39 0x128a453c4750a32 0x11d424f48a988ea 0x224a456c5191157)))) (q (q (q (w 0x6442f48938a12 0x218c34348af8036 0x22ce360861e9163 0x188a45ac52d0b51) (w 0x1a4445446238bc2 0xb3a443c8870bc6 0xcbc1b348b781f6 0x22ee45786fe9173)) (q (w 0x17f245ec58109d1 0x14a2ecc05f0bb2 0x17f617682eb0a12 0x1a342d585df0dad) (w 0x1bfc45785190d1b 0x11bc18f48bf897e 0x177436786590b5a 0x67c30d861f0bc6))) (q (q (w 0x1c1c45f86e70442 0xbfc00c80150b8a 0x11ac08a81428c37 0x2f41fd80dd07e2) (w 0x100437940dd853a 0x186c38780dd0dee 0x16442c780c90dbe 0x186e44686e3053a)) (q (w 0x1c3c06e84010ded 0x146443888ae81bb 0x22fc37f826b08ea 0xa742c8426b897e) (w 0x220e441819a90e3 0x16b2460c29d0b1d 0x16fc38748c385fe 0x1a1a462c4511186)))))) (q (q (q (q (q (w 0x1b3c46248c78da2 0x8cc12986370bc6 0x186c3758019002e 0x2316064870b07f6) (w 0x162c00c80151105 0x94c31c85db0c3a 0x5c14f86e70466 0x14c442148838032)) (q (w 0x1bac441858e9087 0x231444686e30c36 0x9ac06e461b8e16 0x1b9c26086f30e0e) (w 0x1b8c06486df0502 0x9dc3758591111a 0x164206ec70b0c36 0xc5c45f426b84ee))) (q (q (w 0x1c3c28c83d30ac6 0x1a242ed86a70b7e 0x1bfc3798707115e 0xa2c37384bf0982) (w 0x186c38580dd04d6 0xc5e13b858e81bb 0x376385861b01ba 0x186e2ed86bd0b0d)) (q (w 0x18e236fc2ff0b55 0x13c424d461b8c36 0x220e22888c28dc7 0x18842ef86c30b0d) (w 0x2076224881c8c43 0x2236017803307fd 0x12ca45fc83d071d 0x34a29cc5390322)))) (q (q (q (w 0x14bc3f748c5813a 0x232623a84770fd2 0x16842cf844d1125 0xcc41ce83529197) (w 0x16be17c85ae919b 0x1722467c8670929 0x179c02145c98b96 0x8d4169824e8b97)) (q (w 0xc6a468c28f0bcf 0x2a412848d385a6 0x4f417e831e8153 0x2356119826e85fb) (w 0x173240bc81700bd 0x13cc24945cd8d96 0x215c32248d788ee 0x128a46dc26d11b3))) (q (q (w 0x13c42d148dd830a 0x2386179826e91bf 0x156a471c3d30ac9 0x8ec13748e587a6) (w 0x1774345849491cf 0x97412b874e91d3 0x95e16880a304ee 0x1972475c523093d)) (q (w 0x1b6c18d85e18bc2 0x23b62e0859c8cbb 0x21ba477c5c10b3d 0xe4421a48f185f2) (w 0x23d623b849491e7 0x1af42ed86890929 0x163614d858c91ef 0x18da47cc2d10b45))))) (q (q (q (q (w 0x110c21648fb8da2 0x23fe28985a891fb 0x1572480c2d1049d 0x13fc2b949038442) (w 0x241604180810a62 0x184483c2e50619 0xce41c7490980c6 0x12427584e9084a)) (q (w 0x5842c1490b80ca 0x242c15a81cf02be 0x16e42db859f0b3a 0x94a485c063008e) (w 0x8840ce490d82da 0x24460c2874a921f 0x244e006800f0919 0x24562f186b10afd))) (q (q (w 0x128248bc2d30555 0x139a48cc475030e 0x13fc2aa491b8906 0x93c43388508aab) (w 0x1b0434a491d82da 0x1912490c6d5123f 0x248e36a86458d82 0x249617f88c304da)) (q (w 0x94a493c1850941 0x10043ab49298156 0x24b627884929257 0x15d2495c92b0eb5) (w 0x2042e2892f8976 0x16542b849318106 0x15c604180810aea 0x1d1a271c4e3059d)))) (q (q (q (w 0x102c3ab4933881a 0x231e4638640926b 0x177c118864704d9 0x128c19b86970b06) (w 0x194389835706ce 0x5b442745df8ec6 0x24e64898582926f 0x1d3c460824101a6)) (q (w 0x19042f18687126e 0x177c1fe80c904e6 0x13c4178830d030a 0x18438985730b72) (w 0x9dc041808100c6 0x11f4260874b0b1e 0x1d9c2c584bb0ec6 0xfcc199834e8bbf))) (q (q (w 0x1b8412c825d0b06 0xcf41f942598092 0x1a1c24b82571277 0x1a4449342578c6e) (w 0x95e0b682570bc6 0x24142c585670bbd 0x24d43b745df8b82 0x1d3a2efc5df0bc7)) (q (w 0x163c3a5825904ae 0x11f449a876f0982 0x143c29b87630ece 0x177c47785770ae6) (w 0x20c04085c1120a 0x2dc13342579256 0x177e28785b884b3 0x1a4413684a105e2))))))) (q (q (q (q (q (q (w 0x242c3b346418c82 0xbc42ef855c920b 0x242e20687568bbf 0x13c4279850f1209) (w 0x24162df85650ac6 0xb441b886e30b3d 0x5b4119824f033e 0x242c3a388c10e9e)) (q (w 0x8843ab858f04ee 0x177431c86890c3e 0x241435386a90bb6 0x1d5c1e985bf0442) (w 0x176e051893a86e3 0x93a1b8c3710ed5 0x13142c545dd8466 0x216231cc5bf0c3f))) (q (q (w 0xd3c1f946898192 0x1b84069800f012a 0x1b8e03087130092 0xd9c1f9800f0181) (w 0x12fc37183fd1172 0xdc43a5829f0536 0x1b842df858f0b16 0xdc60328713008a)) (q (w 0x1b8e288847d093d 0x95c49583710bc5 0xdc60b6824e84af 0x194030844308d9) (w 0xae42c148599256 0x24d612082c8920b 0x1a9249dc55309cd 0x24fe367893d8da2)))) (q (q (q (w 0x95c42c49418ab6 0x36404a80d284af 0x1ac242cc0610e26 0x1ac62bf819b107e) (w 0x14c43b1847d0ecd 0xae4276483f8a6e 0x204c16284349287 0xf4c3ab4945871a)) (q (w 0x23ca4a4c55b128f 0x34a479c00f01f6 0x18438980bd016e 0x1a0634186809297) (w 0x1a0e3568697093d 0x23d22fbc5f700bd 0x2444250494d89e6 0x253e35686aa9223))) (q (q (w 0x23fa4a8c6d70ac6 0x238a4a9c5131282 0x1d9c4aac22109e6 0x1d5c1c784e70e96) (w 0xd8c25484a7097e 0x1a5435588ad0ec6 0x1b5436b86c10d5a 0x115403280490b5a)) (q (w 0xfe42c883570ebe 0x24842d6495785fe 0x21641f94959915a 0x25643b18363069e) (w 0xbfc4ab83f906ae 0x1dcc3b5845507f6 0x1242ca85bf0b8a 0x255e3af82570dc2))))) (q (q (q (q (w 0x1a9436886cf1185 0x1d5c3a5822111c6 0x25224adc58b097e 0x16b436b86ad0d56) (w 0xbfc4ad87630a32 0x1d7c22a859f09e2 0x1d1c14f874a9293 0xc6c18c81410442)) (q (w 0x19542c7895b84ee 0xbfc46186cf0da2 0x1d7c22a894905a2 0x252606483fa8d9f) (w 0x13fc3b185230ecd 0x20428785731262 0x1304488495d8106 0x15c42aa85769223))) (q (q (w 0x20c040806300ca 0x1b5436086951222 0x22743b184750b52 0x255c367876b12ba) (w 0x15563af84550b4a 0x156c2b8c94f0cb5 0x13cc2cf82d112b6 0x1d5c3b3850d07a6)) (q (w 0xbc402380490a7e 0x24ca367c76b0a1e 0x163c3ab84c5053e 0x16ec2c786cf0b16) (w 0x23ec32046cf8b6e 0x5b41198185049e 0x167c16889090e9e 0x13042b387630e96)))) (q (q (q (w 0x9dc3678537107e 0x16ec2c7858b0b6e 0x95c4ab85550ee6 0x15cc27f876684af) (w 0x20c040850f0a46 0x1b3e12585828aab 0x14dc2db483f866e 0x95c2f148fb8b82)) (q (w 0x95e0228049089e 0x184022809f01f9 0x192632f86489223 0x1642499c4e50869) (w 0x110c49549578542 0x1a0c36b425784ae 0x1a2e360868a8d07 0x159233ac6c10ce9))) (q (q (w 0x16fc2db492b8442 0x257611a824e92b7 0x17f63d186f90bf9 0xfd24afc11707e1) (w 0x224c4b0c01f0046 0x23b42d085fd12be 0x7c08b88928bfb 0x2596198839092c7)) (q (w 0x1ada4b3c867049d 0x1b242f94825904a 0x11d423b87e48be7 0x3c00886ce92d3) (w 0x5b44b3893692d7 0x20e423585ba92cf 0x9e44b3496d80e6 0x1d8c260874b0466)))))) (q (q (q (q (q (w 0x2042e189310aea 0x159c2c5496f8106 0xb943a7896f12e3 0x168416888ed09e2) (w 0x25c24b7c5c304ae 0x24242d049718b86 0x25c42dc82ef04ae 0x95c47685a112de)) (q (w 0x24262e18045008e 0x15ac1eb83a30b39 0xd1c412884c8747 0x1e3c3c987910ad7) (w 0x24743e2482592d2 0x209414589670fa2 0xfc4119896f92d2 0x13c42cd84ff12c6))) (q (q (w 0xb4418682090ae6 0xbc01983fc92e3 0x13041d1897092e7 0x11a423584610976) (w 0x170c48485b90b6e 0x15d428483d692e3 0x25c42c549758ade 0x4d41fd49718b86)) (q (w 0x1cc23585bb12ef 0x25c429d853d12e6 0xe424b8c5c31212 0x10043d84979866a) (w 0xb4c4bec7b312f7 0x8c1f9496f92de 0x2606465897f803e 0x11844c0823312dd)))) (q (q (q (w 0x162c26085670b6e 0x13fc2788909113a 0x25be2e1897111de 0x1c9c397856b0e55) (w 0x11a441b456b92d2 0x14f418485b892e3 0x260c4b9896c9307 0x25c42e1890912de)) (q (w 0x227e018889e92db 0x25e24b7c5c31139 0x10bc21a83ff088e 0x14f40398131026a) (w 0x16ec2db8843111a 0x25c448485c308c2 0x1cc23589769087 0x20c2446c9711212))) (q (q (w 0xd1c3e1483188fa 0xff2426c84d0926 0x9a4133829d118a 0x1f041b4849b02ca) (w 0x168446581190f46 0x13c4449811b06ae 0x17f42cd89810df2 0x1acc34b84a3109a)) (q (w 0x1b4436686ad0d0e 0x9b432086430c8e 0x1b4178884312da 0x15cc27f896909e2) (w 0x24244b889750746 0x2234104853d0b86 0x170c18b818512de 0x232c08d895e8b37))))) (q (q (q (q (w 0x13c437488251126 0x1acc2bf45fd89fe 0x8ec2cd85fc8c83 0x8244ba83a30ae6) (w 0x25bc421888d0a7a 0x166e2e1890912e2 0xbb446584010f65 0x1bc43d8879f1126)) (q (w 0x25d41d185730b36 0x20e4446853d0412 0x170c484897112da 0x17f620087d08b37) (w 0x1f1444982ed1196 0x25bc2cd87010f4e 0x25d41d1857312da 0x14f42e1890912e2))) (q (q (w 0x25d4260888d0412 0x2424446853d0412 0x170c43689710b86 0x16321d1c9711212) (w 0x170c2c5458d8982 0x8ec179826c8b37 0x1c8c412c2810d67 0x166c2b388ef05ca)) (q (w 0x128434b86ad0c8e 0x143c298873708fa 0x163438d81850b72 0x1ccc4b6871f0b86) (w 0x15aa2b3c96f0746 0x240ba82670462 0x142c44981190dba 0x23bc46584f109fe)))) (q (q (q (w 0x16342b389070b42 0x19c03486dd0e3e 0x25bc4b688430746 0xf5a1d1c5c31212) (w 0x14417743a5874a 0x112c0294567809e 0x20cc127456b889a 0x166e42b86948b1b)) (q (w 0xc3a34bc941100d 0xfea187c31100da 0x1b7609a83118272 0x7c4087883d00a5) (w 0x168441cc42f085a 0x13428648438886 0xc14155484d809e 0x1a5425048578476))) (q (q (w 0x43c40c46958d82 0x128240cc2cf058e 0xe2419d486d88ea 0x156c49e8690911b) (w 0x232e23085bc8d23 0x16a2483c241058d 0x78c16349098a46 0x25c08680c4927b)) (q (w 0x257e27987d29283 0x9b24b6c0a304a1 0xb1a4b7c1fb03f2 0x173400248bd917a) (w 0x11d426a87d28b9b 0x164e25f859292e3 0x19fe35586ad0cfd 0x17ba355c40b0f81)))))))) (q (q (q (q (q (q (q (w 0x9b22f7c0430cf6 0x742101c2050406 0x17cc02f420583ce 0x25ce0e382c68be7) (w 0x1406280850300a5 0x1a724bac1330591 0x1b0431d469d8d9a 0x138627084328c77)) (q (w 0x12d234fc6ad0d3d 0x12fc2c84979865e 0x120c2a084e6930b 0xef42bb49878716) (w 0x24fc2d543bd8ade 0x504146831a9313 0x7860f0822a9317 0x2592466c0231199))) (q (q (w 0x7c4a04965873a 0x5de01081769283 0x5e20bac02102e9 0x8c1aa41798042) (w 0xd3e011834e86ab 0x6521a9c02306a5 0x1fc0a141958062 0x86010817a8287)) (q (w 0x31a0bdc0810455 0xc40c940c7803e 0x34e01780d28327 0x212a115c0331089) (w 0xb401c484583ae 0x8be040822e8073 0x312116c0810459 0x7c06140c5803e)))) (q (q (q (w 0x7e00f80c08187 0xea060c08307ad 0x8c1a8402d805a 0xee01983668047) (w 0x23121a8c08307b1 0xcc45c4367805e 0xe9604183a487af 0xf520f0c08103c1)) (q (w 0x5401b43d580f6 0xde00d834a802b 0x62a1a5c02b06b9 0x640b8418b8052) (w 0x2be00b80ae82e3 0x332111c0790445 0xcc42440cd804e 0xf66243853886bb))) (q (q (w 0x200a29cc24110fd 0x9f406b48038052 0x17462e8800481af 0x122e9c5d30009) (w 0x175c00245d58baa 0x175e2f68042800b 0x10a2f5c5eb0085 0x17e402f40438be2)) (q (w 0x17e2fd805e8bdb 0xcb2093c615024d 0x19ac1cd432d8cc2 0xe6e336839a8be3) (w 0x15fa1f2c67307c9 0x1ad42bf45f98d6e 0xe6e356839a8aff 0x49a2fdc65f0ca1))))) (q (q (q (q (w 0x1b4433b41278cbe 0x1936366864c8c2b 0x17c2328c6cd0cf1 0x1b3432045f18d9a) (w 0xcb6360832c8c83 0x18922bfc6c10afd 0x1b2c30046258d92 0x189e36586268c03)) (q (w 0x180a2f2c6b90bc9 0x1ae430546038d72 0x174635c85d08c17 0x174a319c6a30c65) (w 0x1a8c2eb45d38d46 0x17b635185ec8baf 0x1752303c67b0c0d 0x19ec02f45d58cf6))) (q (q (w 0x18be329862e80bf 0x10a002c6530009 0xbc00940438ca6 0x1ae0358012805f) (w 0x4a018c0310025 0x19c00940338066 0x1a6034801280cf 0x4a329c7130025)) (q (w 0x1c8c009465f8e5e 0x19ae38d80128cc3 0x4a336c7330025 0x1c7c00946738e2e) (w 0x19e639380128cef 0x4a33dc7370025 0x1cfc00946a38e86 0x1ad639580128d5b)))) (q (q (q (w 0x1ca009c73b0025 0x240394007800e 0x2e00580728013 0x5603a80250029) (w 0xb201cc01d0071 0x81c0f0401d803a 0x1ce3708652805b 0x19820f0c6fd0cbd)) (q (w 0x1ba433542078de2 0x197e380866c8ca7 0x19da330c6e50ce5 0x1bd433c466b8dda) (w 0x19ce382867a8cdb 0x1ab233bc7110d45 0x1be435a46798e1a 0x4e38480128cf7))) (q (q (w 0x1596238867f0ac9 0x614136888f0631 0x19fe11d82f30502 0x1a8e0a082950641) (w 0x1ab627381e709dd 0xc6235ac38d0675 0xdc235bc2f30502 0x12e21b8c2350516)) (q (w 0x3f235cc0330062 0x4641f746c1809e 0x122c00946c987e6 0xa0c3ba46cb8912) (w 0x1f400e46cd8502 0x9a41218174803b 0x55c13046d184c6 0x12c2370c2430b06)))))) (q (q (q (q (q (w 0x10343e546e5890a 0x103c3bd46ed8f0e 0x160a376c6ed0816 0x90c2c146f18912) (w 0x12a41fe46fd8916 0x11b403681370aa6 0x10343e647058792 0xc142d6470d8f12)) (q (w 0x1c4e23b84928e23 0x134a38bc13301f9 0x504238471b8a22 0xd461dd83508e3f) (w 0x1c8e019802f07f9 0x1c9e1e283c10675 0xf0427786ad039d 0x1404273472b80e2))) (q (q (w 0x1cce0c884b88e5f 0x1e3a39bc13301fd 0xf3440b473b8816 0x73440c473f87a2) (w 0x1c8c19b83fc8e87 0x11a4235800a9033 0xfcc19783fc9093 0x21fe0e084ea9097)) (q (w 0xdc245cc23b04d9 0x9fc3c5437185a6 0x23162c382898512 0xdc24c6c60f0ffd) (w 0x1f42440c2f91102 0x14333498f88ea 0x264632086d28ccf 0x182c2fb49938e22)))) (q (q (q (w 0x265611a86408c17 0x7824cbc2210cfd 0x1d7c00580070012 0x1d7e30185ea83c3) (w 0x1812408c0ed1021 0x161a4ccc0af0ba6 0xee4060499b8526 0x267611088e28773)) (q (w 0x18424cfc30504dd 0x48407880af0c06 0x262c18d81050112 0xc624d0c2510556) (w 0x1b6a4d1c2210516 0x46c22749a58bc2 0x1fb41e987c6934f 0xf8407588009353))) (q (q (w 0x5ac127480187c6 0x148c44b416b85b2 0x26ae169825085b3 0x12044d6c3e10c81) (w 0x1af444c8370935f 0x1e744d8c2930b0e 0x125c2ed82529367 0x20022edc8951132)) (q (w 0x13340c084210a4a 0xda424f84a30a4e 0x94c31b8615122a 0xfcc1f780a3086e) (w 0x1a4c24a8497067a 0x5b411a84770bb6 0x1a3c31f83708a4f 0x1dc43a0870f0a4e))))) (q (q (q (q (w 0x1e22293c58f04ee 0x25543fa4615881a 0x1a9c29387eb0976 0x163c13b84770bb6) (w 0x1f340b682350b16 0x1a840c085c88a4f 0x7541b484fd0946 0xf842ce811b05de)) (q (w 0xe642ab898107c6 0x131448a849709e2 0x5b424e847512ce 0x1f342c782770b16) (w 0x8843fa889d0fd6 0x208c41686570d6e 0xb4c31e86371132 0x26cc3fb852706e2))) (q (q (w 0x1dcc3a0870f0546 0x6063d782350f3a 0xe662c385db0d79 0x3242c7827711c1) (w 0x1b1c2c387f707f6 0xa2c31b863f101e 0x8d40c0845106e2 0x6063ce87e30f5e)) (q (w 0x11dc27ec16d0bb5 0xa4c11a85870d7a 0x1d8439888168a4f 0xf4c289855a8d43) (w 0x22743e187df09e6 0x1a4c35388eb0fb6 0x163c1ab82770bb6 0x1f8423b816d07f2)))) (q (q (q (w 0x149c440845108aa 0x1c42293c181046a 0xa24387c58710ca 0xff4064899e8ec3) (w 0x191448f849f06ae 0x8d429185a90daa 0x254a432c27708ee 0x1e3c3cc84f307a6)) (q (w 0x163c4328795113a 0x1e4c22a873b0f36 0x1812293c1810a4e 0x5a405781bd0c56) (w 0x257412881db12de 0x8d42c782770632 0x23143cd473b85a6 0x262c07480ed0e76))) (q (q (w 0x19342f082ab0552 0x1b6c31d86450d7e 0xb4c2d686d50da6 0xf9c3c9845505f2) (w 0x149e29382350302 0xdc431b880f04dd 0xfec13b80c905f2 0x114422a87e10b1e)) (q (w 0x26c439dc881046a 0x222a293c1810a4e 0x1742432c2f9052e 0x13c4471488b87c6) (w 0x88435b82d10b3e 0x1e9c44e87a10f56 0x163c13b88b9030a 0x231443287ac918b))))))) (q (q (q (q (q (q (w 0x1b6c322894f0bc2 0xbe42d686d50dae 0x149c3c587a508aa 0x11444a441818302) (w 0x33413b826e8a4f 0xcac2e686090b1e 0x262c07680eb02a2 0x178415582a9083a)) (q (w 0x19142bf864d0ca2 0x16b436a86d30db6 0x1b9c11a82f905a6 0x10e41ed84550e32) (w 0x1e6a0a8c7930f22 0x1e440a888c58806 0x1df420687c082a3 0xf741ef85c89293))) (q (q (w 0x25be22a888092a7 0x1c3e0a882930e1d 0x1f3a0b5c23502d5 0x1cec38784550806) (w 0x1fd20a8c18102a2 0x1c3e3f582210976 0x245432b84750632 0xdc416986371132)) (q (w 0x162c2c7827705e6 0x1f641ed879d046a 0x1cec20187f68e77 0x6040a887d90fc6) (w 0x17ee2fd86da82a3 0x1e8c39dc4010f41 0x5460c081511363 0x7c41f8811705dd)))) (q (q (q (w 0x26ce22183f08303 0x20f421980970e2d 0x210c4d9811700a6 0x16842ce81f112c2) (w 0xf044b247178886 0x16840c0859c9087 0x167a0c0c2a30886 0x23d43e949b5901a)) (q (w 0x16842788449101a 0x18ec4ae82d10b3e 0x5b437c875b0d16 0x168441c859c936f) (w 0x15cc1dc83f89073 0x16ac110850f0faa 0xb440f482f90632 0x144c48143b98b3e))) (q (q (w 0x203444987d30faa 0x1aa436a83b909e2 0x112422389b70cb2 0x22042288839103a) (w 0x17da1dcc75b0df2 0x41410d80af0c06 0xc644c5831b0112 0x17d2082c2510556)) (q (w 0xc5c1dc41ff83fe 0x1f621dcc1810f22 0xa8c1dc87730e2e 0xbe416989a08773) (w 0x193436a863b046a 0x17d636d85e10da6 0x126a1dcc3b902a1 0x186c4ae460382da))))) (q (q (q (q (w 0xb4c08249a182da 0x19342f0823505f2 0x161c35e86c71132 0x1d64440845b08b2) (w 0x4163c882930e52 0x26de27c83d10ab5 0x4160c081050fad 0xa4c2d082d11341)) (q (w 0x1e743ec87f70886 0x2240784105820a 0x183c31381bd055e 0x2c00380308303) (w 0x5441dc8104855f 0x3c40fb898c820b 0xaa412883190112 0x8d417c82d30556))) (q (q (w 0x1b4c32686d50c76 0x9421dcc6db0bc2 0x2b611a82db015a 0xdd427c83d10be1) (w 0x175c1a18223087e 0x184430985d10c66 0x174044814901e2 0xaac154895d04a2)) (q (w 0xbe416983b90632 0x1784369864d046a 0x1b5431d80ad0db6 0xb4c09e831a80bb) (w 0xd0c0b7805c8687 0x1b9c3a4841312ba 0x18ec16982f90e32 0xc5c36d85e10daa)))) (q (q (q (w 0x16aa1bac2f90b5a 0x1d2420982f900ba 0x75422d87190dce 0xdd42288839103a) (w 0x13a202ec74b0dd2 0xee6406848b038a 0xefc19a83910e46 0x34406780fd086a)) (q (w 0x94221fc3fb07f2 0x2ac4c5860f9136 0x169c169843f0eea 0x8d4151805d0a1e) (w 0x20e440e8449088e 0x1d2c374837508a2 0x12042bf405d862e 0xfa424d40ab87ba))) (q (q (w 0xdd60b6805c862f 0x1a2c11a831704a5 0x2574168859f09e2 0xdd440386d50c76) (w 0x12c21f8784862f 0x3c442981bc8097 0x95c17785a086eb 0x179a1f4c045008e)) (q (w 0xd1c24d443f8c76 0x10fc36a87108903 0x10d22f3c05d02da 0xede2b980c1076e) (w 0x262c18c82210095 0x3941db850f0097 0x7a432586570556 0x257417786371132)))))) (q (q (q (q (q (w 0x167416885670892 0xfa428782350b3e 0x227438043b78546 0x12c40e46279126) (w 0x259c11086270e12 0x111c22482d30632 0x13c428782350546 0x11be237831a8097)) (q (w 0xb4415580e5085d 0x193c32c804b0b42 0x11442d383b7087e 0x8d415183e90bce) (w 0xa2c02e831702da 0x2ac0de404b80ba 0x184430985d10c56 0x100c078873d00bb))) (q (q (w 0x94410d8149014e 0xc6415582a912ba 0x193417c82d30686 0x216c36d85e10da6) (w 0x18ec0b580ad046a 0x104c38880ab8daa 0xaac0ff82a8862f 0x182c06643b78c9a)) (q (w 0x190a101c26f0406 0x1cf43b68203076e 0x8d40568251014e 0x80c04782aa876f) (w 0x18dc407864b04de 0x8d439e876d076e 0x12c0b688c4876f 0x226432b846e87d3)))) (q (q (q (w 0x231418b83e912ba 0xc5e17c82d30096 0x67a1f4c4770fdd 0xc5a21fc07500f2) (w 0x12e02588c50516 0x9b435b81850e1d 0x18dc44c880f0cae 0xb4c11a858b06e2)) (q (w 0xbcc3ce84030fee 0x544025879d0516 0x18740cc404b820a 0x9bc29385ac820b) (w 0x226418bc6430da6 0x169e0ac81ce88df 0xf761ee83df0b99 0x239a1efc47b0b9d))) (q (q (w 0x1eaa2e7c3fb0192 0x1e9a2f3c7a90a26 0x1ea2305c7ab0a32 0x1c5c3d1462788ee) (w 0x544025874f0e76 0x5a41ee404b8546 0x94405380f082a3 0x26821eec235015a)) (q (w 0x1d7c057462b8526 0x2c004866a8c67 0x267a327c74f000e 0x28c48646e98476) (w 0x1c2620187908e03 0xb6c054470f8f36 0x103c3eb40a9846a 0xb4c1db42db880a))))) (q (q (q (q (w 0x100c182827b100e 0xede22c845b0826 0x80c13780871219 0x1af435d8899101e) (w 0xa4c18288070b0e 0xedc3ac87290fae 0xb6c22c845b046a 0x1f8216dc7110e1e)) (q (w 0xede22a87cf0806 0x7fa16dc2db0e22 0xaac15480a7024a 0xfc2053c23504a2) (w 0x20342d141ff8e02 0x1bc03082d10722 0x3f4198839d04a2 0x10b4051810d012e))) (q (q (w 0x25841f783f1085e 0x22643e1870f8886 0x114411a82a30d7a 0x1c3a38bc2930b0e) (w 0x1c5c3c982890c36 0x115422882350546 0x1c3a30dc2db0816 0x1f84228827b08de)) (q (w 0x193432b446f88aa 0x8d4169898b0556 0x1e6c182846e8e2f 0x8d4151861b08df) (w 0x25c00f42db85b6 0x155c2e3461b821a 0x20e609984328ebf 0x1c42429c61b0865)))) (q (q (q (w 0x3a420f42db85b6 0x231616888de90b7 0x122c2c148df8c06 0x1b5435f899a921b) (w 0x267e14585f4931b 0x1d843cd827b03fd 0x1b5431d82350886 0x263416d41ff85b6)) (q (w 0x2bc30386348ec3 0x3a407681f70446 0xaa418c825103b6 0xbe416988d10556) (w 0x1b5431d82350512 0x1b6c2f086d30c9a 0x12c3b087930ebe 0xb6c0ff840f07ce))) (q (q (w 0x181e169898a83ff 0x10f442d475f85f2 0x7fc440879a90b7 0xa24387879283ff) (w 0x18ec11a82a30ec2 0x1b540ff845508a2 0xa8c0ff846f05b6 0x266c38441ff846a)) (q (w 0x2aa237c6d50d7e 0x11bc3cd87d70826 0x2202055c2db03fe 0x11bc3cd80ab076e) (w 0x1e6c14581ff05b6 0x2ae16d81ff08de 0xd3a0ffc8390859 0xee44b242db865e))))))))) (q (q (q (q (q (q (q (q (w 0x3f4023806f00ce 0x186c05d80b30ff2 0xfc41f7839d0662 0x16b4228842d085e) (w 0x143c4cf844312c2 0xede20983e70546 0xcf40b688df04a9 0x18ec1f883ef0146)) (q (w 0xedc2d586d50d16 0xede17c82350886 0x2a412880a501e1 0x19642f6863b0c26) (w 0xb4c3af87170a42 0x116c396875d0fbe 0x16b42d583b508aa 0xa442e282f9046a))) (q (q (w 0x1b6c2f0875e814b 0x12c05580a50153 0x3c647887de814b 0xfec32280c904dd) (w 0x16b418c84510cb2 0xbe4169828b0442 0x2ac2e2823501e2 0x26bc0de40f18096)) (q (w 0x2bc2ff86250b92 0x86c0448167037b 0xaac154816b027e 0xc6c18c825112ba) (w 0x1c1c17c82d30516 0x193411a87df0e72 0x11be16989a28773 0x17841dc85ed85f2)))) (q (q (q (w 0x1b5436986db0c76 0x12c2e280a501e2 0x2961db83e70156 0x3c627385950859) (w 0x226432680ad014d 0x16b42d583b5062e 0x1da417c82d30516 0x104c11a87d50e72)) (q (w 0x41c0b38374814f 0x257415582a90112 0x18ec326816b04a2 0x148428986590cae) (w 0xa2c11085ab0632 0x1c4422d82f905a6 0x29e2098235014e 0x2240b3805d07b9))) (q (q (w 0xaac154816b0436 0xd0c18c825112ba 0x1c1c17c82d30516 0x18ec11a87d50e72) (w 0x1b6c32685e10bda 0x104c05386d50da6 0x29e4b787de80bb 0x1cb43ae81810ffd)) (q (w 0x49422a85210a26 0x16ac1da810702ce 0x25740b582ab0b5a 0x18ec326886304a2) (w 0xc6432c86570caa 0xbe4169828b0442 0x8d42e2805d014e 0x176055804b014a))))) (q (q (q (q (w 0xf9c20982790be9 0x52c0ec81bc814b 0x24944ae825103fa 0x3b407482a904f2) (w 0xb4c17c864d0556 0x1d7c0528793046a 0x1b4c36d863b0bc2 0x1c6437385ad0daa)) (q (w 0x2961f3805d05f2 0x26c30d80bb01f9 0xfec21783f1025e 0x114422a87930886) (w 0x29602e82a3014a 0x2943c884010f1d 0x10343e4405d80ba 0x29e21b83f0814b))) (q (q (w 0x22d2055c07b0e7d 0x2b6296835b0d06 0x332092c1651051 0x102c3e64167810e) (w 0x1740c0c7f702d7 0x7662f08684837b 0x1ada10dc141015d 0xed61b888990cae)) (q (w 0x1fd41dbc22105a6 0x12c0de879d0b8a 0x186c1fa41bd80ba 0x1aec40785ce8773) (w 0xbe4432858708a2 0x6f43d7878b0512 0xd3a144c1bd0f5a 0x116e19883dd873a)))) (q (q (q (w 0x50418f452d87de 0x13e42f445cf852a 0x158c290851f0ffe 0x4f43d083d311c6) (w 0xc6418f82d705aa 0x8843a6871d0dd6 0x178436b894f0f16 0xb5617c85ad0db6)) (q (w 0xb5216bc43711f1 0x8ba16ac78b0502 0x56c10b84e903d6 0x344335864f02be) (w 0x1ddc18783fb013a 0x160c1c5838d081a 0x1ea43d3848301e2 0x1ebc28785130a32))) (q (q (w 0x16aa078c5c50f56 0x1e841e980f112a2 0xb5422884550f4a 0x17143d582f90442) (w 0x1e2c02582a30512 0x1e82025c1bd0f5e 0x12ec2c840f18816 0xd2427c8602837b)) (q (w 0x8be28985aa83d7 0x10fa144c8ad0fa1 0xd1c46b42d582da 0x1ec03c85628693) (w 0x235c45888fe8bdb 0x17fe0b6894c8beb 0x208c2ff46138d16 0x7c417746838c7a)))))) (q (q (q (q (q (w 0x1b9e10e83188d0b 0x107a384c83304a1 0xf141eb470f87b6 0x2c017471787fa) (w 0x11f440a473f8012 0x121424386728ec3 0x205609780d28ff3 0x20a623d82370c81)) (q (w 0x93a1cbc397006d 0x18ec24a88338af6 0x225435348398d16 0xca458c90310cb) (w 0x22d62c18099048e 0x24d4166820d0409 0x7f40a581ba91bf 0xb240f282ce83fb))) (q (q (w 0x2536320864291f3 0x16724aec0f70865 0xba42b580530752 0xbb4029496185ce) (w 0x2f4131496f85d6 0x23d60b788f4931b 0x10ca096c12d0285 0x4b4217499b8782)) (q (w 0x50a094c1430252 0x37e07180df0256 0x88441c86590631 0x88435b412b82da) (w 0x25fc20086f88d6f 0xa7c2c746f58dea 0x11e423d85c88df3 0x254c30b817092ff)))) (q (q (q (w 0x4e409982ca82e3 0x5b447b85868c2f 0x254e17f826c91ef 0x93a4cfc1cb09d1) (w 0xc624d0c16f05ba 0xd0a084c31f0212 0x64c25c42f785ee 0x9e417988d28687)) (q (w 0x72c18482ce91a7 0x26e610a83129347 0x4b606d812d07f5 0x93c0edc1db0631) (w 0xf4c2b149bb85ba 0x171444e49bd8442 0x8040fc8318913b 0x10b41e484e683f3))) (q (q (w 0x26fe2e085ba8403 0x16e24e0c5230b55 0x14fc2dc49c38b82 0x120c2a1899e938b) (w 0x5a411b8252933f 0x1c8e37a872284a7 0x98c133829b02e9 0x8cc2c68586938f)) (q (w 0x44407f458d84fe 0xbc01983fe9393 0x273623689cb8dea 0xd3a4e7c10f01f9) (w 0x44416549d18752 0x1bd440d49d38236 0x203637a880c9037 0x2072029c6f500a5))))) (q (q (q (q (w 0x1bd4449481d8dea 0x140637a85009127 0x20622b5c6f50ad5 0x1bd435c48198dea) (w 0xce37a80328d73 0x1aa018c6f50061 0x1bd4017406b8dea 0x19e37a8066805f)) (q (w 0x1a2397c6f50e5d 0x1bd43a140698dea 0xabe37a82ae8e87 0x26d245ac6f51169) (w 0x1bd439f49b58dea 0x25be37a896e8e7f 0x205a37ac6f512c1 0x14443d44961843e))) (q (q (w 0x8cc13c826c93ab 0x266e4cd842e93af 0x235e2c3883511ad 0x126a247c48f1065) (w 0x1c8a24dc01b0032 0x1682419c243048a 0x224a4ecc80d05da 0x276e2d0859d05d2)) (q (w 0x222a4c6c2411319 0x46c029488b87c2 0x12fc43449dd8756 0xb84171805293bf) (w 0x27860e684ec85c7 0x241a4f1c7fd07b9 0x233c1b8490785ca 0x2f41f848cf82da)))) (q (q (q (w 0x279e199834e93cb 0x279c1f784010eb5 0x27a612b80490eae 0x156c4f5c8650925) (w 0x10ca4f6c3d3068e 0xccc1a949ef81f6 0x27ce23683fa93e3 0x125a4fac0fb0599)) (q (w 0xb4418c4835906a 0x27de27885590b46 0xc624fcc3370075 0xe3421645df8bbe) (w 0x2444123807293f7 0x904488409f813e 0x24464f4842f0b06 0x20c0408537125d))) (q (q (w 0x258610e8960925f 0x38c07080950189 0x38603f807d008a 0x6aa4fec23304a1) (w 0x5e44ffc4bf032a 0xff442c894b0b22 0xfc41a78011065e 0x18c023804907de)) (q (w 0x216612b808100fa 0x252e42c84050eb5 0x97c17285a70355 0x13cc3b384e90b46) (w 0x146423a89ed09e2 0x12fc3ab87630aa6 0xa7c07180e110d2 0x21643ad894b0e8e))))))) (q (q (q (q (q (q (w 0x18c023806504ae 0x27a4040807f00fa 0x1fe2f185570b4a 0x59414f89290e8d) (w 0x275c0be81ad035e 0x20403e82790466 0xfc2070c6450c76 0x5f43ad81ad024a)) (q (w 0x9e411989d701c2 0x18ec12b808100fa 0x21a43a740e18c8a 0x130417f86d501c2) (w 0x1672070c07f0ed6 0x3842d5412589fe 0x222436f40e185fe 0x3843b78285035f))) (q (q (w 0x254c118858281c3 0x27a425e84b302fa 0x169e19a803a84bf 0x73a3adc4551185) (w 0x18c023807301f6 0x340e680fc80e7 0x1ce030804500e6 0xe340398883085d)) (q (w 0x27a427f84e709d2 0x18c032875b03c2 0x1d8c291876700c2 0x218c407825704be) (w 0x143c14285870d76 0x97e03f876b01c2 0x1dbc26085c50ae9 0x1dac070850f04be)))) (q (q (q (w 0x1fe041808100fe 0x11d4041c1850d29 0x230c228891081c3 0x21664c4890284bf) (w 0x14e43a948838a26 0x203c4eb88b90e9e 0xe342c380730d76 0x171427384e90ede)) (q (w 0x1dac3b3855509fe 0x27a428c8523030a 0xa0417f85a50626 0x784287807f0e96) (w 0x18403180650eb6 0x1d6c12f81e080e7 0x97e030806300ca 0x5b447b88c50b19))) (q (q (w 0x184032825f0c9e 0x1d2c140825700c6 0x1d5a2c6c76f00fe 0x2254353874f91c6) (w 0x1dac11084f1092a 0x168a3abc74b1262 0x1d4c3ab84e9120a 0x194327804b02da)) (q (w 0x18c2d2806113d2 0x97c12b807f0e96 0x24c43b585130ece 0x1d8c28782570b1a) (w 0x27c2c1407380e6 0x1144216842f071a 0x1cc23b88c30ece 0x27a4032875b03c2))))) (q (q (q (q (w 0x1ce12b806300c2 0x1dac11089f70e9d 0x143c12b82ff1262 0x1b6c2f086d7129e) (w 0x1b5435f85870ede 0x1fc3a5828100e6 0x1dac2e28554813f 0x27c3b141e18a32)) (q (w 0x1afc2c3876f03c2 0x1d2c14080730daa 0x13c442c407380fe 0xbfc18c82d10b46) (w 0x88403982570502 0x158a04fc07f0e96 0x27c32d894f128e 0x1cc03f874b0442))) (q (q (w 0x128204fc89d0ed6 0xbfc23a81850b36 0x97e27d85ca83c3 0x1d8c04f81af0edd) (w 0x1d2c140807303c2 0xa5c2c3407380fe 0x27e4f4858280ff 0x9c20d7c9210b61)) (q (w 0x51c24a455590e6 0x170c497414788f6 0x166e11982708b1b 0x88a3a7c29b0b1d) (w 0x7ee18d832103f6 0x99a3a9c2f311cd 0x7342744757817a 0x1dae17285a28ecf)))) (q (q (q (w 0x6c23b7c15302e9 0x1f4031829f13fe 0x178c48587470102 0x16344e2850c80fb) (w 0x1f43a589670ec6 0xbbc12382b302f2 0x11c022804904f2 0x18c030864f0462)) (q (w 0xb442ce84f100ca 0x1cc3b985bf0b42 0x2302022c5e304ae 0x242c3a380478b7e) (w 0x11403987730bc6 0x56c0c94045813e 0x18617f89d68093 0x18e1f8809507f5))) (q (q (w 0x19617f80d71185 0xaba039c2790bb9 0x11444f407d8012 0x2c00486b88103) (w 0x1fe204fc045000e 0x26c40a41b18906 0xabe1df85a684af 0x2782192c325072d)) (q (w 0x121c39943978916 0x169e23e88ea8b1b 0x1a822eec3c90e55 0x169402e45e38dfe) (w 0x193e2d2804a80bb 0x153a095c28b0255 0x14a2a6c54d00e2 0x23d22a7c045021a)))))) (q (q (q (q (q (w 0x93402e46a189ee 0x193e0cb864e80bb 0x84c03ec04500f9 0x1cae20087c48dff) (w 0x1cce3d589d50f4d 0x1e023a3c4050f09 0x11d4249474b880a 0x114003873e8ec7)) (q (w 0x1dce04d80fc8e7f 0x1e323fcc1350619 0x9e4470481582da 0x21ce1cf839090b3) (w 0x16ca44ec23b0f3d 0x2aa2d9c6410da6 0x10043d1489f827a 0x238629d85b6918b))) (q (q (w 0x1dca473c0f70599 0x152c2de4773825e 0xefc19a838e91d7 0x1144ec859c91eb) (w 0x122c10681ce91ef 0x18063008608839f 0x73e27381cf09d5 0x24003800b040d)) (q (w 0xbfc2d84207808a 0x242e2208432920b 0x6be28c81af114d 0x24462d8892110d9) (w 0x93a497c2130325 0x18fc1368199062a 0x1a1c347880f0c46 0x61423a816d092e)))) (q (q (q (w 0x4e44ba419984f6 0x18fe04a80d2862b 0x10b2347c1110ee5 0x114029881d0702) (w 0x11440684e89263 0x7c40f78268928f 0xb8e02282e29297 0x1b8e371882f04dd)) (q (w 0x99a4b3c2ff0fe9 0x25bc2cf897583de 0x4541f84989808a 0x14a4eac0bd022b) (w 0x110602284450882 0x12da4ecc4ff09d5 0x1c00580090066 0x272203ec04500fa))) (q (q (w 0x272616682c70262 0x203240dc0451035 0x114029480d808a 0x8ae022822a80a7) (w 0xd7201cc0450071 0x11440e435d808a 0x224e0228892903b 0x258a4c0c0451301)) (q (w 0x1142804963808a 0x15ae022856a8a03 0x2a424c0451091 0x114003400b808a) (w 0x260228008800f 0x1d0a397c0450e5d 0x1144da4743808a 0x25be022896e936b))))) (q (q (q (q (w 0x276a37ac0450de9 0x1144ee49db808a 0xb9c0e182c6808b 0x277607f80530262) (w 0x215e369864d10ad 0xa0411e817f12a5 0x76e0ef81da82ff 0x15aa0efc5c113b5)) (q (w 0x77c4c089e185ce 0xddc40b49e98b82 0x27fe173805293ef 0x4c407f4a0185d2) (w 0x152c2dc4a03859a 0xdc423a8878940b 0x1426284896e90f3 0x173a503c5a10b3a))) (q (q (w 0x112c4b74a098442 0x1424505c59f0b3a 0xb9c4b945099302 0xc6444d824e92e7) (w 0x3dc1c280529137 0x14a506c42f085a 0xfc41f781170752 0x19f633e8470941f)) (q (w 0xffa508c84907fd 0x284e03e809f094e 0x15062a185410e7d 0xe4a2a1c2090ae5) (w 0x12e21c9c33b0e4e 0x1bfc25a472786c6 0x285e1b18032942b 0x2846005835f1421)))) (q (q (q (w 0x7a102c1610409 0x22c250cc3f30d92 0x472458c5ff09e6 0x142208ec0bb0b2e) (w 0x8440c945978b82 0x204607488109437 0x1cfa44fc89f063d 0xfe41fd836501a2)) (q (w 0x287e0b98268943b 0xfc41d3856b12de 0x16f2510c7fb017a 0x25942194a238a7e) (w 0x142c2cf4a259336 0xf144fc450b85d6 0x66a513c3fd07f6 0x239a0cdc16d0516))) (q (q (w 0xadc2d148e785c6 0x28ae50085a29453 0x10b2516c8cd0859 0x121c2c14a2f88be) (w 0xefc21583f89463 0x160a4cdc99b145e 0x8cc0cc4a2f848e 0x28ce14d82608333)) (q (w 0x28ba41ac8350b0d 0x56c2c14a35890e 0x4341f8415b8972 0x43407e4a3781fa) (w 0x4e4098843081fb 0x28e62f08a088863 0x28ee10a820d09d1 0x2251ec0110045)))))))) (q (q (q (q (q (q (q (w 0x58a51fc3090616 0x28dc51241638392 0x7260368a3d001a 0x72451bc48b1475) (w 0x4e4098842e8393 0x28f40e48008947b 0x28a451241c99336 0x2451b81c91483)) (q (w 0x160a0e4c99b147a 0x1184187499b8666 0x3f2187c8cd085a 0x1b041a940fd812e) (w 0xff21a9c00b000e 0x266c03446c18192 0x72421980fb0582 0x1d82187c30f119a))) (q (q (w 0x2c0114761830a 0x23342188a2d08be 0x1b4c2d6430f861e 0xd0e25f83429337) (w 0x10cc516c0fb0e45 0x290e07e83f0946f 0xc3e1878a250262 0x1e0a522c29904c5)) (q (w 0x1c8a523c7c7081a 0x117c524c00b000e 0x205640a879e9497 0x29364b2833100d5) (w 0xc32187ca41061d 0x8d448b4a4180e2 0x1eb411a82aa922f 0x179c3d74a4f8f7a)))) (q (q (q (w 0x29462a8809e8bcf 0x27ba12cc24504b1 0x10b2529c0070782 0x2702526c827149a) (w 0x21fc0e749219242 0xd4c2194a55842a 0x1440e74353919a 0x10b42ee83c913e2)) (q (w 0x23342188a5506a6 0x8544f18a5486a7 0x290c2174431861e 0x72451e8a4a8bbb) (w 0xd4c51e85dd0862 0x10ca1a9c1c9061e 0x272a218c4eb0586 0xc3c0e489fb104e))) (q (q (w 0x116c21848cd86a6 0x278e1a9830f042a 0x10c41e4800b0e45 0x72451e8a5308b6) (w 0xd4c46689e3061e 0xc3e17182668393 0x7241a9c3a706a9 0x23364b786ce8863)) (q (w 0x150a4f1c3a7069d 0x2840334543842a 0x46408d826693e3 0x1f644e087d093f7) (w 0x117c00449c18fa6 0x2c10a84b8947b 0x290e09c845f0102 0x1f64529c4050f11))))) (q (q (q (q (w 0x295e02587be94ab 0x7ca52cc40d0ef9 0xc3a159c2bf0566 0x24525430f8482) (w 0x160424589f09497 0x296e123872293e3 0x297e2c18a5d8492 0x10c2530c1c709d9)) (q (w 0x7ca0e4c1c90886 0x1fb2104c20d0412 0x1f92218c7e70a46 0x10c621885190a26) (w 0x116c1a783a70859 0x299620587b094c7 0x2272533c13301f9 0x299c219489d8466))) (q (q (w 0x8c1f88a69885a 0x13b2535c34f073a 0x29aa536c48b038a 0x2543914a6b93c6) (w 0x2592538c3fd14df 0x90c5184a738786 0x29de0b9826094eb 0x29ce2de8a730859)) (q (w 0x29e62a5818f0971 0x21fa53dc06d0aa5 0x1c443db4a7d8a8e 0x146438887ba94ff) (w 0x83c2764a7f94fe 0x1c242c34a8189ce 0x27c2c686b88e13 0x2a0e17982aa8b1b)))) (q (q (q (w 0x7762b181dd0ab5 0xfc2100c38b0401 0x29fc2d44a858176 0xffe09783fe94ff) (w 0x1efa543c2f90f6d 0x26c0174a8985e6 0x1ee402e87a89517 0x1eec02e87aa951b)) (q (w 0x2a3e1e2803a80bb 0x201a412c1851049 0xa740614a918a32 0x1e9a549c26704c2) (w 0x24ea54ac79506e2 0x1e5a49dca810402 0x3f24cbc7e5132e 0x28944b28a9780de))) (q (q (w 0x249c3c54a6994d2 0x1e7c28988b09533 0x12c546805d0f1a 0x58e0b180089537) (w 0x198244bc8970ced 0xff2330c66d081a 0x242c22f803b04ae 0x279422d834f14c6)) (q (w 0x28c4330490b8046 0xfc44f280b71216 0x198653580230482 0x1104171893d061d) (w 0x8c33083a707da 0x198653581c90482 0x2942485c1cd059d 0x24f6034806b00ce)))))) (q (q (q (q (q (w 0x1eba0d1c1a3042d 0x19da54ec79d0332 0x2a7e00986730bea 0x121c0b181910011) (w 0x29ca0b1c45f048e 0x114454f4a7388c2 0x12e254fc33d149a 0x21f2550c3c50792)) (q (w 0x2a7a43ec8ff0a26 0x289407d8a73146a 0x20d247fca6b0392 0x194c23b816d0526) (w 0xcf433c866b0ce6 0x14401081628ca7 0x12f44f78653069e 0x298c22d81ff0cc2))) (q (q (w 0x160a010ca6b11fe 0x29ac39181638492 0xb3a329c0210906 0x734004883581f2) (w 0x261c4cf8653048e 0x8653581c90042 0x73653584611499 0x9fc0e682d90ced)) (q (w 0x19e4335865f0ce6 0x2934228884313de 0x7360108a6b0cc2 0x131a16cc0210985) (w 0x10c42d444c78042 0x6360c682168ca7 0xaf42b4856d147a 0x131c01185a30dea)))) (q (q (q (w 0x298c421843303fe 0xb640e68a6b0392 0x7361ee842c8047 0x10ac16cc2471215) (w 0x14c444b4397872e 0xaf413f84eb0a1e 0x27bc21986790cd6 0x19842d1834f073a)) (q (w 0x8c0e6839708a2 0x8426181c914d6 0x8e16284ec8043 0xb9c029839d146d) (w 0x29ac0e4839705d2 0x116c21641cd8b46 0x170c4c141cd839a 0x10c44a885a884ff))) (q (q (w 0xb163f889a90fda 0x1eac4b382790631 0xe5c279887c872f 0x10c42d486db0bc2) (w 0x27ac2b14397858a 0x1fd41e984f30a22 0xb141cb87eb0f9a 0x117c00482170432)) (q (w 0x1c8c518815d0a9a 0x16fc2e2858308e6 0x7fc15d82bd0b3a 0x114442189ef0866) (w 0x29ac33081c9067a 0x168c16881cd0042 0x2a04005402194c6 0x15ca0e4c1ff0402))))) (q (q (q (q (w 0x2a820e6c3bb0792 0x68c0f942018326 0xb8c16341a3837e 0x1f2c20087d6857b) (w 0x168c1a689fe858b 0x1e8c0b68790872f 0x82c10784b88777 0x100e20186aa87bb)) (q (w 0x130e38986030f2d 0x130e26187130f51 0x131e3e484010fa9 0x2a2b4c3c90aa1) (w 0x273a2b6c45f08c6 0x10cc0ff85830576 0xcc419982bb8b46 0xb3a010c021001e))) (q (q (w 0x1c8a301c2470386 0xb9c41d465f8492 0x1e3c41287c48cc3 0x22c43d1466b8f62) (w 0x8233cc7910fa6 0x20bc41246ab8886 0x1e743f887bf0ec2 0xd4c01046f58fd6)) (q (w 0x102c3e340218d56 0x9040f182bc86a7 0x6143c842bd861e 0x20ee1e987c08d57) (w 0x10d243ec2f91511 0x74244bc00b01f2 0x23fe49a82cd041a 0x1aa485c3870015)))) (q (q (q (w 0x23e42204387870e 0x260e12489f492a3 0x23824c3c2e71039 0xe1c40449cf88ca) (w 0x2026220842e870f 0x16aa4f5c2ff0fed 0x141f249f58862 0x27fe34f86d687cb)) (q (w 0x200a518c83b0ab5 0x245c42c8123011e 0x26a42ad48038476 0x2dc1fa49a98fda) (w 0x28f601083ee946f 0x1dba35fc6bf00fd 0x24b4010476f83c6 0xa4251492d867a))) (q (q (w 0x122435a44a38056 0x29ae4b785a28d6b 0xc7a1d8c3b1093d 0x1d12539c07700f2) (w 0x540cf440f881e 0x67e05f83f0802b 0x11c2506c4411419 0x2a7e3ff83d5027a)) (q (w 0x1d0e24582470e85 0x2a7a551c44307dd 0x239c029466f8cde 0x102c3e248e78482) (w 0x272c06783fa953f 0x12241c686ac954b 0x2aa60358390954f 0xb840b9824104c1))))))) (q (q (q (q (q (q (w 0x19040a884969557 0x16041664151912a 0x2ab617381c714c2 0x2abe40e8425084e) (w 0x21fa489c91302c5 0xfd2280c5010a6a 0x224c4b1810f144a 0x110c4c081250b3a)) (q (w 0x2ace10682c89563 0x219e24b886700e5 0x2a463bc8a910f09 0x28324a5c94b0881) (w 0x138447346ad8d5a 0xf0c2a944e181ee 0xb4112894709da 0x7a40d5402d8a0e))) (q (q (w 0x3ec03541ed83da 0x28360e3898291cf 0xfc41f7861b1449 0x2ad640d85a08c37) (w 0xd2a55bc80d0892 0x110c51e434b8cce 0x28f60d380e28ccf 0x16da55cc0cf005d)) (q (w 0x96c3784abb88c2 0x3ec4998982957b 0x12241c681c89267 0x2afe07e83f48393) (w 0x2b06184874300d1 0x10b4561c2af07f1 0x25462138950958b 0xfba356c38b0d59)))) (q (q (q (w 0x2afc2174ac78752 0xfd409880fc957f 0x1e2c0c287a681fb 0x1ecc35588b89593) (w 0x2b361cf84349597 0x1c22567c8250fd1 0x11f438d470985a6 0x2b4616987aa8e37)) (q (w 0xc6c0fb812106e9 0x1bc52041218632 0x1f9c412879886eb 0x1a6e34d86a49483) (w 0x1a3e216868f0869 0x148e3e985230fb1 0x2b4e1fc82af0d1d 0x34a182c3050f65))) (q (q (w 0x2b4c1fd4ad5801e 0x223e447882495a7 0x1f6256bc4010f99 0x1f3256cc7cd0802) (w 0x1a5a56dc7d9068e 0x14443f84add9076 0x5740f64adf8862 0x57612186e10b06)) (q (w 0x29ea0f6c2830dc5 0x10043e446e380de 0x200e179880294f7 0x281a570c72b0fa1) (w 0x281e2e2850b103a 0x240a441c4f31105 0x12c3db4ae389e6 0x2b9e27987a895cb))))) (q (q (q (q (w 0x1642574c16d1135 0x4340614aeb853e 0x2654369410d812e 0x2bb612b83fa932b) (w 0x162a447c88f1411 0x17142c54aef8b7e 0x15dc1de80c095e3 0x2074449859f03d2)) (q (w 0x27b21dec4470892 0x9e4565457789e6 0x17ec48b49ed8f46 0x1f122fdc2f9100e) (w 0x2b2e3f387e50aee 0x1d7c3bd4af38fa2 0x88c18e475f8f42 0x1dc03c832095eb))) (q (q (w 0x1160f880448643 0x283a43ec2a310f9 0x127456f4a0f83e2 0x2b062a38ac095bf) (w 0x2a12280c04d0a01 0x8cc42c4445888a 0x290e2428a4290b3 0xaf2534c3ed14d1)) (q (w 0x93432742bd80a2 0x237e12088de8c9f 0x284a4c4c0511311 0x121c0ad4a138e7e) (w 0x23fe12088fe82b7 0x4020b8c01902e1 0x1384029410193ba 0x233650088cc89c3)))) (q (q (q (w 0x23d24eec23b1505 0x8342778a3b0742 0x11ac04084b9013e 0x120c4e288a30b6e) (w 0x283a47ac53f1576 0x155c56f49c5808a 0x288614c8a20941f 0x290a4f8c48913e1)) (q (w 0x141c5564a3b86c6 0x40600681009487 0x213a541c5a51535 0x92a54dc4fb02de) (w 0x2bc2556c00f0022 0x5a44cc4abb8982 0x266613c807304a2 0x19b256fc0090cf5))) (q (q (w 0x2bde003800b0012 0x1c4257cc5110aed 0x2c56f4995932a 0xe942b74adf800e) (w 0x8ec4c943a58aea 0x15d614089528adf 0x112450088930b3d 0x264e2e289db088e)) (q (w 0x2b04244838d09dd 0x225a560c5470396 0x3ec4d14afb871a 0x167a4d1cac10492) (w 0x15724c3c59d130e 0x8cc4a94ac1843a 0x2bf63c8828b0d56 0x119c57fc30b0b75)))))) (q (q (q (q (q (w 0xf4c4b085629603 0x2c1647c81d09607 0x23fa214c4290595 0x2c1e171805301ee) (w 0x20743b5850509c1 0x1a4033831289c3 0xb942708a0d12e6 0x220c3c844e18482)) (q (w 0x28363ea87d90fa6 0x2512214c42914c1 0x25720e4c1c9155e 0xe340e4880d0b2a) (w 0x72612382490e46 0xe144f7495d8b06 0xc4a557c5991402 0x24cc16481cb08c6))) (q (q (w 0x1c8c07d8aaf1306 0x25742c084890916 0x257655b89869267 0xea41aa49339266) (w 0xcd412b843486ab 0x28024c3c3f907f6 0xaee15d85a30702 0x10d411282c10345)) (q (w 0x111c40e88cd0b2a 0xcd41af80d10e7e 0x1c8c1fc83fb158a 0x134c4d441a3848e) (w 0x1b4c36b869d129e 0x1fc239fc4310ca6 0x1fac3fa87cd15f2 0x28f415948cd92d2)))) (q (q (q (w 0x3140a18661044a 0xaec224881d084e 0xb0410b4225853e 0x10cc0d981a9034a) (w 0x4a41b984d501c6 0x165439f89a9018a 0x253c11284f1109a 0x194c36986d70d3a)) (q (w 0x68c22884630ada 0x25a42c182470e46 0x10c414f85910df2 0x1c418982c6818b) (w 0x2b1401d80d10b32 0x2352094c3f907f6 0x2b9c3d541a384f2 0x69417881a2834b))) (q (q (w 0xdcc215873f059e 0x194c36a864512d2 0x2be43d0421788a2 0x68c3d382258f56) (w 0x168c27889a90567 0x6a40c682f1056e 0x250407b814301c6 0x23e207bc9690866)) (q (w 0x109c2cc85950412 0x32410b80f7103a 0x1b5c1fe8645129e 0x194c00489f90daa) (w 0x4a4228845f08c6 0x1534246815702c2 0x3de2c088cd0862 0x4a62d183ad1401))))) (q (q (q (q (w 0x109c2cc81bf0599 0xbfc1594161903a 0x58409484f11352 0x1b5436b8645129e) (w 0x11442b683510ca6 0xcdc40c83f90192 0x3dc00883390666 0x1be42a680c50b02)) (q (w 0xa7c2c888cd0862 0x9d2062c93312d2 0x18bc0fe8845029e 0x87c1d7837d0cd2) (w 0x1f9a07bc55d0ab6 0x135417f80f7109e 0x191434e894f1352 0x1b5436986d70d16))) (q (q (w 0x114427886530e7e 0x2c1c498876b072a 0x5cc19180c9103a 0x1c8c40c80b902ca) (w 0x1b8452285831466 0x10c4062824105ca 0xa8c209829f119a 0x2362062c93312d2)) (q (w 0x2b2413940f78862 0xfec06480f70346 0x1a240d140f785fe 0x247c5658a99093e) (w 0x114432986d50c8a 0x9dc14e82ff01ee 0x131446685910862 0xa043c540f792d2)))) (q (q (q (w 0x2b8c3ca412984f2 0x31407b414f8fce 0x253c51840c59266 0x13cc17f89c10dae) (w 0x1f543ec87d30a46 0x31649980c50fa2 0x169a07bc4010f8d 0x118c525418d9242)) (q (w 0x19e43ea41a988be 0x10bc0378872837f 0x261c12b80d3086a 0x127c579420987f6) (w 0x22b43a3421792d2 0x22b43ea42578e96 0x1b5448f82570fa2 0x1f9212bca550ca6))) (q (q (w 0x247c4a788ab029e 0x10c432986d50dae 0xff41ab8256829f 0x824228846301a6) (w 0x1f62062c933018a 0x25a45794209919a 0x24cc48980c484eb 0x10d4439842e818b)) (q (w 0x1ec420687788567 0xc8e07b87d2856f 0xcce3d889bd0f19 0x4821a8c4c50b21) (w 0x9e409f808f03b6 0x234c42c80731232 0x146416985fb0552 0x19342f0873b05f2)))))))))) (q (q (q (w 0x1b6c31d8645123e 0x25ec38886d50da6 0x7e43ff4073913a 0x19142f089d705ee) (w 0x1b5436986db02a2 0x11d413c8347015a 0x1c1c3e487ab0e22 0xbcc56887690e72)) (q (w 0x1cac44e80730f76 0xca404983e480e7 0x26540c385fb12b2 0x1ecc23a81af0a32) (w 0x1ca418287d50f46 0x1ce03987d10dee 0x24b435a409395b2 0xd5c1fe80cf005e))) (w 0x1b54345847512b2 0x29ec4bd871105f2 0x5f 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,113261375897747),(4,113261375938718),(5,113262785314974),(9,1080970574069645424),(10,732940295017623062850151153688),(14,1376393),(15,810733705035423890),(16,129758010237125),(17,71335294344902343807885467),(22,5152326321579259692758757990015132),(23,326710123042820818437680424087715991765077),(24,106663836401810),(25,109414427410578),(27,11953868503918762827842),(28,1245321),(29,126457663250626),(33,15089778950057228369924),(34,15906611389),(35,140204444131481),(36,98417969004711),(37,139650057699387),(41,13691617436),(46,8855274923878597517424),(47,14942214005766452543494),(48,170432825565222),(49,122060556378259),(50,572008833749524505),(51,106663500832914),(52,106664373272722),(53,113812473921682),(57,4868347821374403615762319147778138),(62,8781695141206715383966),(63,25233924137),(64,113262516822174),(65,1896075923175522345),(73,5152326320067438155311477653487706),(79,8781690634858308944030),(82,16107044889),(83,14295400541),(84,1724948480231120921),(85,279798931323641768027426439172),(86,4685936919366223913033),(87,10182981046451145187346),(96,14027440332),(97,954848893111279762),(98,76775977105068029055238331),(99,954862087519273109),(102,1252017190694215698),(105,86871620378770),(107,1724912746170327065),(110,8053252101),(111,828748103612006536),(112,231454580465705),(120,12080586804),(123,15704342613),(126,8117526766917791465627),(128,8043699248328822980763),(130,15347943297296510533668),(132,1441185969377509405),(134,116558635663509),(138,117108794171540),(142,636372817165024375201051394201),(146,140753663516892),(147,130869688240410236721250326),(148,12080971833),(149,4169450583507002105897),(150,702645664576864392),(161,10805821596),(163,195720317820963),(167,72544183289024528348069958),(173,130857387475107),(174,6789217065776767590536),(176,77681712153512725657829551),(177,15168135315),(179,1252017190694215701),(181,17046683769),(184,210474893807931214330339803142),(186,94569275629730),(187,98967322140834),(188,98967590576290),(189,131953275027628),(191,170432825466915),(192,17047683198),(197,10847144907794660253730),(198,572015983460925502),(201,95668787273890),(202,126455515504802),(204,56629412667433),(205,1333094629511577608),(207,120960574726301),(209,170428463489046),(210,1080992565509857332),(212,14967070894),(215,4685981958111276548134),(216,127008827916394),(222,136905372786872),(223,72544183207966334876762196),(228,1157554311548854451),(230,9445818463006825767088),(231,71939794188730202729169068),(236,2892097),(238,1657386792661942317),(239,140203907580091),(240,69826371182633),(245,13134590733973505613865),(246,279806791444515198703925141526),(253,792373507637275007030577659936),(254,1342104577746755623),(255,120960977551519),(256,69823805015482679592026274),(257,421968579602586680978829017893690633486342),(258,1067481769782395051),(259,927843789497942074),(260,9372026982013318365310),(267,108207716346633462590849094),(269,10182981049200192692242),(273,11216124826914795126824),(274,72542190486686077475790900),(277,131404995747998),(278,131953275027624),(279,1720444884228071486),(297,1387139475112747028),(299,628946084140262228368036708422),(300,959370086870974611),(303,117269973957713831009583108),(309,16712007737),(314,8855491124151454646374),(319,1148554810351902895),(324,108207347312616165104844870),(343,15436701895),(345,8634076146023695663258),(347,12483493946),(349,71334962276496765657505938),(350,855786745685713044),(354,16644735096),(362,1333096279584350225),(363,15838453821),(364,1058450378587398298),(365,13691838661),(369,112162871140533),(379,1441184320110108703),(382,175925618933791),(386,954865384107442239),(391,918837140468826260),(392,12819095702),(394,1004406083547447455),(395,1873567268135698482),(400,175925887434769),(401,15705210986),(402,1459212463790161989),(406,127243058445614023782727747),(409,13577641400147481837626),(417,616566079247609641456335437986),(420,1603343596932210761),(421,193140409413007300944476553220),(423,13691822274),(424,1121528264047132840),(425,15704465514),(426,15906537669),(430,1148549312122773662),(435,98416895131799),(440,169328750534697),(442,13893099706),(451,9408830389920308936850),(457,579424250922595948957863018691),(459,71334740884030589123387548),(460,64379764447928394629660708),(461,128452353245149422426865732),(465,17114800369),(466,9445818464106941366448),(472,13208364209366475874383),(474,270248416792412201),(475,62126366826537),(476,8117526766917053014168),(477,954862088324022309),(478,1153054011329061083),(490,12396716465226540220488),(491,126457663250629),(492,1085495069048692899),(494,1040455772025512107),(495,1769969080590188548),(500,136355146301539),(511,122059079540891),(513,1736825),(519,10201538577),(532,39216992801527575382267219979256832170),(536,1080992568865448047),(543,1333096278779002897),(544,121510733455532),(546,120410818715801),(557,1663173),(567,11806425148020826218537),(576,1603340846676647972),(583,11363685296194319745077),(589,23891640325),(593,196819494387719),(609,13135135721761327120452),(611,16107864176),(624,76775460501638579655975074),(625,72241988714110318246510746),(638,126038375449184045097173033),(640,1085496716369977517),(644,140753663336629),(645,140753663074477),(659,778263),(662,14765695179),(668,104466155479194),(672,1076489519061254295),(673,9445818463005819003055),(679,112161730027669),(682,16926806333680657260265480),(690,34156139324222143325405216),(691,112712626946228),(692,9372026984762365960366),(693,14832804012),(695,572011035054719035),(696,3023169),(698,1396185706828996646),(699,4169459615447818870857),(703,231453774987314),(710,589329282504779927391449628818),(713,1153058409308160169),(715,140203907522741),(717,1396146674367512598),(727,1720444884026638395),(729,38387453497865138430525490),(740,14351864145614343290884),(741,14315015698961427202052),(742,14499438098204019703812),(743,1441185968840581145),(744,14647012050793696116740),(745,14794586003383372529668),(746,14942159955973048942596),(747,14794631044877875544068),(748,15089787958356128956422),(749,126038375449184045097173028),(750,8191345281055881379998),(751,7464719093149618163168518513033264),(752,3547457),(753,569483248557709473859642834972),(754,3252489),(755,9372026982009962094644),(756,14499483139698522718212),(757,14610163604140780027908),(758,202317723713553),(759,14942204997467551956996),(760,126034501605920164077453380),(761,14351918195407746891782),(762,572019282264440900),(763,14610172612439680614406),(764,233103042428978),(766,126458065109065),(767,1603343596931948585),(768,2285845),(769,855786745148760218),(771,1441185969578876953),(773,8855473082259450224692),(774,3186971),(775,11843079942089057124372),(777,1896077572711030825),(778,139648178307145),(779,1004406083547381919),(781,8634067138824910569624),(783,1153058409912516776),(784,19932323896),(785,3547433),(786,3186987),(787,128654940856372),(789,544968544220520489),(793,1703910586891928834940339568640004),(796,1148554810285146280),(797,3449141),(799,86871620378773),(800,229254751731762),(802,3449143),(804,3547447),(805,3383611),(806,3416379),(807,69822948220969),(808,3416411),(809,14094393464882962882654),(814,1724912746170351648),(815,106665178718370),(816,855786745283059866),(819,129758010237141),(821,1396242340805673032),(822,106663500726344),(823,533621239635708683153523776462564964302854),(825,1053948976305422442),(826,3449173),(827,1144020968852832382),(829,954869784503271508),(830,4685968442364458041376),(831,463903750927810601),(832,3514721),(833,1391674414445535273),(834,1067457028019355804),(836,581655),(837,3449189),(838,196271349284926),(839,999919527357005975),(840,1616854396015837264),(842,1896075923175522342),(843,4685981961960506916923),(845,3023211),(846,3416427),(847,3481963),(848,195720250826797),(849,1441184869328953369),(853,954855486892179495),(854,589330491430671611160809824443),(856,242661032745497172557686931464),(857,170428262187046),(858,1058466322244468931),(859,1441214007192543273),(860,8781690634857503539346),(863,28253823017),(864,1622039),(868,14295793821),(869,1080993118420090992),(870,11275534393),(871,1017915782448038034),(872,6936804533563573993620),(878,1564831),(879,25636626542),(881,1144046262788341919),(882,1071984270166769859),(883,11806425148020893351983),(884,1396185707433099286),(886,2031768),(888,15772180658),(890,76775423657685628815917169),(892,140754199847065),(894,15772065955),(895,131405465313438),(896,11363865416539444756521),(898,9372026984762298851546),(900,4464377809005609107476),(902,17046896766),(903,12765570287955625025562),(904,210015244501051),(905,195720318378052),(907,126458804084886),(909,13355951675504417628234),(911,1585318752055590937),(913,13020446866),(915,1071983720075387046),(917,15435874389),(919,8892402629447102578844),(921,8855491124149307170868),(923,1004422574141300882),(925,12080291892),(929,1071985916682657955),(931,131951596798037),(935,140754199945385),(937,170428262187030),(939,7859159751647963676825),(941,25636626523),(943,11806726938678446850107),(944,1612350796187099177),(945,195720318345284),(947,8781713157805590405283),(949,129757137559733),(951,11476992165),(953,102265051635863),(1020,105015844126871),(1021,117111143178393),(1022,1071986469458452675),(1023,14462598659850004201478),(1024,15121652085187000624538223610226065412),(1025,52178486636574304610812631909379735556),(1026,8338914723447854104771),(1027,210015244632123),(1028,999919528095088794),(1029,1148547112361484495),(1030,15906726044),(1031,3383607),(1032,15121510078609214046209153087049875460),(1033,1062978719374139562),(1034,837768498012176421),(1035,1582216129875072045039775274549252),(1036,124805442617490),(1037,130307900022971),(1038,14832853164),(1039,15772475570),(1040,11437445230550160130089),(1041,3481957),(1042,170431215001641),(1043,999920078253678739),(1044,229253677752355),(1045,140203705983135),(1046,3481959),(1047,2941239),(1048,33249408106538926386593830),(1049,13020602547),(1050,8080529691030267969695),(1051,140203907596495),(1052,15532644931812305838116),(1053,116555816534097),(1054,17181548747),(1055,7342682445530401095826),(1056,13245014472893621649444),(1057,128657827389637),(1058,1342104578082299938),(1059,1630365194897940522),(1060,140202699415726),(1061,117111075815572),(1062,131957302050973),(1063,195720318345252),(1064,1603335349118509092),(1065,8117553791813352095893),(1066,116554340130821),(1067,1724948480298278938),(1068,170428262162454),(1069,12765570287405265018909),(1070,3088681),(1071,195719982514212),(1072,140202431004822),(1073,3383679),(1074,3023205),(1075,441390150904619044),(1076,136904768397481),(1077,15384836788193312669716),(1078,196819964190758),(1079,210015244476478),(1080,136904768397465),(1082,3137833),(1083,1153061708514517182),(1084,3800398606792762212393),(1085,3481897),(1086,17046167611),(1087,8781713157803979694253),(1088,572008833682415657),(1089,572019282264178729),(1090,3088705),(1091,544992184458739750),(1092,25703686200),(1093,14647124667723489001476),(1094,8670987641972017627331),(1095,4169428065508798046233),(1096,2548009),(1097,16175177884),(1098,3416421),(1099,67103463590368790980288686),(1100,3416373),(1101,18740564065546316900859940),(1102,12483723315),(1103,435580206647270394557213524506863172894724),(1104,1153061707843354831),(1105,140754603008207),(1106,2924841),(1107,1612358493171146790),(1108,196819494158374),(1109,196819964190790),(1110,1612358493171146822),(1111,23891599365),(1112,508967238213476393),(1113,3449129),(1114,1017922930213347477),(1115,8080529691030267969683),(1116,1396149973305196582),(1117,23892639749),(1118,71939794188723605458084010),(1119,1153041365200363714),(1120,140754199945369),(1121,25636626526),(1122,116560312737844),(1123,2924855),(1124,1117025214779031651),(1125,140203706245310),(1127,486442639785631785),(1128,1387175209643450404),(1129,175925820301344),(1131,544997684500004920),(1133,4685968424769855832102),(1134,1612345298024710185),(1135,71637488735172821102379162),(1136,1153061708514443471),(1137,1657386792527667248),(1138,1657386792662171721),(1139,8080606256072827879579),(1140,231454446207012),(1141,1148544913472209071),(1142,140203907711196),(1143,140203907711164),(1144,210015244476475),(1145,70730351788226115544768659),(1146,140754603040999),(1147,140753260740789),(1148,855786745484386458),(1149,140203907670238),(1150,122060489269450),(1151,70729097265500169176367258),(1152,11364045560524539576356),(1153,1657386792662171689),(1154,210015244632158),(1155,104466155479210),(1156,1720444883825385566),(1157,986399931912011934),(1158,15772041379),(1159,10920981429183024775176),(1160,4685968447312394436646),(1162,227055728476210),(1163,1414164371814653978),(1164,196819964190755),(1165,1071986469458731210),(1166,242661940067096226279310377001),(1167,3449191),(1169,3137847),(1170,572008833481064486),(1171,1612349146651181097),(1172,93090424309049696622772249),(1173,1657386792527724585),(1175,131402915176610),(1178,855787295844245658),(1179,1603340847884443689),(1180,128658296946835),(1181,5152326321881675633144492078096586),(1182,628946084140266739667064602770),(1183,3137905),(1185,71335294344902343942168755),(1186,71335294326897291684176051),(1187,1071985919098437788),(1188,14228324436),(1189,71637009259452786955165844),(1190,170980635459634),(1191,3481969),(1192,67405768890801585246396594),(1193,1396185707231723558),(1194,1657386792460558377),(1195,1121523862645047448),(1196,4685981958111276613694),(1197,140204444598494),(1198,140753260732603),(1199,1053958868621434964),(1200,2292105426830165765949484571869188),(1201,132507057496213),(1202,128656686538949),(1203,139654083772479),(1204,15705358435),(1205,124257901691060),(1206,11363865418738669363250),(1207,13691756725),(1208,896339318424977717426087690282),(1209,1058450378587521197),(1210,8744603467186022228116),(1211,14899732639),(1212,8560329705973190516902),(1213,12482945082),(1214,14228602938),(1215,1751954682080706564),(1216,140753663336636),(1217,986391685037899923),(1218,136904701313193),(1220,1153021022355955860),(1221,1441185969645985817),(1222,7859159754946901352601),(1223,126458065084500),(1224,210563054059570),(1225,136905372688571),(1227,70730646706396580033298491),(1228,419241834279339531269379410358770293850116),(1229,228706942173246),(1230,1657386792527667241),(1231,1062978720179380399),(1232,1387139475112869933),(1233,1148547112294113455),(1234,3137857),(1235,995415378645057725),(1237,11363460092572981411860),(1238,1878054926790713394),(1239,1878059874593038386),(1240,14228553780),(1241,14698586260),(1242,140753260478620),(1243,202317723713613),(1244,139654017310878),(1245,96725429042773705840017453),(1246,1657386792661884969),(1247,140203907596478),(1249,140203907727550),(1250,15906545853),(1251,75262569062031781549850772),(1252,66801195160903945496641682),(1253,122058811130002),(1254,76774833253793276697493650),(1255,1153061708514418895),(1256,15906414786),(1257,995399983804268701),(1258,959366237238042777),(1259,170428463489062),(1260,1085498367852232874),(1261,140753663393979),(1262,172627352576026),(1263,136904701288617),(1264,121510330605755),(1265,14832672962),(1266,120960574726297),(1267,15235383493),(1268,140203907522747),(1269,139654620708927),(1270,767586904288374881502485971006),(1271,990912328102273171),(1272,8670992119180412764308),(1273,1144034165945254038),(1274,14094393464882962882622),(1275,145655974592827369775372087065332959723524),(1277,995395035397914781),(1278,1387141674337476628),(1279,3137899),(1280,13691756731),(1281,539799590273130441112164728978),(1282,1153061707843092655),(1283,136905372688565),(1284,1441214007326613529),(1285,140753327792309),(1286,76775645036643205490835518),(1287,1144042955796766823),(1288,1148525119041421462),(1289,8781690632659285688478),(1290,72241878051680066983215262),(1291,127006948999314),(1292,959374484850278546),(1293,105014636109986),(1294,127008492601497),(1295,6936804533563641110676),(1296,117110136447129),(1297,1148547113099706558),(1298,1053963273782206618),(1299,15436898454),(1300,1062970471157817499),(1301,129757137699003),(1302,986394983572717723),(1303,15168135331),(1306,15503679651),(1307,990909029164687507),(1308,1950120765219479577),(1309,1040454124167520447),(1311,1148531167496462499),(1312,11438062316065603321915),(1313,1058456975657246874),(1315,15704719466),(1316,113261375930526),(1318,70730351792736861527957666),(1319,777501304935034428973220593690),(1320,628946084140266739667870007454),(1321,139648178307157),(1322,139652205052030),(1323,1144016572014461054),(1324,116558433779785),(1325,106665178718354),(1326,13020651699),(1327,15168192699),(1328,8707921672961711890605),(1329,122060489138370),(1330,12483239994),(1331,122608030015637),(1332,8634062631925674623125),(1333,129757137698997),(1334,1062978718233108643),(1335,106663500767381),(1336,108864671596693),(1337,175926021652497),(1338,15503630499),(1339,6936804533563976687785),(1340,9408879933363896836265),(1341,16107044949),(1342,9408902456310104449197),(1343,14094393462680986837086),(1344,1062978719843958959),(1345,8855491099960051826815),(1346,120960574529689),(1347,1035930177400258623),(1348,139650460008511),(1349,106663500800151),(1350,8633913994994082898026),(1351,126458804101314),(1352,115461271048105568867508248),(1353,616558219569349973360910762130),(1354,11364230276286700634171),(1355,113811936993429),(1357,1603343596663513133),(1358,9371756729744812204100),(1359,15436030054),(1360,1040455773703495846),(1361,14698586308),(1362,122058811130009),(1363,1071985918628880557),(1364,8633995072433504403602),(1365,842274297536159913),(1366,107214867431603),(1368,140753663385813),(1369,6936818042713390014618),(1370,1153051812507123899),(1372,106663500783767),(1373,16712081577),(1374,1058453127232397461),(1375,67103500542409780936261790),(1376,1657386792662171695),(1377,15436857547),(1378,126458737164507),(1379,130306893586637),(1382,999920628009640090),(1383,11438098344859400626217),(1384,1080962874132111419),(1385,126458737156282),(1386,107212988154007),(1387,17046683733),(1388,17047388286),(1389,139652204838981),(1390,64077754421537306766377019),(1391,954876382378442836),(1392,15436775526),(1394,9371981919625409790054),(1395,1053941276435390516),(1396,18740564065546316900859945),(1397,136904768299161),(1398,14899437720),(1399,17114800360),(1400,16712081640),(1402,6491123774564630662586285318012960),(1403,113261375897672),(1405,71032583243129772234465454),(1406,93699573196295577189122101),(1407,1153061707239088287),(1408,1153061707037761695),(1409,500914421684320078174888386807470143619076),(1410,579413369261873683508621492378)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2073062,get4 s2073062 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2073062 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff435a80cf0cf5 0x13c44ac802106ae 0x20ec3d985190d2e 0x2b8401783050faa) (w 0x1a2c0b88496805f 0x1b540c384fb0ade 0xf4c488869708ea 0xbc56c4121868e)) (q (w 0x104c26580930dfa 0xbfc0d18224805f 0x76e0d187a282a3 0x25a40398151060a) (w 0x1b54322843104ea 0x5c432040738ca6 0x13cc423884f036a 0x25ec11d80f70d3a))) (q (q (w 0x25a4251868b0da6 0x194c36a891f1232 0x13dc0b841518862 0xd1c42886410e26) (w 0x1eec3e487ed0476 0x128c34586d302a2 0x1b5448f891912d2 0x2b720a8c4310ca6)) (q (w 0x1f543e987b309e6 0x324039824d02a2 0x247c10b835707fa 0x194c21886d504ea) (w 0xa7c2c8802f0412 0x2b4c0cb84510826 0xbcc090402f818a 0x1de454887150ef6)))) (q (q (q (w 0x29ec12684050a32 0x24c52a89490e56 0x2b4c0cb84510826 0x1ce06284cb005e) (w 0xff406983671271 0x1144039825706ae 0xbc0628ad308c6 0x1ce17f826e805f)) (q (w 0x24e3e8830513d9 0x12c572881510bd 0x19ac3458093068e 0x21c453f86d50c8a) (w 0x3145698451098a 0xa741a84093805e 0xbc062809314ae 0x4860f0878c8127))) (q (q (w 0x54618286ab035d 0x1e020b8ca410f75 0x6be54387951412 0x6bc0a884010cd5) (w 0x1b6c32285e102e2 0x2b4c2288a7f0daa 0x5460178093018a 0x1fd43ce888f0f11)) (q (w 0x5443df8a890fd6 0xbe062802f0126 0x1dea049c40114b1 0x24e04987c1080a) (w 0xff2062c2471219 0x5c63918151819e 0xfe20d7c993005d 0x2acc16641e1866e))))) (q (q (q (q (w 0x1404025820683f3 0x494260881d084a 0x117c01785c515e2 0x81e0d78ad308c6) (w 0x3c00883390d9d 0x224c08784330722 0x43e2d0859d0ace 0x295c02581210f6d)) (q (w 0x167c0f485730a1e 0xef406088930982 0x43c2238449103a 0x117c01785c5040e) (w 0xbc50381af15a6 0x43e13e8928805f 0x1c0c39a8765102d 0x2c0411583f8835f))) (q (q (w 0x11842df895b0b76 0xbe017846115a6 0x81e036806f15f5 0x236a104c2a10b1d) (w 0x22da10bc1850a32 0x8cc4c842258492 0x260c1238068849b 0x11f426a425783f2)) (q (w 0xf0c1df84b084eb 0x12d437f84b084fb 0xce640689448653 0x19ec33685130aed) (w 0x11cc0d886770026 0x10a20d8c487090a 0x2074224880d038e 0x1d1a1a3c4471402)))) (q (q (q (w 0x1f21a8ca530a26 0x12cc0c88159106a 0xdf628987d28323 0x6c21d6c5510685) (w 0x16321d7c02f104e 0x84c2a843bd942a 0x15da109c4b50962 0x1eac3d187a10bce)) (q (w 0x10a650b83f887cb 0x272a246c583048e 0x123427dc485090e 0xd941fc4501904e) (w 0xd1c479848c8a47 0x23cc27d4347888e 0x148c22383470906 0x20121a3c02f0a02))) (q (q (w 0xcd4019448d86c2 0x10b421780f90652 0xc401984b48a03 0xce419a82128063) (w 0x14041608449086a 0x26e2109c0310b06 0xafc19c894700ce 0x85410884b88673)) (q (w 0xce449e8335075a 0xb0421784350892 0x84e0b182130b06 0xce626989ff0b55) (w 0xeb628984f308ee 0x84a224c2150aa1 0x84e1a3802f145e 0xebc22388f30361)))))) (q (q (q (q (q (w 0x84e01782130906 0xca4040822b0965 0xd1e56688f28457 0xba1d7c1c30599) (w 0x144c19c44478a46 0x111c109433988ee 0x3ec1a388268427 0x84e4c98212868f)) (q (w 0x111e3e485130f8d 0x140e0e3850309d1 0x160a1bec37d0fa9 0xf2425884bf0092) (w 0xbc0388aa1078a 0x83c25940498426 0xd243e644b38416 0x154658282ce8a9b))) (q (q (w 0x10ca194ca170651 0xd5419d43818702 0x58c213842b0576 0x20741c08a008577) (w 0xf7415d86610596 0x24f45288a171476 0xaee017821302c6 0x160c15d81c912b9)) (q (w 0x28bc024821308c6 0xf141e484b08093 0x72400783288393 0x12cc11242bb8976) (w 0x8ac15d8031000e 0x12423184bb0392 0x22018c02f0426 0x72401883d908c6)))) (q (q (q (w 0x84c01780490976 0x1263b782cc8063 0x1b403382490aa1 0x83c11280688457) (w 0x82c112420f8ad2 0x83c03e84b700d2 0x20422484b680d3 0xc4c2a8406980d2)) (q (w 0x1c403580fb041f 0x12142c0821300d2 0xbc0188483090e 0x1a7426c832280d3) (w 0x1f3215dc8c30da6 0xaec3fa87f10aee 0x18ec4fe41bf837e 0x1f344aa879c8577))) (q (q (w 0x1b5446187f50fe2 0x6fc2f382bb0d52 0x134c15d81a4837f 0x1b5419186d30d3a) (w 0xaec2f343299186 0xaee46186d50652 0x1fc43ce84f30255 0xbc415d87f50f5e)) (q (w 0xdcc0df81b3044a 0x9dc06389ef053e 0x28c12e811702c2 0x2842c5859105a2) (w 0x1f407d83f703f2 0x1a425683c50066 0x1604239821308a2 0xc42418487090a))))) (q (q (q (q (w 0x27fc26c4033805e 0x1a652382ff0b56 0xdf4095c351148d 0xff40678a5500d2) (w 0x11cc40e89ef06e6 0x160447c84a70906 0x6c411281b301f6 0x68a034c02f0062)) (q (w 0x1b541f281618c8a 0x283409585b1148e 0xff406480cf14a6 0xb9403482f1141a) (w 0x120c239821308a2 0xc40d884a7097e 0x160410781f9005e 0x6c407d8483090e))) (q (q (w 0x264c01780330062 0x3e409c822a8067 0x121424384830066 0xc601782130062) (w 0x12c2019c8650691 0x23aa034c54906c2 0x15244ad40fb8612 0xc407d80070257)) (q (w 0x4ac01741b1805e 0x11dc2bb412b8062 0x143c29f8673037f 0x27c56f8af70026) (w 0xc407d812b0016 0x6c427d81b1005e 0x4ae0178a35005e 0x2451f854b0321)))) (q (q (q (w 0x4aa0c8c487048e 0x1f2095c03108c2 0x170c13f89cf0a6e 0xc4017812b0976) (w 0x4ac2df8b008257 0xd54010412b8062 0x83e432855a8363 0x1e04109c40d0f89)) (q (w 0x8ae14d8aaa844b 0xa743fd80210b21 0x279405e829d1296 0x97605983f28043) (w 0x3c008824b0de1 0x50c08981148497 0x10d424488e68227 0x11942a2838b0d5a))) (q (q (w 0x1194233800a822b 0x1ddc20687a08287 0x10d419a86e48577 0xca62de81310566) (w 0xc3c17081e30599 0x4fc18d42e18482 0x1214034889686a3 0x1ae40a18afa80d3)) (q (w 0x3144d18249022a 0x45640f853f0906 0xe44159804f0ee5 0x28941f741438d1e) (w 0xd8634183708493 0x209c13e8487070d 0x116c034427d885a 0x28a2034c0fb14c6))))))) (q (q (q (q (q (q (w 0x129455485bd0742 0xe0652d8583090e 0xe1e242848d0015 0x2afa1c5c06d0bb9) (w 0x10b4038806d12ca 0xca603783288723 0x10bc1c58131013d 0x288c29f84831016)) (q (w 0x242c1c0409f8886 0x10b407d882701f2 0x232a1c0c461085e 0x3f6230842f01fa) (w 0x3f425483ff0bb9 0x10b4217845b0702 0x9f207ec44308c2 0x3ec415807d0886))) (q (q (w 0x3e40c8407d88c2 0xef20c8c42f0a02 0x9f62a4838706ba 0xc2c07c86030851) (w 0x13ec0c8844104fa 0x1a403e8549068e 0x1a607e846101f6 0xca450984430721)) (q (w 0x3f4230852308c2 0x50c1fd407d80d2 0x11842a483f906c6 0x27a034c06900fa) (w 0x1a60348461022a 0x2b1203ec84d0d09 0x1a6221806908c2 0x25d204fc57d0555)))) (q (q (q (w 0xaca07dca6b12de 0x26ca07ec3bf066a 0xa143d6411594d2 0xb6c25c414384f2) (w 0xb543a441918102 0x3f421a427d8e9a 0x168403e859c81fb 0xca641d87d480fb)) (q (w 0x521a3c86511c5 0x1a420140158442 0xd7403482c486bb 0xe0619a83f886bb) (w 0xd74017854b12b5 0x4a1c3c46100d2 0x2457b8673037e 0x21b2005cadf0016))) (q (q (w 0x78c0e840138312 0xe2e084889e83a3 0x4a0acc1590325 0x3f443040138a3a) (w 0xfe21c8c1350262 0x3e415943bd878e 0xe1c003800a8567 0x143c2df88a111f6)) (q (w 0xbc230895b0a7e 0x14fc1c8806906ba 0x11842df895b0b76 0x1e034835d005e) (w 0x1e1a005c9fb1525 0x11543da40698506 0xf6c3f1435d8886 0x6144208926870f))))) (q (q (q (q (w 0x275407143918502 0x113a1e3c0bf053a 0xf762cf83d98756 0x282a19dc5810675) (w 0x13e412f43e5808a 0xfec54783fc84bf 0xfcc50c8095001e 0x3c225834e87ff)) (q (w 0x109e31f80d307e2 0x1bc09b83d707f1 0x1c5c1fd4429884e 0xffc214c4290857) (w 0x1be425f829b086b 0x214a224c58b0b1e 0x1ec2230c9b30886 0x10343af4465881a))) (q (q (w 0x12fc214446588ca 0x1fc454481ec8853 0x84a0f6c7f50fd6 0x230c36a891f093e) (w 0x119e22a87da8427 0x201c36a891f093e 0x7b4218821306ba 0x1e0c43e818c83db)) (q (w 0x7b43c487810ef2 0x6ac1ab802d12d2 0x1b409b819507f2 0x16fc55d80c906ce) (w 0x5741158aa30d92 0x8c42c081730072 0x11242c4859914ee 0xfbc2b584bf07fe)))) (q (q (q (w 0x21f44ac402d8852 0x1e243c087850ef2 0x6562188212831b 0x5041e984f30ac9) (w 0x6543fa87cd0fe2 0x74c0f98219031a 0x11b4273806d12d2 0xf143828357055e)) (q (w 0xb41fd83fd08a2 0x5740b98a770b02 0x15ac2cc85950456 0xfbc1ff8aa3086e) (w 0x16fc55d80390852 0xb625f84490b12 0x24417b851b0405 0x245432b849f10b2))) (q (q (w 0x18dc44c882d101e 0xb4c13c82510c7a 0x1ebc3df8a8908ea 0x1d043b887f50fd6) (w 0x29b43914091913a 0x20fc391415d8496 0x16a4403835c831b 0xbfc0d187a6832b)) (q (w 0x1b54322891f093e 0xfec0648969032a 0x634008803b078a 0x16fc048815d0862) (w 0xfbc2ca82af06ae 0xeba048c05105b6 0x13cc2ad418d848e 0x1f9c3e287e507a6)))))) (q (q (q (q (q (w 0x1b5c48f894f093e 0x25a421886df0daa 0x298419b8722832b 0x13cc34841ab94da) (w 0x1fc41e98a0f093e 0x6543fa87cd0fd6 0x165404881ab12d2 0x9741f983ef0146)) (q (w 0x3541ab82af05b6 0x127a048c0510b7e 0x1a2c48f871306d2 0x283c279855b0d52) (w 0x65623a83d30fe2 0x11b41e08a4302b9 0x199c026880d0e6e 0x1faa0aec04d101a))) (q (q (w 0x6563fa87cd032a 0x6940d5c2ff0345 0x6ae0d587a083a7 0x1eaa0e9c1d311c9) (w 0x74c0d1c9670346 0x1b5c322894f0356 0x65421886530daa 0x33c068845102ba)) (q (w 0x2441fe83f90192 0x218c36f40918b7e 0x10c40d581d30d4a 0x191436a86de82bb) (w 0x5740d141958862 0x159c2d1415d832a 0x83c3b14195818a 0x1fc41e98a0f09e6)))) (q (q (q (w 0x5743fa87cd0fd6 0xea41a68723032a 0x2ec05980c900a6 0xfbc1f8833d0856) (w 0x28842df80910ad6 0x112455d84bf005a 0x24609b863e805b 0xb457588690869)) (q (w 0xb4c30788d282bb 0x7c0068178832b 0x25e20bcc04f00a2 0x6840bc834f13ce) (w 0xfe409b842682f3 0x12bc2c141a187fa 0x11b4036817b035a 0x14400f80630132))) (q (q (w 0xcbc1b2834f009e 0x116c23081790342 0x21a455d83ef07e2 0x16fc2c8815d0072) (w 0x7e0168aeb0892 0x1914461852700e5 0xe632a88630cb2 0xd8c04e834f1431)) (q (w 0x2862031c3f907f6 0xd8c1a783f30132 0x724236813707fa 0x1de2031c58300c6) (w 0x18ec23287771356 0x1c3401c88c30daa 0x11442368315113a 0x29bc53883fb06ca))))) (q (q (q (q (w 0x121c4f383f30146 0x16640318581090a 0x57400f844b0886 0x1644575886904ee) (w 0x7e22485bf005a 0x212c069813707f1 0xe9c1a7800f065e 0x1b52016c3f107e6)) (q (w 0xe646182ff02c2 0x18fa031c2330329 0x1ce21583d700de 0x26e204ec2ff1511) (w 0x34e16682c70262 0x224c4fd81110091 0x17144ed82e50b3e 0x218c3ad40498482))) (q (q (w 0x58623183f882bb 0x5e63ae80070ee1 0x5ee1bc852509a5 0xb340fc84df0409) (w 0x1604171830f0a9e 0x6ae49784b4832b 0xa741e380bd01bd 0x72642683d8835b)) (q (w 0x74e1f983a707e1 0x7b602681c7128d 0x21e2004c0091491 0x15ec0414203846a) (w 0x6142d588db0daa 0x81640685a28107 0x241a107c4f30f8d 0x84e12082e51406)))) (q (q (q (w 0x122406880ff11fd 0x86612085831032 0x86403580671399 0x2c405c898d0256) (w 0x19e120829d04c6 0x3fc0fc83131269 0x16fc033406b8482 0x2e4109815303c6)) (q (w 0x2c4130898d0256 0x904172829d04c6 0x167c1d585a080cf 0x84c0f1805300ce) (w 0x98c09580b90162 0xb9414e898d04c2 0x54c4e340678482 0x15ac029800b0232))) (q (q (w 0xeac12089c903ce 0x2c6172859f0b42 0x8660268119138d 0x14c46f80971311) (w 0x9040068219136a 0xb942cf85a10756 0x91e22180308457 0x168411580b1000e)) (q (w 0x30c4e340b185ca 0x2c0a981e30432 0x160c18a81e08017 0x11340e1872300d6) (w 0x91c4e4800b0ad6 0x16fc033824105ca 0x279c2c1400b8162 0x1340f382131546)))))))) (q (q (q (q (q (q (q (w 0x2c3b5824100a2 0xfc41d4854e80d7 0x67c40640c387de 0x67c563850c833f) (w 0x2c058876b0b8a 0x1c41c7406b80d6 0x13c426831309de 0x84c00881570262)) (q (w 0x5d448382cd01a6 0x90417281ef0ede 0x1340ca858282af 0xa6c0ab8a93009e) (w 0x17142df824105ca 0x1ac095800b0ed6 0xc544bb400b8162 0x4340fc89350626))) (q (q (w 0xb94035800b04c6 0x2c42df80670482 0x25c15e89c68017 0x3412082e50a72) (w 0x1384421406b8016 0x91c41389ef146e 0x3405885bf0062 0x27ca0abc00b001e)) (q (w 0xc4c16680710136 0x96400f86dd0ede 0x2c42df824105ca 0x26e035800b02ae) (w 0x144026844f01f5 0x3412082e5138e 0xfea07dc1570016 0x2540fc8313062a)))) (q (q (q (w 0x90417280fb021a 0x2c400585bf00ce 0x1c4189400b80d6 0x2e04d800a80cf) (w 0x1ae01380290b35 0x25623584690011 0x94c127810b0c65 0x1ba204dc1690006)) (q (w 0x10ca058c7110a4e 0xeac1f740f381e6 0x144c3f940fb8752 0x43622a87cc8217) (w 0x26b20bac2010011 0x20943df419588fe 0x43a0cfc7eb0f3a 0x2d4391410f8466))) (q (q (w 0x70e37c8092816b 0x220f0c5470129 0x228c2dd8a0508d6 0xc2c184800883cf) (w 0x80645181e703df 0x1d6a109c84d0b3d 0xa7c4c242198daa 0xb1c09883128457)) (q (w 0x26dc5814247859a 0x4f409f86d7129e 0x1464056867d0b52 0xca44c287d108ea) (w 0x11544a4829f0f82 0x1bdc3e787d50fb2 0x171421b87290eb2 0x94e09581c30b7e))))) (q (q (q (q (w 0xecc19382390695 0x11d445688290afe 0x100439286f30f8a 0x194420e86d5123e) (w 0x230c53d83db0da6 0x96620087c28473 0x8e60958ad70472 0x8e456b845504b1)) (q (w 0x171421b829f130a 0x94c09581c30b7e 0x8e600589b10126 0x24ea129c00b0e75) (w 0x112c4ed426388b6 0x230a14dca010b8a 0x11a41fd42af849a 0x13bc1d0838e857b))) (q (q (w 0x253445c42e389d2 0x231c41043158476 0x17a2193c233126e 0x19a19bc5cd0682) (w 0xec42ad406780de 0x14d400443418a36 0x57c32f434b8a66 0x201a12bc25703f2)) (q (w 0x15d21aec9bd127e 0x8621b3c7910d56 0x269c2cf42198c8a 0x20943ed43698b3a) (w 0x84e17682128743 0x173a1d4c3dd0b41 0xebe17c88f1134a 0x1aa20d5c1ab0961)))) (q (q (q (w 0xd243d143b191d2 0x1d6c3ee43b38f42 0xe1e1c387d8878b 0xf662dc81390b6d) (w 0x1e8a050c0a10e45 0x1f3a1eec7a507b6 0xffe3e1877f0812 0xa6e2e2829b1301)) (q (w 0x12ec2e28ab1005d 0x80c3e2442795e2 0x80e3d087b10f1e 0x13c444c89010b3d) (w 0xbfc4a983270c86 0x8cc0b6827b030a 0x1e843c787c50f9a 0x66c1b5885e864f))) (q (q (w 0x11d40c288dd02da 0x20b443d8643112a 0x1d6c3ce419b8c8e 0x2bc4260819b0f26) (w 0x191436a83a3084e 0x130425d83a3064e 0x1e921b5c5c515e2 0x1b541b587af0eb6)) (q (w 0xdae1d184270c8a 0x20943cf829b1189 0x130425d83270f16 0x1e42214c5c515e2) (w 0xabc3c683db0536 0x2bc426087930096 0xe8c17f8821084e 0x2b6c54e44498466)))))) (q (q (q (q (q (w 0xe8c224819f0536 0x2bc426082790976 0xe8c1b5842908ea 0x12ec14d85fc833f) (w 0x22043db436b95e2 0x1e9c3ca87eb06d6 0x12ec1d18327033e 0x67e2e28af10982)) (q (w 0xfca182c3050fb1 0xff40d081370c7e 0x10343c041a187f2 0x12ec284843486d7) (w 0xb6a214c5c515e2 0x3641f883f30896 0x67c22883fb07f2 0x10a42e288c10b1e))) (q (q (w 0x1e4c1ed879081b3 0x1f0c1ed87c0833f 0x1f6c1ed87d08853 0x113e22a87ce8893) (w 0xd9a230c811122d 0x1f3c1c3857d0432 0x36422483a30982 0x86657884bb084e)) (q (w 0xf6c21380d907fd 0x66c4a942198432 0x86446083dd0502 0x67c2148449030a) (w 0x15f406c83a3070e 0x2bc425d84c10b8a 0x2304101419f884e 0x80c02483268407)))) (q (q (q (w 0x12ec260819f0b8a 0xf9c0498af10802 0x159c1b440498746 0xd435842038b3e) (w 0x2bc425d84348433 0x1aac1488218864f 0x1e443be87a30776 0x130423a83270f82)) (q (w 0x2274024819f15e2 0x86421a87d08433 0x8660248af10976 0xa4401a82330d61) (w 0x1e8c1dd86ab08ea 0x1f043c887d10efa 0x12ec26082190536 0xd6024819f15e2))) (q (q (w 0xa1c18a83a30609 0x1df43d986ab08ea 0x67c57884c10f22 0x142401a800b0092) (w 0x89201ac0350b8a 0xd601a8af10976 0x2bc425d80d90fa1 0x66c57e419f8092)) (q (w 0xe8c46087d90f46 0x13042e287c10f22 0x67c01a804915e2 0xde44fb403581b2) (w 0x91450b81aa8093 0x66e2df820081b3 0x1eaa0cfc9710fa1 0x72410142018766))))) (q (q (q (q (w 0x151c00441c980fa 0x11a447042038a8a 0x1ea444187aa8433 0x9162048782844b) (w 0xa4611982ff1135 0x20a14dc5bf11e9 0x1e2c3d7860b05fe 0xd1c2ff4083893a)) (q (w 0x22182c22109e6 0xa7c2c943158616 0x1e7418287cc864f 0x1c3d7801f068f) (w 0x11442fa436782ae 0xfbc19e845b085a 0x186a1b3c3670886 0x6643f343878886))) (q (q (w 0x6661f7833d146a 0x11441fe80c90071 0x6643918a4d065e 0x26cc059801f0f32) (w 0x55c3d5844307de 0xd9c01a80070fea 0xc5a0ccc157070e 0x5b417f823310d6)) (q (w 0x28c00f87970516 0x6643d487f11366 0x2a8c08a8157000e 0x55e1b186e4822b) (w 0x66624284870e45 0x1f64194837d0d2d 0x45404943178faa 0x1f1c441878e86cf)))) (q (q (q (w 0xc8e08a8322870f 0x2742a68349070d 0x1e744ce87cc8693 0x218c35384f3045e) (w 0xe1e04e8687112a 0xd244af83170f65 0x8ac19184c7070e 0xc41b38035005e)) (q (w 0x1eaa018c007022a 0x37a08ac7f50072 0x90c06c40df803a 0x115c1f1885a81b3) (w 0x17cc2e48043108a 0x10e33186650c4a 0xff422880c90229 0x297c1b1824387f2))) (q (q (w 0xc5e14f87f500ba 0x1b409981390aa1 0xd940188a8308da 0x66406783fb07fa) (w 0xc5c2c08483090e 0x542067c7f5053e 0x90a099c199094e 0x28d40998163142e)) (q (w 0x1fd4115859100ba 0x6b4263405d819e 0x17602e89df003a 0x51440840cf95de) (w 0x192c12e8723122e 0xd1419f87d509ee 0x24744678637067a 0x5b423b837110ce))))))) (q (q (q (q (q (q (w 0x2ab41788ad104ee 0x22742c787ab0fda 0x23d42c181e70f76 0x1c1c2df819b1182) (w 0x1f7c3e487690e72 0x1e64099805d000e 0x81202ec0cf097e 0xc422189b30176)) (q (w 0x54617686d0819f 0x58e2d0844d1369 0xb9c40d856b0b39 0x248c410419982c6) (w 0x1fd43f389671186 0x11d413d84fc83cf 0x740d642438466 0x69c1e3805284bb))) (q (q (w 0x1664134417382e6 0x279443483a702e6 0x97405e829d0b1e 0xfca0b9c0bd07e6) (w 0x1e6413d82330e02 0x69e0b987ab003e 0x6144eb863912cd 0x69a134c7990fce)) (q (w 0x17413486431132 0x69e00f81730f56 0x16fc3fa845503cd 0x32422a811483cf) (w 0x5cc02e85a50856 0x1742624115834e 0xbb62df86f884d3 0x45608a87f504d2)))) (q (q (q (w 0x2bac2c581e70f31 0x1eac13c823300ba 0x98a08ac11502e6 0x110c40680b30d96) (w 0x69c02e89b30062 0x4543ef8445000e 0x8841d7405d898e 0x1edc3ed87950f02)) (q (w 0x2bfc00441158fce 0x21241fc41a7812a 0x1e4c10b87da83cf 0x98e02e8784842f) (w 0x3fa006c00d01fd 0x214391400f801e 0x25e04b8722810b 0x1c8a04cc0990e45))) (q (q (w 0x3d439140b38166 0x2de05b872281eb 0x5ea07fc53f1235 0x9e4031417b88fa) (w 0x9a623a834080c7 0x16e2148c2790521 0x4dc2a043178b7e 0x17cc12f892a8647)) (q (w 0x88417e81090716 0x124c0b483368683 0x62a19bc3df092a 0x84017418b8c32) (w 0xd2600f897c8043 0x1edc3dd85190242 0x23da090c0350f7e 0x4821b3c16307ca))))) (q (q (q (q (w 0x4861a480350c72 0x24121c3c8330b05 0x116419986a510c6 0xfba199c3490a3e) (w 0x8ac12e43498662 0xe8e09082b70717 0x253c2f081830681 0x115436b86db124a)) (q (w 0xb7406787b50eb6 0x1c8440a829105a2 0x9ec44e86ef0ea2 0x1eec11083a30f3e) (w 0x484115878d006a 0xd43dd833305fe 0xc1447a87b88307 0x1eec0c187bf0b7e))) (q (q (w 0x1e341d1879f006a 0xadc3d881210456 0x23410d412192fa 0x2a2c097800e811b) (w 0x60c097800c8307 0x4be0258120801b 0x15520c1c223063d 0x8640d3421b82da)) (q (w 0xfe20d3c5c304fe 0xfbc039842b0122 0xe9c4f3407387e2 0x1e9c09480828123) (w 0x2b541a783f28107 0xd8c1c342198c7e 0x1014131427f894e 0x20e2d28082856f)))) (q (q (q (w 0x16dc2dc83090129 0xd8c0d8833a8667 0x160c41980d9071a 0x29413141b18906) (w 0xe8e50787ea814b 0x18521d7c40d0ee9 0x1f3400e83b3835a 0xeec18287ae8777)) (q (w 0x10043ec87cd0f3a 0x1fd41d187cd097e 0xb4c44d43a38fe2 0x44c05980da8777) (w 0x82602e820881b7 0xf1e2df80310391 0xd144ce871908c1 0x126c261827d067e))) (q (q (w 0x208c4a7887b0c96 0x15644d5863d0c6e 0x183c23783190f26 0xc5c178803105a6) (w 0x15ac0ea81210a1e 0xf7e2df807d078e 0x1242fb888b0839 0x1a9c09f813d0ca2)) (q (w 0x8841e9892b0aca 0x2b9c3a6871d0a2a 0x1bac3d4878b0f4a 0x36c051814507be) (w 0x6441b183f707e6 0x9dc15081330972 0x15ac225858f03aa 0x1f421b8209078e)))))) (q (q (q (q (q (w 0x11441ec8031113a 0xccc23484bf003a 0x25410881f50b7e 0x143c1d1831712b6) (w 0x23040d0809280fb 0x16fc03e80db84fe 0x36c3d0407d8746 0x1f243e3878f06c2)) (q (w 0x12fc199812100fa 0x1f628783a30b7e 0x131406dc01f0125 0x14444cb414580fa) (w 0x6441b087948323 0x230439982d3132e 0x4840a2805d0df2 0xe8c28785bf0666))) (q (q (w 0x144c07b407d80fa 0xada07bc07d00ba 0x51603e837d0a26 0x3dc0a282450f8d) (w 0x1f7207bc07d06fa 0x98a0a2c7df0a26 0x6462238513081a 0x1b020eac4a714bd)) (q (w 0x4cc52f803906c6 0x178416e83408267 0x1b5c36d8291129e 0x1c0c39a83c505fe) (w 0xa2c0b682210eca 0x179c0998a8c8413 0x7422a8a47035a 0x3dc01881450b4a)))) (q (q (q (w 0x64403e8431097e 0x8242f3407d80fa 0x1644115829d0f2e 0x1f428f85210a26) (w 0x3de01885a50862 0x3de07b8513148d 0x4ce2428487016d 0x23c20a2c07d0b21)) (q (w 0x3dc05240a98152 0x1f457787f081ef 0xd1c3d7419181ee 0x3dc14f829d15de) (w 0x1c340c8807d014a 0x1f603e8aef01ee 0xfca07bc9e307e5 0x512048c3f10122))) (q (q (w 0x22c43d7407d80fa 0x1f40df87cc828b 0x1e720c8c7f10fea 0x21c438641bf828a) (w 0x1f400f87f5037e 0xecc3d741bf8fe2 0x743ce87f1060a 0x1fd40df87cd097e)) (q (w 0x2c37a41bf8fb2 0x7c3ce81450fea 0x6fc03e87f50fe2 0x1e2a0a2c1910fb2) (w 0xf0c1c74191844a 0xfc20dfc4e909da 0x4dc10c42098166 0x2032108c3f907fa))))) (q (q (q (q (w 0x5d4071899f0176 0x6ac09b85890226 0x3141b183f907fa 0x38e241819914be) (w 0x38c090809d0775 0x1ebc119827b02da 0x1fd41108145035a 0x412089c79d006a)) (q (w 0x61413d816d0486 0x1fd411081130fd6 0x6b43d7879d006a 0x743868ad70fb2) (w 0x2ec4068396820b 0x1f7a089c3f107de 0x122c0df414588aa 0x2cc1f941758022))) (q (q (w 0x1e9432787b4837f 0xe3405042198f26 0x3ce08d811701e6 0x562f585e50029) (w 0x18a112cab50b39 0x9dc4b640638146 0x2b62121c59107e2 0xfc2082c105003e)) (q (w 0x2f43a24245816e 0xc8c1fe427f8eb2 0x120c1b184b907f2 0xc8214fc8330523) (w 0x207a150c587110a 0x6740be829f853e 0x65c03c807504fa 0x5f62c386c310f6)))) (q (q (q (w 0x1d1407183710ea1 0x65c200840d0eb2 0x1d3413e861d1132 0x5f43b6801d0eaa) (w 0x6b43a240e3832e 0x38c200840d0eb2 0x5f43b68755003a 0xb52071c281032e)) (q (w 0x1db40bec2930c42 0x5f60be874c832f 0x6b62c3885d087d 0x99e13382d10541) (w 0x1d54203841104fd 0x158a133c29704ce 0x1d643b4807d0066 0xa7405e81bd0eaa))) (q (q (w 0x1540d7807900f6 0x1640208057007a 0x38c133876d007e 0x9f627985608067) (w 0x155c03e807900f6 0x15c01e8055035e 0x9fe01f80590082 0x29ca149c0350ed1)) (q (w 0xa5435785e105e6 0x2c3b4875104fe 0x99c3b680e3006a 0xce01982958e8a) (w 0xcc132829d0529 0x1aa2019c2670eda 0x1540d7827f0c26 0x1640208057007a))))))))) (q (q (q (q (q (q (q (q (w 0x38c019874d007e 0x17fa132c0350ed2 0x65a133c2d5114a 0xce019874d04ca) (w 0x1f427983b10abd 0x1ec13584bb0ed2 0x11dc019816500f2 0xf402a80e3035e)) (q (w 0xfc02c804100ae 0x1da403e827c832f 0x10fc45986a9006a 0x1540d7807900f6) (w 0x1640208057007a 0xcc0b28197007e 0xa5c0d6419781c6 0x65c3b6803302ca))) (q (q (w 0x1d1451c86ae8067 0xcc120875105e6 0x155c03e84f30abe 0x38c0d7807900f6) (w 0x10402b803d00aa 0x65e149803f00b2 0x65e0cb840f0ed9 0xbcc18f86bf0cb1)) (q (w 0x1d44140807900ee 0xc7a0d6c0330482 0x1dc17985ed0ae2 0x6f43b4807d00f2) (w 0x65c0d6876d053a 0xcc07182410ea2 0x99c0d740338502 0x15c01e805501c6)))) (q (q (q (w 0xa0401f80590082 0x38e3b480330e9a 0x5f20aac15502ed 0xd407140338066) (w 0x672019c0330eda 0x38435440e3830a 0x1da428c80e18bda 0x10401985e3006a)) (q (w 0x15c01f8059007a 0x3843b4417780aa 0x10401985e3006a 0x15c01f8059007a) (w 0x8d457440e180aa 0x1d443a682d104ee 0x6641b381630b1e 0xd403e85bf00f2))) (q (q (w 0x384287831705e2 0x73a0bec1770ee2 0x14441e84eb056a 0x1594278859f06d2) (w 0x11440be87590872 0x143c03e831712b6 0x1e403b807b01c2 0x1c0bc80350ed2)) (q (w 0x1de0bb87710b7e 0x1db443d86c300fd 0x1d414b80e300ee 0x10401985e300f2) (w 0x15c01f8059007a 0xce03b876d00aa 0x6fa01ec40b0ea9 0x10043aa403f890e))))) (q (q (q (q (w 0xcc3a4801f0eb2 0x2872019c03d0eda 0x19a41bf403d812a 0x1f7c01a87e08083) (w 0x15e036824680ab 0x2c36b88070e41 0xa428c88a7105a 0x1ce202cc5bf0e82)) (q (w 0x16638e8059006a 0x22a434c864900c1 0x16fc3a080290056 0xa1439e405980b2) (w 0x1cf4014802b110e 0x102c392402b80b2 0x69c3a040598e7a 0x48448782ff0e72))) (q (q (w 0xa1c13882730476 0x188c0148025004e 0x16446087150c92 0x128c34c87190056) (w 0xac38e874f0e3a 0xac2c7406180b2 0x9dc035402b80b2 0x128c34c86490056)) (q (w 0x243a015c47500c2 0x1c64140875b10ea 0x9420687150456 0x1ce401587310052) (w 0x1c942df8741006a 0x1c94206871480c3 0x243c448827080d7 0x1ac11587190502)))) (q (q (q (w 0xc424185830462 0xd439c80610e5a 0x1cc40148025004e 0x9ec10d40618056) (w 0x1c7411983270e32 0xa401280271182 0x1ac015873100c2 0x341fe402580b2)) (q (w 0x9e4198260801b 0x17a2014c0330b95 0xcc2f5402b8066 0x18601985ee80b3) (w 0x17a035c0330bad 0x176202fc0250066 0x17ca03ac0250066 0x17da03bc033004a))) (q (q (w 0x1ffa03cc0250066 0x172203dc0250066 0x942e8407f804a 0x94019880081c3) (w 0x5de01285d281c7 0x1752002c0250009 0x940554179804a 0x5f6012888a8157)) (q (w 0x20420cbc02512fd 0x19ba0cec0250066 0x200a0d3c0250066 0xcc4b041ad8066) (w 0x944cc41af804a 0x26e019809a837b 0xcda10dc03304bd 0x122123c033004a)))))) (q (q (q (q (q (w 0x10a024c033004a 0x52012c0250066 0x15ec34a40158066 0x1dc01440338daa) (w 0x1de03f80288087 0x16212fc2df06a1 0x108c210817d087a 0x151c2a2831484c3)) (q (w 0xb64079805284cb 0x3e416488f9070a 0x42e08587ee81e7 0x4e44a880f90491) (w 0x1be52e806f0566 0x4dc4a880f303fd 0x1be0378a5d0272 0x202452e86dd11f1))) (q (q (w 0x185a037c0f900de 0x11040e38a6103e2 0x81c1c6848903fe 0x3f40b0406f80de) (w 0x1bc07c806d0352 0x3ce03e810a80df 0x3e63ad892312a5 0x114422a88fd0fc1)) (q (w 0x168c0f9856a81fb 0x1654542880c8217 0x4e600f8956826f 0x279a0b0c299143d) (w 0x16640b041a983a6 0x11b20f8c0bd0ad6 0xc5c08241ff8c2e 0x842103c50f0a32)))) (q (q (q (w 0x122124c3a705b6 0x16aa024c1b7036a 0xbfc0c282170066 0xce3ed85190f26) (w 0x6d612c801f0f9d 0x1dfc1688a850409 0x9643e78a090632 0x41444187dd0442)) (q (w 0x48210bc1b50f26 0x2c41fc832f116a 0x16b422883ef07e2 0x196432a864510c6) (w 0x120c12c87cf042e 0xcc17f88830fba 0x6d408287930502 0x2c40f68120842f))) (q (q (w 0x191443185ab0a1e 0x1e4c14086590caa 0x42a133c2ff036a 0x267c069822d02aa) (w 0x97410c81ed038e 0x282418c877f05a2 0x85c2b5850704ce 0x8842ab82590f9e)) (q (w 0xbfc44187dd0906 0x4143c982810066 0xce2c28055036a 0x1dfa02ac25d0efd) (w 0xbc4103410b9182 0x88411983911136 0x6d43c9816d0516 0x11d416880350fbe))))) (q (q (q (q (w 0xda441e80ff0fb6 0x4820aac0330b7e 0x5543d2800b0cfe 0xda441e80ff0fb6) (w 0x1e4c11080330b7e 0xb4401a87df036a 0x196435485de81ff 0x5b414581559072)) (q (w 0x13c4282896f0f4a 0xcc2df82d101fe 0x1f7c0da87930442 0x143c19940ff806a) (w 0xb4c09086a91206 0x13c40b6828b02aa 0x6d43c982210b3e 0x16fc07f80350fbe))) (q (q (w 0x43c00a41ed8066 0x22cc31d81eb0902 0x55416e81ed0d16 0x88437d816d0516) (w 0xd43ef81b50f26 0x40c2cf84f10f9e 0xcc2df80ff0752 0x191447a83a0802b)) (q (w 0xbcc3bf85cf0cb2 0x2c3688121053a 0x141c08c80150f4a 0x3fc2cf85a10752) (w 0x1e4c11080330b7e 0x5601a87df036a 0x1e9409082d10769 0x541b3819902c6)))) (q (q (q (w 0x1e4c11080330b7e 0x5601a87df036a 0x17841798a0900a9 0x13cc110855d0d5e) (w 0x22c43d2800b0242 0x1f7c0da879300fa 0x15600a87dd006a 0xea416886a30215)) (q (w 0x1abc10985e100aa 0x13cc458855d0f4a 0x88400a87dd00fa 0xcc01a87df0b7e) (w 0xc9200ac1b50f26 0x9d44db855d004a 0x5d2019c5110e36 0x112c2b58443038a))) (q (q (w 0x2804080818c80ab 0x6fc225856b0886 0x113444940ff889a 0x42e0f1856a8203) (w 0x43e05981a9037d 0x119a08cc35f1119 0x1e3a0a2c1450a32 0x62a0aac90311ca)) (q (w 0x82c0ac416382f2 0x5d61c784ea82b3 0x62e3d4868d0401 0x3ba0c6cad51421) (w 0xfaa044c089020e 0x9ba00bc01b002e 0x113c032401b810e 0x9b2032c02f0efa))))))) (q (q (q (q (q (q (w 0x5f2083c18905f6 0xad42cf418990aa 0x13fc41b83c109d6 0xc2c18480090a76) (w 0x6d64f081de8353 0xc420e2c0c10a85 0xdd40e280090ff2 0x73441b41c58202)) (q (w 0x6d42b381c4839b 0x2544df41b58a12 0x6d60da89c30a7a 0x1c6c0bd837b0065) (w 0x71609985828067 0x543f0840b0f85 0x51c11e826c802b 0x44e08980b2828f))) (q (q (w 0x14c42e081a90b71 0x6e045801a8353 0x942045c48b0ecd 0x145c56041df85be) (w 0x7b652e80fe83d7 0x26820f9c22903e5 0x44c1f84201851e 0xdec1bb80768227)) (q (w 0x81e08287f680ef 0x552105c1210f79 0xc6a109c6d7129e 0xb3210bc13d0606) (w 0x86624484df01ea 0x1464114c2b70fa9 0x8f63068028845b 0x11443f84251585)))) (q (q (q (w 0x2a9c52f82570906 0x120c03940458882 0x10cc1c68a5f0412 0x1c18989b9008a) (w 0x26e2022c0c500de 0xd4371406f8406 0x297c241806f0616 0x7e440d84ea8407)) (q (w 0xad427541f9841a 0x27c405a880d040a 0x15ac0fc8009026a 0x297c52e80671486) (w 0x16fc0cc40b58406 0x2d41018332826b 0x24453783fa83f3 0x297c05a81f90b6a))) (q (q (w 0x16641ce83ee816b 0x139416681991402 0x2d652e8a5f016a 0xe241fc81ef08d9) (w 0x1b7403784ef066a 0x2d43788489057e 0x5d2022c0c5008a 0x4d4406844b00ce)) (q (w 0x25c07a806f07e2 0x4c437880c5145a 0x11602282c10586 0x114029858112e5) (w 0x1141f889d3128e 0xeac1cf84ea80df 0x1be1f8806f016b 0x2d44068a011179))))) (q (q (q (q (w 0x13ba05ac04513a6 0x2d42c08a5d0692 0x1bc404b82ce816b 0x1143a1806f016a) (w 0x1bc0e3856a80df 0x2d41048072816b 0x1d0c37885830906 0x1b240294073808a)) (q (w 0x2d627387fd0706 0x84405d856b07e1 0x3ec02986c9065e 0x1cc2c08a5d016a) (w 0x30a037c06f038e 0xb2c406804d13a6 0x1bc02284dd138a 0x204c19a800c80e7))) (q (q (w 0xb2c2c08a5d14c2 0xb9c006c1c7058e 0x8a061c04500e6 0x25c37884890706) (w 0xd342b583ee8047 0x297a04bc0c300a6 0x25c07dca5d09c6 0x30c02981d30046)) (q (w 0x1cc062806f008a 0x3441e4846c8047 0xff41fc844503ce 0xcc419782111502) (w 0x25e364804f0912 0x8c04b80f501f5 0x1bc02280c500e6 0x1161a184b08047)))) (q (q (q (w 0xb8c0ff838109dd 0x8c09585bf1036 0x1ce23a872a80df 0x25e00a83db0afe) (w 0x2a6c11680ab0ab5 0x1e8c3e88279020e 0x253c11480970dee 0x1b5436b868b0c8a)) (q (w 0x5408284551186 0x2ac1b180448157 0xd409585830462 0x297c061c5bf0016) (w 0x1bc0e58009023e 0x40c27880c50046 0x160410c406f901a 0x206c406858301eb))) (q (q (w 0xf241de40fb818a 0xd8c1aa833a8263 0x8a404b8288826b 0xd5c2d486d5123e) (w 0x4d405583f908ba 0x136c26e813103fe 0x13c400580350a1e 0x41440681031036)) (q (w 0x8c09580150b7e 0x2ae07d8a5d0462 0x1914064809703b5 0x11446186d507fa) (w 0x30c1af845d060e 0x2974055806f00e2 0x16fc08280fb0462 0x2c011812b002a)))))) (q (q (q (q (q (w 0x203407a810309e2 0x187a022c0c51036 0x1141128239006a 0x286c165406f8046) (w 0x1c9c037407182b2 0x2034088807101ea 0x8c02282250472 0x1be52e80c51036)) (q (w 0x297401181350aa5 0x854132813109b6 0xd403784dd0596 0x11411281111036) (w 0x203407a8583101a 0x16ea022c0c51036 0x1be4ad85bf04ca 0x184404481df01dd))) (q (q (w 0x23c091832b01c2 0x18ec328841f083a 0x1b5436980dd029a 0x230c01c82af124a) (w 0x59a038c23304f2 0x94410b802b0c12 0x8cc13c89bb01ae 0x10e437b87a303b6)) (q (w 0x191431d82ff087a 0x22636d85e10daa 0x120c2c182b9128d 0x16b42d5850f028a) (w 0xe5408282ff0112 0xb441748a010b7e 0x5421b85a3044a 0x2c01a80230256)))) (q (q (q (w 0x64c1484089808a 0x4ac22a8014811f 0x1bc10340978046 0x1be2c28451012e) (w 0xccc13281e10b75 0x250c2c140978b7e 0x2ae50084890706 0xbfc01c825303b5)) (q (w 0x297406380a10192 0x1943d140a18c8a 0x5405080e50e1e 0x1b4c32886d50256) (w 0x28655c8a2680cb 0x120c05080651185 0xb4417480ab14be 0x22406280450016))) (q (q (w 0x1bc0118097020a 0xf6c57e844880cb 0x20c119857f0143 0x191400a84730906) (w 0x5405080708157 0x41415185850106 0x4ac01a800b0c8a 0x2844cf808e8143)) (q (w 0x230c36a80ab14be 0x1bc03285a30472 0x314022800b006a 0x4ac04b81050112) (w 0x180406640238046 0x52c0c48058808b 0xce442382af06ee 0x26ec12f895f08ee))))) (q (q (q (q (w 0x1b6c31d869d0bc2 0x1d6c07c86d50da6 0x66c08282ff089e 0x1f543d1823304f2) (w 0x1f4c01a800b00fa 0x4ac00a80230dee 0x1c4575877680cb 0x161421c8455080a)) (q (w 0x2c00a83db0546 0x41425f80650256 0x1154038819080df 0xa8c2c282ff0872) (w 0x2c095801507b6 0xd403781050046 0x7c032c19b00ca 0x160c099802c80df))) (q (q (w 0x1bc032825d0482 0x16406580e080e3 0xa0c12f833f068a 0x130c35081a302fe) (w 0x259c3d587990f92 0x17843f6870704c6 0x1b6c109868b0c8a 0x1bc22a85a90daa)) (q (w 0x414011807d00e2 0xc400a40898336 0x6f2044c0230112 0xd4044408f8466) (w 0xb4411982428113 0x16a436a863b034a 0xc400a807108aa 0x16fc082803500fa)))) (q (q (q (w 0x194500844b0b3a 0x25e011808909e2 0xd34050c1d514e1 0x25c1f781d3146a) (w 0x25e0328a010896 0x12141b1839307f1 0x3fc05081388157 0x1c41f680ab14ba)) (q (w 0x168c22580230062 0x28d404b808909e2 0xcbc0d5407180ca 0x2861f98091069e) (w 0x2842c480df0491 0x1bc51a807107e6 0x168c225844d0b3e 0x194044809709e2))) (q (q (w 0x62c12689f480cb 0x194082896905fe 0x2c095801507b6 0x1be011803500fa) (w 0x1be03785bf0385 0x7f2038c401041d 0xf8c0cf81790c5a 0x26bc54d886d1232)) (q (w 0x1a2c48f857f0d3a 0x257c2ad86a90d4e 0xa8c03e87d50652 0x1bdc095801512d2) (w 0x1943e880230fa6 0x2c3d140898466 0x7c03780350112 0x1bc032863880df)))))))) (q (q (q (q (q (q (w 0x53c34480388113 0x22408284550106 0x2c018801500ca 0x2e01a802300de) (w 0x18e2011c15303a1 0x1e02032c035003e 0x11bc2e787a710e2 0x1be110800b0242)) (q (w 0x18ec54a887106d5 0xbcc262806f0cb2 0x1f9c3ca800b0242 0x1e3a037c7c5006a) (w 0x2c0974083875e 0xb412d81c48113 0x135402484d2812f 0x5542798a468093))) (q (q (w 0xe2c04b858e8143 0x1a9443185ae812f 0xc400a84550142 0x16fc082801f0716) (w 0x25e0058121012e 0x160c0d084ab01b1 0xe2c04b829f0906 0x2860498097803e)) (q (w 0x86a038c07112bd 0x5c42d80ed032e 0x11541ed870f0ade 0x1f041ae8790802f) (w 0x2ac21c80168157 0x55403881b1002a 0x1b5c33a8651129e 0x41440386d50da6)))) (q (q (q (w 0x284460822b0b7e 0x5e0058121012e 0x2da04bc1b10061 0x29d401681a106c6) (w 0xd400b80a48143 0x98421d8420802f 0x120c0ab8386814b 0x2ae287803500fa)) (q (w 0x9a050c0a10125 0x1dbc154872705a2 0x48411d81b302b2 0x2e40a840278016) (w 0x19340138947009a 0x5422a88c30da6 0x16fc04b809d020a 0x28414e88c10716))) (q (q (w 0x1f424180ab097e 0x2c01a80170a1e 0x21c401a84c4802f 0x7c44f24027802e) (w 0x1cc4c7404d8df2 0x1402080a480e7 0x2b40ee89b701c6 0xca428c80131232)) (q (w 0xf6c21484490dee 0x1cc2b783e107c6 0x253c01a805d009a 0x1b4c36b891f0ca2) (w 0x5422a88c30daa 0x132c00b80270042 0x11c0058121020a 0x164455e80b6800b))))) (q (q (q (q (w 0x7c37e84c5005a 0x860028017006a 0x1601080050125 0x236c08a81850105) (w 0xd403e8105013a 0x1b340028031002e 0x8600581210476 0x5c01080650125)) (q (w 0x9e00380148043 0x122018c20f0f91 0x36c01040418d36 0x15ba026c1730043) (w 0x2c0908105021a 0x10a40028969002a 0x11c00b804d005e 0x11c01040178042))) (q (q (w 0x4140388696808f 0x1f40058121008e 0x5c1e98005009a 0x1601a802100ba) (w 0x1402540178112 0x11e0ce80a48043 0x12e103829b00f9 0x13600583b70241)) (q (w 0x98c016814100c5 0x484026802d80ba 0x482026c0350016 0xb601a800b005a) (w 0x74c1f9896b069d 0x1400580638122 0x1e5c279815480e3 0x81c2df88f500fa)))) (q (q (q (w 0x253c431880f0162 0x4842c2863d0c6e 0x1c2041c0350016 0x1bc04182510146) (w 0x9e4026802d003e 0x2c44e812105a6 0x2c4025402d800a 0x19144a78863137a)) (q (w 0x161432c865b0caa 0x12e01a800b0242 0x69431380411379 0x1eac375807d0f52) (w 0x2c0908005006a 0x81402a80988083 0x92c03880bb101a 0x5402084830b06))) (q (q (w 0xbf408482d1019e 0x1e2c110804b0d6e 0x48417981290576 0x1e8401a87ab0016) (w 0xb43d3801f000a 0x194010402d800a 0x2c090802d093a 0x16fc0e4401f803e)) (q (w 0x7c11580928043 0x140058020805b 0xa6c003801f006a 0x7c570802d002e) (w 0xd6c45781ac802f 0x15fc24f842907ba 0x19340ca80730942 0x1b4c3458645123e)))))) (q (q (q (q (q (w 0x17446185190daa 0xd4082809308aa 0xbc00a8005113a 0x48400f8017093a) (w 0x7c04940058016 0x1431c800505da 0x1600b849d006a 0x602005c3b111c9)) (q (w 0x3dc1f84017800a 0x3b40748076803f 0x1438587bd0fde 0x1414280688043) (w 0xbe1b98420805b 0x25bc2dc839f039d 0x14c4285859f11ee 0xd627f85c10352))) (q (q (w 0x251c24488bf13b1 0xbbc0f481e5039a 0x6a429880070236 0x1704092803509fe) (w 0x1bb2003c4ff11de 0x8f40774035800a 0x12e00282c48083 0x13605b80f70489)) (q (w 0x1fa202ac0050991 0x143c3405d800a 0x1a600287ac80cb 0x1f2a037c0050fad) (w 0x143f94071800a 0x1de00287ee80e7 0x1c2a03ec0050b8d 0x143cd4083800a)))) (q (q (q (w 0x24600288c88113 0x27aa049c005149d 0x145674097800a 0x2ae00283e88143) (w 0x50a058c00501f9 0x29941054005800a 0x2e61a98076816f 0x462061c4850e4d)) (q (w 0x14417040c78912 0x32e24d824680a3 0x92000c0010135 0xd8c0d5402583ae) (w 0x52008c4850022 0x117c00a409b870a 0x33e2318014819b 0x5206bc4430029))) (q (q (w 0x10b400a40d9885e 0x56219801481b7 0x3a06ec413071d 0x104c236400f8826) (w 0xfe242803e81bf 0x2d2000c2370001 0x7dc01240b58912 0xa141408088804b)) (q (w 0x3be078806881c3 0x3c603b84f300e5 0x86105823f0041 0x23b207ac40100e1) (w 0x3d40378981036a 0x3c607884f10b82 0x37a07bc6d311e1 0xd6419640df86ca))))) (q (q (q (w 0x6740be807b067e 0x13440db81b901d6 0xac23b82a90556 0x3e627a84f700b2) (w 0x193442d80e9013d 0x3a4021409f8ca2 0x14ac266842101d6 0xf8402340fb8a52)) (q (w 0x11e26c841d0372 0x3f62be841b0561 0x8620f80210b65 0x3ac211857d0561) (w 0x3ec21e802b00f6 0x14a429584cf099a 0x3ae328864d08aa 0xa9c15280f900e1))) (q (q (w 0x11c0dc843d014a 0x1944326847709b2 0x3ac2d886d50d3a 0x20c03b84f509ee) (w 0x3c410382f908aa 0x168c16882ac808f 0x3f40108437082e 0x1944075804709a2)) (w 0x11dc04184f10c9a 0x115403b84f709ea 0x3c410382f90546 0x86078820701ee)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,762596454446163486473525157912),(2,1474617),(3,17114734827),(4,13825851550),(5,4169459615997574586404),(6,71335294182765060641104028),(7,878288799226093659),(8,127558852567208),(9,196820165517359),(10,120959836307546),(11,2080894),(13,1396149973103583251),(14,1376393),(15,14295777428),(16,1053908290817974331),(17,128654538793125),(18,57495702826147462303601497234519375876),(19,2089050),(20,1747438439814627332),(21,1769956437951479812),(22,1245241),(23,12766061181414587195418),(24,131957099700296),(25,2256104348320290904778213977691630479967569563546630242308),(26,152),(27,11953868503918762827842),(28,69825297031190),(29,126457663250626),(30,140203236114585),(31,1040456322788130969),(32,188184417019210815777936654340),(33,23576857594774246886965252),(34,1247513591066845202),(36,60149798141751235799932432834730622980),(37,1736824),(38,117111008960674),(40,842272647731691668),(41,13691617436),(42,16108036264),(43,9371792768990681841823),(44,1783467236833591300),(46,15436021862),(47,222656339492894),(48,1823999633479925764),(49,117110472081556),(50,10201530392),(51,17047347391),(52,12080578612),(53,1805985234970443780),(55,14228062292),(56,983112),(57,16107110512),(58,224855362748446),(59,15704457322),(60,217708537167902),(61,215509513912350),(62,17249059056),(63,1751936541212688388),(64,113262516822174),(65,983045),(66,13020446739),(68,11275272232),(69,1071986469458370723),(70,10182981076688318988309),(71,6247190151800804306098338001993732),(72,132507191148643),(73,94907539839257717953232922),(74,17114587310),(75,17046634559),(76,106664641708181),(77,129206375243866),(78,17047175231),(79,126033985092572603837014045),(80,1396242336375595049),(83,14295400541),(84,572007184414973977),(85,15704457315),(86,4685936919366223913033),(87,10182981046451145187346),(88,959377779828129887),(89,959373384130699413),(90,8781713157804718055596),(91,1523770),(92,1917034),(96,14027440332),(97,130857387450534),(98,15772115107),(99,129206509404355),(101,118790096345335697382801426),(102,14966972506),(103,14966579290),(105,9372022453122037596330),(107,14832803930),(108,122060555894874),(109,122060556288090),(110,927853687049044059),(111,9371986443567277260891),(112,1376313),(113,225330175238654026754770034692),(119,1474612),(120,140203436998765),(121,1080992561953177711),(122,983125),(128,132507057758421),(131,1396172513092190255),(133,121510330458277),(135,1022434226421907609),(137,8670960623672049811609),(142,636372817165024375201051394201),(147,130869688240410236721250326),(150,702645664576864392),(155,1157555412134437017),(163,13135477955743474712611),(171,130857454854339),(173,130857387475107),(174,27717001307),(176,6936791018366443921556),(177,252559716987521837669936152580),(181,17046683769),(184,108864671596697),(187,1805979736741134340),(189,13355929156956256428111),(190,1787979085415464964),(193,6491123774564630644571886808530976),(198,1148525119041421464),(203,213861655527428),(204,140753260683451),(206,225328059175747842285173432324),(208,14295810200),(211,7951576108272503065370377547481134),(215,34155032438489284604035076),(218,9445881516150253854909),(223,959374485789884569),(236,2892097),(240,140203773485279),(243,140201021694126),(245,1657386792527945775),(246,8154420255065411903641),(247,140201558532283),(248,9482621866514494857369),(249,72846488341756047795757220),(253,792373507637275007030577659936),(256,1387175209240772653),(259,17046683768),(261,12483231802),(267,1441221703773913119),(273,11216124826914795126824),(279,1720444884228071486),(293,129205704016052),(303,1441185969377550365),(308,13578415989046484197455),(343,572011035054719029),(350,17114456214),(363,15838453821),(379,1441184320110108703),(386,508965586664333353),(391,918837140468826260),(402,1459212463790161989),(421,132507192090782),(423,13691822274),(435,140753260683445),(440,169328750534697),(460,64379764447928394629660708),(461,128452353245149422426865732),(466,9445818464106941366448),(470,572019282264277054),(476,8117526766917053014168),(490,12396716465226540220488),(491,126457663250629),(492,140754603065503),(513,1736825),(557,1663173),(583,11363685296194319745077),(638,126038375449184045097173033),(641,8892402629447102455981),(662,14765695179),(673,9445818463005819003055),(691,112712626946228),(693,14832804012),(715,140203907522741),(749,126038375449184045097173028),(752,3547457),(760,126034501605920164077453380),(764,233103042428978),(767,1603343596931948585),(771,1441185969578876953),(789,544968544220520489),(797,3449141),(800,229254751731762),(802,3449143),(805,3383611),(806,3416379),(808,3416411),(814,1724912746170351648),(830,4685968442364458041376),(832,3514721),(837,3449189),(846,3416427),(847,3481963),(848,195720250826797),(857,170428262187046),(859,1441214007192543273),(868,14295793821),(883,11806425148020893351983),(900,4464377809005609107476),(905,195720318378052),(911,1585318752055590937),(919,8892402629447102578844),(937,170428262187030),(939,7859159751647963676825),(941,25636626523),(944,1612350796187099177),(945,195720318345284),(949,129757137559733),(1021,117111143178393),(1022,1071986469458452675),(1039,15772475570),(1041,3481957),(1045,140203705983135),(1047,2941239),(1048,33249408106538926386593830),(1057,128657827389637),(1059,1630365194897940522),(1067,1724948480298278938),(1073,3383679),(1079,210015244476478),(1083,1153061708514517182),(1089,572019282264178729),(1092,25703686200),(1097,16175177884),(1098,3416421),(1100,3416373),(1102,12483723315),(1105,140754603008207),(1109,196819964190790),(1117,23892639749),(1121,25636626526),(1128,1387175209643450404),(1129,175925820301344),(1131,544997684500004920),(1137,1657386792527667248),(1138,1657386792662171721),(1142,140203907711196),(1144,210015244476475),(1146,140754603040999),(1149,140203907670238),(1155,104466155479210),(1156,1720444883825385566),(1167,3449191),(1187,1071985919098437788),(1191,3481969),(1201,132507057496213),(1202,128656686538949),(1204,15705358435),(1207,13691756725),(1216,140753663336636),(1221,1441185969645985817),(1229,228706942173246),(1231,1062978720179380399),(1243,202317723713613),(1245,96725429042773705840017453),(1256,15906414786),(1260,1085498367852232874),(1262,172627352576026),(1266,120960574726297),(1267,15235383493),(1268,140203907522747),(1278,1387141674337476628),(1280,13691756731),(1282,1153061707843092655),(1296,117110136447129),(1301,129757137699003),(1326,13020651699),(1327,15168192699),(1331,122608030015637),(1338,15503630499),(1340,9408879933363896836265),(1342,9408902456310104449197),(1355,113811936993429),(1357,1603343596663513133),(1359,15436030054),(1362,122058811130009),(1398,14899437720),(1402,6491123774564630662586285318012960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2073062 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x5f410b82d70839 0x97c015805900f6 0x1a2023c4550002 0x10dc0d340a584f2) (w 0x262c16885a3081a 0x29412f80470056 0x11e22a808300d2 0x15ac02880bd0069)) (q (w 0x1a042f080470ed6 0x1b6436d863b0ca2 0x13c42d686d50da6 0x394103845500de) (w 0x13dc27a84f3012e 0x14ac29480210416 0x1dc26680f1040e 0x1154328899a808f))) (q (q (w 0x1ec2f0821681d7 0xac36d82d1014a 0x10f42d685a30ed6 0x25c0758421086e) (w 0x14a429584cd008e 0x13dc27a808309e2 0x3c4103845500ee 0x1972023c0210416)) (q (w 0xc0c09e85b1014a 0x1dac01582d100f6 0x20c21b843d0b46 0x5b40c140eb88aa) (w 0x1d5a052c069014a 0x29407bc2e50482 0xdbc032849702ca 0x17840d38471081a)))) (q (q (q (w 0x1b6436d868b0d02 0xc0c09e85b10daa 0x184015863500f6 0x13c407584550106) (w 0xfec06f83fc814b 0x47c07381270192 0x2bd206fc20708aa 0x3dc03482df02da)) (q (w 0xdbc01a849702ca 0x1d431a867107aa 0x178423880df00be 0x1b6436d868b0d02) (w 0x81c22a85b10daa 0x3ac0528097027e 0x13d4279847709e2 0x3c4103807709ee))) (q (q (w 0x88a02fc0210416 0x4f410b831d0516 0x1a431a807b0606 0x1dac030802b05a2) (w 0x20c21b843d0b46 0x1d61b688aa8057 0x10e09f813d0085 0x1b5448f807500e1)) (q (w 0x242404180430cfa 0x1b6c2f0802b08aa 0x13c402f805d1212 0x1dc27b84f509e6) (w 0x82c078820708aa 0xae023806f0042 0x115433e83cb00e1 0xf8c09f804080bf))))) (q (q (q (q (w 0x20c20e842100be 0x1b4c328837900b6 0x10603b84550b52 0x93c12a828d015d) (w 0x6ec00182370292 0xb4403486050c5a 0x168c3b5806b00c2 0x13640208437087a)) (q (w 0x1b54369863b0d3a 0x13c401583790b52 0x13dc27a84770106 0x3c4103845500ee) (w 0xe02380210416 0x162015c0d50069 0xabc000825f02fa 0x11540418069000a))) (q (q (w 0x1d5c08589068003 0x43b582e50482 0x194037820700ce 0x18ec10584770056) (w 0x16c436d85e10daa 0x10610384550602 0x1d5c2b581e300ad 0x43b582e50482)) (q (w 0x82c03b847700ca 0x1b6c2f086d50c76 0x115418085b100de 0xac0fa8009040e) (w 0x8402380030082 0x3c427b84f509e2 0xe741dc400380ee 0x16b422880b101b2)))) (q (q (q (w 0x81c4c5865510c6 0x25c03480d501ae 0xae2438a5e8043 0x142f080430635) (w 0x242436d80ad012e 0x240fa802b00ba 0x2c405980cd019e 0x1c422d834d01b6)) (q (w 0x11dc04183f107de 0x27f2020c0d7040e 0x192021c069000a 0x1dac50080210082) (w 0x35c2d182d100ee 0x39442b85ac8043 0x11e06b80150162 0x210c4b28a9701b1))) (q (q (w 0x36c533801480b3 0x5402c83ee802b 0xc06b802107e2 0x3c427b84f509e2) (w 0xe07a806f00ee 0x8606780cd0011 0x8e036802300ad 0x15e239809109d1)) (q (w 0x168a02cc52d01b5 0x14c2b583f1022e 0xbcc288883080a7 0x8ec039807700ba) (w 0x194206807080b7 0x1f14018876280bf 0x6e00d80ae80c3 0x382033c2eb02c1)))))) (q (q (q (q (q (w 0x3a016c02d1442 0x224c03e400f8046 0x1ae1a589d88047 0xfd4036c33d0e25) (w 0xb442d18893017e 0x279403281410636 0x1b54345800300ee 0xb4037c6db0bc2)) (q (w 0x1d617f84510b5a 0x1bc3ad8aed01b1 0x1d401689e505fe 0xd403687fa80df) (w 0x1b54345800300ee 0x1b603780d70eb6 0x82c09f8049008d 0xb44172831b042e))) (q (q (w 0xda023c2ff0106 0xc7c3898147004a 0xde41bb8141081a 0x2f40b0402586f6) (w 0x35c2b5802500ca 0xf9c03e80470b42 0x16940558083005a 0x2241d683730006)) (q (w 0x1b54322868b1106 0x211c36d85e10ca2 0xbfc11786d30d3a 0x1b4079807300ee) (w 0xde4f2805e804b 0x17453a80110099 0x238c354891f0ec2 0x224110807100aa)))) (q (q (q (w 0x17c05e806700e6 0xc03b80370ad6 0x9601282070b2e 0x34c072802f13b1) (w 0xbe12081c700a2 0x14bc273845b0ff5 0xbc10580a10906 0x1b5436986450ca2)) (q (w 0x7c43ad84550112 0x10dc06b856b0b32 0x81c01a80bd13ca 0x941b3859709fe) (w 0xcbc53e81e6805f 0xde3fd845b069e 0x27942b5844b0b2a 0x941b3807d006a))) (q (q (w 0x279401a4025805e 0x274419781a0805f 0x11e4f283ef0b46 0x904187800f00a1) (w 0x218c437816a801f 0x3c2c3809d0d76 0xd405e87fb069e 0x15ac06b8025005a)) (q (w 0x3e023844b089a 0x1af444a840b00c1 0xcf41a780110b0e 0x2f403380550ff6) (w 0xb40078597006a 0x11c225856b004a 0xe240e08008801f 0x12241a5872f128e))))) (q (q (q (q (w 0x24068812c8013 0x19c00e87fb069e 0x113403e8035017a 0x15ac00783670896) (w 0xdc01a4009808e 0x112c00785070012 0x168a004c0470ad6 0xba007c5a10046)) (q (w 0x26004896f0896 0x4622d89e709d9 0x76021815d0c6d 0x16422888891185) (w 0x28aa011c28501ae 0x1f403584ff0136 0x9606b81990396 0x102016c0970b59))) (q (q (w 0xb44500816f072a 0x2ec19e800f0932 0x1a406b83f107de 0x1b5434580350012) (w 0xc03b80ab005a 0x8401284510046 0x5c06b8059019e 0xa14444875b001f)) (q (w 0xf3c21d839a8043 0x26ec000834506ee 0x1b5c36d863b0bc2 0x25c3ad82330daa) (w 0xd406a8069000a 0x1c400180770156 0x3c00483e70042 0x22c05a80848047)))) (q (q (q (w 0x11cc04881970a06 0x20c1f380010052 0x8cc36a863b1376 0x1d6c36d85e104be) (w 0x7ca000c00500d2 0x13f42ed808902ca 0x280402981c700ae 0x8cc3698001072a)) (q (w 0x13fc00280970eb6 0x354034819900fa 0x3c0118021006a 0x52000c0170012) (w 0x35c1f883ef08b6 0x2224478400f8002 0x3c142840b0f62 0xbdc02240158002))) (q (q (w 0x27c2f080870036 0x1b4c36d80390c8a 0x230c00e80a90daa 0x82c17c806905a6) (w 0x1400483e708aa 0x4004800f002a 0xd8c0f64001802e 0x1e3c1f7803f14f2)) (q (w 0x1f2446b85ff067a 0x225407780b90816 0xf44f485870d7a 0x4dc4cf400f806a) (w 0xf41848a05001e 0x241428001006a 0x7bc06381be801f 0x16640e3800d0022))))))) (q (q (q (q (q (q (w 0x44c2b5844d0896 0x460cc80c5026e 0x12540f581690065 0x1f2401887c500c2) (w 0x25a405c86a10816 0x3c45d80350022 0x2254328869d129e 0xf9c2c386bd0d86)) (q (w 0x44f480ef004e 0x297a007c009050a 0x63c061802b021e 0xd4008c03d0a96) (w 0x1c403b83050112 0x27a4039800901de 0x6ea00ac00f0002 0x5f408384d50c52))) (q (q (w 0x8cc2fc86450d3a 0x1a9c4a7816f02d2 0x239400580050d52 0x2ac00a805d0a22) (w 0x3bc013800300ee 0x1cc04182a30012 0x3c038800113d2 0x63c008818c8017)) (q (w 0x20ac0ab80c300aa 0x27a440f853f14ba 0x31c0f7800c801f 0x6fc364856b0b32) (w 0x66409b80c507de 0x4c4178106801b 0xfe40f087fc8023 0x11a4552401382e2)))) (q (q (q (w 0x3400983d7065e 0x3140078035026e 0x2e000800b0332 0x1af432084770171) (w 0x3644e82850b0e 0x135c05187090375 0xcf419281eb07e6 0x5bc1f388d709e6)) (q (w 0x1af434e839902d2 0x2e42c386c3129e 0x5f403f86290cc6 0x1f241cc801902d2) (w 0x15e41f183e10816 0xa140778027001a 0x4042a1400d913a 0x30c1a780c107de))) (q (q (w 0xf6418685670102 0x21dc29b89811146 0x2c00480010b82 0x240058001001a) (w 0x13c1df80dc801b 0x57c0ad894709de 0x207c241853f004e 0x3c04c801e801f)) (q (w 0x412584830b06 0x3600680090016 0x2772009c13f0119 0x29c238401581c6) (w 0xbd403c83cd08a6 0x178417b81fb0636 0xb4c36286c70d02 0x4c2c386310146))))) (q (q (q (q (w 0x5a40be81770c0a 0x234412883e307c2 0xf9c44c86410402 0xb4c3158235004e) (w 0x2c05b401381de 0x4c23a8a9e802f 0x1af444a88bb002e 0x2414280010b0e)) (q (w 0x76438f400d801a 0x67404783d10c0e 0xb4c1f08419082a 0x4e07480ed05e6) (w 0x226404183e70c82 0x9c11a82f30126 0x34005820b05a6 0x1934004800101de))) (q (q (w 0x25411383a4802f 0x23ec29b84bd1146 0xdcc2f840198b82 0x674277843b07a2) (w 0x11e424784910a7e 0x1cc00b84730156 0x24c15481b30032 0x1934013808305e6)) (q (w 0x5a40b783710112 0x8d41698899049e 0x3bc006800b0416 0x18a00bc0090002) (w 0xb4c11a82510146 0x32c03d40198416 0x124049851501da 0x18dc411869f0c96)))) (q (q (q (w 0xc03b80190c7a 0x82c17982d30106 0x7a00cc21d043e 0x6e11a82510146) (w 0x13a44a385950239 0x24c15480e50366 0x92c00d86370c96 0x6447a853f0906)) (q (w 0xc6412f813b00ca 0x9c17988d31316 0x195c17b82d3046a 0x3bc005820b002e) (w 0x6600680090002 0x1ca00dc2f50dcd 0xfc200cc00d0032 0x26040da88ed12c6))) (q (q (w 0x400c801d8b82 0x58c00780848033 0x20c12586b70d66 0x1c039801b093a) (w 0x11e410580ef05a6 0x195c00c80ab08f6 0x3400480170c86 0x2400280010016)) (q (w 0x19040bd8014800f 0x6ba007c64d0d3a 0xc6412f8269136e 0x195c34986a705ee) (w 0x442888187001e 0x8d4041807300b6 0xbcc02e847505a6 0x4a001c0770006)))))) (q (q (w 0x2a6c127809302d2 0x225444c864d0c82 0x11d416982350106 0xea007c20b05e6) (w 0x1d4c06483fd057a 0xc125800f0c86 0xf9c002801d00e6 0x3bc005820b004e)) (q (w 0x1c02e80090002 0xe2018001801a 0x180010095 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h32 h44 h48 h50 h52 h58 h59 h61 h64 h91 h96 h100 h105 h107 h112 h114 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2073062 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1127 7),(R u48 (R u44 Z2234 44) 48),Z3413⟩,⟨(R u71 (R u70 Z344 70) 71),(R u32 (R u27 Z1380 27) 32),(R u57 Z2505 57),Z3762⟩,⟨(R Z631 u69 69),(R u32 Z1543 32),Z2782,Z3928⟩,⟨Z902,Z1883,(R u121 Z2943 121),Z4026⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u32 Z1181 32),(R Z2300 u61 61),Z3512⟩,⟨(R Z417 u105 105),(R (R Z1422 u91 91) u96 96),(R (R Z2616 u52 52) u59 59),Z3810⟩,⟨(R u7 Z688 7),(R (R u32 Z1613 32) u64 64),Z2815,Z3951⟩,⟨Z979,(R u70 Z1941 70),(R u126 (R (R Z3207 u122 122) u125 125) 126),(R Z4051 u100 100)⟩⟩,⟨⟨(R u6 Z257 6),(R u121 Z1249 121),Z2360,Z3572⟩,⟨Z468,Z1466,Z2691,Z3861⟩,⟨(R u48 (R u32 Z758 32) 48),(R u50 Z1699 50),Z2844,Z3977⟩,⟨Z1034,(R u71 Z1999 71),(R u126 Z3292 126),(R Z4102 u100 100)⟩⟩,⟨⟨(R u71 Z301 71),(R Z1317 u122 122),(R u107 Z2420 107),Z3625⟩,⟨(R Z578 u108 108),Z1512,Z2736,Z3902⟩,⟨(R u65 Z837 65),Z1784,(R Z2883 u64 64),Z4003⟩,⟨(R u70 Z1086 70),(R u57 Z2081 57),Z3339,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1144 71),(R u44 Z2238 44),Z3424⟩,⟨(R u1 Z373 1),(R u27 Z1384 27),(R u121 Z2531 121),Z3776⟩,⟨(R u6 Z647 6),Z1575,(R u126 Z2793 126),Z3932⟩,⟨(R u27 Z916 27),Z1890,Z3096,Z4031⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1202,Z2311,Z3521⟩,⟨Z433,(R Z1450 u61 61),Z2626,Z3828⟩,⟨(R u71 Z714 71),(R u1 Z1655 1),Z2820,Z3957⟩,⟨Z996,(R u70 Z1950 70),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4058⟩⟩,⟨⟨(R u70 Z273 70),(R u121 Z1261 121),(R u126 Z2365 126),Z3579⟩,⟨Z474,(R Z1477 u125 125),(R (R Z2699 u100 100) u114 114),Z3866⟩,⟨(R u1 Z798 1),(R u50 Z1710 50),Z2849,Z3981⟩,⟨Z1041,(R u71 Z2004 71),Z3317,(R Z4109 u100 100)⟩⟩,⟨⟨(R u71 Z309 71),(R Z1321 u122 122),(R u107 Z2425 107),Z3670⟩,⟨Z590,(R u126 Z1517 126),(R Z2748 u125 125),Z3906⟩,⟨(R u50 Z854 50),(R u44 Z1801 44),Z2890,Z4007⟩,⟨(R u70 Z1097 70),(R u44 Z2132 44),Z3373,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1153 71),(R u44 Z2243 44),Z3445⟩,⟨(R u1 Z383 1),Z1389,(R u50 Z2551 50),Z3784⟩,⟨(R u70 Z668 70),(R (R Z1583 u91 91) u96 96),Z2807,Z3938⟩,⟨Z937,(R Z1901 u69 69),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4037⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1216,(R Z2326 u125 125),Z3547⟩,⟨Z450,(R Z1454 u61 61),(R Z2641 u123 123),Z3833⟩,⟨(R u71 Z726 71),(R u65 Z1673 65),Z2834,Z3967⟩,⟨Z1003,(R u7 Z1965 7),(R (R Z3236 u59 59) u64 64),(R Z4078 u100 100)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1292 u58 58),Z2382,Z3596⟩,⟨(R u107 Z507 107),Z1481,Z2710,Z3881⟩,⟨(R u1 Z811 1),(R (R Z1743 u100 100) u114 114),Z2856,Z3987⟩,⟨(R Z1053 u69 69),(R u48 Z2025 48),Z3321,Z4117⟩⟩,⟨⟨(R u71 Z313 71),(R (R u27 Z1346 27) u59 59),(R (R u48 Z2459 48) u64 64),Z3696⟩,⟨(R Z602 u5 5),Z1534,Z2753,Z3912⟩,⟨Z866,(R u44 Z1814 44),Z2908,Z4013⟩,⟨(R u70 Z1103 70),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3380,Z4161⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1163,Z2289,Z3505⟩,⟨(R u65 Z402 65),Z1415,(R (R u50 Z2566 50) u58 58),Z3792⟩,⟨(R u70 Z677 70),(R (R u32 Z1609 32) u64 64),Z2811,Z3945⟩,⟨(R Z973 u52 52),(R u6 Z1924 6),(R u126 Z3200 126),Z4044⟩⟩,⟨⟨(R Z189 u100 100),(R u57 Z1226 57),(R u48 Z2330 48),Z3564⟩,⟨Z459,Z1459,(R Z2646 u123 123),Z3854⟩,⟨(R u71 Z732 71),(R u65 Z1685 65),Z2839,Z3971⟩,⟨Z1022,(R u71 Z1991 71),(R (R Z3259 u123 123) u125 125),Z4085⟩⟩,⟨⟨(R u7 Z287 7),Z1296,(R u48 Z2390 48),Z3616⟩,⟨Z556,Z1486,(R Z2726 u61 61),Z3885⟩,⟨(R u65 Z830 65),Z1747,Z2863,Z3993⟩,⟨(R u6 Z1063 6),(R (R Z2062 u100 100) u112 112),Z3328,Z4122⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u32 (R u27 Z1376 27) 32),(R u57 (R u50 Z2496 50) 57),Z3735⟩,⟨Z622,(R u32 Z1538 32),(R u50 Z2765 50),Z3918⟩,⟨(R Z896 u114 114),Z1866,(R u57 Z2926 57),Z4018⟩,⟨(R u7 Z1116 7),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3386,(R u7 Z1116 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1129 7),(R u48 (R u44 Z2235 44) 48),Z3415⟩,⟨(R u71 (R u70 Z345 70) 71),(R u32 (R u27 Z1381 27) 32),(R u121 Z2525 121),Z3763⟩,⟨Z633,(R u32 Z1544 32),Z2783,Z3929⟩,⟨(R u27 Z903 27),Z1884,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4027⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1186,(R Z2302 u61 61),Z3515⟩,⟨Z421,Z1428,(R (R Z2618 u52 52) u59 59),Z3823⟩,⟨(R u7 Z697 7),Z1640,Z2817,Z3952⟩,⟨Z981,(R u70 Z1946 70),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4052⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z1251 121),(R u126 Z2361 126),Z3574⟩,⟨Z469,Z1468,(R (R Z2694 u100 100) u114 114),Z3862⟩,⟨(R (R Z789 u96 96) u112 112),(R u50 Z1701 50),Z2845,Z3978⟩,⟨Z1035,(R u71 Z2000 71),Z3295,(R Z4104 u100 100)⟩⟩,⟨⟨(R u71 Z302 71),(R Z1318 u122 122),(R u107 Z2421 107),Z3632⟩,⟨(R Z579 u108 108),Z1513,Z2739,Z3903⟩,⟨Z840,(R u107 Z1786 107),(R (R Z2884 u52 52) u64 64),Z4004⟩,⟨(R u70 Z1089 70),(R u57 Z2083 57),Z3341,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u71 Z1148 71),(R u48 (R u44 Z2240 44) 48),Z3425⟩,⟨(R u1 Z376 1),(R u32 Z1386 32),(R u121 Z2532 121),Z3778⟩,⟨(R u6 Z650 6),Z1576,(R u126 Z2794 126),Z3933⟩,⟨Z921,Z1892,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4032⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1213 u96 96),Z2317,Z3522⟩,⟨Z437,(R Z1451 u61 61),Z2630,Z3829⟩,⟨(R u71 Z717 71),(R u1 Z1659 1),Z2821,Z3958⟩,⟨Z998,(R u70 Z1951 70),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4059⟩⟩,⟨⟨(R u70 Z275 70),(R Z1263 u91 91),(R u126 Z2372 126),Z3589⟩,⟨(R u27 Z477 27),(R Z1478 u125 125),Z2700,Z3868⟩,⟨(R u1 Z804 1),Z1715,Z2850,Z3982⟩,⟨Z1045,(R u48 Z2016 48),Z3318,(R Z4110 u100 100)⟩⟩,⟨⟨(R u71 Z310 71),(R u27 Z1339 27),(R u107 Z2427 107),Z3672⟩,⟨Z596,(R u126 Z1525 126),(R Z2750 u125 125),Z3907⟩,⟨Z856,Z1803,Z2897,Z4008⟩,⟨(R u70 Z1099 70),(R Z2142 u58 58),Z3375,Z4157⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1155 71),Z2276,Z3446⟩,⟨(R u1 Z386 1),Z1390,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3786⟩,⟨(R u70 Z670 70),(R (R Z1585 u91 91) u96 96),Z2808,Z3942⟩,⟨(R Z945 u91 91),(R Z1902 u69 69),(R (R Z3103 u108 108) u123 123),Z4039⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 (R u27 Z1220 27) 57),(R (R Z2327 u105 105) u125 125),Z3548⟩,⟨Z451,Z1455,(R Z2642 u123 123),Z3835⟩,⟨(R u71 Z727 71),(R u65 Z1676 65),Z2835,Z3968⟩,⟨Z1004,(R u7 Z1971 7),(R (R Z3237 u59 59) u61 61),Z4079⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1293 u58 58),(R u48 Z2384 48),Z3613⟩,⟨(R Z521 u91 91),(R u32 Z1482 32),(R Z2721 u61 61),Z3882⟩,⟨(R u65 Z824 65),(R Z1744 u114 114),Z2857,Z3988⟩,⟨(R Z1056 u69 69),(R u48 Z2028 48),Z3323,Z4118⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R u27 Z1347 27) u59 59),Z2488,Z3706⟩,⟨Z610,(R u32 (R u27 Z1535 27) 32),(R u50 Z2754 50),(R Z3915 u100 100)⟩,⟨Z882,Z1852,Z2909,Z4014⟩,⟨Z1105,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3382,Z4162⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u32 Z1168 32),Z2294,Z3508⟩,⟨(R u65 Z405 65),Z1416,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3801⟩,⟨(R u70 Z679 70),(R (R u32 Z1610 32) u64 64),Z2812,Z3946⟩,⟨(R Z975 u52 52),Z1926,(R u126 Z3204 126),Z4045⟩⟩,⟨⟨(R Z190 u100 100),(R u57 (R u27 Z1229 27) 57),(R u48 Z2331 48),Z3566⟩,⟨Z460,Z1460,Z2678,Z3858⟩,⟨Z739,(R Z1687 u105 105),Z2840,Z3972⟩,⟨(R Z1025 u5 5),(R u71 Z1993 71),(R (R Z3260 u123 123) u125 125),Z4086⟩⟩,⟨⟨(R u7 Z296 7),Z1298,(R u48 Z2392 48),Z3617⟩,⟨(R Z575 u108 108),Z1487,Z2729,Z3886⟩,⟨(R u65 Z832 65),Z1752,(R (R Z2880 u52 52) u64 64),Z3994⟩,⟨(R u6 Z1069 6),(R u57 Z2070 57),Z3331,Z4134⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u27 Z1377 27),(R u57 (R u50 Z2497 50) 57),Z3756⟩,⟨Z625,(R u32 (R u27 Z1539 27) 32),(R u50 Z2766 50),Z3921⟩,⟨(R Z897 u114 114),Z1869,(R u57 Z2927 57),(R Z4020 u100 100)⟩,⟨(R u7 Z1118 7),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3388,(R u7 Z1118 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1130 7),(R u48 (R u44 Z2236 44) 48),Z3417⟩,⟨Z368,(R u32 (R u27 Z1382 27) 32),(R u121 Z2528 121),Z3764⟩,⟨(R u6 Z635 6),(R u27 Z1547 27),(R u126 Z2787 126),Z3930⟩,⟨(R u27 Z907 27),Z1886,Z3052,Z4028⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1190,Z2304,Z3517⟩,⟨Z424,Z1436,Z2621,Z3826⟩,⟨(R u7 Z701 7),(R u1 Z1647 1),Z2818,(R Z3955 u100 100)⟩,⟨Z987,(R u70 Z1947 70),Z3211,Z4054⟩⟩,⟨⟨(R u70 Z271 70),(R u121 Z1252 121),Z2362,Z3575⟩,⟨Z472,Z1471,(R (R Z2696 u100 100) u114 114),Z3863⟩,⟨Z792,(R u50 Z1705 50),Z2846,Z3979⟩,⟨Z1037,(R u71 Z2002 71),(R u126 Z3301 126),(R Z4107 u100 100)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1319 u122 122),Z2422,Z3641⟩,⟨Z580,(R u126 Z1514 126),Z2745,Z3904⟩,⟨Z845,(R u107 Z1789 107),(R (R Z2885 u52 52) u64 64),Z4005⟩,⟨(R u70 Z1091 70),(R Z2086 u43 43),Z3353,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1150 71),(R u48 (R u44 Z2241 44) 48),Z3441⟩,⟨(R u1 Z377 1),(R u32 Z1387 32),(R Z2537 u114 114),Z3780⟩,⟨(R u70 Z664 70),(R (R Z1581 u91 91) u96 96),(R Z2802 u114 114),Z3934⟩,⟨Z925,Z1895,(R (R Z3100 u122 122) u123 123),Z4034⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1214 u96 96),(R (R Z2323 u105 105) u125 125),Z3524⟩,⟨Z440,(R Z1452 u61 61),Z2632,Z3830⟩,⟨(R u71 Z721 71),Z1661,Z2823,Z3961⟩,⟨Z1000,Z1952,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4060⟩⟩,⟨⟨(R u70 Z277 70),Z1269,(R u126 Z2374 126),Z3591⟩,⟨(R Z496 u43 43),(R Z1479 u125 125),Z2703,Z3875⟩,⟨(R u1 Z808 1),Z1724,Z2853,Z3983⟩,⟨Z1048,(R u48 Z2019 48),Z3319,(R Z4112 u100 100)⟩⟩,⟨⟨(R u71 Z311 71),(R (R u27 Z1344 27) u59 59),(R Z2432 u112 112),Z3675⟩,⟨Z599,(R u126 Z1526 126),(R Z2751 u125 125),Z3908⟩,⟨(R u50 Z860 50),(R u44 Z1804 44),Z2903,Z4009⟩,⟨(R u70 Z1100 70),Z2161,Z3376,Z4158⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1156 71),Z2283,Z3467⟩,⟨(R u65 Z396 65),(R u32 Z1392 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3787⟩,⟨(R u70 Z674 70),(R u32 Z1589 32),Z2809,Z3943⟩,⟨(R Z950 u91 91),Z1905,(R u126 Z3198 126),Z4042⟩⟩,⟨⟨Z161,(R u57 Z1223 57),(R (R Z2328 u105 105) u125 125),Z3550⟩,⟨Z454,Z1456,(R Z2644 u123 123),Z3837⟩,⟨(R u71 Z729 71),(R u65 Z1679 65),Z2836,Z3969⟩,⟨Z1013,(R u7 Z1978 7),Z3247,Z4081⟩⟩,⟨⟨(R u7 Z285 7),(R Z1294 u58 58),(R u48 Z2385 48),Z3614⟩,⟨Z527,(R u32 Z1483 32),(R Z2722 u61 61),Z3883⟩,⟨(R u65 Z826 65),(R (R Z1745 u100 100) u114 114),Z2858,(R Z3991 u100 100)⟩,⟨Z1057,Z2034,Z3325,Z4119⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R u27 Z1348 27) u59 59),(R u57 (R u50 Z2490 50) 57),Z3710⟩,⟨Z612,(R u32 Z1536 32),(R u50 Z2759 50),(R Z3916 u100 100)⟩,⟨(R Z894 u114 114),Z1853,Z2910,Z4015⟩,⟨Z1110,(R (R Z2168 u105 105) u122 122),Z3384,Z4164⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u32 Z1172 32),(R Z2297 u61 61),Z3509⟩,⟨(R u65 Z408 65),Z1417,Z2594,Z3803⟩,⟨Z682,(R (R u32 Z1611 32) u64 64),Z2813,Z3947⟩,⟨(R Z976 u52 52),(R u70 Z1938 70),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4047⟩⟩,⟨⟨(R u6 Z255 6),(R u57 (R u27 Z1231 27) 57),(R u48 Z2333 48),Z3568⟩,⟨Z463,Z1462,Z2680,Z3859⟩,⟨(R u48 (R u32 Z749 32) 48),Z1693,Z2841,Z3973⟩,⟨(R Z1027 u5 5),(R u71 Z1994 71),(R (R Z3263 u123 123) u125 125),Z4087⟩⟩,⟨⟨(R u7 Z297 7),Z1307,Z2398,Z3619⟩,⟨(R Z576 u108 108),(R u32 Z1492 32),Z2730,Z3898⟩,⟨(R u65 Z834 65),(R Z1768 u43 43),(R (R Z2881 u52 52) u64 64),Z3997⟩,⟨(R u6 Z1073 6),(R u57 Z2072 57),Z3333,Z4135⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u27 Z1378 27),(R u57 Z2499 57),Z3758⟩,⟨(R Z627 u69 69),(R u32 (R u27 Z1540 27) 32),(R Z2777 u62 62),Z3922⟩,⟨Z898,(R Z1874 u5 5),(R u57 Z2928 57),Z4021⟩,⟨(R u7 Z1122 7),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3390,(R u7 Z1122 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u71 Z1139 71),(R u44 Z2237 44),Z3418⟩,⟨(R u1 Z370 1),(R u27 Z1383 27),(R u121 Z2529 121),Z3775⟩,⟨(R u6 Z638 6),(R u27 Z1553 27),(R u126 Z2788 126),Z3931⟩,⟨(R u27 Z913 27),Z1889,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4029⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1196,Z2306,Z3519⟩,⟨Z431,Z1445,Z2623,Z3827⟩,⟨Z709,(R u1 Z1653 1),Z2819,(R Z3956 u100 100)⟩,⟨Z993,(R u70 Z1949 70),Z3231,Z4057⟩⟩,⟨⟨(R u70 Z272 70),(R u121 Z1260 121),(R u126 Z2363 126),Z3577⟩,⟨Z473,(R Z1476 u125 125),(R (R Z2697 u100 100) u114 114),Z3864⟩,⟨(R u1 Z795 1),(R u50 Z1707 50),Z2847,Z3980⟩,⟨Z1039,(R u71 Z2003 71),(R (R Z3315 u96 96) u112 112),(R Z4108 u100 100)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1320 u122 122),Z2424,Z3651⟩,⟨Z584,(R u126 Z1516 126),(R Z2747 u125 125),Z3905⟩,⟨Z847,(R Z1795 u100 100),Z2886,Z4006⟩,⟨(R u70 Z1093 70),Z2117,Z3372,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1152 71),(R u48 (R u44 Z2242 44) 48),Z3443⟩,⟨(R u1 Z379 1),(R u32 Z1388 32),(R u50 Z2548 50),Z3783⟩,⟨(R u70 Z667 70),(R (R Z1582 u91 91) u96 96),Z2806,Z3937⟩,⟨Z931,(R Z1900 u69 69),(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z4036 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1215 u96 96),(R (R Z2325 u105 105) u125 125),Z3525⟩,⟨Z443,(R Z1453 u61 61),Z2636,Z3832⟩,⟨(R u71 Z723 71),(R u65 Z1670 65),Z2833,Z3962⟩,⟨Z1002,(R u7 Z1962 7),(R (R Z3235 u61 61) u64 64),Z4062⟩⟩,⟨⟨(R u70 Z278 70),(R Z1291 u58 58),(R Z2377 u112 112),Z3593⟩,⟨(R u107 Z504 107),(R Z1480 u125 125),Z2704,Z3880⟩,⟨(R u1 Z809 1),(R (R Z1742 u100 100) u114 114),Z2854,Z3984⟩,⟨(R Z1051 u69 69),(R u48 Z2022 48),Z3320,Z4114⟩⟩,⟨⟨(R u71 Z312 71),(R (R u27 Z1345 27) u59 59),(R u48 (R u44 Z2442 44) 48),Z3690⟩,⟨(R Z601 u5 5),(R Z1528 u96 96),(R Z2752 u125 125),Z3911⟩,⟨(R u50 Z863 50),(R u44 Z1810 44),Z2907,Z4010⟩,⟨(R u70 Z1102 70),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3378,Z4159⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1158,Z2285,Z3488⟩,⟨(R u65 Z399 65),(R u32 Z1393 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3789⟩,⟨(R u70 Z676 70),(R u32 Z1592 32),Z2810,Z3944⟩,⟨Z951,(R u6 Z1912 6),(R u126 Z3199 126),Z4043⟩⟩,⟨⟨Z163,(R u57 Z1225 57),Z2329,Z3563⟩,⟨Z457,Z1457,(R Z2645 u123 123),Z3839⟩,⟨(R u71 Z730 71),(R u65 Z1682 65),Z2837,Z3970⟩,⟨Z1019,(R u71 Z1988 71),(R (R Z3258 u123 123) u125 125),Z4084⟩⟩,⟨⟨(R u7 Z286 7),(R Z1295 u58 58),(R u48 Z2386 48),Z3615⟩,⟨Z528,(R u32 Z1484 32),(R Z2725 u61 61),Z3884⟩,⟨(R u65 Z828 65),Z1746,Z2859,(R Z3992 u100 100)⟩,⟨(R u6 Z1060 6),(R (R Z2059 u100 100) u112 112),Z3327,Z4120⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1375,(R u57 (R u50 Z2493 50) 57),Z3733⟩,⟨Z616,(R u32 Z1537 32),(R u50 Z2760 50),Z3917⟩,⟨(R Z895 u114 114),Z1860,Z2911,Z4016⟩,⟨(R u7 Z1113 7),(R u107 Z2214 107),Z3385,Z4166⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u32 Z1178 32),(R Z2299 u61 61),Z3510⟩,⟨(R u65 Z411 65),Z1421,(R (R Z2615 u52 52) u59 59),Z3806⟩,⟨Z686,(R (R u32 Z1612 32) u64 64),Z2814,Z3948⟩,⟨(R Z977 u52 52),(R u70 Z1940 70),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4049⟩⟩,⟨⟨(R u6 Z256 6),(R u57 Z1234 57),(R u48 Z2340 48),Z3570⟩,⟨Z466,Z1465,Z2682,Z3860⟩,⟨(R u48 (R u32 Z755 32) 48),(R u50 Z1696 50),Z2843,Z3974⟩,⟨Z1032,(R u71 Z1997 71),(R u126 Z3291 126),Z4089⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1312,(R u107 Z2419 107),Z3620⟩,⟨(R Z577 u108 108),(R u32 Z1493 32),Z2733,Z3900⟩,⟨(R u65 Z835 65),(R u107 Z1783 107),(R Z2882 u52 52),Z3998⟩,⟨(R u6 Z1074 6),(R u57 Z2074 57),Z3335,Z4136⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u27 Z1379 27),(R u57 Z2502 57),Z3761⟩,⟨(R Z628 u69 69),(R u32 (R u27 Z1541 27) 32),(R u126 Z2781 126),Z3927⟩,⟨(R u27 Z900 27),(R Z1875 u5 5),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4023⟩,⟨(R u7 Z1126 7),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3412,(R u7 Z1126 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
