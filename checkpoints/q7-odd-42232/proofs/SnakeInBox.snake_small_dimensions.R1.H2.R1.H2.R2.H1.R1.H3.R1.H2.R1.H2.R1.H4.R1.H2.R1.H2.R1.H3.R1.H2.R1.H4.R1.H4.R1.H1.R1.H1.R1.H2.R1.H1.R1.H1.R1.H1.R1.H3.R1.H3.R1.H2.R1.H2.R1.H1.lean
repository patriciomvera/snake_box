import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2284685 : Store4 := (node (node (node (node (node (lf 548883) (lf 103916332482716) (lf 61030076833871) (lf 548883)) (node (lf 32437539397651) (lf 126457260597442) (lf 3293453) (lf 32437539397651)) (node (lf 56628540203047) (lf 14966972615) (lf 139654083887216) (lf 56628540203047)) (node (lf 4228243495) (lf 6308986960) (lf 4228243495) (lf 4228243495))) (node (node (lf 1433759) (lf 17114325167) (lf 131407411994831) (lf 1433759)) (node (lf 4093878293) (lf 8560262138234951729288) (lf 3309873) (lf 4093878293)) (node (lf 252224121671548936) (lf 745555) (lf 252224121671548936) (lf 252224121671548936)) (node (lf 11879702697) (lf 60480052543526) (lf 11879702697) (lf 11879702697))) (node (node (lf 1946329107) (lf 17248493745) (lf 9445818464107210014896) (lf 1946329107)) (node (lf 6375858207) (lf 5167996997) (lf 3318163) (lf 6375858207)) (node (lf 129204361732267) (lf 423388948615282762) (lf 129204361732267) (lf 129204361732267)) (node (lf 279253966913945638) (lf 495455339820105802) (lf 279253966913945638) (lf 279253966913945638))) (node (node (lf 100615985488019) (lf 13490495683) (lf 1153061708313116862) (lf 100615985488019)) (node (lf 11476983971) (lf 5436465227) (lf 128655075131446) (lf 11476983971)) (node (lf 4094009381) (lf 1826911) (lf 4094009381) (lf 4094009381)) (node (lf 101717040758936) (lf 132507057873101) (lf 101717040758936) (lf 101717040758936)))) (node (node (node (lf 1597603) (lf 69823216705583) (lf 69826438291503) (lf 1597603)) (node (lf 102814874558611) (lf 128106595147973) (lf 3244303) (lf 102814874558611)) (node (lf 100617059377319) (lf 1712209) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040468655) (lf 876643) (lf 16040468655) (lf 16040468655))) (node (node (lf 1204243) (lf 140200551866551) (lf 140203773452495) (lf 1204243)) (node (lf 10537361557) (lf 12175256455500821782594) (lf 3350935) (lf 10537361557)) (node (lf 128104447402121) (lf 1777861) (lf 128104447402121) (lf 128104447402121)) (node (lf 16174686381) (lf 127558852591782) (lf 16174686381) (lf 16174686381))) (node (node (lf 10537312403) (lf 1153025970829394080) (lf 811091) (lf 10537312403)) (node (lf 10671579287) (lf 7315497029) (lf 3252619) (lf 10671579287)) (node (lf 102816082649251) (lf 121510733373595) (lf 102816082649251) (lf 102816082649251)) (node (lf 104465954168982) (lf 130857723322570) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 1253401) (lf 1630279) (lf 17249059056) (lf 1253401)) (node (lf 3020234789) (lf 6375989323) (lf 128655343566906) (lf 3020234789)) (node (lf 12684992683) (lf 778271) (lf 12684992683) (lf 12684992683)) (node (lf 105015911211163) (lf 130307833036972) (lf 105015911211163) (lf 105015911211163)))) (node (node (node (lf 11275534473) (lf 11732412989545260630046) (lf 132507192090831) (lf 11275534473)) (node (lf 120407194820755) (lf 114912455614601) (lf 3162391) (lf 120407194820755)) (node (lf 127005338427555) (lf 7583965257) (lf 127005338427555) (lf 127005338427555)) (node (lf 12819226791) (lf 7315677221) (lf 12819226791) (lf 12819226791))) (node (node (lf 5570224147) (lf 140200551833759) (lf 1974385) (lf 5570224147)) (node (lf 14832607389) (lf 129206375243971) (lf 3162439) (lf 14832607389)) (node (lf 8560118009301034123428) (lf 120960776175764) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 417827) (lf 132506789404841) (lf 417827) (lf 417827))) (node (node (lf 2080579607) (lf 5570601027) (lf 8523726942) (lf 2080579607)) (node (lf 14966579351) (lf 14832738507) (lf 1245208) (lf 14966579351)) (node (lf 837765199746654370) (lf 120960977551514) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1515577) (lf 130857655943338) (lf 1515577) (lf 1515577))) (node (node (lf 252219172996694036) (lf 6912794691) (lf 3219847) (lf 252219172996694036)) (node (lf 95119098552483) (lf 7449862223) (lf 1638472) (lf 95119098552483)) (node (lf 12684992677) (lf 8523604059) (lf 12684992677) (lf 12684992677)) (node (lf 103366643761306) (lf 69826572574827) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 1679517) (lf 17114325179) (lf 132507192058031) (lf 1679517)) (node (lf 981871590655615122) (lf 128106595131529) (lf 3211553) (lf 981871590655615122)) (node (lf 1035923583082487970) (lf 114912791199944) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 62125695688745) (lf 7248314404) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 10403111059) (lf 17248542897) (lf 62129655382064) (lf 10403111059)) (node (lf 4228128799) (lf 129207314800843) (lf 3244363) (lf 4228128799)) (node (lf 8560118009301034107016) (lf 6308806678) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 32989107339284) (lf 131957033582760) (lf 32989107339284) (lf 32989107339284))) (node (node (lf 3691241495) (lf 13624729795) (lf 140203773386943) (lf 3691241495)) (node (lf 10805813401) (lf 14832738501) (lf 131952670539816) (lf 10805813401)) (node (lf 1417261) (lf 6241869853) (lf 1417261) (lf 1417261)) (node (lf 12416639145) (lf 7315742765) (lf 12416639145) (lf 12416639145))) (node (node (lf 7969822186296669536392) (lf 127007083520195) (lf 3178765) (lf 7969822186296669536392)) (node (lf 1368103) (lf 16040730831) (lf 131957099724906) (lf 1368103)) (node (lf 1433647) (lf 140202699612367) (lf 1433647) (lf 1433647)) (node (lf 4094124061) (lf 62129856897071) (lf 4094124061) (lf 4094124061))))) (node (node (node (node (lf 141841429446674) (lf 1564735) (lf 69826438324303) (lf 141841429446674)) (node (lf 10404224882845128286226) (lf 126457663250626) (lf 3326221) (lf 10404224882845128286226)) (node (lf 96218610196643) (lf 16040714439) (lf 2080894) (lf 96218610196643)) (node (lf 7449468967) (lf 6308986912) (lf 7449468967) (lf 7449468967))) (node (node (lf 1695903) (lf 17114325151) (lf 131407411994799) (lf 1695903)) (node (lf 6241361941) (lf 8560262142083443769480) (lf 3277117) (lf 6241361941)) (node (lf 101716168335525) (lf 680003) (lf 101716168335525) (lf 101716168335525)) (node (lf 132503030849705) (lf 56631426072614) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 1946361877) (lf 855787295642878112) (lf 8892402629997261095088) (lf 1946361877)) (node (lf 10805829787) (lf 5436448837) (lf 3342701) (lf 10805829787)) (node (lf 102815948431523) (lf 423388398255423514) (lf 102815948431523) (lf 102815948431523)) (node (lf 279253966913945622) (lf 495455339820105770) (lf 279253966913945622) (lf 279253966913945622))) (node (node (lf 86871620378770) (lf 13758931139) (lf 1153061708313116862) (lf 86871620378770)) (node (lf 93469629776035) (lf 5436465223) (lf 131953610063926) (lf 93469629776035)) (node (lf 7315365933) (lf 778331) (lf 7315365933) (lf 7315365933)) (node (lf 279256166205636634) (lf 132507057873069) (lf 279256166205636634) (lf 279256166205636634)))) (node (node (node (lf 13020446866) (lf 69823216705567) (lf 110620845065368920025317422) (lf 13020446866)) (node (lf 120407060603027) (lf 110514274869385) (lf 3260687) (lf 120407060603027)) (node (lf 127005338443943) (lf 7583965263) (lf 127005338443943) (lf 127005338443943)) (node (lf 11745452199) (lf 811075) (lf 11745452199) (lf 11745452199))) (node (node (lf 1543675923) (lf 140200551866543) (lf 140203773452463) (lf 1543675923)) (node (lf 12684861595) (lf 120410416455883) (lf 3178821) (lf 12684861595)) (node (lf 128104447385737) (lf 1777813) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174686377) (lf 1071984270166769830) (lf 16174686377) (lf 16174686377))) (node (node (lf 10537345173) (lf 1153025970560958624) (lf 811059) (lf 10537345173)) (node (lf 12819095707) (lf 7315628109) (lf 3187075) (lf 12819095707)) (node (lf 129204361715875) (lf 122610245001371) (lf 129204361715875) (lf 129204361715875)) (node (lf 101167352037526) (lf 130857723322538) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 18143619768341) (lf 4899528771) (lf 3162371) (lf 18143619768341)) (node (lf 3020234789) (lf 7449731147) (lf 131953878499386) (lf 3020234789)) (node (lf 15906218155) (lf 8523604047) (lf 15906218155) (lf 15906218155)) (node (lf 104466222637226) (lf 131957301805228) (lf 104466222637226) (lf 104466222637226)))) (node (node (node (lf 630829) (lf 12819325111) (lf 132507192090799) (lf 630829)) (node (lf 120409073901723) (lf 128107668906183) (lf 3227927) (lf 120409073901723)) (node (lf 127005875298467) (lf 114912858317001) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040452263) (lf 7248560196) (lf 16040452263) (lf 16040452263))) (node (node (lf 3025491222364862709779) (lf 9371806279240076607646) (lf 62129789829200) (lf 3025491222364862709779)) (node (lf 8117414157133615939732) (lf 129207314784459) (lf 3227975) (lf 8117414157133615939732)) (node (lf 8560081976655523119240) (lf 5570617367) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 417811) (lf 128108608430249) (lf 417811) (lf 417811))) (node (node (lf 3691192343) (lf 5033746499) (lf 8523726910) (lf 3691192343)) (node (lf 14966841503) (lf 15906480331) (lf 100066832859176) (lf 14966841503)) (node (lf 1053937981860438178) (lf 122060489179290) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 466999) (lf 1941613) (lf 466999) (lf 466999))) (node (node (lf 101715094462613) (lf 6912860231) (lf 3227907) (lf 101715094462613)) (node (lf 11275640994) (lf 14027448523) (lf 1785946) (lf 11275640994)) (node (lf 15906218149) (lf 69825364451407) (lf 15906218149) (lf 15906218149)) (node (lf 104466155389082) (lf 62129856929839) (lf 104466155389082) (lf 104466155389082)))) (node (node (node (lf 1679533) (lf 12819292335) (lf 140203907735759) (lf 1679533)) (node (lf 6241361947) (lf 8560262142083443769540) (lf 3277089) (lf 6241361947)) (node (lf 1035927981531652258) (lf 131955422773452) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1369121227842879528) (lf 1892455) (lf 1369121227842879528) (lf 1369121227842879528))) (node (node (lf 84672462880915) (lf 17248542881) (lf 141303419363561) (lf 84672462880915)) (node (lf 6375612447) (lf 129207314768067) (lf 3178845) (lf 6375612447)) (node (lf 1400875) (lf 14564270233) (lf 1400875) (lf 1400875)) (node (lf 30789681315860) (lf 128108541313192) (lf 30789681315860) (lf 30789681315860))) (node (node (lf 10256632915856673923090) (lf 111063963566275) (lf 140754603065566) (lf 10256632915856673923090)) (node (lf 88521290514584) (lf 15906611405) (lf 1376296) (lf 88521290514584)) (node (lf 3288703013) (lf 1567303803656044572) (lf 3288703013) (lf 3288703013)) (node (lf 12416639129) (lf 7584194637) (lf 12416639129) (lf 12416639129))) (node (node (lf 7969822190145161576584) (lf 127007486189767) (lf 3195149) (lf 7969822190145161576584)) (node (lf 56628003282983) (lf 13893198023) (lf 1917034) (lf 56628003282983)) (node (lf 3288719399) (lf 140202699612319) (lf 3288719399) (lf 3288719399)) (node (lf 1423171021246398492) (lf 69826572574799) (lf 1423171021246398492) (lf 1423171021246398492))))) (node (node (node (node (lf 1335443) (lf 34638576148511) (lf 69826438324271) (lf 1335443)) (node (lf 102815008792731) (lf 1646665) (lf 3162383) (lf 102815008792731)) (node (lf 100616656707747) (lf 16040845519) (lf 100616656707747) (lf 100616656707747)) (node (lf 7449600047) (lf 6308888608) (lf 7449600047) (lf 7449600047))) (node (node (lf 1695919) (lf 105015911309487) (lf 140203773485263) (lf 1695919)) (node (lf 6241624093) (lf 8560262142083443753096) (lf 3309885) (lf 6241624093)) (node (lf 128104447402149) (lf 679955) (lf 128104447402149) (lf 128104447402149)) (node (lf 16174686383) (lf 130857454854342) (lf 16174686383) (lf 16174686383))) (node (node (lf 86321931657363) (lf 1153025970829459632) (lf 9445818464107209818288) (lf 86321931657363)) (node (lf 12819112095) (lf 6241787981) (lf 3285391) (lf 12819112095)) (node (lf 129204227498147) (lf 122610379350219) (lf 129204227498147) (lf 129204227498147)) (node (lf 252231819058266134) (lf 131407546245323) (lf 252231819058266134) (lf 252231819058266134))) (node (node (lf 100066162573463) (lf 13758963909) (lf 140203706269886) (lf 100066162573463)) (node (lf 1351717) (lf 6376005711) (lf 1490998) (lf 1351717)) (node (lf 11879686315) (lf 8523604059) (lf 11879686315) (lf 11879686315)) (node (lf 105016045559963) (lf 131957302051020) (lf 105016045559963) (lf 105016045559963)))) (node (node (node (lf 40134926082057) (lf 69823216672815) (lf 132507192090855) (lf 40134926082057)) (node (lf 120409073885339) (lf 119311039013063) (lf 3293455) (lf 120409073885339)) (node (lf 127005875314855) (lf 5436448841) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819226795) (lf 811043) (lf 12819226795) (lf 12819226795))) (node (node (lf 5570207763) (lf 140200551866527) (lf 8855513644349823500462) (lf 5570207763)) (node (lf 14832345243) (lf 129206509478091) (lf 3227973) (lf 14832345243)) (node (lf 128105521225897) (lf 1810629) (lf 128105521225897) (lf 128105521225897)) (node (lf 450611) (lf 130857387475110) (lf 450611) (lf 450611))) (node (node (lf 85772108734610) (lf 4765294659) (lf 679987) (lf 85772108734610)) (node (lf 14966579355) (lf 14027432139) (lf 3219847) (lf 14966579355)) (node (lf 129205167055019) (lf 122060556427466) (lf 129205167055019) (lf 129205167055019)) (node (lf 855785096552431766) (lf 1071986469458493610) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 18143619768329) (lf 5302198343) (lf 3187075) (lf 18143619768329)) (node (lf 335909) (lf 6375989319) (lf 1523770) (lf 335909)) (node (lf 11879686309) (lf 8523603999) (lf 11879686309) (lf 11879686309)) (node (lf 104466222637210) (lf 1957999) (lf 104466222637210) (lf 104466222637210)))) (node (node (node (lf 147339658756124) (lf 12819325103) (lf 140203907735783) (lf 147339658756124)) (node (lf 120409073868947) (lf 128107132035269) (lf 3195163) (lf 120409073868947)) (node (lf 127005875364007) (lf 132505178595529) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040583343) (lf 7248560164) (lf 16040583343) (lf 16040583343))) (node (node (lf 10134659219) (lf 17248542909) (lf 62129789829168) (lf 10134659219)) (node (lf 1302559) (lf 120410416439491) (lf 3162443) (lf 1302559)) (node (lf 8560118005452542083208) (lf 6308905030) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 3959873587) (lf 132506789159081) (lf 3959873587) (lf 3959873587))) (node (node (lf 2080563219) (lf 13356277955) (lf 8523595838) (lf 2080563219)) (node (lf 1297054836638056472) (lf 14027432133) (lf 102265856147496) (lf 1297054836638056472)) (node (lf 1053944578930204834) (lf 1810525) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 466985) (lf 7584194667) (lf 466985) (lf 466985))) (node (node (lf 6789122479188201341064) (lf 12027736546106405347394) (lf 3326211) (lf 6789122479188201341064)) (node (lf 11544076450) (lf 14027448519) (lf 128658296356966) (lf 11544076450)) (node (lf 15906349229) (lf 8523604047) (lf 15906349229) (lf 15906349229)) (node (lf 1548349) (lf 69826572574823) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13691617436) (lf 12819292319) (lf 140203907735727) (lf 13691617436)) (node (lf 2214830101) (lf 7969930299079227113608) (lf 3178801) (lf 2214830101)) (node (lf 1384489) (lf 131955422773448) (lf 1384489) (lf 1384489)) (node (lf 1369155862660481064) (lf 61029808365639) (lf 1369155862660481064) (lf 1369155862660481064))) (node (node (lf 1220629) (lf 17248526521) (lf 141303419314385) (lf 1220629)) (node (lf 4228112411) (lf 1053955576194228418) (lf 3277149) (lf 4228112411)) (node (lf 58827831861283) (lf 14564262040) (lf 58827831861283) (lf 58827831861283)) (node (lf 32989107224596) (lf 131957033337000) (lf 32989107224596) (lf 32989107224596))) (node (node (lf 100615582834835) (lf 1613893) (lf 140754603065534) (lf 100615582834835)) (node (lf 11208532131) (lf 8707854109071898132676) (lf 102266795671606) (lf 11208532131)) (node (lf 4094042157) (lf 14832853197) (lf 4094042157) (lf 4094042157)) (node (lf 101717107875993) (lf 7584194605) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 7969822190145161560200) (lf 127007486173379) (lf 3244301) (lf 7969822190145161560200)) (node (lf 56628540153895) (lf 14966972619) (lf 139653681234026) (lf 56628540153895)) (node (lf 4228259887) (lf 122610177917086) (lf 4228259887) (lf 4228259887)) (node (lf 12685107373) (lf 69826572574767) (lf 12685107373) (lf 12685107373))))) (node (node (node (node (lf 1597587) (lf 69823216705591) (lf 69826438291535) (lf 1597587)) (node (lf 120407194837147) (lf 43985364631560) (lf 3211535) (lf 120407194837147)) (node (lf 127004935774371) (lf 8781650092566125297862) (lf 127004935774371) (lf 127004935774371)) (node (lf 11879702699) (lf 843875) (lf 11879702699) (lf 11879702699))) (node (node (lf 13825851550) (lf 105015911309471) (lf 140203773485231) (lf 13825851550)) (node (lf 10805813403) (lf 1663051) (lf 3277119) (lf 10805813403)) (node (lf 128105521160359) (lf 1810649) (lf 128105521160359) (lf 128105521160359)) (node (lf 11879686313) (lf 130857454854310) (lf 11879686313) (lf 11879686313))) (node (node (lf 10268876947) (lf 1153025970829459616) (lf 9445818464106941382832) (lf 10268876947)) (node (lf 14966595743) (lf 6241755205) (lf 3309935) (lf 14966595743)) (node (lf 129205167038635) (lf 122610379350171) (lf 129205167038635) (lf 129205167038635)) (node (lf 104465954168998) (lf 131407411765419) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 100066162565266) (lf 112163609419970) (lf 17249067249) (lf 100066162565266)) (node (lf 303139) (lf 7449747535) (lf 126456320278586) (lf 303139)) (node (lf 11611234469) (lf 1040479) (lf 11611234469) (lf 11611234469)) (node (lf 103916399583387) (lf 131957302050988) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 110512261243017) (lf 69823216672799) (lf 140203907735787) (lf 110512261243017)) (node (lf 102815008776339) (lf 128107132035271) (lf 3326223) (lf 102815008776339)) (node (lf 100617059360931) (lf 7583965261) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040452267) (lf 7181492323) (lf 16040452267) (lf 16040452267))) (node (node (lf 1812127763) (lf 140200551833775) (lf 9372026984762097385646) (lf 1812127763)) (node (lf 12684894365) (lf 120410282221763) (lf 3342661) (lf 12684894365)) (node (lf 6789194545579406164104) (lf 1613973) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 483379) (lf 132506789404873) (lf 483379) (lf 483379))) (node (node (lf 1237015) (lf 5033730115) (lf 6577340466) (lf 1237015)) (node (lf 12819095703) (lf 13758980293) (lf 100065759117336) (lf 12819095703)) (node (lf 129205167022243) (lf 122060556427418) (lf 129205167022243) (lf 129205167022243)) (node (lf 104465886920854) (lf 129758144315562) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 18143619751945) (lf 6912811079) (lf 3195139) (lf 18143619751945)) (node (lf 368677) (lf 7449731143) (lf 128656283091016) (lf 368677)) (node (lf 15906250925) (lf 6376087631) (lf 15906250925) (lf 15906250925)) (node (lf 855787295844155546) (lf 62129856929895) (lf 855787295844155546) (lf 855787295844155546)))) (node (node (node (lf 1417373) (lf 12819325087) (lf 132507192058063) (lf 1417373)) (node (lf 837756402579759250) (lf 128107668906181) (lf 3178785) (lf 837756402579759250)) (node (lf 819750800968704162) (lf 132505178579145) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 8781505959783715651750) (lf 6577225764) (lf 8781505959783715651750) (lf 8781505959783715651750))) (node (node (lf 10403094675) (lf 17248542905) (lf 62129789599792) (lf 10403094675)) (node (lf 2214846487) (lf 129206509461699) (lf 3195211) (lf 2214846487)) (node (lf 8560118009301034123400) (lf 6308904982) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 32989107339300) (lf 131957033582792) (lf 32989107339300) (lf 32989107339300))) (node (node (lf 3691175955) (lf 13624713411) (lf 141304358887647) (lf 3691175955)) (node (lf 10805829785) (lf 15906513101) (lf 128654135607336) (lf 10805829785)) (node (lf 1053944579064422562) (lf 6241869901) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 466969) (lf 7315742797) (lf 466969) (lf 466969))) (node (node (lf 7969822190145161576596) (lf 113812943986883) (lf 3350935) (lf 7969822190145161576596)) (node (lf 11544101029) (lf 14966989007) (lf 1884262) (lf 11544101029)) (node (lf 8707709976289488486564) (lf 8523603999) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 4094124077) (lf 62129856897103) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 148439304618014) (lf 17114325175) (lf 140203773485287) (lf 148439304618014)) (node (lf 6241394717) (lf 8560226109437932765320) (lf 3211569) (lf 6241394717)) (node (lf 252227970163589156) (lf 131955422757064) (lf 252227970163589156) (lf 252227970163589156)) (node (lf 97318524526761) (lf 60480052543558) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 1677893651) (lf 17248526497) (lf 141303419314353) (lf 1677893651)) (node (lf 4228112407) (lf 1679437) (lf 3342685) (lf 4228112407)) (node (lf 102816082665643) (lf 1794139) (lf 102816082665643) (lf 102816082665643)) (node (lf 1499191) (lf 61030211084363) (lf 1499191) (lf 1499191))) (node (node (lf 100615985504407) (lf 1459208065542299714) (lf 140754602934462) (lf 100615985504407)) (node (lf 11476967587) (lf 1695823) (lf 126456051843126) (lf 11476967587)) (node (lf 7315267629) (lf 14832853149) (lf 7315267629) (lf 7315267629)) (node (lf 12416524441) (lf 13429734148749316948012) (lf 12416524441) (lf 12416524441))) (node (node (lf 1269787) (lf 113263121064130) (lf 3260685) (lf 1269787)) (node (lf 56628540137507) (lf 16040714443) (lf 1966192) (lf 56628540137507)) (node (lf 4228243499) (lf 139652943691934) (lf 4228243499) (lf 4228243499)) (node (lf 12685107357) (lf 69826438324327) (lf 12685107357) (lf 12685107357))))))
set_option maxRecDepth 65536 in
private def p2284685 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea282c1dd00f5 0x121c00f4507807a 0x11bc26684868a13 0x404285c003003e) (w 0xad412d40ff81fe 0xd3213bc2770a1b 0x144615c850f86f2 0x11e2289c26f073d)) (q (w 0xc00a846b0996 0x11ae23580028a2b 0x54238c47108f5 0x72243c48708f7) (w 0xf2c1e8817505a6 0x146604a834e8a2f 0x16602c805701fd 0x9a169c2d306a1))) (q (q (w 0x10341e8451b832a 0xe241ea83c28a3b 0x10ac18180268a3f 0x146e181851a8a43) (w 0x12d625a84cb0955 0xcd2291c3870729 0xdbe190836f04e6 0x12ce24484c90965)) (q (w 0xe5a292c449072d 0xd9422a4527870e 0x14ae20a845c8a53 0x14b619a82ef08a1) (w 0x1252297c36708a9 0xb9c2284495899a 0x14c60c8802685cf 0xe9a299c42908b5)))) (q (q (q (w 0x84c0e44535821a 0x14e61c383a28a6f 0x114229dc387073d 0x2540f9453d880e) (w 0x150618883848a7f 0x11de00f8477091d 0x144a173c2e505cd 0x1314253448f871e)) (q (w 0x84600f82110916 0xeb2253c2070a5d 0x6241d3454384d2 0xe920c4c10b026e) (w 0x87c22f427b84f6 0x88420e84628a8b 0x151e0ec81c688c7 0x131a2a4c111074d))) (q (q (w 0x7c205848d0982 0x11ae236846a8817 0xe92236c4790029 0x87c22e44798766) (w 0x152e02181b8898f 0x10ca2a6c1ad0385 0x121c00f454f8622 0x11be266846e890f)) (q (w 0xe242a8c3d50725 0x15561ff839e8aa7 0xeb22abc3890729 0x80c22a41138226) (w 0x156e1f884508ab3 0x110a2aec3ed073d 0x3b40dd455f87da 0x158e134829c8ac3))))) (q (q (q (q (w 0xe822b2c3110701 0x12cc00f456781fa 0x15a61e983928967 0x11722b5c0ed0a45) (w 0x9a42ae456d87da 0xfbc1c7839e8abb 0x15c61fa84508adf 0x11422b9c04f0671)) (q (w 0x126c06a457587fe 0x15de00f848b098a 0x702244c489003d 0x155a0e1c1c300b2) (w 0x9bc29d457987aa 0x15f620f845a8af7 0x10542bfc46708b5 0x160e10c84648b03))) (q (q (w 0x12122c2c2570579 0xe2427a44858996 0x6b426e44f5870e 0x88422e44dd835e) (w 0x11722c4c41d0b0f 0x163620e858b8456 0x7222c7c2d70631 0x71a10ec21d00be)) (q (w 0xcd22c8c23d046a 0xddc22a42e385c6 0xce2107c20f0b27 0x9bc19c459580a6) (w 0x166608681c68b2f 0xe541cc838b04bd 0x12c626584b08b37 0x66c00f84850939)))) (q (q (q (w 0xf9400d83e6893b 0x7ac055851687cb 0xe1c1d043e783e6 0x30c05380da8a2f) (w 0x167e0a781ea8b3b 0x11922d0c36508a1 0x3840f545a3883e 0x169e00780748b4b)) (q (w 0x12b206fc0df01e9 0x11c424f44ad8992 0xa238c19b002a 0x1304240446f88de) (w 0x28c0dc4481802a 0x6140c181c0893f 0x706242801e8307 0x56e0ae815b036d))) (q (q (w 0xf8e1f083e30039 0xc1a242c00f00f9 0x10841e443078572 0xb3c2c244218572) (w 0x37e0b380de8b0b 0x872231c46708c5 0xfbc247421d83b6 0x11ce23980028b53)) (q (w 0x52001c4750005 0x11f400a447588fe 0x56241801488fb 0x7a23fc48b003d) (w 0x132c248401f891a 0x122e26684b68907 0x11ca246c4c90925 0x131423a44738992)))))) (q (q (q (q (q (w 0x11fe262847e88eb 0xa00fc4c1003d 0x12a400a40038952 0x3ae0758522802b) (w 0x12461e4816b07a1 0xd161a2835f003a 0x124e1e4849107d5 0xef2199c3330389)) (q (w 0x12a61d383ad0526 0x12de12b82630925 0x18a1a2c35d0689 0x841bf44c181a2) (w 0x1152262c305085e 0xe241c944c9840e 0x133606680968997 0xc722d5c3010505))) (q (q (w 0x344032431d85ee 0xc0417e825a8b5b 0xf4424881508b5f 0xf222d8c02505fa) (w 0xf8c1e545b387c6 0x4441d645b5829e 0x63c0c980e28b6f 0x36e06380da8b73)) (q (w 0x16ee187830b090d 0xa8a1f3c14f07cd 0x134a2dec2f70602 0xcda269c1d503a6) (w 0x125428445bf8642 0x170624b80d4892b 0x12e22e1c387089d 0x11d424d44b988e6)))) (q (q (q (w 0xf64075449b81aa 0x20e24a808281d7 0x9d21ecc1af089d 0x82422882ef0966) (w 0x17161c4844e892b 0x121e1058209090d 0x13ba0ccc199086d 0x12aa277c4f90622)) (q (w 0x3a40db45c78962 0xc341c040e983ee 0x5426141f786ae 0xb2423d430d87be) (w 0x15ac29e83970a12 0x3a229ec0ed070e 0x15ae0ea80e9835e 0xd6a2e4c2fd0b09))) (q (q (w 0xe141628015097e 0x3b41cc40158706 0xf6c1878432858b 0x172e0a283ca897f) (w 0x5422e6c2e70701 0xbbc19a45cf81c2 0x17361b585cc8ba3 0xe12296c3750a59)) (q (w 0x126428482e701aa 0xc9401783368933 0x1264074847a805f 0x3a61b382090416) (w 0xae016802b066d 0xce419a803100b5 0x1702018c2ef005b 0x17341c181c1013a))))) (q (q (q (q (w 0xb9c177828680b7 0x82c1048508813b 0x6661fe819885cf 0x11ee0d781f90a95) (w 0xb1224cc1f9093d 0x6bc24c449f858e 0x126402d81b88933 0x82410581af03f2)) (q (w 0x274243405b88aa 0xe2c1ce8494813b 0x6bc190844f066a 0xe7622a820b08a2) (w 0x15da243c1150759 0x3a41ab83830b9a 0x1154104820b00b6 0x3341a840e983aa))) (q (q (w 0xce407c8542892b 0x13dc037806b0242 0x6bc076853d0376 0xfb422a82090416) (w 0x15ac19f801508a2 0x1ae26d81d508f6 0x115400681f70139 0x1ac279839d08a2)) (q (w 0x7541b3856b08f6 0xc40e0400d89b6 0x5406a84970906 0x1144264856b00b6) (w 0x75422a82090416 0xd9c26d800d01d2 0x159404f8384801b 0x12541a640158622)))) (q (q (q (w 0x95414482668063 0x1ae266835080b7 0x140a037c3230669 0x9ac037409d801a) (w 0x95c167826681ab 0x486224833481d3 0x9ae1378209873e 0x114a19cc3f108a5)) (q (w 0x3b42bc439d87fa 0xdce1b9845088f7 0x120e1c681b1089d 0xd4c05882d10039) (w 0xb0412f4495869e 0x126611481ea892f 0x14f61ca844b036d 0x150e0f6816903e5))) (q (q (w 0x142a2a5c2550505 0xfa22e0c27104e6 0xd421f4c019002e 0x107c22e45d385fa) (w 0xe2c1c6846a8bab 0x175e0768394871b 0x14aa2abc0ed0aad 0x5341e545d9843e)) (q (w 0x8340c184528bb7 0x42410d81cc841b 0x17760d081968437 0x177e1fd836b08a1) (w 0xd32105c20b0b25 0x93c154459386f6 0x7ec23a84a28553 0x128e20181c088eb))))))) (q (q (q (q (q (q (w 0xcd228fc3f10a3d 0x7ca136c37504da 0xf2a1bac14d0456 0x119c26345e18316) (w 0x176623385d8898f 0x117a2f1c22908c9 0x115221dc4650876 0xf222f2c0b90176)) (q (w 0xcda2f3c34d060a 0x11722f4c32106c6 0xdc419b45eb8452 0x17be1ff84528bdb) (w 0x11a22f6c3210bd9 0x91e1238243087e 0x10fe08c81930bc1 0xcd2257c4af04bd))) (q (q (w 0x9bc2f0c32106c6 0x17ce06480628be3 0x7322edc4230bb5 0x6c40dd41cd83b2) (w 0x2ec03845f581ce 0xe02028c051066e 0x107c1d6407186ce 0x74c0d681b68177)) (q (w 0x17e605580968bef 0x1ba295c4670a55 0x174c1a7406f849a 0x161e21585868ba7) (w 0x20a2fdc10b074d 0xd0c1a080bd0136 0xb6c058801c8107 0x2c60be839c8137)))) (q (q (q (w 0x114419a82ef04e9 0x53c1e740bd86ce 0xbbe226833282fb 0xa92199c3d50781) (w 0x15821cec2a30a96 0xd4033456183aa 0xd4203ec07d00f6 0x119c22245fd812a)) (q (w 0x73c09381c88bff 0x180e15d834c8c03 0xb9617282f10865 0x1662178c2f10ba1) (w 0x2fc19b459983b2 0x10da2e8c455066f 0x37407a460587fa 0x11b2303c139026e))) (q (q (w 0xe1c1c9460987ba 0x182e07283948727 0x102422981810a2d 0x114e10f85468303) (w 0x712306c3d50865 0x1172029c053035a 0x103c233860f8432 0x184e08281c68c23)) (q (w 0x47a30ac14f0795 0x18120aec16102ba 0xe42f946058162 0x9ee13d80268be7) (w 0xbd615082f50549 0x125a2e7c18b0b9d 0x76410d4497849e 0x15561c785548437))))) (q (q (q (q (w 0xcca2d8c3050b61 0x47404e43338712 0x186608e800c8c2f 0x4e20c9c193004d) (w 0x33c28d461b801e 0x187e11180268c3b 0xc6a310c109038d 0xb72166c2f3059a)) (q (w 0x25a145c28b0522 0x2b404b42918072 0x1352179c353069a 0xb4415e44d581da) (w 0x188e08880e285a3 0xd040c282eb0815 0x1552175c45508a2 0x177407b462584de))) (q (q (w 0x4ec0bb462781ba 0x18ae20d845a8c53 0x7c209ec13d0971 0x32414844b9811a) (w 0x18b621584648523 0xade00482b702a5 0x1192317c35d06a1 0x18c611581eb031e)) (q (w 0x72c1d4861d074d 0x11740c981ce8c3b 0xd7c1ae801c8c67 0x148c0b181b68c6b) (w 0xb2423e463781de 0x6dc0dd83970142 0x18e6046801c88fb 0x18ee0f581ed028e)))) (q (q (q (w 0x10462088413004d 0x72209c14303d5 0x9a31ec1ff03fa 0xfec1b9414b8296) (w 0x18fe24885ce86e7 0xd3404682b30039 0x88c22e4641869e 0x76e0ed85368c87)) (q (w 0x1662202c4050945 0x4340ec83b10c3a 0x191610981ec8947 0x1172323c0e708d5) (w 0x16141a8464988ce 0xec409b464b8ba6 0x6c100464d8356 0xe4033464f8032))) (q (q (w 0x154c27d40678192 0xe241cb465189fe 0x13fc2bc84fa8ca7 0x9740be86508cab) (w 0x195e0d3817682fb 0x136627c855709b1 0x196627d847b09b5 0x19761d9865b89fe)) (q (w 0x19741dc80f10cad 0x99c046801d0572 0x7940be80090556 0x13ea0bec5d303d2) (w 0x13da2a8c4ff0aa2 0x140a2d4c4fb0b52 0x16a427f465786ce 0x3941cb45a989e2)))))) (q (q (q (q (q (w 0x13d41cb465f81c6 0x9740d4817701ca 0xae413383af003a 0x7a4004834d0556) (w 0x5f42e981e5011a 0x140c1b0855882fb 0x140a0bec17d0432 0xe3c1d041e588aa)) (q (w 0x116c23386508ab3 0xde4288834d05fe 0x25c2e9466184ba 0x2400282670032) (w 0x13b2331c02302fa 0x2a404b4665813a 0x199e00684ec8153 0x76424280630395))) (q (q (w 0x142818667020a 0x174c04b80a9014e 0x8c0128233000a 0x5f43308663052e) (w 0x6540c683ca82fb 0x8ce10a80268397 0xa5e27d83d509fd 0x9a1eac36103c9)) (q (w 0x198611585d3845a 0x197a331c14901c5 0x99c14485b709ea 0x97432580970032) (w 0x6540108009000a 0x6460e5818d0322 0x34e06980cb069d 0x5f40698191004d)))) (q (q (q (w 0x5f406982328323 0xdc054417d8322 0x13f42a98500806f 0x64627a85508153) (w 0x8d40bb80f30766 0x7422d84670472 0x99c00581570116 0xb3c17f8257004a)) (q (w 0x5f412e834d0b0a 0xb5418c40f38c96 0x8840134233852a 0x32c07983790633) (w 0xffc27b40f38c96 0xe403143ff89f6 0x13f612a827e80c7 0x14bc28145018512))) (q (q (w 0x2a079c0f30406 0x8641ea465f84ae 0x192c04a865f069a 0x3ce0be820301e6) (w 0xf5601382fd0bf9 0x197e28c865f0699 0x2a0e5c1cb01e5 0xae4013466784c2)) (q (w 0x16c40134669869a 0x5f407980d30cd2 0x146400545b18396 0x3cc0be86030cd7) (w 0x7a41e7466d8b62 0x5f433380e906a2 0x19b40e583d501e6 0x25a079c0d30b62))))) (q (q (q (q (w 0x3ca0bec0ad0196 0x109418340f3865a 0xed413341cb86f2 0x136c076865283d3) (w 0x10740d185fe860f 0xb642878593004e 0x3a413383bb05aa 0x9a295c0f30a56)) (q (w 0x11122c9c37906f6 0x164c20e85b1834a 0xa5407984670876 0xb641a6452b8a56) (w 0x9a16cc0e904ce 0xed433245ff8122 0x1392329c52b05b2 0x1142103c4ed040e))) (q (q (w 0x140c33283b107fe 0x14ae329852b06c2 0x792329c115039d 0x33401b41e5840e) (w 0x19b62e5800a8ccf 0x14ac20780f30c91 0xd3433383508c93 0x244336801c8ccf)) (q (w 0x52c1e5466d810e 0x135429384e68cdf 0x7a41d784d5813a 0xf240f4c2b301d2) (w 0x1044324852b04ba 0x7a401846718a56 0x1924295825d0ce2 0xbfc2c241e9865a)))) (q (q (q (w 0x1926232834d0a57 0x7a4338c25d0ca1 0x10ac08583ac8ce7 0x73c0ee80628ceb) (w 0x9c031c109038e 0x3cc2d186648cef 0x19e633981e90772 0x2ec1e5818b004d)) (q (w 0x10842ea837b08ae 0xa2407986790cca 0x19cc0f483bd0772 0x108c06680268bab) (w 0x99c16c83c90c5e 0x108e1d9842101d2 0x38c07c851709ed 0x2c33dc0f10cf3))) (q (q (w 0x9c0438091003a 0x11941f68427078e 0x994079834d069e 0xedc14482950396) (w 0x19cc2ea842303d2 0x109c0a083ca878f 0xf1e19683c68cfb 0x19b6010842f0cd9)) (q (w 0x13b427284a70a05 0xae433680f30cee 0xf1c196834d069e 0x175421183b704ca) (w 0x2a1e3c1e90ce6 0x77c2d6466d8cde 0x61c01d812f0a8e 0x2c07a834b0b9e)))))))) (q (q (q (q (q (q (q (w 0x109c33783c90796 0xcbc013867d06f6 0xa6407981cb06f6 0x108c1db82950512) (w 0xf1c0f486730baa 0xa662288502825f 0x137a242c0d90909 0x13aa26fc4e70992)) (q (w 0x137c1fa84e30992 0xf2214cc2990a06 0x4bc262837f0572 0x19cc2ea8423078e) (w 0x73c14c44c583d2 0xd842e583cb0b9e 0x840a883ca8533 0x5a40b2824882a3))) (q (q (w 0xa640a884690796 0x8406880c7085e 0xf1c09784c50046 0x7a407985d50846) (w 0x75c267412f8ce6 0x63c1e7415183a6 0xd400541658792 0x9c2db800a82d3)) (q (w 0x9240ef859c83d3 0x115c1244299848a 0x108e043801c878f 0xd3c1a883790b09) (w 0x115e0a580e2885f 0x922262c2b90bcd 0x2a096c247025a 0x3427440398072)))) (q (q (q (w 0x3600684ea848f 0x1ce0e38073039d 0x1772124c663004d 0x189427844cf8206) (w 0x137e28184f709f6 0x104a271c14f03e5 0x155c27d441383fa 0x3b426d44e789b6)) (q (w 0x496092819689d3 0x9261248111004d 0x13ae18083050759 0x135c27080ed0bed) (w 0x44c2d281f5060e 0x105c180825d09d6 0x99c00d80f70492 0xec42fe80f30016))) (q (q (w 0xebc16c80e90062 0xea07bc12f0ce2 0x2541ea80d1065e 0x4bc2ed866b0016) (w 0x17f4005411381ee 0x9c04981f284cf 0x10842ed8113029e 0x3de09780f301ee)) (q (w 0xd341a782cf0c71 0x197c2e482668227 0x3cc3244301825e 0x107423385b087ab) (w 0xa541ea85930843 0xa5633880f70776 0x52408181a3032d 0x3a42878027083a))))) (q (q (q (q (w 0x24c3388295076a 0xc0409780f3085e 0x3cc20981128347 0x72089c12f0602) (w 0x2340fe829584ca 0xa521eac5c906a2 0xeec1ea81eb0286 0x23407b830101e6)) (q (w 0x4bc08985c906a2 0xa561da84de8227 0x19c407b81a30226 0x3cc0fe81ea81ef) (w 0x3dc0978641028e 0xd440f383ce8227 0x99c1a581ec8347 0x167c089812f01e6))) (q (q (w 0x99e07b812f01e6 0x7cc0a381ff0039 0x68c16781a30696 0x3cc09780f70226) (w 0x59401340f784ce 0x1112089c031098a 0xeea097c2f7060a 0x4940bb41a384c2)) (q (w 0xa540d14125827e 0x97418384fa8347 0x95c08981a30762 0x11a414c41a381ee) (w 0x9841de80f3034e 0x18f40468263003a 0x95c1a881a304c6 0x8cc21041a381ee)))) (q (q (q (w 0x68c0188379004e 0xef20ffc0f704ae 0x9841db82638cea 0x68c1bc802703fe) (w 0x3dc12b803104aa 0x90c09381968347 0x156c12341278342 0x794281400d801a)) (q (w 0xeec0d5824303b2 0x7941d8866483cb 0xebc1da84d483cb 0x17e412e836103ca) (w 0x1c26680a70062 0x3dc0d1825706a2 0x11a409641e581e6 0x4b400680a8825b))) (q (q (w 0x29c2fc836104ba 0x3cc0f28007099a 0xd440d181130062 0x9a006c0f704ae) (w 0x3dc12b80310842 0x2a600683790466 0x4b609381a1078d 0x17e409682610779)) (q (w 0x133400b8155014e 0x9c004800706a2 0x2a412b803106f2 0x95c0798113001a) (w 0x13ea006c1a301ee 0x341a640318712 0x1aa006c0f704ae 0xb1426b406b8032)))))) (q (q (q (q (q (w 0x150c31a40a98996 0x7ba07bc34701e7 0x4b609f81138c7a 0xd4a006c32d0019) (w 0x2a0d1c0270126 0x12540f641e584ee 0x3cc28c41ef8a86 0x15bc27f40f3812a)) (q (w 0xde431541ff89f6 0x91e12d800a8467 0x7aa12ac635069d 0x19120fec1fd02d6) (w 0x66c21b42578c7a 0x9de02e800a84cf 0xa5627c84ef0865 0xbb406086170421))) (q (q (w 0x3ec07e85550bde 0x136c1ff84510a2e 0xaa207dc4f709f6 0x15a400640fd85d2) (w 0xd7416e42cf84ba 0xf84159831704ca 0xbde31e863a85db 0x1154101866505da)) (q (w 0x3ee1dd80fb06ce 0xe7a176c6350c81 0x1242180c40704e6 0x15742d943058576) (w 0x144a18bc2bb04b6 0xed427843af87da 0x10f414c43c781f6 0x18bc16e83cd03ce)))) (q (q (q (w 0x6ac17b83e10566 0x2341af83508533 0xa6217bc2bb062e 0x2c04a85430c6a) (w 0x11541f6820307ce 0xe1c16782f708a2 0xa6632b80fb09ee 0x14e402780f90399)) (q (w 0x80c103826f0b2e 0x195c07d84f708aa 0x113a14cc299078e 0xa6426f42f7864a) (w 0x7aa07dc0fb076a 0x6340f6413f827e 0xc5e25c808d0533 0x153207dc0fb0a05))) (q (q (w 0x195c2b843c783a6 0x3ec1e6c4ff09ee 0x16ec250826681f7 0x12441764267803e) (w 0x3ee07d850285db 0xf3e15582af0505 0x10d21eac059078d 0x5ee1fc851702f6)) (q (w 0xfe6111837b08c1 0xfe4119831908b9 0x8ce07d840f08ce 0xc6611583e70015) (w 0x9a1ffc1df0495 0x163401342318462 0x108611984fa8827 0x1184272820307a9))))) (q (q (q (q (w 0x86c27243d58a8a 0x165c013804f00b2 0xc8c1ea836106f2 0x10041d1844f07f2) (w 0x123c13781af07da 0x13d427b84ed09e2 0x3ec23383b50842 0x15b4247421b8466)) (q (w 0x86c10c84f709e2 0x108407d8467076a 0xfe623385888437 0x113c256832304bd) (w 0x175c0d7847d07ae 0x136c18384e903aa 0x13dc27684db01d6 0xeec142842109ea))) (q (q (w 0x159a075c2330436 0x151423084e507da 0xde41bd8412860f 0x13d427b84db060e) (w 0x86410d84670466 0x10ea075c0fb01d6 0xae4176421b8432 0x9c155801c8467)) (q (w 0x3cc00542ab8116 0x10941e442ed845a 0xd32183c2b901f6 0xae4183849305b6) (w 0xc1e07580fb084a 0xfbc07286290785 0x18d427f84fb0af2 0x13921ddc29707ca)))) (q (q (q (w 0x113c0a882510386 0x19c26e86510b4e 0x80c1dd834f006e 0x87c11b823b09ee) (w 0x13d416f8239046a 0x81407f41c38046 0x13ec272855903c6 0x113c12884f709da)) (q (w 0xa74095817703ea 0xa4193815709ba 0x15440d38601000a 0x18d403f8291012e) (w 0xbfc1a6835306be 0x11941f682f90606 0xedc1dc80fb0386 0x13d416f80250046))) (q (q (w 0x3ac18383e5001a 0x70e007856280ff 0x187a0f1c49d0871 0xc1e23282918442) (w 0xc9404080410065 0x40402c80ff04ce 0x9c41398517036a 0x1392019c387073e)) (q (w 0x3e405a80330a8e 0xfb42138517004e 0x47431a8159060e 0xa4427b84ed09fe) (w 0x13940ac80328083 0x2d40438547003a 0x109c28b802701f2 0xd34159846507da))))))) (q (q (q (q (q (q (w 0x13b41488041069e 0x47407d84ff09ee 0x10603f80eb0772 0x119203fc0cb08c9) (w 0x12d415440818446 0x10cc25f82e1092e 0xa1419f85510782 0xfbc27d84ff052e)) (q (w 0xedc27f84f709f6 0x106075804109ea 0x2d606280cf00f5 0x316020845b01f5) (w 0x12fc154824f0279 0xa42a883c10786 0xd4c1a680ad012e 0x109417f829709f6))) (q (q (w 0x13fc19f802305be 0x8c2067c3ed09da 0xe4a09ec45f032a 0x7041ee84ab04be) (w 0x8141e340338066 0x9c402c81010066 0x12fc28b839f04e6 0x139427b8387050a)) (q (w 0x3141f680cf027a 0xee408e83b701f6 0x13b407584ff0082 0x1192019c4f7070e) (w 0xae42484041843e 0x8c010842c80b3 0xad404b8352818b 0xaf2067c023000e)))) (q (q (q (w 0xb6c1f540fb85fe 0x13fc1fa8502827b 0x22e045803a832b 0x186a102c3670ae9) (w 0x5d404d423183be 0x93e01282b68137 0xc6207ec2c101f9 0x840314267884e)) (q (w 0x3d406f862680c7 0xf74077852281bf 0xa4616b831a84e7 0xaa6223858f0881) (w 0xf9a15ac0110739 0x1154228820307da 0x99c15d83d0856f 0x68a133c427029a))) (q (q (w 0xdec17682d78576 0xb8604984e30042 0x99e133809506e9 0xe5a170c22d05c1) (w 0x150c0a942ed849a 0xfac09e82d2860f 0xb4e1708026827b 0x894310431984ce)) (q (w 0xd4c168834e867f 0xa8416a831a85a3 0xa640f842a18546 0xa8e08481368533) (w 0xb56010802305ad 0x24c07984e30015 0x4fc00e42d585aa 0xcb417d829a827f))))) (q (q (q (q (w 0xe9216bc34f06a6 0xe921bac2ff05f6 0x14320c9c3a90326 0x24c0f743a984fa) (w 0x14c428d83a683df 0xaec24943b78326 0x63c1d343bb8016 0xc1c0f943c78316)) (q (w 0xd2c1578112860f 0x10a413e83a48227 0xf76115862c84fb 0x9c13f842b0b6d) (w 0x2b406743e78012 0x64a067c353069a 0x64a1fac37504b2 0xde4299440184fe))) (q (q (w 0x108603785148827 0x67e0a0819f032d 0x10be1bc84250465 0x194a150c54b0541) (w 0x162c0134435845e 0x68e13e81a2886f 0x9f61bc837b0801 0x7aa200c21901ed)) (q (w 0xfd41e382dd0c7a 0xdec1f2827d0b26 0x9f62008219063a 0x9f420a8467086d) (w 0x9a13ec37906f6 0x160c21483dd03de 0x9a13ec21904fa 0x13f40c943f58126)))) (q (q (q (w 0x100613e837906f6 0xf7416c80e90345 0x4b20d1c27d0802 0x4b631a835d068e) (w 0x18f40d081250039 0xd4404683e505ba 0x10ac18e867504b2 0x8ac09681a3077a)) (q (w 0x49413f83ac824b 0xef41bc842b0216 0xdec1bc80270346 0x140433a8592824b) (w 0xde40d183bd024a 0x9c11681ee824b 0x4b609283dd0752 0x160c21483f505a1))) (q (q (w 0x49609283dd025a 0x68c09283e50019 0x9c233858c824b 0x4b61bd8379024a) (w 0x9a07bc22b01ed 0x4b410d41ef8752 0x168a092c1a3024a 0x99c2c982330ba6)) (q (w 0x49a092c125083e 0x5c05381550442 0x1c1a880970bf2 0xef433a827f04b2) (w 0x10ac1bc837b07ce 0xde41bd8027024a 0x13fc2b284f0814f 0xd840538355024f)))))) (q (q (q (q (q (w 0x4b632c84d8814f 0x14841d3810b0cb5 0xdec1bc81930b26 0x119c2c340a7814e) (w 0x25a053c0a702ab 0x68e006864b07d2 0xde41bd80a7004d 0x86e110862c814f)) (q (w 0x117c119c0cb004d 0xe241e0427d8826 0xb4614b8295852a 0xbec03a81290759) (w 0xdc1988027067a 0x88c11b823b00ce 0xb441f684650082 0xef4092821b04fa))) (q (q (w 0xd3407482a7069e 0xccc27d4067814e 0x39432a407589fe 0x140ab817701d3) (w 0xf9431a815785e6 0xc441f981e2846f 0x13fc27884fb06d2 0x8dc1538297052a)) (q (w 0x8d411c802705be 0x47422d84650446 0x49c31a8159077a 0x19c10d812506aa) (w 0x153c2784067814e 0x19c1f6812789fe 0x19e0538581052e 0x5661a780cb076d)))) (q (q (q (w 0x69c121812302ed 0xd341ba81588247 0xfb420a82d082b3 0xd34153815908ca) (w 0x55a0acc067014e 0x8e4013837507ca 0x116c10d8223046a 0x49422d846708ca)) (q (w 0x56431a8067014e 0x105414b812680cf 0x64a033c06707da 0x1ac1dd40a784c6) (w 0x29c13f80070576 0x107c1a28593024a 0xde41bd83e700ce 0x8ca035c59302aa))) (q (q (w 0x168c288834f0436 0x16410d861e814f 0x49620f85a30c6a 0x19c03580a7814e) (w 0x1ae2eb84da80cf 0x7aa093c0670b51 0x55601381490cc2 0x2540f6834b048d)) (q (w 0xdec0aa822b0532 0x694154415786f2 0x566013841d08ce 0x19c075837b06f2) (w 0xfb41684193824e 0x118c1a682a708ca 0x13c20d2c1930442 0x119c22f41a78af6))))) (q (q (q (q (w 0x116c20d802683c7 0x64c1a781e30196 0x69609381a508ce 0x64c2d4821903c5) (w 0xf541d1423380ce 0xaa422782df0646 0x13ec137838f075e 0x137423384f709e2)) (q (w 0x49c23381a90a8a 0x19c0c980330c6a 0x157a093c1a50466 0x31403f41938612) (w 0x9c11181e280ff 0x69603384f6818b 0x15da0d4c267004d 0xa1c1c280b700da))) (q (q (w 0x165c00a831107ee 0x13c427f826b04de 0x9c0bc81a506c2 0x562036c37b06f2) (w 0xdec1bc806d01d6 0x884232406d80ce 0x1b409380eb884e 0xb54217802682b3)) (q (w 0x56403681270432 0xa0418f81ca82f3 0x144415c80cf06ba 0x19e036812700ce) (w 0x1b40ac8081004d 0x692033c17900ce 0x19e03383ed034e 0x1b4033840f0afd)))) (q (q (q (w 0x5540054067824e 0xecc098406d8bfa 0x96c0c581128103 0x33e1308279075a) (w 0xf40dc844b00d5 0x62c14b84a90662 0x8f42c8808109a6 0xa640c5818703ea)) (q (w 0x92400580950a7e 0xf600d826501be 0xf415e863d00d9 0xde4033845d019e) (w 0x1f201ec22b06f6 0x1aa036c23d047e 0x7ac0c581870266 0x1b627a829700da))) (q (q (w 0x134036857303b5 0xa3c145828d0662 0x99416e801904d2 0x79c267806a80db) (w 0x1b412d81570016 0xdec1b0834b012a 0xf427a829707ca 0x37c033826508ba)) (q (w 0xcc2036c22b0036 0x139203ec0470676 0x141c0a881b9035a 0x2c03e81c700ca) (w 0x7d411e81490316 0xabc1e7815703e6 0x19c132806d06a2 0x8ac22e803d06f6))))))))) (q (q (q (q (q (q (q (q (w 0x19618b813e807b 0xf6115803d0c7a 0x13fc27b83ef0c19 0xde401e802680db) (w 0x4414f403d86f6 0x191c32a40818772 0x94412f84ab019f 0xbdc06fc651089e)) (q (w 0x49e26e82850227 0xa6c14e800f0771 0x49a099c5ab0263 0x4862db82690242) (w 0xafc157800b0266 0x49e166833b06c2 0x96414e800f0259 0xcec14b8127057a))) (q (q (w 0x96414d4127859a 0x424087800b0772 0x49c1178073022a 0xcec1988667059a) (w 0x1ce01e837900ce 0x2c09084f50225 0xafc2668351055e 0x13741b082850032)) (q (w 0x44e13c825a821f 0x444090c293074d 0x44c088c00b03d2 0x4b2093c6670662) (w 0x49c15e82590cea 0xa5c1bd837900ce 0xc9418780de827f 0x113c27d84ff00da)))) (q (q (q (w 0x43c09f806d89ea 0xf4033828509ba 0x42427a806a821f 0x43c11781cf0ca6) (w 0x1ce14b80730982 0x68c00585490321 0x19c039825d04c2 0xe02039c03d06f6)) (q (w 0x37c087c2c70586 0x137401880df8ca2 0xe9c1498330827f 0x194c08a848702d2) (w 0x526142813f045e 0xd420abc3d909d9 0x114c2f98081059a 0x55a0acc067039e))) (q (q (w 0x52427a80df089a 0xf41b08067050a 0x1cc0148007000a 0x2a614b80a881bf) (w 0x2a409f822f00c5 0xa406f825d0c96 0xd84033828500e6 0xecc2fd403d807a)) (q (w 0x1ce12c85aa80c7 0xdec1bc803d004d 0x13b40d7806c807b 0x1b403184e680db) (w 0x19c07b8297050a 0xdec1bc8027007a 0x2c30585b8807b 0x13dc1cf826904b6))))) (q (q (q (q (w 0x10ac27a829707da 0x63c22c81f30696 0x19c142806d007a 0x552031c03d0856) (w 0x994005806d0c7a 0xde4142806304c2 0xf4215806706f6 0x18c29f806c80c7)) (q (w 0x10ac0338459050a 0xde4013803d031e 0xf74013403d86f6 0x2c07485b880c7) (w 0x10b4318863d055e 0x24c2c182ff00c6 0xf41a6834f0a32 0x13dc0e181fe8153))) (q (q (w 0xc6c27a829700d6 0x2a41ae833b004a 0xbe409840df80ce 0xfc02840e98606) (w 0x12ac06781c1064a 0xc3c0ff824d04be 0x10cc2a981010616 0x13941f781510a2e)) (q (w 0x13ec27f84d109ee 0x24c2a1403f852e 0x10a40314051845a 0x3a406f842c80c7) (w 0x160c31a805100c6 0xf40548327065a 0x18c142803f00ce 0x2a42c1863500a2)))) (q (q (q (w 0x792067c067007a 0x19424c842d0286 0x33c11480f30c7a 0xcb42c1805100c6) (w 0x19c054863506ba 0xabc0054051807a 0x74043802680c7 0x1d2031c1e500c6)) (q (w 0x25c065846507da 0xd341a782a70032 0x4b2032c051007a 0x19415e83750766) (w 0xa5c1a680630012 0x19c01e834f0436 0x18c04882aa80c7 0xf41a7821b069a))) (q (q (w 0xd34153807480c7 0xd3c065846507da 0xecc08b4065807a 0xdd40028041075a) (w 0x9c04b80fb05f6 0x6c00b806503de 0xd34028821b00c6 0x6e033803d069e)) (q (w 0x1d41f68041007d 0x1fc01b83310676 0xa9c02882850036 0x19c01e834f069a) (w 0x13ec01883c28037 0x3c408380e30276 0x2c23283ed0cb6 0xf414b863502fa)))))) (q (q (q (q (q (w 0x6c1a4811300a2 0x197413d403780ce 0xdc04880270852 0xde033803d0436) (w 0x2c13c865d0535 0xdc1a982cd00ce 0xfe00d8327007a 0x10615e865d05ad)) (q (w 0x19c1ae803f0012 0xf401b8353059a 0x102004c01b064e 0xb341938009000e) (w 0xf4033803706a6 0x1b2004c01b06ba 0x240288067050a 0xf9400683a48013))) (q (q (w 0x242c282fb0a56 0x9740c8803d069a 0x26004832d0012 0x6e1bd83790352) (w 0x52c33781730c45 0xaec159800b003a 0x1f419881270096 0xaec08940378676)) (q (w 0xf1c1d984a8807b 0x199c1e883310316 0x121c08a8120807f 0xcac088803b0b5a) (w 0x5c09e866e8083 0x782026c04d0016 0x88412181970216 0x5040ba816f086a)))) (q (q (q (w 0xd406d801d0cfa 0x104198804d0092 0xdc01f834b0566 0xf400d837b06f2) (w 0x19c004841f0b26 0xaec1668132806b 0xde19d83310cce 0x12400e8221033d)) (q (w 0x4ac09484570016 0x1cc14e829b0102 0x199c15d82b3059a 0xdc1bd83790656) (w 0x109c033801b006a 0x40c22b403d8012 0xacc005801d01e2 0xfe26683510576))) (q (q (w 0x124c1f582bb0cd9 0xa7a00cc019002e 0xee400882cd00e6 0x64266803f06a2) (w 0x17d40fc84208033 0x6ec0b084ed0726 0x39c210403f8372 0x13fc13983930a46)) (q (w 0x13dc268803f0086 0x61c12181d109ba 0x8041e982bf031a 0x12440b2849307a2) (w 0xd842d6803b0696 0x36c0148009084e 0xfe08484528053 0xa62d6808b0051))))) (q (q (q (q (w 0x2040ac8291087d 0x16ac014822f007e 0xf400c8005000e 0xdc1bd8379084e) (w 0x19c004801b006a 0x661bd8379004e 0x242c984270689 0xa0c14d40198032)) (q (w 0xc6405380330037 0x2430185110676 0xa6033834d059a 0x3c40a283ed0cf1) (w 0x21c065801d08ca 0xa0c040800b004e 0xacc3018511014e 0x24075834d059a))) (q (q (w 0x19c00c834f0052 0xa404886688053 0x641a7800901d6 0xd607580088053) (w 0x2401bc42f05a5 0x10629d84f6807b 0x10e01182b905e5 0x134427281d700a5)) (q (w 0xc141f680408093 0xa6c13486350506 0xcc03380430636 0x4941ae8035007a) (w 0xa419380090032 0x119402c861e807b 0xc6c00d40418012 0xdc0198041084a)))) (q (q (q (w 0xd4193803d000e 0x4941ae863500ce 0x6600480190052 0x164c00582890a91) (w 0xdec1bc841f03d2 0xf4c1c984f68037 0x9c0a584270796 0x6c1bd83790016)) (q (w 0x6412e806704c2 0x16c0f4401b8012 0x107c28880d3076e 0x98400481250b46) (w 0x952014c06704ca 0x10bc02140358846 0x39429384f6806f 0x1dc11e824102ee))) (q (q (w 0xf433d8010807b 0x117c1f683c50542 0x324019814508ca 0x2c01a80d30186) (w 0xd341a7802705c2 0xcb4194832f01d6 0x2400d8029006e 0x64132826104ba)) (q (w 0x13a41cb401180ce 0xedc02d83ac8037 0xf1c1e540298a62 0x714272400d801a) (w 0x42c08a84d309ba 0x5bc0b5819701f2 0x36014800d07d6 0xb3c00d800f0739))))))) (q (q (q (q (q (q (w 0x16b412e84f7070e 0x6e19482650636 0x17401f83b90569 0xec027800d0036) (w 0xca419784930696 0xc6c0138267084e 0x994004837906f6 0x3600880670032)) (q (w 0x3ac28885ff069d 0x24008800d065a 0x361fc80098032 0x461bd8379004e) (w 0x31200cc57f0011 0x3400c80090836 0x2bc10040098022 0x914125863d02ea))) (q (q (w 0x8c406e811a801b 0x660da85c28023 0x117a00dc0d707fd 0x3e41d540298452) (w 0xd61f883328067 0xdfa01bc1a10545 0x4da01dc37d0012 0x460ef800f0022)) (q (w 0x1934118810701e9 0xf600781ab03be 0x5c4091833b0169 0x35c01e817302ce) (w 0x6ac3268231004e 0xf600781df0312 0x182201fc0d10075 0x84c0e7404187b6)))) (q (q (q (w 0x2840b184748087 0x1152026c1bb036e 0x1472028c451030a 0x184417e84eb0c7e) (w 0x14e20b84670afa 0x16620c8417004d 0x7c202dc217004d 0x2b400e405d829e)) (q (w 0x14da031c1ed03fa 0x26c031406583b2 0x184005406385b6 0xce134803280c3) (w 0x19e2128427004d 0x1412036c3210b89 0x1404c4073801e 0x1e0038098800b))) (q (q (w 0x2a03ac0950015 0x1140054047808e 0x1de047800a808b 0xf22005c0890015) (w 0xc4427f407d883e 0xdb42f2838280ff 0x87c0ec82448103 0x16640ec861c810f)) (q (w 0x3240034089821a 0x32400240078072 0x10543074007800e 0xddc2e8403988ce) (w 0x16602c84428117 0x165a023c04700f1 0x13ea03cc455017e 0x14d2047c4ff0a3e))))) (q (q (q (q (w 0x89401340918766 0x97a04ac1eb044e 0x66a04bc2750b8e 0x2c00e40998162) (w 0x214158801c8017 0x2160a7814700ee 0x1560e0805508d5 0xea04dc48b0a11)) (q (w 0x1422053c0250042 0x31c03d40a987f6 0xfe2de803f0076 0x1ee13283130549) (w 0x2b609a816d026d 0x2b40828277008d 0x1ec00e82f504c2 0x1ca00ec00f03ba))) (q (q (w 0xdc013404780be 0x7600781dd003a 0x121201bc48d0911 0xc257405f83be) (w 0x112c0d881b3072e 0x12e025805e8007 0x43c12f80550955 0x6a02ac39302f6)) (q (w 0x2ac003401b8446 0xae015838c80bf 0x842039c07703d9 0x10ca03bc0810b9a) (w 0x1ee17882e505c6 0x7aa014c4670051 0x35c023408180be 0x7619d804b003a)))) (q (q (q (w 0x2a023c21500b5 0x21401382ad049e 0x832005c14d028e 0x17c0f9404b835a) (w 0x1202fc09500b7 0xac25d40058156 0x3bc1ad81bb072a 0x80c2cc40138026)) (q (w 0x2160d984728057 0x16e070805b0b49 0xcd204ac00909e5 0x2c1e440ab8cae) (w 0x140f9400b8796 0x5c003400583d6 0x13da003c30702a6 0x20200bc4f50742))) (q (q (w 0x17a003c307000e 0x242f58633031e 0x8601080250452 0x17c0c780a70bc5) (w 0x7aa02fc0250452 0x73c010818b047a 0x462010c2290392 0x8411481cf00ca)) (q (w 0x178c1f680168043 0x3840f98005019a 0x73c07c80090042 0x43432d40058452) (w 0x17640028229039e 0xd842df4005800a 0x13c014800909e6 0x17c0024017800a)))))) (q (q (q (q (q (w 0x151c03540218012 0x84003805b0062 0x8a40048017052e 0x190c01d4005800a) (w 0x119c207858100a6 0x13dc00c84e4800f 0xc84003840f098e 0x1844276800909e6)) (q (w 0x101c2048036800f 0x261378209005a 0x22200bc4670a89 0xecc01e40198766) (w 0xa612680968043 0x13ca016c1d30095 0xaec27940378566 0x12e15c84f2807b))) (q (q (w 0x13ca029c09309e5 0xd7c279405b811a 0x1d603a84f280bf 0x13ca040c34f09e5) (w 0x1854005408986a2 0x23604c819c8017 0x73202bc05708dd 0x1d40404093821a)) (q (w 0x139400284ec8103 0x2660ea84da812f 0x22c05e82f10965 0x29e19085a100a2) (w 0x9418a80590021 0x222008c3b50356 0x1740598045007a 0x5cc09c402580b6)))) (q (q (q (w 0x11600783b50c0e 0x16622881930701 0x4601080230021 0x2a2010c1d309c9) (w 0x18f4039402387fa 0xf401b8047004e 0x176c30a83c90096 0x12e01e83c8808f)) (q (w 0x16c02585b500e9 0x17613081128097 0xcda039c08b0421 0xdc04440758182) (w 0x12c0298410806f 0x412980828097 0xf601e805c8003 0x166a029c1b10109))) (q (q (w 0x17607682c5021e 0x11c2015c02b08a9 0x153c21c818302b6 0x1142042c311035a) (w 0x12a044c36b0806 0x1e2025c05b07c6 0x77c022405b86ee 0x103402340458356)) (q (w 0x64022801080f3 0x8400c80988023 0x9b40c2840a8033 0xc8429485a10116) (w 0x28c05281bc808b 0x2241df80828147 0x184021408386ca 0xab415880f9004e))))) (q (q (q (q (w 0x57c1e48257023e 0xc3430a800b0bb6 0x1441f6808309f6 0x1684294844d0366) (w 0x274276804d06ca 0x136c1e982cb0146 0xdc41a0400b89d2 0x14a402880768087)) (q (w 0x6fc005809d06ca 0xb2c29282ea8017 0x1341b283d70592 0x13940d6820f013a) (w 0x2e005839b09d2 0x1204252861903f5 0x9a42f040618142 0x57407c840d075a))) (q (q (w 0x10a041c4db09fe 0x182021c2c70582 0x14f402184db0106 0x112422580310ac2) (w 0x136c274806b0732 0x112005c5030016 0x4053404380da 0x1784021852d0003)) (q (w 0x132429483650642 0xb40d6839b06ca 0x13fc00584a309ca 0xc026400b8a06) (w 0x13ec1cb83d700de 0x13b41e980470062 0x12ac25880bc8087 0x1ac02e84490716)))) (q (q (q (w 0x13a426d839b0086 0x1ca021c45107da 0x100c026844d035a 0xf4c02384fb07ae) (w 0x102a022c3ed09da 0x11241c4808b0a5a 0x14422a804500d6 0xe6c274865708a2)) (q (w 0x11b2026c09d0016 0xb2c2028385013e 0x16407784fb0612 0xf4c02280790886) (w 0x11441f6852f09da 0x1240198594808b 0x142a019c4e509a2 0x113c04480e7064a))) (q (q (w 0x12601884fb072a 0x18f402f80d90049 0x12403c83e107c6 0xcc00884f101aa) (w 0xb422883ed008a 0x195c26484ed041e 0x13940d681ab0762 0x2c02684ff0946)) (q (w 0x15c108400b8a06 0x1d402885ed0046 0xdc42d085290906 0x461b880d50642) (w 0xd9419080010bc1 0xe6c14280018a52 0x8c00884f08047 0x129c0004011813a)))))))) (q (q (q (q (q (w 0xe6c142809109ca 0xac04284e48003 0xd5c2f281c10082 0x13c42b2854106b2) (w 0xff4008811d0002 0x16841b9836507da 0x30404d40018016 0xce40bf82e901fa)) (q (w 0x194404780350ab6 0x10a008c43109f6 0x4142809d06ce 0x10424f835a8047) (w 0x179423f81c1097a 0xd9c00a80710a82 0x13c403f81990bbe 0x421884db0046))) (q (q (w 0xfc04040238016 0x3c0ef82b700c6 0xcc10380470676 0x114410183ed0122) (w 0xecc01e86570a5e 0x10e4009808c801f 0x1224250804100a6 0x3542f2801f0382)) (q (w 0x54038854100a2 0x13c403f85df06ce 0x44011811d001e 0x140c000800b0862) (w 0x2e01c84ec8003 0x2c04a832107b1 0x6b404b400b89fe 0x2a007c44f07b2)))) (q (q (q (w 0x427f80070062 0x3e190800e8017 0x11aa008c0950062 0xbc020838d05da) (w 0x120c1a0834306b2 0x4e19083630bc2 0x2541e9807d054e 0x136c23d84fb09d2)) (q (w 0xe9414283bc803f 0x1ec08782690052 0x10c41cd83630bc2 0x7c03582c50892) (w 0x136c23d84fb083e 0x7e0058001012a 0x2ec0d6810d09c9 0x17841c88269089e))) (q (q (w 0xa9c04a80130642 0x212009c3d300fa 0x13c427281f7002a 0x9a405d8479021a) (w 0x47404a83630bc2 0x7c0088013083e 0xf7a000c00b0002 0x122426180530c6e)) (q (w 0x22c2e0400b88ee 0x120c0d985030156 0x2a008c387089e 0x39c29183970592) (w 0xc0410582e708de 0x95a005c181070e 0x6fc03b8355006e 0x3fc17785388027))))) (q (q (q (q (w 0x12c00984e5041e 0xc8c192800b09da 0x14bc27d80110642 0xe1c1808431040a) (w 0x427b85030302 0x65432b84508017 0x427b800b0a06 0x1c1c3800e8017)) (q (w 0x13a2007c00b012a 0x13b4272800300ca 0x1540d781ad07b6 0x13c138844f0906) (w 0x17c4190836f06c6 0x2c04a85e90bc2 0x13dc00784ff070e 0x12dc2d740038002))) (q (q (w 0x3e2b584da8017 0x22008c3b50039 0x195c27b84f100b6 0x2628181d7037e) (w 0x84004801109a1 0x26001809903ae 0x5c00d812f0075 0x3426881ab08ce)) (q (w 0x2640d580870c9e 0x1c00281d103ae 0xc010821f08ce 0x128c04c40078012) (w 0x1e00380030042 0x2600383cd0a05 0x13b40d783210b85 0x2c232400d89ee)))) (q (q (q (w 0x87413b8067004e 0x34002833f03b6 0x2404a821f0c26 0xa002c1df000e) (w 0xa002c0050042 0xa002c0050132 0x1600284d103ae 0xa004c0210001)) (q (w 0x15da001c0050032 0x5429785410172 0x140c2ef86050cae 0xc278807f00d2) (w 0x3a005c00709fe 0x126c0ed84ed0126 0x7dc00a804f016e 0x87c1b185e90a82))) (w 0xc278800b012a 0x1400384ff00d2 0x13440eb80008007 0x1400480050006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2284685 : (runProg 5 (evenMask 217) (s2284685,get4 s2284685 0) p2284685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h42 h43 h44 h50 h52 h58 h59 h61 h62 h64 h96 h107 h112 h114 h122 h123 h125 h126 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u106 := (R (R (R Z4121 u42 42) u62 62) u126 126)
  have u48 := (R (R (R Z4145 u62 62) u112 112) u126 126)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u26 := (R (R (R Z4061 u62 62) u90 90) u126 126)
  have u60 := (R (R (R Z4165 u62 62) u124 124) u126 126)
  have good : Claims4 f s2284685 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1532 u90 90) u126 126),Z2818,(R u1 Z16 1)⟩,⟨Z586,(R (R Z1796 u67 67) u107 107),Z3378,Z586⟩,⟨Z916,(R u71 Z2002 71),Z4164,Z916⟩,⟨(R u7 Z1127 7),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),(R u7 Z1127 7),(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z311 71),(R u96 Z1569 96),Z2844,(R u71 Z311 71)⟩,⟨(R u6 Z650 6),Z1849,Z3550,(R u6 Z650 6)⟩,⟨(R (R Z975 u52 52) u148 148),(R u57 (R u43 Z2076 43) 57),(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,⟨(R u96 Z1194 96),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u96 Z1194 96),(R u96 Z1194 96)⟩⟩,⟨⟨(R u26 Z427 26),(R u96 Z1631 96),Z2907,(R u26 Z427 26)⟩,⟨(R u7 Z706 7),(R u6 Z1912 6),Z3756,(R u7 Z706 7)⟩,⟨Z1034,(R (R Z2297 u61 61) u173 173),Z1034,Z1034⟩,⟨(R (R Z1344 u59 59) u155 155),(R (R Z2721 u61 61) u181 181),(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩⟩,⟨⟨Z512,(R u106 Z1721 106),(R Z3261 u125 125),Z512⟩,⟨(R u65 Z830 65),(R u7 Z1962 7),Z4072,(R u65 Z830 65)⟩,⟨(R u6 Z1074 6),Z2382,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨(R (R Z1425 u90 90) u124 124),Z2782,(R (R Z1425 u90 90) u124 124),(R (R Z1425 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1549,Z2824,(R u65 Z33 65)⟩,⟨Z612,Z1828,Z3385,Z612⟩,⟨Z929,Z2011,Z929,Z929⟩,⟨(R u71 Z1146 71),(R u57 (R u50 Z2493 50) 57),(R u71 Z1146 71),(R u71 Z1146 71)⟩⟩,⟨⟨Z368,Z1573,Z2849,Z368⟩,⟨(R u70 Z664 70),(R Z1874 u5 5),Z3613,(R u70 Z664 70)⟩,⟨Z987,(R u122 (R u106 Z2157 106) 122),Z987,Z987⟩,⟨(R u96 Z1204 96),(R (R Z2644 u113 113) u123 123),(R u96 Z1204 96),(R u96 Z1204 96)⟩⟩,⟨⟨(R u106 Z454 106),(R u96 Z1637 96),(R u57 Z2926 57),(R u106 Z454 106)⟩,⟨(R u71 Z723 71),(R u6 Z1924 6),Z3854,(R u71 Z723 71)⟩,⟨Z1041,Z2311,Z1041,Z1041⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R Z2747 u113 113) u125 125),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z527,Z1746,(R (R (R Z3311 u112 112) u124 124) u126 126),Z527⟩,⟨(R u26 Z856 26),(R u7 Z1973 7),Z4085,(R u26 Z856 26)⟩,⟨(R u70 Z1091 70),(R u48 (R u43 Z2389 43) 48),(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1468,(R (R Z2804 u114 114) u126 126),Z1468,Z1468⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1555 u32 32),Z2835,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z619,Z1832,Z3422,Z619⟩,⟨Z937,(R u48 Z2028 48),Z937,Z937⟩,⟨(R u71 Z1153 71),(R u50 Z2548 50),(R u71 Z1153 71),(R u71 Z1153 71)⟩⟩,⟨⟨(R u1 Z383 1),Z1579,Z2859,(R u1 Z383 1)⟩,⟨(R u70 Z679 70),Z1884,Z3642,(R u70 Z679 70)⟩,⟨Z999,(R u106 (R Z2165 u105 105) 106),Z999,Z999⟩,⟨(R u57 (R u26 Z1225 26) 57),Z2680,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩⟩,⟨⟨(R u43 Z481 43),(R u1 Z1649 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u43 Z481 43)⟩,⟨(R u71 Z730 71),(R u70 Z1940 70),(R (R Z4030 u62 62) u126 126),(R u71 Z730 71)⟩,⟨(R Z1051 u69 69),(R (R Z2327 u105 105) u125 125),(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1375,(R (R Z2752 u113 113) u125 125),Z1375,Z1375⟩⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R u43 Z1760 43),Z3320,(R (R Z550 u44 44) u140 140)⟩,⟨Z872,(R u7 Z1978 7),(R (R Z4111 u62 62) u126 126),Z872⟩,⟨(R u70 Z1100 70),(R u43 Z2394 43),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R (R Z1479 u89 89) u125 125),Z2808,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u96 Z1564 96),Z2839,(R u70 Z278 70)⟩,⟨(R Z628 u69 69),Z1841,Z3470,(R Z628 u69 69)⟩,⟨(R Z947 u67 67),(R (R Z2059 u72 72) u112 112),(R Z947 u67 67),(R Z947 u67 67)⟩,⟨Z1170,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z1170,Z1170⟩⟩,⟨⟨(R u65 Z405 65),(R u96 Z1622 96),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z405 65)⟩,⟨(R u7 Z694 7),Z1892,Z3665,(R u7 Z694 7)⟩,⟨Z1003,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z1003,Z1003⟩,⟨(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R Z2695 u114 114) u124 124),(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R (R u26 Z1292 26) u58 58) u154 154)⟩⟩,⟨⟨(R u43 Z493 43),(R u65 Z1679 65),Z3257,(R u43 Z493 43)⟩,⟨(R u96 Z777 96),(R u70 Z1949 70),Z4044,(R u96 Z777 96)⟩,⟨Z1057,(R u48 Z2333 48),Z1057,Z1057⟩,⟨(R u96 Z1406 96),(R u50 Z2760 50),(R u96 Z1406 96),(R u96 Z1406 96)⟩⟩,⟨⟨Z577,Z1775,Z3372,Z577⟩,⟨Z898,(R u71 Z1994 71),Z4158,Z898⟩,⟨Z1110,Z2422,Z1110,Z1110⟩,⟨(R u26 Z1487 26),Z2813,(R u26 Z1487 26),(R u26 Z1487 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1534,Z2820,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z601 u5 5),(R (R Z1798 u67 67) u107 107),Z3380,(R Z601 u5 5)⟩,⟨Z925,(R u71 Z2003 71),(R (R Z4167 u62 62) u126 126),Z925⟩,⟨(R u7 Z1129 7),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),(R u7 Z1129 7),(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 Z312 71),(R u96 Z1570 96),Z2845,(R u71 Z312 71)⟩,⟨(R u6 Z651 6),Z1850,Z3602,(R u6 Z651 6)⟩,⟨Z979,(R u57 (R u43 Z2078 43) 57),Z979,Z979⟩,⟨Z1196,(R (R (R Z2618 u52 52) u59 59) u179 179),Z1196,Z1196⟩⟩,⟨⟨(R u26 Z433 26),(R u96 Z1634 96),Z2908,(R u26 Z433 26)⟩,⟨(R u71 Z714 71),(R u6 Z1918 6),Z3817,(R u71 Z714 71)⟩,⟨Z1035,(R (R Z2302 u61 61) u173 173),Z1035,Z1035⟩,⟨(R (R Z1345 u59 59) u155 155),(R (R Z2722 u61 61) u181 181),(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R u106 Z1724 106),(R Z3262 u123 123),(R (R Z522 u67 67) u107 107)⟩,⟨(R (R Z840 u89 89) u113 113),(R u7 Z1965 7),Z4073,(R (R Z840 u89 89) u113 113)⟩,⟨(R u6 Z1077 6),(R u48 (R u43 Z2383 43) 48),(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨(R (R Z1451 u61 61) u157 157),Z2783,(R (R Z1451 u61 61) u157 157),(R (R Z1451 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1550,Z2829,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z613,Z1829,Z3386,Z613⟩,⟨Z931,(R u48 Z2019 48),Z931,Z931⟩,⟨(R u71 Z1148 71),(R u57 (R u50 Z2496 50) 57),(R u71 Z1148 71),(R u71 Z1148 71)⟩⟩,⟨⟨(R u1 Z370 1),Z1575,Z2850,(R u1 Z370 1)⟩,⟨(R u70 Z667 70),Z1880,Z3632,(R u70 Z667 70)⟩,⟨Z993,(R u122 (R u106 Z2159 106) 122),Z993,Z993⟩,⟨(R u96 Z1207 96),(R Z2645 u123 123),(R u96 Z1207 96),(R u96 Z1207 96)⟩⟩,⟨⟨(R u106 Z460 106),(R u96 Z1638 96),(R u57 Z2927 57),(R u106 Z460 106)⟩,⟨(R u71 Z726 71),(R u6 Z1925 6),Z3866,(R u71 Z726 71)⟩,⟨Z1043,Z2317,Z1043,Z1043⟩,⟨(R (R Z1372 u89 89) u123 123),(R (R Z2748 u113 113) u125 125),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z528,(R u43 Z1748 43),Z3317,Z528⟩,⟨(R u50 Z858 50),(R u7 Z1974 7),Z4086,(R u50 Z858 50)⟩,⟨(R u70 Z1093 70),(R u48 Z2390 48),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R (R Z1476 u89 89) u125 125),(R (R Z2805 u114 114) u126 126),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u96 Z1561 96),Z2836,(R u6 Z263 6)⟩,⟨Z622,Z1833,Z3425,Z622⟩,⟨Z939,Z2038,Z939,Z939⟩,⟨(R u71 Z1155 71),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R u71 Z1155 71),(R u71 Z1155 71)⟩⟩,⟨⟨(R Z391 u137 137),Z1586,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z391 u137 137)⟩,⟨Z682,Z1886,Z3645,Z682⟩,⟨Z1000,(R u43 Z2185 43),Z1000,Z1000⟩,⟨(R u57 (R u26 Z1226 26) 57),Z2683,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩⟩,⟨⟨(R u43 Z484 43),(R u1 Z1653 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u43 Z484 43)⟩,⟨(R u71 Z732 71),(R u70 Z1941 70),Z4033,(R u71 Z732 71)⟩,⟨(R Z1053 u69 69),(R (R Z2328 u105 105) u125 125),(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u60 (R u26 Z1379 26) 60),Z2753,(R u60 (R u26 Z1379 26) 60),(R u60 (R u26 Z1379 26) 60)⟩⟩,⟨⟨Z556,(R u43 Z1763 43),Z3321,Z556⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u71 Z1988 71),(R (R Z4138 u62 62) u126 126),(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R u70 Z1102 70),Z2396,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2810,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u96 Z1565 96),Z2840,(R u70 Z279 70)⟩,⟨(R u6 Z642 6),Z1846,Z3472,(R u6 Z642 6)⟩,⟨(R Z950 u67 67),(R (R Z2061 u72 72) u112 112),(R Z950 u67 67),(R Z950 u67 67)⟩,⟨(R (R Z1184 u8 8) u32 32),Z2594,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u96 Z1623 96),Z2890,(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z695 7),Z1895,Z3742,(R u7 Z695 7)⟩,⟨Z1004,(R u106 Z2264 106),Z1004,Z1004⟩,⟨(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R Z2697 u114 114) u124 124),(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R (R u26 Z1293 26) u58 58) u154 154)⟩⟩,⟨⟨(R Z495 u3 3),(R (R Z1687 u105 105) u113 113),(R (R Z3258 u123 123) u125 125),(R Z495 u3 3)⟩,⟨(R (R Z787 u72 72) u112 112),(R u70 Z1951 70),(R (R Z4046 u62 62) u126 126),(R (R Z787 u72 72) u112 112)⟩,⟨(R u6 Z1069 6),(R (R Z2354 u42 42) u62 62),(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R u96 Z1407 96),(R u50 Z2765 50),(R u96 Z1407 96),(R u96 Z1407 96)⟩⟩,⟨⟨Z578,Z1778,Z3373,Z578⟩,⟨Z905,(R u71 Z1997 71),(R (R Z4160 u62 62) u126 126),Z905⟩,⟨(R u7 Z1116 7),Z2424,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨(R (R Z1505 u32 32) u62 62),Z2814,(R (R Z1505 u32 32) u62 62),(R (R Z1505 u32 32) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1546,Z2821,(R u65 Z31 65)⟩,⟨Z609,Z1799,Z3382,Z609⟩,⟨Z926,(R u71 Z2004 71),Z926,Z926⟩,⟨(R u7 Z1130 7),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),(R u7 Z1130 7),(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 Z313 71),Z1571,Z2846,(R u71 Z313 71)⟩,⟨(R u6 Z653 6),Z1851,Z3603,(R u6 Z653 6)⟩,⟨Z981,(R u57 (R u43 Z2080 43) 57),Z981,Z981⟩,⟨(R u96 Z1198 96),(R (R Z2641 u113 113) u123 123),(R u96 Z1198 96),(R u96 Z1198 96)⟩⟩,⟨⟨Z448,(R u96 Z1635 96),Z2909,Z448⟩,⟨(R u71 Z720 71),(R u6 Z1920 6),Z3823,(R u71 Z720 71)⟩,⟨Z1037,Z2304,Z1037,Z1037⟩,⟨(R (R Z1346 u59 59) u155 155),Z2729,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R u106 Z1730 106),(R (R Z3263 u123 123) u125 125),(R (R Z525 u67 67) u107 107)⟩,⟨Z845,(R u7 Z1967 7),(R (R Z4075 u62 62) u126 126),Z845⟩,⟨(R u70 Z1086 70),(R u48 Z2385 48),(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1457,(R (R Z2800 u114 114) u126 126),Z1457,Z1457⟩⟩⟩,⟨⟨⟨Z161,Z1552,Z2833,Z161⟩,⟨Z616,Z1830,Z3388,Z616⟩,⟨Z933,(R u48 Z2022 48),Z933,Z933⟩,⟨(R u71 Z1150 71),(R u57 (R u50 Z2497 50) 57),(R u71 Z1150 71),(R u71 Z1150 71)⟩⟩,⟨⟨(R u1 Z377 1),Z1576,Z2855,(R u1 Z377 1)⟩,⟨(R u70 Z668 70),Z1881,Z3635,(R u70 Z668 70)⟩,⟨Z995,(R u122 (R u106 Z2160 106) 122),Z995,Z995⟩,⟨(R u57 (R u26 Z1220 26) 57),(R (R Z2646 u113 113) u123 123),(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R u1 Z1644 1),(R u57 Z2928 57),(R (R Z468 u66 66) u90 90)⟩,⟨(R u71 Z727 71),(R u70 Z1935 70),Z3868,(R u71 Z727 71)⟩,⟨Z1045,(R (R Z2323 u105 105) u125 125),Z1045,Z1045⟩,⟨(R Z1373 u123 123),(R Z2750 u125 125),(R Z1373 u123 123),(R Z1373 u123 123)⟩⟩,⟨⟨Z532,(R u43 Z1751 43),Z3318,Z532⟩,⟨(R u50 (R u26 Z860 26) 50),(R u7 Z1976 7),(R (R Z4088 u62 62) u126 126),(R u50 (R u26 Z860 26) 50)⟩,⟨(R u70 Z1095 70),(R u48 Z2392 48),(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨(R (R Z1477 u89 89) u125 125),Z2806,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u96 Z1562 96),Z2837,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z625,Z1837,Z3443,Z625⟩,⟨Z942,Z2043,Z942,Z942⟩,⟨(R u71 Z1156 71),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R u71 Z1156 71),(R u71 Z1156 71)⟩⟩,⟨⟨(R u65 Z396 65),(R u96 Z1617 96),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z396 65)⟩,⟨Z686,Z1889,Z3661,Z686⟩,⟨Z1001,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z1001,Z1001⟩,⟨(R u57 Z1229 57),Z2692,(R u57 Z1229 57),(R u57 Z1229 57)⟩⟩,⟨⟨(R u43 Z487 43),(R u65 Z1670 65),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u43 Z487 43)⟩,⟨(R (R Z760 u8 8) u32 32),(R u70 Z1944 70),Z4034,(R (R Z760 u8 8) u32 32)⟩,⟨(R Z1055 u69 69),Z2329,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨(R u60 (R u26 Z1390 26) 60),(R u50 Z2754 50),(R u60 (R u26 Z1390 26) 60),(R u60 (R u26 Z1390 26) 60)⟩⟩,⟨⟨Z574,(R Z1769 u3 3),Z3327,Z574⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u71 Z1991 71),Z4153,(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u70 Z1103 70),(R u43 Z2399 43),(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1481,Z2811,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u96 Z1566 96),Z2841,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z644 6),Z1847,Z3545,(R u6 Z644 6)⟩,⟨Z951,(R (R Z2062 u72 72) u112 112),Z951,Z951⟩,⟨(R (R Z1189 u8 8) u32 32),Z2606,(R (R Z1189 u8 8) u32 32),(R (R Z1189 u8 8) u32 32)⟩⟩,⟨⟨Z421,(R u96 Z1626 96),Z2902,Z421⟩,⟨(R u7 Z700 7),(R Z1901 u69 69),Z3746,(R u7 Z700 7)⟩,⟨Z1022,(R (R (R Z2274 u107 107) u112 112) u124 124),Z1022,Z1022⟩,⟨(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R Z2699 u114 114) u124 124),(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R (R u26 Z1295 26) u58 58) u154 154)⟩⟩,⟨⟨Z503,Z1693,(R (R Z3259 u123 123) u125 125),Z503⟩,⟨(R u65 Z821 65),Z1952,Z4063,(R u65 Z821 65)⟩,⟨(R u6 Z1071 6),(R u106 Z2360 106),(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1409,(R u50 Z2766 50),Z1409,Z1409⟩⟩,⟨⟨Z579,Z1784,Z3375,Z579⟩,⟨Z907,(R u71 Z1999 71),Z4161,Z907⟩,⟨(R u7 Z1118 7),(R (R Z2430 u107 107) u112 112),(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨(R u96 Z1509 96),Z2815,(R u96 Z1509 96),(R u96 Z1509 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1547,Z2823,(R u65 Z32 65)⟩,⟨Z610,(R (R (R Z1824 u44 44) u52 52) u164 164),Z3384,Z610⟩,⟨Z928,Z2005,Z928,Z928⟩,⟨(R u71 Z1139 71),(R u57 (R u50 Z2490 50) 57),(R u71 Z1139 71),(R u71 Z1139 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1572,Z2847,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z661 70),Z1852,Z3610,(R u70 Z661 70)⟩,⟨Z986,(R u122 (R u106 Z2155 106) 122),Z986,Z986⟩,⟨(R u96 Z1200 96),(R (R Z2642 u113 113) u123 123),(R u96 Z1200 96),(R u96 Z1200 96)⟩⟩,⟨⟨(R u106 Z451 106),(R u96 Z1636 96),Z2910,(R u106 Z451 106)⟩,⟨(R u71 Z721 71),(R u6 Z1923 6),Z3824,(R u71 Z721 71)⟩,⟨Z1039,Z2306,Z1039,Z1039⟩,⟨(R (R Z1370 u89 89) u123 123),Z2742,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R (R Z1742 u66 66) u114 114),(R u96 Z3299 96),(R (R Z526 u67 67) u107 107)⟩,⟨(R u50 (R u26 Z854 26) 50),(R u7 Z1968 7),Z4084,(R u50 (R u26 Z854 26) 50)⟩,⟨(R u70 Z1089 70),(R u48 (R u43 Z2388 43) 48),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1462,(R (R Z2801 u114 114) u126 126),Z1462,Z1462⟩⟩⟩,⟨⟨⟨Z187,Z1553,Z2834,Z187⟩,⟨Z618,Z1831,Z3390,Z618⟩,⟨Z935,(R u48 Z2025 48),Z935,Z935⟩,⟨(R u71 Z1152 71),(R u57 Z2499 57),(R u71 Z1152 71),(R u71 Z1152 71)⟩⟩,⟨⟨(R u1 Z379 1),Z1578,Z2857,(R u1 Z379 1)⟩,⟨(R u70 Z673 70),Z1883,Z3641,(R u70 Z673 70)⟩,⟨Z998,(R u122 (R u106 Z2163 106) 122),Z998,Z998⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2679,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩⟩,⟨⟨Z474,(R u1 Z1647 1),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z474⟩,⟨(R u71 Z729 71),(R u70 Z1938 70),Z4017,(R u71 Z729 71)⟩,⟨Z1048,(R (R Z2325 u105 105) u125 125),Z1048,Z1048⟩,⟨(R (R Z1374 u89 89) u123 123),(R (R Z2751 u113 113) u125 125),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z538,(R u43 Z1754 43),Z3319,Z538⟩,⟨(R u50 (R u26 Z863 26) 50),(R u7 Z1977 7),Z4108,(R u50 (R u26 Z863 26) 50)⟩,⟨(R u70 Z1099 70),(R u43 Z2393 43),(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R Z1478 u125 125),Z2807,(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z1563 96),Z2838,(R u70 Z277 70)⟩,⟨(R Z627 u69 69),Z1839,Z3469,(R Z627 u69 69)⟩,⟨(R Z945 u67 67),Z2049,(R Z945 u67 67),(R Z945 u67 67)⟩,⟨Z1158,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z1158,Z1158⟩⟩,⟨⟨(R u65 Z399 65),(R u96 Z1620 96),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z399 65)⟩,⟨(R u7 Z691 7),Z1890,Z3663,(R u7 Z691 7)⟩,⟨Z1002,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z1002,Z1002⟩,⟨(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R Z2694 u114 114) u124 124),(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R (R u26 Z1291 26) u58 58) u154 154)⟩⟩,⟨⟨(R u43 Z490 43),(R u65 Z1673 65),Z3245,(R u43 Z490 43)⟩,⟨(R u96 Z771 96),(R u70 Z1947 70),Z4043,(R u96 Z771 96)⟩,⟨(R Z1056 u69 69),(R u48 Z2331 48),(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨(R u60 (R u26 Z1391 26) 60),(R u50 Z2759 50),(R u60 (R u26 Z1391 26) 60),(R u60 (R u26 Z1391 26) 60)⟩⟩,⟨⟨Z576,Z1773,Z3328,Z576⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u71 Z1993 71),(R (R Z4156 u62 62) u126 126),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨Z1105,(R u43 Z2401 43),Z1105,Z1105⟩,⟨(R u26 Z1486 26),Z2812,(R u26 Z1486 26),(R u26 Z1486 26)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u96 Z1567 96),Z2843,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z648 6),Z1848,Z3546,(R u6 Z648 6)⟩,⟨(R (R Z973 u52 52) u148 148),(R (R Z2063 u72 72) u112 112),(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,⟨Z1190,(R (R (R Z2615 u52 52) u59 59) u179 179),Z1190,Z1190⟩⟩,⟨⟨(R u26 Z424 26),(R u96 Z1629 96),Z2903,(R u26 Z424 26)⟩,⟨(R u7 Z703 7),Z1905,Z3749,(R u7 Z703 7)⟩,⟨Z1032,Z2276,Z1032,Z1032⟩,⟨Z1322,Z2703,Z1322,Z1322⟩⟩,⟨⟨Z506,(R (R Z1715 u2 2) u42 42),(R (R Z3260 u123 123) u125 125),Z506⟩,⟨(R u65 Z824 65),Z1958,Z4071,(R u65 Z824 65)⟩,⟨(R u6 Z1073 6),(R u106 Z2362 106),(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨(R u96 Z1418 96),(R Z2777 u62 62),(R u96 Z1418 96),(R u96 Z1418 96)⟩⟩,⟨⟨Z580,(R (R Z1794 u67 67) u107 107),Z3376,Z580⟩,⟨Z913,(R u71 Z2000 71),(R (R Z4163 u62 62) u126 126),Z913⟩,⟨(R u7 Z1124 7),(R (R Z2433 u107 107) u112 112),(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨(R u96 Z1510 96),Z2817,(R u96 Z1510 96),(R u96 Z1510 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2284685 ok2284685)
