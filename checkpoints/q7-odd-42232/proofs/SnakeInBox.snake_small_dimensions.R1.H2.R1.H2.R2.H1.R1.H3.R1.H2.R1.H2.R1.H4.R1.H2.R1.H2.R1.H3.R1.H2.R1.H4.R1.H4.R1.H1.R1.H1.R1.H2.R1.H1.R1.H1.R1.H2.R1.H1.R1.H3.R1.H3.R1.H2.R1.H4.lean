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
private def s2472828 : Store4 := (node (node (node (node (node (lf 286739) (lf 12685025453) (lf 999920078253801626) (lf 12482723845)) (node (lf 1450129) (lf 16711622809) (lf 60480052543558) (lf 126454038577176)) (node (lf 120409073885339) (lf 47834058006599) (lf 62129856929895) (lf 131957099724906)) (node (lf 11611185315) (lf 5436465227) (lf 141304157634800) (lf 11611185315))) (node (node (lf 565253) (lf 16040452267) (lf 139103053766813) (lf 16912449541)) (node (lf 10182728842672787832836) (lf 8389107771) (lf 136905372803273) (lf 102266795671606)) (node (lf 10805813397) (lf 1646665) (lf 132507192058031) (lf 10805813397)) (node (lf 100617059377319) (lf 12396716465226540220432) (lf 3162383) (lf 100617059377319))) (node (node (lf 6198790635083801870468) (lf 3959873587) (lf 14967070935) (lf 15704580202)) (node (lf 47832447049751) (lf 105015844126878) (lf 130857723322570) (lf 131953878499386)) (node (lf 12819095707) (lf 58829979607107) (lf 141303419347177) (lf 12819095707)) (node (lf 101716705222793) (lf 1794243) (lf 3227943) (lf 101716705222793))) (node (node (lf 1302673) (lf 3691397142) (lf 140752254009504) (lf 14630920282)) (node (lf 84122774184073) (lf 1613893) (lf 68727060930637) (lf 138552693194836)) (node (lf 2617548835) (lf 6241787981) (lf 140754200363192) (lf 2617548835)) (node (lf 102816082649251) (lf 51682885550102) (lf 3342667) (lf 102816082649251)))) (node (node (node (lf 1335429) (lf 15906349229) (lf 51133398294557) (lf 14228168788)) (node (lf 1812111379) (lf 32989308665882) (lf 131407277777063) (lf 138548666662936)) (node (lf 981871590655615122) (lf 56630687883331) (lf 62129856897071) (lf 138554572243056)) (node (lf 30239321546787) (lf 6375989319) (lf 3219847) (lf 30239321546787))) (node (node (lf 1613957) (lf 8781505959783715651750) (lf 16980353229) (lf 11274616839)) (node (lf 14295408787) (lf 12685107373) (lf 1117024664621465800) (lf 119858981978166)) (node (lf 14832345237) (lf 43985364615176) (lf 1080995317913796782) (lf 14832345237)) (node (lf 127005875298467) (lf 16174948559) (lf 3326223) (lf 127005875298467))) (node (node (lf 368669) (lf 3959840787) (lf 14967038111) (lf 2031751)) (node (lf 100615985504407) (lf 4026925088) (lf 130857655943338) (lf 119860189937736)) (node (lf 14966841503) (lf 120410416455883) (lf 9445818464107210014896) (lf 14966841503)) (node (lf 8560118009301034123400) (lf 6174711876) (lf 3309867) (lf 8560118009301034123400))) (node (node (lf 1433735) (lf 104465954168998) (lf 811043) (lf 16107044881)) (node (lf 720660063086346376) (lf 5704851525) (lf 132507057873101) (lf 131955757547606)) (node (lf 3422871587) (lf 7315628109) (lf 8389361724) (lf 3422871587)) (node (lf 837765199746654370) (lf 1794139) (lf 3277149) (lf 837765199746654370)))) (node (node (node (lf 1597575) (lf 3288719399) (lf 68725718556701) (lf 15435874309)) (node (lf 10403094675) (lf 104466222637226) (lf 1071984270166769830) (lf 116559507521576)) (node (lf 4093911069) (lf 127007083520195) (lf 7449960527) (lf 4093911069)) (node (lf 56628540153895) (lf 14966972615) (lf 3350935) (lf 56628540153895))) (node (node (lf 581639) (lf 7583703085) (lf 9298154428528259072156) (lf 12483354682)) (node (lf 7822122132367603810436) (lf 139100906021021) (lf 1117024664621220008) (lf 16644489270)) (node (lf 2080595991) (lf 128106595131529) (lf 1974385) (lf 2080595991)) (node (lf 1384489) (lf 8855378520966094717072) (lf 3162395) (lf 1384489))) (node (node (lf 1679505) (lf 12684927125) (lf 17248805025) (lf 11275477032)) (node (lf 7895918115861830975622) (lf 5033746499) (lf 62129722712109) (lf 16644636744)) (node (lf 2214830105) (lf 129207314784459) (lf 9445818463007429755056) (lf 2214830105)) (node (lf 58827831877675) (lf 14832804037) (lf 3277117) (lf 58827831877675))) (node (node (lf 1695919) (lf 12416639145) (lf 7315677253) (lf 16912449553)) (node (lf 828750302635262088) (lf 117111747322053) (lf 139104396091597) (lf 128657491050586)) (node (lf 11476967587) (lf 15906480331) (lf 140754468831452) (lf 11476967587)) (node (lf 3288703013) (lf 51683154018330) (lf 3187075) (lf 3288703013)))) (node (node (node (lf 873787397950718084) (lf 12819243183) (lf 16980353243) (lf 16107044869)) (node (lf 1269907) (lf 104466155389082) (lf 132506789404841) (lf 128654135607336)) (node (lf 6241624093) (lf 127008023109831) (lf 132507192090855) (lf 6241624093)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 3244301) (lf 88858040197222780681601030))) (node (node (lf 1630343) (lf 132503030833321) (lf 6376087631) (lf 14630838362)) (node (lf 47830836387863) (lf 105015911309487) (lf 486447590205374506) (lf 117660227125306)) (node (lf 10805829783) (lf 1044949476249747592) (lf 62129789599792) (lf 10805829783)) (node (lf 26391030824968) (lf 1745043) (lf 3178789) (lf 26391030824968))) (node (node (lf 918828892453732484) (lf 12617810068) (lf 122060556337312) (lf 13422960712)) (node (lf 13745371906056) (lf 1614019) (lf 68726792478765) (lf 126458065109076)) (node (lf 10805829785) (lf 981897982156300482) (lf 17181909224) (lf 10805829785)) (node (lf 102816082665643) (lf 1761367) (lf 3162443) (lf 102816082665643))) (node (node (lf 401425) (lf 136901614297257) (lf 6577225764) (lf 102264782405656)) (node (lf 50029859659795) (lf 954875284611965060) (lf 1080994218401956012) (lf 128658296356966)) (node (lf 2751766563) (lf 14832738501) (lf 141304224751857) (lf 2751766563)) (node (lf 11611234469) (lf 121510733373595) (lf 11274616837) (lf 11611234469))))) (node (node (node (node (lf 548899) (lf 15906250925) (lf 1810525) (lf 12483338298)) (node (lf 1712273) (lf 136901614182553) (lf 60480052543526) (lf 128653061865496)) (node (lf 120409073901723) (lf 56630151028807) (lf 7584211051) (lf 16644915306)) (node (lf 11611218085) (lf 5436465223) (lf 3162371) (lf 11611218085))) (node (node (lf 1122437) (lf 12819226791) (lf 14832804045) (lf 16912523388)) (node (lf 10182981046450943836164) (lf 8389107757) (lf 136905372803241) (lf 109963377180726)) (node (lf 12684894365) (lf 43985364631620) (lf 131407411994831) (lf 12684894365)) (node (lf 127005875314855) (lf 14027448525) (lf 3211535) (lf 127005875314855))) (node (node (lf 7379382255801213173892) (lf 3691405347) (lf 14967070927) (lf 16107044871)) (node (lf 84022336846697872777953286) (lf 105015575691422) (lf 130857723322538) (lf 16644522042)) (node (lf 14966579355) (lf 12175256455500821782594) (lf 132507057856721) (lf 14966579355)) (node (lf 128105521225897) (lf 1794195) (lf 3309863) (lf 128105521225897))) (node (node (lf 1433745) (lf 3691298838) (lf 843875) (lf 15435874321)) (node (lf 101715631349909) (lf 4899512387) (lf 8389501005) (lf 119861129461846)) (node (lf 2885984291) (lf 7315529805) (lf 2072701) (lf 2885984291)) (node (lf 129204361715875) (lf 14967038151) (lf 3178833) (lf 129204361715875)))) (node (node (node (lf 1597573) (lf 8707709976289488486564) (lf 68725718605901) (lf 14362386518)) (node (lf 3422724115) (lf 32989308600346) (lf 130857454854342) (lf 100066832859176)) (node (lf 1286173) (lf 56630687948871) (lf 7584211023) (lf 16913465468)) (node (lf 56627600613411) (lf 14966989007) (lf 3227907) (lf 56627600613411))) (node (node (lf 73735) (lf 1450033) (lf 16980353181) (lf 11275395112)) (node (lf 10537345173) (lf 12685107357) (lf 1117024664621465768) (lf 126456051843126)) (node (lf 14832607389) (lf 128106595147973) (lf 1080995317913600174) (lf 14832607389)) (node (lf 127005875364007) (lf 14027432137) (lf 3227925) (lf 127005875364007))) (node (node (lf 630829) (lf 11289668611578869858322) (lf 1004422578034032798) (lf 16912449543)) (node (lf 118208171548823) (lf 393248) (lf 1941613) (lf 126457259802696)) (node (lf 8191210140627843104918) (lf 129206509478091) (lf 8892402629997261095088) (lf 8191210140627843104918)) (node (lf 8560118009301034107016) (lf 6174711828) (lf 3162419) (lf 8560118009301034107016))) (node (node (lf 1695879) (lf 104465954168982) (lf 7181492323) (lf 16107315312)) (node (lf 828750302635278484) (lf 5704884293) (lf 132507057873069) (lf 16644751446)) (node (lf 6644097059) (lf 14027432139) (lf 141304224653533) (lf 6644097059)) (node (lf 1053937981860438178) (lf 51683221266506) (lf 3318163) (lf 1053937981860438178)))) (node (node (node (lf 1335443) (lf 3154468903) (lf 12839352759550854397980) (lf 15436128358)) (node (lf 1220755) (lf 104466222637210) (lf 130857387475110) (lf 117659019165736)) (node (lf 6241394717) (lf 118211393167559) (lf 7449960495) (lf 6241394717)) (node (lf 56628003266595) (lf 16040714439) (lf 3211529) (lf 56628003266595))) (node (node (lf 1122439) (lf 7583703081) (lf 1826911) (lf 13422878792)) (node (lf 1237015) (lf 16980091053) (lf 1925227) (lf 138550679928886)) (node (lf 6375596059) (lf 1044949476249747652) (lf 62129789829200) (lf 6375596059)) (node (lf 26940786663461) (lf 1761493) (lf 3195163) (lf 26940786663461))) (node (node (lf 1417373) (lf 12617973924) (lf 17248788641) (lf 12215001142)) (node (lf 7896026202252887867526) (lf 441393450110713923) (lf 8389501035) (lf 138551887888456)) (node (lf 10625473221738958618640) (lf 120410416439491) (lf 811059) (lf 10625473221738958618640)) (node (lf 58827831861283) (lf 14832803989) (lf 3350935) (lf 58827831861283))) (node (node (lf 927837191354318982) (lf 12416639129) (lf 7315677221) (lf 16912621692)) (node (lf 1269787) (lf 918844288368394372) (lf 139104396091565) (lf 131956025983066)) (node (lf 11476983971) (lf 14027432133) (lf 140754468831420) (lf 11476983971)) (node (lf 4094009381) (lf 122610379350171) (lf 3219847) (lf 4094009381)))) (node (node (node (lf 73733) (lf 16040468655) (lf 14832853149) (lf 16107217008)) (node (lf 1220629) (lf 1548349) (lf 136904835915977) (lf 131952670539816)) (node (lf 10537361557) (lf 7896134315035445444742) (lf 132507192090831) (lf 10537361557)) (node (lf 88859811084653856798556166) (lf 62127843434569) (lf 3260685) (lf 88859811084653856798556166))) (node (node (lf 40134926082057) (lf 797232803100295312) (lf 6376087583) (lf 15435874311)) (node (lf 47832447000599) (lf 105015911309471) (lf 131407546245323) (lf 119859250413626)) (node (lf 12819112095) (lf 1044949476249731208) (lf 62129655382064) (lf 12819112095)) (node (lf 128105521160359) (lf 1794263) (lf 3195173) (lf 128105521160359))) (node (node (lf 385055) (lf 103366442385556) (lf 140752388325536) (lf 14227767313)) (node (lf 17593863946248) (lf 13624729795) (lf 8389533805) (lf 128657088397396)) (node (lf 10805813401) (lf 1053955576194228418) (lf 140754200363192) (lf 10805813401)) (node (lf 102815948431523) (lf 6308945990) (lf 3195211) (lf 102815948431523))) (node (node (lf 663569) (lf 136901614297241) (lf 59380205125668) (lf 109961363914776)) (node (lf 50031738740763) (lf 1630279) (lf 1135037413930401964) (lf 131956831289446)) (node (lf 3020234789) (lf 15906480325) (lf 17249050873) (lf 3020234789)) (node (lf 12684992683) (lf 14967070923) (lf 11275378728) (lf 12684992683))))) (node (node (node (node (lf 9518817198302440767492) (lf 12684992677) (lf 51133398294605) (lf 13422862408)) (node (lf 1204243) (lf 1531963) (lf 56631426072614) (lf 131951596797976)) (node (lf 120409073868947) (lf 56630687899719) (lf 7584211047) (lf 138554169589866)) (node (lf 774711505958748292) (lf 7449747535) (lf 3187075) (lf 774711505958748292))) (node (node (lf 1220741) (lf 16040452263) (lf 16980353237) (lf 1187975)) (node (lf 10268876947) (lf 8389107741) (lf 132506789159081) (lf 116560447045686)) (node (lf 14832378013) (lf 40136872591368) (lf 131407411994799) (lf 14832378013)) (node (lf 100617059360931) (lf 14027448521) (lf 3244303) (lf 100617059360931))) (node (node (lf 7379454313395251101828) (lf 3691405331) (lf 14967070879) (lf 16107233392)) (node (lf 87421443301523) (lf 491568) (lf 1071986469458493610) (lf 138550948364346)) (node (lf 12819095703) (lf 12175328513094859710530) (lf 141303419314385) (lf 12819095703)) (node (lf 6789194545579406164104) (lf 981902380739608722) (lf 3162411) (lf 6789194545579406164104))) (node (node (lf 1695889) (lf 105015777091735) (lf 876643) (lf 15436226662)) (node (lf 101715631349897) (lf 5704818755) (lf 8389500973) (lf 126458199326806)) (node (lf 3422855203) (lf 6241755205) (lf 8389492828) (lf 3422855203)) (node (lf 129205167055019) (lf 14430036119) (lf 3211601) (lf 129205167055019)))) (node (node (node (lf 1204359) (lf 1433647) (lf 68725718605853) (lf 14630469637)) (node (lf 3422773267) (lf 105016045559963) (lf 130857454854310) (lf 102265856147496)) (node (lf 1946378261) (lf 98530627489893313900199942) (lf 7584210991) (lf 1946378261)) (node (lf 30239724216359) (lf 13893198023) (lf 3260675) (lf 30239724216359))) (node (node (lf 188423) (lf 3288719401) (lf 139103053717709) (lf 12214919222)) (node (lf 14295441557) (lf 16980091067) (lf 1080992019110232232) (lf 128655075131446)) (node (lf 1302559) (lf 114912455614601) (lf 1080995317645164718) (lf 1302559)) (node (lf 6715398561535624495238) (lf 16174948557) (lf 3277077) (lf 6715398561535624495238))) (node (node (lf 9887797121271134814212) (lf 12685090981) (lf 17248805085) (lf 16912539772)) (node (lf 118209782161559) (lf 4026925088) (lf 7584194667) (lf 128656283091016)) (node (lf 1318945) (lf 120410282221763) (lf 9445818464107209818288) (lf 1318945)) (node (lf 1400875) (lf 5704810516) (lf 3227955) (lf 1400875))) (node (node (lf 1433759) (lf 101167352037526) (lf 6913024067) (lf 2031633)) (node (lf 828746454143238280) (lf 112713432342723) (lf 139104127639757) (lf 138552827412566)) (node (lf 6644129827) (lf 13758980293) (lf 141304224653501) (lf 6644129827)) (node (lf 1417261) (lf 51683221266458) (lf 3285391) (lf 1417261)))) (node (node (node (lf 1597587) (lf 7449468967) (lf 14832853205) (lf 15704342533)) (node (lf 10403111059) (lf 855787295844155546) (lf 136905372803303) (lf 119858042454056)) (node (lf 4093878293) (lf 127007486189767) (lf 7449927759) (lf 4093878293)) (node (lf 56628540137507) (lf 16040845519) (lf 3178765) (lf 56628540137507))) (node (node (lf 1237127) (lf 132503030849709) (lf 6376087639) (lf 14228185172)) (node (lf 47830433718291) (lf 16980091037) (lf 495455339820105802) (lf 109963645616186)) (node (lf 423355959239458838) (lf 936859236700815496) (lf 62129789829168) (lf 423355959239458838)) (node (lf 22542538801160) (lf 1794261) (lf 3277083) (lf 22542538801160))) (node (node (lf 1679517) (lf 12617973908) (lf 17248690337) (lf 12482723857)) (node (lf 7896026205551422750854) (lf 13356277955) (lf 7315742797) (lf 117661971955796)) (node (lf 88521357631641) (lf 129207314800843) (lf 802866) (lf 88521357631641)) (node (lf 10994520702001000833058) (lf 14295802005) (lf 3211591) (lf 10994520702001000833058))) (node (node (lf 139273) (lf 16711622839) (lf 7248560196) (lf 92369177608216)) (node (lf 50029859676187) (lf 954873085387358340) (lf 1135039063399416012) (lf 16644784218)) (node (lf 93469629776035) (lf 14832771277) (lf 140754468700348) (lf 93469629776035)) (node (lf 7315365933) (lf 14832853195) (lf 1187973) (lf 7315365933)))) (node (node (node (lf 172037) (lf 11745452199) (lf 139103053766869) (lf 2031621)) (node (lf 46730922074131) (lf 4094124077) (lf 136904835915945) (lf 16644374568)) (node (lf 12684861595) (lf 8486430125394151096454) (lf 132507192090799) (lf 12684861595)) (node (lf 100616656707747) (lf 62127843418185) (lf 3293453) (lf 100616656707747))) (node (node (lf 79791760533807327459983364) (lf 1080961229026328720) (lf 6376054863) (lf 15436144742)) (node (lf 47830836371475) (lf 105015844192430) (lf 131407546245291) (lf 126456320278586)) (node (lf 14966595743) (lf 1663051) (lf 141303419363561) (lf 14966595743)) (node (lf 128104984289445) (lf 1761475) (lf 3309861) (lf 128104984289445))) (node (node (lf 647215) (lf 1499191) (lf 1153043565163184288) (lf 14228267092)) (node (lf 17593863929864) (lf 1630403) (lf 7584194637) (lf 131955623329876)) (node (lf 725166411895472272) (lf 6241755211) (lf 17181909176) (lf 725166411895472272)) (node (lf 129204227498147) (lf 6308945942) (lf 3244363) (lf 129204227498147))) (node (node (lf 1187977) (lf 12416524441) (lf 7248314404) (lf 116558433779736)) (node (lf 50031738707987) (lf 47833655337027) (lf 1135039063399170220) (lf 16644882534)) (node (lf 10773096719422698307588) (lf 15906611405) (lf 17249050865) (lf 10773096719422698307588)) (node (lf 15906218155) (lf 14967070875) (lf 12214255621) (lf 15906218155))))) (node (node (node (node (lf 1204357) (lf 15906218149) (lf 68725718605909) (lf 14227767301)) (node (lf 1543675923) (lf 32989308665898) (lf 131407277777095) (lf 16644243480)) (node (lf 837756402579759250) (lf 56630151012419) (lf 62129856897103) (lf 16644964464)) (node (lf 1368103) (lf 5302214727) (lf 3195139) (lf 1368103))) (node (node (lf 1351813) (lf 16040583343) (lf 14832803997) (lf 10201653272)) (node (lf 10537312403) (lf 11658900734477227884572) (lf 136904835670185) (lf 117659958689846)) (node (lf 12684861589) (lf 43985364631560) (lf 1080995317913796814) (lf 12684861589)) (node (lf 127005338427555) (lf 132505178595529) (lf 3260687) (lf 127005338427555))) (node (node (lf 368645) (lf 3959840803) (lf 14967038159) (lf 2031623)) (node (lf 100615582834835) (lf 491552) (lf 129758144315562) (lf 116561655005256)) (node (lf 14966579351) (lf 12175328519692063703115) (lf 9445818464107210014928) (lf 14966579351)) (node (lf 8560118005452542083208) (lf 1744981) (lf 3244331) (lf 8560118005452542083208))) (node (node (lf 1302663) (lf 105015642742935) (lf 811075) (lf 15704342545)) (node (lf 6789122479188201341064) (lf 5167980613) (lf 139104396091627) (lf 128657222615126)) (node (lf 2886000675) (lf 7315497029) (lf 8389492796) (lf 2886000675)) (node (lf 129205167022243) (lf 122060220711062) (lf 3342673) (lf 129205167022243)))) (node (node (node (lf 1335431) (lf 3288719403) (lf 68725718556749) (lf 14630821978)) (node (lf 10134659219) (lf 105015911211163) (lf 127558852591782) (lf 109962437656616)) (node (lf 2214830101) (lf 113812943986883) (lf 7449960551) (lf 2214830101)) (node (lf 56628003282983) (lf 16040714443) (lf 3293443) (lf 56628003282983))) (node (node (lf 319495) (lf 7583703087) (lf 139103053717661) (lf 12482723847)) (node (lf 14295474325) (lf 139100906021037) (lf 1117020816129196200) (lf 131953610063926)) (node (lf 2214846487) (lf 128107132035269) (lf 1076488969238724782) (lf 2214846487)) (node (lf 8486285992611741450374) (lf 16174948553) (lf 3277079) (lf 8486285992611741450374))) (node (node (lf 1286289) (lf 12685090965) (lf 17248805073) (lf 10201735192)) (node (lf 118209782210711) (lf 5033730115) (lf 68727060930667) (lf 131954818023496)) (node (lf 2214846489) (lf 129206375243971) (lf 9445818464106941382832) (lf 2214846489)) (node (lf 32438747504683) (lf 50583239688212) (lf 3277107) (lf 32438747504683))) (node (node (lf 1695903) (lf 104465886920854) (lf 6913024035) (lf 2031761)) (node (lf 828750302635278472) (lf 117111747289283) (lf 139104127639725) (lf 126458467762266)) (node (lf 11208532131) (lf 14832738507) (lf 141304224522429) (lf 11208532131)) (node (lf 3288703019) (lf 50583642390554) (lf 3252619) (lf 3288703019)))) (node (node (node (lf 1597603) (lf 11879702699) (lf 14832853197) (lf 15704563818)) (node (lf 1237139) (lf 103366643761306) (lf 132506789404873) (lf 126455112319016)) (node (lf 6241361941) (lf 127008023060679) (lf 7449927727) (lf 6241361941)) (node (lf 56628540203047) (lf 8781650092566125297862) (lf 3195149) (lf 56628540203047))) (node (node (lf 1368199) (lf 132503030849705) (lf 52232909938719) (lf 14362402902)) (node (lf 30238650343447) (lf 1135011022429847708) (lf 495455339820105770) (lf 116560715481146)) (node (lf 10805829787) (lf 1044945627757707400) (lf 508967238280806448) (lf 10805829787)) (node (lf 26391030841352) (lf 1745091) (lf 3211553) (lf 26391030841352))) (node (node (lf 1679533) (lf 12349374612) (lf 140752388325584) (lf 12483436602)) (node (lf 1253401) (lf 13624713411) (lf 68726792478797) (lf 119860995244116)) (node (lf 10805829789) (lf 129207314768067) (lf 141303956185273) (lf 10805829789)) (node (lf 10994736874783114616866) (lf 120960574849172) (lf 3342663) (lf 10994736874783114616866))) (node (node (lf 270353) (lf 101717107875993) (lf 7248560164) (lf 100065759117336)) (node (lf 50031738724379) (lf 954875284410613892) (lf 1135039063399415980) (lf 138553095848026)) (node (lf 1351717) (lf 15906513101) (lf 139104060407996) (lf 1351717)) (node (lf 11879686315) (lf 14832853147) (lf 10201636888) (lf 11879686315)))) (node (node (node (lf 303109) (lf 12819226795) (lf 139103053766861) (lf 2031749)) (node (lf 46731190542357) (lf 4094124061) (lf 128108608430249) (lf 138549740404776)) (node (lf 14832345243) (lf 8486466157489704943750) (lf 132507192058063) (lf 14832345243)) (node (lf 127004935774371) (lf 12396576851988690042896) (lf 3326221) (lf 127004935774371))) (node (node (lf 110512261243017) (lf 1080961228892078224) (lf 6376054815) (lf 15704342535)) (node (lf 47832446984211) (lf 105015844192414) (lf 130307900137643) (lf 128655343566906)) (node (lf 10671579287) (lf 58829979623499) (lf 132507192074449) (lf 10671579287)) (node (lf 128104447385737) (lf 1761427) (lf 3326245) (lf 128104447385737))) (node (node (lf 9961593105864873607174) (lf 3691397158) (lf 140752388227232) (lf 14362484822)) (node (lf 88520954929301) (lf 1663171) (lf 7584194605) (lf 16644735060)) (node (lf 1335331) (lf 5436448837) (lf 16712007864) (lf 1335331)) (node (lf 129205167038635) (lf 5839044630) (lf 3293515) (lf 129205167038635))) (node (node (lf 1319057) (lf 16711622825) (lf 1892455) (lf 119856968712216)) (node (lf 10404224882845128286226) (lf 56629748359235) (lf 1957999) (lf 138553901154406)) (node (lf 11342749859) (lf 8707854109071898132676) (lf 17249018097) (lf 11342749859)) (node (lf 11879686309) (lf 14698504347) (lf 12214902838) (lf 11879686309))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x123a386c17f04ad 0xb5c260470f833e 0x1c4e2d1805e8e23 0x17c2c385f30b45) (w 0x13b402c4715800a 0x5dc23b471789de 0x160c2f885948e33 0x131a38dc005009a)) (q (w 0x160c002471d86ae 0x140628084828b07 0x165e02685890b2d 0x88c0ba45a38b46) (w 0x8241b880588e3f 0x1c5a390c4c30992 0x107c02c47238562 0x1c9e05d82608e4b))) (q (q (w 0x1ca61b881fd00b1 0x12d2395c22700e5 0x12da396c46509a6 0x1322397c465099a) (w 0xe4c395473183ce 0x83e10781d48e57 0x16242c384670009 0x1cce23184768b13)) (q (w 0x156239ac2e908f1 0x1ce624a87378afe 0x184430e82330c32 0x9d4136473b8322) (w 0xfaa39fc61d0e7b 0x61c39f47418806 0x1cee059873b0bfa 0x1cec00f801b0371)))) (q (q (q (w 0x17062f785c08e77 0x120239fc46308f1 0x9fc2af43038606 0x8400f84788e87) (w 0x1d1e308874588c6 0x18743a4c743093a 0x9b239dc73b0bf2 0x1d360d1874b84e2)) (q (w 0x6d23a7c49d0e85 0x1d242fc801f0036 0x15a20dac61d0e76 0x9d4135473b8542) (w 0x1d4613a855c8e93 0x118c24247538af6 0x1d5e15682928eab 0xb0a2d9c5f30b65))) (q (q (w 0x129c3a147598292 0x16c62f885b08e87 0x15623adc31707cd 0x13cc02c475d8942) (w 0x1d8624a85588ebf 0x122a3b1c22300e5 0x8cc0dc4765862e 0x1da60d1848c8ecf)) (q (w 0x118c3b5c5050905 0x1dbe23184808edb 0x13c43af47718a0a 0x1dce13a855e8ebf) (w 0x164602f85910b51 0xa842d4c4db0acd 0x1dde18284808eeb 0xe8c1bf477988d6))))) (q (q (q (q (w 0x1d1e24a87468747 0x15723bdc2810abd 0x8cc162477d8502 0x1e060d4826c8eff) (w 0x1e0e223831307cd 0x151a3c2c19d04d9 0x122a10dc5510436 0x10843924787862a)) (q (w 0x1e261bc82f68e4b 0x1e2e29081a70919 0x1e361dd83b30861 0xbda3c7c1a30391) (w 0x17623c8c2d706da 0xcfc38d45d98be2 0xfac07b80fd0682 0x7460e881d307da))) (q (q (w 0x15920e9c2e908e9 0xc141ed479389a6 0x160e2c285828f2b 0x1cca2c2c5950099) (w 0x120a2cac1770996 0x2ec1ef47978a1e 0x7cc0f882c48f33 0x168e2d1805e8f37)) (q (w 0x11d22c3c5f30b0d 0x1e7e232879d899a 0x11d23d0c4d30acd 0x135623284d505d6) (w 0xc923d1c57d0ae1 0x11d2171c2e305fa 0x9d412942e785ce 0x1e9e0d985348f4b)))) (q (q (q (w 0x15d23d4c50f0901 0x6a424947ab8832 0x156e13f855a8f5b 0x41a3d7c27904d9) (w 0x9e43c747b18786 0x14d23d9c08100fa 0x2ec1ee47b58466 0x6de11981b68f6f)) (q (w 0xa0432987b70c9d 0x197c219844d0ea2 0x1ee6337844d0aba 0x65623181950905) (w 0x19643ddc2e90791 0x1efe2ac849b0f7b 0x1dac33584a10f79 0x194c328819108c6))) (q (q (w 0x1efc332875104fe 0x1134337855d0ab2 0xce2226c65d0806 0x20c03e83170936) (w 0x33413d80ee8ed7 0x3c23dfc07f00fa 0xecc22647c1815a 0x128c2ac444d8f72)) (q (w 0x1f0e05983dc8f73 0xf122d2c5a500bd 0x1dba1e2c013002e 0x15ec22f47c5860a) (w 0x1f2626d85648f8f 0x19cc3e5c57f0cd6 0x1fc22f84030cde 0x15523e6c44d0106)))))) (q (q (q (q (q (w 0x10943e647cf88c6 0x10c43e3866e8f9b 0x1fc02780510f9a 0x1064028c44d0106) (w 0x197c1dd80508863 0x1f1e182877080a3 0x1fc22f84030f95 0x1f2e339844d0106)) (q (w 0x1f2a3e8c2330a75 0x17b42d744318862 0x30e02f80c30b4e 0x16822d3c2d706b5) (w 0x119437c45a18be2 0xb7c1ad45af88c6 0xdc3b1435b8802 0x1f2e120825e8ec7))) (q (q (w 0x2c23e9c2a10d7d 0x1f5612b8253024e 0x1623ebc1490581 0x1623ecc4290856) (w 0x1caa3edc42f085a 0x154c24047dd8576 0xafc03682bc8fbf 0x15402984f8857b)) (q (w 0x1f860d4826e857f 0x9a23f1c2410511 0x15c27b47e58346 0x47439044f589ea) (w 0x120a27bc2990522 0xe6419c47e788c6 0x1fae26d85348fd3 0x7123f6c29b0acd)))) (q (q (q (w 0x120c0bb822b030e 0xa423f7c4770a6a 0x5cc14847f183ce 0x1fd60f282908fe7) (w 0x153a2c3c5870009 0x16723fbc54906ee 0x7aa2cec04d0bd6 0x168402f41eb83fa)) (q (w 0x13a4275805880bf 0x1fe601f80f08b43 0x124a3fdc03f0671 0xa43c847fd8632) (w 0x169e1b685a68f23 0xbe20c2c0270309 0xa417942f98052 0xbde01482f685e7))) (q (q (w 0x8f20d7c037035d 0xd406a423d8102 0x6b601b81ac81ab 0x342069c03501a5) (w 0xe439540d1806a 0x7be0f7820e8e57 0x102021c0330085 0x1fc0ae40418066)) (q (w 0x83e040823e82bb 0x2c2040c0810475 0x20c1d840b1804a 0x11601980448477) (w 0xc7211fc02905e9 0xe418d42f58072 0xc7601c831e8637 0x1eca18fc0290f11))))) (q (q (q (q (w 0x7405043b1893a 0xe8603d83a08143 0xe7a00dc01b0079 0xc4186403d80f6) (w 0x6660178198861b 0x5f20cdc02f0335 0x74051417d803e 0x28e03b8152803b)) (q (w 0x15520a9c0390fb9 0x162c002439f88ca 0x16362c680048b17 0x132002c58f0009) (w 0x1664026458f8b36 0x1362cf804c8b33 0x92a2cdc5cd0495 0x173c125459f8b96))) (q (q (w 0x17162f885c48497 0x16ea2cfc5f10b3d 0x17cc2ed45bb8be6 0x16ae2f785aa8b97) (w 0x166a2c5c5ef0b15 0x17b42c6459b8bde 0x163e2f6858e8b1b 0x122e6c5eb0bbd)) (q (w 0x174c2df40058bd6 0x1362e9804c8b7f 0x6201ac0350031 0xcc00c406b80d6) (w 0xde01b80188067 0x6201cc0390031 0x1a400c406780ce 0x173e312801880d3)))) (q (q (q (w 0x622e9c6390031 0x18ac00c45db8c62 0x17ae31e80188bbf 0x622f6c6270031) (w 0x190400c45ef8c66 0x17ce32480188be3 0x62312c64d0031 0x18d400c46278c5a)) (q (w 0x18b631b80188c57 0x1ca00cc6450031 0x3c039400d801a 0x460088072801f) (w 0x6e03a802b0035 0x102021c0230085 0x8c02240418046 0x8e0118032808b))) (q (q (w 0x174a019c5f50b9d 0x180c2ed40738c1e 0x173e2fd85de80eb 0x17b22e9c6130bd5) (w 0x18142f745db8bee 0x17ae30b85f08bbf 0x18922f6c61f0be5 0x17fc31345ef8c46)) (q (w 0x17ce304862a8be3 0x622fac60b0c59 0x5ec39940198c36 0x13040fe84c88bef) (w 0x180e24d855e8bf7 0x95c12a82050309 0x13f230bc0a90c1f 0x124a311c4c10bf6))))))) (q (q (q (q (q (q (w 0x185a312c039006e 0xbbc31146178026 0x2ec35442ef85ae 0x1f402246278cfe) (w 0x18ae0a380d0808b 0x18b629e85410981 0x18c6013802504ad 0x18ce26d84d30e01)) (q (w 0x11d231ac46508e9 0x18e62d7863789a6 0x122a31ec46b0f2d 0x16842614641892e) (w 0x69c249464583ce 0x88411281748c93 0x1e2626986ac8c9b 0xb123cbc1e709ed))) (q (q (w 0xbac1e447b38542 0x3400780728fbb 0x1572330c6610022 0x126c2ac47ff84f6) (w 0x3f607e871a9003 0xc6a401c2410aa9 0x11ac2aa48058726 0x20262ec8584900f)) (q (w 0x1f72405c0cd04d5 0x1c5c2b947dd880a 0xca601d8328901b 0x203e008800d006d) (w 0x1b9a408c0bb0ce9 0xba423e481388ca 0x205e2328702902b 0x162240cc17303d1)))) (q (q (q (w 0x125c3b2458988d2 0x206e17483248ecb 0xf6a40ec09f01b9 0x143c37e481f887a) (w 0x208e04383dc9043 0x173a412c00f0bd9 0x163c2f44827801e 0x90413044138826)) (q (w 0x17de27285f68bd3 0x124a414c1a504d1 0xd741f8482b8356 0x1454181482d87da) (w 0x20c617e83da905f 0xb5e16b836d05e5 0x62e237818b0905 0x1cca1b6c1910f95))) (q (q (w 0x1e9e3b684db0f4e 0x20ce01e804d0bcd 0x117a41ac4250ae9 0x118241bc07f0106) (w 0x20dc03f8083089a 0x20de174879e889b 0x20e603d80790a71 0x20ee16d838d0635)) (q (w 0x8ea40dc03b1035 0xe2c1b98559065e 0x10941eb846108b6 0x8bc162438b8af6) (w 0x20fe18083da907b 0xa6012802907ad 0xd2420c5190919 0x1402421c00f0022))))) (q (q (q (q (w 0x16f40be450188d6 0xd9408c88458b3a 0x159c41c81f302c2 0x1d143b687a70aca) (w 0x118c26d873308ea 0x9d413447458a0a 0x23c15d80d08f4f 0x211e13a873d04d2)) (q (w 0xe2e09181270715 0x115c230813d02b9 0xe2c02c8377027b 0x10942b885750412) (w 0xa8c1b088328717 0x20ce2b38565054a 0x136c41983850f69 0xa940a882cc870b))) (q (q (w 0x8cc1c2853a859b 0x87c0f5438589b6 0x7520f5c293052e 0x11620b3c21302ce) (w 0x7ec14c4213826e 0xb5418e48498526 0x21361d783389097 0x1f6c02c837b0ae1)) (q (w 0x162427c2af0562 0x1c52428c2b3056a 0x1e62429c3090616 0x128419d4855860a) (w 0x2166056825490af 0x136c00c485b8502 0xbac172871a90bb 0x218624d831a90bf)))) (q (q (q (w 0x174a431c48d0926 0x53422c48658e8a 0x2196432801890cf 0x160a434c2830ab9) (w 0x1eca435c46708d2 0x64412f47b38466 0xa560a1829490db 0x21be2aa84710791)) (q (w 0x15923b2c5190ec9 0x794261486f90de 0x21ce150856690e3 0xf2a41fc43d107d) (w 0xf2a43ac119022a 0x21d41638113021e 0xd7c1b083c8821f 0xb2c08882c48227))) (q (q (w 0xb3e16783428223 0x17421a1c40f0ac9 0xebc19d43618b1e 0x21d6288805e8ba3) (w 0x1cba43bc1ad0925 0x126c43248798a06 0x21ee2bd857490cb 0x157a43ec2e50b15)) (q (w 0x4e406a487f893a 0x220e11382c29103 0xa62442c21d0985 0x1ce430d488783ca) (w 0xb140c882330c26 0x96413f829b0b9e 0x24003802704ae 0x184e2ff80250016)))))) (q (q (q (q (q (w 0x187a30dc4070795 0x184e2ff825f0c26 0x962444c4070ad1 0x2ec131488b8536) (w 0x223e1568258911b 0x17d2448c025004e 0xebc30288550776 0x242ed85ff08ae)) (q (w 0x182a302c00b000e 0x6443028441111a 0x1d842e785db0ba6 0x187c13f82810afe) (w 0xa4304840700e6 0x1d444885ef0806 0x2400586130482 0x9c12b85ff000e))) (q (q (w 0x22442f78569004a 0x2c309824100ea 0xa6c2ff80070012 0xa6012802704b2) (w 0xa6c01485a90031 0x17bc012802704b2 0x184c12080751122 0x1c004800b0bfe)) (q (w 0x9e1228554804b 0x6ba014c2110589 0x86411e40738446 0x68c3f281c50423) (w 0x17fe2bd8570838b 0x18161aa851b0981 0xc92304c43507b9 0x894442460b85fe)))) (q (q (q (w 0x1d1400c4613835e 0x182e01d860a8c3f 0xf723b0c3051035 0x3ec09a481b886e) (w 0x206e05c881a910b 0x342448c57b0ab1 0x9d42f64893827e 0x2400380250c62)) (q (w 0xa8c2b340078016 0x1494438400989ca 0x9e425185608017 0x18c6067826a804b) (w 0x1c6e0bd81790e35 0x22561ef838907b9 0xad42bd87d90ae9 0x1c27780330e2e))) (q (q (w 0x96413f8184912f 0x18942e9489984aa 0x17b244dc4ff0a0a 0x47c0844897912e) (w 0x226e003889a823f 0x1c8a44ec37b05e5 0x1c38b4723800e 0x1c8600387208e2f)) (q (w 0x1ca202cc00700b1 0x1c3924729800e 0x1d7e003875e8e4b 0x16823eac0070fa9) (w 0x1c27b45a1800e 0x1f6600387d889ef 0x18923edc0070fb5 0x1c01c4625800e))))) (q (q (q (q (w 0xde00380368073 0xd2035c00700d5 0x1c0334035800e 0x1a6003806880cf) (w 0x19123cbc0070f2d 0x1c4074645800e 0xe2e003838a901f 0x210a406c0071019)) (q (w 0x1c4284843800e 0x1e003884e90a3 0x1f52427c2310b45 0x1ae244fc2570126) (w 0x1a02450c6e506da 0x97c13081910176 0x51406848a39142 0x176a452c26904da))) (q (q (w 0x193c0078011001a 0x18ae04b862a8bb7 0x2a605480af0211 0x193e01382430b15) (w 0x229e010801f08f9 0x3c00680110be1 0xad42ba45f18ca6 0xac43af46538e2e)) (q (w 0x15ca454c5750ae2 0x10ac3ec875f055e 0x4ac02c475f9152 0xa0402048ab86fa) (w 0x1c7c27b48ad84fe 0x16227bc4bb040e 0xaac02c471f8412 0x22c612988af8552)))) (q (q (q (w 0x95c12981270e3d 0x1c7e0f384c6824f 0x9aa459c0150161 0x12d245ac26d00e6) (w 0xab414848b7899a 0x22ee15086a09173 0x19aa45ec5c30331 0x212c19d48bf8e8a)) (q (w 0x10cc22c48c18672 0x352461c08300fe 0x231607880ef011e 0x19ca125c58d0495) (w 0x19942c6c57b0e8a 0x23262038564918f 0x11da465c40b0ac9 0x41414b48cd89a6))) (q (q (w 0x95c04787d4919f 0x234e234817c91a3 0x13c12a83c30161 0x11342bd866e91ab) (w 0xefc058825891af 0x19943b587bc91b3 0x11342bf866b0b1a 0x11642208661080e)) (q (w 0x19432f80510cde 0x20c03f806300c2 0x1d9a028c8d70ce6 0xbec1ed458d8076) (w 0x19bc21888c30672 0x146028808300fa 0x144337849b118d 0x19ba028c7bb0cb2)))))))) (q (q (q (q (q (q (q (w 0x146028866b0afe 0x196605c843f07b9 0x22fa3b3c29b11a9 0x235c339866f0afe) (w 0x9d43b382c48ed7 0x1442038661078e 0x19cc030806300ca 0xec4328823311ae)) (q (w 0x15fc335876b0cca 0xf0401943b18cde 0x414058825902e2 0xa8432b82930522) (w 0xec416185a90536 0x1984337857f0cd6 0x13c0328051080e 0x19cc1e3806300c2))) (q (q (w 0x5cc14c403391ae 0xcc226404f8586 0xcf426584c08067 0x213a028c3eb0aca) (w 0x3cc14943b1845e 0x1cec1f6829b0cae 0xb0c33084071112 0x18403287bf0882)) (q (w 0x10cc46b867300c6 0x10c4041803308b2 0x1f0c077406380fe 0x1f603f807d0502) (w 0x197a226c27b0abd 0x1164219806300fa 0x1fc01984310106 0x10442b440338cde)))) (q (q (q (w 0x1f3432e4063854a 0xecc32e407d8066 0xed422544318066 0x116403080650862) (w 0x1f404180330cba 0x139c2b8403380fe 0x19628187b480c3 0x1f623181910905)) (q (w 0x61203fc4df0b09 0x5dc129408382de 0x11943d084770536 0x212c19c443189a6) (w 0xedc17944e790ae 0x58423b465187ae 0x5bc3ea465788d2 0x2b412c465d8026))) (q (q (w 0xa9e1b082a68cbf 0x6121b0c2ad0aed 0x9f412b466582e2 0x22d2337c0ad0cd7) (w 0x19ce3ea88d10026 0x1d9e066827304d9 0x1d8a3b5c00f101d 0x3c31247638066)) (q (w 0x1ef6019800d0022 0x1ef23dfc0951125 0x442e947878f0e 0x1f36019800f001a) (w 0x1ea2407c21d1031 0x119445b47a988d6 0x212e01888529033 0x193a38dc01f0e35))))) (q (q (q (q (w 0x1c4294464f8aa6 0x46c02c45278a4e 0x12cc31c45298066 0x213e1d988d88c73) (w 0x8943b5c0330ed5 0x224e0a2872a90a7 0xcdc19c837305ed 0x4400685ee916f)) (q (w 0xcca45fc033001e 0x68413448c3894e 0x23562318474918f 0x210e019800d1085) (w 0x123246bc4db0d81 0x143c03e48d990c2 0x23760cf81c691b7 0x20246fc08d01fd))) (q (q (w 0x8ec22b48e183ee 0x316062806691c7 0x70601981c10081 0xe642a344e789ce) (w 0xfc19a48e58996 0xa8c11882c491cf 0x23ae080829691d3 0x23b61c682db06b1)) (q (w 0x194e01986530ae1 0x131c260822103d1 0x108c213805883d3 0x224c24644278066) (w 0x224e019826d091e 0x209e0198011104d 0x23be01987170985 0x814478c12b056d)))) (q (q (q (w 0x22be01988ae91e7 0x8ea47ac57f0eb9 0xdd622d845f06ea 0x209601980111049) (w 0x21442b9820704b1 0x119446648f78066 0x23e60918858919b 0x4400780390921)) (q (w 0x23ee019876b001a 0x125c28f83150921 0xa440a0811e91fb 0xcc391411f852e) (w 0x1c5e01987168e47 0x162390c0330e41 0xcc39540598066 0x10e01980428e57))) (q (q (w 0x1ca2020c0330081 0xcc39247298066 0x168601985a08e4b 0x54a3ecc0330fb1) (w 0xcc3ed41538066 0x4601980108fb7 0x3a006c0330019 0xcc3cb400f8066)) (q (w 0x191601986448f2f 0x20321c5c0330715 0xcc428480d8066 0x1e019800690a3) (w 0x1d7a454c0331151 0xcc458475f8066 0x49e01981269163 0x22aa456c0331159)))))) (q (q (q (q (q (w 0xcc27b48ab8066 0x90c0c4825e8067 0x13de21a87948313 0xf5a3afc57d0ebd) (w 0xdc427e48ff85c2 0x1cc426187230412 0xac415780589203 0x240e05782588563)) (q (w 0x96222dc54508b5 0x3a2a2c1810566 0x201424741e383c6 0x13c44284805891a) (w 0x94a278c5750ae2 0x10b4428490582fe 0x157a216c5730ae2 0xf0c2e9427984f2))) (q (q (w 0x17ec40745d38782 0x68c13645fb8992 0x24260558254920f 0x152a43ac51310e9) (w 0x243628e890b846e 0x2c4487c0530309 0x8ec22c49118faa 0xadc02a81230256)) (q (w 0x71c0ff823c9227 0x3c2fa423d8392 0x1f9248ac011001a 0xd5c0f4491784e2) (w 0x149429188429233 0x20760a8881c9237 0xe540a48227001d 0x247e10c854c923b)))) (q (q (q (w 0x124c28f8521001d 0x3f607b80fc9243 0x2372491c3af08bd 0x13cc2b948dd82fe) (w 0xc1419144f38566 0x1bfc20386ee8647 0x23ae45788ea924b 0x249e26184e90b42)) (q (w 0xe5a494c37d0981 0xbdc11f83730656 0xcbc22b492b876a 0x10041468576925b) (w 0x24c61588576925f 0x115a499c92f0692 0xbdc1b989330b02 0x24ce1da8443002e))) (q (q (w 0x24d638f8527072d 0x24d249bc79f0df1 0xdcc195849b0886 0x5c17b8791047e) (w 0xc1436749339266 0xed449949358df6 0x24e613f82529267 0x115a482c27f1209)) (q (w 0xbdc1b9892b0a7a 0x110c00b89330f22 0x208641087029257 0x24ce38186390e15) (w 0x11d2495c3b51255 0x1d14360493b8c66 0x1bc03882c0927b 0x5d2495c92b127f))))) (q (q (q (q (w 0x25060078763043e 0x250e0a481410801 0x5c11f49419282 0x19242d78478928b) (w 0x5dc00782270982 0xb843c889431282 0x24ae49589450656 0x2506113821f0985)) (q (w 0x1c2249bc9370df5 0x25163198705099a 0x24aa4a3c1e102e9 0xb5411f492b876a) (w 0x15c15b432b8656 0xdcc17c494980aa 0x1d1438342f9865e 0x252e3198566865f))) (q (q (w 0x2536382879d0e11 0x253e1e083c300d1 0x16bc381879d0e0d 0x2546495894e8f3b) (w 0x254e1e083c300d5 0x25443c889430581 0x14060c8850092ab 0x255e1e183c10bd9)) (q (w 0x25662f5879f0031 0x256e2218011001a 0x255c25083c1047d 0x21942f7495d9256) (w 0x21961e183c1047e 0x219243bc49d10ed 0x2196495895712ba 0x2574497894312b5)))) (q (q (q (w 0x21944a8892b05c2 0x952432c9550f22 0x119431b492f84fa 0x21961da88648c6f) (w 0x1a4a4a8c3050f51 0x1ef2450c6a71142 0x89c26049558a56 0xbdc02b81e892af)) (q (w 0x255c4a987910022 0x1bf24abc7911286 0x255a197c70b065e 0x255e4958865076a) (w 0x131a4adc3c300cd 0x1a24aec401051e 0x14b2388c2270e22 0x1ac2f684a10936))) (q (q (w 0x13041ca8011047e 0x250c1e1895d0e22 0x255c432892b0f22 0xf0418f4711876a) (w 0x89c48f48658e22 0x1c4420a8864923f 0x219613982568e23 0x24ae35c80bb0cf1)) (q (w 0x9624abc27104ad 0x162095c1290256 0xd54296495f8836 0x77c4b0c4c3098e) (w 0x86410549639282 0x105417b4965843e 0x110c1cb437986f2 0x1bec2878700872f))))))) (q (q (q (q (q (q (w 0x141428186f8882b 0x107418f4415882a 0x185c44080ec92cf 0x18dc385461781e2) (w 0x84c08346378e06 0x69442142138802 0x22061358269006a 0x9bc13482730c55)) (q (w 0x125c3d189328c57 0xb841da831f047e 0x1bfc3ca86d28f47 0x111449649698dda) (w 0x25b60f184c292d7 0x7a428d896b03c5 0x15c26084c70c5a 0xc7c17b823f0f22))) (q (q (w 0x1aba316c7a3076a 0x16bc23a47a38e8a 0x18de170863692d7 0x187a4b7c06d0a59) (w 0x3445f87cd001e 0x130411084c68c3f 0x78c1ca8400917f 0x11141094971820e)) (q (w 0x131c0f4897112e7 0x1e4402a80570982 0xf0c18f82f705f2 0x1a1a31bc637076a) (w 0x25d637586b10f6e 0x1ef63de86490c49 0x25d24bbc2410d61 0x1934315824d118a)))) (q (q (q (w 0x1ef44aa8853129e 0x1e741dd84330786 0x1c4417084510886 0x15c419585770c5a) (w 0x41c200823f0662 0x259c1e182f700aa 0x41e31b83b50f22 0x1304263897103d1)) (q (w 0xf0c31b8967020e 0xbdc02b80550f22 0x1e4402a8973076a 0xed41e182f705f2) (w 0x253a083c63712ce 0x694137462b8c9a 0x18b6137876b006e 0x117231bc27104a5))) (q (q (w 0x14fc22e464d826e 0x1934200479d8a7a 0x4fc200464d888a 0x25401a4971828e) (w 0x25e60648842812b 0x2c217ac2f507cd 0x25ee12c82530502 0x25ea4bec2330fd5)) (q (w 0x8a430f497f8786 0x25cc10985270886 0x5c40b78013098e 0x2524107897f030a) (w 0x1e4417b805700aa 0x128417c8711063e 0x41c11f849b094e 0x6ae0d582688427))))) (q (q (q (q (w 0x1f2109c3b50425 0x1a7c35989818a0a 0x187a4c1c6ff0e12 0x2616034806b00ce) (w 0x17fa4b8c97101a1 0x41e083821312ce 0x1ac26088bf0a59 0x251c00742138e3e)) (q (w 0x40c2228400928f 0x261e38f85ec92cf 0x1a4436d88db0d49 0x236c35349898db2) (w 0x236e37286930dce 0xd841e189871265 0x262e17081070f22 0x41c3c883c3130d))) (q (q (w 0x7841fe8298930f 0x24b42218959001e 0x261c24b82e10b02 0x1c443c883c312ce) (w 0x8fc4c5810706c2 0x24b60bb847c8b03 0x120a4acc1730925 0x105449b8229030e)) (q (w 0xe5c30f81e1041e 0x261438f85af0a4e 0x126c1e1836112ce 0x15c2c084a1094e) (w 0xbdc11f82f90656 0x41c388879105c2 0xa62083c3b5063e 0x140c384420f83ce)))) (q (q (q (w 0x1ac03389548453 0x126c11f42f780d2 0xc7e0ed817485f3 0xcae4a381a7001d) (w 0x16061c883950925 0xa62388c5030a69 0x6b42c049378206 0x116e22d8458928f)) (q (w 0x1a8a083c3c1020d 0x1ad434786cb06da 0x1a440c886a492ab 0x262e457897a930f) (w 0x1c0a4c6c3f71091 0x424c7c6fd0f52 0x105c4af435386a6 0x1fd64a087f492bf))) (q (q (w 0x2092438c51d10e1 0x25040a48991801a 0xaec15c800e9327 0x1b4c18286ec932b) (w 0x100425f8296932f 0xa5c0f385ec9333 0x168a4cdc3c30782 0xd7c1d0499d82a2)) (q (w 0x184a192c325064e 0x179c192432782e6 0x6944b043258b22 0x12020d2c613064e) (w 0x2ac12d432788da 0xe86063803484b7 0xd6e037844506b5 0x11b638488730d81)))))) (q (q (q (q (q (w 0xb3a309c95f08ad 0x7cc08c83871012 0x18e43d0872d06ca 0x13c20f9c793119a) (w 0x11d21b2c4190afa 0x1992404c2eb09c6 0xd441bf41f983f2 0xc401784848ccb)) (q (w 0xdfe20b837e8063 0x162466c4e906a2 0x1dc165496183be 0x145c3f3407780f2) (w 0x41c4664079831e 0x4044b0418f89d2 0x258645782930522 0x209a4cfc8510aed))) (q (q (w 0xfe438f4827801a 0x1c7446782970bda 0x20921fcc95f03be 0x79c43882970206) (w 0xf044ae85ed06aa 0x22bc4b083f90786 0x1c7639d86c287f3 0x25841fc84431325)) (q (w 0xb4a0c7c3af031e 0x91c2c582e50612 0xb4e23185550492 0xd1c1c385150901) (w 0x17841dd86eb05a6 0x138c208804d0b32 0x63c36188730e76 0x191c30e83e90bee)))) (q (q (q (w 0x1c2c231869d0cda 0x1bf425786df0966 0x14541858480831f 0x63e1da818e85a7) (w 0x19b430e81f3131d 0x7ce37e87030a1e 0xd941f4870b031e 0x404457899a831f)) (q (w 0x7cc0c785a109d2 0x21ca1a3c70b07d2 0x1c2c0c783f98996 0x63e1b283470d86) (w 0x82e0ef81830415 0xd401b874b0585 0xa5c0f3821f12b6 0x16408083c10786))) (q (q (w 0xd1e4b088af0416 0x82e15482390415 0xd1c0de81c31161 0x70e1d688cc837b) (w 0x6f60c78107037a 0x131a1a3c8eb00b1 0x1c7a257c34706a2 0x48c22e474b86a2)) (q (w 0x48e080895f1332 0x116a22ec51d12d9 0x116e302896d02ae 0x116c29e853f08ad) (w 0x14f600b891888b7 0x1176302845d001d 0x16422d83c30bd9 0x13ac105445b8386))))) (q (q (q (q (w 0x150c09185a08417 0x10cc10581bd0a82 0x1e742614123831e 0x83c0f3845d0276) (w 0x1641e181010bda 0xf0408381c312be 0x150c2758612837b 0x5f423c45418a82)) (q (w 0x16740af85bd0c0b 0x21cc03185ed09c6 0x18740d883c10786 0x1b4436f82e90cda) (w 0x7b60f686c3094a 0x1c2c0c786fd08c6 0x257c22d45ed8246 0x17b422dc53d020e))) (q (q (w 0x10cc2a081230866 0xba44994123876a 0x14f41da86de8a7b 0x63c25286d10246) (w 0x13a408381c28247 0x1bac22081bc8387 0xba423a84cb0f2a 0x82c25286d108c6)) (q (w 0x11040f6845a837b 0x11d426587950dd6 0x118c25286d105d2 0x1c2c36f81bd0dbe) (w 0xed4091818f0dfa 0x48c0f9870a8247 0x2c2091c36507d2 0x1ec4200418f8026)))) (q (q (q (w 0x7b610f8292837b 0x7ce0c28171095d 0x1bb2105c4e90e95 0x1b821b2c6e90e8a) (w 0xcba220c6dd0e8a 0x79c0ba445b8246 0x24bc05587168a7b 0xeac33245418aee)) (q (w 0x106432988510ada 0x2ac0ad87f88bdb 0x17b42bb466d84fa 0x41e20c8717020e) (w 0x225c20084bf02e9 0x9640dd80a70236 0x1544cf82b504a6 0x18dc4ba84330782))) (q (q (w 0x19b408340a7856a 0x1c0c26687ee8377 0x1414231845b0376 0xfc13e86fd0e0e) (w 0x6ee09184a90956 0x11dc1dd8177014d 0x41c02a899f0996 0x116c25484ab0832)) (q (w 0x6ec37e812308c6 0xb3c2e685bc814f 0xd7c3cd838302fa 0x263c0ca84b50a66) (w 0x118c358847508ee 0x1c0c26686fd0a0a 0x5dc1e187d4820f 0x1bf42318477076a))))))))) (q (q (q (q (q (q (q (q (w 0x41c1388703099a 0x6c438381bb014e 0x29e09184ab07d2 0x15ca083c7170aed) (w 0x233a091c41f0562 0x1c8c2ba41bb83be 0x28a167c7170842 0x30442540a3825e)) (q (w 0xd7e1b686b0825f 0x107e4c387cb0d49 0xd7c37e44218d6e 0x1541be81bc86bf) (w 0x116e1a88928837b 0x2172254c8030d5d 0x235a25fc00d001e 0x16f62b285690542))) (q (q (w 0x173609d814501dd 0x17b639081fb056d 0x1a623cec3550c45 0x1ec637c86ad06da) (w 0x1bec357836d0d35 0x1b043da868c8fdf 0xfd422d86228ff3 0x116e28786da87eb)) (q (w 0x1dda412c50f0d99 0x5bc01b485d8b5e 0x94c0bb873490e3 0x1d841b68676919b) (w 0x1a2c3cc86748ec3 0xc1420f877d0ec2 0xdb4353441f8afe 0x255420f87618d26)))) (q (q (q (w 0x15fc25083bb0ea2 0x121220fc0a70946 0x1ad43ccc191060a 0x1a8435c868d11d7) (w 0x15fc2518751083e 0x29c23184a10776 0x2b41408616883f 0x107e1da841e8c2f)) (q (w 0x1df435e82411145 0x15fc1dd87510d56 0x29c20f84a30d2e 0x24662188700883f) (w 0x95a494c2750e8a 0xb02497c1770136 0x1cf43d381451282 0x1d1423641a5834a))) (q (q (w 0x12a2499c1a50996 0x118c49989558e8a 0x24ce053841f127a 0x130c3ce81fb1225) (w 0x13fc23684cb1292 0x24d446685550fbe 0x118c37486dd0d9e 0x29c499827f094e)) (q (w 0x24a20fdc745083e 0x16bc4aa80a7083e 0x7ee20f893d03f6 0x260c3da84cb0349) (w 0x1c2428280a70d3e 0x19438241a5883e 0x129c34f81a5128a 0x29c28287c50da6))))) (q (q (q (q (w 0x7ec376841f0e12 0xd439e41a58776 0x11b605988b483f7 0x13f20d2c3b50349) (w 0x1bc4b7479d86fa 0x244e28287088fbf 0x24a636986ed0f8a 0x1af21ccc39910cd)) (q (w 0x107c37d84db10e6 0x13c20d2c1a50dfe 0x107e2bc84f30e4a 0x1a2c392c4631005) (w 0x196266806490cf 0x6f2499c4cd0f69 0x21441b883770c9a 0x15ec20c87ab0ae2))) (q (q (w 0x29e0d280a7037b 0x2c20d2c2830abd 0x2392141c0910236 0x1f14191847509fe) (w 0x1f52191c46305d2 0xf0c1e088a510e2 0x9d413f89828fab 0x15fc0538558914b)) (q (w 0x153c275852e91cb 0x1bc03684e70aa2 0x115c092895f02ba 0x139e2bf83af08be) (w 0x215c19c82d506f1 0xebc491845701ca 0x110436c43798afe 0x118c472895490af)))) (q (q (q (w 0x1c9a491c0a70ee6 0x1dd437d49558482 0x1af2491c8e51246 0x23964728923127a) (w 0x15fc2b0837909cd 0xde419186d286f3 0xc8e37686ff0afe 0x29c19188a50abd)) (q (w 0x1c22191c8e50dc2 0xeec19143798ee2 0x120a053c0a71122 0x120a014c5090052) (w 0x22aa0c9c5090326 0x11fc20a43238412 0x12fe00884be89cf 0xca0c9c46f0325))) (q (q (w 0x15c47b403383ce 0x11be0f3890080af 0x207a284c0110c3d 0x259c4b9430b8616) (w 0x1ee03d88328c3f 0x15f427987d909e1 0x139e29884e689e3 0xe2a279c3bb0fa9)) (q (w 0xebc3fd438b8af6 0x1fee25185488fab 0x34008800f0bbd 0x1fee11b87fa903f) (w 0x15fc25083af0435 0x20ce3ca86b48437 0x229635e88030d55 0x1a8a455c829129d)))))) (q (q (q (q (q (w 0x21cc3ca84cb0436 0x1d4440185f10d66 0x110c22284330afe 0x1d1435948e5814e) (w 0x1cf247bc4a91006 0x142445582230f86 0x10cc47288f704ea 0x118c0538443088a)) (q (w 0x1fec3a887608f87 0x134c2bf86e70a3a 0x245443983650996 0x110c22287c30dda) (w 0x239c09e4761814e 0x1dc43da82fb10ce 0x1e542aa82410d46 0x1ffc27947c38952))) (q (q (w 0x201a3fdc57b04ea 0x1f0c37386a70482 0xdec1bb84150ff6 0x132c15f88510b5e) (w 0x15ec2b885750ca6 0x10cc3b0841f0832 0x21ac4524761814e 0xf040348751010a)) (q (w 0x1bec37c857f08ba 0x136c26984e50b0a 0x21cc20784110996 0x198c308863b0e76) (w 0x29c22284430f9a 0x16bc40140858db2 0x15ec3fd86530d56 0x1d8404286ff0832)))) (q (q (q (w 0x158445688c0810b 0x20cc250857f075e 0x1af435c86c5127a 0x1ad417d88c288bb) (w 0xdec1bb87710d1a 0x141442887b50f8a 0x15c436085750996 0x117420f84190af6)) (q (w 0x1af435c84430866 0x1aca042c085014e 0x79c03340a78f46 0x2174363441f86ae) (w 0x116e36a86d908b6 0x69222ec4ff0f2d 0x48c2b84663894e 0xc9e18483268247))) (q (q (w 0x7ea363c22f0595 0x7ee1e183c1006e 0x1d8628e81e5124d 0x40c14b820b115d) (w 0x1d84493851b001e 0x194348420b83ce 0x1f0e36e86db0f47 0xf24122824310f9)) (q (w 0x7e414847fb8aaa 0xb3e16781229067 0x14223c2c0cd0f09 0x1a6242ec2b90576) (w 0x1a5a433c6f900fa 0x231a43ec6fb1266 0x1dac11e48a58572 0x1cf43b18748847b))))) (q (q (q (q (w 0x1a3403e86a08e93 0x1fbe3f786c09157 0x2094347807d0d45 0x7b414b48258d96) (w 0x230e25181a483db 0x68611b81a10391 0x185431f86670b45 0x15402984fc846f)) (q (w 0xac41bb84568b47 0x15ec20c87ab0246 0x19c0b987a68247 0xaec14c83c30782) (w 0x83c03347ab8206 0x231e1e081030786 0x1aaa472c9290dfd 0x11bc14b48e7814e))) (q (q (w 0xf0c4a1895b083e 0x231c1fa83c10206 0x1bc036852d0246 0xa5c0b8897a87eb) (w 0xd6c1a6805500ce 0xa6c20183c312ce 0xfd4319894b0aca 0xfd6091810311ca)) (q (w 0xd610780350c59 0xd601a899503f5 0x2204316827b0f7d 0x17d4273877883f7) (w 0x174c2f585df0032 0x12b422644e78782 0x1e9c13a819d09e6 0x12b22e9c3c3130a)))) (q (q (q (w 0x11342efc29b120a 0x132c13a84f30ace 0x174c42e83550426 0x23941e083c3130a) (w 0x177c4a545d38246 0x261413a84f3089a 0x23942e983c10786 0x132c2b345d38246)) (q (w 0xffc14d82130bbf 0xf0c1e0820f0fe2 0x11bc1ff81ec8beb 0x17d444182c30992) (w 0xf041e1898503ce 0xba44b545f591ca 0x139c48288250c5b 0x25144a5829b0786))) (q (q (w 0x215c47285d30bea 0x1c121fac3f50246 0x1bb437f86d312a2 0x1a043a2868489cf) (w 0xd961b286e48ba7 0xf0c1e083fd0069 0xd61fa84450886 0x1b322fac56712d1)) (q (w 0xb3a3bcc6f90f2a 0xab42ba42cf8af6 0x1de2480c57b11ef 0xd9447282750862) (w 0xfd421980351202 0x199426585f4806b 0x6fc49c88b10536 0x11442af88c5095a))))))) (q (q (q (q (q (q (w 0xf0411f877d089e 0x1edc2e98281088a 0xb3c472836511ce 0x6fe1fa8433006a) (w 0x113e43484ad0ab1 0x1de42e982810861 0x239c27383650f6e 0x10cc01a81bf1202)) (q (w 0xa6c0f6403587ea 0x106428488e50ad2 0x110c01a840307e6 0xd604283f5088a) (w 0xd40dfc57f0f71 0x207c3ca87cc87e7 0x231c29743f5922a 0x80414844e780de))) (q (q (w 0xd2040c08103ee 0x11141fa41f78e6e 0x130a100c4330886 0xf0c4b3835b083e) (w 0x4ec22f435b8206 0x257c394896687eb 0x212414c854d0556 0xfd408180810526)) (q (w 0x81c4c543f58afe 0x105c20d895f040f 0xf0c04084570a9a 0x2062bf83f50586) (w 0xa5c20d81f912fd 0xd6e457810306b6 0x1f344b089510bd5 0x440078915103e)))) (q (q (q (w 0x150c1ad82c3001a 0x7dc04083ad0752 0x15fc1f987510402 0x6ec4af4081806a) (w 0xf0422c88af00ce 0x14bc09d820b0386 0x70e29f806f09ce 0x106c45788331315)) (q (w 0xb0c1e18457082e 0x1d44040853f0386 0xd42bf820103ee 0xc8c148408187e6) (w 0x257c0ec82350a9a 0xa620e1c57f08ae 0x79426185a10202 0x4140fc897a83b3))) (q (q (w 0x7de14982910202 0xba446d86390ef1 0x8064b4882508b6 0xeb40e1843303b2) (w 0x81a0e1c1f7115e 0x22bc1a388cf00a6 0x10020ecc7f70a92 0x22bc146832306e2)) (q (w 0x2094316845a8417 0x70c3b0891f0996 0x2041f9857f0ea2 0x116a11ac0350ebe) (w 0x5dc2d788250e6a 0x150c457834712ca 0x7643b08235075a 0x1d7c0e18219043e))))) (q (q (q (q (w 0x15fc1f987510102 0x10cc10041c3806a 0x22bc1d6841708ae 0x147411082270522) (w 0xfcc04087510386 0x21401a875f0afe 0xa6408281fa806b 0x1b403881e50782)) (q (w 0xc3c1a983968103 0x1d0c01a41c3874a 0xd3427a837e83b3 0x1424440808105da) (w 0x31c06f84590886 0xeac04188d104ae 0x7dc45782a9082e 0x9d43a9826904d6))) (q (q (w 0x37c22c4081806a 0x9540b783f70e7a 0x79c1058253052e 0xf0c27989530426) (w 0x110c13a83c106aa 0x1a7c03287048107 0x37c39e41fb8e12 0xf0c22c8871108e)) (q (w 0xa6c201825304aa 0x7ec13a894b0aca 0x20c29389450386 0xae442e8443074a) (w 0xd43a987ab0102 0x1404382408183b2 0x1bfc384869f0d66 0x1d2c1e089848107)))) (q (q (q (w 0x252c4c185df0786 0xa6c15688af1306 0x37e04081d903ee 0x257c1e1841f12cd) (w 0x25044b184af0586 0xb0c10f84c88387 0x105c1a889671106 0x14c0dd82068403)) (q (w 0x70c10088af09fa 0x106447b41bb859e 0x1f434d41c38af6 0x219c43e82018e8a) (w 0x70c04188e7082a 0x76404080df0376 0xeec042803511ea 0x12341c9848e806b))) (q (q (w 0xe3c1c6848a8103 0x123c429848a8107 0x1ef40b98936810b 0x24dc47d40df8926) (w 0x6ee24681a702e6 0x3a0e1c5030db5 0x14aa0ecc7970a4a 0x81e247848b044a)) (q (w 0xde01b8039091d 0x14aa109c5031031 0x1cac2464219844e 0xda112c0850ec6) (w 0xbda01bc3c10786 0x1eb211ac3c10786 0x1cc2146c38f071a 0x140c25a42ed8a46)))))) (q (q (q (q (q (w 0xd54176430f88ca 0xde01b803485db 0x17bc2e784ff12f9 0xf041e186250032) (w 0xde01a8037093a 0x231c0ec43478246 0x82c3a588ae83b3 0x79c1128103052e)) (q (w 0xd3601a834703b2 0x5d410582a903e5 0x40c14b846f0912 0xd3424e81d903ce) (w 0x1ef20ecc035068e 0xc6c0ec800f0a4a 0x5c1a6849b0776 0x76601a83470026))) (q (q (w 0x7ce36785030d99 0x82e0ec82350069 0xcac30f85a70675 0x93445684170756) (w 0x157c00988af0556 0x5c0ec82070636 0x81e01a83bb0416 0x123410cc2190521)) (q (w 0x123211ac16f02e2 0x40c295829702e6 0x81c11a832b00da 0x81e10581d9006a) (w 0x251424e856703f5 0xd4103812303b2 0x86424942358536 0xa5a10cc16f02e2)))) (q (q (q (w 0x1b4081852b12b2 0xc6c11a82190656 0x76401a82070936 0x7661dd820b002e) (w 0x81e0ef84eb0985 0x76601a873903b1 0x762105c2ed12a5 0x70c36e421992a6)) (q (w 0x116407280408387 0xc541d2855f116e 0x8fc1d188ae81cb 0x1fcc1fb84f501ca) (w 0x6a40b982c30532 0x48c0408083033e 0x764105807100de 0x20e10c8017006a))) (q (q (w 0xb0c10281a9063d 0xfdc0ed898d052e 0xd241d140e592be 0x9540c0852883b7) (w 0xa3413a840104a6 0x76c45781f70586 0x127417c84f501ca 0x1c403781230106)) (q (w 0x5c01a81d90416 0x80c30940838432 0x147c1d4854f0a8e 0x76404184950afe) (w 0x6a40274083806a 0x1c4037895307fa 0x13e04180350b02 0x39610e82210919))))) (q (q (q (q (w 0x89c24d831b0c91 0x3c0f08299044a 0x5cc29588628247 0x1b40a48299041e) (w 0xeec1fe80370246 0x13c04180350782 0xf0416782f6806f 0xde01a80370786)) (q (w 0x14ac0dd886101bd 0x48c0368149041e 0xdc00b83bb07fa 0x20c01a804f0786) (w 0xe441ca848a806f 0xd439c8036809f 0x20e3c5800e806f 0x132206fc2810c05))) (q (q (w 0x244430741238a4a 0x76624e82788377 0x1322042c31b0109 0x134c38541db85ae) (w 0x1c2ba41e18e06 0x8e40c181ca800f 0x72e139826a8307 0x23020fbc76f0dfd)) (q (w 0x6741374203807e 0xb601680c28417 0xec42cb829d0589 0xba436840c380ee) (w 0x8860ea84b88433 0x14d20e5c0c90395 0x6b2118c23109a2 0xb6c18d423582e6)))) (q (q (q (w 0x4ae095897a847f 0x1f42126c49d0ab5 0x13841a1407b80f6 0x3400785ea84f3) (w 0x13642cc429d8022 0x86436f42cf89ae 0x5f42df85e685b7 0x61c24842ed807a)) (q (w 0x15c4214885085ef 0x3c217cc57b0ae6 0xc7e057828111f2 0xcae2b8837708c1) (w 0xd0e0bf819d038d 0xb14163822d1339 0xd1e49783cc845b 0x21441a4c2f107ad))) (q (q (w 0xd3642d80ad0ade 0x1f621a9c3230859 0xabe2b98571055e 0xd6e1de887104a5) (w 0x195c0f881b31089 0x1f620d9c7330a6a 0x1fa0f8c57509de 0x9fc2ae407f89ba)) (q (w 0x1e212800686ff 0x3240aa80ab01cd 0x55617486d281cf 0x1bc21c6c6270dc5) (w 0x98a1cac6f709a6 0x1aca1cbc7cb1256 0x50444143a38f12 0x1aca1d4c2970522)))))))) (q (q (q (q (q (q (q (w 0x23c0dd43ab9176 0x23f4421408f8c1e 0xa6415581088377 0x5ce0b982c30fe6) (w 0x16b4050808b10dd 0x7d408a83670b1e 0x45644485650792 0x90c131818d1089)) (q (w 0xe4c19c41f584c2 0x117c092815c86cf 0x5541e443f388ae 0xc5c16c88b687eb) (w 0x14c0ef88ee87ef 0x105e250884c87fb 0x207a030c42500c1 0x1dac39e4417882e))) (q (q (w 0x101c1e4441b9086 0x1d2214c2e9083f 0x1eec20188a906da 0x209c21485ef0af2) (w 0x1f3420d85f10946 0x1cdc24a80350cc2 0x3c008800d0be6 0x10b62bf877c80eb)) (q (w 0x176c42a87390f99 0x1d41d98915085a 0x8c20b841b0be2 0x3c008800d0072) (w 0x8f424e89848073 0x3c006802304fe 0x1ed2011c0390022 0xe400c84bf1136)))) (q (q (q (w 0x209c007800d0022 0x173a011c5630046 0x1f34282807d06fe 0x1d242f880390032) (w 0x8c2f7857b1086 0x1d6008800f001a 0x19414e889705f1 0x15ec03a824d104e)) (q (w 0xe400c80230bde 0x36007800d0022 0x2642007c72303e1 0x129419c400d801a) (w 0x3c1574011875e 0x8e01d8324801f 0xe620784d70ac9 0x1d640282dd091d))) (q (q (w 0x4240f682c30525 0x4a40b8889883e3 0x7f43ed80590256 0x15cc2ba837d023e) (w 0x4a444c411f855a 0x24402b405380a6 0x14c406805903d6 0x15cc2ba837d0026)) (q (w 0x107401b4053855a 0xab42ba8053023e 0x9d412a40538af6 0x246174867a80af) (w 0x203208fc0710585 0xada094c5750856 0x56422c412b8156 0x7f621a83da83d7))))) (q (q (q (q (w 0x202a008c03f0021 0xc54320423d84e6 0xabe21a86f6853b 0xc96290851f0019) (w 0x105e0d184991081 0x106e27483ad0a8d 0x122a20ec36b0981 0x1a4006445b8976)) (q (w 0x1c1a033c06700d6 0xf0403340698a06 0x14aa1e0c3c300d7 0x32040c48d0102) (w 0x23b422d44618a4a 0x251c006445b86e2 0x1226281868288df 0x1c2a248c13908b1))) (q (q (w 0x79c14b44af8e3a 0x183c0c082b68973 0xb0a15bc86504aa 0x12fe14b82910282) (w 0x1b3c36987450d95 0x5dc04d866a89a3 0x135e1748479079e 0x137426b84091089)) (q (w 0x11d423c816509be 0x1a2437f84630aaa 0x6c42bd86210ce2 0x6ca0b2c87f05d2) (w 0x211423c41b389be 0x101420481b310be 0x7ba26bc16908c6 0x1334388872f03a2)))) (q (q (q (w 0x162c2e385dd068a 0xfac41c808d070e 0x1554018816907da 0x843b685050ee2) (w 0x74623182e505d6 0x136614080ad01d9 0x19a270c2b9110d 0xa0a273c3bf077a)) (q (w 0x79c27344eb8766 0x13d613a84f3897e 0x9540fc84eb052d 0xd62275c4f504a6) (w 0x13d626184c906e2 0x89c280c3bd0776 0x13ac03881e50522 0x148629187fc89d7))) (q (q (w 0x149e261838f098d 0x1bca08fc06f023d 0x15a420385298b52 0x14fe05d86088a57) (w 0x150e34286af0dd2 0x217c38981f508f5 0x154c12182450b2e 0x196403182790012)) (q (w 0x7d626d8727112a 0x9be09d813904dd 0x3213cc57b0ffd 0x7228dc51b0a3a) (w 0x7606d80dd010e 0x2012012c57f0049 0xb7c0f440db802e 0x12740d240dd802e)))))) (q (q (q (q (q (w 0x1476140890883d3 0x2942a4c27304a9 0x152605585488a9f 0xbe22adc40307d9) (w 0x15c632981290646 0x96a2b9c4ff0e41 0x24433e425b84fa 0x15e63a286968123)) (q (w 0xdd402a812511c5 0x1b9421a86ee824b 0xbde17d82f68b03 0x119435687b70d05) (w 0xdb437745a79026 0x1a5435d86a906db 0xe2e278838a8b53 0x87c415823f0245))) (q (q (w 0x139c0f18500843f 0xdd4092815c847f 0x49409d8374824b 0x5762bf84ac824b) (w 0x1f2a1bac11f0a01 0x15ec4344501830e 0x32c22483e68b7f 0x13e4104887a8b9f)) (q (w 0x8262ff84f106e2 0x2121b8c27f0e19 0x20040de864d0886 0x5c2ff83770ada) (w 0xed401a80370776 0x5dc2d38476810b 0x1d2400687bd0c56 0x10cc22184450636)))) (q (q (q (w 0x126c17c81bd0996 0xeec4b88017010a 0x82401b854500b2 0x2161da80b1006a) (w 0x155c0b7833b01b5 0x95412c837b06ee 0x16404285750aee 0x10401a83bb0a8a)) (q (w 0x21603583b50162 0x6f602a82bf133d 0x2c4042837100d5 0x1ae27883b5037a) (w 0x1aa042c4a90d81 0x194347406b8786 0x6f62bd877c8163 0xd2035c41900d6))) (q (q (w 0x76401a42098e9e 0x5260a48224857f 0x9ec066878109cd 0x25144648708844b) (w 0xeec379823f0af6 0x121c0ac83b30dba 0x3bc22883e70632 0x7a4022855d0abe)) (q (w 0x14c36042f98c06 0x119421885e9129a 0xba4357891b0e02 0x2cc36783b30dba) (w 0x5cc3e586c08633 0x124c32481870d5e 0xbe406583e50632 0xeec1df82250c06))))) (q (q (q (q (w 0x952065c28109ce 0x4c3074173856a 0x56c0ac82b701aa 0x1bcc07880ed006e) (w 0xf241e684070136 0x1b3c06586dd05d2 0x1143be857b0e12 0x35606f828110fe)) (q (w 0x1bcc078c0b30c11 0x11406a83b509b2 0x1ba406f828110fe 0x10bc40640cb8196) (w 0x265441440d58aea 0x79c29384c30a5a 0x31c45a42f980ce 0x6f438440c78026))) (q (q (w 0xf5c198831e8633 0x101c36e80ad056e 0x1dcc140873b0806 0xade18c85630d82) (w 0x1bcc1e1c3b50069 0x32c3f780cb056e 0x22d43c18994856f 0xf9613d80cd047a)) (q (w 0x219405680350789 0x9ec13688b502de 0xbe42ca8174885f 0x1bec218870103ce) (w 0x11743f342f9802e 0x1bec17c818704ce 0x1422133c4310e02 0x42419a84e1074a)))) (q (q (q (w 0x6405580e105b2 0x1c0417d82670c1e 0x31c21a843107c2 0x1bcc21780c90166) (w 0xf94374827b0786 0x32c18c8563056e 0x98c0978754818f 0x118c2aa8243048a)) (q (w 0x7c403684be81c3 0x94c28e80a503f2 0x1104444829b04aa 0x1bcc07083650766) (w 0x1f428b82810786 0x64415b86690c32 0x1a6c06586fb0d5e 0x198c06383190ac6))) (q (q (w 0xbbc44e84c0818f 0x2cc1f0412f85ae 0xedc00c819d0f5e 0xecc3748305086a) (w 0x1bec1da83b90de6 0x32c22684ad0d9e 0xdc400c41f1818e 0x99e05688648033)) (q (w 0x185a15bc3b30dd1 0x16216bc0450766 0xedc00c42ef863e 0x31c05682d70772) (w 0x153c1ad401983e2 0x1d9c14088890536 0xd437984f70dd2 0x31c36780190dba))))))) (q (q (q (q (q (q (w 0x7c638480cb0df6 0xd41ad829b0a55 0x5fc25642f9877e 0x4ac129431982ea) (w 0x7740b881e704ae 0x193c167412b8632 0x15a42b282ff054a 0x186438087a9100e)) (q (w 0x5c637d86690c86 0x139c14082f90255 0x5c437d84f70dd2 0x1c2420381f10d5e) (w 0x6436e80350de6 0x1dec06580c70d9e 0x32c063844e8033 0xd1200cc0190af6))) (q (q (w 0x1e1a063c3f1105a 0x1bca095c00d0a46 0x249436c41718a86 0x1a44464869483bb) (w 0xb3e3da81f18d3e 0xbe61dc83b700cd 0x3b2069c09701a5 0x1bba18cc09b0166)) (q (w 0x1a121adc69510da 0x13dc37643b98032 0xefe37f86f70da6 0x24fc1608227047d) (w 0x1a54203869087e3 0x1a7c2c686d2885f 0x4c068444f8e12 0x4e009810881a3)))) (q (q (q (w 0x19a00ac0150211 0x24c0334097812e 0x26604c80668127 0x19a082c10500cd) (w 0x12c0d94067814a 0x4260d482f8814b 0x186a0cdc5c30335 0xecc1fb4115822a)) (q (w 0x10424d8317066e 0x5ec40a41b38e86 0x230c49e417b89be 0xcdc2df86c4866f) (w 0x15fc3ff43378d7a 0x1a8413c86c5127a 0x10b436043f78d7a 0x1af419b868d1302))) (q (q (w 0x29442f43f787ee 0x135c1e583c9013e 0x1554013876d032a 0x18bc36085051302) (w 0x1adc23186010caa 0x1fec2cc445d8cf2 0x1594031800909c6 0x117427886c5080e)) (q (w 0x118c30086550c5e 0xd435d83f70d6e 0x1d4c36243f78d7a 0x15fc3a8445d927a) (w 0x117635e845d0953 0x22aa1fbc3f70d42 0xe2c35e8279066e 0x1af4360850507ee))))) (q (q (q (q (w 0x9e635e893d0d8a 0x1aea19bc3b307ed 0x118c47543f7876a 0x117435083370d72) (w 0xa041cb44e18d7a 0x64427084a10ac2 0x1a8419b86bd0d1a 0x1ee413c857f08ba)) (q (w 0x194a13cc2790afe 0xf3206ac0d506a6 0xe7438d4337813a 0xec2c682e30652) (w 0x195431783cd022e 0x19e419b87390d82 0x1ae417482790efa 0x2f41ee41178d1a))) (q (q (w 0x1434389886b087e 0x11d43fc85970b0a 0x103c46b883f02f6 0x45c2bd86c50822) (w 0x180432a862f05d2 0x1ae413c87390d82 0x9e43a786b50d1a 0x101c1dd86ba822f)) (q (w 0x1e7c35f42e38d8a 0x1ce4360857b0ca6 0x100c17482e304f2 0x7d208bc1170d6a) (w 0x1aec1dd86b91256 0x19e436286a1080e 0x126c06f88910ee6 0x18bc39c86c1022e)))) (q (q (q (w 0x45e13c86010caa 0xbcc02a83730279 0x26c06c42e3876e 0xecc49582e307ae) (w 0x1a3416b86790076 0x20042ac86b5093a 0x9e408b86b70806 0x18241fb40d98d42)) (q (w 0x1adc3a782d71256 0x1ae43508279022e 0xb8c190838485c7 0x1ce436086010caa) (w 0x1a3406c857b0d8a 0x1adc1d982790e9e 0xecc35b40d9822e 0xedc35b42e3822e))) (q (q (w 0x163433c4329822e 0x25243d2885b02ee 0x1ad40ec868d05e6 0x1d442bd87730936) (w 0x1adc39c86c101b2 0xca61948279022e 0x1cf4068c14501a1 0x426084814584d2)) (q (w 0xca41eb82f9015a 0x1adc06c827505c6 0x36613c8403022e 0x9d41d9810905f1) (w 0x15bc0c088f08213 0xbe41e9825504ae 0x4260848278822f 0x51613a81a90289)))))) (q (q (q (q (q (w 0x1ffc056811707ad 0x2522084c2750212 0x81418f80590af6 0x1ffc133885b008a) (w 0x45e13a860303d2 0x1d3c0c283b30289 0x9d412b8255040a 0x4241ea8279022e)) (q (w 0xb8e0a782ca8213 0x1ce436280d90b79 0xb5a194c38b04f2 0xca40f4835381be) (w 0x2002084c2790212 0x1ce413c43298af6 0x195431781f486e7 0x224436286c10c02))) (q (q (w 0x19e435c892b06e6 0xdce08486b70ef6 0x9e40d987bb0d69 0xdcc08486b701b2) (w 0x3643dd43738ef6 0x1adc24d80d98d6a 0xdce13c83730212 0x1ada1cbc29b0589)) (q (w 0x1dca06cc10901b2 0x1a8413c80d90936 0x224c13440d986e6 0x1862be80608213) (w 0x9e636d88c90de1 0x25604a813f0029 0x25604a813f0025 0x1b3209fc4d30d05)))) (q (q (q (w 0x134c36d437389a6 0xf5626986e687a7 0x4521eec70f09cd 0x134c37c4115880e) (w 0xa7628f829c87ef 0x3222ec7390c65 0x139a269c4470892 0x6a427344e18f5a)) (q (w 0x158c22e81e089f3 0x18ca1fbc3f708bb 0x1df409f45098952 0xfdc319857f10aa) (w 0xe8e2b185090746 0x18ca1e1c45d0785 0x10a41e943f7885a 0xf0e2b183c3072a))) (q (q (w 0xf0a1e9c2a50ad1 0xe8e1d183d50766 0x12021e1c27310b1 0x78210ac485042a) (w 0x3b21d1c5630746 0xcec16a80670742 0xfc1a183af0faa 0x7041b3852e81db)) (q (w 0x86c2b085510a8e 0x1174265857f075e 0x18cc2b181e10942 0x70606b83a306e6) (w 0x7840e083f7027d 0x200c351413f8ac6 0x86e203873a8383 0x227c049890f1165))))) (q (q (q (q (w 0x38c19540938c1e 0x1a0a071c2b107ae 0x121c11f42d590aa 0x3bc228815907ce) (w 0x17a40c380b30a42 0xeac0fd824104be 0x1a7a11fc2c50542 0x6411f82330eea)) (q (w 0x89424e80d90af6 0x1df4140849d008a 0xa84295423f8ef6 0x15ec0b286f68657) (w 0x35c268832b02cb 0x12b442b80350032 0x1df42bd82810ef6 0x159211fc0d9047e))) (q (q (w 0x643a284db03ba 0x215c2688165006e 0xa0400c80d7095a 0xdc3bd877d0af6) (w 0xdd43cb4165847e 0x1ed20eec4e703ce 0x19437881dd09fe 0xdc3e4842f080e)) (q (w 0xa6c279432b89b6 0x1f0c0ee85670a4a 0x8fc00c84db0656 0x594112877b093a) (w 0x121c2e7800c8657 0x1dec0ee85250a46 0xcac0fd4225844a 0x8fc0b2849d044a)))) (q (q (q (w 0xecc3bd877d0af6 0x89645784ea82cb 0x8fe0c8807901c1 0x152a195c03701b1) (w 0xda072c0e511c2 0x127c3b44343876a 0xdce00c838a86cf 0x18d21bac49f0f1d)) (q (w 0x15ec00743a385d2 0xf5648986fe8757 0x10521fbc2750861 0xb8c244442f8936) (w 0x102c14d823710b6 0x159c0048279081a 0x8cc285850d0aca 0x1c0438286990de2))) (q (q (w 0x12742818279928a 0x53c00e4431882a 0x163c2cb85ad0e26 0x24464840d0816) (w 0x19a430c86430aca 0xec28985110772 0xee4367869b0de6 0x127413c89450862)) (q (w 0x9e41148415085e 0x36200ec415093a 0x1c141da803710e6 0x70a114c01d128a) (w 0x25141da846503a6 0x140c21786cf003a 0x2e4442401d8452 0x8a60de801c83a7)))))))))) (q (q (q (w 0xf2404f84050b31 0x119c234809d0b16 0xba42aa817b079a 0x1bc434c86cd0d06) (w 0x1c0431f86150cce 0x740358229073e 0x70c20a849b093a 0x233414d877e8453)) (q (w 0x36412086ad04ea 0x1c042a9801d00a6 0x126c366849d0d32 0xd1c23c4279882a) (w 0x140c3578275068f 0x105424d81f305d2 0x14c06c82410aa6 0x9e40e18229003a))) (q (w 0x1bc2114c1c30452 0xe2a13cc6f30a06 0x1094003883501c6 0x1ab2003c57b0aba) (w 0xa043a8868312aa 0x1574373800701b2 0x8a400e857b0766 0x1c7))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(3,139104932765883),(4,1024045),(5,1062978720179380399),(6,13825851550),(7,140754468823227),(8,1085478024403820697),(9,981874339568910491),(10,981891931754954907),(12,136905305038960),(13,145140366901257),(14,9298280541413929984111),(17,18610774149698310685740261735707836422),(18,136905372393641),(19,6577119251),(20,508963389318856751),(22,193134968324319696343904960528),(24,6913015815),(25,71637525696214962529476771),(26,136904634491092),(27,136903896236219),(28,68726658080845),(30,1513254010252525640),(32,11275534473),(33,13423018121),(34,13423149193),(38,15089778950057228369924),(39,127558852796623),(40,8781708593723964358747),(41,16980582587),(43,136901815623828),(44,13691617436),(47,14351918195407746891782),(48,139104396075221),(49,8389304349),(50,7584178217),(51,106663500783765),(52,136355548881003),(53,139104932937947),(57,1035932928931324066),(58,1044962121505898662),(59,17),(60,6912598057),(61,37783101313549465609904132),(62,60480052191273),(63,14315182367881767813124),(64,8855491125252241866918),(65,8892375605648972603550),(66,1080966177365033058),(71,7822248241954135670935),(72,954873082366435352),(73,954864287347916952),(74,119857237680279),(75,13020446871),(76,13020446875),(80,1243008891927830546),(81,1297054836503805975),(82,279807698138767307039261720580),(83,1135039059707355190),(84,981901827359596693),(88,900812292035010632),(97,7971266772260842625866742284468228),(98,873787398823288983),(99,99740291251338931325124634),(101,1121528264113987696),(104,963875334557728919),(105,117659959230615),(106,140754468823253),(108,16711630906),(109,8560329699376321839267),(110,1062978717763453100),(111,136904701452441),(112,31133049836268797533749252),(113,9187559541276423348330),(114,596759038729728527849284264104),(115,6789226065278635548808),(118,72846340826356301461528729),(120,10134184023),(126,15121510078609214046209153087049875460),(130,986394983572717723),(131,1139539913106489500),(132,1044962119492493478),(135,696349),(136,393245),(137,5704917069),(138,4612095892724333543428),(139,9187518997331751395481),(143,13893099702),(145,1058472919582498986),(146,77380107892404028163219608),(147,130305819607204),(148,140754468823228),(149,8671014676764122529950),(151,76171182144862936817533125),(158,1153042464845824152),(159,15704498285),(162,9187518997881305718936),(164,1044962122109927615),(169,1076469725167837367),(170,1135017065582338117),(174,9482747978302466097320),(178,1121528263040630937),(179,1342104577746755623),(184,8855419057759310774384),(185,139100570230932),(189,508953492036362281),(190,1315075283132653602),(193,8892375579808234807432),(194,94569275629730),(196,3691323427),(197,60480052076579),(199,954852741670437013),(201,62129319567395),(202,60480052191267),(204,10846928735012546469922),(205,14905428604010761609250),(208,72846340749794557503545480),(210,136904768299161),(213,1040435979876753583),(214,819750800968704162),(215,1035923583082487970),(217,1121523315238314136),(218,188421),(219,62125158744072),(221,72846303932862655343345815),(222,16980582553),(223,16712081577),(224,900819987609485371),(225,1080992567657357396),(226,594281041112291349212685435016),(229,104465886863513),(232,34155954856781406968389701),(233,28413114460210806065979417),(236,136904701305001),(237,1071985917353828522),(238,1071985918360379574),(240,138555110015085),(241,1058459173606678686),(244,136904701190297),(245,999920077515251865),(246,103366643802266),(247,1342104578082299938),(248,9298140914427888500776),(249,1080992566852051016),(250,20771479561851781691457320253122461700),(251,1135033558256959558),(252,11476992165),(253,1135039063197548668),(254,6107619398),(256,8855193828844842573879),(257,574473699359187614264108327065),(259,1085498367852109997),(260,136903896236201),(261,855784545857069206),(263,1058450378587398298),(264,131954214576300),(265,7584178250),(266,56631426072623),(268,136352864313413),(269,68725584339003),(271,4827795387310923906688518142222511),(272,6044425489279064998303697939562530),(274,75264303209111392236142744),(276,9187559541276424175727),(278,12961514570598911698793868515621257220),(280,62129789820973),(282,819750801170038951),(283,579387977797812130688010534940),(285,1080978823360118984),(286,118210252169369),(287,3800421122591070224388),(293,163425616602532670644250787844),(294,140754200354985),(301,846769649685340313),(307,117110270623897),(311,100616455331999),(316,1080992568060010586),(321,116558635663509),(326,1040445327000658083),(330,8228103644170304176287),(334,132506654990537),(339,307032101584110996091390001156),(343,1135026961187070039),(344,139101912670395),(347,131955690438742),(350,12819316918),(351,1121516717967073449),(358,68722698199065),(359,76170370370993262934474860),(361,56631426211919),(362,70727768735092405613174839),(363,9187437925391364587673),(365,136353670561861),(369,3221479449),(371,59380205199433),(374,200569863221943472371527884834),(375,9187437927589716631688),(377,112163609419970),(378,69521425950597087592202390),(379,1071984270165729319),(380,1745058),(385,495452590436900937),(389,6912925775),(390,12027664488512367419458),(391,62129655603274),(396,828746453202690069),(397,963883583378350274),(398,1035945575865442498),(399,1121513415740956808),(401,15906611389),(402,132507192058014),(403,60480052453443),(404,139104932913353),(405,136903896236090),(407,138555110064358),(411,46733807788051),(417,16711901371),(419,101161647120452),(420,990909029768831124),(422,9482766001495927759001),(425,9187518997331482837145),(429,8486484150990177493042),(431,1117019163639373865),(432,139104060407995),(434,1135039062929490006),(435,1071983718397567145),(438,8486484108107143634985),(440,136900540391572),(441,1139547611030265968),(442,69822882502625414641688712),(444,1135039055815041094),(447,17181909161),(450,4612194964770450964484),(453,139104932765848),(454,8043744286523381202967),(458,1135035763588440154),(459,1548336),(460,122060555296801),(463,876594),(464,873798943896707223),(465,59380809244745),(468,1076463677585408170),(469,139104932946107),(472,2292105426830165765949484571869188),(476,136905304703000),(479,9298194960925039591548),(480,1794210),(481,117110606323865),(482,119861130461347),(489,8389361693),(490,1135039062928752751),(494,1044962121572991145),(498,616563660731752496114137628825),(504,1058464122751369374),(505,1153043564357468312),(506,1135017065582395477),(507,136901479604331),(508,15905824827),(510,1139541563380555949),(521,230284051237417362433687814148),(522,131957100691567),(523,1085496718316200105),(525,9445818464107142906061),(526,1071986469458550989),(527,68725584339012),(528,7822257256850374058068),(531,14832804012),(532,68725584339017),(534,16712081561),(544,1135039061720621140),(550,136904768413849),(551,76171181973689311363891225),(557,8744815164409612288203),(560,1076489519061647518),(566,8486331036854419472407),(567,69823694150352510267965598),(580,1053925883272618008),(584,999920077515251863),(596,16712081591),(599,138555109621852),(604,1058449279075770522),(607,846779546498089130),(616,1135039062929375304),(617,14967038126),(618,7181344845),(619,10323081994847210336873694343757227993800720302084),(620,1121513415472496776),(624,1071983719337214135),(627,1761442),(629,75264303209102596143120536),(632,2072817),(634,8781708644858772078762),(635,56630956449865),(636,127008022913191),(640,11207663671),(653,132507192090782),(656,1058472920455176358),(659,129758144356522),(660,1080983765725691964),(670,1058448727910678691),(671,50033617985561),(672,9335110968168362090649),(676,103366375219353),(685,121502343847962),(696,140754468937963),(697,1058449827690676335),(700,1035920281661481000),(704,1035947775424774239),(705,14351864145614343290884),(706,14315015698961427202052),(707,14499438098204019703812),(708,1769969080590188548),(709,14647012050793696116740),(710,508946892819038233),(711,14794631044877875544068),(712,15089787958356128956422),(715,14499483139698522718212),(716,14610163604140780027908),(717,14646976032994008252434),(718,14942204997467551956996),(719,14351828127814655426578),(720,132507057873052),(721,138554573168797),(722,14610172612439680614406),(724,8486484160891957084250),(725,3252501),(727,15705358435),(728,3186971),(729,3219739),(733,3219749),(734,131953878605916),(736,3252519),(738,3186987),(741,3219787),(742,860288694569083016),(744,1085495067035598984),(748,3187019),(751,15905824828),(756,3959873558),(758,9298230999066229555356),(763,68726389317673),(765,1071985917487956135),(769,136904701452472),(770,10773339929196208914466),(772,6107619350),(773,3800358079344857653273),(775,101166345371796),(785,9298240007917838893258),(792,968378385838825631),(795,103366375317668),(798,7181492262),(802,8892402629444485013660),(807,14647012062340782800900),(808,990909029701714068),(809,140754468823260),(812,5838725145),(814,954864287280816280),(815,117110606168217),(817,136902687924377),(822,110512261275801),(823,117109331099801),(825,69521056876091378421235864),(867,7583686688),(905,14462598659850004201478),(906,1582191371073917402547305542893572),(907,139104127639708),(908,11073847394),(909,188186834760201105790816354310),(911,1062978718233223331),(912,1071985916615409820),(914,6912696375),(915,47832447205401),(918,68726859587658),(919,62129789820970),(920,1071985917487964323),(922,53881774612516),(924,16712081639),(925,8389361723),(926,136901479940246),(927,6912770084),(928,121502343848010),(929,16711753897),(930,8389533799),(931,136905372803077),(934,127005875314838),(935,16711999657),(936,17181909175),(937,16980582583),(939,139100973129882),(940,122608365781166),(941,1040453574143320214),(942,140754200436937),(945,113262516822174),(946,1085496718316462281),(947,118209782268057),(950,7584145446),(951,7382818886),(952,7584145478),(953,16712007863),(954,8389533755),(955,495452590436966473),(957,16712007833),(958,17181909145),(959,7583793193),(961,118211393167510),(962,7932928714643200041113),(966,1135028616562311324),(968,14228742341),(969,8389484636),(970,56631157776457),(971,1071985916682657955),(972,3800470679781305147433),(973,368677),(974,1135039063399309484),(976,8389484604),(977,954855487563456596),(979,136901949841574),(980,7181492294),(982,1071983718196240547),(984,8634112154477198655547),(985,68727060521001),(986,62129789829161),(987,51682885427225),(989,6174711881),(991,117658147291287),(992,959367886438342792),(994,60480052453449),(995,62129319895113),(997,3959873574),(999,843826),(1001,1053944575775555645),(1003,122608365813934),(1004,16980353196),(1006,6107603021),(1007,131957436235935),(1008,1040435979809480854),(1009,32989308706842),(1010,1040435979876753577),(1011,7382818854),(1012,1044945627757215825),(1013,68727060938800),(1014,12684599404),(1015,8855473085561676562544),(1016,1058450378654703779),(1018,1062978717293699247),(1023,140754199961753),(1024,140754200355017),(1025,6577152055),(1028,68726054101069),(1029,968378385838825625),(1031,102266125508775),(1032,6198790603742216781847),(1034,59379332751396),(1035,16644915299),(1037,50033617788953),(1038,46731190542344),(1040,136355147202671),(1041,51682885148691),(1042,8634112164373743337544),(1046,51683154042906),(1047,56631426146377),(1048,51682885574723),(1051,62129588314185),(1053,117661368910023),(1054,7583793199),(1055,5839118409),(1056,1085496718383702182),(1058,188180185631299740482142339076),(1059,75263528319747960587092117),(1061,2089303612203088261587729672962052),(1063,968377284984799384),(1064,16980213949),(1065,131405465313438),(1066,463918595274367001),(1067,1135039062929473620),(1071,1724175665335251888982071854546948),(1074,100616321048724),(1077,1751954682080706564),(1081,8389492795),(1082,14352066847730554765318),(1083,616566079247609626062098907298),(1084,7584178218),(1089,131404458803358),(1090,3468397745861227175958),(1092,68725584339004),(1093,11007066173),(1094,47832447107097),(1095,139100771614868),(1096,16980582632),(1097,8560329686730864517286),(1102,130305551278274),(1103,116560581918872),(1104,8486466146493447602262),(1105,69521130672057822499717161),(1106,842274297670394025),(1107,884741),(1111,13691756731),(1114,8486331036854419472534),(1116,139100973129898),(1118,14905212431228647825442),(1119,129758144315567),(1121,136905372278937),(1122,64684320570944889677881480),(1124,68726725238869),(1125,68726725238861),(1128,954864287079399575),(1129,1315105519970877477),(1130,7248601156),(1132,616566079173746092972782928038),(1133,8634112172070324731990),(1134,8560329682881567023240),(1135,10404224894390134603803),(1139,1135039062929227830),(1140,8389533741),(1142,119860459299015),(1143,1139541563380416668),(1145,1135028614817333413),(1146,16712081609),(1151,120960574455877),(1153,117110606168221),(1154,136901815509155),(1155,1040432681274646678),(1157,72846562344937562890952873),(1158,72846488553457668425375913),(1163,127006345191593),(1164,1080992565778423920),(1165,1076489519061254295),(1166,131406606360739),(1168,8892371083904719020190),(1170,9298194960917522522197),(1174,11073847364),(1176,1139540462862434491),(1178,8855473093253559672903),(1180,136901815509156),(1181,1080992561818779716),(1183,13893099706),(1186,138554573144173),(1188,138552223965370),(1189,131957099831356),(1194,47832715681817),(1195,100616656683156),(1211,136351656140851),(1212,927842140230459543),(1214,68727060938793),(1216,62129319632937),(1217,9298240003516235317372),(1219,7822239234750920949799),(1220,8634112170970813104212),(1226,927846539149631651),(1227,9298122893429356421191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472828,get4 s2472828 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472828 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74071850306e5 0x15ec2ac801d8452 0x102c1a186f081c7 0xb3417182370fa6) (w 0x1a6411988e9058a 0x1c14285850d04fe 0x140c2af848901c6 0x25142b24229803a)) (q (w 0x140c11480e30e0a 0x8a400e877a8453 0x98c17b83e08453 0x2ec1da8279086a) (w 0x1abc20a83b909fe 0xadc114801d0ee6 0x743b942378452 0x1c04232893a803b))) (q (q (w 0x10540d981f305d2 0x8dc0e182290032 0x1c04232808483e7 0xdc3048278810b) (w 0x1ba405d8237010a 0xee400e86af03e6 0x38c384401d8452 0xbe200ec229003a)) (q (w 0x2d438a4085828a 0x1b422540e38172 0x7b400641f380e2 0xaec15c800c8453) (w 0x123213cc291046f 0xa441d484bf0446 0x131c1c78358856f 0x15cc3f542b98986)))) (q (q (q (w 0x1c8425c42e38556 0x4a17bc2f903ce 0x51404943738282 0x394261409384ea) (w 0x1abc4aa86e881cb 0x24942b244158d0a 0x10c63a2842f89b6 0x160421a87450ded)) (q (w 0xfc43d3445186ca 0xf9c06680cf0cba 0xa141bc81fb05f6 0xdec457437984ea) (w 0xc4c27583350a4e 0x1e9c4ca81fb074a 0x104339865d03f2 0x139c1bc80d907ca))) (q (q (w 0x10c437f898304ea 0x10cc42b803508a2 0x17c1e985848627 0x10e4203880900f2) (w 0x1bec2fb84630876 0x19a434d86f30e12 0xd418986430c32 0x61c423431390ae)) (q (w 0x1c0402b84eb0fce 0x15a43c988e70536 0x1bec34d801900fa 0x15e384873b01b2) (w 0x9d430483c508d9 0x1bcc00c836502e2 0xa6c2b44335806a 0x15c00e833509d6))))) (q (q (q (q (w 0x1c24203873b01b2 0x215c01a80190de6 0xf54282842e80af 0x3d41f6433590ae) (w 0x179402f85970812 0x137c1c1803d0bc6 0x1ed403c853909ba 0x1bdc37f81f70466)) (q (w 0x188432586710d3e 0xc4c02b83350862 0x15e190803510ae 0x182437b89550655) (w 0x1a2435986ed0176 0xdc3ba80d883ef 0xb3a195c1f70627 0x1dcc0fb832b09b6))) (q (q (w 0x15c06f81b30936 0x181c1c28690859f 0x2322195c6e10cb6 0x183403d433589b6) (w 0xcac26d88c903e2 0x1bb429f86f680f7 0xc8403d86890d66 0x37c0d9849b0ee6)) (q (w 0x1ee167850b00ae 0xfec19d84550295 0x17ec095879107fe 0xf0415e80d3034e) (w 0x74246807b006e 0x1dcc40082cf09fe 0x37c0d980410936 0x105406c407b80ae)))) (q (q (q (w 0x4ae0b8803701a7 0x37c3b981b300f6 0xae202bc0570936 0x25e4135407b802e) (w 0xe241f540df8356 0x1cc405414b870e 0x13c0a440738ece 0x191c30e87148293)) (q (w 0x5dc14d893882e3 0x16720d3c4770ace 0x15a42b282a509c6 0x1034205859c8357) (w 0x33c48d41ab8356 0x4a62bd812883e3 0x9ae337817f05f1 0x139a15cc4030ad1))) (q (q (w 0x134215ec8d102fe 0xabc37642cf8e86 0xcae4768622855f 0x12fa1bcc4f10de5) (w 0xe0e036806f04f2 0x68c48b82711125 0xb04113821e870f 0x23c45a421f927e)) (q (w 0x89e3c98344811f 0xe2639081e70bd9 0xc21d2c2770f09 0x1ce4321403188c6) (w 0x18a21f2c0310c76 0xbc015874f036e 0xae1f280310c76 0xbe24f831707b9)))))) (q (q (q (q (q (w 0x1b72015c02b0c8d 0x1182018c6f3080e 0x1c9435841b78a42 0x1b0a1eec6c30dfa) (w 0x34413443e592ee 0xdbc03d40d184da 0xac125407b8e3e 0xfc603b85848497)) (q (w 0x16621fdc0770b2d 0x1dc02643ff80ee 0x105603b859c809b 0x1642217c0770b1d) (w 0x17a218c02b00ee 0x169202fc0770056 0x1c4a219c02b00ee 0x160a21cc02b00ee))) (q (q (w 0xac2c544518056 0x1176015858688ab 0x104a002c02b0009 0xac2c4441380ee) (w 0xe1603b838488c3 0x1c6a236c0771095 0xa9a243c02b00ee 0x1dc43a42a780ee)) (q (w 0xac43544898056 0xac03b80fc893b 0xac03b83b081fb 0xb603b802c8763) (w 0x2112061c02b0185 0x1dc01144d180ee 0x1dc11640238056 0x1dc42f422d8056)))) (q (q (q (w 0x1dc03f44f38056 0xac03b84d680ff 0x1dc01581f489af 0x29603b80a483eb) (w 0x8fa070c07701c1 0x1dc071423f80ee 0x1dc08a40e38056 0x5c603b8170822b)) (q (w 0x193a03bc0770355 0x154c241402b8056 0x120e23187988357 0x2cc077814d0595) (w 0x142626b876c8a07 0x1c0a288c45107e1 0x4fc2b2406980d2 0x46608c84128a27))) (q (q (w 0x36a034c01d00d1 0x1d206dc2f9033e 0xbe41d984138352 0x147e265892c8a3b) (w 0x1ed2295c17f12ad 0xd343be452d8a0a 0xbc419882ee869b 0xbe2177c2810abe)) (q (w 0x113c344433183ce 0x56406280e8889f 0x10cc2e08198818b 0x6440d5835a81d3) (w 0x1bbc28286950d52 0x1d143a786ee8333 0x15fc2bd86f30dee 0x19437841ab86fe))))) (q (q (q (q (w 0x10e21adc1ab0d2a 0x45c16b437f8a16 0xfdc03e86a8822f 0xfde0d586950a1e) (w 0xd6e1bc83ab06b5 0x1ce4379801d0f69 0x6ac34a83f70dde 0x1bc41ad83950dee)) (q (w 0x4c00a806686f3 0xa5c1c182830236 0x5612a825303f2 0x1bdc3be857f0a51) (w 0xa6c1ad8251113e 0x1bca08dc1ab002a 0x13fc2ae857f12fa 0x46c30781e70e42))) (q (q (w 0x1bdc34a80150556 0x46e0d5837906b6 0x94615585730a69 0x95414b83830151) (w 0x136c119833104a2 0x46c2ae857f0de6 0xde41ad86f70d2a 0x7cc092411b8356)) (q (w 0xa442ab849b00e2 0x66419882b7097e 0xa041d982750de6 0x49608d81ab06f2) (w 0x23d437784830d91 0x1aa40d586950e72 0xcc412841998dc6 0x1bcc09284db0466)))) (q (q (q (w 0x1bdc34a83b30332 0x9d40d5837906b6 0xae409e41258236 0x1dfc379857f075a) (w 0x1a5414d82ab115e 0x6ac140835b0dee 0x7d437942518236 0x13ac371838d0332)) (q (w 0x1aa409286d704a2 0x46c14082750cfe 0xd6c37b81ab0c1a 0x1dfc379411b86f2) (w 0xa6c0d586950952 0x1bcc39c836c824b 0x46c06c829b0efe 0x6ac34a81250d52))) (q (q (w 0x4a43d986f6824b 0x6ac34a80650de2 0x496092811b01b2 0x6ac08d87510b51) (w 0x49437987390afe 0x49604284ac8237 0x3b2094c11b0de9 0x7fc0e440ed894a)) (q (w 0xe9c19c4199838e 0x140cd41ab862a 0x6be0b781ae8337 0x13d20e3c21d0469) (w 0x12844c141c9823e 0x7d61a9877b05ae 0x265444e852703f5 0x114c1db829907ae))))))) (q (q (q (q (q (q (w 0x1f0430781f9012a 0x2b413384d9063e 0x125402283b5022e 0x1ffc13d844d0936) (w 0x109c1eb409583ea 0x2cc1f0899705de 0x1d9c39e86ed055e 0x99c307818102de)) (q (w 0x7d413d83b5015a 0xefa04ac0950dfe 0x128c3318165076a 0x25604a81e9034a) (w 0x45e1da83b3077d 0x45e08b8321059d 0x69601e804d0bcd 0xb4c19380e30c11))) (q (q (w 0x18840c583b30dda 0x118c1ea80950d12 0x1bfc1da80790236 0x1bda071c1170d3e) (w 0x1acc05d8609076a 0x21437680950d12 0x38e1d980e3012a 0x12a407141178e72)) (q (w 0x1a2442a86ec83eb 0x1acc08b86ff012a 0x25636983b303ea 0x25604a88f501c5) (w 0x7da071c7cf0dfd 0x118208bc0950776 0x7d621c8555066e 0x14ca0fbc18d04bd)))) (q (q (q (w 0xe6c401858d08e6 0x2dc44241ff8a16 0x7fc0fa843b029e 0x13aa0fac24103ee) (w 0x14fc37641f7872e 0x46c0fa86c503ee 0x7ec34f8233022e 0x188439c874f0e12)) (q (w 0x1b4c04a86e102aa 0xfd208bc6b30d12 0xf542aa80270a12 0x118c35986210e12) (w 0x1b8401a811b0dfe 0x7de34f81bf012a 0x10141e441ff822e 0x1cfc305881d090e))) (q (q (w 0x38c12281ff0076 0x45c37f80350236 0x1b840aa86d30d12 0x157a01dc6b3012a) (w 0x6c4140877d02ba 0x1822071c1f70076 0x59437682330a06 0x1c2414081b1008a)) (q (w 0x45e01d80e30e72 0x5541e683190bd1 0xa040d880450dc2 0x1bdc04a803701b2) (w 0x45e01d86b3022e 0x38c08b81e90d3d 0x173410f403b8076 0x7ec1e081a904d2))))) (q (q (q (q (w 0x25401a8739006e 0x38e022803b04ea 0xec07181450781 0x8241dd8095006a) (w 0x118c1a340e3812a 0x1bfc01d827502aa 0xf3208bc0950dc2 0x1b840aa82570136)) (q (w 0x51601d809504ea 0x7640a28177089d 0x45e01d81170e72 0x45a0a2c19d0a79) (w 0x594376415d9186 0x76437f815d09ee 0x45c071811b0da6 0x10b408b415d8076))) (q (q (w 0xf34411849c83d3 0x101420483f1068e 0x1bb4157817b0792 0x1a7c0f4870902ca) (w 0x46c08b827b02ba 0x1b4c0aa803b01c6 0xee04a86e10c42 0x25401d80570e86)) (q (w 0x25447a803a812b 0x1ed4401868a8077 0x16bc3f787b1099a 0x14c2b880d9003a) (w 0x15ec44884a709e2 0x25601d87530652 0xe7a071c0530075 0x1c043a886af0482)))) (q (q (q (w 0xec2bd84f10ae2 0x19f208bc0e301b2 0x1e8a0aac683106e 0xba40fa415d906e) (w 0x5540ae86db0d32 0x3640de85e9036a 0x15ec2b8806b0236 0x194345406b84fe)) (q (w 0x15c413f806b0d5a 0x1d4c2bd855d0af6 0x1b3412680b080d7 0x702058c57b0ae2) (w 0x2c4365846b0ea2 0x15ec03585710d9a 0x38c08b838b01b2 0x1ae01d8095037a))) (q (q (w 0x5204ac3410055 0x43407f40b18502 0xdcc14b40898112 0x43614184b881c7) (w 0x45e3a188f500ad 0x21ca0aac563078e 0x324077415d827e 0x90c279417b82b2)) (q (w 0x27404f85550d46 0x24423882e909ca 0xf1c3a383cb0792 0x24608d840702aa) (w 0x276006844707e5 0x4e404fc3bd05e9 0x274037844908be 0x1df404888c8813b)))))) (q (q (q (q (q (w 0x15641e380350236 0x24639c857f0ea2 0x2441e380190255 0x4e604382608257) (w 0x1a4a0dac3350235 0xf1c18941bd8f66 0x4ae09581b5836a 0x87c1e081a90f4d)) (q (w 0x7040bd80928383 0x3640ae804504ea 0xf1c01a8037057e 0xf2201ac12b02aa) (w 0x1b3c17480350062 0x2440aa83c7036a 0x13ac48284e68063 0x222428985bd0536))) (q (q (w 0x554048803102ca 0xeec08d4035880e 0x1ac018c031006a 0xbe2048c6a5006b) (w 0x46e04880ad06e2 0xb5c250834d11cd 0x1dec048811b06a6 0x6fc2b188e68237)) (q (w 0xe12095c74f00d6 0x1a2c2fe81558642 0x6d603586af0256 0x1ac01883b50d49) (w 0x121c26d88ca8383 0x182441882cd016a 0x70435484350b1a 0x1ac095868b0466)))) (q (q (q (w 0x1abc08d86770d4e 0x1a941d981b50d46 0x2d639c806b0062 0x1a9c18286590045) (w 0x118c33b882f0766 0x15fc3ae86a30e8a 0x158c053811b0122 0x1a2c05a86ab00f2)) (q (w 0x1242011c06b0256 0x14642a54091828e 0x1f7c1c78852814f 0xfea05ac4c70986) (w 0xddc20e411b89c6 0x79c29082788257 0x4a0a3c4e70352 0x1fc41078143023a))) (q (q (w 0x1c5c2b68902836b 0x7a605985e88383 0x9e209cc08b0271 0x131c26184bf071e) (w 0xcfc28841f58fea 0x36436141f78682 0x7bc01585c683f7 0x11dc1a081630aaa)) (q (w 0x7fe232830f0e5e 0x215a071c0e30521 0x9401d803103b2 0x8262b1806a804b) (w 0xdc1e24025804a 0x70c26787b4843b 0x12a401886db0dba 0x82401d80310d22))))) (q (q (q (q (w 0x7e417141c3804a 0x9d41198147113e 0x59436e80250d22 0x12a401881c3022e) (w 0x12a442b82090076 0x45e104803b0062 0x59601d803110ad 0x13040c284e9024d)) (q (w 0xb7c0b2851b040e 0x9445a80c90742 0xdc0e18117078a 0x1fb2093c27b0412) (w 0x1ce436e801509b6 0xc4012827b024e 0x49e104803b006e 0x49c08b80250125))) (q (q (w 0x9413a808e8127 0x49c01b8117078a 0x23e1d980258126 0x5dc23e842711fd) (w 0xf0c13380ad0552 0x24e26d8025010a 0x18443b981550959 0x14c404780930af2)) (q (w 0x5fc0a240938e8a 0x69a093c2f9022f 0x24c0ec81270b5e 0x94a049c02509b6) (w 0x5bc3f385a30ae6 0xcc40688187016a 0x246413a802505f2 0x9d425480190df6)))) (q (q (q (w 0x49e04785630126 0x49c39c80cb0109 0x1ac012808f0126 0x21638c8636804b) (w 0x1162047c5df0075 0x23c03d871f06d6 0xbdc48e88830276 0x12e414d88af0556)) (q (w 0x14c01282f90662 0xc8c03d408f876a 0x220c0e4407b83ce 0xed41db8141004a) (w 0x1312047c08f051e 0x1c7a049c37d06de 0x1164457837706d6 0x4c09b807b036a))) (q (q (w 0x83c1da87f1023a 0x122a03dc08f05f2 0x236418e408f90ee 0xdc05884ea8197) (w 0x116c09140b180f6 0x132208ec1e50016 0x24a091c1c711da 0x4f42a6809d042e)) (q (w 0x89415584e9075a 0x38427f86d509d6 0x23d403e80790efa 0x11fc4c384410afe) (w 0x181c01280230756 0x1ac018807b0d22 0x122c091848c8127 0x14642bf84950836)))))))) (q (q (q (q (q (q (q (w 0x38c16f8098813b 0x1c8403d8037052e 0xeac26184c90b46 0xdc04986d9013a) (w 0x1ac018807b004a 0xd3c27380ca8133 0xe4422b40cb8696 0x1e7427382dd0636)) (q (w 0x126c09580cb0982 0x71c047848d0656 0x2640f381df03ca 0x24c36c809d0756) (w 0x1ec01b806b0062 0x25f436e408f804a 0x27404784ff0d22 0x1ac01880930db2))) (q (q (w 0x23e012807b006e 0x87408e81ad00e9 0x15c00a80b10aae 0x1b74047877f0536) (w 0x1a4404986d9013a 0x1ec01b83ab004a 0x1d3c00ac06b0062 0x15e0df8856806f)) (q (w 0xeac03d8015006e 0x1a4200ac06b0062 0x1b74267874f0f6a 0x1ce400a86db003a) (w 0xecc01bc03500d6 0x1a4c3da86e880eb 0x5400e874f00ea 0x1ee21a80758e72)))) (q (q (q (w 0x23e29b83990595 0x21e403b85c903dd 0x23c11985f90d32 0xbe40af801d050a) (w 0x159c15185130806 0x5401b87390e9e 0x1cb2049c0530076 0xee41ff8727012a)) (q (w 0x24c38086190dd2 0x102c2b3801d0546 0xd4c0d98513081a 0x9401180150e9e) (w 0x14c01d80370e72 0x340e382948127 0x7cc0a4804f0102 0x126c2b3829b0126))) (q (q (w 0x1d3c1a9803b0366 0xdc39c802507d2 0x1942027c01500a6 0x11bc054801300aa) (w 0x1d643a782930286 0x9401b83b303e6 0x4e029803b0fda 0x23c3da81ff0d31)) (q (w 0x229c1f484030026 0x1ce400e8565009e 0x543a780530076 0x4e0128023050a) (w 0x1d400987b70771 0x1ce4012802300f6 0x4c1a181288027 0x54029803b027e))))) (q (q (q (q (w 0x1ac2b180568027 0xecc0098037806a 0x1ac01889888077 0x13e0098015004a) (w 0x4a201dc3b30076 0x2ec3048053876a 0x8c2bf877d0d02 0xec00986e5004a)) (q (w 0x1940d3869680af 0x1bec26685af00d6 0x5400986f900ae 0x8c100806a80af) (w 0x5400e8057004a 0xd943e282ce80eb 0x5400e8075000e 0x1e02b80130076))) (q (q (w 0xc143d4877d05a9 0x6fc47a882511b6 0x5401280230afe 0x1c02b803b0026) (w 0x215c0df804f000f 0xd410480070026 0x1dfc4aa8674800f 0x36403583b3037a)) (q (w 0x1c13a80230502 0x5600380d28027 0x7613a82810766 0x1ac00e82a10025) (w 0x15e2009c00701b2 0x3f200ec2a10efe 0x75c240828b060e 0x8b42e4815f0a2a)))) (q (q (q (w 0xda40a7807705f2 0x16f416383b50252 0xee415087a110e6 0x17dc03c84630c32) (w 0x36400e869b0df6 0x1ac0098603000e 0x5409287728027 0x4e00983b30032)) (q (w 0x1c06c877500d5 0x1dd449a40138026 0x1d3c3a1812903fa 0x1c06c806b0026) (w 0xecc1b24015876a 0x5403585630e9e 0x204445040138026 0x8c12088a30bd2))) (q (q (w 0xa041d9800701b2 0x15fc0df855d0952 0x1b72009c0130e72 0x108436c40158efe) (w 0xc400387390952 0xa8400a801300d6 0xc4348800701b2 0xda003c01300d6)) (q (w 0x1e00980070e9e 0x115407e81cf0865 0x9043f1828702da 0x5605581728027) (w 0x6600387b70dd5 0x237a00ec4a50405 0x8e1f583ef0266 0x12c2012c0070955)))))) (q (q (q (q (q (w 0x1c37e4031800e 0xde0038686806b 0x1baa01dc0070dbd 0x1c368404f800e) (w 0x1ae003870a80af 0x1ac203ac0070e0d 0x1c381407b800e 0x23e003861c8103)) (q (w 0xcba049c0070d39 0x1c1af4095800e 0x27600381e08133 0xb6a054c0070431) (w 0x1c25740b1800e 0x34e00388168197 0x5c206cc00707b9 0x1c1f240e1800e))) (q (q (w 0x1e003882081c7 0x1f9208ec3a509cd 0x68c1ba81990422 0x48c0d081ba8247) (w 0x4a2092c49f120e 0x127c09141278802 0xfc0924123807e 0x49601f817b0346)) (q (w 0x6aa002c0051179 0xecc06d412b892e 0x7e00f84d081b7 0x3b2010c02109e5) (w 0x9cc03940ed84e6 0x4ce21b81d280e7 0x4a2023c0470149 0xf0409440a58776)))) (q (q (q (w 0x4f61a88128826f 0x4a20a0c3570251 0x1064094414386aa 0x5562218128828b) (w 0x4a20afc4450251 0x40409441038206 0x41608281288203 0x112a094c3e906b1)) (q (w 0x9cc073416587d2 0x4ce0a7813281cf 0xb2023c049008d 0x121410a80e90002) (w 0x1d9c111823c8003 0x14d41b18538805b 0x5b60d481088093 0x1420b8c4970211))) (q (q (w 0x64c2184051880e 0xc342ea85d708ba 0x34404b826c82e7 0x2042668074812f) (w 0x61627c876682f7 0x95412c827103f1 0xab445c87570506 0x6660a283608327)) (q (w 0x2720d0c1030525 0x112422c409d89e2 0x6ae20483c8834f 0x5ea0d6c30908a1) (w 0x114403f409d813a 0x6ce0a184c082f7 0x4da0dac3770475 0x14ca0ddc1010972))))) (q (q (q (q (w 0x3820dec39b0a16 0x6ca070c0c1017e 0x14341bf41b38a46 0x145c0cb87e6837f) (w 0x70e0a084c0832f 0x4040e186450209 0x72609e84c6838f 0x191439880550251)) (q (w 0x6340704055802e 0x200c23387cb0bd2 0x15c1d1803a831b 0x74e04e8081039f) (w 0xc0a0a8c1510761 0xd20ebc4630a0e 0x3420ecc0070f8a 0xecc17c826b033a))) (q (q (w 0x6421a805281a3 0x1ec01b83b3009e 0x194049826b0033 0x18404084f100ea) (w 0x15dc28f865e833b 0xb8411982c50536 0x2b413583d70126 0x67403a84250032)) (q (w 0x21604280928033 0x24a0cec0310a39 0x19404241e180ca 0x34c03a809d0102) (w 0x7640bb81c4810b 0x194049827108ee 0x13c03a809d0102 0x15c02183b3038b)))) (q (q (q (w 0x13c404280d30566 0x1a43da40438032 0xf5c12780d10126 0x214428804305e2) (w 0x27400c84f100ea 0x15c02281c48087 0x2144069834909e2 0xf0c13583b3040a)) (q (w 0x640218267015a 0xa340944043884a 0x14b427f80350992 0x70404981f90f6a) (w 0x2bc00b852b00a6 0x1d417c84cb09da 0x10940308577020e 0x5e02180d50032))) (q (q (w 0x2cc01a874d0339 0x15c029860909ee 0x21603083b3009e 0x2d2057c0ad0691) (w 0x93c04b880f0352 0x18417c83d701ba 0xbc4156856d0566 0x3542b780af0766)) (q (w 0x10c00b808510a2 0x53c0a840178032 0x48a00cc2c5058e 0x40c28d404384ee) (w 0x13741734061838e 0x25e41d8730810b 0x64a05ac659006d 0x5dc40a40d5847a))))))) (q (q (q (q (q (q (w 0x5c0e740dd8996 0x15da091c081013a 0x1cc409b4129828a 0x64e3d6813682a3) (w 0x4f415881bb00b1 0x14ea0cec3fd02a2 0xf603f803d0762 0x49c09e84bb1261)) (q (w 0x1494291800d0206 0x14e2081c145033a 0x57c00641a5834a 0x51e15681468377) (w 0x57c0aa81010451 0xab40a28103020e 0x15dc06e82588207 0xf241e684030136))) (q (q (w 0x19640df409b855a 0xe742dd80370a66 0x5dc00f817d04b6 0x20543cd81b10216) (w 0x376071855508d2 0x37431b817f026d 0x1554234818c81bb 0x24c41f80e300f6)) (q (w 0x104c09b417d83f6 0x132c06e803102fa 0x13c04d8129020e 0x15c03a803b0152) (w 0xa2a06ec145002e 0x340af812701e6 0x4f40e488bf039a 0xa6c2b688510366)))) (q (q (q (w 0x26c0fd865301ba 0x5c02b803b0152 0x7a06ec123028a 0x205423484870f36) (w 0x4a0bec4cb08ea 0x38c03d85550182 0x24a009c1fb011e 0x4c3a6818d8efe)) (q (w 0x2cc0be85770536 0x100c3ee81fd05fa 0x18241e680870792 0x3740d5804f0076) (w 0x2a403a809b107e 0x5c01d8057009e 0x4c3e380348027 0x4e02b804f00ea))) (q (q (w 0x77427381e70751 0x4c043c2ad028e 0x4840d3409b8246 0x5d412c81b503c6) (w 0x139c0cf817f0a42 0x13fc280848c81bb 0x37401880930f6a 0x132c0fd807500f6)) (q (w 0x6dc0ab84588243 0x123c24681b507c6 0x3740d480310a42 0x1f6415a812109ce) (w 0x4c04d84ef0e2e 0x100c1e440318246 0x20f409c819a81bb 0x15541e6846908ce))))) (q (q (q (q (w 0x6340d8847f04be 0x1ec06e85770536 0x5c01d808f01c6 0x10ac0c0884e81bb) (w 0x48627385770fb2 0xad40c7852b0319 0x6a43b381210536 0x1d401880dd09ce)) (q (w 0x4c00b803b0152 0x132c46a40318136 0x1f640ef81f48137 0xab404d80dd86c2) (w 0xffc14f80188137 0x9243b38455006e 0x61c17f855501c6 0x1dc40eb84df02c2))) (q (q (w 0x235439a80850fce 0x23c091809b03f6 0x5c01d80a900ae 0x118c03a85050026) (w 0x372009c031006a 0x178c01e4019855a 0x91c12480048063 0xe040b182ec800b)) (q (w 0x11dc39785330462 0xc84109806509aa 0xec03a8081013a 0x5c00980d300d2) (w 0x12f40808296807b 0x5140cc819d020e 0x2241e74065855a 0xc41758405105a)))) (q (q (q (w 0x142c0df805f0b66 0x154c23b40858a1a 0x223c060817704c2 0xdc2a480ab00f6) (w 0x23c14280851036 0x21608582ad086a 0x22601b87b700f5 0x6408384cb0109)) (q (w 0x5c01d8321055a 0xd408183fd0fb2 0x13c27f80750a0a 0x222042c013007a) (w 0x24c2a0849f070e 0x64265856b0f6a 0x3c15680750026 0x660278065086a))) (q (q (w 0x10e404685cb018d 0x124153408988da 0xa611780290222 0x9f401f84531189) (w 0x97411f80930a82 0x41a04dc04f011e 0x92c2a4808d0ab6 0x206c01b809b00f6)) (q (w 0x158c0148089025a 0xc9c3b7808f0966 0x1f3c0b4846305a6 0x11c3b6804f086a) (w 0x3c00c80350eda 0xf400982ad00ca 0x3e0428075050a 0x137c00cc0490349)))))) (q (q (q (q (q (w 0xa611781110a6a 0x11f2024c0b5009d 0x12c175847511a6 0x16ec087807f0186) (w 0x11a423380e08097 0x38c03d855504c2 0x1fc089853a80cb 0x23ba018c05f0062)) (q (w 0x9cc00a825303f2 0x44414d80310092 0xd9c0498233058a 0x1d4047832100ca) (w 0xd402780170076 0x13fc282850b0a1a 0x1d4007803d0026 0x1b1c08880a2802b))) (q (q (w 0x11cc0dc4031845e 0xc40cd82330f6a 0x11842c985b70036 0x5ac2318467017e) (w 0x97c2aa82610e4e 0x6e04780e300f6 0x10f421c805f0095 0x123c02482fb07b6)) (q (w 0x23c24f81a30086 0x6c4027803b00ea 0xc9c00285548063 0xc401a84630eda) (w 0x1d4027808f0362 0xe043a0400584ba 0x640948577087a 0x44426584df0536)))) (q (q (q (w 0x8cc3da8539058a 0xc603a808f0126 0xc4002805d0051 0x23c00983210036) (w 0x7ec00a804f002e 0x422002c075001e 0x21c01e400f8346 0xc5c2704015800a)) (q (w 0x6c0f8875a8037 0xc618b84928053 0xc4025c52509a5 0x12c01440318eb6) (w 0x3dc1f7401b8036 0x5cc11782d10032 0x66124824701d2 0x6421d80fb07d9))) (q (q (w 0x21c01a40198296 0xb9430240298a0a 0x118c02f81730b72 0x3d40bd84748097) (w 0xfac1f681d105a2 0x11c0a5804b0876 0x6542aa802709ae 0x26040cb87710eda)) (q (w 0xa400a803508c6 0x141ec8321014a 0x1d40478013007a 0x5603d80170076) (w 0x97c0c381e90061 0xa607181fb00f6 0x38c01487cf0069 0x4c002803d002a))))) (q (q (q (q (w 0x139c0868254802b 0x8dc3c180cd04ca 0x62014c2ad01aa 0x14143b6877109ae) (w 0x1fa429c40198492 0x6c411980250082 0x2942aa87670032 0x1db417d8187008e)) (q (w 0x118c01481fb0ee2 0x97400d80350a0a 0x141ec8321002a 0x1d40478013007a) (w 0x1627880170076 0x4e01681af0ecd 0x49200ac0830209 0x6a409b401784ee))) (q (q (w 0x64a00cc4971082 0x6e0d981c30636 0x9608085a100c1 0x14641d7849701c9) (w 0xd04015825e8053 0xae25b84b502ce 0x1322018c4970ba1 0x1714110403d8282)) (q (w 0x46a023c3f103ee 0x59c25b404b89ca 0x1427e405d8c7a 0x18600284fa80bf) (w 0x1e32032c00500d5 0x144a4406b800a 0x216002809480ff 0x4ba043c0050195)))) (q (q (q (w 0x144794095800a 0x1600283888137 0x7aa00ec3af0039 0x20c09b40a382be) (w 0x33c04f40a9853a 0x139a04fc06f0892 0x2d606782bb0416 0xa2205fc2bb0c61)) (q (w 0x159a060c40b01fa 0x1e0c3b140c38232 0x1fc16c82f2818f 0x32e05683c307ae) (w 0x2b4139816d0c1d 0x5c200bc497002e 0x1f82067c1a304e2 0x9bc04884590292))) (q (q (w 0x125c17c81a90106 0xc409583d1075e 0x5e06780170082 0xc6192890b0019) (w 0x10621380af00b1 0x1464261880f1081 0x312041c0a70472 0x4ac188803100ce)) (q (w 0x9f401f801111ba 0x182018c3af092e 0xfc0c1833b06f6 0x592030c3af04fa) (w 0x227a036c07100da 0x1e0a038c13702fe 0x5540dd4091857a 0xcb403581a6814f))))))))) (q (q (q (q (q (q (q (w 0xf9c055807f013e 0x134c160813b0b9a 0x8f4066886504a6 0x1f5a035c013005a) (w 0xebc134845900da 0x164065805302b6 0x1fc102809b02de 0x2b41e182670c1e)) (q (w 0x3e24c800e80b3 0x24fc0a185fb04d1 0xc42d0806080db 0x722018c4990cda) (w 0x79c25c88af09d2 0x72a012c137004a 0xa409f407f8576 0xaac02040298996))) (q (q (w 0x10613383c3040a 0x202c06680bf018d 0x94a04dc2730ece 0x9c4068409f8536) (w 0xbe404b87ac8157 0x126406d40978766 0x5fc0cf853c815f 0x24400640bf826e)) (q (w 0x2462898064801b 0x31601d87bb00ad 0x362063c15d00c9 0x222405240cb8156) (w 0xec0fd82a1019f 0xf7a068c0650196 0x1e5421f84630002 0x3b402b83050616)))) (q (q (q (w 0x36406b81b104ba 0x601a80d1009e 0x19401d821b03f5 0x92412381ac81a3) (w 0x10442aa83f107b6 0x21cc39d84e509c6 0x23c027803508c6 0x9c403840d580ca)) (q (w 0x6065800101a2 0x118c000880300f5 0x1aa000c1fb006a 0x264049406b84e6) (w 0x10fc21e843880e3 0x17dc20883fb01aa 0x118c404804f00f2 0x21c032808f006a))) (q (q (w 0x16401d808783f6 0x7ec038827300d6 0xea035c0010126 0x7ec15083b3019e) (w 0x14c01d407180ca 0x1c40008093010e 0xfec1698438810f 0x1cec271840d0266)) (q (w 0x1c4027808710e6 0x17dc03c806b006e 0x118c0fd80010126 0x6032808f006a) (w 0x18c00f802108f1 0x138c2aa80270486 0x6c4231856509ca 0xec203811d00f6))))) (q (q (q (q (w 0xd413580a500ca 0x143d48080803f 0x54c129815b05f6 0x11426980ef07ce) (w 0x33411e80730026 0xd404d8273005a 0x4e0288064800b 0x10ec21c806307f5)) (q (w 0x23c23188090026 0x13fc003851500ca 0x294002807b00fa 0x17dc03c83b30076) (w 0x401a801f0126 0x101c062400580ca 0x32009c0650076 0x3613880b5114a))) (q (q (w 0x90c03180210791 0x15942728555004e 0x19200fc065080e 0x7c03d402187a6) (w 0x118c01d8013001a 0x1400080350766 0x52c240400d814a 0xc11340138a2a)) (q (w 0xfb4011808d0b36 0x16c42ec843b0aaa 0xfec1f883ff0872 0x202403c85f70042) (w 0x19423184070026 0x2dc1314003811e 0x64401083fb0872 0x101c40480130006)))) (q (q (q (w 0x17dc03c83b30076 0xdc052800d0126 0xa1401a8463000a 0xe032808f0002) (w 0x12d41ae80090185 0x20404e80070aca 0x401a8463004a 0x16032808f078e)) (q (w 0x5340bf809f0591 0x152c46281370456 0xfc030806f0726 0x9f4076801d0022) (w 0x1f1402b84a5075e 0x94001804f000e 0x192006c0350002 0x10441fd40118012))) (q (q (w 0x144c032808f081e 0x46032803b0022 0x49c2b382831115 0x4dc201833d02fe) (w 0x8340538565096a 0x196418580110872 0x13c231800d006e 0x94040809d000e)) (q (w 0xd400180050002 0x172402e400d80ca 0x23c20884150023 0x17dc404809100ca) (w 0x274003800d0126 0x1401d80250102 0x4142803508c6 0x196421c400580ca)))))) (q (q (q (q (q (w 0xdc027804b001b 0x13a00ec065011e 0x102c1fd8037001a 0x36032808f081a) (w 0x15942b482a50039 0x2428a8517001a 0x61c446401d80ca 0x45c0bf853d00f6)) (q (w 0x13c135803705f2 0x76c020811e803f 0xbe40f3879700aa 0x109a010c0ad07ae) (w 0x74010c021040e 0x53c09a401d89fe 0x10407c80bd006e 0xb4c02b824b0112))) (q (q (w 0x1ddc0c583270902 0x7403e807b0aaa 0x12cc00f809300f2 0x13c21a828508c6) (w 0x1dc008401d811e 0x20404e80070012 0xa1401a8463003a 0x23c00180050002)) (q (w 0x3b4161400780ca 0xa4c07f812d0092 0x16d41f680f3011a 0x138c2178555121a) (w 0xa6c15182a50996 0x118c25288891192 0x15c1d78001050a 0x101c04880350f2a)))) (q (q (q (w 0x13c00284350076 0x19404780070006 0xd1418483e08003 0x13421c85e10262) (w 0x18c1f683eb0096 0x1e440480131192 0x12cc00080930bee 0x1c01d84070122)) (q (w 0xc0278005086a 0x194047803508c6 0x9cc0c280588003 0x302001c26b0002) (w 0x21cc233846909ca 0xc07185550e76 0x23c02981fb0542 0xb8423e400380ca))) (q (q (w 0x108c04b83d7013a 0x1fc4578177064a 0x402083c304ce 0x14640104005815a) (w 0x1e00180530002 0x11c015805b0911 0x102c12283ff07e2 0x34c2898555081a)) (q (w 0x17240038081013a 0x1ec0c4800900ee 0x14c0018285000a 0x194047826b0126) (w 0x4138800e8007 0x401780ae800b 0x3e4aa804e800f 0xdc002807b000e))))) (q (q (q (q (w 0x8b2003c1fb0006 0x1cec18080090816 0x14c30481fd0172 0x5c02b83b3009e) (w 0x24c00180370002 0x23c0fd82a1000e 0xecc007400780ca 0xdc0fd800700f6)) (q (w 0xbec49040078006 0x40d482bb03fa 0x3c07887e0801f 0x41d9804f05f2) (w 0x13a003c053000e 0x1c03d83b30a7e 0xe001803700a6 0x1e03d895503f5))) (q (q (w 0x194012887303f5 0x100c05180a8801f 0xc4014800f0122 0x1940008497075e) (w 0x6a40e18066801f 0x39c075826d0b42 0x37c10f80c902b2 0x105c012806d008a)) (q (w 0x74c00082730a32 0x460528003001e 0x16ac01380a10799 0x23c03d803b07fe) (w 0x24420784110012 0x4e032803b01a6 0x7ec15080e3050d 0xfe4261401780ca)))) (q (q (q (w 0x940fd8017039a 0x2c400880130a32 0xc00080d7001e 0x146400d400f80ca) (w 0x640fd83f90002 0x1940528001004a 0x22c0bc859e8023 0xec2aa847b079a)) (q (w 0x18c01c83f08027 0x5e032808f0012 0x274040825d0026 0x24c00880c701a6) (w 0x16001803b000a 0xa6c14981a10029 0x8dc188809d0ace 0x141708333062a))) (q (q (w 0x31c0fd83af092e 0x74c03280010022 0x20a002c0030022 0x132c04e8029004a) (w 0x1941d78001092e 0x12d416883de8023 0x90c00b848908a2 0x2040698555048a)) (q (w 0x444aa81fb004a 0x2ec001803b0cb2 0x3c01b800500f6 0x4604780a5009e) (w 0x1e0278025000d 0x1c040809d0745 0x294002801100ae 0xc01d800f006e))))))) (q (q (q (q (q (w 0xc01d841f000b 0x105c01480b100ca 0x1940018001013a 0x3e464803a800f) (w 0x1c00280650006 0x1d9405883c8800f 0xec0028407013a 0x159403280010006)) (q (w 0xc01d8005080e 0x2ec08a400180ca 0xec000804f0c12 0x1c03d80050006) (w 0x1d4000c065011e 0x1600080848007 0x1e00184db00c9 0xc032877503f5))) (q (q (w 0x4e00280bf0023 0x560028237122d 0x5e003887300c9 0x19400380ab001d) (w 0x9ac29f80368033 0x6403d83b3009e 0x1c009800f0026 0x1ecc049401380ca)) (q (w 0xc03281fb0026 0x6e3cb81368033 0x8cc00d84ff0fd5 0xc03280130126) (w 0x4f4019805e8037 0x7b401e84c9020a 0x14000800b03ca 0x24a005c0050a4a)))) (q (q (q (w 0x1941908013070a 0x54200ec08f0006 0x7e00285230286 0x2c25f81e7026d) (w 0x7c11b877f0536 0x6400980930036 0x10a401d400b8006 0x3405683d68033)) (q (w 0x143420182a3012a 0x1ed42b2856709fe 0x4c04983b3037a 0x2c00e805709b6) (w 0x6400180650002 0x19400e80570016 0x15a006c0810017 0x49c3df88370086))) (q (q (w 0x15941098403067a 0xec3a6801502aa 0x1400880a500a6 0x194001800d0002) (w 0x3400181e1000e 0x340f080028023 0xecc304804e8027 0x44009874d0166)) (q (w 0x194008800f000a 0x58c23b4005800e 0x12fc2e4820d03aa 0xa6c15281cd082a) (w 0xd74004894b0e5e 0x5c0fd85650426 0xc002806901a6 0x194047800d000e))))) (w 0xb0002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have good : Claims4 f s2472828 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u70 Z1097 70),(R Z2326 u125 125),Z3911⟩,⟨(R u71 (R u70 Z344 70) 71),(R u90 Z1417 90),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4026⟩,⟨Z616,Z1751,Z2807,Z4158⟩,⟨(R u90 Z876 90),(R u7 Z1962 7),(R (R Z3312 u96 96) u127 127),(R u90 Z876 90)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u71 Z1152 71),Z2365,Z3935⟩,⟨(R Z442 u26 26),(R u32 Z1485 32),Z2690,Z4063⟩,⟨(R u70 Z670 70),Z1799,Z2839,(R u70 Z670 70)⟩,⟨Z929,(R Z2035 u48 48),Z3382,Z929⟩⟩,⟨⟨Z188,(R u57 Z1229 57),(R u112 Z2409 112),Z3970⟩,⟨Z493,(R (R Z1584 u96 96) u127 127),(R (R Z2747 u113 113) u125 125),Z4086⟩,⟨(R u71 Z726 71),Z1869,Z2896,(R u71 Z726 71)⟩,⟨Z994,(R u121 (R u105 Z2107 105) 121),Z3501,Z994⟩⟩,⟨⟨(R u71 Z301 71),(R (R (R (R Z1345 u28 28) u31 31) u59 59) u155 155),(R u112 (R Z2487 u108 108) 112),Z3998⟩,⟨Z555,Z1693,Z2767,Z4121⟩,⟨(R u1 Z795 1),(R u6 Z1920 6),(R (R Z3103 u108 108) u123 123),(R u1 Z795 1)⟩,⟨Z1041,(R (R (R Z2196 u41 41) u59 59) u171 171),Z3670,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u70 Z1103 70),Z2336,Z3918⟩,⟨(R u1 Z373 1),(R (R (R Z1451 u31 31) u61 61) u157 157),Z2627,Z4030⟩,⟨(R Z628 u69 69),Z1760,Z2813,Z4163⟩,⟨Z900,(R u7 Z1976 7),Z3320,Z900⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1158,(R u112 Z2369 112),Z3945⟩,⟨(R u90 Z457 90),(R u90 Z1512 90),(R Z2694 u114 114),Z4068⟩,⟨(R u70 Z677 70),(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2854 u127 127),(R u70 Z677 70)⟩,⟨Z939,(R u112 Z2045 112),Z3390,Z939⟩⟩,⟨⟨(R u6 Z261 6),(R u57 Z1235 57),(R u112 Z2415 112),(R Z3974 u60 60)⟩,⟨Z506,(R (R (R u32 (R Z1611 u31 31) 32) u64 64) u160 160),(R (R Z2752 u113 113) u125 125),Z4104⟩,⟨(R u71 Z732 71),Z1880,Z2907,(R u71 Z732 71)⟩,⟨Z1002,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3524,Z1002⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1370 u89 89) u123 123),(R u57 (R u50 Z2497 50) 57),Z4007⟩,⟨(R Z575 u108 108),(R u50 Z1707 50),Z2782,Z4128⟩,⟨(R u1 Z806 1),(R u6 Z1925 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z806 1)⟩,⟨(R Z1051 u69 69),Z2276,Z3746,(R Z1051 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u7 Z1116 7),Z2348,Z3927⟩,⟨(R u65 Z399 65),(R (R Z1476 u89 89) u125 125),(R Z2645 u123 123),Z4037⟩,⟨(R u6 Z647 6),Z1775,(R u63 Z2820 63),(R u6 Z647 6)⟩,⟨Z907,(R u71 Z2002 71),Z3328,Z907⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1178 32),Z2380,Z3952⟩,⟨Z469,Z1517,(R Z2699 u114 114),(R Z4074 u60 60)⟩,⟨(R u7 Z697 7),Z1841,Z2859,(R u7 Z697 7)⟩,⟨Z951,Z2060,Z3441,Z951⟩⟩,⟨⟨(R u70 Z273 70),(R u90 Z1312 90),(R u112 Z2471 112),Z3982⟩,⟨Z522,(R u1 Z1653 1),Z2757,(R Z4110 u60 60)⟩,⟨(R u32 Z751 32),Z1886,Z2911,(R u32 Z751 32)⟩,⟨Z1013,(R u105 Z2148 105),Z3602,Z1013⟩⟩,⟨⟨(R u71 Z313 71),(R u90 Z1403 90),(R u50 Z2547 50),Z4011⟩,⟨(R Z579 u108 108),Z1730,Z2793,Z4135⟩,⟨(R u65 Z824 65),(R u70 Z1941 70),(R (R Z3205 u122 122) u125 125),(R u65 Z824 65)⟩,⟨(R u6 Z1069 6),(R (R (R Z2302 u41 41) u61 61) u173 173),Z3866,(R u6 Z1069 6)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1144 71),(R u112 Z2358 112),Z3931⟩,⟨(R u105 (R u65 Z412 65) 105),(R (R Z1480 u89 89) u125 125),Z2680,Z4043⟩,⟨(R u6 Z653 6),Z1789,Z2833,(R u6 Z653 6)⟩,⟨Z919,Z2011,Z3375,Z919⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1202,(R u63 Z2396 63),Z3962⟩,⟨Z481,Z1571,(R (R Z2725 u61 61) u181 181),Z4080⟩,⟨(R u71 Z717 71),(R Z1850 u108 108),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u71 Z717 71)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R u121 (R u105 Z2100 105) 121),Z3488,(R (R (R Z977 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u112 (R Z2483 u108 108) 112),Z3992⟩,⟨(R (R (R Z551 u28 28) u44 44) u140 140),(R u105 (R u65 Z1675 65) 105),Z2762,Z4117⟩,⟨(R u112 Z772 112),(R Z1900 u69 69),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u112 Z772 112)⟩,⟨Z1032,Z2170,Z3661,Z1032⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1410,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z4018⟩,⟨Z593,(R Z1745 u114 114),(R Z2802 u114 114),Z4153⟩,⟨(R u50 Z849 50),(R u70 Z1949 70),Z3301,(R u50 Z849 50)⟩,⟨(R u70 Z1089 70),Z2311,Z3905,(R u70 Z1089 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u70 Z1099 70),Z2329,Z3912⟩,⟨(R u71 (R u70 Z345 70) 71),Z1421,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4027⟩,⟨Z622,Z1752,(R u63 Z2808 63),(R Z4159 u60 60)⟩,⟨(R u90 Z882 90),(R u7 Z1965 7),Z3317,(R u90 Z882 90)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u71 Z1153 71),(R u112 Z2366 112),Z3936⟩,⟨(R Z446 u26 26),(R u32 Z1496 32),Z2691,Z4065⟩,⟨(R u70 Z673 70),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2844,(R u70 Z673 70)⟩,⟨Z933,(R u112 Z2039 112),Z3384,Z933⟩⟩,⟨⟨Z189,(R u57 Z1231 57),(R u112 Z2410 112),Z3971⟩,⟨Z495,(R (R Z1585 u96 96) u127 127),(R (R Z2748 u113 113) u125 125),(R Z4087 u60 60)⟩,⟨(R u71 Z727 71),(R Z1874 u5 5),Z2897,(R u71 Z727 71)⟩,⟨Z995,(R u121 (R u105 Z2109 105) 121),Z3505,Z995⟩⟩,⟨⟨(R u71 Z302 71),(R (R (R (R Z1347 u28 28) u31 31) u59 59) u155 155),(R u57 (R u50 Z2490 50) 57),Z4003⟩,⟨Z565,(R u50 Z1696 50),(R u50 Z2770 50),Z4123⟩,⟨(R u1 Z798 1),(R u6 Z1921 6),Z3158,(R u1 Z798 1)⟩,⟨Z1043,(R u105 Z2207 105),Z3689,Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1105,Z2337,Z3920⟩,⟨(R u1 Z376 1),(R (R (R Z1452 u31 31) u61 61) u157 157),(R (R Z2641 u113 113) u123 123),Z4033⟩,⟨Z633,Z1763,(R u63 Z2814 63),(R Z4165 u60 60)⟩,⟨Z902,(R u71 Z1993 71),Z3321,Z902⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1163,(R u112 Z2371 112),Z3946⟩,⟨(R u90 Z459 90),(R u90 Z1513 90),(R Z2695 u114 114),Z4071⟩,⟨(R u70 Z679 70),Z1828,(R Z2856 u127 127),(R u70 Z679 70)⟩,⟨Z942,(R u112 Z2048 112),Z3415,Z942⟩⟩,⟨⟨(R u6 Z263 6),(R Z1237 u26 26),(R Z2434 u127 127),Z3975⟩,⟨Z507,(R (R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64) u160 160),Z2753,Z4107⟩,⟨Z735,Z1881,Z2908,Z735⟩,⟨Z1003,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3553,Z1003⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1371 u89 89) u123 123),(R u57 Z2499 57),Z4008⟩,⟨(R Z576 u108 108),(R u50 Z1710 50),Z2783,(R Z4129 u60 60)⟩,⟨(R u1 Z808 1),(R u70 Z1935 70),Z3198,(R u1 Z808 1)⟩,⟨(R Z1053 u69 69),(R (R (R Z2297 u41 41) u61 61) u173 173),Z3756,(R Z1053 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1122 7),(R Z2351 u48 48),Z3928⟩,⟨(R u105 (R u65 Z403 65) 105),(R (R Z1477 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),Z4038⟩,⟨(R u6 Z648 6),Z1777,(R u63 Z2821 63),(R u6 Z648 6)⟩,⟨Z911,(R u71 Z2003 71),Z3352,Z911⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1181 32),Z2382,Z3956⟩,⟨Z474,(R u90 Z1525 90),Z2700,Z4075⟩,⟨(R u7 Z701 7),(R Z1846 u108 108),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u7 Z701 7)⟩,⟨Z952,(R u121 (R u105 Z2093 105) 121),Z3443,Z952⟩⟩,⟨⟨(R u70 Z277 70),(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u112 Z2477 112),Z3986⟩,⟨Z524,(R (R Z1661 u41 41) u161 161),(R u50 Z2758 50),Z4111⟩,⟨(R Z761 u48 48),Z1889,(R u57 Z2927 57),(R Z761 u48 48)⟩,⟨Z1022,(R u105 Z2150 105),Z3613,Z1022⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u90 Z1404 90),(R u50 Z2548 50),Z4012⟩,⟨Z580,(R Z1742 u114 114),Z2794,Z4136⟩,⟨(R u65 Z830 65),(R u70 Z1944 70),(R (R Z3206 u122 122) u125 125),(R u65 Z830 65)⟩,⟨(R u6 Z1074 6),Z2306,Z3868,(R u6 Z1074 6)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1146 71),(R u112 Z2359 112),Z3932⟩,⟨Z421,Z1481,Z2681,Z4044⟩,⟨(R u70 Z664 70),Z1794,Z2835,(R u70 Z664 70)⟩,⟨Z921,Z2017,Z3376,Z921⟩⟩,⟨⟨Z161,(R Z1210 u96 96),(R u63 Z2398 63),Z3967⟩,⟨Z484,Z1572,Z2729,Z4081⟩,⟨(R u71 Z720 71),(R Z1851 u108 108),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u71 Z720 71)⟩,⟨Z986,(R u121 (R u105 Z2102 105) 121),Z3489,Z986⟩⟩,⟨⟨(R u7 Z295 7),(R (R u90 Z1321 90) u122 122),(R u112 (R Z2484 u108 108) 112),Z3993⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R u65 Z1679 65),(R u50 Z2764 50),Z4118⟩,⟨(R u112 Z778 112),(R Z1901 u69 69),(R (R Z3100 u122 122) u123 123),(R u112 Z778 112)⟩,⟨Z1035,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3663,Z1035⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1411,(R (R (R u50 Z2566 50) u58 58) u178 178),Z4020⟩,⟨Z596,Z1746,(R Z2804 u114 114),Z4154⟩,⟨(R u50 Z858 50),(R u70 Z1950 70),(R u112 Z3302 112),(R u50 Z858 50)⟩,⟨(R u70 Z1091 70),(R u105 Z2313 105),Z3906,(R u70 Z1091 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u70 Z1100 70),Z2334,Z3916⟩,⟨Z368,Z1428,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4028⟩,⟨Z625,Z1754,(R u63 Z2811 63),Z4160⟩,⟨(R Z894 u114 114),(R u7 Z1968 7),Z3318,(R Z894 u114 114)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u71 Z1155 71),(R u112 Z2367 112),Z3942⟩,⟨(R u90 Z450 90),(R u32 Z1497 32),Z2692,Z4066⟩,⟨(R u70 Z674 70),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2845,(R u70 Z674 70)⟩,⟨Z935,(R u112 Z2042 112),Z3385,Z935⟩⟩,⟨⟨Z190,(R u57 Z1232 57),(R u112 Z2412 112),Z3972⟩,⟨Z501,(R (R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64) u160 160),(R Z2750 u125 125),Z4088⟩,⟨(R u71 Z729 71),(R Z1875 u5 5),Z2902,(R u71 Z729 71)⟩,⟨Z998,(R u105 Z2112 105),Z3517,Z998⟩⟩,⟨⟨(R u71 Z303 71),Z1354,(R u57 (R u50 Z2493 50) 57),Z4004⟩,⟨Z570,(R u50 Z1701 50),(R u50 Z2771 50),Z4126⟩,⟨(R u1 Z800 1),(R u6 Z1923 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u1 Z800 1)⟩,⟨Z1045,(R u105 Z2211 105),Z3690,Z1045⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1110,Z2339,Z3921⟩,⟨(R u1 Z385 1),Z1457,(R (R Z2642 u113 113) u123 123),Z4034⟩,⟨(R u6 Z638 6),Z1768,(R u63 Z2815 63),(R u6 Z638 6)⟩,⟨Z903,(R u71 Z1997 71),Z3323,Z903⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 Z1168 32),Z2372,Z3950⟩,⟨(R u90 Z463 90),(R u90 Z1514 90),(R Z2696 u114 114),Z4072⟩,⟨Z686,Z1832,(R Z2857 u127 127),Z686⟩,⟨Z945,(R u112 Z2051 112),Z3417,Z945⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u90 Z1306 90),(R u112 Z2464 112),Z3976⟩,⟨Z510,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),(R u50 Z2754 50),Z4108⟩,⟨Z739,Z1883,Z2909,Z739⟩,⟨Z1004,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3557,Z1004⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1372 u89 89) u123 123),(R u57 Z2502 57),(R Z4009 u60 60)⟩,⟨(R Z577 u108 108),Z1720,Z2787,Z4130⟩,⟨(R u1 Z811 1),(R u70 Z1938 70),Z3199,(R u1 Z811 1)⟩,⟨Z1057,(R (R (R Z2299 u41 41) u61 61) u173 173),Z3823,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1129 7),(R u112 Z2356 112),Z3929⟩,⟨(R u65 Z405 65),(R Z1478 u125 125),Z2678,Z4039⟩,⟨(R u6 Z650 6),Z1778,(R u63 Z2823 63),(R u6 Z650 6)⟩,⟨Z913,(R u71 Z2004 71),Z3372,Z913⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1193,(R u63 Z2394 63),Z3958⟩,⟨Z478,(R u90 Z1526 90),(R (R Z2721 u61 61) u181 181),Z4078⟩,⟨(R (R Z709 u31 31) u143 143),(R Z1847 u108 108),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R Z709 u31 31) u143 143)⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R u121 (R u105 Z2096 105) 121),Z3446,(R (R (R Z975 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u70 Z278 70),(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u112 Z2481 112),Z3987⟩,⟨Z526,(R u65 Z1670 65),(R u50 Z2759 50),Z4113⟩,⟨Z766,Z1892,(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185),Z766⟩,⟨(R Z1025 u5 5),(R u105 Z2152 105),Z3644,(R Z1025 u5 5)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u90 Z1405 90),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z4015⟩,⟨Z584,(R Z1743 u114 114),(R Z2800 u114 114),(R Z4137 u60 60)⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1946 70),(R (R Z3207 u122 122) u125 125),(R (R Z840 u89 89) u113 113)⟩,⟨(R u6 Z1077 6),(R u105 Z2307 105),Z3902,(R u6 Z1077 6)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1148 71),Z2361,(R Z3933 u60 60)⟩,⟨Z425,(R u32 Z1483 32),Z2682,(R Z4045 u60 60)⟩,⟨(R u70 Z667 70),Z1795,Z2836,(R u70 Z667 70)⟩,⟨Z926,Z2023,Z3378,Z926⟩⟩,⟨⟨Z163,(R Z1213 u96 96),(R u63 Z2399 63),Z3968⟩,⟨Z487,(R (R Z1582 u96 96) u127 127),Z2730,Z4084⟩,⟨(R u71 Z721 71),Z1852,Z2890,(R u71 Z721 71)⟩,⟨Z990,(R u121 (R u105 Z2104 105) 121),Z3495,Z990⟩⟩,⟨⟨(R u7 Z297 7),Z1322,(R u112 Z2485 112),Z3994⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R u105 (R u65 Z1681 65) 105),(R u50 Z2765 50),Z4119⟩,⟨(R Z786 u96 96),(R u6 Z1914 6),(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z786 u96 96)⟩,⟨Z1037,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3665,Z1037⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u90 Z1415 90),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4021⟩,⟨Z599,Z1748,(R Z2805 u114 114),(R Z4155 u60 60)⟩,⟨(R Z866 u26 26),(R u70 Z1951 70),(R u112 Z3304 112),(R Z866 u26 26)⟩,⟨(R u70 Z1093 70),(R u105 Z2315 105),Z3909,(R u70 Z1093 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u70 Z1102 70),Z2335,Z3917⟩,⟨(R u1 Z370 1),(R (R (R Z1450 u31 31) u61 61) u157 157),Z2626,(R Z4029 u60 60)⟩,⟨(R Z627 u69 69),Z1758,Z2812,(R Z4162 u60 60)⟩,⟨Z898,(R u7 Z1971 7),Z3319,Z898⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u71 Z1156 71),(R u112 Z2368 112),Z3944⟩,⟨(R u90 Z453 90),(R Z1506 u26 26),Z2693,Z4067⟩,⟨(R u70 Z676 70),(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2853 u127 127),(R u70 Z676 70)⟩,⟨Z937,Z2043,Z3386,Z937⟩⟩,⟨⟨(R u6 Z259 6),(R u57 Z1234 57),(R u112 Z2413 112),(R Z3973 u60 60)⟩,⟨Z503,(R (R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64) u160 160),(R (R Z2751 u113 113) u125 125),Z4102⟩,⟨(R u71 Z730 71),(R Z1876 u5 5),Z2906,(R u71 Z730 71)⟩,⟨Z1001,Z2117,Z3521,Z1001⟩⟩,⟨⟨(R u71 Z308 71),Z1365,(R u57 (R u50 Z2496 50) 57),Z4005⟩,⟨Z574,(R u50 Z1705 50),Z2781,Z4127⟩,⟨(R u1 Z804 1),(R u6 Z1924 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u1 Z804 1)⟩,⟨Z1048,(R (R Z2221 u108 108) u123 123),Z3696,Z1048⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1113 7),Z2346,Z3922⟩,⟨(R u65 Z396 65),Z1468,(R (R Z2644 u113 113) u123 123),Z4036⟩,⟨(R u6 Z644 6),Z1773,(R u63 Z2817 63),(R u6 Z644 6)⟩,⟨Z905,(R u71 Z2000 71),Z3325,Z905⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u32 Z1172 32),Z2374,Z3951⟩,⟨(R u90 Z466 90),Z1516,(R Z2697 u114 114),Z4073⟩,⟨(R u7 Z691 7),Z1837,(R Z2858 u127 127),(R u7 Z691 7)⟩,⟨Z947,(R u112 Z2054 112),Z3427,Z947⟩⟩,⟨⟨(R u70 Z271 70),(R u90 Z1307 90),(R u112 Z2469 112),Z3980⟩,⟨Z519,(R u1 Z1647 1),Z2755,Z4109⟩,⟨(R u32 Z745 32),Z1884,Z2910,(R u32 Z745 32)⟩,⟨Z1006,(R (R (R Z2142 u41 41) u58 58) u170 170),Z3559,Z1006⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1374 u89 89) u123 123),(R u57 Z2503 57),(R Z4010 u60 60)⟩,⟨(R Z578 u108 108),Z1724,Z2788,Z4134⟩,⟨(R u65 Z821 65),(R u70 Z1940 70),Z3200,(R u65 Z821 65)⟩,⟨(R u6 Z1060 6),(R (R (R Z2301 u41 41) u61 61) u173 173),Z3854,(R u6 Z1060 6)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1139 71),(R u112 Z2357 112),Z3930⟩,⟨(R u105 (R u65 Z409 65) 105),(R (R Z1479 u89 89) u125 125),Z2679,Z4042⟩,⟨(R u6 Z651 6),Z1780,(R u63 Z2824 63),(R u6 Z651 6)⟩,⟨Z916,Z2005,Z3373,Z916⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1196,Z2395,Z3960⟩,⟨Z480,(R Z1531 u96 96),(R (R Z2722 u61 61) u181 181),Z4079⟩,⟨(R u71 Z714 71),(R Z1849 u108 108),(R (R Z2883 u64 64) u184 184),(R u71 Z714 71)⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),(R u121 (R u105 Z2098 105) 121),Z3470,(R (R (R Z976 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u70 Z279 70),(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u112 (R Z2482 u108 108) 112),Z3988⟩,⟨Z527,(R u65 Z1673 65),Z2761,Z4114⟩,⟨(R u112 Z769 112),Z1895,Z3096,(R u112 Z769 112)⟩,⟨(R Z1027 u5 5),(R (R Z2169 u108 108) u122 122),Z3651,(R Z1027 u5 5)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1409,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z4017⟩,⟨Z590,(R Z1744 u114 114),(R Z2801 u114 114),Z4138⟩,⟨Z845,(R u70 Z1947 70),(R (R Z3209 u122 122) u125 125),Z845⟩,⟨(R u70 Z1086 70),(R u105 Z2309 105),Z3904,(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1150 71),Z2363,(R Z3934 u60 60)⟩,⟨Z434,(R u32 Z1484 32),Z2683,Z4046⟩,⟨(R u70 Z668 70),Z1798,Z2838,(R u70 Z668 70)⟩,⟨Z928,(R Z2033 u48 48),Z3380,Z928⟩⟩,⟨⟨Z187,(R Z1215 u96 96),(R u63 Z2401 63),Z3969⟩,⟨Z490,(R (R Z1583 u96 96) u127 127),Z2736,Z4085⟩,⟨(R u71 Z723 71),Z1860,Z2891,(R u71 Z723 71)⟩,⟨Z993,(R u121 (R u105 Z2106 105) 121),Z3496,Z993⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R Z1344 u28 28) u31 31) u59 59) u155 155),(R u112 (R Z2486 u108 108) 112),Z3996⟩,⟨Z554,(R u105 (R u65 Z1684 65) 105),(R u50 Z2766 50),(R Z4120 u60 60)⟩,⟨Z792,(R u6 Z1918 6),(R (R (R Z3102 u108 108) u122 122) u123 123),Z792⟩,⟨Z1039,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3668,Z1039⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u90 Z1416 90),Z2594,Z4023⟩,⟨(R Z601 u5 5),Z1749,Z2806,Z4156⟩,⟨(R u90 Z873 90),Z1952,(R u112 Z3307 112),(R u90 Z873 90)⟩,⟨(R u70 Z1095 70),(R u105 Z2320 105),Z3910,(R u70 Z1095 70)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
