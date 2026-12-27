import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s2475392 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 128655746220096) (lf 548871) (lf 548871)) (lf 3020251173) (lf 12175328513094859710530) (lf 141303419347177)) (node (lf 1712273) (lf 279253966913945622) (lf 12470404363979179180050) (lf 3260687)) (node (lf 120409073885339) (lf 4362575931) (lf 14967070927) (lf 11275378728)) (node (lf 11476967587) (lf 141300197630113) (lf 129758144315562) (lf 16107315312))) (node (node (node (lf 303109) (lf 139652204838996) (lf 303109) (lf 303109)) (lf 3288719403) (lf 5436448837) (lf 16644735156)) (node (lf 29139004465171) (lf 35737953558553) (lf 14899789974) (lf 3326245)) (node (lf 10537361557) (lf 106115557138589) (lf 7181492323) (lf 16107044869)) (node (lf 810742502000967812) (lf 111063963566275) (lf 132507057873069) (lf 136349643374616))) (node (node (lf 110512261243017) (lf 62126769446953) (lf 6376005711) (lf 140203773386943)) (node (lf 30238650327059) (lf 101717107974313) (lf 414381199000682522) (lf 3350935)) (node (lf 10805829787) (lf 69823216705567) (lf 128108608413863) (lf 13422362631)) (node (lf 1035927981061849222) (lf 56629748359235) (lf 61030076833839) (lf 105565196386356))) (node (node (lf 647175) (lf 3959873587) (lf 8781650092566125297862) (lf 3219847)) (node (lf 828750302635278484) (lf 9150449853405433594024) (lf 51133398294605) (lf 3342675)) (node (lf 4362346521) (lf 864796144299327646) (lf 136904835670185) (lf 11274616849)) (node (lf 1400875) (lf 5436416069) (lf 140203773452495) (lf 131953610063926)))) (node (node (node (node (lf 1204357) (lf 116561655005256) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 129206375243971) (lf 9445818464107210014896)) (node (lf 3422724115) (lf 105015642742935) (lf 5704818709) (lf 3195157)) (node (lf 120409073868947) (lf 4094124061) (lf 140202699612319) (lf 12214902838)) (node (lf 29139809902627) (lf 9445602264933595480224) (lf 7584194667) (lf 17046839422))) (node (node (node (lf 1351813) (lf 136354072559706) (lf 1351813) (lf 1351813)) (lf 3154468903) (lf 14832738507) (lf 17249018041)) (node (lf 46732801155093) (lf 35737953542185) (lf 8120868937) (lf 3195179)) (node (lf 14832378013) (lf 35738356244535) (lf 7248560196) (lf 17046683653)) (node (lf 56628540153895) (lf 5704818755) (lf 131957301805228) (lf 102265856147496))) (node (node (lf 368669) (lf 91882494649641645356941328) (lf 6375989319) (lf 140203706269886)) (node (lf 10268893331) (lf 106115288719513) (lf 121510733373595) (lf 3211591)) (node (lf 10671579287) (lf 96114251527134608856825886) (lf 127558852591782) (lf 14630838362)) (node (lf 216195324652584968) (lf 13490512067) (lf 69826438291503) (lf 126455917625396))) (node (node (lf 1695889) (lf 1482805) (lf 7583965257) (lf 3326211)) (node (lf 1269787) (lf 279256166205636634) (lf 761885) (lf 3318163)) (node (lf 725166411895472272) (lf 1581121) (lf 1117024664621220008) (lf 12214255633)) (node (lf 58827831861283) (lf 1044949476249747652) (lf 1144046262788341966) (lf 109963645616186)))) (node (node (node (node (lf 1335431) (lf 131954818023496) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 129207314800843) (lf 9445818463007429755056)) (node (lf 5570256915) (lf 855785096552431766) (lf 14832803989) (lf 3227927)) (node (lf 2214830107) (lf 4094074925) (lf 778321) (lf 13422362629)) (node (lf 3557105701) (lf 5033730115) (lf 7315742765) (lf 102264782405656))) (node (node (node (lf 319495) (lf 136354877866086) (lf 319495) (lf 319495)) (lf 7449468967) (lf 15906513101) (lf 69826438225983)) (node (lf 99516071190675) (lf 66524279119913) (lf 598041) (lf 3178801)) (node (lf 1302559) (lf 35738356211759) (lf 7248314404) (lf 11274616839)) (node (lf 88859811084653856798556166) (lf 97926090784102505085681668) (lf 62129856929839) (lf 119858042454056))) (node (node (lf 1286277) (lf 132504104607913) (lf 14966989007) (lf 141303956250817)) (node (lf 100615985488019) (lf 136901614297241) (lf 999920078253801626) (lf 3195211)) (node (lf 14966579351) (lf 140200686117051) (lf 132506789404873) (lf 16107044871)) (node (lf 101716168335525) (lf 15503794375) (lf 140203907735787) (lf 139650057355316))) (node (node (lf 113260302041222) (lf 252230719546621972) (lf 132505178579145) (lf 3178765)) (node (lf 50031738740763) (lf 105015911211163) (lf 121510263619740) (lf 3252619)) (node (lf 2617548835) (lf 292768064666468384) (lf 495455339820105802) (lf 13422362641)) (node (lf 102815948431523) (lf 1044949476249747592) (lf 62129789829168) (lf 128655343566906)))) (node (node (node (node (lf 1597603) (lf 126458065109076) (lf 1597603) (lf 1597603)) (lf 12684992677) (lf 1053962173398212802) (lf 6577340466)) (node (lf 10403111059) (lf 31339772813353) (lf 1818822) (lf 3211553)) (node (lf 4093911069) (lf 106115557187741) (lf 843875) (lf 14630821978)) (node (lf 99517145063587) (lf 6644392003) (lf 7584194605) (lf 119856968712216))) (node (node (node (lf 1368199) (lf 139653681234026) (lf 1368199) (lf 1368199)) (lf 62126769446959) (lf 8707854109071898132676) (lf 69826371108926)) (node (lf 117110136316053) (lf 66524816023577) (lf 1794139) (lf 3178809)) (node (lf 4228112411) (lf 69823350956063) (lf 56631426072614) (lf 12214255623)) (node (lf 127005875314855) (lf 918844288368394372) (lf 69826572574799) (lf 136350717116456))) (node (node (lf 1679517) (lf 3691421747) (lf 16040714443) (lf 141303889133760)) (node (lf 6715326495144419672198) (lf 106115288604825) (lf 6241869909) (lf 3211601)) (node (lf 2214846493) (lf 105015911309471) (lf 128108608430249) (lf 17046683655)) (node (lf 8560081976655523119240) (lf 15503843527) (lf 140203907735759) (lf 116560447045686))) (node (node (lf 663569) (lf 846777897163456660) (lf 5704933443) (lf 3326221)) (node (lf 102815008792731) (lf 103366643761306) (lf 6376087583) (lf 1187973)) (node (lf 2886000675) (lf 141300197744825) (lf 131407411765419) (lf 14630469649)) (node (lf 102266125508770) (lf 58829979623499) (lf 141303419363561) (lf 109964048269376))))) (node (node (node (node (node (lf 286739) (lf 131954281152576) (lf 286739) (lf 286739)) (lf 3288703013) (lf 120410416455883) (lf 132507057856689)) (node (lf 1204243) (lf 252231819058266134) (lf 1744981) (lf 3293455)) (node (lf 102815008776339) (lf 33539064504365) (lf 17114587355) (lf 12080021509)) (node (lf 11476983971) (lf 7121298999747529801888) (lf 130857655943338) (lf 16643981329))) (node (node (node (lf 565253) (lf 126458467762266) (lf 565253) (lf 565253)) (lf 3288719399) (lf 7315497029) (lf 2039929)) (node (lf 46731190509587) (lf 66524816023607) (lf 696393) (lf 3162407)) (node (lf 12684861595) (lf 851282596235411612) (lf 7181459523) (lf 16107217008)) (node (lf 1368103) (lf 1613893) (lf 131957302051020) (lf 139648178307096))) (node (node (lf 6198790635083801870468) (lf 91880723694654925561987088) (lf 7449747535) (lf 140754603065566)) (node (lf 10256524826167014998022) (lf 101717107974297) (lf 423388398255423514) (lf 3178821)) (node (lf 10805829783) (lf 69823216672815) (lf 131407143297191) (lf 13422878792)) (node (lf 1384489) (lf 56630151028807) (lf 69826438324303) (lf 109963242962996))) (node (node (lf 647199) (lf 3691405347) (lf 1712209) (lf 3227907)) (node (lf 828746454143238280) (lf 1531963) (lf 6241869909) (lf 3178841)) (node (lf 87045020344130017658339344) (lf 1144019871287689374) (lf 1117024664621465800) (lf 11275477032)) (node (lf 32438613270563) (lf 128106595147973) (lf 1144046262788374758) (lf 136351656640566)))) (node (node (node (node (lf 1335429) (lf 119860189937736) (lf 1335429) (lf 1335429)) (lf 11879686315) (lf 129207314784459) (lf 8892402629997261095088)) (node (lf 5570207763) (lf 104465954168998) (lf 414377900465750036) (lf 3227925)) (node (lf 837756402579759250) (lf 35738221977645) (lf 17114587343) (lf 12483338298)) (node (lf 3557072931) (lf 9445602264933327044768) (lf 62129722712109) (lf 92369177608216))) (node (node (node (lf 1613957) (lf 139652607492186) (lf 1613957) (lf 1613957)) (lf 4228243499) (lf 15906480331) (lf 16712016057)) (node (lf 46732801187861) (lf 35737953542169) (lf 5704851481) (lf 3244331)) (node (lf 12684861589) (lf 35738356244527) (lf 7248560164) (lf 17046741118)) (node (lf 56628540137507) (lf 5167980613) (lf 1957999) (lf 105564391079976))) (node (node (lf 630829) (lf 106114751766697) (lf 7449862223) (lf 141304358969585)) (node (lf 100615985504407) (lf 136902151184567) (lf 122610245001371) (lf 3227975)) (node (lf 12819095707) (lf 96114251522628260181950494) (lf 1071984270166769830) (lf 15435874311)) (node (lf 252224121671548936) (lf 127007083520195) (lf 110620845065368920025317422) (lf 128654940913716))) (node (node (lf 1302663) (lf 33538661834789) (lf 101553901283135817486237712) (lf 3350935)) (node (lf 32437673631771) (lf 279256166205571098) (lf 121510733455565) (lf 3162479)) (node (lf 864779649745649808) (lf 35738356162593) (lf 1925227) (lf 12215001142)) (node (lf 10994520702001000833058) (lf 936859236700815496) (lf 1974385) (lf 116560715481146)))) (node (node (node (node (lf 1597575) (lf 136352864600136) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 129207314768067) (lf 811091)) (node (lf 3025491222364862709779) (lf 104465886920854) (lf 14295802005) (lf 3195163)) (node (lf 1946378261) (lf 4094074909) (lf 778273) (lf 13422862408)) (node (lf 3557138469) (lf 5570601027) (lf 7315742797) (lf 105563317338136))) (node (node (node (lf 581639) (lf 139653412798566) (lf 581639) (lf 581639)) (lf 7449600047) (lf 14832738501) (lf 8523726942)) (node (lf 117108257235091) (lf 66524279119897) (lf 991257) (lf 3211569)) (node (lf 2214846487) (lf 35738356211743) (lf 1892455) (lf 11275395112)) (node (lf 88859811120685952352403462) (lf 112713432342723) (lf 69826572574823) (lf 126455112319016))) (node (node (lf 1417349) (lf 864788446778294416) (lf 16040730831) (lf 141304291852528)) (node (lf 10671546515) (lf 106115288703129) (lf 120960977551514) (lf 3293515)) (node (lf 14966841503) (lf 106115691372703) (lf 132506789404841) (lf 16107233392)) (node (lf 97318121824393) (lf 13893165251) (lf 132507192090831) (lf 102266795671606))) (node (node (lf 139273) (lf 270245118056103956) (lf 941365585509941392) (lf 3195149)) (node (lf 50031738707987) (lf 104466222637226) (lf 1826911) (lf 3187075)) (node (lf 2885984291) (lf 292768064398032928) (lf 495455339820105770) (lf 13422960712)) (node (lf 129204227498147) (lf 1044949476249731208) (lf 508967238280806448) (lf 131953878499386)))) (node (node (node (node (lf 873787397950718084) (lf 128657088397396) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 1679437) (lf 2040021)) (node (lf 84672462880915) (lf 31339772813337) (lf 1818774) (lf 3277089)) (node (lf 6241394717) (lf 103916399665325) (lf 876643) (lf 15435874309)) (node (lf 99517413531813) (lf 13356277955) (lf 893005) (lf 126454038577176))) (node (node (node (lf 1630343) (lf 136355548954736) (lf 1630343) (lf 1630343)) (lf 35737416605737) (lf 1695823) (lf 141304358887647)) (node (lf 6641530511650192507012) (lf 66524279021593) (lf 423388948615282762) (lf 3162431)) (node (lf 6375596059) (lf 34638576148511) (lf 60480052314150) (lf 12214919222)) (node (lf 127005875298467) (lf 954873085387358340) (lf 69826572574767) (lf 139649252048936))) (node (node (lf 1679533) (lf 3959857203) (lf 14966972615) (lf 3162371)) (node (lf 1253401) (lf 136902151184553) (lf 6241869901) (lf 3342673)) (node (lf 4362346527) (lf 140200551866551) (lf 136905372803273) (lf 17046757502)) (node (lf 8560118005452542083208) (lf 8486430125394151096454) (lf 140203773485287) (lf 119858981978166))) (node (node (lf 1187977) (lf 1499191) (lf 5704933395) (lf 3162383)) (node (lf 120407194837147) (lf 104466155389082) (lf 8523604047) (lf 10200743941)) (node (lf 6644129827) (lf 141300197744801) (lf 130857723322570) (lf 15436226662)) (node (lf 128654404575394) (lf 58829979639883) (lf 132507192074417) (lf 116561118134336))))) (node (node (node (node (node (lf 548899) (lf 136352327729216) (lf 548899) (lf 548899)) (lf 4094042157) (lf 129206509478091) (lf 141303419347153)) (node (lf 1543675923) (lf 279253966913847318) (lf 5704933397) (lf 3326223)) (node (lf 120407194820755) (lf 33539064504349) (lf 14967070879) (lf 12080685108)) (node (lf 93469629776035) (lf 9445602264933595545776) (lf 1941613) (lf 16644186232))) (node (node (node (lf 1122437) (lf 128657491050586) (lf 1122437) (lf 1122437)) (lf 4228259887) (lf 14027432139) (lf 991288)) (node (lf 46732801122323) (lf 66524279136297) (lf 991317) (lf 3227943)) (node (lf 14832345243) (lf 864795044384964764) (lf 6644342821) (lf 16643981317)) (node (lf 56627600613411) (lf 4899512387) (lf 131957302050988) (lf 98967321215016))) (node (node (lf 7379382255801213173892) (lf 91882494582086001678942224) (lf 6375989323) (lf 140754603065534)) (node (lf 87421443301523) (lf 136901614297269) (lf 122610379350219) (lf 3342661)) (node (lf 12819112095) (lf 69823216672799) (lf 130857454854342) (lf 14227767303)) (node (lf 26940786663461) (lf 12027628456416746422278) (lf 69826438324271) (lf 116560312827956))) (node (node (lf 9961593105864873607174) (lf 3691405331) (lf 7583965263) (lf 3260675)) (node (lf 828750302635278472) (lf 34638576115739) (lf 761941) (lf 3211609)) (node (lf 106113677910169) (lf 1144019871287656606) (lf 1117024664621465768) (lf 12080021521)) (node (lf 58827831877675) (lf 128106595147913) (lf 1080995317913796814) (lf 139650191573046)))) (node (node (node (node (lf 1597573) (lf 126457259802696) (lf 1597573) (lf 1597573)) (lf 11611234469) (lf 120410416439491) (lf 9445818464107209818288)) (node (lf 5570224147) (lf 104465954168982) (lf 14832804037) (lf 3277077)) (node (lf 981871590655615122) (lf 35738221977629) (lf 17114587295) (lf 12885426181)) (node (lf 29140078370853) (lf 9445602263833815416992) (lf 893035) (lf 98966247473176))) (node (node (node (lf 73735) (lf 128658296356966) (lf 73735) (lf 73735)) (lf 7449468971) (lf 14027432133) (lf 140754200363192)) (node (lf 83418980732527781374738436) (lf 66524816023605) (lf 8120868889) (lf 3260715)) (node (lf 14832345237) (lf 35738356244511) (lf 6577225764) (lf 10200743943)) (node (lf 56628540203047) (lf 5704851525) (lf 62129856929895) (lf 109962437656616))) (node (node (lf 9887797121271134814212) (lf 132503030833321) (lf 14027448523) (lf 141304358969537)) (node (lf 10671562903) (lf 101717107875993) (lf 122060556427466) (lf 3342663)) (node (lf 14966579355) (lf 106115691405495) (lf 130857387475110) (lf 15436144742)) (node (lf 252227970163572744) (lf 13893181639) (lf 110621361574202983892762670) (lf 131953475846196))) (node (node (lf 1695879) (lf 270246767524986916) (lf 114912858317001) (lf 3211529)) (node (lf 50029859676187) (lf 270248416591036442) (lf 121510733455517) (lf 3285391)) (node (lf 864779649745617040) (lf 292768064666533936) (lf 61030076801099) (lf 12885426193)) (node (lf 10994736874783114616866) (lf 8560226109437932765320) (lf 62129856716849) (lf 119859250413626)))) (node (node (node (node (lf 1335443) (lf 139651399532616) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 981897982156300482) (lf 811059)) (node (lf 10134659219) (lf 1515577) (lf 120960574849172) (lf 3244315)) (node (lf 6241361947) (lf 106115557187765) (lf 6376005665) (lf 14227767301)) (node (lf 88253503491431971867082756) (lf 5033746499) (lf 925805) (lf 109961363914776))) (node (node (node (lf 1122439) (lf 131957099724906) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 15906480325) (lf 8523726910)) (node (lf 99516339658901) (lf 35737953443865) (lf 8120770585) (lf 3244337)) (node (lf 4228128799) (lf 69823350956087) (lf 60480052543558) (lf 12080021511)) (node (lf 100616656707747) (lf 117111478853827) (lf 62129856897103) (lf 128654135607336))) (node (node (lf 1679493) (lf 1080961228892078224) (lf 13893198023) (lf 141304291852480)) (node (lf 12282159251) (lf 136902151184565) (lf 122060489179290) (lf 3342667)) (node (lf 8191210140627843104918) (lf 140200686117047) (lf 136904835915977) (lf 16643981319)) (node (lf 6789194545579406164104) (lf 127007486173379) (lf 140203907735783) (lf 105565330604086))) (node (node (lf 270353) (lf 270246767524872212) (lf 1080978823360118928) (lf 3244301)) (node (lf 10404224882845128286226) (lf 104466222637210) (lf 6376087631) (lf 3219847)) (node (lf 3422855203) (lf 292766964886405152) (lf 131407546245323) (lf 14227767313)) (node (lf 129205167038635) (lf 1663051) (lf 62129789599792) (lf 136351925076026)))) (node (node (node (node (lf 73733) (lf 131955623329876) (lf 73733) (lf 73733)) (lf 15906349229) (lf 5436448843) (lf 2039989)) (node (lf 1220629) (lf 66524279136309) (lf 1622166) (lf 3293473)) (node (lf 3394471143134332141588) (lf 103916399665309) (lf 811075) (lf 15436128358)) (node (lf 774711505958748292) (lf 13624713411) (lf 892973) (lf 128653061865496))) (node (node (node (lf 40134926082057) (lf 139654083887216) (lf 40134926082057) (lf 40134926082057)) (lf 62125695672361) (lf 5436465227) (lf 141304358887615)) (node (lf 7822230220957683957892) (lf 94300641436780481776779288) (lf 423388948615282714) (lf 3277119)) (node (lf 6375596055) (lf 69823216705591) (lf 495452590436827174) (lf 12483354682)) (node (lf 819747502366670982) (lf 954875284410613892) (lf 69826438324327) (lf 100067638165556))) (node (node (lf 918828892453732484) (lf 3557187619) (lf 16040714439) (lf 3187075)) (node (lf 88520954929301) (lf 136902151184537) (lf 761947) (lf 3227987)) (node (lf 2214830105) (lf 140200551866527) (lf 136905372803241) (lf 10200743953)) (node (lf 8560118009301034123400) (lf 1646665) (lf 131407411994831) (lf 126456051843126))) (node (node (lf 1319057) (lf 34638441930791) (lf 6107586627) (lf 3211535)) (node (lf 102814874558611) (lf 1548349) (lf 8523603999) (lf 10201636888)) (node (lf 3615787041520735256611) (lf 141300197728441) (lf 130857723322538) (lf 15704662122)) (node (lf 1417261) (lf 58829979607107) (lf 141303419363537) (lf 119859653066816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139650862661696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 120410282221763) (lf 9445818464107210014928)) (node (lf 1812111379) (lf 279253416822489110) (lf 46734814781461) (lf 3178773)) (node (lf 120409073901723) (lf 4094124085) (lf 140202699612367) (lf 12214255621)) (node (lf 1351717) (lf 9445602264933595545760) (lf 7584194667) (lf 17046683665))) (node (node (node (lf 1220741) (lf 131956025983066) (lf 1220741) (lf 1220741)) (lf 7449485359) (lf 13758980293) (lf 17249018089)) (node (lf 29139004497941) (lf 66524279136281) (lf 696345) (lf 3162411)) (node (lf 10805813397) (lf 1564735) (lf 7315431461) (lf 16644087928)) (node (lf 56628003282983) (lf 5167947843) (lf 130307833036972) (lf 100066832859176))) (node (node (lf 7379454313395251101828) (lf 91882494649641645491191824) (lf 7449731147) (lf 140754602934462)) (node (lf 100615582834835) (lf 106115288719529) (lf 122610379350171) (lf 3162439)) (node (lf 14966595743) (lf 96111964126363120197550110) (lf 130857454854310) (lf 14228185172)) (node (lf 252227970163589156) (lf 113812943986883) (lf 69826438291535) (lf 119858847760436))) (node (node (lf 1302673) (lf 3959840803) (lf 7583965261) (lf 3293443)) (node (lf 828750302635262088) (lf 279256166205636650) (lf 761933) (lf 3277145)) (node (lf 106113677893785) (lf 1144019321196298398) (lf 1117020816129196200) (lf 12080783412)) (node (lf 58827831894059) (lf 128107132035269) (lf 1144046262788374734) (lf 105565599039546)))) (node (node (node (node (lf 1204359) (lf 128656283091016) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 129206509461699) (lf 9445818464106941382832)) (node (lf 3422773267) (lf 101167352037526) (lf 121510330671253) (lf 3211543)) (node (lf 1286173) (lf 4362575925) (lf 1144036915530023070) (lf 12885991488)) (node (lf 3020234789) (lf 4765294659) (lf 7315742797) (lf 100065759117336))) (node (node (node (lf 188423) (lf 131956831289446) (lf 188423) (lf 188423)) (lf 4228243495) (lf 14832771277) (lf 2089087)) (node (lf 86321931657363) (lf 31339638497305) (lf 991305) (lf 3309867)) (node (lf 14832607389) (lf 69823350956091) (lf 59380205125668) (lf 10201653272)) (node (lf 88858040197222780681601030) (lf 5704884293) (lf 69826572574827) (lf 116559507521576))) (node (node (lf 1286289) (lf 132504104607917) (lf 14027448519) (lf 141304358904001)) (node (lf 12282175639) (lf 136901614297257) (lf 122060556427418) (lf 3162443)) (node (lf 12819095703) (lf 106115691405471) (lf 136905372803303) (lf 15704580202)) (node (lf 97318121824421) (lf 127007486189767) (lf 132507192090855) (lf 136351522422836))) (node (node (lf 1695903) (lf 270246767524986900) (lf 132505178595529) (lf 3227913)) (node (lf 50031738724379) (lf 103916399583387) (lf 121510666272924) (lf 3309935)) (node (lf 1335331) (lf 292768064666533920) (lf 61030076801067) (lf 12886089792)) (node (lf 10994736881380318609451) (lf 1044945627757707400) (lf 62129789829200) (lf 126456320278586)))) (node (node (node (node (lf 1597587) (lf 119860995244116) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 1053955576194228418) (lf 679987)) (node (lf 10403094675) (lf 35737953558581) (lf 14966907031) (lf 3277083)) (node (lf 2214830101) (lf 106115557187757) (lf 51683221176352) (lf 14228168788)) (node (lf 95119098552483) (lf 5570617411) (lf 7584194637) (lf 116558433779736))) (node (node (node (lf 1237127) (lf 136355146301546) (lf 1237127) (lf 1237127)) (lf 62125695688745) (lf 15906611405) (lf 8523595838)) (node (lf 117108525703317) (lf 66524816023593) (lf 1549304248150851608) (lf 3309873)) (node (lf 6375612447) (lf 69823350956079) (lf 60480052543526) (lf 12080701492)) (node (lf 127004935774371) (lf 117111747322053) (lf 62129856897071) (lf 131952670539816))) (node (node (lf 1417373) (lf 1080969475564863632) (lf 14966972619) (lf 141304291786944)) (node (lf 12282224791) (lf 136901614280857) (lf 1810525) (lf 3178833)) (node (lf 1318945) (lf 140200686117023) (lf 136904835915945) (lf 16644104312)) (node (lf 8560118009301034123428) (lf 15503777987) (lf 132507192058063) (lf 109963377180726))) (node (node (lf 401425) (lf 12685090997) (lf 6107603027) (lf 3293453)) (node (lf 10404368998033204142098) (lf 855787295844155546) (lf 8523604059) (lf 1106053)) (node (lf 6644080675) (lf 141300197744829) (lf 131407546245291) (lf 14228267092)) (node (lf 129205167022243) (lf 58829040083011) (lf 62129655382064) (lf 139650460008506)))) (node (node (node (node (lf 172037) (lf 136353669906516) (lf 172037) (lf 172037)) (lf 8707709976289488486564) (lf 5167996997) (lf 1745077)) (node (lf 29138736029715) (lf 35737953558569) (lf 14899789974) (lf 3178789)) (node (lf 10805813403) (lf 106115557138605) (lf 811043) (lf 15704563818)) (node (lf 810740302977712260) (lf 13624729795) (lf 132507057873101) (lf 131951596797976))) (node (node (node (lf 79791760533807327459983364) (lf 139654620758136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446957) (lf 5436465223) (lf 141304358756543)) (node (lf 1237015) (lf 106115288719541) (lf 423388948615217178) (lf 3309887)) (node (lf 6375858207) (lf 69823216705583) (lf 131407277777095) (lf 12886007872)) (node (lf 1035920284480454790) (lf 1630279) (lf 61030076833871) (lf 102266661453876))) (node (node (lf 647185) (lf 3557187603) (lf 16040845519) (lf 3195139)) (node (lf 720660063086346376) (lf 136901614182553) (lf 6241869853) (lf 3277139)) (node (lf 4362346525) (lf 140200551833759) (lf 132506789159081) (lf 10201735192)) (node (lf 8560118009301034107016) (lf 4899528773) (lf 140203773485263) (lf 128655075131446))) (node (node (lf 1450129) (lf 279253966913945638) (lf 6107586579) (lf 3244303)) (node (lf 120407060603027) (lf 35738222026805) (lf 69825364451359) (lf 11274616837)) (node (lf 11208532131) (lf 141300197728417) (lf 1071986469458493610) (lf 16107044881)) (node (lf 3288703019) (lf 12175256455500821782594) (lf 141303419363505) (lf 126456722931776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x210614e82a30f81 0x21043ea82ad0f79 0x211615b87a69087 0xab43ea48478faa) (w 0x212e067849c9093 0x192426c2cd01c9 0x1bd433e484f8cfa 0x214600380650cbe)) (q (w 0xe82429c1ab035a 0xf1e1e38855881a 0x18d242bc3d10931 0xc5417a4859867a) (w 0x217628384cc90b7 0x1bcc338485f8822 0x1c430c04d0cb6 0x2196209858090c7))) (q (q (w 0x14da32dc65b000d 0x198433948678b5a 0x19f4434c04d0ce7 0x21b62ef807090d7) (w 0x160c10e842b00b9 0x64c430486f8afa 0x197c0034861800e 0x21ce08484ce90e3)) (q (w 0x21d61ae850d0c91 0x134a43bc35d00e1 0x192c32148798856 0x146c2c6857090f7) (w 0x21fe2e7858290fb 0x146c440c5870ae5 0x22160fb85829107 0x7aa443c45d00e1)))) (q (q (q (w 0x147400348898442 0x14aa445c6610cbe 0xeb4296488d8a32 0x96c183826c911f) (w 0x1ab637686ac9123 0x15542a448938d2e 0x225e23b8714912b 0x1522365c6f10d95)) (q (w 0xf4424e489987a2 0x1a9637886a49137 0x128244ec5190a59 0x1654390489f8a06) (w 0x228e20984d49143 0xa32452c5ab0a8d 0x13dc31b48a7857e 0x22ae1a8885a9153))) (q (q (w 0x22b6280841109a9 0x1a4a457c5951119 0x3dc33e86938dea 0x112c31a467d80ca) (w 0x110c31948b18c6e 0x22d61e885449167 0x142c45bc5e10c85 0x22ee1ad82f49173)) (q (w 0xa3245ec1b90a8d 0x16cc29b48bf869a 0x14c2461c5191183 0x146429c48c58b2a) (w 0x232628c8534918f 0xd5445348cb8b66 0x8c010889c914f 0x233e2e38632919b))))) (q (q (q (q (w 0x1c0a468c39b07b5 0x233438d48d384b2 0x235618382e8919b 0x19ae032866b0d09) (w 0x1af2342c4411165 0x1941a386810dda 0x1af62a788cc868f 0x14c2459c3350c6d)) (q (w 0x21ea35ec6bd1142 0x8435e48a18ba2 0x68c2a346bd8046 0x235e19a8634919b) (w 0x127a46cc5d70a89 0x6d414748db879a 0x237e1e6849c91bb 0x1512470c5510a8d))) (q (q (w 0xd5432348e3879e 0x1764237860e91cb 0x1164226860e91cf 0x23ae21983bc91d3) (w 0x221a46cc3d911b1 0x23b6321864706ae 0x772477c2c70515 0xef2478c2c70372)) (q (w 0x1b3a479c39d084e 0xfe443146cf8de6 0x12ec07780f307fa 0x7960f281e9097a) (w 0x172c34186e90ddd 0xeb429445cb80ca 0x23d6054826e8ddf 0x13232dc65d0cb5)))) (q (q (q (w 0xbfc1b7465d8ce2 0x23de053826e8ce3 0xdd247cc2590501 0x192104c2090406) (w 0xea4438486b90d6 0x1bd432f46618cc2 0x146c2c385288cbf 0x163c1d7852890e3)) (q (w 0xca4140458f8a36 0x23f61d5852891f7 0x14da47fc2bf0719 0x11a42fb49018b7a) (w 0x241623485ee9207 0x22a2483c5bd0a69 0x105c26a4909865e 0x243628d852a9217))) (q (q (w 0x1532487c1bb0a91 0x16bc31949118376 0x245612085f09227 0x245e28c81ab0a6d) (w 0x1d7c48cc0cf01c9 0x1ec14a82b31237 0xb24072491d80fa 0x2a4138491f819e)) (q (w 0x2486312878484e3 0x1ec1e8855507e1 0x64444649238102 0xae448d876a924b) (w 0x1f403d82950546 0x249e12c826c9237 0x24a62d685210a69 0x392495c19104d9)))))) (q (q (q (q (q (w 0x1ec496c0cf05a2 0xc9c31b492f80fa 0x1d7c05c80e69263 0xa5414e82a70ece) (w 0x15ea499c07d00f6 0x16543c049358bd2 0x24e60c181fa926f 0x1df63be85d10c19)) (q (w 0x39a49dc2ad0c49 0x24f63af80b905a6 0x242a49fc3a30a51 0x1924a0c0170212) (w 0x161c486467f8cfe 0x251619786349287 0x1daa4a3c3270515 0x15ea48ec933123a))) (q (q (w 0x6dc2a349338b56 0x252e1df84989293 0xe0a4a6c3270c69 0x16ac2be494f85b2) (w 0x254e2ca86ee92a3 0x36425049558a32 0x17ba4abc01707ae 0x26448549598b2a)) (q (w 0xa5c140495b802e 0xd84324495d84b2 0x258612085f692bf 0x9b24b1c35b0525) (w 0x1bcc375496584b6 0x190c1a886588dd7 0xe7420b49678c92 0x25ae379867a92d3)))) (q (q (q (w 0x25b628c851b1059 0x191a4b7c75700e1 0x25ce1af89718a1a 0x21de038887712e1) (w 0x25d612d82590fa5 0x1fac4bbc4a30fd1 0x25ee01c807092f3 0xa324bec14f0935)) (q (w 0x17ba4bfc3530196 0x260623485ad0b12 0xa4a4c1c15306c5 0xcbc3ea49858376) (w 0x262642c8635130f 0x262e130833d05d1 0xa2a4c6c1b911dd 0x1bcc363498f8372))) (q (q (w 0x168c02d85a48d8f 0xbcc091886e8b47 0x146429b45a585f6 0x117c0a880709323) (w 0x265620783a09327 0x6c28583d30931 0x265e06b80d500e2 0x33c4ccc4b30f2d)) (q (w 0x20724cdc2c7117e 0x146431686511182 0x208425888090ac2 0x1c5c06789970f2e) (w 0x230616387470eee 0x23024cbc5610c59 0x6e440c81b50346 0x17c2460c2c70516))))) (q (q (q (q (w 0x230440f499d8b2a 0x230616388bf1336 0x5a60a0811f02d1 0x13cc24c83bf1195) (w 0x20844cdc5b30c66 0x1944326899f903a 0x1c24d0c5610c5a 0x268e3a387770a16)) (q (w 0x17924d2c5030c91 0x126432483cd10da 0x1d1c3bb80cd1346 0x1892436c64f0a66) (w 0x26a63cb89a7854e 0x1f644d0881f10da 0x142c43b486d9182 0x1ddc43688778c8e))) (q (q (w 0x17ac329486d8e8e 0x230a4d5c86d1342 0x16cc31a862504fa 0x7740bf81c09187) (w 0x9444d6c55f03be 0x1d1c02089ab103a 0x12624d5c8c10a66 0xefc31989af89e6)) (q (w 0x207c4d589989363 0x230c3ec49ab9342 0x5fc0d048c39182 0x77c0ee8315062e) (w 0x2074128855f070a 0x1c5c02088c31367 0x21b441089a1103e 0x268440f89a91356)))) (q (q (q (w 0xbd2436c8c10fb2 0x268630e80bd012e 0x3940b289a30935 0x49c1bf89a10ca6) (w 0x1c5c02080e301ca 0x14cc3a38381135a 0xe0602080e51182 0x1ddc46188771041)) (q (w 0x265c40f89b30e8e 0x21b438b80410702 0x21de27986328703 0x208440e85b30936) (w 0x1272461c64d0ca2 0x7dc17949a18792 0x26a62de86329347 0x266440f49ab89ee))) (q (q (w 0x21b61c0886d1186 0x21b44cb89a7103d 0x23043ec83810f2e 0x15144c984988703) (w 0xe0440c855907a2 0xf4424e87770e8e 0x15121c0c3811032 0x68c0eb486d8b56)) (q (w 0x392461c283030e 0x60c17949938082 0x6060c081a0934f 0x26b604b81210179) (w 0x26624d9c5871035 0x26d616d881f05b2 0x19cc35943818702 0x1a339c243009a))))))) (q (q (q (q (q (q (w 0x64c121465f8cbe 0x165435882730bee 0x27417e82590de6 0x26c17a87c50cf6) (w 0x34c081861d00ca 0x6dc038801b0262 0x15142a383d907ae 0x16e423488190aae)) (q (w 0x208440e85bb0b66 0x1ddc38b864d0ca2 0x70c3a387750e8a 0x202446087d906d2) (w 0x18b233dc5ab0702 0x16cc40c86b38aae 0x16ac322882105b6 0xc5c218805c9183))) (q (q (w 0x18241c2860f0632 0x230440e855d04a2 0x1ddc38b85ab0cf6 0x11a44ac443185b6) (w 0x2024328881d0cf7 0x19ea460c4310702 0x10c61c088090862 0x207433dc55d0c59)) (q (w 0x10c616d88c10862 0x2022460c4dd102d 0x207c1c089b7895e 0xa7431243818862) (w 0x13437486768863 0x26e62ca89028cef 0x26ee053831304dd 0xd144dec4fd0c6d)))) (q (q (q (w 0x8cc118827e937f 0x25ae4b580649383 0x270e2cf85a100b9 0xe1a4e2c14d05e9) (w 0x10407349c7823e 0x20742d986349393 0xd4441083270ca2 0x194a4e5c8190702)) (q (w 0x27364e5838106a2 0xfc24e7c41108c1 0x12cc1e687970082 0x26dc40f855f08de) (w 0xd3c03889cd13a3 0x272c40f87470eee 0xf6443649cb8702 0xd3c03883270c6a))) (q (q (w 0x272c2ab87470eee 0x27361c083511042 0xf3c2ac886d0c69 0x10442ee857a90db) (w 0xc9c43689b693a7 0x1d1c3bb834f00e2 0x272c1a8882110db 0x272e4e6881f0702)) (q (w 0xd4441085b31299 0x273640c881d0702 0x75a4eac2350be1 0x168444281a10382) (w 0x16ac2de86091036 0xd44410834d0e2e 0xd3c03888e91032 0x9443a387770702))))) (q (q (q (q (w 0xc9c2ae861d0c6a 0xd4441089cd1396 0x274440f48e98702 0x1ddc1a7807111d2) (w 0x26d44e683810e8e 0x23a44e586b291d3 0x208443688e88d67 0x1acc40f838106a2)) (q (w 0x1ace1ec854c8703 0x13321c0c9b50701 0x16c192486d8822 0x26d609784f111d3) (w 0x272e0b082ab06dd 0x23ca4e6c20b04ad 0x109c4b448f38056 0x26b601389ac92d3))) (q (q (w 0x67a0b4c07d02d1 0xa40ce419f8052 0x68601481a0833b 0xef21dcc02b0771) (w 0xe40df43bd8056 0x70601c81c0837f 0x95a0b5c07d02d5 0xe40de425780fe)) (q (w 0x36601b80d8837b 0x2222443c03b110d 0xd4022488983fe 0x10e01a8042808b) (w 0x94a0b6c07d02d9 0x1fc12a425380fe 0x2f601380bc84ab 0x11d205dc0270175)))) (q (q (q (w 0x20423944758102 0x11e01a804688e7 0xf6a1ddc02b0775 0xac47543db8076) (w 0x234601d88d091d7 0x6024e6c07f1399 0x1e42354181841a 0x7600e803e88d7)) (q (w 0xf1201fc0230761 0xc40d943b18066 0x6be01881ae8367 0x6520d8c0310361) (w 0x1dc12141958042 0x2b600f80ac8487 0x9220b1c07502c5 0x1dc122424980ee))) (q (q (w 0x91e03b8246848b 0x25fa061c02f0185 0xb7c4c943c58592 0x274616f899692ff) (w 0x255a476c03b11d9 0xc442949578026 0x275e2ca852a90a7 0x1a331c663000d)) (q (w 0x199c00346658cca 0x1e33480068ccf 0x132334c6750099 0x1a04032404d8cf2) (w 0x19634180648ceb 0x120233cc6dd0901 0x1b7c24046818dc2 0x1a0e37986a28903)))))) (q (q (q (q (q (w 0x1aea351c6f30d4d 0x1bd434446a78de6 0x1aa637a86a88d13 0x19ba35dc6f50da1) (w 0x1bc4345466f8de2 0x1a4637886908d17 0x19e2331c6f10cc5 0x1bb433246798de2)) (q (w 0x19d637686748ccb 0x1b4a34ec6e90d39 0x1ba433346d18dd2 0x19637480648ccf) (w 0x1a350c6c10d41 0x1b0402640078d82 0xde01b801a809b 0x6a036c06d0035))) (q (q (w 0xe400d4035806a 0xee01d801a8073 0x6a035c06b0035 0x1cf400d46c18e92) (w 0x1b76399801a8da7 0x6a36fc74d0035 0x1cdc00d46e18e5e 0x1bb63a1801a8dd3)) (q (w 0x6a378c74f0035 0x1d5c00d46f38eb6 0x1cbe39d801a8deb 0x6a399c73f0035) (w 0x1d4c00d47378e8e 0x3e00780708037 0x1c2008c01100e1 0x1bdc03840138026)))) (q (q (q (w 0x1cc016801c80e3 0xb60128044803b 0x11a021c0250085 0xa40c04045804a) (w 0xd60128034808f 0x1b02038c6f900e1 0x1c2c36941818e32 0x1b4e38086dc8d83)) (q (w 0x1b8236ec71d0dbd 0x1c1437446df8dfa 0x1ba638986ec8dc3 0x1bca376c71f0de1) (w 0x1c9c37a46f18e56 0x1bd6384872e8de7 0x1cda37bc70f0e65 0x1c8c00d47138e2e))) (q (q (w 0x1c660c7888c8037 0xca414f81a904fd 0xad41ba472384c2 0x8442c1472f82c2) (w 0x104c1d042118af6 0xca414f836c8e67 0x96c154892a8e6f 0x1cf60c888908e77)) (q (w 0x1cfe3c682d10f79 0x1d0e2bd82110b51 0x1d1e01d80390a99 0x15f23a4c0590215) (w 0x85e12a82170416 0x1123a6c0d50519 0x12c4409404580f6 0x12cc3ca474f8f42))))) (q (q (q (q (w 0x18da3a7c74f095e 0x163441a4753867a 0x146c29447578b2a 0x1f9c45987d28eb7) (w 0x25b42c6852893b3 0x27763ad883893b7 0x15c24efc14d0215 0x244c3ef49e18b5a)) (q (w 0x20e24f1c7530fc2 0x27764ee89e58b1a 0x261e31b8753130d 0x279e197833d0fa9) (w 0x20924c3c98713b1 0x148448049d989ba 0x27a60b085169203 0x27ae01d80370939))) (q (q (w 0x115c2c1821103f1 0x27be4e1857a93db 0x27c60fb89c30af9 0x1f7a4f9c4dd1055) (w 0xa943c549f58b1a 0xaec3c749f7854e 0x21aa4fbc9f70f4e 0x16924fcc46708ca)) (q (w 0x116c1f849fb83ee 0x143400949fd88a2 0x137441449ff8a16 0x280e130827e9403) (w 0x1e9a39dc2ff0e75 0x1ef2502c7a5053a 0x281650282a50562 0xac43e04a078c4a)))) (q (q (q (w 0xab43d24a098f56 0x2142504ca09056e 0x1a4c4274a0b8a3e 0x282e28e8a0a941b) (w 0x3d2348c6910cfd 0x283407a4a0f8222 0x28460f28572941b 0x199605686650d19)) (q (w 0x1a361a0833f10d5 0x1862509c44f08e5 0xcf41404a158a42 0x11f40788850942f) (w 0x6a44804a1988fe 0x1cbe120872e9437 0x9b2363c6c70d85 0xa3250ec303031a))) (q (q (w 0x28861648a1f819e 0x22d422f81510a1d 0x126a511c8571136 0xf142874a25819e) (w 0x33c44d4a2788b6 0x28ae50486249453 0x126a516c47f0cc5 0x28c62798a2f817e)) (q (w 0x1e2a519c4a30f59 0x12943dc4a35894e 0x107421e8400946f 0x1a6436a81630a2e) (w 0x146c28f865f000e 0x14b251cc3990e76 0x287251dc613090e 0x129440b4a1d84b6)))))))) (q (q (q (q (q (q (q (w 0x28fe252883e947b 0x1512520c5af10b1 0xf442a88a438b9e 0x291e22b8968948b) (w 0x14c233ec22d0cf9 0x6444b24a498322 0x165c23385ee9497 0xbb404380f6949b)) (q (w 0x293e34986a903da 0x2946137811305d1 0x294e009800f0071 0x9ba52aca250e9d) (w 0x295e12d83050156 0x27e252cc1f30af9 0x8de2f885ef046e 0x1e3a52dc4670a2d))) (q (q (w 0x1d7a52ec2dd0596 0x1f8a497c76b125e 0x1a440614a5f944a 0x20da348c2811382) (w 0x1dc0e649c18a36 0xf64529407380e6 0xca43f241cd8376 0xbfc4e54a61900e)) (q (w 0x150400881be94c7 0x126c24e828f0a02 0xb7431683c5019e 0xa0451886368a83) (w 0x29960c181f89463 0x299e23c847b0cbd 0x1982445c51f1115 0x222c30c852d04ce)))) (q (q (q (w 0x19861e8854c84cf 0x99a534c5511169 0x129c3c642679476 0x1e8451088049477) (w 0x9bc05484a50fc6 0xcf4193825b060e 0x287c3d04a6b865e 0xa5415882af0fc6)) (q (w 0x28dc19e832714d6 0x1da4133884e94d7 0x218a536c5410e72 0x147c28e859d0b36) (w 0x1864298805f00c2 0x294242848914da 0x18b413986bd0156 0x24bc12d83070322))) (q (q (w 0x1224462879e80bf 0x64431682730ab6 0xc1c251805f0f2a 0xcfc19e834104b6) (w 0x18639e82af052a 0x1fe428c85550ffd 0x121425186190c5a 0xa54030819104e6)) (q (w 0xcbc12d83070e7a 0x129c2a0878a80c3 0x1843b187a70f56 0x186535832f067a) (w 0x295c13780a501ed 0xa6452f48c584b6 0x1e844278693118a 0x129425387550f06))))) (q (q (q (q (w 0x13cc51b84b9060e 0x9ca51bc4fb09fa 0x29ae0c88a5f8156 0x1864356856f03d9) (w 0x23140c484850d2e 0x96c4b28a1d04de 0x28943ea4a6d845a 0x294133405f80be)) (q (w 0x1bec427819104e6 0xaa402f875d0e5a 0xc1c53682950532 0x17e11684b904b6) (w 0x18b42d9855b0f6d 0x23141e882950f66 0x1eb433a86970932 0x129c02f87610e62))) (q (q (w 0x13f427d8a370946 0x18d431b822d09e6 0x96c18382e905ce 0xac4525405f8972) (w 0x1bee052827284cf 0x7b4024818d01ee 0xba4173817b0ade 0x17a51bc25b0c32)) (q (w 0x15043d1405f80c2 0xabc3f2883f100e 0x1cf414c82b10552 0x17e02f87890f76) (w 0xe00180050901 0x1d12030c0cf01c5 0x28943cb4a4b8c36 0x153c3164a6d8fb2)))) (q (q (q (w 0x164c291857094df 0x198c4348a4f07ee 0x13ec318867f109e 0xcfc1a0825b060e) (w 0x148e2798a2487ef 0x287a2c9c18d04e5 0x1f8c3d08a4f864e 0x20c2539c33d14e3)) (q (w 0x6441394a758b7a 0x29e650f87e294ef 0xabc158829514e5 0x15043cb4a738e7a) (w 0x1ddc53dc7d90ff6 0x1cf4157832f067a 0x29ce02f8a730c36 0x12cc3d58a210f15))) (q (q (w 0x1e9c197832714fb 0x186c3dc4a7f867a 0x29cc3d78a7f1503 0x99c40f4a7380be) (w 0x13cc31b4a7f860e 0x19f2541c27b14da 0xba41738635013e 0x13f412d830704de)) (q (w 0x2a0c4dd8a8589f6 0x1dd425c825b0c6e 0x96c5184a838e8a 0x2a0e54187d9150f) (w 0xa6415482af14f5 0x29ee3bb8a7f1506 0x454284b30f05 0x7b42b786190cf2)))))) (q (q (q (q (q (w 0x1a5c34586ad015a 0x8b427e80f70d2a 0x18d431b8189010e 0x287413782e905ce) (w 0x12e412d830712ca 0x96c1838a508003 0x15bc30d80008adf 0x148c3d0400194f6)) (q (w 0x1a5630d86798fc6 0x18da528c0110de5 0xa6415882af0d2a 0x19f2000ca7b0002) (w 0xba41738635010e 0xc1c27e84fb04de 0x15bc398876104b6 0x44369456f8c6e))) (q (q (w 0x1404009800f0cfb 0xacc3c58a250a0a 0x2a0434ac763140a 0x29cc00087af0ade) (w 0x2082000c05f0972 0x186c41f456f8c36 0x29ee39e87ba94e7 0xac45394a7f8002)) (q (w 0x1eec4108a7f14e7 0x2142000c05f0002 0x12ec0bb84470732 0x17e23b80a50c32) (w 0x17c53fc61b0f5d 0x9bc3198a7d0f72 0xcfc19787a712ca 0x22a41938341067a)))) (q (q (q (w 0x1cc43d884dd09ee 0xc1c39e87610dfe 0x145a02fc00104b6 0x1a6c2008163083a) (w 0x3bc33586750daa 0x18cc223856d0732 0x13dc30c84bb097a 0x28043aa878308ee)) (q (w 0xd0412d881f1052 0x139446046ff867e 0x1f6c50f87989183 0x1d2c2aa874092cb) (w 0x18b435e85191472 0x12f407780f30946 0x96c23b86190976 0x1e5a35ec4f70682))) (q (q (w 0x1af451cc7d9143e 0xc9c37f88c112ca 0xac41578a708d7b 0x186c02f82950532) (w 0xa6414a80010d7a 0x17c15782a90562 0x1bfe29186368d7b 0x1af445487db0f32)) (q (w 0x17c0008299055e 0x25ac35c82bc8d7b 0x129c25d8447094a 0xaf627b863308ee) (w 0xa541598a1f0f15 0x1e9c15e87af1502 0xd0419e833f065e 0x1ec426e88a9064e))))) (q (q (q (q (w 0x17c35e87610e62 0x287c3d1405f8002 0xa5414c82af0fca 0x29cc53d42bd8e7a) (w 0xc9c15e46b99042 0x11742f442bd8f76 0x28a42ad8583093a 0x128c3168815019e)) (q (w 0x12ec0f283f51072 0x1f9441f87a30a46 0xa5414c82b1055e 0x1d64394873d08ee) (w 0x7844f9882b0f0e 0x1eec15e82e70d72 0xc1c12d800100be 0x1d9c2a0878c8003))) (q (q (w 0xcbc3e0833d0f7a 0x44370405f894e 0xaf63b3800f0026 0x28943de82611461) (w 0xc040b0836e8a47 0x13cc2918a3a8d73 0x12943e7805f0c6e 0x11ce21284728d7b)) (q (w 0x1e343e7805f0dfd 0x1bfe25187c280bf 0xa1c0d487c90aaa 0x13cc24d862d017e) (w 0x9843e782950c6e 0x129402f87bd067a 0x17e25386bd0f4a 0xb942238a0b0c31)))) (q (q (q (w 0xb9625e84bb01e6 0x18dc3198341067e 0x13943b287350e06 0x17c3e3847709ee) (w 0xcbc51087c080bf 0x1d4c31b87bd064e 0x25965128a068d7b 0x1f3c3c686bd09e6)) (q (w 0x1af63e787d10966 0x12cc3c649f38002 0x29c619786b89417 0x1c6250bc261142d) (w 0x186c4f947198b3a 0x43e8805f0f8a 0xd0419f884e8003 0x27ce30d87c480bf))) (q (q (w 0x1294539ca250f41 0x2a0625287ae94fb 0xc1612d830511ed 0x20a247bc4a50fb1) (w 0x25c05d4a83894a 0x28943cd40bb8242 0x58c33a869a9513 0x2a2e0a684d28d37)) (q (w 0x298a546c0ef0979 0x137c5464a8f865e 0x1a561588694951b 0x1a543d88a4f1151) (w 0xac43c58a05052a 0x1ee234ac6250566 0xc9c53c4a4f8e7a 0x19e43d082950c6e))))))) (q (q (q (q (q (q (w 0x1ee45278299055e 0x2a2c26646958d2a 0xe6c1f183b8949f 0x2a2e30d869494f3) (w 0xc0e12d83030b25 0x18da2c9c44f08e9 0x146430c4a91865e 0x2a5625387fa9527)) (q (w 0xa3254bc6c90761 0x22d2068ca5301a2 0x6240f64a538aaa 0x45c088827305da) (w 0x27e208bc04904b6 0x1d428b49f980f2 0x11a425b4a9980f2 0x45c34d4a9b8a2e))) (q (q (w 0x17c37386a91536 0x6241fb41178cea 0x8413946e7813e 0x16642f84a9b803e) (w 0xabc39e4a9d847a 0x1a342dc881c953f 0x2a62273c4e709ca 0x139a54cc77509ca)) (q (w 0xc9c51c44e789d2 0x110c28b4aa1867a 0x222c34c805f02c6 0x9cc05284850c32) (w 0x2a6c19783410322 0x29ac319825b060e 0xc1c54d84e71542 0x110e54c863304b6)))) (q (q (q (w 0xcf419384e51471 0x2044514882e89cf 0x16e42e387e10f3e 0x78c0d981c88d33) (w 0x11ac17685b3047a 0x1a9428b80f7003a 0x1a6c34986db0cde 0x1a6402f866b0cfe)) (q (w 0x139c55080a50946 0x124025818d0606 0xd04183825b0886 0x18cc197833f067a) (w 0x1224524418d9532 0x1d442ca819104e6 0x96c183818d0e8a 0x244c2dc8116831b))) (q (q (w 0xcbc19f8341103a 0x11dc17241178c66 0xcfc1a08623022e 0x45e319825b1536) (w 0x128c3a58a530e81 0xcc3a287511196 0x2a640c684dd022e 0x2a7c52e86330b56)) (q (w 0x1b9a08bc33d060e 0x2a6c448826f143a 0xabc4dd84f7060e 0x129c3ba418d84b6) (w 0x63447a87448367 0xc1c12d82af0366 0x1f84512879e831b 0x5ec242861883c7))))) (q (q (q (q (w 0x3dc1768a9b07ee 0x17c34984f7014a 0xc1c1a080ab09f6 0x14442f9417b84b6) (w 0x29dc0bd8599047a 0x78c12d83070c62 0x1da20bdc33d09e6 0x1ce20f1c75d144a)) (q (w 0x5ec39682e5944a 0x13cc0c68a6d03c6 0x45e19e8651022e 0x287a0bdc2af11e9) (w 0x279c0bd879305a2 0xc9c19781170ff6 0x2a1208bc30704b6 0x96c4dd88a90e8a))) (q (q (w 0x18dc0bd82af0366 0x2a1a0bdc30704b6 0x18dc2798a6d0532 0x62452f418d82f6) (w 0x28dc23d8a6701ee 0x19d442786af0d2e 0x8b41748a9b00ca 0xb920c4c25b05ce)) (q (w 0xbc018872d050e 0x78c14c8a30805f 0x63431a802f0312 0x18dc27984fd09f6) (w 0x22a4183825b02f6 0x1a540008a8b022e 0x1eb452987b2805f 0x18cc25185ab0b66)))) (q (q (q (w 0x13cc5128a34822f 0x1eac32887b7022e 0x45e19e832f0f4e 0x16cc3d98a531465) (w 0x1e9a0bdc5ab0f5e 0x298c14b878b144a 0x5ec3db86510f56 0x13cc4278693118a)) (q (w 0x22c431a813b045a 0x22a417482e70c6e 0x1cc454587af022e 0x4183802f0ec2) (w 0x222a017c69504b6 0x205208bc1910df6 0x108c2f7417b895e 0x1294410418988ce))) (q (q (w 0x78e0b080ac831b 0x12ea116c30704cd 0x23340e4426788ee 0x19a454e823d0b56) (w 0x19b43318555003a 0x45c05580a5102a 0x186c41083ad075e 0x9cc419851d0a3e)) (q (w 0x16544928a490a56 0x201c328883d0322 0x20fc53d82a9055e 0x1e1c3dd8307045a) (w 0x96c01787290eb2 0x13dc3e3401d8002 0xe7421383b8822f 0x8b606b82bc8393)))))) (q (q (q (q (q (w 0x1af211ec4af0f85 0x34401c42e5803a 0x15140dd83cb079e 0x16cc3e485550a8e) (w 0x18cc3b387050b56 0xc9c19e87bd0596 0x27ca068c7c30c6e 0x1f443e680d10946)) (q (w 0x432b801d05ca 0xcf411687bc81a3 0xf343e485b30c6a 0x8b624c849b07a2) (w 0xc0e234863112b1 0xaf21fbc5bb0c69 0x126424d83d9019a 0x16cc3e484b10f1a))) (q (q (w 0x8b43e183030c6a 0x1f443e680d109e6 0x13944f940d1803a 0xc0e15a8a70845b) (w 0x108e3288a910f81 0x2894291829f0f79 0x108c27983030f1a 0x34432887c1065e)) (q (w 0x743e887a505ca 0xaa440240018002 0x12a43fd401d8562 0xb9628d861881a3) (w 0x21c2039c19100e5 0xcfc1fb4423875a 0x1e403b85f4867f 0x12160c889428887)))) (q (q (q (w 0x7b2244c2ab11e9 0x12f2273c1730402 0x173c2a3451188ee 0x4400980368a47) (w 0x17ce29088668b33 0x218a336c04107dd 0x14b42cd859d074a 0x27c30a825d0a56)) (q (w 0xaac13a826d014e 0x97c137466f861e 0x8bc1414695813e 0x52406c46998502) (w 0x1b6e47684988d7b 0x251a373c38f0761 0x218237dc6350346 0x10a402e47398316))) (q (q (w 0x218626784d5025e 0xbca433c41f007d 0x185413648c586b6 0x644465c52b0c2b) (w 0x23b618782a9119b 0x5e6114817903d5 0x250e17a820f05f5 0x24324a3c10109a5)) (q (w 0x51c0b5490d8326 0x27ce25387169377 0x6a50ec45709a5 0xea44314a338b2a) (w 0x191a51ac0ab075e 0xfca51bc3510c9a 0x9402a83ef0b26 0x50c0b545938056))))) (q (q (q (q (w 0x1c7251cc0e701c6 0x90439b471d8aaa 0x9c01280608e6f 0x1434285807094bb) (w 0x9c0128a3894bf 0x12cc3794a6b80a2 0x12b625686de94ef 0xdb253dc33504fd)) (q (w 0x26f208cc3730232 0x1be436d43418682 0x1c044ea81d48db7 0xa43128295054a) (w 0x1c240e085ab004a 0x176400d85870bc2 0x1c7c006800b0012 0x1b6a37cc0710bbe))) (q (q (w 0x117c37c87270c9a 0x129438b46db80e2 0x1c0625286f28df3 0x1c7e1ab864d12e1) (w 0x1c7c4dec4310de5 0x3400580090db6 0x187c37c49d58e12 0x1c7c3798a858e0a)) (q (w 0x2754006800b0012 0xde413c46db8db6 0xa4324864306ee 0x19344de4377804e) (w 0x341bb86e10c86 0x1b6c384800b0012 0xde614e86f286ef 0xdda36dc39107fd)))) (q (q (q (w 0x1be4379437794be 0x2c004861d0c3e 0xde451846f9801a 0x3a426784f10c36) (w 0x243a982e909e6 0x144006800b00aa 0x604183833d04c2 0x34005833d1152)) (q (w 0x2437c86e10012 0x1c2c384800d0016 0xbd20c0c3770e56 0x18dc25e832701d2) (w 0x10c4384437989ee 0xa0409e86368863 0x170c4b5413d868a 0x1be60de854c868b))) (q (q (w 0x187c16984ad0e2d 0x10c4382831504f2 0x3400580090052 0x18b2014c181004e) (w 0x1c720c0c6510ab6 0x60400d85931336 0xb74006800b0012 0xb4c25386de85a7)) (q (w 0x2400584a30dd2 0x1c9c1bb872b001a 0x186c38942d38052 0x34014872705a6) (w 0x27ca014c00b0012 0xc3c47a42d38c36 0x241698a7686ef 0x7ea169c00d0016))))))))) (q (q (q (q (q (q (q (q (w 0x19c2038c0710bbe 0xbe2218c2970652 0xc3c1b644ad83f6 0x6c2338c1c50b27) (w 0x1c432446df8d4a 0xc9c19486c105e6 0x14c006800b0012 0x1c6014870f0e12)) (q (w 0x9406f80bf0501 0x1c2e12c8297004e 0x1c3c16986fd0e12 0x14c19280710052) (w 0xa4028816b04d2 0x1c6224853480a7 0x9c02a84ef0929 0x1b4a015c0510056))) (q (q (w 0x29ac16f830f1256 0xac38b84a50e4e 0x1c2412c870f052e 0x24006800b0a06) (w 0xb4c37e802900a6 0x14e2a985468057 0x5ac169870b0df9 0xac395833500a2)) (q (w 0xae014870f0e12 0x126a02ac0bf12b9 0x9c01280df1376 0xac066802580a2) (w 0x9e01482d30dfa 0x17d2014c5d10cb1 0x9c542402b88d2 0x14430e872680a3)))) (q (q (q (w 0x1912013c0270e0a 0xb4e327805186aa 0x13be16480cf117d 0x1c1632485f90c8d) (w 0x18da384c2890941 0x192209bc135026e 0x15ea385c5df0a0e 0x9a387c4cd08be)) (q (w 0xd6c322471794ba 0xe9428e852c8e3b 0x1c9e2de86348e3f 0x71a395c99b0035) (w 0x12820c7c23b031e 0x141424d423b87b6 0x22f62a988bc91eb 0x92495c5db0c89))) (q (q (w 0x1bf438b80cf0592 0x2430d86f30966 0x1c4c013800d0016 0x96006800b0012) (w 0x129c37e82d10e2d 0x943808025004e 0x26006800b0012 0xa42005c2cf0cf5)) (q (w 0xd344c7400d858e 0xea439c4025858e 0x12943894027875e 0x16cc3a386dc8dfb) (w 0x21ba380c0090b56 0x2402e47178012 0x1ce600489c280bb 0x1d1a2d2c0090b49))))) (q (q (q (q (w 0x2401d47478012 0x21be00489ea8077 0x1b201cc0090071 0x2401b406d8012) (w 0x1ae004806a806f 0x27ea4ddc00913dd 0x244f849bd8012 0x73600481cc9387)) (q (w 0x21822ccc0090b31 0x8fc43540098012 0x1f0439187be90c3 0x21ae3d287c90f7a) (w 0x9fa4eac5ad0f95 0x133a4f5c259052e 0x8429849ef943a 0x4c37a40238046))) (q (q (w 0x27c63b58011001e 0x23f24f9c3570c8d 0x185429649fb8b36 0x4e408a8a0c8c2b) (w 0x28b208ac4c30976 0x4bc02e4a0d88fa 0x8941fb4a1d886e 0xc6c18e805c87ef)) (q (w 0x28b60fb85808637 0x15c252ec1bf051d 0x9443044a5f8b0e 0x6740e7838294d7) (w 0xbcc17a8183023e 0xd3415f82790516 0x48442d419d80ae 0x1df20cec34d033a)))) (q (q (q (w 0x20403f85850b1a 0x29de08484d28efb 0x14aa542c5950a51 0x42417c4a878b1a) (w 0x2a6620984cc9517 0x1106220844b0bdd 0x18d254dc5c90c69 0x218254ec5bb0686)) (q (w 0x25405e48618472 0x1ec02780e701ca 0x129c3bb404f80fa 0x13a54fc61b01cf) (w 0x2a7c3af82df0c3a 0x156445a4a9f8c36 0x2a8e25287849543 0x1e14552c2a30c49))) (q (q (w 0x1dda54fc76b153e 0x18743b34aa78c36 0x2aa61cf83da8ecf 0x682555c4f71165) (w 0x2ab60ef81dd02fe 0x9b2557c5ab0c69 0xa7c0c88259061e 0x2a7c3b187671563)) (q (w 0x1d8c14f89210ed6 0x14da3b3c76b153e 0x1892490c5190352 0x246c3124a9f856e) (w 0x1ddc253892e9237 0x18da497c27b0c36 0x2ad627e8ab38672 0x1e12102c2050489)))))) (q (q (q (q (q (w 0x1d9e3b3892f1236 0x16142ad86ef0ee5 0x1e04328860d0c1e 0x20403f85ab0b66) (w 0x20628c87670ede 0x1fc03e894d0715 0x9640c8827080ff 0xaf43b587630ebe)) (q (w 0xb5416582db05ba 0x1e04328807f052a 0x1dbc03380691336 0x1dca03fc0810ece) (w 0x1fc3bd84a31246 0x206551807f954e 0x1f403d84b31279 0x1d9c3b780810eee))) (q (q (w 0x1dda03dc07f0f0a 0x1e142528625123a 0x1ec15e807f00fb 0x264203dc06900ce) (w 0x1fe2e48635045e 0x23ba040c5d511c1 0x5c4295438b86aa 0x96414141718a3e)) (q (w 0x186c25987848507 0xd4432240e781ce 0x1d9e2e8864f0c1f 0xdbc1ba82250489) (w 0x1dae2ca8924844b 0x1e242ca877d0f01 0x5405e477380f6 0x1df60da828a8ef7)))) (q (q (q (w 0x1dde252861f0eed 0x1e123c0c1f70af9 0x1f415e47778eee 0x1f603480670eee) (w 0x1ec3c4864b126d 0x1f203dc77300fa 0xc3c46647738c3a 0xb7416f876f0ec6)) (q (w 0x39c3af804f052a 0x19c3b982bd00f6 0x1f430d807d00d2 0x19e28c86ee809f) (w 0x1cda034c4fb119d 0xa6c137407b8602 0xc1c137407d8152 0x1bbe1ad828a81cf))) (q (q (w 0xc3c39bc297124d 0x1d8e19e8a028ebf 0x1d1a3b7c04f12f5 0x13c00780130022) (w 0x1bda3b9c8e30e8f 0x13c008800f0026 0x3c00986dc8eef 0xfca3c2c04f0022)) (q (w 0x1af23c4c3ef089e 0x115455446bd8132 0x219e1c88866919b 0x241a470c5db0a99) (w 0x117c4f648e38a42 0xdde155837691df 0x1a6a483c51b14bd 0xac4312469b80ea))))) (q (q (q (q (w 0x24762538a7c9237 0x9a017c62f005d 0x164448640278042 0x24362b589da8b23) (w 0xa4a017c269005d 0x3c4f88039006e 0x13c28689ff0022 0x1f541bb878e9247)) (q (w 0x35c06687bd0fb2 0x35c24d49278936 0x24de02081dc925f 0x126249ec04103bd) (w 0x25ee285864908ba 0x44009800f10dd 0x221a4edc04f06be 0x15ec3ab49ed829e))) (q (q (w 0x10b41de4a038b0a 0x126252fc3ef07e2 0x2a8e2858a7d879a 0x2a9e28585df0c85) (w 0x190a554c1510edd 0x6fa55bc5d90a16 0x2ae616782fb0306 0xfa43a184350af5)) (q (w 0x10d622d845108ae 0x7d455dc12b0649 0x49c02080e2957b 0x126a0b6c16b02da) (w 0x10cc2784abf819a 0x23cc26a84cd024a 0x113421284749583 0x49421784f09587)))) (q (q (q (w 0x2b1656184d5099a 0x24a429a8933101d 0x68c11a81d69267 0x14e43d78903030e) (w 0x1f143fd88ed115e 0x165428c893312aa 0x2b1e251880c9267 0x24ce4998ac99032)) (q (w 0x28b422e801310dd 0x2b2e02787571406 0x2074566c0671021 0x1874499c933105e) (w 0x189c32683bf0c36 0xf342cc4acf8c52 0x42c21b8acb159e 0x52404c812509e2))) (q (q (w 0x126c30d84d5099a 0x13c2cc4acb809e 0x1f344ea87c8959f 0x2b46253879e93ab) (w 0x14a2569c4a70f35 0x3c5674ad58a32 0x2b5e027849b159f 0x1f7a56ccad31031)) (q (w 0x276c3e5880112ba 0x16ac324857b064e 0x2b4c28c85351252 0x2b6e326861d15a2) (w 0x2b6c06680c90b31 0x2b76027849b017e 0x24a42d5857b1035 0x206440e85190a6a))))))) (q (q (q (q (q (q (w 0xefc49983cd15ba 0x193430d86290c4e 0x13c56749338c3a 0x1fac0548790959f) (w 0x257414b832904de 0x2a543c94add861e 0x25d44938add152b 0x2b7446487c895bb)) (q (w 0x19242d5857705f6 0x53c06b80cd0292 0x1f0a2bbc49b017e 0x1f343e287c912aa) (w 0x1eb41d687ae95bf 0x14a429c81a303ae 0x2b7c56489250a32 0x2a8c2c18047139a))) (q (q (w 0x168c2bb8acf08ba 0x19341df861d1266 0x186c24d86290c4e 0x165456d881c8aef) (w 0x3342c280bf0c36 0x2b3a499c49b159e 0x1ae24e6c649029e 0x1efc564c2a10652)) (q (w 0x2b6e3e087bd0f1a 0x2b3c06b80cd15ba 0x273431e857905e6 0x105402c805b064a) (w 0x126422a839f0832 0x24ca192c49b017e 0xc942bb8a0308ba 0x12641df861d0c9a)))) (q (q (q (w 0x27b432143258c36 0x42a20cc04f0c8e 0x230c39b45778132 0x39a461c30f052e) (w 0x1f9c499c29b0152 0x249c46187930ff6 0x28ec3e248c392ea 0x16543f948c39186)) (q (w 0x15c12b88c2924f 0x102c2bc84f105f6 0x5242f28043099e 0x18f456780d7019a) (w 0x18a432680bf0c3a 0x2b2c46683f308aa 0xc945608627158a 0x186c24c849b0832))) (q (q (w 0x15c2784257809e 0x115412b89cc9187 0x126c20c83251596 0x49408542578932) (w 0xd82192c4d5099a 0x6443d449cd829e 0x1ea43b587ee9407 0xa5c47d4a3b8fe6)) (q (w 0x2b2e281825691f7 0x18743e284770f8e 0x215c12b4add8c36 0x2b7e214841684af) (w 0x2b863df82610f79 0x12ec11984470b95 0x1dba2e5c6370c66 0x54c2a3854508b6))))) (q (q (q (q (w 0x186c4a987c495c7 0x1f0a572c61d0a36 0x2b9630e8ae514a6 0x1b8434f80830cb5) (w 0x7840c283a1032a 0x68c1df81c507ea 0x220c0c381750402 0x264429a85f110fa)) (q (w 0x18641d183a9115e 0x1f1439a8add150a 0x163428d87030c36 0x1f442b585eb13aa) (w 0x2b9430e87c91336 0xc2428a811c8107 0xffc07980a3151a 0x1aec533865f1112))) (q (q (w 0x8844fc884f0d52 0xea40b9820108ca 0x163c29585ef0be2 0x21f42c6851b150a) (w 0x95a0e2c4e51106 0x146c4a987c30bd6 0x80630e861b0f8a 0x1f0c10088570bc5)) (q (w 0x15ac30d87c512a6 0x20c2f5861d0a36 0x145628682bc8403 0x20c100845f0c3a) (w 0x20c100845f0bce 0x8b2041c56b0bd6 0x16ac31942018c3a 0x1bfa2c7c4f3045b)))) (q (q (q (w 0x1a7e30d87c514d2 0x1f242c780830f9a 0x1f4430e88770b7a 0x12ac3c6458f8c3a) (w 0x34c082809a90ef 0x2b760db81da94cf 0xeb4572c58d0eb5 0x187430d87c50f86)) (q (w 0x21de066887695cf 0x45c26a83f510f9 0x215c3e485bd0c66 0xf3415e81490fa2) (w 0x2b9c24d861d0932 0x25f415e41178b1e 0x192c43d86470bb2 0x187404187cd022e))) (q (q (w 0x20c28585148107 0x15ca041c61d022e 0x56c4fc411783c2 0x189c21a85148b1f) (w 0x187404187cb0c8a 0x187428582bc886b 0x1bfc21a851582a6 0x10d630e861b0f8a)) (q (w 0x1f2c2bd84570579 0x1bfe0a9861d0106 0x10d432585150c89 0x14440478a0e886b) (w 0x14144bf87c70002 0x14560ab84f302a2 0x1444000808f01e9 0x26ec3e38041021e)))))) (q (q (q (q (q (w 0xaf422b850113fa 0x4dc42786930a2a 0x1d9430d87c50e6a 0x8cc10080830f96) (w 0x1f342ad88cf0c6e 0x18cc52987c90b66 0x13cc30e84350fa2 0x24fc1f4408f809e)) (q (w 0x11aa288c51908b6 0x1f1c36b84bb083a 0xaf4098850512d6 0x23c28b84630a22) (w 0x233c30c87cd0ab6 0x294c3e485190b66 0x129c251878d0f86 0x1d9430d87c50e6a))) (q (q (w 0x80431986370466 0x187421a87d109e6 0x140428282bc811f 0x1f1404784770f8e) (w 0x1ef2047c61d0c36 0x194414687c11166 0x10d43e884f30c52 0x5442ca87cd0dfe)) (q (w 0x16142bd8457057a 0x187404187cb011e 0x102c13387c68a23 0x22cc3e0831900ba) (w 0x186c3e282f503ea 0x10d43e8820109e6 0x5341fa86ff0afa 0x16142bd8457057a)))) (q (q (q (w 0x187404187cb011e 0x1d4c3df4201809e 0x10d43e884f30402 0x82c12942018c3a) (w 0xb2c167860904cf 0x8043de828d0c56 0x115c15e81510a22 0x15ec2be86ff0f9a)) (q (w 0x1f2c04785850b2a 0xa32047c61d0106 0x1f32100c15102a6 0x10d63e487d11336) (w 0x1efa288c50d0fa1 0x18cc28845158002 0x23c2d5845f057a 0x1662047c61d09e6))) (q (q (w 0x1e3406480cd07b2 0x23c255849b0932 0x13c30e861b0f8a 0x187404788570f86) (w 0x95c03387c28a23 0x14443e4899b0fa2 0x186c3e285eb0b2a 0x1f12288c08f0c3a)) (q (w 0x1f243e1861b00ce 0x21dc15e45998c3a 0x1264466857b0ba6 0x23c28887cd0936) (w 0x186c3e280830f96 0x11ca304c61d0f86 0x1614304444d889a 0x8c433f44738b32))))) (q (q (q (q (w 0x198c14386351162 0x98430c847b08f2 0x7dc3df8287867a 0x34c3de886f02de) (w 0x1f1439a813101ae 0x14643b287030c36 0x14443e688a10fa2 0x2fc30e80830f96)) (q (w 0x187415e808f0936 0x182616f89c88b33 0xa1a37fc1ff0489 0xbec43787bf02de) (w 0x524069814f0f7a 0x166415e813101ae 0x126405f83cd0792 0x1f1439a84730936))) (q (q (w 0x14643b287030c36 0x1f3445087d10f92 0x20c3e5808f0a22 0x173c34f408f8c3a) (w 0x1f3404187cb011e 0x26a041c61d0a22 0x34c035408f829e 0xa1e2ec864282df)) (q (w 0x1f0c06683cd0579 0x12bc24d878d0932 0x11ce04187cf0966 0xaf623981530579) (w 0x1ef2239c4730a16 0x266c3e44511854e 0x1a7e2af89368b33 0x1e3439ac0cf11bd)))) (q (q (q (w 0x20c3e782bd0966 0x21de04187cf047a 0x237e04184af0f9d 0x157c2ac85990f99) (w 0x1041e6849913fa 0x21dc50288df0f86 0x12cc3c684730fa2 0x189404187cf057a)) (q (w 0xbe215ec0830f9e 0x52c26744738202 0xf6424c459982a6 0x237e22a849890ef) (w 0xa4a2bbc1490aed 0x156444c493781aa 0x24fe2ab85469133 0x103e00c840f03f5))) (q (q (w 0x105622a839f0829 0x19ee16d86510cf5 0x1b024bfc6890d1d 0x13c008800f0026) (w 0x7e60fc85808d83 0x27124fcc4eb09a5 0x4942bb49c582a6 0x135444f84cd141f)) (q (w 0x151a574c45915cf 0x13c147854913da 0x13c009867c93db 0xc6e027831a8cfb) (w 0x2bae41e83351005 0x1bca576c76f0525 0x1434285801113fe 0x16340334aef809e)))))))) (q (q (q (q (q (q (q (w 0x1434285800e95e3 0x25ba577c04f15de 0x25be02785070a12 0x2946027801314a1) (w 0x287a34ac2ab0d29 0x8640d04af3859a 0x2a1e28d8a8695eb 0x13c27684eb00b9)) (q (w 0x2466166891895ef 0x4c008803b0a95 0x2be6027876f001e 0xbd40fa810100b9) (w 0x214a57dc04f05e6 0x1c5a23cc47908f6 0x13c02e4717809e 0x221e027888680bb))) (q (q (w 0x10a016c04f0059 0x13c39c4043809e 0x169602785a48e73 0x4a4ffc04f13fd) (w 0x13c0074013809e 0x460278010801f 0x26f24ddc04f1375 0x13c4e149bd809e)) (q (w 0x73602781cc9387 0x222a0c04f0a81 0x13c50e4009809e 0x28761a6828a809f) (w 0x2bf628d858d0ae5 0x2bfe18c831700b9 0xa9e15c82a70fa9 0xa9c3c982a30f1d)))) (q (q (q (w 0x404205805c854f 0x172580c4cf099a 0x130218fc321063e 0x6e41474b0389c6) (w 0x19142ec8ace960b 0xd162e28344960f 0x1282584c35b0c91 0x19643214b0b93fe)) (q (w 0x2c3e2f08ace961b 0x1aca2a5c5590a95 0x6ee0dd80110bc2 0xf5c1ec800f0075) (w 0x2c4e160898e9623 0x128208bc11705e5 0x2c5628680d70a86 0xa3a58bc5d7159d))) (q (q (w 0xd4c3b782bf159e 0x2c6e06a84a09633 0x2c7622f81530021 0x2c7e00780130de1) (w 0xbd2590c9ed1319 0xf5c2a64b23869a 0x2c9e3b78548964b 0x116166804501bd)) (q (w 0x2c3a594c30f06dd 0xf5c01d4b0f81ae 0x2cb6209857a9657 0xa42029c5d500a5) (w 0xf4c5854b2f8196 0x27fc5124b0b8026 0x2cce2598a889663 0xd7c5878887093d))))) (q (q (q (q (w 0x153259ac6470c86 0x1d1c0368b0b0512 0xd7c31e81bb1622 0x261459584a08377) (w 0x6ee0dd8649161e 0x2c6c3248543126d 0x2c2c1af8b109617 0x2cd2585c0151636)) (q (w 0x248a0ddcb0b0376 0x1d1c0dd850b0c82 0x6ee0dd850b0a1a 0xbec4e2820f03f5) (w 0x142c3b74923829a 0x14342858ace9617 0x2c2a59ac8571136 0xf442a54b0b8a1a))) (q (q (w 0x163e2c783728a97 0x2b3a1a5c6bf0695 0x2cde1ec86bf819a 0x2cee24c8b398936) (w 0x19220cdc19b04f1 0x66456e42798bb6 0x27bc4b484d28333 0x9442a981dc95bb)) (q (w 0x2c7e0088b1e967b 0x2cfe0a7814905f5 0x167c39c831b08e5 0x10dc2bd44738afa) (w 0x2d0e28084cc9683 0x2d0c22a84cb0931 0x246c3e849ef93de 0x18325a1c83f0f76)))) (q (q (q (w 0x20da5a2c2530caa 0x6443da4a7594ea 0x25b4296890d0f96 0x2d1e1f184988a5b) (w 0x14da5a4c3551619 0x49c05e4b4b8a42 0x1fd205ec0e301ca 0x48408541278002)) (q (w 0x2d364cd87f28243 0x2d3e00087f70fde 0x13425a8c5010931 0x425a9c1530296) (w 0x140c2664b5586ba 0x2d6625987a296af 0x1eec41989e51249 0x16640084b5b8fa2))) (q (q (w 0xe6c1dd49ef93de 0x266c41d439b87c6 0x20cc4f2806696bb 0x1e425afc821102a) (w 0x2d8e3f58b61894e 0x25c0904b658002 0x2054211883c812f 0x1faa090c8211072)) (q (w 0x1d241de4b678002 0x1d262698013001e 0x20824eec63713b9 0x23e43f14a3f947e) (w 0x210442448f98c4a 0x1f8c14b88049093 0x6a42f948499092 0x18ac01b8a5c96d3)))))) (q (q (q (q (q (w 0x4a5b5c4d30212 0x155c37c4b6d8a02 0x2dc6084886e96df 0x25a20cfc19f043d) (w 0x1bb246fc4cd11be 0x4c0078ae595ca 0x2b740a588df0a0e 0xea46fc9ef0746)) (q (w 0x126456780d507a6 0x2dd62cc849b16e7 0x2c445bbcacf0939 0x3c4374b798a02) (w 0x2df62808b7b8026 0xd9c2cc89ef16ea 0x1f4246fc8df0b32 0x25bac7e5053a))) (q (q (w 0x280c3df4b7f8c3e 0x2df25c1c0011703 0xe740364b858b32 0xc9c4ee4b8792d2) (w 0x2c7a4eec3a309e6 0xd6c4ee4b898c6e 0x21740098ae493bb 0x16641d189dd06ca)) (q (w 0x2b740848b87099a 0x2e221b2c8df13de 0xd941a884f30a02 0x2b740848b87099a) (w 0x27bc193859911be 0x237e2f3874686cb 0x20ca4eec25b11a9 0x20e440a883d1302)))) (q (q (q (w 0x20fc5ba862495cb 0x3c22b8a769713 0x21cc5c384cc9717 0x1d264798748970f) (w 0x2d4c3a488ef0999 0x2d74418474991e6 0xec44f48ef907e 0x4c0078b5d959e)) (q (w 0x27bc1b2859910be 0x2e164f78b84971b 0x2c7c14782c7005d 0x10443b786c1159e) (w 0x2e141b38363099a 0x16645c6861f057a 0xaf64f783650e92 0x17a21b3c86d001d))) (q (q (w 0x29423a4c55b0aaa 0x1c4c0368749094a 0x190422f80130776 0x2d4c53b84cd0af6) (w 0xaf41b289ef11e6 0xec01b849e8c83 0x21b64398a990e93 0x2d4e4f78365057a)) (q (w 0x72426982f10b01 0xed45c5886e970b 0x2d4c1b289ef170a 0xaf63208599057a) (w 0x20ea1b2c15316d9 0x25a426a4599950a 0x1f02320c06f0296 0x16624f7c3070602))))) (q (q (q (q (w 0x1e8a5a9c8310a32 0x1fda5c2c821094e 0x12c43cb4b8d8002 0x2e464f782e6971f) (w 0x13142bd845f0bd1 0x16242d68914898b 0x2e5617884d49727 0x12625cbc8eb0579)) (q (w 0x12345cb4b998a06 0x221c3214b97857a 0x2df25cdc5031732 0x54c3204b9d8022) (w 0x2e7e2808ace8c83 0xee25d0c8571136 0xd945cb4ba38abe 0x123415e43659582))) (q (q (w 0x146c2cc42bd86ca 0x12341de4365906e 0x16f441a45998866 0x16bc4164b97905e) (w 0x2d5a5cbcb970b66 0x2d5e0e483b90866 0x2e625d2c4a51035 0x2d5e5ab8ba787c6)) (q (w 0x13325d4c00f0215 0x2eae0e483b90866 0x2eaa5d6c105001d 0x12bc3f44baf968e) (w 0x2ece00087f51763 0x210642088490f79 0x2ed63d084a7103d 0x2eca5dbc61f0319)))) (q (q (q (w 0xf6c24e4bb38c3e 0x15dc5d985530a02 0xee41dd805913f2 0x14145bb4bb38392) (w 0x2ecc1f1850116ef 0x25a5abcbaf16ae 0x6443d34bb3829a 0x2eee567828c9773)) (q (w 0x1aa570c97515c1 0x193c3224bbd94b2 0x159c2e7857a977f 0x2ecc2694bc18392) (w 0x2ef402e4bb3899a 0x2d125e1c0fb020a 0x133c0a8809b177a 0x2ef6527840b1786))) (q (q (w 0x1f4a5e2c30705d9 0x25a25e3c7e7066a 0xe6c5cc4bc988b2 0x2f2e4cd87e08737) (w 0x1644ef801516f1 0x277e0a683b90ac6 0xf8c0a68b9f0939 0x2ebc2cc8add13be)) (q (w 0x440fc459996ae 0xef4479805b149e 0x14c20fcc9d311d6 0x249e0008b81124e) (w 0x24ac284863b0e8d 0x187c493463b93a6 0x249c31d8278924f 0xaf41d1856503f2))))))) (q (q (q (q (q (q (w 0x2ea231dc59916ae 0x2eac4fc8059029a 0x274c0fc81c90772 0x2e9c2b141f98ab2) (w 0x18ec0fc8b570773 0xb640b549278b32 0x612495c0df01c6 0x2d1c2b14185832e)) (q (w 0x166431d81f913bf 0x1cac58f49f996ae 0x1cae00787850022 0x2de63f787530fb9) (w 0x16cc3f087530fe5 0x14043954b7996f2 0x18ec0fc89f9124e 0x27e42828b570b32))) (q (q (w 0xa74159878e83f3 0x18ee19487fa8b33 0x1f8a04ac095006d 0x18ec3ec492784c2) (w 0x271e09189c68c77 0x7b24fcc30f0fcd 0xbb617682e90456 0x1e5c3d7872f0ff5)) (q (w 0x17d410385ee8e5f 0x134c2838968840f 0x17a42be4b57899e 0x1b045488b1e8bd3) (w 0xe400646c18eee 0x1044387400d806e 0x2e7e48987f28e1f 0x1ffa5bccb790c65)))) (q (q (q (w 0x1fda5d7c7ef065e 0x26401b4a6194c2 0x278c5cf87f0979b 0x2e7e2c485f093c7) (w 0x1fe25e7c4a51031 0x1efa5e8c7e9065e 0x1f224fcc9ef13f2 0x2f4e3d987ff0e76)) (q (w 0xe6a51dca3b0f7d 0xeea1cdc1f90c36 0x2f5e2aa8bd58c36 0x25a387c70f1269) (w 0x2ecc56e896900de 0x2d3c30e81f89767 0xeec2ad85610aaa 0x7e21cdc39b03f2))) (q (q (w 0x1caa0fcc39b0c36 0x1f621cdc06d00d6 0x20643d7881b1436 0xdc44f839a8777) (w 0x1bf637e86f297b3 0x293c5edc5010021 0x29dc37e84cd17bb 0x23ac30e81f911e6)) (q (w 0x23ae2c688008dfb 0x1bf25efc6330de1 0x7dc17d46fd8c3e 0x1ffc19a87dc97c3) (w 0x2bae57587e097c7 0x1bb25f2cb970c65 0x21c61d1801b10e2 0x2b740838ba10ad1))))) (q (q (q (q (w 0x116c22f854c8ad3 0x2eac0db80111743 0x42443885690ab2 0x15a60fc8add020e) (w 0x1bcc370891b0da5 0x154c53b8bdb15bb 0x2eac0e48a4f0dfa 0x15a60fc85690aa2)) (q (w 0x2f9e15e85db1349 0x18ca56ec87315b9 0x1c0600d86f10e02 0x23cc0a884930135) (w 0x1c040848a771716 0x7e437e8add09e6 0x1bc2249c56917ce 0x15ec2798701845a))) (q (q (w 0x15640e48bab14ee 0x15a45f381f90926 0x15442a98bc08927 0x2f0608382fa95bb) (w 0x2b7424981f70022 0x7e415e856913a6 0xa7414886f48927 0xa4601b8039052a)) (q (w 0x15a63ef83351001 0x133c213810100b9 0x140c5c34add899a 0x26a43784be783f2) (w 0x29dc36e86ed17ce 0x7e45c384f3148e 0x243441b4b878926 0xee624983b897cf)))) (q (q (q (w 0x2e9e2498ba70acd 0x157c0e4885d0021 0x2d5c08383b9174e 0x2f721dccb8703f2) (w 0x124c5c389df148e 0x20c42de887c93bf 0xc5c5a18a2b106e 0x157c1fa81f105e6)) (q (w 0xaf45d584cd15ba 0xee40fc8b870dfa 0x2e1a1dcc9df0926 0xee45238a4f17b6) (w 0x277e48688388773 0x4456eca2b0de5 0xaf41798873062e 0x133c08384cd0822))) (q (q (w 0xee40fc8b0103ea 0x2e642f44b578dfa 0x29e45ab8ba303ea 0x133458084270822) (w 0x2d5e1dc849303f2 0x26a5c3c5091715 0xbbc2c04ba782a2 0x1c042bd458189a6)) (q (w 0x16cc319470194ee 0x2eae36e801b0de2 0x4ac5d58ba71715 0x13cc17d81f500ba) (w 0x2e9e2c084cb17c2 0x1c045d5c42715f5 0x2efc56e470189e6 0xaf438085d1170e)))))) (q (q (q (q (q (w 0x2d5c1dc81f90dfa 0x1b8414886248e03 0x2e8c2138a770de6 0x1bf415e89a30e02) (w 0x2e2a148c3b903f2 0xc640958add177a 0xbec0fa857900ba 0x172095c5810996)) (q (w 0x15f456e81f50632 0x109c09585d1170e 0x132c5f0412b8b02 0xf9c0954579945a) (w 0x15e424986fd0ace 0xaf40fc83b916ae 0x17445ef412b8522 0x134c177857f0b56))) (q (q (w 0x4ac5d1842714ee 0x2d5c2bc84f30522 0x4ae15e81f90772 0x2d5c148c4cb05e9) (w 0x2f621f3c2bd03f2 0x2d5c2bc83e714ee 0xf8c15e81f90772 0xf9e249812b0ac6)) (q (w 0x15e45d38b8717b1 0xf8c1f38581084e 0xaf45ab812b0ac6 0x4ae1dc849303f2) (w 0x1bf437081911139 0x1b4c2a786dd0746 0x156c0e48a770aba 0x7e44d1812b03f2)))) (q (q (q (w 0x2f5c1cd43b9857a 0x268c095829114ee 0x140c1dc82bd03f2 0xa445d584cc8523) (w 0x2f52148c1f9057a 0x23ca1dcc12b0ab6 0x160409583e38c36 0x1bd2148c29103f2)) (q (w 0x1b4c5b583e79436 0x29dc37686f10dba 0x21c2213c54f0aba 0x291c2138a4714ee) (w 0x2f944ef44278a06 0x2f5c27983a30772 0x421dcc12b0522 0x4ac21383b90a0e))) (q (q (w 0x7e41488a47149e 0xa441f184cc8523 0x22cc3ef412b8256 0x293c5b642919002) (w 0x2e821dcc12b073a 0xa943d543e3837a 0x124e42384278546 0x132e4098af11061)) (q (w 0xcd44024579906e 0x244c57545818fc6 0x207a370c6370522 0x1eba37ac8130946) (w 0x26da37ec7c50322 0xee42664701894a 0xe0a095c12b073a 0xa421cec251058e))))) (q (q (q (q (w 0x2072148c6330b7a 0x179a1dcc8110946 0x1414009484788be 0x7c417d48718a02) (w 0x131c4a18af6913b 0xaf40fc8433077a 0xbda0fcc8710256 0x11a440442bd95fe)) (q (w 0x131e4f38a60877b 0x23ce402830f0f9d 0x10cc0fc8a790931 0x41c26a412b8256) (w 0x238c41b41f98026 0xf4c0fc49b79062 0x135408481f10076 0x291e33186aa93bf))) (q (q (w 0x4a461c05b1185 0x1ac41234a79881a 0x174c2bd424792d6 0x2b3c11d4add8822) (w 0xf6c24c423b8026 0x29460078a5096af 0xbd21e3c3c700d9 0x13c2004c9430012)) (q (w 0x135457b812f0852 0x424439894305ea 0x2db61e483a096d7 0x28b40fb84110bd1) (w 0x15ec22e89348bd3 0x421d0c4130742 0x141c143493586b2 0x2e1e57b84ce850f)))) (q (q (q (w 0x2f8a2c0c581107d 0x18dc3198aeb0b66 0x17e35d805e95d7 0x2e2e15882bb0f19) (w 0x2e8e183825b05cd 0x1f624a8c1e112a1 0x1f5a5d3c7c5053a 0x12bc5d5c7c3053a)) (q (w 0x2efe09284d4977b 0xda5eac0070d01 0xae43c540c7818e 0x2c641464bd7856e) (w 0x2f6e1e4803a97b3 0x1bec5a54bdd81aa 0x2f7e04e84948df7 0x238a5f4c191150d))) (q (q (w 0x1f224d8c5bd1362 0x2fae4d887b31236 0x2fac3e5891b0f69 0x2fae186836e9237) (w 0x11241cbc3970761 0x2fbe22286da97db 0xa9415d8a890fb9 0x1e6a544c4f30c4a)) (q (w 0xaec19387dd143e 0x189431b8295054a 0x26c64d887b31512 0x2fc61d7859b0a51) (w 0x140d283b10a71 0x26c430f8ba4800b 0x252c29c41a59236 0x252e18d8afa9237)))))))))) (q (q (q (w 0x69e0d385c91321 0x3544d8c0110e91 0x126424d83cd0792 0xf3458c8bba97e7) (w 0x28943c94bf5857e 0x11aa5fbc4f30faa 0x140458c46d78dae 0x1f143cb8a1f144a)) (q (w 0xa9415882bb0fb2 0x12943fd8625052a 0xbe25fcca81153e 0x10fc29a4bfb8992) (w 0x19f6007867c887f 0x2bdc0fa8bfb0afd 0x2ff6259879297f7 0x67a5fdcaff17f5))) (q (w 0x2c0412781f514b2 0x2bfc279861f17f6 0x18d41938384833f 0x67c2d585f90bf6) (w 0x187c28a419f95fe 0xac415d8bf7033e 0x2a7c3128295054a 0xcfc1a517f2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139650057699387),(1,1801489334609272867),(2,98531254769267111174152227),(3,15089733908562725355524),(4,999919526551707802),(5,1153058409979240617),(6,58640023550306512717234322),(7,13825720467),(8,13825761438),(9,13826023582),(13,1080970574069645424),(14,1116998264529788969),(17,884741),(18,1040437629345521833),(19,210470662604424519479910858758),(20,9482775008147171795136),(21,62129789542448),(22,13423018121),(23,92367500042293),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,11953868503918762827842),(33,11275534473),(34,60453117100285434277314708),(35,12080996517),(38,15089778950057228369924),(39,130306960498860),(40,1153061708312879287),(41,1148550411634155686),(42,680079282022047797),(46,13691617436),(47,100043297397420695943774214),(48,828762947018981512),(50,14942214005766452543494),(51,59380540809289),(52,8523669583),(53,106663500832914),(54,113812473921682),(56,495452590437032015),(57,30789882683409),(61,508942495980642345),(62,3136216738748392947737),(63,8523669551),(64,1148550411634417830),(65,2039860),(71,860274950338150547),(74,106663500767381),(75,102265185853589),(86,10182981046451145187346),(93,98966449619093),(94,64079857652126527008161928),(97,1252017190694215698),(99,873798943896707223),(104,954868682239582272),(108,819742003801809042),(115,265743167897616404),(138,127961291594075644193300841144209903845382),(139,57430913249700211296395362),(140,292768064398032925),(144,9372026982012110307454),(147,9372062984418702459000),(149,129758010237125),(155,8523096095),(158,571987942693027871),(177,10625612834976808796184),(180,10805797016),(181,105563922088092),(182,60755606814114671471345814),(183,106663500832919),(184,7248076835),(188,1342104577746755623),(189,139651399532665),(192,1121528811856863416),(194,779216205366214819),(196,62129789575237),(198,139652204839033),(199,292764765124894758),(202,10773132750418941878306),(204,70126220762172394527023240),(205,6936804533563641110676),(206,7121289991998452179101),(207,2832522711632053170265098290546078162552086569),(208,98967590576290),(210,1053968767917219961),(211,69825900961833),(215,10846928735012546469922),(216,10847144907794660253730),(217,14227283985),(221,140203236188214),(222,100066833784994),(223,126455112851618),(224,126456052375714),(226,279807698286521398665425240068),(228,13624737989),(230,1040440927611838622),(241,83418980899165915859558418),(242,17780331217934466373546237974989029380),(252,8191340770308690305211),(256,122607896027295),(258,11216124833512066236456),(259,62129789599789),(260,292764765124861984),(264,130857655943341),(267,1080994768224657576),(274,752701396206807393104721936416),(278,16040058974),(283,18777576772926686570938946650474856452),(285,1035949973911961758),(286,109963243364404),(289,11215908654132681343016),(290,11216124826914795126824),(291,2271823013599736708748040867020806),(292,11216124835161333661736),(297,105564995944616),(298,131953275011240),(299,1148554810285080777),(307,105564995936424),(312,3136198723250170396697),(316,1148547113099706558),(321,252231819259592726),(323,1153061708514418895),(328,8633941017688607088734),(339,864791194214801465),(350,7527140881267734954138),(361,1148550412104114359),(370,7181320242),(374,737844302162181460226912567322),(385,571992890763714585),(386,265743167897444377),(397,112162871140533),(399,112163139592373),(402,8191340768108593004690),(415,69826572148783),(416,8523309087),(418,117572721930475793989894150),(419,1582186424452580546205703156662278),(421,122106156644342787438133278),(434,1117024664687673412),(435,8670969634721742700691),(443,382841706011574297),(444,6936818014670272815186),(448,954869236425367636),(453,1148524020133863590),(459,1468219113490415687),(461,9372026979811878781074),(462,72844901930781155238682784),(464,628946084214071732561113546947),(472,1468216364308684866),(476,131955624050800),(477,70730646904592900950057044),(478,954873079749312593),(482,106115154305177),(483,8080606259921722556562),(493,1035941177416278210),(497,8523400178582385131682),(499,480375747344922687541970001961),(507,69826572066863),(519,932356736383549611),(522,119860459299015),(524,1153061707239186583),(529,62129588314185),(531,864783495552507959),(536,292766415063523360),(538,1144046262183952436),(543,495452590436917327),(544,62129655504975),(545,7584202769),(550,14027415752),(565,12396716465226540220488),(569,72846562340426815028764842),(570,131955422773452),(572,2089298664070889265111775794298884),(576,14757800629119163580434),(578,62129588052009),(580,3136239259495308869657),(585,864791195288543289),(598,8633923006041897058458),(610,628946084214071732561382187227),(611,9371810782839703068731),(613,9150620998433449533525),(627,1342130966160039973),(631,106115422937241),(648,6715425557287482589209),(657,1085496718383702182),(662,1053968768722862148),(672,77380439920279408086417561),(677,1071983718397452454),(692,8633941017688607113279),(695,139654687866964),(699,102265051635863),(700,9150639029330002247765),(704,9372062987717371166783),(711,153821089600231653487621007541961951854596),(712,7181082669),(713,292768064398073904),(716,819738703185780789),(721,16108069098),(722,1071985916682657962),(741,172882053737965714429857608114666477846534),(756,628946084214071732561113473187),(761,62129588461606),(772,9187383865151929393300),(775,1153061708312879291),(778,306277763768557604),(797,7822284278442500808763),(800,1053962722549948575),(813,14351864145614343290884),(814,14315015698961427202052),(815,14499438098204019703812),(816,130857387499686),(817,14647012050793696116740),(818,1703885825068828578298268649308164),(819,14942159955973048942596),(820,14610163604140780027908),(821,15089787958356128956422),(822,8560194582591139291289),(823,180758892735751273004128059396),(824,19647332217233583016042533),(825,1541621601013594069809542570573828),(826,14794640053176776130566),(827,14942204997467551956996),(828,1116958684661334040),(829,136905372475561),(830,113260973244456),(831,14610172612439680614406),(832,15052948534298516406290),(833,3186983),(834,8523489359),(836,3219733),(837,3252501),(838,21103076649220553042591711637287256068),(840,151098332143503642042877495923767377002502),(841,3219739),(842,292766964684890131),(844,252231819058339862),(845,193137990638882247014594314246),(846,3318049),(847,72845197051658138817970329),(848,3350821),(849,3186987),(850,3252519),(851,3187007),(852,3219755),(854,3285291),(857,130857387548838),(860,292768064599425049),(861,3219787),(862,100065961246871),(863,13825679511),(864,9371873836533290352734),(867,2679109),(869,3252551),(871,3187019),(872,3318091),(873,873790697559441448),(875,14315177848892333588552),(877,12175256455500821782597),(878,1035934577795940454),(879,14647174186978827886626),(880,76775645036632211314434142),(883,1468216364308684869),(884,900826588974825544),(885,3187055),(886,1053948976305422442),(887,1148520721666203814),(888,1144020968852832382),(889,1116999371088609400),(890,136353670561912),(891,873803891698974784),(892,8781690619463535493282),(893,6789226047683295010919),(894,954862088324022309),(895,11216124826914795118632),(896,14228717689),(898,1148550411768807614),(900,999907981746692263),(901,1148547112294277310),(903,628946084214071732561180844234),(905,954869784503271508),(907,1071985916615409820),(908,6912581673),(910,1153061708312830135),(911,4899495972),(913,463906499706937385),(915,69826169856062),(917,9372026979812684349598),(919,64080152745987958593191996),(921,1058466322244468931),(922,113812943855769),(923,292766964819337252),(924,132507057873052),(925,35738087759913),(926,32439351549993),(927,9187311813598091051032),(929,1080994768224878794),(931,130857387540638),(932,122058811130002),(934,104465954168979),(935,16644636824),(937,69825297080375),(939,16108044397),(941,7248633924),(943,35737819324452),(945,571989592027619366),(947,1148550411902787771),(949,62129319616553),(951,13825794206),(953,1071984270166794398),(955,113262583857216),(957,954862087989067925),(958,855785096552456355),(960,1071986469458370723),(962,126457662914662),(964,1044948926493917320),(1056,9150449851756031451193),(1057,864791196093849657),(1058,6715371514092491055158),(1059,1144046262788374751),(1060,9150449851756030926901),(1061,13289054361),(1062,6752269527285920612488),(1063,14462598659850004201478),(1064,1582191371073917402547305542893572),(1065,2089281327771555914135819929124868),(1066,986402131136774339),(1067,15503966409),(1068,69826370822199),(1069,869299194237984922),(1070,1148538865957069002),(1071,1148547112361484495),(1072,18776927656597554358921924727409786884),(1073,1541626551262151142884897198227460),(1074,1062978719374139562),(1075,1459212463790161989),(1076,14499483139698522718212),(1077,69520319015335080343437364),(1078,8670969634721742938274),(1079,13020446866),(1080,14967070915),(1081,999920078253678739),(1082,140203705983135),(1083,15503966415),(1084,1067474072664383642),(1085,1148554810352320734),(1086,7382851658),(1087,1085496718316355754),(1088,508967238213845034),(1089,62129789820970),(1090,1071985917487964323),(1091,16040648862),(1092,1342104578082299938),(1093,1769969080590188548),(1094,7248601124),(1095,53881774612516),(1096,32439351549988),(1097,2449691),(1098,1121523314298765478),(1099,116554340130821),(1100,127007083274406),(1101,15503794326),(1102,855786745148760218),(1103,140202431004822),(1104,1148554810352296158),(1105,1058467972921188506),(1106,127558852329583),(1107,1148524020133961878),(1108,8523571262),(1109,1148524020402397338),(1110,129207314800794),(1111,7584145444),(1112,8523472958),(1113,69825297129527),(1114,130857454854345),(1115,1153061707843354831),(1116,140754603008207),(1117,1148521271623344282),(1118,1085498367583641769),(1119,869297544769233046),(1120,14631469149),(1121,14832795821),(1122,1148521271623344298),(1123,6912786470),(1124,7382818886),(1125,486421748863377444),(1126,126457461932231),(1127,69825901346895),(1128,1035941177416278213),(1129,98959737905157),(1130,279255616047169562),(1131,69826370871351),(1132,132506722296015),(1133,122059683864726),(1134,828762948092846230),(1135,9372026982013385425054),(1136,1148547113099509926),(1137,69826169856070),(1138,1153061707239137463),(1139,77380661380308926490812592),(1140,923343489412268188),(1141,128655746244672),(1142,59377990410281),(1143,1144050660901961848),(1144,70126220802705891154796680),(1145,1116998272784728125),(1146,14698143894),(1147,116560447348790),(1148,9150404749780738023446),(1149,2398342472200383512598),(1150,59380205199433),(1151,77378373745326066475860128),(1152,69826169856038),(1153,62129655324720),(1154,62129789829193),(1155,62129789821002),(1156,69825095802939),(1157,70730351788226115544826010),(1158,15435915332),(1159,1044962120432017571),(1160,1071983718196240547),(1161,69826572542046),(1162,508967238280683561),(1163,60480052191267),(1164,824251651280019592),(1165,122052703698982),(1166,136354341511253),(1167,869295344135118984),(1168,60480052191273),(1169,8634080633679129100447),(1170,59380540547113),(1171,1116992771199557683),(1172,62129588461638),(1173,51082945752491039426510984),(1174,1121496923267866760),(1175,14899667103),(1176,12818833502),(1177,3136212235148765577241),(1178,927846539149631651),(1179,104465886920851),(1180,128654404575399),(1181,8120705077),(1182,70125113957525223174865049),(1183,1121527164602491046),(1184,70730351788226115544768659),(1185,104466155413658),(1186,69826370871355),(1187,990912328102273181),(1188,1071984270166532259),(1189,8670956115124821647541),(1190,12818833518),(1191,58337681405927365620793497),(1192,129758143569963),(1193,62128984334409),(1194,62129319878729),(1195,8523395668385687912600),(1196,7584202832),(1197,70730351788226115544473747),(1198,292768064330965014),(1199,77077802650516378510344350),(1200,508966136890007593),(1201,1148520721598955670),(1202,999898084598292601),(1203,9408956502256828268731),(1204,128656686538949),(1205,14351918195407746891782),(1206,15705358435),(1207,1148554259388391544),(1208,140754602672287),(1209,140754602614943),(1210,102266795630643),(1211,109963645722682),(1212,116561655840826),(1213,17114456254),(1214,14899732639),(1215,2285845),(1216,62129588461641),(1217,1144036913785069754),(1218,1040435979809480854),(1219,864793395251372126),(1220,864791192536989755),(1221,571990141984759834),(1222,1040437629546848425),(1223,1040435979876753577),(1224,7382818854),(1225,7416419872882147139734),(1226,1058459725174702275),(1227,1153058407294894249),(1228,116558434082900),(1229,8523751527),(1230,7584202800),(1231,1144046260975362132),(1232,13490479254),(1233,1058450378654703779),(1234,140203706245310),(1235,855787295844130979),(1236,69826169856094),(1237,69826169856091),(1238,116560313409685),(1239,1622111),(1240,999912379994325138),(1241,1053958868621434964),(1242,995412078767874228),(1243,9150639029325103300678),(1244,7583899696),(1245,1085498367852232860),(1246,1071985916682657955),(1247,8523276319),(1248,136355146301539),(1249,8892402629444485013660),(1250,122608164495519),(1251,9445602264933326889115),(1252,7416419872882147139732),(1253,292768064666509337),(1254,864796144299327639),(1255,71939757236704607144108230),(1256,1153058407294771353),(1257,1062978720179642575),(1258,8855491124149307170868),(1259,7584104484),(1260,128657491050589),(1261,140201558532279),(1262,34088820318234),(1263,67103463572352742666379435),(1264,4169450608248899780682),(1265,8855491099960185708638),(1266,139653681234029),(1267,864791192536604731),(1268,423388947876945945),(1269,292768064330965030),(1270,8560329686730864517286),(1271,105565196361787),(1272,113261912768566),(1273,1153061707239137439),(1274,128655075156022),(1275,819747501359702073),(1276,105565599989821),(1277,6577299529),(1278,1044957722989633672),(1279,17114587331),(1280,136354072559709),(1281,837761893560393765),(1282,819754099503210553),(1283,100067639099513),(1284,864790095776915513),(1285,98966248038452),(1286,14647124667723489001476),(1287,121508518387863),(1288,1226688005682106470725624383795413841875091460),(1289,114912656949447),(1290,58830784970802),(1291,571989592027619350),(1292,15121652085187000624538223610226065412),(1293,572015983460802601),(1294,869297544769233062),(1295,104465954168985),(1296,106115624263833),(1297,1144041864204861641),(1298,14899667097),(1299,76775017775279960181104793),(1300,127007083389081),(1301,105565197238393),(1302,1062978718233223331),(1303,1818647),(1304,571991241295061042),(1305,1080970574069645421),(1306,14124447072712326717601454937149063172),(1307,1148554809076883643),(1308,7084378472408079827080),(1309,8855473085561542344762),(1310,119860995498074),(1311,139654621462654),(1312,572019282264154167),(1313,1085496718383702214),(1314,132506923622601),(1315,11031450212346624000004),(1316,59378191736873),(1317,16710795271),(1318,7584202829),(1319,120960977551519),(1320,136353267564664),(1321,136905171460297),(1322,136354341650615),(1323,382838407678042141),(1324,1071986469458256035),(1325,508958441114017824),(1326,8486331036854419472534),(1327,8560244123836442230920),(1328,9371810782839703584831),(1329,292768064599400473),(1330,102266125508775),(1331,120407194763411),(1332,132507124949193),(1333,77380144857966264442167465),(1334,999915671146381336),(1335,1153058409979633848),(1336,571992890763837465),(1337,1117014765660471320),(1338,9150639029325103300719),(1339,990912328102273171),(1340,120410147938462),(1341,4685765759488022167590),(1342,14899863753),(1343,136900472635432),(1344,116559507824680),(1345,136354072313941),(1346,7584104516),(1347,876580),(1348,1035894441594576937),(1349,986391685037899923),(1350,423388398255300637),(1351,571992890763812889),(1352,69825297129531),(1353,6912884786),(1354,116561118691392),(1355,1765453939715137602),(1356,1058467972988494019),(1357,69825901084719),(1358,69826572116015),(1360,130857387499689),(1361,17114456265),(1362,8120705079),(1363,140754603040975),(1364,122609372291223),(1365,69825095802935),(1366,70124486750212318741995656),(1367,16040058942),(1368,35737819324457),(1369,69825297129503),(1370,8523358239),(1371,140754603090127),(1372,616563659809352240934365225114),(1373,864795044384964757),(1374,71031476303366914473025685),(1375,14899470489),(1376,122060489261253),(1377,16107839691),(1378,1080985971058180305),(1379,126457259802709),(1380,35738087776281),(1381,1148554810285146331),(1382,8855337936885958631509),(1383,13825720471),(1384,131951596798037),(1385,126454038577237),(1386,7248601156),(1387,14899855518),(1388,126458065518694),(1389,7084387493902797701172),(1390,1085497268340744399),(1391,1053963822665654466),(1392,102266796671027),(1393,1071984270166974655),(1394,9372026982013318267006),(1395,9408839397119228428474),(1396,77077839544019370745839802),(1397,76775645018617812804952158),(1398,927845989125177494),(1399,140204377366648),(1400,58830784995401),(1401,104465886945433),(1402,103915929772194),(1403,121510733455532),(1404,1071984270166835358),(1405,8670956115124821655739),(1406,7382851626),(1407,112163139592379),(1408,8670969634721742938284),(1409,409874300838428698),(1410,1040432681274646678),(1411,9445881516148173029527),(1412,1148548761762881719),(1413,17114587303),(1414,9408956502256828268736),(1415,1148549312122642583),(1416,127006948999326),(1417,1040435979809628329),(1418,9408915964908688171167),(1419,1085498917339250839),(1420,927847638929694901),(1421,122059079737491),(1422,131406606360739),(1423,139651802447998),(1424,70126220802706441380372646),(1425,869298094726373530),(1426,130857387450534),(1427,1044962120969011358),(1428,292768064398073888),(1429,127006948999314),(1430,1071986469458632899),(1431,7010591510957521100953),(1432,140200820269209),(1433,1035949972367810662),(1434,17114652873),(1435,127006948925591),(1436,127008492806297),(1437,15503966361),(1438,72846303896839356083912840),(1439,102815747006615),(1440,1071985918763180234),(1441,1144050656874922110),(1442,5152346130433572181223319469916328),(1443,128108004450501),(1444,77078171666487937177477303),(1445,60480321019942),(1446,1080966173673971770),(1447,9372026979811342057640),(1448,14698537158),(1449,1117024664419237956),(1450,1148531167496462499),(1451,1035949973911961794),(1452,139648178307193),(1453,9371999958213175083134),(1454,77077101602185081410273426),(1455,9371999958215322828926),(1456,102264782626874),(1457,116560716038202),(1458,9371900854832117121176),(1459,9371900854832117121108),(1460,508965588677615657),(1461,999919526551707795),(1462,111064164892867),(1463,75264413970655471931408546),(1464,986394983572717723),(1465,999899733463122071),(1466,9371765743541136859193),(1467,122610245025990),(1468,8855473085561676226654),(1469,13825753246),(1470,122610244665502),(1471,139652272291899),(1472,837768498012176421),(1473,1144016572014460965),(1474,139652205052030),(1475,999919528095088794),(1476,1144050657009238142),(1477,810731503931039785),(1478,1144016572014461054),(1479,116558433779785),(1480,7084360406326214803498),(1481,508965588677697577),(1482,8191340768108928786603),(1483,1080992568865448047),(1484,17114554566),(1485,140754602909854),(1486,122610245025950),(1487,62129789820976),(1488,127008559980710),(1489,34088820318250),(1490,128657088520298),(1491,7822239241349198676025),(1492,927843788424183963),(1493,7379517383580169338937),(1494,120410348937363),(1495,8486367067297953923135),(1496,109963646017594),(1497,8634067138823836876949),(1498,136353670168696),(1499,139650124464249),(1500,819747494782476325),(1501,927845989192491166),(1502,900819993112813625),(1503,999920628009615517),(1504,986392784549527711),(1505,589330793994154389098380648603),(1506,265741518428782618),(1507,7084387493899240202298),(1508,131407344656581),(1509,1080963974650716214),(1510,106663500800151),(1511,126458065264742),(1512,7379562422875380580415),(1513,8486367064002170503227),(1514,222854597576037129198608891908),(1515,756688308402659385),(1516,7600927854263769931926),(1517,110514274582674),(1518,905332938790682775),(1519,120960574849045),(1520,1058450378587398298),(1521,8486367065098930667583),(1522,1080992568865448030),(1523,1117021365884354628),(1524,7181082665),(1525,2398355983549021290525),(1526,1468225710895726663),(1527,12175278980096028401733),(1528,6577365069),(1529,122059281064094),(1530,7416487440072240963742),(1532,120410751697017),(1534,105563317805120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475392,get4 s2475392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12cc3c5861f12c9 0x67e5fc84f3033e 0x2c04446861f1705 0x67c2c285a115ee) (w 0x67e0d28bf909e6 0x11c41db84eb0871 0x1eca21cc59f0816 0x2fe421c819f1512)) (q (w 0x28aa0cfc567034a 0x2bfc57d45158c3e 0x1efa4b2c4390bf7 0xac45c58a8989de) (w 0x187c0008625140e 0x259254fcbf90a2a 0x1ea44b2c637064e 0x145454f861f0002))) (q (q (w 0x159c0d28bf9033e 0x696259879a833f 0x2c0228ac41316d9 0x21cc3794a9f95ee) (w 0x43c02e84f114b2 0x16ac2e4884f10d2 0x25343c187550e4a 0x29cc3f14b6d9296)) (q (w 0x2db43fa87230606 0x13ec27e851517e2 0x1c6440f812b0a32 0x424379430389e6) (w 0x7841754a73945a 0xc044a285ab0afe 0x3a453987f5065e 0xc0c205851509aa)))) (q (q (q (w 0x145a181c12b09e6 0x2db6427846b02b6 0x2d125c1c35914a1 0x252c02d8471045a) (w 0x2a443fa422d9262 0x1ee44028303045a 0x11bc1e689ce845b 0xd3c52843038ba6)) (q (w 0x4a498cadd08e3 0x102c539810715ba 0x24c6498894b10b6 0x3a400281ed05d5) (w 0x43c18484f1099e 0x1b2c354856b10d2 0x14640d3884f0cfe 0x26440d1828a800b))) (q (q (w 0x18c419e87e3057e 0x15dc24d41ed864e 0x16420584d505d7 0x13ec27e81ed000a) (w 0x1d5439283dd09e6 0x24c43fa8bf10f06 0x159c28c822d0e32 0x67c41887b9103e)) (q (w 0xc2648e87e283db 0x1404528491d8ea6 0x7b448e89cf8a0a 0x207c11689310fea) (w 0x187c0cf88310ace 0x201439b87e283db 0x11ac09b8516845b 0x14140074137909e))))) (q (q (q (q (w 0x4245b588ad123b 0x2d1628a86f31263 0x2fca5fbc1ed0c41 0x2fee24d8bf981ae) (w 0x2ffe3e788f30459 0x2bfc23889a31689 0x1fd41818bfb17fe 0x10e409584f30002)) (q (w 0x10e64e78bfa8607 0x10442e98b950afd 0x1bca238c35914a2 0x2e1a4e7c9bd165a) (w 0x174c52881071286 0x11c62388b6b139e 0x64447984390459 0x67c0f687b90f9e))) (q (q (w 0xc0c4b2422d8ace 0x1ee43e7819117ee 0x8b42b3819f03da 0x7b60cf81ed024e) (w 0x13cc24c83bf136d 0x20c44d48836845b 0x7b4116c22d0607 0x1b645b641ed833e)) (q (w 0x21a40d3884e8873 0x13ec27e8bf10e32 0x1c942798b87103e 0x43c28c87830eaa) (w 0x233c09b49658202 0x1c6443486d9034e 0xf7440f84e517e2 0x14643c187550e4a)))) (q (q (q (w 0x20c43dc8965021e 0x24943e741378ace 0x168439c81370c3e 0x16143dc88310bd6) (w 0x67c116819f03da 0x1c643468004826f 0x207c27d84fd17e2 0x1e0c3aa872507ba)) (q (w 0x2dfc27987f50a32 0x1608787f50f72 0x23fc346c7530fc5 0x11aa190c7f50642) (w 0x21a436c8517119e 0x14642728bf10e32 0x1b6630f881e88d7 0x4190815708d6))) (q (q (w 0x43c0028a91100a 0xf742f587390b3e 0x20c43c187250ace 0x7b430186010f72) (w 0x8b40cf81370fea 0x40426a4005833e 0x104c56e81f8826f 0x2dac047800e833f)) (q (w 0x142af8700811f 0x102c096805c83db 0xc862058a2c845b 0x87a235c4130421) (w 0x133a301c19703e6 0x29545de48ff8216 0x157c30f89658c4a 0x295627981ed000a)))))) (q (q (q (q (q (w 0x105a596cadd0021 0x3443fc4b4580da 0x29ce53984d481a3 0x7d454586030de5) (w 0x157c52a86f48c07 0x2dfe30f8b6d800a 0x16044248a2f11f1 0x11c40cf8603062e)) (q (w 0x13cc54f85a1049a 0x25445d1424d8f9e 0x12c433c833d10b2 0x142af85a11026) (w 0x2942238c7f50f9e 0x102c208805d01f6 0x11c457b8b87099a 0x145b68b7f049a))) (q (q (w 0x20da126ca5509e6 0x2bf2238c83115e2 0x4fc03286af02f2 0x240431a8449045e) (w 0x1e0c3aa82e3136e 0x20dc2c888310b7a 0x112402f83fe827f 0xe944db85710c6a)) (q (w 0x4fc3fa8be70756 0x11c440f861f0f9e 0x93441b858d0b7a 0x1e0c41888130a32) (w 0x157c25c8a550eaa 0x62c176405f800a 0x157c0f686f4827f 0x2bfc55e4179800a)))) (q (q (q (w 0x7b624a8afb0b4a 0x8be1638a1f0e9d 0x2eac06788bf0ff1 0x18943a78295055a) (w 0x157c0bc861f0f86 0x14145dd424d800a 0x1f5c4b282c70a02 0x18dc3a9832717a2)) (q (w 0x157c126861f0fd2 0x9360bc805f000a 0x4ac0e489470e71 0x936257824c87ff) (w 0x251a238c5050021 0x168439c841315ee 0x16964de89cf0de6 0x29dc30f840b03d9))) (q (q (w 0x4244a18af707fe 0x18dc2d583270b4a 0x17c002855f0c66 0x1f8a0bcc24d02f2) (w 0x1d4c1938805045e 0x7b62af86371522 0x7b2117c61f0f9d 0x5e43fa800500be)) (q (w 0x9341814005849a 0x32002c05f000a 0x17e163877d0e9a 0x5e630f8005147d) (w 0x20fc5a1855f02f5 0xc82002c179000a 0x141458f41798b3e 0x2b20f6c50102f7))))) (q (q (q (q (w 0x266c40e424d8116 0xc865e784a50607 0x1821ffc00511de 0x1f32030c0b90082) (w 0x266c401861f1276 0x1e6c03087c88b4b 0x12cc14a82ad0fba 0x16943ff8625154a)) (q (w 0x23bc2b1856507fe 0x187c1904061800a 0xffe259879e8643 0x3c1e480110075) (w 0x247c0a38501093a 0xa743f08a25019e 0x1f341ff80410c4a 0x1404282878487ff))) (q (q (w 0x189414e87dd1666 0xc841ff899b0f92 0x15942b188ef00c2 0x2edc4774061800a) (w 0xffe1088a9e8643 0xc845c481ed1449 0x1845ac8061000a 0xfaa002c00511de)) (q (w 0x8540ea406188ea 0xacc3c841d58432 0x12944cc41ed8f7e 0x1b6c36886b6842b) (w 0x169605280268643 0x16dc4c882230be1 0x32606480368447 0x2b6a301c5030c85)))) (q (q (q (w 0x157c4b247859122 0x1f6247cc61f1456 0x157c2528a25084e 0x23e43128701042a) (w 0x25f2213c0050a06 0x1c145cd88f98a06 0x106424d49478a06 0x242a4a8cb990a06)) (q (w 0x1eba485cba90026 0x210431249658e76 0x12624ccc61f1083 0x1c024dbc4cd119a) (w 0x29f456749cf8c3e 0x28fe43a849b145f 0x2bb252ac35b0e09 0x251a53bc35b160e))) (q (q (w 0x109e00284270c9e 0x126c3f180bf11f5 0x298c12d87a1144a 0xc9c40287f5045e) (w 0x269421380050c7e 0x294255ec0050bf2 0x1c8c3f14afb850e 0x2cce4b78704960f)) (q (w 0x251e0028abd128d 0x157c3dc87230611 0x201431f84a31026 0x17e44d2881f0fea) (w 0x20c4002894712a2 0x1ce456e45f9884e 0x1c8e1ab8afa8c7f 0x142fc864f084e))))))) (q (q (q (q (q (q (w 0x17e621380051666 0x251e208819f14e5 0x9bc042813310a5 0x21244ae89eb06de) (w 0x1e0c39287cf11e6 0x1f3c12c88050fc6 0x204c48683a50c3e 0x10ec3f1883114fa)) (q (w 0xc9c52a8947106e 0x109c2fc835d14a2 0x204a21dc601000a 0x20dc2c68067147e) (w 0x180421d881f15ba 0xd7452885d91062 0x10ee00284270bf2 0x217a1ffc41107fd))) (q (q (w 0x251e208863f177e 0xd74528843b050d 0x1c1421380050bf2 0xd443824427800a) (w 0x140c2fc8005084e 0x6a43e44427800a 0x10a426a443b8f4a 0x50408f8ba88bf3)) (q (w 0xd745b5806a8283 0x254658388308e0b 0x125251fc4370999 0x29f42b14097812e) (w 0x23e45674a55884e 0x68c29d81a494e7 0x92c10f837d03aa 0x2e1c0f981970aea)))) (q (q (q (w 0x34c0a4874909aa 0x26942d58acf019a 0x14541df83e514e6 0x65e24d8b471732) (w 0x19620d2c24b0705 0x15942b18a55032e 0x19220cbc005084e 0x13ac48541d58296)) (q (w 0x25c267437d89da 0x168c0958a5506fa 0x19221bec427032e 0x1964002837d06ae) (w 0x65c52a85e5084e 0x102c5a04197884e 0x3c0088a3286fb 0x85435f849a87cb))) (q (q (w 0x133c0a4849a8b47 0x29540cb85a29467 0x5140a780e4832f 0x221c5748ace8b47) (w 0x191c32188f90936 0x1d0a0cbc005032e 0xefc5cc48f98822 0x2d243244a558a6a)) (q (w 0x2af6208821094e7 0x2e624f0c52113c1 0x10a42674ae9879a 0x256e04c895b09aa) (w 0x1e3a57dc06f0bc9 0x2cce3ec8b07894e 0x2b3a449c89301ed 0xd82519c49b1466))))) (q (q (q (q (w 0xc84121436180de 0x105a0f3c43d03ce 0x16dc4ce432188b2 0x2445234b418472) (w 0x18640b984e70726 0x98419482e905ce 0x291e3aa87250fc6 0x984180832905d1)) (q (w 0x291e1808a469687 0x20145a3c35714a1 0x29cc4578223148e 0x14641be8b5311f2) (w 0x16543fa856b1062 0x2942523c6491076 0x291c42f84cf0296 0x65c21380050c92))) (q (q (w 0x3ac12f88d4948f 0x19ac0038195065a 0x1b6c36a86a1009a 0x27842108391087a) (w 0x8fc0f488af0bde 0x26745f388811682 0x14643c187550e4a 0x20dc2c388310b5a)) (q (w 0x15940e18a47100a 0x65c3fa84b91076 0x2ac2d240eb884e 0x220c10181e6832b) (w 0xd9421088af13c2 0x16b42c385f10bde 0x70c25c883b106e 0x3ac41883690fea)))) (q (q (q (w 0x65c2138565148e 0x146452a800481d7 0x65c07585ab1062 0x133450784d4800b) (w 0x65e14c87ce81d7 0x79e40d85bd1041 0x7a624c88cd01d5 0x2196c3ad0a59)) (q (w 0x7a424d43658c3a 0x14b6000897883d3 0x1696002855b03d1 0x2082350c4a31029) (w 0x23924bcc8150946 0x1874002499d8c9a 0x291e5a687f6941f 0x2b944cd8acd0605))) (q (q (w 0x2e5c2d6883894ab 0xec036806094e7 0x1ac036890a80c3 0x283c2d28b4e959b) (w 0x2d2621b85a895cb 0x29525a6c56103d1 0x128c4084a558eae 0x20844a9881496a7)) (q (w 0x2b925acc5191336 0x200a572c005169a 0x1edc3e68b6d8e76 0xf345674b7f8fe6) (w 0x2e565fd81e8970f 0x24943d388fb0f55 0x2b8451d8b7f0b2a 0x126420c864d10d6)))))) (q (q (q (q (q (w 0x7a42b0849b017e 0x16940028ae5172a 0x62c5ea45a5941e 0x2b3c00780bc90d7) (w 0x42b08ac6817b 0x1fbc5078819000a 0xa643ee48fb8b4a 0x1ecc5e9873d133a)) (q (w 0x1fbc0028b4d0f92 0x186c2d28a0f11f6 0x161c48a4005800a 0x23ee00087ee8b4b) (w 0x26763d289150f81 0x18b2507c4a70f25 0x184216ac00505aa 0x4a41c64a3b885e))) (q (q (w 0x14316438d825e 0x28ee21b8a3a958f 0xe3651d838d09e1 0x1e5c3fd8a8f0f89) (w 0x295c4494a3b9042 0x2b6c3c285c909ce 0xd0431a82e705d2 0x27bc30c847b0e4e)) (q (w 0x1e6a3c2c9e715c2 0x20cc3ff8baf0d72 0xb745b248938fde 0x143168a5785b6) (w 0xb7c51d4ae58c3a 0x25725a6c7eb16ce 0x1e1440387e514c2 0x416f82cf0a32)))) (q (q (q (w 0x9b23c2cb4d052a 0x289416f8ae11406 0x1f9c18784a70f22 0xa5425c8b4d0f0a) (w 0x18b424d80bf0f0b 0xb7c4494a03800a 0x18b414a8a0311f6 0x2b94041861d000a)) (q (w 0x2b961bb87a29407 0x9ca5a6c25b06ed 0x27bc30c852f090e 0xd8c5dd448784b6) (w 0x121a1b1c49b01ae 0x15f4356858509ce 0x3dc2d585c90d2e 0x11ec1a0898911aa))) (q (q (w 0x12e45c881e10c32 0x279c28c825b0ad6 0x2b9440340f786c6 0x96c4e48a3b01ee) (w 0x2e0439b40f78002 0x1e4451289c90fa6 0x1fac3f3830f094e 0x43c096812901ee)) (q (w 0x3ac214841709e2 0x126424d8a7d0792 0x1874314808303d2 0x1f721b1ca030ca2) (w 0x126c51280bf12ba 0x1ffc5d7808315a6 0x19441b188191066 0x194416a43639406))))) (q (q (q (q (w 0x295c3288ac685ab 0x2bc440042d585aa 0x3a446a447b8ff2 0x1f1412d832f099e) (w 0x1e42243c7eb0ff6 0xfcc25387a90082 0x3dc2c28605124a 0x43c08f8417165a)) (q (w 0xe7c22a874900b2 0x26b404c85770292 0x133c56084cd03d2 0x18b424d84990106) (w 0xb541b18005090e 0x15424d40998c3a 0x1e8c51287e514c2 0x201c3e8825b06ee))) (q (q (w 0xb5404c87f71042 0x2b943e840558c3a 0xa5c5184099900e 0x1e6c51287dd01ef) (w 0x2ebc3e4825b06ee 0x1fbc40c88330ffe 0x15616a861d00aa 0xb5c26786bd0935)) (q (w 0x121c410411f858a 0x29c450b873e858b 0x2fc3c287c10f7e 0x1e8a243c2950936) (w 0x121c5c684a705be 0xb541b1811f058a 0x28c43ee411f80aa 0x224c51282d715c2)))) (q (q (q (w 0x47c14a8833175e 0xfca02ac2d500aa 0x47e0208ac1158a 0x35c1e683c90e55) (w 0xee2162c49b0932 0xb5602a82c516b2 0xb5e002811f03d1 0x1f343f089330f3d)) (q (w 0xc0c16a899b15c2 0x1f9216ac055148e 0x96c07382c50536 0x20f43e880a916b2) (w 0xb5c16a87a31042 0x15430e8b4f148e 0x23ec16b8ad2858b 0xb1402a88190c3a))) (q (q (w 0xb1632b862c80ab 0xc8402c842911fd 0xb560078013064a 0x10a4190839f113d) (w 0x52c0a784d5099e 0x192c143864705aa 0xb5e02a887b1142 0x7a2181c39310d5)) (q (w 0x15616b805504ae 0xb5e3e2873d0f5d 0xc8614b829b0f25 0x1e3a1b1c2dd0c59) (w 0x1922243c7930652 0xb7c316436186c2 0x18161ed889e8a5f 0x1f443fb8b4d0f45)))))))) (q (q (q (q (q (q (q (w 0x1e3a314c821100e 0x241234bc7bd14c6 0x20043fc86ad8b0e 0x126c5ee84988e7f) (w 0x1f9e568881c8f0b 0x20bc41686ad1019 0x17040d68b4a90d7 0xcdc2e486389127)) (q (w 0x23562da884e8c73 0x23ee03a807706e9 0x186247fc2d91279 0x874027493384b6) (w 0x1b6e20f86da809f 0x2fba424c2691091 0xb8c263493d883e 0x262612d8bc4898f))) (q (q (w 0x39a4d6c53314e5 0x140c57340e784b6 0x11602280e093cf 0x251a4f7c48f1765) (w 0x4c1f249478a0e 0x1cae009872a87cb 0x182123c077048d 0x4240474061806a)) (q (w 0x1b8631786e0811f 0x1d1a11bc443046d 0x176c45c86430a1a 0x67618e819c8887) (w 0x2c0a18ec5eb1359 0x54c49149ad88ee 0x280e2828b7c9247 0x1e2a495c0411255)))) (q (q (q (w 0xbfc12d84890e76 0x285e2d6881a8913 0x1cdc137818b0cc9 0x443894665852e) (w 0x4c00886e88e27 0x4c38946e9801e 0xb740c04713801e 0x14be2ae852e9477)) (q (w 0x76a523c2db132d 0x1c8c3234a578382 0x1aa391c96f0c9e 0x7ea4b7c41303ee) (w 0x23c4b784170032 0x230c27882f9025a 0x133c26a8429136a 0x4dc31f496f820e))) (q (q (w 0x96430c41378822 0xc9c2d589bc94e3 0xa4a4dec6370c66 0x26a539c28d1572) (w 0x2ae64e289431576 0x15fa55dc8c31691 0x13544618b4905e2 0x1c2c20885df10ba)) (q (w 0x104c0fc485d8a0e 0x2f842848705158b 0x2b1e1ae8705820e 0x1ed2568c2390be1) (w 0x2b964b085ef0b5a 0xdca573c35d0c8d 0x7ea11cc3310472 0x258c4f84b039286))))) (q (q (q (q (w 0x1eea4b1c76f159e 0x20f441c87e516d2 0xe842628ac0965b 0x21e2262c4130e1e) (w 0x172387c5a91692 0x267c40c437d86fa 0x445aa870490f3 0xbe40bc831a933f)) (q (w 0x11cc2e98011020e 0x2cb4419417983ee 0x2cb6132866288e7 0x29725a6c76f051d) (w 0xb4450f8501126a 0x28925aaca25019e 0x21c454c4a039406 0x2372262c4c51576))) (q (q (w 0x2ddc24c48dd819e 0xe6c08488ad07b6 0x126c4b78ace87b7 0x247408488ad16d3) (w 0x36248ec109115a 0x2dde24d8a7d12de 0x26dc5bec50108e1 0x13141ed85e91576)) (q (w 0x41c208823a87b7 0x2dfe55d84cf099a 0x2fea5c0c0d7159d 0x1afc5bb4b8d96fa) (w 0x2df448e849b14fa 0x2474262839b171a 0x13521edc61d07b6 0x126424d839f0d7a)))) (q (q (q (w 0x1f7c2c387e0898b 0x1cfe39f88028b0f 0x2fc4ae843b0509 0x1e9a142c3350936) (w 0x1ef43ef87e1090a 0x1eac50d88008877 0x10ec142891d8ffe 0x1eec2428838850b)) (q (w 0x1e9241cc7d1107a 0x10ec48e8297053e 0x14145ce4285850a 0x2e5c435443b8a02) (w 0x265a435c12114aa 0x2f9441c491d859e 0x24745fd84f31073 0xf6c32b861d10d6))) (q (q (w 0x29f44ad8b76923b 0x96404c495b8936 0x13cc57587e50133 0x274430e808312b6) (w 0x21ac43c891d0cae 0xa145ad495b87b6 0x2b7c26742858c3a 0x295635e8a1b89aa)) (q (w 0xa142798aeb08e5 0xa161ed891d12b6 0xf6e28285010e55 0x1f5a142c28500aa) (w 0x25743e244738946 0xa843ec491d8ff6 0x27424adc7fb0f2e 0x10b423a495d8cae)))))) (q (q (q (q (q (w 0x2e3a56fc3f107de 0x129c3ca4b5b8946 0x29525adcb5b1012 0x126424d84c5079a) (w 0xa445f1863694ab 0x26604c87d08523 0x280e16788dd1405 0x2dde09b896f0475)) (q (w 0x2d6a5bec43b0935 0x22cc4f84a039406 0x14145c6c77713e3 0x2e3e5bb84f30a02) (w 0x2e463eb89f500cd 0x3de12c833501ed 0x1f7223dcb9108f6 0x11ee23d87ff01ee))) (q (q (w 0x11ec3fd80f70fb1 0x280c1428b8f0106 0x2643f24a038c3a 0x2ddc56e817a8133) (w 0x2054033858516be 0xa1450188211066 0x22cc583417b8c3a 0x21bc06c89a09407)) (q (w 0x10ec5fc8b7c9343 0x140428280bc95bb 0x25bc05e4b7d8082 0xb7c0208b7d14fa) (w 0x29f45b440bd8c3a 0x1c4c501877696d3 0x2da427985010a0a 0x5ec30e8add017a)))) (q (q (q (w 0x280e2c687ca8e27 0x187456e80bd0131 0x266389882102f6 0x2f604c8b5516b5) (w 0x14042828b8d163d 0xeea0bdcb7709e6 0x2f40bd8b5f08f6 0x26414280830c3a)) (q (w 0x29f44b780108133 0x26421d861d0f0a 0x18745b48098817b 0x3c4de86f68133) (w 0x1404279887113e2 0x141458f82910a0a 0x2f404c84f30a02 0x33c1688b4c8133))) (q (q (w 0x141428086c0817b 0x26604c805509e6 0x1944128855d0c21 0x10dc23087330bc6) (w 0x404278842f0866 0x10341e984d5099a 0x10ec3be876f001a 0x35c1a6874d0516)) (q (w 0x3604c82cb117e 0x2c0421b8a2d037d 0x5ee2fd805b0816 0x2064142c32d1019) (w 0x5ec4b681a31236 0x22fc06b8bf30516 0x3404c834d0596 0x342808bba801b))))) (q (q (q (q (w 0xd3416588bf01ae 0xda006c61d0132 0x40426a849b0826 0x22b411d403789e2) (w 0x5ee4988109069e 0x26dc55d83a10736 0xaf211dcac10132 0x1ac0fc81fb0852)) (q (w 0xe3215ec06f020e 0xcb632882510aba 0x2dfc2f4438d90d6 0x26dc196823b8476) (w 0x1caa196c09905b6 0x47c35e8009069e 0x158453e81810936 0x47e04c82db001a))) (q (q (w 0x47c4db832d0719 0xf6a08fc09905b6 0x47e08f80990cf6 0x8ea01bc037136d) (w 0x67c01d418187b6 0xde01b859f0932 0xdc00c813716ad 0x1404007403782f6)) (q (w 0x10ec01b41378a0a 0x23a01bc0990302 0x1caa0bdc749012a 0xf240bd81f7167e) (w 0xf6c24c849b079a 0xd3c06c4181806e 0x1af40bd8009002a 0x10ec24d8a7d098a)))) (q (q (q (w 0x26401b81811476 0x6a43da4037801a 0x2d7c5c8853911c6 0x206a06cc28512da) (w 0x36440c882111c6 0x3430e8499077e 0x1b7206cc037023e 0x1bc436986ed07ce)) (q (w 0x6060f3881882f7 0x44438800f02f5 0x3406c85010a0a 0x2e1a06cc037023e) (w 0x5ee24c849b019a 0x36401b800d14aa 0x4dc00889a0833f 0x141430e88391476))) (q (q (w 0x3640cf84f30a02 0x264006811f006e 0x16402b85a8801b 0x20345ac8810806f) (w 0x14b206cc8790946 0x3404c80d90cf6 0x19ec5b240d98c3a 0x187406c872b1476)) (q (w 0x3402a85010a0a 0x1bc4b7400d8132 0xd743828afa8133 0x191a06cc06f10ea) (w 0x192c5cd411f86a2 0x28dc30e8acb0132 0x36006850300aa 0x1f543f089150f4d))))))) (q (q (q (q (q (q (w 0x2660378ac480ab 0x41c5b58be100d5 0xa5c13740998132 0x2f2c3ee413784b2) (w 0x266c3cf419f8fca 0x96403e41e78f36 0x8ee10b838480fb 0x15a2142c21b0341)) (q (w 0x14842b9432d8b1a 0xe6e22a83e8871b 0xe862a3845d0a91 0x263a1ddc9050fad) (w 0x2f0457c43db859e 0x206a1f3c5470306 0xec59344338b5e 0x2dac04c80130022))) (q (q (w 0x11865958498886f 0x26423dc0131361 0xf5442a409996d6 0x14b63138384898b) (w 0x264004810711bd 0x2660068877001a 0x41c30e89b505ed 0x153c2a4876f03f6)) (q (w 0xea17bc8c3001a 0x133c0838b27073e 0xec2a4455d899a 0xe7c0fc40398072) (w 0x10dc01c855d05ee 0xee5b5800d0a9e 0x44004c1070011 0x4a01dc03b03f3)))) (q (q (q (w 0xe42ae88c3057a 0x2dac006854f086e 0x153c46c803b03f2 0x151a01dc00d0132) (w 0x266593876f110e 0x13c4096808f0e91 0x135426784290826 0x2a6455d8864811f)) (q (w 0x23c08482f10e92 0x26d4256408f8076 0x187404784cf1186 0x1dbc595854c825b) (w 0x179c09681070212 0x237a096c00d011e 0x34096834f011e 0x18744b7408f8076))) (q (q (w 0x7e604c834f025b 0x4b6047812d0021 0x23c096834f0021 0x17e44a0408f8076) (w 0x104455d84cc825b 0x115448842bd93a6 0x177444242f788b2 0x10de43b800c8853)) (q (w 0x1044214408f811e 0x7ec0978a8a8853 0x7e2097c8c309e2 0x23c01d800d0a9e) (w 0x7e602c88e88077 0x23c2a788d90075 0x4b4439403b801a 0x16bc407408f8212))))) (q (q (q (q (w 0x16842be412d9022 0x10cc40e44ad83ea 0x15a6280803a8867 0xbea2b9c6e10241) (w 0x41c0a985a99606 0x342b4803b11be 0x5440a98ab88bc7 0x17e64da82f48bd3)) (q (w 0x17a401c8413149e 0x187401d810702a6 0x3404c85e3001a 0x2cac59345fb8ad2) (w 0x16ac1f289148c23 0x1ddc3a3867d0036 0x342b488de8cfb 0x3c009867c8d83))) (q (q (w 0x4ac29f87328cfb 0x104c5278abb0af6 0x19f408385e900d6 0xec2fd85570bc6) (w 0x4ae006861d0ad2 0x54c5f085e707cd 0x4aa1f3c011020e 0x15ca2f1c5690022)) (q (w 0x41c0a9820117c2 0xf9c2aa862b0bc6 0xec279800d0256 0x117c2a2412b8ad2) (w 0x5c30843e788b6 0xe22b4c54f07ce 0xf9c2b48573801e 0xec09589230a9e)))) (q (q (q (w 0x141457c4569801a 0x153c1f385690b9e 0x11c4006803b0256 0x34095854f07ce) (w 0xf9c04c412b8076 0xb2c177852c88e3 0x160c10b870f069a 0x117c4e98abd037a)) (q (w 0x85e2ab8ba108ae 0x16ac1f289050035 0x1d1c009800f0dd2 0x1b042388555042e) (w 0x4ae006803b0256 0x3409584290021 0x82c0fd412b8d82 0xec282812a842f))) (q (q (w 0x2c9c1eb85728257 0x4ac2a7803b07ce 0x153c1f38011001a 0x1414006803b0256) (w 0xf542a2403b8076 0x3401c80130bc2 0xf642a240398076 0x3401d85e10257)) (q (w 0x4ba01cc0390022 0x3c26a84110806 0x4be00a810910e6 0x340368ac10989) (w 0x176c35686ec80db 0x1d1c374801b0b56 0x3401d806d0026 0x1b60068555025e)))))) (q (q (q (q (q (w 0x1b40088627116d 0xec006812f0072 0x2be201cc03b0a06 0x153c32582870baa) (w 0xe601d800d0072 0x1b6083835d0b51 0xe4284835d0011 0x12143df40098076)) (q (w 0xe63f987a90fe2 0xb3c097c9ed131d 0x177447c42878372 0x341f382bc85df) (w 0x193428489f2857b 0x3c009803487ab 0x141c2ef83fe806b 0xffe187813687cb))) (q (q (w 0xc9453c82f71689 0x10a62ea887a85ef 0x2dba1b0c5e106c1 0x286c26a8019073e) (w 0x1512238c6490296 0x52c50d84d5073e 0x57c1b744c58c92 0x286c02c85768a0f)) (q (w 0x1e42284c0eb082e 0x163441b4487890e 0x204c482883a8a5b 0x5944a745698eae) (w 0x641cf86f88ae7 0x52c1af8a1b09aa 0x74410f457780de 0x13120e8c24b0706)))) (q (q (q (w 0x52c3a3421f80de 0x9e42ed885f099e 0x19641ab87468bc7 0x9e430d8af7157a) (w 0x178c2f4c5db0c86 0x17ee0a580968bc7 0x1d1a29fc53f0931 0x19641ab861190ee)) (q (w 0x186c28189a50c06 0x259a29fc5030a7e 0x4233ec5030c36 0x1576267855d020e) (w 0x1b062f08887164d 0xd74083889d08c1 0x23c2ae8af70d82 0x14fc281867d0bc2))) (q (q (w 0x140c10f809888c3 0x14fe29f850310ee 0x15761eb85090935 0x14fc28185e10932) (w 0x41450d446188c2 0x140c43a8610820b 0x17ea29fc4610baa 0x140c26684cf0392)) (q (w 0x118429f85d5134a 0x140c2ae854c8bf7 0x2c6c17b455d8ede 0xbde28183d906c2) (w 0x13ac301864f0aba 0x14fc23085d50bf6 0x87c2a9857686c3 0x11842ea89a506c2))))) (q (q (q (q (w 0x140c2f143618a06 0x25f43a3446186c2 0x251c28182790bb6 0x1f221b0c36108c2) (w 0x140c4db4461860e 0x193c323453f86c2 0x176408389628abb 0x15de13d8b091286)) (q (w 0x2e6a2f1c3510ab9 0x36630d865901b2 0x18922bbc35b0aed 0xd8406c85771086) (w 0x7a429f8af70a06 0xbca2fdc50306c2 0xc5c24c88cd13be 0x2bdc281836106a2))) (q (q (w 0xd840f485fb0a7e 0x26da29fc61f0a06 0x22c18145fb86c2 0x4dc1368619121a) (w 0x1f3c479884904b2 0x20c429087550e4a 0x15dc30f87e3100a 0x12e406c85fb15ee)) (q (w 0xd8441b85030906 0xd840f4861b0a7e 0x260441d40d98a06 0x20dc41880d90e46) (w 0xd8430d853f1026 0x75657d81d481b3 0xb5616a83570ab9 0x182a181c2c30519)))) (q (q (q (w 0x181229fc57f0416 0x177c5638acf0026 0x7a406c83610cfa 0x7a22aec50306c2) (w 0x19620f4c50306c2 0xd864d2864306ae 0x140c2e884ad153d 0x1ce45e140d981b2)) (q (w 0x1334267840b01f6 0x3640f440fb9532 0x2b1c52840d98aba 0x157632c864483d3) (w 0xfb22bbc0b30929 0x15921f6c5650086 0x17ee1f483eb0082 0xfaa230c4610fdd))) (q (q (w 0xd64438011006a 0x11645e48ac301b2 0x41c30d8967099a 0x12521f5c503099e) (w 0x114c2fd40bb8176 0x41c4a1445988ba 0x11d401a45fb86ba 0x11642f240358bc2)) (q (w 0x259c57b85fb006a 0xfac275848d0c36 0x140c52a80d90a06 0x7c41e3445981b2) (w 0x196457f88c50bca 0x11641ad8b6b0c8e 0x12344b385fb006a 0x186c1f58af709d6))))))))) (q (q (q (q (q (q (q (q (w 0x18201ac50301b2 0x1ac08541f18026 0x264a085c059080e 0x215c06c43c785b2) (w 0x75404b43eb8a06 0x140c267803507d6 0x140c075849a812f 0xe7c50d41d5806a)) (q (w 0x13241f4839f88aa 0xfac00281d51586 0x25c01a850301b2 0x133453e8968806b) (w 0x36401a8503012f 0x1e3201ac035091a 0x1f3a0eac5990a22 0xbaa1f5c8491086))) (q (q (w 0x125403080b7133e 0x102c54c885f0aee 0x36426784cd006a 0x187c28184cf0176) (w 0x267c56381f080c3 0x7c601a80d907ca 0x101e03784110649 0x20c222cc1d50c49)) (q (w 0x6140d18459118e 0x7cc06b80cd0086 0x14543a4849b0022 0x11d41f483f3077e) (w 0x3640f88005080e 0x1842f484eb15ee 0x1630d80350a06 0x192455e8357001d)))) (q (q (q (w 0x61601a861b161a 0x6142ef8a67001d 0x18457b8491000a 0x20c2002c0350a06) (w 0x187c00240619192 0x6161f28406800b 0x140c0c2848d1465 0x133a0c2c005006a)) (q (w 0x140c246885f175a 0x160028035030a 0xd63b280730ec1 0x1ce49582e101c1) (w 0x1f3c41889250f71 0x7c62a88426830b 0x616515852d0309 0x362039c16b00e5))) (q (q (w 0x1ce039816b94aa 0x19220f9c46f0735 0x29f423d42e186ba 0x13521cdc50301b2) (w 0x7ce047810903e6 0x191c1cf85fd07d1 0x41c1ae82e109aa 0x140f881f30736)) (q (w 0x7ce281861b01b2 0x2ec24a80b705d5 0x2ee0f98503099e 0x52c175c39f09a9) (w 0x87c0c2866d134a 0x186c00281f112be 0x87e06c81f30a06 0x10640a2849101bd))))) (q (q (q (q (w 0x1041f985fd0c8e 0x17640c2890b0cda 0x140f8821f0baa 0x13b40f985030c36) (w 0x289406c80bb09d6 0x140c0b5421f8a06 0xe6e53e890a82d7 0x13b428180d906be)) (q (w 0x2ec10f816b09d6 0x24bc48543e583e6 0x5ac1f286490bb2 0x13b40f98503000a) (w 0x2ee10f80bb09d6 0x190a10fc1051215 0x109e00283e58c9e 0x109c00285d905a9))) (q (q (w 0x2ee28181f30176 0x25e28180d9012e 0xb840398a2f01b1 0x2c2404b84ed091e) (w 0x36405d861b0a06 0x23c083847a80e7 0x1cc5e485d909aa 0x1ce05d8503000a)) (q (w 0x13b432486410735 0x2ec1db8503012e 0x37a047c07301b2 0x6d414940978082) (w 0x1904566809702d6 0x13b45d48185043e 0x133426a80eb0282 0x23c2ea8bc90bb2)))) (q (q (q (w 0x1430d807313de 0x2ec1db83b50a06 0x178c002407381b2 0x181c12785a6811f) (w 0x2f244b4846f11ce 0x190432340978c9e 0x2bdc12788e71752 0x25c26684d509da)) (q (w 0xedc039864f011e 0x36400281f10176 0x1ce30f85030c36 0xd9c54c801116b9) (w 0x140c00285d101f6 0x14fa047c07310be 0x1d2204bc46f0822 0x25c52c846b001e))) (q (q (w 0x174457b84ed0e72 0x140f88503011e 0x25e039861b01b2 0x25c03580d30935) (w 0x1ce452c846b0a06 0x1403985d109da 0x2072002c08f15ee 0xa8c4224073877a)) (q (w 0x1fec55287d8811f 0x204a05dc4a5012f 0x1262069c3d10946 0x1f8206cc4d5073e) (w 0x1ab400d40df9686 0x4c00886e90dda 0x3ae1d688128037 0xe8207dc5870775)))))) (q (q (q (q (q (w 0x32c1814141836e 0x6160d6899082d7 0x7c611f858b0be1 0x196208cc1190b1d) (w 0x7ce32486470baa 0x70210fc5d507c9 0x1d1a11fc8ff02fe 0x93e13c85db06be)) (q (w 0x612151c1830379 0xa432341858b6e 0x6450d40298c92 0x1fa2036c10700da) (w 0xb563f887f30d5a 0x227c4c289371655 0x227a170cb0f162a 0x52e0a7814b05d6))) (q (q (w 0x1c020ddc27b0375 0x2afc10a4303800a 0xd9e2818ad7000a 0xc0a1cdc91d0fb1) (w 0x2192181c36715d2 0x100c4f343678e72 0xbde03783d905ee 0xf5c52881071435)) (q (w 0x1b4528439f87b2 0x15e2036c3030a06 0x1b424c839f079a 0x140c1818005103e) (w 0xbc41b386f280db 0x217444281010212 0x177c20888ad0e16 0xc0c002806d03d2)))) (q (q (q (w 0x87c1e8856880db 0x52c4d285ab03e6 0x426281830314a2 0xca417480e905d5) (w 0x179439188050602 0x29440a589a50212 0x1b43fa82610a06 0x21f441b41098606)) (q (w 0x1b408489e707ea 0x29440a589a50b56 0x140c18485030606 0x4261818005103e) (w 0x207c1e683d90995 0x4241818837000a 0x207a084c5030932 0x34e181800501a6))) (q (q (w 0x140c1b085ab00c1 0x18606983bf0606 0x201455f8ac90f41 0x140c3f180610e46) (w 0xc0c528806d0fea 0x26942e8806081a7 0x34c528810906be 0x28fc2bd40618606)) (q (w 0x217c20380ff09e2 0x142ef8411115a 0x34c030849881a7 0x186281810900da) (w 0x3c3b788950035 0x192c2d585e1110e 0x3428186470c92 0x105a00dc061000a))))) (q (q (q (q (w 0x286c192800f0216 0x22dc0098011001e 0x14004800d0a06 0xbdc3a3400f80c2) (w 0x6c007864d0c7a 0x140308009001a 0x3423884c4801f 0x19241af806f000a)) (q (w 0x37c5a180fa8027 0x3a406c401b8e7e 0xf5400482d50036 0x4c2ea88570b56) (w 0x1840068503001e 0x52c00982e1000a 0x1840068503001e 0x28fc177400f800a))) (q (q (w 0x4e127841113a6 0x126a00dc2d70fd5 0x10a40048013139a 0x176c321864d04f2) (w 0x140c002800d001e 0xaec3c9400580c2 0xd6c323400f8f56 0x1860f0838c8027)) (q (w 0x9fa036c2a10f41 0x3ac40f40d38642 0x4d4099828081b3 0x1fd407387ce81bf) (w 0x9b43388a7a81cf 0xdb2075c30f066a 0xb7c5c240fb8482 0x3840668b1e81ff)))) (q (q (q (w 0x10c404e815711b2 0x1e8c4038657026e 0x426183882100fa 0xaf428088570241) (w 0x226c350410b801a 0x1f43d1810b0d7e 0x42433d83071042 0x1fdc04182870fca)) (q (w 0x3fc316800d0076 0x42623b882a81ff 0x10b418f819b00b9 0x27241f883ef02ce) (w 0x702085c2d90082 0x4ce0ee83830512 0x10b418f81a500b9 0xf2c05a83f107de))) (q (q (w 0x53c0b2806b1392 0xb640208199018a 0x114c45a406b8ab2 0x1ac56783cf07e2) (w 0x4ca035c0410ab2 0xecc18f805d0496 0xf3452f40c5812a 0xfba099c0190022)) (q (w 0x4cc04a80c50792 0x10405c80b501ba 0x42a04ac06b05b2 0x2560668095170e) (w 0x2d643c84a511dd 0x3342af8acf1546 0x187c04a856100d6 0x20c42f9883680d7))))))) (q (q (q (q (q (q (w 0x59c4e440959076 0x3762858498818b 0x445ed806b0939 0x10416c80e30162) (w 0x42e03583c702ca 0x2d2099c4a510f1 0x157c2ac85610a16 0x38c05c810b13fa)) (q (w 0x2d6035804105b2 0x2e605a806b11b5 0x4424f83c90e91 0x2c40b280b50172) (w 0xb6402080e3078e 0x8fc0ee406b80d6 0x682058c2d90082 0xb6459e88ff036e))) (q (q (w 0x2d6020806b04a2 0x83410c85a303a1 0x1dbc0b280b50436 0xb641288b3d11fe) (w 0x155c14340b58082 0x42e187826e8173 0x4d61e083c310a1 0x52e0c885951195)) (q (w 0x287a0ccc1b91131 0x1f4a0cdc92d06f6 0x1ef43c787d5151e 0x6962c688248343) (w 0x70653084c7178d 0x7461fd85bf0ae1 0x226c53480cd162d 0x2c9c0a8849c83d3)))) (q (q (q (w 0xf442aa849907ce 0x125c0a88b2683e7 0x8660088b7a841b 0x233c2e384490a75) (w 0x8641ab8970843f 0x92e3268aa7047f 0x1fe43c984ab0ff5 0x9864fe8ade849f)) (q (w 0x1bf2143ca171039 0x9a417f826d0912 0xa86322883e8513 0x8ce31982330c6d) (w 0xaf6286850b0431 0x5b216ac0cd1135 0x28940678919028e 0x29942c1416d8082))) (q (q (w 0xb8623b861885af 0x452174c4af0ff1 0x98c132866307fa 0xbae1618a1e822b) (w 0x86212ac20b04a9 0x18cc41f42ef8a1a 0xbde2a981bc85e3 0x274c108863f1691)) (q (w 0x140426681250bba 0x862181c8ad0822 0x289c24d43098bae 0x148a18fc0cf093a) (w 0x26ea190c1b90aa6 0x1642cf860b084a 0x15d42a240598b9e 0x154c12881d6864b))))) (q (q (q (q (w 0xd5e2d7883a83af 0x1d4a1b0c34f0431 0x1054192436789ee 0xb5c47043258856) (w 0xf9c59342d78bb6 0xe7e1f1821886db 0x126210ac2151769 0x1fd21d0c49d041a)) (q (w 0xece41f8805128a 0x12ea1ddc3b507d1 0x2bfc17a43bd89ba 0xf0627b8632877f) (w 0xf0e45c82ef0c8d 0xf0c1aec35d0431 0x129c3cc43c39172 0xf3e251880a8797))) (q (q (w 0xf56408899b1019 0x11dc41389531015 0xb1c45f43e38c26 0x19140a9821887cb) (w 0x177435943e78c86 0x197c1d3886887d3 0x16d421f85ee87e3 0x5140a182928807)) (q (w 0x5162e982188287 0x4ba203c2cd165d 0x862097c1b90aa6 0x182a20bc45b02a2) (w 0x25cc10c425384a6 0xbc3d44425954e 0x287c1aa834d0f76 0x1e94159878b0f4a)))) (q (q (q (w 0x109e14a8a051412 0x24f2214c58d0f69 0x1abc368806509fe 0x183a215c44503d6) (w 0x117c1d0442d8c9a 0x1554218c3d110ae 0x4260848820887f 0x11163ea86970fa5)) (q (w 0x205a04dc09b10dd 0x112640587990956 0x114e41184771031 0x211a238c4f7102d) (w 0x1bc4ab44759616 0x226223ac4750bce 0x177c10c447b836e 0x12360f387a28913))) (q (q (w 0x52a247c5951491 0x3aa0a5c2a9061e 0x123a075c2590552 0x22dc1ae43ad875a) (w 0xf5c2a2448f8c8e 0x155c00280fe8923 0x179c2a3449f801a 0x342ab8141036e)) (q (w 0x11d20a0c86f000a 0x2cac24885490372 0x340a080190aae 0x1bc0824019800a) (w 0x2d42082c505002e 0x3408282191622 0x18b200cc019002a 0x155c0e7893f0bfe)))))) (q (q (q (q (q (w 0x2b6a082c019001a 0x68c31481a101a6 0x155c08281db01a7 0x187405c81c115c2) (w 0x416002803b001a 0x2e40e08ae101a5 0x1401d800d0c3a 0x18a4518844481a7)) (q (w 0x1401d81c115c2 0x2e42ab81dd052a 0xb4069861d001a 0x2b6c2c9824e8283) (w 0x50411a8105052a 0x187405c81c1005a 0x416002803b001a 0x215c2a585050611))) (q (q (w 0x6400680d3020a 0x22d200cc0190cf6 0xf5c28440d3887e 0x13cc24c849b086e) (w 0x3fc33d80b913c6 0x342ab80050076 0x3fe00282c48077 0x64082c0cd11e9)) (q (w 0x86446c80fe8283 0x6416f803b0282 0x34a00cc00d0aae 0x186c00c403b8aae) (w 0x1f0419a87d081ff 0x13e423f8a8c8283 0x25ac32d804d1112 0x68636186c50d46)))) (q (q (q (w 0x1e9c0e0c35b143d 0x13e40f283ff0072 0x71423b81950f16 0xff40d0803f094e) (w 0x119c2f888811682 0x74457289e10b5a 0x1ed43d987310ec2 0x62c0c987b10f56)) (q (w 0x14a429580230322 0x267201cc75712da 0xe63ab803913aa 0x8620e7c4a71039) (w 0x3408280ff0606 0xde457a8a5683cb 0x1d4c41a87f3137a 0x1f844178259142a))) (q (q (w 0x265c020819b01a6 0x11dc1dc856112ba 0x79441384f709b2 0x9a440e883d05be) (w 0x54c04c419b8fce 0x2cac24b8984849f 0x28940a980bc8607 0xc0a05ec84b07b2)) (q (w 0x289442580bd0e9a 0x186c1dc40bd85a2 0x186c40e430383e6 0x1edc5b687f28773) (w 0xe4443144378106 0x10fe25e84bb0226 0x10fc27b81c11079 0x185438c82750b36))))) (q (q (q (q (w 0x185c12e825f11da 0x1d4439084dd04da 0x644154830f0efe 0x209c30d800c8383) (w 0xc0c41781c1087f 0xb4421b87b71006 0x9d20e0c61d0f9a 0x2ac40414437946a)) (q (w 0x7043db87e11006 0x274400286568383 0x1ad411244458382 0x1824506815708eb) (w 0x2740c9818b0c32 0x96414b813704da 0x200c3a88721061e 0x111441381c10386))) (q (q (w 0x20c181882f0a32 0x4dc0b687e0826f 0x66a09bc1c105be 0x4dc4e8861b0c9a) (w 0x33c45f8b4e8383 0x704134813705ba 0x117c3b741c18606 0xa2c3238645078a)) (q (w 0xf1616e864d06aa 0x4dc1e281c10105 0x207428c82e0826f 0x91a0e0c2590c36) (w 0x71c09e81a7043e 0x70404141a98352 0xc0c41781370fc2 0xa0a09bc303087e)))) (q (q (q (w 0x4dc5a940bf817e 0xb5a09bc61b103a 0x17743b941c18422 0x1df443741c78432) (w 0x1ae43fd42118e9a 0x86210fc7eb0f2e 0x1262123c2bd15ce 0x5043de42d793fe)) (q (w 0xc0e25187948283 0x213221fc1370f3d 0x138c3d744458082 0xd7c3b744ab8f62) (w 0x5600a810c86bf 0x21ba00bc0170219 0x2bc43740b38166 0x35606a886e815f))) (q (q (w 0x21ba081c10310dd 0x176c2bd40fd81fa 0x13162e789ba821b 0x742263c1030b51) (w 0x176c0e041d18a42 0x100e28c84028383 0x14ac294818b07e1 0xb340b643f19116)) (q (w 0x1cd41778a248993 0x2ec439a821885df 0x13c614a86248997 0x1e4451284cb0402) (w 0x143a265c7d30966 0x1274512845b02a6 0x2f40678a1f001a 0x2d84281c61b05a2)))))))) (q (q (q (q (q (q (q (w 0x1fd430d87eb0fa6 0x33c5b145098996 0x126c2868aec8a23 0x144630d897b0a22) (w 0x276c2858a2516c5 0x1f4c284861b0a22 0x18d2265c4cb0fea 0x1faa19bc5bb066e)) (q (w 0x12bc3fa84a30c36 0x29c426545098fd2 0x11dc3f785190106 0x186c3f5800d0fda) (w 0x153c06985088997 0x7cc4bb45098996 0x132e30d87eb0996 0x2aca218c4311169))) (q (q (w 0x113430544ff89fe 0x1c2288c55304a2 0x78a038c8cf0b8e 0x52400b408b8116) (w 0x52400a4017979a 0x22fc42d8017802e 0x6760ce82bf069a 0x14b20f1c58d0f39)) (q (w 0xabc15d85158106 0x145215dc1e30852 0x163440082b70552 0x2c6417545158852) (w 0x14fe1a982188a77 0xc7e2a083c5063d 0x206a1e2c58d101d 0xc7c4fa45418b1a)))) (q (q (q (w 0xac429686510532 0x14543ab84291406 0x152630e831f8576 0x14ec30f87350e01) (w 0xa944fa85150576 0xc7c21485490a5a 0xc7e184860a8577 0x127424c80cd06d9)) (q (w 0x35c00880d48a2b 0x3522a4c3d707b2 0x132a2a5c3090922 0x187400480190002) (w 0x192c2814569800a 0x129c2a045758a5e 0x28ec30d81e30aef 0x3dc4f245798eae))) (q (q (w 0x27442ba864b13ea 0x186c2a080a903c6 0x96c2bc88eb04de 0x27922bcc757060e) (w 0x14bc4fa864b06ce 0x78a2bac7570aea 0xf142ba85878962 0xaac0f145798af2)) (q (w 0x1d5a2bac5750af2 0x3fc0d245798cf6 0x15d62bc88eb0aea 0x15d415d873d0851) (w 0x15d625783c48853 0x243c44d80d70a95 0xf143ab855107a2 0xa4c2a1849c8a97))))) (q (q (q (q (w 0x280c21484cb06b2 0x1d5c18480d70c3a 0x14b4257854a8a87 0x12d429645438a86) (w 0x3540f184910a9e 0x152c3ab849d019e 0x280a25ac5431222 0x10a630e85090852)) (q (w 0xf6410c8153125d 0x15241494509896a 0x73628484b5039a 0xa3414a86250a59) (w 0x2f42c344b581ae 0x14240e6854b096a 0x12d6257852c839b 0x1d5c2578a690789))) (q (q (w 0xf12284c7570612 0x12cc25781e305aa 0x11441f342d58a12 0x181c214864b091e) (w 0x14b42a785850c96 0x280a1f3c75705aa 0x7cc29644298c3a 0x12c41e2448f85aa)) (q (w 0x27aa247c1e3091e 0x18b416e88eb065a 0x187450185470346 0xb54296854f091e) (w 0x27d41f389e50eae 0x2aac0d2432d839a 0x27d41f389e50ad2 0xcb432888eb039a)))) (q (q (q (w 0x186c16a852d0eae 0x235a196c2d50a5a 0xcb42ea89e50b56 0xcb60e689f50eae) (w 0xcb4475865106c5 0xb5429687570a9e 0x9c4293848a865b 0x150405484e308ee)) (q (w 0x7344fa829b04b2 0xb54296861d1406 0x78c16a852d0c36 0x15a2054c1a5065a) (w 0xb5429680a90c36 0x73655b823e8153 0x86211fc1570a2d 0x247c4fe8271828e))) (q (q (w 0x280c14e89f5144a 0x157c0f1861f0082 0x129415d84b30a82 0x19b215dc7570c4a) (w 0x38a16ac3c9076a 0xaec2ba432d8166 0x18b416e81e28577 0x15043ab8651094e)) (q (w 0xf1216ec2bb0a5a 0x1d5c16e855b0946 0xb762a082bb0a5a 0xb721f3c4a30a81) (w 0xaee15d852d0c36 0x91a16ec61b07cd 0xf9e3258247956e 0x8c629c82310a69)))))) (q (q (q (q (q (w 0x280a16ec2dd0969 0x23ac31282ad0c3e 0xf241dd42bb8576 0xaec25285408777) (w 0x5ee15e817a8577 0x123e1ba82350c19 0x15dc15d861b0a59 0xb4453889f4896b)) (q (w 0x18b42a0808308ee 0x14325861b034a 0x2a43ab855b12da 0xb741e284b503c6) (w 0x27d216ec2bb0a5a 0xb7425a81e30a06 0x10a20f1c2bb0a5a 0x69423b81e314e2))) (q (q (w 0x14b44b68541001a 0x14b430d80a90576 0x132a0f1c2bb0153 0xaee17e830705e6) (w 0x1eca16ec5b711a9 0x52c3da43c58296 0xe4168878a8853 0x6541ff8055094e)) (q (w 0x25543ad87b90f76 0x12ac49d899b115e 0x16b43b087310f5e 0x17ac21485891726) (w 0xe6299836904d2 0x132a02ac4a7087d 0x1f3a214c0010012 0x190a255c0831416)))) (q (q (q (w 0x89c33944b5857a 0x14262f785f70406 0x236c58e84570b05 0x287c52e81f7126a) (w 0x2ac43ee4457819e 0x186c09045278ffe 0x20f418e88330aaa 0x16ac31384b48243)) (q (w 0x1554090cb970242 0x20342d6880e896b 0xc7618e88328a6b 0x1eb428d895314fd) (w 0x150630d88168a73 0x64430d861d0f89 0x12c421f84a313ae 0x121430e87c28a87))) (q (q (w 0x146c25a85431022 0x146c29c87b68a37 0x4860908557096a 0x203c30d84a31035) (w 0x2062090c4b50242 0x16b43ff4287850e 0x4b225ac8031002 0x2e5c2d58a530946)) (q (w 0x142096c61b0866 0x186c0e740518c9a 0x13cc28b41cf887e 0xc9c2f686490867) (w 0xc3c0b08b2906ea 0x22d4143443f8b56 0x186c09085ab1012 0x10fa28dc4a70962))))) (q (q (q (q (w 0x10fe3e588010556 0x208a29cc4a3050d 0x150e4ec84dd0b5a 0x1e6a2a4c96d1265) (w 0x146e0e785ad0a36 0x1ecc0e7814b0969 0x155630d85388a97 0x2c24146841704c1)) (q (w 0x1fbc12c87dd06b6 0x1044b689330c32 0x186c22985550a6a 0x16ac041854b05be) (w 0x4b418e80050242 0x986416851b039e 0x186412c816d0fbd 0xb7c29c880f12da))) (q (q (w 0x2094143803908ee 0x27542d6843f0f3a 0x12d400285430c3a 0x4b40e7831d085a) (w 0x20a01cc61b0b56 0xa1c23b84cb0a92 0x16b441280390c36 0x4b40e7831d000a)) (q (w 0x98432683628073 0x73c096831d0242 0x186c40c416d8072 0x1f740b6879b00fa) (w 0x187402889d508c2 0x16ac01c8261085a 0xe60e7812d063a 0x126c324814f0131)))) (q (q (q (w 0x14615e854507b2 0x25e409080390b56 0x186c09685ab14a6 0x34c5ad40398072) (w 0x1914571864280fb 0x4860a580828133 0x4b62818a710fc9 0x7cc0b6c6a10add)) (q (w 0x97421b8614839f 0x23b4136859d04be 0x9860c882a9061e 0x22bc41e8a3b1709) (w 0x1ca43ac8261100e 0x208441981910f0e 0x18743e881cf02da 0x222a0b6c61b0f76))) (q (q (w 0x73e542848b010e 0x73c20f83a90801 0x16e409c884f0d76 0x12f431986370466) (w 0xa1e253848c839f 0x246218ec6c7007d 0x1eec1e6804104e2 0x2e241588a251096)) (q (w 0x20843d1861f0fa2 0x12bc25284b3102a 0x29aa138c83f0c4a 0x1aac17644178aa6) (w 0x1d543928850886f 0x155c06986a0887f 0x20a229c16d1042 0x146424f8109025a))))))) (q (q (q (q (q (w 0x114c419816d170a 0x3b427c84be8213 0x1ac4367896b0802 0x4b610185090486) (w 0x90a084c61b0211 0x187c3ba416d87ee 0xac43b28453894a 0x12362ca85f688c3)) (q (w 0x23ea24fc9c7002d 0x12d6041830f0552 0x28ec3ae82af0069 0x186c3ba84a30ee2) (w 0x12d43b680830c3a 0x1e424640358386 0xd601a877f00ee 0x118401a86250f05))) (q (q (w 0x145a01ac0350f06 0x1d403c84f709ba 0x1041e4832c80ef 0x1dd406788dd1096) (w 0x1da425784a50ee2 0x1d94159829d0eba 0xa5401a876108a6 0x118622d853e88a7)) (q (w 0x172229c4530c49 0xb6434f40fd81fa 0x128c3ba448d84a2 0x2662ea8098896b) (w 0x10c4284c4a30ee1 0x1d842ab861b0eea 0x10c62298783006a 0x265c3b8861b0969)))) (q (q (q (w 0x114c3c180350ec2 0x192c2198256896b 0x1d403c80770f0e 0x343bc84d9096a) (w 0x1dd422987830862 0x1e0c30d87750a12 0x186c0d9407588a6 0x1d8403a82df0eba)) (q (w 0xd62298783006a 0x14203ac2bd1675 0xa142be40518bb6 0x155c0284047808e) (w 0x1de2e782c480a3 0x74c4dd80590829 0x51c04d80e5015e 0x414066849b029a))) (q (q (w 0x6dc16284911622 0x155c16f80770a8e 0x155c03e407780a2 0x1de03b80798c36) (w 0x1dc2a285dd0741 0x66c04140778aae 0x1b54200407d8c36 0x1d0425d866b0752)) (q (w 0xf8c24584a31016 0xc8c02e83810836 0x2bc2b98717041e 0x16e42a381b703a6) (w 0x23042b585ab0b76 0x18cc01a809d0262 0x39407084f3049e 0x86406681650936))))) (q (w 0x14540f283d707b2 0x1e41b1865100fa 0x1874084855701a6 0x1dc16d80510c36) (w 0xef 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139650057699387),(1,1801489334609272867),(2,2089179),(3,15089733908562725355524),(4,136903896236219),(5,1153058409979240617),(6,136904634491092),(7,7084306412612870471737),(8,13825761438),(9,1153061707239088311),(10,981874339568910491),(11,119857237680279),(12,1121524964774281385),(13,7822257255750862274616),(14,1116998264529788969),(17,884741),(18,1040437629345521833),(19,210470662604424519479910858758),(20,9408956499506975211710),(21,62129789542448),(22,13423018121),(23,92367500042293),(26,17),(27,16108069021),(28,136905305702511),(29,136904701452457),(31,11953868503918762827842),(33,11275534473),(34,7379521876186828554388),(35,1071985916011389090),(38,15089778950057228369924),(39,15906611389),(40,1148554809949610153),(41,1148550411634155686),(42,136905304703061),(44,8892389116999288594608),(46,13691617436),(47,873804443334140073),(48,770176016668516455),(50,14942214005766452543494),(51,59380540809289),(52,8523669583),(53,905329640121639065),(54,9150269673678358126647),(56,69825901379663),(57,1080980472223924305),(58,17114652825),(59,136904970133673),(61,508942495980642345),(62,1144051210657276016),(63,8523669551),(64,1148550411634417830),(65,2039860),(69,83418980980248301673873429),(71,819747499278868537),(74,9150666053128802992166),(75,954868686333616212),(76,1153061708514525415),(77,873787398487720084),(84,15704457325),(86,10182981046451145187346),(88,574473698879504701157432172697),(89,959373384130699413),(90,596757225156414555084433989785),(92,136904701305001),(93,116561118937209),(94,136904701304985),(95,680074333749944358),(97,1252017190694215698),(98,60755643707602818621972628),(99,873798943896707223),(100,106663500783767),(104,954873085051215936),(105,136904768807113),(106,106664910143639),(108,1117009269243183173),(110,17114456262),(111,252231819058225183),(115,9150422829054728536084),(117,571992890495377449),(123,69823350890549),(125,4169256928723025199145),(126,7527145383217088184475),(127,136904902926505),(129,873801142920011931),(132,17047691390),(133,292764765661839380),(134,1148547663124029642),(138,297080443650887201917686930974889700292589568558940164),(139,57430913249700211296395362),(140,18776988476590778013625611272211972100),(143,1153061707239137467),(144,136896781492265),(147,9372062984418702459000),(149,130857454854351),(150,46490927810070404996502242632484065371018355536532757476945215492),(151,1085494516138827945),(153,1144046262184214649),(154,17115291237433247915540746219387142148),(155,136905305038960),(158,571987942693027871),(159,6044420523312590535692965839675418),(160,9371810780640545595444),(161,100616455331999),(162,132507192090782),(165,62126769479721),(177,10625612834976808796184),(180,10805797016),(181,855784546662342809),(182,91883048272648485057429544),(183,106663500832919),(184,7248076835),(188,8892389109849510027427),(189,17114407065),(192,9371999958215322099796),(194,62129319632943),(196,62129789575237),(198,139652204839033),(199,292764765124894758),(202,25692219556204164505796614),(203,9150395774467387613225),(204,127007083389097),(206,981890834189705397),(207,1144046262183968822),(208,29687766798371226153418411210227015990651394244612),(210,128657491075162),(211,69825900961833),(212,172882053677024390689756377873026019262470),(215,10846928735012546469922),(216,10847144907794660253730),(221,17114652855),(222,100066833784994),(223,126455112851618),(224,9408897950511454011578),(226,279807698286521398665425240068),(227,1058473471284682910),(228,13624737989),(230,140754603090113),(231,1416251145350720552134355555853057033188196356),(232,486447590541058127),(234,819754098429468729),(235,72846303896839356083912868),(241,1917037),(243,1080990364607701016),(244,132506654941337),(246,6862999526923884249145),(248,508967238213574701),(249,16711999689),(252,112712828297396),(256,122607896027295),(258,11216124833512066236456),(259,62129789599789),(260,292764765124861984),(262,1044962122109927575),(264,873802793664045225),(266,16644735128),(267,128654740119714),(268,1687710),(271,64080152827052749939523640),(273,62129655570479),(274,752701396206807393104721936416),(278,8670965130571285889173),(279,136353737015348),(280,56631426072623),(281,8523595823),(283,2292184664663902169304070635962372),(284,4169256925424154697760),(285,5192891141693441717146721598242984),(286,109963243364404),(287,88516995022928),(289,11215908654132681343016),(290,11216124826914795126824),(291,140754603090107),(292,11216124835161333661736),(293,140204444573889),(294,10182981076687983411221),(297,596759038729728515203826811048),(298,131953275003048),(299,1148554810285080777),(304,25692071982253773517012996),(307,105564995936424),(312,17047683198),(316,1148547113099706558),(321,252231819259592726),(323,1144046262183723093),(324,524937357149528015805400653874),(328,8634112159975696490590),(336,9445849989301513732216),(337,100067035119783),(339,864791194214801465),(349,1121500772228898869),(350,2089183),(361,1148550412104114359),(362,8560248627435868070041),(363,17114382531),(366,118478899786350502980222982),(368,53882177364018),(370,7181320242),(372,109964048670784),(373,104465887043737),(374,737844302162181460226912567322),(375,140201222922393),(376,1144050652847915102),(379,8892380109246989394082),(385,109961364021272),(386,265743167897444377),(388,132507192058014),(397,112162871140533),(398,12064548968361020137538),(399,72846488539946319787458718),(400,1085496718316200105),(402,8744815164409612288203),(406,64382458059931005006037128),(411,69826572197935),(415,69826572148783),(416,8523309087),(418,117572721930475793989894150),(419,1582186424452580546205703156662278),(421,122106156644342787438133278),(427,9150665994297548857451),(430,140201558532283),(431,1148531167496429735),(432,113262651236539),(433,1153058409375342745),(434,139654688211003),(435,69825095753783),(438,1044962122109862046),(443,382841706011574297),(444,6936818014670272815186),(446,8781708646508911755420),(448,954869236425367636),(453,1148524020133863590),(454,495455339820146730),(459,1468219113490415687),(461,64080152809053744592830486),(462,72844901930781155238682784),(463,8523400164837550211230),(470,508953492036427817),(472,1468216364308684866),(473,9372062987717639602286),(476,136905304703060),(477,1044952225498603715),(478,51683154083914),(479,918840439607877786),(480,8523726939),(481,140754603008187),(482,8486258940773044592693),(483,7416460405278793474198),(485,119856968712277),(487,119860189937749),(490,1080990367828926536),(493,1121523313560445097),(498,869297544702009494),(499,140204444623035),(500,129208120107174),(501,1116998272919437369),(502,5030631862445380626379100524970136),(504,7971254385303482668233657216450564),(507,69826572066863),(511,35737819324436),(513,62129655570511),(515,7010586999661312336025),(519,932356736383549611),(522,119860459299015),(523,77380144857966264375058601),(524,1153061707239186583),(529,62129588314185),(530,140754603040951),(531,810740300024061992),(532,9372067506162419269800),(533,172879228499638258845803380607088704225286),(534,1148554810150625467),(538,1144046262183952436),(539,980480549862115994107140915226),(540,533581362430746806820135279452862684463110),(541,1827035),(543,5030334710891531416292169246457872),(544,62129655504975),(545,140754603040999),(546,7416415369282519769238),(548,981901280422330458),(550,14027415752),(555,581901339115189962309044076697),(556,100067638968441),(560,1004412131264159927),(565,1071985918628880557),(568,981901275522916436),(569,109963377287222),(570,980482363435317363686160793632),(572,2089298664070889265111775794298884),(573,127007083274403),(576,14757800629119163580434),(578,62129588052009),(579,7084387493900917923864),(580,140203773485214),(582,8892235973167320187033),(583,5192893617573557248880685158432800),(584,130857454854339),(585,864791195288543289),(591,77379296105051598582145175),(597,12080840756),(598,1085498367852109997),(610,1085496718316355740),(611,8633950029289935356063),(612,905329090500042905),(613,16711630906),(627,1342130966160039973),(631,106115422937241),(632,1515641),(639,69825095802911),(641,139654688333977),(643,292768064666533917),(648,596759038729724008855957414057),(650,127558852591769),(657,1085496718383702182),(659,8486367065097252544553),(662,136355146301549),(663,1153058409979125913),(669,927847638392807577),(671,113262651236535),(672,136903828127828),(686,9408956502256828022974),(704,9372062987717371166783),(712,7181082669),(713,292768064398073904),(722,508967238213574697),(724,1053946778960019610),(741,172882053737965714429857608114666477846534),(764,66800973817991109363007642),(772,9187383865151929393300),(796,572013783833649199),(797,7822284278442500808763),(813,14351864145614343290884),(814,14315015698961427202052),(815,14499438098204019703812),(816,130857387499686),(817,14647012050793696116740),(818,936721143684347846216939499218707801251561476),(819,14942159955973048942596),(820,14610163604140780027908),(821,15089787958356128956422),(823,180758892735751273004128059396),(825,1541621601013594069809542570573828),(826,14794640053176776130566),(827,14942204997467551956996),(828,1116958684661334040),(829,136905372475561),(831,14610172612439680614406),(832,15052948534298516406290),(833,3186983),(834,8523489359),(836,3219733),(837,3252501),(838,9150404785519161229371),(840,151098332143503642042877495923767377002502),(841,3219739),(842,292766964684890131),(844,252231819058339862),(845,193137990638882247014594314246),(846,3318049),(850,3252519),(851,3187007),(852,3219755),(860,292768064599425049),(861,3219787),(862,100065961246871),(869,3252551),(875,14315177848892333588552),(876,136351589531732),(877,1486237360290619461),(879,14647174186978827886626),(883,1468216364308684869),(885,3187055),(887,1148520721666203814),(890,136353670561912),(893,6789226047683295010919),(894,954862088324022309),(895,11216124826914795118632),(896,14228717689),(900,999907981746692263),(908,6912581673),(910,1153061708312830135),(911,4899495972),(915,69826169856062),(919,64080152745987958593191996),(922,113812943855769),(923,292766964819337252),(924,132507057873052),(925,35738087759913),(926,32439351549993),(929,1080994768224878794),(935,16644636824),(937,69825297080375),(941,7248633924),(943,35737819324452),(945,571989592027619366),(947,1148550411902787771),(949,62129319616553),(951,13825794206),(953,1071984270166794398),(957,954862087989067925),(958,855785096552456355),(960,1071986469458370723),(964,1044948926493917320),(1056,1116998272919437433),(1060,1116998272918429749),(1061,13289054361),(1063,14462598659850004201478),(1065,2089281327771555914135819929124868),(1067,15503966409),(1068,69826370822199),(1072,18776927656597554358921924727409786884),(1075,1459212463790161989),(1076,14499483139698522718212),(1078,8670969634721742938274),(1082,140203705983135),(1083,15503966415),(1084,1144046262184214612),(1086,7382851658),(1087,1085496718316355754),(1088,508967238213845034),(1089,62129789820970),(1090,1071985917487964323),(1094,7248601124),(1095,53881774612516),(1096,32439351549988),(1097,58830784749615),(1099,116554340130821),(1101,15503794326),(1104,1148554810352296158),(1105,1058467972921188506),(1106,127558852329583),(1107,1148524020133961878),(1108,8523571262),(1109,1148524020402397338),(1110,129207314800794),(1111,7584145444),(1112,8523472958),(1113,69825297129527),(1117,1148521271623344282),(1118,1085498367583641769),(1119,869297544769233046),(1120,14631469149),(1121,14832795821),(1123,6912786470),(1124,7382818886),(1125,486421748863377444),(1126,126457461932231),(1128,1035941177416278213),(1129,98959737905157),(1132,132506722296015),(1136,1148547113099509926),(1137,69826169856070),(1138,1153061707239137463),(1142,59377990410281),(1143,1144050660901961848),(1144,70126220802705891154796680),(1145,1116998272784728125),(1147,116560447348790),(1150,59380205199433),(1152,69826169856038),(1153,62129655324720),(1154,62129789829193),(1155,62129789821002),(1156,69825095802939),(1158,15435915332),(1161,69826572542046),(1162,508967238280683561),(1163,60480052191267),(1168,60480052191273),(1170,59380540547113),(1171,1116992771199557683),(1172,62129588461638),(1180,128654404575399),(1181,8120705077),(1185,104466155413658),(1186,69826370871355),(1188,1071984270166532259),(1189,8670956115124821647541),(1190,12818833518),(1192,74961887138102022467182633),(1196,7584202832),(1197,7822284278447064383545),(1200,508966136890007593),(1202,7822176138174099054645),(1205,14351918195407746891782),(1206,15705358435),(1210,102266795630643),(1214,14899732639),(1215,2285845),(1216,62129588461641),(1217,1144036913785069754),(1219,864793395251372126),(1220,32439150133274),(1221,571990141984759834),(1222,1040437629546848425),(1226,1058459725174702275),(1228,1117009818462634105),(1229,8523751527),(1233,1058450378654703779),(1235,855787295844130979),(1236,69826169856094),(1237,69826169856091),(1238,50033483923482),(1239,1622111),(1241,1053958868621434964),(1244,7583899696),(1245,1085498367852232860),(1246,1058448727709048926),(1247,8523276319),(1248,136355146301539),(1249,8892402629444485013660),(1250,122608164495519),(1253,292768064666509337),(1255,13423255673),(1256,1153058407294771353),(1261,140201558532279),(1262,34088820318234),(1264,508966138702258250),(1268,423388947876945945),(1269,292768064330965030),(1273,1153061707239137439),(1275,819747501359702073),(1276,105565599989821),(1277,6577299529),(1280,136354072559709),(1282,819754099503210553),(1283,100067639099513),(1284,864790095776915513),(1285,98966248038452),(1286,14647124667723489001476),(1287,105563317510208),(1288,1226688005682106470725624383795413841875091460),(1289,114912656949447),(1292,15121652085187000624538223610226065412),(1294,869297544769233062),(1295,104465954168985),(1296,106115624263833),(1297,1144041864204861641),(1298,14899667097),(1300,127007083389081),(1301,105565197238393),(1308,7084378472408079827080),(1309,1121528811856863385),(1310,119860995498074),(1312,572019282264154167),(1313,1085496718383702214),(1314,132506923622601),(1315,1153058407294967977),(1316,59378191736873),(1317,16710795271),(1318,7584202829),(1323,574473698252265855907775398024),(1325,508958441114017824),(1329,292768064599400473),(1330,102266125508775),(1332,132507124949193),(1334,999915671146381336),(1335,1153058409979633848),(1336,53881573138485),(1337,75264118629071318338977942),(1338,9150639029325103300719),(1339,77380661380294631497326750),(1342,14899863753),(1344,116559507824680),(1345,136354072313941),(1346,7584104516),(1347,876580),(1348,7121267470150010355764),(1351,571992890763812889),(1352,69825297129531),(1353,6912884786),(1354,116561118691392),(1355,1765453939715137602),(1357,69825901084719),(1358,69826572116015),(1360,130857387499689),(1361,17114456265),(1363,140754603040975),(1364,122609372291223),(1365,69825095802935),(1366,70124486750212318741995656),(1367,16040058942),(1368,35737819324457),(1370,8523358239),(1371,140754603090127),(1373,131957301944532),(1380,35738087776281),(1384,508967238280683567),(1385,126454038577237),(1386,7248601156),(1388,126458065518694),(1392,102266796671027),(1397,76775645018617812804952158),(1398,927845989125177494),(1399,140204377366648),(1400,58830784995401),(1401,104465886945433),(1406,7382851626),(1407,112163139592379),(1408,8670969634721742938284),(1410,1040432681274646678),(1411,100065759371318),(1412,1148548761762881719),(1416,127006948999326),(1417,1040435979809628329),(1424,70126220802706441380372646),(1425,869298094726373530),(1426,130857387450534),(1430,119988322814695694584037380),(1432,140200820269209),(1433,116560447602742),(1434,17114652873),(1435,127006948925591),(1436,127008492806297),(1439,102815747006615),(1440,62129319714863),(1441,35738087776282),(1443,9408956483562110443640),(1444,131957301944492),(1445,60480321019942),(1449,131954818023509),(1453,14228717720),(1459,9371900854832117121108),(1464,986394983572717723),(1465,999899733463122071),(1466,9371765743541136859193),(1468,8855473085561676226654),(1472,13825925271),(1473,9150512907099087233144),(1477,810731503931039785),(1487,62129789820976),(1489,34088820318250),(1490,128657088520298),(1491,7822239241349198676025),(1493,7379517383580169338937),(1500,819747494782476325),(1502,900819993112813625),(1515,756688308402659385),(1516,7600927854263769931926),(1519,120960574849045),(1520,1058450378587398298),(1522,1080992568865448030),(1523,1117021365884354628),(1524,7181082665),(1525,2398355983549021290525),(1526,1468225710895726663),(1530,7416487440072240963742),(1534,105563317805120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475392 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40c07c840900b9 0x2cb203cc1f703ea 0xcc46340af84c6 0xaf408f40318062) (w 0x39615e88e48067 0x7cc3a084a31495 0x145207cc0310e96 0x1d52082c55907a2)) (q (w 0x1d5208fc0f9095e 0x51e3a280f9094a 0x1dca0cdca290e01 0x4143a041b38612) (w 0x1d54018874b095e 0x47c3a041d381f2 0x3e43128754823f 0x74c5148a0483cb))) (q (q (w 0x1d2c259872d0c3e 0x47c07c87550062 0x2a02018c14703ca 0x73a07cc06b0c3e) (w 0x138c23b84bb1226 0x23da08fc0350062 0x3e630f80f9054a 0x18920a3c3cd0431)) (q (w 0x2adc10c40f981f2 0x33407041cf8c9e 0x15640e340e182ca 0x20fc34687f4838f) (w 0x79649387f483a7 0x83e3e485270f65 0x1972127c03510a5 0xd44344285806a)))) (q (q (q (w 0xb1601a8668854b 0x19da026c0350099 0xd403243a1806a 0xd433a40658062) (w 0xd433543d98062 0xc44b543e38062 0xd433f4409806a 0xd4427441b8062)) (q (w 0xc432d44318062 0x114e01886628867 0x12d601880351431 0x1a284c0310cbd) (w 0xc433340078062 0xc401a86908a37 0x14d6018869a8a4f 0x19ba11bc031046d))) (q (q (w 0x9a29cc031006a 0x2832013c031006a 0xd450845438062 0xd42e545498062) (w 0xd423c454b8062 0xd401881c488f3 0xc401a8344838b 0xc401a8438868b)) (q (w 0xd401881948873 0xc401a8860832b 0x155e01a86728aab 0x4622adc0310cc9) (w 0xd409a41198062 0xc408a41358062 0xd42154115806a 0xd41a3442b8062))))) (q (q (q (q (w 0xc40d443478062 0xd401883f08353 0xc401a81a087e3 0xc401a82dc8343) (w 0xd4018826085bb 0x10fe01a843e84c3 0xd601880350259 0xa12018c031015d)) (q (w 0x10cc14240af8812 0xc361868506825b 0x28143dc81970fc5 0x150c26f82c4832f) (w 0x1862261c4c3097e 0x16dc56844df83ca 0x15a612c8bb88a0f 0x1f7a1abc357106d))) (q (q (w 0x15be41b87cb053a 0x10e21abc03906ad 0x107421e84b1054a 0x1764129441d93d2) (w 0x15ce365841a84a7 0x226c2a885d70419 0x6ba106ca6910ae 0x29ca0d7c41b0d4a)) (q (w 0x117c53b8151029a 0xf3a0a8c35b0c8a 0x15d62538799020a 0x6541ff84c90fb5) (w 0x1ff404188af15aa 0x19c084880b0c9a 0x16542ba88231336 0x1f6a0cac4a70f32)))) (q (q (q (w 0x20c3fe84c901ee 0x42432884a70f32 0xf3c0ca88270c96 0x6544e883ce832b) (w 0x6562a084a70f32 0x208a1e5c5030795 0xeb43b5880b03e6 0x6543d88083104e)) (q (w 0x153c1b18448875b 0x208a1b1c65103e6 0xeb42f583630352 0x3ac13687fd0622) (w 0x20c12c81910532 0x4243ed81950f62 0x1504075c3cb0906 0xeb62dc843086c7))) (q (q (w 0x2c8a0d2c1a511d9 0xb2c45f834d093e 0x96414c826c8797 0x192c0e643cf8322) (w 0x1d7c3ed41cd86c6 0x191439d84cb06b6 0x6441b1864b0ba2 0x18743e381cd0ffa)) (q (w 0x1ff40d281950f62 0x1ec430e87c7039a 0x12143d841a5832a 0x6944128827032a) (w 0xce3268032839b 0x209a0e6c1cd0105 0x1ec43fe81a50242 0xd8c0e6824b032a)))))) (q (q (q (q (q (w 0xedc23683f28243 0x76c10981dc832b 0x6d4063832c834b 0x1743c483b5034a) (w 0x31e02082cd032a 0x862065c0cb0889 0x68443340c7818e 0x27841c68a4d0be2)) (q (w 0x15cc1d841958b5a 0x31616c80c48343 0x69616381b91641 0x215c1e8850506d9) (w 0x31605b80c4839b 0x38e05980c901c5 0x4b20edc3d31329 0x5a096c0a50156))) (q (q (w 0x153c04c41dd8246 0x7c40ca42138c96 0x88c1c789170806 0xb1e28c89290a52) (w 0x245c2018509152d 0x21c25e432d9192 0xa3c0a9876e86c7 0x102436b43b788b6)) (q (w 0x2e400643f38d0a 0x13fc1198430888b 0x40e08182f48893 0x287445f845f1551) (w 0x10b432682cb0026 0x11b65558b0688bf 0x127e08481f316f1 0x42424f867b130d)))) (q (q (q (w 0x3ac0f9800c893f 0x424241849f09ee 0x2f9433d8290893f 0x11b62368a0e8523) (w 0xb7c020804714ad 0x9a42b0867b08da 0x13dc14886330b56 0x10456c446d8212)) (q (w 0x1f402385b314ae 0x26f42368aeb05b6 0x158431985ab0522 0x48427b808304d2) (w 0x424241849f0012 0x1c6c08f403b8076 0x13dc14381371336 0x424241800d0242))) (q (q (w 0x1e9c13087d4808f 0x18dc0a0861904b2 0x1f628c84f708ee 0x1c3438383ff0e05) (w 0x1874107807d003e 0x120c00681211476 0x29c200fc0470212 0x11dc0418b330a32)) (q (w 0x7cc241800d0242 0x2b4c01d81f3003e 0x7e01d81f3003e 0x3fa01dc4830851) (w 0x120c006803b00ee 0xe4319403b8c3a 0x128c388811e808f 0x1f608484f716a6))))) (q (q (q (q (w 0x106c30c88d30229 0x8cc2a584470ada 0x26fc3a983c10c6e 0x1f42f584bb08e6) (w 0x7c27285330c3a 0xec09084f708ee 0x964041407d8212 0x128c40685190c32)) (q (w 0x48403e847308ee 0x3d200fc01f0076 0xc0a01dc0870226 0xde4090407d894e) (w 0x7e2043c1090012 0x16e43a1834706d2 0x18cc11981390b56 0xfd404380470c6e))) (q (q (w 0x11dc27b84bb097a 0xb8c004812100aa 0x120c30e827b09ca 0x79a023c01f0212) (w 0x187400080b90a06 0x129c02384cb0212 0x11140754047803e 0x187424184770002)) (q (w 0x13dc28c854a810f 0x11144b681210ad6 0x41a086190172 0x20c12d861d0212) (w 0x7c2728483010e 0xd1a023c0470bd6 0x12ec25e8139088e 0xda431986370466)))) (q (q (q (w 0x24090847704f6 0xd1a043c4830996 0x8cc03484bd0272 0x2a52075c4f70c6e) (w 0x100207fc4830a06 0xe4420f825f05ca 0xec087848b01ea 0x250c34986bb00ba)) (q (w 0x111c07481f90862 0x12ec25e8379064e 0x18cc31b823309fe 0x45627b847709ca) (w 0x48427b808701fe 0x20c02384cb0012 0x42424184e50c3a 0x544009401f803e))) (q (q (w 0x142c1af40478c96 0x33c5128a1f051e 0x3fe00f808785a2 0x142c28689db15d9) (w 0xaf400f41378936 0x192c12b8b5a8283 0x4dc0a084990832 0x3fe07f801f0906)) (q (w 0x4de40188af0ffd 0x4dc28c826b0c31 0x7a09bc30f0ffe 0x7cc03e414180ea) (w 0x10041de407d8282 0x1b5421885ad09f2 0x1c2848403065a 0x88c13283a9075e))))))) (q (q (q (q (q (q (w 0x22bc30c8a8502ea 0x50623b84a30b2a 0x7c00282e10241 0x25b415e88a082a3) (w 0x5441f3897482eb 0x1f407f801f02ea 0xf143ff41758106 0x25b4569824b13a2)) (q (w 0x964251880d0c32 0x48423b87dd105e 0x1f407f801f000a 0x18620fcc08302ea) (w 0x15428c88af0ad2 0x7c002812108ee 0xaf412b405581fe 0x95e0ba801f041f))) (q (q (w 0x11dc30c825908e5 0x7e412b82618a32 0x3fc00f80050242 0x30c34c41f98106) (w 0x1a3c27a84f90862 0x295c3bd8a3884af 0x9c16f8041021e 0x22bc54281871666)) (q (w 0x54412c825f0fc2 0x146402a82610ac2 0x5d40fc864d0906 0x48407f807d0106) (w 0x296a013c01f000a 0xfc4096815704ae 0x147c28e81930c12 0x27405580a50f36)))) (q (q (q (w 0x544406826d0f66 0x52c14b83ff06ee 0x9642518595026e 0x1f7438d882f0ffe) (w 0x193423b84e5004e 0x1f4041817503f2 0x7c002812101fe 0x111c2f7401f8c3a)) (q (w 0x14640a04027887a 0x5c49c82fa80ab 0xa3414583170632 0x1f6165834d0796) (w 0xc6400b8be1037d 0xd341e5828d0516 0x1dc00c409d8596 0x99c3064019801a))) (q (q (w 0x21414040a58afa 0x2ae19a89ea810b 0x91207fc3390e4d 0xdd435b83f30096) (w 0xce4258806513d2 0x18cc1b785c90b8e 0x230423881610556 0x6440c87971336)) (q (w 0x70c187801f0c36 0x9bc12f80f48033 0x1a4c2a184bd0076 0x8cc18784490836) (w 0x12ea025c6370672 0x21b207ac3f909c2 0x19435b412d82f2 0x6b4198827e826f))))) (q (q (q (q (w 0x54644b85428283 0x862007cbd7001d 0xff40ca41758262 0x12a0cac9e103a2) (w 0x12ec3198113088e 0x9d430b825d097a 0x12e187826d1122 0x7e630d801f0fb1)) (q (w 0x14644638231035d 0x95e032834a8463 0x1282130c5cf0c15 0x484541426787a2) (w 0x1494018861884eb 0x12bc40542818752 0xbca143c1211052 0x6242ab428b83ba))) (q (q (w 0x5c40d841898be2 0x5c4131827e8363 0xa3e36f841a82e3 0x32a13ac275102d) (w 0x157c06340cb82ca 0x31406580c68523 0x266c0bd882a818f 0x209c06385591046)) (q (w 0xa1c06280cb0522 0x1e6413a87db0ffa 0xac414e82b30f62 0x48441487c7055a) (w 0x31e0b4839c818b 0x20a451e861f0189 0x189441440c58242 0x166c15240cb8242)))) (q (q (q (w 0x31606280ca8243 0x864202840f01f9 0xbea03cc1f500f2 0x35c25040cb83ba) (w 0x56091801481fb 0x73a091c2bd1611 0x73e15e864f13e6 0x26320eec3431535)) (q (w 0x9d60dc83e90a7e 0x114a143c35104f1 0x1c340425f84be 0x21604480848523) (w 0x20fa044c5b115a1 0x132c3fa42d18212 0x8e418580ae85bf 0x8e62aa829706ea))) (q (q (w 0xb960ad833906dd 0x68c29b85ab0245 0xd6c1ed88190dde 0xf6c40c8519059e) (w 0x21e2181c01f06b6 0xc0e00f83030172 0x1fec04185030031 0xe0418180470212)) (q (w 0xb3c181812f003e 0x4be00f88788033 0x21e4328809d00f9 0x7c00c800908be) (w 0x424238804a80fb 0x1c543cb82af07ce 0x52c40e861d0dfa 0x20c46080190f5e)))))) (q (q (q (q (q (w 0x1f43fd8009018a 0x11c281404b803e 0x1fec0a5881d0096 0x7c3d7808300fa) (w 0x14e440440478032 0x153c05e879701a6 0x1c54041814b103a 0x6400f86fd0f5e)) (q (w 0x72a025c0470c3a 0x1e5c40482af007a 0x68c00f80bd03e6 0x1bf402382cb143a) (w 0x20c00c87af0c3a 0x6600f804b0ff6 0xf60c180cb134d 0x22ca00cc61b0031))) (q (q (w 0x640fc810908e2 0x186c023c7fb0012 0x14437e404b803e 0x37c199836e80a3) (w 0x2b44bf80c280fb 0xe6c18680851396 0x2763fd87c5052e 0x12dc28b836b0055)) (q (w 0x102437282dd08ca 0x14da015c6870d12 0x17b4309847d049e 0x145c1ba84bd08ca) (w 0x2b2061c15f0226 0x119411c402b8056 0xac4f4816108ce 0xd8a015c2970186)))) (q (q (q (w 0x2a4a015c02b08fe 0x114a056c25908fe 0x186426081770732 0x30c48b81508187) (w 0x16ac349803b015a 0x13d4324841b0862 0x274193802b09e6 0x14440c814100fa)) (q (w 0xc3c14b83ff04da 0xb8c31187c504b2 0x314460801903f2 0x20743fd87150012) (w 0x186c00f804b07ce 0x6f41f4402b8c3a 0xac1c0801906c2 0xf0201dc01f0c36))) (q (q (w 0x176c216404b8b56 0x18ac2a7823a80a3 0xaec15185470c4e 0x1bf413682fd0076) (w 0x9641c087af0532 0x424025861d0f8a 0x7c40c802b00a2 0x7e430d8009018a)) (q (w 0x42423889bd0032 0x7c015881900a2 0x6a201dc61b0012 0x1d9c08483cf0622) (w 0x96414c876b103a 0xec30e87c50dfa 0xac1b483810f5e 0x186c00c81f9003e))))) (q (q (q (q (w 0xac5f4881a8057 0xe043d7861d0f8a 0x7cc404403b808e 0xe440e8589120a) (w 0xac40d803b0426 0x42201dc61b003e 0x640fc83e71556 0xe44828808808f)) (q (w 0x12e015881d1366 0x26cc02583dd058d 0x7e40238039103a 0x1c5400480c50032) (w 0xec40c802b1036 0x186c00f83810ff6 0x186c01988788033 0x2452019c03b003e))) (q (q (w 0x20743d787fb1366 0xac01c8019003e 0x205a00cc61b0066 0x42400481810782) (w 0x6400f803b07ce 0x87a004c61b0056 0x7c00484cb0c76 0x130c26d84be8033)) (q (w 0x6400f895a8057 0xce00280c48033 0x24265852f12c9 0xa2201dc64b003e) (w 0x643cb82ab0016 0x2424168864b0076 0x343fd825b018a 0x2426586230f8a)))) (q (q (q (w 0x2e30d801f0c3a 0x2a4427980f714d9 0x186c3e287fb151e 0x7c00484cb0c3a) (w 0x2e00582130212 0x186c404820f10f1 0x31200cc5330016 0x186c3fd800d1212)) (q (w 0x14cc00484cb0212 0x340438b5a801b 0x3630d801907ba 0x1cba005c00b0771) (w 0x206417f80bd0172 0x2c30d87c50ff6 0x187400484cb001a 0x1f404e400b803e))) (q (q (w 0x1f143fd829704de 0x7c4fc861b0c76 0x18740058ae103f2 0x2005c0090996) (w 0x2c00484cb0c9a 0x6616d802e801b 0xd92017c1f3025d 0x24265802f0cf6)) (q (w 0x6a017c61b0016 0x291c14a801b803e 0x1934004861d0c5a 0x2400d403b8016) (w 0x7c14c87ae8037 0x158430e80830036 0xee30d802f0076 0xec023c0e503f1)))))))) (q (q (q (q (q (q (q (w 0xbe005802f0c9a 0xbc30d801f1011 0x19ec49287ae805f 0x206c0f18981103a) (w 0x201dc02f0016 0xec12588790cf6 0x1f1440c80090996 0xee30d800b003e)) (q (w 0x2c00480190995 0x19443e2810914de 0x186c00f803b0016 0x2c328854f0132) (w 0x3402340198076 0x1ebc00d829916ce 0x16542f7803900ee 0x20c00f881d00e6))) (q (q (w 0xbc1ee800b0012 0x187400c861b0076 0x1e8453187ce8013 0x26a005c009100a) (w 0x54c0a784d5045a 0x66235837c801b 0x15ea00dc0090ab9 0xbea00fc57d00f2)) (q (w 0x5659f82f3002a 0x16a40fd8057002d 0x1ee45f487ce802f 0xe6004802f906e) (w 0xdbc11581d104ad 0x20143d08afd02c2 0x18bc41b852d1062 0x23cc0048005018a)))) (q (q (q (w 0x176410c81310c4a 0xb8c13d8b090b56 0xb0414981b9052a 0xf941ad828d059a) (w 0xa2a01dc2bd0012 0x2f9a00bc5a9002e 0x189404a40478012 0x68c0df803b0012)) (q (w 0xd6c14682950526 0x9dc312802e8077 0xa4c01d89a7036a 0x241ad828d052a) (w 0xee2ea8122805f 0x1401c819d0cb1 0xec15e80130012 0xd6c149802f0372))) (q (q (w 0x4c278828c8027 0x17645c0401386b6 0x372017c0130246 0x22ec0a4821908ba) (w 0xbc0ce82770036 0x4c00b803d0dde 0x220201dc00506b6 0x2441d801b0b56)) (q (w 0x6c1c580388037 0xf401788371382 0x4c00b801503c2 0x2401d800506b6) (w 0xf437782950c4a 0x141ad8013002e 0xc9c00587f48027 0x2416986491612))))) (q (q (q (q (w 0x91422986b4802b 0x12ec23e873d0316 0x9b41ba8209083a 0x1a5418284f30656) (w 0x5400582ab02c2 0x1c942f580c50f42 0x23cc0028a01100a 0x1f3c12d85d105a6)) (q (w 0xaf4512400b8012 0x1f8c0368804802b 0xfaa00bc009054e 0x1fec004827b0c3e) (w 0x2ff200dc4a50c4a 0x73c00d87d5002a 0xbe2e881228037 0x2400d81cf1009))) (q (q (w 0xe630f86f48037 0x64c0b0854308e9 0x2ac43af855b0316 0xda447987cf07d6) (w 0x11fc23b86170e4a 0xee00487e308fa 0x86201ec8d90431 0x322025c5d110ea)) (q (w 0x1d3c46683d3110a 0x142c53e84990936 0x180401e804b0012 0x12e2e88875048e) (w 0x1e82028c0090429 0x189400487f50d72 0x1f8a02bc369002e 0x121c25987f51592)))) (q (q (q (w 0x15e004836900ae 0x1e8400584a70db1 0xab430f8a0a80db 0x1ce0048625042a) (w 0x15c039806d0fe9 0x15e004801b0096 0x1b600483691331 0x1b4039c3690175)) (q (w 0xf344ed829280db 0x2344094849480ef 0x289405b850b008a 0x160c53280770e02) (w 0x1b4067849d082a 0x1b6401d4045800a 0x146400a84df08ee 0x17ac02b80451062))) (q (q (w 0x6c2e88005018a 0x1ce408785a10b3e 0x21fa022c0090096 0x1804192852314ca) (w 0x168402580450886 0x273c5154045800a 0x8bc40f404b86d2 0x204c3dc84a30e76)) (q (w 0x204029804b0fea 0x1922025c0090036 0x154c0de82bd0e12 0x60c02d84151486) (w 0x15f4002804b14ca 0x12e022810d0ba2 0xf458482f711c1 0x1e0443a82bd1622)))))) (q (q (q (q (q (w 0xf602285d10096 0x94a025c2bd0931 0x159c2bf860b0416 0x17441e68455089e) (w 0xf4022801b06d2 0x25f410c40458012 0xaf4324804b008a 0x29f440940458ba2)) (q (w 0x2430f881f0946 0x174415e864906ba 0x137c26482148097 0x14641b4881f08ee) (w 0xe430f80091062 0xf400d80c50096 0xe60048005008a 0xec2a1815f08e9))) (q (q (w 0x1cdc30c818b0326 0x1c943f183eb04b2 0x23cc3e788310a32 0x2a01dc00906d2) (w 0xec01787f5002a 0x1406285eb0072 0x1140e1803d0036 0x13243e140058012)) (q (w 0xda4257893b0f1a 0x1324380400b8966 0xda400ac009042a 0x1ca005c00b0c3e) (w 0x114002800b0c3e 0xda4420402f8036 0x6c005802f0012 0x1922002c005008a)))) (q (q (q (w 0x8cc204400b857a 0x3410c401b956a 0x2dc2006c8ad1146 0x252a00cc1010032) (w 0x6426a840b001a 0xbe09681791186 0x21b400c88c30019 0xbe40278b00801b)) (q (w 0x270c0fb84ad0202 0x342fc40398f02 0xbc01c886d0032 0x342c08aae801b) (w 0x14168843b144a 0x4543e7400d8012 0x18dc3f1832705d6 0x13dc17183691556))) (q (q (w 0xda40068009018a 0x207c002821505a2 0x1bfc173400d8012 0x1ac40f2895106e2) (w 0x144c27e8409144a 0xc0422585c909e6 0x1fd41d98a91065e 0x204c5228831001a)) (q (w 0x207c16882150946 0x241b480050bd6 0x76416c802c801b 0xbe00485648033) (w 0x20c201cc0090ac5 0x243d0403b8012 0x11600487ce807b 0x204a025c009103d))))) (q (q (q (q (w 0x2432c404f8012 0x15e004862080a7 0x194a02dc0090ca9 0x2441d406d8012) (w 0x1de00487e280e7 0x201203cc009106d 0x24392407d8012 0x20e00487b88103)) (q (w 0x19e2043c0090e9d 0x2400e40958012 0x2660048126803b 0x212204dc00911dd) (w 0x24479409d8012 0x2e60048580815b 0x2e0a05ec009168d 0x241f640c38012))) (q (q (w 0xa600480288193 0xa82065c00901b1 0x2407340d38012 0x37600482f081b3) (w 0x74a073c0091381 0x2421f40f78012 0x43600481e48213 0x2bba08ac00904e1)) (q (w 0x2426f41238012 0x4a60048196824f 0x15ba096c00907d5 0x2453a412f8012) (w 0x4b4264823c8013 0x1f0415c878d1412 0x50626a80c48263 0x1e4c50484c90259)))) (q (q (q (w 0x53e09882ad0566 0xba20a8c4d10189 0x4c609882ad029e 0x22f20a7c0cf1609) (w 0x109c04141538612 0x5e65ba82d082ef 0x13a0c0cba70095 0x7b416f41839756)) (q (w 0x53e166814e832f 0x3920cec2bf17b1 0x15640d240e58c9e 0x2d62ac80b4834b) (w 0x288a07ac47701e9 0x8c1f841a9839a 0x8601080348047 0x31201ac40b0189))) (q (q (w 0x140406241b58826 0x72e20880c4837f 0x3120e6c5050189 0x4040624107820e) (w 0x74e27680c48203 0x3120ecc4eb0189 0x2dc406241e5881a 0x7ce26780c483db)) (q (w 0x3120fbc4cd0189 0x12e428740c589a6 0x7e3c0801e83f3 0x17da0b6c16d0491) (w 0xa7c04140218042 0x2dca047c08f00ee 0x12aa0fdc2bd01ae 0x11425787c302f6))))))) (q (q (q (q (q (q (w 0x1e42c480728413 0x7445e80828417 0x2ba04ec045013a 0x13a057c15f02b6) (w 0xabc01e415b8946 0xf40a78082841f 0x7340df82188427 0x128c0f4804e842b)) (q (w 0xbd210fc48300a2 0xd1431a422b820e 0x2745f5422d956a 0x16ac2e280af050a) (w 0x20431a88b1045a 0x85a04ec07d008a 0xbcc50e8385134e 0x4c03b4217869a))) (q (q (w 0x7ca116c25905be 0x640eb422f842a 0x534250401984a2 0x131c2d483d70292) (w 0x48e0918a248293 0xa320a6c29b0079 0xac40bb41d79702 0x5ec0ea423984d2)) (q (w 0xc7c058423b80ee 0x8f62af825108de 0x12943ec82d501c5 0x77c0bf804100ee) (w 0x157c246804104a2 0x4a403b81d5052a 0x4140cf40e3825a 0x8ec03b81d50252)))) (q (q (q (w 0x38e03b8bbd01c6 0x5b20bfc4a30301 0x81c1fb8137826e 0x13f427d86310bea) (w 0x67e5ef82728303 0xb7a103c1cb0af5 0xc9c19e838315fe 0x91e06683c68477)) (q (w 0x9265de81050869 0x38c094829d0412 0x94e082809a8497 0x4a212bc18b0855) (w 0x9a6125825384a6 0x12dc23f84330dc5 0x15430c818b0726 0xec28c88af15aa))) (q (q (w 0xf7404080db020a 0x161402282590066 0x4a413480e300e6 0xd4400542698496) (w 0xde01b821d0646 0x19241c184f3047d 0x7fc01182dc843b 0x3bc01d80f301e2)) (q (w 0xb7c03a89dd1746 0xdc10e832706a2 0x24142d58903046a 0x1142c2846909ba) (w 0x4b414a803300e6 0xde134824b009e 0x5b2078cb49033d 0x102435885310326))))) (q (q (q (q (w 0x26fc48285f70b72 0x4b41b48469153a 0x161407181290386 0x92c0278073008a) (w 0x3ce01b817904d2 0x7f4188819301e1 0x16e420486b102da 0x24142fb8a9d137e)) (q (w 0x1cc2c281c306d2 0x32c1f0804504b2 0x13c07180f30746 0x9a401b81790496) (w 0x11201bc12d0252 0x3c607181d5029a 0x2cc31981b71149 0x86424d80e109e6))) (q (q (w 0x145446c83d7166e 0x5e4471803b0aa6 0x4bc094812d052a 0xf7c0e780f1006e) (w 0xdc096804f0196 0x86c0ef40b381e2 0x106020855f155a 0x8ec24a88a903a5)) (q (w 0x1ce40bc8167016e 0x38c05980050b3e 0x4b412880410196 0xdc1d182950252) (w 0x2ce428a40b381e2 0x3863ad812e8197 0x1252079c0b30b0a 0x13dc0e981f70392)))) (q (q (q (w 0x2dc11d863709e6 0x3cc2cf873902ce 0xa54128804101c6 0x4a4078803702f2) (w 0x104027817f025a 0x3c401b829504a2 0x38205bc12d0252 0x161405980b7000a)) (q (w 0x2ef2059c0f1006e 0xdc14a82510082 0x2cc094812d01e2 0x157c0f480b0806f) (w 0x94407884af0306 0x3c41248129025a 0x4a4071829d0412 0x12b401a805c8083))) (q (q (w 0x9f431a40b38af6 0x1bc11e40b79696 0x1774103406f816a 0x16e44df8534816b) (w 0x36c1b480dd0b76 0x2a7429a40e180e6 0xda407084fd09f6 0x26e206dc07301b6)) (q (w 0x13ec03286b702da 0x3860398a9d009e 0x2bfc1fa84bf0069 0xd5c19383870af6) (w 0x38406e86370b56 0x46c088898b05be 0x36c024831302b2 0x1b40e1836902ae)))))) (q (q (q (q (q (w 0x386274851681b7 0x8ba079c5bb0759 0xb7c03c85ab003e 0x18dc19e89130c66) (w 0x11a428b84d709ba 0xefa088c073009e 0x2e8c16f801f06c2 0x15f40e5803503c2)) (q (w 0x16ac1ab86310af6 0x2bfc081411b89ee 0x6d401a83610432 0x5363c0857b0396) (w 0x18d20abc10702a9 0x13c23481c30302 0x36c088811b00e6 0x38c0788369052a))) (q (q (w 0x10402281790252 0x3c206dc12d006e 0x277203ac0db00ea 0x11fc25a81090676) (w 0x2b54093818b074a 0x6142018519111a 0x38c2ca80750076 0xcc02780730102)) (q (w 0x10402282df01b6 0x24142d5800a80eb 0xd442ca804f00e6 0x104039812d00ea) (w 0x8ac10c400b81b6 0x1d60a685dd06c2 0x18bc005825301e1 0x5ec00540db8082)))) (q (q (q (w 0x10406d82d101e2 0x36e0b282468017 0x3c4037855f0161 0x4b40058251006e) (w 0x2dc071406f8252 0x104004803b025e 0x10bc50940b182f2 0x182c288854502a2)) (q (w 0x18dc2d580e909e6 0x11442c89dd06ce 0xb7c19e855304a2 0x1040bc806f01c6) (w 0x4a401b800b0162 0x154c06540b7825a 0x7e40f682f48197 0xdec06584510022))) (q (q (w 0x105c305849106fe 0x154c12881650612 0x8644a481488023 0x2dc2a9812b06c2) (w 0x4b4094800b0162 0xd3c10a81568197 0x16ac18483c1019a 0x2c405b80110196)) (q (w 0xdc0788129025a 0x982008c1790016 0x16652180591426 0x372058c2510aa6) (w 0x13dc06e40b789e6 0xd8405b8155020e 0x21640b280cd05be 0x2de2d581450ba6))))) (q (q (q (q (w 0x7bc0c581ab02f9 0xf0435785430b92 0x18641b383a1058a 0x14aa065c2590a32) (w 0x32c066c59d0326 0x7ba065c51913f6 0x93c0c5817d0d52 0x11f44df81090862)) (q (w 0x3742e4861908fe 0x13dc1b380cb0092 0x146403482590102 0xb7c19e8ba28093) (w 0x1aa42b584e70166 0x223c05084808167 0xf64059871f04e6 0xc4c08780690862))) (q (q (w 0x26fc12c85190c32 0x6d42bd40a183ba 0x10c406682a48167 0x12405081dd137e) (w 0x2dc28c806913f6 0x13c022808101c6 0x2c401d856b02f2 0xdc005806f0022)) (q (w 0x104096812901e2 0x2e096800b039e 0x40405989c303d9 0xde18a80748023) (w 0x13f411483950341 0x238c0388571071a 0x244d485211696 0x2a403c82d10076)))) (q (q (q (w 0x1be0e581f68083 0x289450f84611095 0x286482804e80eb 0x1f2058c4f90861) (w 0x77a047c08f0926 0x51201cc02d0072 0x314008c011020e 0x165c47e4035806a)) (q (w 0x22e0af808a8167 0xdba05bc25d04bd 0x292062c373040a 0x2e431a40a58aa6) (w 0x2bc35b80c48197 0x31627d84fd00ca 0x2c2066c2810835 0x68c05f40b189ea))) (q (q (w 0x3765c58176817f 0x862071c5590351 0x85403781f3020e 0x5bc0da814081e3) (w 0x11ec13381c70d7a 0x11dc26c83788223 0x49e0cc80868237 0x36e42580db028d)) (q (w 0xdb2094c53f03ad 0x4442ac83d1039a 0xfe234803e8223 0x2882095c15b0095) (w 0x212c06782c9076e 0x1c02097c051144a 0x51e028814581f2 0x526128855311e1))))))))) (q (q (q (q (q (q (q (q (w 0x53603b8ab100f9 0x4608087390021 0x8b2080c34d05bd 0xd4c203415184b6) (w 0x52401681b902a6 0x31e0638b22805b 0x12a0a4c4ef0079 0x1a144ac4157843e)) (q (w 0x232a079c43101e6 0x18620afc3110326 0xf20b2c0e702a2 0x48c01e41679452) (w 0xb60d2802c8247 0x1662c2805903c5 0xa3a0b6c44d0af5 0xcf43b188b102e2))) (q (q (w 0xd640a1815482df 0x54c08380d7039a 0x5b430341078372 0x54e05a82188287) (w 0x2360d1808d0505 0x19820aac2bd050d 0x50205fc89b017e 0x5b61b082150396)) (q (w 0x3aa0b8c01105ea 0x167c01a417989ba 0x441df803583b2 0x137420084be82f7) (w 0x1674090417d88fa 0x27c0c980228243 0xc1409080d91196 0x11416f83070102)))) (q (q (q (w 0x9b4089813e8047 0x96c2ce812104de 0x44c126413f860e 0x232c27386191312) (w 0x1abc011813f01b2 0x106c03284310d16 0xc1c038807f0682 0x11404082df04b6)) (q (w 0x440b640238a32 0x5f407540d982f6 0x1b5421889bf0272 0x167426e804d0242) (w 0x13627b86370b36 0x47403b80a70291 0x13740ac80ed137e 0x57425b40a78626))) (q (q (w 0x13dc26e83f30a2e 0x10241a386e30092 0x18dc0268049814e 0x2042cd807100fe) (w 0x15ac28c85eb06d2 0x13616884f705c6 0x150c21889bf02f1 0x29e04082c5054a)) (q (w 0xac23f81390211 0x20420f83a7077a 0xac02480a68057 0x57c29585290316) (w 0xf042e385c90c6e 0xb8c06c84f7009a 0x114241856b0046 0xb4428c85eb06d2))))) (q (q (q (q (w 0xd040c581ae8057 0x232c038890100fe 0x14641838859124a 0x1fc12b86328093) (w 0x2434295887d071a 0x1e400485910092 0x14cc28c802b0152 0x162015c2d1008a)) (q (w 0x1d8a026c2510aa6 0xb429180770346 0xb4416f80010aa6 0x189402b802b0076) (w 0x2c441b0810280b3 0x6f42a683e9164a 0x185c25d40719646 0x64403882fd04da))) (q (q (w 0x7c2bd808307ea 0x29142c2804d0f02 0x186200fc4dd0b9e 0x62c1d28543016e) (w 0x27ec2958529058a 0x152c09c84bc809b 0x131439c851080e3 0x1340c8810f0106)) (q (w 0x18dc03886130a56 0x173c2b585eb0102 0x7c0af804f0076 0x16406c84dd09ee) (w 0xec1688045148a 0x7e31280570056 0x62026c36700ed 0x120c1068291011a)))) (q (q (q (w 0x170c08440198aa6 0x13dc1e0847f0466 0x4f430c83930032 0x62c016807704b2) (w 0x2a1c3ad8083030e 0x114040805717d2 0x2a403c80e70c4a 0x15c015803b003e)) (q (w 0xf9200cc62505a2 0x17c03b401f9702 0xae31b8753064e 0x7c02f846f0775) (w 0xd0419f816e80b3 0xb444cd859500ee 0x6641ab80a080e3 0x1cf4041807104ea))) (q (q (w 0x1c6039859505a2 0x240c54e85b9026d 0x13c0af813d120a 0x16541b482d101c6) (w 0x9403b82590386 0x26c03882df00e6 0x5a412a8388804b 0xd342778b2305e6)) (q (w 0x2fc1d5804e811b 0x8dc07985ab054a 0x23403b8a9d137e 0xb7c03680811492) (w 0xc4c18882fd00e2 0x165404181911196 0x11401282d100e6 0x6631280190136)))))) (q (q (q (q (q (w 0x8c2c685bd0091 0x1da011c04505be 0xb443a98001005a 0x384231848e804b) (w 0x6c05785ab050a 0x161403486390c66 0x31200dc59b0b3a 0xc9c061807f029a)) (q (w 0x74c0e5805d1286 0xd400881f30282 0x166c00d84f309ee 0x1f416880810b3a) (w 0x2bcc01e401b8bd6 0x164c0b083270172 0x10243588245044a 0x232c041819300fe))) (q (q (w 0x1a455a801b11da 0x1142f5807d05a2 0x10ac4d4401b815a 0x21f457e818b00fe) (w 0x2402388cb0b22 0xb8c00d80a900f2 0x15c241803b0046 0x189405682d1008a)) (q (w 0x25404285268037 0x2a442258a630216 0x2ad412d8945065e 0x50c22680a48047) (w 0x2aa023c5cf0af6 0xc8429180770346 0x161447680830aa6 0x11e03e8a45008e)))) (q (q (q (w 0x18cc03b85ab1179 0x2e404e40499166 0x215c027810713f6 0x20c02484f309ee) (w 0x1e407388ed0b22 0x8c16f80470152 0x6c03e82d1008a 0x6e312801900b6)) (q (w 0x2ac03b814f010d 0x16e420d86a50362 0x266c071804f120a 0xcdc172814b0106) (w 0x11403982d10b2a 0x6c04d807d015a 0x89200cc6250032 0x1f4056826f0116))) (q (q (w 0x10cc35a8687039e 0x14ac5f4818b0a86 0x17ac040848302be 0x186423e847f00f2) (w 0x14054804502a2 0x15c00280e70066 0x10da00dc6250032 0x96c30c8543096a)) (q (w 0x11f40ba81088047 0x1dc12c861908fe 0x11e0198aa3003e 0x11a405983a50041) (w 0x8c02382de8043 0x11e2b580330102 0xb1427980df14b5 0x150c32480770212))))) (q (q (q (q (w 0x16ac00f847f08fa 0x9ac0c482df0c32 0x2f40238313060e 0x62c0af80811546) (w 0x15ac010804f0106 0x22bc56a89250806 0x16541b485190446 0x652010c03309ba)) (q (w 0x62c01080791302 0x120c11188af15aa 0x1654019815f0102 0x145c07781628043) (w 0x9c1a484b1097e 0x173413f80630882 0x1a9c375869d0362 0x90c35886b70d06))) (q (q (w 0x2414113846909ba 0xb7a013c5951206 0x13c013873d02aa 0x6ec03b8259017e) (w 0x1654019815f0c5e 0x176c2b5836900e6 0x6c03980210076 0x189402b80450032)) (q (w 0x240c2d88242804f 0x1ac459a804f120a 0x11fc23e818b0866 0x1e40b28485150e) (w 0xda4010803b004e 0xcc0af808100ae 0x6c03985950032 0xa2010c625008a)))) (q (q (q (w 0x9e553835d057a 0x2d04201802305be 0xcc2ca80810a32 0xea011c56b00fa) (w 0x14c03980230886 0x145c233803e8047 0x1a1c36180b10116 0x11fc23e84330a12)) (q (w 0x5943ad808904de 0x62c011807902a2 0x8403e80ad1196 0x20402b848302be) (w 0x1cc2ca84dd008a 0x189400c80330036 0x6e09d84ba8033 0x31a010c1d300b9))) (q (q (w 0x1d2011c34d09de 0x64098800b052a 0xc1cb82308053 0x106c1ec86cb0c32) (w 0x96c03f80690682 0x2e2c005827b032e 0xd3402c403f8a32 0x2c1ee855f007e)) (q (w 0x21c00c80dd0906 0x4c415987a30f36 0x282c02b80290032 0x35c0fc403f8052) (w 0x76c24e8499008f 0x21c3ce83c9076a 0x22a419389ab00be 0x1e8c06e81310016))))))) (q (q (q (q (q (q (w 0xa4159879b0566 0x12ac01f801900ae 0x14fc02f40298052 0x289201fc3c9079a) (w 0x8040fc4049842a 0x2894425845b0092 0x85424c4049852a 0x64c1764059807e)) (q (w 0x240404f809104e6 0xc11881af026a 0x10c41ec86a90c32 0x96c183807f0682) (w 0x7da001c51900d2 0x6fc0f28aff03b2 0xd3400f802300be 0x164027800305be))) (q (q (w 0x120c040800b04f6 0xaac03e82af0106 0xe0228019007a 0x7e02f802b0201) (w 0x127424c846f008d 0x21c2af803f0776 0x1f400184f7003e 0xf415782ab0106)) (q (w 0x6400580570092 0xa401d82d1008a 0x6400580e50007 0x8e1558122803f) (w 0x2c00f813100fa 0xe00182090032 0x8e406e80011511 0x64001800b005a)))) (q (q (q (w 0x2c01682390412 0xb7a00fc0030032 0x9ec04a802509de 0x5dc02282af007a) (w 0x64001800b005a 0x2fa403c4025803e 0x7c0228025000a 0x2c001802d02ee)) (q (w 0x53c01e401f8032 0xaa41558212804b 0x7c098807d008a 0xe00180190016) (w 0x7e5c5820f0089 0x45425780db07a9 0x2cc402f40298006 0x138c25e402b86aa))) (q (q (w 0xa60158028805b 0xa4023c00b0c49 0x189411c8a888053 0x1892024c0290002) (w 0xa402482090472 0x79a014c029140e 0x45401486250566 0x37431240498006)) (q (w 0xc024843480af 0xfe01f82d68093 0xd54014805f010e 0x116401480570092) (w 0x53c09340298052 0x12601486250016 0x2c11c8a8901b9 0x602480010c4a))))) (q (q (q (q (w 0xd54312898d0471 0x11c01480010412 0xa6001809b0003 0x842023c2351205) (w 0x2c1aa8295007e 0x11c01c403f8032 0xa54015803f009e 0x61c2ca80190016)) (q (w 0xec45781910106 0x4022800300e6 0x7c04140298052 0x2c00081991452) (w 0x13bc04c402b8032 0x640058001029e 0xd5c2f740398052 0xe400f808304ea))) (q (q (w 0x2c015804f08d2 0x1cc2ca80290032 0x600082d10006 0x400c81bb0015) (w 0x4c431240018052 0xc04d801f8002 0x82401180188007 0x400f807d0006)) (q (w 0x8e02980268007 0xe34449891703d5 0x62014c5ad0b12 0xe0018001025a) (w 0x2c03e82ab0049 0x11400c801d0106 0x60008003003e 0x2e0a380038c3e)))) (q (q (q (w 0x14200cc0030e01 0x28a4028401d8006 0xafc05a8128803f 0xbbc00e40258002) (w 0xe608281108057 0xfe1e881cd01f9 0x116000861f025d 0x2e022800b0001)) (q (w 0x1160008b810339 0x50403781251375 0x52023c1bf0396 0x15e00580498006) (w 0x3c17589831449 0x2c02b80010c4a 0x16615b87ae80af 0x16e3d982b70ffd))) (q (q (w 0x15c02ec0030175 0x1cd429d400b8016 0xc380800101f2 0x16602c87fa80af) (w 0x400580cf114d 0x4035801880bf 0x17c0a2401d803a 0x4a202fc0010006)) (q (w 0x2c4fb82951546 0x76312801d00be 0x7600e805f010d 0x7405d40498092) (w 0x12600080490c3e 0xbbc06882b70f59 0x124c00180590952 0x7400586250092)))))) (q (q (q (q (q (w 0x1df40fd828c8093 0x2c02ccaa313b6 0x12400b800f052a 0x1240438625003a) (w 0x418a81708017 0x15c30f8014801f 0x187c04b40158002 0x54252800100ae)) (q (w 0x6cc1ac816a802b 0x762498624802f 0x18d431285bd00b5 0x287c22b8327174a) (w 0x416180570016 0x1242a880168093 0x5e000800b0006 0x5400b80570039))) (q (q (w 0x5c001818c802f 0x4c02e40178032 0x5c00280570016 0x661608000802f) (w 0x2024c3150001 0x229c000405b857e 0x17e18d800080bb 0x2031cb130001)) (q (w 0x22ac000406b97ea 0x1d629d800080e3 0x4ca000c0370001 0x4c05d4037802e) (w 0x2c0018037004e 0x2e02b801700a6 0x2e00580030335 0x15c00580150039)))) (q (q (q (w 0x5600280228017 0x2e001800b00a1 0xbe407881f50041 0x4601a801100be) (w 0x11a00bc00b0101 0x10200ec0450ba6 0x12c00e807915e2 0x76005803b0006)) (q (w 0x186423c8bed118d 0x1a431b83e30d9a 0x14640ee833d0682 0x2c0954021802e) (w 0x8c1ee80208047 0x1dc08680030096 0xec16882df003a 0x184179401d8016))) (q (q (w 0x2a40048727064e 0x3c005803b00f2 0x2c168801d0092 0xb440048632801f) (w 0x1cd403a401d8016 0x3dc251804f00a2 0xb4427b80030096 0x12a010c00b001e)) (q (w 0x8402480030236 0x3e005800f05a2 0x2c16880091289 0x9e001800c8043) (w 0x3c03e82df0042 0x2a403340218016 0x1324025800d009e 0xd6005807d0006))))) (q (q (q (q (w 0x3401bc0090c69 0xec01a80b90006 0x2c007807d05a2 0x13cc5128076806b) (w 0x34004801d1242 0xec01a80830006 0x2c007807d05a2 0x13dc013801c806b)) (q (w 0x1e400486fa804f 0x8401d82d10022 0xd400c80510016 0x2c01b82d0806b) (w 0x36008800c806f 0x8401a80b9006e 0x9c005800f00fa 0x2c007807d05a2))) (q (q (w 0x15c435d86da8023 0x7427d8431121a 0x2a403c803b0a32 0x3fc00582d10012) (w 0x2c01d82d100f2 0xec0d38021001a 0x1f4008808305a2 0xb42004c00b001e)) (q (w 0x3c03e8009004e 0xc9c08b40098016 0x73c004400d8c6a 0x4600c8058801f) (w 0x12c033802b009d 0x14054803b0006 0x14f200cc00b0012 0x10e41d885c1035a)))) (q (q (q (w 0x3d41fe85090d92 0x11dc26e81d1077a 0x1484170826504c6 0x334486401d802e) (w 0x7427c8a871126 0x1e40e8807d0bd6 0x12c033803308ee 0x2a401d800f0006)) (q (w 0x6403b8009000a 0x55a002c00b002e 0x1600580050006 0x1ca004c4a30095) (w 0x26a007c0050016 0x11200cc0050016 0x16c3be80d503b6 0x2a141d1805d06aa))) (q (q (w 0x2c00c803b0a32 0xfbc027401d801e 0x122432484970962 0x33c06b803d0086) (w 0xe8c00e802f0016 0x17401d8519150a 0x14005801906aa 0xc025401d801e)) (q (w 0x2c03b803300aa 0x7400c8017001e 0xc7200ec00b0076 0x119423386e7071e) (w 0x1542f788c9150a 0x8603b8017001e 0x6401983dd0022 0x1e42d685210416)))))))) (q (q (q (q (q (q (w 0x14005803b003a 0x16b410580a1001e 0x1401d801d00f2 0x322013c00f0016) (w 0x17bc54284630746 0x1e42d685210416 0x3c002803b003a 0xbbc06b806b0016)) (q (w 0x84013801900ba 0x82c00c803307ba 0x7403c85ad0a42 0x14007800b0076) (w 0x1e42d6820b0142 0x14005803b003a 0x4404d4019801e 0xdc2008c0050016))) (q (q (w 0x2bc19382df0602 0x16d423380d30e3a 0x245428389610b56 0x266c2ca80530e32) (w 0x1f4120809b0076 0x3c00b800b0032 0x2c0088083000a 0x260421280788023)) (q (w 0x26c00c803b00a6 0x3c0058011009e 0x5cc25a4011800a 0x2d04446840305ce) (w 0xc041948b431526 0x1f401d82df021a 0x165400880770032 0x3c00b809b0066)))) (q (q (q (w 0x26b200ec0050016 0x6e27184770036 0x10042d681f10051 0x1b5420181090036) (w 0x146c00382230d5e 0x99413183a9075e 0xc02582e1150a 0x1464019801d05c6)) (q (w 0x1f401d809b0b2a 0x3c00880770032 0x1e00280170016 0xe2008c595001d) (w 0x2200cc0070332 0x64004c04f0006 0xc01140198016 0x2c06180628037))) (q (q (w 0x53c028401d800e 0xb7c001804d000e 0x86005801905a2 0x1c0dc83e90039) (w 0x9e024811a803b 0x1dc0138aab00f9 0xc0258021003a 0x6600582d10032)) (q (w 0x1c00c85db1541 0x2c001804b02b6 0x2aec0df806e8033 0x1402d80250252) (w 0x26bc3a9401d800e 0x2c1e8801d00ee 0xc16f82d1000e 0xad40b3401d8016))))) (q (q (q (q (w 0xcbc18080fb011e 0xb4400c808300fa 0x3c003800b05be 0x12c27b811e8043) (w 0x74005800f002e 0x2c16880030042 0x3c200ec0030046 0x7400080219576)) (q (w 0x54a000c007000a 0x1c002803f0042 0x23c0c781188043 0x19840d180210172) (w 0x24544b085ab0b76 0x90400e82d10b2a 0x20c001800100fa 0x2c00b800f0032))) (q (q (w 0x47c0254001800e 0x5c16884f70006 0x24000800b001e 0x6ec00340018016) (w 0x9e455180bc8013 0x7041fa83bd09e6 0xc025847707a2 0x2403b807b00fa)) (q (w 0xcc16f80190106 0x3c003800b0002 0x268c1cf401b8036 0x1241a88287138a) (w 0x1c00d80010032 0x400d8009002a 0x400580788003 0x564a2807c8013)))) (q (q (q (w 0x16c09481bf10ed 0xb441ab8015000e 0x4002800b05be 0x138c27b8548802b) (w 0xd5c001804b08ee 0xb7c00a80e705a2 0x2400b80050022 0x85a00ac0010016)) (q (w 0x16c00a804900da 0x169200ac001000a 0x2400582d106ae 0x660028001001e) (w 0x64041894d00c5 0x5403e82d106ae 0x1400080070016 0x1dc52082d0802b))) (q (q (w 0x3c0058009002a 0xd5c073800c8033 0x6416f804905a2 0x1400580110012) (w 0xb441ab80cb0002 0x2c0008005002a 0x43200ac033001b 0x660058007003e)) (q (w 0x3a432484f30059 0x5423b807106a2 0x641e18053001a 0xb84211804f0b56) (w 0x3c001804b01ce 0x1400680070016 0x1600a80090002 0x3c00a84f90389)))))) (q (q (w 0xb7c2a48009002e 0x138c00280e708ee 0x5c00580030096 0x400a80110012) (w 0x3b40518092800f 0x1941d0851b0182 0x1dc35786ab0062 0xfec171801303d6)) (q (w 0x884101800702e6 0x2a1c5cf8883120e 0x17bc54284210752 0x39c001804b08ee) (w 0x2c00b8015000a 0x3c0048001001a 0x22 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h62 h64 h87 h107 h112 h114 h122 h123 h125 h190
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := posOk (f:=f) (i:=190) ((endpointIff z 61 (by decide)).mpr h190)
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
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u209 := (R u210 Z3333 210)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s2475392 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4097,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u6 Z1063 6),(R Z1875 u5 5),Z2896⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R Z1345 u59 59) u155 155),(R Z2086 u43 43),Z3386⟩,⟨Z616,(R u62 Z1485 62),(R u107 Z2419 107),Z3906⟩,⟨(R u65 Z824 65),Z1633,(R (R Z2751 u113 113) u125 125),Z4008⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4122,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1113 7),(R u6 Z1918 6),(R (R u122 (R Z2998 u114 114) 122) u126 126)⟩,⟨Z427,Z1381,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3496⟩,⟨(R u70 Z664 70),Z1519,(R u57 Z2499 57),Z3931⟩,⟨(R Z896 u114 114),(R (R Z1687 u105 105) u113 113),Z2783,Z4029⟩⟩,⟨⟨Z187,Z1181,(R u7 Z1967 7),Z3257⟩,⟨Z486,Z1403,(R (R Z2301 u61 61) u173 173),Z3613⟩,⟨(R u71 Z714 71),Z1550,Z2630,Z3955⟩,⟨(R Z950 u87 87),Z1749,Z2819,Z4050⟩⟩,⟨⟨(R u7 Z294 7),(R u57 Z1229 57),Z2005,Z3320⟩,⟨(R Z576 u108 108),Z1423,Z2334,Z3706⟩,⟨(R u48 Z758 48),(R Z1581 u87 87),Z2693,Z3981⟩,⟨Z1004,(R u44 Z1810 44),Z2849,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4102,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1074 6),Z1884,Z2907⟩,⟨(R u1 Z376 1),Z1365,(R u44 Z2132 44),Z3413⟩,⟨Z625,(R u62 Z1491 62),Z2424,Z3910⟩,⟨Z847,Z1637,(R u62 Z2755 62),Z4014⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4137,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1122 7),(R u70 Z1940 70),(R u122 Z3091 122)⟩,⟨Z437,Z1386,(R u44 Z2237 44),Z3519⟩,⟨(R u70 Z674 70),Z1535,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3937⟩,⟨Z907,(R u50 Z1701 50),(R (R Z2805 u114 114) u126 126),Z4034⟩⟩,⟨⟨(R u6 Z261 6),Z1189,(R u7 Z1976 7),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u107 Z504 107),Z1407,Z2311,Z3644⟩,⟨(R u71 Z723 71),Z1558,(R (R Z2644 u113 113) u123 123),Z3962⟩,⟨(R (R Z974 u52 52) u148 148),(R u107 Z1774 107),Z2824,Z4057⟩⟩,⟨⟨(R u71 Z303 71),Z1269,(R u48 Z2028 48),Z3327⟩,⟨Z580,(R (R Z1451 u61 61) u157 157),(R u62 (R u48 Z2345 48) 62),Z3756⟩,⟨(R Z787 u112 112),Z1587,(R Z2699 u114 114),Z3985⟩,⟨Z1022,(R Z1846 u108 108),(R Z2857 u87 87),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4109,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1093 70),Z1892,Z2911⟩,⟨(R u1 Z386 1),(R Z1373 u123 123),(R u122 Z2162 122),Z3425⟩,⟨(R u6 Z635 6),(R u62 Z1499 62),(R u48 (R u44 Z2440 44) 48),Z3915⟩,⟨(R u50 Z860 50),(R u1 Z1647 1),(R u50 Z2760 50),Z4018⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4155,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1129 7),(R u70 Z1947 70),Z3231⟩,⟨Z450,Z1390,(R u48 (R u44 Z2241 44) 48),Z3545⟩,⟨Z686,Z1539,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3945⟩,⟨Z921,Z1715,Z2810,Z4039⟩⟩,⟨⟨(R u70 Z274 70),Z1207,(R u71 Z1993 71),Z3308⟩,⟨Z512,Z1411,(R Z2326 u125 125),Z3663⟩,⟨(R u71 Z730 71),Z1564,Z2679,Z3971⟩,⟨Z979,(R u107 Z1780 107),Z2834,Z4062⟩⟩,⟨⟨(R (R u71 (R Z314 u69 69) 71) u87 87),(R (R Z1293 u58 58) u154 154),Z2049,Z3372⟩,⟨Z596,Z1468,(R (R Z2381 u112 112) u126 126),Z3854⟩,⟨(R u1 Z795 1),(R (R Z1611 u64 64) u160 160),(R (R Z2721 u61 61) u181 181),Z3991⟩,⟨Z1035,(R Z1850 u108 108),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4117,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1100 70),(R Z1904 u69 69),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u65 Z405 65),Z1377,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3470⟩,⟨(R u6 Z647 6),Z1510,(R u57 (R u50 Z2490 50) 57),Z3922⟩,⟨Z873,(R u1 Z1659 1),(R u62 Z2768 62),Z4023⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4161,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1172,Z1952,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z463,Z1394,Z2276,Z3581⟩,⟨(R u7 Z700 7),Z1544,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3949⟩,⟨Z933,(R Z1742 u114 114),Z2814,Z4045⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1220 57),(R u71 Z2000 71),(R (R Z3316 u112 112) u126 126)⟩,⟨Z521,Z1418,(R u48 Z2330 48),Z3690⟩,⟨(R u48 Z743 48),Z1572,Z2683,Z3977⟩,⟨Z1000,(R u107 Z1789 107),Z2840,Z4066⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1316 u89 89),(R u57 Z2072 57),Z3380⟩,⟨Z609,(R (R Z1479 u89 89) u125 125),(R u48 Z2386 48),Z3902⟩,⟨(R u1 Z804 1),Z1620,Z2742,Z3997⟩,⟨(R (R Z1051 u69 69) u87 87),Z1860,Z2890,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4098,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1069 6),Z1880,Z2898⟩,⟨Z368,(R (R Z1346 u59 59) u155 155),Z2117,Z3388⟩,⟨Z618,Z1486,(R u107 Z2420 107),Z3907⟩,⟨(R u65 Z830 65),Z1634,(R (R Z2752 u113 113) u125 125),Z4009⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4134,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1116 7),(R u6 Z1924 6),Z3052⟩,⟨Z428,Z1382,(R u48 (R u44 Z2234 44) 48),Z3498⟩,⟨(R u70 Z667 70),(R Z1532 u126 126),(R u57 Z2505 57),Z3932⟩,⟨Z898,Z1693,(R (R Z2800 u114 114) u126 126),Z4031⟩⟩,⟨⟨Z188,Z1184,(R u7 Z1968 7),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z496 u43 43),Z1404,(R (R Z2302 u61 61) u173 173),Z3632⟩,⟨(R u71 Z717 71),Z1552,Z2639,Z3956⟩,⟨Z951,Z1752,Z2820,Z4051⟩⟩,⟨⟨(R u7 Z296 7),(R u57 Z1231 57),Z2011,Z3321⟩,⟨(R Z577 u108 108),Z1428,(R u62 Z2335 62),Z3725⟩,⟨Z760,(R Z1584 u87 87),(R Z2694 u114 114),Z3982⟩,⟨Z1009,Z1828,(R Z2854 u87 87),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4104,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1086 70),Z1886,Z2908⟩,⟨(R u1 Z377 1),(R (R Z1370 u89 89) u123 123),(R (R Z2142 u58 58) u170 170),Z3415⟩,⟨(R Z627 u69 69),Z1492,(R u107 Z2425 107),Z3912⟩,⟨(R u50 Z854 50),Z1638,Z2757,Z4015⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4139,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1124 7),(R u70 Z1941 70),(R u122 Z3093 122)⟩,⟨Z440,Z1387,(R u44 Z2238 44),Z3521⟩,⟨(R u70 Z676 70),Z1536,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3938⟩,⟨Z913,(R u50 Z1705 50),Z2806,Z4035⟩⟩,⟨⟨(R u6 Z263 6),Z1200,(R u7 Z1978 7),Z3295⟩,⟨Z506,Z1408,Z2317,Z3645⟩,⟨(R u71 Z726 71),Z1560,(R Z2645 u123 123),Z3967⟩,⟨(R (R Z975 u52 52) u148 148),Z1775,Z2829,Z4058⟩⟩,⟨⟨(R u71 Z308 71),Z1274,Z2034,Z3328⟩,⟨Z583,(R (R Z1452 u61 61) u157 157),Z2360,Z3818⟩,⟨(R Z789 u112 112),Z1595,Z2700,Z3986⟩,⟨(R Z1025 u5 5),(R Z1847 u108 108),Z2859,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4110,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1095 70),Z1895,(R u57 Z2926 57)⟩,⟨(R Z391 u137 137),(R (R Z1374 u89 89) u123 123),(R u122 Z2163 122),Z3443⟩,⟨(R u6 Z638 6),(R u62 Z1500 62),(R u48 (R u44 Z2442 44) 48),Z3916⟩,⟨(R u50 Z863 50),(R u1 Z1649 1),(R u62 Z2761 62),Z4019⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4157,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1130 7),(R u70 Z1949 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z451,Z1391,(R u48 (R u44 Z2242 44) 48),Z3546⟩,⟨(R u7 Z691 7),Z1540,Z2594,Z3946⟩,⟨Z924,Z1720,Z2811,Z4042⟩⟩,⟨⟨(R u70 Z275 70),(R Z1210 u87 87),(R u71 Z1994 71),(R (R Z3311 u112 112) u126 126)⟩,⟨(R u107 Z513 107),Z1413,(R (R Z2327 u105 105) u125 125),Z3668⟩,⟨(R u71 Z732 71),Z1566,Z2680,Z3972⟩,⟨Z983,(R u107 Z1783 107),Z2835,Z4063⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z1294 u58 58) u154 154),(R Z2059 u112 112),Z3373⟩,⟨Z599,(R (R Z1476 u89 89) u125 125),Z2382,Z3866⟩,⟨(R u1 Z798 1),(R (R Z1612 u64 64) u160 160),(R (R Z2722 u61 61) u181 181),Z3992⟩,⟨Z1037,(R Z1851 u108 108),(R (R Z2883 u64 64) u184 184),Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4118,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1102 70),Z1905,(R u122 (R u121 Z2975 121) 122)⟩,⟨(R (R Z417 u89 89) u105 105),Z1378,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3472⟩,⟨(R u6 Z648 6),Z1512,(R u57 (R u50 Z2493 50) 57),Z3927⟩,⟨Z882,(R u65 Z1670 65),(R u62 (R u50 Z2770 50) 62),Z4026⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4162,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1174,Z1958,Z3245⟩,⟨Z468,Z1395,(R (R Z2297 u61 61) u173 173),Z3606⟩,⟨(R u7 Z701 7),Z1546,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3950⟩,⟨Z939,(R Z1743 u114 114),Z2815,Z4047⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1223 57),(R u71 Z2002 71),Z3317⟩,⟨Z527,Z1419,(R u48 Z2331 48),Z3696⟩,⟨(R u48 Z749 48),Z1573,Z2690,Z3978⟩,⟨Z1001,Z1795,Z2843,Z4068⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1322,(R u57 Z2074 57),Z3382⟩,⟨Z610,(R (R Z1480 u89 89) u125 125),(R u48 Z2390 48),Z3903⟩,⟨(R u1 Z811 1),Z1623,(R (R Z2747 u113 113) u125 125),Z4004⟩,⟨(R (R Z1053 u69 69) u87 87),Z1866,Z2892,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4099,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1071 6),Z1881,Z2899⟩,⟨(R u1 Z370 1),(R (R Z1347 u59 59) u155 155),(R u44 Z2121 44),Z3390⟩,⟨Z619,Z1487,(R u107 Z2421 107),Z3908⟩,⟨(R (R Z840 u89 89) u113 113),Z1635,Z2753,Z4010⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4135,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1118 7),(R u70 Z1935 70),(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188)⟩,⟨Z431,Z1384,(R u48 (R u44 Z2235 44) 48),Z3501⟩,⟨(R u70 Z668 70),(R Z1533 u126 126),(R u50 Z2551 50),Z3933⟩,⟨Z902,(R u50 Z1696 50),(R (R Z2801 u114 114) u126 126),Z4032⟩⟩,⟨⟨Z189,Z1186,(R u7 Z1973 7),(R (R Z3259 u123 123) u125 125)⟩,⟨Z501,Z1405,Z2304,Z3641⟩,⟨(R u71 Z720 71),Z1553,(R (R Z2641 u113 113) u123 123),Z3957⟩,⟨Z952,(R Z1768 u43 43),Z2821,Z4052⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z1232 57),(R u48 Z2019 48),Z3323⟩,⟨(R Z578 u108 108),Z1440,(R u62 (R u48 Z2341 48) 62),Z3726⟩,⟨Z771,(R Z1585 u87 87),(R Z2695 u114 114),Z3983⟩,⟨Z1013,Z1835,(R Z2855 u87 87),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4107,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1089 70),Z1889,Z2909⟩,⟨(R u1 Z383 1),(R (R Z1371 u89 89) u123 123),(R u122 Z2160 122),Z3417⟩,⟨(R Z628 u69 69),Z1493,(R u107 Z2427 107),Z3913⟩,⟨Z856,Z1639,(R u62 (R u50 Z2758 50) 62),Z4016⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4153,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1126 7),(R u70 Z1944 70),(R (R Z3103 u108 108) u123 123)⟩,⟨Z443,Z1388,(R u44 Z2239 44),Z3522⟩,⟨(R u70 Z677 70),Z1537,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3943⟩,⟨Z916,(R u50 Z1707 50),Z2807,Z4036⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1202,(R u71 Z1988 71),Z3297⟩,⟨(R u107 Z507 107),Z1409,(R (R Z2323 u105 105) u125 125),Z3651⟩,⟨(R u71 Z727 71),Z1561,(R (R Z2646 u113 113) u123 123),Z3968⟩,⟨(R (R Z977 u52 52) u148 148),(R u107 Z1777 107),Z2832,Z4059⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1291 u58 58) u154 154),Z2038,Z3352⟩,⟨Z584,(R (R Z1453 u61 61) u157 157),Z2362,Z3823⟩,⟨(R Z790 u112 112),(R (R Z1609 u64 64) u160 160),Z2712,Z3989⟩,⟨(R Z1027 u5 5),Z1848,Z2869,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1097 70),(R Z1900 u69 69),(R u57 Z2927 57)⟩,⟨(R u65 Z396 65),Z1375,(R (R Z2165 u105 105) u108 108),Z3445⟩,⟨(R u6 Z642 6),Z1508,(R u48 Z2444 48),Z3917⟩,⟨Z866,(R u1 Z1653 1),(R u62 (R u50 Z2764 50) 62),Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4158,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1163,(R u70 Z1950 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z459,Z1392,(R u44 Z2243 44),Z3547⟩,⟨(R u7 Z694 7),Z1541,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3947⟩,⟨Z926,Z1721,Z2812,Z4043⟩⟩,⟨⟨(R u70 Z276 70),(R Z1212 u87 87),(R u71 Z1997 71),(R (R Z3313 u112 112) u126 126)⟩,⟨(R u107 Z516 107),Z1414,(R (R Z2328 u105 105) u125 125),Z3670⟩,⟨Z735,Z1567,Z2681,Z3973⟩,⟨Z998,Z1784,Z2837,Z4064⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1295 u58 58) u154 154),(R Z2061 u112 112),Z3375⟩,⟨(R Z601 u5 5),(R (R Z1477 u89 89) u125 125),(R u48 Z2384 48),Z3868⟩,⟨(R u1 Z800 1),(R (R Z1613 u64 64) u160 160),Z2729,Z3993⟩,⟨Z1039,Z1852,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4119,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1103 70),(R u6 Z1909 6),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z421,Z1379,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3473⟩,⟨(R Z656 u142 142),Z1513,(R u57 (R u50 Z2496 50) 57),Z3928⟩,⟨(R Z894 u114 114),(R u65 Z1673 65),(R u62 (R u50 Z2771 50) 62),Z4027⟩⟩,⟨⟨⟨Z161,Z4164,Z161,Z161⟩,Z1176,(R u7 Z1962 7),Z3246⟩,⟨Z472,Z1400,(R (R Z2299 u61 61) u173 173),Z3610⟩,⟨(R u7 Z704 7),Z1547,(R (R Z2620 u59 59) u179 179),Z3952⟩,⟨(R Z945 u87 87),(R Z1744 u114 114),Z2817,Z4048⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1225 57),(R u71 Z2003 71),Z3318⟩,⟨Z554,Z1420,(R u62 (R u48 Z2332 48) 62),Z3701⟩,⟨(R u48 Z752 48),Z1576,Z2691,Z3979⟩,⟨Z1002,Z1799,Z2844,Z4071⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1327,(R u57 Z2081 57),Z3384⟩,⟨Z612,Z1481,(R u48 Z2392 48),Z3904⟩,⟨(R Z814 u145 145),Z1626,(R (R Z2748 u113 113) u125 125),Z4006⟩,⟨Z1057,Z1869,Z2893,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4101,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1073 6),Z1883,Z2906⟩,⟨(R u1 Z373 1),(R (R Z1348 u59 59) u155 155),Z2126,Z3412⟩,⟨Z622,(R u62 Z1488 62),Z2422,Z3909⟩,⟨Z845,Z1636,(R u50 Z2754 50),Z4013⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4136,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1120 7),(R u70 Z1938 70),(R u122 Z3089 122)⟩,⟨Z433,Z1385,(R u48 (R u44 Z2236 44) 48),Z3517⟩,⟨(R u70 Z670 70),Z1534,(R u50 Z2560 50),Z3934⟩,⟨Z905,(R u50 Z1699 50),(R (R Z2804 u114 114) u126 126),Z4033⟩⟩,⟨⟨Z190,Z1187,(R u7 Z1974 7),(R (R Z3260 u123 123) u125 125)⟩,⟨Z503,Z1406,Z2306,Z3642⟩,⟨(R u71 Z721 71),Z1555,(R (R Z2642 u113 113) u123 123),Z3958⟩,⟨(R (R Z973 u52 52) u148 148),Z1773,Z2823,Z4054⟩⟩,⟨⟨(R u71 Z301 71),(R u57 Z1234 57),(R u48 Z2025 48),Z3325⟩,⟨(R Z579 u108 108),(R (R Z1450 u61 61) u157 157),(R u62 (R u48 Z2343 48) 62),Z3729⟩,⟨Z777,(R Z1586 u87 87),(R Z2697 u114 114),Z3984⟩,⟨Z1019,Z1837,(R Z2856 u87 87),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4108,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1091 70),Z1890,Z2910⟩,⟨(R u1 Z385 1),(R (R Z1372 u89 89) u123 123),Z2161,Z3424⟩,⟨Z633,(R u62 Z1494 62),(R Z2432 u112 112),Z3914⟩,⟨(R u50 Z858 50),(R u1 Z1644 1),(R u50 Z2759 50),Z4017⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4154,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1127 7),(R u70 Z1946 70),Z3211⟩,⟨Z448,Z1389,(R u48 (R u44 Z2240 44) 48),Z3524⟩,⟨(R u70 Z679 70),Z1538,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3944⟩,⟨Z919,(R u50 Z1710 50),Z2808,Z4037⟩⟩,⟨⟨(R u70 Z271 70),Z1204,(R u71 Z1991 71),Z3299⟩,⟨(R u107 Z510 107),Z1410,(R (R Z2325 u105 105) u125 125),Z3661⟩,⟨(R u71 Z729 71),Z1563,Z2678,Z3970⟩,⟨Z978,Z1778,Z2833,Z4060⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1292 u58 58) u154 154),Z2043,Z3353⟩,⟨Z590,Z1462,(R (R Z2379 u112 112) u126 126),Z3824⟩,⟨Z792,(R (R Z1610 u64 64) u160 160),Z2713,Z3990⟩,⟨(R Z1028 u5 5),(R Z1849 u108 108),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1099 70),(R Z1901 u69 69),(R u57 Z2928 57)⟩,⟨(R u65 Z399 65),Z1376,(R u107 Z2214 107),Z3446⟩,⟨(R u6 Z644 6),Z1509,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3918⟩,⟨Z872,(R u1 Z1655 1),(R u50 Z2765 50),Z4021⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4159,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1170,(R u70 Z1951 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z460,Z1393,(R u44 (R Z2247 u43 43) 44),Z3550⟩,⟨(R u7 Z695 7),Z1543,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3948⟩,⟨Z928,Z1730,Z2813,Z4044⟩⟩,⟨⟨(R u70 Z277 70),(R Z1213 u87 87),(R u71 Z1999 71),(R (R Z3314 u112 112) u126 126)⟩,⟨(R u107 Z519 107),Z1417,Z2329,Z3689⟩,⟨Z739,Z1570,Z2682,Z3974⟩,⟨Z999,(R u107 Z1786 107),Z2838,Z4065⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u122 Z1308 122),(R u57 Z2070 57),Z3378⟩,⟨(R Z602 u5 5),(R Z1478 u125 125),(R u48 Z2385 48),Z3898⟩,⟨(R u1 Z802 1),Z1617,Z2730,Z3994⟩,⟨Z1048,Z1858,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4120,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1105,(R u6 Z1912 6),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z424,Z1380,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3488⟩,⟨(R u70 Z661 70),Z1518,(R u57 (R u50 Z2497 50) 57),Z3930⟩,⟨(R Z895 u114 114),(R u65 Z1679 65),Z2782,Z4028⟩⟩,⟨⟨⟨Z163,Z4166,Z163,Z163⟩,Z1178,(R u7 Z1965 7),Z3247⟩,⟨Z474,Z1402,(R (R Z2300 u61 61) u173 173),Z3611⟩,⟨(R u7 Z706 7),Z1549,Z2626,Z3954⟩,⟨(R Z947 u87 87),Z1746,Z2818,Z4049⟩⟩,⟨⟨(R u7 Z287 7),(R u57 Z1226 57),(R u71 Z2004 71),Z3319⟩,⟨(R Z575 u108 108),Z1421,(R u48 Z2333 48),Z3703⟩,⟨(R u48 Z755 48),Z1579,Z2692,Z3980⟩,⟨Z1003,(R u44 Z1801 44),Z2846,Z4072⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z1344 u59 59) u155 155),(R u57 Z2083 57),Z3385⟩,⟨Z613,Z1482,Z2398,Z3905⟩,⟨(R u65 Z821 65),Z1629,(R Z2750 u125 125),Z4007⟩,⟨(R u6 Z1060 6),(R Z1874 u5 5),Z2894,Z4096⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
