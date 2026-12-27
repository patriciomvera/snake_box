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
private def s2468198 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139650460008506) (lf 286725) (lf 286725)) (lf 62126769446953) (lf 7449731143) (lf 3449251)) (node (lf 84672462880915) (lf 101717107974313) (lf 6241869901) (lf 3309887)) (node (lf 2214846491) (lf 69823216705591) (lf 61030076801067) (lf 3252619)) (node (lf 1035927981128999074) (lf 56629748359235) (lf 132507192107241) (lf 12482723857))) (node (node (node (lf 565253) (lf 119860995244116) (lf 565253) (lf 565253)) (lf 3557187603) (lf 12470404363979179180050) (lf 3244303)) (node (lf 1237015) (lf 136901614182553) (lf 17114587355) (lf 3490121)) (node (lf 12886220952) (lf 1581121) (lf 7584194667) (lf 3506559)) (node (lf 8560118005452542083208) (lf 128107132035271) (lf 203416228479026) (lf 116558433779736))) (node (node (node (lf 237585) (lf 136355146301546) (lf 237585) (lf 237585)) (lf 846777897163456660) (lf 14899789974) (lf 3227941)) (node (lf 828750302635278484) (lf 855787295844155546) (lf 195720318304324) (lf 3408225)) (node (lf 3557072931) (lf 9445602264933595545760) (lf 131957301805228) (lf 14227767301)) (node (lf 1053944578930204834) (lf 129206375243971) (lf 7248511036) (lf 131952670539816))) (node (node (lf 270353) (lf 31339772813337) (lf 12765570287955624935450) (lf 3195187)) (node (lf 4093911069) (lf 95507501207548606221221916) (lf 132506789404873) (lf 3441003)) (node (lf 56627600613411) (lf 1613893) (lf 16175194347) (lf 12080021511)) (node (lf 15906218149) (lf 14832738507) (lf 140203706269886) (lf 109963377180726)))) (node (node (node (node (lf 9518817198302440767492) (lf 126456722931776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12953460909) (lf 7583965261) (lf 3383707)) (node (lf 46732801155093) (lf 136902151184567) (lf 761885) (lf 3440961)) (node (lf 4228112411) (lf 11732696719620923932702) (lf 13355929156955920744490) (lf 3449251)) (node (lf 10920724719606218145828) (lf 13490512067) (lf 132507057856689) (lf 14630469649))) (node (node (node (lf 1613957) (lf 136353669906516) (lf 1613957) (lf 1613957)) (lf 3959840787) (lf 6241820741) (lf 3522835)) (node (lf 10268893331) (lf 34638710399027) (lf 778321) (lf 3178833)) (node (lf 3422855203) (lf 11806208975238779568160) (lf 7315742797) (lf 10201636888)) (node (lf 1342104577746755618) (lf 128106595131529) (lf 16644735156) (lf 131951596797976))) (node (node (node (lf 1286277) (lf 139654620758136) (lf 1286277) (lf 1286277)) (lf 11437260579666835947558) (lf 8120868937) (lf 3309863)) (node (lf 1269787) (lf 35738222026805) (lf 1892455) (lf 3391845)) (node (lf 3557138469) (lf 1597507) (lf 62129856929871) (lf 15435874309)) (node (lf 7315234859) (lf 128656552321218) (lf 210015244632158) (lf 102266661453876))) (node (node (lf 1543675923) (lf 66524279136297) (lf 122610379350171) (lf 3473717)) (node (lf 6241624093) (lf 103916399665325) (lf 128108608430249) (lf 3309935)) (node (lf 10847144904496058220550) (lf 5704851525) (lf 140203773485287) (lf 13422362631)) (node (lf 1450151) (lf 15906513101) (lf 141303956250817) (lf 128655075131446)))) (node (node (node (node (lf 1335443) (lf 139650862661696) (lf 1335443) (lf 1335443)) (lf 16174817457) (lf 14027423944) (lf 3178765)) (node (lf 99516071190675) (lf 106115288703145) (lf 121510666272924) (lf 3178821)) (node (lf 6375858207) (lf 12953575607) (lf 130857723322570) (lf 3187075)) (node (lf 10920724719606218129416) (lf 1646665) (lf 9445818464107210014896) (lf 16643981329))) (node (node (node (lf 581639) (lf 131956025983066) (lf 581639) (lf 581639)) (lf 33538661834773) (lf 14832804037) (lf 3227927)) (node (lf 1253401) (lf 11584834534455804051482) (lf 843875) (lf 3277139)) (node (lf 87650737709102135901454371) (lf 106115691389105) (lf 7584194637) (lf 12080685108)) (node (lf 15772000427) (lf 1044945627757707400) (lf 17249018041) (lf 100066832859176))) (node (node (lf 1679517) (lf 104465954168998) (lf 598041) (lf 3522857)) (node (lf 120409073885339) (lf 4094124077) (lf 1612349146650951718) (lf 3539301)) (node (lf 99517413499043) (lf 5033746499) (lf 69826438324327) (lf 16107044869)) (node (lf 4094009381) (lf 7315497035) (lf 141304358887647) (lf 119858847760436))) (node (node (lf 1812127763) (lf 66524816023605) (lf 122060556427418) (lf 3522871)) (node (lf 14832345243) (lf 864795044787683500) (lf 136904835670185) (lf 3441009)) (node (lf 127004935774371) (lf 117111478853827) (lf 1144046262788374758) (lf 15704342535)) (node (lf 1564843) (lf 8707854109071898132676) (lf 141303889133760) (lf 105565599039546)))) (node (node (node (node (lf 1089541) (lf 128656283091016) (lf 1089541) (lf 1089541)) (lf 132504104607913) (lf 5704933443) (lf 3293453)) (node (lf 117108525703317) (lf 136901614280857) (lf 8523604047) (lf 3162439)) (node (lf 4362346521) (lf 140200551866551) (lf 129758144315562) (lf 3383707)) (node (lf 128105521225897) (lf 12101424440460528091144) (lf 9445818463007429755056) (lf 100065759117336))) (node (node (node (lf 110512261243017) (lf 131956831289446) (lf 110512261243017) (lf 110512261243017)) (lf 11363446580124630417428) (lf 14966907031) (lf 3359011)) (node (lf 84122774184073) (lf 103916399583387) (lf 7181492323) (lf 3440987)) (node (lf 93469629776035) (lf 141300197728417) (lf 132507057873101) (lf 12885426181)) (node (lf 12550758563) (lf 50033081278531) (lf 7315628093) (lf 116559507521576))) (node (node (lf 647185) (lf 104465886920854) (lf 51133398278219) (lf 3326251)) (node (lf 119859250954395) (lf 4362575917) (lf 130857454854310) (lf 3457383)) (node (lf 810740302977712260) (lf 13356277955) (lf 13503521126143666995278) (lf 17046683653)) (node (lf 12684992683) (lf 7315497029) (lf 140754603065566) (lf 136351522422836))) (node (node (lf 82814444134824463330082835) (lf 66524816023593) (lf 1810525) (lf 3277117)) (node (lf 12684861589) (lf 35738356244535) (lf 1117024664621220008) (lf 3391859)) (node (lf 12282290339) (lf 954873085387358340) (lf 13577312605488510795824) (lf 10200743953)) (node (lf 1958079) (lf 5302214727) (lf 3219847) (lf 126456320278586))))) (node (node (node (node (node (lf 286739) (lf 109964048269376) (lf 286739) (lf 286739)) (lf 11215908654132547092496) (lf 7449862223) (lf 3482023)) (node (lf 1220629) (lf 101717107974297) (lf 6241869853) (lf 3350935)) (node (lf 4228128799) (lf 69823216705567) (lf 13355938164705535475786) (lf 3375481)) (node (lf 1384489) (lf 56630151028807) (lf 141303419363561) (lf 12885426193))) (node (node (node (lf 1122437) (lf 126458065109076) (lf 1122437) (lf 1122437)) (lf 3959873587) (lf 1744981) (lf 3260687)) (node (lf 30238247673875) (lf 9150449853405433594024) (lf 17047478490) (lf 3162443)) (node (lf 1335331) (lf 35738356260897) (lf 893035) (lf 3539327)) (node (lf 8560118009301034123400) (lf 114912455614601) (lf 2040021) (lf 119856968712216))) (node (node (node (lf 368657) (lf 139653681234026) (lf 368657) (lf 368657)) (lf 1499191) (lf 696393) (lf 3309861)) (node (lf 828746454143238280) (lf 103366643761306) (lf 195720318304292) (lf 3490145)) (node (lf 29140078370853) (lf 9445602264933595480224) (lf 1957999) (lf 14228168788)) (node (lf 1417261) (lf 129207314784459) (lf 7248511036) (lf 136350717116456))) (node (node (lf 401425) (lf 66524279136309) (lf 12765561280206010400794) (lf 3375413)) (node (lf 6241394717) (lf 106115557187765) (lf 132506789404841) (lf 3162479)) (node (lf 56628540153895) (lf 4899512387) (lf 140203907735783) (lf 12214255623)) (node (lf 15906349229) (lf 15906480331) (lf 141304358969585) (lf 116560447045686)))) (node (node (node (node (lf 1204357) (lf 128655746220096) (lf 1204357) (lf 1204357)) (lf 16174686381) (lf 7583965257) (lf 3178761)) (node (lf 83417800140907063963435012) (lf 101717107875993) (lf 6241820701) (lf 3473729)) (node (lf 6375596059) (lf 106115691405495) (lf 13355938164155175485482) (lf 3473785)) (node (lf 10920688686960707141640) (lf 15503794375) (lf 141303419347153) (lf 15435874321))) (node (node (node (lf 73735) (lf 139652204838996) (lf 73735) (lf 73735)) (lf 92484965266054652776169490) (lf 6241820693) (lf 3227925)) (node (lf 12282175639) (lf 33539064487963) (lf 761937) (lf 3211601)) (node (lf 2886000675) (lf 11806208975238511067168) (lf 7315742765) (lf 11274616837)) (node (lf 1342130966025822242) (lf 1044949476249747652) (lf 2039929) (lf 136349643374616))) (node (node (lf 1417349) (lf 11437260579666835947542) (lf 5704851481) (lf 3408169)) (node (lf 10404224882845128286226) (lf 4362575931) (lf 1612349146651181126) (lf 3424613)) (node (lf 88253503491431971867082756) (lf 4765294659) (lf 69826572574823) (lf 15436128358)) (node (lf 3288703013) (lf 128657491853515) (lf 210015244632126) (lf 105565196386356))) (node (node (lf 1812111379) (lf 66524279136281) (lf 121510733373595) (lf 3359031)) (node (lf 10805813403) (lf 103916399665309) (lf 136905372803273) (lf 3342703)) (node (lf 10847144912192639614982) (lf 5704884293) (lf 16040943847) (lf 14227767303)) (node (lf 1564849) (lf 14832738501) (lf 141304291852528) (lf 131953610063926)))) (node (node (node (node (lf 1597587) (lf 116561655005256) (lf 1597587) (lf 1597587)) (lf 106114751766697) (lf 16107839692) (lf 3195149)) (node (lf 117108257235091) (lf 106115288703129) (lf 121510263619740) (lf 3195205)) (node (lf 1318945) (lf 140200686117047) (lf 130857723322538) (lf 3219847)) (node (lf 128104447402149) (lf 44535120453701) (lf 8892402629997261095088) (lf 17046683665))) (node (node (node (lf 1122313) (lf 136354072559706) (lf 1122313) (lf 1122313)) (lf 33538930286629) (lf 121510330671253) (lf 3162395)) (node (lf 18143619768341) (lf 11584825526706189451290) (lf 876643) (lf 3424597)) (node (lf 11208532131) (lf 141300197744825) (lf 7584194605) (lf 12214902838)) (node (lf 102815948431523) (lf 1044949476249747592) (lf 16712016057) (lf 102265856147496))) (node (node (lf 1679533) (lf 104465954168982) (lf 991257) (lf 3162411)) (node (lf 120409073868947) (lf 4094124061) (lf 131407277777095) (lf 3359079)) (node (lf 99517413531813) (lf 5570617411) (lf 61030076833871) (lf 16107217008)) (node (lf 7315234853) (lf 5436448837) (lf 141304358887615) (lf 126455917625396))) (node (node (lf 5570224147) (lf 31339638497305) (lf 999920078253801626) (lf 3359035)) (node (lf 10805813397) (lf 864795044787683484) (lf 1117024664621465800) (lf 3457393)) (node (lf 12282306727) (lf 117111747289283) (lf 1974385) (lf 16107044871)) (node (lf 1958059) (lf 5436465223) (lf 3162371) (lf 109963645616186)))) (node (node (node (node (lf 73733) (lf 131954818023496) (lf 73733) (lf 73733)) (lf 3691421747) (lf 5704933395) (lf 3326221)) (node (lf 117110136316053) (lf 106115288604825) (lf 8523603999) (lf 3211591)) (node (lf 106113677893785) (lf 17114325179) (lf 130857655943338) (lf 3408255)) (node (lf 6789194545579406164104) (lf 114912455614661) (lf 811091) (lf 102264782405656))) (node (node (node (lf 92369178402948) (lf 136354877866086) (lf 92369178402948) (lf 92369178402948)) (lf 11363464594523139899412) (lf 1818822) (lf 3391779)) (node (lf 88520954929289) (lf 105015911211163) (lf 6913024067) (lf 3490139)) (node (lf 1351717) (lf 141300197630113) (lf 132507057873069) (lf 12885991488)) (node (lf 15771984035) (lf 12175256455500821782594) (lf 884828) (lf 119858042454056))) (node (node (lf 647199) (lf 1515577) (lf 51133398278171) (lf 3178801)) (node (lf 2214830107) (lf 4362575901) (lf 127558852591782) (lf 3539303)) (node (lf 810742502000967812) (lf 13624713411) (lf 13503584177088541573198) (lf 17046741118)) (node (lf 15906218155) (lf 7315628109) (lf 140754603065534) (lf 139650057355316))) (node (node (lf 10134659219) (lf 66524816023577) (lf 6241869909) (lf 3309885)) (node (lf 14832345237) (lf 69823350956091) (lf 1925227) (lf 3424627)) (node (lf 15503515811) (lf 954875284410613892) (lf 13577312605488510795824) (lf 11274616849)) (node (lf 1071961176731369638) (lf 6375989323) (lf 3227907) (lf 128655343566906))))) (node (node (node (node (node (lf 548883) (lf 116561118134336) (lf 548883) (lf 548883)) (lf 11216124826914660876304) (lf 1712209) (lf 3514795)) (node (lf 29138736029715) (lf 106115288719529) (lf 761941) (lf 3375425)) (node (lf 6375612447) (lf 69823216672799) (lf 13355938164705535475754) (lf 3408249)) (node (lf 26940786663461) (lf 56630151012419) (lf 132507192074417) (lf 13422362641))) (node (node (node (lf 1220741) (lf 128657088397396) (lf 1220741) (lf 1220741)) (lf 3691405347) (lf 51132995624981) (lf 3293455)) (node (lf 10256524826167014998022) (lf 9150449853405299277976) (lf 778333) (lf 3195211)) (node (lf 2617548835) (lf 96716463925156082222497824) (lf 7315742797) (lf 1089543)) (node (lf 8560118009301034107016) (lf 128106595147913) (lf 2039989) (lf 126454038577176))) (node (node (node (lf 630801) (lf 136355548954736) (lf 630801) (lf 630801)) (lf 34638441930791) (lf 991317) (lf 3211559)) (node (lf 828750302635278472) (lf 104466155389082) (lf 195719646969892) (lf 3514795)) (node (lf 3020234789) (lf 9445602264933327044768) (lf 62129856929895) (lf 14630469637)) (node (lf 3020251173) (lf 129207314768067) (lf 2089087) (lf 139649252048936))) (node (node (lf 663569) (lf 35737953558569) (lf 12765570287405265141786) (lf 3391797)) (node (lf 4093878293) (lf 106115557187757) (lf 136904835915977) (lf 3211631)) (node (lf 56628540137507) (lf 5704818755) (lf 16175194343) (lf 12482723847)) (node (lf 8707709976289488486564) (lf 14027432133) (lf 141304358969537) (lf 119858981978166)))) (node (node (node (node (lf 1335429) (lf 131954281152576) (lf 1335429) (lf 1335429)) (lf 12953460905) (lf 101553901283135817486237712) (lf 3211529)) (node (lf 83418980732527781374738436) (lf 136901614297257) (lf 121510733455565) (lf 3522881)) (node (lf 4228112407) (lf 12953575611) (lf 131407546245323) (lf 3506553)) (node (lf 10920724715757726105608) (lf 15503777987) (lf 141303419314385) (lf 15704342545))) (node (node (node (lf 188423) (lf 126458467762266) (lf 188423) (lf 188423)) (lf 1482805) (lf 51132995510293) (lf 3277077)) (node (lf 12282159251) (lf 34638576115755) (lf 761889) (lf 3342673)) (node (lf 3422871587) (lf 11806208974138999439392) (lf 925805) (lf 11275378728)) (node (lf 1342130966965354539) (lf 936859236700815496) (lf 25233924152) (lf 139648178307096))) (node (node (lf 1679493) (lf 11437233557518980268054) (lf 8120868889) (lf 3424553)) (node (lf 10404368998033204142098) (lf 33539064504365) (lf 1612349146651181094) (lf 3457381)) (node (lf 95119098552483) (lf 5033730115) (lf 62129856897103) (lf 15704342533)) (node (lf 4094042157) (lf 128657491845314) (lf 210015244501054) (lf 109963242962996))) (node (node (lf 3422724115) (lf 35737953542185) (lf 122610245001371) (lf 3408183)) (node (lf 10537361557) (lf 106115557138605) (lf 136905372803241) (lf 3375473)) (node (lf 11342766243) (lf 97926090784102505085681668) (lf 17114718443) (lf 14630469639)) (node (lf 1958065) (lf 15906480325) (lf 141304291852480) (lf 136351656640566)))) (node (node (node (node (lf 1597603) (lf 119860189937736) (lf 1597603) (lf 1597603)) (lf 132503030833321) (lf 16107839688) (lf 3244301)) (node (lf 117108525670547) (lf 136902151184565) (lf 1826911) (lf 3227973)) (node (lf 4362346527) (lf 17114341567) (lf 1071986469458493610) (lf 3416479)) (node (lf 101716168319113) (lf 4899528773) (lf 9445818464107209818288) (lf 92369177608216))) (node (node (node (lf 40134926082057) (lf 139652607492186) (lf 40134926082057) (lf 40134926082057)) (lf 11363464596172608782372) (lf 14295802005) (lf 3244315)) (node (lf 3825410069) (lf 11584834533905444192282) (lf 811075) (lf 3359067)) (node (lf 11476967587) (lf 141300197744801) (lf 893005) (lf 12482723845)) (node (lf 129204227498147) (lf 1044949476249731208) (lf 141303956185273) (lf 105564391079976))) (node (node (lf 112161730035844) (lf 101167352037526) (lf 8120770585) (lf 3195179)) (node (lf 102265051635858) (lf 35738221977645) (lf 128108608413863) (lf 3408231)) (node (lf 6641602578041397330052) (lf 5570650179) (lf 69826438324303) (lf 16643981317)) (node (lf 7315365933) (lf 6241787981) (lf 141304358756543) (lf 128654940913716))) (node (node (lf 3422773267) (lf 66524279119913) (lf 120960977551514) (lf 3391803)) (node (lf 12684894365) (lf 864795044384964764) (lf 1117024664621465768) (lf 3482023)) (node (lf 15503532199) (lf 117111747322053) (lf 1657386792662171728) (lf 16643981319)) (node (lf 1564839) (lf 6376005711) (lf 3187075) (lf 116560715481146)))) (node (node (node (node (lf 172037) (lf 136352864600136) (lf 172037) (lf 172037)) (lf 3959857203) (lf 6107586627) (lf 3162383)) (node (lf 7822230220957683957892) (lf 136902151184553) (lf 69825364451407) (lf 3227975)) (node (lf 10805805208) (lf 17114325175) (lf 1941613) (lf 3441023)) (node (lf 8560118009301034123428) (lf 128106595147973) (lf 811059) (lf 105563317338136))) (node (node (node (lf 109961364447364) (lf 139653412798566) (lf 109961364447364) (lf 109961364447364)) (lf 11363464596172608667668) (lf 1818774) (lf 3424547)) (node (lf 88520954912905) (lf 104466222637226) (lf 6913024035) (lf 3318163)) (node (lf 29139809902627) (lf 7121298999747529801888) (lf 131957302051020) (lf 13422362629)) (node (lf 15772115115) (lf 12175328513094859710530) (lf 884796) (lf 126455112319016))) (node (node (lf 1216014782356914182) (lf 35737953558581) (lf 12765570287955625001034) (lf 3211569)) (node (lf 4093878299) (lf 4094074925) (lf 130857387475110) (lf 3359083)) (node (lf 810742502202318980) (lf 13624729795) (lf 132507192090855) (lf 10200743943)) (node (lf 12685025453) (lf 14027432139) (lf 140754602934462) (lf 102266795671606))) (node (node (lf 10403094675) (lf 66524279021593) (lf 761947) (lf 3211583)) (node (lf 14832607389) (lf 69823350956087) (lf 59930565173323) (lf 3473779)) (node (lf 127005875298467) (lf 954875284611965060) (lf 1657386792661942320) (lf 12080021521)) (node (lf 1450033) (lf 7449731147) (lf 3350935) (lf 131953878499386))))) (node (node (node (node (node (lf 548899) (lf 119859653066816) (lf 548899) (lf 548899)) (lf 11216124835161333661712) (lf 7583965263) (lf 3547567)) (node (lf 46732801122323) (lf 106115288719513) (lf 761933) (lf 3408193)) (node (lf 2080595991) (lf 11732417495893935570974) (lf 13355938164705535279146) (lf 3424633)) (node (lf 31338833174565) (lf 12027628456416746422278) (lf 141303419347177) (lf 14227767313))) (node (node (node (lf 1351813) (lf 131955623329876) (lf 1351813) (lf 1351813)) (lf 3959840803) (lf 46734814781461) (lf 3326223)) (node (lf 100615582834835) (lf 1531963) (lf 6376104017) (lf 3342667)) (node (lf 2885984291) (lf 11806208975238779568176) (lf 7315742765) (lf 1089553)) (node (lf 1400875) (lf 128107132035269) (lf 1745077) (lf 128653061865496))) (node (node (node (lf 9887797121271134814212) (lf 139654083887216) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 34638307680295) (lf 696345) (lf 3227943)) (node (lf 828750302635262088) (lf 1548349) (lf 195720318058532) (lf 3375461)) (node (lf 3557105701) (lf 9445602263833815416992) (lf 69826572574827) (lf 14630821978)) (node (lf 4094009387) (lf 119860459299010) (lf 69826438225983) (lf 100067638165556))) (node (node (lf 1204243) (lf 66524816023607) (lf 122610379350219) (lf 3424565)) (node (lf 6241361941) (lf 106115557187741) (lf 136904835915945) (lf 3285391)) (node (lf 10846928731713944436742) (lf 5167980613) (lf 17114734831) (lf 12885426183)) (node (lf 1450155) (lf 14832771277) (lf 141304358904001) (lf 126456051843126)))) (node (node (node (node (lf 1597573) (lf 136352327729216) (lf 1597573) (lf 1597573)) (lf 16174686377) (lf 132505178579145) (lf 3227913)) (node (lf 86321931657363) (lf 136901614297241) (lf 121510733455517) (lf 3547567)) (node (lf 6375596055) (lf 140200686117051) (lf 130307900137643) (lf 3539321)) (node (lf 10920724719606218145800) (lf 126457260597442) (lf 141303419314353) (lf 16107044881))) (node (node (node (lf 319495) (lf 128657491050586) (lf 319495) (lf 319495)) (lf 33538661834789) (lf 12544200348022960848916) (lf 3211543)) (node (lf 100065759912082) (lf 11584834534455804051498) (lf 1585318752055590944) (lf 3227987)) (node (lf 6644129827) (lf 141300197744829) (lf 7584194605) (lf 12080021509)) (node (lf 12550774955) (lf 8560226109437932765320) (lf 17249018089) (lf 98967321215016))) (node (node (lf 1417373) (lf 11437260579666835849238) (lf 991305) (lf 3457321)) (node (lf 120407060603027) (lf 4094124085) (lf 1612345298024710182) (lf 3506533)) (node (lf 99517145063587) (lf 5570601027) (lf 69826572574799) (lf 15704563818)) (node (lf 7315267629) (lf 5167996997) (lf 1720444884026638398) (lf 116560312827956))) (node (node (lf 5570207763) (lf 35737953542169) (lf 122060556427466) (lf 3424567)) (node (lf 12684861595) (lf 106115557138589) (lf 132506789159081) (lf 3408241)) (node (lf 100616656707747) (lf 112713432342723) (lf 17114718439) (lf 15435874311)) (node (lf 1400999) (lf 15906611405) (lf 141304291786944) (lf 139650191573046)))) (node (node (node (node (lf 106663500726404) (lf 126457259802696) (lf 106663500726404) (lf 106663500726404)) (lf 132504104607917) (lf 6107603027) (lf 3260685)) (node (lf 99516339658901) (lf 101716973658265) (lf 8523604059) (lf 3342661)) (node (lf 4362346525) (lf 12819325111) (lf 1071986469458493610) (lf 3359103)) (node (lf 128105521160357) (lf 4899512329) (lf 9445818464106941382832) (lf 98966247473176))) (node (node (node (lf 79791760533807327459983364) (lf 128658296356966) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11363464596172608782356) (lf 120960574849172) (lf 3277083)) (node (lf 88520954929301) (lf 105016045559963) (lf 811043) (lf 3391835)) (node (lf 11476983971) (lf 141300197728441) (lf 892973) (lf 12483338298)) (node (lf 129205167038635) (lf 1663051) (lf 140754200363192) (lf 109962437656616))) (node (node (lf 253969) (lf 855785096552431766) (lf 1794139) (lf 3309867)) (node (lf 119857237680274) (lf 4362575925) (lf 130857454854342) (lf 3424615)) (node (lf 774711505958748292) (lf 6644392003) (lf 69826438291535) (lf 16644087928)) (node (lf 11611234469) (lf 6241755205) (lf 140203773386943) (lf 131953475846196))) (node (node (lf 5570256915) (lf 66524279119897) (lf 122060489179290) (lf 3440955)) (node (lf 14832378013) (lf 1564735) (lf 1117020816129196200) (lf 3359091)) (node (lf 127005875314855) (lf 918844288368394372) (lf 1657386792662171696) (lf 17046683655)) (node (lf 1958055) (lf 7449747535) (lf 3195139) (lf 119859250413626)))) (node (node (node (node (lf 303109) (lf 139651399532616) (lf 303109) (lf 303109)) (lf 3557187619) (lf 6107586579) (lf 3211535)) (node (lf 7822230220957885309060) (lf 136902151184537) (lf 69825364451359) (lf 3342663)) (node (lf 12886220956) (lf 1144019871287689398) (lf 7584194667) (lf 3473791)) (node (lf 8560081976655523119240) (lf 110514274869385) (lf 679987) (lf 109961363914776))) (node (node (node (lf 109962438189188) (lf 131957099724906) (lf 109962438189188) (lf 109962438189188)) (lf 12148056213) (lf 1622166) (lf 3195173)) (node (lf 720660063086346376) (lf 104466222637210) (lf 7315677221) (lf 3375457)) (node (lf 2751766563) (lf 9445602264933595545776) (lf 131957302050988) (lf 13422862408)) (node (lf 129205167022243) (lf 120410282221763) (lf 753724) (lf 128654135607336))) (node (node (lf 139273) (lf 31339772813353) (lf 12765570287955625000986) (lf 3309873)) (node (lf 6241361947) (lf 4094074909) (lf 136905372803303) (lf 3391851)) (node (lf 1368103) (lf 111063963566275) (lf 140203907735787) (lf 11274616839)) (node (lf 12684992677) (lf 13758980293) (lf 1153061708313116862) (lf 105565330604086))) (node (node (lf 10403111059) (lf 106115288719541) (lf 6241869909) (lf 3277119)) (node (lf 8117414157133615939732) (lf 69823350956063) (lf 59930565173291) (lf 3506547)) (node (lf 15503646887) (lf 1630279) (lf 1657386792527724592) (lf 12214255633)) (node (lf 62125695672361) (lf 6375989319) (lf 3416479) (lf 136351925076026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x212e06a800b00a9 0x213613182670f95 0x21343ef82710f8d 0x1f7c13c87b0909f) (w 0x214e13887de90a3 0x144242ac0ab087d 0x187c02e485786b6 0x17dc389861e90b3)) (q (w 0x10ea42dc00900ba 0xb5c2de485d8716 0x172a430c52d10bf 0xb8c15f48638602) (w 0x1a8c38886a890cb 0x21a638c866a90cf 0x1842435c2490e06 0x2402385f30e22))) (q (q (w 0x21be1e2851890db 0x13322f9c5f30011 0x17e430948718a8a 0x187c43ac04710e7) (w 0x21e609d813890ef 0x15243dc1f50271 0x144c28d81e307c6 0x1b3630186cc90fb)) (q (w 0x1b6243fc0d308e1 0x1c5438248818dea 0xf8c23a48838d92 0x221e259850a910b) (w 0x3441df81af00a9 0x22240dc80169113 0x178c2ec488981a6 0x1b7638c86dc9117)))) (q (q (q (w 0x140a446c52310bd 0x146a447c4b30a46 0x139c26d48918aba 0x147c282489382e2) (w 0x1c4434848958966 0x2cc12548978d46 0x1a1433782370652 0x1c7430486010cc6)) (q (w 0x22059c21b0e2e 0x17e62fc85f7096a 0x131244cc4b10985 0x1c64369489b86d2) (w 0x8741678234913b 0x1a76380869c913f 0x1c72450c38b09b5 0x181435048a38e12))) (q (q (w 0x1a861c5843e8c0b 0x19ce15786090ce5 0x1312323c7010c8d 0x17fc36488a58962) (w 0xe0c26548a78e0a 0x22ae23e85be9153 0x22b638387090de1 0x1c5a457c89d0e05)) (q (w 0x1b3433448b18e32 0x1c5433282389167 0x8641a348b58e0a 0x22e613f8252916f) (w 0x1b5245dc4970b99 0x1c6437b48bd8bfe 0x193a45fc5a10cc6 0xb2c2df48c18c06))))) (q (q (q (q (w 0x1c2c44084cc9187 0x182438b85cc918b 0x14b444c48c78cc6 0x173420185ca9193) (w 0x180438385ac9197 0x1c2434448cd8d12 0x1c0c2d648cf8e0e 0x1c5c469c60911a3)) (q (w 0x18ca46bc5cb11ab 0x23542e646338e22 0x236e300870691b3 0x1a1633587190d09) (w 0x172a46ec5a30e81 0x1c5436448df9146 0x238e46a85c891c3 0x16b2472c7150cc9))) (q (q (w 0xfdc2e448b5916a 0x239e472868687ef 0x23a62e488b10d7d 0x1362475c38b09ad) (w 0xc2c12948ed82ee 0x12c42a584cc91df 0x23ce25884ce91e3 0x152c47ac4b10995)) (q (w 0x8400f88a491ef 0x182436384c491f3 0x22c436348fb8e2e 0x1936384864c91fb) (w 0x194247fc5570b91 0x7cc15e46518c0e 0x182436988f29203 0x34c16248d191a2)))) (q (q (q (w 0x241610d82389207 0x1d22483c52d0b75 0xb3c158490991f2 0x1742fe86269217) (w 0x22de14888b68c4f 0x16f21fac3f507ed 0x1b9c33f43f78a5a 0x174183867f8c46)) (q (w 0x243e17e85cc921b 0x16b2488c7190d8d 0x24562ff89138e0a 0x137248bc5230e99) (w 0x2454332491982be 0x246e0b78254922b 0x16b248ec16d0341 0x193c301891f8e16))) (q (q (w 0x193e1f5837a8c07 0xe34490c56509ad 0x249614282509247 0x249e2b2817b09b1) (w 0xbc6179804f05e1 0xbce1ad83df06f5 0x1ba2351c7110d45 0x1742ac86250d7a)) (q (w 0x24ae04482369253 0x16ea496c2d70b7d 0x17d42f9492f8a46 0x17d61b484c08be7) (w 0x92a308c611008d 0x17f435349318436 0x1722fec6590776 0x1c4c2fb465990ee)))))) (q (q (q (q (q (w 0x12cc28f84c08bef 0x24ce29185bc90ef 0x12cc292836b0981 0x24d60b184ce8a4b) (w 0x92a49bc4850b75 0xd9c260493985f2 0x24ee2a884cc86cf 0x15d249ec40b0afd)) (q (w 0x6142bb493f8816 0x250e2a884ca9283 0x1c5c30486c70985 0x181e303868c928b) (w 0x11ba346c3c908ed 0x12cc26149478792 0x17fc36484c29293 0x5f426d45ff8e0a))) (q (q (w 0x5f60be84dc9297 0x132a4a6c5470b91 0x8042bb494f8a86 0x254e1bf83ac92a3) (w 0x16824aac1471149 0x1332304c6090dee 0x31237bc4b102ca 0x1c2436b49578156)) (q (w 0x19ba4adc71d12b3 0x257638e866f8e12 0x168426688bd0df1 0x58c26648bd82c6) (w 0x2586044823892bf 0x17224b1c51d0981 0x180636b86010e3a 0x2262488c9110cd5)))) (q (q (q (w 0x150c2ed4965828e 0x253e1bf894e92cf 0x13d24b4c21b0469 0x51c11a496b8716) (w 0x2ac14780c492db 0x25c638c86ec92df 0x16fa4b9c4b11269 0x14b42604975859e)) (q (w 0x25e6050824a92ef 0x1b0a4bdc5210b75 0x257412546c38d8a 0x257618082230b9a) (w 0x25f637a86d90995 0x2522310c62100b9 0xbec2e549498a3e 0x260637a86f292ff))) (q (q (w 0x16842e488a30df5 0x260e4c0868a9147 0x17d24bcc9790879 0x15d22fac4b10a5a) (w 0x1fc34649858a5a 0x1a3c33849878026 0x19ae469866a8ce3 0x1b2a469c97d0e3d)) (q (w 0x1c24359497d8e12 0x2626100857e8d67 0x1b8a4c5c21d0469 0xd6c1e446e38e22) (w 0x263e4598234931b 0x20da30ec7110c39 0x25924c8c4b10966 0x1f724c7c147131e))))) (q (q (q (q (w 0x1fca4c9c21d0436 0x176a4cac7f50886 0x26662b389978636 0x92237cc6f90b41) (w 0x9944cdc22305f2 0x267e1f48410933b 0x26863fd82cb1015 0x102c2a285210ae9)) (q (w 0xcdc19782509347 0x65c0ca83b4865f 0xcde46f86d6832b 0xac246fc2fb0fbd) (w 0x24924d2c2230602 0x5dc12849a782ee 0x131c25a836c9353 0x61426149ab8986))) (q (q (w 0x209429684b30aee 0x150c0b188230ad2 0x26b63888698830b 0x72c10183870cb6) (w 0x15d42bb834b07e6 0x14b426184c10996 0x1ee427488230962 0x204c3c3876b030a)) (q (w 0x20142f388270a86 0x14f4029853e830b 0x14fe18d89008a7b 0xb1415e80ef10f9) (w 0x26be25884cc9203 0x15428e840f0b25 0xb1c17382e50b7a 0x209a4d8c743067a)))) (q (q (q (w 0x114c3d049b38a5a 0x26de27885b6936b 0xa144dcc17304a1 0x15d44b886d29377) (w 0x3ac08e497191e2 0xf4c1a5836c937b 0x1bcc26088f70aea 0x1c2437a86cb0dae)) (q (w 0x152c258871d0e3e 0xd2c1f9838687a7 0x130447b85750d32 0x1b2c36b86f30e22) (w 0xf4c38486f50d22 0x152c258871d0e3e 0x1724252890687a7 0x20ac2a5852d07a6))) (q (q (w 0x16dc2f485e5104e 0xe443a0876b09e2 0x20940de890087e7 0x1a663a185430a8a) (w 0x2084365c47d120d 0x26fe2f388270942 0x27060fe815f0335 0x27024e1c4a10bc1)) (q (w 0x130c2bb84cd0276 0x1bd436486f30db2 0x12c4382870b0e2a 0x271629f85e09383) (w 0x98c3e782e3137e 0xe434c89c10b5a 0x209c29689bb0fc6 0x26fc2f046998bce))))))) (q (q (q (q (q (q (w 0x57c0c2819c938f 0x150c2bb84cd03fa 0x1b64261813b138e 0x1c5437a86c90de6) (w 0x9ac2d687050e16 0x209c29686990f42 0x12c41c883210bce 0x26ec3f183f31052)) (q (w 0x159c3658826830b 0x176c2ee84a11042 0x15cc2f54185830a 0x1b261c4843a8d33) (w 0x1a660c283f30d31 0x16b412284a912e1 0xf4c4e085cb0b92 0x1b4c26644a98a96))) (q (q (w 0x1b1c41287190aa2 0xbcc2c584c50a2a 0x7dc1d883b306c2 0x4cc00b838903de) (w 0x6940d1813b02be 0x1a64413821909de 0x12c43a180390152 0x10ea28ac1851056)) (q (w 0x1b4e2e48699892a 0xaf415f888908dd 0xdfc36948899042 0x8d409d819c8da7) (w 0x172c3e7815f048e 0x150c16382e3099a 0x1c5433289b1067a 0x1c2c37a86d90e0a)))) (q (q (q (w 0x16b438387090e3a 0x13bc10c89bb0fc6 0x20a428a89b48ccb 0x14b4254451587e6) (w 0x26ec3f187410ed6 0xb94099815a8953 0xcfc0d281a305c6 0x1b66413821909de)) (q (w 0xe443a180390952 0x61441583f31052 0xb1c19f47078a2a 0x14b42bb85bd03fa) (w 0xb9c08e49718a96 0x864332833f1363 0x1bd43798971104e 0x1e8413585ad0e16))) (q (q (w 0x61441585150e0e 0x1f8c25883f31052 0x1f415f41859376 0x20821f9c5a5013a) (w 0x270423e85431386 0x145629685ad120e 0xfcc2f589bf0879 0x30c06280f30672)) (q (w 0xaf21f9c7430072 0x13bc0d1866583de 0x31419d833907e6 0xb8c19f43f38072) (w 0x1454131820d0f9e 0x26ec3f184a91056 0xfcc4db88290db2 0x6141c887430072))))) (q (q (q (q (w 0xf4c24a85c887e7 0x209c2a5852d087a 0x1dac2f285e91056 0x10fa1e9c3910e82) (w 0x6fc15e44a98712 0x1b662a885c88a2b 0x6141e989b51051 0x26c41a2418587e6)) (q (w 0xfcc0c2820d067e 0x17433f8308830b 0x5d426d43d38a9a 0x1536274838b07e7) (w 0x6160c2867f9046 0x312379c47d0b75 0x4dc15e46f58072 0x1c1e09a815a826f))) (q (q (w 0x25c603e80ed0139 0xaf2349c7130d25 0xa6c4da49b1837a 0x6160c2829d1052) (w 0x185434ac7010d29 0x19724dfc04706da 0x21ce101804710e6 0x23da2fbc5f70011)) (q (w 0x5d426c49c18da6 0x208c4e4c4e7138f 0x17a441588270a96 0x16da4e5c5430bca) (w 0xa742a5882309ce 0x27362a185db1056 0xb9c17283e900a9 0x8642c8833f0b2e)))) (q (q (q (w 0x272c4e6882709da 0x272e14e87430a86 0x1c6436b87171381 0x15d437886ed0e12) (w 0x125444446d78a5a 0x1724163847908fa 0x1c6438b85bd0b76 0x1d0c29685750dda)) (q (w 0x17a441588270816 0x272c0c288130bca 0x1c5e16385bc8ddb 0x15b4412853f0a42) (w 0x1b5a29fc6ed0bb6 0x16dc27388230816 0x1bb429f882b053a 0x14fe0c288131396))) (q (q (w 0x209c36bc4ed0b6d 0x14fe14e86ed0a7e 0x1bb62c883e90b2d 0x204a444c47d1041) (w 0x14842de49c1889e 0x20a40c289c09397 0x1af430c41858a7e 0x126c2e6453f808e)) (q (w 0x11a4e6c3050c33 0x16ec16f82dd090e 0xb7c2df49cf8b7a 0x1724e9c48913a3) (w 0x14ec02a461d8c3a 0x14a402349d58a72 0x1c4c30989cf0a56 0x274c2aa805d0c3e)))))) (q (q (q (q (q (w 0x14ae07583408a53 0x199a309c7150dbd 0x199e11a861f8e12 0x15d236fc039018d) (w 0xc340c249cf8726 0x4641378328830b 0xbce01482f28233 0x25c24c6c3df1319)) (q (w 0x9c0aa4971804a 0x566013815882ab 0x56a0abc02702ad 0xa41be415b804e) (w 0xdde014837686fb 0x5721bdc02906f5 0x9404f415d804e 0x276012809c813f))) (q (q (w 0x193a1bcc02906f1 0x75c383464f8052 0x22e00e808a8e0f 0xda206c0650819) (w 0x841b6401b8036 0xdb60188386806f 0x59a0b5c02f02d5 0xbc0b44167805e)) (q (w 0x52e00f814a82d3 0x232101c0630405 0x18c102408d803a 0x81e0318206840b) (w 0x1bd2052c02d0149 0xa844db43878542 0xf4e2a583d28deb 0x22059c2610165)))) (q (q (q (w 0x185c02340098bf6 0x185630a80468bf7 0x172023c61b008d 0x189402e46178c46) (w 0x1e6314807880bb 0x4c230dc6390261 0x18ec09846238c7a 0x8ae330822a8263)) (q (w 0x1082312c6af0841 0x1bf42d044218d62 0x18e637d85a08c53 0x1aea2d0c6ff0b41) (w 0x1a3c03c463b8d8a 0x18f638c86b480f3 0x19d230dc7190c35 0x1c5435b46618e2a))) (q (q (w 0x4c638a81308ceb 0x188a347c7150df1 0x1c2431c46238e12 0x194e38886528c73) (w 0x195231fc7130c7d 0x1c4c35246558e26 0x8ae389822a8d4b 0x18aa307c7010c1d)) (q (w 0x1c04318462b8e02 0x190638086408c63 0x1892004c7010011 0x1b9c2fd46258e02) (w 0x185e37386168bf7 0x11a02ec6bd00b9 0xac00d40478d06 0x8c01e401b80be))))) (q (q (q (q (w 0xee011803a807b 0x1c1a01fc023007d 0x1d1c00b4683804e 0x1ac639b80168d5f) (w 0x5a35ac72d002d 0x1ca400b46b78e96 0x1af639880168d77 0x5a362c73f002d)) (q (w 0x1d6c00b46e78e9e 0x1bee3ab80168df3 0x5a37ec733002d 0x1d4c00b46ff8e86) (w 0x1c1e0a288988e03 0x924342c685064d 0x88c17c826502c6 0x5560eb81548e13))) (q (q (w 0x76e28881db0a35 0x25b2388c3c506bd 0x227a389c21d04da 0x4d40aa4715828e) (w 0x1c6602880d482ab 0x10da1fbc2cf07ed 0x1aba3a3c0250052 0x2b4129489f88fa)) (q (w 0x1eac228881c92db 0x113c229879e93af 0x25cc3f749d793ae 0x207a4b9c7c5107a) (w 0xc042e649d988a2 0x14b4291883e93b7 0x277e25984c093bb 0x27863f8890f0fb9)))) (q (q (q (w 0x26444f1c5230981 0x279e4ef884293cb 0x279c4f4c5231085 0x17344ed88de93cf) (w 0xbec18087de91bf 0x278646f89e093d7 0x20ba4f6c0af087d 0x12e449d49ef88fa)) (q (w 0x27c64ea85109277 0x27ce0df89d50a25 0x4e24fac17b09b9 0x6424fbc1f303ee) (w 0x1eda4fcc27d006a 0x148c3f449fb889e 0x27fe1ad847493fb 0x280613582690f29))) (q (q (w 0x28043d8827d0f31 0x102420386589403 0x280e0df8900880f 0x922502c47d1065) (w 0xb243894a078446 0x1ebc13187b08e27 0x9a413a87c69413 0x282e2d68a099412)) (q (w 0x1f2a506c71d11b6 0x1eba507c7b504ea 0x283e507827904e2 0x231e17d88c70e25) (w 0x1c6a508c4b10d1d 0x1882509c9db0d1e 0x80438446318c62 0x119603884648e13)))))))) (q (q (q (q (q (q (q (w 0x196250ac62b0c29 0x15444514a178606 0xc0412548a38972 0x23431586349433) (w 0x36c0358101019a 0x8dc15881190652 0x406351861081b7 0x58c49d4a1b877a)) (q (w 0xb340a18234943b 0x287e0558252859b 0x58442d4a21850e 0x288e20e868e90b7) (w 0x642512c0ab0879 0x1dbc32c4a27840e 0x2ac3504a298f16 0x28b650785ac9457))) (q (q (w 0x131442c83d910e9 0xbec13c88d8945f 0x28c620f800891b3 0x28ce24a80a10879) (w 0x28d620c841b0be5 0x8e42cd84270989 0xb3610e82cc884f 0x212251bc4451041)) (q (w 0x157426b4a39888a 0x36a51dc38b09c2 0x187c10e82fb0592 0x181c38d86610e3a) (w 0x51c26340db8e46 0x51c48a898a947b 0x12c45178964922b 0x28944eb4a2f828e)))) (q (q (q (w 0x29060da8512947f 0x22408c88e7046d 0x101e20385749487 0x18c612586310149) (w 0x622522c0c908e1 0x12cc4204a4782d6 0x17c03181909493 0x204417c87ee9497)) (q (w 0x290e1648a42949b 0x293e055831104a5 0x28cc2e64a51853e 0x28ce336871b0496) (w 0x106e20c841b0bed 0x13722fbc4b70bf1 0x138447545f98716 0x2956223879694a7))) (q (q (w 0x295e3ea85470fad 0x25d252cc4b30fa9 0x187c38a4a5b890a 0x140628081aa94bb) (w 0x198a52fc2751229 0x19ce16681c90ce6 0x1734530ca5d0e39 0x19a4460818894c7)) (q (w 0x50c16681cf02d6 0x185c2fd800711fe 0x18d431b86470c4a 0xc041818077019a) (w 0xc00384208287 0x17ec32b81ab0c4b 0x50c15981c90a7e 0x87425285c90a52))))) (q (q (q (q (w 0xb3c2de89d30606 0x1c7433b8975090e 0x18d629b88748287 0x17ec03586370199) (w 0xb3610e82cd046e 0x81c0018147148d 0x18dc47f854f019a 0x17ec322865d10b2)) (q (w 0x19a4460853710ea 0xc0418182cf059a 0x1c52334c5c905f6 0x195c0d5812f117e) (w 0x19a415981c90a7e 0x50c25285c90a52 0x274c1818457043a 0x25d424382cf0b7a))) (q (q (w 0x1d520a1c71d0cee 0x24543ba4669922a 0x50e16786690286 0x1e42334c01b144d) (w 0x50a33bc2cf122a 0x12ba0a1c67714ba 0x2ac061467787ea 0x291e2d1876a917f)) (q (w 0x29963f18a250f41 0xb3c2de89d30c69 0x16da31ac975090e 0x208c4138a6789be) (w 0x2162534c8ff0a9e 0x29a231ac3030c6a 0x29a63f188050512 0x29a227fc4ff0355)))) (q (q (q (w 0x291c2e486350b46 0x129446e830105f6 0x50c52e871d12ea 0x18d42d187868c6b) (w 0x125451246358286 0x1eac17b8a1e91bb 0x20ea52ec3010fda 0x287c3f64a698aa2)) (q (w 0x9d412d8a5c94d7 0x297652d863504e6 0x1f8c4028a510f41 0x9cc17d830114db) (w 0x296c52e85a30c6a 0x1ed451087948c6b 0x1ec417d82f708a6 0x168c3e147b18602))) (q (q (w 0x18d43dc87b114bb 0x297c414463594b6 0x28540464a6f859e 0x196410e8672942b) (w 0xb3c4ba85bd090e 0x274c339c4990936 0x1e1c3a08a610b9a 0x1d043394a618ed6)) (q (w 0xb32538c76b0f0e 0x25d41588107090e 0x187c33786610496 0x29c42e6871d0e36) (w 0x1d0422b821d059e 0x9cc53641078f0e 0x29bc530825f04da 0x29862528974859b)))))) (q (q (q (q (q (w 0x23743d54a6394c6 0x29b62d188dd8fda 0x51c11d806b0119 0x1d543c886150c56) (w 0x121c0e485a314df 0xb3c4ba89d30b7a 0x198415882af043a 0x173438e871b0c3e)) (q (w 0x97c13a827314da 0x87416782cd14c6 0x262c0e98658859b 0x6aa536c70511ca) (w 0x121c29f86571266 0x25d415781c5024e 0x1c6c30f86611316 0x274c53085cd0e3a))) (q (q (w 0x1cac3bd821d059e 0x9dc527879494c3 0x29c612d8a0f1412 0xb343dc8a6114ba) (w 0x2452166ca5b0c6a 0x168c4154635859e 0x29762d18848922b 0xb3441587c50c6a)) (q (w 0x9d452e4a6194b6 0xb343e2882b14c2 0x11f44ba42cd94b6 0x298652d882114bb) (w 0x168c52e86351065 0x1ee2539c2cd14c2 0x29743dd4a758b46 0x29ce1668a7314ef)))) (q (q (q (w 0x222253cca0512e9 0x168c5304889890a 0x9d452e883314f7 0xb3453b8a73059a) (w 0x241c27587d6859b 0xa7c22187cd0b6e 0x121446187cb0f2e 0x29ce22287d9088e)) (q (w 0x16b253bc3dd0821 0x1f4c435c16310d6 0xc0422787cd10ba 0x28943e38a090446) (w 0x29f63cb87af092a 0x17343e382f71441 0x230c3e58a7d13b6 0x16f253ec7970fb2))) (q (q (w 0x2a061688a7f8a6e 0xbdc17d8a210f95 0x12944ed85cd0f8e 0x282a53ec79714fa) (w 0x114c53e4a83944a 0x29f616687d90fb6 0x114c5048a250f2d 0x2822542c4950b5a)) (q (w 0x16b43e5825b149e 0x1f6454287af11b2 0x2a16229879691b3 0x29f438e88db11b2) (w 0x236616687db0fb2 0x1c1a50cc2231431 0x168c46c47078a6e 0xb361668a730f9e))))) (q (q (q (q (w 0xaba46cc5a30f9d 0x29ce16885bd0392 0x96c5048a4f0f2d 0x1ee253ec5ad08a6) (w 0x8745214a87888a 0x2a2622287e29487 0x20ca545c3db10e9 0x126c5174a8d888a)) (q (w 0x5e41284a8f8932 0x2a4e51287a49523 0xbc54ac1470319 0x19ac1254a978056) (w 0x2a6616481188cd7 0x194c0d54a9b85f6 0x108c0a18a62953b 0x16f42438a6c8287))) (q (q (w 0x16b44e982cf12ea 0x1ec42e688cb0936 0x18d43af872b0ef6 0x9d4538463591aa) (w 0x29e231ac6350f63 0x20a20a1c7c30286 0x50e0a18a6394b6 0x1734535c2f714d5)) (q (w 0x9cc46e87ab04b6 0x18d43e1814304be 0x29c6315808c94db 0x9cc3d5825b14d5) (w 0x18d43e1814304be 0x29cc53782b094d7 0x25d44e9848714d6 0x1c7438d861f0cc2)))) (q (q (q (w 0x108c167821d14da 0x18d43e1814304e6 0xdda0a1c63514c6 0x50a31ac359073a) (w 0x35423a4a638b46 0x29b617d85cc94d7 0xdb2537c4471009 0x1394475469b8d36)) (q (w 0x29e6079811e94e7 0x23fa521c26f1485 0xe0e2ab838311a6 0x16f4469c4851365) (w 0x1e1a4d9c2cf12ea 0x17a44d94a9f888e 0x24ae139892a9543 0xbec5508a5b1009))) (q (q (w 0x1d043b586729543 0x19ce1398a9f13a6 0x201433980db0b99 0x19ce52d827314ba) (w 0x41c54fc49514c9 0x9b406d89d30b9a 0x19cc52e88051042 0x2a844d985e914b6)) (q (w 0x36e0a182cd14c6 0x36c5318a5b0f71 0x41e30f823681b7 0x20f2097c12f09fd) (w 0x113c40f41438962 0x10241ec857489ff 0x1026222882a87b3 0x12ba339c2cf14bd))))))) (q (q (q (q (q (q (w 0x24524d9c1130d86 0x19cc4248975090a 0xdda52fc0db0f8a 0x1332531c35b07be) (w 0x1f1a550c4bd02c2 0x2a8e17b83011442 0x252c22080ad0d79 0x1106270838b1246)) (q (w 0x2a12491c1d30b79 0x1f62542c7d91546 0x1c7446d8a7d94fa 0x7ea551ca850b9a) (w 0x5e410883110376 0x10f41c480ad0d7a 0x1f4c2a887d50876 0x1f4a220c5430882))) (q (q (w 0x2824503816310ba 0x22c42e584410f8e 0x1ebc53e870310d2 0x113c3e644418fb2) (w 0x2a8c24a844114fb 0x1f642f685eb150a 0x110652f87db059a 0x241a542c17f09b1)) (q (w 0x168c3e78aa3890a 0x14b44a08898954b 0x14cc2de494191e2 0x1852554c2d1154f) (w 0x2a943eb4aab8d2a 0x2ab652f8441154b 0x1224557c2d30b7d 0x121c29885ba9563)))) (q (q (q (w 0x18745548ab10c22 0x236624288d89567 0x12b41944ab59186 0x17a455a87ca956f) (w 0xb3452f8441155a 0x9d4136880e859b 0x292e0a38a4a8883 0x297e03280630af9)) (q (w 0x2532314c6cd0c51 0x2ad643b8aad91fa 0x25f44a4c1471291 0x12042418a169573) (w 0x49c0e281aa9577 0x2af610b8594838b 0x172255fc41708bd 0x157426c4ac1893a))) (q (q (w 0x21c625c88709587 0x2162562c0390761 0x21d4563c3ff0222 0x1a661bf86989593) (w 0x25f44c089cf0981 0x1a642e4871d0e3e 0x273e2a584b10a5a 0x190c101885f0295)) (q (w 0x3a443a853f0cba 0x15dc0e8812507ae 0x25042dd85bd14be 0x226426088f911e2) (w 0x1c7c4be89591302 0x152c258852d0e3a 0x23c61a5836c8c87 0x14b42ba84a70b75))))) (q (q (q (q (w 0x25062a586430b92 0xda564c0311591 0x1a6c1eb86930852 0x25f426085bb0696) (w 0x273c1ff89410de2 0x190c2e484b10a5a 0x129c2ba469b8a96 0x132c48389590de2)) (q (w 0x152c32185c90d36 0x1a3a321c52d0962 0x29fa34dc4b7043e 0xf8402a494185ba) (w 0x273e238847701fa 0x13f424e83d11435 0x1a3c22f846306ae 0x18a426043578cea))) (q (q (w 0x18a61e7803689fb 0x8d218cc3190579 0x187c2618a1b8b3a 0x23843774a7f92fa) (w 0x9b40a38a7e9597 0x4ac0d44a7f85ae 0x1c261658708959b 0x934124810d07a5)) (q (w 0xb5c44e8869099a 0x25944c781630d8e 0xb12086c21b0962 0x11d20ecc2bf03b2) (w 0x111c3a143d381a2 0xdac1b2886c959f 0x13420983b486d7 0x1d2a436c0290046)))) (q (q (q (w 0x8c45f474b89ca 0x12dc2f94ad1804a 0x114c37d4ad3896a 0x2b5e10c81a495ab) (w 0x16b256cc44d0d75 0x2b6e0a385ff8bfe 0x2b5e011802715ad 0x23d256ec1bd0a25)) (q (w 0x172c2e486b71592 0x6400585430aba 0x2b26393800f001a 0x2b7e0b9831104ad) (w 0x5d4570c20d03f5 0x2b9625086ae95c7 0x2b9e2a784990b91 0x22f230cc3030c31))) (q (q (w 0x66a45ec5450972 0x15dc2d681fd04b6 0x22f437887030e5a 0x8c01386390c12) (w 0x227a574c51f0972 0x34005847908de 0xb8c15e4aeb801e 0x88c10d86b10e62)) (q (w 0x2bb6007800d0016 0x1cfc0fe83930af1 0x132c0d084f10336 0x1cb437886d5053a) (w 0x22f431c868f09fa 0x147c25c8023004e 0x2bb418786b08727 0x3c006800b0446)))))) (q (q (q (q (q (w 0x1cfe575890689fb 0x58c13488c50b59 0x16a423c8746917b 0x1cb40cd8291120e) (w 0x1adc0118027117a 0x3c006800b0e02 0x105c572472d8b56 0x2316007800d0016)) (q (w 0x1bfc2d1872d0df5 0x1c042a1873f118a 0x1cb6007800b001a 0x1ccc57483930ead) (w 0x2c00686b70e02 0x1cb427e8543001e 0x2c00686b70972 0x15b402683c90e9e))) (q (q (w 0x15bc0f681f7001e 0xe4e399856703e6 0x1bea27ec4450e85 0x1d1c37f472d888a) (w 0x2c39fc479090a 0xb823a3c00f001a 0x13f233cc5fb0cf2 0x227a3a7c7310b4e)) (q (w 0x1c04483847908e2 0x176418785e71096 0x12c024804d0bc2 0xe4c006800b001e) (w 0x3c44f89069097 0xeea44fc00b001a 0x128444f48c5869a 0xe4c2ed85e70e02)))) (q (q (q (w 0x2c006800f1096 0x13f437d4393862a 0x3400585a50b4e 0x1cfc4ba44fd801e) (w 0x1af4005800f001a 0x3c006800b09fa 0x10dc37f44fd8e6e 0x3400584790856)) (q (w 0x10ae0148025001e 0xafa39bc29b15ad 0x173422f82f70192 0x241c380473f892e) (w 0x212e007800d0016 0x1b1439484ef0e6d 0x34005844f08a6 0x2a9a39bc84b001e))) (q (q (w 0x21403c484b85ba 0x1a6c25a85f30146 0x86c39280190d1e 0x28e3a3873680f3) (w 0x1c14472842b0471 0x98c0a3821b0b5a 0xafc23584368857 0x92c35782f70a22)) (q (w 0x234037806906ae 0xa401284450dfe 0x1474163823910d2 0x2c29186e71592) (w 0x241c3a9800f001a 0x1c0c458870b1102 0x16ec29a86150c56 0x239411a82df0e4e))))) (q (q (q (q (w 0x1c144a080190436 0x32a1abc2630b5a 0x18cc215835700d6 0x8d416f8239054e) (w 0x86c2d6870511ca 0x16ea1abc263028e 0x14d451e842b87ae 0x92c08785cc8e6f)) (q (w 0x81c4fc410f860a 0x1314296834f006e 0x32c03c859b15b6 0x43c1ab8089010a) (w 0x185432e86330d2a 0xb7c39b88750c22 0x21a44a08239046a 0x238447288c11162))) (q (q (w 0x1c1438587030e1e 0xc8439380190b5a 0x51c131821b054e 0x2262aa861c80f3) (w 0x2c05180790d69 0xe4c3ad800f001a 0x1d0a03cc4fd0e66 0x9042d3829315b2)) (q (w 0x9c03c873105c6 0x94007800d0016 0x13ac2db402789fa 0x190c3a540798bd2) (w 0x2c03c870110da 0x28e14f800f001a 0x1b1405184470d75 0x3c005800d0886)))) (q (q (q (w 0x9c3ab83930eb6 0x28c2d186fe8147 0x2c00780270eae 0x168c5674027801a) (w 0xd5e242892c8147 0x3400580a315a9 0xb5c19340a3801e 0x6f418d82c48727)) (q (w 0x1aee0de851a89fb 0x1962362c1ef0a25 0x74c1ed80e3020a 0x8d419485cd1196) (w 0x1a2438e885f125a 0x64336866f11ca 0x6616b87270e4a 0xbdc17c89c50d61))) (q (q (w 0x1ccc007800d0016 0x1d0a358c0270e76 0x9c39d85a306ae 0x1c9433586fa8e4b) (w 0x3400580bf0142 0x9740128023001e 0x28c39487330436 0xbd435880270e76)) (q (w 0x12408f822d0096 0xffc265404b804e 0x1ac60de82c48cd7 0x940268491086d) (w 0x24b2014c0490052 0x1cec014874308f6 0x3c00684a10d5e 0xa6013804b0016))))))))) (q (q (q (q (q (q (q (q (w 0x2fc05080190495 0x86c12e80250046 0x12408f80a30e52 0x1ccc014875b05fa) (w 0x2fa00cc0270e76 0x1240128023023e 0x8d40e583268047 0x643a7402585aa)) (q (w 0x9c2d28756804f 0x16fa00cc0190e62 0x2ac477402788fe 0x1772024c2870053) (w 0x1732025c5e10b06 0x62026c103020a 0x57c46840a395a2 0xb562a885ca820b))) (q (q (w 0xd0419e858f0bd5 0x1abe0fb86c48923 0x1c96164821d131d 0x16f2393c4e311d9) (w 0x176a16cc53705b2 0x15ac56e47318ad2 0x2ac14380228e67 0x1bec22987290146)) (q (w 0x3c006800b0b46 0x3400586ff0032 0xa3c0514023801e 0x8c00c84470e52) (w 0x3400580230e5a 0x87c11c400b801e 0x2c00b400d8282 0xa1418589a8801f)))) (q (q (q (w 0x6616b85c2802f 0x352011c4450dfd 0x12144df40a381de 0x16ec4e9834f090e) (w 0x97c08647298d1e 0x1cb6005887c821b 0x275202ac00b00a9 0x2c480473b8016)) (q (w 0x1d1e00589f08e87 0x27ca3a5c00b1405 0x2c4e7474f8016 0x1d4e2a287d48017) (w 0x1d5e10d825d0491 0x21da3adc5431231 0x131a436c5ad1106 0x2162010c021003e))) (q (q (w 0x16fa43bc8cb009a 0xc542ed487d894a 0xd9e29a8366913f 0x28c2476c4e3138d) (w 0xb4c3084901883a 0x24662dd85bf0a62 0x273e18d856d0bc1 0x14340f0887b0e85)) (q (w 0xba4175805490f7 0x27560df851885d7 0x27c612a81f504a5 0x1f744008a1d0ff5) (w 0x280e28f850293e7 0x8e250ec2190b21 0x1302518c4c50b3a 0x102c1b485751596))))) (q (q (q (q (w 0x2a9e242897a8aeb 0x1032564c0d308e9 0x14d42dd46ab8d56 0x2b4629184c2959f) (w 0x131256ac0d30585 0xf1423748839106 0x2b6616585bc95af 0x93a572c51d0a21)) (q (w 0x122c2df424f84ce 0x21d2575c2db15d3 0x8da576c4830902 0x38c1944aef8436) (w 0x2bce27488ea95e3 0x235e17e826711ad 0x243a57ac35d071d 0x4cc0ad4af7892e))) (q (q (w 0x133257cc1a50346 0xbf42588163066e 0x2bee13c85ac866f 0x173257ec47d125d) (w 0x2c0624d8aff85fe 0x2492581c1cd0409 0x4942614b058626 0x86c1264b07896e)) (q (w 0x2c2e1bd83b49613 0x176a586c01506f5 0x8141964b0f861e 0x436296810c840b) (w 0x247a588c16f04a1 0x6fc289491f8d9a 0x241c284ca9627 0x2c5616785bc870b)))) (q (q (q (w 0x95258bc49911fd 0x25a258cc0ab0506 0xc04503496984ba 0x2c761fb88269637) (w 0x2ba58fc5a30fea 0x7240974b2180fe 0x7261a68628825f 0x13721a6c28515bd)) (q (w 0xc456346298ad2 0x23b62b288ec958f 0x1c924a1c4b91285 0x12cc501472584da) (w 0x28a63a48a289407 0x216a56dc27515b5 0x171406d485b805e 0x2b7e076805481b7))) (q (q (w 0x36a4f2c4fb13c9 0xe40d140db845a 0x2c9601c81a49647 0x2c9e28e851113b9) (w 0xec41d983e506f5 0x2cae2b685da9653 0x6dc596c0f905e9 0x2cc60de8742965f)) (q (w 0x48407980390185 0xfac24940f3823e 0xbcc23b846f01e2 0x2cce1ee84128243) (w 0x11bc07883e70925 0xaf259acb3308ee 0x273c4ee4b378372 0x241c49b88269673)))))) (q (q (q (q (q (w 0x11e406a8b390b46 0x11dc237807f01e2 0xc745484b39887a 0xe7c1d183f09677) (w 0x3c59d80ae873f 0x168c44485ba967b 0x1f5c3a987d2967f 0x2d0622387a88ea7)) (q (w 0x13025a1c4470f49 0x2ce459f4b458962 0x17840f8851a967f 0x29bc3ce4b478ada) (w 0x2d1e5a389dc94df 0x17845a4c1f10a25 0xf1c1f1856d1697 0xf3621d835d079a))) (q (q (w 0xf361e68b47167d 0x177459fc1f90bb1 0x2d3603f80d4968f 0xf8417a8471057a) (w 0x7cc1e4805100a6 0x14b43fe4b4f8ada 0x16942e98b4e96a3 0xf3459c835d0bca)) (q (w 0x174e21d843d168e 0xf845a7c04f0925 0x440ce847102b6 0x169459e803b1642) (w 0x2d1c2d885af0b46 0x2cf621d835d087a 0x14c0f08b4b0791 0xe4007813902ba)))) (q (q (q (w 0x7c40f58b3d0152 0x174c2f081f5063a 0x2ce457a835d076a 0x16bc1e68121166a) (w 0x169421d843d168e 0x3c406a43cd8b46 0x2ce623b846f0ba7 0x43259ec1470f65)) (q (w 0x1fe43c087dd0eca 0x24e25a5c7fd0f66 0x12841e6493984ba 0xf3642e83cc96a7) (w 0x1f1a5aac3e10791 0x278a5abc7c90446 0xff449449e38966 0x22c431e85c908ba))) (q (q (w 0x2d6e2a8833696b3 0x34c02a887b001d 0x2d761e283c301a2 0x24ba5afc1f509b1) (w 0x168c3e78b61890a 0xedc4474b638b4a 0x23662d288d896cb 0x2d9e21d837f1285)) (q (w 0x1412445c5671115 0x23642dd4b69834e 0x2a962d28aa491b3 0x16945b18b490fa9) (w 0x2dac28e88d896d7 0x2a9655285e30bb6 0x67203ac0750195 0xb3427685910b62))))) (q (q (q (q (w 0x7bc0f381bd0f92 0x1a0c29687d7154a 0x1f5446c851d0a26 0x1f5a46cc5a516c6) (w 0x2a963e987db0c86 0x2dae2b5856d0ac2 0x23625b6c2cd0f91 0x16945b187d516d6)) (q (w 0x2d8e38d886291b3 0x1f425b5c1e70b21 0x11e423e80c908e2 0xb2c33088c30562) (w 0x2dbc336897896df 0x1f1c3e4884d0446 0x23643ec831d0636 0x2a724bcc7cb05ee))) (q (q (w 0x37c29086110256 0x281c15882af07b6 0x88c4618ad91552 0x21a438286610596) (w 0xc544bc40df8e06 0x25e616589328257 0xc6c3e483150f96 0x144c28e8ad8953b)) (q (w 0xc6c3e48a9d0faa 0x175c18a87cb03e2 0x9ac3e3412b8256 0x2dbe07980c4953b) (w 0x9ac3e583110f8d 0x1f4a5b8c79704f6 0x2dd626c8b738c86 0x2dde46c8a7d0fb1)))) (q (q (q (w 0x2dd45bb84e916e5 0x13bc5914b738fae 0x2dd62a887d49647 0x28245b98b2314f9) (w 0x23643ec812b0fb6 0x2dce0f581f904b6 0x7d45b980ab04a9 0x23643ec8b7104b6)) (q (w 0x2dc646c87d90b5a 0x121c5b9c49b0cb1 0x232c2e680e903a2 0x147444c85bd0b76) (w 0x1f4c16a87d50a26 0x7e40fa81f10bf2 0xbdc3be872f0ec2 0x1c14470812b0fb6))) (q (q (w 0x2dde5b887031162 0x2dca5bcc0d10585 0x130c1b380e903a2 0x12cc4998523125e) (w 0x21d416887c896e7 0x1f4442c847116ba 0x1d8424b849b090e 0x3a424a877d0e5e)) (q (w 0x14742de85bb08f2 0x7c42a185130a36 0x23842e58b730faa 0x1d84397877d0e0a) (w 0x22c417b88cb0b9a 0x4ac3ed8b710e06 0x7925b8cb770f9a 0x15bc2f04b778276))))))) (q (q (q (q (q (q (w 0x2df6056825896f7 0xf1a450c4e91141 0x17a436b43c786ba 0x157c3a346d7853a) (w 0x14640f9851096ff 0x2e0e24684749703 0x2d324e2c31b1389 0x7e426c4b8581e2)) (q (w 0x78c0f08240970f 0x99c06f85ac9713 0x211c17e880c81bf 0x2e361458a1e9717) (w 0x2b425c7c1df02b5 0x123402a4ad18966 0xa2c4ab4b91891e 0x2e4e068805492af))) (q (q (w 0xaf415f8b95836e 0x2e660ea8678972f 0x24a62e588cb1251 0x1525cdc30b04a1) (w 0x37a5cec2e705ca 0x2bb448c40df85f2 0x232c24f861d10b2 0x1c0c4588aa90b9a)) (q (w 0x2aec30e891895db 0x2b02181c3031552 0x22c457683030a9e 0x180449d43038e06) (w 0x22cc38a46018aa2 0x9ec13587de9167 0x1e7413387989233 0x38c54549199232)))) (q (q (q (w 0x217c49681cf10ee 0x1a2438e83930652 0xf0c02a41cf85ae 0xe4e238846f01a2) (w 0xbb617782ed00a9 0xbbe2c7858703c9 0x12ba43bc17704a9 0x55c12048e991d2)) (q (w 0x1762554c0971517 0x11e45224abb8be2 0x26a2522c8c30562 0x2da415e4ac18502) (w 0x2da61e28b8095db 0xafa320c6410c29 0xe3426e4b9f8616 0x2df42b78ba1801e))) (q (q (w 0x2e961c6800e9747 0x66a5d3c3c50a21 0x5cc12b4ba9841a 0x5cc12c4bab8516) (w 0x2ebe16789ca975b 0x95e055828704ad 0x176a5d8c31d16f5 0x2df25d9c56f063a)) (q (w 0x10e44fa4b7d82fe 0x17440bf82591746 0x2e8e5d88bb30baa 0x17825d8c1530481) (w 0xf741af4bb38ad2 0xebe1b783af176b 0x4725dbc98d08e9 0x2ee619f8343050e))))) (q (q (q (q (w 0x22be4d788af0b59 0x6360a3826d0319 0x14e439d82eb16f1 0xf0c3a34bbb8a26) (w 0x2efe1f5835e977b 0x2f0606880f90585 0x1f5c3ea884d10d9 0x20125e1c7d90f8e)) (q (w 0x217c5e2c5bb090a 0x21ae10d886a978f 0x1fac3f489a30fcd 0x2ad44134bc98fc2) (w 0x131a5e5c82b104a 0x23f42604bcd93ba 0x25f42634bcf8b9a 0x12cc56d4bd18e3a))) (q (q (w 0x20e4300883e97a7 0x58c3004bd5908e 0x27a456d87da97af 0x16525ecc8490f8a) (w 0x25f42624bdb8bda 0x29a6534884097bb 0x2792441c8830b59 0x210441d82d511fa)) (q (w 0x2f862918ada97bf 0x2f7c50789911105 0x16525f1c99117b2 0x2102198c3330662) (w 0x51c3df433393c6 0x2f9626289e50faa 0xe7421d4be79322 0x209425c882297d3)))) (q (q (q (w 0x1f5c52187a897d7 0x13325f6c7fd101a 0x8744854bef8972 0x2fce4ee84c097e3) (w 0x3525fac2cd0ffd 0x190c3fe40ed81da 0x2fe640087f917ef 0x2f843fd4bfb859a)) (q (w 0x29aa5fec0db0f66 0x16b44244bff8022 0x1b34458870b0b9a 0x2bec4244c018d8e) (w 0x1c2c2e687c51022 0x131436386cd1162 0x2122601c991092a 0x17342044bdf97be))) (q (q (w 0x131436388b1180b 0x26445ef8c07892a 0x20ac5b088429813 0x23ee47d85cc9817) (w 0xdec179805117fd 0x7e45a44bff802a 0xb3450587fe9693 0x1f1457d8810981b)) (q (w 0x1b1c44e8870981f 0x211c3f789e702c6 0x22763e2883d1086 0xbdc4ea88791805) (w 0x1fbc133886c90f3 0x300e4218811108e 0x96c0cd813b180d 0x173438e88db0b5a)))))) (q (q (q (q (q (w 0x2f7c43c84ef1806 0x27544c8849505ee 0x300e601884890f3 0x21e2603c9190b59) (w 0xc6c18681b903ea 0x2fca43cc31703d6 0x2fce2e6871d12fa 0x125444ec991113a)) (q (w 0x21e427884eb1823 0x7e418d831713ea 0x27541d4839d08de 0xbdc1b082f306f2) (w 0x4e243ccbff002a 0x304e0fa8bff8372 0x263460ac4a108dd 0x57260ccb49182f))) (q (q (w 0x2eda60dc4e30b4e 0x441bb805101aa 0xe744fa4c1d802a 0x1eb260fc1f9183a) (w 0x264447d8c2188a6 0x98c43648fb97be 0x308e42188470fde 0x65c36f849511f5)) (q (w 0x3ac02785a702ba 0xd845db80d501da 0x2ce460f8c1905ee 0x4e409d8011131a) (w 0x21e40fa81f1183a 0x23ee5a488790b46 0x21042e688fd15a1 0x2c9c5e84b399092)))) (q (q (q (w 0x306c09d8c030b9a 0xbdc1b0837700a6 0xc5c18681f9002a 0xc6c4c6846f092a) (w 0x2c9e47d88791826 0x169c2e68a0d1671 0x2c9c27084e91806 0xbdc1b08c130276)) (q (w 0x26342378495062e 0x23ec43c831b061a 0xddc1f28bda941b 0x1545bb8be2964f) (w 0x2c9c1b0837509de 0x1540a681e4964f 0x2c9c44e84f306ea 0xbdc1b08a0d0b4e))) (q (q (w 0x7ac0f881f9002a 0x34418b831b061a 0xadc4c6846f092a 0xade47d8879176e) (w 0x86c12f82d7131d 0x1f1441e881113d2 0x204247dc7db0fde 0x28363ed884710c2)) (q (w 0xada593c9dd179e 0xade5a488790b46 0x21e61ce835906f1 0xdf259cc3e50b29) (w 0x1c625bbc3a707ca 0x1c661bc837d0026 0x2f3e40c84491049 0x66c09d8c090875))))) (q (q (q (q (w 0x190c42242818502 0x2f6e223879a97a3 0x16f25f1c2cd0fea 0x2fcc6054c0993ba) (w 0x3b40634bf39322 0x306e2ea85ec9833 0x306603f8c191641 0xc441988335087e)) (q (w 0x21e42ca84eb1836 0xea40f581f916ee 0xa042d443318e32 0xbdc1b084dd09ea) (w 0x11d438c83a910f2 0x2fea140c31f05e6 0x13942788c1b8b4a 0x7d40fc8281183b))) (q (q (w 0x11bc250871903d6 0x2f7a140c2f308ea 0x3b260fc4dd088a 0x308c3ed40ed80fa) (w 0x307c5e54c239092 0x7e443c82f706c2 0x227260fc49503ea 0xc4460f84e509e2)) (q (w 0xd8419884a10502 0x1c64237849505ee 0x211a140c2f308ea 0x1fd2198c82b1546) (w 0x16b4199489d888a 0x279c2e6871d11b6 0x16bc2f643339802 0x13745f94c018b2a)))) (q (q (q (w 0x21e41b08c01092a 0x28e44154c0196ee 0x214e42688529473 0x214c3f6825d101d) (w 0x7ac600846e90a7 0x7e40fa830d0636 0xa0614082f305ee 0x3a438c16310e1)) (q (w 0x307e23a8c0181a6 0x11ba612c15903c9 0xf942084c27931a 0x21b43fe43a7874e) (w 0x2c52614c7fb0ffe 0x2f0c4298c2913ba 0x16542d183610b4e 0xe9c0f5831d062a))) (q (q (w 0xa0461385d70baa 0x1f242918bd28baf 0xb343fd87ff0f66 0x16542d185ec97a7) (w 0x175c0fc81eb074e 0xa2c4eb4c2b8502 0xe7421c84f904aa 0x12cc3fd4c2d89ba)) (q (w 0x16942738b27059a 0x2c9e24a8361185a 0x10fc616c0ad001d 0x13ca617c39d06e2) (w 0x30ac5938c2f0b46 0xc7c0fc81f5184e 0x175c14082b705ee 0x2f4a593c311063f)))))))) (q (q (q (q (q (q (q (w 0x2c525e9c4e30b4e 0x98c3ee87e90a46 0x2f7c19985a716e2 0xbdc1b08bd31857) (w 0xe9c2ca85e9092a 0x2c9c0fc81eb184e 0x2c9e18f85d70502 0x2f4e3f782630fb5)) (q (w 0x1f625bacb750fa5 0x1ffc4208845175e 0x30c62d382cc975f 0xb34619cb3d0f91) (w 0x207c2278848986b 0x30241198b70986f 0x25f42d38bcd0666 0xbdc61b85cd0e3a))) (q (q (w 0x2f342fc8c2a979b 0x7d40fc82f706c2 0x309c2d184950622 0xa042eb831f164e) (w 0x17b42ca84f2863f 0x13741d385a30baf 0x7ac007835906e2 0x34c18d81f903ea)) (q (w 0xa0418f82b7176e 0x2022140c31f061a 0x1ff215bc80b05aa 0xac218fc7fb0a42) (w 0xac63ff87d9043a 0x1f6a239cb4d08e5 0x27cc3d94a5794ae 0x2a9c42349f38ff2)))) (q (q (q (w 0x16b2593c8431056 0x14425e6c84917a6 0x2f4441d4c2b83f2 0x2d241404bd19092) (w 0x30e613385ac8503 0x4c2e984a108ed 0x174e2e984769877 0xa0461ec64f0026)) (q (w 0x27742dd4c3f85e6 0x17b41888a009883 0x96c2778595018e 0x16ec5ef833313ba) (w 0x137424980fb01ee 0x7e424a847905ee 0x3102621c1eb03ea 0x30fc23c8c4309d6))) (q (q (w 0x21e417983611876 0xdf41d4864f16ee 0x211261dc28107d6 0x10c461d4c3f920e) (w 0xbcc61e4c3b8502 0xb3c16587ca987b 0xa042188c3c9883 0x30f42338c2a987b)) (q (w 0x3a615cc3b0502 0x25ec3ea4c3b8272 0x16ea61ec9750fae 0x137218fcc3d063e) (w 0x1eb261ec1f503f2 0x2002622c82b088e 0x11443d04c47859a 0x4c1e285d29893))))) (q (q (q (q (w 0x1ffc4ba87d88ba7 0x313632782809897 0x3132627c4a10875 0x2cfa626c2810862) (w 0x21ac3f44b3f8942 0xdda435c8370f7e 0x25dc4234c5189de 0xd845a48c4292ef)) (q (w 0xa041f5837d0752 0x31341ac8b770636 0xa02621c1211856 0x792621cc430862) (w 0xdea629c1f103d6 0x304262ac3eb0862 0x1540688477062e 0x139418d8b4f05ee))) (q (q (w 0xd841be84eb09e2 0xd6c621828107d6 0x10c46158c4d1692 0x154441f42818502) (w 0x151c41b4c119072 0x2682608cc110a96 0x3052615c5bf125e 0x3056531837707d6)) (q (w 0x2104621c4451049 0x315e1ce8c4e989b 0x8442ca4c15982a 0x1fb41808bde98b3) (w 0xbec4054c5b8ffe 0xbec5ef4c5d8ff6 0x11ba5efc7ff101e 0x317e531837707d6)))) (q (q (q (w 0x31863f489fd13bd 0x317a4f1c9e30ff5 0x24bc4214c6397d2 0x318418089e298cb) (w 0x318622787f293c7 0x1732633c2cd0ffe 0x1c0c47088b113c6 0x214c3e34c698e0a)) (q (w 0x111c414484d909a 0x279462e4c6b8f56 0x31a450085ac98db 0x30844244a0198b6) (w 0x169c2044a019402 0x31c64248bd918df 0x10fa639c5a718cd 0x31cc2718c75871e))) (q (q (w 0xde40288b83169a 0x10fa5c1ca6306ee 0x31ce23a8051169a 0x193c63bc37b05e6) (w 0x31ee2d38bd898f3 0x17245ba827f18d9 0x1c1438188e11162 0x31b612d83330b5a)) (q (w 0x25b463eca91001d 0x26445fe8c6c98ff 0x2f7c13f82cc98db 0x31ec63f8c6d0ffe) (w 0x264424a836118f2 0x1f412d80c298db 0x31a406a8b4d0b5a 0x31c4028847518b6)))))) (q (q (q (q (q (w 0x2644327837b05e6 0x1f61b084951402 0x31c463485a71819 0x13bc4c88c6d00fa) (w 0x2e0c1d4839d09c2 0x125460a828106c2 0x23844f1407d98c6 0x278e19985ad0e0a)) (q (w 0x148c4ed88fd13bd 0x23f63ff88410fda 0x317438288e113c9 0x283a5c1c3330b5a) (w 0x30365c1825b0482 0x2d5a62ec3010fc5 0x179c2ed49939326 0x31a6076847496af))) (q (q (w 0x238a453c8a70b59 0x6ec2894c6d941e 0x1fe413a88a698e3 0x1ffc3d98c330f92) (w 0x169c27088a7859a 0xf0c1798a6318a2 0x305403e83610a22 0x1f7203ec07d0ac2)) (q (w 0x278a60ac7f105fa 0x21e46274c7b84b6 0x246410683449903 0x2f0a48cc25b023a) (w 0x83419f4bc390a6 0x2024321880c9907 0x321e32187ea990b 0x27d25c1cb8317bd)))) (q (q (q (w 0x13c007815d13ee 0x169c3508b4d00fe 0xe7427a8c77176e 0x305a63bc07d09f2) (w 0x21e46394c8998aa 0x21e662a837b05e6 0x7ec4f1820d1785 0x2df426a84d311fa)) (q (w 0x440e08495087e 0x1440298b4d01aa 0xd841bb84f3186e 0x96c5c18a0c8383) (w 0x134e24a8c7f124a 0x308c62d8c7b1831 0x3ac007816d09a6 0x125421f8b4d00fe))) (q (q (w 0x7041d4839d09d2 0x315443c85a7176e 0x31dc1b08c8918c6 0x70603e828118aa) (w 0x247a1d4c2f31701 0x1f245a884c704ea 0xb345fa87b31866 0x17443628628898f)) (q (w 0x169c26344d38e62 0x131c2698bb2898f 0x13e427a839d0752 0x70403e828106c2) (w 0x298c2b585108753 0x315c27944c789d2 0xea4263807d09a7 0x6c428944d58382))))) (q (q (q (q (w 0x1f5a362c56d0c53 0x247e3fe887992ea 0x2fc061829b023d 0x2df60a68138817f) (w 0xea42638be909e5 0x25da60cc07d0382 0x22c42e481438286 0x25de382870311c2)) (q (w 0x46c4bb884d0b59 0x65c63f80af0dbe 0x3c63889f70a86 0x10d424a828106c2) (w 0x2f4421f8c790b4e 0x13cc1ce8c1909aa 0x1f40e083a9098e 0x1fe44ed87e6832f))) (q (q (w 0x1fac4ed87fc886b 0x50c21ac4350a96 0x1c0c4bb88e11162 0x3d41a24c238e0a) (w 0x301c12d820d067e 0x2b40548c230b5a 0x12541408361032e 0x13542f58bd1087e)) (q (w 0x131c279839d1832 0x65e03e81c10752 0x3c61780a91231 0x7dc4bb8b7d0b5a) (w 0x1540d885130a86 0xa041b0843f032e 0xdd45e885eb092a 0xe7460c84d518f2)))) (q (q (q (w 0x7041d484c709e6 0x9dc3cc407d80fa 0x7bc26e419784c6 0xe7617c88048383) (w 0x1fb203dc07b001d 0xe743f143a98446 0x131e320814a873b 0xcfc1a1829b1379)) (q (w 0x1906067800e89ab 0x1904362c6c500a9 0x5e60bc82589233 0x1fc2295c0ef0a55) (w 0x6ac159497785ae 0x306608480cc980f 0x308e28981f71875 0x37e40880df0fdd))) (q (q (w 0x66624881990685 0x1fc2617c4350b91 0xbec4044c3b85fa 0x12143fa4c558ff2) (w 0x2936526880098b7 0x1f5a631c07f001d 0x211a639c7fd01b6 0x1e4c3ac880101be)) (q (w 0x111441140df9092 0x1fcc17d880298ef 0x1ff4461880c98f3 0x16fc2dd89a10a42) (w 0x31044bb87c89343 0x1f2449687f092ef 0x267263dc5bf1882 0x1214411499d82c6))))))) (q (q (q (q (q (q (w 0x1c96296872498ff 0x21c640c88710f6d 0x32025a5cb4b0f91 0xde2640c07d0b46) (w 0x11cc21e4c898b46 0x204438487ee88e7 0x200441e88470f8a 0x322e4c68c688e13)) (q (w 0x13945fd85a500f9 0x1f41bc84eb09e2 0x1c944084c819902 0x1f2392c7c50fb6) (w 0xcda03ecc810b46 0x2d6c3f14c818a96 0x208c3dc8805104a 0x8e01186fa96b7))) (q (q (w 0x2ffc4fb81e90b29 0xb1c4998c4c991b 0x8c4ea81b9057a 0x1f414082f31592) (w 0x313624288248047 0x8e32785a50045 0x8a327c5231015 0x6fc16240238b4e)) (q (w 0x324616b89ca991f 0x209a649c6130a09 0xbf43f34c95890a 0x2e2c3f54c979012) (w 0x64e0c981fa9717 0x1c043738ab50df1 0x2ad60bd8bfe8e03 0xd8461384950e01)))) (q (q (q (w 0x32661638c088e03 0x305c38081b9057a 0x1f41408bb701a6 0x51c13a88828e03) (w 0x1af437386b50966 0x2ad2441c3610df6 0x220c1bb805302ba 0x298c01184e31592)) (q (w 0x1ccc03e870109c2 0xbf4405437780fa 0xf7c5c948838fd2 0x307a5c9c46f08e2) (w 0x326e03e8bb7931a 0x134a64ec9331081 0x179c62c44d386ee 0x315c27b4c9f8ace))) (q (q (w 0x83c0fd4c5786ee 0x315c2b381b902da 0x326c03e828109a6 0x315e60885c889a7) (w 0x1f64420888d101d 0x1c144708be69943 0xb946508be7945a 0x2e4c27781b3057a)) (q (w 0x8c140836118be 0x1c041bb807d1936 0x1541ba85a89727 0x263423a80d105ca) (w 0x2f9e5f38c9c98bf 0x317e1b082c718be 0xaf409b815517fd 0x326c14084f718be))))) (q (q (q (q (w 0x4de011807d06ee 0x32320aac9331085 0x172438e8bdd0276 0x5b40fd85430b06) (w 0xae417a821902aa 0x26441408361058e 0x34424a83771936 0x1f45c9898d08ea)) (q (w 0xf9402984d30046 0x2cdc380813718a2 0x8e03e8c9b0502 0x308a09bc16d03f5) (w 0xaf40db887f03be 0x1f41408393036e 0x34c27e43778046 0x11d415c851889a7))) (q (q (w 0x1c0423686b08e03 0x2e4e1ef8b96931b 0x8c03e82811702 0x27542368c8e97bb) (w 0x8c4c683769847 0x8e5ee828100fa 0x145460f846d057d 0x11ba1bbc28100fa)) (q (w 0x1f414083771726 0x8c2758c8886ef 0x8c2d182f2931b 0x8e1bb807d0e02) (w 0x1efa179cbd70df9 0x2cdc5db43778db2 0x1bf6011807d0502 0x8c163898d1811)))) (q (q (q (w 0x178c4cc40238dfa 0x7cc59c80548dfb 0x243c3f44701835e 0x1544458898d9016) (w 0xccc4718703192e 0x55464e884d0b5a 0xb1c5ce8be68667 0x2ce60d782bc966f)) (q (w 0x1545c9c3730b51 0x3441408b39176f 0x2e7450f833297af 0x2f3a199c2c706c2) (w 0xccc5e7c3731266 0x238c12d819b007a 0x83c2ca854303ee 0xb1c5c78c9d074e))) (q (q (w 0xa0427b8c3717ae 0x11d45c08495002a 0x792199c02306b6 0x540ac81af0416) (w 0xdbc2778055166e 0x2e0406883610666 0xcce011835b08ea 0xb1c1758bcf1939)) (q (w 0x13dc1078701057a 0xbac59c4b378502 0xccc59b836f00aa 0x11d45c080d10502) (w 0x792199c02306b6 0x1372105c20b0e02 0x2f5e2ca8b3783d2 0x82c5db4bdd8aca)))))) (q (q (q (q (q (w 0x1652105c01502b2 0x159402a81dd074e 0x11d406884e30416 0x776199802306b6) (w 0x14c1f28c5905e9 0x344105856503ba 0x138c011835b08ea 0x79c38041dd8666)) (q (w 0x1ed2380c2bd0417 0x2146428826704d2 0x1c0417583e517b9 0xd64140833303ba) (w 0x8c1ad847501a2 0x1540d782ee83bb 0x5427b815906de 0x6bc0c981e482b3))) (q (q (w 0x160c1408159176e 0x6bc02a41598b1e 0x17b422281848667 0xccc1b7837309ee) (w 0x1b742824333857a 0x279429185510d8e 0xd8419988411076 0xcce15e81a71322)) (q (w 0xccc380cc6f1091 0x7ea0acc28102b2 0x2e4c5ce433382e6 0xdbc5e74b938bda) (w 0xb1c64e8b9305d6 0x203a0acc0d102b2 0xaf25dbc7ed05fa 0x160c1ac82810382)))) (q (q (q (w 0xb8c2f6415982b2 0x11d40ee81591726 0x566011835b1702 0x302402a82c71671) (w 0xa0427981c186de 0xd6c5c0847501a2 0x2e2a0eec1590046 0x2e4e2e6898d129a)) (q (w 0x277a26ac5eb09a9 0x2ab64208845155a 0x2ce25e7cac11419 0x3441b980550502) (w 0x13521b9c9dd0e2e 0x1541b784f9041a 0x135606882811672 0xdcc26a82e30b51))) (q (q (w 0x16a417582bc89ab 0x2f761408055035e 0x2b0460184451559 0x2f741b784f90b52) (w 0x27741b98bcb09aa 0xa041b0815903ba 0x2e0423a80d1092a 0x566250802306b6)) (q (w 0x238c2e68551192d 0x7762d687031162 0xdce40e84431051 0x2104422851f1559) (w 0x7bc0f984dc89ab 0x30dc4f188fc955b 0x86419e825b050a 0x9fc6334ac189ee))))) (q (q (q (q (w 0x278e61b825b13c6 0x9fc4ef88b30fb1 0x21043e188fd0a46 0x138c61b89e30ffe) (w 0x22ce248825b1582 0x229c13f82931401 0x124445984e109de 0xb2c4084491892a)) (q (w 0x21320aac80102aa 0x2e0c12d85a71372 0xd8427b815517be 0xe9c5eb484d892a) (w 0xdf442685ed0aca 0x3ac248805106b2 0x11d400980a301aa 0x8c0ac835b1702))) (q (q (w 0x2f7a1d3c3610502 0x5540ab884d981a 0x12441d384e109de 0x31a424a801506c2) (w 0x354075804f0146 0xd6c5c084750026 0x556140802302b2 0x2cda1d3c5eb0331)) (q (w 0x13d42f5834303da 0x3ac0518359074e 0x37a051c01301aa 0x2ac5e140df979e) (w 0x238c4eb843f0b4e 0x13742a1836109aa 0x13cc27c80df02ea 0x37e24a835906fa)))) (q (q (q (w 0x37c1b889371795 0xd840aa89dd0146 0x1445c084950502 0x11d40ac801301aa) (w 0x28e250802306b6 0x1fea06ac4451381 0x28c23740df8a46 0x2632051c02306b6)) (q (w 0xaf20aac5c90aa2 0x1c6423a415985ea 0x13562d180a2874f 0x172438e897d17c9) (w 0x169410885950a86 0x264424a83610bd2 0x1bf460584ed16ee 0x8c1ad8b8109aa))) (q (q (w 0x56238cc0a309be 0x1c642d785a50416 0xd6c23a80d10502 0x13541be80530046) (w 0x29aa0acc0a309d6 0x4c26a837d00a2 0xd6c0ac80a309d6 0x79c19f41598046)) (q (w 0x28f43df420b857a 0x277c3ea44d593be 0x1c744be84d589aa 0x110c413471993ba) (w 0x326410548a79036 0x28c14085af0b66 0x8c1ad81591702 0x2bc0f782509167)))))))))) (w 0x27417a80c7057a 0x14c2d985a5087e 0x47ec37d007e 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696116740),(5,999919526484476058),(6,1387139475112747028),(7,13020446866),(11,1040437629345521833),(12,59379802447925),(13,145140366901257),(16,23891640325),(17,8707912662465063198914),(18,792374714829109685930913316909),(19,6107603004),(20,869297544769233049),(27,11953868503918762827842),(29,11275534473),(30,13423018121),(31,13423149193),(35,15089778950057228369924),(36,106115422937241),(37,1148550411768807614),(38,210015244001311),(42,13691617436),(46,1824000732051931142),(58,10404224894390134603803),(60,1121528811856863416),(61,106663500767381),(62,8707912661913830965434),(68,117572721930475793989894150),(69,10182836931263069331474),(70,10182981046451145187346),(78,954862087519248530),(79,954862087519273109),(81,9150648038179867418821),(82,1252017190694215698),(89,115757045584086491657052185),(95,6235702142578405310600),(106,14228717689),(109,92367500042293),(111,128655343591482),(118,12483518613),(121,7416455909926107357334),(128,12212086874558538317828),(130,752167665137139768),(131,15532428756830967447572),(134,279805580858421058498073853958),(135,115463853326510728799469599),(140,11806208975238779543577),(144,122060489261253),(149,140200551809076),(151,163834548215851),(152,126034132481866612198375459),(155,8781505959783380099235),(161,13135225826743384260676),(165,10773132750418941878306),(170,115461049714214774791528542),(171,94569275629730),(172,72846488544445522173976773),(173,98967590576290),(174,98967590600869),(179,1324087979945549858),(180,1324114368224616482),(181,1324114369164140578),(188,104465886896278),(190,1071983718196240547),(194,954869236425367636),(198,10920765254751643549704),(201,71939683305589482179600549),(202,7674750865952830988453),(203,819738703185780789),(204,5192925807036782469854696872157344),(224,594281948433908421731267600540),(226,163834346430501),(228,1459212463790161989),(231,8518926489951012281881251255730180),(236,104466155413658),(237,130857655943341),(238,569510453225803295164570779704),(257,1369129474381414440),(258,6491123774564741343056225133461536),(259,1369155863667154988),(261,9445602264933595570360),(277,118779101842672837326028818),(295,93696215424967663082061846),(299,869299193969426585),(320,1062977619862528191),(344,777501304935034428973220593690),(347,115461049885357058189426750),(358,139650057699387),(362,1720444883825385534),(364,532525),(373,112162871140533),(374,112163139592373),(375,77682376290325531360313508),(376,105565801365684),(377,3935238122249606656343818256498729),(385,933445177185323512411352776708),(396,1148521271623344298),(399,1080992565913092188),(407,1157531219791372454),(408,139654084591742),(409,8781505963632073457833),(411,4685968447310448222249),(422,106115154387094),(427,5704785973),(435,195719647043657),(437,1724175665335251888982071854546948),(438,1468216364308684866),(441,136353670561912),(443,115461049606098145554186280),(444,116561655931074),(445,116561924366530),(446,116561924391109),(449,4685936919366223913033),(450,65970200665842499589419577171968573444),(451,9187383865151929393302),(457,8670969634721742938284),(462,7822284278442500808763),(463,71334740848004541286244489),(467,66499000707583074492784826),(468,1116992771199557683),(471,8560212598639050645640),(483,119860459299015),(486,1148554810285080777),(489,990912328102273181),(492,1657386792661917765),(505,127558852591785),(506,210015244394575),(507,7583785013),(515,61146779990770794055694888147313803268),(516,139652204839033),(518,12396716465226540220488),(525,14499523693536048365572),(528,14757800629119163580434),(531,881506398395621404264207106084),(533,7248388165),(538,945858734049547451274579796062),(544,1116998264529788969),(562,104575551794423932041486355),(569,8191345281055143182492),(584,2832532240369114743746100093073029000217231428),(596,13490479254),(611,1541591888941272553707278082113540),(617,1148547112294113427),(618,13135135721761327120452),(638,140203504656538),(639,139651399532665),(640,10994759421918309605410),(650,1058450378654703779),(658,195720251088973),(660,314470321617822834831818539012),(661,9445602264933326889115),(670,16108069098),(671,14942204997467551956996),(678,15503794345),(698,4169459615997574684745),(720,235302065684530),(745,8670969635271498817722),(747,42208019493083578499377967681089568944),(761,14351864145614343290884),(762,1603343596663775305),(763,1769969080590188548),(764,130857387499686),(765,14794631044877875544068),(766,11031558322930829582402),(767,544994935116857380),(768,572015983461122086),(769,19932323896),(770,3514697),(771,3547457),(772,227055728476210),(775,3252489),(776,14315015698961427202052),(777,3416427),(778,14610163604140780027908),(779,1805986333542449158),(780,210015244214303),(781,124825206662251983023669283),(782,1751943138014003206),(783,3449141),(784,1783468335405596678),(785,127243058301481241373081635),(786,1801489334609272867),(787,1842015130561413126),(788,130857723322541),(789,3252501),(792,421963096212570658959723683439454873321478),(793,3186971),(794,128106796474565),(796,231453774987314),(797,3514715),(798,3383643),(799,3219749),(800,986394981894955163),(801,8523751527),(803,3252519),(806,3449129),(807,128655746244672),(808,3547433),(809,3186987),(810,3219755),(812,193141617342540602708081033220),(816,3416379),(818,104466222637223),(819,15532428756830967447588),(820,413832544966538669154628069132443368849432),(821,13208364209366475989071),(823,3449143),(824,3547447),(825,66524413337641),(826,3416411),(827,115465402853033813605998624),(828,1541621604640814286542195166150660),(831,954873633263370324),(833,12080996517),(834,11474167581912007639088),(838,8634076146023561445530),(839,229254751731762),(841,3219781),(842,3252549),(844,778311),(845,229253677752355),(846,3252551),(848,15503794326),(849,3187019),(850,3219787),(853,14462751801482010001480),(855,15839617191),(856,129205368479898),(857,3449173),(858,873790697559441448),(859,1035934577795940454),(861,130857655943355),(862,873797294629208116),(865,3514721),(866,1148547663123808412),(868,14899814595),(869,925787),(870,3481957),(873,210015244632135),(875,136905372475561),(876,1720444883825385566),(878,3383659),(879,7416419872882147139732),(881,3187055),(883,1053948976305422442),(886,9445818464106941358256),(889,884827),(890,1153058407294771353),(891,1612349146650828835),(892,1144020968852832382),(893,1116999371088609400),(894,140204444623035),(895,954869784503271508),(896,139654621208702),(899,195719982325801),(900,628946083992517124700882927742),(904,1058466322244468931),(905,1387144423317872681),(906,1387141124581662761),(907,1548396),(908,14131286953027026878532),(914,628931575037899222398794522683),(915,1085498367583641769),(916,69288200023183945166093726968537284612),(918,1071985916615409820),(920,1153061708111863998),(921,129758144553147),(923,195718237560873),(925,132507057873052),(927,945890769034245210116815806546),(929,1071985916682657962),(931,1085498367852232860),(933,1071985916682657955),(935,8892402629444485013660),(937,8855491124149307170868),(939,11437274093764252966950),(941,127006881472551),(984,810740300024062005),(1061,7583735853),(1062,23204104103575216261318430858642899484951400136772),(1063,864791196093849657),(1064,864791195288543289),(1065,9150449851756030926901),(1066,13289054361),(1067,1071986469458452675),(1068,1765453936896114694),(1069,2089281327771039405301756061679620),(1070,15503966409),(1071,7248289845),(1072,7583834165),(1073,1720444884026351671),(1074,869299194237984922),(1075,2761035),(1076,3383607),(1077,4746653354684885597598337445855285),(1078,544997684500004920),(1079,1062978719374139562),(1080,886435797668234028985031917623),(1081,188186230592470735450714275844),(1082,14499483139698522718212),(1083,1040432681274646678),(1084,1080962874132365371),(1085,71637525696214962395234467),(1086,778300),(1087,999920078253678739),(1088,3481959),(1089,8633941017688607113279),(1090,1067474072664383642),(1091,1630363545428901930),(1092,14631469149),(1093,140204444623070),(1094,7181180981),(1095,199018987479114),(1096,1085496718316355754),(1097,1121523314097201315),(1098,1630365194897940522),(1099,2711877),(1100,195720318345252),(1101,1603335349118509092),(1102,116560715784250),(1103,140754603065537),(1104,127007083274406),(1105,4685954936513512489010),(1106,195719982514212),(1107,131955624050800),(1108,13208364209366475857993),(1109,745532),(1110,3088753),(1111,544996034964029478),(1112,3383679),(1113,584378126699930811104040067259),(1114,4464364296557258113044),(1115,77380144655277889508679840),(1116,869299193969549462),(1117,210015244476478),(1118,4464607518428148195369),(1119,828762947018981512),(1120,3481897),(1121,6174548027),(1122,12175256455500821782597),(1123,4685896368825286697001),(1124,195720653889572),(1125,210015244378174),(1126,21542936632),(1127,3088705),(1128,544992184458739750),(1129,131955623305309),(1130,25703686200),(1131,572023680512041015),(1132,2039860),(1133,3449209),(1134,1116958684661334040),(1135,14094177263506634293307),(1136,3416421),(1137,572023680512278584),(1138,3416373),(1139,2629941),(1140,4685968442364458041376),(1141,130857454854345),(1142,16175128745),(1143,869297544769233046),(1144,1468216364308684869),(1145,196819494158374),(1146,196819964190790),(1147,1612358493171146822),(1148,23891599365),(1149,628944270603787700557963395198),(1150,22747217556370487347396181968049310591733407645842),(1151,1720444883556876367),(1152,14647124667723489001476),(1153,986392784549527699),(1154,11363446581224343371796),(1155,925788),(1156,23892639749),(1157,11584834533905645584410),(1158,193137991266184148705677017094),(1159,1720444882952658999),(1160,2924855),(1161,27918278712),(1162,139654687866964),(1163,15704367109),(1164,631420755329857318444950896795),(1165,828762948092846230),(1166,8560118005452407857288),(1167,1080966177230815324),(1168,132506722296006),(1169,4026900517),(1170,869299193969451174),(1171,132506722295971),(1172,7748194939218750706892166551175174),(1173,93090424327064095132295193),(1174,6174548021),(1175,876636),(1176,11437260579666835972118),(1177,876604),(1178,13208332681418425950249),(1179,884821),(1180,93694149362605961423241238),(1181,1612358492768493606),(1182,1657386792527667248),(1183,1657386792662171721),(1184,434221),(1185,1612358492768493638),(1186,210563725279268),(1187,8634076146574323974338),(1188,1603343596931948585),(1189,1044962120432017571),(1190,1720444884228071518),(1191,1612420071593664610),(1192,13577312605488510672937),(1193,936859236566106183),(1194,1603338096756564009),(1195,824251651280019592),(1196,3449191),(1197,3137895),(1198,4685896365526550503446),(1199,13208364209366475661353),(1200,93090424309049696622772249),(1201,195728975347780),(1202,1603340847884443689),(1203,140754602672239),(1204,11363487116369903132708),(1205,9150666052577101668520),(1206,104465954168979),(1207,1121496923267866760),(1208,116560313409685),(1209,108208232837426736717086790),(1210,6174498869),(1211,105565599989821),(1212,7181180987),(1213,7584178268),(1214,3449189),(1215,1720444884026400827),(1216,3481969),(1217,3023169),(1218,202317723713616),(1219,8634076146023561093267),(1220,13577312604387119996969),(1221,11363464597822077575204),(1223,32644797429120939409686569),(1224,15705358435),(1225,102266796671027),(1226,116561655840826),(1227,140754603065531),(1228,140754603090107),(1229,11437274092115052650534),(1230,11437445232199628939305),(1231,15906513096),(1232,1080992566315794524),(1233,1657386792460804169),(1234,11585127268431583174682),(1235,1040437629546848425),(1236,1040435979876753577),(1237,881511234947454604767563907076),(1238,3187015),(1239,196819964190758),(1240,129205368488123),(1241,1932132757136965712),(1242,116558434082900),(1243,1153058407294894249),(1244,104465954169001),(1245,106115624263849),(1246,10805797016),(1247,1703910595355922394420617379184644),(1249,140203706245310),(1250,140202632249531),(1251,130857454854313),(1252,136905171460265),(1253,7584178236),(1254,210015244181535),(1255,140203504943291),(1256,6174449693),(1257,434205),(1258,1062978718233223331),(1259,16644636824),(1260,139651399532569),(1261,1720444882952609847),(1262,16108044397),(1263,195720318378052),(1264,14094177265709348806750),(1266,195728505659460),(1267,1603421121025130564),(1268,139653681234029),(1269,864791192536604731),(1270,108863866208402),(1271,128657491050589),(1272,12349530262),(1273,886441843551989962457528729658),(1274,130857387475107),(1275,16040362147),(1276,89464975092337560468619289),(1277,109962438058024),(1278,128655075156022),(1279,990912327766794394),(1281,1630365194897940554),(1282,136354072559709),(1283,11437260581316170539046),(1284,819754099503210553),(1285,1693453527530406009),(1286,1144046259633815678),(1287,864790095776915513),(1288,229255087276082),(1289,38387010757986372278476850),(1290,1703910586891928834940339568640004),(1291,21103076649220553042591711637287256068),(1292,11437553315291949621270),(1293,11363640238757300838436),(1294,77380144857966264442167465),(1295,104465954168985),(1296,106115624263833),(1297,1878054926790713394),(1298,14899667097),(1299,6166585413865649138679527527186440),(1300,69516998114954769623924764),(1301,127007083389081),(1302,1693459025088544889),(1303,484579205888021286792400404774112112721924),(1304,107605761446326966176481300),(1305,15348263060567642005554),(1306,14351949740946371952644),(1307,119860995498074),(1308,139654621462654),(1309,132506923622601),(1310,1603340845535633449),(1311,136354341650615),(1312,1071986469458256035),(1313,3136239260595223175193),(1314,777493448134174096905296371762),(1315,16710795271),(1316,136355146301539),(1317,1333096279584350225),(1318,9371810782839703584831),(1319,106115221610649),(1320,136902151168153),(1321,132507124949193),(1322,98966247743540),(1323,9372026982009962094644),(1324,128654940856372),(1325,5704736821),(1326,6107390005),(1327,202317723713553),(1328,119860994990133),(1329,13624737989),(1330,999915671146381336),(1331,1153058409979633848),(1332,9150639029325103300719),(1334,1720444882952659003),(1335,116561118691392),(1336,14647093112288856678418),(1337,136905171460297),(1338,136900472635432),(1339,14027415752),(1340,12886220949),(1341,136903827873845),(1342,109963243364404),(1343,1896074821113389097),(1344,483373),(1345,13872951441514181107833),(1346,130857454854327),(1347,116559507824680),(1348,116560447348790),(1349,56826302738952798155849876),(1350,136354072313941),(1351,484583194079172871314804672874019563814916),(1352,104465954168995),(1353,1035949972367654936),(1354,10920724722354997215240),(1355,1333096279584350215),(1356,11806208975238712434713),(1357,11806488200064876847129),(1358,6715425557287482589209),(1359,954815353442451480),(1360,1612349146650714147),(1361,925781),(1362,1144046262183952436),(1363,7584178261),(1364,465521072037501322492722258073),(1365,11990725945674023698436),(1366,15503769771),(1367,6174498845),(1368,483357),(1369,34155032361917644638568452),(1370,127006143709347),(1371,11806335077677747634232),(1372,1896077572711030825),(1373,9408956502256828268736),(1374,77380144857966262831554733),(1375,12765570287955625025562),(1377,1085496718383702182),(1378,8560194582591139291289),(1379,1765463285496799248),(1380,990912328102273171),(1381,3023205),(1382,1342104577746755623),(1383,753741),(1384,23891632164),(1385,1751954682080706564),(1386,986391685037899923),(1387,1058467972988494019),(1388,7248289851),(1389,544994935116832809),(1390,130857723322555),(1391,112161730027669),(1392,8781519478278843605158),(1393,8781690616715293311145),(1394,130857655943277),(1395,210015244656719),(1396,5704744989),(1397,5704785949),(1398,896326019355865019238262333538),(1399,11363464596172743024660),(1400,96717496956336108619628573),(1401,130857387499689),(1402,126457461932231),(1403,1720444882751332407),(1404,70124486750212318741995656),(1405,206716306726953),(1406,876635),(1407,1720444882952658975),(1408,210015244263455),(1409,1369155863465828392),(1410,1148524020133863590),(1411,195720317820963),(1412,11437233557519181594646),(1413,70125519893996631152410760),(1414,116561924366499),(1415,1153061708312879291),(1416,855785096552456355),(1417,1071986469458370723),(1418,7248240693),(1419,210015244574799),(1420,100617462005913),(1421,11437553315291949621286),(1422,1080980464439091253),(1423,1121528261093523509),(1424,100065961246871),(1425,72845197051658138817970329),(1426,70125113957525223174865049),(1427,1144046262452650110),(1428,8560244123836442230920),(1429,140754603040958),(1430,864795044384964757),(1431,71031476303366914473025685),(1432,130857655845051),(1433,16107839691),(1434,1080985971058180305),(1436,104466222637229),(1437,140200082071715),(1438,837761893560393765),(1439,140754602909887),(1440,131951596798037),(1441,126454038577237),(1442,195720318345284),(1443,17181958366),(1444,15839617215),(1445,72544035516921255206125626),(1446,102265051635863),(1447,121510263619757),(1448,131953878474810),(1449,1148554810285146331),(1450,128657693171906),(1451,1148550412104114366),(1452,4605276765550311644441555680910001317462802438),(1453,579425459442470088278474219604),(1454,71637525768281353465708699),(1455,130857454854335),(1456,876629),(1457,1873567271356948535),(1458,199025228628075),(1459,1612410720913023079),(1460,129758144454851),(1461,9445818464107210014891),(1462,1144016572014460980),(1463,60755606814114670934409352),(1464,12819267636),(1465,7220852288012244064901285256675332),(1466,8634112153374935605300),(1467,128107333427397),(1468,986391685037899933),(1469,140203236507838),(1470,779216205366214819),(1471,1148550411902861468),(1472,15839617226),(1474,121508518387863),(1475,127558852534438),(1476,1067454278904684692),(1477,9372026958920352137279),(1478,104465886945433),(1479,103915929772194),(1480,121510733455532),(1481,945862965659067162234245341278),(1482,8670956115124620189851),(1483,8670956115124821655739),(1484,2210970833029067331860461986643972),(1485,869297544769233062),(1486,112163139592379),(1487,869298094726373530),(1488,1071983716048584850),(1489,17114652855),(1490,127006948999314),(1491,1071986469458632899),(1492,7121271967703197057160),(1493,855784545856987286),(1494,104465886945430),(1495,9150666053125850693752),(1496,6936804533563641110676),(1497,1148547113099706558),(1498,941365035351441603),(1499,9150449851752474673215),(1500,77378373754336014643888284),(1501,72846562340426815028764842),(1502,8892402629446632841372),(1503,995408231148339395),(1504,986391134141128853),(1506,116561118330944),(1507,116561118330933),(1508,111230030895670034722897974),(1509,76775645036643200524779588),(1510,13873095594086592053374),(1512,1144050660901961848),(1513,9371765743541136859193),(1514,76775645036653097337471014),(1516,76775940184530792657961058),(1517,102264782626874),(1520,544994385361018921),(1521,9371900854832117121176),(1522,107603032057855374235811908),(1524,128108004450501),(1525,1053968770869780564),(1526,594269254159323561075246014526),(1527,1612349146919657510),(1528,1414164371814653978),(1529,628946084140262228364144181310),(1530,9372062984418702459000),(1531,1080966173673971770),(1532,1144046262184001594),(1533,9372026979811342057640),(1534,70729023392925791181094965),(1535,102815478612131),(1536,986394983572717723),(1538,14094456503175803027518),(1539,6369414459848786694579663816376346),(1541,139653681938558),(1543,13873095563299326509177),(1544,1080992568865448047),(1545,105015911153827),(1546,7084387493899240202298),(1547,1148546562605670597),(1548,10404369016175146000402),(1549,9372067517708499370152),(1550,9372067517708700819642),(1552,139648178307193),(1553,71335294331400890976002211),(1554,584364524697841972512619298978),(1555,1053964373361123525),(1556,74962256307206961366515768),(1557,128655746875484),(1558,106664910143639),(1559,115461271246282647860666462),(1560,139652272291899),(1561,837768498012176421),(1562,1144016572014460965),(1564,206716306726967),(1565,7084387463658375430199),(1566,15503769791),(1567,136355548954716),(1568,105565196361787),(1569,128657088520298),(1570,139652205052030),(1571,1144016572014461054),(1572,116558433779785),(1573,1116994974249844828),(1574,128657088397405),(1575,17114554566),(1577,1062954528037773476),(1578,8486367067297953923135),(1579,14094393464882962882654),(1581,116560715554874),(1582,7822239212209657339963),(1584,109963646017594),(1585,106663500800151),(1586,139653681234012),(1589,136353670168696),(1590,58035080926043300332159070),(1591,139650124464249),(1592,130857723322531),(1593,8855274923878597517424),(1594,126457260556438),(1595,126458065264742),(1596,7379562422875380580415),(1597,105565599989852),(1598,873802793664045202),(1599,126458065109085),(1600,4685981958109330333737),(1601,9445602264933595545769),(1602,1080990367292055616),(1603,1080963974650716214),(1605,8634067138823836876949),(1608,62129588150325),(1609,15385080012813586153514),(1610,131955623329885),(1611,8486367065098930667583),(1612,16108044477),(1614,136355146301500),(1615,1148550411970019521),(1616,1117021363334709368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2468198,get4 s2468198 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2468198 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f24c6c2c70579 0x47c1ac80130382 0x2e2c3218c968383 0x26e21acc33117e6) (w 0x7042738359051a 0x28c14083610b46 0x3440ac84951702 0x22cc011835b08ea)) (q (w 0x30741d341c18942 0x8c1ad80a30b46 0xdf2051c1c102b2 0x128405141598b46) (w 0x8e011835b08de 0xdec23481d91721 0x8c140807d07d6 0x8c2338b8080fb))) (q (q (w 0x1ffc1678c9c8147 0x10c401141c18fb2 0xafc248884c86b3 0x319427084ef02ae) (w 0xa041b084a106fa 0x54234849508f2 0x3ec02780a300fa 0xd6424980fd01ee)) (q (w 0x30fa03ec02307d6 0x1f42508bcb088a 0x8c24a847906c2 0x56203ec3590146) (w 0x1f401183eb09d6 0x3ee2d1807c8147 0xb020acc92f1015 0x58c5ea4359973a)))) (q (q (q (w 0xd6e3e088390fd6 0x3ec01183eb06f9 0x124c07e82be874f 0xe9c27884e51836) (w 0xa0405184a101f6 0x1f4011846907d6 0x28e227881880fb 0x3ee3ea892d1015)) (q (w 0xa063dc81630fc5 0x1f621d3c9eb1499 0x1f62248c80f05ae 0x213641d87c312aa) (w 0xfac03e86350875 0x250c42040238046 0x77c17a407d9076 0x1dc43a681ce8c6b))) (q (q (w 0x1d240e748b38f1a 0x22cc16a878b0ede 0xade15b85cb16ea 0xb0a459cabd00a9) (w 0xada47ec2bf03e2 0x28b438188db1162 0x14c5a742b7941e 0x87c0b0861a92ab)) (q (w 0x196c103413d827a 0xb742df461b8c3a 0x278e2b08b309383 0x2d244d84a019692) (w 0x76400582be94d7 0x2af60d382bc8017 0x2e4407e83e10925 0x21fc0ec82bf08ee))))) (q (q (q (q (w 0xedc2374ac181a6 0x2d3e1c4835e966f 0x6fc09c81f70a25 0x220c43587d49703) (w 0x7ea0eeca0f03ba 0x204a435c5670422 0x2e442384b83890a 0x2ede5db88489787)) (q (w 0x2e7423a850f0585 0x1ecc13487dc9797 0x9d413e8796979f 0xb3c10e82ae97ab) (w 0x1f3c13187e297af 0x1f3413187e097bb 0x1e525f3c44f17bf 0x3a5f9c27904f6))) (q (q (w 0x30260568c038712 0x14141ff85fd0351 0xf5c0e88125111e 0x250c49789330696) (w 0x2b442e385231276 0x27ac4418c9717ca 0x238415b899103ba 0x1c2c44087050c26)) (q (w 0x2d942374125945a 0x20220eec92f08f2 0x8f22fec7d3111a 0x2f9416b8147085a) (w 0x1f543df882501f6 0xa92216c9911016 0xbdc12882590156 0x57c22b8125056e)))) (q (q (q (w 0x1c2c44085fd1276 0x1c1447088e5085a 0x772092ca0f145a 0xa9624a81dd8c26) (w 0x1c142fe855118da 0x20c21b42b7945a 0x11e41b0842d847a 0x3ec5f282d7028e)) (q (w 0xadc40587d50f7e 0x23845078991024a 0x496516870511ca 0x28242a882a511c5) (w 0x2b42152ca0b0e0a 0x1ef43e982b7828e 0x282c38288e1054a 0x14141858abc854b))) (q (q (w 0x24cc2918c33058e 0x238430982cd15a2 0x1b4c4a145fd8aa2 0x17f4369c6d50e36) (w 0xa9615289910aa2 0x17f63de8be10fa5 0x28ba152c991054a 0xa9462149eb8aae)) (q (w 0x1ca61178728854b 0x2312369c5510da5 0x1a5c351804700b2 0x74407481c90d22) (w 0x24bc499888f07ae 0x184c5f28ad111f2 0x115c2a886d311c2 0x17f421189910722)))))) (q (q (q (q (q (w 0x1a6426545fd9322 0x6a34cc8e30d23 0x183c103819108a6 0x1b4e29f86150cbe) (w 0xc841c8857313a6 0x14d429b874d0f1a 0x16b438588c115b6 0xda517c14704ea)) (q (w 0x172c563834b0d26 0x1c2c44088e30996 0xd2e2d687031162 0x17f43ea8a2f0f7d) (w 0x4944c884f7054a 0x142c2938acc824b 0x8ac00283bb0a06 0x24bc1eb834a800b))) (q (q (w 0x23842a8878713ca 0x12115c5ad0e0a 0x24ca002c6a50caa 0x106c34780050552) (w 0x1e02002c613005e 0x25fc29182c715da 0x1840318783065a 0x8b422b800510b2)) (q (w 0x1617b8613005e 0xab442d8351110d 0x1a0434783070452 0xbc563805d0836) (w 0xffc309816102c6 0x9fc12842a58222 0xc84152877f0553 0x57c2a88525000a)))) (q (q (q (w 0x238447c816102c6 0xb5408882f707fe 0xffc1a9836c800b 0x142d3822a854b) (w 0x181c2a888af11c6 0x22044a187050e1e 0x16b438188b10e16 0x8ae252892e800b)) (q (w 0x1c740c3897d15a1 0x8ac2a885c90c02 0x164c88391000a 0x15440ee86d516cd) (w 0x4044624187892a 0xf5c0e880e907f2 0x2b444f28933111e 0x184c38e897d125e))) (q (q (w 0x250c080c5c90e36 0x61c2e4871d12b2 0x1544002872b0ef6 0x1609284f708ae) (w 0x2220c3c3fb1189 0x1a9c0c3888f0936 0xf5c07480470c22 0x2794497893303a2)) (q (w 0x1e2c470861315a2 0x1f9a0c3c7490ede 0x16b4134827d1526 0x61c382422b892a) (w 0x208a0c3c4570456 0x279449784290b4e 0x287c3d242ad91c2 0x9a413e82f70fce))))) (q (q (q (q (w 0x1c6c2d685cd04b6 0x1ef40c382ad0e0a 0x133a002c125000a 0x586003816106da) (w 0x10342448117095d 0x258c011411790ea 0x121c567418786c2 0x142d38c42855b)) (q (w 0xb7c5744005824a 0xb561e183f0824b 0xd2e3be82751495 0xfe6018802f099d) (w 0x238429a842b1689 0xb6c57885be87f7 0x130220dc70f0c0e 0xbac5cb442987b6))) (q (q (w 0x122416d85be8857 0x126c42c88750a07 0xfe447c850b8932 0xfec38588810962) (w 0x149638288e10e0e 0x14942fec4450f0d 0x2b4638800e8a4b 0x195621d843d0712)) (q (w 0x1e840c78a250501 0x196c10384530036 0x126424d861d0c16 0x230424a8391088a) (w 0x1c2c44084b107f2 0x17f438288e10e0e 0x1e72292c5730a4a 0x182e24a87df144a)))) (q (q (q (w 0x9a413e8445153d 0x149627b85250cb7 0x2a1c292865b0b59 0x6dc289452598ee) (w 0x216e43786fe8cb7 0xbb44328b950579 0x22ce39d88b2910f 0x258e2ca81e70a2d)) (q (w 0x216430e86a9022d 0xfec47f85cd05fe 0x23e41fc85fd05b2 0x238444088b10d86) (w 0x1c1438587030e1a 0x13dc1c8857315f6 0x2aba517c4b10a4a 0x1445de448b8916))) (q (q (w 0x2a7e354840c9527 0x1e82557cab1142d 0xc1422987e31442 0x221c3e789d313d6) (w 0x173455787f505ee 0x238438387031162 0x155c2d6870507f6 0x2a4c3b5874111c6)) (q (w 0x1732443c8e30a86 0x1c1c55888ff142e 0x1c0c47083fb1162 0x293c3d049eb8e0a) (w 0x96c134827d0fc6 0x142228805110e 0x2a1c2fe8a2f0a4a 0xf0c20783f08a4b))))))) (q (q (q (q (q (q (w 0x221e23582c28bfb 0x145a292c52518ed 0x221e5c881b7110e 0x1af232dc65b1721) (w 0x21fc1c98a41039e 0x150c2d3865b15ae 0x1429284950b96 0x196c2e386908cb7)) (q (w 0x1c1447088f911b6 0x1c2c44084b107f2 0xbdc5cb469184f2 0xd2c19582eb0d7b) (w 0x14348806100c6 0x1c3c303870b1182 0x18c195469184f2 0x73c3e4487f80c2))) (q (q (w 0x236c43f85a7059a 0x238447c870f0c0e 0x1c2c44083f90e0a 0x1a62517c2790962) (w 0x9e43488a2f0b8e 0x1c2c44084b10a4a 0x1a66229879c8d23 0x21d44e985a70f95)) (q (w 0xfec24c849b10b2 0x149434887830e0e 0xfe438288e111f2 0x1a4638588810962) (w 0x3092443cb9d110d 0xe4c10b81b71482 0x2e7424a85a7110e 0x150c35e85ca910f)))) (q (q (q (w 0x1e6a35ecb9d110e 0x114c3bc4a2f88a6 0x1c1c4e98a8e9527 0x169c166834b0f92) (w 0x1c1447088f91182 0x12c4385888107f2 0x1429286910d7a 0x172c17b833e8d23)) (q (w 0x221c2a185830b0a 0x169c5b64585973a 0x9d413e860b0b0a 0x2bec2d6825b04d2) (w 0x161600285250d22 0x169c5058a2517a9 0x161438e88db0b5a 0x142a2c2c525092a))) (q (q (w 0x1c141fd860b85b2 0x1af62d38a2c8d23 0x1d7c39587b50d22 0x91c3044a8f8ef6) (w 0x172c2658307054a 0xa9c4438543135e 0x22c419084b10722 0x91c61887b2848f)) (q (w 0x17431086810d3a 0x1d7c38587031102 0x2a3c24d84990ef6 0x1e542d38a82848f) (w 0x12542c2824708a6 0x91e27b80050a4a 0xa9644c85a71869 0x16b412d83470d79))))) (q (q (q (q (w 0x3bc15286cd0e16 0x2e445e180eb0726 0x14ec2c385890e76 0x149424a82470a3a) (w 0x12341f84247800a 0x14e41e1840f06ea 0x1cdc17587d2854b 0x196c17b850b172e)) (q (w 0x236c3a4876f0f16 0x9e438188b111c2 0x8ac382880905b2 0x149415282470f7a) (w 0x21f2115c4f7000a 0x202411587f90596 0x1429282a5048e 0x1584443422b89ee))) (q (q (w 0x30c43fc4375854a 0xa94123822b06ea 0x8ae27b80050a4a 0x2f0c56f8be9086d) (w 0x1254115853b1722 0x13dc0028525054a 0x16fc0db898c8457 0x45a123c4791722)) (q (w 0x1aa447083fb0e0e 0x173417f88590c3a 0x197c3078668822f 0x1cdc4a086d286eb) (w 0x45c3e5814713a6 0x1b0c47c834b07f2 0x238446088811162 0x1c2c381870d0aae)))) (q (q (q (w 0x28b45078c6d0e0a 0x45e25883910b4e 0xb642c2c9d30cb1 0x73c1fd858985fe) (w 0x1ebc38288db0aae 0x169c5168a0f18da 0x1cac3af877b0f6a 0x27ac5174117822e)) (q (w 0x19a65ce8b968cb7 0xdd430a46a9854a 0x196c4e980b10a7e 0x23e446083fb0e0e) (w 0x12c41fc870511c2 0x1f2413a870b1102 0x173417b86a91866 0x1c0c46088b10696))) (q (q (w 0x45c19083910e16 0x1f221a5c2cd0ae6 0x9d45ea83758092 0xb341a585ad1416) (w 0x149411581170b4e 0xd2e2b984f7000a 0x196e2e682f70d51 0x236c505830b172d)) (q (w 0x1ecc5ce865b0e3a 0x45c1a585a7059a 0x1429282a50456 0x1e921a5c57309ee) (w 0xb5c21646a988a6 0x196c17b8809048e 0x1c0c47288b10b9a 0x51c13a85ad0e0a)))))) (q (q (q (q (q (w 0x169c16687d30ff2 0x1494011834b0f7a 0x91e11584f7000a 0x1eca1a5c0d11795) (w 0x45a216c7c915b6 0x1474258842d0696 0x13dc2d382cd1722 0x217c1a58808822f)) (q (w 0xb3408b87d30ff2 0x14ec39d8b910b4e 0x15cc11582470a3a 0x13dc0028525054a) (w 0x45e1e28b4e800b 0x24da115cb910725 0x230c3ff42478a6a 0x1d54123860a885b))) (q (q (w 0x149641487910eea 0x21642068115095d 0xcdc18b87ec822b 0x21d435681150aae) (w 0x1c843618aeb008e 0x1dd43aa82f70b9a 0x258a08ac4850f22 0xf0c20785610bda)) (q (w 0x15cc12381150856 0x1f0c40782d90722 0xcde24288c2822b 0x203c29281150ffe) (w 0xc344d841159052 0x2ac443a442b85c6 0x182e29b89368a4b 0x126424d852510b1)))) (q (q (q (w 0x1e443ba87550a4b 0x182c21587ff048e 0x20ec41484f7022a 0x9fc4b646ad800a) (w 0x17344ed82f70fda 0x111c045842e8d7b 0x5840048a3506ca 0x2a841c2408b8962)) (q (w 0x1a7c316808b0aae 0x11c2fd86150c22 0x1c7435989591562 0x31c437d80670d7a) (w 0x1d541c881170ac2 0x121411687910eea 0x1ab430584b1048e 0x20a408a842b0ffe))) (q (q (w 0x8c41d87c309ee 0x73a045c5a7000a 0x1fb45db89690c3e 0x203c3c887750eaa) (w 0x14541e18b9c822b 0x34c358416193aa 0xe1608b86fb06cb 0x1952215c08b0b51)) (q (w 0x124408a442f8ac2 0x14541c241158fb2 0x97c08a8b9d061a 0xb343ff842f0fda) (w 0x1f6401187c3092a 0x2e9c37d4115854a 0x28043ff43858e96 0x10ac08a880f118e))))) (q (q (q (q (w 0x22c3e187d9028e 0x1fb2217c4f7000a 0x18e410d8b970616 0x11c34b8037069e) (w 0x213438389d30e6e 0x2e7432d871d12fa 0x12c43c887550722 0x45415284231076)) (q (w 0x1f0c3ec81470856 0x10bc27b80050116 0x22e002808b17ea 0x10ec36a837f00f9) (w 0x20ec420855103ba 0x256c03e4115892a 0x1e443aa81010b92 0x40641d88410aa2))) (q (q (w 0x22c08ac457022a 0x40c257408b800a 0x147449b88288207 0xd2c42f880e8857) (w 0x10ac5c885a70fb2 0x147429d873b0a72 0x1408a80050116 0x24dc2d38828822b)) (q (w 0x1ffc045851d059a 0x792002c005022a 0xba410a81b702a6 0x45627780d48117) (w 0x8ac06a434b800a 0x142778a010a76 0x230c401442b892a 0xf140ed442f8fe6)))) (q (q (q (w 0x5340da81e483b7 0x16b451f8be6829b 0x1d943c08584836b 0x18a20f2c7350f92) (w 0x253c3a345158ac2 0x31c2305c3c506be 0x250430846298ac2 0xf0c56f84368cab)) (q (w 0xd2c5c88bc308de 0x145628a8023092a 0x126c243894103c9 0x6620f2c7c90932) (w 0x79458a8c4116e2 0x3ac2d385bd0b76 0x13bc06a8bc301de 0x14742158495000a))) (q (q (w 0x145439d853b0b0e 0x126424d858481d7 0x1dbc5b9881681df 0x842a885550f16) (w 0x238424a852303ba 0x1f544a080ee8333 0x1d3441b83fb0b4e 0x1c140cc878d0ee2)) (q (w 0x169c0da40ef89de 0x3bc002849509de 0x3ae1a580eb000a 0x6dc56a814d0df5) (w 0x22e29d808a81df 0x1427780eb06e5 0x28020f2c5a7029b 0x10ae24a822b0a76)))))))) (q (q (q (q (q (q (q (w 0x1d5462584870a49 0x70c3ff87910eea 0x18a428e8b148a2b 0xf0c02a80cf0df6) (w 0x2e445e18ad708de 0x1f6421587ff0a2a 0x3ac24a814d03ca 0x5365b08840819f)) (q (w 0x1b84308897d06cd 0x2b34499850505be 0x17430e86570a46 0x24ec2e583ff0222) (w 0x66436a871b00fa 0x1e443ba8755054e 0x20ec2a884b1103a 0x1f640e088411282))) (q (q (w 0x33c0a688290b4e 0x1f600284ef01d6 0xdca067ca81155d 0x3ae00284ef0696) (w 0x2e5c3a18b9d165d 0x287c4eb4111886e 0x1f84401814d850a 0xbdc30e830505fe)) (q (w 0x18443b488ff0b9a 0x200a0ccc73d0f0a 0x9c45ef80ab11de 0x1f342d689d704b6) (w 0x25044e981988383 0x1c1438183fb1162 0x1f42d387cd0382 0x14277881701d6)))) (q (q (q (w 0x31e40a687e08333 0x1fcc2e689db05ee 0x2ac1a688028383 0x16b44eb827117be) (w 0x1f340e0871d11b6 0x1427781990b4e 0x1cea0ccc0eb00fa 0x7060118a6307a6)) (q (w 0x11d20ccc44f0331 0xf1430580d1091e 0x226409d8c1283cb 0xc160df85130a3a) (w 0xf4a1a5c5810c51 0x14ec39d83c51722 0xdce3a583850df6 0x2b242d383c30221))) (q (q (w 0x34c0ec8b910382 0x17342a182f706e6 0x1f400284ef0b92 0x3ba088c19901d6) (w 0x16fc29d8215058e 0x217a077c4791722 0x175c3ec81c18a3a 0xc3410785a7101e)) (q (w 0x1bec56483c30822 0x79407784ef060a 0x1c744ac897d030e 0x664088883b0962) (w 0x3be2b0800501d6 0xd9437d834b06e5 0x25f40c381e501de 0x12c4088871d12b2))))) (q (q (q (q (w 0x3be07581991076 0x4464708367019d 0xbdc407814d0fd9 0x13bc2e68a6d13b6) (w 0x108400381aa829b 0x2fc45eb863900ee 0x169c3ec41ab843a 0x17ec32b81ab042b)) (q (w 0xd9c5408ab10a7e 0x1c6c4be86610222 0x13ec22b814d0e3a 0x1dd43aa80eb0846) (w 0x20ec25883830f22 0x14277881d00fa 0x160cc80ef0ffe 0x402071c0e30409))) (q (q (w 0x115c03e80050332 0x2c444b6800e800b 0xa440a9819a80fb 0x2394213868e81d7) (w 0x7c415f40ef91c2 0x1652080cb7901a2 0x6f456a411183ce 0x20aa0a6c6290df2)) (q (w 0x5441774199890a 0x1451c41ab8366 0xc1627784fe8367 0xd2e4968479086d) (w 0xb5c0a3823d0106 0x61c20485a70fb6 0x9e438288e111ca 0x12c44248811181e)))) (q (q (q (w 0xdce00287c5107a 0x8c44081e50299 0x16b428e8b9d0e16 0x2f6413a8adb054a) (w 0xdcc0d985a70fb6 0x1f1441e84b11092 0xb320a6c4f7000a 0x140a688010e02)) (q (w 0x6ce037808c829b 0x1442483050299 0x5363218826800b 0x5320f2c1df14d5) (w 0x2f44182cc77088a 0xe445f4373800a 0x23fc2c4409b8136 0x1a441fd88b1039e))) (q (q (w 0x16b4382870311b6 0x20342d387d704e2 0x190c3c787510ee6 0x16ec243850a870b) (w 0x1dbc3c5852d05b2 0xbfc51443d38e92 0x2b9c2e684870912 0x1c0c45882d90b76)) (q (w 0x26c3e944278a5a 0x96c13887e70f4a 0x109c2d68c3908a6 0xe1441c880907a6) (w 0x2f4427984f506e6 0x98c498409b800a 0x1d2c1b2800e86e7 0xf4e0b68ba8870b)))))) (q (q (q (q (q (w 0x1ea2182c5a70609 0x190c354442788a6 0xfec4a085848857 0x1fac13185ad0e0a) (w 0x125424c849b144a 0x14563b987510f1e 0x45c17b83850ff9 0x173447f8a170a86)) (q (w 0x25044e985c918ae 0x23841fd88b1030e 0x1d443c787050e06 0x61e41c84b10ee6) (w 0x1fac1c2c0ab0699 0x14540c385ad04c6 0x61e3eb84271072 0x121c24489411451))) (q (q (w 0x1f4c24c849b120e 0xbdc64145158c86 0x22c42de85cd058e 0xe143f345818e06) (w 0x1f4c2c085ad04c6 0x145414d86430a5a 0x26c2f58305030e 0x1427a84f317a2)) (q (w 0x13d418281870856 0x1404d8bd109e6 0x61e6378bd08137 0x1f6a182c09b000a) (w 0x14b4408830510be 0xc1604d8005108e 0x1d0a215c7290b79 0x2f4c2a1824905ee)))) (q (q (q (w 0x57c0b784cd0fde 0x10aa0b7c1bf0272 0x23840a188c90292 0x1d643c983910e0a) (w 0x13cc0c387db0a5a 0x14423883d0962 0xe145e641438136 0x13d418281870286)) (q (w 0x26c610809b000a 0x287a002c00517a2 0x280a04dcb1903ea 0x11144024143966e) (w 0xc160db8ad4830f 0x2dfa266c4451369 0x3a28ac4930786 0x3c427e45818152))) (q (q (w 0x1446187f50a2a 0x3c6222880508f2 0x22dc120862902ad 0x7c42ef45158bce) (w 0x179c289851108ce 0x3c6002855f01e2 0x6dc182844510b5 0x17f402a82eb1482)) (q (w 0x8c002855f09ee 0xf0c288430581e2 0xc12233c55f00aa 0x22e00284670116) (w 0x1404580d109f9 0x29c30586fe8117 0x26743f1828313e2 0x1c2c381888110d2))))) (q (q (q (q (w 0x1fd43dc84b115f6 0x29042228823100a 0x157c27b85fd00aa 0x22c0788023000a) (w 0x1284238408b822a 0x22e04584cc814f 0x3c43148641014d 0x22e045800516d2)) (q (w 0x157c45983a1189d 0x13dc2fe80050bce 0x29e045802301e2 0xa4c04b811b0a29) (w 0xbb405384cd009e 0x8c07884f70bfa 0x22e08a80050116 0x10ba053c4a10bb1))) (q (q (w 0xc5443540f19706 0x22c2c380a6822b 0x22e2d380050abe 0x134c5b48629001d) (w 0x12844e74305800a 0x10be23c8c7a8743 0x2462045c08b060a 0x6c417743058c52)) (q (w 0x15404a843685df 0x11c416a8304812b 0x8c002808b15ae 0x6c40c9408b8b1a) (w 0x3c04a858f05de 0x14250808a812b 0x22e002855f014e 0x227a0c9c3150bbd)))) (q (q (q (w 0x142af808b0bce 0x6c662085bc8117 0x29a177c74b001d 0x1404585870abe) (w 0x28b427781b48117 0xc1623c8c2a836b 0x2fc43fd888d0fe1 0x32402582f70256)) (q (w 0xbdc025412b88e2 0x1984182812a88cf 0x1404581b50e0a 0x2d84402412b8b4e) (w 0x316c626852315b2 0x22c09581b59856 0x12a045c0050942 0x14095c4a1167e))) (q (q (w 0x1418d89c2860b 0x10ea045c5830116 0x4aa269c46f15ea 0x1c52045c0050116) (w 0x179c09544f784ea 0x227a045c0050116 0x119c158412b8ace 0xac623885a70192)) (q (w 0xb542d382f10129 0x2562c685870046 0x2543e187130429 0x2da415885d50c52) (w 0x239433088c308f2 0x157c3ff880f0596 0x28449c40958b0e 0x1eac512843d0fda))))))) (q (q (q (q (q (q (w 0x1a1c3368a99043a 0x1ffc4e182f7042a 0x254002855f0116 0x22c4078841000a) (w 0x25618280050942 0x22c3ff8979101d 0x159c2ed4095812a 0x1ffc19b880e842b)) (q (w 0x22e04580951052 0x179c10a8005062a 0x6aa045c0050116 0xc6c045409585d2) (w 0x1284002804b000a 0x159c0c9404b800a 0x64e483891e8117 0x254a0d5c0ed086d))) (q (q (w 0x15b44e142158072 0x2d442dd42b1862a 0xba6109833c85ab 0x1402582b10be1) (w 0xbc618a85e08563 0x12182c1ab08e1 0x12c19bc5f105e2 0x2d341c4868c88cf)) (q (w 0x123c246843d189e 0x8c2798005060a 0xac602582b10a7a 0xc1641c8c7f120d) (w 0x119e002856d08cd 0x256426582150999 0x32540a18c4c842b 0x85437085bb08f2)))) (q (q (q (w 0x31dc2a189dd166a 0xac427984f5066e 0x119c29e80231322 0xb2c40641438096) (w 0x16ec2df8b510a5a 0x140a18b46842b 0xac663889188287 0x261c23b83e108e1)) (q (w 0xf5c214407f80fe 0x10a62238798866f 0xc742f044678fc6 0x13f618a880e89e7) (w 0x13f228ac4790b75 0x1ffc00285e115b2 0x50c02588450a5a 0x210428f8ad889fb))) (q (q (w 0x3b41204585901e 0x272c09d8291058e 0x1b844be88c9175e 0x11c423783b7111e) (w 0x21042a28c3f08f2 0x15b400240ed908a 0x16143ff429189fa 0x50c0258291108a)) (q (w 0x13f414880ec89fb 0x50c41d804b09ea 0x11bc5c2847681db 0xa4612f87d88287) (w 0x13f640c8551103d 0x50a2a8cb750fb5 0x1fd22c2c43b15ea 0x161421e458998ba))))) (q (q (q (q (w 0x163616689948b0b 0x165607684eb0b09 0x20aa2ebc443103d 0x3b22efc81f0886) (w 0x2fdc40045fd8b4a 0x2c9c49b814c8c17 0x30442a288428c83 0x17f42ca8bfa8cb7)) (q (w 0x1a461f785408d1b 0x190234bc4f10b09 0x31cc423464193ba 0x182c32187248d3f) (w 0x110c40d46a98d3e 0x190c551882a8d5b 0x3b434b868c8d67 0x1ff464a88788d1b))) (q (q (w 0x3c2da8b3a8d2f 0x2b421d8389168e 0x1a340768585087a 0x1a5c29681b0815b) (w 0x13c45a385e51696 0x3b434680ad0b0a 0x3b42d185fd0b2a 0x3b63428756815b)) (q (w 0x1a7a2cac2cd0ff1 0x1f743f885951902 0x2fb22dac2cd0f66 0x209a2fec8271716) (w 0x25443e5468597da 0x111c3ce468d8f5e 0x2b414a85b68d2f 0x16661f38598852b)))) (q (q (q (w 0x3de07e80f7068d 0x166207ec0ad0b6d 0x3dc249459987de 0xa7c5f140f78b32) (w 0x2b42db86bd853a 0x169421746cd8b4a 0x10ba366c6cd085f 0x2362217c6cd0bd2)) (q (w 0x17a414a46cd925a 0x1af42f480fc852b 0x149453640fd852a 0x198429a85370e36) (w 0x11c4064890b162a 0x20143e7821d05f6 0x1fd43a087870ed6 0xa542428c7a852b))) (q (q (w 0xa562d280fd085e 0x20ac40883570fb5 0x169407e8295085f 0xa5612e8a3281fb) (w 0x73a083c107039d 0x2cd41da45258c72 0x1614090c0390242 0x190c48f46bd815a)) (q (w 0x1b4e07e814d090a 0x169436986b3108d 0x1af45a146d381fa 0x3f441185a50b2a) (w 0x17bc2db40fd8da6 0x1b4e44580fc8d7b 0x208c40483570fa5 0x3f41e685848dc3)))))) (q (q (q (q (q (w 0x17942db40fd8da6 0x1b4e58e87ce879b 0x20aa37dc29f0b6d 0xa842db414d829a) (w 0x15d628f85748dff 0x1eb43ed8a431021 0x1a1617d86848e03 0x1c1e21e8c090875)) (q (w 0x1a3a389cb41104d 0x15d440b47159322 0x1e7a390c839106e 0x31e440187cd1486) (w 0x1ae0358c068e4b 0x1ca603080630659 0x2312395c29b1649 0x8b442943cf879e))) (q (q (w 0x22e2f3808a8f33 0x2b5a1d3c2a7074d 0x12f409e45d38ba6 0x12f6264865a827b) (w 0x26a075c21301d5 0x10cc645409b8506 0x196e0df887a8867 0x2d72426cb1f11b1)) (q (w 0xc3410548538a1e 0x186e031861a8417 0x26aa076c25d01d9 0x17145c9485b8042) (w 0x101e52f840690d7 0x146c5a483e3078d 0x1cc40fa84dd03e2 0x12f2053c569014e)))) (q (q (q (w 0xe405f44bd8ae6 0x10ae00f842a817f 0x14be29781491131 0x8da398c5451049) (w 0xa7c03c4879884a 0x21f618a8b2a90f7 0x165e2cb899f0b21 0x1bfa3fdc87d0ff5)) (q (w 0x7a40d046ff89da 0x179c0954887834a 0x222e1118a128257 0x147450048998962) (w 0x20f43e288fb131e 0x1fbc12e821b05ae 0x3d4080489f9022 0x97429240f5823e))) (q (q (w 0x1d2a292c21b05fa 0x17342e482f70a86 0xc6c2b68b309167 0x22fe4aa8690916f) (w 0x152462c0d10589 0x672080c2eb0202 0x1a4444242eb83de 0x53441146918a82)) (q (w 0x15840de8bba829b 0x231e16385be910b 0x1f8a140c2810c01 0x1f3c41387b9021a) (w 0x208c3c3876b030a 0x2a463a410d854e 0x23ee0fa825491f3 0x242e055828f13e1))))) (q (q (q (q (w 0x7965c081e502b9 0x3a48cc317143d 0xfb41be48f991f2 0x3d406084390e22) (w 0x22fc56b847512e2 0x246a1bec3c516d2 0x308c21d47118156 0x27542898af503f2)) (q (w 0x147449b491b837e 0xdf447c891b1263 0x78c348437d8542 0x6f45a48ad511f3) (w 0x3c48dc36501a6 0xaf40f182f49273 0x3440de851b03f2 0xf145b488bf08ea))) (q (q (w 0xa3418b807c83c7 0xbd41c789ec85eb 0xdf40f189390022 0xdf6057843c85eb) (w 0x65249ccb491845 0x24e42a083e907da 0xdf40b68b7d0272 0x78c48d800f037e)) (q (w 0xbd437a89b7051a 0x7840ae41958bde 0x11c4429846e85eb 0x77c0ae43e9917e) (w 0x7961f481e483bf 0x79449b851d1271 0x65448d81e3001e 0x205a0cac5a5029a)))) (q (q (q (w 0x26e20f1c44310e2 0x304439041e5862e 0x5344c883310c82 0x190614689b68a83) (w 0x534390c9dd126d 0x1fc1be4195832a 0x2d54238437d887a 0x78c1ad485388ee)) (q (w 0x1f4c52187f883c7 0x1a421adcc550f4a 0x146c0cd81e108da 0x7c40f581f91692) (w 0x954055803d04a2 0xa34320854102e6 0x19062f7819501fa 0x19042d286a90dc1))) (q (q (w 0x110c3f04641832a 0xd6e1ad88088d23 0x3c2354c7250fe5 0x3c60ca814d0886) (w 0x173a370c5ef0de9 0x10d621a88df182a 0x1e843e78a990fe9 0x20aa2c4c589100a)) (q (w 0x173e4008a4d0e02 0x10a41258a191875 0x23dc1bf843f0142 0xd6e4c9858906b6) (w 0xd6c12d85ef136d 0x1c8c33789590c0e 0x17f42e784350e3a 0x125407885a50dc2))))))))) (q (q (q (q (q (q (q (q (w 0x3c6320819501fa 0x19040ca85a50b69 0x19040ca870901e2 0xf9420940f181e2) (w 0x31220cac3b30762 0x111c3cf435b8886 0x2ca1adc35b1026 0x2ce3d087cf05ae)) (q (w 0x3ea21ac28d1231 0x5622dac5bb0a46 0x12142da45cf890a 0x79614681e48b6b) (w 0x2f1a21ac43506b5 0x17f650085ef8a3a 0x27f449b464191b2 0x1a3c43c85be8e03))) (q (q (w 0xbf412e8a3311ca 0x173c12ec21b05ae 0x20922e7c9910e02 0x23642e78805111a) (w 0x10d621a80f10c82 0x16fc2de85231899 0x14745008c0a8b9f 0x3c421a882b126e)) (q (w 0x3c05784a8886b 0x12a632080f0815f 0x16ec320c5230fa9 0x564242842904ba) (w 0x2ca214c991090a 0x20143f1815505fa 0x2c8a059c4291046 0x2a4007820f02da)))) (q (q (q (w 0x10ec21e82a10712 0x2f0404e415586fa 0xe1c06381ef0152 0xe410780f51646) (w 0x125405985a50542 0x169425481e502aa 0x169421780f1086a 0x55618b89e28167)) (q (w 0x5620f2c5b516b5 0x173c5e382d70b72 0xe1e446884282b3 0x2364078815502b1) (w 0x227c2fe81e482ab 0x2cc46c85a502aa 0x12142c440b381e2 0x2784391860718f6))) (q (q (w 0x5cc0d14155885e 0x17bc5a44159841e 0xa340b98251036a 0x2f8a0f2c8d90166) (w 0x169405981e51216 0x69c2b0851283cb 0x147462d83a717ae 0xe9e3308bc718f6)) (q (w 0x83c3ab815f1645 0x293440887ef0bbe 0xe9c336871b13c2 0x3c415081b502aa) (w 0x16940f2815511b2 0x3c605980fd092a 0x1fc43ee84b104b9 0xb342ca8c470fea))))) (q (q (q (q (w 0x23642d281e501e2 0xfbc35740b38166 0x3c633480530726 0x173a07eca910e0d) (w 0x17a41a08155858e 0x3c400589bd0a82 0xa2450f80fd04a2 0x1502078c0b30616)) (q (w 0xd7c1a2836f0bd2 0xb145ce846d137a 0x7a40f78b31057a 0x3c421c81f718fa) (w 0x23bc4b68251143e 0x3c6059830b0512 0x3c07ec30d06c9 0x2cc26988bf16d2))) (q (q (w 0x86427680f683cb 0xe4e2a080f78bd2 0xd94007893110dd 0x25821b2c30d037a) (w 0xb9c04f43a784c2 0xc340b044298102 0x58605981e507d2 0x2cc14e84d301ee)) (q (w 0x2c84186800a81ef 0x13c403c843d0242 0x486059829d01e2 0x48426980f70725) (w 0x308a07bc0b3053a 0x4861b2830d1262 0x3de07b80b3030a 0x15020f2cb8f0579)))) (q (q (q (w 0x4cc0f243658dae 0xe439581a30d06 0xb140ad82ea83cb 0xbae05780d303b2) (w 0x79417581b9026d 0x1e42b8830d041a 0x3c407b836509e2 0x3de2d280b3053a)) (q (w 0x2cc0a6812102c1 0x48418689e28243 0x5744fb41218166 0xfb408b800e826f) (w 0xf0c0ae851917fe 0x2cc433481f700a6 0x3f42d2830d037a 0x3f609080f70166))) (q (q (w 0x55410541178a82 0x124c10885990b66 0x17a4269800b01a2 0xc3407e80b3022e) (w 0x1e3432c400b8166 0x209208bc74d0ee2 0x2f240f188230502 0x1c7438f89591302)) (q (w 0x1ada090cb2718ae 0x1be435a86e705e6 0xd14054811c82c3 0x7cc2cb85b3087e) (w 0xc3410882e7058a 0x78e2f480d311fa 0x6e40f2c1550579 0x582175c30d0503)))))) (q (q (q (q (q (w 0x7920b0c38f03c6 0x10e45df41e383e6 0xefc04e80c308ea 0x2e7417382b9023a) (w 0x165c2d9820b068a 0xc3410881e303f6 0xbac0c081610026 0x125409085e90b4a)) (q (w 0x3c4059803f0016 0xaf2005c0fd01ee 0x3c18681b90e2e 0x21ec1c4807f13ba) (w 0x2cc1be843b087a 0x1fe00580fd01e2 0x10a204ec7210219 0x34c59488fd0872))) (q (q (w 0x4dc376410d8026 0x84415e8b9d05ca 0x43405781b9061a 0x17a443d84eb0076) (w 0x2c03f85a5013a 0x2cc07880f701fa 0x205c359881a8017 0x163203fc14d0886)) (q (w 0x2c059807f0dae 0x12140c9407f8b4a 0x2f8a04ec5a5029a 0x1fc04e887b0dae) (w 0x2e059800b0b4a 0x2d4c2f18b3f0bb9 0x1f9a005c00b0942 0x1ea203fc7ef190e)))) (q (q (q (w 0x25a204ec7a50c86 0x7840ad40af8cc6 0x3c629188828167 0x205a07bc8c50c69) (w 0x7dc26b40fd89fa 0x151c412410d89b6 0x4de27383f28243 0x6720b0cba50875)) (q (w 0x64e14e8175041a 0x11bc56b850d05dd 0x2b040058733117e 0x2c560816083c7) (w 0x24820b0c1e30502 0x3a0f1c00b09be 0x796237810d06ba 0x7a41f783e70b25))) (q (q (w 0x159406884d90926 0x7940f1835d08ee 0x2b0400584df001e 0x58400584df124e) (w 0x78e0fa84dc82c3 0x2c0f2c1f5170d 0x22fc5a4428182c2 0x21ba15cc16108e2)) (q (w 0xaec0078ad7117e 0xae60b082b901a6 0xf841e4835d03c5 0xae40fc847708e2) (w 0x2e820f1c00b02c2 0x7e40f180d303ea 0x1cca0f1c00b02c2 0x2c2d28ab505ea))))) (q (q (q (q (w 0x2c14084e703c6 0x14c4aa89468573 0x2c2d28ab502ba 0x139c0f182b9002a) (w 0x7920aec00b0502 0x5740b0800b09be 0x206c2a3881882bb 0x78e0fc82bc82c3)) (q (w 0xa06099813509b2 0x6de0db853b0a25 0x209a15cc1470f6d 0x217c40141218242) (w 0xaee4ee871906d2 0xb960f781f309b1 0xbae0f681e909b1 0xb940f289031749))) (q (q (w 0x432177c00b021a 0xaec43542f3974a 0x277442f88051022 0x11b447c88fc8577) (w 0x1ccc2b581bd0a36 0xd7c23682c485eb 0x2ab461e8903001e 0x27a1a2c00b02ba)) (q (w 0x3d447e80f9018a 0x10e406980810b66 0x16940ae8345174a 0x2c27284e7007e) (w 0xbd4177853d0046 0xa0204fc00b02ba 0x79455a81b901ee 0xaf418b82ba81eb)))) (q (q (q (w 0x2ad40dc82f503be 0x139427388d9092a 0x5742d2809f01ea 0x4c179409f8016) (w 0xb9448140f589be 0x137c0f280f5001e 0x249c005809f01eb 0x27e005809f09be)) (q (w 0xe7c1bc841507e1 0x14f40ef829d0346 0xaf4234846d173a 0x5455a817b058a) (w 0x43404f85a505de 0x5740f282e505d6 0xefc1ac40f78016 0xc34556835f08da))) (q (q (w 0x23f207cc013174a 0x3e400780d302aa 0x14f4011809f02ba 0x82a011c00b01ee) (w 0x16bc2d98ab503be 0x139c04f85a50046 0x2a011c00b01ee 0x8e011815d05ea)) (q (w 0x137c493800b01ea 0x2dea011c00b0046 0x12cc2ba409f8636 0x8c250815c81a7) (w 0xa345c389a881eb 0x15ac4e340f782ee 0x77437789a281f3 0x214c0288b4c82ab))))))) (q (q (q (q (q (q (w 0x21020aec1430792 0x24f43e6417b8a46 0x176418a85f083bb 0xa062b78b7b03bf) (w 0xa0215dc1e50bc1 0x27a140c5a30942 0x57421e42e58942 0x7d425084dd071a)) (q (w 0xb9414085631386 0xf0c2c382b085d7 0x15a4237847103ca 0x2d22177cbb30ba6) (w 0xb94177848f0e76 0x29c14084a11766 0xc745d540a785d6 0x29c25084d28503))) (q (q (w 0xbae197831885cb 0xb9423c892f0145 0xb9605384d28147 0xbbe407892d0fb1) (w 0x128417284790b4e 0x552172c5a30146 0xb9409588450a8a 0x28c40e88411076)) (q (w 0x28e25080a70b46 0x5564048ad90ff1 0x270a159cc190565 0x28c2b685a303be) (w 0x29c2c241df8942 0x6dc11542e58942 0xb9405184a10abe 0xbc455d40a383be)))) (q (q (q (w 0x282418a8252836f 0xf3a0efc25b141e 0x2712115c1c9112e 0x2ce2129c4a11932) (w 0x94c0d542e58636 0x10f2178c4a108e2 0x50e12984a10286 0x11ac1d5835d10a5)) (q (w 0x29c05681431666 0xbc412984a10146 0x29c2188c17014f 0x65c54e8796814f) (w 0x50e18e8bac815b 0x1f620cbc42b1689 0x6da129c799109e 0x29c2d181b78ada))) (q (q (w 0x83c19940a78942 0x1df4525877a85e3 0x2fc15180c085e7 0xa2c01c81588547) (w 0x5e618e817882b3 0x6aa025c4e10095 0x159c23885e10636 0x17820d5c4a1014e)) (q (w 0x12842b382f58636 0x22c615432f814e 0x6ac250832f08f2 0x47c1514333814e) (w 0xa8e250837c823f 0xd162508c270665 0x178418e815d023d 0x28c1b884a10b46))))) (q (q (q (q (w 0xd14247832f0866 0x13cc151411f8666 0x29c2b384a1023e 0x169c25080a70116) (w 0xa8e39d86c4823f 0xac2197c1e51765 0x1f643ff8b150a3a 0xe8405182a50b46)) (q (w 0x47c56b80a70abe 0x2d12158c4a108e2 0x2c543ee824b1222 0x2842c9851d02aa) (w 0xe6c17b81eb16e2 0x213c21d89c3087a 0x264c0d583610562 0x28c025832f0116))) (q (q (w 0x29c2af84f30b46 0x169c08f83a10942 0x55424782a282ab 0x28c053811f054a) (w 0x29e4d6836c8147 0x3e208fcacb1279 0x88c38a40f989ce 0x28c04f8c7682ab)) (q (w 0x22f43dc41ab8942 0x11145f587e3030a 0x17c44e18543013e 0x28c1d081ab0bba) (w 0x17c417584a10636 0x270c2ee81f703e6 0x270a0c2c31b0942 0x61618d81850ace)))) (q (q (q (w 0x313c21e838902b9 0x61425080a301aa 0x6ae1658a4482bb 0x6de25081b702b9) (w 0x20143f182230355 0x1c1433084450146 0x13cc04589c305ee 0x5740db856d0942)) (q (w 0x6160518185113a 0x11144028c390fc5 0x13cc0db808b030a 0x1284051815d0ada) (w 0x17842b385f082bb 0xc6c21641858bba 0x20a424284a1030a 0x6160ae880f0146))) (q (q (w 0x21040518aa71051 0x211418a85e10ada 0x12840ae81850256 0x17642d782ba82bb) (w 0x57400584a10ade 0xda440e40a38146 0x6160d4850882bb 0x6ae3f582630fad)) (q (w 0x20143e78a990f41 0x1b4c3fa41b7873a 0xa8e18a833e83e7 0xa963da827d0f39) (w 0x6120aec15d1051 0x113c40d4185879e 0xb2e2a38a028563 0xbae3ff8b150fb1)))))) (q (q (q (q (q (w 0xcbe3ee8b150f8d 0xcce3fb8b150fa1 0xd16190822d18f5 0x9dc11080850471) (w 0xbb45d880548473 0xec408d83e506bb 0xa6c01c86df0766 0x68c0fa833c86cb)) (q (w 0x22242df4379841a 0x5d410681a286fb 0xbb41748054871f 0xe4274838e85d3) (w 0xbb41bc438f8536 0x24721bcc07b06de 0xe241d84393829e 0x2dc1c9807b06f2))) (q (q (w 0x300a1bcc29b0072 0x834395814f0152 0x121b2c37906ca 0x53c1e940058146) (w 0xba41b7807b06f3 0xa6c01c86df012e 0xe4e1bc800e80f7 0x2dc08d835d06de)) (q (w 0x2a414d803900f6 0x25c05b82e880f7 0x46c1ae42e98536 0x2ed414d82e90dbe) (w 0x1ec1c98389075a 0x1ee054829b0072 0x2ddc1af83dd0795 0xd7608d86de85d3)))) (q (q (q (w 0x314a1cdc29b012e 0xdbc176805502a6 0xe41c482e9075a 0xe3c1b284f1000a) (w 0x14f41c9839b0b4e 0x2a4277829b0072 0x2d3a0a9c07b06ca 0x154007836f0782)) (q (w 0x7d40cd80eb029e 0xe6c14d8039041a 0x1ee03d81530152 0x2441bc8c03087e) (w 0x1ec01c829b0186 0x3ae222814c80f7 0x68c0d0821302b5 0x41e16b8106829f))) (q (q (w 0x287a0a9c1771141 0xafa0cdc96f066a 0x2c120d0c1d9165a 0x148c417417382e6) (w 0x1e24051879283b3 0xba62b28a528427 0xd961c584e50219 0x3a1bcc4390219)) (q (w 0x276a054c0a9124e 0x22e41664393892a 0x155c1ff84d08737 0x179443e439d91fe) (w 0x22c431e873e873f 0xefe39f88468743 0x1f021e0c731104d 0xf2640d87a90dea))))) (q (q (q (q (w 0xb40178b090ec5 0x2ac0798956805b 0x39450a40f38072 0x504001800d046a) (w 0x3962278802801b 0x311a141c283143d 0xf544c443cb97fa 0xf560b188d087a7)) (q (w 0xf863e387af1412 0x277418f847d0665 0x5dc2718ac2863f 0xcce341819e82ef) (w 0x14e42c983dd0e8d 0x135a1eec55d00a2 0x47419e43e58a1a 0x138c10c819c823b))) (q (q (w 0xf9e2a38844833b 0xf1e1f183c707c9 0x203a1f2c4cd18d5 0x12ec51143e9885a) (w 0x6fe0df82c287db 0x2aca1f7c9710341 0x86c1d343f18936 0xfce5ce82be874f)) (q (w 0x20521ffc4470f45 0x11ec41a44158886 0x10b618b86b08853 0x10be25884b702d1) (w 0x7ae1a081eb068d 0xc2c3e280db0f65 0x1e543d78a1f0626 0x282450787af04ee)))) (q (q (q (w 0x148c3df443184b6 0x10d62f28b0e8867 0x4320eec20103b9 0x7a42c844698716) (w 0x204007446b83ee 0x1e8c22588208103 0x105c3dc444b902a 0x105c411446d8f76)) (q (w 0x239c4c54477905a 0x1f3c3fa82c9036e 0x10a441541b7900a 0x10a604e87ac8593) (w 0x80428f811f1291 0x12861c684d6823f 0x203442386850ff9 0x151c06986a88953))) (q (q (w 0x6dc4d084a9189a 0x3dc12d829d0276 0xcc401e81a3033e 0x13640f685a50046) (w 0x28c00584e702e2 0x2c00788930716 0x545d2813681a7 0x472069c00b01a6)) (q (w 0x2e3c0ad804f03ca 0x442d2800b09ce 0x139c1068193053a 0x6d2027c0d30016) (w 0x13c069c0a30046 0x13c36b80d2809f 0x16ec58a8c5a809f 0x8c46c86d713ba)))))))) (q (q (q (q (q (q (q (w 0x28c35e40238146 0x13c150800b09ce 0x272400585650046 0x1f6a011c5a30016) (w 0x209a027c7cb05fa 0x3e401140d3888e 0x221a07cc00b01ef 0x18ec459873f171e)) (q (w 0x168441f871b0ffa 0x12c4451868f1116 0xd943f588390436 0x1b844db80390336) (w 0x11ec20b88a709e2 0xa8407c8831092e 0x1c4c1168827108e 0x73c16b866681f3))) (q (q (w 0x4de2d188a6823b 0x1824057415b86ca 0x472057c21b028e 0x16c2ac411d828e) (w 0x64e23e892c82e3 0x20c40cdc5a30015 0x20340ad81930347 0x4720c9c5a50fae)) (q (w 0x3e208ec2650436 0x64c37a85a30bca 0x2ac4778bfa81f3 0x3e41168193053e) (w 0x7dc2ed40f982b6 0x17940dac31304a2 0x3e446c41b7853e 0x2a5207cc193036e)))) (q (q (q (w 0xefa0dbc16304be 0x6c0db83c90bca 0x247c16386150c1e 0x14d429b8027024a) (w 0x16ec325871b0d72 0x105c23f868f0c72 0x1d442d188270962 0x86c11683910f1e)) (q (w 0x43c1ce861a836f 0x19b436a871b0312 0x23620e7c1630c96 0x2c407c87eb036e) (w 0x68c0c9815b1072 0x168c41386ad02b6 0x56e56c8bc481f3 0x316a0c9c2f70681))) (q (q (w 0x105c402415b82b6 0x13c3e341a3900e 0x6de07c87a8809f 0x35a008c01101ad) (w 0x19c00740138026 0x246048800e80cf 0x3a049c093001d 0x8b446c400f811e)) (q (w 0x35e14580f2811f 0x1fd4079c4450ffd 0x77c082825883cb 0x1fe41bf831d0286) (w 0x31840558a2b10aa 0x2d2412b41058b4e 0x16fc28e815f12ee 0xf2c13a8adb11a2))))) (q (q (q (q (w 0x128c02581590f66 0x182c25887c90b56 0xdfc6308a2b0ff2 0x4142d38a2510aa) (w 0x1fd43ee84530f36 0x2d2412c4105888a 0x2b6c468851d02be 0x5643d983cb04ea)) (q (w 0x141bf84b10c16 0x2ac51588550ff2 0x16ac3ee879b18c2 0x11143fa85a70f92) (w 0x41423e87f70146 0x242c5ed410588a6 0x1ffc2d187f50fba 0xfec32c4105820a))) (q (q (w 0x77e1c581948287 0x1ffc22185a30fe9 0x1fc2106c7f3089e 0x1b2c1a287fd10f6) (w 0x11fc223879b11b2 0x1fd400587f7132a 0xd9410642658b46 0x3a4555426584ca)) (q (w 0x2d4416a85bd10b6 0x30cc39b87350f02 0x1f244a088e10f66 0x1f2403d879a85ab) (w 0x1ffc131826b179e 0x7921a2c24304ca 0xd143f841e584ca 0xd1613287ff04ce)))) (q (q (q (w 0x25dc2f38afd0ff5 0x169c48385bf0ffa 0x28c3fb847d03ca 0x11142d387f4873b) (w 0x25041e4c7c9077f 0xf221e5c2650ffe 0x21641e5887513a6 0x1d941fd89cd162e)) (q (w 0x1c1408287350f02 0x1ffc2d687031162 0x2004082834504ca 0x11a43fc8105873a) (w 0x232411785bc868b 0xe7625888e10d1e 0x1e6a1e4c49f15fd 0x16b45e7827d1456))) (q (q (w 0x13a43d982650ffe 0xf2e1a281050ff2 0xb52079c26501e5 0x1c1407987f50b4e) (w 0x1fe427484e10796 0x31841c88345020a 0x2b0a079c2650ffe 0x86c087410583de)) (q (w 0x50426242d584c6 0x23fc2ab866a868b 0x440098c628797 0x179c2b18b0e8027) (w 0x12a629187a6893f 0x9f425dc8d902f5 0x9f6254843304e6 0x202c13c826d0975)))))) (q (q (q (q (q (w 0xa0a13cc4330a46 0x148c40c44bb8622 0x13462918824899b 0x5ec12f8a5113f9) (w 0x9e4219864104ea 0x136e2d284d384fa 0x14dc3c68143106d 0x12ec13e44f18a46)) (q (w 0x5ec13489fd04f2 0x9e6269843309b6 0x9f62918537022d 0x30b2054c38d0151) (w 0x30b21c6c38d124e 0x1342269c5650942 0x8c0ec44db888e 0x148c41b402394ba))) (q (q (w 0x8b405182cc89e7 0x22ac0ec40238046 0x1332011c2cf0046 0x134c35044fd889e) (w 0x2774270838b1296 0x15944ee44d3899a 0x115622a817a8a1b 0x30b425484a109be)) (q (w 0x134c4ee843f0156 0x19020bec50d02fa 0x8e2d282650046 0xc5c269844f02f6) (w 0x137c22a84a88a1b 0x5fc12c838d0156 0x14340be84d313ba 0x5fe227817a82fb)))) (q (q (q (w 0x27742278a530999 0x8a12cc9dd0aca 0x277412c817b0dfa 0xe362d286408047) (w 0x115612c836502f5 0x12a422a84510999 0x3c416b80ec88ab 0x57c2db829f0c9e)) (q (w 0x11542d2864109b2 0x137c28e859103fa 0x27a44ee825902f6 0x8e0be89fd0046) (w 0x17a426885a50b69 0x9640bd89dd0046 0x159412c817b0b46 0x3b6279802393ba))) (q (q (w 0x327a078c48313a1 0xd0a0bec9dd0a3a 0x16b4163870d1366 0x164427782790b7e) (w 0x101418a82110ace 0x179c28e849502fa 0x28c0ec847d13ba 0x5f404589dc82fb)) (q (w 0x37c02489fc82fb 0x274c2788619139a 0x12a426885a70c82 0x8c48b8453088a) (w 0x5f44f480ed162e 0x1c0c44088b107f2 0x8c4c887050e16 0x5644fe40df81da))))) (q (q (q (q (w 0x12a42d3864104c6 0x9e422984d109de 0x277406f85ad088a 0xe241b88ac481bf) (w 0x5f604980c282b3 0x12a206fc0df09f9 0x17a422385b7053e 0x37c0bd84d113ba)) (q (w 0x13ac22184cc84b3 0x37c0bd89dd04b2 0x110c268425989a2 0x5ec2d1825884f3) (w 0x29e406140df81be 0x168c13c40c5818a 0x169c320417f82fe 0x193c2d6827104b3))) (q (q (w 0x1114268427981be 0x9f213cc27906e3 0x14d458b8b010a06 0x193c13c87031162) (w 0x2dba076c0ed01be 0xe4591816d0b02 0x24b412c4279841e 0x27a405181d908fa)) (q (w 0xdc406f864f01da 0x3b42d1817a81db 0x2bc4fe425989b6 0x105c219828f05ae) (w 0x1bfc2db84d111b2 0x28c2f185a303b2 0x13ac06f864f1322 0x964254802313ba)))) (q (q (q (w 0x3b40bd817f099a 0x12a448589fc815f 0x5fe076817b04b2 0x105c0bf85250719) (w 0x245c268800b03b2 0x148c3c687711322 0x27a401180ed02f6 0x168c06f864f015e)) (q (w 0x2be076802382f6 0x37e401885f0f99 0x5ee38e89cd0a51 0xb1c16782bd04c9) (w 0x76622381b682ff 0x96616680f504c9 0x238a13ec47d1381 0x1aa147c54f093a))) (q (q (w 0x21ca035c08d0006 0x286a0e5c57f0396 0x4721b8c2dd1246 0x1e2c3a487e7192e) (w 0xcc208ec8090ede 0x20b21c6c5a30146 0x151441e80a30d96 0x20ba219c4e51822)) (q (w 0x10cc42180a30d96 0x20c2219c4e51822 0x10cc42380a30de6 0x10ce2728c1113ba) (w 0x201222ac4bd1079 0x11f4403449d8b4e 0x11f408f87d08953 0x37e48384a901be))))))) (q (q (q (w 0x47e06f8aa314e9 0x208209bc547026d 0x1b2c55184bd8b46 0x2052266c451036e) (w 0x10cc266881b0d96 0x168c2218824899b 0x4da268c4331032 0x13341c684d10866)) (q (w 0xe361e08822826f 0x203440585451011 0x29cc22181608783 0x168c0908c110a86) (w 0x7fc299893c8243 0x6dc2d180d282c3 0x204c475838c81a7 0x11442d181370a86))) (q (w 0x47c3d341ff888e 0xfbc4ee803f0186 0x13642d185b102ea 0x10e409b854301a6) (w 0x28c1c5809f0636 0x135c2a181ff132e 0x4fc543026e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,136355080093915),(4,14647012050793696116740),(5,136904634491092),(6,419241834482153723785581903619685368332292),(7,873787398689071253),(8,119857707450523),(9,119857237680279),(11,1040437629345521833),(12,59379802447925),(13,145140366901257),(16,23891640325),(17,15704457325),(18,792374714829109685930913316909),(19,6107603004),(20,869297544769233049),(22,1396215943801511943),(27,11953868503918762827842),(29,11275534473),(30,13423018121),(31,13423149193),(35,15089778950057228369924),(36,106115422937241),(37,1117025214377189577),(38,210015244001311),(39,9371810780640545595444),(42,13691617436),(46,1824000732051931142),(51,13020446739),(53,3501622658611193589859203467763243903359320085),(58,10404224894390134603803),(60,1121528811856863416),(61,905329640121639065),(62,873802793664045225),(63,1144046262183968822),(64,873787398487720084),(68,117572721930475793989894150),(69,140203907596481),(70,10182981046451145187346),(71,2039989),(72,873797844385079445),(73,959373384130699413),(74,77682376290324982141395107),(77,12282405017),(78,1080990364607701016),(79,5172631015614923371024774984007791),(81,2089179),(82,1252017190694215698),(83,1751943140833026114),(84,8892375605648502759575),(86,819754098429468729),(87,1917037),(89,130304208838818),(95,7416352311740441215124),(98,864792293793775752),(103,314460346836157933510327320580),(105,16712073328),(106,14228717689),(107,905329090500042905),(109,92367500042293),(111,539802310503766965681803583529),(113,53175285961242823747539360430483111965),(114,109964048670784),(117,1144046262184214649),(118,15704465517),(119,126034132639500296744484900),(120,6107340829),(121,1523770),(122,136903896236219),(123,136904701599913),(124,136905305038960),(125,1053947878001426524),(126,9371999958214516793416),(128,986400481131012268),(129,12986931216839401267231),(130,1085496718383702187),(131,21102812943231268629367315339992416260),(134,15571148998),(135,115463853326510728799469599),(136,9445818464107209818283),(138,1148550409084027046),(139,70726071508521988475043868),(140,11806208975238779543577),(142,69520318997290440028758057),(143,5050859793619769702558784279117931),(144,1121528264315101295),(146,5704687645),(149,17114734785),(151,163834548215851),(152,126034132481866612198375459),(155,1121528264315969647),(158,15237474504785585840163),(161,8458019843946516286209771410866180),(165,10773132750418941878306),(166,1144046262184214612),(167,574462515688425413388788842632),(169,127007083389097),(170,15385638526235911348279),(171,94569275629730),(172,8560248627435868070041),(173,954868686601945181),(174,1117009269243183173),(176,1657386790178627625),(179,1324087979945549858),(180,1324114368224616482),(181,1324114369164140578),(183,267915723542943004251753286296260564183308779549114418),(184,13503521126143666995231),(185,140200686051497),(187,1085496718316200105),(188,140200014798998),(189,8518926503855319409912520997126148),(190,64382458059931005006037128),(191,1121500772228898869),(194,4036884103174312035563837718320951884094210082),(195,116561118437440),(198,10920765254751643549704),(201,9445602263833815285823),(202,1080991467408244872),(203,69293230085533821811165211078284320784),(204,139652204839005),(205,16711991515),(206,72846303896839356083912868),(208,7084405511050086269077),(209,981901279884894272),(213,8855256909476933795897),(216,105565196746811),(217,10182981076687983411221),(218,1153061705292906679),(219,136905304703000),(223,1058449279075770522),(224,15905333301),(226,163834346430501),(228,1459212463790161989),(229,500914421643760210727410191128293347033092),(231,4638727883348046637830119157088732219263188998),(236,136905304703061),(237,1071985918628880557),(238,911184321846357446455812587561),(239,1080991469421535368),(241,131404257517738),(242,14228602938),(245,1153027620096901280),(249,1080980471285186644),(257,1369129474381414440),(258,6491123774564741343056225133461536),(259,1369155863667154988),(261,1153027620096925880),(262,13423296570),(265,8456454161),(266,131954281758812),(277,3320792278522405650501),(284,11363739314099469885459),(291,696397),(295,93696215424967663082061846),(297,1116998272919437369),(299,869299193969426585),(300,9372067506162419269800),(302,4685914394219315126325),(306,16711630906),(316,72845197096702932191355033),(318,6107340845),(320,1148518521636069526),(321,104465887043737),(327,4686017992405652463672),(328,9150395774467387613225),(330,125732971005684220726517810),(337,9445881489759759958192),(338,7084306412612870471737),(340,869299193969549478),(342,77),(344,131954818097264),(345,52177918696914427649436388845980712978),(347,195720250826793),(348,900812289283104805),(349,1148548762434330846),(356,1144034166347645021),(357,1630372891680661578),(358,139650057699387),(362,115463853326546462927396895),(364,532525),(370,140200350539949),(372,16175128777),(373,1116994974249844844),(374,112163139592373),(375,1116998272784728156),(376,8892402604705205010601),(377,1333164457022914577),(378,140203706269883),(385,933445177185323512411352776708),(386,131956832108646),(396,1148521271623344298),(399,1080992568060625076),(407,837769598329520182),(408,139654084591742),(409,70124339158242581575680136),(411,195719647174733),(418,1603335347977494563),(421,959374482702082101),(422,106115154387094),(427,5704785973),(428,7527140881267734954138),(429,14228717720),(430,60755643707602818621972628),(434,16711999689),(435,195719647043657),(437,1724175665335251888982071854546948),(438,1468216364308684866),(440,1387163114814218285),(441,11437526295343385714710),(442,7121267470150010355764),(443,115461049606098145554186280),(444,127558852796567),(445,116561924366530),(446,14631469116),(449,4685936919366223913033),(450,106115154387097),(451,1144042956668805173),(454,8855491124151454654548),(455,1040442027794571417),(457,1720497661725335607),(461,76773910844525950270619707),(462,15385093523612199698485),(463,140204444573889),(464,124828527693225132561227858),(467,11363577185613537116185),(468,1116992771199557683),(471,8560212598639050645640),(479,102266729078842),(480,8855491124150112477248),(483,8744815164409612288203),(484,1720444882751332383),(485,14094924830806597451855),(486,1148554809747972280),(487,1486237360290619461),(489,111225344855146434646253609),(490,4464575975085996171305),(492,1657386792661917765),(494,8892389116999288594608),(496,55012766377003427652223028),(498,16644735128),(499,9150665994297548857451),(500,1116998273187381340),(502,1878057675569782834),(504,314470925638123390310979518468),(505,918840439607877786),(506,210015244394575),(507,7583785013),(508,196819494387719),(509,27985240141),(511,119856968712277),(515,7464206541842137946251817400713220),(516,139652204839033),(518,12396716465226540220488),(522,119860189937749),(525,1697892797807788061),(528,14757800629119163580434),(531,131951596871792),(532,1144046262183723032),(533,8458032229392571431407925252628496),(534,129205167120538),(535,161634853388327),(536,810740300024061992),(538,1148554810150625467),(544,1116998264529788969),(549,981901280422330458),(554,9371999958209550753903),(562,104575551794423932041486355),(563,116560447602742),(564,15571149001),(565,1153054011597586599),(566,981901278274281512),(569,8191345281055143182492),(571,1035947775290556499),(581,5704736797),(584,1116998272784728125),(590,105565263659072),(591,1148550411634352315),(592,130857454854339),(596,119859653091392),(605,106115154485401),(606,136903828127828),(611,1541591888941272553707278082113540),(618,13135135721761327120452),(635,1387175209643450409),(639,139651399532665),(640,10994759421918309605410),(641,532509),(645,314465484770900294637237354500),(650,1810540),(660,314470321617822834831818539012),(661,9445602264933326889115),(663,1603343596663513133),(671,14942204997467551956996),(678,15503794345),(680,9371999958213174616116),(704,106663500783767),(715,9445818464106941317296),(743,15705210940),(747,139651399532629),(751,139652205445246),(761,14351864145614343290884),(762,1603343596663775305),(763,1769969080590188548),(764,130857387499686),(765,14794631044877875544068),(767,544994935116857380),(768,572015983461122086),(769,19932323896),(770,3514697),(771,3547457),(772,227055728476210),(776,14315015698961427202052),(777,3416427),(778,14610163604140780027908),(779,1805986333542449158),(780,210015244214303),(782,1751943138014003206),(783,3449141),(784,1783468335405596678),(785,127243058301481241373081635),(786,1801489334609272867),(787,1842015130561413126),(788,132506990764195),(789,3252501),(792,421963096212570658959723683439454873321478),(793,3186971),(796,231453774987314),(798,3383643),(799,3219749),(801,8523751527),(803,3252519),(806,3449129),(808,3547433),(809,3186987),(810,14315015703909229527044),(813,8744815148463740526755),(816,3416379),(818,104466222637223),(823,3449143),(824,3547447),(825,66524413337641),(826,3416411),(827,115465402853033813605998624),(828,1541621604640814286542195166150660),(831,954873633263370324),(838,911181903994965917928767979572),(839,229254751731762),(840,109963377287222),(841,3219781),(842,3252549),(843,105563317510208),(844,105563317805120),(845,229253677752355),(846,3252551),(847,9372026955621683495024),(848,15503794326),(849,3187019),(850,3219787),(853,14462751801482010001480),(854,131954818023509),(861,130857655943355),(865,3514721),(868,14899814595),(869,925787),(870,16710860865),(875,136905372475561),(876,1720444883825385566),(878,3383659),(881,3187055),(889,884827),(890,1153058407294771353),(891,1612349146650828835),(893,1153058409375342745),(904,828762948092846233),(906,1878129702909657138),(915,1085498367583641769),(916,1441187618913452049),(917,70125113998057619821199513),(918,1071985916615409820),(921,129758144553147),(923,195718237560873),(925,132507057873052),(929,1071985916682657962),(933,1071985916682657955),(935,8892402629444485013660),(937,8855491124149307170868),(941,127006881472551),(972,1116998272918429749),(984,810740300024062005),(1061,7583735853),(1062,136905305309268),(1064,864791195288543289),(1066,13289054361),(1067,1071986469458452675),(1068,1765453936896114694),(1069,107606351922296704683540516),(1070,15503966409),(1071,7248289845),(1072,7583834165),(1073,1720444884026351671),(1074,869299194237984922),(1075,2761035),(1076,3383607),(1078,544997684500004920),(1081,188186230592470735450714275844),(1082,14499483139698522718212),(1083,1040432681274646678),(1085,1121528811856863385),(1086,140754603040961),(1087,1441187619047669777),(1088,3481959),(1090,1085496717510926517),(1092,14631469149),(1093,4685914399168258334775),(1095,199018987479114),(1096,1085496718316355754),(1098,1630365194897940522),(1100,4685936917166395187255),(1101,1603335349118509092),(1102,116560715784250),(1104,127007083274406),(1106,195719982514212),(1108,13208364209366475857993),(1109,745532),(1110,3088753),(1111,544996034964029478),(1112,3383679),(1113,14094370921041806483550),(1114,4464364296557258113044),(1115,17114685627),(1117,210015244476478),(1118,4464607518428148195369),(1120,3481897),(1121,6174548027),(1123,1548380),(1124,195720653889572),(1125,210015244378174),(1126,21542936632),(1127,3088705),(1128,544992184458739750),(1129,131955623305309),(1130,25703686200),(1131,572023680512041015),(1132,2039860),(1133,3449209),(1134,1116958684661334040),(1136,3416421),(1137,572023680512278584),(1138,3416373),(1140,4685968442364458041376),(1141,130857454854345),(1142,16175128745),(1143,869297544769233046),(1144,1468216364308684869),(1145,196819494158374),(1146,196819964190790),(1149,105015709982870),(1150,12617998490),(1152,14647124667723489001476),(1154,11363446581224343371796),(1155,925788),(1156,23892639749),(1157,16711606425),(1158,193137991266184148705677017094),(1159,1720444882952658999),(1161,27918278712),(1162,139654687866964),(1167,1080966177230815324),(1170,869299193969451174),(1171,132506722295971),(1172,7748194939218750706892166551175174),(1173,93090424327064095132295193),(1174,6174548021),(1175,876636),(1177,876604),(1178,13208332681418425950249),(1179,884821),(1181,1612358492768493606),(1182,1657386792527667248),(1183,1657386792662171721),(1184,434221),(1185,1612358492768493638),(1186,210563725279268),(1188,1603343596931948585),(1190,1720444884228071518),(1196,3449191),(1198,4685896365526550503446),(1199,13208364209366475661353),(1202,1603340847884443689),(1203,140754602672239),(1205,9150666052577101668520),(1209,108208232837426736717086790),(1210,6174498869),(1211,105565599989821),(1213,7584178268),(1214,3449189),(1215,1720444884026400827),(1216,3481969),(1217,3023169),(1218,202317723713616),(1220,13577312604387119996969),(1221,11363464597822077575204),(1224,15705358435),(1225,102266796671027),(1227,140754603065531),(1228,140754603090107),(1229,11437274092115052650534),(1234,11585127268431583174682),(1235,1040437629546848425),(1240,129205368488123),(1243,1153058407294894249),(1245,106115624263849),(1246,10805797016),(1247,1703910595355922394420617379184644),(1253,7584178236),(1254,210015244181535),(1257,434205),(1259,16644636824),(1260,139651399532569),(1261,1720444882952609847),(1262,16108044397),(1263,195720318378052),(1264,14094177265709348806750),(1266,195728505659460),(1267,1603421121025130564),(1268,139653681234029),(1271,128657491050589),(1272,12349530262),(1273,886441843551989962457528729658),(1274,130857387475107),(1275,16040362147),(1276,89464975092337560468619289),(1277,109962438058024),(1279,990912327766794394),(1282,136354072559709),(1283,11437260581316170539046),(1284,819754099503210553),(1286,1144046259633815678),(1287,864790095776915513),(1288,229255087276082),(1292,11437553315291949621270),(1293,11363640238757300838436),(1294,77380144857966264442167465),(1295,104465954168985),(1296,106115624263833),(1299,6166585413865649138679527527186440),(1300,69516998114954769623924764),(1301,127007083389081),(1303,102264782921786),(1304,107605761446326966176481300),(1307,119860995498074),(1309,132506923622601),(1310,1603340845535633449),(1315,16710795271),(1316,136355146301539),(1317,1333096279584350225),(1319,106115221610649),(1322,98966247743540),(1323,9372026982009962094644),(1324,128654940856372),(1325,5704736821),(1326,6107390005),(1328,119860994990133),(1330,999915671146381336),(1331,1153058409979633848),(1332,9150639029325103300719),(1333,129758144200891),(1334,1720444882952659003),(1335,116561118691392),(1336,14647093112288856678418),(1337,136905171460297),(1339,14027415752),(1341,136903827873845),(1342,109963243364404),(1343,1896074821113389097),(1344,483373),(1346,130857454854327),(1347,116559507824680),(1348,116560447348790),(1349,56826302738952798155849876),(1350,136354072313941),(1352,104465954168995),(1353,10201538577),(1355,1333096279584350215),(1356,11806208975238712434713),(1357,11806488200064876847129),(1359,14315177848892333588552),(1361,925781),(1362,1144046262183952436),(1364,465521072037501322492722258073),(1368,483357),(1371,11806335077677747634232),(1372,1896077572711030825),(1375,12765570287955625025562),(1377,1085496718383702182),(1382,1342104577746755623),(1384,23891632164),(1385,1751954682080706564),(1389,544994935116832809),(1390,130857723322555),(1392,8781519478278843605158),(1393,8781690616715293311145),(1394,130857655943277),(1395,210015244656719),(1399,11363464596172743024660),(1401,130857387499689),(1403,1720444882751332407),(1404,70124486750212318741995656),(1406,876635),(1408,210015244263455),(1409,1369155863465828392),(1411,195720317820963),(1412,11437233557519181594646),(1413,70125519893996631152410760),(1414,116561924366499),(1417,1071986469458370723),(1418,7248240693),(1419,210015244574799),(1420,100617462005913),(1421,11437553315291949621286),(1425,72845197051658138817970329),(1428,8560244123836442230920),(1432,130857655845051),(1438,837761893560393765),(1441,126454038577237),(1442,195720318345284),(1444,15839617215),(1446,102265051635863),(1451,1148550412104114366),(1452,4605276765550311644441555680910001317462802438),(1455,130857454854335),(1457,1873567271356948535),(1461,9445818464107210014891),(1462,1144016572014460980),(1464,12819267636),(1476,1067454278904684692),(1478,104465886945433),(1479,103915929772194),(1484,2210970833029067331860461986643972),(1485,869297544769233062),(1487,869298094726373530),(1489,17114652855),(1498,941365035351441603),(1499,9372062987717371166783),(1500,77378373754336014643888284),(1510,13873095594086592053374),(1512,1144050660901961848),(1513,9371765743541136859193),(1514,810731503931039785),(1515,1414164371814653994),(1518,7822239241349198676025),(1519,7379517383580169338937),(1523,900819993112813625),(1527,1612349146919657510),(1528,1414164371814653978),(1529,756688308402659385),(1530,9372062984418702459000),(1532,1144046262184001594),(1536,986394983572717723),(1538,14094456503175803027518),(1539,6369414459848786694579663816376346),(1541,139653681938558),(1556,74962256307206961366515768),(1558,106664910143639),(1559,115461271246282647860666462),(1564,206716306726967),(1570,139652205052030),(1571,1144016572014461054),(1574,128657088397405),(1577,1062954528037773476),(1592,130857723322531),(1595,126458065264742),(1597,105565599989852),(1602,1080990367292055616),(1608,62129588150325),(1609,15385080012813586153514),(1610,131955623329885),(1616,1117021363334709368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2468198 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27bc23e85451059 0x1694496875283ff 0x10d41e080a303fe 0x150c09080d308aa) (w 0xc6e52d88d883ff 0x7fc2d1838d04ca 0xe362d1882283ff 0x169405189ef01f5)) (q (w 0xcba07dc1211086 0x7fa17cc26505f2 0x77204fc299013e 0x80464883271306) (w 0x32443d741dd8a42 0x27c4bb82f903ba 0x7fc539890b04b6 0x148414c82a10a86))) (q (q (w 0x37a04fc0fb01a6 0x28c04f87b50a42 0xa8414c80fb01a6 0x28342a181ff14e6) (w 0x1eb204fc2990242 0x7fc04f88eb13b2 0x37e2a181370242 0x4dc01d81df023d)) (q (w 0x277407d81ff01a6 0x27c06f80a3011e 0xec579835a8077 0x168c04f81ff0a86) (w 0xfc062835a8077 0x168c15d837902ea 0x7fc2a18a7309b2 0x29cc2ef803b026e)))) (q (q (q (w 0x7fc2d181210a86 0x4841e683308077 0xfe09b85a30076 0xa7c047c36506b5) (w 0x168c0ff803b007e 0xfe5af85da8077 0xaf204fc86111b1 0x78c5af40c5862e)) (q (w 0x218440340d3857a 0x3ee2eb891481bf 0x21ec622411f86ca 0x24b440886cb108e) (w 0x3ec00582c9106a 0x168c2d287db023e 0x47e223842881f7 0x1822090c44f006d))) (q (q (w 0x1f6a09bc4b7044e 0x20ac40885a710c2 0x7764238849088a 0x1f120efc8ad0afd) (w 0x2f3413a80ab069a 0x20ac3d685a70fb6 0x21242d6844508a6 0x14bc258819683c7)) (q (w 0x1e4c350883d1192 0x14b43ed839111c2 0x4ec0b7814e832f 0x132446484b1000a) (w 0x13a41bc414f9092 0x53e0a7883d10ba 0x2b4424384ab0395 0x53c42185bb13a6))))) (q (q (q (q (w 0x65c0508b0902be 0xa43f78bd30436 0x114c3d680390536 0x212419087930eb2) (w 0x2004379883511c2 0x60c29687db162a 0xb7c24485c2829f 0xdc439b89be82df)) (q (w 0x28f456d8275096a 0x1f6c0b7814f0f8a 0x14b442487930eb2 0x260438288e511c2) (w 0x1c0c434870b1102 0x108c42381dd03c6 0x212427f85a70722 0x53c0cc85ba829f))) (q (q (w 0x120a7c8470a5a 0x161d683b50716 0x1dfa0cbc4e31439 0x7bc15789250602) (w 0x15845a48513034e 0x1dec330847d0426 0x3b428e88e509ee 0x14b43c782cf0b7e)) (q (w 0xcb20ccc21d162a 0x6643c18271119a 0x6660318061059e 0x1e420e5c6430f25) (w 0x296c3c381990b46 0x6dc49587c08333 0x144a0dbc4df09ce 0x157426f81e3820a)))) (q (q (q (w 0x14741fb85cf104e 0x298400582cf162a 0x14742ae81e283ff 0x6dc1678b150b9e) (w 0x298400581ff07ee 0x6de10e82cf11ca 0xfdc0db8c9512e9 0x7145eb41b78b46)) (q (w 0x4240978bd6838b 0x1094043868f019a 0x16fc58a8661043a 0x301c23f8125059e) (w 0x18dc316865700d6 0x250434d85fb0a7e 0x740cc8661043a 0x16fc0738b1507b6))) (q (q (w 0x2394167823b059e 0x87458a80af09f6 0x1dd4569865480d7 0x1a3c0358277010a) (w 0x744c581b70332 0x16fc0738b1507b6 0x239410e82cf0476 0x18b44a085fa80d7)) (q (w 0x16fc58a83db0332 0x2d40464087859e 0x1ac212806f010e 0x16fc073801d1316) (w 0x239410e82cf0476 0x1ae6168080803b 0x712037c4530f45 0x301c03b80cd0212)))))) (q (q (q (q (q (w 0x18dc330821d1266 0x7c29f86570bf6 0xb3c2df83db0332 0x1de00e8b1503a6) (w 0x2f5c5f8812708b6 0xb3c2df801d0cc2 0xc09382b2810f 0x18dc347808700ee)) (q (w 0x74c1ed85fb097e 0x8744558b150b7e 0x7c0cc8661059e 0x14fa00ecab1003a) (w 0x16fc2dd82db0a6a 0x120c240853e80ef 0x169c3c3407780ee 0x1df405ac445010f))) (q (q (w 0x1d6a092c275019b 0xe640c5857906fe 0x238430286510dde 0xda451e86cf0da2) (w 0x1e3c3c287870a5a 0x137c27285a3028e 0x18c02f806511b2 0x9d43018a4a825f)) (q (w 0x74e09781c58f22 0x4bc3c884490f09 0x74c3be85a70f0e 0x28ac134877e83c7) (w 0x1bc41f288db0b5a 0x13843c7852d0afe 0x74c3be85a703c6 0x4bc3c8806300ca)))) (q (q (q (w 0x74e0af8ac2825f 0x62a0f1c12f1585 0x7fe0a3806300be 0x144c39d80d1078d) (w 0x6643c082c31122 0x78c0af81ff0c96 0x78e097855d0efa 0xb9c3c1826d0649)) (q (w 0x1e043a1872d05ee 0x192c46081990d16 0x666163806300c2 0x78c0cc81d303fd) (w 0x6662ae877d025e 0x4160cc812f0209 0x942097c52b0025 0x97c0af877f0622))) (q (q (w 0x292c0c5878304b6 0x17c378864d14fe 0x1e3c0a3852d00c6 0x14b42bf877d020a) (w 0x18c03281050f1e 0x169405a8790820b 0x16ea082c1050317 0x2ae43784199815e)) (q (w 0x1943c7803b0af6 0x10402b811700c6 0x4140218059008a 0x1bec2d1808e83a7) (w 0x1e0c0e984df0bd2 0x15c08b852310be 0x10c02c80450082 0x714082818b0efa))))) (q (q (q (q (w 0xbca047c18b0efa 0xb5c39486890c9a 0x23640c1822d04da 0xe9c144877e820b) (w 0xbcc32588e500f2 0x1e1443d877904e6 0x168c3c381470886 0x4143c188d90b4a)) (q (w 0xb5c39441058306 0x84a0e2c7830317 0x4143c785c50d96 0x1140478a290396) (w 0x15c02180590082 0x1df2082c1050f1e 0xbdc58c8257038a 0x1dfc0af870f0c0e))) (q (q (w 0x1c2c460818f02c6 0x17c08287910b5a 0x1140478a2900c6 0x15c02180590082) (w 0x1df43398780838b 0x1e0c1438b190052 0x181c03081c50656 0x58c3bf815f0e1e)) (q (w 0x16b438588c1031e 0x18c02f81050f22 0x104022808f1452 0xa602b804300b2) (w 0x21e3be844d010d 0x57c5cd87810ce6 0x23040c781630efe 0x4143c885ad0e16)))) (q (q (q (w 0x23c514806300be 0x10c02c8041008a 0x716014877900ae 0x60c0e2827f05e5) (w 0x23040c781630efe 0x4143c885ad0e16 0x23c514806300be 0x10c02c8041008a)) (q (w 0x62c043405f80ae 0xa43bc805f0f06 0x1e442d6870f0c0e 0x4143c88125020a) (w 0xe41c4817c8053 0x1e1c055871110aa 0x1dfc22784450f0a 0x1df413b82630ef2))) (q (q (w 0x96c014877b016a 0x16b429681de80bf 0x21e02f806300ca 0xa43bd83851525) (w 0x1de406b8784811f 0xa43bd8453089e 0x17c2d6408f811e 0x30e4467887e816b)) (q (w 0x4962278784820b 0x1de40bec29b1645 0x86422784530f0a 0x4120c5c0290ef6) (w 0x416047877f00be 0x2d4382801d0199 0x5f610c817c819b 0x178424a847d095d))))))) (q (q (q (q (q (q (w 0x152c3c98213061e 0x2604361857d0a86 0x1e3c2d6870b0e1a 0x19406687810316) (w 0x19602f806300c2 0x412066c0870f1d 0x62e047877f05fa 0x159c0fd82970665)) (q (w 0xe40ac8279041e 0x11143c384530ef2 0x1c3c303832b05ee 0x13bc02f806300c2) (w 0x1e4c014877b019a 0x2d403287830316 0x184450878a80c3 0x18609280290ef6))) (q (q (w 0x18401481750ef5 0xb1c17b82bc80c7 0x266c39481050f02 0x181c38188690efe) (w 0x23c0f785ad0e1e 0x19602f806102be 0x28a445785431661 0x17c030815f00c6)) (q (w 0x11402b80590082 0x2d603081f50086 0x281c3c982f716ad 0x1e0c05a87811636) (w 0x28a4457854300ca 0x57c047877f00c6 0x16b4381886900c2 0x11402b80590082)))) (q (q (q (w 0x21c3c7805f0086 0x2c6c57e821280c7 0x23c3bf805f0f02 0x10408b806102be) (w 0x10c022805700b2 0x28a44b388ae80cb 0x17c2f3849f061e 0x164020806102be)) (q (w 0x1e4c021804500ae 0x1ca41638664811f 0x41417b806100be 0x1c3c303808f0f06) (w 0x21c3c7806300ca 0x17c2d6870310d2 0x24ec0ba878a80cb 0x2204031811700ca))) (q (q (w 0x16402085ad0e16 0x17c021804500ae 0x184014877b02be 0x186221878680bf) (w 0x1e1201fc563007d 0x168c3c384690886 0x1e44014877b09ce 0x190c514406380be)) (q (w 0x164020804500c6 0x1e3a020c0570086 0x17c3c880410dae 0x182020c0290ef6) (w 0x17944db87850b46 0x1dec14e80410f26 0xa602f87910052 0x11ec01486cd0f05))))) (q (q (q (q (w 0x1e44031800b0f12 0x1e442d1878700be 0x13bc50e402980be 0x51c44d8a468083) (w 0x13ac27687690ebe 0x14b44b240438962 0x10e02187730ebe 0x1d82022c6430ee5)) (q (w 0xb43b0405784e2 0x1db4365877280b3 0x1d8a02fc0a30bc6 0x111c12e875d1216) (w 0x17a43b385a30ed6 0x236402f87770962 0x11602f8777008a 0xbc018827111a1))) (q (q (w 0x234202fc0450eea 0x1dd4018c02f0062 0xe143af4061808a 0x98c13a875d0ec6) (w 0x17c3b3806104ee 0x1daa02fc0450eea 0x1da2030c4450b4e 0x1843ba4063889e)) (q (w 0x11602f8761008a 0x15a02fc4530eb9 0xc440fa87671632 0x17c018825b143e) (w 0x1d7c03d806280af 0x99c13487610ece 0x15c3b1803104c6 0x1d74135803080bf)))) (q (q (q (w 0xc602b876300be 0x1dd202bc2e30415 0x17e46c80318062 0xb612d828d0059) (w 0x16dc2fa84ed0ee5 0x168c4db876b0ed2 0x23840188045005a 0xfe436d86710daa)) (q (w 0x1bec3ae402d80be 0x2a5c0c682730ece 0x17c016875f0086 0x1b5436d88e10ca2) (w 0x114017802b07f2 0x291a015c4b10062 0x1dbc1b287690886 0x113c3ba402d8056))) (q (q (w 0x11143ba402f805a 0x352018c76b005a 0x15343b440439456 0x1dd4015876f089e) (w 0x3b43794045805a 0xbe017876880bf 0x18601685ad0ee9 0x1d742d38a2b00b1)) (q (w 0x184381886908a6 0x1dd4018802b0ede 0x282202cc02f005a 0x1d742d380451456) (w 0x1dd4015876f08a6 0xc402c802f005a 0x1ec2d38a868057 0xb41348a88805b)))))) (q (q (q (q (q (w 0x169c544402d8b4e 0xaf40f3833c805f 0x23546174031861a 0xb4149838b00ae) (w 0x1162d585eb029e 0x10fc44e80a112b9 0x15c2d580a3029e 0xbc0168293008a)) (q (w 0x28c2d585eb0b4e 0xe2c0754045892a 0x11421d80a30b4e 0xaf40dc8c0080af) (w 0xb8c1c4830d11fa 0x300405e83ae80b3 0x6bc0dc81011516 0xa4c18688fd057a))) (q (q (w 0x18602c82e300f6 0xec2031c0b7087d 0x2ec5a6858113fe 0x18c1208151087e) (w 0xa4c176849300aa 0x10fa032c11b0b4e 0x19420783b30176 0x25ca032c04b00c2)) (q (w 0x1c0c44088b113b6 0x28c07985ad0e16 0xf7c1f58472810f 0x125421e80bb000a) (w 0xb403d840f010e 0x12c030811b005e 0x161c5837f0b56 0x22c42a1886312e5)))) (q (q (q (w 0x1c2c38185931102 0x160406185ad0746 0x9045c4815101e6 0xa4c00282ed00aa) (w 0x28c017802d00f6 0x16ac02580610236 0x8441c4838b06fe 0x10f41c980f2800b)) (q (w 0x1c0c44088b112e6 0x1405b85ad0e16 0x184032837f0716 0xb403d80570096) (w 0x162d580a3005e 0x269415a81c70a01 0x1cc03886570d1e 0x43c201863100ba))) (q (q (w 0x218c4ed83011432 0xa401586610446 0x1fe41ea87b280af 0x100c001863080c3) (w 0x276c1808057021e 0x25cc030822310c6 0x1c0c44088b110d2 0xac2d687050e16)) (q (w 0x2e421f40038052 0x2c4001837f0766 0x103c2d5804b0146 0xf7c1f5847480cb) (w 0xa038c051169a 0x1c41d5808786fe 0xa4c05880650182 0x28c017802d00f6))))) (q (q (q (q (w 0xba420785ab0096 0x194171803080cb 0x160406040658526 0xe2c00140718122) (w 0x7ac171843b06fe 0x2c403285eb008a 0xbc016807b0526 0x19600285ab0146)) (q (w 0xdfc1c580590005 0xbc016807b0162 0x15c60540598146 0x1c2c440870513e6) (w 0x16b438188691162 0x8442c5834680af 0xc402b84130c52 0x48c234837b0756))) (q (q (w 0x1ec14980b1002a 0x1642d3802f005a 0x28c002806505da 0x22c42e68c0a802b) (w 0x28c0ed85ad0e06 0xc455480548063 0x84419e82f703f2 0x1ec21d8495008a)) (q (w 0x5403885a7005a 0x1403282ed00b2 0x11421d40058526 0x16ac02c80050096) (w 0x17ac0c985cc800b 0xcf200ac5ab029e 0x3012018c3410b1e 0x5600a803105ee)))) (q (q (q (w 0x17440f484dd09e9 0xc541a0833d0062 0xa4c2d58495002a 0x16b438188b10876) (w 0x562d3802d00f6 0x314c18a85870bd5 0x8240a8833d068e 0x1c4063809700aa)) (q (w 0x16ac00a8389074a 0x6040fd40158526 0xdfc0018095035e 0x902022c58309c2) (w 0x128c21d404b80c6 0x1ec0588335008a 0x85c0168005005e 0x10ec1868086808b))) (q (q (w 0x85c022833f0946 0x1ec14980b109c2 0x116002802f005a 0x128c02bc96b0875) (w 0x1403d85ab008a 0x9341118c28808b 0x21940af836110ae 0x4c0fd8581075a)) (q (w 0x7840a880a10176 0x16ac025843f03ae 0x25ac10482930236 0x16b4209870310d2) (w 0xc5419f85e70ba2 0x1ec14985ab0412 0x15a02cc11b00aa 0x15402280590116)))))))) (q (q (q (q (q (q (q (w 0x1ec2d580150236 0x56002802f005a 0x2ec19e81ed0bc1 0xc541bd8413076a) (w 0xa4c364843d0116 0x2c340ab40458b4e 0x30412084390756 0x8242098055012e)) (q (w 0xa4c1a0833d0bce 0x15e18a85a700f6 0x16621f80bb0329 0x18e12081510101) (w 0x36403180bd1615 0x1641c4843905ca 0x82419f85e70826 0xc5402b811b00aa))) (q (q (w 0x1162d38293008a 0xd0419e82110bd5 0xa4c0588003061a 0x54412040578b56) (w 0x15421e80b70b02 0xe2425180570236 0x1ec149837f0716 0x54022802f005a)) (q (w 0x128a02bc43b000a 0x15c0028015008a 0x15b40aa8704802b 0xc542f085ad00c2) (w 0x11dc2a188bc808b 0x1142f0859b08da 0xb0c001837f062a 0x10ec42e837f0022)))) (q (q (q (w 0xbc016807b0162 0x5402880050b4e 0x24d42364045826a 0xcec0fd40578b36) (w 0x15c38a856d10fa 0x1c143858881060a 0x1a8421f837f0b5a 0x18608a83150182)) (q (w 0xc140c888c90f81 0xcc47088c103fa 0x654382870b067a 0x16ac27a85ad00b2) (w 0xcc2b784dc8067 0x3cc11180610872 0x128c1618315022a 0xb403d82930022))) (q (q (w 0x14400285a7005e 0x4cc022823f002a 0x1ec0ab813b026a 0xeb2019c01500a6) (w 0x27d2022c36f176a 0x7ac27a85eb0ba2 0x7d40f8813880a7 0x1c459480530062)) (q (w 0x10ec21f80b9008a 0x169c03d85ab0096 0xa4c0198241002a 0x22c47e80028063) (w 0xdfc05884390026 0x179c10882a28007 0xe001843d0946 0x6ec28d83e318e1))))) (q (q (q (q (w 0xc1411180570e2a 0x4447e89f701e6 0x1c14385888100a2 0xdfc02880030b5a) (w 0xc41c583890122 0xa4c00a80330482 0x169c017802d00f6 0xb1c1be4003800a)) (q (w 0xe2d380050006 0x1ffc41d88990fd9 0xea43ff40059092 0x4e0ad85ba8023) (w 0x563e9811d0f79 0xb6014802b0a51 0x21d2017c0290c21 0xa430a40318052))) (q (q (w 0x11601480468067 0x17ea023c0290a7d 0xa402e404b8052 0xa430b40518056) (w 0xa431340538056 0xac30e40578056 0xa431040598052 0xa442c405d8056)) (q (w 0xac2f940618056 0x26015800880c7 0x19601580290c61 0x17da038c02b080d) (w 0xac48040878056 0xac0148b588117 0x2460148b98811f 0x256014802b0605)))) (q (q (q (w 0x22601580290111 0x24a204bc02b15a5 0x142a058c0290056 0x10aa05ac0290056) (w 0xa433c40b78052 0xa401580ce8173 0x2f601488728177 0x41a060c029098d)) (q (w 0xdaa063c02b0052 0xfc2066c02b0052 0x32067c02b0052 0xac0a1400d8052) (w 0xa448640d98052 0xac0e741018056 0xac014817a820b 0xa601480768057))) (q (q (w 0x1fb203bc059005d 0x41e50487c30522 0x210208ac0ab0501 0x98c3f4411787ce) (w 0x45a08ec8410faa 0x30b44f841178076 0x4962a684148247 0x1794403801911b1)) (q (w 0x494416864301f6 0x9743f240198a5a 0x1e8c46c880701ae 0x3ec25885e9088e) (w 0x105400c88310bc6 0x64092882c8033 0x6437a84148033 0x222425e84470f46)))))) (q (q (q (q (q (w 0x242c1ff40198b46 0x22244838830824b 0x1bec22541358846 0x4e62f4836509be) (w 0x20b425880ef0209 0xb7409a85730272 0x97c49685bf100e 0x1eec46c821b028e)) (q (w 0x222407d87e50032 0x12f4077c1250846 0x4d62a78060824b 0x1f4209cc5a71041) (w 0x4bc5cf41438b4e 0x4be14488ef0616 0x178c53d899904c9 0x5462d287d1024a))) (q (q (w 0x272c0d3830f02fd 0x1b1c36e8895063e 0x1eec116894901be 0x20bc41881250032) (w 0x6646c81510076 0x201c0a8809f1061 0x660928019073e 0x20c26283610695)) (q (w 0xee16b823d1436 0x197a04fc1471169 0xa6c1ae40df808e 0x27e13a809e824b) (w 0x30a092c0990249 0xfa061c0930b02 0x13120a8c5e309be 0x16454f4155806e)))) (q (q (q (w 0xd94617415787ea 0x1b5c4f0415b81f6 0x2a0adc0fb02b6 0x56c24b80ef06ca) (w 0x108c13281b70e36 0x1a5a077c8d901f6 0xb1c535415b86ae 0x16ec0cc80270a3a)) (q (w 0x3bc07a8019090a 0x1b2c07c40ef8846 0x108c0058019023e 0xb1c06488fc81f3) (w 0x19d401380c988be 0x125c20b84850e36 0x51c3478104823f 0x1f7c3da821b04be))) (q (q (w 0x9c25882d705ba 0x105c08f85cd009e 0x54242849718f6 0x2c00c887b0b4a) (w 0x3e42b980fb0846 0x47e0ad8a54802b 0x14dc3ca81470209 0x86c34785bb088e)) (q (w 0x96c23384b1090a 0x47c190807911b2 0x108c0058019082e 0xd9407c857301f6) (w 0xd9400a85a501de 0xd9400a8b4301de 0x55c257401581de 0x200c16b88d880f3))))) (q (q (q (q (w 0x5424285bf0886 0x3dc211825881df 0x3de2d284230016 0x2b0a07cc6cb0d59) (w 0x16ec0cc851d08d6 0x121407c85e909be 0x3dc00c80ef002a 0x3f622180fc81f3)) (q (w 0x12c431c821b11b1 0x41620b8443102e 0x11742dd83b715c9 0x121407e81050d72) (w 0x125c2e48543082e 0x86c17040fd81f6 0x12c433d86391116 0x110c39e8817008e))) (q (q (w 0x117c1e880dd03aa 0x19d42dd85bf08ba 0x121407e871d0e36 0x3ec24b84170642) (w 0x3dc00c80f90d22 0x76200ac01501de 0xb1c01340ef9546 0x3d400c85e9025e)) (q (w 0x40207bc42304ca 0x173458b845f0212 0x3e624b88b10c7a 0xd5c211890b14dd) (w 0x5446c831b01ee 0x22dc0cc401581de 0x542428a5b04ca 0xbf414a401591b2)))) (q (q (q (w 0x1a412540ef8436 0x3f61bb87bc81ef 0x208a080c4850719 0x39c0668361086e) (w 0x87c11084c50106 0x14dc11a8a1b047a 0x51c23c874905ae 0x16b438288e511c2)) (q (w 0x20ea041c85f04da 0x205a041c0830202 0x114c22787a501ae 0x1c8c3038ab6819b) (w 0x39c252890e81cf 0x29c2073c26705fa 0xdcc08c803300d2 0x181c3818869004a))) (q (q (w 0x1c1447282370e1e 0xf4a012c2670436 0x2fcc15240698a62 0x4161b184c08203) (w 0x2a3208fc55d0b25 0x113c40a412f8032 0x2f20adc0191066 0x2da0bdc57707b2)) (q (w 0x238456d80bd06ce 0x60449e80b68303 0x16b4382870b1302 0xb7416f87450466) (w 0x60600c88330962 0x98c3d180490fc9 0x1fdc0c085ff08a6 0x12c400c8833059e))))))) (q (q (q (q (q (q (w 0x111409c4181900e 0x4e63e880191066 0xb5c09c41818302 0x49c0d441398302) (w 0x194c35183cf0a12 0x277c25983d7005e 0x606296897b15a2 0x62e58382250491)) (q (w 0x16f2097c12f1041 0x201a0c6c4c30466 0x1eec3d187e5070a 0x9c413a826304ee) (w 0x63e00c88330fa2 0x64625883cb01b1 0x20cc51b85a7031d 0x114c419418f8032))) (q (q (w 0x16b441941938032 0x14d401841958032 0x6be2988076834f 0x1c140cac18f0329) (w 0x6e63fb81b7803a 0x24b20ddc1470075 0x3b44ef41c59112 0x3b600c8833105e)) (q (w 0x20cc227885d1029 0x4e42de41c78032 0x16ea09cc52d168a 0x6f418c41cb894a) (w 0x64c25d87a2839f 0xc03741938fca 0x90c00c883302b6 0x238409c406f8326)))) (q (q (q (w 0x20cc0c785ad0e0a 0x4ac41841398032 0x1243d141398272 0x1f9400c883308a6) (w 0x2c5c4a080d9139a 0x1c1438188b113a6 0x1d1409c8835032a 0x1f440dc806f0fa2)) (q (w 0xc444d3413980de 0x5ec2a4818082b7 0x20bc07682b71282 0x184c4c0816f1662) (w 0x14b4382870b11c2 0x1fdc24f88310b5a 0x1bc3e883210e8a 0xc5400c818f1066))) (q (q (w 0x6dc09c882d0ade 0x1be251806f0fa2 0x1c0c458802d0b91 0x126c0b885c8805b) (w 0xb424c806081db 0x20b403781c6805b 0x9c40dd406f8272 0x64419806f100e)) (q (w 0x2611080088273 0xb5c09c84ad0409 0x1c3c30388e511c2 0x11c32f827110c2) (w 0x1d1449684871282 0x4bc0ca870513a6 0x64419806f100e 0x4be2ad88f480df))))) (q (q (q (q (w 0x20cc51b806f0285 0xc7414140198032 0x1b603680f680df 0x141a07bc0310d55) (w 0x194c35181a9079e 0x113c2a6881e8273 0x5be07d88488287 0x23620bdc2650ffd)) (q (w 0x168c40280f5038a 0x5fa0c0c30d002a 0x1f3c2df8181037a 0x3d400a88890b4a) (w 0x2bc379417f8b46 0x620bfc17f0303 0x5fc00c418f8de6 0xe0a07ac5a301ea))) (q (q (w 0x28c00c417f8932 0x222446188048327 0x5407a82650016 0x3bc532400b8b46) (w 0x1c6c54d8a6d092a 0x1f3c402801d0d0e 0x3d413285a50b46 0x2c0a880fb002a)) (q (w 0x2c07a884c8017 0x25dc455400b802a 0x54614e80da81df 0x7ca067c499019d) (w 0x17020cac0f5002a 0x3d413282cf015e 0x53436b82cc836f 0x3d413281b7073e)))) (q (q (q (w 0x2c44480150f9e 0x9920a6c19b0b46 0x299c00580f502a2 0x2c2f487cf01f6) (w 0xfc2d18015029a 0x53400585e909be 0x2c2d181948017 0xc5c178400b8b4a)) (q (w 0x15c3754015837a 0x15e0058ca0807f 0x2c12185a704a5 0x16fc2d3897681eb) (w 0x53625480fb8346 0x11142d680f51009 0x88c0a6868f0e0a 0x3d625887f10146))) (q (q (w 0x21541c481790245 0x96c3ef86990156 0xee4097414d81ca 0x1b8c031846306a2) (w 0x4dc01782290556 0x14d433a868f1102 0x1c2c38182d305a2 0x16b42df85bb0e0a)) (q (w 0x642e284fb029a 0x12c43f887390146 0xd601a8a26825f 0x12a407a80fb025d) (w 0x28ec40140f58146 0x15cc07a8809089e 0x111424e40f58256 0x39207dc12b0f96)))))) (q (q (q (q (q (w 0x156a097c12b05d2 0x59437b88f30802 0x1a3c44086e30116 0x1c14385802f0066) (w 0x16b416f82dd0a6a 0x1e6410d85bf0b76 0x28c00c85c50fbe 0x4de00584b10e72)) (q (w 0x202409b88c7039d 0x4ac25480fb025e 0x28c27d857301ea 0x3d4095880e81eb) (w 0x17544d840f58016 0x32e065846081f7 0x63a097c00b07c9 0x281446141378146))) (q (q (w 0x231c07d414d8ffe 0x28c502899905ea 0x5320a8c00b0abe 0x28c07a81510016) (w 0x28c0778018829b 0x35c06a40ef8642 0xefa0a8c00b07ca 0x28c00c847d1186)) (q (w 0x3d407780f5029a 0xb1c07d82f481df 0x266405180191156 0x1d2051c55f01de) (w 0x1d622e84630216 0xbba077cb0100b1 0x2c4148485110a 0x19d406485be81eb)))) (q (q (q (w 0xd5c3ec40c98e36 0x17343f682f70506 0x2c00c849715ee 0x6420b84970192) (w 0x12140b7832101ea 0x2c41480a307ca 0xc84414848507d2 0xc441cd40c98016)) (q (w 0xa6c01e40f5869a 0x2c27c403d833e 0x42e005883a81f7 0x1f620a6c00b0f55) (w 0x2c41441798016 0x656005881c831f 0x16a20cdc00b0be1 0x2c2f6419f8016))) (q (q (w 0x6de00585ea8347 0x1fb20dcc00b1089 0x2c42041bb8016 0x71e005880e838b) (w 0x1f0a0e9c00b0ea9 0x2c4eb41d58016 0x76600588dc83af 0x2fd20edc00b0881)) (q (w 0x2c5e841df8016 0x7a6005849083c7 0x5720f5c00b176d 0x2c175415d8016) (w 0x7c60058a4883db 0x42002c00b0009 0x2c0a740118016 0x77600581dc829f))))) (q (q (q (q (w 0x94a083c00b020d 0x2c08e41f38016 0x2e0058a68823b 0x7e6055828b04a9) (w 0x283c0f980d714f9 0x7ee3e5827b0f2e 0x1e7450780d703e5 0x35e0fd827104ee)) (q (w 0x7e65c681f503f1 0x7ec13880d701c9 0x396055887681af 0x7520fdc5650e4d) (w 0x27ec0ea41fd8862 0x8065e9816e83ff 0x652102cbdd031d 0xa2c072420997be))) (q (q (w 0x84618889ba81cb 0x5e200fc01f0181 0xab405d40c187c2 0x6000800c8177) (w 0x62006c3c30031 0x34400c4213878a 0x85e247801881a3 0x62110c48d0031)) (q (w 0x11c400c42239802 0x89e2378018844b 0x128a00cc4750031 0x167c03a422988ae) (w 0x610f800080eb 0x8ce0c980a30301 0x1f5c11ac6cb0325 0x22a211dc12b046f)))) (q (q (q (w 0x64a11ec4b90aa6 0x8fe0bc805f80be 0x8de11f80a3046d 0x5e40dd81f315dd) (w 0x9061888bb8847f 0x532121c4430329 0xba40ca425184e6 0x232c03042538886)) (q (w 0xedc11342559602 0x86401e819c84af 0x966130814c807b 0x6212ec22d0f61) (w 0x1114102425f81a2 0x6ec36581aa84c3 0x2cc50e41ab8326 0x179c0d281f70266))) (q (q (w 0x6ac10c84ef02fa 0x41c01c81f304b6 0x30a059c1bb015a 0x6ec22287e302b2) (w 0x7dc0be40c38072 0x69409980c28357 0x13bc0be80390432 0x41c0dd80ad04b6)) (q (w 0x153403f40c383e6 0x2f9c06180b3020e 0x110c10240b38376 0x3c10980188187) (w 0x3e06881bf01fe 0x3fe5f3854d1549 0x2cc0838263046e 0x636470818c837f))))))))) (q (q (q (q (q (q (q (q (w 0x7de083854d03c5 0x8d40dc4265837e 0x9960df826504d3 0x9a2135c6cb0371) (w 0x274c05e426d837e 0x102c2bf8941055a 0x6e40bc81d30642 0x2f628e81830dde)) (q (w 0x16f40bd82c70415 0x96c0db80bd003a 0x6fc0ca81790a3a 0x7cc083826504da) (w 0x2b412c8178817b 0x23b408541bf8166 0x8040c686d51286 0x4740bc851d020e))) (q (q (w 0xe5409580bd03e2 0x82e05e81f3032a 0x13bc57c81e10349 0x145421b40398072) (w 0x1474105873b0132 0x7cc10c803902ba 0x2f41b0825b020e 0x2a421e4099837e)) (q (w 0x72c2e440a9821a 0x1b1c4be88b10056 0x1474059811d13be 0x80404c817903a6) (w 0x1bcc10b800e8133 0x16f416382cf02f6 0x147404c873b0236 0x7cc0df80bd02f2)))) (q (q (q (w 0x86401c81950186 0x41c0df80bd04b6 0x3e28e813703e6 0x96c10c803917cd) (w 0x41c0f981bf017a 0x24c05f400f801e 0x56439581330b02 0x824277817d024a)) (q (w 0x7cc10c81bf089e 0x8dc07f8261020e 0xe608380b304c6 0x2665f782450b95) (w 0xb3c1a0830d02f5 0x44c25685bf058e 0x27340d740bd836e 0x153c458884b0b76))) (q (q (w 0x274c25788e90d7e 0x273409a85c8817f 0x152c399810a81ff 0x26040bd8985022e) (w 0x3fc38d871f003a 0x4360dc81950816 0x434089c84b0061 0x74c4e980bf090e)) (q (w 0x2fe0dc81950816 0x14cc086c9d30061 0x6e40e985bb0a62 0x44a08dc03902f2) (w 0x74c08d8489090e 0x18401c81790372 0x2f405f849b0932 0x5e400781f304b6))))) (q (q (q (q (w 0x2f610080390166 0x2f205fc3f70371 0x7dc01c81b9046a 0x5ba05ec0390b8a) (w 0x2f601c80bd04d2 0x160438d83930879 0x5ec52e8213003a 0x2d8a089c517057a)) (q (w 0x24dc102411b803a 0x5ec160822302b2 0x8c00586f30236 0x179c1008b8f0226) (w 0x1cac0f7816d03ea 0x13bc0d5817d0082 0x3c0df80b3071e 0x2f410c803902f2))) (q (q (w 0x262020c10703e6 0x12e40c686d50e36 0x8c08e81790166 0x80401c800b0216) (w 0xe401181ec8133 0x2a627180a88227 0x249c1148223057d 0x128419c83350152)) (q (w 0x2a62718565032e 0xcf45c781750339 0x138c10c830d124e 0x2f404c81130152) (w 0x7cc08381bf001e 0x104408f409984b6 0x2a610c84e307ba 0x6b40a081650c45)))) (q (q (q (w 0x11c01986570116 0x86c258863914ba 0x14dc0a484c28227 0x12c4156897d0226) (w 0x9f44e680768227 0xab40bf81130e3a 0x1de0e980f10962 0x19c109885706bd)) (q (w 0x1bdc1bf838100c6 0x84c288411391ea 0x20404980c28237 0x5ec58985810446) (w 0x5e40df871b003a 0x46c01c8041032a 0x25040184081801e 0x274c04089cd00c2))) (q (q (w 0x12c40bf82ad00ee 0x5e40e980b30ac2 0x42c27d8201032a 0x2f402080990152) (w 0xe40f98107001e 0x3e0f980bd0256 0x34408d874f0445 0x14142aa83ba8073)) (q (w 0x1b404640418a12 0x23624b88e28103 0x295c3e588d70f8d 0xe62b080388127) (w 0xdb200cc00d0032 0x83c2cb4099889e 0x2610f80088153 0x59a01fc03f0ab1)))))) (q (q (q (q (q (w 0x2c0c19440b3825a 0x153406a40bd8656 0x149c0a284c28187 0x99c0c3411b8966) (w 0x219c206411d9512 0xb2c24a8256824b 0x86c508412b929a 0x4ce3f587d71072)) (q (w 0x8aa0a2cbd503f9 0x21b45738497089e 0x184c3df894d0596 0x16b438188b10e0a) (w 0x105c23d83a08293 0x54e0a981d682b3 0x28820aec243031d 0x4bc055828711f6))) (q (q (w 0x5f617480d482db 0x5fe24c855511c5 0x636097800301a9 0x34401cc73b0071) (w 0x676129818e832f 0x18409a83f51309 0x45608a814c826b 0x69628e8733015d)) (q (w 0x46c06880390fa9 0x122416380b9057e 0x6942dd85bd0de6 0xb345b682ad0616) (w 0xc843eb872f0f5e 0x7ec2d6870511c2 0xc8c33b40398fae 0x22ec57e85bf007e)))) (q (q (q (w 0x1b0c23e8497011a 0x1c0c4588b010e1a 0x22409c403f8b5a 0x23843ea84d502fe) (w 0x1c0c4588b010c26 0x1cbc2dd8489005e 0x16b438282d9055a 0x2242ae8a848113)) (q (w 0xe44270885b027e 0xcc34a87af11c2 0x1cbc16c85bb0912 0x29f42d68705055a) (w 0xb345b6803f034a 0x1f6c264819f0846 0x22601c87cb0fae 0x182402084590a11))) (q (q (w 0x1a8c0038129024e 0xcdc074802f003e 0x2bc0cc8ad11266 0x60c0bb87d514b2) (w 0x238430982d90112 0x1cbc2d687050e06 0xe43e587d70fb6 0x3440f382408073)) (q (w 0x2db41858b9f057a 0x16f41638573036e 0x22601c86cb0a5a 0x1a42a780ef005d) (w 0x2243e5868d05b2 0x26043ed872f0f5e 0x3a438188b10e16 0x241c29685ad0b7a))))) (q (q (q (q (w 0xc409a40698072 0x5c3e582d90792 0x1cbc04a84810f92 0x1c0c458870b1302) (w 0x2b9c05d85cc8113 0x1cbc00b87c9019e 0x1f545b889b0812b 0x22404a89770256)) (q (w 0x16f416380e900d2 0x1c1438186131162 0x14b448385ad08f2 0x1e201cc7db0072) (w 0x125c4e680e1089e 0x11f42df82cd0122 0x1f1c3ed872f0a6a 0x1b0c38188b10072))) (q (q (w 0x1bcc19085ad0e1a 0x1a401f87ca80d3 0x2c201fc7db0992 0x1f244c98301021e) (w 0x147405785230e66 0x21a445887c70992 0x97c28782c080d3 0xbdc399873b01a2)) (q (w 0x2e408d87d50162 0xb343e48487139a 0x16f423c82c701d2 0x132419080690b76) (w 0xe43e387db0e5e 0x1c0c458870511c2 0xfc3eb87af0b5a 0xbc371855880f3)))) (q (q (q (w 0x22626485230a6a 0x25652c873b15b9 0x25419b803104a9 0x11e44bb822501a2) (w 0x150c04485bb0b7a 0x172c465841b092a 0x1f2c02782d9121e 0x1cbc3eb803f00f2)) (q (w 0x238401c87c70fb6 0x16b438188b10e0a 0x7440b0885a807f 0xb3402e80b90d2a) (w 0x23842438ae7139a 0x1c0c458870b1302 0x16f4074872f0fb6 0x1ebc2d687050a5a))) (q (q (w 0x129c4874079920e 0x14b448380791312 0x1c0c4c088b1007e 0x108c3d785ad0e16) (w 0xe43e387db033e 0x12bc0708090807f 0x1c3445886c313b6 0x125c2d685bf0e06)) (q (w 0x14d408f840508fa 0x1f6c397851d015e 0xc8427180390f8e 0x5a203cc03f0432) (w 0x19141808b1b0316 0x1c1447080310172 0x2462d6870310d2 0x5a203cc0790de5))))))) (q (q (q (q (q (q (w 0x284127824b025a 0xa424a8649087a 0x22c443482d9121e 0x1cbc26485ad0e06) (w 0x13c3e587c70fb6 0xfc0c1803900f2 0x143c1ac40298fae 0x2c4068825f05ee)) (q (w 0x1f541ee873300aa 0x7445408ad10f92 0x121c4e680910386 0x16ec2de847901d2) (w 0x1c0c47088b100d2 0x1cbc26485ad0e0a 0x86419087d70f8e 0x1a63eb84e30306))) (q (q (w 0x25419b801f0985 0x11e43e4822501a2 0x2242dd818b0362 0x172c46584950a86) (w 0x22c443482d9121e 0x1c14381841b11c2 0x1f5c3e3872f0b5a 0xa4034804f0f96)) (q (w 0xfc0c180390fb6 0x9342e38464803f 0x191c1de842f0492 0x4d402e86a5010e) (w 0x166c2ce84b5021e 0x73456885ff0aee 0x19d4470852d03a2 0x21a438589810e0a)))) (q (q (q (w 0x12042d687031162 0xf2409a4029920e 0x120401480310122 0x22c43858981051e) (w 0x16b42de80e90e06 0x216a014c9070a5a 0x24409a81d10d26 0x23842278487139a)) (q (w 0x1c0c458870b1302 0x16b438285bd01d2 0x152027c9070a5a 0x3441118add0cb6) (w 0x89c112800d0426 0x25dc2e584950a86 0xc8417e890f0126 0x22c42de8029009e))) (q (q (w 0x241c2d684790e06 0x60c00f85730a5a 0x1f6c01c87c7007e 0x13240cf84230e5e) (w 0x12dc4fc8154801b 0x6240b580070002 0xac2000c147040e 0x147439940078a9a)) (q (w 0x28ec399820c803f 0x216a014c51d015e 0x1a5442d40398572 0x7fc0198147089e) (w 0x16f417482ad05be 0x1c1447080211282 0xa401fc4230b5a 0xa6166819f001a))))) (q (q (q (q (w 0x147451e839710b5 0x197c34a8a270e66 0x274c41f80470066 0x230415b8941055a) (w 0x51c382870b11c2 0x1d4434f87c10b5a 0x340cf84230052 0x84c28d40298642)) (q (w 0x15ac0de8ae2809f 0xb4058883f05ee 0xc400b87eb139a 0x250415689d30ffa) (w 0x1c14381801d1162 0x23b42d687510992 0x144a014c029001a 0x29dc088405596d6))) (q (q (w 0x144c288805509c2 0xfc28e80af0aba 0xa40cf800d0346 0x2384472803a807f) (w 0x20342d681470e0a 0x340cf803f0f82 0x1594054403b8052 0xa40d182e909c6)) (q (w 0x1e01d80070076 0xcc34a81a510b5 0x23844a089d30e6e 0x311c0a385ad0e0a) (w 0x340cf84230f8a 0xe440a180070eb2 0x1e00384ff000e 0x5240a3844f10b5)))) (q (q (q (w 0x1a542d6870511c2 0x844e984870066 0x67c21189dd0332 0x1c1442588e10ae6) (w 0xa600680070b5a 0xee2b5830d1661 0x216c0a38b3d0f6a 0xab40cf84230722)) (q (w 0xfe2d6870511c2 0x1a5401f844f0071 0x842de82df0066 0x108c430852d055a) (w 0x212c47080db033e 0x3400385ad0e0a 0x129c07f40298052 0x5c10187e10afe))) (q (q (w 0xc43f988030cbe 0x1534156844f008e 0x8442585bd05be 0x238400e89811162) (w 0x16b4382870b0e06 0x60c430852d120e 0x3600680070052 0x1c0068573029d)) (q (w 0x1bcc00f8198800f 0x7411987fd08fa 0x8dc0c985ad0e0a 0x17e407d400d800e) (w 0x64c365800c8043 0x7442614007800e 0x16fa006c5370b7a 0x14416d865f01c6)))))) (q (q (q (q (q (w 0xa625883cb0322 0xbfc20d80df0179 0x1c3c3038029009a 0xfec25888e1001a) (w 0x22c438588810e0a 0xe72014c5ad0e06 0x6ca01cc1330a5a 0x113c00d403f88a6)) (q (w 0x86c3478097010a 0x51c0008a27120a 0x1c2c46088e511c2 0x1974322860d005e) (w 0x274c01986950062 0x16b438282ad1282 0x11f4076808e8003 0x6e458849715fa))) (q (q (w 0xd24142830b00f9 0x1d2410d80090fce 0x19c10986ba809b 0x14647188b30a86) (w 0x3b402884991451 0x1a3c4c884b3012e 0x43de801b009a 0xc401780330dca)) (q (w 0xab44e989410ff2 0x1c14381801d1162 0x1d2419085730b5a 0x67c21180070fa6) (w 0x167c01f809e8003 0xff40b880ca8037 0x2bf420f847d0ab2 0x29201fc497011a)))) (q (q (q (w 0xc1c126807308a6 0x18bc2cf802d0162 0x1c0c43488b10cfa 0x18ac00d81690b5a) (w 0xfc31286450066 0xc4372802f0c66 0x274c0258675003a 0x6e4a08749055a)) (q (w 0x2b440208105016d 0x6c076852313ca 0x184c470859b0352 0x1c0c45886a30ca6) (w 0x18cc01f86250b5a 0x7401886e5005e 0xab44e9804b0cea 0xc842b989410e92))) (q (q (w 0x67c21180070fa6 0x1c41e89130002 0x11f40cb842c8003 0x2e44e685bf0f8e) (w 0x1f242a883fb0322 0x64424d861911c6 0x1c0c458870b1102 0x16b438288e1001a)) (q (w 0x23f200dc7db0962 0xb1c1d0802d832e 0x12243e481990b7e 0x1c0c190801b1562) (w 0x16b438288e11212 0xfe3ed8001000e 0x12bc1de844f0249 0x122424b841d08c2))))) (q (q (q (q (w 0xd4c03984208083 0x1ebc0608163049a 0x482026c7c70b3e 0x60c0a584c5069e) (w 0x13431f86930c4a 0x1f1c087806100a6 0x3840208197173e 0x6642df82c701ba)) (q (w 0x2ac424487c9125e 0xf2c01f859f0036 0x67c21187db07f6 0x220433a83210ae6) (w 0x1c0c43488b10e16 0x1c484870d0d86 0x16b438288e1001a 0x18a00dc0010962))) (q (q (w 0x4f44528239069e 0x2884517403f828e 0x11f407c40419326 0x2bc56d80fc809b) (w 0x88429c801880a3 0x14400cc19707e6 0x67c2e682f70082 0x2bc00c80f28083)) (q (w 0x23441c088f1168a 0x13402081830166 0x191c190868f0012 0x173417b80330d3a) (w 0x274c0c8849b139a 0x22c438588810796 0x3400e83fb0e06 0x1c1447089090962)))) (q (q (q (w 0x1060cf85ad000e 0x167c04f803f0365 0x11f41de8460807f 0xd4c04c4051883a) (w 0x144312816711a2 0x6b40848041007e 0x195c35385cd0db2 0x273431586470d3a)) (q (w 0x114025802f0936 0x274c0c88033008e 0x67c21183fb0796 0x1c2c440867511ca) (w 0x1c48487031162 0x7425888e1001a 0x1eb2020c5ad0e0a 0x86c3f784530092))) (q (q (w 0x14e2b0801480a3 0x1cec109821704bd 0x22c031811300ce 0x132c37b835306da) (w 0x16c2b0855b0e96 0x13ec34e84b10ae6 0x594045801880ab 0xc8402a83090492)) (q (w 0x1f1402987ef061a 0x108c27d81ad007e 0x1c2c44088e511c2 0x18ac400870310d2) (w 0x12c42d687050d1e 0x50411e818480a7 0x130c379834f006e 0x14c4f4884313ce)))))))) (q (q (q (q (q (w 0x1c2c44086130846 0xcc34a802f003a 0x11c37486810cae 0x274c15680450d4e) (w 0x1c1434788e1001a 0x242402884b10b5a 0x1c1400e880111c2 0x400d80410b5a)) (q (w 0x1aa000c007033e 0x240cb83490342 0x1fc43ef868f009a 0x543da4009803a) (w 0x6b44598009007e 0x1fc43ef854305ee 0x238c2e686d91016 0x74472849b1602))) (q (q (w 0x22040c882d5005e 0x1c0c43488b10e16 0x11c32b80330c56 0x12c4470800d07f6) (w 0x274c21185ad0e0a 0x2c0428181908013 0x12c400487cb001a 0x1c2c440870511c2)) (q (w 0x262d687031162 0x1fbc16282f70049 0x200416b842d037a 0x11f40cb8705003a) (w 0xab449683871002 0x1f6c408801d13a6 0x1c1447089090012 0x1c0cf84230b5a)))) (q (q (q (w 0x3343f340098002 0x16fc04180e70f7a 0x1f4c41e880905ae 0x600380010012) (w 0xb5403f8049084d 0x274c3218bf90322 0x2424434801d1282 0x1c2c440870511c2)) (q (w 0x53c2d687031162 0x260008007154a 0x2c044a089d301b1 0x12c41e58009190a) (w 0x1c2c4408aa5029e 0x238448487031162 0x1c00085ad0e0a 0x31416a87e68013))) (q (q (w 0x4ac41b81bd1452 0x2fe42de8479058e 0x14b448386cb15ce 0xab400e894113a6) (w 0x22c443480091072 0x16b438287030c26 0x1c000814f154a 0x4c2004c2330003)) (q (w 0x22c0a08165035a 0x73c01c87eb0b3e 0xcc02382c70cae 0xab4365891f0b7e) (w 0x2384006801d08fa 0x16b438280f10962 0x60427d82370326 0x238448480010326))))) (q (q (q (q (w 0x1c00485ad0e0a 0x20e405181988013 0x64c004847d120e 0x69a000c0070002) (w 0x16f44e980098a6e 0x1c6c1e5861900c2 0x5ec00e82cf0daa 0x36258817903a6)) (q (w 0x28c200ac30d0031 0x1d4118822f0392 0x6633a88e511c2 0x1a3c01b83450115) (w 0x12c4470801907da 0x40c03040198d2a 0x1c6c1e585cd01ee 0x12c400c86c10daa))) (q (q (w 0x12c31b8033092e 0x6ec18589b08033 0x24163801900ee 0x15cc0e989d30b7e) (w 0x11f415384fb02de 0x5437985350a6e 0x5bc0bc8423001a 0x1c6c5668c928013)) (q (w 0x18200cc6d90c02 0x195c00c84990936 0xab44e980470062 0x2c58a89410962) (w 0x13240048023038a 0x260b7817903a6 0x2b0c0dd815f1635 0x19b416684e303f6)))) (w 0x5bc0bc817b003a 0x40cf80090216 0x17 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12080586808),(1,7416460412427028340857),(2,76775275885572453290459218),(3,127005673594936),(4,628946385596787230148983054392),(5,76775681934624508385591352),(6,837768495261220967),(7,12215287865),(8,102266796179507),(9,116561118969964),(10,8892389106551377846362),(11,1040437629345521833),(14,27984879669),(15,129208119943277),(16,8855509140200507113638),(17,15704457325),(19,6107603004),(20,314473344117064511367357464580),(21,126941897032489171771891716),(22,1085496715430551642),(23,1747438439814627332),(26,50516667710390118122358772442838892569),(29,129208119992507),(30,596757225156387529087012618404),(33,1040448074437304441),(34,1842014031989407748),(35,1823999633479925764),(36,106115422937241),(37,1805985234970443780),(39,1071985917018062938),(43,128655746826360),(44,26105987102),(47,17114677369),(48,26307313694),(50,6287740114518562837835009149304850),(54,11437260579666835709971),(55,140200014946457),(56,911158025127214104767067553796),(61,905329640121639065),(64,6288230345423433221739562450223125),(77,12282405017),(78,1080990364607701016),(81,17114734827),(83,1751943140833026114),(86,819754098429468729),(90,4685900878472630599684),(91,1032474637377022879810537750565),(92,188186231035255650212670308356),(95,131949448880181),(97,127007821471865),(99,314456417310703823407997419524),(100,1085496717040615489),(105,1044962119760961706),(106,14228717689),(107,105565196853305),(114,127005875314841),(117,1144046262184214649),(122,1144020420506337339),(128,864783497633407033),(131,100067639099449),(133,15436021862),(134,1769956438555590660),(138,1148518521635799064),(139,1080992561953177711),(140,11806208975238779543577),(142,954868686333616185),(145,106664977424546),(149,115465772206768196493860954),(151,1736856),(155,2089068),(162,810740302104961081),(166,10201530392),(167,17047617662),(168,954868686401118329),(169,127005875314840),(171,115457101750639501997834270),(172,15237857384426896056405),(173,127006546518185),(174,14228717688),(182,14228660407),(183,17046683768),(185,140200686051497),(188,12080578612),(189,12483231802),(190,132506655031417),(192,1917019),(195,116561118437440),(198,954869236089921657),(199,14228062292),(200,8458710699116307389715012967956484),(201,2089050),(202,13422755912),(203,1085496715363180634),(204,1917020),(205,17248944320),(206,132506655031416),(207,1736884),(218,1153061705292906679),(219,17249059056),(220,16107110512),(221,12214796342),(224,15905333301),(226,15704457322),(227,12885884992),(233,983045),(234,11275272232),(236,65977073451032),(237,105556941905961),(238,139654084427902),(239,1144016572014461048),(241,139654084739192),(242,14228602938),(244,105565196845117),(245,1144019870683168831),(246,102266661961836),(248,15704457315),(249,105565331554361),(252,12282306713),(253,132506654793897),(264,12953510057),(266,131954281758812),(281,2089201),(283,17114234932),(285,140200686026804),(287,93094372479804847201681428),(291,696397),(296,684613117883621417),(302,92367097372725),(308,17114726520),(309,16107110491),(340,869299193969549478),(342,77),(358,139650057699387),(364,532525),(372,16175128777),(442,7121267470150010355764),(450,106115154387097),(516,139652204839033),(534,129205167120538),(581,5704736797),(605,106115154485401),(771,3547457),(772,227055728476210),(777,3416427),(780,210015244214303),(783,3449141),(796,231453774987314),(808,3547433),(823,3449143),(826,3416411),(831,954873633263370324),(878,3383659),(889,884827),(921,129758144553147),(1064,864791195288543289),(1071,7248289845),(1072,7583834165),(1088,3481959),(1095,199018987479114),(1112,3383679),(1129,131955623305309),(1136,3416421),(1156,23892639749),(1159,1720444882952658999),(1174,6174548021),(1177,876604),(1179,884821),(1183,1657386792662171721),(1184,434221),(1186,210563725279268),(1188,1603343596931948585),(1190,1720444884228071518),(1196,3449191),(1199,13208364209366475661353),(1214,3449189),(1215,1720444884026400827),(1216,3481969),(1227,140754603065531),(1235,1040437629546848425),(1246,10805797016),(1254,210015244181535),(1257,434205),(1262,16108044397),(1263,195720318378052),(1301,127007083389081),(1319,106115221610649),(1334,1720444882952659003),(1344,483373),(1348,116560447348790),(1352,104465954168995),(1356,11806208975238712434713),(1361,925781),(1362,1144046262183952436),(1368,483357),(1375,12765570287955625025562),(1384,23891632164),(1392,8781519478278843605158),(1408,210015244263455),(1419,210015244574799),(1432,130857655845051),(1487,869298094726373530),(1489,17114652855),(1514,810731503931039785),(1574,128657088397405),(1595,126458065264742),(1610,131955623329885)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2468198 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x2c00a801f0de5 0x40cf80090216 0x5600081ec8017 0x138c17481750079) (w 0x6609d814703aa 0x1240ea80350299 0x15cc190800103f6 0x12641aa83ba8037)) (q (w 0xac30485c9111e 0x65400d81bb0436 0x22c436e865105d2 0x2b4436386d112fa) (w 0x11432f86a70032 0xab44e986f3008e 0x40bc894103a6 0x8c0e281f1002a))) (q (q (w 0x67c004810b0016 0x2b82004c00102de 0x5d42b5830d037a 0x277c49f80b68017) (w 0x1c7c4a2897d1302 0x2504296871d0e36 0x16f416f802e802b 0x253424c8059055a)) (q (w 0x45c4a08015139a 0x6ec00581c503e2 0x14b40b781d3002e 0x78c05f817b0372) (w 0x26f40f383428017 0xc2c0248b9f057a 0x2fc01d817a802b 0x6ec4e68070802f)))) (q (q (q (w 0x251447080150dde 0x7140f881171292 0xb1c16e82df002e 0x2c0ea81470b7a) (w 0x5e40e980bf02f6 0x14b40db81e302de 0x2600080090372 0x1844a082ad0219)) (q (w 0x5bc0e98b01162e 0x464040400b838e 0x10b40dd81eb047e 0x12c23e862d032e) (w 0x250415689d3125a 0x1c8c30f866f0c0e 0x74c211800b0e3a 0x15c0f481c702f2))) (q (q (w 0x5bc0cf810b001a 0x1b4032400b8002 0x100c54c80c703b2 0xbec536866d0d0e) (w 0x74c10e801d12fe 0x704399400d9602 0x8c42f4015838e 0x5e4006817b002a)) (q (w 0x2400581c702de 0x540e2400d8002 0x5600e893302f6 0x2c00a871b0019) (w 0x2400081e902f2 0x5e443081b88017 0x4004800b038e 0x265a005c2330013))))) (q (q (q (q (w 0x2c135400d8ada 0x2600080090326 0x35c007825b149d 0x844007400b8012) (w 0x35c0048145002b 0x642005c00b0012 0x5ea00bcab10c32 0x66055804901ea)) (q (w 0x640ed81f903a9 0x9cc00a81d48033 0x240a6826f038e 0x24007801902f2) (w 0x6d200ac00b02f2 0x3c00a85e704b6 0x9bc08a40198012 0x76c0e3801b83aa))) (q (q (w 0x24007801901ae 0x53200ac015046e 0x9440bc401981ca 0x3c000401d97aa) (w 0x9741ba401f870a 0x9600f82cd0002 0x9411d825d0001 0x41c0004025803e)) (q (w 0x27200fc01f004a 0x53c00f800104ee 0x5140004025802a 0x540128aa48057) (w 0x9600f802b02e6 0x7c01280ad0001 0x3c0728152803f 0x512012c01f0002)))) (q (q (q (w 0x4007825d06ea 0x1a012c025059a 0x269c12e4007801e 0x9411d83130002) (w 0x600f8007003e 0x9a2003c01503c6 0x1e0038001002a 0x4072804903bd)) (q (w 0x7e0038009001e 0x7c00e815b03a9 0x40038009001e 0x245d1800e8003) (w 0x78a000c0070002 0x6a003c0150016 0x1c11b800903b6 0x1e000800b038e))) (q (q (w 0x1c00081f30011 0x71c1378018800f 0x240ed81d5001e 0x4003800b02f2) (w 0x2003c22d0003 0x220400b40098b4e 0x2a0438188b10e16 0x242463b85ad0e0a)) (q (w 0x7942d6870511c2 0x2e00484090012 0x2a007c0090319 0x5600580a300be) (w 0x35200bc06f0001 0x11f410a40198012 0x400b80028037 0x2c0c9801b0032)))))) (q (q (q (q (q (w 0x24097400b802a 0x5f4005c00b002b 0x28ac00540178012 0x2e00a80010006) (w 0x2c10a88d30025 0x2406a8009002e 0x42d3816c8017 0x4c00780008027)) (q (w 0x3c0048150801f 0x2c04d81008027 0x4e00780130002 0x4c004811d0015) (w 0x12ec001400b801e 0xe00480d50002 0x3e00082e30059 0x400185a702a1))) (q (q (w 0x99c014867e8027 0x60c40287410fc6 0x111400080030b4e 0x169c00984090ae6) (w 0x2009c0190002 0xab405a40158136 0x1c14470890905b2 0x61c544890f0b5a)) (q (w 0x21442d687031162 0x4c004801502fa 0x2420440138006 0x2009c2330026) (w 0x9fc000401585c6 0x1e00380b8802f 0x200cc07b0001 0x64c07540018552)))) (q (q (q (w 0x3aa00dc0090026 0x340c0401d8026 0x2c004801b003a 0x3600180130336) (w 0x6e28e873313b9 0x7600680090085 0x4c005801b0019 0x24061800c8037)) (q (w 0x34c0fa8020803f 0x31340de856b1662 0x22c42de812b058e 0x16b438287030c26) (w 0x74006801f10a2 0xc0c981dd0016 0x4c64a84790036 0xe00d85bb0012))) (q (q (w 0x4bc001801b0de5 0x2e0e980038012 0x2a440f7804f0245 0x5c18885610002) (w 0x240c784850332 0x2a0401740018006 0x164006c00b0916 0x4e1238619162e)) (q (w 0x4ba006c2ad0019 0xc0ae40178032 0x342ab80a68033 0x18e44af84cf0832) (w 0x58c009871d12b2 0x641c8801703aa 0x6ec0088009031e 0x12c40b7817b0002))))) (q (q (q (w 0x662000c0030216 0x240c78485001e 0x12000c0030002 0x240c7841702da) (w 0xc000816f092e 0x1c6c4e68156800b 0x2afc02486750376 0x38406e812f095e)) (q (w 0xab40138537000e 0x110c0ac86bf126e 0xa9c00a8009031e 0x15cc23e8497000a) (w 0xc000832102de 0x8c49b40018016 0x71c004818f0192 0x4da000c0030002))) (q (q (w 0xc00080a30046 0x4004819c8003 0xc0dc40018006 0x2a8c0c740018002) (w 0x480010006 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := negOk (f:=f) (i:=190) (fun eq => h190 ((endpointIff z 61 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u72 := (R u87 (R u71 Z302 71) 87)
  have u67 := (R u87 (R u71 Z309 71) 87)
  have u79 := (R u87 (R u71 Z311 71) 87)
  have u103 := (R u87 (R u71 Z313 71) 87)
  have u23 := (R u87 Z1110 87)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2468198 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4089,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1181,(R u7 Z1977 7),Z3333⟩,⟨(R (R Z417 u89 89) u105 105),Z1403,(R u62 Z2337 62),Z3611⟩,⟨(R u7 Z688 7),Z1547,Z2713,Z3854⟩,⟨(R Z948 u67 67),Z1749,Z2886,Z3987⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4114,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u57 Z1226 57),(R Z2086 u43 43),Z3385⟩,⟨Z474,Z1421,(R u107 Z2420 107),Z3658⟩,⟨(R (R (R Z790 u72 72) u79 79) u112 112),Z1587,(R u62 Z2755 62),Z3885⟩,⟨Z1001,Z1831,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4021⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4159,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1316 u89 89),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3491⟩,⟨(R Z576 u108 108),(R Z1478 u125 125),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3759⟩,⟨(R u50 Z854 50),Z1636,(R (R Z2805 u114 114) u126 126),Z3917⟩,⟨(R Z1055 u69 69),Z1884,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190),Z4044⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1378,(R Z2300 u61 61),Z3555⟩,⟨(R u6 Z647 6),Z1502,Z2679,Z3805⟩,⟨Z902,Z1693,(R u87 Z2836 87),Z3947⟩,⟨(R u70 Z1102 70),(R u70 Z1940 70),(R (R Z3263 u123 123) u125 125),Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4096,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u87 Z1191 87),(R u48 Z2025 48),Z3341⟩,⟨Z437,Z1408,(R u62 (R u48 Z2345 48) 62),Z3616⟩,⟨(R u7 Z700 7),(R Z1558 u23 23),(R Z2725 u61 61),Z3861⟩,⟨(R Z973 u52 52),(R u107 Z1774 107),Z2898,Z3997⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4120,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 Z1235 57),(R u44 Z2128 44),Z3410⟩,⟨(R u107 Z504 107),Z1429,(R u48 (R u44 Z2440 44) 48),Z3689⟩,⟨(R u1 Z800 1),(R Z1610 u64 64),(R u62 Z2761 62),Z3904⟩,⟨(R (R Z1025 u5 5) u23 23),Z1841,(R (R u122 (R Z2998 u114 114) 122) u126 126),Z4028⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4166,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1344 u59 59),(R u44 Z2237 44),Z3505⟩,⟨Z580,Z1482,Z2594,Z3776⟩,⟨(R u50 Z863 50),Z1640,Z2809,Z3927⟩,⟨(R u6 Z1067 6),(R (R Z1901 u69 69) u103 103),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4049⟩⟩,⟨⟨(R u1 Z370 1),Z1384,Z2306,Z3568⟩,⟨(R u6 Z653 6),Z1512,Z2683,Z3824⟩,⟨(R Z921 u23 23),(R u50 Z1707 50),Z2843,Z3955⟩,⟨(R u87 (R u71 Z1142 71) 87),(R u70 Z1947 70),Z3308,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4101,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u87 Z1198 87),(R (R (R Z2059 u72 72) u103 103) u112 112),Z3372⟩,⟨Z450,Z1412,(R (R Z2379 u112 112) u126 126),Z3632⟩,⟨(R u7 Z706 7),(R u87 Z1565 87),(R (R Z2747 u113 113) u125 125),Z3866⟩,⟨(R Z977 u52 52),Z1799,Z2907,Z4009⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4136,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1275,(R u122 Z2160 122),Z3425⟩,⟨Z527,(R Z1451 u61 61),(R u57 (R u50 Z2490 50) 57),Z3703⟩,⟨Z814,Z1618,(R u62 Z2767 62),Z3908⟩,⟨(R u87 Z1034 87),(R Z1849 u108 108),(R u122 Z3091 122),Z4033⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1370 u89 89) u123 123),(R u48 (R u44 Z2241 44) 48),Z3515⟩,⟨Z616,(R u62 Z1490 62),(R (R Z2619 u52 52) u59 59),Z3783⟩,⟨Z876,(R u1 Z1653 1),Z2817,Z3931⟩,⟨(R u6 Z1074 6),(R u6 Z1915 6),Z3245,Z4054⟩⟩,⟨⟨(R u1 Z379 1),Z1388,(R (R Z2325 u105 105) u125 125),Z3579⟩,⟨(R u70 Z668 70),(R Z1529 u126 126),Z2693,Z3828⟩,⟨Z928,Z1721,(R Z2853 u103 103),Z3969⟩,⟨(R u87 (R u71 Z1150 71) 87),Z1952,(R (R Z3316 u112 112) u126 126),Z4077⟩⟩⟩,⟨⟨⟨⟨Z35,Z4108,Z35,Z35⟩,Z1207,(R u57 Z2072 57),Z3378⟩,⟨Z460,Z1417,(R u48 Z2390 48),Z3642⟩,⟨(R u48 Z758 48),Z1573,(R (R Z2751 u113 113) u125 125),Z3881⟩,⟨Z995,(R Z1822 u52 52),Z2911,Z4017⟩⟩,⟨⟨⟨Z187,Z4154,Z187,Z187⟩,(R Z1293 u58 58),(R u107 Z2214 107),Z3477⟩,⟨Z555,Z1462,(R u57 Z2499 57),Z3737⟩,⟨(R (R Z840 u89 89) u113 113),Z1629,Z2782,Z3913⟩,⟨(R u87 Z1041 87),Z1863,(R u62 Z3178 62),Z4037⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z1374 u89 89) u123 123),Z2281,Z3525⟩,⟨(R (R Z630 u69 69) u79 79),(R u62 Z1496 62),(R (R Z2642 u113 113) u123 123),Z3789⟩,⟨(R Z895 u114 114),(R u65 Z1670 65),(R Z2829 u23 23),Z3937⟩,⟨(R u70 Z1091 70),(R u6 Z1924 6),(R (R Z3258 u123 123) u125 125),Z4060⟩⟩,⟨⟨Z391,Z1393,Z2329,Z3602⟩,⟨(R u70 Z676 70),Z1535,(R Z2699 u114 114),Z3835⟩,⟨(R u87 Z935 87),(R Z1743 u114 114),(R Z2882 u52 52),Z3979⟩,⟨(R u87 (R u71 Z1156 71) 87),(R u7 Z1971 7),Z3320,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4090,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1184 u23 23),(R u7 Z1978 7),Z3335⟩,⟨Z421,Z1404,(R u62 Z2339 62),Z3613⟩,⟨(R u7 Z694 7),Z1550,(R Z2721 u61 61),Z3858⟩,⟨Z951,Z1752,Z2890,Z3989⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4117,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u57 Z1229 57),Z2117,Z3386⟩,⟨Z477,Z1423,(R (R (R Z2432 u79 79) u103 103) u112 112),Z3661⟩,⟨Z792,Z1590,(R u62 (R u50 Z2758 50) 62),Z3886⟩,⟨Z1002,Z1832,(R u122 (R u121 Z2975 121) 122),Z4023⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4161,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1322,(R u48 (R u44 Z2234 44) 48),Z3495⟩,⟨(R Z577 u108 108),(R (R Z1479 u89 89) u125 125),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3762⟩,⟨Z856,Z1637,Z2806,Z3918⟩,⟨Z1057,Z1886,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z4045⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1379,(R Z2301 u61 61),Z3563⟩,⟨(R u6 Z648 6),Z1508,Z2680,Z3818⟩,⟨Z907,(R u50 Z1696 50),Z2837,Z3949⟩,⟨(R u70 Z1103 70),(R u70 Z1941 70),Z3295,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4097,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u87 Z1193 87),(R u48 Z2028 48),Z3351⟩,⟨Z442,Z1409,(R u62 Z2348 62),Z3617⟩,⟨(R u7 Z701 7),Z1561,(R Z2726 u61 61),Z3862⟩,⟨(R Z974 u52 52),(R u107 Z1780 107),Z2899,Z4003⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4122,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1237,(R u44 Z2130 44),Z3415⟩,⟨(R u107 Z510 107),Z1434,(R u48 (R u44 Z2446 44) 48),Z3690⟩,⟨(R u1 Z804 1),(R Z1612 u64 64),(R u62 Z2762 62),Z3905⟩,⟨(R (R Z1027 u5 5) u23 23),(R Z1846 u108 108),Z3052,Z4029⟩⟩,⟨⟨(R u70 Z275 70),(R Z1345 u59 59),(R u44 Z2238 44),Z3509⟩,⟨(R Z601 u5 5),(R u62 Z1485 62),(R (R Z2615 u52 52) u59 59),Z3778⟩,⟨Z866,(R u1 Z1644 1),Z2811,Z3928⟩,⟨(R u6 Z1069 6),(R (R Z1902 u69 69) u103 103),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4050⟩⟩,⟨⟨(R u1 Z373 1),Z1385,Z2311,Z3572⟩,⟨(R u70 Z661 70),Z1513,Z2690,Z3825⟩,⟨(R Z924 u23 23),(R u50 Z1710 50),(R u87 Z2845 87),Z3957⟩,⟨(R u87 (R u71 Z1144 71) 87),(R u70 Z1949 70),(R (R Z3311 u112 112) u126 126),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1200,(R (R (R Z2061 u72 72) u103 103) u112 112),Z3373⟩,⟨Z451,Z1413,(R (R Z2381 u112 112) u126 126),Z3633⟩,⟨Z739,Z1567,(R (R Z2748 u113 113) u125 125),Z3868⟩,⟨Z981,Z1800,Z2908,Z4013⟩⟩,⟨⟨⟨Z141,Z4137,Z141,Z141⟩,Z1280,Z2161,Z3441⟩,⟨Z528,(R Z1453 u61 61),(R u57 (R u50 Z2493 50) 57),Z3710⟩,⟨(R u65 Z821 65),Z1620,(R u62 Z2768 62),Z3910⟩,⟨Z1035,(R Z1850 u108 108),(R u122 Z3093 122),Z4034⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1371 u89 89) u123 123),(R u48 (R u44 Z2242 44) 48),Z3517⟩,⟨Z625,(R u62 Z1491 62),Z2626,Z3784⟩,⟨Z882,(R u1 Z1655 1),Z2818,Z3932⟩,⟨(R u6 Z1076 6),(R u6 Z1918 6),Z3246,Z4057⟩⟩,⟨⟨(R u1 Z383 1),Z1389,(R Z2326 u125 125),Z3589⟩,⟨(R u70 Z670 70),(R Z1530 u126 126),(R Z2694 u114 114),Z3829⟩,⟨(R u87 Z929 87),Z1724,Z2859,Z3971⟩,⟨(R u87 (R u71 Z1152 71) 87),(R u7 Z1965 7),Z3317,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4109,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u57 Z1220 57),(R u57 Z2074 57),Z3380⟩,⟨Z463,Z1418,(R u48 Z2392 48),Z3644⟩,⟨Z777,(R u87 Z1575 87),(R (R Z2752 u113 113) u125 125),Z3882⟩,⟨Z998,Z1826,(R u57 Z2926 57),Z4018⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z4155,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,(R Z1294 u58 58),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3479⟩,⟨Z558,Z1468,(R u57 Z2502 57),Z3739⟩,⟨Z845,Z1633,Z2783,Z3914⟩,⟨(R u87 Z1043 87),(R Z1874 u5 5),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),Z4039⟩⟩,⟨⟨(R u7 Z296 7),Z1375,Z2283,Z3545⟩,⟨(R u6 Z635 6),(R u62 Z1497 62),(R (R Z2644 u113 113) u123 123),Z3792⟩,⟨(R Z896 u114 114),(R u65 Z1673 65),(R Z2830 u23 23),Z3938⟩,⟨(R u70 Z1093 70),(R u6 Z1925 6),(R (R Z3259 u123 123) u125 125),Z4062⟩⟩,⟨⟨(R u65 Z396 65),Z1394,(R u48 Z2330 48),Z3603⟩,⟨(R u70 Z677 70),Z1538,Z2700,Z3837⟩,⟨(R u87 Z937 87),(R Z1744 u114 114),(R Z2883 u64 64),Z3981⟩,⟨(R u87 Z1158 87),(R u7 Z1973 7),Z3321,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4091,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1186 u23 23),Z2011,Z3337⟩,⟨Z424,Z1406,(R u62 (R u48 Z2341 48) 62),Z3614⟩,⟨(R u7 Z695 7),Z1553,(R Z2722 u61 61),Z3859⟩,⟨Z952,Z1758,Z2892,Z3991⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4118,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u57 Z1231 57),Z2124,Z3388⟩,⟨(R Z496 u43 43),Z1427,(R u48 (R u44 Z2436 44) 48),Z3663⟩,⟨(R u1 Z795 1),Z1608,(R u50 Z2759 50),Z3897⟩,⟨Z1003,Z1835,(R u122 (R u121 Z2976 121) 122),Z4026⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4162,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1327,(R u48 (R u44 Z2235 44) 48),Z3500⟩,⟨(R Z578 u108 108),(R (R Z1480 u89 89) u125 125),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3763⟩,⟨(R u50 Z858 50),Z1638,Z2807,Z3921⟩,⟨(R u6 Z1063 6),Z1895,Z3211,Z4047⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1380,(R Z2302 u61 61),Z3564⟩,⟨(R u6 Z650 6),Z1509,Z2681,Z3820⟩,⟨Z913,(R u50 Z1701 50),(R u87 Z2839 87),Z3951⟩,⟨Z1105,(R u70 Z1944 70),Z3297,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4098,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u87 Z1194 87),Z2034,Z3352⟩,⟨Z443,Z1410,Z2360,Z3619⟩,⟨(R u7 Z703 7),(R u87 Z1562 87),Z2729,Z3863⟩,⟨(R Z975 u52 52),(R u107 Z1786 107),Z2902,Z4005⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4134,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1269,Z2135,Z3417⟩,⟨(R u107 Z516 107),Z1439,(R u48 (R u44 Z2448 44) 48),Z3696⟩,⟨(R u1 Z806 1),(R Z1613 u64 64),(R u62 (R u50 Z2764 50) 62),Z3906⟩,⟨(R (R Z1028 u5 5) u23 23),(R Z1847 u108 108),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4031⟩⟩,⟨⟨(R u70 Z276 70),(R Z1346 u59 59),(R u44 Z2239 44),Z3510⟩,⟨(R Z602 u5 5),Z1486,(R (R Z2616 u52 52) u59 59),Z3780⟩,⟨Z872,(R u1 Z1647 1),Z2812,Z3929⟩,⟨(R u6 Z1071 6),(R (R Z1904 u69 69) u103 103),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4051⟩⟩,⟨⟨(R u1 Z376 1),Z1386,Z2317,Z3574⟩,⟨(R u70 Z664 70),Z1518,Z2691,Z3826⟩,⟨(R u87 Z925 87),Z1715,(R u87 Z2847 87),Z3961⟩,⟨(R u87 (R u71 Z1146 71) 87),(R u70 Z1950 70),(R (R Z3313 u112 112) u126 126),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4104,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1202,(R (R (R Z2062 u72 72) u103 103) u112 112),Z3375⟩,⟨Z454,Z1414,Z2382,Z3635⟩,⟨(R u48 Z749 48),(R u87 Z1569 87),(R Z2749 u113 113),Z3875⟩,⟨Z991,(R u44 Z1801 44),Z2909,Z4015⟩⟩,⟨⟨⟨Z161,Z4139,Z161,Z161⟩,(R Z1291 u58 58),(R u122 Z2163 122),Z3445⟩,⟨(R u44 Z543 44),(R Z1454 u61 61),(R u57 (R u50 Z2496 50) 57),Z3733⟩,⟨(R u65 Z824 65),Z1623,(R u62 (R u50 Z2770 50) 62),Z3911⟩,⟨Z1037,(R Z1851 u108 108),Z3096,Z4035⟩⟩,⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),(R (R Z1372 u89 89) u123 123),(R u44 Z2243 44),Z3519⟩,⟨(R (R Z627 u69 69) u79 79),Z1492,Z2630,Z3786⟩,⟨Z892,(R u1 Z1658 1),Z2820,Z3933⟩,⟨(R u6 Z1077 6),(R u6 Z1920 6),Z3247,Z4058⟩⟩,⟨⟨(R u1 Z385 1),Z1390,(R (R Z2327 u105 105) u125 125),Z3591⟩,⟨(R u70 Z673 70),(R Z1533 u126 126),(R Z2695 u114 114),Z3830⟩,⟨(R u87 Z931 87),Z1730,(R (R Z2880 u52 52) u64 64),Z3973⟩,⟨(R u87 (R u71 Z1153 71) 87),(R u7 Z1967 7),Z3318,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4110,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u57 Z1223 57),(R u57 Z2081 57),Z3382⟩,⟨Z472,Z1419,Z2396,Z3645⟩,⟨(R (R (R Z787 u72 72) u79 79) u112 112),(R u87 Z1578 87),Z2753,Z3883⟩,⟨Z999,Z1828,(R u57 Z2927 57),Z4019⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4157,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,(R Z1295 u58 58),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3481⟩,⟨Z564,(R (R Z1476 u89 89) u125 125),(R u57 Z2503 57),Z3756⟩,⟨Z847,Z1634,(R (R Z2800 u114 114) u126 126),Z3915⟩,⟨(R u87 Z1045 87),(R Z1875 u5 5),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),Z4042⟩⟩,⟨⟨(R (R u7 (R Z298 u5 5) 7) u23 23),Z1376,(R Z2297 u61 61),Z3546⟩,⟨(R u6 Z641 6),(R u62 Z1499 62),(R (R Z2646 u113 113) u123 123),Z3801⟩,⟨(R Z897 u114 114),(R u65 Z1679 65),Z2833,Z3943⟩,⟨(R u70 Z1097 70),(R u70 Z1935 70),(R (R Z3260 u123 123) u125 125),Z4063⟩⟩,⟨⟨(R u65 Z399 65),Z1395,(R u62 (R u48 Z2332 48) 62),Z3608⟩,⟨(R u70 Z679 70),Z1541,Z2706,Z3839⟩,⟨Z939,(R Z1745 u114 114),(R (R Z2884 u52 52) u64 64),Z3983⟩,⟨Z1163,(R u7 Z1974 7),Z3328,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4093,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1187 u23 23),(R u48 Z2019 48),Z3339⟩,⟨Z431,Z1407,(R u62 (R u48 Z2343 48) 62),Z3615⟩,⟨(R u7 Z697 7),(R Z1555 u23 23),(R Z2724 u61 61),Z3860⟩,⟨Z953,(R Z1768 u43 43),Z2896,Z3993⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4119,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 Z1234 57),Z2126,Z3390⟩,⟨Z503,Z1428,(R u48 Z2437 48),Z3670⟩,⟨(R u1 Z798 1),(R Z1609 u64 64),(R u50 Z2760 50),Z3901⟩,⟨Z1004,Z1837,(R u122 (R u121 Z2982 121) 122),Z4027⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4164,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1333,(R u48 (R u44 Z2236 44) 48),Z3501⟩,⟨(R Z579 u108 108),Z1481,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3775⟩,⟨(R u50 Z860 50),Z1639,Z2808,Z3922⟩,⟨(R u6 Z1065 6),(R (R Z1900 u69 69) u103 103),Z3231,Z4048⟩⟩,⟨⟨Z368,Z1382,Z2304,Z3566⟩,⟨(R u6 Z651 6),Z1510,Z2682,Z3823⟩,⟨(R Z919 u23 23),(R u50 Z1705 50),(R u87 Z2841 87),Z3953⟩,⟨(R u87 (R u71 Z1139 71) 87),(R u70 Z1946 70),Z3299,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4099,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u87 Z1196 87),Z2049,Z3353⟩,⟨Z448,Z1411,Z2362,Z3620⟩,⟨(R u7 Z704 7),Z1564,Z2736,Z3864⟩,⟨(R Z976 u52 52),(R (R Z1795 u67 67) u103 103),Z2903,Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4135,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1274,(R Z2142 u58 58),Z3424⟩,⟨(R (R Z521 u67 67) u79 79),(R Z1450 u61 61),(R (R u48 Z2459 48) u64 64),Z3701⟩,⟨(R u1 Z811 1),Z1617,(R u50 Z2766 50),Z3907⟩,⟨(R u87 Z1032 87),Z1848,(R u122 Z3089 122),Z4032⟩⟩,⟨⟨(R u70 Z277 70),(R Z1347 u59 59),(R u48 (R u44 Z2240 44) 48),Z3512⟩,⟨Z613,(R u62 Z1488 62),(R (R Z2618 u52 52) u59 59),Z3782⟩,⟨Z873,(R u1 Z1649 1),Z2814,Z3930⟩,⟨(R u6 Z1073 6),(R u6 Z1912 6),(R (R Z3236 u59 59) u64 64),Z4052⟩⟩,⟨⟨(R u1 Z377 1),Z1387,(R (R Z2323 u105 105) u125 125),Z3575⟩,⟨(R u70 Z667 70),Z1519,Z2692,Z3827⟩,⟨Z926,Z1720,(R u87 Z2850 87),Z3967⟩,⟨(R u87 (R u71 Z1148 71) 87),(R u70 Z1951 70),(R (R Z3314 u112 112) u126 126),Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4107,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1204,(R u57 Z2070 57),Z3376⟩,⟨Z459,Z1415,(R u48 Z2385 48),Z3641⟩,⟨(R u48 Z755 48),(R u87 Z1571 87),(R Z2750 u125 125),Z3880⟩,⟨Z992,(R u44 Z1814 44),Z2910,Z4016⟩⟩,⟨⟨⟨Z163,Z4153,Z163,Z163⟩,(R Z1292 u58 58),(R (R Z2165 u105 105) u108 108),Z3446⟩,⟨Z554,Z1457,(R u57 (R u50 Z2497 50) 57),Z3735⟩,⟨(R u65 Z830 65),Z1626,(R u62 (R u50 Z2771 50) 62),Z3912⟩,⟨Z1039,Z1852,(R (R Z3103 u108 108) u123 123),Z4036⟩⟩,⟨⟨(R u7 Z285 7),(R Z1373 u123 123),Z2276,Z3524⟩,⟨(R (R Z628 u69 69) u79 79),(R u62 Z1494 62),(R (R Z2641 u113 113) u123 123),Z3787⟩,⟨(R Z894 u114 114),(R u1 Z1659 1),Z2823,Z3934⟩,⟨(R u70 Z1089 70),(R u6 Z1923 6),Z3257,Z4059⟩⟩,⟨⟨(R u1 Z386 1),Z1391,(R (R Z2328 u105 105) u125 125),Z3593⟩,⟨(R u70 Z674 70),Z1534,(R Z2697 u114 114),Z3833⟩,⟨Z933,(R Z1742 u114 114),(R (R Z2881 u52 52) u64 64),Z3977⟩,⟨(R u87 (R u71 Z1155 71) 87),(R u7 Z1968 7),Z3319,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4112,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u57 Z1225 57),(R u57 Z2083 57),Z3384⟩,⟨Z473,Z1420,Z2398,Z3651⟩,⟨(R (R (R Z789 u72 72) u79 79) u112 112),(R Z1583 u79 79),(R u50 Z2754 50),Z3884⟩,⟨Z1000,Z1829,(R u57 Z2928 57),Z4020⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z4158,(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,(R u122 Z1315 122),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3489⟩,⟨(R Z575 u108 108),(R (R Z1477 u89 89) u125 125),(R u50 Z2548 50),Z3758⟩,⟨(R u50 Z849 50),Z1635,(R (R Z2801 u114 114) u126 126),Z3916⟩,⟨Z1048,Z1883,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),Z4043⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1377,(R Z2299 u61 61),Z3550⟩,⟨(R u6 Z642 6),(R u62 Z1500 62),Z2678,Z3803⟩,⟨Z898,(R (R Z1687 u105 105) u113 113),Z2834,Z3945⟩,⟨(R u70 Z1100 70),(R u70 Z1938 70),(R Z3262 u123 123),Z4064⟩⟩,⟨⟨(R u65 Z405 65),Z1402,(R u62 Z2335 62),Z3610⟩,⟨Z682,Z1544,Z2707,Z3840⟩,⟨(R u87 Z942 87),Z1746,(R (R Z2885 u52 52) u64 64),Z3985⟩,⟨Z1176,(R u7 Z1976 7),Z3331,Z4087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
